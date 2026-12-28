/*  kin.pl - prototype : un sous-ensemble de Prolog avec theoremes integres.

    Le fichier metier reste du Prolog executable par SWI. Les directives
      :- data T = c1(..) ; c2.      type ferme
      :- open p(t1, t2).            faits dynamiques, fournis de l'exterieur
      :- pred p(+t1, -t2).          relation derivee, avec modes et types
      :- claim nom :: H1, H2 => But by Tactique.
    sont ignorees a l'execution et controlees par check/1.

    Tactiques : auto | induction(N) | split(Litteral) | split(L, Tactique)
    But       : litteral | X = Y | false | X^But (il existe)
*/
:- module(kin, [ check/1, check/2, data/1, open/1, pred/1, claim/1,
                 op(1150, fx, data), op(1150, fx, open), op(1150, fx, pred),
                 op(1150, fx, claim), op(1120, xfx, by), op(1115, xfx, ::), op(1110, xfx, =>) ]).
:- reexport(library(clpfd)).           % #=, #<, #>= ... : la seule arithmetique
:- use_module(library(clpq), [{}/1]).  % decision lineaire, pour les preuves
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(aggregate)).
:- use_module(library(gensym)).
:- use_module(library(occurs)).
:- use_module(library(yall)).

% --- Execution : les annotations s'effacent ------------------------------
data(_).
pred(_).
claim(_).
open(Spec) :-
    prolog_load_context(module, M),
    forall(conj_member(P, Spec), ( functor(P, N, A), dynamic(M:N/A) )).

% --- Programme en cours de controle --------------------------------------
:- dynamic data_/2, sig_/4, rule_/4, claim_/4, proved_/2, error_/1.
% data_(Type, Constructeurs)  sig_(Nom/Arite, open|pred, Modes, Types)
% rule_(Num, Ligne, Tete, Corps)  claim_(Num, Nom, Formule, Tactique)

check(File) :- check(File, _).

check(File, Ok) :-
    maplist(retractall, [data_(_,_), sig_(_,_,_,_), rule_(_,_,_,_),
                         claim_(_,_,_,_), proved_(_,_), error_(_)]),
    read_program(File),
    check_program,
    (   error_(_)
    ->  forall(error_(E), format("ERREUR  ~w~n", [E])),
        format("Programme refuse : aucun theoreme examine.~n"), Ok = false
    ;   aggregate_all(count, rule_(_,_,_,_), NR),
        format("OK      ~d regles : sous-ensemble, types, modes, negation, terminaison~n", [NR]),
        findall(C, claim_(C,_,_,_), Cs),
        maplist(check_claim, Cs, Rs),
        ( memberchk(false, Rs) -> Ok = false ; Ok = true )
    ).

err(Fmt, Args) :- format(string(S), Fmt, Args), assertz(error_(S)).

conj_member(X, (A,B)) :- !, ( conj_member(X, A) ; conj_member(X, B) ).
conj_member(X, X).

conj_list(true, []) :- !.
conj_list((A,B), L) :- !, conj_list(A, LA), conj_list(B, LB), append(LA, LB, L).
conj_list(A, [A]).

% --- Lecture --------------------------------------------------------------
read_program(File) :-
    setup_call_cleanup(system:open(File, read, S), read_all(S, 0), close(S)).

read_all(S, N) :-
    catch(read_term(S, T, [module(kin), term_position(P)]), E,
          ( message_to_string(E, M), err("syntaxe : ~w", [M]), T = end_of_file )),
    (   T == end_of_file -> true
    ;   ( var(P) -> L = 0 ; stream_position_data(line_count, P, L) ),
        item(T, L, N), N1 is N+1, read_all(S, N1) ).

message_to_string(E, M) :- message_to_codes_(E, M).
message_to_codes_(error(syntax_error(W), _), W) :- !.
message_to_codes_(E, E).

item((:- data D), L, _) :- !,
    findall(C, disj_member(C, D), [First|Cs]),      % a = b ; c se lit (a = b) ; c
    ( First = (T = C1) -> assertz(data_(T, [C1|Cs])) ; err("ligne ~w : data mal forme", [L]) ).
item((:- open Spec), _, _) :- !,
    forall(conj_member(P, Spec), ( P =.. [N|Ts], length(Ts, A), length(Ms, A),
           maplist(=(-), Ms), assertz(sig_(N/A, open, Ms, Ts)) )).
item((:- pred Spec), L, _) :- !,
    forall(conj_member(P, Spec),
           ( P =.. [N|As], length(As, A),
             (   maplist(moded, As, Ms, Ts) -> assertz(sig_(N/A, pred, Ms, Ts))
             ;   err("ligne ~w : modes + ou - attendus dans ~w", [L, P]) ) )).
item((:- claim C), L, N) :- !,
    (   C = (F by T) -> true ; F = C, T = auto ),
    (   strip_name(F, Name, F1), claim_parts(F1, Hs, G)
    ->  assertz(claim_(N, Name, (Hs :- G), T))
    ;   err("ligne ~w : claim mal forme", [L]) ).
item((:- use_module(_)), _, _) :- !.
item((:- D), L, _) :- !, err("ligne ~w : directive hors du langage : ~w", [L, D]).
item((H :- B), L, N) :- !, conj_list(B, Bs), assertz(rule_(N, L, H, Bs)).
item(H, L, N) :- assertz(rule_(N, L, H, [])).

disj_member(X, (A;B)) :- !, ( disj_member(X, A) ; disj_member(X, B) ).
disj_member(X, X).
moded(+T, +, T).
moded(-T, -, T).

strip_name((N :: F), N, F) :- atom(N).
claim_parts((H => G), Hs, G) :- !, conj_list(H, Hs).
claim_parts(G, [], G).

% --- Controles statiques --------------------------------------------------
check_program :-
    forall(rule_(_, L, H, B),
           ( catch(check_rule(L, H, B), bad(F, A), err(F, A)) -> true
           ; err("ligne ~w : regle refusee", [L]) )),
    ( error_(_) -> true ; check_strata, check_termination ),
    forall(claim_(_, N, (Hs :- G), T),
           ( split_lits(T, Ls), append(Hs, Ls, Hs1),
             catch(check_formula(N, Hs1, G), bad(F, A), err(F, A)) )).
split_lits(split(A), [A]) :- !.
split_lits(split(A, T), [A|Ls]) :- !, split_lits(T, Ls).
split_lits(_, []).

bad(F, A) :- throw(bad(F, A)).

builtin(C) :- comparison(C, _).          % contrainte entiere et son contraire
comparison(A #<  B, A #>= B).
comparison(A #>= B, A #<  B).
comparison(A #>  B, A #=< B).
comparison(A #=< B, A #>  B).
comparison(A #=  B, A #\= B).
comparison(A #\= B, A #=  B).

sig(P, Kind, Ms, Ts) :- functor(P, N, A), sig_(N/A, Kind, Ms, Ts).

check_rule(L, H, B) :-
    ( callable(H), sig(H, K, Ms, Ts) -> true ; bad("ligne ~w : ~p sans declaration pred", [L, H]) ),
    ( K == (pred) -> true ; bad("ligne ~w : ~p est open, il ne peut pas avoir de regle", [L, H]) ),
    maplist(literal_ok(L), B),
    copy_term(H-B, H1-B1),
    type_atom(L, H1, Ts, [], E1), foldl(type_lit(L), B1, E1, _),
    H =.. [_|As],
    mode_vars(As, Ms, +, In), foldl(mode_step(L), B, k(In, []), k(Known, Pend)),
    ( Pend = [P0|_] -> bad("ligne ~w : ~p ne determine pas une valeur unique", [L, P0]) ; true ),
    mode_vars(As, Ms, -, Out),
    (   member(V, Out), \+ memberchk_eq(V, Known)
    ->  bad("ligne ~w : une sortie de ~p n'est jamais calculee", [L, H]) ; true ).

literal_ok(L, V) :- var(V), !, bad("ligne ~w : appel d'une variable", [L]).
literal_ok(L, \+ A) :- !,
    ( nonvar(A), A \= (\+ _), literal_ok(L, A) -> true ; bad("ligne ~w : negation refusee", [L]) ).
literal_ok(_, _ = _) :- !.
literal_ok(_, A) :- builtin(A), !.
literal_ok(_, A) :- sig(A, _, _, _), !.
literal_ok(L, A) :- A =.. [F,_,_], memberchk(F, [is,<,>,>=,=<,=:=,=\=]), !,
    bad("ligne ~w : ~p : employer les contraintes #=, #<, #>=...", [L, A]).
literal_ok(L, A) :- bad("ligne ~w : ~p est hors du langage", [L, A]).

memberchk_eq(X, [Y|Ys]) :- ( X == Y -> true ; memberchk_eq(X, Ys) ).

mode_vars(As, Ms, M, Vs) :-
    sel(As, Ms, M, Sel), term_variables(Sel, Vs).
sel([], [], _, []).
sel([A|As], [M0|Ms], M, S) :- ( M0 == M -> S = [A|S1] ; S = S1 ), sel(As, Ms, M, S1).

known(T, Known) :- term_variables(T, Vs), forall(member(V, Vs), memberchk_eq(V, Known)).

% Une contrainte attend que ses inconnues soient determinees, dans n'importe quel ordre
mode_step(L, A, k(K,P), k(K2,P2)) :-
    ( builtin(A) -> K1 = K, P1 = [A|P] ; mode_lit(L, A, K, K1), P1 = P ),
    settle(P1, K1, P2, K2).
settle(P, K, P2, K2) :-
    (   select(A, P, P1), determined(A, K) -> term_variables(K-A, K1), settle(P1, K1, P2, K2)
    ;   P2 = P, K2 = K ).
determined(A, K) :- known(A, K), !.
determined(A #= B, K) :-
    term_variables(A-B, Vs),
    findall(I, ( nth1(I, Vs, V), \+ memberchk_eq(V, K) ), [I]), nth1(I, Vs, X),
    poly(A-B, Ps), findall(M, ( member(M-_, Ps), term_variables(M, Ws), memberchk_eq(X, Ws) ), Ms),
    Ms = [[_]].

mode_lit(L, \+ A, K, K) :- !,
    ( known(A, K) -> true ; bad("ligne ~w : \\+ ~p porte sur une variable non liee", [L, A]) ).
mode_lit(L, X = Y, K, K1) :- !,
    ( ( known(X, K) ; known(Y, K) ) -> term_variables(K-X-Y, K1)
    ; bad("ligne ~w : ~p = ~p sans valeur connue", [L, X, Y]) ).
mode_lit(L, A, K, K1) :-
    sig(A, _, Ms, _), A =.. [_|As], mode_vars(As, Ms, +, In),
    ( known(In, K) -> term_variables(K-A, K1)
    ; bad("ligne ~w : une entree de ~p n'est pas liee", [L, A]) ).

% Types : l'environnement est une liste Var-Type
type_lit(L, \+ A, E, E1) :- !, type_lit(L, A, E, E1).
type_lit(L, X = Y, E, E1) :- !,
    (   type_of(X, E, T) -> type_term(L, T, Y, E, E1)
    ;   type_of(Y, E, T) -> type_term(L, T, X, E, E1)
    ;   bad("ligne ~w : type de ~p = ~p inconnu", [L, X, Y]) ).
type_lit(L, A, E, E1) :- builtin(A), !, A =.. [_,X,Y], arith(L, X, E, E0), arith(L, Y, E0, E1).
type_lit(L, A, E, E1) :- sig(A, _, _, Ts), type_atom(L, A, Ts, E, E1).
type_atom(L, A, Ts, E, E1) :- A =.. [_|As], foldl(type_term(L), Ts, As, E, E1).

type_of(X, E, T) :- var(X), member(V-T, E), V == X, !.
type_of(X, _, int) :- integer(X).

arith(L, X, E, E1) :- ( var(X) ; integer(X) ), !, type_term(L, int, X, E, E1).
arith(L, X, E, E1) :- compound(X), X =.. [F,A,B], memberchk(F, [+,-,*]), !,
    arith(L, A, E, E0), arith(L, B, E0, E1).
arith(L, X, _, _) :- bad("ligne ~w : calcul non permis : ~p", [L, X]).

type_term(L, T, X, E, E1) :- var(X), !,
    (   member(V-T0, E), V == X
    ->  ( T0 == T -> E1 = E ; bad("ligne ~w : une variable est a la fois ~p et ~p", [L, T0, T]) )
    ;   E1 = [X-T|E] ).
type_term(_, int, X, E, E) :- integer(X), !.
type_term(_, list(_), [], E, E) :- !.
type_term(L, list(T), [X|Xs], E, E2) :- !, type_term(L, T, X, E, E1), type_term(L, list(T), Xs, E1, E2).
type_term(L, T, X, E, E1) :- data_(T, Cs), !,
    functor(X, F, N), functor(C, F, N),
    ( memberchk(C, Cs) -> C =.. [_|Ts], X =.. [_|As], foldl(type_term(L), Ts, As, E, E1)
    ; bad("ligne ~w : ~p n'est pas une valeur de ~p", [L, X, T]) ).
type_term(_, T, X, E, E) :- T \= int, T \= list(_), atom(X), !.   % type ouvert : un atome
type_term(L, T, X, _, _) :- bad("ligne ~w : ~p n'est pas de type ~p", [L, X, T]).

% Stratification : aucun cycle ne traverse une negation
calls(P, Q, S) :- rule_(_, _, H, B), functor(H, N, A), P = N/A, member(X, B),
    ( X = (\+ Y) -> S = neg ; Y = X, S = pos ), sig(Y, pred, _, _), functor(Y, M, C), Q = M/C.
reaches(P, Q) :- reach_([P], [], R), memberchk(Q, R).
reach_([], R, R).
reach_([P|Ps], Seen, R) :-
    findall(Q, ( calls(P, Q, _), \+ memberchk(Q, Seen) ), Qs0), sort(Qs0, Qs),
    append(Qs, Seen, Seen1), append(Qs, Ps, Next), reach_(Next, Seen1, R).
check_strata :-
    forall(( calls(P, Q, neg), ( P == Q ; reaches(Q, P) ) ),
           err("~w depend de sa propre negation", [P])).

% Terminaison : un argument d'entree decroit strictement a chaque appel recursif
check_termination :-
    findall(P, ( sig_(P, pred, _, _), reaches(P, P) ), Ps),
    forall(member(P, Ps),
        (   calls(P, Q, _), Q \== P, reaches(Q, P)
        ->  err("~w : recursion mutuelle non prise en charge", [P])
        ;   sig_(P, pred, Ms, _), nth1(I, Ms, +), decreases(P, I) -> true
        ;   err("~w : aucun argument d'entree ne decroit, terminaison non prouvee", [P]) )).
decreases(N/A, I) :-
    forall(( functor(H, N, A), rule_(_, _, H, B), member(C, B), functor(C, N, A) ),
           ( arg(I, H, X), arg(I, C, Y), strict_subterm(Y, X) )).
strict_subterm(Y, X) :- compound(X), arg(_, X, Z), ( Z == Y ; strict_subterm(Y, Z) ), !.

check_formula(N, Hs, G) :-
    copy_term(Hs-G, Hs1-G1), maplist(literal_ok(N), Hs1), goal_ok(N, G1, Gs),
    append(Hs1, Gs, Ls), foldl(type_try(N), Ls, [], _).
goal_ok(_, false, []) :- !.
goal_ok(N, _^G, Ls) :- !, goal_ok(N, G, Ls).
goal_ok(N, (A,B), Ls) :- !, goal_ok(N, A, L1), goal_ok(N, B, L2), append(L1, L2, Ls).
goal_ok(N, G, [G]) :- literal_ok(N, G).
type_try(_, X = Y, E, E) :- \+ type_of(X, E, _), \+ type_of(Y, E, _), !.
type_try(N, A, E, E1) :- type_lit(N, A, E, E1).

% --- Preuves --------------------------------------------------------------
% Contexte : liste de h(Litteral, Etat), Etat = plain | ind | small | done.
% Les variables du contexte sont universelles. L'analyse de cas les unifie ;
% la preuve d'un but les gele d'abord en constantes.
limit(12).

check_claim(N, R) :-
    claim_(N, Name, (Hs :- G), T),
    (   catch(call_with_time_limit_(20, prove_claim(N, Hs, G, T)), stop(W), true)
    ->  ( var(W) -> format("PROUVE  ~w~n", [Name]), assertz(proved_(N, (Hs :- G))), R = true
        ; format("ECHEC   ~w : ~w~n", [Name, W]), R = false )
    ;   format("ECHEC   ~w : preuve non trouvee avec ~w~n", [Name, T]), R = false ).

:- use_module(library(time)).
call_with_time_limit_(S, G) :-
    catch(call_with_time_limit(S, G), time_limit_exceeded, throw(stop('temps depasse'))).

prove_claim(N, Hs, G, T) :- tactic(T, N, Hs, G), !.

tactic(auto, N, Hs, G) :- maplist([H,h(H,plain)]>>true, Hs, C), search(C, G, env(N, none)).
tactic(induction(I), N, Hs, G) :-
    ( nth1(I, Hs, A), sig(A, pred, _, _) -> true ; throw(stop('induction impossible sur cette hypothese')) ),
    findall(h(H,S), ( nth1(J, Hs, H), ( J =:= I -> S = ind ; S = plain ) ), C0),
    copy_ctx(C0, Hs, G, C, G1),
    search(C, G1, env(N, ih(I, (Hs :- G)))).
tactic(split(A), N, Hs, G) :- tactic(split(A, auto), N, Hs, G).
tactic(split(A, T), N, Hs, G) :-        % A ou non A : valable car tout termine
    literal_ok(N, A), negate(A, NA),
    append(Hs, [A], H1), append(Hs, [NA], H2),
    \+ \+ tactic(T, N, H1, G), \+ \+ tactic(T, N, H2, G).

% findall renomme les variables : on les relie a celles du but
copy_ctx(C0, Hs, G, C, G1) :-
    copy_term(Hs-G, Hs1-G1), maplist([h(_,S),H,h(H,S)]>>true, C0, Hs1, C).

negate(\+ A, A) :- !.
negate(A, B) :- comparison(A, B), !.
negate(A, \+ A).

search(C, G, Env) :- saturate(C, Env, 0, C1, St), ( St == closed -> true ; step(C1, G, Env) ).

step(C, G, Env) :- provable(C, G, Env), !.
step(C, G, Env) :-                       % analyse de cas sur une hypothese
    select_split(C, H, S, C1), !,
    ( S == plain -> S1 = plain ; S1 = small ),
    copy_term(C1-H-G, C2-H2-G2),
    forall(( copy_term(C2-H2-G2, C3-H3-G3), fresh_rule(H3, B, C3, G3) ),
           ( maplist({S1}/[L,h(L,S1)]>>true, B, New), append(C3, New, C4),
             search(C4, G3, Env) )).

fresh_rule(H, B, _, _) :- functor(H, N, A), functor(P, N, A), rule_(_, _, P, B), unify_with_occurs_check(H, P).

select_split(C, H, S, C1) :-
    append(Pre, [h(H,S)|Post], C), S \== done, nonvar(H), sig(H, pred, _, _),
    functor(H, N, A), count_done(C, N/A, K), limit(M), K < M, !,
    append(Pre, [h(H,done)|Post], C1).
count_done(C, N/A, K) :- aggregate_all(count, ( member(h(H,done), C), functor(H, N, A) ), K).

% Consequences immediates : egalites, fonctions, hypothese de recurrence
saturate(_, _, K, _, _) :- K > 60, !, throw(stop('saturation')).
saturate(C, Env, K, C2, St) :-
    (   contradiction(C, Env) -> St = closed
    ;   consequence(C, Env, X, Y)
    ->  ( unify_with_occurs_check(X, Y) -> K1 is K+1, saturate(C, Env, K1, C2, St) ; St = closed )
    ;   new_fact(C, Env, F) -> K1 is K+1, saturate([h(F,plain)|C], Env, K1, C2, St)
    ;   C2 = C, St = open ).

consequence(C, _, X, Y) :- member(h(L,_), C), nonvar(L), L = (X = Y), X \== Y.
consequence(C, _, X, Y) :- member(h(L1,_), C), nonvar(L1), L1 = (X #= E1), var(X),
    member(h(L2,_), C), nonvar(L2), L2 = (Y #= E2), E1 == E2, X \== Y.
consequence(C, Env, X, Y) :- lemma(C, Env, X = Y), X \== Y.
new_fact(C, Env, F) :- lemma(C, Env, F), F \= (_ = _), F \= (_^_), F \= (_,_), F \== false,
    ground_in(F, C), \+ ( member(h(L,_), C), L == F ).
ground_in(F, C) :- term_variables(F, Vs), term_variables(C, Ws), forall(member(V, Vs), memberchk_eq(V, Ws)).

% Instances utilisables : theoremes deja prouves, et hypothese de recurrence.
% On filtre sur un contexte gele, pour ne jamais lier une variable universelle.
lemma(C, Env, G) :-
    term_variables(C, Vs), copy_term(C-Vs, Cf-Vf), freeze_(Vf, 0),
    lemma_(Cf, Env, Gf), thaw(Gf, Vs, G).
lemma_(C, _, G) :- proved_(_, R), copy_term(R, (Hs :- G)), Hs \== [], match_all(Hs, C).
lemma_(C, env(_, ih(I, R)), G) :-
    copy_term(R, (Hs :- G)), nth1(I, Hs, A, Rest),
    member(h(L, small), C), unify_with_occurs_check(A, L), match_all(Rest, C).
match_all([], _).
match_all([H|Hs], C) :- member(h(L,_), C), unify_with_occurs_check(H, L), match_all(Hs, C).

thaw(T, _, T) :- var(T), !.
thaw('$c'(N), Vs, V) :- integer(N), nth0(N, Vs, V0), !, V = V0.
thaw(T, Vs, U) :- compound(T), !, T =.. [F|As], thaw_all(As, Vs, Bs), U =.. [F|Bs].
thaw(T, _, T).
thaw_all([], _, []).
thaw_all([A|As], Vs, [B|Bs]) :- thaw(A, Vs, B), thaw_all(As, Vs, Bs).

contradiction(C, Env) :- member(h(L,_), C), L == false, Env = Env.
contradiction(C, Env) :- lemma(C, Env, G), G == false.
contradiction(C, Env) :- member(h(L,_), C), nonvar(L), L = (\+ A), provable(C, A, Env).
contradiction(C, _) :- constraints(C, Ls), Ls \== [], absurd(Ls).

constraints(C, Ls) :- findall(I, ( nth1(I, C, h(L,_)), nonvar(L), comparison(L, _) ), Is), pick(Is, C, Ls).
pick([], _, []).
pick([I|Is], C, [L|Ls]) :- nth1(I, C, h(L,_)), pick(Is, C, Ls).

% --- Arithmetique ---------------------------------------------------------
% absurd(Ls) : les contraintes n'ont aucune solution. Chaque produit est traite
% comme une inconnue, puis clpq decide sur les rationnels : sur, mais incomplet.
absurd(Ls) :- maplist(relation, Ls, Rs), \+ satisfiable(Rs).

relation(A #=  B, eq-P) :- poly(A-B, P).
relation(A #\= B, ne-P) :- poly(A-B, P).
relation(A #=< B, le-P) :- poly(A-B, P).
relation(A #>= B, le-P) :- poly(B-A, P).
relation(A #<  B, le-P) :- poly(A-B+1, P).
relation(A #>  B, le-P) :- poly(B-A+1, P).

satisfiable(Rs) :-
    monomials(Rs, [], Ms), length(Ms, N), length(Xs, N),
    msort_ne(Rs, Rs1), post_all(Rs1, Ms, Xs).
msort_ne(Rs, Out) :- split_ne(Rs, A, B), append(A, B, Out).    % les #\= en dernier
split_ne([], [], []).
split_ne([R|Rs], A, B) :- ( R = ne-_ -> B = [R|B1], A = A1 ; A = [R|A1], B = B1 ), split_ne(Rs, A1, B1).
monomials([], Ms, Ms).
monomials([_-P|Rs], Ms, Out) :- mono_(P, Ms, Ms1), monomials(Rs, Ms1, Out).
mono_([], Ms, Ms).
mono_([M-_|P], Ms, Out) :- ( ( M == [] ; memberchk_eq(M, Ms) ) -> Ms1 = Ms ; Ms1 = [M|Ms] ), mono_(P, Ms1, Out).
post_all([], _, _).
post_all([R-P|Rs], Ms, Xs) :- linear(P, Ms, Xs, E), post(R, E), post_all(Rs, Ms, Xs).
post(eq, E) :- {E = 0}.
post(le, E) :- {E =< 0}.
post(ne, E) :- {E =< -1}.
post(ne, E) :- {E >= 1}.
linear([], _, _, 0).
linear([M-K|P], Ms, Xs, E+T) :- ( M == [] -> T = K ; T = K*X, assoc_eq(M, Ms, Xs, X) ), linear(P, Ms, Xs, E).
assoc_eq(M, [M1|Ms], [X1|Xs], X) :- ( M == M1 -> X = X1 ; assoc_eq(M, Ms, Xs, X) ).

% Polynome : liste triee Monome-Coefficient ; un monome est une liste triee d'inconnues
poly(X, [[X]-1]) :- var(X), !.
poly(N, P) :- integer(N), !, ( N =:= 0 -> P = [] ; P = [[]-N] ).
poly('$v'(E), P) :- !, poly(E, P).
poly(A+B, P) :- !, poly(A, PA), poly(B, PB), append(PA, PB, L), collect(L, P).
poly(A-B, P) :- !, poly(A, PA), poly(-1*B, PB), append(PA, PB, L), collect(L, P).
poly(A*B, P) :- !, poly(A, PA), poly(B, PB), times(PA, PB, L), collect(L, P).
poly(C, [[C]-1]) :- unknown(C).
unknown('$c'(_)).
unknown('$s'(_)).
times([], _, []).
times([M-K|A], B, L) :- times1(B, M, K, L1), times(A, B, L2), append(L1, L2, L).
times1([], _, _, []).
times1([M2-K2|B], M, K, [M3-K3|L]) :- append(M, M2, M0), msort(M0, M3), K3 is K*K2, times1(B, M, K, L).
collect(L, P) :- keysort(L, S), collect_(S, P).
collect_([], []).
collect_([M-K|L], P) :- same(L, M, K, K1, L1), ( K1 =:= 0 -> P = P1 ; P = [M-K1|P1] ), collect_(L1, P1).
same([M2-K2|L], M, K, K1, L1) :- M2 == M, !, K0 is K+K2, same(L, M, K0, K1, L1).
same(L, _, K, K, L).

% But arithmetique : son contraire est absurde dans le contexte
numeric(X, _) :- ( integer(X) ; nonvar(X), X = '$v'(_) ), !.
numeric(X, Ls) :- nonvar(X), unknown(X), term_to_list(Ls, Xs), memberchk_eq(X, Xs).
term_to_list(T, Xs) :- findall(S, ( sub_term(S, T), nonvar(S), unknown(S) ), Xs).
entailed(G, C) :- comparison(G, NG), constraints(C, Ls), absurd([NG|Ls]).

% Prouver un but : resolution sur contexte, theoremes et regles
provable(C, G, Env) :-
    \+ \+ ( strip_ex(G, Ex, G1), term_variables(C-G1, Vs0),
            exclude({Ex}/[V]>>memberchk_eq(V, Ex), Vs0, Vs), freeze_(Vs, 0),
            solve(G1, C, Env, 6) ).
strip_ex(G, [], G) :- var(G), !.
strip_ex(X^G, Ex, G1) :- !, strip_ex(G, Ex0, G1), term_variables(X, Xs), append(Xs, Ex0, Ex).
strip_ex(G, [], G).
freeze_([], _).
freeze_(['$c'(N)|Vs], N) :- N1 is N+1, freeze_(Vs, N1).

solve(_, _, _, D) :- D < 0, !, fail.
solve(false, _, _, _) :- !, fail.
solve((A,B), C, E, D) :- !, solve(A, C, E, D), solve(B, C, E, D).
solve(X = Y, C, _, _) :- !,
    (   unify_with_occurs_check(X, Y)
    ;   constraints(C, Ls), numeric(X, Ls), numeric(Y, Ls), entailed(X #= Y, C) ).
solve(G, C, _, _) :- member(h(L,_), C), unify_with_occurs_check(G, L).
solve(G, C, E, D) :- E = env(_, _), lemma_goal(C, E, G, D).
solve(\+ A, C, E, D) :- !, ground(A), refute(A, C, E, D).
solve(X #= Ex, _, _, _) :- var(X), !, ground(Ex), X = '$v'(Ex).       % temoin calcule
solve(G, C, _, _) :- comparison(G, _), !, ground(G), entailed(G, C).
solve(G, C, E, D) :- sig(G, pred, _, _), D1 is D-1, D1 >= 0,
    functor(G, N, A), functor(H, N, A), rule_(_, _, H, B), unify_with_occurs_check(G, H),
    partition([X]>>comparison(X, _), B, Cs, As), append(As, Cs, B1),   % calculs en dernier
    solve_all(B1, C, E, D1).
solve_all([], _, _, _).
solve_all([G|Gs], C, E, D) :- solve(G, C, E, D), solve_all(Gs, C, E, D).

% Un temoin fourni par un theoreme d'existence est une constante inconnue
lemma_goal(C, E, G, _) :- lemma(C, E, F), strip_ex(F, Ex, F1), skolem(Ex),
    conj_member(F2, F1), F2 \= (_ = _), F2 \== false, unify_with_occurs_check(G, F2).
skolem([]).
skolem(['$s'(N)|Vs]) :- gensym(sk, N), skolem(Vs).

% non A : aucune regle ne peut conclure A dans ce contexte. Une constante gelee
% represente une valeur quelconque : on ecarte une regle seulement si elle est
% incompatible pour toutes les valeurs, ou si une de ses premisses est fausse.
refute(A, C, E, D) :- sig(A, pred, _, _), D1 is D-1, D1 >= 0,
    unfreeze(A, A1),
    forall(( functor(A, N, K), functor(H, N, K), rule_(_, _, H, B),
             \+ \+ unify_with_occurs_check(A1, H) ),
           ( unify_with_occurs_check(A, H), member(L, B), ground(L),
             negate(L, NL), solve(NL, C, E, D1) )).
unfreeze(A, B) :- unfreeze(A, [], _, B).
unfreeze(T, M, M, T) :- var(T), !.
unfreeze(T, M, M1, V) :- ( T = '$c'(_) ; T = '$s'(_) ; T = '$v'(_) ), !,
    ( member(K-V0, M), K == T -> V = V0, M1 = M ; M1 = [T-V|M] ).
unfreeze(T, M, M1, U) :- compound(T), !, T =.. [F|As], foldl([A,B,X,Y]>>unfreeze(A, X, Y, B), As, Bs, M, M1), U =.. [F|Bs].
unfreeze(T, M, M, T).
