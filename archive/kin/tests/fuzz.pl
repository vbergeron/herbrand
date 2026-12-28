% Enonces aleatoires : tout enonce prouve est teste sur tous les petits mondes.
% swipl tests/fuzz.pl -- [nombre] [graine]
:- use_module('../kin').
:- use_module(library(random)).
:- use_module(library(time)).
:- set_prolog_flag(verbose, silent).
:- prolog_load_context(directory, D), assertz(source_dir(D)).
param(I, D, V) :- current_prolog_flag(argv, As), ( nth1(I, As, A), atom_number(A, V) -> true ; V = D ).
load :- with_output_to(string(_), (source_dir(Dir), atom_concat(Dir,'/faux.pl',F), kin:check(F))), retractall(kin:proved_(_,_)),
  forall(kin:rule_(_,_,H,B), (foldr_(B,T), assertz((H:-T)))).
foldr_([],true). foldr_([X],X) :- !. foldr_([X|Xs],(X,T)) :- foldr_(Xs,T).
:- dynamic a/1, b/2.
lit(v(X,Y,N,M), L) :- random_member(L0, [a(C),b(C,D),q(C),p(C,I),p(C,1),p(C,2),r(I,J),s(C,I),s(C,1),I#>=50,I#<50,I#=J+1,I+J#>50,I#=<J,I#\=J,C=D,C=rouge,C=bleu,I=J,I=0,\+a(C),\+b(C,D),\+q(C),\+p(C,1),\+s(C,1),\+p(C,I)]),
  L=L0, random_member(C,[X,Y]), random_member(D,[X,Y]), random_member(I,[N,M]), random_member(J,[N,M]).
goal(V, G) :- random(R), ( R<0.08 -> G=false ; R<0.2, V=v(_,_,_,_) -> lit(v(X1,Y1,N1,M1),G1), term_variables(G1,Vs), (Vs=[Z|_]->true;Z=_), V=v(X1b,Y1b,N1b,M1b), ex(Z,v(X1,Y1,N1,M1),v(X1b,Y1b,N1b,M1b)), G=Z^G1 ; lit(V,G)).
ex(Z,v(A,B,C,D),v(E,F,G,H)) :- u(Z,A,E),u(Z,B,F),u(Z,C,G),u(Z,D,H).
u(Z,A,E) :- (Z==A->true;A=E).
world(As,Bs) :- sub([rouge,bleu],As), sub([rouge-rouge,rouge-bleu,bleu-rouge,bleu-bleu],Bs).
sub([],[]). sub([X|Xs],[X|Y]) :- sub(Xs,Y). sub([_|Xs],Y) :- sub(Xs,Y).
val(v(X,Y,N,M)) :- c(X),c(Y),i(N),i(M).
c(rouge). c(bleu). i(0). i(1). i(2). i(5). i(49). i(50).
holds(false) :- !, fail.
holds(Z^G) :- !, ( member(Z,[rouge,bleu,0,1,2,3,5,6,48,49,50,51]), catch(G,_,fail) -> true ).
holds(G) :- G -> true.
counter(V,Hs,G,As,Bs) :- world(As,Bs), retractall(a(_)),retractall(b(_,_)),
  forall(member(A,As),assertz(a(A))),forall(member(P-Q,Bs),assertz(b(P,Q))),
  val(V), forall(member(H,Hs),holds(H)), \+ holds(G), !.
one(I) :- V=v(_,_,_,_), random_between(0,3,K), length(Hs,K), maplist(lit(V),Hs), goal(V,G),
  T0=[auto,split(L)], lit(V,L), random_member(T,T0),
  ( catch(call_with_time_limit(3,kin:prove_claim(I,Hs,G,T)),_,fail) -> P=1 ; P=0 ),
  ( \+ counter(V,Hs,G,_,_) -> Q=1 ; Q=0 ),
  atomic_list_concat([c,P,Q],K0), nb_getval(K0,X9), X1 is X9+1, nb_setval(K0,X1),
  ( P=1,Q=0 -> print(unsound(Hs,G,T)),nl ; true ).
:- initialization((param(1,1500,Count), param(2,2026,Seed), set_random(seed(Seed)), load, forall(member(K,[c00,c01,c10,c11]),nb_setval(K,0)),
  forall(between(1,Count,I), ignore(\+ \+ one(I))),
  forall(member(P-Q,[1-1,1-0,0-1,0-0]),(atomic_list_concat([c,P,Q],K1),nb_getval(K1,X),format("prouve=~w vrai=~w : ~w~n",[P,Q,X]))), halt)).
