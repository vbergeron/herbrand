:- use_module(kin).

:- data segment = vip ; standard.
:- data ligne = ligne(int, int).          % quantite, prix unitaire

% Faits dynamiques : la seule porte vers l'exterieur
:- open client(personne, segment).
:- open commande(numero, personne, list(ligne)).

:- pred remise(+personne, -int).
remise(C, 10) :- client(C, vip).
remise(C, 0)  :- client(C, standard), \+ client(C, vip).

:- pred total(+list(ligne), -int).
total([], 0).
total([ligne(Q, P)|Ls], T) :- T #= Q * P + T0, total(Ls, T0).

:- pred port(+int, -int).
port(T, 0) :- T #>= 50.
port(T, 5) :- T #< 50.

:- pred facture(+numero, -int, -int, -int).
facture(N, T, R, F) :- commande(N, C, Ls), total(Ls, T), remise(C, R), port(T, F).

% Construire une liste est permis : la recursion decroit sur le premier argument
:- pred concat(+list(ligne), +list(ligne), -list(ligne)).
concat([], Ys, Ys).
concat([X|Xs], Ys, [X|Zs]) :- concat(Xs, Ys, Zs).

:- claim remise_unique ::   remise(C, X), remise(C, Y) => X = Y.
:- claim total_unique ::    total(L, X), total(L, Y) => X = Y by induction(1).
:- claim port_unique ::     port(T, X), port(T, Y) => X = Y.
:- claim port_total ::      F^port(T, F) by split(T #>= 50).
:- claim remise_totale ::   client(C, standard) => R^remise(C, R) by split(client(C, vip)).
:- claim vip_dix ::         remise(C, 0) => \+ client(C, vip).
:- claim concat_unique ::   concat(A, B, X), concat(A, B, Y) => X = Y by induction(1).
:- claim concat_nil ::      concat(A, [], X) => X = A by induction(1).
:- claim facture_unique ::
     commande(N, C1, L1), commande(N, C2, L2), C1 = C2, L1 = L2,
     total(L1, T1), total(L2, T2) => T1 = T2.
:- claim port_borne   ::  port(_, F) => F #>= 0, F #=< 5.
:- claim total_existe  ::  total(L, _) => T^total([ligne(2, 10)|L], T).
:- claim total_positif ::  total([ligne(Q, 10)], T), Q #>= 1 => T #>= 10.
:- claim total_concat  ::  concat(A, B, C), total(A, X), total(B, Y), total(C, Z) => Z #= X + Y by induction(1).
