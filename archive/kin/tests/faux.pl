:- use_module('../kin').
:- data couleur = rouge ; bleu.
:- open a(couleur).
:- open b(couleur, couleur).
:- pred p(+couleur, -int).
p(X, 1) :- a(X).
p(X, 2) :- b(X, _).
:- pred q(+couleur).
q(rouge).
:- pred r(+int, -int).
r(T, 0) :- T #>= 50.
r(T, 5) :- T #=< 50.
:- pred s(+couleur, -int).
s(X, 1) :- \+ q(X).
:- pred len(+list(couleur), -int).
len([], 0).
len([_|L], N) :- len(L, M), N #= M + 1.
:- claim f1 :: p(X, A), p(X, B) => A = B.
:- claim f2 :: \+ q(X).
:- claim f3 :: r(T, A), r(T, B) => A = B.
:- claim f4 :: a(X) => a(Y).
:- claim f5 :: a(X), b(X, Y) => a(Y).
:- claim f6 :: s(X, N).
:- claim f7 :: len(L, N), len(K, N) => L = K by induction(1).
:- claim f8 :: q(X) => false.
:- claim f9 :: r(T, A) => A = 0 by split(T #>= 50).
:- claim f10 :: b(X, Y) => X = Y.
:- claim f11 :: N^p(X, N).
:- claim f12 :: p(X, N) => p(X, 1).
:- claim f13 :: len(L, N), len(K, N) => false by induction(1).
:- claim ok1 :: a(X) => N^p(X, N).
:- claim f14 :: a(X) => p(X, 2).
:- claim ok2 :: q(X), s(X, _) => false.
:- claim ok3 :: a(X) => \+ s(rouge, 1).
:- claim f15 :: r(T, A), T #> 50 => A #= 5.
:- claim ok4 :: r(T, A), T #> 50 => A #= 0.
:- claim f16 :: len(L, N) => N #> 0 by induction(1).
:- claim ok5 :: len(L, N) => N #>= 0 by induction(1).
