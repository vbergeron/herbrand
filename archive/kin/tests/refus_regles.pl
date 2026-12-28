:- use_module('../kin').
:- open e(n, n).
:- pred cut(+n, -int).
cut(X, 1) :- e(X, _), !.
:- pred neg(+n).
neg(X) :- \+ e(X, _).
:- pred self(+n).
self(X) :- \+ self(X).
:- pred loop(+n, -n).
loop(X, Y) :- e(X, Z), loop(Z, Y).
:- pred free(+n, -n).
free(_, _).
:- pred typ(+n, -int).
typ(X, Y) :- e(X, Y).
