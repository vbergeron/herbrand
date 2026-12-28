:- use_module('../kin').
:- open e(n, n).
:- pred self(+n).
self(X) :- \+ self(X).
:- pred loop(+n, -n).
loop(X, Y) :- e(X, Z), loop(Z, Y).
