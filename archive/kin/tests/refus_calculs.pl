:- use_module('../kin').
:- pred m(+int,-int).
m(X,Y) :- Y #>= X.
:- pred k(+int,-int).
k(X,Y) :- X*Y #= 0.
:- pred w(+int,-int).
w(X,Y) :- Y is X+1.
