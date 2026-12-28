:- ['../remise.pl'].
:- assertz(client(ann,vip)), assertz(client(bob,standard)),
   assertz(commande(1,ann,[ligne(2,10),ligne(1,40)])), assertz(commande(2,bob,[ligne(1,12)])).
q(G) :- forall((call(G), copy_term(G,G1,Gs)), (print(G1), (Gs==[]->true;write('   avec '),print(Gs)), nl)).
:- q(facture(_,_,_,_)).
:- q(facture(_,_,_,0)).
:- q(port(_,5)).
:- q(total([ligne(_,10)],50)).
:- q((Q #> 0, P #> 0, total([ligne(Q,P)],6), label([Q,P]))).
