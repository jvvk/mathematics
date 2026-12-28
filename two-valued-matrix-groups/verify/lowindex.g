Read("gens.g"); G:=Group(gens);; Print("order ",Size(G)," = ",Factors(Size(G)),"\n");
Print("z central, order 2, in G: ",z in G and Order(z)=2 and ForAll(gens,g->g*z=z*g),"\n");
Print("degree of action on orbit of point 1: ",Length(Orbit(G,1)),"  point stabiliser avoids z: ",not z in Stabilizer(G,1),"\n");
# every subgroup of index <= 64 is reached through maximal subgroups; does any avoid z?
seen:=[];; todo:=[G];; found:=false;; cnt:=0;;
while todo<>[] do K:=Remove(todo);; cnt:=cnt+1;;
  if not z in K then found:=true; Print("AVOIDS z at index ",Index(G,K),"\n"); break; fi;
  for M in MaximalSubgroupClassReps(K) do if Index(G,M)<=LIM then
    if not ForAny(seen,S->Size(S)=Size(M) and IsConjugate(G,S,M)) then Add(seen,M); Add(todo,M); fi; fi; od;
od;
Print("limit ",LIM,": subgroup classes examined ",cnt,", any avoiding z: ",found,"\n"); QUIT;
