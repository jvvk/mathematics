isz(t,y)={my(S); if(!issquare((t+1)*y^2-t,&S),return(0)); ((S-t)%(t+1)==0) || ((-S-t)%(t+1)==0)};
\\ Direct search beyond Table 1: no t-number for 150 < t <= 4*10^5 with |x| <= 40.
\\ y = x^2 + t(x+1)^2 is a t-number iff y > 1 and (t+1)z^2 + 2tz + t - y^2 = 0 has an integer root z:
\\ (t+1)y^2 - t = S^2 and (S - t) or (-S - t) divisible by t + 1.
\\ Prints SEARCH PASS on success; a FAIL line and exit 1 otherwise.
search(T,X)={
  my(hits=List());
  for(x=-X,X, if(x==-1,next);
    for(t=151,T, my(y=x^2+t*(x+1)^2);
      if(y>1 && isz(t,y), listput(hits,[t,y,x]))));
  if(#hits, print("FAIL search: ",Vec(hits)); quit(1));
  print("SEARCH PASS 150 < t <= ",T,", |x| <= ",X);
}
\\ control: the same test finds every row of Table 1 with |x| <= 40
ctrl()={
  my(S=List());
  for(x=-40,40, if(x==-1,next); for(t=1,150, my(y=x^2+t*(x+1)^2);
    if(y>1 && isz(t,y), listput(S,[t,y]))));
  S=vecsort(Vec(S),,8);
  if(S!=[[1,5],[2,41],[4,89],[5,29],[7,11],[7,781],[9,13],[17,21],[17,441],[77,309]],
    print("FAIL control: ",S); quit(1));
}
iferr(ctrl(); search(400000,40), E, print("FAIL error: ", E); quit(1));
quit(0);
