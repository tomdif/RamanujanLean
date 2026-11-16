\\ Weight r+5 target of the theta cycle for odd r.
\\ 3 !| r : level 6, (u2,u3) = ((8/r) 2^{(r+3)/2}, (12/r) 3^{(r+3)/2}); target newform class (w2,w3)=(-(8/r),-(12/r)).
\\ 3 | r  : level 2, u2 = (8/m) 2^{(r+3)/2}, m=r/3; target newform class w2=-(8/m).
default(nbthreads,1);
blocks(U2,U3)={my(n=#U2, A=U2+7*U3, P=charpoly(A), F=factor(P), out=List());
  for(i=1,#F~, my(g=F[i,1], e=F[i,2], Kb=matker(subst(g,'x,A)^e), d=#Kb, R2, R3);
    R2=matsolve(Kb, U2*Kb); R3=matsolve(Kb, U3*Kb);
    listput(out,[charpoly(R2), charpoly(R3), d]));
  Vec(out)};
run(r)={my(K=r+5, N=if(r%3,6,2), m=if(r%3,r,r/3), u2=kronecker(8,m)*2^((r+3)/2), u3=kronecker(12,r)*3^((r+3)/2));
  print("==== r=",r,"  weight ",K," level ",N,"  u2=",u2, if(N==6,Str("  u3=",u3),""));
  foreach([1,4],sp, my(mf=mfinit([N,K],sp), U2=mfheckemat(mf,2), U3=if(N==6,mfheckemat(mf,3),matid(#U2)), B, G=0, bad=1);
    if(#U2==0, print("  space ",sp," dim 0"); next);
    B=blocks(U2,U3);
    for(i=1,#B, my(v2=subst(B[i][1],'x,u2), v3=if(N==6,subst(B[i][2],'x,u3),v2), g=gcd(v2,v3));
      bad=lcm(bad,g); if(sp==1, print("   block dim ",B[i][3],": charpoly U2 ",B[i][1],(N==6)*0,"  gcd(P2(u2),P3(u3)) = ",factor(g))));
    print("  space ",if(sp==1,"cusp","full")," dim ",#U2," : exceptional primes (block gcd) = ",factor(bad)[,1]~));
  \\ newforms in the exact target class
  my(mf=mfinit([N,K],0), Bf, al2, al3, F, found=0);
  if(mfdim(mf)>0, Bf=mfeigenbasis(mf); al2=mfatkineigenvalues(mf,2); al3=if(N==6,mfatkineigenvalues(mf,3),0); F=mffields(mf);
    for(i=1,#Bf, my(w2=al2[i][1], w3=if(N==6,al3[i][1],0), inclass=(w2==-kronecker(8,m)) && (N==2 || w3==-kronecker(12,r)));
      my(c=mfcoefs(Bf[i],5)); print("  newform ",i," deg ",poldegree(F[i])," (w2,w3)=(",w2,",",w3,") a2=",c[3]," a3=",c[4], if(inclass,"   <== TARGET CLASS",""));
      if(inclass, found++)));
  print("  target-class newforms: ",found);}
foreach([1,3,5,7,9,11,13,15,17,19,21,23],r, run(r));
