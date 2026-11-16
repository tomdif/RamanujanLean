read("yangclass.gp");
{forstep(s=1,23,2, for(lam=2,17, my(kp=lam+(s+1)/2, R); if(kp%2, next); R=ident(s,lam); if(R===0, print("s=",s," lam=",lam," dim0"); next);
  print("s=",s," lam=",lam," dim=",R[1]," eps=",R[2],",",R[3]," matches=",R[4])));}
