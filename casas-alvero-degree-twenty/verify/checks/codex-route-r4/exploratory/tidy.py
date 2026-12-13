from pathlib import Path
extra=Path('exploratory')
extra.mkdir(exist_ok=True)
for f in """a17 a172 a173 ab adjdbl all11 bign bools boundary branch9 build13 change11 changes create2 dbl13 dependencies diag diagdeep eq exceptions17 exceptquick ext17 extra extra3 filters finish11 gen13 hom17 inn inn2 inspect17 inspect7 integrate j12extra j2deep j9 join jthirteen keep17 later later17 lex lj lowdeep more2 nine17 p13 p17deep p17rat partial parts17 patch17 piv polish prod11 proj2 proj3 project q2 qq17 quad rchk repadd revise s13 s17 s5 slopes small smallchecks special t13 t13b t13c t13d test17low tests tiny tiny17 tools7 try2 u2 updateunit validate finalnote tidy""".split():
 p=Path(f+'.py')
 if p.exists():p.rename(extra/p.name)
for p in [*Path('.').glob('rur*.txt'),*Path('.').glob('*.out'),*[Path(f) for f in ('note23.txt','note25.txt','note26.txt','appendix.md')]]:
 if p.name not in ('reproduce.out','audit.out','checkdiv.out') and p.exists():p.rename(extra/p.name)
