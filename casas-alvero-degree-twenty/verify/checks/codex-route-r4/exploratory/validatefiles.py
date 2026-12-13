import ast,re
from pathlib import Path
n=Path('NOTE_CORE.md').read_text()
r=Path('reproduce.py').read_text()
compile(r,'reproduce.py','exec')
for pattern,doc in [(r'\*\*Check (\d+)\.',n),(r"passed\('Check (\d+),",r)]:
 assert sorted(map(int,re.findall(pattern,doc)))==list(range(1,28))
for log in ['check10','check9','check8','check7','fresh','middle','order11','exceptional','last2','last13']:
 text=Path(log+'.log').read_text()
 assert text and 'Traceback' not in text and 'AssertionError' not in text
assert n.count('\\[')==n.count('\\]') and n.count('$')%2==0
print('PASS 27 checks indexed, 10 logs, paired math delimiters')
