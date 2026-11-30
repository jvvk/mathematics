import subprocess,time
from pathlib import Path
start=time.monotonic();rows=Path('faces.txt').read_text().splitlines(True)
for dimension in ('0','1','2'):
    index=next(i for i,s in enumerate(rows) if s.startswith(dimension+';'))
    modified=rows[:index]+rows[index+1:] if dimension!='2' else rows+[rows[index]]
    fixture=Path('bad_cover_fixture.txt');fixture.write_text(''.join(modified))
    p=subprocess.run(['nice','-n','10','python3','verify_cover.py',str(fixture)],capture_output=True,text=True)
    assert p.returncode==1 and 'AssertionError' in p.stderr,(dimension,p.returncode,p.stderr[-300:])
    print(('remove' if dimension!='2' else 'duplicate')+' dimension '+dimension+': REJECTED; '+p.stderr.strip().splitlines()[-1],flush=True)
fixture.unlink()
print('COVER CORRUPTION TESTS PASS seconds',round(time.monotonic()-start,3))
