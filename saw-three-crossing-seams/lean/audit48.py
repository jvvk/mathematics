"""Capture verify.py's arithmetic using strictly read-only kernel cache lookups."""
import contextlib
import io
import sys
from pathlib import Path

code = Path('given/r2code')
script = (code / 'verify.py').read_text()
# Remove the cache creation, C++ fallback, and progress writes. Leave the
# verifier's key computation, arithmetic, assertions and stdout unchanged.
script = script.replace('cache.mkdir(exist_ok=True)', 'assert cache.is_dir()')
start = script.index('        if not path.exists():')
end = script.index('        z=list(map(int,path.read_text()')
script = script[:start] + '        assert path.is_file(),key\n' + script[end:]
start = script.index('        with open(cache/')
end = script.index('    return check(result)')
script = script[:start] + '        keys.append(key)\n' + script[end:]
assert 'subprocess.' not in script
script = script.replace('z=operator(d,v)', 'z=operator(d,v)\n    saved.append((d,v,z))')
script = script.replace('    return z\nscore', '    results.append(z)\n    return z\nscore')

saved, keys, results = [], [], []
argv = sys.argv
sys.argv = ['verify', 'tables48', str(code / 'trial48.txt'), str(code / 'checked48'), '17', '10', '7']
try:
    with contextlib.redirect_stdout(io.StringIO()) as out:
        exec(script)
finally:
    sys.argv = argv
    workers.shutdown()

certificate = out.getvalue().encode()
assert certificate == Path('given/certificate48.txt').read_bytes()
assert len(saved) == len(results) == 110
assert len(set(keys)) == 220 and set(keys) == {p.name for p in cache.iterdir() if p.name != 'progress.log'}
assert [s.split()[-1] for s in (cache / 'progress.log').read_text().splitlines()] == keys * 2
print('B1', *map(sum, B[1]), 'C1(1,1)', C[1][0][0], C[1][1][0])
print('V7(1,1)', V[7][0][0], V[7][1][0], 'K1u(1,1)', K[1][0][0], K[1][1][0])
print('matched 220/220 keys and both progress passes, certificate identical', len(certificate), 'bytes')
slacks = [s*S + factor*(y-x) for x, y, s in zip(u, lower, source[0])]
print('min u,v,y', min(u), min(source[0]), min(lower))
i = slacks.index(min(slacks))
print('min slack', min(slacks), 'gaps', i//48+1, i%48+1, 'u,v,y', u[i], source[0][i], lower[i])
print('sum v y', sum(source[0]), sum(lower))
print('zero lower endpoints F T V K', *[sum(x == 0 for a in seq for x in a[0])
      for seq in [F[1:], results, V.values(), K.values()]])
print('S factor m z', S, factor, score[0][0], bonus[0][0])
print('surplus', value-S*S)
