from pathlib import Path
import argparse
import hashlib
import json
import re


HERE = Path(__file__).resolve().parent
ARCHIVE = 'lean_borsuk_sources.txt'
ARCHIVE_SHA256 = '53ba529835ed7dc486a76706f42b94f8a616dd84865aa905b03d3d2ca72daf47'
LOCK_SHA256 = 'ab39bc4ad87d842daf285bcd2018cf310046f8397b93d59cfd59c6392e8682d1'
FILES = {
    'lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'BorsukCov.lean',
    'BorsukCov/CovarianceLemma.lean', 'BorsukCov/LowerLayer.lean',
    'BorsukCov/Cones.lean', 'BorsukCov/MainTheorems.lean', 'BorsukCov/JungContact.lean',
}
BLOCK = re.compile(
    rb'=== BEGIN FILE: (?P<name>[^ ]+) \(SHA256: (?P<sha>[0-9a-f]{64})\) ===\n'
    rb'(?P<body>.*?)\n=== END FILE: (?P=name) ===', re.DOTALL,
)
EDITS = {
    150: ('simpa [revVec, Fin.revPerm_apply] using ha.trans hb.symm',
          'rw [ha, \u2190 hb]; congr 1'),
    235: ("simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, \u03c1', Equiv.Perm.mul_apply] at hab",
          "dsimp only [S'] at hab; rw [Finset.mem_filter] at hab; simp only [Finset.mem_univ, true_and, \u03c1', Equiv.Perm.mul_apply] at hab"),
}


def check(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'Wrong SHA-256 for {name}')


def sources():
    data = (HERE / ARCHIVE).read_bytes()
    check(data, ARCHIVE_SHA256, ARCHIVE)
    result = {}
    for match in BLOCK.finditer(data):
        name = match['name'].decode('ascii')
        if name not in FILES or name in result:
            raise ValueError(f'Unexpected file {name}')
        check(match['body'], match['sha'].decode('ascii'), name)
        result[name] = match['body']
    if set(result) != FILES:
        raise ValueError('Missing source file')
    return result


def adapt(files):
    for name in ['lean-toolchain', 'lakefile.toml']:
        if files[name].count(b'v4.32.0') != 1:
            raise ValueError(f'Version mismatch in {name}')
        files[name] = files[name].replace(b'v4.32.0', b'v4.33.1')
    lock = (HERE / 'lake-manifest-v433.json').read_bytes()
    check(lock, LOCK_SHA256, 'lake-manifest-v433.json')
    info = json.loads(lock)
    pins = {p['name']: p['rev'] for p in info['packages']}
    if info['name'] != 'borsuk_cov' or pins['mathlib'] != '0df444a360eaa60ab8c11dca51a86af692955474':
        raise ValueError('Unexpected project or Mathlib pin')
    files['lake-manifest.json'] = lock
    name = 'BorsukCov/Cones.lean'
    lines = files[name].decode('utf-8').splitlines(keepends=True)
    for n, (old, new) in EDITS.items():
        line = lines[n - 1]
        if line.strip() != old:
            raise ValueError(f'Unexpected proof text at line {n}')
        lines[n - 1] = line.replace(old, new)
    files[name] = ''.join(lines).encode('utf-8')
    check(files[name], 'bbf56fd9dc63d394a3e25fface7a2731cdeae8be4fd6e2d7d7160c26ef2b81ba', name)


def main():
    parser = argparse.ArgumentParser(description='Verify and unpack BorsukCov into a new directory.')
    parser.add_argument('directory', type=Path)
    parser.add_argument('--version', choices=['4.32.0', '4.33.1'], default='4.32.0')
    args = parser.parse_args()
    files = sources()
    if args.version == '4.33.1':
        adapt(files)
    args.directory.mkdir(parents=True, exist_ok=False)
    for name, data in sorted(files.items()):
        dest = args.directory / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open('xb') as f:
            f.write(data)
        digest = hashlib.sha256(data).hexdigest()
        check(dest.read_bytes(), digest, name)
        print(digest, name)


if __name__ == '__main__':
    main()
