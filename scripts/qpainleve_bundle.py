"""Publish only a complete native Lake bundle from a successful main CI run."""
import json
import os
from pathlib import Path
import re
import sys

from qpainleve_r2_publish import A_LIMIT, MAP, S3, Stop, publish_incremental

SCOPE = 'q-painleve-lean/QPainleve'


def bundle_objects(root, toolchain, sha):
    key = f'revisions/{SCOPE}/tc/{toolchain.replace("/", "--").replace(":", "---")}/{sha}.jsonl'
    if not MAP.fullmatch(key) or not toolchain.startswith('leanprover/lean4:'):
        raise Stop('invalid revision or toolchain')
    if root.is_symlink() or not root.is_dir():
        raise Stop('invalid bundle')
    manifest = root / 'outputs.jsonl'
    if manifest.is_symlink() or not manifest.is_file() or manifest.stat().st_size > 16 * 1024**2:
        raise Stop('missing or unsafe manifest')
    lines = manifest.read_text().splitlines()
    if len(lines) < 2 or json.loads(lines[0]) != '2026-03-17':
        raise Stop('empty or unsupported Lake map')
    inputs, archives = set(), set()
    for line in lines[1:]:
        row = json.loads(line)
        if (not isinstance(row, list) or len(row) != 2 or not all(isinstance(s, str) for s in row)
                or not re.fullmatch('[a-f0-9]{16}', row[0]) or row[0] in inputs
                or not re.fullmatch(r'[a-f0-9]{16}\.ltar', row[1])):
            raise Stop('invalid Lake mapping')
        inputs.add(row[0])
        archives.add(row[1])
    if len(archives) > A_LIMIT or set(os.listdir(root)) != archives | {'outputs.jsonl'}:
        raise Stop('incomplete or unexpected bundle contents')
    objects = []
    for name in sorted(archives):
        path = root / name
        if path.is_symlink() or not path.is_file() or not path.stat().st_size:
            raise Stop('unsafe or empty archive')
        objects.append((f'artifacts/{SCOPE}/{path.stem}.art', path))
    return objects + [(key, manifest)]


if __name__ == '__main__':
    objects = bundle_objects(Path(sys.argv[1]), Path('candidate/lean-toolchain').read_text().strip(),
                             os.environ['CI_SHA'])
    client = S3(os.environ['QPAINLEVE_R2_BUCKET_ENDPOINT'], os.environ['QPAINLEVE_R2_KEY'].strip())
    # Only this serialized, time-bounded workflow may recover an abandoned run.
    publish_incremental(client, objects, recover=os.environ.get('QPAINLEVE_R2_RECOVER_ACTIVE', ''))
