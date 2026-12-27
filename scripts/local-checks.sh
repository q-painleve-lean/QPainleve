#!/usr/bin/env bash
set -euo pipefail

# Workers provide an interpreter with the pinned Tools already installed.
if [[ -n "${TAUCETI_VERIFY_PYTHON:-}" ]]; then
  exec "$TAUCETI_VERIFY_PYTHON" -m tauceti_tools script local_checks.py "$@"
fi

# Standalone checkouts follow the project's Tools fork and revision.
tools=$(python3 - <<'PY'
import tomllib

with open("tauceti.toml", "rb") as config:
    pin = tomllib.load(config)["tools"]["tools"]
print(f"git+https://github.com/{pin['repo']}@{pin['ref']}")
PY
)
exec uvx --from "$tools" tauceti-tools script local_checks.py "$@"
