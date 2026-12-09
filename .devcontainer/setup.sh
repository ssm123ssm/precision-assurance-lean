#!/usr/bin/env bash
set -euo pipefail

if ! command -v python3 >/dev/null; then
  sudo apt-get update
  sudo apt-get install -y python3
fi

curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"

lake exe cache get
./check.sh
