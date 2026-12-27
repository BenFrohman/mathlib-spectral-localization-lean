#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 python/spectral_loc.py --trials 40 --json
