#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

# Release build: Krympa spends real CPU time on formula matching and proof
# parsing, and an unoptimized build makes `minimize` several times slower.
cargo build --release --bin benchmarking
cargo build --release --bin krympa

cp -f target/release/benchmarking ./benchmarking_binary
cp -f target/release/krympa ./krympa

# The lemma extractor. Cargo installs it too, but only when the OCaml sources
# change, and git tracks it as built on another machine: after a checkout or a
# pull the one in place may not run here.
(cd ocaml && dune build)
cp -f ocaml/_build/default/bin/main.exe ocaml_install/tptp_parser

chmod +x ./benchmarking_binary ./krympa

echo "Build complete:"
echo "  - $SCRIPT_DIR/benchmarking_binary"
echo "  - $SCRIPT_DIR/krympa"
echo "  - $SCRIPT_DIR/ocaml_install/tptp_parser"
