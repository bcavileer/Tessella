#!/usr/bin/env bash
# Optional tooling for `npm run native:leaks`, the Valgrind check for memory leaks
# in the native core. Nothing else needs it: building the WebAssembly module,
# the tests, CI and deployment do not.
#
# The check builds the core as a 32-bit program, because WebAssembly is 32-bit and
# a leak in Lean's generated code showed up only there (64-bit Valgrind found
# nothing). That needs a 32-bit compiler toolchain, and 32-bit libc debug symbols
# so Valgrind can run 32-bit programs.
set -euo pipefail

sudo=""
if [ "$(id -u)" -ne 0 ]; then sudo="sudo"; fi

$sudo dpkg --add-architecture i386
$sudo apt-get update
$sudo apt-get install -y --no-install-recommends \
  build-essential valgrind gcc-multilib g++-multilib libc6-dbg libc6-dbg:i386
