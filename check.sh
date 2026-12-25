#!/bin/sh
# Offline verification using an existing Lake packages directory.
set -eu
cd "$(dirname "$0")"
packages=${1:-"$PWD/.lake/packages"}
out="$PWD/.lake/build/lib/lean"
mkdir -p "$out/EmergentSpaceTime"
LEAN_PATH="$out"
for p in "$packages"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
export LEAN_PATH
compile() {
  echo "Checking $1"
  lean -o "$out/$1.olean" "$1.lean"
}
for name in Base Finite State Pascal Mixing GNS Dilation Regular Spectrum Modes QuasiFree Frequencies Bogoliubov Crossed Types Duality Main Paper HalfLine Oscillator Continuity LogRegular ScaleContinuity Filling Extremal Model Representation VNDensity Bicommutant Kinematics Concrete; do
  compile "EmergentSpaceTime/$name"
done
compile EmergentSpaceTime
lean Audit.lean
