#!/usr/bin/env bash
set -euo pipefail

port_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
coqtail_revision=356a99591044fe3321fe478ca14e78a8d344a2af
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT

# Build the pinned dependency in a temporary load path. A prebuilt checkout
# can be reused via COQTAIL_DIR if it includes the patch below.
coqtail_dir=${COQTAIL_DIR:-$work_dir/coqtail}
if [[ -z ${COQTAIL_DIR:-} ]]; then
  git init -q "$coqtail_dir"
  git -C "$coqtail_dir" remote add origin https://github.com/rocq-community/coqtail-math.git
  git -C "$coqtail_dir" fetch -q --depth 1 origin "$coqtail_revision"
  git -C "$coqtail_dir" checkout -q --detach FETCH_HEAD
  git -C "$coqtail_dir" apply "$port_dir/coqtail-rocq-9.3.patch"
  if ! {
    make -s -C "$coqtail_dir" Makefile.coq &&
      make -s -C "$coqtail_dir" -f Makefile.coq -j "${ROCQ_BUILD_JOBS:-4}" Complex/Cexp.vo Complex/CFsequence_facts.vo Reals/Rintegral.vo
  } >"$work_dir/coqtail-build.log" 2>&1; then
    cat "$work_dir/coqtail-build.log" >&2
    exit 1
  fi
else
  coqtail_dir=$(cd -- "$coqtail_dir" && pwd)
fi

# Work in a temporary directory so a clean rebuild does not use or leave
# generated files in the repository. New modules go at the end of the list,
# in commit order.
mkdir -- "$work_dir/port"
cp -- "$port_dir"/*.v "$work_dir/port/"
cd -- "$work_dir/port"
load_path=(-R "$coqtail_dir" Coqtail -Q . PDEPort)
modules=(PDEBase PDEIntegral PDEPrelude NonlinearHeat PDECalculus DeGregorioFields StretchingFields PDEComplexIntegral PDERiemannFacts PDEFourier GeneralizedCLMFields PDEHilbertPair PDEPoisson BlowupPairs PDEIntegralFacts PDEPrincipalValue DeGregorioModel GeneralizedCLMEnergy StretchingBlowup GeneralizedCLMBlowup)
for module in "${modules[@]}"; do
  printf 'Checking %s.v\n' "$module"
  rocq compile "${load_path[@]}" "$module.v"
done

if [[ ${ROCQ_KERNEL_CHECK:-0} = 1 ]]; then
  rocq check -silent "${load_path[@]}" "${modules[@]/#/PDEPort.}"
  printf 'Rocq kernel recheck passed\n'
fi

# itpeval's port audit and single-file checks load the modules with the load
# path of _CoqProject. ROCQ_INSTALL=1 leaves the compiled port in this
# directory and Coqtail's compiled files in .coqtail for that (a hidden
# directory, so that -Q . PDEPort does not map it as well).
if [[ ${ROCQ_INSTALL:-0} = 1 ]]; then
  rm -rf -- "$port_dir/.coqtail"
  (cd -- "$coqtail_dir" && find . -name '*.vo') | while IFS= read -r vo; do
    mkdir -p -- "$port_dir/.coqtail/$(dirname -- "$vo")"
    cp -- "$coqtail_dir/$vo" "$port_dir/.coqtail/$vo"
  done
  for module in "${modules[@]}"; do
    cp -- "$module.vo" "$port_dir/"
  done
fi
