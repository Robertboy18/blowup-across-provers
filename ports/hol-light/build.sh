#!/usr/bin/env sh
set -eu

PDE_HOL_LIGHT_PORT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
export PDE_HOL_LIGHT_PORT
exec hollight-run "$PDE_HOL_LIGHT_PORT/pde_blowup.ml"
