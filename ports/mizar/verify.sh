#!/bin/sh
set -eu

cd "$(dirname "$0")"
verifier=${MIZF:-mizf}
exporter=${MIZ2PREL:-miz2prel}
# PDE articles in dependency order. The vocabulary of an article, if it
# has one, is dict/<article>.voc.
articles="pde_hil pde_l2 pde_pln pde_cal pde_ode pde_dgm pde_str pde_gcl pde_gcd pde_gch pde_isq pde_pvd pde_pex pde_bsv pde_ptr pde_fub pde_pta pde_trl pde_dpp pde_blw"
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
mkdir "$work/text" "$work/dict" "$work/prel"
for article in $articles; do
    cp "text/$article.miz" "$work/text/"
    sha256sum "text/$article.miz"
    if test -f "dict/$article.voc"; then
        cp "dict/$article.voc" "$work/dict/"
        sha256sum "dict/$article.voc"
    fi
done
cd "$work"

# Each checked article is exported to prel/ so that later articles can
# import its definitions and theorems.
for article in $articles; do
    if ! "$verifier" "text/$article" > "$article.log" 2>&1 ||
        ! test -f "text/$article.err" ||
        test -s "text/$article.err"; then
        cat "$article.log"
        if test -f "text/$article.err"; then
            cat "text/$article.err"
        fi
        exit 1
    fi
    tr '\r' '\n' < "$article.log" |
        rg '^(Make Environment|Verifier based|Processing:|Time of mizaring:)'
    printf '%s\n' "text/$article.err is empty"
    if ! "$exporter" "text/$article" > "$article.export.log" 2>&1; then
        cat "$article.export.log"
        exit 1
    fi
done
