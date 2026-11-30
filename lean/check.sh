#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "${1-}" in
  ''|--theorem) ;;
  *) echo 'usage: ./check.sh [--theorem]' >&2; exit 2 ;;
esac
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import HirschJournal

example : HirschJournal.ManuscriptTheorem :=
  HirschJournal.polynomial_hirsch_counterexample

open HirschJournal.PrescribedSizes in
example : PrescribedSizeTheorem := prescribed_size_polytopes

open HirschJournal.PrescribedSizes in
example : PrescribedFacetCorollary := prescribed_facet_family

#print axioms HirschJournal.polynomial_hirsch_counterexample
#print axioms HirschJournal.PrescribedSizes.prescribed_size_polytopes
#print axioms HirschJournal.PrescribedSizes.prescribed_facet_family
#print axioms HirschJournal.PrescribedSizes.prescribed_edge_diameter
LEAN
