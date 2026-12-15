#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

lake --wfail build Solution
lake env lean --stdin <<'LEAN'
module
import Solution

open SteinerRatio

-- An explicit instance of the inequality quantified over all finite terminal sets.
example (P : Finset (EuclideanSpace ℝ (Fin 2))) (h : 2 ≤ P.card) :
    Real.sqrt 3 / 2 * mst P ≤ smt P := by
  have bound := theorem_one.1 P h
  have pos : 0 < Real.sqrt 3 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ pos] at bound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  simpa only [mul_comm] using bound

-- The value is attained, even when every finite superset is allowed.
example : IsLeast {r : ℝ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    2 ≤ P.card ∧ smt P / mst P = r} (Real.sqrt 3 / 2) :=
  theorem_one.2.2.1

#print axioms SteinerRatio.theorem_one
#print axioms SteinerRatio.mst_attained
#print axioms SteinerRatio.smt_attained
#print axioms SteinerRatio.mst_pos
#print axioms GilbertPollak.Surface.marked_polygon
#print axioms SteinerRatio.best_constant
LEAN
