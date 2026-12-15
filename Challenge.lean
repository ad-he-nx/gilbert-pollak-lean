module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The Steiner ratio of the Euclidean plane

For a finite set of at least two terminals, every tree spanning the terminals,
even with extra vertices, has length at least √3/2 times the minimum length
on the terminals alone. For an equilateral triangle of positive side length s,
the two minimum lengths are 2s and √3 s.
These triangles attain the minimum of the Steiner ratio.

The statement uses ordinary finite simple graphs on subsets of the real
Euclidean plane. Both infima are attained for nonempty terminal sets.
The quotient is taken only where the spanning cost is positive.
-/

@[expose] public section

noncomputable section
namespace SteinerRatio
open Finset
open scoped Classical

/-- The real Euclidean plane with its Euclidean distance. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Sum over unordered edges, counting each edge once. -/
def length {V : Finset Point} (G : SimpleGraph ↥V) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift
    ⟨fun x y : ↥V => dist x.val y.val, fun _ _ => dist_comm _ _⟩ e

/-- Infimum of tree lengths on precisely the terminal set P. -/
def mst (P : Finset Point) : ℝ :=
  sInf {r | ∃ G : SimpleGraph ↥P, G.IsTree ∧ length G = r}

/-- Infimum over trees on every finite superset of P in the plane. -/
def smt (P : Finset Point) : ℝ :=
  sInf {r | ∃ Q : Finset Point, P ⊆ Q ∧
    ∃ G : SimpleGraph ↥Q, G.IsTree ∧ length G = r}

/-- Theorem 1 of the preprint, including the minimum and its value as an infimum. -/
def TheoremOne : Prop :=
  (∀ P : Finset Point, 2 ≤ P.card → mst P ≤ 2 / Real.sqrt 3 * smt P) ∧
  (∀ (A B C : Point) (s : ℝ), 0 < s →
    dist A B = s → dist A C = s → dist B C = s →
    mst {A,B,C} = 2 * s ∧ smt {A,B,C} = Real.sqrt 3 * s ∧
    mst {A,B,C} = 2 / Real.sqrt 3 * smt {A,B,C}) ∧
  IsLeast {r : ℝ | ∃ P : Finset Point, 2 ≤ P.card ∧ smt P / mst P = r}
    (Real.sqrt 3 / 2) ∧
  sInf {r : ℝ | ∃ P : Finset Point, 2 ≤ P.card ∧ smt P / mst P = r}
    = Real.sqrt 3 / 2

/-- The Gilbert–Pollak inequality, equilateral equality cases, and the sharp Steiner ratio. -/
theorem theorem_one : TheoremOne := by
  sorry

variable {P : Finset Point}

/-- The minimum over terminal trees exists. -/
theorem mst_attained (hP : P.Nonempty) :
    ∃ G : SimpleGraph ↥P, G.IsTree ∧ length G = mst P := by
  sorry

/-- The infimum over all finite supersets is a minimum too. -/
theorem smt_attained (hP : P.Nonempty) :
    ∃ Q : Finset Point, P ⊆ Q ∧ ∃ G : SimpleGraph ↥Q, G.IsTree ∧ length G = smt P := by
  sorry

/-- Positive denominator for every admissible terminal set. -/
theorem mst_pos (hP : 2 ≤ P.card) : 0 < mst P := by
  sorry

end SteinerRatio
end
