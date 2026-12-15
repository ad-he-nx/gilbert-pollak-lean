module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import GilbertPollak.Lifting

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

example (P : Finset Point) : mst P = GilbertPollak.graphSpan P := rfl
example (P : Finset Point) : smt P = GilbertPollak.graphSteiner P := rfl

variable {P Q : Finset Point}

/-- The minimum over terminal trees exists. -/
theorem mst_attained (hP : P.Nonempty) :
    ∃ G : SimpleGraph ↥P, G.IsTree ∧ length G = mst P := by
  let T := univ.filter (fun G : SimpleGraph ↥P => G.IsTree)
  obtain ⟨_,N⟩ := GilbertPollak.exists_net dist hP
  obtain ⟨_,_,G,hG,_⟩ := N.toTree
  have hn : T.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,hG⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image T length hn
  have tr := (mem_filter.mp hB).2
  refine ⟨B,tr,le_antisymm ?_ ?_⟩
  · apply le_csInf (show {r | ∃ G : SimpleGraph ↥P, G.IsTree ∧ length G = r}.Nonempty
      from ⟨_,B,tr,rfl⟩)
    rintro _ ⟨C,hC,rfl⟩
    exact hmin C (mem_filter.mpr ⟨mem_univ _,hC⟩)
  · change GilbertPollak.graphSpan P ≤ _
    exact csInf_le (show BddBelow {r | GilbertPollak.TreePrice P r} from
      ⟨0,fun _ e => e.nn⟩) ⟨B,tr,rfl⟩

/-- The infimum over all finite supersets is a minimum too. -/
theorem smt_attained (hP : P.Nonempty) :
    ∃ Q : Finset Point, P ⊆ Q ∧ ∃ G : SimpleGraph ↥Q, G.IsTree ∧ length G = smt P := by
  obtain ⟨Q,hQ,N⟩ := GilbertPollak.steiner_attained hP
  obtain ⟨l,hl,t⟩ := N.toTree
  obtain ⟨k,hk,M⟩ := t.toNet
  obtain ⟨G,tr,c⟩ := t
  refine ⟨Q,hQ,G,tr,?_⟩
  change GilbertPollak.graphCost Subtype.val G = GilbertPollak.graphSteiner P
  rw [GilbertPollak.graphSteiner_eq hP,c]
  exact le_antisymm hl ((M.steiner_le (fun _ _ => dist_nonneg) hQ).trans hk)

/-- Positive denominator for every admissible terminal set. -/
theorem mst_pos (hP : 2 ≤ P.card) : 0 < mst P := by
  change 0 < GilbertPollak.graphSpan P
  rw [GilbertPollak.graphSpan_eq (card_pos.mp (by omega))]
  exact GilbertPollak.span_pos hP

/-- A direct lower bound for each connected competitor, before taking an infimum. -/
theorem connected_bound (hP : P.Nonempty) (sub : P ⊆ Q)
    (G : SimpleGraph ↥Q) (hG : G.Connected) :
    Real.sqrt 3 / 2 * mst P ≤ length G := by
  obtain ⟨_,le,N⟩ := GilbertPollak.graph_coverage Subtype.val hG
  obtain ⟨_,hl,M⟩ := N.map_le (e := dist) Subtype.val (fun _ _ _ _ => le_rfl)
  have he : univ.image (Subtype.val : ↥Q → Point) = Q := by ext x; simp
  rw [he] at M
  change Real.sqrt 3 / 2 * GilbertPollak.graphSpan P ≤ _
  rw [GilbertPollak.graphSpan_eq hP]
  exact (GilbertPollak.Surface.all_plane_networks hP sub M).trans (hl.trans le)

/-- The sharp inequality for every finite nonempty terminal set. -/
theorem inequality (hP : P.Nonempty) :
    Real.sqrt 3 / 2 * mst P ≤ smt P :=
  GilbertPollak.gilbert_pollak_graph P hP

/-- The inequality of Theorem 1 in the accompanying preprint. -/
theorem manuscript_inequality (hP : 2 ≤ P.card) :
    mst P ≤ 2 / Real.sqrt 3 * smt P := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
  linarith only [inequality (P := P) (card_pos.mp (by omega))]

private theorem centroid_distance (A B C : Point) {s : ℝ} (hs : 0 < s)
    (ab : dist A B = s) (ac : dist A C = s) (bc : dist B C = s) :
    dist A ((1 / 3 : ℝ) • (A + B + C)) = Real.sqrt 3 * s / 3 := by
  have e : (A - B) - (A - C) = C - B := by abel
  have h := norm_sub_sq_real (A - B) (A - C)
  rw [e, ← dist_eq_norm, dist_comm C B, bc,
    ← dist_eq_norm, ab, ← dist_eq_norm, ac] at h
  have eq : A - (1 / 3 : ℝ) • (A + B + C) =
      (1 / 3 : ℝ) • ((A - B) + (A - C)) := by module
  apply (sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ Real.sqrt 3 * s / 3)).mp
  rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1 / 3),
    mul_pow,norm_add_sq_real, ← dist_eq_norm, ab, ← dist_eq_norm, ac,
    div_pow (Real.sqrt 3 * s),mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [h]

/-- Every equilateral triangle of positive side length realizes equality. -/
theorem equilateral (A B C : Point) {s : ℝ} (hs : 0 < s)
    (ab : dist A B = s) (ac : dist A C = s) (bc : dist B C = s) :
    mst {A,B,C} = 2 * s ∧ smt {A,B,C} = Real.sqrt 3 * s ∧
    mst {A,B,C} = 2 / Real.sqrt 3 * smt {A,B,C} := by
  have hA := centroid_distance A B C hs ab ac bc
  have hB := centroid_distance B A C hs ((dist_comm _ _).trans ab) bc ac
  have hC := centroid_distance C A B hs ((dist_comm _ _).trans ac) ((dist_comm _ _).trans bc) ab
  rw [add_comm B A] at hB
  rw [show C + A + B = A + B + C by abel] at hC
  obtain ⟨_,m,t⟩ := GilbertPollak.equilateral_costs A B C _ _ s hs ab ac bc hA hB hC
    (by unfold GilbertPollak.ratio; ring)
  have hn : ({A,B,C} : Finset Point).Nonempty := insert_nonempty _ _
  have em : mst {A,B,C} = 2 * s := (GilbertPollak.graphSpan_eq hn).trans m
  have et : smt {A,B,C} = Real.sqrt 3 * s :=
    (GilbertPollak.graphSteiner_eq hn).trans (t.trans (by ring))
  refine ⟨em,et,?_⟩
  rw [em, et,div_mul_eq_mul_div,eq_div_iff (by positivity : Real.sqrt 3 ≠ 0)]
  ring

/-- The sharp value is attained, and it bounds every quotient below. -/
theorem minimum_ratio :
    IsLeast {r : ℝ | ∃ P : Finset Point, 2 ≤ P.card ∧ smt P / mst P = r}
      (Real.sqrt 3 / 2) := by
  obtain ⟨P,hP,h⟩ := GilbertPollak.graph_sharp
  refine ⟨⟨P,by omega,h⟩,?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  exact (le_div_iff₀ (mst_pos hQ)).mpr (inequality (card_pos.mp (by omega)))

/-- The planar Gilbert–Pollak equality. -/
theorem gilbert_pollak :
    sInf {r : ℝ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      2 ≤ P.card ∧ smt P / mst P = r} = Real.sqrt 3 / 2 :=
  GilbertPollak.gilbert_pollak_ratio

/-- Equivalent best-constant formulation. This statement quantifies over
ordinary connected graphs and trees, and uses no infima or divisions. -/
theorem best_constant :
    IsGreatest {c : ℝ | ∀ P Q : Finset (EuclideanSpace ℝ (Fin 2)),
      2 ≤ P.card → P ⊆ Q → ∀ G : SimpleGraph ↥Q, G.Connected →
      ∃ T : SimpleGraph ↥P, T.IsTree ∧ c * length T ≤ length G}
      (Real.sqrt 3 / 2) := by
  constructor
  · intro P Q hP sub G hG
    have hn := card_pos.mp (by omega : 0 < P.card)
    obtain ⟨T,tr,cost⟩ := mst_attained hn
    exact ⟨T,tr,by rw [cost]; exact connected_bound hn sub G hG⟩
  · intro c bound
    obtain ⟨P,hP,h⟩ := minimum_ratio.1
    have hn := card_pos.mp (by omega : 0 < P.card)
    obtain ⟨Q,sub,G,tr,cost⟩ := smt_attained hn
    obtain ⟨T,t,le⟩ := bound P Q hP sub G tr.connected
    have low : mst P ≤ length T := by
      change GilbertPollak.graphSpan P ≤ _
      exact csInf_le (show BddBelow {r | GilbertPollak.TreePrice P r} from
        ⟨0,fun _ e => e.nn⟩) ⟨T,t,rfl⟩
    by_cases hc : 0 ≤ c
    · rw [← h,le_div_iff₀ (mst_pos hP),← cost]
      exact (mul_le_mul_of_nonneg_left low hc).trans le
    · exact (le_of_not_ge hc).trans (by positivity)

/-- The Gilbert–Pollak inequality, equilateral equality cases, and the sharp Steiner ratio. -/
theorem theorem_one : TheoremOne :=
  ⟨fun _ hP => manuscript_inequality hP,
   fun A B C _ hs ab ac bc => equilateral A B C hs ab ac bc,
   minimum_ratio, gilbert_pollak⟩

end SteinerRatio
end
