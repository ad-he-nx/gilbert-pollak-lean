module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Continuity

@[expose] public section

/-!
# Gilbert–Pollak and the marked disk argument

A connected finite network is built from points and edges by unions at
shared vertices. The length counts every edge occurrence. This includes
all finite trees and allows redundant edges. The terminal spanning cost
takes the infimum with vertex set exactly P. The Steiner cost permits
extra vertices. All costs use the same distance function on the ambient space.
-/

noncomputable section
namespace GilbertPollak

open Finset
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def ratio : ℝ := Real.sqrt 3 / 2

theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

theorem ratio_sq : ratio ^ 2 = 3 / 4 := by
  unfold ratio
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem ratio_le_one : ratio ≤ 1 := by nlinarith [ratio_sq]

variable {X : Type*} [DecidableEq X]

/-- A finite connected network. A join can share more than one vertex. -/
inductive Net (d : X → X → ℝ) : Finset X → ℝ → Prop where
  | point (x : X) : Net d {x} 0
  | edge (x y : X) : Net d {x,y} (d x y)
  | join {S T : Finset X} {l k : ℝ} {z : X} :
      Net d S l → Net d T k → z ∈ S → z ∈ T → Net d (S ∪ T) (l + k)

def span (d : X → X → ℝ) (P : Finset X) : ℝ :=
  sInf {l | Net d P l}

def steiner (d : X → X → ℝ) (P : Finset X) : ℝ :=
  sInf {l | ∃ Q, P ⊆ Q ∧ Net d Q l}

def Bound (d : X → X → ℝ) (P : Finset X) : Prop :=
  ratio * span d P ≤ steiner d P

/-- The asserted inequality of Theorem 1 for the Euclidean plane. -/
def PlaneInequality : Prop :=
  ∀ P : Finset Plane, 2 ≤ P.card → Bound dist P

variable {d : X → X → ℝ} {S T P : Finset X} {l k : ℝ}

theorem Net.nonneg (h : Net d S l) (hd : ∀ x y, 0 ≤ d x y) : 0 ≤ l := by
  induction h with
  | point => exact le_rfl
  | edge => exact hd _ _
  | join _ _ _ _ ih ik => exact add_nonneg ih ik

theorem Net.vertices (h : Net d S l) : S.Nonempty := by
  induction h with
  | point => exact singleton_nonempty _
  | edge => exact insert_nonempty _ _
  | join _ _ _ _ ih _ => exact ih.mono subset_union_left

theorem Net.span_le (h : Net d S l) (hd : ∀ x y, 0 ≤ d x y) : span d S ≤ l :=
  csInf_le (show BddBelow {r | Net d S r} from ⟨0, fun _ hr => Net.nonneg hr hd⟩) h

theorem Net.steiner_le (h : Net d S l) (hd : ∀ x y, 0 ≤ d x y) (hP : P ⊆ S) :
    steiner d P ≤ l := by
  apply csInf_le _ (show l ∈ {r | ∃ Q, P ⊆ Q ∧ Net d Q r} from ⟨S,hP,h⟩)
  exact ⟨0, fun _ ⟨_,_,hn⟩ => hn.nonneg hd⟩

/-- A star supplies a network at each nonempty terminal set. -/
theorem star (d : X → X → ℝ) (x : X) (S : Finset X) :
    Net d (insert x S) (∑ y ∈ S, d x y) := by
  induction S using Finset.induction_on with
  | empty => simpa using Net.point (d := d) x
  | @insert y S hy ih =>
    rw [sum_insert hy]
    have h := (Net.edge (d := d) x y).join ih (z := x) (by simp) (by simp)
    simpa [Finset.insert_union, Finset.union_insert, Finset.insert_comm] using h

theorem exists_net (d : X → X → ℝ) (hP : P.Nonempty) : ∃ l, Net d P l := by
  obtain ⟨x,hx⟩ := hP
  exact ⟨_, by simpa [insert_eq_of_mem hx] using star d x P⟩

theorem le_steiner {b : ℝ} (hP : P.Nonempty)
    (h : ∀ Q r, P ⊆ Q → Net d Q r → b ≤ r) : b ≤ steiner d P := by
  obtain ⟨r,hr⟩ := exists_net d hP
  exact le_csInf ⟨r, P, Subset.rfl, hr⟩ (fun _ ⟨Q,hQ,hN⟩ => h Q _ hQ hN)

theorem le_span {b : ℝ} (hP : P.Nonempty)
    (h : ∀ r, Net d P r → b ≤ r) : b ≤ span d P :=
  le_csInf (exists_net d hP) (fun r hr => h r hr)

/-- Equivalent formulation that avoids an existence assumption for a minimizer. -/
theorem bound_iff (hd : ∀ x y, 0 ≤ d x y) (hP : P.Nonempty) :
    Bound d P ↔ ∀ Q r, P ⊆ Q → Net d Q r → ratio * span d P ≤ r :=
  ⟨fun h _ _ hsub hn => le_trans h (hn.steiner_le hd hsub), le_steiner hP⟩

/-- Any two points in the network are at distance at most its length. -/
theorem Net.diameter [PseudoMetricSpace X] (h : Net dist S l) :
    ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ l := by
  induction h with
  | point => simp
  | edge u v =>
    simp only [mem_insert, mem_singleton]
    rintro x (rfl|rfl) y (rfl|rfl) <;> simp [dist_comm, dist_nonneg]
  | @join A B a b z ha hb hza hzb ia ib =>
    have na := ha.nonneg fun _ _ => dist_nonneg
    have nb := hb.nonneg fun _ _ => dist_nonneg
    intro x hx y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact (ia _ hx _ hy).trans (le_add_of_nonneg_right nb)
    · exact (dist_triangle x z y).trans (add_le_add (ia _ hx _ hza) (ib _ hzb _ hy))
    · rw [add_comm]
      exact (dist_triangle x z y).trans (add_le_add (ib _ hx _ hzb) (ia _ hza _ hy))
    · exact (ib _ hx _ hy).trans (le_add_of_nonneg_left na)

theorem two_points [PseudoMetricSpace X] (x y : X) : Bound dist {x,y} := by
  apply le_steiner (insert_nonempty _ _)
  intro Q r hsub h
  have he := (Net.edge (d := dist) x y).span_le (fun _ _ => dist_nonneg)
  exact (mul_le_mul_of_nonneg_left he ratio_pos.le).trans <|
    (mul_le_of_le_one_left dist_nonneg ratio_le_one).trans <|
      h.diameter x (hsub (by simp)) y (hsub (by simp))

end GilbertPollak
end

/-! Local bounds for lattice weights. -/
namespace GilbertPollak
open Finset
noncomputable section

/-- All eight restrictions of a vertex subset to a face. -/
theorem face_square (s t u : Bool) (x y : ℝ) :
    3 * (((if t then 1 else 0 : ℝ) - (if s then 1 else 0)) * x +
      ((if u then 1 else 0) - (if s then 1 else 0)) * y)^2 ≤
        4 * (x^2 + x*y + y^2) := by
  cases s <;> cases t <;> cases u <;> norm_num <;>
    nlinarith [sq_nonneg (x + 2*y), sq_nonneg (2*x + y), sq_nonneg (x - y)]

/-- The gap after adding the common vertex to the two markings. -/
theorem seam (a b : Bool) (r s : ℝ) :
    r + s - 1 - (if a then 1 else 0) * (if b then 1 else 0) ≤
      (r - (if a then 1 else 0)) + (s - (if b then 1 else 0)) := by
  cases a <;> cases b <;> norm_num <;> linarith

/-- The new intervals overlap exactly on the new diagonal and cover AB.
The min and max also include the collapsed diagonal. -/
theorem flat_flip {a b c d : ℝ} (hc : a < c ∧ c < b) (hd : a < d ∧ d < b) :
    Set.Icc a (max c d) ∩ Set.Icc (min c d) b = Set.Icc (min c d) (max c d) ∧
    Set.Icc a (max c d) ∪ Set.Icc (min c d) b = Set.Icc a b ∧
    (max c d - a) + (b - min c d) = b - a + |d - c| ∧ |d - c| < b - a := by
  have ha := lt_min hc.1 hd.1
  have hb := max_lt hc.2 hd.2
  have hm : min c d ≤ max c d := (min_le_left _ _).trans (le_max_left _ _)
  have he : |d - c| = max c d - min c d := by
    rcases le_total c d with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  rw [he]
  refine ⟨?_, ?_, by ring, by linarith⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1.2⟩,
      fun h => ⟨⟨ha.le.trans h.1,h.2⟩,h.1,h.2.trans hb.le⟩⟩
  · ext x
    simp only [Set.mem_union, Set.mem_Icc]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hb.le⟩
      · exact ⟨ha.le.trans h.1,h.2⟩
    · intro h
      rcases le_total x (max c d) with hx|hx
      · exact Or.inl ⟨h.1,hx⟩
      · exact Or.inr ⟨hm.trans hx,h.2⟩

/-- A shortest half supplies a strict bypass for the opposite chord. -/
theorem bypass {h u v x y : ℝ} (hu : h ≤ u) (hv : h ≤ v)
    (hx : x < h + u) (hy : y < h + v) : max x y < u + v :=
  max_lt (by linarith) (by linarith)

/-- When the corners permit strict shortcuts, both edges cannot be active.
The two disjunctions account for all four shortest-half choices. -/
theorem crossing {a b c d ac ad bc bd : ℝ}
    (hac : ac < a + c) (had : ad < a + d) (hbc : bc < b + c) (hbd : bd < b + d) :
    max ac ad < c + d ∨ max bc bd < c + d ∨
    max ac bc < a + b ∨ max ad bd < a + b := by
  rcases le_total (min a b) (min c d) with h | h
  · rcases min_choice a b with e|e <;> rw [e, le_min_iff] at h
    · exact .inl (bypass h.1 h.2 hac had)
    · exact .inr (.inl (bypass h.1 h.2 hbc hbd))
  · rcases min_choice c d with e|e <;> rw [e, le_min_iff] at h
    · exact .inr (.inr (.inl (bypass h.1 h.2 (by linarith) (by linarith))))
    · exact .inr (.inr (.inr (bypass h.1 h.2 (by linarith) (by linarith))))

namespace Rays

def ray : Fin 6 → ℤ × ℤ := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def dot (p q : ℤ × ℤ) := 2*p.1*q.1 + p.1*q.2 + p.2*q.1 + 2*p.2*q.2
def det (p q : ℤ × ℤ) := p.1*q.2 - p.2*q.1
def turn (p : ℤ × ℤ) := (-p.2, p.1 + p.2)

set_option maxRecDepth 8192 in
theorem directions : ∀ i : Fin 6,
    let p := ray i
    let q := ray (i+1)
    dot p p = 2 ∧ q = turn p ∧ dot p q = 1 ∧ det p q = 1 ∧
    ray (i+3) = -p ∧ ray (i-2) = turn (ray (i+3)) := by decide

def allowed (i j k : Fin 6) : Prop :=
  dot (ray i) (ray j) ≤ -1 ∧ dot (ray i) (ray k) ≤ -1 ∧ dot (ray j) (ray k) ≤ -1

instance (i j k) : Decidable (allowed i j k) := by unfold allowed; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem classify : ∀ i j k : Fin 6, i < j → j < k →
    (allowed i j k ↔ (i = 0 ∧ j = 2 ∧ k = 4) ∨ (i = 1 ∧ j = 3 ∧ k = 5)) := by
  decide

theorem branches {i j k : Fin 6} (hij : i < j) (hjk : j < k) (h : allowed i j k) :
    let a := ray i
    let b := ray j
    let c := ray k
    dot a b = -1 ∧ dot b c = -1 ∧ dot c a = -1 ∧ a + b + c = 0 ∧
    det a b = 1 ∧ det b c = 1 ∧ det c a = 1 ∧
    i+2 = j ∧ j+2 = k ∧ k+2 = i := by
  rcases (classify i j k hij hjk).mp h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

end Rays
end
end GilbertPollak

/-!
## The equilateral case, including noninjective developments

Instead of sampling a joint labelling on a tree, track the coordinatewise
maximum of the masses seen on the network. A join at z subtracts at least
the mass at z from the sum of the two maxima. This works even for networks
with cycles. Only differences of mass on subsets need a Lipschitz bound.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {X V : Type*} [DecidableEq X] [DecidableEq V] [Fintype V]

def atom (v : V) (i : V) : ℝ := if i = v then 1 else 0

omit [Fintype V] in
@[simp] theorem atom_self (v : V) : atom v v = 1 := by simp [atom]

omit [Fintype V] in
@[simp] theorem atom_sum (v : V) (U : Finset V) :
    ∑ i ∈ U, atom v i = if v ∈ U then 1 else 0 := by
  simp [atom]

def mass (f : V → ℝ) (U : Finset V) : ℝ := ∑ i ∈ U, f i

omit [DecidableEq V] in
/-- An edge contributes at most d x y to the scaled upper envelope. -/
theorem envelope_edge (f g : V → ℝ) (c l : ℝ)
    (h : ∀ U, c * (mass g U - mass f U) ≤ l) (hf : ∑ i, f i = 1) :
    c * ∑ i, max (f i) (g i) ≤ c + l := by
  let U := univ.filter (fun i => f i < g i)
  have he : ∑ i, max (f i) (g i) = (∑ i, f i) + (mass g U - mass f U) := by
    unfold mass U
    rw [← sum_sub_distrib, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : f i < g i
    · rw [ite_eq_left hi, max_eq_right hi.le]; ring
    · rw [ite_eq_right hi, max_eq_left (le_of_not_gt hi), add_zero]
  rw [he, hf, mul_add, mul_one]
  exact add_le_add le_rfl (h U)

omit [DecidableEq V] in
theorem Net.envelope {d : X → X → ℝ} {S : Finset X} {l c : ℝ} (N : Net d S l)
    (hc : 0 ≤ c) (μ : X → V → ℝ) (hμ : ∀ x, ∑ i, μ x i = 1)
    (h : ∀ x y U, c * (mass (μ y) U - mass (μ x) U) ≤ d x y) :
    ∃ f : V → ℝ, (∀ x ∈ S, ∀ i, μ x i ≤ f i) ∧ c * ∑ i, f i ≤ c + l := by
  induction N with
  | point x =>
    refine ⟨μ x, ?_, by simp [hμ]⟩
    intro y hy i
    rw [mem_singleton.mp hy]
  | edge x y =>
    refine ⟨fun i => max (μ x i) (μ y i), ?_, envelope_edge _ _ _ _ (h x y) (hμ x)⟩
    intro z hz i
    rcases mem_insert.mp hz with rfl|hz
    · exact le_max_left _ _
    · rw [mem_singleton.mp hz]
      exact le_max_right _ _
  | @join A B a b z _ _ ha hb ia ib =>
    obtain ⟨f, hf, cf⟩ := ia
    obtain ⟨g, hg, cg⟩ := ib
    refine ⟨fun i => max (f i) (g i), ?_, ?_⟩
    · intro x hx i
      rcases mem_union.mp hx with hx | hx
      · exact le_max_of_le_left (hf x hx i)
      · exact le_max_of_le_right (hg x hx i)
    · have hsum : ∑ i, max (f i) (g i) ≤ (∑ i, f i) + (∑ i, g i) - ∑ i, μ z i := by
        rw [← sum_add_distrib, ← sum_sub_distrib]
        apply sum_le_sum
        intro i _
        exact max_le (by linarith [hg z hb i]) (by linarith [hf z ha i])
      rw [hμ z] at hsum
      apply (mul_le_mul_of_nonneg_left hsum hc).trans
      rw [mul_sub, mul_add, mul_one]
      linarith

/-- Every label attained at a terminal contributes one to the envelope. -/
theorem Net.labels {d : X → X → ℝ} {S : Finset X} {l c : ℝ} (N : Net d S l)
    (hc : 0 ≤ c) (μ : X → V → ℝ) (hμ : ∀ x, ∑ i, μ x i = 1)
    (h : ∀ x y U, c * (mass (μ y) U - mass (μ x) U) ≤ d x y)
    (P : Finset V) (hp : P.Nonempty)
    (marks : ∀ v ∈ P, ∃ x ∈ S, μ x = atom v) :
    c * ((P.card : ℝ) - 1) ≤ l := by
  obtain ⟨f, hf, cf⟩ := N.envelope hc μ hμ h
  have hn : ∀ i, 0 ≤ f i := by
    obtain ⟨v,hv⟩ := hp
    obtain ⟨x,hx,he⟩ := marks v hv
    intro i
    apply le_trans _ (hf x hx i)
    rw [he]
    unfold atom
    split <;> norm_num
  have hl : (P.card : ℝ) ≤ ∑ i, f i := by
    calc
      _ = ∑ _i ∈ P, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ P, f i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨x,hx,he⟩ := marks i hi
        simpa [he] using hf x hx i
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)
  rw [mul_sub, mul_one]
  linarith only [mul_le_mul_of_nonneg_left hl hc, cf]

/-- A straight piece of a polygonal path in an equilateral face,
expressed by the two independent changes of barycentric coordinates.
All three labels remain abstract even when their images coincide with
vertices of some other face in the planar development. -/
inductive Pieces (a : ℝ) : (V → ℝ) → (V → ℝ) → ℝ → Prop where
  | stay (f) : Pieces a f f 0
  | face (f g) (i j k : V) (x y : ℝ)
      (step : ∀ v, g v - f v = x * atom j v + y * atom k v - (x+y) * atom i v) :
      Pieces a f g (a * Real.sqrt (x^2 + x*y + y^2))
  | join {f g h l r} : Pieces a f g l → Pieces a g h r → Pieces a f h (l+r)

omit [Fintype V] in
theorem Pieces.control {a l : ℝ} (ha : 0 ≤ a) {f g : V → ℝ}
    (path : Pieces a f g l) (U : Finset V) :
    ratio * a * (mass g U - mass f U) ≤ l := by
  induction path with
  | stay => simp
  | face f g i j k x y step =>
    have hm : mass g U - mass f U =
        ((if j ∈ U then 1 else 0 : ℝ) - (if i ∈ U then 1 else 0)) * x +
        ((if k ∈ U then 1 else 0 : ℝ) - (if i ∈ U then 1 else 0)) * y := by
      unfold mass
      rw [← sum_sub_distrib]
      simp_rw [step]
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        atom_sum, atom_sum, atom_sum]
      ring
    have hs : 3 * (mass g U - mass f U)^2 ≤ 4 * (x^2 + x*y + y^2) := by
      rw [hm]
      simpa only [decide_eq_true_eq] using
        face_square (decide (i ∈ U)) (decide (j ∈ U)) (decide (k ∈ U)) x y
    rw [mul_comm ratio a, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, ratio_sq, Real.sq_sqrt (by nlinarith [sq_nonneg (x+y)])]
    linarith
  | join _ _ ih ik => linarith

/-- Intrinsic lengths are approximated from above by chains of face segments.
No choice of a particular minimizing geodesic is required. -/
structure EquilateralAtlas (X V : Type*) [DecidableEq V] [Fintype V]
    (d : X → X → ℝ) (a : ℝ) where
  side : 0 < a
  vertex : V → X
  μ : X → V → ℝ
  unit : ∀ i, μ (vertex i) = atom i
  total : ∀ x, ∑ i, μ x i = 1
  chains : ∀ x y r, d x y < r → ∃ l < r, Pieces a (μ x) (μ y) l

variable {a : ℝ} {d : X → X → ℝ}

omit [DecidableEq X] in
theorem EquilateralAtlas.control (A : EquilateralAtlas X V d a) (x y : X) (U : Finset V) :
    ratio * a * (mass (A.μ y) U - mass (A.μ x) U) ≤ d x y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨l,hl,path⟩ := A.chains x y r hr
  exact (path.control A.side.le U).trans hl.le

/-- The lower bound of Lemma 10 for an equilateral atlas. -/
theorem equilateral_lower (A : EquilateralAtlas X V d a) (P : Finset V) (hp : P.Nonempty) :
    ratio * a * ((P.card : ℝ) - 1) ≤ steiner d (P.image A.vertex) := by
  apply le_steiner (hp.image _)
  intro Q l incl N
  apply N.labels (mul_nonneg ratio_pos.le A.side.le) A.μ A.total A.control P hp
  exact fun v hv => ⟨_, incl (mem_image_of_mem _ hv), A.unit v⟩

end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace

section Triple
variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {S T : Finset X} {l k : ℝ}

def Junction (x y z : X) (r : ℝ) : Prop :=
  ∃ o : X, dist x o + dist y o + dist z o ≤ r

omit [DecidableEq X] in
theorem Junction.rotate {x y z : X} (h : Junction x y z l) : Junction y z x l := by
  obtain ⟨o,ho⟩ := h
  exact ⟨o, by linarith⟩

omit [DecidableEq X] in
theorem Junction.add {x y z : X} (h : Junction x y z l) (hk : 0 ≤ k) :
    Junction x y z (l+k) := by
  obtain ⟨o,ho⟩ := h
  exact ⟨o, by linarith⟩

omit [DecidableEq X] in
theorem Junction.extend {x y z p : X} (h : Junction x y p l) (hk : dist z p ≤ k) :
    Junction x y z (l+k) := by
  obtain ⟨o,ho⟩ := h
  exact ⟨o, by linarith [dist_triangle z p o]⟩

/-- A three-terminal subnetwork can be replaced by a single star. -/
theorem Net.triple (N : Net dist S l) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Junction x y z l := by
  induction N with
  | point u =>
    intro x hx y hy z hz
    exact ⟨u, by simp [mem_singleton.mp hx, mem_singleton.mp hy, mem_singleton.mp hz]⟩
  | edge u v =>
    simp only [mem_insert, mem_singleton]
    rintro x (hx|hx) y (hy|hy) z (hz|hz) <;> rw [hx,hy,hz] <;>
      first | (refine ⟨u, ?_⟩; simp [dist_comm, dist_nonneg]; done)
            | (refine ⟨v, ?_⟩; simp [dist_nonneg])
  | @join A B a b p na nb pa pb ia ib =>
    intro x hx y hy z hz
    rcases mem_union.mp hx with hx | hx <;>
      rcases mem_union.mp hy with hy | hy <;>
      rcases mem_union.mp hz with hz | hz
    · exact (ia _ hx _ hy _ hz).add (nb.nonneg fun _ _ => dist_nonneg)
    · exact (ia _ hx _ hy _ pa).extend (nb.diameter _ hz _ pb)
    · exact ((ia _ hz _ hx _ pa).extend (nb.diameter _ hy _ pb)).rotate
    · rw [add_comm]
      exact ((ib _ hy _ hz _ pb).extend (na.diameter _ hx _ pa)).rotate.rotate
    · exact ((ia _ hy _ hz _ pa).extend (nb.diameter _ hx _ pb)).rotate.rotate
    · rw [add_comm]
      exact ((ib _ hz _ hx _ pb).extend (na.diameter _ hy _ pa)).rotate
    · rw [add_comm]
      exact (ib _ hx _ hy _ pb).extend (na.diameter _ hz _ pa)
    · rw [add_comm]
      exact (ib _ hx _ hy _ hz).add (na.nonneg fun _ _ => dist_nonneg)

theorem triple_span (A B C : X) : span dist {A,B,C} ≤ dist A B + dist A C := by
  have hn := (Net.edge (d := dist) A B).join (Net.edge A C)
    (z := A) (by simp) (by simp)
  have he : ({A,B} : Finset X) ∪ {A,C} = {A,B,C} := by
    ext z; simp
  rw [he] at hn
  exact hn.span_le fun _ _ => dist_nonneg

end Triple

/-! A purely algebraic estimate. a,b,c are the sides opposite the arms x,y,z. -/
section Algebra

private theorem to_ratio {m l : ℝ} (hl : 0 ≤ l) (h : 3 * m^2 ≤ 4 * l^2) :
    ratio * m ≤ l := by
  apply le_of_sq_le_sq _ hl
  rw [mul_pow, ratio_sq]
  linarith

private theorem heavy {x y z a b c m : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : 0 ≤ m) (hab : m ≤ a + b) (hac : m ≤ a + c)
    (h : x*a^2 + y*b^2 + z*c^2 ≤ (x+y+z)*(x*y+y*z+z*x))
    (hl : y+z ≤ x) : ratio*m ≤ x+y+z := by
  have h1 : m^2 ≤ (a+b)^2 := by gcongr
  have h2 : m^2 ≤ (a+c)^2 := by gcongr
  have h3 : 3*(x*y+y*z+z*x) ≤ 4*x*(y+z) := by
    nlinarith [sq_nonneg (y-z), mul_le_mul_of_nonneg_right hl (show 0 ≤ y+z by positivity)]
  have hs : x*(y+z)*m^2 ≤ (x+y+z)*(x*a^2+y*b^2+z*c^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < y+z by positivity)
    have i := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x*y*(y+z) by positivity)
    have j := mul_le_mul_of_nonneg_left h2 (show 0 ≤ x*z*(y+z) by positivity)
    have i' := mul_nonneg hy.le (sq_nonneg (x*a-(y+z)*b))
    have j' := mul_nonneg hz.le (sq_nonneg (x*a-(y+z)*c))
    linarith only [i,j,i',j']
  apply to_ratio (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < x*(y+z) by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_left h (show 0 ≤ x+y+z by positivity),
    mul_le_mul_of_nonneg_left h3 (sq_nonneg (x+y+z))]

theorem arm_bound {x y z a b c m : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : 0 ≤ m) (hab : m ≤ a + b) (hac : m ≤ a + c) (hbc : m ≤ b + c)
    (h : x*a^2 + y*b^2 + z*c^2 ≤ (x+y+z)*(x*y+y*z+z*x)) :
    ratio*m ≤ x+y+z := by
  by_cases u : y+z ≤ x
  · exact heavy hx hy hz hm hab hac h u
  by_cases v : z+x ≤ y
  · have h' := heavy (a := b) (b := c) (c := a) hy hz hx hm hbc (by linarith)
      (by linarith only [h]) v
    linarith
  by_cases w : x+y ≤ z
  · have h' := heavy (a := c) (b := a) (c := b) hz hx hy hm (by linarith) (by linarith)
      (by linarith only [h]) w
    linarith
  have hs : (x+y+z)*m ≤ 2*(x*a+y*b+z*c) := by
    linarith only [mul_le_mul_of_nonneg_left hab (show 0 ≤ x+y-z by linarith),
      mul_le_mul_of_nonneg_left hac (show 0 ≤ z+x-y by linarith),
      mul_le_mul_of_nonneg_left hbc (show 0 ≤ y+z-x by linarith)]
  have hsq : ((x+y+z)*m)^2 ≤ (2*(x*a+y*b+z*c))^2 := by gcongr
  have hq : 3*(x*y+y*z+z*x) ≤ (x+y+z)^2 := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
  apply to_ratio (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (x+y+z)^2 by positivity)
  linarith only [hsq, mul_le_mul_of_nonneg_left h (show 0 ≤ x+y+z by positivity),
    mul_le_mul_of_nonneg_left hq (sq_nonneg (x+y+z)),
    mul_nonneg (mul_pos hx hy).le (sq_nonneg (a-b)),
    mul_nonneg (mul_pos hy hz).le (sq_nonneg (b-c)),
    mul_nonneg (mul_pos hz hx).le (sq_nonneg (c-a))]

end Algebra

end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- Weighted variance, using reciprocals of the three arm lengths and
clearing denominators. The resulting slack is a squared norm. -/
theorem variance_bound (A B C : E) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (u : ‖A‖ = x) (v : ‖B‖ = y) (w : ‖C‖ = z) :
    x*‖B-C‖^2 + y*‖A-C‖^2 + z*‖A-B‖^2 ≤ (x+y+z)*(x*y+y*z+z*x) := by
  have hn := sq_nonneg ‖(y*z) • A + (x*z) • B + (x*y) • C‖
  rw [← real_inner_self_eq_norm_sq] at hn
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hn
  simp only [real_inner_self_eq_norm_sq, u, v, w] at hn
  rw [real_inner_comm A B, real_inner_comm A C, real_inner_comm B C] at hn
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, u, v, w]
  apply le_of_mul_le_mul_left _ (show 0 < x*y*z by positivity)
  linarith only [hn]

/-- Every star satisfies the sharp comparison, with no angle hypothesis. -/
theorem star_comparison (A B C O : E) :
    ratio * span dist {A,B,C} ≤ dist A O + dist B O + dist C O := by
  have eqB : ({B,A,C} : Finset E) = {A,B,C} := by ext; simp [or_left_comm]
  have eqC : ({C,A,B} : Finset E) = {A,B,C} := by ext; simp [or_comm, or_left_comm]
  have ha := triple_span A B C
  have hb := triple_span B A C
  have hc := triple_span C A B
  rw [eqB, dist_comm B A] at hb
  rw [eqC, dist_comm C A, dist_comm C B] at hc
  have pr : ratio * span dist {A,B,C} ≤ span dist {A,B,C} := by
    apply mul_le_of_le_one_left _ ratio_le_one
    exact le_span (insert_nonempty _ _) fun _ h => h.nonneg fun _ _ => dist_nonneg
  by_cases ax : A = O
  · subst O
    rw [dist_self, dist_comm B A, dist_comm C A]; linarith
  by_cases bx : B = O
  · subst O
    rw [dist_self, dist_comm C B]; linarith
  by_cases cx : C = O
  · subst O
    rw [dist_self]; linarith
  have h := variance_bound (A-O) (B-O) (C-O)
    (dist_pos.mpr ax) (dist_pos.mpr bx) (dist_pos.mpr cx)
    (dist_eq_norm _ _).symm (dist_eq_norm _ _).symm (dist_eq_norm _ _).symm
  simp only [sub_sub_sub_cancel_right, ← dist_eq_norm] at h
  have hm : 0 ≤ span dist {A,B,C} :=
    le_span (insert_nonempty _ _) fun _ hn => hn.nonneg fun _ _ => dist_nonneg
  exact arm_bound (dist_pos.mpr ax) (dist_pos.mpr bx) (dist_pos.mpr cx) hm
    (by linarith : span dist {A,B,C} ≤ dist B C + dist A C)
    (by linarith : span dist {A,B,C} ≤ dist B C + dist A B)
    (by linarith : span dist {A,B,C} ≤ dist A C + dist A B) h

/-- The full three-terminal theorem, allowing arbitrarily many extra vertices. -/
theorem three_points (A B C : E) : Bound dist {A,B,C} := by
  apply le_steiner (insert_nonempty _ _)
  intro Q r incl N
  obtain ⟨O,hO⟩ := N.triple A (incl (by simp)) B (incl (by simp)) C (incl (by simp))
  exact (star_comparison A B C O).trans hO

theorem at_most_three (P : Finset E) (hlo : 2 ≤ P.card) (hhi : P.card ≤ 3) :
    Bound dist P := by
  rcases (show P.card = 2 ∨ P.card = 3 by omega) with h | h
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h
    exact two_points x y
  · obtain ⟨x, y, z, _, _, _, rfl⟩ := Finset.card_eq_three.mp h
    exact three_points x y z

end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {S P : Finset X} {d : X → X → ℝ} {a l : ℝ}

/-- The elementary lower bound for networks whose vertices are a-separated. -/
theorem Net.separated (N : Net d S l) (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a ≤ d x y) :
    a * ((S.card : ℝ) - 1) ≤ l := by
  induction N with
  | point => simp
  | edge x y =>
    by_cases h : x = y
    · subst y; simpa using hd x x
    · rw [card_pair h]; norm_num; exact sep x (by simp) y (by simp) h
  | @join A B r s z _ _ hA hB iA iB =>
    specialize iA (fun x hx y hy => sep x (mem_union_left _ hx) y (mem_union_left _ hy))
    specialize iB (fun x hx y hy => sep x (mem_union_right _ hx) y (mem_union_right _ hy))
    have hc : (A ∪ B).card + 1 ≤ A.card + B.card := by
      rw [← card_union_add_card_inter]
      exact Nat.add_le_add_left (card_pos.mpr ⟨z,mem_inter.mpr ⟨hA,hB⟩⟩) _
    have hr : ((A ∪ B).card : ℝ) + 1 ≤ A.card + (B.card : ℝ) := by exact_mod_cast hc
    linarith only [iA, iB, mul_le_mul_of_nonneg_left hr ha]

theorem span_separated (hp : P.Nonempty) (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y)
    (sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → a ≤ d x y) :
    a * ((P.card : ℝ) - 1) ≤ span d P :=
  le_span hp fun _ N => N.separated ha hd sep

theorem span_diameter (hp : P.Nonempty) (hd : ∀ x y, 0 ≤ d x y)
    (diam : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d x y ≤ a) :
    span d P ≤ a * ((P.card : ℝ) - 1) := by
  obtain ⟨x,hx⟩ := hp
  have hn := star d x (P.erase x)
  rw [insert_erase hx] at hn
  apply (hn.span_le hd).trans
  calc
    _ ≤ ∑ _y ∈ P.erase x, a := by
      apply sum_le_sum
      intro y hy
      exact diam _ hx _ (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x,hx⟩)]
      push_cast
      ring

/-- Attainment of both costs on a centered equilateral triangle. -/
theorem equilateral_costs (A B C O : Plane) (r s : ℝ) (hs : 0 < s)
    (hAB : dist A B = s) (hAC : dist A C = s) (hBC : dist B C = s)
    (hA : dist A O = r) (hB : dist B O = r) (hC : dist C O = r)
    (hscale : ratio * (2*s) = 3*r) :
    ({A,B,C} : Finset Plane).card = 3 ∧ span dist {A,B,C} = 2*s ∧
      steiner dist {A,B,C} = 3*r := by
  have hcard : ({A,B,C} : Finset Plane).card = 3 :=
    card_eq_three.mpr ⟨A,B,C,dist_pos.mp (hAB.symm ▸ hs),dist_pos.mp (hAC.symm ▸ hs),
      dist_pos.mp (hBC.symm ▸ hs),rfl⟩
  have sep : ∀ x ∈ ({A,B,C} : Finset Plane), ∀ y ∈ ({A,B,C} : Finset Plane),
      x ≠ y → s ≤ dist x y := by
    simp only [mem_insert, mem_singleton]
    rintro x (hx|hx|hx) y (hy|hy|hy) h <;> subst x y <;>
      first | exact (h rfl).elim | exact hAB.ge | exact hAC.ge | exact hBC.ge |
        (rw [dist_comm]; first | exact hAB.ge | exact hAC.ge | exact hBC.ge)
  have he : span dist {A,B,C} = 2*s := by
    have hl := span_separated (insert_nonempty _ _) hs.le (fun _ _ => dist_nonneg) sep
    rw [hcard] at hl
    push_cast at hl
    exact le_antisymm (by linarith [triple_span A B C]) (by linarith)
  refine ⟨hcard, he, le_antisymm ?_ ?_⟩
  · have N := ((Net.edge (d := dist) A O).join (Net.edge B O)
        (z := O) (by simp) (by simp)).join (Net.edge C O) (z := O) (by simp) (by simp)
    have h := N.steiner_le (P := {A,B,C}) (fun _ _ => dist_nonneg)
      (by intro x hx; simp at hx ⊢; tauto)
    linarith
  · rw [← hscale, ← he]
    exact three_points A B C

/-- A Euclidean example proving that no larger uniform constant is possible. -/
theorem sharp_example : ∃ P : Finset Plane, P.card = 3 ∧
    span dist P = 4 * Real.sqrt 3 ∧ steiner dist P = 6 := by
  let A : Plane := !₂[2,0]
  let B : Plane := !₂[-1,Real.sqrt 3]
  let C : Plane := !₂[-1,-Real.sqrt 3]
  let O : Plane := !₂[0,0]
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h : ({A,B,C} : Finset Plane).card = 3 ∧
      span dist {A,B,C} = 2 * (2 * Real.sqrt 3) ∧ steiner dist {A,B,C} = 3 * 2 := by
    apply equilateral_costs A B C O 2 (2 * Real.sqrt 3) (by positivity)
    all_goals first
      | (rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
         refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
         norm_num [A, B, C, O, Real.dist_eq, sq_abs]
         all_goals nlinarith)
      | (unfold ratio; nlinarith)
  refine ⟨{A,B,C}, h.1, ?_, ?_⟩ <;> linarith [h.2.1,h.2.2]

theorem sharp_upper {c : ℝ}
    (valid : ∀ P : Finset Plane, 2 ≤ P.card → c * span dist P ≤ steiner dist P) :
    c ≤ ratio := by
  obtain ⟨P,hP,hM,hS⟩ := sharp_example
  have h := valid P (by omega)
  rw [hM,hS] at h
  apply le_of_mul_le_mul_right _ (show 0 < 4 * Real.sqrt 3 by positivity)
  unfold ratio
  linarith only [h, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {d b : X → X → ℝ} {S T P : Finset X} {l : ℝ}

/-- Span comparison for a map defined on a prescribed set of vertices. -/
theorem Net.map_le {e : Y → Y → ℝ} (f : X → Y) (N : Net d S l)
    (contract : ∀ x ∈ S, ∀ y ∈ S, e (f x) (f y) ≤ d x y) :
    ∃ r ≤ l, Net e (S.image f) r := by
  induction N with
  | point u => exact ⟨0, le_rfl, by simpa using Net.point (d := e) (f u)⟩
  | edge u v =>
    exact ⟨_, contract u (by simp) v (by simp), by simpa using Net.edge (d := e) (f u) (f v)⟩
  | @join A B a b z _ _ ha hb ia ib =>
    obtain ⟨r,hr,na⟩ := ia fun x hx y hy => contract x (mem_union_left _ hx) y (mem_union_left _ hy)
    obtain ⟨s,hs,nb⟩ := ib fun x hx y hy => contract x (mem_union_right _ hx) y (mem_union_right _ hy)
    rw [image_union]
    exact ⟨_, add_le_add hr hs, na.join nb (z := f z)
      (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)⟩

theorem span_map {e : Y → Y → ℝ} (f : X → Y) (hp : P.Nonempty)
    (he : ∀ x y, 0 ≤ e x y) (contract : ∀ x ∈ P, ∀ y ∈ P, e (f x) (f y) ≤ d x y) :
    span e (P.image f) ≤ span d P := by
  apply le_span hp
  intro l N
  obtain ⟨_,hr,hn⟩ := N.map_le f contract
  exact (hn.span_le he).trans hr

theorem span_mono (hp : P.Nonempty) (hb : ∀ x y, 0 ≤ b x y)
    (hle : ∀ x y, b x y ≤ d x y) : span b P ≤ span d P := by
  simpa using span_map (d := d) id hp hb (fun x _ y _ => hle x y)

theorem span_singleton (hb : ∀ x y, 0 ≤ b x y) (x : X) : span b {x} = 0 :=
  le_antisymm ((Net.point x).span_le hb) <|
    le_span (singleton_nonempty x) fun _ N => N.nonneg hb

/-- Two networks sharing a vertex can be joined in the same ambient weights. -/
theorem span_join (hd : ∀ x y, 0 ≤ d x y) {z : X} (hs : z ∈ S) (ht : z ∈ T) :
    span d (S ∪ T) ≤ span d S + span d T := by
  rw [← sub_le_iff_le_add]
  apply le_span ⟨z, hs⟩
  intro r nr
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_span ⟨z,ht⟩
  intro s ns
  rw [sub_le_iff_le_add']
  exact (nr.join ns hs ht).span_le hd

theorem span_insert_le (hd : ∀ x y, 0 ≤ d x y) {y : X} (hy : y ∈ S) (x : X) :
    span d (insert x S) ≤ span d S + d x y := by
  have he : S ∪ {x,y} = insert x S := by
    ext z; by_cases h : z = y <;> simp [h,hy,or_comm]
  rw [← he]
  exact (span_join hd hy (by simp : y ∈ ({x,y} : Finset X))).trans
    (add_le_add le_rfl ((Net.edge x y).span_le hd))

/-- Ultrametric inequalities. Separation is only needed for strict monotonicity. -/
structure Ultra (d : X → X → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  swap : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ max (d x y) (d y z)

private theorem Net.bridge {r : ℝ} {x y : X} (na : Net d S l) (nb : Net d T r)
    (hx : x ∈ S) (hy : y ∈ T) : Net d (S ∪ T) ((l + d x y) + r) := by
  have h := (na.join (Net.edge x y) hx (by simp)).join nb
    (z := y) (by simp) hy
  have e : S ∪ {x,y} ∪ T = S ∪ T := by
    ext z; by_cases h : z = x <;> by_cases k : z = y <;> simp [h,k,hx,hy]
  rw [e] at h
  exact h

private theorem erase_union (S T : Finset X) (x : X) :
    (S ∪ T).erase x = S.erase x ∪ T.erase x := by
  ext p
  simp only [mem_erase, mem_union]
  tauto

private theorem Net.dropJoin {r : ℝ} (U : Ultra d) (x : X)
    (na : Net d S l) (nb : Net d T r)

    (ia : (S.erase x).Nonempty → ∃ p ∈ S.erase x, ∃ s, Net d (S.erase x) s ∧ s + d x p ≤ l)
    (ib : (T.erase x).Nonempty → ∃ p ∈ T.erase x, ∃ s, Net d (T.erase x) s ∧ s + d x p ≤ r)
    (hne : ((S ∪ T).erase x).Nonempty) :
    ∃ p ∈ (S ∪ T).erase x, ∃ s, Net d ((S ∪ T).erase x) s ∧ s + d x p ≤ l + r := by
  rw [erase_union] at hne ⊢
  by_cases ea : (S.erase x).Nonempty
  · obtain ⟨a,ma,u,nu,hu⟩ := ia ea
    by_cases eb : (T.erase x).Nonempty
    · obtain ⟨b,mb,v,nv,hv⟩ := ib eb
      have h := U.tri a x b
      rw [U.swap a x] at h
      rcases le_total (d x a) (d x b) with hle|hle
      · rw [max_eq_right hle] at h
        exact ⟨a,mem_union_left _ ma,_,nu.bridge nv ma mb,by linarith⟩
      · rw [max_eq_left hle] at h
        exact ⟨b,mem_union_right _ mb,_,nu.bridge nv ma mb,by linarith⟩
    · rw [not_nonempty_iff_eq_empty.mp eb, union_empty]
      exact ⟨a,ma,u,nu,hu.trans (le_add_of_nonneg_right (nb.nonneg U.nn))⟩
  · rw [not_nonempty_iff_eq_empty.mp ea, empty_union] at hne ⊢
    obtain ⟨b,mb,v,nv,hv⟩ := ib hne
    exact ⟨b,mb,v,nv,hv.trans (le_add_of_nonneg_left (na.nonneg U.nn))⟩

/-- Deleting any one vertex from an ultrametric network saves at least
the distance to some remaining vertex, even if the vertex was not a leaf. -/
theorem Net.drop (U : Ultra d) (x : X) (N : Net d S l) (hx : x ∈ S)
    (hne : (S.erase x).Nonempty) :
    ∃ p ∈ S.erase x, ∃ s, Net d (S.erase x) s ∧ s + d x p ≤ l := by
  induction N with
  | point a =>
    rw [mem_singleton.mp hx] at hne
    simp at hne
  | edge a b =>
    by_cases h : a = b
    · subst b
      simp at hx
      simp [hx] at hne
    rcases mem_insert.mp hx with e|e
    · subst x
      rw [erase_insert (by simpa using h : a ∉ ({b} : Finset X))]
      exact ⟨b,by simp,0,Net.point b,by simp⟩
    · rw [mem_singleton.mp e, Finset.pair_comm, erase_insert (by simpa using Ne.symm h : b ∉ ({a} : Finset X))]
      exact ⟨a, by simp,0,Net.point a,by simp [U.swap b a]⟩
  | @join A B a b z na nb za zb ia ib =>
    by_cases xa : x ∈ A
    · by_cases xb : x ∈ B
      · exact dropJoin U x na nb (ia xa) (ib xb) hne
      · have hz := mem_erase.mpr (show z ≠ x ∧ z ∈ A from ⟨fun e => xb (e ▸ zb), za⟩)
        obtain ⟨p,hp,u,nu,hu⟩ := ia xa ⟨z,hz⟩
        rw [erase_union, erase_eq_of_notMem xb]
        exact ⟨p,mem_union_left _ hp,_,nu.join nb hz zb,by linarith⟩
    · have xb := (mem_union.mp hx).resolve_left xa
      have hz := mem_erase.mpr (show z ≠ x ∧ z ∈ B from ⟨fun e => xa (e ▸ za), zb⟩)
      obtain ⟨p,hp,u,nu,hu⟩ := ib xb ⟨z,hz⟩
      rw [erase_union, erase_eq_of_notMem xa]
      exact ⟨p,mem_union_right _ hp,_,na.join nu za hz,by linarith⟩

theorem Ultra.insert_cost (U : Ultra b) {x y : X} (hx : x ∉ S) (hy : y ∈ S)
    (hmin : ∀ z ∈ S, b x y ≤ b x z) :
    span b (insert x S) = span b S + b x y := by
  apply le_antisymm (span_insert_le U.nn hy _)
  apply le_span (insert_nonempty _ _)
  intro r N
  have hne : ((insert x S).erase x).Nonempty := by
    rw [erase_insert hx]; exact ⟨y,hy⟩
  have h := N.drop U x (mem_insert_self _ _) hne
  rw [erase_insert hx] at h
  obtain ⟨p,hp,s,ns,hs⟩ := h
  exact (add_le_add (ns.span_le U.nn) (hmin p hp)).trans hs

end GilbertPollak
end
