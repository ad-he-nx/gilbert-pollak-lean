module

public import GilbertPollak.Straightness

@[expose] public section

/-!
## Optimal trees in a developed intrinsic space
-/
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset
open scoped Classical RealInnerProductSpace
variable {X V : Type*} [DecidableEq X] [MetricSpace X] [ProperSpace X]
    {P A B C : Finset X} {z : X}

structure Geometry (X V : Type*) [MetricSpace X] where
  v : V → X
  f : X → Plane
  short : ∀ x y, dist (f x) (f y) ≤ dist x y
  sub : Subdivides (dist (α := X))
  star : StarMetric dist f
  flat : FlatOff dist f v

variable {G : Geometry X V}

def Clean (G : Geometry X V) (x y : X) :=
  ∀ i, G.v i ≠ x → G.v i ≠ y → dist x y < dist x (G.v i) + dist (G.v i) y

omit [DecidableEq X] in
theorem Clean.eq {x y : X} (h : Clean G x y) : dist x y = dist (G.f x) (G.f y) := by
  rcases maximal_any G.f G.v G.short G.sub G.star G.flat x y with he|⟨j,hj,hk,he⟩
  · exact he
  · exact ((h j (dist_pos.mp hj).symm (dist_pos.mp hk)).ne he).elim

theorem steiner_le_rooted (hP : P.Nonempty) (z : X) :
    steiner dist P ≤ rootedCost P z := steiner_mono hP (subset_insert _ _)

structure ThreeWay (P A B C : Finset X) (z : X) : Prop where
  cover : A ∪ B ∪ C = P
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  na : A.Nonempty
  nb : B.Nonempty
  nc : C.Nonempty
  cost : rootedCost A z + rootedCost B z + rootedCost C z ≤ steiner dist P

namespace ThreeWay
variable (h : ThreeWay P A B C z)
include h

omit [ProperSpace X] in
theorem flip : ThreeWay P B A C z :=
  ⟨by rw [union_comm B A,h.cover],h.ab.symm,h.bc,h.ac,h.nb,h.na,h.nc,
    by rw [add_comm (rootedCost B z)]; exact h.cost⟩

omit [ProperSpace X] in
theorem rotate : ThreeWay P B C A z :=
  ⟨by rw [show B ∪ C ∪ A = A ∪ B ∪ C by ac_rfl,h.cover],
    h.bc,h.ab.symm,h.ac.symm,h.nb,h.nc,h.na,by linarith only [h.cost]⟩

theorem tight :
    rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z :=
  h.cost.trans (steiner_le_rooted (h.nc.mono subset_union_right) _ |>.trans' (le_of_eq (congrArg (steiner dist) h.cover.symm)))

theorem first_label (bad : Reduced dist G.v P) (i : V) (he : G.v i = z) : A = {z} := by
  have hh : rootedCost A z + rootedCost (B ∪ C) z ≤ steiner dist P := by
    linarith only [h.cost,rooted_join B C z]
  rw [← he] at hh
  rcases bad.cut i A (B ∪ C) (by rw [← union_assoc,h.cover])
    (disjoint_union_right.mpr ⟨h.ab,h.ac⟩) h.na (h.nb.mono subset_union_left) hh with e|e
  · exact e.trans (by rw [he])
  · obtain ⟨b,hb⟩ := h.nb
    obtain ⟨c,hc⟩ := h.nc
    have eb : b = G.v i := mem_singleton.mp (e ▸ mem_union_left C hb)
    have ec : c = G.v i := mem_singleton.mp (e ▸ mem_union_right B hc)
    exact (disjoint_left.mp h.bc hb ((eb.trans ec.symm).symm ▸ hc)).elim

theorem not_label (bad : Reduced dist G.v P) (i : V) : z ≠ G.v i := by
  intro he
  have hA := h.first_label bad i he.symm
  have hB := h.rotate.first_label bad i he.symm
  exact disjoint_left.mp h.ab (by rw [hA];exact mem_singleton_self z) (by simp [hB])

theorem outside (bad : Reduced dist G.v P) : z ∉ P := by
  intro hz
  obtain ⟨i,hi⟩ := bad.labels z hz
  exact h.not_label bad i hi.symm

theorem chart (bad : Reduced dist G.v P) : ∃ ε > 0, Chart G.f z ε :=
  G.flat z (fun i => dist_pos.mpr (h.not_label bad i))

end ThreeWay

/-- An optimal rooted subtree in context. If the root itself is not a
terminal, there are two nonempty branches on the other side. -/
structure Context (P A C : Finset X) (r : X) : Prop where
  cover : A ∪ C = P
  apart : Disjoint A C
  inside : A.Nonempty
  outside : C.Nonempty
  fresh : r ∉ A
  cost : rootedCost A r + rootedCost C r ≤ steiner dist P
  external : r ∈ P ∨ ∃ D E : Finset X, D.Nonempty ∧ E.Nonempty ∧ D ∪ E = C ∧
    rootedCost D r + rootedCost E r ≤ rootedCost C r

theorem ThreeWay.context (h : ThreeWay P A B C z) (bad : Reduced dist G.v P) :
    Context P A (B ∪ C) z := by
  have hm : A ∪ B ∪ C ⊆ P := le_of_eq h.cover
  refine ⟨by rw [← union_assoc,h.cover], disjoint_union_right.mpr ⟨h.ab,h.ac⟩,
    h.na,h.nb.mono subset_union_left,fun hz => h.outside bad (hm (by simp [hz])),
    by linarith only [h.cost,rooted_join B C z],?_⟩
  exact Or.inr ⟨B,C,h.nb,h.nc,rfl,tight_left h.rotate.tight⟩

variable {r : X}

omit [ProperSpace X] in
theorem Context.branch (h : Context P A C r) (p : Partition A)
    (e : rootedCost A r = p.price r z) : ThreeWay P p.left p.right C z := by
  have sl : p.left ⊆ A := subset_union_left.trans p.sub
  have sr : p.right ⊆ A := subset_union_right.trans p.sub
  refine ⟨by rw [p.cover,h.cover],p.apart,Disjoint.mono_left sl h.apart,
    Disjoint.mono_left sr h.apart,p.first,p.second,h.outside,?_⟩
  unfold Partition.price at e
  linarith only [e,h.cost,rooted_move C z r,dist_comm z r]

theorem Context.positive (h : Context P A C r) (bad : Reduced dist G.v P)
    (p : Partition A) (e : rootedCost A r = p.price r z) : r ≠ z := by
  intro hz
  subst z
  have hr := (h.branch p e).outside bad
  obtain ⟨D,E,nd,ne,he,ht⟩ := h.external.resolve_left hr
  have hs : p.left ∪ p.right ∪ D ∪ E = P := by rw [union_assoc,p.cover,he,h.cover]
  have hno : r ∉ p.left ∪ p.right ∪ D ∪ E := hs.symm ▸ hr
  simp only [mem_union,not_or] at hno
  obtain ⟨ε,hε,ch⟩ := (h.branch p e).chart bad
  apply no_four_branches ch hε G.sub hno.1.1.1 hno.1.1.2 hno.1.2 hno.2 p.first p.second nd ne
  rw [hs]
  exact le_trans (by linarith only [(h.branch p e).cost,ht]) (steiner_le_rooted (h.inside.mono (subset_union_left.trans (le_of_eq h.cover))) _)


omit [ProperSpace X] in
theorem Context.clean (h : Context P A C r) (bad : Reduced dist G.v P)
    (e : dist r z + rootedCost A z ≤ rootedCost A r) : Clean G r z := by
  intro i hi hj
  by_contra! hle
  have tight : rootedCost A (G.v i) + rootedCost C (G.v i) ≤ steiner dist P := by
    linarith only [hle,e,h.cost,rooted_move A (G.v i) z,
      rooted_move C (G.v i) r,dist_comm r (G.v i)]
  rcases bad.cut i A C h.cover h.apart h.inside h.outside tight with ha|hc
  · rw [ha,rooted_singleton,rooted_singleton] at e
    linarith only [hle,e,dist_pos.mpr hj,dist_comm z (G.v i)]
  · have ee : insert (G.v i) A = P := by rw [← h.cover,hc];ext x;simp [or_comm]
    have he : rootedCost A (G.v i) = steiner dist P := by rw [rootedCost,ee]
    have hC := h.cost
    rw [hc,rooted_singleton] at hC
    linarith only [hle,e,hC,rooted_move A (G.v i) z,he,dist_pos.mpr hi,dist_comm r (G.v i)]

end GilbertPollak.Intrinsic
end

/-!
## A full tree with trivalent interior junctions

Interior is witnessed by arbitrarily short triples in equilibrium.
These will supply lifts for perturbed junctions.
-/
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset
open scoped Classical RealInnerProductSpace
variable {X V : Type*} [DecidableEq X] [MetricSpace X] [ProperSpace X]
    {G : Geometry X V} {P A B C : Finset X} {r z : X}

def Interior (G : Geometry X V) (z : X) : Prop :=
  (∀ i, z ≠ G.v i) ∧ ∀ δ > 0, ∃ a b c,
    dist z a < δ ∧ dist z b < δ ∧ dist z c < δ ∧
    G.f z ≠ G.f a ∧ G.f z ≠ G.f b ∧ G.f z ≠ G.f c ∧
    ⟪unit (G.f z) (G.f a),unit (G.f z) (G.f b)⟫ = -(1/2 : ℝ) ∧
    unit (G.f z) (G.f a) + unit (G.f z) (G.f b) + unit (G.f z) (G.f c) = 0

theorem ThreeWay.regular (H : ThreeWay P A B C z) (bad : Reduced dist G.v P)
    {u v : X} (hu : HasRay z A u) (hv : HasRay z B v)
    (eu : dist z u = dist (G.f z) (G.f u)) (ev : dist z v = dist (G.f z) (G.f v)) :
    Interior G z ∧ ⟪unit (G.f z) (G.f u),unit (G.f z) (G.f v)⟫ = -(1/2 : ℝ) := by
  obtain ⟨ε,hε,ch⟩ := H.chart bad
  have hc : z ∉ C := fun hz => H.outside bad ((le_of_eq H.cover) (mem_union_right _ hz))
  have triple (δ : ℝ) (hd : 0 < δ) :
      ∃ a b c, Tiny z A a δ ∧ Tiny z B b δ ∧ Tiny z C c δ ∧
        G.f z ≠ G.f a ∧ G.f z ≠ G.f b ∧ G.f z ≠ G.f c ∧
        unit (G.f z) (G.f a) = unit (G.f z) (G.f u) ∧
        unit (G.f z) (G.f b) = unit (G.f z) (G.f v) ∧
        ⟪unit (G.f z) (G.f a),unit (G.f z) (G.f b)⟫ = -(1/2 : ℝ) ∧
        unit (G.f z) (G.f a) + unit (G.f z) (G.f b) + unit (G.f z) (G.f c) = 0 := by
    let s := min δ ε
    have hs : 0 < s := lt_min hd hε
    have sh : Chart G.f z s := fun x y hx hy =>
      ch x y (hx.trans_le (min_le_right _ _)) (hy.trans_le (min_le_right _ _))
    obtain ⟨a,ra,ea⟩ := tiny_direction hs G.sub sh G.short hu eu
    obtain ⟨b,rb,eb⟩ := tiny_direction hs G.sub sh G.short hv ev
    obtain ⟨c,rc⟩ := small_ray hs G.sub H.nc hc
    refine ⟨a,b,c,⟨ra.ray,ra.near.trans_le (min_le_left _ _)⟩,
      ⟨rb.ray,rb.near.trans_le (min_le_left _ _)⟩,⟨rc.ray,rc.near.trans_le (min_le_left _ _)⟩,
      ra.ne sh,rb.ne sh,rc.ne sh,ea,eb,?_⟩
    apply equilibrium (unit_norm (ra.ne sh)) (unit_norm (rb.ne sh)) (unit_norm (rc.ne sh))
      (ra.inner_le sh G.sub rb (tight_left H.tight))
    · exact ra.inner_le sh G.sub rc (tight_left H.flip.rotate.tight)
    · exact rb.inner_le sh G.sub rc (tight_left H.rotate.tight)
  constructor
  · refine ⟨H.not_label bad,?_⟩
    intro δ hd
    obtain ⟨a,b,c,ra,rb,rc,ha,hb,hc,_,_,he⟩ := triple δ hd
    exact ⟨a,b,c,ra.near,rb.near,rc.near,ha,hb,hc,he⟩
  · obtain ⟨a,b,c,_,_,_,_,_,_,ea,eb,he,_⟩ := triple ε hε
    rwa [ea,eb] at he

/-- The head is the terminal itself or the first junction beyond the root.
The two children have nonparallel unit directions. -/
inductive Full (G : Geometry X V) : X → Finset X → X → Prop where
  | tip (r y : X) (hr : r ≠ y) (clear : Clean G r y) : Full G r {y} y
  | split {r A z u v} (p : Partition A) (hr : r ≠ z) (clear : Clean G r z) (free : Interior G z)
      (cost : rootedCost A r = p.price r z)
      (left : Full G z p.left u) (right : Full G z p.right v)
      (angle : ⟪unit (G.f z) (G.f u),unit (G.f z) (G.f v)⟫ = -(1/2 : ℝ)) : Full G r A z

omit [ProperSpace X] in
theorem Full.ne (h : Full G r A z) : r ≠ z := by cases h <;> assumption

omit [ProperSpace X] in
theorem Full.clean (h : Full G r A z) : Clean G r z := by cases h <;> assumption

theorem Full.ray (h : Full G r A z) : HasRay r A z := by
  cases h with
  | tip _ _ hn _ => exact HasRay.here hn
  | split p hn _ _ cost _ _ _ =>
    apply HasRay.stem hn
    rw [cost,Partition.price]
    have h' := rooted_join p.left p.right z
    rw [p.cover] at h'
    linarith

theorem Context.full (h : Context P A C r) (bad : Reduced dist G.v P) : ∃ z, Full G r A z := by
  induction A using Finset.strongInductionOn generalizing C r
  rename_i A ih
  by_cases hn : 2 ≤ A.card
  · obtain ⟨p,z,e,_⟩ := steiner_recursion hn r
    have H := h.branch p e
    have hne := h.positive bad p e
    have hl : p.left ⊂ A := by
      exact ⟨subset_union_left.trans p.sub,fun h => (not_le_of_gt p.smaller.1) (card_le_card h)⟩
    have hr : p.right ⊂ A := by
      exact ⟨subset_union_right.trans p.sub,fun h => (not_le_of_gt p.smaller.2) (card_le_card h)⟩
    obtain ⟨u,hu⟩ := ih p.left hl (H.context bad)
    obtain ⟨v,hv⟩ := ih p.right hr (H.flip.context bad)
    have neat := h.clean (z := z) bad (by
      have hh := rooted_join p.left p.right z
      rw [p.cover] at hh
      rw [e,Partition.price]
      linarith)
    obtain ⟨hr,angle⟩ := H.regular bad hu.ray hv.ray hu.clean.eq hv.clean.eq
    exact ⟨z,Full.split p hne neat hr e hu hv angle⟩
  · have := card_pos.mpr h.inside
    obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : A.card = 1)
    exact ⟨y,Full.tip r y (by simpa using h.fresh) (h.clean bad (by simp [rooted_singleton]))⟩

theorem full (h : Reduced dist G.v P) (hr : r ∈ P) : ∃ z, Full G r (P.erase r) z := by
  have hct : Context P (P.erase r) {r} r := by
    obtain ⟨y,hy,hy'⟩ := exists_mem_ne (by have := h.size; omega : 1 < P.card) r
    refine ⟨by rw [union_comm]; simpa using insert_erase hr,by simp,⟨y,mem_erase.mpr ⟨hy',hy⟩⟩,
      singleton_nonempty _,by simp,?_,Or.inl hr⟩
    rw [rooted_singleton,dist_self,add_zero,rootedCost,insert_erase hr]
  exact hct.full h

end GilbertPollak.Intrinsic
end

/-!
## A target stays between the three arms under small displacements

The coefficients below are the signed two by two minors of the
three vectors from the target. At equilibrium all have the same sign.
-/
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset Filter Topology
open scoped Classical RealInnerProductSpace

def Inside (o a b c : Plane) :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (x+y+z) • o = x • a + y • b + z • c

private theorem minors (a b c : Plane) :
    cross b c • a + cross c a • b + cross a b • c = 0 := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private theorem continuous_cross {a b : ℝ → Plane} {x y : Plane}
    (h : Tendsto a (𝓝 0) (𝓝 x)) (k : Tendsto b (𝓝 0) (𝓝 y)) :
    Tendsto (fun t => cross (a t) (b t)) (𝓝 0) (𝓝 (cross x y)) := by
  have hc : Continuous (fun z : Plane × Plane => cross z.1 z.2) := by
    simp only [cross,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  exact (hc.tendsto (x,y)).comp (h.prodMk_nhds k)

theorem inside_near {o a b c : ℝ → Plane} {p x y z : Plane}
    (ho : Tendsto o (𝓝 0) (𝓝 p)) (ha : Tendsto a (𝓝 0) (𝓝 x))
    (hb : Tendsto b (𝓝 0) (𝓝 y)) (hc : Tendsto c (𝓝 0) (𝓝 z))
    (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (angle : ⟪unit p x,unit p y⟫ = -(1/2 : ℝ))
    (balance : unit p x + unit p y + unit p z = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Inside (o t) (a t) (b t) (c t) := by
  let A := fun t => ‖x-p‖⁻¹ • (a t - o t)
  let B := fun t => ‖y-p‖⁻¹ • (b t - o t)
  let C := fun t => ‖z-p‖⁻¹ • (c t - o t)
  have hA : Tendsto A (𝓝 0) (𝓝 (unit p x)) := tendsto_const_nhds.smul (ha.sub ho)
  have hB : Tendsto B (𝓝 0) (𝓝 (unit p y)) := tendsto_const_nhds.smul (hb.sub ho)
  have hC : Tendsto C (𝓝 0) (𝓝 (unit p z)) := tendsto_const_nhds.smul (hc.sub ho)
  let d := cross (unit p x) (unit p y)
  have hpos : 0 < d * d := mul_self_pos.mpr
    (cross_ne (unit_norm hy) (unit_norm hx) (by rwa [real_inner_comm]))
  have h1 : cross (unit p y) (unit p z) = d := by
    rw [show unit p z = -(unit p x + unit p y) by
      exact eq_neg_of_add_eq_zero_right balance]
    unfold d
    simp [cross]; ring
  have h2 : cross (unit p z) (unit p x) = d := by
    rw [show unit p z = -(unit p x + unit p y) by
      exact eq_neg_of_add_eq_zero_right balance]
    unfold d
    simp [cross]; ring
  have e1 := (continuous_cross hB hC).const_mul d
  have e2 := (continuous_cross hC hA).const_mul d
  have e3 := (continuous_cross hA hB).const_mul d
  rw [h1] at e1
  rw [h2] at e2
  filter_upwards [e1.eventually (eventually_gt_nhds hpos),
    e2.eventually (eventually_gt_nhds hpos),e3.eventually (eventually_gt_nhds hpos)]
    with t h₁ h₂ h₃
  have px := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm))
  have py := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm))
  have pz := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))
  refine ⟨_,_,_,mul_pos h₁ px,mul_pos h₂ py,mul_pos h₃ pz,?_⟩
  have eq := congrArg (fun w : Plane => d • w) (minors (A t) (B t) (C t))
  simp only [smul_zero,smul_add,← mul_smul] at eq
  apply eq_of_sub_eq_zero
  have hh : (d * cross (B t) (C t)) • A t + (d * cross (C t) (A t)) • B t +
      (d * cross (A t) (B t)) • C t = 0 := eq
  conv_rhs => rw [← neg_zero,← hh]
  simp only [A,B,C]
  module

end GilbertPollak.Intrinsic
end

/-!
## Lifting through an intrinsic ball free of vertices
-/
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {X V : Type*} {d : X → X → ℝ} {f : X → Plane} {v : V → X}

def StraightOrVertex (d : X → X → ℝ) (f : X → Plane) (v : V → X) : Prop :=
  ∀ x y, d x y = dist (f x) (f y) ∨ ∃ i, 0 < d x (v i) ∧ 0 < d (v i) y ∧
    d x y = d x (v i) + d (v i) y

/-- On a sufficiently small ball all pairwise distances are Euclidean. -/
theorem StraightOrVertex.ball (h : StraightOrVertex d f v)
    (W : Weights d) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    {z : X} {r : ℝ} (far : ∀ i, 3*r ≤ d z (v i)) :
    ∀ x y, d z x < r → d z y < r → d x y = dist (f x) (f y) := by
  intro x y hx hy
  rcases h x y with he|⟨i,_,hp,hi⟩
  · exact he
  · linarith only [tri z x (v i),tri x z y,W.swap x z,hx,hy,hp,hi,far i]

theorem developed_interpolate {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x y w : Plane} (h : dist x w + dist w y = dist x y)
    (k : dist x w = b/(a+b)*dist x y) :
    (a+b) • w = a • x + b • y := by
  by_cases he : x = y
  · subst y
    rw [dist_self,mul_zero] at k
    rw [dist_eq_zero.mp k,add_smul]
  have hp := dist_pos.mpr he
  have hw : 0 < dist x w := k.symm ▸ mul_pos (div_pos hb (add_pos ha hb)) hp
  have ww := arm_decompose (dist_pos.mp hw)
  have wy := unit_between h hw
  have heq : w-x = (b/(a+b)) • (y-x) := by rw [ww,wy,smul_smul,k]
  have hm := congrArg (fun z : Plane => (a+b) • z) heq
  rw [smul_smul,mul_div_cancel₀ _ (add_pos ha hb).ne'] at hm
  rw [smul_sub,smul_sub,add_smul] at hm
  linear_combination (norm := module) hm

theorem interpolate (W : Weights d) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (sub : Subdivides d) {z : X} {r : ℝ}
    (iso : ∀ x y, d z x < 3*r → d z y < 3*r → d x y = dist (f x) (f y))
    {x y : X} (hx : d z x < r) (hy : d z y < r)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ w, d z w < 3*r ∧ (a+b) • f w = a • f x + b • f y := by
  let t := b/(a+b) * d x y
  have ht : 0 ≤ t := mul_nonneg (by positivity) (W.nn _ _)
  have hle : t ≤ d x y := mul_le_of_le_one_left (W.nn _ _)
    ((div_le_one (add_pos ha hb)).mpr (by linarith))
  obtain ⟨w,hw,hw'⟩ := sub x y t ht hle
  have hzw : d z w < 3*r := by
    linarith only [hx,hy,hw,hle,tri z x w,tri x z y,W.swap x z]
  have hr : r < 3*r := by linarith [W.nn z x]
  refine ⟨w,hzw,developed_interpolate ha hb ?_ ?_⟩
  · rw [← iso _ _ (hx.trans hr) hzw,← iso _ _ hzw (hy.trans hr),
      ← iso _ _ (hx.trans hr) (hy.trans hr),hw,hw']; ring
  · rw [← iso _ _ (hx.trans hr) hzw,← iso _ _ (hx.trans hr) (hy.trans hr)]
    exact hw

theorem StraightOrVertex.triangle (h : StraightOrVertex d f v)
    (W : Weights d) (tri : ∀ a b c, d a c ≤ d a b + d b c) (sub : Subdivides d)
    {z : X} {r : ℝ} (far : ∀ i, 27*r ≤ d z (v i))
    {x y w : X} (hx : d z x < r) (hy : d z y < r) (hw : d z w < r)
    {o : Plane} (inside : Inside o (f x) (f y) (f w)) :
    ∃ b, f b = o ∧ d z b = dist (f z) o := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := inside
  have hr : 0 < r := (W.nn _ _).trans_lt hx
  have iso := h.ball W tri (z := z) (r := 3*(3*r)) (fun i => by linarith only [far i])
  have iso' := h.ball W tri (z := z) (r := 3*r) (fun i => by linarith only [far i,hr])
  obtain ⟨u,hu,hu'⟩ := interpolate W tri sub iso' hx hy ha hb
  obtain ⟨m,hm,hm'⟩ := interpolate W tri sub iso hu (show d z w < 3*r by linarith)
    (add_pos ha hb) hc
  rw [hu',← he] at hm'
  have hf : f m = o := smul_right_injective (M := Plane) (by positivity : a+b+c ≠ 0) hm'
  exact ⟨m,hf,by rw [iso _ _ (by rw [W.self];positivity) hm,hf]⟩

end GilbertPollak.Intrinsic
end

/-!
## Lifting moving junctions and preserving unobstructed edges

A path through an unrelated vertex is strictly longer than the old
edge. There are finitely many such comparisons. Their persistence
ensures the perturbed distance remains a single Euclidean distance.
-/
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {X V : Type*} [MetricSpace X] {G : Geometry X V}

structure Sweep (G : Geometry X V) where
  d : ℝ → X → X → ℝ
  f : ℝ → X → Plane
  weights : ∀ t, Weights (d t)
  tri : ∀ t a b c, d t a c ≤ d t a b + d t b c
  sub : ∀ t, Subdivides (d t)
  cont : ∀ x y, Tendsto (fun t => d t x y) (𝓝 0) (𝓝 (dist x y))
  dev : ∀ x, Tendsto (fun t => f t x) (𝓝 0) (𝓝 (G.f x))
  straight : ∀ᶠ t in 𝓝 (0:ℝ), StraightOrVertex (d t) (f t) G.v

structure Track (S : Sweep G) (x : X) (a : Plane) (k : ℝ → X) : Prop where
  close : Tendsto (fun t => S.d t x (k t)) (𝓝 0) (𝓝 0)
  image : ∀ᶠ t in 𝓝 (0:ℝ), S.f t (k t) = G.f x + t • a
  fixed : ∀ i, G.v i = x → ∀ t, k t = G.v i

variable [Fintype V] {S : Sweep G} {x y : X} {a b : Plane} {k l : ℝ → X}

omit [Fintype V] in
theorem Track.stationary (h : ∀ t, S.f t x = G.f x + t • a) :
    Track S x a (fun _ => x) := by
  refine ⟨?_,Eventually.of_forall h,fun i e _ => e.symm⟩
  simpa only [dist_self] using S.cont x x

theorem Interior.lift (H : Interior G x) (S : Sweep G) (a : Plane) :
    ∃ k, Track S x a k := by
  have far0 : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, 27*r < dist x (G.v i) := by
    refine eventually_all.mpr fun i => ?_
    have h := dist_pos.mpr (H.1 i)
    exact ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).eventually
      (eventually_lt_nhds (by simpa using h : 27*(0:ℝ) < dist x (G.v i)))
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hfar⟩ := (pos.and (far0.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u,v,w,hu,hv,hw,eu,ev,ew,he,eq⟩ := H.2 r hr
  let o := fun t : ℝ => G.f x + t • a
  have ho : Tendsto o (𝓝 0) (𝓝 (G.f x)) := by
    have hc : Continuous o := continuous_const.add (continuous_id.smul continuous_const)
    simpa [o] using hc.tendsto 0
  have far : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 27*r < S.d t x (G.v i) :=
    eventually_all.mpr fun i => (S.cont _ _).eventually (eventually_gt_nhds (hfar i))
  have liftable : ∀ᶠ t in 𝓝 (0:ℝ), ∃ z, S.f t z = o t ∧ S.d t x z = dist (S.f t x) (o t) := by
    have h := inside_near ho (S.dev u) (S.dev v) (S.dev w) eu ev ew he eq
    filter_upwards [S.straight,far,h,(S.cont x u).eventually (eventually_lt_nhds hu),
      (S.cont x v).eventually (eventually_lt_nhds hv),
      (S.cont x w).eventually (eventually_lt_nhds hw)] with t st ft ht ut vt wt
    exact st.triangle (S.weights t) (S.tri t) (S.sub t) (fun i => (ft i).le) ut vt wt ht
  let good := fun (t : ℝ) (z : X) => S.f t z = o t ∧ S.d t x z = dist (S.f t x) (o t)
  let k := fun t => if h : ∃ z, good t z then Classical.choose h else x
  have hk : ∀ᶠ t in 𝓝 (0:ℝ), good t (k t) := by
    apply liftable.mono
    intro t ht
    dsimp only [k]
    rw [dite_eq_left ht]
    exact Classical.choose_spec ht
  refine ⟨k,?_,hk.mono (fun _ ht => ht.1),fun i hi => (H.1 i hi.symm).elim⟩
  have hl := (S.dev x).dist ho
  rw [dist_self] at hl
  exact hl.congr' (hk.mono fun _ ht => ht.2.symm)

omit [Fintype V] in
theorem Track.distance (K : Track S x a k) (L : Track S y b l) :
    Tendsto (fun t => S.d t (k t) (l t)) (𝓝 0) (𝓝 (dist x y)) := by
  have h1 := ((S.cont x y).sub K.close).sub L.close
  have h2 := ((S.cont x y).add K.close).add L.close
  simp only [sub_zero] at h1
  simp only [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
  · intro t
    change S.d t x y - S.d t x (k t) - S.d t y (l t) ≤ S.d t (k t) (l t)
    linarith only [S.tri t x (k t) y,S.tri t (k t) (l t) y,(S.weights t).swap y (l t)]
  · intro t
    change S.d t (k t) (l t) ≤ S.d t x y + S.d t x (k t) + S.d t y (l t)
    linarith only [S.tri t (k t) x (l t),S.tri t x y (l t),(S.weights t).swap x (k t)]

theorem Track.segment (K : Track S x a k) (L : Track S y b l) (cl : Clean G x y) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      S.d t (k t) (l t) = dist (G.f x + t • a) (G.f y + t • b) := by
  have keep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < S.d t (k t) (G.v i) →
      0 < S.d t (G.v i) (l t) →
      S.d t (k t) (l t) < S.d t (k t) (G.v i) + S.d t (G.v i) (l t) := by
    apply eventually_all.mpr
    intro i
    by_cases h : G.v i = x
    · exact Eventually.of_forall fun t ht => by rw [K.fixed i h,(S.weights t).self] at ht; exact (lt_irrefl _ ht).elim
    by_cases g : G.v i = y
    · exact Eventually.of_forall fun t _ ht => by rw [L.fixed i g,(S.weights t).self] at ht; exact (lt_irrefl _ ht).elim
    have hx : Tendsto (fun t => S.d t (k t) (G.v i)) (𝓝 0) (𝓝 (dist x (G.v i))) := by
      have l1 := (S.cont x (G.v i)).sub K.close
      have l2 := (S.cont x (G.v i)).add K.close
      rw [sub_zero] at l1
      rw [add_zero] at l2
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2
      · intro t; exact sub_le_iff_le_add'.mpr (S.tri _ _ _ _)
      · intro t; dsimp only; rw [add_comm, (S.weights t).swap x (k t)]; exact S.tri _ _ _ _
    have hy : Tendsto (fun t => S.d t (G.v i) (l t)) (𝓝 0) (𝓝 (dist (G.v i) y)) := by
      have l1 := (S.cont (G.v i) y).sub L.close
      have l2 := (S.cont (G.v i) y).add L.close
      rw [sub_zero] at l1
      rw [add_zero] at l2
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2
      · intro t; rw [sub_le_iff_le_add,(S.weights t).swap y (l t)]; exact S.tri _ _ _ _
      · intro t; exact S.tri _ _ _ _
    exact ((K.distance L).eventually_lt (hx.add hy) (cl i h g)).mono fun _ ht _ _ => ht
  filter_upwards [keep,S.straight,K.image,L.image] with t ht st hk hl
  rw [← hk,← hl]
  rcases st (k t) (l t) with e|⟨i,hi,hj,e⟩
  · exact e
  · exact ((ht i hi hj).ne e).elim

end GilbertPollak.Intrinsic
end

/-!
## Linear response of the full intrinsic tree
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace

theorem steiner_pair_cost {X : Type*} [DecidableEq X] {d : X → X → ℝ} (W : Weights d)
    (A B : Finset X) (r z : X) :
    steiner d (insert r (A ∪ B)) ≤ d r z + steiner d (insert z A) + steiner d (insert z B) := by
  rw [← sub_le_iff_le_add']
  apply le_steiner (insert_nonempty _ _)
  intro Q b hQ M
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,← sub_le_iff_le_add']
  apply le_steiner (insert_nonempty _ _)
  intro P a hP N
  rw [sub_le_iff_le_add',sub_le_iff_le_add]
  have F := ((Net.edge r z).join N (z := z) (by simp) (hP (mem_insert_self _ _))).join M
    (z := z) (by simp) (hQ (mem_insert_self _ _))
  apply F.steiner_le W.nn
  exact insert_subset (by simp) (union_subset_union
    ((subset_insert _ _ |>.trans hP).trans subset_union_right) ((subset_insert _ _).trans hQ))

namespace Intrinsic
variable {X V : Type*} [DecidableEq X] [MetricSpace X] [Fintype V] {G : Geometry X V}
    {r y : X} {A : Finset X}

def Follows (S : Sweep G) (w : V → Plane) : Prop :=
  ∀ i t, S.f t (G.v i) = G.f (G.v i) + t • w i

structure Response (G : Geometry X V) (r y : X) (A : Finset X) where
  pivot : (V → Plane) →ₗ[ℝ] Plane
  price : (V → Plane) →ₗ[ℝ] ℝ
  estimate : ∀ (w : V → Plane) (S : Sweep G), Follows S w →
    ∀ a k, Track S r a k → cross (unit (G.f r) (G.f y)) (pivot w - a) = 0 →
    ∀ᶠ t in 𝓝 (0:ℝ), steiner (S.d t) (insert (k t) A) ≤ rootedCost A r +
      t * (price w + ⟪unit (G.f r) (G.f y),pivot w-a⟫)

omit [Fintype V] in
theorem Full.ne_developed [ProperSpace X] (h : Full G r A y) : G.f r ≠ G.f y :=
  dist_pos.mp ((dist_pos.mpr h.ne).trans_eq h.clean.eq)

theorem Full.response [ProperSpace X] (H : Full G r A y) (labels : ∀ x ∈ A, ∃ i, G.v i = x) :
    Nonempty (Response G r y A) := by
  induction H with
  | tip r y hn clean =>
    obtain ⟨i,rfl⟩ := labels y (by simp)
    have hne := dist_pos.mp ((dist_pos.mpr hn).trans_eq clean.eq)
    refine ⟨LinearMap.proj i,0,fun w S hs a k K h => ?_⟩
    have L := Track.stationary (S := S) (hs i)
    apply ((K.segment L clean).and (stem_linear hne a (w i) h)).mono
    rintro t ⟨ht,he⟩
    apply (Net.edge (k t) (G.v i)).steiner_le (S.weights t).nn Subset.rfl |>.trans
    rw [ht,he,rooted_singleton,clean.eq,LinearMap.zero_apply,zero_add]
    exact le_rfl
  | @split r A z u y q hn clean free he hl hr ha il ir =>
    obtain ⟨L⟩ := il fun x hx => labels x (q.sub (mem_union_left _ hx))
    obtain ⟨R⟩ := ir fun x hx => labels x (q.sub (mem_union_right _ hx))
    let j := intersectLines (unit (G.f z) (G.f u)) (unit (G.f z) (G.f y)) L.pivot R.pivot
    let c := L.price + R.price + change (G.f z) (G.f u) j L.pivot +
      change (G.f z) (G.f y) j R.pivot
    refine ⟨j,c,fun w S hs a k K h => ?_⟩
    have hne := dist_pos.mp ((dist_pos.mpr hn).trans_eq clean.eq)
    have hx := cross_ne (unit_norm hl.ne_developed) (unit_norm hr.ne_developed) ha
    obtain ⟨m,M⟩ := free.lift S (j w)
    have hL := L.estimate w S hs (j w) m M (lines_left _ _ _ _ _)
    have hR := R.estimate w S hs (j w) m M (lines_right _ _ _ _ _ hx)
    apply ((K.segment M clean).and ((stem_linear hne a _ h).and (hL.and hR))).mono
    rintro t ⟨et,ht,lt,rt⟩
    have hp := steiner_pair_cost (S.weights t) q.left q.right (k t) (m t)
    rw [q.cover,et,ht,← clean.eq] at hp
    change steiner _ _ ≤ rootedCost A r + t *
      ((L.price w + R.price w + ⟪unit (G.f z) (G.f u),L.pivot w - j w⟫ +
      ⟪unit (G.f z) (G.f y),R.pivot w - j w⟫) + ⟪unit (G.f r) (G.f z),j w - a⟫)
    rw [he,Partition.price]
    linarith only [hp,lt,rt]

end Intrinsic
end GilbertPollak
end

/-!
## The dimension count for intrinsic linear variations
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
namespace Intrinsic
variable {X V : Type*} [DecidableEq X] [MetricSpace X] [ProperSpace X] [Fintype V]
    {G : Geometry X V} {P : Finset X}

theorem motions (H : Reduced dist G.v P) (anchor : V) :
    ∃ U : Submodule ℝ (V → Plane), 2 * Fintype.card V - 4 ≤ Module.finrank ℝ U ∧
      ∀ w ∈ U, w anchor = 0 ∧ ∀ S : Sweep G, Follows S w →
        ∀ᶠ t in 𝓝 (0:ℝ), steiner (S.d t) P ≤ steiner dist P := by
  obtain ⟨x,hx⟩ := card_pos.mp (by have := H.size;omega : 0 < P.card)
  obtain ⟨i,rfl⟩ := H.labels x hx
  obtain ⟨y,hf⟩ := full H hx
  obtain ⟨R⟩ := hf.response fun z hz => H.labels _ (mem_of_mem_erase hz)
  let a := unit (G.f (G.v i)) (G.f y)
  let u := R.pivot - LinearMap.proj i
  let condition : (V → Plane) →ₗ[ℝ] (Plane × ℝ × ℝ) :=
    (LinearMap.proj anchor).prod (((cross a).comp u).prod (R.price + (innerₗ Plane a).comp u))
  refine ⟨LinearMap.ker condition,?_,?_⟩
  · have h := condition.finrank_range_add_finrank_ker
    have hc := (LinearMap.range condition).finrank_le
    have hdim : Module.finrank ℝ (V → Plane) = Fintype.card V * 2 := by
      rw [Module.finrank_pi_fintype]
      simp [Plane,finrank_euclideanSpace]
    rw [hdim] at h
    have hs : Module.finrank ℝ (Plane × ℝ × ℝ) = 4 := by
      rw [Module.finrank_prod,Module.finrank_prod]
      norm_num [Plane,finrank_euclideanSpace]
    rw [hs] at hc
    omega
  · intro w hw
    have hc : condition w = 0 := LinearMap.mem_ker.mp hw
    have h0 : w anchor = 0 := congrArg Prod.fst hc
    have h1 : cross a (R.pivot w-w i) = 0 := congrArg (fun x => x.2.1) hc
    have h2 : R.price w + ⟪a,R.pivot w-w i⟫ = 0 := congrArg (fun x => x.2.2) hc
    refine ⟨h0,?_⟩
    intro S hs
    have he := R.estimate w S hs (w i) _ (Track.stationary (hs i)) h1
    unfold a at h2
    simpa only [rootedCost,insert_erase hx,h2,mul_zero,add_zero] using he

end Intrinsic

namespace Surface
open Intrinsic
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {D : Family V} {I : Pattern V}

theorem Regular.all_straight (h : Regular T p) (C : Complex T) (flat : Flat C p) :
    StraightOrVertex (intrinsic p) (fun x : Point T => dev p x.val) (vertex C) := by
  let := C.metric p
  let : ProperSpace (Point T) := C.proper p
  exact maximal_any _ _ (C.short p) (C.subdivides p) (h.star C) flat

def geometry (C : Complex T) (h : Regular T p) (flat : Flat C p) :
    letI := h.metric C
    Intrinsic.Geometry (Point T) V := by
  letI := h.metric C
  exact ⟨vertex C,fun x => dev p x.val,C.short p,C.subdivides p,h.star C,flat⟩

theorem dev_tendsto (w : V → Plane) (x : Point T) :
    Tendsto (fun t : ℝ => dev (p+t • w) x.val) (𝓝 0) (𝓝 (dev p x.val)) := by
  have hh : Continuous (fun t : ℝ => dev (p+t • w) x.val) := by
    apply continuous_finsetSum
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply]
    fun_prop
  simpa using hh.tendsto 0

/-- All sufficiently small anchored displacements preserve the admissible
local surface structure. No information about the moving network is required. -/
def OpenAt (D : Family V) (I : Pattern V) (p : V → Plane) (anchor : V) :=
  ∀ w : V → Plane, w anchor = 0 → ∀ᶠ t in 𝓝 (0:ℝ),
    p+t • w ∈ D.allowed I.faces ∧ Regular I.faces (p+t • w) ∧ Flat I.connected (p+t • w)

theorem Family.Maximum.motions (H : D.Maximum I p)
    (h : Regular I.faces p) (flat : Flat I.connected p)
    {anchor : V} (op : OpenAt D I p anchor) : Motions D I p := by
  let C := I.connected
  let := h.metric C
  let : PseudoMetricSpace (Point I.faces) := (h.metric C).toPseudoMetricSpace
  let : ProperSpace (Point I.faces) := C.proper p
  let G := geometry C h flat
  let P := I.marks.image (vertex C)
  have reduced : Reduced dist G.v P := H.reduced (h.labels C)
  obtain ⟨U,hu,hU⟩ := Intrinsic.motions (G := G) reduced anchor
  refine ⟨U,hu,?_⟩
  intro w hw
  obtain ⟨h0,he⟩ := hU w hw
  have nearby := op w h0
  let S : Sweep G := {
    d := fun t => intrinsic (p+t • w)
    f := fun t x => dev (p+t • w) x.val
    weights := fun _ => C.weight _
    tri := fun _ => C.triangle _
    sub := fun _ => C.subdivides _
    cont := by
      intro x y
      have hh := (C.continuous x y).comp
        (show Continuous (fun t : ℝ => p + t • w) from continuous_const.add
          (continuous_id.smul continuous_const))
      simpa only [Function.comp_apply,zero_smul,add_zero] using! hh.tendsto 0
    dev := fun x => dev_tendsto w x
    straight := nearby.mono fun t ht => ht.2.1.all_straight C ht.2.2 }
  have hs : Follows S w := by
    intro i t
    change dev (p+t • w) (atom i) = dev p (atom i) + t • w i
    rw [dev_atom,dev_atom,Pi.add_apply,Pi.smul_apply]
  apply (nearby.and (he S hs)).mono
  intro t ht
  exact ⟨ht.1.1,ht.2.trans_eq H.norm⟩

end Surface
end GilbertPollak
end

/-!
## The marked bound from geometric conditions on the family

Alternating pairs of boundary points must have meeting shortest paths.
This is a property of the ambient disk for all pairs. It does not refer
to the active graph, the marked cost or the extremum.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {D : Family V} {I : Pattern V}

def between (C : Complex T) (p : V → Plane) (i j : V) (x : Point T) :=
  intrinsic p (vertex C i) x + intrinsic p x (vertex C j) = distances C p i j

structure Circular (C : Complex T) (p : V → Plane) where
  f : ℕ → V
  covers : ∀ x, ∃ i < Fintype.card V, f i = x
  separate : ∀ a b, a < b → b < Fintype.card V → f a ≠ f b
  meet : ∀ i j k l, i < j → j < k → k < l → l < Fintype.card V →
    ∃ z, between C p (f i) (f k) z ∧ between C p (f j) (f l) z

def Circular.boundary (R : Circular C p) (h : Regular T p) (flat : Flat C p) :
    BoundaryOrder (distances C p) where
  f := R.f
  covers := R.covers
  separate := R.separate
  disjoint := by
    let := C.metric p
    let : ProperSpace (Point T) := C.proper p
    intro i j k l hij hjk hkl hl e g
    obtain ⟨z,hz,hz'⟩ := R.meet i j k l hij hjk hkl hl
    have e' : Critical (vertex C) (R.f i) (R.f k) := e
    have g' : Critical (vertex C) (R.f j) (R.f l) := g
    exact e'.disjoint (z := z) hz g' hz' (C.subdivides p) flat (h.labels C)
      (R.separate _ _ hij (by omega)) (R.separate _ _ (by omega) hl)
      (R.separate _ _ hjk (by omega)).symm (R.separate _ _ hkl hl)

/-- At a regular presentation with stable local flatness, the topology
of alternating pairs suffices for the extremal contradiction. -/
theorem Family.Maximum.contradiction (H : D.Maximum I p)
    (h : Regular I.faces p) (flat : Flat I.connected p)
    (order : Circular I.connected p) {i : V} (op : OpenAt D I p i) : False :=
  H.impossible (h.labels I.connected) (h.straight I.connected flat)
    (H.motions h flat op) (order.boundary h flat)

/-- Changing the presentation is harmless if the three priorities
are preserved or improved in order. -/
theorem Family.Maximum.replace (H : D.Maximum I p) {J : Pattern V} {q : V → Plane}
    (ok : q ∈ D.allowed J.faces) (hs : J.S q = 1) (hb : I.B p ≤ J.B q)
    (hm : J.marks.card ≤ I.marks.card) (he : energy p ≤ energy q) :
    D.Maximum J q := by
  have hh := H.best J q ok hs.le
  have eq := le_antisymm hh.1 hb
  have ec := le_antisymm hm (hh.2 eq).1
  refine ⟨ok,hs,?_,?_⟩
  · rw [Pattern.bad,hs,eq];exact H.large
  · intro K x hx hK
    rw [eq,ec]
    have h := H.best K x hx hK
    exact ⟨h.1,fun e => ⟨(h.2 e).1,fun c => ((h.2 e).2 c).trans he⟩⟩

/-- Geometric resolution of a potentially degenerate maximum.
This condition lets us apply the local deformation argument after
changing a presentation without worsening the extremal quantities. -/
def Family.resolves (D : Family V) : Prop :=
  ∀ I : Pattern V, ∀ p, D.Maximum I p →
    ∃ (J : Pattern V) (q : V → Plane) (i : V), q ∈ D.allowed J.faces ∧
      J.S q = 1 ∧ I.B p ≤ J.B q ∧ J.marks.card ≤ I.marks.card ∧ energy p ≤ energy q ∧
      Regular J.faces q ∧ Flat J.connected q ∧ Nonempty (Circular J.connected q) ∧ OpenAt D J q i

theorem Family.no_failure (bounded : D.bounded) (resolves : D.resolves) : ¬ D.fails := by
  intro bad
  obtain ⟨I,p,H⟩ := D.maximum bounded bad
  obtain ⟨J,q,i,ok,hs,hb,hm,he,reg,flat,⟨order⟩,op⟩ := resolves I p H
  exact (H.replace ok hs hb hm he).contradiction reg flat order op

theorem Family.all_marks (bounded : D.bounded) (resolves : D.resolves)
    (C : Complex T) (ok : p ∈ D.allowed T) : AllMarks (intrinsic p) (vertex C) := by
  intro P hp
  by_contra! h
  exact Family.no_failure bounded resolves ⟨⟨T,C,P,hp⟩,p,ok,h⟩

end GilbertPollak.Surface
end

/-!
## A sufficient criterion for transfer to the Euclidean plane

This reduction makes the geometric inputs explicit. The final proof
uses the more general network lift in `Surface.lift_plane_net`.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
namespace Surface

abbrev Families := (n : ℕ) → Family (Fin n)

/-- At the least failing number of vertices, all offending presentations
are anchored, and each label lies within one network length of a mark. -/
def ArcCondition (D : Families) :=
  ∀ n, (∀ k < n, ¬ (D k).fails) →
    (∀ I : Pattern (Fin n), ∀ p ∈ (D n).allowed I.faces, ∃ i, p i = 0) ∧
    (∀ I : Pattern (Fin n), ∀ p ∈ (D n).allowed I.faces, I.bad p →
      ∀ i, ∃ j ∈ I.marks, distances I.connected p i j ≤ I.S p)

/-- A least violating planar network has a lift to an admissible
presentation, with the original sites as a nonexpansive image. -/
def PlaneLift (D : Families) :=
  ∀ P : Finset Plane, LeastFailure P →
    ∃ (n : ℕ) (T : Finset (Face (Fin n))) (C : Complex T) (p q : Fin n → Plane),
      p ∈ (D n).allowed T ∧ univ.image q = P ∧
      (∀ i j, dist (q i) (q j) ≤ distances C p i j) ∧
      ∃ Q : Finset (Point T), (∀ i, vertex C i ∈ Q) ∧ Net (intrinsic p) Q (steiner dist P)

def Resolution (D : Families) :=
  ∀ n, (∀ k < n, ¬ (D k).fails) → (D n).resolves

/-- Conditional marked disk theorem, by induction over all vertex counts. -/
theorem marked_disks {D : Families} (arcs : ArcCondition D) (resolve : Resolution D)
    (n : ℕ) {T : Finset (Face (Fin n))} (C : Complex T) {p : Fin n → Plane}
    (ok : p ∈ (D n).allowed T) : AllMarks (intrinsic p) (vertex C) := by
  have good : ∀ k, ¬ (D k).fails := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      obtain ⟨anc,b⟩ := arcs k ih
      exact Family.no_failure (Family.bounded_of_arcs anc b) (resolve k ih)
  intro P hp
  by_contra! h
  exact good n ⟨⟨T,C,P,hp⟩,p,ok,h⟩

/-- A family with these three properties implies the plane inequality.
A different transfer, via marked vertices, is proved at the end. -/
theorem plane_of_disks {D : Families} (arcs : ArcCondition D)
    (resolve : Resolution D) (lift : PlaneLift D) : PlaneInequality := by
  by_contra h
  obtain ⟨P,bad⟩ := least_failure h
  obtain ⟨n,T,C,p,q,ok,e,short,Q,contains,N⟩ := lift P bad
  have hn : (univ : Finset (Fin n)).Nonempty :=
    image_nonempty.mp (e.symm ▸ bad.ne : (univ.image q).Nonempty)
  have he := develop_bound (vertex C) hn (C.weight p) q short Q _ N contains
    (marked_disks arcs resolve n C ok _ hn)
  rw [e] at he
  exact (not_le_of_gt bad.fails) he

end Surface

/-- The numerical Steiner ratio as an infimum over actual finite sets. -/
def euclideanSteinerRatio : ℝ :=
  sInf {c | ∃ P : Finset Plane, 2 ≤ P.card ∧ steiner dist P / span dist P = c}

theorem span_pos {P : Finset Plane} (h : 2 ≤ P.card) : 0 < span dist P := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  obtain ⟨y,hy,hyx⟩ := exists_mem_ne h x
  exact (dist_pos.mpr hyx).trans_le (le_span ⟨x,hx⟩ fun _ N => N.diameter _ hy _ hx)

theorem ratio_nonnegative : 0 ≤ euclideanSteinerRatio := by
  obtain ⟨P,hP,_,_⟩ := sharp_example
  refine le_csInf ⟨_,P,by omega,rfl⟩ ?_
  rintro _ ⟨Q,hQ,rfl⟩
  have hn := card_pos.mp (by omega : 0 < Q.card)
  exact div_nonneg (le_steiner hn fun _ _ _ N => N.nonneg fun _ _ => dist_nonneg)
    (span_pos hQ).le

theorem ratio_le_quotient {P : Finset Plane} (h : 2 ≤ P.card) :
    euclideanSteinerRatio ≤ steiner dist P / span dist P := by
  refine csInf_le ?_ ⟨P,h,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  have hn := card_pos.mp (by omega : 0 < Q.card)
  exact div_nonneg (le_steiner hn fun _ _ _ N => N.nonneg fun _ _ => dist_nonneg)
    (span_pos hQ).le

theorem ratio_upper : euclideanSteinerRatio ≤ Real.sqrt 3 / 2 :=
  sharp_upper (fun _ h => (le_div_iff₀ (span_pos h)).mp (ratio_le_quotient h))

theorem ratio_iff : euclideanSteinerRatio = Real.sqrt 3 / 2 ↔ PlaneInequality := by
  constructor
  · intro e P hP
    have h := (le_div_iff₀ (span_pos hP)).mp (ratio_le_quotient hP)
    rw [e] at h
    exact h
  · intro h
    refine le_antisymm ratio_upper ?_
    obtain ⟨P,hP,_,_⟩ := sharp_example
    refine le_csInf ⟨_,P,by omega,rfl⟩ ?_
    rintro _ ⟨Q,hQ,rfl⟩
    exact (le_div_iff₀ (span_pos hQ)).mpr (h Q hQ)

theorem ratio_of_disks {D : Surface.Families}
    (arcs : Surface.ArcCondition D) (resolve : Surface.Resolution D)
    (lift : Surface.PlaneLift D) : euclideanSteinerRatio = Real.sqrt 3 / 2 :=
  ratio_iff.mpr (Surface.plane_of_disks arcs resolve lift)

end GilbertPollak
end
