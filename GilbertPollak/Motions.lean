module

public import GilbertPollak.Compactness

@[expose] public section

/-!
## Junction angles, proved by a local change of the network

An elementary upper estimate for the norm replaces differentiation.
The result applies even if some of the original branches have zero length,
by considering their first positive rays.
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace

def unit (z u : Plane) := ‖u-z‖⁻¹ • (u-z)

theorem unit_norm {z u : Plane} (h : z ≠ u) : ‖unit z u‖ = 1 := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']

theorem arm_decompose {z u : Plane} (h : z ≠ u) : u - z = dist z u • unit z u := by
  rw [dist_comm,dist_eq_norm,unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr h.symm)),one_smul]

private theorem sq_linear {x b : ℝ} (hb : 0 < b) (t q s : ℝ)
    (he : x^2 = b^2 - 2 * (t * q) + t^2 * s) :
    x ≤ b - t * (b⁻¹ * q) + t^2 * (s / (2*b)) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  have heq : 2*b*(b-t*(b⁻¹*q)+t^2*(s/(2*b))) = 2*b^2 - 2*t*q+t^2*s := by
    field_simp
  rw [heq]
  nlinarith [sq_nonneg (x-b)]

theorem arm_error {z u : Plane} (h : z ≠ u) (v : Plane) (t : ℝ) :
    dist (z + t • v) u ≤ dist z u - t * ⟪unit z u,v⟫ +
      t^2 * (‖v‖^2 / (2 * dist z u)) := by
  have hp : 0 < ‖u-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [dist_comm _ u,dist_comm z u,dist_eq_norm,dist_eq_norm,← sub_sub,unit,real_inner_smul_left]
  have he := norm_sub_sq_real (u-z) (t • v)
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
  exact sq_linear hp t _ _ he

private theorem from_above (a b k : ℝ) (h : ∀ t : ℝ, 0 < t → a ≤ b + t * k) :
    a ≤ b := by
  have lim : Tendsto (fun t : ℝ => b + t*k) (𝓝[>] 0) (𝓝 b) := by
    have hh := (tendsto_const_nhds (x := b)).add ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const k)
    simpa using hh.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact ge_of_tendsto lim (Eventually.mono (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin) fun t ht => h t ht)

/-- Two incident positive rays cannot enclose an angle less than 120 degrees. -/
theorem angle_le {z u v : Plane} (hu : z ≠ u) (hv : z ≠ v)
    (test : ∀ w, dist z u + dist z v ≤ dist z w + dist w u + dist w v) :
    ⟪unit z u,unit z v⟫ ≤ -(1/2 : ℝ) := by
  have diff : ∀ a : Plane, ⟪unit z u + unit z v,a⟫ ≤ ‖a‖ := by
    intro a
    apply from_above _ _ (‖a‖^2 / (2 * dist z u) + ‖a‖^2 / (2 * dist z v))
    intro t ht
    have h := test (z + t • a)
    rw [dist_comm z (_ + _),dist_eq_norm (z + t • a) z,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
    rw [inner_add_left]
    apply le_of_mul_le_mul_left _ ht
    linarith only [h,arm_error hu a t,arm_error hv a t]
  have hl := diff (unit z u + unit z v)
  rw [real_inner_self_eq_norm_sq] at hl
  have ht : ‖unit z u + unit z v‖^2 ≤ 1 := by nlinarith
  rw [norm_add_sq_real,unit_norm hu,unit_norm hv] at ht
  linarith

theorem HasRay.inner_le {A B : Finset Plane} {z u v : Plane}
    (hu : HasRay z A u) (hv : HasRay z B v)
    (tight : rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) z) :
    ⟪unit z u,unit z v⟫ ≤ -(1/2 : ℝ) :=
  angle_le hu.1 hv.1 (hu.compare hv tight)

theorem equilibrium {a b c : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a,b⟫ ≤ -(1/2 : ℝ)) (hac : ⟪a,c⟫ ≤ -(1/2 : ℝ))
    (hbc : ⟪b,c⟫ ≤ -(1/2 : ℝ)) :
    ⟪a,b⟫ = -(1/2 : ℝ) ∧ a+b+c = 0 := by
  have hs := norm_add_sq_real (a+b) c
  rw [norm_add_sq_real a b,inner_add_left,ha,hb,hc] at hs
  have hn := sq_nonneg ‖a+b+c‖
  refine ⟨by linarith, norm_eq_zero.mp ?_⟩
  nlinarith

theorem no_four_rays {a b c d : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a,b⟫ ≤ -(1/2 : ℝ)) (hac : ⟪a,c⟫ ≤ -(1/2 : ℝ))
    (hbc : ⟪b,c⟫ ≤ -(1/2 : ℝ)) (had : ⟪a,d⟫ ≤ -(1/2 : ℝ))
    (hbd : ⟪b,d⟫ ≤ -(1/2 : ℝ)) (hcd : ⟪c,d⟫ ≤ -(1/2 : ℝ)) :
    False := by
  have he := (equilibrium ha hb hc hab hac hbc).2
  have hz : ⟪a+b+c,d⟫ = 0 := by rw [he,inner_zero_left]
  rw [inner_add_left,inner_add_left] at hz
  linarith

variable {A B C D : Finset Plane} {z a b c : Plane}

/-- The trivalent conclusion in arbitrary directions, independent of the
finite check in the triangular basis. -/
theorem junction_angles
    (ha : HasRay z A a) (hb : HasRay z B b) (hc : HasRay z C c)
    (h : rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z) :
    ⟪unit z a,unit z b⟫ = -(1/2 : ℝ) ∧ unit z a + unit z b + unit z c = 0 := by
  apply equilibrium (unit_norm ha.1) (unit_norm hb.1) (unit_norm hc.1)
    (ha.inner_le hb (tight_left h))
  · apply ha.inner_le hc
    apply tight_left (C := B)
    rw [show A ∪ C ∪ B = A ∪ B ∪ C by ac_rfl]
    linarith
  · apply hb.inner_le hc
    apply tight_left (C := A)
    rw [show B ∪ C ∪ A = A ∪ B ∪ C by ac_rfl]
    linarith

theorem no_four_branches (ha : z ∉ A) (hb : z ∉ B) (hc : z ∉ C) (hd : z ∉ D)
    (na : A.Nonempty) (nb : B.Nonempty) (nc : C.Nonempty) (nd : D.Nonempty)
    (h : rootedCost A z + rootedCost B z + rootedCost C z + rootedCost D z ≤
      rootedCost (A ∪ B ∪ C ∪ D) z) : False := by
  obtain ⟨a,ra⟩ := ray_exists na ha
  obtain ⟨b,rb⟩ := ray_exists nb hb
  obtain ⟨c,rc⟩ := ray_exists nc hc
  obtain ⟨d,rd⟩ := ray_exists nd hd
  have habc : rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z := by
    linarith only [h,rooted_join (A ∪ B ∪ C) D z]
  apply no_four_rays (d := unit z d) (unit_norm ra.1) (unit_norm rb.1) (unit_norm rc.1)
  · exact ra.inner_le rb (tight_left habc)
  · apply ra.inner_le rc
    apply tight_left (C := B)
    rw [show A ∪ C ∪ B = A ∪ B ∪ C by ac_rfl]
    linarith only [habc]
  · apply rb.inner_le rc
    apply tight_left (C := A)
    rw [show B ∪ C ∪ A = A ∪ B ∪ C by ac_rfl]
    linarith only [habc]
  · apply ra.inner_le rd
    apply tight_left (C := B ∪ C)
    rw [show A ∪ D ∪ (B ∪ C) = A ∪ B ∪ C ∪ D by ac_rfl]
    linarith only [h, rooted_join B C z]
  · apply rb.inner_le rd
    apply tight_left (C := A ∪ C)
    rw [show B ∪ D ∪ (A ∪ C) = A ∪ B ∪ C ∪ D by ac_rfl]
    linarith only [h, rooted_join A C z]
  · apply rc.inner_le rd
    apply tight_left (C := A ∪ B)
    rw [show C ∪ D ∪ (A ∪ B) = A ∪ B ∪ C ∪ D by ac_rfl]
    linarith only [h, rooted_join A B z]

end GilbertPollak
end

/-!
## Full trivalent decomposition of a minimal counterexample

The outside of a recursive call is also recorded. This prevents a zero
interior stem from being dropped without accounting for its other branches.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace
variable {P A B C : Finset Plane} {z : Plane}

theorem steiner_le_rooted (hP : P.Nonempty) (z : Plane) :
    steiner dist P ≤ rootedCost P z := steiner_mono hP (subset_insert _ _)

structure ThreeWay (P A B C : Finset Plane) (z : Plane) : Prop where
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

theorem flip : ThreeWay P B A C z :=
  ⟨by rw [union_comm B A,h.cover],h.ab.symm,h.bc,h.ac,h.nb,h.na,h.nc,
    by rw [add_comm (rootedCost B z)]; exact h.cost⟩

theorem rotate : ThreeWay P B C A z :=
  ⟨by rw [show B ∪ C ∪ A = A ∪ B ∪ C by ac_rfl,h.cover],
    h.bc,h.ab.symm,h.ac.symm,h.nb,h.nc,h.na,by linarith only [h.cost]⟩

theorem tight :
    rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z :=
  h.cost.trans (steiner_le_rooted (h.nc.mono subset_union_right) _ |>.trans' (le_of_eq (congrArg (steiner dist) h.cover.symm)))

theorem not_last (bad : LeastFailure P) : z ∉ C := by
  intro hz
  have he : insert z A ∪ (B ∪ C) = P := by
    rw [insert_union,insert_eq_of_mem
      (show z ∈ A ∪ (B ∪ C) by simp [hz]),← union_assoc,h.cover]
  have hsub : insert z A ∪ (B ∪ C) ⊆ P := le_of_eq he
  have ha : insert z A ⊂ P := by
    apply (ssubset_iff_of_subset (subset_union_left.trans hsub)).mpr
    obtain ⟨b,hb⟩ := h.nb
    refine ⟨b,hsub (by simp [hb]),fun e => ?_⟩
    rcases mem_insert.mp e with e|e
    · exact disjoint_left.mp h.bc hb (e.symm ▸ hz)
    · exact disjoint_left.mp h.ab e hb
  have hb : (B ∪ C) ⊂ P := by
    apply (ssubset_iff_of_subset (subset_union_right.trans hsub)).mpr
    obtain ⟨a,ma⟩ := h.na
    refine ⟨a,hsub (by simp [ma]),fun e => ?_⟩
    rcases mem_union.mp e with e|e
    · exact disjoint_left.mp h.ab ma e
    · exact disjoint_left.mp h.ac ma e
  have hs := bad.no_split (mem_insert_self _ _) (mem_union_right B hz)
    he (card_lt_card ha) (card_lt_card hb)
  change steiner dist P < rootedCost A z + steiner dist (B ∪ C) at hs
  have hle := steiner_le_rooted (h.nc.mono (show C ⊆ B ∪ C from subset_union_right)) z
  linarith only [hs,h.cost,hle,rooted_join B C z]

theorem outside (bad : LeastFailure P) : z ∉ P := by
  rw [← h.cover,mem_union,mem_union]
  exact fun h0 => h0.elim (fun h1 => h1.elim (h.rotate.not_last bad)
    (h.rotate.rotate.not_last bad)) (h.not_last bad)

end ThreeWay

/-- An optimal rooted subtree in context. If the root itself is not a
terminal, there are two nonempty branches on the other side. -/
structure Context (P A C : Finset Plane) (r : Plane) : Prop where
  cover : A ∪ C = P
  apart : Disjoint A C
  inside : A.Nonempty
  outside : C.Nonempty
  fresh : r ∉ A
  cost : rootedCost A r + rootedCost C r ≤ steiner dist P
  external : r ∈ P ∨ ∃ D E : Finset Plane, D.Nonempty ∧ E.Nonempty ∧ D ∪ E = C ∧
    rootedCost D r + rootedCost E r ≤ rootedCost C r

theorem ThreeWay.context (h : ThreeWay P A B C z) (bad : LeastFailure P) :
    Context P A (B ∪ C) z := by
  have hm : A ∪ B ∪ C ⊆ P := le_of_eq h.cover
  refine ⟨by rw [← union_assoc,h.cover], disjoint_union_right.mpr ⟨h.ab,h.ac⟩,
    h.na,h.nb.mono subset_union_left,fun hz => h.outside bad (hm (by simp [hz])),
    by linarith only [h.cost,rooted_join B C z],?_⟩
  exact Or.inr ⟨B,C,h.nb,h.nc,rfl,tight_left h.rotate.tight⟩

variable {r : Plane}

theorem Context.branch (h : Context P A C r) (p : Partition A)
    (e : rootedCost A r = p.price r z) : ThreeWay P p.left p.right C z := by
  have sl : p.left ⊆ A := subset_union_left.trans p.sub
  have sr : p.right ⊆ A := subset_union_right.trans p.sub
  refine ⟨by rw [p.cover,h.cover],p.apart,Disjoint.mono_left sl h.apart,
    Disjoint.mono_left sr h.apart,p.first,p.second,h.outside,?_⟩
  unfold Partition.price at e
  linarith only [e,h.cost,rooted_move C z r,dist_comm z r]

theorem Context.positive (h : Context P A C r) (bad : LeastFailure P)
    (p : Partition A) (e : rootedCost A r = p.price r z) : r ≠ z := by
  intro hz
  subst z
  have hr := (h.branch p e).outside bad
  obtain ⟨D,E,nd,ne,he,ht⟩ := h.external.resolve_left hr
  have hs : p.left ∪ p.right ∪ D ∪ E = P := by rw [union_assoc,p.cover,he,h.cover]
  have hno : r ∉ p.left ∪ p.right ∪ D ∪ E := hs.symm ▸ hr
  simp only [mem_union,not_or] at hno
  apply no_four_branches hno.1.1.1 hno.1.1.2 hno.1.2 hno.2 p.first p.second nd ne
  rw [hs]
  exact le_trans (by linarith only [(h.branch p e).cost,ht]) (steiner_le_rooted bad.ne _)

/-- The head is the terminal itself or the first junction beyond the root.
The two children have nonparallel unit directions. -/
inductive Full : Plane → Finset Plane → Plane → Prop where
  | tip (r y : Plane) (hr : r ≠ y) : Full r {y} y
  | split {r A z u v} (p : Partition A) (hr : r ≠ z)
      (cost : rootedCost A r = p.price r z)
      (left : Full z p.left u) (right : Full z p.right v)
      (angle : ⟪unit z u,unit z v⟫ = -(1/2 : ℝ)) : Full r A z

theorem Full.ne (h : Full r A z) : r ≠ z := by cases h <;> assumption

theorem Full.ray (h : Full r A z) : HasRay r A z := by
  cases h with
  | tip _ _ hn => exact HasRay.here hn
  | split p hn cost _ _ _ =>
    apply HasRay.stem hn
    rw [cost,Partition.price]
    have h' := rooted_join p.left p.right z
    rw [p.cover] at h'
    linarith

theorem Context.full (h : Context P A C r) (bad : LeastFailure P) : ∃ z, Full r A z := by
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
    have hC : z ∉ C := H.not_last bad
    obtain ⟨w,hw⟩ := ray_exists h.outside hC
    exact ⟨z,Full.split p hne e hu hv (junction_angles hu.ray hv.ray hw H.tight).1⟩
  · have := card_pos.mpr h.inside
    obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : A.card = 1)
    exact ⟨y,Full.tip r y (by simpa using h.fresh)⟩

theorem LeastFailure.full (h : LeastFailure P) (hr : r ∈ P) : ∃ z, Full r (P.erase r) z := by
  have hct : Context P (P.erase r) {r} r := by
    obtain ⟨y,hy,hy'⟩ := exists_mem_ne (by have := h.size; omega : 1 < P.card) r
    refine ⟨by rw [union_comm]; simpa using insert_erase hr,by simp,⟨y,mem_erase.mpr ⟨hy',hy⟩⟩,
      singleton_nonempty _,by simp,?_,Or.inl hr⟩
    rw [rooted_singleton,dist_self,add_zero,rootedCost,insert_erase hr]
  exact hct.full h

end GilbertPollak
end

/-!
## Linear motions of a full Euclidean tree

Free terminal velocities determine each junction by intersection of the
two lines in the prescribed child directions. On the final stem only one
transverse constraint remains. Fixing total length adds one more equation.
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace

def cross (u : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun v := u 0 * v 1 - u 1 * v 0
  map_add' := by intro x y; simp; ring
  map_smul' := by intro c x; simp; ring

theorem cross_self (u : Plane) : cross u u = 0 := by
  change u 0 * u 1 - u 1 * u 0 = 0
  ring

theorem cross_identity (u v : Plane) :
    (cross u v)^2 + ⟪u,v⟫^2 = ‖u‖^2 * ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  change (u 0 * v 1 - u 1 * v 0)^2 + _ = _
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  ring

theorem cross_ne {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ⟪a,b⟫ = -(1/2 : ℝ)) : cross b a ≠ 0 := by
  have he := cross_identity b a
  rw [real_inner_comm a b, ha,hb,h] at he
  intro hz
  rw [hz] at he
  norm_num at he

theorem parallel {a v : Plane} (ha : ‖a‖ = 1) (h : cross a v = 0) :
    v = ⟪a,v⟫ • a := by
  have hc := cross_identity a v
  rw [ha,h] at hc
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he := norm_sub_sq_real v (⟪a,v⟫ • a)
  rw [real_inner_smul_right, real_inner_comm a v,norm_smul,
    Real.norm_eq_abs,ha,mul_one,sq_abs] at he
  nlinarith only [he,hc]

theorem stem_linear {r y : Plane} (hne : r ≠ y) (a b : Plane)
    (h : cross (unit r y) (b-a) = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), dist (r+t • a) (y+t • b) =
      dist r y + t * ⟪unit r y,b-a⟫ := by
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < dist r y + t * ⟪unit r y,b-a⟫ := by
    have hc : ContinuousAt (fun t : ℝ => dist r y + t * ⟪unit r y,b-a⟫) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact continuousAt_const.eventually_lt hc (by simpa using dist_pos.mpr hne)
  apply hp.mono
  intro t ht
  have e : y+t • b - (r+t • a) = (dist r y + t * ⟪unit r y,b-a⟫) • unit r y := by
    rw [add_sub_add_comm,← smul_sub,arm_decompose hne,add_smul,mul_smul]
    exact congrArg (fun v => dist r y • unit r y + t • v) (parallel (unit_norm hne) h)
  rw [dist_comm,dist_eq_norm,e,norm_smul,unit_norm hne,mul_one,Real.norm_eq_abs,abs_of_pos ht]

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def intersectLines (a b : Plane) (f g : W →ₗ[ℝ] Plane) : W →ₗ[ℝ] Plane where
  toFun w := f w + (cross b (g w - f w) / cross b a) • a
  map_add' := by
    intro w u
    rw [map_add,map_add,add_sub_add_comm,map_add,add_div,add_smul]
    abel
  map_smul' := by
    intro r w
    rw [map_smul,map_smul,← smul_sub,map_smul, RingHom.id_apply, smul_eq_mul,
      mul_div_assoc, mul_smul, smul_add]

theorem lines_left (a b : Plane) (f g : W →ₗ[ℝ] Plane) (w : W) :
    cross a (f w - intersectLines a b f g w) = 0 := by
  change cross a (f w - (f w + _ • a)) = 0
  rw [map_sub,map_add,map_smul,cross_self,smul_zero,add_zero,sub_self]

theorem lines_right (a b : Plane) (f g : W →ₗ[ℝ] Plane) (w : W) (hn : cross b a ≠ 0) :
    cross b (g w - intersectLines a b f g w) = 0 := by
  change cross b (g w - (f w + (cross b (g w - f w) / cross b a) • a)) = 0
  rw [map_sub,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,map_sub]
  ring

def change (r y : Plane) (f g : W →ₗ[ℝ] Plane) : W →ₗ[ℝ] ℝ :=
  (innerₗ Plane (unit r y)).comp (g-f)

def deform (v : Plane → W →ₗ[ℝ] Plane) (w : W) (t : ℝ) (x : Plane) :=
  x + t • v x w

/-- A response records a velocity for the first junction and a change of
length below it, each linear in the free parameters. -/
structure Response (v : Plane → W →ₗ[ℝ] Plane) (r y : Plane) (A : Finset Plane) where
  pivot : W →ₗ[ℝ] Plane
  price : W →ₗ[ℝ] ℝ
  estimate : ∀ w a, cross (unit r y) (pivot w - a) = 0 →
    ∀ᶠ t in 𝓝 (0:ℝ),
      rootedCost (A.image (deform v w t)) (r + t • a) ≤
        rootedCost A r + t * (price w + ⟪unit r y, pivot w - a⟫)

theorem Full.response {A : Finset Plane} {r y : Plane} (H : Full r A y)
    (v : Plane → W →ₗ[ℝ] Plane) : Nonempty (Response v r y A) := by
  induction H with
  | tip r y hn =>
    refine ⟨v y,0,fun w a h => ?_⟩
    apply (stem_linear hn a (v y w) h).mono
    intro t ht
    simpa only [image_singleton,rooted_singleton,deform,LinearMap.zero_apply,zero_add] using ht.le
  | @split r A z u y p hn he hl hr ha il ir =>
    obtain ⟨L⟩ := il
    obtain ⟨R⟩ := ir
    let j := intersectLines (unit z u) (unit z y) L.pivot R.pivot
    let c := L.price + R.price + change z u j L.pivot + change z y j R.pivot
    refine ⟨j,c,fun w a h => ?_⟩
    have hx := cross_ne (unit_norm hl.ne) (unit_norm hr.ne) ha
    have hL := L.estimate w (j w) (lines_left _ _ _ _ _)
    have hR := R.estimate w (j w) (lines_right _ _ _ _ _ hx)
    apply ((stem_linear hn a _ h).and (hL.and hR)).mono
    rintro t ⟨ht,lt,rt⟩
    have hp := rooted_pair (p.left.image (deform v w t)) (p.right.image (deform v w t))
      (r + t • a) (z + t • j w)
    rw [← image_union,p.cover,ht] at hp
    change rootedCost _ _ ≤ rootedCost A r + t *
      ((L.price w + R.price w + ⟪unit z u,L.pivot w - j w⟫ +
      ⟪unit z y,R.pivot w - j w⟫) + ⟪unit r z,j w - a⟫)
    rw [he,Partition.price]
    linarith only [hp,lt,rt]

end GilbertPollak
end

/-!
## A necessary condition on any smallest Euclidean counterexample

This part does not pass through a disk. It proves an unconditional
reduction directly in the Euclidean plane.
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {V : Type*} [Fintype V] {p : V → Plane} {i : V}

/-- Up to four linear equations suffice for fixed length and a fixed anchor. -/
theorem PlanarMaximum.motions (H : PlanarMaximum i p) :
    ∃ U : Submodule ℝ (V → Plane), 2 * Fintype.card V - 4 ≤ Module.finrank ℝ U ∧
      ∀ w ∈ U, w i = 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), S (p + t • w) ≤ S p := by
  let : Nonempty V := ⟨i⟩
  let v : Plane → (V → Plane) →ₗ[ℝ] Plane := fun x => LinearMap.proj (Function.invFun p x)
  have he : ∀ j, ∀ w : V → Plane, v (p j) w = w j :=
    fun j w => congrArg w (Function.leftInverse_invFun H.distinct j)
  have hpi : p i ∈ terminals p := mem_image_of_mem p (mem_univ i)
  obtain ⟨y,hf⟩ := H.minimal.full hpi
  obtain ⟨R⟩ := hf.response v
  let condition : (V → Plane) →ₗ[ℝ] (Plane × ℝ × ℝ) :=
    (LinearMap.proj i).prod (((cross (unit (p i) y)).comp R.pivot).prod
      (R.price + (innerₗ Plane (unit (p i) y)).comp R.pivot))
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
    have h0 : w i = 0 := congrArg Prod.fst hc
    have h1 : cross (unit (p i) y) (R.pivot w) = 0 := congrArg (fun x => x.2.1) hc
    have h2 : R.price w + ⟪unit (p i) y, R.pivot w⟫ = 0 := congrArg (fun x => x.2.2) hc
    refine ⟨h0,?_⟩
    apply (R.estimate w 0 (by rw [sub_zero]; exact h1)).mono
    intro t ht
    rw [sub_zero,h2,mul_zero,add_zero,smul_zero,add_zero,rootedCost,rootedCost,
      insert_erase hpi] at ht
    have heq : insert (p i) (((terminals p).erase (p i)).image (deform v w t)) =
        terminals (p + t • w) := by
      have hh : deform v w t (p i) = p i := by simp [deform,he,h0]
      rw [← hh,← image_insert,hh,insert_erase hpi,terminals,terminals,image_image]
      apply image_congr
      intro j _
      simp [deform,he]
    rw [heq] at ht
    exact ht

variable [DecidableEq V] {E : Type*} [Fintype E]

theorem marked_eq_M (p : V → Plane) (i : V) : marked (induced p) univ = M p := by
  have hn : (univ : Finset V).Nonempty := ⟨i,mem_univ _⟩
  rw [(induced_weights p).full hn,← span_image p univ hn]
  rfl

omit [Fintype E] in
theorem PlanarMaximum.family (H : PlanarMaximum i p) (G : ActiveGraph (induced p) E) :
    ∃ U : Submodule ℝ (V → Plane), 2 * Fintype.card V - 4 ≤ Module.finrank ℝ U ∧
      Nonempty (ExtremalFamily (induced p) univ G U) := by
  obtain ⟨U,hu,h⟩ := H.motions
  let D := fun (w : U) (t : ℝ) => induced (p + t • w.val)
  refine ⟨U,hu,⟨⟨induced_weights p,p,U.subtype,U.subtype_injective,D,
    fun _ => Eventually.of_forall (fun _ => induced_weights _),?_,?_,?_,?_⟩⟩⟩
  · intro w x y
    have hc (j : V) : Continuous (fun t : ℝ => p j + t • w.val j) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa [D,induced] using ((hc x).dist (hc y)).tendsto (0 : ℝ)
  · intro e
    exact (dist_eq_norm _ _).symm
  · intro w
    exact Eventually.of_forall fun _ _ => (dist_eq_norm _ _).ge
  · intro w
    obtain ⟨hw,hs⟩ := h w.val w.property
    apply hs.mono
    intro t ht
    have hx : (p + t • w.val) i = p i := by simp [hw]
    have hm := H.maximal (p + t • w.val) hx ht
    unfold D
    rw [marked_eq_M _ i, marked_eq_M _ i]
    exact hm

/-- At a planar maximum the active pairs outnumber the available motions
by at least the number of distinct active distances. -/
theorem PlanarMaximum.count (H : PlanarMaximum i p) (G : ActiveGraph (induced p) E) :
    2 * Fintype.card V - 4 + (levels G.len).card ≤ Fintype.card E := by
  obtain ⟨_,hu,⟨F⟩⟩ := H.family G
  exact le_trans (Nat.add_le_add_right hu _) (F.dimension ⟨i,mem_univ _⟩)

theorem PlanarMaximum.single_length [Nonempty E] (H : PlanarMaximum i p)
    (G : ActiveGraph (induced p) E) (he : Fintype.card E ≤ 2 * Fintype.card V - 3) :
    Fintype.card E = 2 * Fintype.card V - 3 ∧ ∃ a : ℝ, 0 < a ∧ ∀ e, G.len e = a := by
  obtain ⟨_,hu,⟨F⟩⟩ := H.family G
  exact F.saturation ⟨i,mem_univ _⟩ hu he

end GilbertPollak
end
