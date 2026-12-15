module

public import GilbertPollak.MarkedExtrema

@[expose] public section

/-!
## Exact subdivision at prescribed distances

Cut a face walk at a prescribed length. Compactness of the intrinsic
closed ball then realizes equality in the triangle inequality at that
distance, without assuming the infimum over walks is attained.
-/
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical RealInnerProductSpace

/-- Metric subdivision, also for pseudometrics. -/
def Subdivides {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ x y, ∀ t : ℝ, 0 ≤ t → t ≤ d x y → ∃ z, d x z = t ∧ d z y = d x y - t

private theorem attainment_by_cuts {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (cuts : ∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
      ∀ r > dist x y, ∃ z, dist x z ≤ t ∧ dist z y ≤ r - t) :
    Subdivides (dist (α := X)) := by
  intro x y t ht hxy
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall x t).exists_isMinOn
    ⟨x,mem_closedBall_self ht⟩ (continuous_id.dist (continuous_const (y := y))).continuousOn
  have ha : dist x z ≤ t := (dist_comm _ _).le.trans (mem_closedBall.mp hz)
  have he : t + dist z y ≤ dist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨u,hu,hu'⟩ := cuts x y t ht hxy r hr
    have h : dist z y ≤ dist u y := hm (mem_closedBall.mpr ((dist_comm _ _).le.trans hu))
    linarith
  exact ⟨z,by linarith [dist_triangle x z y],by linarith [dist_triangle x z y]⟩

namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {x y : Point T} {a l : ℝ}

theorem Complex.cut_face (C : Complex T) {t : Face V} (ht : t ∈ T)
    (hx : InFace t x.val) (hy : InFace t y.val) (ha : 0 ≤ a)
    (h : a ≤ dist (dev p x.val) (dev p y.val)) :
    ∃ z, intrinsic p x z ≤ a ∧
      intrinsic p z y ≤ dist (dev p x.val) (dev p y.val) - a := by
  let r := dist (dev p x.val) (dev p y.val)
  by_cases hr : r = 0
  · have hh : a = 0 := le_antisymm (h.trans_eq hr) ha
    exact ⟨x,((C.weight p).self _).le.trans ha,by rw [hh,sub_zero]; exact (direct p t ht hx hy).cost⟩
  have hpos : 0 < r := lt_of_le_of_ne dist_nonneg (Ne.symm hr)
  let c := a/r
  have hc : 0 ≤ c := div_nonneg ha hpos.le
  have hc' : 0 ≤ 1-c := sub_nonneg.mpr ((div_le_one hpos).mpr h)
  obtain ⟨u,v,hu,hv,huv,ex⟩ := hx
  obtain ⟨s,w,hs,hw,hsw,ey⟩ := hy
  let bx := (1-c)*u+c*s
  let by' := (1-c)*v+c*w
  have hz : InFace t (blend t bx by') := by
    refine ⟨bx,by',add_nonneg (mul_nonneg hc' hu) (mul_nonneg hc hs),
      add_nonneg (mul_nonneg hc' hv) (mul_nonneg hc hw),?_,rfl⟩
    unfold bx by'
    linarith only [mul_le_mul_of_nonneg_left huv hc',mul_le_mul_of_nonneg_left hsw hc]
  let z : Point T := ⟨_,t,ht,hz⟩
  have he : dev p z.val = (1-c) • dev p x.val + c • dev p y.val := by
    rw [ex,ey]
    simp only [z,bx,by',dev_blend]
    module
  have hx' : InFace t x.val := ⟨_,_,hu,hv,huv,ex⟩
  have hy' : InFace t y.val := ⟨_,_,hs,hw,hsw,ey⟩
  have hm : c*r = a := div_mul_cancel₀ _ hr
  refine ⟨z,(direct p t ht hx' (y := z) hz).cost.trans ?_,
    (direct p t ht (x := z) hz hy').cost.trans ?_⟩
  · rw [dist_eq_norm,he,show dev p x.val - ((1-c) • dev p x.val + c • dev p y.val) =
        c • (dev p x.val - dev p y.val) by module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,← dist_eq_norm]
    exact hm.le
  · rw [dist_eq_norm,he,show (1-c) • dev p x.val + c • dev p y.val - dev p y.val =
        (1-c) • (dev p x.val - dev p y.val) by module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg hc',← dist_eq_norm,sub_mul,one_mul]
    exact (congrArg (fun u => r-u) hm).le

theorem Walk.cut (C : Complex T) (N : Walk p T x y l)
    (ha : 0 ≤ a) (h : a ≤ l) : ∃ z, intrinsic p x z ≤ a ∧ intrinsic p z y ≤ l-a := by
  induction N generalizing a with
  | stay x =>
    exact ⟨x,((C.weight p).self _).le.trans ha,((C.weight p).self _).le.trans (sub_nonneg.mpr h)⟩
  | @step x y z r t ht hx hy tail ih =>
    let b := dist (dev p x.val) (dev p y.val)
    rcases le_total a b with hab|hab
    · obtain ⟨u,hxu,huy⟩ := C.cut_face ht hx hy ha hab
      exact ⟨u,hxu,(C.triangle p u y z).trans (by linarith only [huy,tail.cost])⟩
    · obtain ⟨u,hyu,huz⟩ := ih (sub_nonneg.mpr hab) (by unfold b; linarith)
      have hd : intrinsic p x y ≤ b := (direct p t ht hx hy).cost
      exact ⟨u,(C.triangle p x y u).trans (by linarith only [hd,hyu]),
        by unfold b at huz;linarith only [huz]⟩

theorem Complex.subdivides (C : Complex T) (p : V → Plane) :
    Subdivides (intrinsic (T := T) p) := by
  let := C.metric p
  let : ProperSpace (Point T) := C.proper p
  apply attainment_by_cuts (X := Point T)
  intro x y t ht hxy r hr
  obtain ⟨l,hl,h⟩ := exists_lt_of_csInf_lt (C.paths p x y) hr
  obtain ⟨z,hz,hz'⟩ := hl.cut C ht (hxy.trans hl.cost)
  exact ⟨z,hz,hz'.trans (sub_le_sub_right h.le _)⟩

end Surface
end GilbertPollak
end

/-!
## Straightness up to the first vertex

A distance-preserving development on the neighborhood of every nonvertex
suffices. At a vertex only radial distances need to be preserved.
The proof extends a maximal straight prefix by taking two short pieces
on the two sides of its endpoint.
-/
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical RealInnerProductSpace

theorem along_unit {a b c : Plane} (h : dist a b + dist b c = dist a c)
    (hu : 0 < dist a b) :
    c - b = dist b c • unit a b := by
  let w := unit a b
  have hw : ‖w‖ = 1 := unit_norm (dist_pos.mp hu)
  have he : c-a = dist a b • w + (c-b) := by
    rw [← show b-a = dist a b • w from arm_decompose (dist_pos.mp hu)]
    abel
  have hn := norm_add_sq_real (dist a b • w) (c-b)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hu,hw,mul_one,← dist_eq_norm,
    ← dist_eq_norm,dist_comm c a,dist_comm c b,← h,real_inner_smul_left] at hn
  have hi : ⟪w,c-b⟫ = dist b c := by
    apply mul_left_cancel₀ hu.ne'
    linarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hs := norm_sub_sq_real (c-b) (dist b c • w)
  rw [real_inner_smul_right,real_inner_comm,hi,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg dist_nonneg,hw,← dist_eq_norm c b,dist_comm c b] at hs
  change ‖c-b-dist b c • w‖ = 0
  exact sq_eq_zero_iff.mp (by linarith only [hs])

theorem straight_extension {a b c d : Plane}
    (h : dist a b + dist b c = dist a c)
    (k : dist b c + dist c d = dist b d)
    (hbc : 0 < dist b c) :
    dist a c + dist c d = dist a d := by
  have hr := along_unit (a := c) (b := b) (c := a)
    (by rw [dist_comm c b,dist_comm b a,dist_comm c a,add_comm,h])
    (by rwa [dist_comm])
  have e : unit c b = -unit b c := by
    rw [unit,unit,← neg_sub b c,norm_neg,smul_neg,neg_neg]
  rw [e,smul_neg,dist_comm b a] at hr
  have ht := along_unit k hbc
  have hm := arm_decompose (dist_pos.mp hbc)
  have hd : d-a = (dist a b + dist b c + dist c d) • unit b c := by
    rw [add_smul,add_smul,← ht,← hm]
    rw [show dist a b • unit b c = -(a-b) by rw [hr,neg_neg]]
    abel
  rw [← h,dist_comm a d,dist_eq_norm d a,hd,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),unit_norm (dist_pos.mp hbc),mul_one]

variable {X V : Type*}

def StarMetric (d : X → X → ℝ) (f : X → Plane) : Prop :=
  ∀ x, ∃ ε > 0, ∀ y, d x y < ε → d x y = dist (f x) (f y)

def FlatOff (d : X → X → ℝ) (f : X → Plane) (v : V → X) : Prop :=
  ∀ x, (∀ i, 0 < d x (v i)) →
    ∃ ε > 0, ∀ y z, d x y < ε → d x z < ε → d y z = dist (f y) (f z)

theorem maximal_any [PseudoMetricSpace X] [ProperSpace X]
    (f : X → Plane) (v : V → X) (short : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (sub : Subdivides (dist (α := X))) (star : StarMetric dist f) (flat : FlatOff dist f v)
    (a x : X) :
    dist a x = dist (f a) (f x) ∨ ∃ j, 0 < dist a (v j) ∧ 0 < dist (v j) x ∧
      dist a x = dist a (v j) + dist (v j) x := by
  have hc : Continuous f := by
    apply LipschitzWith.continuous (K := 1)
    exact LipschitzWith.of_dist_le_mul fun x y => by simpa using short x y
  let K := closedBall a (dist a x) ∩
    {z | dist a z + dist z x = dist a x ∧ dist a z = dist (f a) (f z)}
  have hk : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  have mem (z : X) (h : dist a z + dist z x = dist a x)
      (e : dist a z = dist (f a) (f z)) : z ∈ K :=
    ⟨mem_closedBall.mpr (by rw [dist_comm];linarith [dist_nonneg (x := z) (y := x)]),h,e⟩
  have ha := mem a (by simp) (by simp)
  obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn ⟨a,ha⟩ ((continuous_const (y := a)).dist continuous_id).continuousOn
  have hz1 := hz.2.1
  have hz2 := hz.2.2
  by_cases h0 : dist z x = 0
  · left

    have he : f z = f x := dist_eq_zero.mp (le_antisymm ((short z x).trans_eq h0) dist_nonneg)
    rw [← he,← hz2]
    linarith
  have hzx : 0 < dist z x := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
  have haz : 0 < dist a z := by
    obtain ⟨ε,hε,st⟩ := star a
    let r := min (ε/2) (dist a x)
    have hax : 0 < dist a x := by linarith [dist_nonneg (x := a) (y := z)]
    have hr : 0 < r := lt_min (by positivity) hax
    obtain ⟨b,hb,hb'⟩ := sub a x r hr.le (min_le_right _ _)
    have hbe : dist a b < ε := hb.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    exact (hr.trans_eq hb.symm).trans_le (hm (mem b (by linarith) (st b hbe)))
  by_cases hj : ∃ j, dist z (v j) = 0
  · obtain ⟨j,hj⟩ := hj
    have e1 : dist (v j) x = dist z x := by
      linarith [dist_triangle z (v j) x,dist_triangle (v j) z x,dist_comm z (v j)]
    have e2 : dist a (v j) = dist a z := by
      linarith [dist_triangle a (v j) z,dist_triangle a z (v j),dist_comm z (v j)]
    exact .inr ⟨j,by rw [e2]; exact haz,
      by rw [e1]; exact hzx, by rw [e1,e2,hz1]⟩
  push Not at hj
  obtain ⟨ε,hε,local_eq⟩ := flat z (fun j => lt_of_le_of_ne dist_nonneg (hj j).symm)
  let r := min (min (dist a z) (dist z x)) (ε/2)
  have hr : 0 < r := lt_min (lt_min haz hzx) (by positivity)
  have hrε : r < ε := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨b,hb,hb'⟩ := sub z a r hr.le (by rw [dist_comm]; exact (min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨c,hc',hc''⟩ := sub z x r hr.le ((min_le_left _ _).trans (min_le_right _ _))
  have hn : dist a b + dist b z = dist a z := by linarith [dist_comm a b,dist_comm b z,dist_comm a z]
  have hnc : dist a c + dist c x = dist a x := by
    linarith [dist_triangle a c x,dist_triangle a z c]
  have hbc : dist b z + dist z c = dist b c := by
    linarith [dist_triangle b z c,dist_triangle a b c,dist_triangle a c x]
  have hbz := local_eq b z (hb.trans_lt hrε) (by simpa using hε)
  have hzc := local_eq z c (by simpa using hε) (hc'.trans_lt hrε)
  have he := local_eq b c (hb.trans_lt hrε) (hc'.trans_lt hrε)
  have hl : dist (f a) (f b) + dist (f b) (f z) = dist (f a) (f z) := by
    linarith only [short a b,hn,hbz,hz2,dist_triangle (f a) (f b) (f z)]
  have he' := straight_extension hl (d := f c) (by rw [← hbz,← hzc,← he,hbc])
    (by rw [← hbz,dist_comm b z,hb]; exact hr)
  have hce : dist a c = dist (f a) (f c) := by linarith
  have hle : dist a c ≤ dist a z := hm (mem c hnc hce)
  exfalso
  linarith

theorem maximal_straight [PseudoMetricSpace X] [ProperSpace X]
    (f : X → Plane) (v : V → X) (short : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (sub : Subdivides (dist (α := X))) (star : StarMetric dist f) (flat : FlatOff dist f v)
    (i : V) (x : X) :
    dist (v i) x = dist (f (v i)) (f x) ∨ ∃ j, i ≠ j ∧ 0 < dist (v j) x ∧
      dist (v i) x = dist (v i) (v j) + dist (v j) x := by
  rcases maximal_any f v short sub star flat (v i) x with h|⟨j,hj,hx,he⟩
  · exact .inl h
  · exact .inr ⟨j,by rintro rfl; simp at hj,hx,he⟩

end GilbertPollak
end

/-!
## A neighborhood stays in the incident faces

For a fixed point, the union of seams through which a walk can first
leave its star is compact. In each incident face the development is
injective, so these seams have positive developed distance from the point.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset Metric Filter Topology
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane}

def Regular (T : Finset (Face V)) (p : V → Plane) : Prop :=
  ∀ t ∈ T, Set.InjOn (dev p) {z | InFace t z}

omit [Fintype V] in
theorem face_compact (t : Face V) : IsCompact {u | InFace t u} := by
  let k := fun w : ℝ × ℝ => blend t w.1 w.2
  have hc : Continuous k := by
    apply continuous_pi
    intro i
    unfold k blend
    fun_prop
  have he : {u | InFace t u} = k '' delta := by
    ext z
    constructor
    · rintro ⟨x,y,hx,hy,hxy,rfl⟩
      exact ⟨(x,y),⟨hx,hy,hxy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy,hxy⟩,rfl⟩
      exact ⟨x,y,hx,hy,hxy,rfl⟩
  rw [he]
  exact delta_compact.image hc

omit [DecidableEq V] in
theorem dev_continuous (p : V → Plane) : Continuous (dev p) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem Regular.seams (h : Regular T p) (x : Point T) :
    ∃ ε > 0, ∀ t ∈ T, ∀ u ∈ T, ∀ z, InFace t x.val → InFace t z → InFace u z →
      dist (dev p x.val) (dev p z) < ε → InFace u x.val := by
  have aux (t u : Face V) : ∀ᶠ ε in 𝓝 (0:ℝ), t ∈ T → u ∈ T →
      ∀ z, InFace t x.val → InFace t z → InFace u z →
        dist (dev p x.val) (dev p z) < ε → InFace u x.val := by
    by_cases ok : t ∈ T ∧ InFace t x.val ∧ ¬ InFace u x.val ∧
        ∃ z, InFace t z ∧ InFace u z
    · obtain ⟨ht,hx,hu,hne⟩ := ok
      have hk := (face_compact t).inter_right (face_compact u).isClosed
      obtain ⟨w,⟨hw,hw'⟩,hm⟩ := hk.exists_isMinOn hne
        ((continuous_const (y := dev p x.val)).dist (dev_continuous p)).continuousOn
      have hp : 0 < dist (dev p x.val) (dev p w) := by
        apply dist_pos.mpr
        intro he
        exact hu ((h _ ht hx hw he).symm ▸ (show InFace u w from hw'))
      apply (eventually_lt_nhds hp).mono
      intro ε hε _ _ z _ hz hz' hd
      exact (not_le_of_gt (hd.trans hε) (hm ⟨hz,hz'⟩)).elim
    · exact Eventually.of_forall fun _ ht _ z hx hz hz' _ =>
        Classical.byContradiction fun hu => ok ⟨ht,hx,hu,z,hz,hz'⟩
  have all := eventually_all.mpr fun t => eventually_all.mpr (aux t)
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,he⟩ := (ht.and (all.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε,hε,fun t ht u hu => he t u ht hu⟩

theorem Regular.star_faces (h : Regular T p) (C : Complex T) (x : Point T) :
    ∃ ε > 0, ∀ y, intrinsic p x y < ε → ∀ u ∈ T, InFace u y.val → InFace u x.val := by
  obtain ⟨ε,hε,seam⟩ := h.seams x
  have aux {a b : Point T} {l : ℝ} (N : Walk p T a b l)
      (near : dist (dev p x.val) (dev p a.val) + l < ε)
      (start : ∀ u ∈ T, InFace u a.val → InFace u x.val) :
      ∀ u ∈ T, InFace u b.val → InFace u x.val := by
    induction N with
    | stay => exact start
    | @step a b c r t ht ha hb tail ih =>
      have hn : dist (dev p x.val) (dev p b.val) + r < ε := by
        linarith only [near,dist_triangle (dev p x.val) (dev p a.val) (dev p b.val)]
      apply ih hn
      intro u hu hb'
      exact seam t ht u hu b.val (start t ht ha) hb hb' (by linarith only [hn,tail.nn])
  refine ⟨ε,hε,?_⟩
  intro y hy
  obtain ⟨l,hl,he⟩ := exists_lt_of_csInf_lt (C.paths p x y) hy
  exact aux hl (by simpa using he) fun _ _ h => h

theorem Regular.star (h : Regular T p) (C : Complex T) :
    StarMetric (intrinsic p) (fun x : Point T => dev p x.val) := by
  intro x
  obtain ⟨ε,hε,hh⟩ := h.star_faces C x
  refine ⟨ε,hε,?_⟩
  intro y hy
  obtain ⟨t,ht,hty⟩ := y.property
  exact le_antisymm (direct p t ht (x := x) (y := y) (hh _ hy _ ht hty) hty).cost (C.short p x y)

theorem Regular.separated (h : Regular T p) (C : Complex T) {x y : Point T}
    (e : intrinsic p x y = 0) : x = y := by
  obtain ⟨ε,hε,hh⟩ := h.star_faces C x
  obtain ⟨t,ht,hy⟩ := y.property
  have he := dist_eq_zero.mp (le_antisymm ((C.short p x y).trans_eq e) dist_nonneg)
  exact Subtype.ext (h _ ht (hh y (e.trans_lt hε) t ht hy) hy he)

theorem Regular.labels (h : Regular T p) (C : Complex T) : Separated C p := by
  intro i j hne
  apply lt_of_le_of_ne ((C.dist_weights p).nn i j)
  intro e
  have he : atom i = atom j := congrArg Subtype.val
    (h.separated C (x := vertex C i) (y := vertex C j) e.symm)
  simpa [atom,hne] using congrFun he i

def Flat (C : Complex T) (p : V → Plane) :=
  FlatOff (intrinsic p) (fun x : Point T => dev p x.val) (vertex C)

theorem Regular.straight (h : Regular T p) (C : Complex T) (flat : Flat C p) :
    Straight C p := by
  let := C.metric p
  let : ProperSpace (Point T) := C.proper p
  intro i x
  have hm := maximal_straight (fun z : Point T => dev p z.val) (vertex C)
    (C.short p) (C.subdivides p) (h.star C) flat i x
  rcases hm with he|ho
  · left
    rwa [show dev p (vertex C i).val = p i from dev_atom p i] at he
  · exact .inr ho

end GilbertPollak.Surface
end

/-!
## Nonbranching along an active segment

If two geodesics with the same initial point and length have a common
interior point, and one runs through flat charts up to its endpoint,
their endpoints coincide in the intrinsic pseudometric. The proof
maximizes the distance of a common point from the starting point.
-/
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical RealInnerProductSpace

private theorem antipodes {x y z w : Plane} {r : ℝ} (hr : 0 < r)
    (hx : dist x z = r) (hy : dist z y = r) (hw : dist z w = r)
    (hxy : dist x y = r+r) (hxw : dist x w = r+r) : y = w := by
  have pos := hr.trans_eq hx.symm
  have ht := along_unit (a := x) (b := z) (c := y) (by linarith) pos
  have hs := along_unit (a := x) (b := z) (c := w) (by linarith) pos
  rw [hy] at ht
  rw [hw] at hs
  have he := ht.trans hs.symm
  exact sub_left_inj.mp he

variable {X V : Type*} [PseudoMetricSpace X]

theorem no_branch [ProperSpace X] (f : X → Plane) (v : V → X)
    (sub : Subdivides (dist (α := X))) (flat : FlatOff dist f v)
    {b a c z : X} (sep : 0 < dist a c) (hb : 0 < dist b z)
    (equal : dist b a = dist b c) (ha : dist b z + dist z a = dist b a)
    (hc : dist b z + dist z c = dist b c)
    (clear : ∀ u, 0 < dist b u → 0 < dist u c → dist b u + dist u c = dist b c →
      ∀ i, 0 < dist u (v i)) : False := by
  let K := closedBall b (dist b c) ∩
    {u | dist b u + dist u a = dist b a ∧ dist b u + dist u c = dist b c}
  have hk : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have mem (u : X) (h1 : dist b u + dist u a = dist b a)
      (h2 : dist b u + dist u c = dist b c) : u ∈ K :=
    ⟨mem_closedBall.mpr (by rw [dist_comm];linarith [dist_nonneg (x := u) (y := c)]),h1,h2⟩
  obtain ⟨u,hu,hm⟩ := hk.exists_isMaxOn ⟨z,mem z ha hc⟩
    ((continuous_const (y := b)).dist continuous_id).continuousOn
  have h1 := hu.2.1
  have h2 := hu.2.2
  have hbu : 0 < dist b u := hb.trans_le (hm (mem z ha hc))
  have huc : 0 < dist u c := by linarith [dist_triangle a u c,dist_comm a u]
  obtain ⟨ε,hε,fl⟩ := flat u (clear u hbu huc h2)
  let r := min (min (dist b u) (dist u c)) (ε/2)
  have hr : 0 < r := lt_min (lt_min hbu huc) (by positivity)
  have re : r < ε := (min_le_right _ _).trans_lt (by linarith)
  have ra : r ≤ dist u a := by
    rw [show dist u a = dist u c by linarith]
    exact (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨x,hx,hx'⟩ := sub u b r hr.le (by rw [dist_comm]; exact (min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨y,hy,hy'⟩ := sub u a r hr.le ra
  obtain ⟨w,hw,hw'⟩ := sub u c r hr.le ((min_le_left _ _).trans (min_le_right _ _))
  rw [dist_comm x b,dist_comm u b] at hx'
  have hxy : dist x y = r+r := by
    linarith only [hx,hx',hy,hy',h1,dist_comm u x,dist_triangle x u y,
      dist_triangle b x y,dist_triangle b y a]
  have hxw : dist x w = r+r := by
    linarith only [hx,hx',hw,hw',h2,dist_comm u x,dist_triangle x u w,
      dist_triangle b x w,dist_triangle b w c]
  have ux := hx.trans_lt re
  have uy := hy.trans_lt re
  have uw := hw.trans_lt re
  have uu : dist u u < ε := by simpa using hε
  have eq := antipodes hr ((fl x u ux uu).symm.trans ((dist_comm _ _).trans hx))
    ((fl u y uu uy).symm.trans hy) ((fl u w uu uw).symm.trans hw)
    ((fl x y ux uy).symm.trans hxy) ((fl x w ux uw).symm.trans hxw)
  have h0 := fl y w uy uw
  rw [eq,dist_self] at h0
  have hby : dist b y = dist b u + r := by
    linarith only [dist_triangle b u y,dist_triangle b y a,h1,hy,hy']
  have my : y ∈ K := mem y (by linarith only [h1,hby,hy'])
    (by linarith only [dist_triangle b y c,dist_triangle y w c,h2,hw',hby,h0])
  have he : dist b y ≤ dist b u := hm my
  linarith only [he,hby,hr]

end GilbertPollak
end

/-!
## Crossing in a flat development, including ties

If an endpoint of one segment is at most as far from the intersection
as either endpoint of the other, both distances to those endpoints are
strictly shorter than the second segment. Nonbranching gives strictness.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X V : Type*} [PseudoMetricSpace X] [DecidableEq V] [Fintype V] {v : V → X}

def Critical (v : V → X) (i j : V) :=
  induced v i j = bottle (induced v) i j

def Meets (v : V → X) (i j : V) (x : X) :=
  dist (v i) x + dist x (v j) = dist (v i) (v j)

namespace Critical
variable {b c a i j : V} {z : X}

theorem symm (e : Critical v b c) : Critical v c b :=
  ((induced_weights v).swap _ _).trans (e.trans ((induced_weights v).ultra.swap _ _))

theorem bypass (e : Critical v b c) (a : V) :
    dist (v b) (v c) ≤ max (dist (v b) (v a)) (dist (v a) (v c)) := by
  let W := induced_weights v
  exact e.le.trans ((W.ultra.tri b a c).trans (max_le_max (W.bottle_le _ _) (W.bottle_le _ _)))

theorem clear (e : Critical v b c) (u : X) (hb : 0 < dist (v b) u) (hc : 0 < dist u (v c))
    (h : Meets v b c u) (j : V) : 0 < dist u (v j) := by
  by_contra! h0
  have hh := e.bypass j
  unfold Meets at h
  rcases le_max_iff.mp hh with k|k
  · linarith [dist_triangle (v b) u (v j)]
  · linarith [dist_triangle (v j) u (v c),dist_comm u (v j)]

theorem half_pos (e : Critical v b c) (h : Meets v b c z)
    (sep : ∀ i j, i ≠ j → 0 < dist (v i) (v j)) (ne : b ≠ a) (ne' : a ≠ c) :
    0 < dist z (v a) := by
  by_contra! h0
  have hb : 0 < dist (v b) z := by linarith [sep b a ne,dist_triangle (v b) z (v a)]
  have hc : 0 < dist z (v c) := by
    linarith [sep a c ne',dist_triangle (v a) z (v c),dist_comm (v a) z]
  exact (not_le_of_gt (e.clear z hb hc h a)) h0

omit [DecidableEq V] [Fintype V] in
theorem rev (h : Meets v b c z) : Meets v c b z := by
  unfold Meets at *
  rw [dist_comm (v c) z,dist_comm z (v b),dist_comm (v c) (v b),add_comm,h]

variable [ProperSpace X] {f : X → Plane}

theorem shortcut (e : Critical v b c) (h : Meets v b c z)
    (sub : Subdivides (dist (α := X))) (flat : FlatOff dist f v)
    (hp : 0 < dist z (v b)) (sep : 0 < dist (v a) (v c))
    (ha : dist z (v a) ≤ dist z (v c)) : dist (v b) (v a) < dist (v b) (v c) := by
  by_contra! hle
  have he := dist_triangle (v b) z (v a)
  have hc := h
  unfold Meets at hc
  exact no_branch f v sub flat sep (by rwa [dist_comm]) (by linarith) (by linarith) h e.clear

theorem nearest (e : Critical v b c) (h : Meets v b c z)
    (sub : Subdivides (dist (α := X))) (flat : FlatOff dist f v)
    (sep : ∀ i j, i ≠ j → 0 < dist (v i) (v j)) (ba : b ≠ a) (ac : a ≠ c)
    (ha : dist z (v a) ≤ min (dist z (v b)) (dist z (v c))) : False := by
  have hr := e.half_pos h sep ba ac
  obtain ⟨hb,hc⟩ := le_min_iff.mp ha
  have h1 := e.shortcut h sub flat (hr.trans_le hb) (sep a c ac) hc
  have h2 := e.symm.shortcut (rev h) sub flat (hr.trans_le hc) (sep a b ba.symm) hb
  rw [dist_comm (v c) (v a),dist_comm (v c) (v b)] at h2
  exact (not_le_of_gt (max_lt h1 h2)) (e.bypass a)

theorem disjoint (e : Critical v b c) (h : Meets v b c z)
    (g : Critical v i j) (k : Meets v i j z)
    (sub : Subdivides (dist (α := X))) (flat : FlatOff dist f v)
    (sep : ∀ i j, i ≠ j → 0 < dist (v i) (v j))
    (bi : b ≠ i) (bj : b ≠ j) (ci : c ≠ i) (cj : c ≠ j) : False := by
  rcases le_total (min (dist z (v i)) (dist z (v j)))
    (min (dist z (v b)) (dist z (v c))) with H|H
  · rcases min_choice (dist z (v i)) (dist z (v j)) with m|m <;> rw [m] at H
    · exact e.nearest h sub flat sep bi ci.symm H
    · exact e.nearest h sub flat sep bj cj.symm H
  · rcases min_choice (dist z (v b)) (dist z (v c)) with m|m <;> rw [m] at H
    · exact g.nearest k sub flat sep bi.symm bj H
    · exact g.nearest k sub flat sep ci.symm cj H

end Critical
end GilbertPollak
end

/-!
## A label cannot separate two nontrivial optimal subtrees

Here the branches are subsets of the carrier, while the marked
comparison uses finite subsets of the index type.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

structure Reduced {X V : Type*} [DecidableEq X] (d : X → X → ℝ)
    (v : V → X) (P : Finset X) : Prop where
  size : 3 ≤ P.card
  labels : ∀ x ∈ P, ∃ i, v i = x
  cut : ∀ i (A B : Finset X), A ∪ B = P → Disjoint A B → A.Nonempty → B.Nonempty →
    steiner d (insert (v i) A) + steiner d (insert (v i) B) ≤ steiner d P →
    A = {v i} ∨ B = {v i}

namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {D : Family V} {I : Pattern V}

theorem Complex.inj (C : Complex T) : Function.Injective (vertex C) := by
  intro i j h
  have he : atom i = atom j := congrArg Subtype.val h
  by_contra hn
  simpa [atom,hn] using congrFun he i

@[instance_reducible] def Regular.metric (h : Regular T p) (C : Complex T) : MetricSpace (Point T) where
  toPseudoMetricSpace := C.metric p
  eq_of_dist_eq_zero := fun e => h.separated C e

theorem Family.Maximum.cut_marks (H : D.Maximum I p)
    (sep : Separated I.connected p) (i : V) {A B : Finset V}
    (cover : A ∪ B = I.marks) (apart : Disjoint A B)
    (na : A.Nonempty) (nb : B.Nonempty)
    (cost_le : cost I.connected p (insert i A) + cost I.connected p (insert i B) ≤ I.S p) :
    A = {i} ∨ B = {i} := by
  have both : cost I.connected p (insert i I.marks) ≤ I.S p := by
    let := I.connected.metric p
    let : ProperSpace (Point I.faces) := I.connected.proper p
    apply le_trans _ cost_le
    unfold cost
    rw [← cover,image_insert,image_union,image_insert,image_insert,
      ← insert_union]
    have he := steiner_join (mem_insert_self (vertex I.connected i) (A.image (vertex I.connected)))
      (mem_insert_self (vertex I.connected i) (B.image (vertex I.connected)))
    rw [insert_union,union_insert,insert_idem,← insert_union] at he
    exact he
  have hi : i ∈ I.marks :=
    Classical.byContradiction fun h => (not_le_of_gt (H.extra_label sep h)) (both.trans_eq H.norm)
  apply Classical.byContradiction
  intro h
  push Not at h
  have sa : 2 ≤ (insert i A).card := by
    obtain ⟨x,hx⟩ := na
    apply Classical.byContradiction
    intro hle
    push Not at hle
    have hc := card_pos.mpr (insert_nonempty i A)
    obtain ⟨u,he⟩ := card_eq_one.mp (by omega : (insert i A).card = 1)
    have hu : i = u := mem_singleton.mp (he ▸ mem_insert_self i A)
    subst u
    exact h.1 (eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨⟨x,hx⟩,fun y hy => mem_singleton.mp (he ▸ mem_insert_of_mem hy)⟩)
  have sb : 2 ≤ (insert i B).card := by
    obtain ⟨x,hx⟩ := nb
    apply Classical.byContradiction
    intro hle
    push Not at hle
    have hc := card_pos.mpr (insert_nonempty i B)
    obtain ⟨u,he⟩ := card_eq_one.mp (by omega : (insert i B).card = 1)
    have hu : i = u := mem_singleton.mp (he ▸ mem_insert_self i B)
    subst u
    exact h.2 (eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨⟨x,hx⟩,fun y hy => mem_singleton.mp (he ▸ mem_insert_of_mem hy)⟩)
  have he : insert i A ∪ insert i B = I.marks := by
    rw [insert_union,union_insert,insert_idem,cover,insert_eq_of_mem hi]
  have lt1 : (insert i A).card < I.marks.card := by
    obtain ⟨x,hx,hn⟩ := exists_mem_ne sb i
    apply card_lt_card
    refine ⟨subset_union_left.trans (le_of_eq he),fun hs => ?_⟩
    have hx' := hs (he ▸ mem_union_right (insert i A) hx)
    exact disjoint_left.mp apart ((mem_insert.mp hx').resolve_left hn)
      ((mem_insert.mp hx).resolve_left hn)
  have lt2 : (insert i B).card < I.marks.card := by
    obtain ⟨x,hx,hn⟩ := exists_mem_ne sa i
    apply card_lt_card
    refine ⟨subset_union_right.trans (le_of_eq he),fun hs => ?_⟩
    have hx' := hs (he ▸ mem_union_left (insert i B) hx)
    exact disjoint_left.mp apart ((mem_insert.mp hx).resolve_left hn)
      ((mem_insert.mp hx').resolve_left hn)
  exact (not_le_of_gt (H.no_split sep (mem_insert_self i A) (mem_insert_self i B) he sa sb lt1 lt2)) cost_le

theorem Family.Maximum.reduced (H : D.Maximum I p)
    (sep : Separated I.connected p) :
    Reduced (intrinsic p) (vertex I.connected) (I.marks.image (vertex I.connected)) := by
  let f := vertex I.connected
  have inj := I.connected.inj
  refine ⟨by rw [card_image_of_injective _ inj]; exact I.three H.violates,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,e⟩ := mem_image.mp hx
    exact ⟨i,e⟩
  intro i A B he dis na nb hs
  let L := I.marks.filter (fun j => f j ∈ A)
  let R := I.marks.filter (fun j => f j ∈ B)
  have hl : L.image f = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (show x ∈ I.marks.image f by rw [← he]; simp [hx])
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,hx⟩)
  have hr : R.image f = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (show x ∈ I.marks.image f by rw [← he]; simp [hx])
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,hx⟩)
  have ec : L ∪ R = I.marks := by
    apply image_injective inj
    rw [image_union,hl,hr,he]
  have dd : Disjoint L R := disjoint_left.mpr fun _ l r =>
    disjoint_left.mp dis (mem_filter.mp l).2 (mem_filter.mp r).2
  have hc : cost I.connected p (insert i L) + cost I.connected p (insert i R) ≤ I.S p := by
    unfold cost
    rw [image_insert,image_insert,show L.image (vertex I.connected) = A from hl,
      show R.image (vertex I.connected) = B from hr]
    exact hs
  rw [← hl] at na
  rw [← hr] at nb
  rcases H.cut_marks sep i ec dd (image_nonempty.mp na) (image_nonempty.mp nb) hc with k|k
  · exact .inl (by rw [← hl,k,image_singleton])
  · exact .inr (by rw [← hr,k,image_singleton])

end Surface
end GilbertPollak
end

/-!
## The 120 degree condition in a locally flat space

It suffices to move the junction towards the sum of the two unit
directions. The required test points are midpoints of equal short
pieces of the two rays. They exist even at a convex boundary chart.
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace

theorem angle_test {z u v : Plane} (hu : z ≠ u) (hv : z ≠ v)
    (test : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let a := unit z u + unit z v
      dist z u + dist z v ≤ t * ‖a‖ + dist (z+t • a) u + dist (z+t • a) v) :
    ⟪unit z u,unit z v⟫ ≤ -(1/2 : ℝ) := by
  let a := unit z u + unit z v
  let k := ‖a‖^2 / (2 * dist z u) + ‖a‖^2 / (2 * dist z v)
  have lim : Tendsto (fun t : ℝ => ‖a‖ + t*k) (𝓝[>] 0) (𝓝 ‖a‖) := by
    have hh := (tendsto_const_nhds (x := ‖a‖)).add ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const k)
    simpa using hh.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have diff : ⟪unit z u + unit z v,a⟫ ≤ ‖a‖ := by
    apply ge_of_tendsto lim
    filter_upwards [test,self_mem_nhdsWithin] with t h ht
    change 0 < t at ht
    change dist z u + dist z v ≤ t * ‖a‖ + dist (z+t • a) u + dist (z+t • a) v at h
    rw [inner_add_left]
    apply le_of_mul_le_mul_left _ ht
    unfold k
    linarith only [h,arm_error hu a t,arm_error hv a t]
  change ⟪a,a⟫ ≤ ‖a‖ at diff
  rw [real_inner_self_eq_norm_sq] at diff
  have ht : ‖a‖^2 ≤ 1 := by nlinarith
  unfold a at ht
  rw [norm_add_sq_real,unit_norm hu,unit_norm hv] at ht
  linarith

theorem unit_between {a b c : Plane} (h : dist a b + dist b c = dist a c)
    (hp : 0 < dist a b) : c-a = dist a c • unit a b := by
  rw [← h,add_smul,← along_unit h hp,← arm_decompose (dist_pos.mp hp)]
  abel

theorem between_dir {a b c : Plane} (h : dist a b + dist b c = dist a c)
    (hp : 0 < dist a b) : unit a b = unit a c := by
  have hpos : 0 < dist a c := by linarith [dist_nonneg (x := b) (y := c)]
  apply smul_right_injective (M := Plane) hpos.ne'
  dsimp only
  rw [← unit_between h hp,← arm_decompose (dist_pos.mp hpos)]

theorem midpoint_developed {a b c : Plane} (h : dist a b + dist b c = dist a c)
    (eq : dist a b = dist b c) : (2:ℝ) • b = a+c := by
  by_cases hn : a = b
  · subst b
    rw [dist_self] at eq
    rw [dist_eq_zero.mp eq.symm,two_smul]
  have e := along_unit h (dist_pos.mpr hn)
  rw [← eq,← arm_decompose hn] at e
  rw [two_smul]
  calc
    b+b = b+(b-a)+a := by abel
    _ = _ := by rw [← e];abel

variable {X : Type*} [MetricSpace X] {z : X} {f : X → Plane} {ε : ℝ}

def Chart (f : X → Plane) (z : X) (ε : ℝ) : Prop :=
  ∀ x y, dist z x < ε → dist z y < ε → dist x y = dist (f x) (f y)

theorem Chart.part (ch : Chart f z ε) (sub : Subdivides (dist (α := X)))
    {u : X} (hu : dist z u < ε) {t : ℝ} (ht : 0 < t) (h : t ≤ dist z u) :
    ∃ x, dist z x = t ∧ f x = f z + t • unit (f z) (f u) := by
  obtain ⟨x,hx,hx'⟩ := sub z u t ht.le h
  have hzx : dist z x < ε := hx.trans_lt (h.trans_lt hu)
  have zz : dist z z < ε := by rw [dist_self]; linarith
  have pos : 0 < dist (f z) (f x) := by rw [← ch z x zz hzx,hx]; exact ht
  have btw : dist (f z) (f x) + dist (f x) (f u) = dist (f z) (f u) := by
    rw [← ch _ _ zz hzx,← ch _ _ hzx hu,← ch _ _ zz hu,hx,hx']; ring
  exact ⟨x,hx,by
    rw [← between_dir btw pos,← hx,ch z x zz hzx,← arm_decompose (dist_pos.mp pos)]
    abel⟩

theorem Chart.move (ch : Chart f z ε) (sub : Subdivides (dist (α := X)))
    {u v : X} (hu : dist z u < ε) (hv : dist z v < ε) {t : ℝ} (ht : 0 < t)
    (htu : 2*t ≤ dist z u) (htv : 2*t ≤ dist z v) (he : 4*t < ε) :
    ∃ w, dist z w < ε ∧ f w = f z + t • (unit (f z) (f u) + unit (f z) (f v)) := by
  obtain ⟨x,hx,ex⟩ := ch.part sub hu (by positivity) htu
  obtain ⟨y,hy,ey⟩ := ch.part sub hv (by positivity) htv
  obtain ⟨w,hw,hw'⟩ := sub x y (dist x y/2) (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
  have hxy : dist x y ≤ 4*t := by linarith [dist_triangle x z y,dist_comm x z]
  have hzw : dist z w < ε := by linarith [dist_triangle z x w]
  have hxx : dist z x < ε := by linarith
  have hyy : dist z y < ε := by linarith
  have e : (2:ℝ) • f w = f x + f y := by
    apply midpoint_developed
    · rw [← ch _ _ hxx hzw,← ch _ _ hzw hyy,← ch _ _ hxx hyy];linarith
    · rw [← ch _ _ hxx hzw,← ch _ _ hzw hyy];linarith
  rw [ex,ey] at e
  refine ⟨w,hzw,?_⟩
  apply smul_right_injective (M := Plane) (show (2:ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [e]; module

theorem Chart.angle (ch : Chart f z ε) (sub : Subdivides (dist (α := X)))
    {u v : X} (nu : z ≠ u) (nv : z ≠ v)
    (hu : dist z u < ε) (hv : dist z v < ε)
    (test : ∀ w, dist z u + dist z v ≤ dist z w + dist w u + dist w v) :
    ⟪unit (f z) (f u),unit (f z) (f v)⟫ ≤ -(1/2 : ℝ) := by
  have hp := dist_pos.mpr nu
  have hq := dist_pos.mpr nv
  have hε := hp.trans hu
  have hz : dist z z < ε := by simpa using hε
  apply angle_test (dist_pos.mp (hp.trans_eq (ch _ _ hz hu)))
    (dist_pos.mp (hq.trans_eq (ch _ _ hz hv)))
  have event (a b : ℝ) (hb : 0 < b) : ∀ᶠ t in 𝓝[>] (0:ℝ), a*t < b :=
    ((continuous_const.mul continuous_id).tendsto (0 : ℝ) |>.eventually
      (eventually_lt_nhds (by simpa using hb : a*0 < b))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,event 2 _ hp,event 2 _ hq,event 4 _ hε] with t ht hu' hv' he
  change 0 < t at ht
  obtain ⟨w,hw,eq⟩ := ch.move sub hu hv ht hu'.le hv'.le he
  have h := test w
  rw [ch _ _ hz hu,ch _ _ hz hv,ch _ _ hz hw,ch _ _ hw hu,ch _ _ hw hv,eq,
    dist_comm (f z) (f z + _),dist_eq_norm (_ + _) (f z),add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  exact h

end GilbertPollak
end

noncomputable section
namespace GilbertPollak.Intrinsic
open Finset
open scoped Classical RealInnerProductSpace
variable {X : Type*} [DecidableEq X] [MetricSpace X] [ProperSpace X]
    {A B C D : Finset X} {z u v : X} {f : X → Plane} {ε : ℝ}

structure Tiny (z : X) (A : Finset X) (u : X) (ε : ℝ) : Prop where
  ray : HasRay z A u
  near : dist z u < ε

omit [ProperSpace X] in
theorem Tiny.ne (h : Tiny z A u ε) (ch : Chart f z ε) : f z ≠ f u := by
  have hp := dist_pos.mpr h.ray.1
  have h0 : dist z z < ε := by rw [dist_self];exact hp.trans h.near
  exact dist_pos.mp (hp.trans_eq (ch _ _ h0 h.near))

theorem Tiny.inner_le (h : Tiny z A u ε) (ch : Chart f z ε)
    (sub : Subdivides (dist (α := X))) (k : Tiny z B v ε)
    (tight : rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) z) :
    ⟪unit (f z) (f u),unit (f z) (f v)⟫ ≤ -(1/2 : ℝ) :=
  ch.angle sub h.ray.1 k.ray.1 h.near k.near (h.ray.compare k.ray tight)

omit [ProperSpace X] in
theorem tiny_of_ray (hε : 0 < ε) (sub : Subdivides (dist (α := X))) (h : HasRay z A u) :
    ∃ b, Tiny z A b ε ∧ dist z b + dist b u = dist z u := by
  let r := min (ε/2) (dist z u)
  have hr : 0 < r := lt_min (by positivity) (dist_pos.mpr h.1)
  obtain ⟨b,hb,hb'⟩ := sub z u r hr.le (min_le_right _ _)
  have e : dist z b + dist b u = dist z u := by linarith
  refine ⟨b,⟨?_,hb.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩,e⟩
  obtain ⟨_,P,Q,he,hc⟩ := h
  exact ⟨dist_pos.mp (hr.trans_eq hb.symm),P,Q,he,by linarith only [e,hc,rooted_move P b u]⟩

theorem small_ray (hε : 0 < ε) (sub : Subdivides (dist (α := X)))
    (ha : A.Nonempty) (hz : z ∉ A) : ∃ b, Tiny z A b ε := by
  obtain ⟨u,h⟩ := ray_exists ha hz
  obtain ⟨b,hb,_⟩ := tiny_of_ray hε sub h
  exact ⟨b,hb⟩

omit [ProperSpace X] in
theorem tiny_direction (hε : 0 < ε) (sub : Subdivides (dist (α := X))) (ch : Chart f z ε)
    (short : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (h : HasRay z A u) (he : dist z u = dist (f z) (f u)) :
    ∃ b, Tiny z A b ε ∧ unit (f z) (f b) = unit (f z) (f u) := by
  obtain ⟨b,hb,hs⟩ := tiny_of_ray hε sub h
  refine ⟨b,hb,between_dir ?_ (dist_pos.mpr (hb.ne ch))⟩
  linarith only [short z b,short b u,hs,he,dist_triangle (f z) (f b) (f u)]

theorem no_four_branches (ch : Chart f z ε) (hε : 0 < ε) (sub : Subdivides (dist (α := X))) (ha : z ∉ A) (hb : z ∉ B) (hc : z ∉ C) (hd : z ∉ D)
    (na : A.Nonempty) (nb : B.Nonempty) (nc : C.Nonempty) (nd : D.Nonempty)
    (h : rootedCost A z + rootedCost B z + rootedCost C z + rootedCost D z ≤
      rootedCost (A ∪ B ∪ C ∪ D) z) : False := by
  obtain ⟨a,ra⟩ := small_ray hε sub na ha
  obtain ⟨b,rb⟩ := small_ray hε sub nb hb
  obtain ⟨c,rc⟩ := small_ray hε sub nc hc
  obtain ⟨d,rd⟩ := small_ray hε sub nd hd
  have habc : rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z := by
    linarith only [h,rooted_join (A ∪ B ∪ C) D z]
  apply no_four_rays (d := unit (f z) (f d)) (unit_norm (ra.ne ch)) (unit_norm (rb.ne ch)) (unit_norm (rc.ne ch))
  · exact ra.inner_le ch sub rb (tight_left habc)
  · apply ra.inner_le ch sub rc
    apply tight_left (C := B)
    rw [show A ∪ C ∪ B = A ∪ B ∪ C by ac_rfl]
    linarith only [habc]
  · apply rb.inner_le ch sub rc
    apply tight_left (C := A)
    rw [show B ∪ C ∪ A = A ∪ B ∪ C by ac_rfl]
    linarith only [habc]
  · apply ra.inner_le ch sub rd
    apply tight_left (C := B ∪ C)
    rw [show A ∪ D ∪ (B ∪ C) = A ∪ B ∪ C ∪ D by ac_rfl]
    linarith only [h, rooted_join B C z]
  · apply rb.inner_le ch sub rd
    apply tight_left (C := A ∪ C)
    rw [show B ∪ D ∪ (A ∪ C) = A ∪ B ∪ C ∪ D by ac_rfl]
    linarith only [h, rooted_join A C z]
  · apply rc.inner_le ch sub rd
    apply tight_left (C := A ∪ B)
    rw [show C ∪ D ∪ (A ∪ B) = A ∪ B ∪ C ∪ D by ac_rfl]
    linarith only [h, rooted_join A B z]

end GilbertPollak.Intrinsic
end
