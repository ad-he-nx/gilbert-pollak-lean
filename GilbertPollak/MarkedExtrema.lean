module

public import GilbertPollak.Complexes

@[expose] public section

/-!
## A lexicographic maximum on a finite union of compact parameter sets

The second coordinate counts marked labels. It is constant on each of
the finitely many parameter sets. A parameter set may be empty.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {I X : Type*} [Finite I] [TopologicalSpace X]

theorem finite_maximum (K : I → Set X) (F : I → X → ℝ)
    (compact : ∀ i, IsCompact (K i)) (cont : ∀ i, Continuous (F i))
    (hne : ∃ i x, x ∈ K i) :
    ∃ i x, x ∈ K i ∧ ∀ j y, y ∈ K j → F j y ≤ F i x := by
  let S := ⋃ i, F i '' K i
  have hc : IsCompact S := isCompact_iUnion fun i => (compact i).image (cont i)
  obtain ⟨i,x,hx⟩ := hne
  have hS : S.Nonempty := ⟨F i x,Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩⟩
  obtain ⟨v,hv,hm⟩ := hc.exists_isMaxOn hS (continuous_id.continuousOn)
  obtain ⟨j,y,hy,rfl⟩ := Set.mem_iUnion.mp hv
  exact ⟨j,y,hy,fun k z hz => hm (Set.mem_iUnion.mpr ⟨k,z,hz,rfl⟩)⟩

theorem finite_priorities (K : I → Set X) (F : I → X → ℝ) (m : I → ℕ) (E : X → ℝ)
    (compact : ∀ i, IsCompact (K i)) (cont : ∀ i, Continuous (F i))
    (hE : Continuous E) (hne : ∃ i x, x ∈ K i) :
    ∃ i x, x ∈ K i ∧ ∀ j y, y ∈ K j →
      F j y ≤ F i x ∧ (F j y = F i x → m i ≤ m j ∧ (m j = m i → E y ≤ E x)) := by
  obtain ⟨a,u,hu,hum⟩ := finite_maximum K F compact cont hne
  let L : I → Set X := fun i => K i ∩ {x | F i x = F a u}
  have hL : ∀ i, IsCompact (L i) :=
    fun i => (compact i).inter_right (isClosed_eq (cont i) continuous_const)
  obtain ⟨b,v,⟨hv,hvu⟩,hvm⟩ := finite_maximum L (fun i _ => -(m i : ℝ))
    hL (fun _ => continuous_const) ⟨a,u,hu,rfl⟩
  let M : I → Set X := fun i => if m i = m b then L i else ∅
  have hM : ∀ i, IsCompact (M i) := by
    intro i
    unfold M
    split
    · exact hL i
    · exact isCompact_empty
  obtain ⟨c,w,hw,hwm⟩ := finite_maximum M (fun _ => E) hM (fun _ => hE)
    ⟨b,v,by simpa [M] using (show v ∈ L b from ⟨hv,hvu⟩)⟩
  have hm : m c = m b := by
    by_contra h
    simp [M,h] at hw
  rw [show M c = L c by simp [M,hm]] at hw
  have he : F c w = F a u := hw.2
  refine ⟨c,w,hw.1,fun j y hy => ⟨(hum j y hy).trans_eq he.symm,?_⟩⟩
  intro eq
  have hl : y ∈ L j := ⟨hy,eq.trans he⟩
  have hc := neg_le_neg_iff.mp (hvm j y hl)
  refine ⟨by rw [hm];exact_mod_cast hc,fun e => hwm j y ?_⟩
  simpa [M,e.trans hm] using hl

end GilbertPollak
end

/-!
## Choosing a normalized marked extremum

For each number of labels the input specifies a closed cone of admissible
developments for each underlying complex. The cone can contain flat faces.
Only violating configurations need an a priori radius estimate.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset Metric
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

structure Pattern (V : Type*) [DecidableEq V] [Fintype V] where
  faces : Finset (Face V)
  connected : Complex faces
  marks : Finset V
  ne : marks.Nonempty

instance : Finite (Pattern V) := by
  apply Finite.of_injective (fun I : Pattern V => (I.faces,I.marks))
  rintro ⟨t,c,p,h⟩ ⟨s,d,q,k⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

namespace Pattern
variable (I : Pattern V)

def S (p : V → Plane) := cost I.connected p I.marks
def B (p : V → Plane) := marked (distances I.connected p) I.marks
def bad (p : V → Plane) := I.S p < ratio * I.B p

theorem contS : Continuous I.S := I.connected.steiner_continuous I.marks I.ne
theorem contB : Continuous I.B := I.connected.marked_continuous I.marks I.ne

theorem diameter (p : V → Plane) {i j : V} (hi : i ∈ I.marks) (hj : j ∈ I.marks) :
    distances I.connected p i j ≤ I.S p := by
  let := I.connected.metric p
  obtain ⟨Q,hQ,N⟩ := I.connected.attained p _ I.ne
  exact N.diameter _ (hQ (mem_image_of_mem _ hi)) _ (hQ (mem_image_of_mem _ hj))

theorem nonneg (p : V → Plane) : 0 ≤ I.S p := by
  obtain ⟨Q,_,N⟩ := I.connected.attained p _ I.ne
  exact N.nonneg (I.connected.weight p).nn

theorem diam_bound (p : V → Plane) :
    I.B p ≤ I.S p * ((I.marks.card : ℝ)-1) :=
  span_diameter I.ne (I.connected.dist_weights p).bottle_nn fun _ hi _ hj _ =>
    ((I.connected.dist_weights p).bottle_le _ _).trans (I.diameter p hi hj)

theorem positive {p : V → Plane} (bad : I.bad p) : 0 < I.S p := by
  apply lt_of_le_of_ne (I.nonneg p)
  intro h
  have he := I.diam_bound p
  unfold Pattern.bad at bad
  rw [← h,zero_mul] at he
  exact (not_le_of_gt bad) ((mul_nonpos_of_nonneg_of_nonpos ratio_pos.le he).trans (I.nonneg p))

theorem three {p : V → Plane} (bad : I.bad p) : 3 ≤ I.marks.card := by
  by_contra! h
  have h2 : (I.marks.card : ℝ) ≤ 2 := by exact_mod_cast (show I.marks.card ≤ 2 by omega)
  have he : I.B p ≤ I.S p :=
    (I.diam_bound p).trans (mul_le_of_le_one_right (I.nonneg p) (by linarith))
  exact (not_le_of_gt bad) ((mul_le_mul_of_nonneg_left he ratio_pos.le).trans
    (mul_le_of_le_one_left (I.nonneg p) ratio_le_one))

def remark (P : Finset V) (hp : P.Nonempty) : Pattern V :=
  ⟨I.faces,I.connected,P,hp⟩

end Pattern

structure Family (V : Type*) [DecidableEq V] [Fintype V] where
  allowed : Finset (Face V) → Set (V → Plane)
  closed : ∀ T, IsClosed (allowed T)
  scale : ∀ T p, p ∈ allowed T → ∀ a : ℝ, 0 < a → a • p ∈ allowed T

namespace Family
variable (D : Family V)

/-- A bound only on the offending part of the normalized parameter set. -/
def bounded : Prop :=
  ∃ R : ℝ, ∀ I : Pattern V, ∀ p ∈ D.allowed I.faces, I.bad p → I.S p ≤ 1 → ‖p‖ ≤ R

def fails : Prop := ∃ I : Pattern V, ∃ p ∈ D.allowed I.faces, I.bad p

structure Maximum (I : Pattern V) (p : V → Plane) : Prop where
  ok : p ∈ D.allowed I.faces
  norm : I.S p = 1
  violates : I.bad p
  best : ∀ J : Pattern V, ∀ q ∈ D.allowed J.faces, J.S q ≤ 1 →
    J.B q ≤ I.B p ∧ (J.B q = I.B p → I.marks.card ≤ J.marks.card ∧
      (J.marks.card = I.marks.card → energy q ≤ energy p))

theorem normalized (fail : D.fails) :
    ∃ I : Pattern V, ∃ p ∈ D.allowed I.faces, I.S p = 1 ∧ 1 < ratio * I.B p := by
  obtain ⟨I,p,ok,h⟩ := fail
  have hp := I.positive h
  have ha := inv_pos.mpr hp
  refine ⟨I,_,D.scale _ _ ok _ ha,?_,?_⟩
  · rw [Pattern.S,I.connected.scale_cost ha p I.ne]
    exact inv_mul_cancel₀ hp.ne'
  · rw [Pattern.B,I.connected.scale_marked ha p I.ne,inv_mul_eq_div,← mul_div_assoc,
      lt_div_iff₀ hp,one_mul]
    exact h

theorem maximum (bound : D.bounded) (fail : D.fails) :
    ∃ I : Pattern V, ∃ p, D.Maximum I p := by
  obtain ⟨R,hR⟩ := bound
  let K := fun I : Pattern V => closedBall (0 : V → Plane) R ∩
    (D.allowed I.faces ∩ {p | I.S p ≤ 1})
  have hc : ∀ I, IsCompact (K I) := fun I =>
    (isCompact_closedBall _ _).inter_right
      ((D.closed _).inter (isClosed_le I.contS continuous_const))
  have inK (I : Pattern V) (p : V → Plane) (ok : p ∈ D.allowed I.faces)
      (bad : I.bad p) (hs : I.S p ≤ 1) : p ∈ K I :=
    ⟨mem_closedBall.mpr (by rw [dist_zero_right];exact hR I p ok bad hs),ok,hs⟩
  obtain ⟨J,q,ok,eq,hf⟩ := D.normalized fail
  have h0 := inK J q ok (eq.symm ▸ hf : J.S q < ratio * J.B q) eq.le
  have hE : Continuous (energy (X := V)) :=
    continuous_finsetSum _ (fun j _ => (continuous_apply j).norm.pow 2)
  obtain ⟨I,p,⟨_,hi,hs⟩,hm⟩ := finite_priorities K Pattern.B (fun i => i.marks.card)
    energy hc Pattern.contB hE ⟨J,q,h0⟩
  change I.S p ≤ 1 at hs
  have h1 := hf.trans_le (mul_le_mul_of_nonneg_left (hm J q h0).1 ratio_pos.le)
  have best : ∀ J : Pattern V, ∀ q ∈ D.allowed J.faces, J.S q ≤ 1 →
      J.B q ≤ I.B p ∧ (J.B q = I.B p → I.marks.card ≤ J.marks.card ∧
      (J.marks.card = I.marks.card → energy q ≤ energy p)) := by
    intro L z hL hz
    rcases lt_or_ge (L.B z) (I.B p) with hl|hl
    · exact ⟨hl.le,fun he => (hl.ne he).elim⟩
    exact hm _ _ (inK _ _ hL (hz.trans_lt
      (h1.trans_le (mul_le_mul_of_nonneg_left hl ratio_pos.le))) hz)
  have hb : I.bad p := hs.trans_lt h1
  refine ⟨I,p,hi,le_antisymm hs ?_,hb,best⟩
  have hp := I.positive hb
  have ha := inv_pos.mpr hp
  have hx : I.S ((I.S p)⁻¹ • p) = 1 := by
    rw [Pattern.S,I.connected.scale_cost ha p I.ne]
    exact inv_mul_cancel₀ hp.ne'
  have he := (best _ _ (D.scale _ _ hi _ ha) hx.le).1
  rw [Pattern.B,I.connected.scale_marked ha p I.ne,inv_mul_eq_div,div_le_iff₀ hp] at he
  change I.B p ≤ I.B p * I.S p at he
  have pos : 0 < I.B p := pos_of_mul_pos_right (zero_lt_one.trans h1) ratio_pos.le
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact he) pos

end Family
end GilbertPollak.Surface
end

/-!
## Structural consequences of the marked maximum

A junction at an extra label would allow an extra mark. A split at a
mark would yield a maximizing configuration with fewer marks.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p : V → Plane} {D : Family V} {I : Pattern V}

def Separated (C : Complex T) (p : V → Plane) : Prop :=
  ∀ i j, i ≠ j → 0 < distances C p i j

theorem Pattern.cost_pos (J : Pattern V) (sep : Separated J.connected p)
    (h : 2 ≤ J.marks.card) : 0 < J.S p := by
  obtain ⟨x,hx⟩ := J.ne
  obtain ⟨y,hy,hyx⟩ := exists_mem_ne h x
  exact (sep _ _ hyx).trans_le (J.diameter p hy hx)

namespace Family.Maximum
variable (H : D.Maximum I p)
include H

theorem large : 1 < ratio * I.B p := by
  rw [← H.norm]
  exact H.violates

theorem price_pos : 0 < I.B p :=
  pos_of_mul_pos_right (zero_lt_one.trans H.large) ratio_pos.le

theorem scaled (J : Pattern V) {q : V → Plane} (ok : q ∈ D.allowed J.faces)
    (hq : 0 < J.S q) :
    J.B q ≤ I.B p * J.S q ∧ (J.B q = I.B p * J.S q → I.marks.card ≤ J.marks.card) := by
  have ha := inv_pos.mpr hq
  have hs : J.S ((J.S q)⁻¹ • q) = 1 := by
    rw [Pattern.S,J.connected.scale_cost ha q J.ne]
    exact inv_mul_cancel₀ hq.ne'
  have h := H.best J _ (D.scale _ _ ok _ ha) hs.le
  have hb : J.B ((J.S q)⁻¹ • q) = J.B q / J.S q := by
    rw [Pattern.B,J.connected.scale_marked ha q J.ne,inv_mul_eq_div]
    rfl
  rw [hb] at h
  exact ⟨(div_le_iff₀ hq).mp h.1,fun e => (h.2 ((div_eq_iff hq.ne').mpr e)).1⟩

theorem small_marks {A : Finset V} (ha : A.Nonempty) (lt : A.card < I.marks.card)
    (h : 2 ≤ A.card) (sep : Separated I.connected p) :
    marked (distances I.connected p) A < I.B p * cost I.connected p A := by
  let J := I.remark A ha
  have hs : 0 < J.S p := J.cost_pos sep h
  have m := H.scaled J H.ok hs
  exact lt_of_le_of_ne m.1 fun e => (not_le_of_gt lt) (m.2 e)

theorem no_split (sep : Separated I.connected p) {A B : Finset V} {z : V}
    (ha : z ∈ A) (hb : z ∈ B) (cover : A ∪ B = I.marks)
    (sa : 2 ≤ A.card) (sb : 2 ≤ B.card)
    (la : A.card < I.marks.card) (lb : B.card < I.marks.card) :
    I.S p < cost I.connected p A + cost I.connected p B := by
  have h := span_join (I.connected.dist_weights p).bottle_nn ha hb
  rw [cover] at h
  have hs := add_lt_add (H.small_marks ⟨z,ha⟩ la sa sep) (H.small_marks ⟨z,hb⟩ lb sb sep)
  rw [← mul_add] at hs
  rw [H.norm]
  exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact h.trans_lt hs) H.price_pos.le

theorem extra_label (sep : Separated I.connected p) {i : V} (hi : i ∉ I.marks) :
    1 < cost I.connected p (insert i I.marks) := by
  by_contra! h
  let J := I.remark _ (insert_nonempty i I.marks)
  have he : J.B p ≤ I.B p := (H.best J p H.ok h).1
  let W := I.connected.dist_weights p
  exact (not_le_of_gt (W.ultra.strict_insert (W.strict sep) hi I.ne)) he

/-- No minimum network realizing the optimum can visit an unmarked vertex. -/
theorem avoids (sep : Separated I.connected p)
    {Q : Finset (Point I.faces)} (hQ : I.marks.image (vertex I.connected) ⊆ Q)
    (N : Net (intrinsic p) Q (I.S p)) {i : V} (hi : i ∉ I.marks) :
    vertex I.connected i ∉ Q := by
  intro hiQ
  have sub : (insert i I.marks).image (vertex I.connected) ⊆ Q := by
    rw [image_insert]
    exact insert_subset hiQ hQ
  apply (not_le_of_gt (H.extra_label sep hi))
  exact (N.steiner_le (I.connected.weight p).nn sub).trans_eq H.norm

end Family.Maximum

/-- The bound on offending developments follows from one anchored label
and a uniform bound on geodesic distances. Every label need only be
within one network length of a marked label. -/
theorem Family.bounded_of_arcs
    (anchor : ∀ I : Pattern V, ∀ p ∈ D.allowed I.faces, ∃ i, p i = 0)
    (arcs : ∀ I : Pattern V, ∀ p ∈ D.allowed I.faces, I.bad p →
      ∀ i, ∃ j ∈ I.marks, distances I.connected p i j ≤ I.S p) :
    D.bounded := by
  refine ⟨3,?_⟩
  intro I p ok bad hn
  obtain ⟨i,hi⟩ := anchor I p ok
  obtain ⟨j,hj,hij⟩ := arcs I p ok bad i
  rw [← dist_zero_right,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 3)]
  intro k
  obtain ⟨l,hl,hkl⟩ := arcs I p ok bad k
  change dist (p k) 0 ≤ 3
  rw [← hi]
  have h1 := (I.connected.develop p k l).trans (hkl.trans hn)
  have h2 := (I.connected.develop p l j).trans ((I.diameter p hl hj).trans hn)
  have h3 := (I.connected.develop p i j).trans (hij.trans hn)
  rw [dist_comm (p i)] at h3
  linarith only [h1,h2,h3,dist_triangle (p k) (p l) (p i),
    dist_triangle (p l) (p j) (p i)]

end GilbertPollak.Surface
end

/-!
## A local estimate on one face suffices for the intrinsic distance
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical

/-- A two-sided local estimate on an interval, including one-sided
neighborhoods at the endpoints. -/
theorem along_interval (g : ℝ → ℝ) (r : ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ᶠ s in 𝓝[Set.Icc (0:ℝ) 1] t,
      |g s - g t| ≤ |s-t| * r) : g 1 - g 0 ≤ r := by
  let I := Set.Icc (0:ℝ) 1
  have hc : ContinuousOn g I := by
    intro t ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh : Continuous (fun s : ℝ => |s-t| * r) :=
      (continuous_id.sub continuous_const).abs.mul continuous_const
    have he := hh.continuousWithinAt (s := I) (x := t)
    simp only [ContinuousWithinAt,sub_self,abs_zero,zero_mul] at he
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
    simpa only [Real.dist_eq] using h t ht
  apply le_of_forall_gt_imp_ge_of_dense
  intro u hu
  let f := fun t => g t - t * u
  have hf : ContinuousOn f I := hc.sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hf
  have hz : t = 0 := by
    by_contra ht0
    have hp := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have sub : 𝓝[<] t ≤ 𝓝[I] t := by
      apply nhdsWithin_le_iff.mpr
      exact ((eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds |>.and
        (show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin)).mono
        fun s hs => ⟨hs.1.le,hs.2.le.trans ht.2⟩
    have hlt : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    have hin : ∀ᶠ s in 𝓝[I] t, s ∈ I := self_mem_nhdsWithin
    obtain ⟨s,hs,hsI,he⟩ := (hlt.and ((hin.and (h t ht)).filter_mono sub)).exists
    have hf' : f s ≤ f t := hm hsI
    rw [abs_of_neg (sub_neg.mpr hs)] at he
    unfold f at hf'
    linarith only [hf',(abs_le.mp he).1,mul_pos (sub_pos.mpr hs) (sub_pos.mpr hu)]
  have he : f 1 ≤ f 0 := hz ▸ (show f 1 ≤ f t from hm (Set.right_mem_Icc.mpr (by norm_num)))
  simp [f] at he
  linarith

namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p : V → Plane} {x y : Point T}

/-- A local estimate on the developed positions works in every face. -/
theorem Complex.local_control (C : Complex T) (p : V → Plane) (g : Point T → ℝ)
    (h : ∀ x : Point T, ∃ ε > 0, ∀ y, intrinsic p x y < ε →
      |g y - g x| ≤ dist (dev p x.val) (dev p y.val)) :
    ∀ x y, g y - g x ≤ intrinsic p x y := by
  have step {t : Face V} (ht : t ∈ T) (x y : Point T) (hx : InFace t x.val)
      (hy : InFace t y.val) : g y - g x ≤ dist (dev p x.val) (dev p y.val) := by
    obtain ⟨u,v,hu,hv,huv,ex⟩ := hx
    obtain ⟨r,s,hr,hs,hrs,ey⟩ := hy
    let m := fun a b z : ℝ => (1-z)*a+z*b
    let z := fun w : ℝ => blend t (m u r w) (m v s w)
    have hz (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) : InFace t (z w) := by
      refine ⟨_,_,?_,?_,?_,rfl⟩
      all_goals unfold m
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) hu) (mul_nonneg hw.1 hr)
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) hv) (mul_nonneg hw.1 hs)
      · linarith only [mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr hw.2),
          mul_le_mul_of_nonneg_left hrs hw.1]
    let k := fun w : ℝ => if hw : w ∈ Set.Icc (0:ℝ) 1 then
      (⟨z w,t,ht,hz w hw⟩ : Point T) else x
    have ke (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) : (k w).val = z w := by simp only [k,dite_eq_left hw]
    have kf (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) : InFace t (k w).val :=
      (ke w hw).symm ▸ hz w hw
    have k0 : k 0 = x := Subtype.ext (by rw [ke _ (by simp),ex]; simp [z,m])
    have k1 : k 1 = y := Subtype.ext (by rw [ke _ (by simp),ey]; simp [z,m])
    let R := dist (dev p x.val) (dev p y.val)
    have hd (w b : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
        dist (dev p (k w).val) (dev p (k b).val) = |b-w| * R := by
      have hh : dev p (k w).val - dev p (k b).val =
          (b-w) • (dev p x.val - dev p y.val) := by
        rw [ke _ hw,ke _ hb,ex,ey]
        simp only [z,m,dev_blend]
        module
      rw [dist_eq_norm,hh,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
    have he : g (k 1) - g (k 0) ≤ R := by
      apply along_interval (fun w => g (k w))
      intro w hw
      obtain ⟨ε,hε,limit⟩ := h (k w)
      have tree : Continuous (fun b : ℝ => |b-w| * R) :=
        (continuous_id.sub continuous_const).abs.mul continuous_const
      have near := (tree.tendsto w).eventually (eventually_lt_nhds (b := ε)
        (by simpa using hε : |w-w| * R < ε))
      filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b hb hb'
      rw [← hd w b hw hb']
      apply limit
      have q := (direct p t ht (x := k w) (y := k b) (kf _ hw) (kf _ hb')).cost
      rw [hd w b hw hb'] at q
      exact q.trans_lt hb
    rwa [k1,k0] at he
  intro x y
  apply C.lower
  intro l hl
  induction hl with
  | stay => simp
  | @step a b _ _ t ht ha hb _ ih => linarith only [step ht a b ha hb,ih]

end Surface
end GilbertPollak
end

/-!
## Lifting lattice weights to different sheets

When two labels have the same developed site, each keeps the weight
from that site only in its own open intrinsic ball. The boundary of
each ball lies in the zero set of the hat. This avoids any assumption
of injectivity of the development.
-/
noncomputable section
namespace GilbertPollak
open Finset Grid
open scoped Classical

private theorem tent_zero {x y : ℝ} (h : 1 ≤ x^2+x*y+y^2) : tent x y = 0 := by
  unfold tent
  apply max_eq_left
  rw [sub_nonpos]
  by_contra! h'
  obtain ⟨hx,hy,hz⟩ := show |x| < 1 ∧ |y| < 1 ∧ |x+y| < 1 from
    by simpa [max_lt_iff] using h'
  have sq {t : ℝ} (ht : |t| < 1) : t^2 < 1 := by
    obtain ⟨l,r⟩ := abs_lt.mp ht
    nlinarith
  have ha : x*y < 0 := by linarith only [sq hz,h]
  have hb : 0 < x*(x+y) := by linarith only [sq hy,h]
  have hc : 0 < y*(x+y) := by linarith only [sq hx,h]
  nlinarith only [mul_pos hb hc,mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (x+y))]

theorem GridFrame.outside {a : ℝ} (G : GridFrame a) {p q : Plane} {s : Site}
    (hu : G.u p = s.1) (hv : G.v p = s.2) (h : a ≤ dist p q) :
    hat (G.u q) (G.v q) s = 0 := by
  apply tent_zero
  have he := G.metric q p
  rw [hu,hv,dist_comm] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.pos)
  rw [mul_one,← he]
  exact pow_le_pow_left₀ G.pos.le h 2

namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {a : ℝ}

/-- Geometric straightness criterion. A shortest path starting at a label
is straight in development unless it can be split at an intermediate label. -/
def Straight (C : Complex T) (p : V → Plane) : Prop :=
  ∀ i x, intrinsic p (vertex C i) x = dist (p i) (dev p x.val) ∨
    ∃ j, i ≠ j ∧ 0 < intrinsic p (vertex C j) x ∧
      intrinsic p (vertex C i) x = distances C p i j + intrinsic p (vertex C j) x

theorem Straight.active (H : Straight C p) (sep : Separated C p)
    {i j : V} (h : distances C p i j = bottle (distances C p) i j) :
    distances C p i j = dist (p i) (p j) := by
  rcases H i (vertex C j) with he|⟨k,hn,hp,hk⟩
  · simpa only [vertex, dev_atom] using! he
  · change 0 < distances C p k j at hp
    change distances C p i j = distances C p i k + distances C p k j at hk
    let W := C.dist_weights p
    have hu := h.le.trans ((W.ultra.tri i k j).trans
      (max_le_max (W.bottle_le _ _) (W.bottle_le _ _)))
    rw [hk] at hu
    exact (not_le_of_gt (max_lt (lt_add_of_pos_right _ hp)
      (lt_add_of_pos_left _ (sep i k hn))) hu).elim

structure Lift (C : Complex T) (p : V → Plane) (a : ℝ) where
  frame : GridFrame a
  s : V → Site
  hu : ∀ i, frame.u (p i) = (s i).1
  hv : ∀ i, frame.v (p i) = (s i).2
  straight : Straight C p
  sep : ∀ i j, i ≠ j → a ≤ distances C p i j

namespace Lift
variable (L : Lift C p a)

def h (x : Point T) (i : V) :=
  hat (L.frame.u (dev p x.val)) (L.frame.v (dev p x.val)) (L.s i)

def μ (x : Point T) (i : V) :=
  if intrinsic p (vertex C i) x < a then L.h x i else 0

theorem boundary {x : Point T} {i : V} (he : intrinsic p (vertex C i) x = a) :
    L.h x i = 0 := by
  apply L.frame.outside (L.hu i) (L.hv i)
  rcases L.straight i x with h|⟨j,hj,hpos,k⟩
  · exact (he.symm.trans h).le
  · linarith only [he,k,L.sep i j hj,hpos]

theorem same_site {i j : V} (hne : i ≠ j) (hs : L.s i = L.s j) :
    2*a ≤ distances C p i j := by
  have he := L.frame.metric (p i) (p j)
  rw [L.hu,L.hu,L.hv,L.hv,hs] at he
  norm_num at he
  rcases L.straight i (vertex C j) with h|⟨k,hn,hp,hk⟩
  · have hh : distances C p i j = 0 := by
      simpa only [vertex,dev_atom,he,dist_self] using! h
    linarith only [L.sep _ _ hne,L.frame.pos,hh]
  · have hkj : k ≠ j := by
      rintro rfl
      rw [(C.weight p).self] at hp
      exact lt_irrefl _ hp
    change distances C p i j = distances C p i k + distances C p k j at hk
    linarith only [hk,L.sep i k hn,L.sep k j hkj]

theorem injective (x : Point T) {i j : V}
    (hi : intrinsic p (vertex C i) x < a) (hj : intrinsic p (vertex C j) x < a)
    (hs : L.s i = L.s j) : i = j := by
  by_contra hne
  have h := C.triangle p (vertex C i) x (vertex C j)
  rw [(C.weight p).swap x] at h
  have h' := (L.same_site hne hs).trans h
  linarith

theorem at_vertex (i j : V) : L.μ (vertex C i) j = if j = i then 1 else 0 := by
  unfold μ
  by_cases e : j = i
  · subst j
    rw [(C.weight p).self,ite_eq_left L.frame.pos]
    simp only [h,vertex,dev_atom,L.hu,L.hv,hat_at,ite_true]
  · exact (ite_eq_right (not_lt.mpr (L.sep j i e))).trans (ite_eq_right e).symm

end Lift
end Surface
end GilbertPollak
end

noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology Grid
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {a : ℝ}

theorem Complex.near_sets (C : Complex T) (p : V → Plane) (a : ℝ) (x : Point T) :
    ∃ ε > 0, ∀ y, intrinsic p x y < ε →
      ∀ i, (intrinsic p (vertex C i) x < a → intrinsic p (vertex C i) y < a) ∧
        (intrinsic p (vertex C i) y < a → intrinsic p (vertex C i) x ≤ a) := by
  let d := fun i z => intrinsic p (vertex C i) z
  have good : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, d i x ≠ a → ε < |d i x - a| := by
    apply eventually_all.mpr
    intro i
    by_cases h : d i x = a
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (eventually_lt_nhds (abs_pos.mpr (sub_ne_zero.mpr h))).mono fun _ he _ => he
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,h⟩ := (ht.and (good.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε,hε,?_⟩
  intro y hy i
  have hxy : d i y ≤ d i x + intrinsic p x y := C.triangle p _ _ _
  have hyx : d i x ≤ d i y + intrinsic p x y := by
    rw [(C.weight p).swap x y]; exact C.triangle p _ _ _
  change (d i x < a → d i y < a) ∧ (d i y < a → d i x ≤ a)
  constructor
  · intro hx
    have hh := h i hx.ne
    rw [abs_of_neg (sub_neg.mpr hx)] at hh
    linarith
  · intro hiy
    by_contra! hix
    have hh := h i hix.ne'
    rw [abs_of_pos (sub_pos.mpr hix)] at hh
    linarith

namespace Lift
variable (L : Lift C p a)

theorem local_mass (x : Point T) (U : Finset V) :
    ∃ ε > 0, ∀ y, intrinsic p x y < ε →
      |ratio * a * mass (L.μ y) U - ratio * a * mass (L.μ x) U| ≤
        dist (dev p x.val) (dev p y.val) := by
  obtain ⟨ε,hε,he⟩ := C.near_sets p a x
  refine ⟨ε,hε,?_⟩
  intro y hy
  let S := U.filter (fun i => intrinsic p (vertex C i) y < a)
  have inj : Set.InjOn L.s S :=
    fun _ hi _ hj => L.injective y (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have show_mass (z : Point T)
      (inside : ∀ i, intrinsic p (vertex C i) z < a → intrinsic p (vertex C i) y < a)
      (border : ∀ i, intrinsic p (vertex C i) y < a → intrinsic p (vertex C i) z ≤ a) :
      mass (L.μ z) U =
        weight (S.image L.s) (L.frame.u (dev p z.val)) (L.frame.v (dev p z.val)) := by
    rw [weight,sum_image inj]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : intrinsic p (vertex C i) z < a
    · rw [μ,ite_eq_left h,ite_eq_left (inside i h)]
      rfl
    rw [μ,ite_eq_right h]
    split
    · rename_i hiy
      exact (L.boundary (le_antisymm (border i hiy) (le_of_not_gt h))).symm
    · rfl
  rw [show_mass x (fun i => (he y hy i).1) (fun i => (he y hy i).2),
    show_mass y (fun _ h => h) (fun _ h => h.le)]
  have l := L.frame.control (S.image L.s) (dev p x.val) (dev p y.val)
  have r := L.frame.control (S.image L.s) (dev p y.val) (dev p x.val)
  rw [dist_comm] at r
  exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩

theorem control (x y : Point T) (U : Finset V) :
    ratio * a * (mass (L.μ y) U - mass (L.μ x) U) ≤ intrinsic p x y := by
  rw [mul_sub]
  exact C.local_control p (fun z => ratio * a * mass (L.μ z) U) (fun z => L.local_mass z U) x y

include L in
theorem lower (P : Finset V) (hp : P.Nonempty) :
    ratio * a * ((P.card : ℝ)-1) ≤ cost C p P := by
  have hn : 0 ≤ ratio * a := mul_nonneg ratio_pos.le L.frame.pos.le
  obtain ⟨i,hi⟩ := hp
  apply le_steiner ((show P.Nonempty from ⟨i,hi⟩).image _)
  intro Q l incl N
  have root := N.rooted (C.weight p).swap (incl (mem_image_of_mem _ hi))
  obtain ⟨f,hf,_,hl⟩ := root.gain hn L.μ L.control
  have hr : ∑ j, L.μ (vertex C i) j = 1 := by simp [L.at_vertex]
  rw [hr] at hl
  have hsum : (P.card : ℝ) ≤ ∑ j, f j := by
    calc
      _ = ∑ j : V, (if j ∈ P then 1 else 0 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun j _ => by
        by_cases hj : j ∈ P
        · rw [ite_eq_left hj]
          simpa [L.at_vertex] using hf (vertex C j) (incl (mem_image_of_mem _ hj)) j
        · rw [ite_eq_right hj]
          simpa [L.at_vertex,show j ≠ i by rintro rfl; contradiction] using
            hf (vertex C i) (incl (mem_image_of_mem _ hi)) j
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hsum 1) hn) hl

include L in
theorem all_marks (conn : ∀ i j, bottle (distances C p) i j ≤ a) :
    AllMarks (intrinsic p) (vertex C) := by
  intro P hp
  have hm := span_diameter hp (C.dist_weights p).bottle_nn (fun x _ y _ _ => conn x y)
  apply (mul_le_mul_of_nonneg_left hm ratio_pos.le).trans
  rw [← mul_assoc]
  exact L.lower _ hp

end Lift
end GilbertPollak.Surface
end

/-!
## Saturation of the abstract boundary triangulation

No geometric retriangulation is required. The argument first forces all
the pairs in a combinatorial completion to be active. It then uses the
developed lattice with weights restricted to the appropriate sheet.
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {d : V → V → ℝ}

theorem Weights.separated_of_active (W : Weights d) {a : ℝ}
    (h : ∀ i j, i ≠ j → d i j = bottle d i j → d i j = a)
    (i j : V) (hne : i ≠ j) : a ≤ d i j := by
  have hj : j ∈ univ.erase i := by simp [hne.symm]
  obtain ⟨k,hk,hmin⟩ := exists_min_image (univ.erase i) (d i) ⟨j,hj⟩
  have he : d i k = bottle d i k := by
    refine le_antisymm (W.cut (S := {i}) (by simp) (by simpa using ne_of_mem_erase hk) ?_)
      (W.bottle_le i k)
    intro x hx y hy
    rw [mem_singleton.mp hx]
    exact hmin y (by simpa using hy)
  exact (h i k (ne_of_mem_erase hk).symm he).symm.le.trans (hmin _ hj)

namespace Surface

/-- Linear variations at a normalized maximum, in a fixed presentation. -/
def Motions (D : Family V) (I : Pattern V) (p : V → Plane) : Prop :=
  ∃ U : Submodule ℝ (V → Plane),
    2 * Fintype.card V - 4 ≤ Module.finrank ℝ U ∧
    ∀ w ∈ U, ∀ᶠ t in 𝓝 (0:ℝ),
      p + t • w ∈ D.allowed I.faces ∧ I.S (p + t • w) ≤ 1

variable {D : Family V} {I : Pattern V} {p : V → Plane}

theorem Family.Maximum.variations (H : D.Maximum I p)
    (sep : Separated I.connected p) (geo : Straight I.connected p)
    (moves : Motions D I p) {E : Type*} (G : ActiveGraph (distances I.connected p) E) :
    ∃ U : Submodule ℝ (V → Plane), 2 * Fintype.card V - 4 ≤ Module.finrank ℝ U ∧
      Nonempty (ExtremalFamily (distances I.connected p) I.marks G U) := by
  obtain ⟨U,hu,h⟩ := moves
  let d := fun (w : U) (t : ℝ) => distances I.connected (p + t • w.val)
  refine ⟨U,hu,⟨⟨I.connected.dist_weights p,p,U.subtype,U.subtype_injective,d,
    fun _ => Eventually.of_forall (fun _ => I.connected.dist_weights _),?_,?_,?_,?_⟩⟩⟩
  · intro w x y
    have hc : Continuous (fun t : ℝ => p + t • w.val) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hh := (I.connected.continuous (vertex I.connected x) (vertex I.connected y)).comp hc
    simpa [d,distances] using! hh.tendsto (0 : ℝ)
  · intro e
    rw [← dist_eq_norm,ActiveGraph.len,geo.active sep (G.active e)]
  · intro w
    exact Eventually.of_forall fun t e => by
      rw [← dist_eq_norm]
      exact I.connected.develop _ _ _
  · intro w
    apply (h w w.property).mono
    intro t ht
    have hm := H.best I _ ht.1 ht.2
    exact ⟨hm.1,fun e => (hm.2 e).2 rfl⟩

theorem Family.Maximum.saturate (H : D.Maximum I p)
    (sep : Separated I.connected p) (geo : Straight I.connected p)
    (moves : Motions D I p) (B : BoundaryOrder (distances I.connected p)) :
    ∃ a : ℝ, Nonempty (Lift I.connected p a) ∧
      ∀ i j, bottle (distances I.connected p) i j ≤ a := by
  have hn : 3 ≤ Fintype.card V := (I.three H.violates).trans (card_le_univ I.marks)
  let d := distances I.connected p
  let W := I.connected.dist_weights p
  obtain ⟨E,he,h⟩ := B.cover W (by omega)
  let S := E.filter (fun z => z.1 ≠ z.2 ∧ d z.1 z.2 = bottle d z.1 z.2)
  let G : ActiveGraph d ↥S := {
    src := fun z => z.val.1
    dst := fun z => z.val.2
    positive := fun z => sep _ _ (mem_filter.mp z.property).2.1
    active := fun z => (mem_filter.mp z.property).2.2
    covers := by
      intro i j ne e
      rcases h i j ne e with hi|hj
      · exact ⟨⟨(i,j),mem_filter.mpr ⟨hi,ne,e⟩⟩,Or.inl ⟨rfl,rfl⟩⟩
      · have e' : d j i = bottle d j i := by
          change distances I.connected p j i = bottle (distances I.connected p) j i
          rw [W.swap j i,W.ultra.swap j i]
          exact e
        exact ⟨⟨(j,i),mem_filter.mpr ⟨hj,ne.symm,e'⟩⟩,Or.inr ⟨rfl,rfl⟩⟩ }
  obtain ⟨U,hu,⟨F⟩⟩ := H.variations sep geo moves G
  have hcount := F.dimension I.ne
  have hc := he.count
  have hsub : S ⊆ E := filter_subset _ _
  have hs := card_le_card hsub
  have hcard := Fintype.card_coe S
  let : Nonempty ↥S := (card_pos.mp (by omega : 0 < S.card)).to_subtype
  obtain ⟨heq,a,ha,hl⟩ := F.saturation I.ne hu (by omega)
  have heS : S = E := eq_of_subset_of_card_le hsub (by omega)
  have hact : ∀ i j, i ≠ j → d i j = bottle d i j → d i j = a := by
    intro i j ne e
    obtain ⟨z,hz⟩ := G.covers i j ne e
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hl z
    · exact (W.swap _ _).trans (hl z)
  have old : ∀ z ∈ E, induced p z.1 z.2 = a := by
    intro z hz
    have hzs : z ∈ S := heS.symm ▸ hz
    exact (geo.active sep (mem_filter.mp hzs).2.2).symm.trans (hl ⟨z,hzs⟩)
  obtain ⟨grid,hgrid⟩ := he.frame ha p old (by omega)
  have sites : ∀ i, grid.site (p i) := by
    intro i
    obtain ⟨j,hj,rfl⟩ := B.covers i
    exact hgrid j (by omega) (by omega)
  choose u v hx hy using sites
  exact ⟨a,⟨⟨grid,fun i => (u i,v i),hx,hy,geo,W.separated_of_active hact⟩⟩,
    G.bottle_bound W ha hl⟩

theorem Family.Maximum.impossible (H : D.Maximum I p)
    (sep : Separated I.connected p) (geo : Straight I.connected p)
    (moves : Motions D I p) (B : BoundaryOrder (distances I.connected p)) : False := by
  obtain ⟨a,⟨L⟩,h⟩ := H.saturate sep geo moves B
  exact (not_le_of_gt H.violates) (L.all_marks h _ I.ne)

end Surface
end GilbertPollak
end
