module

public import GilbertPollak.Motions

@[expose] public section

/-!
## A global equilateral chart on the triangular lattice

Use the usual piecewise linear hat functions at lattice sites. Any finite
selection of hats is affine on each closed triangle. The proof includes
the seams and lattice vertices.
-/
noncomputable section
namespace GilbertPollak.Grid
open Finset Filter Topology
open scoped Classical

abbrev Site := ℤ × ℤ

def tent (u v : ℝ) : ℝ :=
  max 0 (1 - max |u| (max |v| |u+v|))

def hat (x y : ℝ) (s : Site) := tent (x - s.1) (y - s.2)
def weight (S : Finset Site) (x y : ℝ) := ∑ s ∈ S, hat x y s

theorem tent_flip (x y : ℝ) : tent (-x) (-y) = tent x y := by
  unfold tent
  rw [← neg_add,abs_neg,abs_neg,abs_neg]

theorem tent_face (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) (i j : ℤ) :
    tent (x-i) (y-j) =
      (if i = 0 ∧ j = 0 then 1-x-y else 0) +
      (if i = 1 ∧ j = 0 then x else 0) + (if i = 0 ∧ j = 1 then y else 0) := by
  by_cases a : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := a
    simp [tent,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy),
      max_eq_right (show y ≤ x+y by linarith),max_eq_right (show x ≤ x+y by linarith),
      max_eq_right (by linarith : 0 ≤ 1-(x+y))]
    ring
  by_cases b : i = 1 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := b
    have e : y ≤ 1-x := by linarith
    have f : |x - 1 + y| ≤ 1-x := abs_le.mpr ⟨by linarith, by linarith⟩
    norm_num [tent,abs_of_nonneg hy,abs_of_nonpos (show x-1 ≤ 0 by linarith)]
    rw [max_eq_left (max_le (by linarith) (by linarith)),max_eq_right (by linarith)]
    ring
  by_cases c : i = 0 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := c
    have f : |x + (y-1)| ≤ 1-y := abs_le.mpr ⟨by linarith, by linarith⟩
    norm_num [tent,abs_of_nonneg hx,abs_of_nonpos (show y-1 ≤ 0 by linarith)]
    rw [max_eq_left f,
      max_eq_right (by linarith : x ≤ 1 - y),max_eq_right (by linarith)]
    ring
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right c,zero_add,zero_add,tent]
  refine max_eq_left (sub_nonpos.mpr (le_of_not_gt ?_))
  intro he
  simp only [max_lt_iff, abs_lt] at he
  have hi : (-1:ℤ) < i := by exact_mod_cast (show (-1:ℝ) < i by linarith)
  have hj : (-1:ℤ) < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
  have hij : i + j < 2 := by exact_mod_cast (show (i:ℝ) + j < 2 by linarith)
  omega

def Up (m n : ℤ) (x y : ℝ) : Prop :=
  (m:ℝ) ≤ x ∧ (n:ℝ) ≤ y ∧ x+y ≤ m + (n:ℝ) + 1

theorem hat_up {x y : ℝ} {m n : ℤ} (h : Up m n x y) (s : Site) :
    hat x y s =
      (if s = (m,n) then 1-(x-m)-(y-n) else 0) +
      (if s = (m+1,n) then x-m else 0) + (if s = (m,n+1) then y-n else 0) := by
  rcases s with ⟨i,j⟩
  rcases h with ⟨a,b,c⟩
  have he := tent_face (x-m) (y-n) (by linarith) (by linarith)
    (by linarith) (i-m) (j-n)
  rw [Int.cast_sub,Int.cast_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at he
  simp only [hat,Prod.mk.injEq,sub_eq_iff_eq_add, zero_add, add_comm (1:ℤ)] at he ⊢
  exact he

def mask (S : Finset Site) (s : Site) : ℝ := if s ∈ S then 1 else 0

theorem weight_up {x y : ℝ} {m n : ℤ} (h : Up m n x y) (S : Finset Site) :
    weight S x y = mask S (m,n)*(1-(x-m)-(y-n)) +
       mask S (m+1,n)*(x-m) + mask S (m,n+1)*(y-n) := by
  unfold weight
  simp_rw [hat_up h]
  rw [sum_add_distrib,sum_add_distrib]
  simp [mask,ite_mul]

theorem control_up {x y X Y : ℝ} {m n : ℤ} (hp : Up m n x y) (hq : Up m n X Y)
    (S : Finset Site) :
    3 * (weight S X Y - weight S x y)^2 ≤
      4 * ((X-x)^2 + (X-x)*(Y-y) + (Y-y)^2) := by
  have he : weight S X Y - weight S x y =
      (mask S (m+1,n) - mask S (m,n)) * (X-x) +
      (mask S (m,n+1) - mask S (m,n)) * (Y-y) := by
    rw [weight_up hp,weight_up hq]
    ring
  rw [he]
  simpa only [mask,decide_eq_true_eq] using face_square (decide ((m,n) ∈ S))
    (decide ((m+1,n) ∈ S)) (decide ((m,n+1) ∈ S)) (X-x) (Y-y)

theorem weight_flip (S : Finset Site) (x y : ℝ) :
    weight (S.image Neg.neg) (-x) (-y) = weight S x y := by
  rw [weight,weight,sum_image (fun _ _ _ _ e => neg_injective e)]
  apply sum_congr rfl
  intro s _
  simp only [hat,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
  rw [show -x - -(s.1 : ℝ) = -(x - s.1) by ring, show -y - -(s.2 : ℝ) = -(y - s.2) by ring, tent_flip]

/-- All sufficiently nearby points lie together with the base point in
some closed grid triangle, including when the base lies on a seam. -/
theorem integer_sides (x : ℝ) :
    ∀ᶠ X in 𝓝 x, ∀ k : ℤ, ((k:ℝ) ≤ X → (k:ℝ) ≤ x) ∧ (X ≤ (k:ℝ) → x ≤ (k:ℝ)) := by
  have h1 := Int.lt_floor_add_one x
  have h2 := Int.ceil_lt_add_one x
  apply ((eventually_lt_nhds h1).and
    (eventually_gt_nhds (show (⌈x⌉:ℝ) - 1 < x by linarith))).mono
  rintro X ⟨u,v⟩ k
  constructor
  · intro h
    have hk : k < ⌊x⌋ + 1 := by exact_mod_cast (h.trans_lt u)
    exact Int.le_floor.mp (by omega)
  · intro h
    have hk : ⌈x⌉ - 1 < k := by exact_mod_cast (v.trans_le h)
    exact Int.ceil_le.mp (by omega)

theorem nearby (S : Finset Site) {x y : ℝ} {f g : Plane → ℝ} {p : Plane}
    (hf : Tendsto f (𝓝 p) (𝓝 x)) (hg : Tendsto g (𝓝 p) (𝓝 y)) :
    ∀ᶠ q in 𝓝 p, 3 * (weight S (f q) (g q) - weight S x y)^2 ≤
      4 * ((f q - x)^2 + (f q - x)*(g q - y) + (g q - y)^2) := by
  have hh := (hf.eventually (integer_sides x)).and
    ((hg.eventually (integer_sides y)).and ((hf.add hg).eventually (integer_sides (x+y))))
  apply hh.mono
  rintro q ⟨u,v,w⟩
  let m := ⌊f q⌋
  let n := ⌊g q⌋
  have a : (m:ℝ) ≤ f q := Int.floor_le _
  have b : (n:ℝ) ≤ g q := Int.floor_le _
  have c : f q < (m:ℝ)+1 := Int.lt_floor_add_one _
  have d : g q < (n:ℝ)+1 := Int.lt_floor_add_one _
  specialize w (m+n+1)
  push_cast at w
  by_cases e : f q + g q ≤ m + (n:ℝ) + 1
  · exact control_up (m := m) (n := n) ⟨(u m).1 a,(v n).1 b,w.2 e⟩ ⟨a,b,e⟩ S
  · have u' := (u (m+1)).2
    have v' := (v (n+1)).2
    push_cast at u' v'
    have h₁ : Up (-(m+1)) (-(n+1)) (-x) (-y) := by
      unfold Up; push_cast
      exact ⟨by linarith [u' c.le],by linarith [v' d.le],by linarith [w.1 (le_of_not_ge e)]⟩
    have h₂ : Up (-(m+1)) (-(n+1)) (-(f q)) (-(g q)) := by
      unfold Up; push_cast; constructor <;> [linarith; constructor <;> linarith]
    have h := control_up h₁ h₂ (S.image Neg.neg)
    rw [weight_flip,weight_flip] at h
    linarith only [h]

end GilbertPollak.Grid
end

/-! A class of arbitrarily large planar configurations with the sharp bound. -/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace

/-- A one-sided local comparison propagates down line segments.
Use a strictly larger slope and a maximum on the parameter interval. -/
theorem segment_comparison (f : Plane → ℝ) (hc : Continuous f)
    (localBound : ∀ p, ∀ᶠ q in 𝓝 p, f p - f q ≤ dist p q) (x y : Plane) :
    f y - f x ≤ dist x y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  let z := fun t : ℝ => x + t • (y-x)
  have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  let g := fun t => f (z t) - t * r
  have hg : Continuous g := (hc.comp hz).sub (continuous_id.mul continuous_const)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hg.continuousOn
  have h0 : t = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne ht.1 (Ne.symm hne)
    have h₁ := ((hz.tendsto t).eventually (localBound (z t))).and (eventually_gt_nhds hp)
    have h₂ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    obtain ⟨s,hs,hb,hs'⟩ := (h₂.and (h₁.filter_mono nhdsWithin_le_nhds)).exists
    have hst : g s ≤ g t := hm (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs'.le,hs.le.trans ht.2⟩)
    have he : dist (z t) (z s) = (t-s) * dist x y := by
      unfold z
      rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs),dist_comm x y,dist_eq_norm]
    unfold g at hst
    rw [he] at hb
    linarith only [hst,hb,mul_pos (sub_pos.mpr hs) (sub_pos.mpr hr)]
  have he : g 1 ≤ g 0 := h0 ▸ (show g 1 ≤ g t from hm (Set.right_mem_Icc.mpr (by norm_num)))
  simp [g,z] at he
  linarith

variable {V X : Type*} [Fintype V] [DecidableEq X] {d : X → X → ℝ} {S : Finset X}
    {r : X} {l c : ℝ}

/-- Variant of the label estimate for a subfamily of coordinates.
The total mass need not stay constant as the root moves. -/
theorem Rooted.gain (N : Rooted d r S l) (hc : 0 ≤ c)
    (μ : X → V → ℝ) (h : ∀ x y U, c * (mass (μ y) U - mass (μ x) U) ≤ d x y) :
    ∃ f : V → ℝ, (∀ x ∈ S, ∀ i, μ x i ≤ f i) ∧ (∀ i, μ r i ≤ f i) ∧ c * ((∑ i, f i) - ∑ i, μ r i) ≤ l := by
  induction N with
  | leaf a =>
    exact ⟨μ a,by simp,fun _ => le_rfl,by simp⟩
  | @stem a b S l _ ih =>
    obtain ⟨f,hf,hfr,cf⟩ := ih
    refine ⟨fun i => max (f i) (μ a i),fun x hx i => le_max_of_le_left (hf x hx i),
      fun _ => le_max_right _ _,?_⟩
    have hsub := h a b (univ.filter (fun i => μ a i < μ b i))
    have hbound : ∑ i, max (f i) (μ a i) ≤
        (∑ i, f i) + (∑ i, μ a i) - (∑ i, μ b i) +
        (mass (μ b) (univ.filter (fun i => μ a i < μ b i)) -
          mass (μ a) (univ.filter (fun i => μ a i < μ b i))) := by
      unfold mass
      rw [← sum_sub_distrib (s := univ.filter _),sum_filter,← sum_add_distrib,
        ← sum_sub_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      split <;> apply max_le <;> linarith [hfr i]
    linarith only [cf,hsub,mul_le_mul_of_nonneg_left hbound hc]
  | @fork z A B a b _ _ ia ib =>
    obtain ⟨f,hf,hfr,cf⟩ := ia
    obtain ⟨g,hg,hgr,cg⟩ := ib
    refine ⟨fun i => max (f i) (g i),?_,fun i => le_max_of_le_left (hfr i),?_⟩
    · intro x hx i
      rcases mem_union.mp hx with hx|hx
      · exact le_max_of_le_left (hf x hx i)
      · exact le_max_of_le_right (hg x hx i)
    · have hsum : ∑ i, max (f i) (g i) ≤ (∑ i, f i) + (∑ i, g i) - ∑ i, μ z i := by
        rw [← sum_add_distrib,← sum_sub_distrib]
        apply sum_le_sum
        intro i _
        exact max_le (by linarith [hgr i]) (by linarith [hfr i])
      linarith only [cf,cg,mul_le_mul_of_nonneg_left hsum hc]

end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset Filter Topology Grid
open scoped Classical RealInnerProductSpace

/-- Coordinates in a triangular grid of side a, in either orientation.
The metric identity includes all points of the plane. -/
structure GridFrame (a : ℝ) where
  pos : 0 < a
  u : Plane → ℝ
  v : Plane → ℝ
  cu : Continuous u
  cv : Continuous v
  metric : ∀ p q, dist p q ^ 2 = a^2 *
    ((u p - u q)^2 + (u p - u q)*(v p - v q) + (v p - v q)^2)

variable {a : ℝ}

theorem GridFrame.control (G : GridFrame a) (S : Finset Site) (p q : Plane) :
    ratio * a * (weight S (G.u q) (G.v q) - weight S (G.u p) (G.v p)) ≤ dist p q := by
  let f := fun x => ratio * a * weight S (G.u x) (G.v x)
  have hc : Continuous f := by
    refine continuous_const.mul (continuous_finsetSum _ (fun j _ => ?_))
    have hu := G.cu.sub (continuous_const (y := (j.1:ℝ)))
    have hv := G.cv.sub (continuous_const (y := (j.2:ℝ)))
    exact continuous_const.max (continuous_const.sub (hu.abs.max (hv.abs.max (hu.add hv).abs)))
  rw [mul_sub]
  apply segment_comparison f hc
  intro x
  apply (nearby S (G.cu.tendsto x) (G.cv.tendsto x)).mono
  intro y he
  apply le_of_sq_le_sq _ dist_nonneg
  unfold f
  rw [← mul_sub,mul_pow,mul_pow,ratio_sq,dist_comm x y,G.metric,
    ← neg_sub (weight S (G.u y) (G.v y)) (weight S (G.u x) (G.v x)), neg_sq]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg a)]

theorem Grid.hat_at (s t : Site) : hat s.1 s.2 t = if s = t then 1 else 0 := by
  rcases s with ⟨i,j⟩
  rcases t with ⟨k,l⟩
  have he := hat_up (x := (i:ℝ)) (y := (j:ℝ)) (m := i) (n := j)
    ⟨le_rfl,le_rfl,by linarith⟩ (k,l)
  simpa [eq_comm] using he

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sharp lower bound for arbitrary distinct sites of one triangular lattice.
The network may use arbitrary points of the plane and may leave the lattice. -/
theorem grid_lower (G : GridFrame a) (p : V → Plane) (i : V)
    (s : V → Site) (inj : Function.Injective s)
    (hu : ∀ j, G.u (p j) = (s j).1) (hv : ∀ j, G.v (p j) = (s j).2) :
    ratio * a * ((Fintype.card V : ℝ) - 1) ≤ S p := by
  let μ := fun x j => hat (G.u x) (G.v x) (s j)
  have val : ∀ j k, μ (p j) k = if j = k then 1 else 0 := by
    intro j k
    unfold μ
    simp only [hu,hv,hat_at,inj.eq_iff]
  have hmass (U : Finset V) (x : Plane) :
      mass (μ x) U = weight (U.image s) (G.u x) (G.v x) := by
    rw [weight, sum_image (fun _ _ _ _ e => inj e)]
    rfl
  have hc : 0 ≤ ratio * a := mul_nonneg ratio_pos.le G.pos.le
  have h : ∀ x y U, ratio * a * (mass (μ y) U - mass (μ x) U) ≤ dist x y :=
    fun x y U => by rw [hmass,hmass]; exact G.control _ _ _
  have hn : (terminals p).Nonempty := ⟨p i,mem_image_of_mem p (mem_univ i)⟩
  apply le_steiner hn
  intro Q l incl N
  have root := N.rooted dist_comm (incl (mem_image_of_mem p (mem_univ i)))
  obtain ⟨f,hf,_,hl⟩ := root.gain hc μ h
  have hr : ∑ j, μ (p i) j = 1 := by simp [val]
  rw [hr] at hl
  have hsum : (Fintype.card V : ℝ) ≤ ∑ j, f j := by
    calc
      _ = ∑ _j : V, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun j _ => by
        simpa [val] using hf (p j) (incl (mem_image_of_mem p (mem_univ j))) j
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hsum 1) hc) hl

/-- The full conjectured inequality for connected sets of lattice sites.
The condition on the bottleneck distances is exactly connectivity at
the threshold a. -/
theorem grid_bound (G : GridFrame a) (p : V → Plane) (i : V)
    (s : V → Site) (inj : Function.Injective s)
    (hu : ∀ j, G.u (p j) = (s j).1) (hv : ∀ j, G.v (p j) = (s j).2)
    (connected : ∀ x y, bottle (induced p) x y ≤ a) : Bound dist (terminals p) := by
  have hn := show (univ : Finset V).Nonempty from ⟨i,mem_univ _⟩
  have h := span_diameter hn (induced_weights p).bottle_nn (fun x _ y _ _ => connected x y)
  change marked (induced p) univ ≤ _ at h
  rw [marked_eq_M _ i,card_univ] at h
  apply (mul_le_mul_of_nonneg_left h ratio_pos.le).trans
  rw [← mul_assoc]
  exact grid_lower G p i s inj hu hv

end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset Grid
open scoped Classical RealInnerProductSpace

theorem decompose (u v w : Plane) (h : cross u v ≠ 0) :
    w = (cross w v / cross u v) • u + (cross u w / cross u v) • v := by
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;>
    simp [cross] <;> ring

theorem frame_exists {a : ℝ} (ha : 0 < a) (A B C : Plane)
    (ab : dist A B = a) (ac : dist A C = a) (bc : dist B C = a) :
    ∃ G : GridFrame a, G.u A = 0 ∧ G.v A = 0 ∧ G.u B = 1 ∧ G.v B = 0 ∧
      G.u C = 0 ∧ G.v C = 1 := by
  let b := B-A
  let c := C-A
  have hb : ‖b‖ = a := by rw [← ab,dist_comm,dist_eq_norm]
  have hc : ‖c‖ = a := by rw [← ac,dist_comm,dist_eq_norm]
  have hd : ‖b-c‖ = a := by unfold b c; rw [sub_sub_sub_cancel_right,← dist_eq_norm,bc]
  have hi : ⟪b,c⟫ = a^2 / 2 := by
    have e := norm_sub_sq_real b c
    rw [hb,hc,hd] at e
    linarith
  have hcr : cross b c ≠ 0 := by
    have h := cross_identity b c
    rw [hb,hc,hi] at h
    intro he
    rw [he] at h
    linarith only [h,pow_pos ha 4]
  let u := fun x => cross (x-A) c / cross b c
  let v := fun x => cross b (x-A) / cross b c
  have hu : Continuous u := by unfold u; simp only [cross,LinearMap.coe_mk,AddHom.coe_mk]; fun_prop
  have hv : Continuous v := by unfold v; exact ((cross b).continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)).div_const _
  have hs : ∀ x, x-A = (u x) • b + (v x) • c := fun x => decompose b c (x-A) hcr
  refine ⟨⟨ha,u,v,hu,hv,?_⟩,?_⟩
  · intro p q
    have he : p-q = (u p-u q) • b + (v p-v q) • c := by
      conv_lhs => rw [← sub_sub_sub_cancel_right p q A,hs p,hs q]
      rw [add_sub_add_comm,sub_smul,sub_smul]
    rw [dist_eq_norm,he,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
      sq_abs,sq_abs,hb,hc,hi]
    ring
  · have h0 : cross (0:Plane) c = 0 := by simp [cross]
    change u A = _ ∧ v A = _ ∧ u B = _ ∧ v B = _ ∧ u C = _ ∧ v C = _
    have hB : B-A = b := rfl
    have hC : C-A = c := rfl
    simp only [u,v,hB,hC,sub_self,h0,map_zero,cross_self,div_self hcr,zero_div,and_self]

/-- A second equilateral triangle on the same side of an edge has
the same apex. With distinct apices the second has coordinates (1,-1). -/
theorem other_apex {a : ℝ} (G : GridFrame a) {A B C D : Plane}
    (hA : G.u A = 0) (kA : G.v A = 0) (hB : G.u B = 1) (kB : G.v B = 0)
    (hC : G.u C = 0) (kC : G.v C = 1) (ad : dist A D = a) (bd : dist B D = a)
    (hne : C ≠ D) : G.u D = 1 ∧ G.v D = -1 := by
  have ht := G.metric A D
  have hu := G.metric B D
  rw [hA,kA,ad] at ht
  rw [hB,kB,bd] at hu
  have hz : a^2 ≠ 0 := (sq_pos_of_pos G.pos).ne'
  have h1 := mul_left_cancel₀ hz ((mul_one (a^2)).trans ht)
  have h2 := mul_left_cancel₀ hz ((mul_one (a^2)).trans hu)
  have he : 2*G.u D + G.v D = 1 := by linarith
  have h3 : G.v D = 1 ∨ G.v D = -1 := by
    apply or_iff_not_imp_left.mpr
    intro h
    have hs : (G.v D - 1)*(G.v D+1) = 0 := by
      rw [show G.v D = 1-2*G.u D by linarith] at h1 ⊢
      linarith
    linarith [(mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr h)]
  rcases h3 with h3|h3
  · have h4 := G.metric C D
    rw [hC,kC,h3,show G.u D = 0 by linarith] at h4
    norm_num at h4
    exact (hne h4).elim
  · exact ⟨by linarith,h3⟩

end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace
namespace Four

/-- Two points in the perpendicular bisector of a shortest pair cannot
form an ultrametric triple with one endpoint of the pair. The two signed
heights s and t are measured using determinants. -/
private theorem heights {L Q R K t s : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hl : L ≤ R) (hR : R ≤ Q) (hk : K ≤ Q) (hm : Q ≤ max R K)
    (ht : t^2 + (L/2)^2 = L*Q) (hs : s^2 + (L/2)^2 = L*R) (he : (t-s)^2 = L*K) :
    False := by
  have ht' : s^2 ≤ t^2 := by linarith only [ht,hs,mul_le_mul_of_nonneg_left hR hL.le]
  have hs' : 0 < t*s := by
    linarith only [ht,hs,he,sq_pos_of_pos hL, mul_le_mul_of_nonneg_left hl hL.le,
      mul_le_mul_of_nonneg_left hk hL.le]
  have hts : s^2 ≤ t*s := by
    apply le_of_sq_le_sq _ hs'.le
    nlinarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg s)]
  have hneq : R < Q := by
    apply lt_of_mul_lt_mul_left _ hL.le
    linarith only [ht,hs,he,hts,mul_pos hL hK]
  have hq : K < Q := by
    apply lt_of_mul_lt_mul_left _ hL.le
    linarith only [ht,he,hts,sq_nonneg s,sq_pos_of_pos hL]
  exact (not_le_of_gt (max_lt hneq hq)) hm

private theorem bisector (A B C : Plane) (e : dist A C = dist B C) :
    ⟪B-A,C-A⟫ = (dist A B)^2 / 2 := by
  have h := norm_sub_sq_real (B-A) (C-A)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    dist_comm B A,dist_comm C A,e] at h
  linarith

theorem obstruction (A B C D : Plane) (hab : A ≠ B) (hcd : C ≠ D)
    (hc : dist A C = dist B C) (hd : dist A D = dist B D)
    (hl : dist A B ≤ dist A D) (hr : dist A D ≤ dist A C)
    (hk : dist C D ≤ dist A C) (hm : dist A C ≤ max (dist A D) (dist C D)) :
    False := by
  have h1 := cross_identity (B-A) (C-A)
  have h2 := cross_identity (B-A) (D-A)
  have h3 := cross_identity (B-A) ((C-A)-(D-A))
  rw [bisector A B C hc,← dist_eq_norm,← dist_eq_norm,dist_comm B A,dist_comm C A] at h1
  rw [bisector A B D hd,← dist_eq_norm,← dist_eq_norm,dist_comm B A,dist_comm D A] at h2
  rw [map_sub,inner_sub_right,bisector A B C hc,bisector A B D hd,
    sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,sub_sub_sub_cancel_right,
    ← dist_eq_norm,← dist_eq_norm,dist_comm B A] at h3
  apply heights (sq_pos_of_pos (dist_pos.mpr hab)) (sq_pos_of_pos (dist_pos.mpr hcd))
    (pow_le_pow_left₀ dist_nonneg hl 2) (pow_le_pow_left₀ dist_nonneg hr 2)
    (pow_le_pow_left₀ dist_nonneg hk 2) _ h1 h2 h3
  rcases le_max_iff.mp hm with h|h
  · exact le_max_of_le_left (pow_le_pow_left₀ dist_nonneg h _)
  · exact le_max_of_le_right (pow_le_pow_left₀ dist_nonneg h _)

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Plane}

theorem four_labels (hn : Fintype.card V = 4) {a b : V} (hne : a ≠ b) :
    ∃ c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d := by
  have hm : b ∈ (univ : Finset V).erase a := by simp [hne.symm]
  have h : ((univ.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem hm,card_erase_of_mem (mem_univ _),card_univ,hn]
  obtain ⟨c,d,hcd,he⟩ := card_eq_two.mp h
  have hc : c ∈ (univ.erase a).erase b := by rw [he]; simp
  have hd : d ∈ (univ.erase a).erase b := by rw [he]; simp
  simp at hc hd
  refine ⟨c,d,Ne.symm hc.2,Ne.symm hd.2,Ne.symm hc.1,Ne.symm hd.1,hcd,?_⟩
  intro v
  by_cases ha : v = a
  · exact .inl ha
  by_cases hb : v = b
  · exact .inr (.inl hb)
  have hv : v ∈ (univ.erase a).erase b := by simp [ha,hb]
  rw [he] at hv
  exact .inr (.inr (by simpa using hv))

theorem missing (hn : Fintype.card V = 4) (hp : Function.Injective p) :
    ∃ c d, c ≠ d ∧ induced p c d ≠ bottle (induced p) c d := by
  by_contra! h
  have hu : Ultra (induced p) := by
    have e : induced p = bottle (induced p) := by
      funext i j
      by_cases he : i = j
      · subst j; rw [(induced_weights p).ultra.self,(induced_weights p).self]
      · exact h i j he
    exact e.symm ▸ (induced_weights p).ultra
  let pairs := (univ : Finset (V × V)).filter (fun a => a.1 ≠ a.2)
  have hv : 1 < (univ : Finset V).card := by rw [card_univ,hn]; decide
  obtain ⟨x,_⟩ := card_pos.mp (by omega : 0 < (univ : Finset V).card)
  obtain ⟨y,_,hy⟩ := exists_mem_ne hv x
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := exists_min_image pairs (fun q => induced p q.1 q.2)
    ⟨(y,x), by simp [pairs,hy]⟩
  have ab : a ≠ b := (mem_filter.mp hab).2
  obtain ⟨c,d,ac,ad,bc,bd,cd,_⟩ := four_labels hn ab
  have he (z : V) (az : a ≠ z) (bz : b ≠ z) :
      dist (p a) (p z) = dist (p b) (p z) ∧ dist (p a) (p b) ≤ dist (p a) (p z) := by
    have m1 : induced p a b ≤ induced p a z := hmin (a,z) (by simp [pairs,az])
    have m2 : induced p a b ≤ induced p b z := hmin (b,z) (by simp [pairs,bz])
    have i := hu.tri a b z
    have j := hu.tri b a z
    rw [max_eq_right m2] at i
    rw [hu.swap b a,max_eq_right m1] at j
    exact ⟨le_antisymm i j,m1⟩
  obtain ⟨ec,lc⟩ := he c ac bc
  obtain ⟨ed,ld⟩ := he d ad bd
  have m := hu.tri c a d
  rw [hu.swap c a] at m
  rcases le_total (induced p a d) (induced p a c) with r|r
  · rw [max_eq_left r] at m
    have k := hu.tri a d c
    rw [hu.swap d c] at k
    exact obstruction _ _ _ _ (hp.ne ab) (hp.ne cd) ec ed ld r m k
  · rw [max_eq_right r,hu.swap c d] at m
    have k := hu.tri a c d
    rw [hu.swap c d] at k
    exact obstruction _ _ _ _ (hp.ne ab) (hp.ne cd.symm) ed ec lc r m k

end Four
end GilbertPollak
end

/-!
## Four terminals

This proof applies the planar variation theorem to the five possible
active pairs. Equality of their lengths forces two equilateral triangles.
The lattice estimate then applies to networks of unrestricted size.
-/
noncomputable section
namespace GilbertPollak
open Finset Grid
open scoped Classical RealInnerProductSpace
variable {V : Type*} [Fintype V] [DecidableEq V] {i : V} {p : V → Plane}

theorem PlanarMaximum.cover_count (H : PlanarMaximum i p)
    {m : ℕ} (f : Fin m → V × V)
    (cover : ∀ x y, x ≠ y → induced p x y = bottle (induced p) x y →
      ∃ j, (f j = (x,y) ∨ f j = (y,x))) (hm : m ≤ 2 * Fintype.card V - 3)
    (hn : 3 ≤ Fintype.card V) :
    m = 2 * Fintype.card V - 3 ∧ ∃ a : ℝ, 0 < a ∧
      (∀ j, induced p (f j).1 (f j).2 = a) ∧ ∀ x y, bottle (induced p) x y ≤ a := by
  let T := univ.filter (fun j => (f j).1 ≠ (f j).2 ∧
    induced p (f j).1 (f j).2 = bottle (induced p) (f j).1 (f j).2)
  let G : ActiveGraph (induced p) ↥T := {
    src := fun j => (f j).1
    dst := fun j => (f j).2
    positive := fun j => dist_pos.mpr (H.distinct.ne (mem_filter.mp j.property).2.1)
    active := fun j => (mem_filter.mp j.property).2.2
    covers := by
      intro x y hxy he
      obtain ⟨j,hj|hj⟩ := cover x y hxy he
      · have ht : j ∈ T := mem_filter.mpr ⟨mem_univ _,by rw [hj]; exact ⟨hxy,he⟩⟩
        exact ⟨⟨j,ht⟩,Or.inl ⟨congrArg Prod.fst hj,congrArg Prod.snd hj⟩⟩
      · have e : induced p y x = bottle (induced p) y x := by
          rw [(induced_weights p).swap y x, (induced_weights p).ultra.swap y x,he]
        have ht : j ∈ T := mem_filter.mpr ⟨mem_univ _,by rw [hj]; exact ⟨hxy.symm,e⟩⟩
        exact ⟨⟨j,ht⟩,Or.inr ⟨congrArg Prod.fst hj,congrArg Prod.snd hj⟩⟩ }
  have hcount := H.count G
  have hc : Fintype.card ↥T = T.card := Fintype.card_coe _
  have hle : T.card ≤ m := by simpa using card_le_univ T
  have hp : T.Nonempty := card_pos.mp (by omega)
  let : Nonempty ↥T := hp.to_subtype
  obtain ⟨he,a,ha,hl⟩ := H.single_length G (by omega)
  have heq : T = univ := eq_univ_of_card T (by rw [Fintype.card_fin]; omega)
  refine ⟨by omega,a,ha,?_,G.bottle_bound (induced_weights p) ha hl⟩
  intro j
  exact hl ⟨j,heq.symm ▸ mem_univ j⟩

namespace Four

def five (a b c d : V) : Fin 5 → V × V := ![(a,b),(a,c),(b,c),(a,d),(b,d)]

theorem covered {a b c d : V} (all : ∀ v, v = c ∨ v = d ∨ v = a ∨ v = b)
    (missing : induced p c d ≠ bottle (induced p) c d)
    (x y : V) (hne : x ≠ y) (he : induced p x y = bottle (induced p) x y) :
    ∃ j, five a b c d j = (x,y) ∨ five a b c d j = (y,x) := by
  have rev : induced p d c ≠ bottle (induced p) d c := by
    rw [(induced_weights p).swap d c, (induced_weights p).ultra.swap d c]
    exact missing
  rcases all x with rfl|rfl|rfl|rfl <;> rcases all y with rfl|rfl|rfl|rfl <;>
    first | contradiction
          | exact ⟨0,Or.inl rfl⟩ | exact ⟨0,Or.inr rfl⟩
          | exact ⟨1,Or.inl rfl⟩ | exact ⟨1,Or.inr rfl⟩
          | exact ⟨2,Or.inl rfl⟩ | exact ⟨2,Or.inr rfl⟩
          | exact ⟨3,Or.inl rfl⟩ | exact ⟨3,Or.inr rfl⟩
          | exact ⟨4,Or.inl rfl⟩ | exact ⟨4,Or.inr rfl⟩

theorem impossible (H : PlanarMaximum i p) (hn : Fintype.card V = 4) : False := by
  obtain ⟨c,d,cd,hcd⟩ := missing hn H.distinct
  obtain ⟨a,b,ca,cb,da,db,ab,all⟩ := four_labels hn cd
  obtain ⟨_,r,hr,l,conn⟩ := H.cover_count (five a b c d)
    (covered all hcd) (by omega) (by omega)
  obtain ⟨G,ha,ka,hb,kb,hc,kc⟩ := frame_exists hr (p a) (p b) (p c) (l 0) (l 1) (l 2)
  obtain ⟨hd,kd⟩ := other_apex G ha ka hb kb hc kc (D := p d) (l 3) (l 4) (H.distinct.ne cd)
  let s : V → Site := fun x => (⌊G.u (p x)⌋,⌊G.v (p x)⌋)
  have sx : ∀ j, G.u (p j) = (s j).1 := by
    intro j
    rcases all j with rfl|rfl|rfl|rfl <;> simp [s,ha,hb,hc,hd]
  have sy : ∀ j, G.v (p j) = (s j).2 := by
    intro j
    rcases all j with rfl|rfl|rfl|rfl <;> norm_num [s,ka,kb,kc,kd]
  have inj : Function.Injective s := by
    intro x y e
    have hh := G.metric (p x) (p y)
    rw [sx x,sx y,sy x,sy y,e] at hh
    norm_num at hh
    exact H.distinct hh
  exact (not_le_of_gt H.minimal.fails) (grid_bound G p i s inj sx sy conn)

end Four

theorem LeastFailure.at_least_five {P : Finset Plane} (H : LeastFailure P) : 5 ≤ P.card := by
  have h := H.size
  by_contra! h'
  obtain ⟨x,hx⟩ := H.ne
  let i : ↥P := ⟨x,hx⟩
  have ht : terminals (fun z : ↥P => z.val) = P := by ext z; simp [terminals]
  obtain ⟨p,hp⟩ := choose_maximum i (fun z => z.val) Subtype.val_injective
    (by rw [ht]; exact H)
  exact Four.impossible hp (by rw [Fintype.card_coe];omega)

/-- Complete comparison for up to four terminals, over every connecting
network in the Euclidean plane. -/
theorem at_most_four (P : Finset Plane) (hp : P.Nonempty) (h4 : P.card ≤ 4) :
    Bound dist P := by
  by_contra hf
  have ex : ∃ n : ℕ, ∃ Q : Finset Plane, Q.Nonempty ∧ Q.card = n ∧ ¬ Bound dist Q :=
    ⟨_,P,hp,rfl,hf⟩
  obtain ⟨Q,hq,hc,hb⟩ := Nat.find_spec ex
  have hQ : LeastFailure Q := ⟨hq,lt_of_not_ge hb,fun T ht hl =>
    Classical.byContradiction fun h => Nat.find_min ex (hl.trans_eq hc) ⟨T,ht,rfl,h⟩⟩
  have hx : Nat.find ex ≤ P.card := Nat.find_min' ex ⟨P,hp,rfl,hf⟩
  have := hQ.at_least_five
  omega

end GilbertPollak
end

/-!
## Developing a chain of equilateral triangles

In triangular coordinates rotation through 60 degrees is integral.
Both choices of orientation across a seam preserve lattice sites.
-/
noncomputable section
namespace GilbertPollak
open Finset Grid
open scoped Classical RealInnerProductSpace

private theorem turn60 {x y u v : ℝ} (h : x^2+x*y+y^2 = 1)
    (k : u^2+u*v+v^2 = 1)
    (l : (x-u)^2+(x-u)*(y-v)+(y-v)^2 = 1) :
    (u = -y ∧ v = x+y) ∨ (u = x+y ∧ v = -x) := by
  have hd : (2*x+y)*u+(x+2*y)*v = 1 := by linarith
  have ht : (x*v-y*u)^2 = 1 := by
    have hc : ((2*x+y)*u+(x+2*y)*v)^2 + 3*(x*v-y*u)^2 =
        4*(x^2+x*y+y^2)*(u^2+u*v+v^2) := by ring
    rw [hd,h,k] at hc
    linarith
  have hu : 2*u = x-(x+2*y)*(x*v-y*u) := by
    linear_combination x*hd - 2*u*h
  have hv : 2*v = y+(2*x+y)*(x*v-y*u) := by
    linear_combination y*hd - 2*v*h
  rcases sq_eq_one_iff.mp ht with hh|hh
  · rw [hh] at hu hv
    exact .inl ⟨by linarith, by linarith⟩
  · rw [hh] at hu hv
    exact .inr ⟨by linarith, by linarith⟩

namespace GridFrame
variable {a : ℝ} (G : GridFrame a) {A B C : Plane}

def site (x : Plane) : Prop := ∃ i j : ℤ, G.u x = i ∧ G.v x = j

theorem unit_step (h : dist A B = a) :
    (G.u B-G.u A)^2 + (G.u B-G.u A)*(G.v B-G.v A) + (G.v B-G.v A)^2 = 1 := by
  apply mul_left_cancel₀ (sq_pos_of_pos G.pos).ne'
  rw [← G.metric,dist_comm,h,mul_one]

theorem complete (hA : G.site A) (hB : G.site B)
    (ab : dist A B = a) (ac : dist A C = a) (bc : dist B C = a) :
    G.site C := by
  have e := G.unit_step (A := C) (B := B) ((dist_comm _ _).trans bc)
  rw [← sub_sub_sub_cancel_right (G.u B) (G.u C) (G.u A),
      ← sub_sub_sub_cancel_right (G.v B) (G.v C) (G.v A)] at e
  have h := turn60 (G.unit_step ab) (G.unit_step ac) e
  obtain ⟨i,j,hi,hj⟩ := hA
  obtain ⟨k,l,hk,hl⟩ := hB
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · refine ⟨i-(l-j),j+(k-i)+(l-j),?_,?_⟩ <;> push_cast <;> linarith
  · refine ⟨i+(k-i)+(l-j),j-(k-i),?_,?_⟩ <;> push_cast <;> linarith

theorem compare {V : Type*} [Fintype V] [DecidableEq V] (p : V → Plane)
    (i : V) (hp : Function.Injective p) (h : ∀ j, G.site (p j))
    (conn : ∀ x y, bottle (induced p) x y ≤ a) : Bound dist (terminals p) := by
  choose u v hu hv using h
  have inj : Function.Injective (fun j => (u j, v j)) := by
    intro x y he
    have e := G.metric (p x) (p y)
    rw [hu x,hu y,hv x,hv y,(Prod.mk.inj he).1,(Prod.mk.inj he).2] at e
    norm_num at e
    exact hp e
  exact grid_bound G p i _ inj hu hv conn

end GridFrame
end GilbertPollak
end

/-!
## Completing noncrossing pairs in a prescribed boundary order

In an interval [a,b] split at the last interior neighbor of a. If there
is none, split immediately after a. This constructs all triangle edges
without assuming a geometric triangulation theorem.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- A combinatorial triangulation of a chain with a closing edge.
The one-edge interval is allowed. -/
inductive Triangles (f : ℕ → V) : ℕ → ℕ → Finset (V × V) → Prop where
  | side (i : ℕ) : Triangles f i (i+1) {(f i,f (i+1))}
  | split {i j k L R} (left : Triangles f i j L) (right : Triangles f j k R) :
      Triangles f i k (insert (f i,f k) (L ∪ R))

/-- The order and crossing condition refer only to the abstract labels. -/
structure BoundaryOrder [Fintype V] (d : V → V → ℝ) where
  f : ℕ → V
  covers : ∀ x, ∃ i < Fintype.card V, f i = x
  separate : ∀ a b, a < b → b < Fintype.card V → f a ≠ f b
  disjoint : ∀ i j k l, i < j → j < k → k < l → l < Fintype.card V →
    d (f i) (f k) = bottle d (f i) (f k) →
    d (f j) (f l) ≠ bottle d (f j) (f l)

namespace Triangles
variable {f : ℕ → V} {i j : ℕ} {E : Finset (V × V)}

theorem pos (T : Triangles f i j E) : i < j := by
  induction T with
  | side => omega
  | split _ _ hl hr => exact hl.trans hr

theorem base (T : Triangles f i j E) : (f i,f j) ∈ E := by
  cases T <;> simp

theorem count (T : Triangles f i j E) : E.card ≤ 2*(j-i)-1 := by
  induction T with
  | side => simp
  | @split i j k L R left right hl hr =>
    have := left.pos
    have := right.pos
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_union_le L R) _).trans
      (by omega))

theorem develop {a : ℝ} (p : V → Plane) (G : GridFrame a) (T : Triangles f i j E)
    (len : ∀ e ∈ E, induced p e.1 e.2 = a)
    (li : G.site (p (f i))) (lj : G.site (p (f j))) :
    ∀ k, i ≤ k → k ≤ j → G.site (p (f k)) := by
  induction T with
  | side i =>
    intro k h1 h2
    rcases (by omega : k = i ∨ k = i+1) with rfl|rfl <;> assumption
  | @split i j k L R left right hl hr =>
    have ll : ∀ e ∈ L, induced p e.1 e.2 = a :=
      fun e he => len e (mem_insert_of_mem (mem_union_left R he))
    have lr : ∀ e ∈ R, induced p e.1 e.2 = a :=
      fun e he => len e (mem_insert_of_mem (mem_union_right L he))
    have hj : G.site (p (f j)) := by
      have e1 : dist (p (f i)) (p (f k)) = a := len (f i,f k) (mem_insert_self _ _)
      have e2 : dist (p (f i)) (p (f j)) = a := ll (f i,f j) left.base
      have e3 : dist (p (f j)) (p (f k)) = a := lr (f j,f k) right.base
      exact G.complete li lj e1 e2 ((dist_comm _ _).trans e3)
    intro t ht hk
    rcases le_total t j with h|h
    · exact hl ll li hj t ht h
    · exact hr lr hj lj t h hk

theorem frame {a : ℝ} (ha : 0 < a) (p : V → Plane) (T : Triangles f i j E)
    (len : ∀ e ∈ E, induced p e.1 e.2 = a) (hn : i + 1 < j) :
    ∃ G : GridFrame a, ∀ k, i ≤ k → k ≤ j → G.site (p (f k)) := by
  apply (show (∃ G : GridFrame a, G.site (p (f i)) ∧ G.site (p (f j))) → _ from
    fun ⟨G,hi,hj⟩ => ⟨G,T.develop p G len hi hj⟩)
  induction T with
  | side => omega
  | @split i j k L R left right _ _ =>
    have e1 : dist (p (f i)) (p (f k)) = a := len (f i,f k) (mem_insert_self _ _)
    have e2 : dist (p (f i)) (p (f j)) = a :=
      len (f i,f j) (mem_insert_of_mem (mem_union_left R left.base))
    have e3 : dist (p (f j)) (p (f k)) = a :=
      len (f j,f k) (mem_insert_of_mem (mem_union_right L right.base))
    obtain ⟨G,h0,k0,h1,k1,h2,k2⟩ := frame_exists ha _ _ _ e1 e2 ((dist_comm _ _).trans e3)
    exact ⟨G,⟨0,0,by simpa using h0,by simpa using k0⟩,
      ⟨1,0,by simpa using h1,by simpa using k1⟩⟩

end Triangles

namespace BoundaryOrder
variable [Fintype V] {d : V → V → ℝ} (B : BoundaryOrder d)

theorem complete (a b : ℕ) (hab : a < b) (hb : b < Fintype.card V) :
    ∃ E, Triangles B.f a b E ∧
      ∀ i j, a ≤ i → i < j → j ≤ b →
        d (B.f i) (B.f j) = bottle d (B.f i) (B.f j) → (B.f i, B.f j) ∈ E := by
  by_cases h : a + 1 = b
  · subst b
    refine ⟨_, .side _, ?_⟩
    intro i j hi hij hj _
    rw [show i = a by omega, show j = a+1 by omega]
    simp
  let S := (Ioo a b).filter (fun j => j = a+1 ∨ d (B.f a) (B.f j) = bottle d (B.f a) (B.f j))
  have hs : S.Nonempty := ⟨a+1,mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,.inl rfl⟩⟩
  let k := S.max' hs
  obtain ⟨hk,he⟩ := mem_filter.mp (show k ∈ S from max'_mem _ _)
  have ⟨hak,hkb⟩ := mem_Ioo.mp hk
  obtain ⟨L,tl,hl⟩ := complete a k hak (hkb.trans hb)
  obtain ⟨R,tr,hr⟩ := complete k b hkb hb
  refine ⟨_, .split tl tr, ?_⟩
  intro i j hai hij hjb e
  by_cases hj : j ≤ k
  · exact mem_insert_of_mem (mem_union_left _ (hl _ _ hai hij hj e))
  by_cases hi : k ≤ i
  · exact mem_insert_of_mem (mem_union_right _ (hr _ _ hi hij hjb e))
  by_cases h0 : a = i
  · subst i
    by_cases h1 : j = b
    · subst j; exact mem_insert_self _ _
    have hjS : j ∈ S := mem_filter.mpr ⟨mem_Ioo.mpr ⟨hij,by omega⟩,.inr e⟩
    exact (hj (le_max' _ _ hjS)).elim
  exact (B.disjoint a i k j (by omega) (by omega) (by omega) (by omega)
    (he.resolve_left (by omega)) e).elim
termination_by b-a
decreasing_by
  · exact Nat.sub_lt_sub_right hak.le hkb
  · exact Nat.sub_lt_sub_left hab hak

end BoundaryOrder
end GilbertPollak
end

/-!
## The obstruction at a planar extremum

A cyclic order supporting noncrossing active pairs, in any cardinality,
would force development on a single triangular lattice.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {d : V → V → ℝ} {i : V} {p : V → Plane}

theorem BoundaryOrder.cover (B : BoundaryOrder d) (W : Weights d)
    (hn : 2 ≤ Fintype.card V) :
    ∃ E, Triangles B.f 0 (Fintype.card V - 1) E ∧
      ∀ x y, x ≠ y → d x y = bottle d x y → (x,y) ∈ E ∨ (y,x) ∈ E := by
  obtain ⟨E,he,h⟩ := B.complete 0 (Fintype.card V - 1) (by omega) (by omega)
  refine ⟨E,he,?_⟩
  intro x y hxy hact
  obtain ⟨j,hj,rfl⟩ := B.covers x
  obtain ⟨k,hk,rfl⟩ := B.covers y
  rcases lt_or_gt_of_ne (show j ≠ k by rintro rfl; contradiction) with e|e
  · exact .inl (h j k (by omega) e (by omega) hact)
  · rw [W.swap, W.ultra.swap] at hact
    exact .inr (h k j (by omega) e (by omega) hact)

theorem PlanarMaximum.outer (H : PlanarMaximum i p) (B : BoundaryOrder (induced p)) :
    False := by
  have hn := H.minimal.at_least_five
  rw [terminals,card_image_of_injective _ H.distinct,card_univ] at hn
  obtain ⟨E,he,h⟩ := B.cover (induced_weights p) (by omega)
  let e := (Fintype.equivFin ↥E).symm
  let f : Fin (Fintype.card ↥E) → V × V := fun j => e j
  have hc : ∀ x y, x ≠ y → induced p x y = bottle (induced p) x y →
      ∃ j, f j = (x,y) ∨ f j = (y,x) := by
    intro x y hxy heq
    rcases h x y hxy heq with he'|he'
    · exact ⟨e.symm ⟨(x,y),he'⟩,Or.inl (by simp [f])⟩
    · exact ⟨e.symm ⟨(y,x),he'⟩,Or.inr (by simp [f])⟩
  have hec := he.count
  obtain ⟨_,a,ha,hl,conn⟩ := H.cover_count f hc (by rw [Fintype.card_coe];omega) (by omega)
  have heq : ∀ z ∈ E, induced p z.1 z.2 = a := by
    intro z hz
    simpa [f] using hl (e.symm ⟨z,hz⟩)
  obtain ⟨G,hG⟩ := he.frame ha p heq (by omega)
  apply (not_le_of_gt H.minimal.fails)
  apply G.compare p i H.distinct _ conn
  intro x
  obtain ⟨j,hj,rfl⟩ := B.covers x
  exact hG j (by omega) (by omega)

end GilbertPollak
end

/-!
## Four-point criterion for the boundary order

Strict diagonal inequalities already rule out two active diagonals.
They follow, in particular, by cutting all four corners at a crossing.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → V → ℝ}

theorem Weights.no_crossing (W : Weights d) {x y z w : V}
    (h1 : d x y + d z w < d x z + d y w)
    (h2 : d x w + d y z < d x z + d y w)
    (hx : d x z = bottle d x z) (hy : d y w = bottle d y w) : False := by
  have bypass (i j k : V) (he : d i k = bottle d i k) :
      d i k ≤ d i j ∨ d i k ≤ d j k := by
    exact le_max_iff.mp (he.le.trans ((W.ultra.tri i j k).trans
      (max_le_max (W.bottle_le i j) (W.bottle_le j k))))
  have a := bypass x y z hx
  have b := bypass x w z hx
  have c := bypass y x w hy
  have e := bypass y z w hy
  rw [W.swap w z] at b
  rw [W.swap y x] at c
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;>
    rcases e with e|e <;> linarith

/-- Two developing diagonals with a crossing point which admits strict
corner shortcuts cannot both belong to the active graph. -/
theorem Weights.shortcuts (W : Weights d) {x y z w : V} {s t u v : ℝ}
    (e1 : d x z = s+t) (e2 : d y w = u+v)
    (a : d x y < s+u) (b : d x w < s+v) (c : d y z < u+t) (e : d z w < t+v)
    (hx : d x z = bottle d x z) (hy : d y w = bottle d y w) : False :=
  W.no_crossing (by linarith) (by linarith) hx hy

/-- The order need only satisfy the two strict diagonal inequalities
where both diagonals are active. -/
def DiagonalOrder (d : V → V → ℝ) (f : ℕ → V) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → l < Fintype.card V →
    d (f i) (f k) = bottle d (f i) (f k) →
    d (f j) (f l) = bottle d (f j) (f l) →
    d (f i) (f j) + d (f k) (f l) < d (f i) (f k) + d (f j) (f l) ∧
    d (f i) (f l) + d (f j) (f k) < d (f i) (f k) + d (f j) (f l)

def boundaryOfDiagonals (W : Weights d) (f : ℕ → V)
    (covers : ∀ x, ∃ i < Fintype.card V, f i = x)
    (sep : ∀ a b, a < b → b < Fintype.card V → f a ≠ f b)
    (h : DiagonalOrder d f) : BoundaryOrder d where
  f := f
  covers := covers
  separate := sep
  disjoint := by
    intro i j k l ij jk kl hl hx hy
    exact W.no_crossing (h i j k l ij jk kl hl hx hy).1
      (h i j k l ij jk kl hl hx hy).2 hx hy

/-- An unconditional necessary configuration for a violation. -/
theorem dense_obstruction (h : ¬ PlaneInequality) :
    ∃ (P : Finset Plane) (i : ↥P) (p : ↥P → Plane), 5 ≤ P.card ∧ PlanarMaximum i p ∧
      IsEmpty (BoundaryOrder (induced p)) := by
  obtain ⟨P,i,p,H⟩ := plane_maximum h
  have hn := H.minimal.at_least_five
  rw [terminals,card_image_of_injective _ H.distinct,card_univ,Fintype.card_coe] at hn
  exact ⟨P,i,p,hn,H,⟨H.outer⟩⟩

end GilbertPollak
end
