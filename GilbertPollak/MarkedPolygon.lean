module

public import GilbertPollak.Diagonals

@[expose] public section

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}

/-! A chord separates the two closed intervals of labels. Every
walk from one side to the other meets the abstract chord. -/

theorem in_arc_vertex (C : Complex T) {K : Fin n → Prop} (h : K i) :
    Kept K (vertex C i) := by
  intro j hj
  have e : j = i := by simpa [vertex,atom] using hj
  rwa [e]

theorem within_kept (h : Within t a b) (hx : InFace t x₀.val) : Kept (Arc a b) x₀ :=
  fun i hi => h i (hx.support hi)

theorem side_le (h : Kept (Arc a b) x₀) (k : Kept (Arc b a) x₀) (ne : a ≠ b) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ x₀.val = seam a b r := by
  obtain ⟨_,_,hx⟩ := x₀.property
  apply hx.pair ne
  intro i hi
  rcases h i hi with e|e|e
  · exact .inl e
  · exact .inr e
  exact ((k i hi).nrev e).elim

theorem Polygon.barrier (P : Polygon T) (C : Complex T) (ab : Chord T a b) (ne : a ≠ b)
    (h : Kept (Arc a b) x₀) (k : Kept (Arc b a) y₀) {s : ℝ}
    (cut : ∀ z : Point T, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → z.val = seam a b r →
      s ≤ intrinsic p x₀ z + intrinsic p z y₀) : s ≤ intrinsic p x₀ y₀ := by
  have aux {x y : Point T} {l : ℝ} (N : Walk p T x y l)
      (hx : Kept (Arc a b) x) (hy : Kept (Arc b a) y) :
      ∃ z : Point T, Kept (Arc a b) z ∧ Kept (Arc b a) z ∧
        intrinsic p x z + intrinsic p z y ≤ l := by
    induction N with
    | stay => exact ⟨_,hx,hy,by rw [(C.weight _).self,zero_add]⟩
    | @step u v w l t ht hu hv M ih =>
      rcases P.sides ab ne ht with e|e
      · obtain ⟨z,hz,kz,le⟩ := ih (within_kept e hv) hy
        refine ⟨z,hz,kz,?_⟩
        have d := C.triangle p u v z
        rw [C.common ht hu hv] at d
        linarith only [d,le]
      · refine ⟨u,hx,within_kept e hu,?_⟩
        rw [(C.weight _).self,zero_add]
        exact (Walk.step t ht hu hv M).cost
  apply C.lower
  intro l N
  obtain ⟨z,hz,kz,le⟩ := aux N h k
  obtain ⟨r,l,u,e⟩ := side_le hz kz ne
  exact (cut _ _ l u e).trans le

theorem unit_projection {A B : Plane} (ne : A ≠ B) :
    ⟪unit A B,B-A⟫ = dist A B := by
  rw [arm_decompose ne,real_inner_smul_right,real_inner_self_eq_norm_sq,unit_norm ne]
  ring

theorem unit_diff {u v w : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : cross u v ≤ 0)
    (l : 0 < cross u w) (r : 0 < cross v w) : ⟪v,w⟫ ≤ ⟪u,w⟫ := by
  rcases h.eq_or_lt with e|e
  · have eq := parallel hu e
    have d : 0 < ⟪u,v⟫ := by
      have hh := r
      conv at hh => rhs;rw [eq]
      rw [show cross (⟪u,v⟫ • u) w = ⟪u,v⟫ * cross u w by simp [cross];ring] at hh
      exact pos_of_mul_pos_left hh l.le
    have he := congrArg norm eq
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos d,hv,hu,mul_one] at he
    rw [← he,one_smul] at eq
    exact (congrArg (fun z => ⟪z,w⟫) eq).le
  have t := real_inner_le_norm u v
  rw [hu,hv,one_mul] at t
  have idn : cross u v * (⟪v,w⟫ - ⟪u,w⟫) =
      cross v w * (⟪u,u⟫ - ⟪u,v⟫) + cross u w * (⟪v,v⟫ - ⟪u,v⟫) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
    simp [cross]; ring
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hv,one_pow] at idn
  have he := add_nonneg (mul_nonneg r.le (sub_nonneg.mpr t)) (mul_nonneg l.le (sub_nonneg.mpr t))
  rw [← idn] at he
  exact le_of_not_gt (fun k => (not_le_of_gt (mul_neg_of_neg_of_pos e (sub_pos.mpr k))) he)

theorem sector_ne {A B D : Plane} (h : 0 < turn A B D) : B ≠ D := by
  intro e;rw [e,turn_refl'] at h;exact lt_irrefl _ h

theorem rim_support {A B D Q : Plane} (l : 0 < turn Q A B)
    (r : 0 < turn Q B D) (h : turn A B D ≤ 0) :
    ⟪unit B D,Q-B⟫ ≤ ⟪unit A B,Q-B⟫ := by
  have u := sector_ne l
  have v := sector_ne r
  have m (a b : Plane) (ne : a ≠ b) : 0 < ‖b-a‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm))
  apply unit_diff (unit_norm u) (unit_norm v)
  · rw [show cross (unit A B) (unit B D) =
      ‖B-A‖⁻¹ * (‖D-B‖⁻¹ * turn A B D) by simp [unit,turn,cross];ring]
    exact mul_nonpos_of_nonneg_of_nonpos (m _ _ u).le
      (mul_nonpos_of_nonneg_of_nonpos (m _ _ v).le h)
  · rw [show cross (unit A B) (Q-B) = ‖B-A‖⁻¹ * turn Q A B by simp [unit,turn,cross];ring]
    exact mul_pos (m _ _ u) l
  · rw [show cross (unit B D) (Q-B) = ‖D-B‖⁻¹ * turn Q B D by simp [unit,turn,cross];ring]
    exact mul_pos (m _ _ v) r

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}

/-! A linear lower bound passes from one spoke to the next.
It proves that the broken line opposite the selected vertex is a
shortest path, including when that line contains many edges. -/

variable {s : Fin n}

theorem projection_diff (A B X Y : Plane) (ne : A ≠ B) :
    ⟪unit A B,X-A⟫ ≤ ⟪unit A B,Y-A⟫ + dist Y X := by
  have h := real_inner_le_norm (unit A B) (X-Y)
  rw [unit_norm ne,one_mul,← dist_eq_norm,dist_comm] at h
  rw [show X-A = Y-A + (X-Y) by module,inner_add_right]
  exact add_le_add le_rfl h

theorem Kept.seam_left (_C : Complex T) {x : Point T} {r : ℝ} (e : x.val = seam q i r)
    (k : Ccw q a i) : Kept (Arc a q) x := by
  intro u hu
  rw [e] at hu
  by_cases h : u = q
  · exact .inr (.inl h)
  by_cases l : u = i
  · rw [l];exact .inr (.inr k.next)
  exact (hu (by simp [seam,blend,atom,h,l])).elim

structure RimPath (C : Complex T) (p : Fin n → Plane) (q s : Fin n) : Prop where
  poly : Polygon T
  pos : Positive T p
  taut : TautFan T p q
  first : FirstRay T q s

namespace RimPath
variable (R : RimPath C p q s)
include R

theorem linear_lower (e : Sector T q i j) (x : Point T) (hx : Kept (Arc i q) x) :
    distances C p s i + ⟪unit (p i) (p j),dev p x.val - p i⟫ ≤
      intrinsic p (vertex C s) x := by
  induction i using WellFounded.induction (measure (shiftIndex q)).wf generalizing j x with
  | h i ih =>
    have v := e.ccw R.poly
    have ne := sector_ne (e.pos R.pos)
    have hi := (e.ends R.poly).1
    by_cases si : s = i
    · subst i
      rw [(C.dist_weights p).self,zero_add]
      have h := real_inner_le_norm (unit (p s) (p j)) (dev p x.val - p s)
      rw [unit_norm ne,one_mul,← dist_eq_norm,dist_comm] at h
      exact h.trans (by simpa [vertex,dev_atom] using C.short p (vertex C s) x)
    have k : Ccw q s i := (ccw_shift R.first.edge.1 hi.1).mpr
      (lt_of_le_of_ne (R.first.least i hi.1) fun he => si (shift_inj R.first.edge.1 hi.1 he))
    obtain ⟨a,l⟩ := hi.before R.poly k
    have kl := l.ccw R.poly
    apply R.poly.barrier C hi.2 hi.1.symm
      (in_arc_vertex C (.inr (.inr k))) hx
    intro z t ht ht' hz
    have h := ih a (shift_lt kl) l z (Kept.seam_left C hz kl)
    have e1 : distances C p s i ≤ distances C p s a + dist (p a) (p i) := by
      rw [← l.base.distance C]
      exact C.triangle p _ _ _
    have h2 := rim_support (l.pos R.pos) (e.pos R.pos) (R.taut _ _ _ l e)
    have w : dev p z.val - p i = (1-t) • (p q-p i) := by
      rw [hz,dev_seam];unfold interp;module
    have h3 : ⟪unit (p i) (p j),dev p z.val-p i⟫ ≤
        ⟪unit (p a) (p i),dev p z.val-p i⟫ := by
      rw [w,real_inner_smul_right,real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht')
    rw [show dev p z.val - p a = (dev p z.val - p i) + (p i - p a) by module,
        inner_add_right,unit_projection (sector_ne (l.pos R.pos))] at h
    linarith only [h,h3,e1,projection_diff _ _ (dev p x.val) (dev p z.val) ne,C.short p z x]

theorem edge_sum (e : Sector T q i j) :
    distances C p s i + distances C p i j = distances C p s j := by
  refine le_antisymm ?_ (C.triangle p _ _ _)
  have k := e.ccw R.poly
  have h := R.linear_lower e (vertex C j) (in_arc_vertex C (.inr (.inr k.next)))
  rw [e.base.distance]
  change distances C p s i + ⟪unit (p i) (p j),dev p (atom j)-p i⟫ ≤ distances C p s j at h
  rwa [dev_atom,unit_projection (sector_ne (e.pos R.pos))] at h

theorem along (hi : Spoke T q i) (hj : Spoke T q j)
    (le : shiftIndex q i ≤ shiftIndex q j) :
    distances C p s i + distances C p i j = distances C p s j := by
  induction j using WellFounded.induction (measure (shiftIndex q)).wf with
  | h j ih =>
    rcases le.eq_or_lt with k|k
    · rw [shift_inj hi.1 hj.1 k,(C.dist_weights p).self,add_zero]
    obtain ⟨a,l⟩ := hj.before R.poly ((ccw_shift hi.1 hj.1).mpr k)
    have il : shiftIndex q i ≤ shiftIndex q a := le_of_not_gt fun h =>
      (not_le_of_gt k) (l.consecutive R.poly hi h)
    have h1 := ih a (shift_lt (l.ccw R.poly)) (l.ends R.poly).1 il
    refine le_antisymm ?_ (C.triangle p _ _ _)
    rw [← R.edge_sum l,← h1,add_assoc]
    exact add_le_add le_rfl (C.triangle p _ _ _)

end RimPath

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}

variable {s : Fin n} {r : ℝ} {w : Point T}

def OnSide (i j : Fin n) (x : Point T) :=
  ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ x.val = seam i j r

def OnRim (q : Fin n) (x : Point T) :=
  ∃ i j, Sector T q i j ∧ OnSide i j x

theorem OnSide.support (h : OnSide i j x₀) (k : Fin n) (hk : x₀.val k ≠ 0) : k = i ∨ k = j := by
  obtain ⟨r,_,_,e⟩ := h
  by_contra! h
  exact hk (by simp [e,seam,blend,atom,h])

theorem OnSide.beginning (C : Complex T) (i j : Fin n) : OnSide i j (vertex C i) := by
  refine ⟨0,le_rfl,zero_le_one,?_⟩
  funext k;simp [vertex,seam,blend]

theorem OnSide.ending (C : Complex T) (i j : Fin n) : OnSide i j (vertex C j) := by
  refine ⟨1,zero_le_one,le_rfl,?_⟩
  funext k;simp [vertex,seam,blend]

theorem OnSide.common (h : OnSide i j x₀) (k : OnSide i j y₀)
    (C : Complex T) (c : Chord T i j) (p : Fin n → Plane) :
    intrinsic p x₀ y₀ = dist (dev p x₀.val) (dev p y₀.val) := by
  obtain ⟨t,ht,hi,hj⟩ := c
  obtain ⟨r,hr,hr',e⟩ := h
  obtain ⟨s,hs,hs',f⟩ := k
  exact C.common ht (by rw [e];exact hi.seam_in hj hr hr')
    (by rw [f];exact hi.seam_in hj hs hs') _

theorem OnSide.add (h : OnSide i j x₀) (C : Complex T) (c : Chord T i j)
    (p : Fin n → Plane) :
    intrinsic p (vertex C i) x₀ + intrinsic p x₀ (vertex C j) = distances C p i j := by
  rw [(OnSide.beginning C i j).common h C c,h.common (.ending C i j) C c,c.distance]
  obtain ⟨r,l,u,e⟩ := h
  simp only [vertex,dev_atom,e,dev_seam]
  exact interp_between rfl l u

theorem OnSide.collinear (h : OnSide i j x₀) (k : OnSide i j y₀)
    (C : Complex T) (c : Chord T i j) (p : Fin n → Plane) :
    intrinsic p x₀ y₀ = |intrinsic p (vertex C i) x₀ - intrinsic p (vertex C i) y₀| := by
  rw [h.common k C c,(OnSide.beginning C i j).common h C c,(OnSide.beginning C i j).common k C c]
  obtain ⟨r,l,_,e⟩ := h
  obtain ⟨s,m,_,f⟩ := k
  simp only [vertex,dev_atom,e,f,dev_seam]
  have z (r : ℝ) (hr : 0 ≤ r) : dist (p i) (interp (p i) (p j) r) = r * dist (p i) (p j) := by
    simpa only [interp_zero,zero_sub,abs_neg,abs_of_nonneg hr] using interp_dist (p i) (p j) 0 r
  rw [interp_dist,z r l,z s m,← sub_mul,abs_mul,abs_of_nonneg dist_nonneg]

def Via (C : Complex T) (p : Fin n → Plane) (s : Fin n) (x y : Point T) : Prop :=
  intrinsic p (vertex C s) x + intrinsic p x y = intrinsic p (vertex C s) y

theorem Via.trans (h : Via C p s x₀ y₀) (k : Via C p s y₀ w) : Via C p s x₀ w := by
  unfold Via at *
  linarith only [h,k,C.triangle p (vertex C s) x₀ w,C.triangle p x₀ y₀ w]

theorem Via.length (h : Via C p s x₀ y₀) :
    intrinsic p x₀ y₀ = |intrinsic p (vertex C s) x₀ - intrinsic p (vertex C s) y₀| := by
  unfold Via at h
  rw [← h,sub_add_cancel_left,abs_neg,abs_of_nonneg ((C.weight p).nn _ _)]

theorem Via.le (h : Via C p s x₀ y₀) : intrinsic p (vertex C s) x₀ ≤ intrinsic p (vertex C s) y₀ :=
  (le_add_of_nonneg_right ((C.weight p).nn x₀ y₀)).trans_eq h

namespace RimPath
variable (R : RimPath C p q s)
include R

theorem through (l : Sector T q i j) (h : OnSide i j x₀) :
    Via C p s (vertex C i) x₀ ∧ Via C p s x₀ (vertex C j) := by
  have a := R.edge_sum l
  have b := h.add C l.base p
  unfold distances at a b
  unfold Via
  constructor <;> linarith only [a,b,C.triangle p (vertex C s) (vertex C i) x₀,
    C.triangle p (vertex C s) x₀ (vertex C j)]

theorem via_left (h : OnRim q x₀) (k : Spoke T q z) (l : Kept (Arc q z) x₀) :
    Via C p s x₀ (vertex C z) := by
  obtain ⟨i,j,e,hx⟩ := h
  have ij := e.ends R.poly
  rcases le_or_gt (shiftIndex q j) (shiftIndex q z) with le|gt
  · exact (R.through e hx).2.trans (R.along ij.2 k le)
  have no : x₀.val j = 0 := not_ne_iff.mp fun hj => (not_le_of_gt gt)
    ((arc_le k.1 ij.2.1).mp (l _ hj))
  obtain ⟨t,_,mem⟩ := x₀.property
  have eq : x₀ = vertex C i := Subtype.ext (mem.single fun y hy =>
    (hx.support _ hy).resolve_right (by rintro rfl;exact hy no))
  rw [eq] at l ⊢
  exact R.along ij.1 k ((arc_le k.1 ij.1.1).mp (l i (by simp [vertex,atom])))

theorem via_right (h : OnRim q x₀) (k : Spoke T q z) (l : Kept (Arc z q) x₀) :
    Via C p s (vertex C z) x₀ := by
  obtain ⟨i,j,e,hx⟩ := h
  have ij := e.ends R.poly
  rcases le_or_gt (shiftIndex q z) (shiftIndex q i) with le|gt
  · exact Via.trans (R.along k ij.1 le) (R.through e hx).1
  have no : x₀.val i = 0 := not_ne_iff.mp fun hi => (not_le_of_gt gt)
    ((le_arc k.1 ij.1.1).mp (l _ hi))
  obtain ⟨t,_,mem⟩ := x₀.property
  have eq : x₀ = vertex C j := Subtype.ext (mem.single fun y hy =>
    (hx.support _ hy).resolve_left (by rintro rfl;exact hy no))
  rw [eq] at l ⊢
  exact R.along k ij.2 ((le_arc k.1 ij.2.1).mp (l j (by simp [vertex,atom])))

theorem isometry (h : OnRim q x₀) (k : OnRim q y₀) :
    intrinsic p x₀ y₀ = |intrinsic p (vertex C s) x₀ - intrinsic p (vertex C s) y₀| := by
  obtain ⟨i,j,l,u⟩ := h
  obtain ⟨a,b,r,v⟩ := k
  have ij := l.ends R.poly
  have ab := r.ends R.poly
  rcases lt_trichotomy (shiftIndex q i) (shiftIndex q a) with e|e|e
  · have m := R.along ij.2 ab.1 (l.consecutive R.poly ab.1 e)
    exact ((R.through l u).2.trans (Via.trans m (R.through r v).1)).length
  · have ia := shift_inj ij.1.1 ab.1.1 e
    subst a
    have jb := le_antisymm (l.consecutive R.poly ab.2 (shift_lt (r.ccw R.poly)))
      (r.consecutive R.poly ij.2 (shift_lt (l.ccw R.poly)))
    have eq := shift_inj ij.2.1 ab.2.1 jb
    subst b
    have lu := (R.through l u).1
    have lv := (R.through l v).1
    unfold Via at lu lv
    rw [← lu,← lv,add_sub_add_left_eq_sub]
    exact u.collinear v C l.base p
  · have m := R.along ab.2 ij.1 (r.consecutive R.poly ij.1 e)
    rw [(C.weight p).swap x₀ y₀,abs_sub_comm]
    exact ((R.through r v).2.trans (Via.trans m (R.through l u).1)).length

end RimPath

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}

variable {s : Fin n} {r : ℝ} {w : Point T}

/-! Projection to the chain opposite the selected vertex. -/

theorem star_rim (P : Polygon T) (ht : t ∈ T) (hq : Has t q)
    (hx : InFace t x₀.val) (eq : x₀.val q = 0) : OnRim q x₀ := by
  obtain ⟨i,j,cy,e⟩ := face_sector ht hq
  exact ⟨i,j,e,hx.pair (e.ccw P).next.ne fun k hk =>
    ((cy.has k).mp (hx.support hk)).resolve_left (by rintro rfl;exact hk eq)⟩

theorem Spoke.rim (k : Spoke T q i) (P : Polygon T) (C : Complex T) :
    OnRim q (vertex C i) := by
  obtain ⟨t,ht,hq,hi⟩ := k.2
  exact star_rim P ht hq hi.inFace (by simp [vertex,atom,k.1.symm])

theorem OnRim.off (k : OnRim q x₀) (P : Polygon T) : x₀.val q = 0 := by
  obtain ⟨i,j,e,l⟩ := k
  have v := e.ccw P
  exact not_ne_iff.mp fun h => (l.support _ h).elim v.ne v.next.next.ne.symm

theorem Chord.at_length (k : Chord T i j) (C : Complex T) (p : Fin n → Plane)
    (hr : 0 ≤ r) (hr' : r ≤ distances C p i j) :
    ∃ x : Point T, OnSide i j x ∧ intrinsic p (vertex C i) x = r := by
  by_cases z : distances C p i j = 0
  · have eq : r = 0 := by linarith
    exact ⟨vertex C i,.beginning C _ _,by rw [(C.weight _).self,eq]⟩
  have pos := lt_of_le_of_ne ((C.dist_weights p).nn i j) (Ne.symm z)
  let t := r / distances C p i j
  have ht : 0 ≤ t := div_nonneg hr pos.le
  have ht' : t ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using hr')
  obtain ⟨u,hu,hi,hj⟩ := k
  let x : Point T := ⟨seam i j t,u,hu,hi.seam_in hj ht ht'⟩
  have e : OnSide i j x := ⟨_,ht,ht',rfl⟩
  have h : Chord T i j := ⟨u,hu,hi,hj⟩
  refine ⟨x,e,?_⟩
  rw [(OnSide.beginning C i j).common e C h]
  change dist (dev p (atom i)) (dev p (seam i j t)) = r
  have hd := interp_dist (p i) (p j) 0 t
  rw [interp_zero,zero_sub,abs_neg,abs_of_nonneg ht] at hd
  rw [dev_atom,dev_seam,hd,← h.distance C]
  exact div_mul_cancel₀ _ z

namespace RimPath
variable (R : RimPath C p q s)
include R

theorem fill (k : Spoke T q i) (hr : 0 ≤ r) (hr' : r ≤ distances C p s i) :
    ∃ x : Point T, OnRim q x ∧ intrinsic p (vertex C s) x = r := by
  induction i using WellFounded.induction (measure (shiftIndex q)).wf with
  | h i ih =>
    by_cases e : i = s
    · subst i
      rw [(C.dist_weights _).self] at hr'
      exact ⟨_,R.first.edge.rim R.poly C,by rw [(C.weight _).self];exact le_antisymm hr hr'⟩
    have si := (ccw_shift R.first.edge.1 k.1).mpr
      (lt_of_le_of_ne (R.first.least i k.1) fun h => e (shift_inj k.1 R.first.edge.1 h.symm))
    obtain ⟨j,l⟩ := k.before R.poly si
    rcases le_total r (distances C p s j) with lt|lt
    · exact ih j (shift_lt (l.ccw R.poly)) (l.ends R.poly).1 lt
    obtain ⟨x,hx,he⟩ := l.base.at_length C p (sub_nonneg.mpr lt)
      (by linarith only [R.edge_sum l,hr'])
    have v := (R.through l hx).1
    unfold Via at v
    exact ⟨x,⟨j,i,l,hx⟩,by rw [← v,he];unfold distances;ring⟩

theorem projection :
    ∃ f : Point T → Point T, (∀ x, x.val q = 0 → f x = x) ∧ (∀ x, (f x).val q = 0) ∧
      (∀ t ∈ T, Has t q → ∀ x : Point T, InFace t x.val → OnRim q (f x)) ∧
      ∀ t ∈ T, Has t q → ∀ x y : Point T, InFace t x.val → InFace t y.val →
        intrinsic p (f x) (f y) ≤ intrinsic p x y := by
  let S := univ.filter (Spoke T q)
  obtain ⟨i,hi,hm⟩ := exists_max_image S (distances C p s)
    ⟨_,mem_filter.mpr ⟨mem_univ _,R.first.edge⟩⟩
  let g (x : Point T) := min (intrinsic p (vertex C s) x) (distances C p s i)
  have pick (x : Point T) : ∃ y : Point T, (x.val q = 0 → y = x) ∧ y.val q = 0 ∧
      (∀ t ∈ T, Has t q → InFace t x.val → OnRim q y ∧ intrinsic p (vertex C s) y = g x) := by
    by_cases h : x.val q = 0
    · refine ⟨x,fun _ => rfl,h,?_⟩
      intro t ht hq hx
      have rim := star_rim R.poly ht hq hx h
      refine ⟨rim,?_⟩
      obtain ⟨a,b,l,u⟩ := rim
      exact (min_eq_left ((R.through l u).2.le.trans
        (hm b (mem_filter.mpr ⟨mem_univ _,(l.ends R.poly).2⟩)))).symm
    obtain ⟨y,k,e⟩ := R.fill (mem_filter.mp hi).2
      (le_min ((C.weight _).nn (vertex C s) x) ((C.dist_weights p).nn s i)) (min_le_right ..)
    exact ⟨_,fun he => (h he).elim,k.off R.poly,fun _ _ _ _ => ⟨k,e⟩⟩
  choose f hf using pick
  refine ⟨f,fun x => (hf x).1,fun x => (hf x).2.1,fun t ht hq x hx =>
    ((hf x).2.2 _ ht hq hx).1,?_⟩
  intro t ht hq x y hx hy
  obtain ⟨l,le⟩ := (hf x).2.2 _ ht hq hx
  obtain ⟨u,ue⟩ := (hf y).2.2 _ ht hq hy
  rw [R.isometry l u,le,ue]
  unfold g
  have dx := C.triangle p (vertex C s) y x
  have dy := C.triangle p (vertex C s) x y
  rw [(C.weight _).swap y x] at dx
  have nn := (C.weight p).nn x y
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

end RimPath

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}

variable {s : Fin n} {r : ℝ} {w : Point T}

/-! A split at an intermediate spoke. Both projections take values
in the original space. The sum of the two projected lengths is
bounded by the original length on every face. -/

theorem Complex.two_maps (C : Complex T) (p : Fin n → Plane) (f g : Point T → Point T)
    (step : ∀ t ∈ T, ∀ x y : Point T, InFace t x.val → InFace t y.val →
      intrinsic p (f x) (f y) + intrinsic p (g x) (g y) ≤ intrinsic p x y) (x y : Point T) :
    intrinsic p (f x) (f y) + intrinsic p (g x) (g y) ≤ intrinsic p x y := by
  apply C.lower
  intro l N
  induction N with
  | stay => rw [(C.weight p).self,(C.weight p).self,zero_add]
  | @step a b c r t ht ha hb _ ih =>
    have k := add_le_add (C.triangle p (f a) (f b) (f c)) (C.triangle p (g a) (g b) (g c))
    rw [add_add_add_comm] at k
    exact k.trans (add_le_add ((step _ ht _ _ ha hb).trans_eq (C.common ht ha hb p)) ih)

def lclip (q z i : Fin n) : Fin n := if Arc q z i then i else z
def rclip (q z i : Fin n) : Fin n := if Arc q z i then z else i

theorem RimPath.split (R : RimPath C p q s) (k : Spoke T q z) :
    ∃ f g : Point T → Point T, (∀ i, i ≠ q → f (vertex C i) = vertex C (lclip q z i) ∧
      g (vertex C i) = vertex C (rclip q z i)) ∧ ∀ x y,
      intrinsic p (f x) (f y) + intrinsic p (g x) (g y) ≤ intrinsic p x y := by
  obtain ⟨h,fix,off,rim,short⟩ := R.projection
  let L (x : Point T) := Kept (Arc q z) (h x)
  let f (x : Point T) := if L x then h x else vertex C z
  let g (x : Point T) := if L x then vertex C z else h x
  have right (x : Point T) (u : ¬ L x) : Kept (Arc z q) (h x) := by
    obtain ⟨t,ht,hx⟩ := (h x).property
    exact within_kept ((R.poly.sides k.2 k.1.symm ht).resolve_left (fun e => u (within_kept e hx))) hx
  have same (x : Point T) (u : L x) (v : Kept (Arc z q) (h x)) : h x = vertex C z := by
    obtain ⟨t,_,e⟩ := (h x).property
    apply Subtype.ext
    apply e.single
    intro i hi
    have ne : i ≠ q := by rintro rfl;exact hi (off _)
    exact shift_inj ne k.1 (le_antisymm ((arc_le k.1 ne).mp (u _ hi))
      ((le_arc k.1 ne).mp (v _ hi)))
  have left_val (x : Point T) (e : L x) : f x = h x ∧ g x = vertex C z :=
    ⟨ite_eq_left e,ite_eq_left e⟩
  have right_val (x : Point T) (e : Kept (Arc z q) (h x)) : f x = vertex C z ∧ g x = h x := by
    by_cases u : L x
    · exact ⟨(left_val x u).1.trans (same _ u e),(left_val x u).2.trans (same _ u e).symm⟩
    exact ⟨ite_eq_right u,ite_eq_right u⟩
  refine ⟨f,g,?_,C.two_maps p f g ?_⟩
  · intro i ne
    have e : h (vertex C i) = vertex C i := fix _ (by simp [vertex,atom,ne.symm])
    have iff : L (vertex C i) ↔ Arc q z i := by
      unfold L
      rw [e]
      exact ⟨fun l => l i (by simp [vertex,atom]),in_arc_vertex C⟩
    simp only [f,g,iff,e,lclip,rclip]
    split <;> simp
  intro t ht x y hx hy
  by_cases hq : Has t q
  · have rx := rim _ ht hq _ hx
    have ry := rim _ ht hq _ hy
    apply le_trans _ (short _ ht hq _ _ hx hy)
    have bridge (u v : Point T) (ru : OnRim q (h u)) (rv : OnRim q (h v))
        (a : L u) (b : ¬ L v) :
        intrinsic p (f u) (f v) + intrinsic p (g u) (g v) ≤ intrinsic p (h u) (h v) := by
      have e1 := R.via_left ru k a
      have e2 := R.via_right rv k (right _ b)
      have e3 := e1.trans e2
      rw [(left_val u a).1,(left_val u a).2,(right_val v (right _ b)).1,(right_val v (right _ b)).2]
      unfold Via at *
      linarith only [e1,e2,e3]
    by_cases a : L x <;> by_cases b : L y
    · rw [(left_val x a).1,(left_val x a).2,(left_val y b).1,(left_val y b).2,
        (C.weight _).self,add_zero]
    · exact bridge x y rx ry a b
    · rw [(C.weight p).swap (f x),(C.weight p).swap (g x),(C.weight p).swap (h x)]
      exact bridge y x ry rx b a
    · rw [(right_val x (right _ a)).1,(right_val x (right _ a)).2,
        (right_val y (right _ b)).1,(right_val y (right _ b)).2,(C.weight _).self,zero_add]
  have ix := fix x (not_ne_iff.mp fun e => hq (hx.support e))
  have iy := fix y (not_ne_iff.mp fun e => hq (hy.support e))
  rcases R.poly.sides k.2 k.1.symm ht with u|u
  · have a := left_val x (by unfold L;rw [ix];exact within_kept u hx)
    have b := left_val y (by unfold L;rw [iy];exact within_kept u hy)
    rw [a.1,a.2,b.1,b.2,ix,iy,(C.weight _).self,add_zero]
  · have a := right_val x (by rw [ix];exact within_kept u hx)
    have b := right_val y (by rw [iy];exact within_kept u hy)
    rw [a.1,a.2,b.1,b.2,ix,iy,(C.weight _).self,zero_add]

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}

variable {s : Fin n} {r : ℝ} {w : Point T}

def HoldsOn (C : Complex T) (p : Fin n → Plane) (A : Finset (Fin n)) :=
  ratio * marked (distances C p) A ≤ cost C p A

def ArcBound (C : Complex T) (p : Fin n → Plane) (i j : Fin n) :=
  ∀ A : Finset (Fin n), A.Nonempty → (∀ x ∈ A, Arc i j x) → HoldsOn C p A

theorem clip_estimate (C : Complex T) (p : Fin n → Plane)
    {A : Finset (Fin n)} (h : A.Nonempty) (q z : Fin n) :
    marked (distances C p) A ≤ marked (distances C p) (A.image (lclip q z)) +
      marked (distances C p) (A.image (rclip q z)) := by
  let W := C.dist_weights p
  let L := A.image (lclip q z)
  let H := A.image (rclip q z)
  have both (i : Fin n) (hi : i ∈ A) : (i ∈ L ∧ z ∈ H) ∨ (z ∈ L ∧ i ∈ H) := by
    have l := mem_image_of_mem (lclip q z) hi
    have r := mem_image_of_mem (rclip q z) hi
    by_cases hz : Arc q z i
    · simp only [lclip,rclip,ite_eq_left hz] at l r; exact .inl ⟨l,r⟩
    · simp only [lclip,rclip,ite_eq_right hz] at l r;exact .inr ⟨l,r⟩
  have sub : A ⊆ L ∪ H := by
    intro i hi
    exact mem_union.mpr ((both i hi).imp And.left And.right)
  have nl : L.Nonempty := h.image _
  have nh : H.Nonempty := h.image _
  by_cases a : A ⊆ L
  · exact (W.ultra.subset_mono h a).trans (le_add_of_nonneg_right (marked_nonneg W nh))
  by_cases b : A ⊆ H
  · exact (W.ultra.subset_mono h b).trans (le_add_of_nonneg_left (marked_nonneg W nl))
  obtain ⟨i,hi,li⟩ := not_subset.mp a
  obtain ⟨j,hj,hj'⟩ := not_subset.mp b
  exact (W.ultra.subset_mono h sub).trans (span_join W.bottle_nn
    ((both _ hi).resolve_left (fun e => li e.1)).1
    ((both _ hj).resolve_right (fun e => hj' e.2)).2)

theorem RimPath.combine (R : RimPath C p q s) (k : Spoke T q z)
    {A : Finset (Fin n)} (h : A.Nonempty) (off : ∀ i ∈ A, i ≠ q)
    (l : HoldsOn C p (A.image (lclip q z))) (r : HoldsOn C p (A.image (rclip q z))) :
    HoldsOn C p A := by
  obtain ⟨f,g,fg,lip⟩ := R.split k
  apply (mul_le_mul_of_nonneg_left (clip_estimate C p h q z) ratio_pos.le).trans
  rw [mul_add]
  apply (add_le_add l r).trans
  apply le_steiner (h.image (vertex C))
  intro B t sub N
  obtain ⟨_,_,u,v,le⟩ := N.project_pair f g lip
  refine le_trans (add_le_add (u.steiner_le (C.weight p).nn ?_)
    (v.steiner_le (C.weight p).nn ?_)) le
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [← (fg i (off _ hi)).1]
    exact mem_image_of_mem _ (sub (mem_image_of_mem _ hi))
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [← (fg i (off _ hi)).2]
    exact mem_image_of_mem _ (sub (mem_image_of_mem _ hi))

theorem RimPath.initial (R : RimPath C p q s)
    (localBound : ∀ i j, Sector T q i j → ArcBound C p i j) (k : Spoke T q z)
    (A : Finset (Fin n)) (h : A.Nonempty)
    (range : ∀ i ∈ A, i ≠ q ∧ shiftIndex q i ≤ shiftIndex q z) : HoldsOn C p A := by
  induction z using WellFounded.induction (measure (shiftIndex q)).wf generalizing A with
  | h z ih =>
    by_cases e : z = s
    · subst z
      have sub (x : Fin n) (hx : x ∈ A) : x = s :=
        shift_inj (range _ hx).1 k.1 (le_antisymm (range _ hx).2 (R.first.least _ (range _ hx).1))
      have eq : A = {s} := by
        obtain ⟨i,hi⟩ := h
        exact eq_singleton_iff_unique_mem.mpr ⟨(sub i hi) ▸ hi,sub⟩
      subst A
      unfold HoldsOn marked
      rw [span_singleton (C.dist_weights p).bottle_nn,mul_zero]
      exact Pattern.nonneg ⟨T,C,_,singleton_nonempty s⟩ p
    have sz := (ccw_shift R.first.edge.1 k.1).mpr
      (lt_of_le_of_ne (R.first.least z k.1) fun h => e (shift_inj k.1 R.first.edge.1 h.symm))
    obtain ⟨i,l⟩ := k.before R.poly sz
    have ik := (l.ends R.poly).1
    have lt := shift_lt (l.ccw R.poly)
    apply R.combine ik h (fun x hx => (range _ hx).1)
    · apply ih i lt ik _ (h.image _)
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      by_cases ji : Arc q i j
      · rw [lclip,ite_eq_left ji]
        exact ⟨(range _ hj).1,(arc_le ik.1 (range _ hj).1).mp ji⟩
      · rw [lclip,ite_eq_right ji]
        exact ⟨ik.1,le_rfl⟩
    apply localBound _ _ l _ (h.image _)
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    by_cases ji : Arc q i j
    · rw [rclip,ite_eq_left ji];exact Arc.start _ _
    rw [rclip,ite_eq_right ji]
    exact (arc_lt (l.ccw R.poly)).mpr ⟨(range _ hj).1,
      (lt_of_not_ge (fun e => ji ((arc_le ik.1 (range _ hj).1).mpr e))).le,(range _ hj).2⟩

theorem RimPath.excludes (R : RimPath C p q s)
    (localBound : ∀ i j, Sector T q i j → ArcBound C p i j)
    (A : Finset (Fin n)) (h : A.Nonempty) (off : q ∉ A) : HoldsOn C p A := by
  let S := univ.filter (Spoke T q)
  obtain ⟨z,hz,hm⟩ := exists_max_image S (shiftIndex q)
    ⟨_,mem_filter.mpr ⟨mem_univ _,R.first.edge⟩⟩
  have k := (mem_filter.mp hz).2
  apply R.initial localBound k _ h
  intro i hi
  have ne : i ≠ q := by rintro rfl;exact off hi
  refine ⟨ne,?_⟩
  by_contra! h
  obtain ⟨x,l⟩ := k.after R.poly ((ccw_shift k.1 ne).mpr h)
  exact (not_le_of_gt (shift_lt (l.ccw R.poly))) (hm x (mem_filter.mpr ⟨mem_univ _,(l.ends R.poly).2⟩))

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}

variable {s : Fin n} {r : ℝ} {w : Point T}

/-! A closed subpolygon along a chord, including the case of
a single segment, with the other side projected onto that chord. -/

theorem Arc.inter (h : Arc a b i) (k : Arc b a i) : i = a ∨ i = b := by
  rcases h with e|e|e
  · exact .inl e
  · exact .inr e
  · exact (k.nrev e).elim

theorem Polygon.compress_arc (P : Polygon T) (C : Complex T) (p : Fin n → Plane)
    (h : Ccw q a b) (c : Chord T a b) :
    ∃ F : Compression n, Retention F (Arc a b) C p ∧
      ∀ i, Arc a b i → F.rep (F.code i) = i := by
  let S := univ.erase a
  obtain ⟨z,hz,hm⟩ := exists_max_image S (shiftIndex a)
    ⟨q,mem_erase.mpr ⟨h.ne,mem_univ _⟩⟩
  have za := (mem_erase.mp hz).1
  have bz := (ccw_shift h.next.ne.symm za).mpr
    ((shift_lt h.next).trans_le (hm q (mem_erase.mpr ⟨h.ne,mem_univ _⟩)))
  obtain ⟨F,(r : Run F b z b)⟩ := compress_run bz.next.ne (Arc.start b z)
  have both (i : Fin n) (l : Arc a b i) (u : Arc b z i) : i = b := bz.next.next.intersection l u
  have union (i : Fin n) : Arc a b i ∨ Arc b z i := by
    by_cases k : Arc a b i
    · exact .inl k
    have e := arc_other h.next.ne k
    exact .inr ((arc_lt bz).mpr ⟨e.next.ne,(shift_lt e.next.next).le,
      hm _ (mem_erase.mpr ⟨e.next.ne,mem_univ _⟩)⟩)
  have fix (i) (hi : Arc a b i) : F.rep (F.code i) = i := by
    by_cases k : Arc b z i
    · exact (r.inward k).trans (both _ hi k).symm
    exact r.exterior (arc_other bz.next.ne k)
  have rep (i : Fin F.k) : Arc a b (F.rep i) := by
    rcases union (F.rep i) with e|e
    · exact e
    have fe := r.inward e
    rw [F.section_eq] at fe
    rw [fe];exact Arc.stop _ _
  refine ⟨F,Projects.exact_keep ?_ C rep fix p,fix⟩
  intro t ht
  rcases P.sides c h.next.ne ht with k|k
  · exact ⟨t,ht,fun i hi => ⟨_,hi,k _ hi,rfl⟩⟩
  obtain ⟨u,hu,ua,ub⟩ := c
  refine ⟨u,hu,?_⟩
  intro i hi
  rcases union i with l|l
  · rcases l.inter (k _ hi) with rfl|rfl
    · exact ⟨_,ua,Arc.start _ _,rfl⟩
    · exact ⟨_,ub,Arc.stop _ _,rfl⟩
  · exact ⟨_,ub,Arc.stop _ _,(r.label l).symm⟩

theorem OnSide.kept (h : OnSide a b x₀) : Kept (Arc a b) x₀ := by
  intro i hi
  exact (h.support _ hi).imp_right Or.inl

theorem retract_chord (C : Complex T) (p : Fin n → Plane) (c : Chord T a b) (ne : a ≠ b) :
    ∃ f : Point T → Point T, (∀ x, Kept (Arc a b) x → f x = x) ∧
    (∀ x, Kept (Arc b a) x → OnSide a b (f x)) ∧
    ∀ x y, Kept (Arc b a) x → Kept (Arc b a) y → intrinsic p (f x) (f y) ≤ intrinsic p x y := by
  let g (x : Point T) := min (intrinsic p (vertex C a) x) (distances C p a b)
  have pick (x : Point T) : ∃ y : Point T, (Kept (Arc a b) x → y = x) ∧
      (Kept (Arc b a) x → OnSide a b y ∧ intrinsic p (vertex C a) y = g x) := by
    by_cases h : Kept (Arc a b) x
    · refine ⟨x,fun _ => rfl,?_⟩
      intro k
      have l : OnSide a b x := side_le h k ne
      refine ⟨l,(min_eq_left ?_).symm⟩
      exact (le_add_of_nonneg_right ((C.weight _).nn x (vertex C b))).trans_eq (l.add C c p)
    obtain ⟨y,u,v⟩ := c.at_length C p
      (le_min ((C.weight _).nn (vertex C a) x) ((C.dist_weights p).nn a b)) (min_le_right ..)
    exact ⟨y,fun k => (h k).elim,fun _ => ⟨u,v⟩⟩
  choose f hf using pick
  refine ⟨f,fun x => (hf _).1,fun x hx => ((hf x).2 hx).1,?_⟩
  intro x y hx hy
  obtain ⟨l,le⟩ := (hf x).2 hx
  obtain ⟨u,ue⟩ := (hf y).2 hy
  rw [l.collinear u C c,le,ue,abs_le]
  have dx := C.triangle p (vertex C a) y x
  have dy := C.triangle p (vertex C a) x y
  rw [(C.weight _).swap y x] at dx
  have nn := (C.weight p).nn x y
  unfold g
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem Projects.face_cost (h : Projects F T K) (P : Polygon T) (C : Complex T)
    (ht : t ∈ T) (hx : InFace t x₀.val) (hy : InFace t y₀.val) (p : Fin n → Plane) :
    intrinsic (F.placed p) (h.mapPoint P C x₀) (h.mapPoint P C y₀) =
      dist (dev (F.placed p) (spread F.code x₀.val)) (dev (F.placed p) (spread F.code y₀.val)) := by
  obtain ⟨u,hu,g⟩ := (plain F C).inside P h ht
  exact (h.connected P C).common hu (g _ hx) (g _ hy) _

theorem Retention.lip_chord (h : Retention F (Arc a b) C p) (P : Polygon T)
    (c : Chord T a b) (ne : a ≠ b) :
    ∃ f : Point T → Point (quotientFaces F T (Arc a b)),
      (∀ i, f (vertex C (F.rep i)) = vertex (h.proj.connected P C) i) ∧
      ∀ x y, intrinsic (F.placed p) (f x) (f y) ≤ intrinsic p x y := by
  obtain ⟨k,fix,side,lip⟩ := retract_chord C p c ne
  let f := h.proj.mapPoint P C ∘ k
  have D := h.proj.connected P C
  have step (t : Face (Fin n)) (ht : t ∈ T) (x y : Point T)
      (hx : InFace t x.val) (hy : InFace t y.val) :
      intrinsic (F.placed p) (f x) (f y) ≤ dist (Surface.dev p x.val) (Surface.dev p y.val) := by
    unfold f
    simp only [Function.comp_apply]
    rcases P.sides c ne ht with e|e
    · have l := within_kept e hx
      have r := within_kept e hy
      rw [fix x l,fix y r,h.proj.face_cost P C ht hx hy,h.dev l,h.dev r]
    have l := within_kept e hx
    have r := within_kept e hy
    have ka := side x l
    have kb := side y r
    obtain ⟨u,hu,ha,hb⟩ := c
    have mem (z : Point T) (km : OnSide a b z) : InFace u z.val := by
      obtain ⟨s,h1,h2,e⟩ := km
      rw [e];exact ha.seam_in hb h1 h2
    rw [h.proj.face_cost P C hu (mem _ ka) (mem _ kb),h.dev ka.kept,h.dev kb.kept]
    exact (C.short p _ _).trans ((lip _ _ l r).trans_eq (C.common ht hx hy p))
  refine ⟨f,?_,?_⟩
  · intro i
    rw [show f (vertex C (F.rep i)) = h.proj.mapPoint P C (vertex C (F.rep i)) from
      congrArg (h.proj.mapPoint P C) (fix _ (in_arc_vertex C (h.reps i)))]
    exact Subtype.ext ((spread_atom _ _).trans (by rw [F.section_eq];rfl))
  intro x y
  apply C.lower
  intro l N
  induction N with
  | stay => exact ((D.weight _).self _).le
  | @step x y z r t ht hx hy _ ih =>
    exact (D.triangle _ (f x) (f y) (f z)).trans (add_le_add (step _ ht _ _ hx hy) ih)

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}

variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}

open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}

variable {s : Fin n} {r : ℝ} {w : Point T}

/-! The marked inequality for triangulated polygonal disks.
It suffices for compactness to exclude an unmarked vertex extreme
in the development. The proof does not need global uniqueness of
geodesics or a classification of surfaces. -/

theorem Polygon.subarc (P : Polygon T) (C : Complex T) (pos : Positive T p)
    (ih : ∀ k < n, ¬ (polygons.family k).fails) (sec : Sector T q a b) :
    ArcBound C p a b := by
  obtain ⟨F,h,fix⟩ := P.compress_arc C p (sec.ccw P) sec.base
  have D := h.proj.connected P C
  have good : AllMarks (intrinsic (F.placed p)) (vertex D) := by
    have ass : Assembly polygons n (intrinsic (F.placed p)) (vertex D) := by
      rcases le_or_gt F.k 2 with sm|large
      · exact .small (D.weight _) (D.triangle _) _ (by simpa using sm)
      exact polygon_assembly F.smaller (h.proj.polygon P large) D
        (h.oriented P (fun t ht => (pos t ht).le) large) ⟨0,by omega⟩
    exact ass.good ih
  obtain ⟨f,verts,lip⟩ := h.lip_chord P sec.base (sec.ccw P).next.ne
  intro A ha within
  have sub := remove_cap (C.weight p) (D.weight (F.placed p)) (v := vertex C)
    f lip F.rep (h.reverse D) verts good (ha.image F.code)
  have he : (A.image F.code).image F.rep = A := by
    rw [image_image,show A.image (F.rep ∘ F.code) = A.image id from
      image_congr (fun i hi => fix i (within i hi)),image_id]
  rw [he] at sub
  exact sub

theorem support_of_max (p : Fin n → Plane) (o : Plane)
    (h : ∀ i, dist o (p i) ≤ dist o (p q)) : SupportVertex p q := by
  refine ⟨o - p q,?_⟩
  intro i hi
  have idn := norm_sub_sq_real (o - p q) (p i - p q)
  rw [sub_sub_sub_cancel_right] at idn
  have le := h i
  rw [dist_eq_norm,dist_eq_norm] at le
  have lt := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi))
  nlinarith only [idn,lt,le,norm_nonneg (o - p i)]

theorem unmarked_extreme {I : Pattern (Fin n)} (P : Polygon I.faces)
    (pos : Positive I.faces p) (ih : ∀ k < n, ¬ (polygons.family k).fails)
    (bad : I.bad p) (h : SupportVertex p q) : q ∈ I.marks := by
  by_contra off
  obtain ⟨J,U,hp,hb,eq,taut⟩ := P.thin pos h bad
  obtain ⟨a,first⟩ := U.first J.connected q
  have R : RimPath J.connected p q a := ⟨U,hp,taut,first⟩
  exact (not_le_of_gt hb) (R.excludes (fun _ _ => U.subarc J.connected hp ih) J.marks J.ne
    (by rwa [eq]))

theorem polygon_bounded (ih : ∀ k < n, ¬ (polygons.family k).fails) :
    (polygons.family n).bounded := by
  refine ⟨2,?_⟩
  intro I p ok bad hn
  obtain ⟨J,ho,hb,_,hs,_,pos⟩ := polygon_regular_counterexample ih ok bad
  obtain ⟨i,hi⟩ := J.ne
  obtain ⟨j,hj⟩ := polygons.anchor (I := J) ho
  obtain ⟨q,_,hm⟩ := exists_max_image univ (fun x => dist (p i) (p x)) ⟨i,mem_univ i⟩
  have h : ∀ x, dist (p i) (p x) ≤ dist (p i) (p q) := fun x => hm x (mem_univ x)
  have mark := unmarked_extreme ho.1.1 pos ih hb (support_of_max p (p i) h)
  have bound : dist (p i) (p q) ≤ 1 :=
    (J.connected.develop p _ _).trans ((J.diameter p hi mark).trans (hs.le.trans hn))
  rw [← dist_zero_right,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)]
  intro k
  change dist (p k) 0 ≤ 2
  rw [← hj,dist_comm]
  exact (dist_triangle_left _ _ (p i)).trans (by linarith only [h j,h k,bound])

theorem polygons_no_failure (n : ℕ) : ¬ (polygons.family n).fails := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro bad
    obtain ⟨I,p,ok,hb,st,flat⟩ := polygons.final_failure (polygon_bounded ih) bad
    exact (not_le_of_gt hb) ((polygons_collapse n I p ok st flat).good ih I.marks I.ne)

/-- The marked disk inequality for a finite polygon triangulation.
The triangles can be flat and the development need not be injective. -/
theorem Polygon.all_marks (P : Polygon T) (C : Complex T) (o : Oriented T p) :
    AllMarks (intrinsic p) (vertex C) := by
  intro A ha
  let i := ha.choose
  have ass := polygon_assembly (Nat.lt_succ_self n) P C o i
  exact ass.good (fun k _ => polygons_no_failure k) A ha

theorem marked_polygon (P : Polygon T) (C : Complex T) (o : Oriented T p)
    (A : Finset (Fin n)) (ha : A.Nonempty) :
    (Real.sqrt 3 / 2) * marked (distances C p) A ≤ cost C p A :=
  P.all_marks C o A ha

end GilbertPollak.Surface
end

noncomputable section
namespace GilbertPollak
open Finset Surface
open scoped Classical

theorem plane_of_polygon_lift (lift : PlaneLift polygons.family) : PlaneInequality := by
  by_contra h
  obtain ⟨P,bad⟩ := least_failure h
  obtain ⟨n,T,C,p,q,ok,e,short,Q,contains,N⟩ := lift P bad
  have hn : (univ : Finset (Fin n)).Nonempty :=
    image_nonempty.mp (e.symm ▸ bad.ne : (univ.image q).Nonempty)
  have poly : Polygon T := ok.1.1
  have he := develop_bound (vertex C) hn (C.weight p) q short Q _ N contains
    (poly.all_marks C ok.2.2 _ hn)
  rw [e] at he
  exact (not_le_of_gt bad.fails) he

theorem graph_ratio_of_contours (h : polygons.Contours) : graphRatio = Real.sqrt 3 / 2 :=
  graphRatio_eq.trans (ratio_iff.mpr
    (plane_of_polygon_lift (Layouts.lift (Layouts.filling_of_contours h))))

end GilbertPollak
end
