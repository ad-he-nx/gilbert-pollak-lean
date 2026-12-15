module

public import GilbertPollak.Crossing

@[expose] public section

/-!
## Replacing a group of faces

A patch has the intrinsic metric of its developed image. The map off the
patch is the identity in barycentric coordinates. On its intersection
with the remaining faces it is also the identity. No injectivity inside
a collapsed patch is needed.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {C : Complex T} {D : Complex U} {p : V → Plane}
    {A B : Set (V → ℝ)}

def Carried (T : Finset (Face V)) (x : V → ℝ) := ∃ t ∈ T, InFace t x

structure Patch (C : Complex T) (p : V → Plane) (S : Finset (Face V))
    (A : Set (V → ℝ)) : Prop where
  fixed : S ⊆ T
  faces : ∀ t ∈ T, t ∈ S ∨ ∀ x, InFace t x → x ∈ A
  lives : ∀ x ∈ A, Carried T x
  exact_dist : ∀ x y : Point T, x.val ∈ A → y.val ∈ A →
    intrinsic p x y = dist (dev p x.val) (dev p y.val)

def Interface (S : Finset (Face V)) (x : V → ℝ) := Carried S x ∨ ∃ i, x = atom i

theorem Patch.transfer (K : Patch C p S A) (L : Patch D p S B)
    (boundary : ∀ x, Interface S x → x ∈ A → x ∈ B)
    (cover : ∀ x ∈ A, ∃ y ∈ B, dev p y = dev p x) :
    ∃ f : Point T → Point U, (∀ i, f (vertex C i) = vertex D i) ∧
      ∀ x y, intrinsic p (f x) (f y) ≤ intrinsic p x y := by
  have pick (x : Point T) : ∃ y : Point U, dev p y.val = dev p x.val ∧
      (Interface S x.val → y.val = x.val) ∧ (x.val ∈ A → y.val ∈ B) := by
    by_cases h : Interface S x.val
    · have h' : Carried U x.val := by
        rcases h with ⟨t,ht,htx⟩|⟨i,e⟩
        · exact ⟨t,L.fixed ht,htx⟩
        · rw [e];exact D.labels i
      exact ⟨⟨x.val,h'⟩,rfl,fun _ => rfl,boundary _ h⟩
    obtain ⟨t,ht,htx⟩ := x.property
    have ha := ((K.faces t ht).resolve_left fun e => h (.inl ⟨t,e,htx⟩)) x.val htx
    obtain ⟨y,hy,he⟩ := cover _ ha
    exact ⟨⟨y,L.lives _ hy⟩,he,fun hh => (h hh).elim,fun _ => hy⟩
  choose f hf using pick
  have step {t : Face V} (ht : t ∈ T) (x y : Point T)
      (hx : InFace t x.val) (hy : InFace t y.val) :
      intrinsic p (f x) (f y) = dist (dev p x.val) (dev p y.val) := by
    rw [← (hf x).1,← (hf y).1]
    rcases K.faces t ht with h|h
    · apply D.common (L.fixed h)
      · rw [(hf x).2.1 (.inl ⟨_,h,hx⟩)];exact hx
      · rw [(hf y).2.1 (.inl ⟨_,h,hy⟩)];exact hy
    · exact L.exact_dist _ _ ((hf x).2.2 (h _ hx)) ((hf y).2.2 (h _ hy))
  refine ⟨f,fun i => Subtype.ext ((hf (vertex C i)).2.1 (.inr ⟨i,rfl⟩)),?_⟩
  intro x y
  apply C.lower
  intro l N
  induction N with
  | stay => exact ((D.weight p).self _).le
  | @step a b c r t ht ha hb _ ih =>
    apply (D.triangle p (f a) (f b) (f c)).trans
    rw [step ht a b ha hb]
    exact add_le_add le_rfl ih

theorem Patch.invariant (K : Patch C p S A) (L : Patch D p S B)
    (boundary : ∀ x, Interface S x → (x ∈ A ↔ x ∈ B))
    (image : dev p '' A = dev p '' B) :
    distances C p = distances D p ∧
      ∀ P : Finset V, P.Nonempty → cost C p P = cost D p P := by
  obtain ⟨f,hf,lf⟩ := K.transfer L (fun x hx => (boundary x hx).mp)
    (fun x hx => by
      have h : dev p x ∈ dev p '' B := by rw [← image];exact ⟨x,hx,rfl⟩
      exact h)
  obtain ⟨g,hg,lg⟩ := L.transfer K (fun x hx => (boundary x hx).mpr)
    (fun x hx => by
      have h : dev p x ∈ dev p '' A := by rw [image];exact ⟨x,hx,rfl⟩
      exact h)
  constructor
  · funext i j
    have a := lf (vertex C i) (vertex C j)
    have b := lg (vertex D i) (vertex D j)
    rw [hf,hf] at a
    rw [hg,hg] at b
    exact le_antisymm b a
  · intro P hp
    have a := steiner_map (D.weight p) f lf (hp.image (vertex C))
    have b := steiner_map (C.weight p) g lg (hp.image (vertex D))
    rw [image_image,show f ∘ vertex C = vertex D by funext i; exact hf i] at a
    rw [image_image,show g ∘ vertex D = vertex C by funext i; exact hg i] at b
    exact le_antisymm b a

end GilbertPollak.Surface
end

/-!
## A subdivision at a point of the base

These identities hold even when the apex is on the base, and even when
the new diagonal has length zero.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical

def mix3 (a b d : Plane) (x y : ℝ) := (1-x-y) • a + x • b + y • d

def hull3 (a b d : Plane) : Set Plane :=
  {z | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ z = mix3 a b d x y}

theorem flat_hull {a b c d : Plane} {s : ℝ} (hc : c = interp a b s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : hull3 a b c ⊆ hull3 a b d := by
  rintro _ ⟨x,y,hx,hy,hxy,rfl⟩
  refine ⟨x+y*s,0,by positivity,le_rfl,by nlinarith,?_⟩
  rw [hc];unfold mix3 interp;module

theorem split_hull {a b c d : Plane} {s : ℝ} (hc : c = interp a b s)
    (hs : 0 < s) (hs' : s < 1) : hull3 c a d ∪ hull3 c b d = hull3 a b d := by
  ext z
  constructor
  · rintro (⟨x,y,hx,hy,hxy,rfl⟩|⟨x,y,hx,hy,hxy,rfl⟩)
    · have h : 0 ≤ 1-x-y := by linarith
      refine ⟨(1-x-y)*s,y,by positivity,hy,by nlinarith,?_⟩
      rw [hc];unfold mix3 interp;module
    · have h : 0 ≤ 1-x-y := by linarith
      refine ⟨x+(1-x-y)*s,y,by positivity,hy,by nlinarith,?_⟩
      rw [hc];unfold mix3 interp;module
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    rcases le_total x ((1-y)*s) with h|h
    · let u := x / s
      have hu : 0 ≤ u := by unfold u; positivity
      have he : u*s = x := div_mul_cancel₀ _ hs.ne'
      have hl : u ≤ 1-y := (div_le_iff₀ hs).mpr h
      left
      refine ⟨1-y-u,y,by linarith,hy,by linarith,?_⟩
      rw [hc,← he]
      unfold mix3 interp
      module
    · let u := (1-x-y)/(1-s)
      have hd : 0 < 1-s := by linarith
      have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
      have he : u*(1-s) = 1-x-y := div_mul_cancel₀ _ hd.ne'
      have hl : u ≤ 1-y := (div_le_iff₀ hd).mpr (by linarith)
      right
      refine ⟨1-y-u,y,by linarith,hy,by linarith,?_⟩
      rw [hc,show x = 1-y-u*(1-s) by linarith only [he]]
      unfold mix3 interp
      module

/-- A segment between the two new faces always meets the new diagonal,
including when the development is collinear. -/
theorem split_hit {a b c d x y : Plane} {s : ℝ} (hc : c = interp a b s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hx : x ∈ hull3 c a d) (hy : y ∈ hull3 c b d) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ dist x (interp c d r) + dist (interp c d r) y = dist x y := by
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := hx
  obtain ⟨k,l,hk,hl,hkl,rfl⟩ := hy
  let f := fun t : ℝ => (1-t)*i*s - t*k*(1-s)
  have f0 : 0 ≤ f 0 := by simp [f];exact mul_nonneg hi hs
  have f1 : f 1 ≤ 0 := by simpa [f] using mul_nonneg hk (sub_nonneg.mpr hs')
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨f1,f0⟩)
  let r := (1-t)*j+t*l
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hr : r ≤ 1 := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_left (show j ≤ 1 by linarith) h,
      mul_le_mul_of_nonneg_left (show l ≤ 1 by linarith) ht]
  refine ⟨r,by unfold r; positivity,hr,interp_between ?_ ht ht'⟩
  calc
    _ = interp (mix3 c a d i j) (mix3 c b d k l) t + f t • (b-a) := by
      rw [hc];unfold f r mix3 interp;module
    _ = _ := by rw [he,zero_smul,add_zero]

end GilbertPollak.Surface
end

/-!
## Metrics of two adjacent faces, before and after a flip
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T S : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {a b c d : V} {s : ℝ} {t u : Face V}

def faceSet (t : Face V) := {x | InFace t x}

def double (t u : Face V) := faceSet t ∪ faceSet u

theorem face_image (p : V → Plane) (a b c : V) :
    dev p '' faceSet (a,b,c) = hull3 (p a) (p b) (p c) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,y,hx,hy,hxy,rfl⟩,rfl⟩
    exact ⟨x,y,hx,hy,hxy,dev_blend _ _ _ _⟩
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    exact ⟨_,⟨x,y,hx,hy,hxy,rfl⟩,dev_blend _ _ _ _⟩

theorem InFace.hull {x : V → ℝ} (h : InFace (a,b,c) x) (p : V → Plane) :
    dev p x ∈ hull3 (p a) (p b) (p c) := by
  rw [← face_image]
  exact ⟨x,h,rfl⟩

theorem flip_image (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1) :
    dev p '' double (a,b,c) (a,b,d) = dev p '' double (c,a,d) (c,b,d) := by
  simp only [double,Set.image_union,face_image]
  rw [split_hull hc hs hs', Set.union_eq_self_of_subset_left (flat_hull hc hs.le hs'.le)]

/-- Membership of each of the two faces ignores the tuple order. -/
structure PairIn (T S : Finset (Face V)) (t u : Face V) : Prop where
  fixed : S ⊆ T
  faces : ∀ v ∈ T, v ∈ S ∨ ∀ x, InFace v x → x ∈ double t u
  left : ∃ v ∈ T, faceSet v = faceSet t
  right : ∃ v ∈ T, faceSet v = faceSet u

omit [Fintype V] in
theorem PairIn.lives (K : PairIn T S t u) : ∀ x ∈ double t u, Carried T x := by
  intro x hx
  rcases hx with h|h
  · obtain ⟨v,hv,e⟩ := K.left
    exact ⟨v,hv,show x ∈ faceSet v by rwa [e]⟩
  · obtain ⟨v,hv,e⟩ := K.right
    exact ⟨v,hv,show x ∈ faceSet v by rwa [e]⟩

theorem Complex.on_face (C : Complex T) {x y : Point T}
    (ht : ∃ v ∈ T, faceSet v = faceSet t) (hx : InFace t x.val) (hy : InFace t y.val) :
    intrinsic p x y = dist (dev p x.val) (dev p y.val) := by
  obtain ⟨v,hv,e⟩ := ht
  exact C.common hv (show x.val ∈ faceSet v by rw [e];exact hx)
    (show y.val ∈ faceSet v by rw [e];exact hy) _

theorem PairIn.patch (C : Complex T) (K : PairIn T S t u)
    (meet : ∀ x ∈ faceSet t, ∀ y ∈ faceSet u, ∃ z ∈ faceSet t ∩ faceSet u,
      dist (dev p x) (dev p z) + dist (dev p z) (dev p y) = dist (dev p x) (dev p y)) :
    Patch C p S (double t u) := by
  have pair (x y : Point T) (hx : x.val ∈ faceSet t) (hy : y.val ∈ faceSet u) :
      intrinsic p x y = dist (dev p x.val) (dev p y.val) := by
    obtain ⟨z,⟨hz,hz'⟩,he⟩ := meet _ hx _ hy
    let m : Point T := ⟨z,K.lives z (.inl hz)⟩
    have hh := C.triangle p x m y
    rw [C.on_face (x := x) (y := m) K.left hx hz,C.on_face (x := m) (y := y) K.right hz' hy] at hh
    exact le_antisymm (hh.trans_eq he) (C.short p x y)
  refine ⟨K.fixed,K.faces,K.lives,?_⟩
  intro x y hx hy
  rcases hx with h|h <;> rcases hy with k|k
  · exact C.on_face K.left h k
  · exact pair _ _ h k
  · rw [(C.weight p).swap,dist_comm];exact pair _ _ k h
  · exact C.on_face K.right h k

omit [Fintype V] in
theorem base_in {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    InFace (a,b,c) (seam a b r) := by
  refine ⟨r,0,hr,le_rfl,by linarith,?_⟩
  funext k;simp [seam,blend]

omit [Fintype V] in
theorem outer_in {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    InFace (a,b,c) (seam a c r) := by
  refine ⟨0,r,le_rfl,hr,by linarith,?_⟩
  funext k;simp [seam,blend]

theorem PairIn.old_patch (C : Complex T) (K : PairIn T S (a,b,c) (a,b,d))
    (hc : p c = interp (p a) (p b) s) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Patch C p S (double (a,b,c) (a,b,d)) := by
  apply K.patch
  rintro _ ⟨i,j,hi,hj,hij,rfl⟩ y _
  let r := i+j*s
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r;nlinarith
  refine ⟨seam a b r,⟨base_in hr hr',base_in hr hr'⟩,?_⟩
  have e : dev p (blend (a,b,c) i j) = dev p (seam a b r) := by
    rw [dev_blend,dev_seam]
    change (1-i-j) • p a + i • p b + j • p c = _
    rw [hc];unfold interp r;module
  rw [e,dist_self,zero_add]

theorem PairIn.new_patch (C : Complex T) (K : PairIn T S (c,a,d) (c,b,d))
    (hc : p c = interp (p a) (p b) s) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Patch C p S (double (c,a,d) (c,b,d)) := by
  apply K.patch
  intro x hx y hy
  obtain ⟨r,hr,hr',he⟩ := split_hit hc hs hs' (InFace.hull hx p) (InFace.hull hy p)
  refine ⟨seam c d r,⟨outer_in hr hr',outer_in hr hr'⟩,?_⟩
  rwa [dev_seam]

end GilbertPollak.Surface
end

/-!
## The diagonal flip preserves the intrinsic distances and Steiner cost
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {C : Complex T} {D : Complex U} {p : V → Plane} {a b c d : V} {s : ℝ} {t : Face V}

theorem InFace.reassign {x : V → ℝ} (hx : InFace t x)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sub : ∀ i, x i ≠ 0 → i = a ∨ i = b ∨ i = c) : InFace (a,b,c) x := by
  have ht := hx.total
  rw [← sum_subset (subset_univ ({a,b,c} : Finset V)) (by
    intro k _ h
    exact not_ne_iff.mp fun hh => h (by simpa using sub _ hh))] at ht
  rw [sum_insert (by simp [ab,ac]),sum_pair bc] at ht
  refine ⟨x b,x c,hx.coord b,hx.coord c,by linarith [hx.coord a],?_⟩
  funext k
  by_cases a' : k = a
  · simp [a',blend,atom,ab,ac];linarith
  by_cases b' : k = b
  · simp [b',blend,atom,ab.symm,bc]
  by_cases c' : k = c
  · simp [c',blend,atom,ac.symm,bc.symm]
  have h : x k = 0 := not_ne_iff.mp fun hh => (sub _ hh).elim a' (fun h => h.elim b' c')
  simp [blend,atom,a',b',c',h]

def Missing (S : Finset (Face V)) (a b : V) := ∀ t ∈ S, Has t a → ¬ Has t b

omit [Fintype V] in
theorem Interface.zero {x : V → ℝ} (h : Interface S x) (ab : a ≠ b) (m : Missing S a b) :
    x a = 0 ∨ x b = 0 := by
  by_contra! hne
  rcases h with ⟨t,ht,htx⟩|⟨i,rfl⟩
  · exact m _ ht (htx.support hne.1) (htx.support hne.2)
  · by_cases e : a = i
    · exact hne.2 (by simp [atom,← e,ab.symm])
    · exact hne.1 (by simp [atom,e])

structure Quad (S : Finset (Face V)) (a b c d : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  old : Missing S a b
  new : Missing S c d

theorem Quad.boundary (Q : Quad S a b c d) (x : V → ℝ) (hx : Interface S x) :
    x ∈ double (a,b,c) (a,b,d) ↔ x ∈ double (c,a,d) (c,b,d) := by
  have avoid {i k : V} (hi : x i = 0) (hk : x k ≠ 0) : k ≠ i := by
    rintro rfl; exact hk hi
  constructor
  · intro h
    obtain ⟨v,hv,sub⟩ : ∃ v, InFace v x ∧ ∀ k, x k ≠ 0 →
        k = a ∨ k = b ∨ k = c ∨ k = d := by
      rcases h with h|h
      · refine ⟨(a,b,c),h,fun k hk => ?_⟩
        have : k = a ∨ k = b ∨ k = c := InFace.support h hk
        tauto
      · refine ⟨(a,b,d),h,fun k hk => ?_⟩
        have : k = a ∨ k = b ∨ k = d := InFace.support h hk
        tauto
    rcases hx.zero Q.ab Q.old with e|e
    · right
      apply hv.reassign Q.bc.symm Q.cd Q.bd
      intro k hk
      have h := sub k hk
      have ne := avoid e hk
      tauto
    · left
      apply hv.reassign Q.ac.symm Q.cd Q.ad
      intro k hk
      have h := sub k hk
      have ne := avoid e hk
      tauto
  · intro h
    obtain ⟨v,hv,sub⟩ : ∃ v, InFace v x ∧ ∀ k, x k ≠ 0 →
        k = a ∨ k = b ∨ k = c ∨ k = d := by
      rcases h with h|h
      · refine ⟨(c,a,d),h,fun k hk => ?_⟩
        have : k = c ∨ k = a ∨ k = d := InFace.support h hk
        tauto
      · refine ⟨(c,b,d),h,fun k hk => ?_⟩
        have : k = c ∨ k = b ∨ k = d := InFace.support h hk
        tauto
    rcases hx.zero Q.cd Q.new with e|e
    · right
      apply hv.reassign Q.ab Q.ad Q.bd
      intro k hk
      have h := sub k hk
      have ne := avoid e hk
      tauto
    · left
      apply hv.reassign Q.ab Q.ac Q.bc
      intro k hk
      have h := sub k hk
      have ne := avoid e hk
      tauto

theorem flip_invariant (C : Complex T) (D : Complex U) (Q : Quad S a b c d)
    (old : PairIn T S (a,b,c) (a,b,d)) (new : PairIn U S (c,a,d) (c,b,d))
    (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1) :
    distances C p = distances D p ∧
      ∀ P : Finset V, P.Nonempty → cost C p P = cost D p P :=
  (old.old_patch C hc hs.le hs'.le).invariant (new.new_patch D hc hs.le hs'.le)
    Q.boundary (flip_image hc hs hs')

end GilbertPollak.Surface
end

/-!
## A decreasing weight for flips

Each flat face contributes its perimeter. Nonflat faces contribute
zero. This also handles two collinear faces with the same longest side.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {t u : Face V} {p : V → Plane} {a b c d : V}

def charge (p : V → Plane) (t : Face V) :=
  if area p t = 0 then dist (p t.1) (p t.2.1) + dist (p t.2.1) (p t.2.2) +
    dist (p t.2.2) (p t.1) else 0

def penalty (p : V → Plane) (T : Finset (Face V)) := ∑ t ∈ T, charge p t

def Cyclic (t : Face V) (a b c : V) :=
  t = (a,b,c) ∨ t = (b,c,a) ∨ t = (c,a,b)

def CutPair (T S : Finset (Face V)) (a b c d : V) :=
  ∃ v w, v ≠ w ∧ v ∉ S ∧ w ∉ S ∧ T = insert v (insert w S) ∧
    Cyclic v a b c ∧ Cyclic w b a d

omit [DecidableEq V] [Fintype V] in
theorem Cyclic.area_eq (h : Cyclic t a b c) (p : V → Plane) :
    area p t = turn (p a) (p b) (p c) := by
  rcases h with rfl|rfl|rfl
  · rfl
  · exact (turn_rotate _ _ _).symm
  · exact turn_rotate _ _ _

omit [DecidableEq V] [Fintype V] in
theorem Cyclic.charge_eq (h : Cyclic t a b c) (p : V → Plane) :
    charge p t = charge p (a,b,c) := by
  unfold charge
  rw [h.area_eq,show area p (a,b,c) = turn (p a) (p b) (p c) by rfl]
  split
  · rcases h with rfl|rfl|rfl <;> dsimp <;> ring
  · rfl

theorem face_eq_of_vertices (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ∀ i, Has t i ↔ Has (a,b,c) i) : faceSet t = faceSet (a,b,c) := by
  ext x
  constructor
  · intro hx
    exact InFace.reassign hx ab ac bc fun i hi => (h i).mp (InFace.support hx hi)
  · intro hx
    have d1 := (h a).mpr (.inl rfl)
    have d2 := (h b).mpr (.inr (.inl rfl))
    have d3 := (h c).mpr (.inr (.inr rfl))
    unfold Has at d1 d2 d3
    have ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
      rcases d1 with rfl|rfl|rfl <;> rcases d2 with rfl|rfl|rfl <;>
        rcases d3 with rfl|rfl|rfl <;>
        first | contradiction
              | constructor <;> [skip; constructor] <;> first | assumption | exact Ne.symm (by assumption)
    exact InFace.reassign hx ht.1 ht.2.1 ht.2.2 fun i hi => (h i).mpr (InFace.support hx hi)

omit [DecidableEq V] [Fintype V] in
theorem Cyclic.has (h : Cyclic t a b c) (i : V) : Has t i ↔ i = a ∨ i = b ∨ i = c := by
  rcases h with rfl|rfl|rfl <;> simp only [Has] <;> tauto

omit [Fintype V] in
theorem pairOfEdit {v w : Face V} (e : T = insert v (insert w S))
    (l : faceSet v = faceSet t) (r : faceSet w = faceSet u) : PairIn T S t u := by
  subst T
  refine ⟨by intro z hz;simp [hz],?_,⟨v,by simp,l⟩,⟨w,by simp,r⟩⟩
  intro z hz
  simp only [mem_insert] at hz
  rcases hz with rfl|rfl|h
  · exact .inr fun x hx => .inl (show x ∈ faceSet t by rw [← l];exact hx)
  · exact .inr fun x hx => .inr (show x ∈ faceSet u by rw [← r];exact hx)
  · exact .inl h

theorem CutPair.old_pair (K : CutPair T S a b c d) (Q : Quad S a b c d) :
    PairIn T S (a,b,c) (a,b,d) := by
  obtain ⟨v,w,_,_,_,e,l,r⟩ := K
  refine pairOfEdit e (face_eq_of_vertices Q.ab Q.ac Q.bc l.has) ?_
  apply face_eq_of_vertices Q.ab Q.ad Q.bd
  intro i
  rw [r.has]
  simp only [Has]; tauto

theorem CutPair.new_pair (K : CutPair U S c d b a) (Q : Quad S a b c d) :
    PairIn U S (c,a,d) (c,b,d) := by
  obtain ⟨v,w,_,_,_,e,l,r⟩ := K
  rw [insert_comm] at e
  apply pairOfEdit e
  · apply face_eq_of_vertices Q.ac.symm Q.cd Q.ad
    intro i;rw [r.has];simp only [Has];tauto
  · apply face_eq_of_vertices Q.bc.symm Q.cd Q.bd
    intro i;rw [l.has];simp only [Has];tauto

omit [Fintype V] in
theorem CutPair.cost (K : CutPair T S a b c d) (p : V → Plane) :
    penalty p T = charge p (a,b,c) + (charge p (b,a,d) + penalty p S) := by
  obtain ⟨v,w,ne,hv,hw,rfl,l,r⟩ := K
  unfold penalty
  rw [sum_insert (by simp [ne,hv]),sum_insert hw,l.charge_eq,r.charge_eq]

end GilbertPollak.Surface
end

/-!
## Strict descent for the local operation
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {t u : Face V} {p : V → Plane} {a b c d : V}

theorem split_turn {A B C D : Plane} {s : ℝ} (h : C = interp A B s) :
    turn A B C = 0 ∧ turn C D B = (1-s) * turn B A D ∧
    turn D C A = s * turn B A D := by
  rw [h]
  simp [interp,turn,cross]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem interior_short {A B C D : Plane} {s t : ℝ} (hc : C = interp A B s)
    (hd : D = interp A B t) (hab : A ≠ B) (hs : 0 < s) (hs' : s < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : dist C D < dist A B := by
  rw [hc,hd,interp_dist]
  exact mul_lt_of_lt_one_left (dist_pos.mpr hab) (abs_lt.mpr ⟨by linarith,by linarith⟩)

def Flip (T U : Finset (Face V)) (p : V → Plane) : Prop :=
  ∃ (S : Finset (Face V)) (a b c d : V) (s : ℝ), Quad S a b c d ∧
    CutPair T S a b c d ∧ CutPair U S c d b a ∧ p a ≠ p b ∧
    p c = interp (p a) (p b) s ∧ 0 < s ∧ s < 1 ∧
    (turn (p b) (p a) (p d) = 0 →
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ p d = interp (p a) (p b) t)

theorem Flip.metric (h : Flip T U p) (C : Complex T) (D : Complex U) :
    distances C p = distances D p ∧
      ∀ P : Finset V, P.Nonempty → cost C p P = cost D p P := by
  obtain ⟨_,_,_,_,_,_,Q,old,new,_,hc,hs,hs',_⟩ := h
  exact flip_invariant C D Q (old.old_pair Q) (new.new_pair Q) hc hs hs'

omit [Fintype V] in
theorem Flip.oriented (h : Flip T U p) (K : Oriented T p) : Oriented U p := by
  obtain ⟨S,a,b,c,d,s,_,⟨v,w,_,_,_,e,_,ow⟩,⟨j,k,_,_,_,e',nj,nk⟩,_,hc,hs,hs',_⟩ := h
  obtain ⟨_,eq,eq'⟩ := split_turn (D := p d) hc
  have hw := K w (by rw [e];simp)
  rw [ow.area_eq] at hw
  intro t ht
  rw [e',mem_insert,mem_insert] at ht
  rcases ht with rfl|rfl|ht
  · rw [nj.area_eq,eq]
    exact mul_nonneg (by linarith) hw
  · rw [nk.area_eq,eq']
    exact mul_nonneg hs.le hw
  · exact K _ (by rw [e];simp [ht])

omit [Fintype V] in
theorem Flip.decrease (h : Flip T U p) : penalty p U < penalty p T := by
  obtain ⟨S,a,b,c,d,s,_,old,new,hab,hc,hs,hs',extra⟩ := h
  obtain ⟨zero,eq,eq'⟩ := split_turn (D := p d) hc
  have hab' := dist_pos.mpr hab
  rw [old.cost,new.cost]
  simp only [charge,area,zero,eq,eq',ite_true]
  by_cases flat : turn (p b) (p a) (p d) = 0
  · obtain ⟨t,ht,ht',hd⟩ := extra flat
    have le := interior_short hc hd hab hs hs' ht ht'
    simp only [flat,mul_zero,ite_true]
    rw [dist_comm (p d) (p c),dist_comm (p b) (p a)]
    linarith only [le]
  · have ne : 1-s ≠ 0 := by linarith
    simp only [flat,ite_false,ite_eq_right (mul_ne_zero ne flat),ite_eq_right (mul_ne_zero hs.ne' flat)]
    linarith only [hab',dist_nonneg (x := p b) (y := p c),dist_nonneg (x := p c) (y := p a)]

end GilbertPollak.Surface
end

/-!
## Elimination of all available flat-face flips
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
namespace Layouts
variable {L : Layouts} {n : ℕ} {I : Pattern (Fin n)} {p : Fin n → Plane}

def Stuck (L : Layouts) (I : Pattern (Fin n)) (p : Fin n → Plane) :=
  ∀ U, Complex U → L.use n U → ¬ Flip I.faces U p

theorem flip_maximum (H : (L.family n).Maximum I p)
    {U} (D : Complex U) (hu : L.use n U) (h : Flip I.faces U p) :
    (L.family n).Maximum ⟨U,D,I.marks,I.ne⟩ p := by
  obtain ⟨e,g⟩ := h.metric I.connected D
  apply H.replace ⟨hu,H.ok.2.1,h.oriented H.ok.2.2⟩
  · exact (g I.marks I.ne).symm.trans H.norm
  · change marked (distances I.connected p) I.marks ≤ marked (distances D p) I.marks
    rw [e]
  · exact le_rfl
  · exact le_rfl

theorem final_maximum (H : (L.family n).Maximum I p) :
    ∃ J : Pattern (Fin n), (L.family n).Maximum J p ∧ L.Stuck J p ∧
      ∃ t ∈ J.faces, area p t = 0 := by
  let : Fintype (Pattern (Fin n)) := Fintype.ofFinite _
  let A := univ.filter (fun K : Pattern (Fin n) => (L.family n).Maximum K p)
  have hn : A.Nonempty := ⟨I,mem_filter.mpr ⟨mem_univ _,H⟩⟩
  obtain ⟨J,hj,hm⟩ := exists_min_image A (fun K => penalty p K.faces) hn
  have K : (L.family n).Maximum J p := (mem_filter.mp hj).2
  refine ⟨J,K,?_,L.flat_face K⟩
  intro U D hu h
  have hi : (⟨U,D,J.marks,J.ne⟩ : Pattern (Fin n)) ∈ A :=
    mem_filter.mpr ⟨mem_univ _,flip_maximum K D hu h⟩
  exact (not_le_of_gt h.decrease) (hm _ hi)

theorem final_failure (L : Layouts) (b : (L.family n).bounded) (bad : (L.family n).fails) :
    ∃ (I : Pattern (Fin n)) (p : Fin n → Plane), p ∈ (L.family n).allowed I.faces ∧
      I.bad p ∧ L.Stuck I p ∧ ∃ t ∈ I.faces, area p t = 0 := by
  obtain ⟨I,p,H⟩ := (L.family n).maximum b bad
  obtain ⟨J,K,st,flat⟩ := final_maximum H
  exact ⟨J,p,K.ok,K.violates,st,flat⟩

end Layouts
end GilbertPollak.Surface
end

/-!
## A metric retraction across a cut

For a path parametrized by distance from one endpoint, the distance
to that endpoint is already a scalar nonexpansive extension of the
parameter. This avoids an appeal to a nearest-point projection theorem.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X Y : Type*} {D : X → X → ℝ} {E : Y → Y → ℝ}

/-- The retained part is embedded by i. If the point lies outside it,
a shortest connection to any retained point goes through the cut.
The parametrization may be held constant beyond the endpoints. -/
structure Cut (D : X → X → ℝ) (E : Y → Y → ℝ) (i : Y → X) where
  inj : Function.Injective i
  iso : ∀ y z, D (i y) (i z) = E y z
  start : X
  path : ℝ → Y
  speed : ∀ s t, E (path s) (path t) ≤ |s-t|
  across : ∀ x, x ∉ Set.range i → ∀ y, ∃ z, path (D start (i z)) = z ∧
    D x (i z) + D (i z) (i y) = D x (i y)

theorem Cut.retraction {i : Y → X} (K : Cut D E i) (W : Weights D)
    (tri : ∀ x y z, D x z ≤ D x y + D y z) :
    ∃ f : X → Y, (∀ y, f (i y) = y) ∧ ∀ x y, E (f x) (f y) ≤ D x y := by
  let g := fun x => K.path (D K.start x)
  have short (x y : X) : E (g x) (g y) ≤ D x y := by
    refine (K.speed _ _).trans (abs_le.mpr ⟨?_,?_⟩)
    · linarith only [tri K.start x y]
    · linarith only [tri K.start y x,W.swap x y]
  have across (x : X) (hx : x ∉ Set.range i) (y : Y) : E (g x) y ≤ D x (i y) := by
    obtain ⟨z,hz,he⟩ := K.across x hx y
    have hz' : g (i z) = z := hz
    have h := short x (i z)
    rw [hz',← K.iso] at h
    rw [← K.iso]
    exact (tri _ (i z) _).trans ((add_le_add h le_rfl).trans_eq he)
  let f := fun x : X => if h : x ∈ Set.range i then Classical.choose h else g x
  have fix (y : Y) : f (i y) = y := by
    have h : i y ∈ Set.range i := ⟨y,rfl⟩
    rw [show f (i y) = Classical.choose h by simp [f]]
    exact K.inj (Classical.choose_spec h)
  refine ⟨f,fix,?_⟩
  intro x y
  by_cases a : x ∈ Set.range i
  · obtain ⟨u,rfl⟩ := a
    rw [fix]
    by_cases b : y ∈ Set.range i
    · obtain ⟨v,rfl⟩ := b
      rw [fix,K.iso]
    · rw [show f y = g y by simp only [f,dite_eq_right b],← K.iso,W.swap,W.swap (i u) y,K.iso]
      exact across y b u
  · rw [show f x = g x by simp only [f,dite_eq_right a]]
    by_cases b : y ∈ Set.range i
    · obtain ⟨v,rfl⟩ := b
      rw [fix]
      exact across x a v
    · rw [show f y = g y by simp only [f,dite_eq_right b]]
      exact short x y

end GilbertPollak
end

/-!
## Pieces with fewer labels

Assemblies allow arbitrary finite point gluings, terminal segments,
and changes of representation including coincident labels. The rules
only involve distances and the placement of vertices.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical

variable {V A B X Y Z : Type} [DecidableEq V] [DecidableEq A] [DecidableEq B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype V] [Fintype A] [Fintype B]
  {D : X → X → ℝ} {E : Y → Y → ℝ} {F : Z → Z → ℝ}
  {v : V → X} {u : A → Y} {w : B → Z}

/-- One point or a segment with its endpoints as vertices. -/
theorem small_space (W : Weights D) (tri : ∀ x y z, D x z ≤ D x y + D y z)
    (v : V → X) (small : Fintype.card V ≤ 2) : AllMarks D v := by
  let := W.pseudo tri
  intro P hp
  apply le_steiner (hp.image v)
  intro Q l incl N
  have B := W.pullback v
  have h : span (bottle (fun x y => D (v x) (v y))) P ≤ l * ((P.card:ℝ)-1) :=
    span_diameter hp B.bottle_nn (fun x hx y hy _ =>
      (B.bottle_le x y).trans (N.diameter _ (incl (mem_image_of_mem v hx)) _
        (incl (mem_image_of_mem v hy))))
  have hc : (P.card:ℝ) ≤ 2 := by exact_mod_cast (card_le_univ P).trans small
  have hl := N.nonneg W.nn
  exact (mul_le_mul_of_nonneg_left h ratio_pos.le).trans
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hl
      (show (P.card:ℝ)-1 ≤ 1 by linarith)) ratio_pos.le).trans
        (mul_le_of_le_one_left hl ratio_le_one))

theorem identify_sites (W : Weights D) (U : Weights E)
    (f : X → Y) (lip : ∀ x y, E (f x) (f y) ≤ D x y)
    (i : V → A) (onto : Function.Surjective i)
    (same : ∀ x y, D (v x) (v y) = E (u (i x)) (u (i y)))
    (fix : ∀ x, f (v x) = u (i x)) (good : AllMarks E u) : AllMarks D v := by
  intro P hp
  rw [merge_marks (W.pullback v) (U.pullback u) i onto same hp]
  apply (good _ (hp.image i)).trans
  have h := steiner_map U f lip (hp.image v)
  rw [image_image,show f ∘ v = u ∘ i by funext x;exact fix x,← image_image] at h
  exact h

inductive Assembly (L : Layouts) (n : ℕ) :
    {V X : Type} → [DecidableEq V] → [DecidableEq X] → [Fintype V] →
      (X → X → ℝ) → (V → X) → Prop where
  | disk {k : ℕ} (lt : k < n) {T : Finset (Face (Fin k))}
      (C : Complex T) {p : Fin k → Plane} (ok : p ∈ (L.family k).allowed T) :
      Assembly L n (intrinsic p) (vertex C)
  | small {V X : Type} [DecidableEq V] [DecidableEq X] [Fintype V]
      {D : X → X → ℝ}
      (W : Weights D) (tri : ∀ x y z, D x z ≤ D x y + D y z)
      (v : V → X) (size : Fintype.card V ≤ 2) : Assembly L n D v
  | identify {V A X Y : Type} [DecidableEq V] [DecidableEq A] [DecidableEq X] [DecidableEq Y] [Fintype V] [Fintype A]
      {D : X → X → ℝ} {E : Y → Y → ℝ}
      {v : V → X} {u : A → Y}
      (W : Weights D) (U : Weights E)
      (f : X → Y) (lip : ∀ x y, E (f x) (f y) ≤ D x y)
      (i : V → A) (onto : Function.Surjective i)
      (same : ∀ x y, D (v x) (v y) = E (u (i x)) (u (i y)))
      (fix : ∀ x, f (v x) = u (i x)) (part : Assembly L n E u) : Assembly L n D v
  | join {V A B X Y Z : Type} [DecidableEq V] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype V] [Fintype A] [Fintype B]
      {D : X → X → ℝ} {E : Y → Y → ℝ} {F : Z → Z → ℝ}
      {v : V → X} {u : A → Y} {w : B → Z}
      (W : Weights D) (U : Weights E) (R : Weights F)
      (f : X → Y) (g : X → Z) (proj : ∀ x y, E (f x) (f y) + F (g x) (g y) ≤ D x y)
      (i : A → V) (j : B → V)
      (hi : ∀ x y, D (v (i x)) (v (i y)) ≤ E (u x) (u y))
      (hj : ∀ x y, D (v (j x)) (v (j y)) ≤ F (w x) (w y))
      (r : V → A) (s : V → B) (hr : ∀ x, f (v x) = u (r x)) (hs : ∀ x, g (v x) = w (s x))
      (z : V) (seam : ∀ x, (i (r x) = x ∧ j (s x) = z) ∨ (i (r x) = z ∧ j (s x) = x))
      (left : Assembly L n E u) (right : Assembly L n F w) : Assembly L n D v

theorem Assembly.good {L : Layouts} {n : ℕ} (h : Assembly L n D v)
    (ih : ∀ k < n, ¬ (L.family k).fails) : AllMarks D v := by
  induction h with
  | disk lt C ok =>
    intro P hp
    by_contra! h
    exact ih _ lt ⟨⟨_,C,P,hp⟩,_,ok,h⟩
  | small W tri v size => exact small_space W tri v size
  | identify W U f lip i onto same fix _ part => exact identify_sites W U f lip i onto same fix part
  | join W U R f g proj i j hi hj r s hr hs z seam _ _ left right =>
    exact point_gluing W U R left right f g proj i j hi hj r s hr hs z seam

end GilbertPollak.Surface
end

/-!
## Geometric cuts and the marked induction

The two disk inputs below are statements about cuts, distances
and simplicial layouts. Neither presupposes a Steiner ratio bound or
requires any information about a maximizer.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
namespace Layouts
variable {L : Layouts} {n : ℕ} {I : Pattern (Fin n)} {p : Fin n → Plane}

/-- The retained part of a cap cut is assembled from smaller pieces.
Every mark is a retained vertex. -/
def Cap (L : Layouts) (I : Pattern (Fin n)) (p : Fin n → Plane) : Prop :=
  ∃ (A Y : Type) (_dA : DecidableEq A) (_dY : DecidableEq Y) (_fin : Fintype A)
    (E : Y → Y → ℝ) (u : A → Y) (i : Y → Point I.faces) (r : A → Fin n) (P : Finset A),
    Weights E ∧ Assembly L n E u ∧ Nonempty (Cut (intrinsic p) E i) ∧
    (∀ a, i (u a) = vertex I.connected (r a)) ∧ P.image r = I.marks

/-- After all possible flips a remaining flat presentation can be
decomposed using smaller pieces. -/
def Collapse (L : Layouts) : Prop :=
  ∀ n, ∀ I : Pattern (Fin n), ∀ p ∈ (L.family n).allowed I.faces, L.Stuck I p →
    (∃ t ∈ I.faces, area p t = 0) → Assembly L n (intrinsic p) (vertex I.connected)

/-- Either an unmarked cap can be removed or every vertex lies
on a shortest arc between marks. -/
def Corners (L : Layouts) : Prop :=
  ∀ n, ∀ I : Pattern (Fin n), ∀ p ∈ (L.family n).allowed I.faces, Positive I.faces p →
    3 ≤ I.marks.card → L.Cap I p ∨ ∀ i, ∃ j ∈ I.marks, ∃ k ∈ I.marks,
      distances I.connected p j i + distances I.connected p i k = distances I.connected p j k

theorem Cap.excludes (h : L.Cap I p) (ih : ∀ k < n, ¬ (L.family k).fails) : ¬ I.bad p := by
  obtain ⟨A,Y,dA,dY,fin,E,u,i,r,P,W,ass,⟨cut⟩,verts,marks⟩ := h
  have hp := image_nonempty.mp (show (P.image r).Nonempty from marks.symm ▸ I.ne)
  obtain ⟨f,fix,lip⟩ := cut.retraction (I.connected.weight p) (I.connected.triangle p)
  have he := remove_cap (I.connected.weight p) W (v := vertex I.connected)
    f lip r (by intro a b;rw [← verts,← verts,cut.iso]) (by intro a;rw [← verts,fix])
    (ass.good ih) hp
  rw [marks] at he
  exact not_lt_of_ge he

theorem regularize (h : L.Collapse) (ih : ∀ k < n, ¬ (L.family k).fails)
    (ok : p ∈ (L.family n).allowed I.faces) (bad : I.bad p) :
    ∃ J : Pattern (Fin n), p ∈ (L.family n).allowed J.faces ∧ J.bad p ∧
      J.marks = I.marks ∧ J.S p = I.S p ∧ distances J.connected p = distances I.connected p ∧
      Positive J.faces p := by
  let : Fintype (Pattern (Fin n)) := Fintype.ofFinite _
  let A := univ.filter (fun K : Pattern (Fin n) => p ∈ (L.family n).allowed K.faces ∧
    K.marks = I.marks ∧ K.S p = I.S p ∧ distances K.connected p = distances I.connected p)
  have hn : A.Nonempty := ⟨I,mem_filter.mpr ⟨mem_univ _,ok,rfl,rfl,rfl⟩⟩
  obtain ⟨J,hj,hm⟩ := exists_min_image A (fun K => penalty p K.faces) hn
  obtain ⟨ho,he,hs,hd⟩ := (mem_filter.mp hj).2
  have hjb : J.bad p := by
    unfold Pattern.bad Pattern.B
    rw [hs,he,hd]
    exact bad
  have stuck : L.Stuck J p := by
    intro U D hu flip
    obtain ⟨e,g⟩ := flip.metric J.connected D
    have hu' : p ∈ (L.family n).allowed U := ⟨hu,ho.2.1,flip.oriented ho.2.2⟩
    have hi : (⟨U,D,J.marks,J.ne⟩ : Pattern (Fin n)) ∈ A :=
      mem_filter.mpr ⟨mem_univ _,hu',he,(g J.marks J.ne).symm.trans hs,e.symm.trans hd⟩
    exact (not_le_of_gt flip.decrease) (hm _ hi)
  refine ⟨J,ho,hjb,he,hs,hd,?_⟩
  intro t ht
  apply lt_of_le_of_ne (ho.2.2 t ht)
  intro e
  have assembly := h _ J p ho stuck ⟨t,ht,e.symm⟩
  exact (not_le_of_gt hjb) (assembly.good ih J.marks J.ne)

theorem enough_marks (bad : I.bad p) : 3 ≤ I.marks.card := by
  by_contra! h
  have hh : (I.marks.card:ℝ) ≤ 2 := by exact_mod_cast (show I.marks.card ≤ 2 by omega)
  have he := (I.diam_bound p).trans (mul_le_of_le_one_right (I.nonneg p) (by linarith))
  exact (not_le_of_gt bad) ((mul_le_mul_of_nonneg_left he ratio_pos.le).trans
    (mul_le_of_le_one_left (I.nonneg p) ratio_le_one))

theorem bounded (collapse : L.Collapse) (corners : L.Corners)
    (ih : ∀ k < n, ¬ (L.family k).fails) : (L.family n).bounded := by
  apply Family.bounded_of_arcs (fun I p ok => L.anchor (I := I) ok)
  intro I p ok bad i
  obtain ⟨J,ho,hb,marks,hs,hd,pos⟩ := regularize collapse ih ok bad
  rcases corners n J p ho pos (enough_marks hb) with cap|arcs
  · exact (cap.excludes ih hb).elim
  obtain ⟨j,hj,k,hk,e⟩ := arcs i
  rw [← marks,← hs,← hd]
  refine ⟨j,hj,?_⟩
  have W := J.connected.dist_weights p
  rw [W.swap i j]
  exact (le_add_of_nonneg_right (W.nn i k)).trans (e.le.trans (J.diameter p hj hk))

theorem no_counterexample (collapse : L.Collapse) (corners : L.Corners) (n : ℕ) :
    ¬ (L.family n).fails := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro bad
    obtain ⟨I,p,ok,hb,st,flat⟩ := L.final_failure (bounded collapse corners ih) bad
    exact (not_le_of_gt hb) ((collapse n I p ok st flat).good ih I.marks I.ne)

theorem marked (collapse : L.Collapse) (corners : L.Corners) {T : Finset (Face (Fin n))}
    (C : Complex T) (ok : p ∈ (L.family n).allowed T) :
    AllMarks (intrinsic p) (vertex C) := by
  intro P hp
  by_contra! h
  exact no_counterexample collapse corners n ⟨⟨T,C,P,hp⟩,p,ok,h⟩

end Layouts
end GilbertPollak.Surface
end
