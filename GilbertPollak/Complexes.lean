module

public import GilbertPollak.Lattice

@[expose] public section

/-!
## Point gluing and removal of unmarked vertices

Projection to both summands counts each network edge exactly once in total
in a metric wedge. The weak inequality suffices for the proof.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {V A B X Y Z : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype V] [Fintype A] [Fintype B]
  {d : V → V → ℝ} {a : A → A → ℝ} {b : B → B → ℝ}
  {D : X → X → ℝ} {E : Y → Y → ℝ} {F : Z → Z → ℝ}

/-- The marked inequality for a space with a specified list of sites. -/
def AllMarks (D : X → X → ℝ) (v : V → X) : Prop :=
  ∀ P : Finset V, P.Nonempty →
    ratio * marked (fun i j => D (v i) (v j)) P ≤ steiner D (P.image v)

omit [Fintype V] [DecidableEq V] [DecidableEq X] in
theorem Weights.pullback (W : Weights D) (v : V → X) :
    Weights (fun i j => D (v i) (v j)) :=
  ⟨fun _ _ => W.nn _ _,fun _ => W.self _,fun _ _ => W.swap _ _⟩

theorem Weights.marked_map (W : Weights d) (U : Weights a) (f : A → V)
    (h : ∀ i j, d (f i) (f j) ≤ a i j) {P : Finset A} (hp : P.Nonempty) :
    marked d (P.image f) ≤ marked a P := by
  let c := fun i j => bottle d (f i) (f j)
  have hc : Ultra c := ⟨fun _ _ => W.bottle_nn _ _,fun _ => W.ultra.self _,
    fun _ _ => W.ultra.swap _ _,fun _ _ _ => W.ultra.tri _ _ _⟩
  apply span_map f hp W.bottle_nn
  exact fun i _ j _ => U.greatest hc (fun x y => (W.bottle_le _ _).trans (h x y)) i j

omit [Fintype V] in
theorem marked_nonneg (W : Weights d) {P : Finset V} (hp : P.Nonempty) : 0 ≤ marked d P :=
  le_span hp fun _ N => N.nonneg W.bottle_nn

theorem marked_union (W : Weights d) (U : Weights a) (T : Weights b)
    (i : A → V) (j : B → V)
    (hi : ∀ x y, d (i x) (i y) ≤ a x y) (hj : ∀ x y, d (j x) (j y) ≤ b x y)
    {P : Finset V} {Q : Finset A} {R : Finset B}
    (hp : P.Nonempty) (hq : Q.Nonempty) (hr : R.Nonempty)
    (hc : P ⊆ Q.image i ∪ R.image j)
    (meet : P ⊆ Q.image i ∨ P ⊆ R.image j ∨ ∃ z, z ∈ Q.image i ∧ z ∈ R.image j) :
    marked d P ≤ marked a Q + marked b R := by
  have ha := W.marked_map U i hi hq
  have hb := W.marked_map T j hj hr
  rcases meet with h|h|⟨z,hz,hz'⟩
  · exact (W.ultra.subset_mono hp h).trans (ha.trans (le_add_of_nonneg_right (marked_nonneg T hr)))
  · exact (W.ultra.subset_mono hp h).trans (hb.trans (le_add_of_nonneg_left (marked_nonneg U hq)))
  · exact (W.ultra.subset_mono hp hc).trans
      ((span_join W.bottle_nn hz hz').trans (add_le_add ha hb))

theorem Net.project_pair (f : X → Y) (g : X → Z)
    (proj : ∀ x y, E (f x) (f y) + F (g x) (g y) ≤ D x y)
    {Q : Finset X} {r : ℝ} (N : Net D Q r) :
    ∃ s t, Net E (Q.image f) s ∧ Net F (Q.image g) t ∧ s+t ≤ r := by
  induction N with
  | point x =>
    exact ⟨0,0,by simpa using Net.point (d := E) (f x),
      by simpa using Net.point (d := F) (g x),by simp⟩
  | edge x y =>
    exact ⟨_,_,by simpa using Net.edge (d := E) (f x) (f y),
      by simpa using Net.edge (d := F) (g x) (g y),proj x y⟩
  | @join S T r u z _ _ hz hz' ih ih' =>
    obtain ⟨s,t,ns,nt,h⟩ := ih
    obtain ⟨x,y,nx,ny,k⟩ := ih'
    rw [image_union,image_union]
    exact ⟨s+x,t+y,ns.join nx (mem_image_of_mem f hz) (mem_image_of_mem f hz'),
      nt.join ny (mem_image_of_mem g hz) (mem_image_of_mem g hz'),by linarith⟩

/-- Lemma 3. The first projections act both on the entire spaces and
on the finite vertex labels. The last condition specifies that each vertex
is on one side and projects to the seam on the other. -/
theorem point_gluing (W : Weights D) (U : Weights E) (T : Weights F)
    {v : V → X} {u : A → Y} {w : B → Z}
    (left : AllMarks E u) (right : AllMarks F w)
    (f : X → Y) (g : X → Z) (proj : ∀ x y, E (f x) (f y) + F (g x) (g y) ≤ D x y)
    (i : A → V) (j : B → V)
    (hi : ∀ x y, D (v (i x)) (v (i y)) ≤ E (u x) (u y))
    (hj : ∀ x y, D (v (j x)) (v (j y)) ≤ F (w x) (w y))
    (r : V → A) (s : V → B) (hr : ∀ x, f (v x) = u (r x)) (hs : ∀ x, g (v x) = w (s x))
    (z : V) (seam : ∀ x, (i (r x) = x ∧ j (s x) = z) ∨ (i (r x) = z ∧ j (s x) = x)) :
    AllMarks D v := by
  intro P hp
  have lm (x : V) (hx : x ∈ P) : i (r x) ∈ (P.image r).image i :=
    mem_image_of_mem _ (mem_image_of_mem _ hx)
  have rm (x : V) (hx : x ∈ P) : j (s x) ∈ (P.image s).image j :=
    mem_image_of_mem _ (mem_image_of_mem _ hx)
  have hc : P ⊆ (P.image r).image i ∪ (P.image s).image j := by
    intro x hx
    rcases seam x with ⟨h,_⟩|⟨_,h⟩
    · exact mem_union_left _ (h ▸ lm x hx)
    · exact mem_union_right _ (h ▸ rm x hx)
  have hm : marked (fun x y => D (v x) (v y)) P ≤
      marked (fun x y => E (u x) (u y)) (P.image r) +
      marked (fun x y => F (w x) (w y)) (P.image s) := by
    apply marked_union (W.pullback v) (U.pullback u) (T.pullback w) i j hi hj hp
      (hp.image _) (hp.image _) hc
    by_cases h : P ⊆ (P.image r).image i
    · exact .inl h
    by_cases k : P ⊆ (P.image s).image j
    · exact .inr (.inl k)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    obtain ⟨y,hy,hy'⟩ := not_subset.mp k
    have e1 := (seam x).resolve_left (fun h => hx' (h.1 ▸ lm x hx))
    have e2 := (seam y).resolve_right (fun h => hy' (h.2 ▸ rm y hy))
    exact .inr (.inr ⟨z,e1.1 ▸ lm x hx,e2.2 ▸ rm y hy⟩)
  apply (mul_le_mul_of_nonneg_left hm ratio_pos.le).trans
  rw [mul_add]
  apply (add_le_add (left _ (hp.image _)) (right _ (hp.image _))).trans
  apply le_steiner (hp.image _)
  intro Q t subset N
  obtain ⟨a',b',na,nb,h⟩ := N.project_pair f g proj
  refine le_trans (add_le_add (na.steiner_le U.nn ?_) (nb.steiner_le T.nn ?_)) h
  · rw [image_image,show u ∘ r = f ∘ v by funext x; exact (hr x).symm,← image_image]
    exact image_mono f subset
  · rw [image_image,show w ∘ s = g ∘ v by funext x; exact (hs x).symm,← image_image]
    exact image_mono g subset

end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V A X Y : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq X] [DecidableEq Y]
    [Fintype V] [Fintype A] {D : X → X → ℝ} {E : Y → Y → ℝ}

theorem steiner_map (U : Weights E) (f : X → Y) (lip : ∀ x y, E (f x) (f y) ≤ D x y)
    {P : Finset X} (hp : P.Nonempty) : steiner E (P.image f) ≤ steiner D P := by
  apply le_steiner hp
  intro Q l incl N
  obtain ⟨_,hr,hn⟩ := N.map_le f (fun x _ y _ => lip x y)
  exact (hn.steiner_le U.nn (image_mono f incl)).trans hr

/-- Removal of an unmarked cap. Only a nonexpansive retraction on networks
and the inclusion comparison on the remaining labels are needed. -/
theorem remove_cap (W : Weights D) (U : Weights E) {v : V → X} {u : A → Y}
    (f : X → Y) (lip : ∀ x y, E (f x) (f y) ≤ D x y)
    (i : A → V) (incl : ∀ x y, D (v (i x)) (v (i y)) ≤ E (u x) (u y))
    (fix : ∀ x, f (v (i x)) = u x) (good : AllMarks E u)
    {P : Finset A} (hp : P.Nonempty) :
    ratio * marked (fun x y => D (v x) (v y)) (P.image i) ≤ steiner D ((P.image i).image v) := by
  have hb := (W.pullback v).marked_map (U.pullback u) i incl hp
  apply (mul_le_mul_of_nonneg_left hb ratio_pos.le).trans
  apply (good P hp).trans
  have h := steiner_map U f lip ((hp.image i).image v)
  rw [image_image,image_image,show (f ∘ v) ∘ i = u by funext x; exact fix x] at h
  exact h

/-- Coalescing labels. Labels in a fiber of the vertex map may be merged
without changing either of the costs. -/
theorem merge_marks {d : V → V → ℝ} {e : A → A → ℝ}
    (W : Weights d) (U : Weights e) (f : V → A) (onto : Function.Surjective f)
    (eq : ∀ x y, d x y = e (f x) (f y)) {P : Finset V} (hp : P.Nonempty) :
    marked d P = marked e (P.image f) := by
  refine le_antisymm ?_ (U.marked_map W f (fun i j => (eq i j).ge) hp)
  let g := Function.surjInv onto
  have fg : ∀ x, f (g x) = x := Function.surjInv_eq onto
  have h := W.marked_map U g (by intro i j; rw [eq,fg,fg]) (hp.image f)
  let Q := (P.image f).image g
  have hz : ∀ T : Finset V, T ⊆ P → marked d (Q ∪ T) ≤ marked d Q := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert x T hx ih =>
      intro ht
      obtain ⟨hxp,htp⟩ := insert_subset_iff.mp ht
      have hm : g (f x) ∈ Q ∪ T :=
        mem_union_left _ (mem_image_of_mem g (mem_image_of_mem f hxp))
      have h0 := W.bottle_le x (g (f x))
      rw [eq,fg,U.self] at h0
      rw [union_insert]
      exact (span_insert_le W.bottle_nn hm x).trans
        ((add_le_of_nonpos_right h0).trans (ih htp))
  exact (W.ultra.subset_mono hp (show P ⊆ Q ∪ P from subset_union_right)).trans
    ((hz P Subset.rfl).trans h)

/-- Duplicate vertex labels can be removed even when several were marked. -/
theorem allMarks_pullback (W : Weights D) {u : A → X}
    (f : V → A) (onto : Function.Surjective f) (good : AllMarks D u) :
    AllMarks D (u ∘ f) := by
  intro P hp
  rw [merge_marks (W.pullback (u ∘ f)) (W.pullback u) f onto (by intros; rfl) hp,← image_image]
  exact good _ (hp.image f)

end GilbertPollak
end

/-!
## An intrinsic polygonal metric

The carrier consists of barycentric vectors on a finite family of
triangles. Two points on a common side use identical vectors. Distances
are infima over chains of face segments. Degenerate developed faces and
distinct labels with the same developed position are allowed.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace

namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V]

abbrev Face (V : Type*) := V × V × V

def blend (t : Face V) (x y : ℝ) (i : V) :=
  (1-x-y) * atom t.1 i + x * atom t.2.1 i + y * atom t.2.2 i

def InFace (t : Face V) (u : V → ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ u = blend t x y

def dev (p : V → Plane) (u : V → ℝ) : Plane := ∑ i, u i • p i

theorem dev_atom (p : V → Plane) (i : V) : dev p (atom i) = p i := by
  simp [dev,atom,ite_smul]

theorem dev_blend (p : V → Plane) (t : Face V) (x y : ℝ) :
    dev p (blend t x y) = (1-x-y) • p t.1 + x • p t.2.1 + y • p t.2.2 := by
  simp only [dev,blend,add_smul,mul_smul,sum_add_distrib,← smul_sum]
  change (1-x-y) • dev p (atom t.1) + x • dev p (atom t.2.1) + y • dev p (atom t.2.2) = _
  rw [dev_atom,dev_atom,dev_atom]

theorem InFace.total {t : Face V} {u : V → ℝ} (h : InFace t u) : ∑ i, u i = 1 := by
  obtain ⟨x,y,_,_,_,rfl⟩ := h
  simp [blend,sum_add_distrib,← mul_sum]
  ring

theorem InFace.change {t : Face V} {u : V → ℝ} (h : InFace t u) (p q : V → Plane) :
    dist (dev p u) (dev q u) ≤ dist p q := by
  obtain ⟨x,y,hx,hy,hs,rfl⟩ := h
  rw [dev_blend,dev_blend,dist_eq_norm,add_sub_add_comm,add_sub_add_comm,
    ← smul_sub,← smul_sub,← smul_sub]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  have hh (i : V) : ‖p i - q i‖ ≤ dist p q := by
    rw [← dist_eq_norm]; exact dist_le_pi_dist p q i
  have hz : 0 ≤ 1-x-y := by linarith
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz]
  linarith only [mul_le_mul_of_nonneg_left (hh t.1) hz,
    mul_le_mul_of_nonneg_left (hh t.2.1) hx,mul_le_mul_of_nonneg_left (hh t.2.2) hy]

/-- Points stay abstract through a degeneration of the developed faces. -/
abbrev Point (T : Finset (Face V)) := {u : V → ℝ // ∃ t ∈ T, InFace t u}

variable {T : Finset (Face V)} {p q : V → Plane} {x y z : Point T} {l m : ℝ}

/-- The extra set S records which faces may still be used. -/
inductive Walk (p : V → Plane) (S : Finset (Face V)) :
    Point T → Point T → ℝ → Prop where
  | stay (x : Point T) : Walk p S x x 0
  | step {x y z : Point T} {r : ℝ} (t : Face V) (ht : t ∈ S)
      (hx : InFace t x.val) (hy : InFace t y.val) (tail : Walk p S y z r) :
      Walk p S x z (dist (dev p x.val) (dev p y.val) + r)

variable {S : Finset (Face V)}

theorem Walk.lower (h : Walk p S x y l) : dist (dev p x.val) (dev p y.val) ≤ l := by
  induction h with
  | stay => simp
  | step _ _ _ _ _ ih => exact (dist_triangle _ _ _).trans (add_le_add le_rfl ih)

theorem Walk.nn (h : Walk p S x y l) : 0 ≤ l := dist_nonneg.trans h.lower

theorem Walk.join (h : Walk p S x y l) (k : Walk p S y z m) : Walk p S x z (l+m) := by
  induction h with
  | stay => simpa
  | step t ht hx hy _ ih =>
    rw [add_assoc]
    exact .step t ht hx hy (ih k)

theorem direct (p : V → Plane) (t : Face V) (ht : t ∈ S)
    (hx : InFace t x.val) (hy : InFace t y.val) :
    Walk p S x y (dist (dev p x.val) (dev p y.val)) := by
  simpa using Walk.step t ht hx hy (Walk.stay (p := p) y)

theorem Walk.reverse (h : Walk p S x y l) : Walk p S y x l := by
  induction h with
  | stay => exact .stay _
  | step t ht hx hy _ ih =>
    rw [add_comm,dist_comm]
    exact ih.join (direct _ _ ht hy hx)

theorem Walk.transport (h : Walk p S x y l) (q : V → Plane) :
    ∃ r, Walk q S x y r := by
  induction h with
  | stay => exact ⟨_,.stay _⟩
  | step t ht hx hy _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.step _ ht hx hy tail⟩

/-- Connectivity is independent of the vertex positions. -/
structure Complex (T : Finset (Face V)) : Prop where
  labels : ∀ i, ∃ t ∈ T, InFace t (atom i)
  connected : ∀ x y : Point T, ∃ r, Walk 0 T x y r

def vertex (C : Complex T) (i : V) : Point T := ⟨atom i,C.labels i⟩

def intrinsic (p : V → Plane) (x y : Point T) :=
  sInf {r | Walk p T x y r}

theorem Complex.paths (C : Complex T) (p : V → Plane) (x y : Point T) :
    ∃ r, Walk p T x y r := by
  obtain ⟨_,h⟩ := C.connected x y
  exact h.transport p

theorem Walk.cost (h : Walk p T x y l) : intrinsic p x y ≤ l :=
  csInf_le (show BddBelow {r | Walk p T x y r} from ⟨0,fun _ e => e.nn⟩) h

theorem Complex.lower (C : Complex T) (h : ∀ r, Walk p T x y r → l ≤ r) :
    l ≤ intrinsic p x y := le_csInf (C.paths p x y) h

theorem Complex.short (C : Complex T) (p : V → Plane) (x y : Point T) :
    dist (dev p x.val) (dev p y.val) ≤ intrinsic p x y :=
  C.lower (fun _ h => h.lower)

theorem Complex.weight (C : Complex T) (p : V → Plane) :
    Weights (intrinsic (T := T) p) := by
  have nn (x y : Point T) : 0 ≤ intrinsic p x y := dist_nonneg.trans (C.short p x y)
  have sw (x y : Point T) : intrinsic p x y ≤ intrinsic p y x :=
    C.lower fun _ h => h.reverse.cost
  exact ⟨nn,fun x => le_antisymm (Walk.stay x).cost (nn x x),
    fun x y => le_antisymm (sw x y) (sw y x)⟩

theorem Complex.triangle (C : Complex T) (p : V → Plane) (x y z : Point T) :
    intrinsic p x z ≤ intrinsic p x y + intrinsic p y z := by
  rw [← sub_le_iff_le_add]
  apply C.lower
  intro l hl
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  exact C.lower fun _ hr => sub_le_iff_le_add'.mpr (hl.join hr).cost

end Surface
end GilbertPollak
end

/-!
## Uniform continuity through collapse

To compare the costs of a walk for two different developments, replace
everything up to the last visit to its first face by a single segment.
This charges each face at most once, even in a degenerate development.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T S : Finset (Face V)}
    {p q : V → Plane} {x y : Point T} {l : ℝ}

theorem Walk.last (h : Walk p S x y l) (t : Face V) :
    Walk p (S.erase t) x y l ∨
    ∃ (z : Point T) (r : ℝ), InFace t z.val ∧ Walk p (S.erase t) z y r ∧
      dist (dev p x.val) (dev p z.val) + r ≤ l := by
  induction h with
  | stay => exact .inl (.stay _)
  | @step a b c r u hu ha hb _ ih =>
    rcases ih with k|⟨z,w,hz,hw,hl⟩
    · by_cases he : u = t
      · subst u; exact .inr ⟨b,r,hb,k,le_rfl⟩
      exact .inl (.step u (mem_erase.mpr ⟨he,hu⟩) ha hb k)
    · exact .inr ⟨z,w,hz,hw,by
        linarith only [hl,dist_triangle (dev p a.val) (dev p b.val) (dev p z.val)]⟩

theorem Walk.strip (h : Walk p S x y l) :
    x = y ∨ ∃ (t : Face V) (_ : t ∈ S) (z : Point T) (r : ℝ),
      InFace t x.val ∧ InFace t z.val ∧ Walk p (S.erase t) z y r ∧
      dist (dev p x.val) (dev p z.val) + r ≤ l := by
  cases h with
  | stay => exact .inl rfl
  | @step a b c r t ht ha hb tail =>
    rcases tail.last t with k|⟨z,w,hz,hw,hl⟩
    · exact .inr ⟨t,ht,b,r,ha,hb,k,le_rfl⟩
    · exact .inr ⟨t,ht,z,w,ha,hz,hw,by
        linarith only [hl,dist_triangle (dev p x.val) (dev p b.val) (dev p z.val)]⟩

theorem Walk.compare (h : Walk p S x y l) (q : V → Plane) :
    ∃ r, Walk q S x y r ∧ r ≤ l + S.card * (2 * dist p q) := by
  induction S using Finset.strongInductionOn generalizing x y l
  rename_i S ih
  have trivial (he : x = y) : ∃ r, Walk q S x y r ∧ r ≤ l + S.card * (2 * dist p q) := by
    subst y
    exact ⟨0,.stay _,add_nonneg h.nn (by positivity)⟩
  · rcases h.strip with eq|⟨t,ht,z,w,hx,hz,tail,hl⟩
    · exact trivial eq
    obtain ⟨r,k,hr⟩ := ih _ (erase_ssubset ht) tail
    have incl {A B : Finset (Face V)} (hab : A ⊆ B)
        {x y : Point T} {l : ℝ} (h : Walk q A x y l) : Walk q B x y l := by
      induction h with
      | stay => exact .stay _
      | step t ht ha hb _ it => exact .step t (hab ht) ha hb it
    refine ⟨_,.step _ ht hx hz (incl (erase_subset _ _) k),?_⟩
    have hc : (S.card : ℝ) = (S.erase t).card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one ht).symm
    rw [hc]
    have hm := hx.change p q
    rw [dist_comm] at hm
    linarith only [hl,hr,hm,hz.change p q,
      dist_triangle (dev q x.val) (dev p x.val) (dev q z.val),
      dist_triangle (dev p x.val) (dev p z.val) (dev q z.val)]

theorem Complex.change (C : Complex T) (p q : V → Plane) (x y : Point T) :
    intrinsic q x y ≤ intrinsic p x y + T.card * (2 * dist p q) := by
  rw [← sub_le_iff_le_add]
  apply C.lower
  intro l h
  obtain ⟨r,k,hr⟩ := h.compare q
  exact sub_le_iff_le_add.mpr (k.cost.trans hr)

theorem Complex.continuous (C : Complex T) (x y : Point T) :
    Continuous (fun p : V → Plane => intrinsic p x y) := by
  apply LipschitzWith.continuous (K := 2 * (T.card : NNReal))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,abs_le]
  push_cast
  have h := C.change q p x y
  rw [dist_comm q p] at h
  constructor <;> linarith only [h,C.change p q x y]

def distances (C : Complex T) (p : V → Plane) (i j : V) :=
  intrinsic p (vertex C i) (vertex C j)

theorem Complex.dist_weights (C : Complex T) (p : V → Plane) :
    Weights (distances C p) := (C.weight p).pullback _

theorem Complex.develop (C : Complex T) (p : V → Plane) (i j : V) :
    dist (p i) (p j) ≤ distances C p i j := by
  have h := C.short p (vertex C i) (vertex C j)
  simpa only [vertex,dev_atom] using! h

theorem Complex.marked_continuous (C : Complex T) (P : Finset V) (hp : P.Nonempty) :
    Continuous (fun p : V → Plane => marked (distances C p) P) := by
  apply LipschitzWith.continuous (K := 2 * (P.card : NNReal) * T.card)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,abs_le]
  push_cast
  have side (p q : V → Plane) :=
    (C.dist_weights p).marked_change (C.dist_weights q) (show 0 ≤ T.card * (2 * dist p q)
      by positivity) (fun i j => C.change p q (vertex C i) (vertex C j)) P hp
  have h := side q p
  rw [dist_comm q p] at h
  have hn : 0 ≤ T.card * (2 * dist p q) := by positivity
  constructor <;> linarith only [h,side p q,hn]

end GilbertPollak.Surface
end

/-!
## Stability of the Steiner cost when the ambient distances vary

The change is bounded independently of the size of the network. The
first-branch decomposition charges at most 2m-1 stems for m targets
and a prescribed root. Attainment is unnecessary for this estimate.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {P : Finset X} {e : X → X → ℝ} {ε : ℝ}

section Abstract
variable [PseudoMetricSpace X]

theorem Rooted.reprice (he : ∀ x y, e x y ≤ dist x y + ε)
    (hp : P.Nonempty) {x : X} {l : ℝ} (N : Rooted dist x P l) :
    ∃ r, Rooted e x P r ∧ r ≤ l + (2 * P.card - 1 : ℝ) * ε := by
  induction P using Finset.strongInductionOn generalizing x l
  rename_i P ih
  by_cases hn : 2 ≤ P.card
  · obtain ⟨p,z,a,b,ma,mb,hs⟩ := N.first_branch hn Subset.rfl
    have hl : p.left ⊂ P :=
      ⟨subset_union_left.trans p.sub,fun h => not_le_of_gt p.smaller.1 (card_le_card h)⟩
    have hr : p.right ⊂ P :=
      ⟨subset_union_right.trans p.sub,fun h => not_le_of_gt p.smaller.2 (card_le_card h)⟩
    obtain ⟨u,nu,hu⟩ := ih p.left hl p.first ma
    obtain ⟨v,nv,hv⟩ := ih p.right hr p.second mb
    have H := Rooted.stem x (nu.fork nv)
    rw [p.cover] at H
    have hc : (P.card : ℝ) = p.left.card + (p.right.card : ℝ) := by
      exact_mod_cast (congrArg Finset.card p.cover.symm).trans (card_union_of_disjoint p.apart)
    refine ⟨_,H,?_⟩
    rw [hc]
    linarith only [hu,hv,he x z,hs]
  · have := card_pos.mpr hp
    obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : P.card = 1)
    have h := N.bound
    rw [rooted_singleton] at h
    refine ⟨_,Rooted.stem x (.leaf y),?_⟩
    rw [card_singleton,Nat.cast_one]
    linarith only [h,he x y]

theorem steiner_reprice (U : Weights e) (he : ∀ x y, e x y ≤ dist x y + ε)
    (hp : P.Nonempty) : steiner e P ≤ steiner dist P + (2 * P.card - 1 : ℝ) * ε := by
  obtain ⟨x,hx⟩ := (show P.Nonempty from id hp)
  rw [← sub_le_iff_le_add]
  apply le_steiner hp
  intro Q l incl N
  obtain ⟨a,ha,na⟩ := (N.rooted dist_comm (incl hx)).trim (fun _ _ => dist_nonneg) hp incl
  obtain ⟨b,nb,hb⟩ := na.reprice he hp
  obtain ⟨T,_,sub,M⟩ := nb.net
  exact sub_le_iff_le_add.mpr ((M.steiner_le U.nn sub).trans
    (hb.trans (add_le_add ha le_rfl)))

end Abstract

/-- Turn the triangle inequality into the bundled input used for
theorems on arbitrary networks. Zero distances are allowed. -/
@[instance_reducible] def Weights.pseudo {d : X → X → ℝ} (W : Weights d)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) : PseudoMetricSpace X where
  dist := d
  dist_self := W.self
  dist_comm := W.swap
  dist_triangle := tri

theorem steiner_uniform {d : X → X → ℝ} (W : Weights d)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (U : Weights e)
    (he : ∀ x y, e x y ≤ d x y + ε) (hp : P.Nonempty) :
    steiner e P ≤ steiner d P + (2 * P.card - 1 : ℝ) * ε := by
  let : PseudoMetricSpace X := W.pseudo tri
  exact steiner_reprice U he hp

namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}

def cost (C : Complex T) (p : V → Plane) (P : Finset V) :=
  steiner (intrinsic p) (P.image (vertex C))

theorem Complex.steiner_continuous (C : Complex T) (P : Finset V) (hp : P.Nonempty) :
    Continuous (fun p : V → Plane => cost C p P) := by
  let m := (P.image (vertex C)).card
  apply LipschitzWith.continuous (K := 4 * (m : NNReal) * T.card)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,abs_le]
  push_cast
  have side (p q : V → Plane) : cost C q P ≤ cost C p P +
      (2 * m - 1 : ℝ) * (T.card * (2 * dist p q)) :=
    steiner_uniform (C.weight p) (C.triangle p) (C.weight q)
      (C.change p q) (hp.image (vertex C))
  have h := side q p
  rw [dist_comm q p] at h
  have hn : 0 ≤ T.card * (2 * dist p q) := by positivity
  constructor <;> linarith only [h,side p q,hn]

end Surface
end GilbertPollak
end

/-!
## Equilateral complexes in the intrinsic metric

The face chain for the abstract mass estimate is constructed here from
the intrinsic distance itself, including at the boundary of each face.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical RealInnerProductSpace
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p : V → Plane} {x y : Point T} {a l : ℝ}

def EqualSides (p : V → Plane) (a : ℝ) (t : Face V) :=
  dist (p t.1) (p t.2.1) = a ∧ dist (p t.1) (p t.2.2) = a ∧ dist (p t.2.1) (p t.2.2) = a

theorem EqualSides.segment {t : Face V} (h : EqualSides p a t)
    (ha : 0 < a) {f g : V → ℝ} (hf : InFace t f) (hg : InFace t g) :
    Pieces a f g (dist (dev p f) (dev p g)) := by
  obtain ⟨x,y,_,_,_,rfl⟩ := hf
  obtain ⟨u,v,_,_,_,rfl⟩ := hg
  let b := p t.2.1 - p t.1
  let c := p t.2.2 - p t.1
  have hb : ‖b‖ = a := by rw [← h.1,dist_comm,dist_eq_norm]
  have hc : ‖c‖ = a := by rw [← h.2.1,dist_comm,dist_eq_norm]
  have hd : ‖b-c‖ = a := by unfold b c; rw [sub_sub_sub_cancel_right,← dist_eq_norm,h.2.2]
  have hi : ⟪b,c⟫ = a^2 / 2 := by
    have e := norm_sub_sq_real b c
    rw [hb,hc,hd] at e
    linarith
  have he : dev p (blend t u v) - dev p (blend t x y) = (u-x) • b + (v-y) • c := by
    rw [dev_blend,dev_blend]
    unfold b c
    module
  have hl : dist (dev p (blend t x y)) (dev p (blend t u v)) =
      a * Real.sqrt ((u-x)^2+(u-x)*(v-y)+(v-y)^2) := by
    rw [dist_comm,dist_eq_norm,he]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    have hz : 0 ≤ (u-x)^2+(u-x)*(v-y)+(v-y)^2 := by nlinarith [sq_nonneg ((u-x)+(v-y))]
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
      sq_abs,sq_abs,hb,hc,hi,mul_pow,Real.sq_sqrt hz]
    ring
  rw [hl]
  apply Pieces.face _ _ t.1 t.2.1 t.2.2 (u-x) (v-y)
  intro i
  unfold blend
  ring

theorem Walk.pieces (ha : 0 < a) (eq : ∀ t ∈ T, EqualSides p a t)
    (h : Walk p T x y l) : Pieces a x.val y.val l := by
  induction h with
  | stay => exact .stay _
  | step t ht hx hy _ ih => exact ((eq t ht).segment ha hx hy).join ih

def atlas (C : Complex T) (p : V → Plane) {a : ℝ} (ha : 0 < a)
    (eq : ∀ t ∈ T, EqualSides p a t) :
    EquilateralAtlas (Point T) V (intrinsic p) a where
  side := ha
  vertex := vertex C
  μ := Subtype.val
  unit := fun _ => rfl
  total := fun x => by
    obtain ⟨t,_,hx⟩ := x.property
    exact hx.total
  chains := by
    intro x y r hr
    obtain ⟨l,hl,h⟩ := exists_lt_of_csInf_lt (C.paths p x y) hr
    exact ⟨l,h,Walk.pieces ha eq hl⟩

theorem equilateral_cost (C : Complex T) (ha : 0 < a) (eq : ∀ t ∈ T, EqualSides p a t)
    (P : Finset V) (hp : P.Nonempty) :
    ratio * a * ((P.card : ℝ) - 1) ≤ cost C p P :=
  equilateral_lower (atlas C p ha eq) P hp

omit [Fintype V] in
theorem InFace.first (t : Face V) : InFace t (atom t.1) := by
  refine ⟨0,0,le_rfl,le_rfl,by norm_num,?_⟩
  funext i; simp [blend]

omit [Fintype V] in
theorem InFace.second (t : Face V) : InFace t (atom t.2.1) := by
  refine ⟨1,0,by norm_num,le_rfl,by norm_num,?_⟩
  funext i; simp [blend]

omit [Fintype V] in
theorem InFace.third (t : Face V) : InFace t (atom t.2.2) := by
  refine ⟨0,1,le_rfl,by norm_num,by norm_num,?_⟩
  funext i; simp [blend]

theorem Complex.same_face (C : Complex T) (p : V → Plane)
    {t : Face V} (ht : t ∈ T) {i j : V} (hi : InFace t (atom i)) (hj : InFace t (atom j)) :
    distances C p i j = dist (p i) (p j) := by
  refine le_antisymm ?_ (C.develop p i j)
  have he := (direct p t ht (x := vertex C i) (y := vertex C j) hi hj).cost
  simpa only [vertex, dev_atom] using! he

end GilbertPollak.Surface
end

/-!
## The marked inequality for all connected equilateral triangular complexes

Arbitrary combinatorics, noninjective developments and arbitrary markings
are permitted. The proof of the bottleneck bound uses an arbitrary path
through faces and does not require the complex to be a disk.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p : V → Plane} {a : ℝ} {t : Face V}

omit [Fintype V] in
theorem InFace.support {f : V → ℝ} (h : InFace t f) {i : V} (hi : f i ≠ 0) :
    i = t.1 ∨ i = t.2.1 ∨ i = t.2.2 := by
  obtain ⟨x,y,_,_,_,rfl⟩ := h
  by_contra! hne
  exact hi (by simp [blend,atom,hne])

omit [Fintype V] in
theorem InFace.vertex {f : V → ℝ} (h : InFace t f) {i : V} (hi : f i ≠ 0) :
    InFace t (atom i) := by
  rcases h.support hi with rfl|rfl|rfl
  · exact .first _
  · exact .second _
  · exact .third _

omit [Fintype V] in
theorem EqualSides.le (e : EqualSides p a t) (ha : 0 < a) {f g : V → ℝ}
    (h : InFace t f) (k : InFace t g) {i j : V} (hi : f i ≠ 0) (hj : g j ≠ 0) :
    dist (p i) (p j) ≤ a := by
  obtain ⟨u,v,w⟩ := e
  rcases h.support hi with rfl|rfl|rfl <;> rcases k.support hj with rfl|rfl|rfl <;>
    first | exact u.le | exact v.le | exact w.le | exact (dist_self _).le.trans ha.le
          | rw [dist_comm]; first | exact u.le | exact v.le | exact w.le

theorem Point.nonzero (x : Point T) : ∃ i, x.val i ≠ 0 := by
  obtain ⟨t,_,h⟩ := x.property
  by_contra! hh
  have he := h.total
  simp [hh] at he

theorem Complex.bottle_bound (C : Complex T) (ha : 0 < a)
    (eq : ∀ t ∈ T, EqualSides p a t) (i j : V) :
    bottle (distances C p) i j ≤ a := by
  let W := C.dist_weights p
  have step {t : Face V} (ht : t ∈ T) {x y : Point T}
      (hx : InFace t x.val) (hy : InFace t y.val) {u v : V}
      (hu : x.val u ≠ 0) (hv : y.val v ≠ 0) : bottle (distances C p) u v ≤ a := by
    apply (W.bottle_le _ _).trans
    rw [C.same_face p ht (hx.vertex hu) (hy.vertex hv)]
    exact (eq _ ht).le ha hx hy hu hv
  have travel {x y : Point T} {l : ℝ} (h : Walk p T x y l)
      {u v : V} (hu : x.val u ≠ 0) (hv : y.val v ≠ 0) : bottle (distances C p) u v ≤ a := by
    induction h generalizing u with
    | stay x =>
      obtain ⟨t,ht,hx⟩ := x.property
      exact step ht hx hx hu hv
    | @step x y z r t ht hx hy _ ih =>
      obtain ⟨w,hw⟩ := Point.nonzero y
      exact (W.ultra.tri u w v).trans (max_le (step ht hx hy hu hw) (ih hw hv))
  obtain ⟨_,h⟩ := C.paths p (vertex C i) (vertex C j)
  exact travel h (by simp [vertex]) (by simp [vertex])

/-- Theorem 2 for equilateral faces, allowing any gluing pattern admitted
by the barycentric model. -/
theorem equilateral_all_marks (C : Complex T) (ha : 0 < a)
    (eq : ∀ t ∈ T, EqualSides p a t) : AllMarks (intrinsic p) (vertex C) := by
  intro P hp
  exact equilateral_marked (atlas C p ha eq) P hp (C.dist_weights p) (C.bottle_bound ha eq)

end GilbertPollak.Surface
end

/-!
## Compactness and existence of a Steiner minimum in each presentation

The topology here is the one induced by the intrinsic pseudometric.
In particular the proof includes zero-length sides.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}

def delta : Set (ℝ × ℝ) := {w | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}

theorem delta_compact : IsCompact delta := by
  apply ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro w ⟨h,k,l⟩
    exact ⟨⟨h,by linarith⟩,⟨k,by linarith⟩⟩

omit [Fintype V] in
def patch (t : ↥T) (w : ↥delta) : Point T :=
  ⟨blend t w.val.1 w.val.2, t.val,t.property,w.val.1,w.val.2,w.property.1,
    w.property.2.1,w.property.2.2,rfl⟩

omit [Fintype V] in
theorem patch_in (t : ↥T) (w : ↥delta) : InFace t (patch t w).val :=
  ⟨_,_,w.property.1,w.property.2.1,w.property.2.2,rfl⟩

theorem Complex.patch_dist (C : Complex T) (p : V → Plane) (t : ↥T) (w z : ↥delta) :
    intrinsic p (patch t w) (patch t z) =
      dist (dev p (patch t w).val) (dev p (patch t z).val) := by
  apply le_antisymm _ (C.short p _ _)
  exact (direct p t t.property (patch_in t w) (patch_in t z)).cost

@[instance_reducible] def Complex.metric (C : Complex T) (p : V → Plane) : PseudoMetricSpace (Point T) :=
  (C.weight p).pseudo (C.triangle p)

private theorem continuous_chart {X : Type*} [PseudoMetricSpace X]
    (k : ↥delta → X) (f : ↥delta → Plane) (hf : Continuous f)
    (h : ∀ w z, dist (k w) (k z) = dist (f w) (f z)) : Continuous k := by
  apply continuous_iff_continuousAt.mpr
  intro w
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simp_rw [h]
  exact tendsto_iff_dist_tendsto_zero.mp (hf.tendsto w)

private theorem proper_of_compact {X : Type*} [PseudoMetricSpace X] [CompactSpace X] :
    ProperSpace X := ⟨fun _ _ => Metric.isClosed_closedBall.isCompact⟩

private theorem compact_of_patches {X I : Type*} [Finite I]
    (m : PseudoMetricSpace X) (k : I → ↥delta → X)
    (f : I → ↥delta → Plane) (hf : ∀ i, Continuous (f i))
    (h : ∀ i w z, @dist X m.toDist (k i w) (k i z) = dist (f i w) (f i z))
    (cover : (⋃ i, Set.range (k i)) = Set.univ) : @ProperSpace X m := by
  let := m
  let : CompactSpace ↥delta := isCompact_iff_compactSpace.mp delta_compact
  have hc (i : I) := continuous_chart (k i) _ (hf i) (h i)
  let : CompactSpace X := ⟨cover ▸ isCompact_iUnion (fun i => isCompact_range (hc i))⟩
  exact proper_of_compact

theorem Complex.proper (C : Complex T) (p : V → Plane) :
    @ProperSpace (Point T) (C.metric p) := by
  apply compact_of_patches (C.metric p) (fun t : ↥T => patch t)
    (fun t w => dev p (patch t w).val) _ (C.patch_dist p)
  · apply Set.eq_univ_of_forall
    rintro ⟨u,t,ht,x,y,hx,hy,hxy,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,⟨(x,y),hx,hy,hxy⟩,rfl⟩
  · intro t
    simp only [patch, dev_blend]
    fun_prop

theorem Complex.attained (C : Complex T) (p : V → Plane) (P : Finset V) (hp : P.Nonempty) :
    ∃ Q, P.image (vertex C) ⊆ Q ∧ Net (intrinsic p) Q (cost C p P) := by
  let := C.metric p
  let : ProperSpace (Point T) := C.proper p
  exact steiner_attained (hp.image (vertex C))

end GilbertPollak.Surface
end

/-!
## Exact scaling of both objective functions
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {P : Finset X} {d e : X → X → ℝ} {a l : ℝ}

theorem Net.scale (h : Net d P l) (he : ∀ x y, e x y = a * d x y) :
    Net e P (a*l) := by
  induction h with
  | point => rw [mul_zero]; exact .point _
  | edge => rw [← he]; exact .edge _ _
  | join _ _ hx hy ia ib => rw [mul_add]; exact ia.join ib hx hy

theorem steiner_scale_le (U : Weights e) (hp : P.Nonempty)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) :
    steiner e P ≤ a * steiner d P := by
  rw [← div_le_iff₀' ha]
  apply le_steiner hp
  intro Q l incl N
  exact (div_le_iff₀' ha).mpr ((N.scale he).steiner_le U.nn incl)

theorem steiner_scale (W : Weights d) (U : Weights e) (hp : P.Nonempty)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) :
    steiner e P = a * steiner d P := by
  apply le_antisymm (steiner_scale_le U hp ha he)
  have he' : ∀ x y, d x y = a⁻¹ * e x y := by
    intro x y
    rw [he,inv_mul_cancel_left₀ ha.ne']
  have h := steiner_scale_le W hp (inv_pos.mpr ha) he'
  rwa [inv_mul_eq_div,le_div_iff₀' ha] at h

variable [Fintype X]

theorem bottle_scale_le (W : Weights d) (U : Weights e)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) (x y : X) :
    a * bottle d x y ≤ bottle e x y := by
  let b := fun i j => a * bottle d i j
  have B : Ultra b := by
    refine ⟨fun _ _ => mul_nonneg ha.le (W.bottle_nn _ _),?_,?_,?_⟩
    · intro i; simp [b,W.ultra.self]
    · intro i j; unfold b; rw [W.ultra.swap]
    · intro i j k
      unfold b
      rw [← mul_max_of_nonneg _ _ ha.le]
      exact mul_le_mul_of_nonneg_left (W.ultra.tri _ _ _) ha.le
  exact U.greatest B (by
    intro i j; rw [he]; exact mul_le_mul_of_nonneg_left (W.bottle_le _ _) ha.le) x y

theorem marked_scale_le (W : Weights d) (U : Weights e) (hp : P.Nonempty)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) :
    marked e P ≤ a * marked d P := by
  have he' : ∀ x y, d x y = a⁻¹ * e x y := by
    intro x y; rw [he,inv_mul_cancel_left₀ ha.ne']
  have hb (x y : X) : bottle e x y = a * bottle d x y := by
    have h := bottle_scale_le U W (inv_pos.mpr ha) he' x y
    rw [inv_mul_eq_div,div_le_iff₀' ha] at h
    exact le_antisymm h (bottle_scale_le W U ha he x y)
  rw [← div_le_iff₀' ha]
  apply le_span hp
  intro l N
  exact (div_le_iff₀' ha).mpr ((N.scale hb).span_le U.bottle_nn)

theorem marked_scale (W : Weights d) (U : Weights e) (hp : P.Nonempty)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) :
    marked e P = a * marked d P := by
  apply le_antisymm (marked_scale_le W U hp ha he)
  have he' : ∀ x y, d x y = a⁻¹ * e x y := by
    intro x y; rw [he,inv_mul_cancel_left₀ ha.ne']
  have h := marked_scale_le U W hp (inv_pos.mpr ha) he'
  rwa [inv_mul_eq_div,le_div_iff₀' ha] at h

namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p q : V → Plane} {x y : Point T}

theorem Walk.scale (ha : 0 < a) (h : Walk p T x y l) : Walk (a • p) T x y (a*l) := by
  have hdev (u : V → ℝ) : dev (a • p) u = a • dev p u := by
    simp only [dev, Pi.smul_apply, Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  induction h with
  | stay => rw [mul_zero]; exact .stay _
  | @step x y z l t ht hx hy _ ih =>
    have hh := Walk.step t ht hx hy ih
    rw [hdev,hdev,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos ha,← dist_eq_norm,← mul_add] at hh
    exact hh

theorem Complex.intrinsic_scale_le (C : Complex T) (ha : 0 < a)
    (p : V → Plane) (x y : Point T) :
    intrinsic (a • p) x y ≤ a * intrinsic p x y := by
  rw [← div_le_iff₀' ha]
  exact C.lower fun _ h => (div_le_iff₀' ha).mpr (h.scale ha).cost

theorem Complex.scale (C : Complex T) (ha : 0 < a)
    (p : V → Plane) (x y : Point T) :
    intrinsic (a • p) x y = a * intrinsic p x y := by
  have h := C.intrinsic_scale_le (inv_pos.mpr ha) (a • p) x y
  rw [inv_smul_smul₀ ha.ne',inv_mul_eq_div,le_div_iff₀' ha] at h
  exact le_antisymm (C.intrinsic_scale_le ha p x y) h

theorem Complex.scale_cost (C : Complex T) (ha : 0 < a) (p : V → Plane)
    {P : Finset V} (hp : P.Nonempty) : cost C (a • p) P = a * cost C p P :=
  steiner_scale (C.weight p) (C.weight _) (hp.image _) ha (C.scale ha p)

theorem Complex.scale_marked (C : Complex T) (ha : 0 < a) (p : V → Plane)
    {P : Finset V} (hp : P.Nonempty) :
    marked (distances C (a • p)) P = a * marked (distances C p) P :=
  marked_scale (C.dist_weights p) (C.dist_weights _) hp ha
    (fun i j => C.scale ha p (vertex C i) (vertex C j))

end Surface
end GilbertPollak
end
