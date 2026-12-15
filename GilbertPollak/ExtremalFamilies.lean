module

public import GilbertPollak.Networks

@[expose] public section

/-!
## The bottleneck metric and marked cost

The max-min cut definition is convenient for variations. The Prim argument
below proves the full-mark identity directly from cuts.
-/

noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] [Fintype X] {d b : X → X → ℝ} {S T : Finset X}

structure Weights (d : X → X → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  swap : ∀ x y, d x y = d y x

def thresholds (d : X → X → ℝ) (x y : X) : Set ℝ :=
  {t | t = 0 ∨ ∃ S : Finset X, x ∈ S ∧ y ∉ S ∧ ∀ u ∈ S, ∀ v ∉ S, t ≤ d u v}

def bottle (d : X → X → ℝ) (x y : X) := sSup (thresholds d x y)
def marked (d : X → X → ℝ) (P : Finset X) := span (bottle d) P

omit [Fintype X] [DecidableEq X] in
theorem thresholds_zero (d : X → X → ℝ) (x y : X) : 0 ∈ thresholds d x y := Or.inl rfl

omit [Fintype X] [DecidableEq X] in
theorem Weights.thresholds_bound (W : Weights d) (x y : X) :
    d x y ∈ upperBounds (thresholds d x y) := by
  rintro t (rfl|⟨S,hx,hy,h⟩)
  · exact W.nn x y
  · exact h x hx y hy

omit [Fintype X] [DecidableEq X] in
theorem Weights.bottle_le (W : Weights d) (x y : X) : bottle d x y ≤ d x y :=
  csSup_le ⟨0,thresholds_zero _ _ _⟩ (W.thresholds_bound x y)

omit [Fintype X] [DecidableEq X] in
theorem Weights.bottle_nn (W : Weights d) (x y : X) : 0 ≤ bottle d x y :=
  le_csSup ⟨_,W.thresholds_bound x y⟩ (thresholds_zero _ _ _)

omit [Fintype X] [DecidableEq X] in
theorem Weights.cut (W : Weights d) {x y : X} {t : ℝ} (hx : x ∈ S) (hy : y ∉ S)
    (ht : ∀ u ∈ S, ∀ v ∉ S, t ≤ d u v) : t ≤ bottle d x y :=
  le_csSup ⟨_,W.thresholds_bound x y⟩ (Or.inr ⟨S,hx,hy,ht⟩)

theorem Weights.ultra (W : Weights d) : Ultra (bottle d) := by
  have rev : ∀ x y, bottle d x y ≤ bottle d y x := by
    intro x y
    apply csSup_le ⟨0, thresholds_zero _ _ _⟩
    rintro t (rfl|⟨S,hx,hy,h⟩)
    · exact W.bottle_nn _ _
    · apply W.cut (S := Sᶜ) (by simpa) (by simpa)
      intro u hu v hv
      rw [W.swap]
      exact h v (by simpa using hv) u (by simpa using hu)
  refine ⟨W.bottle_nn,fun x => le_antisymm ((W.bottle_le x x).trans_eq (W.self x))
    (W.bottle_nn _ _), fun x y => le_antisymm (rev x y) (rev y x), ?_⟩
  intro x y z
  apply csSup_le ⟨0,thresholds_zero _ _ _⟩
  rintro t (rfl|⟨S,hx,hz,h⟩)
  · exact le_max_of_le_left (W.bottle_nn _ _)
  · by_cases hy : y ∈ S
    · exact le_max_of_le_right (W.cut hy hz h)
    · exact le_max_of_le_left (W.cut hx hy h)

omit [DecidableEq X] in
/-- The bottleneck metric is the greatest ultrametric below the given weights. -/
theorem Weights.greatest (W : Weights d) (U : Ultra b) (h : ∀ x y, b x y ≤ d x y)
    (x y : X) : b x y ≤ bottle d x y := by
  rcases (U.nn x y).eq_or_lt with he|hp
  · rw [← he]; exact W.bottle_nn _ _
  let S := univ.filter (fun z => b x z < b x y)
  apply W.cut (S := S) (by simp [S,U.self,hp]) (by simp [S])
  intro u hu v hv
  have h1 : b x u < b x y := (mem_filter.mp hu).2
  have h2 : b x y ≤ b x v := le_of_not_gt (fun e => hv (mem_filter.mpr ⟨mem_univ _,e⟩))
  apply le_trans _ (h u v)
  have hc := h2.trans (U.tri x u v)
  exact (le_max_iff.mp hc).resolve_left (not_le_of_gt h1)

theorem Weights.strict (W : Weights d) (pos : ∀ x y, x ≠ y → 0 < d x y)
    (x y : X) (hxy : x ≠ y) : 0 < bottle d x y := by
  obtain ⟨z,hz,hmin⟩ := exists_min_image (univ.erase x) (d x)
    ⟨y,mem_erase.mpr ⟨hxy.symm,mem_univ y⟩⟩
  apply lt_of_lt_of_le (pos x z (ne_of_mem_erase hz).symm)
  apply W.cut (S := {x}) (by simp) (by simpa using hxy.symm)
  intro u hu v hv
  rw [mem_singleton.mp hu]
  exact hmin v (by simpa using hv)

omit [Fintype X] in
theorem Ultra.insert_mono (U : Ultra b) (x : X) (hs : S.Nonempty) :
    span b S ≤ span b (insert x S) := by
  by_cases hx : x ∈ S
  · rw [insert_eq_of_mem hx]
  obtain ⟨y,hy,hmin⟩ := exists_min_image S (b x) hs
  rw [U.insert_cost hx hy hmin]
  exact le_add_of_nonneg_right (U.nn _ _)

omit [Fintype X] in
theorem Ultra.subset_mono (U : Ultra b) (hs : S.Nonempty) (hst : S ⊆ T) :
    span b S ≤ span b T := by
  have h : ∀ A : Finset X, span b S ≤ span b (S ∪ A) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert x B _ ih =>
      rw [union_insert]
      exact ih.trans (U.insert_mono _ (hs.mono subset_union_left))
  simpa [union_eq_right.mpr hst] using h T

omit [Fintype X] in
theorem Ultra.strict_insert (U : Ultra b) (pos : ∀ x y, x ≠ y → 0 < b x y)
    {x : X} (hx : x ∉ S) (hs : S.Nonempty) :
    span b S < span b (insert x S) := by
  obtain ⟨y,hy,hmin⟩ := exists_min_image S (b x) hs
  rw [U.insert_cost hx hy hmin]
  exact lt_add_of_pos_right _ (pos _ _ (by rintro rfl; contradiction))

/-- Prim's algorithm with the same edge prices in d and its bottleneck metric. -/
theorem Weights.prim (W : Weights d) (hs : S.Nonempty) (hn : S ≠ univ) :
    ∃ x ∉ S, ∃ y ∈ S, bottle d x y = d x y ∧
      ∀ z ∈ S, bottle d x y ≤ bottle d x z := by
  have hc : Sᶜ.Nonempty := by
    by_contra h
    apply hn
    ext x; simp
    by_contra h'
    exact h ⟨x,by simpa using h'⟩
  obtain ⟨⟨x,y⟩,hp,hmin⟩ := exists_min_image (Sᶜ ×ˢ S) (fun p => d p.1 p.2)
    (hc.product hs)
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h : ∀ z ∈ S, d x y ≤ bottle d x z := by
    intro z hz
    refine W.cut hx (by simpa using hz) ?_
    intro u hu v hv
    exact hmin (u,v) (mem_product.mpr ⟨hu, by simpa using hv⟩)
  exact ⟨x,by simpa using hx,y,hy,le_antisymm (W.bottle_le _ _) (h _ hy),
      fun z hz => (W.bottle_le _ _).trans (h z hz)⟩

theorem Weights.full (W : Weights d) (hX : (univ : Finset X).Nonempty) :
    marked d univ = span d univ := by
  apply le_antisymm (span_mono hX W.bottle_nn W.bottle_le)
  have step : ∀ S : Finset X, S.Nonempty → span d S ≤ span (bottle d) S →
      span d univ ≤ span (bottle d) univ := by
    suffices aux : ∀ n : ℕ, ∀ S : Finset X, Sᶜ.card = n → S.Nonempty →
        span d S ≤ span (bottle d) S → span d univ ≤ span (bottle d) univ from
      fun S hs h => aux _ S rfl hs h
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hcard hs hle
      by_cases he : S = univ
      · simpa [he] using hle
      obtain ⟨x,hx,y,hy,hxy,hm⟩ := W.prim hs he
      have hlt : (insert x S)ᶜ.card < n := by
        rw [← hcard]
        apply card_lt_card
        constructor
        · intro z hz
          simp at hz ⊢
          exact hz.2
        · intro h
          have h' := h (show x ∈ Sᶜ by simpa using hx)
          simp at h'
      apply ih _ hlt _ rfl (insert_nonempty _ _)
      rw [W.ultra.insert_cost hx hy hm,hxy]
      exact (span_insert_le W.nn hy x).trans (add_le_add hle le_rfl)
  obtain ⟨x,_⟩ := hX
  exact step {x} (singleton_nonempty _) (by rw [span_singleton W.nn,span_singleton W.bottle_nn])

end GilbertPollak
end

/-!
## Stability of the marked cost under two-sided variations

Instead of tracking an MST across a tie, change the levels of the
ultrametric. The perturbed minorant remains ultrametric. Its marked
cost is exactly affine as long as the original order is preserved.
-/

noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical

variable {X : Type*} [DecidableEq X] [Fintype X] {b d : X → X → ℝ}

def shift (b : X → X → ℝ) (δ : ℝ → ℝ) (t : ℝ) (x y : X) :=
  b x y + t * δ (b x y)

def Respects (b c : X → X → ℝ) : Prop :=
  ∀ x y u v, b x y ≤ b u v → c x y ≤ c u v

omit [DecidableEq X] [Fintype X] in
theorem shift_tendsto (b : X → X → ℝ) (δ : ℝ → ℝ) (x y : X) :
    Tendsto (fun t => shift b δ t x y) (𝓝 0) (𝓝 (b x y)) := by
  simpa [shift] using
    (tendsto_const_nhds (x := b x y)).add ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (δ (b x y)))

omit [DecidableEq X] in
theorem shift_order (b : X → X → ℝ) (δ : ℝ → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Respects b (shift b δ t) := by
  unfold Respects
  refine eventually_all.mpr fun x => eventually_all.mpr fun y =>
    eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
  by_cases h : b x y ≤ b u v
  · rcases h.eq_or_lt with he|hl
    · exact Eventually.of_forall fun _ _ => by simp [shift,he]
    · exact ((shift_tendsto b δ x y).eventually_lt (shift_tendsto b δ u v) hl).mono
        fun _ hh _ => hh.le
  · exact Eventually.of_forall fun _ ht => (h ht).elim

omit [DecidableEq X] [Fintype X] in
theorem Ultra.shifted (U : Ultra b) {δ : ℝ → ℝ} (hz : δ 0 = 0)
    {t : ℝ} (h : Respects b (GilbertPollak.shift b δ t)) :
    Ultra (GilbertPollak.shift b δ t) := by
  refine ⟨?_,fun x => by simp [GilbertPollak.shift,U.self,hz],
    fun x y => by simp [GilbertPollak.shift,U.swap x y], ?_⟩
  · intro x y
    have hh := h x x x y (by rw [U.self]; exact U.nn x y)
    simpa [GilbertPollak.shift,U.self,hz] using hh
  · intro x y z
    rcases le_max_iff.mp (U.tri x y z) with hab | hbc
    · exact le_max_of_le_left (h _ _ _ _ hab)
    · exact le_max_of_le_right (h _ _ _ _ hbc)

omit [Fintype X] in
theorem Ultra.span_midpoint (U : Ultra b) {δ : ℝ → ℝ} (hz : δ 0 = 0)
    {t : ℝ} (hp : Respects b (shift b δ t)) (hm : Respects b (shift b δ (-t)))
    (P : Finset X) :
    span (shift b δ t) P + span (shift b δ (-t)) P = 2 * span b P := by
  have Up := U.shifted hz hp
  have Um := U.shifted hz hm
  induction P using Finset.induction_on with
  | empty =>
    have zero : ∀ e : X → X → ℝ, span e ∅ = 0 := by
      intro e
      have hh : {r | Net e ∅ r} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact not_nonempty_empty h.vertices
      rw [span, hh, Real.sInf_empty]
    rw [zero, zero, zero, mul_zero, add_zero]
  | insert x S hx ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨y,hy,hmin⟩ := exists_min_image S (b x) hS
      rw [Up.insert_cost hx hy (fun z hz' => hp _ _ _ _ (hmin z hz')),
          Um.insert_cost hx hy (fun z hz' => hm _ _ _ _ (hmin z hz')),
          U.insert_cost hx hy hmin]
      unfold GilbertPollak.shift at *
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp only [insert_empty_eq, span_singleton U.nn, span_singleton Up.nn, span_singleton Um.nn]
      norm_num

/-- If the old active pairs have the stated supporting lines,
all other off-diagonal comparisons persist by strictness at zero. -/
theorem Weights.stable (W : Weights d) {δ : ℝ → ℝ} (hz : δ 0 = 0)
    (D : ℝ → X → X → ℝ) (wd : ∀ᶠ t in 𝓝 (0 : ℝ), Weights (D t))
    (lim : ∀ x y, Tendsto (fun t => D t x y) (𝓝 0) (𝓝 (d x y)))
    (support : ∀ x y, x ≠ y → d x y = bottle d x y →
      ∀ᶠ t in 𝓝 (0 : ℝ), d x y + t * δ (d x y) ≤ D t x y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y, shift (bottle d) δ t x y ≤ D t x y := by
  refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
  by_cases e : x = y
  · subst y
    exact wd.mono fun t wt => by simp [shift, W.ultra.self, hz, wt.self]
  rcases (W.bottle_le x y).eq_or_lt with he|hl
  · simpa only [shift, he] using support x y e he.symm
  · exact ((shift_tendsto (bottle d) δ x y).eventually_lt (lim x y) hl).mono fun _ h => h.le

omit [DecidableEq X] [Fintype X] in
theorem eventually_both {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0 : ℝ), p t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p t ∧ p (-t) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  exact hp.and (hn.eventually hp)

theorem Weights.marked_midpoint (W : Weights d) {δ : ℝ → ℝ} (hz : δ 0 = 0)
    (D : ℝ → X → X → ℝ) (wd : ∀ᶠ t in 𝓝 (0 : ℝ), Weights (D t))
    (lim : ∀ x y, Tendsto (fun t => D t x y) (𝓝 0) (𝓝 (d x y)))
    (support : ∀ x y, x ≠ y → d x y = bottle d x y →
      ∀ᶠ t in 𝓝 (0 : ℝ), d x y + t * δ (d x y) ≤ D t x y)
    (P : Finset X) (hP : P.Nonempty) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 2 * marked d P ≤ marked (D t) P + marked (D (-t)) P := by
  have h := eventually_both ((shift_order (bottle d) δ).and (wd.and (W.stable hz D wd lim support)))
  apply h.mono
  rintro t ⟨⟨p,wp,hp⟩,m,wm,hm⟩
  unfold marked
  rw [← W.ultra.span_midpoint hz p m P]
  exact add_le_add
    (span_mono hP (W.ultra.shifted hz p).nn (wp.greatest (W.ultra.shifted hz p) hp))
    (span_mono hP (W.ultra.shifted hz m).nn (wm.greatest (W.ultra.shifted hz m) hm))

end GilbertPollak
end

/-!
## The dimension count in Proposition 9

Use one real variable per distinct active length. The linear map with
components D_e(w) - λ(length e) is injective at the chosen extremum.
This also handles redundant equations.
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace

variable {E W X : Type*} [Fintype E] [AddCommGroup W] [Module ℝ W]

def levels (len : E → ℝ) : Finset ℝ := univ.image len
def level (len : E → ℝ) (e : E) : ↥(levels len) :=
  ⟨len e, mem_image_of_mem _ (mem_univ _)⟩

def residual (len : E → ℝ) (slope : E → W →ₗ[ℝ] ℝ) :
    (W × (↥(levels len) → ℝ)) →ₗ[ℝ] (E → ℝ) where
  toFun p e := slope e p.1 - p.2 (level len e)
  map_add' := by
    intro x y
    funext e
    simp
    ring
  map_smul' := by
    intro r p
    funext e
    simp [mul_sub]

theorem rank_count [FiniteDimensional ℝ W] (len : E → ℝ)
    (pos : ∀ e, 0 < len e) (slope : E → W →ₗ[ℝ] ℝ)
    (rigid : ∀ w : W, ∀ δ : ℝ → ℝ, δ 0 = 0 →
      (∀ e, slope e w = δ (len e)) → w = 0) :
    Module.finrank ℝ W + (levels len).card ≤ Fintype.card E := by
  have inj : Function.Injective (residual len slope) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨w,f⟩ h
    have eq : ∀ e, slope e w = f (level len e) :=
      fun e => sub_eq_zero.mp (congrFun h e)
    let δ : ℝ → ℝ := fun a => if ha : a ∈ levels len then f ⟨a,ha⟩ else 0
    have hz : δ 0 = 0 := by
      have hh : (0 : ℝ) ∉ levels len := by
        intro h0
        obtain ⟨e,_,he⟩ := mem_image.mp h0
        exact (pos e).ne' he
      simp [δ,hh]
    have hw := rigid w δ hz fun e => by
      rw [eq]
      have hmem : len e ∈ levels len := (level len e).property
      unfold δ
      rw [dite_eq_left hmem]
      rfl
    subst w
    have hf : f = 0 := by
      funext a
      obtain ⟨e,_,he⟩ := mem_image.mp a.property
      have h' : level len e = a := Subtype.ext he
      rw [← h', ← eq]
      exact map_zero _
    subst f
    rfl
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at h

theorem norm_support (p q : Plane) (hp : 0 < ‖p‖) (t : ℝ) :
    ‖p‖ + t * (⟪p,q⟫ / ‖p‖) ≤ ‖p + t • q‖ := by
  have h := real_inner_le_norm p (p + t • q)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  rw [← mul_div_assoc, add_div' _ _ _ hp.ne', div_le_iff₀ hp]
  linarith

variable [Fintype X]

def energy (p : X → Plane) := ∑ x, ‖p x‖^2

/-- After fixing the origin, the sum of squares already suffices
as the strictly convex secondary objective. -/
theorem energy_strict (p v : X → Plane) (hv : v ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    2 * energy p < energy (p + t • v) + energy (p + (-t) • v) := by
  have hx : ∃ x, v x ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨x,hx⟩ := hx
  have hs : 0 < ∑ i, 2 * ‖t • v i‖^2 :=
    sum_pos' (fun _ _ => by positivity)
      ⟨x,mem_univ _,mul_pos (by norm_num) (sq_pos_of_pos
        (norm_pos_iff.mpr (smul_ne_zero ht hx)))⟩
  have he : energy (p + t • v) + energy (p + (-t) • v) =
      2 * energy p + ∑ i, 2 * ‖t • v i‖^2 := by
    unfold energy
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,neg_smul,← sub_eq_add_neg,
      norm_sub_sq_real,norm_add_sq_real]
    ring
  rw [he]
  exact lt_add_of_pos_right _ hs

/-- The derivative of length on an active edge. -/
def edgeSlope (p : X → Plane) (v : W →ₗ[ℝ] (X → Plane)) (x y : X) : W →ₗ[ℝ] ℝ where
  toFun w := ⟪p x - p y, v w x - v w y⟫ / ‖p x - p y‖
  map_add' := by
    intro a b
    rw [map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm, inner_add_right, add_div]
  map_smul' := by
    intro a w
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, real_inner_smul_right,
      RingHom.id_apply, smul_eq_mul, mul_div_assoc]

end GilbertPollak
end

/-!
## From an extremal family to one active length

The input lists exactly the geometric and extremal properties used below.
In particular, no inequality for Steiner networks is one of these fields.
-/
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace

variable {X E W : Type*} [DecidableEq X] [Fintype X] [Fintype E]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- Endpoints of the active edges, with arbitrary orientation. -/
structure ActiveGraph (d : X → X → ℝ) (E : Type*) where
  src : E → X
  dst : E → X
  positive : ∀ e, 0 < d (src e) (dst e)
  active : ∀ e, d (src e) (dst e) = bottle d (src e) (dst e)
  covers : ∀ x y, x ≠ y → d x y = bottle d x y →
    ∃ e, (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x)

variable {d : X → X → ℝ} {P : Finset X}

def ActiveGraph.len (G : ActiveGraph d E) (e : E) := d (G.src e) (G.dst e)

/-- Local variational data, with one point fixed or the translation
otherwise normalized. D w t is the intrinsic vertex distance at time t. -/
structure ExtremalFamily (d : X → X → ℝ) (P : Finset X) (G : ActiveGraph d E)
    (W : Type*) [AddCommGroup W] [Module ℝ W] where
  weights : Weights d
  p : X → Plane
  v : W →ₗ[ℝ] (X → Plane)
  inj : Function.Injective v
  D : W → ℝ → X → X → ℝ
  regular : ∀ w, ∀ᶠ t in 𝓝 (0:ℝ), Weights (D w t)
  cont : ∀ w x y, Tendsto (fun t => D w t x y) (𝓝 0) (𝓝 (d x y))
  straight : ∀ e, ‖p (G.src e) - p (G.dst e)‖ = G.len e
  develops : ∀ w, ∀ᶠ t in 𝓝 (0:ℝ), ∀ e,
    ‖(p + t • v w) (G.src e) - (p + t • v w) (G.dst e)‖ ≤ D w t (G.src e) (G.dst e)
  best : ∀ w, ∀ᶠ t in 𝓝 (0:ℝ),
    marked (D w t) P ≤ marked d P ∧
    (marked (D w t) P = marked d P → energy (p + t • v w) ≤ energy p)

namespace ExtremalFamily
variable {G : ActiveGraph d E} (F : ExtremalFamily d P G W)

def slope (e : E) : W →ₗ[ℝ] ℝ := edgeSlope F.p F.v (G.src e) (G.dst e)

omit [Fintype E] [FiniteDimensional ℝ W] in
theorem support (w : W) (e : E) :
    ∀ᶠ t in 𝓝 (0:ℝ), G.len e + t * F.slope e w ≤ F.D w t (G.src e) (G.dst e) := by
  apply (F.develops w).mono
  intro t ht
  have hp := G.positive e
  change 0 < G.len e at hp
  rw [← F.straight e] at hp ⊢
  apply (norm_support _ (F.v w (G.src e) - F.v w (G.dst e)) hp t).trans
  have h := ht e
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub] at h
  exact h

omit [Fintype E] [FiniteDimensional ℝ W] in
theorem all_support (w : W) (δ : ℝ → ℝ) (matchLevel : ∀ e, F.slope e w = δ (G.len e))
    (x y : X) (hne : x ≠ y) (he : d x y = bottle d x y) :
    ∀ᶠ t in 𝓝 (0:ℝ), d x y + t * δ (d x y) ≤ F.D w t x y := by
  obtain ⟨e,he⟩ := G.covers x y hne he
  have hs := F.support w e
  simp only [matchLevel,ActiveGraph.len] at hs
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hs
  · apply (hs.and (F.regular w)).mono
    rintro t ⟨hl,hw⟩
    rw [F.weights.swap, hw.swap]
    exact hl

omit [Fintype E] [FiniteDimensional ℝ W] in
theorem rigid (hp : P.Nonempty) (w : W) (δ : ℝ → ℝ) (hz : δ 0 = 0)
    (matchLevel : ∀ e, F.slope e w = δ (G.len e)) : w = 0 := by
  by_contra hw
  have hmid := F.weights.marked_midpoint hz (F.D w) (F.regular w) (F.cont w)
    (F.all_support w δ matchLevel) P hp
  have h := hmid.and (eventually_both (F.best w))
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,hm,⟨hp',ep⟩,hm',em⟩ := (hne.and (h.filter_mono nhdsWithin_le_nhds)).exists
  have hpE := ep (by linarith only [hm,hp',hm'])
  have hmE := em (by linarith only [hm,hp',hm'])
  have hv : F.v w ≠ 0 := fun e => hw (F.inj (e.trans (map_zero F.v).symm))
  exact (not_le_of_gt (energy_strict F.p (F.v w) hv ht)) (by linarith only [hpE,hmE])

include F in
theorem dimension (hp : P.Nonempty) :
    Module.finrank ℝ W + (levels G.len).card ≤ Fintype.card E :=
  rank_count G.len G.positive F.slope (F.rigid hp)

include F in
/-- The counting conclusion of Proposition 9. Geometrically, the upper bound
on the number of edges comes from noncrossing in a boundary triangulation. -/
theorem saturation [Nonempty E] (hp : P.Nonempty)
    (hdim : 2 * Fintype.card X - 4 ≤ Module.finrank ℝ W)
    (hedge : Fintype.card E ≤ 2 * Fintype.card X - 3) :
    Fintype.card E = 2 * Fintype.card X - 3 ∧ ∃ a : ℝ, 0 < a ∧ ∀ e, G.len e = a := by
  have h := F.dimension hp
  obtain ⟨e⟩ := ‹Nonempty E›
  have hl : 0 < (levels G.len).card := card_pos.mpr ⟨_,(level G.len e).property⟩
  have he : (levels G.len).card = 1 := by omega
  obtain ⟨a,ha⟩ := card_eq_one.mp he
  have hlen : ∀ i, G.len i = a := by
    intro i
    exact mem_singleton.mp (ha ▸ (level G.len i).property : G.len i ∈ ({a} : Finset ℝ))
  exact ⟨by omega,a,(show 0 < G.len e from G.positive e).trans_eq (hlen e), hlen⟩

end ExtremalFamily
end GilbertPollak
end

noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

variable {V X E W : Type*} [DecidableEq V] [Fintype V] [DecidableEq X]
  [Fintype E] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

omit [Fintype E] in
/-- At one common active length every nontrivial cut has a crossing edge
of this length. This proves the diameter bound without a graph traversal. -/
theorem ActiveGraph.bottle_bound {d : V → V → ℝ} (G : ActiveGraph d E) (hd : Weights d)
    {a : ℝ} (ha : 0 < a) (he : ∀ e, G.len e = a) (x y : V) :
    bottle d x y ≤ a := by
  apply csSup_le ⟨0,thresholds_zero _ _ _⟩
  rintro t (rfl|⟨S,hx,hy,hcut⟩)
  · exact ha.le
  · have hs : S ≠ univ := by intro h; exact hy (h.symm ▸ mem_univ y)
    obtain ⟨u,hu,v,hv,heq,_⟩ := hd.prim ⟨x,hx⟩ hs
    have hne : u ≠ v := by rintro rfl; contradiction
    obtain ⟨i,hi⟩ := G.covers u v hne heq.symm
    have hl := he i
    unfold ActiveGraph.len at hl
    have ht := hcut v hv u hu
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ht.trans_eq ((hd.swap _ _).trans hl)
    · exact ht.trans_eq hl

/-- The marked inequality for any equilateral atlas when its vertex
bottleneck distances are bounded by the side length. -/
theorem equilateral_marked {d : X → X → ℝ} {a : ℝ} (A : EquilateralAtlas X V d a)
    (P : Finset V) (hp : P.Nonempty)
    (hd : Weights (fun i j => d (A.vertex i) (A.vertex j)))
    (diam : ∀ i j, bottle (fun u v => d (A.vertex u) (A.vertex v)) i j ≤ a) :
    ratio * marked (fun i j => d (A.vertex i) (A.vertex j)) P ≤ steiner d (P.image A.vertex) := by
  have hm := span_diameter hp hd.bottle_nn (fun x _ y _ _ => diam x y)
  apply (mul_le_mul_of_nonneg_left hm ratio_pos.le).trans
  rw [← mul_assoc]
  exact equilateral_lower A P hp

/-- The extremal contradiction. The final hypothesis is geometric.
When all available edges occur and have length a, their faces must
supply an equilateral atlas in the intrinsic distance. -/
theorem extremal_bound [Nonempty E]
    {d : X → X → ℝ} {v : V → X} {P : Finset V} (hp : P.Nonempty)
    {G : ActiveGraph (fun i j => d (v i) (v j)) E}
    (F : ExtremalFamily (fun i j => d (v i) (v j)) P G W)
    (hdim : 2 * Fintype.card V - 4 ≤ Module.finrank ℝ W)
    (hedge : Fintype.card E ≤ 2 * Fintype.card V - 3)
    (faces : Fintype.card E = 2 * Fintype.card V - 3 →
      ∀ a, 0 < a → (∀ e, G.len e = a) → ∃ A : EquilateralAtlas X V d a, A.vertex = v) :
    ratio * marked (fun i j => d (v i) (v j)) P ≤ steiner d (P.image v) := by
  obtain ⟨he,a,ha,hl⟩ := F.saturation hp hdim hedge
  obtain ⟨A,rfl⟩ := faces he a ha hl
  exact equilateral_marked A P hp F.weights (G.bottle_bound F.weights ha hl)

/-- Nonexpansive development and a lifted network transfer the bound. -/
theorem develop_bound {d : X → X → ℝ} (v : V → X)
    (hn : (univ : Finset V).Nonempty) (weights : Weights d)
    (p : V → Plane) (short : ∀ i j, dist (p i) (p j) ≤ d (v i) (v j))
    (Q : Finset X) (r : ℝ) (N : Net d Q r) (contains : ∀ i, v i ∈ Q)
    (bound : ratio * marked (fun i j => d (v i) (v j)) univ ≤ steiner d (univ.image v)) :
    ratio * span dist (univ.image p) ≤ r := by
  have Wv : Weights (fun i j => d (v i) (v j)) :=
    ⟨fun _ _ => weights.nn _ _,fun _ => weights.self _,fun _ _ => weights.swap _ _⟩
  rw [Wv.full hn] at bound
  have hm := span_map (e := dist) (d := fun i j => d (v i) (v j)) p hn
    (fun _ _ => dist_nonneg) (fun i _ j _ => short i j)
  apply (mul_le_mul_of_nonneg_left hm ratio_pos.le).trans
  refine bound.trans (N.steiner_le weights.nn ?_)
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact contains i

end GilbertPollak
end
