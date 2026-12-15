module

public import GilbertPollak.Junctions

@[expose] public section

/-!
## A discrete crossing argument

On a rectangular grid color the points twice. The first coloring is
constant on each vertical boundary and the second on each horizontal
boundary, with opposite values on opposite sides. Some cell must see
both colors in both colorings. A telescoping sum gives the result.
-/
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical

def uniformCell (A : ℕ → ℕ → ℝ) (i j : ℕ) :=
  A i j = A (i+1) j ∧ A i j = A i (j+1) ∧ A i j = A (i+1) (j+1)

theorem square_colors {n m : ℕ} (A B : ℕ → ℕ → ℝ)
    (left : ∀ j ≤ m, A 0 j = 0) (right : ∀ j ≤ m, A n j = 1)
    (bottom : ∀ i ≤ n, B i 0 = 0) (top : ∀ i ≤ n, B i m = 1) :
    ∃ i < n, ∃ j < m, ¬ uniformCell A i j ∧ ¬ uniformCell B i j := by
  let H := fun i j => B i j * (A (i+1) j - A i j)
  let V := fun i j => B i j * (A i (j+1) - A i j)
  by_contra! h
  have cell (i j : ℕ) (hi : i < n) (hj : j < m) :
      H i (j+1) - H i j = V (i+1) j - V i j := by
    unfold H V
    by_cases c : uniformCell A i j
    · rw [← c.1,← c.2.1,← c.2.2]
      ring
    · have b := h i hi j hj c
      rw [← b.1,← b.2.1]
      ring
  let row := fun j => ∑ i ∈ range n, H i j
  have step (j : ℕ) (hj : j < m) : row (j+1) = row j := by
    apply sub_eq_zero.mp
    unfold row
    rw [← sum_sub_distrib]
    calc
      _ = ∑ i ∈ range n, (V (i+1) j - V i j) :=
        sum_congr rfl fun i hi => cell i j (mem_range.mp hi) hj
      _ = V n j - V 0 j := sum_range_sub (fun i => V i j) n
      _ = 0 := by
        unfold V
        rw [left j hj.le,left (j+1) hj,right j hj.le,right (j+1) hj]
        ring
  have start : row 0 = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [H,bottom i (mem_range.mp hi).le]
  have finish : row m = 1 := by
    calc
      _ = ∑ i ∈ range n, (A (i+1) m - A i m) := by
        apply sum_congr rfl
        intro i hi
        simp [H,top i (mem_range.mp hi).le]
      _ = A n m - A 0 m := sum_range_sub (fun i => A i m) n
      _ = 1 := by rw [left m le_rfl,right m le_rfl,sub_zero]
  have all (j : ℕ) (hj : j ≤ m) : row j = 0 := by
    induction j with
    | zero => exact start
    | succ j ih => rw [step j hj,ih (by omega)]
  exact zero_ne_one ((all _ le_rfl).symm.trans finish)

def bit (n i : ℕ) (x : ℝ) : ℝ :=
  if i = 0 then 0 else if i = n then 1 else if 0 < x then 1 else 0

theorem bit_positive {n i : ℕ} {x : ℝ} (h : 0 < x) (hi : i = 0 → x ≤ 0) :
    bit n i x = 1 := by
  have hn : i ≠ 0 := fun he => (not_le_of_gt h) (hi he)
  simp [bit,hn,h]

theorem bit_negative {n i : ℕ} {x : ℝ} (h : x < 0) (hi : i = n → 0 ≤ x) :
    bit n i x = 0 := by
  have hn : i ≠ n := fun he => (not_le_of_gt h) (hi he)
  simp [bit,hn,not_lt_of_ge h.le]

theorem cell_small {i j : ℕ} {A F : ℕ → ℕ → ℝ} {e : ℝ} (_he : 0 < e)
    (ha : ¬ uniformCell A i j)
    (range : ∀ k l, i ≤ k → k ≤ i+1 → j ≤ l → l ≤ j+1 →
      (0 < F k l → A k l = 1) ∧ (F k l < 0 → A k l = 0) ∧ |F k l - F i j| ≤ e) :
    |F i j| ≤ e := by
  by_contra! hn
  apply ha
  rcases lt_abs.mp hn with pos|neg
  · have one (k l : ℕ) (ik : i ≤ k) (ki : k ≤ i+1) (jl : j ≤ l) (lj : l ≤ j+1) :
        A k l = 1 := by
      obtain ⟨h,_,d⟩ := range k l ik ki jl lj
      exact h (by linarith [(abs_le.mp d).1])
    unfold uniformCell
    rw [one i j (by omega) (by omega) (by omega) (by omega),
      one (i+1) j (by omega) (by omega) (by omega) (by omega),
      one i (j+1) (by omega) (by omega) (by omega) (by omega),
      one (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)]
    exact ⟨rfl,rfl,rfl⟩
  · have zero (k l : ℕ) (ik : i ≤ k) (ki : k ≤ i+1) (jl : j ≤ l) (lj : l ≤ j+1) :
        A k l = 0 := by
      obtain ⟨_,h,d⟩ := range k l ik ki jl lj
      exact h (by linarith [(abs_le.mp d).2])
    unfold uniformCell
    rw [zero i j (by omega) (by omega) (by omega) (by omega),
      zero (i+1) j (by omega) (by omega) (by omega) (by omega),
      zero i (j+1) (by omega) (by omega) (by omega) (by omega),
      zero (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)]
    exact ⟨rfl,rfl,rfl⟩

end GilbertPollak
end

/-!
## Arbitrarily fine chains in a metric interval
-/
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical
variable {X : Type*} [MetricSpace X]

def Interval (x y : X) := {z | dist x z + dist z y = dist x y}

theorem Interval.compact [ProperSpace X] (x y : X) : IsCompact (Interval x y) := by
  apply (isCompact_closedBall x (dist x y)).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro z hz
    change dist x z + dist z y = dist x y at hz
    rw [mem_closedBall,dist_comm]
    linarith [dist_nonneg (x := z) (y := y)]

theorem Interval.chain (sub : Subdivides (dist (α := X))) (x y : X) {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (g : ℕ → X), 0 < n ∧ g 0 = x ∧ g n = y ∧
      (∀ i ≤ n, g i ∈ Interval x y) ∧ (∀ i < n, dist (g i) (g (i+1)) < δ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (dist x y / δ)
  rw [div_lt_iff₀ hd] at hN
  induction N generalizing x with
  | zero =>
    simp at hN
    exact (not_lt_of_ge dist_nonneg hN).elim
  | succ N ih =>
    by_cases h : dist x y < δ
    · let g := fun i : ℕ => if i = 0 then x else y
      refine ⟨1,g,by decide,by simp [g],by simp [g],?_,?_⟩
      · intro i _
        by_cases hi : i = 0 <;> simp [Interval,g,hi]
      · intro i hi
        rw [show i = 0 by omega]
        simpa [g] using h
    · push_cast at hN
      have tpos : 0 < (N:ℝ) * δ := by linarith
      let r := max 0 (dist x y - (N:ℝ) * δ)
      have hr : r < δ := max_lt hd (by linarith)
      let s := (r+δ)/2
      have hs : 0 ≤ s := by unfold s r;positivity
      have hs' : s < δ := by unfold s;linarith
      obtain ⟨z,hz,hz'⟩ := sub x y s hs (hs'.le.trans (not_lt.mp h))
      have ht : dist x y - (N:ℝ)*δ ≤ r := le_max_right _ _
      obtain ⟨n,g,hn,hg,he,hin,hsteps⟩ := ih z (by unfold s at hz';linarith)
      let f : ℕ → X := fun k => Nat.casesOn k x g
      have fs (k : ℕ) : f (k+1) = g k := rfl
      have f0 : f 0 = x := rfl
      refine ⟨n+1,f,by omega,rfl,he,?_,?_⟩
      · intro k hk
        cases k with
        | zero => simp [f0,Interval]
        | succ k =>
          have hl : dist z (g k) + dist (g k) y = dist z y := hin k (by omega)
          change dist x (g k) + dist (g k) y = dist x y
          linarith only [dist_triangle x z (g k),dist_triangle x (g k) y,hl,hz,hz']
      · intro k hk
        cases k with
        | zero => rw [f0,fs,hg,hz]; exact hs'
        | succ k => exact hsteps k (by omega)

omit [MetricSpace X] in
/-- Two continuous coordinates embed the carrier in the unit square
with the four prescribed labels on opposite pairs of sides. -/
structure SquareMap (d : X → X → ℝ) (a b c e : X) where
  u : X → ℝ
  v : X → ℝ
  u0 : u a = 0
  u1 : u c = 1
  v0 : v b = 0
  v1 : v e = 1
  bounds : ∀ x, (0 ≤ u x ∧ u x ≤ 1) ∧ (0 ≤ v x ∧ v x ≤ 1)
  inj : ∀ x y, u x = u y → v x = v y → x = y
  uniform : ∀ ε > 0, ∃ δ > 0, ∀ x y, d x y < δ → |u x - u y| < ε ∧ |v x - v y| < ε

namespace SquareMap
variable {a b c e : X} (K : SquareMap dist a b c e)

theorem close (sub : Subdivides (dist (α := X))) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Interval a c, ∃ y ∈ Interval b e, |K.u x - K.u y| + |K.v x - K.v y| < r := by
  obtain ⟨δ,hd,hδ⟩ := K.uniform (r/8) (by linarith)
  obtain ⟨n,f,hn,fa,fc,hf,hs⟩ := Interval.chain sub a c hd
  obtain ⟨m,g,hm,gb,ge,hg,ht⟩ := Interval.chain sub b e hd
  let F := fun i j => K.u (f i) - K.u (g j)
  let H := fun i j => K.v (g j) - K.v (f i)
  let A := fun i j => bit n i (F i j)
  let B := fun i j => bit m j (H i j)
  obtain ⟨i,hi,j,hj,hA,hB⟩ := square_colors (n := n) (m := m) A B
    (by intros;simp [A,bit]) (by intros;simp [A,bit,hn.ne'])
    (by intros;simp [B,bit]) (by intros;simp [B,bit,hm.ne'])
  have hf' (k : ℕ) (ik : i ≤ k) (ki : k ≤ i+1) : dist (f k) (f i) < δ := by
    rcases (by omega : k = i ∨ k = i+1) with rfl|rfl
    · simpa using hd
    · rw [dist_comm]; exact hs i hi
  have hg' (l : ℕ) (jl : j ≤ l) (lj : l ≤ j+1) : dist (g l) (g j) < δ := by
    rcases (by omega : l = j ∨ l = j+1) with rfl|rfl
    · simpa using hd
    · rw [dist_comm]; exact ht j hj
  have h1 : |F i j| ≤ r/4 := by
    apply cell_small (by linarith) hA
    intro k l ik ki jl lj
    refine ⟨fun h => bit_positive h ?_,fun h => bit_negative h ?_,?_⟩
    · intro he;unfold F; rw [he,fa,K.u0]; exact sub_nonpos.mpr (K.bounds _).1.1
    · intro he;unfold F; rw [he,fc,K.u1]; exact sub_nonneg.mpr (K.bounds _).1.2
    · have h := abs_lt.mp (hδ _ _ (hf' k ik ki)).1
      have u := abs_lt.mp (hδ _ _ (hg' l jl lj)).1
      unfold F
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |H i j| ≤ r/4 := by
    apply cell_small (by linarith) hB
    intro k l ik ki jl lj
    refine ⟨fun h => bit_positive h ?_,fun h => bit_negative h ?_,?_⟩
    · intro he;unfold H;rw [he,gb,K.v0]; exact sub_nonpos.mpr (K.bounds _).2.1
    · intro he;unfold H;rw [he,ge,K.v1]; exact sub_nonneg.mpr (K.bounds _).2.2
    · have h := abs_lt.mp (hδ _ _ (hf' k ik ki)).2
      have u := abs_lt.mp (hδ _ _ (hg' l jl lj)).2
      unfold H
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨f i,hf _ hi.le,g j,hg _ hj.le,?_⟩
  rw [abs_sub_comm (K.v (f i))]
  change |F i j| + |H i j| < r
  linarith

end SquareMap
end GilbertPollak
end

/-!
## The alternating-pairs property from square coordinates
-/
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical

theorem SquareMap.meeting {X : Type*} [MetricSpace X] [ProperSpace X] {a b c e : X}
    (K : SquareMap dist a b c e) (sub : Subdivides (dist (α := X))) :
    ∃ z, z ∈ Interval a c ∧ z ∈ Interval b e := by
  have hu : Continuous K.u := UniformContinuous.continuous (Metric.uniformContinuous_iff.mpr (by
    intro ε hε
    obtain ⟨δ,hd,hδ⟩ := K.uniform ε hε
    exact ⟨δ,hd,fun {x y} h => by rw [Real.dist_eq];exact (hδ x y h).1⟩))
  have hv : Continuous K.v := UniformContinuous.continuous (Metric.uniformContinuous_iff.mpr (by
    intro ε hε
    obtain ⟨δ,hd,hδ⟩ := K.uniform ε hε
    exact ⟨δ,hd,fun {x y} h => by rw [Real.dist_eq];exact (hδ x y h).2⟩))
  let f := fun z : X × X => |K.u z.1 - K.u z.2| + |K.v z.1 - K.v z.2|
  have hc : Continuous f := by unfold f;fun_prop
  have hn : (Interval a c ×ˢ Interval b e).Nonempty :=
    ⟨(a,b),by simp [Interval]⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ :=
    ((Interval.compact a c).prod (Interval.compact b e)).exists_isMinOn hn hc.continuousOn
  have he : f (x,y) ≤ 0 := by
    by_contra! h
    obtain ⟨w,hw,v,hv,lt⟩ := K.close sub h
    exact (not_le_of_gt lt) (hm (show (w,v) ∈ Interval a c ×ˢ Interval b e from ⟨hw,hv⟩))
  change |K.u x - K.u y| + |K.v x - K.v y| ≤ 0 at he
  have eq := K.inj x y (sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (by linarith [abs_nonneg (K.v x - K.v y)]) (abs_nonneg _))))
    (sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (by linarith [abs_nonneg (K.u x - K.u y)]) (abs_nonneg _))))
  exact ⟨x,hx,eq.symm ▸ hy⟩

namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane}

structure BoundaryCharts (C : Complex T) (p : V → Plane) where
  f : ℕ → V
  covers : ∀ x, ∃ i < Fintype.card V, f i = x
  separate : ∀ a b, a < b → b < Fintype.card V → f a ≠ f b
  square : ∀ i j k l, i < j → j < k → k < l → l < Fintype.card V →
    Nonempty (SquareMap (intrinsic p) (vertex C (f i)) (vertex C (f j))
      (vertex C (f k)) (vertex C (f l)))

def BoundaryCharts.circular (K : BoundaryCharts C p) (h : Regular T p) :
    Circular C p where
  f := K.f
  covers := K.covers
  separate := K.separate
  meet := by
    let := h.metric C
    let : PseudoMetricSpace (Point T) := (h.metric C).toPseudoMetricSpace
    let : ProperSpace (Point T) := C.proper p
    intro i j k l hij hjk hkl hl
    obtain ⟨R⟩ := K.square i j k l hij hjk hkl hl
    exact R.meeting (C.subdivides p)

end Surface
end GilbertPollak
end

/-!
## Transferring an abstract drawing to the intrinsic metric

The drawing may differ from the development. The topology used in the
crossing argument depends only on the list of faces.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane}

theorem Regular.face_control (h : Regular T p) (f : (V → ℝ) → ℝ) (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∀ t ∈ T, ∀ x y, InFace t x → InFace t y →
      dist (dev p x) (dev p y) < δ → dist (f x) (f y) < ε := by
  have aux (t : Face V) : ∀ᶠ δ in 𝓝 (0:ℝ), t ∈ T → ∀ x y, InFace t x → InFace t y →
      dist (dev p x) (dev p y) < δ → dist (f x) (f y) < ε := by
    let A := {x | InFace t x}
    let M := (A ×ˢ A) ∩ {z | ε ≤ dist (f z.1) (f z.2)}
    by_cases ne : t ∈ T ∧ M.Nonempty
    · have hk : IsCompact M := ((face_compact t).prod (face_compact t)).inter_right
        (isClosed_le continuous_const ((hf.comp continuous_fst).dist (hf.comp continuous_snd)))
      let g := fun z : (V → ℝ) × (V → ℝ) => dist (dev p z.1) (dev p z.2)
      have hg : Continuous g := ((dev_continuous p).comp continuous_fst).dist
          ((dev_continuous p).comp continuous_snd)
      obtain ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hab⟩,hm⟩ := hk.exists_isMinOn ne.2 hg.continuousOn
      have pos : 0 < dist (dev p a) (dev p b) := by
        apply dist_pos.mpr
        intro e
        have eq : a = b := h t ne.1 ha hb e
        have hdist : ε ≤ dist (f a) (f b) := hab
        rw [eq,dist_self] at hdist
        exact (not_le_of_gt he) hdist
      apply (eventually_lt_nhds pos).mono
      intro δ hd _ x y hx hy hd'
      apply lt_of_not_ge
      intro hxy
      have hxy' : (x,y) ∈ M := ⟨⟨hx,hy⟩,hxy⟩
      have hh := hm hxy'
      have lt : g (x,y) < g (a,b) := hd'.trans hd
      exact (not_le_of_gt lt) hh
    · exact Eventually.of_forall fun _ ht x y hx hy _ => lt_of_not_ge fun hxy =>
        ne ⟨ht,(x,y),⟨hx,hy⟩,hxy⟩
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (ht.and ((eventually_all.mpr aux).filter_mono nhdsWithin_le_nhds)).exists

theorem Regular.control (h : Regular T p) (C : Complex T)
    (f : (V → ℝ) → ℝ) (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x y : Point T, intrinsic p x y < δ → |f x.val - f y.val| < ε := by
  let r := ε / (T.card + (1:ℝ))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨δ,hd,hδ⟩ := h.face_control f hf hr
  have aux : ∀ S ⊆ T, ∀ (x y : Point T) l, Walk p S x y l → l < δ →
      dist (f x.val) (f y.val) ≤ (S.card:ℝ) * r := by
    intro S
    induction S using Finset.strongInductionOn
    rename_i S ih
    intro st x y l N hl
    rcases N.strip with rfl|⟨t,ht,z,w,hx,hz,tail,hw⟩
    · rw [dist_self]; positivity
    have e := hδ _ (st ht) _ _ hx hz (by linarith only [tail.nn,hw,hl])
    have b := ih _ (erase_ssubset ht) ((erase_subset _ _).trans st) z y w tail
      (by linarith only [hw,hl,dist_nonneg (x := dev p x.val) (y := dev p z.val)])
    have ec : (S.card:ℝ) = (S.erase t).card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one ht).symm
    rw [ec]
    linarith only [b,e,dist_triangle (f x.val) (f z.val) (f y.val)]
  refine ⟨δ,hd,?_⟩
  intro x y he'
  obtain ⟨l,N,hl⟩ := exists_lt_of_csInf_lt (C.paths p x y) he'
  have eq : ((T.card:ℝ)+1) * r = ε := by unfold r;field_simp
  rw [← Real.dist_eq]
  linarith only [eq,hr,aux _ Subset.rfl _ _ _ N hl]

/-- Four specified vertices on the four sides of a square. No metric
or quantification over geodesics occurs in these data. -/
structure Drawing (T : Finset (Face V)) (a b c e : V) where
  u : (V → ℝ) → ℝ
  v : (V → ℝ) → ℝ
  hu : Continuous u
  hv : Continuous v
  u0 : u (atom a) = 0
  u1 : u (atom c) = 1
  v0 : v (atom b) = 0
  v1 : v (atom e) = 1
  bounds : ∀ x : Point T, (0 ≤ u x.val ∧ u x.val ≤ 1) ∧ (0 ≤ v x.val ∧ v x.val ≤ 1)
  inj : ∀ x y : Point T, u x.val = u y.val → v x.val = v y.val → x = y

def Drawing.square {a b c e : V} (R : Drawing T a b c e) (h : Regular T p) (C : Complex T) :
    SquareMap (intrinsic p) (vertex C a) (vertex C b) (vertex C c) (vertex C e) where
  u x := R.u x.val
  v x := R.v x.val
  u0 := R.u0
  u1 := R.u1
  v0 := R.v0
  v1 := R.v1
  bounds := R.bounds
  inj := R.inj
  uniform := by
    intro ε he
    obtain ⟨δ,hd,hδ⟩ := h.control C R.u R.hu he
    obtain ⟨r,hr,hf⟩ := h.control C R.v R.hv he
    exact ⟨min δ r,lt_min hd hr,fun x y hh =>
      ⟨hδ x y (lt_min_iff.mp hh).1,hf x y (lt_min_iff.mp hh).2⟩⟩

structure Outline (T : Finset (Face V)) where
  f : ℕ → V
  covers : ∀ x, ∃ i < Fintype.card V, f i = x
  separate : ∀ a b, a < b → b < Fintype.card V → f a ≠ f b
  draw : ∀ i j k l, i < j → j < k → k < l → l < Fintype.card V →
    Nonempty (Drawing T (f i) (f j) (f k) (f l))

def Outline.charts (K : Outline T) (h : Regular T p) (C : Complex T) :
    BoundaryCharts C p where
  f := K.f
  covers := K.covers
  separate := K.separate
  square i j k l a b c d := (K.draw i j k l a b c d).map fun R => R.square h C

end GilbertPollak.Surface
end

/-!
## Signed areas and stable regularity
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane}

def turn (a b c : Plane) := cross (b-a) (c-a)

def area (p : V → Plane) (t : Face V) := turn (p t.1) (p t.2.1) (p t.2.2)

def Positive (T : Finset (Face V)) (p : V → Plane) := ∀ t ∈ T, 0 < area p t

def Oriented (T : Finset (Face V)) (p : V → Plane) := ∀ t ∈ T, 0 ≤ area p t

theorem turn_rotate (a b c : Plane) : turn a b c = turn b c a := by
  simp [turn,cross];ring

theorem turn_swap (a b c : Plane) : turn a b c = -turn b a c := by
  simp [turn,cross];ring

theorem turn_split (a b c d : Plane) (s : ℝ) :
    turn a b ((1-s) • c + s • d) = (1-s) * turn a b c + s * turn a b d := by
  unfold turn
  rw [show (1-s) • c + s • d - a = (1-s) • (c-a) + s • (d-a) by module,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem turn_dev (p : V → Plane) (t : Face V) (x y : ℝ) (a b : Plane) :
    turn a b (dev p (blend t x y)) = (1-x-y) * turn a b (p t.1) +
      x * turn a b (p t.2.1) + y * turn a b (p t.2.2) := by
  rw [dev_blend]
  unfold turn
  rw [show (1-x-y) • p t.1 + x • p t.2.1 + y • p t.2.2 - a =
    (1-x-y) • (p t.1-a) + x • (p t.2.1-a) + y • (p t.2.2-a) by module]
  simp only [map_add,map_smul,smul_eq_mul]

theorem turn_refl (a b : Plane) : turn a b a = 0 := by simp [turn]
theorem turn_refl' (a b : Plane) : turn a b b = 0 := cross_self _

theorem Positive.regular (h : Positive T p) : Regular T p := by
  intro t ht x hx y hy he
  obtain ⟨r,s,_,_,_,rfl⟩ := hx
  obtain ⟨u,v,_,_,_,rfl⟩ := hy
  have e := congrArg (turn (p t.1) (p t.2.1)) he
  have f := congrArg (turn (p t.2.2) (p t.1)) he
  simp only [turn_dev,turn_refl,turn_refl',mul_zero,add_zero,zero_add] at e f
  rw [turn_rotate (p t.2.2) (p t.1) (p t.2.1)] at f
  have hz : turn (p t.1) (p t.2.1) (p t.2.2) ≠ 0 := (h t ht).ne'
  rw [mul_right_cancel₀ hz e,mul_right_cancel₀ hz f]

omit [DecidableEq V] [Fintype V] in
theorem area_continuous (t : Face V) : Continuous (fun p => area p t) := by
  simp only [area,turn,cross,LinearMap.coe_mk,AddHom.coe_mk]
  fun_prop

omit [DecidableEq V] [Fintype V] in
theorem area_scale (p : V → Plane) (t : Face V) (a : ℝ) :
    area (a • p) t = (a*a) * area p t := by
  simp [area,turn,cross];ring

theorem Positive.stable (h : Positive T p) (w : V → Plane) :
    ∀ᶠ t in 𝓝 (0:ℝ), Positive T (p+t • w) := by
  apply eventually_all.mpr
  intro t
  by_cases ht : t ∈ T
  · have hc : Continuous (fun s : ℝ => area (p+s • w) t) :=
      (area_continuous t).comp (by fun_prop : Continuous (fun s : ℝ => p+s • w))
    exact (hc.continuousAt.eventually (eventually_gt_nhds (by simpa using h t ht :
      0 < area (p+(0:ℝ) • w) t))).mono fun _ hs _ => hs
  · exact Eventually.of_forall fun _ h' => (ht h').elim

end GilbertPollak.Surface
end

/-!
## A chord crossing a shared edge
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace

def interp (a b : Plane) (t : ℝ) := (1-t) • a + t • b

theorem interp_zero (a b : Plane) : interp a b 0 = a := by simp [interp]
theorem interp_one (a b : Plane) : interp a b 1 = b := by simp [interp]

theorem interp_dist (a b : Plane) (s t : ℝ) :
    dist (interp a b s) (interp a b t) = |s-t| * dist a b := by
  rw [dist_eq_norm,show interp a b s - interp a b t = (s-t) • (b-a) by unfold interp;module,
    norm_smul,Real.norm_eq_abs,dist_comm a b,dist_eq_norm]

theorem on_line {a b x : Plane} (ne : a ≠ b) (h : turn a b x = 0) :
    ∃ t, x = interp a b t := by
  have he : cross (unit a b) (x-a) = 0 := by
    change cross (b-a) (x-a) = 0 at h
    simp [unit,cross] at h ⊢
    linear_combination ‖b-a‖⁻¹ * h
  have hd := parallel (unit_norm ne) he
  unfold unit at hd
  rw [smul_smul] at hd
  refine ⟨⟪‖b-a‖⁻¹ • (b-a),x-a⟫ * ‖b-a‖⁻¹,?_⟩
  unfold interp
  rw [show ∀ t : ℝ, (1-t) • a + t • b = t • (b-a) + a by intro t;module,← hd,sub_add_cancel]

theorem interp_between {a b x : Plane} {s : ℝ} (hx : x = interp a b s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : dist a x + dist x b = dist a b := by
  have e := interp_dist a b 0 s
  have f := interp_dist a b s 1
  rw [interp_zero,zero_sub,abs_neg,abs_of_nonneg hs] at e
  rw [interp_one,abs_of_nonpos (sub_nonpos.mpr hs')] at f
  rw [hx,e,f];ring

theorem line_near {a b x u : Plane} {s : ℝ} (ne : a ≠ b)
    (hx : x = interp a b s) (hs : 0 ≤ s) (hs' : s ≤ 1) (hu : turn a b u = 0)
    (ha : dist x u < dist x a) (hb : dist x u < dist x b) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ u = interp a b t := by
  obtain ⟨t,rfl⟩ := on_line ne hu
  subst x
  have e := interp_dist a b s 0
  have f := interp_dist a b s 1
  rw [interp_zero,sub_zero,abs_of_nonneg hs] at e
  rw [interp_one,abs_of_nonpos (sub_nonpos.mpr hs')] at f
  rw [interp_dist,e] at ha
  rw [interp_dist,f] at hb
  have h := abs_lt.mp (lt_of_mul_lt_mul_right ha (dist_nonneg))
  have k := abs_lt.mp (lt_of_mul_lt_mul_right hb (dist_nonneg))
  exact ⟨t,by linarith,by linarith,rfl⟩

theorem line_hit {a b x y z : Plane} {s r : ℝ} (ne : a ≠ b)
    (hx : x = interp a b s) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : r ≤ dist x a) (hb : r ≤ dist x b)
    (hy : dist x y < r) (hz : dist x z < r)
    (ty : 0 ≤ turn a b y) (tz : turn a b z ≤ 0) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ dist y (interp a b t) + dist (interp a b t) z = dist y z := by
  let f := fun u : ℝ => (1-u) * turn a b y + u * turn a b z
  have hc : Continuous f := by unfold f;fun_prop
  obtain ⟨u,⟨hu,hu'⟩,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) by simp [f,tz,ty])
  have ht : turn a b (interp y z u) = 0 := by rw [interp,turn_split];exact he
  have hd : dist x (interp y z u) < r := by
    rw [dist_eq_norm,show x - interp y z u = (1-u) • (x-y) + u • (x-z) by unfold interp;module]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,
      abs_of_nonneg (sub_nonneg.mpr hu'),← dist_eq_norm,← dist_eq_norm]
    have le := mul_le_mul_of_nonneg_left (le_max_left (dist x y) (dist x z)) (sub_nonneg.mpr hu')
    have le' := mul_le_mul_of_nonneg_left (le_max_right (dist x y) (dist x z)) hu
    linarith only [le,le',max_lt hy hz]
  obtain ⟨t,h1,h2,e⟩ := line_near ne hx hs hs' ht (hd.trans_le ha) (hd.trans_le hb)
  exact ⟨t,h1,h2,interp_between e.symm hu hu'⟩

end GilbertPollak.Surface
end

/-!
## A condition on the list of oriented triples

Two distinct faces either share at most one label or traverse their
common edge in opposite directions. All assertions in this condition
can be checked on the indices alone.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {t u : Face V} {i j : V} {p : V → Plane}

def Has (t : Face V) (i : V) := i = t.1 ∨ i = t.2.1 ∨ i = t.2.2

def Dart (t : Face V) (i j : V) :=
  ∃ k, t = (i,j,k) ∨ t = (j,k,i) ∨ t = (k,i,j)

def Coherent (T : Finset (Face V)) :=
  ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
    (∃ i, ∀ k, Has t k → Has u k → k = i) ∨
    ∃ i j, i ≠ j ∧ Dart t i j ∧ Dart u j i ∧ ∀ k, Has t k → Has u k → k = i ∨ k = j

def seam (i j : V) (s : ℝ) := blend (i,j,j) s 0

omit [Fintype V] in
theorem seam_rev (i j : V) (s : ℝ) : seam i j s = seam j i (1-s) := by
  funext k; simp [seam,blend];ring

omit [Fintype V] in
theorem Dart.contains (h : Dart t i j) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    InFace t (seam i j s) := by
  obtain ⟨k,rfl|rfl|rfl⟩ := h
  · refine ⟨s,0,hs,le_rfl,by linarith,?_⟩
    funext l; simp [seam,blend]
  · refine ⟨0,1-s,le_rfl,by linarith,by linarith,?_⟩
    funext l; simp [seam,blend];ring
  · refine ⟨1-s,s,by linarith,hs,by linarith,?_⟩
    funext l; simp [seam,blend]

omit [Fintype V] in
theorem Dart.ends (h : Dart t i j) : InFace t (atom i) ∧ InFace t (atom j) := by
  constructor
  · convert h.contains (s := 0) le_rfl (by norm_num) using 1
    funext l;simp [seam,blend]
  · convert h.contains (s := 1) (by norm_num) le_rfl using 1
    funext l;simp [seam,blend]

theorem Dart.side (h : Dart t i j) (pos : 0 < area p t) {x : V → ℝ} (hx : InFace t x) :
    0 ≤ turn (p i) (p j) (dev p x) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  rw [turn_dev]
  have hc : 0 ≤ 1-a-b := by linarith
  obtain ⟨k,rfl|rfl|rfl⟩ := h
  · change 0 < turn (p i) (p j) (p k) at pos
    simp only [turn_refl,turn_refl',mul_zero,add_zero,zero_add]
    exact mul_nonneg hb pos.le
  · change 0 < turn (p j) (p k) (p i) at pos
    simp only [turn_refl,turn_refl',mul_zero,add_zero,zero_add]
    rw [turn_rotate (p i) (p j) (p k)]
    exact mul_nonneg ha pos.le
  · change 0 < turn (p k) (p i) (p j) at pos
    simp only [turn_refl,turn_refl',mul_zero,add_zero]
    rw [turn_rotate (p k) (p i) (p j)] at pos
    exact mul_nonneg hc pos.le

omit [Fintype V] in
theorem InFace.coord {x : V → ℝ} (hx : InFace t x) (i : V) : 0 ≤ x i := by
  have hn (k : V) : 0 ≤ atom k i := by simp [atom];split <;> norm_num
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (hn _)) (mul_nonneg ha (hn _)))
    (mul_nonneg hb (hn _))

theorem InFace.single {x : V → ℝ} (hx : InFace t x)
    (hi : ∀ k, x k ≠ 0 → k = i) : x = atom i := by
  have ht := hx.total
  rw [sum_eq_single_of_mem i (mem_univ i) (fun k _ hk => not_ne_iff.mp fun h => hk (hi _ h))] at ht
  funext k
  by_cases e : k = i
  · simp [e,ht]
  · simp [atom,e,show x k = 0 by exact not_ne_iff.mp fun hh => e (hi _ hh)]

theorem InFace.pair {x : V → ℝ} (hx : InFace t x) (ne : i ≠ j)
    (hi : ∀ k, x k ≠ 0 → k = i ∨ k = j) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x = seam i j s := by
  have ht := hx.total
  rw [← sum_subset (subset_univ ({i,j} : Finset V)) (by
    intro k _ h
    exact not_ne_iff.mp fun hh => h (by simpa using hi _ hh))] at ht
  rw [sum_pair ne] at ht
  refine ⟨x j,hx.coord j,by linarith [hx.coord i],?_⟩
  funext k
  by_cases a : k = i
  · simp [a,seam,blend,atom,ne];linarith
  by_cases b : k = j
  · simp [b,seam,blend,atom,ne.symm]
  have h : x k = 0 := not_ne_iff.mp fun hh => (hi _ hh).elim a b
  simp [seam,blend,atom,a,b,h]

end GilbertPollak.Surface
end

/-!
## Flatness off the vertices for positive coherent presentations
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {t u : Face V} {i j : V} {p : V → Plane} {x y z : Point T}

theorem dev_seam (p : V → Plane) (i j : V) (s : ℝ) :
    dev p (seam i j s) = interp (p i) (p j) s := by
  rw [seam,dev_blend]
  simp [interp]

theorem Complex.common (C : Complex T) {t : Face V} (ht : t ∈ T)
    (hx : InFace t x.val) (hy : InFace t y.val) (p : V → Plane) :
    intrinsic p x y = dist (dev p x.val) (dev p y.val) :=
  le_antisymm (direct p t ht hx hy).cost (C.short p x y)

theorem Coherent.near (co : Coherent T) (C : Complex T) (pos : Positive T p)
    {r : ℝ} (hr : 0 < r) (far : ∀ i, r ≤ intrinsic p x (vertex C i))
    (ht : t ∈ T) (hu : u ∈ T) (htx : InFace t x.val) (hux : InFace u x.val)
    (hy : InFace t y.val) (hz : InFace u z.val)
    (dy : intrinsic p x y < r) (dz : intrinsic p x z < r) :
    intrinsic p y z = dist (dev p y.val) (dev p z.val) := by
  by_cases e : t = u
  · subst u; exact C.common ht hy hz p
  rcases co _ ht _ hu e with ⟨i,hi⟩|⟨i,j,hij,di,dj,honly⟩
  · have eq : x = vertex C i := Subtype.ext (htx.single (fun k hk =>
      hi k (htx.support hk) (hux.support hk)))
    have hh := far i
    rw [eq,(C.weight p).self] at hh
    exact ((not_le_of_gt hr) hh).elim
  obtain ⟨s,hs,hs',ex⟩ := htx.pair hij (fun k hk =>
    honly k (htx.support hk) (hux.support hk))
  have ne : p i ≠ p j := dist_pos.mp (by
    rw [← C.same_face p ht di.ends.1 di.ends.2]
    exact pos.regular.labels C _ _ hij)
  have he : dev p x.val = interp (p i) (p j) s := by rw [ex,dev_seam]
  have fa (k : V) (hk : InFace t (atom k)) : r ≤ dist (dev p x.val) (p k) := by
    have hh := far k
    rw [C.common ht htx hk p] at hh
    simpa only [vertex,dev_atom] using hh
  have neg : turn (p i) (p j) (dev p z.val) ≤ 0 := by
    rw [turn_swap];exact neg_nonpos.mpr (dj.side (pos u hu) hz)
  obtain ⟨w,hw,hw',hit⟩ := line_hit ne he hs hs' (fa _ di.ends.1) (fa _ di.ends.2)
    ((C.short p x y).trans_lt dy) ((C.short p x z).trans_lt dz) (di.side (pos t ht) hy) neg
  let m : Point T := ⟨seam i j w,t,ht,di.contains hw hw'⟩
  have hm : InFace u m.val := by
    change InFace u (seam i j w)
    rw [seam_rev]
    exact dj.contains (by linarith) (by linarith)
  have hd : dev p m.val = interp (p i) (p j) w := dev_seam _ _ _ _
  have hh := C.triangle p y m z
  rw [C.common (x := y) (y := m) ht hy (di.contains hw hw') p,
    C.common (x := m) (y := z) hu hm hz p,hd,hit] at hh
  exact le_antisymm hh (C.short p y z)

theorem Coherent.flat (co : Coherent T) (C : Complex T) (pos : Positive T p) :
    Flat C p := by
  intro x hx
  obtain ⟨ε,he,star⟩ := pos.regular.star_faces C x
  have hs : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, r < intrinsic p x (vertex C i) :=
    eventually_all.mpr fun i => eventually_lt_nhds (hx i)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hε,hfar⟩ := (hp.and (((eventually_lt_nhds he).and hs).filter_mono
    nhdsWithin_le_nhds)).exists
  refine ⟨r,hr,?_⟩
  intro y z hy hz
  obtain ⟨t,ht,ty⟩ := y.property
  obtain ⟨u,hu,uz⟩ := z.property
  exact co.near C pos hr (fun i => (hfar i).le) ht hu
    (star y (hy.trans hε) _ ht ty) (star z (hz.trans hε) _ hu uz) ty uz hy hz

end GilbertPollak.Surface
end

/-!
## A closed family given by a list of combinatorial layouts

The admissibility condition consists of a combinatorial choice, fixing
the first vertex at the origin and nonnegative signed areas. Strict
positivity suffices for all the local deformation hypotheses.
-/
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical

structure Layouts where
  use : ∀ n : ℕ, Finset (Face (Fin n)) → Prop
  seams : ∀ n T, use n T → Coherent T
  boundary : ∀ n T, use n T → Nonempty (Outline T)

namespace Layouts
variable (L : Layouts) {n : ℕ} {I : Pattern (Fin n)} {p : Fin n → Plane}

def family : Families := fun n => {
  allowed := fun T => {p | L.use n T ∧ (∀ h : 0 < n, p ⟨0,h⟩ = 0) ∧ Oriented T p}
  closed := by
    intro T
    by_cases h : L.use n T
    · simp only [h,true_and,Oriented,Set.ofPred_and,Set.ofPred_forall]
      exact (isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const).inter
        (isClosed_iInter fun t => isClosed_iInter fun _ =>
          isClosed_le continuous_const (area_continuous t))
    · simp [h]
  scale := by
    rintro T p ⟨use,zero,area⟩ a _
    refine ⟨use,fun h => ?_,fun t ht => ?_⟩
    · simp [zero h]
    · rw [area_scale];exact mul_nonneg (mul_self_nonneg a) (area t ht)
}

theorem anchor (ok : p ∈ (L.family n).allowed I.faces) :
    ∃ i, p i = 0 := by
  obtain ⟨k,_⟩ := I.ne
  exact ⟨⟨0,Nat.zero_lt_of_lt k.isLt⟩,ok.2.1 _⟩

theorem interior (ok : p ∈ (L.family n).allowed I.faces) (pos : Positive I.faces p) :
    ∃ i, OpenAt (L.family n) I p i := by
  obtain ⟨k,_⟩ := I.ne
  have hn := Nat.zero_lt_of_lt k.isLt
  refine ⟨⟨0,hn⟩,?_⟩
  intro w hw
  apply (pos.stable w).mono
  intro t ht
  refine ⟨⟨ok.1,fun h => ?_,fun s hs => (ht _ hs).le⟩,ht.regular,
    (L.seams _ _ ok.1).flat I.connected ht⟩
  simp only [Pi.add_apply,Pi.smul_apply,ok.2.1 h,hw,smul_zero,add_zero]

theorem obstruction (H : (L.family n).Maximum I p) (pos : Positive I.faces p) : False := by
  have co := L.seams _ _ H.ok.1
  obtain ⟨K⟩ := L.boundary _ _ H.ok.1
  obtain ⟨i,op⟩ := L.interior H.ok pos
  exact H.contradiction pos.regular (co.flat I.connected pos)
    ((K.charts pos.regular I.connected).circular pos.regular) op

/-- A maximizing presentation necessarily has a flat triangle. -/
theorem flat_face (H : (L.family n).Maximum I p) :
    ∃ t ∈ I.faces, area p t = 0 := by
  by_contra! h
  exact L.obstruction H (fun t ht => lt_of_le_of_ne (H.ok.2.2 _ ht) (h t ht).symm)

end Layouts
end GilbertPollak.Surface
end
