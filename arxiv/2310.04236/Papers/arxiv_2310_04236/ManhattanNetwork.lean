module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.PatternAss
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse Manhattan Networks and Harmon's Observation (Sections 3.1.1 & 3.1.2)

Formalization of Sections 3.1.1 and 3.1.2 of Berendsohn, Kozma, and Opler:
- **Harmon's Observation (`sec311`)**: a finite planar point set `P` is arborally satisfied if and
  only if every pair of points in `P` is connected by a monotone rectilinear staircase path whose
  vertices lie in `P`.
- **Small Manhattan Network Lower Bound (`sec3.1`, Observation)**: for every `n ≥ 1`, there exists
  a `321`-avoiding point set `P ⊆ [0, 1]^2` of `2n` points in general position such that any
  Manhattan network for `P` has total segment length at least `n`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Sparse Manhattan Networks and Harmon's Observation (Section 3.1.1) -/

/-- A monotone rectilinear staircase path from `x` to `y` with vertices in `P` is a finite list
of waypoints starting at `x` and ending at `y`, contained in `P`, with consecutive points sharing
an `x`- or `y`-coordinate and both coordinates monotone along the list. -/
def IsMonotoneRectilinearPath (P : Finset Point2) (x y : Point2) (pts : List Point2) : Prop :=
  pts.head? = some x ∧ pts.getLast? = some y ∧
  (∀ z ∈ pts, z ∈ P) ∧
  pts.IsChain (fun p q ↦ xCoord p = xCoord q ∨ yCoord p = yCoord q) ∧
  (xCoord x ≤ xCoord y → pts.Pairwise (fun p q ↦ xCoord p ≤ xCoord q)) ∧
  (xCoord y ≤ xCoord x → pts.Pairwise (fun p q ↦ xCoord q ≤ xCoord p)) ∧
  (yCoord x ≤ yCoord y → pts.Pairwise (fun p q ↦ yCoord p ≤ yCoord q)) ∧
  (yCoord y ≤ yCoord x → pts.Pairwise (fun p q ↦ yCoord q ≤ yCoord p))

/-- Two points `x, y ∈ P` are monotone-rectilinearly connected in `P` (`x ~_P y`) if there exists
a monotone rectilinear staircase path from `x` to `y` with all corners in `P`. -/
def MonotoneRectilinearConnected (P : Finset Point2) (x y : Point2) : Prop :=
  ∃ pts : List Point2, IsMonotoneRectilinearPath P x y pts

private theorem isMonotoneRectilinearPath_refl {P : Finset Point2} {x : Point2} (hx : x ∈ P) :
    IsMonotoneRectilinearPath P x x [x] := by
  refine ⟨rfl, rfl, fun z hz ↦ ?_, List.isChain_singleton _,
    fun _ ↦ List.pairwise_singleton _ _, fun _ ↦ List.pairwise_singleton _ _,
    fun _ ↦ List.pairwise_singleton _ _, fun _ ↦ List.pairwise_singleton _ _⟩
  simp only [List.mem_singleton] at hz; exact hz ▸ hx

private theorem isMonotoneRectilinearPath_pair {P : Finset Point2} {x y : Point2}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : xCoord x = xCoord y ∨ yCoord x = yCoord y) :
    IsMonotoneRectilinearPath P x y [x, y] := by
  refine ⟨rfl, rfl, fun z hz ↦ ?_, List.isChain_pair.mpr hxy,
    fun h ↦ List.pairwise_pair.mpr h, fun h ↦ List.pairwise_pair.mpr h,
    fun h ↦ List.pairwise_pair.mpr h, fun h ↦ List.pairwise_pair.mpr h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> assumption

private theorem pairwise_append_singleton_cons {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} {x : α}
    (h₁ : (l₁ ++ [x]).Pairwise R) (h₂ : (x :: l₂).Pairwise R)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) :
    (l₁ ++ x :: l₂).Pairwise R := by
  rw [List.pairwise_append] at h₁ ⊢
  refine ⟨h₁.1, h₂, fun a ha b hb ↦ ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact h₁.2.2 a ha _ (List.mem_singleton.mpr rfl)
  · exact htrans (h₁.2.2 a ha _ (List.mem_singleton.mpr rfl))
      ((List.pairwise_cons.mp h₂).1 b hb')

private theorem isChain_append_singleton_cons {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} {r : α}
    (h₁ : (l₁ ++ [r]).IsChain R) (h₂ : (r :: l₂).IsChain R) :
    (l₁ ++ r :: l₂).IsChain R := by
  induction l₁ with
  | nil => exact h₂
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.singleton_append] at h₁ ⊢
      exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h₁).1, h₂⟩
    | cons b tl' =>
      simp only [List.cons_append] at h₁ ⊢
      exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h₁).1,
        ih (List.isChain_cons_cons.mp h₁).2⟩

private theorem isMonotoneRectilinearPath_trans {P : Finset Point2} {x r y : Point2}
    {pts₁ pts₂ : List Point2}
    (h₁ : IsMonotoneRectilinearPath P x r pts₁) (h₂ : IsMonotoneRectilinearPath P r y pts₂)
    (hx_le : xCoord x ≤ xCoord y → xCoord x ≤ xCoord r ∧ xCoord r ≤ xCoord y)
    (hx_ge : xCoord y ≤ xCoord x → xCoord y ≤ xCoord r ∧ xCoord r ≤ xCoord x)
    (hy_le : yCoord x ≤ yCoord y → yCoord x ≤ yCoord r ∧ yCoord r ≤ yCoord y)
    (hy_ge : yCoord y ≤ yCoord x → yCoord y ≤ yCoord r ∧ yCoord r ≤ yCoord x) :
    MonotoneRectilinearConnected P x y := by
  cases pts₁ using List.reverseRecOn with
  | nil => simp [IsMonotoneRectilinearPath] at h₁
  | append_singleton l₁ r₁ =>
    cases pts₂ with
    | nil => simp [IsMonotoneRectilinearPath] at h₂
    | cons r₂ l₂ =>
      have hr₁ : r₁ = r := Option.some.inj (by simpa using h₁.2.1)
      have hr₂ : r₂ = r := Option.some.inj (by simpa using h₂.1)
      subst r₁; subst r₂
      refine ⟨l₁ ++ r :: l₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases l₁ <;> simpa using h₁.1
      · cases l₂ with
        | nil => exact Option.some.inj (by simpa using h₂.2.1)
        | cons _ _ => simpa using h₂.2.1
      · intro z hz
        rcases List.mem_append.mp hz with hz₁ | hz₂
        · exact h₁.2.2.1 z (List.mem_append_left _ hz₁)
        · exact h₂.2.2.1 z hz₂
      · exact isChain_append_singleton_cons h₁.2.2.2.1 h₂.2.2.2.1
      · exact fun h ↦ pairwise_append_singleton_cons
          (h₁.2.2.2.2.1 (hx_le h).1) (h₂.2.2.2.2.1 (hx_le h).2) le_trans
      · exact fun h ↦ pairwise_append_singleton_cons
          (h₁.2.2.2.2.2.1 (hx_ge h).2) (h₂.2.2.2.2.2.1 (hx_ge h).1) (fun h1 h2 ↦ le_trans h2 h1)
      · exact fun h ↦ pairwise_append_singleton_cons
          (h₁.2.2.2.2.2.2.1 (hy_le h).1) (h₂.2.2.2.2.2.2.1 (hy_le h).2) le_trans
      · exact fun h ↦ pairwise_append_singleton_cons
          (h₁.2.2.2.2.2.2.2 (hy_ge h).2) (h₂.2.2.2.2.2.2.2 (hy_ge h).1)
          (fun h1 h2 ↦ le_trans h2 h1)

private noncomputable def boxPoints (P : Finset Point2) (x y : Point2) : Finset Point2 := by
  classical
  exact P.filter fun z ↦
    min (xCoord x) (xCoord y) ≤ xCoord z ∧ xCoord z ≤ max (xCoord x) (xCoord y) ∧
    min (yCoord x) (yCoord y) ≤ yCoord z ∧ yCoord z ≤ max (yCoord x) (yCoord y)

private theorem boxPoints_card_lt_left {P : Finset Point2} {x y r : Point2}
    (hy : y ∈ P) (hry : r ≠ y)
    (hxmin : min (xCoord x) (xCoord y) ≤ xCoord r) (hxmax : xCoord r ≤ max (xCoord x) (xCoord y))
    (hymin : min (yCoord x) (yCoord y) ≤ yCoord r) (hymax : yCoord r ≤ max (yCoord x) (yCoord y)) :
    (boxPoints P x r).card < (boxPoints P x y).card := by
  classical
  refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [boxPoints, Finset.mem_filter] at hz ⊢
    exact ⟨hz.1,
      le_trans (le_min (min_le_left _ _) hxmin) hz.2.1,
      le_trans hz.2.2.1 (max_le (le_max_left _ _) hxmax),
      le_trans (le_min (min_le_left _ _) hymin) hz.2.2.2.1,
      le_trans hz.2.2.2.2 (max_le (le_max_left _ _) hymax)⟩
  · have hy_mem := hsub (Finset.mem_filter.mpr
      ⟨hy, min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩)
    simp only [boxPoints, Finset.mem_filter] at hy_mem
    rcases hy_mem with ⟨_, h1, h2, h3, h4⟩
    apply hry (point2_ext ?_ ?_)
    · rcases le_total (xCoord x) (xCoord y) with hle1 | hge1 <;>
        rcases le_total (xCoord x) (xCoord r) with hle2 | hge2
      · rw [min_eq_left hle1] at hxmin; rw [max_eq_right hle1] at hxmax
        rw [min_eq_left hle2] at h1; rw [max_eq_right hle2] at h2
        linarith
      · rw [min_eq_left hle1] at hxmin; rw [max_eq_right hle1] at hxmax
        rw [min_eq_right hge2] at h1; rw [max_eq_left hge2] at h2
        linarith
      · rw [min_eq_right hge1] at hxmin; rw [max_eq_left hge1] at hxmax
        rw [min_eq_left hle2] at h1; rw [max_eq_right hle2] at h2
        linarith
      · rw [min_eq_right hge1] at hxmin; rw [max_eq_left hge1] at hxmax
        rw [min_eq_right hge2] at h1; rw [max_eq_left hge2] at h2
        linarith
    · rcases le_total (yCoord x) (yCoord y) with hle1 | hge1 <;>
        rcases le_total (yCoord x) (yCoord r) with hle2 | hge2
      · rw [min_eq_left hle1] at hymin; rw [max_eq_right hle1] at hymax
        rw [min_eq_left hle2] at h3; rw [max_eq_right hle2] at h4
        linarith
      · rw [min_eq_left hle1] at hymin; rw [max_eq_right hle1] at hymax
        rw [min_eq_right hge2] at h3; rw [max_eq_left hge2] at h4
        linarith
      · rw [min_eq_right hge1] at hymin; rw [max_eq_left hge1] at hymax
        rw [min_eq_left hle2] at h3; rw [max_eq_right hle2] at h4
        linarith
      · rw [min_eq_right hge1] at hymin; rw [max_eq_left hge1] at hymax
        rw [min_eq_right hge2] at h3; rw [max_eq_left hge2] at h4
        linarith

private theorem boxPoints_card_lt_right {P : Finset Point2} {x y r : Point2}
    (hx : x ∈ P) (hrx : r ≠ x)
    (hxmin : min (xCoord x) (xCoord y) ≤ xCoord r) (hxmax : xCoord r ≤ max (xCoord x) (xCoord y))
    (hymin : min (yCoord x) (yCoord y) ≤ yCoord r) (hymax : yCoord r ≤ max (yCoord x) (yCoord y)) :
    (boxPoints P r y).card < (boxPoints P x y).card := by
  have hsym : ∀ a b : Point2, boxPoints P a b = boxPoints P b a := by
    intro a b; ext z; simp only [boxPoints, Finset.mem_filter, min_comm, max_comm]
  rw [hsym r y, hsym x y]
  exact boxPoints_card_lt_left hx hrx
    (by simpa [min_comm] using hxmin) (by simpa [max_comm] using hxmax)
    (by simpa [min_comm] using hymin) (by simpa [max_comm] using hymax)

private theorem mid_between_of_pairwise {a z y : Point2} {rest : List Point2}
    (hy_in : y ∈ z :: rest) (f : Point2 → ℝ)
    (hle_p : f a ≤ f y → (a :: z :: rest).Pairwise (fun p q ↦ f p ≤ f q))
    (hge_p : f y ≤ f a → (a :: z :: rest).Pairwise (fun p q ↦ f q ≤ f p)) :
    min (f a) (f y) ≤ f z ∧ f z ≤ max (f a) (f y) := by
  refine ⟨?_, ?_⟩
  · rcases le_total (f a) (f y) with hle | hge
    · rw [min_eq_left hle]; exact (List.pairwise_cons.mp (hle_p hle)).1 z (List.mem_cons_self ..)
    · rw [min_eq_right hge]
      rcases List.mem_cons.mp hy_in with rfl | hy'
      · exact le_rfl
      · exact (List.pairwise_cons.mp (List.pairwise_cons.mp (hge_p hge)).2).1 y hy'
  · rcases le_total (f a) (f y) with hle | hge
    · rw [max_eq_right hle]
      rcases List.mem_cons.mp hy_in with rfl | hy'
      · exact le_rfl
      · exact (List.pairwise_cons.mp (List.pairwise_cons.mp (hle_p hle)).2).1 y hy'
    · rw [max_eq_left hge]; exact (List.pairwise_cons.mp (hge_p hge)).1 z (List.mem_cons_self ..)

private theorem exists_witness_of_monotonePath {P : Finset Point2} {x y : Point2}
    {pts : List Point2} (hpath : IsMonotoneRectilinearPath P x y pts)
    (hxne : xCoord x ≠ xCoord y) (hyne : yCoord x ≠ yCoord y) :
    ∃ r ∈ P, r ≠ x ∧ r ≠ y ∧
      min (xCoord x) (xCoord y) ≤ xCoord r ∧ xCoord r ≤ max (xCoord x) (xCoord y) ∧
      min (yCoord x) (yCoord y) ≤ yCoord r ∧ yCoord r ≤ max (yCoord x) (yCoord y) := by
  induction pts generalizing x with
  | nil => simp [IsMonotoneRectilinearPath] at hpath
  | cons a tl ih =>
    have ha : a = x := Option.some.inj hpath.1; subst ha
    cases tl with
    | nil => exact absurd (congrArg xCoord (Option.some.inj hpath.2.1)) hxne
    | cons z rest =>
      by_cases hza : z = a
      · subst hza
        refine ih ⟨rfl, hpath.2.1, fun w hw ↦ hpath.2.2.1 w (List.mem_cons_of_mem _ hw),
          (List.isChain_cons_cons.mp hpath.2.2.2.1).2,
          fun h ↦ (List.pairwise_cons.mp (hpath.2.2.2.2.1 h)).2,
          fun h ↦ (List.pairwise_cons.mp (hpath.2.2.2.2.2.1 h)).2,
          fun h ↦ (List.pairwise_cons.mp (hpath.2.2.2.2.2.2.1 h)).2,
          fun h ↦ (List.pairwise_cons.mp (hpath.2.2.2.2.2.2.2 h)).2⟩ hxne hyne
      · have hchain := (List.isChain_cons_cons.mp hpath.2.2.2.1).1
        have hzy : z ≠ y := by
          intro hzy; subst hzy; rcases hchain with h1 | h1 <;> [exact hxne h1; exact hyne h1]
        have hy_in : y ∈ z :: rest := by
          rcases List.mem_cons.mp (List.mem_of_getLast? hpath.2.1) with rfl | h
          · exact absurd rfl hxne
          · exact h
        have hbx := mid_between_of_pairwise hy_in xCoord hpath.2.2.2.2.1 hpath.2.2.2.2.2.1
        have hby := mid_between_of_pairwise hy_in yCoord hpath.2.2.2.2.2.2.1 hpath.2.2.2.2.2.2.2
        exact ⟨z, hpath.2.2.1 z (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          hza, hzy, hbx.1, hbx.2, hby.1, hby.2⟩

/-- **Harmon's Observation (`sec311`)**: A finite planar point set `P` is arborally satisfied if
and only if every pair of points `x, y ∈ P` is connected by a monotone rectilinear staircase path
whose corners lie in `P`. -/
theorem isArborallySatisfied_iff_monotoneRectilinearConnected (P : Finset Point2) :
    IsArborallySatisfied P ↔ ∀ x ∈ P, ∀ y ∈ P, MonotoneRectilinearConnected P x y := by
  constructor
  · intro hP
    suffices h : ∀ (k : ℕ) (x y : Point2), x ∈ P → y ∈ P → (boxPoints P x y).card = k →
        MonotoneRectilinearConnected P x y from fun x hx y hy ↦ h _ x y hx hy rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x y hx hy hcard
      by_cases hxy : x = y
      · subst hxy; exact ⟨[x], isMonotoneRectilinearPath_refl hx⟩
      · by_cases hx_eq : xCoord x = xCoord y
        · exact ⟨[x, y], isMonotoneRectilinearPath_pair hx hy (Or.inl hx_eq)⟩
        · by_cases hy_eq : yCoord x = yCoord y
          · exact ⟨[x, y], isMonotoneRectilinearPath_pair hx hy (Or.inr hy_eq)⟩
          · rcases hP x hx y hy with h1 | h2 | ⟨r, hrP, hrx, hry, hxmin, hxmax, hymin, hymax⟩
            · exact absurd h1 hx_eq
            · exact absurd h2 hy_eq
            · have hlt1 := hcard ▸ boxPoints_card_lt_left hy hry hxmin hxmax hymin hymax
              have hlt2 := hcard ▸ boxPoints_card_lt_right hx hrx hxmin hxmax hymin hymax
              rcases ih _ hlt1 x r hx hrP rfl with ⟨pts₁, hpts₁⟩
              rcases ih _ hlt2 r y hrP hy rfl with ⟨pts₂, hpts₂⟩
              refine isMonotoneRectilinearPath_trans hpts₁ hpts₂ ?_ ?_ ?_ ?_
              · intro h; rw [min_eq_left h] at hxmin; rw [max_eq_right h] at hxmax
                exact ⟨hxmin, hxmax⟩
              · intro h; rw [min_eq_right h] at hxmin; rw [max_eq_left h] at hxmax
                exact ⟨hxmin, hxmax⟩
              · intro h; rw [min_eq_left h] at hymin; rw [max_eq_right h] at hymax
                exact ⟨hymin, hymax⟩
              · intro h; rw [min_eq_right h] at hymin; rw [max_eq_left h] at hymax
                exact ⟨hymin, hymax⟩
  · intro hconn x hx y hy
    by_cases hx_eq : xCoord x = xCoord y
    · exact Or.inl hx_eq
    · by_cases hy_eq : yCoord x = yCoord y
      · exact Or.inr (Or.inl hy_eq)
      · rcases hconn x hx y hy with ⟨pts, hpts⟩
        exact Or.inr (Or.inr (exists_witness_of_monotonePath hpts hx_eq hy_eq))

/-! ### 2. Small Manhattan Network Lower Bound (Section 3.1.2) -/

/-- A closed axis-parallel line segment `[xMin, xMax] × [yMin, yMax]` in `ℝ²` (`xMin = xMax` or
`yMin = yMax`). -/
@[ext]
structure AxisSegment where
  /-- Left `x`-coordinate. -/ xMin : ℝ
  /-- Right `x`-coordinate. -/ xMax : ℝ
  /-- Bottom `y`-coordinate. -/ yMin : ℝ
  /-- Top `y`-coordinate. -/ yMax : ℝ
  hx : xMin ≤ xMax
  hy : yMin ≤ yMax
  axis : xMin = xMax ∨ yMin = yMax

namespace AxisSegment

/-- Membership of a planar point in a closed axis-parallel segment. -/
def mem (s : AxisSegment) (p : Point2) : Prop :=
  s.xMin ≤ xCoord p ∧ xCoord p ≤ s.xMax ∧ s.yMin ≤ yCoord p ∧ yCoord p ≤ s.yMax

instance instMembership : Membership Point2 AxisSegment where
  mem s p := s.mem p

/-- Euclidean length `(xMax - xMin) + (yMax - yMin)` of an axis-parallel segment. -/
def length (s : AxisSegment) : ℝ :=
  (s.xMax - s.xMin) + (s.yMax - s.yMin)

theorem length_nonneg (s : AxisSegment) : 0 ≤ s.length := by
  unfold length; linarith [s.hx, s.hy]

end AxisSegment

/-- Total length `∑ s ∈ N, s.length` of a finite collection `N` of axis-parallel segments. -/
def totalLength (N : Finset AxisSegment) : ℝ :=
  ∑ s ∈ N, s.length

/-- A closed axis-parallel segment `[p, q]` between two axis-aligned points `p` and `q` is covered
by `N` if every point on `[p, q]` belongs to some segment `s ∈ N`. -/
def SegmentCoveredBy (N : Finset AxisSegment) (p q : Point2) : Prop :=
  ∀ z : Point2,
    min (xCoord p) (xCoord q) ≤ xCoord z → xCoord z ≤ max (xCoord p) (xCoord q) →
    min (yCoord p) (yCoord q) ≤ yCoord z → yCoord z ≤ max (yCoord p) (yCoord q) →
    ∃ s ∈ N, z ∈ s

/-- A finite collection `N` of axis-parallel segments is a *Manhattan network* for `P`
(Section 3.1.2) if every pair `p, q ∈ P` is connected by a monotone rectilinear path whose
consecutive segments are all covered by `N`. -/
def IsManhattanNetwork (P : Finset Point2) (N : Finset AxisSegment) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∃ pts : List Point2,
    pts.head? = some p ∧ pts.getLast? = some q ∧
    pts.IsChain (fun u v ↦ (xCoord u = xCoord v ∨ yCoord u = yCoord v) ∧ SegmentCoveredBy N u v) ∧
    (xCoord p ≤ xCoord q → pts.Pairwise (fun u v ↦ xCoord u ≤ xCoord v)) ∧
    (xCoord q ≤ xCoord p → pts.Pairwise (fun u v ↦ xCoord v ≤ xCoord u)) ∧
    (yCoord p ≤ yCoord q → pts.Pairwise (fun u v ↦ yCoord u ≤ yCoord v)) ∧
    (yCoord q ≤ yCoord p → pts.Pairwise (fun u v ↦ yCoord v ≤ yCoord u))

/-- Left-hand lower-bound point `p_i = ((i + 1) / (2 n^2), (2 i) / (2 n))` for `i : Fin n`. -/
noncomputable def smallMNLeftPoint (n : ℕ) (i : Fin n) : Point2 :=
  mkPoint2 (((i.val : ℝ) + 1) / (2 * (n : ℝ) ^ 2)) ((2 * (i.val : ℝ)) / (2 * (n : ℝ)))

/-- Right-hand lower-bound point `q_i = ((2 n^2 - n + i + 1) / (2 n^2), (2 i + 1) / (2 n))` for
`i : Fin n`. -/
noncomputable def smallMNRightPoint (n : ℕ) (i : Fin n) : Point2 :=
  mkPoint2 ((2 * (n : ℝ) ^ 2 - (n : ℝ) + (i.val : ℝ) + 1) / (2 * (n : ℝ) ^ 2))
    ((2 * (i.val : ℝ) + 1) / (2 * (n : ℝ)))

/-- The `321`-avoiding `2n`-point set `P = {p_i} ∪ {q_i}` of Section 3.1.2. -/
noncomputable def smallMNLowerBoundPoints (n : ℕ) : Finset Point2 := by
  classical
  exact Finset.univ.image (smallMNLeftPoint n) ∪ Finset.univ.image (smallMNRightPoint n)

private theorem smallMNLeftPoint_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (smallMNLeftPoint n) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have hx := congrArg xCoord hij
  simp only [smallMNLeftPoint, xCoord_mkPoint2, div_left_inj₀ (ne_of_gt hn_pos)] at hx
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

private theorem smallMNRightPoint_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (smallMNRightPoint n) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have hx := congrArg xCoord hij
  simp only [smallMNRightPoint, xCoord_mkPoint2, div_left_inj₀ (ne_of_gt hn_pos)] at hx
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

private theorem smallMNLeft_xCoord_lt_right (n : ℕ) (hn : 1 ≤ n) (i j : Fin n) :
    xCoord (smallMNLeftPoint n i) < xCoord (smallMNRightPoint n j) := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  simp only [smallMNLeftPoint, smallMNRightPoint, xCoord_mkPoint2,
    div_lt_div_iff_of_pos_right hn_pos]
  nlinarith

private theorem smallMNLeft_yCoord_lt_right (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    yCoord (smallMNLeftPoint n i) < yCoord (smallMNRightPoint n i) := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  simp only [smallMNLeftPoint, smallMNRightPoint, yCoord_mkPoint2,
    div_lt_div_iff_of_pos_right hn_pos]
  linarith

private theorem smallMNRight_yCoord_lt_next_left (n : ℕ) (hn : 1 ≤ n) {i j : Fin n} (hij : i < j) :
    yCoord (smallMNRightPoint n i) < yCoord (smallMNLeftPoint n j) := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
  simp only [smallMNLeftPoint, smallMNRightPoint, yCoord_mkPoint2,
    div_lt_div_iff_of_pos_right hn_pos]
  linarith

/-- For `n ≥ 1`, `smallMNLowerBoundPoints n` lies inside the unit square `[0, 1]^2`. -/
theorem smallMNLowerBoundPoints_subset_unitSquare (n : ℕ) (hn : 1 ≤ n) :
    ∀ p ∈ smallMNLowerBoundPoints n,
      0 ≤ xCoord p ∧ xCoord p ≤ 1 ∧ 0 ≤ yCoord p ∧ yCoord p ≤ 1 := by
  intro p hp
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden1 : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rcases Finset.mem_union.mp hp with hL | hR
  · rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
    have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hi1 : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    simp only [smallMNLeftPoint, xCoord_mkPoint2, yCoord_mkPoint2]
    exact ⟨div_nonneg (by linarith) (le_of_lt hden1), (div_le_one hden1).mpr (by nlinarith),
      div_nonneg (by linarith) (le_of_lt hden2), (div_le_one hden2).mpr (by linarith)⟩
  · rcases Finset.mem_image.mp hR with ⟨i, _, rfl⟩
    have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    have hi1 : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    simp only [smallMNRightPoint, xCoord_mkPoint2, yCoord_mkPoint2]
    exact ⟨div_nonneg (by nlinarith) (le_of_lt hden1), (div_le_one hden1).mpr (by nlinarith),
      div_nonneg (by linarith) (le_of_lt hden2), (div_le_one hden2).mpr (by linarith)⟩

/-- For `n ≥ 1`, `smallMNLowerBoundPoints n` has cardinality `2 * n`. -/
theorem card_smallMNLowerBoundPoints (n : ℕ) (hn : 1 ≤ n) :
    (smallMNLowerBoundPoints n).card = 2 * n := by
  classical
  unfold smallMNLowerBoundPoints
  rw [Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (smallMNLeftPoint_injective n hn),
    Finset.card_image_of_injective _ (smallMNRightPoint_injective n hn),
    Finset.card_univ, Fintype.card_fin]
  · ring
  · rw [Finset.disjoint_left]
    intro p hpL hpR
    rcases Finset.mem_image.mp hpL with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hpR with ⟨j, _, heq⟩
    linarith [smallMNLeft_xCoord_lt_right n hn i j, congrArg xCoord heq]

/-- For `n ≥ 1`, `smallMNLowerBoundPoints n` is in general position. -/
theorem inGeneralPosition_smallMNLowerBoundPoints (n : ℕ) (hn : 1 ≤ n) :
    InGeneralPosition (smallMNLowerBoundPoints n) := by
  classical
  have hy_lt_of_idx : ∀ (b₁ b₂ : Bool) (i j : Fin n),
      (i < j ∨ (i = j ∧ b₁ = false ∧ b₂ = true)) →
      yCoord (if b₁ then smallMNRightPoint n i else smallMNLeftPoint n i) <
      yCoord (if b₂ then smallMNRightPoint n j else smallMNLeftPoint n j) := by
    intro b₁ b₂ i j h
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rcases h with hlt | ⟨_, _, h⟩
      · exact lt_trans (smallMNLeft_yCoord_lt_right n hn i)
          (smallMNRight_yCoord_lt_next_left n hn hlt)
      · cases h
    · rcases h with hlt | ⟨rfl, _⟩
      · exact lt_trans (smallMNLeft_yCoord_lt_right n hn i)
          (lt_trans (smallMNRight_yCoord_lt_next_left n hn hlt)
            (smallMNLeft_yCoord_lt_right n hn j))
      · exact smallMNLeft_yCoord_lt_right n hn i
    · rcases h with hlt | ⟨_, _, h⟩
      · exact smallMNRight_yCoord_lt_next_left n hn hlt
      · cases h
    · rcases h with hlt | ⟨_, h, _⟩
      · exact lt_trans (smallMNRight_yCoord_lt_next_left n hn hlt)
          (smallMNLeft_yCoord_lt_right n hn j)
      · cases h
  intro p hp q hq hpq
  refine ⟨fun hx ↦ hpq ?_, fun hy ↦ hpq ?_⟩
  · rcases Finset.mem_union.mp hp with hpL | hpR <;>
      rcases Finset.mem_union.mp hq with hqL | hqR
    · rcases Finset.mem_image.mp hpL with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hqL with ⟨j, _, rfl⟩
      simp only [smallMNLeftPoint, xCoord_mkPoint2,
        div_left_inj₀ (ne_of_gt (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2))] at hx
      have hij : i = j := Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
      rw [hij]
    · rcases Finset.mem_image.mp hpL with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hqR with ⟨j, _, rfl⟩
      linarith [smallMNLeft_xCoord_lt_right n hn i j]
    · rcases Finset.mem_image.mp hpR with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hqL with ⟨j, _, rfl⟩
      linarith [smallMNLeft_xCoord_lt_right n hn j i]
    · rcases Finset.mem_image.mp hpR with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hqR with ⟨j, _, rfl⟩
      simp only [smallMNRightPoint, xCoord_mkPoint2,
        div_left_inj₀ (ne_of_gt (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2))] at hx
      rw [Fin.ext (Nat.cast_injective (R := ℝ) (by linarith) : i.val = j.val)]
  · have hrep : ∀ z ∈ smallMNLowerBoundPoints n, ∃ (b : Bool) (i : Fin n),
        z = if b then smallMNRightPoint n i else smallMNLeftPoint n i := by
      intro z hz
      rcases Finset.mem_union.mp hz with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩; exact ⟨false, i, rfl⟩
      · rcases Finset.mem_image.mp hR with ⟨i, _, rfl⟩; exact ⟨true, i, rfl⟩
    rcases hrep p hp with ⟨b₁, i, rfl⟩
    rcases hrep q hq with ⟨b₂, j, rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · linarith [hy_lt_of_idx b₁ b₂ i j (Or.inl hlt)]
    · cases b₁ <;> cases b₂
      · rfl
      · linarith [hy_lt_of_idx false true i i (Or.inr ⟨rfl, rfl, rfl⟩)]
      · linarith [hy_lt_of_idx false true i i (Or.inr ⟨rfl, rfl, rfl⟩)]
      · rfl
    · linarith [hy_lt_of_idx b₂ b₁ j i (Or.inl hgt)]

/-- For `n ≥ 1`, `smallMNLowerBoundPoints n` avoids the pattern `321`. -/
theorem avoids321_smallMNLowerBoundPoints (n : ℕ) (hn : 1 ≤ n) :
    PointSetAvoidsPattern (smallMNLowerBoundPoints n) pattern321 := by
  classical
  have hn_pos1 : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have hn_pos2 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hmono : ∀ (b : Bool) {i j : Fin n},
      xCoord (if b then smallMNRightPoint n i else smallMNLeftPoint n i) <
      xCoord (if b then smallMNRightPoint n j else smallMNLeftPoint n j) →
      yCoord (if b then smallMNRightPoint n i else smallMNLeftPoint n i) <
      yCoord (if b then smallMNRightPoint n j else smallMNLeftPoint n j) := by
    intro b i j hx
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, smallMNLeftPoint, smallMNRightPoint,
      xCoord_mkPoint2, yCoord_mkPoint2, div_lt_div_iff_of_pos_right hn_pos1,
      div_lt_div_iff_of_pos_right hn_pos2] at hx ⊢ <;> linarith
  rintro ⟨f, hfP, hfx, hfy⟩
  have hcontra : ∀ (b : Bool) {u v : Fin 3}, u < v →
      f u ∈ Finset.univ.image
        (fun i ↦ if b then smallMNRightPoint n i else smallMNLeftPoint n i) →
      f v ∈ Finset.univ.image
        (fun i ↦ if b then smallMNRightPoint n i else smallMNLeftPoint n i) →
      False := by
    intro b u v huv hu hv
    rcases Finset.mem_image.mp hu with ⟨i, _, hiu⟩
    rcases Finset.mem_image.mp hv with ⟨j, _, hjv⟩
    have hy := hmono b (by simpa [← hiu, ← hjv] using hfx u v huv)
    rw [hiu, hjv] at hy
    have hpat := (hfy u v).mp hy
    fin_cases u <;> fin_cases v <;> revert huv hpat <;> decide
  have hside : ∀ u : Fin 3,
      f u ∈ Finset.univ.image
        (fun i ↦ if false then smallMNRightPoint n i else smallMNLeftPoint n i) ∨
      f u ∈ Finset.univ.image
        (fun i ↦ if true then smallMNRightPoint n i else smallMNLeftPoint n i) := by
    intro u; simpa using Finset.mem_union.mp (hfP u)
  rcases hside 0 with h0 | h0 <;> rcases hside 1 with h1 | h1 <;> rcases hside 2 with h2 | h2
  · exact hcontra false (by decide : (0 : Fin 3) < 1) h0 h1
  · exact hcontra false (by decide : (0 : Fin 3) < 1) h0 h1
  · exact hcontra false (by decide : (0 : Fin 3) < 2) h0 h2
  · exact hcontra true (by decide : (1 : Fin 3) < 2) h1 h2
  · exact hcontra false (by decide : (1 : Fin 3) < 2) h1 h2
  · exact hcontra true (by decide : (0 : Fin 3) < 2) h0 h2
  · exact hcontra true (by decide : (0 : Fin 3) < 1) h0 h1
  · exact hcontra true (by decide : (0 : Fin 3) < 1) h0 h1

private theorem exists_mem_Ioo_notMem_finset {u v : ℝ} (huv : u < v) (bad : Finset ℝ) :
    ∃ z : ℝ, u < z ∧ z < v ∧ z ∉ bad := by
  rcases ((Set.Ioo_infinite huv).sdiff bad.finite_toSet).nonempty with ⟨z, hz1, hz2⟩
  exact ⟨z, hz1.1, hz1.2, hz2⟩

private theorem interval_cover_length {ι : Type*} (S : Finset ι) (c d : ι → ℝ)
    (bad : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hcov : ∀ x : ℝ, a ≤ x → x ≤ b → x ∉ bad → ∃ s ∈ S, c s ≤ x ∧ x ≤ d s) :
    b - a ≤ ∑ s ∈ S, max 0 (min (d s) b - max (c s) a) := by
  classical
  suffices h : ∀ (m : ℕ) (T : Finset ι) (bad' : Finset ℝ) (b' : ℝ), T.card = m → a ≤ b' →
      (∀ x : ℝ, a ≤ x → x ≤ b' → x ∉ bad' → ∃ s ∈ T, c s ≤ x ∧ x ≤ d s) →
      b' - a ≤ ∑ s ∈ T, max 0 (min (d s) b' - max (c s) a) from h S.card S bad b rfl hab hcov
  intro m
  induction m with
  | zero =>
    intro T bad' b' hT hab' hcov'
    rcases eq_or_lt_of_le hab' with rfl | hlt
    · simp
    · rcases exists_mem_Ioo_notMem_finset hlt bad' with ⟨z, hza, hzb, hzbad⟩
      rcases hcov' z (le_of_lt hza) (le_of_lt hzb) hzbad with ⟨s, hs, _⟩
      have hpos := Finset.Nonempty.card_pos ⟨s, hs⟩; omega
  | succ m ih =>
    intro T bad' b' hT hab' hcov'
    rcases eq_or_lt_of_le hab' with rfl | hlt
    · simp only [sub_self]; exact Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    · have hex : ∃ s₁ ∈ T, c s₁ < b' ∧ b' ≤ d s₁ := by
        by_contra hno; push Not at hno
        let T_lt := T.filter fun s ↦ c s < b'
        have hz_ex : ∃ M : ℝ, M < b' ∧ ∀ s ∈ T, c s < b' → d s ≤ M := by
          by_cases hTlt : T_lt.Nonempty
          · refine ⟨T_lt.sup' hTlt d, (Finset.sup'_lt_iff _).mpr fun s hs ↦ ?_,
              fun s hs hcs ↦ Finset.le_sup' d (Finset.mem_filter.mpr ⟨hs, hcs⟩)⟩
            rcases Finset.mem_filter.mp hs with ⟨hsT, hcs⟩; exact hno s hsT hcs
          · exact ⟨a, hlt, fun s hs hcs ↦ absurd ⟨s, Finset.mem_filter.mpr ⟨hs, hcs⟩⟩ hTlt⟩
        rcases hz_ex with ⟨M, hMb, hM⟩
        rcases exists_mem_Ioo_notMem_finset (max_lt hlt hMb) bad' with ⟨z, hz1, hz2, hzbad⟩
        rcases hcov' z (le_trans (le_max_left _ _) (le_of_lt hz1)) (le_of_lt hz2) hzbad with
          ⟨s, hsT, hcs, hds⟩
        linarith [hM s hsT (lt_of_le_of_lt hcs hz2), le_max_right a M]
      rcases hex with ⟨s₁, hs₁, hcs₁, hds₁⟩
      let a' := max (c s₁) a
      have ha'_lt : a' < b' := max_lt hcs₁ hlt
      have hterm : b' - a' ≤ max 0 (min (d s₁) b' - max (c s₁) a) := by
        rw [min_eq_right hds₁]; exact le_max_right _ _
      have hcov_sub : ∀ x : ℝ, a ≤ x → x ≤ a' → x ∉ insert a' bad' →
          ∃ s ∈ T.erase s₁, c s ≤ x ∧ x ≤ d s := by
        intro x hax hxa' hxbad
        have hxne : x ≠ a' := fun h ↦ hxbad (Finset.mem_insert.mpr (Or.inl h))
        have hxbad' : x ∉ bad' := fun h ↦ hxbad (Finset.mem_insert.mpr (Or.inr h))
        rcases hcov' x hax (le_trans hxa' (le_of_lt ha'_lt)) hxbad' with ⟨s, hsT, hcs, hds⟩
        by_cases hss₁ : s = s₁
        · subst hss₁
          exact absurd (max_le hcs hax) (not_le.mpr (lt_of_le_of_ne hxa' hxne))
        · exact ⟨s, Finset.mem_erase.mpr ⟨hss₁, hsT⟩, hcs, hds⟩
      have hcard_erase : (T.erase s₁).card = m := by rw [Finset.card_erase_of_mem hs₁, hT]; omega
      have ih' := ih (T.erase s₁) (insert a' bad') a' hcard_erase (le_max_right _ _) hcov_sub
      rw [← Finset.add_sum_erase T (fun s ↦ max 0 (min (d s) b' - max (c s) a)) hs₁]
      have hsum_mono : ∑ s ∈ T.erase s₁, max 0 (min (d s) a' - max (c s) a) ≤
          ∑ s ∈ T.erase s₁, max 0 (min (d s) b' - max (c s) a) :=
        Finset.sum_le_sum fun s _ ↦
          max_le_max_left 0 (sub_le_sub_right (min_le_min_left _ (le_of_lt ha'_lt)) _)
      linarith

private theorem exists_path_edge_covering_x {N : Finset AxisSegment}
    {pts : List Point2} {a b : Point2} {y₀ y₁ x : ℝ}
    (hhead : pts.head? = some a) (hlast : pts.getLast? = some b)
    (hchain : pts.IsChain
      (fun u v ↦ (xCoord u = xCoord v ∨ yCoord u = yCoord v) ∧ SegmentCoveredBy N u v))
    (hpx : pts.Pairwise (fun u v ↦ xCoord u ≤ xCoord v))
    (hpy : pts.Pairwise (fun u v ↦ yCoord u ≤ yCoord v))
    (hya : y₀ ≤ yCoord a) (hyb : yCoord b ≤ y₁)
    (hax : xCoord a ≤ x) (hxb : x ≤ xCoord b) (hab_x : xCoord a < xCoord b)
    (hx_not_vert : ∀ s ∈ N, s.yMin ≠ s.yMax → s.xMin ≠ x) :
    ∃ s ∈ N, y₀ ≤ s.yMin ∧ s.yMax ≤ y₁ ∧ s.xMin ≤ x ∧ x ≤ s.xMax := by
  induction pts generalizing a with
  | nil => simp at hhead
  | cons u tl ih =>
    have hua : u = a := Option.some.inj hhead; subst hua
    cases tl with
    | nil =>
      have hub : u = b := Option.some.inj hlast; subst hub; exact absurd rfl (ne_of_lt hab_x)
    | cons v rest =>
      have hch1 := (List.isChain_cons_cons.mp hchain).1
      have huv_x := (List.pairwise_cons.mp hpx).1 v (List.mem_cons_self ..)
      have huv_y := (List.pairwise_cons.mp hpy).1 v (List.mem_cons_self ..)
      by_cases hxv : x ≤ xCoord v
      · rcases eq_or_lt_of_le huv_x with hxeq | hxlt
        · exact ih rfl hlast (List.isChain_cons_cons.mp hchain).2
            (List.pairwise_cons.mp hpx).2 (List.pairwise_cons.mp hpy).2
            (le_trans hya huv_y) (by linarith) (hxeq ▸ hab_x)
        · have hy_eq := hch1.1.resolve_left (ne_of_lt hxlt)
          rcases hch1.2 (mkPoint2 x (yCoord u)) (by simp [min_eq_left huv_x, hax])
            (by simp [max_eq_right huv_x, hxv]) (by simp [min_eq_left huv_y]) (by simp [hy_eq]) with
            ⟨s, hsN, hzs⟩
          have hx_in : s.xMin ≤ x ∧ x ≤ s.xMax := ⟨hzs.1, hzs.2.1⟩
          have hub_y : yCoord u ≤ yCoord b :=
            (List.pairwise_cons.mp hpy).1 b (List.mem_of_getLast? hlast)
          have hhoriz : s.yMin = s.yMax := by
            by_contra hnv
            exact hx_not_vert s hsN hnv (le_antisymm
              (by rcases s.axis with h1 | h2 <;> [linarith [hx_in.2]; exact absurd h2 hnv])
              (by rcases s.axis with h1 | h2 <;> [linarith [hx_in.1]; exact absurd h2 hnv]))
          have h1 := hzs.2.2.1; have h2 := hzs.2.2.2; simp only [yCoord_mkPoint2] at h1 h2
          exact ⟨s, hsN, by linarith, by linarith, hx_in.1, hx_in.2⟩
      · exact ih rfl hlast (List.isChain_cons_cons.mp hchain).2
          (List.pairwise_cons.mp hpx).2 (List.pairwise_cons.mp hpy).2
          (le_trans hya huv_y) (le_of_lt (lt_of_not_ge hxv))
          (lt_of_lt_of_le (lt_of_not_ge hxv) hxb)

private theorem exists_path_edge_covering_y {N : Finset AxisSegment}
    {pts : List Point2} {a b : Point2} {x₀ x₁ y : ℝ}
    (hhead : pts.head? = some a) (hlast : pts.getLast? = some b)
    (hchain : pts.IsChain
      (fun u v ↦ (xCoord u = xCoord v ∨ yCoord u = yCoord v) ∧ SegmentCoveredBy N u v))
    (hpx : pts.Pairwise (fun u v ↦ xCoord u ≤ xCoord v))
    (hpy : pts.Pairwise (fun u v ↦ yCoord u ≤ yCoord v))
    (hxa : x₀ ≤ xCoord a) (hxb : xCoord b ≤ x₁)
    (hay : yCoord a ≤ y) (hyb : y ≤ yCoord b) (hab_y : yCoord a < yCoord b)
    (hy_not_horiz : ∀ s ∈ N, s.xMin ≠ s.xMax → s.yMin ≠ y) :
    ∃ s ∈ N, x₀ ≤ s.xMin ∧ s.xMax ≤ x₁ ∧ s.yMin ≤ y ∧ y ≤ s.yMax := by
  induction pts generalizing a with
  | nil => simp at hhead
  | cons u tl ih =>
    have hua : u = a := Option.some.inj hhead; subst hua
    cases tl with
    | nil =>
      have hub : u = b := Option.some.inj hlast; subst hub; exact absurd rfl (ne_of_lt hab_y)
    | cons v rest =>
      have hch1 := (List.isChain_cons_cons.mp hchain).1
      have huv_x := (List.pairwise_cons.mp hpx).1 v (List.mem_cons_self ..)
      have huv_y := (List.pairwise_cons.mp hpy).1 v (List.mem_cons_self ..)
      by_cases hyv : y ≤ yCoord v
      · rcases eq_or_lt_of_le huv_y with hyeq | hylt
        · exact ih rfl hlast (List.isChain_cons_cons.mp hchain).2
            (List.pairwise_cons.mp hpx).2 (List.pairwise_cons.mp hpy).2
            (le_trans hxa huv_x) (by linarith) (hyeq ▸ hab_y)
        · have hx_eq := hch1.1.resolve_right (ne_of_lt hylt)
          rcases hch1.2 (mkPoint2 (xCoord u) y) (by simp [min_eq_left huv_x]) (by simp [hx_eq])
            (by simp [min_eq_left huv_y, hay]) (by simp [max_eq_right huv_y, hyv]) with
            ⟨s, hsN, hzs⟩
          have hy_in : s.yMin ≤ y ∧ y ≤ s.yMax := ⟨hzs.2.2.1, hzs.2.2.2⟩
          have hub_x : xCoord u ≤ xCoord b :=
            (List.pairwise_cons.mp hpx).1 b (List.mem_of_getLast? hlast)
          have hvert : s.xMin = s.xMax := by
            by_contra hnh
            exact hy_not_horiz s hsN hnh (le_antisymm
              (by rcases s.axis with h1 | h2 <;> [exact absurd h1 hnh; linarith [hy_in.2]])
              (by rcases s.axis with h1 | h2 <;> [exact absurd h1 hnh; linarith [hy_in.1]]))
          have h1 := hzs.1; have h2 := hzs.2.1; simp only [xCoord_mkPoint2] at h1 h2
          exact ⟨s, hsN, by linarith, by linarith, hy_in.1, hy_in.2⟩
      · exact ih rfl hlast (List.isChain_cons_cons.mp hchain).2
          (List.pairwise_cons.mp hpx).2 (List.pairwise_cons.mp hpy).2
          (le_trans hxa huv_x) (le_of_lt (lt_of_not_ge hyv))
          (lt_of_lt_of_le (lt_of_not_ge hyv) hyb)

/-- **Small Manhattan Network Lower Bound (`sec3.1`, Observation)**: For every `n ≥ 1`, any
Manhattan network `N` connecting all pairs in `smallMNLowerBoundPoints n` has total length at
least `n`. -/
theorem smallMNLowerBound_totalLength_ge (n : ℕ) (hn : 1 ≤ n)
    {N : Finset AxisSegment} (hN : IsManhattanNetwork (smallMNLowerBoundPoints n) N) :
    (n : ℝ) ≤ totalLength N := by
  classical
  let xL : Fin n → ℝ := fun i ↦ xCoord (smallMNLeftPoint n i)
  let xR : Fin n → ℝ := fun i ↦ xCoord (smallMNRightPoint n i)
  let yL : Fin n → ℝ := fun i ↦ yCoord (smallMNLeftPoint n i)
  let yR : Fin n → ℝ := fun i ↦ yCoord (smallMNRightPoint n i)
  let contrib : Fin n → AxisSegment → ℝ := fun i s ↦
    (if yL i ≤ s.yMin ∧ s.yMax ≤ yR i then max 0 (min s.xMax (xR i) - max s.xMin (xL i)) else 0) +
    (if xL i ≤ s.xMin ∧ s.xMax ≤ xR i then max 0 (min s.yMax (yR i) - max s.yMin (yL i)) else 0)
  have hpair_ge_one : ∀ i : Fin n, 1 ≤ ∑ s ∈ N, contrib i s := by
    intro i
    have hpL : smallMNLeftPoint n i ∈ smallMNLowerBoundPoints n :=
      Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hpR : smallMNRightPoint n i ∈ smallMNLowerBoundPoints n :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rcases hN _ hpL _ hpR with ⟨pts, hhead, hlast, hchain, hmono_x, _, hmono_y, _⟩
    have hx_lt : xL i < xR i := smallMNLeft_xCoord_lt_right n hn i i
    have hy_lt : yL i < yR i := smallMNLeft_yCoord_lt_right n hn i
    let H_i := N.filter fun s ↦ yL i ≤ s.yMin ∧ s.yMax ≤ yR i
    let V_i := N.filter fun s ↦ xL i ≤ s.xMin ∧ s.xMax ≤ xR i
    have hx_bound : xR i - xL i ≤ ∑ s ∈ H_i, max 0 (min s.xMax (xR i) - max s.xMin (xL i)) := by
      refine interval_cover_length H_i AxisSegment.xMin AxisSegment.xMax
        ((N.filter fun s ↦ s.yMin ≠ s.yMax).image AxisSegment.xMin) (le_of_lt hx_lt) ?_
      intro x hx1 hx2 hxbad
      rcases exists_path_edge_covering_x hhead hlast hchain (hmono_x (le_of_lt hx_lt))
        (hmono_y (le_of_lt hy_lt)) le_rfl le_rfl hx1 hx2 hx_lt
        (fun s hsN hnv hxeq ↦ hxbad (Finset.mem_image.mpr
          ⟨s, Finset.mem_filter.mpr ⟨hsN, hnv⟩, hxeq⟩)) with ⟨s, hsN, hy1, hy2, hsx1, hsx2⟩
      exact ⟨s, Finset.mem_filter.mpr ⟨hsN, hy1, hy2⟩, hsx1, hsx2⟩
    have hy_bound : yR i - yL i ≤ ∑ s ∈ V_i, max 0 (min s.yMax (yR i) - max s.yMin (yL i)) := by
      refine interval_cover_length V_i AxisSegment.yMin AxisSegment.yMax
        ((N.filter fun s ↦ s.xMin ≠ s.xMax).image AxisSegment.yMin) (le_of_lt hy_lt) ?_
      intro y hy1 hy2 hybad
      rcases exists_path_edge_covering_y hhead hlast hchain (hmono_x (le_of_lt hx_lt))
        (hmono_y (le_of_lt hy_lt)) le_rfl le_rfl hy1 hy2 hy_lt
        (fun s hsN hnh hyeq ↦ hybad (Finset.mem_image.mpr
          ⟨s, Finset.mem_filter.mpr ⟨hsN, hnh⟩, hyeq⟩)) with ⟨s, hsN, hx1, hx2, hsy1, hsy2⟩
      exact ⟨s, Finset.mem_filter.mpr ⟨hsN, hx1, hx2⟩, hsy1, hsy2⟩
    have hsum_eq : ∑ s ∈ N, contrib i s =
        (∑ s ∈ H_i, max 0 (min s.xMax (xR i) - max s.xMin (xL i))) +
        (∑ s ∈ V_i, max 0 (min s.yMax (yR i) - max s.yMin (yL i))) := by
      simp only [contrib, Finset.sum_add_distrib, H_i, V_i, Finset.sum_filter]
    have hspan_one : (xR i - xL i) + (yR i - yL i) = 1 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hden1 : (2 * (n : ℝ) ^ 2) ≠ 0 := by positivity
      have hden2 : (2 * (n : ℝ)) ≠ 0 := by positivity
      simp only [xL, xR, yL, yR, smallMNLeftPoint, smallMNRightPoint,
        xCoord_mkPoint2, yCoord_mkPoint2]
      field_simp; ring
    linarith
  have hseg_bound : ∀ s ∈ N, ∑ i : Fin n, contrib i s ≤ s.length := by
    intro s hsN
    have hy_disj : ∀ (i j : Fin n), i ≠ j →
        ¬ ((yL i ≤ s.yMin ∧ s.yMax ≤ yR i) ∧ (yL j ≤ s.yMin ∧ s.yMax ≤ yR j)) := by
      intro i j hij ⟨hi, hj⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [smallMNRight_yCoord_lt_next_left n hn hlt, hi.2, hj.1, s.hy]
      · linarith [smallMNRight_yCoord_lt_next_left n hn hgt, hj.2, hi.1, s.hy]
    have hsum1 : (∑ i : Fin n, if yL i ≤ s.yMin ∧ s.yMax ≤ yR i then
        max 0 (min s.xMax (xR i) - max s.xMin (xL i)) else 0) ≤ s.xMax - s.xMin := by
      by_cases hex : ∃ i₀ : Fin n, yL i₀ ≤ s.yMin ∧ s.yMax ≤ yR i₀
      · rcases hex with ⟨i₀, hi₀⟩
        rw [Finset.sum_eq_single i₀]
        · simp only [hi₀, and_self, ↓reduceIte]
          exact max_le (sub_nonneg.mpr s.hx) (sub_le_sub (min_le_left _ _) (le_max_left _ _))
        · intro j _ hji
          exact ite_eq_right_iff.mpr fun hj ↦ absurd ⟨hi₀, hj⟩ (hy_disj i₀ j hji.symm)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · push Not at hex
        rw [Finset.sum_eq_zero fun i _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr (hex i h.1))]
        exact sub_nonneg.mpr s.hx
    have hsum2 : (∑ i : Fin n, if xL i ≤ s.xMin ∧ s.xMax ≤ xR i then
        max 0 (min s.yMax (yR i) - max s.yMin (yL i)) else 0) ≤ s.yMax - s.yMin := by
      refine le_trans (Finset.sum_le_sum
        (g := fun i ↦ max 0 (min s.yMax (yR i) - max s.yMin (yL i))) fun i _ ↦ ?_) ?_
      · split_ifs
        · exact le_rfl
        · exact le_max_left _ _
      · suffices hpref : ∀ (k : ℕ) (hk : k ≤ n),
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
              max 0 (min s.yMax (yR i) - max s.yMin (yL i))) ≤
            (if hk0 : 0 < k then max s.yMin (min s.yMax (yR ⟨k - 1, by omega⟩)) - s.yMin else 0) ∧
            (if hk0 : 0 < k then max s.yMin (min s.yMax (yR ⟨k - 1, by omega⟩)) - s.yMin else 0) ≤
              s.yMax - s.yMin by
          have h := le_trans (hpref n le_rfl).1 (hpref n le_rfl).2
          have huniv : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by
            ext i; simp
          rwa [huniv] at h
        intro k
        induction k with
        | zero => intro _; simp [sub_nonneg.mpr s.hy]
        | succ k ihk =>
          intro hk
          rcases ihk (by omega) with ⟨h1, _⟩
          have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1) =
              insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hk_pos : 0 < k + 1 := Nat.zero_lt_succ k
          simp only [hk_pos, ↓reduceDIte, Nat.add_sub_cancel]
          refine ⟨?_, sub_le_sub_right (max_le s.hy (min_le_left _ _)) _⟩
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · have hsum0 : (∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 0),
                max 0 (min s.yMax (yR x) - max s.yMin (yL x))) = 0 := by simp
            rw [hsum0, add_zero]
            by_cases hle : min s.yMax (yR ⟨0, hk⟩) ≤ max s.yMin (yL ⟨0, hk⟩)
            · rw [max_eq_left (sub_nonpos.mpr hle)]
              linarith [le_max_left s.yMin (min s.yMax (yR ⟨0, hk⟩))]
            · push Not at hle
              rw [max_eq_right (sub_nonneg.mpr (le_of_lt hle)),
                max_eq_right (le_trans (le_max_left _ _) (le_of_lt hle))]
              linarith [le_max_left s.yMin (yL ⟨0, hk⟩)]
          · simp only [hk0, ↓reduceDIte] at h1
            have hlt_prev := smallMNRight_yCoord_lt_next_left n hn
              (show (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ by simp [Fin.lt_def]; omega)
            by_cases hle : min s.yMax (yR ⟨k, hk⟩) ≤ max s.yMin (yL ⟨k, hk⟩)
            · rw [max_eq_left (sub_nonpos.mpr hle), zero_add]
              exact le_trans h1 (sub_le_sub_right (max_le_max_left _ (min_le_min_left _
                (le_of_lt (lt_trans hlt_prev (smallMNLeft_yCoord_lt_right n hn ⟨k, hk⟩))))) _)
            · push Not at hle
              rw [max_eq_right (sub_nonneg.mpr (le_of_lt hle)),
                max_eq_right (le_trans (le_max_left _ _) (le_of_lt hle))]
              linarith [max_le_max_left s.yMin
                (le_trans (min_le_right s.yMax _) (le_of_lt hlt_prev))]
    simp only [contrib, Finset.sum_add_distrib, AxisSegment.length]; linarith
  have hsum_all : (n : ℝ) ≤ ∑ i : Fin n, ∑ s ∈ N, contrib i s := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin n, ∑ s ∈ N, contrib i s := Finset.sum_le_sum fun i _ ↦ hpair_ge_one i
  rw [Finset.sum_comm] at hsum_all
  exact le_trans hsum_all (Finset.sum_le_sum hseg_bound)

end Papers.arxiv_2310_04236
