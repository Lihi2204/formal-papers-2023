module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Liminf
   approximation sets for abstract rationals", arXiv:2309.13338,
   https://arxiv.org/abs/2309.13338, DOI: https://doi.org/10.1007/s00209-025-03841-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13338.CantorMeasure

/-!
# Hausdorff Dimension Lower Bound for Liminf Approximation Sets

Lower bound on the Hausdorff dimension of weighted liminf approximation sets `liminfApproxSet` and
`eventuallyLiminfApproxSet` on finite products of complete, totally bounded, open-ball
Ahlfors-regular metric spaces under eventual separation and uniform `κ`-covering.

## Main declarations

- `Papers.arxiv_2309_13338.exists_tail_dimH_rect_inter_liminfApproxSet_ge_of_cover`: master
  tail-shift rectangle-localized Hausdorff dimension lower bound under eventual `(β (S j))⁻¹`-
  separation and `κ * (β (S j))⁻¹`-covering (`κ > 0`).
- `Papers.arxiv_2309_13338.exists_tail_dimH_liminfApproxSet_shift_ge_of_cover`: Hausdorff
  dimension lower bound for all sufficiently far left shifts
  `liminfApproxSet β P (fun j ↦ S (j + t)) τ`.
- `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_ge_of_cover`: unconditional Hausdorff
  dimension lower bound for `eventuallyLiminfApproxSet β P S τ` under general `κ`-covering.
- `Papers.arxiv_2309_13338.dimH_liminfApproxSet_ge_of_cover_of_seed`: Hausdorff dimension lower
  bound for `liminfApproxSet β P S τ` under general `κ`-covering and a frequent seed rectangle.
- `Papers.arxiv_2309_13338.forall_seed_of_nested_step`: inductive seed-rectangle construction
  from step-wise nesting `κ * (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)`.
- `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_ge_of_isWeakMaximal`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_ge`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_ge_of_isWeakMaximal_of_seed`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_ge_of_seed`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_ge_of_forall_nested`: specializations for
  weakly maximal and maximal separated sets (`κ = 1`).

## Source correspondence

- `liminf_approximation.tex`: Section 3.3 (lower bound of
  `\label{main}`), Section 3.4 (proof of `\label{corollary}`), Section 1.3.

## Formalization Notes

- In `\label{main}` and Section 3.3, the source omits completeness (`CompleteSpace (F i)`) of the
  ambient metric spaces; without completeness the nested Cantor intersection `L_∞^S` can be empty.
- In `\label{main}` and `\label{corollary}` (and Section 3.3), the source writes `liminf` instead
  of `limsup` for the cumulative logarithmic ratio exponent `α_S`; the sharp lower bound holds with
  `Filter.limsup (cumLogRatio (β ∘ S)) Filter.atTop`.
- In `\label{main}`, the global infimum condition `h_S > τ_i` does not rule out early-layer
  emptiness or collapse to an isolated point when `β (S 0)` is small; `eventuallyLiminfApproxSet`
  requires no seed hypothesis, while `liminfApproxSet` is established under a frequent seed
  rectangle (and automatically under global step-wise nesting).
- To support applications where lattice covering near corners holds up to a constant factor `κ > 0`
  (such as complex Gaussian-integer approximation with `κ = 2` and missing-digit sets with `κ = 1`),
  the master lower bound is formulated for general `κ`-covering.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_13338

section MainLowerBounds

variable {ι 𝒩 : Type*} [Fintype ι] [Nonempty ι]
  {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, CompleteSpace (F i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

/-- Master tail-shift rectangle-localized Hausdorff dimension lower bound under eventual
`(β (S j))⁻¹`-separation and `κ * (β (S j))⁻¹`-covering (`κ > 0`): there exists a threshold `j₀`
such that for every `j₁ ≥ j₀` and every level-`j₁` center `p₀`, the intersection of the open
product rectangle around `p₀` with the `j₁`-shifted liminf approximation set has Hausdorff
dimension at least `liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)`. -/
theorem exists_tail_dimH_rect_inter_liminfApproxSet_ge_of_cover
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h κ : ℝ}
    (hκ : 0 < κ) (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_cov : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
      ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    ∃ j₀ : ℕ, ∀ j₁ ≥ j₀, ∀ p₀ : ∀ i, F i, (∀ i, p₀ i ∈ P i (S j₁)) →
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) ≤
        dimH ((Set.univ.pi fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ i))) ∩
          liminfApproxSet β P (fun j ↦ S (j + j₁)) τ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h := (hτ_gt i₀).trans (hτ_lt i₀)
  have hα_nn : 0 ≤ Filter.limsup (cumLogRatio (β ∘ S)) atTop :=
    limsup_cumLogRatio_nonneg hh_gt hβ_one hgrowth
  obtain ⟨h', hh'_one, hh'_lt, _, j₀, hj₀⟩ :=
    exists_tail_lower_params (fun i ↦ (hreg i).r₀_pos) hβ_one hP_cov hτ_gt hτ_lt hgrowth
  have hevt_grow : ∀ᶠ j in atTop, 1 < (β ∘ S) j ∧ h' ≤ growthRatio (β ∘ S) j :=
    hβ_one.and (hgrowth h' hh'_lt hh'_one)
  refine ⟨j₀, fun j₁ hj₁ p₀ hp₀ ↦ ?_⟩
  have hshift_eq : Filter.limsup (cumLogRatio (fun j ↦ β (S (j + j₁)))) atTop =
      Filter.limsup (cumLogRatio (β ∘ S)) atTop :=
    limsup_cumLogRatio_shift hh'_one hevt_grow j₁
  rw [← hshift_eq]
  have hmain := dimH_rect_inter_liminfApproxSet_ge_of_tail hTB hreg
    (b := fun j ↦ β (S (j + j₁))) (P' := fun i j ↦ P i (S (j + j₁))) hκ hh'_one hτ_gt
    (hshift_eq.symm ▸ hα_nn)
    (fun k ↦ (hj₀ (k + j₁) (by omega)).1)
    (fun k ↦ by
      simpa only [growthRatio_def, Function.comp_apply, Nat.add_right_comm] using
        (hj₀ (k + j₁) (by omega)).2.1)
    (fun k ↦ (hj₀ (k + j₁) (by omega)).2.2.1)
    (fun k i ↦ by simpa only [Nat.add_right_comm] using (hj₀ (k + j₁) (by omega)).2.2.2.1 i)
    (fun k i ↦ (hj₀ (k + j₁) (by omega)).2.2.2.2.1 i)
    (fun k i ↦ by simpa only [Nat.add_right_comm] using (hj₀ (k + j₁) (by omega)).2.2.2.2.2.1 i)
    (fun k i ↦ (hj₀ (k + j₁) (by omega)).2.2.2.2.2.2.1 i)
    (fun k i ↦ by simpa only [Nat.add_right_comm] using (hj₀ (k + j₁) (by omega)).2.2.2.2.2.2.2 i)
    p₀ (fun i ↦ by simpa only [zero_add] using hp₀ i)
  refine hmain.trans (dimH_mono ?_)
  rintro x ⟨hx_rect, hx_inter⟩
  refine ⟨by simpa only [zero_add] using hx_rect, mem_liminfApproxSet_iff.mpr fun k ↦
    mem_prodLayer_iff.mpr fun i ↦ ?_⟩
  simpa only [coordLayer_def] using (Set.mem_iInter.mp hx_inter k) i (Set.mem_univ i)

/-- Hausdorff dimension lower bound for all sufficiently far left shifts
`liminfApproxSet β P (fun j ↦ S (j + t)) τ` under general `κ`-covering (`κ > 0`). -/
theorem exists_tail_dimH_liminfApproxSet_shift_ge_of_cover [∀ i, Nonempty (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h κ : ℝ}
    (hκ : 0 < κ) (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_cov : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
      ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    ∃ j₀ : ℕ, ∀ t ≥ j₀,
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) ≤
        dimH (liminfApproxSet β P (fun j ↦ S (j + t)) τ) := by
  obtain ⟨j₀, hj₀⟩ := exists_tail_dimH_rect_inter_liminfApproxSet_ge_of_cover
    hTB hreg hκ hβ_one hP_cov hτ_gt hτ_lt hgrowth
  obtain ⟨j_cov, hj_cov⟩ := Filter.eventually_atTop.mp hP_cov
  refine ⟨max j₀ j_cov, fun t ht ↦ ?_⟩
  choose p₀ hp₀ using fun i ↦
    let ⟨p, hp, _⟩ := (hj_cov t ((le_max_right j₀ j_cov).trans ht) i).2 (Classical.arbitrary (F i))
    (⟨p, hp⟩ : ∃ p, p ∈ P i (S t))
  exact (hj₀ t ((le_max_left j₀ j_cov).trans ht) p₀ hp₀).trans (dimH_mono Set.inter_subset_right)

/-- Unconditional Hausdorff dimension lower bound for `eventuallyLiminfApproxSet β P S τ` on
complete, totally bounded, open-ball Ahlfors-regular spaces under eventual separation and
`κ`-covering (`κ > 0`), requiring no initial-stage seed hypothesis. -/
theorem dimH_eventuallyLiminfApproxSet_ge_of_cover [∀ i, Nonempty (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h κ : ℝ}
    (hκ : 0 < κ) (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_cov : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
      ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) ≤
      dimH (eventuallyLiminfApproxSet β P S τ) := by
  obtain ⟨j₀, hj₀⟩ := exists_tail_dimH_liminfApproxSet_shift_ge_of_cover
    hTB hreg hκ hβ_one hP_cov hτ_gt hτ_lt hgrowth
  refine (hj₀ j₀ le_rfl).trans (dimH_mono ?_)
  rw [eventuallyLiminfApproxSet_eq_iUnion_shift]
  exact Set.subset_iUnion (fun t ↦ liminfApproxSet β P (fun j ↦ S (j + t)) τ) j₀

/-- Hausdorff dimension lower bound for `liminfApproxSet β P S τ` under eventual separation,
`κ`-covering (`κ > 0`), and a frequent seed rectangle contained in all preceding layers. -/
theorem dimH_liminfApproxSet_ge_of_cover_of_seed
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h κ : ℝ}
    (hκ : 0 < κ) (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_cov : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
      ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j)
    (hseed : ∃ᶠ j₁ in atTop, ∃ p₀ : ∀ i, F i, (∀ i, p₀ i ∈ P i (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) τ) :
    ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) ≤
      dimH (liminfApproxSet β P S τ) := by
  obtain ⟨j₀, hj₀⟩ := exists_tail_dimH_rect_inter_liminfApproxSet_ge_of_cover
    hTB hreg hκ hβ_one hP_cov hτ_gt hτ_lt hgrowth
  obtain ⟨j₁, hj₁, p₀, hp₀, hrect⟩ := Filter.frequently_atTop.mp hseed j₀
  refine (hj₀ j₁ hj₁ p₀ hp₀).trans (dimH_mono fun x ⟨hx_rect, hx_tail⟩ ↦ ?_)
  rw [mem_liminfApproxSet_iff] at hx_tail ⊢
  intro j
  by_cases hj : j < j₁
  · exact (Set.mem_iInter₂.mp (hrect hx_rect)) j (Finset.mem_range.mpr hj)
  · simpa [Nat.sub_add_cancel (not_lt.mp hj)] using hx_tail (j - j₁)

/-- Step-wise nesting `κ * (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)`
together with global `κ`-covering produces a seed rectangle at every level `j₁ : ℕ`. -/
theorem forall_seed_of_nested_step {ι' 𝒩' : Type*} {F' : ι' → Type*}
    [∀ i, PseudoMetricSpace (F' i)] [∀ i, Nonempty (F' i)]
    {β : 𝒩' → ℝ} {P : ∀ i, 𝒩' → Set (F' i)} {S : ℕ → 𝒩'} {τ : ι' → ℝ} {κ : ℝ}
    (hP_cov : ∀ j i, ∀ x : F' i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hnested : ∀ j i, κ * (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)) :
    ∀ j₁ : ℕ, ∃ p₀ : ∀ i, F' i, (∀ i, p₀ i ∈ P i (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) τ := by
  intro j₁
  induction j₁ with
  | zero =>
    choose p₀ hp₀ using fun i ↦
      let ⟨p, hp, _⟩ := hP_cov 0 i (Classical.arbitrary (F' i)); (⟨p, hp⟩ : ∃ p, p ∈ P i (S 0))
    exact ⟨p₀, hp₀, by simp⟩
  | succ j₁ ih =>
    obtain ⟨p, hpP, hpre⟩ := ih
    choose p' hp'P hp'dist using fun i ↦ hP_cov (j₁ + 1) i (p i)
    refine ⟨p', hp'P, fun x hx ↦ Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    have hx_prev : x ∈ Set.univ.pi fun i ↦ Metric.ball (p i) ((β (S j₁)) ^ (-τ i)) := fun i _ ↦
      Metric.mem_ball.mpr (by
        linarith [dist_triangle (x i) (p' i) (p i), Metric.mem_ball.mp (hx i (Set.mem_univ i)),
          hp'dist i, hnested j₁ i])
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
    · exact (Set.mem_iInter₂.mp (hpre hx_prev)) j (Finset.mem_range.mpr hlt)
    · exact mem_prodLayer_iff.mpr fun i ↦
        mem_coordLayer_iff.mpr ⟨p i, hpP i, Metric.mem_ball.mp (hx_prev i (Set.mem_univ i))⟩

/-- Hausdorff dimension lower bound for `eventuallyLiminfApproxSet β P S τ` under eventual weak
maximal separation (`IsWeakMaximalSeparatedSet`). -/
theorem dimH_eventuallyLiminfApproxSet_ge_of_isWeakMaximal [∀ i, Nonempty (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_weak : ∀ᶠ j in atTop, ∀ i, IsWeakMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) ≤
      dimH (eventuallyLiminfApproxSet β P S τ) :=
  dimH_eventuallyLiminfApproxSet_ge_of_cover hTB hreg (κ := 1) zero_lt_one hβ_one
    (hP_weak.mono fun _ hj i ↦
      ⟨(hj i).1, fun x ↦ let ⟨p, hp, hd⟩ := (hj i).2 x; ⟨p, hp, by simpa only [one_mul] using hd⟩⟩)
    hτ_gt hτ_lt hgrowth

/-- Hausdorff dimension lower bound for `eventuallyLiminfApproxSet β P S τ` under eventual maximal
separation (`IsMaximalSeparatedSet`). -/
theorem dimH_eventuallyLiminfApproxSet_ge [∀ i, Nonempty (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_max : ∀ᶠ j in atTop, ∀ i, IsMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) ≤
      dimH (eventuallyLiminfApproxSet β P S τ) :=
  dimH_eventuallyLiminfApproxSet_ge_of_isWeakMaximal hTB hreg hβ_one
    (hP_max.mono fun _ hj i ↦ (hj i).isWeakMaximalSeparatedSet) hτ_gt hτ_lt hgrowth

/-- Hausdorff dimension lower bound for `liminfApproxSet β P S τ` under eventual weak maximal
separation (`IsWeakMaximalSeparatedSet`) and a frequent seed rectangle. -/
theorem dimH_liminfApproxSet_ge_of_isWeakMaximal_of_seed
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_weak : ∀ᶠ j in atTop, ∀ i, IsWeakMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j)
    (hseed : ∃ᶠ j₁ in atTop, ∃ p₀ : ∀ i, F i, (∀ i, p₀ i ∈ P i (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) τ) :
    ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) ≤
      dimH (liminfApproxSet β P S τ) :=
  dimH_liminfApproxSet_ge_of_cover_of_seed hTB hreg (κ := 1) zero_lt_one hβ_one
    (hP_weak.mono fun _ hj i ↦
      ⟨(hj i).1, fun x ↦ let ⟨p, hp, hd⟩ := (hj i).2 x; ⟨p, hp, by simpa only [one_mul] using hd⟩⟩)
    hτ_gt hτ_lt hgrowth hseed

/-- Hausdorff dimension lower bound for `liminfApproxSet β P S τ` under eventual maximal separation
(`IsMaximalSeparatedSet`) and a frequent seed rectangle. -/
theorem dimH_liminfApproxSet_ge_of_seed
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_max : ∀ᶠ j in atTop, ∀ i, IsMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j)
    (hseed : ∃ᶠ j₁ in atTop, ∃ p₀ : ∀ i, F i, (∀ i, p₀ i ∈ P i (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) τ) :
    ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) ≤
      dimH (liminfApproxSet β P S τ) :=
  dimH_liminfApproxSet_ge_of_isWeakMaximal_of_seed hTB hreg hβ_one
    (hP_max.mono fun _ hj i ↦ (hj i).isWeakMaximalSeparatedSet) hτ_gt hτ_lt hgrowth hseed

/-- Convenience Hausdorff dimension lower bound for `liminfApproxSet β P S τ` when `1 < β (S 0)`,
global maximal separation, uniform growth ratio `h ≤ growthRatio (β ∘ S) j`, and step-wise nesting
`(β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)` hold for all `j : ℕ`. -/
theorem dimH_liminfApproxSet_ge_of_forall_nested [∀ i, Nonempty (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_pos : ∀ j, 0 < β (S j)) (hβ₀ : 1 < β (S 0))
    (hP_max : ∀ j i, IsMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    (hnested : ∀ j i, (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)) :
    ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) ≤
      dimH (liminfApproxSet β P S τ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h := (hτ_gt i₀).trans (hτ_lt i₀)
  have hβ_one : ∀ᶠ j in atTop, 1 < β (S j) :=
    Filter.Eventually.of_forall fun j ↦
      (pow_mul_log_le_log_of_growthRatio_ge hh_gt hβ₀ (fun m _ ↦ hβ_pos m)
        (fun m _ ↦ hgrowth m) (Nat.zero_le j)).1
  have hseed := Filter.Frequently.of_forall (f := atTop) (forall_seed_of_nested_step (κ := 1)
    (fun j i x ↦ let ⟨p, hp, hd⟩ := (hP_max j i).2 x; ⟨p, hp, by simpa only [one_mul] using hd.le⟩)
    (fun j i ↦ by simpa only [one_mul] using hnested j i))
  exact dimH_liminfApproxSet_ge_of_seed hTB hreg hβ_one (Filter.Eventually.of_forall hP_max)
    hτ_gt hτ_lt (fun h' hh' _ ↦ Filter.Eventually.of_forall fun j ↦ hh'.le.trans (hgrowth j)) hseed

end MainLowerBounds


end Papers.arxiv_2309_13338
