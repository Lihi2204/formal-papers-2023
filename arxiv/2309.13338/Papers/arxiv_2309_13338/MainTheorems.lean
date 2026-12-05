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

public import Papers.arxiv_2309_13338.LowerBound
public import Papers.arxiv_2309_13338.UpperBound

/-!
# Exact Hausdorff Dimension Formulas for Abstract-Rational Liminf Approximation Sets

Combines the Hausdorff dimension upper and lower bounds to establish exact Hausdorff dimension
equalities for weighted liminf approximation sets `liminfApproxSet` and eventually-liminf
approximation sets `eventuallyLiminfApproxSet` on finite products of complete, totally bounded,
open-ball Ahlfors-regular metric spaces.

## Main declarations

- **Asymptotic growth-ratio and seed-rectangle bridges**:
  `Papers.arxiv_2309_13338.isBoundedUnder_ge_growthRatio`,
  `Papers.arxiv_2309_13338.eventually_le_growthRatio_of_le_liminf`,
  `Papers.arxiv_2309_13338.eventually_le_growthRatio_of_tendsto`,
  `Papers.arxiv_2309_13338.limsup_cumLogRatio_eq_of_tendsto_growthRatio`,
  `Papers.arxiv_2309_13338.strictMono_of_forall_growthRatio_ge`,
  `Papers.arxiv_2309_13338.forall_seed_of_common_center`,
  `Papers.arxiv_2309_13338.frequently_seed_of_common_center`.
- **Eventually-liminf Hausdorff dimension equalities (unconditional on initial layers)**:
  `Papers.arxiv_2309_13338.exists_tail_dimH_liminfApproxSet_shift_eq_of_cover`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_cover`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_isWeakMaximal`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_isWeakAbstractRationalSystem`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_isAbstractRationalSystem`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_cover_of_le_liminf`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_le_liminf`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_rationalSystem_of_le_liminf`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_cover_of_tendsto_growthRatio`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_tendsto_growthRatio`,
  `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_eq_of_rationalSystem_of_tendsto`.
- **Liminf Hausdorff dimension equalities (under seed, common-center, or step-wise nesting)**:
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_cover_of_seed`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_isWeakMaximal_of_seed`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_seed`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_isWeakAbstractRationalSystem_of_seed`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_isAbstractRationalSystem_of_seed`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_cover_of_common_center`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_isAbstractRationalSystem_of_common_center`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_cover_of_forall_nested`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_isWeakMaximal_of_forall_nested`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_forall_nested`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_weakRationalSystem_of_forall_nested`,
  `Papers.arxiv_2309_13338.dimH_liminfApproxSet_eq_of_isAbstractRationalSystem_of_forall_nested`.

## Source correspondence

- `liminf_approximation.tex`: Section 1.3, Section 3, Section 1 / Section 3.5
  (`\label{interesting?}`, `\label{difference_interesting}` convergent growth-ratio specialization).

## Formalization Notes

- In `\label{main}` and `\label{corollary}`, the source omits `CompleteSpace (F i)` on the ambient
  metric factors and writes `liminf` instead of `limsup` for the cumulative logarithmic ratio
  exponent `α_S`; the sharp Hausdorff dimension formula holds on complete spaces with
  `Filter.limsup (cumLogRatio (β ∘ S)) Filter.atTop`.
- In `\label{main}`, the global infimum condition `h_S > τ_i` alone does not prevent early-layer
  emptiness or collapse when `β (S 0)` is small (and requires `1 < β (S 0)` so that
  `0 < Real.log (β (S 0))`); `eventuallyLiminfApproxSet` holds unconditionally on initial layers,
  while `liminfApproxSet` is established under a frequent seed rectangle, a common level center, or
  global step-wise nesting.
- General `κ`-covering (`κ > 0`) and `IsWeakMaximalSeparatedSet` (`IsWeakAbstractRationalSystem`)
  variants are provided alongside `IsMaximalSeparatedSet` (`IsAbstractRationalSystem`) so downstream
  applications with boundary or corner slack (`κ = 1` or `κ = 2`) apply directly.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_13338

/-! ### Asymptotic Growth-Ratio and Seed-Rectangle Bridges -/

section GrowthBridges

/-- Whenever `1 < b j` holds eventually, `growthRatio b` is eventually nonnegative and hence bounded
below along `Filter.atTop`. -/
theorem isBoundedUnder_ge_growthRatio {b : ℕ → ℝ} (hb : ∀ᶠ j in atTop, 1 < b j) :
    Filter.IsBoundedUnder (· ≥ ·) atTop (growthRatio b) := by
  refine ⟨0, Filter.eventually_map.mpr ?_⟩
  filter_upwards [hb, (tendsto_add_atTop_nat 1).eventually hb] with j hj₁ hj₂
  rw [growthRatio_def]
  exact div_nonneg (Real.log_pos hj₂).le (Real.log_pos hj₁).le

/-- Any strict minorant `h' < h` of `h ≤ Filter.liminf (growthRatio b) atTop` eventually bounds
`growthRatio b j` from below when `growthRatio b` is bounded below along `Filter.atTop`. -/
theorem eventually_le_growthRatio_of_le_liminf {b : ℕ → ℝ} {h : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop (growthRatio b))
    (hlim : h ≤ Filter.liminf (growthRatio b) atTop)
    {h' : ℝ} (hh' : h' < h) :
    ∀ᶠ j in atTop, h' ≤ growthRatio b j :=
  (Filter.eventually_lt_of_lt_liminf (hh'.trans_le hlim) hbdd).mono fun _ hj ↦ hj.le

/-- If `growthRatio b` tends to `k` along `Filter.atTop`, then every strict minorant `h' < k`
eventually bounds `growthRatio b j` from below. -/
theorem eventually_le_growthRatio_of_tendsto {b : ℕ → ℝ} {k : ℝ}
    (htend : Filter.Tendsto (growthRatio b) atTop (𝓝 k))
    {h' : ℝ} (hh' : h' < k) :
    ∀ᶠ j in atTop, h' ≤ growthRatio b j :=
  ((tendsto_order.mp htend).1 h' hh').mono fun _ hj ↦ hj.le

/-- When `1 < k`, eventually `1 < b j`, and `growthRatio b` converges to `k`, the cumulative
logarithmic ratio exponent `Filter.limsup (cumLogRatio b) atTop` equals `1 / (k - 1)`. -/
theorem limsup_cumLogRatio_eq_of_tendsto_growthRatio {b : ℕ → ℝ} {k : ℝ}
    (hk : 1 < k) (hb : ∀ᶠ j in atTop, 1 < b j)
    (htend : Filter.Tendsto (growthRatio b) atTop (𝓝 k)) :
    Filter.limsup (cumLogRatio b) atTop = 1 / (k - 1) :=
  (tendsto_cumLogRatio_of_tendsto_growthRatio hk hb htend).limsup_eq

/-- A positive sequence `b : ℕ → ℝ` with `1 < b 0` and uniform logarithmic growth ratio
`h ≤ growthRatio b j` (`1 < h`) is strictly increasing. -/
theorem strictMono_of_forall_growthRatio_ge {b : ℕ → ℝ} {h : ℝ}
    (hb_pos : ∀ j, 0 < b j) (hb₀ : 1 < b 0) (hh : 1 < h)
    (hgrow : ∀ j, h ≤ growthRatio b j) :
    StrictMono b := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hbj : 1 < b j :=
    (pow_mul_log_le_log_of_growthRatio_ge hh hb₀ (fun m _ ↦ hb_pos m)
      (fun m _ ↦ hgrow m) (Nat.zero_le j)).1
  have hlogj : 0 < Real.log (b j) := Real.log_pos hbj
  have hstep : h * Real.log (b j) ≤ Real.log (b (j + 1)) := by
    have hg := hgrow j
    rwa [growthRatio_def, le_div_iff₀ hlogj] at hg
  exact (Real.log_lt_log_iff (hb_pos j) (hb_pos (j + 1))).mp (by nlinarith)

end GrowthBridges

section SeedBridges

variable {ι 𝒩 : Type*} {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)]

/-- A common center `p₀` belonging to `P i (S j)` at every level `j`, under positive monotone
weights `β ∘ S` and nonnegative exponents `τ i`, yields a seed rectangle contained in all preceding
product layers at every level `j₁ : ℕ`. -/
theorem forall_seed_of_common_center
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ}
    {p₀ : ∀ i, F i} (hp₀ : ∀ j i, p₀ i ∈ P i (S j))
    (hβ_pos : ∀ j, 0 < β (S j)) (hmono : Monotone (β ∘ S)) (hτ_nn : ∀ i, 0 ≤ τ i) :
    ∀ j₁ : ℕ, ∃ p : ∀ i, F i, (∀ i, p i ∈ P i (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p i) ((β (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) τ := by
  intro j₁
  refine ⟨p₀, hp₀ j₁, fun x hx ↦ Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
  have hj_le : j ≤ j₁ := (Finset.mem_range.mp hj).le
  refine mem_prodLayer_iff.mpr fun i ↦ mem_coordLayer_iff.mpr ⟨p₀ i, hp₀ j i, ?_⟩
  have hx_i : dist (x i) (p₀ i) < (β (S j₁)) ^ (-τ i) :=
    Metric.mem_ball.mp (hx i (Set.mem_univ i))
  have hrad_le : (β (S j₁)) ^ (-τ i) ≤ (β (S j)) ^ (-τ i) := by
    rw [Real.rpow_neg (hβ_pos j₁).le, Real.rpow_neg (hβ_pos j).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (hβ_pos j) (τ i))
      (Real.rpow_le_rpow (hβ_pos j).le (hmono hj_le) (hτ_nn i))
  exact hx_i.trans_le hrad_le

/-- A common center `p₀` belonging to `P i (S j)` at every level `j`, under positive monotone
weights `β ∘ S` and nonnegative exponents `τ i`, frequently yields a seed rectangle contained in all
preceding product layers. -/
theorem frequently_seed_of_common_center
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ}
    {p₀ : ∀ i, F i} (hp₀ : ∀ j i, p₀ i ∈ P i (S j))
    (hβ_pos : ∀ j, 0 < β (S j)) (hmono : Monotone (β ∘ S)) (hτ_nn : ∀ i, 0 ≤ τ i) :
    ∃ᶠ j₁ in atTop, ∃ p : ∀ i, F i, (∀ i, p i ∈ P i (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p i) ((β (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) τ :=
  Filter.Frequently.of_forall (forall_seed_of_common_center hp₀ hβ_pos hmono hτ_nn)

end SeedBridges

/-! ### Internal Upper-Bound Tail-Shift Helper -/

section InternalUpperShift

private lemma dimH_liminfApproxSet_shift_le_of_eventually_one
    {ι 𝒩 : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_sep : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j)
    (t : ℕ) :
    dimH (liminfApproxSet β P (fun j ↦ S (j + t)) τ) ≤
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hβ_one
  set t' : ℕ := max t N
  have hmono :
      liminfApproxSet β P (fun j ↦ S (j + t)) τ ⊆ liminfApproxSet β P (fun j ↦ S (j + t')) τ :=
    liminfApproxSet_shift_mono β P S τ (le_max_left t N)
  have hβ'_one : ∀ j : ℕ, 1 < β (S (j + t')) := fun j ↦
    hN (j + t') ((le_max_right t N).trans (Nat.le_add_left t' j))
  have hβ'_pos : ∀ j : ℕ, 0 < β (S (j + t')) := fun j ↦ zero_lt_one.trans (hβ'_one j)
  have hP'_sep : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S (j + t')))⁻¹ (P i (S (j + t'))) :=
    (tendsto_add_atTop_nat t').eventually hP_sep
  have hgrowth' :
      ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ fun m ↦ S (m + t')) j :=
    fun h' hh'₁ hh'₂ ↦ ((tendsto_add_atTop_nat t').eventually (hgrowth h' hh'₁ hh'₂)).mono
      fun j hj ↦ by
        simpa only [growthRatio_def, Function.comp_apply, Nat.add_right_comm] using hj
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h := (hτ_gt i₀).trans (hτ_lt i₀)
  have hh₁_gt : 1 < (1 + h) / 2 := by linarith
  have hh₁_lt : (1 + h) / 2 < h := by linarith
  have hshift_eq :
      Filter.limsup (cumLogRatio (β ∘ fun j ↦ S (j + t'))) atTop =
        Filter.limsup (cumLogRatio (β ∘ S)) atTop :=
    limsup_cumLogRatio_shift (b := β ∘ S) hh₁_gt
      (hβ_one.and (hgrowth ((1 + h) / 2) hh₁_lt hh₁_gt)) t'
  refine (dimH_mono hmono).trans ?_
  exact (dimH_liminfApproxSet_le hTB hreg hβ'_pos (Filter.Eventually.of_forall hβ'_one)
    hP'_sep hτ_gt hτ_lt hgrowth').trans_eq (by rw [hshift_eq])

private lemma dimH_eventuallyLiminfApproxSet_le_of_eventually_one
    {ι 𝒩 : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_sep : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    dimH (eventuallyLiminfApproxSet β P S τ) ≤
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  rw [eventuallyLiminfApproxSet_eq_iUnion_shift, dimH_iUnion]
  exact iSup_le fun t ↦
    dimH_liminfApproxSet_shift_le_of_eventually_one hTB hreg hβ_one hP_sep hτ_gt hτ_lt hgrowth t

end InternalUpperShift

/-! ### Exact Hausdorff Dimension for Eventually-Liminf Approximation Sets -/

section EventuallyLiminfMainTheorems

variable {ι 𝒩 : Type*} [Fintype ι] [Nonempty ι]
  {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, CompleteSpace (F i)] [∀ i, Nonempty (F i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

/-- Exact Hausdorff dimension stabilization for all sufficiently far left shifts
`liminfApproxSet β P (fun j ↦ S (j + t)) τ` under eventual `(β (S j))⁻¹`-separation and
`κ * (β (S j))⁻¹`-covering (`κ > 0`). -/
theorem exists_tail_dimH_liminfApproxSet_shift_eq_of_cover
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
      dimH (liminfApproxSet β P (fun j ↦ S (j + t)) τ) =
        ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨j₀, hj₀⟩ := exists_tail_dimH_liminfApproxSet_shift_ge_of_cover
    hTB hreg hκ hβ_one hP_cov hτ_gt hτ_lt hgrowth
  refine ⟨j₀, fun t ht ↦ le_antisymm ?_ (hj₀ t ht)⟩
  exact dimH_liminfApproxSet_shift_le_of_eventually_one hTB hreg hβ_one
    (hP_cov.mono fun _ hj i ↦ (hj i).1) hτ_gt hτ_lt hgrowth t

/-- Exact Hausdorff dimension of `eventuallyLiminfApproxSet β P S τ` on a finite product of
nonempty, complete, totally bounded, open-ball Ahlfors-regular metric spaces under eventual
`(β (S j))⁻¹`-separation and `κ * (β (S j))⁻¹`-covering (`κ > 0`). -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_cover
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h κ : ℝ}
    (hκ : 0 < κ) (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_cov : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
      ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  le_antisymm
    (dimH_eventuallyLiminfApproxSet_le_of_eventually_one hTB hreg hβ_one
      (hP_cov.mono fun _ hj i ↦ (hj i).1) hτ_gt hτ_lt hgrowth)
    (dimH_eventuallyLiminfApproxSet_ge_of_cover hTB hreg hκ hβ_one hP_cov hτ_gt hτ_lt hgrowth)

/-- Exact Hausdorff dimension of `eventuallyLiminfApproxSet β P S τ` under eventual weak maximal
separation (`IsWeakMaximalSeparatedSet`). -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_isWeakMaximal
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_weak : ∀ᶠ j in atTop, ∀ i, IsWeakMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_eventuallyLiminfApproxSet_eq_of_cover hTB hreg (κ := 1) zero_lt_one hβ_one
    (hP_weak.mono fun _ hj i ↦
      ⟨(hj i).isSeparatedBy,
        fun x ↦ let ⟨p, hp, hd⟩ := (hj i).2 x; ⟨p, hp, by simpa only [one_mul] using hd⟩⟩)
    hτ_gt hτ_lt hgrowth

/-- Exact Hausdorff dimension of `eventuallyLiminfApproxSet β P S τ` under eventual maximal
separation (`IsMaximalSeparatedSet`). -/
theorem dimH_eventuallyLiminfApproxSet_eq
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_max : ∀ᶠ j in atTop, ∀ i, IsMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_eventuallyLiminfApproxSet_eq_of_isWeakMaximal hTB hreg hβ_one
    (hP_max.mono fun _ hj i ↦ (hj i).isWeakMaximalSeparatedSet) hτ_gt hτ_lt hgrowth

/-- Exact Hausdorff dimension of `eventuallyLiminfApproxSet β P S τ` for a family of weak abstract
rational systems (`IsWeakAbstractRationalSystem`). -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_isWeakAbstractRationalSystem
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hsys : ∀ i, IsWeakAbstractRationalSystem β (P i))
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_eventuallyLiminfApproxSet_eq_of_isWeakMaximal hTB hreg hβ_one
    (Filter.Eventually.of_forall fun j i ↦ (hsys i).isWeakMaximalSeparatedSet (S j))
    hτ_gt hτ_lt hgrowth

/-- Exact Hausdorff dimension of `eventuallyLiminfApproxSet β P S τ` for a family of abstract
rational systems (`IsAbstractRationalSystem`). -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_isAbstractRationalSystem
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hsys : ∀ i, IsAbstractRationalSystem β (P i))
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_eventuallyLiminfApproxSet_eq hTB hreg hβ_one
    (Filter.Eventually.of_forall fun j i ↦ (hsys i).isMaximalSeparatedSet (S j))
    hτ_gt hτ_lt hgrowth

/-- Exact Hausdorff dimension of `eventuallyLiminfApproxSet β P S τ` under `κ`-covering (`κ > 0`)
and a lower bound `h ≤ Filter.liminf (growthRatio (β ∘ S)) atTop`. -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_cover_of_le_liminf
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h κ : ℝ}
    (hκ : 0 < κ) (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_cov : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
      ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hlim : h ≤ Filter.liminf (growthRatio (β ∘ S)) atTop) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_eventuallyLiminfApproxSet_eq_of_cover hTB hreg hκ hβ_one hP_cov hτ_gt hτ_lt
    fun _ hh' _ ↦
      eventually_le_growthRatio_of_le_liminf (isBoundedUnder_ge_growthRatio hβ_one) hlim hh'

/-- Exact Hausdorff dimension of `eventuallyLiminfApproxSet β P S τ` under eventual maximal
separation and a lower bound `h ≤ Filter.liminf (growthRatio (β ∘ S)) atTop`. -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_le_liminf
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_max : ∀ᶠ j in atTop, ∀ i, IsMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hlim : h ≤ Filter.liminf (growthRatio (β ∘ S)) atTop) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_eventuallyLiminfApproxSet_eq hTB hreg hβ_one hP_max hτ_gt hτ_lt
    fun _ hh' _ ↦
      eventually_le_growthRatio_of_le_liminf (isBoundedUnder_ge_growthRatio hβ_one) hlim hh'

/-- Exact Hausdorff dimension of `eventuallyLiminfApproxSet β P S τ` for abstract rational systems
under a lower bound `h ≤ Filter.liminf (growthRatio (β ∘ S)) atTop`. -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_rationalSystem_of_le_liminf
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hsys : ∀ i, IsAbstractRationalSystem β (P i))
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hlim : h ≤ Filter.liminf (growthRatio (β ∘ S)) atTop) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_eventuallyLiminfApproxSet_eq_of_le_liminf hTB hreg hβ_one
    (Filter.Eventually.of_forall fun j i ↦ (hsys i).isMaximalSeparatedSet (S j))
    hτ_gt hτ_lt hlim

/-- Exact Hausdorff dimension `ENNReal.ofReal (liminfDimFormula δ τ (1 / (k - 1)))` of
`eventuallyLiminfApproxSet β P S τ` under `κ`-covering (`κ > 0`) when `growthRatio (β ∘ S)`
converges to `k`. -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_cover_of_tendsto_growthRatio
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {k κ : ℝ}
    (hκ : 0 < κ) (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_cov : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
      ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < k)
    (htend : Filter.Tendsto (growthRatio (β ∘ S)) atTop (𝓝 k)) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (1 / (k - 1))) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hk : 1 < k := (hτ_gt i₀).trans (hτ_lt i₀)
  rw [← limsup_cumLogRatio_eq_of_tendsto_growthRatio hk hβ_one htend]
  exact dimH_eventuallyLiminfApproxSet_eq_of_cover hTB hreg hκ hβ_one hP_cov hτ_gt hτ_lt
    fun _ hh' _ ↦ eventually_le_growthRatio_of_tendsto htend hh'

/-- Exact Hausdorff dimension `ENNReal.ofReal (liminfDimFormula δ τ (1 / (k - 1)))` of
`eventuallyLiminfApproxSet β P S τ` under eventual maximal separation when `growthRatio (β ∘ S)`
converges to `k`. -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_tendsto_growthRatio
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {k : ℝ}
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_max : ∀ᶠ j in atTop, ∀ i, IsMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < k)
    (htend : Filter.Tendsto (growthRatio (β ∘ S)) atTop (𝓝 k)) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (1 / (k - 1))) :=
  dimH_eventuallyLiminfApproxSet_eq_of_cover_of_tendsto_growthRatio hTB hreg (κ := 1) zero_lt_one
    hβ_one
    (hP_max.mono fun _ hj i ↦
      ⟨(hj i).isSeparatedBy,
        fun x ↦ let ⟨p, hp, hd⟩ := (hj i).2 x; ⟨p, hp, by simpa only [one_mul] using hd.le⟩⟩)
    hτ_gt hτ_lt htend

/-- Exact Hausdorff dimension `ENNReal.ofReal (liminfDimFormula δ τ (1 / (k - 1)))` of
`eventuallyLiminfApproxSet β P S τ` for abstract rational systems when `growthRatio (β ∘ S)`
converges to `k`. -/
theorem dimH_eventuallyLiminfApproxSet_eq_of_rationalSystem_of_tendsto
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {k : ℝ}
    (hsys : ∀ i, IsAbstractRationalSystem β (P i))
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < k)
    (htend : Filter.Tendsto (growthRatio (β ∘ S)) atTop (𝓝 k)) :
    dimH (eventuallyLiminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (1 / (k - 1))) :=
  dimH_eventuallyLiminfApproxSet_eq_of_tendsto_growthRatio hTB hreg hβ_one
    (Filter.Eventually.of_forall fun j i ↦ (hsys i).isMaximalSeparatedSet (S j))
    hτ_gt hτ_lt htend

end EventuallyLiminfMainTheorems

/-! ### Exact Hausdorff Dimension for Liminf Approximation Sets -/

section LiminfSeedMainTheorems

variable {ι 𝒩 : Type*} [Fintype ι] [Nonempty ι]
  {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, CompleteSpace (F i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` under eventual `(β (S j))⁻¹`-separation,
`κ * (β (S j))⁻¹`-covering (`κ > 0`), and a frequent seed rectangle contained in all preceding
product layers. -/
theorem dimH_liminfApproxSet_eq_of_cover_of_seed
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
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  refine le_antisymm ?_
    (dimH_liminfApproxSet_ge_of_cover_of_seed hTB hreg hκ hβ_one hP_cov hτ_gt hτ_lt hgrowth hseed)
  simpa only [add_zero] using
    dimH_liminfApproxSet_shift_le_of_eventually_one hTB hreg hβ_one
      (hP_cov.mono fun _ hj i ↦ (hj i).1) hτ_gt hτ_lt hgrowth 0

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` under eventual weak maximal separation
(`IsWeakMaximalSeparatedSet`) and a frequent seed rectangle. -/
theorem dimH_liminfApproxSet_eq_of_isWeakMaximal_of_seed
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
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_liminfApproxSet_eq_of_cover_of_seed hTB hreg (κ := 1) zero_lt_one hβ_one
    (hP_weak.mono fun _ hj i ↦
      ⟨(hj i).isSeparatedBy,
        fun x ↦ let ⟨p, hp, hd⟩ := (hj i).2 x; ⟨p, hp, by simpa only [one_mul] using hd⟩⟩)
    hτ_gt hτ_lt hgrowth hseed

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` under eventual maximal separation
(`IsMaximalSeparatedSet`) and a frequent seed rectangle. -/
theorem dimH_liminfApproxSet_eq_of_seed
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
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_liminfApproxSet_eq_of_isWeakMaximal_of_seed hTB hreg hβ_one
    (hP_max.mono fun _ hj i ↦ (hj i).isWeakMaximalSeparatedSet) hτ_gt hτ_lt hgrowth hseed

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` for weak abstract rational systems
(`IsWeakAbstractRationalSystem`) under `1 < β (S 0)`, uniform growth ratio
`h ≤ growthRatio (β ∘ S) j`, and a frequent seed rectangle. -/
theorem dimH_liminfApproxSet_eq_of_isWeakAbstractRationalSystem_of_seed
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hsys : ∀ i, IsWeakAbstractRationalSystem β (P i))
    (hβ₀ : 1 < β (S 0))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    (hseed : ∃ᶠ j₁ in atTop, ∃ p₀ : ∀ i, F i, (∀ i, p₀ i ∈ P i (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) τ) :
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h := (hτ_gt i₀).trans (hτ_lt i₀)
  have hβ_one : ∀ᶠ j in atTop, 1 < β (S j) :=
    Filter.Eventually.of_forall fun j ↦
      (pow_mul_log_le_log_of_growthRatio_ge hh_gt hβ₀ (fun m _ ↦ (hsys i₀).beta_pos (S m))
        (fun m _ ↦ hgrowth m) (Nat.zero_le j)).1
  exact dimH_liminfApproxSet_eq_of_isWeakMaximal_of_seed hTB hreg hβ_one
    (Filter.Eventually.of_forall fun j i ↦ (hsys i).isWeakMaximalSeparatedSet (S j))
    hτ_gt hτ_lt (fun _ hh' _ ↦ Filter.Eventually.of_forall fun j ↦ hh'.le.trans (hgrowth j)) hseed

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` for abstract rational systems
(`IsAbstractRationalSystem`) under `1 < β (S 0)`, uniform growth ratio `h ≤ growthRatio (β ∘ S) j`,
and a frequent seed rectangle. -/
theorem dimH_liminfApproxSet_eq_of_isAbstractRationalSystem_of_seed
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hsys : ∀ i, IsAbstractRationalSystem β (P i))
    (hβ₀ : 1 < β (S 0))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    (hseed : ∃ᶠ j₁ in atTop, ∃ p₀ : ∀ i, F i, (∀ i, p₀ i ∈ P i (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) τ) :
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_liminfApproxSet_eq_of_isWeakAbstractRationalSystem_of_seed hTB hreg
    (fun i ↦ (hsys i).isWeakAbstractRationalSystem) hβ₀ hτ_gt hτ_lt hgrowth hseed

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` under global `(β (S j))⁻¹`-separation
and `κ * (β (S j))⁻¹`-covering (`κ > 0`), `1 < β (S 0)`, uniform growth ratio
`h ≤ growthRatio (β ∘ S) j`, and a common level center `p₀` belonging to `P i (S j)` for all `j`. -/
theorem dimH_liminfApproxSet_eq_of_cover_of_common_center
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h κ : ℝ}
    (hκ : 0 < κ) (hβ_pos : ∀ j, 0 < β (S j)) (hβ₀ : 1 < β (S 0))
    (hP_cov : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
      ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    {p₀ : ∀ i, F i} (hp₀ : ∀ j i, p₀ i ∈ P i (S j)) :
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h := (hτ_gt i₀).trans (hτ_lt i₀)
  have hβ_one : ∀ᶠ j in atTop, 1 < β (S j) :=
    Filter.Eventually.of_forall fun j ↦
      (pow_mul_log_le_log_of_growthRatio_ge hh_gt hβ₀ (fun m _ ↦ hβ_pos m)
        (fun m _ ↦ hgrowth m) (Nat.zero_le j)).1
  have hmono : Monotone (β ∘ S) :=
    (strictMono_of_forall_growthRatio_ge hβ_pos hβ₀ hh_gt hgrowth).monotone
  exact dimH_liminfApproxSet_eq_of_cover_of_seed hTB hreg hκ hβ_one hP_cov hτ_gt hτ_lt
    (fun _ hh' _ ↦ Filter.Eventually.of_forall fun j ↦ hh'.le.trans (hgrowth j))
    (frequently_seed_of_common_center hp₀ hβ_pos hmono fun i ↦ (zero_lt_one.trans (hτ_gt i)).le)

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` for abstract rational systems under
`1 < β (S 0)`, uniform growth ratio `h ≤ growthRatio (β ∘ S) j`, and a common level center `p₀`
belonging to `P i (S j)` for all `j`. -/
theorem dimH_liminfApproxSet_eq_of_isAbstractRationalSystem_of_common_center
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hsys : ∀ i, IsAbstractRationalSystem β (P i))
    (hβ₀ : 1 < β (S 0))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    {p₀ : ∀ i, F i} (hp₀ : ∀ j i, p₀ i ∈ P i (S j)) :
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact dimH_liminfApproxSet_eq_of_cover_of_common_center hTB hreg (κ := 1) zero_lt_one
    (fun j ↦ (hsys i₀).beta_pos (S j)) hβ₀
    (Filter.Eventually.of_forall fun j i ↦
      ⟨(hsys i).isSeparatedBy (S j),
        fun x ↦ let ⟨p, hp, hd⟩ := ((hsys i).isMaximalSeparatedSet (S j)).2 x
          ⟨p, hp, by simpa only [one_mul] using hd.le⟩⟩)
    hτ_gt hτ_lt hgrowth hp₀

end LiminfSeedMainTheorems

section LiminfNestedMainTheorems

variable {ι 𝒩 : Type*} [Fintype ι] [Nonempty ι]
  {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, CompleteSpace (F i)] [∀ i, Nonempty (F i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` under global `(β (S j))⁻¹`-separation
and `κ * (β (S j))⁻¹`-covering (`κ > 0`), `1 < β (S 0)`, uniform growth ratio
`h ≤ growthRatio (β ∘ S) j`, and step-wise nesting
`κ * (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)`. -/
theorem dimH_liminfApproxSet_eq_of_cover_of_forall_nested
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h κ : ℝ}
    (hκ : 0 < κ) (hβ_pos : ∀ j, 0 < β (S j)) (hβ₀ : 1 < β (S 0))
    (hP_cov : ∀ j i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)) ∧
      ∀ x : F i, ∃ p ∈ P i (S j), dist p x ≤ κ * (β (S j))⁻¹)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    (hnested : ∀ j i, κ * (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)) :
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h := (hτ_gt i₀).trans (hτ_lt i₀)
  have hβ_one : ∀ᶠ j in atTop, 1 < β (S j) :=
    Filter.Eventually.of_forall fun j ↦
      (pow_mul_log_le_log_of_growthRatio_ge hh_gt hβ₀ (fun m _ ↦ hβ_pos m)
        (fun m _ ↦ hgrowth m) (Nat.zero_le j)).1
  have hseed := Filter.Frequently.of_forall (f := atTop)
    (forall_seed_of_nested_step (fun j i ↦ (hP_cov j i).2) hnested)
  exact dimH_liminfApproxSet_eq_of_cover_of_seed hTB hreg hκ hβ_one
    (Filter.Eventually.of_forall hP_cov) hτ_gt hτ_lt
    (fun _ hh' _ ↦ Filter.Eventually.of_forall fun j ↦ hh'.le.trans (hgrowth j)) hseed

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` under `1 < β (S 0)`, global weak maximal
separation (`IsWeakMaximalSeparatedSet`), uniform growth ratio `h ≤ growthRatio (β ∘ S) j`, and
step-wise nesting `(β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)`. -/
theorem dimH_liminfApproxSet_eq_of_isWeakMaximal_of_forall_nested
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_pos : ∀ j, 0 < β (S j)) (hβ₀ : 1 < β (S 0))
    (hP_weak : ∀ j i, IsWeakMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    (hnested : ∀ j i, (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)) :
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  dimH_liminfApproxSet_eq_of_cover_of_forall_nested hTB hreg (κ := 1) zero_lt_one hβ_pos hβ₀
    (fun j i ↦
      ⟨(hP_weak j i).isSeparatedBy,
        fun x ↦ let ⟨p, hp, hd⟩ := (hP_weak j i).2 x; ⟨p, hp, by simpa only [one_mul] using hd⟩⟩)
    hτ_gt hτ_lt hgrowth (fun j i ↦ by simpa only [one_mul] using hnested j i)

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` under `1 < β (S 0)`, global maximal
separation (`IsMaximalSeparatedSet`), uniform growth ratio `h ≤ growthRatio (β ∘ S) j`, and
step-wise nesting `(β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)`. -/
theorem dimH_liminfApproxSet_eq_of_forall_nested
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_pos : ∀ j, 0 < β (S j)) (hβ₀ : 1 < β (S 0))
    (hP_max : ∀ j i, IsMaximalSeparatedSet (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    (hnested : ∀ j i, (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)) :
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) :=
  le_antisymm
    (dimH_liminfApproxSet_le_of_forall_growthRatio_ge hTB hreg hβ_pos hβ₀
      (fun j i ↦ (hP_max j i).isSeparatedBy) hτ_gt hτ_lt hgrowth)
    (dimH_liminfApproxSet_ge_of_forall_nested hTB hreg hβ_pos hβ₀ hP_max hτ_gt hτ_lt hgrowth
      hnested)

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` for weak abstract rational systems
(`IsWeakAbstractRationalSystem`) under `1 < β (S 0)`, uniform growth ratio
`h ≤ growthRatio (β ∘ S) j`, and step-wise nesting
`(β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)`. -/
theorem dimH_liminfApproxSet_eq_of_weakRationalSystem_of_forall_nested
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hsys : ∀ i, IsWeakAbstractRationalSystem β (P i))
    (hβ₀ : 1 < β (S 0))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    (hnested : ∀ j i, (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)) :
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact dimH_liminfApproxSet_eq_of_isWeakMaximal_of_forall_nested hTB hreg
    (fun j ↦ (hsys i₀).beta_pos (S j)) hβ₀
    (fun j i ↦ (hsys i).isWeakMaximalSeparatedSet (S j)) hτ_gt hτ_lt hgrowth hnested

/-- Exact Hausdorff dimension of `liminfApproxSet β P S τ` for abstract rational systems
(`IsAbstractRationalSystem`) under `1 < β (S 0)`, uniform growth ratio `h ≤ growthRatio (β ∘ S) j`,
and step-wise nesting `(β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)`. -/
theorem dimH_liminfApproxSet_eq_of_isAbstractRationalSystem_of_forall_nested
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hsys : ∀ i, IsAbstractRationalSystem β (P i))
    (hβ₀ : 1 < β (S 0))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j)
    (hnested : ∀ j i, (β (S (j + 1)))⁻¹ + (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i)) :
    dimH (liminfApproxSet β P S τ) =
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact dimH_liminfApproxSet_eq_of_forall_nested hTB hreg
    (fun j ↦ (hsys i₀).beta_pos (S j)) hβ₀
    (fun j i ↦ (hsys i).isMaximalSeparatedSet (S j)) hτ_gt hτ_lt hgrowth hnested

end LiminfNestedMainTheorems

end Papers.arxiv_2309_13338
