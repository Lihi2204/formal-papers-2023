module

public import Papers.arxiv_2303_17134.MainTheoremCore

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# General Measure-Theoretic Principle for Rectangular Limsup Sets

This module formalizes the main measure-theoretic full-measure principles from Sections 1, 2,
and 3 of Dmitry Kleinbock and Baowei Wang,
*Measure theoretic laws for limsup sets defined by rectangles* (`arXiv:2303.17134`).

## Main declarations

- Measure theory for rectangular limsup sets (Theorem 2.5, ):
  `Papers.arxiv_2303_17134.measure_pi_rectLimsupSet_eq_univ`,
  `Papers.arxiv_2303_17134.measure_pi_rectLimsupSet_eq_one`,
  `Papers.arxiv_2303_17134.measure_pi_rectLimsupSet_eq_univ_of_eq_stage`,
  `Papers.arxiv_2303_17134.measure_pi_rectLimsupSet_eq_one_of_eq_stage`.
- Ball limsup sets and the Beresnevich–Dickinson–Velani ball-ubiquity theorem (Theorem 1.3,
  , without requiring `ψ ≤ ρ`):
  `Papers.arxiv_2303_17134.ballLimsupSet`,
  `Papers.arxiv_2303_17134.measure_ballLimsupSet_eq_univ`,
  `Papers.arxiv_2303_17134.measure_ballLimsupSet_eq_one`.
- Necessity of ubiquity (sharpness example):
  `Papers.arxiv_2303_17134.exists_not_full_measure_without_rectUbiquity`.

## Source correspondence

- `main.tex`:
  - Section 1, Theorem 1.3 (, Beresnevich–Dickinson–Velani):
    `ballLimsupSet`, `measure_ballLimsupSet_eq_univ`, `measure_ballLimsupSet_eq_one`.
  - Section 2.2, Theorem 2.5:
    `measure_pi_rectLimsupSet_eq_univ`, `measure_pi_rectLimsupSet_eq_one`,
    `measure_pi_rectLimsupSet_eq_univ_of_eq_stage`,
    `measure_pi_rectLimsupSet_eq_one_of_eq_stage`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_17134

/-! ### Theorem 2.5: Measure Theory for Rectangular Limsup Sets -/

section MainTheorem

/-- Helper deriving full measure of the stagewise open-union limsup set from global Ahlfors
regularity, global `κ`-scaling, global rectangular ubiquity, `λ`-regularity, and series
divergence. -/
private theorem measure_pi_limsup_rectNeighborhood_eq_univ {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {ℓ u : ℕ → ℝ}
    {ρ ψ : Fin d → ℝ → ℝ} {δ C r_ahl κ : Fin d → ℝ} {lam : ℝ}
    (hreg : ∀ i : Fin d, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r_ahl i))
    (hSc : ∀ i : Fin d, HasKappaScaling (μ i) (δ i) (κ i) (fun α ↦ R α i))
    (hUb : IsRectUbiquitous μ R β ρ ℓ u)
    (hρ_pos : ∀ i n, 0 < ρ i (u n)) (hψ_pos : ∀ i n, 0 < ψ i (u n))
    (hρ_zero : ∀ i, Tendsto (fun n ↦ ρ i (u n)) atTop (𝓝 0))
    (hψ_le_ρ : ∀ᶠ n in atTop, ∀ i, ψ i (u n) ≤ ρ i (u n))
    (hlam : IsTupleLambdaRegular lam ρ u ∨ IsTupleLambdaRegular lam ψ u)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ∏ i : Fin d, (ψ i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i)))) :
    Measure.pi μ (Filter.limsup (fun n ↦ ⋃ α ∈ rectStageIndex β ℓ u n,
      rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop) = Measure.pi μ Set.univ := by
  classical
  have hsep_i : ∀ i : Fin d, TopologicalSpace.SeparableSpace (X i) := fun i ↦
    separableSpace_of_isOpenBallAhlforsRegularWith (hreg i)
  have : TopologicalSpace.SeparableSpace (∀ i : Fin d, X i) := inferInstance
  have : BorelSpace (∀ i : Fin d, X i) := Pi.borelSpace
  -- Unify Ahlfors constants and `κ`-scaling constants across `i : Fin d`.
  choose c_sc_i hc_sc_i r_sc_i hr_sc_i hSc_i using fun i ↦ (hSc i).2.2
  let C_ahl : ℝ := if h : (Finset.univ : Finset (Fin d)).Nonempty then
    Finset.univ.sup' h C else 1
  let r_ahl_min : ℝ := if h : (Finset.univ : Finset (Fin d)).Nonempty then
    Finset.univ.inf' h r_ahl else 1
  let c_sc : ℝ := if h : (Finset.univ : Finset (Fin d)).Nonempty then
    Finset.univ.sup' h c_sc_i else 1
  let r_sc_min : ℝ := if h : (Finset.univ : Finset (Fin d)).Nonempty then
    Finset.univ.inf' h r_sc_i else 1
  have hC_ahl_pos : 0 < C_ahl := by
    dsimp only [C_ahl]; split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (hreg i).C_pos.trans_le (Finset.le_sup' C hi)
    · exact zero_lt_one
  have hr_ahl_pos : 0 < r_ahl_min := by
    dsimp only [r_ahl_min]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; exact fun i _ ↦ (hreg i).r₀_pos
    · exact zero_lt_one
  have hc_sc_pos : 0 < c_sc := by
    dsimp only [c_sc]; split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (hc_sc_i i).trans_le (Finset.le_sup' c_sc_i hi)
    · exact zero_lt_one
  have hr_sc_pos : 0 < r_sc_min := by
    dsimp only [r_sc_min]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hr_sc_i i
    · exact zero_lt_one
  have hC_ge : ∀ i, C i ≤ C_ahl := fun i ↦ by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [C_ahl]; simp only [hne, ↓reduceDIte]
    exact Finset.le_sup' C (Finset.mem_univ i)
  have hr_ahl_le : ∀ i, r_ahl_min ≤ r_ahl i := fun i ↦ by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [r_ahl_min]; simp only [hne, ↓reduceDIte]
    exact Finset.inf'_le r_ahl (Finset.mem_univ i)
  have hc_sc_ge : ∀ i, c_sc_i i ≤ c_sc := fun i ↦ by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [c_sc]; simp only [hne, ↓reduceDIte]
    exact Finset.le_sup' c_sc_i (Finset.mem_univ i)
  have hr_sc_le : ∀ i, r_sc_min ≤ r_sc_i i := fun i ↦ by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [r_sc_min]; simp only [hne, ↓reduceDIte]
    exact Finset.inf'_le r_sc_i (Finset.mem_univ i)
  obtain ⟨c_ub, hc_ub, hUb'⟩ := hUb
  obtain ⟨c, hc, hdens⟩ := exists_pos_ball_density_limsup_rectNeighborhood (U := fun _ ↦ Set.univ)
    hC_ahl_pos hr_ahl_pos hc_sc_pos hr_sc_pos hc_ub
    (fun i ↦ (hreg i).nonneg_dim) (fun i ↦ (hSc i).1) (fun i ↦ (hSc i).2.1)
    (fun i x _ r hr _ hr_lt ↦ by
      have h1 := (hreg i).le_measure_ball x hr (hr_lt.trans_le (hr_ahl_le i))
      have h2 := (hreg i).measure_ball_le x hr (hr_lt.trans_le (hr_ahl_le i))
      refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (inv_anti₀ (hreg i).C_pos (hC_ge i)) (Real.rpow_nonneg hr.le _))).trans h1,
        h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hC_ge i)
          (Real.rpow_nonneg hr.le _)))⟩)
    (fun i α x hx r ε hε hεr _ hr_lt ↦ by
      have hb := hSc_i i α x hx.1 r ε hε hεr (hr_lt.trans_le (hr_sc_le i))
      refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (inv_anti₀ (hc_sc_i i) (hc_sc_ge i))
          (Real.rpow_nonneg (hε.trans hεr).le _)) (Real.rpow_nonneg hε.le _))).trans hb.1,
        hb.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc_sc_ge i)
            (Real.rpow_nonneg (hε.trans hεr).le _)) (Real.rpow_nonneg hε.le _)))⟩)
    (fun x r hr _ ↦ hUb' x r hr)
    hρ_pos hψ_pos hρ_zero hψ_le_ρ hlam hdiv
  let G : ℕ → Set (∀ i : Fin d, X i) := fun n ↦
    ⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (R α) (fun i ↦ ψ i (u n))
  have hE_meas : MeasurableSet (Filter.limsup G atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [iInf_eq_iInter, iSup_eq_iUnion]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      (isOpen_biUnion fun α _ ↦ isOpen_rectNeighborhood (R α) (fun i ↦ ψ i (u n))).measurableSet
  have hloc : IsLocallyDoublingOn (Measure.pi μ) (Set.univ : Set (∀ i : Fin d, X i)) :=
    isLocallyDoublingOn_pi_of_ahlfors hreg hr_ahl_pos hr_ahl_le
  refine measure_eq_univ_of_forall_pos_density (by simp) hloc hE_meas.nullMeasurableSet hc ?_
  intro x₀ _
  let r₀ := min r_ahl_min r_sc_min / 2
  refine ⟨r₀, half_pos (lt_min hr_ahl_pos hr_sc_pos), fun r hr hr_le ↦ ?_⟩
  have hstep := hdens x₀ r hr (hr_le.trans_lt (half_lt_self (lt_min hr_ahl_pos hr_sc_pos)))
    (fun _ ↦ Set.subset_univ _)
  rwa [limsup_inter_const, Set.inter_comm] at hstep

/-- **Theorem 2.5, general finite-measure form**: under `δ_i`-Ahlfors regularity of
each `μ i`, the `κ_i`-scaling property for each coordinate family `R α i`, rectangular ubiquity
with respect to `ρ` and `(ℓ, u)`, antitonicity of `ψ i` on `(0, ∞)`, `λ`-regularity of either `ρ`
or `ψ`, `ψ(u_n) ≤ ρ(u_n)` eventually, and divergence of
`∑ ∏_i (ψ_i(u_n) / ρ_i(u_n))^{δ_i(1 - κ_i)}`, the rectangular limsup set `rectLimsupSet R β ψ`
has full product measure. -/
theorem measure_pi_rectLimsupSet_eq_univ {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {ℓ u : ℕ → ℝ}
    {ρ ψ : Fin d → ℝ → ℝ} {δ C r_ahl κ : Fin d → ℝ} {lam : ℝ}
    (hreg : ∀ i : Fin d, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r_ahl i))
    (hSc : ∀ i : Fin d, HasKappaScaling (μ i) (δ i) (κ i) (fun α ↦ R α i))
    (hUb : IsRectUbiquitous μ R β ρ ℓ u)
    (hℓ_top : Tendsto ℓ atTop atTop)
    (hψ_anti : ∀ i, AntitoneOn (ψ i) (Set.Ioi 0))
    (hρ_pos : ∀ i n, 0 < ρ i (u n)) (hψ_pos : ∀ i n, 0 < ψ i (u n))
    (hρ_zero : ∀ i, Tendsto (fun n ↦ ρ i (u n)) atTop (𝓝 0))
    (hψ_le_ρ : ∀ᶠ n in atTop, ∀ i, ψ i (u n) ≤ ρ i (u n))
    (hlam : IsTupleLambdaRegular lam ρ u ∨ IsTupleLambdaRegular lam ψ u)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ∏ i : Fin d, (ψ i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i)))) :
    Measure.pi μ (rectLimsupSet R β ψ) = Measure.pi μ Set.univ := by
  have hfull := measure_pi_limsup_rectNeighborhood_eq_univ hreg hSc hUb
    hρ_pos hψ_pos hρ_zero hψ_le_ρ hlam hdiv
  have hsub : Filter.limsup (fun n ↦ ⋃ α ∈ rectStageIndex β ℓ u n,
      rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop ⊆ rectLimsupSet R β ψ := by
    have h1 := limsup_rectNeighborhood_subset_rectLimsupSet_of_Ioi (R := R) (β := β) (ψ := ψ)
      (u := u) Set.univ hℓ_top hψ_anti
    simpa only [Set.univ_inter, Set.inter_univ] using h1
  exact le_antisymm (measure_mono (Set.subset_univ _)) (hfull ▸ measure_mono hsub)

/-- **Theorem 2.5, probability-measure form**: when each `μ i` is a probability
measure, `Measure.pi μ (rectLimsupSet R β ψ) = 1`. -/
theorem measure_pi_rectLimsupSet_eq_one {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {ℓ u : ℕ → ℝ}
    {ρ ψ : Fin d → ℝ → ℝ} {δ C r_ahl κ : Fin d → ℝ} {lam : ℝ}
    (hreg : ∀ i : Fin d, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r_ahl i))
    (hSc : ∀ i : Fin d, HasKappaScaling (μ i) (δ i) (κ i) (fun α ↦ R α i))
    (hUb : IsRectUbiquitous μ R β ρ ℓ u)
    (hℓ_top : Tendsto ℓ atTop atTop)
    (hψ_anti : ∀ i, AntitoneOn (ψ i) (Set.Ioi 0))
    (hρ_pos : ∀ i n, 0 < ρ i (u n)) (hψ_pos : ∀ i n, 0 < ψ i (u n))
    (hρ_zero : ∀ i, Tendsto (fun n ↦ ρ i (u n)) atTop (𝓝 0))
    (hψ_le_ρ : ∀ᶠ n in atTop, ∀ i, ψ i (u n) ≤ ρ i (u n))
    (hlam : IsTupleLambdaRegular lam ρ u ∨ IsTupleLambdaRegular lam ψ u)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ∏ i : Fin d, (ψ i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i)))) :
    Measure.pi μ (rectLimsupSet R β ψ) = 1 := by
  rw [measure_pi_rectLimsupSet_eq_univ hreg hSc hUb hℓ_top hψ_anti
    hρ_pos hψ_pos hρ_zero hψ_le_ρ hlam hdiv, measure_univ]

/-- **Theorem 2.5, equality-stage variant (`ℓ = u`)**: when `ℓ = u`, monotonicity of
`ψ` is not needed (Section 3, remark following Equation (3.1); used in Section 4 for shrinking
targets without monotonicity). -/
theorem measure_pi_rectLimsupSet_eq_univ_of_eq_stage {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {u : ℕ → ℝ}
    {ρ ψ : Fin d → ℝ → ℝ} {δ C r_ahl κ : Fin d → ℝ} {lam : ℝ}
    (hreg : ∀ i : Fin d, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r_ahl i))
    (hSc : ∀ i : Fin d, HasKappaScaling (μ i) (δ i) (κ i) (fun α ↦ R α i))
    (hUb : IsRectUbiquitous μ R β ρ u u)
    (hu_top : Tendsto u atTop atTop)
    (hρ_pos : ∀ i n, 0 < ρ i (u n)) (hψ_pos : ∀ i n, 0 < ψ i (u n))
    (hρ_zero : ∀ i, Tendsto (fun n ↦ ρ i (u n)) atTop (𝓝 0))
    (hψ_le_ρ : ∀ᶠ n in atTop, ∀ i, ψ i (u n) ≤ ρ i (u n))
    (hlam : IsTupleLambdaRegular lam ρ u ∨ IsTupleLambdaRegular lam ψ u)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ∏ i : Fin d, (ψ i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i)))) :
    Measure.pi μ (rectLimsupSet R β ψ) = Measure.pi μ Set.univ := by
  have hfull := measure_pi_limsup_rectNeighborhood_eq_univ hreg hSc hUb
    hρ_pos hψ_pos hρ_zero hψ_le_ρ hlam hdiv
  have hsub : Filter.limsup (fun n ↦ ⋃ α ∈ rectStageIndex β u u n,
      rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop ⊆ rectLimsupSet R β ψ := by
    have h1 := limsup_rectNeighborhood_subset_rectLimsupSet_of_eq_stage (R := R) (β := β) (ψ := ψ)
      Set.univ hu_top
    simpa only [Set.univ_inter, Set.inter_univ] using h1
  exact le_antisymm (measure_mono (Set.subset_univ _)) (hfull ▸ measure_mono hsub)

/-- Probability-measure form of `measure_pi_rectLimsupSet_eq_univ_of_eq_stage`. -/
theorem measure_pi_rectLimsupSet_eq_one_of_eq_stage {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {u : ℕ → ℝ}
    {ρ ψ : Fin d → ℝ → ℝ} {δ C r_ahl κ : Fin d → ℝ} {lam : ℝ}
    (hreg : ∀ i : Fin d, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r_ahl i))
    (hSc : ∀ i : Fin d, HasKappaScaling (μ i) (δ i) (κ i) (fun α ↦ R α i))
    (hUb : IsRectUbiquitous μ R β ρ u u)
    (hu_top : Tendsto u atTop atTop)
    (hρ_pos : ∀ i n, 0 < ρ i (u n)) (hψ_pos : ∀ i n, 0 < ψ i (u n))
    (hρ_zero : ∀ i, Tendsto (fun n ↦ ρ i (u n)) atTop (𝓝 0))
    (hψ_le_ρ : ∀ᶠ n in atTop, ∀ i, ψ i (u n) ≤ ρ i (u n))
    (hlam : IsTupleLambdaRegular lam ρ u ∨ IsTupleLambdaRegular lam ψ u)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      ∏ i : Fin d, (ψ i (u n) / ρ i (u n)) ^ (δ i * (1 - κ i)))) :
    Measure.pi μ (rectLimsupSet R β ψ) = 1 := by
  rw [measure_pi_rectLimsupSet_eq_univ_of_eq_stage hreg hSc hUb hu_top
    hρ_pos hψ_pos hρ_zero hψ_le_ρ hlam hdiv, measure_univ]

end MainTheorem

/-! ### Theorem 1.3: Beresnevich–Dickinson–Velani Ball-Ubiquity Theorem -/

section BallUbiquityTheorem

/-- The ball limsup set `W(ψ) = {x ∈ Y | x ∈ thickening (ψ (β α)) (R α) for infinitely many α}`. -/
def ballLimsupSet {Y J : Type*} [PseudoMetricSpace Y] (R : J → Set Y) (β : J → ℝ)
    (ψ : ℝ → ℝ) : Set Y :=
  {x : Y | {α : J | x ∈ Metric.thickening (ψ (β α)) (R α)}.Infinite}

/-- Definitional unfolding of `ballLimsupSet`. -/
theorem ballLimsupSet_def {Y J : Type*} [PseudoMetricSpace Y] (R : J → Set Y) (β : J → ℝ)
    (ψ : ℝ → ℝ) :
    ballLimsupSet R β ψ = {x : Y | {α : J | x ∈ Metric.thickening (ψ (β α)) (R α)}.Infinite} :=
  rfl

/-- Membership characterization of `ballLimsupSet`. -/
@[simp, grind =]
theorem mem_ballLimsupSet_iff {Y J : Type*} [PseudoMetricSpace Y] {R : J → Set Y} {β : J → ℝ}
    {ψ : ℝ → ℝ} {x : Y} :
    x ∈ ballLimsupSet R β ψ ↔ {α : J | x ∈ Metric.thickening (ψ (β α)) (R α)}.Infinite :=
  Iff.rfl

/-- Under finite `β`-sublevel sets, `ballLimsupSet R β ψ` is a countable intersection of open
unions. -/
theorem ballLimsupSet_eq_iInter_biUnion {Y J : Type*} [PseudoMetricSpace Y] (R : J → Set Y)
    (β : J → ℝ) (ψ : ℝ → ℝ) (hβ_fin : ∀ M : ℝ, {α : J | β α < M}.Finite) :
    ballLimsupSet R β ψ = ⋂ N : ℕ, ⋃ α ∈ {α : J | (N : ℝ) ≤ β α},
      Metric.thickening (ψ (β α)) (R α) := by
  ext x
  simp only [mem_ballLimsupSet_iff, mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · intro hinf N
    obtain ⟨α, hαx, hαN⟩ := (hinf.sdiff (hβ_fin (N : ℝ))).nonempty
    exact ⟨α, not_lt.mp hαN, hαx⟩
  · intro hforall hfin
    by_cases hne : ({α : J | x ∈ Metric.thickening (ψ (β α)) (R α)}).Nonempty
    · obtain ⟨M, hM⟩ := (hfin.image β).bddAbove
      obtain ⟨N, hN⟩ := exists_nat_gt M
      obtain ⟨α, hαN, hαx⟩ := hforall N
      have hle : β α ≤ M := hM ⟨α, hαx, rfl⟩
      linarith
    · obtain ⟨α, -, hαx⟩ := hforall 0
      exact hne ⟨α, hαx⟩

/-- Under finite `β`-sublevel sets, `ballLimsupSet R β ψ` is Borel measurable. -/
theorem measurableSet_ballLimsupSet {Y J : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (R : J → Set Y) (β : J → ℝ) (ψ : ℝ → ℝ)
    (hβ_fin : ∀ M : ℝ, {α : J | β α < M}.Finite) : MeasurableSet (ballLimsupSet R β ψ) := by
  rw [ballLimsupSet_eq_iInter_biUnion R β ψ hβ_fin]
  exact MeasurableSet.iInter fun _ ↦
    (isOpen_biUnion fun α _ ↦ Metric.isOpen_thickening).measurableSet

/-- Identification of `ballLimsupSet` with the `d = 1` rectangular limsup set on `Fin 1 → Y`. -/
theorem ballLimsupSet_eq_preimage_rectLimsupSet_finOne {Y J : Type*} [PseudoMetricSpace Y]
    (R : J → Set Y) (β : J → ℝ) (ψ : ℝ → ℝ) :
    rectLimsupSet (fun α (_ : Fin 1) ↦ R α) β (fun _ ↦ ψ) =
      (fun x : Fin 1 → Y ↦ x 0) ⁻¹' ballLimsupSet R β ψ := by
  ext x
  simp only [mem_rectLimsupSet_iff, mem_rectNeighborhood_iff, Fin.forall_fin_one,
    Set.mem_preimage, mem_ballLimsupSet_iff]

/-- **Theorem 1.3 (, Beresnevich–Dickinson–Velani ball-ubiquity theorem)**:
under `δ`-Ahlfors regularity of `ν`, `κ`-scaling of `R`, ball ubiquity with respect to `ρ` and
`(ℓ, u)`, antitonicity of `ψ` on `(0, ∞)`, `λ`-regularity of either `ρ` or `ψ`, and divergence of
`∑ (ψ(u_n) / ρ(u_n))^{δ(1 - κ)}`, `ν (ballLimsupSet R β ψ) = ν Set.univ` — without assuming
`ψ(u_n) ≤ ρ(u_n)`. -/
theorem measure_ballLimsupSet_eq_univ {Y J : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {R : J → Set Y} {β : J → ℝ} {ℓ u : ℕ → ℝ} {ρ ψ : ℝ → ℝ} {δ C r_ahl κ lam : ℝ}
    (hreg : IsOpenBallAhlforsRegularWith ν δ C r_ahl)
    (hSc : HasKappaScaling ν δ κ R)
    (hUb : IsBallUbiquitous ν R β ρ ℓ u)
    (hℓ_top : Tendsto ℓ atTop atTop)
    (hψ_anti : AntitoneOn ψ (Set.Ioi 0))
    (hρ_pos : ∀ n, 0 < ρ (u n)) (hψ_pos : ∀ n, 0 < ψ (u n))
    (hρ_zero : Tendsto (fun n ↦ ρ (u n)) atTop (𝓝 0))
    (hlam : IsLambdaRegular lam ρ u ∨ IsLambdaRegular lam ψ u)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (ψ (u n) / ρ (u n)) ^ (δ * (1 - κ)))) :
    ν (ballLimsupSet R β ψ) = ν Set.univ := by
  by_cases hle : ∀ᶠ n in atTop, ψ (u n) ≤ ρ (u n)
  · -- Case 1: `ψ(u_n) ≤ ρ(u_n)` eventually — apply `d = 1` Theorem 2.5.
    have hUb_rect : IsRectUbiquitous (fun _ : Fin 1 ↦ ν) (fun α _ ↦ R α) β (fun _ ↦ ρ) ℓ u :=
      (isBallUbiquitous_iff_isRectUbiquitous_finOne ν R β ρ ℓ u).mp hUb
    have hlam_rect : IsTupleLambdaRegular lam (fun _ : Fin 1 ↦ ρ) u ∨
        IsTupleLambdaRegular lam (fun _ : Fin 1 ↦ ψ) u :=
      hlam.elim (fun ⟨h0, h1, h2⟩ ↦ Or.inl ⟨h0, h1, fun _ ↦ h2⟩)
        (fun ⟨h0, h1, h2⟩ ↦ Or.inr ⟨h0, h1, fun _ ↦ h2⟩)
    have hfull_pi := measure_pi_rectLimsupSet_eq_univ
      (X := fun _ : Fin 1 ↦ Y) (μ := fun _ : Fin 1 ↦ ν)
      (R := fun α _ ↦ R α) (β := β) (ℓ := ℓ) (u := u)
      (ρ := fun _ ↦ ρ) (ψ := fun _ ↦ ψ)
      (δ := fun _ ↦ δ) (C := fun _ ↦ C) (r_ahl := fun _ ↦ r_ahl) (κ := fun _ ↦ κ)
      (fun _ ↦ hreg) (fun _ ↦ hSc) hUb_rect hℓ_top (fun _ ↦ hψ_anti)
      (fun _ ↦ hρ_pos) (fun _ ↦ hψ_pos) (fun _ ↦ hρ_zero)
      (hle.mono fun n hn _ ↦ hn) hlam_rect
      (by simpa [Fin.prod_univ_one] using hdiv)
    let e : (Fin 1 → Y) ≃ᵐ Y := MeasurableEquiv.funUnique (Fin 1) Y
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin 1 ↦ ν)) ν :=
      measurePreserving_funUnique ν (Fin 1)
    have hpre : ∀ s : Set Y, Measure.pi (fun _ : Fin 1 ↦ ν) (e ⁻¹' s) = ν s := fun s ↦ by
      have h1 := MeasurableEquiv.map_apply e (μ := Measure.pi (fun _ : Fin 1 ↦ ν)) s
      rw [hmp.map_eq] at h1; exact h1.symm
    rw [ballLimsupSet_eq_preimage_rectLimsupSet_finOne] at hfull_pi
    rw [← hpre (ballLimsupSet R β ψ), ← hpre Set.univ]
    exact hfull_pi
  · -- Case 2: `ρ(u_n) < ψ(u_n)` for infinitely many `n` — reverse-Fatou density + Lemma 3.2.
    have hfreq : ∃ᶠ n in atTop, ρ (u n) < ψ (u n) := by
      rw [Filter.Frequently]
      intro hev
      exact hle (hev.mono fun n hn ↦ le_of_not_gt hn)
    obtain ⟨c, hc, hUb'⟩ := hUb
    let G : ℕ → Set Y := fun n ↦
      ⋃ α ∈ rectStageIndex β ℓ u n, Metric.thickening (ψ (u n)) (R α)
    let E : Set Y := Filter.limsup G atTop
    have hE_meas : MeasurableSet E := by
      dsimp only [E]
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [iInf_eq_iInter, iSup_eq_iUnion]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        (isOpen_biUnion fun α _ ↦ Metric.isOpen_thickening).measurableSet
    have hE_sub : E ⊆ ballLimsupSet R β ψ := by
      intro x hx
      have h1 := limsup_rectNeighborhood_subset_rectLimsupSet_of_Ioi
        (d := 1) (X := fun _ ↦ Y) (R := fun α _ ↦ R α) (β := β) (ψ := fun _ ↦ ψ) (u := u)
        Set.univ hℓ_top (fun _ ↦ hψ_anti)
      have hx' : (fun _ : Fin 1 ↦ x) ∈ Filter.limsup (fun n ↦ Set.univ ∩
          ⋃ α ∈ rectStageIndex β ℓ u n,
            rectNeighborhood (fun _ : Fin 1 ↦ R α) (fun _ ↦ ψ (u n))) atTop := by
        dsimp only [E, G] at hx
        rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx ⊢
        simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop,
          Set.univ_inter, mem_rectNeighborhood_iff, Fin.forall_fin_one] at hx ⊢
        exact hx
      have hmem := (h1 hx').1
      simpa [ballLimsupSet_eq_preimage_rectLimsupSet_finOne] using hmem
    have : TopologicalSpace.SeparableSpace Y := separableSpace_of_isOpenBallAhlforsRegularWith hreg
    have hloc : IsLocallyDoublingOn ν (Set.univ : Set Y) :=
      hreg.isAhlforsRegularUpTo.isLocallyDoublingOn (by simp)
    have hfull_E : ν E = ν Set.univ := by
      refine measure_eq_univ_of_forall_pos_density (by simp) hloc hE_meas.nullMeasurableSet hc ?_
      intro x _
      refine ⟨1, zero_lt_one, fun r hr _ ↦ ?_⟩
      obtain ⟨n₀, hn₀⟩ := hUb' x r hr
      have htail : ∀ N : ℕ, ENNReal.ofReal c * ν (Metric.ball x r) ≤
          ν (⋃ n ≥ N, Metric.ball x r ∩ G n) := fun N ↦ by
        obtain ⟨n, hn_ge, hlt⟩ := Filter.frequently_atTop.mp hfreq (max N n₀)
        have hstep := hn₀ n ((le_max_right N n₀).trans hn_ge)
        have hmono : Metric.ball x r ∩ ⋃ α ∈ rectStageIndex β ℓ u n,
              Metric.thickening (ρ (u n)) (R α) ⊆
            Metric.ball x r ∩ G n := by
          refine Set.inter_subset_inter_right _ (iUnion₂_mono fun α _ ↦ ?_)
          exact Metric.thickening_mono hlt.le (R α)
        exact hstep.trans ((measure_mono hmono).trans
          (measure_mono (subset_iUnion₂ (s := fun k (_ : k ≥ N) ↦ Metric.ball x r ∩ G k) n
            ((le_max_left N n₀).trans hn_ge))))
      have hlim_eq : ν (E ∩ Metric.ball x r) = ⨅ N : ℕ, ν (⋃ n ≥ N, Metric.ball x r ∩ G n) := by
        rw [Set.inter_comm, ← limsup_inter_const, Filter.limsup_eq_iInf_iSup_of_nat]
        simp only [iInf_eq_iInter, iSup_eq_iUnion]
        exact Antitone.measure_iInter
          (fun _ _ hm ↦ iUnion₂_mono' fun n hn ↦ ⟨n, hm.trans hn, Subset.rfl⟩)
          (fun _ ↦ (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
            Metric.isOpen_ball.measurableSet.inter
              (isOpen_biUnion fun α _ ↦ Metric.isOpen_thickening).measurableSet).nullMeasurableSet)
          ⟨0, measure_ne_top ν _⟩
      rw [hlim_eq]
      exact le_iInf htail
    exact le_antisymm (measure_mono (Set.subset_univ _)) (hfull_E ▸ measure_mono hE_sub)

/-- Probability-measure form of Theorem 1.3. -/
theorem measure_ballLimsupSet_eq_one {Y J : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {R : J → Set Y} {β : J → ℝ} {ℓ u : ℕ → ℝ} {ρ ψ : ℝ → ℝ} {δ C r_ahl κ lam : ℝ}
    (hreg : IsOpenBallAhlforsRegularWith ν δ C r_ahl)
    (hSc : HasKappaScaling ν δ κ R)
    (hUb : IsBallUbiquitous ν R β ρ ℓ u)
    (hℓ_top : Tendsto ℓ atTop atTop)
    (hψ_anti : AntitoneOn ψ (Set.Ioi 0))
    (hρ_pos : ∀ n, 0 < ρ (u n)) (hψ_pos : ∀ n, 0 < ψ (u n))
    (hρ_zero : Tendsto (fun n ↦ ρ (u n)) atTop (𝓝 0))
    (hlam : IsLambdaRegular lam ρ u ∨ IsLambdaRegular lam ψ u)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (ψ (u n) / ρ (u n)) ^ (δ * (1 - κ)))) :
    ν (ballLimsupSet R β ψ) = 1 := by
  rw [measure_ballLimsupSet_eq_univ hreg hSc hUb hℓ_top hψ_anti
    hρ_pos hψ_pos hρ_zero hlam hdiv, measure_univ]

end BallUbiquityTheorem

/-! ### Sharpness: Necessity of Ubiquity in Theorem 2.5 -/

section Sharpness

/-- Sharpness example illustrating that the ubiquity hypothesis `IsRectUbiquitous` cannot be
omitted from Theorem 2.5: on `X = Fin 1 → Set.Icc (0 : ℝ) 1` equipped with
`1`-Ahlfors regular Lebesgue measure, taking constant singleton resonant sets `R n _ = {0}` with
`ρ = ψ = fun t ↦ 2 ^ (-t)`, `ℓ n = u n = n + 1` satisfies every other hypothesis of Theorem 2.5
(`1`-Ahlfors regularity, `0`-scaling, antitonicity, `1/2`-regularity, `ψ ≤ ρ`, and divergent sum
`∑ 1 = ∞`), yet `rectLimsupSet R β ψ` has measure `0 ≠ 1`. -/
theorem exists_not_full_measure_without_rectUbiquity :
    let Y := Set.Icc (0 : ℝ) 1
    let ν : Measure Y := Measure.comap Subtype.val volume
    let R : ℕ → Fin 1 → Set Y := fun _ _ ↦ {(⟨0, by simp [Y]⟩ : Y)}
    let β : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let u : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let ρ : Fin 1 → ℝ → ℝ := fun _ t ↦ (2 : ℝ) ^ (-t)
    (IsOpenBallAhlforsRegularWith ν 1 2 1) ∧
    (HasKappaScaling ν 1 0 (fun n ↦ R n 0)) ∧
    (∀ i, AntitoneOn (ρ i) (Set.Ioi 0)) ∧
    (IsTupleLambdaRegular (1 / 2) ρ u) ∧
    (¬ Summable (fun n : ℕ ↦ ∏ i : Fin 1, (ρ i (u n) / ρ i (u n)) ^ ((1 : ℝ) * (1 - 0)))) ∧
    (Measure.pi (fun _ : Fin 1 ↦ ν) (rectLimsupSet R β ρ) = 0 ∧
      Measure.pi (fun _ : Fin 1 ↦ ν) Set.univ = 1) := by
  dsimp only
  let Y := Set.Icc (0 : ℝ) 1
  let ν : Measure Y := Measure.comap Subtype.val volume
  let p0 : Y := ⟨0, by simp [Y]⟩
  let R : ℕ → Fin 1 → Set Y := fun _ _ ↦ {p0}
  let β : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let ρ : Fin 1 → ℝ → ℝ := fun _ t ↦ (2 : ℝ) ^ (-t)
  have hvol_ball : ∀ (x : Y) {r : ℝ}, 0 < r → r < 1 →
      ENNReal.ofReal (2⁻¹ * r ^ (1 : ℝ)) ≤ ν (Metric.ball x r) ∧
      ν (Metric.ball x r) ≤ ENNReal.ofReal (2 * r ^ (1 : ℝ)) := by
    intro x r hr hr1
    have himg : Subtype.val '' Metric.ball x r =
        Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (x.1 - r) (x.1 + r) := by
      ext t; constructor
      · rintro ⟨⟨y, hy⟩, hball, rfl⟩
        exact ⟨hy, by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hball
          constructor <;> linarith⟩
      · rintro ⟨ht, hlo, hhi⟩
        exact ⟨⟨t, ht⟩, by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          constructor <;> linarith, rfl⟩
    have hmeas_eq : ν (Metric.ball x r) =
        volume (Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (x.1 - r) (x.1 + r)) := by
      rw [← himg]
      exact Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
        volume Metric.isOpen_ball.measurableSet
    rw [hmeas_eq, Real.rpow_one]
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx1 : x.1 ≤ 1 := x.2.2
    constructor
    · by_cases hmid : x.1 ≤ 1 / 2
      · have hsub : Set.Ioo x.1 (x.1 + r / 2) ⊆
            Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (x.1 - r) (x.1 + r) := fun t ⟨ht1, ht2⟩ ↦
          ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        have hvol := measure_mono (μ := volume) hsub
        rw [Real.volume_Ioo] at hvol
        simpa [show x.1 + r / 2 - x.1 = 2⁻¹ * r by ring] using hvol
      · have hsub : Set.Ioo (x.1 - r / 2) x.1 ⊆
            Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (x.1 - r) (x.1 + r) := fun t ⟨ht1, ht2⟩ ↦
          ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        have hvol := measure_mono (μ := volume) hsub
        rw [Real.volume_Ioo] at hvol
        simpa [show x.1 - (x.1 - r / 2) = 2⁻¹ * r by ring] using hvol
    · have hvol := measure_mono (μ := volume)
        (Set.inter_subset_right : Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (x.1 - r) (x.1 + r) ⊆
          Set.Ioo (x.1 - r) (x.1 + r))
      rw [Real.volume_Ioo] at hvol
      simpa [show x.1 + r - (x.1 - r) = 2 * r by ring] using hvol
  have hreg : IsOpenBallAhlforsRegularWith ν 1 2 1 :=
    ⟨by norm_num, by norm_num, zero_lt_one, fun x r hr hr1 ↦ hvol_ball x hr hr1⟩
  have hSc : HasKappaScaling ν 1 0 (fun n ↦ R n 0) :=
    hasKappaScaling_singleton_of_ahlfors hreg (fun _ ↦ rfl)
  have hanti : ∀ i : Fin 1, AntitoneOn (ρ i) (Set.Ioi 0) := fun _ a _ b _ hab ↦ by
    dsimp only [ρ]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hab)
  have hlam : IsTupleLambdaRegular (1 / 2) ρ u := by
    refine ⟨by norm_num, by norm_num, fun _ ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    dsimp only [ρ, u]
    have heq : -((n + 1 : ℕ) + 1 : ℝ) = -(1 : ℝ) + -((n : ℝ) + 1) := by push_cast; ring
    rw [heq, Real.rpow_add zero_lt_two, Real.rpow_neg_one]
    simp [one_div]
  have hdiv : ¬ Summable
      (fun n : ℕ ↦ ∏ i : Fin 1, (ρ i (u n) / ρ i (u n)) ^ ((1 : ℝ) * (1 - 0))) := by
    have hconst : (fun n : ℕ ↦ ∏ i : Fin 1, (ρ i (u n) / ρ i (u n)) ^ ((1 : ℝ) * (1 - 0))) =
        fun _ ↦ (1 : ℝ) := by
      ext n
      rw [Fin.prod_univ_one, div_self (Real.rpow_pos_of_pos zero_lt_two _).ne', Real.one_rpow]
    rw [hconst]
    intro hs
    have h0 := hs.tendsto_atTop_zero
    have hne : (1 : ℝ) ≠ 0 := one_ne_zero
    exact hne (tendsto_nhds_unique tendsto_const_nhds h0)
  have hν_univ : ν Set.univ = 1 := by
    have h1 := Measure.comap_apply (Subtype.val : Y → ℝ) Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      (volume : Measure ℝ) (MeasurableSet.univ : MeasurableSet (Set.univ : Set Y))
    rw [Set.image_univ, Subtype.range_coe] at h1
    change (Measure.comap Subtype.val volume) Set.univ = 1
    rw [h1, Real.volume_Icc]
    norm_num
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hlim_sub : rectLimsupSet R β ρ ⊆ {fun _ : Fin 1 ↦ p0} := by
    intro x hx
    rw [Set.mem_singleton_iff]
    funext i; fin_cases i
    rw [mem_rectLimsupSet_iff] at hx
    by_contra hne
    have hpos : 0 < dist (x 0) p0 := dist_pos.mpr hne
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      refine h1.congr fun n ↦ ?_
      rw [← Real.rpow_natCast, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      push_cast; rfl
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 _ hpos)
    have hsub : {n : ℕ | x ∈ rectNeighborhood (R n) (fun i ↦ ρ i (β n))} ⊆ Finset.range N := by
      intro n hn
      simp only [Set.mem_ofPred_eq, mem_rectNeighborhood_iff, Fin.forall_fin_one, R,
        Metric.thickening_singleton, Metric.mem_ball] at hn
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hlt := hN n (not_lt.mp hge)
      dsimp only [ρ, β] at hn
      linarith
    exact hx ((Finset.finite_toSet (Finset.range N)).subset hsub)
  have hmeas0 : Measure.pi (fun _ : Fin 1 ↦ ν) (rectLimsupSet R β ρ) = 0 := by
    refine le_antisymm ((measure_mono hlim_sub).trans ?_) zero_le
    have hsing : ({fun _ : Fin 1 ↦ p0} : Set (Fin 1 → Y)) = Set.univ.pi (fun _ ↦ {p0}) := by
      ext y; simp [funext_iff]
    rw [hsing, Measure.pi_pi, Fin.prod_univ_one]
    have hν0 : ν {p0} = 0 := by
      have h1 := Measure.comap_apply (Subtype.val : Y → ℝ) Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
        (volume : Measure ℝ) (measurableSet_singleton p0)
      simpa [ν, Set.image_singleton] using h1
    rw [hν0]
  exact ⟨hreg, hSc, hanti, hlam, hdiv, hmeas0, measure_univ⟩

end Sharpness

end Papers.arxiv_2303_17134
