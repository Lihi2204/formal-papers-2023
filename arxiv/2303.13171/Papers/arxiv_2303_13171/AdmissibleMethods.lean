module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.GridEulerBridge
public import Papers.arxiv_2303_13171.TimePartition

import Mathlib.Data.Finset.Sort

/-!
# Admissible Algorithm Classes, Informational Cost, and Augmented Partitions

This module formalizes the admissible path-independent algorithm classes $\chi_{noneq}$ and
$\chi_{eq}$, the informational cost functional, non-degeneracy characterizations of
$\mathcal{C}_{noneq}$ and $\mathcal{C}_{eq}$, and the augmented partition construction
$\widetilde{\Delta}_n = \bar{\Delta}_n \cup \Delta_{m_n}^{eq}$ from Section 3
(equations `(12)`–`(15)`) of Łukasz Stępień, *Adaptive step-size control
for global approximation of SDEs driven by countably dimensional Wiener process*
(`arXiv:2303.13171v1`, submitted 2023-03-23) under standard Lean axioms:

1. **Non-degeneracy of asymptotic constants**: proves `constNoneq_pos_iff` and `constEq_pos_iff`,
   characterizing strict positivity of $\mathcal{C}_{noneq}$ and $\mathcal{C}_{eq}$ by
   $\exists t \in [0, T],\, \sigma(t) \ne 0$.
2. **Admissible algorithm classes $\chi_{noneq}$ and $\chi_{eq}$**: defines `AdmissibleMethod`,
   `AdmissibleMethod.IsEquidistant`, `AdmissibleMethod.eval`, and `methodCost`.
3. **Augmented partitions**: constructs `unionPartition` merging
   an arbitrary `TimePartition T` with a reference mesh, establishing node-count bounds
   $\bar{k}_n \le \widetilde{k}_n \le \bar{k}_n + m_n - 1$, mesh-size inheritance, and measurable
   projection of discrete Wiener evaluation vectors (`refineWienerVec`).

## Main declarations

* `Papers.arxiv_2303_13171.constNoneq_pos_iff`, `Papers.arxiv_2303_13171.constEq_pos_iff`
* `Papers.arxiv_2303_13171.AdmissibleMethod`,
  `Papers.arxiv_2303_13171.AdmissibleMethod.eval`,
  `Papers.arxiv_2303_13171.AdmissibleMethod.IsEquidistant`,
  `Papers.arxiv_2303_13171.methodCost`
* `Papers.arxiv_2303_13171.unionPartition`,
  `Papers.arxiv_2303_13171.steps_le_unionPartition`,
  `Papers.arxiv_2303_13171.unionPartition_steps_le`,
  `Papers.arxiv_2303_13171.unionPartition_meshSize_le_right`,
  `Papers.arxiv_2303_13171.refineWienerVec`

## Source correspondence

* `main.tex` (`arXiv:2303.13171v1`, lines 331–426):
  * Eqs. (12)–(14):
    `AdmissibleMethod`, `AdmissibleMethod.IsEquidistant`, `methodCost`.
  * Eq. (15): `unionPartition`, `refineWienerVec`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Non-degeneracy characterizations of `constNoneq` and `constEq` -/

section Nondegeneracy

/-- Under `DiffusionHypotheses`, `0 < constNoneq T σ` if and only if `σ` is not identically zero on
`[0, T]`. -/
theorem constNoneq_pos_iff {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    0 < constNoneq T σ ↔ ∃ t ∈ Icc 0 T, σ t ≠ 0 := by
  rw [constNoneq_def]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hint0 : ∫ t in (0 : ℝ)..T, ‖σ t‖ = 0 := by
      rw [intervalIntegral.integral_of_le hσ.pos_T.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [hall t (Ioc_subset_Icc_self ht), norm_zero]
    rw [hint0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨t₀, ht₀, hne⟩
    have hc_pos : 0 < ‖σ t₀‖ := norm_pos_iff.mpr hne
    set c := ‖σ t₀‖
    let r : ℝ := min (T / 2) (c / (2 * C₂))
    have hr_pos : 0 < r :=
      lt_min (half_pos hσ.pos_T) (div_pos hc_pos (mul_pos zero_lt_two hσ.pos_C₂))
    have hr_le_half : r ≤ T / 2 := min_le_left _ _
    have hr_le_lip : r ≤ c / (2 * C₂) := min_le_right _ _
    have hex_sub : ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ T ∧ ∀ s ∈ Icc u v, c / 2 ≤ ‖σ s‖ := by
      by_cases hright : t₀ + r ≤ T
      · refine ⟨t₀, t₀ + r, ht₀.1, by linarith, hright, fun s hs ↦ ?_⟩
        have hsT : s ∈ Icc 0 T := ⟨ht₀.1.trans hs.1, hs.2.trans hright⟩
        have h1 := hσ.s2 t₀ ht₀ s hsT
        have h2 : ‖σ t₀‖ - ‖σ s‖ ≤ ‖σ t₀ - σ s‖ := norm_sub_norm_le _ _
        have habs : |t₀ - s| ≤ r := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2]
        have h3 : C₂ * |t₀ - s| ≤ c / 2 := by
          calc C₂ * |t₀ - s| ≤ C₂ * r := mul_le_mul_of_nonneg_left habs hσ.pos_C₂.le
            _ ≤ C₂ * (c / (2 * C₂)) := mul_le_mul_of_nonneg_left hr_le_lip hσ.pos_C₂.le
            _ = c / 2 := by field_simp [hσ.pos_C₂.ne']
        linarith
      · push Not at hright
        refine ⟨t₀ - r, t₀, by linarith [ht₀.2, hr_le_half], by linarith, ht₀.2, fun s hs ↦ ?_⟩
        have hsT : s ∈ Icc 0 T := ⟨by linarith [ht₀.2, hr_le_half, hs.1], hs.2.trans ht₀.2⟩
        have h1 := hσ.s2 t₀ ht₀ s hsT
        have h2 : ‖σ t₀‖ - ‖σ s‖ ≤ ‖σ t₀ - σ s‖ := norm_sub_norm_le _ _
        have habs : |t₀ - s| ≤ r := by
          rw [abs_of_nonneg (by linarith [hs.2])]
          linarith [hs.1]
        have h3 : C₂ * |t₀ - s| ≤ c / 2 := by
          calc C₂ * |t₀ - s| ≤ C₂ * r := mul_le_mul_of_nonneg_left habs hσ.pos_C₂.le
            _ ≤ C₂ * (c / (2 * C₂)) := mul_le_mul_of_nonneg_left hr_le_lip hσ.pos_C₂.le
            _ = c / 2 := by field_simp [hσ.pos_C₂.ne']
        linarith
    obtain ⟨u, v, hu0, huv, hvT, hlow⟩ := hex_sub
    have hcont : ContinuousOn (fun t ↦ ‖σ t‖) (Icc 0 T) := hσ.continuousOn.norm
    have hi0u : IntervalIntegrable (fun t ↦ ‖σ t‖) volume 0 u :=
      (hcont.mono (Icc_subset_Icc_right (huv.le.trans hvT))).intervalIntegrable_of_Icc hu0
    have hiuv : IntervalIntegrable (fun t ↦ ‖σ t‖) volume u v :=
      (hcont.mono (Icc_subset_Icc hu0 hvT)).intervalIntegrable_of_Icc huv.le
    have hivT : IntervalIntegrable (fun t ↦ ‖σ t‖) volume v T :=
      (hcont.mono (Icc_subset_Icc_left (hu0.trans huv.le))).intervalIntegrable_of_Icc hvT
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hi0u hiuv).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (hi0u.trans hiuv) hivT).symm
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..u, ‖σ t‖ :=
      intervalIntegral.integral_nonneg hu0 fun _ _ ↦ norm_nonneg _
    have hnn3 : 0 ≤ ∫ t in v..T, ‖σ t‖ :=
      intervalIntegral.integral_nonneg hvT fun _ _ ↦ norm_nonneg _
    have hmid : (c / 2) * (v - u) ≤ ∫ t in u..v, ‖σ t‖ := by
      have hconst : (c / 2) * (v - u) = ∫ _ in u..v, (c / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      exact intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hiuv hlow
    have hint_pos : 0 < ∫ t in (0 : ℝ)..T, ‖σ t‖ := by
      have hpos_mid : 0 < (c / 2) * (v - u) := mul_pos (half_pos hc_pos) (sub_pos.mpr huv)
      linarith
    exact mul_pos (by positivity) hint_pos

/-- Under `DiffusionHypotheses`, `0 < constEq T σ` if and only if `σ` is not identically zero on
`[0, T]`. -/
theorem constEq_pos_iff {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) :
    0 < constEq T σ ↔ ∃ t ∈ Icc 0 T, σ t ≠ 0 := by
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    rw [constEq_def] at hpos
    have hint0 : ∫ t in (0 : ℝ)..T, ‖σ t‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le hσ.pos_T.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      simp [hall t (Ioc_subset_Icc_self ht)]
    rw [hint0, Real.sqrt_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hex
    exact ((constNoneq_pos_iff hσ).mpr hex).trans_le (constNoneq_le_constEq hσ)

end Nondegeneracy

/-! ### Section 2: Admissible algorithm classes $\chi_{noneq}$, $\chi_{eq}$, and `methodCost` -/

section AdmissibleMethods

/-- An admissible path-independent algorithm $\overline{X} = (\bar{\Delta}, \bar{\mathcal{N}},
\bar{M}, \bar{\phi}) \in \chi_{noneq}$ (`main.tex`, Section 3, lines 335–357):
- truncation level sequence `M ∈ admissibleTruncations δ` (`\mathcal{G}_\delta`),
- deterministic partitions `π : ℕ → TimePartition T` satisfying the polynomial step-count window
  `\overline{C}_2 n^{1/2} ≤ \bar{k}_n ≤ \overline{C}_1 n` for `n ≥ n₀`,
- jointly Borel measurable reconstruction maps `Φ n` applied to discrete Wiener evaluations
  `gridWienerVec W (M n) (π n).steps (π n).grid`, producing square-integrable processes on
  `Ω × (0, T]`. -/
structure AdmissibleMethod {Ω : Type*} [MeasurableSpace Ω]
    (W : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ) (δ : ℕ → ℝ) where
  /-- Truncation level sequence `M_n`. -/
  M : ℕ → ℕ
  /-- Sequence of temporal partitions `\bar{\Delta}_n` of `[0, T]`. -/
  π : ℕ → TimePartition T
  /-- Jointly Borel measurable reconstruction maps `\phi_n`. -/
  Φ : (n : ℕ) → ((Fin (M n) × Fin (π n).steps → ℝ) × ℝ) → ℝ
  /-- Truncation sequence admissibility `\bar{M} ∈ \mathcal{G}_\delta`. -/
  mem_trunc : M ∈ admissibleTruncations δ
  /-- Polynomial step-count bounds `\overline{C}_2 n^{1/2} ≤ \bar{k}_n ≤ \overline{C}_1 n`. -/
  steps_bounds : ∃ Cbar₁ > 0, ∃ Cbar₂ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    Cbar₂ * Real.sqrt (n : ℝ) ≤ ((π n).steps : ℝ) ∧ ((π n).steps : ℝ) ≤ Cbar₁ * (n : ℝ)
  /-- Borel measurability of each reconstruction map `\phi_n`. -/
  measurable_Φ : ∀ n : ℕ, Measurable (Φ n)
  /-- Product-$L^2(\Omega \times (0, T])$ integrability of the output process at level `n`. -/
  memLp_eval : ∀ n : ℕ, MemLp (fun p : Ω × ℝ ↦
    Φ n (gridWienerVec W (M n) (π n).steps (π n).grid p.1, p.2)) 2
      (P.prod (volume.restrict (Ioc 0 T)))

/-- Output stochastic process $\overline{X}_{M_n, \bar{k}_n}(t, \omega)$ of `alg` at index `n`. -/
noncomputable def AdmissibleMethod.eval {Ω : Type*} [MeasurableSpace Ω]
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ} {δ : ℕ → ℝ}
    (alg : AdmissibleMethod W P T δ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  alg.Φ n (gridWienerVec W (alg.M n) (alg.π n).steps (alg.π n).grid ω, t)

/-- Evaluation formula for `AdmissibleMethod.eval`. -/
@[simp, grind =]
theorem AdmissibleMethod.eval_apply {Ω : Type*} [MeasurableSpace Ω]
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ} {δ : ℕ → ℝ}
    (alg : AdmissibleMethod W P T δ) (n : ℕ) (t : ℝ) (ω : Ω) :
    alg.eval n t ω = alg.Φ n (gridWienerVec W (alg.M n) (alg.π n).steps (alg.π n).grid ω, t) := by
  rw [AdmissibleMethod.eval]

/-- Equidistant-mesh subclass predicate $\overline{X} \in \chi_{eq}$ (Eq. (14),
`main.tex:359`): eventually $\bar{\Delta}_n = \{j T / \bar{k}_n : j = 0, \dots, \bar{k}_n\}$. -/
def AdmissibleMethod.IsEquidistant {Ω : Type*} [MeasurableSpace Ω]
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ} {δ : ℕ → ℝ}
    (hT : 0 < T) (alg : AdmissibleMethod W P T δ) : Prop :=
  ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ j ≤ (alg.π n).steps,
    (alg.π n).grid j = (equidistantPartition hT (alg.π n).steps (alg.π n).pos_steps).grid j

/-- Characterization of `AdmissibleMethod.IsEquidistant`. -/
@[grind =]
theorem AdmissibleMethod.isEquidistant_iff {Ω : Type*} [MeasurableSpace Ω]
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ} {δ : ℕ → ℝ}
    (hT : 0 < T) (alg : AdmissibleMethod W P T δ) :
    alg.IsEquidistant hT ↔
      ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ j ≤ (alg.π n).steps,
        (alg.π n).grid j =
          (equidistantPartition hT (alg.π n).steps (alg.π n).pos_steps).grid j := by
  rw [AdmissibleMethod.IsEquidistant]

/-- Informational cost $\mathrm{cost}(\overline{X}_{M_n, \bar{k}_n})$ (`main.tex:365-369`):
equals $M_n \cdot \bar{k}_n$ when $\sigma \not\equiv 0$ on $[0, T]$, and $0$ when $\sigma \equiv 0$
on $[0, T]$. -/
noncomputable def methodCost {Ω : Type*} [MeasurableSpace Ω]
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (T : ℝ) (σ : ℝ → SeqL2) {δ : ℕ → ℝ}
    (alg : AdmissibleMethod W P T δ) (n : ℕ) : ℝ := by
  classical
  exact if ∃ t ∈ Icc 0 T, σ t ≠ 0 then (alg.M n : ℝ) * ((alg.π n).steps : ℝ) else 0

/-- When `∃ t ∈ Icc 0 T, σ t ≠ 0`, `methodCost T σ alg n = alg.M n * (alg.π n).steps`. -/
theorem methodCost_of_exists_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ} {σ : ℝ → SeqL2} {δ : ℕ → ℝ}
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (alg : AdmissibleMethod W P T δ) (n : ℕ) :
    methodCost T σ alg n = (alg.M n : ℝ) * ((alg.π n).steps : ℝ) := by
  classical
  calc methodCost T σ alg n
      = if ∃ t ∈ Icc 0 T, σ t ≠ 0 then (alg.M n : ℝ) * ((alg.π n).steps : ℝ) else 0 := by
          rw [methodCost]
    _ = (alg.M n : ℝ) * ((alg.π n).steps : ℝ) := ite_eq_left hσ_ne

/-- When `∀ t ∈ Icc 0 T, σ t = 0`, `methodCost T σ alg n = 0`. -/
theorem methodCost_of_forall_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ} {σ : ℝ → SeqL2} {δ : ℕ → ℝ}
    (hσ_zero : ∀ t ∈ Icc 0 T, σ t = 0) (alg : AdmissibleMethod W P T δ) (n : ℕ) :
    methodCost T σ alg n = 0 := by
  classical
  have hnot : ¬ ∃ t ∈ Icc 0 T, σ t ≠ 0 := by
    rintro ⟨t, ht, hne⟩; exact hne (hσ_zero t ht)
  rw [methodCost, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Nonnegativity of `methodCost`. -/
theorem methodCost_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (T : ℝ) (σ : ℝ → SeqL2) {δ : ℕ → ℝ}
    (alg : AdmissibleMethod W P T δ) (n : ℕ) :
    0 ≤ methodCost T σ alg n := by
  classical
  rw [methodCost]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg (alg.M n)) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Step counts `(alg.π n).steps` of any `AdmissibleMethod` diverge to `+∞`. -/
theorem AdmissibleMethod.tendsto_steps_atTop {Ω : Type*} [MeasurableSpace Ω]
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ} {δ : ℕ → ℝ}
    (alg : AdmissibleMethod W P T δ) :
    Tendsto (fun n ↦ ((alg.π n).steps : ℝ)) atTop atTop := by
  obtain ⟨_, _, Cbar₂, hCbar₂, n₀, hbd⟩ := alg.steps_bounds
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Cbar₂ * Real.sqrt (n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
      calc b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    exact (h1.comp tendsto_natCast_atTop_atTop).const_mul_atTop hCbar₂
  refine tendsto_atTop_mono' atTop ?_ hsqrt_top
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact (hbd n hn).1

end AdmissibleMethods

/-! ### Section 3: Augmented partitions (`\widetilde{\Delta}_n`) -/

section AugmentedPartitions

/-- Finset of distinct grid nodes `{π.grid 0, ..., π.grid π.steps}` of `π : TimePartition T`. -/
noncomputable def partitionNodes {T : ℝ} (π : TimePartition T) : Finset ℝ := by
  classical
  exact (Finset.range (π.steps + 1)).image π.grid

private lemma mem_partitionNodes_of_le {T : ℝ} (π : TimePartition T) {j : ℕ} (hj : j ≤ π.steps) :
    π.grid j ∈ partitionNodes π := by
  classical
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩

private lemma zero_mem_partitionNodes {T : ℝ} (π : TimePartition T) :
    (0 : ℝ) ∈ partitionNodes π := by
  simpa [π.grid_zero] using mem_partitionNodes_of_le π (Nat.zero_le _)

private lemma last_mem_partitionNodes {T : ℝ} (π : TimePartition T) :
    T ∈ partitionNodes π := by
  simpa [π.grid_last] using mem_partitionNodes_of_le π le_rfl

private lemma mem_Icc_of_mem_partitionNodes {T : ℝ} (π : TimePartition T) {x : ℝ}
    (hx : x ∈ partitionNodes π) : x ∈ Icc 0 T := by
  classical
  rw [partitionNodes] at hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  exact π.grid_mem_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma card_partitionNodes {T : ℝ} (π : TimePartition T) :
    (partitionNodes π).card = π.steps + 1 := by
  classical
  rw [partitionNodes, Finset.card_image_of_injOn]
  · exact Finset.card_range (π.steps + 1)
  · intro i hi j hj hij
    have hi_le : i ≤ π.steps := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ π.steps := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact π.strictMono.injOn (Set.mem_Iic.mpr hi_le) (Set.mem_Iic.mpr hj_le) hij

private lemma card_union_partitionNodes_ge_two {T : ℝ} (π₁ π₂ : TimePartition T) :
    2 ≤ by classical exact (partitionNodes π₁ ∪ partitionNodes π₂).card := by
  classical
  let d := partitionNodes π₁ ∪ partitionNodes π₂
  have h0 : (0 : ℝ) ∈ d := Finset.mem_union_left _ (zero_mem_partitionNodes π₁)
  have hT : T ∈ d := Finset.mem_union_left _ (last_mem_partitionNodes π₁)
  have hsub : ({0, T} : Finset ℝ) ⊆ d :=
    Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr hT⟩
  have hpair : ({0, T} : Finset ℝ).card = 2 := Finset.card_pair π₁.pos_T.ne
  exact hpair ▸ Finset.card_le_card hsub

/-- Merged partition `π₁ ∪ π₂` sorting the union of grid nodes
of `π₁` and `π₂` in strictly increasing order on `[0, T]`. -/
noncomputable def unionPartition {T : ℝ} (π₁ π₂ : TimePartition T) : TimePartition T := by
  classical
  let d : Finset ℝ := partitionNodes π₁ ∪ partitionNodes π₂
  have hcard2 : 2 ≤ d.card := card_union_partitionNodes_ge_two π₁ π₂
  have hcard_pos : 0 < d.card := by omega
  have hd_ne : d.Nonempty := Finset.card_pos.mp hcard_pos
  have hd_mem_Icc : ∀ x ∈ d, x ∈ Icc 0 T := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact mem_Icc_of_mem_partitionNodes π₁ hx1
    · exact mem_Icc_of_mem_partitionNodes π₂ hx2
  refine
    { steps := d.card - 1
      pos_steps := by omega
      grid := fun j ↦ d.orderEmbOfFin rfl ⟨min j (d.card - 1), by omega⟩
      grid_zero := ?_
      grid_last := ?_
      strictMono := ?_ }
  · have hmin0 : (⟨min 0 (d.card - 1), by omega⟩ : Fin d.card) = ⟨0, hcard_pos⟩ := by simp
    rw [hmin0, Finset.orderEmbOfFin_zero rfl hcard_pos]
    exact le_antisymm
      (Finset.min'_le d 0 (Finset.mem_union_left _ (zero_mem_partitionNodes π₁)))
      (Finset.le_min' d hd_ne 0 fun x hx ↦ (hd_mem_Icc x hx).1)
  · have hlast : (⟨min (d.card - 1) (d.card - 1), by omega⟩ : Fin d.card) =
        ⟨d.card - 1, by omega⟩ := by simp
    rw [hlast, Finset.orderEmbOfFin_last rfl hcard_pos]
    exact le_antisymm
      (Finset.max'_le d hd_ne T fun x hx ↦ (hd_mem_Icc x hx).2)
      (Finset.le_max' d T (Finset.mem_union_left _ (last_mem_partitionNodes π₁)))
  · intro i hi j hj hij
    have hi' : min i (d.card - 1) = i := min_eq_left hi
    have hj' : min j (d.card - 1) = j := min_eq_left hj
    exact (d.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def, hi', hj', hij])

/-- `unionPartition π₁ π₂` has at least `π₁.steps` subintervals (`\bar{k}_n ≤ \widetilde{k}_n`). -/
theorem steps_le_unionPartition {T : ℝ} (π₁ π₂ : TimePartition T) :
    π₁.steps ≤ (unionPartition π₁ π₂).steps := by
  classical
  have hsub : partitionNodes π₁ ⊆ partitionNodes π₁ ∪ partitionNodes π₂ :=
    Finset.subset_union_left
  have hle := Finset.card_le_card hsub
  rw [card_partitionNodes] at hle
  change π₁.steps ≤ (partitionNodes π₁ ∪ partitionNodes π₂).card - 1
  omega

/-- `unionPartition π₁ π₂` has at most `π₁.steps + π₂.steps - 1` subintervals
(`\widetilde{k}_n ≤ \bar{k}_n + m_n - 1`, `main.tex:383`). -/
theorem unionPartition_steps_le {T : ℝ} (π₁ π₂ : TimePartition T) :
    (unionPartition π₁ π₂).steps ≤ π₁.steps + π₂.steps - 1 := by
  classical
  let d₁ := partitionNodes π₁
  let d₂ := partitionNodes π₂
  have h0 : (0 : ℝ) ∈ d₁ ∩ d₂ :=
    Finset.mem_inter.mpr ⟨zero_mem_partitionNodes π₁, zero_mem_partitionNodes π₂⟩
  have hT : T ∈ d₁ ∩ d₂ :=
    Finset.mem_inter.mpr ⟨last_mem_partitionNodes π₁, last_mem_partitionNodes π₂⟩
  have hinter : 2 ≤ (d₁ ∩ d₂).card := by
    have hpair : ({0, T} : Finset ℝ).card = 2 := Finset.card_pair π₁.pos_T.ne
    exact hpair ▸ Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr hT⟩)
  have hsum := Finset.card_union_add_card_inter d₁ d₂
  rw [card_partitionNodes, card_partitionNodes] at hsum
  have hp1 : 0 < π₁.steps := π₁.pos_steps
  have hp2 : 0 < π₂.steps := π₂.pos_steps
  change (d₁ ∪ d₂).card - 1 ≤ π₁.steps + π₂.steps - 1
  omega

/-- Every node of `π₁` appears as a node of `unionPartition π₁ π₂`. -/
theorem exists_unionPartition_grid_eq_left {T : ℝ} (π₁ π₂ : TimePartition T) {i : ℕ}
    (hi : i ≤ π₁.steps) :
    ∃ r ≤ (unionPartition π₁ π₂).steps, (unionPartition π₁ π₂).grid r = π₁.grid i := by
  classical
  let d : Finset ℝ := partitionNodes π₁ ∪ partitionNodes π₂
  have hx : π₁.grid i ∈ (d : Set ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_partitionNodes_of_le π₁ hi))
  rw [← Finset.range_orderEmbOfFin d rfl] at hx
  obtain ⟨⟨r, hr⟩, hreq⟩ := hx
  have hr_le : r ≤ d.card - 1 := by omega
  refine ⟨r, hr_le, ?_⟩
  change d.orderEmbOfFin rfl ⟨min r (d.card - 1), _⟩ = π₁.grid i
  simpa only [min_eq_left hr_le] using hreq

/-- Every node of `π₂` appears as a node of `unionPartition π₁ π₂`. -/
theorem exists_unionPartition_grid_eq_right {T : ℝ} (π₁ π₂ : TimePartition T) {i : ℕ}
    (hi : i ≤ π₂.steps) :
    ∃ r ≤ (unionPartition π₁ π₂).steps, (unionPartition π₁ π₂).grid r = π₂.grid i := by
  classical
  let d : Finset ℝ := partitionNodes π₁ ∪ partitionNodes π₂
  have hx : π₂.grid i ∈ (d : Set ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_union_right _ (mem_partitionNodes_of_le π₂ hi))
  rw [← Finset.range_orderEmbOfFin d rfl] at hx
  obtain ⟨⟨r, hr⟩, hreq⟩ := hx
  have hr_le : r ≤ d.card - 1 := by omega
  refine ⟨r, hr_le, ?_⟩
  change d.orderEmbOfFin rfl ⟨min r (d.card - 1), _⟩ = π₂.grid i
  simpa only [min_eq_left hr_le] using hreq

/-- Mesh-size inheritance `(unionPartition π₁ π₂).meshSize ≤ π₂.meshSize`. -/
theorem unionPartition_meshSize_le_right {T : ℝ} (π₁ π₂ : TimePartition T) :
    (unionPartition π₁ π₂).meshSize ≤ π₂.meshSize := by
  classical
  let πu := unionPartition π₁ π₂
  change πu.meshSize ≤ π₂.meshSize
  rw [TimePartition.meshSize_def]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  have hj_lt : j < πu.steps := Finset.mem_range.mp hj
  have hu_icc := πu.grid_mem_Icc hj_lt.le
  have hv_icc := πu.grid_mem_Icc (Nat.succ_le_of_lt hj_lt)
  have huv : πu.grid j < πu.grid (j + 1) :=
    πu.strictMono hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.lt_succ_self j)
  have hu_ico : πu.grid j ∈ Ico 0 T := ⟨hu_icc.1, huv.trans_le hv_icc.2⟩
  obtain ⟨i, ⟨hi_lt, hi_ico⟩, -⟩ := π₂.existsUnique_Ico hu_ico
  obtain ⟨m, hm_le, hm_eq⟩ := exists_unionPartition_grid_eq_right π₁ π₂ (Nat.succ_le_of_lt hi_lt)
  have hjm : j < m := by
    by_contra hmj
    push Not at hmj
    have hle : πu.grid m ≤ πu.grid j := πu.monotoneOn hm_le hj_lt.le hmj
    rw [hm_eq] at hle
    exact not_lt_of_ge hle hi_ico.2
  have hv_le : πu.grid (j + 1) ≤ π₂.grid (i + 1) := by
    rw [← hm_eq]
    exact πu.monotoneOn (Nat.succ_le_of_lt hj_lt) hm_le (Nat.succ_le_of_lt hjm)
  calc πu.grid (j + 1) - πu.grid j
      ≤ π₂.grid (i + 1) - π₂.grid i := sub_le_sub hv_le hi_ico.1
    _ ≤ π₂.meshSize := π₂.step_le_meshSize hi_lt

private noncomputable def unionIdxMap {T : ℝ} (π₁ π₂ : TimePartition T)
    (j : Fin π₁.steps) : Fin (unionPartition π₁ π₂).steps := by
  have hj1_le : j.1 + 1 ≤ π₁.steps := Nat.succ_le_of_lt j.2
  let r := (exists_unionPartition_grid_eq_left π₁ π₂ hj1_le).choose
  have hr_spec : r ≤ (unionPartition π₁ π₂).steps ∧
      (unionPartition π₁ π₂).grid r = π₁.grid (j.1 + 1) :=
    (exists_unionPartition_grid_eq_left π₁ π₂ hj1_le).choose_spec
  have hr_pos : 0 < r := by
    by_contra hr0
    have hrz : r = 0 := Nat.eq_zero_of_not_pos hr0
    have hgt : 0 < π₁.grid (j.1 + 1) := by
      rw [← π₁.grid_zero]
      exact π₁.strictMono (Nat.zero_le _) hj1_le (Nat.succ_pos _)
    have heq0 : π₁.grid (j.1 + 1) = 0 := by
      rw [← hr_spec.2, hrz, (unionPartition π₁ π₂).grid_zero]
    linarith
  exact ⟨r - 1, by omega⟩

private lemma unionPartition_grid_unionIdxMap {T : ℝ} (π₁ π₂ : TimePartition T)
    (j : Fin π₁.steps) :
    (unionPartition π₁ π₂).grid ((unionIdxMap π₁ π₂ j).1 + 1) = π₁.grid (j.1 + 1) := by
  have hj1_le : j.1 + 1 ≤ π₁.steps := Nat.succ_le_of_lt j.2
  let r := (exists_unionPartition_grid_eq_left π₁ π₂ hj1_le).choose
  have hr_spec : r ≤ (unionPartition π₁ π₂).steps ∧
      (unionPartition π₁ π₂).grid r = π₁.grid (j.1 + 1) :=
    (exists_unionPartition_grid_eq_left π₁ π₂ hj1_le).choose_spec
  have hr_pos : 0 < r := by
    by_contra hr0
    have hrz : r = 0 := Nat.eq_zero_of_not_pos hr0
    have hgt : 0 < π₁.grid (j.1 + 1) := by
      rw [← π₁.grid_zero]
      exact π₁.strictMono (Nat.zero_le _) hj1_le (Nat.succ_pos _)
    have heq0 : π₁.grid (j.1 + 1) = 0 := by
      rw [← hr_spec.2, hrz, (unionPartition π₁ π₂).grid_zero]
    linarith
  change (unionPartition π₁ π₂).grid (r - 1 + 1) = π₁.grid (j.1 + 1)
  rw [Nat.sub_add_cancel hr_pos]
  exact hr_spec.2

/-- Coordinate-extraction projection mapping the augmented information vector
`gridWienerVec W M (unionPartition π₁ π₂).steps (unionPartition π₁ π₂).grid` onto
`gridWienerVec W M π₁.steps π₁.grid` (`\bar{\mathcal{N}} \subset \widetilde{\mathcal{N}}`,
`main.tex:423`). -/
noncomputable def refineWienerVec (M : ℕ) {T : ℝ} (π₁ π₂ : TimePartition T)
    (v : Fin M × Fin (unionPartition π₁ π₂).steps → ℝ) : Fin M × Fin π₁.steps → ℝ :=
  fun p ↦ v (p.1, unionIdxMap π₁ π₂ p.2)

/-- Measurability of `refineWienerVec`. -/
theorem measurable_refineWienerVec (M : ℕ) {T : ℝ} (π₁ π₂ : TimePartition T) :
    Measurable (refineWienerVec M π₁ π₂) :=
  measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1, unionIdxMap π₁ π₂ p.2)

/-- `refineWienerVec` recovers `gridWienerVec` on `π₁` identically for every sample `ω`. -/
theorem refineWienerVec_gridWienerVec {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ) (M : ℕ) {T : ℝ}
    (π₁ π₂ : TimePartition T) (ω : Ω) :
    refineWienerVec M π₁ π₂
      (gridWienerVec W M (unionPartition π₁ π₂).steps (unionPartition π₁ π₂).grid ω) =
      gridWienerVec W M π₁.steps π₁.grid ω := by
  ext ⟨m, j⟩
  simp only [refineWienerVec, gridWienerVec_apply, unionPartition_grid_unionIdxMap]

end AugmentedPartitions

end Papers.arxiv_2303_13171
