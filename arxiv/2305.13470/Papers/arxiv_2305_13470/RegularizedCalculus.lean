module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Coeurjolly, Ismaïla Ba, and
   Achmad Choiruddin, "Regularization techniques for inhomogeneous (spatial) point processes
   intensity and conditional intensity estimation", arXiv:2305.13470 (v1, 2023-05-22),
   https://arxiv.org/abs/2305.13470v1. Original paper copyright (c) 2023 Jean-François Coeurjolly,
   Ismaïla Ba, and Achmad Choiruddin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stochastic Order, Concave $\ell_1$-KKT Variational Optimization, and Integral-Exponential Calculus

This module develops the analytical and probabilistic infrastructure needed for regularized
intensity and conditional intensity estimation in spatial point process models:

1. **Dependently-typed stochastic order**: $O_{\mathrm{P}}$ (`IsBigOInProb`) and $o_{\mathrm{P}}$
   (`IsLittleOInProb`) on sequences of varying measurable spaces $(\Omega_n, P_n)$ and varying
   seminormed spaces $E_n$, together with algebraic closure, dominance, Markov $L^2$ bounds,
   and anti-triviality lemmas.
2. **Concave sphere-domination and weighted $\ell_1$-KKT sparsity**: global maximizer existence and
   localization (`exists_and_forall_isMaxOn_lt_of_concaveOn_sphere`) for continuous concave
   objectives dominated on a sphere, active-set bounds on `weightedL1Penalty`, coordinate updates
   (`coordUpdate`), and coordinate-wise KKT zero-selection
   (`eq_zero_of_isMaxOn_sub_weightedL1Penalty`).
3. **Integral-exponential calculus**: smoothness, convexity, directional and Fréchet derivatives,
   a second-order Taylor remainder cubic bound (`abs_intExp_taylor_two_sub_le`), and a coordinate
   score mean-value bound (`abs_intExp_coord_diff_le`) for `intExp`.

## Main declarations

* `Papers.arxiv_2305_13470.IsBigOInProb`, `Papers.arxiv_2305_13470.isBigOInProb_def`,
  `Papers.arxiv_2305_13470.isBigOInProb_iff`, `Papers.arxiv_2305_13470.isBigOInProb_iff_le`
* `Papers.arxiv_2305_13470.IsLittleOInProb`, `Papers.arxiv_2305_13470.isLittleOInProb_def`,
  `Papers.arxiv_2305_13470.isLittleOInProb_iff`,
  `Papers.arxiv_2305_13470.isLittleOInProb_iff_gt`
* `Papers.arxiv_2305_13470.IsBigOInProb.of_norm_le`,
  `Papers.arxiv_2305_13470.IsLittleOInProb.of_norm_le`,
  `Papers.arxiv_2305_13470.IsBigOInProb.add`, `Papers.arxiv_2305_13470.IsLittleOInProb.add`,
  `Papers.arxiv_2305_13470.IsLittleOInProb.isBigOInProb`,
  `Papers.arxiv_2305_13470.isBigOInProb_of_deterministic`,
  `Papers.arxiv_2305_13470.isLittleOInProb_of_tendsto_zero`,
  `Papers.arxiv_2305_13470.IsBigOInProb.mul_isLittleOInProb`,
  `Papers.arxiv_2305_13470.IsBigOInProb.rpow`,
  `Papers.arxiv_2305_13470.isBigOInProb_of_integral_norm_sq_le`,
  `Papers.arxiv_2305_13470.not_isLittleOInProb_const_pos`
* `Papers.arxiv_2305_13470.lt_of_concaveOn_sphere`,
  `Papers.arxiv_2305_13470.exists_and_forall_isMaxOn_lt_of_concaveOn_sphere`
* `Papers.arxiv_2305_13470.weightedL1Penalty`,
  `Papers.arxiv_2305_13470.weightedL1Penalty_def`,
  `Papers.arxiv_2305_13470.weightedL1Penalty_apply`,
  `Papers.arxiv_2305_13470.continuous_weightedL1Penalty`,
  `Papers.arxiv_2305_13470.convexOn_weightedL1Penalty`,
  `Papers.arxiv_2305_13470.weightedL1Penalty_sub_le`
* `Papers.arxiv_2305_13470.coordUpdate`, `Papers.arxiv_2305_13470.coordUpdate_def`,
  `Papers.arxiv_2305_13470.coordUpdate_self`,
  `Papers.arxiv_2305_13470.coordUpdate_apply_same`,
  `Papers.arxiv_2305_13470.coordUpdate_apply_ne`,
  `Papers.arxiv_2305_13470.norm_coordUpdate_sub_eq`,
  `Papers.arxiv_2305_13470.hasDerivAt_penalized_coordUpdate_of_pos`,
  `Papers.arxiv_2305_13470.hasDerivAt_penalized_coordUpdate_of_neg`,
  `Papers.arxiv_2305_13470.eq_zero_of_isMaxOn_sub_weightedL1Penalty`
* `Papers.arxiv_2305_13470.intExp`, `Papers.arxiv_2305_13470.intExp_def`,
  `Papers.arxiv_2305_13470.continuous_intExp`,
  `Papers.arxiv_2305_13470.convexOn_intExp`,
  `Papers.arxiv_2305_13470.hasDerivAt_intExp_line`,
  `Papers.arxiv_2305_13470.hasDerivAt_intExp_first_deriv_line`,
  `Papers.arxiv_2305_13470.hasDerivAt_intExp_second_deriv_line`,
  `Papers.arxiv_2305_13470.hasDerivAt_intExp_coordUpdate`,
  `Papers.arxiv_2305_13470.hasFDerivAt_intExp`,
  `Papers.arxiv_2305_13470.fderiv_intExp_apply`,
  `Papers.arxiv_2305_13470.abs_intExp_taylor_two_sub_le`,
  `Papers.arxiv_2305_13470.abs_intExp_coord_diff_le`

## Source correspondence

Formalizes the stochastic-order, variational optimization, and integral-exponential calculus tools
used across Sections 3–4 (`\label{sec:low}`, `\eqref{eq:Qbullet}`,
`\eqref{eq:defest}`) and Appendix A (`\label{sec:proof}`, `\eqref{eq:Delta}`, `\eqref{eq:T1}`,
`\eqref{eq:T2}`, `\eqref{eq:derivQ}`) of `main.tex`
(`arXiv:2305.13470v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

/-! ### Dependently-Typed Stochastic Order -/

/-- Boundedness in probability (`Y n = O_P(r n)`) for a sequence of random elements taking values
in varying seminormed spaces `(E n)` over varying measure spaces `(Ω n, P n)`. -/
def IsBigOInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    (Y : (n : ℕ) → Ω n → E n) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n in atTop, (P n).real {ω | K * r n < ‖Y n ω‖} ≤ ε

/-- Convergence to zero in probability at rate `r n` (`Y n = o_P(r n)`) for a sequence of random
elements taking values in varying seminormed spaces `(E n)` over varying measure spaces
`(Ω n, P n)`. -/
def IsLittleOInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    (Y : (n : ℕ) → Ω n → E n) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ (P n).real {ω | ε * r n ≤ ‖Y n ω‖}) atTop (𝓝 0)

theorem isBigOInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    (Y : (n : ℕ) → Ω n → E n) (r : ℕ → ℝ) :
    IsBigOInProb P Y r ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ᶠ n in atTop, (P n).real {ω | K * r n < ‖Y n ω‖} ≤ ε :=
  Iff.rfl

@[simp, grind =]
theorem isBigOInProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    {Y : (n : ℕ) → Ω n → E n} {r : ℕ → ℝ} :
    IsBigOInProb P Y r ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ᶠ n in atTop, (P n).real {ω | K * r n < ‖Y n ω‖} ≤ ε :=
  Iff.rfl

theorem isLittleOInProb_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    (Y : (n : ℕ) → Ω n → E n) (r : ℕ → ℝ) :
    IsLittleOInProb P Y r ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (P n).real {ω | ε * r n ≤ ‖Y n ω‖}) atTop (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem isLittleOInProb_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    {Y : (n : ℕ) → Ω n → E n} {r : ℕ → ℝ} :
    IsLittleOInProb P Y r ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (P n).real {ω | ε * r n ≤ ‖Y n ω‖}) atTop (𝓝 0) :=
  Iff.rfl

private lemma measureReal_union_le_any {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B : Set α) :
    μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩) (measure_union_le A B)

private lemma measureReal_mono_finite {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A B : Set α} (hAB : A ⊆ B) :
    μ.real A ≤ μ.real B :=
  measureReal_mono hAB (measure_ne_top μ B)

/-- Equivalence between strict `<` and non-strict `≤` tail bounds in `IsBigOInProb` for positive
rate sequences on finite measure spaces. -/
theorem isBigOInProb_iff_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    {Y : (n : ℕ) → Ω n → E n} {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) :
    IsBigOInProb P Y r ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ᶠ n in atTop, (P n).real {ω | K * r n ≤ ‖Y n ω‖} ≤ ε := by
  constructor
  · intro h ε hε
    obtain ⟨K, hK, hbound⟩ := h ε hε
    refine ⟨2 * K, by positivity, ?_⟩
    filter_upwards [hr, hbound] with n hrn hn
    have hsub : {ω | 2 * K * r n ≤ ‖Y n ω‖} ⊆ {ω | K * r n < ‖Y n ω‖} := fun ω hω ↦ by
      have : K * r n < 2 * K * r n := by nlinarith
      exact lt_of_lt_of_le this hω
    exact (measureReal_mono_finite (P n) hsub).trans hn
  · intro h ε hε
    obtain ⟨K, hK, hbound⟩ := h ε hε
    refine ⟨K, hK, ?_⟩
    filter_upwards [hbound] with n hn
    have hsub : {ω | K * r n < ‖Y n ω‖} ⊆ {ω | K * r n ≤ ‖Y n ω‖} := fun ω hω ↦ by
      simp only [mem_ofPred] at hω ⊢
      exact le_of_lt hω
    exact (measureReal_mono_finite (P n) hsub).trans hn

/-- Equivalence between non-strict `≤` and strict `<` tail events in `IsLittleOInProb` for
positive rate sequences on finite measure spaces. -/
theorem isLittleOInProb_iff_gt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    {Y : (n : ℕ) → Ω n → E n} {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n) :
    IsLittleOInProb P Y r ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (P n).real {ω | ε * r n < ‖Y n ω‖}) atTop (𝓝 0) := by
  constructor
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono_finite (P n) fun _ hω ↦ by
        simp only [mem_ofPred] at hω ⊢
        exact le_of_lt hω
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hr] with n hrn
    refine measureReal_mono_finite (P n) fun ω hω ↦ ?_
    have : (ε / 2) * r n < ε * r n := by nlinarith
    exact lt_of_lt_of_le this hω

/-- Pointwise norm dominance preserves `IsBigOInProb`. -/
theorem IsBigOInProb.of_norm_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {E F : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    [∀ n, SeminormedAddCommGroup (F n)]
    {Y : (n : ℕ) → Ω n → E n} {Z : (n : ℕ) → Ω n → F n} {r : ℕ → ℝ}
    (hY : IsBigOInProb P Y r) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖Z n ω‖ ≤ C * ‖Y n ω‖) :
    IsBigOInProb P Z r := by
  intro ε hε
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · obtain ⟨K, hK, hbound⟩ := hY ε hε
    refine ⟨K, hK, ?_⟩
    filter_upwards [hle, hbound] with n hlen hn
    have hsub : {ω | K * r n < ‖Z n ω‖} ⊆ {ω | K * r n < ‖Y n ω‖} := fun ω hω ↦ by
      have hZ0 : ‖Z n ω‖ ≤ 0 := by simpa using hlen ω
      exact lt_of_lt_of_le hω (hZ0.trans (norm_nonneg (Y n ω)))
    exact (measureReal_mono_finite (P n) hsub).trans hn
  · obtain ⟨K, hK, hbound⟩ := hY ε hε
    refine ⟨C * K, mul_pos hCpos hK, ?_⟩
    filter_upwards [hle, hbound] with n hlen hn
    have hsub : {ω | C * K * r n < ‖Z n ω‖} ⊆ {ω | K * r n < ‖Y n ω‖} := fun ω hω ↦ by
      have : C * (K * r n) < C * ‖Y n ω‖ := by
        calc
          C * (K * r n) = C * K * r n := by ring
          _ < ‖Z n ω‖ := hω
          _ ≤ C * ‖Y n ω‖ := hlen ω
      exact lt_of_mul_lt_mul_left this hCpos.le
    exact (measureReal_mono_finite (P n) hsub).trans hn

/-- Pointwise norm dominance preserves `IsLittleOInProb`. -/
theorem IsLittleOInProb.of_norm_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {E F : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    [∀ n, SeminormedAddCommGroup (F n)]
    {Y : (n : ℕ) → Ω n → E n} {Z : (n : ℕ) → Ω n → F n} {r : ℕ → ℝ}
    (hY : IsLittleOInProb P Y r) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖Z n ω‖ ≤ C * ‖Y n ω‖) :
    IsLittleOInProb P Z r := by
  intro ε hε
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hle] with n hlen
    refine measureReal_mono_finite (P n) fun ω hω ↦ ?_
    have hZ0 : ‖Z n ω‖ ≤ 0 := by simpa using hlen ω
    exact hω.trans (hZ0.trans (norm_nonneg (Y n ω)))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hY (ε / C) (div_pos hε hCpos)) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hle] with n hlen
    refine measureReal_mono_finite (P n) fun ω hω ↦ ?_
    have : C * ((ε / C) * r n) ≤ C * ‖Y n ω‖ := by
      calc
        C * ((ε / C) * r n) = ε * r n := by field_simp
        _ ≤ ‖Z n ω‖ := hω
        _ ≤ C * ‖Y n ω‖ := hlen ω
    exact le_of_mul_le_mul_left this hCpos

/-- Sum of two `O_P(r n)` sequences is `O_P(r n)`. -/
theorem IsBigOInProb.add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    {Y Z : (n : ℕ) → Ω n → E n} {r : ℕ → ℝ}
    (hY : IsBigOInProb P Y r) (hZ : IsBigOInProb P Z r) :
    IsBigOInProb P (fun n ω ↦ Y n ω + Z n ω) r := by
  intro ε hε
  obtain ⟨K₁, hK₁, hB₁⟩ := hY (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂, hB₂⟩ := hZ (ε / 2) (half_pos hε)
  refine ⟨K₁ + K₂, add_pos hK₁ hK₂, ?_⟩
  filter_upwards [hB₁, hB₂] with n hn₁ hn₂
  have hsub :
      {ω | (K₁ + K₂) * r n < ‖Y n ω + Z n ω‖} ⊆
        {ω | K₁ * r n < ‖Y n ω‖} ∪ {ω | K₂ * r n < ‖Z n ω‖} := by
    intro ω hω
    by_contra hmem
    simp only [mem_union, mem_ofPred, not_or, not_lt] at hmem
    have hle : ‖Y n ω + Z n ω‖ ≤ (K₁ + K₂) * r n :=
      (norm_add_le (Y n ω) (Z n ω)).trans (by linarith)
    exact not_lt_of_ge hle hω
  calc
    (P n).real {ω | (K₁ + K₂) * r n < ‖Y n ω + Z n ω‖} ≤
        (P n).real ({ω | K₁ * r n < ‖Y n ω‖} ∪ {ω | K₂ * r n < ‖Z n ω‖}) :=
      measureReal_mono_finite (P n) hsub
    _ ≤ (P n).real {ω | K₁ * r n < ‖Y n ω‖} + (P n).real {ω | K₂ * r n < ‖Z n ω‖} :=
      measureReal_union_le_any (P n) _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hn₁ hn₂
    _ = ε := add_halves ε

/-- Sum of two `o_P(r n)` sequences is `o_P(r n)`. -/
theorem IsLittleOInProb.add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    {Y Z : (n : ℕ) → Ω n → E n} {r : ℕ → ℝ}
    (hY : IsLittleOInProb P Y r) (hZ : IsLittleOInProb P Z r) :
    IsLittleOInProb P (fun n ω ↦ Y n ω + Z n ω) r := by
  intro ε hε
  have hsum :
      Tendsto (fun n ↦ (P n).real {ω | (ε / 2) * r n ≤ ‖Y n ω‖} +
        (P n).real {ω | (ε / 2) * r n ≤ ‖Z n ω‖}) atTop (𝓝 (0 + 0)) :=
    (hY (ε / 2) (half_pos hε)).add (hZ (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hsub :
      {ω | ε * r n ≤ ‖Y n ω + Z n ω‖} ⊆
        {ω | (ε / 2) * r n ≤ ‖Y n ω‖} ∪ {ω | (ε / 2) * r n ≤ ‖Z n ω‖} := by
    intro ω hω
    by_contra hmem
    simp only [mem_union, mem_ofPred, not_or, not_le] at hmem
    have hlt : ‖Y n ω + Z n ω‖ < ε * r n :=
      (norm_add_le (Y n ω) (Z n ω)).trans_lt (by linarith)
    exact not_le_of_gt hlt hω
  exact (measureReal_mono_finite (P n) hsub).trans (measureReal_union_le_any (P n) _ _)

/-- Every `o_P(r n)` sequence on finite measure spaces is `O_P(r n)`. -/
theorem IsLittleOInProb.isBigOInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    {Y : (n : ℕ) → Ω n → E n} {r : ℕ → ℝ}
    (hY : IsLittleOInProb P Y r) :
    IsBigOInProb P Y r := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  have hle : ∀ᶠ n in atTop, (P n).real {ω | 1 * r n ≤ ‖Y n ω‖} ≤ ε :=
    (hY 1 one_pos).eventually (Iic_mem_nhds hε)
  filter_upwards [hle] with n hn
  exact (measureReal_mono_finite (P n) fun _ hω ↦ by
    simp only [mem_ofPred] at hω ⊢
    exact le_of_lt hω).trans hn

/-- Deterministic big-O sequences are `O_P`. -/
theorem isBigOInProb_of_deterministic {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {c r : ℕ → ℝ}
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |c n| ≤ C * r n) :
    IsBigOInProb P (fun n _ ↦ c n) r := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with n hn
  have hemp : {ω : Ω n | C * r n < ‖c n‖} = ∅ := by
    ext ω
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_lt, Real.norm_eq_abs]
    exact hn
  rw [hemp, measureReal_empty]
  exact hε.le

/-- Deterministic little-o sequences with positive rates are `o_P`. -/
theorem isLittleOInProb_of_tendsto_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) {c r : ℕ → ℝ}
    (hc : Tendsto (fun n ↦ |c n| / r n) atTop (𝓝 0)) (hr : ∀ᶠ n in atTop, 0 < r n) :
    IsLittleOInProb P (fun n _ ↦ c n) r := by
  intro ε hε
  have hlt : ∀ᶠ n in atTop, |c n| / r n < ε := hc.eventually (gt_mem_nhds hε)
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [hlt, hr] with n hcn hrn
  have hemp : {ω : Ω n | ε * r n ≤ ‖c n‖} = ∅ := by
    ext ω
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_le, Real.norm_eq_abs]
    exact (div_lt_iff₀ hrn).mp hcn
  rw [hemp, measureReal_empty]

/-- Product of an `O_P(r₁ n)` scalar sequence and an `o_P(r₂ n)` scalar sequence is
`o_P(r₁ n * r₂ n)`. -/
theorem IsBigOInProb.mul_isLittleOInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {Y Z : (n : ℕ) → Ω n → ℝ} {r₁ r₂ : ℕ → ℝ}
    (hY : IsBigOInProb P Y r₁) (hZ : IsLittleOInProb P Z r₂)
    (hr₁ : ∀ᶠ n in atTop, 0 < r₁ n) :
    IsLittleOInProb P (fun n ω ↦ Y n ω * Z n ω) (fun n ↦ r₁ n * r₂ n) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨K, hK, hB⟩ := hY (δ / 2) (half_pos hδ)
  have hZ_ev : ∀ᶠ n in atTop, (P n).real {ω | (ε / K) * r₂ n ≤ ‖Z n ω‖} < δ / 2 :=
    (hZ (ε / K) (div_pos hε hK)).eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.and (hZ_ev.and hr₁))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hYn, hZn, hr₁n⟩
  have hsub :
      {ω | ε * (r₁ n * r₂ n) ≤ ‖Y n ω * Z n ω‖} ⊆
        {ω | K * r₁ n < ‖Y n ω‖} ∪ {ω | (ε / K) * r₂ n ≤ ‖Z n ω‖} := by
    intro ω hω
    by_contra hmem
    simp only [mem_union, mem_ofPred, not_or, not_lt, not_le, Real.norm_eq_abs] at hmem
    have h1 : |Y n ω| ≤ K * r₁ n := hmem.1
    have h2 : |Z n ω| < (ε / K) * r₂ n := hmem.2
    have hpos : 0 < K * r₁ n := mul_pos hK hr₁n
    have hprod : |Y n ω * Z n ω| < ε * (r₁ n * r₂ n) := by
      calc
        |Y n ω * Z n ω| = |Y n ω| * |Z n ω| := abs_mul _ _
        _ ≤ (K * r₁ n) * |Z n ω| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ < (K * r₁ n) * ((ε / K) * r₂ n) := mul_lt_mul_of_pos_left h2 hpos
        _ = ε * (r₁ n * r₂ n) := by field_simp
    exact not_le_of_gt hprod (by simpa [Real.norm_eq_abs] using hω)
  have hle :
      (P n).real {ω | ε * (r₁ n * r₂ n) ≤ ‖Y n ω * Z n ω‖} < δ :=
    calc
      (P n).real {ω | ε * (r₁ n * r₂ n) ≤ ‖Y n ω * Z n ω‖} ≤
          (P n).real ({ω | K * r₁ n < ‖Y n ω‖} ∪ {ω | (ε / K) * r₂ n ≤ ‖Z n ω‖}) :=
        measureReal_mono_finite (P n) hsub
      _ ≤ (P n).real {ω | K * r₁ n < ‖Y n ω‖} +
          (P n).real {ω | (ε / K) * r₂ n ≤ ‖Z n ω‖} :=
        measureReal_union_le_any (P n) _ _
      _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hYn hZn
      _ = δ := add_halves δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hle

/-- Positive real power preserves `IsBigOInProb` for absolute values on positive rate sequences. -/
theorem IsBigOInProb.rpow {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} {Y : (n : ℕ) → Ω n → ℝ} {r : ℕ → ℝ}
    (hY : IsBigOInProb P Y r) {γ : ℝ} (hγ : 0 < γ) (hr : ∀ᶠ n in atTop, 0 < r n) :
    IsBigOInProb P (fun n ω ↦ |Y n ω| ^ γ) (fun n ↦ r n ^ γ) := by
  intro ε hε
  obtain ⟨K, hK, hbound⟩ := hY ε hε
  refine ⟨K ^ γ, Real.rpow_pos_of_pos hK γ, ?_⟩
  filter_upwards [hr, hbound] with n hrn hn
  have heq : {ω | K ^ γ * r n ^ γ < ‖|Y n ω| ^ γ‖} = {ω | K * r n < ‖Y n ω‖} := by
    ext ω
    simp only [mem_ofPred, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [← Real.mul_rpow hK.le hrn.le,
      Real.rpow_lt_rpow_iff (mul_nonneg hK.le hrn.le) (abs_nonneg _) hγ]
  rw [heq]
  exact hn

/-- Markov/Chebyshev $L^2$ criterion for `IsBigOInProb`: if the second moments of `‖Y n‖` are
eventually bounded by `C * (r n) ^ 2` with `0 < r n`, then `Y n = O_P(r n)`. -/
theorem isBigOInProb_of_integral_norm_sq_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)]
    {Y : (n : ℕ) → Ω n → E n} {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖Y n ω‖ ^ 2) (P n))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∫ ω, ‖Y n ω‖ ^ 2 ∂(P n) ≤ C * r n ^ 2) :
    IsBigOInProb P Y r := by
  intro ε hε
  obtain ⟨C, hC, hCbound⟩ := hbound
  let K := Real.sqrt ((C + 1) / ε)
  have hKpos : 0 < K := Real.sqrt_pos.mpr (div_pos (by linarith) hε)
  refine ⟨K, hKpos, ?_⟩
  filter_upwards [hr, hint, hCbound] with n hrn hintn hCn
  have hsub : {ω | K * r n < ‖Y n ω‖} ⊆ {ω | (K * r n) ^ 2 ≤ ‖Y n ω‖ ^ 2} := fun ω hω ↦ by
    simp only [mem_ofPred] at hω ⊢
    have hnonneg : 0 ≤ K * r n := mul_nonneg hKpos.le hrn.le
    exact sq_le_sq' (by linarith [norm_nonneg (Y n ω)]) hω.le
  have hmarkov :
      (K * r n) ^ 2 * (P n).real {ω | (K * r n) ^ 2 ≤ ‖Y n ω‖ ^ 2} ≤
        ∫ ω, ‖Y n ω‖ ^ 2 ∂(P n) :=
    mul_meas_ge_le_integral_of_nonneg (μ := P n)
      (Eventually.of_forall fun ω ↦ sq_nonneg (‖Y n ω‖)) hintn ((K * r n) ^ 2)
  have hKsq : (K * r n) ^ 2 = ((C + 1) / ε) * r n ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hε.le)]
  have hpos : 0 < ((C + 1) / ε) * r n ^ 2 :=
    mul_pos (div_pos (by linarith) hε) (sq_pos_of_pos hrn)
  have hm_le : (P n).real {ω | (K * r n) ^ 2 ≤ ‖Y n ω‖ ^ 2} ≤ ε := by
    have h1 : (((C + 1) / ε) * r n ^ 2) * (P n).real {ω | (K * r n) ^ 2 ≤ ‖Y n ω‖ ^ 2} ≤
        C * r n ^ 2 := by
      rw [← hKsq]
      exact hmarkov.trans hCn
    have h2 : (P n).real {ω | (K * r n) ^ 2 ≤ ‖Y n ω‖ ^ 2} ≤ (C * r n ^ 2) /
        (((C + 1) / ε) * r n ^ 2) := (le_div_iff₀' hpos).mpr h1
    have h3 : (C * r n ^ 2) / (((C + 1) / ε) * r n ^ 2) ≤ ε := by
      have hr2 : r n ^ 2 ≠ 0 := (sq_pos_of_pos hrn).ne'
      rw [show (C * r n ^ 2) / (((C + 1) / ε) * r n ^ 2) = C * ε / (C + 1) by
        field_simp]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    exact h2.trans h3
  exact (measureReal_mono_finite (P n) hsub).trans hm_le

/-- A strictly positive constant cannot be `o_P(1)` under probability measures. -/
theorem not_isLittleOInProb_const_pos {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {c : ℝ} (hc : 0 < c) :
    ¬ IsLittleOInProb P (fun _ _ ↦ c) (fun _ ↦ 1) := by
  intro h
  have ht := h (c / 2) (half_pos hc)
  have heq : (fun n ↦ (P n).real {ω | (c / 2) * (1 : ℝ) ≤ ‖c‖}) = fun _ ↦ (1 : ℝ) := by
    ext n
    have huniv : {ω : Ω n | (c / 2) * (1 : ℝ) ≤ ‖c‖} = univ := by
      ext ω
      simp only [mem_ofPred, mem_univ, iff_true, Real.norm_eq_abs, abs_of_pos hc]
      linarith
    rw [huniv]
    simp [Measure.real]
  change Tendsto (fun n ↦ (P n).real {ω | (c / 2) * (1 : ℝ) ≤ ‖c‖}) atTop (𝓝 0) at ht
  rw [heq, tendsto_const_nhds_iff] at ht
  norm_num at ht

/-! ### Concave Sphere-Domination & Weighted $\ell_1$-KKT Sparsity -/

/-- If a concave function on `EuclideanSpace ℝ (Fin p)` is strictly smaller on the sphere of radius
`δ > 0` around `β₀` than at `β₀`, then it is strictly smaller at every point of distance `≥ δ` from
`β₀`. -/
theorem lt_of_concaveOn_sphere {p : ℕ} {Q : EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀ : EuclideanSpace ℝ (Fin p)} {δ : ℝ} (hδ : 0 < δ)
    (hQ_conc : ConcaveOn ℝ univ Q)
    (hsphere : ∀ β : EuclideanSpace ℝ (Fin p), ‖β - β₀‖ = δ → Q β < Q β₀)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : δ ≤ ‖β - β₀‖) :
    Q β < Q β₀ := by
  have hnorm_pos : 0 < ‖β - β₀‖ := hδ.trans_le hβ
  set t : ℝ := δ / ‖β - β₀‖
  have ht_pos : 0 < t := div_pos hδ hnorm_pos
  have ht_le : t ≤ 1 := (div_le_one hnorm_pos).mpr hβ
  set β' : EuclideanSpace ℝ (Fin p) := (1 - t) • β₀ + t • β
  have hβ'_sub : β' - β₀ = t • (β - β₀) := by
    simp only [β']
    module
  have hnorm_β' : ‖β' - β₀‖ = δ := by
    rw [hβ'_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]
    field_simp
  have hlt : Q β' < Q β₀ := hsphere β' hnorm_β'
  have hconc := hQ_conc.2 (mem_univ β₀) (mem_univ β) (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
  have hcomb : (1 - t) * Q β₀ + t * Q β < Q β₀ := hconc.trans_lt hlt
  have htmul : t * Q β < t * Q β₀ := by linarith
  exact lt_of_mul_lt_mul_left htmul ht_pos.le

/-- Any continuous concave objective on `EuclideanSpace ℝ (Fin p)` strictly dominated on the sphere
of radius `δ > 0` around `β₀` attains a global maximum, and every global maximizer lies strictly
inside the open ball of radius `δ` around `β₀`. -/
theorem exists_and_forall_isMaxOn_lt_of_concaveOn_sphere {p : ℕ}
    {Q : EuclideanSpace ℝ (Fin p) → ℝ} {β₀ : EuclideanSpace ℝ (Fin p)} {δ : ℝ} (hδ : 0 < δ)
    (hQ_cont : Continuous Q) (hQ_conc : ConcaveOn ℝ univ Q)
    (hsphere : ∀ β : EuclideanSpace ℝ (Fin p), ‖β - β₀‖ = δ → Q β < Q β₀) :
    (∃ β_hat : EuclideanSpace ℝ (Fin p), IsMaxOn Q univ β_hat) ∧
      (∀ β_hat : EuclideanSpace ℝ (Fin p), IsMaxOn Q univ β_hat → ‖β_hat - β₀‖ < δ) := by
  constructor
  · obtain ⟨β_hat, hβ_hat_mem, hβ_hat_max⟩ :=
      (isCompact_closedBall β₀ δ).exists_isMaxOn ⟨β₀, Metric.mem_closedBall_self hδ.le⟩
        hQ_cont.continuousOn
    refine ⟨β_hat, fun β _ ↦ ?_⟩
    by_cases hdist : ‖β - β₀‖ ≤ δ
    · exact hβ_hat_max (by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist)
    · have hlt := lt_of_concaveOn_sphere hδ hQ_conc hsphere (not_le.mp hdist).le
      exact hlt.le.trans (hβ_hat_max (Metric.mem_closedBall_self hδ.le))
  · intro β_hat hmax
    by_contra hnot
    have hlt := lt_of_concaveOn_sphere hδ hQ_conc hsphere (not_lt.mp hnot)
    exact not_le_of_gt hlt (hmax (mem_univ β₀))

/-- Weighted $\ell_1$ penalty `∑ j, τ j * |β j|` on `EuclideanSpace ℝ (Fin p)`. -/
@[expose]
def weightedL1Penalty {p : ℕ} (τ : Fin p → ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j : Fin p, τ j * |β j|

theorem weightedL1Penalty_def {p : ℕ} (τ : Fin p → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    weightedL1Penalty τ β = ∑ j : Fin p, τ j * |β j| :=
  rfl

@[simp, grind =]
theorem weightedL1Penalty_apply {p : ℕ} (τ : Fin p → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    weightedL1Penalty τ β = ∑ j : Fin p, τ j * |β j| :=
  rfl

/-- Continuity of the weighted $\ell_1$ penalty. -/
theorem continuous_weightedL1Penalty {p : ℕ} (τ : Fin p → ℝ) :
    Continuous (weightedL1Penalty τ) := by
  rw [show weightedL1Penalty τ = fun β ↦ ∑ j : Fin p, τ j * |β j| from rfl]
  refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
  exact continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j)

/-- Convexity of the weighted $\ell_1$ penalty when all weights are nonnegative. -/
theorem convexOn_weightedL1Penalty {p : ℕ} {τ : Fin p → ℝ} (hτ : ∀ j, 0 ≤ τ j) :
    ConvexOn ℝ univ (weightedL1Penalty τ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [weightedL1Penalty_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have htri : |a * x j + b * y j| ≤ a * |x j| + b * |y j| := by
    calc
      |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmul := mul_le_mul_of_nonneg_left htri (hτ j)
  linarith

/-- Active-set Lipschitz upper bound for differences of weighted $\ell_1$ penalties when the
reference vector `β₀` vanishes on the first `p - s` coordinates and active weights are bounded by
`a`. -/
theorem weightedL1Penalty_sub_le {p s : ℕ} {τ : Fin p → ℝ} (hτ : ∀ j, 0 ≤ τ j)
    {β₀ k : EuclideanSpace ℝ (Fin p)} {a : ℝ} (ha : 0 ≤ a) (hs : s ≤ p)
    (hzero : ∀ j : Fin p, j.1 < p - s → β₀ j = 0)
    (hbound : ∀ j : Fin p, p - s ≤ j.1 → τ j ≤ a) :
    weightedL1Penalty τ β₀ - weightedL1Penalty τ (β₀ + k) ≤ a * Real.sqrt s * ‖k‖ := by
  let S : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ p - s ≤ j.1)
  have hpen :
      weightedL1Penalty τ β₀ - weightedL1Penalty τ (β₀ + k) ≤ ∑ j ∈ S, a * |k j| := by
    rw [weightedL1Penalty_def, weightedL1Penalty_def, ← Finset.sum_sub_distrib]
    calc
      ∑ j : Fin p, (τ j * |β₀ j| - τ j * |(β₀ + k) j|) =
          ∑ j : Fin p, τ j * (|β₀ j| - |β₀ j + k j|) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [PiLp.add_apply]
        ring
      _ ≤ ∑ j : Fin p, if p - s ≤ j.1 then a * |k j| else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hj
        · have hdiff : |β₀ j| - |β₀ j + k j| ≤ |k j| := by
            have := abs_sub_abs_le_abs_sub (β₀ j) (β₀ j + k j)
            rw [show β₀ j - (β₀ j + k j) = -k j by ring, abs_neg] at this
            exact this
          calc
            τ j * (|β₀ j| - |β₀ j + k j|) ≤ τ j * |k j| :=
              mul_le_mul_of_nonneg_left hdiff (hτ j)
            _ ≤ a * |k j| := mul_le_mul_of_nonneg_right (hbound j hj) (abs_nonneg _)
        · have hβ₀ : β₀ j = 0 := hzero j (not_le.mp hj)
          rw [hβ₀, abs_zero, zero_add, zero_sub, mul_neg]
          exact neg_nonpos.mpr (mul_nonneg (hτ j) (abs_nonneg _))
      _ = ∑ j ∈ S, a * |k j| := by
        simp [S, Finset.sum_filter]
  have hcard : S.card ≤ s := by
    have himg : S.image Fin.val ⊆ Finset.Ico (p - s) p := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      exact Finset.mem_Ico.mpr ⟨hj.2, j.2⟩
    calc
      S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.Ico (p - s) p).card := Finset.card_le_card himg
      _ = p - (p - s) := Nat.card_Ico _ _
      _ = s := Nat.sub_sub_self hs
  have hcs : ∑ j ∈ S, |k j| ≤ Real.sqrt s * ‖k‖ := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j ↦ |k j|)
    have hsq_le : (∑ j ∈ S, |k j|) ^ 2 ≤ (s : ℝ) * ‖k‖ ^ 2 := by
      calc
        (∑ j ∈ S, |k j|) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, |k j| ^ 2 := hsq
        _ ≤ (s : ℝ) * ∑ j ∈ S, |k j| ^ 2 := by
          gcongr
        _ ≤ (s : ℝ) * ∑ j : Fin p, (k j) ^ 2 := by
          gcongr
          calc
            ∑ j ∈ S, |k j| ^ 2 = ∑ j ∈ S, (k j) ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ sq_abs (k j)
            _ ≤ ∑ j : Fin p, (k j) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = (s : ℝ) * ‖k‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    have hsqrt : ∑ j ∈ S, |k j| ≤ Real.sqrt ((s : ℝ) * ‖k‖ ^ 2) :=
      Real.le_sqrt_of_sq_le hsq_le
    rwa [Real.sqrt_mul (Nat.cast_nonneg s), Real.sqrt_sq (norm_nonneg k)] at hsqrt
  calc
    weightedL1Penalty τ β₀ - weightedL1Penalty τ (β₀ + k) ≤ ∑ j ∈ S, a * |k j| := hpen
    _ = a * ∑ j ∈ S, |k j| := (Finset.mul_sum S (fun j ↦ |k j|) a).symm
    _ ≤ a * (Real.sqrt s * ‖k‖) := mul_le_mul_of_nonneg_left hcs ha
    _ = a * Real.sqrt s * ‖k‖ := by ring

/-- Coordinate update of a vector `β : EuclideanSpace ℝ (Fin p)` at index `j` to value `t`. -/
@[expose]
def coordUpdate {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) (t : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (Function.update β.ofLp j t)

theorem coordUpdate_def {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) (t : ℝ) :
    coordUpdate β j t = WithLp.toLp 2 (Function.update β.ofLp j t) :=
  rfl

@[simp]
theorem coordUpdate_self {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    coordUpdate β j (β j) = β := by
  ext i
  simp [coordUpdate_def]

@[simp]
theorem coordUpdate_apply_same {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) (t : ℝ) :
    coordUpdate β j t j = t := by
  simp [coordUpdate_def]

@[simp]
theorem coordUpdate_apply_ne {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) {i j : Fin p} (hi : i ≠ j)
    (t : ℝ) : coordUpdate β j t i = β i := by
  simp [coordUpdate_def, hi]

@[simp]
theorem norm_coordUpdate_sub_eq {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) (t : ℝ) :
    ‖coordUpdate β j t - β‖ = |t - β j| := by
  classical
  rw [EuclideanSpace.norm_eq]
  have hsum :
      ∑ i : Fin p, ‖(coordUpdate β j t - β) i‖ ^ 2 = (t - β j) ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp [Real.norm_eq_abs]
    · intro i _ hi
      simp [hi]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum, Real.sqrt_sq_eq_abs]

private lemma coordUpdate_eq_add_smul {p : ℕ} (β : EuclideanSpace ℝ (Fin p)) (j : Fin p)
    (t : ℝ) :
    coordUpdate β j t = β + (t - β j) • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
  classical
  ext i
  by_cases hi : i = j
  · subst hi
    simp
  · simp [hi]

private lemma hasDerivAt_weightedL1Penalty_coordUpdate_of_pos {p : ℕ} (τ : Fin p → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ weightedL1Penalty τ (coordUpdate β j s)) (τ j) t := by
  have hsum :
      HasDerivAt (fun s ↦ ∑ i : Fin p, τ i * |coordUpdate β j s i|) (τ j) t := by
    have hterm :
        ∀ i ∈ (Finset.univ : Finset (Fin p)),
          HasDerivAt (fun s ↦ τ i * |coordUpdate β j s i|) (if i = j then τ j else 0) t := by
      intro i _
      by_cases hi : i = j
      · subst hi
        simp only [coordUpdate_apply_same, ↓reduceIte]
        simpa only [mul_one] using (hasDerivAt_abs_pos ht).const_mul (τ i)
      · simp only [coordUpdate_apply_ne β hi, hi, ↓reduceIte]
        exact hasDerivAt_const t (τ i * |β i|)
    simpa [Finset.sum_ite_eq'] using HasDerivAt.fun_sum hterm
  simpa [weightedL1Penalty_def] using hsum

private lemma hasDerivAt_weightedL1Penalty_coordUpdate_of_neg {p : ℕ} (τ : Fin p → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun s ↦ weightedL1Penalty τ (coordUpdate β j s)) (-τ j) t := by
  have hsum :
      HasDerivAt (fun s ↦ ∑ i : Fin p, τ i * |coordUpdate β j s i|) (-τ j) t := by
    have hterm :
        ∀ i ∈ (Finset.univ : Finset (Fin p)),
          HasDerivAt (fun s ↦ τ i * |coordUpdate β j s i|) (if i = j then -τ j else 0) t := by
      intro i _
      by_cases hi : i = j
      · subst hi
        simp only [coordUpdate_apply_same, ↓reduceIte]
        simpa only [mul_neg, mul_one] using (hasDerivAt_abs_neg ht).const_mul (τ i)
      · simp only [coordUpdate_apply_ne β hi, hi, ↓reduceIte]
        exact hasDerivAt_const t (τ i * |β i|)
    simpa [Finset.sum_ite_eq'] using HasDerivAt.fun_sum hterm
  simpa [weightedL1Penalty_def] using hsum

/-- Coordinate derivative of the $\ell_1$-penalized objective on the positive half-line. -/
theorem hasDerivAt_penalized_coordUpdate_of_pos {p : ℕ} (ℓ : EuclideanSpace ℝ (Fin p) → ℝ)
    (μ : ℝ) (τ : Fin p → ℝ) (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) {t dj : ℝ}
    (ht : 0 < t) (hℓ : HasDerivAt (fun s ↦ ℓ (coordUpdate β j s)) dj t) :
    HasDerivAt
      (fun s ↦ μ⁻¹ * ℓ (coordUpdate β j s) - weightedL1Penalty τ (coordUpdate β j s))
      (μ⁻¹ * dj - τ j) t :=
  (hℓ.const_mul μ⁻¹).fun_sub (hasDerivAt_weightedL1Penalty_coordUpdate_of_pos τ β j ht)

/-- Coordinate derivative of the $\ell_1$-penalized objective on the negative half-line. -/
theorem hasDerivAt_penalized_coordUpdate_of_neg {p : ℕ} (ℓ : EuclideanSpace ℝ (Fin p) → ℝ)
    (μ : ℝ) (τ : Fin p → ℝ) (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) {t dj : ℝ}
    (ht : t < 0) (hℓ : HasDerivAt (fun s ↦ ℓ (coordUpdate β j s)) dj t) :
    HasDerivAt
      (fun s ↦ μ⁻¹ * ℓ (coordUpdate β j s) - weightedL1Penalty τ (coordUpdate β j s))
      (μ⁻¹ * dj + τ j) t := by
  simpa [sub_neg_eq_add] using
    (hℓ.const_mul μ⁻¹).fun_sub (hasDerivAt_weightedL1Penalty_coordUpdate_of_neg τ β j ht)

/-- KKT coordinate sparsity lemma: at a global maximizer `β_hat` of `μ⁻¹ * ℓ β -
weightedL1Penalty τ β`, if the `j`-th coordinate partial derivative `dj` of `ℓ` satisfies
`|dj| < μ * τ j`, then `β_hat j = 0`. -/
theorem eq_zero_of_isMaxOn_sub_weightedL1Penalty {p : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin p) → ℝ} {μ : ℝ} (hμ : 0 < μ) {τ : Fin p → ℝ}
    {β_hat : EuclideanSpace ℝ (Fin p)}
    (hmax : IsMaxOn (fun β ↦ μ⁻¹ * ℓ β - weightedL1Penalty τ β) univ β_hat)
    (j : Fin p) {dj : ℝ} (hℓ : HasDerivAt (fun t ↦ ℓ (coordUpdate β_hat j t)) dj (β_hat j))
    (hstrict : |dj| < μ * τ j) :
    β_hat j = 0 := by
  by_contra hne
  let φ : ℝ → ℝ :=
    fun t ↦ μ⁻¹ * ℓ (coordUpdate β_hat j t) - weightedL1Penalty τ (coordUpdate β_hat j t)
  have hloc : IsLocalMax φ (β_hat j) := by
    refine Eventually.of_forall fun t ↦ ?_
    simpa [φ, coordUpdate_self] using hmax (mem_univ (coordUpdate β_hat j t))
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hzero := hloc.hasDerivAt_eq_zero
      (hasDerivAt_penalized_coordUpdate_of_neg ℓ μ τ β_hat j hneg hℓ)
    have hdj : -dj = μ * τ j := by
      have : μ⁻¹ * dj = -τ j := by linarith
      calc
        -dj = -(μ * (μ⁻¹ * dj)) := by field_simp [hμ.ne']
        _ = -(μ * -τ j) := by rw [this]
        _ = μ * τ j := by ring
    exact not_le_of_gt hstrict (hdj ▸ neg_le_abs dj)
  · have hzero := hloc.hasDerivAt_eq_zero
      (hasDerivAt_penalized_coordUpdate_of_pos ℓ μ τ β_hat j hpos hℓ)
    have hdj : dj = μ * τ j := by
      have : μ⁻¹ * dj = τ j := by linarith
      calc
        dj = μ * (μ⁻¹ * dj) := by field_simp [hμ.ne']
        _ = μ * τ j := by rw [this]
    exact not_le_of_gt hstrict (hdj ▸ le_abs_self dj)

/-! ### Integral-Exponential Calculus, Taylor Bound, and Score MVT -/

/-- Integral of the exponential linear form `∫ u, Real.exp ⟪β, z u⟫_ℝ ∂ν`. -/
@[expose]
def intExp {U : Type*} [MeasurableSpace U] (ν : Measure U) {p : ℕ}
    (z : U → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ u, Real.exp ⟪β, z u⟫_ℝ ∂ν

theorem intExp_def {U : Type*} [MeasurableSpace U] (ν : Measure U) {p : ℕ}
    (z : U → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) :
    intExp ν z β = ∫ u, Real.exp ⟪β, z u⟫_ℝ ∂ν :=
  rfl

private lemma measurable_inner_const {U : Type*} [MeasurableSpace U] {p : ℕ}
    {z : U → EuclideanSpace ℝ (Fin p)} (hz_meas : Measurable z) (v : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun u ↦ ⟪v, z u⟫_ℝ) :=
  (continuous_const.inner continuous_id).measurable.comp hz_meas

private lemma integrable_mul_exp {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    {w : U → ℝ} (hw_meas : Measurable w) (hw_bdd : ∃ C : ℝ, ∀ u, |w u| ≤ C)
    (β : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun u ↦ w u * Real.exp ⟪β, z u⟫_ℝ) ν := by
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  obtain ⟨C, hwC⟩ := hw_bdd
  have hm : AEStronglyMeasurable (fun u ↦ w u * Real.exp ⟪β, z u⟫_ℝ) ν :=
    (hw_meas.mul (Real.continuous_exp.measurable.comp
      (measurable_inner_const hz_meas β))).aestronglyMeasurable
  refine Integrable.of_bound hm (max C 0 * Real.exp (‖β‖ * B)) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul ((hwC u).trans (le_max_left C 0)) ?_ (Real.exp_pos _).le (le_max_right C 0)
  exact Real.exp_le_exp.mpr ((real_inner_le_norm β (z u)).trans
    (mul_le_mul_of_nonneg_left (hzB u) (norm_nonneg β)))

private lemma hasDerivAt_integral_mul_exp_line {U : Type*} [MeasurableSpace U]
    (ν : Measure U) [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    {w : U → ℝ} (hw_meas : Measurable w) (hw_bdd : ∃ C : ℝ, ∀ u, |w u| ≤ C)
    (β k : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ u, w u * Real.exp ⟪β + s • k, z u⟫_ℝ ∂ν)
      (∫ u, (w u * ⟪k, z u⟫_ℝ) * Real.exp ⟪β + t • k, z u⟫_ℝ ∂ν) t := by
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  obtain ⟨C, hwC⟩ := hw_bdd
  let F : ℝ → U → ℝ := fun s u ↦ w u * Real.exp ⟪β + s • k, z u⟫_ℝ
  let F' : ℝ → U → ℝ := fun s u ↦ (w u * ⟪k, z u⟫_ℝ) * Real.exp ⟪β + s • k, z u⟫_ℝ
  let M : ℝ := (max C 0 * (‖k‖ * B)) * Real.exp ((‖β‖ + (|t| + 1) * ‖k‖) * B)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) ν :=
    Eventually.of_forall fun s ↦
      (hw_meas.mul (Real.continuous_exp.measurable.comp
        (measurable_inner_const hz_meas (β + s • k)))).aestronglyMeasurable
  have hF_int : Integrable (F t) ν :=
    integrable_mul_exp ν hz_meas ⟨B, hB, hzB⟩ hw_meas ⟨C, hwC⟩ (β + t • k)
  have hF'_meas : AEStronglyMeasurable (F' t) ν :=
    ((hw_meas.mul (measurable_inner_const hz_meas k)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_inner_const hz_meas (β + t • k)))).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂ν, ∀ s ∈ Metric.ball t 1, ‖F' s u‖ ≤ M := by
    refine Eventually.of_forall fun u s hs ↦ ?_
    have hs_abs : |s| ≤ |t| + 1 := by
      have hst : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      calc
        |s| = |(s - t) + t| := by ring_nf
        _ ≤ |s - t| + |t| := abs_add_le _ _
        _ ≤ |t| + 1 := by linarith
    have hnorm_lin : ‖β + s • k‖ ≤ ‖β‖ + (|t| + 1) * ‖k‖ := by
      calc
        ‖β + s • k‖ ≤ ‖β‖ + ‖s • k‖ := norm_add_le _ _
        _ = ‖β‖ + |s| * ‖k‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖β‖ + (|t| + 1) * ‖k‖ := by gcongr
    have hinner_exp : Real.exp ⟪β + s • k, z u⟫_ℝ ≤ Real.exp ((‖β‖ + (|t| + 1) * ‖k‖) * B) := by
      refine Real.exp_le_exp.mpr ((real_inner_le_norm (β + s • k) (z u)).trans ?_)
      exact mul_le_mul hnorm_lin (hzB u) (norm_nonneg (z u)) (by positivity)
    have hwk : |w u * ⟪k, z u⟫_ℝ| ≤ max C 0 * (‖k‖ * B) := by
      rw [abs_mul]
      exact mul_le_mul ((hwC u).trans (le_max_left C 0))
        ((abs_real_inner_le_norm k (z u)).trans (mul_le_mul_of_nonneg_left (hzB u) (norm_nonneg k)))
        (abs_nonneg _) (le_max_right C 0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hwk hinner_exp (Real.exp_pos _).le (by positivity)
  have h_diff : ∀ᵐ u ∂ν, ∀ s ∈ Metric.ball t 1, HasDerivAt (F · u) (F' s u) s := by
    refine Eventually.of_forall fun u s _ ↦ ?_
    have hlin : HasDerivAt (fun r ↦ ⟪β, z u⟫_ℝ + r * ⟪k, z u⟫_ℝ) ⟪k, z u⟫_ℝ s := by
      simpa only [one_mul, zero_add] using ((hasDerivAt_id' s).mul_const ⟪k, z u⟫_ℝ).const_add
        ⟪β, z u⟫_ℝ
    have hexp :
        HasDerivAt (fun r ↦ Real.exp ⟪β + r • k, z u⟫_ℝ)
          (Real.exp ⟪β + s • k, z u⟫_ℝ * ⟪k, z u⟫_ℝ) s := by
      have heq : (fun r ↦ Real.exp ⟪β + r • k, z u⟫_ℝ) =
          fun r ↦ Real.exp (⟪β, z u⟫_ℝ + r * ⟪k, z u⟫_ℝ) := by
        ext r
        rw [inner_add_left, real_inner_smul_left]
      rw [heq]
      simpa [inner_add_left, real_inner_smul_left] using hlin.exp
    convert hexp.const_mul (w u) using 1
    dsimp [F']
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    hF_meas hF_int hF'_meas h_bound (integrable_const M) h_diff).2

private lemma hasDerivAt_intExp_pow_line {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β k : EuclideanSpace ℝ (Fin p)) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ u, ⟪k, z u⟫_ℝ ^ m * Real.exp ⟪β + s • k, z u⟫_ℝ ∂ν)
      (∫ u, ⟪k, z u⟫_ℝ ^ (m + 1) * Real.exp ⟪β + t • k, z u⟫_ℝ ∂ν) t := by
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hw_meas : Measurable (fun u ↦ ⟪k, z u⟫_ℝ ^ m) :=
    (measurable_inner_const hz_meas k).pow_const m
  have hw_bdd : ∃ C : ℝ, ∀ u, |⟪k, z u⟫_ℝ ^ m| ≤ C := by
    refine ⟨(‖k‖ * B) ^ m, fun u ↦ ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_real_inner_le_norm k (z u)).trans (mul_le_mul_of_nonneg_left (hzB u) (norm_nonneg k))) m
  have h := hasDerivAt_integral_mul_exp_line ν hz_meas ⟨B, hB, hzB⟩ hw_meas hw_bdd β k t
  simpa only [pow_succ] using h

/-- First directional derivative along a line of `intExp`. -/
theorem hasDerivAt_intExp_line {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β k : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ intExp ν z (β + s • k))
      (∫ u, ⟪k, z u⟫_ℝ * Real.exp ⟪β + t • k, z u⟫_ℝ ∂ν) t := by
  simpa [intExp_def] using hasDerivAt_intExp_pow_line ν hz_meas hz_bdd β k 0 t

/-- Second directional derivative along a line of `intExp` (derivative of the first
directional derivative). -/
theorem hasDerivAt_intExp_first_deriv_line {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β k : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ u, ⟪k, z u⟫_ℝ * Real.exp ⟪β + s • k, z u⟫_ℝ ∂ν)
      (∫ u, ⟪k, z u⟫_ℝ ^ 2 * Real.exp ⟪β + t • k, z u⟫_ℝ ∂ν) t := by
  simpa using hasDerivAt_intExp_pow_line ν hz_meas hz_bdd β k 1 t

/-- Third directional derivative along a line of `intExp` (derivative of the second
directional derivative). -/
theorem hasDerivAt_intExp_second_deriv_line {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β k : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ u, ⟪k, z u⟫_ℝ ^ 2 * Real.exp ⟪β + s • k, z u⟫_ℝ ∂ν)
      (∫ u, ⟪k, z u⟫_ℝ ^ 3 * Real.exp ⟪β + t • k, z u⟫_ℝ ∂ν) t := by
  simpa using hasDerivAt_intExp_pow_line ν hz_meas hz_bdd β k 2 t

/-- Partial coordinate derivative of `intExp` via `coordUpdate`. -/
theorem hasDerivAt_intExp_coordUpdate {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    HasDerivAt (fun t : ℝ ↦ intExp ν z (coordUpdate β j t))
      (∫ u, z u j * Real.exp ⟪β, z u⟫_ℝ ∂ν) (β j) := by
  classical
  let ej : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hline :
      HasDerivAt (fun s : ℝ ↦ intExp ν z (β + s • ej))
        (∫ u, ⟪ej, z u⟫_ℝ * Real.exp ⟪β + (β j - β j) • ej, z u⟫_ℝ ∂ν) (β j - β j) := by
    rw [sub_self]
    exact hasDerivAt_intExp_line ν hz_meas hz_bdd β ej 0
  have hshift :
      HasDerivAt (fun t : ℝ ↦ intExp ν z (β + (t - β j) • ej))
        (∫ u, ⟪ej, z u⟫_ℝ * Real.exp ⟪β + (β j - β j) • ej, z u⟫_ℝ ∂ν) (β j) := by
    simpa only [Function.comp_def, mul_one] using
      hline.comp (h := fun t ↦ t - β j) (β j) ((hasDerivAt_id' (β j)).sub_const (β j))
  have heq : (fun t : ℝ ↦ intExp ν z (coordUpdate β j t)) =
      fun t : ℝ ↦ intExp ν z (β + (t - β j) • ej) := by
    ext t
    simp only [coordUpdate_eq_add_smul, ej]
  have heval :
      ∫ u, ⟪ej, z u⟫_ℝ * Real.exp ⟪β + (β j - β j) • ej, z u⟫_ℝ ∂ν =
        ∫ u, z u j * Real.exp ⟪β, z u⟫_ℝ ∂ν := by
    simp only [sub_self, zero_smul, add_zero]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hej : ⟪ej, z u⟫_ℝ = z u j := by
      simpa [ej, EuclideanSpace.single] using EuclideanSpace.inner_single_left j (1 : ℝ) (z u)
    rw [hej]
  rw [heq, ← heval]
  exact hshift

private lemma integrable_exp_smul {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) ν := by
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hm : AEStronglyMeasurable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) ν :=
    (Real.continuous_exp.measurable.comp
      (measurable_inner_const hz_meas β)).aestronglyMeasurable.smul hz_meas.aestronglyMeasurable
  refine Integrable.of_bound hm (Real.exp (‖β‖ * B) * B) (Eventually.of_forall fun u ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr ((real_inner_le_norm β (z u)).trans
    (mul_le_mul_of_nonneg_left (hzB u) (norm_nonneg β)))) (hzB u) (norm_nonneg (z u))
    (Real.exp_pos _).le

/-- Fréchet derivative of `intExp` at `β`, represented via `innerSL` applied to the
exponentially tilted covariate integral. -/
theorem hasFDerivAt_intExp {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (intExp ν z) (innerSL ℝ (∫ u, Real.exp ⟪β, z u⟫_ℝ • z u ∂ν)) β := by
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  let F : EuclideanSpace ℝ (Fin p) → U → ℝ := fun x u ↦ Real.exp ⟪x, z u⟫_ℝ
  let F' : EuclideanSpace ℝ (Fin p) → U → EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
    fun x u ↦ Real.exp ⟪x, z u⟫_ℝ • innerSL ℝ (z u)
  let M : ℝ := Real.exp ((‖β‖ + 1) * B) * B
  have hF_meas : ∀ᶠ x in 𝓝 β, AEStronglyMeasurable (F x) ν :=
    Eventually.of_forall fun x ↦
      (Real.continuous_exp.measurable.comp (measurable_inner_const hz_meas x)).aestronglyMeasurable
  have hF_int : Integrable (F β) ν := by
    simpa [F] using integrable_mul_exp ν hz_meas ⟨B, hB, hzB⟩ (w := fun _ ↦ 1) measurable_const
      ⟨1, fun _ ↦ by norm_num⟩ β
  have hF'_meas : AEStronglyMeasurable (F' β) ν := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦ Real.exp ⟪β, v⟫_ℝ • innerSL ℝ v) :=
      (Real.continuous_exp.comp (continuous_const.inner continuous_id)).smul
        ((innerSL ℝ (E := EuclideanSpace ℝ (Fin p))).continuous)
    exact hcont.comp_aestronglyMeasurable hz_meas.aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂ν, ∀ x ∈ Metric.ball β 1, ‖F' x u‖ ≤ M := by
    refine Eventually.of_forall fun u x hx ↦ ?_
    have hnorm_x : ‖x‖ ≤ ‖β‖ + 1 := by
      have hx_dist : ‖x - β‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hx_eq : x = (x - β) + β := (sub_add_cancel x β).symm
      rw [hx_eq]
      exact (norm_add_le _ _).trans (by linarith)
    have hexp : Real.exp ⟪x, z u⟫_ℝ ≤ Real.exp ((‖β‖ + 1) * B) :=
      Real.exp_le_exp.mpr ((real_inner_le_norm x (z u)).trans
        (mul_le_mul hnorm_x (hzB u) (norm_nonneg (z u)) (by positivity)))
    rw [show F' x u = Real.exp ⟪x, z u⟫_ℝ • innerSL ℝ (z u) from rfl, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, innerSL_apply_norm]
    exact mul_le_mul hexp (hzB u) (norm_nonneg (z u)) (Real.exp_pos _).le
  have h_diff : ∀ᵐ u ∂ν, ∀ x ∈ Metric.ball β 1, HasFDerivAt (F · u) (F' x u) x := by
    refine Eventually.of_forall fun u x _ ↦ ?_
    have hinner : HasFDerivAt (fun y ↦ ⟪y, z u⟫_ℝ) (innerSL ℝ (z u)) x := by
      have heq : (fun y ↦ ⟪y, z u⟫_ℝ) = ⇑(innerSL ℝ (z u)) := by
        ext y
        simp only [innerSL_apply_apply]
        exact real_inner_comm (z u) y
      rw [heq]
      exact (innerSL ℝ (z u)).hasFDerivAt
    exact (Real.hasDerivAt_exp ⟪x, z u⟫_ℝ).comp_hasFDerivAt x hinner
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds β one_pos)
    hF_meas hF_int hF'_meas h_bound (integrable_const M) h_diff
  have hz_int : Integrable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) ν :=
    integrable_exp_smul ν hz_meas ⟨B, hB, hzB⟩ β
  have hF'_int : Integrable (F' β) ν := by
    refine Integrable.of_bound hF'_meas M (Eventually.of_forall fun u ↦ ?_)
    rw [show F' β u = Real.exp ⟪β, z u⟫_ℝ • innerSL ℝ (z u) from rfl, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, innerSL_apply_norm]
    refine mul_le_mul (Real.exp_le_exp.mpr ((real_inner_le_norm β (z u)).trans ?_))
      (hzB u) (norm_nonneg (z u)) (Real.exp_pos _).le
    exact mul_le_mul (by linarith) (hzB u) (norm_nonneg _) (by positivity)
  have hL : ∫ u, F' β u ∂ν = innerSL ℝ (∫ u, Real.exp ⟪β, z u⟫_ℝ • z u ∂ν) := by
    ext k
    rw [ContinuousLinearMap.integral_apply hF'_int, innerSL_apply_apply, real_inner_comm]
    rw [show ⟪k, ∫ u, Real.exp ⟪β, z u⟫_ℝ • z u ∂ν⟫_ℝ =
        innerSL ℝ k (∫ u, Real.exp ⟪β, z u⟫_ℝ • z u ∂ν) from rfl]
    rw [← (innerSL ℝ k).integral_comp_comm hz_int]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp [F', innerSL_apply_apply, real_inner_comm]
  rw [← hL]
  exact hderiv

/-- Evaluation of the Fréchet derivative of `intExp` at direction `k`. -/
theorem fderiv_intExp_apply {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β k : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (intExp ν z) β k = ∫ u, ⟪k, z u⟫_ℝ * Real.exp ⟪β, z u⟫_ℝ ∂ν := by
  have hfd := hasFDerivAt_intExp ν hz_meas hz_bdd β
  rw [hfd.fderiv, innerSL_apply_apply, real_inner_comm]
  have hz_int : Integrable (fun u ↦ Real.exp ⟪β, z u⟫_ℝ • z u) ν :=
    integrable_exp_smul ν hz_meas hz_bdd β
  rw [show ⟪k, ∫ u, Real.exp ⟪β, z u⟫_ℝ • z u ∂ν⟫_ℝ =
      innerSL ℝ k (∫ u, Real.exp ⟪β, z u⟫_ℝ • z u ∂ν) from rfl,
    ← (innerSL ℝ k).integral_comp_comm hz_int]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp [innerSL_apply_apply, mul_comm]

/-- Continuity of `intExp`. -/
theorem continuous_intExp {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B) :
    Continuous (intExp ν z) :=
  continuous_iff_continuousAt.mpr fun β ↦
    (hasFDerivAt_intExp ν hz_meas hz_bdd β).continuousAt

/-- Convexity of `intExp`. -/
theorem convexOn_intExp {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B) :
    ConvexOn ℝ univ (intExp ν z) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hpt : ∀ u, Real.exp ⟪a • β₁ + b • β₂, z u⟫_ℝ ≤
      a * Real.exp ⟪β₁, z u⟫_ℝ + b * Real.exp ⟪β₂, z u⟫_ℝ := fun u ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hint₁ : Integrable (fun u ↦ Real.exp ⟪β₁, z u⟫_ℝ) ν := by
    simpa using integrable_mul_exp ν hz_meas hz_bdd (w := fun _ ↦ 1) measurable_const
      ⟨1, fun _ ↦ by norm_num⟩ β₁
  have hint₂ : Integrable (fun u ↦ Real.exp ⟪β₂, z u⟫_ℝ) ν := by
    simpa using integrable_mul_exp ν hz_meas hz_bdd (w := fun _ ↦ 1) measurable_const
      ⟨1, fun _ ↦ by norm_num⟩ β₂
  have hint_comb : Integrable (fun u ↦ Real.exp ⟪a • β₁ + b • β₂, z u⟫_ℝ) ν := by
    simpa using integrable_mul_exp ν hz_meas hz_bdd (w := fun _ ↦ 1) measurable_const
      ⟨1, fun _ ↦ by norm_num⟩ (a • β₁ + b • β₂)
  calc
    intExp ν z (a • β₁ + b • β₂) = ∫ u, Real.exp ⟪a • β₁ + b • β₂, z u⟫_ℝ ∂ν := rfl
    _ ≤ ∫ u, a * Real.exp ⟪β₁, z u⟫_ℝ + b * Real.exp ⟪β₂, z u⟫_ℝ ∂ν :=
      integral_mono hint_comb ((hint₁.const_mul a).add (hint₂.const_mul b)) hpt
    _ = a * intExp ν z β₁ + b * intExp ν z β₂ := by
      rw [integral_add (hint₁.const_mul a) (hint₂.const_mul b), integral_const_mul,
        integral_const_mul]
      rfl

/-- Second-order Taylor remainder bound for `intExp`: the remainder after the quadratic Taylor
polynomial at `β₀` in direction `k` is bounded by `(1 / 2) * ‖k‖ ^ 3` times the third-moment
exponential integral at an intermediate point `β₀ + θ • k` with `θ ∈ Icc 0 1`. -/
theorem abs_intExp_taylor_two_sub_le {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β₀ k : EuclideanSpace ℝ (Fin p)) :
    ∃ θ ∈ Icc (0 : ℝ) 1,
      |intExp ν z (β₀ + k) - intExp ν z β₀ -
          (∫ u, ⟪k, z u⟫_ℝ * Real.exp ⟪β₀, z u⟫_ℝ ∂ν) -
          (1 / 2) * ∫ u, ⟪k, z u⟫_ℝ ^ 2 * Real.exp ⟪β₀, z u⟫_ℝ ∂ν| ≤
        (1 / 2) * ‖k‖ ^ 3 * ∫ u, ‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ ∂ν := by
  let g : ℕ → ℝ → ℝ := fun m t ↦ ∫ u, ⟪k, z u⟫_ℝ ^ m * Real.exp ⟪β₀ + t • k, z u⟫_ℝ ∂ν
  have hg_hasDeriv : ∀ m t, HasDerivAt (g m) (g (m + 1) t) t :=
    fun m t ↦ hasDerivAt_intExp_pow_line ν hz_meas hz_bdd β₀ k m t
  have hg_deriv : ∀ m, deriv (g m) = g (m + 1) :=
    fun m ↦ funext fun t ↦ (hg_hasDeriv m t).deriv
  have hg_diff : ∀ m, Differentiable ℝ (g m) :=
    fun m t ↦ (hg_hasDeriv m t).differentiableAt
  have hg_cont : ∀ m, Continuous (g m) :=
    fun m ↦ (hg_diff m).continuous
  have hg_contDiff : ∀ n m, ContDiff ℝ (n : ℕ) (g m) := by
    intro n
    induction n with
    | zero =>
      intro m
      exact contDiff_zero.mpr (hg_cont m)
    | succ n ih =>
      intro m
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hg_diff m, fun hω ↦ ?_, by simpa [hg_deriv m] using ih (m + 1)⟩
      exact absurd hω (WithTop.coe_ne_top)
  have hg_iter : ∀ n m t, iteratedDeriv n (g m) t = g (m + n) t := by
    intro n
    induction n with
    | zero =>
      intro m t
      simp
    | succ n ih =>
      intro m t
      rw [iteratedDeriv_succ, show iteratedDeriv n (g m) = g (m + n) from funext (ih m),
        hg_deriv, add_assoc]
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g 0)
    (x := 1) (x₀ := 0) (n := 2) zero_ne_one (hg_contDiff 3 0).contDiffOn
  have hθ_Icc : θ ∈ Icc (0 : ℝ) 1 := by
    rcases hθ_mem with ⟨h1, h2⟩
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at h1 h2
    exact ⟨h1.le, h2.le⟩
  have htaylor :
      taylorWithinEval (g 0) 2 (uIcc 0 1) 0 1 = g 0 0 + g 1 0 + (1 / 2) * g 2 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
    have hid0 : iteratedDerivWithin 0 (g 0) (uIcc 0 1) 0 = g 0 0 := by simp
    have hid1 : iteratedDerivWithin 1 (g 0) (uIcc 0 1) 0 = g 1 0 := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv hu
          ((hg_contDiff 3 0).contDiffAt.of_le (by norm_num)) left_mem_uIcc,
        ← iteratedDeriv_eq_iteratedFDeriv]
      simpa using hg_iter 1 0 0
    have hid2 : iteratedDerivWithin 2 (g 0) (uIcc 0 1) 0 = g 2 0 := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv hu
          ((hg_contDiff 3 0).contDiffAt.of_le (by norm_num)) left_mem_uIcc,
        ← iteratedDeriv_eq_iteratedFDeriv]
      simpa using hg_iter 2 0 0
    rw [hid0, hid1, hid2]
    norm_num [Nat.factorial]
  have hrem :
      intExp ν z (β₀ + k) - intExp ν z β₀ -
          (∫ u, ⟪k, z u⟫_ℝ * Real.exp ⟪β₀, z u⟫_ℝ ∂ν) -
          (1 / 2) * ∫ u, ⟪k, z u⟫_ℝ ^ 2 * Real.exp ⟪β₀, z u⟫_ℝ ∂ν =
        (1 / 6) * g 3 θ := by
    have hg01 : g 0 1 = intExp ν z (β₀ + k) := by simp [g, intExp_def]
    have hg00 : g 0 0 = intExp ν z β₀ := by simp [g, intExp_def]
    have hg10 : g 1 0 = ∫ u, ⟪k, z u⟫_ℝ * Real.exp ⟪β₀, z u⟫_ℝ ∂ν := by simp [g]
    have hg20 : g 2 0 = ∫ u, ⟪k, z u⟫_ℝ ^ 2 * Real.exp ⟪β₀, z u⟫_ℝ ∂ν := by simp [g]
    rw [← hg01, ← hg00, ← hg10, ← hg20]
    have hiter3 : iteratedDeriv 3 (g 0) θ = g 3 θ := by simpa using hg_iter 3 0 θ
    rw [htaylor] at hθ_eq
    rw [hiter3] at hθ_eq
    norm_num [Nat.factorial] at hθ_eq
    linarith
  have hg3_bound :
      |g 3 θ| ≤ ‖k‖ ^ 3 * ∫ u, ‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ ∂ν := by
    have hint_rhs : Integrable (fun u ↦ ‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ) ν := by
      obtain ⟨B, hB, hzB⟩ := hz_bdd
      refine integrable_mul_exp ν hz_meas ⟨B, hB, hzB⟩ (hz_meas.norm.pow_const 3)
        ⟨B ^ 3, fun u ↦ ?_⟩ (β₀ + θ • k)
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hzB u) 3
    calc
      |g 3 θ| ≤ ∫ u, |⟪k, z u⟫_ℝ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ| ∂ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ u, ‖k‖ ^ 3 * (‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ) ∂ν := by
        refine integral_mono ?_ (hint_rhs.const_mul (‖k‖ ^ 3)) fun u ↦ ?_
        · obtain ⟨B, hB, hzB⟩ := hz_bdd
          have hw : Measurable (fun u ↦ |⟪k, z u⟫_ℝ ^ 3|) :=
            continuous_abs.measurable.comp ((measurable_inner_const hz_meas k).pow_const 3)
          have hwb : ∃ C, ∀ u, |(|⟪k, z u⟫_ℝ ^ 3|)| ≤ C :=
            ⟨(‖k‖ * B) ^ 3, fun u ↦ by
              rw [abs_abs, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _)
                ((abs_real_inner_le_norm k (z u)).trans
                  (mul_le_mul_of_nonneg_left (hzB u) (norm_nonneg k))) 3⟩
          have heq : (fun u ↦ |⟪k, z u⟫_ℝ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ|) =
              fun u ↦ |⟪k, z u⟫_ℝ ^ 3| * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ := by
            ext u
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          rw [heq]
          exact integrable_mul_exp ν hz_meas ⟨B, hB, hzB⟩ hw hwb (β₀ + θ • k)
        · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
          have hpow : |⟪k, z u⟫_ℝ| ^ 3 ≤ (‖k‖ * ‖z u‖) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm k (z u)) 3
          calc
            |⟪k, z u⟫_ℝ| ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ ≤
                (‖k‖ * ‖z u‖) ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ :=
              mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
            _ = ‖k‖ ^ 3 * (‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ) := by ring
      _ = ‖k‖ ^ 3 * ∫ u, ‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ ∂ν :=
        integral_const_mul _ _
  have hnonneg : 0 ≤ ‖k‖ ^ 3 * ∫ u, ‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ ∂ν := by
    refine mul_nonneg (pow_nonneg (norm_nonneg _) _) ?_
    exact integral_nonneg fun u ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  refine ⟨θ, hθ_Icc, ?_⟩
  rw [hrem, abs_mul, abs_of_nonneg (by norm_num)]
  calc
    (1 / 6 : ℝ) * |g 3 θ| ≤
        (1 / 6 : ℝ) * (‖k‖ ^ 3 * ∫ u, ‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ ∂ν) :=
      mul_le_mul_of_nonneg_left hg3_bound (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (‖k‖ ^ 3 * ∫ u, ‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ ∂ν) := by
      gcongr
      norm_num
    _ = (1 / 2) * ‖k‖ ^ 3 * ∫ u, ‖z u‖ ^ 3 * Real.exp ⟪β₀ + θ • k, z u⟫_ℝ ∂ν := by ring

/-- Coordinate score mean-value bound for `intExp`: the difference between the `j`-th score
integrals at `β` and `β₀` is bounded by `‖β - β₀‖` times a weighted integral at an intermediate
point `β₀ + θ • (β - β₀)` with `θ ∈ Icc 0 1`. -/
theorem abs_intExp_coord_diff_le {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] {p : ℕ} {z : U → EuclideanSpace ℝ (Fin p)}
    (hz_meas : Measurable z) (hz_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖z u‖ ≤ B)
    (β₀ β : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    ∃ θ ∈ Icc (0 : ℝ) 1,
      |(∫ u, z u j * Real.exp ⟪β, z u⟫_ℝ ∂ν) - (∫ u, z u j * Real.exp ⟪β₀, z u⟫_ℝ ∂ν)| ≤
        ‖β - β₀‖ * ∫ u, |z u j| * ‖z u‖ * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ ∂ν := by
  obtain ⟨B, hB, hzB⟩ := hz_bdd
  have hw_meas : Measurable (fun u ↦ z u j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp hz_meas
  have hw_bdd : ∃ C, ∀ u, |z u j| ≤ C := by
    refine ⟨B, fun u ↦ ?_⟩
    have hj : |z u j| ≤ ‖z u‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) j
    exact hj.trans (hzB u)
  let ψ : ℝ → ℝ := fun t ↦ ∫ u, z u j * Real.exp ⟪β₀ + t • (β - β₀), z u⟫_ℝ ∂ν
  let ψ' : ℝ → ℝ :=
    fun t ↦ ∫ u, (z u j * ⟪β - β₀, z u⟫_ℝ) * Real.exp ⟪β₀ + t • (β - β₀), z u⟫_ℝ ∂ν
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t :=
    fun t ↦ hasDerivAt_integral_mul_exp_line ν hz_meas ⟨B, hB, hzB⟩ hw_meas hw_bdd β₀ (β - β₀) t
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt).continuousOn
  obtain ⟨θ, hθ_Ioo, hθ_eq⟩ :=
    exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hψ_cont fun t _ ↦ hψ_deriv t
  refine ⟨θ, ⟨hθ_Ioo.1.le, hθ_Ioo.2.le⟩, ?_⟩
  have hψ0 : ψ 0 = ∫ u, z u j * Real.exp ⟪β₀, z u⟫_ℝ ∂ν := by simp [ψ]
  have hψ1 : ψ 1 = ∫ u, z u j * Real.exp ⟪β, z u⟫_ℝ ∂ν := by simp [ψ]
  have hdiff : (∫ u, z u j * Real.exp ⟪β, z u⟫_ℝ ∂ν) - (∫ u, z u j * Real.exp ⟪β₀, z u⟫_ℝ ∂ν) =
      ψ' θ := by
    rw [← hψ1, ← hψ0]
    linarith [show (ψ 1 - ψ 0) / (1 - 0) = ψ 1 - ψ 0 by ring]
  have hint_rhs :
      Integrable (fun u ↦ |z u j| * ‖z u‖ * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ) ν := by
    refine integrable_mul_exp ν hz_meas ⟨B, hB, hzB⟩
      ((continuous_abs.measurable.comp hw_meas).mul hz_meas.norm) ?_ (β₀ + θ • (β - β₀))
    refine ⟨B * B, fun u ↦ ?_⟩
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    have hj : |z u j| ≤ B :=
      (show |z u j| ≤ ‖z u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) j).trans
        (hzB u)
    exact mul_le_mul hj (hzB u) (norm_nonneg _) hB
  rw [hdiff]
  calc
    |ψ' θ| ≤ ∫ u, |(z u j * ⟪β - β₀, z u⟫_ℝ) * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ| ∂ν :=
      abs_integral_le_integral_abs
    _ ≤ ∫ u, ‖β - β₀‖ * (|z u j| * ‖z u‖ * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ) ∂ν := by
      refine integral_mono ?_ (hint_rhs.const_mul ‖β - β₀‖) fun u ↦ ?_
      · have heq : (fun u ↦ |(z u j * ⟪β - β₀, z u⟫_ℝ) * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ|) =
            fun u ↦ |z u j * ⟪β - β₀, z u⟫_ℝ| * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ := by
          ext u
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [heq]
        refine integrable_mul_exp ν hz_meas ⟨B, hB, hzB⟩
          (continuous_abs.measurable.comp
            (hw_meas.mul (measurable_inner_const hz_meas (β - β₀)))) ?_ (β₀ + θ • (β - β₀))
        refine ⟨B * (‖β - β₀‖ * B), fun u ↦ ?_⟩
        simp only [Function.comp_apply, Pi.mul_apply]
        rw [abs_abs, abs_mul]
        have hj : |z u j| ≤ B :=
          (show |z u j| ≤ ‖z u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z u) j).trans
            (hzB u)
        exact mul_le_mul hj
          ((abs_real_inner_le_norm (β - β₀) (z u)).trans
            (mul_le_mul_of_nonneg_left (hzB u) (norm_nonneg _)))
          (abs_nonneg _) hB
      · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          |z u j| * |⟪β - β₀, z u⟫_ℝ| * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ ≤
              |z u j| * (‖β - β₀‖ * ‖z u‖) * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ := by
            gcongr
            exact abs_real_inner_le_norm (β - β₀) (z u)
          _ = ‖β - β₀‖ * (|z u j| * ‖z u‖ * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ) := by ring
    _ = ‖β - β₀‖ * ∫ u, |z u j| * ‖z u‖ * Real.exp ⟪β₀ + θ • (β - β₀), z u⟫_ℝ ∂ν :=
      integral_const_mul _ _

end Papers.arxiv_2305_13470

end
