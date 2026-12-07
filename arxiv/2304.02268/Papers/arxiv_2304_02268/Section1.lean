module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Götze, Andrei Yu. Zaitsev,
   "Improved applications of Arak's inequalities to the Littlewood-Offord problem",
   arXiv:2304.02268, https://arxiv.org/abs/2304.02268. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ArakInequality.CompoundPoissonBounds
public import PaperLib.Probability.ArakInequality.JohnProgression
public import PaperLib.Probability.ArakInequality.Progressions
public import PaperLib.Probability.ArakInequality.SymmReduction
public import Papers.arxiv_2304_02268.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 1: Concentration Bounds, GAP Dilation, Symmetrization, and Arak–Zaitsev Bounds

Formalizes all results of Section 1 of F. Götze and A. Yu. Zaitsev,
*Improved applications of Arak's inequalities to the Littlewood–Offord problem*
(`arXiv:2304.02268`):
* One-dimensional and multivariate Euclidean concentration covering inequalities
  (`concFunc_covering_one_dim`, `concFunc_covering_euclidean`, `concFunc_scale_upper`,
  `concFunc_scale_lower`, `concFunc_scale_asymp`) together with the formal Euclidean counterexample
  `not_concFunc_covering_euclidean_without_sqrt_d` in dimension $d = 2$ showing that equation
  `(2)` requires the $\sqrt{d}$ geometric factor for Euclidean balls (logged in
  `README.md#formalization-notes`),
* Lemma 1 (`lemma1_john_gap`) and Corollary 1 (`corollary1_gap_dilation_bound`),
* Symmetrized compound Poisson reductions: Lemma 2 (`lemma2_tail_reduction`), Corollary 2
  (`corollary2_tail_reduction_delta`), and Lemma 3 (`lemma3_lambda_reduction`),
* Functional comparison $p(\tau/\varkappa) \le \lambda_d(\tau/\varkappa)$ and monotonicity of
  $Q(H^b, \varkappa)$ (`symmTailProb_le_symmLambda_ratio`, `concFunc_companion_lambda_le_tail`),
* Symmetrized Poisson realization of $H^1$ (`charFun_weightedSumLaw_symmPoissonQuarter`),
* Empirical spectral measure domination $M \le M^*$ and CGAP exterior counting identity
  (`diracSpectralMeasure_le_symmSpectralMeasure`, `arakBeta_diracSpectral_le_symmSpectral`,
  `symmSpectralMeasure_compl_count`), and
* Theorems 1–5 (`theorem1_arak_cgap_bound`, `theorem2_weightedSum_cgap_tail`,
  `theorem3_weightedSum_cgap_lambda`, `theorem4_zaitsev_gap_bound`,
  `theorem5_weightedSum_gap_lambda`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.02268`), Section 1:
* Equations `(2)`, `(3)` (`main.tex:334-339`): `concFunc_covering_one_dim`,
  `concFunc_covering_euclidean`, `concFunc_scale_upper`, `concFunc_scale_lower`,
  `concFunc_scale_asymp`, `not_concFunc_covering_euclidean_without_sqrt_d`.
* Lemma 1 (`main.tex:426-436`): `lemma1_john_gap`.
* Corollary 1 (`main.tex:439-443`): `corollary1_gap_dilation_bound`.
* Lemma 2 (`main.tex:472-477`): `lemma2_tail_reduction`.
* Corollary 2 (`main.tex:505-510`): `corollary2_tail_reduction_delta`.
* Lemma 3 (`main.tex:518-528`): `lemma3_lambda_reduction`.
* Functional comparison (`main.tex:530-531`): `symmTailProb_le_symmLambda_ratio`,
  `concFunc_companion_lambda_le_tail`.
* Equation `(18)` (`main.tex:539-542`): `symmPoissonQuarter`,
  `charFun_weightedSumLaw_symmPoissonQuarter`.
* Theorem 1 (`main.tex:556-568`): `theorem1_arak_cgap_bound`.
* Theorem 2 (`main.tex:579-588`): `theorem2_weightedSum_cgap_tail`.
* Empirical spectral measure bounds (`main.tex:599-602`):
  `diracSpectralMeasure_le_symmSpectralMeasure`, `arakBeta_diracSpectral_le_symmSpectral`,
  `symmSpectralMeasure_compl_count`.
* Theorem 3 (`main.tex:607-618`): `theorem3_weightedSum_cgap_lambda`.
* Theorem 4 (`main.tex:650-662`): `theorem4_zaitsev_gap_bound`.
* Theorem 5 (`main.tex:667-678`): `theorem5_weightedSum_gap_lambda`.

## Formalization Notes

* Equation `(2)` (`main.tex:334-336`): states $Q(F, \mu) \le
  (1 + \lfloor \mu / \lambda \rfloor)^d Q(F, \lambda)$ for the centered Euclidean ball
  $B = \{x \in \mathbb{R}^d : \|x\| \le 1/2\}$. While exact for $d = 1$
  (`concFunc_covering_one_dim`) and for $\ell^\infty$ cubes, in dimension $d = 2$ at $\mu = 19/10$,
  $\lambda = 1$ a uniform 5-point rational configuration inside $\overline{B}(0, 19/20)$ with
  pairwise Euclidean distances $> 1$ satisfies $Q(F, 19/10) = 1 > 4/5 =
  (1 + \lfloor 19/10 \rfloor)^2 Q(F, 1)$ (`not_concFunc_covering_euclidean_without_sqrt_d`). The
  sharp Euclidean repair incorporates the $\sqrt{d}$ factor (`concFunc_covering_euclidean`), which
  preserves `(3)` and Corollary 2 for all $d$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02268

/-! ### 1. Concentration Function Covering Bounds (Equations `(2)` and `(3)`) -/

/-- Multivariate Euclidean covering bound (`main.tex:334-336`, eq. `(2)`):
$Q(F, \mu) \le (\max(1, \lceil \sqrt{d} \rceil)(1 + \lfloor \mu / \lambda \rfloor))^d Q(F, \lambda)$
for any finite Borel measure `F` on $\mathbb{R}^d$ and $\mu, \lambda > 0$. -/
theorem concFunc_covering_euclidean {d : ℕ} (F : Measure (Euc d)) [IsFiniteMeasure F]
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    concFunc F μ ≤
      ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊μ / lam⌋₊ : ℝ))) ^ d * concFunc F lam :=
  concFunc_le_mul_euclidean_ceil F hμ hlam

/-- Upper rescaling comparison (`main.tex:338`, eq. `(3)`):
$Q(F, c \lambda) \le (\max(1, \lceil \sqrt{d} \rceil)(1 + \lfloor c \rfloor))^d Q(F, \lambda)$
for $c, \lambda > 0$. -/
theorem concFunc_scale_upper {d : ℕ} (F : Measure (Euc d)) [IsFiniteMeasure F]
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    concFunc F (c * lam) ≤
      ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊c⌋₊ : ℝ))) ^ d * concFunc F lam :=
  concFunc_scale_le_euclidean F hc hlam

/-- Lower rescaling comparison (`main.tex:338`, eq. `(3)`):
$Q(F, \lambda) \le (\max(1, \lceil \sqrt{d} \rceil)(1 + \lfloor c^{-1} \rfloor))^d Q(F, c \lambda)$
for $c, \lambda > 0$, following from `concFunc_scale_upper` via $c \mapsto c^{-1}$. -/
theorem concFunc_scale_lower {d : ℕ} (F : Measure (Euc d)) [IsFiniteMeasure F]
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    concFunc F lam ≤
      ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊c⁻¹⌋₊ : ℝ))) ^ d * concFunc F (c * lam) := by
  have h := concFunc_scale_upper F (inv_pos.mpr hc) (mul_pos hc hlam)
  rwa [inv_mul_cancel_left₀ hc.ne'] at h

/-- Two-sided rescaling equivalence $Q(F, c \lambda) \asymp_{d, c} Q(F, \lambda)$
(`main.tex:338`, eq. `(3)`) for $c, \lambda > 0$. -/
theorem concFunc_scale_asymp {d : ℕ} (F : Measure (Euc d)) [IsFiniteMeasure F]
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    concFunc F (c * lam) ≤
        ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊c⌋₊ : ℝ))) ^ d * concFunc F lam ∧
      concFunc F lam ≤
        ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊c⁻¹⌋₊ : ℝ))) ^ d * concFunc F (c * lam) :=
  ⟨concFunc_scale_upper F hc hlam, concFunc_scale_lower F hc hlam⟩

/-! ### 2. Corollary 1: Proper GAP Dilation Cardinality Bound -/

/-- **Corollary 1** (`main.tex:439-443`): if $P$ is a symmetric proper GAP of rank
$l \le r$ in an additive commutative group $E$ with $\mathrm{Image}(P) \subseteq S$ for a finite
set $S \subseteq E$, then for any $c_1 \ge 1$ and $r \ge 1$, the dilate $P^{(c_1 r)^{3r/2}}$
satisfies
$\mathrm{size}(P^{(c_1 r)^{3r/2}}) \le (2 (c_1 r)^{3r/2} + 1)^r |S|$. -/
theorem corollary1_gap_dilation_bound {E : Type*} [AddCommGroup E] {l r : ℕ} (hlr : l ≤ r)
    {P : SymmGAP E l} (hprop : P.IsProper) {S : Set E} (hS : S.Finite)
    (hsub : P.image ⊆ S) {c₁ : ℝ} (hc₁ : 1 ≤ c₁) (hr : 1 ≤ r) :
    ((P.dilate (show 0 < (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) by
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
        exact Real.rpow_pos_of_pos (mul_pos (by linarith) hr_pos) _)).size : ℝ) ≤
      (2 * (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) + 1) ^ r * (S.ncard : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  set t : ℝ := (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos (by linarith) hr_pos) _
  have h1 : ((P.dilate ht).size : ℝ) ≤
      ((∏ j : Fin l, (2 * ⌊t * P.dims j⌋₊ + 1) : ℕ) : ℝ) := by
    exact_mod_cast P.size_dilate_le ht
  have h2 := P.prod_dilate_le_mul_prod ht
  have hprod_eq : (∏ j : Fin l, (2 * ⌊P.dims j⌋₊ + 1) : ℕ) = P.size :=
    ((P.isProper_iff_size_eq_prod).mp hprop).symm
  have hsize_le : (P.size : ℝ) ≤ (S.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hS
  have hpow : (2 * t + 1) ^ l ≤ (2 * t + 1) ^ r :=
    pow_le_pow_right₀ (by linarith) hlr
  calc ((P.dilate ht).size : ℝ)
      ≤ ((∏ j : Fin l, (2 * ⌊t * P.dims j⌋₊ + 1) : ℕ) : ℝ) := h1
    _ ≤ (2 * t + 1) ^ l * ((∏ j : Fin l, (2 * ⌊P.dims j⌋₊ + 1) : ℕ) : ℝ) := h2
    _ = (2 * t + 1) ^ l * (P.size : ℝ) := by rw [hprod_eq]
    _ ≤ (2 * t + 1) ^ r * (S.ncard : ℝ) :=
        mul_le_mul hpow hsize_le (Nat.cast_nonneg _) (by positivity)

/-! ### 3. Symmetrization Reductions (Lemma 2, Corollary 2, Lemma 3) -/

/-- **Lemma 2** (`main.tex:472-477`, Eliseeva–Götze–Zaitsev):
for any probability measure $\mu$ on $\mathbb{R}$, weights $a : \mathrm{Fin}\,n \to \mathbb{R}^d$,
and $\varkappa, \tau > 0$,
$Q(F_a, \tau) \le C_d\,Q(H^{p(\tau/\varkappa)}, \varkappa)$. -/
theorem lemma2_tail_reduction {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → Euc d) {ϰ τ : ℝ} (hϰ : 0 < ϰ) (hτ : 0 < τ) :
    concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          concFunc (companionInfDivLaw a
            (⟨symmTailProb (symmLaw μ) (τ / ϰ), symmTailProb_nonneg _ _⟩ : ℝ≥0)) ϰ :=
  concFunc_weightedSumLaw_le_companion_tail μ a hϰ hτ

/-- **Corollary 2** (`main.tex:505-510`):
for any $\varkappa, \tau, \delta > 0$,
$Q(F_a, \tau) \le C_d (1 + \lfloor \varkappa/\delta \rfloor)^d
Q(H^{p(\tau/\varkappa)}, \delta)$. -/
theorem corollary2_tail_reduction_delta {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → Euc d) {ϰ δ τ : ℝ} (hϰ : 0 < ϰ) (hδ : 0 < δ) (hτ : 0 < τ) :
    concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ (2 * d) *
          (1 + (⌊ϰ / δ⌋₊ : ℝ)) ^ d *
            concFunc (companionInfDivLaw a
              (⟨symmTailProb (symmLaw μ) (τ / ϰ), symmTailProb_nonneg _ _⟩ : ℝ≥0)) δ :=
  concFunc_weightedSumLaw_le_companion_tail_delta μ a hϰ hδ hτ

/-- **Lemma 3** (`main.tex:518-528`, Götze–Zaitsev 2022):
for any $\varkappa, \tau > 0$ with $\lambda = \lambda_d(\tau/\varkappa) > 0$,
$Q(F_a, \tau) \le C_d\,\lambda^{-1}\,Q(H^\lambda, \varkappa)$. -/
theorem lemma3_lambda_reduction {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → Euc d) {ϰ τ : ℝ} (hϰ : 0 < ϰ) (hτ : 0 < τ)
    (hlam : 0 < symmLambda d (symmLaw μ) (τ / ϰ)) :
    concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          (symmLambda d (symmLaw μ) (τ / ϰ))⁻¹ *
            concFunc (companionInfDivLaw a
              (⟨symmLambda d (symmLaw μ) (τ / ϰ), hlam.le⟩ : ℝ≥0)) ϰ :=
  concFunc_weightedSumLaw_le_companion_lambda μ a hϰ hτ hlam

/-- Comparison $p(\tau/\varkappa) \le \lambda_d(\tau/\varkappa)$ (`main.tex:530-531`). -/
theorem symmTailProb_le_symmLambda_ratio {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ϰ τ : ℝ} (hϰ : 0 < ϰ) (hτ : 0 < τ) :
    symmTailProb (symmLaw μ) (τ / ϰ) ≤ symmLambda d (symmLaw μ) (τ / ϰ) :=
  symmTailProb_le_symmLambda d (symmLaw μ) (div_pos hτ hϰ)

/-- Monotonicity $Q(H^{\lambda_d(\tau/\varkappa)}, \varkappa) \le
Q(H^{p(\tau/\varkappa)}, \varkappa)$ (`main.tex:531`). -/
theorem concFunc_companion_lambda_le_tail {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → Euc d) {ϰ τ : ℝ} (hϰ : 0 < ϰ) (hτ : 0 < τ) :
    concFunc (companionInfDivLaw a
        (⟨symmLambda d (symmLaw μ) (τ / ϰ), symmLambda_nonneg d _ _⟩ : ℝ≥0)) ϰ ≤
      concFunc (companionInfDivLaw a
        (⟨symmTailProb (symmLaw μ) (τ / ϰ), symmTailProb_nonneg _ _⟩ : ℝ≥0)) ϰ :=
  concFunc_companionInfDivLaw_anti a
    (Subtype.mk_le_mk.mpr (symmTailProb_le_symmLambda_ratio μ hϰ hτ)) ϰ

/-! ### 4. Symmetrized Poisson Representation of $H^1$ (Equation `(18)`) -/

/-- Symmetrized Poisson distribution with parameter $1/4$:
$\mu_0 = e(\frac{1}{4}\delta_1) \ast e(\frac{1}{4}\delta_{-1})$ (`main.tex:540`, eq. `(18)`). -/
def symmPoissonQuarter : Measure ℝ :=
  TauCeti.Probability.compoundPoissonMeasure (1 / 4 : ℝ≥0) (Measure.dirac (1 : ℝ)) ∗
    TauCeti.Probability.compoundPoissonMeasure (1 / 4 : ℝ≥0) (Measure.dirac (-1 : ℝ))

/-- Definitional unfolding of `symmPoissonQuarter`. -/
theorem symmPoissonQuarter_def :
    symmPoissonQuarter =
      TauCeti.Probability.compoundPoissonMeasure (1 / 4 : ℝ≥0) (Measure.dirac (1 : ℝ)) ∗
        TauCeti.Probability.compoundPoissonMeasure (1 / 4 : ℝ≥0) (Measure.dirac (-1 : ℝ)) := by
  unfold symmPoissonQuarter; rfl

instance isProbabilityMeasure_symmPoissonQuarter :
    IsProbabilityMeasure symmPoissonQuarter := by
  rw [symmPoissonQuarter_def]; infer_instance

/-- Characteristic function of `symmPoissonQuarter`:
$\widehat{\mu_0}(u) = \exp(-\frac{1}{2}(1 - \cos u))$. -/
theorem charFun_symmPoissonQuarter (u : ℝ) :
    charFun symmPoissonQuarter u =
      ((Real.exp (-(1 / 2 : ℝ) * (1 - Real.cos u)) : ℝ) : ℂ) := by
  rw [symmPoissonQuarter_def, charFun_conv,
    TauCeti.Probability.charFun_compoundPoissonMeasure,
    TauCeti.Probability.charFun_compoundPoissonMeasure]
  have h1 : charFun (Measure.dirac (1 : ℝ)) u =
      ((Real.cos u : ℝ) : ℂ) + ((Real.sin u : ℝ) : ℂ) * Complex.I := by
    rw [charFun_apply_real, integral_dirac' _ _ (by fun_prop)]
    simp [Complex.exp_ofReal_mul_I]
  have hm1 : charFun (Measure.dirac (-1 : ℝ)) u =
      ((Real.cos u : ℝ) : ℂ) - ((Real.sin u : ℝ) : ℂ) * Complex.I := by
    rw [charFun_apply_real, integral_dirac' _ _ (by fun_prop)]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one]
    rw [show -(u : ℂ) * Complex.I = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp [sub_eq_add_neg]
  rw [h1, hm1, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Characteristic-function identity (`main.tex:539-542`, eq. `(18)`):
with $X_k \sim e(\frac{1}{4}\delta_1) \ast e(\frac{1}{4}\delta_{-1})$,
$\widehat{F_a}(t) = \widehat{H^1}(t)$ for all $t \in \mathbb{R}^d$. -/
theorem charFun_weightedSumLaw_symmPoissonQuarter {d n : ℕ} (a : Fin n → Euc d) (t : Euc d) :
    charFun (weightedSumLaw symmPoissonQuarter a) t =
      charFun (companionInfDivLaw a 1) t := by
  rw [charFun_weightedSumLaw, charFun_companionInfDivLaw]
  simp_rw [charFun_symmPoissonQuarter, ← Complex.ofReal_prod, ← Real.exp_sum, real_inner_comm]
  congr 1
  simp only [NNReal.coe_one, Finset.mul_sum]

/-! ### 5. Sub-Spectral Measure Domination and Counting Identity (`main.tex:599-602`) -/

private lemma finset_sum_measure_apply_s1 {E : Type*} [MeasurableSpace E] {ι : Type*}
    (s : Finset ι) (f : ι → Measure E) (A : Set E) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Measure domination $M \le M^*$ (`main.tex:600`). -/
theorem diracSpectralMeasure_le_symmSpectralMeasure {E : Type*} [AddCommGroup E]
    [MeasurableSpace E] {n : ℕ} (a : Fin n → E) :
    diracSpectralMeasure a ≤ symmSpectralMeasure a := by
  intro S
  rw [diracSpectralMeasure_def, symmSpectralMeasure_def, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, finset_sum_measure_apply_s1, finset_sum_measure_apply_s1]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  simp

/-- Monotonicity $\beta_{r,m}(M, \delta) \le \beta_{r,m}(M^*, \delta)$ (`main.tex:600`). -/
theorem arakBeta_diracSpectral_le_symmSpectral (r : ℕ) {m : ℕ} (hm : 0 < m)
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (δ : ℝ) :
    arakBeta r m (diracSpectralMeasure a) δ ≤ arakBeta r m (symmSpectralMeasure a) δ := by
  have : IsProbabilityMeasure (symmSpectralMeasure a) :=
    isProbabilityMeasure_symmSpectralMeasure hn a
  exact arakBeta_mono_measure r hm (diracSpectralMeasure_le_symmSpectralMeasure a) δ

/-- Counting identity (`main.tex:601-602`): for $n \ge 1$ and any symmetric CGAP $K \in
\mathcal{K}_{r,m}$, $n \cdot (M^*)(\mathbb{R} \setminus [K]_\delta) =
|\{k \in \mathrm{Fin}\,n : a_k \notin [K]_\delta\}|$. -/
theorem symmSpectralMeasure_compl_count {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    {r m : ℕ} {K : Set ℝ} (hK : IsCGAP r m K) (δ : ℝ) :
    (n : ℝ) * (symmSpectralMeasure a).real (closedNhbd K δ)ᶜ =
      ({k : Fin n | a k ∉ closedNhbd K δ}.ncard : ℝ) :=
  symmSpectralMeasure_real_compl_of_symm hn a
    (measurableSet_closedNhbd_of_finite hK.finite δ)
    (neg_mem_closedNhbd_iff (fun _ hy ↦ hK.neg_mem hy) δ)

/-! ### 6. Exact 1D Covering and Euclidean Counterexample to Equation `(2)` for $d = 2$ -/

/-- Exact one-dimensional covering inequality (`main.tex:334-336`, eq. `(2)` for $d = 1$):
$Q(F, \mu) \le (1 + \lfloor \mu / \lambda \rfloor) Q(F, \lambda)$ for any finite measure $F$ on
$\mathbb{R}$ and $\lambda > 0$. -/
theorem concFunc_covering_one_dim (F : Measure ℝ) [IsFiniteMeasure F] {μ lam : ℝ}
    (hlam : 0 < lam) :
    concFunc F μ ≤ (1 + (⌊μ / lam⌋₊ : ℝ)) * concFunc F lam :=
  concFunc_le_mul_real F hlam

/-- Five-point rational configuration in $\overline{B}(0, 19/20) \subset \mathbb{R}^2$ with
pairwise Euclidean distances strictly exceeding $1$. -/
def pentagonPoints : Fin 5 → Euc 2
  | ⟨0, _⟩ => WithLp.toLp 2 ![19 / 20, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![3 / 10, 9 / 10]
  | ⟨2, _⟩ => WithLp.toLp 2 ![-3 / 4, 11 / 20]
  | ⟨3, _⟩ => WithLp.toLp 2 ![-3 / 4, -11 / 20]
  | ⟨4, _⟩ => WithLp.toLp 2 ![3 / 10, -9 / 10]

private lemma pentagonPoints_mem_closedBall (i : Fin 5) :
    pentagonPoints i ∈ Metric.closedBall (0 : Euc 2) ((19 / 10 : ℝ) / 2) := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hrad : ((19 / 10 : ℝ) / 2) = 19 / 20 := by norm_num
  rw [hrad]
  refine (Real.sqrt_le_iff).mpr ⟨by norm_num, ?_⟩
  fin_cases i <;>
    simp [pentagonPoints, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] <;>
    norm_num

private lemma one_lt_norm_pentagonPoints_sub {i₁ i₂ : Fin 5} (hne : i₁ ≠ i₂) :
    (1 : ℝ) < ‖pentagonPoints i₁ - pentagonPoints i₂‖ := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.lt_sqrt zero_le_one).mpr ?_
  fin_cases i₁ <;> fin_cases i₂ <;>
    first
    | exact absurd rfl hne
    | (simp [pentagonPoints, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; norm_num)

/-- **Counterexample to the literal Euclidean reading of equation `(2)` (`main.tex:334-336`) in
dimension $d = 2$**: there exist a Borel probability measure $F$ on $\mathbb{R}^2$ and scales
$\mu = 19/10 > 0$, $\lambda = 1 > 0$ such that $Q(F, \mu) = 1$ while $Q(F, \lambda) = 1/5$,
strictly violating $Q(F, \mu) \le (1 + \lfloor \mu / \lambda \rfloor)^2 Q(F, \lambda)$. -/
theorem not_concFunc_covering_euclidean_without_sqrt_d :
    ∃ (F : Measure (Euc 2)) (_ : IsProbabilityMeasure F) (μ lam : ℝ),
      0 < μ ∧ 0 < lam ∧
      concFunc F μ = 1 ∧
      concFunc F lam ≤ 1 / 5 ∧
      ¬ (concFunc F μ ≤ (1 + (⌊μ / lam⌋₊ : ℝ)) ^ 2 * concFunc F lam) := by
  let F : Measure (Euc 2) := (5 : ℝ≥0∞)⁻¹ • ∑ i : Fin 5, Measure.dirac (pentagonPoints i)
  have hprob : IsProbabilityMeasure F := by
    refine ⟨?_⟩
    rw [_root_.smul_apply, smul_eq_mul, finset_sum_measure_apply_s1]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h1 : concFunc F (19 / 10) = 1 := by
    refine le_antisymm (concFunc_le_one F _) ?_
    have hball1 : F.real (Metric.closedBall (0 : Euc 2) ((19 / 10 : ℝ) / 2)) = 1 := by
      rw [measureReal_def, _root_.smul_apply, smul_eq_mul, finset_sum_measure_apply_s1]
      have hall : ∀ i : Fin 5,
          Measure.dirac (pentagonPoints i) (Metric.closedBall 0 ((19 / 10 : ℝ) / 2)) = 1 :=
        fun i ↦ Measure.dirac_apply_of_mem (pentagonPoints_mem_closedBall i)
      simp_rw [hall]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_ofNat]
      rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), ENNReal.toReal_one]
    exact hball1 ▸ measureReal_closedBall_le_concFunc F 0 (19 / 10)
  have h5 : concFunc F 1 ≤ 1 / 5 := by
    refine concFunc_le_of_forall fun x ↦ ?_
    classical
    let Sx : Finset (Fin 5) :=
      Finset.univ.filter fun i : Fin 5 ↦ pentagonPoints i ∈ Metric.closedBall x ((1 : ℝ) / 2)
    have hcard_le1 : Sx.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i₁ hi₁ i₂ hi₂
      by_contra hne
      have hd₁ : ‖pentagonPoints i₁ - x‖ ≤ 1 / 2 := by
        simpa [Sx, Metric.mem_closedBall, dist_eq_norm] using hi₁
      have hd₂ : ‖pentagonPoints i₂ - x‖ ≤ 1 / 2 := by
        simpa [Sx, Metric.mem_closedBall, dist_eq_norm] using hi₂
      have hgt := one_lt_norm_pentagonPoints_sub hne
      have htri : ‖pentagonPoints i₁ - pentagonPoints i₂‖ ≤
          ‖pentagonPoints i₁ - x‖ + ‖pentagonPoints i₂ - x‖ := by
        calc ‖pentagonPoints i₁ - pentagonPoints i₂‖
            = ‖(pentagonPoints i₁ - x) - (pentagonPoints i₂ - x)‖ := by abel_nf
          _ ≤ ‖pentagonPoints i₁ - x‖ + ‖pentagonPoints i₂ - x‖ := norm_sub_le _ _
      linarith
    have hmeas : MeasurableSet (Metric.closedBall x ((1 : ℝ) / 2)) :=
      Metric.isClosed_closedBall.measurableSet
    have hF_le : F (Metric.closedBall x ((1 : ℝ) / 2)) ≤ (5 : ℝ≥0∞)⁻¹ := by
      rw [_root_.smul_apply, smul_eq_mul, finset_sum_measure_apply_s1]
      have hterm : ∀ i : Fin 5,
          Measure.dirac (pentagonPoints i) (Metric.closedBall x ((1 : ℝ) / 2)) =
            if i ∈ Sx then 1 else 0 := fun i ↦ by
        rw [Measure.dirac_apply' _ hmeas]
        by_cases hi : pentagonPoints i ∈ Metric.closedBall x ((1 : ℝ) / 2)
        · have hiS : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [Set.indicator_of_mem hi, Pi.one_apply]
          simp only [hiS, ↓reduceIte]
        · have hiS : i ∉ Sx := fun h ↦ hi (Finset.mem_filter.mp h).2
          rw [Set.indicator_of_notMem hi]
          simp only [hiS, ↓reduceIte]
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      calc (5 : ℝ≥0∞)⁻¹ * (Sx.card : ℝ≥0∞)
          ≤ (5 : ℝ≥0∞)⁻¹ * 1 := by gcongr; exact_mod_cast hcard_le1
        _ = (5 : ℝ≥0∞)⁻¹ := mul_one _
    rw [measureReal_def]
    calc (F (Metric.closedBall x ((1 : ℝ) / 2))).toReal
        ≤ ((5 : ℝ≥0∞)⁻¹).toReal := ENNReal.toReal_mono (by norm_num) hF_le
      _ = 1 / 5 := by norm_num
  refine ⟨F, hprob, 19 / 10, 1, by norm_num, zero_lt_one, h1, h5, ?_⟩
  intro hbad
  have hfl : ⌊(19 / 10 : ℝ) / 1⌋₊ = 1 := by
    rw [div_one]
    exact Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  rw [hfl, h1] at hbad
  push_cast at hbad
  linarith

/-! ### 7. Lemma 1 and Theorems 1–5 (John GAP Containment & Arak–Zaitsev Bounds) -/

/-- **Lemma 1** (`main.tex:426-436`, Tao–Vu 2008 Theorem 1.6):
there exists an absolute constant $c_1 \ge 1$ such that for every convex symmetric body
$V \subseteq \mathbb{R}^r$ (compact, convex, symmetric, nonempty interior) and every full-rank
discrete lattice $\Lambda \subseteq \mathbb{R}^r$, there exist $l \le r$ and a proper symmetric GAP
$P$ in $\Lambda$ satisfying
$\mathrm{Image}(P) \subseteq V \cap \Lambda \subseteq \mathrm{Image}(P^{(c_1 r)^{3r/2}})$. -/
theorem lemma1_john_gap :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      ∀ (r : ℕ) {V : Set (Euc r)},
        IsCompact V → Convex ℝ V → (∀ x ∈ V, -x ∈ V) → (interior V).Nonempty →
        ∀ (Λ : Submodule ℤ (Euc r)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
          {t : ℝ}, t = (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) → ∀ (ht : 0 < t),
          ∃ (l : ℕ) (P : SymmGAP (Euc r) l),
            l ≤ r ∧
            P.IsProper ∧
            (∀ i : Fin l, P.gen i ∈ Λ) ∧
            P.image ⊆ V ∩ (Λ : Set (Euc r)) ∧
            V ∩ (Λ : Set (Euc r)) ⊆ (P.dilate ht).image := by
  obtain ⟨c₁, hc₁, hjohn⟩ := tao_vu_john_symmGAP_inter
  refine ⟨c₁, hc₁, fun r {V} hcomp hconv hsymm hint Λ _ _ {t} ht_eq ht ↦ ?_⟩
  obtain ⟨l, P, hlr, hprop, hgen, hsub1, hsub2, _⟩ :=
    hjohn r hcomp hconv hsymm hint Λ ht_eq ht
  exact ⟨l, P, hlr, hprop, fun i ↦ (hgen i).1, hsub1, hsub2⟩

/-- **Theorem 1** (`main.tex:556-568`, Arak 1982; Arak–Zaitsev 1986 Ch. II
Theorem 4.3): for $D = e(\alpha W)$ with $\alpha > 0$, probability measure $W$ on $\mathbb{R}$,
$\tau \ge 0$, $r \in \mathbb{N}_0$, and $m \ge 1$ with $\beta_{r,m}(W, \tau) > 0$,
$$Q(D, \tau) \le c_2^{r+1} \biggl(\frac{1}{m \sqrt{\alpha \beta_{r,m}(W, \tau)}} +
\frac{(r + 1)^{5r/2}}{(\alpha \beta_{r,m}(W, \tau))^{(r+1)/2}}\biggr).$$ -/
theorem theorem1_arak_cgap_bound :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧
      ∀ (α : ℝ≥0), 0 < α → ∀ (W : Measure ℝ) [IsProbabilityMeasure W]
        {τ : ℝ}, 0 ≤ τ → ∀ (r : ℕ) {m : ℕ}, 0 < m →
        0 < arakBeta r m W τ →
        concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ ≤
          c₂ ^ (r + 1) *
            (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * arakBeta r m W τ)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((α : ℝ) * arakBeta r m W τ) ^ (((r : ℝ) + 1) / 2))) :=
  arak_compoundPoisson_cgap_bound

/-- **Theorem 2** (`main.tex:579-588`):
there exists an absolute constant $c_3 \ge 1$ such that for all $n \ge 1$, $a \in \mathbb{R}^n$,
$\mu$ a probability measure on $\mathbb{R}$, $\varkappa, \delta, \tau > 0$, $r \in \mathbb{N}_0$,
and $m \ge 1$ with $p(\tau/\varkappa) > 0$ and $\beta_{r,m}(M^*, \delta) > 0$,
$$Q(F_a, \tau) \le c_3^{r+1} (1 + \lfloor \varkappa / \delta \rfloor)
\biggl(\frac{1}{m \sqrt{n p(\tau/\varkappa) \beta_{r,m}(M^*, \delta)}} +
\frac{(r + 1)^{5r/2}}{(n p(\tau/\varkappa) \beta_{r,m}(M^*, \delta))^{(r+1)/2}}\biggr).$$ -/
theorem theorem2_weightedSum_cgap_tail :
    ∃ c₃ : ℝ, 1 ≤ c₃ ∧
      ∀ {n : ℕ}, 0 < n → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → ℝ)
        {ϰ δ τ : ℝ}, 0 < ϰ → 0 < δ → 0 < τ →
        ∀ (r : ℕ) {m : ℕ}, 0 < m →
        0 < symmTailProb (symmLaw μ) (τ / ϰ) →
        0 < arakBeta r m (symmSpectralMeasure a) δ →
        concFunc (weightedSumLawReal μ a) τ ≤
          c₃ ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
            (1 / ((m : ℝ) *
                Real.sqrt ((n : ℝ) * symmTailProb (symmLaw μ) (τ / ϰ) *
                  arakBeta r m (symmSpectralMeasure a) δ)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((n : ℝ) * symmTailProb (symmLaw μ) (τ / ϰ) *
                  arakBeta r m (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))) := by
  obtain ⟨c, hc, hcomp⟩ := concFunc_companionInfDivLaw_le_arakBeta
  have h96pi : 1 ≤ 96 * Real.pi := by nlinarith [Real.pi_gt_three]
  refine ⟨96 * Real.pi * c, one_le_mul_of_one_le_of_one_le h96pi hc, ?_⟩
  intro n hn μ _ a ϰ δ τ hϰ hδ hτ r m hm hp hβ
  let bp : ℝ≥0 := ⟨symmTailProb (symmLaw μ) (τ / ϰ), hp.le⟩
  have hbp : 0 < bp := hp
  have h1 := concFunc_weightedSumLawReal_le_companion_tail μ a hϰ hτ
  have h2 := concFunc_le_mul_real (companionInfDivLaw a bp) hδ (μ := ϰ)
  have h3 := hcomp hn a bp hbp hδ.le r hm hβ
  have hpow : 96 * Real.pi * c ^ (r + 1) ≤ (96 * Real.pi * c) ^ (r + 1) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using pow_le_pow_right₀ h96pi (Nat.succ_pos r)
  calc concFunc (weightedSumLawReal μ a) τ
      ≤ 96 * Real.pi * concFunc (companionInfDivLaw a bp) ϰ := h1
    _ ≤ 96 * Real.pi * ((1 + (⌊ϰ / δ⌋₊ : ℝ)) * concFunc (companionInfDivLaw a bp) δ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 96 * Real.pi * ((1 + (⌊ϰ / δ⌋₊ : ℝ)) *
          (c ^ (r + 1) *
            (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * (bp : ℝ) *
                arakBeta r m (symmSpectralMeasure a) δ)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((n : ℝ) * (bp : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^
                  (((r : ℝ) + 1) / 2))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    _ = (96 * Real.pi * c ^ (r + 1)) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
          (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * symmTailProb (symmLaw μ) (τ / ϰ) *
              arakBeta r m (symmSpectralMeasure a) δ)) +
            ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
              (((n : ℝ) * symmTailProb (symmLaw μ) (τ / ϰ) *
                arakBeta r m (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))) := by
        change _ = (96 * Real.pi * c ^ (r + 1)) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
          (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * (bp : ℝ) *
              arakBeta r m (symmSpectralMeasure a) δ)) +
            ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
              (((n : ℝ) * (bp : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^
                (((r : ℝ) + 1) / 2)))
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)

/-- **Theorem 3** (`main.tex:607-618`):
for any lower bound $\lambda_0 > 0$, there exists $c_4 \ge 1$ such that whenever
$\lambda_1(\tau/\varkappa) \ge \lambda_0$ and $\beta_{r,m}(M^*, \delta) > 0$,
$$Q(F_a, \tau) \le c_4^{r+1} (1 + \lfloor \varkappa / \delta \rfloor)
\biggl(\frac{1}{m \sqrt{n \beta_{r,m}(M^*, \delta)}} +
\frac{(r + 1)^{5r/2}}{(n \beta_{r,m}(M^*, \delta))^{(r+1)/2}}\biggr).$$ -/
theorem theorem3_weightedSum_cgap_lambda {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ c₄ : ℝ, 1 ≤ c₄ ∧
      ∀ {n : ℕ}, 0 < n → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → ℝ)
        {ϰ δ τ : ℝ}, 0 < ϰ → 0 < δ → 0 < τ →
        ∀ (r : ℕ) {m : ℕ}, 0 < m →
        lam₀ ≤ symmLambda 1 (symmLaw μ) (τ / ϰ) →
        0 < arakBeta r m (symmSpectralMeasure a) δ →
        concFunc (weightedSumLawReal μ a) τ ≤
          c₄ ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
            (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))) := by
  obtain ⟨c, hc, hcomp⟩ := concFunc_companionInfDivLaw_le_arakBeta
  have h96pi : 1 ≤ 96 * Real.pi := by nlinarith [Real.pi_gt_three]
  set K : ℝ := max 1 (lam₀⁻¹)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK32 : 1 ≤ K ^ ((3 : ℝ) / 2) := Real.one_le_rpow hK1 (by positivity)
  refine ⟨96 * Real.pi * K ^ ((3 : ℝ) / 2) * c,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h96pi hK32) hc, ?_⟩
  intro n hn μ _ a ϰ δ τ hϰ hδ hτ r m hm hlam_ge hβ
  set lam : ℝ := symmLambda 1 (symmLaw μ) (τ / ϰ)
  have hlam : 0 < lam := hlam₀.trans_le hlam_ge
  let bl : ℝ≥0 := ⟨lam, hlam.le⟩
  have hbl : 0 < bl := hlam
  have h1 := concFunc_weightedSumLawReal_le_companion_lambda μ a hϰ hτ hlam
  have h2 := concFunc_le_mul_real (companionInfDivLaw a bl) hδ (μ := ϰ)
  have h3 := hcomp hn a bl hbl hδ.le r hm hβ
  set B : ℝ := (n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB_pos : 0 < B := mul_pos hn_pos hβ
  have hlam_inv_le : lam⁻¹ ≤ K :=
    (inv_anti₀ hlam₀ hlam_ge).trans (le_max_right 1 (lam₀⁻¹))
  have hsqrt_lam_inv : (Real.sqrt lam)⁻¹ ≤ K ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_inv, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by positivity) hlam_inv_le (by positivity)
  have hK_32_eq : K * K ^ ((1 : ℝ) / 2) = K ^ ((3 : ℝ) / 2) := by
    have hpow1 : K ^ (1 : ℝ) * K ^ ((1 : ℝ) / 2) = K ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hK1)]
      norm_num
    rwa [Real.rpow_one] at hpow1
  have hK_pow1 : lam⁻¹ * (Real.sqrt lam)⁻¹ ≤ (K ^ ((3 : ℝ) / 2)) ^ (r + 1) := by
    calc lam⁻¹ * (Real.sqrt lam)⁻¹
        ≤ K * K ^ ((1 : ℝ) / 2) :=
          mul_le_mul hlam_inv_le hsqrt_lam_inv (by positivity) (by positivity)
      _ = K ^ ((3 : ℝ) / 2) := hK_32_eq
      _ ≤ (K ^ ((3 : ℝ) / 2)) ^ (r + 1) := by
          simpa using pow_le_pow_right₀ hK32 (Nat.succ_pos r)
  have hK_pow2 : lam⁻¹ * ((lam ^ (((r : ℝ) + 1) / 2))⁻¹) ≤ (K ^ ((3 : ℝ) / 2)) ^ (r + 1) := by
    have hrpow_inv : (lam ^ (((r : ℝ) + 1) / 2))⁻¹ ≤ (K ^ ((1 : ℝ) / 2)) ^ (r + 1) := by
      rw [← Real.inv_rpow hlam.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : (1 : ℝ) / 2 * ((r + 1 : ℕ) : ℝ) = ((r : ℝ) + 1) / 2 := by push_cast; ring
      rw [hexp]
      exact Real.rpow_le_rpow (by positivity) hlam_inv_le (by positivity)
    have hK_pow_r : K ≤ K ^ (r + 1) := by simpa using pow_le_pow_right₀ hK1 (Nat.succ_pos r)
    calc lam⁻¹ * (lam ^ (((r : ℝ) + 1) / 2))⁻¹
        ≤ K * (K ^ ((1 : ℝ) / 2)) ^ (r + 1) :=
          mul_le_mul hlam_inv_le hrpow_inv (by positivity) (by positivity)
      _ ≤ K ^ (r + 1) * (K ^ ((1 : ℝ) / 2)) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right hK_pow_r (by positivity)
      _ = (K * K ^ ((1 : ℝ) / 2)) ^ (r + 1) := (mul_pow _ _ _).symm
      _ = (K ^ ((3 : ℝ) / 2)) ^ (r + 1) := by rw [hK_32_eq]
  have hscale_terms :
      lam⁻¹ * (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * (bl : ℝ) *
          arakBeta r m (symmSpectralMeasure a) δ)) +
        ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
          (((n : ℝ) * (bl : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^
            (((r : ℝ) + 1) / 2))) ≤
      (K ^ ((3 : ℝ) / 2)) ^ (r + 1) *
        (1 / ((m : ℝ) * Real.sqrt B) +
          ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (B ^ (((r : ℝ) + 1) / 2))) := by
    have hbl_B : (n : ℝ) * (bl : ℝ) * arakBeta r m (symmSpectralMeasure a) δ = lam * B := by
      change (n : ℝ) * lam * arakBeta r m (symmSpectralMeasure a) δ = lam * B
      dsimp only [B]; ring
    rw [hbl_B, Real.sqrt_mul hlam.le, Real.mul_rpow hlam.le hB_pos.le, mul_add, mul_add]
    refine add_le_add ?_ ?_
    · have heq : lam⁻¹ * (1 / ((m : ℝ) * (Real.sqrt lam * Real.sqrt B))) =
          (lam⁻¹ * (Real.sqrt lam)⁻¹) * (1 / ((m : ℝ) * Real.sqrt B)) := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        field_simp [hlam.ne', (Real.sqrt_pos.mpr hlam).ne', (Real.sqrt_pos.mpr hB_pos).ne', hm_ne]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hK_pow1 (by positivity)
    · have heq : lam⁻¹ * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
          (lam ^ (((r : ℝ) + 1) / 2) * B ^ (((r : ℝ) + 1) / 2))) =
          (lam⁻¹ * (lam ^ (((r : ℝ) + 1) / 2))⁻¹) *
            (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (B ^ (((r : ℝ) + 1) / 2))) := by
        field_simp [hlam.ne', (Real.rpow_pos_of_pos hlam _).ne',
          (Real.rpow_pos_of_pos hB_pos _).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right hK_pow2 (by positivity)
  have h96_pow : 96 * Real.pi ≤ (96 * Real.pi) ^ (r + 1) := by
    simpa using pow_le_pow_right₀ h96pi (Nat.succ_pos r)
  calc concFunc (weightedSumLawReal μ a) τ
      ≤ 96 * Real.pi * lam⁻¹ * concFunc (companionInfDivLaw a bl) ϰ := h1
    _ ≤ 96 * Real.pi * lam⁻¹ *
          ((1 + (⌊ϰ / δ⌋₊ : ℝ)) * concFunc (companionInfDivLaw a bl) δ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 96 * Real.pi * lam⁻¹ *
          ((1 + (⌊ϰ / δ⌋₊ : ℝ)) *
            (c ^ (r + 1) *
              (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * (bl : ℝ) *
                  arakBeta r m (symmSpectralMeasure a) δ)) +
                ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                  (((n : ℝ) * (bl : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^
                    (((r : ℝ) + 1) / 2))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    _ = 96 * Real.pi * c ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
          (lam⁻¹ * (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * (bl : ℝ) *
              arakBeta r m (symmSpectralMeasure a) δ)) +
            ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
              (((n : ℝ) * (bl : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^
                (((r : ℝ) + 1) / 2)))) := by ring
    _ ≤ (96 * Real.pi) ^ (r + 1) * c ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
          ((K ^ ((3 : ℝ) / 2)) ^ (r + 1) *
            (1 / ((m : ℝ) * Real.sqrt B) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (B ^ (((r : ℝ) + 1) / 2)))) := by
        refine mul_le_mul ?_ hscale_terms (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h96_pow (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]; dsimp only [B]; ring

/-- **Theorem 4** (`main.tex:650-662`, Zaitsev 2016):
there exist absolute constants $c_5, c_6 \ge 1$ such that for any compound Poisson law
$D = e(\alpha W)$ ($\alpha > 0$, probability measure $W$ on $\mathbb{R}$), $\tau \ge 0$,
$r \in \mathbb{N}_0$, and $s \ge 1$ with $\gamma_{r,s}(W, \tau) > 0$,
$$Q(D, \tau) \le c_5^{r+1} \biggl(\frac{(c_6 r + 1)^{3 r^2 / 2}}
  {s \sqrt{\alpha \gamma_{r,s}(W, \tau)}}
+ \frac{(r + 1)^{5 r / 2}}{(\alpha \gamma_{r,s}(W, \tau))^{(r+1)/2}}\biggr).$$ -/
theorem theorem4_zaitsev_gap_bound :
    ∃ c₅ c₆ : ℝ, 1 ≤ c₅ ∧ 1 ≤ c₆ ∧
      ∀ (α : ℝ≥0), 0 < α → ∀ (W : Measure ℝ) [IsProbabilityMeasure W]
        {τ : ℝ}, 0 ≤ τ → ∀ (r : ℕ) {s : ℕ}, 0 < s →
        0 < arakGamma r s W τ →
        concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ ≤
          c₅ ^ (r + 1) *
            ((c₆ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) /
                ((s : ℝ) * Real.sqrt ((α : ℝ) * arakGamma r s W τ)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((α : ℝ) * arakGamma r s W τ) ^ (((r : ℝ) + 1) / 2))) := by
  obtain ⟨c₂, hc₂, harak⟩ := arak_compoundPoisson_cgap_bound
  obtain ⟨c₁, hc₁, hjohn⟩ := arakGamma_le_arakBeta_of_john
  refine ⟨6 * c₂, c₁, by linarith, hc₁, ?_⟩
  intro α hα W _ τ hτ r s hs hγ
  obtain ⟨m, hm, hγ_le_β, hm_inv⟩ := hjohn r hs W τ
  have hβ : 0 < arakBeta r m W τ := hγ.trans_le hγ_le_β
  have hbound := harak α hα W hτ r hm hβ
  have hα_pos : 0 < (α : ℝ) := hα
  have hαβ_ge : (α : ℝ) * arakGamma r s W τ ≤ (α : ℝ) * arakBeta r m W τ :=
    mul_le_mul_of_nonneg_left hγ_le_β hα_pos.le
  have hBr_le : 2 * (2 * (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) + 1) ^ r ≤
      6 ^ (r + 1) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
    have hbase_le : (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) ≤
        (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ)) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h1_le : 1 ≤ (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ)) / 2) :=
      Real.one_le_rpow
        (by linarith [mul_nonneg (zero_le_one.trans hc₁) (Nat.cast_nonneg (α := ℝ) r)])
        (by positivity)
    have hstep : 2 * (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) + 1 ≤
        3 * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ)) / 2) := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) hstep r
    rw [mul_pow, ← Real.rpow_natCast ((c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ)) / 2)) r,
      ← Real.rpow_mul (by positivity)] at hpow
    have hexp : (3 * (r : ℝ)) / 2 * (r : ℝ) = (3 * (r : ℝ) ^ 2) / 2 := by ring
    rw [hexp] at hpow
    have h23 : 2 * (3 : ℝ) ^ r ≤ 6 ^ (r + 1) := by
      calc 2 * (3 : ℝ) ^ r ≤ 6 * (6 : ℝ) ^ r :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) r)
              (by positivity) (by norm_num)
        _ = 6 ^ (r + 1) := by rw [pow_succ']
    calc 2 * (2 * (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) + 1) ^ r
        ≤ 2 * ((3 : ℝ) ^ r * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left hpow zero_le_two
      _ = (2 * (3 : ℝ) ^ r) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) := by ring
      _ ≤ 6 ^ (r + 1) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h23 (by positivity)
  have hterm1 : 1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * arakBeta r m W τ)) ≤
      6 ^ (r + 1) * ((c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) /
        ((s : ℝ) * Real.sqrt ((α : ℝ) * arakGamma r s W τ))) := by
    have hsqrt_le : (Real.sqrt ((α : ℝ) * arakBeta r m W τ))⁻¹ ≤
        (Real.sqrt ((α : ℝ) * arakGamma r s W τ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hα_pos hγ)) (Real.sqrt_le_sqrt hαβ_ge)
    have hm_le : 1 / (m : ℝ) ≤
        6 ^ (r + 1) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) / (s : ℝ) :=
      hm_inv.trans (div_le_div_of_nonneg_right hBr_le (Nat.cast_nonneg s))
    calc 1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * arakBeta r m W τ))
        = (1 / (m : ℝ)) * (Real.sqrt ((α : ℝ) * arakBeta r m W τ))⁻¹ := by
          rw [one_div, mul_inv, ← one_div]
      _ ≤ (6 ^ (r + 1) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) / (s : ℝ)) *
            (Real.sqrt ((α : ℝ) * arakGamma r s W τ))⁻¹ :=
          mul_le_mul hm_le hsqrt_le (by positivity) (by positivity)
      _ = _ := by ring
  have hterm2 : ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
        (((α : ℝ) * arakBeta r m W τ) ^ (((r : ℝ) + 1) / 2)) ≤
      6 ^ (r + 1) * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
        (((α : ℝ) * arakGamma r s W τ) ^ (((r : ℝ) + 1) / 2))) := by
    have hrpow_le : (((α : ℝ) * arakBeta r m W τ) ^ (((r : ℝ) + 1) / 2))⁻¹ ≤
        (((α : ℝ) * arakGamma r s W τ) ^ (((r : ℝ) + 1) / 2))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hα_pos hγ) _)
        (Real.rpow_le_rpow (by positivity) hαβ_ge (by positivity))
    have h6 : (1 : ℝ) ≤ 6 ^ (r + 1) := one_le_pow₀ (by norm_num)
    calc ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
            (((α : ℝ) * arakBeta r m W τ) ^ (((r : ℝ) + 1) / 2))
        ≤ 1 * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
            (((α : ℝ) * arakGamma r s W τ) ^ (((r : ℝ) + 1) / 2))) := by
          rw [one_mul, div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ ≤ 6 ^ (r + 1) * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
            (((α : ℝ) * arakGamma r s W τ) ^ (((r : ℝ) + 1) / 2))) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
  refine hbound.trans ?_
  calc c₂ ^ (r + 1) *
        (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * arakBeta r m W τ)) +
          ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
            (((α : ℝ) * arakBeta r m W τ) ^ (((r : ℝ) + 1) / 2)))
      ≤ c₂ ^ (r + 1) *
          (6 ^ (r + 1) * ((c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) /
              ((s : ℝ) * Real.sqrt ((α : ℝ) * arakGamma r s W τ))) +
            6 ^ (r + 1) * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
              (((α : ℝ) * arakGamma r s W τ) ^ (((r : ℝ) + 1) / 2)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = (6 * c₂) ^ (r + 1) *
          ((c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) /
              ((s : ℝ) * Real.sqrt ((α : ℝ) * arakGamma r s W τ)) +
            ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
              (((α : ℝ) * arakGamma r s W τ) ^ (((r : ℝ) + 1) / 2))) := by
        rw [mul_pow]; ring

/-- **Theorem 5** (`main.tex:667-678`):
for any lower bound $\lambda_0 > 0$, there exist $c_7, c_8 \ge 1$ such that whenever
$\lambda_1(\tau/\varkappa) \ge \lambda_0$ and $\gamma_{r,s}(M^*, \delta) > 0$,
$$Q(F_a, \tau) \le c_7^{r+1} (1 + \lfloor \varkappa / \delta \rfloor)
\biggl(\frac{(c_8 r + 1)^{3 r^2 / 2}}{s \sqrt{n \gamma_{r,s}(M^*, \delta)}} +
\frac{(r + 1)^{5 r / 2}}{(n \gamma_{r,s}(M^*, \delta))^{(r+1)/2}}\biggr).$$ -/
theorem theorem5_weightedSum_gap_lambda {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ c₇ c₈ : ℝ, 1 ≤ c₇ ∧ 1 ≤ c₈ ∧
      ∀ {n : ℕ}, 0 < n → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → ℝ)
        {ϰ δ τ : ℝ}, 0 < ϰ → 0 < δ → 0 < τ →
        ∀ (r : ℕ) {s : ℕ}, 0 < s →
        lam₀ ≤ symmLambda 1 (symmLaw μ) (τ / ϰ) →
        0 < arakGamma r s (symmSpectralMeasure a) δ →
        concFunc (weightedSumLawReal μ a) τ ≤
          c₇ ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
            ((c₈ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) /
                ((s : ℝ) * Real.sqrt ((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))) := by
  obtain ⟨c₄, hc₄, hth3⟩ := theorem3_weightedSum_cgap_lambda hlam₀
  obtain ⟨c₁, hc₁, hjohn⟩ := arakGamma_le_arakBeta_of_john
  refine ⟨6 * c₄, c₁, by linarith, hc₁, ?_⟩
  intro n hn μ _ a ϰ δ τ hϰ hδ hτ r s hs hlam_ge hγ
  have : IsProbabilityMeasure (symmSpectralMeasure a) :=
    isProbabilityMeasure_symmSpectralMeasure hn a
  obtain ⟨m, hm, hγ_le_β, hm_inv⟩ := hjohn r hs (symmSpectralMeasure a) δ
  have hβ : 0 < arakBeta r m (symmSpectralMeasure a) δ := hγ.trans_le hγ_le_β
  have hbound := hth3 hn μ a hϰ hδ hτ r hm hlam_ge hβ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnβ_ge : (n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ ≤
      (n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ :=
    mul_le_mul_of_nonneg_left hγ_le_β hn_pos.le
  have hBr_le : 2 * (2 * (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) + 1) ^ r ≤
      6 ^ (r + 1) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
    have hbase_le : (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) ≤
        (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ)) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h1_le : 1 ≤ (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ)) / 2) :=
      Real.one_le_rpow
        (by linarith [mul_nonneg (zero_le_one.trans hc₁) (Nat.cast_nonneg (α := ℝ) r)])
        (by positivity)
    have hstep : 2 * (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) + 1 ≤
        3 * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ)) / 2) := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) hstep r
    rw [mul_pow, ← Real.rpow_natCast ((c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ)) / 2)) r,
      ← Real.rpow_mul (by positivity)] at hpow
    have hexp : (3 * (r : ℝ)) / 2 * (r : ℝ) = (3 * (r : ℝ) ^ 2) / 2 := by ring
    rw [hexp] at hpow
    have h23 : 2 * (3 : ℝ) ^ r ≤ 6 ^ (r + 1) := by
      calc 2 * (3 : ℝ) ^ r ≤ 6 * (6 : ℝ) ^ r :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) r)
              (by positivity) (by norm_num)
        _ = 6 ^ (r + 1) := by rw [pow_succ']
    calc 2 * (2 * (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) + 1) ^ r
        ≤ 2 * ((3 : ℝ) ^ r * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left hpow zero_le_two
      _ = (2 * (3 : ℝ) ^ r) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) := by ring
      _ ≤ 6 ^ (r + 1) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right h23 (by positivity)
  have hterm1 : 1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ)) ≤
      6 ^ (r + 1) * ((c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) /
        ((s : ℝ) * Real.sqrt ((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ))) := by
    have hsqrt_le : (Real.sqrt ((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ))⁻¹ ≤
        (Real.sqrt ((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hn_pos hγ)) (Real.sqrt_le_sqrt hnβ_ge)
    have hm_le : 1 / (m : ℝ) ≤
        6 ^ (r + 1) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) / (s : ℝ) :=
      hm_inv.trans (div_le_div_of_nonneg_right hBr_le (Nat.cast_nonneg s))
    calc 1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ))
        = (1 / (m : ℝ)) * (Real.sqrt ((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ))⁻¹ := by
          rw [one_div, mul_inv, ← one_div]
      _ ≤ (6 ^ (r + 1) * (c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) / (s : ℝ)) *
            (Real.sqrt ((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ))⁻¹ :=
          mul_le_mul hm_le hsqrt_le (by positivity) (by positivity)
      _ = _ := by ring
  have hterm2 : ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
        (((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2)) ≤
      6 ^ (r + 1) * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
        (((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))) := by
    have hrpow_le :
        (((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))⁻¹ ≤
        (((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hn_pos hγ) _)
        (Real.rpow_le_rpow (by positivity) hnβ_ge (by positivity))
    have h6 : (1 : ℝ) ≤ 6 ^ (r + 1) := one_le_pow₀ (by norm_num)
    calc ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
            (((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))
        ≤ 1 * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
            (((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))) := by
          rw [one_mul, div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ ≤ 6 ^ (r + 1) * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
            (((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
  refine hbound.trans ?_
  calc c₄ ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
        (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ)) +
          ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
            (((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2)))
      ≤ c₄ ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
          (6 ^ (r + 1) * ((c₁ * (r : ℝ) + 1) ^ ((3 * (r : ℝ) ^ 2) / 2) /
              ((s : ℝ) * Real.sqrt ((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ))) +
            6 ^ (r + 1) * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
              (((n : ℝ) * arakGamma r s (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end Papers.arxiv_2304_02268
