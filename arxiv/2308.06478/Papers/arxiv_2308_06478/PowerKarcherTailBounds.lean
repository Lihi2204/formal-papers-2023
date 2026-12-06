module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang,
"Tail bounds for Multivariate Random Tensor Means", arXiv:2308.06478 (v1),
https://arxiv.org/abs/2308.06478. Original paper copyright (c) 2023 Shih-Yu Chang,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated, verified, and formalized in Lean 4 (with statement repairs documented in
README.md#formalization-notes); no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2308_06478.DeformedMeanBounds
public import Papers.arxiv_2308_06478.KarcherMean

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Tail Bounds for Multivariate Random Tensor Power Means and the Karcher Mean

Sections 5–7 (Theorem 3, Corollary 1, Theorem 4, and Theorem 5) of Shih-Yu Chang,
*Tail bounds for Multivariate Random Tensor Means* (`arXiv:2308.06478v1`), covering:

1. **Section 5 (Theorem 3 and Corollary 1)**:
   Extremal-eigenvalue Loewner power bounds and random-tensor Markov tail bounds for the
   multivariate weighted power mean $\mathfrak{P}_{\bm{w}, \pm q}$ ($0 < q \le 1$) and, by passing
   to the limit $q \to 0^+$, for the Karcher mean $\mathfrak{G}_{\bm{w}}$.
2. **Section 6 (Theorem 4)**:
   Two-sided extremal-eigenvalue Loewner power sandwiches and random-tensor Markov tail bounds
   for $\mathfrak{P}_{\bm{w}, q}$ across all $q \in [-1, 1]$ (relating $q$ to $q/p$ for $p \ge 1$
   and $qp$ to $q$ for $0 < p \le 1$), together with a sharp `2 × 2` counterexample to the stray
   extra factor $\mathfrak{P}_{\bm{w}, q}(\mathcal{X}_1, \dots, \mathcal{X}_k)$ printed in
   Eq. (128).
3. **Section 7 (Theorem 5)**:
   Reverse Kantorovich Loewner bounds and random-tensor Markov tail bounds for
   $\mathfrak{P}_{\bm{w}, q}$ ($q \in (0, 1]$ and $q \in [-1, 0)$), together with sharp `2 × 2`
   counterexamples to both unrepaired Eqs. (141) and (142) at
   $r = 1$ caused by the swapped $\lambda_{\min}$ / $\lambda_{\max}$ factors.
4. **Intended-domain witness**:
   Concrete non-commuting `2 × 2` positive definite complex matrices satisfying all hypotheses of
   Theorems 3, 4, 5, and Corollary 1.

## Main declarations and source correspondence

- **Section 5 — Theorem 3 (Eqs. 98–101)**:
  `eigMin_rpow_sub_one_smul_weightedPowerMean_le`,
  `weightedPowerMean_neg_rpow_le_eigMax_rpow_sub_one_smul`,
  `weightedPowerMean_rpow_le_eigMin_rpow_sub_one_smul`,
  `eigMax_rpow_sub_one_smul_weightedPowerMean_neg_le`,
  `probReal_weightedPowerMean_ge_one_lower`, `probReal_weightedPowerMean_neg_ge_one_upper`,
  `probReal_weightedPowerMean_le_one_upper`, `probReal_weightedPowerMean_neg_le_one_lower`.
- **Section 5 — Corollary 1 (Eqs. 104–111)**:
  `eigMin_rpow_sub_one_smul_karcherMean_le`, `karcherMean_rpow_le_eigMax_rpow_sub_one_smul`,
  `eigMax_rpow_sub_one_smul_karcherMean_le`, `karcherMean_rpow_le_eigMin_rpow_sub_one_smul`,
  `probReal_karcherMean_ge_one_lower`, `probReal_karcherMean_ge_one_upper`,
  `probReal_karcherMean_le_one_lower`, `probReal_karcherMean_le_one_upper`.
- **Section 6 — Theorem 4 (Eqs. 126–131)**:
  `weightedPowerMean_div_bounds`, `weightedPowerMean_mul_bounds`,
  `probReal_weightedPowerMean_div_lower`, `probReal_weightedPowerMean_div_upper`,
  `probReal_weightedPowerMean_mul_lower`, `probReal_weightedPowerMean_mul_upper`,
  `not_probReal_weightedPowerMean_mul_lower_stray_factor_fin_two`.
- **Section 7 — Theorem 5 (Eqs. 141–149)**:
  `not_weightedPowerMean_rpow_le_kantorovich_eigMin_fin_two`,
  `not_kantorovich_inv_eigMax_le_weightedPowerMean_neg_rpow_fin_two`,
  `weightedPowerMean_rpow_le_kantorovich_eigMax`,
  `probReal_weightedPowerMean_rpow_not_le_le_kantorovich`,
  `kantorovich_inv_eigMin_le_weightedPowerMean_neg_rpow`,
  `probReal_kantorovich_inv_weightedPowerMean_neg_not_le_le`.
- **Intended-domain non-commuting witness**:
  `exists_noncomm_power_karcher_witness_fin_two`.

## Formalization Notes

1. **Threshold exponent $\mathcal{C}^{-1}$ vs. $\mathcal{C}^{-r}$ in Theorem 3 and Theorem 5
   (`arXiv:2308.06478v1`)**:
   As in `Papers/arxiv_2308_06478/TensorPreliminaries.lean`, homogeneity for $r > 1$ requires
   $\mathcal{C}^{-r}$ rather than $\mathcal{C}^{-1}$ on the right-hand side.
2. **Stray extra factor in Eq. (128) (Theorem 4, `arXiv:2308.06478v1`)**:
   Eq. (128) inserts an extra factor
   $\mathfrak{P}_{\bm{w}, q}(\mathcal{X}_1, \dots, \mathcal{X}_k)$ inside the $r$-th power on the
   right-hand side (which does not follow from Eq. (131) and fails even at
   $r = 1$, `not_probReal_weightedPowerMean_mul_lower_stray_factor_fin_two`); omitting that stray
   factor yields `probReal_weightedPowerMean_mul_lower`.
3. **Swapped extremal eigenvalues in Theorem 5 (Eqs. 141, 142, and 149,
   `arXiv:2308.06478v1`)**:
   As in Theorem 6, applying Lemma 10 to a contraction instead of an
   expansion swapped $\lambda_{\min}$ and $\lambda_{\max}$, causing Eqs. (149), (141),
   and (142) to fail even at $r = 1$
   (`not_weightedPowerMean_rpow_le_kantorovich_eigMin_fin_two`,
   `not_kantorovich_inv_eigMax_le_weightedPowerMean_neg_rpow_fin_two`). Pairing $K_1 K_2^{1/q}$
   with $\lambda_{\max}^{p-1}$ for $q \in (0, 1]$ and $K_1^{-1} (K'_2)^{1/q}$ with
   $\lambda_{\min}^{p-1}$ for $q \in [-1, 0)$ repairs both bounds.
-/

public section
noncomputable section

open Finset Filter Matrix MeasureTheory Set TauCeti Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2308_06478

/-! ### Private Algebraic, Spectral, and Measurability Helpers -/

section Helpers
private lemma real_smul_le_smul_mat {n : Type*} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix n n ℂ}
    (h : A ≤ B) : c • A ≤ c • B := Matrix.le_iff.mpr (smul_sub c B A ▸ (Matrix.le_iff.mp h).smul hc)

private lemma smul_le_smul_of_posDef {n : Type*} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {X : Matrix n n ℂ}
    (hX : X.PosDef) : c₁ • X ≤ c₂ • X :=
  Matrix.le_iff.mpr (by rw [← sub_smul]; exact hX.posSemidef.smul (sub_nonneg.mpr hc))

private lemma rpow_half_smul_mul {n : Type*} [Fintype n] {c : ℝ} (hc : 0 < c) (Z P : Matrix n n ℂ) :
    (c ^ ((1 : ℝ) / 2) • Z) * P * (c ^ ((1 : ℝ) / 2) • Z) = c • (Z * P * Z) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Real.rpow_add hc,
    add_halves, Real.rpow_one]

section
variable {n : Type*} [Fintype n]

private lemma conj_le_conj_herm {C A B : Matrix n n ℂ}
    (hC : C.IsHermitian) (hAB : A ≤ B) : C * A * C ≤ C * B * C :=
  Matrix.le_iff.mpr ((show C * B * C - C * A * C = C * (B - A) * Cᴴ by
      rw [hC.eq, Matrix.mul_sub, Matrix.sub_mul]) ▸
    (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same C)
private lemma posDef_conj_herm {C A : Matrix n n ℂ}
    (hC : C.PosDef) (hA : A.PosDef) : (C * A * C).PosDef := by
  classical
  exact (show C * A * C = Cᴴ * A * C by rw [hC.isHermitian.eq]) ▸
    hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC.isUnit)
private lemma inv_pos_smul [DecidableEq n] {c : ℝ} (hc : 0 < c)
    {P : Matrix n n ℂ} (hP : P.PosDef) : (c • P)⁻¹ = c⁻¹ • P⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
      smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
private lemma posDef_inv_inv [DecidableEq n] {X : Matrix n n ℂ} (hX : X.PosDef) : (X⁻¹)⁻¹ = X :=
  Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit)
private lemma posDef_sqrt_inv_conj_mat [DecidableEq n] {X A : Matrix n n ℂ}
    (hX : X.PosDef) (hA : A.PosDef) : (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹).PosDef :=
  posDef_conj_herm (by rw [CFC.sqrt_eq_rpow]; exact hX.inv.rpow_posDef (1 / 2)) hA
private lemma sqrt_conj_cfc_inv_smul_eq' [DecidableEq n] {k : ℕ}
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {f : ℝ → ℝ} (hf : IsKuboAndoRepFun f) {B : Fin k → Matrix n n ℂ} (hB : ∀ i, (B i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) {c : ℝ} (hc : 0 < c) :
    c • (CFC.sqrt X *
        M (fun i ↦ cfc f (c⁻¹ • (CFC.sqrt X⁻¹ * B i * CFC.sqrt X⁻¹))) * CFC.sqrt X) =
      M (fun i ↦ kuboAndoMean f (c • X) (B i)) := by
  have hZX : (CFC.sqrt X).PosDef := by rw [CFC.sqrt_eq_rpow]; exact hX.rpow_posDef (1 / 2)
  let P : Fin k → Matrix n n ℂ := fun i ↦ c⁻¹ • (CFC.sqrt X⁻¹ * B i * CFC.sqrt X⁻¹)
  have hP : ∀ i, (P i).PosDef := fun i ↦ (posDef_sqrt_inv_conj_mat hX (hB i)).smul (inv_pos.mpr hc)
  have hk_eq : ∀ i, kuboAndoMean f (c • X) (B i) = c • kuboAndoMean f X (c⁻¹ • B i) := fun i ↦ by
    conv_lhs => rw [show B i = c • (c⁻¹ • B i) by rw [smul_inv_smul₀ hc.ne']]
    exact kuboAndoMean_smul f hX ((hB i).smul (inv_pos.mpr hc)) hc
  simp_rw [hk_eq]
  rw [hM.smul_eq (fun i ↦ kuboAndoMean_posDef hf hX ((hB i).smul (inv_pos.mpr hc))) hc,
    (show CFC.sqrt X * M (fun i ↦ cfc f (P i)) * CFC.sqrt X =
      (CFC.sqrt X)ᴴ * M (fun i ↦ cfc f (P i)) * CFC.sqrt X by rw [hZX.isHermitian.eq]),
    hM.conj_isUnit (fun i ↦ isStrictlyPositive_iff_posDef.mp <|
      (cfc_isStrictlyPositive_iff f (P i) (hf := (P i).finite_real_spectrum.continuousOn f)
        (ha := (hP i).isHermitian.isSelfAdjoint)).mpr
        fun _ hx ↦ hf.pos ((hP i).isStrictlyPositive.spectrum_pos hx)) hZX.isUnit]
  congr 2; ext1 i; rw [hZX.isHermitian.eq, kuboAndoMean_def, Matrix.mul_smul, Matrix.smul_mul]
private lemma deformedMean_le_smul_of_le_one' [DecidableEq n]
    {k : ℕ} [NeZero k] {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {f : ℝ → ℝ} (hf : IsKuboAndoRepFun f)
    (hf_nc : IsNonConstantRepFun f) {B : Fin k → Matrix n n ℂ} (hB : ∀ i, (B i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : M (fun i ↦ cfc f (c⁻¹ • (CFC.sqrt X⁻¹ * B i * CFC.sqrt X⁻¹))) ≤ 1) :
    deformedMean M f B ≤ c • X := by
  refine deformedMean_le_of_ge hM hf hf_nc hB (hX.smul hc) ?_
  rw [← sqrt_conj_cfc_inv_smul_eq' hM hf hB hX hc]; refine real_smul_le_smul_mat hc.le ?_
  have hstep := conj_le_conj_herm (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian hle
  rwa [Matrix.mul_one, CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg] at hstep
private lemma deformedMean_congr_Ioi [DecidableEq n]
    {k : ℕ} [NeZero k] {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsKuboAndoRepFun g₁) (hg₁_nc : IsNonConstantRepFun g₁)
    (hg₂ : IsKuboAndoRepFun g₂) (hg₂_nc : IsNonConstantRepFun g₂)
    (h_eq : ∀ x > 0, g₁ x = g₂ x) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    deformedMean M g₁ A = deformedMean M g₂ A := by
  have hX₁ := deformedMean_posDef hM hg₁ hg₁_nc hA
  refine eq_deformedMean_of_posDef_eq hM hg₂ hg₂_nc hA hX₁ ?_
  refine (deformedMean_eq hM hg₁ hg₁_nc hA).trans (congrArg M (funext fun i ↦ ?_))
  rw [kuboAndoMean_def, kuboAndoMean_def]; congr 2
  exact cfc_congr fun x hx ↦
    h_eq x ((posDef_sqrt_inv_conj_mat hX₁ (hA i)).isStrictlyPositive.spectrum_pos hx)
private lemma probReal_not_le_le_of_isEmpty {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsEmpty n] (U : Ω → Matrix n n ℂ) (C Z : Matrix n n ℂ) :
    μ.real {ω | ¬ (U ω ≤ C)} ≤ RCLike.re (Z.trace) := by
  rw [show {ω | ¬ (U ω ≤ C)} = ∅ by ext ω; simp [Subsingleton.elim _ C], measureReal_empty]
  simp [Matrix.trace]
private lemma aemeasurable_weightedPowerMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq n] {k : ℕ} [NeZero k]
    {w : Fin k → ℝ} (hw : IsProbabilityWeights w) {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    {B : Fin k → Ω → Matrix n n ℂ} (hB_meas : ∀ i, AEMeasurable (B i) μ)
    (hB_pd : ∀ᵐ ω ∂μ, ∀ i, (B i ω).PosDef) :
    AEMeasurable (fun ω ↦ weightedPowerMean w q (fun i ↦ B i ω)) μ := by
  refine ((measurable_weightedPowerMean_ite hw hq).comp_aemeasurable
    (AEMeasurable.of_eval hB_meas)).congr ?_
  filter_upwards [hB_pd] with ω hω; simp [hω]
end

private lemma measurable_kantorovichConst {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (p : ℝ) :
    Measurable (fun ω ↦ kantorovichConst (f ω) (g ω) p) := by
  by_cases hp1 : p = 1
  · simp [hp1, kantorovichConst_one_right, measurable_const]
  · simp only [kantorovichConst_def, hp1, false_or]
    have hS : MeasurableSet {ω | f ω = g ω} := by
      convert (hf.sub hg) (measurableSet_singleton 0) using 1; ext ω; simp [sub_eq_zero]
    exact Measurable.ite hS measurable_const
      ((((hg.mul (hf.pow_const p)).sub (hf.mul (hg.pow_const p))).div
        (measurable_const.mul (hf.sub hg))).mul
        (((measurable_const.mul ((hf.pow_const p).sub (hg.pow_const p))).div
          (measurable_const.mul ((hg.mul (hf.pow_const p)).sub
            (hf.mul (hg.pow_const p))))).pow_const p))

private lemma le_of_smul_one_le_le_smul_one {n : Type*} [Finite n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {m U : ℝ} (hAm : m • (1 : Matrix n n ℂ) ≤ A)
    (hAU : A ≤ U • (1 : Matrix n n ℂ)) : m ≤ U := by
  cases nonempty_fintype n; exact ((le_eigMin_iff hA.isHermitian m).mpr hAm).trans
    ((eigMin_le_eigMax hA.isHermitian).trans ((eigMax_le_iff hA.isHermitian U).mpr hAU))

private lemma kantorovichConst_le_of_mem_Icc {a₀ b₀ M' m' p : ℝ}
    (ha₀ : 0 < a₀) (ham : a₀ ≤ m') (hmM : m' ≤ M') (hMb : M' ≤ b₀) (hp : 1 ≤ p) :
    kantorovichConst M' m' p ≤
      max 1 (b₀ ^ 2 * max (a₀ ^ (p - 2)) (b₀ ^ (p - 2)) * (a₀⁻¹) ^ p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt; · simp
  rcases eq_or_lt_of_le hmM with rfl | hmM_lt; · simp
  have hm : 0 < m' := ha₀.trans_le ham; have hM : 0 < M' := hm.trans hmM_lt
  have hb₀ : 0 < b₀ := hM.trans_le hMb; have hp0 : 0 < p := zero_lt_one.trans hp_lt
  have hp1 : 0 < p - 1 := sub_pos.mpr hp_lt; have hMm : 0 < M' - m' := sub_pos.mpr hmM_lt
  have rpow_succ_sub : ∀ {x : ℝ}, 0 < x → ∀ q : ℝ, x ^ q = x * x ^ (q - 1) := fun hx q ↦ by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  have hden_eq : m' * M' ^ p - M' * m' ^ p = m' * M' * (M' ^ (p - 1) - m' ^ (p - 1)) := by
    rw [rpow_succ_sub hM p, rpow_succ_sub hm p]; ring
  have hden_pos : 0 < m' * M' ^ p - M' * m' ^ p :=
    hden_eq ▸ mul_pos (mul_pos hm hM) (sub_pos.mpr (Real.rpow_lt_rpow hm.le hmM_lt hp1))
  have hdiff_le : M' ^ (p - 1) - m' ^ (p - 1) ≤
      (p - 1) * max (a₀ ^ (p - 2)) (b₀ ^ (p - 2)) * (M' - m') := by
    rcases le_or_gt 2 p with hp2 | hp2
    · have hs : -1 ≤ (m' - M') / M' := by rw [le_div_iff₀ hM]; linarith
      have hb := one_add_mul_self_le_rpow_one_add hs (by linarith : (1 : ℝ) ≤ p - 1)
      rw [show 1 + (m' - M') / M' = m' / M' by field_simp [hM.ne']; ring,
        Real.div_rpow hm.le hM.le] at hb
      have hMp1 : 0 < M' ^ (p - 1) := Real.rpow_pos_of_pos hM (p - 1)
      have hmul := mul_le_mul_of_nonneg_right hb hMp1.le
      rw [div_mul_cancel₀ _ hMp1.ne',
        show (1 + (p - 1) * ((m' - M') / M')) * M' ^ (p - 1) =
          M' ^ (p - 1) + (p - 1) * (m' - M') * (M'⁻¹ * M' ^ (p - 1)) by field_simp [hM.ne'],
        rpow_succ_sub hM (p - 1), show p - 1 - 1 = p - 2 by ring,
        inv_mul_cancel_left₀ hM.ne'] at hmul
      have hpow_le : M' ^ (p - 2) ≤ max (a₀ ^ (p - 2)) (b₀ ^ (p - 2)) :=
        (Real.rpow_le_rpow hM.le hMb (by linarith : 0 ≤ p - 2)).trans (le_max_right _ _)
      rw [rpow_succ_sub hM (p - 1), show p - 1 - 1 = p - 2 by ring]
      nlinarith [mul_nonneg hp1.le hMm.le]
    · have hs : -1 ≤ (M' - m') / m' := by
        have : 0 ≤ (M' - m') / m' := div_nonneg hMm.le hm.le; linarith
      have hb := rpow_one_add_le_one_add_mul_self hs hp1.le (by linarith : p - 1 ≤ 1)
      rw [show 1 + (M' - m') / m' = M' / m' by field_simp [hm.ne']; ring,
        Real.div_rpow hM.le hm.le] at hb
      have hmp1 : 0 < m' ^ (p - 1) := Real.rpow_pos_of_pos hm (p - 1)
      have hmul := mul_le_mul_of_nonneg_right hb hmp1.le
      rw [div_mul_cancel₀ _ hmp1.ne',
        show (1 + (p - 1) * ((M' - m') / m')) * m' ^ (p - 1) =
          m' ^ (p - 1) + (p - 1) * (M' - m') * (m'⁻¹ * m' ^ (p - 1)) by field_simp [hm.ne'],
        rpow_succ_sub hm (p - 1), show p - 1 - 1 = p - 2 by ring,
        inv_mul_cancel_left₀ hm.ne'] at hmul
      have hpow_le : m' ^ (p - 2) ≤ max (a₀ ^ (p - 2)) (b₀ ^ (p - 2)) :=
        (Real.rpow_le_rpow_of_nonpos ha₀ ham (by linarith : p - 2 ≤ 0)).trans (le_max_left _ _)
      rw [rpow_succ_sub hm (p - 1), show p - 1 - 1 = p - 2 by ring]
      nlinarith [mul_nonneg hp1.le hMm.le]
  have hfirst : (m' * M' ^ p - M' * m' ^ p) / ((p - 1) * (M' - m')) ≤
      b₀ ^ 2 * max (a₀ ^ (p - 2)) (b₀ ^ (p - 2)) := by
    rw [hden_eq, div_le_iff₀ (mul_pos hp1 hMm)]
    exact (mul_le_mul (by nlinarith [hmM_lt]) hdiff_le
      (sub_nonneg.mpr (Real.rpow_le_rpow hm.le hmM_lt.le hp1.le)) (sq_nonneg b₀)).trans_eq
      (by ring)
  have hbase : ((p - 1) * (M' ^ p - m' ^ p)) / (p * (m' * M' ^ p - M' * m' ^ p)) ≤ a₀⁻¹ := by
    have hnum_lt : (p - 1) * (M' ^ p - m' ^ p) * m' ≤ p * (m' * M' ^ p - M' * m' ^ p) := by
      have hbern := one_add_mul_self_le_rpow_one_add (s := M' / m' - 1)
        (by have : 0 ≤ M' / m' := div_nonneg hM.le hm.le; linarith) hp_lt.le
      rw [show 1 + (M' / m' - 1) = M' / m' by ring, Real.div_rpow hM.le hm.le] at hbern
      have hmp : 0 < m' ^ p := Real.rpow_pos_of_pos hm p
      have hmul := mul_le_mul_of_nonneg_right hbern (mul_pos hm hmp).le
      rw [show (1 + p * (M' / m' - 1)) * (m' * m' ^ p) =
          p * M' * m' ^ p - (p - 1) * m' * m' ^ p by field_simp [hm.ne']; ring,
        show M' ^ p / m' ^ p * (m' * m' ^ p) = m' * M' ^ p by field_simp [hmp.ne']] at hmul
      linarith
    exact ((div_le_iff₀ (mul_pos hp0 hden_pos)).mpr
      ((le_inv_mul_iff₀ hm).mpr (by linarith))).trans (inv_anti₀ ha₀ ham)
  have hq_nn : 0 ≤ ((p - 1) * (M' ^ p - m' ^ p)) / (p * (m' * M' ^ p - M' * m' ^ p)) :=
    div_nonneg (mul_nonneg hp1.le (sub_nonneg.mpr (Real.rpow_le_rpow hm.le hmM_lt.le hp0.le)))
      (mul_pos hp0 hden_pos).le
  rw [kantorovichConst_eq hp_lt.ne' hmM_lt.ne']
  exact (mul_le_mul hfirst (Real.rpow_le_rpow hq_nn hbase hp0.le) (Real.rpow_nonneg hq_nn p)
    (mul_nonneg (sq_nonneg b₀) ((Real.rpow_nonneg ha₀.le _).trans (le_max_left _ _)))).trans
    (le_max_right _ _)
end Helpers

/-! ### Section 5: Theorem 3 and Corollary 1 -/

section Section5Theorem3
variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- **Theorem 3 deterministic bound 1**: for `0 < q ≤ 1` and `1 ≤ p`,
`eigMin (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A ≤
  weightedPowerMean w q (fun i ↦ (A i) ^ p)`. -/
theorem eigMin_rpow_sub_one_smul_weightedPowerMean_le {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A ≤
      weightedPowerMean w q (fun i ↦ (A i) ^ p) := by
  rw [weightedPowerMean_of_pos w hq0, weightedPowerMean_of_pos w hq0]
  exact eigMin_rpow_sub_one_smul_deformedMean_weightedArithMean_le hw
    (isKuboAndoRepFun_rpow ⟨hq0.le, hq1⟩) (isNonConstantRepFun_rpow hq0.ne')
    (isPowerMonotoneIncreasing_rpow q) hp hA

/-- **Theorem 3 deterministic bound 2**: for `0 < q ≤ 1` and `1 ≤ p`,
`weightedPowerMean w (-q) (fun i ↦ (A i) ^ p) ≤
  eigMax (weightedPowerMean w (-q) A) ^ (p - 1) • weightedPowerMean w (-q) A`. -/
theorem weightedPowerMean_neg_rpow_le_eigMax_rpow_sub_one_smul {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w (-q) (fun i ↦ (A i) ^ p) ≤
      eigMax (weightedPowerMean w (-q) A) ^ (p - 1) • weightedPowerMean w (-q) A := by
  have _ : NeZero k := hw.neZero
  rw [weightedPowerMean_neg_eq_adjointMean hw hq0 hq1 (fun i ↦ (hA i).rpow_posDef p),
    weightedPowerMean_neg_eq_adjointMean hw hq0 hq1 hA]
  exact adjointMean_rpow_le_eigMax_rpow_sub_one_smul
    (isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ioc hw ⟨hq0, hq1⟩)
    (fun _ hB ↦ eigMin_rpow_sub_one_smul_weightedPowerMean_le hw hq0 hq1 hp hB) hA

/-- **Theorem 3 deterministic bound 3**: for `0 < q ≤ 1` and `0 < p ≤ 1`,
`weightedPowerMean w q (fun i ↦ (A i) ^ p) ≤
  eigMin (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A`. -/
theorem weightedPowerMean_rpow_le_eigMin_rpow_sub_one_smul {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w q (fun i ↦ (A i) ^ p) ≤
      eigMin (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A := by
  rw [weightedPowerMean_of_pos w hq0, weightedPowerMean_of_pos w hq0]
  exact deformedMean_weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul hw
    (isKuboAndoRepFun_rpow ⟨hq0.le, hq1⟩) (isNonConstantRepFun_rpow hq0.ne')
    (isPowerMonotoneIncreasing_rpow q) hp0 hp1 hA

/-- **Theorem 3 deterministic bound 4**: for `0 < q ≤ 1` and `0 < p ≤ 1`,
`eigMax (weightedPowerMean w (-q) A) ^ (p - 1) • weightedPowerMean w (-q) A ≤
  weightedPowerMean w (-q) (fun i ↦ (A i) ^ p)`. -/
theorem eigMax_rpow_sub_one_smul_weightedPowerMean_neg_le {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMax (weightedPowerMean w (-q) A) ^ (p - 1) • weightedPowerMean w (-q) A ≤
      weightedPowerMean w (-q) (fun i ↦ (A i) ^ p) := by
  have _ : NeZero k := hw.neZero
  rw [weightedPowerMean_neg_eq_adjointMean hw hq0 hq1 (fun i ↦ (hA i).rpow_posDef p),
    weightedPowerMean_neg_eq_adjointMean hw hq0 hq1 hA]
  exact eigMax_rpow_sub_one_smul_adjointMean_le
    (isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ioc hw ⟨hq0, hq1⟩)
    (fun _ hB ↦ weightedPowerMean_rpow_le_eigMin_rpow_sub_one_smul hw hq0 hq1 hp0 hp1 hB) hA

section Probabilistic
open scoped Matrix.Norms.L2Operator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 3**: lower tail bound for `weightedPowerMean w q` with
`1 ≤ p`, `0 < q ≤ 1`, `1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_weightedPowerMean_ge_one_lower {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p r : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp : 1 ≤ p) (hr : 1 ≤ r) {X : Fin k → Ω → Matrix n n ℂ}
    (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (weightedPowerMean w q (fun i ↦ (X i ω) ^ p)) ^ r) μ) :
    μ.real {ω | ¬ (eigMin (weightedPowerMean w q (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w q (fun i ↦ X i ω) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (weightedPowerMean w q (fun i ↦ (X i ω) ^ p)) ^ r ∂μ) * C ^ (-r)).trace) := by
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    ⟨weightedPowerMean_posDef_of_mem_Ioc hw ⟨hq0, hq1⟩ fun i ↦ (hXω i).rpow_posDef p,
      eigMin_rpow_sub_one_smul_weightedPowerMean_le hw hq0 hq1 hp hXω⟩).1

/-- **Theorem 3**: upper tail bound for `weightedPowerMean w (-q)`
with `1 ≤ p`, `0 < q ≤ 1`, `1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_weightedPowerMean_neg_ge_one_upper {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p r : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp : 1 ≤ p) (hr : 1 ≤ r) {X : Fin k → Ω → Matrix n n ℂ}
    (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (eigMax (weightedPowerMean w (-q) (fun i ↦ X i ω)) ^ (p - 1) •
      weightedPowerMean w (-q) (fun i ↦ X i ω)) ^ r) μ) :
    μ.real {ω | ¬ (weightedPowerMean w (-q) (fun i ↦ (X i ω) ^ p) ≤ C)} ≤
      RCLike.re (((∫ ω, (eigMax (weightedPowerMean w (-q) (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w (-q) (fun i ↦ X i ω)) ^ r ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact probReal_not_le_le_of_isEmpty _ C _
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    let hM := weightedPowerMean_posDef_of_mem_Ico hw ⟨by linarith, neg_lt_zero.mpr hq0⟩ hXω
    ⟨hM.smul (Real.rpow_pos_of_pos (eigMax_pos hM) (p - 1)),
      weightedPowerMean_neg_rpow_le_eigMax_rpow_sub_one_smul hw hq0 hq1 hp hXω⟩).1

/-- **Theorem 3**: upper tail bound for `weightedPowerMean w q` with
`0 < p ≤ 1`, `0 < q ≤ 1`, `1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_weightedPowerMean_le_one_upper {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p r : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 1 ≤ r) {X : Fin k → Ω → Matrix n n ℂ}
    (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (eigMin (weightedPowerMean w q (fun i ↦ X i ω)) ^ (p - 1) •
      weightedPowerMean w q (fun i ↦ X i ω)) ^ r) μ) :
    μ.real {ω | ¬ (weightedPowerMean w q (fun i ↦ (X i ω) ^ p) ≤ C)} ≤
      RCLike.re (((∫ ω, (eigMin (weightedPowerMean w q (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w q (fun i ↦ X i ω)) ^ r ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact probReal_not_le_le_of_isEmpty _ C _
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    let hM := weightedPowerMean_posDef_of_mem_Ioc hw ⟨hq0, hq1⟩ hXω
    ⟨hM.smul (Real.rpow_pos_of_pos (eigMin_pos hM) (p - 1)),
      weightedPowerMean_rpow_le_eigMin_rpow_sub_one_smul hw hq0 hq1 hp0 hp1 hXω⟩).1

/-- **Theorem 3**: lower tail bound for `weightedPowerMean w (-q)`
with `0 < p ≤ 1`, `0 < q ≤ 1`, `1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_weightedPowerMean_neg_le_one_lower {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p r : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 1 ≤ r) {X : Fin k → Ω → Matrix n n ℂ}
    (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (weightedPowerMean w (-q) (fun i ↦ (X i ω) ^ p)) ^ r) μ) :
    μ.real {ω | ¬ (eigMax (weightedPowerMean w (-q) (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w (-q) (fun i ↦ X i ω) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (weightedPowerMean w (-q) (fun i ↦ (X i ω) ^ p)) ^ r ∂μ) * C ^ (-r)).trace) := by
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    ⟨weightedPowerMean_posDef_of_mem_Ico hw ⟨by linarith, neg_lt_zero.mpr hq0⟩
        fun i ↦ (hXω i).rpow_posDef p,
      eigMax_rpow_sub_one_smul_weightedPowerMean_neg_le hw hq0 hq1 hp0 hp1 hXω⟩).1
end Probabilistic
end Section5Theorem3

section Section5Corollary1
variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

omit [Fintype n] [DecidableEq n] in
private lemma karcherMean_limit_aux
    {L R : ℝ → Matrix n n ℂ} {L₀ R₀ : Matrix n n ℂ}
    (hL : Tendsto L (𝓝[>] 0) (𝓝 L₀)) (hR : Tendsto R (𝓝[>] 0) (𝓝 R₀))
    (hle : ∀ q ∈ Ioo (0 : ℝ) 1, L q ≤ R q) : L₀ ≤ R₀ :=
  le_of_tendsto_of_tendsto hL hR (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hle)

/-- **Corollary 1 deterministic bound 1**: for `1 ≤ p`,
`eigMin (karcherMean w A) ^ (p - 1) • karcherMean w A ≤ karcherMean w (fun i ↦ (A i) ^ p)`. -/
theorem eigMin_rpow_sub_one_smul_karcherMean_le {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p : ℝ} (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (karcherMean w A) ^ (p - 1) • karcherMean w A ≤
      karcherMean w (fun i ↦ (A i) ^ p) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have _ : NeZero k := hw.neZero
  have hscal :=
    (Real.continuousAt_rpow_const _ (p - 1)
      (Or.inl (eigMin_pos (karcherMean_posDef hw hA)).ne')).tendsto.comp
      (tendsto_eigMin_weightedPowerMean_nhdsWithin_zero_right hw hA)
  exact karcherMean_limit_aux
    (hscal.smul (tendsto_weightedPowerMean_nhdsWithin_zero_right hw hA))
    (tendsto_weightedPowerMean_nhdsWithin_zero_right hw fun i ↦ (hA i).rpow_posDef p)
    fun q hq ↦ eigMin_rpow_sub_one_smul_weightedPowerMean_le hw hq.1 hq.2.le hp hA

/-- **Corollary 1 deterministic bound 2**: for `1 ≤ p`,
`karcherMean w (fun i ↦ (A i) ^ p) ≤ eigMax (karcherMean w A) ^ (p - 1) • karcherMean w A`. -/
theorem karcherMean_rpow_le_eigMax_rpow_sub_one_smul {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p : ℝ} (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    karcherMean w (fun i ↦ (A i) ^ p) ≤
      eigMax (karcherMean w A) ^ (p - 1) • karcherMean w A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have _ : NeZero k := hw.neZero
  have hscal :=
    (Real.continuousAt_rpow_const _ (p - 1)
      (Or.inl (eigMax_pos (karcherMean_posDef hw hA)).ne')).tendsto.comp
      (tendsto_eigMax_weightedPowerMean_neg_nhdsWithin_zero_right hw hA)
  exact karcherMean_limit_aux
    (tendsto_weightedPowerMean_neg_nhdsWithin_zero_right hw fun i ↦ (hA i).rpow_posDef p)
    (hscal.smul (tendsto_weightedPowerMean_neg_nhdsWithin_zero_right hw hA))
    fun q hq ↦ weightedPowerMean_neg_rpow_le_eigMax_rpow_sub_one_smul hw hq.1 hq.2.le hp hA

/-- **Corollary 1 deterministic bound 3**: for `0 < p ≤ 1`,
`eigMax (karcherMean w A) ^ (p - 1) • karcherMean w A ≤ karcherMean w (fun i ↦ (A i) ^ p)`. -/
theorem eigMax_rpow_sub_one_smul_karcherMean_le {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMax (karcherMean w A) ^ (p - 1) • karcherMean w A ≤
      karcherMean w (fun i ↦ (A i) ^ p) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have _ : NeZero k := hw.neZero
  have hscal :=
    (Real.continuousAt_rpow_const _ (p - 1)
      (Or.inl (eigMax_pos (karcherMean_posDef hw hA)).ne')).tendsto.comp
      (tendsto_eigMax_weightedPowerMean_neg_nhdsWithin_zero_right hw hA)
  exact karcherMean_limit_aux
    (hscal.smul (tendsto_weightedPowerMean_neg_nhdsWithin_zero_right hw hA))
    (tendsto_weightedPowerMean_neg_nhdsWithin_zero_right hw fun i ↦ (hA i).rpow_posDef p)
    fun q hq ↦ eigMax_rpow_sub_one_smul_weightedPowerMean_neg_le hw hq.1 hq.2.le hp0 hp1 hA

/-- **Corollary 1 deterministic bound 4**: for `0 < p ≤ 1`,
`karcherMean w (fun i ↦ (A i) ^ p) ≤ eigMin (karcherMean w A) ^ (p - 1) • karcherMean w A`. -/
theorem karcherMean_rpow_le_eigMin_rpow_sub_one_smul {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    karcherMean w (fun i ↦ (A i) ^ p) ≤
      eigMin (karcherMean w A) ^ (p - 1) • karcherMean w A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have _ : NeZero k := hw.neZero
  have hscal :=
    (Real.continuousAt_rpow_const _ (p - 1)
      (Or.inl (eigMin_pos (karcherMean_posDef hw hA)).ne')).tendsto.comp
      (tendsto_eigMin_weightedPowerMean_nhdsWithin_zero_right hw hA)
  exact karcherMean_limit_aux
    (tendsto_weightedPowerMean_nhdsWithin_zero_right hw fun i ↦ (hA i).rpow_posDef p)
    (hscal.smul (tendsto_weightedPowerMean_nhdsWithin_zero_right hw hA))
    fun q hq ↦ weightedPowerMean_rpow_le_eigMin_rpow_sub_one_smul hw hq.1 hq.2.le hp0 hp1 hA

section Probabilistic
open scoped Matrix.Norms.L2Operator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Corollary 1**: lower tail bound for `karcherMean w` with `1 ≤ p`,
`1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_karcherMean_ge_one_lower {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {X : Fin k → Ω → Matrix n n ℂ} (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef)
    {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (karcherMean w (fun i ↦ (X i ω) ^ p)) ^ r) μ) :
    μ.real {ω | ¬ (eigMin (karcherMean w (fun i ↦ X i ω)) ^ (p - 1) •
        karcherMean w (fun i ↦ X i ω) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (karcherMean w (fun i ↦ (X i ω) ^ p)) ^ r ∂μ) * C ^ (-r)).trace) := by
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    ⟨karcherMean_posDef hw fun i ↦ (hXω i).rpow_posDef p,
      eigMin_rpow_sub_one_smul_karcherMean_le hw hp hXω⟩).1

/-- **Corollary 1**: upper tail bound for `karcherMean w` with `1 ≤ p`,
`1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_karcherMean_ge_one_upper {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {X : Fin k → Ω → Matrix n n ℂ} (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef)
    {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (eigMax (karcherMean w (fun i ↦ X i ω)) ^ (p - 1) •
      karcherMean w (fun i ↦ X i ω)) ^ r) μ) :
    μ.real {ω | ¬ (karcherMean w (fun i ↦ (X i ω) ^ p) ≤ C)} ≤
      RCLike.re (((∫ ω, (eigMax (karcherMean w (fun i ↦ X i ω)) ^ (p - 1) •
        karcherMean w (fun i ↦ X i ω)) ^ r ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact probReal_not_le_le_of_isEmpty _ C _
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    let hG := karcherMean_posDef hw hXω
    ⟨hG.smul (Real.rpow_pos_of_pos (eigMax_pos hG) (p - 1)),
      karcherMean_rpow_le_eigMax_rpow_sub_one_smul hw hp hXω⟩).1

/-- **Corollary 1**: lower tail bound for `karcherMean w` with `0 < p ≤ 1`,
`1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_karcherMean_le_one_lower {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p r : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 1 ≤ r)
    {X : Fin k → Ω → Matrix n n ℂ} (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef)
    {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (karcherMean w (fun i ↦ (X i ω) ^ p)) ^ r) μ) :
    μ.real {ω | ¬ (eigMax (karcherMean w (fun i ↦ X i ω)) ^ (p - 1) •
        karcherMean w (fun i ↦ X i ω) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (karcherMean w (fun i ↦ (X i ω) ^ p)) ^ r ∂μ) * C ^ (-r)).trace) := by
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    ⟨karcherMean_posDef hw fun i ↦ (hXω i).rpow_posDef p,
      eigMax_rpow_sub_one_smul_karcherMean_le hw hp0 hp1 hXω⟩).1

/-- **Corollary 1**: upper tail bound for `karcherMean w` with `0 < p ≤ 1`,
`1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_karcherMean_le_one_upper {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p r : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 1 ≤ r)
    {X : Fin k → Ω → Matrix n n ℂ} (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef)
    {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (eigMin (karcherMean w (fun i ↦ X i ω)) ^ (p - 1) •
      karcherMean w (fun i ↦ X i ω)) ^ r) μ) :
    μ.real {ω | ¬ (karcherMean w (fun i ↦ (X i ω) ^ p) ≤ C)} ≤
      RCLike.re (((∫ ω, (eigMin (karcherMean w (fun i ↦ X i ω)) ^ (p - 1) •
        karcherMean w (fun i ↦ X i ω)) ^ r ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact probReal_not_le_le_of_isEmpty _ C _
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    let hG := karcherMean_posDef hw hXω
    ⟨hG.smul (Real.rpow_pos_of_pos (eigMin_pos hG) (p - 1)),
      karcherMean_rpow_le_eigMin_rpow_sub_one_smul hw hp0 hp1 hXω⟩).1
end Probabilistic
end Section5Corollary1

/-! ### Section 6: Theorem 4 and Stray-Factor Counterexample -/

section Section6Theorem4
private lemma div_mem_Icc_neg_one_one {q p : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) (hp : 1 ≤ p) :
    q / p ∈ Icc (-1 : ℝ) 1 :=
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  ⟨(le_div_iff₀ hp_pos).mpr (by linarith [hq.1]), (div_le_one hp_pos).mpr (hq.2.trans hp)⟩

private lemma mul_mem_Icc_neg_one_one {q p : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) (hp0 : 0 < p)
    (hp1 : p ≤ 1) : q * p ∈ Icc (-1 : ℝ) 1 :=
  ⟨by nlinarith [hq.1, hq.2], by nlinarith [hq.1, hq.2]⟩

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- **Theorem 4 deterministic sandwich**: for `q ∈ [-1, 1]` and `1 ≤ p`,
`eigMin (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A ≤
  weightedPowerMean w (q / p) (fun i ↦ (A i) ^ p) ≤
  eigMax (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A`. -/
theorem weightedPowerMean_div_bounds {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q p : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A ≤
        weightedPowerMean w (q / p) (fun i ↦ (A i) ^ p) ∧
      weightedPowerMean w (q / p) (fun i ↦ (A i) ^ p) ≤
        eigMax (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A := by
  have _ : NeZero k := hw.neZero
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hqp_neg : q / p < 0 := div_neg_of_neg_of_pos hq_neg hp_pos
    have hg := isKuboAndoRepFun_rpow (q := -q) ⟨by linarith, by linarith [hq.1]⟩
    have hg_nc := isNonConstantRepFun_rpow (neg_ne_zero.mpr hq_neg.ne)
    rw [weightedPowerMean_of_neg w hq_neg, weightedPowerMean_of_neg w hqp_neg,
      deformedMean_congr_Ioi (isMultivarKuboAndoMean_weightedHarmMean hw)
        (isKuboAndoRepFun_rpow ⟨by linarith, by linarith [(div_mem_Icc_neg_one_one hq hp).1]⟩)
        (isNonConstantRepFun_rpow (neg_ne_zero.mpr hqp_neg.ne))
        (isKuboAndoRepFun_rpowInvRepFun hg hp) (isNonConstantRepFun_rpowInvRepFun hg_nc hp_pos.ne')
        (fun x hx ↦ by
          simp only [rpowInvRepFun_apply]
          rw [← Real.rpow_mul hx.le, show 1 / p * -q = -(q / p) by ring])
        fun i ↦ (hA i).rpow_posDef p]
    exact deformedMean_rpowInv_bounds (isMultivarKuboAndoMean_weightedHarmMean hw) hg hg_nc hp hA
  · rw [zero_div, weightedPowerMean_zero, weightedPowerMean_zero]
    exact ⟨eigMin_rpow_sub_one_smul_karcherMean_le hw hp hA,
      karcherMean_rpow_le_eigMax_rpow_sub_one_smul hw hp hA⟩
  · have hqp_pos : 0 < q / p := div_pos hq_pos hp_pos
    have hg := isKuboAndoRepFun_rpow ⟨hq_pos.le, hq.2⟩
    have hg_nc := isNonConstantRepFun_rpow hq_pos.ne'
    rw [weightedPowerMean_of_pos w hq_pos, weightedPowerMean_of_pos w hqp_pos,
      deformedMean_congr_Ioi (isMultivarKuboAndoMean_weightedArithMean hw)
        (isKuboAndoRepFun_rpow ⟨hqp_pos.le, (div_mem_Icc_neg_one_one hq hp).2⟩)
        (isNonConstantRepFun_rpow hqp_pos.ne')
        (isKuboAndoRepFun_rpowInvRepFun hg hp) (isNonConstantRepFun_rpowInvRepFun hg_nc hp_pos.ne')
        (fun x hx ↦ by
          simp only [rpowInvRepFun_apply]
          rw [← Real.rpow_mul hx.le, show 1 / p * q = q / p by ring])
        fun i ↦ (hA i).rpow_posDef p]
    exact deformedMean_rpowInv_bounds (isMultivarKuboAndoMean_weightedArithMean hw) hg hg_nc hp hA

/-- **Theorem 4 deterministic sandwich**: for `q ∈ [-1, 1]` and
`0 < p ≤ 1`,
`eigMax (weightedPowerMean w (q * p) A) ^ (p - 1) • weightedPowerMean w (q * p) A ≤
  weightedPowerMean w q (fun i ↦ (A i) ^ p) ≤
  eigMin (weightedPowerMean w (q * p) A) ^ (p - 1) • weightedPowerMean w (q * p) A`. -/
theorem weightedPowerMean_mul_bounds {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q p : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMax (weightedPowerMean w (q * p) A) ^ (p - 1) • weightedPowerMean w (q * p) A ≤
        weightedPowerMean w q (fun i ↦ (A i) ^ p) ∧
      weightedPowerMean w q (fun i ↦ (A i) ^ p) ≤
        eigMin (weightedPowerMean w (q * p) A) ^ (p - 1) • weightedPowerMean w (q * p) A := by
  have _ : NeZero k := hw.neZero
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hqp_neg : q * p < 0 := mul_neg_of_neg_of_pos hq_neg hp0
    have hg := isKuboAndoRepFun_rpow (q := -q) ⟨by linarith, by linarith [hq.1]⟩
    have hg_nc := isNonConstantRepFun_rpow (neg_ne_zero.mpr hq_neg.ne)
    rw [weightedPowerMean_of_neg w hq_neg, weightedPowerMean_of_neg w hqp_neg,
      deformedMean_congr_Ioi (isMultivarKuboAndoMean_weightedHarmMean hw)
        (isKuboAndoRepFun_rpow ⟨by linarith, by linarith [(mul_mem_Icc_neg_one_one hq hp0 hp1).1]⟩)
        (isNonConstantRepFun_rpow (neg_ne_zero.mpr hqp_neg.ne))
        (isKuboAndoRepFun_rpowRepFun hg hp0 hp1)
        (isNonConstantRepFun_rpowRepFun hg_nc hp0.ne')
        (fun x hx ↦ by
          simp only [rpowRepFun_apply]
          rw [← Real.rpow_mul hx.le, show p * -q = -(q * p) by ring]) hA]
    exact deformedMean_rpowRep_bounds (isMultivarKuboAndoMean_weightedHarmMean hw)
      hg hg_nc hp0 hp1 hA
  · rw [zero_mul, weightedPowerMean_zero, weightedPowerMean_zero]
    exact ⟨eigMax_rpow_sub_one_smul_karcherMean_le hw hp0 hp1 hA,
      karcherMean_rpow_le_eigMin_rpow_sub_one_smul hw hp0 hp1 hA⟩
  · have hqp_pos : 0 < q * p := mul_pos hq_pos hp0
    have hg := isKuboAndoRepFun_rpow ⟨hq_pos.le, hq.2⟩
    have hg_nc := isNonConstantRepFun_rpow hq_pos.ne'
    rw [weightedPowerMean_of_pos w hq_pos, weightedPowerMean_of_pos w hqp_pos,
      deformedMean_congr_Ioi (isMultivarKuboAndoMean_weightedArithMean hw)
        (isKuboAndoRepFun_rpow ⟨hqp_pos.le, (mul_mem_Icc_neg_one_one hq hp0 hp1).2⟩)
        (isNonConstantRepFun_rpow hqp_pos.ne')
        (isKuboAndoRepFun_rpowRepFun hg hp0 hp1)
        (isNonConstantRepFun_rpowRepFun hg_nc hp0.ne')
        (fun x hx ↦ by simp only [rpowRepFun_apply]; rw [← Real.rpow_mul hx.le, mul_comm]) hA]
    exact deformedMean_rpowRep_bounds (isMultivarKuboAndoMean_weightedArithMean hw)
      hg hg_nc hp0 hp1 hA

section Probabilistic
open scoped Matrix.Norms.L2Operator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 4**: lower tail bound for `weightedPowerMean w q` with
`1 ≤ p`, `q ∈ [-1, 1]`, `1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_weightedPowerMean_div_lower {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p r : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (hp : 1 ≤ p) (hr : 1 ≤ r) {X : Fin k → Ω → Matrix n n ℂ}
    (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (weightedPowerMean w (q / p) (fun i ↦ (X i ω) ^ p)) ^ r) μ) :
    μ.real {ω | ¬ (eigMin (weightedPowerMean w q (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w q (fun i ↦ X i ω) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (weightedPowerMean w (q / p) (fun i ↦ (X i ω) ^ p)) ^ r ∂μ) * C ^ (-r)).trace) := by
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    ⟨weightedPowerMean_posDef hw (div_mem_Icc_neg_one_one hq hp) fun i ↦ (hXω i).rpow_posDef p,
      (weightedPowerMean_div_bounds hw hq hp hXω).1⟩).1

/-- **Theorem 4**: upper tail bound for `weightedPowerMean w (q / p)`
with `1 ≤ p`, `q ∈ [-1, 1]`, `1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_weightedPowerMean_div_upper {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p r : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (hp : 1 ≤ p) (hr : 1 ≤ r) {X : Fin k → Ω → Matrix n n ℂ}
    (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (eigMax (weightedPowerMean w q (fun i ↦ X i ω)) ^ (p - 1) •
      weightedPowerMean w q (fun i ↦ X i ω)) ^ r) μ) :
    μ.real {ω | ¬ (weightedPowerMean w (q / p) (fun i ↦ (X i ω) ^ p) ≤ C)} ≤
      RCLike.re (((∫ ω, (eigMax (weightedPowerMean w q (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w q (fun i ↦ X i ω)) ^ r ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact probReal_not_le_le_of_isEmpty _ C _
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    let hM := weightedPowerMean_posDef hw hq hXω
    ⟨hM.smul (Real.rpow_pos_of_pos (eigMax_pos hM) (p - 1)),
      (weightedPowerMean_div_bounds hw hq hp hXω).2⟩).1

/-- **Theorem 4 (Eq. 128, repaired)**: lower tail bound for
`weightedPowerMean w (q * p)` with `0 < p ≤ 1`, `q ∈ [-1, 1]`, `1 ≤ r`, and threshold power
`C ^ (-r)` (without the stray extra factor `weightedPowerMean w q X`). -/
theorem probReal_weightedPowerMean_mul_lower {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p r : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 1 ≤ r) {X : Fin k → Ω → Matrix n n ℂ}
    (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (weightedPowerMean w q (fun i ↦ (X i ω) ^ p)) ^ r) μ) :
    μ.real {ω | ¬ (eigMax (weightedPowerMean w (q * p) (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w (q * p) (fun i ↦ X i ω) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (weightedPowerMean w q (fun i ↦ (X i ω) ^ p)) ^ r ∂μ) * C ^ (-r)).trace) := by
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    ⟨weightedPowerMean_posDef hw hq fun i ↦ (hXω i).rpow_posDef p,
      (weightedPowerMean_mul_bounds hw hq hp0 hp1 hXω).1⟩).1

/-- **Theorem 4**: upper tail bound for `weightedPowerMean w q` with
`0 < p ≤ 1`, `q ∈ [-1, 1]`, `1 ≤ r`, and threshold power `C ^ (-r)`. -/
theorem probReal_weightedPowerMean_mul_upper {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q p r : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 1 ≤ r) {X : Fin k → Ω → Matrix n n ℂ}
    (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) {C : Matrix n n ℂ} (hC : C.PosDef)
    (hInt : Integrable (fun ω ↦ (eigMin (weightedPowerMean w (q * p) (fun i ↦ X i ω)) ^ (p - 1) •
      weightedPowerMean w (q * p) (fun i ↦ X i ω)) ^ r) μ) :
    μ.real {ω | ¬ (weightedPowerMean w q (fun i ↦ (X i ω) ^ p) ≤ C)} ≤
      RCLike.re (((∫ ω, (eigMin (weightedPowerMean w (q * p) (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w (q * p) (fun i ↦ X i ω)) ^ r ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact probReal_not_le_le_of_isEmpty _ C _
  have _ : NeZero k := hw.neZero
  exact (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hInt <| hX.mono fun ω hXω ↦
    let hM := weightedPowerMean_posDef hw (mul_mem_Icc_neg_one_one hq hp0 hp1) hXω
    ⟨hM.smul (Real.rpow_pos_of_pos (eigMin_pos hM) (p - 1)),
      (weightedPowerMean_mul_bounds hw hq hp0 hp1 hXω).2⟩).1
end Probabilistic

section StrayFactorCounterexample
open scoped Matrix.Norms.L2Operator

/-- **Sharp `2 × 2` counterexample to the stray extra factor in Eq. (128)**:
for `k = 1`, `w = fun _ ↦ 1`, `p = 1 / 2`, `q = 1`, `r = 1`, `μ = Measure.dirac ()`,
`X _ _ = (1 / 4 : ℝ) • 1`, and `C = (2 / 5 : ℝ) • 1`, the left-hand side probability equals `1`
while the printed right-hand side containing the extra factor `weightedPowerMean w q X` equals
`5 / 8 < 1`. -/
theorem not_probReal_weightedPowerMean_mul_lower_stray_factor_fin_two :
    let μ : Measure Unit := Measure.dirac ()
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let p : ℝ := 1 / 2
    let q : ℝ := 1
    let X : Fin 1 → Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ (1 / 4 : ℝ) • 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := (2 / 5 : ℝ) • 1
    IsProbabilityMeasure μ ∧ IsProbabilityWeights w ∧
      (∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) ∧ C.PosDef ∧
      μ.real {ω | ¬ (eigMax (weightedPowerMean w (q * p) (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w (q * p) (fun i ↦ X i ω) ≤ C)} = 1 ∧
      RCLike.re (((∫ ω, (weightedPowerMean w q (fun i ↦ (X i ω) ^ p) *
        weightedPowerMean w q (fun i ↦ X i ω)) ^ (1 : ℝ) ∂μ) * C⁻¹).trace) = 5 / 8 ∧
      ¬ (μ.real {ω | ¬ (eigMax (weightedPowerMean w (q * p) (fun i ↦ X i ω)) ^ (p - 1) •
        weightedPowerMean w (q * p) (fun i ↦ X i ω) ≤ C)} ≤
        RCLike.re (((∫ ω, (weightedPowerMean w q (fun i ↦ (X i ω) ^ p) *
          weightedPowerMean w q (fun i ↦ X i ω)) ^ (1 : ℝ) ∂μ) * C⁻¹).trace)) := by
  intro μ w p q X C
  have hw : IsProbabilityWeights w :=
    isProbabilityWeights_iff.mpr ⟨fun _ ↦ zero_le_one, by simp [w]⟩
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℝ) • 1
  have hA₀ : A₀.PosDef := PosDef.one.smul (by norm_num)
  have hC : C.PosDef := PosDef.one.smul (by norm_num)
  have hM_half : weightedPowerMean w (q * p) (fun _ ↦ A₀) = A₀ := by
    rw [show q * p = 1 / 2 by dsimp [q, p]; norm_num]
    exact (isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ioc hw
      ⟨by norm_num, by norm_num⟩).idempotent hA₀
  have hM_one : weightedPowerMean w q (fun _ ↦ A₀) = A₀ := by
    dsimp [q]; rw [weightedPowerMean_one hw (fun _ ↦ hA₀), weightedArithMean_apply]; simp [w]
  have hA₀_half : A₀ ^ p = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [A₀, p]; rw [PosDef.one.smul_rpow (by norm_num : (0 : ℝ) < 1 / 4) (1 / 2), CFC.one_rpow,
      show ((1 / 4 : ℝ)) ^ ((1 : ℝ) / 2) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num]
  have hM_one_p : weightedPowerMean w q (fun _ ↦ A₀ ^ p) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [q]; rw [weightedPowerMean_one hw (fun _ ↦ hA₀.rpow_posDef p), weightedArithMean_apply]
    simp [w, hA₀_half]
  have heigMax : eigMax A₀ = 1 / 4 := by
    dsimp [A₀]; rw [eigMax_smul_of_nonneg isHermitian_one (by norm_num), eigMax_one, mul_one]
  have hnot_le : ¬ (eigMax (weightedPowerMean w (q * p) (fun _ ↦ A₀)) ^ (p - 1) •
      weightedPowerMean w (q * p) (fun _ ↦ A₀) ≤ C) := fun hle ↦ by
    rw [hM_half, heigMax] at hle
    have hm := eigMax_mono ((hA₀.smul (Real.rpow_pos_of_pos (by norm_num) (p - 1))).isHermitian) hle
    dsimp [A₀, C, p] at hm
    rw [smul_smul, eigMax_smul_of_nonneg isHermitian_one (by positivity),
      eigMax_smul_of_nonneg isHermitian_one (by norm_num), eigMax_one, mul_one, mul_one,
      show ((1 / 4 : ℝ)) ^ ((1 / 2 : ℝ) - 1) = 2 by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num] at hm
    norm_num at hm
  have hprob : μ.real {ω | ¬ (eigMax (weightedPowerMean w (q * p) (fun i ↦ X i ω)) ^ (p - 1) •
      weightedPowerMean w (q * p) (fun i ↦ X i ω) ≤ C)} = 1 := by
    rw [show {ω : Unit | ¬ (eigMax (weightedPowerMean w (q * p) (fun i ↦ X i ω)) ^ (p - 1) •
      weightedPowerMean w (q * p) (fun i ↦ X i ω) ≤ C)} = Set.univ by
      ext ⟨⟩; exact iff_of_true hnot_le trivial, probReal_univ]
  have htrace : RCLike.re (((∫ ω, (weightedPowerMean w q (fun i ↦ (X i ω) ^ p) *
      weightedPowerMean w q (fun i ↦ X i ω)) ^ (1 : ℝ) ∂μ) * C⁻¹).trace) = 5 / 8 := by
    rw [integral_dirac _ ()]
    change RCLike.re (((weightedPowerMean w q (fun _ ↦ A₀ ^ p) *
      weightedPowerMean w q (fun _ ↦ A₀)) ^ (1 : ℝ) * C⁻¹).trace) = 5 / 8
    rw [hM_one_p, hM_one, show ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A₀ =
        (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
      dsimp [A₀]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num,
      CFC.rpow_one _ (PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 8)).posSemidef.nonneg,
      show C⁻¹ = (5 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
        dsimp [C]; rw [inv_pos_smul (by norm_num : (0 : ℝ) < 2 / 5) PosDef.one, inv_one]; norm_num,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, trace_smul, trace_one,
      Fintype.card_fin]
    norm_num
  exact ⟨inferInstance, hw, Eventually.of_forall fun _ _ ↦ hA₀, hC, hprob, htrace,
    by rw [hprob, htrace]; norm_num⟩
end StrayFactorCounterexample
end Section6Theorem4

/-! ### Section 7: Theorem 5 — Counterexamples and Repaired Bounds -/

section Section7Theorem5Counterexamples
open scoped Matrix.Norms.L2Operator

private lemma diag_re_le_of_le_fin_two {P Q : Matrix (Fin 2) (Fin 2) ℂ} (h : P ≤ Q) (i : Fin 2) :
    RCLike.re (P i i) ≤ RCLike.re (Q i i) := by
  have hv := (Matrix.le_iff.mp h).re_dotProduct_nonneg (Pi.single i 1)
  simpa [Matrix.mulVec_single_one] using hv

private lemma fin_two_diag_one_two_props :
    let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
    A₀.PosDef ∧
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A₀ ∧
      A₀ ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      A₀ ^ (2 : ℝ) = Matrix.diagonal ![(1 : ℂ), 4] ∧
      eigMin A₀ = 1 ∧ eigMax A₀ = 2 := by
  intro A₀
  have hA₀ : A₀.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAm : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A₀ := Matrix.le_iff.mpr <|
    (show A₀ - (1 : ℝ) • 1 = Matrix.diagonal ![(0 : ℂ), 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]; norm_num) ▸
      PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAU : A₀ ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.le_iff.mpr <|
    (show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀ = Matrix.diagonal ![(1 : ℂ), 0] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, Complex.real_smul]; norm_num) ▸
      PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA₀_sq : A₀ ^ (2 : ℝ) = Matrix.diagonal ![(1 : ℂ), 4] := by
    rw [show A₀ ^ (2 : ℝ) = A₀ ^ (2 : ℕ) from CFC.rpow_natCast A₀ 2 hA₀.posSemidef.nonneg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, sq]; norm_num
  exact ⟨hA₀, hAm, hAU, hA₀_sq,
    le_antisymm (by simpa [A₀, Complex.real_smul] using
      diag_re_le_of_le_fin_two (eigMin_smul_one_le hA₀.isHermitian) 0)
      ((le_eigMin_iff hA₀.isHermitian 1).mpr hAm),
    le_antisymm ((eigMax_le_iff hA₀.isHermitian 2).mpr hAU)
      (by simpa [A₀, Complex.real_smul] using
        diag_re_le_of_le_fin_two (le_eigMax_smul_one hA₀.isHermitian) 1)⟩

/-- **Counterexample 1 to Theorem 5 (Eqs. 149 and 141)**:
at `k = 1`, `w = fun _ ↦ 1`, `q = 1`, `p = 2`, `r = 1`, `m = 1`, `U = 2`,
`A _ _ = diagonal ![1, 2]`, `C = diagonal ![100, 39 / 10]`, and `μ = Measure.dirac ()`,
pairing `K₁ * K₂ ^ (1 / q)` with `eigMin (X ()) ^ (p - 1)` fails both in the Loewner order
(`225 / 64 < 4`) and in the Markov tail inequality at `r = 1` (`1 > 6117 / 6656`). -/
theorem not_weightedPowerMean_rpow_le_kantorovich_eigMin_fin_two :
    let μ : Measure Unit := Measure.dirac ()
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let A : Fin 1 → Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ Matrix.diagonal ![(1 : ℂ), 2]
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(100 : ℂ), 39 / 10]
    let X : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun ω ↦ weightedPowerMean w 1 (fun i ↦ A i ω)
    let Y : Unit → Matrix (Fin 2) (Fin 2) ℂ :=
      fun ω ↦ weightedPowerMean w 1 (fun i ↦ (A i ω) ^ (2 : ℝ))
    let K₁ : ℝ := kantorovichConst 2 1 2
    let K₂ : Unit → ℝ := fun ω ↦
      kantorovichConst ((2 : ℝ) ^ (1 : ℝ) / eigMin (X ω) ^ (1 : ℝ))
        ((1 : ℝ) ^ (1 : ℝ) / eigMax (X ω) ^ (1 : ℝ)) 2
    IsProbabilityMeasure μ ∧ IsProbabilityWeights w ∧ C.PosDef ∧
      (∀ᵐ ω ∂μ, ∀ i, (A i ω).PosDef ∧
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A i ω ∧
        A i ω ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ (Y () ≤ (eigMin (X ()) ^ ((2 : ℝ) - 1) * K₁ * K₂ () ^ ((1 : ℝ) / 1)) • X ()) ∧
      μ.real {ω | ¬ (Y ω ≤ C)} = 1 ∧
      RCLike.re (((∫ ω, ((eigMin (X ω) ^ ((2 : ℝ) - 1) * K₁ * K₂ ω ^ ((1 : ℝ) / 1)) •
        X ω) ^ (1 : ℝ) ∂μ) * C⁻¹).trace) = 6117 / 6656 ∧
      ¬ (μ.real {ω | ¬ (Y ω ≤ C)} ≤
        RCLike.re (((∫ ω, ((eigMin (X ω) ^ ((2 : ℝ) - 1) * K₁ * K₂ ω ^ ((1 : ℝ) / 1)) •
          X ω) ^ (1 : ℝ) ∂μ) * C⁻¹).trace)) := by
  intro μ w A C X Y K₁ K₂
  have hw : IsProbabilityWeights w :=
    isProbabilityWeights_iff.mpr ⟨fun _ ↦ zero_le_one, by simp [w]⟩
  obtain ⟨hA₀, hAm, hAU, hA₀_sq, heigMin, heigMax⟩ := fin_two_diag_one_two_props
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
  have hC : C.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX_eq : X () = A₀ := by
    dsimp [X]; rw [weightedPowerMean_one hw (fun _ ↦ hA₀), weightedArithMean_apply]; simp [w, A₀]
  have hY_eq : Y () = Matrix.diagonal ![(1 : ℂ), 4] := by
    dsimp [Y]; rw [weightedPowerMean_one hw (fun _ ↦ hA₀.rpow_posDef 2), weightedArithMean_apply]
    simp [w, hA₀_sq]
  have hK₁ : K₁ = 9 / 8 := by dsimp [K₁]; rw [kantorovichConst_two zero_lt_one one_le_two]; norm_num
  have hK₂ : K₂ () = 25 / 16 := by
    dsimp [K₂]; rw [hX_eq, heigMin, heigMax]; norm_num
    rw [kantorovichConst_two (by norm_num) (by norm_num)]; norm_num
  have hcoeff : eigMin (X ()) ^ ((2 : ℝ) - 1) * K₁ * K₂ () ^ ((1 : ℝ) / 1) = 225 / 128 := by
    rw [hX_eq, heigMin, hK₁, hK₂]; norm_num
  have hnot_loewner :
      ¬ (Y () ≤ (eigMin (X ()) ^ ((2 : ℝ) - 1) * K₁ * K₂ () ^ ((1 : ℝ) / 1)) • X ()) := fun hle ↦ by
    rw [hcoeff, hX_eq, hY_eq] at hle
    have h1 := diag_re_le_of_le_fin_two hle 1; simp [A₀, Complex.real_smul] at h1; norm_num at h1
  have hnot_YC : ¬ (Y () ≤ C) := fun hle ↦ by
    rw [hY_eq] at hle; have h1 := diag_re_le_of_le_fin_two hle 1; simp [C] at h1; norm_num at h1
  have hprob : μ.real {ω | ¬ (Y ω ≤ C)} = 1 := by
    rw [show {ω : Unit | ¬ (Y ω ≤ C)} = Set.univ by ext ⟨⟩; simp [hnot_YC], probReal_univ]
  have htrace : RCLike.re (((∫ ω, ((eigMin (X ω) ^ ((2 : ℝ) - 1) * K₁ * K₂ ω ^ ((1 : ℝ) / 1)) •
      X ω) ^ (1 : ℝ) ∂μ) * C⁻¹).trace) = 6117 / 6656 := by
    rw [integral_dirac _ (), hcoeff, hX_eq,
      CFC.rpow_one ((225 / 128 : ℝ) • A₀) (hA₀.smul (by norm_num)).posSemidef.nonneg,
      show C⁻¹ = Matrix.diagonal ![(1 / 100 : ℂ), 10 / 39] from Matrix.inv_eq_right_inv <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C]]
    simp [A₀, Matrix.trace, Fin.sum_univ_two, Complex.real_smul]; norm_num
  exact ⟨inferInstance, hw, hC, Eventually.of_forall fun _ _ ↦ ⟨hA₀, hAm, hAU⟩,
    hnot_loewner, hprob, htrace, by rw [hprob, htrace]; norm_num⟩

/-- **Counterexample 2 to Theorem 5 (`q < 0` reverse bound and Eq. 142)**:
at `k = 1`, `w = fun _ ↦ 1`, `q = -1`, `p = 2`, `r = 1`, `m = 1`, `U = 2`,
`A _ _ = diagonal ![1, 2]`, `C = diagonal ![11 / 10, 100]`, and `μ = Measure.dirac ()`,
pairing `K₁⁻¹ * (K'₂) ^ (1 / q)` with `eigMax (X ()) ^ (p - 1)` fails both in the Loewner order
(`256 / 225 > 1`) and in the Markov tail inequality at `r = 1` (`1 > 261 / 275`). -/
theorem not_kantorovich_inv_eigMax_le_weightedPowerMean_neg_rpow_fin_two :
    let μ : Measure Unit := Measure.dirac ()
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let A : Fin 1 → Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ Matrix.diagonal ![(1 : ℂ), 2]
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(11 / 10 : ℂ), 100]
    let X : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun ω ↦ weightedPowerMean w (-1) (fun i ↦ A i ω)
    let Y : Unit → Matrix (Fin 2) (Fin 2) ℂ :=
      fun ω ↦ weightedPowerMean w (-1) (fun i ↦ (A i ω) ^ (2 : ℝ))
    let K₁ : ℝ := kantorovichConst 2 1 2
    let K'₂ : Unit → ℝ := fun ω ↦
      kantorovichConst (eigMax (X ω) ^ (-1 : ℝ) / (1 : ℝ) ^ (-1 : ℝ))
        (eigMin (X ω) ^ (-1 : ℝ) / (2 : ℝ) ^ (-1 : ℝ)) 2
    IsProbabilityMeasure μ ∧ IsProbabilityWeights w ∧ C.PosDef ∧
      (∀ᵐ ω ∂μ, ∀ i, (A i ω).PosDef ∧
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A i ω ∧
        A i ω ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ ((eigMax (X ()) ^ ((2 : ℝ) - 1) * K₁⁻¹ * K'₂ () ^ ((1 : ℝ) / (-1 : ℝ))) • X () ≤ Y ()) ∧
      μ.real {ω | ¬ ((eigMax (X ω) ^ ((2 : ℝ) - 1) * K₁⁻¹ * K'₂ ω ^ ((1 : ℝ) / (-1 : ℝ))) •
        X ω ≤ C)} = 1 ∧
      RCLike.re (((∫ ω, (Y ω) ^ (1 : ℝ) ∂μ) * C⁻¹).trace) = 261 / 275 ∧
      ¬ (μ.real {ω | ¬ ((eigMax (X ω) ^ ((2 : ℝ) - 1) * K₁⁻¹ * K'₂ ω ^ ((1 : ℝ) / (-1 : ℝ))) •
        X ω ≤ C)} ≤ RCLike.re (((∫ ω, (Y ω) ^ (1 : ℝ) ∂μ) * C⁻¹).trace)) := by
  intro μ w A C X Y K₁ K'₂
  have hw : IsProbabilityWeights w :=
    isProbabilityWeights_iff.mpr ⟨fun _ ↦ zero_le_one, by simp [w]⟩
  obtain ⟨hA₀, hAm, hAU, hA₀_sq, heigMin, heigMax⟩ := fin_two_diag_one_two_props
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
  have hC : C.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX_eq : X () = A₀ := by
    dsimp [X]; rw [weightedPowerMean_neg_one hw (fun _ ↦ hA₀)]
    exact (isMultivarKuboAndoMean_weightedHarmMean hw).idempotent hA₀
  have hY_eq : Y () = Matrix.diagonal ![(1 : ℂ), 4] := by
    dsimp [Y]; rw [weightedPowerMean_neg_one hw (fun _ ↦ hA₀.rpow_posDef 2)]
    exact ((isMultivarKuboAndoMean_weightedHarmMean hw).idempotent (hA₀.rpow_posDef 2)).trans
      hA₀_sq
  have hcoeff :
      eigMax (X ()) ^ ((2 : ℝ) - 1) * K₁⁻¹ * K'₂ () ^ ((1 : ℝ) / (-1 : ℝ)) = 256 / 225 := by
    have hK₁ : K₁ = 9 / 8 := by
      dsimp [K₁]; rw [kantorovichConst_two zero_lt_one one_le_two]; norm_num
    have hK'₂ : K'₂ () = 25 / 16 := by
      dsimp [K'₂]; rw [hX_eq, heigMin, heigMax]; norm_num
      rw [kantorovichConst_comm, kantorovichConst_two (by norm_num) (by norm_num)]; norm_num
    rw [hX_eq, heigMax, hK₁, hK'₂]; norm_num [Real.rpow_neg_one]
  have hnot_loewner :
      ¬ ((eigMax (X ()) ^ ((2 : ℝ) - 1) * K₁⁻¹ * K'₂ () ^ ((1 : ℝ) / (-1 : ℝ))) • X () ≤ Y ()) :=
    fun hle ↦ by
      rw [hcoeff, hX_eq, hY_eq] at hle
      have h0 := diag_re_le_of_le_fin_two hle 0; simp [A₀, Complex.real_smul] at h0; norm_num at h0
  have hnot_XC :
      ¬ ((eigMax (X ()) ^ ((2 : ℝ) - 1) * K₁⁻¹ * K'₂ () ^ ((1 : ℝ) / (-1 : ℝ))) • X () ≤ C) :=
    fun hle ↦ by
      rw [hcoeff, hX_eq] at hle
      have h0 := diag_re_le_of_le_fin_two hle 0
      simp [A₀, C, Complex.real_smul] at h0; norm_num at h0
  have hprob : μ.real {ω | ¬ ((eigMax (X ω) ^ ((2 : ℝ) - 1) * K₁⁻¹ *
      K'₂ ω ^ ((1 : ℝ) / (-1 : ℝ))) • X ω ≤ C)} = 1 := by
    rw [show {ω : Unit | ¬ ((eigMax (X ω) ^ ((2 : ℝ) - 1) * K₁⁻¹ *
      K'₂ ω ^ ((1 : ℝ) / (-1 : ℝ))) • X ω ≤ C)} = Set.univ by
      ext ⟨⟩; exact iff_of_true hnot_XC trivial, probReal_univ]
  have htrace : RCLike.re (((∫ ω, (Y ω) ^ (1 : ℝ) ∂μ) * C⁻¹).trace) = 261 / 275 := by
    rw [integral_dirac _ (), hY_eq,
      CFC.rpow_one _ (hA₀_sq ▸ hA₀.rpow_posDef 2).posSemidef.nonneg,
      show C⁻¹ = Matrix.diagonal ![(10 / 11 : ℂ), 1 / 100] from Matrix.inv_eq_right_inv <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C]]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  exact ⟨inferInstance, hw, hC, Eventually.of_forall fun _ _ ↦ ⟨hA₀, hAm, hAU⟩,
    hnot_loewner, hprob, htrace, by rw [hprob, htrace]; norm_num⟩
end Section7Theorem5Counterexamples

section Section7Theorem5Repaired
variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

private lemma weightedPowerMean_eig_bounds_of_mem_Icc [Nonempty n] {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q U m : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) (hm : 0 < m)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    (hAm : ∀ i, m • (1 : Matrix n n ℂ) ≤ A i) (hAU : ∀ i, A i ≤ U • (1 : Matrix n n ℂ)) :
    m ≤ eigMin (weightedPowerMean w q A) ∧ eigMax (weightedPowerMean w q A) ≤ U := by
  have _ : NeZero k := hw.neZero
  have hM := isMultivarKuboAndoMean_weightedPowerMean (n := n) hw hq
  have hX := weightedPowerMean_posDef hw hq hA
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hU : 0 < U := hm.trans_le (((le_eigMin_iff (hA i₀).isHermitian m).mpr (hAm i₀)).trans
    ((eigMin_le_eigMax (hA i₀).isHermitian).trans
      ((eigMax_le_iff (hA i₀).isHermitian U).mpr (hAU i₀))))
  refine ⟨(le_eigMin_iff hX.isHermitian m).mpr ?_, (eigMax_le_iff hX.isHermitian U).mpr ?_⟩
  · calc m • (1 : Matrix n n ℂ) = weightedPowerMean w q (fun _ ↦ m • 1) :=
          (hM.idempotent (PosDef.one.smul hm)).symm
      _ ≤ weightedPowerMean w q A := hM.mono (fun _ ↦ PosDef.one.smul hm) hA hAm
  · calc weightedPowerMean w q A ≤ weightedPowerMean w q (fun _ ↦ U • 1) :=
          hM.mono hA (fun _ ↦ PosDef.one.smul hU) hAU
      _ = U • (1 : Matrix n n ℂ) := hM.idempotent (PosDef.one.smul hU)

/-- **Theorem 5 repaired deterministic upper bound (`q ∈ (0, 1]`, `1 ≤ p`)**:
`weightedPowerMean w q (fun i ↦ (A i) ^ p) ≤ (eigMax X ^ (p - 1) * K₁ * K₂ ^ (1 / q)) • X`
where `X = weightedPowerMean w q A`, `K₁ = kantorovichConst U m p`, and
`K₂ = kantorovichConst (U ^ q / eigMin X ^ q) (m ^ q / eigMax X ^ q) p`. -/
theorem weightedPowerMean_rpow_le_kantorovich_eigMax {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q U m p : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    (hm : 0 < m) (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    (hAm : ∀ i, m • (1 : Matrix n n ℂ) ≤ A i) (hAU : ∀ i, A i ≤ U • (1 : Matrix n n ℂ)) :
    weightedPowerMean w q (fun i ↦ (A i) ^ p) ≤
      (eigMax (weightedPowerMean w q A) ^ (p - 1) * kantorovichConst U m p *
        kantorovichConst
          (U ^ q / eigMin (weightedPowerMean w q A) ^ q)
          (m ^ q / eigMax (weightedPowerMean w q A) ^ q) p ^ (1 / q)) •
        weightedPowerMean w q A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have _ : NeZero k := hw.neZero
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hmU : m ≤ U := le_of_smul_one_le_le_smul_one (hA i₀) (hAm i₀) (hAU i₀)
  have hU : 0 < U := hm.trans_le hmU
  have hg : IsKuboAndoRepFun (fun x : ℝ ↦ x ^ q) := isKuboAndoRepFun_rpow ⟨hq.1.le, hq.2⟩
  have hg_nc : IsNonConstantRepFun (fun x : ℝ ↦ x ^ q) := isNonConstantRepFun_rpow hq.1.ne'
  set X : Matrix n n ℂ := weightedPowerMean w q A
  have hX : X.PosDef := weightedPowerMean_posDef_of_mem_Ioc hw hq hA
  set lmin : ℝ := eigMin X; have hlmin : 0 < lmin := eigMin_pos hX
  set lmax : ℝ := eigMax X; have hlmax : 0 < lmax := eigMax_pos hX
  have hlmin_le_lmax : lmin ≤ lmax := eigMin_le_eigMax hX.isHermitian
  set m₂ : ℝ := m ^ q / lmax ^ q; set M₂ : ℝ := U ^ q / lmin ^ q
  have hm₂ : 0 < m₂ := div_pos (Real.rpow_pos_of_pos hm q) (Real.rpow_pos_of_pos hlmax q)
  have hm₂M₂ : m₂ ≤ M₂ := by
    have hdiv_le : m / lmax ≤ U / lmin :=
      (div_le_div_of_nonneg_right hmU hlmax.le).trans
        (div_le_div_of_nonneg_left hU.le hlmin hlmin_le_lmax)
    have hrpow := Real.rpow_le_rpow (div_nonneg hm.le hlmax.le) hdiv_le hq.1.le
    rwa [Real.div_rpow hm.le hlmax.le, Real.div_rpow hU.le hlmin.le] at hrpow
  set K₁ : ℝ := kantorovichConst U m p; have hK₁ : 0 < K₁ := kantorovichConst_pos hm hmU hp
  set K₂ : ℝ := kantorovichConst M₂ m₂ p; have hK₂ : 0 < K₂ := kantorovichConst_pos hm₂ hm₂M₂ hp
  set c : ℝ := lmax ^ (p - 1) * K₁ * K₂ ^ (1 / q)
  have hc : 0 < c := by positivity
  rw [weightedPowerMean_of_pos w hq.1]
  refine deformedMean_le_smul_of_le_one' (isMultivarKuboAndoMean_weightedArithMean hw)
    hg hg_nc (fun i ↦ (hA i).rpow_posDef p) hX hc ?_
  rw [weightedArithMean_apply]
  set Z : Matrix n n ℂ := CFC.sqrt X⁻¹; let B : Matrix n n ℂ := lmax ^ ((1 : ℝ) / 2) • Z
  have hZ : Z.PosDef := by dsimp [Z]; rw [CFC.sqrt_eq_rpow]; exact hX.inv.rpow_posDef (1 / 2)
  have hB1 : (1 : Matrix n n ℂ) ≤ B ^ 2 := by
    rw [sq, show B * B = B * 1 * B by rw [Matrix.mul_one], rpow_half_smul_mul hlmax Z 1,
      Matrix.mul_one, CFC.sqrt_mul_sqrt_self X⁻¹ hX.inv.posSemidef.nonneg]
    have hinv := hX.inv_le_inv (le_eigMax_smul_one hX.isHermitian)
    rw [inv_pos_smul hlmax PosDef.one, inv_one] at hinv
    simpa [smul_smul, mul_inv_cancel₀ hlmax.ne'] using real_smul_le_smul_mat hlmax.le hinv
  let S : Fin k → Matrix n n ℂ := fun i ↦ (Z * A i * Z) ^ q
  have hSi_pd : ∀ i, (Z * A i * Z).PosDef := fun i ↦ posDef_sqrt_inv_conj_mat hX (hA i)
  have hS_pd : ∀ i, (S i).PosDef := fun i ↦ (hSi_pd i).rpow_posDef q
  have hterm : ∀ i, cfc (fun x : ℝ ↦ x ^ q) (c⁻¹ • (Z * (A i) ^ p * Z)) ≤ K₂⁻¹ • (S i) ^ p :=
    fun i ↦ by
      have hSip := posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)
      rw [← CFC.rpow_eq_cfc_real (hSip.smul (inv_pos.mpr hc)).posSemidef.nonneg]
      have hkant := conj_rpow_le_kantorovichConst_smul_rpow_of_one_le_sq (hA i)
        (hZ.smul (Real.rpow_pos_of_pos hlmax (1 / 2))) hm hmU hp (hAm i) (hAU i) hB1
      rw [rpow_half_smul_mul hlmax Z ((A i) ^ p), rpow_half_smul_mul hlmax Z (A i),
        (hSi_pd i).smul_rpow hlmax p, smul_smul] at hkant
      have hscal1 : 0 < K₁ * lmax ^ p := mul_pos hK₁ (Real.rpow_pos_of_pos hlmax p)
      have hstep1 := real_smul_le_smul_mat (inv_nonneg.mpr hscal1.le) hkant
      have hscal_eq : (K₁ * lmax ^ p)⁻¹ * lmax = (lmax ^ (p - 1) * K₁)⁻¹ := by
        rw [show lmax ^ p = lmax ^ (p - 1) * lmax by
          rw [← Real.rpow_add_one hlmax.ne', sub_add_cancel]]
        field_simp [hK₁.ne', hlmax.ne', (Real.rpow_pos_of_pos hlmax (p - 1)).ne']
      rw [inv_smul_smul₀ hscal1.ne', smul_smul, hscal_eq] at hstep1
      have hK2q : 0 < K₂ ^ (1 / q) := Real.rpow_pos_of_pos hK₂ (1 / q)
      have hstep2 := real_smul_le_smul_mat (inv_nonneg.mpr hK2q.le) hstep1
      have hc_inv : c⁻¹ = (K₂ ^ (1 / q))⁻¹ * (lmax ^ (p - 1) * K₁)⁻¹ := by
        dsimp [c]; field_simp [hK₁.ne', (Real.rpow_pos_of_pos hlmax (p - 1)).ne', hK2q.ne']
      rw [smul_smul, ← hc_inv] at hstep2
      have hrpow_q := (hSip.smul (inv_pos.mpr hc)).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
        ⟨hq.1.le, hq.2⟩ hstep2
      rw [((hSi_pd i).rpow_posDef p).smul_rpow (inv_pos.mpr hK2q) q,
        Real.inv_rpow hK2q.le, ← Real.rpow_mul hK₂.le, one_div_mul_cancel hq.1.ne',
        Real.rpow_one, CFC.rpow_rpow (Z * A i * Z) p q (hSi_pd i).isStrictlyPositive,
        mul_comm p q, ← CFC.rpow_rpow (Z * A i * Z) q p (hSi_pd i).isStrictlyPositive] at hrpow_q
      exact hrpow_q
  have hS_lo : ∀ i, m₂ • (1 : Matrix n n ℂ) ≤ S i := fun i ↦ by
    have hXinv_lo : lmax⁻¹ • (1 : Matrix n n ℂ) ≤ X⁻¹ := by
      have hinv := hX.inv_le_inv (le_eigMax_smul_one hX.isHermitian)
      rwa [inv_pos_smul (eigMax_pos hX) PosDef.one, inv_one] at hinv
    have hconj_lo : (m * lmax⁻¹) • (1 : Matrix n n ℂ) ≤ Z * A i * Z := by
      have hc1 := conj_le_conj_herm hZ.isHermitian (hAm i)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        CFC.sqrt_mul_sqrt_self X⁻¹ hX.inv.posSemidef.nonneg] at hc1
      rw [← smul_smul]
      exact (real_smul_le_smul_mat hm.le hXinv_lo).trans hc1
    refine (le_eigMin_iff (hS_pd i).isHermitian m₂).mp ?_
    rw [eigMin_rpow_of_nonneg (hSi_pd i) hq.1.le]
    change m ^ q / lmax ^ q ≤ eigMin (Z * A i * Z) ^ q
    rw [← Real.div_rpow hm.le hlmax.le, div_eq_mul_inv]
    exact Real.rpow_le_rpow (mul_nonneg hm.le (inv_nonneg.mpr hlmax.le))
      ((le_eigMin_iff (hSi_pd i).isHermitian (m * lmax⁻¹)).mpr hconj_lo) hq.1.le
  have hS_hi : ∀ i, S i ≤ M₂ • (1 : Matrix n n ℂ) := fun i ↦ by
    have hXinv_hi : X⁻¹ ≤ lmin⁻¹ • (1 : Matrix n n ℂ) := by
      have hinv := (PosDef.one.smul (eigMin_pos hX)).inv_le_inv (eigMin_smul_one_le hX.isHermitian)
      rwa [inv_pos_smul (eigMin_pos hX) PosDef.one, inv_one] at hinv
    have hconj_hi : Z * A i * Z ≤ (U * lmin⁻¹) • (1 : Matrix n n ℂ) := by
      have hc1 := conj_le_conj_herm hZ.isHermitian (hAU i)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        CFC.sqrt_mul_sqrt_self X⁻¹ hX.inv.posSemidef.nonneg] at hc1
      rw [← smul_smul]
      exact hc1.trans (real_smul_le_smul_mat hU.le hXinv_hi)
    refine (eigMax_le_iff (hS_pd i).isHermitian M₂).mp ?_
    rw [eigMax_rpow_of_nonneg (hSi_pd i) hq.1.le]
    change eigMax (Z * A i * Z) ^ q ≤ U ^ q / lmin ^ q
    rw [← Real.div_rpow hU.le hlmin.le, div_eq_mul_inv]
    exact Real.rpow_le_rpow (eigMax_pos (hSi_pd i)).le
      ((eigMax_le_iff (hSi_pd i).isHermitian (U * lmin⁻¹)).mpr hconj_hi) hq.1.le
  obtain ⟨hw_nonneg, hw_sum⟩ := isProbabilityWeights_iff.mp hw
  have hsum_le : ∑ i, w i • cfc (fun x : ℝ ↦ x ^ q) (c⁻¹ • (Z * (A i) ^ p * Z)) ≤
      K₂⁻¹ • ∑ i, w i • (S i) ^ p :=
    (Finset.sum_le_sum fun i _ ↦ real_smul_le_smul_mat (hw_nonneg i) (hterm i)).trans_eq
      (by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _)
  have hmp := sum_smul_rpow_le_kantorovichConst_smul_rpow_sum hS_pd hm₂ hm₂M₂ hp hS_lo hS_hi
    hw_nonneg hw_sum
  rw [sum_smul_sqrt_inv_conj_rpow_eq_one_of_mem_Ioc hw hq hA, CFC.one_rpow] at hmp
  exact hsum_le.trans ((real_smul_le_smul_mat (inv_nonneg.mpr hK₂.le) hmp).trans_eq
    (by rw [smul_smul, inv_mul_cancel₀ hK₂.ne', one_smul]))

/-- **Theorem 5 repaired deterministic lower bound (`q ∈ [-1, 0)`, `1 ≤ p`)**:
`(eigMin X ^ (p - 1) * K₁⁻¹ * K'₂ ^ (1 / q)) • X ≤ weightedPowerMean w q (fun i ↦ (A i) ^ p)`
where `X = weightedPowerMean w q A`, `K₁ = kantorovichConst U m p`, and
`K'₂ = kantorovichConst (eigMax X ^ q / m ^ q) (eigMin X ^ q / U ^ q) p`. -/
theorem kantorovich_inv_eigMin_le_weightedPowerMean_neg_rpow {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q U m p : ℝ} (hq : q ∈ Ico (-1 : ℝ) 0)
    (hm : 0 < m) (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    (hAm : ∀ i, m • (1 : Matrix n n ℂ) ≤ A i) (hAU : ∀ i, A i ≤ U • (1 : Matrix n n ℂ)) :
    (eigMin (weightedPowerMean w q A) ^ (p - 1) * (kantorovichConst U m p)⁻¹ *
        kantorovichConst
          (eigMax (weightedPowerMean w q A) ^ q / m ^ q)
          (eigMin (weightedPowerMean w q A) ^ q / U ^ q) p ^ (1 / q)) •
        weightedPowerMean w q A ≤
      weightedPowerMean w q (fun i ↦ (A i) ^ p) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have _ : NeZero k := hw.neZero
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hmU : m ≤ U := le_of_smul_one_le_le_smul_one (hA i₀) (hAm i₀) (hAU i₀)
  have hU : 0 < U := hm.trans_le hmU
  have hnq_mem : -q ∈ Ioc (0 : ℝ) 1 := ⟨neg_pos.mpr hq.2, by linarith [hq.1]⟩
  set X : Matrix n n ℂ := weightedPowerMean w q A
  set Y : Matrix n n ℂ := weightedPowerMean w q (fun i ↦ (A i) ^ p)
  have hX : X.PosDef := weightedPowerMean_posDef_of_mem_Ico hw hq hA
  have hY : Y.PosDef := weightedPowerMean_posDef_of_mem_Ico hw hq fun i ↦ (hA i).rpow_posDef p
  have hB : ∀ i, ((A i)⁻¹).PosDef := fun i ↦ (hA i).inv
  have hBm : ∀ i, U⁻¹ • (1 : Matrix n n ℂ) ≤ (A i)⁻¹ := fun i ↦ by
    have hinv := (hA i).inv_le_inv (hAU i); rwa [inv_pos_smul hU PosDef.one, inv_one] at hinv
  have hBU : ∀ i, (A i)⁻¹ ≤ m⁻¹ • (1 : Matrix n n ℂ) := fun i ↦ by
    have hinv := (PosDef.one.smul hm).inv_le_inv (hAm i)
    rwa [inv_pos_smul hm PosDef.one, inv_one] at hinv
  have hdual := weightedPowerMean_rpow_le_kantorovich_eigMax hw hnq_mem
    (inv_pos.mpr hU) hp hB hBm hBU
  have hX_inv : weightedPowerMean w (-q) (fun i ↦ (A i)⁻¹) = X⁻¹ := by
    have h1 := weightedPowerMean_neg_eq_adjointMean hw hnq_mem.1 hnq_mem.2 hA
    rw [neg_neg, adjointMean_apply] at h1
    change weightedPowerMean w (-q) (fun i ↦ (A i)⁻¹) = (weightedPowerMean w q A)⁻¹
    rw [h1, posDef_inv_inv (weightedPowerMean_posDef_of_mem_Ioc hw hnq_mem hB)]
  have hY_inv : weightedPowerMean w (-q) (fun i ↦ ((A i)⁻¹) ^ p) = Y⁻¹ := by
    have h1 := weightedPowerMean_neg_eq_adjointMean hw hnq_mem.1 hnq_mem.2
      fun i ↦ (hA i).rpow_posDef p
    rw [neg_neg, adjointMean_apply] at h1
    change weightedPowerMean w (-q) (fun i ↦ ((A i)⁻¹) ^ p) =
      (weightedPowerMean w q fun i ↦ (A i) ^ p)⁻¹
    rw [show (fun i ↦ ((A i)⁻¹) ^ p) = fun i ↦ ((A i) ^ p)⁻¹ from funext fun i ↦ by
      symm; rw [Matrix.nonsing_inv_eq_ringInverse,
        CFC.inverse_rpow (A i) p (hA i).isStrictlyPositive, (hA i).rpow_neg],
      h1, posDef_inv_inv (weightedPowerMean_posDef_of_mem_Ioc hw hnq_mem
        fun i ↦ ((hA i).rpow_posDef p).inv)]
  simp only [hX_inv, hY_inv, kantorovichConst_inv_swap hm hmU hp, eigMax_inv hX, eigMin_inv hX,
    Real.inv_rpow (eigMin_pos hX).le, Real.inv_rpow hU.le, Real.inv_rpow hm.le,
    Real.inv_rpow (eigMax_pos hX).le] at hdual
  have harg1 : (m ^ (-q))⁻¹ / (eigMax X ^ (-q))⁻¹ = (eigMax X ^ q / m ^ q)⁻¹ := by
    rw [Real.rpow_neg hm.le, Real.rpow_neg (eigMax_pos hX).le, inv_inv, inv_inv,
      inv_div, div_eq_mul_inv]
  have harg2 : (U ^ (-q))⁻¹ / (eigMin X ^ (-q))⁻¹ = (eigMin X ^ q / U ^ q)⁻¹ := by
    rw [Real.rpow_neg hU.le, Real.rpow_neg (eigMin_pos hX).le, inv_inv, inv_inv,
      inv_div, div_eq_mul_inv]
  have hlo' : 0 < eigMax X ^ q / m ^ q :=
    div_pos (Real.rpow_pos_of_pos (eigMax_pos hX) q) (Real.rpow_pos_of_pos hm q)
  have hlt' : eigMax X ^ q / m ^ q ≤ eigMin X ^ q / U ^ q := by
    have hdiv_le : m / eigMax X ≤ U / eigMin X :=
      (div_le_div_of_nonneg_right hmU (eigMax_pos hX).le).trans
        (div_le_div_of_nonneg_left hU.le (eigMin_pos hX) (eigMin_le_eigMax hX.isHermitian))
    have hdiv_inv : (U / eigMin X)⁻¹ ≤ (m / eigMax X)⁻¹ :=
      inv_anti₀ (div_pos hm (eigMax_pos hX)) hdiv_le
    rw [inv_div, inv_div] at hdiv_inv
    have hrpow := Real.rpow_le_rpow_of_nonpos (div_pos (eigMin_pos hX) hU) hdiv_inv hq.2.le
    rwa [Real.div_rpow (eigMin_pos hX).le hU.le, Real.div_rpow (eigMax_pos hX).le hm.le] at hrpow
  have hKc : kantorovichConst (eigMin X ^ q / U ^ q) (eigMax X ^ q / m ^ q) p =
      kantorovichConst (eigMax X ^ q / m ^ q) (eigMin X ^ q / U ^ q) p :=
    kantorovichConst_comm _ _ _
  have hKc_pos : 0 < kantorovichConst (eigMax X ^ q / m ^ q) (eigMin X ^ q / U ^ q) p :=
    hKc ▸ kantorovichConst_pos hlo' hlt' hp
  rw [harg1, harg2, kantorovichConst_inv_swap hlo' hlt' hp, hKc, kantorovichConst_comm (M := m),
    show (1 : ℝ) / (-q) = -(1 / q) by ring, Real.rpow_neg hKc_pos.le] at hdual
  have hinv := hY.inv.inv_le_inv hdual
  have hcoeff_pos : 0 < eigMin X ^ (p - 1) * (kantorovichConst U m p)⁻¹ *
      kantorovichConst (eigMax X ^ q / m ^ q) (eigMin X ^ q / U ^ q) p ^ (1 / q) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (eigMin_pos hX) (p - 1))
      (inv_pos.mpr (kantorovichConst_pos hm hmU hp))) (Real.rpow_pos_of_pos hKc_pos (1 / q))
  have hcoeff_inv : (eigMin X ^ (p - 1))⁻¹ * kantorovichConst m U p *
      (kantorovichConst (eigMax X ^ q / m ^ q) (eigMin X ^ q / U ^ q) p ^ (1 / q))⁻¹ =
      (eigMin X ^ (p - 1) * (kantorovichConst U m p)⁻¹ *
        kantorovichConst (eigMax X ^ q / m ^ q) (eigMin X ^ q / U ^ q) p ^ (1 / q))⁻¹ := by
    rw [kantorovichConst_comm m U p, mul_inv, mul_inv, inv_inv]
  rwa [posDef_inv_inv hY, hcoeff_inv, inv_pos_smul (inv_pos.mpr hcoeff_pos) hX.inv,
    posDef_inv_inv hX, inv_inv] at hinv
section Probabilistic
open scoped Matrix.Norms.L2Operator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- **Theorem 5 repaired upper tail bound (`q ∈ (0, 1]`, `1 ≤ p`, `1 ≤ r`)** with `eigMax` and
threshold power `C ^ (-r)`. -/
theorem probReal_weightedPowerMean_rpow_not_le_le_kantorovich {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q U m p r : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    (hm : 0 < m) (hp : 1 ≤ p) (hr : 1 ≤ r)
    {A : Fin k → Ω → Matrix n n ℂ} (hA_meas : ∀ i, AEMeasurable (A i) μ)
    (hA_bounds : ∀ᵐ ω ∂μ, ∀ i, (A i ω).PosDef ∧
      m • (1 : Matrix n n ℂ) ≤ A i ω ∧ A i ω ≤ U • (1 : Matrix n n ℂ))
    {C : Matrix n n ℂ} (hC : C.PosDef) :
    μ.real {ω | ¬ (weightedPowerMean w q (fun i ↦ (A i ω) ^ p) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (((eigMax (weightedPowerMean w q (fun i ↦ A i ω)) ^ (p - 1) *
            kantorovichConst U m p *
            kantorovichConst
              (U ^ q / eigMin (weightedPowerMean w q (fun i ↦ A i ω)) ^ q)
              (m ^ q / eigMax (weightedPowerMean w q (fun i ↦ A i ω)) ^ q) p ^ (1 / q)) •
          weightedPowerMean w q (fun i ↦ A i ω)) ^ r) ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact probReal_not_le_le_of_isEmpty _ C _
  have _ : NeZero k := hw.neZero; obtain ⟨ω₀, hω₀⟩ := hA_bounds.exists
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hmU : m ≤ U := le_of_smul_one_le_le_smul_one (hω₀ i₀).1 (hω₀ i₀).2.1 (hω₀ i₀).2.2
  have hU : 0 < U := hm.trans_le hmU; set K₁ : ℝ := kantorovichConst U m p
  have hK₁ : 0 < K₁ := kantorovichConst_pos hm hmU hp
  have hq_Icc : q ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hq.1], hq.2⟩
  let X : Ω → Matrix n n ℂ := fun ω ↦ weightedPowerMean w q (fun i ↦ A i ω)
  let K₂ : Ω → ℝ := fun ω ↦
    kantorovichConst (U ^ q / eigMin (X ω) ^ q) (m ^ q / eigMax (X ω) ^ q) p
  let V : Ω → Matrix n n ℂ := fun ω ↦ (eigMax (X ω) ^ (p - 1) * K₁ * K₂ ω ^ (1 / q)) • X ω
  have hX_meas : AEMeasurable X μ := aemeasurable_weightedPowerMean hw hq_Icc hA_meas
    (by filter_upwards [hA_bounds] with ω hω i using (hω i).1)
  have hK₂_pow_meas : AEMeasurable (fun ω ↦ K₂ ω ^ (1 / q)) μ := by
    obtain ⟨X', hX'_m, hX_ae⟩ := hX_meas
    have hm1' : Measurable (fun ω ↦ U ^ q / eigMin (X' ω) ^ q) :=
      measurable_const.div ((Real.continuous_rpow_const hq.1.le).measurable.comp
        (measurable_eigMin.comp hX'_m))
    have hm2' : Measurable (fun ω ↦ m ^ q / eigMax (X' ω) ^ q) :=
      measurable_const.div ((Real.continuous_rpow_const hq.1.le).measurable.comp
        (measurable_eigMax.comp hX'_m))
    refine (((Real.continuous_rpow_const (one_div_pos.mpr hq.1).le).measurable.comp
      (measurable_kantorovichConst hm1' hm2' p)).aemeasurable).congr ?_
    filter_upwards [hX_ae] with ω hω; dsimp [K₂]; rw [hω]
  have hV_meas : AEMeasurable V μ :=
    (((((Real.continuous_rpow_const (sub_nonneg.mpr hp)).measurable.comp
      measurable_eigMax).comp_aemeasurable hX_meas).mul_const K₁).mul hK₂_pow_meas).smul hX_meas
  set a₀ : ℝ := m ^ q / U ^ q; set b₀ : ℝ := U ^ q / m ^ q
  have ha₀ : 0 < a₀ := div_pos (Real.rpow_pos_of_pos hm q) (Real.rpow_pos_of_pos hU q)
  set CK : ℝ := max 1 (b₀ ^ 2 * max (a₀ ^ (p - 2)) (b₀ ^ (p - 2)) * (a₀⁻¹) ^ p)
  have hCK : 0 ≤ CK := zero_le_one.trans (le_max_left _ _)
  have hV_ae : ∀ᵐ ω ∂μ, (V ω).PosDef ∧
      V ω ≤ (U ^ (p - 1) * K₁ * CK ^ (1 / q) * U) • (1 : Matrix n n ℂ) := by
    filter_upwards [hA_bounds] with ω hω
    have hAω : ∀ i, (A i ω).PosDef := fun i ↦ (hω i).1
    have hXω : (X ω).PosDef := weightedPowerMean_posDef_of_mem_Ioc hw hq hAω
    have heig := weightedPowerMean_eig_bounds_of_mem_Icc hw hq_Icc hm hAω
      (fun i ↦ (hω i).2.1) (fun i ↦ (hω i).2.2)
    have hm₂ : 0 < m ^ q / eigMax (X ω) ^ q :=
      div_pos (Real.rpow_pos_of_pos hm q) (Real.rpow_pos_of_pos (eigMax_pos hXω) q)
    have hm₂M₂ : m ^ q / eigMax (X ω) ^ q ≤ U ^ q / eigMin (X ω) ^ q := by
      have hdiv_le : m / eigMax (X ω) ≤ U / eigMin (X ω) :=
        (div_le_div_of_nonneg_right hmU (eigMax_pos hXω).le).trans
          (div_le_div_of_nonneg_left hU.le (eigMin_pos hXω) (eigMin_le_eigMax hXω.isHermitian))
      have hrpow := Real.rpow_le_rpow (div_nonneg hm.le (eigMax_pos hXω).le) hdiv_le hq.1.le
      rwa [Real.div_rpow hm.le (eigMax_pos hXω).le,
        Real.div_rpow hU.le (eigMin_pos hXω).le] at hrpow
    have hK₂_pos : 0 < K₂ ω := kantorovichConst_pos hm₂ hm₂M₂ hp
    have hK₂_le : K₂ ω ≤ CK := kantorovichConst_le_of_mem_Icc ha₀
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hm.le q)
        (Real.rpow_pos_of_pos (eigMax_pos hXω) q)
        (Real.rpow_le_rpow (eigMax_pos hXω).le heig.2 hq.1.le))
      hm₂M₂
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hU.le q)
        (Real.rpow_pos_of_pos hm q) (Real.rpow_le_rpow hm.le heig.1 hq.1.le)) hp
    have hscal_pos : 0 < eigMax (X ω) ^ (p - 1) * K₁ * K₂ ω ^ (1 / q) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos (eigMax_pos hXω) (p - 1)) hK₁)
        (Real.rpow_pos_of_pos hK₂_pos (1 / q))
    have hscal_le : eigMax (X ω) ^ (p - 1) * K₁ * K₂ ω ^ (1 / q) ≤
        U ^ (p - 1) * K₁ * CK ^ (1 / q) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (eigMax_pos hXω).le heig.2 (sub_nonneg.mpr hp)) hK₁.le)
        (Real.rpow_le_rpow hK₂_pos.le hK₂_le (one_div_pos.mpr hq.1).le)
        (Real.rpow_nonneg hK₂_pos.le (1 / q))
        (mul_nonneg (Real.rpow_nonneg hU.le (p - 1)) hK₁.le)
    exact ⟨hXω.smul hscal_pos,
      (smul_le_smul_of_posDef hscal_le hXω).trans
        ((real_smul_le_smul_mat (mul_nonneg (mul_nonneg (Real.rpow_nonneg hU.le (p - 1)) hK₁.le)
          (Real.rpow_nonneg hCK (1 / q)))
          ((eigMax_le_iff hXω.isHermitian U).mp heig.2)).trans_eq (smul_smul _ _ _))⟩
  have hV_int : Integrable (fun ω ↦ (V ω) ^ r) μ :=
    integrable_rpow_of_ae_posDef_le_smul_one hV_meas (by positivity) (zero_le_one.trans hr) hV_ae
  refine (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hV_int ?_).1
  filter_upwards [hV_ae, hA_bounds] with ω hVω hω
  exact ⟨hVω.1, weightedPowerMean_rpow_le_kantorovich_eigMax hw hq hm hp
    (fun i ↦ (hω i).1) (fun i ↦ (hω i).2.1) (fun i ↦ (hω i).2.2)⟩

/-- **Theorem 5 repaired lower tail bound (`q ∈ [-1, 0)`, `1 ≤ p`, `1 ≤ r`)** with `eigMin` and
threshold power `C ^ (-r)`. -/
theorem probReal_kantorovich_inv_weightedPowerMean_neg_not_le_le {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q U m p r : ℝ} (hq : q ∈ Ico (-1 : ℝ) 0)
    (hm : 0 < m) (hp : 1 ≤ p) (hr : 1 ≤ r)
    {A : Fin k → Ω → Matrix n n ℂ} (hA_meas : ∀ i, AEMeasurable (A i) μ)
    (hA_bounds : ∀ᵐ ω ∂μ, ∀ i, (A i ω).PosDef ∧
      m • (1 : Matrix n n ℂ) ≤ A i ω ∧ A i ω ≤ U • (1 : Matrix n n ℂ))
    {C : Matrix n n ℂ} (hC : C.PosDef) :
    μ.real {ω | ¬ (((eigMin (weightedPowerMean w q (fun i ↦ A i ω)) ^ (p - 1) *
        (kantorovichConst U m p)⁻¹ *
        kantorovichConst
          (eigMax (weightedPowerMean w q (fun i ↦ A i ω)) ^ q / m ^ q)
          (eigMin (weightedPowerMean w q (fun i ↦ A i ω)) ^ q / U ^ q) p ^ (1 / q)) •
        weightedPowerMean w q (fun i ↦ A i ω)) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (weightedPowerMean w q (fun i ↦ (A i ω) ^ p)) ^ r ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact probReal_not_le_le_of_isEmpty _ C _
  have _ : NeZero k := hw.neZero; obtain ⟨ω₀, hω₀⟩ := hA_bounds.exists
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hmU : m ≤ U := le_of_smul_one_le_le_smul_one (hω₀ i₀).1 (hω₀ i₀).2.1 (hω₀ i₀).2.2
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hU : 0 < U := hm.trans_le hmU
  have hq_Icc : q ∈ Icc (-1 : ℝ) 1 := ⟨hq.1, hq.2.le.trans zero_le_one⟩
  let W : Ω → Matrix n n ℂ := fun ω ↦ weightedPowerMean w q (fun i ↦ (A i ω) ^ p)
  have hAp_meas : ∀ i, AEMeasurable (fun ω ↦ (A i ω) ^ p) μ := fun i ↦ by
    refine ((TauCeti.measurable_matrix_cfc (Real.continuous_rpow_const hp_pos.le)).comp_aemeasurable
      (hA_meas i)).congr ?_
    filter_upwards [hA_bounds] with ω hω
    exact (CFC.rpow_eq_cfc_real (hω i).1.posSemidef.nonneg).symm
  have hW_meas := aemeasurable_weightedPowerMean hw hq_Icc hAp_meas
    (by filter_upwards [hA_bounds] with ω hω i using (hω i).1.rpow_posDef p)
  have hW_ae : ∀ᵐ ω ∂μ, (W ω).PosDef ∧ W ω ≤ U ^ p • (1 : Matrix n n ℂ) := by
    filter_upwards [hA_bounds] with ω hω
    have hAp_pd : ∀ i, ((A i ω) ^ p).PosDef := fun i ↦ (hω i).1.rpow_posDef p
    have hAp_le : ∀ i, (A i ω) ^ p ≤ U ^ p • (1 : Matrix n n ℂ) := fun i ↦
      (eigMax_le_iff (hAp_pd i).isHermitian (U ^ p)).mp
        ((eigMax_rpow_of_nonneg (hω i).1 hp_pos.le).trans_le
          (Real.rpow_le_rpow (eigMax_pos (hω i).1).le
            ((eigMax_le_iff (hω i).1.isHermitian U).mpr (hω i).2.2) hp_pos.le))
    have hM := isMultivarKuboAndoMean_weightedPowerMean (n := n) hw hq_Icc
    exact ⟨weightedPowerMean_posDef_of_mem_Ico hw hq hAp_pd,
      (hM.mono hAp_pd (fun _ ↦ PosDef.one.smul (Real.rpow_pos_of_pos hU p)) hAp_le).trans_eq
        (hM.idempotent (PosDef.one.smul (Real.rpow_pos_of_pos hU p)))⟩
  have hW_int : Integrable (fun ω ↦ (W ω) ^ r) μ :=
    integrable_rpow_of_ae_posDef_le_smul_one hW_meas (Real.rpow_nonneg hU.le p)
      (zero_le_one.trans hr) hW_ae
  refine (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hW_int ?_).1
  filter_upwards [hW_ae, hA_bounds] with ω hWω hω
  exact ⟨hWω.1, kantorovich_inv_eigMin_le_weightedPowerMean_neg_rpow hw hq hm hp
    (fun i ↦ (hω i).1) (fun i ↦ (hω i).2.1) (fun i ↦ (hω i).2.2)⟩
end Probabilistic
end Section7Theorem5Repaired

/-! ### Non-Commuting `Fin 2` Intended-Domain Witness -/

section NonCommWitness
/-- Concrete non-commuting `2 × 2` positive definite complex witness (`A 0 = diagonal ![1, 3]`,
`A 1 = [[2, i], [-i, 2]]`, `w = ![1 / 2, 1 / 2]`) verifying joint satisfiability of all
hypotheses of Theorems 3, 4, 5, and Corollary 1 on genuine non-commuting positive definite
random tensors (`A 0 * A 1 ≠ A 1 * A 0`). -/
theorem exists_noncomm_power_karcher_witness_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℝ),
      IsProbabilityWeights w ∧
      (∀ i, (A i).PosDef) ∧
      A 0 * A 1 ≠ A 1 * A 0 ∧
      (∀ i, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A i) ∧
      (∀ i, A i ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ {q p : ℝ}, 0 < q → q ≤ 1 → 1 ≤ p →
        eigMin (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A ≤
          weightedPowerMean w q (fun i ↦ (A i) ^ p)) ∧
      (∀ {p : ℝ}, 1 ≤ p →
        eigMin (karcherMean w A) ^ (p - 1) • karcherMean w A ≤
          karcherMean w (fun i ↦ (A i) ^ p)) ∧
      (∀ {q p : ℝ}, q ∈ Icc (-1 : ℝ) 1 → 1 ≤ p →
        eigMin (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A ≤
          weightedPowerMean w (q / p) (fun i ↦ (A i) ^ p) ∧
        weightedPowerMean w (q / p) (fun i ↦ (A i) ^ p) ≤
          eigMax (weightedPowerMean w q A) ^ (p - 1) • weightedPowerMean w q A) ∧
      (∀ {q p : ℝ}, q ∈ Ioc (0 : ℝ) 1 → 1 ≤ p →
        weightedPowerMean w q (fun i ↦ (A i) ^ p) ≤
          (eigMax (weightedPowerMean w q A) ^ (p - 1) * kantorovichConst 3 1 p *
            kantorovichConst
              ((3 : ℝ) ^ q / eigMin (weightedPowerMean w q A) ^ q)
              ((1 : ℝ) ^ q / eigMax (weightedPowerMean w q A) ^ q) p ^ (1 / q)) •
            weightedPowerMean w q A) := by
  let A0 : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 3]
  let A1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 2]]
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![A0, A1]
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hAm : ∀ i, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A i := fun i ↦ by
    fin_cases i
    · exact Matrix.le_iff.mpr <| (show A0 - (1 : ℝ) • 1 = diagonal ![(0 : ℂ), 2] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A0]; norm_num) ▸
        PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.le_iff.mpr <| (show A1 - (1 : ℝ) • 1 =
          Matrix.vecMulVec ![(1 : ℂ), -Complex.I] (star ![(1 : ℂ), -Complex.I]) by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A1, Matrix.vecMulVec_apply] <;> norm_num) ▸
        Matrix.posSemidef_vecMulVec_self_star _
  have hAU : ∀ i, A i ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun i ↦ by
    fin_cases i
    · exact Matrix.le_iff.mpr <| (show (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A0 =
          diagonal ![(2 : ℂ), 0] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A0, Complex.real_smul]; norm_num) ▸
        PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.le_iff.mpr <| (show (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A1 =
          Matrix.vecMulVec ![(1 : ℂ), Complex.I] (star ![(1 : ℂ), Complex.I]) by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [A1, Matrix.vecMulVec_apply, Complex.real_smul] <;> norm_num) ▸
        Matrix.posSemidef_vecMulVec_self_star _
  have hA : ∀ i, (A i).PosDef := fun i ↦ Matrix.posDef_of_smul_one_le zero_lt_one (hAm i)
  have hne : A 0 * A 1 ≠ A 1 * A 0 := fun heq ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) heq
    simp [A, A0, A1, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hw : IsProbabilityWeights w := isProbabilityWeights_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [w], by simp [w, Fin.sum_univ_two]; norm_num⟩
  exact ⟨A, w, hw, hA, hne, hAm, hAU,
    fun hq0 hq1 hp ↦ eigMin_rpow_sub_one_smul_weightedPowerMean_le hw hq0 hq1 hp hA,
    fun hp ↦ eigMin_rpow_sub_one_smul_karcherMean_le hw hp hA,
    fun hq hp ↦ weightedPowerMean_div_bounds hw hq hp hA,
    fun hq hp ↦ weightedPowerMean_rpow_le_kantorovich_eigMax hw hq zero_lt_one hp hA hAm hAU⟩
end NonCommWitness

end Papers.arxiv_2308_06478
