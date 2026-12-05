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
See Papers/arxiv_2308_06478/README.md.
-/

public import Papers.arxiv_2308_06478.BivariateMeans

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Multivariate Kubo–Ando Operator Means, Deformed Means, and Examples 1–3

Section 3.1 (multivariate Kubo–Ando axioms, Lemmas 1–2, Theorem 1) and Section 3.2 (Examples 1–3:
adjoint, weighted arithmetic, and weighted harmonic multivariate means) of Shih-Yu Chang,
*Tail bounds for Multivariate Random Tensor Means* (`arXiv:2308.06478v1`).

## Main declarations

- `IsMultivarKuboAndoMean`, `IsMultivarKuboAndoMean.smul_eq`, `IsMultivarKuboAndoMean.idempotent`,
  `IsMultivarKuboAndoMean.continuousOn_posDef`, `IsMultivarKuboAndoMean.measurable_ite`,
  `IsMultivarKuboAndoMean.eigMin_le_and_le_eigMax`,
  `IsMultivarKuboAndoMean.tendstoInRTT_of_ae_monotone`,
  `IsMultivarKuboAndoMean.thompsonMetric_le_sup`,
  `IsMultivarKuboAndoMean.ae_thompsonMetric_le_sup`.
- `thompsonMetric_kuboAndoMean_lt`, `ae_thompsonMetric_kuboAndoMean_lt`,
  `not_thompsonMetric_kuboAndoMean_const_one_lt_fin_two`.
- `existsUnique_posDef_deformedMean_eq`, `deformedMean`, `deformedMean_posDef`, `deformedMean_eq`,
  `eq_deformedMean_of_posDef_eq`, `le_deformedMean_of_le`, `deformedMean_le_of_ge`,
  `isMultivarKuboAndoMean_deformedMean`, `measurable_deformedMean_ite`,
  `not_unique_deformedMean_eq_const_one_fin_two`.
- `adjointMean`, `isMultivarKuboAndoMean_adjointMean`, `adjointMean_deformedMean`,
  `IsProbabilityWeights`, `weightedArithMean`, `isMultivarKuboAndoMean_weightedArithMean`,
  `measurable_weightedArithMean`, `weightedHarmMean`, `weightedHarmMean_eq_adjointMean`,
  `isMultivarKuboAndoMean_weightedHarmMean`, `measurable_weightedHarmMean`.

## Source correspondence

- `\label{list:Kubo-Ando axioms mul Arg}`, `\label{eq:congruence inv}`:
  `IsMultivarKuboAndoMean`, `IsMultivarKuboAndoMean.smul_eq`, `IsMultivarKuboAndoMean.idempotent`,
  `IsMultivarKuboAndoMean.continuousOn_posDef`, `IsMultivarKuboAndoMean.measurable_ite`,
  `IsMultivarKuboAndoMean.eigMin_le_and_le_eigMax`,
  `IsMultivarKuboAndoMean.tendstoInRTT_of_ae_monotone`.
- `\label{lma:2.2}` (Lemma 1): `IsMultivarKuboAndoMean.thompsonMetric_le_sup`,
  `IsMultivarKuboAndoMean.ae_thompsonMetric_le_sup`.
- `\label{lma:2.3}` (Lemma 2): `thompsonMetric_kuboAndoMean_lt`,
  `ae_thompsonMetric_kuboAndoMean_lt`, `not_thompsonMetric_kuboAndoMean_const_one_lt_fin_two`.
- `\label{thm:2.1}` (Theorem 1): `existsUnique_posDef_deformedMean_eq`, `deformedMean`,
  `deformedMean_posDef`, `deformedMean_eq`, `le_deformedMean_of_le`, `deformedMean_le_of_ge`,
  `isMultivarKuboAndoMean_deformedMean`, `adjointMean_deformedMean`,
  `measurable_deformedMean_ite`, `not_unique_deformedMean_eq_const_one_fin_two`.
- `\label{exp:adjoint}`,
  `\label{exp:weighted harmonic mean}` (Examples 1–3): `adjointMean`,
  `isMultivarKuboAndoMean_adjointMean`, `weightedArithMean`,
  `isMultivarKuboAndoMean_weightedArithMean`, `measurable_weightedArithMean`, `weightedHarmMean`,
  `weightedHarmMean_eq_adjointMean`, `isMultivarKuboAndoMean_weightedHarmMean`,
  `measurable_weightedHarmMean`.

## Formalization Notes

1. In `\label{eq:congruence inv}` (Eq. 6, `arXiv:2308.06478v1`), the right-hand side writes
   $\mathcal{H}$ as a typographical slip for $\mathcal{A}$ in
   $\mathcal{A}^{\mathrm{H}} \star_N \mathcal{X}_i \star_N \mathcal{A}$.
2. In `\label{lma:2.3}` (Lemma 2) and `\label{thm:2.1}` (Theorem 1), the constant representing
   function $g_\sigma \equiv 1$ satisfies the general Kubo–Ando axioms (`X \sigma Y = X`) but gives
   $d_T(X \sigma A, Y \sigma A) = d_T(X, Y)$ and makes every positive definite $X$ a fixed point
   (`not_thompsonMetric_kuboAndoMean_const_one_lt_fin_two`,
   `not_unique_deformedMean_eq_const_one_fin_two`); strict contraction and uniqueness hold
   precisely for non-constant representing functions `IsNonConstantRepFun g`.
-/

public section

noncomputable section

open Finset Filter Matrix MeasureTheory Set TauCeti Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2308_06478

/-! ### Multivariate Kubo–Ando Operator Means and Lemma 1 -/

section MultivarAPI

/-- Multivariate Kubo–Ando axioms (I)–(IV) on `k`-tuples of positive definite matrices
`Fin k → Matrix n n ℂ`: positivity preservation, joint monotonicity, invertible congruence
invariance, monotone continuity along antitone or monotone sequences, and normalization
`M (fun _ ↦ 1) = 1`. -/
def IsMultivarKuboAndoMean {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) : Prop :=
  (∀ A, (∀ i, (A i).PosDef) → (M A).PosDef) ∧
    (∀ A B, (∀ i, (A i).PosDef) → (∀ i, (B i).PosDef) → (∀ i, A i ≤ B i) → M A ≤ M B) ∧
    (∀ A, (∀ i, (A i).PosDef) → ∀ Z : Matrix n n ℂ, IsUnit Z →
      Zᴴ * M A * Z = M (fun i ↦ Zᴴ * A i * Z)) ∧
    (∀ (A_seq : ℕ → Fin k → Matrix n n ℂ) (A : Fin k → Matrix n n ℂ),
      (∀ m i, (A_seq m i).PosDef) → (∀ i, (A i).PosDef) →
      ((∀ i, Antitone (fun m ↦ A_seq m i)) ∨ (∀ i, Monotone (fun m ↦ A_seq m i))) →
      (∀ i, Tendsto (fun m ↦ A_seq m i) atTop (𝓝 (A i))) →
      Tendsto (fun m ↦ M (A_seq m)) atTop (𝓝 (M A))) ∧
    M (fun _ ↦ 1) = 1

lemma isMultivarKuboAndoMean_def {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) :
    IsMultivarKuboAndoMean M = ((∀ A, (∀ i, (A i).PosDef) → (M A).PosDef) ∧
      (∀ A B, (∀ i, (A i).PosDef) → (∀ i, (B i).PosDef) → (∀ i, A i ≤ B i) → M A ≤ M B) ∧
      (∀ A, (∀ i, (A i).PosDef) → ∀ Z : Matrix n n ℂ, IsUnit Z →
        Zᴴ * M A * Z = M (fun i ↦ Zᴴ * A i * Z)) ∧
      (∀ (A_seq : ℕ → Fin k → Matrix n n ℂ) (A : Fin k → Matrix n n ℂ),
        (∀ m i, (A_seq m i).PosDef) → (∀ i, (A i).PosDef) →
        ((∀ i, Antitone (fun m ↦ A_seq m i)) ∨ (∀ i, Monotone (fun m ↦ A_seq m i))) →
        (∀ i, Tendsto (fun m ↦ A_seq m i) atTop (𝓝 (A i))) →
        Tendsto (fun m ↦ M (A_seq m)) atTop (𝓝 (M A))) ∧
      M (fun _ ↦ 1) = 1) := by rfl

@[grind =] theorem isMultivarKuboAndoMean_iff {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} :
    IsMultivarKuboAndoMean M ↔ (∀ A, (∀ i, (A i).PosDef) → (M A).PosDef) ∧
      (∀ A B, (∀ i, (A i).PosDef) → (∀ i, (B i).PosDef) → (∀ i, A i ≤ B i) → M A ≤ M B) ∧
      (∀ A, (∀ i, (A i).PosDef) → ∀ Z : Matrix n n ℂ, IsUnit Z →
        Zᴴ * M A * Z = M (fun i ↦ Zᴴ * A i * Z)) ∧
      (∀ (A_seq : ℕ → Fin k → Matrix n n ℂ) (A : Fin k → Matrix n n ℂ),
        (∀ m i, (A_seq m i).PosDef) → (∀ i, (A i).PosDef) →
        ((∀ i, Antitone (fun m ↦ A_seq m i)) ∨ (∀ i, Monotone (fun m ↦ A_seq m i))) →
        (∀ i, Tendsto (fun m ↦ A_seq m i) atTop (𝓝 (A i))) →
        Tendsto (fun m ↦ M (A_seq m)) atTop (𝓝 (M A))) ∧
      M (fun _ ↦ 1) = 1 := Iff.rfl

private lemma conjTranspose_real_smul' {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    (r • M)ᴴ = r • Mᴴ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r M, conjTranspose_smul, RCLike.star_def,
    RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- Positivity preservation of a multivariate Kubo–Ando mean. -/
theorem IsMultivarKuboAndoMean.posDef {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    (M A).PosDef := hM.1 A hA

/-- Joint Loewner monotonicity of a multivariate Kubo–Ando mean. -/
theorem IsMultivarKuboAndoMean.mono {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {A B : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    (hB : ∀ i, (B i).PosDef) (hAB : ∀ i, A i ≤ B i) : M A ≤ M B := hM.2.1 A B hA hB hAB

/-- Invertible congruence invariance `Zᴴ * M A * Z = M (fun i ↦ Zᴴ * A i * Z)`. -/
theorem IsMultivarKuboAndoMean.conj_isUnit {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {Z : Matrix n n ℂ} (hZ : IsUnit Z) : Zᴴ * M A * Z = M (fun i ↦ Zᴴ * A i * Z) :=
  hM.2.2.1 A hA Z hZ

/-- Monotone continuity along antitone or monotone positive-definite sequences. -/
theorem IsMultivarKuboAndoMean.tendsto_monotone {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {A_seq : ℕ → Fin k → Matrix n n ℂ}
    {A : Fin k → Matrix n n ℂ} (hseq : ∀ m i, (A_seq m i).PosDef) (hA : ∀ i, (A i).PosDef)
    (hmono : (∀ i, Antitone (fun m ↦ A_seq m i)) ∨ (∀ i, Monotone (fun m ↦ A_seq m i)))
    (htend : ∀ i, Tendsto (fun m ↦ A_seq m i) atTop (𝓝 (A i))) :
    Tendsto (fun m ↦ M (A_seq m)) atTop (𝓝 (M A)) := hM.2.2.2.1 A_seq A hseq hA hmono htend

/-- Normalization `M (fun _ ↦ 1) = 1`. -/
theorem IsMultivarKuboAndoMean.map_one {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) : M (fun _ ↦ 1) = 1 := hM.2.2.2.2

/-- Positive scalar homogeneity `M (fun i ↦ c • A i) = c • M A` for `0 < c`. -/
theorem IsMultivarKuboAndoMean.smul_eq {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {A : Fin k → Matrix n n ℂ}
    (hA : ∀ i, (A i).PosDef) {c : ℝ} (hc : 0 < c) : M (fun i ↦ c • A i) = c • M A := by
  let Z : Matrix n n ℂ := Real.sqrt c • 1
  have hZ : Z.PosDef := PosDef.one.smul (Real.sqrt_pos.mpr hc)
  have hconj : ∀ X : Matrix n n ℂ, Zᴴ * X * Z = c • X := fun X ↦ by
    rw [conjTranspose_real_smul', conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hc.le]
  have h := (hM.conj_isUnit hA hZ.isUnit).symm
  simpa only [hconj] using h

/-- Diagonal idempotence `M (fun _ ↦ X) = X` for positive definite `X`. -/
theorem IsMultivarKuboAndoMean.idempotent {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {X : Matrix n n ℂ} (hX : X.PosDef) : M (fun _ ↦ X) = X := by
  let Z : Matrix n n ℂ := CFC.sqrt X
  have hZ : Z.PosDef := by dsimp only [Z]; rw [CFC.sqrt_eq_rpow]; exact hX.rpow_posDef (1 / 2)
  have h := hM.conj_isUnit (fun _ ↦ PosDef.one) hZ.isUnit
  have hZXZ : Zᴴ * 1 * Z = X := by
    rw [hZ.isHermitian.eq, Matrix.mul_one]
    exact CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  simpa only [hM.map_one, hZXZ] using h.symm

/-- Every multivariate Kubo–Ando mean is jointly continuous on the positive-definite cone
`{A | ∀ i, (A i).PosDef}`. -/
theorem IsMultivarKuboAndoMean.continuousOn_posDef {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) :
    ContinuousOn M {A : Fin k → Matrix n n ℂ | ∀ i, (A i).PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  rcases isEmpty_or_nonempty n with hE | hNE
  · exact (continuousOn_const (c := (0 : Matrix n n ℂ))).congr fun A _ ↦ Subsingleton.elim _ _
  intro A hA
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hMA : (M A).PosDef := hM.posDef hA
  set μ : ℝ := eigMax (M A)
  have hμ : 0 < μ := eigMax_pos hMA
  set δ : ℝ := min (1 / 2) (ε / (2 * μ))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hμ))
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδμ_lt : δ * μ < ε := by
    calc δ * μ ≤ (ε / (2 * μ)) * μ := mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le
      _ = ε / 2 := by field_simp [hμ.ne']
      _ < ε := half_lt_self hε
  have hnhds : {B : Fin k → Matrix n n ℂ | ∀ i, ‖B i - A i‖ < δ * eigMin (A i)} ∈ 𝓝 A := by
    have heq : {B : Fin k → Matrix n n ℂ | ∀ i, ‖B i - A i‖ < δ * eigMin (A i)} =
        ⋂ i : Fin k, (fun B : Fin k → Matrix n n ℂ ↦ B i) ⁻¹'
          Metric.ball (A i) (δ * eigMin (A i)) := by
      ext B; simp [Metric.mem_ball, dist_eq_norm]
    rw [heq]
    exact Filter.iInter_mem.mpr fun i ↦ (continuous_apply i).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (A i) (mul_pos hδ_pos (eigMin_pos (hA i))))
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with B hB_ball hB
  have hlo : ∀ i, (1 - δ) • A i ≤ B i := fun i ↦ by
    have hH : (B i - A i).IsHermitian := (hB i).isHermitian.sub (hA i).isHermitian
    have hneg_le : (-(δ * eigMin (A i))) • (1 : Matrix n n ℂ) ≤ B i - A i := by
      refine (le_eigMin_iff hH _).mp ?_
      obtain ⟨j, hj⟩ := exists_eigenvalues_eq_eigMin hH
      have hnorm : |hH.eigenvalues j| ≤ ‖B i - A i‖ := by
        rw [hH.l2_opNorm_eq_norm_eigenvalues]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j
      linarith [(abs_le.mp hnorm).1, hB_ball i]
    have h1 : (-(δ • A i)) ≤ (-(δ * eigMin (A i))) • (1 : Matrix n n ℂ) := by
      rw [neg_smul, neg_le_neg_iff, mul_smul]
      exact Matrix.le_iff.mpr <| by
        rw [← smul_sub]
        exact (Matrix.le_iff.mp (eigMin_smul_one_le (hA i).isHermitian)).smul hδ_pos.le
    have h2 : (-(δ • A i)) ≤ B i - A i := h1.trans hneg_le
    rw [Matrix.le_iff] at h2 ⊢
    convert h2 using 1; rw [sub_smul, one_smul]; abel
  have hhi : ∀ i, B i ≤ (1 + δ) • A i := fun i ↦ by
    have hH : (B i - A i).IsHermitian := (hB i).isHermitian.sub (hA i).isHermitian
    have hle : B i - A i ≤ (δ * eigMin (A i)) • (1 : Matrix n n ℂ) := by
      refine (eigMax_le_iff hH _).mp ?_
      obtain ⟨j, hj⟩ := exists_eigenvalues_eq_eigMax hH
      have hnorm : |hH.eigenvalues j| ≤ ‖B i - A i‖ := by
        rw [hH.l2_opNorm_eq_norm_eigenvalues]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j
      linarith [(abs_le.mp hnorm).2, hB_ball i]
    have h1 : (δ * eigMin (A i)) • (1 : Matrix n n ℂ) ≤ δ • A i := by
      rw [mul_smul]
      exact Matrix.le_iff.mpr <| by
        rw [← smul_sub]
        exact (Matrix.le_iff.mp (eigMin_smul_one_le (hA i).isHermitian)).smul hδ_pos.le
    have h2 : B i - A i ≤ δ • A i := hle.trans h1
    rw [Matrix.le_iff] at h2 ⊢
    convert h2 using 1; rw [add_smul, one_smul]; abel
  have hM_lo : (1 - δ) • M A ≤ M B := by
    rw [← hM.smul_eq hA (sub_pos.mpr hδ_lt_one)]
    exact hM.mono (fun i ↦ (hA i).smul (sub_pos.mpr hδ_lt_one)) hB hlo
  have hM_hi : M B ≤ (1 + δ) • M A := by
    rw [← hM.smul_eq hA (by linarith)]
    exact hM.mono hB (fun i ↦ (hA i).smul (by linarith)) hhi
  have hdiff_H : (M B - M A).IsHermitian := (hM.posDef hB).isHermitian.sub hMA.isHermitian
  have hMA_le : δ • M A ≤ (δ * μ) • (1 : Matrix n n ℂ) := by
    rw [mul_smul]
    exact Matrix.le_iff.mpr <| by
      rw [← smul_sub]
      exact (Matrix.le_iff.mp (le_eigMax_smul_one hMA.isHermitian)).smul hδ_pos.le
  have hdiff_hi : M B - M A ≤ (δ * μ) • (1 : Matrix n n ℂ) :=
    (Matrix.le_iff.mpr <| by
      have h := Matrix.le_iff.mp hM_hi
      convert h using 1; rw [add_smul, one_smul]; abel).trans hMA_le
  have hdiff_lo : (-(δ * μ)) • (1 : Matrix n n ℂ) ≤ M B - M A := by
    have h1 : (-(δ * μ)) • (1 : Matrix n n ℂ) ≤ -(δ • M A) := by
      rw [neg_smul, neg_le_neg_iff]; exact hMA_le
    refine h1.trans (Matrix.le_iff.mpr ?_)
    have h := Matrix.le_iff.mp hM_lo; convert h using 1; rw [sub_smul, one_smul]; abel
  have hnorm_le : ‖M B - M A‖ ≤ δ * μ := by
    rw [hdiff_H.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hδ_pos.le hμ.le)).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨((le_eigMin_iff hdiff_H _).mpr hdiff_lo).trans (eigMin_le_eigenvalues hdiff_H j),
      (le_eigMax_eigenvalues hdiff_H j).trans ((eigMax_le_iff hdiff_H _).mpr hdiff_hi)⟩
  rw [dist_eq_norm]
  exact hnorm_le.trans_lt hδμ_lt

/-- Borel measurability of the positive-definite-guarded multivariate Kubo–Ando mean `M`. -/
theorem IsMultivarKuboAndoMean.measurable_ite {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) :
    Measurable (fun A : Fin k → Matrix n n ℂ ↦
      @ite _ (∀ i, (A i).PosDef) (Classical.propDecidable _) (M A) 1) := by
  classical
  have hpd_set : MeasurableSet {A : Fin k → Matrix n n ℂ | ∀ i, (A i).PosDef} := by
    have heq : {A : Fin k → Matrix n n ℂ | ∀ i, (A i).PosDef} =
        ⋂ i : Fin k, (fun A : Fin k → Matrix n n ℂ ↦ A i) ⁻¹' {B | B.PosDef} := by
      ext A; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_posDef.preimage (measurable_pi_apply i)
  convert hM.continuousOn_posDef.measurable_piecewise
    (continuousOn_const (c := (1 : Matrix n n ℂ))) hpd_set using 1
  ext1 A; simp [Set.piecewise]

/-- RTT monotone continuity lift for `IsMultivarKuboAndoMean`: if random PD sequences
`A_seq m i` converge a.e. monotonically to `A i` and `M (A_seq m)` is dominated in `uiNorm ρ` by
an integrable bound, then `M (A_seq m)` converges to `M A` in RTT. -/
theorem IsMultivarKuboAndoMean.tendstoInRTT_of_ae_monotone {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {A_seq : ℕ → Fin k → Ω → Matrix n n ℂ} {A : Fin k → Ω → Matrix n n ℂ} {bound : Ω → ℝ}
    (hM_meas : ∀ m, AEMeasurable (fun ω ↦ M (fun i ↦ A_seq m i ω)) μ)
    (hbound_int : Integrable bound μ)
    (hM_bound : ∀ m, ∀ᵐ ω ∂μ, uiNorm ρ (M (fun i ↦ A_seq m i ω)) ≤ bound ω)
    (hseq : ∀ᵐ ω ∂μ, ∀ m i, (A_seq m i ω).PosDef) (hA : ∀ᵐ ω ∂μ, ∀ i, (A i ω).PosDef)
    (hmono : ∀ᵐ ω ∂μ, (∀ i, Antitone (fun m ↦ A_seq m i ω)) ∨
      (∀ i, Monotone (fun m ↦ A_seq m i ω)))
    (htend : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun m ↦ A_seq m i ω) atTop (𝓝 (A i ω))) :
    TendstoInRTT ρ μ (fun m ω ↦ M (fun i ↦ A_seq m i ω)) (fun ω ↦ M (fun i ↦ A i ω)) := by
  refine tendstoInRTT_of_ae_tendsto_of_le_bound ρ hM_meas hbound_int hM_bound ?_
  filter_upwards [hseq, hA, hmono, htend] with ω hseqω hAω hmonoω htendω
  exact hM.tendsto_monotone hseqω hAω hmonoω htendω

variable [NeZero k]

/-- Spectral enclosure `(inf_i λ_min(A i)) • 1 ≤ M A ≤ (sup_i λ_max(A i)) • 1` on `[Nonempty n]`.
-/
theorem IsMultivarKuboAndoMean.eigMin_le_and_le_eigMax [Nonempty n]
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))) • 1 ≤ M A ∧
      M A ≤ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ eigMax (A i))) • 1 := by
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))
  set U := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ eigMax (A i))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))
  have hm_pos : 0 < m := by change 0 < Finset.univ.inf' _ _; rw [hi₀]; exact eigMin_pos (hA i₀)
  have hU_pos : 0 < U := (eigMax_pos (hA ⟨0, NeZero.pos k⟩)).trans_le
    (Finset.le_sup' (f := fun i ↦ eigMax (A i)) (Finset.mem_univ _))
  refine ⟨?_, ?_⟩
  · calc m • (1 : Matrix n n ℂ) = M (fun _ ↦ m • 1) := (hM.idempotent (PosDef.one.smul hm_pos)).symm
      _ ≤ M A := hM.mono (fun _ ↦ PosDef.one.smul hm_pos) hA fun i ↦
          (le_eigMin_iff (hA i).isHermitian m).mp
            (Finset.inf'_le (f := fun j ↦ eigMin (A j)) (Finset.mem_univ i))
  · calc M A ≤ M (fun _ ↦ U • 1) := hM.mono hA (fun _ ↦ PosDef.one.smul hU_pos) fun i ↦
          (eigMax_le_iff (hA i).isHermitian U).mp
            (Finset.le_sup' (f := fun j ↦ eigMax (A j)) (Finset.mem_univ i))
      _ = U • 1 := hM.idempotent (PosDef.one.smul hU_pos)

/-- **Lemma 1**: Every multivariate Kubo–Ando mean is 1-Lipschitz in the
Thompson metric: `d_T(M X, M Y) ≤ max_i d_T(X i, Y i)`. -/
theorem IsMultivarKuboAndoMean.thompsonMetric_le_sup [Nonempty n]
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {X Y : Fin k → Matrix n n ℂ} (hX : ∀ i, (X i).PosDef) (hY : ∀ i, (Y i).PosDef) :
    thompsonMetric (M X) (M Y) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ thompsonMetric (X i) (Y i)) := by
  set κ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ thompsonMetric (X i) (Y i))
  have hle : ∀ i, Real.exp (-κ) • X i ≤ Y i ∧ Y i ≤ Real.exp κ • X i := fun i ↦
    (thompsonMetric_le_iff (hX i) (hY i)).mp
      (Finset.le_sup' (f := fun j ↦ thompsonMetric (X j) (Y j)) (Finset.mem_univ i))
  rw [thompsonMetric_le_iff (hM.posDef hX) (hM.posDef hY)]
  refine ⟨?_, ?_⟩
  · calc Real.exp (-κ) • M X = M (fun i ↦ Real.exp (-κ) • X i) :=
          (hM.smul_eq hX (Real.exp_pos (-κ))).symm
      _ ≤ M Y := hM.mono (fun i ↦ (hX i).smul (Real.exp_pos (-κ))) hY (fun i ↦ (hle i).1)
  · calc M Y ≤ M (fun i ↦ Real.exp κ • X i) :=
          hM.mono hY (fun i ↦ (hX i).smul (Real.exp_pos κ)) (fun i ↦ (hle i).2)
      _ = Real.exp κ • M X := hM.smul_eq hX (Real.exp_pos κ)

/-- Almost-everywhere random-tensor version of Lemma 1. -/
theorem IsMultivarKuboAndoMean.ae_thompsonMetric_le_sup [Nonempty n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {X Y : Fin k → Ω → Matrix n n ℂ}
    (hX : ∀ᵐ ω ∂μ, ∀ i, (X i ω).PosDef) (hY : ∀ᵐ ω ∂μ, ∀ i, (Y i ω).PosDef) :
    ∀ᵐ ω ∂μ, thompsonMetric (M (fun i ↦ X i ω)) (M (fun i ↦ Y i ω)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ thompsonMetric (X i ω) (Y i ω)) := by
  filter_upwards [hX, hY] with ω hXω hYω
  exact hM.thompsonMetric_le_sup hXω hYω

end MultivarAPI

/-! ### Lemma 2: Strict Contraction of Non-Constant Bivariate Means -/

section Lemma2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lemma 2**: For a non-constant Kubo–Ando representing function `g` and
positive definite `X, Y, A` with `X ≠ Y`, `d_T(X σ_g A, Y σ_g A) < d_T(X, Y)`. -/
theorem thompsonMetric_kuboAndoMean_lt [Nonempty n] {g : ℝ → ℝ}
    (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {X Y A : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) (hA : A.PosDef) (hXY : X ≠ Y) :
    thompsonMetric (kuboAndoMean g X A) (kuboAndoMean g Y A) < thompsonMetric X Y := by
  set κ : ℝ := thompsonMetric X Y
  have hκ_pos : 0 < κ := (thompsonMetric_pos_iff hX hY).mpr hXY
  have hexp_lt1 : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1_lt_exp : 1 < Real.exp κ := Real.one_lt_exp_iff.mpr hκ_pos
  obtain ⟨hXY1, hXY2⟩ := (thompsonMetric_le_iff hX hY).mp (le_refl κ)
  rw [thompsonMetric_lt_iff (kuboAndoMean_posDef hg hX hA) (kuboAndoMean_posDef hg hY hA)]
  have hA1 : (A - Real.exp (-κ) • A).PosDef := by
    rw [show A - Real.exp (-κ) • A = (1 - Real.exp (-κ)) • A by rw [sub_smul, one_smul]]
    exact hA.smul (sub_pos.mpr hexp_lt1)
  have hA2 : (Real.exp κ • A - A).PosDef := by
    rw [show Real.exp κ • A - A = (Real.exp κ - 1) • A by rw [sub_smul, one_smul]]
    exact hA.smul (sub_pos.mpr h1_lt_exp)
  refine ⟨?_, ?_⟩
  · have hleft : Real.exp (-κ) • kuboAndoMean g X A ≤
        kuboAndoMean g Y (Real.exp (-κ) • A) := by
      rw [← kuboAndoMean_smul g hX hA (Real.exp_pos (-κ))]
      exact kuboAndoMean_mono hg (hX.smul (Real.exp_pos (-κ))) hY
        (hA.smul (Real.exp_pos (-κ))) (hA.smul (Real.exp_pos (-κ))) hXY1 (le_refl _)
    have hdiff := posDef_kuboAndoMean_sub_right hg hg_nc hY (hA.smul (Real.exp_pos (-κ))) hA hA1
    rw [show kuboAndoMean g Y A - Real.exp (-κ) • kuboAndoMean g X A =
      (kuboAndoMean g Y A - kuboAndoMean g Y (Real.exp (-κ) • A)) +
      (kuboAndoMean g Y (Real.exp (-κ) • A) - Real.exp (-κ) • kuboAndoMean g X A) by abel]
    exact hdiff.add_posSemidef (Matrix.le_iff.mp hleft)
  · have hright : kuboAndoMean g Y (Real.exp κ • A) ≤ Real.exp κ • kuboAndoMean g X A := by
      rw [← kuboAndoMean_smul g hX hA (Real.exp_pos κ)]
      exact kuboAndoMean_mono hg hY (hX.smul (Real.exp_pos κ))
        (hA.smul (Real.exp_pos κ)) (hA.smul (Real.exp_pos κ)) hXY2 (le_refl _)
    have hdiff := posDef_kuboAndoMean_sub_right hg hg_nc hY hA (hA.smul (Real.exp_pos κ)) hA2
    rw [show Real.exp κ • kuboAndoMean g X A - kuboAndoMean g Y A =
      (kuboAndoMean g Y (Real.exp κ • A) - kuboAndoMean g Y A) +
      (Real.exp κ • kuboAndoMean g X A - kuboAndoMean g Y (Real.exp κ • A)) by abel]
    exact hdiff.add_posSemidef (Matrix.le_iff.mp hright)

/-- Almost-everywhere random-tensor version of Lemma 2. -/
theorem ae_thompsonMetric_kuboAndoMean_lt [Nonempty n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {X Y A : Ω → Matrix n n ℂ} (hX : ∀ᵐ ω ∂μ, (X ω).PosDef) (hY : ∀ᵐ ω ∂μ, (Y ω).PosDef)
    (hA : ∀ᵐ ω ∂μ, (A ω).PosDef) (hXY : ∀ᵐ ω ∂μ, X ω ≠ Y ω) :
    ∀ᵐ ω ∂μ, thompsonMetric (kuboAndoMean g (X ω) (A ω)) (kuboAndoMean g (Y ω) (A ω)) <
      thompsonMetric (X ω) (Y ω) := by
  filter_upwards [hX, hY, hA, hXY] with ω hXω hYω hAω hXYω
  exact thompsonMetric_kuboAndoMean_lt hg hg_nc hXω hYω hAω hXYω

private lemma isKuboAndoRepFun_const_one : IsKuboAndoRepFun (fun _ ↦ 1) := by
  rw [isKuboAndoRepFun_iff]
  refine ⟨fun _ _ ↦ zero_le_one, continuousOn_const, rfl, fun d P Q hP hQ _ ↦ ?_⟩
  rw [cfc_const (1 : ℝ) P hP.isHermitian.isSelfAdjoint,
    cfc_const (1 : ℝ) Q hQ.isHermitian.isSelfAdjoint]

private lemma kuboAndoMean_const_one_self {P : Matrix n n ℂ} (hP : P.PosDef) :
    kuboAndoMean (fun _ ↦ 1) P 1 = P := by
  have hS : (CFC.sqrt P⁻¹ * (1 : Matrix n n ℂ) * CFC.sqrt P⁻¹).IsHermitian := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self P⁻¹ hP.inv.posSemidef.nonneg]
    exact hP.inv.isHermitian
  rw [kuboAndoMean_def, cfc_const (1 : ℝ) _ hS.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one, one_smul, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]

/-- **Sharp `2 × 2` counterexample to Lemma 2 for `g ≡ 1`**: `fun _ ↦ 1` satisfies
`IsKuboAndoRepFun`, yet for `X = Real.exp 1 • 1`, `Y = 1`, `A = 1`,
`d_T(X σ_1 A, Y σ_1 A) = d_T(X, Y) = 1`. -/
theorem not_thompsonMetric_kuboAndoMean_const_one_lt_fin_two :
    let g : ℝ → ℝ := fun _ ↦ 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := Real.exp 1 • 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    IsKuboAndoRepFun g ∧ X.PosDef ∧ Y.PosDef ∧ A.PosDef ∧ X ≠ Y ∧
      thompsonMetric (kuboAndoMean g X A) (kuboAndoMean g Y A) = thompsonMetric X Y ∧
      ¬ (thompsonMetric (kuboAndoMean g X A) (kuboAndoMean g Y A) < thompsonMetric X Y) := by
  intro g X Y A
  have hX : X.PosDef := PosDef.one.smul (Real.exp_pos 1)
  have hY : Y.PosDef := PosDef.one
  have hne : X ≠ Y := fun h ↦ by
    have heig := congrArg eigMax h
    rw [eigMax_smul_of_nonneg isHermitian_one (Real.exp_pos 1).le, eigMax_one, mul_one] at heig
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have heq : thompsonMetric (kuboAndoMean g X A) (kuboAndoMean g Y A) = thompsonMetric X Y := by
    change thompsonMetric (kuboAndoMean (fun _ ↦ 1) X 1) (kuboAndoMean (fun _ ↦ 1) Y 1) = _
    rw [kuboAndoMean_const_one_self hX, kuboAndoMean_const_one_self hY]
  exact ⟨isKuboAndoRepFun_const_one, hX, hY, PosDef.one, hne, heq, heq ▸ lt_irrefl _⟩

end Lemma2

/-! ### Monotone-Bounded Loewner Convergence and Theorem 1 -/

section LoewnerMonotoneConvergence

private lemma herm_eq_of_dotProduct_eq {n : Type*} [Fintype n] {H₁ H₂ : Matrix n n ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hquad : ∀ x : n → ℂ, RCLike.re (star x ⬝ᵥ H₁ *ᵥ x) = RCLike.re (star x ⬝ᵥ H₂ *ᵥ x)) :
    H₁ = H₂ := by
  let D : Matrix n n ℂ := H₁ - H₂
  have hD : D.IsHermitian := hH₁.sub hH₂
  have hD0 : ∀ x : n → ℂ, star x ⬝ᵥ D *ᵥ x = 0 := fun x ↦ by
    apply RCLike.ext
    · simpa [D, Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_eq_zero] using hquad x
    · simpa using hD.im_star_dotProduct_mulVec_self x
  have hD_le : 0 ≤ D := Matrix.le_iff.mpr (by
    simpa [sub_zero] using PosSemidef.of_dotProduct_mulVec_nonneg hD
      fun x ↦ RCLike.nonneg_iff.mpr ⟨by rw [hD0 x, map_zero], by rw [hD0 x, map_zero]⟩)
  have hD_ge : D ≤ 0 := Matrix.le_iff.mpr (by
    simpa [zero_sub] using PosSemidef.of_dotProduct_mulVec_nonneg hD.neg
      fun x ↦ RCLike.nonneg_iff.mpr ⟨by rw [Matrix.neg_mulVec, dotProduct_neg, hD0 x, neg_zero,
        map_zero], by rw [Matrix.neg_mulVec, dotProduct_neg, hD0 x, neg_zero, map_zero]⟩)
  exact sub_eq_zero.mp (le_antisymm hD_ge hD_le)

variable {n : Type*} [Finite n]

private lemma tendsto_of_antitone_loewner {Y : ℕ → Matrix n n ℂ} {B : Matrix n n ℂ}
    (hY_herm : ∀ m, (Y m).IsHermitian) (hanti : Antitone Y) (hbdd : ∀ m, B ≤ Y m) :
    ∃ Y₀ : Matrix n n ℂ, Y₀.IsHermitian ∧ Tendsto Y atTop (𝓝 Y₀) ∧ ∀ m, B ≤ Y₀ ∧ Y₀ ≤ Y m := by
  cases nonempty_fintype n
  have hcomp : IsCompact (Set.Icc B (Y 0)) := isCompact_Icc
  have hY_mem : ∀ m, Y m ∈ Set.Icc B (Y 0) := fun m ↦ ⟨hbdd m, hanti (Nat.zero_le m)⟩
  obtain ⟨Y₀, hY₀_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq (fun m ↦ hY_mem m)
  have hY₀_herm : Y₀.IsHermitian := by
    have hsub := (Matrix.le_iff.mp hY₀_mem.2).isHermitian
    simpa using (hY_herm 0).sub hsub
  have hlim_quad : ∀ x : n → ℂ,
      Tendsto (fun m ↦ RCLike.re (star x ⬝ᵥ Y m *ᵥ x)) atTop
        (𝓝 (RCLike.re (star x ⬝ᵥ Y₀ *ᵥ x))) := fun x ↦ by
    have hcont : Continuous (fun A : Matrix n n ℂ ↦ RCLike.re (star x ⬝ᵥ A *ᵥ x)) := by fun_prop
    have hanti_x : Antitone (fun m ↦ RCLike.re (star x ⬝ᵥ Y m *ᵥ x)) := fun i j hij ↦ by
      have h0 := (Matrix.le_iff.mp (hanti hij)).re_dotProduct_nonneg x
      simpa [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] using h0
    have hbdd_x : BddBelow (Set.range (fun m ↦ RCLike.re (star x ⬝ᵥ Y m *ᵥ x))) := by
      refine ⟨RCLike.re (star x ⬝ᵥ B *ᵥ x), ?_⟩
      rintro _ ⟨m, rfl⟩
      have h0 := (Matrix.le_iff.mp (hbdd m)).re_dotProduct_nonneg x
      simpa [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] using h0
    have hsub_lim := (hcont.tendsto Y₀).comp hφ_lim
    have hinf_lim := tendsto_atTop_ciInf hanti_x hbdd_x
    have heq_lim := tendsto_nhds_unique hsub_lim (hinf_lim.comp hφ_mono.tendsto_atTop)
    exact heq_lim ▸ hinf_lim
  have hY_lim : Tendsto Y atTop (𝓝 Y₀) := by
    refine tendsto_of_subseq_tendsto fun ψ hψ_lim ↦ ?_
    obtain ⟨L, hL_mem, χ, hχ_mono, hχ_lim⟩ := hcomp.tendsto_subseq (fun k ↦ hY_mem (ψ k))
    have hL_herm : L.IsHermitian := by
      have hsub := (Matrix.le_iff.mp hL_mem.2).isHermitian
      simpa using (hY_herm 0).sub hsub
    have hL_eq : L = Y₀ := herm_eq_of_dotProduct_eq hL_herm hY₀_herm fun x ↦ by
      have hcont : Continuous (fun A : Matrix n n ℂ ↦ RCLike.re (star x ⬝ᵥ A *ᵥ x)) := by fun_prop
      exact tendsto_nhds_unique ((hcont.tendsto L).comp hχ_lim)
        ((hlim_quad x).comp (hψ_lim.comp hχ_mono.tendsto_atTop))
    exact ⟨χ, hL_eq ▸ hχ_lim⟩
  refine ⟨Y₀, hY₀_herm, hY_lim, fun m ↦ ⟨hY₀_mem.1, ?_⟩⟩
  refine le_of_tendsto hY_lim ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  exact hanti hk

private lemma tendsto_of_monotone_loewner {Y : ℕ → Matrix n n ℂ} {B : Matrix n n ℂ}
    (hY_herm : ∀ m, (Y m).IsHermitian) (hmono : Monotone Y) (hbdd : ∀ m, Y m ≤ B) :
    ∃ Y₀ : Matrix n n ℂ, Y₀.IsHermitian ∧ Tendsto Y atTop (𝓝 Y₀) ∧ ∀ m, Y m ≤ Y₀ ∧ Y₀ ≤ B := by
  have hanti : Antitone (fun m ↦ -Y m) := fun _ _ hij ↦ neg_le_neg (hmono hij)
  have hbdd' : ∀ m, -B ≤ -Y m := fun m ↦ neg_le_neg (hbdd m)
  obtain ⟨Z₀, hZ₀_herm, hZ₀_lim, hZ₀_bounds⟩ :=
    tendsto_of_antitone_loewner (fun m ↦ (hY_herm m).neg) hanti hbdd'
  refine ⟨-Z₀, hZ₀_herm.neg, by simpa using hZ₀_lim.neg, fun m ↦ ?_⟩
  exact ⟨le_neg.mp (hZ₀_bounds m).2, neg_le.mp (hZ₀_bounds m).1⟩

end LoewnerMonotoneConvergence

section Theorem1

private noncomputable def deformedIter {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ)
    (g : ℝ → ℝ) (A : Fin k → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  M (fun i ↦ kuboAndoMean g X (A i))

/-- The deformed multivariate operator mean $M_\sigma(A_1, \ldots, A_k)$, defined as the unique
positive definite solution $X = M(X \sigma_g A_1, \ldots, X \sigma_g A_k)$ when such a unique
positive definite solution exists, and `1` otherwise. -/
def deformedMean {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) (g : ℝ → ℝ)
    (A : Fin k → Matrix n n ℂ) : Matrix n n ℂ :=
  @dite _ (∃! X : Matrix n n ℂ, X.PosDef ∧ X = M (fun i ↦ kuboAndoMean g X (A i)))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 1)

lemma deformedMean_def {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) (g : ℝ → ℝ)
    (A : Fin k → Matrix n n ℂ) :
    deformedMean M g A =
      @dite _ (∃! X : Matrix n n ℂ, X.PosDef ∧ X = M (fun i ↦ kuboAndoMean g X (A i)))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 1) := by rfl

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

private lemma deformedIter_posDef {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) {X : Matrix n n ℂ} (hX : X.PosDef) :
    (deformedIter M g A X).PosDef :=
  hM.posDef fun i ↦ kuboAndoMean_posDef hg hX (hA i)

private lemma deformedIter_mono {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X₁ X₂ : Matrix n n ℂ} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hX : X₁ ≤ X₂) :
    deformedIter M g A X₁ ≤ deformedIter M g A X₂ :=
  hM.mono (fun i ↦ kuboAndoMean_posDef hg hX₁ (hA i))
    (fun i ↦ kuboAndoMean_posDef hg hX₂ (hA i))
    fun i ↦ kuboAndoMean_mono hg hX₁ hX₂ (hA i) (hA i) hX (le_refl _)

private lemma deformedIter_iterate_posDef {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) {X : Matrix n n ℂ} (hX : X.PosDef)
    (m : ℕ) : ((deformedIter M g A)^[m] X).PosDef := by
  induction m with
  | zero => simpa using hX
  | succ m ih => rw [Function.iterate_succ_apply']; exact deformedIter_posDef hM hg hA ih

private lemma deformedIter_bounds {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA_lo : ∀ i, a • (1 : Matrix n n ℂ) ≤ A i) (hA_hi : ∀ i, A i ≤ b • (1 : Matrix n n ℂ)) :
    ∀ {X : Matrix n n ℂ}, X.PosDef → a • 1 ≤ X → X ≤ b • 1 →
      a • 1 ≤ deformedIter M g A X ∧ deformedIter M g A X ≤ b • 1 := by
  intro X hX hXa hXb
  have ha1 : (a • (1 : Matrix n n ℂ)).PosDef := PosDef.one.smul ha
  have hb1 : (b • (1 : Matrix n n ℂ)).PosDef := PosDef.one.smul hb
  refine ⟨?_, ?_⟩
  · calc a • (1 : Matrix n n ℂ) = M (fun _ ↦ a • 1) := (hM.idempotent ha1).symm
      _ = deformedIter M g (fun _ ↦ a • 1) (a • 1) := by
          simp only [deformedIter, kuboAndoMean_self hg ha1]
      _ ≤ deformedIter M g A X :=
          hM.mono (fun _ ↦ kuboAndoMean_posDef hg ha1 ha1)
            (fun i ↦ kuboAndoMean_posDef hg hX (hA i))
            fun i ↦ kuboAndoMean_mono hg ha1 hX ha1 (hA i) hXa (hA_lo i)
  · calc deformedIter M g A X ≤ deformedIter M g (fun _ ↦ b • 1) (b • 1) :=
          hM.mono (fun i ↦ kuboAndoMean_posDef hg hX (hA i))
            (fun _ ↦ kuboAndoMean_posDef hg hb1 hb1)
            fun i ↦ kuboAndoMean_mono hg hX hb1 (hA i) hb1 hXb (hA_hi i)
      _ = M (fun _ ↦ b • 1) := by simp only [deformedIter, kuboAndoMean_self hg hb1]
      _ = b • (1 : Matrix n n ℂ) := hM.idempotent hb1

variable [NeZero k]

/-- **Theorem 1 (I)**: For a multivariate Kubo–Ando mean `M`, a non-constant
Kubo–Ando representing function `g`, and positive definite `A₁, ..., A_k`, there is a unique
positive definite solution `X` to `X = M (fun i ↦ kuboAndoMean g X (A i))`. -/
theorem existsUnique_posDef_deformedMean_eq
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    ∃! X : Matrix n n ℂ, X.PosDef ∧ X = M (fun i ↦ kuboAndoMean g X (A i)) := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · refine ⟨1, ⟨PosDef.one, Subsingleton.elim _ _⟩, fun X _ ↦ Subsingleton.elim _ _⟩
  set a : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))
  set b : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ eigMax (A i))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))
  have ha_pos : 0 < a := by change 0 < Finset.univ.inf' _ _; rw [hi₀]; exact eigMin_pos (hA i₀)
  have hb_pos : 0 < b := (eigMax_pos (hA ⟨0, NeZero.pos k⟩)).trans_le
    (Finset.le_sup' (f := fun i ↦ eigMax (A i)) (Finset.mem_univ _))
  have hA_lo : ∀ i, a • (1 : Matrix n n ℂ) ≤ A i := fun i ↦
    (le_eigMin_iff (hA i).isHermitian a).mp
      (Finset.inf'_le (f := fun j ↦ eigMin (A j)) (Finset.mem_univ i))
  have hA_hi : ∀ i, A i ≤ b • (1 : Matrix n n ℂ) := fun i ↦
    (eigMax_le_iff (hA i).isHermitian b).mp
      (Finset.le_sup' (f := fun j ↦ eigMax (A j)) (Finset.mem_univ i))
  have ha_le_b : a ≤ b := by
    have heig := eigMax_mono (PosDef.one.smul ha_pos).isHermitian ((hA_lo i₀).trans (hA_hi i₀))
    rw [eigMax_smul_of_nonneg isHermitian_one ha_pos.le,
      eigMax_smul_of_nonneg isHermitian_one hb_pos.le, eigMax_one, mul_one, mul_one] at heig
    exact heig
  let Y : ℕ → Matrix n n ℂ := fun m ↦ (deformedIter M g A)^[m] (b • 1)
  have hY_pd : ∀ m, (Y m).PosDef := fun m ↦
    deformedIter_iterate_posDef hM hg hA (PosDef.one.smul hb_pos) m
  have hY_succ : ∀ m, Y (m + 1) = deformedIter M g A (Y m) := fun m ↦
    Function.iterate_succ_apply' _ _ _
  have hY_bounds : ∀ m, a • (1 : Matrix n n ℂ) ≤ Y m ∧ Y m ≤ b • 1 := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨Matrix.le_iff.mpr ?_, le_refl _⟩
      dsimp only [Y]; rw [Function.iterate_zero_apply, ← sub_smul]
      exact PosDef.one.posSemidef.smul (sub_nonneg.mpr ha_le_b)
    | succ m ih =>
      rw [hY_succ m]
      exact deformedIter_bounds hM hg hA ha_pos hb_pos hA_lo hA_hi (hY_pd m) ih.1 ih.2
  have hY_step : ∀ m, Y (m + 1) ≤ Y m := fun m ↦ by
    induction m with
    | zero => exact (hY_bounds 1).2
    | succ m ih =>
      have hm1 := hY_pd (m + 1)
      have hm0 := hY_pd m
      rw [hY_succ m] at hm1 ih
      rw [hY_succ (m + 1), hY_succ m]
      exact deformedIter_mono hM hg hA hm1 hm0 ih
  have hY_anti : Antitone Y := antitone_nat_of_succ_le hY_step
  obtain ⟨X₀, _, hX₀_lim, hX₀_bounds⟩ :=
    tendsto_of_antitone_loewner (fun m ↦ (hY_pd m).isHermitian) hY_anti (fun m ↦ (hY_bounds m).1)
  have hX₀_pd : X₀.PosDef := by
    simpa only [add_sub_cancel] using (PosDef.one.smul ha_pos).add_posSemidef
      (Matrix.le_iff.mp (hX₀_bounds 0).1)
  have hseq_lim : ∀ i, Tendsto (fun m ↦ kuboAndoMean g (Y m) (A i)) atTop
      (𝓝 (kuboAndoMean g X₀ (A i))) := fun i ↦
    (((continuousOn_kuboAndoMean hg).continuousWithinAt ⟨hX₀_pd, hA i⟩).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hX₀_lim.prodMk_nhds tendsto_const_nhds)
        (Eventually.of_forall fun m ↦ ⟨hY_pd m, hA i⟩))
  have hiter_lim := hM.tendsto_monotone (fun m i ↦ kuboAndoMean_posDef hg (hY_pd m) (hA i))
    (fun i ↦ kuboAndoMean_posDef hg hX₀_pd (hA i))
    (Or.inl fun i c d hcd ↦ kuboAndoMean_mono hg (hY_pd d) (hY_pd c) (hA i) (hA i)
      (hY_anti hcd) (le_refl _)) hseq_lim
  have hshift_eq : (fun m ↦ Y (m + 1)) = fun m ↦ M (fun i ↦ kuboAndoMean g (Y m) (A i)) :=
    funext hY_succ
  have hshift : Tendsto (fun m ↦ M (fun i ↦ kuboAndoMean g (Y m) (A i))) atTop (𝓝 X₀) := by
    rw [← hshift_eq]; exact hX₀_lim.comp (tendsto_add_atTop_nat 1)
  have hfix : X₀ = M (fun i ↦ kuboAndoMean g X₀ (A i)) := tendsto_nhds_unique hshift hiter_lim
  refine ⟨X₀, ⟨hX₀_pd, hfix⟩, ?_⟩
  rintro X₁ ⟨hX₁_pd, hX₁_eq⟩
  by_contra hne
  have h1 := hM.thompsonMetric_le_sup (fun i ↦ kuboAndoMean_posDef hg hX₁_pd (hA i))
    (fun i ↦ kuboAndoMean_posDef hg hX₀_pd (hA i))
  rw [← hX₁_eq, ← hfix] at h1
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ thompsonMetric (kuboAndoMean g X₁ (A i)) (kuboAndoMean g X₀ (A i)))
  have h2 := thompsonMetric_kuboAndoMean_lt hg hg_nc hX₁_pd hX₀_pd (hA i) hne
  linarith [h1, hi]

/-- Positive definiteness of `deformedMean M g A`. -/
theorem deformedMean_posDef {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    (deformedMean M g A).PosDef := by
  classical
  have hex := existsUnique_posDef_deformedMean_eq hM hg hg_nc hA
  have hdef : deformedMean M g A = Classical.choose hex.exists := by
    rw [deformedMean_def]; split_ifs; rfl
  rw [hdef]
  exact (Classical.choose_spec hex.exists).1

/-- Fixed-point equation
`deformedMean M g A = M (fun i ↦ kuboAndoMean g (deformedMean M g A) (A i))`. -/
theorem deformedMean_eq {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    deformedMean M g A = M (fun i ↦ kuboAndoMean g (deformedMean M g A) (A i)) := by
  classical
  have hex := existsUnique_posDef_deformedMean_eq hM hg hg_nc hA
  have hdef : deformedMean M g A = Classical.choose hex.exists := by
    rw [deformedMean_def]; split_ifs; rfl
  rw [hdef]
  exact (Classical.choose_spec hex.exists).2

/-- Uniqueness characterization: any positive definite `X` satisfying
`X = M (fun i ↦ kuboAndoMean g X (A i))` equals `deformedMean M g A`. -/
theorem eq_deformedMean_of_posDef_eq {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) (hfix : X = M (fun i ↦ kuboAndoMean g X (A i))) :
    X = deformedMean M g A :=
  (existsUnique_posDef_deformedMean_eq hM hg hg_nc hA).unique ⟨hX, hfix⟩
    ⟨deformedMean_posDef hM hg hg_nc hA, deformedMean_eq hM hg hg_nc hA⟩

private lemma tendsto_deformedIter_from_upper {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {b : ℝ} (hb : 0 < b) (hA_hi : ∀ i, A i ≤ b • (1 : Matrix n n ℂ)) :
    Tendsto (fun m ↦ (deformedIter M g A)^[m] (b • 1)) atTop (𝓝 (deformedMean M g A)) := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  set a₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))
  have ha₀_pos : 0 < a₀ := by change 0 < Finset.univ.inf' _ _; rw [hi₀]; exact eigMin_pos (hA i₀)
  set a : ℝ := min a₀ b
  have ha_pos : 0 < a := lt_min ha₀_pos hb
  have ha_le_b : a ≤ b := min_le_right a₀ b
  have hA_lo : ∀ i, a • (1 : Matrix n n ℂ) ≤ A i := fun i ↦
    (Matrix.le_iff.mpr (by
      rw [← sub_smul]; exact PosDef.one.posSemidef.smul (sub_nonneg.mpr (min_le_left a₀ b)))).trans
      ((le_eigMin_iff (hA i).isHermitian a₀).mp
        (Finset.inf'_le (f := fun j ↦ eigMin (A j)) (Finset.mem_univ i)))
  let Y : ℕ → Matrix n n ℂ := fun m ↦ (deformedIter M g A)^[m] (b • 1)
  have hY_pd : ∀ m, (Y m).PosDef := fun m ↦
    deformedIter_iterate_posDef hM hg hA (PosDef.one.smul hb) m
  have hY_succ : ∀ m, Y (m + 1) = deformedIter M g A (Y m) := fun m ↦
    Function.iterate_succ_apply' _ _ _
  have hY_bounds : ∀ m, a • (1 : Matrix n n ℂ) ≤ Y m ∧ Y m ≤ b • 1 := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨Matrix.le_iff.mpr ?_, le_refl _⟩
      dsimp only [Y]; rw [Function.iterate_zero_apply, ← sub_smul]
      exact PosDef.one.posSemidef.smul (sub_nonneg.mpr ha_le_b)
    | succ m ih =>
      rw [hY_succ m]
      exact deformedIter_bounds hM hg hA ha_pos hb hA_lo hA_hi (hY_pd m) ih.1 ih.2
  have hY_step : ∀ m, Y (m + 1) ≤ Y m := fun m ↦ by
    induction m with
    | zero => exact (hY_bounds 1).2
    | succ m ih =>
      have hm1 := hY_pd (m + 1)
      have hm0 := hY_pd m
      rw [hY_succ m] at hm1 ih
      rw [hY_succ (m + 1), hY_succ m]
      exact deformedIter_mono hM hg hA hm1 hm0 ih
  have hY_anti : Antitone Y := antitone_nat_of_succ_le hY_step
  obtain ⟨X₀, _, hX₀_lim, hX₀_bounds⟩ :=
    tendsto_of_antitone_loewner (fun m ↦ (hY_pd m).isHermitian) hY_anti (fun m ↦ (hY_bounds m).1)
  have hX₀_pd : X₀.PosDef := by
    simpa only [add_sub_cancel] using (PosDef.one.smul ha_pos).add_posSemidef
      (Matrix.le_iff.mp (hX₀_bounds 0).1)
  have hseq_lim : ∀ i, Tendsto (fun m ↦ kuboAndoMean g (Y m) (A i)) atTop
      (𝓝 (kuboAndoMean g X₀ (A i))) := fun i ↦
    (((continuousOn_kuboAndoMean hg).continuousWithinAt ⟨hX₀_pd, hA i⟩).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hX₀_lim.prodMk_nhds tendsto_const_nhds)
        (Eventually.of_forall fun m ↦ ⟨hY_pd m, hA i⟩))
  have hiter_lim := hM.tendsto_monotone (fun m i ↦ kuboAndoMean_posDef hg (hY_pd m) (hA i))
    (fun i ↦ kuboAndoMean_posDef hg hX₀_pd (hA i))
    (Or.inl fun i c d hcd ↦ kuboAndoMean_mono hg (hY_pd d) (hY_pd c) (hA i) (hA i)
      (hY_anti hcd) (le_refl _)) hseq_lim
  have hshift_eq : (fun m ↦ Y (m + 1)) = fun m ↦ M (fun i ↦ kuboAndoMean g (Y m) (A i)) :=
    funext hY_succ
  have hshift : Tendsto (fun m ↦ M (fun i ↦ kuboAndoMean g (Y m) (A i))) atTop (𝓝 X₀) := by
    rw [← hshift_eq]; exact hX₀_lim.comp (tendsto_add_atTop_nat 1)
  have hfix : X₀ = M (fun i ↦ kuboAndoMean g X₀ (A i)) := tendsto_nhds_unique hshift hiter_lim
  exact eq_deformedMean_of_posDef_eq hM hg hg_nc hA hX₀_pd hfix ▸ hX₀_lim

/-- **Theorem 1 (II)**: Lower sub-solution comparison: if positive definite `X`
satisfies `X ≤ M (fun i ↦ kuboAndoMean g X (A i))`, then `X ≤ deformedMean M g A`. -/
theorem le_deformedMean_of_le {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) (hle : X ≤ M (fun i ↦ kuboAndoMean g X (A i))) :
    X ≤ deformedMean M g A := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · exact le_of_eq (Subsingleton.elim _ _)
  set b : ℝ := max (eigMax X) (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ eigMax (A i)))
  have hb_pos : 0 < b := lt_max_of_lt_left (eigMax_pos hX)
  have hX_le_b : X ≤ b • (1 : Matrix n n ℂ) :=
    (eigMax_le_iff hX.isHermitian b).mp (le_max_left _ _)
  have hA_hi : ∀ i, A i ≤ b • (1 : Matrix n n ℂ) := fun i ↦
    (eigMax_le_iff (hA i).isHermitian b).mp
      ((Finset.le_sup' (f := fun j ↦ eigMax (A j)) (Finset.mem_univ i)).trans (le_max_right _ _))
  have hiter_ge : ∀ m, X ≤ (deformedIter M g A)^[m] (b • 1) := fun m ↦ by
    induction m with
    | zero => simpa using hX_le_b
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hle.trans (deformedIter_mono hM hg hA hX
        (deformedIter_iterate_posDef hM hg hA (PosDef.one.smul hb_pos) m) ih)
  exact ge_of_tendsto (tendsto_deformedIter_from_upper hM hg hg_nc hA hb_pos hA_hi)
    (Eventually.of_forall hiter_ge)

/-- **Theorem 1 (II)**: Upper super-solution comparison: if positive definite
`X` satisfies `M (fun i ↦ kuboAndoMean g X (A i)) ≤ X`, then `deformedMean M g A ≤ X`. -/
theorem deformedMean_le_of_ge {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) (hge : M (fun i ↦ kuboAndoMean g X (A i)) ≤ X) :
    deformedMean M g A ≤ X := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · exact le_of_eq (Subsingleton.elim _ _)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))
  set a : ℝ := min (eigMin X) (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ eigMin (A i)))
  have ha_pos : 0 < a := lt_min (eigMin_pos hX) (by rw [hi₀]; exact eigMin_pos (hA i₀))
  set b : ℝ := max (eigMax X) (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ eigMax (A i)))
  have hb_pos : 0 < b := lt_max_of_lt_left (eigMax_pos hX)
  have ha_le_X : a • (1 : Matrix n n ℂ) ≤ X :=
    (le_eigMin_iff hX.isHermitian a).mp (min_le_left _ _)
  have hX_le_b : X ≤ b • (1 : Matrix n n ℂ) :=
    (eigMax_le_iff hX.isHermitian b).mp (le_max_left _ _)
  have hA_lo : ∀ i, a • (1 : Matrix n n ℂ) ≤ A i := fun i ↦
    (le_eigMin_iff (hA i).isHermitian a).mp
      ((min_le_right _ _).trans (Finset.inf'_le (f := fun j ↦ eigMin (A j)) (Finset.mem_univ i)))
  have hA_hi : ∀ i, A i ≤ b • (1 : Matrix n n ℂ) := fun i ↦
    (eigMax_le_iff (hA i).isHermitian b).mp
      ((Finset.le_sup' (f := fun j ↦ eigMax (A j)) (Finset.mem_univ i)).trans (le_max_right _ _))
  let Z : ℕ → Matrix n n ℂ := fun m ↦ (deformedIter M g A)^[m] (a • 1)
  have hZ_pd : ∀ m, (Z m).PosDef := fun m ↦
    deformedIter_iterate_posDef hM hg hA (PosDef.one.smul ha_pos) m
  have hZ_succ : ∀ m, Z (m + 1) = deformedIter M g A (Z m) := fun m ↦
    Function.iterate_succ_apply' _ _ _
  have hZ_le_X : ∀ m, Z m ≤ X := fun m ↦ by
    induction m with
    | zero => exact ha_le_X
    | succ m ih => rw [hZ_succ m]; exact (deformedIter_mono hM hg hA (hZ_pd m) hX ih).trans hge
  have hZ_lo : ∀ m, a • (1 : Matrix n n ℂ) ≤ Z m := fun m ↦ by
    induction m with
    | zero => exact le_refl _
    | succ m ih =>
      rw [hZ_succ m]
      exact (deformedIter_bounds hM hg hA ha_pos hb_pos hA_lo hA_hi (hZ_pd m) ih
        ((hZ_le_X m).trans hX_le_b)).1
  have hZ_step : ∀ m, Z m ≤ Z (m + 1) := fun m ↦ by
    induction m with
    | zero => exact hZ_lo 1
    | succ m ih =>
      have hm1 := hZ_pd (m + 1)
      rw [hZ_succ m, hZ_succ (m + 1)]
      exact deformedIter_mono hM hg hA (hZ_pd m) hm1 ih
  have hZ_mono : Monotone Z := monotone_nat_of_le_succ hZ_step
  obtain ⟨Z₀, _, hZ₀_lim, hZ₀_bounds⟩ :=
    tendsto_of_monotone_loewner (fun m ↦ (hZ_pd m).isHermitian) hZ_mono hZ_le_X
  have hZ₀_pd : Z₀.PosDef := by
    simpa only [add_sub_cancel] using (hZ_pd 0).add_posSemidef
      (Matrix.le_iff.mp (hZ₀_bounds 0).1)
  have hseq_lim : ∀ i, Tendsto (fun m ↦ kuboAndoMean g (Z m) (A i)) atTop
      (𝓝 (kuboAndoMean g Z₀ (A i))) := fun i ↦
    (((continuousOn_kuboAndoMean hg).continuousWithinAt ⟨hZ₀_pd, hA i⟩).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hZ₀_lim.prodMk_nhds tendsto_const_nhds)
        (Eventually.of_forall fun m ↦ ⟨hZ_pd m, hA i⟩))
  have hiter_lim := hM.tendsto_monotone (fun m i ↦ kuboAndoMean_posDef hg (hZ_pd m) (hA i))
    (fun i ↦ kuboAndoMean_posDef hg hZ₀_pd (hA i))
    (Or.inr fun i c d hcd ↦ kuboAndoMean_mono hg (hZ_pd c) (hZ_pd d) (hA i) (hA i)
      (hZ_mono hcd) (le_refl _)) hseq_lim
  have hshift_eq : (fun m ↦ Z (m + 1)) = fun m ↦ M (fun i ↦ kuboAndoMean g (Z m) (A i)) :=
    funext hZ_succ
  have hshift : Tendsto (fun m ↦ M (fun i ↦ kuboAndoMean g (Z m) (A i))) atTop (𝓝 Z₀) := by
    rw [← hshift_eq]; exact hZ₀_lim.comp (tendsto_add_atTop_nat 1)
  have hfix : Z₀ = M (fun i ↦ kuboAndoMean g Z₀ (A i)) := tendsto_nhds_unique hshift hiter_lim
  rw [← eq_deformedMean_of_posDef_eq hM hg hg_nc hA hZ₀_pd hfix]
  exact (hZ₀_bounds 0).2

/-- **Theorem 1**: For any multivariate Kubo–Ando mean `M` and non-constant
representing function `g`, `deformedMean M g` is again a multivariate Kubo–Ando mean. -/
theorem isMultivarKuboAndoMean_deformedMean {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) :
    IsMultivarKuboAndoMean (deformedMean M g) := by
  refine ⟨fun A hA ↦ deformedMean_posDef hM hg hg_nc hA,
    fun A B hA hB hAB ↦ ?_, fun A hA Z hZ ↦ ?_,
    fun A_seq A hseq hA hmono htend ↦ ?_, ?_⟩
  · have hX := deformedMean_posDef hM hg hg_nc hA
    refine le_deformedMean_of_le hM hg hg_nc hB hX ?_
    calc deformedMean M g A = M (fun i ↦ kuboAndoMean g (deformedMean M g A) (A i)) :=
          deformedMean_eq hM hg hg_nc hA
      _ ≤ M (fun i ↦ kuboAndoMean g (deformedMean M g A) (B i)) :=
          hM.mono (fun i ↦ kuboAndoMean_posDef hg hX (hA i))
            (fun i ↦ kuboAndoMean_posDef hg hX (hB i))
            fun i ↦ kuboAndoMean_mono hg hX hX (hA i) (hB i) (le_refl _) (hAB i)
  · have hX := deformedMean_posDef hM hg hg_nc hA
    have hZ_inj := Matrix.mulVec_injective_of_isUnit hZ
    have hZA : ∀ i, (Zᴴ * A i * Z).PosDef := fun i ↦ (hA i).conjTranspose_mul_mul_same hZ_inj
    have hZXZ : (Zᴴ * deformedMean M g A * Z).PosDef := hX.conjTranspose_mul_mul_same hZ_inj
    refine eq_deformedMean_of_posDef_eq hM hg hg_nc hZA hZXZ ?_
    calc Zᴴ * deformedMean M g A * Z
        = Zᴴ * M (fun i ↦ kuboAndoMean g (deformedMean M g A) (A i)) * Z := by
            conv_lhs => enter [1, 2]; rw [deformedMean_eq hM hg hg_nc hA]
      _ = M (fun i ↦ Zᴴ * kuboAndoMean g (deformedMean M g A) (A i) * Z) :=
            hM.conj_isUnit (fun i ↦ kuboAndoMean_posDef hg hX (hA i)) hZ
      _ = M (fun i ↦ kuboAndoMean g (Zᴴ * deformedMean M g A * Z) (Zᴴ * A i * Z)) := by
            congr 1; ext1 i; exact conj_kuboAndoMean_of_isUnit g hX (hA i) hZ
  · rcases isEmpty_or_nonempty n with hE | hNE
    · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
    let X_seq : ℕ → Matrix n n ℂ := fun m ↦ deformedMean M g (A_seq m)
    have hX_pd : ∀ m, (X_seq m).PosDef := fun m ↦ deformedMean_posDef hM hg hg_nc (hseq m)
    rcases hmono with hanti | hinc
    · have hX_anti : Antitone X_seq := fun c d hcd ↦ by
        refine le_deformedMean_of_le hM hg hg_nc (hseq c) (hX_pd d) ?_
        calc X_seq d = M (fun i ↦ kuboAndoMean g (X_seq d) (A_seq d i)) :=
              deformedMean_eq hM hg hg_nc (hseq d)
          _ ≤ M (fun i ↦ kuboAndoMean g (X_seq d) (A_seq c i)) :=
              hM.mono (fun i ↦ kuboAndoMean_posDef hg (hX_pd d) (hseq d i))
                (fun i ↦ kuboAndoMean_posDef hg (hX_pd d) (hseq c i))
                fun i ↦ kuboAndoMean_mono hg (hX_pd d) (hX_pd d) (hseq d i) (hseq c i)
                  (le_refl _) (hanti i hcd)
      have hX_bdd : ∀ m, deformedMean M g A ≤ X_seq m := fun m ↦ by
        have hA_le : ∀ i, A i ≤ A_seq m i := fun i ↦
          le_of_tendsto (htend i) (by
            filter_upwards [eventually_ge_atTop m] with r hr using hanti i hr)
        have hXA := deformedMean_posDef hM hg hg_nc hA
        refine le_deformedMean_of_le hM hg hg_nc (hseq m) hXA ?_
        calc deformedMean M g A = M (fun i ↦ kuboAndoMean g (deformedMean M g A) (A i)) :=
              deformedMean_eq hM hg hg_nc hA
          _ ≤ M (fun i ↦ kuboAndoMean g (deformedMean M g A) (A_seq m i)) :=
              hM.mono (fun i ↦ kuboAndoMean_posDef hg hXA (hA i))
                (fun i ↦ kuboAndoMean_posDef hg hXA (hseq m i))
                fun i ↦ kuboAndoMean_mono hg hXA hXA (hA i) (hseq m i) (le_refl _) (hA_le i)
      obtain ⟨X₀, _, hX₀_lim, hX₀_bounds⟩ :=
        tendsto_of_antitone_loewner (fun m ↦ (hX_pd m).isHermitian) hX_anti hX_bdd
      have hX₀_pd : X₀.PosDef := by
        simpa only [add_sub_cancel] using (deformedMean_posDef hM hg hg_nc hA).add_posSemidef
          (Matrix.le_iff.mp (hX₀_bounds 0).1)
      have hpair_lim : ∀ i, Tendsto (fun m ↦ kuboAndoMean g (X_seq m) (A_seq m i)) atTop
          (𝓝 (kuboAndoMean g X₀ (A i))) := fun i ↦
        (((continuousOn_kuboAndoMean hg).continuousWithinAt ⟨hX₀_pd, hA i⟩).tendsto).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hX₀_lim.prodMk_nhds (htend i))
            (Eventually.of_forall fun m ↦ ⟨hX_pd m, hseq m i⟩))
      have hM_lim := hM.tendsto_monotone (fun m i ↦ kuboAndoMean_posDef hg (hX_pd m) (hseq m i))
        (fun i ↦ kuboAndoMean_posDef hg hX₀_pd (hA i))
        (Or.inl fun i c d hcd ↦ kuboAndoMean_mono hg (hX_pd d) (hX_pd c) (hseq d i) (hseq c i)
          (hX_anti hcd) (hanti i hcd)) hpair_lim
      have heq_seq : (fun m ↦ M (fun i ↦ kuboAndoMean g (X_seq m) (A_seq m i))) = X_seq := by
        ext1 m; exact (deformedMean_eq hM hg hg_nc (hseq m)).symm
      rw [heq_seq] at hM_lim
      have hfix : X₀ = M (fun i ↦ kuboAndoMean g X₀ (A i)) := tendsto_nhds_unique hX₀_lim hM_lim
      exact eq_deformedMean_of_posDef_eq hM hg hg_nc hA hX₀_pd hfix ▸ hX₀_lim
    · have hX_mono : Monotone X_seq := fun c d hcd ↦ by
        refine le_deformedMean_of_le hM hg hg_nc (hseq d) (hX_pd c) ?_
        calc X_seq c = M (fun i ↦ kuboAndoMean g (X_seq c) (A_seq c i)) :=
              deformedMean_eq hM hg hg_nc (hseq c)
          _ ≤ M (fun i ↦ kuboAndoMean g (X_seq c) (A_seq d i)) :=
              hM.mono (fun i ↦ kuboAndoMean_posDef hg (hX_pd c) (hseq c i))
                (fun i ↦ kuboAndoMean_posDef hg (hX_pd c) (hseq d i))
                fun i ↦ kuboAndoMean_mono hg (hX_pd c) (hX_pd c) (hseq c i) (hseq d i)
                  (le_refl _) (hinc i hcd)
      have hX_bdd : ∀ m, X_seq m ≤ deformedMean M g A := fun m ↦ by
        have hA_le : ∀ i, A_seq m i ≤ A i := fun i ↦
          ge_of_tendsto (htend i) (by
            filter_upwards [eventually_ge_atTop m] with r hr using hinc i hr)
        refine le_deformedMean_of_le hM hg hg_nc hA (hX_pd m) ?_
        calc X_seq m = M (fun i ↦ kuboAndoMean g (X_seq m) (A_seq m i)) :=
              deformedMean_eq hM hg hg_nc (hseq m)
          _ ≤ M (fun i ↦ kuboAndoMean g (X_seq m) (A i)) :=
              hM.mono (fun i ↦ kuboAndoMean_posDef hg (hX_pd m) (hseq m i))
                (fun i ↦ kuboAndoMean_posDef hg (hX_pd m) (hA i))
                fun i ↦ kuboAndoMean_mono hg (hX_pd m) (hX_pd m) (hseq m i) (hA i)
                  (le_refl _) (hA_le i)
      obtain ⟨X₀, _, hX₀_lim, hX₀_bounds⟩ :=
        tendsto_of_monotone_loewner (fun m ↦ (hX_pd m).isHermitian) hX_mono hX_bdd
      have hX₀_pd : X₀.PosDef := by
        simpa only [add_sub_cancel] using (hX_pd 0).add_posSemidef
          (Matrix.le_iff.mp (hX₀_bounds 0).1)
      have hpair_lim : ∀ i, Tendsto (fun m ↦ kuboAndoMean g (X_seq m) (A_seq m i)) atTop
          (𝓝 (kuboAndoMean g X₀ (A i))) := fun i ↦
        (((continuousOn_kuboAndoMean hg).continuousWithinAt ⟨hX₀_pd, hA i⟩).tendsto).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hX₀_lim.prodMk_nhds (htend i))
            (Eventually.of_forall fun m ↦ ⟨hX_pd m, hseq m i⟩))
      have hM_lim := hM.tendsto_monotone (fun m i ↦ kuboAndoMean_posDef hg (hX_pd m) (hseq m i))
        (fun i ↦ kuboAndoMean_posDef hg hX₀_pd (hA i))
        (Or.inr fun i c d hcd ↦ kuboAndoMean_mono hg (hX_pd c) (hX_pd d) (hseq c i) (hseq d i)
          (hX_mono hcd) (hinc i hcd)) hpair_lim
      have heq_seq : (fun m ↦ M (fun i ↦ kuboAndoMean g (X_seq m) (A_seq m i))) = X_seq := by
        ext1 m; exact (deformedMean_eq hM hg hg_nc (hseq m)).symm
      rw [heq_seq] at hM_lim
      have hfix : X₀ = M (fun i ↦ kuboAndoMean g X₀ (A i)) := tendsto_nhds_unique hX₀_lim hM_lim
      exact eq_deformedMean_of_posDef_eq hM hg hg_nc hA hX₀_pd hfix ▸ hX₀_lim
  · symm
    refine eq_deformedMean_of_posDef_eq hM hg hg_nc (fun _ ↦ PosDef.one) PosDef.one ?_
    simp only [hg.kuboAndoMean_one_one, hM.map_one]

/-- Borel measurability of the positive-definite-guarded `deformedMean M g`. -/
theorem measurable_deformedMean_ite {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) :
    Measurable (fun A : Fin k → Matrix n n ℂ ↦
      @ite _ (∀ i, (A i).PosDef) (Classical.propDecidable _) (deformedMean M g A) 1) :=
  (isMultivarKuboAndoMean_deformedMean hM hg hg_nc).measurable_ite

end Theorem1

/-! ### Section 3.2: Examples 1–3 (Adjoint, Weighted Arithmetic, and Weighted Harmonic Means) -/

section Examples1To3Defs

/-- **Example 1**: The adjoint multivariate operator mean
$M^*(A_1, \ldots, A_k) = M(A_1^{-1}, \ldots, A_k^{-1})^{-1}$. -/
def adjointMean {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ)
    (A : Fin k → Matrix n n ℂ) : Matrix n n ℂ :=
  (M (fun i ↦ (A i)⁻¹))⁻¹

lemma adjointMean_def {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ)
    (A : Fin k → Matrix n n ℂ) : adjointMean M A = (M (fun i ↦ (A i)⁻¹))⁻¹ := by rfl

@[simp, grind =] theorem adjointMean_apply {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ)
    (A : Fin k → Matrix n n ℂ) : adjointMean M A = (M (fun i ↦ (A i)⁻¹))⁻¹ := by rfl

/-- Probability weights on `Fin k`: `∀ i, 0 ≤ w i` and `∑ i, w i = 1`. -/
def IsProbabilityWeights {k : ℕ} (w : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

lemma isProbabilityWeights_def {k : ℕ} (w : Fin k → ℝ) :
    IsProbabilityWeights w = ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) := by rfl

@[grind =] theorem isProbabilityWeights_iff {k : ℕ} {w : Fin k → ℝ} :
    IsProbabilityWeights w ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- Every probability weight vector on `Fin k` has at least one strictly positive coordinate. -/
theorem IsProbabilityWeights.exists_pos {k : ℕ} {w : Fin k → ℝ} (hw : IsProbabilityWeights w) :
    ∃ i : Fin k, 0 < w i := by
  by_contra h
  push Not at h
  have hle : ∑ i : Fin k, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ h i
  linarith [hw.2]

/-- A probability weight vector on `Fin k` forces `NeZero k`. -/
theorem IsProbabilityWeights.neZero {k : ℕ} {w : Fin k → ℝ} (hw : IsProbabilityWeights w) :
    NeZero k :=
  ⟨by rintro rfl; have h := hw.2; simp at h⟩

/-- **Example 2**: The weighted arithmetic operator mean
$\mathfrak{A}_w(A_1, \ldots, A_k) = \sum_i w_i A_i$. -/
def weightedArithMean {n : Type*} {k : ℕ} (w : Fin k → ℝ)
    (A : Fin k → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, w i • A i

lemma weightedArithMean_def {n : Type*} {k : ℕ} (w : Fin k → ℝ)
    (A : Fin k → Matrix n n ℂ) : weightedArithMean w A = ∑ i, w i • A i := by rfl

@[simp, grind =] theorem weightedArithMean_apply {n : Type*} {k : ℕ} (w : Fin k → ℝ)
    (A : Fin k → Matrix n n ℂ) : weightedArithMean w A = ∑ i, w i • A i := by rfl

/-- Borel measurability of `weightedArithMean w`. -/
@[fun_prop] theorem measurable_weightedArithMean {n : Type*} [Finite n] {k : ℕ}
    (w : Fin k → ℝ) :
    Measurable (weightedArithMean w : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) := by
  unfold weightedArithMean
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_smul (w i)

/-- **Example 3**: The weighted harmonic operator mean
$\mathfrak{H}_w(A_1, \ldots, A_k) = (\sum_i w_i A_i^{-1})^{-1}$. -/
def weightedHarmMean {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} (w : Fin k → ℝ)
    (A : Fin k → Matrix n n ℂ) : Matrix n n ℂ :=
  (∑ i, w i • (A i)⁻¹)⁻¹

lemma weightedHarmMean_def {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} (w : Fin k → ℝ)
    (A : Fin k → Matrix n n ℂ) : weightedHarmMean w A = (∑ i, w i • (A i)⁻¹)⁻¹ := by rfl

@[simp, grind =] theorem weightedHarmMean_apply {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (A : Fin k → Matrix n n ℂ) :
    weightedHarmMean w A = (∑ i, w i • (A i)⁻¹)⁻¹ := by rfl

/-- The weighted harmonic mean equals `adjointMean (weightedArithMean w)`. -/
theorem weightedHarmMean_eq_adjointMean {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) :
    (weightedHarmMean w : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) =
      adjointMean (weightedArithMean w) := by rfl

/-- Borel measurability of `weightedHarmMean w`. -/
@[fun_prop] theorem measurable_weightedHarmMean {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) :
    Measurable (weightedHarmMean w : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) := by
  unfold weightedHarmMean
  exact measurable_matrix_inv.comp <|
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_matrix_inv.comp (measurable_pi_apply i)).const_smul (w i)

end Examples1To3Defs

section Examples1To3Theorems

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

private lemma inv_conj_isUnit {X Z : Matrix n n ℂ} (hX : X.PosDef) (hZ : IsUnit Z) :
    (Zᴴ * X * Z)⁻¹ = Z⁻¹ * X⁻¹ * (Z⁻¹)ᴴ := by
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hZinv : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z hZdet
  have hZinvH : Zᴴ * (Z⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.nonsing_inv_mul Z hZdet, conjTranspose_one]
  have hXinv : X * X⁻¹ = 1 :=
    Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit)
  apply Matrix.inv_eq_right_inv
  calc Zᴴ * X * Z * (Z⁻¹ * X⁻¹ * (Z⁻¹)ᴴ)
      = Zᴴ * (X * ((Z * Z⁻¹) * X⁻¹)) * (Z⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hZinv, Matrix.one_mul, hXinv, Matrix.mul_one, hZinvH]

/-- **Example 1**: If `M` is a multivariate Kubo–Ando mean, then
`adjointMean M` is also a multivariate Kubo–Ando mean. -/
theorem isMultivarKuboAndoMean_adjointMean {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) : IsMultivarKuboAndoMean (adjointMean M) := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨fun A hA ↦ (hM.posDef fun i ↦ (hA i).inv).inv,
    fun A B hA hB hAB ↦ ?_, fun A hA Z hZ ↦ ?_,
    fun A_seq A hseq hA hmono htend ↦ ?_, ?_⟩
  · exact (hM.posDef fun i ↦ (hB i).inv).inv_le_inv
      (hM.mono (fun i ↦ (hB i).inv) (fun i ↦ (hA i).inv) fun i ↦ (hA i).inv_le_inv (hAB i))
  · have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
    have hZinvH_unit : IsUnit (Z⁻¹)ᴴ := by
      refine IsUnit.of_mul_eq_one Zᴴ ?_
      rw [← conjTranspose_mul, Matrix.mul_nonsing_inv Z hZdet, conjTranspose_one]
    have hstep := hM.conj_isUnit (fun i ↦ (hA i).inv) hZinvH_unit
    rw [conjTranspose_conjTranspose] at hstep
    have hrhs : (fun i ↦ Z⁻¹ * (A i)⁻¹ * (Z⁻¹)ᴴ) = fun i ↦ (Zᴴ * A i * Z)⁻¹ := by
      ext1 i; exact (inv_conj_isUnit (hA i) hZ).symm
    rw [hrhs] at hstep
    rw [adjointMean_apply, adjointMean_apply, ← hstep]
    symm
    have hMA : (M (fun i ↦ (A i)⁻¹)).PosDef := hM.posDef fun i ↦ (hA i).inv
    have hinv2 := inv_conj_isUnit hMA hZinvH_unit
    rw [conjTranspose_conjTranspose] at hinv2
    have hZH_inv : ((Z⁻¹)ᴴ)⁻¹ = Zᴴ :=
      Matrix.inv_eq_right_inv (by rw [← conjTranspose_mul, Matrix.mul_nonsing_inv Z hZdet,
        conjTranspose_one])
    rw [hinv2, hZH_inv, conjTranspose_conjTranspose]
  · have hinv_cont : ∀ {P : Matrix n n ℂ}, P.PosDef → ContinuousAt (fun Q : Matrix n n ℂ ↦ Q⁻¹) P :=
      fun {P} hP ↦ continuousAt_id.matrix_inv fun h0 ↦ by
        have hp := (RCLike.pos_iff.mp hP.det_pos).1
        change P.det = 0 at h0; rw [h0] at hp; exact lt_irrefl 0 hp
    have htend_inv : ∀ i, Tendsto (fun m ↦ (A_seq m i)⁻¹) atTop (𝓝 (A i)⁻¹) :=
      fun i ↦ (hinv_cont (hA i)).tendsto.comp (htend i)
    have hmono_inv : (∀ i, Antitone (fun m ↦ (A_seq m i)⁻¹)) ∨
        (∀ i, Monotone (fun m ↦ (A_seq m i)⁻¹)) := by
      rcases hmono with hanti | hinc
      · exact Or.inr fun i c d hcd ↦ (hseq d i).inv_le_inv (hanti i hcd)
      · exact Or.inl fun i c d hcd ↦ (hseq c i).inv_le_inv (hinc i hcd)
    have hM_lim := hM.tendsto_monotone (fun m i ↦ (hseq m i).inv) (fun i ↦ (hA i).inv)
      hmono_inv htend_inv
    exact (hinv_cont (hM.posDef fun i ↦ (hA i).inv)).tendsto.comp hM_lim
  · simp [adjointMean_apply, hM.map_one]

/-- **Theorem 1 (III)**: Adjoint duality for deformed means:
`adjointMean (deformedMean M g) A = deformedMean (adjointMean M) (adjointRepFun g) A` for positive
definite `A₁, ..., A_k` and non-constant `g`. -/
theorem adjointMean_deformedMean [NeZero k] {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    adjointMean (deformedMean M g) A =
      deformedMean (adjointMean M) (adjointRepFun g) A := by
  have hAinv : ∀ i, ((A i)⁻¹).PosDef := fun i ↦ (hA i).inv
  have hY := deformedMean_posDef hM hg hg_nc hAinv
  have hY_eq := deformedMean_eq hM hg hg_nc hAinv
  refine eq_deformedMean_of_posDef_eq (isMultivarKuboAndoMean_adjointMean hM)
    (isKuboAndoRepFun_adjointRepFun hg) (isNonConstantRepFun_adjointRepFun hg_nc) hA hY.inv ?_
  rw [adjointMean_apply, adjointMean_apply]
  congr 1
  conv_lhs => rw [hY_eq]
  congr 1; ext1 i
  have hinv_inv : ((deformedMean M g (fun j ↦ (A j)⁻¹))⁻¹)⁻¹ =
      deformedMean M g (fun j ↦ (A j)⁻¹) :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit)
  have hk_inv := kuboAndoMean_inv (isKuboAndoRepFun_adjointRepFun hg) hY.inv (hA i)
  have hadj_idem : adjointRepFun (adjointRepFun g) = g := by
    ext x; simp [adjointRepFun_apply]
  rw [hk_inv, hadj_idem, hinv_inv]

/-- **Example 2**: For probability weights
`IsProbabilityWeights w`, `weightedArithMean w` is a multivariate Kubo–Ando mean. -/
theorem isMultivarKuboAndoMean_weightedArithMean {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) :
    IsMultivarKuboAndoMean (weightedArithMean w : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) := by
  refine ⟨fun A hA ↦ ?_, fun A B _ _ hAB ↦ ?_, fun A _ Z _ ↦ ?_,
    fun A_seq A _ _ _ htend ↦ ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hw.exists_pos
    rw [weightedArithMean_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    refine ((hA i₀).smul hi₀).add_posSemidef ?_
    exact Finset.sum_induction _ (fun M : Matrix n n ℂ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero fun i _ ↦ (hA i).posSemidef.smul (hw.1 i)
  · rw [weightedArithMean_apply, weightedArithMean_apply]
    exact Finset.sum_le_sum fun i _ ↦ Matrix.le_iff.mpr <| by
      rw [← smul_sub]; exact (Matrix.le_iff.mp (hAB i)).smul (hw.1 i)
  · simp only [weightedArithMean_apply, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  · have hsum_cont : Continuous (fun F : Fin k → Matrix n n ℂ ↦ ∑ i, w i • F i) := by fun_prop
    exact (hsum_cont.tendsto A).comp (tendsto_pi_nhds.mpr htend)
  · rw [weightedArithMean_apply, ← sum_smul, hw.2, one_smul]

/-- **Example 3**: For probability weights
`IsProbabilityWeights w`, `weightedHarmMean w` is a multivariate Kubo–Ando mean. -/
theorem isMultivarKuboAndoMean_weightedHarmMean {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) :
    IsMultivarKuboAndoMean (weightedHarmMean w : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) :=
  weightedHarmMean_eq_adjointMean (n := n) w ▸
    isMultivarKuboAndoMean_adjointMean (isMultivarKuboAndoMean_weightedArithMean (n := n) hw)

/-- **Sharp `2 × 2` counterexample to Theorem 1 uniqueness for the constant representing function
`g ≡ 1`**: with `M = weightedArithMean (fun _ : Fin 1 ↦ 1)` and `A = fun _ ↦ 1`, both `1` and
`2 • 1` are distinct positive definite fixed points of `X = M (fun i ↦ kuboAndoMean (fun _ ↦ 1) X
(A i))`. -/
theorem not_unique_deformedMean_eq_const_one_fin_two :
    let M : (Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
      weightedArithMean (fun _ ↦ 1)
    let g : ℝ → ℝ := fun _ ↦ 1
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let X₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X₂ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℝ) • 1
    IsMultivarKuboAndoMean M ∧ IsKuboAndoRepFun g ∧ (∀ i, (A i).PosDef) ∧
      X₁.PosDef ∧ X₂.PosDef ∧ X₁ ≠ X₂ ∧
      X₁ = M (fun i ↦ kuboAndoMean g X₁ (A i)) ∧
      X₂ = M (fun i ↦ kuboAndoMean g X₂ (A i)) ∧
      ¬ (∃! X : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef ∧
        X = M (fun i ↦ kuboAndoMean g X (A i))) := by
  intro M g A X₁ X₂
  have hM : IsMultivarKuboAndoMean M :=
    isMultivarKuboAndoMean_weightedArithMean ⟨fun _ ↦ zero_le_one, by simp⟩
  have hX₁ : X₁.PosDef := PosDef.one
  have hX₂ : X₂.PosDef := PosDef.one.smul zero_lt_two
  have hne : X₁ ≠ X₂ := fun h ↦ by
    have heig := congrArg eigMax h
    rw [eigMax_one, eigMax_smul_of_nonneg isHermitian_one zero_lt_two.le, eigMax_one,
      mul_one] at heig
    norm_num at heig
  have hfix : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.PosDef →
      P = M (fun i ↦ kuboAndoMean g P (A i)) := fun P hP ↦ by
    change P = ∑ i : Fin 1, (1 : ℝ) • kuboAndoMean (fun _ ↦ 1) P 1
    rw [Finset.univ_unique, Finset.sum_singleton, one_smul, kuboAndoMean_const_one_self hP]
  refine ⟨hM, isKuboAndoRepFun_const_one, fun _ ↦ PosDef.one, hX₁, hX₂, hne,
    hfix X₁ hX₁, hfix X₂ hX₂, fun hu ↦ hne ?_⟩
  exact hu.unique ⟨hX₁, hfix X₁ hX₁⟩ ⟨hX₂, hfix X₂ hX₂⟩

end Examples1To3Theorems

end Papers.arxiv_2308_06478
