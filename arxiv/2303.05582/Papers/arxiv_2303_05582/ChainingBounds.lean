module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicky Kouni, Yannis Panagakis,
   "Generalization analysis of an unfolding network for analysis-based Compressed Sensing",
   arXiv:2303.05582 (v3), https://arxiv.org/abs/2303.05582, DOI:
   https://doi.org/10.1016/j.acha.2025.101787. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05582.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Covering Numbers, Multiscale `(1 / 10)`-Adic Chaining, and Entropy Integrals

Frobenius radius bounds for clipped ADMM-DAD batch outputs, volumetric covering number estimates
for spectral operator-norm balls and Lipschitz matrix images, tightened discrete `(1 / 10)`-adic
multiscale chaining bounds with constant `2` for matrix and vector Rademacher suprema, and the
Foucart–Rauhut Lemma C.9 square-root logarithmic integral bound.

## Main declarations

- `Papers.«arxiv-2303.05582».frobNorm_le_sqrt_mul_of_mem_enhancedMatrixClass`: Frobenius radius
  bound `frobNorm M ≤ √s * B_out` on `enhancedMatrixClass` (Eqs. (39) and (53)).
- `Papers.«arxiv-2303.05582».lem_cover`: volumetric covering number bound for the spectral
  operator-norm ball `{Φ : Matrix (Fin N) (Fin n) ℝ | opNorm Φ ≤ t}` (Lemma `\ref{cover}`,
  Eq. (55)).
- `Papers.«arxiv-2303.05582».coveringNumber_image_opNorm_ball_frobNorm_le`: general Frobenius
  covering number bound for `L_lip`-Lipschitz matrix maps on `opNorm`-bounded subsets.
- `Papers.«arxiv-2303.05582».radic_chaining_image_opNorm_ball_frobNorm_le`,
  `Papers.«arxiv-2303.05582».radic_chaining_image_opNorm_ball_vec_le`: multiscale `(1 / 10)`-adic
  chaining bounds with constant `2` for matrix and Euclidean vector Rademacher suprema.
- `Papers.«arxiv-2303.05582».integral_sqrt_log_one_add_div_le`: Foucart–Rauhut Lemma C.9 integral
  bound `(∫ t in 0..a, √(Real.log (1 + b / t))) ≤ a * √(Real.log (Real.exp 1 * (1 + b / a)))`.

## Source correspondence

Corresponds to `elsarticle_template_num_names.tex`
(`arXiv:2303.05582v3`):
- Clipped Frobenius radius (`\label{boundedout}`, Eq. (39); `\label{radius}`, Eq. (53)):
  `frobNorm_le_sqrt_mul_of_mem_enhancedMatrixClass`.
- Lemma `cover` (`\label{cover}`, `L542–555`, Eq. (55)) and Proposition `mcover` (`\label{mcover}`,
  `L557–575`, Eq. (56)): `lem_cover`, `coveringNumber_image_opNorm_ball_frobNorm_le`.
- Section `chain` (`\label{chain}`, `L513–575`), Eq. `radest` (`\label{radest}`, Eq. (60)), and
  Lemma C.9 (`L600`): `radic_chaining_image_opNorm_ball_frobNorm_le`,
  `radic_chaining_image_opNorm_ball_vec_le`, `integral_sqrt_log_one_add_div_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_05582

/-! ### 1. Clipped Batch Frobenius Radius -/

section ClippedRadius

private lemma norm_clipOut_le_aux {n : ℕ} {B_out : ℝ} (hB : 0 ≤ B_out)
    (x : EuclideanSpace ℝ (Fin n)) : ‖clipOut B_out x‖ ≤ B_out := by
  rw [clipOut_def]
  split_ifs with hx
  · exact hx
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hB (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB hx_pos.le),
      div_mul_cancel₀ _ hx_pos.ne']

/-- Frobenius norm upper bound `frobNorm M ≤ √s * B_out` for every batch reconstruction matrix
`M ∈ enhancedMatrixClass N A ρ lam B_out α β L Y` when `0 ≤ B_out` (Eqs. (39) and (53)). -/
theorem frobNorm_le_sqrt_mul_of_mem_enhancedMatrixClass {m n N s : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {ρ lam B_out α β : ℝ} {L : ℕ} {Y : Matrix (Fin m) (Fin s) ℝ}
    (hB : 0 ≤ B_out) {M : Matrix (Fin n) (Fin s) ℝ}
    (hM : M ∈ enhancedMatrixClass N A ρ lam B_out α β L Y) :
    frobNorm M ≤ √(s : ℝ) * B_out := by
  obtain ⟨Φ, _, rfl⟩ := mem_enhancedMatrixClass_iff.mp hM
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp ?_
  rw [frobNorm_sq_eq_sum_col_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
  exact (Finset.sum_le_sum (g := fun _ : Fin s ↦ B_out ^ 2) fun j _ ↦ by
    rw [clipOutMat_col]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_clipOut_le_aux hB _) 2).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])

end ClippedRadius

/-! ### 2. Volumetric Covering Numbers (Lemma `cover` and Lipschitz Matrix Images) -/

section CoveringNumbers

private lemma finrank_matrix_fin_eq (N n : ℕ) :
    Module.finrank ℝ (Matrix (Fin N) (Fin n) ℝ) = N * n := by
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

private lemma coveringNumber_le_ofReal_of_finset_isCover {X : Type*} [PseudoEMetricSpace X]
    {ε : ℝ≥0} {S : Set X} {C : Finset X} (hsub : (C : Set X) ⊆ S)
    (hcov : Metric.IsCover ε S (C : Set X)) {B : ℝ} (hcard : (C.card : ℝ) ≤ B) :
    (Metric.coveringNumber ε S : ℝ≥0∞) ≤ ENNReal.ofReal B :=
  (ENat.toENNReal_le.mpr ((hcov.coveringNumber_le_encard hsub).trans_eq
    (Set.encard_coe_eq_coe_finsetCard C))).trans
    ((ENNReal.ofReal_natCast C.card).symm.trans_le (ENNReal.ofReal_le_ofReal hcard))

section L2OpCover

open scoped Matrix.Norms.L2Operator

private lemma exists_finset_opNorm_cover_of_subset {N n : ℕ}
    {S : Set (Matrix (Fin N) (Fin n) ℝ)} {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (hsub : ∀ Φ ∈ S, opNorm Φ ≤ t) :
    ∃ C : Finset (Matrix (Fin N) (Fin n) ℝ),
      (C : Set (Matrix (Fin N) (Fin n) ℝ)) ⊆ S ∧ (∀ Φ ∈ S, ∃ Ψ ∈ C, opNorm (Φ - Ψ) ≤ ε) ∧
      (C.card : ℝ) ≤ (1 + 2 * t / ε) ^ (N * n) := by
  have hball : S ⊆ Metric.closedBall (0 : Matrix (Fin N) (Fin n) ℝ) (Real.toNNReal t) :=
    fun Φ hΦ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← opNorm_eq_l2_opNorm, Real.coe_toNNReal t ht]
      exact hsub Φ hΦ
  obtain ⟨C, hCS, hcov, hcard⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (Real.toNNReal_pos.mpr hε).ne' hball
  refine ⟨C, hCS, fun Φ hΦ ↦ ?_, ?_⟩
  · obtain ⟨Ψ, hΨC, hd⟩ := Set.mem_iUnion₂.mp (hcov.subset_iUnion_closedBall hΦ)
    refine ⟨Ψ, Finset.mem_coe.mp hΨC, ?_⟩
    rwa [Metric.mem_closedBall, dist_eq_norm, ← opNorm_eq_l2_opNorm,
      Real.coe_toNNReal ε hε.le] at hd
  · rwa [finrank_matrix_fin_eq, Real.coe_toNNReal t ht, Real.coe_toNNReal ε hε.le] at hcard

/-- Volumetric covering number bound for the spectral operator-norm closed ball
`{Φ : Matrix (Fin N) (Fin n) ℝ | opNorm Φ ≤ t}` at radius `ε > 0` (Lemma `\ref{cover}`, Eq. (55)).
-/
theorem lem_cover {N n : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    (Metric.coveringNumber (Real.toNNReal ε)
      {Φ : Matrix (Fin N) (Fin n) ℝ | opNorm Φ ≤ t} : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * t / ε) ^ (N * n)) := by
  obtain ⟨C, hCS, hpt, hcard⟩ := exists_finset_opNorm_cover_of_subset
    (S := {Φ : Matrix (Fin N) (Fin n) ℝ | opNorm Φ ≤ t}) ht.le hε (fun _ hΦ ↦ hΦ)
  refine coveringNumber_le_ofReal_of_finset_isCover hCS
    (Metric.IsCover.of_subset_iUnion_closedBall fun Φ hΦ ↦ ?_) hcard
  obtain ⟨Ψ, hΨ, hd⟩ := hpt Φ hΦ
  refine Set.mem_iUnion₂.mpr ⟨Ψ, Finset.mem_coe.mpr hΨ, ?_⟩
  rwa [Metric.mem_closedBall, dist_eq_norm, ← opNorm_eq_l2_opNorm, Real.coe_toNNReal ε hε.le]

end L2OpCover

private lemma exists_finset_frobNorm_cover_image {N n p s : ℕ}
    {S : Set (Matrix (Fin N) (Fin n) ℝ)} {t L_lip ε : ℝ}
    {F : Matrix (Fin N) (Fin n) ℝ → Matrix (Fin p) (Fin s) ℝ}
    (ht : 0 ≤ t) (hS : ∀ Φ ∈ S, opNorm Φ ≤ t) (hL : 0 ≤ L_lip) (hε : 0 < ε)
    (hlip : ∀ Φ₁ ∈ S, ∀ Φ₂ ∈ S, frobNorm (F Φ₁ - F Φ₂) ≤ L_lip * opNorm (Φ₁ - Φ₂)) :
    ∃ C : Finset (Matrix (Fin p) (Fin s) ℝ),
      (C : Set (Matrix (Fin p) (Fin s) ℝ)) ⊆ F '' S ∧
      (∀ M ∈ F '' S, ∃ c ∈ C, frobNorm (M - c) ≤ ε) ∧
      (C.card : ℝ) ≤ (1 + 2 * t * L_lip / ε) ^ (N * n) := by
  let _ : DecidableEq (Matrix (Fin p) (Fin s) ℝ) := Classical.decEq _
  rcases S.eq_empty_or_nonempty with rfl | ⟨Φ₀, hΦ₀⟩
  · refine ⟨∅, by simp, by simp, ?_⟩
    simp only [Finset.card_empty, Nat.cast_zero]; positivity
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · refine ⟨{F Φ₀}, ?_, ?_, by simp⟩
    · intro M hM
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hM
      exact hM ▸ mem_image_of_mem F hΦ₀
    · rintro _ ⟨Φ, hΦ, rfl⟩
      refine ⟨F Φ₀, Finset.mem_singleton_self _, ?_⟩
      have h0 := hlip Φ hΦ Φ₀ hΦ₀
      rw [zero_mul] at h0
      exact h0.trans hε.le
  · obtain ⟨N₀, hN₀_sub, hN₀_cov, hN₀_card⟩ :=
      exists_finset_opNorm_cover_of_subset ht (div_pos hε hL_pos) hS
    refine ⟨N₀.image F, ?_, ?_, ?_⟩
    · intro M hM
      obtain ⟨Φ, hΦ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM)
      exact mem_image_of_mem F (hN₀_sub hΦ)
    · rintro _ ⟨Φ, hΦ, rfl⟩
      obtain ⟨Ψ, hΨ, hd⟩ := hN₀_cov Φ hΦ
      refine ⟨F Ψ, Finset.mem_image_of_mem _ hΨ, ?_⟩
      exact (hlip Φ hΦ Ψ (hN₀_sub hΨ)).trans
        ((mul_le_mul_of_nonneg_left hd hL_pos.le).trans_eq (mul_div_cancel₀ ε hL_pos.ne'))
    · have hratio : 1 + 2 * t / (ε / L_lip) = 1 + 2 * t * L_lip / ε := by
        have := hL_pos.ne'; field_simp
      rw [hratio] at hN₀_card
      exact (Nat.cast_le.mpr Finset.card_image_le).trans hN₀_card

section FrobeniusCover

open scoped Matrix.Norms.Frobenius

/-- Frobenius covering number bound for the image `F '' S` of an `opNorm`-bounded set
`S ⊆ Matrix (Fin N) (Fin n) ℝ` (`∀ Φ ∈ S, opNorm Φ ≤ t`, `0 < t`) under an `L_lip`-Lipschitz map
`F : Matrix (Fin N) (Fin n) ℝ → Matrix (Fin p) (Fin s) ℝ` (`0 ≤ L_lip`, `0 < ε`). -/
theorem coveringNumber_image_opNorm_ball_frobNorm_le {N n p s : ℕ}
    {S : Set (Matrix (Fin N) (Fin n) ℝ)} {t L_lip ε : ℝ}
    {F : Matrix (Fin N) (Fin n) ℝ → Matrix (Fin p) (Fin s) ℝ}
    (ht : 0 < t) (hS : ∀ Φ ∈ S, opNorm Φ ≤ t) (hL : 0 ≤ L_lip) (hε : 0 < ε)
    (hlip : ∀ Φ₁ ∈ S, ∀ Φ₂ ∈ S, frobNorm (F Φ₁ - F Φ₂) ≤ L_lip * opNorm (Φ₁ - Φ₂)) :
    (Metric.coveringNumber (Real.toNNReal ε) (F '' S) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 2 * t * L_lip / ε) ^ (N * n)) := by
  obtain ⟨C, hCS, hpt, hcard⟩ := exists_finset_frobNorm_cover_image ht.le hS hL hε hlip
  refine coveringNumber_le_ofReal_of_finset_isCover hCS
    (Metric.IsCover.of_subset_iUnion_closedBall fun M hM ↦ ?_) hcard
  obtain ⟨c, hc, hd⟩ := hpt M hM
  refine Set.mem_iUnion₂.mpr ⟨c, Finset.mem_coe.mpr hc, ?_⟩
  rwa [Metric.mem_closedBall, dist_eq_norm, ← frobNorm_eq_frobenius_norm, Real.coe_toNNReal ε hε.le]

end FrobeniusCover

end CoveringNumbers

/-! ### 3. Tightened `(1 / 10)`-Adic Multiscale Chaining with Constant `2` -/

section RadicChaining

private def descend {α : Type*} (par : ℕ → α → α) : ℕ → ℕ → α → α
  | 0, _, x => x
  | k + 1, j, x => if k + 1 ≤ j then x else descend par k j (par (k + 1) x)

private lemma descend_self {α : Type*} (par : ℕ → α → α) (K : ℕ) (x : α) :
    descend par K K x = x := by cases K <;> simp [descend]

private lemma descend_eq_par_succ {α : Type*} (par : ℕ → α → α) {K j : ℕ} (hj : j < K) (x : α) :
    descend par K j x = par (j + 1) (descend par K (j + 1) x) := by
  induction K generalizing x with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    have hnot : ¬ k + 1 ≤ j := by omega
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · simp [descend, hnot, descend_self]
    · have hnot2 : ¬ k + 1 ≤ j + 1 := by omega
      simp only [descend, hnot, hnot2, ↓reduceIte]; exact ih hlt (par (k + 1) x)

private lemma descend_mem {α : Type*} {C : ℕ → Finset α} {par : ℕ → α → α} {K : ℕ}
    (hpar : ∀ m < K, ∀ c ∈ C (m + 1), par (m + 1) c ∈ C m) {x : α} (hx : x ∈ C K)
    {j : ℕ} (hj : j ≤ K) : descend par K j x ∈ C j := by
  induction K generalizing x with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; exact hx
  | succ k ih =>
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simpa [descend_self] using hx
    · have hnot : ¬ k + 1 ≤ j := by omega
      simp only [descend, hnot, ↓reduceIte]
      exact ih (fun m hm ↦ hpar m (Nat.lt_succ_of_lt hm))
        (hpar k (Nat.lt_succ_self k) x hx) (Nat.le_of_lt_succ hlt)

private def matRadSum {p s : ℕ} (σ : Fin s × Fin p → ℤˣ) (M : Matrix (Fin p) (Fin s) ℝ) : ℝ :=
  ∑ i : Fin s, ∑ k : Fin p, ((σ (i, k) : ℤ) : ℝ) * M k i

private lemma matRadSum_zero {p s : ℕ} (σ : Fin s × Fin p → ℤˣ) :
    matRadSum σ (0 : Matrix (Fin p) (Fin s) ℝ) = 0 := by simp [matRadSum]

private lemma matRadSum_sub {p s : ℕ} (σ : Fin s × Fin p → ℤˣ)
    (M₁ M₂ : Matrix (Fin p) (Fin s) ℝ) :
    matRadSum σ (M₁ - M₂) = matRadSum σ M₁ - matRadSum σ M₂ := by
  simp only [matRadSum, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma expect_sup'_matRadSum_le {p s : ℕ} {S : Finset (Matrix (Fin p) (Fin s) ℝ)}
    (hS : S.Nonempty) {R : ℝ} (hR : 0 ≤ R) (hbd : ∀ M ∈ S, frobNorm M ≤ R) :
    (𝔼 σ : Fin s × Fin p → ℤˣ, S.sup' hS (fun M ↦ matRadSum σ M)) ≤
      R * √(2 * Real.log S.card) := by
  let _ : DecidableEq (Fin s × Fin p → ℝ) := Classical.decEq _
  let emb (M : Matrix (Fin p) (Fin s) ℝ) (q : Fin s × Fin p) : ℝ := M q.2 q.1
  let A : Finset (Fin s × Fin p → ℝ) := S.image emb
  have hA : A.Nonempty := hS.image emb
  have heq : ∀ σ : Fin s × Fin p → ℤˣ, S.sup' hS (fun M ↦ matRadSum σ M) =
      A.sup' hA (fun a ↦ ∑ q : Fin s × Fin p, ((σ q : ℤ) : ℝ) * a q) := fun σ ↦ by
    rw [Finset.sup'_image]; refine Finset.sup'_congr hS rfl fun M _ ↦ ?_
    exact (Fintype.sum_prod_type (fun q : Fin s × Fin p ↦ ((σ q : ℤ) : ℝ) * M q.2 q.1)).symm
  have hnorm : ∀ a ∈ A, √(∑ q : Fin s × Fin p, (a q) ^ 2) ≤ R := by
    intro a ha; obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp ha
    rw [show (∑ q : Fin s × Fin p, (emb M q) ^ 2) = ∑ k : Fin p, ∑ i : Fin s, M k i ^ 2 by
      rw [Fintype.sum_prod_type, Finset.sum_comm], ← frobNorm_def]
    exact hbd M hM
  have hlog : Real.log A.card ≤ Real.log S.card :=
    Real.log_le_log (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_le.mpr Finset.card_image_le)
  simp_rw [heq]
  exact (ProbabilityTheory.expect_sup'_sum_rademacher_le hA hR hnorm).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog zero_le_two)) hR)

private lemma log_ten_bounds : 1 ≤ Real.log 10 ∧ √(2 * Real.log 10) ≤ 43 / 20 := by
  have hexp_lt : Real.exp 1 < 10 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : 1 ≤ Real.log 10 := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp_lt.le
  have hlog3 : 3 * Real.log 10 ≤ 10 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) (by norm_num : (10 : ℝ) ^ 3 ≤ 2 ^ 10)
  have hlog2 : Real.log 2 < 69315 / 100000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  exact ⟨h1, Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩⟩

private lemma add_four_le_four_pow_succ (d : ℕ) : d + 4 ≤ 4 ^ (d + 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h1 : 1 ≤ 4 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
    calc d + 1 + 4 ≤ 4 ^ (d + 1) + 1 := by omega
      _ ≤ 4 * 4 ^ (d + 1) := by omega
      _ = 4 ^ (d + 2) := (pow_succ' 4 (d + 1)).symm

private lemma sum_fifth_pow_le (K : ℕ) :
    (∑ d ∈ Finset.range K, (1 / 5 : ℝ) ^ d) ≤ 5 / 4 := by
  induction K with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_zero, show (∑ x ∈ Finset.range k, (1 / 5 : ℝ) ^ (x + 1)) =
      (1 / 5 : ℝ) * ∑ x ∈ Finset.range k, (1 / 5 : ℝ) ^ x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ pow_succ' _ x]
    linarith

private lemma two_mul_log_one_add_ten_mul_le {A : ℝ} (hA : 0 ≤ A) :
    2 * Real.log (1 + 10 * A) ≤ (32 / 11 : ℝ) * (1 + Real.log (1 + A)) := by
  let x : ℝ := 1 + A
  have hx : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have h10x : 1 ≤ 10 * x - 9 := by linarith
  have h10x_pos : 0 < 10 * x - 9 := by linarith
  let t₁ : ℝ := (8 / 55 : ℝ) * (10 * x - 9) / x
  let t₂ : ℝ := (72 / 25 : ℝ) / x
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; positivity
  have hsum_t : 11 * (t₁ - 1) + 5 * (t₂ - 1) = 0 := by
    dsimp [t₁, t₂]; have := hx_pos.ne'; field_simp; ring
  have hlog1 : Real.log t₁ ≤ t₁ - 1 := Real.log_le_sub_one_of_pos ht₁_pos
  have hlog2 : Real.log t₂ ≤ t₂ - 1 := Real.log_le_sub_one_of_pos ht₂_pos
  have hcomb : 11 * Real.log t₁ + 5 * Real.log t₂ ≤ 0 := by linarith
  have hlt₁ : Real.log t₁ = Real.log (8 / 55 : ℝ) + Real.log (10 * x - 9) - Real.log x := by
    dsimp [t₁]
    rw [Real.log_div (by positivity) hx_pos.ne', Real.log_mul (by norm_num) h10x_pos.ne']
  have hlt₂ : Real.log t₂ = Real.log (72 / 25 : ℝ) - Real.log x := by
    dsimp [t₂]; rw [Real.log_div (by norm_num) hx_pos.ne']
  have hinv1 : -Real.log (8 / 55 : ℝ) = Real.log (55 / 8 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hinv2 : -Real.log (72 / 25 : ℝ) = Real.log (25 / 72 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hconst_eq : -(11 * Real.log (8 / 55 : ℝ) + 5 * Real.log (72 / 25 : ℝ)) =
      Real.log ((55 / 8 : ℝ) ^ 11 * (25 / 72 : ℝ) ^ 5) := by
    calc -(11 * Real.log (8 / 55 : ℝ) + 5 * Real.log (72 / 25 : ℝ))
      _ = 11 * (-Real.log (8 / 55 : ℝ)) + 5 * (-Real.log (72 / 25 : ℝ)) := by ring
      _ = 11 * Real.log (55 / 8 : ℝ) + 5 * Real.log (25 / 72 : ℝ) := by rw [hinv1, hinv2]
      _ = Real.log ((55 / 8 : ℝ) ^ 11 * (25 / 72 : ℝ) ^ 5) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
  have hexp_ge : (271 / 100 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hnum_le : (55 / 8 : ℝ) ^ 11 * (25 / 72 : ℝ) ^ 5 ≤ (271 / 100 : ℝ) ^ 16 := by norm_num
  have hpow_le : (271 / 100 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 :=
    pow_le_pow_left₀ (by norm_num) hexp_ge 16
  have hconst_le : Real.log ((55 / 8 : ℝ) ^ 11 * (25 / 72 : ℝ) ^ 5) ≤ 16 :=
    (Real.log_le_log (by positivity) (hnum_le.trans hpow_le)).trans_eq
      (by rw [Real.log_pow, Real.log_exp]; ring)
  have hx_eq : 10 * x - 9 = 1 + 10 * A := by dsimp [x]; ring
  rw [hlt₁, hlt₂, hx_eq] at hcomb
  dsimp [x] at hcomb
  linarith

private lemma two_mul_log_one_add_hundred_mul_le {A : ℝ} (hA : 0 ≤ A) :
    2 * Real.log (1 + 100 * A) ≤ 6 * (1 + Real.log (1 + A)) := by
  have hpoly : 1 + 100 * A ≤ 20 * (1 + A) ^ 3 := by
    nlinarith [sq_nonneg (A - 1 / 3), pow_nonneg hA 3]
  have hexp_ge : (2718 / 1000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h20 : (20 : ℝ) ≤ Real.exp 1 ^ 3 :=
    le_trans (by norm_num : (20 : ℝ) ≤ (2718 / 1000) ^ 3)
      (pow_le_pow_left₀ (by norm_num) hexp_ge 3)
  have harg : 1 + 100 * A ≤ (Real.exp 1 * (1 + A)) ^ 3 :=
    hpoly.trans ((mul_le_mul_of_nonneg_right h20 (by positivity)).trans_eq (mul_pow _ _ 3).symm)
  have hlog := (Real.log_le_log (by positivity) harg).trans_eq
    (by rw [Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp])
  push_cast at hlog
  linarith

private lemma sum_tail_tenth_sqrt_le (K : ℕ) :
    (∑ d ∈ Finset.range K, (1 / 10 : ℝ) ^ (d + 2) * √((d + 2 + 1 : ℕ) : ℝ)) ≤
      87 / 5000 + 1 / 400 := by
  let maj : ℕ → ℝ
    | 0 => 87 / 5000
    | j + 1 => (1 / 500 : ℝ) * (1 / 5 : ℝ) ^ j
  have hmaj_nn : ∀ d, 0 ≤ maj d := fun d ↦ by
    match d with
    | 0 => norm_num [maj]
    | j + 1 => dsimp [maj]; positivity
  have hterm_le : ∀ d, (1 / 10 : ℝ) ^ (d + 2) * √((d + 2 + 1 : ℕ) : ℝ) ≤ maj d := fun d ↦ by
    match d with
    | 0 =>
      have hsq : √(3 : ℝ) ≤ 87 / 50 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
      dsimp [maj]; norm_num; linarith
    | j + 1 =>
      dsimp [maj]
      have hnat : j + 1 + 2 + 1 ≤ 4 ^ (j + 1) := by
        simpa only [Nat.add_assoc] using add_four_le_four_pow_succ j
      have hpow_nat : ((j + 1 + 2 + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by
        refine (Nat.cast_le.mpr hnat).trans_eq ?_
        push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, hpow_nat⟩)
        (by positivity)).trans_eq ?_
      rw [show (1 / 10 : ℝ) ^ (j + 1 + 2) * (2 : ℝ) ^ (j + 1) =
        (1 / 500 : ℝ) * ((1 / 10 : ℝ) * 2) ^ j by simp only [pow_add, mul_pow]; ring]
      norm_num
  calc (∑ d ∈ Finset.range K, (1 / 10 : ℝ) ^ (d + 2) * √((d + 2 + 1 : ℕ) : ℝ))
    _ ≤ ∑ d ∈ Finset.range (K + 1), maj d := (Finset.sum_le_sum fun d _ ↦ hterm_le d).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right K 1))
            (fun d _ _ ↦ hmaj_nn d))
    _ = maj 0 + ∑ j ∈ Finset.range K, maj (j + 1) := by
        rw [Finset.sum_range_succ', add_comm]
    _ = 87 / 5000 + (1 / 500 : ℝ) * ∑ j ∈ Finset.range K, (1 / 5 : ℝ) ^ j := by
        dsimp [maj]; rw [← Finset.mul_sum]
    _ ≤ 87 / 5000 + 1 / 400 := by linarith [sum_fifth_pow_le K]

private lemma radic_entropy_sum_le {A_ratio : ℝ} (hA : 0 ≤ A_ratio) (K : ℕ) :
    (∑ m ∈ Finset.range K,
        (1 / 10 : ℝ) ^ m * √(2 * Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1)))) ≤
      2 * √(Real.log (Real.exp 1 * (1 + A_ratio))) := by
  obtain ⟨hlog10_ge_one, hsqrt_2log10⟩ := log_ten_bounds
  let L_val : ℝ := Real.log (1 + A_ratio)
  have hL_nn : 0 ≤ L_val := Real.log_nonneg (by linarith)
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  let term (m : ℕ) : ℝ :=
    (1 / 10 : ℝ) ^ m * √(2 * Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1)))
  have hterm_nn : ∀ m, 0 ≤ term m := fun m ↦ by dsimp [term]; positivity
  have hm0 : term 0 ≤ (1706 / 1000 : ℝ) * √(1 + L_val) := by
    have h0 : A_ratio / (1 / 10 : ℝ) ^ 1 = 10 * A_ratio := by ring
    have hsq32 : √(32 / 11 : ℝ) ≤ 1706 / 1000 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    dsimp [term]
    rw [pow_zero, one_mul, h0]
    exact (Real.sqrt_le_sqrt (two_mul_log_one_add_ten_mul_le hA)).trans
      ((Real.sqrt_mul (by positivity) _).trans_le
        (mul_le_mul_of_nonneg_right hsq32 (Real.sqrt_nonneg _)))
  have hm1 : term 1 ≤ (245 / 1000 : ℝ) * √(1 + L_val) := by
    have h1 : A_ratio / (1 / 10 : ℝ) ^ 2 = 100 * A_ratio := by ring
    have hsq6 : (1 / 10 : ℝ) * √(6 : ℝ) ≤ 245 / 1000 := by
      have h6 : √(6 : ℝ) ≤ 245 / 100 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
      linarith
    dsimp [term]
    rw [pow_one, h1]
    calc (1 / 10 : ℝ) * √(2 * Real.log (1 + 100 * A_ratio))
      _ ≤ (1 / 10 : ℝ) * (√(6 : ℝ) * √(1 + L_val)) :=
          mul_le_mul_of_nonneg_left
            ((Real.sqrt_le_sqrt (two_mul_log_one_add_hundred_mul_le hA)).trans_eq
              (Real.sqrt_mul (by positivity) _)) (by positivity)
      _ = ((1 / 10 : ℝ) * √(6 : ℝ)) * √(1 + L_val) := by ring
      _ ≤ (245 / 1000 : ℝ) * √(1 + L_val) :=
          mul_le_mul_of_nonneg_right hsq6 (Real.sqrt_nonneg _)
  have hterm_gen : ∀ m : ℕ,
      √(2 * Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1))) ≤
        √(2 * Real.log 10) * √((m + 1 : ℕ) : ℝ) * √(1 + L_val) := fun m ↦ by
    have hpow_ge : (1 : ℝ) ≤ (10 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    have harg_le : 1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1) ≤ (1 + A_ratio) * (10 : ℝ) ^ (m + 1) := by
      rw [one_div, inv_pow, div_inv_eq_mul]; nlinarith
    have hlog_le : Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1)) ≤
        L_val + ((m + 1 : ℕ) : ℝ) * Real.log 10 :=
      (Real.log_le_log (by positivity) harg_le).trans_eq
        (by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow])
    have hm_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hBm_ge : 1 ≤ ((m + 1 : ℕ) : ℝ) * Real.log 10 := by nlinarith
    calc √(2 * Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1)))
      _ ≤ √((2 * Real.log 10) * ((m + 1 : ℕ) : ℝ) * (1 + L_val)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = √(2 * Real.log 10) * √((m + 1 : ℕ) : ℝ) * √(1 + L_val) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have htail : (∑ d ∈ Finset.range K, term (d + 2)) ≤ (43 / 1000 : ℝ) * √(1 + L_val) := by
    calc (∑ d ∈ Finset.range K, term (d + 2))
      _ ≤ (√(2 * Real.log 10) *
            ∑ d ∈ Finset.range K, (1 / 10 : ℝ) ^ (d + 2) * √((d + 2 + 1 : ℕ) : ℝ)) *
            √(1 + L_val) :=
          (Finset.sum_le_sum fun d _ ↦
            mul_le_mul_of_nonneg_left (hterm_gen (d + 2)) (by positivity)).trans_eq
            (by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ ≤ ((43 / 20 : ℝ) * (87 / 5000 + 1 / 400)) * √(1 + L_val) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsqrt_2log10 (sum_tail_tenth_sqrt_le K)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
            (Real.sqrt_nonneg _)
      _ ≤ (43 / 1000 : ℝ) * √(1 + L_val) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  calc (∑ m ∈ Finset.range K, term m)
    _ ≤ ∑ m ∈ Finset.range (K + 2), term m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right K 2))
          (fun m _ _ ↦ hterm_nn m)
    _ = term 0 + (term 1 + ∑ d ∈ Finset.range K, term (d + 2)) := by
        rw [Finset.sum_range_succ', add_comm _ (term 0), Finset.sum_range_succ',
          add_comm _ (term 1)]
    _ ≤ (1706 / 1000 + 245 / 1000 + 43 / 1000 : ℝ) * √(1 + L_val) := by linarith
    _ ≤ 2 * √(1 + L_val) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

private lemma expect_sup'_image_finset_le {N n p s : ℕ}
    {S : Set (Matrix (Fin N) (Fin n) ℝ)} {β R L_lip : ℝ}
    {F : Matrix (Fin N) (Fin n) ℝ → Matrix (Fin p) (Fin s) ℝ}
    (hβ : 0 < β) (hS : ∀ Φ ∈ S, opNorm Φ ≤ √β)
    (hR : 0 < R) (hbdd : ∀ Φ ∈ S, frobNorm (F Φ) ≤ R)
    (hL : 0 ≤ L_lip)
    (hlip : ∀ Φ₁ ∈ S, ∀ Φ₂ ∈ S, frobNorm (F Φ₁ - F Φ₂) ≤ L_lip * opNorm (Φ₁ - Φ₂))
    {Mfin : Finset (Matrix (Fin p) (Fin s) ℝ)} (hMfin : Mfin.Nonempty)
    (hsub : (Mfin : Set (Matrix (Fin p) (Fin s) ℝ)) ⊆ F '' S) :
    (𝔼 σ : Fin s × Fin p → ℤˣ, Mfin.sup' hMfin (fun M ↦ matRadSum σ M)) ≤
      2 * R * √((N * n : ℕ) : ℝ) * √(Real.log (Real.exp 1 * (1 + 2 * √β * L_lip / R))) := by
  let _ : DecidableEq (Matrix (Fin p) (Fin s) ℝ) := Classical.decEq _
  let 𝓜 := F '' S
  let A_ratio : ℝ := 2 * √β * L_lip / R
  have hA_nn : 0 ≤ A_ratio := by positivity
  let ε_sc (j : ℕ) : ℝ := R * (1 / 10 : ℝ) ^ j
  have hε_pos : ∀ j, 0 < ε_sc j := fun j ↦ by dsimp [ε_sc]; positivity
  choose C_pos hC_sub hC_cov hC_card using fun m : ℕ ↦
    exists_finset_frobNorm_cover_image (Real.sqrt_nonneg β) hS hL (hε_pos (m + 1)) hlip
  let C : ℕ → Finset (Matrix (Fin p) (Fin s) ℝ) := fun j ↦ Nat.casesOn j {0} C_pos
  have hC_all_cov : ∀ j : ℕ, ∀ M ∈ 𝓜, ∃ c ∈ C j, frobNorm (M - c) ≤ ε_sc j := fun j M hM ↦ by
    cases j with
    | zero =>
      obtain ⟨Φ, hΦ, rfl⟩ := hM
      exact ⟨0, Finset.mem_singleton_self 0, by simpa [ε_sc] using hbdd Φ hΦ⟩
    | succ m => exact hC_cov m M hM
  have hex_par : ∀ (m : ℕ) (M : Matrix (Fin p) (Fin s) ℝ),
      ∃ q : Matrix (Fin p) (Fin s) ℝ, M ∈ 𝓜 → q ∈ C m ∧ frobNorm (M - q) ≤ ε_sc m := fun m M ↦ by
    by_cases hM : M ∈ 𝓜
    · obtain ⟨q, hq, hd⟩ := hC_all_cov m M hM; exact ⟨q, fun _ ↦ ⟨hq, hd⟩⟩
    · exact ⟨0, fun h ↦ absurd h hM⟩
  choose par_m hpar_m using hex_par
  let par : ℕ → Matrix (Fin p) (Fin s) ℝ → Matrix (Fin p) (Fin s) ℝ :=
    fun j ↦ Nat.casesOn j (fun _ ↦ 0) par_m
  have hpar_prop : ∀ m : ℕ, ∀ c ∈ C (m + 1),
      par (m + 1) c ∈ C m ∧ frobNorm (c - par (m + 1) c) ≤ ε_sc m :=
    fun m c hc ↦ hpar_m m c (hC_sub m hc)
  have ⟨M₀, hM₀_fin⟩ := hMfin
  have hC_ne : ∀ m : ℕ, (C (m + 1)).Nonempty := fun m ↦
    let ⟨c, hc, _⟩ := hC_cov m M₀ (hsub hM₀_fin); ⟨c, hc⟩
  let Δ_set (m : ℕ) : Finset (Matrix (Fin p) (Fin s) ℝ) :=
    (C (m + 1)).image (fun c ↦ c - par (m + 1) c)
  have hΔ_ne : ∀ m : ℕ, (Δ_set m).Nonempty := fun m ↦ (hC_ne m).image _
  let B_target : ℝ :=
    2 * R * √((N * n : ℕ) : ℝ) * √(Real.log (Real.exp 1 * (1 + A_ratio)))
  have hstep_K : ∀ K : ℕ,
      (𝔼 σ : Fin s × Fin p → ℤˣ, Mfin.sup' hMfin (fun M ↦ matRadSum σ M)) ≤
        B_target + R * √(2 * Real.log Mfin.card) * (1 / 10 : ℝ) ^ K := fun K ↦ by
    have hex_top : ∀ M : Matrix (Fin p) (Fin s) ℝ,
        ∃ c : Matrix (Fin p) (Fin s) ℝ, M ∈ Mfin → c ∈ C K ∧ frobNorm (M - c) ≤ ε_sc K :=
      fun M ↦ by
        by_cases hM : M ∈ Mfin
        · obtain ⟨c, hc, hd⟩ := hC_all_cov K M (hsub hM); exact ⟨c, fun _ ↦ ⟨hc, hd⟩⟩
        · exact ⟨0, fun h ↦ absurd h hM⟩
    choose π_top hπ_top using hex_top
    let rem_set : Finset (Matrix (Fin p) (Fin s) ℝ) := Mfin.image (fun M ↦ M - π_top M)
    have hrem_ne : rem_set.Nonempty := hMfin.image _
    have hpt_tel : ∀ (σ : Fin s × Fin p → ℤˣ) (M : Matrix (Fin p) (Fin s) ℝ), M ∈ Mfin →
        matRadSum σ M ≤
          (∑ m ∈ Finset.range K, (Δ_set m).sup' (hΔ_ne m) (fun D ↦ matRadSum σ D)) +
            rem_set.sup' hrem_ne (fun D ↦ matRadSum σ D) := fun σ M hM ↦ by
      have hu0 : descend par K 0 (π_top M) = 0 := Finset.mem_singleton.mp
        (descend_mem (fun l _ c hc ↦ (hpar_prop l c hc).1) (hπ_top M hM).1 (Nat.zero_le K))
      have htel := Finset.sum_range_sub (fun j ↦ matRadSum σ (descend par K j (π_top M))) K
      rw [descend_self par K (π_top M), hu0, matRadSum_zero, sub_zero] at htel
      have hsplit : matRadSum σ M =
          (∑ m ∈ Finset.range K,
            (matRadSum σ (descend par K (m + 1) (π_top M)) -
              matRadSum σ (descend par K m (π_top M)))) +
            matRadSum σ (M - π_top M) := by rw [htel, matRadSum_sub]; ring
      rw [hsplit]
      refine add_le_add (Finset.sum_le_sum fun m hm ↦ ?_)
        (Finset.le_sup' (fun D ↦ matRadSum σ D)
          (Finset.mem_image_of_mem (fun M' ↦ M' - π_top M') hM))
      have hlt : m < K := Finset.mem_range.mp hm
      rw [descend_eq_par_succ par hlt (π_top M), ← matRadSum_sub]
      exact Finset.le_sup' (fun D ↦ matRadSum σ D)
        (Finset.mem_image_of_mem (fun c ↦ c - par (m + 1) c)
          (descend_mem (fun l _ c hc ↦ (hpar_prop l c hc).1) (hπ_top M hM).1
            (Nat.succ_le_of_lt hlt)))
    have hexp_le := Finset.expect_le_expect (s := Finset.univ) fun σ _ ↦
      Finset.sup'_le hMfin _ (hpt_tel σ)
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm] at hexp_le
    have hrem_bd : (𝔼 σ : Fin s × Fin p → ℤˣ, rem_set.sup' hrem_ne (fun D ↦ matRadSum σ D)) ≤
        R * √(2 * Real.log Mfin.card) * (1 / 10 : ℝ) ^ K := by
      have hm1 := expect_sup'_matRadSum_le hrem_ne (hε_pos K).le fun D hD ↦ by
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hD; exact (hπ_top M hM).2
      have hlog : Real.log rem_set.card ≤ Real.log Mfin.card :=
        Real.log_le_log (Nat.cast_pos.mpr hrem_ne.card_pos) (Nat.cast_le.mpr Finset.card_image_le)
      exact (hm1.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog zero_le_two)) (hε_pos K).le)).trans_eq
        (by dsimp [ε_sc]; ring)
    have hstep_bd : ∀ m ∈ Finset.range K,
        (𝔼 σ : Fin s × Fin p → ℤˣ, (Δ_set m).sup' (hΔ_ne m) (fun D ↦ matRadSum σ D)) ≤
          R * √((N * n : ℕ) : ℝ) *
            ((1 / 10 : ℝ) ^ m * √(2 * Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1)))) :=
      fun m _ ↦ by
        have hm1 := expect_sup'_matRadSum_le (hΔ_ne m) (hε_pos m).le fun D hD ↦ by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hD; exact (hpar_prop m c hc).2
        have hcard_Δ : ((Δ_set m).card : ℝ) ≤
            (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1)) ^ (N * n) := by
          have hc2 := hC_card m
          have hrat : 2 * √β * L_lip / ε_sc (m + 1) = A_ratio / (1 / 10 : ℝ) ^ (m + 1) := by
            dsimp [A_ratio, ε_sc]; have := hR.ne'; field_simp
          rw [hrat] at hc2; exact (Nat.cast_le.mpr Finset.card_image_le).trans hc2
        have hlog_Δ : Real.log ((Δ_set m).card : ℝ) ≤
            ((N * n : ℕ) : ℝ) * Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1)) :=
          (Real.log_le_log (Nat.cast_pos.mpr (hΔ_ne m).card_pos) hcard_Δ).trans_eq
            (Real.log_pow _ _)
        refine (hm1.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_Δ zero_le_two))
          (hε_pos m).le)).trans_eq ?_
        dsimp [ε_sc]
        rw [show 2 * (((N * n : ℕ) : ℝ) * Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1))) =
            ((N * n : ℕ) : ℝ) * (2 * Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1))) by ring,
          Real.sqrt_mul (Nat.cast_nonneg _)]
        ring
    have hsum_bd :
        (∑ m ∈ Finset.range K,
          𝔼 σ : Fin s × Fin p → ℤˣ, (Δ_set m).sup' (hΔ_ne m) (fun D ↦ matRadSum σ D)) ≤
          B_target := by
      calc (∑ m ∈ Finset.range K, _)
        _ ≤ R * √((N * n : ℕ) : ℝ) * ∑ m ∈ Finset.range K,
              (1 / 10 : ℝ) ^ m * √(2 * Real.log (1 + A_ratio / (1 / 10 : ℝ) ^ (m + 1))) :=
            (Finset.sum_le_sum hstep_bd).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ R * √((N * n : ℕ) : ℝ) * (2 * √(Real.log (Real.exp 1 * (1 + A_ratio)))) :=
            mul_le_mul_of_nonneg_left (radic_entropy_sum_le hA_nn K) (by positivity)
        _ = B_target := by dsimp [B_target]; ring
    exact hexp_le.trans (add_le_add hsum_bd hrem_bd)
  have htend : Tendsto (fun K : ℕ ↦ B_target + R * √(2 * Real.log Mfin.card) * (1 / 10 : ℝ) ^ K)
      atTop (𝓝 (B_target + R * √(2 * Real.log Mfin.card) * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)).const_mul _)
  rw [mul_zero, add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hstep_K)

/-- Multiscale `(1 / 10)`-adic chaining upper bound with constant `2` for the expected matrix
Rademacher supremum over the image `F '' S` of an `opNorm`-bounded set
`S ⊆ Matrix (Fin N) (Fin n) ℝ` (`∀ Φ ∈ S, opNorm Φ ≤ √β`, `0 < β`) under a Frobenius-bounded
(`∀ Φ ∈ S, frobNorm (F Φ) ≤ R`, `0 < R`) and `L_lip`-Lipschitz map `F` (`0 ≤ L_lip`). -/
theorem radic_chaining_image_opNorm_ball_frobNorm_le {N n p s : ℕ}
    {S : Set (Matrix (Fin N) (Fin n) ℝ)} {β R L_lip : ℝ}
    {F : Matrix (Fin N) (Fin n) ℝ → Matrix (Fin p) (Fin s) ℝ}
    (hβ : 0 < β) (hS : ∀ Φ ∈ S, opNorm Φ ≤ √β)
    (hR : 0 < R) (hbdd : ∀ Φ ∈ S, frobNorm (F Φ) ≤ R)
    (hL : 0 ≤ L_lip)
    (hlip : ∀ Φ₁ ∈ S, ∀ Φ₂ ∈ S, frobNorm (F Φ₁ - F Φ₂) ≤ L_lip * opNorm (Φ₁ - Φ₂)) :
    (𝔼 σ : Fin s × Fin p → ℤˣ,
      sSup ((fun M : Matrix (Fin p) (Fin s) ℝ ↦
        ∑ i : Fin s, ∑ k : Fin p, ((σ (i, k) : ℤ) : ℝ) * M k i) '' (F '' S))) ≤
      2 * R * √((N * n : ℕ) : ℝ) * √(Real.log (Real.exp 1 * (1 + 2 * √β * L_lip / R))) := by
  let _ : DecidableEq (Matrix (Fin p) (Fin s) ℝ) := Classical.decEq _
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [image_empty, Real.sSup_empty, Finset.expect_const_zero]
    positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ σ : Fin s × Fin p → ℤˣ, ∃ M ∈ F '' S,
      sSup ((fun M' ↦ matRadSum σ M') '' (F '' S)) - η < matRadSum σ M := fun σ ↦ by
    obtain ⟨_, ⟨M, hM, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((hne.image F).image (fun M' ↦ matRadSum σ M')) (sub_lt_self _ hη)
    exact ⟨M, hM, hlt⟩
  choose M_opt hM_mem hM_lt using hex
  let Mfin : Finset (Matrix (Fin p) (Fin s) ℝ) := Finset.univ.image M_opt
  have hMfin_ne : Mfin.Nonempty := Finset.univ_nonempty.image M_opt
  have hMfin_sub : (Mfin : Set (Matrix (Fin p) (Fin s) ℝ)) ⊆ F '' S := by
    intro M hM; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM); exact hM_mem σ
  have hfin_bd :=
    expect_sup'_image_finset_le hβ hS hR hbdd hL hlip hMfin_ne hMfin_sub
  have hlhs :
      (𝔼 σ : Fin s × Fin p → ℤˣ,
        sSup ((fun M' ↦ matRadSum σ M') '' (F '' S))) - η ≤
        𝔼 σ : Fin s × Fin p → ℤˣ, Mfin.sup' hMfin_ne (fun M ↦ matRadSum σ M) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin s × Fin p → ℤˣ)))
      Finset.univ_nonempty η, ← Finset.expect_sub_distrib]
    exact Finset.expect_le_expect fun σ _ ↦ (hM_lt σ).le.trans
      (Finset.le_sup' (fun M ↦ matRadSum σ M) (Finset.mem_image_of_mem M_opt (Finset.mem_univ σ)))
  change (𝔼 σ : Fin s × Fin p → ℤˣ, sSup ((fun M' ↦ matRadSum σ M') '' (F '' S))) ≤ _ + η
  linarith

/-- Multiscale `(1 / 10)`-adic chaining upper bound with constant `2` for the expected vector
Rademacher supremum over the image `G '' S` of an `opNorm`-bounded set
`S ⊆ Matrix (Fin N) (Fin n) ℝ` (`∀ Φ ∈ S, opNorm Φ ≤ √β`, `0 < β`) under an Euclidean-bounded
(`√(∑ i, G Φ i ^ 2) ≤ R`, `0 < R`) and `L_lip`-Lipschitz map `G : Matrix (Fin N) (Fin n) ℝ →
Fin s → ℝ`. -/
theorem radic_chaining_image_opNorm_ball_vec_le {N n s : ℕ}
    {S : Set (Matrix (Fin N) (Fin n) ℝ)} {β R L_lip : ℝ}
    {G : Matrix (Fin N) (Fin n) ℝ → Fin s → ℝ}
    (hβ : 0 < β) (hS : ∀ Φ ∈ S, opNorm Φ ≤ √β)
    (hR : 0 < R) (hbdd : ∀ Φ ∈ S, √(∑ i : Fin s, G Φ i ^ 2) ≤ R)
    (hL : 0 ≤ L_lip)
    (hlip : ∀ Φ₁ ∈ S, ∀ Φ₂ ∈ S,
      √(∑ i : Fin s, (G Φ₁ i - G Φ₂ i) ^ 2) ≤ L_lip * opNorm (Φ₁ - Φ₂)) :
    (𝔼 ε : Fin s → ℤˣ,
      sSup ((fun v : Fin s → ℝ ↦ ∑ i : Fin s, ((ε i : ℤ) : ℝ) * v i) '' (G '' S))) ≤
      2 * R * √((N * n : ℕ) : ℝ) * √(Real.log (Real.exp 1 * (1 + 2 * √β * L_lip / R))) := by
  let F : Matrix (Fin N) (Fin n) ℝ → Matrix (Fin 1) (Fin s) ℝ :=
    fun Φ ↦ Matrix.of fun _ i ↦ G Φ i
  have hF_bdd : ∀ Φ ∈ S, frobNorm (F Φ) ≤ R := fun Φ hΦ ↦ by
    simpa [F, frobNorm_def] using hbdd Φ hΦ
  have hF_lip : ∀ Φ₁ ∈ S, ∀ Φ₂ ∈ S, frobNorm (F Φ₁ - F Φ₂) ≤ L_lip * opNorm (Φ₁ - Φ₂) :=
    fun Φ₁ hΦ₁ Φ₂ hΦ₂ ↦ by simpa [F, frobNorm_def] using hlip Φ₁ hΦ₁ Φ₂ hΦ₂
  let e : (Fin s → ℤˣ) ≃ (Fin s × Fin 1 → ℤˣ) :=
    Equiv.arrowCongr (Equiv.prodUnique (Fin s) (Fin 1)).symm (Equiv.refl ℤˣ)
  have heq :
      (𝔼 ε : Fin s → ℤˣ,
        sSup ((fun v : Fin s → ℝ ↦ ∑ i : Fin s, ((ε i : ℤ) : ℝ) * v i) '' (G '' S))) =
        𝔼 σ : Fin s × Fin 1 → ℤˣ,
          sSup ((fun M : Matrix (Fin 1) (Fin s) ℝ ↦
            ∑ i : Fin s, ∑ k : Fin 1, ((σ (i, k) : ℤ) : ℝ) * M k i) '' (F '' S)) := by
    refine Fintype.expect_equiv e _ _ fun ε ↦ congrArg sSup ?_
    ext r
    simp only [F, e, mem_image, exists_exists_and_eq_and]
    refine exists_congr fun Φ ↦ and_congr_right fun _ ↦ ?_
    simp [Equiv.arrowCongr_apply, Equiv.prodUnique]
  rw [heq]
  exact radic_chaining_image_opNorm_ball_frobNorm_le hβ hS hR hF_bdd hL hF_lip

end RadicChaining

/-! ### 4. Foucart–Rauhut Lemma C.9 Integral Bound (`L600`) -/

section EntropyIntegral

/-- Foucart–Rauhut Lemma C.9 (`L600`): for `0 < a` and `0 < b`, the function
`t ↦ √(Real.log (1 + b / t))` is interval-integrable on `0..a` and satisfies
`(∫ t in 0..a, √(Real.log (1 + b / t))) ≤ a * √(Real.log (Real.exp 1 * (1 + b / a)))`. -/
theorem integral_sqrt_log_one_add_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t ↦ √(Real.log (1 + b / t))) MeasureTheory.volume 0 a ∧
      (∫ t in (0 : ℝ)..a, √(Real.log (1 + b / t))) ≤
        a * √(Real.log (Real.exp 1 * (1 + b / a))) := by
  let c : ℝ := √(Real.log (Real.exp 1 * (1 + b / a)))
  have hlog_c_eq : Real.log (Real.exp 1 * (1 + b / a)) = 1 + Real.log (1 + b / a) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hlog_ba_nn : 0 ≤ Real.log (1 + b / a) :=
    Real.log_nonneg (by linarith [div_pos hb ha])
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by rw [hlog_c_eq]; linarith)
  have hc_sq : c ^ 2 = 1 + Real.log (1 + b / a) := by
    dsimp [c]; rw [Real.sq_sqrt (by rw [hlog_c_eq]; linarith), hlog_c_eq]
  let h₁ (t : ℝ) : ℝ := Real.log (t + b) - Real.log t
  have hcont_add : Continuous fun t : ℝ ↦ t + b := by fun_prop
  have hint_shift : IntervalIntegrable (fun t ↦ Real.log (t + b)) volume 0 a := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ha.le]
    exact hcont_add.continuousOn.log fun t ht ↦ by dsimp; linarith [ht.1]
  have hint_h₁ : IntervalIntegrable h₁ volume 0 a :=
    hint_shift.sub intervalIntegral.intervalIntegrable_log'
  let F (t : ℝ) : ℝ := (t + b) * Real.log (t + b) - t * Real.log t
  have hF_cont : ContinuousOn F (Set.Icc 0 a) :=
    ((Real.continuous_mul_log.comp hcont_add).sub Real.continuous_mul_log).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo 0 a, HasDerivAt F (h₁ t) t := fun t ht ↦ by
    have hd1 := (Real.hasDerivAt_mul_log (by linarith [ht.1] : t + b ≠ 0)).comp t
      ((hasDerivAt_id t).add_const b)
    have hd2 := Real.hasDerivAt_mul_log ht.1.ne'
    have hd := hd1.sub hd2
    have hval : (Real.log (t + b) + 1) * 1 - (Real.log t + 1) = h₁ t := by dsimp [h₁]; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)
  have hint_h₁_eq : (∫ t in (0 : ℝ)..a, h₁ t) = F a - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hF_cont hF_deriv hint_h₁
  have hint_h₁_le : (∫ t in (0 : ℝ)..a, h₁ t) ≤ a * c ^ 2 := by
    rw [hint_h₁_eq]
    have hFa : F a - F 0 = a * (Real.log (a + b) - Real.log a) +
        b * (Real.log (a + b) - Real.log b) := by dsimp [F]; rw [zero_add]; ring
    have hdiv1 : Real.log (a + b) - Real.log a = Real.log (1 + b / a) := by
      rw [← Real.log_div (by positivity) ha.ne',
        show (a + b) / a = 1 + b / a by field_simp]
    have hdiv2 : Real.log (a + b) - Real.log b = Real.log (1 + a / b) := by
      rw [← Real.log_div (by positivity) hb.ne',
        show (a + b) / b = 1 + a / b by field_simp; ring]
    have hle_ab : b * Real.log (1 + a / b) ≤ a := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a / b)
      have h2 := mul_le_mul_of_nonneg_left h1 hb.le
      calc b * Real.log (1 + a / b)
        _ ≤ b * (1 + a / b - 1) := h2
        _ = a := by have := hb.ne'; field_simp; ring
    rw [hFa, hdiv1, hdiv2, hc_sq]
    linarith
  let maj (t : ℝ) : ℝ := c / 2 + h₁ t / (2 * c)
  have hint_maj : IntervalIntegrable maj volume 0 a :=
    (intervalIntegrable_const (c := c / 2)).add (hint_h₁.div_const (2 * c))
  let g (t : ℝ) : ℝ := √(Real.log (1 + b / t))
  have hg_le_Ioc : ∀ t ∈ Set.Ioc 0 a, g t ≤ maj t := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have heq_log : Real.log (1 + b / t) = h₁ t := by
      dsimp [h₁]
      rw [← Real.log_div (by positivity) ht_pos.ne', show (t + b) / t = 1 + b / t by field_simp]
    have hgt_sq : g t ^ 2 = h₁ t := by
      dsimp [g]
      rw [Real.sq_sqrt (Real.log_nonneg (by linarith [div_pos hb ht_pos])), heq_log]
    have hsq_nn : 0 ≤ (g t - c) ^ 2 := sq_nonneg _
    have hmul : 2 * c * g t ≤ c ^ 2 + h₁ t := by linarith [hgt_sq]
    have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * c)).mpr hmul
    refine hdiv.trans_eq ?_
    dsimp [maj]
    have := hc_pos.ne'
    field_simp
  have hg_meas : Measurable g := by
    dsimp [g]; fun_prop
  have hint_g : IntervalIntegrable g volume 0 a := by
    refine hint_maj.mono_fun' hg_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
    rw [uIoc_of_le ha.le] at ht
    dsimp only [g]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hg_le_Ioc t ht
  refine ⟨hint_g, ?_⟩
  have hmono : (∫ t in (0 : ℝ)..a, g t) ≤ ∫ t in (0 : ℝ)..a, maj t :=
    intervalIntegral.integral_mono_on_of_le_Ioo ha.le hint_g hint_maj fun t ht ↦
      hg_le_Ioc t ⟨ht.1, ht.2.le⟩
  have hint_maj_eval : (∫ t in (0 : ℝ)..a, maj t) =
      a * (c / 2) + (∫ t in (0 : ℝ)..a, h₁ t) / (2 * c) := by
    dsimp [maj]
    rw [intervalIntegral.integral_add (intervalIntegrable_const (c := c / 2))
      (hint_h₁.div_const (2 * c)), intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_div]
  have hdiv_le : (∫ t in (0 : ℝ)..a, h₁ t) / (2 * c) ≤ (a * c ^ 2) / (2 * c) :=
    div_le_div_of_nonneg_right hint_h₁_le (by positivity)
  have hsimp_ac : a * (c / 2) + (a * c ^ 2) / (2 * c) = a * c := by
    have := hc_pos.ne'; field_simp; ring
  rw [hint_maj_eval] at hmono
  dsimp [c] at hmono hdiv_le hsimp_ac
  linarith

end EntropyIntegral

end Papers.arxiv_2303_05582
