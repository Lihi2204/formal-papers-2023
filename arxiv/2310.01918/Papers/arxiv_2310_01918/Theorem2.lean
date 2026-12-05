module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01918.Theorem1

import all Papers.arxiv_2310_01918.Model
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Theorem 2 and Corollary 1: Underestimation Gap and Asymptotic Over-Selection (`k̂ ≥ k₀`)

Formalizes Section 3.1 (`Theorem 2`, `eq:thm2`, and `Corollary 1`) and Section 6 (`Proof of
Theorem 2`) of `aism.tex` (`arXiv:2310.01918v2`, repaired with
`m / (λ_m n) → 0`), together with the two-tier population trace error bound
`frobNormSq_leadingTerm_sub_g_pop_isLittleOInProb` reused for PRPS (`Theorem 5`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

section PrivateHelpers

private lemma negControlSubmatrix_eq_submatrix {m n n_c : ℕ} (hnc : n_c ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y =
      Y.submatrix id (fun j : Fin n_c ↦ ⟨j.1, lt_of_lt_of_le j.2 hnc⟩) := rfl

private lemma l2_opNorm_safeFirstCols_le_one_of_decomp {m k : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d) : ‖safeFirstCols U k‖ ≤ 1 := by
  by_cases hk : k ≤ m
  · rw [safeFirstCols_eq_of_le hk, ← Matrix.spectralNorm_eq_l2OpNorm]
    exact (hU.isOrthonormalCols_firstCols hk).spectralNorm_le_one
  · rw [safeFirstCols_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hk), norm_zero]
    exact zero_le_one

section ProbHelpers

variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
  {μ : ∀ q, Measure (Ω q)} {l : Filter ι} {a b c : ι → ℕ}

private lemma nc_tendsto {n n_c : ι → ℕ}
    (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
    (hn : Tendsto n l atTop) : Tendsto n_c l atTop :=
  let ⟨c_nc, hc, hev⟩ := hnc_pos
  tendsto_atTop.mpr fun b ↦ (hev.and (hn.eventually (eventually_gt_atTop
    (Nat.ceil ((b : ℝ) / c_nc))))).mono fun _ ⟨h1, h2⟩ ↦ Nat.le_of_lt <| Nat.cast_lt.mp <|
    ((div_lt_iff₀' hc).mp ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr h2))).trans_le h1

private lemma isBigO_nn [∀ q, IsFiniteMeasure (μ q)] {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (hX : IsBigOInProb μ l X r) (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω)
    (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) : IsBigOInProb μ l Y r :=
  hX.mono_le (C := 1) ((hYn.and hYX).mono fun _ ⟨h1, h2⟩ ω ↦ by
    rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)

private lemma isLittleO_nn [∀ q, IsFiniteMeasure (μ q)] {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (hX : IsLittleOInProb μ l X r) (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω)
    (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) : IsLittleOInProb μ l Y r :=
  hX.mono_le (C := 1) ((hYn.and hYX).mono fun _ ⟨h1, h2⟩ ω ↦ by
    rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)

private lemma isBigO_norm_mul [∀ q, IsFiniteMeasure (μ q)]
    {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) r) (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsBigOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isBigO_nn (hA.mul hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)

private lemma isBigO_norm_mul_littleO [∀ q, IsFiniteMeasure (μ q)]
    {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsBigOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsLittleOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isLittleO_nn (hA.mul_isLittleOInProb hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)

private lemma isLittleO_norm_mul_bigO [∀ q, IsFiniteMeasure (μ q)]
    {A : ∀ q, Ω q → Matrix (Fin (a q)) (Fin (b q)) ℝ}
    {B : ∀ q, Ω q → Matrix (Fin (b q)) (Fin (c q)) ℝ} {r s : ι → ℝ}
    (hA : IsLittleOInProb μ l (fun q ω ↦ ‖A q ω‖) r)
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) s) :
    IsLittleOInProb μ l (fun q ω ↦ ‖A q ω * B q ω‖) (fun q ↦ r q * s q) :=
  isLittleO_nn (hA.mul_isBigOInProb hB) (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul_le _ _)

private lemma sampleCov_sub_nat_isLittleOInProb [∀ q, IsProbabilityMeasure (μ q)] {d : ℕ}
    {n : ι → ℕ} {α : ∀ q, Ω q → Matrix (Fin d) (Fin (n q)) ℝ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    {M₄ : ℝ} (hn : Tendsto n l atTop)
    (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄) :
    IsLittleOInProb μ l (fun q ω ↦ ‖α q ω * (α q ω)ᵀ - (n q : ℝ) • Sigma‖)
      (fun q ↦ (n q : ℝ)) := by
  have h1 := ((sampleCov_sub_isBigOInProb (hn.eventually (eventually_gt_atTop 0)) hα).mono (C := 1)
    (s := fun q ↦ (Real.sqrt (n q : ℝ))⁻¹ * 1) (Eventually.of_forall fun _ ↦ by simp))
    |>.mul_tendsto_zero (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hn)))
  have hN : IsBigOInProb μ l (fun q _ ↦ (n q : ℝ)) (fun q ↦ (n q : ℝ)) :=
    isBigOInProb_of_le_const (C := 1) (Eventually.of_forall fun _ _ ↦ by rw [one_mul])
  refine ((hN.mul_isLittleOInProb h1).mono (C := 1)
    (Eventually.of_forall fun _ ↦ by simp)).congr_withProb
    (WithProbTendstoOne.eventually_forall <| (hn.eventually (eventually_gt_atTop 0)).mono
      fun q hnq ω ↦ ?_)
  have hn_pos : (0 : ℝ) < n q := Nat.cast_pos.mpr hnq
  have heq : α q ω * (α q ω)ᵀ - (n q : ℝ) • Sigma =
      (n q : ℝ) • ((n q : ℝ)⁻¹ • (α q ω * (α q ω)ᵀ) - Sigma) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]

private lemma norm_trace_isLittleO [∀ q, IsFiniteMeasure (μ q)] {k : ℕ} {rn : ι → ℝ}
    {M : ∀ q, Ω q → Matrix (Fin k) (Fin k) ℝ}
    (hM : IsLittleOInProb μ l (fun q ω ↦ ‖M q ω‖) rn) :
    IsLittleOInProb μ l (fun q ω ↦ (M q ω).trace) rn :=
  (hM.smul (k : ℝ)).mono_le (C := 1) (Eventually.of_forall fun _ _ ↦ by
    rw [one_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _))]
    simpa only [Real.norm_eq_abs, Fintype.card_fin] using
      Matrix.norm_trace_le_card_mul_l2_opNorm (M _ _))

end ProbHelpers

end PrivateHelpers

/-! ### 1. Data-Dependent RUV Dimension Maximizer `ruvDimHat` -/

section DimensionSelection

/-- Predicate expressing that `k_hat` is a maximizer of the squared Frobenius norm of the RUV-III
estimate `ruvEstimate hnc U k Y` over `1 ≤ k ≤ K`. -/
def IsRuvDimMaximizer {m n n_c : ℕ} (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (K k_hat : ℕ) : Prop :=
  1 ≤ k_hat ∧ k_hat ≤ K ∧ ∀ k, 1 ≤ k → k ≤ K →
    frobNormSq (ruvEstimate hnc U k Y) ≤ frobNormSq (ruvEstimate hnc U k_hat Y)

@[simp]
theorem isRuvDimMaximizer_iff {m n n_c : ℕ} (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (K k_hat : ℕ) :
    IsRuvDimMaximizer hnc U Y K k_hat ↔
      1 ≤ k_hat ∧ k_hat ≤ K ∧ ∀ k, 1 ≤ k → k ≤ K →
        frobNormSq (ruvEstimate hnc U k Y) ≤ frobNormSq (ruvEstimate hnc U k_hat Y) :=
  Iff.rfl

/-- Canonical choice of maximizer of `frobNormSq (ruvEstimate hnc U k Y)` over `1 ≤ k ≤ K`
when `1 ≤ K`, defaulting to `1` when `K = 0`. -/
noncomputable def ruvDimHat {m n n_c : ℕ} (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) : ℕ :=
  if hK : 1 ≤ K then (Finset.exists_max_image (Finset.Icc 1 K)
    (fun k ↦ frobNormSq (ruvEstimate hnc U k Y)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩).choose
  else 1

theorem ruvDimHat_def {m n n_c : ℕ} (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    ruvDimHat hnc U Y K = if hK : 1 ≤ K then (Finset.exists_max_image (Finset.Icc 1 K)
      (fun k ↦ frobNormSq (ruvEstimate hnc U k Y)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩).choose
    else 1 := by rfl

theorem ruvDimHat_isRuvDimMaximizer {m n n_c : ℕ} (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) {K : ℕ} (hK : 1 ≤ K) :
    IsRuvDimMaximizer hnc U Y K (ruvDimHat hnc U Y K) := by
  rw [ruvDimHat_def]; split_ifs
  have hspec := (Finset.exists_max_image (Finset.Icc 1 K)
    (fun k ↦ frobNormSq (ruvEstimate hnc U k Y))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩).choose_spec
  exact ⟨(Finset.mem_Icc.mp hspec.1).1, (Finset.mem_Icc.mp hspec.1).2,
    fun k hk1 hkK ↦ hspec.2 k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)⟩

end DimensionSelection

/-! ### 2. General Two-Tier Population Trace Convergence (`o_P(w_lam n)`) -/

section TraceAsymptotics

private lemma cross_trace_pop_eq_g_pop {m n n_c k₀ k : ℕ} (hnc : n_c ≠ 0)
    (W : Matrix (Fin m) (Fin k₀) ℝ) (Sigma : Matrix (Fin k₀) (Fin k₀) ℝ)
    (B : Matrix (Fin k) (Fin k₀) ℝ) :
    let S_c := (n_c : ℝ) • Sigma; let G_c := B * S_c * Bᵀ
    (G_c⁻¹ * B * S_c * (Wᵀ * W) * ((n : ℝ) • Sigma) * Bᵀ).trace = g_pop n W Sigma B := by
  intro S_c G_c
  have hnc_r : (n_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc
  set A := B * Sigma * Bᵀ
  have hGc_eq : G_c = (n_c : ℝ) • A := by simp [G_c, S_c, A, Matrix.mul_smul, Matrix.smul_mul]
  by_cases hA : IsUnit A.det
  · have hGc : G_c⁻¹ = (n_c : ℝ)⁻¹ • A⁻¹ := Matrix.inv_eq_left_inv (by
      rw [hGc_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hnc_r, one_smul,
        Matrix.nonsing_inv_mul _ hA])
    have heq : G_c⁻¹ * B * S_c * (Wᵀ * W) * ((n : ℝ) • Sigma) * Bᵀ =
        (n : ℝ) • (A⁻¹ * (B * Sigma * (Wᵀ * W) * Sigma * Bᵀ)) := by
      simp only [hGc, S_c, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      congr 1; field_simp [hnc_r]
    rw [heq, Matrix.trace_smul, smul_eq_mul, g_pop_def]; congr 1
    calc (A⁻¹ * (B * Sigma * (Wᵀ * W) * Sigma * Bᵀ)).trace
        = (A⁻¹ * (B * Sigma * Wᵀ) * (W * Sigma * Bᵀ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((W * Sigma * Bᵀ) * (A⁻¹ * (B * Sigma * Wᵀ))).trace := Matrix.trace_mul_comm _ _
      _ = (W * Sigma * Bᵀ * (B * Sigma * Bᵀ)⁻¹ * B * Sigma * Wᵀ).trace := by
          simp only [A, Matrix.mul_assoc]
  · have hGc0 : ¬ IsUnit G_c.det := by
      rw [hGc_eq, Matrix.det_smul, Classical.not_not.mp (mt isUnit_iff_ne_zero.mpr hA), mul_zero]
      simp
    simp [g_pop_def, A, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.nonsing_inv_apply_not_isUnit _ hGc0]

private lemma frobNormSq_leadingTerm_cross_trace_eq {m n n_c k₀ k : ℕ}
    (W : Matrix (Fin m) (Fin k₀) ℝ) (α : Matrix (Fin k₀) (Fin n) ℝ)
    (α_c : Matrix (Fin k₀) (Fin n_c) ℝ) (B : Matrix (Fin k) (Fin k₀) ℝ) :
    let A_c := α_c * α_cᵀ; let G := B * A_c * Bᵀ; let H := W * A_c * Bᵀ
    ((H * G⁻¹ * B * α)ᵀ * (W * α)).trace =
      (G⁻¹ * B * A_c * (Wᵀ * W) * (α * αᵀ) * Bᵀ).trace := by
  intro A_c G H
  have hAc : A_cᵀ = A_c := by simp [A_c]
  have hG : Gᵀ = G := by simp [G, Matrix.transpose_mul, hAc, Matrix.mul_assoc]
  have hGi : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG]
  calc ((H * G⁻¹ * B * α)ᵀ * (W * α)).trace
      = (αᵀ * (Bᵀ * G⁻¹ * B * A_c * (Wᵀ * W) * α)).trace := by
        simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose, hAc, hGi,
          Matrix.mul_assoc]
    _ = ((Bᵀ * G⁻¹ * B * A_c * (Wᵀ * W) * α) * αᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (Bᵀ * (G⁻¹ * B * A_c * (Wᵀ * W) * (α * αᵀ))).trace := by simp only [Matrix.mul_assoc]
    _ = (G⁻¹ * B * A_c * (Wᵀ * W) * (α * αᵀ) * Bᵀ).trace := Matrix.trace_mul_comm Bᵀ _

/-- Two-tier `(W_full, B)` trace-expansion bound with separate total signal scale `w_lam` and
replicated block scale `r_lam`: `frobNormSq (H * G⁻¹ * B * α) - g_pop n W_full Sigma B =
o_P(w_lam * n)` whenever `‖W_full‖ ≤ √(C_W * w_lam)` and `(B, G⁻¹)` scale with `r_lam`. -/
theorem frobNormSq_leadingTerm_sub_g_pop_with_w_isLittleOInProb
    {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    {μ : ∀ q, Measure (Ω q)} [∀ q, IsProbabilityMeasure (μ q)] {l : Filter ι}
    {k₀ k : ℕ} {m_full n n_c : ι → ℕ} (hnc_le : ∀ q, n_c q ≤ n q)
    (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
    (hn : Tendsto n l atTop)
    {r_lam w_lam : ι → ℝ} (hr_pos : ∀ᶠ q in l, 0 < r_lam q) (hw_nn : ∀ᶠ q in l, 0 ≤ w_lam q)
    (W_full : ∀ q, Matrix (Fin (m_full q)) (Fin k₀) ℝ)
    (hW : ∃ C_W > 0, ∀ᶠ q in l, ‖W_full q‖ ≤ Real.sqrt (C_W * w_lam q))
    {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
    {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}
    (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
    (B : ∀ q, Ω q → Matrix (Fin k) (Fin k₀) ℝ)
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) (fun q ↦ Real.sqrt (r_lam q)))
    (hG_inv : IsBigOInProb μ l (fun q ω ↦
        ‖(B q ω * (negControlSubmatrix (hnc_le q) (α q ω) *
          (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (r_lam q * (n q : ℝ))⁻¹))
    (hres_inv : IsLittleOInProb μ l (fun q ω ↦
        ‖(B q ω * (negControlSubmatrix (hnc_le q) (α q ω) *
          (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ)⁻¹ -
          (B q ω * ((n_c q : ℝ) • Sigma) * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (r_lam q * (n q : ℝ))⁻¹)) :
    IsLittleOInProb μ l (fun q ω ↦
        frobNormSq (W_full q * (negControlSubmatrix (hnc_le q) (α q ω) *
          (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ *
          (B q ω * (negControlSubmatrix (hnc_le q) (α q ω) *
            (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ)⁻¹ *
          B q ω * α q ω) -
        g_pop (n q) (W_full q) Sigma (B q ω))
      (fun q ↦ w_lam q * (n q : ℝ)) := by
  let N : ι → ℝ := fun q ↦ (n q : ℝ)
  let rn : ι → ℝ := fun q ↦ r_lam q * N q
  let wn : ι → ℝ := fun q ↦ w_lam q * N q
  let sr : ι → ℝ := fun q ↦ Real.sqrt (r_lam q); let sN : ι → ℝ := fun q ↦ Real.sqrt (N q)
  let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
  let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ; let S_c := fun q ↦ (n_c q : ℝ) • Sigma
  let G := fun q ω ↦ B q ω * A_c q ω * (B q ω)ᵀ; let G_c := fun q ω ↦ B q ω * S_c q * (B q ω)ᵀ
  let WtW := fun q ↦ (W_full q)ᵀ * W_full q
  have hnc_tend := nc_tendsto hnc_pos hn
  have hN_pos : ∀ᶠ q in l, 0 < N q :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun _ h ↦ Nat.cast_pos.mpr h
  have hrn_pos : ∀ᶠ q in l, 0 < rn q := (hr_pos.and hN_pos).mono fun _ ⟨h1, h2⟩ ↦ mul_pos h1 h2
  obtain ⟨C_W, hCW_pos, hW_ev⟩ := hW
  have hWtW_bigO : IsBigOInProb μ l (fun q _ ↦ ‖WtW q‖) w_lam :=
    isBigOInProb_of_le_const (C := C_W) ((hW_ev.and hw_nn).mono fun q ⟨hWq, hwq⟩ _ ↦ by
      dsimp only [WtW]
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hwq, l2_opNorm_transpose_mul_self]
      exact (pow_le_pow_left₀ (norm_nonneg _) hWq 2).trans_eq
        (Real.sq_sqrt (mul_nonneg hCW_pos.le hwq)))
  have hBt : IsBigOInProb μ l (fun q ω ↦ ‖(B q ω)ᵀ‖) sr := by
    simpa only [l2_opNorm_transpose] using hB
  have hα_bigO : IsBigOInProb μ l (fun q ω ↦ ‖α q ω‖) sN := norm_cols_isBigOInProb hα
  have hαc_bigO : IsBigOInProb μ l (fun q ω ↦ ‖α_c q ω‖) sN :=
    isBigO_nn hα_bigO (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (hnc_le q) _)
  have hsq_N : ∀ {p : ι → ℕ} (Z : ∀ q, Ω q → Matrix (Fin k₀) (Fin (p q)) ℝ),
      IsBigOInProb μ l (fun q ω ↦ ‖Z q ω‖) sN →
      IsBigOInProb μ l (fun q ω ↦ ‖Z q ω * (Z q ω)ᵀ‖) N := fun Z hZ ↦
    ((hZ.pow 2).mono (C := 1) (Eventually.of_forall fun _ ↦ by
      rw [one_mul, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _)])) |>.congr_withProb
      (WithProbTendstoOne.eventually_forall (Eventually.of_forall fun _ _ ↦
        l2_opNorm_mul_transpose_self _))
  have hααT_bigO := hsq_N α hα_bigO; have hAc_bigO := hsq_N α_c hαc_bigO
  have hSc_bigO : IsBigOInProb μ l (fun q _ ↦ ‖S_c q‖) N :=
    isBigOInProb_of_le_const (C := ‖Sigma‖) (Eventually.of_forall fun q _ ↦ by
      dsimp only [S_c]
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm ‖Sigma‖]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hnc_le q)) (norm_nonneg _))
  have hα_c : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α_c q) (μ q) Sigma M₄ :=
    hα.mono fun q hq ↦ by
      simpa only [α_c, negControlSubmatrix_eq_submatrix] using
        hq.submatrix_cols (e := fun j : Fin (n_c q) ↦ ⟨j.1, lt_of_lt_of_le j.2 (hnc_le q)⟩)
          fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)
  have hAc_diff_o : IsLittleOInProb μ l (fun q ω ↦ ‖A_c q ω - S_c q‖) N :=
    (sampleCov_sub_nat_isLittleOInProb hnc_tend hα_c).mono (C := 1) (Eventually.of_forall fun q ↦ by
      rw [one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact Nat.cast_le.mpr (hnc_le q))
  have hα_diff_o := sampleCov_sub_nat_isLittleOInProb hn hα
  have hGc_inv : IsBigOInProb μ l (fun q ω ↦ ‖(G_c q ω)⁻¹‖) (fun q ↦ (rn q)⁻¹) :=
    isBigO_nn (hG_inv.add hres_inv.to_isBigOInProb)
      (Eventually.of_forall fun _ _ ↦ norm_nonneg _) (Eventually.of_forall fun q ω ↦ by
        change ‖(G_c q ω)⁻¹‖ ≤ ‖(G q ω)⁻¹‖ + ‖(G q ω)⁻¹ - (G_c q ω)⁻¹‖
        calc ‖(G_c q ω)⁻¹‖ = ‖(G q ω)⁻¹ - ((G q ω)⁻¹ - (G_c q ω)⁻¹)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖(G q ω)⁻¹‖ + ‖(G q ω)⁻¹ - (G_c q ω)⁻¹‖ := norm_sub_le _ _)
  have hL_Ac := isBigO_norm_mul hB hAc_bigO; have hL_Sc := isBigO_norm_mul hB hSc_bigO
  have hL_diff := isBigO_norm_mul_littleO hB hAc_diff_o
  have hR_Ac := isBigO_norm_mul hAc_bigO hBt; have hR_Sc := isBigO_norm_mul hSc_bigO hBt
  have hR_diff := isLittleO_norm_mul_bigO hAc_diff_o hBt
  have hr2 : ∀ᶠ q in l, |((sr q * N q) * w_lam q) * (N q * sr q)| ≤ 1 * |rn q * wn q| :=
    ((hr_pos.and hw_nn).and hN_pos).mono fun q ⟨⟨hrq, hwq⟩, _⟩ ↦ by
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact le_of_eq <| calc sr q * N q * w_lam q * (N q * sr q)
          = (sr q * sr q) * N q * (w_lam q * N q) := by ring
        _ = rn q * wn q := by rw [Real.mul_self_sqrt hrq.le]
  have hM_AA := (isBigO_norm_mul (isBigO_norm_mul hL_Ac hWtW_bigO) hR_Ac).mono (C := 1) hr2
  have hM_dA :=
    (isLittleO_norm_mul_bigO (isLittleO_norm_mul_bigO hL_diff hWtW_bigO) hR_Ac).mono (C := 1) hr2
  have hM_Sd :=
    (isBigO_norm_mul_littleO (isBigO_norm_mul hL_Sc hWtW_bigO) hR_diff).mono (C := 1) hr2
  have hM_SS := (isBigO_norm_mul (isBigO_norm_mul hL_Sc hWtW_bigO) hR_Sc).mono (C := 1) hr2
  have hr1 : ∀ᶠ q in l, |(sr q * N q) * sr q| ≤ 1 * |rn q| :=
    (hr_pos.and hN_pos).mono fun q ⟨hrq, _⟩ ↦ by
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        show sr q * N q * sr q = (sr q * sr q) * N q by ring, Real.mul_self_sqrt hrq.le]
  have hP_right := (isBigO_norm_mul (isBigO_norm_mul hB hααT_bigO) hBt).mono (C := 1) hr1
  have hP_right_diff :=
    (isLittleO_norm_mul_bigO (isBigO_norm_mul_littleO hB hα_diff_o) hBt).mono (C := 1) hr1
  have hr4 : ∀ᶠ q in l, |(((rn q)⁻¹ * (rn q * wn q)) * (rn q)⁻¹) * rn q| ≤ 1 * |wn q| :=
    ((hr_pos.and hw_nn).and hN_pos).mono fun q ⟨⟨hrq, hwq⟩, hNq⟩ ↦ by
      have hrnq : 0 < rn q := mul_pos hrq (by positivity)
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg hwq hNq.le)]
      exact le_of_eq (by dsimp only [rn, wn]; field_simp [hrq.ne', hNq.ne', hrnq.ne'])
  let tr4 := fun {M : ∀ q, Ω q → Matrix (Fin k) (Fin k) ℝ}
      (h : IsLittleOInProb μ l (fun q ω ↦ ‖M q ω‖)
        (fun q ↦ (((rn q)⁻¹ * (rn q * wn q)) * (rn q)⁻¹) * rn q)) ↦
    norm_trace_isLittleO (h.mono (C := 1) hr4)
  have hd1 := tr4 (isLittleO_norm_mul_bigO (isLittleO_norm_mul_bigO
    (isLittleO_norm_mul_bigO hres_inv hM_AA) hG_inv) hP_right)
  have hd2 := tr4 (isLittleO_norm_mul_bigO (isLittleO_norm_mul_bigO
    (isBigO_norm_mul_littleO hGc_inv hM_dA) hG_inv) hP_right)
  have hd3 := tr4 (isLittleO_norm_mul_bigO (isLittleO_norm_mul_bigO
    (isBigO_norm_mul_littleO hGc_inv hM_Sd) hG_inv) hP_right)
  have hd4 := tr4 (isLittleO_norm_mul_bigO (isBigO_norm_mul_littleO
    (isBigO_norm_mul hGc_inv hM_SS) hres_inv) hP_right)
  have hd5 := tr4 (isBigO_norm_mul_littleO (isBigO_norm_mul
    (isBigO_norm_mul hGc_inv hM_SS) hGc_inv) hP_right_diff)
  refine ((((hd1.add hd2).add hd3).add hd4).add hd5).congr_withProb
    (WithProbTendstoOne.eventually_forall ?_)
  filter_upwards [hnc_tend.eventually (eventually_gt_atTop 0)] with q hncq ω
  have hsum := frobNormSq_leadingTerm_sub_g_pop_eq_sum_d hncq.ne'
    (W_full q) (α q ω) (α_c q ω) Sigma (B q ω)
  dsimp only at hsum
  simp only [α_c, A_c, S_c, G_c, WtW, Matrix.mul_assoc] at hsum ⊢
  exact hsum

/-- Homogeneous-scale specialization of `frobNormSq_leadingTerm_sub_g_pop_with_w_isLittleOInProb`
with `w_lam = r_lam`. -/
theorem frobNormSq_leadingTerm_sub_g_pop_isLittleOInProb
    {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    {μ : ∀ q, Measure (Ω q)} [∀ q, IsProbabilityMeasure (μ q)] {l : Filter ι}
    {k₀ k : ℕ} {m_full n n_c : ι → ℕ} (hnc_le : ∀ q, n_c q ≤ n q)
    (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
    (hn : Tendsto n l atTop)
    {r_lam : ι → ℝ} (hr_pos : ∀ᶠ q in l, 0 < r_lam q)
    (W_full : ∀ q, Matrix (Fin (m_full q)) (Fin k₀) ℝ)
    (hW : ∃ C_W > 0, ∀ᶠ q in l, ‖W_full q‖ ≤ Real.sqrt (C_W * r_lam q))
    {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
    {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}
    (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
    (B : ∀ q, Ω q → Matrix (Fin k) (Fin k₀) ℝ)
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) (fun q ↦ Real.sqrt (r_lam q)))
    (hG_inv : IsBigOInProb μ l (fun q ω ↦
        ‖(B q ω * (negControlSubmatrix (hnc_le q) (α q ω) *
          (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (r_lam q * (n q : ℝ))⁻¹))
    (hres_inv : IsLittleOInProb μ l (fun q ω ↦
        ‖(B q ω * (negControlSubmatrix (hnc_le q) (α q ω) *
          (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ)⁻¹ -
          (B q ω * ((n_c q : ℝ) • Sigma) * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (r_lam q * (n q : ℝ))⁻¹)) :
    IsLittleOInProb μ l (fun q ω ↦
        frobNormSq (W_full q * (negControlSubmatrix (hnc_le q) (α q ω) *
          (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ *
          (B q ω * (negControlSubmatrix (hnc_le q) (α q ω) *
            (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ)⁻¹ *
          B q ω * α q ω) -
        g_pop (n q) (W_full q) Sigma (B q ω))
      (fun q ↦ r_lam q * (n q : ℝ)) :=
  frobNormSq_leadingTerm_sub_g_pop_with_w_isLittleOInProb hnc_le hnc_pos hn hr_pos
    (hr_pos.mono fun _ h ↦ h.le) W_full hW hα B hB hG_inv hres_inv

/-- Population trace convergence for the squared error of the leading estimator:
`frobNormSq (H * G⁻¹ * B * α - W_full * α) = n * tr(W_full Sigma W_fullᵀ) - g_pop n W_full Sigma B
+ o_P(w_lam * n)`, used to prove PRPS Theorem 4 without assuming `λ_M(W) = O(λ_{m,r})`. -/
theorem frobNormSq_leadingTerm_sub_W_mul_alpha_isLittleOInProb
    {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    {μ : ∀ q, Measure (Ω q)} [∀ q, IsProbabilityMeasure (μ q)] {l : Filter ι}
    {k₀ k : ℕ} {m_full n n_c : ι → ℕ} (hnc_le : ∀ q, n_c q ≤ n q)
    (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
    (hn : Tendsto n l atTop)
    {r_lam w_lam : ι → ℝ} (hr_pos : ∀ᶠ q in l, 0 < r_lam q) (hw_nn : ∀ᶠ q in l, 0 ≤ w_lam q)
    (W_full : ∀ q, Matrix (Fin (m_full q)) (Fin k₀) ℝ)
    (hW : ∃ C_W > 0, ∀ᶠ q in l, ‖W_full q‖ ≤ Real.sqrt (C_W * w_lam q))
    {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
    {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}
    (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
    (B : ∀ q, Ω q → Matrix (Fin k) (Fin k₀) ℝ)
    (hB : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) (fun q ↦ Real.sqrt (r_lam q)))
    (hG_inv : IsBigOInProb μ l (fun q ω ↦
        ‖(B q ω * (negControlSubmatrix (hnc_le q) (α q ω) *
          (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (r_lam q * (n q : ℝ))⁻¹))
    (hres_inv : IsLittleOInProb μ l (fun q ω ↦
        ‖(B q ω * (negControlSubmatrix (hnc_le q) (α q ω) *
          (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ)⁻¹ -
          (B q ω * ((n_c q : ℝ) • Sigma) * (B q ω)ᵀ)⁻¹‖)
      (fun q ↦ (r_lam q * (n q : ℝ))⁻¹)) :
    IsLittleOInProb μ l (fun q ω ↦
        frobNormSq (W_full q * (negControlSubmatrix (hnc_le q) (α q ω) *
          (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ *
          (B q ω * (negControlSubmatrix (hnc_le q) (α q ω) *
            (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ)⁻¹ *
          B q ω * α q ω - W_full q * α q ω) -
        ((n q : ℝ) * (W_full q * Sigma * (W_full q)ᵀ).trace -
          g_pop (n q) (W_full q) Sigma (B q ω)))
      (fun q ↦ w_lam q * (n q : ℝ)) := by
  let N : ι → ℝ := fun q ↦ (n q : ℝ)
  let rn : ι → ℝ := fun q ↦ r_lam q * N q; let wn : ι → ℝ := fun q ↦ w_lam q * N q
  let sr : ι → ℝ := fun q ↦ Real.sqrt (r_lam q); let sN : ι → ℝ := fun q ↦ Real.sqrt (N q)
  let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
  let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ; let S_c := fun q ↦ (n_c q : ℝ) • Sigma
  let G := fun q ω ↦ B q ω * A_c q ω * (B q ω)ᵀ; let G_c := fun q ω ↦ B q ω * S_c q * (B q ω)ᵀ
  let WtW := fun q ↦ (W_full q)ᵀ * W_full q
  have hnc_tend := nc_tendsto hnc_pos hn
  have hN_pos : ∀ᶠ q in l, 0 < N q :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun _ h ↦ Nat.cast_pos.mpr h
  have hrn_pos : ∀ᶠ q in l, 0 < rn q := (hr_pos.and hN_pos).mono fun _ ⟨h1, h2⟩ ↦ mul_pos h1 h2
  obtain ⟨C_W, hCW_pos, hW_ev⟩ := hW
  have hWtW_bigO : IsBigOInProb μ l (fun q _ ↦ ‖WtW q‖) w_lam :=
    isBigOInProb_of_le_const (C := C_W) ((hW_ev.and hw_nn).mono fun q ⟨hWq, hwq⟩ _ ↦ by
      dsimp only [WtW]
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hwq, l2_opNorm_transpose_mul_self]
      exact (pow_le_pow_left₀ (norm_nonneg _) hWq 2).trans_eq
        (Real.sq_sqrt (mul_nonneg hCW_pos.le hwq)))
  have hBt : IsBigOInProb μ l (fun q ω ↦ ‖(B q ω)ᵀ‖) sr := by
    simpa only [l2_opNorm_transpose] using hB
  have hα_bigO : IsBigOInProb μ l (fun q ω ↦ ‖α q ω‖) sN := norm_cols_isBigOInProb hα
  have hαc_bigO : IsBigOInProb μ l (fun q ω ↦ ‖α_c q ω‖) sN :=
    isBigO_nn hα_bigO (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ l2_opNorm_negControlSubmatrix_le (hnc_le q) _)
  have hsq_N : ∀ {p : ι → ℕ} (Z : ∀ q, Ω q → Matrix (Fin k₀) (Fin (p q)) ℝ),
      IsBigOInProb μ l (fun q ω ↦ ‖Z q ω‖) sN →
      IsBigOInProb μ l (fun q ω ↦ ‖Z q ω * (Z q ω)ᵀ‖) N := fun Z hZ ↦
    ((hZ.pow 2).mono (C := 1) (Eventually.of_forall fun _ ↦ by
      rw [one_mul, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _)])) |>.congr_withProb
      (WithProbTendstoOne.eventually_forall (Eventually.of_forall fun _ _ ↦
        l2_opNorm_mul_transpose_self _))
  have hααT_bigO := hsq_N α hα_bigO; have hAc_bigO := hsq_N α_c hαc_bigO
  have hSc_bigO : IsBigOInProb μ l (fun q _ ↦ ‖S_c q‖) N :=
    isBigOInProb_of_le_const (C := ‖Sigma‖) (Eventually.of_forall fun q _ ↦ by
      dsimp only [S_c]
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm ‖Sigma‖]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hnc_le q)) (norm_nonneg _))
  have hα_c : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α_c q) (μ q) Sigma M₄ :=
    hα.mono fun q hq ↦ by
      simpa only [α_c, negControlSubmatrix_eq_submatrix] using
        hq.submatrix_cols (e := fun j : Fin (n_c q) ↦ ⟨j.1, lt_of_lt_of_le j.2 (hnc_le q)⟩)
          fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)
  have hAc_diff_o : IsLittleOInProb μ l (fun q ω ↦ ‖A_c q ω - S_c q‖) N :=
    (sampleCov_sub_nat_isLittleOInProb hnc_tend hα_c).mono (C := 1) (Eventually.of_forall fun q ↦ by
      rw [one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact Nat.cast_le.mpr (hnc_le q))
  have hα_diff_o := sampleCov_sub_nat_isLittleOInProb hn hα
  have hGc_inv : IsBigOInProb μ l (fun q ω ↦ ‖(G_c q ω)⁻¹‖) (fun q ↦ (rn q)⁻¹) :=
    isBigO_nn (hG_inv.add hres_inv.to_isBigOInProb)
      (Eventually.of_forall fun _ _ ↦ norm_nonneg _) (Eventually.of_forall fun q ω ↦ by
        change ‖(G_c q ω)⁻¹‖ ≤ ‖(G q ω)⁻¹‖ + ‖(G q ω)⁻¹ - (G_c q ω)⁻¹‖
        calc ‖(G_c q ω)⁻¹‖ = ‖(G q ω)⁻¹ - ((G q ω)⁻¹ - (G_c q ω)⁻¹)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖(G q ω)⁻¹‖ + ‖(G q ω)⁻¹ - (G_c q ω)⁻¹‖ := norm_sub_le _ _)
  have hlead_pop := frobNormSq_leadingTerm_sub_g_pop_with_w_isLittleOInProb hnc_le hnc_pos hn
    hr_pos hw_nn W_full ⟨C_W, hCW_pos, hW_ev⟩ hα B hB hG_inv hres_inv
  have hWa_pop : IsLittleOInProb μ l (fun q ω ↦
      frobNormSq (W_full q * α q ω) - (n q : ℝ) * (W_full q * Sigma * (W_full q)ᵀ).trace) wn := by
    refine (norm_trace_isLittleO (isBigO_norm_mul_littleO hWtW_bigO hα_diff_o)).congr_withProb
      (WithProbTendstoOne.eventually_forall (Eventually.of_forall fun q ω ↦ ?_))
    have h1 : frobNormSq (W_full q * α q ω) = (WtW q * (α q ω * (α q ω)ᵀ)).trace := by
      rw [frobNormSq_def, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm (α q ω)ᵀ]
      simp only [WtW, Matrix.mul_assoc]
    have h2 : (n q : ℝ) * (W_full q * Sigma * (W_full q)ᵀ).trace =
        (WtW q * ((n q : ℝ) • Sigma)).trace := by
      rw [Matrix.mul_assoc (W_full q), Matrix.trace_mul_comm (W_full q),
        Matrix.mul_assoc Sigma, Matrix.trace_mul_comm Sigma, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
    rw [h1, h2, ← Matrix.trace_sub, Matrix.mul_sub]
  have hM_sub : ∀ᶠ q in l, |((rn q)⁻¹ * (sr q * N q) * w_lam q) * (N q * sr q)| ≤ 1 * |wn q| :=
    (hrn_pos.and ((hr_pos.and hw_nn).and hN_pos)).mono fun q ⟨hrnq, ⟨hrq, hwq⟩, hNq⟩ ↦ by
      rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg hwq hNq.le)]
      have heq : (rn q)⁻¹ * (sr q * N q) * w_lam q * (N q * sr q) = wn q := by
        have hsr : sr q * sr q = r_lam q := Real.mul_self_sqrt hrq.le
        dsimp only [rn, wn]; field_simp [hrnq.ne']
        nlinarith [hsr]
      exact le_of_eq heq
  let tr_c := fun {M : ∀ q, Ω q → Matrix (Fin k) (Fin k) ℝ}
      (h : IsLittleOInProb μ l (fun q ω ↦ ‖M q ω‖)
        (fun q ↦ (rn q)⁻¹ * (sr q * N q) * w_lam q * (N q * sr q))) ↦
    norm_trace_isLittleO (h.mono (C := 1) hM_sub)
  have hL_Ac := isBigO_norm_mul hB hAc_bigO; have hL_Sc := isBigO_norm_mul hB hSc_bigO
  have hL_diff := isBigO_norm_mul_littleO hB hAc_diff_o
  have hR_aa := isBigO_norm_mul hααT_bigO hBt
  have hR_aa_diff := isLittleO_norm_mul_bigO hα_diff_o hBt
  have hc1 := tr_c (isLittleO_norm_mul_bigO (isLittleO_norm_mul_bigO
    (isLittleO_norm_mul_bigO hres_inv hL_Ac) hWtW_bigO) hR_aa)
  have hc2 := tr_c (isLittleO_norm_mul_bigO (isLittleO_norm_mul_bigO
    (isBigO_norm_mul_littleO hGc_inv hL_diff) hWtW_bigO) hR_aa)
  have hc3 := tr_c (isBigO_norm_mul_littleO (isBigO_norm_mul
    (isBigO_norm_mul hGc_inv hL_Sc) hWtW_bigO) hR_aa_diff)
  have hcross_o : IsLittleOInProb μ l (fun q ω ↦
      ((W_full q * A_c q ω * (B q ω)ᵀ * (G q ω)⁻¹ * B q ω * α q ω)ᵀ *
        (W_full q * α q ω)).trace - g_pop (n q) (W_full q) Sigma (B q ω)) wn := by
    refine ((hc1.add hc2).add hc3).congr_withProb (WithProbTendstoOne.eventually_forall ?_)
    filter_upwards [hnc_tend.eventually (eventually_gt_atTop 0)] with q hncq ω
    rw [frobNormSq_leadingTerm_cross_trace_eq (W_full q) (α q ω) (α_c q ω) (B q ω),
      ← cross_trace_pop_eq_g_pop hncq.ne' (W_full q) Sigma (B q ω), ← Matrix.trace_sub,
      ← Matrix.trace_add, ← Matrix.trace_add]
    congr 1; simp only [α_c, A_c, S_c, G_c, WtW, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  refine ((hlead_pop.add hWa_pop).sub (hcross_o.smul 2)).congr_withProb
    (WithProbTendstoOne.eventually_forall (Eventually.of_forall fun q ω ↦ ?_))
  have hfrob : frobNormSq (W_full q * A_c q ω * (B q ω)ᵀ * (G q ω)⁻¹ * B q ω * α q ω -
      W_full q * α q ω) =
      frobNormSq (W_full q * A_c q ω * (B q ω)ᵀ * (G q ω)⁻¹ * B q ω * α q ω) +
      frobNormSq (W_full q * α q ω) -
      2 * ((W_full q * A_c q ω * (B q ω)ᵀ * (G q ω)⁻¹ * B q ω * α q ω)ᵀ *
        (W_full q * α q ω)).trace := by
    set L := W_full q * A_c q ω * (B q ω)ᵀ * (G q ω)⁻¹ * B q ω * α q ω
    set T := W_full q * α q ω
    have htr_symm : (Tᵀ * L).trace = (Lᵀ * T).trace := by
      rw [← Matrix.trace_transpose]; simp [Matrix.transpose_mul]
    calc frobNormSq (L - T)
        = (Lᵀ * L - Lᵀ * T - Tᵀ * L + Tᵀ * T).trace := by
          rw [frobNormSq_def, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
          abel_nf
      _ = (Lᵀ * L).trace - (Lᵀ * T).trace - (Tᵀ * L).trace + (Tᵀ * T).trace := by
          simp only [Matrix.trace_add, Matrix.trace_sub]
      _ = frobNormSq L + frobNormSq T - 2 * (Lᵀ * T).trace := by
          rw [htr_symm, frobNormSq_def, frobNormSq_def]; ring
  rw [hfrob]; ring

end TraceAsymptotics

/-! ### 3. Theorem 2: Underestimation Gap (`1 ≤ k < k₀`) -/

section MainTheorem2

variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  {l : Filter ι} {k₀ : ℕ} {m s p n n_c : ι → ℕ}
  {M : ∀ q, Matrix (Fin (m q)) (Fin (s q)) ℝ} {mu : ∀ q, Matrix (Fin 1) (Fin (n q)) ℝ}
  {X : ∀ q, Matrix (Fin (s q)) (Fin (p q)) ℝ} {beta : ∀ q, Matrix (Fin (p q)) (Fin (n q)) ℝ}
  {W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ} {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
  {ε Y : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
  {U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ} {d : ∀ q, Ω q → Fin (m q) → ℝ}
  {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}
  (hk₀ : 0 < k₀) (hnc_le : ∀ q, n_c q ≤ n q)
  (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
  (hM : ∀ q, IsMappingMatrix (M q)) (hn : Tendsto n l atTop)
  (hms : Tendsto (fun q ↦ m q - s q) l atTop) (hW_orth : ∀ᶠ q in l, (onesCol (m q))ᵀ * W q = 0)
  (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
    lambdaMaxTotal hk₀ (W q) ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q))
  (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q)) l atTop)
  (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
  (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
  (hU : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
    (repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)) (U q ω) (d q ω))

section GeneralNoiseTheorem2

variable (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
    (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))))
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY

private lemma frobNormSq_ruvEstimate_sub_g_pop_isLittleOInProb [∀ q, IsProbabilityMeasure (μ q)]
    {k : ℕ} (hk_pos : 1 ≤ k) (hk_k₀ : k ≤ k₀) :
    IsLittleOInProb μ l (fun q ω ↦ |frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
        g_pop (n q) (W q) Sigma ((safeFirstCols (U q ω) k)ᵀ * W q)|)
      (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) := by
  let r_lam : ι → ℝ := fun q ↦ lambdaMinWithin hk₀ (hM q) (W q)
  let B : ∀ q, Ω q → Matrix (Fin k) (Fin k₀) ℝ :=
    fun q ω ↦ (safeFirstCols (U q ω) k)ᵀ * W q
  obtain ⟨_, _, hG_inv, hres_inv, _, herr_frob⟩ := subspace_bounds_of_le_k0 hk_pos hk_k₀ hnc_le
    hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU
  obtain ⟨C_W, hCW_pos, hW_ev⟩ := hW_cond1
  have hr_pos : ∀ᶠ q in l, 0 < r_lam q := hW_cond2.eventually (eventually_gt_atTop 0)
  have hW_ev' : ∀ᶠ q in l, ‖W q‖ ≤ Real.sqrt C_W * Real.sqrt (r_lam q) :=
    hW_ev.mono fun q hq ↦ by
      rw [lambdaMaxTotal_eq_sq_l2_opNorm] at hq
      exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
        ((Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_mul hCW_pos.le _))
  have hW_norm : ∃ C_W > 0, ∀ᶠ q in l, ‖W q‖ ≤ Real.sqrt (C_W * r_lam q) :=
    ⟨C_W, hCW_pos, hW_ev'.mono fun _ hq ↦ hq.trans_eq (Real.sqrt_mul hCW_pos.le _).symm⟩
  have hB_bigO : IsBigOInProb μ l (fun q ω ↦ ‖B q ω‖) (fun q ↦ Real.sqrt (r_lam q)) :=
    isBigOInProb_of_le_const (C := Real.sqrt C_W) (by
      filter_upwards [hW_ev', hU] with q hWq hUq ω
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hUk : ‖(safeFirstCols (U q ω) k)ᵀ‖ ≤ 1 := by
        rw [l2_opNorm_transpose]; exact l2_opNorm_safeFirstCols_le_one_of_decomp (hUq ω)
      exact ((l2_opNorm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hUk)).trans hWq)
  let lead : ∀ q, Ω q → ℝ := fun q ω ↦ frobNormSq (W q * (negControlSubmatrix (hnc_le q)
    (α q ω) * (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B q ω)ᵀ * (B q ω *
    (negControlSubmatrix (hnc_le q) (α q ω) * (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) *
    (B q ω)ᵀ)⁻¹ * B q ω * α q ω)
  have hpop_abs : IsLittleOInProb μ l (fun q ω ↦ |lead q ω - g_pop (n q) (W q) Sigma (B q ω)|)
      (fun q ↦ r_lam q * (n q : ℝ)) :=
    (frobNormSq_leadingTerm_sub_g_pop_isLittleOInProb hnc_le hnc_pos hn hr_pos W
      hW_norm hα B hB_bigO hG_inv hres_inv).mono_le (C := 1)
      (Eventually.of_forall fun _ _ ↦ (abs_abs _).le.trans_eq (one_mul _).symm)
  refine (herr_frob.add hpop_abs).mono_le (C := 1) (Eventually.of_forall fun q ω ↦ ?_)
  rw [one_mul, abs_abs]; exact (abs_sub_le _ (lead q ω) _).trans (le_abs_self _)

private lemma frobNormSq_ruvEstimate_k0_sub_trace_isLittleOInProb
    [∀ q, IsProbabilityMeasure (μ q)] :
    IsLittleOInProb μ l (fun q ω ↦ |frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
        (n q : ℝ) * (W q * Sigma * (W q)ᵀ).trace|)
      (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) := by
  have hk0_o := frobNormSq_ruvEstimate_sub_g_pop_isLittleOInProb hk₀ hnc_le hnc_pos hM hn hms
    hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY hk₀ le_rfl
  obtain ⟨hwp, _, _, _, _, _⟩ := subspace_bounds_of_le_k0 hk₀ le_rfl hnc_le hnc_pos hM hn hms
    hW_orth hW_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU
  refine hk0_o.congr_withProb (hwp.mono (Eventually.of_forall fun q ω ⟨_, _, hBSB, _, _, _⟩ ↦ ?_))
  have hdet := hBSB.det_pos; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  rw [g_pop_k0_eq (n q) (W q) (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)
    (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)]

/-- **Theorem 2 (general noise)**: under general noise `‖ε‖ = o_P(√(λ_m n))`, with probability
tending to `1` every under-fitted dimension `1 ≤ k < k₀` has squared Frobenius norm strictly below
that at `k₀` by at least `(1 / 2) * λ_min(Σ) * λ_m * n`. -/
theorem theorem2_underestimation_general_noise [∀ q, IsProbabilityMeasure (μ q)] :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    WithProbTendstoOne μ l fun q ω ↦
      ∀ k, 1 ≤ k → k < k₀ →
        (1 / 2) * hSigma.isHermitian.minEigenvalue * lambdaMinWithin hk₀ (hM q) (W q) *
          (n q : ℝ) ≤
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
            frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩; dsimp only
  have hk0_o := frobNormSq_ruvEstimate_k0_sub_trace_isLittleOInProb hk₀ hnc_le hnc_pos hM hn hms
    hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY
  have hper : ∀ k ∈ Finset.Ico 1 k₀, WithProbTendstoOne μ l fun q ω ↦
      (1 / 2) * hSigma.isHermitian.minEigenvalue * lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ) ≤
        frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) := by
    intro k hk_mem
    obtain ⟨hk_pos, hk_lt⟩ := Finset.mem_Ico.mp hk_mem
    have hk_o := frobNormSq_ruvEstimate_sub_g_pop_isLittleOInProb hk₀ hnc_le hnc_pos hM hn hms
      hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY hk_pos hk_lt.le
    obtain ⟨hwp, _, _, _, _, _⟩ := subspace_bounds_of_le_k0 hk_pos hk_lt.le hnc_le hnc_pos hM hn
      hms hW_orth hW_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU
    have hrem_o : IsLittleOInProb μ l (fun q ω ↦
        (frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
          (n q : ℝ) * (W q * Sigma * (W q)ᵀ).trace) -
        (frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
          g_pop (n q) (W q) Sigma ((safeFirstCols (U q ω) k)ᵀ * W q)))
        (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)) :=
      (hk0_o.add hk_o).mono_le (C := 1) (Eventually.of_forall fun q ω ↦
        (abs_sub _ _).trans ((le_abs_self _).trans_eq (one_mul _).symm))
    refine (hwp.and (hrem_o.withProbTendstoOne_le (half_pos hSigma.minEigenvalue_pos))).mono ?_
    filter_upwards [hW_cond2.eventually (eventually_gt_atTop 0),
      hn.eventually (eventually_gt_atTop 0)] with q hlam hnq ω ⟨⟨_, _, hBSB, _, _, _⟩, hrem⟩
    have hgap := (g_pop_sub_ge hk₀ (n q) (hM q) (W q) hSigma
      ((Matrix.isUnit_iff_isUnit_det _).mp hBSB.isUnit)).2.2.2.2
    have hpop_lb : hSigma.isHermitian.minEigenvalue * lambdaMinWithin hk₀ (hM q) (W q) *
        (n q : ℝ) ≤ (n q : ℝ) * (W q * Sigma * (W q)ᵀ).trace -
          g_pop (n q) (W q) Sigma ((safeFirstCols (U q ω) k)ᵀ * W q) :=
      (calc hSigma.isHermitian.minEigenvalue * lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)
          = hSigma.isHermitian.minEigenvalue * 1 * lambdaMinWithin hk₀ (hM q) (W q) *
              (n q : ℝ) := by ring
        _ ≤ hSigma.isHermitian.minEigenvalue * ((k₀ : ℝ) - (k : ℝ)) *
              lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ) := by
            have : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast hk_lt
            gcongr; exacts [hSigma.minEigenvalue_pos.le, by linarith]).trans hgap
    rw [abs_of_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _))] at hrem
    linarith [(abs_le.mp hrem).1]
  exact (WithProbTendstoOne.finset_all (Finset.Ico 1 k₀) hper).mono
    (Eventually.of_forall fun q ω h k hk1 hk_lt ↦ h k (Finset.mem_Ico.mpr ⟨hk1, hk_lt⟩))

/-- Existential `δ₁ > 0` form of general-noise Theorem 2. -/
theorem theorem2_underestimation_general_noise_exists [∀ q, IsProbabilityMeasure (μ q)] :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    ∃ δ₁ > 0, WithProbTendstoOne μ l fun q ω ↦
      ∀ k, 1 ≤ k → k < k₀ →
        δ₁ * hSigma.isHermitian.minEigenvalue * lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ) ≤
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
            frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) :=
  ⟨1 / 2, by norm_num, theorem2_underestimation_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth
    hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY⟩

/-- Explicit `min_{1 ≤ k < k₀}` (`Finset.inf'`) form of general-noise Theorem 2 when `2 ≤ k₀`. -/
theorem theorem2_underestimation_general_noise_inf [∀ q, IsProbabilityMeasure (μ q)]
    (hk₀_ge2 : 2 ≤ k₀) :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    ∃ δ₁ > 0, WithProbTendstoOne μ l fun q ω ↦
      δ₁ * hSigma.isHermitian.minEigenvalue * lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ) ≤
        (Finset.Ico 1 k₀).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hk₀_ge2⟩⟩ fun k ↦
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
            frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  exact ⟨1 / 2, by norm_num, (theorem2_underestimation_general_noise hk₀ hnc_le hnc_pos hM hn hms
    hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY).mono
    (Eventually.of_forall fun _ _ h ↦ (Finset.le_inf'_iff _ _).mpr fun k hm ↦
      h k (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2)⟩

end GeneralNoiseTheorem2

section IIDTheorem2

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
  {X₀ : Ω₀ → ℝ} (hm_rate : Tendsto (fun q ↦ (m q : ℝ) /
    (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) l (𝓝 0))
  (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0)
  (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
  (hε : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (ε q))
  (hε_id : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ ε q ω i j) X₀ (μ q) μ₀)
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hm_rate
  hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY

/-- **Theorem 2**: under the standing RUV-III assumptions and `m / (λ_m n) → 0`, with
probability tending to `1`, `frobNormSq (ruvEstimate k₀) - frobNormSq (ruvEstimate k)` is at least
`(1 / 2) * λ_min(Σ) * λ_m * n` simultaneously for all `1 ≤ k < k₀`. -/
theorem theorem2_underestimation [∀ q, IsProbabilityMeasure (μ q)] :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    WithProbTendstoOne μ l fun q ω ↦
      ∀ k, 1 ≤ k → k < k₀ →
        (1 / 2) * hSigma.isHermitian.minEigenvalue * lambdaMinWithin hk₀ (hM q) (W q) *
          (n q : ℝ) ≤
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
            frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) :=
  theorem2_underestimation_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2
    hSigma hα hβ_nc hU (opNorm_eps_isLittleOInProb_of_iid hk₀ hM hX₀_meas hX₀_mean hX₀_int4 hε
      hε_id hW_cond2 hn hm_rate) hY

/-- Existential `δ₁ > 0` form of Theorem 2. -/
theorem theorem2_underestimation_exists [∀ q, IsProbabilityMeasure (μ q)] :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    ∃ δ₁ > 0, WithProbTendstoOne μ l fun q ω ↦
      ∀ k, 1 ≤ k → k < k₀ →
        δ₁ * hSigma.isHermitian.minEigenvalue * lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ) ≤
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
            frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) :=
  ⟨1 / 2, by norm_num, theorem2_underestimation hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1
    hW_cond2 hSigma hα hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY⟩

/-- Explicit `min_{1 ≤ k < k₀}` (`Finset.inf'`) form of Theorem 2 when `2 ≤ k₀`. -/
theorem theorem2_underestimation_inf [∀ q, IsProbabilityMeasure (μ q)] (hk₀_ge2 : 2 ≤ k₀) :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    ∃ δ₁ > 0, WithProbTendstoOne μ l fun q ω ↦
      δ₁ * hSigma.isHermitian.minEigenvalue * lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ) ≤
        (Finset.Ico 1 k₀).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hk₀_ge2⟩⟩ fun k ↦
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
            frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) :=
  theorem2_underestimation_general_noise_inf hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1
    hW_cond2 hSigma hα hβ_nc hU (opNorm_eps_isLittleOInProb_of_iid hk₀ hM hX₀_meas hX₀_mean
      hX₀_int4 hε hε_id hW_cond2 hn hm_rate) hY hk₀_ge2

end IIDTheorem2

/-! ### 4. Corollary 1: Asymptotic Over-Selection `P(k̂ ≥ k₀) → 1` -/

/-- General deterministic-to-probabilistic bridge for Corollary 1: if `k_hat` maximizes
`frobNormSq (ruvEstimate ...)` over `1 ≤ k ≤ K` (with `k₀ ≤ K` eventually) w.p. → `1` and every
under-fitted `1 ≤ k < k₀` has strictly smaller squared Frobenius norm than `k₀` w.p. → `1`, then
`k₀ ≤ k_hat` w.p. → `1`. Handles `k₀ = 1` uniformly via `1 ≤ k_hat`. -/
theorem corollary1_of_underestimation_gap {ι : Type*} {Ω : ι → Type*}
    [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)} [∀ q, IsFiniteMeasure (μ q)]
    {l : Filter ι} {k₀ : ℕ} (hk₀ : 0 < k₀) {m n n_c : ι → ℕ} (hnc_le : ∀ q, n_c q ≤ n q)
    {U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ}
    {Y : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ} {K : ι → ℕ}
    (hK : ∀ᶠ q in l, k₀ ≤ K q) {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) (K q) (k_hat q ω))
    (hgap : WithProbTendstoOne μ l fun q ω ↦
      ∀ k, 1 ≤ k → k < k₀ →
        0 < frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω))) :
    WithProbTendstoOne μ l fun q ω ↦ k₀ ≤ k_hat q ω := by
  refine (hk_hat.and hgap).mono (hK.mono fun q hKq ω ⟨hmax, hgapq⟩ ↦ ?_)
  by_contra hlt; push Not at hlt
  linarith [hgapq (k_hat q ω) hmax.1 hlt, hmax.2.2 k₀ hk₀ hKq]

section GeneralNoiseCorollary1

include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU

/-- **Corollary 1 (general noise)**: under general noise `‖ε‖ = o_P(√(λ_m n))`, any maximizer
`k_hat` of `frobNormSq (ruvEstimate ...)` over `1 ≤ k ≤ K` (with `k₀ ≤ K` eventually) satisfies
`k₀ ≤ k_hat` with probability tending to `1`. -/
theorem corollary1_k_hat_ge_k0_general_noise [∀ q, IsProbabilityMeasure (μ q)]
    (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))))
    (hY : ∀ᶠ q in l, ∀ ω,
      Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
    {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q) {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) (K q) (k_hat q ω)) :
    WithProbTendstoOne μ l fun q ω ↦ k₀ ≤ k_hat q ω := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  have hthm2 := theorem2_underestimation_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth
    hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY
  dsimp only at hthm2
  refine corollary1_of_underestimation_gap hk₀ hnc_le hK hk_hat (hthm2.mono ?_)
  filter_upwards [hW_cond2.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_gt_atTop 0)] with q hlam hnq ω h k hk1 hk_lt
  exact (mul_pos (mul_pos (mul_pos (by norm_num) hSigma.minEigenvalue_pos) hlam)
    (Nat.cast_pos.mpr hnq)).trans_le (h k hk1 hk_lt)

end GeneralNoiseCorollary1

section IIDCorollary1

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
  {X₀ : Ω₀ → ℝ} (hm_rate : Tendsto (fun q ↦ (m q : ℝ) /
    (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) l (𝓝 0))
  (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0)
  (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
  (hε : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (ε q))
  (hε_id : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ ε q ω i j) X₀ (μ q) μ₀)
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hm_rate
  hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY

/-- **Corollary 1**: under the assumptions of Theorem 2, any maximizer `k_hat` of
`frobNormSq (ruvEstimate ...)` over `1 ≤ k ≤ K` (with `k₀ ≤ K` eventually) satisfies `k₀ ≤ k_hat`
with probability tending to `1`. -/
theorem corollary1_k_hat_ge_k0 [∀ q, IsProbabilityMeasure (μ q)]
    {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q) {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) (K q) (k_hat q ω)) :
    WithProbTendstoOne μ l fun q ω ↦ k₀ ≤ k_hat q ω :=
  corollary1_k_hat_ge_k0_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2
    hSigma hα hβ_nc hU (opNorm_eps_isLittleOInProb_of_iid hk₀ hM hX₀_meas hX₀_mean hX₀_int4 hε
      hε_id hW_cond2 hn hm_rate) hY hK hk_hat

/-- Explicit `Tendsto ... (𝓝 1)` probability-limit form of Corollary 1. -/
theorem corollary1_k_hat_ge_k0_tendsto [∀ q, IsProbabilityMeasure (μ q)]
    {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q) {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) (K q) (k_hat q ω)) :
    Tendsto (fun q ↦ (μ q).real {ω | k₀ ≤ k_hat q ω}) l (𝓝 1) :=
  (corollary1_k_hat_ge_k0 hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα
    hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hK hk_hat).tendsto_measureReal_one

/-- Corollary 1 specialized to the canonical maximizer `ruvDimHat`. -/
theorem corollary1_ruvDimHat_ge_k0 [∀ q, IsProbabilityMeasure (μ q)]
    {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q) :
    WithProbTendstoOne μ l fun q ω ↦ k₀ ≤ ruvDimHat (hnc_le q) (U q ω) (Y q ω) (K q) :=
  corollary1_k_hat_ge_k0 hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα
    hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hK
    (WithProbTendstoOne.eventually_forall (hK.mono fun q hq ω ↦
      ruvDimHat_isRuvDimMaximizer (hnc_le q) (U q ω) (Y q ω) (hk₀.trans_le hq)))

/-- Explicit `Tendsto ... (𝓝 1)` form of Corollary 1 specialized to `ruvDimHat`. -/
theorem corollary1_ruvDimHat_ge_k0_tendsto [∀ q, IsProbabilityMeasure (μ q)]
    {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q) :
    Tendsto (fun q ↦ (μ q).real {ω | k₀ ≤ ruvDimHat (hnc_le q) (U q ω) (Y q ω) (K q)}) l
      (𝓝 1) :=
  (corollary1_ruvDimHat_ge_k0 hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα
    hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hK).tendsto_measureReal_one

end IIDCorollary1

end MainTheorem2

end Papers.arxiv_2310_01918
