module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zlatko Drmač, Igor Mezić, "A Data Driven
   Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics",
   arXiv:2312.15837, https://arxiv.org/abs/2312.15837, DOI: https://doi.org/10.1137/24m1672584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15837.SpectralConvergence
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Data.Nat.Pairing

/-!
# Hilbert-Space Counterexamples for Implicit Hypotheses in Section 3.2

Concrete Hilbert-space counterexamples on `EuclideanSpace ℂ (Fin 2)`, `ℓ²(ℕ)`, `ℓ²(ℤ)`, and
`ℓ²(ℕ × ℤ)` witnessing the four statement discrepancies / implicit operator-class hypotheses in
Section 3.2 of Zlatko Drmač and Igor Mezić, *A Data Driven Koopman–Schur
Decomposition for Computational Analysis of Nonlinear Dynamics*, `arXiv:2312.15837`
(DOI `10.1137/24m1672584`).

## Main declarations
* `Papers.arxiv_2312_15837.singlePointResolventSeq`,
  `Papers.arxiv_2312_15837.zero_mem_commonResolventSet_singlePointResolventSeq`,
  `Papers.arxiv_2312_15837.neg_one_mem_commonResolventSet_singlePointResolventSeq`,
  `Papers.arxiv_2312_15837.convergesStrongly_opResolvent_zero_singlePointResolventSeq`,
  `Papers.arxiv_2312_15837.tendsto_norm_opResolvent_neg_one_singlePointResolventSeq`,
  `Papers.arxiv_2312_15837.not_convergesStronglyResolvent_singlePointResolventSeq`:
  strong resolvent convergence at `λ = 0 ∈ Γ` need not imply strong resolvent convergence at
  `λ = -1 ∈ Γ`.
* `Papers.arxiv_2312_15837.blockUnitaryOp`,
  `Papers.arxiv_2312_15837.blockUnitaryOp_mem_unitary`,
  `Papers.arxiv_2312_15837.spectrum_blockUnitaryOp_subset_sphere`,
  `Papers.arxiv_2312_15837.blockEigenval`, `Papers.arxiv_2312_15837.injective_blockEigenval`,
  `Papers.arxiv_2312_15837.blockEigenProj`,
  `Papers.arxiv_2312_15837.kato_properties_blockEigenProj`,
  `Papers.arxiv_2312_15837.natPrefixProj`, `Papers.arxiv_2312_15837.natPrefixProj_properties`,
  `Papers.arxiv_2312_15837.one_half_mem_commonResolventSet_blockUnitaryOp`,
  `Papers.arxiv_2312_15837.le_norm_opResolvent_galerkinCompression_blockUnitaryOp`,
  `Papers.arxiv_2312_15837.not_convergesStronglyResolvent_blockUnitaryOp`:
  an infinite-rank diagonalizable unitary on `ℓ²(ℕ)` whose prefix compressions fail strong
  resolvent convergence at `λ = 1 / 2 ∈ Γ`.
* `Papers.arxiv_2312_15837.nonNormalScalarOpFin2`,
  `Papers.arxiv_2312_15837.diagProjSeqFin2`,
  `Papers.arxiv_2312_15837.two_mem_spectrum_galerkinCompression_nonNormalScalarOpFin2`:
  a non-normal scalar-type spectral operator on `ℂ²` with `σ(U) = {1/2, -1/2} ⊂ D` whose
  orthogonal compression has `2 ∈ σ(P_0 U P_0) \ D̄`.
* `Papers.arxiv_2312_15837.bilateralShiftOp`, `Papers.arxiv_2312_15837.intBoxProj`,
  `Papers.arxiv_2312_15837.spectrum_galerkinCompression_bilateralShiftOp_inter_ball_eq_empty`:
  the unitary bilateral shift on `ℓ²(ℤ)` has `1 ∈ σ(W)` while all coordinate-box compressions
  are nilpotent and miss `Metric.ball 1 (1 / 2)`.
* `Papers.arxiv_2312_15837.denseUnitInterval`,
  `Papers.arxiv_2312_15837.radialBilateralShiftOp`, `Papers.arxiv_2312_15837.radialBoxProj`,
  `Papers.arxiv_2312_15837.isStarNormal_radialBilateralShiftOp`,
  `Papers.arxiv_2312_15837.spectrum_radialBilateralShiftOp_eq_closedBall`,
  `Papers.arxiv_2312_15837.convergesStronglyResolvent_radialBilateralShiftOp`,
  `Papers.arxiv_2312_15837.radialBilateralShiftOp_resolvent_counterexample`:
  the normal radially-weighted bilateral shift on `ℓ²(ℕ × ℤ)` has `σ(U) = D̄` and satisfies
  strong resolvent convergence on all of `Γ`, while its coordinate-box compressions are nonzero
  nilpotent (non-normal, non-scalar-type spectral) and miss `Metric.ball 1 (1 / 2)`.

## Source correspondence
* `KSD.tex` (`arXiv:2312.15837`, Section 3.2, lines 349–404):
  Definition 3.3, Lemma 3.4, Proposition 3.5, Lemma 3.6, and Theorem 3.7.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_15837
open Filter Topology ContinuousLinearMap TauCeti
open scoped InnerProductSpace ENNReal

/-! ### 1. Shared `ℓ²` basis, coordinate projections, and permutation operators -/

section LpHelpers

private def rankOneCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : H →L[ℂ] H := (innerSL ℂ u).smulRight v

@[simp] private lemma rankOneCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v x : H) : rankOneCLM u v x = ⟪u, x⟫_ℂ • v := rfl

private lemma hasFiniteRange_rankOneCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : (rankOneCLM u v : H →ₗ[ℂ] H).HasFiniteRange :=
  (LinearMap.HasFiniteRange.of_isNoetherian_rng
    (f := (innerSL ℂ u : H →ₗ[ℂ] ℂ))).comp_left (LinearMap.toSpanSingleton ℂ H v)

private def stdBasisLp {α : Type*} [DecidableEq α] (k : α) : lp (fun _ : α ↦ ℂ) 2 :=
  lp.single 2 k (1 : ℂ)

@[simp] private lemma stdBasisLp_apply {α : Type*} [DecidableEq α] (k i : α) :
    (stdBasisLp k : α → ℂ) i = if i = k then 1 else 0 := by
  rw [stdBasisLp, lp.single_apply, Pi.single_apply]

@[simp] private lemma inner_stdBasisLp_left {α : Type*} [DecidableEq α] (k : α)
    (x : lp (fun _ : α ↦ ℂ) 2) : ⟪stdBasisLp k, x⟫_ℂ = x k := by
  rw [lp.inner_eq_tsum]; have ht : ∀ i : α, ⟪(stdBasisLp k : α → ℂ) i, x i⟫_ℂ =
    if i = k then x i else 0 := fun i ↦ by rw [stdBasisLp_apply]; split_ifs <;> simp
  simp_rw [ht, tsum_ite_eq]

private def lpFinsetProj {α : Type*} [DecidableEq α] (s : Finset α) :
    lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2 :=
  ∑ k ∈ s, rankOneCLM (stdBasisLp k) (stdBasisLp k)

@[simp] private lemma lpFinsetProj_apply {α : Type*} [DecidableEq α] (s : Finset α)
    (x : lp (fun _ : α ↦ ℂ) 2) (i : α) :
    (lpFinsetProj s x : α → ℂ) i = if i ∈ s then x i else 0 := by
  have hv : ∀ t : Finset α, (lpFinsetProj t x : lp (fun _ : α ↦ ℂ) 2) =
      ∑ k ∈ t, x k • stdBasisLp k := fun t ↦ by simp [lpFinsetProj, sum_apply]
  rw [hv s]; induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      stdBasisLp_apply, ih]; by_cases hia : i = a <;> simp [hia, ha, Finset.mem_insert]

private lemma isIdempotentElem_lpFinsetProj {α : Type*} [DecidableEq α] (s : Finset α) :
    IsIdempotentElem (lpFinsetProj s) := by
  ext x i; simp only [mul_apply_eq_comp, lpFinsetProj_apply]; split_ifs <;> rfl

private lemma isSelfAdjoint_lpFinsetProj {α : Type*} [DecidableEq α] (s : Finset α) :
    IsSelfAdjoint (lpFinsetProj s) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext i; simp only [lpFinsetProj_apply]; split_ifs <;> simp

private lemma convergesStrongly_lpFinsetProj {α : Type*} [DecidableEq α] (s_seq : ℕ → Finset α)
    (hexh : ∀ i : α, ∀ᶠ N in atTop, i ∈ s_seq N) :
    ConvergesStrongly (fun N ↦ lpFinsetProj (s_seq N)) 1 := by
  rw [convergesStrongly_iff]; intro x
  have hsum : Tendsto (fun s : Finset α ↦ lpFinsetProj s x) atTop (𝓝 x) := by
    refine (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).congr fun s ↦ ?_
    ext i; rw [lpFinsetProj_apply]; induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply, ih]
      by_cases hia : i = a <;> simp [hia, ha, Finset.mem_insert]
  have hsub : ∀ t : Finset α, ∀ᶠ N in atTop, t ≤ s_seq N := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t _ ih => exact ((hexh a).and ih).mono fun N ⟨haN, htN⟩ b hb ↦
        (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ haN) (htN ·)
  change Tendsto (fun N ↦ lpFinsetProj (s_seq N) x) atTop (𝓝 ((1 : _ →L[ℂ] _) x))
  rw [one_apply_eq_self]
  exact hsum.comp (tendsto_atTop_atTop.mpr fun t ↦ (hsub t).exists_forall_of_atTop)

private def lpPermIso {α : Type*} (σ : α ≃ α) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : α ↦ ℂ) 2 where
  toFun x := ⟨fun i ↦ x (σ i), by
    change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact σ.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp x))⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun x := ⟨fun i ↦ x (σ.symm i), by
    change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact σ.symm.summable_iff.mpr ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp x))⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    simp only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), one_div]
    exact congrArg (· ^ (2 : ℝ≥0∞).toReal⁻¹) (σ.tsum_eq fun i ↦ ‖x i‖ ^ (2 : ℝ≥0∞).toReal)

private def lpPermCLM {α : Type*} (σ : α ≃ α) : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2 :=
  (lpPermIso σ).toLinearIsometry.toContinuousLinearMap

@[simp] private lemma lpPermCLM_apply {α : Type*} (σ : α ≃ α) (x : lp (fun _ : α ↦ ℂ) 2) (i : α) :
    lpPermCLM σ x i = x (σ i) := rfl

private lemma star_lpPermCLM {α : Type*} (σ : α ≃ α) : star (lpPermCLM σ) = lpPermCLM σ.symm := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact (show (∑' i, ⟪x (σ i), y i⟫_ℂ) = ∑' i, ⟪x (σ i), y (σ.symm (σ i))⟫_ℂ by
    congr 1; ext i; simp).trans (σ.tsum_eq fun j ↦ ⟪x j, y (σ.symm j)⟫_ℂ)

private lemma lpPermCLM_mem_unitary {α : Type*} (σ : α ≃ α) :
    lpPermCLM σ ∈ unitary (lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2) := by
  rw [Unitary.mem_iff, star_lpPermCLM]
  constructor <;> (ext x i; simp [mul_apply_eq_comp, one_apply_eq_self])

end LpHelpers

/-! ### 2. Single-point vs. all-point strong resolvent convergence on `ℓ²(ℕ)` (Definition 3.3) -/

section SinglePointResolventCounterexample

private abbrev stdBasisNat : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := stdBasisLp
private def spDelta (n : ℕ) : ℂ := 1 / ((n : ℂ) + 2)
private def spDiag (n : ℕ) : ℂ := -1 + spDelta n ^ 3
private def spOff (n : ℕ) : ℂ := -spDelta n * spDiag n

/-- Bounded operator sequence on `ℓ²(ℕ)` acting on `span(e_0, e_{n+1})` as `[[1, 0], [c_n, d_n]]`
(`d_n = -1 + (n+2)⁻³`, `c_n = -(n+2)⁻¹ d_n`) and as `1` elsewhere. -/
def singlePointResolventSeq (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  1 + spOff n • rankOneCLM (stdBasisNat 0) (stdBasisNat (n + 1)) +
    (spDiag n - 1) • rankOneCLM (stdBasisNat (n + 1)) (stdBasisNat (n + 1))

private def singlePointResolventInv (n : ℕ) (lam : ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (1 - lam)⁻¹ • 1 + (-spOff n / ((1 - lam) * (spDiag n - lam))) •
      rankOneCLM (stdBasisNat 0) (stdBasisNat (n + 1)) +
    ((spDiag n - lam)⁻¹ - (1 - lam)⁻¹) • rankOneCLM (stdBasisNat (n + 1)) (stdBasisNat (n + 1))

private lemma triBlock_mul (n : ℕ) (a b c a' b' c' : ℂ) :
    (a • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) +
        b • rankOneCLM (stdBasisNat 0) (stdBasisNat (n + 1)) +
        c • rankOneCLM (stdBasisNat (n + 1)) (stdBasisNat (n + 1))) *
      (a' • 1 + b' • rankOneCLM (stdBasisNat 0) (stdBasisNat (n + 1)) +
        c' • rankOneCLM (stdBasisNat (n + 1)) (stdBasisNat (n + 1))) =
      (a * a') • 1 + (a * b' + b * a' + c * b') • rankOneCLM (stdBasisNat 0) (stdBasisNat (n + 1)) +
      (a * c' + c * a' + c * c') • rankOneCLM (stdBasisNat (n + 1)) (stdBasisNat (n + 1)) := by
  have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  ext1 x; simp only [mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, rankOneCLM_apply,
    map_add, map_smul, inner_stdBasisLp_left, stdBasisLp_apply, ite_true,
    ite_eq_right_iff.mpr fun h : 0 = n + 1 ↦ (hne h.symm).elim]; module

private lemma notMem_spectrum_and_opResolvent_singlePoint (n : ℕ) {lam : ℂ}
    (h1 : 1 - lam ≠ 0) (hd : spDiag n - lam ≠ 0) :
    lam ∉ spectrum ℂ (singlePointResolventSeq n) ∧
      opResolvent (singlePointResolventSeq n) lam = singlePointResolventInv n lam := by
  have hsub : singlePointResolventSeq n - algebraMap ℂ _ lam =
      (1 - lam) • 1 + spOff n • rankOneCLM (stdBasisNat 0) (stdBasisNat (n + 1)) +
        (spDiag n - 1) • rankOneCLM (stdBasisNat (n + 1)) (stdBasisNat (n + 1)) := by
    rw [singlePointResolventSeq, Algebra.algebraMap_eq_smul_one]; module
  refine notMem_spectrum_and_opResolvent_eq_of_mul_eq_one ?_ ?_ <;>
    (rw [hsub, singlePointResolventInv, triBlock_mul]
     simp only [mul_inv_cancel₀ h1, inv_mul_cancel₀ h1]
     have h0a : (1 - lam) * (-spOff n / ((1 - lam) * (spDiag n - lam))) + spOff n * (1 - lam)⁻¹ +
         (spDiag n - 1) * (-spOff n / ((1 - lam) * (spDiag n - lam))) = 0 := by field_simp; ring
     have h0b : (1 - lam) * ((spDiag n - lam)⁻¹ - (1 - lam)⁻¹) + (spDiag n - 1) * (1 - lam)⁻¹ +
         (spDiag n - 1) * ((spDiag n - lam)⁻¹ - (1 - lam)⁻¹) = 0 := by field_simp; ring
     have h0c : (1 - lam)⁻¹ * spOff n + (-spOff n / ((1 - lam) * (spDiag n - lam))) * (1 - lam) +
         ((spDiag n - lam)⁻¹ - (1 - lam)⁻¹) * spOff n = 0 := by field_simp; ring
     have h0d : (1 - lam)⁻¹ * (spDiag n - 1) + ((spDiag n - lam)⁻¹ - (1 - lam)⁻¹) * (1 - lam) +
         ((spDiag n - lam)⁻¹ - (1 - lam)⁻¹) * (spDiag n - 1) = 0 := by field_simp; ring
     simp [h0a, h0b, h0c, h0d])

private lemma spDiag_re_bounds (n : ℕ) : -1 < (spDiag n).re ∧ (spDiag n).re ≤ -7 / 8 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [show spDiag n = ((-1 + (1 / ((n : ℝ) + 2)) ^ 3 : ℝ) : ℂ) by simp [spDiag, spDelta],
    Complex.ofReal_re]
  have := pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hn2) 3
  constructor <;> linarith [show (0 : ℝ) < (1 / ((n : ℝ) + 2)) ^ 3 by positivity]

private lemma notMem_spectrum_one_of_ne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {lam : ℂ} (hlam : lam ≠ 1) : lam ∉ spectrum ℂ (1 : H →L[ℂ] H) := by
  rw [spectrum.mem_iff, not_not]
  exact (show algebraMap ℂ (H →L[ℂ] H) lam - 1 = algebraMap ℂ _ (lam - 1) by simp) ▸
    (Units.mk0 (lam - 1) (sub_ne_zero.mpr hlam)).isUnit.map (algebraMap ℂ (H →L[ℂ] H))

/-- The origin `0` belongs to the common resolvent set `Γ` of `singlePointResolventSeq` and `1`. -/
theorem zero_mem_commonResolventSet_singlePointResolventSeq :
    (0 : ℂ) ∈ commonResolventSet singlePointResolventSeq 1 := by
  rw [mem_commonResolventSet_iff]; refine ⟨notMem_spectrum_one_of_ne zero_ne_one, fun n ↦
    (notMem_spectrum_and_opResolvent_singlePoint n (by norm_num) fun h0 ↦ ?_).1⟩
  linarith [(spDiag_re_bounds n).2, show (spDiag n).re = 0 by simpa using congrArg Complex.re h0]

/-- The point `-1` belongs to the common resolvent set `Γ` of `singlePointResolventSeq` and `1`. -/
theorem neg_one_mem_commonResolventSet_singlePointResolventSeq :
    (-1 : ℂ) ∈ commonResolventSet singlePointResolventSeq 1 := by
  rw [mem_commonResolventSet_iff]; refine ⟨notMem_spectrum_one_of_ne (by norm_num), fun n ↦
    (notMem_spectrum_and_opResolvent_singlePoint n (by norm_num) fun h0 ↦ ?_).1⟩
  linarith [(spDiag_re_bounds n).1,
    show (spDiag n).re + 1 = 0 by simpa [sub_neg_eq_add] using congrArg Complex.re h0]

/-- At `λ = 0 ∈ Γ`, `opResolvent (singlePointResolventSeq n) 0 → opResolvent 1 0` strongly. -/
theorem convergesStrongly_opResolvent_zero_singlePointResolventSeq :
    ConvergesStrongly (fun n ↦ opResolvent (singlePointResolventSeq n) 0) (opResolvent 1 0) := by
  rw [show opResolvent (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) 0 = 1 by
    rw [opResolvent_def]; simp, convergesStrongly_iff]
  intro x; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Summable fun k : ℕ ↦ ‖x k‖ ^ 2 := by
    simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hcoord : Tendsto (fun n : ℕ ↦ ‖x (n + 1)‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
      (hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1))).congr fun n ↦
        Real.sqrt_sq (norm_nonneg (x (n + 1)))
  have hd0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp; push_cast; ring
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (hd0.mul_const ‖x 0‖).add (hcoord.const_mul 3))
  have hd_ne : spDiag n ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith [(spDiag_re_bounds n).2]
  rw [(notMem_spectrum_and_opResolvent_singlePoint n (by norm_num) (by simpa using hd_ne)).2,
    one_apply_eq_self, show singlePointResolventInv n 0 x - x =
      (spDelta n * x 0 + ((spDiag n)⁻¹ - 1) * x (n + 1)) • stdBasisLp (n + 1) by
    rw [singlePointResolventInv, show -spOff n / ((1 - (0 : ℂ)) * (spDiag n - 0)) = spDelta n by
      rw [spOff]; field_simp [hd_ne]; ring]
    simp only [sub_zero, inv_one, one_smul, add_apply, smul_apply, one_apply_eq_self,
      rankOneCLM_apply, inner_stdBasisLp_left]; module,
    norm_smul, stdBasisLp, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
  have hdn : ‖spDelta n‖ = 1 / ((n : ℝ) + 2) := by
    rw [show spDelta n = ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) by simp [spDelta], Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hre := (spDiag_re_bounds n).2
  have hd_norm : 7 / 8 ≤ ‖spDiag n‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _); rw [abs_of_neg (by linarith)]; linarith
  have hd_inv_le : ‖(spDiag n)⁻¹ - 1‖ ≤ 3 := (norm_sub_le _ _).trans <| by
    rw [norm_inv, norm_one]; linarith [((inv_le_inv₀ (by linarith) (by norm_num)).mpr hd_norm).trans
      (by norm_num : (7 / 8 : ℝ)⁻¹ ≤ 2)]
  refine (norm_add_le (spDelta n * x 0) (((spDiag n)⁻¹ - 1) * x (n + 1))).trans ?_
  rw [norm_mul, norm_mul, hdn, one_div]; gcongr

/-- At `λ = -1 ∈ Γ`, `‖opResolvent (singlePointResolventSeq n) (-1) e_0‖ → +∞`. -/
theorem tendsto_norm_opResolvent_neg_one_singlePointResolventSeq :
    Tendsto (fun n ↦ ‖opResolvent (singlePointResolventSeq n) (-1) (lp.single 2 0 (1 : ℂ))‖)
      atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ ↦ ((n : ℝ) + 2) / 4) (fun n ↦ ?_)
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num))
  have hn2c : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hd_add : spDiag n - (-1 : ℂ) = spDelta n ^ 3 := by simp [spDiag]
  rw [(notMem_spectrum_and_opResolvent_singlePoint n (by norm_num)
    (hd_add ▸ pow_ne_zero 3 (one_div_ne_zero hn2c))).2]
  change _ ≤ ‖singlePointResolventInv n (-1) (stdBasisNat 0)‖; have hne := Nat.succ_ne_zero n
  have hvec : singlePointResolventInv n (-1) (stdBasisNat 0) = (1 / 2 : ℂ) • stdBasisNat 0 +
      (spDiag n * (((n : ℂ) + 2) ^ 2 / 2)) • stdBasisNat (n + 1) := by
    rw [singlePointResolventInv, show -spOff n / ((1 - (-1 : ℂ)) * (spDiag n - (-1))) =
        spDiag n * (((n : ℂ) + 2) ^ 2 / 2) by rw [hd_add, spOff, spDelta]; field_simp [hn2c]; ring]
    simp only [add_apply, smul_apply, one_apply_eq_self, rankOneCLM_apply, inner_stdBasisLp_left,
      stdBasisLp_apply, ite_true, ite_eq_right_iff.mpr fun h : n + 1 = 0 ↦ (hne h).elim, zero_smul]
    norm_num
  refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ (n + 1))
  rw [show (singlePointResolventInv n (-1) (stdBasisNat 0) : ℕ → ℂ) (n + 1) =
      spDiag n * (((n : ℂ) + 2) ^ 2 / 2) by
    rw [hvec, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul,
      Pi.smul_apply, stdBasisLp_apply, stdBasisLp_apply]; simp,
    norm_mul, show ‖(((n : ℂ) + 2) ^ 2 / 2)‖ = ((n : ℝ) + 2) ^ 2 / 2 by
      rw [show (((n : ℂ) + 2) ^ 2 / 2 : ℂ) = ((((n : ℝ) + 2) ^ 2 / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  have hre := (spDiag_re_bounds n).2
  have hd_norm : 1 / 2 ≤ ‖spDiag n‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _); rw [abs_of_neg (by linarith)]; linarith
  have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc ((n : ℝ) + 2) / 4 = (1 / 2) * (((n : ℝ) + 2) * 1 / 2) := by ring
    _ ≤ ‖spDiag n‖ * (((n : ℝ) + 2) ^ 2 / 2) := by gcongr; nlinarith

/-- Strong convergence of `R_{A_n}(0) → R_A(0)` at `0 ∈ Γ` does not imply
`ConvergesStronglyResolvent` on all of `Γ`. -/
theorem not_convergesStronglyResolvent_singlePointResolventSeq :
    ¬ ConvergesStronglyResolvent singlePointResolventSeq 1 := by
  intro hconv
  have h1 := convergesStrongly_iff.mp (convergesStronglyResolvent_iff.mp hconv (-1)
    neg_one_mem_commonResolventSet_singlePointResolventSeq) (lp.single 2 0 (1 : ℂ))
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ h1).exists_norm_le
  obtain ⟨N, hN⟩ :=
    (tendsto_atTop.mp tendsto_norm_opResolvent_neg_one_singlePointResolventSeq (C + 1)).exists
  linarith [hC _ ⟨N, rfl⟩]

end SinglePointResolventCounterexample

/-! ### 3. Infinite-rank diagonalizable unitary Kato expansion on `ℓ²(ℕ)` (Lemma 3.4) -/

section InfiniteKatoCounterexample

private def lpDiagCLM (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ w n * x n, by
        change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
        refine ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp x)).of_nonneg_of_le
          (fun _ ↦ by positivity) fun n ↦ ?_
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
        exact pow_le_pow_left₀ (by positivity)
          ((norm_mul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) (hw n))) 2⟩
      map_add' := fun x y ↦ by ext n; exact mul_add (w n) (x n) (y n)
      map_smul' := fun c x ↦ by ext n; exact mul_left_comm (w n) c (x n) }
    1 fun x ↦ by
      rw [one_mul]; refine lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (norm_nonneg x) fun s ↦ (Finset.sum_le_sum fun n _ ↦ ?_).trans
          (lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x s)
      change ‖w n * x n‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x n‖ ^ (2 : ℝ≥0∞).toReal
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
      exact pow_le_pow_left₀ (by positivity)
        ((norm_mul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) (hw n))) 2

@[simp] private lemma lpDiagCLM_apply (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : lpDiagCLM w hw x n = w n * x n := rfl

private lemma star_lpDiagCLM (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    star (lpDiagCLM w hw) = lpDiagCLM (fun n ↦ star (w n)) (fun n ↦ by simpa using hw n) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext n
  simp [RCLike.inner_apply, mul_assoc, mul_left_comm]

private def pairSwapEquiv : ℕ ≃ ℕ where
  toFun n := if n % 2 = 0 then n + 1 else n - 1
  invFun n := if n % 2 = 0 then n + 1 else n - 1
  left_inv n := by dsimp; split_ifs <;> omega
  right_inv n := by dsimp; split_ifs <;> omega

private lemma pairSwapEquiv_div_two (n : ℕ) : pairSwapEquiv n / 2 = n / 2 := by
  dsimp [pairSwapEquiv]; split_ifs <;> omega

private lemma pairSwapEquiv_involutive (n : ℕ) : pairSwapEquiv (pairSwapEquiv n) = n :=
  pairSwapEquiv.left_inv n

private def rotTheta (k : ℕ) : ℝ := 1 / ((k : ℝ) + 3)
private def rotPhase (k : ℕ) : ℂ := Complex.exp ((rotTheta k : ℂ) * Complex.I)
private def rotSin : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)

private lemma norm_rotPhase (k : ℕ) : ‖rotPhase k‖ = 1 := Complex.norm_exp_ofReal_mul_I (rotTheta k)

private lemma star_rotPhase_mul_self (k : ℕ) : star (rotPhase k) * rotPhase k = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rotPhase]
  norm_num

private lemma rotSin_sq : rotSin ^ 2 = 3 / 4 := by
  rw [show rotSin ^ 2 = (((Real.sqrt 3 / 2) ^ 2 : ℝ) : ℂ) by simp [rotSin], div_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

private lemma norm_rotDiag_le (n : ℕ) : ‖rotPhase (n / 2) * (1 / 2 : ℂ)‖ ≤ 1 := by
  rw [norm_mul, norm_rotPhase]; norm_num

private lemma norm_rotOff_le (n : ℕ) :
    ‖rotPhase (n / 2) * (if n % 2 = 0 then -rotSin else rotSin)‖ ≤ 1 := by
  rw [norm_mul, norm_rotPhase, one_mul]
  have hs : ‖rotSin‖ ≤ 1 := by
    rw [rotSin, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸
      Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)]
  split_ifs <;> simpa using hs

/-- Block-diagonal unitary operator `U = ⨁_{k ≥ 0} e^{i / (k + 3)} R_{π/3}` on `ℓ²(ℕ)`. -/
def blockUnitaryOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lpDiagCLM (fun n ↦ rotPhase (n / 2) * (1 / 2 : ℂ)) norm_rotDiag_le +
    lpDiagCLM (fun n ↦ rotPhase (n / 2) * (if n % 2 = 0 then -rotSin else rotSin))
      norm_rotOff_le * lpPermCLM pairSwapEquiv

private lemma blockUnitaryOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    blockUnitaryOp x n = rotPhase (n / 2) * ((1 / 2 : ℂ) * x n +
      (if n % 2 = 0 then -rotSin else rotSin) * x (pairSwapEquiv n)) := by
  simp only [blockUnitaryOp, add_apply, mul_apply_eq_comp, lp.coeFn_add, Pi.add_apply,
    lpDiagCLM_apply, lpPermCLM_apply]; ring

private lemma star_blockUnitaryOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (star blockUnitaryOp x : ℕ → ℂ) n = star (rotPhase (n / 2)) * ((1 / 2 : ℂ) * x n +
      (if n % 2 = 0 then rotSin else -rotSin) * x (pairSwapEquiv n)) := by
  have hs_star : star rotSin = rotSin := by simp [rotSin]
  rw [blockUnitaryOp, star_add, star_mul, star_lpPermCLM, show pairSwapEquiv.symm = pairSwapEquiv
    from rfl, star_lpDiagCLM, star_lpDiagCLM]
  simp only [add_apply, mul_apply_eq_comp, lp.coeFn_add, Pi.add_apply, lpDiagCLM_apply,
    lpPermCLM_apply, pairSwapEquiv_div_two]
  by_cases hn : n % 2 = 0
  · have hp : pairSwapEquiv n % 2 ≠ 0 := by dsimp [pairSwapEquiv]; simp [hn]; omega
    simp only [hn, ite_true, ite_eq_right_iff.mpr fun h ↦ (hp h).elim, star_mul', hs_star]
    norm_num; ring
  · have hp : pairSwapEquiv n % 2 = 0 := by dsimp [pairSwapEquiv]; simp [hn]; omega
    simp only [hn, hp, ite_true, ite_false, star_mul', star_neg, hs_star]; norm_num; ring

/-- The block-diagonal operator `blockUnitaryOp` is unitary on `ℓ²(ℕ)`. -/
theorem blockUnitaryOp_mem_unitary :
    blockUnitaryOp ∈ unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  rw [Unitary.mem_iff]; have hph : ∀ m, rotPhase m * star (rotPhase m) = 1 := fun m ↦
    mul_comm (star (rotPhase m)) (rotPhase m) ▸ star_rotPhase_mul_self m
  constructor <;> ext x n <;> simp only [mul_apply_eq_comp, one_apply_eq_self,
      star_blockUnitaryOp_apply, blockUnitaryOp_apply, pairSwapEquiv_div_two,
      pairSwapEquiv_involutive]
  · by_cases hn : n % 2 = 0
    · have hp : pairSwapEquiv n % 2 ≠ 0 := by dsimp [pairSwapEquiv]; simp [hn]; omega
      simp only [hn, ite_true, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
      calc _ = (star (rotPhase (n / 2)) * rotPhase (n / 2)) *
              (((1 / 4 : ℂ) + rotSin ^ 2) * x n) := by ring
        _ = x n := by rw [star_rotPhase_mul_self, rotSin_sq]; ring
    · have hp : pairSwapEquiv n % 2 = 0 := by dsimp [pairSwapEquiv]; simp [hn]; omega
      simp only [hn, hp, ite_true, ite_false]
      calc _ = (star (rotPhase (n / 2)) * rotPhase (n / 2)) *
              (((1 / 4 : ℂ) + rotSin ^ 2) * x n) := by ring
        _ = x n := by rw [star_rotPhase_mul_self, rotSin_sq]; ring
  · by_cases hn : n % 2 = 0
    · have hp : pairSwapEquiv n % 2 ≠ 0 := by dsimp [pairSwapEquiv]; simp [hn]; omega
      simp only [hn, ite_true, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
      calc _ = (rotPhase (n / 2) * star (rotPhase (n / 2))) *
              (((1 / 4 : ℂ) + rotSin ^ 2) * x n) := by ring
        _ = x n := by rw [hph, rotSin_sq]; ring
    · have hp : pairSwapEquiv n % 2 = 0 := by dsimp [pairSwapEquiv]; simp [hn]; omega
      simp only [hn, hp, ite_true, ite_false]
      calc _ = (rotPhase (n / 2) * star (rotPhase (n / 2))) *
              (((1 / 4 : ℂ) + rotSin ^ 2) * x n) := by ring
        _ = x n := by rw [hph, rotSin_sq]; ring

/-- The spectrum of `blockUnitaryOp` lies on the unit circle `Metric.sphere 0 1`. -/
theorem spectrum_blockUnitaryOp_subset_sphere :
    spectrum ℂ blockUnitaryOp ⊆ Metric.sphere 0 1 :=
  spectrum.subset_circle_of_unitary blockUnitaryOp_mem_unitary

/-- Simple unit-circle eigenvalues `λ_{2k} = e^{i/(k+3)}(1/2 + i√3/2)` and
`λ_{2k+1} = e^{i/(k+3)}(1/2 - i√3/2)` of `blockUnitaryOp`. -/
def blockEigenval (j : ℕ) : ℂ :=
  rotPhase (j / 2) * ((1 / 2 : ℂ) + (if j % 2 = 0 then 1 else -1) * rotSin * Complex.I)

private lemma norm_rotPhase_sub_one_bounds (k : ℕ) :
    rotTheta k / 2 ≤ ‖rotPhase k - 1‖ ∧ ‖rotPhase k - 1‖ ≤ 2 * rotTheta k := by
  set z : ℂ := (rotTheta k : ℂ) * Complex.I
  have hth_pos : 0 < rotTheta k := by dsimp [rotTheta]; positivity
  have hth_le : rotTheta k ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hz_norm : ‖z‖ = rotTheta k := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hth_pos.le]
  have hz1 : ‖z‖ ≤ 1 := hz_norm.trans_le (hth_le.trans (by norm_num))
  refine ⟨?_, (Complex.norm_exp_sub_one_le hz1).trans_eq (by rw [hz_norm])⟩
  have hquad : ‖rotPhase k - 1 - z‖ ≤ ‖z‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hz1
  have htri : ‖z‖ ≤ ‖rotPhase k - 1‖ + ‖rotPhase k - 1 - z‖ :=
    (congrArg norm (by ring : z = (rotPhase k - 1) - (rotPhase k - 1 - z))).trans_le
      (norm_sub_le _ _)
  rw [hz_norm] at hquad htri; nlinarith

/-- All eigenvalues `blockEigenval j` have multiplicity one (pairwise distinct). -/
theorem injective_blockEigenval : Function.Injective blockEigenval := by
  intro i j hij; let ω (p : Bool) : ℂ := (1 / 2 : ℂ) + (if p then 1 else -1) * rotSin * Complex.I
  have hω_norm : ∀ p, ‖ω p‖ = 1 := fun p ↦ by
    have hsq : ‖ω p‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; cases p <;> simp [ω, rotSin] <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [norm_nonneg (ω p)]
  have hb : ∀ m, ‖blockEigenval m - ω (decide (m % 2 = 0))‖ ≤ 2 / 3 := fun m ↦ by
    have hf : blockEigenval m - ω (decide (m % 2 = 0)) =
        (rotPhase (m / 2) - 1) * ω (decide (m % 2 = 0)) := by
      by_cases hm : m % 2 = 0 <;> simp [blockEigenval, ω, hm] <;> ring
    have hth : rotTheta (m / 2) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (m / 2)])
    rw [hf, norm_mul, hω_norm, mul_one]
    exact (norm_rotPhase_sub_one_bounds (m / 2)).2.trans (by linarith)
  have hpar : (i % 2 = 0) = (j % 2 = 0) := by
    by_contra hne
    have hdiff : ‖ω true - ω false‖ = Real.sqrt 3 := by
      rw [show ω true - ω false = ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I by simp [ω, rotSin]; ring,
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
    have h43 : ‖ω (decide (i % 2 = 0)) - ω (decide (j % 2 = 0))‖ ≤ 4 / 3 :=
      (congrArg norm (by rw [hij]; abel_nf : ω (decide (i % 2 = 0)) - ω (decide (j % 2 = 0)) =
        (ω (decide (i % 2 = 0)) - blockEigenval i) +
          (blockEigenval j - ω (decide (j % 2 = 0))))).trans_le <|
        (norm_add_le _ _).trans (by rw [norm_sub_rev]; linarith [hb i, hb j])
    have hsq3 : (4 / 3 : ℝ) < Real.sqrt 3 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
    · exact hne (by simp [hi, hj])
    · simp only [hi, hj, decide_true, decide_false] at h43; linarith
    · simp only [hi, hj, decide_true, decide_false] at h43; rw [norm_sub_rev] at h43; linarith
    · exact hne (by simp [hi, hj])
  have hrot : rotPhase (i / 2) = rotPhase (j / 2) := by
    refine mul_right_cancel₀
      (norm_ne_zero_iff.mp (by rw [hω_norm (decide (i % 2 = 0))]; norm_num)) ?_
    by_cases hi : i % 2 = 0
    · have hj : j % 2 = 0 := Eq.mp hpar hi; simpa [blockEigenval, ω, hi, hj] using hij
    · have hj : j % 2 ≠ 0 := mt (Eq.mpr hpar) hi; simpa [blockEigenval, ω, hi, hj] using hij
  have hdiv : i / 2 = j / 2 := by
    set δ : ℝ := rotTheta (i / 2) - rotTheta (j / 2)
    have hexp : Complex.exp ((δ : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr hrot
    have hi0 : 0 < rotTheta (i / 2) := by dsimp [rotTheta]; positivity
    have hj0 : 0 < rotTheta (j / 2) := by dsimp [rotTheta]; positivity
    have hi3 : rotTheta (i / 2) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) (i / 2)])
    have hj3 : rotTheta (j / 2) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) (j / 2)])
    have hδ_le : |δ| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzn : ‖(δ : ℂ) * Complex.I‖ = |δ| := by simp [Real.norm_eq_abs]
    have hq := Complex.norm_exp_sub_one_sub_id_le (x := (δ : ℂ) * Complex.I) (by rw [hzn]; linarith)
    rw [hexp, sub_self, zero_sub, norm_neg, hzn] at hq
    have hδ0 : δ = 0 := abs_eq_zero.mp (by nlinarith [abs_nonneg δ])
    have hth_eq : (((i / 2 : ℕ) : ℝ) + 3)⁻¹ = (((j / 2 : ℕ) : ℝ) + 3)⁻¹ := by
      simpa [rotTheta, one_div] using sub_eq_zero.mp hδ0
    exact Nat.cast_injective (R := ℝ) (by linarith [inv_inj.mp hth_eq])
  by_cases hi : i % 2 = 0
  · have := Eq.mp hpar hi; omega
  · have := mt (Eq.mpr hpar) hi; omega

private def blockEigenvec (j : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • stdBasisLp (2 * (j / 2)) +
    ((if j % 2 = 0 then -Complex.I else Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
      stdBasisLp (2 * (j / 2) + 1)

/-- Orthonormal rank-one Kato eigenprojections `P^s_j = |v_j⟩⟨v_j|` of `blockUnitaryOp`. -/
def blockEigenProj (j : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  rankOneCLM (blockEigenvec j) (blockEigenvec j)

private lemma orthonormal_blockEigenvec : Orthonormal ℂ blockEigenvec := by
  have hsq2 : (((Real.sqrt 2 : ℂ)⁻¹)) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [orthonormal_iff_ite]; intro i j
  simp only [blockEigenvec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_stdBasisLp_left, stdBasisLp_apply]
  by_cases hdiv : i / 2 = j / 2
  · rw [hdiv]; by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
    · simp [hj, show i = j by omega, Complex.ofReal_inv]; ring_nf; rw [hsq2, Complex.I_sq]; norm_num
    · simp [hi, hj, show i ≠ j by omega, Complex.ofReal_inv]
      ring_nf; rw [hsq2, Complex.I_sq]; norm_num
    · simp [hi, hj, show i ≠ j by omega, Complex.ofReal_inv]
      ring_nf; rw [hsq2, Complex.I_sq]; norm_num
    · simp [hj, show i = j by omega, Complex.ofReal_inv]; ring_nf; rw [hsq2, Complex.I_sq]; norm_num
  · simp [show i ≠ j from fun h ↦ hdiv (h ▸ rfl), show 2 * (i / 2) ≠ 2 * (j / 2) by omega,
      show 2 * (i / 2) + 1 ≠ 2 * (j / 2) by omega, show 2 * (i / 2) ≠ 2 * (j / 2) + 1 by omega]

private lemma blockUnitaryOp_stdBasis_even (k : ℕ) :
    blockUnitaryOp (stdBasisLp (2 * k)) =
      rotPhase k • ((1 / 2 : ℂ) • stdBasisLp (2 * k) + rotSin • stdBasisLp (2 * k + 1)) := by
  ext n; rw [blockUnitaryOp_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, stdBasisLp_apply, stdBasisLp_apply]
  by_cases hn0 : n = 2 * k
  · subst hn0; simp [pairSwapEquiv, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  · by_cases hn1 : n = 2 * k + 1
    · subst hn1
      simp [pairSwapEquiv, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    · have hp : pairSwapEquiv n ≠ 2 * k := fun hp ↦ by
        have := pairSwapEquiv_involutive n; rw [hp] at this
        simp [pairSwapEquiv, show (2 * k) % 2 = 0 by omega] at this; omega
      simp [hn0, hn1, hp]

private lemma blockUnitaryOp_stdBasis_odd (k : ℕ) :
    blockUnitaryOp (stdBasisLp (2 * k + 1)) =
      rotPhase k • (-rotSin • stdBasisLp (2 * k) + (1 / 2 : ℂ) • stdBasisLp (2 * k + 1)) := by
  ext n; rw [blockUnitaryOp_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, stdBasisLp_apply, stdBasisLp_apply]
  by_cases hn0 : n = 2 * k
  · subst hn0; simp [pairSwapEquiv, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
  · by_cases hn1 : n = 2 * k + 1
    · subst hn1
      simp [pairSwapEquiv, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    · have hp : pairSwapEquiv n ≠ 2 * k + 1 := fun hp ↦ by
        have := pairSwapEquiv_involutive n; rw [hp] at this
        simp [pairSwapEquiv, show (2 * k + 1) % 2 = 1 by omega] at this; omega
      simp [hn0, hn1, hp]

private lemma blockUnitaryOp_blockEigenvec (j : ℕ) :
    blockUnitaryOp (blockEigenvec j) = blockEigenval j • blockEigenvec j := by
  rw [blockEigenvec, map_add, map_smul, map_smul, blockUnitaryOp_stdBasis_even,
    blockUnitaryOp_stdBasis_odd]
  ext n; simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    stdBasisLp_apply]
  by_cases hj : j % 2 = 0 <;> simp only [blockEigenval, hj, ite_true, ite_false] <;> ring_nf <;>
    rw [Complex.I_sq] <;> ring

/-- The rank-one Kato eigenprojections `blockEigenProj j` are self-adjoint, idempotent,
finite-rank, pairwise orthogonal, and sum unconditionally pointwise to `blockUnitaryOp`
with zero nilpotent part (`D_j = 0`). -/
theorem kato_properties_blockEigenProj :
    (∀ j, IsIdempotentElem (blockEigenProj j)) ∧ (∀ j, IsSelfAdjoint (blockEigenProj j)) ∧
    (∀ j, (blockEigenProj j : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).HasFiniteRange) ∧
    (∀ i j, i ≠ j → blockEigenProj i * blockEigenProj j = 0) ∧
    (∀ x, HasSum (fun j ↦ (blockEigenval j • blockEigenProj j) x) (blockUnitaryOp x)) := by
  have horth := orthonormal_iff_ite.mp orthonormal_blockEigenvec
  refine ⟨fun j ↦ by
      ext1 y; simp [blockEigenProj, mul_apply_eq_comp, orthonormal_blockEigenvec.1 j],
    fun j ↦ ?_, fun j ↦ hasFiniteRange_rankOneCLM _ _,
    fun i j hij ↦ by ext1 y; simp [blockEigenProj, mul_apply_eq_comp, horth i j, hij], fun x ↦ ?_⟩
  · rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_
    simp [ContinuousLinearMap.adjoint_inner_right, blockEigenProj, inner_smul_left,
      inner_smul_right, inner_conj_symm, mul_comm]
  · have hbot : (Submodule.span ℂ (Set.range blockEigenvec))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro y hy
      have hv : ∀ j, ⟪blockEigenvec j, y⟫_ℂ = 0 := fun j ↦ inner_eq_zero_symm.mp <|
        (Submodule.mem_orthogonal' _ y).mp hy _ (Submodule.subset_span ⟨j, rfl⟩)
      ext n; set k := n / 2; have h0 := hv (2 * k); have h1 := hv (2 * k + 1)
      have hc0 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
      simp only [blockEigenvec, show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
        show (2 * k) % 2 = 0 by omega, show ¬((2 * k + 1) % 2 = 0) by omega, ite_true, ite_false,
        inner_add_left, inner_smul_left, inner_stdBasisLp_left, map_mul, Complex.conj_ofReal,
        Complex.conj_I, map_neg, neg_neg] at h0 h1
      have heven : y (2 * k) = 0 := mul_left_cancel₀ hc0 (by linear_combination (h0 + h1) / 2)
      have hodd : y (2 * k + 1) = 0 := by
        rw [heven, mul_zero, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc0)
      rcases (by omega : n = 2 * k ∨ n = 2 * k + 1) with hnk | hnk <;> simp [hnk, heven, hodd]
    let b := HilbertBasis.mkOfOrthogonalEqBot orthonormal_blockEigenvec hbot
    refine ((b.hasSum_repr x).mapL blockUnitaryOp).congr_fun fun j ↦ ?_
    rw [map_smul, b.repr_apply_apply, show ⇑b = blockEigenvec from
      HilbertBasis.coe_mkOfOrthogonalEqBot _ _, blockUnitaryOp_blockEigenvec]
    simp [blockEigenProj, smul_smul, mul_comm]

/-- Canonical finite-prefix orthogonal projections `P_N` onto `span(e_0, ..., e_N)` in `ℓ²(ℕ)`. -/
def natPrefixProj (N : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lpFinsetProj (Finset.range (N + 1))

/-- Each `natPrefixProj N` is an orthogonal projection and `natPrefixProj → 1` strongly. -/
theorem natPrefixProj_properties :
    (∀ N, IsIdempotentElem (natPrefixProj N)) ∧ (∀ N, IsSelfAdjoint (natPrefixProj N)) ∧
    ConvergesStrongly natPrefixProj 1 :=
  ⟨fun _ ↦ isIdempotentElem_lpFinsetProj _, fun _ ↦ isSelfAdjoint_lpFinsetProj _,
    convergesStrongly_lpFinsetProj _ fun i ↦
      Filter.eventually_atTop.mpr ⟨i, fun _ hN ↦ Finset.mem_range.mpr (by omega)⟩⟩

private lemma commute_lpFinsetProj_even_blockUnitaryOp (m : ℕ) :
    Commute (lpFinsetProj (Finset.range (2 * m))) blockUnitaryOp := by
  ext x n; simp only [mul_apply_eq_comp, lpFinsetProj_apply, blockUnitaryOp_apply, Finset.mem_range]
  have hp : pairSwapEquiv n < 2 * m ↔ n < 2 * m := by have := pairSwapEquiv_div_two n; omega
  by_cases hn : n < 2 * m <;> simp [hn, hp]

private lemma notMem_spectrum_half_blockUnitaryOp : (1 / 2 : ℂ) ∉ spectrum ℂ blockUnitaryOp := by
  intro hmem; have hsph := spectrum_blockUnitaryOp_subset_sphere hmem
  rw [Metric.mem_sphere, dist_zero_right] at hsph; norm_num at hsph

private lemma threeProj_mul {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] {P₁ P₂ X Y : R} (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂)
    (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0) (hX : P₁ * X = X * P₁) (c₁ c₂ d₁ d₂ : ℂ) :
    (P₁ * X + c₁ • P₂ + d₁ • (1 - P₁ - P₂)) * (P₁ * Y + c₂ • P₂ + d₂ • (1 - P₁ - P₂)) =
      P₁ * (X * Y) + (c₁ * c₂) • P₂ + (d₁ * d₂) • (1 - P₁ - P₂) := by
  set P₃ : R := 1 - P₁ - P₂
  have h13 : P₁ * P₃ = 0 := by dsimp [P₃]; rw [mul_sub, mul_sub, mul_one, hP₁, h12]; abel
  have h31 : P₃ * P₁ = 0 := by dsimp [P₃]; rw [sub_mul, sub_mul, one_mul, hP₁, h21]; abel
  have h23 : P₂ * P₃ = 0 := by dsimp [P₃]; rw [mul_sub, mul_sub, mul_one, h21, hP₂]; abel
  have h32 : P₃ * P₂ = 0 := by dsimp [P₃]; rw [sub_mul, sub_mul, one_mul, h12, hP₂]; abel
  have h33 : P₃ * P₃ = P₃ := by dsimp [P₃]; rw [sub_mul, sub_mul, one_mul, h13, h23]; abel
  have t11 : (P₁ * X) * (P₁ * Y) = P₁ * (X * Y) := by
    rw [← mul_assoc, mul_assoc P₁ X P₁, ← hX, ← mul_assoc, hP₁, mul_assoc]
  have t12 : (P₁ * X) * (c₂ • P₂) = 0 := by
    rw [mul_smul_comm, hX, mul_assoc, h12, mul_zero, smul_zero]
  have t13 : (P₁ * X) * (d₂ • P₃) = 0 := by
    rw [mul_smul_comm, hX, mul_assoc, h13, mul_zero, smul_zero]
  have t21 : (c₁ • P₂) * (P₁ * Y) = 0 := by
    rw [smul_mul_assoc, ← mul_assoc, h21, zero_mul, smul_zero]
  have t31 : (d₁ • P₃) * (P₁ * Y) = 0 := by
    rw [smul_mul_assoc, ← mul_assoc, h31, zero_mul, smul_zero]
  rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, t11, t12, t13,
    t21, t31, smul_mul_assoc, mul_smul_comm, smul_smul, hP₂, smul_mul_assoc, mul_smul_comm,
    smul_smul, h23, smul_zero, smul_mul_assoc, mul_smul_comm, smul_smul, h32, smul_zero,
    smul_mul_assoc, mul_smul_comm, smul_smul, h33]; abel

private def evenCompressionInv (k : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lpFinsetProj (Finset.range (2 * k)) * opResolvent blockUnitaryOp (1 / 2) +
    (rotPhase k * (1 / 2 : ℂ) - 1 / 2)⁻¹ • rankOneCLM (stdBasisLp (2 * k)) (stdBasisLp (2 * k)) +
    (-2 : ℂ) • (1 - lpFinsetProj (Finset.range (2 * k)) -
      rankOneCLM (stdBasisLp (2 * k)) (stdBasisLp (2 * k)))

private lemma galerkinCompression_even_eq (k : ℕ) :
    galerkinCompression natPrefixProj blockUnitaryOp (2 * k) =
      lpFinsetProj (Finset.range (2 * k)) * blockUnitaryOp +
        (rotPhase k * (1 / 2 : ℂ)) • rankOneCLM (stdBasisLp (2 * k)) (stdBasisLp (2 * k)) := by
  ext x n; simp only [galerkinCompression_apply, natPrefixProj, mul_apply_eq_comp, add_apply,
    smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, lpFinsetProj_apply,
    Finset.mem_range, blockUnitaryOp_apply, rankOneCLM_apply, inner_stdBasisLp_left,
    stdBasisLp_apply]
  by_cases hn1 : n < 2 * k
  · have hp2 : pairSwapEquiv n < 2 * k + 1 := by have := pairSwapEquiv_div_two n; omega
    simp [hn1, show n < 2 * k + 1 by omega, hp2, show n ≠ 2 * k by omega]
  · by_cases hnk : n = 2 * k
    · subst hnk; have he0 : (2 * k) % 2 = 0 := by omega
      simp [show pairSwapEquiv (2 * k) = 2 * k + 1 by simp [pairSwapEquiv, he0],
        show (2 * k) / 2 = k by omega]; ring
    · simp [hn1, hnk, show ¬(n < 2 * k + 1) by omega]

private lemma commute_lpFinsetProj_even_opResolvent (m : ℕ) :
    lpFinsetProj (Finset.range (2 * m)) * opResolvent blockUnitaryOp (1 / 2) =
      opResolvent blockUnitaryOp (1 / 2) * lpFinsetProj (Finset.range (2 * m)) := by
  set Q := lpFinsetProj (Finset.range (2 * m)); set A := blockUnitaryOp - (1 / 2 : ℂ) • 1
  set R := opResolvent blockUnitaryOp (1 / 2)
  have hcommA : Q * A = A * Q := by
    dsimp [A]; rw [mul_sub, sub_mul, (commute_lpFinsetProj_even_blockUnitaryOp m).eq,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  calc Q * R = (R * A) * (Q * R) := by
        rw [opResolvent_mul_sub_smul _ notMem_spectrum_half_blockUnitaryOp, one_mul]
    _ = R * (Q * (A * R)) := by rw [mul_assoc R A, ← mul_assoc A Q, ← hcommA, mul_assoc]
    _ = R * Q := by rw [sub_smul_mul_opResolvent _ notMem_spectrum_half_blockUnitaryOp, mul_one]

private lemma notMem_spectrum_and_opResolvent_even (k : ℕ) :
    (1 / 2 : ℂ) ∉ spectrum ℂ (galerkinCompression natPrefixProj blockUnitaryOp (2 * k)) ∧
      opResolvent (galerkinCompression natPrefixProj blockUnitaryOp (2 * k)) (1 / 2) =
        evenCompressionInv k := by
  set Q := lpFinsetProj (Finset.range (2 * k))
  set E := rankOneCLM (stdBasisLp (2 * k)) (stdBasisLp (2 * k))
  set A := blockUnitaryOp - (1 / 2 : ℂ) • 1; set c : ℂ := rotPhase k * (1 / 2) - 1 / 2
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp <| by
    have hpos : 0 < rotTheta k / 2 := by dsimp [rotTheta]; positivity
    have hcn : ‖c‖ = (1 / 2) * ‖rotPhase k - 1‖ := by
      rw [show c = (1 / 2 : ℂ) * (rotPhase k - 1) by dsimp [c]; ring, norm_mul]; norm_num
    linarith [(norm_rotPhase_sub_one_bounds k).1]
  have he_norm : ‖(stdBasisLp (2 * k) : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := by
    rw [stdBasisLp, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hQ : Q * Q = Q := isIdempotentElem_lpFinsetProj _
  have hE : E * E = E := by ext1 x; simp [E, mul_apply_eq_comp, he_norm]
  have hQE : Q * E = 0 := by ext x n; simp [Q, E, mul_apply_eq_comp, stdBasisLp_apply]; omega
  have hEQ : E * Q = 0 := by ext x n; simp [Q, E, mul_apply_eq_comp]
  have hcommA : Q * A = A * Q := by
    dsimp [A]; rw [mul_sub, sub_mul, (commute_lpFinsetProj_even_blockUnitaryOp k).eq,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hdiff : galerkinCompression natPrefixProj blockUnitaryOp (2 * k) - algebraMap ℂ _ (1 / 2) =
      Q * A + c • E + (-1 / 2 : ℂ) • (1 - Q - E) := by
    rw [galerkinCompression_even_eq, Algebra.algebraMap_eq_smul_one]
    dsimp [A, c]; simp only [mul_sub, mul_smul_comm, mul_one, smul_sub]; module
  refine notMem_spectrum_and_opResolvent_eq_of_mul_eq_one ?_ ?_
  · rw [hdiff, evenCompressionInv, threeProj_mul hQ hE hQE hEQ hcommA,
      sub_smul_mul_opResolvent _ notMem_spectrum_half_blockUnitaryOp, mul_inv_cancel₀ hc_ne]
    norm_num
  · rw [hdiff, evenCompressionInv,
      threeProj_mul hQ hE hQE hEQ (commute_lpFinsetProj_even_opResolvent k),
      opResolvent_mul_sub_smul _ notMem_spectrum_half_blockUnitaryOp, inv_mul_cancel₀ hc_ne]
    norm_num

private lemma notMem_spectrum_odd (m : ℕ) :
    (1 / 2 : ℂ) ∉ spectrum ℂ (galerkinCompression natPrefixProj blockUnitaryOp (2 * m + 1)) := by
  set Q := lpFinsetProj (Finset.range (2 * (m + 1)))
  set A := blockUnitaryOp - (1 / 2 : ℂ) • 1; set R := opResolvent blockUnitaryOp (1 / 2)
  have hQ : Q * Q = Q := isIdempotentElem_lpFinsetProj _
  have hcommU := (commute_lpFinsetProj_even_blockUnitaryOp (m + 1)).eq
  have hcommA : Q * A = A * Q := by
    dsimp [A]; rw [mul_sub, sub_mul, hcommU, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hP : natPrefixProj (2 * m + 1) = Q := by dsimp [natPrefixProj, Q]; congr 1
  have hdiff : galerkinCompression natPrefixProj blockUnitaryOp (2 * m + 1) -
      algebraMap ℂ _ (1 / 2) = Q * A + (0 : ℂ) • (0 : _ →L[ℂ] _) + (-1 / 2 : ℂ) • (1 - Q - 0) := by
    rw [galerkinCompression_def, hP, Algebra.algebraMap_eq_smul_one, mul_assoc, ← hcommU,
      ← mul_assoc, hQ]
    dsimp [A]; simp only [mul_sub, mul_smul_comm, mul_one, zero_smul, sub_zero, smul_sub]; module
  set inv := Q * R + (0 : ℂ) • (0 : _ →L[ℂ] _) + (-2 : ℂ) • (1 - Q - 0)
  refine (notMem_spectrum_and_opResolvent_eq_of_mul_eq_one (inv := inv) ?_ ?_).1
  · rw [hdiff, threeProj_mul hQ (zero_mul 0) (mul_zero Q) (zero_mul Q) hcommA,
      sub_smul_mul_opResolvent _ notMem_spectrum_half_blockUnitaryOp]; norm_num
  · rw [hdiff, threeProj_mul hQ (zero_mul 0) (mul_zero Q) (zero_mul Q)
      (commute_lpFinsetProj_even_opResolvent (m + 1)),
      opResolvent_mul_sub_smul _ notMem_spectrum_half_blockUnitaryOp]; norm_num

/-- The interior point `1 / 2` belongs to the common resolvent set `Γ` of `blockUnitaryOp` and
all prefix Galerkin compressions `galerkinCompression natPrefixProj blockUnitaryOp`. -/
theorem one_half_mem_commonResolventSet_blockUnitaryOp :
    (1 / 2 : ℂ) ∈ commonResolventSet (galerkinCompression natPrefixProj blockUnitaryOp)
      blockUnitaryOp := by
  rw [mem_commonResolventSet_iff]; refine ⟨notMem_spectrum_half_blockUnitaryOp, fun N ↦ ?_⟩
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · exact (notMem_spectrum_and_opResolvent_even k).1
  · exact notMem_spectrum_odd k

/-- Even-index compressed resolvents blow up linearly in operator norm at `λ = 1 / 2`:
`‖opResolvent (galerkinCompression natPrefixProj blockUnitaryOp (2 * k)) (1 / 2)‖ ≥ k + 3`. -/
theorem le_norm_opResolvent_galerkinCompression_blockUnitaryOp (k : ℕ) :
    (k : ℝ) + 3 ≤
      ‖opResolvent (galerkinCompression natPrefixProj blockUnitaryOp (2 * k)) (1 / 2)‖ := by
  rw [(notMem_spectrum_and_opResolvent_even k).2]
  have he_norm : ‖(stdBasisLp (2 * k) : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := by
    rw [stdBasisLp, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hle := (evenCompressionInv k).le_opNorm (stdBasisLp (2 * k))
  rw [he_norm, mul_one] at hle; refine le_trans ?_ hle
  have hQv : lpFinsetProj (Finset.range (2 * k)) (stdBasisLp (2 * k)) = 0 := by
    ext n; simp [stdBasisLp_apply]; omega
  rw [show evenCompressionInv k (stdBasisLp (2 * k)) =
      (rotPhase k * (1 / 2 : ℂ) - 1 / 2)⁻¹ • stdBasisLp (2 * k) by
    rw [evenCompressionInv, commute_lpFinsetProj_even_opResolvent k]
    simp [add_apply, sub_apply, smul_apply, mul_apply_eq_comp, one_apply_eq_self, hQv, he_norm],
    norm_smul, he_norm, mul_one, norm_inv]
  obtain ⟨hbd1, hbd2⟩ := norm_rotPhase_sub_one_bounds k
  have hth_pos : 0 < rotTheta k := by dsimp [rotTheta]; positivity
  have hc_eq : ‖rotPhase k * (1 / 2 : ℂ) - 1 / 2‖ = (1 / 2) * ‖rotPhase k - 1‖ := by
    rw [show rotPhase k * (1 / 2 : ℂ) - 1 / 2 = (1 / 2 : ℂ) * (rotPhase k - 1) by ring, norm_mul]
    norm_num
  have hle_inv : ‖rotPhase k * (1 / 2 : ℂ) - 1 / 2‖ ≤ 1 / ((k : ℝ) + 3) := by
    dsimp [rotTheta] at hbd2; linarith
  calc (k : ℝ) + 3 = (1 / ((k : ℝ) + 3))⁻¹ := by rw [one_div, inv_inv]
    _ ≤ ‖rotPhase k * (1 / 2 : ℂ) - 1 / 2‖⁻¹ :=
      (inv_le_inv₀ (by positivity) (by linarith)).mpr hle_inv

/-- Strong resolvent convergence fails for `galerkinCompression natPrefixProj blockUnitaryOp`
despite `blockUnitaryOp` being unitary with simple orthogonal rank-one Kato eigenprojections. -/
theorem not_convergesStronglyResolvent_blockUnitaryOp :
    ¬ ConvergesStronglyResolvent (galerkinCompression natPrefixProj blockUnitaryOp)
      blockUnitaryOp := by
  intro hconv
  obtain ⟨M, hM⟩ := (convergesStronglyResolvent_iff.mp hconv (1 / 2)
    one_half_mem_commonResolventSet_blockUnitaryOp).exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt M
  linarith [hM (2 * k), le_norm_opResolvent_galerkinCompression_blockUnitaryOp k]

end InfiniteKatoCounterexample

/-! ### 4. Non-normal scalar-type spectral operator on `ℂ²` escaping the unit disk (Lemma 3.6) -/

section NonNormalScalarFin2Counterexample

private def mkFin2CLM (a b c d : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then a * x 0 + b * x 1 else c * x 0 + d * x 1
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma mkFin2CLM_one : mkFin2CLM 1 0 0 1 = 1 := by
  ext x i; fin_cases i <;> simp [mkFin2CLM]

private lemma mkFin2CLM_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mkFin2CLM a₁ b₁ c₁ d₁ * mkFin2CLM a₂ b₂ c₂ d₂ = mkFin2CLM (a₁ * a₂ + b₁ * c₂)
      (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext x i; fin_cases i <;> simp [mkFin2CLM, mul_apply_eq_comp] <;> ring

/-- Non-normal diagonalizable (scalar-type spectral) operator `[[1/2, 4], [0, -1/2]]` on `ℂ²`. -/
def nonNormalScalarOpFin2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  mkFin2CLM (1 / 2) 4 0 (-1 / 2)

/-- Orthogonal projection sequence on `ℂ²` equal to the projection onto `span((1, 1))` at `N = 0`
and equal to `1` for all `N ≥ 1`. -/
def diagProjSeqFin2 : ℕ → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  | 0 => mkFin2CLM (1 / 2) (1 / 2) (1 / 2) (1 / 2)
  | _ + 1 => 1

/-- `nonNormalScalarOpFin2` is scalar-type spectral with spectrum `{1/2, -1/2} ⊆ Metric.ball 0 1`,
`diagProjSeqFin2` consists of orthogonal projections converging strongly (and in strong resolvent
sense) to `1`, yet `2 ∈ σ(P_0 U P_0) \ D̄`. -/
theorem two_mem_spectrum_galerkinCompression_nonNormalScalarOpFin2 :
    nonNormalScalarOpFin2.IsScalarTypeSpectral ∧
    spectrum ℂ nonNormalScalarOpFin2 = {1 / 2, -1 / 2} ∧
    spectrum ℂ nonNormalScalarOpFin2 ⊆ Metric.ball 0 1 ∧
    (∀ N, IsIdempotentElem (diagProjSeqFin2 N) ∧ IsSelfAdjoint (diagProjSeqFin2 N)) ∧
    ConvergesStrongly diagProjSeqFin2 1 ∧
    ConvergesStronglyResolvent
      (galerkinCompression diagProjSeqFin2 nonNormalScalarOpFin2) nonNormalScalarOpFin2 ∧
    (2 : ℂ) ∈ spectrum ℂ (galerkinCompression diagProjSeqFin2 nonNormalScalarOpFin2 0) ∧
    (2 : ℂ) ∉ Metric.closedBall 0 1 := by
  let S : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearEquiv.equivOfInverse (mkFin2CLM 1 (-4) 0 1) (mkFin2CLM 1 4 0 1)
      (fun x ↦ by ext i; fin_cases i <;> simp [mkFin2CLM])
      (fun x ↦ by ext i; fin_cases i <;> simp [mkFin2CLM])
  let D₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := mkFin2CLM (1 / 2) 0 0 (-1 / 2)
  have hD₀_sa : IsSelfAdjoint D₀ := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [D₀, mkFin2CLM, dotProduct, Fin.sum_univ_two, Complex.conj_ofNat]; ring
  have hconj : nonNormalScalarOpFin2 =
      S.toContinuousLinearMap * D₀ * S.symm.toContinuousLinearMap := by
    ext x i; fin_cases i <;> simp [nonNormalScalarOpFin2, S, D₀, mkFin2CLM, mul_apply_eq_comp]; ring
  have hspec_D₀ : spectrum ℂ D₀ = {1 / 2, -1 / 2} := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hz; by_contra hne; push Not at hne
      have h1 : z - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne.1
      have h2 : z + 1 / 2 ≠ 0 := fun h0 ↦ hne.2 (by linear_combination h0)
      have hsub : algebraMap ℂ _ z - D₀ = mkFin2CLM (z - 1 / 2) 0 0 (z + 1 / 2) := by
        ext x i; fin_cases i <;> simp [D₀, mkFin2CLM, Algebra.algebraMap_eq_smul_one] <;> ring
      let inv := mkFin2CLM (z - 1 / 2)⁻¹ 0 0 (z + 1 / 2)⁻¹
      have hL : (algebraMap ℂ _ z - D₀) * inv = 1 := by
        dsimp only [inv]; rw [hsub, mkFin2CLM_mul]
        simp only [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_zero, zero_mul, add_zero, zero_add,
          mkFin2CLM_one]
      have hR : inv * (algebraMap ℂ _ z - D₀) = 1 := by
        dsimp only [inv]; rw [hsub, mkFin2CLM_mul]
        simp only [inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, mul_zero, zero_mul, add_zero, zero_add,
          mkFin2CLM_one]
      exact (spectrum.mem_iff.mp hz) (⟨_, inv, hL, hR⟩ : (_ →L[ℂ] _)ˣ).isUnit
    · rintro (rfl | rfl) <;> rw [spectrum.mem_iff] <;> rintro ⟨u, hu⟩
      · have hk : (algebraMap ℂ _ (1 / 2 : ℂ) - D₀) (EuclideanSpace.single 0 1) = 0 := by
          ext i; fin_cases i <;> simp [D₀, mkFin2CLM, Algebra.algebraMap_eq_smul_one]
        have h0 := congrArg (fun v ↦ (u⁻¹.val v).ofLp 0)
          ((congrArg (fun T : _ →L[ℂ] _ ↦ T (EuclideanSpace.single 0 (1 : ℂ))) hu).trans hk)
        rw [← mul_apply_eq_comp, u.inv_mul, one_apply_eq_self] at h0; simp at h0
      · have hk : (algebraMap ℂ _ (-1 / 2 : ℂ) - D₀) (EuclideanSpace.single 1 1) = 0 := by
          ext i; fin_cases i <;> simp [D₀, mkFin2CLM, Algebra.algebraMap_eq_smul_one]
        have h0 := congrArg (fun v ↦ (u⁻¹.val v).ofLp 1)
          ((congrArg (fun T : _ →L[ℂ] _ ↦ T (EuclideanSpace.single 1 (1 : ℂ))) hu).trans hk)
        rw [← mul_apply_eq_comp, u.inv_mul, one_apply_eq_self] at h0; simp at h0
  have hspec_U : spectrum ℂ nonNormalScalarOpFin2 = {1 / 2, -1 / 2} := by
    rw [show nonNormalScalarOpFin2 = S.conjContinuousAlgEquiv D₀ by
      rw [hconj]; ext x i; simp [mul_apply_eq_comp]]
    exact (AlgEquiv.spectrum_eq S.conjContinuousAlgEquiv.toAlgEquiv D₀).trans hspec_D₀
  have hP_orth : ∀ N, IsIdempotentElem (diagProjSeqFin2 N) ∧ IsSelfAdjoint (diagProjSeqFin2 N) := by
    rintro (_ | N)
    · refine ⟨by ext x i; fin_cases i <;> simp [diagProjSeqFin2, mkFin2CLM, mul_apply_eq_comp] <;>
        ring, ?_⟩
      rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [diagProjSeqFin2, mkFin2CLM, dotProduct, Fin.sum_univ_two]; ring
    · exact ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩
  have hev1 : ∀ {f : ℕ → ℝ}, (∀ k, f (k + 1) = 0) → Tendsto f atTop (𝓝 0) := fun hf ↦
    tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨1, fun N (hN : 1 ≤ N) ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN)
      exact (hf k).symm⟩
  have h2_mem :
      (2 : ℂ) ∈ spectrum ℂ (galerkinCompression diagProjSeqFin2 nonNormalScalarOpFin2 0) := by
    rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1
    have hk : (algebraMap ℂ _ (2 : ℂ) -
        galerkinCompression diagProjSeqFin2 nonNormalScalarOpFin2 0) w = 0 := by
      ext i; fin_cases i <;> simp [w, diagProjSeqFin2, nonNormalScalarOpFin2,
        mkFin2CLM, Algebra.algebraMap_eq_smul_one] <;> norm_num
    have h0 := congrArg (fun v ↦ (u⁻¹.val v).ofLp 0)
      ((congrArg (fun T : _ →L[ℂ] _ ↦ T w) hu).trans hk)
    rw [← mul_apply_eq_comp, u.inv_mul, one_apply_eq_self] at h0; simp [w] at h0
  refine ⟨(isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal _).mpr
      ⟨S, D₀, hD₀_sa.isStarNormal, hconj⟩, hspec_U, ?_, hP_orth,
    ConvergesStrongly.of_tendsto_norm (hev1 fun k ↦ by simp [diagProjSeqFin2]),
    convergesStronglyResolvent_of_tendsto_norm
      (hev1 fun k ↦ by simp [galerkinCompression_def, diagProjSeqFin2]),
    h2_mem, by simp [Metric.mem_closedBall, dist_zero_right]⟩
  rw [hspec_U]; rintro z (rfl | rfl) <;> simp [Metric.mem_ball, dist_zero_right] <;> norm_num

end NonNormalScalarFin2Counterexample

/-! ### 5. Bilateral shift on `ℓ²(ℤ)` and nilpotent box compressions (Prop. 3.5, Thm. 3.7) -/

section BilateralShiftCounterexample

/-- Unitary bilateral shift `(W x)_k = x_{k - 1}` on `ℓ²(ℤ)`. -/
def bilateralShiftOp : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  lpPermCLM (Equiv.subRight (1 : ℤ))

/-- Coordinate-box orthogonal projections `P_N` onto `span(e_{-N}, ..., e_N)` in `ℓ²(ℤ)`. -/
def intBoxProj (N : ℕ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  lpFinsetProj (Finset.Icc (-(N : ℤ)) N)

private lemma bilateralShiftOp_stdBasis (k : ℤ) :
    bilateralShiftOp (stdBasisLp k) = stdBasisLp (k + 1) := by
  ext i; simp only [bilateralShiftOp, lpPermCLM_apply, Equiv.subRight_apply, stdBasisLp_apply]
  by_cases h : i - 1 = k <;> simp [h, show i = k + 1 ↔ i - 1 = k by omega]

private lemma galerkinCompression_bilateralShiftOp_pow_apply (N m : ℕ)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) (i : ℤ) :
    ((galerkinCompression intBoxProj bilateralShiftOp N ^ (m + 1)) x : ℤ → ℂ) i =
      if -(N : ℤ) + ((m + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ N then x (i - ((m + 1 : ℕ) : ℤ)) else 0 := by
  induction m generalizing x i with
  | zero =>
    rw [pow_one, galerkinCompression_apply]; simp only [intBoxProj, lpFinsetProj_apply,
      Finset.mem_Icc, bilateralShiftOp, lpPermCLM_apply, Equiv.subRight_apply]
    split_ifs with h1 h2 h3 <;> push_cast at * <;> first | rfl | omega
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, galerkinCompression_apply]
    simp only [intBoxProj, lpFinsetProj_apply, Finset.mem_Icc]
    by_cases hi : -(N : ℤ) ≤ i ∧ i ≤ N
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim, show (bilateralShiftOp _) i =
        (lpFinsetProj (Finset.Icc (-(N : ℤ)) N)
          ((galerkinCompression intBoxProj bilateralShiftOp N ^ (m + 1)) x) : ℤ → ℂ) (i - 1) by
        simp [bilateralShiftOp, lpPermCLM_apply, Equiv.subRight_apply]]
      simp only [lpFinsetProj_apply, Finset.mem_Icc, ih]
      split_ifs with h1 h2 h3 <;> push_cast at * <;>
        first | rfl | omega | exact congrArg (x : ℤ → ℂ) (by ring)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hi ⟨by push_cast at h ⊢; omega, h.2⟩).elim]

/-- The bilateral shift on `ℓ²(ℤ)` is unitary with `1 ∈ σ(W)`, `intBoxProj` are orthogonal
projections converging strongly to `1`, yet every Galerkin compression `P_N W P_N` is nilpotent
and has empty spectral intersection with `Metric.ball 1 (1 / 2)`. -/
theorem spectrum_galerkinCompression_bilateralShiftOp_inter_ball_eq_empty :
    bilateralShiftOp ∈ unitary (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) ∧
    (1 : ℂ) ∈ spectrum ℂ bilateralShiftOp ∧
    (∀ N, IsIdempotentElem (intBoxProj N) ∧ IsSelfAdjoint (intBoxProj N)) ∧
    ConvergesStrongly intBoxProj 1 ∧
    ∀ N, spectrum ℂ (galerkinCompression intBoxProj bilateralShiftOp N) ∩
      Metric.ball 1 (1 / 2) = ∅ := by
  refine ⟨lpPermCLM_mem_unitary _, ?_,
    fun _ ↦ ⟨isIdempotentElem_lpFinsetProj _, isSelfAdjoint_lpFinsetProj _⟩,
    convergesStrongly_lpFinsetProj _ fun k ↦ Filter.eventually_atTop.mpr ⟨k.natAbs, fun N hN ↦ by
      simp only [Finset.mem_Icc]; omega⟩, fun N ↦ ?_⟩
  · intro h1; have hnot1 : (1 : ℂ) ∉ spectrum ℂ bilateralShiftOp := by
      rw [spectrum.mem_iff, not_not]; exact h1
    set R := opResolvent bilateralShiftOp 1
    have hbd : ∀ M : ℕ, ((M : ℝ) + 1) ≤ (2 * ‖R‖) ^ 2 := fun M ↦ by
      let v : lp (fun _ : ℤ ↦ ℂ) 2 := ∑ k ∈ Finset.range (M + 1), stdBasisLp (k : ℤ)
      have hsub :
          (bilateralShiftOp - (1 : ℂ) • 1) v = stdBasisLp ((M + 1 : ℕ) : ℤ) - stdBasisLp 0 := by
        simp only [v, map_sum, sub_apply, one_apply_eq_self, one_smul, bilateralShiftOp_stdBasis]
        simpa using Finset.sum_range_sub (fun k : ℕ ↦ stdBasisLp (k : ℤ)) (M + 1)
      have he_norm : ∀ k : ℤ, ‖(stdBasisLp k : lp (fun _ : ℤ ↦ ℂ) 2)‖ = 1 := fun k ↦ by
        rw [stdBasisLp, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
      have hv_le : ‖v‖ ≤ 2 * ‖R‖ := by
        rw [show v = R (stdBasisLp ((M + 1 : ℕ) : ℤ) - stdBasisLp 0) by
          rw [← hsub, ← mul_apply_eq_comp, opResolvent_mul_sub_smul _ hnot1, one_apply_eq_self]]
        exact (R.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (by rw [he_norm ((M + 1 : ℕ) : ℤ), he_norm 0]; norm_num)) (norm_nonneg R)).trans_eq
            (mul_comm _ _)
      have hv_sq : ((M : ℝ) + 1) ≤ ‖v‖ ^ 2 := by
        have hsum := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
          ((Finset.range (M + 1)).image Nat.cast)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
        have hval : ∀ k ∈ Finset.range (M + 1), ‖(v : ℤ → ℂ) (k : ℤ)‖ ^ 2 = 1 := fun k hk ↦ by
          have hvc : (v : ℤ → ℂ) (k : ℤ) =
              ∑ j ∈ Finset.range (M + 1), if (k : ℤ) = (j : ℤ) then (1 : ℂ) else 0 := by
            simp only [v, lp.coeFn_sum, Finset.sum_apply, stdBasisLp_apply]
          simp_rw [Nat.cast_inj] at hvc; rw [hvc, Finset.sum_ite_eq (Finset.range (M + 1)) k
            (fun _ ↦ (1 : ℂ)), ite_eq_left_iff.mpr fun h ↦ (h hk).elim]; norm_num
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
          Finset.sum_congr rfl hval] at hsum
        simpa [Nat.cast_add] using hsum
      exact hv_sq.trans (pow_le_pow_left₀ (norm_nonneg v) hv_le 2)
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 * ‖R‖) ^ 2); linarith [hbd M]
  · set T := galerkinCompression intBoxProj bilateralShiftOp N
    have hnil : T ^ (2 * N + 2) = 0 := ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun i ↦ by
      rw [show 2 * N + 2 = (2 * N + 1) + 1 from rfl, galerkinCompression_bilateralShiftOp_pow_apply,
        ite_eq_right_iff.mpr fun h ↦ by push_cast at h; omega]; simp
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hball; have hz0 : z = 0 := by
      by_contra hzne; set m := 2 * N + 2
      set S := ∑ j ∈ Finset.range m, z ^ (m - 1 - j) • T ^ j
      have hgeom : (algebraMap ℂ _ z - T) * S = (z ^ m) • 1 := by
        rw [Algebra.algebraMap_eq_smul_one, sub_mul, Finset.mul_sum, Finset.mul_sum]
        have h1 : ∑ j ∈ Finset.range m, ((z • (1 : _ →L[ℂ] _)) * (z ^ (m - 1 - j) • T ^ j)) =
            ∑ j ∈ Finset.range m, z ^ (m - j) • T ^ j := Finset.sum_congr rfl fun j hj ↦ by
          have hj_lt : j < m := Finset.mem_range.mp hj
          rw [smul_mul_smul_comm, one_mul, ← pow_succ']; congr 2; dsimp [m] at hj_lt ⊢; omega
        have h2 : ∑ j ∈ Finset.range m, T * (z ^ (m - 1 - j) • T ^ j) =
            ∑ j ∈ Finset.range m, z ^ (m - 1 - j) • T ^ (j + 1) := Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_smul_comm, ← pow_succ']
        rw [h1, h2, ← Finset.sum_sub_distrib]
        have htel := Finset.sum_range_sub' (fun j ↦ z ^ (m - j) • T ^ j) m
        rw [Finset.sum_congr rfl fun x _ ↦ by
          change z ^ (m - x) • T ^ x - z ^ (m - 1 - x) • T ^ (x + 1) =
            z ^ (m - x) • T ^ x - z ^ (m - (x + 1)) • T ^ (x + 1)
          congr 2; rw [Nat.sub_sub, Nat.add_comm 1 x]]; simpa [hnil] using htel
      have hcomm : Commute (algebraMap ℂ _ z - T) S :=
        Commute.sub_left (Algebra.commute_algebraMap_left z S) <| by
          dsimp [Commute, SemiconjBy, S]; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]
      let inv := (z ^ m)⁻¹ • S
      have hL : (algebraMap ℂ _ z - T) * inv = 1 := by
        dsimp [inv]
        rw [mul_smul_comm, hgeom, smul_smul, inv_mul_cancel₀ (pow_ne_zero m hzne), one_smul]
      have hR : inv * (algebraMap ℂ _ z - T) = 1 := by
        dsimp [inv]; rw [smul_mul_assoc, ← hcomm.eq, hgeom, smul_smul,
          inv_mul_cancel₀ (pow_ne_zero m hzne), one_smul]
      exact (spectrum.mem_iff.mp hz) (⟨_, inv, hL, hR⟩ : (_ →L[ℂ] _)ˣ).isUnit
    rw [hz0, Metric.mem_ball, dist_zero_left, norm_one] at hball; norm_num at hball

end BilateralShiftCounterexample

/-! ### 6. Radially-weighted bilateral shift on `ℓ²(ℕ × ℤ)` with full `Γ` resolvent convergence -/

section RadialBilateralShiftCounterexample

/-- Explicit enumeration of `[0, 1]`-valued rationals dense in `Set.Icc (0 : ℝ) 1`, mapping
`0 ↦ 0`, `1 ↦ 1`, and `k + 2 ↦ ((p % (q + 1)) : ℝ) / (q + 1)` for `(p, q) = Nat.unpair k`. -/
def denseUnitInterval : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => (((Nat.unpair k).1 % ((Nat.unpair k).2 + 1) : ℕ) : ℝ) /
      (((Nat.unpair k).2 + 1 : ℕ) : ℝ)

/-- Every value of `denseUnitInterval` lies in `[0, 1]`. -/
theorem denseUnitInterval_bounds (k : ℕ) :
    0 ≤ denseUnitInterval k ∧ denseUnitInterval k ≤ 1 := by
  rcases k with _ | _ | k
  · simp [denseUnitInterval]
  · simp [denseUnitInterval]
  · dsimp [denseUnitInterval]
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))

/-- The sequence `denseUnitInterval` is dense in `Set.Icc (0 : ℝ) 1`. -/
theorem exists_abs_denseUnitInterval_sub_lt {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ k : ℕ, |denseUnitInterval k - r| < ε := by
  rcases hr with ⟨hr0, hr1⟩
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    set D : ℝ := ((q + 1 : ℕ) : ℝ)
    have hD_pos : 0 < D := by dsimp [D]; positivity
    set p : ℕ := ⌊r * D⌋₊
    have hp_le : (p : ℝ) ≤ r * D := Nat.floor_le (by positivity)
    have hp_lt_add : r * D < (p : ℝ) + 1 := Nat.lt_floor_add_one (r * D)
    have hp_lt_q : p < q + 1 := Nat.cast_lt (α := ℝ).mp <|
      hp_le.trans_lt (by dsimp [D]; exact (mul_lt_mul_of_pos_right hlt hD_pos).trans_eq (one_mul _))
    refine ⟨Nat.pair p q + 2, ?_⟩
    have hval : denseUnitInterval (Nat.pair p q + 2) = (p : ℝ) / D := by
      simp [denseUnitInterval, Nat.unpair_pair, Nat.mod_eq_of_lt hp_lt_q, D]
    rw [hval, abs_lt]
    have h1 : (p : ℝ) / D ≤ r := (div_le_iff₀ hD_pos).mpr hp_le
    have h2 : r - 1 / D < (p : ℝ) / D := by
      rw [lt_div_iff₀ hD_pos, sub_mul, one_div_mul_cancel hD_pos.ne']; linarith
    have hq' : 1 / D < ε := by simpa [D, Nat.cast_add] using hq
    constructor <;> linarith
  · exact ⟨1, by simpa [denseUnitInterval] using hε⟩

private def radialShiftEquiv : ℕ × ℤ ≃ ℕ × ℤ where
  toFun p := (p.1, p.2 - 1)
  invFun p := (p.1, p.2 + 1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma norm_denseUnitInterval_le_one (k : ℕ) : ‖(denseUnitInterval k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (denseUnitInterval_bounds k).1]
  exact (denseUnitInterval_bounds k).2

/-- Radially-weighted bilateral shift `(U x)_{(k, m)} = r_k x_{(k, m - 1)}` on `ℓ²(ℕ × ℤ)`,
where `r_k = denseUnitInterval k` enumerates a dense subset of `[0, 1]`. -/
def radialBilateralShiftOp :
    lp (fun _ : ℕ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun p ↦ (denseUnitInterval p.1 : ℂ) * x (p.1, p.2 - 1), by
        change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
        refine ((memℓp_gen_iff (by norm_num)).mp
          (lp.memℓp (lpPermIso radialShiftEquiv x))).of_nonneg_of_le (fun _ ↦ by positivity)
          fun p ↦ ?_
        change ‖(denseUnitInterval p.1 : ℂ) * x (p.1, p.2 - 1)‖ ^ (2 : ℝ≥0∞).toReal ≤
          ‖x (p.1, p.2 - 1)‖ ^ (2 : ℝ≥0∞).toReal
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
        exact pow_le_pow_left₀ (by positivity) ((norm_mul _ _).le.trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_denseUnitInterval_le_one p.1))) 2⟩
      map_add' := fun x y ↦ by ext p; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext p; exact mul_left_comm _ _ _ }
    1 fun x ↦ by
      rw [one_mul, ← (lpPermIso radialShiftEquiv).norm_map x]
      refine lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (norm_nonneg _) fun s ↦ (Finset.sum_le_sum fun p _ ↦ ?_).trans
          (lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            (lpPermIso radialShiftEquiv x) s)
      change ‖(denseUnitInterval p.1 : ℂ) * x (p.1, p.2 - 1)‖ ^ (2 : ℝ≥0∞).toReal ≤
        ‖x (p.1, p.2 - 1)‖ ^ (2 : ℝ≥0∞).toReal
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
      exact pow_le_pow_left₀ (by positivity) ((norm_mul _ _).le.trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_denseUnitInterval_le_one p.1))) 2

@[simp] theorem radialBilateralShiftOp_apply (x : lp (fun _ : ℕ × ℤ ↦ ℂ) 2) (p : ℕ × ℤ) :
    radialBilateralShiftOp x p = (denseUnitInterval p.1 : ℂ) * x (p.1, p.2 - 1) := by rfl

/-- The radially-weighted bilateral shift is a contraction (`‖U‖ ≤ 1`). -/
theorem norm_radialBilateralShiftOp_le_one : ‖radialBilateralShiftOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma radialBilateralShiftOp_stdBasis (p : ℕ × ℤ) :
    radialBilateralShiftOp (stdBasisLp p) =
      (denseUnitInterval p.1 : ℂ) • stdBasisLp (p.1, p.2 + 1) := by
  rcases p with ⟨p₁, p₂⟩; ext ⟨k, m⟩
  simp only [radialBilateralShiftOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    stdBasisLp_apply, Prod.mk.injEq]
  by_cases hk : k = p₁
  · subst hk; by_cases hm : m = p₂ + 1
    · subst hm; simp
    · simp [hm, show m - 1 ≠ p₂ by omega]
  · simp [hk]

/-- Pointwise formula for the Hilbert adjoint `(U* x)_{(k, m)} = r_k x_{(k, m + 1)}`. -/
@[simp] theorem star_radialBilateralShiftOp_apply (x : lp (fun _ : ℕ × ℤ ↦ ℂ) 2) (p : ℕ × ℤ) :
    (star radialBilateralShiftOp x : ℕ × ℤ → ℂ) p =
      (denseUnitInterval p.1 : ℂ) * x (p.1, p.2 + 1) := by
  rw [← inner_stdBasisLp_left p (star radialBilateralShiftOp x),
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    radialBilateralShiftOp_stdBasis, inner_smul_left, inner_stdBasisLp_left, Complex.conj_ofReal]

/-- The radially-weighted bilateral shift is a normal operator (`U* U = U U*`). -/
theorem isStarNormal_radialBilateralShiftOp : IsStarNormal radialBilateralShiftOp := by
  refine ⟨ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun ⟨k, m⟩ ↦ ?_⟩
  simp only [mul_apply_eq_comp, star_radialBilateralShiftOp_apply, radialBilateralShiftOp_apply,
    add_sub_cancel_right, sub_add_cancel]

/-- The radially-weighted bilateral shift is scalar-type spectral. -/
theorem isScalarTypeSpectral_radialBilateralShiftOp :
    radialBilateralShiftOp.IsScalarTypeSpectral := by
  have := isStarNormal_radialBilateralShiftOp
  exact isScalarTypeSpectral_of_isStarNormal radialBilateralShiftOp

private lemma denseUnitInterval_mul_mem_spectrum (k : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    (denseUnitInterval k : ℂ) * u ∈ spectrum ℂ radialBilateralShiftOp := by
  rw [spectrum.mem_iff]; rintro ⟨v, hv⟩
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  set r : ℂ := (denseUnitInterval k : ℂ)
  let g (j : ℕ) : lp (fun _ : ℕ × ℤ ↦ ℂ) 2 := (u⁻¹ ^ j) • stdBasisLp (k, (j : ℤ))
  have hg_norm : ∀ j, ‖g j‖ = 1 := fun j ↦ by
    rw [norm_smul, norm_pow, norm_inv, hu, inv_one, one_pow, one_mul, stdBasisLp,
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hbd : ∀ M : ℕ, ((M : ℝ) + 1) ≤ (2 * ‖v⁻¹.val‖) ^ 2 := fun M ↦ by
    let ψ : lp (fun _ : ℕ × ℤ ↦ ℂ) 2 := ∑ j ∈ Finset.range (M + 1), g j
    have hstep : ∀ j, (algebraMap ℂ _ (r * u) - radialBilateralShiftOp) (g j) =
        (r * u) • (g j - g (j + 1)) := fun j ↦ by
      simp only [g, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
        map_smul, radialBilateralShiftOp_stdBasis, Nat.cast_add, Nat.cast_one, smul_sub, smul_smul]
      congr 2
      · exact mul_comm _ _
      · rw [pow_succ, show (r * u) * (u⁻¹ ^ j * u⁻¹) = (u⁻¹ ^ j * r) * (u * u⁻¹) by ring,
          mul_inv_cancel₀ hu0, mul_one]
    have hAψ : (v.val : _ →L[ℂ] _) ψ = (r * u) • (g 0 - g (M + 1)) := by
      rw [hv]; simp only [ψ, map_sum, hstep, ← Finset.smul_sum]
      rw [Finset.sum_range_sub' g (M + 1)]
    have hA_norm : ‖(v.val : _ →L[ℂ] _) ψ‖ ≤ 2 := by
      rw [hAψ, norm_smul, norm_mul, hu, mul_one]
      have hsub : ‖g 0 - g (M + 1)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [hg_norm, hg_norm]; norm_num)
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_denseUnitInterval_le_one k)).trans hsub
    have hψ_le : ‖ψ‖ ≤ 2 * ‖v⁻¹.val‖ := by
      rw [show ψ = v⁻¹.val (v.val ψ) by rw [← mul_apply_eq_comp, v.inv_mul, one_apply_eq_self]]
      exact (v⁻¹.val.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hA_norm (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hψ_sq : ((M : ℝ) + 1) ≤ ‖ψ‖ ^ 2 := by
      let emb : ℕ ↪ ℕ × ℤ := ⟨fun j ↦ (k, (j : ℤ)), fun _ _ h ↦ Int.ofNat.inj (Prod.mk.inj h).2⟩
      have hsum := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ
        ((Finset.range (M + 1)).map emb)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Finset.sum_map] at hsum
      have hval : ∀ j ∈ Finset.range (M + 1), ‖(ψ : ℕ × ℤ → ℂ) (emb j)‖ ^ 2 = 1 := fun j hj ↦ by
        have hψc : (ψ : ℕ × ℤ → ℂ) (k, (j : ℤ)) =
            ∑ i ∈ Finset.range (M + 1), if j = i then u⁻¹ ^ i else 0 := by
          simp only [ψ, g, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul, stdBasisLp_apply, Prod.mk.injEq, true_and, Int.ofNat_inj]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
        rw [show emb j = (k, (j : ℤ)) from rfl, hψc, Finset.sum_ite_eq (Finset.range (M + 1)) j
          (fun i ↦ u⁻¹ ^ i), ite_eq_left_iff.mpr fun h ↦ (h hj).elim, norm_pow, norm_inv, hu]
        norm_num
      rw [Finset.sum_congr rfl hval] at hsum; simpa [Nat.cast_add] using hsum
    exact hψ_sq.trans (pow_le_pow_left₀ (norm_nonneg ψ) hψ_le 2)
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * ‖v⁻¹.val‖) ^ 2); linarith [hbd M]

/-- The spectrum of `radialBilateralShiftOp` is the entire closed unit disk `D̄`. -/
theorem spectrum_radialBilateralShiftOp_eq_closedBall :
    spectrum ℂ radialBilateralShiftOp = Metric.closedBall 0 1 := by
  have hmul1 : ‖radialBilateralShiftOp‖ *
      ‖(1 : lp (fun _ : ℕ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℤ ↦ ℂ) 2)‖ ≤ 1 :=
    (mul_le_mul norm_radialBilateralShiftOp_le_one ContinuousLinearMap.norm_id_le
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  refine Set.Subset.antisymm ((spectrum.subset_closedBall_norm_mul radialBilateralShiftOp).trans
    (Metric.closedBall_subset_closedBall hmul1)) fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; simpa [denseUnitInterval] using denseUnitInterval_mul_mem_spectrum 0 norm_one
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set u : ℂ := z / (‖z‖ : ℂ)
    have hu : ‖u‖ = 1 := by simp [u, div_self hz_pos.ne']
    have hzu : (‖z‖ : ℂ) * u = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hz_pos.ne')
    rw [← (spectrum.isClosed radialBilateralShiftOp).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_abs_denseUnitInterval_sub_lt ⟨norm_nonneg z, hz⟩ hε
    refine ⟨(denseUnitInterval k : ℂ) * u, denseUnitInterval_mul_mem_spectrum k hu, ?_⟩
    rw [dist_eq_norm, ← hzu, ← sub_mul, norm_mul, hu, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hk

/-- Coordinate-box orthogonal projections `P_N` onto `{0, ..., N} × {-N, ..., N}` in
`ℓ²(ℕ × ℤ)`. -/
def radialBoxProj (N : ℕ) :
    lp (fun _ : ℕ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℤ ↦ ℂ) 2 :=
  lpFinsetProj (Finset.range (N + 1) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ))

/-- Each `radialBoxProj N` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_radialBoxProj (N : ℕ) : IsStarProjection (radialBoxProj N) :=
  ⟨isIdempotentElem_lpFinsetProj _, isSelfAdjoint_lpFinsetProj _⟩

/-- The coordinate-box projections `radialBoxProj` converge strongly to `1`. -/
theorem convergesStrongly_radialBoxProj : ConvergesStrongly radialBoxProj 1 :=
  convergesStrongly_lpFinsetProj _ fun p ↦
    Filter.eventually_atTop.mpr ⟨max p.1 p.2.natAbs, fun N hN ↦
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩⟩

private lemma galerkinCompression_radialBilateralShiftOp_pow_apply (N m : ℕ)
    (x : lp (fun _ : ℕ × ℤ ↦ ℂ) 2) (p : ℕ × ℤ) :
    ((galerkinCompression radialBoxProj radialBilateralShiftOp N ^ (m + 1)) x :
      ℕ × ℤ → ℂ) p =
      if p.1 < N + 1 ∧ -(N : ℤ) + ((m + 1 : ℕ) : ℤ) ≤ p.2 ∧ p.2 ≤ N then
        (denseUnitInterval p.1 : ℂ) ^ (m + 1) * x (p.1, p.2 - ((m + 1 : ℕ) : ℤ))
      else 0 := by
  induction m generalizing x p with
  | zero =>
    rw [pow_one, galerkinCompression_apply]
    simp only [radialBoxProj, lpFinsetProj_apply, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc, radialBilateralShiftOp_apply, pow_one, zero_add]
    split_ifs with h1 h2 h3 <;> first | exact mul_zero _ | rfl | omega
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, galerkinCompression_apply]
    simp only [radialBoxProj, lpFinsetProj_apply, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc]
    by_cases hp : p.1 < N + 1 ∧ (-(N : ℤ) ≤ p.2 ∧ p.2 ≤ N)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, radialBilateralShiftOp_apply]
      simp only [lpFinsetProj_apply, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, ih]
      by_cases hgoal : -(N : ℤ) + ((m + 1 + 1 : ℕ) : ℤ) ≤ p.2
      · have hc1 : p.1 < N + 1 ∧ (-(N : ℤ) ≤ p.2 - 1 ∧ p.2 - 1 ≤ N) := by
          push_cast at hp hgoal ⊢; omega
        have hc2 : p.1 < N + 1 ∧ -(N : ℤ) + ((m + 1 : ℕ) : ℤ) ≤ p.2 - 1 ∧ p.2 - 1 ≤ N := by
          push_cast at hp hgoal ⊢; omega
        have hc3 : p.1 < N + 1 ∧ -(N : ℤ) + ((m + 1 + 1 : ℕ) : ℤ) ≤ p.2 ∧ p.2 ≤ N :=
          ⟨hp.1, hgoal, hp.2.2⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim, ite_eq_left_iff.mpr fun h ↦ (h hc2).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hc3).elim]
        have hidx : (p.1, p.2 - 1 - ((m + 1 : ℕ) : ℤ)) = (p.1, p.2 - ((m + 1 + 1 : ℕ) : ℤ)) := by
          congr 1; push_cast; ring
        rw [hidx]; ring
      · by_cases hc1 : p.1 < N + 1 ∧ (-(N : ℤ) ≤ p.2 - 1 ∧ p.2 - 1 ≤ N)
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim,
            ite_eq_right_iff.mpr fun h ↦ (hgoal (by push_cast at h ⊢; omega)).elim, mul_zero,
            eq_comm, ite_eq_right_iff.mpr fun h ↦ (hgoal h.2.1).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim, mul_zero, eq_comm,
            ite_eq_right_iff.mpr fun h ↦ (hgoal h.2.1).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hp ⟨h.1, by push_cast at h ⊢; omega, h.2.2⟩).elim]

/-- Every box compression `P_N U P_N` of `radialBilateralShiftOp` is nilpotent of index
`≤ 2 * N + 2`. -/
theorem pow_galerkinCompression_radialBilateralShiftOp_eq_zero (N : ℕ) :
    galerkinCompression radialBoxProj radialBilateralShiftOp N ^ (2 * N + 2) = 0 :=
  ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun p ↦ by
    rw [show 2 * N + 2 = (2 * N + 1) + 1 from rfl,
      galerkinCompression_radialBilateralShiftOp_pow_apply,
      ite_eq_right_iff.mpr fun h ↦ by push_cast at h; omega]
    simp

/-- Strong resolvent convergence holds on the entire common resolvent set `Γ` for
`galerkinCompression radialBoxProj radialBilateralShiftOp` and `radialBilateralShiftOp`. -/
theorem convergesStronglyResolvent_radialBilateralShiftOp :
    ConvergesStronglyResolvent (galerkinCompression radialBoxProj radialBilateralShiftOp)
      radialBilateralShiftOp := by
  rw [convergesStronglyResolvent_iff]; intro lam hlam
  have hnot : lam ∉ Metric.closedBall (0 : ℂ) 1 :=
    spectrum_radialBilateralShiftOp_eq_closedBall ▸ (mem_commonResolventSet_iff.mp hlam).1
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  exact (convergesStrongly_opResolvent_galerkinCompression_of_norm_lt
    (fun N ↦ IsStarProjection.norm_le _ (isStarProjection_radialBoxProj N))
    convergesStrongly_radialBoxProj radialBilateralShiftOp
    (norm_radialBilateralShiftOp_le_one.trans_lt hnot)).2

private lemma spectrum_galerkinCompression_radial_subset_zero (N : ℕ) :
    spectrum ℂ (galerkinCompression radialBoxProj radialBilateralShiftOp N) ⊆ {0} :=
  isQuasinilpotent_iff_spectrum_subset_singleton_zero.mp
    (IsNilpotent.isQuasinilpotent
      ⟨2 * N + 2, pow_galerkinCompression_radialBilateralShiftOp_eq_zero N⟩)

private lemma galerkinCompression_radial_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    galerkinCompression radialBoxProj radialBilateralShiftOp N ≠ 0 := fun h0 ↦ by
  have hval := congrArg (fun T : lp (fun _ : ℕ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℤ ↦ ℂ) 2 ↦
    (T (stdBasisLp (1, (0 : ℤ))) : ℕ × ℤ → ℂ) (1, 1)) h0
  simp only [galerkinCompression_apply, radialBoxProj, lpFinsetProj_apply, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, radialBilateralShiftOp_apply, stdBasisLp_apply,
    zero_apply, lp.coeFn_zero, Pi.zero_apply, denseUnitInterval,
    Complex.ofReal_one, one_mul, sub_self] at hval
  have hc1 : (1 : ℕ) < N + 1 ∧ (-(N : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ N) := by omega
  have hc0 : (1 : ℕ) < N + 1 ∧ (-(N : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ N) := by omega
  simp [hc1, hc0] at hval

private lemma eq_zero_of_isScalarTypeSpectral_spectrum_subset_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hS : T.IsScalarTypeSpectral) (hspec : spectrum ℂ T ⊆ {0}) : T = 0 := by
  obtain ⟨L, N₀, _, hconj⟩ := (isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal T).mp hS
  have hconj' : T = L.conjContinuousAlgEquiv N₀ := by
    rw [hconj]; ext x; simp [mul_apply_eq_comp]
  have hspec_N₀ : spectrum ℂ N₀ ⊆ {0} := by
    rw [← AlgEquiv.spectrum_eq L.conjContinuousAlgEquiv.toAlgEquiv N₀]
    change spectrum ℂ (L.conjContinuousAlgEquiv N₀) ⊆ {0}
    rwa [← hconj']
  have hN₀ : N₀ = 0 := norm_le_zero_iff.mp <| by
    rw [← N₀.borelCalculus_restrict_id]
    exact N₀.norm_borelCalculus_le le_rfl fun z ↦ by
      simpa [Set.mem_singleton_iff] using hspec_N₀ z.2
  rw [hconj', hN₀, map_zero]

private lemma not_isScalarTypeSpectral_galerkinCompression_radial {N : ℕ} (hN : 1 ≤ N) :
    ¬ (galerkinCompression radialBoxProj radialBilateralShiftOp N).IsScalarTypeSpectral :=
  fun hS ↦ galerkinCompression_radial_ne_zero hN
    (eq_zero_of_isScalarTypeSpectral_spectrum_subset_zero hS
      (spectrum_galerkinCompression_radial_subset_zero N))

/-- Full-`Γ` resolvent counterexample for Proposition 3.5 and Theorem 3.7:
`radialBilateralShiftOp` is normal (hence scalar-type spectral) of norm `≤ 1` with spectrum equal
to `Metric.closedBall 0 1` (`1 ∈ σ(U)`), `radialBoxProj` are orthogonal projections converging
strongly to `1` such that `galerkinCompression radialBoxProj radialBilateralShiftOp` converges to
`radialBilateralShiftOp` in the strong resolvent sense on **all** of `Γ`, yet every compression
`U_N` is nilpotent (`σ(U_N) ∩ Metric.ball 1 (1 / 2) = ∅`) and for `1 ≤ N` is nonzero, non-normal,
and not scalar-type spectral. -/
theorem radialBilateralShiftOp_resolvent_counterexample :
    IsStarNormal radialBilateralShiftOp ∧
    radialBilateralShiftOp.IsScalarTypeSpectral ∧
    ‖radialBilateralShiftOp‖ ≤ 1 ∧
    spectrum ℂ radialBilateralShiftOp = Metric.closedBall 0 1 ∧
    (1 : ℂ) ∈ spectrum ℂ radialBilateralShiftOp ∧
    (∀ N, IsStarProjection (radialBoxProj N)) ∧
    ConvergesStrongly radialBoxProj 1 ∧
    ConvergesStronglyResolvent
      (galerkinCompression radialBoxProj radialBilateralShiftOp) radialBilateralShiftOp ∧
    (∀ N, galerkinCompression radialBoxProj radialBilateralShiftOp N ^ (2 * N + 2) = 0) ∧
    (∀ N, spectrum ℂ (galerkinCompression radialBoxProj radialBilateralShiftOp N) ⊆
      Metric.closedBall 0 1) ∧
    (∀ N, spectrum ℂ (galerkinCompression radialBoxProj radialBilateralShiftOp N) ∩
      Metric.ball 1 (1 / 2) = ∅) ∧
    (∀ N, 1 ≤ N → galerkinCompression radialBoxProj radialBilateralShiftOp N ≠ 0 ∧
      ¬ IsStarNormal (galerkinCompression radialBoxProj radialBilateralShiftOp N) ∧
      ¬ (galerkinCompression radialBoxProj radialBilateralShiftOp N).IsScalarTypeSpectral) := by
  exact ⟨isStarNormal_radialBilateralShiftOp, isScalarTypeSpectral_radialBilateralShiftOp,
    norm_radialBilateralShiftOp_le_one, spectrum_radialBilateralShiftOp_eq_closedBall,
    spectrum_radialBilateralShiftOp_eq_closedBall.symm ▸
      (by simp [Metric.mem_closedBall, dist_zero_right]),
    isStarProjection_radialBoxProj, convergesStrongly_radialBoxProj,
    convergesStronglyResolvent_radialBilateralShiftOp,
    pow_galerkinCompression_radialBilateralShiftOp_eq_zero,
    fun N ↦ (spectrum_galerkinCompression_radial_subset_zero N).trans
      (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self zero_le_one)),
    fun N ↦ Set.eq_empty_of_forall_notMem fun z ⟨hz, hball⟩ ↦ by
      rw [Set.mem_singleton_iff.mp (spectrum_galerkinCompression_radial_subset_zero N hz),
        Metric.mem_ball, dist_zero_left, norm_one] at hball
      norm_num at hball,
    fun N hN ↦ ⟨galerkinCompression_radial_ne_zero hN,
      fun h ↦ by
        have := h
        exact not_isScalarTypeSpectral_galerkinCompression_radial hN
          (isScalarTypeSpectral_of_isStarNormal _),
      not_isScalarTypeSpectral_galerkinCompression_radial hN⟩⟩

end RadialBilateralShiftCounterexample

end Papers.arxiv_2312_15837
