module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14235.LowerLevelConvergence
public import Papers.arxiv_2306_14235.RobustStabilityLMI

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Equilibrium Jacobian Bounds and Perturbation Decay for `arXiv:2306.14235`

Formalizes the equilibrium Jacobian norm bound, Lipschitz continuity of `h*`, and exponential
decay of the dynamic perturbation matrices (Lemma 5 and Lemma 21) under standard Lean axioms:

- `ProblemData.barAlpha_le_lmi_bound`, `klMaxBound_pos`, and resolvent norm bound
  `spectralNorm_inv_one_sub_MMat_le`.
- **Lemma 5 (`lemma:Bnd-R*_Lip-h*`)**: uniform spectral bound `spectralNorm_RStar_le`
  (`‖R_*(y)‖ ≤ C₀`) and Lipschitz continuity `norm_hStar_sub_le`
  (`‖h*(y₁) - h*(y₂)‖ ≤ C₀ ‖y₁ - y₂‖`).
- Jacobian error identity `errR_eq_spectralNorm_sub_sq` and lifted error dynamics `DeltaMat`,
  `WMat`, `XMat` (`XMat_zero`, `XMat_succ`).
- **Lemma 21 (`lemma:ConvgRate-W_{k,t}`)**: exponential decay of `‖Δ_{k,t}‖` and `‖W_{k,t}‖`
  with explicit constants `CUConst` and `CDeltaConst`.
-/

public section

namespace Papers.arxiv_2306_14235

open Filter Set Topology
open scoped InnerProductSpace Matrix

section ResolventAndLemma5

private lemma inner_toEuclideanLin_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma posSemidef_of_inner_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hSym : M.IsSymm)
    (hNN : ∀ v : EuclideanSpace ℝ κ, 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ) : M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSym.eq)
    fun x ↦ by rw [← inner_toEuclideanLin_eq M (WithLp.toLp 2 x)]; exact hNN _

private lemma inner_nonneg_of_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ κ) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq]; exact hM.dotProduct_mulVec_nonneg v.ofLp

private lemma posSemidef_diagInv_sub_one {ι : Type*} {β : ι → Type*} [Finite ι]
    [DecidableEq ι] [∀ i, Finite (β i)] [∀ i, DecidableEq (β i)]
    {h : LowerSpace ι β} (hh : h ∈ posSimplexProd ι β) : (diagInv h - 1).PosSemidef := by
  have := Fintype.ofFinite ι; let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have h' := mem_posSimplexProd_iff.mp hh
  rw [show diagInv h - (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) =
      Matrix.diagonal (fun p ↦ (h.ofLp p)⁻¹ - 1) by
    ext p q; simp only [diagInv_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring]
  refine Matrix.posSemidef_diagonal_iff.mpr fun ⟨i, j⟩ ↦ ?_
  have hi := (mem_simplexProd_iff.mp h'.1) i
  have hle1 : h.ofLp ⟨i, j⟩ ≤ 1 := by
    simpa [hi.2] using Finset.single_le_sum (fun j' _ ↦ hi.1 j') (Finset.mem_univ j)
  linarith [(one_le_inv₀ (h'.2 ⟨i, j⟩)).mpr hle1]

private lemma spectralNorm_le_of_posSemidef_sandwich {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : (M - a • 1).PosSemidef) (hhi : (b • 1 - M).PosSemidef) :
    Matrix.spectralNorm M ≤ b := by
  have heig : ∀ k : κ, a ≤ hM.eigenvalues k ∧ hM.eigenvalues k ≤ b := fun k ↦ by
    let v := hM.eigenvectorBasis k
    have hv : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 k
    have hv_eq : M.toEuclideanLin v = hM.eigenvalues k • v := by
      ext p; simpa [Matrix.toLpLin_apply, v] using congr_fun (hM.mulVec_eigenvectorBasis k) p
    have hinner : ⟪v, M.toEuclideanLin v⟫_ℝ = hM.eigenvalues k := by
      rw [hv_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    have h1 := inner_nonneg_of_posSemidef hlo v
    have h2 := inner_nonneg_of_posSemidef hhi v
    rw [show (M - a • 1).toEuclideanLin v = M.toEuclideanLin v - a • v by
        ext p; simp [Matrix.toLpLin_apply], inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one, hinner] at h1
    rw [show (b • 1 - M).toEuclideanLin v = b • v - M.toEuclideanLin v by
        ext p; simp [Matrix.toLpLin_apply], inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one, hinner] at h2
    exact ⟨by linarith, by linarith⟩
  refine (Matrix.spectralNorm_le_iff hb).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg x))).mp ?_
  let bon := hM.eigenvectorBasis
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hcoeff (k : κ) : bon.repr (M.toEuclideanLin x) k = hM.eigenvalues k * bon.repr x k := by
    rw [bon.repr_apply_apply, bon.repr_apply_apply, ← hsym (bon k) x]
    have hv_eq : M.toEuclideanLin (bon k) = hM.eigenvalues k • bon k := by
      ext p; simpa [Matrix.toLpLin_apply, bon] using congr_fun (hM.mulVec_eigenvectorBasis k) p
    rw [hv_eq, real_inner_smul_left]
  rw [mul_pow, ← bon.repr.norm_map, ← bon.repr.norm_map x, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [hcoeff k, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (ha.trans (heig k).1) (heig k).2 2) (sq_nonneg _)

/-- Strict positivity of the global KL error upper bound `D̄_KL^{max}` when `Ω_g, η > 0`. -/
theorem klMaxBound_pos (ι : Type*) (β : ι → Type*) [Fintype ι] [Nonempty ι]
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] {Ωg η : ℝ} (hΩ : 0 < Ωg) (hη : 0 < η) :
    0 < klMaxBound ι β Ωg η := by
  set ν := nuMin ι β Ωg η
  have hν_pos : 0 < ν := nuMin_pos ι β
  have hterm (i : ι) : 0 < Real.log (1 / ν) +
      ν * ((Fintype.card (β i) : ℝ) * Real.log (1 / (Fintype.card (β i) : ℝ))) := by
    set d : ℝ := (Fintype.card (β i) : ℝ)
    have hd_ge1 : (1 : ℝ) ≤ d := by
      dsimp only [d]; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := β i))
    have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge1
    have hνd_pos : 0 < ν * d := mul_pos hν_pos hd_pos
    have hexp_lt : Real.exp (-2 * Ωg / η) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hη)
    have hq_le : d ≤ (qMax ι β : ℝ) := by dsimp only [d]; exact_mod_cast card_le_qMax ι β i
    have hνd_lt1 : ν * d < 1 := by
      have h1 : d / (qMax ι β : ℝ) ≤ 1 := (div_le_one (qMax_pos ι β)).mpr hq_le
      calc ν * d = Real.exp (-2 * Ωg / η) * (d / (qMax ι β : ℝ)) := by
            dsimp only [ν]; rw [nuMin_def]; ring
        _ ≤ Real.exp (-2 * Ωg / η) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ < 1 := by simpa using hexp_lt
    have hid : Real.log (1 / ν) + ν * (d * Real.log (1 / d)) =
        -Real.log (ν * d) + (1 - ν * d) * Real.log d := by
      rw [one_div, Real.log_inv, one_div, Real.log_inv, Real.log_mul hν_pos.ne' hd_pos.ne']
      ring
    rw [hid]
    have h1 : 0 < -Real.log (ν * d) := neg_pos.mpr (Real.log_neg hνd_pos hνd_lt1)
    have h2 : 0 ≤ (1 - ν * d) * Real.log d :=
      mul_nonneg (sub_nonneg.mpr hνd_lt1.le) (Real.log_nonneg hd_ge1)
    linarith
  have hsum : klMaxBound ι β Ωg η = ∑ i : ι, (Real.log (1 / ν) +
      ν * ((Fintype.card (β i) : ℝ) * Real.log (1 / (Fintype.card (β i) : ℝ)))) := by
    rw [klMaxBound_def, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Finset.mul_sum]
  rw [hsum]
  exact Finset.sum_pos (fun i _ ↦ hterm i) Finset.univ_nonempty

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Rewrites the upper bound `P.barAlpha` in terms of the Lemma 20 LMI threshold
`1 / (2 * (P.Lg ^ 2 / P.η + P.η))`. -/
theorem ProblemData.barAlpha_le_lmi_bound (P : ProblemData ι β α) :
    P.barAlpha ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η)) := by
  rw [ProblemData.barAlpha_def]
  refine (min_le_right _ _).trans_eq ?_
  congr 1; ring

private lemma one_sub_mul_sum_range {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (N : ℕ) :
    (1 - M) * (∑ n ∈ Finset.range N, M ^ n) = 1 - M ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
      abel

/-- Resolvent spectral norm bound `‖(I - M(α, h, h, y))⁻¹‖ ≤ 1 / ((1 - √λ_k) √ν^{min})`
on `interiorSimplexProd ×ˢ P.C` for `0 < α_k ≤ 1 / (2 (L_g^2 / η + η))` (for Lemma 5(a)). -/
theorem spectralNorm_inv_one_sub_MMat_le (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ interiorSimplexProd ι β P.Ωg P.η) (hy : y ∈ P.C) :
    Matrix.spectralNorm ((1 - MMat P αk h h y)⁻¹) ≤
      1 / ((1 - Real.sqrt (lambdaRate P αk)) * Real.sqrt (nuMin ι β P.Ωg P.η)) := by
  set M := MMat P αk h h y
  set lam := lambdaRate P αk
  set r := Real.sqrt lam
  set ν := nuMin ι β P.Ωg P.η
  have hlam_pos : 0 < lam := lambdaRate_pos P hα_le
  have hlam_lt1 : lam < 1 := lambdaRate_lt_one P hα_pos
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg lam
  have hr_lt1 : r < 1 := (sq_lt_sq₀ hr_nonneg zero_le_one).mp (by
    rw [Real.sq_sqrt hlam_pos.le, one_pow]; exact hlam_lt1)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hν_pos : 0 < ν := nuMin_pos ι β
  have hsqν_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν_pos
  have hh_pos : h ∈ posSimplexProd ι β := by
    rw [interiorSimplexProd_def] at hh
    exact nuMinSimplexProd_subset_posSimplexProd hν_pos hh
  have hunit : IsUnit (1 - M).det :=
    (1 - M).isUnit_iff_isUnit_det.mp (isUnit_one_sub_MMat_of_pos P hα_pos hh_pos hy)
  have hdecomp (N : ℕ) :
      (1 - M)⁻¹ = (∑ n ∈ Finset.range N, M ^ n) + (1 - M)⁻¹ * M ^ N := by
    have hmul := congrArg (fun R ↦ (1 - M)⁻¹ * R) (one_sub_mul_sum_range M N)
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one] at hmul
    exact eq_add_of_sub_eq hmul.symm
  have hpow (n : ℕ) : Matrix.spectralNorm (M ^ n) ≤ r ^ n / Real.sqrt ν := by
    have hsp := spectralNorm_MMat_pow_le P hα_pos hα_le hh hy n
    have hrpow : lam ^ ((n : ℝ) / 2) = r ^ n := by
      dsimp only [r]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (lam ^ (1 / 2 : ℝ)) n,
        ← Real.rpow_mul hlam_pos.le]
      congr 1; ring
    rwa [hrpow] at hsp
  have hsum_norm (N : ℕ) : Matrix.spectralNorm (∑ n ∈ Finset.range N, M ^ n) ≤
      ∑ n ∈ Finset.range N, Matrix.spectralNorm (M ^ n) := by
    induction N with
    | zero => simp [Matrix.spectralNorm_zero]
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add ih le_rfl)
  have hbound (N : ℕ) : Matrix.spectralNorm ((1 - M)⁻¹) ≤
      1 / ((1 - r) * Real.sqrt ν) +
        (Matrix.spectralNorm ((1 - M)⁻¹) / Real.sqrt ν) * r ^ N := by
    calc Matrix.spectralNorm ((1 - M)⁻¹)
        = Matrix.spectralNorm ((∑ n ∈ Finset.range N, M ^ n) + (1 - M)⁻¹ * M ^ N) := by
            rw [← hdecomp N]
      _ ≤ Matrix.spectralNorm (∑ n ∈ Finset.range N, M ^ n) +
            Matrix.spectralNorm ((1 - M)⁻¹ * M ^ N) := Matrix.spectralNorm_add_le _ _
      _ ≤ (∑ n ∈ Finset.range N, Matrix.spectralNorm (M ^ n)) +
            Matrix.spectralNorm ((1 - M)⁻¹) * Matrix.spectralNorm (M ^ N) :=
            add_le_add (hsum_norm N) (Matrix.spectralNorm_mul_le _ _)
      _ ≤ (∑ n ∈ Finset.range N, r ^ n / Real.sqrt ν) +
            Matrix.spectralNorm ((1 - M)⁻¹) * (r ^ N / Real.sqrt ν) :=
            add_le_add (Finset.sum_le_sum fun n _ ↦ hpow n)
              (mul_le_mul_of_nonneg_left (hpow N) (Matrix.spectralNorm_nonneg _))
      _ ≤ 1 / ((1 - r) * Real.sqrt ν) +
            (Matrix.spectralNorm ((1 - M)⁻¹) / Real.sqrt ν) * r ^ N := by
            have hgeom : ∑ n ∈ Finset.range N, r ^ n ≤ 1 / (1 - r) := by
              rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
              exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_nonneg N)) h1r_pos.le
            have hsum_le : ∑ n ∈ Finset.range N, r ^ n / Real.sqrt ν ≤
                1 / ((1 - r) * Real.sqrt ν) := by
              rw [← Finset.sum_div]
              exact (div_le_div_of_nonneg_right hgeom hsqν_pos.le).trans_eq (div_div 1 (1 - r) _)
            have hmul_eq : Matrix.spectralNorm ((1 - M)⁻¹) * (r ^ N / Real.sqrt ν) =
                (Matrix.spectralNorm ((1 - M)⁻¹) / Real.sqrt ν) * r ^ N := by ring
            linarith
  have htend : Tendsto (fun N : ℕ ↦ 1 / ((1 - r) * Real.sqrt ν) +
      (Matrix.spectralNorm ((1 - M)⁻¹) / Real.sqrt ν) * r ^ N)
      atTop (𝓝 (1 / ((1 - r) * Real.sqrt ν))) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

/-- **Lemma 5(a) (`lemma:Bnd-R*_Lip-h*`)**: uniform spectral-norm bound
`‖R_*(y)‖ ≤ C₀ = 4 Λ_g^{yh} / (η √ν^{min})` for all `y ∈ P.C`. -/
theorem spectralNorm_RStar_le (P : ProblemData ι β α) {y : UpperSpace α} (hy : y ∈ P.C) :
    Matrix.spectralNorm (RStar P y) ≤ P.C0Const := by
  set αk := P.barAlpha
  have hα_pos : 0 < αk := P.barAlpha_pos
  have hα_lmi : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η)) := P.barAlpha_le_lmi_bound
  have hy_uy : y ∈ P.Uy := P.hUy_cov hy
  have hs_simp : hStar P y ∈ simplexProd ι β := hStar_mem_simplexProd P y
  have hs_int : hStar P y ∈ interiorSimplexProd ι β P.Ωg P.η := hStar_mem_interiorSimplexProd P hy
  rw [RStar_eq_inv_one_sub_MStar_mul_UStar P hα_pos hy_uy]
  have hU : Matrix.spectralNorm (UStar P αk y) ≤ αk * P.Λgyh := by
    rw [UStar_def, UMat_def, Matrix.spectralNorm_smul, abs_neg, abs_of_pos hα_pos]
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    calc Matrix.spectralNorm (BMat (hStar P y) * crossHessianYH P.g (hStar P y) y)
        ≤ Matrix.spectralNorm (BMat (hStar P y)) *
            Matrix.spectralNorm (crossHessianYH P.g (hStar P y) y) :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ 1 * P.Λgyh := mul_le_mul (spectralNorm_BMat_le_one hs_simp)
          (P.hL5 (hStar P y) hs_simp y hy) (Matrix.spectralNorm_nonneg _) zero_le_one
      _ = P.Λgyh := one_mul _
  have hM : Matrix.spectralNorm ((1 - MStar P αk y)⁻¹) ≤
      1 / ((1 - Real.sqrt (lambdaRate P αk)) * Real.sqrt (nuMin ι β P.Ωg P.η)) := by
    rw [MStar_def]
    exact spectralNorm_inv_one_sub_MMat_le P hα_pos hα_lmi hs_int hy
  have hlam_lt1 : lambdaRate P αk < 1 := lambdaRate_lt_one P hα_pos
  have hs_pos : 0 < Real.sqrt (lambdaRate P αk) :=
    Real.sqrt_pos.mpr (lambdaRate_pos P hα_lmi)
  have hs_lt1 : Real.sqrt (lambdaRate P αk) < 1 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp (by
      rw [Real.sq_sqrt (lambdaRate_pos P hα_lmi).le, one_pow]; exact hlam_lt1)
  have h1s_pos : 0 < 1 - Real.sqrt (lambdaRate P αk) := sub_pos.mpr hs_lt1
  have hsqν_pos : 0 < Real.sqrt (nuMin ι β P.Ωg P.η) := Real.sqrt_pos.mpr (nuMin_pos ι β)
  have hident : αk / (1 - Real.sqrt (lambdaRate P αk)) =
      2 * (1 + Real.sqrt (lambdaRate P αk)) / P.η := by
    have hdiff : (1 - Real.sqrt (lambdaRate P αk)) * (1 + Real.sqrt (lambdaRate P αk)) =
        P.η * αk / 2 := by
      have hsq : Real.sqrt (lambdaRate P αk) ^ 2 = lambdaRate P αk :=
        Real.sq_sqrt (lambdaRate_pos P hα_lmi).le
      rw [show (1 - Real.sqrt (lambdaRate P αk)) * (1 + Real.sqrt (lambdaRate P αk)) =
          1 - Real.sqrt (lambdaRate P αk) ^ 2 by ring, hsq, lambdaRate_def]
      ring
    rw [div_eq_div_iff h1s_pos.ne' P.hη_pos.ne']
    calc αk * P.η = 2 * ((1 - Real.sqrt (lambdaRate P αk)) *
          (1 + Real.sqrt (lambdaRate P αk))) := by rw [hdiff]; ring
      _ = 2 * (1 + Real.sqrt (lambdaRate P αk)) * (1 - Real.sqrt (lambdaRate P αk)) := by ring
  have hfrac_le : αk / (1 - Real.sqrt (lambdaRate P αk)) ≤ 4 / P.η := by
    rw [hident]
    exact div_le_div_of_nonneg_right (by linarith [hs_lt1]) P.hη_pos.le
  calc Matrix.spectralNorm ((1 - MStar P αk y)⁻¹ * UStar P αk y)
      ≤ Matrix.spectralNorm ((1 - MStar P αk y)⁻¹) * Matrix.spectralNorm (UStar P αk y) :=
        Matrix.spectralNorm_mul_le _ _
    _ ≤ (1 / ((1 - Real.sqrt (lambdaRate P αk)) * Real.sqrt (nuMin ι β P.Ωg P.η))) *
          (αk * P.Λgyh) :=
        mul_le_mul hM hU (Matrix.spectralNorm_nonneg _) (by positivity)
    _ = (αk / (1 - Real.sqrt (lambdaRate P αk))) *
          (P.Λgyh / Real.sqrt (nuMin ι β P.Ωg P.η)) := by
        rw [one_div, mul_inv]; ring
    _ ≤ (4 / P.η) * (P.Λgyh / Real.sqrt (nuMin ι β P.Ωg P.η)) :=
        mul_le_mul_of_nonneg_right hfrac_le (div_nonneg P.hΛgyh_pos.le hsqν_pos.le)
    _ = P.C0Const := by rw [ProblemData.C0Const_def]; ring

/-- **Lemma 5(b) (`lemma:Bnd-R*_Lip-h*`)**: `h*(y)` is `C₀`-Lipschitz on `P.C`. -/
theorem norm_hStar_sub_le (P : ProblemData ι β α) {y₁ y₂ : UpperSpace α}
    (hy₁ : y₁ ∈ P.C) (hy₂ : y₂ ∈ P.C) :
    ‖hStar P y₁ - hStar P y₂‖ ≤ P.C0Const * ‖y₁ - y₂‖ := by
  have hdiff : ∀ y ∈ P.C, DifferentiableAt ℝ (hStar P) y := fun y hy ↦
    (hasFDerivAt_hStar P (P.hUy_cov hy)).differentiableAt
  have hbound : ∀ y ∈ P.C, ‖fderiv ℝ (hStar P) y‖ ≤ P.C0Const := fun y hy ↦ by
    rw [(hasFDerivAt_hStar P (P.hUy_cov hy)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ P.C0Const_pos.le fun v ↦ ?_
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm (RStar P y) v).trans
      (mul_le_mul_of_nonneg_right (spectralNorm_RStar_le P hy) (norm_nonneg v))
  simpa only [norm_sub_rev] using
    P.hC_convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy₂ hy₁

end ResolventAndLemma5

section JacobianErrorDynamics

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Rewrites `errR` in terms of `RStar`. -/
theorem errR_eq_spectralNorm_sub_sq (P : ProblemData ι β α) (D : ℕ) (αstep βstep : ℕ → ℝ)
    (h0 : LowerSpace ι β) (y0 : UpperSpace α) (k t : ℕ) :
    errR P D αstep βstep h0 y0 k t =
      Matrix.spectralNorm
        (algoR P D αstep βstep h0 y0 k t - RStar P (algoY P D αstep βstep h0 y0 k)) ^ 2 := by
  rw [errR_def, RStar_def]

/-- Constant `C_k^U = √2 α_k (τ_g^h + 3 Λ_g^{yh} √(1 - η α_k))` from Lemma 21. -/
noncomputable def CUConst (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  Real.sqrt 2 * αk * (P.τgh + P.Λgyh * 3 * Real.sqrt (1 - P.η * αk))

/-- Definitional unfolding of `CUConst`. -/
theorem CUConst_def (P : ProblemData ι β α) (αk : ℝ) :
    CUConst P αk = Real.sqrt 2 * αk * (P.τgh + P.Λgyh * 3 * Real.sqrt (1 - P.η * αk)) := (rfl)

/-- Constant `C_k^Δ = √2 ((1 - η α_k) / (ν^{min})^2 + ρ_g^h α_k +
3 (1 - η α_k)^{3/2} / ν^{min})` from Lemma 21. -/
noncomputable def CDeltaConst (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  Real.sqrt 2 *
    ((1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ 2 + P.ρgh * αk +
      3 * (1 - P.η * αk) ^ ((3 : ℝ) / 2) / nuMin ι β P.Ωg P.η)

/-- Definitional unfolding of `CDeltaConst`. -/
theorem CDeltaConst_def (P : ProblemData ι β α) (αk : ℝ) :
    CDeltaConst P αk = Real.sqrt 2 *
      ((1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ 2 + P.ρgh * αk +
        3 * (1 - P.η * αk) ^ ((3 : ℝ) / 2) / nuMin ι β P.Ωg P.η) := (rfl)

/-- Strict positivity of `CUConst` for `0 < α_k` with `η α_k < 1`. -/
theorem CUConst_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (h1 : 0 < 1 - P.η * αk) : 0 < CUConst P αk := by
  rw [CUConst_def]
  have h1' : 0 < P.τgh + P.Λgyh * 3 * Real.sqrt (1 - P.η * αk) := by
    have hmul : 0 < P.Λgyh * 3 * Real.sqrt (1 - P.η * αk) :=
      mul_pos (mul_pos P.hΛgyh_pos (by norm_num)) (Real.sqrt_pos.mpr h1)
    linarith [P.hτgh_nonneg]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hα_pos) h1'

/-- Strict positivity of `CDeltaConst` for `0 < α_k` with `η α_k < 1`. -/
theorem CDeltaConst_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (h1 : 0 < 1 - P.η * αk) : 0 < CDeltaConst P αk := by
  rw [CDeltaConst_def]
  have hν_pos : 0 < nuMin ι β P.Ωg P.η := nuMin_pos ι β
  have ht1 : 0 < (1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ 2 := div_pos h1 (sq_pos_of_pos hν_pos)
  have ht2 : 0 ≤ P.ρgh * αk := mul_nonneg P.hρgh_nonneg hα_pos.le
  have ht3 : 0 < 3 * (1 - P.η * αk) ^ ((3 : ℝ) / 2) / nuMin ι β P.Ωg P.η :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos h1 _)) hν_pos
  exact mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith)

/-- Transition-matrix perturbation `Δ_{k,t} = M_{k,t} - M_{k,*}` (Eq. (19)). -/
noncomputable def DeltaMat (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) (t : ℕ) : Matrix (Σ i, β i) (Σ i, β i) ℝ :=
  MMat P αk (innerH P αk y hk0 t) (innerH P αk y hk0 (t + 1)) y - MStar P αk y

/-- Definitional unfolding of `DeltaMat`. -/
theorem DeltaMat_def (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) (t : ℕ) :
    DeltaMat P αk y hk0 t =
      MMat P αk (innerH P αk y hk0 t) (innerH P αk y hk0 (t + 1)) y - MStar P αk y := (rfl)

/-- Input-and-linearization disturbance `W_{k,t} = U_{k,t} - U_{k,*} + Δ_{k,t} R_{k,*}`
(Eq. (19)). -/
noncomputable def WMat (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) (t : ℕ) : Matrix (Σ i, β i) α ℝ :=
  UMat P αk (innerH P αk y hk0 t) (innerH P αk y hk0 (t + 1)) y - UStar P αk y +
    DeltaMat P αk y hk0 t * RStar P y

/-- Definitional unfolding of `WMat`. -/
theorem WMat_def (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) (t : ℕ) :
    WMat P αk y hk0 t =
      UMat P αk (innerH P αk y hk0 t) (innerH P αk y hk0 (t + 1)) y - UStar P αk y +
        DeltaMat P αk y hk0 t * RStar P y := (rfl)

/-- Jacobian error matrix `X_{k,t} = R_{k,t} - R_{k,*}` (Section 5.1 / Appendix D.2). -/
noncomputable def XMat (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) (t : ℕ) : Matrix (Σ i, β i) α ℝ :=
  innerR P αk y hk0 t - RStar P y

/-- Definitional unfolding of `XMat`. -/
theorem XMat_def (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α)
    (hk0 : LowerSpace ι β) (t : ℕ) :
    XMat P αk y hk0 t = innerR P αk y hk0 t - RStar P y := (rfl)

/-- Initial Jacobian error `X_{k,0} = -R_{k,*}`. -/
theorem XMat_zero (P : ProblemData ι β α) (αk : ℝ) (y : UpperSpace α) (hk0 : LowerSpace ι β) :
    XMat P αk y hk0 0 = -RStar P y := by
  rw [XMat_def, innerR_zero, zero_sub]

/-- Lifted Jacobian error recurrence `X_{k,t+1} = M_* X_{k,t} + Δ_{k,t} X_{k,t} + W_{k,t}`
(Equation (19)). -/
theorem XMat_succ (P : ProblemData ι β α) (αk : ℝ) {y : UpperSpace α} (hy : y ∈ P.Uy)
    (hk0 : LowerSpace ι β) (t : ℕ) :
    XMat P αk y hk0 (t + 1) =
      MStar P αk y * XMat P αk y hk0 t +
        DeltaMat P αk y hk0 t * XMat P αk y hk0 t + WMat P αk y hk0 t := by
  rw [XMat_def, innerR_succ, jacStep_def, RStar_eq_jacStep P αk hy, jacStep_def, ← MStar_def,
    ← UStar_def, WMat_def, DeltaMat_def, XMat_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

end JacobianErrorDynamics

section Lemma21Bounds

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

private lemma spectralNorm_diagInv_hessian_le (P : ProblemData ι β α) {αk : ℝ}
    (hα_pos : 0 < αk) (hα_le : αk ≤ P.tildeAlpha) {y : UpperSpace α} (hy : y ∈ P.C) :
    Matrix.spectralNorm
        ((1 - P.η * αk) • diagInv (hStar P y) - αk • hessianH P.g (hStar P y) y) ≤
      (1 - P.η * αk) / nuMin ι β P.Ωg P.η := by
  set hs := hStar P y
  set ν := nuMin ι β P.Ωg P.η
  have hν_pos : 0 < ν := nuMin_pos ι β
  have hs_int : hs ∈ interiorSimplexProd ι β P.Ωg P.η := hStar_mem_interiorSimplexProd P hy
  have hs_pos : hs ∈ posSimplexProd ι β := hStar_mem_posSimplexProd P (P.hUy_cov hy)
  have hs_m := mem_posSimplexProd_iff.mp hs_pos
  have hα_inv : αk ≤ 1 / (P.Lg + P.η) := hα_le.trans (by
    rw [ProblemData.tildeAlpha_def, ProblemData.LgEta_def]
    refine div_le_div_of_nonneg_left one_pos.le (add_pos_of_nonneg_of_pos P.hLg_nonneg P.hη_pos) ?_
    have hnu := nuMin_lt_one ι β P.hΩg_pos P.hη_pos
    have hdiv : P.η < P.η / ν :=
      (lt_div_iff₀ hν_pos).mpr (by simpa using mul_lt_mul_of_pos_left hnu P.hη_pos)
    linarith)
  have h1ηα_pos : 0 < 1 - P.η * αk := by
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hα_le P.tildeAlpha_lt_inv_eta) P.hη_pos,
      mul_one_div_cancel P.hη_pos.ne']
  have hLgη_nonneg : 0 ≤ 1 - (P.Lg + P.η) * αk := by
    have hpos := add_pos_of_nonneg_of_pos P.hLg_nonneg P.hη_pos
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hα_inv hpos.le).trans_eq
      (mul_one_div_cancel hpos.ne'))
  set A : Matrix (Σ i, β i) (Σ i, β i) ℝ :=
    (1 - P.η * αk) • diagInv hs - αk • hessianH P.g hs y
  have hA_sym : A.IsSymm := by
    have hD : (diagInv hs).IsSymm := by rw [diagInv_def]; exact Matrix.isSymm_diagonal _
    have hH : (hessianH P.g hs y).IsSymm := hessianH_isSymm P.g (P.hg_contDiff.contDiffAt
      (P.domain_isOpen.mem_nhds (P.joinZY_mem_domain (P.hUh_cov hs_m.1) (P.hUy_cov hy))))
    exact (hD.smul _).sub (hH.smul _)
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA_sym.eq
  have hlo : (A - (1 - (P.Lg + P.η) * αk) • 1).PosSemidef := by
    have h1 := (posSemidef_diagInv_sub_one hs_pos).smul h1ηα_pos.le
    have h2 := (posSemidef_Lg_smul_one_sub_hessianH P hs_pos hy).smul hα_pos.le
    convert h1.add h2 using 1
    dsimp only [A]; ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hhi : (((1 - P.η * αk) / ν) • 1 - A).PosSemidef := by
    have hdiag : ((1 / ν) • (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) - diagInv hs).PosSemidef := by
      rw [show (1 / ν) • (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) - diagInv hs =
          Matrix.diagonal (fun p ↦ 1 / ν - (hs.ofLp p)⁻¹) by
        ext p q; simp [Matrix.sub_apply, Matrix.smul_apply, diagInv_apply, Matrix.diagonal_apply,
          Matrix.one_apply]; split_ifs <;> ring]
      rw [interiorSimplexProd_def] at hs_int
      have hle := (mem_nuMinSimplexProd_iff.mp hs_int).2
      exact Matrix.posSemidef_diagonal_iff.mpr fun p ↦ by
        rw [one_div]; exact sub_nonneg.mpr (inv_anti₀ hν_pos (hle p))
    have h1 := hdiag.smul h1ηα_pos.le
    have h2 := (hessianH_posSemidef P (P.hUh_cov hs_m.1) hs_m.2 (P.hUy_cov hy)).smul hα_pos.le
    convert h1.add h2 using 1
    dsimp only [A]; ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  exact spectralNorm_le_of_posSemidef_sandwich hA_herm hLgη_nonneg
    (div_nonneg h1ηα_pos.le hν_pos.le) hlo hhi

private lemma norm_hStar_sub_innerH_le (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.tildeAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    ‖hStar P y - innerH P αk y hk0 t‖ ≤
      Real.sqrt 2 * Real.sqrt (klDivProd (hStar P y) hk0) *
        (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
  have hconv := klDivProd_hStar_innerH_le P hy hhk0 hα_pos hα_le t
  have h1ηα_nn : 0 ≤ 1 - P.η * αk := by
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hα_le P.tildeAlpha_lt_inv_eta) P.hη_pos,
      mul_one_div_cancel P.hη_pos.ne']
  have hkl_nn : 0 ≤ klDivProd (hStar P y) hk0 := by
    rw [interiorSimplexProd_def] at hhk0
    exact klDivProd_nonneg (hStar_mem_simplexProd P y)
      (nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β) hhk0)
  have hsq : ‖hStar P y - innerH P αk y hk0 t‖ ^ 2 ≤
      (Real.sqrt 2 * Real.sqrt (klDivProd (hStar P y) hk0) *
        (1 - P.η * αk) ^ ((t : ℝ) / 2)) ^ 2 := by
    calc ‖hStar P y - innerH P αk y hk0 t‖ ^ 2
        ≤ 2 * klDivProd (hStar P y) (innerH P αk y hk0 t) := by linarith [hconv.1]
      _ ≤ 2 * (klDivProd (hStar P y) hk0 * (1 - P.η * αk) ^ t) := by linarith [hconv.2]
      _ = (Real.sqrt 2 * Real.sqrt (klDivProd (hStar P y) hk0) *
            (1 - P.η * αk) ^ ((t : ℝ) / 2)) ^ 2 := by
          have hrp : ((1 - P.η * αk) ^ ((t : ℝ) / 2)) ^ 2 = (1 - P.η * αk) ^ t := by
            rcases eq_or_lt_of_le h1ηα_nn with h0 | hpos
            · rw [← h0]
              rcases Nat.eq_zero_or_pos t with rfl | ht
              · simp
              · simp [ht.ne']
            · rw [← Real.rpow_two ((1 - P.η * αk) ^ ((t : ℝ) / 2)), ← Real.rpow_mul hpos.le,
                show ((t : ℝ) / 2) * 2 = (t : ℝ) by ring, Real.rpow_natCast]
          rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hkl_nn, hrp]
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Lemma 21 (`lemma:ConvgRate-W_{k,t}`) part 1**: exponential decay of the input
difference `‖U_{k,t} - U_{k,*}‖ ≤ C_k^U (ε_h^{k,0})^{1/2} (1 - η α_k)^{t/2}`. -/
theorem spectralNorm_UMat_sub_UStar_le (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    Matrix.spectralNorm
        (UMat P αk (innerH P αk y hk0 t) (innerH P αk y hk0 (t + 1)) y - UStar P αk y) ≤
      CUConst P αk * Real.sqrt (klDivProd (hStar P y) hk0) *
        (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
  have hα_tilde : αk ≤ P.tildeAlpha :=
    hα_le.trans (by rw [ProblemData.barAlpha_def]; exact min_le_left _ _)
  have h1ηα_nn : 0 ≤ 1 - P.η * αk := by
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hα_tilde P.tildeAlpha_lt_inv_eta) P.hη_pos,
      mul_one_div_cancel P.hη_pos.ne']
  have hα1 : P.η * αk ≤ 1 := sub_nonneg.mp h1ηα_nn
  set ht := innerH P αk y hk0 t
  set ht1 := innerH P αk y hk0 (t + 1)
  set hs := hStar P y
  have hht_int := innerH_mem_interiorSimplexProd P hα_pos.le hα1 hy hhk0 t
  have hht1_int := innerH_mem_interiorSimplexProd P hα_pos.le hα1 hy hhk0 (t + 1)
  have hht_simp : ht ∈ simplexProd ι β :=
    nuMinSimplexProd_subset_simplexProd _ (by rw [← interiorSimplexProd_def]; exact hht_int)
  have hht1_simp : ht1 ∈ simplexProd ι β :=
    nuMinSimplexProd_subset_simplexProd _ (by rw [← interiorSimplexProd_def]; exact hht1_int)
  have hs_simp : hs ∈ simplexProd ι β := hStar_mem_simplexProd P y
  have hU_diff : UMat P αk ht ht1 y - UStar P αk y =
      (-αk) • (BMat ht1 * (crossHessianYH P.g ht y - crossHessianYH P.g hs y) +
        (BMat ht1 - BMat hs) * crossHessianYH P.g hs y) := by
    rw [UMat_def, UStar_def, UMat_def, ← smul_sub]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hB1 : Matrix.spectralNorm (BMat ht1) ≤ 1 := spectralNorm_BMat_le_one hht1_simp
  have hcross1 : Matrix.spectralNorm (crossHessianYH P.g ht y - crossHessianYH P.g hs y) ≤
      P.τgh * ‖hs - ht‖ := by
    rw [norm_sub_rev hs ht]; exact P.hL3_cross ht hht_simp hs hs_simp y hy
  have hBdiff : Matrix.spectralNorm (BMat ht1 - BMat hs) ≤ 3 * ‖hs - ht1‖ := by
    rw [norm_sub_rev hs ht1]; exact spectralNorm_BMat_sub_le hht1_simp hs_simp
  have hcross2 : Matrix.spectralNorm (crossHessianYH P.g hs y) ≤ P.Λgyh := P.hL5 hs hs_simp y hy
  have herr_t := norm_hStar_sub_innerH_le P hα_pos hα_tilde hy hhk0 t
  have herr_t1 : ‖hs - ht1‖ ≤ Real.sqrt 2 * Real.sqrt (klDivProd hs hk0) *
      Real.sqrt (1 - P.η * αk) * (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
    have hraw := norm_hStar_sub_innerH_le P hα_pos hα_tilde hy hhk0 (t + 1)
    have hrpow : (1 - P.η * αk) ^ (((t + 1 : ℕ) : ℝ) / 2) =
        Real.sqrt (1 - P.η * αk) * (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      rcases eq_or_lt_of_le h1ηα_nn with h0 | hpos
      · rw [← h0]
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · simp
        · push_cast
          rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
      · rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
    refine hraw.trans_eq ?_; rw [hrpow]; ring
  calc Matrix.spectralNorm (UMat P αk ht ht1 y - UStar P αk y)
      = αk * Matrix.spectralNorm (BMat ht1 * (crossHessianYH P.g ht y - crossHessianYH P.g hs y) +
          (BMat ht1 - BMat hs) * crossHessianYH P.g hs y) := by
        rw [hU_diff, Matrix.spectralNorm_smul, abs_neg, abs_of_pos hα_pos]
    _ ≤ αk * (Matrix.spectralNorm (BMat ht1 * (crossHessianYH P.g ht y - crossHessianYH P.g hs y)) +
          Matrix.spectralNorm ((BMat ht1 - BMat hs) * crossHessianYH P.g hs y)) :=
        mul_le_mul_of_nonneg_left (Matrix.spectralNorm_add_le _ _) hα_pos.le
    _ ≤ αk * (1 * (P.τgh * ‖hs - ht‖) + (3 * ‖hs - ht1‖) * P.Λgyh) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hα_pos.le
        · exact (Matrix.spectralNorm_mul_le _ _).trans
            (mul_le_mul hB1 hcross1 (Matrix.spectralNorm_nonneg _) zero_le_one)
        · exact (Matrix.spectralNorm_mul_le _ _).trans
            (mul_le_mul hBdiff hcross2 (Matrix.spectralNorm_nonneg _) (by positivity))
    _ ≤ αk * (P.τgh * (Real.sqrt 2 * Real.sqrt (klDivProd hs hk0) *
            (1 - P.η * αk) ^ ((t : ℝ) / 2)) +
          3 * (Real.sqrt 2 * Real.sqrt (klDivProd hs hk0) * Real.sqrt (1 - P.η * αk) *
            (1 - P.η * αk) ^ ((t : ℝ) / 2)) * P.Λgyh) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hα_pos.le
        · rw [one_mul]; exact mul_le_mul_of_nonneg_left herr_t P.hτgh_nonneg
        · have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right herr_t1 P.hΛgyh_pos.le)
            (show (0 : ℝ) ≤ 3 by norm_num)
          linarith
    _ = CUConst P αk * Real.sqrt (klDivProd hs hk0) * (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
        rw [CUConst_def]; ring

/-- **Lemma 21 (`lemma:ConvgRate-W_{k,t}`) part 2**: exponential decay of the transition
perturbation `‖Δ_{k,t}‖ ≤ C_k^Δ (ε_h^{k,0})^{1/2} (1 - η α_k)^{t/2}`. -/
theorem spectralNorm_DeltaMat_le (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    Matrix.spectralNorm (DeltaMat P αk y hk0 t) ≤
      CDeltaConst P αk * Real.sqrt (klDivProd (hStar P y) hk0) *
        (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
  have hα_tilde : αk ≤ P.tildeAlpha :=
    hα_le.trans (by rw [ProblemData.barAlpha_def]; exact min_le_left _ _)
  have h1ηα_nn : 0 ≤ 1 - P.η * αk := by
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hα_tilde P.tildeAlpha_lt_inv_eta) P.hη_pos,
      mul_one_div_cancel P.hη_pos.ne']
  have hα1 : P.η * αk ≤ 1 := sub_nonneg.mp h1ηα_nn
  set ht := innerH P αk y hk0 t
  set ht1 := innerH P αk y hk0 (t + 1)
  set hs := hStar P y
  set ν := nuMin ι β P.Ωg P.η
  have hν_pos : 0 < ν := nuMin_pos ι β
  have hht_int := innerH_mem_interiorSimplexProd P hα_pos.le hα1 hy hhk0 t
  have hht1_int := innerH_mem_interiorSimplexProd P hα_pos.le hα1 hy hhk0 (t + 1)
  have hs_int := hStar_mem_interiorSimplexProd P hy
  have hht_simp : ht ∈ simplexProd ι β :=
    nuMinSimplexProd_subset_simplexProd _ (by rw [← interiorSimplexProd_def]; exact hht_int)
  have hht1_simp : ht1 ∈ simplexProd ι β :=
    nuMinSimplexProd_subset_simplexProd _ (by rw [← interiorSimplexProd_def]; exact hht1_int)
  have hs_simp : hs ∈ simplexProd ι β := hStar_mem_simplexProd P y
  set At : Matrix (Σ i, β i) (Σ i, β i) ℝ := (1 - P.η * αk) • diagInv ht - αk • hessianH P.g ht y
  set As : Matrix (Σ i, β i) (Σ i, β i) ℝ := (1 - P.η * αk) • diagInv hs - αk • hessianH P.g hs y
  have h_alg (B₁ B₂ A₁ A₂ : Matrix (Σ i, β i) (Σ i, β i) ℝ) :
      B₁ * A₁ - B₂ * A₂ = B₁ * (A₁ - A₂) + (B₁ - B₂) * A₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hD_decomp : DeltaMat P αk y hk0 t = BMat ht1 * (At - As) + (BMat ht1 - BMat hs) * As := by
    rw [DeltaMat_def, MMat_def, MStar_def, MMat_def]
    exact h_alg _ _ At As
  have hB1 : Matrix.spectralNorm (BMat ht1) ≤ 1 := spectralNorm_BMat_le_one hht1_simp
  have hAdiff : Matrix.spectralNorm (At - As) ≤
      ((1 - P.η * αk) / ν ^ 2 + P.ρgh * αk) * ‖hs - ht‖ := by
    rw [show At - As = (1 - P.η * αk) • (diagInv ht - diagInv hs) -
        αk • (hessianH P.g ht y - hessianH P.g hs y) by
      dsimp only [At, As]; simp only [smul_sub]; abel]
    have hD_lip : Matrix.spectralNorm (diagInv ht - diagInv hs) ≤ (1 / ν ^ 2) * ‖hs - ht‖ := by
      rw [norm_sub_rev hs ht]; exact spectralNorm_diagInv_sub_le_interior hht_int hs_int
    have hH_lip : Matrix.spectralNorm (hessianH P.g ht y - hessianH P.g hs y) ≤
        P.ρgh * ‖hs - ht‖ := by
      rw [norm_sub_rev hs ht]; exact P.hL3_hess ht hht_simp hs hs_simp y hy
    calc Matrix.spectralNorm ((1 - P.η * αk) • (diagInv ht - diagInv hs) -
            αk • (hessianH P.g ht y - hessianH P.g hs y))
        ≤ Matrix.spectralNorm ((1 - P.η * αk) • (diagInv ht - diagInv hs)) +
            Matrix.spectralNorm (αk • (hessianH P.g ht y - hessianH P.g hs y)) :=
          Matrix.spectralNorm_sub_le _ _
      _ = (1 - P.η * αk) * Matrix.spectralNorm (diagInv ht - diagInv hs) +
            αk * Matrix.spectralNorm (hessianH P.g ht y - hessianH P.g hs y) := by
          rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul, abs_of_nonneg h1ηα_nn,
            abs_of_pos hα_pos]
      _ ≤ (1 - P.η * αk) * ((1 / ν ^ 2) * ‖hs - ht‖) + αk * (P.ρgh * ‖hs - ht‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hD_lip h1ηα_nn)
            (mul_le_mul_of_nonneg_left hH_lip hα_pos.le)
      _ = ((1 - P.η * αk) / ν ^ 2 + P.ρgh * αk) * ‖hs - ht‖ := by ring
  have hBdiff : Matrix.spectralNorm (BMat ht1 - BMat hs) ≤ 3 * ‖hs - ht1‖ := by
    rw [norm_sub_rev hs ht1]; exact spectralNorm_BMat_sub_le hht1_simp hs_simp
  have hAs : Matrix.spectralNorm As ≤ (1 - P.η * αk) / ν :=
    spectralNorm_diagInv_hessian_le P hα_pos hα_tilde hy
  have herr_t := norm_hStar_sub_innerH_le P hα_pos hα_tilde hy hhk0 t
  have herr_t1 : ‖hs - ht1‖ ≤ Real.sqrt 2 * Real.sqrt (klDivProd hs hk0) *
      Real.sqrt (1 - P.η * αk) * (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
    have hraw := norm_hStar_sub_innerH_le P hα_pos hα_tilde hy hhk0 (t + 1)
    have hrpow : (1 - P.η * αk) ^ (((t + 1 : ℕ) : ℝ) / 2) =
        Real.sqrt (1 - P.η * αk) * (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      rcases eq_or_lt_of_le h1ηα_nn with h0 | hpos
      · rw [← h0]
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · simp
        · push_cast
          rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
      · rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
    refine hraw.trans_eq ?_; rw [hrpow]; ring
  have h32 : (1 - P.η * αk) * Real.sqrt (1 - P.η * αk) = (1 - P.η * αk) ^ ((3 : ℝ) / 2) := by
    rcases eq_or_lt_of_le h1ηα_nn with h0 | hpos
    · rw [← h0]; norm_num
    · rw [Real.sqrt_eq_rpow]
      nth_rw 1 [← Real.rpow_one (1 - P.η * αk)]
      rw [← Real.rpow_add hpos]; congr 1; norm_num
  have hcoeff_nn : 0 ≤ (1 - P.η * αk) / ν ^ 2 + P.ρgh * αk :=
    add_nonneg (div_nonneg h1ηα_nn (sq_nonneg ν)) (mul_nonneg P.hρgh_nonneg hα_pos.le)
  calc Matrix.spectralNorm (DeltaMat P αk y hk0 t)
      ≤ Matrix.spectralNorm (BMat ht1 * (At - As)) +
          Matrix.spectralNorm ((BMat ht1 - BMat hs) * As) := by
        rw [hD_decomp]; exact Matrix.spectralNorm_add_le _ _
    _ ≤ 1 * (((1 - P.η * αk) / ν ^ 2 + P.ρgh * αk) * ‖hs - ht‖) +
          (3 * ‖hs - ht1‖) * ((1 - P.η * αk) / ν) := by
        refine add_le_add ?_ ?_
        · exact (Matrix.spectralNorm_mul_le _ _).trans
            (mul_le_mul hB1 hAdiff (Matrix.spectralNorm_nonneg _) zero_le_one)
        · exact (Matrix.spectralNorm_mul_le _ _).trans
            (mul_le_mul hBdiff hAs (Matrix.spectralNorm_nonneg _) (by positivity))
    _ ≤ ((1 - P.η * αk) / ν ^ 2 + P.ρgh * αk) *
            (Real.sqrt 2 * Real.sqrt (klDivProd hs hk0) * (1 - P.η * αk) ^ ((t : ℝ) / 2)) +
          3 * (Real.sqrt 2 * Real.sqrt (klDivProd hs hk0) * Real.sqrt (1 - P.η * αk) *
            (1 - P.η * αk) ^ ((t : ℝ) / 2)) * ((1 - P.η * αk) / ν) := by
        refine add_le_add ?_ ?_
        · rw [one_mul]; exact mul_le_mul_of_nonneg_left herr_t hcoeff_nn
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left herr_t1 (by norm_num)) (div_nonneg h1ηα_nn hν_pos.le)
    _ = Real.sqrt 2 * ((1 - P.η * αk) / ν ^ 2 + P.ρgh * αk +
          3 * ((1 - P.η * αk) * Real.sqrt (1 - P.η * αk)) / ν) *
          Real.sqrt (klDivProd hs hk0) * (1 - P.η * αk) ^ ((t : ℝ) / 2) := by ring
    _ = CDeltaConst P αk * Real.sqrt (klDivProd hs hk0) * (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
        rw [CDeltaConst_def, h32]

/-- Global KL-bounded form of `‖Δ_{k,t}‖` needed for the finite-horizon threshold `T_k^0`
and pre-threshold growth rate `λ̃_k`. -/
theorem spectralNorm_DeltaMat_le_klMaxBound (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    Matrix.spectralNorm (DeltaMat P αk y hk0 t) ≤
      CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η) *
        (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
  have h1 := spectralNorm_DeltaMat_le P hα_pos hα_le hy hhk0 t
  have hkl : klDivProd (hStar P y) hk0 ≤ klMaxBound ι β P.Ωg P.η :=
    klDivProd_le_klMaxBound (hStar_mem_interiorSimplexProd P hy) hhk0
  have hsq : Real.sqrt (klDivProd (hStar P y) hk0) ≤ Real.sqrt (klMaxBound ι β P.Ωg P.η) :=
    Real.sqrt_le_sqrt hkl
  have h1ηα_pos : 0 < 1 - P.η * αk := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hC : 0 < CDeltaConst P αk := CDeltaConst_pos P hα_pos h1ηα_pos
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq hC.le) (Real.rpow_nonneg h1ηα_pos.le _))

/-- Uniform upper bound `‖Δ_{k,t}‖ ≤ C_k^Δ (D̄_KL^{max})^{1/2}` valid for all `t ≥ 0`. -/
theorem spectralNorm_DeltaMat_le_uniform (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    Matrix.spectralNorm (DeltaMat P αk y hk0 t) ≤
      CDeltaConst P αk * Real.sqrt (klMaxBound ι β P.Ωg P.η) := by
  have h1 := spectralNorm_DeltaMat_le_klMaxBound P hα_pos hα_le hy hhk0 t
  have h1ηα_pos : 0 < 1 - P.η * αk := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have h1ηα_le1 : 1 - P.η * αk ≤ 1 := by linarith [mul_pos P.hη_pos hα_pos]
  have hrpow_le : (1 - P.η * αk) ^ ((t : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one h1ηα_pos.le h1ηα_le1 (by positivity)
  have hC : 0 < CDeltaConst P αk := CDeltaConst_pos P hα_pos h1ηα_pos
  exact h1.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le
      (mul_nonneg hC.le (Real.sqrt_nonneg _)))

/-- **Lemma 21 (`lemma:ConvgRate-W_{k,t}`)**: exponential decay of `‖W_{k,t}‖`
with rate `(1 - η α_k)^{t/2}`. -/
theorem spectralNorm_WMat_le (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    Matrix.spectralNorm (WMat P αk y hk0 t) ≤
      (CUConst P αk + P.C0Const * CDeltaConst P αk) *
        Real.sqrt (klDivProd (hStar P y) hk0) * (1 - P.η * αk) ^ ((t : ℝ) / 2) := by
  have hU := spectralNorm_UMat_sub_UStar_le P hα_pos hα_le hy hhk0 t
  have hD := spectralNorm_DeltaMat_le P hα_pos hα_le hy hhk0 t
  have hR := spectralNorm_RStar_le P hy
  calc Matrix.spectralNorm (WMat P αk y hk0 t)
      ≤ Matrix.spectralNorm
            (UMat P αk (innerH P αk y hk0 t) (innerH P αk y hk0 (t + 1)) y - UStar P αk y) +
          Matrix.spectralNorm (DeltaMat P αk y hk0 t * RStar P y) := by
        rw [WMat_def]; exact Matrix.spectralNorm_add_le _ _
    _ ≤ Matrix.spectralNorm
            (UMat P αk (innerH P αk y hk0 t) (innerH P αk y hk0 (t + 1)) y - UStar P αk y) +
          Matrix.spectralNorm (DeltaMat P αk y hk0 t) * Matrix.spectralNorm (RStar P y) :=
        add_le_add le_rfl (Matrix.spectralNorm_mul_le _ _)
    _ ≤ CUConst P αk * Real.sqrt (klDivProd (hStar P y) hk0) * (1 - P.η * αk) ^ ((t : ℝ) / 2) +
          (CDeltaConst P αk * Real.sqrt (klDivProd (hStar P y) hk0) *
            (1 - P.η * αk) ^ ((t : ℝ) / 2)) * P.C0Const :=
        add_le_add hU (mul_le_mul hD hR (Matrix.spectralNorm_nonneg _) (by
          have h1ηα_pos : 0 < 1 - P.η * αk :=
            one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
          exact mul_nonneg (mul_nonneg (CDeltaConst_pos P hα_pos h1ηα_pos).le (Real.sqrt_nonneg _))
            (Real.rpow_nonneg h1ηα_pos.le _)))
    _ = (CUConst P αk + P.C0Const * CDeltaConst P αk) *
          Real.sqrt (klDivProd (hStar P y) hk0) * (1 - P.η * αk) ^ ((t : ℝ) / 2) := by ring

/-- Squared form of Lemma 21 (`‖W_{k,t}‖² ≤ (C_k^U + C₀ C_k^Δ)² ε_h^{k,0} (1 - η α_k)^t`). -/
theorem spectralNorm_WMat_sq_le (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {y : UpperSpace α} (hy : y ∈ P.C) {hk0 : LowerSpace ι β}
    (hhk0 : hk0 ∈ interiorSimplexProd ι β P.Ωg P.η) (t : ℕ) :
    Matrix.spectralNorm (WMat P αk y hk0 t) ^ 2 ≤
      (CUConst P αk + P.C0Const * CDeltaConst P αk) ^ 2 *
        klDivProd (hStar P y) hk0 * (1 - P.η * αk) ^ t := by
  have h1 := spectralNorm_WMat_le P hα_pos hα_le hy hhk0 t
  have h1ηα_pos : 0 < 1 - P.η * αk := one_sub_eta_mul_pos P (hα_le.trans P.barAlpha_le_lmi_bound)
  have hkl_nn : 0 ≤ klDivProd (hStar P y) hk0 := by
    rw [interiorSimplexProd_def] at hhk0
    exact klDivProd_nonneg (hStar_mem_simplexProd P y)
      (nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β) hhk0)
  have hsq := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) h1 2
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hkl_nn,
    ← Real.rpow_two ((1 - P.η * αk) ^ ((t : ℝ) / 2)), ← Real.rpow_mul h1ηα_pos.le,
    show ((t : ℝ) / 2) * 2 = (t : ℝ) by ring, Real.rpow_natCast]

end Lemma21Bounds

end Papers.arxiv_2306_14235
