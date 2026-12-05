module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02423.BregmanStability

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Trapping and Euclidean Dual-Perturbation Stability

Spectral-gap and Euclidean neighborhood trapping lemmas for `mmwMap` and `jointMmwMap` around
pure-state profiles in `arXiv:2311.02423v1`: shift invariance (`mmwMap_add_smul_one`),
Rayleigh-norm and Bessel bounds (`abs_rayleigh_le_norm`, `norm_inner_sq_le_one_sub_of_orth`),
spectral-gap extraction (`exists_top_eigenvector_of_mmwMap_sub_pure_lt`), Rayleigh-gap trapping
(`norm_mmwMap_sub_pure_le_of_rayleigh_gap`), and uniform dual-perturbation initialization radius
(`exists_euclidean_init_radius_for_dual_perturbation`). All proofs use standard Lean axioms only.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_02423

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private Spectral & Pure-State Frobenius Helpers -/

private lemma star_dotProduct_self_eq_norm_sq {m : Type*} [Fintype m] (v : EuclideanSpace ℂ m) :
    star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have h := EuclideanSpace.inner_eq_star_dotProduct v v
  rw [inner_self_eq_norm_sq_to_K, dotProduct_comm] at h; exact_mod_cast h.symm

private lemma star_dotProduct_mulVec_eq_inner {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (u v : EuclideanSpace ℂ m) :
    star u.ofLp ⬝ᵥ A.mulVec v.ofLp = ⟪u, Matrix.toEuclideanLin A v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma isHermitian_rayleigh_eq_sum_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (v : EuclideanSpace ℂ m) :
    RCLike.re (star v.ofLp ⬝ᵥ A.mulVec v.ofLp) =
      ∑ k : m, hA.eigenvalues k * ‖⟪hA.eigenvectorBasis k, v⟫_ℂ‖ ^ 2 := by
  rw [star_dotProduct_mulVec_eq_inner]
  conv_lhs => rw [(hA.eigenvectorBasis.sum_repr' v).symm]
  rw [Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hA, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.re_to_complex, ← Complex.ofReal_pow]

private lemma frobenius_norm_conjTranspose {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    ‖Aᴴ‖ = ‖A‖ := by
  have hsq : ‖Aᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Matrix.conjTranspose_apply]
  nlinarith [norm_nonneg Aᴴ, norm_nonneg A]

private lemma frobenius_norm_pureStateDensity_eq_one {m : Type*} [Fintype m]
    {u : EuclideanSpace ℂ m} (hu : ‖u‖ = 1) : ‖pureStateDensity u‖ = 1 := by
  have hsq : ‖pureStateDensity u‖ ^ 2 = 1 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hnorm : ∑ a : m, ‖u.ofLp a‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h; exact h.symm
    have hprod : ∑ a : m, ∑ b : m, Complex.normSq (pureStateDensity u a b) =
        (∑ a : m, ‖u.ofLp a‖ ^ 2) * (∑ b : m, ‖u.ofLp b‖ ^ 2) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [pureStateDensity_apply, Complex.normSq_eq_norm_sq, mul_pow]
    rw [hprod, hnorm, mul_one]
  nlinarith [norm_nonneg (pureStateDensity u)]

private lemma trace_pureStateDensity_mul_pureStateDensity {m : Type*} [Fintype m]
    (u v : EuclideanSpace ℂ m) :
    (pureStateDensity u * pureStateDensity v).trace = ((‖⟪v, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_mul_pureStateDensity]
  have hmul : (pureStateDensity u).mulVec v.ofLp = ⟪u, v⟫_ℂ • u.ofLp := by
    ext a
    simp only [Matrix.mulVec, dotProduct, pureStateDensity_apply, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.star_apply]; ring
  rw [hmul, dotProduct_smul, smul_eq_mul,
    show star v.ofLp ⬝ᵥ u.ofLp = ⟪v, u⟫_ℂ by rw [EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm],
    ← inner_conj_symm u v, Complex.conj_mul', ← Complex.ofReal_pow]

private lemma frobenius_norm_sq_pureStateDensity_sub {m : Type*} [Fintype m]
    {u v : EuclideanSpace ℂ m} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖pureStateDensity u - pureStateDensity v‖ ^ 2 = 2 * (1 - ‖⟪v, u⟫_ℂ‖ ^ 2) := by
  rw [norm_sub_sq (𝕜 := ℂ), frobenius_norm_pureStateDensity_eq_one hu,
    frobenius_norm_pureStateDensity_eq_one hv, one_pow,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (isHermitian_pureStateDensity u).eq,
    trace_pureStateDensity_mul_pureStateDensity, RCLike.re_to_complex, Complex.ofReal_re]
  ring

private lemma exp_eq_sum_pureStateDensity {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) :
    NormedSpace.exp Y =
      ∑ k : m, Real.exp (hY.eigenvalues k) • pureStateDensity (hY.eigenvectorBasis k) := by
  rw [← hY.cfc_exp, hY.cfc_eq]; ext a b
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.smul_apply, pureStateDensity_apply, Matrix.star_apply,
    Function.comp_apply, Complex.real_smul, hY.eigenvectorUnitary_apply a k,
    hY.eigenvectorUnitary_apply b k]
  simp only [Function.comp_apply]; rw [mul_right_comm, mul_comm]; rfl

private lemma mmwMap_eq_sum_pureStateDensity {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) :
    mmwMap Y =
      ∑ k : m, (Real.exp (hY.eigenvalues k) / RCLike.re (NormedSpace.exp Y).trace) •
        pureStateDensity (hY.eigenvectorBasis k) := by
  simp only [mmwMap_def, Matrix.gibbsDensity_def, inv_one, one_smul, neg_neg]
  rw [exp_eq_sum_pureStateDensity hY, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, div_eq_inv_mul]

private lemma rayleigh_mmwMap_eq_sum {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) (v : EuclideanSpace ℂ m) :
    RCLike.re (star v.ofLp ⬝ᵥ (mmwMap Y).mulVec v.ofLp) =
      ∑ k : m, (Real.exp (hY.eigenvalues k) / RCLike.re (NormedSpace.exp Y).trace) *
        ‖⟪hY.eigenvectorBasis k, v⟫_ℂ‖ ^ 2 := by
  rw [← trace_mul_pureStateDensity, mmwMap_eq_sum_pureStateDensity hY, Finset.sum_mul,
    Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc, Matrix.trace_smul, RCLike.smul_re,
    trace_pureStateDensity_mul_pureStateDensity]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, norm_inner_symm]

private lemma norm_mmwMap_sub_pure_eigenvector_le {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) {kmax : m} {g : ℝ}
    (hgap : ∀ k : m, k ≠ kmax → g ≤ hH.eigenvalues kmax - hH.eigenvalues k) :
    ‖mmwMap H - pureStateDensity (hH.eigenvectorBasis kmax)‖ ≤
      2 * (Fintype.card m : ℝ) * Real.exp (-g) := by
  set Z : ℝ := RCLike.re (NormedSpace.exp H).trace; have hZ_pos : 0 < Z := hH.re_trace_exp_pos
  have hZ_eq : Z = ∑ j : m, Real.exp (hH.eigenvalues j) := hH.re_trace_exp_eq_sum_exp_eigenvalues
  let p : m → ℝ := fun k ↦ Real.exp (hH.eigenvalues k) / Z
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hp_sum : ∑ k : m, p k = 1 := by simp only [p, ← Finset.sum_div, ← hZ_eq, div_self hZ_pos.ne']
  have h1_sub : 1 - p kmax = ∑ k ∈ Finset.univ.erase kmax, p k := by
    linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ kmax)]
  have hdiff : mmwMap H - pureStateDensity (hH.eigenvectorBasis kmax) =
      (-(1 - p kmax)) • pureStateDensity (hH.eigenvectorBasis kmax) +
        ∑ k ∈ Finset.univ.erase kmax, p k • pureStateDensity (hH.eigenvectorBasis k) := by
    rw [mmwMap_eq_sum_pureStateDensity hH,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kmax),
      ← show p kmax • pureStateDensity (hH.eigenvectorBasis kmax) -
        pureStateDensity (hH.eigenvectorBasis kmax) =
        (-(1 - p kmax)) • pureStateDensity (hH.eigenvectorBasis kmax) by
          rw [neg_sub, sub_smul, one_smul]]
    abel
  have hnorm_e : ∀ k : m, ‖pureStateDensity (hH.eigenvectorBasis k)‖ = 1 := fun k ↦
    frobenius_norm_pureStateDensity_eq_one (hH.eigenvectorBasis.orthonormal.norm_eq_one k)
  have h1_nn : 0 ≤ 1 - p kmax := by rw [h1_sub]; exact Finset.sum_nonneg fun k _ ↦ hp_nn k
  have htri : ‖mmwMap H - pureStateDensity (hH.eigenvectorBasis kmax)‖ ≤
      2 * ∑ k ∈ Finset.univ.erase kmax, p k := by
    rw [hdiff]
    have h1 : ‖(-(1 - p kmax)) • pureStateDensity (hH.eigenvectorBasis kmax)‖ = 1 - p kmax := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h1_nn, hnorm_e, mul_one]
    have h2 : ‖∑ k ∈ Finset.univ.erase kmax, p k • pureStateDensity (hH.eigenvectorBasis k)‖ ≤
        ∑ k ∈ Finset.univ.erase kmax, p k :=
      (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn k), hnorm_e, mul_one]
    linarith [norm_add_le ((-(1 - p kmax)) • pureStateDensity (hH.eigenvectorBasis kmax))
      (∑ k ∈ Finset.univ.erase kmax, p k • pureStateDensity (hH.eigenvectorBasis k))]
  have hp_le : ∀ k ∈ Finset.univ.erase kmax, p k ≤ Real.exp (-g) := fun k hk ↦ by
    have hZ_ge : Real.exp (hH.eigenvalues kmax) ≤ Z := by
      rw [hZ_eq]; exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ kmax)
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ_ge).trans <|
      (Real.exp_sub _ _).symm.trans_le <| Real.exp_le_exp.mpr <| by
        linarith [hgap k (Finset.ne_of_mem_erase hk)]
  have hsum_le : ∑ k ∈ Finset.univ.erase kmax, p k ≤ (Fintype.card m : ℝ) * Real.exp (-g) := by
    refine (Finset.sum_le_sum hp_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast Finset.card_le_univ _
  linarith

/-! ### Public Spectral-Trapping & Dual-Perturbation Theorems -/

/-- Scalar identity shifts leave `mmwMap` invariant: `mmwMap (Y + c • 1) = mmwMap Y`. -/
theorem mmwMap_add_smul_one {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) (c : ℝ) :
    mmwMap (Y + c • (1 : Matrix m m ℂ)) = mmwMap Y :=
  mmwMap_add_real_smul_one hY c

/-- For any matrix `A` and unit vector `v`, the real part of the Rayleigh quotient is bounded in
absolute value by the Frobenius norm `‖A‖`. -/
theorem abs_rayleigh_le_norm {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    {v : EuclideanSpace ℂ m} (hv : ‖v‖ = 1) :
    |RCLike.re (star v.ofLp ⬝ᵥ A.mulVec v.ofLp)| ≤ ‖A‖ := by
  rw [← trace_mul_pureStateDensity,
    show (A * pureStateDensity v).trace = ⟪Aᴴ, pureStateDensity v⟫_ℂ by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]]
  exact (RCLike.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans_eq <| by
    rw [frobenius_norm_conjTranspose, frobenius_norm_pureStateDensity_eq_one hv, mul_one]

/-- Bessel inequality for two orthonormal vectors `u₀, w` and a unit vector `ψ`:
`‖⟪ψ, w⟫_ℂ‖ ^ 2 ≤ 1 - ‖⟪ψ, u₀⟫_ℂ‖ ^ 2`. -/
theorem norm_inner_sq_le_one_sub_of_orth {m : Type*} [Fintype m]
    {ψ u₀ w : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) (hu₀ : ‖u₀‖ = 1) (hw : ‖w‖ = 1)
    (horth : ⟪u₀, w⟫_ℂ = 0) :
    ‖⟪ψ, w⟫_ℂ‖ ^ 2 ≤ 1 - ‖⟪ψ, u₀⟫_ℂ‖ ^ 2 := by
  have horth' : ⟪w, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  set p : EuclideanSpace ℂ m := ⟪u₀, ψ⟫_ℂ • u₀ + ⟪w, ψ⟫_ℂ • w
  have hp_orth : ⟪p, ψ - p⟫_ℂ = 0 := by
    have h1 : ⟪u₀, ψ - p⟫_ℂ = 0 := by
      simp [p, inner_sub_right, inner_add_right, inner_smul_right, horth,
        inner_self_eq_norm_sq_to_K, hu₀]
    have h2 : ⟪w, ψ - p⟫_ℂ = 0 := by
      simp [p, inner_sub_right, inner_add_right, inner_smul_right, horth',
        inner_self_eq_norm_sq_to_K, hw]
    simp only [p, inner_add_left, inner_smul_left, h1, h2, mul_zero, add_zero]
  have hpyth1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (ψ - p) hp_orth
  rw [add_sub_cancel, hψ, one_mul] at hpyth1
  have hpyth2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (⟪u₀, ψ⟫_ℂ • u₀) (⟪w, ψ⟫_ℂ • w) (by rw [inner_smul_left, inner_smul_right, horth]; simp)
  rw [norm_smul, hu₀, mul_one, norm_smul, hw, mul_one] at hpyth2
  have hp_sq : ‖p‖ ^ 2 = ‖⟪ψ, u₀⟫_ℂ‖ ^ 2 + ‖⟪ψ, w⟫_ℂ‖ ^ 2 := by
    rw [norm_inner_symm ψ u₀, norm_inner_symm ψ w]
    linarith [sq ‖p‖, sq ‖⟪u₀, ψ⟫_ℂ‖, sq ‖⟪w, ψ⟫_ℂ‖]
  nlinarith [sq ‖p‖, sq ‖ψ - p‖, sq_nonneg ‖ψ - p‖]

/-- Spectral-gap extraction from Euclidean proximity of `mmwMap Y` to a pure state
`pureStateDensity ψstar`: if `‖mmwMap Y - pureStateDensity ψstar‖ < r₁` with `0 < r₁ < 1 / 2`,
then the top eigenvector `u₀` of `Y` is close to `ψstar`, has a Rayleigh spectral gap of at least
`Real.log ((1 - r₁) / r₁)` over its orthogonal complement, and satisfies
`D(|u₀⟩⟨u₀| ‖ mmwMap Y) < 2 * r₁`. -/
theorem exists_top_eigenvector_of_mmwMap_sub_pure_lt {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {ψstar : EuclideanSpace ℂ m} (hψ : ‖ψstar‖ = 1) {Y : Matrix m m ℂ}
    (hY : Y.IsHermitian) {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁ : r₁ < 1 / 2)
    (hdist : ‖mmwMap Y - pureStateDensity ψstar‖ < r₁) :
    ∃ (u₀ : EuclideanSpace ℂ m) (lam₀ : ℝ),
      ‖u₀‖ = 1 ∧
      1 - ‖⟪ψstar, u₀⟫_ℂ‖ ^ 2 < 2 * r₁ ∧
      ‖pureStateDensity u₀ - pureStateDensity ψstar‖ < 2 * Real.sqrt r₁ ∧
      RCLike.re (star u₀.ofLp ⬝ᵥ Y.mulVec u₀.ofLp) = lam₀ ∧
      (∀ w : EuclideanSpace ℂ m, ‖w‖ = 1 → ⟪u₀, w⟫_ℂ = 0 →
        RCLike.re (star w.ofLp ⬝ᵥ Y.mulVec w.ofLp) ≤ lam₀ - Real.log ((1 - r₁) / r₁)) ∧
      Matrix.realRelativeEntropy (pureStateDensity u₀) (mmwMap Y) < 2 * r₁ := by
  obtain ⟨kmax, -, hkmax⟩ := Finset.exists_max_image Finset.univ hY.eigenvalues Finset.univ_nonempty
  set u₀ : EuclideanSpace ℂ m := hY.eigenvectorBasis kmax; set lam₀ : ℝ := hY.eigenvalues kmax
  have hu₀ : ‖u₀‖ = 1 := hY.eigenvectorBasis.orthonormal.norm_eq_one kmax
  set Z : ℝ := RCLike.re (NormedSpace.exp Y).trace; have hZ_pos : 0 < Z := hY.re_trace_exp_pos
  have hZ_eq : Z = ∑ j : m, Real.exp (hY.eigenvalues j) := hY.re_trace_exp_eq_sum_exp_eigenvalues
  let p : m → ℝ := fun k ↦ Real.exp (hY.eigenvalues k) / Z
  have hp_pos : ∀ k, 0 < p k := fun k ↦ div_pos (Real.exp_pos _) hZ_pos
  have hp_sum : ∑ k : m, p k = 1 := by simp only [p, ← Finset.sum_div, ← hZ_eq, div_self hZ_pos.ne']
  have hp_le_max : ∀ k, p k ≤ p kmax := fun k ↦
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hkmax k (Finset.mem_univ k))) hZ_pos.le
  have hp_max_le1 : p kmax ≤ 1 := by
    rw [← hp_sum]; exact Finset.single_le_sum (fun j _ ↦ (hp_pos j).le) (Finset.mem_univ kmax)
  have hray_mmw_gt : 1 - r₁ < RCLike.re (star ψstar.ofLp ⬝ᵥ (mmwMap Y).mulVec ψstar.ofLp) := by
    have habs := (abs_rayleigh_le_norm (mmwMap Y - pureStateDensity ψstar) hψ).trans_lt hdist
    have h1 : star ψstar.ofLp ⬝ᵥ (pureStateDensity ψstar).mulVec ψstar.ofLp = 1 := by
      rw [← trace_mul_pureStateDensity, trace_pureStateDensity_mul_pureStateDensity,
        inner_self_eq_norm_sq_to_K, hψ]; simp
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, h1, RCLike.one_re] at habs
    linarith [(abs_lt.mp habs).1]
  have hsum_coeff : ∑ k : m, ‖⟪hY.eigenvectorBasis k, ψstar⟫_ℂ‖ ^ 2 = 1 := by
    rw [hY.eigenvectorBasis.sum_sq_norm_inner_right ψstar, hψ, one_pow]
  have hp_max_gt : 1 - r₁ < p kmax := by
    have hle : RCLike.re (star ψstar.ofLp ⬝ᵥ (mmwMap Y).mulVec ψstar.ofLp) ≤ p kmax := by
      rw [rayleigh_mmwMap_eq_sum hY ψstar]
      calc ∑ k : m, p k * ‖⟪hY.eigenvectorBasis k, ψstar⟫_ℂ‖ ^ 2
          ≤ ∑ k : m, p kmax * ‖⟪hY.eigenvectorBasis k, ψstar⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hp_le_max k) (sq_nonneg _)
        _ = p kmax := by rw [← Finset.mul_sum, hsum_coeff, mul_one]
    linarith
  have hrem_lt : ∑ k ∈ Finset.univ.erase kmax, p k < r₁ := by
    linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ kmax)]
  have hoverlap : 1 - ‖⟪ψstar, u₀⟫_ℂ‖ ^ 2 < 2 * r₁ := by
    have hle : RCLike.re (star ψstar.ofLp ⬝ᵥ (mmwMap Y).mulVec ψstar.ofLp) ≤
        ‖⟪ψstar, u₀⟫_ℂ‖ ^ 2 + ∑ k ∈ Finset.univ.erase kmax, p k := by
      rw [rayleigh_mmwMap_eq_sum hY ψstar,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kmax)]
      have h0 : p kmax * ‖⟪u₀, ψstar⟫_ℂ‖ ^ 2 ≤ ‖⟪ψstar, u₀⟫_ℂ‖ ^ 2 := by
        rw [norm_inner_symm u₀ ψstar]; nlinarith [sq_nonneg ‖⟪ψstar, u₀⟫_ℂ‖]
      have htail : ∑ k ∈ Finset.univ.erase kmax, p k * ‖⟪hY.eigenvectorBasis k, ψstar⟫_ℂ‖ ^ 2 ≤
          ∑ k ∈ Finset.univ.erase kmax, p k := Finset.sum_le_sum fun k _ ↦ by
        have h1 := norm_inner_le_norm (𝕜 := ℂ) (hY.eigenvectorBasis k) ψstar
        rw [hY.eigenvectorBasis.orthonormal.norm_eq_one k, hψ, mul_one] at h1
        exact mul_le_of_le_one_right (hp_pos k).le
          (by nlinarith [norm_nonneg ⟪hY.eigenvectorBasis k, ψstar⟫_ℂ])
      linarith
    linarith
  have hpure_dist : ‖pureStateDensity u₀ - pureStateDensity ψstar‖ < 2 * Real.sqrt r₁ := by
    have hsq : ‖pureStateDensity u₀ - pureStateDensity ψstar‖ ^ 2 < (2 * Real.sqrt r₁) ^ 2 := by
      rw [frobenius_norm_sq_pureStateDensity_sub hu₀ hψ, mul_pow, Real.sq_sqrt hr₁0.le]; linarith
    nlinarith [norm_nonneg (pureStateDensity u₀ - pureStateDensity ψstar), Real.sqrt_nonneg r₁]
  have hray_u₀ : RCLike.re (star u₀.ofLp ⬝ᵥ Y.mulVec u₀.ofLp) = lam₀ := by
    have hev : Y.mulVec u₀.ofLp = (lam₀ : ℂ) • u₀.ofLp := by
      simpa [← Complex.coe_smul] using hY.mulVec_eigenvectorBasis kmax
    rw [hev, dotProduct_smul, star_dotProduct_self_eq_norm_sq, hu₀]; simp
  have hgap : ∀ w : EuclideanSpace ℂ m, ‖w‖ = 1 → ⟪u₀, w⟫_ℂ = 0 →
      RCLike.re (star w.ofLp ⬝ᵥ Y.mulVec w.ofLp) ≤ lam₀ - Real.log ((1 - r₁) / r₁) := by
    intro w hw horth
    have heig_le : ∀ k : m, k ≠ kmax → hY.eigenvalues k ≤ lam₀ - Real.log ((1 - r₁) / r₁) := by
      intro k hk
      have hpk_lt : p k < r₁ := by
        linarith [Finset.single_le_sum (fun j _ ↦ (hp_pos j).le)
          (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)]
      have h1r₁ : 0 < 1 - r₁ := by linarith
      have hrat : Real.exp (hY.eigenvalues k - lam₀) < r₁ / (1 - r₁) := by
        rw [Real.exp_sub, show Real.exp (hY.eigenvalues k) / Real.exp lam₀ = p k / p kmax by
          simp only [p, lam₀]; field_simp [hZ_pos.ne', (Real.exp_pos (hY.eigenvalues kmax)).ne']]
        exact (div_lt_div_of_pos_right hpk_lt (hp_pos kmax)).trans
          (div_lt_div_of_pos_left hr₁0 h1r₁ hp_max_gt)
      have hlog := Real.log_lt_log (Real.exp_pos _) hrat
      rw [Real.log_exp, Real.log_div hr₁0.ne' h1r₁.ne'] at hlog
      rw [Real.log_div h1r₁.ne' hr₁0.ne']; linarith
    rw [isHermitian_rayleigh_eq_sum_eigenvalues hY w,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kmax)]
    have h0 : ‖⟪u₀, w⟫_ℂ‖ ^ 2 = 0 := by rw [horth, norm_zero, zero_pow two_ne_zero]
    have hsum_w : ∑ k ∈ Finset.univ.erase kmax, ‖⟪hY.eigenvectorBasis k, w⟫_ℂ‖ ^ 2 = 1 := by
      have hall : ∑ k : m, ‖⟪hY.eigenvectorBasis k, w⟫_ℂ‖ ^ 2 = 1 := by
        rw [hY.eigenvectorBasis.sum_sq_norm_inner_right w, hw, one_pow]
      linarith [Finset.add_sum_erase Finset.univ
        (fun k ↦ ‖⟪hY.eigenvectorBasis k, w⟫_ℂ‖ ^ 2) (Finset.mem_univ kmax)]
    calc lam₀ * ‖⟪u₀, w⟫_ℂ‖ ^ 2 +
          ∑ k ∈ Finset.univ.erase kmax, hY.eigenvalues k * ‖⟪hY.eigenvectorBasis k, w⟫_ℂ‖ ^ 2
        = ∑ k ∈ Finset.univ.erase kmax, hY.eigenvalues k * ‖⟪hY.eigenvectorBasis k, w⟫_ℂ‖ ^ 2 := by
          rw [h0, mul_zero, zero_add]
      _ ≤ ∑ k ∈ Finset.univ.erase kmax,
            (lam₀ - Real.log ((1 - r₁) / r₁)) * ‖⟪hY.eigenvectorBasis k, w⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_right (heig_le k (Finset.ne_of_mem_erase hk)) (sq_nonneg _)
      _ = lam₀ - Real.log ((1 - r₁) / r₁) := by rw [← Finset.mul_sum, hsum_w, mul_one]
  have hkl : Matrix.realRelativeEntropy (pureStateDensity u₀) (mmwMap Y) < 2 * r₁ := by
    rw [realRelativeEntropy_pure_mmwMap_eq hu₀ hY, hray_u₀]
    have h1r₁ : 0 < 1 - r₁ := by linarith
    have heq : Real.log Z - lam₀ = Real.log (p kmax)⁻¹ := by
      rw [Real.log_inv, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring
    rw [heq]
    have hlog_lt := Real.log_lt_log (inv_pos.mpr (hp_pos kmax)) (inv_strictAnti₀ h1r₁ hp_max_gt)
    have hlog_le := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r₁)
    have hfrac : (1 - r₁)⁻¹ - 1 < 2 * r₁ := by
      rw [show (1 - r₁)⁻¹ - 1 = r₁ / (1 - r₁) by field_simp [h1r₁.ne']; ring, div_lt_iff₀ h1r₁]
      nlinarith
    linarith
  exact ⟨u₀, lam₀, hu₀, hoverlap, hpure_dist, hray_u₀, hgap, hkl⟩

/-- Quantitative Euclidean proximity of `mmwMap H` to a pure state `pureStateDensity u₀` from a
Rayleigh spectral gap `α - β > 0` and relative entropy `D(|u₀⟩⟨u₀| ‖ mmwMap H)`. -/
theorem norm_mmwMap_sub_pure_le_of_rayleigh_gap {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) {u₀ : EuclideanSpace ℂ m}
    (hu₀ : ‖u₀‖ = 1) {α β : ℝ} (hg : 0 < α - β)
    (hα : α ≤ RCLike.re (star u₀.ofLp ⬝ᵥ H.mulVec u₀.ofLp))
    (hβ : ∀ w : EuclideanSpace ℂ m, ‖w‖ = 1 → ⟪u₀, w⟫_ℂ = 0 →
      RCLike.re (star w.ofLp ⬝ᵥ H.mulVec w.ofLp) ≤ β) :
    ‖mmwMap H - pureStateDensity u₀‖ ≤
      2 * (Fintype.card m : ℝ) * Real.exp (-(α - β)) +
        Real.sqrt (2 * Matrix.realRelativeEntropy (pureStateDensity u₀) (mmwMap H) / (α - β)) := by
  obtain ⟨kmax, -, hkmax⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  set e : m → EuclideanSpace ℂ m := fun k ↦ hH.eigenvectorBasis k
  have hsum_u₀ : ∑ k : m, ‖⟪e k, u₀⟫_ℂ‖ ^ 2 = 1 := by
    rw [hH.eigenvectorBasis.sum_sq_norm_inner_right u₀, hu₀, one_pow]
  have hlam_max : α ≤ hH.eigenvalues kmax := by
    have hle : RCLike.re (star u₀.ofLp ⬝ᵥ H.mulVec u₀.ofLp) ≤ hH.eigenvalues kmax := by
      rw [isHermitian_rayleigh_eq_sum_eigenvalues hH u₀]
      calc ∑ k : m, hH.eigenvalues k * ‖⟪e k, u₀⟫_ℂ‖ ^ 2
          ≤ ∑ k : m, hH.eigenvalues kmax * ‖⟪e k, u₀⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (hkmax k (Finset.mem_univ k)) (sq_nonneg _)
        _ = hH.eigenvalues kmax := by rw [← Finset.mul_sum, hsum_u₀, mul_one]
    linarith
  have hlam_le_β : ∀ k : m, k ≠ kmax → hH.eigenvalues k ≤ β := by
    intro k hk; by_contra hlt; push Not at hlt
    set a : ℂ := ⟪u₀, e kmax⟫_ℂ; set b : ℂ := ⟪u₀, e k⟫_ℂ
    by_cases hb : b = 0
    · have hray_k : RCLike.re (star (e k).ofLp ⬝ᵥ H.mulVec (e k).ofLp) = hH.eigenvalues k := by
        have hev : H.mulVec (e k).ofLp = (hH.eigenvalues k : ℂ) • (e k).ofLp := by
          simpa [← Complex.coe_smul] using hH.mulVec_eigenvectorBasis k
        rw [hev, dotProduct_smul, star_dotProduct_self_eq_norm_sq,
          hH.eigenvectorBasis.orthonormal.norm_eq_one k]; simp
      linarith [hβ (e k) (hH.eigenvectorBasis.orthonormal.norm_eq_one k) hb]
    · set w₀ : EuclideanSpace ℂ m := b • e kmax - a • e k
      have he_orth : ⟪e kmax, e k⟫_ℂ = 0 := hH.eigenvectorBasis.orthonormal.2 hk.symm
      have he_orth' : ⟪e k, e kmax⟫_ℂ = 0 := hH.eigenvectorBasis.orthonormal.2 hk
      have he_max_norm : ‖e kmax‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one kmax
      have he_k_norm : ‖e k‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one k
      have hw₀_orth : ⟪u₀, w₀⟫_ℂ = 0 := by
        simp only [w₀, inner_sub_right, inner_smul_right, a, b]; ring
      have hw₀_norm_sq : ‖w₀‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 := by
        have h0 : ⟪b • e kmax, (-a) • e k⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_smul_right, he_orth, mul_zero, mul_zero]
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (b • e kmax) ((-a) • e k) h0
        rw [show b • e kmax + (-a) • e k = w₀ by simp [w₀, sub_eq_add_neg], norm_smul,
          he_max_norm, mul_one, norm_smul, norm_neg, he_k_norm, mul_one] at hpyth
        linarith [sq ‖w₀‖, sq ‖b‖, sq ‖a‖]
      have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
      have hw₀_pos : 0 < ‖w₀‖ := by nlinarith [norm_nonneg w₀, sq_nonneg ‖a‖]
      set w : EuclideanSpace ℂ m := ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₀_pos),
          inv_mul_cancel₀ hw₀_pos.ne']
      have hw_orth : ⟪u₀, w⟫_ℂ = 0 := by rw [inner_smul_right, hw₀_orth, mul_zero]
      have hHw₀ : Matrix.toEuclideanLin H w₀ =
          (b * (hH.eigenvalues kmax : ℂ)) • e kmax - (a * (hH.eigenvalues k : ℂ)) • e k := by
        simp only [w₀, e, map_sub, map_smul, Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis,
          smul_smul, mul_comm]; rfl
      have hinner_w₀ : RCLike.re (star w₀.ofLp ⬝ᵥ H.mulVec w₀.ofLp) =
          ‖b‖ ^ 2 * hH.eigenvalues kmax + ‖a‖ ^ 2 * hH.eigenvalues k := by
        rw [star_dotProduct_mulVec_eq_inner, hHw₀]
        have h1 : ⟪b • e kmax - a • e k,
            (b * (hH.eigenvalues kmax : ℂ)) • e kmax - (a * (hH.eigenvalues k : ℂ)) • e k⟫_ℂ =
            ((‖b‖ ^ 2 * hH.eigenvalues kmax + ‖a‖ ^ 2 * hH.eigenvalues k : ℝ) : ℂ) := by
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            he_orth, he_orth', mul_zero, sub_zero, zero_sub, inner_self_eq_norm_sq_to_K,
            he_max_norm, he_k_norm, map_one, one_pow, mul_one]
          have hbb : (starRingEnd ℂ) b * b = (‖b‖ : ℂ) ^ 2 := by rw [Complex.conj_mul']
          have haa : (starRingEnd ℂ) a * a = (‖a‖ : ℂ) ^ 2 := by rw [Complex.conj_mul']
          push_cast
          linear_combination (hH.eigenvalues kmax : ℂ) * hbb + (hH.eigenvalues k : ℂ) * haa
        rw [h1, RCLike.re_to_complex, Complex.ofReal_re]
      have hray_w : RCLike.re (star w.ofLp ⬝ᵥ H.mulVec w.ofLp) =
          (‖b‖ ^ 2 * hH.eigenvalues kmax + ‖a‖ ^ 2 * hH.eigenvalues k) / ‖w₀‖ ^ 2 := by
        rw [star_dotProduct_mulVec_eq_inner]
        have hscale : ⟪w, Matrix.toEuclideanLin H w⟫_ℂ =
            ((‖w₀‖ ^ 2)⁻¹ : ℝ) • ⟪w₀, Matrix.toEuclideanLin H w₀⟫_ℂ := by
          simp only [w, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            Complex.real_smul]; push_cast; ring
        rw [hscale, RCLike.smul_re, ← star_dotProduct_mulVec_eq_inner, hinner_w₀, div_eq_inv_mul]
      have hle := hβ w hw_norm hw_orth
      rw [hray_w, div_le_iff₀ (sq_pos_of_pos hw₀_pos), hw₀_norm_sq] at hle
      nlinarith [sq_nonneg ‖a‖]
  have hgap_eig : ∀ k : m, k ≠ kmax → α - β ≤ hH.eigenvalues kmax - hH.eigenvalues k :=
    fun k hk ↦ by linarith [hlam_le_β k hk]
  have hpart1 := norm_mmwMap_sub_pure_eigenvector_le hH hgap_eig
  have hkl_ge : (α - β) * (1 - ‖⟪u₀, e kmax⟫_ℂ‖ ^ 2) ≤
      Matrix.realRelativeEntropy (pureStateDensity u₀) (mmwMap H) := by
    rw [realRelativeEntropy_pure_mmwMap_eq hu₀ hH, isHermitian_rayleigh_eq_sum_eigenvalues hH u₀]
    have hlog_ge := hH.eigenvalues_le_log_re_trace_exp kmax
    have herase : ∑ k ∈ Finset.univ.erase kmax, ‖⟪e k, u₀⟫_ℂ‖ ^ 2 = 1 - ‖⟪u₀, e kmax⟫_ℂ‖ ^ 2 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ ‖⟪e k, u₀⟫_ℂ‖ ^ 2)
        (Finset.mem_univ kmax)
      rw [norm_inner_symm (e kmax) u₀] at hsplit; linarith
    have hdiff_eq : hH.eigenvalues kmax - ∑ k : m, hH.eigenvalues k * ‖⟪e k, u₀⟫_ℂ‖ ^ 2 =
        ∑ k ∈ Finset.univ.erase kmax,
          (hH.eigenvalues kmax - hH.eigenvalues k) * ‖⟪e k, u₀⟫_ℂ‖ ^ 2 := by
      have h1 : hH.eigenvalues kmax = ∑ k : m, hH.eigenvalues kmax * ‖⟪e k, u₀⟫_ℂ‖ ^ 2 := by
        rw [← Finset.mul_sum, hsum_u₀, mul_one]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kmax)]
      simp only [sub_self, zero_add]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_ge : (α - β) * (1 - ‖⟪u₀, e kmax⟫_ℂ‖ ^ 2) ≤
        ∑ k ∈ Finset.univ.erase kmax,
          (hH.eigenvalues kmax - hH.eigenvalues k) * ‖⟪e k, u₀⟫_ℂ‖ ^ 2 := by
      rw [← herase, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right (hgap_eig k (Finset.ne_of_mem_erase hk)) (sq_nonneg _)
    linarith
  have hpart2 : ‖pureStateDensity (e kmax) - pureStateDensity u₀‖ ≤
      Real.sqrt (2 * Matrix.realRelativeEntropy (pureStateDensity u₀) (mmwMap H) / (α - β)) := by
    rw [← Real.sqrt_sq (norm_nonneg (pureStateDensity (e kmax) - pureStateDensity u₀)),
      frobenius_norm_sq_pureStateDensity_sub (hH.eigenvectorBasis.orthonormal.norm_eq_one kmax) hu₀]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hg).mpr (by linarith))
  calc ‖mmwMap H - pureStateDensity u₀‖
      = ‖(mmwMap H - pureStateDensity (e kmax)) +
          (pureStateDensity (e kmax) - pureStateDensity u₀)‖ := by abel_nf
    _ ≤ ‖mmwMap H - pureStateDensity (e kmax)‖ +
          ‖pureStateDensity (e kmax) - pureStateDensity u₀‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hpart1 hpart2

/-- Uniform Euclidean initialization radius under bounded Hermitian dual perturbations around a
pure-state profile `Xstar`: for any `B₀ ≥ 0` and `r₁ > 0`, there exists `r₀ > 0` such that
whenever `‖jointMmwMap Y₀ - Xstar‖ < r₀` and `‖W‖ ≤ B₀`, we have
`‖jointMmwMap (Y₀ + W) - Xstar‖ < r₁`. -/
theorem exists_euclidean_init_radius_for_dual_perturbation {ι : Type*} [Fintype ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    {Xstar : JointMatrix d} {ψstar : ∀ i, EuclideanSpace ℂ (d i)} (hψ : ∀ i, ‖ψstar i‖ = 1)
    (hXstar : ∀ i, Xstar i = pureStateDensity (ψstar i)) {B₀ r₁ : ℝ} (hB₀ : 0 ≤ B₀)
    (hr₁ : 0 < r₁) :
    ∃ r₀ > 0, ∀ (Y₀ W : JointMatrix d), (∀ i, (Y₀ i).IsHermitian) → (∀ i, (W i).IsHermitian) →
      ‖W‖ ≤ B₀ → ‖jointMmwMap Y₀ - Xstar‖ < r₀ → ‖jointMmwMap (Y₀ + W) - Xstar‖ < r₁ := by
  by_cases hι : Nonempty ι
  · set n : ℝ := (Fintype.card ι : ℝ); have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    set δ : ℝ := r₁ / Real.sqrt n; have hδ_pos : 0 < δ := div_pos hr₁ (Real.sqrt_pos.mpr hn_pos)
    set dmax : ℝ := ∑ i : ι, (Fintype.card (d i) : ℝ)
    have hdmax_ge : ∀ i : ι, (Fintype.card (d i) : ℝ) ≤ dmax := fun i ↦
      Finset.single_le_sum (f := fun j : ι ↦ (Fintype.card (d j) : ℝ))
        (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    have hdmax_pos : 0 < dmax :=
      let ⟨i₀⟩ := hι; lt_of_lt_of_le (Nat.cast_pos.mpr Fintype.card_pos) (hdmax_ge i₀)
    set C : ℝ := 1 + 2 * B₀ + B₀ ^ 2 / 2; have hC_pos : 0 < C := by positivity
    set G : ℝ := max 1 (max (Real.log (6 * dmax / δ) + 1) (18 * C / δ ^ 2 + 1))
    have hG_pos : 0 < G := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hG_log : Real.log (6 * dmax / δ) < G :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
    have hG_C : 18 * C / δ ^ 2 < G :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
    set r₀ : ℝ := min (1 / 4) (min ((δ / 7) ^ 2) ((1 + Real.exp (G + 2 * B₀))⁻¹))
    have hr₀_pos : 0 < r₀ :=
      lt_min (by norm_num) (lt_min (by positivity) (inv_pos.mpr (by positivity)))
    have hr₀_lt_half : r₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsqrt_r₀ : 2 * Real.sqrt r₀ < δ / 3 := by
      have h1 : Real.sqrt r₀ ≤ δ / 7 :=
        (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
          (Real.sqrt_sq (by positivity))
      linarith
    have hgap_ge_G : G ≤ Real.log ((1 - r₀) / r₀) - 2 * B₀ := by
      have hinv : 1 + Real.exp (G + 2 * B₀) ≤ r₀⁻¹ := by
        rw [← inv_inv (1 + Real.exp (G + 2 * B₀))]
        exact inv_anti₀ hr₀_pos ((min_le_right _ _).trans (min_le_right _ _))
      have hrat : Real.exp (G + 2 * B₀) ≤ (1 - r₀) / r₀ := by
        rw [show (1 - r₀) / r₀ = r₀⁻¹ - 1 by field_simp [hr₀_pos.ne']]; linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hrat; rw [Real.log_exp] at hlog; linarith
    have hexp_bound : 2 * dmax * Real.exp (-G) < δ / 3 := by
      have h1 : Real.exp (-G) < δ / (6 * dmax) := by
        have h : Real.exp (-G) < Real.exp (-Real.log (6 * dmax / δ)) :=
          Real.exp_lt_exp.mpr (neg_lt_neg hG_log)
        rwa [Real.exp_neg (Real.log _), Real.exp_log (div_pos (by positivity) hδ_pos), inv_div] at h
      have h2 := mul_lt_mul_of_pos_left h1 (show 0 < 2 * dmax by positivity)
      rw [show 2 * dmax * (δ / (6 * dmax)) = δ / 3 by field_simp [hdmax_pos.ne']; ring] at h2
      exact h2
    have hsqrt_bound : Real.sqrt (2 * C / G) < δ / 3 := by
      have h1 : 2 * C / G < (δ / 3) ^ 2 := by
        rw [div_lt_iff₀ hG_pos]
        have h2 := mul_lt_mul_of_pos_left hG_C (show 0 < (δ / 3) ^ 2 by positivity)
        rw [show (δ / 3) ^ 2 * (18 * C / δ ^ 2) = 2 * C by field_simp [hδ_pos.ne']; ring] at h2
        linarith
      exact (Real.sqrt_lt_sqrt (by positivity) h1).trans_eq (Real.sqrt_sq (by positivity))
    refine ⟨r₀, hr₀_pos, fun Y₀ W hY₀ hW hW_le hdist ↦ ?_⟩
    have hcoord_lt : ∀ i : ι, ‖mmwMap (Y₀ i + W i) - Xstar i‖ < δ := fun i ↦ by
      have hdist_i : ‖mmwMap (Y₀ i) - pureStateDensity (ψstar i)‖ < r₀ := by
        simpa [hXstar i] using lt_of_le_of_lt (PiLp.norm_apply_le (jointMmwMap Y₀ - Xstar) i) hdist
      have hWi_le : ‖W i‖ ≤ B₀ := (PiLp.norm_apply_le W i).trans hW_le
      obtain ⟨u₀, lam₀, hu₀, -, hup_dist, hray_u₀, hray_orth, hkl_Y₀⟩ :=
        exists_top_eigenvector_of_mmwMap_sub_pure_lt (hψ i) (hY₀ i) hr₀_pos hr₀_lt_half hdist_i
      have hD_le_C :
          Matrix.realRelativeEntropy (pureStateDensity u₀) (mmwMap (Y₀ i + W i)) ≤ C := by
        have hstep := (isDensityMatrix_pureStateDensity_iff.mpr
          hu₀).realRelativeEntropy_gibbsDensity_neg_one_add_le (hY₀ i) (hW i) 1
        simp only [one_smul, one_pow, one_mul, ← mmwMap_def] at hstep
        have hlin : RCLike.re (W i * (mmwMap (Y₀ i) - pureStateDensity u₀)).trace ≤ 2 * B₀ := by
          rw [show (W i * (mmwMap (Y₀ i) - pureStateDensity u₀)).trace =
              ⟪W i, mmwMap (Y₀ i) - pureStateDensity u₀⟫_ℂ by
            rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hW i).eq]]
          have hdiff_le : ‖mmwMap (Y₀ i) - pureStateDensity u₀‖ ≤ 2 := by
            linarith [norm_sub_le (mmwMap (Y₀ i)) (pureStateDensity u₀),
              (isDensityMatrix_mmwMap (hY₀ i)).frobenius_norm_le_one,
              (isDensityMatrix_pureStateDensity_iff.mpr hu₀).frobenius_norm_le_one]
          calc RCLike.re ⟪W i, mmwMap (Y₀ i) - pureStateDensity u₀⟫_ℂ
              ≤ ‖W i‖ * ‖mmwMap (Y₀ i) - pureStateDensity u₀‖ :=
                (le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
            _ ≤ B₀ * 2 := mul_le_mul hWi_le hdiff_le (norm_nonneg _) hB₀
            _ = 2 * B₀ := by ring
        have hsq_le : ‖W i‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hWi_le 2
        dsimp [C]; linarith
      set α : ℝ := lam₀ - B₀; set β : ℝ := lam₀ - Real.log ((1 - r₀) / r₀) + B₀
      have hgap_αβ : G ≤ α - β := by dsimp [α, β]; linarith
      have hg_pos : 0 < α - β := lt_of_lt_of_le hG_pos hgap_αβ
      have hα : α ≤ RCLike.re (star u₀.ofLp ⬝ᵥ (Y₀ i + W i).mulVec u₀.ofLp) := by
        rw [Matrix.add_mulVec, dotProduct_add, map_add, hray_u₀]
        linarith [(abs_le.mp ((abs_rayleigh_le_norm (W i) hu₀).trans hWi_le)).1]
      have hβ : ∀ w : EuclideanSpace ℂ (d i), ‖w‖ = 1 → ⟪u₀, w⟫_ℂ = 0 →
          RCLike.re (star w.ofLp ⬝ᵥ (Y₀ i + W i).mulVec w.ofLp) ≤ β := fun w hw horth ↦ by
        rw [Matrix.add_mulVec, dotProduct_add, map_add]
        linarith [hray_orth w hw horth,
          (abs_le.mp ((abs_rayleigh_le_norm (W i) hw).trans hWi_le)).2]
      have htrap := norm_mmwMap_sub_pure_le_of_rayleigh_gap ((hY₀ i).add (hW i)) hu₀ hg_pos hα hβ
      have hterm1 : 2 * (Fintype.card (d i) : ℝ) * Real.exp (-(α - β)) < δ / 3 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left (hdmax_ge i) (by positivity))
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)).trans_lt
          hexp_bound
      have hterm2 : Real.sqrt (2 * Matrix.realRelativeEntropy (pureStateDensity u₀)
          (mmwMap (Y₀ i + W i)) / (α - β)) < δ / 3 :=
        (Real.sqrt_le_sqrt <| (div_le_div_of_nonneg_right (by linarith) hg_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hG_pos hgap_αβ)).trans_lt hsqrt_bound
      rw [hXstar i]
      calc ‖mmwMap (Y₀ i + W i) - pureStateDensity (ψstar i)‖
          = ‖(mmwMap (Y₀ i + W i) - pureStateDensity u₀) +
              (pureStateDensity u₀ - pureStateDensity (ψstar i))‖ := by abel_nf
        _ ≤ ‖mmwMap (Y₀ i + W i) - pureStateDensity u₀‖ +
              ‖pureStateDensity u₀ - pureStateDensity (ψstar i)‖ := norm_add_le _ _
        _ < δ := by linarith
    have hsq : ‖jointMmwMap (Y₀ + W) - Xstar‖ ^ 2 < r₁ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum_lt : ∑ i : ι, ‖(jointMmwMap (Y₀ + W) - Xstar) i‖ ^ 2 < ∑ _i : ι, δ ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          pow_lt_pow_left₀ (by simpa using hcoord_lt i) (norm_nonneg _) two_ne_zero
      have hsum_eq : ∑ _i : ι, δ ^ 2 = r₁ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [δ, n]; rw [div_pow, Real.sq_sqrt hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
      linarith
    nlinarith [norm_nonneg (jointMmwMap (Y₀ + W) - Xstar)]
  · rw [not_nonempty_iff] at hι
    refine ⟨1, one_pos, fun Y₀ W _ _ _ _ ↦ ?_⟩
    rw [show jointMmwMap (Y₀ + W) - Xstar = 0 from PiLp.ext fun i ↦ isEmptyElim i, norm_zero]
    exact hr₁

end Papers.arxiv_2311_02423
