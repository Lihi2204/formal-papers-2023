module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v1), https://arxiv.org/abs/2309.14958v1. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2309_14958.DualSpaces
public import Papers.arxiv_2309_14958.RealSymmetric
public import Papers.arxiv_2309_14958.Hermitian

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Convex Polarity and Minkowski-Sum Duality on Symmetric and Hermitian Matrices

This module formalizes the one-sided convex-polarity dualities and Minkowski-sum inclusions of
Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with zero
diagonal* (`arXiv:2309.14958v1`), Section 5, stated on the canonical Frobenius Hilbert spaces
`Matrix.SymmFrobenius (Fin n)` ($\mathcal{S}_n$) and `Matrix.HermFrobenius (Fin n)`
($\mathcal{H}_n$):

- **One-sided polar dualities**: $\mathcal{B}_1^\circ = \mathcal{B}_\infty$ and
  $\mathcal{B}_{(1)}^\circ = \mathcal{B}_{(\infty)}$ in both $\mathcal{S}_n$ and $\mathcal{H}_n$.
- **Minkowski-sum polarity identities**:
  $(\mathcal{B}_1 \cap \mathcal{D}_n^\perp)^\circ = \mathcal{B}_\infty + \mathcal{D}_n$ in both
  $\mathcal{S}_n$ and $\mathcal{H}_n$.
- **Minkowski-sum inclusions**:
  $\mathcal{B}_{(\infty)} \subseteq \frac{n}{2} \mathcal{B}_\infty + \mathcal{D}_n$ in
  $\mathcal{S}_n$ and
  $\mathcal{B}_{(\infty)} \subseteq \cot(\frac{\pi}{2n}) \mathcal{B}_\infty + \mathcal{D}_n$
  in $\mathcal{H}_n$ ($n > 1$).

## Main declarations

- `oneSidedPolar_ballOneReal`, `oneSidedPolar_ballEntryL1Real`,
  `oneSidedPolar_ballOneHermitian`, `oneSidedPolar_ballEntryL1Hermitian`: one-sided polar
  identities for trace-norm and entrywise-$L^1$ unit balls.
- `oneSidedPolar_ballOne_inter_orth_real`,
  `ballEntryMaxReal_subset_smul_ballOpNormReal_add_diag`,
  `oneSidedPolar_ballOne_inter_orth_hermitian`,
  `ballEntryMaxHermitian_subset_smul_ballOpNormHermitian_add_diag`: convex-polarity Minkowski-sum
  identities and inclusions.

## Source correspondence

Source: Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with
zero diagonal*, `arXiv:2309.14958v1`. All declarations below
reside in `namespace Papers.arxiv_2309_14958`.

- Section 5 polarity dualities: `oneSidedPolar_ballOneReal`, `oneSidedPolar_ballEntryL1Real`,
  `oneSidedPolar_ballOneHermitian`, `oneSidedPolar_ballEntryL1Hermitian`.
- `\label{dualreal1}`, and `\label{dualreal2}` (Section 5):
  `oneSidedPolar_ballOne_inter_orth_real`, `ballEntryMaxReal_subset_smul_ballOpNormReal_add_diag`.
- `\label{dualc1}` and `\label{dualc2}` (Section 5): `oneSidedPolar_ballOne_inter_orth_hermitian`,
  `ballEntryMaxHermitian_subset_smul_ballOpNormHermitian_add_diag`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Filter Set InnerProductSpace Matrix
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### One-Sided Polar Dualities in $\mathcal{S}_n$ and $\mathcal{H}_n$ -/

section PolarDualities

private lemma sum_sum_ite_eq {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Fin n) (c : M) :
    (∑ a : Fin n, ∑ b : Fin n, if a = i ∧ b = j then c else 0) = c := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
  · intro hi'; exact absurd (Finset.mem_univ i) hi'

private lemma schattenNorm_one_rankOne_unit {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 (Fin n)) (hv : ‖v‖ = 1) (s : ℝ) (hs : |s| = 1) :
    schattenNorm 1 ((s : 𝕜) • vecMulVec v.ofLp (star v.ofLp)) = 1 := by
  let P : Matrix (Fin n) (Fin n) 𝕜 := vecMulVec v.ofLp (star v.ofLp)
  have hP_psd : P.PosSemidef := posSemidef_vecMulVec_self_star v.ofLp
  have hP_tr : P.trace = 1 := by
    have h1 : inner 𝕜 v v = (1 : 𝕜) := by
      rw [inner_self_eq_norm_sq_to_K, hv]; simp
    calc P.trace = ∑ i : Fin n, star (v.ofLp i) * v.ofLp i := by
          simp only [trace, diag_apply, P, vecMulVec_apply, Pi.star_apply, mul_comm]
      _ = inner 𝕜 v v := by
          simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def]
      _ = 1 := h1
  have hP_one : schattenNorm 1 P = 1 := by
    rw [schattenNorm_eq_re_trace_rpow, div_self one_ne_zero, Real.rpow_one,
      CFC.rpow_one (CFC.abs P), abs_of_posSemidef hP_psd, hP_tr, RCLike.one_re]
  rw [schattenNorm_smul zero_lt_one, RCLike.norm_ofReal, hs, one_mul, hP_one]

private lemma trace_vecMulVec_mul_of_eigenvector {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Y : Matrix (Fin n) (Fin n) 𝕜} (hY : Y.IsHermitian) (i : Fin n) :
    let v : EuclideanSpace 𝕜 (Fin n) := hY.eigenvectorBasis i
    (vecMulVec v.ofLp (star v.ofLp) * Y).trace = (hY.eigenvalues i : 𝕜) := by
  intro v
  have hv1 : star v.ofLp ⬝ᵥ v.ofLp = (1 : 𝕜) := by
    have h1 : inner 𝕜 v v = (1 : 𝕜) := by
      rw [inner_self_eq_norm_sq_to_K, hY.eigenvectorBasis.norm_eq_one i]; simp
    simpa only [PiLp.inner_apply, RCLike.inner_apply', Pi.star_apply, RCLike.star_def,
      dotProduct] using h1
  have hYv : Y *ᵥ v.ofLp = (hY.eigenvalues i : 𝕜) • v.ofLp := by
    simpa only [v, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hY.mulVec_eigenvectorBasis i
  calc (vecMulVec v.ofLp (star v.ofLp) * Y).trace
      = ∑ j : Fin n, star (v.ofLp j) * ∑ k : Fin n, v.ofLp k * Y j k := by
        simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = star v.ofLp ⬝ᵥ (Y *ᵥ v.ofLp) := by
        simp only [dotProduct, mulVec]
        exact Finset.sum_congr rfl fun j _ ↦ by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = (hY.eigenvalues i : 𝕜) := by
        rw [hYv, dotProduct_smul, smul_eq_mul, hv1, mul_one]

/-- In `Matrix.SymmFrobenius (Fin n)`, the one-sided polar of the trace-norm unit ball
$\mathcal{B}_1$ is the spectral-norm unit ball $\mathcal{B}_\infty$. -/
theorem oneSidedPolar_ballOneReal (n : ℕ) :
    oneSidedPolar (ballOneReal n) = ballOpNormReal n := by
  ext Y
  rw [mem_oneSidedPolar, mem_ballOpNormReal_iff]
  constructor
  · intro hy
    have hYh : Y.toMatrix.IsHermitian := Y.isHermitian_toMatrix
    have hev : ∀ i : Fin n, ‖hYh.eigenvalues i‖ ≤ 1 := fun i ↦ by
      let v : EuclideanSpace ℝ (Fin n) := hYh.eigenvectorBasis i
      let ev₀ : ℝ := hYh.eigenvalues i
      let s : ℝ := if 0 ≤ ev₀ then 1 else -1
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hs_mul : s * ev₀ = |ev₀| := by
        dsimp [s]; split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
      let X₁ : Matrix (Fin n) (Fin n) ℝ := s • vecMulVec v.ofLp (star v.ofLp)
      have hX₁_symm : X₁.IsSymm := by ext a b; simp [X₁, vecMulVec_apply, mul_comm]
      let X : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm X₁ hX₁_symm
      have hX_mem : X ∈ ballOneReal n := by
        rw [mem_ballOneReal_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        have h1 := schattenNorm_one_rankOne_unit v (hYh.eigenvectorBasis.norm_eq_one i) s hs_abs
        simpa only [X₁, RCLike.ofReal_real_eq_id, id_eq] using h1.le
      have hxy := hy X hX_mem
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hxy
      have htr : (X₁ * Y.toMatrix).trace = |ev₀| := by
        dsimp only [X₁]
        rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_vecMulVec_mul_of_eigenvector hYh i,
          RCLike.ofReal_real_eq_id, id_eq, hs_mul]
      rwa [Real.norm_eq_abs, ← htr]
    rw [hYh.l2_opNorm_eq_norm_eigenvalues]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hev
  · intro hY X hX
    rw [mem_ballOneReal_iff] at hX
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, ← X.conjTranspose_toMatrix]
    have hle := re_trace_conjTranspose_mul_le_schattenNorm_one_mul_opNorm (Y := Y.toMatrix)
      X.isHermitian_toMatrix
    rw [RCLike.re_to_real] at hle
    exact hle.trans
      ((mul_le_mul_of_nonneg_right hX (norm_nonneg Y.toMatrix)).trans (by simpa using hY))

private lemma single_add_single_apply {n : ℕ} {α : Type*} [AddCommMonoid α]
    (i j : Fin n) (x y : α) (a b : Fin n) :
    (Matrix.single i j x + Matrix.single j i y) a b =
      (if a = i ∧ b = j then x else 0) + (if a = j ∧ b = i then y else 0) := by
  simp only [Matrix.add_apply, Matrix.single_apply, eq_comm]

private lemma symmUnitAtom_mem_and_inner {n : ℕ} (i j : Fin n) (s : ℝ) (hs : |s| = 1)
    (Y : Matrix.SymmFrobenius (Fin n)) :
    ∃ X : Matrix.SymmFrobenius (Fin n),
      X ∈ ballEntryL1Real n ∧ inner ℝ X Y = s * Y.toMatrix i j := by
  have hYs : Y.toMatrix.IsSymm := Y.isSymm_toMatrix
  by_cases hij : i = j
  · subst hij
    let X₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.single i i s
    have hX₁_symm : X₁.IsSymm := by
      ext a b; simp only [X₁, transpose_apply, Matrix.single_apply]
      by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
    refine ⟨Matrix.SymmFrobenius.ofIsSymm X₁ hX₁_symm, ?_, ?_⟩
    · rw [mem_ballEntryL1Real_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      have hentry (a b : Fin n) : |X₁ a b| = if a = i ∧ b = i then 1 else 0 := by
        simp only [X₁, Matrix.single_apply]
        by_cases ha : i = a
        · subst ha
          by_cases hb : i = b
          · subst hb; simp [hs]
          · simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]
      simp_rw [hentry, sum_sum_ite_eq]; exact le_rfl
    · rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      have hentry (a b : Fin n) :
          X₁ a b * Y.toMatrix a b = if a = i ∧ b = i then s * Y.toMatrix i i else 0 := by
        simp only [X₁, Matrix.single_apply]
        by_cases ha : i = a
        · subst ha
          by_cases hb : i = b
          · subst hb; simp
          · simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]
      simp_rw [hentry, sum_sum_ite_eq]
  · let X₁ : Matrix (Fin n) (Fin n) ℝ := (s / 2) • (Matrix.single i j 1 + Matrix.single j i 1)
    have hX₁_symm : X₁.IsSymm := by
      ext a b
      simp only [X₁, transpose_apply, Matrix.smul_apply, smul_eq_mul, single_add_single_apply]
      congr 1; rw [add_comm]; congr 1 <;> simp [and_comm]
    refine ⟨Matrix.SymmFrobenius.ofIsSymm X₁ hX₁_symm, ?_, ?_⟩
    · rw [mem_ballEntryL1Real_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      have habs_half : |s / 2| = 1 / 2 := by rw [abs_div, hs, abs_of_pos two_pos]
      have hentry (a b : Fin n) :
          |X₁ a b| = (if a = i ∧ b = j then (1 / 2 : ℝ) else 0) +
            (if a = j ∧ b = i then (1 / 2 : ℝ) else 0) := by
        simp only [X₁, Matrix.smul_apply, smul_eq_mul, single_add_single_apply]
        by_cases h1 : a = i ∧ b = j
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hij, Ne.symm hij, habs_half]
        · by_cases h2 : a = j ∧ b = i
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hij, Ne.symm hij, habs_half]
          · simp [h1, h2]
      simp_rw [hentry, Finset.sum_add_distrib, sum_sum_ite_eq]; norm_num
    · rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      have hentry (a b : Fin n) :
          X₁ a b * Y.toMatrix a b = (if a = i ∧ b = j then (s / 2) * Y.toMatrix i j else 0) +
            (if a = j ∧ b = i then (s / 2) * Y.toMatrix j i else 0) := by
        simp only [X₁, Matrix.smul_apply, smul_eq_mul, single_add_single_apply]
        by_cases h1 : a = i ∧ b = j
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hij, Ne.symm hij]
        · by_cases h2 : a = j ∧ b = i
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hij, Ne.symm hij]
          · simp [h1, h2]
      simp_rw [hentry, Finset.sum_add_distrib, sum_sum_ite_eq, hYs.apply j i]; ring

/-- In `Matrix.SymmFrobenius (Fin n)`, the one-sided polar of the entrywise-$L^1$ unit ball
$\mathcal{B}_{(1)}$ is the entrywise-max unit ball $\mathcal{B}_{(\infty)}$. -/
theorem oneSidedPolar_ballEntryL1Real (n : ℕ) :
    oneSidedPolar (ballEntryL1Real n) = ballEntryMaxReal n := by
  ext Y
  rw [mem_oneSidedPolar, mem_ballEntryMaxReal_iff]
  constructor
  · intro hy i j
    obtain ⟨X₁, hX₁, hinner₁⟩ := symmUnitAtom_mem_and_inner i j 1 abs_one Y
    obtain ⟨X₂, hX₂, hinner₂⟩ := symmUnitAtom_mem_and_inner i j (-1) (by norm_num) Y
    have h1 := hy X₁ hX₁
    have h2 := hy X₂ hX₂
    rw [hinner₁, one_mul] at h1
    rw [hinner₂, neg_one_mul] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · intro hY X hX
    rw [mem_ballEntryL1Real_iff] at hX
    rw [Matrix.SymmFrobenius.inner_eq_sum]
    calc (∑ i : Fin n, ∑ j : Fin n, X.toMatrix i j * Y.toMatrix i j)
        ≤ ∑ i : Fin n, ∑ j : Fin n, |X.toMatrix i j| * |Y.toMatrix i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |X.toMatrix i j| * 1 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hY i j) (abs_nonneg _)
      _ ≤ 1 := by simpa only [mul_one] using hX

/-- In `Matrix.HermFrobenius (Fin n)`, the one-sided polar of the trace-norm unit ball
$\mathcal{B}_1$ is the spectral-norm unit ball $\mathcal{B}_\infty$. -/
theorem oneSidedPolar_ballOneHermitian (n : ℕ) :
    oneSidedPolar (ballOneHermitian n) = ballOpNormHermitian n := by
  ext Y
  rw [mem_oneSidedPolar, mem_ballOpNormHermitian_iff]
  constructor
  · intro hy
    have hYh : Y.toMatrix.IsHermitian := Y.isHermitian_toMatrix
    have hev : ∀ i : Fin n, ‖hYh.eigenvalues i‖ ≤ 1 := fun i ↦ by
      let v : EuclideanSpace ℂ (Fin n) := hYh.eigenvectorBasis i
      let ev₀ : ℝ := hYh.eigenvalues i
      let s : ℝ := if 0 ≤ ev₀ then 1 else -1
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hs_mul : s * ev₀ = |ev₀| := by
        dsimp [s]; split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
      let X₁ : Matrix (Fin n) (Fin n) ℂ := (s : ℂ) • vecMulVec v.ofLp (star v.ofLp)
      have hX₁_herm : X₁.IsHermitian := by
        ext a b; simp [X₁, conjTranspose_apply, vecMulVec_apply, mul_comm]
      let X : Matrix.HermFrobenius (Fin n) := Matrix.HermFrobenius.ofIsHermitian X₁ hX₁_herm
      have hX_mem : X ∈ ballOneHermitian n := by
        rw [mem_ballOneHermitian_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
        exact (schattenNorm_one_rankOne_unit v (hYh.eigenvectorBasis.norm_eq_one i) s hs_abs).le
      have hxy := hy X hX_mem
      rw [Matrix.HermFrobenius.inner_eq_re_trace_mul,
        Matrix.HermFrobenius.toMatrix_ofIsHermitian] at hxy
      have htr : (X₁ * Y.toMatrix).trace = ((|ev₀| : ℝ) : ℂ) := by
        dsimp only [X₁]
        rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_vecMulVec_mul_of_eigenvector hYh i]
        change (s : ℂ) * (ev₀ : ℂ) = ((|ev₀| : ℝ) : ℂ)
        rw [← Complex.ofReal_mul, hs_mul]
      rw [htr, Complex.ofReal_re] at hxy
      rwa [Real.norm_eq_abs]
    rw [hYh.l2_opNorm_eq_norm_eigenvalues]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hev
  · intro hY X hX
    rw [mem_ballOneHermitian_iff] at hX
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← X.conjTranspose_toMatrix]
    have hle := re_trace_conjTranspose_mul_le_schattenNorm_one_mul_opNorm (Y := Y.toMatrix)
      X.isHermitian_toMatrix
    exact hle.trans
      ((mul_le_mul_of_nonneg_right hX (norm_nonneg Y.toMatrix)).trans (by simpa using hY))

private lemma hermUnitAtom_mem_and_inner {n : ℕ} (i j : Fin n)
    (Y : Matrix.HermFrobenius (Fin n)) (hne : Y.toMatrix i j ≠ 0) :
    ∃ X : Matrix.HermFrobenius (Fin n),
      X ∈ ballEntryL1Hermitian n ∧ inner ℝ X Y = ‖Y.toMatrix i j‖ := by
  have hYh : Y.toMatrix.IsHermitian := Y.isHermitian_toMatrix
  have hnorm_pos : 0 < ‖Y.toMatrix i j‖ := norm_pos_iff.mpr hne
  let u : ℂ := Y.toMatrix i j / (‖Y.toMatrix i j‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_self hnorm_pos.ne']
  have hu_pair : starRingEnd ℂ u * Y.toMatrix i j = (‖Y.toMatrix i j‖ : ℂ) := by
    dsimp [u]
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
      sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
  by_cases hij : i = j
  · subst hij
    have hY_conj : starRingEnd ℂ (Y.toMatrix i i) = Y.toMatrix i i := by
      simpa [conjTranspose_apply] using congrFun (congrFun hYh.eq i) i
    have hu_conj : starRingEnd ℂ u = u := by
      dsimp [u]; rw [map_div₀, hY_conj, Complex.conj_ofReal]
    let X₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.single i i u
    have hX₁_herm : X₁.IsHermitian := by
      ext a b
      simp only [X₁, conjTranspose_apply, Matrix.single_apply, Complex.star_def]
      by_cases ha : i = a
      · subst ha
        by_cases hb : i = b
        · subst hb; simp [hu_conj]
        · simp [hb]
      · simp [ha]
    refine ⟨Matrix.HermFrobenius.ofIsHermitian X₁ hX₁_herm, ?_, ?_⟩
    · rw [mem_ballEntryL1Hermitian_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      have hentry (a b : Fin n) : ‖X₁ a b‖ = if a = i ∧ b = i then 1 else 0 := by
        simp only [X₁, Matrix.single_apply]
        by_cases ha : i = a
        · subst ha
          by_cases hb : i = b
          · subst hb; simp [hu_norm]
          · simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]
      simp_rw [hentry, sum_sum_ite_eq]; exact le_rfl
    · rw [Matrix.HermFrobenius.inner_eq_re_sum, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      have hentry (a b : Fin n) :
          (starRingEnd ℂ (X₁ a b) * Y.toMatrix a b).re =
            if a = i ∧ b = i then ‖Y.toMatrix i i‖ else 0 := by
        simp only [X₁, Matrix.single_apply]
        by_cases ha : i = a
        · subst ha
          by_cases hb : i = b
          · subst hb; simp [hu_pair]
          · simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]
      simp_rw [hentry, sum_sum_ite_eq]
  · let X₁ : Matrix (Fin n) (Fin n) ℂ :=
      (1 / 2 : ℝ) • (Matrix.single i j u + Matrix.single j i (starRingEnd ℂ u))
    have hX₁_herm : X₁.IsHermitian := by
      ext a b
      simp only [X₁, conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
        single_add_single_apply, Complex.star_def, map_mul, Complex.conj_ofReal, map_add]
      congr 1
      by_cases h1 : a = i ∧ b = j
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hij, Ne.symm hij]
      · by_cases h2 : a = j ∧ b = i
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hij, Ne.symm hij]
        · have h1' : ¬(b = j ∧ a = i) := fun h ↦ h1 ⟨h.2, h.1⟩
          have h2' : ¬(b = i ∧ a = j) := fun h ↦ h2 ⟨h.2, h.1⟩
          simp [h1, h2, h1', h2']
    have hYji : Y.toMatrix j i = starRingEnd ℂ (Y.toMatrix i j) :=
      (by simpa [conjTranspose_apply] using congrFun (congrFun hYh.eq j) i :
        starRingEnd ℂ (Y.toMatrix i j) = Y.toMatrix j i).symm
    have hu_pair' : (u * Y.toMatrix j i).re = ‖Y.toMatrix i j‖ := by
      rw [hYji, ← Complex.conj_re, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        hu_pair, Complex.ofReal_re]
    refine ⟨Matrix.HermFrobenius.ofIsHermitian X₁ hX₁_herm, ?_, ?_⟩
    · rw [mem_ballEntryL1Hermitian_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      have hentry (a b : Fin n) :
          ‖X₁ a b‖ = (if a = i ∧ b = j then (1 / 2 : ℝ) else 0) +
            (if a = j ∧ b = i then (1 / 2 : ℝ) else 0) := by
        simp only [X₁, Matrix.smul_apply, Complex.real_smul, single_add_single_apply]
        by_cases h1 : a = i ∧ b = j
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hij, Ne.symm hij, hu_norm]
        · by_cases h2 : a = j ∧ b = i
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hij, Ne.symm hij, hu_norm]
          · simp [h1, h2]
      simp_rw [hentry, Finset.sum_add_distrib, sum_sum_ite_eq]; norm_num
    · rw [Matrix.HermFrobenius.inner_eq_re_sum, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      have hentry (a b : Fin n) :
          (starRingEnd ℂ (X₁ a b) * Y.toMatrix a b).re =
            (if a = i ∧ b = j then (1 / 2 : ℝ) * ‖Y.toMatrix i j‖ else 0) +
              (if a = j ∧ b = i then (1 / 2 : ℝ) * ‖Y.toMatrix i j‖ else 0) := by
        simp only [X₁, Matrix.smul_apply, Complex.real_smul, single_add_single_apply,
          map_mul, Complex.conj_ofReal, map_add]
        by_cases h1 : a = i ∧ b = j
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [hij, Ne.symm hij, and_self, ↓reduceIte, add_zero, map_zero, mul_assoc,
            hu_pair, Complex.re_ofReal_mul, Complex.ofReal_re]
        · by_cases h2 : a = j ∧ b = i
          · rcases h2 with ⟨rfl, rfl⟩
            simp only [hij, Ne.symm hij, and_self, ↓reduceIte, zero_add, map_zero,
              RingHomCompTriple.comp_apply, RingHom.id_apply, mul_assoc, Complex.re_ofReal_mul,
              hu_pair']
          · simp [h1, h2]
      simp_rw [hentry, Finset.sum_add_distrib, sum_sum_ite_eq]; ring

/-- In `Matrix.HermFrobenius (Fin n)`, the one-sided polar of the entrywise-$L^1$ unit ball
$\mathcal{B}_{(1)}$ is the entrywise-max unit ball $\mathcal{B}_{(\infty)}$. -/
theorem oneSidedPolar_ballEntryL1Hermitian (n : ℕ) :
    oneSidedPolar (ballEntryL1Hermitian n) = ballEntryMaxHermitian n := by
  ext Y
  rw [mem_oneSidedPolar, mem_ballEntryMaxHermitian_iff]
  constructor
  · intro hy i j
    rcases eq_or_ne (Y.toMatrix i j) 0 with h0 | hne
    · simp [h0]
    · obtain ⟨X₁, hX₁, hinner₁⟩ := hermUnitAtom_mem_and_inner i j Y hne
      exact hinner₁ ▸ hy X₁ hX₁
  · intro hY X hX
    rw [mem_ballEntryL1Hermitian_iff] at hX
    rw [Matrix.HermFrobenius.inner_eq_re_sum]
    calc (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ (X.toMatrix i j) * Y.toMatrix i j).re)
        ≤ ∑ i : Fin n, ∑ j : Fin n, ‖X.toMatrix i j‖ * ‖Y.toMatrix i j‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖X.toMatrix i j‖ * 1 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hY i j) (norm_nonneg _)
      _ ≤ 1 := by simpa only [mul_one] using hX

private lemma zero_mem_ballOpNormReal (n : ℕ) :
    (0 : Matrix.SymmFrobenius (Fin n)) ∈ ballOpNormReal n := by
  simp

private lemma convex_ballOpNormReal (n : ℕ) : Convex ℝ (ballOpNormReal n) := by
  rw [← oneSidedPolar_ballOneReal]; exact convex_oneSidedPolar _

private lemma isCompact_ballOpNormReal (n : ℕ) : IsCompact (ballOpNormReal n) := by
  have hcl : IsClosed (ballOpNormReal n) := by
    rw [← oneSidedPolar_ballOneReal]; exact isClosed_oneSidedPolar _
  refine (isCompact_closedBall (0 : Matrix.SymmFrobenius (Fin n)) (n : ℝ)).of_isClosed_subset hcl
    fun A hA ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact symmFrobenius_norm_le_card_of_opNorm_le_one (mem_ballOpNormReal_iff.mp hA)

private lemma zero_mem_ballOpNormHermitian (n : ℕ) :
    (0 : Matrix.HermFrobenius (Fin n)) ∈ ballOpNormHermitian n := by
  simp

private lemma convex_ballOpNormHermitian (n : ℕ) : Convex ℝ (ballOpNormHermitian n) := by
  rw [← oneSidedPolar_ballOneHermitian]; exact convex_oneSidedPolar _

private lemma isCompact_ballOpNormHermitian (n : ℕ) : IsCompact (ballOpNormHermitian n) := by
  have hcl : IsClosed (ballOpNormHermitian n) := by
    rw [← oneSidedPolar_ballOneHermitian]; exact isClosed_oneSidedPolar _
  refine (isCompact_closedBall (0 : Matrix.HermFrobenius (Fin n)) (n : ℝ)).of_isClosed_subset hcl
    fun A hA ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact hermFrobenius_norm_le_card_of_opNorm_le_one (mem_ballOpNormHermitian_iff.mp hA)

end PolarDualities

/-! ### Convex-Polarity Minkowski-Sum Identities and Inclusions -/

section PolarInclusions

open scoped Pointwise

/-- In `Matrix.SymmFrobenius (Fin n)`, the one-sided polar of
$\mathcal{B}_1 \cap \mathcal{D}_n^\perp$ equals the Minkowski sum
$\mathcal{B}_\infty + \mathcal{D}_n$. -/
theorem oneSidedPolar_ballOne_inter_orth_real (n : ℕ) :
    oneSidedPolar
      (ballOneReal n ∩ ((realDiagSubspace n)ᗮ : Set (Matrix.SymmFrobenius (Fin n)))) =
        ballOpNormReal n + (realDiagSubspace n : Set (Matrix.SymmFrobenius (Fin n))) := by
  let W : Submodule ℝ (Matrix.SymmFrobenius (Fin n)) := (realDiagSubspace n)ᗮ
  rw [oneSidedPolar_inter_of_isClosed_of_convex
      (isClosed_ballOneReal n) (convex_ballOneReal n) (zero_mem_ballOneReal n)
      W.isClosed_of_finiteDimensional W.convex W.zero_mem,
    oneSidedPolar_ballOneReal, oneSidedPolar_submodule, Submodule.orthogonal_orthogonal,
    closure_convexHull_union_submodule (isCompact_ballOpNormReal n)
      (convex_ballOpNormReal n) (zero_mem_ballOpNormReal n) (realDiagSubspace n)]

/-- In `Matrix.SymmFrobenius (Fin n)`, the entrywise-max unit ball satisfies
$\mathcal{B}_{(\infty)} \subseteq \frac{n}{2} \mathcal{B}_\infty + \mathcal{D}_n$. -/
theorem ballEntryMaxReal_subset_smul_ballOpNormReal_add_diag (n : ℕ) :
    ballEntryMaxReal n ⊆
      ((n : ℝ) / 2) • ballOpNormReal n +
        (realDiagSubspace n : Set (Matrix.SymmFrobenius (Fin n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro A _
    have hA0 : A = 0 := Subsingleton.elim A 0
    subst hA0
    exact ⟨0, ⟨0, zero_mem_ballOpNormReal 0, smul_zero _⟩, 0, (realDiagSubspace 0).zero_mem,
      add_zero 0⟩
  · set c : ℝ := (n : ℝ) / 2
    let W : Submodule ℝ (Matrix.SymmFrobenius (Fin n)) := (realDiagSubspace n)ᗮ
    have hc : 0 < c := by dsimp [c]; positivity
    have hprimal :
        ballOneReal n ∩ (W : Set (Matrix.SymmFrobenius (Fin n))) ⊆ c • ballEntryL1Real n := by
      rintro A ⟨hA1, hAorth⟩
      rw [mem_ballOneReal_iff] at hA1
      have hdiag : A.toMatrix.diag = 0 := mem_orthogonal_realDiagSubspace_iff.mp hAorth
      have hbound := IsSymm.two_mul_sum_abs_le_mul_schattenNorm_one A.isSymm_toMatrix hdiag
      have hl1 : (∑ i : Fin n, ∑ j : Fin n, |A.toMatrix i j|) ≤ c := by
        dsimp [c]; nlinarith
      refine ⟨c⁻¹ • A, ?_, smul_inv_smul₀ hc.ne' A⟩
      rw [mem_ballEntryL1Real_iff]
      have hsum : (∑ i : Fin n, ∑ j : Fin n, |(c⁻¹ • A).toMatrix i j|) =
          c⁻¹ * ∑ i : Fin n, ∑ j : Fin n, |A.toMatrix i j| := by
        simp only [map_smul, Matrix.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (inv_pos.mpr hc).le, ← Finset.mul_sum]
      rw [hsum]
      exact (mul_le_mul_of_nonneg_left hl1 (inv_pos.mpr hc).le).trans_eq (inv_mul_cancel₀ hc.ne')
    have hpolar :
        c⁻¹ • ballEntryMaxReal n ⊆
          ballOpNormReal n + (realDiagSubspace n : Set (Matrix.SymmFrobenius (Fin n))) := by
      calc c⁻¹ • ballEntryMaxReal n
          = c⁻¹ • oneSidedPolar (ballEntryL1Real n) := by rw [oneSidedPolar_ballEntryL1Real]
        _ = oneSidedPolar (c • ballEntryL1Real n) :=
            (InnerProductSpace.oneSidedPolar_smul hc _).symm
        _ ⊆ oneSidedPolar (ballOneReal n ∩ (W : Set (Matrix.SymmFrobenius (Fin n)))) :=
            oneSidedPolar_antitone hprimal
        _ = ballOpNormReal n + (realDiagSubspace n : Set (Matrix.SymmFrobenius (Fin n))) :=
            oneSidedPolar_ballOne_inter_orth_real n
    intro B hB
    obtain ⟨C, hC, D, hD, hsum⟩ := hpolar (smul_mem_smul_set hB)
    change C + D = c⁻¹ • B at hsum
    refine ⟨c • C, smul_mem_smul_set hC, c • D, (realDiagSubspace n).smul_mem c hD, ?_⟩
    change c • C + c • D = B
    rw [← smul_add, hsum, smul_inv_smul₀ hc.ne']

/-- In `Matrix.HermFrobenius (Fin n)`, the one-sided polar of
$\mathcal{B}_1 \cap \mathcal{D}_n^\perp$ equals the Minkowski sum
$\mathcal{B}_\infty + \mathcal{D}_n$. -/
theorem oneSidedPolar_ballOne_inter_orth_hermitian (n : ℕ) :
    oneSidedPolar
      (ballOneHermitian n ∩ ((hermitianDiagSubspace n)ᗮ : Set (Matrix.HermFrobenius (Fin n)))) =
        ballOpNormHermitian n + (hermitianDiagSubspace n : Set (Matrix.HermFrobenius (Fin n))) := by
  let W : Submodule ℝ (Matrix.HermFrobenius (Fin n)) := (hermitianDiagSubspace n)ᗮ
  rw [oneSidedPolar_inter_of_isClosed_of_convex
      (isClosed_ballOneHermitian n) (convex_ballOneHermitian n) (zero_mem_ballOneHermitian n)
      W.isClosed_of_finiteDimensional W.convex W.zero_mem,
    oneSidedPolar_ballOneHermitian, oneSidedPolar_submodule, Submodule.orthogonal_orthogonal,
    closure_convexHull_union_submodule (isCompact_ballOpNormHermitian n)
      (convex_ballOpNormHermitian n) (zero_mem_ballOpNormHermitian n) (hermitianDiagSubspace n)]

/-- For $1 < n$ in `Matrix.HermFrobenius (Fin n)`, the entrywise-max unit ball satisfies
$\mathcal{B}_{(\infty)} \subseteq \cot(\frac{\pi}{2n}) \mathcal{B}_\infty + \mathcal{D}_n$. -/
theorem ballEntryMaxHermitian_subset_smul_ballOpNormHermitian_add_diag {n : ℕ} (hn : 1 < n) :
    ballEntryMaxHermitian n ⊆
      (Real.cot (Real.pi / (2 * (n : ℝ)))) • ballOpNormHermitian n +
        (hermitianDiagSubspace n : Set (Matrix.HermFrobenius (Fin n))) := by
  set θ : ℝ := Real.pi / (2 * (n : ℝ))
  set c : ℝ := Real.cot θ
  let W : Submodule ℝ (Matrix.HermFrobenius (Fin n)) := (hermitianDiagSubspace n)ᗮ
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have htan_pos : 0 < Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hc_eq : c = (Real.tan θ)⁻¹ := by
    dsimp [c]; rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]
  have hc : 0 < c := hc_eq ▸ inv_pos.mpr htan_pos
  have hprimal :
      ballOneHermitian n ∩ (W : Set (Matrix.HermFrobenius (Fin n))) ⊆
        c • ballEntryL1Hermitian n := by
    rintro A ⟨hA1, hAorth⟩
    rw [mem_ballOneHermitian_iff] at hA1
    have hdiag : A.toMatrix.diag = 0 := mem_orthogonal_hermitianDiagSubspace_iff.mp hAorth
    have hbound :=
      IsHermitian.tan_pi_div_two_mul_sum_norm_le_schattenNorm_one hn A.isHermitian_toMatrix hdiag
    have hl1 : (∑ i : Fin n, ∑ j : Fin n, ‖A.toMatrix i j‖) ≤ c := by
      have h1 : Real.tan θ * (∑ i : Fin n, ∑ j : Fin n, ‖A.toMatrix i j‖) ≤ 1 := hbound.trans hA1
      rw [hc_eq, inv_eq_one_div, le_div_iff₀' htan_pos]
      exact h1
    refine ⟨c⁻¹ • A, ?_, smul_inv_smul₀ hc.ne' A⟩
    rw [mem_ballEntryL1Hermitian_iff]
    have hsum : (∑ i : Fin n, ∑ j : Fin n, ‖(c⁻¹ • A).toMatrix i j‖) =
        c⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖A.toMatrix i j‖ := by
      simp only [map_smul, Matrix.smul_apply, Complex.real_smul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hc).le, ← Finset.mul_sum]
    rw [hsum]
    exact (mul_le_mul_of_nonneg_left hl1 (inv_pos.mpr hc).le).trans_eq (inv_mul_cancel₀ hc.ne')
  have hpolar :
      c⁻¹ • ballEntryMaxHermitian n ⊆
        ballOpNormHermitian n + (hermitianDiagSubspace n : Set (Matrix.HermFrobenius (Fin n))) := by
    calc c⁻¹ • ballEntryMaxHermitian n
        = c⁻¹ • oneSidedPolar (ballEntryL1Hermitian n) := by
          rw [oneSidedPolar_ballEntryL1Hermitian]
      _ = oneSidedPolar (c • ballEntryL1Hermitian n) :=
          (InnerProductSpace.oneSidedPolar_smul hc _).symm
      _ ⊆ oneSidedPolar (ballOneHermitian n ∩ (W : Set (Matrix.HermFrobenius (Fin n)))) :=
          oneSidedPolar_antitone hprimal
      _ = ballOpNormHermitian n +
            (hermitianDiagSubspace n : Set (Matrix.HermFrobenius (Fin n))) :=
          oneSidedPolar_ballOne_inter_orth_hermitian n
  intro B hB
  obtain ⟨C, hC, D, hD, hsum⟩ := hpolar (smul_mem_smul_set hB)
  change C + D = c⁻¹ • B at hsum
  refine ⟨c • C, smul_mem_smul_set hC, c • D, (hermitianDiagSubspace n).smul_mem c hD, ?_⟩
  change c • C + c • D = B
  rw [← smul_add, hsum, smul_inv_smul₀ hc.ne']

end PolarInclusions

end Papers.arxiv_2309_14958
