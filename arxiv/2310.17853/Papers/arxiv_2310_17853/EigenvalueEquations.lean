module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Rahman polynomials",
   arXiv:2310.17853 (arXiv:2310.17853v2), https://arxiv.org/abs/2310.17853, DOI:
   https://doi.org/10.1007/s11139-024-00966-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17853.DegreeOne
public import Papers.arxiv_2310_17853.ReversibleMarkov

/-!
# Rahman Polynomials: General Eigenvalues, Left Eigenvector Equations, and Eigenbasis Synthesis

Formalization of Sections 3.2 and 3.3 and full synthesis with Section 2 of Ryu Sasaki, *Rahman
polynomials*, `arXiv:2310.17853v2` (`main.tex`, lines 471--515 and
803--1024), under standard Lean axioms.

## Main declarations

- General eigenvalue determination:
  `rahmanKernel1_zero_right`, `rahmanKernel2_zero_right`, `sum_multinomWeight_mul_rahmanPolyVec`,
  `sum_rahmanKernel1_zero_mul_rahmanPolyVec`, `sum_rahmanKernel2_zero_mul_rahmanPolyVec`,
  `eigenvalue_eq_multSpectrum_of_isLeftEigenvector_type1`,
  `eigenvalue_eq_multSpectrum_of_isLeftEigenvector_type2`.
- Generating-function eigen-identities and left/right eigenvalue equations:
  `one_sub_sum_beta_add_sum_beta_mul_genLinearFactor`, `genLinearFactor_step_type1`,
  `genLinearFactor_step_type2`, `sum_rahmanKernel1_mul_rahmanGenFun`,
  `sum_rahmanKernel2_mul_rahmanGenFun`, `isLeftEigenvector_rahmanPolyVec_type1`,
  `isLeftEigenvector_rahmanPolyVec_type2`, `isRightEigenvector_rahmanPolyVec_type1`,
  `isRightEigenvector_rahmanPolyVec_type2`.
- Full orthogonality, eigenbasis synthesis, spectral bounds, stationary convergence, and
  intended-domain non-vacuity:
  `isDegreeOneOrthogonal_sysParam1`, `isDegreeOneOrthogonal_sysParam2`,
  `rahmanPolyVec_orthogonal_type1`, `rahmanPolyVec_orthogonal_type2`, `rahmanPolyVec_norm_sq_type1`,
  `rahmanPolyVec_norm_sq_type2`, `rahmanPolyVec_norm_sq_pos_type1`,
  `rahmanPolyVec_norm_sq_pos_type2`, `rahmanPolyBasis_type1`, `rahmanPolyBasis_type2`,
  `rightEigenbasis_type1`, `rightEigenbasis_type2`, `symmetrizedEigenbasis_type1`,
  `symmetrizedEigenbasis_type2`, `isRightEigenvector_rightEigenbasis_type1`,
  `isRightEigenvector_rightEigenbasis_type2`, `isRightEigenvector_symmetrizedEigenbasis_type1`,
  `isRightEigenvector_symmetrizedEigenbasis_type2`, `multSpectrum_bounds_type1`,
  `multSpectrum_bounds_type2`, `tendsto_markovChain_rahmanKernel1`,
  `tendsto_markovChain_rahmanKernel2`, `exists_nondegenerate_rahman_eigenbasis`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17853v2`):

- Section 3.2, Proposition `\label{prop:emformula}`, `\label{emformula}`
  (`main.tex:816-872`): `rahmanKernel1_zero_right`, `rahmanKernel2_zero_right`,
  `sum_multinomWeight_mul_rahmanPolyVec`, `sum_rahmanKernel1_zero_mul_rahmanPolyVec`,
  `sum_rahmanKernel2_zero_mul_rahmanPolyVec`,
  `eigenvalue_eq_multSpectrum_of_isLeftEigenvector_type1`,
  `eigenvalue_eq_multSpectrum_of_isLeftEigenvector_type2`.
- Section 3.3, Theorem `\label{theo:main}`, `\label{KnPmeig3}`
  (`main.tex:880-1023`): `one_sub_sum_beta_add_sum_beta_mul_genLinearFactor`,
  `genLinearFactor_step_type1`, `genLinearFactor_step_type2`,
  `sum_rahmanKernel1_mul_rahmanGenFun`, `sum_rahmanKernel2_mul_rahmanGenFun`,
  `isLeftEigenvector_rahmanPolyVec_type1`, `isLeftEigenvector_rahmanPolyVec_type2`,
  `isRightEigenvector_rahmanPolyVec_type1`, `isRightEigenvector_rahmanPolyVec_type2`.
- Synthesis with Theorem `\label{theo:pm}`, Theorem `\label{lefttheo}`, Proposition `\label{eig1}`
  (`main.tex:230-299`, `471-515`): `isDegreeOneOrthogonal_sysParam1`,
  `isDegreeOneOrthogonal_sysParam2`, `rahmanPolyVec_orthogonal_type1`,
  `rahmanPolyVec_orthogonal_type2`, `rahmanPolyBasis_type1`, `rahmanPolyBasis_type2`,
  `rightEigenbasis_type1`, `rightEigenbasis_type2`, `symmetrizedEigenbasis_type1`,
  `symmetrizedEigenbasis_type2`, `multSpectrum_bounds_type1`, `multSpectrum_bounds_type2`,
  `tendsto_markovChain_rahmanKernel1`, `tendsto_markovChain_rahmanKernel2`.

## Formalization notes

See `Papers/arxiv_2310_17853/README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_17853

open Finset Filter Matrix

/-! ### Section 3.2: Determination of the General Eigenvalues -/

private lemma prod_binomWeight_zero_eq_ite {n : ℕ} (z : Fin n → ℕ) (α : Fin n → ℝ) :
    (∏ i, binomWeight (z i) 0 (α i)) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst hz; simp [binomWeight_def]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
    obtain ⟨i, hi⟩ : ∃ i, 0 < z i := by
      by_contra! h; exact hz (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    exact Finset.prod_eq_zero (mem_univ i) (binomWeight_of_gt hi (α i))

/-- At the origin $\bm{y} = \bm{0}$, $K_n^{(1)}(\bm{x}, \bm{0}) = W_n(\bm{x}; N, \bm{\beta})$. -/
theorem rahmanKernel1_zero_right {n N : ℕ} (α β : Fin n → ℝ) (x : simplexLattice n N) :
    rahmanKernel1 N α β x ⟨0, zero_mem_simplexLattice n N⟩ = multinomWeight x.1 N β := by
  rw [rahmanKernel1_apply]
  refine (Finset.sum_eq_single 0 (fun z _ hz ↦ ?_)
    (fun h ↦ absurd (zero_mem_simplexLattice n N) h)).trans ?_
  · split_ifs
    · have hprod : (∏ i, binomWeight (z i) (0 : ℕ) (α i)) = 0 := by
        rw [prod_binomWeight_zero_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      change multinomWeight (x.1 - z) (N - ∑ i, z i) β *
        (∏ i, binomWeight (z i) (0 : ℕ) (α i)) = 0
      rw [hprod, mul_zero]
    · rfl
  · simp only [Pi.zero_apply, Nat.zero_le, implies_true, ↓reduceIte, Finset.sum_const_zero,
      tsub_zero]
    have hprod : (∏ i, binomWeight ((0 : Fin n → ℕ) i) (0 : ℕ) (α i)) = 1 := by
      rw [prod_binomWeight_zero_eq_ite]; simp
    change multinomWeight (x.1 - 0) N β * (∏ i, binomWeight ((0 : Fin n → ℕ) i) (0 : ℕ) (α i)) = _
    rw [hprod, mul_one, show (x.1 - 0 : Fin n → ℕ) = x.1 from funext fun _ ↦ Nat.sub_zero _]

/-- At the origin $\bm{y} = \bm{0}$, $K_n^{(2)}(\bm{x}, \bm{0}) = W_n(\bm{x}; N, \bm{\beta})$. -/
theorem rahmanKernel2_zero_right {n N : ℕ} (α β : Fin n → ℝ) (x : simplexLattice n N) :
    rahmanKernel2 N α β x ⟨0, zero_mem_simplexLattice n N⟩ = multinomWeight x.1 N β := by
  rw [rahmanKernel2_apply]
  refine (Finset.sum_eq_single 0 (fun z _ hz ↦ ?_)
    (fun h ↦ absurd (zero_mem_simplexLattice n N) h)).trans ?_
  · split_ifs
    · have hprod : (∏ i, binomWeight (z i) (0 : ℕ) (α i)) = 0 := by
        rw [prod_binomWeight_zero_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      change multinomWeight (x.1 - z) (N - ∑ i, (0 : ℕ)) β *
        (∏ i, binomWeight (z i) (0 : ℕ) (α i)) = 0
      rw [hprod, mul_zero]
    · rfl
  · simp only [Pi.zero_apply, Nat.zero_le, implies_true, ↓reduceIte, Finset.sum_const_zero,
      tsub_zero]
    have hprod : (∏ i, binomWeight ((0 : Fin n → ℕ) i) (0 : ℕ) (α i)) = 1 := by
      rw [prod_binomWeight_zero_eq_ite]; simp
    change multinomWeight (x.1 - 0) N β * (∏ i, binomWeight ((0 : Fin n → ℕ) i) (0 : ℕ) (α i)) = _
    rw [hprod, mul_one, show (x.1 - 0 : Fin n → ℕ) = x.1 from funext fun _ ↦ Nat.sub_zero _]

/-- Multinomial expectation of $P_{\bm{m}}(\cdot; \bm{u})$ evaluated via hypergeometric duality
and Mizukawa's generating function:
$\sum_{\bm{x} \in \mathcal{X}} W_n(\bm{x}; N, \bm{\beta}) P_{\bm{m}}(\bm{x}; \bm{u}) =
\prod_{i=1}^n (1 - \sum_{j=1}^n u_{ji} \beta_j)^{m_i}$. -/
theorem sum_multinomWeight_mul_rahmanPolyVec {n N : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    {β : Fin n → ℝ} (hβ : ∑ i, β i ≠ 1) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    ∑ x : simplexLattice n N, multinomWeight x.1 N β * rahmanPolyVec N u m x =
      ∏ i, (1 - ∑ j, u j i * β j) ^ m i := by
  set b₀ : ℝ := 1 - ∑ i, β i
  have hb₀ : b₀ ≠ 0 := sub_ne_zero.mpr hβ.symm
  let t : Fin n → ℝ := fun i ↦ β i / b₀
  have hterm : ∀ x : simplexLattice n N,
      multinomWeight x.1 N β * rahmanPolyVec N u m x =
        b₀ ^ N * ((simplexChoose N x.1 : ℝ) *
          rahmanHypergeom N uᵀ x.1 (fun j ↦ (m j : ℝ)) * ∏ i, t i ^ x.1 i) := fun x ↦ by
    have hxN : ∑ i, x.1 i ≤ N := mem_simplexLattice.mp x.2
    have hprod : (∏ i, β i ^ x.1 i) = b₀ ^ (∑ i, x.1 i) * ∏ i, t i ^ x.1 i := by
      simp_rw [show ∀ i, β i = b₀ * t i from fun i ↦ by simp only [t]; field_simp [hb₀],
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hpow : b₀ ^ (N - ∑ i, x.1 i) * b₀ ^ (∑ i, x.1 i) = b₀ ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hxN]
    rw [multinomWeight_def, rahmanPolyVec_apply]
    change _ * rahmanHypergeom N u m (fun i ↦ (x.1 i : ℝ)) = _
    rw [rahmanHypergeom_duality N u x.1 m, hprod]
    linear_combination
      (simplexChoose N x.1 : ℝ) * rahmanHypergeom N uᵀ x.1 (fun j ↦ (m j : ℝ)) *
        (∏ i, t i ^ x.1 i) * hpow
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum,
    Finset.sum_coe_sort (simplexLattice n N)
      (fun x ↦ (simplexChoose N x : ℝ) * rahmanHypergeom N uᵀ x (fun j ↦ (m j : ℝ)) *
        ∏ i, t i ^ x i),
    ← rahmanGenFun_eq_sum uᵀ (mem_simplexLattice.mp hm) t, rahmanGenFun_eq_mul_prod]
  have hS : 1 + ∑ j, t j = b₀⁻¹ := by
    simp_rw [t, ← Finset.sum_div]; field_simp [hb₀]
    linarith [show b₀ + ∑ j, β j = 1 from sub_add_cancel _ _]
  have hmN : ∑ i, m i ≤ N := mem_simplexLattice.mp hm
  have hpref : b₀ ^ N * (1 + ∑ j, t j) ^ (N - ∑ i, m i) = ∏ i, b₀ ^ m i := by
    rw [hS, inv_pow, show b₀ ^ N = b₀ ^ (∑ i, m i) * b₀ ^ (N - ∑ i, m i) by
      rw [← pow_add, Nat.add_sub_cancel' hmN], mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hb₀), mul_one, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, hpref, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mul_pow]; congr 1
  rw [genLinearFactor_def]
  have hsum : ∑ j, (1 - uᵀ i j) * t j = (∑ j, β j - ∑ j, u j i * β j) / b₀ := by
    simp_rw [t, show ∀ j, (1 - uᵀ i j) * (β j / b₀) = (β j - u j i * β j) / b₀ by
      intro j; rw [Matrix.transpose_apply]; ring, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [hsum]; field_simp [hb₀]
  linarith [show b₀ + ∑ j, β j = 1 from sub_add_cancel _ _]

/-- Expectation at $\bm{y} = \bm{0}$ gives $\prod_i \lambda_i^{m_i}$ for Type (1). -/
theorem sum_rahmanKernel1_zero_mul_rahmanPolyVec {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    ∑ x : simplexLattice n N,
      rahmanKernel1 N α β x ⟨0, zero_mem_simplexLattice n N⟩ *
        rahmanPolyVec N (sysParam1 α lam) m x = multSpectrum lam m := by
  have hβ : ∑ i, β i ≠ 1 := ((isValidRahmanParams_iff _ _).mp hparam).2.2.ne
  simp_rw [rahmanKernel1_zero_right]
  rw [sum_multinomWeight_mul_rahmanPolyVec (sysParam1 α lam) hβ hm, multSpectrum_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hr := sum_beta_mul_sysParam1 hparam hinj hlam i
  have hr' : (∑ j, sysParam1 α lam j i * β j) = 1 - lam i := by
    simpa [mul_comm] using hr
  rw [hr', sub_sub_cancel]

/-- Expectation at $\bm{y} = \bm{0}$ gives $\prod_i \lambda_i^{m_i}$ for Type (2). -/
theorem sum_rahmanKernel2_zero_mul_rahmanPolyVec {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    ∑ x : simplexLattice n N,
      rahmanKernel2 N α β x ⟨0, zero_mem_simplexLattice n N⟩ *
        rahmanPolyVec N (sysParam2 α lam) m x = multSpectrum lam m := by
  have hβ : ∑ i, β i ≠ 1 := ((isValidRahmanParams_iff _ _).mp hparam).2.2.ne
  simp_rw [rahmanKernel2_zero_right]
  rw [sum_multinomWeight_mul_rahmanPolyVec (sysParam2 α lam) hβ hm, multSpectrum_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hr := sum_beta_mul_sysParam2 hparam hinj hlam i
  have hr' : (∑ j, sysParam2 α lam j i * β j) = 1 - lam i := by
    simpa [mul_comm] using hr
  rw [hr', sub_sub_cancel]

/-- Determination of general eigenvalues (Type 1): if $P_{\bm{m}}(\cdot; u^{(1)})$ is a left
eigenvector of $K_n^{(1)}$ with eigenvalue $\kappa$, then $\kappa = \prod_{i=1}^n \lambda_i^{m_i}$.
-/
theorem eigenvalue_eq_multSpectrum_of_isLeftEigenvector_type1 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N)
    {κ : ℝ} (heig : IsLeftEigenvector (rahmanKernel1 N α β)
      (rahmanPolyVec N (sysParam1 α lam) m) κ) :
    κ = multSpectrum lam m := by
  have h0 := ((isLeftEigenvector_iff _ _ _).mp heig) ⟨0, zero_mem_simplexLattice n N⟩
  have hp0 : rahmanPolyVec N (sysParam1 α lam) m ⟨0, zero_mem_simplexLattice n N⟩ = 1 := by
    rw [rahmanPolyVec_apply, show (fun i ↦ ((0 : Fin n → ℕ) i : ℝ)) = 0 from by ext; simp,
      rahmanHypergeom_zero_right]
  rw [hp0, mul_one] at h0
  exact h0.symm.trans (sum_rahmanKernel1_zero_mul_rahmanPolyVec hparam hinj hlam hm)

/-- Determination of general eigenvalues (Type 2): if $P_{\bm{m}}(\cdot; u^{(2)})$ is a left
eigenvector of $K_n^{(2)}$ with eigenvalue $\kappa$, then $\kappa = \prod_{i=1}^n \lambda_i^{m_i}$.
-/
theorem eigenvalue_eq_multSpectrum_of_isLeftEigenvector_type2 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N)
    {κ : ℝ} (heig : IsLeftEigenvector (rahmanKernel2 N α β)
      (rahmanPolyVec N (sysParam2 α lam) m) κ) :
    κ = multSpectrum lam m := by
  have h0 := ((isLeftEigenvector_iff _ _ _).mp heig) ⟨0, zero_mem_simplexLattice n N⟩
  have hp0 : rahmanPolyVec N (sysParam2 α lam) m ⟨0, zero_mem_simplexLattice n N⟩ = 1 := by
    rw [rahmanPolyVec_apply, show (fun i ↦ ((0 : Fin n → ℕ) i : ℝ)) = 0 from by ext; simp,
      rahmanHypergeom_zero_right]
  rw [hp0, mul_one] at h0
  exact h0.symm.trans (sum_rahmanKernel2_zero_mul_rahmanPolyVec hparam hinj hlam hm)

/-! ### Section 3.3: Generating-Function Eigen-Identities and Left Eigenvalue Equations -/

/-- Generating-function linear combination identity:
$(1 - |\bm{\beta}|)(1 + |\bm{t}|) + \sum_{i=1}^n \beta_i T_i(\bm{t}) = 1 + |\bm{\lambda}\bm{t}|$
whenever $\sum_{i=1}^n \beta_i u_{ij} = 1 - \lambda_j$. -/
theorem one_sub_sum_beta_add_sum_beta_mul_genLinearFactor {n : ℕ}
    (β lam : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (hrule : ∀ j, ∑ i, β i * u i j = 1 - lam j) (t : Fin n → ℝ) :
    (1 - ∑ i, β i) * (1 + ∑ j, t j) + ∑ i, β i * genLinearFactor u i t =
      1 + ∑ j, lam j * t j := by
  have hsum : ∑ i, β i * genLinearFactor u i t =
      (∑ i, β i) * (1 + ∑ j, t j) - ∑ j, (1 - lam j) * t j := by
    have h1 : ∀ i, β i * genLinearFactor u i t =
        β i * (1 + ∑ j, t j) - ∑ j, (β i * u i j) * t j := fun i ↦ by
      rw [genLinearFactor_def]
      set St : ℝ := ∑ j, t j
      set Ui : ℝ := ∑ j, u i j * t j
      have hs : ∑ j, (1 - u i j) * t j = St - Ui := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : β i * Ui = ∑ j, (β i * u i j) * t j := by
        rw [mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs, ← h2]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hrule j]
  rw [hsum]
  have hlin : (∑ j, t j) - ∑ j, (1 - lam j) * t j = ∑ j, lam j * t j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hlin]

/-- Type (1) linear factor identity:
$(1 - \alpha_i)(1 + |\bm{\lambda}\bm{t}|) + \alpha_i T_i(\bm{t}) = T_i(\bm{\lambda}\bm{t})$. -/
theorem genLinearFactor_step_type1 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) (i : Fin n) (t : Fin n → ℝ) :
    (1 - α i) * (1 + ∑ j, lam j * t j) + α i * genLinearFactor (sysParam1 α lam) i t =
      genLinearFactor (sysParam1 α lam) i (fun j ↦ lam j * t j) := by
  rw [genLinearFactor_def, genLinearFactor_def]
  have hstep : ∀ j, ((1 - α i) * lam j + α i * (1 - sysParam1 α lam i j)) * t j =
      (1 - sysParam1 α lam i j) * (lam j * t j) := fun j ↦ by
    have hne : lam j - α i ≠ 0 := sub_ne_zero.mpr
      (charRoot_ne_alpha_type1 hparam hinj (((isCharRootSeq_iff _ _).mp hlam).2 j) i)
    rw [sysParam1_apply]; field_simp [hne]; ring
  calc (1 - α i) * (1 + ∑ j, lam j * t j) + α i * (1 + ∑ j, (1 - sysParam1 α lam i j) * t j)
      = 1 + ∑ j, ((1 - α i) * lam j + α i * (1 - sysParam1 α lam i j)) * t j := by
        rw [mul_add, mul_sum, mul_add, mul_sum]
        have h1 : (∑ j, (1 - α i) * (lam j * t j)) +
            (∑ j, α i * ((1 - sysParam1 α lam i j) * t j)) =
            ∑ j, ((1 - α i) * lam j + α i * (1 - sysParam1 α lam i j)) * t j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith [h1]
    _ = 1 + ∑ j, (1 - sysParam1 α lam i j) * (lam j * t j) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hstep j]

/-- Type (2) linear factor identity:
$(1 - \alpha_i)(1 + |\bm{t}|) + \alpha_i T_i(\bm{t}) = T_i(\bm{\lambda}\bm{t})$. -/
theorem genLinearFactor_step_type2 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) (i : Fin n) (t : Fin n → ℝ) :
    (1 - α i) * (1 + ∑ j, t j) + α i * genLinearFactor (sysParam2 α lam) i t =
      genLinearFactor (sysParam2 α lam) i (fun j ↦ lam j * t j) := by
  rw [genLinearFactor_def, genLinearFactor_def]
  have hstep : ∀ j, ((1 - α i) + α i * (1 - sysParam2 α lam i j)) * t j =
      (1 - sysParam2 α lam i j) * (lam j * t j) := fun j ↦ by
    have hne : lam j - α i ≠ 0 := sub_ne_zero.mpr
      (charRoot_ne_alpha_type2 hparam hinj (((isCharRootSeq_iff _ _).mp hlam).2 j) i)
    rw [sysParam2_apply]; field_simp [hne]; ring
  calc (1 - α i) * (1 + ∑ j, t j) + α i * (1 + ∑ j, (1 - sysParam2 α lam i j) * t j)
      = 1 + ∑ j, ((1 - α i) + α i * (1 - sysParam2 α lam i j)) * t j := by
        rw [mul_add, mul_sum, mul_add, mul_sum]
        have h1 : (∑ j, (1 - α i) * t j) +
            (∑ j, α i * ((1 - sysParam2 α lam i j) * t j)) =
            ∑ j, ((1 - α i) + α i * (1 - sysParam2 α lam i j)) * t j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith [h1]
    _ = 1 + ∑ j, (1 - sysParam2 α lam i j) * (lam j * t j) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hstep j]

private lemma sum_conv_genFun {n N : ℕ} (α β : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (y : simplexLattice n N) (t : Fin n → ℝ)
    (M : (Fin n → ℕ) → ℕ) (hM : ∀ z, (∀ i, z i ≤ y.1 i) → M z ≤ N - ∑ i, z i)
    (S_lam : ℝ)
    (hS : (1 - ∑ i, β i) * (1 + ∑ j, t j) + ∑ i, β i * genLinearFactor u i t = S_lam) :
    ∑ x : simplexLattice n N,
      (∑ z ∈ simplexLattice n N,
        if ∀ i, z i ≤ x.1 i then
          multinomWeight (x.1 - z) (M z) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
        else 0) * rahmanGenFun N u x.1 t =
      ∑ z ∈ Fintype.piFinset (fun i ↦ Finset.range (y.1 i + 1)),
        S_lam ^ (M z) * (1 + ∑ j, t j) ^ ((N - ∑ i, z i) - M z) *
          (∏ i, binomWeight (z i) (y.1 i) (α i) * genLinearFactor u i t ^ z i) := by
  let S := 1 + ∑ j, t j
  have hsub : ∀ z, (∀ i, z i ≤ y.1 i) →
      simplexLattice n (M z) ⊆ simplexLattice n (N - ∑ i, z i) := fun z hzy w hw ↦ by
    rw [mem_simplexLattice] at hw ⊢; exact le_trans hw (hM z hzy)
  have hzero : ∀ z : Fin n → ℕ, ¬ (∀ i, z i ≤ y.1 i) →
      ∏ i, binomWeight (z i) (y.1 i) (α i) = 0 := fun z h ↦ by
    push Not at h; obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (mem_univ i) (binomWeight_of_gt hi (α i))
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ z ∈ simplexLattice n N,
      (∑ x : simplexLattice n N,
        (if ∀ i, z i ≤ x.1 i then
          multinomWeight (x.1 - z) (M z) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
        else 0) * rahmanGenFun N u x.1 t) =
      if ∀ i, z i ≤ y.1 i then
        S_lam ^ (M z) * S ^ ((N - ∑ i, z i) - M z) *
          (∏ i, binomWeight (z i) (y.1 i) (α i) * genLinearFactor u i t ^ z i)
      else 0 := fun z hz ↦ by
    by_cases hzy : ∀ i, z i ≤ y.1 i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hzy h]
      rw [Finset.univ_eq_attach, Finset.sum_attach (simplexLattice n N)
        (fun x ↦ (if ∀ i, z i ≤ x i then
          multinomWeight (x - z) (M z) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
        else 0) * rahmanGenFun N u x t)]
      let emb : (Fin n → ℕ) ↪ (Fin n → ℕ) := ⟨fun w ↦ w + z, fun _ _ h ↦ funext fun i ↦ by
        have hi := congr_fun h i; simp only [Pi.add_apply] at hi; omega⟩
      have himg : (simplexLattice n (N - ∑ i, z i)).map emb ⊆ simplexLattice n N :=
        fun x hx ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx; rw [mem_simplexLattice] at hz hw ⊢
          change ∑ i, (w i + z i) ≤ N; rw [Finset.sum_add_distrib]; omega
      rw [← Finset.sum_subset himg fun x hx hnot ↦ by
        by_cases hzx : ∀ i, z i ≤ x i
        · exfalso; apply hnot; rw [Finset.mem_map]
          refine ⟨x - z, ?_, funext fun i ↦ Nat.sub_add_cancel (hzx i)⟩
          rw [mem_simplexLattice] at hx hz ⊢
          have : (∑ i, (x - z) i) + ∑ i, z i = ∑ i, x i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hzx i)
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzx, zero_mul],
        Finset.sum_map]
      have hshift : ∀ w ∈ simplexLattice n (N - ∑ i, z i),
          ((if ∀ i, z i ≤ emb w i then
            multinomWeight (emb w - z) (M z) β * ∏ i, binomWeight (z i) (y.1 i) (α i)
          else 0) * rahmanGenFun N u (emb w) t) =
          ((simplexChoose (M z) w : ℝ) * ((1 - ∑ i, β i) * S) ^ (M z - ∑ i, w i) *
            ∏ i, (β i * genLinearFactor u i t) ^ w i) *
            (S ^ ((N - ∑ i, z i) - M z) *
              ∏ i, binomWeight (z i) (y.1 i) (α i) * genLinearFactor u i t ^ z i) := by
        intro w hw
        have hle : ∀ i, z i ≤ emb w i := fun i ↦ Nat.le_add_left (z i) (w i)
        have hemb : emb w - z = w := funext fun i ↦ Nat.add_sub_cancel (w i) (z i)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hemb]
        by_cases hwM : ∑ i, w i ≤ M z
        · have hMz : M z ≤ N - ∑ i, z i := hM z hzy
          have hsum_add : ∑ i, (w i + z i) = (∑ i, w i) + ∑ i, z i := Finset.sum_add_distrib
          have hwN : ∑ i, (w i + z i) ≤ N := by
            have := mem_simplexLattice.mp hw; have := mem_simplexLattice.mp hz
            rw [hsum_add]; omega
          have hpowS : S ^ (N - ∑ i, (w i + z i)) =
              S ^ (M z - ∑ i, w i) * S ^ ((N - ∑ i, z i) - M z) := by
            have := mem_simplexLattice.mp hz
            rw [← pow_add]; congr 1; rw [hsum_add]; omega
          have hprodT : (∏ i, genLinearFactor u i t ^ (w i + z i)) =
              (∏ i, genLinearFactor u i t ^ w i) * ∏ i, genLinearFactor u i t ^ z i := by
            simp_rw [pow_add, Finset.prod_mul_distrib]
          rw [rahmanGenFun_eq_mul_prod, multinomWeight_def]
          change _ * (S ^ (N - ∑ i, (w i + z i)) * ∏ i, genLinearFactor u i t ^ (w i + z i)) = _
          rw [hpowS, hprodT, mul_pow]
          simp_rw [mul_pow, Finset.prod_mul_distrib]
          ring
        · push Not at hwM
          rw [multinomWeight_of_gt hwM, simplexChoose_of_gt hwM]
          simp
      rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul,
        ← Finset.sum_subset (hsub z hzy) fun w _ hnot ↦ by
          rw [mem_simplexLattice] at hnot; rw [simplexChoose_of_gt (by omega)]; simp,
        ← add_sum_pow_eq_sum_simplexLattice (M z) ((1 - ∑ i, β i) * S)
          (fun i ↦ β i * genLinearFactor u i t),
        show (1 - ∑ i, β i) * S + ∑ i, β i * genLinearFactor u i t = S_lam from hS,
        mul_assoc]
    · rw [hzero z hzy]; simp [hzy]
  rw [Finset.sum_congr rfl hinner]
  let B : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.range (y.1 i + 1)
  have hB : B ⊆ simplexLattice n N := fun z hz ↦ mem_simplexLattice.mpr <|
    (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Fintype.mem_piFinset.mp hz i))).trans (mem_simplexLattice.mp y.2)
  rw [← Finset.sum_subset hB fun z _ hzB ↦ by
    have hnot : ¬ ∀ i, z i ≤ y.1 i := fun hall ↦ hzB
      (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hall i)))
    simp [hnot]]
  refine Finset.sum_congr rfl fun z hzB ↦ ?_
  have hzy : ∀ i, z i ≤ y.1 i := fun i ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hzB i))
  simp only [S, hzy, implies_true, ↓reduceIte]

/-- Generating-function left eigenvalue identity (Type 1):
$\sum_{\bm{x} \in \mathcal{X}} K_n^{(1)}(\bm{x}, \bm{y}) G(\bm{x}; u^{(1)}, \bm{t}) =
G(\bm{y}; u^{(1)}, \bm{\lambda}\bm{t})$. -/
theorem sum_rahmanKernel1_mul_rahmanGenFun {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) (y : simplexLattice n N) (t : Fin n → ℝ) :
    ∑ x : simplexLattice n N,
      rahmanKernel1 N α β x y * rahmanGenFun N (sysParam1 α lam) x.1 t =
        rahmanGenFun N (sysParam1 α lam) y.1 (fun j ↦ lam j * t j) := by
  let u := sysParam1 α lam
  let S_lam := 1 + ∑ j, lam j * t j
  have hS : (1 - ∑ i, β i) * (1 + ∑ j, t j) + ∑ i, β i * genLinearFactor u i t = S_lam :=
    one_sub_sum_beta_add_sum_beta_mul_genLinearFactor β lam u
      (sum_beta_mul_sysParam1 hparam hinj hlam) t
  simp_rw [rahmanKernel1_apply]
  rw [sum_conv_genFun α β u y t (fun z ↦ N - ∑ i, z i) (fun _ _ ↦ le_rfl) S_lam hS]
  have hterm : ∀ z ∈ Fintype.piFinset (fun i ↦ Finset.range (y.1 i + 1)),
      S_lam ^ (N - ∑ i, z i) * (1 + ∑ j, t j) ^ ((N - ∑ i, z i) - (N - ∑ i, z i)) *
        (∏ i, binomWeight (z i) (y.1 i) (α i) * genLinearFactor u i t ^ z i) =
      S_lam ^ (N - ∑ i, y.1 i) * ∏ i, binomWeight (z i) (y.1 i) (α i) *
        ((genLinearFactor u i t) ^ z i * S_lam ^ (y.1 i - z i)) := fun z hz ↦ by
    have hzy : ∀ i, z i ≤ y.1 i := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hz i))
    have hyN : ∑ i, y.1 i ≤ N := mem_simplexLattice.mp y.2
    have hpow : S_lam ^ (N - ∑ i, z i) = S_lam ^ (N - ∑ i, y.1 i) * ∏ i, S_lam ^ (y.1 i - z i) := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1
      have hsub : (∑ i, (y.1 i - z i)) + ∑ i, z i = ∑ i, y.1 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hzy i)
      have hzle : ∑ i, z i ≤ ∑ i, y.1 i := Finset.sum_le_sum fun i _ ↦ hzy i
      omega
    rw [tsub_self, pow_zero, mul_one, hpow, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbox : ∑ z ∈ Fintype.piFinset (fun i ↦ Finset.range (y.1 i + 1)),
      (∏ i, binomWeight (z i) (y.1 i) (α i) *
        ((genLinearFactor u i t) ^ z i * S_lam ^ (y.1 i - z i))) =
      ∏ i, ((1 - α i) * S_lam + α i * genLinearFactor u i t) ^ y.1 i := by
    let f (i : Fin n) (k : ℕ) : ℝ :=
      binomWeight k (y.1 i) (α i) * ((genLinearFactor u i t) ^ k * S_lam ^ (y.1 i - k))
    rw [show (∑ z ∈ Fintype.piFinset (fun i ↦ Finset.range (y.1 i + 1)), ∏ i, f i (z i)) =
        ∏ i, ∑ k ∈ Finset.range (y.1 i + 1), f i k from
      (Finset.prod_univ_sum (fun i ↦ Finset.range (y.1 i + 1)) f).symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hb := add_pow (α i * genLinearFactor u i t) ((1 - α i) * S_lam) (y.1 i)
    rw [add_comm] at hb; rw [hb]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]; rw [binomWeight_def, mul_pow, mul_pow]; ring
  rw [hbox, rahmanGenFun_eq_mul_prod]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [genLinearFactor_step_type1 hparam hinj hlam i t]

/-- Generating-function left eigenvalue identity (Type 2):
$\sum_{\bm{x} \in \mathcal{X}} K_n^{(2)}(\bm{x}, \bm{y}) G(\bm{x}; u^{(2)}, \bm{t}) =
G(\bm{y}; u^{(2)}, \bm{\lambda}\bm{t})$. -/
theorem sum_rahmanKernel2_mul_rahmanGenFun {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) (y : simplexLattice n N) (t : Fin n → ℝ) :
    ∑ x : simplexLattice n N,
      rahmanKernel2 N α β x y * rahmanGenFun N (sysParam2 α lam) x.1 t =
        rahmanGenFun N (sysParam2 α lam) y.1 (fun j ↦ lam j * t j) := by
  let u := sysParam2 α lam
  let S := 1 + ∑ j, t j
  let S_lam := 1 + ∑ j, lam j * t j
  have hS : (1 - ∑ i, β i) * S + ∑ i, β i * genLinearFactor u i t = S_lam :=
    one_sub_sum_beta_add_sum_beta_mul_genLinearFactor β lam u
      (sum_beta_mul_sysParam2 hparam hinj hlam) t
  simp_rw [rahmanKernel2_apply]
  rw [sum_conv_genFun α β u y t (fun _ ↦ N - ∑ i, y.1 i)
    (fun z hzy ↦ by have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hzy i; omega) S_lam hS]
  have hterm : ∀ z ∈ Fintype.piFinset (fun i ↦ Finset.range (y.1 i + 1)),
      S_lam ^ (N - ∑ i, y.1 i) * S ^ ((N - ∑ i, z i) - (N - ∑ i, y.1 i)) *
        (∏ i, binomWeight (z i) (y.1 i) (α i) * genLinearFactor u i t ^ z i) =
      S_lam ^ (N - ∑ i, y.1 i) * ∏ i, binomWeight (z i) (y.1 i) (α i) *
        ((genLinearFactor u i t) ^ z i * S ^ (y.1 i - z i)) := fun z hz ↦ by
    have hzy : ∀ i, z i ≤ y.1 i := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hz i))
    have hyN : ∑ i, y.1 i ≤ N := mem_simplexLattice.mp y.2
    have hpow : S ^ ((N - ∑ i, z i) - (N - ∑ i, y.1 i)) = ∏ i, S ^ (y.1 i - z i) := by
      rw [Finset.prod_pow_eq_pow_sum]; congr 1
      have hsub : (∑ i, (y.1 i - z i)) + ∑ i, z i = ∑ i, y.1 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hzy i)
      have hzle : ∑ i, z i ≤ ∑ i, y.1 i := Finset.sum_le_sum fun i _ ↦ hzy i
      omega
    rw [hpow, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbox : ∑ z ∈ Fintype.piFinset (fun i ↦ Finset.range (y.1 i + 1)),
      (∏ i, binomWeight (z i) (y.1 i) (α i) *
        ((genLinearFactor u i t) ^ z i * S ^ (y.1 i - z i))) =
      ∏ i, ((1 - α i) * S + α i * genLinearFactor u i t) ^ y.1 i := by
    let f (i : Fin n) (k : ℕ) : ℝ :=
      binomWeight k (y.1 i) (α i) * ((genLinearFactor u i t) ^ k * S ^ (y.1 i - k))
    rw [show (∑ z ∈ Fintype.piFinset (fun i ↦ Finset.range (y.1 i + 1)), ∏ i, f i (z i)) =
        ∏ i, ∑ k ∈ Finset.range (y.1 i + 1), f i k from
      (Finset.prod_univ_sum (fun i ↦ Finset.range (y.1 i + 1)) f).symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hb := add_pow (α i * genLinearFactor u i t) ((1 - α i) * S) (y.1 i)
    rw [add_comm] at hb; rw [hb]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]; rw [binomWeight_def, mul_pow, mul_pow]; ring
  rw [hbox, rahmanGenFun_eq_mul_prod]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [genLinearFactor_step_type2 hparam hinj hlam i t]

private lemma leftEigenvector_of_genFun {n N : ℕ}
    (K : Matrix (simplexLattice n N) (simplexLattice n N) ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hgen : ∀ y : simplexLattice n N, ∀ t : Fin n → ℝ,
      ∑ x : simplexLattice n N, K x y * rahmanGenFun N u x.1 t =
        rahmanGenFun N u y.1 (fun j ↦ lam j * t j))
    {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    IsLeftEigenvector K (rahmanPolyVec N u m) (multSpectrum lam m) := by
  rw [isLeftEigenvector_iff]; intro y
  refine eq_of_sum_simplexChoose_mul_monomial_eq (n := n) (N := N)
    (a := fun m' ↦ ∑ x : simplexLattice n N, K x y * rahmanPolyVec N u m' x)
    (b := fun m' ↦ multSpectrum lam m' * rahmanPolyVec N u m' y) (fun t ↦ ?_) m hm
  have h := hgen y t
  have hlhs : (∑ x : simplexLattice n N, K x y * rahmanGenFun N u x.1 t) =
      ∑ m' ∈ simplexLattice n N,
        (simplexChoose N m' : ℝ) * (∑ x : simplexLattice n N, K x y * rahmanPolyVec N u m' x) *
          ∏ j, t j ^ m' j := by
    simp_rw [fun x : simplexLattice n N ↦ rahmanGenFun_eq_sum u (mem_simplexLattice.mp x.2) t,
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp_rw [show ∀ x : simplexLattice n N, K x y * ((simplexChoose N m' : ℝ) *
        rahmanHypergeom N u m' (fun i ↦ (x.1 i : ℝ)) * ∏ j, t j ^ m' j) =
      (simplexChoose N m' : ℝ) * (K x y * rahmanPolyVec N u m' x) * ∏ j, t j ^ m' j from
      fun _ ↦ by rw [rahmanPolyVec_apply]; ring]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hrhs : rahmanGenFun N u y.1 (fun j ↦ lam j * t j) =
      ∑ m' ∈ simplexLattice n N,
        (simplexChoose N m' : ℝ) * (multSpectrum lam m' * rahmanPolyVec N u m' y) *
          ∏ j, t j ^ m' j := by
    rw [rahmanGenFun_eq_sum u (mem_simplexLattice.mp y.2)]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib, rahmanPolyVec_apply, multSpectrum_def]; ring
  rw [← hlhs, ← hrhs]; exact h

/-- Left eigenvector equation (Type 1): for all $\bm{m} \in \mathcal{X}$,
$P_{\bm{m}}(\cdot; u^{(1)})$ is a left eigenvector of $K_n^{(1)}$ with multiplicative
eigenvalue $\prod_{i=1}^n \lambda_i^{m_i}$. -/
theorem isLeftEigenvector_rahmanPolyVec_type1 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    IsLeftEigenvector (rahmanKernel1 N α β)
      (rahmanPolyVec N (sysParam1 α lam) m) (multSpectrum lam m) :=
  leftEigenvector_of_genFun (rahmanKernel1 N α β) (sysParam1 α lam) lam
    (sum_rahmanKernel1_mul_rahmanGenFun hparam hinj hlam) hm

/-- Left eigenvector equation (Type 2): for all $\bm{m} \in \mathcal{X}$,
$P_{\bm{m}}(\cdot; u^{(2)})$ is a left eigenvector of $K_n^{(2)}$ with multiplicative
eigenvalue $\prod_{i=1}^n \lambda_i^{m_i}$. -/
theorem isLeftEigenvector_rahmanPolyVec_type2 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    IsLeftEigenvector (rahmanKernel2 N α β)
      (rahmanPolyVec N (sysParam2 α lam) m) (multSpectrum lam m) :=
  leftEigenvector_of_genFun (rahmanKernel2 N α β) (sysParam2 α lam) lam
    (sum_rahmanKernel2_mul_rahmanGenFun hparam hinj hlam) hm

/-- Right eigenvector equation (Type 1): for all $\bm{m} \in \mathcal{X}$,
$P_{\bm{m}}(\cdot; u^{(1)}) W_n(\cdot; N, \bm{\eta}^{(1)})$ is a right eigenvector
of $K_n^{(1)}$ with eigenvalue $\prod_{i=1}^n \lambda_i^{m_i}$. -/
theorem isRightEigenvector_rahmanPolyVec_type1 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    IsRightEigenvector (rahmanKernel1 N α β)
      (fun y ↦ rahmanPolyVec N (sysParam1 α lam) m y * simplexMultinomDist N (revEta1 α β) y)
      (multSpectrum lam m) :=
  isRightEigenvector_mul_pi_of_left (isReversible_rahmanKernel1 N hparam)
    (isLeftEigenvector_rahmanPolyVec_type1 hparam hinj hlam hm)

/-- Right eigenvector equation (Type 2): for all $\bm{m} \in \mathcal{X}$,
$P_{\bm{m}}(\cdot; u^{(2)}) W_n(\cdot; N, \bm{\eta}^{(2)})$ is a right eigenvector
of $K_n^{(2)}$ with eigenvalue $\prod_{i=1}^n \lambda_i^{m_i}$. -/
theorem isRightEigenvector_rahmanPolyVec_type2 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    IsRightEigenvector (rahmanKernel2 N α β)
      (fun y ↦ rahmanPolyVec N (sysParam2 α lam) m y * simplexMultinomDist N (revEta2 α β) y)
      (multSpectrum lam m) :=
  isRightEigenvector_mul_pi_of_left (isReversible_rahmanKernel2 N hparam)
    (isLeftEigenvector_rahmanPolyVec_type2 hparam hinj hlam hm)

/-! ### Full Synthesis: Orthogonality, Complete Eigenbases, Spectrum Bounds, and Convergence -/

/-- Type (1) system parameters satisfy the degree-one orthogonality conditions with respect to
`revEta1 α β`. -/
theorem isDegreeOneOrthogonal_sysParam1 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) :
    IsDegreeOneOrthogonal (revEta1 α β) (sysParam1 α lam) :=
  (isDegreeOneOrthogonal_iff _ _).mpr
    ⟨sum_revEta1_mul_sysParam1 hparam hinj hlam,
     fun _ _ hjk ↦ sum_revEta1_mul_sysParam1_mul hparam hinj hlam hjk⟩

/-- Type (2) system parameters satisfy the degree-one orthogonality conditions with respect to
`revEta2 α β`. -/
theorem isDegreeOneOrthogonal_sysParam2 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) :
    IsDegreeOneOrthogonal (revEta2 α β) (sysParam2 α lam) :=
  (isDegreeOneOrthogonal_iff _ _).mpr
    ⟨sum_revEta2_mul_sysParam2 hparam hinj hlam,
     fun _ _ hjk ↦ sum_revEta2_mul_sysParam2_mul hparam hinj hlam hjk⟩

/-- Full orthogonality (Type 1) of all Rahman polynomials with respect to
`simplexMultinomDist N (revEta1 α β)`. -/
theorem rahmanPolyVec_orthogonal_type1 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) {m m' : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) (hm' : m' ∈ simplexLattice n N) (hne : m ≠ m') :
    ∑ x : simplexLattice n N, simplexMultinomDist N (revEta1 α β) x *
      rahmanPolyVec N (sysParam1 α lam) m x * rahmanPolyVec N (sysParam1 α lam) m' x = 0 :=
  rahmanPolyVec_orthogonal (isDegreeOneOrthogonal_sysParam1 hparam hinj hlam) hm hm' hne

/-- Full orthogonality (Type 2) of all Rahman polynomials with respect to
`simplexMultinomDist N (revEta2 α β)`. -/
theorem rahmanPolyVec_orthogonal_type2 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) {m m' : Fin n → ℕ}
    (hm : m ∈ simplexLattice n N) (hm' : m' ∈ simplexLattice n N) (hne : m ≠ m') :
    ∑ x : simplexLattice n N, simplexMultinomDist N (revEta2 α β) x *
      rahmanPolyVec N (sysParam2 α lam) m x * rahmanPolyVec N (sysParam2 α lam) m' x = 0 :=
  rahmanPolyVec_orthogonal (isDegreeOneOrthogonal_sysParam2 hparam hinj hlam) hm hm' hne

/-- Explicit squared-norm formula for Type (1) Rahman polynomials on `simplexLattice n N`. -/
theorem rahmanPolyVec_norm_sq_type1 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    ∑ x : simplexLattice n N, simplexMultinomDist N (revEta1 α β) x *
      (rahmanPolyVec N (sysParam1 α lam) m x) ^ 2 =
      (simplexChoose N m : ℝ)⁻¹ *
        ∏ j, ((∑ i, revEta1 α β i * sysParam1 α lam i j ^ 2) - 1) ^ m j :=
  rahmanPolyVec_norm_sq (isDegreeOneOrthogonal_sysParam1 hparam hinj hlam) hm

/-- Explicit squared-norm formula for Type (2) Rahman polynomials on `simplexLattice n N`. -/
theorem rahmanPolyVec_norm_sq_type2 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    ∑ x : simplexLattice n N, simplexMultinomDist N (revEta2 α β) x *
      (rahmanPolyVec N (sysParam2 α lam) m x) ^ 2 =
      (simplexChoose N m : ℝ)⁻¹ *
        ∏ j, ((∑ i, revEta2 α β i * sysParam2 α lam i j ^ 2) - 1) ^ m j :=
  rahmanPolyVec_norm_sq (isDegreeOneOrthogonal_sysParam2 hparam hinj hlam) hm

/-- Positive squared norm of every Type (1) Rahman polynomial on `simplexLattice n N`. -/
theorem rahmanPolyVec_norm_sq_pos_type1 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    0 < ∑ x : simplexLattice n N, simplexMultinomDist N (revEta1 α β) x *
      (rahmanPolyVec N (sysParam1 α lam) m x) ^ 2 := by
  have hη := (isValidRahmanParams_iff _ _).mp (isValidRahmanParams_revEta1 hparam)
  exact rahmanPolyVec_norm_sq_pos (fun i ↦ (hη.2.1 i).1) hη.2.2
    (isDegreeOneOrthogonal_sysParam1 hparam hinj hlam) hm

/-- Positive squared norm of every Type (2) Rahman polynomial on `simplexLattice n N`. -/
theorem rahmanPolyVec_norm_sq_pos_type2 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) {m : Fin n → ℕ} (hm : m ∈ simplexLattice n N) :
    0 < ∑ x : simplexLattice n N, simplexMultinomDist N (revEta2 α β) x *
      (rahmanPolyVec N (sysParam2 α lam) m x) ^ 2 := by
  have hη := (isValidRahmanParams_iff _ _).mp (isValidRahmanParams_revEta2 hparam)
  exact rahmanPolyVec_norm_sq_pos (fun i ↦ (hη.2.1 i).1) hη.2.2
    (isDegreeOneOrthogonal_sysParam2 hparam hinj hlam) hm

/-- Complete orthogonal left eigenbasis of `rahmanKernel1 N α β` formed by the Type (1) Rahman
polynomials. -/
def rahmanPolyBasis_type1 {n : ℕ} (N : ℕ) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) :
    Module.Basis (simplexLattice n N) ℝ (simplexLattice n N → ℝ) :=
  let hη := (isValidRahmanParams_iff _ _).mp (isValidRahmanParams_revEta1 hparam)
  rahmanPolyBasis (fun i ↦ (hη.2.1 i).1) hη.2.2
    (isDegreeOneOrthogonal_sysParam1 hparam hinj hlam)

/-- Complete orthogonal left eigenbasis of `rahmanKernel2 N α β` formed by the Type (2) Rahman
polynomials. -/
def rahmanPolyBasis_type2 {n : ℕ} (N : ℕ) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) :
    Module.Basis (simplexLattice n N) ℝ (simplexLattice n N → ℝ) :=
  let hη := (isValidRahmanParams_iff _ _).mp (isValidRahmanParams_revEta2 hparam)
  rahmanPolyBasis (fun i ↦ (hη.2.1 i).1) hη.2.2
    (isDegreeOneOrthogonal_sysParam2 hparam hinj hlam)

/-- Complete right eigenbasis of $K_n^{(1)}$ induced by the Type (1) Rahman polynomials. -/
def rightEigenbasis_type1 {n : ℕ} (N : ℕ) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) :
    Module.Basis (simplexLattice n N) ℝ (simplexLattice n N → ℝ) :=
  rightEigenbasis (rahmanPolyBasis_type1 N hparam hinj hlam)
    ((isPosProbDist_iff _).mp (isPosProbDist_simplexMultinomDist_revEta1 N hparam)).1

/-- Complete right eigenbasis of $K_n^{(2)}$ induced by the Type (2) Rahman polynomials. -/
def rightEigenbasis_type2 {n : ℕ} (N : ℕ) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) :
    Module.Basis (simplexLattice n N) ℝ (simplexLattice n N → ℝ) :=
  rightEigenbasis (rahmanPolyBasis_type2 N hparam hinj hlam)
    ((isPosProbDist_iff _).mp (isPosProbDist_simplexMultinomDist_revEta2 N hparam)).1

/-- Complete orthonormalizable eigenbasis of the symmetrized Type (1) matrix
$\mathcal{T}_n^{(1)}$. -/
def symmetrizedEigenbasis_type1 {n : ℕ} (N : ℕ) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) :
    Module.Basis (simplexLattice n N) ℝ (simplexLattice n N → ℝ) :=
  symmetrizedEigenbasis (rahmanPolyBasis_type1 N hparam hinj hlam)
    ((isPosProbDist_iff _).mp (isPosProbDist_simplexMultinomDist_revEta1 N hparam)).1

/-- Complete orthonormalizable eigenbasis of the symmetrized Type (2) matrix
$\mathcal{T}_n^{(2)}$. -/
def symmetrizedEigenbasis_type2 {n : ℕ} (N : ℕ) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) :
    Module.Basis (simplexLattice n N) ℝ (simplexLattice n N → ℝ) :=
  symmetrizedEigenbasis (rahmanPolyBasis_type2 N hparam hinj hlam)
    ((isPosProbDist_iff _).mp (isPosProbDist_simplexMultinomDist_revEta2 N hparam)).1

/-- Every basis vector of `rightEigenbasis_type1` is a right eigenvector of $K_n^{(1)}$ with
eigenvalue `multSpectrum lam m.1`. -/
theorem isRightEigenvector_rightEigenbasis_type1 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) (m : simplexLattice n N) :
    IsRightEigenvector (rahmanKernel1 N α β)
      (rightEigenbasis_type1 N hparam hinj hlam m) (multSpectrum lam m.1) := by
  dsimp only [rightEigenbasis_type1]
  refine isRightEigenvector_rightEigenbasis
    (κ := fun m' : simplexLattice n N ↦ multSpectrum lam m'.1) _
    (isReversible_rahmanKernel1 N hparam) (rahmanPolyBasis_type1 N hparam hinj hlam)
    (fun m' ↦ ?_) m
  rw [rahmanPolyBasis_type1, coe_rahmanPolyBasis]
  exact isLeftEigenvector_rahmanPolyVec_type1 hparam hinj hlam m'.2

/-- Every basis vector of `rightEigenbasis_type2` is a right eigenvector of $K_n^{(2)}$ with
eigenvalue `multSpectrum lam m.1`. -/
theorem isRightEigenvector_rightEigenbasis_type2 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) (m : simplexLattice n N) :
    IsRightEigenvector (rahmanKernel2 N α β)
      (rightEigenbasis_type2 N hparam hinj hlam m) (multSpectrum lam m.1) := by
  dsimp only [rightEigenbasis_type2]
  refine isRightEigenvector_rightEigenbasis
    (κ := fun m' : simplexLattice n N ↦ multSpectrum lam m'.1) _
    (isReversible_rahmanKernel2 N hparam) (rahmanPolyBasis_type2 N hparam hinj hlam)
    (fun m' ↦ ?_) m
  rw [rahmanPolyBasis_type2, coe_rahmanPolyBasis]
  exact isLeftEigenvector_rahmanPolyVec_type2 hparam hinj hlam m'.2

/-- Every basis vector of `symmetrizedEigenbasis_type1` is an eigenvector of $\mathcal{T}_n^{(1)}$
with eigenvalue `multSpectrum lam m.1`. -/
theorem isRightEigenvector_symmetrizedEigenbasis_type1 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) (m : simplexLattice n N) :
    IsRightEigenvector
      (symmetrizedMatrix (rahmanKernel1 N α β) (simplexMultinomDist N (revEta1 α β)))
      (symmetrizedEigenbasis_type1 N hparam hinj hlam m) (multSpectrum lam m.1) := by
  dsimp only [symmetrizedEigenbasis_type1]
  refine isRightEigenvector_symmetrizedEigenbasis
    (κ := fun m' : simplexLattice n N ↦ multSpectrum lam m'.1) _
    (isReversible_rahmanKernel1 N hparam) (rahmanPolyBasis_type1 N hparam hinj hlam)
    (fun m' ↦ ?_) m
  rw [rahmanPolyBasis_type1, coe_rahmanPolyBasis]
  exact isLeftEigenvector_rahmanPolyVec_type1 hparam hinj hlam m'.2

/-- Every basis vector of `symmetrizedEigenbasis_type2` is an eigenvector of $\mathcal{T}_n^{(2)}$
with eigenvalue `multSpectrum lam m.1`. -/
theorem isRightEigenvector_symmetrizedEigenbasis_type2 {n N : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) (m : simplexLattice n N) :
    IsRightEigenvector
      (symmetrizedMatrix (rahmanKernel2 N α β) (simplexMultinomDist N (revEta2 α β)))
      (symmetrizedEigenbasis_type2 N hparam hinj hlam m) (multSpectrum lam m.1) := by
  dsimp only [symmetrizedEigenbasis_type2]
  refine isRightEigenvector_symmetrizedEigenbasis
    (κ := fun m' : simplexLattice n N ↦ multSpectrum lam m'.1) _
    (isReversible_rahmanKernel2 N hparam) (rahmanPolyBasis_type2 N hparam hinj hlam)
    (fun m' ↦ ?_) m
  rw [rahmanPolyBasis_type2, coe_rahmanPolyBasis]
  exact isLeftEigenvector_rahmanPolyVec_type2 hparam hinj hlam m'.2

/-- Spectral bounds for Type (1) multiplicative eigenvalues: $0 < \mathcal{E}(\bm{m}) \le 1$, with
$\mathcal{E}(\bm{m}) < 1$ whenever $\bm{m} \ne \bm{0}$. -/
theorem multSpectrum_bounds_type1 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) (m : Fin n → ℕ) :
    0 < multSpectrum lam m ∧ multSpectrum lam m ≤ 1 ∧ (m ≠ 0 → multSpectrum lam m < 1) := by
  have hb : ∀ i, 0 < lam i ∧ lam i < 1 := fun i ↦
    charRoot_bounds_type1 hparam hinj (((isCharRootSeq_iff _ _).mp hlam).2 i)
  rw [multSpectrum_def]
  refine ⟨Finset.prod_pos fun i _ ↦ pow_pos (hb i).1 (m i),
    Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hb i).1.le _)
      fun i _ ↦ pow_le_one₀ (hb i).1.le (hb i).2.le,
    fun hm ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, m i₀ ≠ 0 := by
    by_contra! h; exact hm (funext h)
  rw [← Finset.mul_prod_erase _ _ (mem_univ i₀)]
  have hlt : lam i₀ ^ m i₀ < 1 := pow_lt_one₀ (hb i₀).1.le (hb i₀).2 hi₀
  have hle : ∏ i ∈ univ.erase i₀, lam i ^ m i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hb i).1.le _)
      fun i _ ↦ pow_le_one₀ (hb i).1.le (hb i).2.le
  have h0 : 0 ≤ lam i₀ ^ m i₀ := pow_nonneg (hb i₀).1.le _
  nlinarith

/-- Spectral bounds for Type (2) multiplicative eigenvalues: $-1 < \mathcal{E}(\bm{m}) \le 1$, with
$|\mathcal{E}(\bm{m})| < 1$ whenever $\bm{m} \ne \bm{0}$. -/
theorem multSpectrum_bounds_type2 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) (m : Fin n → ℕ) :
    -1 < multSpectrum lam m ∧ multSpectrum lam m ≤ 1 ∧ (m ≠ 0 → |multSpectrum lam m| < 1) := by
  have hb : ∀ i, -1 < lam i ∧ lam i < 1 := fun i ↦
    charRoot_bounds_type2 hparam hinj (((isCharRootSeq_iff _ _).mp hlam).2 i)
  have habs : ∀ i, |lam i| < 1 := fun i ↦ abs_lt.mpr (hb i)
  have hle : |multSpectrum lam m| ≤ 1 := by
    rw [multSpectrum_def, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _)
      fun i _ ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (habs i).le
  have hlt_of_ne : m ≠ 0 → |multSpectrum lam m| < 1 := fun hm ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, m i₀ ≠ 0 := by
      by_contra! h; exact hm (funext h)
    rw [multSpectrum_def, Finset.abs_prod, ← Finset.mul_prod_erase _ _ (mem_univ i₀)]
    simp_rw [abs_pow]
    have hlt1 : |lam i₀| ^ m i₀ < 1 := pow_lt_one₀ (abs_nonneg _) (habs i₀) hi₀
    have hle1 : ∏ i ∈ univ.erase i₀, |lam i| ^ m i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (abs_nonneg _) _)
        fun i _ ↦ pow_le_one₀ (abs_nonneg _) (habs i).le
    have h0 : 0 ≤ |lam i₀| ^ m i₀ := pow_nonneg (abs_nonneg _) _
    nlinarith
  refine ⟨?_, (abs_le.mp hle).2, hlt_of_ne⟩
  by_cases hm0 : m = 0
  · subst hm0; rw [multSpectrum_zero]; norm_num
  · exact (abs_lt.mp (hlt_of_ne hm0)).1

/-- Stationary convergence of the Type (1) Rahman Markov chain to `simplexMultinomDist N
(revEta1 α β)`. -/
theorem tendsto_markovChain_rahmanKernel1 {n N : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) {p₀ : simplexLattice n N → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (x : simplexLattice n N) :
    Tendsto (fun ℓ ↦ markovChain (rahmanKernel1 N α β) p₀ ℓ x) atTop
      (nhds (simplexMultinomDist N (revEta1 α β) x)) :=
  tendsto_markovChain_stationary_of_positiveMarkov (isPositiveMarkovMatrix_rahmanKernel1 N hparam)
    (isPosProbDist_simplexMultinomDist_revEta1 N hparam)
    (isReversible_rahmanKernel1 N hparam) hp₀ x

/-- Stationary convergence of the Type (2) Rahman Markov chain to `simplexMultinomDist N
(revEta2 α β)` (via two-step primitivity). -/
theorem tendsto_markovChain_rahmanKernel2 {n N : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) {p₀ : simplexLattice n N → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) (x : simplexLattice n N) :
    Tendsto (fun ℓ ↦ markovChain (rahmanKernel2 N α β) p₀ ℓ x) atTop
      (nhds (simplexMultinomDist N (revEta2 α β) x)) :=
  tendsto_markovChain_stationary (mem_colStochastic_rahmanKernel2 N hparam)
    (isPrimitive_rahmanKernel2 N hparam) (isPosProbDist_simplexMultinomDist_revEta2 N hparam)
    (isReversible_rahmanKernel2 N hparam) hp₀ x

/-- Joint non-vacuity witness on a non-degenerate $n = 2, N = 2$ domain: valid distinct
parameters $\bm{\alpha} = (1/4, 3/4)$ and $\bm{\beta} = (1/4, 1/4)$ admit pairwise distinct
characteristic root sequences $\bm{\lambda}^{(1)}, \bm{\lambda}^{(2)}$ making all Type (1) and
Type (2) main theorems, orthogonality, completeness, and positivity/primitivity hold
simultaneously. -/
theorem exists_nondegenerate_rahman_eigenbasis :
    let α : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let β : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    IsValidRahmanParams α β ∧ Function.Injective α ∧
      IsPositiveMarkovMatrix (rahmanKernel1 2 α β) ∧
      (rahmanKernel2 2 α β).IsPrimitive ∧
      (∃ lam₁ : Fin 2 → ℝ, IsCharRootSeq (charMatrix1 α β) lam₁ ∧
        (∀ m ∈ simplexLattice 2 2,
          IsLeftEigenvector (rahmanKernel1 2 α β)
            (rahmanPolyVec 2 (sysParam1 α lam₁) m) (multSpectrum lam₁ m)) ∧
        IsDegreeOneOrthogonal (revEta1 α β) (sysParam1 α lam₁)) ∧
      (∃ lam₂ : Fin 2 → ℝ, IsCharRootSeq (charMatrix2 α β) lam₂ ∧
        (∀ m ∈ simplexLattice 2 2,
          IsLeftEigenvector (rahmanKernel2 2 α β)
            (rahmanPolyVec 2 (sysParam2 α lam₂) m) (multSpectrum lam₂ m)) ∧
        IsDegreeOneOrthogonal (revEta2 α β) (sysParam2 α lam₂)) := by
  dsimp only
  have hparam : IsValidRahmanParams (![(1 : ℝ) / 4, 3 / 4]) (![(1 : ℝ) / 4, 1 / 4]) := by
    rw [isValidRahmanParams_iff, Fin.forall_fin_two, Fin.forall_fin_two, Fin.sum_univ_two]
    norm_num
  have hinj : Function.Injective (![(1 : ℝ) / 4, 3 / 4]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij
  obtain ⟨lam₁, hlam₁⟩ := exists_isCharRootSeq_charMatrix1 hparam hinj
  obtain ⟨lam₂, hlam₂⟩ := exists_isCharRootSeq_charMatrix2 hparam hinj
  exact ⟨hparam, hinj, isPositiveMarkovMatrix_rahmanKernel1 2 hparam,
    isPrimitive_rahmanKernel2 2 hparam,
    ⟨lam₁, hlam₁, fun _ hm ↦ isLeftEigenvector_rahmanPolyVec_type1 hparam hinj hlam₁ hm,
      isDegreeOneOrthogonal_sysParam1 hparam hinj hlam₁⟩,
    ⟨lam₂, hlam₂, fun _ hm ↦ isLeftEigenvector_rahmanPolyVec_type2 hparam hinj hlam₂ hm,
      isDegreeOneOrthogonal_sysParam2 hparam hinj hlam₂⟩⟩

end Papers.arxiv_2310_17853
