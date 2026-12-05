module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04251.SVDConditioning

/-!
# Effectively Well-Conditioned Systems and Basic `randsvd` Conditioning Bounds

Formalization of `exa:well-conditioned` and the algebraic and universal `exa:random` bounds from
Section 2.2 of Xiangmin Jiao, *Optimal Solutions of Well-Posed Linear Systems via Low-Precision
Right-Preconditioned GMRES with Forward and Backward Stabilization* (`arXiv:2303.04251v1`), built
on `Papers.«arxiv-2303.04251».SVDConditioning` under standard Lean axioms:

1. **Effectively well-conditioned systems** (`exa:well-conditioned`): when a fraction `C₂ > 0` of
   the norm-squared energy of `b` lies on singular modes with `σ_i / σ_{n-1} ≤ C₁` (`C₁ ≥ 1`),
   `linearIntrinsicCondRhs A b ≤ C₁ / √C₂` and
   `(√C₂ / C₁) * A.l2CondNumber ≤ linearIntrinsicCondMatVec A (A⁻¹ b)`.
2. **`randsvd` singular value profile and uniform RHS** (`exa:random`): definition and basic API
   for `randsvdSigma n α r i = 10 ^ (-α * (i / (n - 1)) ^ r)` and the uniform singular-mode RHS
   `randsvdUniformB U`, together with `‖A‖ = 1`, `‖A⁻¹‖ = 10 ^ α`, and `A.l2CondNumber = 10 ^ α`.
3. **Exact and universal `randsvd` bounds**: exact expression `randsvd_condRhs_eq`, universal
   `√n` bound `randsvd_condRhs_le_sqrt`, repaired geometric-sum evaluation
   `randsvd_geom_sum_r_one`, and closed-form `r = 1` formula `randsvd_condRhs_r_one_eq`.

## Main declarations

- `Papers.«arxiv-2303.04251».exa_well_conditioned`
- `Papers.«arxiv-2303.04251».randsvdSigma`,
  `Papers.«arxiv-2303.04251».randsvdSigma_def`,
  `Papers.«arxiv-2303.04251».randsvdSigma_apply`,
  `Papers.«arxiv-2303.04251».randsvdSigma_pos`,
  `Papers.«arxiv-2303.04251».randsvdSigma_zero`,
  `Papers.«arxiv-2303.04251».randsvdSigma_last`,
  `Papers.«arxiv-2303.04251».antitone_randsvdSigma`,
  `Papers.«arxiv-2303.04251».isMatrixSVD_diagonal_randsvdSigma`,
  `Papers.«arxiv-2303.04251».randsvd_l2CondNumber`
- `Papers.«arxiv-2303.04251».randsvdUniformB`,
  `Papers.«arxiv-2303.04251».randsvdUniformB_def`,
  `Papers.«arxiv-2303.04251».norm_randsvdUniformB`
- `Papers.«arxiv-2303.04251».randsvd_condRhs_eq`,
  `Papers.«arxiv-2303.04251».randsvd_condRhs_le_sqrt`,
  `Papers.«arxiv-2303.04251».randsvd_geom_sum_r_one`,
  `Papers.«arxiv-2303.04251».randsvd_condRhs_r_one_eq`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - `\label{exa:well-conditioned}` (lines 626–637): `exa_well_conditioned`.
  - `\label{exa:random}` (lines 646–673): `randsvdSigma`, `randsvdUniformB`,
    `randsvd_l2CondNumber`, `randsvd_condRhs_eq`, `randsvd_condRhs_le_sqrt`,
    `randsvd_geom_sum_r_one`, `randsvd_condRhs_r_one_eq`.

## Formalization notes

- `\label{exa:random}` (`fbsmr.tex` line 655): the geometric-sum formula prints the denominator
  `1 - 10^{2α / (n - 1)}` with a positive exponent instead of `1 - 10^{-2α / (n - 1)}`;
  `randsvd_geom_sum_r_one` and `randsvd_condRhs_r_one_eq` formalize the repaired identity.
-/

public section

namespace Papers.arxiv_2303_04251

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

private lemma toEuclideanLin_mul_inv_self {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 n) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A *ᵥ (A⁻¹ *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

/-! ### Section 2.2 Examples: Effectively Well-Conditioned and `randsvd` -/

section ExamplesWellConditionedAndRandsvd

/-- Effectively well-conditioned linear systems (`exa:well-conditioned`): if a substantial portion
`C₂ > 0` of the energy of `b` lies in singular modes with `σ_i / σ_{n-1} ≤ C₁` (`C₁ ≥ 1`), then
`κ_{δb}(A, b) ≤ C₁ / √C₂` and `κ_{δx}(A, A⁻¹ b) ≥ (√C₂ / C₁) * κ(A)`. -/
theorem exa_well_conditioned {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {U V : unitaryGroup (Fin n) 𝕜}
    {σ : Fin n → ℝ} (hSVD : IsMatrixSVD A U V σ) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) {c : Fin n → 𝕜} (hc : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec U i)
    {C₁ C₂ : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 0 < C₂)
    (hcomp : C₂ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
        σ i / σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ C₁), ‖c i‖ ^ 2) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    C₂ / C₁ ^ 2 ≤ ∑ i : Fin n, ‖c i * ((σ last : 𝕜) / (σ i : 𝕜))‖ ^ 2 ∧
      linearIntrinsicCondRhs A b ≤ C₁ / Real.sqrt C₂ ∧
      (Real.sqrt C₂ / C₁) * A.l2CondNumber ≤
        linearIntrinsicCondMatVec A (A⁻¹.toEuclideanLin b) := by
  intro last
  have hC₁_pos : 0 < C₁ := by linarith
  have hpos := isMatrixSVD_pos hA hSVD
  let F : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ σ i / σ last ≤ C₁)
  have hsum_lb : C₂ / C₁ ^ 2 ≤ ∑ i : Fin n, ‖c i * ((σ last : 𝕜) / (σ i : 𝕜))‖ ^ 2 := by
    have h1 : C₂ / C₁ ^ 2 ≤ ∑ i ∈ F, ‖c i‖ ^ 2 / C₁ ^ 2 := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hcomp (sq_nonneg C₁)
    have h2 : ∑ i ∈ F, ‖c i‖ ^ 2 / C₁ ^ 2 ≤
        ∑ i ∈ F, ‖c i * ((σ last : 𝕜) / (σ i : 𝕜))‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiF : σ i / σ last ≤ C₁ := (Finset.mem_filter.mp hi).2
      have hrat : 1 / C₁ ≤ σ last / σ i := by
        rw [div_le_div_iff₀ hC₁_pos (hpos i), one_mul]
        exact (div_le_iff₀ (hpos last)).mp hiF |>.trans_eq (mul_comm _ _)
      have hsq : (1 / C₁) ^ 2 ≤ (σ last / σ i) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrat 2
      have hnorm : ‖c i * ((σ last : 𝕜) / (σ i : 𝕜))‖ ^ 2 =
          ‖c i‖ ^ 2 * (σ last / σ i) ^ 2 := by
        rw [norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos (hpos last),
          abs_of_pos (hpos i), mul_pow]
      rw [one_div, inv_pow] at hsq
      rw [hnorm, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have h3 : ∑ i ∈ F, ‖c i * ((σ last : 𝕜) / (σ i : 𝕜))‖ ^ 2 ≤
        ∑ i : Fin n, ‖c i * ((σ last : 𝕜) / (σ i : 𝕜))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    exact h1.trans (h2.trans h3)
  have hκb_eq := (thm_condition_number_instance hA hSVD hb hc).2
  have hsqrt_lb : Real.sqrt C₂ / C₁ ≤
      Real.sqrt (∑ i : Fin n, ‖c i * ((σ last : 𝕜) / (σ i : 𝕜))‖ ^ 2) := by
    have heq : Real.sqrt C₂ / C₁ = Real.sqrt (C₂ / C₁ ^ 2) := by
      rw [Real.sqrt_div hC₂.le, Real.sqrt_sq hC₁_pos.le]
    rw [heq]
    exact Real.sqrt_le_sqrt hsum_lb
  have hκb_ub : linearIntrinsicCondRhs A b ≤ C₁ / Real.sqrt C₂ := by
    rw [hκb_eq]
    have hdiv_pos : 0 < Real.sqrt C₂ / C₁ := div_pos (Real.sqrt_pos.mpr hC₂) hC₁_pos
    have hinv := one_div_le_one_div_of_le hdiv_pos hsqrt_lb
    simpa [one_div_div] using hinv
  have hκx_lb : (Real.sqrt C₂ / C₁) * A.l2CondNumber ≤
      linearIntrinsicCondMatVec A (A⁻¹.toEuclideanLin b) := by
    have hcons := thm_conservation_condition_number hA hb
    have hκx_nn : 0 ≤ linearIntrinsicCondMatVec A (A⁻¹.toEuclideanLin b) := by
      have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
        intro h0
        apply hb
        rw [← toEuclideanLin_mul_inv_self hA b, h0, map_zero]
      rw [linearIntrinsicCondMatVec_eq hA hAb]
      positivity
    have hmul := mul_le_mul_of_nonneg_right hκb_ub hκx_nn
    rw [hcons] at hmul
    have hpos_div : 0 < C₁ / Real.sqrt C₂ := div_pos hC₁_pos (Real.sqrt_pos.mpr hC₂)
    calc (Real.sqrt C₂ / C₁) * A.l2CondNumber
        = (C₁ / Real.sqrt C₂)⁻¹ * A.l2CondNumber := by rw [inv_div]
      _ ≤ linearIntrinsicCondMatVec A (A⁻¹.toEuclideanLin b) := by
          rw [inv_mul_le_iff₀ hpos_div]
          exact hmul
  exact ⟨hsum_lb, hκb_ub, hκx_lb⟩

/-- Singular value profile of a `randsvd`-type matrix (`exa:random`):
$\sigma_i = 10^{-\alpha (i / (n - 1))^r}$ for $0 \le i < n$. -/
noncomputable def randsvdSigma (n : ℕ) (α r : ℝ) (i : Fin n) : ℝ :=
  (10 : ℝ) ^ (-α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)

theorem randsvdSigma_def (n : ℕ) (α r : ℝ) (i : Fin n) :
    randsvdSigma n α r i = (10 : ℝ) ^ (-α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r) := by rfl

@[simp, grind =] theorem randsvdSigma_apply (n : ℕ) (α r : ℝ) (i : Fin n) :
    randsvdSigma n α r i = (10 : ℝ) ^ (-α * ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r) := by rfl

/-- Positivity of `randsvdSigma`. -/
theorem randsvdSigma_pos (n : ℕ) (α r : ℝ) (i : Fin n) : 0 < randsvdSigma n α r i := by
  rw [randsvdSigma_apply]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- At index `0`, `randsvdSigma n α r 0 = 1` whenever `r > 0` (`n ≥ 1`). -/
theorem randsvdSigma_zero {n : ℕ} [NeZero n] (α : ℝ) {r : ℝ} (hr : 0 < r) :
    randsvdSigma n α r 0 = 1 := by
  rw [randsvdSigma_apply]
  simp [Real.zero_rpow hr.ne']

/-- At the last index `n - 1`, `randsvdSigma n α r ⟨n - 1, _⟩ = 10 ^ (-α)` for `n ≥ 2`. -/
theorem randsvdSigma_last {n : ℕ} (hn : 2 ≤ n) (α r : ℝ) :
    randsvdSigma n α r ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = (10 : ℝ) ^ (-α) := by
  rw [randsvdSigma_apply]
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnum : ((n - 1 : ℕ) : ℝ) / ((n : ℝ) - 1) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_self hden]
  rw [hnum, Real.one_rpow, mul_one]

/-- Monotone decreasing property (`Antitone`) of `randsvdSigma n α r` for `0 ≤ α` and `0 < r`. -/
theorem antitone_randsvdSigma {n : ℕ} (hn : 2 ≤ n) {α r : ℝ} (hα : 0 ≤ α) (hr : 0 < r) :
    Antitone (randsvdSigma n α r) := by
  intro i j hij
  rw [randsvdSigma_apply, randsvdSigma_apply]
  have hden_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hi0 : 0 ≤ (i.1 : ℝ) / ((n : ℝ) - 1) := by positivity
  have hij' : (i.1 : ℝ) / ((n : ℝ) - 1) ≤ (j.1 : ℝ) / ((n : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hden_pos.le
  have hrpow : ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r ≤ ((j.1 : ℝ) / ((n : ℝ) - 1)) ^ r :=
    Real.rpow_le_rpow hi0 hij' hr.le
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- The diagonal matrix with entries `randsvdSigma n α r` satisfies `IsMatrixSVD ... 1 1`. -/
theorem isMatrixSVD_diagonal_randsvdSigma {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {α r : ℝ} (hα : 0 ≤ α) (hr : 0 < r) :
    IsMatrixSVD (diagonal fun i : Fin n ↦ (randsvdSigma n α r i : 𝕜)) 1 1
      (randsvdSigma n α r) := by
  rw [isMatrixSVD_iff]
  refine ⟨fun i ↦ (randsvdSigma_pos n α r i).le, antitone_randsvdSigma hn hα hr, ?_⟩
  simp

/-- Any matrix `A` with singular value profile `randsvdSigma n α r` (`n ≥ 2`, `0 ≤ α`, `0 < r`)
is nonsingular and satisfies `‖A‖ = 1`, `‖A⁻¹‖ = 10 ^ α`, and `A.l2CondNumber = 10 ^ α`. -/
theorem randsvd_l2CondNumber {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {U V : unitaryGroup (Fin n) 𝕜} {α r : ℝ} (hα : 0 ≤ α)
    (hr : 0 < r) (hSVD : IsMatrixSVD A U V (randsvdSigma n α r)) :
    IsUnit A ∧ ‖A‖ = 1 ∧ ‖A⁻¹‖ = (10 : ℝ) ^ α ∧ A.l2CondNumber = (10 : ℝ) ^ α := by
  have : NeZero n := ⟨by omega⟩
  have hfac := (isMatrixSVD_iff.mp hSVD).2.2
  have hunit : IsUnit A := by
    have hD : IsUnit (diagonal fun i : Fin n ↦ (randsvdSigma n α r i : 𝕜)) := by
      refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
      rw [Matrix.det_diagonal]
      refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      exact RCLike.ofReal_ne_zero.mpr (randsvdSigma_pos n α r i).ne'
    have hU : IsUnit (U : Matrix (Fin n) (Fin n) 𝕜) :=
      ⟨⟨U, (star U : unitaryGroup (Fin n) 𝕜), Unitary.mul_star_self_of_mem U.2,
        Unitary.star_mul_self_of_mem U.2⟩, rfl⟩
    have hV : IsUnit ((V : Matrix (Fin n) (Fin n) 𝕜)ᴴ) :=
      ⟨⟨(V : Matrix (Fin n) (Fin n) 𝕜)ᴴ, V, Unitary.star_mul_self_of_mem V.2,
        Unitary.mul_star_self_of_mem V.2⟩, rfl⟩
    rw [hfac]
    exact (hU.mul hD).mul hV
  have hs0 := randsvdSigma_zero α hr (n := n)
  have hnormA : ‖A‖ = 1 := by
    have hVstar : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ = ((star V : unitaryGroup (Fin n) 𝕜) :
        Matrix (Fin n) (Fin n) 𝕜) := rfl
    rw [hfac, hVstar, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      rw [RCLike.norm_ofReal, abs_of_pos (randsvdSigma_pos n α r i), ← hs0]
      exact antitone_randsvdSigma hn hα hr (Fin.zero_le i)
    · calc (1 : ℝ) = ‖(randsvdSigma n α r 0 : 𝕜)‖ := by
            rw [hs0, RCLike.ofReal_one, norm_one]
        _ ≤ ‖fun i : Fin n ↦ (randsvdSigma n α r i : 𝕜)‖ :=
            norm_le_pi_norm (fun i : Fin n ↦ (randsvdSigma n α r i : 𝕜)) (0 : Fin n)
  obtain ⟨-, h1, -⟩ := isMatrixSVD_norms_and_l2CondNumber hunit hSVD
  have hsl := randsvdSigma_last hn α r
  have hnormInv : ‖A⁻¹‖ = (10 : ℝ) ^ α := by
    rw [h1, hsl, ← Real.rpow_neg (by norm_num), neg_neg]
  have hcond : A.l2CondNumber = (10 : ℝ) ^ α := by
    rw [Matrix.l2CondNumber_def, hnormA, hnormInv, one_mul]
  exact ⟨hunit, hnormA, hnormInv, hcond⟩

/-- Unit uniform-amplitude vector $\frac{1}{\sqrt{n}} \sum_{i=0}^{n-1} u_i$ in the left
singular basis of a unitary matrix `U`. -/
noncomputable def randsvdUniformB {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (U : unitaryGroup (Fin n) 𝕜) : EuclideanSpace 𝕜 (Fin n) :=
  ∑ i : Fin n, (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : 𝕜) • svdVec U i

theorem randsvdUniformB_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (U : unitaryGroup (Fin n) 𝕜) :
    randsvdUniformB U =
      ∑ i : Fin n, (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : 𝕜) • svdVec U i := by rfl

/-- When `n ≥ 1`, `randsvdUniformB U` has unit norm `1`. -/
theorem norm_randsvdUniformB {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    (U : unitaryGroup (Fin n) 𝕜) : ‖randsvdUniformB U‖ = 1 := by
  rw [randsvdUniformB_def, norm_sum_smul_svdVec]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum : (∑ _i : Fin n, ‖(((Real.sqrt (n : ℝ))⁻¹ : ℝ) : 𝕜)‖ ^ 2) = 1 := by
    simp only [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  rw [hsum, Real.sqrt_one]

/-- Exact formula for `linearIntrinsicCondRhs A b` in `exa:random` for any matrix `A` with
singular values `randsvdSigma n α r` and uniform singular-mode RHS `b` (`‖c_i‖ = 1 / √n`). -/
theorem randsvd_condRhs_eq {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {U V : unitaryGroup (Fin n) 𝕜} {α r : ℝ} (hα : 0 ≤ α)
    (hr : 0 < r) (hSVD : IsMatrixSVD A U V (randsvdSigma n α r))
    {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) {c : Fin n → 𝕜}
    (hc : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec U i)
    (hcnorm : ∀ i : Fin n, ‖c i‖ = (Real.sqrt (n : ℝ))⁻¹) :
    linearIntrinsicCondRhs A b =
      Real.sqrt ((n : ℝ) /
        ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r))) := by
  have : NeZero n := ⟨by omega⟩
  have hunit := (randsvd_l2CondNumber hn hα hr hSVD).1
  have hκ := (thm_condition_number_instance hunit hSVD hb hc).2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hsum : (∑ i : Fin n,
        ‖c i * ((randsvdSigma n α r last : 𝕜) / (randsvdSigma n α r i : 𝕜))‖ ^ 2) =
      (1 / (n : ℝ)) *
        ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsi : 0 < randsvdSigma n α r i := randsvdSigma_pos n α r i
    have hsl : 0 < randsvdSigma n α r last := randsvdSigma_pos n α r last
    rw [norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hsl,
      abs_of_pos hsi, hcnorm i, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, one_div]
    congr 1
    rw [randsvdSigma_last hn α r, randsvdSigma_apply,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 10), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    congr 1
    push_cast
    ring
  rw [hκ, hsum, one_div_mul_eq_div, one_div, ← Real.sqrt_inv, inv_div]

/-- Universal `√n` upper bound `κ_{δb} ≤ √n` and lower bound `κ(A) / √n ≤ κ_{δx}` for
uniform-component right-hand sides (`exa:random`, valid for all `r > 0`, `α ≥ 0`, `n ≥ 2`). -/
theorem randsvd_condRhs_le_sqrt {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {U V : unitaryGroup (Fin n) 𝕜} {α r : ℝ} (hα : 0 ≤ α)
    (hr : 0 < r) (hSVD : IsMatrixSVD A U V (randsvdSigma n α r))
    {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) {c : Fin n → 𝕜}
    (hc : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec U i)
    (hcnorm : ∀ i : Fin n, ‖c i‖ = (Real.sqrt (n : ℝ))⁻¹) :
    linearIntrinsicCondRhs A b ≤ Real.sqrt (n : ℝ) ∧
      A.l2CondNumber / Real.sqrt (n : ℝ) ≤
        linearIntrinsicCondMatVec A (A⁻¹.toEuclideanLin b) := by
  have : NeZero n := ⟨by omega⟩
  have hunit := (randsvd_l2CondNumber hn hα hr hSVD).1
  have hκ_eq := randsvd_condRhs_eq hn hα hr hSVD hb hc hcnorm
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlast_term : (10 : ℝ) ^ (-2 * α * (1 - ((last.1 : ℝ) / ((n : ℝ) - 1)) ^ r)) = 1 := by
    have hnum : ((last.1 : ℝ) / ((n : ℝ) - 1)) = 1 := by
      dsimp [last]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_self hden]
    rw [hnum, Real.one_rpow, sub_self, mul_zero, Real.rpow_zero]
  have hsum_ge_one : 1 ≤ ∑ i : Fin n,
      (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)) := by
    calc (1 : ℝ) = (10 : ℝ) ^ (-2 * α * (1 - ((last.1 : ℝ) / ((n : ℝ) - 1)) ^ r)) :=
          hlast_term.symm
      _ ≤ ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)) :=
          Finset.single_le_sum
            (f := fun i : Fin n ↦ (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ r)))
            (fun i _ ↦ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) _).le)
            (Finset.mem_univ last)
  have hle_sqrt : linearIntrinsicCondRhs A b ≤ Real.sqrt (n : ℝ) := by
    rw [hκ_eq]
    refine Real.sqrt_le_sqrt ?_
    exact div_le_self (by positivity) hsum_ge_one
  have hcons := thm_conservation_condition_number hunit hb
  have hge_div : A.l2CondNumber / Real.sqrt (n : ℝ) ≤
      linearIntrinsicCondMatVec A (A⁻¹.toEuclideanLin b) := by
    have hκx_pos : 0 ≤ linearIntrinsicCondMatVec A (A⁻¹.toEuclideanLin b) := by
      have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
        intro h0
        apply hb
        rw [← toEuclideanLin_mul_inv_self hunit b, h0, map_zero]
      rw [linearIntrinsicCondMatVec_eq hunit hAb]
      positivity
    have hmul := mul_le_mul_of_nonneg_right hle_sqrt hκx_pos
    rw [hcons] at hmul
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    exact (div_le_iff₀' hsqrt_pos).mpr hmul
  exact ⟨hle_sqrt, hge_div⟩

/-- Exact repaired geometric sum for `r = 1` (`exa:random`):
$\frac{1}{n}\sum_{i=0}^{n-1} 10^{-2\alpha(1 - i/(n-1))} =
\frac{1}{n} \frac{1 - 10^{-2\alpha n / (n-1)}}{1 - 10^{-2\alpha / (n-1)}}$,
correcting the positive exponent sign typo in the source denominator. -/
theorem randsvd_geom_sum_r_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    (1 / (n : ℝ)) *
        ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)))) =
      (1 / (n : ℝ)) * (1 - (10 : ℝ) ^ (-2 * α * ((n : ℝ) / ((n : ℝ) - 1)))) /
        (1 - (10 : ℝ) ^ (-2 * α / ((n : ℝ) - 1))) := by
  have hden_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let q : ℝ := (10 : ℝ) ^ (-2 * α / ((n : ℝ) - 1))
  have hq_lt : q < 1 := by
    dsimp [q]
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hrev :
      (∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1))))) =
        ∑ j ∈ Finset.range n, q ^ j := by
    have hreindex := Fintype.sum_equiv (Fin.revPerm : Fin n ≃ Fin n)
      (fun i : Fin n ↦ (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)))))
      (fun j : Fin n ↦ q ^ j.1) fun i ↦ ?_
    · rw [hreindex, Fin.sum_univ_eq_sum_range fun j : ℕ ↦ q ^ j]
    · have hrev_val : (Fin.rev i).1 = n - 1 - i.1 := by
        rw [Fin.val_rev]
        omega
      have hcast : ((Fin.rev i : Fin n).1 : ℝ) = ((n : ℝ) - 1) - (i.1 : ℝ) := by
        have hlt : i.1 ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
        rw [hrev_val, Nat.cast_sub hlt, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hexp : 1 - (i.1 : ℝ) / ((n : ℝ) - 1) =
          (((Fin.rev i : Fin n).1 : ℝ)) / ((n : ℝ) - 1) := by
        rw [hcast]
        field_simp [hden_pos.ne']
      rw [hexp]
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      congr 1
      change -2 * α * (((Fin.rev i).1 : ℝ) / ((n : ℝ) - 1)) =
        (-2 * α / ((n : ℝ) - 1)) * ((Fin.revPerm i).1 : ℝ)
      rw [Fin.revPerm_apply]
      ring
  have hgeom : (∑ j ∈ Finset.range n, q ^ j) = (1 - q ^ n) / (1 - q) := by
    rw [geom_sum_eq hq_lt.ne, ← neg_div_neg_eq (1 - q ^ n) (1 - q)]
    ring_nf
  have hqn : q ^ n = (10 : ℝ) ^ (-2 * α * ((n : ℝ) / ((n : ℝ) - 1))) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    congr 1
    ring
  rw [hrev, hgeom, hqn]
  ring

/-- Closed form of `linearIntrinsicCondRhs A b` for `r = 1` using the repaired geometric sum. -/
theorem randsvd_condRhs_r_one_eq {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {U V : unitaryGroup (Fin n) 𝕜} {α : ℝ} (hα : 0 < α)
    (hSVD : IsMatrixSVD A U V (randsvdSigma n α 1)) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) {c : Fin n → 𝕜} (hc : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec U i)
    (hcnorm : ∀ i : Fin n, ‖c i‖ = (Real.sqrt (n : ℝ))⁻¹) :
    linearIntrinsicCondRhs A b =
      Real.sqrt ((n : ℝ) * (1 - (10 : ℝ) ^ (-2 * α / ((n : ℝ) - 1))) /
        (1 - (10 : ℝ) ^ (-2 * α * ((n : ℝ) / ((n : ℝ) - 1))))) := by
  have h1 := randsvd_condRhs_eq hn hα.le zero_lt_one hSVD hb hc hcnorm
  have h2 := randsvd_geom_sum_r_one hn hα
  have hsum_eq :
      ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)) ^ (1 : ℝ))) =
        ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)))) := by
    simp only [Real.rpow_one]
  have hden_eq :
      (n : ℝ) / ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)))) =
        ((1 / (n : ℝ)) *
          ∑ i : Fin n, (10 : ℝ) ^ (-2 * α * (1 - ((i.1 : ℝ) / ((n : ℝ) - 1)))))⁻¹ := by
    rw [one_div_mul_eq_div, inv_div]
  rw [h1, hsum_eq, hden_eq, h2]
  congr 1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  field_simp

end ExamplesWellConditionedAndRandsvd

end Papers.arxiv_2303_04251
