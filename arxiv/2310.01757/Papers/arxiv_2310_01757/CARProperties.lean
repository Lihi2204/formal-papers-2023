module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Montoison, Dominique Orban, Michael
   A. Saunders, "M in A res : An Iterative Solver for Symmetric Linear Systems",
   arXiv:2310.01757, https://arxiv.org/abs/2310.01757, DOI: https://doi.org/10.1137/23m1605454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01757.CAR

import Mathlib.Algebra.Order.Star.Real

/-!
# Orthogonality, Nonnegativity, Monotonicity, and SPD Witnesses for `cAr`

Formalizes the eleven orthogonality, conjugacy, and nonnegativity properties of the Conjugate
$A$-Residuals (`cAr`) algorithm (`\label{theorem:properties_car}` parts (a)–(k)), the monotonicity
of iterate norms, Euclidean error norms, $A$-energy error norms, residual norms, and $A$-residual
norms (`\label{theorem:monotonic_car}` for `cAr`) on symmetric positive-definite systems $A x = b$,
and concrete $3 \times 3$ SPD witnesses and source-errata counterexamples.

## Main declarations

- Orthogonality, conjugacy, and nonnegativity:
  `Papers.arxiv_2310_01757.carP_inner_pow_four_eq_zero`,
  `Papers.arxiv_2310_01757.carR_inner_pow_three_carP_eq_zero`,
  `Papers.arxiv_2310_01757.carR_inner_pow_three_carR_eq_zero`,
  `Papers.arxiv_2310_01757.carAlpha_nonneg`, `Papers.arxiv_2310_01757.carBeta_nonneg`,
  `Papers.arxiv_2310_01757.carQ_inner_carU_nonneg`,
  `Papers.arxiv_2310_01757.carQ_inner_carQ_nonneg`,
  `Papers.arxiv_2310_01757.carQ_inner_carP_nonneg`,
  `Papers.arxiv_2310_01757.carP_inner_carP_nonneg`, `Papers.arxiv_2310_01757.carX_eq_sum_carP`,
  `Papers.arxiv_2310_01757.carX_inner_carP_nonneg`,
  `Papers.arxiv_2310_01757.carR_inner_carQ_nonneg`, `Papers.arxiv_2310_01757.car_properties`.
- Monotonicity (`\label{theorem:monotonic_car}` for `cAr`):
  `Papers.arxiv_2310_01757.carX_norm_monotone`,
  `Papers.arxiv_2310_01757.carX_sub_star_norm_antitone`,
  `Papers.arxiv_2310_01757.carX_sub_star_aEnergyNorm_antitone`,
  `Papers.arxiv_2310_01757.carR_norm_antitone`, `Papers.arxiv_2310_01757.carS_norm_antitone`,
  `Papers.arxiv_2310_01757.car_monotonicity`.
- Concrete `Fin 3` SPD witness and source-errata counterexamples:
  `Papers.arxiv_2310_01757.exists_car_fin_three_witness`,
  `Papers.arxiv_2310_01757.exists_car_sum_inclusive_ne_carX`,
  `Papers.arxiv_2310_01757.exists_car_sum_zero_ne_carX`,
  `Papers.arxiv_2310_01757.exists_car_shifted_step_norm_sq_ne`.

## Source correspondence

- `minares.tex` (`arXiv:2310.01757`, Section `\label{sec:car}`):
  - `\label{theorem:properties_car}` (`\label{G1:a}`–`\label{G1:k}`):
    `carP_inner_pow_four_eq_zero`, `carR_inner_pow_three_carP_eq_zero`,
    `carR_inner_pow_three_carR_eq_zero`, `carAlpha_nonneg`, `carBeta_nonneg`,
    `carQ_inner_carU_nonneg`, `carQ_inner_carQ_nonneg`, `carQ_inner_carP_nonneg`,
    `carP_inner_carP_nonneg`, `carX_eq_sum_carP`, `carX_inner_carP_nonneg`,
    `carR_inner_carQ_nonneg`, `car_properties`.
  - `\label{theorem:monotonic_car}` (`cAr` half): `carX_norm_monotone`,
    `carX_sub_star_norm_antitone`, `carX_sub_star_aEnergyNorm_antitone`, `carR_norm_antitone`,
    `carS_norm_antitone`, `car_monotonicity`.

## Formalization Notes

- In the proof of `\label{theorem:properties_car}` part (j) (`minares.tex:1626`), the source writes
  $x_i = \sum_{k=0}^{i} \alpha_k p_k$; from $x_0 = 0$ and $x_{k+1} = x_k + \alpha_k p_k$ in
  `\label{alg:car}`, the exact upper summation index is $i - 1$ (`carX_eq_sum_carP`), whereas the
  inclusive sum differs from $x_i$ on SPD systems (`exists_car_sum_inclusive_ne_carX`,
  `exists_car_sum_zero_ne_carX`). The conclusion $x_i^T p_j \ge 0$ holds (`carX_inner_carP_nonneg`).
- In the proof of `\label{theorem:monotonic_car}` (`minares.tex:1657, 1663, 1669`), the displays
  for $\|x_k\|^2 - \|x_{k-1}\|^2$, $\|x^* - x_{k-1}\|^2 - \|x^* - x_k\|^2$, and
  $\|x^* - x_{k-1}\|_A^2 - \|x^* - x_k\|_A^2$ shift the step index by $1$
  (`exists_car_shifted_step_norm_sq_ne`). All four monotonicity conclusions hold as stated
  (`car_monotonicity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01757

open Matrix PaperLib.Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Local Matrix and Inner-Product Helpers -/

section Helpers

private lemma isSymm_of_posDef {I : Type*} {A : Matrix I I ℝ} (hA : A.PosDef) : A.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian

private lemma norm_sq_add_smul {I : Type*} [Fintype I] (u v : EuclideanSpace ℝ I) (α : ℝ) :
    ‖u + α • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * α * ⟪u, v⟫_ℝ + α ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma norm_le_of_sq_le {I : Type*} [Fintype I] {u v : EuclideanSpace ℝ I}
    (h : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by nlinarith [norm_nonneg u, norm_nonneg v]

private lemma norm_lt_of_sq_lt {I : Type*} [Fintype I] {u v : EuclideanSpace ℝ I}
    (h : ‖u‖ ^ 2 < ‖v‖ ^ 2) : ‖u‖ < ‖v‖ := by nlinarith [norm_nonneg u, norm_nonneg v]

private lemma inner_eq_sum_orthogonal_basis {I : Type*} [Fintype I] {ℓ : ℕ}
    (u : Fin ℓ → EuclideanSpace ℝ I) (horth : ∀ a b : Fin ℓ, a ≠ b → ⟪u a, u b⟫_ℝ = 0)
    (hnz : ∀ k : Fin ℓ, u k ≠ 0) {v : EuclideanSpace ℝ I}
    (hv : v ∈ Submodule.span ℝ (u '' Set.univ)) (w : EuclideanSpace ℝ I) :
    ⟪v, w⟫_ℝ = ∑ k : Fin ℓ, (⟪v, u k⟫_ℝ * ⟪w, u k⟫_ℝ) / ‖u k‖ ^ 2 := by
  have hexp : v = ∑ k : Fin ℓ, (⟪v, u k⟫_ℝ / ‖u k‖ ^ 2) • u k := by
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hv
    · rintro _ ⟨j, -, rfl⟩
      rw [Finset.sum_eq_single j]
      · have hnorm : ‖u j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz j))
        rw [real_inner_self_eq_norm_sq, div_self hnorm, one_smul]
      · intro k _ hkj; rw [horth j k hkj.symm, zero_div, zero_smul]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro x y _ _ hx hy
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_add_left, add_div, add_smul]
    · intro c x _ hx
      conv_lhs => rw [hx]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left, mul_div_assoc, mul_smul]
  conv_lhs => rw [hexp]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_smul_left, real_inner_comm (u k) w, div_mul_eq_mul_div]

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma toEuclideanLin_mul_apply (A B : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_pow_succ_apply (A : Matrix I I ℝ) (m : ℕ) (v : EuclideanSpace ℝ I) :
    (A ^ (m + 1)).toEuclideanLin v = A.toEuclideanLin ((A ^ m).toEuclideanLin v) := by
  rw [pow_succ', toEuclideanLin_mul_apply]

private lemma toEuclideanLin_pow_two_apply (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A ^ 2).toEuclideanLin v = A.toEuclideanLin (A.toEuclideanLin v) := by
  rw [sq, toEuclideanLin_mul_apply]

private lemma toEuclideanLin_pow_three_apply (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A ^ 3).toEuclideanLin v = A.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin v)) := by
  rw [toEuclideanLin_pow_succ_apply, toEuclideanLin_pow_two_apply]

private lemma toEuclideanLin_pow_four_apply (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A ^ 4).toEuclideanLin v =
      A.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin (A.toEuclideanLin v))) := by
  rw [toEuclideanLin_pow_succ_apply, toEuclideanLin_pow_three_apply]

private lemma inner_toEuclideanLin_symm {A : Matrix I I ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ I) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, toEuclideanLin, toLpLin_apply]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

private lemma inner_toEuclideanLin_pow_comm {A : Matrix I I ℝ} (hA : A.IsSymm) (m : ℕ)
    (u v : EuclideanSpace ℝ I) :
    ⟪u, (A ^ m).toEuclideanLin v⟫_ℝ = ⟪v, (A ^ m).toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_symm (hA.pow m), real_inner_comm]

private lemma inner_toEuclideanLin_add_smul {A : Matrix I I ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ I) (α : ℝ) :
    ⟪u + α • v, A.toEuclideanLin (u + α • v)⟫_ℝ =
      ⟪u, A.toEuclideanLin u⟫_ℝ + 2 * α * ⟪u, A.toEuclideanLin v⟫_ℝ +
        α ^ 2 * ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_toEuclideanLin_symm hA v u, real_inner_comm (A.toEuclideanLin v) u]; ring

private lemma posDef_inner_self_nonneg {A : Matrix I I ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ I) : 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  simpa only [pow_one] using PaperLib.Matrix.PosDef.inner_pow_nonneg hA 1 v

end Helpers

/-! ### 2. Orthogonality, Conjugacy, and Nonnegativity -/

section CArProperties
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Mutual $A^4$-conjugacy of `cAr` search directions: for positive-definite `A`
and $i \ne j$, $\langle p_i, A^4 p_j \rangle = 0$. -/
theorem carP_inner_pow_four_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    {i j : ℕ} (hij : i ≠ j) :
    ⟪carP A b i, (A ^ 4).toEuclideanLin (carP A b j)⟫_ℝ = 0 := by
  have hsym := isSymm_of_posDef hA
  rw [(carIter_eq_conjDirIter hsym b i).2.2.1, (carIter_eq_conjDirIter hsym b j).2.2.1,
    conjDirP_def, conjDirP_def]
  exact conjDirIter_inner_p_pow_eq_zero hA b 3 hij

/-- $A^3$-orthogonality of `cAr` residuals against earlier search directions:
for positive-definite `A` and $j < i$, $\langle r_i, A^3 p_j \rangle = 0$. -/
theorem carR_inner_pow_three_carP_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) {i j : ℕ} (hji : j < i) :
    ⟪carR A b i, (A ^ 3).toEuclideanLin (carP A b j)⟫_ℝ = 0 := by
  have hsym := isSymm_of_posDef hA
  rw [(carIter_eq_conjDirIter hsym b i).2.1, (carIter_eq_conjDirIter hsym b j).2.2.1,
    conjDirR_def, conjDirP_def]
  exact conjDirIter_inner_r_pow_p_eq_zero hA b 3 hji

/-- Mutual $A^3$-orthogonality of `cAr` residuals: for positive-definite `A` and
$i \ne j$, $\langle r_i, A^3 r_j \rangle = 0$. -/
theorem carR_inner_pow_three_carR_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) {i j : ℕ} (hij : i ≠ j) :
    ⟪carR A b i, (A ^ 3).toEuclideanLin (carR A b j)⟫_ℝ = 0 := by
  have hsym := isSymm_of_posDef hA
  rw [(carIter_eq_conjDirIter hsym b i).2.1, (carIter_eq_conjDirIter hsym b j).2.1,
    conjDirR_def, conjDirR_def]
  exact conjDirIter_inner_r_pow_r_eq_zero hA b 3 hij

/-- Nonnegativity of `cAr` step sizes $\alpha_i \ge 0$ for positive-definite
`A`. -/
theorem carAlpha_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) (i : ℕ) :
    0 ≤ carAlpha A b i := by
  rw [(carIter_eq_conjDirIter (isSymm_of_posDef hA) b i).2.2.2.2.1, conjDirStepAlpha_def]
  exact conjDirIter_alpha_nonneg hA b 3 i

/-- Nonnegativity of `cAr` conjugation scalars $\beta_i \ge 0$ for
positive-definite `A`. -/
theorem carBeta_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) (i : ℕ) :
    0 ≤ carBeta A b i := by
  rw [(carIter_eq_conjDirIter (isSymm_of_posDef hA) b i).2.2.2.2.2, conjDirStepBeta_def]
  exact conjDirIter_beta_nonneg hA b 3 i

private lemma carQ_inner_carU_eq {A : Matrix I I ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ I)
    (i j : ℕ) :
    ⟪carQ A b i, carU A b j⟫_ℝ = ⟪carP A b i, (A ^ 3).toEuclideanLin (carP A b j)⟫_ℝ := by
  rw [carQ_eq_apply_carP, carU_eq_apply_carQ, carQ_eq_apply_carP,
    ← inner_toEuclideanLin_symm hA, toEuclideanLin_pow_three_apply]

/-- Identity and nonnegativity $\langle q_i, u_j \rangle = \langle p_i, A^3 p_j \rangle \ge 0$
for positive-definite `A` and all $i, j \in \mathbb{N}$. -/
theorem carQ_inner_carU_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    (i j : ℕ) :
    ⟪carQ A b i, carU A b j⟫_ℝ = ⟪carP A b i, (A ^ 3).toEuclideanLin (carP A b j)⟫_ℝ ∧
      0 ≤ ⟪carQ A b i, carU A b j⟫_ℝ := by
  have hsym := isSymm_of_posDef hA
  refine ⟨carQ_inner_carU_eq hsym b i j, ?_⟩
  have hcomm : ∀ a c, ⟪carQ A b a, carU A b c⟫_ℝ = ⟪carQ A b c, carU A b a⟫_ℝ := fun a c ↦ by
    rw [carQ_inner_carU_eq hsym, carQ_inner_carU_eq hsym, inner_toEuclideanLin_pow_comm hsym 3]
  have hstep : ∀ m c, c ≤ m →
      ⟪carQ A b (m + 1), carU A b c⟫_ℝ = carBeta A b m * ⟪carQ A b m, carU A b c⟫_ℝ := by
    intro m c hcm
    rw [carQ_succ, inner_add_left, real_inner_smul_left]
    have hzero : ⟪carS A b (m + 1), carU A b c⟫_ℝ = 0 := by
      rw [carS_eq_apply_carR, carU_eq_apply_carQ, carQ_eq_apply_carP,
        ← inner_toEuclideanLin_symm hsym, ← toEuclideanLin_pow_three_apply]
      exact carR_inner_pow_three_carP_eq_zero hA b (Nat.lt_succ_of_le hcm)
    rw [hzero, zero_add]
  have hmain : ∀ d a c, (a - c) + (c - a) = d → 0 ≤ ⟪carQ A b a, carU A b c⟫_ℝ := by
    intro d
    induction d with
    | zero =>
      intro a c hd
      obtain rfl : a = c := by omega
      rw [carU_eq_apply_carQ]; exact posDef_inner_self_nonneg hA (carQ A b a)
    | succ d ih =>
      intro a c hd
      rcases lt_trichotomy a c with hlt | rfl | hgt
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
        rw [hcomm, hstep m a (Nat.lt_succ_iff.mp hlt)]
        exact mul_nonneg (carBeta_nonneg hA b m) (ih m a (by omega))
      · omega
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        rw [hstep m c (Nat.lt_succ_iff.mp hgt)]
        exact mul_nonneg (carBeta_nonneg hA b m) (ih m c (by omega))
  exact hmain ((i - j) + (j - i)) i j rfl

private lemma exists_carU_basis {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) :
    ∃ ℓ : ℕ,
      (∀ a c : Fin ℓ, a ≠ c → ⟪carU A b a, carU A b c⟫_ℝ = 0) ∧
      (∀ k : Fin ℓ, carU A b k ≠ 0) ∧
      (∀ i : ℕ, carP A b i ∈ Submodule.span ℝ ((fun k : Fin ℓ ↦ carU A b k) '' Set.univ)) ∧
      (∀ i : ℕ, carQ A b i ∈ Submodule.span ℝ ((fun k : Fin ℓ ↦ carU A b k) '' Set.univ)) := by
  have hsym := isSymm_of_posDef hA
  obtain ⟨ℓ, -, hnz, hrℓ, -, -⟩ := exists_conjDirIter_r_eq_zero hA b 3
  set P := Submodule.span ℝ ((fun j : Fin ℓ ↦ (conjDirIter A b 3 j).p) '' Set.univ)
  have hPmap : P.map A.toEuclideanLin = P := conjDirIter_map_span_p_eq_self hA b 3 ℓ hnz hrℓ
  have hPeqU : P = Submodule.span ℝ ((fun k : Fin ℓ ↦ carU A b k) '' Set.univ) := by
    have h2 : (P.map A.toEuclideanLin).map A.toEuclideanLin = P := by rw [hPmap, hPmap]
    rw [← h2]; simp only [P, Submodule.map_span, Set.image_image]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact exists_congr fun k ↦ by
      rw [carU_eq_apply_carQ, carQ_eq_apply_carP,
        (carIter_eq_conjDirIter hsym b k).2.2.1, conjDirP_def]
  have hPmem : ∀ i : ℕ, carP A b i ∈ P := fun i ↦ by
    rw [(carIter_eq_conjDirIter hsym b i).2.2.1, conjDirP_def]
    by_cases hi : i < ℓ
    · exact Submodule.subset_span ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
    · rw [(conjDirIter_eq_of_r_eq_zero A b 3 hrℓ (Nat.le_of_not_lt hi)).2.1]
      exact Submodule.zero_mem P
  have hQmem : ∀ i : ℕ, carQ A b i ∈ P := fun i ↦ by
    rw [carQ_eq_apply_carP, ← hPmap]; exact Submodule.mem_map_of_mem (hPmem i)
  refine ⟨ℓ, fun a c hac ↦ ?_, fun k hk ↦ ?_,
    fun i ↦ hPeqU ▸ hPmem i, fun i ↦ hPeqU ▸ hQmem i⟩
  · rw [carU_eq_apply_carQ, carU_eq_apply_carQ, carQ_eq_apply_carP, carQ_eq_apply_carP,
      ← inner_toEuclideanLin_symm hsym, ← inner_toEuclideanLin_symm hsym,
      ← toEuclideanLin_pow_four_apply]
    exact carP_inner_pow_four_eq_zero hA b (Fin.val_ne_of_ne hac)
  · have hpos := (conjDirIter_p_ne_zero_of_r_ne_zero hA b 3 (hnz k k.isLt)).2.1
    have hnorm : ‖carU A b k‖ ^ 2 =
        ⟪(conjDirIter A b 3 k).p, (A ^ 4).toEuclideanLin (conjDirIter A b 3 k).p⟫_ℝ := by
      rw [norm_sq_carU_eq_inner_pow_four hsym, (carIter_eq_conjDirIter hsym b k).2.2.1,
        conjDirP_def]
    rw [hk, norm_zero, zero_pow (by norm_num)] at hnorm; linarith

/-- Identity and nonnegativity $\langle q_i, q_j \rangle = \langle p_i, A^2 p_j \rangle \ge 0$
for positive-definite `A` and all $i, j \in \mathbb{N}$. -/
theorem carQ_inner_carQ_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    (i j : ℕ) :
    ⟪carQ A b i, carQ A b j⟫_ℝ = ⟪carP A b i, (A ^ 2).toEuclideanLin (carP A b j)⟫_ℝ ∧
      0 ≤ ⟪carQ A b i, carQ A b j⟫_ℝ := by
  have hsym := isSymm_of_posDef hA
  refine ⟨by rw [carQ_eq_apply_carP, carQ_eq_apply_carP, ← inner_toEuclideanLin_symm hsym,
      toEuclideanLin_pow_two_apply], ?_⟩
  obtain ⟨ℓ, horth, hnz, -, hQmem⟩ := exists_carU_basis hA b
  rw [inner_eq_sum_orthogonal_basis (fun k : Fin ℓ ↦ carU A b k) horth hnz (hQmem i)]
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg
    (mul_nonneg (carQ_inner_carU_nonneg hA b i k).2 (carQ_inner_carU_nonneg hA b j k).2)
    (sq_nonneg _)

private lemma carP_inner_carU_eq_carQ_inner_carQ {A : Matrix I I ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ I) (i k : ℕ) :
    ⟪carP A b i, carU A b k⟫_ℝ = ⟪carQ A b i, carQ A b k⟫_ℝ := by
  rw [carU_eq_apply_carQ, inner_toEuclideanLin_symm hA, ← carQ_eq_apply_carP]

/-- Identity and nonnegativity $\langle q_i, p_j \rangle = \langle p_i, A p_j \rangle \ge 0$ for
positive-definite `A` and all $i, j \in \mathbb{N}$. -/
theorem carQ_inner_carP_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    (i j : ℕ) :
    ⟪carQ A b i, carP A b j⟫_ℝ = ⟪carP A b i, A.toEuclideanLin (carP A b j)⟫_ℝ ∧
      0 ≤ ⟪carQ A b i, carP A b j⟫_ℝ := by
  have hsym := isSymm_of_posDef hA
  refine ⟨by rw [carQ_eq_apply_carP, ← inner_toEuclideanLin_symm hsym], ?_⟩
  obtain ⟨ℓ, horth, hnz, hPmem, -⟩ := exists_carU_basis hA b
  rw [real_inner_comm,
    inner_eq_sum_orthogonal_basis (fun k : Fin ℓ ↦ carU A b k) horth hnz (hPmem j)]
  refine Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
  · rw [carP_inner_carU_eq_carQ_inner_carQ hsym]; exact (carQ_inner_carQ_nonneg hA b j k).2
  · exact (carQ_inner_carU_nonneg hA b i k).2

/-- Nonnegativity $\langle p_i, p_j \rangle \ge 0$ for positive-definite `A` and
all $i, j \in \mathbb{N}$. -/
theorem carP_inner_carP_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    (i j : ℕ) : 0 ≤ ⟪carP A b i, carP A b j⟫_ℝ := by
  have hsym := isSymm_of_posDef hA
  obtain ⟨ℓ, horth, hnz, hPmem, -⟩ := exists_carU_basis hA b
  rw [inner_eq_sum_orthogonal_basis (fun k : Fin ℓ ↦ carU A b k) horth hnz (hPmem i)]
  refine Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
  · rw [carP_inner_carU_eq_carQ_inner_carQ hsym]; exact (carQ_inner_carQ_nonneg hA b i k).2
  · rw [carP_inner_carU_eq_carQ_inner_carQ hsym]; exact (carQ_inner_carQ_nonneg hA b j k).2

/-- Exact telescoping representation $x_i = \sum_{k=0}^{i-1} \alpha_k p_k$ of the `i`-th `cAr`
iterate (repairing the inclusive upper index $i$ written in the proof of
`\label{theorem:properties_car}`(j) at `minares.tex:1626`). -/
theorem carX_eq_sum_carP (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (i : ℕ) :
    carX A b i = ∑ k ∈ Finset.range i, carAlpha A b k • carP A b k := by
  induction i with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, carX_zero]
  | succ i ih => rw [carX_succ, Finset.sum_range_succ, ih]

/-- Nonnegativity $\langle x_i, p_j \rangle \ge 0$ for positive-definite `A` and
all $i, j \in \mathbb{N}$. -/
theorem carX_inner_carP_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    (i j : ℕ) : 0 ≤ ⟪carX A b i, carP A b j⟫_ℝ := by
  rw [carX_eq_sum_carP, sum_inner]
  exact Finset.sum_nonneg fun k _ ↦ by
    rw [real_inner_smul_left]
    exact mul_nonneg (carAlpha_nonneg hA b k) (carP_inner_carP_nonneg hA b k j)

private lemma carR_sub_eq_sum_carQ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    {i m : ℕ} (him : i ≤ m) :
    carR A b i - carR A b m = ∑ k ∈ Finset.Ico i m, carAlpha A b k • carQ A b k := by
  induction m, him using Nat.le_induction with
  | base => simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ m him ih => rw [Finset.sum_Ico_succ_top him, ← ih, carR_succ]; abel

/-- Identity and nonnegativity $\langle r_i, q_j \rangle = \langle r_i, A p_j \rangle \ge 0$ for
positive-definite `A` and all $i, j \in \mathbb{N}$. -/
theorem carR_inner_carQ_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I)
    (i j : ℕ) :
    ⟪carR A b i, carQ A b j⟫_ℝ = ⟪carR A b i, A.toEuclideanLin (carP A b j)⟫_ℝ ∧
      0 ≤ ⟪carR A b i, carQ A b j⟫_ℝ := by
  have hsym := isSymm_of_posDef hA
  refine ⟨by rw [carQ_eq_apply_carP], ?_⟩
  obtain ⟨ℓ, -, -, hrℓ, -, -⟩ := exists_conjDirIter_r_eq_zero hA b 3
  rcases le_total i ℓ with hiℓ | hℓi
  · have hrℓ' : carR A b ℓ = 0 := by
      rw [(carIter_eq_conjDirIter hsym b ℓ).2.1, conjDirR_def, hrℓ]
    have hsum : carR A b i = ∑ k ∈ Finset.Ico i ℓ, carAlpha A b k • carQ A b k := by
      simpa only [hrℓ', sub_zero] using carR_sub_eq_sum_carQ A b hiℓ
    rw [hsum, sum_inner]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [real_inner_smul_left]
      exact mul_nonneg (carAlpha_nonneg hA b k) (carQ_inner_carQ_nonneg hA b k j).2
  · have hri : carR A b i = 0 := by
      rw [(carIter_eq_conjDirIter hsym b i).2.1, conjDirR_def]
      exact (conjDirIter_eq_of_r_eq_zero A b 3 hrℓ hℓi).1
    rw [hri, inner_zero_left]

/-- Bundled summary of the eleven orthogonality, conjugacy, and nonnegativity properties of
`cAr` for positive-definite `A` and all $i, j \in \mathbb{N}$. -/
theorem car_properties {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) (i j : ℕ) :
    (i ≠ j → ⟪carP A b i, (A ^ 4).toEuclideanLin (carP A b j)⟫_ℝ = 0) ∧
    (j < i → ⟪carR A b i, (A ^ 3).toEuclideanLin (carP A b j)⟫_ℝ = 0) ∧
    (i ≠ j → ⟪carR A b i, (A ^ 3).toEuclideanLin (carR A b j)⟫_ℝ = 0) ∧
    0 ≤ carAlpha A b i ∧
    0 ≤ carBeta A b i ∧
    (⟪carQ A b i, carU A b j⟫_ℝ = ⟪carP A b i, (A ^ 3).toEuclideanLin (carP A b j)⟫_ℝ ∧
      0 ≤ ⟪carQ A b i, carU A b j⟫_ℝ) ∧
    (⟪carQ A b i, carQ A b j⟫_ℝ = ⟪carP A b i, (A ^ 2).toEuclideanLin (carP A b j)⟫_ℝ ∧
      0 ≤ ⟪carQ A b i, carQ A b j⟫_ℝ) ∧
    (⟪carQ A b i, carP A b j⟫_ℝ = ⟪carP A b i, A.toEuclideanLin (carP A b j)⟫_ℝ ∧
      0 ≤ ⟪carQ A b i, carP A b j⟫_ℝ) ∧
    0 ≤ ⟪carP A b i, carP A b j⟫_ℝ ∧
    0 ≤ ⟪carX A b i, carP A b j⟫_ℝ ∧
    (⟪carR A b i, carQ A b j⟫_ℝ = ⟪carR A b i, A.toEuclideanLin (carP A b j)⟫_ℝ ∧
      0 ≤ ⟪carR A b i, carQ A b j⟫_ℝ) :=
  ⟨carP_inner_pow_four_eq_zero hA b, carR_inner_pow_three_carP_eq_zero hA b,
    carR_inner_pow_three_carR_eq_zero hA b, carAlpha_nonneg hA b i, carBeta_nonneg hA b i,
    carQ_inner_carU_nonneg hA b i j, carQ_inner_carQ_nonneg hA b i j,
    carQ_inner_carP_nonneg hA b i j, carP_inner_carP_nonneg hA b i j,
    carX_inner_carP_nonneg hA b i j, carR_inner_carQ_nonneg hA b i j⟩

end CArProperties

/-! ### 3. Monotonicity Properties of `cAr` -/

section CArMonotonicity
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma carX_sub_eq_sum_carP (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    {k m : ℕ} (hkm : k ≤ m) :
    carX A b m - carX A b k = ∑ i ∈ Finset.Ico k m, carAlpha A b i • carP A b i := by
  induction m, hkm using Nat.le_induction with
  | base => simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ m hkm ih => rw [Finset.sum_Ico_succ_top hkm, ← ih, carX_succ]; abel

private lemma carX_sub_star_eq_sum_or_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) (k : ℕ) :
    (∃ ℓ : ℕ, k ≤ ℓ ∧
      A⁻¹.toEuclideanLin b - carX A b k = ∑ i ∈ Finset.Ico k ℓ, carAlpha A b i • carP A b i) ∨
      A⁻¹.toEuclideanLin b - carX A b k = 0 := by
  have hsym := isSymm_of_posDef hA
  obtain ⟨ℓ, -, -, hrℓ, -, hxℓ⟩ := exists_conjDirIter_r_eq_zero hA b 3
  rcases le_total k ℓ with hkℓ | hℓk
  · left
    have hxℓ' : carX A b ℓ = A⁻¹.toEuclideanLin b := by
      rw [(carIter_eq_conjDirIter hsym b ℓ).1, conjDirX_def, hxℓ]
    exact ⟨ℓ, hkℓ, by rw [← hxℓ', carX_sub_eq_sum_carP A b hkℓ]⟩
  · right
    have hxk : carX A b k = A⁻¹.toEuclideanLin b := by
      rw [(carIter_eq_conjDirIter hsym b k).1, conjDirX_def,
        (conjDirIter_eq_of_r_eq_zero A b 3 hrℓ hℓk).2.2.1, hxℓ]
    rw [hxk, sub_self]

/-- Monotonicity of `cAr` iterate norms: for positive-definite `A`, $k \mapsto \|x_k\|$ is
monotonically increasing. -/
theorem carX_norm_monotone {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) :
    Monotone (fun k ↦ ‖carX A b k‖) := by
  refine monotone_nat_of_le_succ fun k ↦ norm_le_of_sq_le ?_
  rw [carX_succ, norm_sq_add_smul]
  have hcross : 0 ≤ 2 * carAlpha A b k * ⟪carX A b k, carP A b k⟫_ℝ :=
    mul_nonneg (mul_nonneg (by norm_num) (carAlpha_nonneg hA b k))
      (carX_inner_carP_nonneg hA b k k)
  have hsq : 0 ≤ carAlpha A b k ^ 2 * ‖carP A b k‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Antitonicity of `cAr` Euclidean error norms: for positive-definite `A`,
$k \mapsto \|A^{-1} b - x_k\|$ is monotonically decreasing. -/
theorem carX_sub_star_norm_antitone {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) :
    Antitone (fun k ↦ ‖A⁻¹.toEuclideanLin b - carX A b k‖) := by
  refine antitone_nat_of_succ_le fun k ↦ norm_le_of_sq_le ?_
  have hsplit : A⁻¹.toEuclideanLin b - carX A b k =
      (A⁻¹.toEuclideanLin b - carX A b (k + 1)) + carAlpha A b k • carP A b k := by
    rw [carX_succ]; abel
  rw [hsplit, norm_sq_add_smul]
  have hinner : 0 ≤ ⟪A⁻¹.toEuclideanLin b - carX A b (k + 1), carP A b k⟫_ℝ := by
    rcases carX_sub_star_eq_sum_or_zero hA b (k + 1) with ⟨ℓ, -, hsum⟩ | hzero
    · rw [hsum, sum_inner]
      exact Finset.sum_nonneg fun i _ ↦ by
        rw [real_inner_smul_left]
        exact mul_nonneg (carAlpha_nonneg hA b i) (carP_inner_carP_nonneg hA b i k)
    · rw [hzero, inner_zero_left]
  have hcross : 0 ≤ 2 * carAlpha A b k *
      ⟪A⁻¹.toEuclideanLin b - carX A b (k + 1), carP A b k⟫_ℝ :=
    mul_nonneg (mul_nonneg (by norm_num) (carAlpha_nonneg hA b k)) hinner
  have hsq : 0 ≤ carAlpha A b k ^ 2 * ‖carP A b k‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Antitonicity of `cAr` $A$-energy error norms: for positive-definite `A`,
$k \mapsto \|A^{-1} b - x_k\|_A$ is monotonically decreasing. -/
theorem carX_sub_star_aEnergyNorm_antitone {A : Matrix I I ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ I) :
    Antitone (fun k ↦ aEnergyNorm A (A⁻¹.toEuclideanLin b - carX A b k)) := by
  have hsym := isSymm_of_posDef hA
  refine antitone_nat_of_succ_le fun k ↦ (aEnergyNorm_le_iff hA _ _).mpr ?_
  have hsplit : A⁻¹.toEuclideanLin b - carX A b k =
      (A⁻¹.toEuclideanLin b - carX A b (k + 1)) + carAlpha A b k • carP A b k := by
    rw [carX_succ]; abel
  rw [hsplit, inner_toEuclideanLin_add_smul hsym]
  have hinner : 0 ≤ ⟪A⁻¹.toEuclideanLin b - carX A b (k + 1),
      A.toEuclideanLin (carP A b k)⟫_ℝ := by
    rcases carX_sub_star_eq_sum_or_zero hA b (k + 1) with ⟨ℓ, -, hsum⟩ | hzero
    · rw [hsum, sum_inner]
      exact Finset.sum_nonneg fun i _ ↦ by
        rw [real_inner_smul_left]
        have hqp := carQ_inner_carP_nonneg hA b i k
        exact mul_nonneg (carAlpha_nonneg hA b i) (hqp.1 ▸ hqp.2)
    · rw [hzero, inner_zero_left]
  have hcross : 0 ≤ 2 * carAlpha A b k *
      ⟪A⁻¹.toEuclideanLin b - carX A b (k + 1), A.toEuclideanLin (carP A b k)⟫_ℝ :=
    mul_nonneg (mul_nonneg (by norm_num) (carAlpha_nonneg hA b k)) hinner
  have hsq : 0 ≤ carAlpha A b k ^ 2 * ⟪carP A b k, A.toEuclideanLin (carP A b k)⟫_ℝ :=
    mul_nonneg (sq_nonneg _) (posDef_inner_self_nonneg hA _)
  linarith

/-- Antitonicity of `cAr` residual norms: for positive-definite `A`, $k \mapsto \|r_k\|$ is
monotonically decreasing. -/
theorem carR_norm_antitone {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) :
    Antitone (fun k ↦ ‖carR A b k‖) := by
  refine antitone_nat_of_succ_le fun k ↦ norm_le_of_sq_le ?_
  have hsplit : carR A b k = carR A b (k + 1) + carAlpha A b k • carQ A b k := by
    rw [carR_succ]; abel
  rw [hsplit, norm_sq_add_smul]
  have hcross : 0 ≤ 2 * carAlpha A b k * ⟪carR A b (k + 1), carQ A b k⟫_ℝ :=
    mul_nonneg (mul_nonneg (by norm_num) (carAlpha_nonneg hA b k))
      (carR_inner_carQ_nonneg hA b (k + 1) k).2
  have hsq : 0 ≤ carAlpha A b k ^ 2 * ‖carQ A b k‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Antitonicity of `cAr` $A$-residual norms: for positive-definite `A`, $k \mapsto \|s_k\| =
\|A r_k\|$ is monotonically decreasing. -/
theorem carS_norm_antitone {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) :
    Antitone (fun k ↦ ‖carS A b k‖) := by
  refine antitone_nat_of_succ_le fun k ↦ norm_le_of_sq_le ?_
  have hsym := isSymm_of_posDef hA
  have hsplit : carS A b k = carS A b (k + 1) + carAlpha A b k • carU A b k := by
    rw [carS_succ]; abel
  rw [hsplit, norm_sq_add_smul]
  have horth : ⟪carS A b (k + 1), carU A b k⟫_ℝ = 0 := by
    rw [carS_eq_apply_carR, carU_eq_apply_carQ, carQ_eq_apply_carP,
      ← inner_toEuclideanLin_symm hsym, ← toEuclideanLin_pow_three_apply]
    exact carR_inner_pow_three_carP_eq_zero hA b k.lt_succ_self
  rw [horth, mul_zero, add_zero]
  have hsq : 0 ≤ carAlpha A b k ^ 2 * ‖carU A b k‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Bundled monotonicity theorem for `cAr` on symmetric
positive-definite systems $A x = b$: $\|x_k\|$ increases monotonically while
$\|A^{-1} b - x_k\|$, $\|A^{-1} b - x_k\|_A$, and $\|r_k\|$ all decrease monotonically. -/
theorem car_monotonicity {A : Matrix I I ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ I) :
    Monotone (fun k ↦ ‖carX A b k‖) ∧
    Antitone (fun k ↦ ‖A⁻¹.toEuclideanLin b - carX A b k‖) ∧
    Antitone (fun k ↦ aEnergyNorm A (A⁻¹.toEuclideanLin b - carX A b k)) ∧
    Antitone (fun k ↦ ‖carR A b k‖) :=
  ⟨carX_norm_monotone hA b, carX_sub_star_norm_antitone hA b,
    carX_sub_star_aEnergyNorm_antitone hA b, carR_norm_antitone hA b⟩

end CArMonotonicity

/-! ### 4. Concrete `Fin 3` SPD Witness and Source-Errata Counterexamples -/

section FinThreeWitness

private def lp3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then x else if i = 1 then y else z)

private def carDiag3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i : Fin 3 ↦ if i = 0 then 1 else if i = 1 then 2 else 5)

private def carRhs3 : EuclideanSpace ℝ (Fin 3) := lp3 1 1 1

private lemma carDiag3_posDef : carDiag3.PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp

private lemma lp3_zero : (0 : EuclideanSpace ℝ (Fin 3)) = lp3 0 0 0 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [lp3]

private lemma carRhs3_ne_zero : carRhs3 ≠ 0 := by
  intro h; have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [carRhs3, lp3] at h0

private lemma lp3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    lp3 x₁ y₁ z₁ + lp3 x₂ y₂ z₂ = lp3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [lp3]

private lemma lp3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    lp3 x₁ y₁ z₁ - lp3 x₂ y₂ z₂ = lp3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [lp3]

private lemma lp3_smul (c x y z : ℝ) : c • lp3 x y z = lp3 (c * x) (c * y) (c * z) := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [lp3]

private lemma carDiag3_apply_lp3 (x y z : ℝ) :
    carDiag3.toEuclideanLin (lp3 x y z) = lp3 (1 * x) (2 * y) (5 * z) := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;> simp [carDiag3, lp3, toEuclideanLin, toLpLin_apply, mulVec_diagonal]

private lemma lp3_inner (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪lp3 x₁ y₁ z₁, lp3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, lp3]; ring

private lemma lp3_norm_sq (x y z : ℝ) : ‖lp3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp3_inner]; ring

private lemma lp3_eq_iff (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    lp3 x₁ y₁ z₁ = lp3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy, hz⟩ ↦ by subst hx hy hz; rfl⟩
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
  have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
  have h2 := congr_fun (congr_arg WithLp.ofLp h) 2
  simp only [lp3, WithLp.ofLp_toLp] at h0 h1 h2
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩

/-- Concrete $3 \times 3$ symmetric positive-definite witness $A = \mathrm{diag}(1, 2, 5)$ and
$b = (1, 1, 1)$ for `cAr`: $r_0 \ne 0$, $r_1 \ne 0$, exact convergence occurs by step $3$
($r_3 = 0$ and $x_3 = A^{-1} b$), and strict monotonicity $\|x_0\| < \|x_1\|$ and
$\|r_1\| < \|r_0\|$ holds at the first step. -/
theorem exists_car_fin_three_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      A.PosDef ∧
      carR A b 0 ≠ 0 ∧
      carR A b 1 ≠ 0 ∧
      carR A b 3 = 0 ∧
      carX A b 3 = A⁻¹.toEuclideanLin b ∧
      ‖carX A b 0‖ < ‖carX A b 1‖ ∧
      ‖carR A b 1‖ < ‖carR A b 0‖ := by
  have hA := carDiag3_posDef
  have hsym := isSymm_of_posDef hA
  have hr0 : carR carDiag3 carRhs3 0 ≠ 0 := by rw [carR_zero]; exact carRhs3_ne_zero
  have hr1 : carR carDiag3 carRhs3 1 ≠ 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl]
    simp only [carR_succ, carR_zero, carQ_zero, carAlpha_def, carRho_def, carS_zero, carT_zero,
      carU_zero, carRhs3, lp3_zero, carDiag3_apply_lp3, lp3_inner, lp3_norm_sq, lp3_smul, lp3_sub,
      ne_eq, lp3_eq_iff]
    norm_num
  have hconv : carR carDiag3 carRhs3 3 = 0 ∧
      carX carDiag3 carRhs3 3 = carDiag3⁻¹.toEuclideanLin carRhs3 := by
    obtain ⟨ℓ, hℓ_le, -, hrℓ, -, hxℓ⟩ := exists_conjDirIter_r_eq_zero hA carRhs3 3
    have habs := conjDirIter_eq_of_r_eq_zero carDiag3 carRhs3 3 hrℓ (by simpa using hℓ_le)
    have hbr := carIter_eq_conjDirIter hsym carRhs3 3
    exact ⟨by rw [hbr.2.1, conjDirR_def]; exact habs.1,
      by rw [hbr.1, conjDirX_def]; exact habs.2.2.1.trans hxℓ⟩
  have hx0_lt_x1 : ‖carX carDiag3 carRhs3 0‖ < ‖carX carDiag3 carRhs3 1‖ := by
    refine norm_lt_of_sq_lt ?_
    rw [show (1 : ℕ) = 0 + 1 from rfl]
    simp only [carX_succ, carX_zero, carP_zero, carAlpha_def, carRho_def, carS_zero, carT_zero,
      carU_zero, carRhs3, lp3_zero, carDiag3_apply_lp3, lp3_inner, lp3_norm_sq, lp3_smul, lp3_add]
    norm_num
  have hr1_lt_r0 : ‖carR carDiag3 carRhs3 1‖ < ‖carR carDiag3 carRhs3 0‖ := by
    refine norm_lt_of_sq_lt ?_
    rw [show (1 : ℕ) = 0 + 1 from rfl]
    simp only [carR_succ, carR_zero, carQ_zero, carAlpha_def, carRho_def, carS_zero, carT_zero,
      carU_zero, carRhs3, carDiag3_apply_lp3, lp3_inner, lp3_norm_sq, lp3_smul, lp3_sub]
    norm_num
  exact ⟨carDiag3, carRhs3, hA, hr0, hr1, hconv.1, hconv.2, hx0_lt_x1, hr1_lt_r0⟩

/-- Genuine $3 \times 3$ SPD counterexample for `minares.tex:1626` ($i = 1$): in the proof of
`\label{theorem:properties_car}`(j), the inclusive sum $\sum_{k=0}^{1} \alpha_k p_k$ differs from
$x_1$. -/
theorem exists_car_sum_inclusive_ne_carX :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      A.PosDef ∧
      b ≠ 0 ∧
      (∑ k ∈ Finset.range (1 + 1), carAlpha A b k • carP A b k) ≠ carX A b 1 := by
  refine ⟨carDiag3, carRhs3, carDiag3_posDef, carRhs3_ne_zero, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, show (1 : ℕ) = 0 + 1 from rfl]
  simp only [carX_succ, carP_succ, carU_succ, carT_succ, carS_succ, carR_succ, carX_zero,
    carR_zero, carP_zero, carS_zero, carQ_zero, carT_zero, carU_zero, carAlpha_def, carBeta_def,
    carRho_def, carRhs3, lp3_zero, carDiag3_apply_lp3, lp3_inner, lp3_norm_sq, lp3_smul, lp3_add,
    lp3_sub, ne_eq, lp3_eq_iff]
  norm_num

/-- Genuine $3 \times 3$ SPD counterexample for `minares.tex:1626` ($i = 0$): the inclusive sum
$\alpha_0 p_0$ differs from $x_0 = 0$. -/
theorem exists_car_sum_zero_ne_carX :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      A.PosDef ∧ b ≠ 0 ∧ carAlpha A b 0 • carP A b 0 ≠ carX A b 0 := by
  refine ⟨carDiag3, carRhs3, carDiag3_posDef, carRhs3_ne_zero, ?_⟩
  simp only [carX_zero, carP_zero, carAlpha_def, carRho_def, carS_zero, carT_zero, carU_zero,
    carRhs3, lp3_zero, carDiag3_apply_lp3, lp3_inner, lp3_norm_sq, lp3_smul, ne_eq, lp3_eq_iff]
  norm_num

/-- Genuine $3 \times 3$ SPD counterexample for `minares.tex:1657`: in the proof of
`\label{theorem:monotonic_car}`, the shifted step-norm difference
$\|x_0 + \alpha_1 p_1\|^2 - \|x_0\|^2$ does not equal $\|x_1\|^2 - \|x_0\|^2$. -/
theorem exists_car_shifted_step_norm_sq_ne :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      A.PosDef ∧
      b ≠ 0 ∧
      ‖carX A b 1‖ ^ 2 - ‖carX A b 0‖ ^ 2 ≠
        ‖carX A b 0 + carAlpha A b 1 • carP A b 1‖ ^ 2 - ‖carX A b 0‖ ^ 2 := by
  refine ⟨carDiag3, carRhs3, carDiag3_posDef, carRhs3_ne_zero, ?_⟩
  rw [show (1 : ℕ) = 0 + 1 from rfl]
  simp only [carX_succ, carP_succ, carU_succ, carT_succ, carS_succ, carR_succ, carX_zero,
    carR_zero, carP_zero, carS_zero, carQ_zero, carT_zero, carU_zero, carAlpha_def, carBeta_def,
    carRho_def, carRhs3, lp3_zero, carDiag3_apply_lp3, lp3_inner, lp3_norm_sq, lp3_smul, lp3_add,
    lp3_sub, ne_eq]
  norm_num

end FinThreeWitness

end Papers.arxiv_2310_01757
