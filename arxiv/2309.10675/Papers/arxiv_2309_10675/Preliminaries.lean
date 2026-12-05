module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pablo A. Parrilo,
   "Improved Nonnegativity Testing in the Bernstein Basis via Geometric Means",
   arXiv:2309.10675v1, https://arxiv.org/abs/2309.10675. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Preliminaries: Rotated Second-Order Cone, Bernstein Polynomials, and Subdivision

This module formalizes the preliminary definitions, rotated second-order cone properties, Bernstein
basis coordinate functionals, consecutive Bernstein quadratic identities, and interval subdivision
operators under standard Lean axioms for Harris and Parrilo, *Improved Nonnegativity Testing in the
Bernstein Basis via Geometric Means* (`arXiv:2309.10675v1`). Spectral properties of the matrix
positive-semidefinite Frobenius projection $X_+$ and matrix square root $X^{1/2}$ (Appendix A) are
formalized in `Papers.arxiv_2309_10675.MatrixProjection`.

## Main declarations

- **Polynomial space**:
  `mem_degreeLE_iff_natDegree_le`, `degreeLEEquivFin`, `finrank_degreeLE_real`,
  `nonnegPolyOnUnitInterval`.
- **Three-dimensional rotated second-order cone**:
  `rotatedSOCEquiv`, `rotatedSOC`, `rotatedSOC_def`, `mem_rotatedSOC_iff`, `convex_rotatedSOC`,
  `isClosed_rotatedSOC`, `mem_rotatedSOC_iff_posSemidef_matrix`, `self_dual_rotatedSOC`,
  `mem_rotatedSOC_of_forall_inner_nonneg`, `rotatedSOC_dual_eq` (pulled back from
  `ProperCone.rotatedSecondOrderCone ℝ`).
- **Bernstein basis and Bernstein coefficients**:
  `bernsteinPolynomial_mem_degreeLE`, `linearIndependent_bernsteinPolynomial_real'`,
  `linearIndependent_bernsteinPolynomial_real`, `bernsteinBasis`, `bernsteinCoeff`,
  `bernsteinCoeff_def`, `bernsteinCoeff_of_neg`, `bernsteinCoeff_of_gt`,
  `sum_bernsteinCoeff_smul`, `bernsteinCoeff_unique`, `bernsteinCoeff_sum_bernsteinPolynomial`,
  `bernsteinCoeffLinear`, `bernsteinCoeff_zero_eq_eval_zero`, `bernsteinCoeff_deg_eq_eval_one`,
  `bernsteinCoeff_flip`, `bernsteinPolynomial_three_zero`, `bernsteinPolynomial_three_one`,
  `bernsteinPolynomial_three_two`, `bernsteinPolynomial_three_three`,
  `cubic_eq_sum_bernsteinCoeff`.
- **Consecutive Bernstein quadratic identity, tridiagonal weights, and SOC membership**:
  `bernsteinM`, `bernsteinM_pos`, `bernsteinW`, `bernsteinW_pos`,
  `C_two_mul_bernsteinM_mul_bernsteinPolynomial`, `two_mul_bernsteinM_mul_bernsteinPolynomial`,
  `bernsteinPolynomial_mem_rotatedSOC`.
- **Interval subdivision and De Casteljau cubic operators**:
  `subdivLeft`, `subdivRight`, `subdivLeft_mem_degreeLE`, `subdivRight_mem_degreeLE`,
  `eval_subdivLeft_two_mul`, `eval_subdivRight_two_mul_sub_one`, `nonnegOn_Icc_iff_subdiv`,
  `deCasteljauLeft3`, `deCasteljauRight3`, `bernsteinCoeff_subdivLeft_three`,
  `bernsteinCoeff_subdivRight_three`, `subdivLeft_one_sub_two_X_sq`,
  `subdivRight_one_sub_two_X_sq`, `bernsteinCoeff_one_sub_two_X_sq`.

## Source correspondence

- Section 2.1 (`sections/preliminaries.tex`, Notation): `Polynomial.degreeLE ℝ d`,
  `nonnegPolyOnUnitInterval` (with Mathlib's lattice positive part `(·)⁺` for $x_+$).
- Section 2.2 (`sections/preliminaries.tex`, Definition of $\mathcal{Q}$, eqs. (3)–(4)):
  `rotatedSOCEquiv`, `rotatedSOC`, `convex_rotatedSOC`, `isClosed_rotatedSOC`,
  `mem_rotatedSOC_iff_posSemidef_matrix`, `self_dual_rotatedSOC`,
  `mem_rotatedSOC_of_forall_inner_nonneg`, `rotatedSOC_dual_eq`.
- Section 2.2 (`sections/preliminaries.tex`, Definitions of Bernstein basis and coefficients):
  `bernsteinBasis`, `bernsteinCoeff`, `sum_bernsteinCoeff_smul`, `bernsteinCoeff_unique`.
- Section 2.2 (`sections/preliminaries.tex`, eqs. (6)–(7)) and
  Section 4 (`sections/higher_degree.tex`): `bernsteinM`, `bernsteinW`,
  `two_mul_bernsteinM_mul_bernsteinPolynomial`, `bernsteinPolynomial_mem_rotatedSOC`.
- Section 2.2 (`sections/preliminaries.tex`, Subdivision method, eq. (8), and
  `tikz-plots/allquadplots.tex` Figure 1): `subdivLeft`, `subdivRight`, `deCasteljauLeft3`,
  `deCasteljauRight3`, `subdivLeft_one_sub_two_X_sq`, `subdivRight_one_sub_two_X_sq`,
  `bernsteinCoeff_one_sub_two_X_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2309_10675

/-! ### 1. Polynomial Space $\mathbb{R}_d[x]$ -/

/-- Membership in $\mathbb{R}_d[x]$ (`Polynomial.degreeLE ℝ d`) is equivalent to `p.natDegree ≤ d`
for every polynomial $p \in \mathbb{R}[X]$ (including $p = 0$). -/
theorem mem_degreeLE_iff_natDegree_le (d : ℕ) (p : ℝ[X]) :
    p ∈ Polynomial.degreeLE ℝ d ↔ p.natDegree ≤ d :=
  Polynomial.mem_degreeLE.trans Polynomial.natDegree_le_iff_degree_le.symm

/-- Linear equivalence between $\mathbb{R}_d[x]$ (`Polynomial.degreeLE ℝ d`) and `Fin (d + 1) → ℝ`
via monomial coefficients. -/
def degreeLEEquivFin (d : ℕ) : Polynomial.degreeLE ℝ d ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
  (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE.symm).trans
    (Polynomial.degreeLTEquiv ℝ (d + 1))

/-- The vector space $\mathbb{R}_d[x]$ has dimension $d + 1$ over $\mathbb{R}$. -/
theorem finrank_degreeLE_real (d : ℕ) :
    Module.finrank ℝ (Polynomial.degreeLE ℝ d) = d + 1 := by
  rw [(degreeLEEquivFin d).finrank_eq, Module.finrank_fin_fun]

/-- Set $\mathcal{P}_d^1$ of univariate real polynomials of degree at most $d$ that are
pointwise nonnegative on $[0, 1]$. -/
def nonnegPolyOnUnitInterval (d : ℕ) : Set ℝ[X] :=
  {p | p ∈ Polynomial.degreeLE ℝ d ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x}

/-- Definitional unfolding of `nonnegPolyOnUnitInterval`. -/
lemma nonnegPolyOnUnitInterval_def (d : ℕ) :
    nonnegPolyOnUnitInterval d =
      {p | p ∈ Polynomial.degreeLE ℝ d ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x} := by
  rfl

/-- Membership characterization for `nonnegPolyOnUnitInterval`. -/
@[simp, grind =]
theorem mem_nonnegPolyOnUnitInterval_iff {d : ℕ} {p : ℝ[X]} :
    p ∈ nonnegPolyOnUnitInterval d ↔
      p ∈ Polynomial.degreeLE ℝ d ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x := by
  rfl

/-! ### 2. Three-Dimensional Rotated Second-Order Cone $\mathcal{Q}$ -/

/-- Canonical continuous linear equivalence identifying $\mathbb{R} \times \mathbb{R} \times
\mathbb{R}$ with the Euclidean space `WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)` underlying
`ProperCone.rotatedSecondOrderCone ℝ`. -/
def rotatedSOCEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ WithLp.toLp 2 (WithLp.toLp 2 (v.1, v.2.1), v.2.2)
      invFun := fun z ↦ (z.fst.fst, z.fst.snd, z.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem rotatedSOCEquiv_apply (v : ℝ × ℝ × ℝ) :
    rotatedSOCEquiv v = WithLp.toLp 2 (WithLp.toLp 2 (v.1, v.2.1), v.2.2) := by
  rfl

@[simp]
theorem rotatedSOCEquiv_symm_apply (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :
    rotatedSOCEquiv.symm z = (z.fst.fst, z.fst.snd, z.snd) := by
  rfl

/-- The three-dimensional rotated second-order cone
$\mathcal{Q} = \{(x_0, x_1, x_2) \in \mathbb{R}_+ \times \mathbb{R}_+ \times \mathbb{R} \mid
x_2^2 \le 2 x_0 x_1\}$, realized as the preimage of `ProperCone.rotatedSecondOrderCone ℝ` under
`rotatedSOCEquiv`. -/
def rotatedSOC : Set (ℝ × ℝ × ℝ) :=
  rotatedSOCEquiv ⁻¹'
    (ProperCone.rotatedSecondOrderCone ℝ : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)))

/-- Definitional unfolding of `rotatedSOC` in terms of `ProperCone.rotatedSecondOrderCone ℝ`. -/
lemma rotatedSOC_def :
    rotatedSOC = rotatedSOCEquiv ⁻¹'
      (ProperCone.rotatedSecondOrderCone ℝ : Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))) := by
  rfl

/-- Equivalence between `rotatedSOC` membership in $\mathbb{R}^3$ and membership in
`ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff {v : ℝ × ℝ × ℝ} :
    rotatedSOCEquiv v ∈ ProperCone.rotatedSecondOrderCone ℝ ↔ v ∈ rotatedSOC := by
  rw [rotatedSOC_def]
  rfl

/-- Pointwise membership characterization of `rotatedSOC`. -/
@[simp, grind =]
theorem mem_rotatedSOC_iff {v : ℝ × ℝ × ℝ} :
    v ∈ rotatedSOC ↔ 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ v.2.2 ^ 2 ≤ 2 * v.1 * v.2.1 := by
  rw [← rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff,
    ProperCone.mem_rotatedSecondOrderCone_iff]
  simp [Real.norm_eq_abs, sq_abs]

/-- The origin belongs to the rotated second-order cone $\mathcal{Q}$. -/
theorem zero_mem_rotatedSOC : (0 : ℝ × ℝ × ℝ) ∈ rotatedSOC := by
  rw [← rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff, map_zero]
  exact (ProperCone.rotatedSecondOrderCone ℝ).zero_mem

/-- Nonnegative scalar multiples preserve membership in $\mathcal{Q}$. -/
theorem smul_mem_rotatedSOC {c : ℝ} (hc : 0 ≤ c) {v : ℝ × ℝ × ℝ} (hv : v ∈ rotatedSOC) :
    c • v ∈ rotatedSOC := by
  rw [← rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff, map_smul]
  exact Submodule.smul_mem (ProperCone.rotatedSecondOrderCone ℝ).toPointedCone
    (⟨c, hc⟩ : NNReal) (rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff.mpr hv)

/-- Swapping the first two coordinates preserves membership in $\mathcal{Q}$. -/
theorem swap_mem_rotatedSOC {x₀ x₁ x₂ : ℝ} (h : (x₀, x₁, x₂) ∈ rotatedSOC) :
    (x₁, x₀, x₂) ∈ rotatedSOC := by
  rcases mem_rotatedSOC_iff.mp h with ⟨h0, h1, h2⟩
  exact mem_rotatedSOC_iff.mpr ⟨h1, h0, by linarith⟩

/-- Negating the third coordinate preserves membership in $\mathcal{Q}$. -/
theorem neg_last_mem_rotatedSOC {x₀ x₁ x₂ : ℝ} (h : (x₀, x₁, x₂) ∈ rotatedSOC) :
    (x₀, x₁, -x₂) ∈ rotatedSOC := by
  rcases mem_rotatedSOC_iff.mp h with ⟨h0, h1, h2⟩
  exact mem_rotatedSOC_iff.mpr ⟨h0, h1, by simpa using h2⟩

/-- Addition preserves membership in the rotated second-order cone $\mathcal{Q}$. -/
theorem add_mem_rotatedSOC {u v : ℝ × ℝ × ℝ} (hu : u ∈ rotatedSOC) (hv : v ∈ rotatedSOC) :
    u + v ∈ rotatedSOC := by
  rw [← rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff, map_add]
  exact (ProperCone.rotatedSecondOrderCone ℝ).add_mem
    (rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff.mpr hu)
    (rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff.mpr hv)

/-- The rotated second-order cone $\mathcal{Q}$ is convex. -/
theorem convex_rotatedSOC : Convex ℝ rotatedSOC := by
  rw [rotatedSOC_def]
  exact (ProperCone.rotatedSecondOrderCone ℝ).convex.linear_preimage
    rotatedSOCEquiv.toLinearMap

/-- The rotated second-order cone $\mathcal{Q}$ is closed in $\mathbb{R}^3$. -/
theorem isClosed_rotatedSOC : IsClosed rotatedSOC := by
  rw [rotatedSOC_def]
  exact (ProperCone.rotatedSecondOrderCone ℝ).isClosed.preimage rotatedSOCEquiv.continuous

/-- Positive-semidefinite $2 \times 2$ matrix characterization of the rotated second-order cone:
$(x_0, x_1, x_2) \in \mathcal{Q}$ if and only if
$\begin{pmatrix} x_0 & x_2 / \sqrt{2} \\ x_2 / \sqrt{2} & x_1 \end{pmatrix}$ is positive
semidefinite. -/
theorem mem_rotatedSOC_iff_posSemidef_matrix {x₀ x₁ x₂ : ℝ} :
    (x₀, x₁, x₂) ∈ rotatedSOC ↔
      (Matrix.of ![![x₀, x₂ / Real.sqrt 2], ![x₂ / Real.sqrt 2, x₁]]).PosSemidef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![x₀, x₂ / Real.sqrt 2], ![x₂ / Real.sqrt 2, x₁]]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hquad : ∀ u : Fin 2 → ℝ,
      star u ⬝ᵥ (M *ᵥ u) =
        u 0 ^ 2 * x₀ + 2 * u 0 * u 1 * (x₂ / Real.sqrt 2) + u 1 ^ 2 * x₁ := fun u ↦ by
    simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [mem_rotatedSOC_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hx0, hx1, hx2⟩
    refine ⟨?_, fun u ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [hquad u]
      have hdiv_sq : (x₂ / Real.sqrt 2) ^ 2 ≤ x₀ * x₁ := by
        rw [div_pow, hsq2]
        linarith
      rcases eq_or_lt_of_le hx0 with rfl | hx0_pos
      · have hx2_zero : x₂ = 0 := by nlinarith [sq_nonneg x₂]
        rw [hx2_zero]
        simp only [zero_div, mul_zero, add_zero, zero_add]
        exact mul_nonneg (sq_nonneg _) hx1
      · have hprod_nn : 0 ≤ x₀ *
            (u 0 ^ 2 * x₀ + 2 * u 0 * u 1 * (x₂ / Real.sqrt 2) + u 1 ^ 2 * x₁) := by
          nlinarith [sq_nonneg (x₀ * u 0 + u 1 * (x₂ / Real.sqrt 2)),
            mul_nonneg (sq_nonneg (u 1)) (sub_nonneg.mpr hdiv_sq)]
        nlinarith
  · rintro ⟨_, hpos⟩
    have hx0 : 0 ≤ x₀ := by
      have h10 := hpos ![1, 0]
      rw [hquad] at h10
      simpa using h10
    have hx1 : 0 ≤ x₁ := by
      have h01 := hpos ![0, 1]
      rw [hquad] at h01
      simpa using h01
    refine ⟨hx0, hx1, ?_⟩
    rcases eq_or_lt_of_le hx0 with rfl | hx0_pos
    · by_contra hx2_lt
      have hx2_ne : x₂ ≠ 0 := by
        intro hx2_eq
        rw [hx2_eq] at hx2_lt
        norm_num at hx2_lt
      have htest := hpos ![-(x₁ + 1) * Real.sqrt 2 / (2 * x₂), 1]
      rw [hquad] at htest
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at htest
      have hsimp :
          (-(x₁ + 1) * Real.sqrt 2 / (2 * x₂)) ^ 2 * 0 +
              2 * (-(x₁ + 1) * Real.sqrt 2 / (2 * x₂)) * 1 * (x₂ / Real.sqrt 2) +
              1 ^ 2 * x₁ = -1 := by
        field_simp [hx2_ne, hsqrt2_pos.ne']
        ring
      linarith
    · have htest := hpos ![-(x₂ / Real.sqrt 2), x₀]
      rw [hquad] at htest
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at htest
      have hdet : 0 ≤ x₀ * x₁ - (x₂ / Real.sqrt 2) ^ 2 := by nlinarith
      rw [div_pow, hsq2] at hdet
      linarith

private lemma inner_rotatedSOCEquiv (x y : ℝ × ℝ × ℝ) :
    inner ℝ (rotatedSOCEquiv x) (rotatedSOCEquiv y) =
      x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 := by
  rw [rotatedSOCEquiv_apply, rotatedSOCEquiv_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- Self-duality inner-product nonnegativity on $\mathcal{Q}$: for any two points in
`rotatedSOC`, their standard Euclidean inner product in $\mathbb{R}^3$ is nonnegative. -/
theorem self_dual_rotatedSOC {x₀ x₁ x₂ y₀ y₁ y₂ : ℝ}
    (hx : (x₀, x₁, x₂) ∈ rotatedSOC) (hy : (y₀, y₁, y₂) ∈ rotatedSOC) :
    0 ≤ x₀ * y₀ + x₁ * y₁ + x₂ * y₂ := by
  rw [← inner_rotatedSOCEquiv (x₀, x₁, x₂) (y₀, y₁, y₂)]
  exact (ProperCone.isSelfDual_rotatedSecondOrderCone (E := ℝ)).mem_iff_forall_inner_nonneg.mp
    (rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff.mpr hx) _
    (rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff.mpr hy)

/-- Converse direction of self-duality of $\mathcal{Q}$: any point whose Euclidean inner product
with every element of `rotatedSOC` is nonnegative belongs to `rotatedSOC`. -/
theorem mem_rotatedSOC_of_forall_inner_nonneg {x : ℝ × ℝ × ℝ}
    (h : ∀ y ∈ rotatedSOC, 0 ≤ x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2) :
    x ∈ rotatedSOC := by
  rw [← rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff,
    (ProperCone.isSelfDual_rotatedSecondOrderCone (E := ℝ)).mem_iff_forall_inner_nonneg]
  intro w hw
  obtain ⟨y, rfl⟩ := rotatedSOCEquiv.surjective w
  rw [inner_rotatedSOCEquiv]
  exact h y (rotatedSOCEquiv_mem_rotatedSecondOrderCone_iff.mp hw)

/-- Full self-duality identity $\mathcal{Q}^* = \mathcal{Q}$ in $\mathbb{R}^3$. -/
theorem rotatedSOC_dual_eq :
    {x : ℝ × ℝ × ℝ | ∀ y ∈ rotatedSOC, 0 ≤ x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2} =
      rotatedSOC := by
  ext x
  exact ⟨mem_rotatedSOC_of_forall_inner_nonneg, fun hx y hy ↦ self_dual_rotatedSOC hx hy⟩

/-! ### 3. Bernstein Basis and Bernstein Coefficients on $\mathbb{R}_d[x]$ -/

/-- Every Bernstein polynomial $b_{d, i}(X)$ has degree at most $d$, hence lies in
`Polynomial.degreeLE ℝ d`. -/
theorem bernsteinPolynomial_mem_degreeLE (d i : ℕ) :
    bernsteinPolynomial ℝ d i ∈ Polynomial.degreeLE ℝ d := by
  rw [mem_degreeLE_iff_natDegree_le]
  by_cases hi : i ≤ d
  · rw [bernsteinPolynomial]
    have h1 : ((d.choose i : ℝ[X]) * X ^ i).natDegree ≤ i :=
      Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_natCast])
    have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      have hle := Polynomial.natDegree_add_le (1 : ℝ[X]) (-X)
      simp [sub_eq_add_neg] at hle ⊢
    have h2 : ((1 - X : ℝ[X]) ^ (d - i)).natDegree ≤ d - i :=
      Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left (d - i) h1X).trans (Nat.mul_one _).le)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hi), Polynomial.natDegree_zero]
    exact Nat.zero_le d

/-- Linear independence over $\mathbb{R}$ of the degree-$d$ Bernstein polynomials
$\{b_{d, i}\}_{i=0}^d$ inside $\mathbb{R}[X]$. -/
theorem linearIndependent_bernsteinPolynomial_real' (d : ℕ) :
    LinearIndependent ℝ (fun i : Fin (d + 1) ↦ bernsteinPolynomial ℝ d i.1) := by
  have hiter : ∀ (m : ℕ) (p : ℝ[X]),
      (((Polynomial.derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ m) p) = Polynomial.derivative^[m] p :=
    fun m p ↦ by
      induction m generalizing p with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, ihm, Function.iterate_succ_apply']
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices hall : ∀ k : ℕ, (hk : k ≤ d) → g ⟨k, Nat.lt_succ_of_le hk⟩ = 0 from
    hall i.1 (Nat.lt_succ_iff.mp i.2)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hD0 :
        ((((Polynomial.derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ k)
          (∑ j : Fin (d + 1), g j • bernsteinPolynomial ℝ d j.1))).eval 0 = 0 := by
      rw [hg, map_zero, Polynomial.eval_zero]
    rw [map_sum, Polynomial.eval_finsetSum] at hD0
    have hsingle :
        ∑ j : Fin (d + 1),
            (((Polynomial.derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ k)
              (g j • bernsteinPolynomial ℝ d j.1)).eval 0 =
          g ⟨k, Nat.lt_succ_of_le hk⟩ *
            (Polynomial.derivative^[k] (bernsteinPolynomial ℝ d k)).eval 0 := by
      rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
      · rw [map_smul, hiter, Polynomial.eval_smul, smul_eq_mul]
      · intro j _ hjk
        rw [map_smul, hiter, Polynomial.eval_smul, smul_eq_mul]
        rcases lt_trichotomy j.1 k with hlt | heq | hgt
        · have hj0 : g j = 0 := ih j.1 hlt (by omega)
          rw [hj0, zero_mul]
        · exact absurd (Fin.ext heq) hjk
        · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ d hgt, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsingle] at hD0
    exact (mul_eq_zero.mp hD0).resolve_right
      (bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ d k hk)

/-- Linear independence over $\mathbb{R}$ of the Bernstein polynomials inside the submodule
`Polynomial.degreeLE ℝ d`. -/
theorem linearIndependent_bernsteinPolynomial_real (d : ℕ) :
    LinearIndependent ℝ
      (fun i : Fin (d + 1) ↦
        (⟨bernsteinPolynomial ℝ d i.1, bernsteinPolynomial_mem_degreeLE d i.1⟩ :
          Polynomial.degreeLE ℝ d)) := by
  have hinj := (Polynomial.degreeLE ℝ d).injective_subtype
  exact (LinearMap.linearIndependent_iff (Polynomial.degreeLE ℝ d).subtype
    (LinearMap.ker_eq_bot.mpr hinj)).mp (linearIndependent_bernsteinPolynomial_real' d)

/-- The $\mathbb{R}$-basis $\{b_{d, i}\}_{i=0}^d$ of `Polynomial.degreeLE ℝ d`. -/
def bernsteinBasis (d : ℕ) : Module.Basis (Fin (d + 1)) ℝ (Polynomial.degreeLE ℝ d) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_bernsteinPolynomial_real d)
    (by rw [Fintype.card_fin, finrank_degreeLE_real])

/-- Evaluation of `bernsteinBasis d` at index `i : Fin (d + 1)` in the subtype
`Polynomial.degreeLE ℝ d`. -/
@[simp, grind =] theorem bernsteinBasis_apply (d : ℕ) (i : Fin (d + 1)) :
    bernsteinBasis d i = ⟨bernsteinPolynomial ℝ d i.1, bernsteinPolynomial_mem_degreeLE d i.1⟩ := by
  simp [bernsteinBasis]

/-- Coercion to $\mathbb{R}[X]$ of the $i$th vector of `bernsteinBasis d`. -/
@[grind =] theorem bernsteinBasis_coe_apply (d : ℕ) (i : Fin (d + 1)) :
    (bernsteinBasis d i : ℝ[X]) = bernsteinPolynomial ℝ d i.1 := by simp [bernsteinBasis]

/-- Integer-indexed degree-$d$ Bernstein coefficient $p_i$ of $p \in \mathbb{R}[X]$: returns the
unique coordinate in `bernsteinBasis d` when `p.natDegree ≤ d` and $0 \le i \le d$, and $0$
when $i < 0$, $i > d$, or $\deg(p) > d$. -/
def bernsteinCoeff (d : ℕ) (p : ℝ[X]) (i : ℤ) : ℝ :=
  if hp : p.natDegree ≤ d then
    if hi : 0 ≤ i ∧ i ≤ d then
      (bernsteinBasis d).repr ⟨p, (mem_degreeLE_iff_natDegree_le d p).mpr hp⟩ ⟨i.toNat, by omega⟩
    else 0
  else 0

/-- Definitional unfolding of `bernsteinCoeff`. -/
lemma bernsteinCoeff_def (d : ℕ) (p : ℝ[X]) (i : ℤ) : bernsteinCoeff d p i =
    if hp : p.natDegree ≤ d then
      if hi : 0 ≤ i ∧ i ≤ d then
        (bernsteinBasis d).repr ⟨p, (mem_degreeLE_iff_natDegree_le d p).mpr hp⟩ ⟨i.toNat, by omega⟩
      else 0
    else 0 := by rfl

/-- For $p \in \mathbb{R}_d[x]$ and $0 \le i \le d$, `bernsteinCoeff d p i` equals the coordinate
of $p$ in `bernsteinBasis d`. -/
theorem bernsteinCoeff_of_mem_degreeLE {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d)
    {i : ℤ} (hi0 : 0 ≤ i) (hid : i ≤ d) :
    bernsteinCoeff d p i = (bernsteinBasis d).repr ⟨p, hp⟩ ⟨i.toNat, by omega⟩ := by
  have hdeg : p.natDegree ≤ d := (mem_degreeLE_iff_natDegree_le d p).mp hp
  rw [bernsteinCoeff_def]; split_ifs <;> first | omega | rfl

/-- Coordinate formula for `bernsteinCoeff` at `i : Fin (d + 1)`. -/
theorem bernsteinCoeff_fin {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d)
    (i : Fin (d + 1)) : bernsteinCoeff d p i.1 = (bernsteinBasis d).repr ⟨p, hp⟩ i := by
  rw [bernsteinCoeff_of_mem_degreeLE hp (Int.natCast_nonneg i.1) (by omega)]; congr 1

/-- For negative integer indices $i < 0$, `bernsteinCoeff d p i = 0`. -/
@[simp, grind =] theorem bernsteinCoeff_of_neg (d : ℕ) (p : ℝ[X]) {i : ℤ} (hi : i < 0) :
    bernsteinCoeff d p i = 0 := by rw [bernsteinCoeff_def]; split_ifs <;> first | omega | rfl

/-- For indices $i > d$, `bernsteinCoeff d p i = 0`. -/
@[simp, grind =] theorem bernsteinCoeff_of_gt (d : ℕ) (p : ℝ[X]) {i : ℤ} (hi : (d : ℤ) < i) :
    bernsteinCoeff d p i = 0 := by rw [bernsteinCoeff_def]; split_ifs <;> first | omega | rfl

/-- Outside `Polynomial.degreeLE ℝ d`, `bernsteinCoeff d p i` returns `0`. -/
theorem bernsteinCoeff_of_not_mem_degreeLE {d : ℕ} {p : ℝ[X]}
    (hp : p ∉ Polynomial.degreeLE ℝ d) (i : ℤ) : bernsteinCoeff d p i = 0 := by
  have hdeg : ¬p.natDegree ≤ d := fun h ↦ hp ((mem_degreeLE_iff_natDegree_le d p).mpr h)
  rw [bernsteinCoeff_def]; split_ifs; rfl

/-- Expansion of any $p \in \mathbb{R}_d[x]$ in the degree-$d$ Bernstein basis indexed by
`Fin (d + 1)`. -/
theorem sum_bernsteinCoeff_smul {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    p = ∑ i : Fin (d + 1), bernsteinCoeff d p i.1 • bernsteinPolynomial ℝ d i.1 := by
  have hval := congrArg (Polynomial.degreeLE ℝ d).subtype ((bernsteinBasis d).sum_repr ⟨p, hp⟩)
  simp only [map_sum, map_smul, Submodule.coe_subtype, bernsteinBasis_coe_apply] at hval
  exact hval.symm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [bernsteinCoeff_fin hp i])

/-- Expansion of any $p \in \mathbb{R}_d[x]$ in the degree-$d$ Bernstein basis over
`Finset.range (d + 1)`. -/
theorem sum_range_bernsteinCoeff_smul {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    p = ∑ i ∈ Finset.range (d + 1), bernsteinCoeff d p i • bernsteinPolynomial ℝ d i := by
  rw [← Fin.sum_univ_eq_sum_range]; exact sum_bernsteinCoeff_smul hp

/-- Pointwise evaluation of $p \in \mathbb{R}_d[x]$ from its Bernstein coefficients. -/
theorem eval_eq_sum_bernsteinCoeff {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) (x : ℝ) :
    p.eval x =
      ∑ i : Fin (d + 1), bernsteinCoeff d p i.1 * (bernsteinPolynomial ℝ d i.1).eval x := by
  conv_lhs => rw [sum_bernsteinCoeff_smul hp]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_smul]
private lemma sum_smul_bernsteinPolynomial_mem_degreeLE (d : ℕ) (c : Fin (d + 1) → ℝ) :
    (∑ i : Fin (d + 1), c i • bernsteinPolynomial ℝ d i.1) ∈ Polynomial.degreeLE ℝ d :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (bernsteinPolynomial_mem_degreeLE d i.1)
/-- Uniqueness of Bernstein expansions: if two coefficient vectors give the same polynomial, they
are equal. -/
theorem eq_of_sum_bernsteinPolynomial_eq {d : ℕ} {c₁ c₂ : Fin (d + 1) → ℝ}
    (h : ∑ i : Fin (d + 1), c₁ i • bernsteinPolynomial ℝ d i.1 =
      ∑ i : Fin (d + 1), c₂ i • bernsteinPolynomial ℝ d i.1) : c₁ = c₂ := by
  have hsub : ∑ i : Fin (d + 1), (c₁ i - c₂ i) • bernsteinPolynomial ℝ d i.1 = 0 := by
    simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, h, sub_self]
  ext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (linearIndependent_bernsteinPolynomial_real' d) (fun j ↦ c₁ j - c₂ j) hsub i)
/-- Extracting the $j$th Bernstein coefficient of $\sum_{i=0}^d c_i b_{d, i}$ recovers $c_j$. -/
@[simp] theorem bernsteinCoeff_sum_bernsteinPolynomial (d : ℕ) (c : Fin (d + 1) → ℝ)
    (j : Fin (d + 1)) :
    bernsteinCoeff d (∑ i : Fin (d + 1), c i • bernsteinPolynomial ℝ d i.1) j.1 = c j := by
  let p := ∑ i : Fin (d + 1), c i • bernsteinPolynomial ℝ d i.1
  have hp : p ∈ Polynomial.degreeLE ℝ d := sum_smul_bernsteinPolynomial_mem_degreeLE d c
  exact congrFun (eq_of_sum_bernsteinPolynomial_eq (d := d)
    (c₁ := fun i ↦ bernsteinCoeff d p i.1) (c₂ := c) (sum_bernsteinCoeff_smul hp).symm) j
/-- Range-indexed form of `bernsteinCoeff_sum_bernsteinPolynomial` for $j \le d$. -/
theorem bernsteinCoeff_sum_range_bernsteinPolynomial (d : ℕ) (c : ℕ → ℝ) {j : ℕ} (hj : j ≤ d) :
    bernsteinCoeff d (∑ i ∈ Finset.range (d + 1), c i • bernsteinPolynomial ℝ d i) j = c j := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ c i • bernsteinPolynomial ℝ d i)]
  simpa using bernsteinCoeff_sum_bernsteinPolynomial d (fun i : Fin (d + 1) ↦ c i.1)
    ⟨j, Nat.lt_succ_of_le hj⟩
/-- Uniqueness of Bernstein coefficients: if $p = \sum_{i=0}^d c_i b_{d, i}$, then
`bernsteinCoeff d p i = c i` for every `i : Fin (d + 1)`. -/
theorem bernsteinCoeff_unique {d : ℕ} {p : ℝ[X]} {c : Fin (d + 1) → ℝ}
    (hp : p = ∑ i : Fin (d + 1), c i • bernsteinPolynomial ℝ d i.1) (i : Fin (d + 1)) :
    bernsteinCoeff d p i.1 = c i := by rw [hp, bernsteinCoeff_sum_bernsteinPolynomial]
/-- Kronecker-delta Bernstein coefficients of a single basis polynomial $b_{d, i}$ ($i \le d$). -/
@[simp, grind =] theorem bernsteinCoeff_bernsteinPolynomial (d : ℕ) {i : ℕ} (hi : i ≤ d) (j : ℤ) :
    bernsteinCoeff d (bernsteinPolynomial ℝ d i) j = if (i : ℤ) = j then 1 else 0 := by
  rcases lt_or_ge j 0 with hj0 | hj0
  · rw [bernsteinCoeff_of_neg d _ hj0, eq_comm, ite_eq_right_iff]; omega
  · rcases lt_or_ge (d : ℤ) j with hjd | hjd
    · rw [bernsteinCoeff_of_gt d _ hjd, eq_comm, ite_eq_right_iff]; omega
    · let i' : Fin (d + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      let j' : Fin (d + 1) := ⟨j.toNat, by omega⟩
      have hbasis : bernsteinPolynomial ℝ d i =
          ∑ k : Fin (d + 1), (if k = i' then (1 : ℝ) else 0) • bernsteinPolynomial ℝ d k.1 := by
        simp [i']
      rw [show j = (j'.1 : ℤ) by dsimp [j']; omega, hbasis, bernsteinCoeff_sum_bernsteinPolynomial]
      by_cases hkj : i = j'.1
      · simp [show j' = i' from Fin.ext hkj.symm, hkj]
      · simp [show j' ≠ i' from fun h ↦ hkj (congrArg Fin.val h).symm,
          show (i : ℤ) ≠ (j'.1 : ℤ) by exact_mod_cast hkj]

/-- Bundled $\mathbb{R}$-linear coordinate functional on `Polynomial.degreeLE ℝ d` sending $p$ to
its $j$th Bernstein coefficient ($0$ when $j < 0$ or $j > d$). -/
def bernsteinCoeffLinear (d : ℕ) (j : ℤ) : Polynomial.degreeLE ℝ d →ₗ[ℝ] ℝ :=
  if hj : 0 ≤ j ∧ j ≤ d then
    (Finsupp.lapply (R := ℝ) (⟨j.toNat, by omega⟩ : Fin (d + 1))).comp
      (bernsteinBasis d).repr.toLinearMap
  else 0

/-- Agreement of `bernsteinCoeffLinear d j` with `bernsteinCoeff d p.1 j` for all
$p \in \mathbb{R}_d[x]$ and $j \in \mathbb{Z}$. -/
@[simp, grind =] theorem bernsteinCoeffLinear_apply (d : ℕ) (j : ℤ) (p : Polynomial.degreeLE ℝ d) :
    bernsteinCoeffLinear d j p = bernsteinCoeff d p.1 j := by
  rw [bernsteinCoeffLinear]; split_ifs with hj
  · rw [bernsteinCoeff_of_mem_degreeLE p.2 hj.1 hj.2]; rfl
  · push Not at hj; rcases lt_or_ge j 0 with hj0 | hj0
    · simp [bernsteinCoeff_of_neg d p.1 hj0]
    · simp [bernsteinCoeff_of_gt d p.1 (hj hj0)]

/-- All Bernstein coefficients of the zero polynomial vanish. -/
@[simp, grind =] theorem bernsteinCoeff_zero (d : ℕ) (j : ℤ) : bernsteinCoeff d 0 j = 0 := by
  simpa using (bernsteinCoeffLinear d j).map_zero

/-- Additivity of `bernsteinCoeff` on `Polynomial.degreeLE ℝ d`. -/
theorem bernsteinCoeff_add {d : ℕ} {p q : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d)
    (hq : q ∈ Polynomial.degreeLE ℝ d) (j : ℤ) :
    bernsteinCoeff d (p + q) j = bernsteinCoeff d p j + bernsteinCoeff d q j := by
  simpa using (bernsteinCoeffLinear d j).map_add ⟨p, hp⟩ ⟨q, hq⟩

/-- Scalar-multiplication linearity of `bernsteinCoeff` on `Polynomial.degreeLE ℝ d`. -/
theorem bernsteinCoeff_smul {d : ℕ} (a : ℝ) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) (j : ℤ) :
    bernsteinCoeff d (a • p) j = a * bernsteinCoeff d p j := by
  simpa using (bernsteinCoeffLinear d j).map_smul a ⟨p, hp⟩

/-- Constant-polynomial multiplication linearity of `bernsteinCoeff` on
`Polynomial.degreeLE ℝ d`. -/
theorem bernsteinCoeff_C_mul {d : ℕ} (a : ℝ) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d)
    (j : ℤ) : bernsteinCoeff d (Polynomial.C a * p) j = a * bernsteinCoeff d p j := by
  rw [← Polynomial.smul_eq_C_mul]; exact bernsteinCoeff_smul a hp j
/-- Negation linearity of `bernsteinCoeff` on `Polynomial.degreeLE ℝ d`. -/
theorem bernsteinCoeff_neg {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) (j : ℤ) :
    bernsteinCoeff d (-p) j = -bernsteinCoeff d p j := by
  simpa using (bernsteinCoeffLinear d j).map_neg ⟨p, hp⟩
/-- Subtraction linearity of `bernsteinCoeff` on `Polynomial.degreeLE ℝ d`. -/
theorem bernsteinCoeff_sub {d : ℕ} {p q : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d)
    (hq : q ∈ Polynomial.degreeLE ℝ d) (j : ℤ) :
    bernsteinCoeff d (p - q) j = bernsteinCoeff d p j - bernsteinCoeff d q j := by
  simpa using (bernsteinCoeffLinear d j).map_sub ⟨p, hp⟩ ⟨q, hq⟩

/-- Finite-sum linearity of `bernsteinCoeff` when every summand belongs to
`Polynomial.degreeLE ℝ d`. -/
theorem bernsteinCoeff_sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ k ∈ s, f k ∈ Polynomial.degreeLE ℝ d) (j : ℤ) :
    bernsteinCoeff d (∑ k ∈ s, f k) j = ∑ k ∈ s, bernsteinCoeff d (f k) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ∈ Polynomial.degreeLE ℝ d := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ k ∈ s, f k ∈ Polynomial.degreeLE ℝ d :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, bernsteinCoeff_add hfa (Submodule.sum_mem _ hfs) j,
      ih hfs, Finset.sum_insert ha]

/-- Every Bernstein coefficient of the constant polynomial $1$ in range $0 \le j \le d$ is $1$. -/
@[simp, grind =] theorem bernsteinCoeff_one (d : ℕ) {j : ℤ} (hj0 : 0 ≤ j) (hjd : j ≤ d) :
    bernsteinCoeff d 1 j = 1 := by
  have hone : (1 : ℝ[X]) = ∑ i : Fin (d + 1), (1 : ℝ) • bernsteinPolynomial ℝ d i.1 := by
    simp only [one_smul, Fin.sum_univ_eq_sum_range (bernsteinPolynomial ℝ d),
      bernsteinPolynomial.sum]
  let j' : Fin (d + 1) := ⟨j.toNat, by omega⟩
  rw [show j = (j'.1 : ℤ) by dsimp [j']; omega, bernsteinCoeff_unique hone j']

/-- Every Bernstein coefficient of `Polynomial.C a` in range $0 \le j \le d$ equals $a$. -/
@[simp, grind =] theorem bernsteinCoeff_C (d : ℕ) (a : ℝ) {j : ℤ} (hj0 : 0 ≤ j) (hjd : j ≤ d) :
    bernsteinCoeff d (Polynomial.C a) j = a := by
  have h1 : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ d := by
    rw [mem_degreeLE_iff_natDegree_le, Polynomial.natDegree_one]; exact Nat.zero_le d
  rw [show Polynomial.C a = a • (1 : ℝ[X]) by simp [Polynomial.smul_eq_C_mul],
    bernsteinCoeff_smul a h1 j, bernsteinCoeff_one d hj0 hjd, mul_one]

/-- The initial Bernstein coefficient $p_0$ equals $p(0)$ for $p \in \mathbb{R}_d[x]$. -/
theorem bernsteinCoeff_zero_eq_eval_zero {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    bernsteinCoeff d p 0 = p.eval 0 := by
  rw [eval_eq_sum_bernsteinCoeff hp 0, Finset.sum_eq_single ⟨0, Nat.succ_pos d⟩]
  · simp [bernsteinPolynomial.eval_at_0]
  · intro i _ hi; simp [bernsteinPolynomial.eval_at_0, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The terminal Bernstein coefficient $p_d$ equals $p(1)$ for $p \in \mathbb{R}_d[x]$. -/
theorem bernsteinCoeff_deg_eq_eval_one {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    bernsteinCoeff d p d = p.eval 1 := by
  rw [eval_eq_sum_bernsteinCoeff hp 1, Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
  · simp [bernsteinPolynomial.eval_at_1]
  · intro i _ hi; simp [bernsteinPolynomial.eval_at_1, show i.1 ≠ d from fun h ↦ hi (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Composing a polynomial $p \in \mathbb{R}_d[x]$ with $1 - X$ preserves degree $\le d$. -/
theorem comp_one_sub_X_mem_degreeLE {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    p.comp (1 - X) ∈ Polynomial.degreeLE ℝ d := by
  rw [mem_degreeLE_iff_natDegree_le] at hp ⊢
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := by
    have hle := Polynomial.natDegree_add_le (1 : ℝ[X]) (-X); simp [sub_eq_add_neg] at hle ⊢
  exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left p.natDegree h1X).trans (by omega))

/-- Reversing the interval via $p(1 - X)$ reverses the Bernstein coefficients: the $i$th
Bernstein coefficient of `p.comp (1 - X)` is $p_{d - i}$ for every $i \in \mathbb{Z}$. -/
theorem bernsteinCoeff_flip {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) (i : ℤ) :
    bernsteinCoeff d (p.comp (1 - X)) i = bernsteinCoeff d p ((d : ℤ) - i) := by
  rcases lt_or_ge i 0 with hi0 | hi0
  · rw [bernsteinCoeff_of_neg d _ hi0, bernsteinCoeff_of_gt d p (by omega)]
  · rcases lt_or_ge (d : ℤ) i with hid | hid
    · rw [bernsteinCoeff_of_gt d _ hid, bernsteinCoeff_of_neg d p (by omega)]
    · have hcomp : p.comp (1 - X) =
          ∑ j : Fin (d + 1), bernsteinCoeff d p ((d : ℤ) - j.1) • bernsteinPolynomial ℝ d j.1 := by
        conv_lhs => rw [sum_bernsteinCoeff_smul hp]
        rw [Polynomial.sum_comp]; simp_rw [Polynomial.smul_comp]; rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
        rw [show (Fin.revPerm j).1 = d - j.1 by simp only [Fin.revPerm_apply, Fin.val_rev]; omega,
          bernsteinPolynomial.flip ℝ d (d - j.1) (Nat.sub_le d j.1),
          Nat.sub_sub_self hj, Int.ofNat_sub hj]
      let i' : Fin (d + 1) := ⟨i.toNat, by omega⟩
      rw [show i = (i'.1 : ℤ) by dsimp [i']; omega, bernsteinCoeff_unique hcomp i']

/-- Natural-number index form of `bernsteinCoeff_flip` for $i \le d$. -/
theorem bernsteinCoeff_flip_nat {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d)
    {i : ℕ} (hi : i ≤ d) :
    bernsteinCoeff d (p.comp (1 - X)) i = bernsteinCoeff d p (d - i : ℕ) := by
  rw [bernsteinCoeff_flip hp i, Int.ofNat_sub hi]

/-- If all Bernstein coefficients of $p \in \mathbb{R}_d[x]$ are nonnegative, then $p \in
\mathcal{P}_d^1$ (the nonnegative Bernstein sufficient condition $\mathcal{NB}_d^1 \subseteq
\mathcal{P}_d^1$). -/
theorem mem_nonnegPolyOnUnitInterval_of_bernsteinCoeff_nonneg {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ d) (hcoeff : ∀ i : Fin (d + 1), 0 ≤ bernsteinCoeff d p i.1) :
    p ∈ nonnegPolyOnUnitInterval d := by
  refine mem_nonnegPolyOnUnitInterval_iff.mpr ⟨hp, fun x hx ↦ ?_⟩
  rw [eval_eq_sum_bernsteinCoeff hp x]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hcoeff i) (Polynomial.bernsteinPolynomial_eval_nonneg hx.1 hx.2)

/-- Explicit cubic Bernstein polynomial $b_{3, 0}(X) = (1 - X)^3$. -/
theorem bernsteinPolynomial_three_zero : bernsteinPolynomial ℝ 3 0 = (1 - X) ^ 3 := by
  simp [bernsteinPolynomial]

/-- Explicit cubic Bernstein polynomial $b_{3, 1}(X) = 3 X (1 - X)^2$. -/
theorem bernsteinPolynomial_three_one : bernsteinPolynomial ℝ 3 1 = 3 * X * (1 - X) ^ 2 := by
  simp only [bernsteinPolynomial, Nat.choose_one_right, Nat.cast_ofNat, pow_one]

/-- Explicit cubic Bernstein polynomial $b_{3, 2}(X) = 3 X^2 (1 - X)$. -/
theorem bernsteinPolynomial_three_two : bernsteinPolynomial ℝ 3 2 = 3 * X ^ 2 * (1 - X) := by
  have hch : (3 : ℕ).choose 2 = 3 := rfl
  simp only [bernsteinPolynomial, hch, Nat.cast_ofNat, Nat.reduceSub, pow_one]

/-- Explicit cubic Bernstein polynomial $b_{3, 3}(X) = X^3$. -/
theorem bernsteinPolynomial_three_three : bernsteinPolynomial ℝ 3 3 = X ^ 3 := by
  simp [bernsteinPolynomial]

/-- Explicit cubic expansion $p(X) = p_0 (1 - X)^3 + 3 p_1 X (1 - X)^2 + 3 p_2 X^2 (1 - X) +
p_3 X^3$ for any $p \in \mathbb{R}_3[x]$. -/
theorem cubic_eq_sum_bernsteinCoeff {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    p = Polynomial.C (bernsteinCoeff 3 p 0) * (1 - X) ^ 3 +
        Polynomial.C (bernsteinCoeff 3 p 1) * (3 * X * (1 - X) ^ 2) +
        Polynomial.C (bernsteinCoeff 3 p 2) * (3 * X ^ 2 * (1 - X)) +
        Polynomial.C (bernsteinCoeff 3 p 3) * X ^ 3 := by
  conv_lhs => rw [sum_bernsteinCoeff_smul hp]
  rw [Fin.sum_univ_four]
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, bernsteinPolynomial_three_zero, bernsteinPolynomial_three_one,
    bernsteinPolynomial_three_two, bernsteinPolynomial_three_three, Polynomial.smul_eq_C_mul]

/-! ### 4. Consecutive Bernstein Identity and Rotated Second-Order Cone Membership -/

/-- Consecutive Bernstein scaling constant
$m_{d, i} = \frac{1}{2} \frac{(i + 1)(d - i + 1)}{i (d - i)}$ for degree $d$ and index $i$. -/
def bernsteinM (d i : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (((i + 1 : ℝ) * (d - i + 1 : ℝ)) / ((i : ℝ) * (d - i : ℝ)))

/-- Definitional unfolding of `bernsteinM`. -/
lemma bernsteinM_def (d i : ℕ) : bernsteinM d i =
    (1 / 2 : ℝ) * (((i + 1 : ℝ) * (d - i + 1 : ℝ)) / ((i : ℝ) * (d - i : ℝ))) := by rfl

/-- Strict positivity $m_{d, i} > 0$ for interior indices $1 \le i \le d - 1$. -/
theorem bernsteinM_pos {d i : ℕ} (hi1 : 1 ≤ i) (hid : i + 1 ≤ d) : 0 < bernsteinM d i := by
  rw [bernsteinM_def]
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdi_pos : (0 : ℝ) < (d : ℝ) - (i : ℝ) := by
    have hlt : (i : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (by omega); linarith
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  have hdi1_pos : (0 : ℝ) < (d : ℝ) - (i : ℝ) + 1 := by linarith
  positivity

/-- Reflection symmetry $m_{d, d - i} = m_{d, i}$ for $i \le d$. -/
theorem bernsteinM_sub {d i : ℕ} (hi : i ≤ d) : bernsteinM d (d - i) = bernsteinM d i := by
  rw [bernsteinM_def, bernsteinM_def, Nat.cast_sub hi]
  rw [show (d : ℝ) - ((d : ℝ) - (i : ℝ)) = (i : ℝ) by ring]; ring

/-- For cubic polynomials ($d = 3$), $m_{3, 1} = \frac{3}{2}$. -/
@[simp] theorem bernsteinM_three_one : bernsteinM 3 1 = 3 / 2 := by norm_num [bernsteinM_def]

/-- For cubic polynomials ($d = 3$), $m_{3, 2} = \frac{3}{2}$. -/
@[simp] theorem bernsteinM_three_two : bernsteinM 3 2 = 3 / 2 := by norm_num [bernsteinM_def]

/-- Tridiagonal Bernstein weight $w_{d, i}$: equals $\frac{1}{2}$ for interior indices
$1 < i < d - 1$ and $1$ otherwise. -/
def bernsteinW (d : ℕ) (i : ℤ) : ℝ :=
  if 1 < i ∧ i < (d : ℤ) - 1 then (1 / 2 : ℝ) else 1

/-- Definitional unfolding of `bernsteinW`. -/
lemma bernsteinW_def (d : ℕ) (i : ℤ) :
    bernsteinW d i = if 1 < i ∧ i < (d : ℤ) - 1 then (1 / 2 : ℝ) else 1 := by rfl

/-- Strict positivity $w_{d, i} > 0$ of every tridiagonal Bernstein weight. -/
theorem bernsteinW_pos (d : ℕ) (i : ℤ) : 0 < bernsteinW d i := by
  rw [bernsteinW_def]; split_ifs <;> norm_num

private lemma two_mul_bernsteinM_choose_eq {d i : ℕ} (hi1 : 1 ≤ i) (hid : i + 1 ≤ d) :
    2 * bernsteinM d i * (d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ) =
      (d.choose i : ℝ) ^ 2 := by
  have hch1_nat := Nat.choose_succ_right_eq d (i - 1)
  rw [Nat.sub_add_cancel hi1, show d - (i - 1) = d - i + 1 by omega] at hch1_nat
  have hch2_nat := Nat.choose_succ_right_eq d i
  have hch1 : (d.choose i : ℝ) * (i : ℝ) = (d.choose (i - 1) : ℝ) * ((d : ℝ) - (i : ℝ) + 1) := by
    have hcast : ((d.choose i * i : ℕ) : ℝ) =
      ((d.choose (i - 1) * (d - i + 1) : ℕ) : ℝ) := congrArg Nat.cast hch1_nat
    push_cast [Nat.cast_sub (by omega : i ≤ d)] at hcast; exact hcast
  have hch2 : (d.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (d.choose i : ℝ) * ((d : ℝ) - (i : ℝ)) := by
    have hcast : ((d.choose (i + 1) * (i + 1) : ℕ) : ℝ) =
      ((d.choose i * (d - i) : ℕ) : ℝ) := congrArg Nat.cast hch2_nat
    push_cast [Nat.cast_sub (by omega : i ≤ d)] at hcast; exact hcast
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdi_ne : (d : ℝ) - (i : ℝ) ≠ 0 := by
    have hlt : (i : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (by omega); linarith
  rw [bernsteinM_def]; apply mul_right_cancel₀ (mul_ne_zero hi_ne hdi_ne)
  have hlhs :
      2 * (1 / 2 * (((i : ℝ) + 1) * ((d : ℝ) - (i : ℝ) + 1) / ((i : ℝ) * ((d : ℝ) - (i : ℝ))))) *
          (d.choose (i - 1) : ℝ) * (d.choose (i + 1) : ℝ) * ((i : ℝ) * ((d : ℝ) - (i : ℝ))) =
        ((d.choose (i - 1) : ℝ) * ((d : ℝ) - (i : ℝ) + 1)) *
          ((d.choose (i + 1) : ℝ) * ((i : ℝ) + 1)) := by field_simp [hi_ne, hdi_ne]
  rw [hlhs, ← hch1, hch2]; ring

/-- Polynomial-level identity $2 m_{d, i} b_{d, i - 1}(X) b_{d, i + 1}(X) = b_{d, i}(X)^2$ in
$\mathbb{R}[X]$ for $1 \le i \le d - 1$. -/
theorem C_two_mul_bernsteinM_mul_bernsteinPolynomial {d i : ℕ}
    (hi1 : 1 ≤ i) (hid : i + 1 ≤ d) :
    Polynomial.C (2 * bernsteinM d i) *
        bernsteinPolynomial ℝ d (i - 1) * bernsteinPolynomial ℝ d (i + 1) =
      bernsteinPolynomial ℝ d i ^ 2 := by
  simp only [bernsteinPolynomial, ← Polynomial.C_eq_natCast]
  have hpowX : (X : ℝ[X]) ^ (i - 1) * X ^ (i + 1) = (X ^ i) ^ 2 := by
    rw [← pow_add, ← pow_mul, show i - 1 + (i + 1) = i * 2 by omega]
  have hpow1X :
      (1 - X : ℝ[X]) ^ (d - (i - 1)) * (1 - X) ^ (d - (i + 1)) = ((1 - X) ^ (d - i)) ^ 2 := by
    rw [← pow_add, ← pow_mul, show d - (i - 1) + (d - (i + 1)) = (d - i) * 2 by omega]
  calc Polynomial.C (2 * bernsteinM d i) *
        (Polynomial.C (d.choose (i - 1) : ℝ) * X ^ (i - 1) * (1 - X) ^ (d - (i - 1))) *
        (Polynomial.C (d.choose (i + 1) : ℝ) * X ^ (i + 1) * (1 - X) ^ (d - (i + 1)))
      = (Polynomial.C (2 * bernsteinM d i) *
            Polynomial.C (d.choose (i - 1) : ℝ) * Polynomial.C (d.choose (i + 1) : ℝ)) *
          (X ^ (i - 1) * X ^ (i + 1)) *
          ((1 - X) ^ (d - (i - 1)) * (1 - X) ^ (d - (i + 1))) := by ring
    _ = Polynomial.C ((d.choose i : ℝ) ^ 2) * (X ^ i) ^ 2 * ((1 - X) ^ (d - i)) ^ 2 := by
        rw [← Polynomial.C_mul, ← Polynomial.C_mul, two_mul_bernsteinM_choose_eq hi1 hid,
          hpowX, hpow1X]
    _ = (Polynomial.C (d.choose i : ℝ) * X ^ i * (1 - X) ^ (d - i)) ^ 2 := by rw [map_pow]; ring

/-- Pointwise consecutive Bernstein quadratic identity
$2 m_{d, i} b_{d, i - 1}(x) b_{d, i + 1}(x) = b_{d, i}(x)^2$ for $1 \le i \le d - 1$ and all
$x \in \mathbb{R}$. -/
theorem two_mul_bernsteinM_mul_bernsteinPolynomial {d i : ℕ}
    (hi1 : 1 ≤ i) (hid : i + 1 ≤ d) (x : ℝ) :
    2 * bernsteinM d i * (bernsteinPolynomial ℝ d (i - 1)).eval x *
        (bernsteinPolynomial ℝ d (i + 1)).eval x =
      ((bernsteinPolynomial ℝ d i).eval x) ^ 2 := by
  have h := congrArg (Polynomial.eval x) (C_two_mul_bernsteinM_mul_bernsteinPolynomial hi1 hid)
  simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, mul_assoc] using h

/-- For $1 \le i \le d - 1$ and $x \in [0, 1]$, the consecutive Bernstein triple
$(b_{d, i - 1}(x), b_{d, i + 1}(x), b_{d, i}(x) / \sqrt{m_{d, i}})$ lies in the rotated
second-order cone $\mathcal{Q}$ (in fact, on its boundary). -/
theorem bernsteinPolynomial_mem_rotatedSOC {d i : ℕ}
    (hi1 : 1 ≤ i) (hid : i + 1 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((bernsteinPolynomial ℝ d (i - 1)).eval x,
      (bernsteinPolynomial ℝ d (i + 1)).eval x,
      (bernsteinPolynomial ℝ d i).eval x / Real.sqrt (bernsteinM d i)) ∈ rotatedSOC := by
  have hm : 0 < bernsteinM d i := bernsteinM_pos hi1 hid
  rw [mem_rotatedSOC_iff]
  refine ⟨Polynomial.bernsteinPolynomial_eval_nonneg hx.1 hx.2,
    Polynomial.bernsteinPolynomial_eval_nonneg hx.1 hx.2, ?_⟩
  rw [div_pow, Real.sq_sqrt hm.le, ← two_mul_bernsteinM_mul_bernsteinPolynomial hi1 hid x]
  field_simp [hm.ne']; exact le_rfl

/-! ### 5. Interval Subdivision, De Casteljau Matrices, and Quadratic Example -/

/-- Left half-interval rescaled polynomial $p^1(X) = p(\frac{1}{2} X)$ mapping $[0, 1]$ onto
$[0, \frac{1}{2}]$. -/
def subdivLeft (p : ℝ[X]) : ℝ[X] := p.comp (Polynomial.C (1 / 2 : ℝ) * X)
/-- Right half-interval rescaled polynomial $p^2(X) = p(\frac{1}{2} X + \frac{1}{2})$ mapping
$[0, 1]$ onto $[\frac{1}{2}, 1]$. -/
def subdivRight (p : ℝ[X]) : ℝ[X] :=
  p.comp (Polynomial.C (1 / 2 : ℝ) * X + Polynomial.C (1 / 2 : ℝ))
/-- Definitional unfolding of `subdivLeft`. -/
lemma subdivLeft_def (p : ℝ[X]) : subdivLeft p = p.comp (Polynomial.C (1 / 2 : ℝ) * X) := by rfl
/-- Definitional unfolding of `subdivRight`. -/
lemma subdivRight_def (p : ℝ[X]) :
    subdivRight p = p.comp (Polynomial.C (1 / 2 : ℝ) * X + Polynomial.C (1 / 2 : ℝ)) := by rfl
/-- Evaluation of `subdivLeft p` at $x$ equals $p(x / 2)$. -/
@[simp, grind =] theorem eval_subdivLeft (p : ℝ[X]) (x : ℝ) :
    (subdivLeft p).eval x = p.eval (1 / 2 * x) := by simp [subdivLeft_def, Polynomial.eval_comp]
/-- Evaluation of `subdivRight p` at $x$ equals $p(x / 2 + 1 / 2)$. -/
@[simp, grind =] theorem eval_subdivRight (p : ℝ[X]) (x : ℝ) :
    (subdivRight p).eval x = p.eval (1 / 2 * x + 1 / 2) := by
  simp [subdivRight_def, Polynomial.eval_comp]
/-- Left subdivision preserves `Polynomial.degreeLE ℝ d`. -/
theorem subdivLeft_mem_degreeLE {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    subdivLeft p ∈ Polynomial.degreeLE ℝ d := by
  rw [mem_degreeLE_iff_natDegree_le] at hp ⊢; rw [subdivLeft_def]
  have hlin : (Polynomial.C (1 / 2 : ℝ) * X).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left p.natDegree hlin).trans (by omega))
/-- Right subdivision preserves `Polynomial.degreeLE ℝ d`. -/
theorem subdivRight_mem_degreeLE {d : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    subdivRight p ∈ Polynomial.degreeLE ℝ d := by
  rw [mem_degreeLE_iff_natDegree_le] at hp ⊢; rw [subdivRight_def]
  have hlin : (Polynomial.C (1 / 2 : ℝ) * X + Polynomial.C (1 / 2 : ℝ)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, max_le_iff, Nat.zero_le, and_true]
    exact Polynomial.natDegree_mul_le.trans (by simp)
  exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left p.natDegree hlin).trans (by omega))
/-- Rescaled left-half agreement $p(x) = p^1(2 x)$ (in particular on $[0, \frac{1}{2}]$). -/
theorem eval_subdivLeft_two_mul (p : ℝ[X]) (x : ℝ) :
    p.eval x = (subdivLeft p).eval (2 * x) := by rw [eval_subdivLeft]; congr 1; ring
/-- Rescaled right-half agreement $p(x) = p^2(2 x - 1)$ (in particular on $[\frac{1}{2}, 1]$). -/
theorem eval_subdivRight_two_mul_sub_one (p : ℝ[X]) (x : ℝ) :
    p.eval x = (subdivRight p).eval (2 * x - 1) := by rw [eval_subdivRight]; congr 1; ring
/-- Exact soundness and completeness of interval bisection: $p$ is nonnegative on $[0, 1]$ if and
only if both `subdivLeft p` and `subdivRight p` are nonnegative on $[0, 1]$. -/
theorem nonnegOn_Icc_iff_subdiv (p : ℝ[X]) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) ↔
      (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (subdivLeft p).eval y) ∧
        (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (subdivRight p).eval y) := by
  refine ⟨fun hp ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hL, hR⟩ x hx ↦ ?_⟩
  · rw [eval_subdivLeft]; exact hp _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rw [eval_subdivRight]; exact hp _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rcases le_or_gt x (1 / 2 : ℝ) with hx_half | hx_half
    · rw [eval_subdivLeft_two_mul]; exact hL (2 * x) ⟨by linarith [hx.1], by linarith⟩
    · rw [eval_subdivRight_two_mul_sub_one]; exact hR (2 * x - 1) ⟨by linarith, by linarith [hx.2]⟩
/-- Left De Casteljau subdivision matrix for cubic Bernstein coefficients. -/
def deCasteljauLeft3 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0], ![1 / 4, 2 / 4, 1 / 4, 0],
    ![1 / 8, 3 / 8, 3 / 8, 1 / 8]]
/-- Definitional unfolding of `deCasteljauLeft3`. -/
lemma deCasteljauLeft3_def : deCasteljauLeft3 = Matrix.of ![![1, 0, 0, 0],
    ![1 / 2, 1 / 2, 0, 0], ![1 / 4, 2 / 4, 1 / 4, 0], ![1 / 8, 3 / 8, 3 / 8, 1 / 8]] := by rfl
/-- Right De Casteljau subdivision matrix for cubic Bernstein coefficients. -/
def deCasteljauRight3 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1 / 8, 3 / 8, 3 / 8, 1 / 8], ![0, 1 / 4, 2 / 4, 1 / 4], ![0, 0, 1 / 2, 1 / 2],
    ![0, 0, 0, 1]]
/-- Definitional unfolding of `deCasteljauRight3`. -/
lemma deCasteljauRight3_def : deCasteljauRight3 = Matrix.of ![![1 / 8, 3 / 8, 3 / 8, 1 / 8],
    ![0, 1 / 4, 2 / 4, 1 / 4], ![0, 0, 1 / 2, 1 / 2], ![0, 0, 0, 1]] := by rfl

private lemma bernsteinCoeff_cubic_eq_of_eval {r : ℝ[X]} {q : Fin 4 → ℝ}
    (heval : ∀ x : ℝ, r.eval x = q 0 * (1 - x) ^ 3 + q 1 * (3 * x * (1 - x) ^ 2) +
      q 2 * (3 * x ^ 2 * (1 - x)) + q 3 * x ^ 3) :
    (fun i : Fin 4 ↦ bernsteinCoeff 3 r i.1) = q := by
  refine funext (bernsteinCoeff_unique (Polynomial.funext fun x ↦ ?_))
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  rw [heval x, Polynomial.eval_finsetSum, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, bernsteinPolynomial_three_zero,
    bernsteinPolynomial_three_one, bernsteinPolynomial_three_two, bernsteinPolynomial_three_three,
    Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]

/-- Cubic De Casteljau formula for the left subdivided polynomial `subdivLeft p`: its Bernstein
coefficient vector equals `deCasteljauLeft3` times that of $p$. -/
theorem bernsteinCoeff_subdivLeft_three {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    (fun i : Fin 4 ↦ bernsteinCoeff 3 (subdivLeft p) i.1) =
      deCasteljauLeft3 *ᵥ (fun i : Fin 4 ↦ bernsteinCoeff 3 p i.1) := by
  refine bernsteinCoeff_cubic_eq_of_eval fun x ↦ ?_
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  rw [eval_subdivLeft, eval_eq_sum_bernsteinCoeff hp, Fin.sum_univ_four]
  simp only [deCasteljauLeft3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.val_zero,
    Fin.val_one, Fin.val_two, hv3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    bernsteinPolynomial_three_zero, bernsteinPolynomial_three_one, bernsteinPolynomial_three_two,
    bernsteinPolynomial_three_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- Cubic De Casteljau formula for the right subdivided polynomial `subdivRight p`: its Bernstein
coefficient vector equals `deCasteljauRight3` times that of $p$. -/
theorem bernsteinCoeff_subdivRight_three {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 3) :
    (fun i : Fin 4 ↦ bernsteinCoeff 3 (subdivRight p) i.1) =
      deCasteljauRight3 *ᵥ (fun i : Fin 4 ↦ bernsteinCoeff 3 p i.1) := by
  refine bernsteinCoeff_cubic_eq_of_eval fun x ↦ ?_
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  rw [eval_subdivRight, eval_eq_sum_bernsteinCoeff hp, Fin.sum_univ_four]
  simp only [deCasteljauRight3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.val_zero,
    Fin.val_one, Fin.val_two, hv3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    bernsteinPolynomial_three_zero, bernsteinPolynomial_three_one, bernsteinPolynomial_three_two,
    bernsteinPolynomial_three_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- Left subdivision of $(1 - 2 X)^2$ yields $(1 - X)^2$. -/
theorem subdivLeft_one_sub_two_X_sq :
    subdivLeft ((1 - 2 * X : ℝ[X]) ^ 2) = (1 - X) ^ 2 := by
  rw [show (1 - 2 * X : ℝ[X]) = 1 - Polynomial.C 2 * X by rw [Polynomial.C_ofNat], subdivLeft_def]
  simp only [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp]
  rw [← mul_assoc, ← Polynomial.C_mul]; norm_num

/-- Right subdivision of $(1 - 2 X)^2$ yields $X^2$. -/
theorem subdivRight_one_sub_two_X_sq :
    subdivRight ((1 - 2 * X : ℝ[X]) ^ 2) = X ^ 2 := by
  rw [show (1 - 2 * X : ℝ[X]) = 1 - Polynomial.C 2 * X by rw [Polynomial.C_ofNat], subdivRight_def]
  simp only [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp]
  rw [mul_add, ← mul_assoc, ← Polynomial.C_mul]; norm_num

/-- The quadratic $(1 - 2 X)^2$ has degree-2 Bernstein coefficients $(1, -1, 1)$ (showing a
negative Bernstein coefficient prior to subdivision), whereas its left and right subdivisions
$(1 - X)^2 = b_{2, 0}(X)$ and $X^2 = b_{2, 2}(X)$ have nonnegative Bernstein coefficients
$(1, 0, 0)$ and $(0, 0, 1)$. -/
theorem bernsteinCoeff_one_sub_two_X_sq :
    (fun i : Fin 3 ↦ bernsteinCoeff 2 ((1 - 2 * X : ℝ[X]) ^ 2) i.1) = ![1, -1, 1] ∧
      (fun i : Fin 3 ↦
        bernsteinCoeff 2 (subdivLeft ((1 - 2 * X : ℝ[X]) ^ 2)) i.1) = ![1, 0, 0] ∧
      (fun i : Fin 3 ↦
        bernsteinCoeff 2 (subdivRight ((1 - 2 * X : ℝ[X]) ^ 2)) i.1) = ![0, 0, 1] := by
  have hexp0 : ((1 - 2 * X : ℝ[X]) ^ 2) =
      ∑ i : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) i • bernsteinPolynomial ℝ 2 i.1 := by
    rw [Fin.sum_univ_three]; simp [bernsteinPolynomial]; ring
  have hexpL : subdivLeft ((1 - 2 * X : ℝ[X]) ^ 2) =
      ∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) i • bernsteinPolynomial ℝ 2 i.1 := by
    rw [subdivLeft_one_sub_two_X_sq, Fin.sum_univ_three]; simp [bernsteinPolynomial]
  have hexpR : subdivRight ((1 - 2 * X : ℝ[X]) ^ 2) =
      ∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) i • bernsteinPolynomial ℝ 2 i.1 := by
    rw [subdivRight_one_sub_two_X_sq, Fin.sum_univ_three]; simp [bernsteinPolynomial]
  exact ⟨funext (bernsteinCoeff_unique hexp0), funext (bernsteinCoeff_unique hexpL),
    funext (bernsteinCoeff_unique hexpR)⟩

end Papers.arxiv_2309_10675

end

end
