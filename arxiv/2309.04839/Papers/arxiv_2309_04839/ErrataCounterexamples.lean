module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Safe Control of
   Euler-Lagrange Systems with Limited Model Information", arXiv:2309.04839 (v1),
   https://arxiv.org/abs/2309.04839. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04839.Defs
public import Papers.arxiv_2309_04839.JointSpaceCBF
public import Papers.arxiv_2309_04839.TaskSpace
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formalization Notes Counterexamples

Genuine-carrier counterexamples proving under standard Lean axioms that the literal statements in
four passages of `arXiv:2309.04839v1` (`main.tex`) are false without
the repairs in `Defs`, `JointSpaceCBF`, and `TaskSpace`:

1. **Property 1 (P1), eq. (6)** (`erratum_property1_rayleigh_collision`, `main.tex:258-264, 432,
   436`): diagonal `lam₁ ‖q‖² ≤ ⟪q, M(q) q⟫ ≤ lam₂ ‖q‖²` implies neither
   `⟪v, M(q)⁻¹ v⟫ ≥ lam₂⁻¹ ‖v‖²` nor `‖M(q)⁻¹‖ ≤ lam₁⁻¹` on `ℝ²`.
2. **Remark 2** (`erratum_remark2_identity_lyapunov`, `erratum_remark2_unstable_min_eig`,
   `main.tex:527-545`): the identity Lyapunov candidate fails the claimed decay bound for
   `(α₁, α₂) = (2, 3)`, and minimal eigenvalue `-1 < -1/2` (`(α₁, α₂) = (-1, 0)`) permits a `+1`
   diverging mode.
3. **Proposition 1** (`erratum_prop1_deriv_ineq`, `erratum_prop1_not_uub`, `main.tex:610-638`):
   omitting `(∂δ/∂q)` in literal eq. (20b) violates line 635 (`f(q) = 2q + sin q`) and fails
   uniform ultimate boundedness globally on `[0, ∞)` (`f(q) = arsinh q`, `p_d(t) = t²`).
4. **Theorem 3** (`erratum_theorem3_task_cbf_exit`, `main.tex:641-655`): the literal eq. (21a)
   formula `taskCbfPhi0Literal` replacing `∂h̄/∂p` with `∂h̄/∂q` permits a globally admissible
   Lipschitz controller starting strictly inside `safeSet h` with `0 < h̄(0)` to exit at `t = 1/5`.
-/

public section

open Filter Matrix Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2309_04839

/-! ### 1. Property 1 (Eq. 6): Diagonal Rayleigh Bound vs. Inverse Inertia Bounds -/

/-- Literal eq. (6) inertia bound from `main.tex:261`, quantifying only over diagonal pairs
`(q, M(q) q)` rather than arbitrary vectors `(q, v)`. -/
def IsLiteralDiagonalInertiaBound {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (lam₁ lam₂ : ℝ) : Prop :=
  0 < lam₁ ∧ 0 < lam₂ ∧ ∀ q, (M q).IsSymm ∧ (M q).PosDef ∧
    lam₁ * ‖q‖ ^ 2 ≤ ⟪q, toEuclideanCLM (𝕜 := ℝ) (M q) q⟫ ∧
      ⟪q, toEuclideanCLM (𝕜 := ℝ) (M q) q⟫ ≤ lam₂ * ‖q‖ ^ 2

theorem isLiteralDiagonalInertiaBound_def {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (lam₁ lam₂ : ℝ) :
    IsLiteralDiagonalInertiaBound M lam₁ lam₂ =
      (0 < lam₁ ∧ 0 < lam₂ ∧ ∀ q, (M q).IsSymm ∧ (M q).PosDef ∧
        lam₁ * ‖q‖ ^ 2 ≤ ⟪q, toEuclideanCLM (𝕜 := ℝ) (M q) q⟫ ∧
          ⟪q, toEuclideanCLM (𝕜 := ℝ) (M q) q⟫ ≤ lam₂ * ‖q‖ ^ 2) := by rfl

@[simp, grind =]
theorem isLiteralDiagonalInertiaBound_iff {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam₁ lam₂ : ℝ} :
    IsLiteralDiagonalInertiaBound M lam₁ lam₂ ↔
      0 < lam₁ ∧ 0 < lam₂ ∧ ∀ q, (M q).IsSymm ∧ (M q).PosDef ∧
        lam₁ * ‖q‖ ^ 2 ≤ ⟪q, toEuclideanCLM (𝕜 := ℝ) (M q) q⟫ ∧
          ⟪q, toEuclideanCLM (𝕜 := ℝ) (M q) q⟫ ≤ lam₂ * ‖q‖ ^ 2 := by rfl

private lemma inner_toEuclideanCLM_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, toEuclideanCLM (𝕜 := ℝ) A v⟫ =
      v 0 * (A 0 0 * v 0 + A 0 1 * v 1) + v 1 * (A 1 0 * v 0 + A 1 1 * v 1) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mulVec, dotProduct]; ring

private lemma dotProduct_mulVec_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = x 0 * (A 0 0 * x 0 + A 0 1 * x 1) + x 1 * (A 1 0 * x 0 + A 1 1 * x 1) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_sq_pos_of_ne_zero_fin2 {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < x 0 ^ 2 + x 1 ^ 2 := by
  by_contra hle
  have h1 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have h2 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- **Erratum 1 (`Property 1`, eq. (6), `main.tex:258-264, 432, 436`)**: on `ℝ²` with
`w(q) = (-q₁, q₀)`, both `M₁(q) = I + 99 w(q) w(q)ᵀ` and
`M₂(q) = I - (1 / (1 + ‖q‖²)) w(q) w(q)ᵀ` are `C^∞` symmetric positive-definite inertia fields
satisfying `IsLiteralDiagonalInertiaBound M 1 1`, yet `M₁(e₀)⁻¹` fails the line 436 lower bound
`1⁻¹ ‖e₁‖² ≤ ⟪e₁, M₁(e₀)⁻¹ e₁⟫` and `M₂(e₀)⁻¹` fails the line 432 upper bound
`‖M₂(e₀)⁻¹‖ ≤ 1⁻¹`. -/
theorem erratum_property1_rayleigh_collision :
    let w : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
      fun q i ↦ match i with | 0 => -q 1 | 1 => q 0
    let M₁ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun q ↦ Matrix.of fun i j ↦ (if i = j then 1 else 0) + 99 * (w q i * w q j)
    let M₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun q ↦ Matrix.of fun i j ↦
        (if i = j then 1 else 0) - (1 / (1 + ‖q‖ ^ 2)) * (w q i * w q j)
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    (∀ i j, ContDiff ℝ ⊤ (fun q ↦ M₁ q i j)) ∧ IsLiteralDiagonalInertiaBound M₁ 1 1 ∧
      ⟪e₁, toEuclideanCLM (𝕜 := ℝ) (M₁ e₀)⁻¹ e₁⟫ = 1 / 100 ∧
      ⟪e₁, toEuclideanCLM (𝕜 := ℝ) (M₁ e₀)⁻¹ e₁⟫ < (1 : ℝ)⁻¹ * ‖e₁‖ ^ 2 ∧
    (∀ i j, ContDiff ℝ ⊤ (fun q ↦ M₂ q i j)) ∧ IsLiteralDiagonalInertiaBound M₂ 1 1 ∧
      2 ≤ ‖toEuclideanCLM (𝕜 := ℝ) (M₂ e₀)⁻¹‖ ∧
      (1 : ℝ)⁻¹ < ‖toEuclideanCLM (𝕜 := ℝ) (M₂ e₀)⁻¹‖ := by
  intro w M₁ M₂ e₀ e₁
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hw_cd : ∀ i, ContDiff ℝ ⊤ (fun q ↦ w q i) := fun i ↦ by
    fin_cases i
    · simpa [w] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    · simpa [w] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hnorm_cd : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖q‖ ^ 2) := by
    rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖q‖ ^ 2) =
      fun q ↦ 1 + (q 0 ^ 2 + q 1 ^ 2) by ext q; rw [norm_sq_fin2]]
    exact contDiff_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  have hcd1 : ∀ i j, ContDiff ℝ ⊤ (fun q ↦ M₁ q i j) := fun i j ↦
    contDiff_const.add (contDiff_const.mul ((hw_cd i).mul (hw_cd j)))
  have hcd2 : ∀ i j, ContDiff ℝ ⊤ (fun q ↦ M₂ q i j) := fun i j ↦
    contDiff_const.sub
      ((contDiff_const.div hnorm_cd fun q ↦ by positivity).mul ((hw_cd i).mul (hw_cd j)))
  have hlit1 : IsLiteralDiagonalInertiaBound M₁ 1 1 := by
    refine isLiteralDiagonalInertiaBound_iff.mpr ⟨one_pos, one_pos, fun q ↦ ?_⟩
    have hsym : (M₁ q).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, w, mul_comm]
    have hpd : (M₁ q).PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx ↦ by
      rw [star_trivial, dotProduct_mulVec_fin2]
      have hid : x 0 * (M₁ q 0 0 * x 0 + M₁ q 0 1 * x 1) +
            x 1 * (M₁ q 1 0 * x 0 + M₁ q 1 1 * x 1) =
          (x 0 ^ 2 + x 1 ^ 2) + 99 * (-q 1 * x 0 + q 0 * x 1) ^ 2 := by simp [M₁, w]; ring
      rw [hid]; linarith [norm_sq_pos_of_ne_zero_fin2 hx, sq_nonneg (-q 1 * x 0 + q 0 * x 1)]⟩
    have hquad : ⟪q, toEuclideanCLM (𝕜 := ℝ) (M₁ q) q⟫ = ‖q‖ ^ 2 := by
      rw [inner_toEuclideanCLM_fin2, norm_sq_fin2]; simp [M₁, w]; ring
    exact ⟨hsym, hpd, by rw [hquad]; linarith, by rw [hquad]; linarith⟩
  have hlit2 : IsLiteralDiagonalInertiaBound M₂ 1 1 := by
    refine isLiteralDiagonalInertiaBound_iff.mpr ⟨one_pos, one_pos, fun q ↦ ?_⟩
    have hsym : (M₂ q).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, w, mul_comm]
    have hpd : (M₂ q).PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx ↦ by
      rw [star_trivial, dotProduct_mulVec_fin2]
      have hd_pos : 0 < 1 + ‖q‖ ^ 2 := by positivity
      have hid : x 0 * (M₂ q 0 0 * x 0 + M₂ q 0 1 * x 1) +
            x 1 * (M₂ q 1 0 * x 0 + M₂ q 1 1 * x 1) =
          (x 0 ^ 2 + x 1 ^ 2) - (1 / (1 + ‖q‖ ^ 2)) * (-q 1 * x 0 + q 0 * x 1) ^ 2 := by
        simp [M₂, w]; ring
      have hcs : (-q 1 * x 0 + q 0 * x 1) ^ 2 ≤ ‖q‖ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
        rw [norm_sq_fin2]; nlinarith [sq_nonneg (q 0 * x 0 + q 1 * x 1)]
      have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1 / (1 + ‖q‖ ^ 2))
      have hsimp : (x 0 ^ 2 + x 1 ^ 2) - (1 / (1 + ‖q‖ ^ 2)) * (‖q‖ ^ 2 * (x 0 ^ 2 + x 1 ^ 2)) =
          (x 0 ^ 2 + x 1 ^ 2) / (1 + ‖q‖ ^ 2) := by field_simp [hd_pos.ne']; ring
      rw [hid]; exact (div_pos (norm_sq_pos_of_ne_zero_fin2 hx) hd_pos).trans_le (by linarith)⟩
    have hquad : ⟪q, toEuclideanCLM (𝕜 := ℝ) (M₂ q) q⟫ = ‖q‖ ^ 2 := by
      rw [inner_toEuclideanCLM_fin2, norm_sq_fin2]; simp [M₂, w]; ring
    exact ⟨hsym, hpd, by rw [hquad]; linarith, by rw [hquad]; linarith⟩
  have hM1_diag : M₁ e₀ = Matrix.diagonal ![1, (100 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, w, he₀_0, he₀_1]; norm_num
  have hM1_inv : (M₁ e₀)⁻¹ = Matrix.diagonal ![1, (100 : ℝ)⁻¹] :=
    Matrix.inv_eq_left_inv (by rw [hM1_diag]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hinner1 : ⟪e₁, toEuclideanCLM (𝕜 := ℝ) (M₁ e₀)⁻¹ e₁⟫ = 1 / 100 := by
    rw [hM1_inv, inner_toEuclideanCLM_fin2]; simp [he₁_0, he₁_1]
  have hM2_diag : M₂ e₀ = Matrix.diagonal ![1, (1 / 2 : ℝ)] := by
    have he₀_norm : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, w, he₀_0, he₀_1, he₀_norm]; norm_num
  have hM2_inv : (M₂ e₀)⁻¹ = Matrix.diagonal ![1, (2 : ℝ)] :=
    Matrix.inv_eq_left_inv (by rw [hM2_diag]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hM2_e1 : toEuclideanCLM (𝕜 := ℝ) (M₂ e₀)⁻¹ e₁ = (2 : ℝ) • e₁ := by
    rw [hM2_inv]; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal, he₁_0, he₁_1]
  have hnorm2 : 2 ≤ ‖toEuclideanCLM (𝕜 := ℝ) (M₂ e₀)⁻¹‖ := by
    simpa [hM2_e1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₁_norm] using
      (toEuclideanCLM (𝕜 := ℝ) (M₂ e₀)⁻¹).le_opNorm e₁
  refine ⟨hcd1, hlit1, hinner1, by rw [hinner1, he₁_norm]; norm_num,
    hcd2, hlit2, hnorm2, by linarith⟩

/-! ### 2. Remark 2: Identity Lyapunov Matrix and Minimal-Eigenvalue Instability -/

private lemma companion2_hasEig {A : Matrix (Fin 2) (Fin 2) ℝ} {a b μ : ℝ}
    (hA00 : A 0 0 = 0) (hA01 : A 0 1 = 1) (hA10 : A 1 0 = -a) (hA11 : A 1 1 = -b)
    (hroot : μ ^ 2 + b * μ + a = 0) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, μ])
    ⟨?_, fun h ↦ by have := congrFun h 0; norm_num at this⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; ext i; fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]
  · simp [mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]; linarith

private lemma companion2_spectrum {A : Matrix (Fin 2) (Fin 2) ℝ} {a b μ : ℝ}
    (hA00 : A 0 0 = 0) (hA01 : A 0 1 = 1) (hA10 : A 1 0 = -a) (hA11 : A 1 1 = -b)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    μ ^ 2 + b * μ + a = 0 := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
  have h0 := congrFun hv_mem 0
  have h1 := congrFun hv_mem 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hA10, hA11,
    Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, one_mul] at h0 h1
  have hfac : (μ ^ 2 + b * μ + a) * v 0 = 0 := by
    rw [h0] at h1; linarith [show (μ ^ 2 + b * μ + a) * v 0 =
      μ * (μ * v 0) - (-a * v 0 + -(b * (μ * v 0))) by ring]
  rcases mul_eq_zero.mp hfac with hr | hv0
  · exact hr
  · rw [hv0, mul_zero] at h0
    exact False.elim (hv_ne (funext fun i ↦ by fin_cases i <;> simp [hv0, h0]))

/-- **Erratum 2a (`Remark 2`, `main.tex:527-545`)**: for `α₁ = 2, α₂ = 3`, the companion matrix
`A` has spectrum `{-1, -2}` (`-α = -2 < -1/2`), yet at `ε = ![10, 0]` (`D₁ = L = 1`), the
identity Lyapunov derivative gives `V̇ = 0 > -148 = -(2 α - 1) V + (D₁ + L)² / 2`. -/
theorem erratum_remark2_identity_lyapunov :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -2 | 1, 1 => -3
    let ε : Fin 2 → ℝ := ![10, 0]
    let D₁ : ℝ := 1
    let L : ℝ := 1
    let α : ℝ := 2
    let V : ℝ := (1 / 2 : ℝ) * (ε ⬝ᵥ ε)
    Module.End.HasEigenvalue (Matrix.toLin' A) (-2) ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) (-1) ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ = -1 ∨ μ = -2) ∧
      (-α < -(1 / 2 : ℝ)) ∧
      ε ⬝ᵥ (A *ᵥ ε) + ε 0 * (0 + 0) = 0 ∧
      -(2 * α - 1) * V + (D₁ + L) ^ 2 / 2 = -148 ∧
      -(2 * α - 1) * V + (D₁ + L) ^ 2 / 2 < ε ⬝ᵥ (A *ᵥ ε) + ε 0 * (0 + 0) := by
  intro A ε D₁ L α V
  have hall : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ = -1 ∨ μ = -2 :=
    fun μ hμ ↦ by
      have hr := companion2_spectrum (a := 2) (b := 3) rfl rfl rfl rfl hμ
      rcases mul_eq_zero.mp (show (μ + 1) * (μ + 2) = 0 by linarith) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  have hval : ε ⬝ᵥ (A *ᵥ ε) + ε 0 * (0 + 0) = 0 := by
    simp [A, ε, mulVec, dotProduct, Fin.sum_univ_two]
  have hbound : -(2 * α - 1) * V + (D₁ + L) ^ 2 / 2 = -148 := by
    have hdot : ε ⬝ᵥ ε = 100 := by simp [ε, dotProduct, Fin.sum_univ_two]; norm_num
    dsimp [V, D₁, L, α]; rw [hdot]; norm_num
  refine ⟨companion2_hasEig (a := 2) (b := 3) rfl rfl rfl rfl (by norm_num),
    companion2_hasEig (a := 2) (b := 3) rfl rfl rfl rfl (by norm_num),
    hall, by norm_num, hval, hbound, by linarith⟩

/-- **Erratum 2b (`Remark 2`, `main.tex:527-545`)**: for `α₁ = -1, α₂ = 0`, the companion matrix
`[[0, 1], [1, 0]]` has minimal eigenvalue `-1 < -1/2`, yet `q(t) = μ(t) = exp t` solves the
nominal joint-space proxy subsystem with `e_q = ξ = 0` and diverges exponentially. -/
theorem erratum_remark2_unstable_min_eig :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
    let q : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![Real.exp t]
    let μ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![Real.exp t]
    let eq : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ξ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let qd : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ν : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ -(-1 : ℝ) • (q t - qd t)
    Module.End.HasEigenvalue (Matrix.toLin' A) (-1) ∧
      Module.End.HasEigenvalue (Matrix.toLin' A) 1 ∧
      (∀ lam : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) lam → lam = -1 ∨ lam = 1) ∧
      IsJointProxyTrajectory q μ eq ξ ν ∧
      (∀ t, 0 ≤ t → ‖eq t‖ < 1 ∧ ‖ξ t‖ ≤ 1) ∧
      ¬ IsUniformlyUltimatelyBounded (fun t ↦ q t - qd t) := by
  intro A q μ eq ξ qd ν
  have hall : ∀ lam : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) lam →
      lam = -1 ∨ lam = 1 := fun lam hlam ↦ by
    have hr := companion2_spectrum (a := -1) (b := 0) rfl rfl (by simp [A]) (by simp [A]) hlam
    rcases mul_eq_zero.mp (show (lam + 1) * (lam - 1) = 0 by linarith) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hq_eq : q = fun t ↦ Real.exp t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext t i; fin_cases i; simp [q]
  have hderiv_exp : ∀ t : ℝ, HasDerivWithinAt q (q t) (Ici 0) t := fun t ↦ by
    rw [hq_eq]; exact ((Real.hasDerivAt_exp t).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasDerivWithinAt
  have hproxy : IsJointProxyTrajectory q μ eq ξ ν :=
    isJointProxyTrajectory_iff.mpr fun t _ ↦
      ⟨(hderiv_exp t).congr_deriv (by ext i; fin_cases i; simp [q, μ, eq, ξ]),
       (hderiv_exp t).congr_deriv (by ext i; fin_cases i; simp [ν, q, qd])⟩
  have hnouub : ¬ IsUniformlyUltimatelyBounded (fun t ↦ q t - qd t) := by
    intro huub
    obtain ⟨B, _, T, _, hbd⟩ := isUniformlyUltimatelyBounded_iff.mp huub
    let t0 : ℝ := max T B
    have hnorm : ‖q t0 - qd t0‖ = Real.exp t0 := by
      have hsub : q t0 - qd t0 = Real.exp t0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext i; fin_cases i; simp [q, qd]
      rw [hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; simp
    have hle := hbd t0 (le_max_left T B)
    rw [hnorm] at hle; linarith [Real.add_one_le_exp t0, le_max_right T B]
  exact ⟨companion2_hasEig (a := -1) (b := 0) rfl rfl (by simp [A]) (by simp [A]) (by norm_num),
    companion2_hasEig (a := -1) (b := 0) rfl rfl (by simp [A]) (by simp [A]) (by norm_num),
    hall, hproxy, fun _ _ ↦ ⟨by simp [eq], by simp [ξ]⟩, hnouub⟩

/-! ### 3. Proposition 1: Omitted `∂δ/∂q` Term in Literal Task-Space Backstepping -/

private lemma vec_eq_span_single_fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    v = v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by ext i; fin_cases i; simp

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [vec_eq_span_single_fin1 v, norm_smul, Real.norm_eq_abs]; simp

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫ = u 0 * v 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma scalar_clm_norm (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

private lemma scalar_clm_adjoint (c : ℝ) :
    ContinuousLinearMap.adjoint (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) =
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  ext v i; simp [map_smul, ContinuousLinearMap.adjoint_id]

private lemma contDiff_fin1_scalar {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![g (x 0)]) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![g (x 0)]) =
    fun x ↦ (g (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x)) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by ext x i; fin_cases i; simp]
  exact (hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).smul contDiff_const

private lemma fderiv_fin1_scalar {g : ℝ → ℝ} {g' : ℝ} {q : EuclideanSpace ℝ (Fin 1)}
    (hg : HasDerivAt g g' (q 0)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![g (x 0)])
      (g' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) q := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![g (x 0)]) =
    fun x ↦ (g (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x)) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by ext x i; fin_cases i; simp]
  exact (((ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt).comp q
    (hg.hasFDerivAt.comp q (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by ext i; fin_cases i; simp [smul_eq_mul, mul_comm])

private lemma hasDerivWithinAt_fin1_iff {g : ℝ → EuclideanSpace ℝ (Fin 1)}
    {g' : EuclideanSpace ℝ (Fin 1)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt g g' s t ↔ HasDerivWithinAt (fun r ↦ g r 0) (g' 0) s t := by
  refine ⟨fun h ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivWithinAt
    t h, fun h ↦ ?_⟩
  rw [show g = fun r ↦ (g r 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by
    ext r i; fin_cases i; simp, vec_eq_span_single_fin1 g']
  exact h.smul_const _

private lemma exists_global_ode_three (rhs : ℝ → ℝ → ℝ → ℝ) (q₀ η₀ : ℝ)
    (hrhs : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ rhs x.1 x.2.1 x.2.2))
    (hbd : ∀ T > 0, ∃ C > 0, ∀ t ∈ Ico 0 T, ∀ q η : ℝ,
      2 * q * η + 2 * η * rhs t q η ≤ C * (4 + q ^ 2 + η ^ 2) * Real.log (4 + q ^ 2 + η ^ 2)) :
    ∃ z : ℝ → ℝ × ℝ × ℝ, ODE.IsGlobalForwardODESol
      (fun x : ℝ × ℝ × ℝ ↦ (1, x.2.2, rhs x.1 x.2.1 x.2.2)) univ (0, q₀, η₀) z ∧
      ∀ t, 0 ≤ t → (z t).1 = t := by
  let v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦ (1, x.2.2, rhs x.1 x.2.1 x.2.2)
  have hv_lip : LocallyLipschitzOn univ v :=
    ((contDiff_const.prodMk ((contDiff_snd.comp contDiff_snd).prodMk hrhs)).contDiffOn
      (s := univ)).locallyLipschitzOn convex_univ
  have heq_t : ∀ {T : ℝ} {z : ℝ → ℝ × ℝ × ℝ}, (z 0).1 = 0 → ContinuousOn z (Ico 0 T) →
      (∀ s ∈ Ico 0 T, HasDerivWithinAt z (v (z s)) (Ici s) s) →
      ∀ t ∈ Ico 0 T, (z t).1 = t := by
    intro T z hz0 hzc hzd t ht
    let d : ℝ → ℝ := fun s ↦ (z s).1 - s
    have hd_c : ContinuousOn d (Icc 0 t) := (continuous_fst.comp_continuousOn
      (hzc.mono fun _ (hs : _ ∈ Icc 0 t) ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)).sub continuousOn_id
    have hd_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt d 0 (Ici s) s := fun s hs ↦
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
        (hzd s ⟨hs.1, hs.2.trans ht.2⟩)).sub (hasDerivAt_id s).hasDerivWithinAt).congr_deriv
          (by dsimp [v]; simp)
    have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hd_c hd_d
      (fun _ _ ↦ by simp) ⟨ht.1, le_rfl⟩
    have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hd_c.neg
      (fun s hs ↦ (hd_d s hs).neg) (fun _ _ ↦ by simp) ⟨ht.1, le_rfl⟩
    simp only [Pi.neg_apply, show d 0 = 0 by simp [d, hz0], neg_zero, zero_mul] at h1 h2
    dsimp [d] at h1 h2; linarith
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ (0, q₀, η₀))
    with ⟨z, hz, _⟩ | ⟨T_max, hT_pos, z, _, hz_sol, _, hexit⟩
  · exact ⟨z, hz, fun t ht ↦ heq_t (by rw [hz.apply_zero])
      (hz.continuousOn.mono Ico_subset_Ici_self) (fun s hs ↦ hz.hasDerivWithinAt_Ici hs.1) t
      ⟨ht, lt_add_one t⟩⟩
  · exfalso
    obtain ⟨C, hC_pos, hC_bd⟩ := hbd T_max hT_pos
    have hzt : ∀ t ∈ Ico 0 T_max, (z t).1 = t := heq_t (by rw [hz_sol.apply_zero])
      hz_sol.continuousOn (fun s hs ↦ hz_sol.hasDerivWithinAt_Ici hs)
    let R : ℝ → ℝ := fun s ↦ 4 + (z s).2.1 ^ 2 + (z s).2.2 ^ 2
    let W : ℝ → ℝ := fun s ↦ Real.log (R s)
    let R' : ℝ → ℝ := fun s ↦ 2 * (z s).2.1 * (z s).2.2 +
      2 * (z s).2.2 * rhs (z s).1 (z s).2.1 (z s).2.2
    have hR_ge4 : ∀ s, 4 ≤ R s := fun s ↦ by
      dsimp [R]; linarith [sq_nonneg (z s).2.1, sq_nonneg (z s).2.2]
    have hW_cont : ContinuousOn W (Ico 0 T_max) :=
      ((continuousOn_const.add ((continuous_fst.comp_continuousOn
        (continuous_snd.comp_continuousOn hz_sol.continuousOn)).pow 2)).add
        ((continuous_snd.comp_continuousOn
          (continuous_snd.comp_continuousOn hz_sol.continuousOn)).pow 2)).log
        fun s _ ↦ by change R s ≠ 0; linarith [hR_ge4 s]
    have hW_deriv : ∀ s ∈ Ico 0 T_max, HasDerivWithinAt W (R' s / R s) (Ici s) s := fun s hs ↦ by
      have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
        (hz_sol.hasDerivWithinAt_Ici hs)
      have hq := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h2
      have hη := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s h2
      have hR_ne : R s ≠ 0 := by linarith [hR_ge4 s]
      exact ((((hq.pow 2).const_add 4).add (hη.pow 2)).congr_deriv (by dsimp [R']; ring)).log hR_ne
    have hW_growth : ∀ s ∈ Ico 0 T_max, R' s / R s ≤ C * W s := fun s hs ↦
      (div_le_iff₀ (by linarith [hR_ge4 s] : 0 < R s)).mpr <| by
        have := hC_bd (z s).1 (by rw [hzt s hs]; exact hs) (z s).2.1 (z s).2.2
        change R' s ≤ C * W s * R s; linarith
    let M : ℝ := Real.exp (Real.log (4 + q₀ ^ 2 + η₀ ^ 2) * Real.exp (C * T_max))
    obtain ⟨t₀, ht₀, hout⟩ := hexit (Icc 0 T_max ×ˢ (Icc (-M) M ×ˢ Icc (-M) M))
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (subset_univ _)
    have hW_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (a := 0) (b := t₀) (lam := -C)
      (hW_cont.mono fun _ hr ↦ ⟨hr.1, hr.2.trans_lt ht₀.2⟩)
      (fun s hs ↦ hW_deriv s ⟨hs.1, hs.2.trans ht₀.2⟩)
      (fun s hs ↦ by simpa only [neg_neg] using hW_growth s ⟨hs.1, hs.2.trans ht₀.2⟩)
      ⟨ht₀.1, le_rfl⟩
    have hW_M : W t₀ ≤ Real.log (4 + q₀ ^ 2 + η₀ ^ 2) * Real.exp (C * T_max) := by
      have hW0 : W 0 = Real.log (4 + q₀ ^ 2 + η₀ ^ 2) := by dsimp [W, R]; rw [hz_sol.apply_zero]
      rw [hW0] at hW_le
      exact hW_le.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [ht₀.2, hC_pos]))
        (Real.log_nonneg (by linarith [sq_nonneg q₀, sq_nonneg η₀])))
    have hR_M : R t₀ ≤ M := by
      simpa [W, M, Real.exp_log (by linarith [hR_ge4 t₀] : 0 < R t₀)] using
        Real.exp_le_exp.mpr hW_M
    have hM1 : 1 ≤ M := Real.one_le_exp (mul_nonneg
      (Real.log_nonneg (by linarith [sq_nonneg q₀, sq_nonneg η₀])) (Real.exp_pos _).le)
    refine hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨by rw [hzt t₀ ht₀]; exact ⟨ht₀.1, ht₀.2.le⟩,
      abs_le_of_sq_le_sq' (by dsimp [R] at hR_M; nlinarith [sq_nonneg (z t₀).2.2]) (by positivity),
      abs_le_of_sq_le_sq' (by dsimp [R] at hR_M; nlinarith [sq_nonneg (z t₀).2.1]) (by positivity)⟩

private lemma taskProxy_fin1_of_ode {rhs : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ × ℝ × ℝ} {q₀ η₀ : ℝ}
    (hz : ODE.IsGlobalForwardODESol (fun x : ℝ × ℝ × ℝ ↦ (1, x.2.2, rhs x.1 x.2.1 x.2.2))
      univ (0, q₀, η₀) z) (hz_t : ∀ t, 0 ≤ t → (z t).1 = t)
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {J : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hf : ∀ x, HasFDerivAt f (J x) x) {υ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hυ : ∀ t, 0 ≤ t → υ t = WithLp.toLp 2 ![rhs t (z t).2.1 (z t).2.2]) :
    let q : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![(z t).2.1]
    let η : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![(z t).2.2]
    IsTaskProxyTrajectory f (fun t ↦ f (q t)) q η (fun _ ↦ 0) (fun _ ↦ 0) υ := by
  intro q η; refine isTaskProxyTrajectory_iff.mpr fun t ht ↦ ?_
  have hz_snd := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
    (hz.hasDerivWithinAt ht)
  have hq_d : HasDerivWithinAt q (η t + 0 + 0) (Ici 0) t := hasDerivWithinAt_fin1_iff.mpr <|
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hz_snd).congr_deriv
      (by simp [η])
  have hη_d : HasDerivWithinAt η (υ t) (Ici 0) t := hasDerivWithinAt_fin1_iff.mpr <|
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hz_snd).congr_deriv
      (by rw [hυ t ht, hz_t t ht]; simp)
  exact ⟨rfl, hq_d, ((hf (q t)).comp_hasDerivWithinAt t hq_d).congr_deriv
    (by rw [← (hf (q t)).fderiv, ← map_add, add_assoc]), hη_d⟩

private noncomputable def prop1aRhs (q η : ℝ) : ℝ :=
  let J := 2 + Real.cos q; let p := 2 * q + Real.sin q
  let c := -(1 + J ^ 2 / 2) / J; let εη := η - c * p; let m := c * J
  (-εη + m * η) - (1 / 2 : ℝ) * m ^ 2 * εη - J * p

private lemma prop1aRhs_bound (q η : ℝ) :
    2 * q * η + 2 * η * prop1aRhs q η ≤
      400 * (4 + q ^ 2 + η ^ 2) * Real.log (4 + q ^ 2 + η ^ 2) := by
  let J := 2 + Real.cos q; let p := 2 * q + Real.sin q
  let c := -(1 + J ^ 2 / 2) / J; let εη := η - c * p; let m := c * J
  have hJ_lo : 1 ≤ J := by dsimp [J]; linarith [Real.neg_one_le_cos q]
  have hJ_hi : J ≤ 3 := by dsimp [J]; linarith [Real.cos_le_one q]
  have hm_eq : m = -(1 + J ^ 2 / 2) := by dsimp [m, c]; field_simp [(by linarith : J ≠ 0)]
  have hm_abs : |m| ≤ 11 / 2 := by
    rw [hm_eq, abs_neg, abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg J]
  have hc_abs : |c| ≤ 11 / 2 := by
    rw [show c = -(1 + J ^ 2 / 2) / J from rfl, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 1 + J ^ 2 / 2), abs_of_pos (by linarith)]
    exact (div_le_self (by positivity) hJ_lo).trans (by nlinarith)
  have hp_abs : |p| ≤ 2 * |q| + 1 := by
    have := Real.abs_sin_le_one q
    linarith [abs_add_le (2 * q) (Real.sin q),
      show |2 * q| = 2 * |q| by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]]
  have hδ_abs : |c * p| ≤ 11 * |q| + 6 := by
    rw [abs_mul]; nlinarith [mul_le_mul hc_abs hp_abs (abs_nonneg p) (by norm_num)]
  have hεη_abs : |εη| ≤ |η| + 11 * |q| + 6 := by linarith [abs_sub η (c * p)]
  have hm2ε : |(1 / 2 : ℝ) * m ^ 2 * εη| ≤ 16 * |εη| := by
    have hm_sq : m ^ 2 ≤ 31 := by nlinarith [abs_le.mp hm_abs, sq_abs m]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * m ^ 2)]
    nlinarith [abs_nonneg εη]
  have hrhs_abs : |prop1aRhs q η| ≤ 25 * |η| + 220 * |q| + 120 := by
    have hmη : |m * η| ≤ 6 * |η| := by rw [abs_mul]; nlinarith [abs_nonneg η]
    have hJp : |J * p| ≤ 3 * (2 * |q| + 1) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < J)]; nlinarith [hp_abs, abs_nonneg p]
    have htri := abs_sub (-εη + m * η - (1 / 2 : ℝ) * m ^ 2 * εη) (J * p)
    have htri2 := abs_sub (-εη + m * η) ((1 / 2 : ℝ) * m ^ 2 * εη)
    have htri3 := abs_add_le (-εη) (m * η); rw [abs_neg] at htri3
    change |(-εη + m * η) - (1 / 2 : ℝ) * m ^ 2 * εη - J * p| ≤ _
    linarith [abs_nonneg η, abs_nonneg q]
  have hηrhs : 2 * η * prop1aRhs q η ≤ 2 * |η| * (25 * |η| + 220 * |q| + 120) :=
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hrhs_abs (by positivity)
  have hR_le : 2 * q * η + 2 * η * prop1aRhs q η ≤ 400 * (4 + q ^ 2 + η ^ 2) := by
    nlinarith [sq_nonneg (q - η), sq_nonneg (|η| - |q|), sq_nonneg (|η| - 1), sq_abs η, sq_abs q]
  have hW_ge1 : 1 ≤ Real.log (4 + q ^ 2 + η ^ 2) := by
    have hexp1 : Real.exp 1 ≤ 4 + q ^ 2 + η ^ 2 :=
      (Real.exp_one_lt_three.le.trans (by norm_num : (3 : ℝ) ≤ 4)).trans
        (by linarith [sq_nonneg q, sq_nonneg η])
    simpa using Real.log_le_log (Real.exp_pos 1) hexp1
  nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 400)
    (by linarith [sq_nonneg q, sq_nonneg η] : 0 ≤ 4 + q ^ 2 + η ^ 2)]

/-- **Erratum 3a (`Proposition 1`, `main.tex:610-638`, line 635)**: for `f(q) = 2q + sin q` on `ℝ`
with `pd = ep = ξ = 0`, `D₁ = L = 1 / 2`, `l₁ = l₂ = 1`, the global closed-loop trajectory under
`taskBacksteppingLiteral` from `q₀ = 10 π - π / 2, η₀ = 100` violates the line 635 derivative
inequality at `t = 0`. -/
theorem erratum_prop1_deriv_ineq :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (2 : ℝ) • x + WithLp.toLp 2 ![Real.sin (x 0)]
    let Jinv : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (2 + Real.cos (x 0))⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let κ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖taskJacobian f x‖ ^ 2
    let pd : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let pdDot : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ep : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ξ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let D₁ : ℝ := 1 / 2
    let L : ℝ := 1 / 2
    let l₁ : ℝ := 1
    let l₂ : ℝ := 1
    let dDeltaDP : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) := fun x ↦ -(1 + κ x / 2) • Jinv x
    ∃ q η υ : ℝ → EuclideanSpace ℝ (Fin 1),
      let p : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ f (q t)
      let δ : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ taskVirtualVelocity Jinv κ l₁ pd pdDot (p t) (q t) t
      let εd : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ p t - pd t
      let εη : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ η t - δ t
      let V₂ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖εd t‖ ^ 2 + (1 / 2 : ℝ) * ‖εη t‖ ^ 2
      ContDiff ℝ ⊤ f ∧
        (∀ x, (taskJacobian f x).comp (Jinv x) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ∧
        IsTaskProxyTrajectory f p q η ep ξ υ ∧
        (∀ t, 0 ≤ t → ‖ep t‖ < L ∧ ‖ξ t‖ ≤ D₁) ∧
        (∀ t, 0 ≤ t → υ t = taskBacksteppingLiteral f l₂ (dDeltaDP (q t)) 0
          (q t) (η t) (εη t) (εd t)) ∧
        ∃ v' : ℝ, HasDerivWithinAt V₂ v' (Ici 0) 0 ∧
          -l₁ * ‖εd 0‖ ^ 2 - l₂ * ‖εη 0‖ ^ 2 + (D₁ + L) ^ 2 < v' := by
  intro f Jinv κ pd pdDot ep ξ D₁ L l₁ l₂ dDeltaDP
  have hf_rew : f = fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 ![2 * x 0 + Real.sin (x 0)] := by ext x i; fin_cases i; simp [f]
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt f ((2 + Real.cos (x 0)) • ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin 1))) x := fun x ↦ by
    rw [hf_rew]
    exact fderiv_fin1_scalar ((((hasDerivAt_id (x 0)).const_mul 2).add
      (Real.hasDerivAt_sin (x 0))).congr_deriv (by ring))
  have hf_cd : ContDiff ℝ ⊤ f := by
    rw [hf_rew]
    exact contDiff_fin1_scalar (((contDiff_const (c := (2 : ℝ))).mul contDiff_id).add
      Real.contDiff_sin)
  have hJ_eq : ∀ x, taskJacobian f x =
      (2 + Real.cos (x 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun x ↦ by
    rw [taskJacobian_apply, (hf_fderiv x).fderiv]
  have hJ_inv : ∀ x, (taskJacobian f x).comp (Jinv x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun x ↦ by
    have hpos : 2 + Real.cos (x 0) ≠ 0 := by linarith [Real.neg_one_le_cos (x 0)]
    rw [hJ_eq x]; dsimp [Jinv]; ext v i
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  let q₀_sc : ℝ := 10 * Real.pi - Real.pi / 2
  have hsin_q₀ : Real.sin q₀_sc = -1 := by
    rw [show q₀_sc = -(Real.pi / 2) + ((5 : ℤ) : ℝ) * (2 * Real.pi) by
      dsimp [q₀_sc]; norm_num; ring, Real.sin_add_int_mul_two_pi, Real.sin_neg,
      Real.sin_pi_div_two]
  have hcos_q₀ : Real.cos q₀_sc = 0 := by
    rw [show q₀_sc = -(Real.pi / 2) + ((5 : ℤ) : ℝ) * (2 * Real.pi) by
      dsimp [q₀_sc]; norm_num; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg,
      Real.cos_pi_div_two]
  have hrhs_cd : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ prop1aRhs x.2.1 x.2.2) := by
    have hq_cd : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := contDiff_fst.comp contDiff_snd
    have hη_cd : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ x.2.2) := contDiff_snd.comp contDiff_snd
    have hJ_cd := (contDiff_const (c := (2 : ℝ))).add (Real.contDiff_cos.comp hq_cd)
    have hp_cd := ((contDiff_const (c := (2 : ℝ))).mul hq_cd).add (Real.contDiff_sin.comp hq_cd)
    have hc_cd := ((contDiff_const (c := (1 : ℝ))).add ((hJ_cd.pow 2).div_const 2)).neg.div
      hJ_cd fun x ↦ by simp only [Function.comp_apply]; linarith [Real.neg_one_le_cos x.2.1]
    have hεη_cd := hη_cd.sub (hc_cd.mul hp_cd); have hm_cd := hc_cd.mul hJ_cd
    exact ((hεη_cd.neg.add (hm_cd.mul hη_cd)).sub
      (((contDiff_const (c := (1 / 2 : ℝ))).mul (hm_cd.pow 2)).mul hεη_cd)).sub (hJ_cd.mul hp_cd)
  obtain ⟨z, hz, hz_t⟩ := exists_global_ode_three (fun _ q η ↦ prop1aRhs q η) q₀_sc 100 hrhs_cd
    fun _ _ ↦ ⟨400, by norm_num, fun _ _ q η ↦ prop1aRhs_bound q η⟩
  let q : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![(z t).2.1]
  let η : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![(z t).2.2]
  let υ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
    taskBacksteppingLiteral f l₂ (dDeltaDP (q t)) 0 (q t) (η t)
      (η t - taskVirtualVelocity Jinv κ l₁ pd pdDot (f (q t)) (q t) t) (f (q t) - pd t)
  have hκ_eq : ∀ x, κ x = (2 + Real.cos (x 0)) ^ 2 := fun x ↦ by
    dsimp [κ]; rw [hJ_eq x, scalar_clm_norm, sq_abs]
  have hυ_eq : ∀ t, υ t = WithLp.toLp 2 ![prop1aRhs (z t).2.1 (z t).2.2] := fun t ↦ by
    have hne : 2 + Real.cos (z t).2.1 ≠ 0 := by linarith [Real.neg_one_le_cos (z t).2.1]
    have hm_norm : ‖(dDeltaDP (q t)).comp (taskJacobian f (q t))‖ =
        1 + (2 + Real.cos (z t).2.1) ^ 2 / 2 := by
      have hcomp : (dDeltaDP (q t)).comp (taskJacobian f (q t)) =
          (-(1 + (2 + Real.cos (z t).2.1) ^ 2 / 2)) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        rw [hJ_eq]; dsimp [dDeltaDP, Jinv]; rw [hκ_eq]; ext v i
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          PiLp.smul_apply, smul_eq_mul, q, Matrix.cons_val_zero]
        field_simp [hne]
      rw [hcomp, scalar_clm_norm, abs_neg, abs_of_nonneg (by positivity)]
    have htask : υ t = taskBacksteppingLiteral f l₂ (dDeltaDP (q t)) 0 (q t) (η t)
        (η t - taskVirtualVelocity Jinv κ l₁ pd pdDot (f (q t)) (q t) t) (f (q t) - pd t) := rfl
    rw [htask, taskBacksteppingLiteral_apply]; ext i; fin_cases i
    rw [hm_norm, hJ_eq, scalar_clm_adjoint]
    dsimp [dDeltaDP, Jinv, l₁, l₂, pd, pdDot, f, prop1aRhs]
    rw [taskVirtualVelocity_apply, hκ_eq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, sub_zero, add_zero, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, q, η, Matrix.cons_val_zero]
    field_simp [hne]; ring
  have hproxy := taskProxy_fin1_of_ode hz hz_t hf_fderiv fun t _ ↦ hυ_eq t
  let p : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ f (q t)
  let δ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ taskVirtualVelocity Jinv κ l₁ pd pdDot (p t) (q t) t
  let εd : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ p t - pd t
  let εη : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ η t - δ t
  let V₂ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖εd t‖ ^ 2 + (1 / 2 : ℝ) * ‖εη t‖ ^ 2
  have hz0 := hz.apply_zero
  let p0 : ℝ := 19 * Real.pi - 1
  have hp_at0 : p 0 0 = p0 := by
    dsimp [p, f, q, p0]; rw [hz0]; simp [hsin_q₀]; dsimp [q₀_sc]; ring
  have hδ_at0 : δ 0 0 = -(3 / 2 : ℝ) * p0 := by
    dsimp [δ, p, f, q, p0]; rw [taskVirtualVelocity_apply, hκ_eq, hz0]
    dsimp [Jinv, l₁, pd, pdDot]; simp [hsin_q₀, hcos_q₀]; dsimp [q₀_sc]; ring
  have hδ_deriv0 : HasDerivWithinAt (fun t ↦ δ t 0)
      (-(3 : ℝ) * 100 - (1 / 4 : ℝ) * p0 * 100) (Ici 0) 0 := by
    have hz1_d : HasDerivWithinAt (fun t ↦ (z t).2.1) (100 : ℝ) (Ici 0) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt 0
          (hz.hasDerivWithinAt le_rfl))).congr_deriv (by simp [hz0])
    let cfn : ℝ → ℝ := fun s ↦ -(1 + (2 + Real.cos s) ^ 2 / 2) / (2 + Real.cos s)
    let pfn : ℝ → ℝ := fun s ↦ 2 * s + Real.sin s
    have hcfn_d : HasDerivAt cfn (-(1 / 4 : ℝ)) q₀_sc := by
      have hJ_d : HasDerivAt (fun s ↦ 2 + Real.cos s) 1 q₀_sc := by
        simpa [hsin_q₀] using (Real.hasDerivAt_cos q₀_sc).const_add 2
      have hJ2 : HasDerivAt (fun s ↦ (2 + Real.cos s) ^ 2) 4 q₀_sc :=
        (hJ_d.pow 2).congr_deriv (by simp [hcos_q₀]; norm_num)
      have hnum : HasDerivAt (fun s ↦ -(1 + (2 + Real.cos s) ^ 2 / 2)) (-2) q₀_sc :=
        ((hJ2.div_const 2).const_add 1).neg.congr_deriv (by norm_num)
      exact (hnum.div hJ_d (by simp [hcos_q₀])).congr_deriv (by simp [hcos_q₀]; norm_num)
    have hpfn_d : HasDerivAt pfn 2 q₀_sc :=
      (((hasDerivAt_id q₀_sc).const_mul 2).add (Real.hasDerivAt_sin q₀_sc)).congr_deriv
        (by simp [hcos_q₀])
    have hcomp_d := ((show (z 0).2.1 = q₀_sc by rw [hz0]) ▸
      (hcfn_d.mul hpfn_d)).comp_hasDerivWithinAt 0 hz1_d
    have hδ_rew : (fun t ↦ δ t 0) = fun t ↦ cfn (z t).2.1 * pfn (z t).2.1 := by
      ext t; dsimp [δ, p, f, q, cfn, pfn]; rw [taskVirtualVelocity_apply, hκ_eq]
      dsimp [Jinv, l₁, pd, pdDot]; simp; ring
    rw [hδ_rew]
    refine hcomp_d.congr_deriv ?_
    rw [hz0]; dsimp [cfn, pfn, p0]; rw [hsin_q₀, hcos_q₀]; dsimp [q₀_sc]; ring
  have hεd_d0 : HasDerivWithinAt εd (WithLp.toLp 2 ![200]) (Ici 0) 0 := by
    rw [show εd = p from by ext t i; simp [εd, pd]]
    refine (isTaskProxyTrajectory_iff.mp hproxy 0 le_rfl).2.2.1.congr_deriv ?_
    rw [(hf_fderiv (q 0)).fderiv]; ext i; fin_cases i; simp [q, hz0, hcos_q₀]; norm_num
  have hεη_d0 : HasDerivWithinAt εη
      (WithLp.toLp 2 ![prop1aRhs q₀_sc 100 - (-(3 : ℝ) * 100 - (1 / 4 : ℝ) * p0 * 100)])
      (Ici 0) 0 :=
    hasDerivWithinAt_fin1_iff.mpr <|
      ((hasDerivWithinAt_fin1_iff.mp (isTaskProxyTrajectory_iff.mp hproxy 0 le_rfl).2.2.2).sub
        hδ_deriv0).congr_deriv (by rw [hυ_eq 0, hz0]; rfl)
  let e0 : ℝ := 100 + (3 / 2 : ℝ) * p0
  let v' : ℝ := -3 * p0 ^ 2 - (11 / 2 : ℝ) * e0 ^ 2 + (25 * p0) * e0
  have hV₂_d0 : HasDerivWithinAt V₂ v' (Ici 0) 0 := by
    refine (((ODE.hasDerivWithinAt_norm_sq hεd_d0).const_mul (1 / 2 : ℝ)).add
      ((ODE.hasDerivWithinAt_norm_sq hεη_d0).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    rw [inner_fin1, inner_fin1]
    have hεd0 : εd 0 0 = p0 := by dsimp [εd, pd]; simp [hp_at0]
    have hεη0 : εη 0 0 = e0 := by
      dsimp [εη, e0]; simp [show η 0 0 = 100 by dsimp [η]; rw [hz0], hδ_at0]
    have hrhs0 : prop1aRhs q₀_sc 100 = -(11 / 2 : ℝ) * e0 - 3 * 100 - 2 * p0 := by
      dsimp [prop1aRhs, e0, p0]; rw [hsin_q₀, hcos_q₀]; dsimp [q₀_sc]; ring
    rw [hεd0, hεη0, hrhs0]; simp only [Matrix.cons_val_zero]; dsimp [v', e0]; ring
  have hlt : -l₁ * ‖εd 0‖ ^ 2 - l₂ * ‖εη 0‖ ^ 2 + (D₁ + L) ^ 2 < v' := by
    have hp0_lo : 56 < p0 := by dsimp [p0]; linarith [Real.pi_gt_three]
    have hp0_hi : p0 < 59 := by dsimp [p0]; linarith [Real.pi_lt_d2]
    have he0_lo : 184 < e0 := by dsimp [e0]; linarith
    have he0_hi : e0 < 189 := by dsimp [e0]; linarith
    have hnorm_d : ‖εd 0‖ ^ 2 = p0 ^ 2 := by
      rw [norm_fin1, sq_abs]; dsimp [εd, pd]; simp [hp_at0]
    have hnorm_η : ‖εη 0‖ ^ 2 = e0 ^ 2 := by
      rw [norm_fin1, sq_abs]; dsimp [εη, e0]
      simp [show η 0 0 = 100 by dsimp [η]; rw [hz0], hδ_at0]
    rw [hnorm_d, hnorm_η]; dsimp [l₁, l₂, D₁, L, v']; nlinarith
  exact ⟨q, η, υ, hf_cd, hJ_inv, hproxy, fun _ _ ↦ ⟨by simp [ep, L], by simp [ξ, D₁]⟩,
    fun _ _ ↦ rfl, v', hV₂_d0, hlt⟩

private noncomputable def prop1bRhs (t q η : ℝ) : ℝ :=
  let r := Real.sqrt (1 + q ^ 2); let c := 1 + (2 * (1 + q ^ 2))⁻¹
  let εd := Real.arsinh q - t ^ 2; let εη := η - r * (2 * t - c * εd)
  (-(1 + c ^ 2 / 2) * εη - c * η) + (2 * r * (1 + t) + t / r) - εd / r

private lemma abs_arsinh_le_log_four (x y : ℝ) :
    |Real.arsinh x| ≤ Real.log (4 + x ^ 2 + y ^ 2) := by
  have hlog : ∀ u : ℝ, 0 ≤ u → Real.arsinh u ≤ Real.log (4 + u ^ 2 + y ^ 2) := fun u hu ↦ by
    have h1 : u ≤ Real.sqrt (1 + u ^ 2) :=
      (Real.sqrt_sq hu).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have h2 : 2 * Real.sqrt (1 + u ^ 2) ≤ 1 + (1 + u ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt (1 + u ^ 2) - 1),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2)]
    rw [← Real.log_exp (Real.arsinh u), Real.exp_arsinh]
    exact Real.log_le_log (by positivity) (by linarith [sq_nonneg y])
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr hx)]; exact hlog x hx
  · rw [abs_of_nonpos (Real.arsinh_nonpos_iff.mpr hx), ← Real.arsinh_neg]
    simpa [neg_sq] using hlog (-x) (neg_nonneg.mpr hx)

private lemma prop1bRhs_growth {T : ℝ} (hT : 0 < T) {t q η : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T) :
    2 * q * η + 2 * η * prop1bRhs t q η ≤
      64 * (1 + T ^ 2) * (4 + q ^ 2 + η ^ 2) * Real.log (4 + q ^ 2 + η ^ 2) := by
  let R := 4 + q ^ 2 + η ^ 2; let W := Real.log R
  let r := Real.sqrt (1 + q ^ 2); let c := 1 + (2 * (1 + q ^ 2))⁻¹
  let εd := Real.arsinh q - t ^ 2; let δ := r * (2 * t - c * εd); let εη := η - δ
  have hR_ge4 : 4 ≤ R := by dsimp [R]; linarith [sq_nonneg q, sq_nonneg η]
  have hsR_sq : Real.sqrt R ^ 2 = R := Real.sq_sqrt (by linarith)
  have hsR_ge2 : 2 ≤ Real.sqrt R := by
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using Real.sqrt_le_sqrt hR_ge4
  have hW_ge1 : 1 ≤ W := by
    have hexp1 : Real.exp 1 ≤ R :=
      (Real.exp_one_lt_three.le.trans (by norm_num : (3 : ℝ) ≤ 4)).trans hR_ge4
    simpa [W] using Real.log_le_log (Real.exp_pos 1) hexp1
  have h1RW : 1 ≤ Real.sqrt R * W := by nlinarith
  have hr_ge1 : 1 ≤ r := by
    simpa [r] using Real.sqrt_le_sqrt (by linarith [sq_nonneg q] : (1 : ℝ) ≤ 1 + q ^ 2)
  have hr_le : r ≤ Real.sqrt R := Real.sqrt_le_sqrt (by dsimp [R]; linarith [sq_nonneg η])
  have hη_le : |η| ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq (abs_nonneg η), sq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [R]; linarith [sq_nonneg q])
  have hc_abs : |c| ≤ 3 / 2 := by
    have hinv : (2 * (1 + q ^ 2))⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith [sq_nonneg q])
    rw [abs_of_nonneg (by dsimp [c]; positivity)]; dsimp [c]; linarith
  have h1c_abs : |1 + c ^ 2 / 2| ≤ 17 / 8 := by
    have h1 : c ≤ 3 / 2 := by rwa [abs_of_nonneg (by dsimp [c]; positivity)] at hc_abs
    rw [abs_of_nonneg (by positivity)]; nlinarith [show 0 ≤ c by dsimp [c]; positivity]
  have hεd_le : |εd| ≤ (1 + T ^ 2) * W := by
    have hars := abs_arsinh_le_log_four q η
    have ht2 : t ^ 2 ≤ T ^ 2 * W := by nlinarith
    have hst : |t ^ 2| = t ^ 2 := abs_of_nonneg (sq_nonneg t)
    linarith [abs_sub (Real.arsinh q) (t ^ 2)]
  let M : ℝ := (1 + T ^ 2) * Real.sqrt R * W
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hηW : |η| ≤ M := by dsimp [M]; nlinarith [sq_nonneg T]
  have hδ_le : |δ| ≤ 4 * M := by
    have hce : |c * εd| ≤ (3 / 2) * ((1 + T ^ 2) * W) :=
      (abs_mul c εd).symm ▸ mul_le_mul hc_abs hεd_le (abs_nonneg _) (by norm_num)
    have h1 : |2 * t - c * εd| ≤ 4 * (1 + T ^ 2) * W := by
      have h2t : 2 * t ≤ 2 * (1 + T ^ 2) * W := by nlinarith [sq_nonneg (T - 1)]
      linarith [abs_sub (2 * t) (c * εd), show |2 * t| = 2 * t from abs_of_nonneg (by positivity),
        show 0 ≤ (1 + T ^ 2) * W by positivity]
    rw [show δ = r * (2 * t - c * εd) from rfl, abs_mul, abs_of_nonneg (by linarith)]
    calc r * |2 * t - c * εd| ≤ Real.sqrt R * (4 * (1 + T ^ 2) * W) :=
          mul_le_mul hr_le h1 (abs_nonneg _) (by positivity)
      _ = 4 * M := by dsimp [M]; ring
  have hεη_le : |εη| ≤ 5 * M := by linarith [abs_sub η δ]
  have hrhs_le : |prop1bRhs t q η| ≤ 30 * M := by
    have ha : |-(1 + c ^ 2 / 2) * εη| ≤ (17 / 8) * (5 * M) := by
      rw [abs_mul, abs_neg]; exact mul_le_mul h1c_abs hεη_le (abs_nonneg _) (by norm_num)
    have hb : |c * η| ≤ (3 / 2) * M :=
      (abs_mul c η).symm ▸ mul_le_mul hc_abs hηW (abs_nonneg _) (by norm_num)
    have hc : |2 * r * (1 + t)| ≤ 4 * M := by
      rw [abs_of_nonneg (by positivity)]
      calc 2 * r * (1 + t) ≤ 2 * Real.sqrt R * (1 + T) := by gcongr
        _ ≤ 2 * Real.sqrt R * (2 * (1 + T ^ 2)) := by
            gcongr; nlinarith [sq_nonneg (T - 1)]
        _ ≤ 4 * M := by dsimp [M]; nlinarith [sq_nonneg T]
    have hd : |t / r| ≤ M := by
      rw [abs_of_nonneg (by positivity)]
      exact ((div_le_self ht0 hr_ge1).trans ht).trans (by dsimp [M]; nlinarith [sq_nonneg (T - 1)])
    have he : |εd / r| ≤ M := by
      rw [abs_div, abs_of_pos (by linarith : 0 < r)]
      exact (div_le_self (abs_nonneg _) hr_ge1).trans
        (by dsimp [M]; nlinarith [hεd_le, show 0 ≤ (1 + T ^ 2) * W by positivity])
    calc |prop1bRhs t q η|
        = |-(1 + c ^ 2 / 2) * εη - c * η + (2 * r * (1 + t) + t / r) - εd / r| := rfl
      _ ≤ |-(1 + c ^ 2 / 2) * εη - c * η + (2 * r * (1 + t) + t / r)| + |εd / r| :=
          abs_sub _ _
      _ ≤ (|-(1 + c ^ 2 / 2) * εη - c * η| + |2 * r * (1 + t) + t / r|) + |εd / r| :=
          add_le_add_left (abs_add_le _ _) _
      _ ≤ (|-(1 + c ^ 2 / 2) * εη| + |c * η| + (|2 * r * (1 + t)| + |t / r|)) + |εd / r| := by
          linarith [abs_sub (-(1 + c ^ 2 / 2) * εη) (c * η), abs_add_le (2 * r * (1 + t)) (t / r)]
      _ ≤ 30 * M := by linarith
  let A : ℝ := (1 + T ^ 2) * R * W
  have hR_le_A : R ≤ A := by
    have h1 : 1 ≤ (1 + T ^ 2) * W := by nlinarith [sq_nonneg T]
    dsimp [A]; nlinarith
  have h2qη : 2 * q * η ≤ 2 * A := by
    have : 2 * q * η ≤ q ^ 2 + η ^ 2 := by nlinarith [sq_nonneg (q - η)]
    have hR : q ^ 2 + η ^ 2 ≤ R := by dsimp [R]; linarith
    linarith
  have h2ηr : 2 * η * prop1bRhs t q η ≤ 60 * A := (le_abs_self _).trans <| by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |η| * |prop1bRhs t q η| ≤ 2 * Real.sqrt R * (30 * M) :=
          mul_le_mul (by linarith) hrhs_le (abs_nonneg _) (by positivity)
      _ = 60 * (1 + T ^ 2) * (Real.sqrt R ^ 2) * W := by dsimp [M]; ring
      _ = 60 * A := by rw [hsR_sq]; dsimp [A]; ring
  calc 2 * q * η + 2 * η * prop1bRhs t q η ≤ 2 * A + 60 * A := add_le_add h2qη h2ηr
    _ ≤ 64 * A := by
        have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
        linarith
    _ = 64 * (1 + T ^ 2) * (4 + q ^ 2 + η ^ 2) * Real.log (4 + q ^ 2 + η ^ 2) := by
        dsimp [A, R, W]; ring

/-- **Erratum 3b (`Proposition 1`, `main.tex:610-638`, eq. (20b))**: for `f(q) = arsinh q`
tracking `p_d(t) = t²` with `l₁ = l₂ = 1`, `ep = ξ = 0`, `D₁ = L = 1`, the global closed-loop
trajectory under `taskBacksteppingLiteral` exists for all `t ≥ 0` yet `f(q(t)) - p_d(t)` is NOT
uniformly ultimately bounded. -/
theorem erratum_prop1_not_uub :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![Real.arsinh (x 0)]
    let Jinv : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ Real.sqrt (1 + (x 0) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let κ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖taskJacobian f x‖ ^ 2
    let pd : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t ^ 2]
    let pdDot : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![2 * t]
    let ep : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ξ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let D₁ : ℝ := 1
    let L : ℝ := 1
    let l₁ : ℝ := 1
    let l₂ : ℝ := 1
    let dDeltaDP : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) := fun x ↦ -(1 + κ x / 2) • Jinv x
    let dDeltaDt : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t x ↦ WithLp.toLp 2 ![2 * Real.sqrt (1 + (x 0) ^ 2) * (1 + t) +
        t / Real.sqrt (1 + (x 0) ^ 2)]
    ∃ q η υ : ℝ → EuclideanSpace ℝ (Fin 1),
      let p : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ f (q t)
      let δ : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ taskVirtualVelocity Jinv κ l₁ pd pdDot (p t) (q t) t
      let εd : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ p t - pd t
      let εη : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ η t - δ t
      ContDiff ℝ ⊤ f ∧
        (∀ x, (taskJacobian f x).comp (Jinv x) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ∧
        IsTaskProxyTrajectory f p q η ep ξ υ ∧
        (∀ t, 0 ≤ t → ‖ep t‖ < L ∧ ‖ξ t‖ ≤ D₁) ∧
        (∀ t, 0 ≤ t → υ t = taskBacksteppingLiteral f l₂ (dDeltaDP (q t)) (dDeltaDt t (q t))
          (q t) (η t) (εη t) (εd t)) ∧
        ¬ IsUniformlyUltimatelyBounded (fun t ↦ f (q t) - pd t) := by
  intro f Jinv κ pd pdDot ep ξ D₁ L l₁ l₂ dDeltaDP dDeltaDt
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt f ((Real.sqrt (1 + (x 0) ^ 2))⁻¹ •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x :=
    fun x ↦ fderiv_fin1_scalar (Real.hasDerivAt_arsinh (x 0))
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_fin1_scalar Real.contDiff_arsinh
  have hJ_eq : ∀ x, taskJacobian f x =
      (Real.sqrt (1 + (x 0) ^ 2))⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    fun x ↦ by rw [taskJacobian_apply, (hf_fderiv x).fderiv]
  have hJ_inv : ∀ x, (taskJacobian f x).comp (Jinv x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun x ↦ by
    have hpos : Real.sqrt (1 + (x 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hJ_eq x]; dsimp [Jinv]; ext v i
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  have hκ_eq : ∀ x, κ x = (1 + (x 0) ^ 2)⁻¹ := fun x ↦ by
    dsimp [κ]; rw [hJ_eq x, scalar_clm_norm, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
  have hrhs_cd : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ prop1bRhs x.1 x.2.1 x.2.2) := by
    have ht_cd : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ x.1) := contDiff_fst
    have hq_cd : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := contDiff_fst.comp contDiff_snd
    have hη_cd : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ ↦ x.2.2) := contDiff_snd.comp contDiff_snd
    have hq2_cd := (contDiff_const (c := (1 : ℝ))).add (hq_cd.pow 2)
    have hr_cd := hq2_cd.sqrt fun x ↦ by positivity
    have hr_ne : ∀ x : ℝ × ℝ × ℝ, Real.sqrt (1 + x.2.1 ^ 2) ≠ 0 :=
      fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hc_cd := (contDiff_const (c := (1 : ℝ))).add
      (((contDiff_const (c := (2 : ℝ))).mul hq2_cd).inv fun x ↦ by positivity)
    have hεd_cd := (Real.contDiff_arsinh.comp hq_cd).sub (ht_cd.pow 2)
    have hεη_cd := hη_cd.sub
      (hr_cd.mul (((contDiff_const (c := (2 : ℝ))).mul ht_cd).sub (hc_cd.mul hεd_cd)))
    exact ((((contDiff_const (c := (1 : ℝ))).add ((hc_cd.pow 2).div_const 2)).neg.mul hεη_cd).sub
      (hc_cd.mul hη_cd)).add
      ((((contDiff_const (c := (2 : ℝ))).mul hr_cd).mul
        ((contDiff_const (c := (1 : ℝ))).add ht_cd)).add (ht_cd.div hr_cd hr_ne))
      |>.sub (hεd_cd.div hr_cd hr_ne)
  obtain ⟨z, hz, hz_t⟩ := exists_global_ode_three prop1bRhs 0 0 hrhs_cd
    fun _ hT ↦ ⟨_, by positivity, fun _ ht q η ↦ prop1bRhs_growth hT ht.1 ht.2.le⟩
  let q : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![(z t).2.1]
  let η : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![(z t).2.2]
  let υ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
    taskBacksteppingLiteral f l₂ (dDeltaDP (q t)) (dDeltaDt t (q t)) (q t) (η t)
      (η t - taskVirtualVelocity Jinv κ l₁ pd pdDot (f (q t)) (q t) t) (f (q t) - pd t)
  have hυ_eq : ∀ t, υ t = WithLp.toLp 2 ![prop1bRhs t (z t).2.1 (z t).2.2] := fun t ↦ by
    have hr_pos : 0 < Real.sqrt (1 + (z t).2.1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hm_norm : ‖(dDeltaDP (q t)).comp (taskJacobian f (q t))‖ =
        1 + (2 * (1 + (z t).2.1 ^ 2))⁻¹ := by
      have hcomp : (dDeltaDP (q t)).comp (taskJacobian f (q t)) =
          (-(1 + (2 * (1 + (z t).2.1 ^ 2))⁻¹)) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        rw [hJ_eq]; dsimp [dDeltaDP, Jinv]; rw [hκ_eq]; ext v i
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          PiLp.smul_apply, smul_eq_mul, q, Matrix.cons_val_zero]
        field_simp [hr_pos.ne']
      rw [hcomp, scalar_clm_norm, abs_neg, abs_of_nonneg (by positivity)]
    have htask : υ t = taskBacksteppingLiteral f l₂ (dDeltaDP (q t)) (dDeltaDt t (q t))
        (q t) (η t) (η t - taskVirtualVelocity Jinv κ l₁ pd pdDot (f (q t)) (q t) t)
        (f (q t) - pd t) := rfl
    rw [htask, taskBacksteppingLiteral_apply]; ext i; fin_cases i
    rw [hm_norm, hJ_eq, scalar_clm_adjoint]
    dsimp [dDeltaDP, Jinv, dDeltaDt, l₁, l₂, pd, pdDot, f, prop1bRhs]
    rw [taskVirtualVelocity_apply, hκ_eq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, q, η, Matrix.cons_val_zero]
    field_simp [hr_pos.ne']; ring
  have hproxy := taskProxy_fin1_of_ode hz hz_t hf_fderiv fun t _ ↦ hυ_eq t
  have hnouub : ¬ IsUniformlyUltimatelyBounded (fun t ↦ f (q t) - pd t) := by
    intro huub
    obtain ⟨B, hB_pos, T, hT_nn, hbd⟩ := isUniformlyUltimatelyBounded_iff.mp huub
    let q_s : ℝ → ℝ := fun t ↦ (z t).2.1; let η_s : ℝ → ℝ := fun t ↦ (z t).2.2
    let w : ℝ → ℝ := fun t ↦ Real.arsinh (q_s t); let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + q_s t ^ 2)
    let u : ℝ → ℝ := fun t ↦ η_s t / r t
    have hw_bd : ∀ t, T ≤ t → |w t - t ^ 2| ≤ B := fun t ht ↦ by
      have h1 := hbd t ht; rwa [norm_fin1] at h1
    have hq_d : ∀ t, 0 ≤ t → HasDerivWithinAt q_s (η_s t) (Ici 0) t := fun t ht ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
          (hz.hasDerivWithinAt ht))
    have hη_d : ∀ t, 0 ≤ t → HasDerivWithinAt η_s (prop1bRhs t (q_s t) (η_s t)) (Ici 0) t :=
      fun t ht ↦ by
        have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
            (hz.hasDerivWithinAt ht))
        rwa [hz_t t ht] at h
    have hw_d : ∀ t, 0 ≤ t → HasDerivWithinAt w (u t) (Ici 0) t := fun t ht ↦
      (hq_d t ht).arsinh.congr_deriv (by dsimp [u, r]; simp [div_eq_inv_mul, mul_comm])
    have hu_d : ∀ t, 0 ≤ t →
        HasDerivWithinAt u (prop1bRhs t (q_s t) (η_s t) / r t - (q_s t / r t) * u t ^ 2)
          (Ici 0) t := fun t ht ↦ by
      have hr_pos : 0 < r t := Real.sqrt_pos.mpr (by positivity)
      have hr_d : HasDerivWithinAt r (q_s t * η_s t / r t) (Ici 0) t :=
        (((hq_d t ht).pow 2).const_add 1 |>.sqrt
          (by positivity : (0 : ℝ) < 1 + q_s t ^ 2).ne').congr_deriv
          (by dsimp [r]; field_simp [hr_pos.ne'])
      exact ((hη_d t ht).div hr_d hr_pos.ne').congr_deriv (by dsimp [u]; field_simp [hr_pos.ne'])
    let T₁ : ℝ := max T (Real.sqrt (B + 1) + 1)
    have hT₁_nn : 0 ≤ T₁ := hT_nn.trans (le_max_left _ _)
    have hq_ratio : ∀ t, T₁ ≤ t → 7 / 10 < q_s t / r t := fun t ht ↦ by
      have ht_sq : B + 1 < t ^ 2 := by
        have h1 : Real.sqrt (B + 1) ^ 2 < t ^ 2 := by
          nlinarith [Real.sqrt_nonneg (B + 1), le_max_right T (Real.sqrt (B + 1) + 1)]
        rwa [Real.sq_sqrt (by linarith)] at h1
      have hw_ge1 : 1 ≤ w t := by linarith [(abs_le.mp (hw_bd t ((le_max_left T _).trans ht))).1]
      have hq_gt1 : 1 < q_s t := by
        have hsinh1 : (1 : ℝ) < Real.sinh 1 := by
          rw [Real.sinh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_half]
        have h1 := Real.sinh_strictMono.monotone hw_ge1; rw [Real.sinh_arsinh] at h1
        exact hsinh1.trans_le h1
      have hq_pos : 0 < q_s t / r t := div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
      have hsq_lt : (7 / 10 : ℝ) ^ 2 < (q_s t / r t) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity),
          div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [sq_nonneg (q_s t - 1)]
      nlinarith
    let C_B : ℝ := 22 + 5 * B
    have hu_riccati : ∀ t, T₁ ≤ t →
        prop1bRhs t (q_s t) (η_s t) / r t - (q_s t / r t) * u t ^ 2 ≤
          -(1 / 2 : ℝ) * u t ^ 2 + 8 * t + C_B := fun t ht ↦ by
      have ht_nn : 0 ≤ t := hT₁_nn.trans ht
      have hr_pos : 0 < r t := Real.sqrt_pos.mpr (by positivity)
      let c : ℝ := 1 + (2 * (1 + q_s t ^ 2))⁻¹; let εd : ℝ := w t - t ^ 2
      have hc_lo : 1 ≤ c := by
        dsimp [c]; linarith [inv_nonneg.mpr (by positivity : 0 ≤ 2 * (1 + q_s t ^ 2))]
      have hc_hi : c ≤ 3 / 2 := by
        have hinv : (2 * (1 + q_s t ^ 2))⁻¹ ≤ (2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith [sq_nonneg (q_s t)])
        dsimp [c]; linarith
      have hr_inv_le : (r t)⁻¹ ^ 2 ≤ 1 := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (q_s t)])
      have hid : prop1bRhs t (q_s t) (η_s t) / r t - (q_s t / r t) * u t ^ 2 =
          (-(q_s t / r t) * u t ^ 2 - (1 + c ^ 2 / 2 + c) * u t) +
            (2 * (1 + c ^ 2 / 2) + 2 + (r t)⁻¹ ^ 2) * t +
            (2 - (1 + c ^ 2 / 2) * c * εd - εd * (r t)⁻¹ ^ 2) := by
        have hη_eq : η_s t = r t * u t := by dsimp [u]; field_simp [hr_pos.ne']
        have hrhs : prop1bRhs t (q_s t) (η_s t) =
            (-(1 + c ^ 2 / 2) * (r t * u t - r t * (2 * t - c * εd)) - c * (r t * u t)) +
              (2 * r t * (1 + t) + t / r t) - εd / r t := by
          dsimp [prop1bRhs, c, εd, w]; rw [hη_eq]
        rw [hrhs]; field_simp [hr_pos.ne']; ring
      have hquad_u : -(q_s t / r t) * u t ^ 2 - (1 + c ^ 2 / 2 + c) * u t ≤
          -(1 / 2 : ℝ) * u t ^ 2 + 20 := by
        have h2 : -(1 + c ^ 2 / 2 + c) * u t ≤ 4 * |u t| := by
          rw [show -(1 + c ^ 2 / 2 + c) * u t = -((1 + c ^ 2 / 2 + c) * u t) by ring]
          refine (neg_le_abs _).trans ?_
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + c ^ 2 / 2 + c)]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
        nlinarith [hq_ratio t ht, sq_nonneg (u t), sq_nonneg (|u t| - 10), sq_abs (u t)]
      have ht_term : (2 * (1 + c ^ 2 / 2) + 2 + (r t)⁻¹ ^ 2) * t ≤ 8 * t := by
        have hc2 : c ^ 2 ≤ 9 / 4 := by nlinarith [hc_lo, hc_hi]
        exact mul_le_mul_of_nonneg_right (by linarith) ht_nn
      have hεd_abs : |εd| ≤ B := hw_bd t ((le_max_left T _).trans ht)
      have hε_term : 2 - (1 + c ^ 2 / 2) * c * εd - εd * (r t)⁻¹ ^ 2 ≤ 2 + 5 * B := by
        have h1 : -((1 + c ^ 2 / 2) * c * εd) ≤ (51 / 16) * B :=
          (neg_le_abs _).trans <| by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul (by nlinarith) hεd_abs (abs_nonneg _) (by norm_num)
        have h2 : -(εd * (r t)⁻¹ ^ 2) ≤ B :=
          (neg_le_abs _).trans <| by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (r t)⁻¹)]
            exact (mul_le_mul hεd_abs hr_inv_le (sq_nonneg _) hB_pos.le).trans_eq (mul_one B)
        linarith
      rw [hid]; dsimp [C_B]; linarith
    let K : ℝ := max (u T₁ ^ 2) (50 + 10 * B) + 1
    let S : ℝ → ℝ := fun t ↦ Real.sqrt (K + 20 * t)
    have hK_pos : 0 < K := by positivity
    have hS_pos : ∀ t, T₁ ≤ t → 0 < S t := fun t ht ↦
      Real.sqrt_pos.mpr (by linarith [hT₁_nn.trans ht])
    have hu_lt_S : ∀ t, T₁ ≤ t → u t < S t := fun t ht ↦ by
      by_contra hnot; push Not at hnot
      let D : ℝ → ℝ := fun s ↦ u s - S s
      have hu_cont : ContinuousOn u (Icc T₁ t) := fun s hs ↦
        ((hu_d s (hT₁_nn.trans hs.1)).continuousWithinAt).mono fun _ (hr : _ ∈ Icc T₁ t) ↦
          hT₁_nn.trans hr.1
      have hD_cont : ContinuousOn D (Icc T₁ t) :=
        hu_cont.sub ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sqrt)
      let tstar := sInf {s ∈ Icc T₁ t | 0 ≤ D s}
      have htstar_mem : tstar ∈ {s ∈ Icc T₁ t | 0 ≤ D s} :=
        (hD_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
          ⟨t, ⟨ht, le_rfl⟩, sub_nonneg.mpr hnot⟩ ⟨T₁, fun _ hs ↦ hs.1.1⟩
      have hD_T₁ : D T₁ < 0 := by
        have hsq : u T₁ ^ 2 < S T₁ ^ 2 := by
          dsimp [S]; rw [Real.sq_sqrt (by linarith)]
          linarith [le_max_left (u T₁ ^ 2) (50 + 10 * B)]
        nlinarith [hS_pos T₁ le_rfl]
      have hlt_tstar : T₁ < tstar := lt_of_le_of_ne htstar_mem.1.1
        (fun h ↦ by linarith [h ▸ htstar_mem.2, hD_T₁])
      have hneg_Ico : ∀ s ∈ Ico T₁ tstar, D s < 0 := fun s hs ↦ by
        by_contra hge
        exact (not_le_of_gt hs.2) (csInf_le ⟨T₁, fun _ hr ↦ hr.1.1⟩
          ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
      have hD_tstar : D tstar = 0 := by
        have hcont : ContinuousWithinAt D (Ico T₁ tstar) tstar :=
          (hD_cont tstar htstar_mem.1).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩
        have hne : (𝓝[Ico T₁ tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hlt_tstar]; infer_instance
        exact le_antisymm (le_of_tendsto hcont (eventually_nhdsWithin_of_forall
          fun s hs ↦ (hneg_Ico s hs).le)) htstar_mem.2
      have hS_tstar_d : HasDerivAt S (10 / S tstar) tstar := by
        have hlin : HasDerivAt (fun s ↦ K + 20 * s) 20 tstar := by
          simpa using ((hasDerivAt_id tstar).const_mul 20).const_add K
        exact (hlin.sqrt (by dsimp; linarith [hT₁_nn.trans_lt hlt_tstar])).congr_deriv
          (by dsimp [S]; field_simp [(hS_pos tstar htstar_mem.1.1).ne']; ring)
      have hD_tstar_d := ((hu_d tstar (hT₁_nn.trans htstar_mem.1.1)).hasDerivAt
        (Ici_mem_nhds (hT₁_nn.trans_lt hlt_tstar))).sub hS_tstar_d
      have hD'_neg : (prop1bRhs tstar (q_s tstar) (η_s tstar) / r tstar -
          (q_s tstar / r tstar) * u tstar ^ 2) - 10 / S tstar < 0 := by
        have hric := hu_riccati tstar htstar_mem.1.1
        rw [show u tstar = S tstar by dsimp [D] at hD_tstar; linarith,
          Real.sq_sqrt (by linarith [hT₁_nn.trans htstar_mem.1.1])] at hric ⊢
        have hK_gt : 2 * C_B < K := by
          dsimp [K, C_B]; linarith [le_max_right (u T₁ ^ 2) (50 + 10 * B)]
        linarith [div_pos (by norm_num : (0 : ℝ) < 10) (hS_pos tstar htstar_mem.1.1)]
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hD_tstar_d).mono_left
        (nhdsWithin_mono tstar fun _ (h : _ ∈ Iio tstar) ↦ ne_of_lt h)
      obtain ⟨s, hs_neg, hs_lt⟩ := ((hslope.eventually (Iio_mem_nhds hD'_neg)).and
        (Ioo_mem_nhdsLT hlt_tstar)).exists
      have hden_neg : s - tstar < 0 := sub_neg.mpr hs_lt.2
      have hmul := mul_pos_of_neg_of_neg (by simpa [slope_def_field] using hs_neg) hden_neg
      rw [div_mul_cancel₀ _ hden_neg.ne] at hmul
      exact absurd (by linarith : 0 < D s) (not_lt.mpr (hneg_Ico s ⟨hs_lt.1.le, hs_lt.2⟩).le)
    let g : ℝ → ℝ := fun t ↦ w t - (1 / 30 : ℝ) * (K + 20 * t) * S t
    have hw_cont : ContinuousOn w (Ici T₁) := fun s hs ↦
      ((hw_d s (hT₁_nn.trans hs)).continuousWithinAt).mono fun _ (hr : _ ∈ Ici T₁) ↦
        hT₁_nn.trans hr
    have hg_cont : ContinuousOn g (Ici T₁) :=
      hw_cont.sub ((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul continuousOn_id))).mul
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sqrt))
    have hg_d : ∀ t ∈ Ici T₁, HasDerivWithinAt g (u t - S t) (Ici t) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun s ↦ K + 20 * s) 20 t := by
        simpa using ((hasDerivAt_id t).const_mul 20).const_add K
      have hS_d : HasDerivAt S (10 / S t) t :=
        (hlin.sqrt (by dsimp; linarith [hT₁_nn.trans ht])).congr_deriv
          (by dsimp [S]; field_simp [(hS_pos t ht).ne']; ring)
      have hprod : HasDerivAt (fun s ↦ (1 / 30 : ℝ) * (K + 20 * s) * S s) (S t) t := by
        refine ((hlin.const_mul (1 / 30 : ℝ)).mul hS_d).congr_deriv ?_
        have hS2 : S t * S t = K + 20 * t := Real.mul_self_sqrt (by linarith [hT₁_nn.trans ht])
        field_simp [(hS_pos t ht).ne']; nlinarith
      exact ((hw_d t (hT₁_nn.trans ht)).mono (Ici_subset_Ici.mpr (hT₁_nn.trans ht))).sub
        hprod.hasDerivWithinAt
    let t₂ : ℝ := max T₁ (max K (max 100 (10 * (|g T₁| + B + 1))))
    have ht₂_T₁ : T₁ ≤ t₂ := le_max_left _ _
    have ht₂_K : K ≤ t₂ := (le_max_left _ _).trans (le_max_right _ _)
    have ht₂_100 : 100 ≤ t₂ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have ht₂_g : 10 * (|g T₁| + B + 1) ≤ t₂ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hg_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hg_cont hg_d
      (fun s hs ↦ by simpa using (hu_lt_S s hs).le) ht₂_T₁
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hg_le
    have hsqrt_le : Real.sqrt t₂ ≤ t₂ / 10 := by
      have h10 : 10 ≤ Real.sqrt t₂ := by
        simpa [show (100 : ℝ) = 10 ^ 2 by norm_num] using Real.sqrt_le_sqrt ht₂_100
      nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ t₂)]
    have hpoly_le : (1 / 30 : ℝ) * (K + 20 * t₂) * S t₂ ≤ (7 / 20 : ℝ) * t₂ ^ 2 := by
      have hS_le : S t₂ ≤ 5 * Real.sqrt t₂ := by
        calc S t₂ = Real.sqrt (K + 20 * t₂) := rfl
          _ ≤ Real.sqrt (25 * t₂) := Real.sqrt_le_sqrt (by linarith)
          _ = 5 * Real.sqrt t₂ := by
              rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : K + 20 * t₂ ≤ 21 * t₂)
        (by norm_num : (0 : ℝ) ≤ 1 / 30)) hS_le (Real.sqrt_nonneg _) (by linarith)
      have h3 : (1 / 30 : ℝ) * (21 * t₂) * (5 * Real.sqrt t₂) ≤
          (1 / 30 : ℝ) * (21 * t₂) * (5 * (t₂ / 10)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) (by linarith)
      linarith
    have hw_lo : t₂ ^ 2 - B ≤ w t₂ := by
      linarith [(abs_le.mp (hw_bd t₂ ((le_max_left T _).trans ht₂_T₁))).1]
    have hw_up : w t₂ = g t₂ + (1 / 30 : ℝ) * (K + 20 * t₂) * S t₂ := by dsimp [g]; ring
    nlinarith [le_abs_self (g T₁)]
  exact ⟨q, η, υ, hf_cd, hJ_inv, hproxy, fun _ _ ↦ ⟨by simp [ep, L], by simp [ξ, D₁]⟩,
    fun _ _ ↦ rfl, hnouub⟩

/-! ### 4. Theorem 3: Literal Eq. (21a) `∂h̄/∂q` Typo and Safety Exit -/

/-- Literal eq. (21a) CBF drift-and-barrier term `Φ₀` from `main.tex:647`, containing the
misprint `∂h̄/∂q` in place of `∂h̄/∂p` in the first two terms (forcing `k = n`). -/
noncomputable def taskCbfPhi0Literal {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D₁ L β lam γ : ℝ) (p q η ωHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let dQ := taskAuxBarrierFDerivQ h f β p q η
  dQ (fderiv ℝ f q η + ωHat) - ‖dQ.comp (fderiv ℝ f q)‖ * (D₁ + L) - ‖dQ‖ * D₁ +
    γ * taskAuxBarrier h f D₁ L β lam p q η

theorem taskCbfPhi0Literal_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D₁ L β lam γ : ℝ) (p q η ωHat : EuclideanSpace ℝ (Fin n)) :
    taskCbfPhi0Literal h f D₁ L β lam γ p q η ωHat =
      let dQ := taskAuxBarrierFDerivQ h f β p q η
      dQ (fderiv ℝ f q η + ωHat) - ‖dQ.comp (fderiv ℝ f q)‖ * (D₁ + L) - ‖dQ‖ * D₁ +
        γ * taskAuxBarrier h f D₁ L β lam p q η := by rfl

@[simp, grind =]
theorem taskCbfPhi0Literal_apply {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D₁ L β lam γ : ℝ) (p q η ωHat : EuclideanSpace ℝ (Fin n)) :
    taskCbfPhi0Literal h f D₁ L β lam γ p q η ωHat =
      let dQ := taskAuxBarrierFDerivQ h f β p q η
      dQ (fderiv ℝ f q η + ωHat) - ‖dQ.comp (fderiv ℝ f q)‖ * (D₁ + L) - ‖dQ‖ * D₁ +
        γ * taskAuxBarrier h f D₁ L β lam p q η := by rfl

/-- **Erratum 4 (`Theorem 3`, `main.tex:641-655`, eq. (21a))**: for `n = k = 1`, `f = id`,
`h(p) = 1 - p₀²`, `β = 1`, `lam = 3`, `γ = 10`, `D₁ = L = 1`, `ep = ξ = 0`, the smooth Lipschitz
feedback `υ_law(p, η) = -10 η - 25 p` satisfies `taskCbfPhi0Literal + ⟪Φ₁, υ_law⟫ = 10 > 0`
globally, with `0 < h(p(0)) = 1` and `0 ≤ h̄(0) = 1`, yet exits `safeSet h` at `t = 1 / 5`. -/
theorem erratum_theorem3_task_cbf_exit :
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ 1 - (p 0) ^ 2
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let β : ℝ := 1
    let lam : ℝ := 3
    let γ : ℝ := 10
    let D₁ : ℝ := 1
    let L : ℝ := 1
    let q : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![100 * t * Real.exp (-5 * t)]
    let p : ℝ → EuclideanSpace ℝ (Fin 1) := q
    let η : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 ![100 * (1 - 5 * t) * Real.exp (-5 * t)]
    let ep : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ξ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let ωHat : ℝ → EuclideanSpace ℝ (Fin 1) := η
    let υLaw : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun x ↦ (-10 : ℝ) • x.2 - (25 : ℝ) • x.1
    let υ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ υLaw (p t, η t)
    ContDiff ℝ 2 h ∧ ContDiff ℝ 2 f ∧ IsTaskProxyTrajectory f p q η ep ξ υ ∧
      0 < h (p 0) ∧ 0 ≤ taskAuxBarrier h f D₁ L β lam (p 0) (q 0) (η 0) ∧
      (∀ t, 0 ≤ t → ‖ep t‖ < L ∧ ‖ξ t‖ ≤ D₁ ∧ ep t = virtualTrackingError (ωHat t) (η t)) ∧
      (∀ p' q' η' ωHat',
        0 < taskCbfPhi0Literal h f D₁ L β lam γ p' q' η' ωHat' +
          ⟪taskCbfPhi1 h f p' q', υLaw (p', η')⟫) ∧
      LipschitzWith 35 υLaw ∧
      (∀ t, 0 ≤ t →
        0 ≤ taskCbfPhi0Literal h f D₁ L β lam γ (p t) (q t) (η t) (ωHat t) +
          ⟪taskCbfPhi1 h f (p t) (q t), υ t⟫) ∧
      h (p (1 / 5)) < 0 ∧ ¬ IsSafeTrajectory h p := by
  intro h f β lam γ D₁ L q p η ep ξ ωHat υLaw υ
  have hf_cd : ContDiff ℝ 2 f := contDiff_id
  have hh_cd : ContDiff ℝ 2 h :=
    contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2)
  have hh_fderiv : ∀ p' : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt h ((-2 * p' 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) p' := fun p' ↦
    ((hasFDerivAt_const (1 : ℝ) p').sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := p').pow 2)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
  have hgrad_eq : ∀ p', ∇ h p' = WithLp.toLp 2 ![-2 * p' 0] := fun p' ↦ by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, (hh_fderiv p').fderiv, inner_fin1]; simp [smul_eq_mul]
  have hf_fderiv : ∀ q', fderiv ℝ f q' =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun q' ↦ by dsimp [f]; exact fderiv_id
  have hdQ_clm_zero : ∀ p' q' η', taskAuxBarrierFDerivQ h f β p' q' η' = 0 := fun p' q' η' ↦
    ContinuousLinearMap.ext fun vq ↦ by
      have hfn : fderiv ℝ f =
          Function.const _ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
        funext hf_fderiv
      have hf2 : fderiv ℝ (fderiv ℝ f) q' = 0 := by rw [hfn]; exact (hasFDerivAt_const _ q').fderiv
      rw [taskAuxBarrierFDerivQ_apply, hf2]; simp
  have hpb_eq : ∀ p' q', taskPullbackGrad h f p' q' = WithLp.toLp 2 ![-2 * p' 0] := fun p' q' ↦ by
    apply ext_inner_right ℝ; intro v
    rw [inner_taskPullbackGrad_left, (hh_fderiv p').fderiv, hf_fderiv q', inner_fin1]
    simp [smul_eq_mul]
  have hlit_val : ∀ p' q' η' ωHat',
      taskCbfPhi0Literal h f D₁ L β lam γ p' q' η' ωHat' +
        ⟪taskCbfPhi1 h f p' q', υLaw (p', η')⟫ = 10 := fun p' q' η' ωHat' ↦ by
    rw [taskCbfPhi0Literal_apply, taskAuxBarrier_apply, taskCbfPhi1_apply, hdQ_clm_zero,
      hf_fderiv q', hgrad_eq p', hpb_eq p' q']
    simp only [ContinuousLinearMap.zero_comp, zero_apply, norm_zero, zero_mul,
      sub_zero, ContinuousLinearMap.id_apply, inner_fin1, norm_fin1, sq_abs]
    dsimp [h, D₁, L, β, lam, γ, υLaw]; simp; ring
  have hproxy : IsTaskProxyTrajectory f p q η ep ξ υ := by
    refine isTaskProxyTrajectory_iff.mpr fun t _ ↦ ?_
    have hexp : HasDerivAt (fun s ↦ Real.exp (-5 * s)) (-5 * Real.exp (-5 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-5 : ℝ)).exp
    have hq_sc : HasDerivAt (fun s ↦ 100 * s * Real.exp (-5 * s))
        (100 * (1 - 5 * t) * Real.exp (-5 * t)) t :=
      (((hasDerivAt_id t).const_mul (100 : ℝ)).mul hexp).congr_deriv (by simp; ring)
    have hη_sc : HasDerivAt (fun s ↦ 100 * (1 - 5 * s) * Real.exp (-5 * s))
        (-10 * (100 * (1 - 5 * t) * Real.exp (-5 * t)) -
          25 * (100 * t * Real.exp (-5 * t))) t :=
      (((((hasDerivAt_id t).const_mul 5).const_sub 1).const_mul 100).mul hexp).congr_deriv
        (by simp; ring)
    have hq_d : HasDerivWithinAt q (η t + ep t + ξ t) (Ici 0) t :=
      hasDerivWithinAt_fin1_iff.mpr <| hq_sc.hasDerivWithinAt.congr_deriv (by simp [η, ep, ξ])
    have hp_d : HasDerivWithinAt p (fderiv ℝ f (q t) (η t) + fderiv ℝ f (q t) (ep t + ξ t))
        (Ici 0) t := by rw [hf_fderiv (q t)]; exact hq_d.congr_deriv (by simp [ep, ξ])
    have hη_d : HasDerivWithinAt η (υ t) (Ici 0) t :=
      hasDerivWithinAt_fin1_iff.mpr <|
        hη_sc.hasDerivWithinAt.congr_deriv (by simp [υ, υLaw, p, q, η])
    exact ⟨rfl, hq_d, hp_d, hη_d⟩
  have hlip : LipschitzWith 35 υLaw := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : υLaw x - υLaw y = (-10 : ℝ) • (x.2 - y.2) - (25 : ℝ) • (x.1 - y.1) := by
      ext i; fin_cases i; simp [υLaw]; ring
    rw [hsub]
    calc ‖(-10 : ℝ) • (x.2 - y.2) - (25 : ℝ) • (x.1 - y.1)‖
        ≤ ‖(-10 : ℝ) • (x.2 - y.2)‖ + ‖(25 : ℝ) • (x.1 - y.1)‖ := norm_sub_le _ _
      _ = 10 * ‖x.2 - y.2‖ + 25 * ‖x.1 - y.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num
      _ ≤ ((35 : NNReal) : ℝ) * ‖x - y‖ := by
          have h1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
          have h2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
          norm_num; linarith
  have hh0 : 0 < h (p 0) := by dsimp [h, p, q]; simp
  have hhBar0 : 0 ≤ taskAuxBarrier h f D₁ L β lam (p 0) (q 0) (η 0) := by
    rw [taskAuxBarrier_apply, hgrad_eq (p 0), hpb_eq (p 0) (q 0)]
    have hp0_0 : p 0 0 = 0 := by dsimp [p, q]; simp
    simp [hp0_0, inner_fin1, norm_fin1, h, D₁, L, β, lam]; norm_num
  have hexit : h (p (1 / 5)) < 0 := by
    have hp_val : p (1 / 5) 0 = 20 * Real.exp (-1) := by dsimp [p, q]; simp; ring
    have hgt : 1 < 20 * Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
    dsimp [h]; rw [hp_val]; nlinarith
  exact ⟨hh_cd, hf_cd, hproxy, hh0, hhBar0, fun t _ ↦ ⟨by simp [ep, L], by simp [ξ, D₁], by
      ext i; simp [ep, ωHat, virtualTrackingError_apply]⟩,
    fun p' q' η' ωHat' ↦ by rw [hlit_val]; norm_num, hlip,
    fun t _ ↦ by rw [hlit_val]; norm_num, hexit,
    fun hsafe ↦ absurd (isSafeTrajectory_iff.mp hsafe (1 / 5) (by norm_num)) (not_le.mpr hexit)⟩

end Papers.arxiv_2309_04839
