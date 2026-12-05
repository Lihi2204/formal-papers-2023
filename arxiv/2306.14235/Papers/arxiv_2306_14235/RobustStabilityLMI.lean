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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2306_14235.MatrixFactorizations

import PaperLib.Analysis.Matrix.SchurLoewner
import PaperLib.LinearAlgebra.Matrix.AlbertSchur

/-!
# Robust Q-Stability LMI and Lyapunov Congruence for `arXiv:2306.14235`

Lyapunov congruence inequality, exponential transition-matrix power decay, cross-term spectral
norm bounds, and the robust `Q`-stability LMI (Lemma 20, Equation (20)–(21), and Lemma 5(a))
under standard Lean axioms:

- Definition and positivity/sandwich bounds for the Lemma 20 constants `lambdaRate`, `muTilde`,
  `sConst`, `CPConst`, `omegaConst`, `epsBar`, and the diagonal Lyapunov matrix `PMat`.
- Lyapunov congruence inequality `posSemidef_lambda_PMat_sub_MMat_congr` (Equation (21)) and
  power-norm decay `spectralNorm_MMat_pow_le` (for Lemma 5(a)).
- Norm bound `spectralNorm_PMat_mul_MMat_le`, the robust `Q`-stability block LMI
  `posSemidef_LMI_eps` (Lemma 20, Equation (20)), and its quadratic form consequence
  `robust_Q_stability_quad`.
-/

public section

namespace Papers.arxiv_2306_14235

open scoped InnerProductSpace Matrix MatrixOrder

section Lemma20Constants

/-- Scalar parameter `s_k = 4` in Lemma 20 of `arXiv:2306.14235`. -/
def sConst : ℝ := 4

/-- Definitional unfolding of `sConst`. -/
theorem sConst_def : sConst = 4 := (rfl)

/-- Positivity of `sConst`. -/
theorem sConst_pos : 0 < sConst := by rw [sConst_def]; norm_num

variable {ι : Type*} {β : ι → Type*} {α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Lyapunov contraction rate `λ_k = 1 - η α_k / 2`. -/
noncomputable def lambdaRate (P : ProblemData ι β α) (αk : ℝ) : ℝ := 1 - P.η * αk / 2

/-- Definitional unfolding of `lambdaRate`. -/
theorem lambdaRate_def (P : ProblemData ι β α) (αk : ℝ) :
    lambdaRate P αk = 1 - P.η * αk / 2 := (rfl)

/-- Congruence lower-bound margin `μ̃_k = (η α_k / 4) / (1 + 16 (1 - η α_k)^2 L_g^2 / η^2)`. -/
noncomputable def muTilde (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  (P.η * αk / 4) / (1 + 16 * (1 - P.η * αk) ^ 2 * P.Lg ^ 2 / P.η ^ 2)

/-- Definitional unfolding of `muTilde`. -/
theorem muTilde_def (P : ProblemData ι β α) (αk : ℝ) :
    muTilde P αk =
      (P.η * αk / 4) / (1 + 16 * (1 - P.η * αk) ^ 2 * P.Lg ^ 2 / P.η ^ 2) := (rfl)

/-- Lyapunov weight scalar `C_k^P = (3 / 2 * s_k + 1) / μ̃_k`. -/
noncomputable def CPConst (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  (3 / 2 * sConst + 1) / muTilde P αk

/-- Definitional unfolding of `CPConst`. -/
theorem CPConst_def (P : ProblemData ι β α) (αk : ℝ) :
    CPConst P αk = (3 / 2 * sConst + 1) / muTilde P αk := (rfl)

/-- Perturbation LMI parameter `ω_k = 3 C_k^P / ν^{min} + (C_k^P)^2 (1 - η α_k)^2 / (ν^{min})^3`. -/
noncomputable def omegaConst (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  3 * CPConst P αk / nuMin ι β P.Ωg P.η +
    (CPConst P αk) ^ 2 * (1 - P.η * αk) ^ 2 / (nuMin ι β P.Ωg P.η) ^ 3

/-- Definitional unfolding of `omegaConst`. -/
theorem omegaConst_def (P : ProblemData ι β α) (αk : ℝ) :
    omegaConst P αk = 3 * CPConst P αk / nuMin ι β P.Ωg P.η +
      (CPConst P αk) ^ 2 * (1 - P.η * αk) ^ 2 / (nuMin ι β P.Ωg P.η) ^ 3 := (rfl)

/-- Upper threshold `ε̄_k` on the robust-stability scaling `ε_k` in Lemma 20. -/
noncomputable def epsBar (P : ProblemData ι β α) (αk : ℝ) : ℝ :=
  min (Real.sqrt (2 * nuMin ι β P.Ωg P.η / CPConst P αk))
    ((nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2) / (2 * CPConst P αk * (1 - P.η * αk)))

/-- Definitional unfolding of `epsBar`. -/
theorem epsBar_def (P : ProblemData ι β α) (αk : ℝ) :
    epsBar P αk = min (Real.sqrt (2 * nuMin ι β P.Ωg P.η / CPConst P αk))
      ((nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2) / (2 * CPConst P αk * (1 - P.η * αk))) := (rfl)

/-- Diagonal Lyapunov matrix `P_k = C_k^P diag(1 / h)`. -/
noncomputable def PMat (P : ProblemData ι β α) (αk : ℝ) (h : LowerSpace ι β) :
    Matrix (Σ i, β i) (Σ i, β i) ℝ :=
  CPConst P αk • diagInv h

/-- Definitional unfolding of `PMat`. -/
theorem PMat_def (P : ProblemData ι β α) (αk : ℝ) (h : LowerSpace ι β) :
    PMat P αk h = CPConst P αk • diagInv h := (rfl)

/-- Entrywise evaluation of `PMat`. -/
@[simp] theorem PMat_apply (P : ProblemData ι β α) (αk : ℝ) (h : LowerSpace ι β)
    (p q : Σ i, β i) :
    PMat P αk h p q = if p = q then CPConst P αk * (h.ofLp p)⁻¹ else 0 := by
  simp only [PMat_def, Matrix.smul_apply, diagInv_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma mul_two_Lg_sq_eta_le_one (P : ProblemData ι β α) {αk : ℝ}
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) :
    αk * (2 * (P.Lg ^ 2 / P.η + P.η)) ≤ 1 := by
  have hden : 0 < 2 * (P.Lg ^ 2 / P.η + P.η) := by
    have : 0 ≤ P.Lg ^ 2 / P.η := div_nonneg (sq_nonneg P.Lg) P.hη_pos.le
    linarith [P.hη_pos]
  exact (le_div_iff₀ hden).mp (by simpa only [one_div] using hα_le)

private lemma two_mul_Lg_le_Lg_sq_div_eta_add_eta (P : ProblemData ι β α) :
    2 * P.Lg ≤ P.Lg ^ 2 / P.η + P.η := by
  have hsq : 0 ≤ (P.Lg - P.η) ^ 2 / P.η := div_nonneg (sq_nonneg _) P.hη_pos.le
  have hid : (P.Lg - P.η) ^ 2 / P.η = P.Lg ^ 2 / P.η + P.η - 2 * P.Lg := by
    field_simp [P.hη_pos.ne']; ring
  linarith

private lemma le_inv_Lg_add_eta (P : ProblemData ι β α) {αk : ℝ}
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) : αk ≤ 1 / (P.Lg + P.η) := by
  refine hα_le.trans (div_le_div_of_nonneg_left one_pos.le
    (add_pos_of_nonneg_of_pos P.hLg_nonneg P.hη_pos) ?_)
  have hLg : 0 ≤ P.Lg ^ 2 / P.η := div_nonneg (sq_nonneg P.Lg) P.hη_pos.le
  linarith [two_mul_Lg_le_Lg_sq_div_eta_add_eta P, P.hη_pos, P.hLg_nonneg]

/-- Step-size bound `η α_k ≤ 1 / 2` when `α_k ≤ 1 / (2 (L_g^2 / η + η))`. -/
theorem eta_mul_le_half (P : ProblemData ι β α) {αk : ℝ}
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) : P.η * αk ≤ 1 / 2 := by
  have h1 := mul_two_Lg_sq_eta_le_one P hα_le
  have hLg : 0 ≤ P.Lg ^ 2 / P.η := div_nonneg (sq_nonneg P.Lg) P.hη_pos.le
  rcases le_or_gt αk 0 with hle | hlt
  · have : P.η * αk ≤ 0 := mul_nonpos_of_nonneg_of_nonpos P.hη_pos.le hle
    linarith
  · have : 2 * P.η * αk ≤ αk * (2 * (P.Lg ^ 2 / P.η + P.η)) := by nlinarith
    linarith

private lemma Lg_mul_le_quarter (P : ProblemData ι β α) {αk : ℝ}
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) : P.Lg * αk ≤ 1 / 4 := by
  have h1 := mul_two_Lg_sq_eta_le_one P hα_le
  have ham := two_mul_Lg_le_Lg_sq_div_eta_add_eta P
  rcases le_or_gt αk 0 with hle | hlt
  · have : P.Lg * αk ≤ 0 := mul_nonpos_of_nonneg_of_nonpos P.hLg_nonneg hle
    linarith
  · have : 4 * (P.Lg * αk) ≤ αk * (2 * (P.Lg ^ 2 / P.η + P.η)) := by nlinarith
    linarith

/-- Strict positivity `0 < 1 - η α_k`. -/
theorem one_sub_eta_mul_pos (P : ProblemData ι β α) {αk : ℝ}
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) : 0 < 1 - P.η * αk := by
  linarith [eta_mul_le_half P hα_le]

/-- Strict positivity `0 < λ_k`. -/
theorem lambdaRate_pos (P : ProblemData ι β α) {αk : ℝ}
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) : 0 < lambdaRate P αk := by
  rw [lambdaRate_def]; linarith [eta_mul_le_half P hα_le]

/-- Contraction bound `λ_k < 1` for positive `α_k`. -/
theorem lambdaRate_lt_one (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk) :
    lambdaRate P αk < 1 := by
  rw [lambdaRate_def]; linarith [mul_pos P.hη_pos hα_pos]

/-- Strict positivity `0 < μ̃_k`. -/
theorem muTilde_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk) :
    0 < muTilde P αk := by
  rw [muTilde_def]
  exact div_pos (by linarith [mul_pos P.hη_pos hα_pos]) (by positivity)

/-- Strict positivity `0 < C_k^P`. -/
theorem CPConst_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk) :
    0 < CPConst P αk := by
  rw [CPConst_def, sConst_def]; exact div_pos (by norm_num) (muTilde_pos P hα_pos)

/-- Cancellation identity `μ̃_k C_k^P = 3 / 2 * s_k + 1 = 7`. -/
theorem muTilde_mul_CPConst (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk) :
    muTilde P αk * CPConst P αk = 3 / 2 * sConst + 1 := by
  rw [CPConst_def]; exact mul_div_cancel₀ _ (muTilde_pos P hα_pos).ne'

/-- Strict positivity `0 < ω_k`. -/
theorem omegaConst_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk) :
    0 < omegaConst P αk := by
  rw [omegaConst_def]
  have h1 : 0 < 3 * CPConst P αk / nuMin ι β P.Ωg P.η :=
    div_pos (mul_pos (by norm_num) (CPConst_pos P hα_pos)) (nuMin_pos ι β)
  have hnu := (nuMin_pos ι β (Ωg := P.Ωg) (η := P.η)).le
  linarith [show 0 ≤ (CPConst P αk) ^ 2 * (1 - P.η * αk) ^ 2 /
    (nuMin ι β P.Ωg P.η) ^ 3 by positivity]

/-- Strict positivity `0 < ε̄_k`. -/
theorem epsBar_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) : 0 < epsBar P αk := by
  rw [epsBar_def]
  exact lt_min (Real.sqrt_pos.mpr
      (div_pos (mul_pos two_pos (nuMin_pos ι β)) (CPConst_pos P hα_pos)))
    (div_pos (Real.rpow_pos_of_pos (nuMin_pos ι β) _)
      (mul_pos (mul_pos two_pos (CPConst_pos P hα_pos)) (one_sub_eta_mul_pos P hα_le)))

/-- Symmetry of `PMat P αk h`. -/
theorem PMat_isSymm (P : ProblemData ι β α) (αk : ℝ) (h : LowerSpace ι β) :
    (PMat P αk h).IsSymm := by
  rw [PMat_def, diagInv_def]; exact (Matrix.isSymm_diagonal _).smul _

/-- Positive definiteness of `PMat P αk h` on `posSimplexProd ι β`. -/
theorem PMat_posDef (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    {h : LowerSpace ι β} (hh : h ∈ posSimplexProd ι β) : (PMat P αk h).PosDef := by
  have hh' := (mem_posSimplexProd_iff.mp hh).2
  rw [PMat_def, diagInv_def, ← Matrix.diagonal_smul]
  exact Matrix.PosDef.diagonal fun p ↦ mul_pos (CPConst_pos P hα_pos) (inv_pos.mpr (hh' p))

/-- Lower Loewner bound `C_k^P I ⪯ P_k` on `posSimplexProd ι β`. -/
theorem posSemidef_PMat_sub (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    {h : LowerSpace ι β} (hh : h ∈ posSimplexProd ι β) :
    (PMat P αk h - CPConst P αk • 1).PosSemidef := by
  have hh' := mem_posSimplexProd_iff.mp hh
  rw [show PMat P αk h - CPConst P αk • (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) =
      Matrix.diagonal (fun p ↦ CPConst P αk * ((h.ofLp p)⁻¹ - 1)) by
    ext p q
    simp only [PMat_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring]
  refine Matrix.posSemidef_diagonal_iff.mpr fun ⟨i, j⟩ ↦ ?_
  have hi := (mem_simplexProd_iff.mp hh'.1) i
  have hle1 : h.ofLp ⟨i, j⟩ ≤ 1 := by
    simpa [hi.2] using Finset.single_le_sum (fun j' _ ↦ hi.1 j') (Finset.mem_univ j)
  exact mul_nonneg (CPConst_pos P hα_pos).le (by linarith [(one_le_inv₀ (hh'.2 ⟨i, j⟩)).mpr hle1])

/-- Upper Loewner bound `P_k ⪯ (C_k^P / ν^{min}) I` on `interiorSimplexProd`. -/
theorem posSemidef_sub_PMat (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    {h : LowerSpace ι β} (hh : h ∈ interiorSimplexProd ι β P.Ωg P.η) :
    ((CPConst P αk / nuMin ι β P.Ωg P.η) • 1 - PMat P αk h).PosSemidef := by
  rw [interiorSimplexProd_def] at hh
  have hh' := mem_nuMinSimplexProd_iff.mp hh
  rw [show (CPConst P αk / nuMin ι β P.Ωg P.η) •
        (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) - PMat P αk h =
      Matrix.diagonal (fun p ↦ CPConst P αk * ((nuMin ι β P.Ωg P.η)⁻¹ - (h.ofLp p)⁻¹)) by
    ext p q
    simp only [PMat_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring]
  exact Matrix.posSemidef_diagonal_iff.mpr fun p ↦
    mul_nonneg (CPConst_pos P hα_pos).le (by linarith [inv_anti₀ (nuMin_pos ι β) (hh'.2 p)])

end Lemma20Constants

section LyapunovCongruence

private lemma toEuclideanLin_mul {κ₁ κ₂ κ₃ : Type*} [Fintype κ₂] [DecidableEq κ₂]
    [Fintype κ₃] [DecidableEq κ₃] (A : Matrix κ₁ κ₂ ℝ) (B : Matrix κ₂ κ₃ ℝ)
    (x : EuclideanSpace ℝ κ₃) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext p; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_adj {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] (R : Matrix κ₁ κ₂ ℝ)
    (w : EuclideanSpace ℝ κ₁) (x : EuclideanSpace ℝ κ₂) :
    ⟪Rᵀ.toEuclideanLin w, x⟫_ℝ = ⟪w, R.toEuclideanLin x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  change x.ofLp ⬝ᵥ (Rᵀ *ᵥ w.ofLp) = (R *ᵥ x.ofLp) ⬝ᵥ w.ofLp
  rw [Matrix.mulVec_transpose, dotProduct_comm _ w.ofLp, Matrix.dotProduct_mulVec, dotProduct_comm]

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

private lemma norm_sq_toEuclideanLin_eq {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₂] (R : Matrix κ₁ κ₂ ℝ) (x : EuclideanSpace ℝ κ₂) :
    ‖R.toEuclideanLin x‖ ^ 2 = ⟪x, (Rᵀ * R).toEuclideanLin x⟫_ℝ := by
  classical
  rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_adj, ← toEuclideanLin_mul,
    real_inner_comm]

private lemma posDef_of_sub_smul_one_posSemidef {κ : Type*} [Finite κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} {c : ℝ} (hc : 0 < c) (hM : (M - c • 1).PosSemidef) : M.PosDef := by
  have := Fintype.ofFinite κ
  have hSym : M.IsHermitian := by
    have hc1 : (c • (1 : Matrix κ κ ℝ)).IsHermitian :=
      Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)
    simpa only [sub_add_cancel] using hM.isHermitian.add hc1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSym fun x hx ↦ ?_
  have hq := hM.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  have hne : WithLp.toLp 2 x ≠ 0 := fun h0 ↦ hx (by
    ext p; exact congrArg (fun v : EuclideanSpace ℝ κ ↦ v.ofLp p) h0)
  have hn : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [EuclideanSpace.norm_sq_eq] at hn
  have hpos : 0 < star x ⬝ᵥ x := by simpa [dotProduct, star_trivial, sq] using hn
  exact lt_of_lt_of_le (mul_pos hc hpos) hq

private lemma spectralNorm_le_and_sq_le_of_posSemidef_sandwich {κ : Type*} [Fintype κ]
    [DecidableEq κ] {M : Matrix κ κ ℝ} (hM : M.IsHermitian) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hlo : (M - a • 1).PosSemidef) (hhi : (b • 1 - M).PosSemidef) :
    M.PosSemidef ∧ Matrix.spectralNorm M ≤ b ∧ (b ^ 2 • 1 - M * M).PosSemidef := by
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
  have hnorm : ∀ x : EuclideanSpace ℝ κ, ‖M.toEuclideanLin x‖ ^ 2 ≤ b ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    let bon := hM.eigenvectorBasis
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    have hcoeff : ∀ k : κ, bon.repr (M.toEuclideanLin x) k = hM.eigenvalues k * bon.repr x k := by
      intro k
      rw [bon.repr_apply_apply, bon.repr_apply_apply, ← hsym (bon k) x]
      have hv_eq : M.toEuclideanLin (bon k) = hM.eigenvalues k • bon k := by
        ext p; simpa [Matrix.toLpLin_apply, bon] using congr_fun (hM.mulVec_eigenvectorBasis k) p
      rw [hv_eq, real_inner_smul_left]
    have hL : ‖M.toEuclideanLin x‖ ^ 2 =
        ∑ k : κ, (hM.eigenvalues k) ^ 2 * ‖bon.repr x k‖ ^ 2 := by
      rw [← bon.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcoeff k, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hR : b ^ 2 * ‖x‖ ^ 2 = ∑ k : κ, b ^ 2 * ‖bon.repr x k‖ ^ 2 := by
      rw [← bon.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    rw [hL, hR]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ha.trans (heig k).1) (heig k).2 2) (sq_nonneg _)
  have hspec : Matrix.spectralNorm M ≤ b := (Matrix.spectralNorm_le_iff hb).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg x))).mp
      (by rw [mul_pow]; exact hnorm x)
  have hsq : (b ^ 2 • 1 - M * M).PosSemidef := by
    have hsymM : M.IsSymm := hM.isSymm
    refine posSemidef_of_inner_nonneg (by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.transpose_mul, hsymM.eq]) fun x ↦ ?_
    rw [show (b ^ 2 • (1 : Matrix κ κ ℝ) - M * M).toEuclideanLin x =
        b ^ 2 • x - (M * M).toEuclideanLin x by ext p; simp [Matrix.toLpLin_apply],
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      show ⟪x, (M * M).toEuclideanLin x⟫_ℝ = ‖M.toEuclideanLin x‖ ^ 2 by
        have ht : Mᵀ * M = M * M := by rw [hsymM.eq]
        rw [← ht, norm_sq_toEuclideanLin_eq], sub_nonneg]
    exact hnorm x
  exact ⟨hM.posSemidef_iff_eigenvalues_nonneg.mpr fun k ↦ ha.trans (heig k).1, hspec, hsq⟩

private lemma posSemidef_sq_sub_transpose_mul_self_of_spectralNorm_le {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {R : Matrix κ₁ κ₂ ℝ} {c : ℝ} (_hc : 0 ≤ c) (hR : Matrix.spectralNorm R ≤ c) :
    (c ^ 2 • (1 : Matrix κ₂ κ₂ ℝ) - Rᵀ * R).PosSemidef := by
  refine posSemidef_of_inner_nonneg (by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose]) fun x ↦ ?_
  rw [show (c ^ 2 • (1 : Matrix κ₂ κ₂ ℝ) - Rᵀ * R).toEuclideanLin x =
      c ^ 2 • x - (Rᵀ * R).toEuclideanLin x by ext p; simp [Matrix.toLpLin_apply],
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    ← norm_sq_toEuclideanLin_eq, sub_nonneg]
  have h1 := (Matrix.norm_toEuclideanLin_le_spectralNorm R x).trans
    (mul_le_mul_of_nonneg_right hR (norm_nonneg x))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow c ‖x‖ 2)

private lemma diagSqrt_mul_sqrtHMat_eq {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {h : LowerSpace ι β}
    (hh : ∀ p, 0 ≤ h.ofLp p) : diagSqrt h * sqrtHMat h = HMat h := by
  ext ⟨i, j⟩ i'; rw [diagSqrt_def, Matrix.diagonal_mul]
  by_cases h12 : i = i' <;> simp [h12, Real.mul_self_sqrt (hh ⟨i, j⟩)]

private noncomputable def diagInvSqrt {ι : Type*} {β : ι → Type*} [DecidableEq ι]
    [∀ i, DecidableEq (β i)] (h : LowerSpace ι β) : Matrix (Σ i, β i) (Σ i, β i) ℝ :=
  Matrix.diagonal (fun p ↦ (Real.sqrt (h.ofLp p))⁻¹)

private lemma diagSqrt_mul_diagInvSqrt_eq {ι : Type*} {β : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {h : LowerSpace ι β} (hh : ∀ p, 0 < h.ofLp p) : diagSqrt h * diagInvSqrt h = 1 := by
  ext p q; simp only [diagSqrt_def, diagInvSqrt, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp [(Real.sqrt_pos.mpr (hh p)).ne']
  · simp [hpq]

private lemma diagInvSqrt_mul_diagSqrt_eq {ι : Type*} {β : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {h : LowerSpace ι β} (hh : ∀ p, 0 < h.ofLp p) : diagInvSqrt h * diagSqrt h = 1 := by
  ext p q; simp only [diagSqrt_def, diagInvSqrt, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp [(Real.sqrt_pos.mpr (hh p)).ne']
  · simp [hpq]

private lemma diagInvSqrt_mul_self_eq {ι : Type*} {β : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {h : LowerSpace ι β} (hh : ∀ p, 0 < h.ofLp p) :
    diagInvSqrt h * diagInvSqrt h = diagInv h := by
  ext p q; simp only [diagInvSqrt, diagInv_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp [← mul_inv, Real.mul_self_sqrt (hh p).le]
  · simp [hpq]

private lemma posSemidef_diagInv_sub_one {ι : Type*} {β : ι → Type*} [Finite ι]
    [DecidableEq ι] [∀ i, Finite (β i)] [∀ i, DecidableEq (β i)]
    {h : LowerSpace ι β} (hh : h ∈ posSimplexProd ι β) : (diagInv h - 1).PosSemidef := by
  have := Fintype.ofFinite ι; let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have h' := mem_posSimplexProd_iff.mp hh
  rw [show diagInv h - (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) =
      Matrix.diagonal (fun p ↦ (h.ofLp p)⁻¹ - 1) by
    ext p q
    simp only [diagInv_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring]
  refine Matrix.posSemidef_diagonal_iff.mpr fun ⟨i, j⟩ ↦ ?_
  have hi := (mem_simplexProd_iff.mp h'.1) i
  have hle1 : h.ofLp ⟨i, j⟩ ≤ 1 := by
    simpa [hi.2] using Finset.single_le_sum (fun j' _ ↦ hi.1 j') (Finset.mem_univ j)
  linarith [(one_le_inv₀ (h'.2 ⟨i, j⟩)).mpr hle1]

section MainCongruence

variable {ι : Type*} {β : ι → Type*} {α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

private lemma spectralNorm_cross_factor_le (P : ProblemData ι β α)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ}
    (hB : BMat h = (diagSqrt h * V) * (diagSqrt h * V)ᵀ) :
    let Λ := diagSqrt h * V
    let X := Λᵀ * hessianH P.g h y * HMat h
    Matrix.spectralNorm X ≤ P.Lg ∧ (P.Lg ^ 2 • 1 - Xᵀ * X).PosSemidef := by
  dsimp only; set Λ := diagSqrt h * V; set X := Λᵀ * hessianH P.g h y * HMat h
  have hspecX : Matrix.spectralNorm X ≤ P.Lg := by
    refine (Matrix.spectralNorm_le_iff P.hLg_nonneg).mpr fun v ↦ ?_
    have hH_psd := posSemidef_one_sub_HMat_transpose_mul_HMat (mem_posSimplexProd_iff.mp hh).1
    have hHv_sq : ‖(HMat h).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hq := inner_nonneg_of_posSemidef hH_psd v
      have heq : (1 - (HMat h)ᵀ * HMat h).toEuclideanLin v =
          v - ((HMat h)ᵀ * HMat h).toEuclideanLin v := by
        ext p; simp [Matrix.toLpLin_apply]
      rw [heq, inner_sub_right, real_inner_self_eq_norm_sq, ← norm_sq_toEuclideanLin_eq,
        sub_nonneg] at hq
      exact hq
    have hHv : ‖(HMat h).toEuclideanLin v‖ ≤ ‖v‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hHv_sq
    set w := (hessianH P.g h y).toEuclideanLin ((HMat h).toEuclideanLin v)
    have hw : ‖w‖ ≤ P.Lg * ‖v‖ :=
      ((Matrix.norm_toEuclideanLin_le_spectralNorm (hessianH P.g h y) _).trans
        (mul_le_mul_of_nonneg_right (P.hL4 h (mem_posSimplexProd_iff.mp hh).1 y hy)
          (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left hHv P.hLg_nonneg)
    have hΛw_sq : ‖Λᵀ.toEuclideanLin w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have hB_norm := spectralNorm_BMat_le_one (mem_posSimplexProd_iff.mp hh).1
      rw [norm_sq_toEuclideanLin_eq, Matrix.transpose_transpose, ← hB]
      simpa [sq] using (real_inner_le_norm w ((BMat h).toEuclideanLin w)).trans
        (mul_le_mul_of_nonneg_left ((Matrix.norm_toEuclideanLin_le_spectralNorm (BMat h) w).trans
          (by simpa using mul_le_mul_of_nonneg_right hB_norm (norm_nonneg w))) (norm_nonneg w))
    have hXv : X.toEuclideanLin v = Λᵀ.toEuclideanLin w := by
      ext p; simp [X, w, Matrix.toLpLin_apply, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hXv]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hΛw_sq).trans hw
  exact ⟨hspecX, posSemidef_sq_sub_transpose_mul_self_of_spectralNorm_le P.hLg_nonneg hspecX⟩

private lemma posSemidef_block_shears_lower {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] {A₁₁ : Matrix κ₁ κ₁ ℝ} {A₁₂ : Matrix κ₁ κ₂ ℝ}
    {A₂₂ : Matrix κ₂ κ₂ ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hA₁₁_lo : (A₁₁ - c • 1).PosSemidef)
    (hS_lo : ((A₂₂ - A₁₂ᵀ * A₁₁⁻¹ * A₁₂) - c • 1).PosSemidef)
    (hnorm : Matrix.spectralNorm (A₁₁⁻¹ * A₁₂) ≤ t) :
    (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ - (c / (1 + t) ^ 2) • 1).PosSemidef := by
  have hA₁₁_pd : A₁₁.PosDef := posDef_of_sub_smul_one_posSemidef hc hA₁₁_lo
  have hA₁₁_inv_sym : A₁₁⁻¹.IsSymm := hA₁₁_pd.isHermitian.isSymm.inv
  have hA₁₁_det : IsUnit A₁₁.det := (Matrix.isUnit_iff_isUnit_det A₁₁).mp hA₁₁_pd.isUnit
  set X := A₁₁⁻¹ * A₁₂
  have hC : A₁₂ᵀ * A₁₁⁻¹ * A₁₁ = A₁₂ᵀ := Matrix.nonsing_inv_mul_cancel_right A₁₁ A₁₂ᵀ hA₁₁_det
  have hB : A₁₁ * A₁₁⁻¹ * A₁₂ = A₁₂ := by
    rw [Matrix.mul_assoc]; exact Matrix.mul_nonsing_inv_cancel_left A₁₁ A₁₂ hA₁₁_det
  set L : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ := Matrix.blockLowerShear (A₁₂ᵀ * A₁₁⁻¹)
  set Dblk : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ :=
    Matrix.fromBlocks A₁₁ 0 0 (A₂₂ - A₁₂ᵀ * A₁₁⁻¹ * A₁₂)
  have hfact : Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ = L * Dblk * Lᴴ := by
    have hf := Matrix.fromBlocks_eq_blockLowerShear_mul_blockUpperShear₁₁ A₂₂ hC hB
    rw [Matrix.genSchurComplement₁₁_def] at hf
    have hLT : Matrix.blockUpperShear (A₁₁⁻¹ * A₁₂) = Lᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [L, Matrix.transpose_blockLowerShear, Matrix.transpose_mul, hA₁₁_inv_sym.eq]
    rw [hf, hLT]
  have hD_psd : (Dblk - c • 1).PosSemidef := by
    rw [show Dblk - c • (1 : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ) =
        Matrix.fromBlocks (A₁₁ - c • 1) 0 0 ((A₂₂ - A₁₂ᵀ * A₁₁⁻¹ * A₁₂) - c • 1) by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      ext (i | i) (j | j) <;> simp [Dblk]]
    exact Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hA₁₁_lo, hS_lo⟩
  have hcongr : (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ - c • (L * Lᴴ)).PosSemidef := by
    have h1 := hD_psd.mul_mul_conjTranspose_same L
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← hfact] at h1
  have hLLt : (L * Lᴴ - (1 / (1 + t) ^ 2) • 1).PosSemidef := by
    set LinvT : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ := Matrix.blockUpperShear (-X)
    have hLinv_mul : LinvT * Lᵀ = 1 := by
      have hLT : Lᵀ = Matrix.blockUpperShear X := by
        simp [L, X, Matrix.transpose_blockLowerShear, Matrix.transpose_mul, hA₁₁_inv_sym.eq]
      rw [hLT]; simp [LinvT, ← Matrix.blockUpperShear_add]
    have hLinvT_norm : ∀ u : EuclideanSpace ℝ (κ₁ ⊕ κ₂),
        ‖LinvT.toEuclideanLin u‖ ≤ (1 + t) * ‖u‖ := fun u ↦ by
      let u₂ : EuclideanSpace ℝ κ₂ := WithLp.toLp 2 (fun j ↦ u.ofLp (.inr j))
      have hu₂_le : ‖u₂‖ ≤ ‖u‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) le_rfl)
      let Xblk : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ := Matrix.fromBlocks 0 X 0 0
      have hdecomp : LinvT = 1 - Xblk := eq_sub_of_add_eq <| by
        simp only [LinvT, Xblk, Matrix.blockUpperShear_def, Matrix.fromBlocks_add, add_zero,
          neg_add_cancel, Matrix.fromBlocks_one]
      have hblk_norm : ‖Xblk.toEuclideanLin u‖ ≤ t * ‖u‖ := by
        have hnorm_eq : ‖Xblk.toEuclideanLin u‖ ^ 2 = ‖X.toEuclideanLin u₂‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
          have hL : ∀ i : κ₁, (Xblk.toEuclideanLin u).ofLp (.inl i) =
              (X.toEuclideanLin u₂).ofLp i := fun i ↦ by
            simp [Xblk, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, u₂]
          have hR : ∀ j : κ₂, (Xblk.toEuclideanLin u).ofLp (.inr j) = 0 := fun j ↦ by
            simp [Xblk, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          simp [hL, hR]
        have hXu : ‖X.toEuclideanLin u₂‖ ≤ t * ‖u‖ :=
          (Matrix.norm_toEuclideanLin_le_spectralNorm X u₂).trans
            ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hu₂_le ht))
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp
          (hnorm_eq ▸ pow_le_pow_left₀ (norm_nonneg _) hXu 2)
      rw [show LinvT.toEuclideanLin u = u - Xblk.toEuclideanLin u by
        rw [hdecomp]; ext p; simp [Matrix.toLpLin_apply]]
      exact (norm_sub_le _ _).trans (by linarith)
    refine posSemidef_of_inner_nonneg (by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]) fun v ↦ ?_
    rw [show (L * Lᴴ - (1 / (1 + t) ^ 2) • (1 : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ)).toEuclideanLin v =
        (L * Lᴴ).toEuclideanLin v - (1 / (1 + t) ^ 2) • v by ext p; simp [Matrix.toLpLin_apply],
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hLvt : ‖v‖ ^ 2 ≤ (1 + t) ^ 2 * ‖Lᵀ.toEuclideanLin v‖ ^ 2 := by
      have hv_eq : LinvT.toEuclideanLin (Lᵀ.toEuclideanLin v) = v := by
        ext p
        simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
          congrFun (congrArg (fun M : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℝ ↦ M *ᵥ v.ofLp) hLinv_mul) p
      have h1 : ‖v‖ ≤ (1 + t) * ‖Lᵀ.toEuclideanLin v‖ :=
        (congrArg norm hv_eq).symm.trans_le (hLinvT_norm _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow (1 + t) _ 2)
    have hLL : ⟪v, (L * Lᵀ).toEuclideanLin v⟫_ℝ = ‖Lᵀ.toEuclideanLin v‖ ^ 2 := by
      have ht' : (Lᵀ)ᵀ * Lᵀ = L * Lᵀ := by rw [Matrix.transpose_transpose]
      rw [← ht', norm_sq_toEuclideanLin_eq]
    rw [hLL, sub_nonneg]
    have h1t_pos : 0 < (1 + t) ^ 2 := sq_pos_of_pos (by linarith)
    calc (1 / (1 + t) ^ 2) * ‖v‖ ^ 2
        ≤ (1 / (1 + t) ^ 2) * ((1 + t) ^ 2 * ‖Lᵀ.toEuclideanLin v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hLvt (by positivity)
      _ = ‖Lᵀ.toEuclideanLin v‖ ^ 2 := by field_simp [h1t_pos.ne']
  convert hcongr.add (hLLt.smul hc.le) using 1
  rw [smul_sub, smul_smul, mul_one_div]; abel

/-- **Lyapunov congruence inequality (Equation (21))**:
`λ_k P_k - M_kᵀ P_k M_k ⪰ μ̃_k C_k^P I` on `posSimplexProd ι β ×ˢ P.C` for
`0 < α_k ≤ 1 / (2 (L_g^2 / η + η))`. -/
theorem posSemidef_lambda_PMat_sub_MMat_congr (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C) :
    ((lambdaRate P αk • PMat P αk h -
        (MMat P αk h h y)ᵀ * PMat P αk h * MMat P αk h h y) -
      (muTilde P αk * CPConst P αk) • 1).PosSemidef := by
  have h' := mem_posSimplexProd_iff.mp hh
  obtain ⟨V, hV, hHV, hsum, hB⟩ := exists_factor_BMat h'.1
  set Λ := diagSqrt h * V; set H := HMat h; set CP := CPConst P αk
  set lam := lambdaRate P αk; set M := MMat P αk h h y; set Mh := MHat P αk h y V
  set X := Λᵀ * hessianH P.g h y * H
  have hCP_pos := CPConst_pos P hα_pos
  have hηα_le := eta_mul_le_half P hα_le; have h1ηα_pos := one_sub_eta_mul_pos P hα_le
  have hLgα_le := Lg_mul_le_quarter P hα_le
  have hMh_bounds := MHat_spectral_bounds P hα_pos (le_inv_Lg_add_eta P hα_le) hh hy hV
  obtain ⟨_, hMh_spec, hMh_sq⟩ := spectralNorm_le_and_sq_le_of_posSemidef_sandwich
    hMh_bounds.1 (by linarith) h1ηα_pos.le hMh_bounds.2.1 hMh_bounds.2.2.1
  obtain ⟨hX_spec, hX_sq⟩ := spectralNorm_cross_factor_le P hh hy hB
  set A₁₁ := CP • (lam • 1 - Mh * Mh); set A₁₂ := (αk * CP) • (Mh * X)
  set A₂₂ := CP • (lam • 1 - αk ^ 2 • (Xᵀ * X))
  have hc_pos : 0 < P.η * αk * CP := mul_pos (mul_pos P.hη_pos hα_pos) hCP_pos
  have hA₁₁_lo : (A₁₁ - (P.η * αk * CP) • 1).PosSemidef := by
    have hgap : P.η * αk ≤ lam - (1 - P.η * αk) ^ 2 := by
      dsimp only [lam]; rw [lambdaRate_def]; nlinarith [mul_pos P.hη_pos hα_pos]
    have hsc : ((lam - (1 - P.η * αk) ^ 2 - P.η * αk) •
        (1 : Matrix (Σ i, Fin (Fintype.card (β i) - 1)) _ ℝ)).PosSemidef :=
      (Matrix.PosSemidef.one).smul (by linarith)
    convert (hMh_sq.add hsc).smul hCP_pos.le using 1
    ext p q; simp [A₁₁, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; split_ifs <;> ring
  have hA₁₁_pd : A₁₁.PosDef := posDef_of_sub_smul_one_posSemidef hc_pos hA₁₁_lo
  have hA₁₁_inv_le : A₁₁⁻¹ ≤ (1 / (P.η * αk * CP)) • 1 := by
    have hinv := ((Matrix.PosDef.one (n := Σ i, Fin (Fintype.card (β i) - 1)) (R := ℝ)).smul
      hc_pos).inv_le_inv (Matrix.le_iff.mpr hA₁₁_lo)
    have hsmul_inv : ((P.η * αk * CP) • (1 : Matrix (Σ i, Fin (Fintype.card (β i) - 1)) _ ℝ))⁻¹ =
        (1 / (P.η * αk * CP)) • 1 := Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_one_div_cancel hc_pos.ne', one_smul])
    rwa [hsmul_inv] at hinv
  have hA₁₁_inv_spec : Matrix.spectralNorm A₁₁⁻¹ ≤ 1 / (P.η * αk * CP) :=
    (spectralNorm_le_and_sq_le_of_posSemidef_sandwich hA₁₁_pd.inv.isHermitian
      le_rfl (by positivity) (by simpa using hA₁₁_pd.inv.posSemidef)
      (Matrix.le_iff.mp hA₁₁_inv_le)).2.1
  have hS_lo : ((A₂₂ - A₁₂ᵀ * A₁₁⁻¹ * A₁₂) - (P.η * αk * CP) • 1).PosSemidef := by
    have hconj : (Mhᵀ * ((1 / (P.η * αk * CP)) • 1 - A₁₁⁻¹) * Mh).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hA₁₁_inv_le).conjTranspose_mul_mul_same Mh
    have hMh_sym : Mhᵀ = Mh := hMh_bounds.1.isSymm.eq
    have hMA_le : (((1 - P.η * αk) ^ 2 / (P.η * αk * CP)) • (1 : Matrix _ _ ℝ) -
        Mh * A₁₁⁻¹ * Mh).PosSemidef := by
      have h1 : ((1 / (P.η * αk * CP)) • (Mh * Mh) - Mh * A₁₁⁻¹ * Mh).PosSemidef := by
        convert hconj using 1
        rw [hMh_sym, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one]
      convert (hMh_sq.smul (show 0 ≤ 1 / (P.η * αk * CP) by positivity)).add h1 using 1
      rw [smul_sub, smul_smul, one_div_mul_eq_div]; abel
    have hI_bound : ((1 + (1 - P.η * αk) ^ 2 / (P.η * αk)) •
        (1 : Matrix (Σ i, Fin (Fintype.card (β i) - 1)) _ ℝ) -
        (1 + CP • (Mh * A₁₁⁻¹ * Mh))).PosSemidef := by
      convert hMA_le.smul hCP_pos.le using 1
      have hid : CPConst P αk * ((1 - P.η * αk) ^ 2 / (P.η * αk * CP)) =
          (1 - P.η * αk) ^ 2 / (P.η * αk) := by
        dsimp only [CP]; field_simp [hCP_pos.ne']
      rw [smul_sub, smul_smul, hid]
      ext p q; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]; split_ifs <;> ring
    have hX_conj := (hI_bound.conjTranspose_mul_mul_same X).smul
      (show 0 ≤ αk ^ 2 * CP by dsimp only [CP]; positivity)
    have hcoeff_le : αk ^ 2 * CP * (1 + (1 - P.η * αk) ^ 2 / (P.η * αk)) ≤
        CP * lam * (2 * αk / P.η) := by
      have hpoly : 1 + (1 - P.η * αk) ^ 2 / (P.η * αk) ≤ 2 * lam / (P.η * αk) := by
        dsimp only [lam]; rw [lambdaRate_def]
        have hpos : 0 < P.η * αk := mul_pos P.hη_pos hα_pos
        rw [show 1 + (1 - P.η * αk) ^ 2 / (P.η * αk) =
            (1 - P.η * αk + (P.η * αk) ^ 2) / (P.η * αk) by
          field_simp [P.hη_pos.ne', hα_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (P.η * αk)]) hpos.le
      exact (mul_le_mul_of_nonneg_left hpoly (by dsimp only [CP]; positivity)).trans_eq
        (by field_simp [P.hη_pos.ne', hα_pos.ne'])
    have hterm1 : ((CP * lam * (2 * αk * P.Lg ^ 2 / P.η)) • (1 : Matrix ι ι ℝ) -
        (αk ^ 2 * CP * (1 + (1 - P.η * αk) ^ 2 / (P.η * αk))) • (Xᵀ * X)).PosSemidef := by
      have hpos : 0 < P.η * αk := mul_pos P.hη_pos hα_pos
      have hA := hX_sq.smul
        (show 0 ≤ αk ^ 2 * CP * (1 + (1 - P.η * αk) ^ 2 / (P.η * αk)) by
          dsimp only [CP]; positivity)
      have hB' : ((CP * lam * (2 * αk / P.η) -
          αk ^ 2 * CP * (1 + (1 - P.η * αk) ^ 2 / (P.η * αk))) •
          (P.Lg ^ 2 • (1 : Matrix ι ι ℝ))).PosSemidef :=
        ((Matrix.PosSemidef.one).smul (sq_nonneg P.Lg)).smul (by linarith)
      convert hA.add hB' using 1
      dsimp only [X, Λ, H]
      ext p q; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]; split_ifs <;> ring
    have h2alg : 2 * αk * P.Lg ^ 2 / P.η ≤ 1 - 2 * (P.η * αk) := by
      have h1 := mul_two_Lg_sq_eta_le_one P hα_le
      have heq : 2 * αk * P.Lg ^ 2 / P.η + 2 * (P.η * αk) =
          αk * (2 * (P.Lg ^ 2 / P.η + P.η)) := by field_simp [P.hη_pos.ne']
      linarith
    have hlam_ge : (3 : ℝ) / 4 ≤ lam := by dsimp only [lam]; rw [lambdaRate_def]; linarith
    have hgap2 : P.η * αk * CP ≤ CP * lam * (1 - 2 * αk * P.Lg ^ 2 / P.η) := by
      have : (3 / 2 : ℝ) * (P.η * αk) ≤ lam * (1 - 2 * αk * P.Lg ^ 2 / P.η) := by
        nlinarith [mul_pos P.hη_pos hα_pos]
      nlinarith [hCP_pos]
    have hX_conj' : ((αk ^ 2 * CP * (1 + (1 - P.η * αk) ^ 2 / (P.η * αk))) • (Xᵀ * X) -
        (αk ^ 2 • (CP • (Xᵀ * X)) + A₁₂ᵀ * A₁₁⁻¹ * A₁₂)).PosSemidef := by
      convert hX_conj using 1
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, A₁₂, Matrix.transpose_smul,
        Matrix.transpose_mul, hMh_sym, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      ext p q; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    convert (hterm1.add hX_conj').add ((Matrix.PosSemidef.one).smul (by linarith :
      0 ≤ CP * lam * (1 - 2 * αk * P.Lg ^ 2 / P.η) - P.η * αk * CP)) using 1
    ext p q; simp [A₂₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; split_ifs <;> ring
  set t := (1 - P.η * αk) * P.Lg / P.η
  have hA₁₂_norm : Matrix.spectralNorm A₁₂ ≤ αk * CP * (1 - P.η * αk) * P.Lg := by
    rw [show A₁₂ = (αk * CP) • (Mh * X) from rfl, Matrix.spectralNorm_smul,
      abs_of_nonneg (mul_nonneg hα_pos.le hCP_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((Matrix.spectralNorm_mul_le Mh X).trans
      (mul_le_mul hMh_spec hX_spec (Matrix.spectralNorm_nonneg _) h1ηα_pos.le))
      (mul_nonneg hα_pos.le hCP_pos.le)).trans_eq (by ring)
  have hAinvA₁₂_norm : Matrix.spectralNorm (A₁₁⁻¹ * A₁₂) ≤ t :=
    (Matrix.spectralNorm_mul_le A₁₁⁻¹ A₁₂).trans ((mul_le_mul hA₁₁_inv_spec hA₁₂_norm
      (Matrix.spectralNorm_nonneg _) (by dsimp only [CP]; positivity)).trans_eq
      (by dsimp only [t, CP]; field_simp [P.hη_pos.ne', hα_pos.ne', hCP_pos.ne']))
  have hblk_psd := posSemidef_block_shears_lower hc_pos
    (div_nonneg (mul_nonneg h1ηα_pos.le P.hLg_nonneg) P.hη_pos.le) hA₁₁_lo hS_lo hAinvA₁₂_norm
  have hmu_le : muTilde P αk * CP ≤ P.η * αk * CP / (1 + t) ^ 2 := by
    have hden_le : (1 + t) ^ 2 ≤ 4 * (1 + 16 * t ^ 2) := by
      have : 0 ≤ (1 - t) ^ 2 := sq_nonneg _; have : 0 ≤ t ^ 2 := sq_nonneg _; nlinarith
    have hdiv := div_le_div_of_nonneg_left hc_pos.le (sq_pos_of_pos (by
      have : 0 ≤ t := div_nonneg (mul_nonneg h1ηα_pos.le P.hLg_nonneg) P.hη_pos.le
      linarith)) hden_le
    rw [muTilde_def]
    exact le_of_eq_of_le (by simp only [t]; field_simp [P.hη_pos.ne']) hdiv
  have hblk_mu : (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ -
      (muTilde P αk * CP) • 1).PosSemidef := by
    convert hblk_psd.add ((Matrix.PosSemidef.one).smul (sub_nonneg.mpr hmu_le)) using 1
    dsimp only [t]; rw [sub_smul]; abel
  set Q := Matrix.fromCols Λ H; set U := Matrix.fromCols V (sqrtHMat h)
  set Qinv := Uᵀ * diagInvSqrt h
  have hU_UU : U * Uᵀ = 1 := by
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, add_comm]; exact hsum
  have hQ_inv_self : Q * Qinv = 1 := calc
    Q * Qinv = diagSqrt h * (U * Uᵀ) * diagInvSqrt h := by
      rw [show Q = diagSqrt h * U by
        rw [Matrix.mul_fromCols, diagSqrt_mul_sqrtHMat_eq fun p ↦ (h'.2 p).le]]
      simp only [Qinv, Matrix.mul_assoc]
    _ = 1 := by rw [hU_UU, Matrix.mul_one, diagSqrt_mul_diagInvSqrt_eq h'.2]
  have hQinv_Q : Qinvᵀ * Qinv = diagInv h := calc
    Qinvᵀ * Qinv = diagInvSqrt h * (U * Uᵀ) * diagInvSqrt h := by
      simp only [Qinv, Matrix.transpose_mul, Matrix.transpose_transpose, diagInvSqrt,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = diagInv h := by rw [hU_UU, Matrix.mul_one, diagInvSqrt_mul_self_eq h'.2]
  set K := lam • PMat P αk h - Mᵀ * PMat P αk h * M
  have hQ_K_Q : Qᵀ * K * Q = Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ := by
    have hΛPΛ : Λᵀ * PMat P αk h * Λ = CP • 1 := by
      rw [PMat_def, Matrix.mul_smul, Matrix.smul_mul,
        lambda_transpose_mul_diagInv_mul_lambda h'.2 hV]
    have hΛPH : Λᵀ * PMat P αk h * H = 0 := by
      rw [PMat_def, Matrix.mul_smul, Matrix.smul_mul,
        lambda_transpose_mul_diagInv_mul_HMat h'.2 hHV, smul_zero]
    have hHPΛ : Hᵀ * PMat P αk h * Λ = 0 := by
      rw [PMat_def, Matrix.mul_smul, Matrix.smul_mul,
        HMat_transpose_mul_diagInv_mul_lambda h'.2 hHV, smul_zero]
    have hHPH : Hᵀ * PMat P αk h * H = CP • 1 := by
      rw [PMat_def, Matrix.mul_smul, Matrix.smul_mul, HMat_transpose_mul_diagInv_mul_HMat h'.1]
    have hQPQ : Qᵀ * (lam • PMat P αk h) * Q =
        Matrix.fromBlocks (CP • lam • 1) 0 0 (CP • lam • 1) := by
      rw [Matrix.transpose_fromCols, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
      simp only [Matrix.mul_assoc] at hΛPΛ hΛPH hHPΛ hHPH ⊢
      rw [hΛPΛ, hΛPH, hHPΛ, hHPH, Matrix.fromBlocks_smul]
      simp only [smul_zero]
      congr 1 <;> rw [smul_smul, mul_comm lam CP, ← smul_smul]
    have hMΛ : M * Λ = Λ * Mh := by
      dsimp only [M, Λ, Mh]
      rw [MMat_eq_factor P αk y hB, Matrix.mul_assoc, ← MHat_eq_factor_mul P αk h'.2 y hV]
    have hMH : M * H = Λ * (-αk • X) := by
      dsimp only [M, Λ, H, X]
      rw [MMat_eq_factor P αk y hB, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
        lambda_transpose_mul_diagInv_mul_HMat h'.2 hHV, smul_zero, zero_sub, neg_smul,
        ← Matrix.mul_smul]
    have hMh_sym : Mhᵀ = Mh := hMh_bounds.1.isSymm.eq
    have hQMPMQ : Qᵀ * (Mᵀ * PMat P αk h * M) * Q =
        Matrix.fromBlocks (CP • (Mh * Mh)) (-((αk * CP) • (Mh * X)))
          (-((αk * CP) • (Mh * X))ᵀ) (CP • (αk ^ 2 • (Xᵀ * X))) := by
      have hMQ : M * Q = Λ * Matrix.fromCols Mh (-αk • X) := by
        rw [Matrix.mul_fromCols, hMΛ, hMH, Matrix.mul_fromCols]
      calc Qᵀ * (Mᵀ * PMat P αk h * M) * Q
          = (Matrix.fromCols Mh (-αk • X))ᵀ * (Λᵀ * PMat P αk h * Λ) *
              Matrix.fromCols Mh (-αk • X) := by
            rw [show Qᵀ * (Mᵀ * PMat P αk h * M) * Q = (M * Q)ᵀ * PMat P αk h * (M * Q) by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc], hMQ, Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = CP • ((Matrix.fromCols Mh (-αk • X))ᵀ * Matrix.fromCols Mh (-αk • X)) := by
            rw [hΛPΛ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = _ := by
            rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_smul,
              hMh_sym]
            congr 1
            · rw [Matrix.mul_smul, smul_smul, mul_neg, mul_comm CP αk, neg_smul]
            · rw [Matrix.transpose_smul, Matrix.smul_mul, smul_smul, mul_neg, neg_smul,
                mul_comm CP αk, Matrix.transpose_smul (αk * CP) (Mh * X),
                Matrix.transpose_mul Mh X, hMh_sym]
            · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
                smul_smul]
              congr 1; ring
    rw [Matrix.mul_sub, Matrix.sub_mul, hQPQ, hQMPMQ]
    ext (i | i) (j | j) <;>
      simp [A₁₁, A₁₂, A₂₂, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg]
  have hK_diagInv : (K - (muTilde P αk * CP) • diagInv h).PosSemidef := by
    have hconj := hblk_mu.conjTranspose_mul_mul_same Qinv
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← hQ_K_Q] at hconj
    have hK_eq : Qinvᵀ * (Qᵀ * K * Q) * Qinv = K := calc
      Qinvᵀ * (Qᵀ * K * Q) * Qinv = (Q * Qinv)ᵀ * K * (Q * Qinv) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = K := by rw [hQ_inv_self, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hK_eq, hQinv_Q] at hconj
  convert hK_diagInv.add ((posSemidef_diagInv_sub_one hh).smul
    (mul_pos (muTilde_pos P hα_pos) hCP_pos).le) using 1
  rw [smul_sub]; abel

/-- **Exponential decay of transition-matrix powers (for Lemma 5(a))**:
`‖M_k^n‖ ≤ λ_k^{n/2} / √ν^{min}` on `interiorSimplexProd ×ˢ P.C`. -/
theorem spectralNorm_MMat_pow_le (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ interiorSimplexProd ι β P.Ωg P.η) (hy : y ∈ P.C) (n : ℕ) :
    Matrix.spectralNorm ((MMat P αk h h y) ^ n) ≤
      (lambdaRate P αk) ^ ((n : ℝ) / 2) / Real.sqrt (nuMin ι β P.Ωg P.η) := by
  have hh_pos : h ∈ posSimplexProd ι β := by
    rw [interiorSimplexProd_def] at hh
    exact nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β) hh
  have hpsd_diff : (lambdaRate P αk • PMat P αk h -
      (MMat P αk h h y)ᵀ * PMat P αk h * MMat P αk h h y).PosSemidef := by
    have h1 := (posSemidef_lambda_PMat_sub_MMat_congr P hα_pos hα_le hh_pos hy).add
      ((Matrix.PosSemidef.one).smul (mul_pos (muTilde_pos P hα_pos) (CPConst_pos P hα_pos)).le)
    simpa [sub_add_cancel] using h1
  set M := MMat P αk h h y; set Pm := PMat P αk h; set lam := lambdaRate P αk
  have hlam_pos : 0 < lam := lambdaRate_pos P hα_le
  have hstep : ∀ v : EuclideanSpace ℝ (Σ i, β i),
      ⟪M.toEuclideanLin v, Pm.toEuclideanLin (M.toEuclideanLin v)⟫_ℝ ≤
        lam * ⟪v, Pm.toEuclideanLin v⟫_ℝ := fun v ↦ by
    have hnn := inner_nonneg_of_posSemidef hpsd_diff v
    rw [show (lam • Pm - Mᵀ * Pm * M).toEuclideanLin v =
        lam • Pm.toEuclideanLin v - (Mᵀ * Pm * M).toEuclideanLin v by
      ext p; simp [Matrix.toLpLin_apply], inner_sub_right, inner_smul_right, sub_nonneg] at hnn
    have hMpm : ⟪v, (Mᵀ * Pm * M).toEuclideanLin v⟫_ℝ =
        ⟪M.toEuclideanLin v, Pm.toEuclideanLin (M.toEuclideanLin v)⟫_ℝ := by
      rw [toEuclideanLin_mul, toEuclideanLin_mul, real_inner_comm, inner_toEuclideanLin_adj,
        real_inner_comm]
    linarith [hnn, hMpm]
  have hpow : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Σ i, β i)),
      ⟪(M ^ k).toEuclideanLin v, Pm.toEuclideanLin ((M ^ k).toEuclideanLin v)⟫_ℝ ≤
        lam ^ k * ⟪v, Pm.toEuclideanLin v⟫_ℝ := fun k ↦ by
    induction k with
    | zero => intro v; simp [Matrix.toLpLin_one]
    | succ k ih =>
        intro v
        have hmul : (M ^ (k + 1)).toEuclideanLin v =
            M.toEuclideanLin ((M ^ k).toEuclideanLin v) := by
          rw [pow_succ', toEuclideanLin_mul]
        rw [hmul]
        calc ⟪M.toEuclideanLin ((M ^ k).toEuclideanLin v),
                Pm.toEuclideanLin (M.toEuclideanLin ((M ^ k).toEuclideanLin v))⟫_ℝ
            ≤ lam * ⟪(M ^ k).toEuclideanLin v,
                Pm.toEuclideanLin ((M ^ k).toEuclideanLin v)⟫_ℝ := hstep _
          _ ≤ lam * (lam ^ k * ⟪v, Pm.toEuclideanLin v⟫_ℝ) :=
              mul_le_mul_of_nonneg_left (ih v) hlam_pos.le
          _ = lam ^ (k + 1) * ⟪v, Pm.toEuclideanLin v⟫_ℝ := by ring
  have hCP_pos := CPConst_pos P hα_pos
  have hnu_pos := nuMin_pos ι β (Ωg := P.Ωg) (η := P.η)
  have hnorm_bound : 0 ≤ lam ^ ((n : ℝ) / 2) / Real.sqrt (nuMin ι β P.Ωg P.η) := by positivity
  refine (Matrix.spectralNorm_le_iff hnorm_bound).mpr fun v ↦ ?_
  have h1 : CPConst P αk * ‖(M ^ n).toEuclideanLin v‖ ^ 2 ≤
      ⟪(M ^ n).toEuclideanLin v, Pm.toEuclideanLin ((M ^ n).toEuclideanLin v)⟫_ℝ := by
    have hnn := inner_nonneg_of_posSemidef (posSemidef_PMat_sub P hα_pos hh_pos)
      ((M ^ n).toEuclideanLin v)
    rwa [show (Pm - CPConst P αk • (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ)).toEuclideanLin
        ((M ^ n).toEuclideanLin v) =
        Pm.toEuclideanLin ((M ^ n).toEuclideanLin v) -
          CPConst P αk • (M ^ n).toEuclideanLin v by ext p; simp [Matrix.toLpLin_apply],
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg] at hnn
  have h2 : ⟪v, Pm.toEuclideanLin v⟫_ℝ ≤ (CPConst P αk / nuMin ι β P.Ωg P.η) * ‖v‖ ^ 2 := by
    have hnn := inner_nonneg_of_posSemidef (posSemidef_sub_PMat P hα_pos hh) v
    rwa [show ((CPConst P αk / nuMin ι β P.Ωg P.η) •
        (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) - Pm).toEuclideanLin v =
        (CPConst P αk / nuMin ι β P.Ωg P.η) • v - Pm.toEuclideanLin v by
      ext p; simp [Matrix.toLpLin_apply], inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, sub_nonneg] at hnn
  have hdiv : ‖(M ^ n).toEuclideanLin v‖ ^ 2 ≤ (lam ^ n / nuMin ι β P.Ωg P.η) * ‖v‖ ^ 2 :=
    le_of_mul_le_mul_left ((h1.trans ((hpow n v).trans
      (mul_le_mul_of_nonneg_left h2 (pow_nonneg hlam_pos.le n)))).trans_eq (by ring)) hCP_pos
  have hsq : ‖(M ^ n).toEuclideanLin v‖ ^ 2 ≤
      ((lam ^ ((n : ℝ) / 2) / Real.sqrt (nuMin ι β P.Ωg P.η)) * ‖v‖) ^ 2 := by
    refine hdiv.trans_eq ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hnu_pos.le, ← Real.rpow_natCast lam n,
      ← Real.rpow_two (lam ^ ((n : ℝ) / 2)), ← Real.rpow_mul hlam_pos.le]
    ring_nf
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnorm_bound (norm_nonneg v))).mp hsq

end MainCongruence

end LyapunovCongruence

section RobustQStability

variable {ι : Type*} {β : ι → Type*} {α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Spectral norm bound `‖P_k M_k‖ ≤ C_k^P (1 - η α_k) / (ν^{min})^{3/2}` on
`interiorSimplexProd ×ˢ P.C`. -/
theorem spectralNorm_PMat_mul_MMat_le (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ interiorSimplexProd ι β P.Ωg P.η) (hy : y ∈ P.C) :
    Matrix.spectralNorm (PMat P αk h * MMat P αk h h y) ≤
      CPConst P αk * (1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2) := by
  have hh_int := hh; rw [interiorSimplexProd_def] at hh_int
  have hnu_pos := nuMin_pos ι β (Ωg := P.Ωg) (η := P.η)
  have hh_pos : h ∈ posSimplexProd ι β := nuMinSimplexProd_subset_posSimplexProd hnu_pos hh_int
  have h' := mem_posSimplexProd_iff.mp hh_pos
  have hnu_le := (mem_nuMinSimplexProd_iff.mp hh_int).2
  have hCP_pos := CPConst_pos P hα_pos; have h1ηα_pos := one_sub_eta_mul_pos P hα_le
  have hrhs_nn : 0 ≤ CPConst P αk * (1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2) := by
    positivity
  rcases le_or_gt (qMax ι β) 1 with hq1 | hq2
  · have hM_zero : MMat P αk h h y = 0 := by
      obtain ⟨V, _, _, _, hB⟩ := exists_factor_BMat h'.1
      have hcard_zero : ∀ i : ι, Fintype.card (β i) - 1 = 0 := fun i ↦ by
        have := card_le_qMax ι β i; omega
      have hB_zero : BMat h = 0 := by
        rw [hB]; ext p q; simp only [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        exfalso; have := k.isLt; have := hcard_zero i; omega
      rw [MMat_def, hB_zero, Matrix.zero_mul]
    rw [hM_zero, Matrix.mul_zero, Matrix.spectralNorm_zero]; exact hrhs_nn
  · obtain ⟨V, hV, hHV, hsum, hB⟩ := exists_factor_BMat h'.1
    set Λ := diagSqrt h * V; set H := HMat h; set M := MMat P αk h h y
    set Mh := MHat P αk h y V; set X := Λᵀ * hessianH P.g h y * H; set D_isq := diagInvSqrt h
    have hηα_le := eta_mul_le_half P hα_le; have hLgα_le := Lg_mul_le_quarter P hα_le
    have hMh_bounds := MHat_spectral_bounds P hα_pos (le_inv_Lg_add_eta P hα_le) hh_pos hy hV
    obtain ⟨_, hMh_spec, _⟩ := spectralNorm_le_and_sq_le_of_posSemidef_sandwich
      hMh_bounds.1 (by linarith) h1ηα_pos.le hMh_bounds.2.1 hMh_bounds.2.2.1
    obtain ⟨hX_spec, _⟩ := spectralNorm_cross_factor_le P hh_pos hy hB
    have hDM_eq : diagInv h * M = D_isq * V *
        (Mh * Vᵀ * D_isq - αk • (X * (sqrtHMat h)ᵀ * D_isq)) := by
      have hU_eq : V * Vᵀ + sqrtHMat h * (sqrtHMat h)ᵀ = 1 := by rw [add_comm]; exact hsum
      have hfactor : diagInv h * M =
          D_isq * V * (Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) := calc
        diagInv h * M = (D_isq * D_isq) * (diagSqrt h * V) *
              (Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) := by
            dsimp only [M, Λ]
            rw [diagInvSqrt_mul_self_eq h'.2, MMat_eq_factor P αk y hB]
            simp only [Matrix.mul_assoc]
        _ = D_isq * V * (Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) := by
            rw [Matrix.mul_assoc D_isq D_isq, ← Matrix.mul_assoc D_isq (diagSqrt h) V,
              diagInvSqrt_mul_diagSqrt_eq h'.2, Matrix.one_mul]
      rw [hfactor]; congr 1
      have hid : (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) =
          Λ * Vᵀ * D_isq + H * (sqrtHMat h)ᵀ * D_isq := calc
        (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ)
            = diagSqrt h * (V * Vᵀ + sqrtHMat h * (sqrtHMat h)ᵀ) * D_isq := by
              rw [hU_eq, Matrix.mul_one, diagSqrt_mul_diagInvSqrt_eq h'.2]
        _ = Λ * Vᵀ * D_isq + H * (sqrtHMat h)ᵀ * D_isq := by
              dsimp only [Λ, H]
              rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (diagSqrt h) (sqrtHMat h),
                diagSqrt_mul_sqrtHMat_eq fun p ↦ (h'.2 p).le]
              simp only [Matrix.mul_assoc]
      have hleft := congrArg (fun R ↦ (Λᵀ * ((1 - P.η * αk) • diagInv h -
        αk • hessianH P.g h y)) * R) hid
      rw [Matrix.mul_one, Matrix.mul_add] at hleft
      have hterm1 : (Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) *
          (Λ * Vᵀ * D_isq) = Mh * Vᵀ * D_isq := by
        dsimp only [Λ, Mh]
        rw [← Matrix.mul_assoc _ (diagSqrt h * V * Vᵀ) D_isq,
          ← Matrix.mul_assoc _ (diagSqrt h * V) Vᵀ, ← MHat_eq_factor_mul P αk h'.2 y hV]
      have hterm2 : (Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) *
          (H * (sqrtHMat h)ᵀ * D_isq) = -αk • (X * (sqrtHMat h)ᵀ * D_isq) := by
        have h1 : (Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) * H = -αk • X := by
          dsimp only [Λ, H, X]
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
            Matrix.smul_mul, lambda_transpose_mul_diagInv_mul_HMat h'.2 hHV, smul_zero, zero_sub,
            neg_smul, Matrix.mul_assoc]
        calc (Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) *
              (H * (sqrtHMat h)ᵀ * D_isq)
            = ((Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) * H) *
                ((sqrtHMat h)ᵀ * D_isq) := by simp only [Matrix.mul_assoc]
          _ = -αk • (X * (sqrtHMat h)ᵀ * D_isq) := by
              dsimp only [X]; rw [h1, Matrix.smul_mul]; dsimp only [X]; simp only [Matrix.mul_assoc]
      rw [hterm1, hterm2] at hleft; rw [hleft, sub_eq_add_neg, neg_smul]
    have hDM_spec : Matrix.spectralNorm (diagInv h * M) ≤
        (1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2) := by
      have hrhs' : 0 ≤ (1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2) := by positivity
      refine (Matrix.spectralNorm_le_iff hrhs').mpr fun v ↦ ?_
      have hDisq_sq : ∀ z : EuclideanSpace ℝ (Σ i, β i),
          ‖D_isq.toEuclideanLin z‖ ^ 2 ≤ (1 / nuMin ι β P.Ωg P.η) * ‖z‖ ^ 2 := fun z ↦ by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hcoord : (D_isq.toEuclideanLin z).ofLp p = (Real.sqrt (h.ofLp p))⁻¹ * z.ofLp p := by
          simpa [D_isq, diagInvSqrt, Matrix.toLpLin_apply] using
            Matrix.mulVec_diagonal (fun q ↦ (Real.sqrt (h.ofLp q))⁻¹) z.ofLp p
        rw [hcoord, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (h'.2 p).le]
        exact mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ hnu_pos (hnu_le p))
          (sq_nonneg _)
      have hV_norm : ∀ z : EuclideanSpace ℝ (Σ i, Fin (Fintype.card (β i) - 1)),
          ‖V.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
        rw [norm_sq_toEuclideanLin_eq, hV, Matrix.toLpLin_one, LinearMap.id_apply,
          real_inner_self_eq_norm_sq]
      set w := D_isq.toEuclideanLin v; set u₁ := Vᵀ.toEuclideanLin w
      set u₂ := (sqrtHMat h)ᵀ.toEuclideanLin w
      have hu_sum : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [norm_sq_toEuclideanLin_eq, norm_sq_toEuclideanLin_eq, Matrix.transpose_transpose,
          Matrix.transpose_transpose, ← inner_add_right]
        have heq : (V * Vᵀ).toEuclideanLin w + (sqrtHMat h * (sqrtHMat h)ᵀ).toEuclideanLin w =
            w := by
          have h1 : V * Vᵀ + sqrtHMat h * (sqrtHMat h)ᵀ = 1 := by rw [add_comm]; exact hsum
          ext p; simpa [Matrix.toLpLin_apply, Matrix.add_mulVec] using
            congrFun (congrArg (fun R : Matrix (Σ i, β i) (Σ i, β i) ℝ ↦ R *ᵥ w.ofLp) h1) p
        rw [heq, real_inner_self_eq_norm_sq]
      have hmid_lin : (Mh * Vᵀ * D_isq - αk • (X * (sqrtHMat h)ᵀ * D_isq)).toEuclideanLin v =
          Mh.toEuclideanLin u₁ - αk • X.toEuclideanLin u₂ := by
        ext p; simp [u₁, u₂, w, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have hmid_norm : ‖Mh.toEuclideanLin u₁ - αk • X.toEuclideanLin u₂‖ ≤
          (1 - P.η * αk) * ‖u₁‖ + (αk * P.Lg) * ‖u₂‖ := by
        have h1 : ‖Mh.toEuclideanLin u₁‖ ≤ (1 - P.η * αk) * ‖u₁‖ :=
          (Matrix.norm_toEuclideanLin_le_spectralNorm Mh u₁).trans
            (mul_le_mul_of_nonneg_right hMh_spec (norm_nonneg _))
        have h2 : ‖αk • X.toEuclideanLin u₂‖ ≤ (αk * P.Lg) * ‖u₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hα_pos.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((Matrix.norm_toEuclideanLin_le_spectralNorm X u₂).trans
            (mul_le_mul_of_nonneg_right hX_spec (norm_nonneg _))) hα_pos.le
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      have hcs : ((1 - P.η * αk) * ‖u₁‖ + (αk * P.Lg) * ‖u₂‖) ^ 2 ≤
          ((1 - P.η * αk) ^ 2 + (αk * P.Lg) ^ 2) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
        have : 0 ≤ ((1 - P.η * αk) * ‖u₂‖ - (αk * P.Lg) * ‖u₁‖) ^ 2 := sq_nonneg _
        linarith
      have hnu_half : nuMin ι β P.Ωg P.η ≤ 1 / 2 := by
        rw [nuMin_def]
        have hexp : Real.exp (-2 * P.Ωg / P.η) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by linarith [P.hΩg_pos]) P.hη_pos.le)
        exact div_le_div₀ (by norm_num) hexp (by norm_num) (by exact_mod_cast hq2)
      have hcoeff_le : (1 - P.η * αk) ^ 2 + (αk * P.Lg) ^ 2 ≤
          (1 / nuMin ι β P.Ωg P.η) * (1 - P.η * αk) ^ 2 := by
        have hhalf : αk * P.Lg ≤ (1 / 2) * (1 - P.η * αk) := by linarith
        have hsq : (αk * P.Lg) ^ 2 ≤ (1 / 4) * (1 - P.η * αk) ^ 2 :=
          (pow_le_pow_left₀ (mul_nonneg hα_pos.le P.hLg_nonneg) hhalf 2).trans_eq (by ring)
        have hinv_ge : (2 : ℝ) ≤ 1 / nuMin ι β P.Ωg P.η := by
          rw [one_div]; exact (le_inv_comm₀ (by norm_num) hnu_pos).mpr (by simpa using hnu_half)
        nlinarith [sq_nonneg (1 - P.η * αk)]
      have hfinal_sq : ‖(diagInv h * M).toEuclideanLin v‖ ^ 2 ≤
          (((1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2)) * ‖v‖) ^ 2 := by
        rw [show (diagInv h * M).toEuclideanLin v = D_isq.toEuclideanLin (V.toEuclideanLin
            ((Mh * Vᵀ * D_isq - αk • (X * (sqrtHMat h)ᵀ * D_isq)).toEuclideanLin v)) by
          rw [hDM_eq]; ext p; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]]
        calc ‖D_isq.toEuclideanLin (V.toEuclideanLin
              ((Mh * Vᵀ * D_isq - αk • (X * (sqrtHMat h)ᵀ * D_isq)).toEuclideanLin v))‖ ^ 2
            ≤ (1 / nuMin ι β P.Ωg P.η) * ‖V.toEuclideanLin
                ((Mh * Vᵀ * D_isq - αk • (X * (sqrtHMat h)ᵀ * D_isq)).toEuclideanLin v)‖ ^ 2 :=
              hDisq_sq _
          _ = (1 / nuMin ι β P.Ωg P.η) *
                ‖(Mh * Vᵀ * D_isq - αk • (X * (sqrtHMat h)ᵀ * D_isq)).toEuclideanLin v‖ ^ 2 := by
              rw [hV_norm]
          _ ≤ (1 / nuMin ι β P.Ωg P.η) *
                (((1 - P.η * αk) * ‖u₁‖ + (αk * P.Lg) * ‖u₂‖) ^ 2) := by
              rw [hmid_lin]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmid_norm 2)
                (by positivity)
          _ ≤ (1 / nuMin ι β P.Ωg P.η) *
                (((1 - P.η * αk) ^ 2 + (αk * P.Lg) ^ 2) * ‖w‖ ^ 2) := by
              rw [← hu_sum]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
          _ ≤ (1 / nuMin ι β P.Ωg P.η) *
                (((1 / nuMin ι β P.Ωg P.η) * (1 - P.η * αk) ^ 2) *
                  ((1 / nuMin ι β P.Ωg P.η) * ‖v‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hcoeff_le (hDisq_sq v) (sq_nonneg _)
                (by positivity)) (by positivity)
          _ = (((1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2)) * ‖v‖) ^ 2 := by
              rw [mul_pow, div_pow, ← Real.rpow_two ((nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2)),
                ← Real.rpow_mul hnu_pos.le,
                show ((3 : ℝ) / 2) * 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hrhs' (norm_nonneg v))).mp hfinal_sq
    rw [PMat_def, Matrix.smul_mul, Matrix.spectralNorm_smul, abs_of_pos hCP_pos]
    exact (mul_le_mul_of_nonneg_left hDM_spec hCP_pos.le).trans_eq (by ring)

/-- Transposed norm bound `‖M_kᵀ P_k‖ ≤ C_k^P (1 - η α_k) / (ν^{min})^{3/2}`. -/
theorem spectralNorm_MMat_transpose_mul_PMat_le (P : ProblemData ι β α) {αk : ℝ}
    (hα_pos : 0 < αk) (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η)))
    {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ interiorSimplexProd ι β P.Ωg P.η) (hy : y ∈ P.C) :
    Matrix.spectralNorm ((MMat P αk h h y)ᵀ * PMat P αk h) ≤
      CPConst P αk * (1 - P.η * αk) / (nuMin ι β P.Ωg P.η) ^ ((3 : ℝ) / 2) := by
  have ht : ((MMat P αk h h y)ᵀ * PMat P αk h)ᵀ = PMat P αk h * MMat P αk h h y := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, (PMat_isSymm P αk h).eq]
  rw [← Matrix.spectralNorm_transpose, ht]
  exact spectralNorm_PMat_mul_MMat_le P hα_pos hα_le hh hy

/-- **Lemma 20 (`lemma:Robust_Q-stability`, Eq. (20))**: the `(3 × 3)`-block robust
`Q`-stability LMI `(L - Aᵀ D A) ⪰ 0` holds for `0 < α_k ≤ 1 / (2 (L_g^2 / η + η))` and
`0 < ε ≤ ε̄_k`. -/
theorem posSemidef_LMI_eps (P : ProblemData ι β α) {αk ε : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsBar P αk) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ interiorSimplexProd ι β P.Ωg P.η) (hy : y ∈ P.C) :
    let L : Matrix (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i))
        (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i)) ℝ :=
      Matrix.fromBlocks (Matrix.fromBlocks (lambdaRate P αk • PMat P αk h) 0 0 (sConst • 1))
        0 0 (omegaConst P αk • 1)
    let D : Matrix (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i))
        (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i)) ℝ :=
      Matrix.fromBlocks (Matrix.fromBlocks (PMat P αk h) 0 0 (sConst • 1)) 0 0 1
    let A : Matrix (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i))
        (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i)) ℝ :=
      Matrix.fromBlocks (Matrix.fromBlocks (MMat P αk h h y) (ε • 1) 1 0)
        (Matrix.fromRows 1 0) (Matrix.fromCols 1 0) 0
    (L - Aᵀ * D * A).PosSemidef := by
  dsimp only; set κ := Σ i, β i; set Pm := PMat P αk h; set M := MMat P αk h h y
  set lam := lambdaRate P αk; set CP := CPConst P αk; set ν := nuMin ι β P.Ωg P.η
  have hh_pos : h ∈ posSimplexProd ι β := by
    rw [interiorSimplexProd_def] at hh
    exact nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β) hh
  have hPm_sym : Pmᵀ = Pm := (PMat_isSymm P αk h).eq
  have hCP_pos := CPConst_pos P hα_pos
  have hnu_pos := nuMin_pos ι β (Ωg := P.Ωg) (η := P.η)
  have h1ηα_pos := one_sub_eta_mul_pos P hα_le
  set ℳ := Matrix.fromBlocks (lam • Pm - Mᵀ * Pm * M - (sConst + 1) • 1)
    (-(ε • (Mᵀ * Pm))) (-(ε • (Pm * M))) (sConst • 1 - ε ^ 2 • Pm)
  set Bblk := Matrix.fromRows (-(Mᵀ * Pm)) (-(ε • Pm))
  set S₂₂ := omegaConst P αk • (1 : Matrix κ κ ℝ) - Pm
  have hdiff_eq : Matrix.fromBlocks (Matrix.fromBlocks (lam • Pm) 0 0 (sConst • 1)) 0 0
        (omegaConst P αk • 1) -
      (Matrix.fromBlocks (Matrix.fromBlocks M (ε • 1) 1 0) (Matrix.fromRows 1 0)
        (Matrix.fromCols 1 0) 0)ᵀ *
      Matrix.fromBlocks (Matrix.fromBlocks Pm 0 0 (sConst • 1)) 0 0 (1 : Matrix κ κ ℝ) *
      Matrix.fromBlocks (Matrix.fromBlocks M (ε • 1) 1 0) (Matrix.fromRows 1 0)
        (Matrix.fromCols 1 0) 0 =
      Matrix.fromBlocks ℳ Bblk Bblkᴴ S₂₂ := by
    have hrc : Matrix.fromRows (1 : Matrix κ κ ℝ) (0 : Matrix κ κ ℝ) *
          Matrix.fromCols (1 : Matrix κ κ ℝ) (0 : Matrix κ κ ℝ) =
        Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 0 0 := by
      ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [ℳ, Bblk, S₂₂]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_fromRows, Matrix.transpose_fromCols,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_smul,
      Matrix.fromBlocks_multiply, Matrix.fromCols_mul_fromBlocks, Matrix.fromBlocks_mul_fromRows,
      Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, Matrix.one_mul, hrc, Matrix.fromBlocks_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
    refine ⟨Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    · rw [zero_add]
    · simp
    · rw [sub_eq_add_neg, smul_smul, ← sq]
    · ext (i | i) j <;> simp
    · simp [Matrix.transpose_mul, Matrix.transpose_smul, hPm_sym]
    · rw [sub_eq_add_neg]
  rw [hdiff_eq]
  have hε_sq_le : ε ^ 2 ≤ 2 * ν / CP :=
    (pow_le_pow_left₀ hε_pos.le (hε_le.trans (by rw [epsBar_def]; exact min_le_left _ _))
      2).trans_eq (Real.sq_sqrt (div_pos (mul_pos two_pos hnu_pos) hCP_pos).le)
  have hε_lin_le : ε ≤ ν ^ ((3 : ℝ) / 2) / (2 * CP * (1 - P.η * αk)) :=
    hε_le.trans (by rw [epsBar_def]; exact min_le_right _ _)
  have hε2P_le : ((2 : ℝ) • (1 : Matrix κ κ ℝ) - ε ^ 2 • Pm).PosSemidef := by
    have h1 := (posSemidef_sub_PMat P hα_pos hh).smul (sq_nonneg ε)
    have hsc : 0 ≤ 2 - ε ^ 2 * (CP / ν) := by
      have h := mul_le_mul_of_nonneg_right hε_sq_le (div_pos hCP_pos hnu_pos).le
      have hid : 2 * ν / CP * (CP / ν) = 2 := by
        dsimp only [CP, ν]; field_simp [hCP_pos.ne', hnu_pos.ne']
      linarith
    convert h1.add ((Matrix.PosSemidef.one).smul hsc) using 1
    dsimp only [CP, ν, Pm]
    ext p q; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; split_ifs <;> ring
  have hℳ₂₂_pd : (sConst • (1 : Matrix κ κ ℝ) - ε ^ 2 • Pm - 1).PosDef := by
    refine posDef_of_sub_smul_one_posSemidef (c := 1) one_pos ?_
    convert hε2P_le using 1; rw [sConst_def]
    ext p q; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hℳ_sub_one : (ℳ - 1).PosSemidef := by
    have hℳ_eq : ℳ - 1 = Matrix.fromBlocks
        (lam • Pm - Mᵀ * Pm * M - (sConst + 2) • 1) (-(ε • (Mᵀ * Pm)))
        (-(ε • (Mᵀ * Pm)))ᴴ (sConst • 1 - ε ^ 2 • Pm - 1) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, sub_eq_add_neg, ← Matrix.fromBlocks_one,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext p q
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      · simp
      · simp [Matrix.transpose_mul, Matrix.transpose_smul, hPm_sym]
      · rw [← sub_eq_add_neg]
    rw [hℳ_eq, Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ _ _ hℳ₂₂_pd]
    have hY_norm : Matrix.spectralNorm (-(ε • (Mᵀ * Pm))) ≤ 1 / 2 := by
      rw [Matrix.spectralNorm_neg, Matrix.spectralNorm_smul, abs_of_pos hε_pos]
      have hpos : 0 < ν ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hnu_pos _
      exact (mul_le_mul hε_lin_le (spectralNorm_MMat_transpose_mul_PMat_le P hα_pos hα_le hh hy)
        (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [CP, ν]; field_simp [hCP_pos.ne', h1ηα_pos.ne', hpos.ne'])
    have hℳ₂₂_inv_le : (sConst • (1 : Matrix κ κ ℝ) - ε ^ 2 • Pm - 1)⁻¹ ≤ 1 := by
      have h1 : (1 : Matrix κ κ ℝ) ≤ sConst • 1 - ε ^ 2 • Pm - 1 := by
        rw [Matrix.le_iff]; convert hε2P_le using 1; rw [sConst_def]
        ext p q; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      simpa using (Matrix.PosDef.one (n := κ) (R := ℝ)).inv_le_inv h1
    have hquad_le : ((1 / 4 : ℝ) • (1 : Matrix κ κ ℝ) -
        (-(ε • (Mᵀ * Pm))) * (sConst • 1 - ε ^ 2 • Pm - 1)⁻¹ * (-(ε • (Mᵀ * Pm)))ᴴ).PosSemidef := by
      have h1 := ((Matrix.le_iff.mp hℳ₂₂_inv_le).conjTranspose_mul_mul_same (-(ε • (Mᵀ * Pm)))ᴴ)
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at h1
      have h2 : ((1 / 4 : ℝ) • (1 : Matrix κ κ ℝ) -
          (-(ε • (Mᵀ * Pm))) * (-(ε • (Mᵀ * Pm)))ᴴ).PosSemidef := by
        have ht : (-(ε • (Mᵀ * Pm)))ᴴ = (-(ε • (Mᵀ * Pm)))ᵀ :=
          Matrix.conjTranspose_eq_transpose_of_trivial _
        have hs := posSemidef_sq_sub_transpose_mul_self_of_spectralNorm_le
          (R := (-(ε • (Mᵀ * Pm)))ᵀ) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (by rw [Matrix.spectralNorm_transpose]; exact hY_norm)
        have heq : ((1 / 2 : ℝ) ^ 2 • (1 : Matrix κ κ ℝ) -
            (-(ε • (Mᵀ * Pm)))ᵀᵀ * (-(ε • (Mᵀ * Pm)))ᵀ) =
            ((1 / 4 : ℝ) • (1 : Matrix κ κ ℝ) - (-(ε • (Mᵀ * Pm))) * (-(ε • (Mᵀ * Pm)))ᴴ) := by
          rw [ht, Matrix.transpose_transpose, show (1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ) by norm_num]
        exact heq ▸ hs
      have hadd := h2.add h1
      rw [sub_add_sub_cancel] at hadd
      exact hadd
    have htop_lo : (lam • Pm - Mᵀ * Pm * M - (sConst + 2) • 1 - (1 / 4 : ℝ) • 1).PosSemidef := by
      have hcongr := posSemidef_lambda_PMat_sub_MMat_congr P hα_pos hα_le hh_pos hy
      rw [muTilde_mul_CPConst P hα_pos] at hcongr
      have hrest : ((3 / 2 * sConst + 1 - (sConst + 2) - 1 / 4) •
          (1 : Matrix κ κ ℝ)).PosSemidef := by
        rw [sConst_def]; exact (Matrix.PosSemidef.one).smul (by norm_num)
      convert hcongr.add hrest using 1
      dsimp only [lam, Pm, M]
      ext p q; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]; split_ifs <;> ring
    convert htop_lo.add hquad_le using 1; abel
  have hℳ_pd : ℳ.PosDef :=
    posDef_of_sub_smul_one_posSemidef (c := 1) one_pos (by simpa only [one_smul] using hℳ_sub_one)
  have hℳ_inv_le : ℳ⁻¹ ≤ 1 := by
    simpa using (Matrix.PosDef.one (n := κ ⊕ κ) (R := ℝ)).inv_le_inv (Matrix.le_iff.mpr hℳ_sub_one)
  rw [Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hℳ_pd Bblk S₂₂]
  have hB_quad : (Bblkᵀ * Bblk - Bblkᴴ * ℳ⁻¹ * Bblk).PosSemidef := by
    have h1 := (Matrix.le_iff.mp hℳ_inv_le).conjTranspose_mul_mul_same Bblk
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hBB_eq : Bblkᵀ * Bblk = Pm * M * Mᵀ * Pm + ε ^ 2 • (Pm * Pm) := by
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPm_sym, neg_mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc]
    rw [← sq]
  have hPM_sq : (((CP ^ 2 * (1 - P.η * αk) ^ 2 / ν ^ 3) • (1 : Matrix κ κ ℝ)) -
      Pm * M * Mᵀ * Pm).PosSemidef := by
    have hs := posSemidef_sq_sub_transpose_mul_self_of_spectralNorm_le (by positivity)
      (spectralNorm_MMat_transpose_mul_PMat_le P hα_pos hα_le hh hy)
    have hpow : (CP * (1 - P.η * αk) / ν ^ ((3 : ℝ) / 2)) ^ 2 =
        CP ^ 2 * (1 - P.η * αk) ^ 2 / ν ^ 3 := by
      rw [div_pow, mul_pow, ← Real.rpow_two (ν ^ ((3 : ℝ) / 2)), ← Real.rpow_mul hnu_pos.le,
        show ((3 : ℝ) / 2) * 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hmul : (Mᵀ * Pm)ᵀ * (Mᵀ * Pm) = Pm * M * Mᵀ * Pm := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hPm_sym]
      simp only [Matrix.mul_assoc]
    rwa [hpow, hmul] at hs
  have hε2P2 : ((2 : ℝ) • Pm - ε ^ 2 • (Pm * Pm)).PosSemidef := by
    have hpm_diag : Pm = Matrix.diagonal (fun p ↦ CP * (h.ofLp p)⁻¹) := by
      dsimp only [Pm, CP]
      ext p q; simp [PMat_apply, Matrix.diagonal_apply]
    have hdiag : (2 : ℝ) • Pm - ε ^ 2 • (Pm * Pm) = Matrix.diagonal (fun p ↦
        (2 - ε ^ 2 * (CP * (h.ofLp p)⁻¹)) * (CP * (h.ofLp p)⁻¹)) := by
      rw [hpm_diag]
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro p
    have hp_pos : 0 < h.ofLp p := (mem_posSimplexProd_iff.mp hh_pos).2 p
    have hh_int := hh
    rw [interiorSimplexProd_def] at hh_int
    have hnu_p : ν ≤ h.ofLp p := (mem_nuMinSimplexProd_iff.mp hh_int).2 p
    have hpm_le : CP * (h.ofLp p)⁻¹ ≤ CP / ν := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hnu_pos hnu_p) hCP_pos.le
    have hmul_le : ε ^ 2 * (CP * (h.ofLp p)⁻¹) ≤ 2 := by
      calc ε ^ 2 * (CP * (h.ofLp p)⁻¹)
          ≤ (2 * ν / CP) * (CP / ν) :=
            mul_le_mul hε_sq_le hpm_le (by positivity) (by positivity)
        _ = 2 := by dsimp only [CP, ν]; field_simp [hCP_pos.ne', hnu_pos.ne']
    exact mul_nonneg (sub_nonneg.mpr hmul_le) (by positivity)
  have h3P : ((3 * CP / ν) • (1 : Matrix κ κ ℝ) - (3 : ℝ) • Pm).PosSemidef := by
    dsimp only [CP, ν, Pm]
    convert (posSemidef_sub_PMat P hα_pos hh).smul (show (0 : ℝ) ≤ 3 by norm_num) using 1
    rw [smul_sub, smul_smul, mul_div_assoc']
  have hS₂₂_bound : (S₂₂ - Bblkᵀ * Bblk).PosSemidef := by
    rw [hBB_eq]
    dsimp only [S₂₂, CP, ν, Pm] at hPM_sq hε2P2 h3P ⊢
    convert (hPM_sq.add hε2P2).add h3P using 1
    ext p q; simp [omegaConst_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
  convert hS₂₂_bound.add hB_quad using 1; abel

/-- **Robust `Q`-stability quadratic dissipation inequality**:
for any conformable matrices `X, Ω, W, Ψ, Y, X_next` satisfying the lifted recurrence
`X_next = M_k X + ε Ω + W`, `Ψ = X`, `Y = X`, the quadratic supply/Lyapunov difference is
positive semidefinite. -/
theorem robust_Q_stability_quad (P : ProblemData ι β α) {αk ε : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ 1 / (2 * (P.Lg ^ 2 / P.η + P.η))) (hε_pos : 0 < ε)
    (hε_le : ε ≤ epsBar P αk) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ interiorSimplexProd ι β P.Ωg P.η) (hy : y ∈ P.C)
    (X Ω W Ψ Y X_next : Matrix (Σ i, β i) α ℝ)
    (hX : X_next = MMat P αk h h y * X + ε • Ω + W) (hΨ : Ψ = X) (hY : Y = X) :
    ((lambdaRate P αk • (Xᵀ * PMat P αk h * X) + sConst • (Ωᵀ * Ω) +
        omegaConst P αk • (Wᵀ * W)) -
      (X_nextᵀ * PMat P αk h * X_next + sConst • (Ψᵀ * Ψ) + Yᵀ * Y)).PosSemidef := by
  have hlmi := posSemidef_LMI_eps P hα_pos hα_le hε_pos hε_le hh hy
  set Z := Matrix.fromRows (Matrix.fromRows X Ω) W
  have hquad := hlmi.conjTranspose_mul_mul_same Z
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hquad
  set L : Matrix (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i))
      (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i)) ℝ :=
    Matrix.fromBlocks (Matrix.fromBlocks (lambdaRate P αk • PMat P αk h) 0 0 (sConst • 1))
      0 0 (omegaConst P αk • 1)
  set D : Matrix (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i))
      (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i)) ℝ :=
    Matrix.fromBlocks (Matrix.fromBlocks (PMat P αk h) 0 0 (sConst • 1)) 0 0 1
  set A : Matrix (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i))
      (((Σ i, β i) ⊕ (Σ i, β i)) ⊕ (Σ i, β i)) ℝ :=
    Matrix.fromBlocks (Matrix.fromBlocks (MMat P αk h h y) (ε • 1) 1 0)
      (Matrix.fromRows 1 0) (Matrix.fromCols 1 0) 0
  have hZLZ : Zᵀ * L * Z =
      lambdaRate P αk • (Xᵀ * PMat P αk h * X) + sConst • (Ωᵀ * Ω) +
        omegaConst P αk • (Wᵀ * W) := by
    simp only [Z, L, Matrix.transpose_fromRows, Matrix.fromBlocks_mul_fromRows,
      Matrix.fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]
  have hAZ : A * Z = Matrix.fromRows (Matrix.fromRows X_next Ψ) Y := by
    simp only [A, Z, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
      Matrix.fromCols_mul_fromRows, Matrix.smul_mul, Matrix.zero_mul, add_zero]
    rw [hX, hΨ, hY]; ext ((i | i) | i) j <;> simp [add_assoc]
  have hZADAZ : Zᵀ * (Aᵀ * D * A) * Z =
      X_nextᵀ * PMat P αk h * X_next + sConst • (Ψᵀ * Ψ) + Yᵀ * Y := calc
    Zᵀ * (Aᵀ * D * A) * Z = (A * Z)ᵀ * D * (A * Z) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = X_nextᵀ * PMat P αk h * X_next + sConst • (Ψᵀ * Ψ) + Yᵀ * Y := by
      rw [hAZ]
      simp only [D, Matrix.transpose_fromRows, Matrix.fromBlocks_mul_fromRows,
        Matrix.fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]
  convert hquad using 1; rw [Matrix.mul_sub, Matrix.sub_mul, hZLZ, hZADAZ]

end RobustQStability

end Papers.arxiv_2306_14235
