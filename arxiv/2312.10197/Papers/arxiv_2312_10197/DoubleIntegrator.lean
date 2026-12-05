module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Matt Jacobs, "Optimal
   Transport of Linear Systems over Equilibrium Measures", arXiv:2312.10197 (v1),
   https://arxiv.org/abs/2312.10197v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10197.Examples
public import Papers.arxiv_2312_10197.MainResults

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Support
import Papers.arxiv_2312_10197.OptimalControl

/-!
# Double Integrator Examples and Two-Disk Equilibrium Measures

Formalizes the double integrator and two-disk equilibrium optimal transport examples in Section 4
(`\label{sec:eg}`, lines 396–469) of `arXiv:2312.10197v1` under standard Lean axioms:

1. **Counterexample to Eq. sign and endpoint order
   (`counterexample_optctrl_sign`)**: on `(doubleIntegrator2DA, doubleIntegrator2DB)` with `x = 0`
   and `y = (1, 0, 0, 0)ᵀ`, the displayed formula
   $u(t) = -B^* e^{A^*(1-t)} W^{-1}[e^A \mathbf{y} - \mathbf{x}]$ steers `x` at $t = 1$ to
   $2\mathbf{x} - \mathbf{y} \ne \mathbf{y}$.
2. **One-dimensional and $n$-dimensional decoupled double integrators**:
   `(doubleIntegrator1DA, doubleIntegrator1DB)`, Gramian
   $\begin{pmatrix} 1/3 & 1/2 \\ 1/2 & 1 \end{pmatrix}$, inverse
   $\begin{pmatrix} 12 & -6 \\ -6 & 4 \end{pmatrix}$, equilibrium cost $12(q_1 - q_2)^2$,
   $n$-dimensional `(doubleIntegratorNDA n, doubleIntegratorNDB n)`, `doubleIntegratorPosEmbed`,
   decoupled cost $12 \|q_1 - q_2\|_2^2$, and Monge optimal map equivalence.
3. **Two-disk initial and target equilibrium measures and end-to-end Monge transport**:
   `twoDiskInitialMeasure`, `twoDiskTargetMeasure`, compact support, absolute continuity with
   respect to Lebesgue measure, lifted equilibrium measures `twoDiskInitialEquilibriumMeasure` and
   `twoDiskTargetEquilibriumMeasure` on $\mathbb{R}^4$, and end-to-end existence and uniqueness of
   the Monge optimal transport map (`exists_unique_mongeOptimalMap_twoDisk_doubleIntegrator2D`).

## Main declarations

- `Papers.arxiv_2312_10197.counterexample_optctrl_sign`
- `Papers.arxiv_2312_10197.doubleIntegrator1DA`, `Papers.arxiv_2312_10197.doubleIntegrator1DB`,
  `Papers.arxiv_2312_10197.controllabilityGramian01_doubleIntegrator1D`,
  `Papers.arxiv_2312_10197.inv_controllabilityGramian01_doubleIntegrator1D`,
  `Papers.arxiv_2312_10197.optimalControlCost_doubleIntegrator1D_equilibrium`
- `Papers.arxiv_2312_10197.doubleIntegratorNDA`, `Papers.arxiv_2312_10197.doubleIntegratorNDB`,
  `Papers.arxiv_2312_10197.doubleIntegratorPosEmbed`,
  `Papers.arxiv_2312_10197.optimalControlCost_doubleIntegratorND_posEmbed`,
  `Papers.arxiv_2312_10197.isMongeOptimalMap_doubleIntegratorND_iff_sq_norm`
- `Papers.arxiv_2312_10197.twoDiskInitialMeasure`,
  `Papers.arxiv_2312_10197.twoDiskTargetMeasure`,
  `Papers.arxiv_2312_10197.twoDiskInitialEquilibriumMeasure`,
  `Papers.arxiv_2312_10197.twoDiskTargetEquilibriumMeasure`,
  `Papers.arxiv_2312_10197.exists_unique_mongeOptimalMap_twoDisk_doubleIntegrator2D`

## Source correspondence

Formalizes Section 4 (`\label{sec:eg}`, lines 396–469) of
`autosam.tex` (`arXiv:2312.10197v1`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_10197

/-! ### Part 1: Counterexample to Eq. sign and endpoint order -/

/-- Counterexample to the literal sign and endpoint order in Eq. (`\label{eq:optctrl}`, line 427):
on `(doubleIntegrator2DA, doubleIntegrator2DB)` with `x = 0` and `y = (1, 0, 0, 0)ᵀ`, the displayed
control $u(t) = -B^* e^{A^*(1-t)} W^{-1}[e^A y - x]$ steers `x` at $t = 1$ to $2x - y \ne y$. -/
theorem counterexample_optctrl_sign :
    let x : EuclideanSpace ℝ (Fin 4) := 0
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    let u_disp : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 (-(doubleIntegrator2DBᵀ *ᵥ
        (NormedSpace.exp ((1 - t) • doubleIntegrator2DAᵀ) *ᵥ
          ((controllabilityGramian01 doubleIntegrator2DA doubleIntegrator2DB)⁻¹ *ᵥ
            (NormedSpace.exp doubleIntegrator2DA *ᵥ y.ofLp - x.ofLp)))))
    x ∈ equilibriumSubspace doubleIntegrator2DA ∧
      y ∈ equilibriumSubspace doubleIntegrator2DA ∧
      x ≠ y ∧
      duhamelTrajectory doubleIntegrator2DA doubleIntegrator2DB x u_disp 1 = 2 • x - y ∧
      duhamelTrajectory doubleIntegrator2DA doubleIntegrator2DB x u_disp 1 ≠ y := by
  intro x y u_disp
  have hx_mem : x ∈ equilibriumSubspace doubleIntegrator2DA :=
    (equilibriumSubspace doubleIntegrator2DA).zero_mem
  have hy_mem : y ∈ equilibriumSubspace doubleIntegrator2DA := by
    rw [mem_equilibriumSubspace_doubleIntegrator2DA_iff]; simp [y]
  have hxy : x ≠ y := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 0) h; simp [x, y] at h0
  have hu_eq : u_disp = minEnergyOptimalControl doubleIntegrator2DA doubleIntegrator2DB y x := by
    funext t; apply WithLp.ofLp_injective 2
    simp only [u_disp, ofLp_minEnergyOptimalControl]
    have hsub : x.ofLp - NormedSpace.exp doubleIntegrator2DA *ᵥ y.ofLp =
        -(NormedSpace.exp doubleIntegrator2DA *ᵥ y.ofLp - x.ofLp) := by
      ext j; simp [sub_eq_add_neg, add_comm]
    rw [hsub, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_neg]
  have hend_y : duhamelTrajectory doubleIntegrator2DA doubleIntegrator2DB y u_disp 1 = x := by
    rw [hu_eq]
    exact (isAdmissiblePair_minEnergyOptimalControl isControllable_doubleIntegrator2D y x).2.2.2.2
  have hexp_x := exp_smul_mulVec_of_mem_equilibriumSubspace hx_mem 1
  have hexp_y := exp_smul_mulVec_of_mem_equilibriumSubspace hy_mem 1
  have hend_x :
      duhamelTrajectory doubleIntegrator2DA doubleIntegrator2DB x u_disp 1 = 2 • x - y := by
    apply WithLp.ofLp_injective 2; ext i
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp i) hend_y
    simp only [ofLp_duhamelTrajectory, Pi.add_apply, hexp_x, hexp_y, PiLp.sub_apply,
      PiLp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1 ⊢
    linarith
  refine ⟨hx_mem, hy_mem, hxy, hend_x, fun h ↦ ?_⟩
  rw [hend_x] at h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 0) h
  simp [x, y] at h0
  norm_num at h0

/-! ### Part 2: One-dimensional and $n$-dimensional decoupled double integrators -/

/-- State matrix $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ of the 1D double
integrator. -/
def doubleIntegrator1DA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Defining matrix formula for `doubleIntegrator1DA`. -/
theorem doubleIntegrator1DA_def : doubleIntegrator1DA = !![0, 1; 0, 0] := rfl

/-- Entrywise evaluation of `doubleIntegrator1DA`. -/
@[simp, grind =]
theorem doubleIntegrator1DA_apply (i j : Fin 2) :
    doubleIntegrator1DA i j = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

/-- Input matrix $B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$ of the 1D double integrator. -/
def doubleIntegrator1DB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Defining matrix formula for `doubleIntegrator1DB`. -/
theorem doubleIntegrator1DB_def : doubleIntegrator1DB = !![0; 1] := rfl

/-- Entrywise evaluation of `doubleIntegrator1DB`. -/
@[simp, grind =]
theorem doubleIntegrator1DB_apply (i : Fin 2) (j : Fin 1) :
    doubleIntegrator1DB i j = (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) i j := rfl

/-- The one-dimensional double integrator `(doubleIntegrator1DA, doubleIntegrator1DB)` is
controllable over $\mathbb{R}$. -/
theorem isControllable_doubleIntegrator1D :
    Matrix.IsControllable doubleIntegrator1DA doubleIntegrator1DB := by
  rw [Matrix.isControllable_iff_exists_posDef_controllabilityGramian]
  refine ⟨2, ?_⟩
  have hgram : Matrix.controllabilityGramian doubleIntegrator1DA doubleIntegrator1DB 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.controllabilityGramian_def, Finset.sum_range_succ, Matrix.mul_apply]
  rw [hgram]; exact Matrix.PosDef.one

private lemma exp_smul_of_sq_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M ^ 2 = 0) (s : ℝ) :
    NormedSpace.exp (s • M) = 1 + s • M := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [smul_pow, pow_add M 2 m, hM, zero_mul, smul_zero, smul_zero]]
  simp [Finset.sum_range_succ]

private lemma continuous_exp_one_sub_smul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    Continuous fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • M) :=
  continuous_iff_continuousAt.mpr fun s ↦
    ((hasDerivAt_exp_smul_const M (1 - s)).scomp s ((hasDerivAt_id s).const_sub 1)).continuousAt

private lemma integral_one_sub_sq : (∫ τ in (0 : ℝ)..1, (1 - τ) ^ 2) = 1 / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -(1 - t) ^ 3 / 3)
    (fun τ _ ↦ (((((hasDerivAt_id τ).const_sub (1 : ℝ)).pow 3).neg).div_const (3 : ℝ)).congr_deriv
      (by norm_num))
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

private lemma integral_one_sub : (∫ τ in (0 : ℝ)..1, (1 - τ)) = 1 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -(1 - t) ^ 2 / 2)
    (fun τ _ ↦ (((((hasDerivAt_id τ).const_sub (1 : ℝ)).pow 2).neg).div_const (2 : ℝ)).congr_deriv
      (by norm_num))
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

private def matrix_entry_clm {r c : Type*} (i : r) (j : c) :
    Matrix r c ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

/-- Explicit unit-horizon controllability Gramian
$W = \begin{pmatrix} 1/3 & 1/2 \\ 1/2 & 1 \end{pmatrix}$ of the 1D double integrator. -/
theorem controllabilityGramian01_doubleIntegrator1D :
    controllabilityGramian01 doubleIntegrator1DA doubleIntegrator1DB =
      !![1 / 3, 1 / 2; 1 / 2, 1] := by
  have hA2 : doubleIntegrator1DA ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]
  have hAT2 : doubleIntegrator1DAᵀ ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]
  ext i j
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • doubleIntegrator1DA) * doubleIntegrator1DB *
        doubleIntegrator1DBᵀ * NormedSpace.exp ((1 - τ) • doubleIntegrator1DAᵀ))
      volume 0 1 :=
    ((((continuous_exp_one_sub_smul doubleIntegrator1DA).matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul
      (continuous_exp_one_sub_smul doubleIntegrator1DAᵀ)).intervalIntegrable 0 1
  rw [controllabilityGramian01_def]
  change matrix_entry_clm i j (∫ τ in (0 : ℝ)..1, _) = _
  rw [← (matrix_entry_clm i j).intervalIntegral_comp_comm hint]
  have hpt : ∀ τ : ℝ,
      matrix_entry_clm i j (NormedSpace.exp ((1 - τ) • doubleIntegrator1DA) * doubleIntegrator1DB *
        doubleIntegrator1DBᵀ * NormedSpace.exp ((1 - τ) • doubleIntegrator1DAᵀ)) =
      (!![(1 - τ) ^ 2, 1 - τ; 1 - τ, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := fun τ ↦ by
    change (NormedSpace.exp ((1 - τ) • doubleIntegrator1DA) * doubleIntegrator1DB *
      doubleIntegrator1DBᵀ * NormedSpace.exp ((1 - τ) • doubleIntegrator1DAᵀ)) i j = _
    rw [exp_smul_of_sq_eq_zero hA2 (1 - τ), exp_smul_of_sq_eq_zero hAT2 (1 - τ)]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, sq]
  simp_rw [hpt]
  fin_cases i <;> fin_cases j <;> simp [integral_one_sub_sq, integral_one_sub]

/-- Explicit inverse Gramian $W^{-1} = \begin{pmatrix} 12 & -6 \\ -6 & 4 \end{pmatrix}$ of the 1D
double integrator. -/
theorem inv_controllabilityGramian01_doubleIntegrator1D :
    (controllabilityGramian01 doubleIntegrator1DA doubleIntegrator1DB)⁻¹ =
      !![12, -6; -6, 4] := by
  rw [controllabilityGramian01_doubleIntegrator1D]
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

/-- Minimum-energy optimal control cost $c((q_1, 0), (q_2, 0)) = 12 (q_1 - q_2)^2$ between
zero-velocity equilibrium states of the 1D double integrator. -/
theorem optimalControlCost_doubleIntegrator1D_equilibrium (q₁ q₂ : ℝ) :
    optimalControlCost doubleIntegrator1DA doubleIntegrator1DB
        (fun p ↦ ‖p.2‖ ^ 2) (WithLp.toLp 2 ![q₁, 0]) (WithLp.toLp 2 ![q₂, 0]) =
      12 * (q₁ - q₂) ^ 2 := by
  have hx : WithLp.toLp 2 ![q₁, 0] ∈ equilibriumSubspace doubleIntegrator1DA := by
    rw [mem_equilibriumSubspace_iff]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  rw [optimalControlCost_norm_sq_of_mem_equilibriumSubspace isControllable_doubleIntegrator1D hx,
    inv_controllabilityGramian01_doubleIntegrator1D]
  simp [dotProduct, Matrix.mulVec]; ring

/-- State matrix $A_n \in \mathbb{R}^{2n \times 2n}$ of the $n$-dimensional decoupled double
integrator with interleaved coordinates $(q_0, v_0, \dots, q_{n-1}, v_{n-1})$. -/
def doubleIntegratorNDA (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun r c ↦ if r.1 % 2 = 0 ∧ c.1 = r.1 + 1 then 1 else 0

/-- Defining entry formula for `doubleIntegratorNDA`. -/
theorem doubleIntegratorNDA_def (n : ℕ) :
    doubleIntegratorNDA n =
      Matrix.of fun (r c : Fin (2 * n)) ↦
        if r.1 % 2 = 0 ∧ c.1 = r.1 + 1 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `doubleIntegratorNDA`. -/
@[simp, grind =]
theorem doubleIntegratorNDA_apply (n : ℕ) (r c : Fin (2 * n)) :
    doubleIntegratorNDA n r c = if r.1 % 2 = 0 ∧ c.1 = r.1 + 1 then 1 else 0 := rfl

/-- Acceleration input matrix $B_n \in \mathbb{R}^{2n \times n}$ of the $n$-dimensional decoupled
double integrator. -/
def doubleIntegratorNDB (n : ℕ) : Matrix (Fin (2 * n)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if r.1 = 2 * j.1 + 1 then 1 else 0

/-- Defining entry formula for `doubleIntegratorNDB`. -/
theorem doubleIntegratorNDB_def (n : ℕ) :
    doubleIntegratorNDB n =
      Matrix.of fun (r : Fin (2 * n)) (j : Fin n) ↦
        if r.1 = 2 * j.1 + 1 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `doubleIntegratorNDB`. -/
@[simp, grind =]
theorem doubleIntegratorNDB_apply (n : ℕ) (r : Fin (2 * n)) (j : Fin n) :
    doubleIntegratorNDB n r j = if r.1 = 2 * j.1 + 1 then 1 else 0 := rfl

/-- At $n = 2$, `doubleIntegratorNDA 2` agrees with `doubleIntegrator2DA`. -/
theorem doubleIntegratorNDA_two : doubleIntegratorNDA 2 = doubleIntegrator2DA := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At $n = 2$, `doubleIntegratorNDB 2` agrees with `doubleIntegrator2DB`. -/
theorem doubleIntegratorNDB_two : doubleIntegratorNDB 2 = doubleIntegrator2DB := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma doubleIntegratorNDA_mul_NDB (n : ℕ) (r : Fin (2 * n)) (j : Fin n) :
    (doubleIntegratorNDA n * doubleIntegratorNDB n) r j = if r.1 = 2 * j.1 then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hr : r.1 = 2 * j.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h), Finset.sum_eq_single ⟨2 * j.1 + 1, by omega⟩]
    · simp [hr]
    · intro c _ hc; simp [show c.1 ≠ r.1 + 1 from fun h ↦ hc (Fin.ext (by dsimp only; omega))]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp only [doubleIntegratorNDA_apply, doubleIntegratorNDB_apply, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp_all

/-- The $n$-dimensional decoupled double integrator `(doubleIntegratorNDA n, doubleIntegratorNDB n)`
is controllable over $\mathbb{R}$ for every $n \in \mathbb{N}$. -/
theorem isControllable_doubleIntegratorND (n : ℕ) :
    Matrix.IsControllable (doubleIntegratorNDA n) (doubleIntegratorNDB n) := by
  rw [Matrix.isControllable_iff_exists_posDef_controllabilityGramian]
  refine ⟨2, ?_⟩
  have hgram :
      Matrix.controllabilityGramian (doubleIntegratorNDA n) (doubleIntegratorNDB n) 2 = 1 := by
    ext r c
    simp only [Matrix.controllabilityGramian_def, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, Matrix.one_mul, pow_one, Matrix.add_apply, Matrix.one_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, doubleIntegratorNDA_mul_NDB, doubleIntegratorNDB_apply]
    rw [Finset.sum_eq_single ⟨r.1 / 2, by omega⟩, Finset.sum_eq_single ⟨r.1 / 2, by omega⟩]
    · by_cases hrc : r = c
      · subst hrc; by_cases hpar : r.1 % 2 = 0
        · simp only [↓reduceIte, eq_true (show r.1 = 2 * (r.1 / 2) by omega),
            eq_false (show ¬(r.1 = 2 * (r.1 / 2) + 1) by omega), mul_one, mul_zero, zero_add]
        · simp only [↓reduceIte, eq_true (show r.1 = 2 * (r.1 / 2) + 1 by omega),
            eq_false (show ¬(r.1 = 2 * (r.1 / 2)) by omega), mul_one, mul_zero, add_zero]
      · simp only [eq_false hrc, ↓reduceIte]
        rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩; dsimp only at *
        have hne : r ≠ c := fun h ↦ hrc (by subst h; rfl)
        split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    · intro j _ hj
      simp only [eq_false (show ¬(r.1 = 2 * j.1) from fun h ↦ hj (Fin.ext (by dsimp only; omega))),
        ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj
      simp only [
        eq_false (show ¬(r.1 = 2 * j.1 + 1) from fun h ↦ hj (Fin.ext (by dsimp only; omega))),
        ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hgram]; exact Matrix.PosDef.one

/-- Isometric linear embedding $\iota : \mathbb{R}^n \hookrightarrow \mathbb{R}^{2n}$ sending
position vector $q = (q_0, \dots, q_{n-1})$ to zero-velocity equilibrium state
$(q_0, 0, \dots, q_{n-1}, 0)$. -/
noncomputable def doubleIntegratorPosEmbed (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) where
  toFun q := WithLp.toLp 2 fun r : Fin (2 * n) ↦
    if h : r.1 % 2 = 0 then q.ofLp ⟨r.1 / 2, by omega⟩ else 0
  map_add' q₁ q₂ := WithLp.ofLp_injective 2 (by
    ext r; simp only [PiLp.add_apply]; split_ifs <;> simp)
  map_smul' c q := WithLp.ofLp_injective 2 (by
    ext r; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp)
  norm_map' q := by
    change ‖WithLp.toLp 2 fun r : Fin (2 * n) ↦
      if h : r.1 % 2 = 0 then q.ofLp ⟨r.1 / 2, by omega⟩ else 0‖ = ‖q‖
    have hsq :
        ‖(WithLp.toLp 2 fun r : Fin (2 * n) ↦
          if h : r.1 % 2 = 0 then q.ofLp ⟨r.1 / 2, by omega⟩ else 0)‖ ^ 2 = ‖q‖ ^ 2 := by
      simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.norm_eq_abs, sq_abs]
      have hsplit : ∀ i : Fin n,
          (if h : (2 * i.1) % 2 = 0 then q.ofLp ⟨(2 * i.1) / 2, by omega⟩ else 0) ^ 2 +
          (if h : (2 * i.1 + 1) % 2 = 0 then q.ofLp ⟨(2 * i.1 + 1) / 2, by omega⟩ else 0) ^ 2 =
          q.ofLp i ^ 2 := fun i ↦ by
        split_ifs with h1 h2
        · omega
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact congrArg (fun x ↦ x ^ 2) (congrArg q.ofLp (Fin.ext (by dsimp only; omega)))
        · omega
        · omega
      simp_rw [← hsplit]
      let emb : Fin n ⊕ Fin n ↪ Fin (2 * n) :=
        ⟨Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩), by
          rintro (i | i) (j | j) h
          · simp only [Sum.elim_inl, Fin.mk.injEq] at h
            exact congrArg Sum.inl (Fin.ext (by omega))
          · simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h; omega
          · simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h; omega
          · simp only [Sum.elim_inr, Fin.mk.injEq] at h
            exact congrArg Sum.inr (Fin.ext (by omega))⟩
      have huniv : Finset.univ.map emb = (Finset.univ : Finset (Fin (2 * n))) := by
        ext r; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
        by_cases h : r.1 % 2 = 0
        · refine ⟨Sum.inl ⟨r.1 / 2, by omega⟩, Fin.ext ?_⟩
          change 2 * (r.1 / 2) = r.1; omega
        · refine ⟨Sum.inr ⟨r.1 / 2, by omega⟩, Fin.ext ?_⟩
          change 2 * (r.1 / 2) + 1 = r.1; omega
      rw [← huniv, Finset.sum_map, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl
    nlinarith [norm_nonneg (WithLp.toLp 2 fun r : Fin (2 * n) ↦
      if h : r.1 % 2 = 0 then q.ofLp ⟨r.1 / 2, by omega⟩ else 0), norm_nonneg q]

/-- Defining linear-isometry formula for `doubleIntegratorPosEmbed`. -/
theorem doubleIntegratorPosEmbed_def (n : ℕ) :
    (doubleIntegratorPosEmbed n : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (2 * n))) =
      fun q ↦ WithLp.toLp 2 fun r : Fin (2 * n) ↦
        if h : r.1 % 2 = 0 then q.ofLp ⟨r.1 / 2, by omega⟩ else 0 := rfl

/-- Coordinate evaluation of `doubleIntegratorPosEmbed n q`. -/
@[simp, grind =]
theorem doubleIntegratorPosEmbed_apply (n : ℕ) (q : EuclideanSpace ℝ (Fin n)) (r : Fin (2 * n)) :
    (doubleIntegratorPosEmbed n q).ofLp r =
      if h : r.1 % 2 = 0 then q.ofLp ⟨r.1 / 2, by omega⟩ else 0 := rfl

/-- Every embedded position vector `doubleIntegratorPosEmbed n q` lies in the equilibrium
subspace `equilibriumSubspace (doubleIntegratorNDA n)`. -/
theorem doubleIntegratorPosEmbed_mem_equilibriumSubspace (n : ℕ)
    (q : EuclideanSpace ℝ (Fin n)) :
    doubleIntegratorPosEmbed n q ∈ equilibriumSubspace (doubleIntegratorNDA n) := by
  rw [mem_equilibriumSubspace_iff]; ext r
  simp only [Matrix.mulVec, dotProduct, doubleIntegratorNDA_apply, doubleIntegratorPosEmbed_apply,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  split_ifs <;> simp_all
  omega

/-- Continuous linear position projection $\pi : \mathbb{R}^{2n} \to \mathbb{R}^n$ extracting
even-indexed position coordinates $(x_0, x_2, \dots, x_{2n-2})$. -/
noncomputable def doubleIntegratorPosProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearMap.mk (AddHom.mk
    (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
      WithLp.toLp 2 fun i : Fin n ↦ x.ofLp ⟨2 * i.1, by omega⟩)
    (fun x y ↦ WithLp.ofLp_injective 2 (by ext i; simp)))
    (fun c x ↦ WithLp.ofLp_injective 2 (by ext i; simp))).toContinuousLinearMap

/-- Coordinate evaluation of `doubleIntegratorPosProj n x`. -/
@[simp, grind =]
theorem doubleIntegratorPosProj_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) (i : Fin n) :
    (doubleIntegratorPosProj n x).ofLp i = x.ofLp ⟨2 * i.1, by omega⟩ := rfl

/-- `doubleIntegratorPosProj n` is a left inverse to `doubleIntegratorPosEmbed n`. -/
@[simp]
theorem doubleIntegratorPosProj_posEmbed (n : ℕ) (q : EuclideanSpace ℝ (Fin n)) :
    doubleIntegratorPosProj n (doubleIntegratorPosEmbed n q) = q :=
  WithLp.ofLp_injective 2 (by
    ext i; simp only [doubleIntegratorPosProj_apply, doubleIntegratorPosEmbed_apply]
    split_ifs with h1
    · exact congrArg q.ofLp (Fin.ext (by dsimp only; omega))
    · omega)

/-- On `equilibriumSubspace (doubleIntegratorNDA n)`, `doubleIntegratorPosEmbed n ∘
doubleIntegratorPosProj n` acts as the identity. -/
theorem doubleIntegratorPosEmbed_posProj_of_mem_equilibriumSubspace {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (2 * n))}
    (hx : x ∈ equilibriumSubspace (doubleIntegratorNDA n)) :
    doubleIntegratorPosEmbed n (doubleIntegratorPosProj n x) = x := by
  rw [mem_equilibriumSubspace_iff] at hx
  apply WithLp.ofLp_injective 2; ext r
  simp only [doubleIntegratorPosEmbed_apply, doubleIntegratorPosProj_apply]
  split_ifs with h0
  · exact congrArg x.ofLp (Fin.ext (by dsimp only; omega))
  · have hrow := congrFun hx ⟨r.1 - 1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, doubleIntegratorNDA_apply, Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single r] at hrow
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), one_mul] at hrow
      exact hrow.symm
    · intro c _ hc
      split_ifs with h1
      · exact absurd (Fin.ext (by omega)) hc
      · exact zero_mul _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def diBlockEntry (a b c : ℝ) {n : ℕ} (r col : Fin (2 * n)) : ℝ :=
  if r = col ∧ r.1 % 2 = 0 then a
  else if (r.1 % 2 = 0 ∧ col.1 = r.1 + 1) ∨ (col.1 % 2 = 0 ∧ r.1 = col.1 + 1) then b
  else if r = col ∧ r.1 % 2 = 1 then c
  else 0

private lemma diBlockEntry_self_even (a b c : ℝ) {n : ℕ} {r col : Fin (2 * n)}
    (hrc : r = col) (he : r.1 % 2 = 0) : diBlockEntry a b c r col = a := by
  subst hrc; simp [diBlockEntry, he]

private lemma diBlockEntry_self_odd (a b c : ℝ) {n : ℕ} {r col : Fin (2 * n)}
    (hrc : r = col) (ho : r.1 % 2 = 1) : diBlockEntry a b c r col = c := by
  subst hrc; unfold diBlockEntry
  split_ifs with h1 h2 h3
  · omega
  · rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · rfl
  · exact absurd ⟨rfl, ho⟩ h3

private lemma diBlockEntry_adj (a b c : ℝ) {n : ℕ} {r col : Fin (2 * n)}
    (hrc : r ≠ col)
    (hadj : (r.1 % 2 = 0 ∧ col.1 = r.1 + 1) ∨ (col.1 % 2 = 0 ∧ r.1 = col.1 + 1)) :
    diBlockEntry a b c r col = b := by
  unfold diBlockEntry
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hrc), ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]

private lemma diBlockEntry_zero (a b c : ℝ) {n : ℕ} {r col : Fin (2 * n)}
    (hrc : r ≠ col)
    (hnadj : ¬((r.1 % 2 = 0 ∧ col.1 = r.1 + 1) ∨ (col.1 % 2 = 0 ∧ r.1 = col.1 + 1))) :
    diBlockEntry a b c r col = 0 := by
  unfold diBlockEntry
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hrc),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnadj),
    ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hrc)]

private def doubleIntegratorNDGramianInv (n : ℕ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of (diBlockEntry 12 (-6) 4)

private lemma inv_controllabilityGramian01_doubleIntegratorND (n : ℕ) :
    (controllabilityGramian01 (doubleIntegratorNDA n) (doubleIntegratorNDB n))⁻¹ =
      doubleIntegratorNDGramianInv n := by
  have hA2 : (doubleIntegratorNDA n) ^ 2 = 0 := by
    ext r c; simp only [sq, Matrix.mul_apply, doubleIntegratorNDA_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_; split_ifs <;> simp_all; omega
  let W_block : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.of (diBlockEntry (1 / 3) (1 / 2) 1)
  have hW_eq :
      controllabilityGramian01 (doubleIntegratorNDA n) (doubleIntegratorNDB n) = W_block := by
    ext r c
    have hint : IntervalIntegrable
        (fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • doubleIntegratorNDA n) * doubleIntegratorNDB n *
          (doubleIntegratorNDB n)ᵀ * NormedSpace.exp ((1 - τ) • (doubleIntegratorNDA n)ᵀ))
        volume 0 1 :=
      (((((continuous_exp_one_sub_smul (doubleIntegratorNDA n)).matrix_mul
        continuous_const).matrix_mul continuous_const).matrix_mul
        (continuous_exp_one_sub_smul (doubleIntegratorNDA n)ᵀ))).intervalIntegrable 0 1
    rw [controllabilityGramian01_def]
    change matrix_entry_clm r c (∫ τ in (0 : ℝ)..1, _) = W_block r c
    rw [← (matrix_entry_clm r c).intervalIntegral_comp_comm hint]
    have hpt : ∀ τ : ℝ,
        matrix_entry_clm r c (NormedSpace.exp ((1 - τ) • doubleIntegratorNDA n) *
          doubleIntegratorNDB n * (doubleIntegratorNDB n)ᵀ *
          NormedSpace.exp ((1 - τ) • (doubleIntegratorNDA n)ᵀ)) =
        diBlockEntry ((1 - τ) ^ 2) (1 - τ) 1 r c := fun τ ↦ by
      change (NormedSpace.exp ((1 - τ) • doubleIntegratorNDA n) * doubleIntegratorNDB n *
          (doubleIntegratorNDB n)ᵀ * NormedSpace.exp ((1 - τ) • (doubleIntegratorNDA n)ᵀ)) r c = _
      rw [show NormedSpace.exp ((1 - τ) • (doubleIntegratorNDA n)ᵀ) =
          (NormedSpace.exp ((1 - τ) • doubleIntegratorNDA n))ᵀ by
            rw [← Matrix.exp_transpose, Matrix.transpose_smul],
        Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_apply]
      have hcol : ∀ (row : Fin (2 * n)) (j : Fin n),
          (NormedSpace.exp ((1 - τ) • doubleIntegratorNDA n) * doubleIntegratorNDB n) row j =
            if row.1 = 2 * j.1 then 1 - τ
            else if row.1 = 2 * j.1 + 1 then 1 else 0 := fun row j ↦ by
        rw [exp_smul_of_sq_eq_zero hA2 (1 - τ), Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.add_apply, Matrix.smul_apply, doubleIntegratorNDB_apply,
          doubleIntegratorNDA_mul_NDB, smul_eq_mul]
        split_ifs <;> simp_all
      simp_rw [Matrix.transpose_apply, hcol, diBlockEntry]
      rw [Finset.sum_eq_single ⟨r.1 / 2, by omega⟩]
      · by_cases hrc : r = c
        · subst hrc; by_cases hpar : r.1 % 2 = 0
          · simp only [eq_true hpar, ↓reduceIte,
              eq_true (show r.1 = 2 * (r.1 / 2) by omega), and_self, sq]
          · simp only [eq_false hpar, ↓reduceIte, eq_true (show r.1 % 2 = 1 by omega),
              eq_true (show r.1 = 2 * (r.1 / 2) + 1 by omega),
              eq_false (show ¬(r.1 = 2 * (r.1 / 2)) by omega), mul_one, and_self, and_false,
              false_and, or_self]
        · by_cases hp1 : r.1 % 2 = 0 ∧ c.1 = r.1 + 1
          · simp only [eq_false hrc, eq_true hp1, false_and, ↓reduceIte, true_or,
              eq_true (show r.1 = 2 * (r.1 / 2) by omega),
              eq_true (show c.1 = 2 * (r.1 / 2) + 1 by omega),
              eq_false (show ¬(c.1 = 2 * (r.1 / 2)) by omega), mul_one]
          · by_cases hp2 : c.1 % 2 = 0 ∧ r.1 = c.1 + 1
            · simp only [eq_false hrc, eq_false hp1, eq_true hp2, false_and, ↓reduceIte, or_true,
                eq_true (show r.1 = 2 * (r.1 / 2) + 1 by omega),
                eq_false (show ¬(r.1 = 2 * (r.1 / 2)) by omega),
                eq_true (show c.1 = 2 * (r.1 / 2) by omega), one_mul]
            · simp only [eq_false hrc, false_and, ↓reduceIte, eq_false hp1, eq_false hp2, or_self]
              rcases r with ⟨r, hr⟩; rcases c with ⟨c, hc⟩; dsimp only at *
              have hne : r ≠ c := fun h ↦ hrc (by subst h; rfl)
              split_ifs <;> first | (norm_num; done) | (exfalso; omega)
      · intro j _ hj
        simp only [
          eq_false (show ¬(r.1 = 2 * j.1) from fun h ↦ hj (Fin.ext (by dsimp only; omega))),
          eq_false (show ¬(r.1 = 2 * j.1 + 1) from fun h ↦ hj (Fin.ext (by dsimp only; omega))),
          ↓reduceIte, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hpt]; simp only [W_block, diBlockEntry, Matrix.of_apply]
    split_ifs
    · exact integral_one_sub_sq
    · exact integral_one_sub
    · simp
    · simp
  rw [hW_eq]; refine Matrix.inv_eq_right_inv ?_; ext r c
  simp only [W_block, doubleIntegratorNDGramianInv, Matrix.mul_apply, Matrix.of_apply,
    Matrix.one_apply]
  let k₀ : Fin (2 * n) := ⟨2 * (r.1 / 2), by omega⟩
  let k₁ : Fin (2 * n) := ⟨2 * (r.1 / 2) + 1, by omega⟩
  rw [← Finset.sum_subset (Finset.subset_univ {k₀, k₁}) (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h1 : k.1 ≠ 2 * (r.1 / 2) := fun h ↦ hk.1 (Fin.ext h)
      have h2 : k.1 ≠ 2 * (r.1 / 2) + 1 := fun h ↦ hk.2 (Fin.ext h)
      have hrk : r ≠ k := fun h ↦ by subst h; omega
      rw [diBlockEntry_zero _ _ _ hrk
        (show ¬((r.1 % 2 = 0 ∧ k.1 = r.1 + 1) ∨ (k.1 % 2 = 0 ∧ r.1 = k.1 + 1)) by omega),
        zero_mul]),
    Finset.sum_pair (fun h ↦ by simp [k₀, k₁, Fin.ext_iff] at h)]
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte]; by_cases hpar : r.1 % 2 = 0
    · have hk0 : k₀ = r := Fin.ext (by simp [k₀]; omega)
      have hne1 : r ≠ k₁ := fun h ↦ by simp [k₁, Fin.ext_iff] at h; omega
      have hadj1 : (r.1 % 2 = 0 ∧ k₁.1 = r.1 + 1) ∨ (k₁.1 % 2 = 0 ∧ r.1 = k₁.1 + 1) :=
        Or.inl ⟨hpar, by simp [k₁]; omega⟩
      have hadj1' : (k₁.1 % 2 = 0 ∧ r.1 = k₁.1 + 1) ∨ (r.1 % 2 = 0 ∧ k₁.1 = r.1 + 1) :=
        Or.inr ⟨hpar, by simp [k₁]; omega⟩
      rw [hk0, diBlockEntry_self_even _ _ _ rfl hpar, diBlockEntry_self_even _ _ _ rfl hpar,
        diBlockEntry_adj _ _ _ hne1 hadj1, diBlockEntry_adj _ _ _ hne1.symm hadj1']
      norm_num
    · have hk1 : k₁ = r := Fin.ext (by simp [k₁]; omega)
      have hne0 : r ≠ k₀ := fun h ↦ by simp [k₀, Fin.ext_iff] at h; omega
      have hadj0 : (r.1 % 2 = 0 ∧ k₀.1 = r.1 + 1) ∨ (k₀.1 % 2 = 0 ∧ r.1 = k₀.1 + 1) :=
        Or.inr ⟨by simp [k₀], by simp [k₀]; omega⟩
      have hadj0' : (k₀.1 % 2 = 0 ∧ r.1 = k₀.1 + 1) ∨ (r.1 % 2 = 0 ∧ k₀.1 = r.1 + 1) :=
        Or.inl ⟨by simp [k₀], by simp [k₀]; omega⟩
      rw [hk1, diBlockEntry_adj _ _ _ hne0 hadj0, diBlockEntry_adj _ _ _ hne0.symm hadj0',
        diBlockEntry_self_odd _ _ _ rfl (by omega), diBlockEntry_self_odd _ _ _ rfl (by omega)]
      norm_num
  · simp only [hrc, ↓reduceIte]
    by_cases hp1 : r.1 % 2 = 0 ∧ c.1 = r.1 + 1
    · have hk0 : k₀ = r := Fin.ext (by simp [k₀]; omega)
      have hk1 : k₁ = c := Fin.ext (by simp [k₁]; omega)
      rw [hk0, hk1, diBlockEntry_self_even _ _ _ rfl hp1.1,
        diBlockEntry_adj _ _ _ hrc (Or.inl hp1),
        diBlockEntry_adj _ _ _ hrc (Or.inl hp1),
        diBlockEntry_self_odd _ _ _ rfl (by omega)]
      norm_num
    · by_cases hp2 : c.1 % 2 = 0 ∧ r.1 = c.1 + 1
      · have hk0 : k₀ = c := Fin.ext (by simp [k₀]; omega)
        have hk1 : k₁ = r := Fin.ext (by simp [k₁]; omega)
        rw [hk0, hk1, diBlockEntry_adj _ _ _ hrc (Or.inr hp2),
          diBlockEntry_self_even _ _ _ rfl hp2.1,
          diBlockEntry_self_odd _ _ _ rfl (by omega),
          diBlockEntry_adj _ _ _ hrc (Or.inr hp2)]
        norm_num
      · have : r.1 ≠ c.1 := fun h ↦ hrc (Fin.ext h)
        have hne0 : k₀ ≠ c := fun h ↦ by subst h; simp [k₀] at *; omega
        have hne1 : k₁ ≠ c := fun h ↦ by subst h; simp [k₁] at *; omega
        rw [diBlockEntry_zero _ _ _ hne0
          (show ¬((k₀.1 % 2 = 0 ∧ c.1 = k₀.1 + 1) ∨ (c.1 % 2 = 0 ∧ k₀.1 = c.1 + 1)) by
            simp [k₀]; omega),
          diBlockEntry_zero _ _ _ hne1
          (show ¬((k₁.1 % 2 = 0 ∧ c.1 = k₁.1 + 1) ∨ (c.1 % 2 = 0 ∧ k₁.1 = c.1 + 1)) by
            simp [k₁]; omega)]
        ring

/-- Minimum-energy optimal control cost of the $n$-dimensional decoupled double integrator between
embedded equilibrium states:
$c(\iota(q_1), \iota(q_2)) = 12 \|q_1 - q_2\|_2^2$. -/
theorem optimalControlCost_doubleIntegratorND_posEmbed (n : ℕ)
    (q₁ q₂ : EuclideanSpace ℝ (Fin n)) :
    optimalControlCost (doubleIntegratorNDA n) (doubleIntegratorNDB n)
        (fun p ↦ ‖p.2‖ ^ 2)
        (doubleIntegratorPosEmbed n q₁) (doubleIntegratorPosEmbed n q₂) =
      12 * ‖q₁ - q₂‖ ^ 2 := by
  rw [optimalControlCost_norm_sq_of_mem_equilibriumSubspace (isControllable_doubleIntegratorND n)
    (doubleIntegratorPosEmbed_mem_equilibriumSubspace n q₁),
    inv_controllabilityGramian01_doubleIntegratorND]
  set δ : Fin (2 * n) → ℝ :=
    (doubleIntegratorPosEmbed n q₂).ofLp - (doubleIntegratorPosEmbed n q₁).ofLp
  have hδ_even : ∀ i : Fin n, δ ⟨2 * i.1, by omega⟩ = (q₂ - q₁).ofLp i := fun i ↦ by
    simp only [δ, Pi.sub_apply, doubleIntegratorPosEmbed_apply]
    split_ifs with h1
    · exact congrArg (q₂ - q₁).ofLp (Fin.ext (by dsimp only; omega))
    · omega
  have hδ_odd : ∀ r : Fin (2 * n), r.1 % 2 ≠ 0 → δ r = 0 := fun r hr ↦ by
    simp [δ, doubleIntegratorPosEmbed_apply, hr]
  have hmul : ∀ r : Fin (2 * n), r.1 % 2 = 0 →
      (doubleIntegratorNDGramianInv n *ᵥ δ) r = 12 * δ r := fun r hr ↦ by
    simp only [Matrix.mulVec, dotProduct, doubleIntegratorNDGramianInv, diBlockEntry,
      Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro c _ hcr; by_cases hce : c.1 % 2 = 0
      · simp [hcr.symm,
          show ¬((r.1 % 2 = 0 ∧ c.1 = r.1 + 1) ∨ (c.1 % 2 = 0 ∧ r.1 = c.1 + 1)) by omega]
      · simp [hδ_odd c hce]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let emb : Fin n ↪ Fin (2 * n) :=
    ⟨fun i ↦ ⟨2 * i.1, by omega⟩, fun i j h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
  have hdot : δ ⬝ᵥ (doubleIntegratorNDGramianInv n *ᵥ δ) =
      ∑ i : Fin n, 12 * (q₂ - q₁).ofLp i ^ 2 := by
    simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun r _ hr ↦ by
        rw [Finset.mem_map] at hr
        rw [hδ_odd r fun hev ↦ hr ⟨⟨r.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by
          change 2 * (r.1 / 2) = r.1; omega)⟩, zero_mul]),
      Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change δ ⟨2 * i.1, by omega⟩ * (doubleIntegratorNDGramianInv n *ᵥ δ) ⟨2 * i.1, by omega⟩ = _
    rw [hmul _ (by dsimp only; omega), hδ_even i]; ring
  rw [hdot, ← Finset.mul_sum, norm_sub_rev]
  simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.norm_eq_abs, sq_abs]

private lemma measurableEmbedding_doubleIntegratorPosEmbed (n : ℕ) :
    MeasurableEmbedding (doubleIntegratorPosEmbed n) :=
  (doubleIntegratorPosEmbed n).isometry.isClosedEmbedding.measurableEmbedding

private lemma pushforward_proj_comp_embed (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℝ (Fin (2 * n))}
    (hf : AEMeasurable f (pushforwardMeasure (doubleIntegratorPosEmbed n) μ)) :
    pushforwardMeasure (doubleIntegratorPosProj n)
        (pushforwardMeasure f (pushforwardMeasure (doubleIntegratorPosEmbed n) μ)) =
      pushforwardMeasure (doubleIntegratorPosProj n ∘ f ∘ doubleIntegratorPosEmbed n) μ := by
  let ι := doubleIntegratorPosEmbed n
  let π := doubleIntegratorPosProj n
  have hf' : AEMeasurable f (μ.map ι) := hf
  rw [pushforwardMeasure_def, pushforwardMeasure_def, pushforwardMeasure_def,
    AEMeasurable.map_map_of_aemeasurable π.continuous.measurable.aemeasurable hf',
    AEMeasurable.map_map_of_aemeasurable
      (π.continuous.measurable.comp_aemeasurable hf') ι.continuous.measurable.aemeasurable]
  rfl

private lemma isTransportMap_doubleIntegratorND_lift (n : ℕ)
    {μ₀ ν₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {S₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hS₀ : IsTransportMap μ₀ ν₀ S₀) :
    IsTransportMap (pushforwardMeasure (doubleIntegratorPosEmbed n) μ₀)
      (pushforwardMeasure (doubleIntegratorPosEmbed n) ν₀)
      (fun x ↦ doubleIntegratorPosEmbed n (S₀ (doubleIntegratorPosProj n x))) := by
  let ι := doubleIntegratorPosEmbed n
  let π := doubleIntegratorPosProj n
  have hπ_ι : π ∘ ι = id := funext fun q ↦ doubleIntegratorPosProj_posEmbed n q
  have hmap_proj : (μ₀.map ι).map π = μ₀ := by
    rw [Measure.map_map π.continuous.measurable ι.continuous.measurable, hπ_ι, Measure.map_id]
  have hm : AEMeasurable (fun x ↦ ι (S₀ (π x))) (pushforwardMeasure ι μ₀) := by
    rw [pushforwardMeasure_def]
    refine ι.continuous.measurable.comp_aemeasurable ?_
    have hS₀' : AEMeasurable S₀ ((μ₀.map ι).map π) := by
      rw [hmap_proj]
      exact hS₀.1
    exact hS₀'.comp_measurable π.continuous.measurable
  refine ⟨hm, ?_⟩
  have hS₀_map : μ₀.map S₀ = ν₀ := hS₀.2
  rw [pushforwardMeasure_def, pushforwardMeasure_def, pushforwardMeasure_def,
    AEMeasurable.map_map_of_aemeasurable hm ι.continuous.measurable.aemeasurable,
    show ((fun x ↦ ι (S₀ (π x))) ∘ ι) = ι ∘ S₀ from funext fun q ↦ by simp [ι, π],
    ← AEMeasurable.map_map_of_aemeasurable ι.continuous.measurable.aemeasurable hS₀.1,
    hS₀_map]

/-- Equivalence between Monge optimal transport maps for the $n$-dimensional decoupled double
integrator minimum-energy cost on embedded equilibrium measures and Monge optimal transport maps
for squared Euclidean distance `‖q₁ - q₂‖ ^ 2` on $\mathbb{R}^n$. -/
theorem isMongeOptimalMap_doubleIntegratorND_iff_sq_norm (n : ℕ)
    (μ₀ ν₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (T₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsMongeOptimalMap
        (fun z : EuclideanSpace ℝ (Fin (2 * n)) × EuclideanSpace ℝ (Fin (2 * n)) ↦
          optimalControlCost (doubleIntegratorNDA n) (doubleIntegratorNDB n)
            (fun p ↦ ‖p.2‖ ^ 2) z.1 z.2)
        (pushforwardMeasure (doubleIntegratorPosEmbed n) μ₀)
        (pushforwardMeasure (doubleIntegratorPosEmbed n) ν₀)
        (fun x ↦ doubleIntegratorPosEmbed n (T₀ (doubleIntegratorPosProj n x))) ↔
      IsMongeOptimalMap
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ 2)
        μ₀ ν₀ T₀ := by
  let ι := doubleIntegratorPosEmbed n
  let π := doubleIntegratorPosProj n
  let cDI : EuclideanSpace ℝ (Fin (2 * n)) × EuclideanSpace ℝ (Fin (2 * n)) → ℝ := fun z ↦
    optimalControlCost (doubleIntegratorNDA n) (doubleIntegratorNDB n)
      (fun p ↦ ‖p.2‖ ^ 2) z.1 z.2
  let cSq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z.1 - z.2‖ ^ 2
  have himb : MeasurableEmbedding ι := measurableEmbedding_doubleIntegratorPosEmbed n
  have hπ_ι : π ∘ ι = id := funext fun q ↦ doubleIntegratorPosProj_posEmbed n q
  have hcost_pt : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin n), cDI (ι q₁, ι q₂) = 12 * cSq (q₁, q₂) :=
    optimalControlCost_doubleIntegratorND_posEmbed n
  have hproj_id : ∀ μ : Measure (EuclideanSpace ℝ (Fin n)),
      pushforwardMeasure π (pushforwardMeasure ι μ) = μ := fun μ ↦ by
    rw [pushforwardMeasure_def, pushforwardMeasure_def,
      Measure.map_map π.continuous.measurable ι.continuous.measurable, hπ_ι, Measure.map_id]
  have hint_lift : ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Integrable (fun x ↦ cDI (x, ι (g (π x)))) (pushforwardMeasure ι μ₀) ↔
        Integrable (fun q ↦ cSq (q, g q)) μ₀ := fun g ↦ by
    rw [pushforwardMeasure_def, himb.integrable_map_iff,
      show ((fun x ↦ cDI (x, ι (g (π x)))) ∘ ι) = fun q ↦ 12 * cSq (q, g q) from
        funext fun q ↦ by simp only [Function.comp_apply, ι, π, doubleIntegratorPosProj_posEmbed]
                          exact hcost_pt q (g q)]
    exact integrable_const_mul_iff (by norm_num : IsUnit (12 : ℝ)) _
  have hobj_lift : ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      mongeObjective cDI (pushforwardMeasure ι μ₀) (fun x ↦ ι (g (π x))) =
        12 * mongeObjective cSq μ₀ g := fun g ↦ by
    rw [mongeObjective_def, mongeObjective_def, pushforwardMeasure_def, himb.integral_map,
      show (fun q ↦ cDI (ι q, ι (g (π (ι q))))) =
        fun q ↦ 12 * cSq (q, g q) from
        funext fun q ↦ by
          simp only [ι, π, doubleIntegratorPosProj_posEmbed]
          exact hcost_pt q (g q),
      integral_const_mul]
  have hlaw_iff : IsTransportMap (pushforwardMeasure ι μ₀) (pushforwardMeasure ι ν₀)
      (fun x ↦ ι (T₀ (π x))) ↔ IsTransportMap μ₀ ν₀ T₀ := by
    refine ⟨fun ⟨hm, hmap⟩ ↦ ⟨by
      have h1 : AEMeasurable (ι ∘ fun q ↦ T₀ (π (ι q))) μ₀ :=
        hm.comp_aemeasurable himb.measurable.aemeasurable
      have h2 : AEMeasurable (fun q ↦ T₀ (π (ι q))) μ₀ :=
        himb.aemeasurable_comp_iff.mp h1
      simpa [ι, π] using h2, ?_⟩,
      isTransportMap_doubleIntegratorND_lift n⟩
    have h1 := congrArg (pushforwardMeasure π) hmap
    rwa [pushforward_proj_comp_embed n μ₀ hm, hproj_id ν₀,
      show (π ∘ (fun x ↦ ι (T₀ (π x))) ∘ ι) = T₀ from funext fun q ↦ by simp [ι, π]] at h1
  constructor
  · rintro ⟨hlawT, hintT, hminT⟩
    refine ⟨hlaw_iff.mp hlawT, (hint_lift T₀).mp hintT, fun S₀ hlawS₀ hintS₀ ↦ ?_⟩
    have hle := hminT (fun x ↦ ι (S₀ (π x))) (isTransportMap_doubleIntegratorND_lift n hlawS₀)
      ((hint_lift S₀).mpr hintS₀)
    rw [hobj_lift T₀, hobj_lift S₀] at hle; linarith
  · rintro ⟨hlawT₀, hintT₀, hminT₀⟩
    refine ⟨hlaw_iff.mpr hlawT₀, (hint_lift T₀).mpr hintT₀, fun S hlawS hintS ↦ ?_⟩
    let S₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦ π (S (ι q))
    have hlawS₀ : IsTransportMap μ₀ ν₀ S₀ := by
      refine ⟨π.continuous.measurable.comp_aemeasurable
        (hlawS.1.comp_aemeasurable ι.continuous.measurable.aemeasurable), ?_⟩
      have h1 := congrArg (pushforwardMeasure π) hlawS.2
      rwa [pushforward_proj_comp_embed n μ₀ hlawS.1, hproj_id ν₀] at h1
    have hrange_eq : Set.range ι =
        (equilibriumSubspace (doubleIntegratorNDA n) : Set (EuclideanSpace ℝ (Fin (2 * n)))) :=
      Set.ext fun x ↦ ⟨fun ⟨q, hq⟩ ↦ hq ▸ doubleIntegratorPosEmbed_mem_equilibriumSubspace n q,
        fun hx ↦ ⟨π x, doubleIntegratorPosEmbed_posProj_of_mem_equilibriumSubspace hx⟩⟩
    have hae_lift : ∀ᵐ q ∂μ₀, ι (S₀ q) = S (ι q) := by
      have hnull : (pushforwardMeasure ι ν₀) (Set.range ι)ᶜ = 0 := by
        rw [pushforwardMeasure_apply ι.continuous.measurable ν₀ himb.measurableSet_range.compl,
          show ι ⁻¹' (Set.range ι)ᶜ = ∅ from Set.ext fun q ↦ by simp, measure_empty]
      rw [← hlawS.2, pushforwardMeasure_apply_of_aemeasurable hlawS.1
        himb.measurableSet_range.compl, pushforwardMeasure_def, himb.map_apply,
        show ι ⁻¹' (S ⁻¹' (Set.range ι)ᶜ) =
          {q | S (ι q) ∉ equilibriumSubspace (doubleIntegratorNDA n)} from
          Set.ext fun q ↦ by simp [hrange_eq], ← ae_iff] at hnull
      filter_upwards [hnull] with q hq
      exact doubleIntegratorPosEmbed_posProj_of_mem_equilibriumSubspace hq
    have hcongr : (fun q ↦ cDI (ι q, S (ι q))) =ᵐ[μ₀] fun q ↦ 12 * cSq (q, S₀ q) := by
      filter_upwards [hae_lift] with q hq; rw [← hq, hcost_pt]
    have hintS₀ : Integrable (fun q ↦ cSq (q, S₀ q)) μ₀ :=
      (integrable_const_mul_iff (by norm_num : IsUnit (12 : ℝ)) _).mp
        ((by rwa [pushforwardMeasure_def, himb.integrable_map_iff] at hintS :
          Integrable (fun q ↦ cDI (ι q, S (ι q))) μ₀).congr hcongr)
    have hobjS :
        mongeObjective cDI (pushforwardMeasure ι μ₀) S = 12 * mongeObjective cSq μ₀ S₀ := by
      rw [mongeObjective_def, mongeObjective_def, pushforwardMeasure_def, himb.integral_map,
        integral_congr_ae hcongr, integral_const_mul]
    have hle := hminT₀ S₀ hlawS₀ hintS₀
    change mongeObjective cSq μ₀ T₀ ≤ mongeObjective cSq μ₀ S₀ at hle
    rw [hobj_lift T₀, hobjS]; linarith

/-! ### Part 3: Two-disk initial and target equilibrium measures -/

/-- First disk center $(1/4, 3/4)$ of the two-disk initial measure. -/
noncomputable def twoDiskInitialCenter₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 3 / 4]

/-- Second disk center $(3/4, 1/4)$ of the two-disk initial measure. -/
noncomputable def twoDiskInitialCenter₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]

/-- First disk center $(1/4, 1/4)$ of the two-disk target measure. -/
noncomputable def twoDiskTargetCenter₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]

/-- Second disk center $(3/4, 3/4)$ of the two-disk target measure. -/
noncomputable def twoDiskTargetCenter₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 3 / 4]

/-- Support set of the two-disk initial measure: union of closed disks of radius $1 / 8$
centered at $(1/4, 3/4)$ and $(3/4, 1/4)$. -/
noncomputable def twoDiskInitialSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall twoDiskInitialCenter₁ (1 / 8) ∪
    Metric.closedBall twoDiskInitialCenter₂ (1 / 8)

/-- Support set of the two-disk target measure: union of closed disks of radius $1 / 8$
centered at $(1/4, 1/4)$ and $(3/4, 3/4)$. -/
noncomputable def twoDiskTargetSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall twoDiskTargetCenter₁ (1 / 8) ∪
    Metric.closedBall twoDiskTargetCenter₂ (1 / 8)

private lemma twoDisk_set_props {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hdist_sq : dist c₁ c₂ ^ 2 = 1 / 2) :
    let S := Metric.closedBall c₁ (1 / 8) ∪ Metric.closedBall c₂ (1 / 8)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := (volume S)⁻¹ • volume.restrict S
    volume S = ENNReal.ofReal (Real.pi / 32) ∧
      IsProbabilityMeasure μ ∧
      μ ≪ volume ∧
      (IsCompact μ.support ∧ μ.support ⊆ S) ∧
      IsP2Measure μ := by
  intro S μ
  have hdisj : Disjoint (Metric.closedBall c₁ (1 / 8)) (Metric.closedBall c₂ (1 / 8)) := by
    rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [Metric.mem_closedBall] at hx₁ hx₂
    have htri := dist_triangle c₁ x c₂
    rw [dist_comm c₁ x] at htri
    have hnonneg : 0 ≤ dist c₁ c₂ := dist_nonneg
    have : dist c₁ c₂ ^ 2 ≤ 1 / 16 := by nlinarith
    linarith
  have hvol : volume S = ENNReal.ofReal (Real.pi / 32) := by
    rw [show S = Metric.closedBall c₁ (1 / 8) ∪ Metric.closedBall c₂ (1 / 8) from rfl,
      measure_union hdisj Metric.isClosed_closedBall.measurableSet,
      EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [show μ = (volume S)⁻¹ • volume.restrict S from rfl, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, ENNReal.inv_mul_cancel]
    · rw [hvol, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    · rw [hvol]; exact ENNReal.ofReal_ne_top⟩
  have hcomp_S : IsCompact S :=
    (isCompact_closedBall c₁ (1 / 8)).union (isCompact_closedBall c₂ (1 / 8))
  have hsub : μ.support ⊆ S :=
    Measure.support_subset_of_isClosed hcomp_S.isClosed (by
      change μ Sᶜ = 0
      simp [μ, Measure.restrict_apply hcomp_S.measurableSet.compl])
  have hsupp : IsCompact μ.support ∧ μ.support ⊆ S :=
    ⟨hcomp_S.of_isClosed_subset μ.isClosed_support hsub, hsub⟩
  refine ⟨hvol, hprob, fun s hs ↦ ?_, hsupp, ?_⟩
  · simp [μ, le_antisymm ((Measure.restrict_apply_le S s).trans_eq hs) zero_le]
  rw [isP2Measure_iff_integrable_norm_sq]
  refine ⟨hprob, ?_⟩
  rw [← integrableOn_univ]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 := by fun_prop
  exact (hcont.continuousOn.integrableOn_compact hsupp.1).congr_set_ae
    (ae_eq_univ.mpr Measure.measure_compl_support).symm

private lemma dist_sq_fin2 (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![c, d]) ^ 2 =
      (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [dist_eq_norm]
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact Real.sq_sqrt (by positivity)

private lemma dist_sq_twoDiskInitial :
    dist twoDiskInitialCenter₁ twoDiskInitialCenter₂ ^ 2 = 1 / 2 := by
  dsimp only [twoDiskInitialCenter₁, twoDiskInitialCenter₂]; rw [dist_sq_fin2]; norm_num

private lemma dist_sq_twoDiskTarget :
    dist twoDiskTargetCenter₁ twoDiskTargetCenter₂ ^ 2 = 1 / 2 := by
  dsimp only [twoDiskTargetCenter₁, twoDiskTargetCenter₂]; rw [dist_sq_fin2]; norm_num

/-- Two-dimensional Lebesgue area $\pi / 32$ of `twoDiskInitialSet`. -/
theorem volume_twoDiskInitialSet : volume twoDiskInitialSet = ENNReal.ofReal (Real.pi / 32) :=
  (twoDisk_set_props dist_sq_twoDiskInitial).1

/-- Two-dimensional Lebesgue area $\pi / 32$ of `twoDiskTargetSet`. -/
theorem volume_twoDiskTargetSet : volume twoDiskTargetSet = ENNReal.ofReal (Real.pi / 32) :=
  (twoDisk_set_props dist_sq_twoDiskTarget).1

/-- Normalized uniform probability measure on `twoDiskInitialSet` in $\mathbb{R}^2$. -/
noncomputable def twoDiskInitialMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume twoDiskInitialSet)⁻¹ • volume.restrict twoDiskInitialSet

/-- Normalized uniform probability measure on `twoDiskTargetSet` in $\mathbb{R}^2$. -/
noncomputable def twoDiskTargetMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume twoDiskTargetSet)⁻¹ • volume.restrict twoDiskTargetSet

/-- `twoDiskInitialMeasure` is a probability measure on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_twoDiskInitialMeasure :
    IsProbabilityMeasure twoDiskInitialMeasure :=
  (twoDisk_set_props dist_sq_twoDiskInitial).2.1

/-- `twoDiskTargetMeasure` is a probability measure on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_twoDiskTargetMeasure :
    IsProbabilityMeasure twoDiskTargetMeasure :=
  (twoDisk_set_props dist_sq_twoDiskTarget).2.1

/-- `twoDiskInitialMeasure` is absolutely continuous with respect to two-dimensional Lebesgue
measure `volume`. -/
theorem twoDiskInitialMeasure_absolutelyContinuous_volume :
    twoDiskInitialMeasure ≪ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (twoDisk_set_props dist_sq_twoDiskInitial).2.2.1

/-- `twoDiskTargetMeasure` is absolutely continuous with respect to two-dimensional Lebesgue
measure `volume`. -/
theorem twoDiskTargetMeasure_absolutelyContinuous_volume :
    twoDiskTargetMeasure ≪ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (twoDisk_set_props dist_sq_twoDiskTarget).2.2.1

/-- `twoDiskInitialMeasure` has compact support contained in `twoDiskInitialSet`. -/
theorem isCompact_support_twoDiskInitialMeasure :
    IsCompact twoDiskInitialMeasure.support ∧ twoDiskInitialMeasure.support ⊆ twoDiskInitialSet :=
  (twoDisk_set_props dist_sq_twoDiskInitial).2.2.2.1

/-- `twoDiskTargetMeasure` has compact support contained in `twoDiskTargetSet`. -/
theorem isCompact_support_twoDiskTargetMeasure :
    IsCompact twoDiskTargetMeasure.support ∧ twoDiskTargetMeasure.support ⊆ twoDiskTargetSet :=
  (twoDisk_set_props dist_sq_twoDiskTarget).2.2.2.1

/-- `twoDiskInitialMeasure` belongs to $\mathcal{P}_2(\mathbb{R}^2)$. -/
theorem isP2Measure_twoDiskInitialMeasure : IsP2Measure twoDiskInitialMeasure :=
  (twoDisk_set_props dist_sq_twoDiskInitial).2.2.2.2

/-- `twoDiskTargetMeasure` belongs to $\mathcal{P}_2(\mathbb{R}^2)$. -/
theorem isP2Measure_twoDiskTargetMeasure : IsP2Measure twoDiskTargetMeasure :=
  (twoDisk_set_props dist_sq_twoDiskTarget).2.2.2.2

/-- Initial equilibrium measure $\iota_\# \mu$ on $\mathbb{R}^4$ for the two-dimensional double
integrator. -/
noncomputable def twoDiskInitialEquilibriumMeasure : Measure (EuclideanSpace ℝ (Fin 4)) :=
  pushforwardMeasure (doubleIntegratorPosEmbed 2) twoDiskInitialMeasure

/-- Target equilibrium measure $\iota_\# \nu$ on $\mathbb{R}^4$ for the two-dimensional double
integrator. -/
noncomputable def twoDiskTargetEquilibriumMeasure : Measure (EuclideanSpace ℝ (Fin 4)) :=
  pushforwardMeasure (doubleIntegratorPosEmbed 2) twoDiskTargetMeasure

private lemma isEquilibriumMeasure_pushforward_posEmbed2
    {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} (hμ₀ : IsP2Measure μ₀) :
    IsEquilibriumMeasure doubleIntegrator2DA
      (pushforwardMeasure (doubleIntegratorPosEmbed 2) μ₀) := by
  have : IsProbabilityMeasure μ₀ := hμ₀.1
  let ι := doubleIntegratorPosEmbed 2
  rw [isEquilibriumMeasure_iff, isP2Measure_iff_integrable_norm_sq]
  refine ⟨⟨⟨by rw [pushforwardMeasure_apply ι.continuous.measurable μ₀ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩, ?_⟩, ?_⟩
  · rw [pushforwardMeasure_def, integrable_map_measure
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ 2).aestronglyMeasurable
      ι.continuous.aemeasurable,
      show ((fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖ ^ 2) ∘ ι) = fun q ↦ ‖q‖ ^ 2 from
        funext fun q ↦ by simp only [Function.comp_apply, ι.norm_map]]
    exact (isP2Measure_iff_integrable_norm_sq.mp hμ₀).2
  · refine Measure.support_subset_of_isClosed (Submodule.isClosed_of_finiteDimensional _) ?_
    change pushforwardMeasure ι μ₀
      (equilibriumSubspace doubleIntegrator2DA : Set (EuclideanSpace ℝ (Fin 4)))ᶜ = 0
    have hpre :
        ι ⁻¹' (equilibriumSubspace doubleIntegrator2DA : Set (EuclideanSpace ℝ (Fin 4)))ᶜ = ∅ :=
      Set.ext fun q ↦ by
        simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, Set.mem_empty_iff_false,
          iff_false, not_not]
        rw [← doubleIntegratorNDA_two]
        exact doubleIntegratorPosEmbed_mem_equilibriumSubspace 2 q
    rw [pushforwardMeasure_apply ι.continuous.measurable μ₀
      (Submodule.isClosed_of_finiteDimensional _).measurableSet.compl, hpre, measure_empty]

/-- `twoDiskInitialEquilibriumMeasure` is an equilibrium measure in
$\mathcal{P}_2^{\mathrm{eq}}(\mathbb{R}^4)$ for `doubleIntegrator2DA`. -/
theorem isEquilibriumMeasure_twoDiskInitial :
    IsEquilibriumMeasure doubleIntegrator2DA twoDiskInitialEquilibriumMeasure :=
  isEquilibriumMeasure_pushforward_posEmbed2 isP2Measure_twoDiskInitialMeasure

/-- `twoDiskTargetEquilibriumMeasure` is an equilibrium measure in
$\mathcal{P}_2^{\mathrm{eq}}(\mathbb{R}^4)$ for `doubleIntegrator2DA`. -/
theorem isEquilibriumMeasure_twoDiskTarget :
    IsEquilibriumMeasure doubleIntegrator2DA twoDiskTargetEquilibriumMeasure :=
  isEquilibriumMeasure_pushforward_posEmbed2 isP2Measure_twoDiskTargetMeasure

/-- Linear isomorphism $R : E_{\mathrm{di}} \xrightarrow{\sim} \mathbb{R}^2$ identifying the
zero-velocity equilibrium subspace of `doubleIntegrator2DA` with position space $\mathbb{R}^2$. -/
noncomputable def doubleIntegrator2DEquilibriumEquiv :
    equilibriumSubspace doubleIntegrator2DA ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := doubleIntegratorPosProj 2 x.1
  map_add' x y := map_add (doubleIntegratorPosProj 2) x.1 y.1
  map_smul' c x := map_smul (doubleIntegratorPosProj 2) c x.1
  invFun q := ⟨doubleIntegratorPosEmbed 2 q, by
    rw [← doubleIntegratorNDA_two]
    exact doubleIntegratorPosEmbed_mem_equilibriumSubspace 2 q⟩
  left_inv x := Subtype.ext (by
    apply doubleIntegratorPosEmbed_posProj_of_mem_equilibriumSubspace
    have hx := x.2
    rwa [doubleIntegratorNDA_two])
  right_inv q := doubleIntegratorPosProj_posEmbed 2 q

/-- End-to-end instantiation of Main Theorem 3.5 (`exists_unique_mongeOptimalMap_equilibrium`) on
the two-dimensional double integrator with `twoDiskInitialEquilibriumMeasure` and
`twoDiskTargetEquilibriumMeasure`: there exists a measurable Monge optimal transport map $T$ on
$\mathbb{R}^4$ for the minimum-energy control cost, unique almost everywhere. -/
theorem exists_unique_mongeOptimalMap_twoDisk_doubleIntegrator2D :
    ∃ T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      Measurable T ∧
      IsMongeOptimalMap
        (fun z ↦ optimalControlCost doubleIntegrator2DA doubleIntegrator2DB
          (fun p ↦ ‖p.2‖ ^ 2) z.1 z.2)
        twoDiskInitialEquilibriumMeasure twoDiskTargetEquilibriumMeasure T ∧
      ∀ S, IsMongeOptimalMap
        (fun z ↦ optimalControlCost doubleIntegrator2DA doubleIntegrator2DB
          (fun p ↦ ‖p.2‖ ^ 2) z.1 z.2)
        twoDiskInitialEquilibriumMeasure twoDiskTargetEquilibriumMeasure S →
        S =ᵐ[twoDiskInitialEquilibriumMeasure] T := by
  let R := doubleIntegrator2DEquilibriumEquiv
  let Φ_R : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ R ⟨projEquilibrium doubleIntegrator2DA x, projEquilibrium_mem doubleIntegrator2DA x⟩
  have hΦ_meas : Measurable Φ_R :=
    (R.toContinuousLinearEquiv.continuous.comp
      ((projEquilibrium doubleIntegrator2DA).continuous.subtype_mk
        (projEquilibrium_mem doubleIntegrator2DA))).measurable
  have hΦ_emb : ∀ q : EuclideanSpace ℝ (Fin 2), Φ_R (doubleIntegratorPosEmbed 2 q) = q := by
    intro q
    have hmem : doubleIntegratorPosEmbed 2 q ∈ equilibriumSubspace doubleIntegrator2DA := by
      rw [← doubleIntegratorNDA_two]
      exact doubleIntegratorPosEmbed_mem_equilibriumSubspace 2 q
    have hproj : (⟨projEquilibrium doubleIntegrator2DA (doubleIntegratorPosEmbed 2 q),
        projEquilibrium_mem doubleIntegrator2DA (doubleIntegratorPosEmbed 2 q)⟩ :
        equilibriumSubspace doubleIntegrator2DA) = ⟨doubleIntegratorPosEmbed 2 q, hmem⟩ :=
      Subtype.ext (projEquilibrium_eq_self_of_mem hmem)
    change R ⟨projEquilibrium doubleIntegrator2DA (doubleIntegratorPosEmbed 2 q),
      projEquilibrium_mem doubleIntegrator2DA (doubleIntegratorPosEmbed 2 q)⟩ = q
    rw [hproj]
    exact doubleIntegratorPosProj_posEmbed 2 q
  have hpush_id : ∀ μ₀ : Measure (EuclideanSpace ℝ (Fin 2)),
      pushforwardMeasure Φ_R (pushforwardMeasure (doubleIntegratorPosEmbed 2) μ₀) = μ₀ := by
    intro μ₀
    rw [pushforwardMeasure_def, pushforwardMeasure_def,
      Measure.map_map hΦ_meas (doubleIntegratorPosEmbed 2).continuous.measurable,
      show Φ_R ∘ (doubleIntegratorPosEmbed 2) = id from funext hΦ_emb, Measure.map_id]
  have hμ_proj : pushforwardMeasure Φ_R twoDiskInitialEquilibriumMeasure = twoDiskInitialMeasure :=
    hpush_id twoDiskInitialMeasure
  have hν_proj : pushforwardMeasure Φ_R twoDiskTargetEquilibriumMeasure = twoDiskTargetMeasure :=
    hpush_id twoDiskTargetMeasure
  exact exists_unique_mongeOptimalMap_equilibrium
    isControllable_doubleIntegrator2D
    satisfiesRunningCostAssumption_doubleIntegrator2D_minEnergy
    R
    isEquilibriumMeasure_twoDiskInitial
    isEquilibriumMeasure_twoDiskTarget
    (by rw [hμ_proj]; exact isCompact_support_twoDiskInitialMeasure.1)
    (by rw [hν_proj]; exact isCompact_support_twoDiskTargetMeasure.1)
    (by rw [hμ_proj]; exact twoDiskInitialMeasure_absolutelyContinuous_volume)

end Papers.arxiv_2312_10197
