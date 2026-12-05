module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoyong Gu and Junfeng Yang, "Tight Convergence Rate in Subgradient Norm of the Proximal Point
Algorithm", arXiv:2301.03175 (v1), https://arxiv.org/abs/2301.03175v1. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_03175/README.md.
-/

public import Papers.arxiv_2301_03175.ProximalPoint

import TauCeti.Data.EReal.Operations

/-!
# Tight Function-Value Convergence Rate of the Proximal Point Algorithm

This module formalizes the function-value convergence rate theory in Section 1 of Guoyong Gu and
Junfeng Yang, *Tight Convergence Rate in Subgradient Norm of the Proximal Point Algorithm*
(`arXiv:2301.03175v1`), building on `Papers.arxiv_2301_03175.ProximalPoint`: the tight
$O(1 / \sum_{i=1}^N \alpha_i)$ function-value bound $f(x_N) - f(x_*) \le
R^2 / (4 \sum_{i=1}^N \alpha_i)$ for general $B$-weighted PPA trajectories
(`Papers.arxiv_2301_03175.IsPPASeq.toReal_sub_toReal_le`), its `EuclideanSpace ℝ (Fin n)` and
extended-real forms, Güler's $R^2 / (2 \sum_{i=1}^N \alpha_i)$ bound, and the exact
one-dimensional attainment witness
(`Papers.arxiv_2301_03175.ppaIter_function_value_sub_eq_fin_one`).

All declarations live in `namespace Papers.arxiv_2301_03175` and all proofs use only standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2301_03175.IsPPASeq.toReal_sub_toReal_le`: tight function-value rate on
  `EuclideanSpace ℝ ι` for general `Papers.arxiv_2301_03175.IsPPASeq` trajectories.
* `Papers.arxiv_2301_03175.IsPPASeq.apply_le_add`: extended-real form on `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2301_03175.ppa_function_value_sub_le`,
  `Papers.arxiv_2301_03175.ppaIter_function_value_sub_le`,
  `Papers.arxiv_2301_03175.ppa_function_value_le_add`: tight $R^2 / (4 \sum_{i=1}^N \alpha_i)$
  function-value bounds on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2301_03175.ppa_function_value_sub_le_guler`,
  `Papers.arxiv_2301_03175.ppaIter_function_value_sub_le_guler`: Güler's
  $R^2 / (2 \sum_{i=1}^N \alpha_i)$ function-value bounds on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2301_03175.ppaIter_function_value_sub_eq_fin_one`: one-dimensional sharpness
  witness attaining equality in `Papers.arxiv_2301_03175.ppaIter_function_value_sub_le`.

## Source correspondence (`main.tex`, `arXiv:2301.03175v1`)

* Güler's bound (lines 162–166): `Papers.arxiv_2301_03175.ppa_function_value_sub_le_guler`,
  `Papers.arxiv_2301_03175.ppaIter_function_value_sub_le_guler`.
*  (lines 168–177): `Papers.arxiv_2301_03175.IsPPASeq.toReal_sub_toReal_le`,
  `Papers.arxiv_2301_03175.IsPPASeq.apply_le_add`,
  `Papers.arxiv_2301_03175.ppa_function_value_sub_le`,
  `Papers.arxiv_2301_03175.ppaIter_function_value_sub_le`,
  `Papers.arxiv_2301_03175.ppa_function_value_le_add`.
* One-dimensional tightness example (lines 178–184):
  `Papers.arxiv_2301_03175.ppaIter_function_value_sub_eq_fin_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_03175

open Set Topology Optimization.ProxMoreau
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

/-! ### Tight Function-Value Convergence Rate, Güler's Bound, and 1D Tightness -/

section FunctionValueConvergence

section GeneralIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma weightedNorm_add_sq_of_posSemidef {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B (u + v) ^ 2 =
      Matrix.weightedNorm B u ^ 2 + 2 * ⟪u, B.toEuclideanLin v⟫_ℝ +
        Matrix.weightedNorm B v ^ 2 := by
  have hsymm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  rw [Matrix.weightedNorm_sq_of_posSemidef hB, Matrix.weightedNorm_sq_of_posSemidef hB,
    Matrix.weightedNorm_sq_of_posSemidef hB, map_add, inner_add_left, inner_add_right,
    inner_add_right, Matrix.inner_toEuclideanLin_comm_of_isSymm hsymm v u]
  ring

private lemma weightedNorm_sub_sq_of_posSemidef {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B (u - v) ^ 2 =
      Matrix.weightedNorm B u ^ 2 - 2 * ⟪u, B.toEuclideanLin v⟫_ℝ +
        Matrix.weightedNorm B v ^ 2 := by
  have hsymm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  rw [Matrix.weightedNorm_sq_of_posSemidef hB, Matrix.weightedNorm_sq_of_posSemidef hB,
    Matrix.weightedNorm_sq_of_posSemidef hB, Matrix.inner_sub_toEuclideanLin_sub_of_isSymm hsymm]

private lemma toEuclideanLin_inv_toEuclideanLin_of_posDef {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (w : EuclideanSpace ℝ ι) :
    B.toEuclideanLin (B⁻¹.toEuclideanLin w) = w := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv B hdet]
  simp [Matrix.toEuclideanLin]

private lemma inv_toEuclideanLin_toEuclideanLin_of_posDef {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (w : EuclideanSpace ℝ ι) :
    B⁻¹.toEuclideanLin (B.toEuclideanLin w) = w := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul B hdet]
  simp [Matrix.toEuclideanLin]

private lemma weightedNorm_smul_inv_toEuclideanLin_sq {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (c : ℝ) (w : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B (c • B⁻¹.toEuclideanLin w) ^ 2 =
      c ^ 2 * Matrix.weightedNorm B⁻¹ w ^ 2 := by
  rw [Matrix.weightedNorm_smul, mul_pow, sq_abs,
    Matrix.weightedNorm_sq_of_posSemidef hB.posSemidef,
    toEuclideanLin_inv_toEuclideanLin_of_posDef hB, real_inner_comm,
    Matrix.weightedNorm_sq_of_posSemidef hB.inv.posSemidef]

/-- **Tight function-value convergence rate of the PPA** on `EuclideanSpace ℝ ι`: for positive
step sizes `α i > 0` (`i ≥ 1`), an optimal point `xStar`, and initial iterate bound
`Matrix.weightedNorm B (x 0 - xStar) ≤ R`, every `Papers.arxiv_2301_03175.IsPPASeq` sequence `x`
satisfies `(f (x N)).toReal - (f xStar).toReal ≤ R ^ 2 / (4 * ∑ i ∈ Finset.Icc 1 N, α i)` for
`N ≥ 1`. -/
theorem IsPPASeq.toReal_sub_toReal_le {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ ι}
    (hx : IsPPASeq B f α x) {xStar : EuclideanSpace ℝ ι} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : Matrix.weightedNorm B (x 0 - xStar) ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (f (x N)).toReal - (f xStar).toReal ≤ R ^ 2 / (4 * ∑ i ∈ Finset.Icc 1 N, α i) := by
  have hStar_top : f xStar ≠ ⊤ := apply_ne_top_of_isMinOn hf.isProper hxStar
  set S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.Icc 1 k, α i
  set g : ℕ → EuclideanSpace ℝ ι := fun k ↦ (α k)⁻¹ • B.toEuclideanLin (x (k - 1) - x k)
  set fDiff : ℕ → ℝ := fun k ↦ (f (x k)).toReal - (f xStar).toReal
  set Φ : ℕ → ℝ := fun k ↦
    Matrix.weightedNorm B (x k - xStar) ^ 2 + 2 * S k * fDiff k +
      S k ^ 2 * Matrix.weightedNorm B⁻¹ (g k) ^ 2
  have hg (k : ℕ) (hk : 1 ≤ k) :
      g k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (x k) :=
    ppa_subgradient_mem hB hf hα hx hk
  have hstep_vec (k : ℕ) (hk : 1 ≤ k) :
      x (k - 1) - x k = α k • B⁻¹.toEuclideanLin (g k) := by
    have hαk : α k ≠ 0 := (hα k hk).ne'
    dsimp only [g]
    rw [map_smul, smul_smul, mul_inv_cancel₀ hαk, one_smul,
      inv_toEuclideanLin_toEuclideanLin_of_posDef hB]
  have hfDiff_le_inner (k : ℕ) (hk : 1 ≤ k) : fDiff k ≤ ⟪x k - xStar, g k⟫_ℝ := by
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ ι)) (hg k hk) hStar_top
    rw [innerₗ_apply_apply, ← neg_sub (x k) xStar, inner_neg_left] at hsub
    dsimp only [fDiff]
    linarith
  have hnorm_prev_sq (k : ℕ) (hk : 1 ≤ k) :
      Matrix.weightedNorm B (x (k - 1) - xStar) ^ 2 =
        Matrix.weightedNorm B (x k - xStar) ^ 2 + 2 * α k * ⟪x k - xStar, g k⟫_ℝ +
          α k ^ 2 * Matrix.weightedNorm B⁻¹ (g k) ^ 2 := by
    have hsplit : x (k - 1) - xStar = (x k - xStar) + α k • B⁻¹.toEuclideanLin (g k) := by
      rw [← hstep_vec k hk]
      abel
    rw [hsplit, weightedNorm_add_sq_of_posSemidef hB.posSemidef, map_smul,
      toEuclideanLin_inv_toEuclideanLin_of_posDef hB, real_inner_smul_right,
      weightedNorm_smul_inv_toEuclideanLin_sq hB]
    ring
  have hS_pos (k : ℕ) (hk : 1 ≤ k) : 0 < S k := by
    refine Finset.sum_pos (fun i hi ↦ hα i (Finset.mem_Icc.mp hi).1) ?_
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have hΦ_one : Φ 1 ≤ Matrix.weightedNorm B (x 0 - xStar) ^ 2 := by
    have hS1 : S 1 = α 1 := by simp [S]
    have hα1 : 0 < α 1 := hα 1 le_rfl
    have h1 := hfDiff_le_inner 1 le_rfl
    have hn1 := hnorm_prev_sq 1 le_rfl
    simp only [Nat.sub_self] at hn1
    dsimp only [Φ]
    rw [hS1, hn1]
    nlinarith
  have hΦ_step (k : ℕ) (hk : 1 ≤ k) : Φ (k + 1) ≤ Φ k := by
    have hk1 : 1 ≤ k + 1 := Nat.le_succ_of_le hk
    have hαk1 : 0 < α (k + 1) := hα (k + 1) hk1
    have hSk : 0 < S k := hS_pos k hk
    have hS_succ : S (k + 1) = S k + α (k + 1) := by
      dsimp only [S]
      exact Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) α
    have hstar_k1 := hfDiff_le_inner (k + 1) hk1
    have hn_k1 := hnorm_prev_sq (k + 1) hk1
    simp only [Nat.add_sub_cancel] at hn_k1
    have hsub_k :
        fDiff (k + 1) + α (k + 1) * Matrix.weightedNorm B⁻¹ (g (k + 1)) ^ 2 ≤ fDiff k := by
      have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ ι)) (hg (k + 1) hk1) (apply_isPPASeq_ne_top hB hf hα hx hk)
      have hvec : x k - x (k + 1) = α (k + 1) • B⁻¹.toEuclideanLin (g (k + 1)) := by
        simpa only [Nat.add_sub_cancel] using hstep_vec (k + 1) hk1
      rw [innerₗ_apply_apply, hvec, real_inner_smul_left, real_inner_comm,
        ← Matrix.weightedNorm_sq_of_posSemidef hB.inv.posSemidef] at hle
      dsimp only [fDiff]
      linarith
    have hg_mono : Matrix.weightedNorm B⁻¹ (g (k + 1)) ^ 2 ≤
        Matrix.weightedNorm B⁻¹ (g k) ^ 2 := by
      have hmono := TauCeti.apply_le_apply_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ ι)) (hg (k + 1) hk1) (hg k hk)
      have hvec : x k - x (k + 1) = α (k + 1) • B⁻¹.toEuclideanLin (g (k + 1)) := by
        simpa only [Nat.add_sub_cancel] using hstep_vec (k + 1) hk1
      have hself : ⟪B⁻¹.toEuclideanLin (g (k + 1)), g (k + 1)⟫_ℝ =
          Matrix.weightedNorm B⁻¹ (g (k + 1)) ^ 2 := by
        rw [real_inner_comm, Matrix.weightedNorm_sq_of_posSemidef hB.inv.posSemidef]
      rw [innerₗ_apply_apply, innerₗ_apply_apply, hvec, real_inner_smul_left, real_inner_smul_left,
        hself] at hmono
      have hinner_le : Matrix.weightedNorm B⁻¹ (g (k + 1)) ^ 2 ≤
          ⟪g k, B⁻¹.toEuclideanLin (g (k + 1))⟫_ℝ := by
        rw [real_inner_comm]
        exact le_of_mul_le_mul_left hmono hαk1
      have hdiff_nonneg : 0 ≤ Matrix.weightedNorm B⁻¹ (g k - g (k + 1)) ^ 2 := sq_nonneg _
      rw [weightedNorm_sub_sq_of_posSemidef hB.inv.posSemidef] at hdiff_nonneg
      linarith
    dsimp only [Φ]
    rw [hS_succ, hn_k1]
    nlinarith
  have hΦN_1 : Φ N ≤ Φ 1 :=
    Nat.le_induction le_rfl (fun k hk ih ↦ (hΦ_step k hk).trans ih) N hN
  have hΦN : Φ N ≤ Matrix.weightedNorm B (x 0 - xStar) ^ 2 := hΦN_1.trans hΦ_one
  have hquad : 0 ≤ Matrix.weightedNorm B ((x N - xStar) - S N • B⁻¹.toEuclideanLin (g N)) ^ 2 :=
    sq_nonneg _
  rw [weightedNorm_sub_sq_of_posSemidef hB.posSemidef, map_smul,
    toEuclideanLin_inv_toEuclideanLin_of_posDef hB, real_inner_smul_right,
    weightedNorm_smul_inv_toEuclideanLin_sq hB] at hquad
  have hSN : 0 < S N := hS_pos N hN
  have hfN := hfDiff_le_inner N hN
  have h4 : 4 * S N * fDiff N ≤ Φ N := by
    dsimp only [Φ]
    nlinarith
  have hR_sq : Matrix.weightedNorm B (x 0 - xStar) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (Matrix.weightedNorm_nonneg B (x 0 - xStar)) hx₀ 2
  rw [le_div_iff₀ (by positivity)]
  have htotal : 4 * S N * fDiff N ≤ R ^ 2 := h4.trans (hΦN.trans hR_sq)
  linarith

/-- Extended-real form of `Papers.arxiv_2301_03175.IsPPASeq.toReal_sub_toReal_le` on
`EuclideanSpace ℝ ι`. -/
theorem IsPPASeq.apply_le_add {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ ι}
    (hx : IsPPASeq B f α x) {xStar : EuclideanSpace ℝ ι} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : Matrix.weightedNorm B (x 0 - xStar) ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    f (x N) ≤ f xStar + ((R ^ 2 / (4 * ∑ i ∈ Finset.Icc 1 N, α i) : ℝ) : EReal) := by
  have hN_bot := apply_isPPASeq_ne_bot hB hf hα hx hN
  have hN_top := apply_isPPASeq_ne_top hB hf hα hx hN
  have hStar_top := apply_ne_top_of_isMinOn hf.isProper hxStar
  have hStar_bot := hf.ne_bot xStar
  have hreal := hx.toReal_sub_toReal_le hB hf hα hxStar hx₀ hN
  rw [← EReal.coe_toReal hN_top hN_bot, ← EReal.coe_toReal hStar_top hStar_bot, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith

end GeneralIndex

section EuclideanFin

/-- **Tight function-value convergence rate of the proximal point algorithm** on
$\mathbb{R}^n = \text{`EuclideanSpace ℝ (Fin n)`}$: for any positive-definite metric matrix `B`,
closed proper convex objective `f`, positive step sizes `α i > 0` (`i ≥ 1`), PPA trajectory
`x` (`Papers.arxiv_2301_03175.IsPPASeq`), optimal solution `xStar`, and initial bound
`Matrix.weightedNorm B (x 0 - xStar) ≤ R`, step `N ≥ 1` satisfies
`(f (x N)).toReal - (f xStar).toReal ≤ R ^ 2 / (4 * ∑ i ∈ Finset.Icc 1 N, α i)`. -/
theorem ppa_function_value_sub_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : IsPPASeq B f α x) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : Matrix.weightedNorm B (x 0 - xStar) ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (f (x N)).toReal - (f xStar).toReal ≤ R ^ 2 / (4 * ∑ i ∈ Finset.Icc 1 N, α i) :=
  hx.toReal_sub_toReal_le hB hf hα hxStar hx₀ hN

/-- Direct `Papers.arxiv_2301_03175.ppaIter` corollary of
`Papers.arxiv_2301_03175.ppa_function_value_sub_le` on `EuclideanSpace ℝ (Fin n)`. -/
theorem ppaIter_function_value_sub_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsMinOn f univ xStar) {R : ℝ} (hx₀ : Matrix.weightedNorm B (x₀ - xStar) ≤ R)
    {N : ℕ} (hN : 1 ≤ N) :
    (f (ppaIter B f α x₀ N)).toReal - (f xStar).toReal ≤
      R ^ 2 / (4 * ∑ i ∈ Finset.Icc 1 N, α i) :=
  ppa_function_value_sub_le hB hf hα (isPPASeq_ppaIter hB hf hα x₀) hxStar
    (by simpa only [ppaIter_zero] using hx₀) hN

/-- Extended-real inequality form of `Papers.arxiv_2301_03175.ppa_function_value_sub_le` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem ppa_function_value_le_add {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : IsPPASeq B f α x) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : Matrix.weightedNorm B (x 0 - xStar) ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    f (x N) ≤ f xStar + ((R ^ 2 / (4 * ∑ i ∈ Finset.Icc 1 N, α i) : ℝ) : EReal) :=
  hx.apply_le_add hB hf hα hxStar hx₀ hN

/-- **Güler's function-value convergence bound** for the PPA (`Papers.arxiv_2301_03175.IsPPASeq`)
on `EuclideanSpace ℝ (Fin n)`:
`(f (x N)).toReal - (f xStar).toReal ≤ R ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, α i)` for `N ≥ 1`. -/
theorem ppa_function_value_sub_le_guler {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : IsPPASeq B f α x) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f univ xStar)
    {R : ℝ} (hx₀ : Matrix.weightedNorm B (x 0 - xStar) ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (f (x N)).toReal - (f xStar).toReal ≤ R ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, α i) := by
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 N, α i :=
    Finset.sum_pos (fun i hi ↦ hα i (Finset.mem_Icc.mp hi).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  refine (ppa_function_value_sub_le hB hf hα hx hxStar hx₀ hN).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by linarith)

/-- Direct `Papers.arxiv_2301_03175.ppaIter` form of Güler's bound
`Papers.arxiv_2301_03175.ppa_function_value_sub_le_guler`. -/
theorem ppaIter_function_value_sub_le_guler {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsMinOn f univ xStar) {R : ℝ} (hx₀ : Matrix.weightedNorm B (x₀ - xStar) ≤ R)
    {N : ℕ} (hN : 1 ≤ N) :
    (f (ppaIter B f α x₀ N)).toReal - (f xStar).toReal ≤
      R ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 N, α i) :=
  ppa_function_value_sub_le_guler hB hf hα (isPPASeq_ppaIter hB hf hα x₀) hxStar
    (by simpa only [ppaIter_zero] using hx₀) hN

/-- **One-dimensional tightness of the $R^2 / (4 \sum_{i=1}^N \alpha_i)$ PPA bound.** On
`EuclideanSpace ℝ (Fin 1)` with metric `B = Matrix.diagonal (fun _ ↦ b)` (`b > 0`), radius `R ≥ 0`,
step count `N ≥ 1`, positive step sizes `α`, objective
`f x = ((R * Matrix.weightedNorm B x / (2 * ∑ i ∈ Finset.Icc 1 N, α i) : ℝ) : EReal)`, optimal
point `0`, and starting point `x₀ = WithLp.toLp 2 (fun _ ↦ -R / √b)`, all hypotheses of
`Papers.arxiv_2301_03175.ppa_function_value_sub_le` hold with equality
`(f (ppaIter B f α x₀ N)).toReal - (f 0).toReal = R ^ 2 / (4 * ∑ i ∈ Finset.Icc 1 N, α i)` for
`Papers.arxiv_2301_03175.ppaIter`. -/
theorem ppaIter_function_value_sub_eq_fin_one {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {N : ℕ} (hN : 1 ≤ N) :
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ b)
    let SN : ℝ := ∑ i ∈ Finset.Icc 1 N, α i
    let f : EuclideanSpace ℝ (Fin 1) → EReal :=
      fun x ↦ ((R * Matrix.weightedNorm B x / (2 * SN) : ℝ) : EReal)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -R / √b)
    B.PosDef ∧ IsClosedProperConvex f ∧ IsMinOn f univ 0 ∧
      Matrix.weightedNorm B (x₀ - 0) = R ∧
      (f (ppaIter B f α x₀ N)).toReal - (f 0).toReal = R ^ 2 / (4 * SN) := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ b)
  let SN : ℝ := ∑ i ∈ Finset.Icc 1 N, α i
  let c : ℝ := √b * R / (2 * SN)
  let f : EuclideanSpace ℝ (Fin 1) → EReal :=
    fun x ↦ ((R * Matrix.weightedNorm B x / (2 * SN) : ℝ) : EReal)
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -R / √b)
  change B.PosDef ∧ IsClosedProperConvex f ∧ IsMinOn f univ 0 ∧
    Matrix.weightedNorm B (x₀ - 0) = R ∧
    (f (ppaIter B f α x₀ N)).toReal - (f 0).toReal = R ^ 2 / (4 * SN)
  have hB : B.PosDef := Matrix.PosDef.diagonal fun _ ↦ hb
  have hsqrt_pos : 0 < √b := Real.sqrt_pos.mpr hb
  have hSN_pos : 0 < SN :=
    Finset.sum_pos (fun i hi ↦ hα i (Finset.mem_Icc.mp hi).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hc_nonneg : 0 ≤ c := by positivity
  have hwn (x : EuclideanSpace ℝ (Fin 1)) : Matrix.weightedNorm B x = √b * |x 0| := by
    rw [Matrix.weightedNorm_def]
    have hinner : ⟪x, B.toEuclideanLin x⟫_ℝ = b * (x 0) ^ 2 := by
      simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sq]
      ring
    rw [hinner, Real.sqrt_mul hb.le, Real.sqrt_sq_eq_abs]
  have hf_eq (x : EuclideanSpace ℝ (Fin 1)) : f x = ((c * |x 0| : ℝ) : EReal) := by
    dsimp only [f, c]
    rw [hwn]
    congr 1
    ring
  have hf_cpc : IsClosedProperConvex f := by
    have hfun : f = fun x : EuclideanSpace ℝ (Fin 1) ↦ ((c * |x 0| : ℝ) : EReal) :=
      funext hf_eq
    rw [hfun]
    refine isClosedProperConvex_iff.mpr ⟨TauCeti.isProper_coe _, ?_, ?_⟩
    · intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a₁ a₂ ha₁ ha₂ ha₁₂
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      have habs : |(a₁ • x₁ + a₂ • x₂) 0| ≤ a₁ * |x₁ 0| + a₂ * |x₂ 0| := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |a₁ * x₁ 0 + a₂ * x₂ 0|
            ≤ |a₁ * x₁ 0| + |a₂ * x₂ 0| := abs_add_le _ _
          _ = a₁ * |x₁ 0| + a₂ * |x₂ 0| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]
      nlinarith
    · exact (continuous_coe_real_ereal.comp (continuous_const.mul
        (continuous_abs.comp (EuclideanSpace.proj 0).continuous))).lowerSemicontinuous
  have hmin0 : IsMinOn f univ 0 := by
    rw [isMinOn_univ_iff]
    intro x
    rw [hf_eq, hf_eq, EReal.coe_le_coe_iff]
    simp only [PiLp.zero_apply, abs_zero, mul_zero]
    exact mul_nonneg hc_nonneg (abs_nonneg _)
  have hx₀_norm : Matrix.weightedNorm B (x₀ - 0) = R := by
    rw [sub_zero, hwn]
    have hval : x₀ 0 = -R / √b := rfl
    rw [hval, neg_div, abs_neg, abs_div, abs_of_nonneg hR, abs_of_pos hsqrt_pos,
      mul_div_cancel₀ _ hsqrt_pos.ne']
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
    WithLp.toLp 2 (fun _ ↦ -(R / √b) * (1 - (∑ i ∈ Finset.Icc 1 k, α i) / (2 * SN)))
  have hy_iter : ∀ k ≤ N, ppaIter B f α x₀ k = y k := by
    intro k hk
    induction k with
    | zero =>
      rw [ppaIter_zero]
      ext i
      fin_cases i
      change -R / √b = -(R / √b) * (1 - (∑ j ∈ Finset.Icc 1 0, α j) / (2 * SN))
      simp [neg_div]
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      rw [ppaIter_succ, ih hk_le]
      symm
      rw [eq_scaledWeightedProx_iff_mem_subdifferential hB hf_cpc
        (hα (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))]
      have hSk_le : ∑ i ∈ Finset.Icc 1 (k + 1), α i ≤ SN := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk) ?_
        intro i hi _
        exact (hα i (Finset.mem_Icc.mp hi).1).le
      have hyk1_nonpos : y (k + 1) 0 ≤ 0 := by
        change -(R / √b) * (1 - (∑ i ∈ Finset.Icc 1 (k + 1), α i) / (2 * SN)) ≤ 0
        have hfrac : (∑ i ∈ Finset.Icc 1 (k + 1), α i) / (2 * SN) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have h1 : 0 ≤ 1 - (∑ i ∈ Finset.Icc 1 (k + 1), α i) / (2 * SN) := sub_nonneg.mpr hfrac
        have h2 : -(R / √b) ≤ 0 := neg_nonpos.mpr (div_nonneg hR hsqrt_pos.le)
        exact mul_nonpos_of_nonpos_of_nonneg h2 h1
      have hfun : f = fun x : EuclideanSpace ℝ (Fin 1) ↦ ((c * |x 0| : ℝ) : EReal) :=
        funext hf_eq
      rw [hfun, TauCeti.mem_subdifferential_coe_iff]
      intro z
      have hbmul : (α (k + 1))⁻¹ * ((B *ᵥ (y k).ofLp) 0 - (B *ᵥ (y (k + 1)).ofLp) 0) = -c := by
        have hS_succ : ∑ i ∈ Finset.Icc 1 (k + 1), α i =
            (∑ i ∈ Finset.Icc 1 k, α i) + α (k + 1) :=
          Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) α
        have hα_ne : α (k + 1) ≠ 0 :=
          (hα (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).ne'
        simp only [B, y, c, Matrix.mulVec_diagonal]
        rw [hS_succ]
        have hsqrt_ne : √b ≠ 0 := hsqrt_pos.ne'
        have hSN_ne : SN ≠ 0 := hSN_pos.ne'
        field_simp
        rw [Real.sq_sqrt hb.le]
        ring
      have hpair : (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (z - y (k + 1)) ((α (k + 1))⁻¹ • B.toEuclideanLin (y k - y (k + 1))) =
          (z 0 - y (k + 1) 0) * (-c) := by
        rw [innerₗ_apply_apply]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.smul_apply, smul_eq_mul,
          star_trivial, Fin.sum_univ_one, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
        rw [hbmul]
        ring
      rw [hpair, abs_of_nonpos hyk1_nonpos]
      have habs : -z 0 ≤ |z 0| := neg_le_abs (z 0)
      nlinarith
  refine ⟨hB, hf_cpc, hmin0, hx₀_norm, ?_⟩
  rw [hy_iter N le_rfl, hf_eq, hf_eq, EReal.toReal_coe, EReal.toReal_coe]
  simp only [PiLp.zero_apply, abs_zero, mul_zero, sub_zero]
  have hyN0 : y N 0 = -R / (2 * √b) := by
    change -(R / √b) * (1 - SN / (2 * SN)) = -R / (2 * √b)
    have hSN_ne : SN ≠ 0 := hSN_pos.ne'
    have hsqrt_ne : √b ≠ 0 := hsqrt_pos.ne'
    field_simp
    ring
  rw [hyN0, neg_div, abs_neg, abs_div, abs_of_nonneg hR, abs_of_pos (by positivity : 0 < 2 * √b)]
  dsimp only [c]
  have hSN_ne : SN ≠ 0 := hSN_pos.ne'
  have hsqrt_ne : √b ≠ 0 := hsqrt_pos.ne'
  field_simp
  ring

end EuclideanFin

end FunctionValueConvergence

end Papers.arxiv_2301_03175

end

end
