module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2312_10577.UniformOffDiagNonneg
public import Papers.arxiv_2312_10577.UniformAdjPositivity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2312_10577.UniformAnalyticBounds

/-!
# General-M Uniform-Grid Positive Definiteness and Threshold Analysis (Remark 3)

Formalizes Remark 3 (`Fast_BCFD.Revision.tex`, Section 2) on
uniform spatial meshes $G = \text{NonuniformGrid.uniform}\ a\ b\ hab\ M\ hM$ with constant
diffusivities $K^L \equiv 1, K^R \equiv 1$ for **all** $M \ge 2$, **all** $1 < \alpha < 2$, and
**all** $\gamma \in [0, 1]$ under $\tau \max(\gamma, 1 - \gamma) < 4 h^\alpha$:
* quadratic-form positivity
  $\bm{v}^\top \bigl(\bm{I}_M - \frac{\tau}{2}\bm{A}^n\bigr) \bm{v} > 0$ for all nonzero
  $\bm{v} \in \mathbb{R}^M$,
* positive definiteness (`Matrix.PosDef`) of the symmetric part
  $\frac{1}{2}(\bm{M}_{\mathrm{sys}} + \bm{M}_{\mathrm{sys}}^\top)$,
* invertibility (`IsUnit`) and unique solvability of the general-$M$ CN-BCFD linear system, and
* exact identification of Remark 3's threshold $\alpha^* \approx 1.354364\dots \in (1.35, 1.36)$
  as the unique root in $(1, 2)$ where the $(0, 0)$ diagonal entry $B^L_{0,0}$ vanishes and
  switches sign (explaining why $\alpha \ge \alpha^*$ is exact for $\mathrm{diag}(\bm{A}^n)
  \le 0$, whereas $\bm{I}_M - \frac{\tau}{2}\bm{A}^n \succ 0$ holds unconditionally on all of
  $\alpha \in (1, 2)$).

## Main declarations

* `Papers.arxiv_2312_10577.uniformCoeffMatrix`,
  `Papers.arxiv_2312_10577.uniformCoeffMatrix_def`,
  `Papers.arxiv_2312_10577.uniformCoeffMatrix_two_eq`: general-$M$ Remark 3 system matrix
  $\bm{I}_M - \frac{\tau}{2} \bm{A}^n$ on uniform grids with $K^L \equiv K^R \equiv 1$, and
  specialization at $M = 2$ to `uniformTwoCellCoeffMatrix`.
* `Papers.arxiv_2312_10577.uniformCoeffMatrix_pos_quad`,
  `Papers.arxiv_2312_10577.uniformCoeffMatrix_symmPart_posDef`,
  `Papers.arxiv_2312_10577.uniformCoeffMatrix_isUnit`: quadratic-form positivity, symmetric-part
  positive definiteness, and invertibility for all $M \ge 2$, $1 < \alpha < 2$, and
  $\gamma \in [0, 1]$ under $\tau \max(\gamma, 1 - \gamma) < 4 h^\alpha$.
* `Papers.arxiv_2312_10577.remark3Diag00Zero`,
  `Papers.arxiv_2312_10577.remark3Diag00Zero_def`,
  `Papers.arxiv_2312_10577.exists_alphaStar_diagThreshold`: exact threshold
  $\alpha^* \in (1.35, 1.36)$ governing nonpositivity of diagonal entries of $\bm{B}^L$ and
  $\bm{A}^n$.

## Source correspondence

* `Fast_BCFD.Revision.tex`:
  - Section 2, Remark 3: `uniformCoeffMatrix`, `uniformCoeffMatrix_pos_quad`,
    `uniformCoeffMatrix_symmPart_posDef`, `uniformCoeffMatrix_isUnit`, `remark3Diag00Zero`,
    `exists_alphaStar_diagThreshold`.

## Formalization Notes

* Uses the corrected uniform-grid factorization and reflection symmetry from
  `Papers/arxiv_2312_10577/UniformToeplitz.lean` (accounting for the missing minus sign in
  Remark 2 `\eqref{coeff-b}`). In Remark 3, the stated condition $\alpha \ge \alpha^* \approx
  1.3543$ characterizes nonpositivity of the diagonal entries of $\bm{A}^n$ for general
  $\gamma \in [0, 1]$, whereas positive definiteness of $\bm{I}_M - \frac{\tau}{2}\bm{A}^n$
  under $\tau \max(\gamma, 1 - \gamma) < 4 h^\alpha$ holds across the entire range $1 < \alpha < 2$.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2312_10577

/-- General-$M$ Remark 3 uniform-grid system coefficient matrix
$\bm{I}_M - \frac{\tau}{2} \bm{A}^n$ for constant diffusivities $K^L \equiv 1, K^R \equiv 1$. -/
def uniformCoeffMatrix (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (τ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  (1 : Matrix (Fin M) (Fin M) ℝ) -
    (τ / 2) • directStiffnessMatrix (remark3Model a b hab hα1 hα2 hγ0 hγ1)
      (NonuniformGrid.uniform a b hab M hM) 0

/-- Definitional unfolding of `uniformCoeffMatrix`. -/
lemma uniformCoeffMatrix_def (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (τ : ℝ) :
    uniformCoeffMatrix a b hab hM hα1 hα2 hγ0 hγ1 τ =
      (1 : Matrix (Fin M) (Fin M) ℝ) -
        (τ / 2) • directStiffnessMatrix (remark3Model a b hab hα1 hα2 hγ0 hγ1)
          (NonuniformGrid.uniform a b hab M hM) 0 := by
  unfold uniformCoeffMatrix
  rfl

/-- At `M = 2`, `uniformCoeffMatrix` agrees with `uniformTwoCellCoeffMatrix`. -/
lemma uniformCoeffMatrix_two_eq (a b : ℝ) (hab : a < b) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (τ : ℝ) :
    uniformCoeffMatrix a b hab le_rfl hα1 hα2 hγ0 hγ1 τ =
      uniformTwoCellCoeffMatrix a b hab hα1 hα2 hγ0 hγ1 τ := by
  rw [uniformCoeffMatrix_def, uniformTwoCellCoeffMatrix_def]

private lemma uniformBL_quad_le (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v : Fin M → ℝ) :
    dotProduct v (uniformBL a b hab hM hα1 hα2 hγ0 hγ1 *ᵥ v) ≤
      (1 / 2 : ℝ) * ((b - a) / (M : ℝ)) ^ (-α) * v ⟨0, by omega⟩ ^ 2 := by
  let BL := uniformBL a b hab hM hα1 hα2 hγ0 hγ1
  let h := (b - a) / (M : ℝ)
  let S : Fin M → Fin M → ℝ := fun i j ↦ (BL i j + BL j i) / 2
  rw [dotProduct_eq_graphLaplacian BL v]
  have hS_nn : ∀ i j : Fin M, i.1 < j.1 → 0 ≤ S i j := fun i j hij ↦ by
    dsimp [S, BL]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hij) with hfar | hadj
    · rw [uniformBL_upper_eq_zero a b hab hM hα1 hα2 hγ0 hγ1 hfar, zero_add]
      exact div_nonneg (uniformBL_lower_nonneg a b hab hM hα1 hα2 hγ0 hγ1 hfar) (by norm_num)
    · have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hadj.symm
      rw [hj_eq]
      exact div_nonneg
        (uniformBL_adj_sum_pos a b hab hM hα1 hα2 hγ0 hγ1 (by omega)).le (by norm_num)
  have hlap_nn : 0 ≤ ∑ i : Fin M, ∑ j : Fin M,
      if i.1 < j.1 then S i j * (v i - v j) ^ 2 else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hij
    · exact mul_nonneg (hS_nn i j hij) (sq_nonneg _)
    · exact le_rfl
  have hrow_ub : ∑ i : Fin M, (∑ j : Fin M, S i j) * v i ^ 2 ≤
      (1 / 2 : ℝ) * h ^ (-α) * v ⟨0, by omega⟩ ^ 2 := by
    calc ∑ i : Fin M, (∑ j : Fin M, S i j) * v i ^ 2
        ≤ ∑ i : Fin M, (if i.1 = 0 then (1 / 2 : ℝ) * h ^ (-α) else 0) * v i ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (uniformSL_rowSum_le a b hab hM hα1 hα2 hγ0 hγ1 i) (sq_nonneg _)
      _ = (1 / 2 : ℝ) * h ^ (-α) * v ⟨0, by omega⟩ ^ 2 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro i _ hi0
            have : i.1 ≠ 0 := fun h0 ↦ hi0 (Fin.ext h0)
            simp [this]
          · intro hni; exact absurd (Finset.mem_univ _) hni
  linarith

private lemma uniformBR_quad_le (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v : Fin M → ℝ) :
    dotProduct v (uniformBR a b hab hM hα1 hα2 hγ0 hγ1 *ᵥ v) ≤
      (1 / 2 : ℝ) * ((b - a) / (M : ℝ)) ^ (-α) * v ⟨M - 1, by omega⟩ ^ 2 := by
  let w : Fin M → ℝ := fun i ↦ v i.rev
  have hdot_eq : dotProduct v (uniformBR a b hab hM hα1 hα2 hγ0 hγ1 *ᵥ v) =
      dotProduct w (uniformBL a b hab hM hα1 hα2 hγ0 hγ1 *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Equiv.sum_comp (Equiv.mk Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum,
      ← Equiv.sum_comp (Equiv.mk Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change v i.rev * (uniformBR a b hab hM hα1 hα2 hγ0 hγ1 i.rev j.rev * v j.rev) =
      w i * (uniformBL a b hab hM hα1 hα2 hγ0 hγ1 i j * w j)
    rw [uniformBR_eq_rev_BL, Fin.rev_rev, Fin.rev_rev]
  have hw0 : w ⟨0, by omega⟩ = v ⟨M - 1, by omega⟩ := rfl
  rw [hdot_eq, ← hw0]
  exact uniformBL_quad_le a b hab hM hα1 hα2 hγ0 hγ1 w

/-- General-$M$ Remark 3 quadratic-form positivity on a uniform grid with constant diffusivities
$K^L \equiv 1, K^R \equiv 1$ for **all** $M \ge 2$, **all** $1 < \alpha < 2$, and **all**
$\gamma \in [0, 1]$ under $\tau \max(\gamma, 1 - \gamma) < 4 h^\alpha$: for every nonzero
$\bm{v} \in \mathbb{R}^M$,
$\bm{v}^\top \bigl(\bm{I}_M - \frac{\tau}{2}\bm{A}^n\bigr) \bm{v} > 0$. -/
theorem uniformCoeffMatrix_pos_quad (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ τ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 ≤ τ)
    (hcfl : τ * max γ (1 - γ) < 4 * ((b - a) / (M : ℝ)) ^ α) :
    ∀ v : Fin M → ℝ, v ≠ 0 →
      0 < dotProduct v (uniformCoeffMatrix a b hab hM hα1 hα2 hγ0 hγ1 τ *ᵥ v) := by
  intro v hv
  set Msys := uniformCoeffMatrix a b hab hM hα1 hα2 hγ0 hγ1 τ
  set h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hhα_pos : 0 < h ^ α := Real.rpow_pos_of_pos hh_pos α
  have hv_sq : 0 < dotProduct v v := by
    by_contra hle
    push Not at hle
    have hsum_nn : 0 ≤ ∑ i : Fin M, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum0 : ∑ i : Fin M, v i ^ 2 = 0 := by
      have : dotProduct v v = ∑ i : Fin M, v i ^ 2 := by
        simp [dotProduct, sq]
      linarith
    have hi0 : ∀ i : Fin M, v i = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).mp
        hsum0 i (Finset.mem_univ i))
    exact hv (funext hi0)
  have hstiff : dotProduct v
      (directStiffnessMatrix (remark3Model a b hab hα1 hα2 hγ0 hγ1)
        (NonuniformGrid.uniform a b hab M hM) 0 *ᵥ v) =
      γ * dotProduct v (uniformBL a b hab hM hα1 hα2 hγ0 hγ1 *ᵥ v) +
        (1 - γ) * dotProduct v (uniformBR a b hab hM hα1 hα2 hγ0 hγ1 *ᵥ v) := by
    rw [uniformStiffness_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hBL := uniformBL_quad_le a b hab hM hα1 hα2 hγ0 hγ1 v
  have hBR := uniformBR_quad_le a b hab hM hα1 hα2 hγ0 hγ1 v
  have hends : v ⟨0, by omega⟩ ^ 2 + v ⟨M - 1, by omega⟩ ^ 2 ≤ dotProduct v v := by
    have hne : (⟨0, by omega⟩ : Fin M) ≠ ⟨M - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hsub : {⟨0, by omega⟩, ⟨M - 1, by omega⟩} ⊆ (Finset.univ : Finset (Fin M)) :=
      Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ sq_nonneg (v i)
    rw [Finset.sum_pair hne] at hsum
    simpa [dotProduct, sq] using hsum
  have hA_ub : dotProduct v
      (directStiffnessMatrix (remark3Model a b hab hα1 hα2 hγ0 hγ1)
        (NonuniformGrid.uniform a b hab M hM) 0 *ᵥ v) ≤
      (1 / 2 : ℝ) * max γ (1 - γ) * h ^ (-α) * dotProduct v v := by
    rw [hstiff]
    have h1 := mul_le_mul_of_nonneg_left hBL hγ0
    have h2 := mul_le_mul_of_nonneg_left hBR (sub_nonneg.mpr hγ1)
    have hmax1 : γ ≤ max γ (1 - γ) := le_max_left _ _
    have hmax2 : 1 - γ ≤ max γ (1 - γ) := le_max_right _ _
    have hc_nn : 0 ≤ (1 / 2 : ℝ) * h ^ (-α) := by positivity
    calc γ * dotProduct v (uniformBL a b hab hM hα1 hα2 hγ0 hγ1 *ᵥ v) +
          (1 - γ) * dotProduct v (uniformBR a b hab hM hα1 hα2 hγ0 hγ1 *ᵥ v)
        ≤ γ * ((1 / 2 : ℝ) * h ^ (-α) * v ⟨0, by omega⟩ ^ 2) +
          (1 - γ) * ((1 / 2 : ℝ) * h ^ (-α) * v ⟨M - 1, by omega⟩ ^ 2) := add_le_add h1 h2
      _ ≤ max γ (1 - γ) * ((1 / 2 : ℝ) * h ^ (-α) * v ⟨0, by omega⟩ ^ 2) +
          max γ (1 - γ) * ((1 / 2 : ℝ) * h ^ (-α) * v ⟨M - 1, by omega⟩ ^ 2) := by
            gcongr
      _ = (1 / 2 : ℝ) * max γ (1 - γ) * h ^ (-α) *
          (v ⟨0, by omega⟩ ^ 2 + v ⟨M - 1, by omega⟩ ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * max γ (1 - γ) * h ^ (-α) * dotProduct v v :=
          mul_le_mul_of_nonneg_left hends (by positivity)
  have hcfl' : τ * max γ (1 - γ) * h ^ (-α) < 4 := by
    rw [Real.rpow_neg hh_pos.le, mul_inv_lt_iff₀ hhα_pos]
    exact hcfl
  have hfrac_lt : τ * max γ (1 - γ) * h ^ (-α) / 4 < 1 :=
    (div_lt_one (by norm_num : (0 : ℝ) < 4)).mpr hcfl'
  have htau_ub : (τ / 2) * dotProduct v
      (directStiffnessMatrix (remark3Model a b hab hα1 hα2 hγ0 hγ1)
        (NonuniformGrid.uniform a b hab M hM) 0 *ᵥ v) < dotProduct v v := by
    calc (τ / 2) * dotProduct v
          (directStiffnessMatrix (remark3Model a b hab hα1 hα2 hγ0 hγ1)
            (NonuniformGrid.uniform a b hab M hM) 0 *ᵥ v)
        ≤ (τ / 2) * ((1 / 2 : ℝ) * max γ (1 - γ) * h ^ (-α) * dotProduct v v) :=
          mul_le_mul_of_nonneg_left hA_ub (by linarith)
      _ = (τ * max γ (1 - γ) * h ^ (-α) / 4) * dotProduct v v := by ring
      _ < 1 * dotProduct v v := mul_lt_mul_of_pos_right hfrac_lt hv_sq
      _ = dotProduct v v := one_mul _
  have hquad_M : dotProduct v (Msys *ᵥ v) = dotProduct v v - (τ / 2) * dotProduct v
      (directStiffnessMatrix (remark3Model a b hab hα1 hα2 hγ0 hγ1)
        (NonuniformGrid.uniform a b hab M hM) 0 *ᵥ v) := by
    dsimp [Msys]
    rw [uniformCoeffMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hquad_M]
  exact sub_pos.mpr htau_ub

/-- General-$M$ Remark 3 symmetric-part positive definiteness (`Matrix.PosDef`) on a uniform grid
with constant diffusivities $K^L \equiv 1, K^R \equiv 1$ for **all** $M \ge 2$, **all**
$1 < \alpha < 2$, and **all** $\gamma \in [0, 1]$ under
$\tau \max(\gamma, 1 - \gamma) < 4 h^\alpha$: the symmetric part
$\frac{1}{2}(\bm{M}_{\mathrm{sys}} + \bm{M}_{\mathrm{sys}}^\top)$ is positive definite
(`Matrix.PosDef`). -/
theorem uniformCoeffMatrix_symmPart_posDef (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M)
    {α γ τ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 ≤ τ)
    (hcfl : τ * max γ (1 - γ) < 4 * ((b - a) / (M : ℝ)) ^ α) :
    let Msys := uniformCoeffMatrix a b hab hM hα1 hα2 hγ0 hγ1 τ
    ((1 / 2 : ℝ) • (Msys + Msysᵀ)).PosDef := by
  intro Msys
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose]
    ring
  · intro v hv
    have hquad : 0 < dotProduct v (Msys *ᵥ v) :=
      uniformCoeffMatrix_pos_quad a b hab hM hα1 hα2 hγ0 hγ1 hτ hcfl v hv
    have hT : dotProduct v (Msysᵀ *ᵥ v) = dotProduct v (Msys *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hdot_symm : dotProduct (star v) (((1 / 2 : ℝ) • (Msys + Msysᵀ)) *ᵥ v) =
        dotProduct v (Msys *ᵥ v) := by
      rw [star_trivial, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        hT, smul_eq_mul]
      ring
    rw [hdot_symm]
    exact hquad

/-- General-$M$ Remark 3 unique solvability on a uniform grid with constant diffusivities
$K^L \equiv 1, K^R \equiv 1$ for **all** $M \ge 2$, **all** $1 < \alpha < 2$, and **all**
$\gamma \in [0, 1]$ under $\tau \max(\gamma, 1 - \gamma) < 4 h^\alpha$:
$\bm{I}_M - \frac{\tau}{2}\bm{A}^n$ is invertible (`IsUnit`). -/
theorem uniformCoeffMatrix_isUnit (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ τ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 ≤ τ)
    (hcfl : τ * max γ (1 - γ) < 4 * ((b - a) / (M : ℝ)) ^ α) :
    IsUnit (uniformCoeffMatrix a b hab hM hα1 hα2 hγ0 hγ1 τ) := by
  let Msys := uniformCoeffMatrix a b hab hM hα1 hα2 hγ0 hγ1 τ
  have hinj : LinearMap.ker (Matrix.toLin' Msys) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have hzero : dotProduct v (Msys *ᵥ v) = 0 := by
      have hmul : Msys *ᵥ v = 0 := by simpa [Matrix.toLin'_apply] using hv
      rw [hmul, dotProduct_zero]
    have hpos : 0 < dotProduct v (Msys *ᵥ v) :=
      uniformCoeffMatrix_pos_quad a b hab hM hα1 hα2 hγ0 hγ1 hτ hcfl v hne
    linarith
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_ker_eq_bot _).mpr hinj
  refine ⟨⟨Msys, LinearMap.toMatrix' (u.inv : (Fin M → ℝ) →ₗ[ℝ] Fin M → ℝ), ?_, ?_⟩, rfl⟩
  · apply Matrix.toLin'.injective
    have hmul1 : (u.val : (Fin M → ℝ) →ₗ[ℝ] Fin M → ℝ) ∘ₗ
        (u.inv : (Fin M → ℝ) →ₗ[ℝ] Fin M → ℝ) = LinearMap.id := u.val_inv
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← hu, hmul1, Matrix.toLin'_one]
  · apply Matrix.toLin'.injective
    have hmul2 : (u.inv : (Fin M → ℝ) →ₗ[ℝ] Fin M → ℝ) ∘ₗ
        (u.val : (Fin M → ℝ) →ₗ[ℝ] Fin M → ℝ) = LinearMap.id := u.inv_val
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← hu, hmul2, Matrix.toLin'_one]

/-- Scaled `(0, 0)` diagonal entry factor $3^{2-\alpha} \cdot \frac{3}{2}(2-\alpha) -
\bigl(1 + \frac{3}{2}(2-\alpha)\bigr)$ governing the sign of $B^L_{0,0}$ in Remark 3. -/
def remark3Diag00Zero (α : ℝ) : ℝ :=
  (3 : ℝ) ^ (2 - α) * (3 / 2 * (2 - α)) - (1 + 3 / 2 * (2 - α))

/-- Definitional unfolding of `remark3Diag00Zero`. -/
lemma remark3Diag00Zero_def (α : ℝ) :
    remark3Diag00Zero α =
      (3 : ℝ) ^ (2 - α) * (3 / 2 * (2 - α)) - (1 + 3 / 2 * (2 - α)) := by
  unfold remark3Diag00Zero
  rfl

private lemma uniformBL_diag_exact (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let BL := uniformBL a b hab hM hα1 hα2 hγ0 hγ1
    let h := (b - a) / (M : ℝ)
    BL ⟨0, by omega⟩ ⟨0, by omega⟩ =
        (h ^ (-α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (4 - α)) * remark3Diag00Zero α ∧
      ∀ i : Fin M, 0 < i.1 → BL i i < 0 := by
  intro BL h
  let G := NonuniformGrid.uniform a b hab M hM
  let x := 2 - α
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hx0 : 0 < x := sub_pos.mpr hα2
  have hx1 : x < 1 := sub_lt_iff_lt_add.mpr (by linarith)
  have hG2 : 0 < Real.Gamma (x + 2) := Real.Gamma_pos_of_pos (by linarith)
  let K := h ^ (-α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2)
  have hK_pos : 0 < K := by positivity
  have hfac : (h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2)) / h ^ 2 = K := by
    dsimp [K]
    have hh_fac : h ^ x / h ^ 2 = h ^ (-α) := by
      rw [show x = 2 - α by rfl, ← Real.rpow_natCast h 2, ← Real.rpow_sub hh_pos]
      congr 1; ring
    rw [← hh_fac]; ring
  obtain ⟨hq00, hq10, _, hq01, hq11, hq21, _, _⟩ := qL_uniform_small a b hab hM hα2
  have hBL00 : BL ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (h ^ (-α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (4 - α)) * remark3Diag00Zero α := by
    dsimp [BL]
    rw [uniformBL_apply]
    have hd0 :
        uniformDiffBlockL (NonuniformGrid.uniform a b hab M hM) α ⟨0, by omega⟩ ⟨0, by omega⟩ =
          0 := by
      rw [uniformDiffBlockL_eq]; simp
    have hd1 :
        uniformDiffBlockL (NonuniformGrid.uniform a b hab M hM) α ⟨1, by omega⟩ ⟨0, by omega⟩ =
          qL (NonuniformGrid.uniform a b hab M hM) α ⟨1, by omega⟩ ⟨0, by omega⟩ -
            qL (NonuniformGrid.uniform a b hab M hM) α ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [uniformDiffBlockL_eq]
      simp only [zero_lt_one, ↓reduceDIte, Nat.sub_self]
    simp only [Nat.zero_add, show 0 + 1 < M by omega, ↓reduceDIte]
    rw [hd1, hd0, sub_zero, hq10, hq00, remark3Diag00Zero_def]
    calc ((h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2)) * (3 / 2 * x * (3 : ℝ) ^ x) -
          (h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2)) * (1 + 3 / 2 * x)) / h ^ 2
        = ((h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2)) / h ^ 2) *
            ((3 : ℝ) ^ x * (3 / 2 * x) - (1 + 3 / 2 * x)) := by ring
      _ = (h ^ (-α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (4 - α)) *
            ((3 : ℝ) ^ (2 - α) * (3 / 2 * (2 - α)) - (1 + 3 / 2 * (2 - α))) := by
          rw [hfac]
          dsimp [K]
          rw [show x + 2 = 4 - α by dsimp [x]; ring]
  refine ⟨hBL00, fun i hi0 ↦ ?_⟩
  dsimp [BL]
  rw [uniformBL_apply]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi0) with hi1_eq | hi2_le
  · obtain hi1 : i = ⟨1, by omega⟩ := Fin.ext hi1_eq.symm
    rw [hi1]
    by_cases hM2 : M = 2
    · have hno : ¬ ((1 : ℕ) + 1 < M) := by omega
      simp only [hno, ↓reduceDIte, zero_sub, uniformDiffBlockL_eq, zero_lt_one, Nat.sub_self]
      rw [hq01, hq11]
      rw [show (-(h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2) * ((1 - x / 2) * (3 : ℝ) ^ x) -
            h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2) * (-x / 2))) / h ^ 2 =
          -(((h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2)) / h ^ 2) *
            ((3 : ℝ) ^ x * ((2 - x) / 2) + x / 2)) by ring, hfac]
      refine neg_lt_zero.mpr (mul_pos hK_pos ?_)
      have : 0 < (3 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
      nlinarith
    · have hM3 : 2 < M := by omega
      simp only [show (1 : ℕ) + 1 < M from hM3, ↓reduceDIte, uniformDiffBlockL_eq,
        zero_lt_one, show (0 : ℕ) < 2 by decide, Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl]
      rw [hq01, hq11, hq21 hM3]
      have heq_h1 : (((h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2) *
              (-2 * (2 : ℝ) ^ x + (2 - x / 2) * (5 : ℝ) ^ x) -
            h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2) * ((1 - x / 2) * (3 : ℝ) ^ x)) -
            (h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2) * ((1 - x / 2) * (3 : ℝ) ^ x) -
              h ^ x * (2 : ℝ) ^ (α - 2) / Real.Gamma (x + 2) * (-x / 2))) / h ^ 2) =
          (K / 2) * ((5 : ℝ) ^ x * (4 - x) - 2 * (3 : ℝ) ^ x * (2 - x) - 4 * (2 : ℝ) ^ x - x) := by
        rw [← hfac]; ring
      rw [heq_h1]
      exact mul_neg_of_pos_of_neg (by positivity) (h1_neg_on_Ioo hx0 hx1)
  · have hi2 : 2 ≤ i.1 := hi2_le
    have hd_toe := uniformDiffBlockL_eq_weightQ a b hab hM (by linarith : α < 3)
    have hG4 : 0 < Real.Gamma (4 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hc_pos : 0 < h ^ (2 - α) / Real.Gamma (4 - α) := by positivity
    have hq1 : uniformWeightQ h α 0 = (h ^ (2 - α) / Real.Gamma (4 - α)) * 1 := by
      rw [uniformWeightQ_def]; simp only [↓reduceIte]
    have hq2 :
        uniformWeightQ h α 1 = (h ^ (2 - α) / Real.Gamma (4 - α)) * ((2 : ℝ) ^ (3 - α) - 3) := by
      rw [uniformWeightQ_def]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hdii : uniformDiffBlockL G α i i = uniformWeightQ h α 0 := by
      rw [hd_toe i i hi2 hi2]
      simp only [le_refl, ↓reduceIte, Nat.sub_self]
      rfl
    by_cases hiM : i.1 + 1 < M
    · have hdi1 : uniformDiffBlockL G α ⟨i.1 + 1, hiM⟩ i = uniformWeightQ h α 1 := by
        rw [hd_toe ⟨i.1 + 1, hiM⟩ i (by dsimp only; omega) hi2]
        simp only [show i.1 ≤ i.1 + 1 by omega, ↓reduceIte, show i.1 + 1 - i.1 = 1 by omega]
        rfl
      simp only [hiM, ↓reduceDIte]
      dsimp only [G] at hdii hdi1
      rw [hdii, hdi1, hq1, hq2]
      have h2lt : (2 : ℝ) ^ (3 - α) < 4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      refine div_neg_of_neg_of_pos ?_ (by positivity)
      nlinarith
    · simp only [hiM, ↓reduceDIte, zero_sub]
      dsimp only [G] at hdii
      rw [hdii, hq1, mul_one]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) (by positivity)

/-- Exact threshold $\alpha^* \in (1.35, 1.36)$ of Remark 3: `remark3Diag00Zero` has a unique
root $\alpha^* \in (1.35, 1.36)$ on $(1, 2)$, switches sign from positive on $(1, \alpha^*)$ to
negative on $(\alpha^*, 2)$, and characterizes nonpositivity of all diagonal entries of
$\bm{B}^L$ across all $M \ge 2$ (and implies nonpositivity of all diagonal entries of
$\bm{A}^n$ for all $\alpha \ge \alpha^*$). -/
theorem exists_alphaStar_diagThreshold :
    ∃ αStar ∈ Set.Ioo (135 / 100 : ℝ) (136 / 100),
      remark3Diag00Zero αStar = 0 ∧
      (∀ α ∈ Set.Ioo (1 : ℝ) 2, remark3Diag00Zero α = 0 → α = αStar) ∧
      (∀ α ∈ Set.Ioo (1 : ℝ) αStar, 0 < remark3Diag00Zero α) ∧
      (∀ α ∈ Set.Ioo αStar 2, remark3Diag00Zero α < 0) ∧
      (∀ (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
          (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1),
        let G := NonuniformGrid.uniform a b hab M hM
        let h := (b - a) / (M : ℝ)
        let P := remark3Model a b hab hα1 hα2 hγ0 hγ1
        let BL := uniformDiagDiffL P G h 0 * uniformDiffBlockL G α
        BL ⟨0, by omega⟩ ⟨0, by omega⟩ =
          (h ^ (-α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (4 - α)) * remark3Diag00Zero α ∧
        (∀ i : Fin M, 0 < i.1 → BL i i < 0) ∧
        ((∀ i : Fin M, BL i i ≤ 0) ↔ αStar ≤ α) ∧
        (αStar ≤ α → ∀ i : Fin M, directStiffnessMatrix P G 0 i i ≤ 0)) := by
  have hanti : StrictAntiOn remark3Diag00Zero (Set.Icc (1 : ℝ) 2) := by
    intro α₁ h₁ α₂ h₂ hlt
    rw [remark3Diag00Zero_def, remark3Diag00Zero_def]
    have hx_lt : 2 - α₂ < 2 - α₁ := by linarith
    have hx2_nn : 0 ≤ 2 - α₂ := by linarith [h₂.2]
    have hx1_pos : 0 < 2 - α₁ := by linarith [h₁.1, hlt]
    have h3_le : (3 : ℝ) ^ (2 - α₂) < (3 : ℝ) ^ (2 - α₁) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hx_lt
    have h3_ge : (1 : ℝ) ≤ (3 : ℝ) ^ (2 - α₂) := Real.one_le_rpow (by norm_num) hx2_nn
    have hfac1 : (3 : ℝ) ^ (2 - α₂) * (3 / 2 * (2 - α₂)) - (1 + 3 / 2 * (2 - α₂)) =
        ((3 : ℝ) ^ (2 - α₂) - 1) * (3 / 2 * (2 - α₂)) - 1 := by ring
    have hfac2 : (3 : ℝ) ^ (2 - α₁) * (3 / 2 * (2 - α₁)) - (1 + 3 / 2 * (2 - α₁)) =
        ((3 : ℝ) ^ (2 - α₁) - 1) * (3 / 2 * (2 - α₁)) - 1 := by ring
    rw [hfac1, hfac2]
    have hm : ((3 : ℝ) ^ (2 - α₂) - 1) * (3 / 2 * (2 - α₂)) <
        ((3 : ℝ) ^ (2 - α₁) - 1) * (3 / 2 * (2 - α₁)) := by
      rcases eq_or_lt_of_le hx2_nn with h0 | hpos
      · have : 3 / 2 * (2 - α₂) = 0 := by linarith
        rw [this, mul_zero]
        exact mul_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hx1_pos)) (by linarith)
      · exact mul_lt_mul' (sub_lt_sub_right h3_le 1).le (by linarith) (by positivity)
          (sub_pos.mpr (by linarith [h3_le, h3_ge]))
    linarith
  have h135_pos : 0 < remark3Diag00Zero (135 / 100) := by
    rw [remark3Diag00Zero_def]
    have h13 : (79 / 39 : ℝ) ^ (20 : ℕ) < (3 : ℝ) ^ (13 : ℕ) := by norm_num
    have hpow : (79 / 39 : ℝ) < (3 : ℝ) ^ (2 - (135 / 100 : ℝ)) := by
      rw [show 2 - (135 / 100 : ℝ) = (13 : ℝ) / 20 by norm_num]
      rw [← Real.rpow_natCast (3 : ℝ) 13] at h13
      have hroot := Real.rpow_lt_rpow (by positivity) h13 (show (0 : ℝ) < 1 / 20 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)] at hroot
      norm_num at hroot ⊢
      exact hroot
    nlinarith
  have h136_neg : remark3Diag00Zero (136 / 100) < 0 := by
    rw [remark3Diag00Zero_def]
    have h16 : (3 : ℝ) ^ (16 : ℕ) < (49 / 24 : ℝ) ^ (25 : ℕ) := by norm_num
    have hpow : (3 : ℝ) ^ (2 - (136 / 100 : ℝ)) < 49 / 24 := by
      rw [show 2 - (136 / 100 : ℝ) = (16 : ℝ) / 25 by norm_num]
      rw [← Real.rpow_natCast (3 : ℝ) 16] at h16
      have hroot := Real.rpow_lt_rpow (by positivity) h16 (show (0 : ℝ) < 1 / 25 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)] at hroot
      norm_num at hroot ⊢
      exact hroot
    nlinarith
  have hcont : ContinuousOn remark3Diag00Zero (Set.Icc (135 / 100) (136 / 100)) := by
    have hfun : remark3Diag00Zero = fun α ↦
        (3 : ℝ) ^ (2 - α) * (3 / 2 * (2 - α)) - (1 + 3 / 2 * (2 - α)) := by
      ext α; rw [remark3Diag00Zero_def]
    rw [hfun]
    refine ContinuousOn.sub ?_ ?_
    · exact (ContinuousOn.rpow continuousOn_const (continuousOn_const.sub continuousOn_id)
          fun _ _ ↦ Or.inl (by norm_num)).mul
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hiv := intermediate_value_Icc' (show (135 / 100 : ℝ) ≤ 136 / 100 by norm_num) hcont
  obtain ⟨αStar, hαStar_mem, hαStar_zero⟩ :=
    hiv (⟨h136_neg.le, h135_pos.le⟩ : (0 : ℝ) ∈ Set.Icc (remark3Diag00Zero (136 / 100))
      (remark3Diag00Zero (135 / 100)))
  have hαStar_Ioo : αStar ∈ Set.Ioo (135 / 100 : ℝ) (136 / 100) := by
    refine ⟨lt_of_le_of_ne hαStar_mem.1 ?_, lt_of_le_of_ne hαStar_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hαStar_Icc : αStar ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨by linarith [hαStar_Ioo.1], by linarith [hαStar_Ioo.2]⟩
  refine ⟨αStar, hαStar_Ioo, hαStar_zero, ?_, ?_, ?_, ?_⟩
  · intro α hα hzero
    rcases lt_trichotomy α αStar with hlt | heq | hgt
    · have := hanti ⟨hα.1.le, hα.2.le⟩ hαStar_Icc hlt; linarith
    · exact heq
    · have := hanti hαStar_Icc ⟨hα.1.le, hα.2.le⟩ hgt; linarith
  · intro α hα
    rw [← hαStar_zero]
    exact hanti ⟨hα.1.le, (hα.2.trans (by linarith [hαStar_Ioo.2])).le⟩ hαStar_Icc hα.2
  · intro α hα
    rw [← hαStar_zero]
    exact hanti hαStar_Icc ⟨hαStar_Icc.1.trans hα.1.le, hα.2.le⟩ hα.1
  · intro a b hab M hM α γ hα1 hα2 hγ0 hγ1 G h P BL
    have hBL_eq : BL = uniformBL a b hab hM hα1 hα2 hγ0 hγ1 :=
      (uniformBL_def a b hab hM hα1 hα2 hγ0 hγ1).symm
    obtain ⟨h00, hpos_neg⟩ := uniformBL_diag_exact a b hab hM hα1 hα2 hγ0 hγ1
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
    have hK_pos : 0 < h ^ (-α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (4 - α) := by
      have : 0 < Real.Gamma (4 - α) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    have hiff : (∀ i : Fin M, BL i i ≤ 0) ↔ αStar ≤ α := by
      constructor
      · intro hdiag
        have hle0 := hdiag ⟨0, by omega⟩
        rw [hBL_eq, h00] at hle0
        have hdiag0_le : remark3Diag00Zero α ≤ 0 := by nlinarith
        by_contra hlt
        push Not at hlt
        have hpos : 0 < remark3Diag00Zero α := by
          rw [← hαStar_zero]
          exact hanti ⟨hα1.le, hα2.le⟩ hαStar_Icc hlt
        linarith
      · intro hge i
        rw [hBL_eq]
        rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi_pos
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0.symm
          rw [hi_eq, h00]
          refine mul_nonpos_of_nonneg_of_nonpos hK_pos.le ?_
          rcases eq_or_lt_of_le hge with rfl | hgt
          · rw [hαStar_zero]
          · rw [← hαStar_zero]
            exact (hanti hαStar_Icc ⟨hα1.le, hα2.le⟩ hgt).le
        · exact (hpos_neg i hi_pos).le
    have h00' : BL ⟨0, by omega⟩ ⟨0, by omega⟩ =
        (h ^ (-α) * (2 : ℝ) ^ (α - 2) / Real.Gamma (4 - α)) * remark3Diag00Zero α := by
      rw [hBL_eq]; exact h00
    have hpos_neg' : ∀ i : Fin M, 0 < i.1 → BL i i < 0 := fun i hi ↦ by
      rw [hBL_eq]; exact hpos_neg i hi
    refine ⟨h00', hpos_neg', hiff, fun hge i ↦ ?_⟩
    have hBL_le : ∀ k : Fin M, uniformBL a b hab hM hα1 hα2 hγ0 hγ1 k k ≤ 0 := fun k ↦ by
      rw [← hBL_eq]; exact hiff.mpr hge k
    rw [uniformStiffness_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hBR_le : uniformBR a b hab hM hα1 hα2 hγ0 hγ1 i i ≤ 0 := by
      rw [uniformBR_eq_rev_BL]
      exact hBL_le i.rev
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hγ0 (hBL_le i))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hγ1) hBR_le)

end Papers.arxiv_2312_10577
