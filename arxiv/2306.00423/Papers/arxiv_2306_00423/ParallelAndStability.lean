module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Muir, Kenneth Duru, Matthew Hole,
   Stuart Hudson, "A provably stable numerical method for the anisotropic diffusion equation in
   confined magnetic fields", arXiv:2306.00423 (v4), https://arxiv.org/abs/2306.00423. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00423.Defs
public import Papers.arxiv_2306_00423.PerpendicularSBP
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Parallel Diffusion Operator, Semi-Discrete Stability, and Split-Step Stability

Formalization of §3.3–§3.5 of `arXiv:2306.00423` (v4, `main.tex:509-715`): Lemma 3.2
(`permMatrix_l2_opNorm_eq`, `permMatrix_l2_opNorm_le`, `parallelOp_l2_opNorm_le_one`), Theorem 3.3
(`theo:parallel_operator`, `main.tex:552-555`: `paraMat_H_energy_bounds`, `paraMat_H_dissipative`,
`paraMat_H_dissipative_of_normL2_le`), nonlinear `tauParaPenalty` (`eq:accurate_parallel_penalty`,
`main.tex:582`) and `effectiveParaPenalty` (`eq:effective parallel penalty`, `main.tex:1148`) with
$O(\Delta x\Delta y)$ residual scaling, §3.4 Theorem 3.4 (`theo:semi-discrete_stability`,
`main.tex:607-616`) and $\kappa_\perp = 0$ preservation, backward Euler invertibility/stability
helpers, and §3.5 split-step lemmas (`main.tex:636-714`).
-/

public section

namespace Papers.arxiv_2306_00423

open NumericalAnalysis.SummationByParts
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

section Helpers

private lemma dotProduct_self_mulVec_add_transpose {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (u : ι → ℝ) : u ⬝ᵥ ((M + Mᵀ) *ᵥ u) = 2 * (u ⬝ᵥ (M *ᵥ u)) := by
  rw [Matrix.add_mulVec, dotProduct_add, show u ⬝ᵥ (Mᵀ *ᵥ u) = u ⬝ᵥ (M *ᵥ u) from by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]]; ring

private lemma abs_dotProduct_mulVec_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (u : ι → ℝ) : |u ⬝ᵥ (P *ᵥ u)| ≤ ‖P‖ * (u ⬝ᵥ u) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hop := Matrix.l2_opNorm_toEuclideanCLM P ▸
    ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) P) x
  rw [← Matrix.inner_toEuclideanCLM P x x, show u ⬝ᵥ u = ‖x‖ * ‖x‖ from by
    rw [← sq, EuclideanSpace.norm_sq_eq]; simp [x, dotProduct, Real.norm_eq_abs, sq]]
  exact (abs_real_inner_le_norm x _).trans
    ((mul_le_mul_of_nonneg_left hop (norm_nonneg x)).trans_eq (by ring))

private lemma dotProduct_mulVec_le_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (u v : ι → ℝ) :
    u ⬝ᵥ (P *ᵥ v) ≤ ‖P‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  let xu : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let xv : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hop := Matrix.l2_opNorm_toEuclideanCLM P ▸
    ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) P) xv
  rw [← Matrix.inner_toEuclideanCLM P xu xv]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm xu _)).trans
    ((mul_le_mul_of_nonneg_left hop (norm_nonneg xu)).trans_eq (by ring))

private lemma dotProduct_H_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (u v : ι → ℝ) :
    u ⬝ᵥ (H *ᵥ v) ≤ normH H u * normH H v := by
  let S := CFC.sqrt H
  have hSt : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hdot (a b) : (S *ᵥ a) ⬝ᵥ (S *ᵥ b) = a ⬝ᵥ (H *ᵥ b) := by
    rw [← Matrix.vecMul_transpose S a, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hSt,
      CFC.sqrt_mul_sqrt_self H hH.nonneg, ← Matrix.dotProduct_mulVec]
  have hnorm (a) : normH H a = ‖WithLp.toLp 2 (S *ᵥ a)‖ :=
    (sq_eq_sq₀ (normH_nonneg H a) (norm_nonneg _)).mp (by
      rw [normH_sq_eq_dotProduct hH a, ← hdot a a, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq])
  rw [← hdot u v, show (S *ᵥ u) ⬝ᵥ (S *ᵥ v) =
      ⟪WithLp.toLp 2 (S *ᵥ u), WithLp.toLp 2 (S *ᵥ v)⟫ from by
    simpa using (Matrix.inner_toEuclideanCLM (1 : Matrix ι ι ℝ) _ _).symm, hnorm u, hnorm v]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

end Helpers

/-! ### Section 3.3: Parallel Diffusion Operator -/

section ParallelOperator

/-- On a nonempty grid (`0 < nx`, `0 < ny`), every permutation matrix has $l_2$ norm `1`. -/
theorem permMatrix_l2_opNorm_eq {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    (σ : Equiv.Perm (Fin nx × Fin ny)) : ‖σ.permMatrix ℝ‖ = 1 :=
  have : Nonempty (Fin nx × Fin ny) := ⟨(⟨0, hnx⟩, ⟨0, hny⟩)⟩
  Matrix.permMatrix_l2_opNorm_eq σ

/-- Every permutation matrix on `Fin nx × Fin ny` has $l_2$ operator norm at most `1`. -/
theorem permMatrix_l2_opNorm_le (nx ny : ℕ) (σ : Equiv.Perm (Fin nx × Fin ny)) :
    ‖σ.permMatrix ℝ‖ ≤ 1 := Matrix.permMatrix_l2_opNorm_le σ

/-- A permutation matrix preserves the discrete `normL2` norm (`0 ≤ dx`, `0 ≤ dy`). -/
theorem normL2_permMatrix_mulVec {nx ny : ℕ} {dx dy : ℝ} (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (σ : Equiv.Perm (Fin nx × Fin ny)) (u : Fin nx × Fin ny → ℝ) :
    normL2 dx dy (σ.permMatrix ℝ *ᵥ u) = normL2 dx dy u :=
  (sq_eq_sq₀ (normL2_nonneg dx dy _) (normL2_nonneg dx dy _)).mp (by
    simp only [normL2_sq_eq_dotProduct hdx hdy, Ih2d_def, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, Matrix.permMatrix_mulVec]
    exact congr_arg _ (Fintype.sum_equiv σ _ _ fun _ ↦ rfl))

/-- Operator-norm stability of parallel projections
(Lemma 3.2, `lem:bounding projection operator`, `main.tex:519-521`). -/
theorem parallelOp_l2_opNorm_le_one {nx ny : ℕ}
    {Pf Pb PiF PiB : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    {σf σb : Equiv.Perm (Fin nx × Fin ny)}
    (hPf : Pf = PiF * σf.permMatrix ℝ) (hPb : Pb = PiB * σb.permMatrix ℝ)
    (hPiF : ‖PiF‖ ≤ 1) (hPiB : ‖PiB‖ ≤ 1) : ‖Pf‖ ≤ 1 ∧ ‖Pb‖ ≤ 1 :=
  ⟨hPf ▸ (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left
      (permMatrix_l2_opNorm_le nx ny σf) (norm_nonneg _)).trans (by simpa using hPiF)),
   hPb ▸ (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left
      (permMatrix_l2_opNorm_le nx ny σb) (norm_nonneg _)).trans (by simpa using hPiB))⟩

/-- Pointwise `normL2` contraction form of Lemma 3.2 (`0 ≤ dx`, `0 ≤ dy`). -/
theorem parallelOp_normL2_le_one {nx ny : ℕ} {dx dy : ℝ} (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    {Pf Pb PiF PiB : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    {σf σb : Equiv.Perm (Fin nx × Fin ny)}
    (hPf : Pf = PiF * σf.permMatrix ℝ) (hPb : Pb = PiB * σb.permMatrix ℝ)
    (hPiF : ‖PiF‖ ≤ 1) (hPiB : ‖PiB‖ ≤ 1) :
    (∀ u : Fin nx × Fin ny → ℝ, normL2 dx dy (Pf *ᵥ u) ≤ normL2 dx dy u) ∧
      (∀ u : Fin nx × Fin ny → ℝ, normL2 dx dy (Pb *ᵥ u) ≤ normL2 dx dy u) :=
  let ⟨h1, h2⟩ := parallelOp_l2_opNorm_le_one hPf hPb hPiF hPiB
  let hle {P : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ} (hP : ‖P‖ ≤ 1) u :=
    (normL2_mulVec_le hdx hdy _ u).trans
      (by simpa using (mul_le_mul_of_nonneg_right hP (normL2_nonneg dx dy u)))
  ⟨hle h1, hle h2⟩

/-- Kernel equivalence (`main.tex:541`):
`paraMat H τPara κPara Pf Pb *ᵥ u = 0 ↔ u - (1 / 2) • (Pb *ᵥ u + Pf *ᵥ u) = 0`. -/
theorem paraMat_mulVec_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.PosDef) {τPara κPara : ℝ} (hτ : τPara ≠ 0) (hκ : κPara ≠ 0)
    (Pf Pb : Matrix ι ι ℝ) (u : ι → ℝ) :
    paraMat H τPara κPara Pf Pb *ᵥ u = 0 ↔ u - (1 / 2 : ℝ) • (Pb *ᵥ u + Pf *ᵥ u) = 0 := by
  rw [paraMat_def, Matrix.smul_mulVec, smul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (mul_ne_zero hτ hκ)), ← Matrix.mulVec_mulVec]
  have hinj (v : ι → ℝ) : H⁻¹ *ᵥ v = 0 ↔ v = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have hv := congr_arg (H *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH.det_pos.ne'.isUnit,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hv
  rw [hinj, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    add_comm (Pf *ᵥ u)]

/-- Grid alignment (`main.tex:548`):
when `Pf = 1` and `Pb = 1`, `paraMat H τPara κPara Pf Pb = 0`. -/
theorem paraMat_eq_zero_of_aligned {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (τPara κPara : ℝ) {Pf Pb : Matrix ι ι ℝ} (hPf : Pf = 1) (hPb : Pb = 1) :
    paraMat H τPara κPara Pf Pb = 0 := by
  rw [paraMat_def, hPf, hPb, ← two_smul ℝ (1 : Matrix ι ι ℝ), smul_smul]; norm_num

/-- Energy bounds for `paraMat` (Theorem 3.3, `theo:parallel_operator`, `main.tex:552-578`). -/
theorem paraMat_H_energy_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {τPara κPara : ℝ} (hτ : 0 ≤ τPara) (hκ : 0 ≤ κPara)
    {Pf Pb : Matrix ι ι ℝ} (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1) (u : ι → ℝ) :
    -4 * τPara * κPara * (u ⬝ᵥ u) ≤
        u ⬝ᵥ ((H * paraMat H τPara κPara Pf Pb +
          (H * paraMat H τPara κPara Pf Pb)ᵀ) *ᵥ u) ∧
      u ⬝ᵥ ((H * paraMat H τPara κPara Pf Pb +
        (H * paraMat H τPara κPara Pf Pb)ᵀ) *ᵥ u) ≤ 0 := by
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ hH.det_pos.ne'.isUnit
  rw [dotProduct_self_mulVec_add_transpose, paraMat_def, Matrix.mul_smul, ← Matrix.mul_assoc,
    hHinv, Matrix.one_mul, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_add]
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hbd (P : Matrix ι ι ℝ) (hP : ‖P‖ ≤ 1) :
      -(u ⬝ᵥ u) ≤ u ⬝ᵥ (P *ᵥ u) ∧ u ⬝ᵥ (P *ᵥ u) ≤ u ⬝ᵥ u :=
    abs_le.mp ((abs_dotProduct_mulVec_le_norm P u).trans
      (by simpa using mul_le_mul_of_nonneg_right hP hu))
  obtain ⟨hPf_lo, hPf_hi⟩ := hbd Pf hPf
  obtain ⟨hPb_lo, hPb_hi⟩ := hbd Pb hPb
  have hτκ : 0 ≤ τPara * κPara := mul_nonneg hτ hκ
  constructor <;> nlinarith

/-- Discrete $\mathbf{H}$-energy dissipativity of `paraMat`
(Theorem 3.3, `theo:parallel_operator`, `main.tex:552-555`). -/
theorem paraMat_H_dissipative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {τPara κPara : ℝ} (hτ : 0 ≤ τPara) (hκ : 0 ≤ κPara)
    {Pf Pb : Matrix ι ι ℝ} (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1) (u : ι → ℝ) :
    u ⬝ᵥ ((H * paraMat H τPara κPara Pf Pb +
      (H * paraMat H τPara κPara Pf Pb)ᵀ) *ᵥ u) ≤ 0 :=
  (paraMat_H_energy_bounds hH hτ hκ hPf hPb u).2

/-- Discrete $\mathbf{H}$-energy dissipativity of `paraMat` under uniform `normL2` contractions. -/
theorem paraMat_H_dissipative_of_normL2_le {nx ny : ℕ} {dx dy τPara κPara : ℝ}
    {H : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ} (hH : H.PosDef)
    (hdx : 0 < dx) (hdy : 0 < dy) (hτ : 0 ≤ τPara) (hκ : 0 ≤ κPara)
    {Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hPf : ∀ v : Fin nx × Fin ny → ℝ, normL2 dx dy (Pf *ᵥ v) ≤ normL2 dx dy v)
    (hPb : ∀ v : Fin nx × Fin ny → ℝ, normL2 dx dy (Pb *ᵥ v) ≤ normL2 dx dy v)
    (u : Fin nx × Fin ny → ℝ) :
    u ⬝ᵥ ((H * paraMat H τPara κPara Pf Pb +
      (H * paraMat H τPara κPara Pf Pb)ᵀ) *ᵥ u) ≤ 0 := by
  rw [normL2_le_one_iff_l2_opNorm_le_one hdx hdy] at hPf hPb
  exact paraMat_H_dissipative hH hτ hκ hPf hPb u

/-- Nonlinear parallel penalty (`eq:accurate_parallel_penalty`, `main.tex:582`):
$\tau_\parallel = \alpha (\|\mathbf{u} - \mathbf{w}\|_\infty / \|\mathbf{u}\|_\infty)^\beta$. -/
noncomputable def tauParaPenalty {ι : Type*} [Fintype ι] (α β : ℝ) (u w : ι → ℝ) : ℝ :=
  α * (‖u - w‖ / ‖u‖) ^ β

theorem tauParaPenalty_def {ι : Type*} [Fintype ι] (α β : ℝ) (u w : ι → ℝ) :
    tauParaPenalty α β u w = α * (‖u - w‖ / ‖u‖) ^ β := by rfl

/-- Nonnegativity of `tauParaPenalty` when `0 ≤ α`. -/
theorem tauParaPenalty_nonneg {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (β : ℝ)
    (u w : ι → ℝ) : 0 ≤ tauParaPenalty α β u w :=
  mul_nonneg hα (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) β)

/-- Strict positivity of `tauParaPenalty` for `0 < α`, `u ≠ 0`, `u ≠ w`. -/
theorem tauParaPenalty_pos {ι : Type*} [Fintype ι] {α β : ℝ} (hα : 0 < α)
    {u w : ι → ℝ} (hu : u ≠ 0) (huw : u ≠ w) : 0 < tauParaPenalty α β u w :=
  mul_pos hα (Real.rpow_pos_of_pos
    (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huw)) (norm_pos_iff.mpr hu)) β)

/-- Vanishing of `tauParaPenalty` when `u = w` and `0 < β`. -/
theorem tauParaPenalty_eq_zero_of_eq {ι : Type*} [Fintype ι] (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {u w : ι → ℝ} (huw : u = w) : tauParaPenalty α β u w = 0 := by
  rw [tauParaPenalty_def, huw, sub_self, norm_zero, zero_div, Real.zero_rpow hβ.ne', mul_zero]

/-- Convergence `tauParaPenalty α β u (w k) → 0` as `w k → u` (`0 < β`, `u ≠ 0`, `main.tex:584`). -/
theorem tendsto_tauParaPenalty_zero_of_tendsto {ι γ : Type*} [Fintype ι] {F : Filter γ}
    (α : ℝ) {β : ℝ} (hβ : 0 < β) {u : ι → ℝ} (hu : u ≠ 0) {w : γ → ι → ℝ}
    (hw : Filter.Tendsto w F (𝓝 u)) :
    Filter.Tendsto (fun k ↦ tauParaPenalty α β u (w k)) F (𝓝 0) := by
  have hsub : Filter.Tendsto (fun k ↦ ‖u - w k‖ / ‖u‖) F (𝓝 0) := by
    have hdiv := ((tendsto_const_nhds (x := u)).sub hw).norm.div
      (tendsto_const_nhds (x := ‖u‖)) (norm_ne_zero_iff.mpr hu)
    simpa only [sub_self, norm_zero, zero_div] using
      hdiv.congr (Pi.div_apply (fun k ↦ ‖u - w k‖) (fun _ ↦ ‖u‖))
  have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ β) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hβ.ne'] using (Real.continuous_rpow_const hβ.le).tendsto 0
  simpa [tauParaPenalty_def] using (hrpow.comp hsub).const_mul α

/-- Effective parallel penalty (`eq:effective parallel penalty`, `main.tex:1148`):
$\tau_{\mathrm{eff}} = \tau_\parallel \kappa_\parallel \max_i (\mathbf{H}^{-1})_{ii}$. -/
noncomputable def effectiveParaPenalty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (τPara κPara : ℝ) (H : Matrix ι ι ℝ) : ℝ :=
  τPara * κPara * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ H⁻¹ i i)

theorem effectiveParaPenalty_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (τPara κPara : ℝ) (H : Matrix ι ι ℝ) :
    effectiveParaPenalty τPara κPara H =
      τPara * κPara * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ H⁻¹ i i) := by rfl

/-- Nonnegativity of `effectiveParaPenalty` for `H.PosDef` and `0 ≤ τPara`, `0 ≤ κPara`. -/
theorem effectiveParaPenalty_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {τPara κPara : ℝ} (hτ : 0 ≤ τPara) (hκ : 0 ≤ κPara) {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    0 ≤ effectiveParaPenalty τPara κPara H := by
  rw [effectiveParaPenalty_def]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact mul_nonneg (mul_nonneg hτ hκ)
    ((hH.inv.diag_pos (i := i₀)).le.trans
      (Finset.le_sup' (fun i ↦ H⁻¹ i i) (Finset.mem_univ i₀)))

/-- Exact parallel-constraint residual identity (`main.tex:541, 545, 585`). -/
theorem paraMat_residual_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {τPara κPara : ℝ} (hτ : 0 < τPara) (hκ : 0 < κPara)
    (Pf Pb : Matrix ι ι ℝ) (u : ι → ℝ) :
    ‖u - (1 / 2 : ℝ) • (Pf *ᵥ u + Pb *ᵥ u)‖ =
      (τPara * κPara)⁻¹ * ‖H *ᵥ (paraMat H τPara κPara Pf Pb *ᵥ u)‖ := by
  have hc := mul_pos hτ hκ
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ hH.det_pos.ne'.isUnit
  rw [paraMat_def, Matrix.mulVec_mulVec, Matrix.mul_smul, ← Matrix.mul_assoc, hHinv,
    Matrix.one_mul, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

/-- $O(\Delta x\Delta y)$ scaling of the parallel-constraint residual on `H2d dx dy hx hy`
(`main.tex:585`). -/
theorem paraMat_H2d_residual_norm_le {nx ny : ℕ} {dx dy τPara κPara : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
    (hτ : 0 < τPara) (hκ : 0 < κPara)
    (Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ) (u : Fin nx × Fin ny → ℝ) :
    ‖u - (1 / 2 : ℝ) • (Pf *ᵥ u + Pb *ᵥ u)‖ ≤
      (maxWeight2D hx hy hnx hny / (τPara * κPara)) * (dx * dy) *
        ‖paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u‖ := by
  rw [paraMat_residual_norm_eq (H2d_posDef hdx hdy hhx hhy) hτ hκ Pf Pb u]
  have hwmax : 0 ≤ maxWeight2D hx hy hnx hny := (maxWeight2D_pos hnx hny hhx hhy).le
  have hHmul : ‖H2d dx dy hx hy *ᵥ (paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u)‖ ≤
      dx * dy * maxWeight2D hx hy hnx hny *
        ‖paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ ?_
    have hp : (H2d dx dy hx hy *ᵥ (paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u)) p =
        (dx * dy) * (hx p.1 * hy p.2) *
          (paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u) p := by
      rw [H2d_eq_diagonal, Matrix.mulVec_diagonal]; ring
    rw [hp, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (mul_pos hdx hdy),
      abs_of_pos (mul_pos (hhx p.1) (hhy p.2))]
    gcongr
    · exact le_maxWeight2D hx hy hnx hny p.1 p.2
    · exact norm_le_pi_norm (paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u) p
  calc (τPara * κPara)⁻¹ *
        ‖H2d dx dy hx hy *ᵥ (paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u)‖
      ≤ (τPara * κPara)⁻¹ * (dx * dy * maxWeight2D hx hy hnx hny *
          ‖paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u‖) :=
        mul_le_mul_of_nonneg_left hHmul (inv_nonneg.mpr (mul_pos hτ hκ).le)
    _ = (maxWeight2D hx hy hnx hny / (τPara * κPara)) * (dx * dy) *
          ‖paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u‖ := by ring

end ParallelOperator

/-! ### Section 3.4: Semi-Discrete Stability and Asymptotic Preservation -/

section SemiDiscreteStability

/-- Energy time-derivative along `du / dt = Pperp *ᵥ u + Ppara *ᵥ u` (`main.tex:619-620`). -/
theorem semiDiscrete_energy_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pperp Ppara : Matrix ι ι ℝ} (hH : H.PosDef) {u : ℝ → ι → ℝ} {t : ℝ}
    (hu : HasDerivAt u (Pperp *ᵥ u t + Ppara *ᵥ u t) t) :
    HasDerivAt (fun s ↦ normH H (u s) ^ 2)
      (u t ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ u t) +
        u t ⬝ᵥ ((H * Ppara + (H * Ppara)ᵀ) *ᵥ u t)) t := by
  let v := Pperp *ᵥ u t + Ppara *ᵥ u t; have hcomp := hasDerivAt_pi.mp hu
  have hsum : HasDerivAt (fun s ↦ ∑ i : ι, ∑ j : ι, H i j * (u s i * u s j))
      (∑ i : ι, ∑ j : ι, H i j * (v i * u t j + u t i * v j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hcomp i).mul (hcomp j)).const_mul (H i j)
  have hfn : (fun s ↦ normH H (u s) ^ 2) = fun s ↦ ∑ i : ι, ∑ j : ι, H i j * (u s i * u s j) :=
    funext fun s ↦ by rw [normH_sq_eq_dotProduct hH.posSemidef]; simp only [dotProduct,
      Matrix.mulVec, Finset.mul_sum, mul_left_comm]
  refine hfn ▸ hsum.congr_deriv ?_
  rw [show (∑ i : ι, ∑ j : ι, H i j * (v i * u t j + u t i * v j)) =
      v ⬝ᵥ (H *ᵥ u t) + u t ⬝ᵥ (H *ᵥ v) by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    show v ⬝ᵥ (H *ᵥ u t) = u t ⬝ᵥ (H *ᵥ v) by
      have hHt : Hᵀ = H := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hHt, dotProduct_comm],
    dotProduct_self_mulVec_add_transpose, dotProduct_self_mulVec_add_transpose]
  simp only [v, Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]; ring

/-- Semi-discrete energy stability (`theo:semi-discrete_stability`, `main.tex:607-616`). -/
theorem theo_semiDiscrete_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pperp Ppara : Matrix ι ι ℝ} (hH : H.PosDef)
    (hPerp : ∀ v : ι → ℝ, v ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ v) ≤ 0)
    (hPara : ∀ v : ι → ℝ, v ⬝ᵥ ((H * Ppara + (H * Ppara)ᵀ) *ᵥ v) ≤ 0)
    {u : ℝ → ι → ℝ} {f : ι → ℝ} (hinit : u 0 = f)
    (hode : ∀ t ≥ 0, HasDerivAt u (Pperp *ᵥ u t + Ppara *ᵥ u t) t) :
    ∀ t ≥ 0, normH H (u t) ≤ normH H f := fun t ht ↦ by
  have hderiv := fun s hs ↦ semiDiscrete_energy_deriv hH (hode s hs)
  have hE : normH H (u t) ^ 2 ≤ normH H (u 0) ^ 2 := (antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun s hs ↦ (hderiv s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs).1).deriv ▸
      add_nonpos (hPerp (u s)) (hPara (u s)))) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  rw [← hinit]; exact le_of_sq_le_sq hE (normH_nonneg H (u 0))

/-- When $\kappa = 0$ and the remainder matrix vanishes, `compatibleSecondDerivOp` is `0`. -/
theorem compatibleSecondDerivOp_zero_kappa {n : ℕ} (hx : Fin n → ℝ)
    (Dx : Matrix (Fin n) (Fin n) ℝ) :
    compatibleSecondDerivOp hx (fun _ ↦ 0) Dx 0 = 0 := by rw [compatibleSecondDerivOp_def]; simp

private lemma secondDeriv_eq_zero_of_compat_zero {n : ℕ} {dx : ℝ} {hx : Fin n → ℝ}
    {Dx Dxx Mx : Matrix (Fin n) (Fin n) ℝ} (hdx : 0 < dx) (hhx : ∀ i, 0 < hx i)
    (hcompat : IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ 0) Mx 0) :
    Dxx = 0 := by
  rw [isCompatibleSecondDerivSBP_iff, isSecondDerivSBP_iff] at hcompat
  obtain ⟨⟨_, _, hsbp⟩, _, hM⟩ := hcompat
  rw [show Mx = 0 by simp [hM], neg_zero, show Matrix.diagonal (fun _ : Fin n ↦ (0 : ℝ)) = 0
    by ext i j; simp, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hsbp
  exact (Matrix.PosDef.diagonal fun i ↦ mul_pos hdx (hhx i)).isUnit.mul_left_cancel
    (by simpa using hsbp)

section AsymptoticPerpZero
variable {nx ny : ℕ} {dx dy : ℝ} {hx : Fin nx → ℝ} {hy : Fin ny → ℝ}
  (hnx : 0 < nx) (hny : 0 < ny) (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i)
  (hhy : ∀ j, 0 < hy j) {Dx Dxx Mx : Matrix (Fin nx) (Fin nx) ℝ}
  {Dy Dyy My : Matrix (Fin ny) (Fin ny) ℝ}
  (hcompatX : IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ 0) Mx 0)
  (hcompatY : IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ 0) My 0)
include hnx hny hdx hdy hhx hhy hcompatX hcompatY

/-- Asymptotic preservation (§3.4 / §4.2): `perpMat = 0` when `κPerp = 0`, `τy0 = 0`. -/
theorem perpMat_eq_zero_of_kappaPerp_zero (τx0 τx1 τy1 τy2 : ℝ) :
    perpMat dx dy hx hy hnx hny Dx Dxx Dy Dyy 0 τx0 τx1 0 τy1 τy2 = 0 := by
  rw [perpMat_def, Dxx2d_def, Dyy2d_def, satXMat_def, satYMat_def,
    secondDeriv_eq_zero_of_compat_zero hdx hhx hcompatX,
    secondDeriv_eq_zero_of_compat_zero hdy hhy hcompatY]; simp

/-- At $\kappa_\perp = 0$ (`τy0 = 0`), RHS reduces to `paraMat (H2d dx dy hx hy) *ᵥ u + F`. -/
theorem semiDiscrete_rhs_eq_paraMat_of_kappaPerp_zero (τx0 τx1 τy1 τy2 τPara κPara : ℝ)
    (Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ) (u F : Fin nx × Fin ny → ℝ) :
    perpMat dx dy hx hy hnx hny Dx Dxx Dy Dyy 0 τx0 τx1 0 τy1 τy2 *ᵥ u +
        paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u + F =
      paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u + F := by
  rw [perpMat_eq_zero_of_kappaPerp_zero hnx hny hdx hdy hhx hhy hcompatX hcompatY,
    Matrix.zero_mulVec, zero_add]

end AsymptoticPerpZero

/-- Non-vacuity witness for `theo_semiDiscrete_stability` with non-uniform `H` and strict decay. -/
theorem exists_semiDiscrete_stability_solution :
    ∃ (H Pperp Pf Pb : Matrix (Fin 2) (Fin 2) ℝ) (τPara κPara : ℝ)
      (u : ℝ → Fin 2 → ℝ) (f : Fin 2 → ℝ),
      H.PosDef ∧ Pperpᵀ ≠ Pperp ∧ 0 ≤ τPara ∧ 0 ≤ κPara ∧ f ≠ 0 ∧
      ‖Pf‖ ≤ 1 ∧ ‖Pb‖ ≤ 1 ∧
      (∀ v : Fin 2 → ℝ, v ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ v) ≤ 0) ∧
      (∀ v : Fin 2 → ℝ,
        v ⬝ᵥ ((H * paraMat H τPara κPara Pf Pb +
          (H * paraMat H τPara κPara Pf Pb)ᵀ) *ᵥ v) ≤ 0) ∧
      u 0 = f ∧
      (∀ t ≥ 0, HasDerivAt u (Pperp *ᵥ u t + paraMat H τPara κPara Pf Pb *ᵥ u t) t) ∧
      (∀ t > 0, normH H (u t) < normH H f) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]; let f : Fin 2 → ℝ := ![1, 0]
  let Pperp : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 0, -3]; let lam : ℝ := 7 / 2
  let Pf : Matrix (Fin 2) (Fin 2) ℝ := -1; let Pb : Matrix (Fin 2) (Fin 2) ℝ := 0
  let u : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (-lam * t) • f
  have hH : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hHinv : H⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ)] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [H])
  have hPf : ‖Pf‖ ≤ 1 := by
    rw [show Pf = -1 from rfl, norm_neg]; exact Matrix.l2_opNorm_one_le
  have hPb : ‖Pb‖ ≤ 1 := by simp [Pb]
  have hPerp : ∀ v : Fin 2 → ℝ, v ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ v) ≤ 0 := fun v ↦ by
    rw [show v ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ v) =
        -(3 * v 0 ^ 2 + (v 0 - v 1) ^ 2 + 11 * v 1 ^ 2) by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, ↓reduceIte, Fin.reduceEq, H, Pperp]
      ring]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]
  have heig : Pperp *ᵥ f + paraMat H 1 1 Pf Pb *ᵥ f = (-lam) • f := by
    ext i; fin_cases i <;>
      simp only [paraMat_def, hHinv, Pperp, Pf, Pb, f, lam, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ↓reduceIte, Fin.reduceEq]
    · norm_num
    · norm_num
  have hode : ∀ t ≥ 0, HasDerivAt u (Pperp *ᵥ u t + paraMat H 1 1 Pf Pb *ᵥ u t) t := fun t _ ↦ by
    have hsm : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t :=
      ((hasDerivAt_id t).const_mul (-lam)).exp.congr_deriv (by dsimp; ring)
    simpa [u, Matrix.mulVec_smul, ← smul_add, heig, smul_smul, mul_comm (-lam)] using
      hsm.smul_const f
  refine ⟨H, Pperp, Pf, Pb, 1, 1, u, f, hH,
    fun h ↦ by simpa [Pperp] using congr_fun (congr_fun h 1) 0, zero_le_one, zero_le_one,
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [f] using congr_fun h 0),
    hPf, hPb, hPerp, paraMat_H_dissipative hH zero_le_one zero_le_one hPf hPb,
    by simp [u], hode, fun t ht ↦ ?_⟩
  have hnorm (s : ℝ) : normH H (u s) = Real.exp (-lam * s) :=
    (sq_eq_sq₀ (normH_nonneg H _) (Real.exp_nonneg _)).mp (by
      rw [normH_sq_eq_dotProduct hH.posSemidef]
      simp only [u, H, f, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
        Fin.reduceEq]
      ring)
  rw [hnorm t, show normH H f = 1 from by simpa [u] using hnorm 0, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by norm_num [lam])) ht

end SemiDiscreteStability

/-! ### Section 3.5: Backward Euler Helpers and Split-Step Stability -/

section FullyDiscreteStability

/-- Single-step backward Euler $\mathbf{H}$-contraction helper for $\mathbf{H}$-dissipative `P`. -/
theorem backwardEuler_step_normH_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H P : Matrix ι ι ℝ} (hH : H.PosDef)
    (hP : ∀ v : ι → ℝ, v ⬝ᵥ ((H * P + (H * P)ᵀ) *ᵥ v) ≤ 0)
    {dt : ℝ} (hdt : 0 ≤ dt) {u v : ι → ℝ} (hstep : v - u = dt • (P *ᵥ v)) :
    normH H v ≤ normH H u := by
  have hid : 2 * normH H v ^ 2 - 2 * (v ⬝ᵥ (H *ᵥ u)) =
      dt * (v ⬝ᵥ ((H * P + (H * P)ᵀ) *ᵥ v)) := by
    rw [normH_sq_eq_dotProduct hH.posSemidef v, dotProduct_self_mulVec_add_transpose,
      ← Matrix.mulVec_mulVec, ← mul_sub, ← dotProduct_sub, ← Matrix.mulVec_sub, hstep,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
  have hsq : normH H v ^ 2 ≤ normH H v * normH H u := by
    linarith [mul_nonpos_of_nonneg_of_nonpos hdt (hP v), dotProduct_H_mulVec_le hH.posSemidef v u]
  exact (normH_nonneg H v).eq_or_lt.elim (· ▸ normH_nonneg H u)
    (le_of_mul_le_mul_left (by simpa [sq] using hsq))

/-- Invertibility of `1 - dt • P` for any $\mathbf{H}$-dissipative matrix `P` and `0 ≤ dt`. -/
theorem isUnit_one_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H P : Matrix ι ι ℝ} (hH : H.PosDef)
    (hP : ∀ v : ι → ℝ, v ⬝ᵥ ((H * P + (H * P)ᵀ) *ᵥ v) ≤ 0)
    {dt : ℝ} (hdt : 0 ≤ dt) : IsUnit ((1 : Matrix ι ι ℝ) - dt • P) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro v w hvw
  have hstep : (v - w) - 0 = dt • (P *ᵥ (v - w)) := by
    have h := Matrix.mulVec_sub ((1 : Matrix ι ι ℝ) - dt • P) v w
    rw [hvw, sub_self, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at h
    simpa using h
  exact sub_eq_zero.mp (by_contra fun hne ↦ (hH.dotProduct_mulVec_pos hne).ne' (by
    have hn : normH H (v - w) ≤ 0 := by
      simpa [normH_def] using backwardEuler_step_normH_le hH hP hdt hstep
    simpa [← normH_sq_eq_dotProduct hH.posSemidef] using le_antisymm hn (normH_nonneg H (v - w))))

/-- Invertibility of `1 - dt • (Pperp + Ppara)` for $\mathbf{H}$-dissipative operators. -/
theorem isUnit_one_sub_smul_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pperp Ppara : Matrix ι ι ℝ} (hH : H.PosDef)
    (hPerp : ∀ v : ι → ℝ, v ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ v) ≤ 0)
    (hPara : ∀ v : ι → ℝ, v ⬝ᵥ ((H * Ppara + (H * Ppara)ᵀ) *ᵥ v) ≤ 0)
    {dt : ℝ} (hdt : 0 ≤ dt) : IsUnit ((1 : Matrix ι ι ℝ) - dt • (Pperp + Ppara)) :=
  isUnit_one_sub_smul hH (fun v ↦ by
    rw [Matrix.mul_add, Matrix.transpose_add, add_add_add_comm, Matrix.add_mulVec, dotProduct_add]
    exact add_nonpos (hPerp v) (hPara v)) hdt

/-- Unsplit backward Euler $\mathbf{H}$-energy stability helper for $\mathbf{H}$-dissipative
`Pperp` and `Ppara`. -/
theorem theo_fullyDiscrete_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pperp Ppara : Matrix ι ι ℝ} (hH : H.PosDef)
    (hPerp : ∀ v : ι → ℝ, v ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ v) ≤ 0)
    (hPara : ∀ v : ι → ℝ, v ⬝ᵥ ((H * Ppara + (H * Ppara)ᵀ) *ᵥ v) ≤ 0)
    {dt : ℕ → ℝ} (hdt : ∀ l, 0 < dt l) {u : ℕ → ι → ℝ} {f : ι → ℝ} (hinit : u 0 = f)
    (hstep : ∀ l, u (l + 1) - u l = dt l • (Pperp *ᵥ u (l + 1) + Ppara *ᵥ u (l + 1))) :
    (∀ l, normH H (u (l + 1)) ≤ normH H (u l)) ∧ (∀ l, normH H (u l) ≤ normH H f) := by
  have hsum : ∀ v : ι → ℝ, v ⬝ᵥ ((H * (Pperp + Ppara) + (H * (Pperp + Ppara))ᵀ) *ᵥ v) ≤ 0 :=
    fun v ↦ by rw [Matrix.mul_add, Matrix.transpose_add, add_add_add_comm, Matrix.add_mulVec,
      dotProduct_add]; exact add_nonpos (hPerp v) (hPara v)
  have hmono : ∀ l, normH H (u (l + 1)) ≤ normH H (u l) := fun l ↦
    backwardEuler_step_normH_le hH hsum (hdt l).le (by simpa [Matrix.add_mulVec] using hstep l)
  refine ⟨hmono, fun l ↦ ?_⟩
  induction l with | zero => rw [hinit] | succ k ih => exact (hmono k).trans ih

/-- Exact algebraic equivalence for Stage 2 of `IsSplitStep` (`main.tex:642-644, 655`). -/
theorem isSplitStep_stage2_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pf Pb : Matrix ι ι ℝ} {dt τPara κPara : ℝ} (u_half u_next : ι → ℝ) :
    u_next = u_half - (dt * τPara * κPara) •
        (H⁻¹ *ᵥ (u_next - (1 / 2 : ℝ) • (Pf *ᵥ u_half + Pb *ᵥ u_half))) ↔
      ((1 : Matrix ι ι ℝ) + (dt * τPara * κPara) • H⁻¹) *ᵥ u_next =
        u_half + ((1 / 2 : ℝ) * dt * τPara * κPara) •
          (H⁻¹ *ᵥ (Pf *ᵥ u_half + Pb *ᵥ u_half)) := by
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul]
  constructor <;> intro h <;> ext i <;> have hi := congr_fun h i <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;> linarith

/-- Invertibility of `1 + c • H⁻¹` for `H.PosDef` and `0 ≤ c` (`main.tex:655`). -/
theorem isUnit_one_add_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit ((1 : Matrix ι ι ℝ) + c • H⁻¹) :=
  (Matrix.PosDef.one.add_posSemidef (hH.inv.posSemidef.smul hc)).isUnit

/-- Explicit Stage 2 inverse formula from `IsSplitStep` (`main.tex:655`). -/
theorem isSplitStep_stage2_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pperp Pf Pb : Matrix ι ι ℝ} (hH : H.PosDef) {θ dt τPara κPara : ℝ}
    (hc : 0 ≤ dt * τPara * κPara) {u_l u_half u_next F_l F_half : ι → ℝ}
    (hstep : IsSplitStep H Pperp Pf Pb θ dt τPara κPara u_l u_half u_next F_l F_half) :
    u_next = ((1 : Matrix ι ι ℝ) + (dt * τPara * κPara) • H⁻¹)⁻¹ *ᵥ
      (u_half + ((1 / 2 : ℝ) * dt * τPara * κPara) •
        (H⁻¹ *ᵥ (Pf *ᵥ u_half + Pb *ᵥ u_half))) := by
  have h2 := (isSplitStep_stage2_iff u_half u_next).mp
    ((isSplitStep_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep).2
  have hu := isUnit_one_add_smul_inv hH hc
  calc u_next = (((1 : Matrix ι ι ℝ) + (dt * τPara * κPara) • H⁻¹)⁻¹ *
        ((1 : Matrix ι ι ℝ) + (dt * τPara * κPara) • H⁻¹)) *ᵥ u_next := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
    _ = ((1 : Matrix ι ι ℝ) + (dt * τPara * κPara) • H⁻¹)⁻¹ *ᵥ
        (u_half + ((1 / 2 : ℝ) * dt * τPara * κPara) •
          (H⁻¹ *ᵥ (Pf *ᵥ u_half + Pb *ᵥ u_half))) := by
        rw [← Matrix.mulVec_mulVec, h2]

/-- Matrix-operator form of Stage 2 (`main.tex:655`). -/
theorem isSplitStep_stage2_mat_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pperp Pf Pb : Matrix ι ι ℝ} (hH : H.PosDef) {θ dt τPara κPara : ℝ}
    (hc : 0 ≤ dt * τPara * κPara) {u_l u_half u_next F_l F_half : ι → ℝ}
    (hstep : IsSplitStep H Pperp Pf Pb θ dt τPara κPara u_l u_half u_next F_l F_half) :
    u_next = (((1 : Matrix ι ι ℝ) + (dt * τPara * κPara) • H⁻¹)⁻¹ *
      ((1 : Matrix ι ι ℝ) + ((1 / 2 : ℝ) * dt * τPara * κPara) • (H⁻¹ * (Pf + Pb)))) *ᵥ
        u_half := by
  rw [isSplitStep_stage2_eq hH hc hstep, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec]

/-- Stage 1 $\mathbf{H}$-norm contraction and invertibility for general `1 / 2 ≤ θ`
(`main.tex:637, 673-688`). -/
theorem splitStep_stage1_normH_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pperp : Matrix ι ι ℝ} (hH : H.PosDef)
    (hPerp : ∀ v : ι → ℝ, v ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ v) ≤ 0)
    {θ dt : ℝ} (hθ : 1 / 2 ≤ θ) (hdt : 0 ≤ dt) {u_l u_half : ι → ℝ}
    (hstage1 : ((1 : Matrix ι ι ℝ) - (θ * dt) • Pperp) *ᵥ u_half =
      ((1 : Matrix ι ι ℝ) + ((1 - θ) * dt) • Pperp) *ᵥ u_l) :
    IsUnit ((1 : Matrix ι ι ℝ) - (θ * dt) • Pperp) ∧ normH H u_half ≤ normH H u_l := by
  refine ⟨isUnit_one_sub_smul hH hPerp (mul_nonneg (by linarith) hdt), ?_⟩
  let z : ι → ℝ := θ • u_half + (1 - θ) • u_l
  have hdiff : u_half - u_l = dt • (Pperp *ᵥ z) := by
    have h1 := hstage1
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h1
    dsimp only [z]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext i; have hi := congr_fun h1 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hHt : Hᵀ = H := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have hsym : u_half ⬝ᵥ (H *ᵥ u_l) = u_l ⬝ᵥ (H *ᵥ u_half) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hHt, dotProduct_comm]
  have hrhs : z ⬝ᵥ (H *ᵥ (u_half - u_l)) ≤ 0 := by
    rw [hdiff, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec]
    have h2 : 2 * (z ⬝ᵥ ((H * Pperp) *ᵥ z)) ≤ 0 := by
      rw [← dotProduct_self_mulVec_add_transpose]; exact hPerp z
    exact mul_nonpos_of_nonneg_of_nonpos hdt (by linarith)
  have hz_eq : z = (1 / 2 : ℝ) • (u_half + u_l) + (θ - 1 / 2) • (u_half - u_l) := by
    ext i; simp only [z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlhs : z ⬝ᵥ (H *ᵥ (u_half - u_l)) =
      (1 / 2 : ℝ) * (normH H u_half ^ 2 - normH H u_l ^ 2) +
        (θ - 1 / 2) * normH H (u_half - u_l) ^ 2 := by
    rw [hz_eq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    simp only [Matrix.mulVec_sub, dotProduct_sub, add_dotProduct, sub_dotProduct, hsym,
      normH_sq_eq_dotProduct hH.posSemidef]
    ring
  have hnonneg : 0 ≤ (θ - 1 / 2) * normH H (u_half - u_l) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hsq : normH H u_half ^ 2 ≤ normH H u_l ^ 2 := by linarith
  exact le_of_sq_le_sq hsq (normH_nonneg H u_l)

/-- Stage 2 $\mathbf{G}_\parallel$-norm contraction (`main.tex:690-700`) for
$\mathbf{G}_\parallel = \mathbf{H} + \Delta t\tau_\parallel\kappa_\parallel\mathbf{I}$. -/
theorem splitStep_stage2_normG_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pf Pb : Matrix ι ι ℝ} (hH : H.PosDef) {dt τPara κPara : ℝ}
    (hc : 0 ≤ dt * τPara * κPara) (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1)
    {u_half u_next : ι → ℝ}
    (hstage2 : u_next = u_half - (dt * τPara * κPara) •
      (H⁻¹ *ᵥ (u_next - (1 / 2 : ℝ) • (Pf *ᵥ u_half + Pb *ᵥ u_half)))) :
    normH (H + (dt * τPara * κPara) • (1 : Matrix ι ι ℝ)) u_next ≤
      normH (H + (dt * τPara * κPara) • (1 : Matrix ι ι ℝ)) u_half := by
  let c := dt * τPara * κPara
  let G := H + c • (1 : Matrix ι ι ℝ)
  have hG : G.PosSemidef := hH.posSemidef.add (Matrix.PosSemidef.one.smul hc)
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ hH.det_pos.ne'.isUnit
  have hGmul : G *ᵥ u_next = H *ᵥ u_half +
      ((1 / 2 : ℝ) * c) • (Pf *ᵥ u_half + Pb *ᵥ u_half) := by
    have hmul := congr_arg (H *ᵥ ·) hstage2
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hHinv,
      Matrix.one_mulVec] at hmul
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; have hi := congr_fun hmul i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hdot_le (P : Matrix ι ι ℝ) (hP : ‖P‖ ≤ 1) :
      u_next ⬝ᵥ (P *ᵥ u_half) ≤ ‖WithLp.toLp 2 u_next‖ * ‖WithLp.toLp 2 u_half‖ :=
    calc u_next ⬝ᵥ (P *ᵥ u_half)
        ≤ ‖P‖ * ‖WithLp.toLp 2 u_next‖ * ‖WithLp.toLp 2 u_half‖ :=
          dotProduct_mulVec_le_euclidean P u_next u_half
      _ = ‖P‖ * (‖WithLp.toLp 2 u_next‖ * ‖WithLp.toLp 2 u_half‖) := mul_assoc _ _ _
      _ ≤ 1 * (‖WithLp.toLp 2 u_next‖ * ‖WithLp.toLp 2 u_half‖) :=
          mul_le_mul_of_nonneg_right hP
            (mul_nonneg (norm_nonneg (WithLp.toLp 2 u_next)) (norm_nonneg (WithLp.toLp 2 u_half)))
      _ = ‖WithLp.toLp 2 u_next‖ * ‖WithLp.toLp 2 u_half‖ := one_mul _
  have hG_sq : normH G u_next ^ 2 ≤
      normH H u_next * normH H u_half +
        c * (‖WithLp.toLp 2 u_next‖ * ‖WithLp.toLp 2 u_half‖) := by
    rw [normH_sq_eq_dotProduct hG, hGmul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_add]
    have h1 := dotProduct_H_mulVec_le hH.posSemidef u_next u_half
    have h2 := hdot_le Pf hPf
    have h3 := hdot_le Pb hPb
    have hc2 : 0 ≤ c := hc
    nlinarith
  have hG_eq (v : ι → ℝ) :
      normH G v ^ 2 = normH H v ^ 2 + c * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [normH_sq_eq_dotProduct hG, normH_sq_eq_dotProduct hH.posSemidef,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  let a1 := normH H u_next; let a2 := Real.sqrt c * ‖WithLp.toLp 2 u_next‖
  let b1 := normH H u_half; let b2 := Real.sqrt c * ‖WithLp.toLp 2 u_half‖
  have ha2 : a1 ^ 2 + a2 ^ 2 = normH G u_next ^ 2 := by
    rw [hG_eq]; simp only [a1, a2, mul_pow]; rw [Real.sq_sqrt hc]
  have hb2 : b1 ^ 2 + b2 ^ 2 = normH G u_half ^ 2 := by
    rw [hG_eq]; simp only [b1, b2, mul_pow]; rw [Real.sq_sqrt hc]
  have hab : a1 * b1 + a2 * b2 =
      normH H u_next * normH H u_half +
        c * (‖WithLp.toLp 2 u_next‖ * ‖WithLp.toLp 2 u_half‖) := by
    simp only [a1, a2, b1, b2]
    rw [show Real.sqrt c * ‖WithLp.toLp 2 u_next‖ * (Real.sqrt c * ‖WithLp.toLp 2 u_half‖) =
      (Real.sqrt c * Real.sqrt c) * (‖WithLp.toLp 2 u_next‖ * ‖WithLp.toLp 2 u_half‖) by ring,
      Real.mul_self_sqrt hc]
  have hcs : (a1 * b1 + a2 * b2) ^ 2 ≤ (normH G u_next * normH G u_half) ^ 2 := by
    rw [mul_pow, ← ha2, ← hb2]
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  have hprod : normH G u_next ^ 2 ≤ normH G u_next * normH G u_half :=
    hG_sq.trans (hab ▸ le_of_sq_le_sq hcs (mul_nonneg (normH_nonneg G u_next)
      (normH_nonneg G u_half)))
  exact (normH_nonneg G u_next).eq_or_lt.elim (· ▸ normH_nonneg G u_half)
    (le_of_mul_le_mul_left (by simpa [sq] using hprod))

private lemma normH_H2d_add_smul_sq {nx ny : ℕ} {dx dy c : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j) (hc : 0 ≤ c)
    (v : Fin nx × Fin ny → ℝ) :
    normH (H2d dx dy hx hy + c • (1 : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ)) v ^ 2 =
      normH (H2d dx dy hx hy) v ^ 2 + (c / (dx * dy)) * normL2 dx dy v ^ 2 := by
  have hG : (H2d dx dy hx hy +
      c • (1 : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ)).PosSemidef :=
    (H2d_posDef hdx hdy hhx hhy).posSemidef.add (Matrix.PosSemidef.one.smul hc)
  rw [normH_sq_eq_dotProduct hG, normH_sq_eq_dotProduct (H2d_posDef hdx hdy hhx hhy).posSemidef,
    normL2_sq_eq_dotProduct hdx.le hdy.le, Ih2d_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (mul_pos hdx hdy).ne']

/-- Sharp Stage 2 $\mathbf{H}$-norm bound on `H2d dx dy hx hy`:
$\|\mathbf{u}^{l+1}\|_H \le (\beta / \alpha)\|\mathbf{u}^{l+1/2}\|_H$. -/
theorem splitStep_stage2_normH_le {nx ny : ℕ} {dx dy dt τPara κPara : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
    (hc : 0 ≤ dt * τPara * κPara)
    {Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1) {u_half u_next : Fin nx × Fin ny → ℝ}
    (hstage2 : u_next = u_half - (dt * τPara * κPara) •
      ((H2d dx dy hx hy)⁻¹ *ᵥ (u_next - (1 / 2 : ℝ) • (Pf *ᵥ u_half + Pb *ᵥ u_half)))) :
    normH (H2d dx dy hx hy) u_next ≤
      (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) * normH (H2d dx dy hx hy) u_half := by
  have hG := splitStep_stage2_normG_le (H2d_posDef hdx hdy hhx hhy) hc hPf hPb hstage2
  have hG_sq : normH (H2d dx dy hx hy + (dt * τPara * κPara) • 1) u_next ^ 2 ≤
      normH (H2d dx dy hx hy + (dt * τPara * κPara) • 1) u_half ^ 2 :=
    pow_le_pow_left₀ (normH_nonneg _ _) hG 2
  rw [normH_H2d_add_smul_sq hdx hdy hhx hhy hc,
    normH_H2d_add_smul_sq hdx hdy hhx hhy hc] at hG_sq
  set α := alphaH2L2 hx hy hnx hny
  set β := betaH2L2 hx hy hnx hny
  set lam := dt * τPara * κPara / (dx * dy)
  have hα := alphaH2L2_pos hnx hny hhx hhy
  have hβ := betaH2L2_pos hnx hny hhx hhy
  have hαβ := alphaH2L2_le_betaH2L2 hnx hny hhx hhy
  have hlam : 0 ≤ lam := div_nonneg hc (mul_pos hdx hdy).le
  have hlo : (1 + lam * α ^ 2) * normH (H2d dx dy hx hy) u_next ^ 2 ≤
      normH (H2d dx dy hx hy) u_next ^ 2 + lam * normL2 dx dy u_next ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hα.le (normH_nonneg _ _))
      (normH_l2_equivalence hnx hny hdx hdy hhx hhy u_next).1 2
    rw [mul_pow] at h1; nlinarith
  have hhi : normH (H2d dx dy hx hy) u_half ^ 2 + lam * normL2 dx dy u_half ^ 2 ≤
      (1 + lam * β ^ 2) * normH (H2d dx dy hx hy) u_half ^ 2 := by
    have h2 := pow_le_pow_left₀ (normL2_nonneg dx dy u_half)
      (normH_l2_equivalence hnx hny hdx hdy hhx hhy u_half).2 2
    rw [mul_pow] at h2; nlinarith
  have hratio : α ^ 2 * (1 + lam * β ^ 2) ≤ β ^ 2 * (1 + lam * α ^ 2) := by
    have : α ^ 2 ≤ β ^ 2 := sq_le_sq' (by linarith) hαβ
    nlinarith
  have hcomb : (1 + lam * α ^ 2) * (α * normH (H2d dx dy hx hy) u_next) ^ 2 ≤
      (1 + lam * α ^ 2) * (β * normH (H2d dx dy hx hy) u_half) ^ 2 := by
    have hmain := hlo.trans (hG_sq.trans hhi)
    calc (1 + lam * α ^ 2) * (α * normH (H2d dx dy hx hy) u_next) ^ 2
        = α ^ 2 * ((1 + lam * α ^ 2) * normH (H2d dx dy hx hy) u_next ^ 2) := by ring
      _ ≤ α ^ 2 * ((1 + lam * β ^ 2) * normH (H2d dx dy hx hy) u_half ^ 2) :=
          mul_le_mul_of_nonneg_left hmain (sq_nonneg α)
      _ ≤ β ^ 2 * ((1 + lam * α ^ 2) * normH (H2d dx dy hx hy) u_half ^ 2) := by
          rw [← mul_assoc, ← mul_assoc (β ^ 2)]
          exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = (1 + lam * α ^ 2) * (β * normH (H2d dx dy hx hy) u_half) ^ 2 := by ring
  have hpos : 0 < 1 + lam * α ^ 2 := by positivity
  have hsq : (α * normH (H2d dx dy hx hy) u_next) ^ 2 ≤
      (β * normH (H2d dx dy hx hy) u_half) ^ 2 :=
    le_of_mul_le_mul_left hcomb hpos
  have hlin := le_of_sq_le_sq hsq (mul_nonneg hβ.le (normH_nonneg _ _))
  exact ((le_div_iff₀' hα).mpr hlin).trans_eq (by ring)

/-- Sharp Stage 2 $l_2$-norm bound on `H2d dx dy hx hy`:
$\|\mathbf{u}^{l+1}\|_{l_2} \le (\beta / \alpha)\|\mathbf{u}^{l+1/2}\|_{l_2}$. -/
theorem splitStep_stage2_normL2_le_sharp {nx ny : ℕ} {dx dy dt τPara κPara : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
    (hc : 0 ≤ dt * τPara * κPara)
    {Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1) {u_half u_next : Fin nx × Fin ny → ℝ}
    (hstage2 : u_next = u_half - (dt * τPara * κPara) •
      ((H2d dx dy hx hy)⁻¹ *ᵥ (u_next - (1 / 2 : ℝ) • (Pf *ᵥ u_half + Pb *ᵥ u_half)))) :
    normL2 dx dy u_next ≤
      (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) * normL2 dx dy u_half := by
  have hG := splitStep_stage2_normG_le (H2d_posDef hdx hdy hhx hhy) hc hPf hPb hstage2
  have hG_sq : normH (H2d dx dy hx hy + (dt * τPara * κPara) • 1) u_next ^ 2 ≤
      normH (H2d dx dy hx hy + (dt * τPara * κPara) • 1) u_half ^ 2 :=
    pow_le_pow_left₀ (normH_nonneg _ _) hG 2
  rw [normH_H2d_add_smul_sq hdx hdy hhx hhy hc,
    normH_H2d_add_smul_sq hdx hdy hhx hhy hc] at hG_sq
  set α := alphaH2L2 hx hy hnx hny
  set β := betaH2L2 hx hy hnx hny
  set lam := dt * τPara * κPara / (dx * dy)
  have hα := alphaH2L2_pos hnx hny hhx hhy
  have hβ := betaH2L2_pos hnx hny hhx hhy
  have hαβ := alphaH2L2_le_betaH2L2 hnx hny hhx hhy
  have hlam : 0 ≤ lam := div_nonneg hc (mul_pos hdx hdy).le
  have hlo : (β⁻¹ ^ 2 + lam) * normL2 dx dy u_next ^ 2 ≤
      normH (H2d dx dy hx hy) u_next ^ 2 + lam * normL2 dx dy u_next ^ 2 := by
    have h1 := pow_le_pow_left₀ (normL2_nonneg dx dy u_next)
      (normH_l2_equivalence hnx hny hdx hdy hhx hhy u_next).2 2
    have h1' : β⁻¹ ^ 2 * normL2 dx dy u_next ^ 2 ≤ normH (H2d dx dy hx hy) u_next ^ 2 := by
      rw [inv_pow, inv_mul_le_iff₀ (pow_pos hβ 2)]; rw [mul_pow] at h1; exact h1
    linarith
  have hhi : normH (H2d dx dy hx hy) u_half ^ 2 + lam * normL2 dx dy u_half ^ 2 ≤
      (α⁻¹ ^ 2 + lam) * normL2 dx dy u_half ^ 2 := by
    have h2 := pow_le_pow_left₀ (mul_nonneg hα.le (normH_nonneg _ _))
      (normH_l2_equivalence hnx hny hdx hdy hhx hhy u_half).1 2
    have h2' : normH (H2d dx dy hx hy) u_half ^ 2 ≤ α⁻¹ ^ 2 * normL2 dx dy u_half ^ 2 := by
      rw [inv_pow, le_inv_mul_iff₀ (pow_pos hα 2)]; rw [mul_pow] at h2; exact h2
    linarith
  have hratio : α ^ 2 * (α⁻¹ ^ 2 + lam) ≤ β ^ 2 * (β⁻¹ ^ 2 + lam) := by
    have h1 : α ^ 2 * α⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hα.ne', one_pow]
    have h2 : β ^ 2 * β⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hβ.ne', one_pow]
    have h3 : α ^ 2 ≤ β ^ 2 := sq_le_sq' (by linarith) hαβ
    nlinarith
  have hcomb : (β⁻¹ ^ 2 + lam) * (α * normL2 dx dy u_next) ^ 2 ≤
      (β⁻¹ ^ 2 + lam) * (β * normL2 dx dy u_half) ^ 2 := by
    have hmain := hlo.trans (hG_sq.trans hhi)
    calc (β⁻¹ ^ 2 + lam) * (α * normL2 dx dy u_next) ^ 2
        = α ^ 2 * ((β⁻¹ ^ 2 + lam) * normL2 dx dy u_next ^ 2) := by ring
      _ ≤ α ^ 2 * ((α⁻¹ ^ 2 + lam) * normL2 dx dy u_half ^ 2) :=
          mul_le_mul_of_nonneg_left hmain (sq_nonneg α)
      _ ≤ β ^ 2 * ((β⁻¹ ^ 2 + lam) * normL2 dx dy u_half ^ 2) := by
          rw [← mul_assoc, ← mul_assoc (β ^ 2)]
          exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = (β⁻¹ ^ 2 + lam) * (β * normL2 dx dy u_half) ^ 2 := by ring
  have hpos : 0 < β⁻¹ ^ 2 + lam := by positivity
  have hsq : (α * normL2 dx dy u_next) ^ 2 ≤ (β * normL2 dx dy u_half) ^ 2 :=
    le_of_mul_le_mul_left hcomb hpos
  have hlin := le_of_sq_le_sq hsq (mul_nonneg hβ.le (normL2_nonneg dx dy u_half))
  exact ((le_div_iff₀' hα).mpr hlin).trans_eq (by ring)

/-- Single-step $\mathbf{H}$-norm bound for `IsSplitStep` (`main.tex:701`). -/
theorem splitStep_singleStep_normH_le {nx ny : ℕ} {dx dy θ dt τPara κPara : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
    (hθ : 1 / 2 ≤ θ) (hdt : 0 ≤ dt) (hτ : 0 ≤ τPara) (hκ : 0 ≤ κPara)
    {Pperp Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hPerp : ∀ v : Fin nx × Fin ny → ℝ,
      v ⬝ᵥ ((H2d dx dy hx hy * Pperp + (H2d dx dy hx hy * Pperp)ᵀ) *ᵥ v) ≤ 0)
    (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1) {u_l u_half u_next : Fin nx × Fin ny → ℝ}
    (hstep : IsSplitStep (H2d dx dy hx hy) Pperp Pf Pb
      θ dt τPara κPara u_l u_half u_next 0 0) :
    normH (H2d dx dy hx hy) u_next ≤
      (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) * normH (H2d dx dy hx hy) u_l := by
  obtain ⟨h1, h2⟩ := (isSplitStep_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep
  rw [smul_zero, smul_zero, add_zero, add_zero] at h1
  have hβ := (div_pos (betaH2L2_pos hnx hny hhx hhy) (alphaH2L2_pos hnx hny hhx hhy)).le
  have hs1 := (splitStep_stage1_normH_le (H2d_posDef hdx hdy hhx hhy) hPerp hθ hdt h1).2
  have hs2 := splitStep_stage2_normH_le hnx hny hdx hdy hhx hhy (by positivity) hPf hPb h2
  exact hs2.trans (mul_le_mul_of_nonneg_left hs1 hβ)

/-- Multi-step $\mathbf{H}$-norm bound `(betaH2L2 / alphaH2L2) ^ l * normH H f`. -/
theorem splitStep_multiStep_normH_le {nx ny : ℕ} {dx dy θ τPara κPara : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
    (hθ : 1 / 2 ≤ θ) (hτ : 0 ≤ τPara) (hκ : 0 ≤ κPara)
    {Pperp Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hPerp : ∀ v : Fin nx × Fin ny → ℝ,
      v ⬝ᵥ ((H2d dx dy hx hy * Pperp + (H2d dx dy hx hy * Pperp)ᵀ) *ᵥ v) ≤ 0)
    (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1) {dt : ℕ → ℝ} (hdt : ∀ l, 0 ≤ dt l)
    {u uHalf : ℕ → Fin nx × Fin ny → ℝ} {f : Fin nx × Fin ny → ℝ} (hinit : u 0 = f)
    (hstep : ∀ l, IsSplitStep (H2d dx dy hx hy) Pperp Pf Pb
      θ (dt l) τPara κPara (u l) (uHalf l) (u (l + 1)) 0 0) :
    ∀ l : ℕ, normH (H2d dx dy hx hy) (u l) ≤
      (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) ^ l * normH (H2d dx dy hx hy) f := by
  intro l
  have hr := (div_pos (betaH2L2_pos hnx hny hhx hhy) (alphaH2L2_pos hnx hny hhx hhy)).le
  induction l with
  | zero => simp [hinit]
  | succ k ih =>
    exact (splitStep_singleStep_normH_le hnx hny hdx hdy hhx hhy hθ (hdt k) hτ hκ
      hPerp hPf hPb (hstep k)).trans
      ((mul_le_mul_of_nonneg_left ih hr).trans_eq (by rw [pow_succ', mul_assoc]))

/-- Sharp single-step $l_2$-norm bound for `IsSplitStep`
with factor `(betaH2L2 / alphaH2L2) ^ 2`. -/
theorem splitStep_singleStep_normL2_le {nx ny : ℕ} {dx dy θ dt τPara κPara : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
    (hθ : 1 / 2 ≤ θ) (hdt : 0 ≤ dt) (hτ : 0 ≤ τPara) (hκ : 0 ≤ κPara)
    {Pperp Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hPerp : ∀ v : Fin nx × Fin ny → ℝ,
      v ⬝ᵥ ((H2d dx dy hx hy * Pperp + (H2d dx dy hx hy * Pperp)ᵀ) *ᵥ v) ≤ 0)
    (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1) {u_l u_half u_next : Fin nx × Fin ny → ℝ}
    (hstep : IsSplitStep (H2d dx dy hx hy) Pperp Pf Pb
      θ dt τPara κPara u_l u_half u_next 0 0) :
    normL2 dx dy u_next ≤
      (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) ^ 2 * normL2 dx dy u_l := by
  have hα := alphaH2L2_pos hnx hny hhx hhy
  have hβ := betaH2L2_pos hnx hny hhx hhy
  have hr : 0 ≤ betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny := (div_pos hβ hα).le
  have hsH := splitStep_singleStep_normH_le hnx hny hdx hdy hhx hhy hθ hdt hτ hκ
    hPerp hPf hPb hstep
  have hL_l : normH (H2d dx dy hx hy) u_l ≤
      (alphaH2L2 hx hy hnx hny)⁻¹ * normL2 dx dy u_l :=
    (le_inv_mul_iff₀ hα).mpr (normH_l2_equivalence hnx hny hdx hdy hhx hhy u_l).1
  calc normL2 dx dy u_next
      ≤ betaH2L2 hx hy hnx hny * normH (H2d dx dy hx hy) u_next :=
        (normH_l2_equivalence hnx hny hdx hdy hhx hhy u_next).2
    _ ≤ betaH2L2 hx hy hnx hny *
        ((betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) *
          normH (H2d dx dy hx hy) u_l) :=
        mul_le_mul_of_nonneg_left hsH hβ.le
    _ ≤ betaH2L2 hx hy hnx hny *
        ((betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) *
          ((alphaH2L2 hx hy hnx hny)⁻¹ * normL2 dx dy u_l)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_l hr) hβ.le
    _ = (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) ^ 2 * normL2 dx dy u_l := by
        ring

/-- Multi-step $l_2$-norm growth bound `((betaH2L2 / alphaH2L2) ^ 2) ^ l * normL2 dx dy f`. -/
theorem splitStep_multiStep_normL2_le {nx ny : ℕ} {dx dy θ τPara κPara : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
    (hθ : 1 / 2 ≤ θ) (hτ : 0 ≤ τPara) (hκ : 0 ≤ κPara)
    {Pperp Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hPerp : ∀ v : Fin nx × Fin ny → ℝ,
      v ⬝ᵥ ((H2d dx dy hx hy * Pperp + (H2d dx dy hx hy * Pperp)ᵀ) *ᵥ v) ≤ 0)
    (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1) {dt : ℕ → ℝ} (hdt : ∀ l, 0 ≤ dt l)
    {u uHalf : ℕ → Fin nx × Fin ny → ℝ} {f : Fin nx × Fin ny → ℝ} (hinit : u 0 = f)
    (hstep : ∀ l, IsSplitStep (H2d dx dy hx hy) Pperp Pf Pb
      θ (dt l) τPara κPara (u l) (uHalf l) (u (l + 1)) 0 0) :
    ∀ l : ℕ, normL2 dx dy (u l) ≤
      ((betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) ^ 2) ^ l * normL2 dx dy f := by
  intro l
  have hr := sq_nonneg (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny)
  induction l with
  | zero => simp [hinit]
  | succ k ih =>
    calc normL2 dx dy (u (k + 1))
        ≤ (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) ^ 2 * normL2 dx dy (u k) :=
          splitStep_singleStep_normL2_le hnx hny hdx hdy hhx hhy hθ (hdt k) hτ hκ
            hPerp hPf hPb (hstep k)
      _ ≤ (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) ^ 2 *
            (((betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) ^ 2) ^ k * normL2 dx dy f) :=
          mul_le_mul_of_nonneg_left ih hr
      _ = ((betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) ^ 2) ^ (k + 1) *
            normL2 dx dy f := by
          rw [pow_succ' _ k, mul_assoc]

section EndToEndPerpPara
variable {nx ny : ℕ} {dx dy κPerp κPara τPara τx0 τx1 τx2 τy0 τy1 τy2 : ℝ}
  {hx : Fin nx → ℝ} {hy : Fin ny → ℝ}
  {Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ} {Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ}
  (hnx : 2 ≤ nx) (hny : 2 ≤ ny) (hdx : 0 < dx) (hdy : 0 < dy)
  (hκPerp : 0 ≤ κPerp) (hκPara : 0 ≤ κPara) (hτPara : 0 ≤ τPara)
  (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
  (hcompatX : IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx)
  (hcompatY : IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry)
  (hτx1 : τx1 = 1) (hτx0 : τx0 = -(1 + τx2)) (hτx2 : 0 ≤ τx2)
  (hτy1 : τy1 = -(1 / 2 : ℝ)) (hτy2 : τy2 = 1 / 2)
  (hτy0 : τy0 ≤ -(κPerp / (4 * dy)) * ((hy ⟨0, by omega⟩)⁻¹ + (hy ⟨ny - 1, by omega⟩)⁻¹))
include hnx hny hdx hdy hκPerp hκPara hτPara hhx hhy hcompatX hcompatY
  hτx1 hτx0 hτx2 hτy1 hτy2 hτy0

/-- End-to-end semi-discrete stability (Theorem 3.4, `theo:semi-discrete_stability`,
`main.tex:607-616`) chaining `perpMat` and `paraMat`. -/
theorem semiDiscrete_perp_para_stability
    {Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1)
    {u : ℝ → Fin nx × Fin ny → ℝ} {f : Fin nx × Fin ny → ℝ} (hinit : u 0 = f)
    (hode : ∀ t ≥ 0, HasDerivAt u (perpMat dx dy hx hy (by omega) (by omega)
      Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 *ᵥ u t +
      paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u t) t) :
    ∀ t ≥ 0, normH (H2d dx dy hx hy) (u t) ≤ normH (H2d dx dy hx hy) f :=
  theo_semiDiscrete_stability (H2d_posDef hdx hdy hhx hhy)
    (perpMat_H_dissipative_sharp hnx hny hdx hdy hκPerp hhx hhy hcompatX hcompatY
      hτx1 hτx0 hτx2 hτy1 hτy2 hτy0)
    (paraMat_H_dissipative (H2d_posDef hdx hdy hhx hhy) hτPara hκPara hPf hPb) hinit hode

/-- End-to-end semi-discrete stability (Theorem 3.4 + Lemma 3.2) from `PiF * σf`, `PiB * σb`. -/
theorem semiDiscrete_perp_para_stability_of_proj
    {Pf Pb PiF PiB : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    {σf σb : Equiv.Perm (Fin nx × Fin ny)}
    (hPf : Pf = PiF * σf.permMatrix ℝ) (hPb : Pb = PiB * σb.permMatrix ℝ)
    (hPiF : ‖PiF‖ ≤ 1) (hPiB : ‖PiB‖ ≤ 1)
    {u : ℝ → Fin nx × Fin ny → ℝ} {f : Fin nx × Fin ny → ℝ} (hinit : u 0 = f)
    (hode : ∀ t ≥ 0, HasDerivAt u (perpMat dx dy hx hy (by omega) (by omega)
      Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 *ᵥ u t +
      paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u t) t) :
    ∀ t ≥ 0, normH (H2d dx dy hx hy) (u t) ≤ normH (H2d dx dy hx hy) f :=
  let ⟨hPf_le, hPb_le⟩ := parallelOp_l2_opNorm_le_one hPf hPb hPiF hPiB
  semiDiscrete_perp_para_stability hnx hny hdx hdy hκPerp hκPara hτPara hhx hhy
    hcompatX hcompatY hτx1 hτx0 hτx2 hτy1 hτy2 hτy0 hPf_le hPb_le hinit hode

/-- End-to-end backward Euler stability chaining `perpMat` and `paraMat`. -/
theorem fullyDiscrete_perp_para_stability
    {Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1)
    {dt : ℕ → ℝ} (hdt : ∀ l, 0 < dt l) {u : ℕ → Fin nx × Fin ny → ℝ} {f : Fin nx × Fin ny → ℝ}
    (hinit : u 0 = f)
    (hstep : ∀ l, u (l + 1) - u l = dt l •
      (perpMat dx dy hx hy (by omega) (by omega) Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 *ᵥ
          u (l + 1) + paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u (l + 1))) :
    (∀ l, normH (H2d dx dy hx hy) (u (l + 1)) ≤ normH (H2d dx dy hx hy) (u l)) ∧
      (∀ l, normH (H2d dx dy hx hy) (u l) ≤ normH (H2d dx dy hx hy) f) :=
  theo_fullyDiscrete_stability (H2d_posDef hdx hdy hhx hhy)
    (perpMat_H_dissipative_sharp hnx hny hdx hdy hκPerp hhx hhy hcompatX hcompatY
      hτx1 hτx0 hτx2 hτy1 hτy2 hτy0)
    (paraMat_H_dissipative (H2d_posDef hdx hdy hhx hhy) hτPara hκPara hPf hPb) hdt hinit hstep

/-- End-to-end backward Euler stability from `PiF * σf` and `PiB * σb` via Lemma 3.2. -/
theorem fullyDiscrete_perp_para_stability_of_proj
    {Pf Pb PiF PiB : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    {σf σb : Equiv.Perm (Fin nx × Fin ny)}
    (hPf : Pf = PiF * σf.permMatrix ℝ) (hPb : Pb = PiB * σb.permMatrix ℝ)
    (hPiF : ‖PiF‖ ≤ 1) (hPiB : ‖PiB‖ ≤ 1)
    {dt : ℕ → ℝ} (hdt : ∀ l, 0 < dt l) {u : ℕ → Fin nx × Fin ny → ℝ} {f : Fin nx × Fin ny → ℝ}
    (hinit : u 0 = f)
    (hstep : ∀ l, u (l + 1) - u l = dt l •
      (perpMat dx dy hx hy (by omega) (by omega) Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 *ᵥ
          u (l + 1) + paraMat (H2d dx dy hx hy) τPara κPara Pf Pb *ᵥ u (l + 1))) :
    (∀ l, normH (H2d dx dy hx hy) (u (l + 1)) ≤ normH (H2d dx dy hx hy) (u l)) ∧
      (∀ l, normH (H2d dx dy hx hy) (u l) ≤ normH (H2d dx dy hx hy) f) :=
  let ⟨hPf_le, hPb_le⟩ := parallelOp_l2_opNorm_le_one hPf hPb hPiF hPiB
  fullyDiscrete_perp_para_stability hnx hny hdx hdy hκPerp hκPara hτPara hhx hhy
    hcompatX hcompatY hτx1 hτx0 hτx2 hτy1 hτy2 hτy0 hPf_le hPb_le hdt hinit hstep

/-- End-to-end single-step split-scheme $l_2$ bound chaining `perpMat` and Lemma 3.2. -/
theorem splitStep_singleStep_perpMat_normL2_le {θ dt : ℝ} (hθ : 1 / 2 ≤ θ) (hdt : 0 ≤ dt)
    {Pf Pb PiF PiB : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    {σf σb : Equiv.Perm (Fin nx × Fin ny)}
    (hPf : Pf = PiF * σf.permMatrix ℝ) (hPb : Pb = PiB * σb.permMatrix ℝ)
    (hPiF : ‖PiF‖ ≤ 1) (hPiB : ‖PiB‖ ≤ 1) {u_l u_half u_next : Fin nx × Fin ny → ℝ}
    (hstep : IsSplitStep (H2d dx dy hx hy) (perpMat dx dy hx hy (by omega) (by omega)
      Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2) Pf Pb θ dt τPara κPara u_l u_half u_next 0 0) :
    normL2 dx dy u_next ≤ (betaH2L2 hx hy (by omega) (by omega) /
      alphaH2L2 hx hy (by omega) (by omega)) ^ 2 * normL2 dx dy u_l := by
  obtain ⟨hPf_le, hPb_le⟩ := parallelOp_l2_opNorm_le_one hPf hPb hPiF hPiB
  exact splitStep_singleStep_normL2_le (by omega) (by omega) hdx hdy hhx hhy hθ hdt
    hτPara hκPara
    (perpMat_H_dissipative_sharp hnx hny hdx hdy hκPerp hhx hhy hcompatX hcompatY
      hτx1 hτx0 hτx2 hτy1 hτy2 hτy0) hPf_le hPb_le hstep

end EndToEndPerpPara

/-- Grid-aligned reduction (`main.tex:710-714`): `u_next = u_half` when `Pf = 1`, `Pb = 1`. -/
theorem splitStep_aligned_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (Pperp : Matrix ι ι ℝ) {θ dt τPara κPara : ℝ}
    (hc : 0 ≤ dt * τPara * κPara) {u_l u_half u_next F_l F_half : ι → ℝ}
    (hstep : IsSplitStep H Pperp (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)
      θ dt τPara κPara u_l u_half u_next F_l F_half) : u_next = u_half := by
  have h2 := (isSplitStep_stage2_iff u_half u_next).mp
    ((isSplitStep_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep).2
  have h2' : ((1 : Matrix ι ι ℝ) + (dt * τPara * κPara) • H⁻¹) *ᵥ u_next =
      ((1 : Matrix ι ι ℝ) + (dt * τPara * κPara) • H⁻¹) *ᵥ u_half := by
    rw [h2, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← two_smul ℝ u_half, Matrix.mulVec_smul, smul_smul]
    congr 1; congr 1; ring
  exact Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_one_add_smul_inv hH hc) h2'

/-- Stage 1 identity when `Pperp = 0` (`main.tex:637`):
`u_half = u_l + (θ * dt) • F_l + ((1 - θ) * dt) • F_half`. -/
theorem splitStep_kappaPerp_zero_stage1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pf Pb : Matrix ι ι ℝ} {θ dt τPara κPara : ℝ}
    {u_l u_half u_next F_l F_half : ι → ℝ}
    (hstep : IsSplitStep H (0 : Matrix ι ι ℝ) Pf Pb θ dt τPara κPara
      u_l u_half u_next F_l F_half) :
    u_half = u_l + (θ * dt) • F_l + ((1 - θ) * dt) • F_half := by
  simpa using ((isSplitStep_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep).1

/-- Asymptotic-preserving limit of `IsSplitStep` at $\kappa_\perp = 0$
as $\tau_\parallel \to \infty$
(`main.tex:637-644`): `u_next → (1 / 2) • (Pf *ᵥ u_half + Pb *ᵥ u_half)`. -/
theorem splitStep_kappaPerp_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pf Pb : Matrix ι ι ℝ} (hH : H.PosDef) {θ dt κPara : ℝ} (hdt : 0 < dt) (hκ : 0 < κPara)
    {u_l u_half F_l F_half : ι → ℝ} {u_next : ℝ → ι → ℝ}
    (hstep : ∀ τPara : ℝ, 0 ≤ τPara →
      IsSplitStep H (0 : Matrix ι ι ℝ) Pf Pb θ dt τPara κPara
        u_l u_half (u_next τPara) F_l F_half) :
    u_half = u_l + (θ * dt) • F_l + ((1 - θ) * dt) • F_half ∧
      Filter.Tendsto u_next Filter.atTop (𝓝 ((1 / 2 : ℝ) • (Pf *ᵥ u_half + Pb *ᵥ u_half))) := by
  refine ⟨splitStep_kappaPerp_zero_stage1 (hstep 0 le_rfl), ?_⟩
  let w : ι → ℝ := (1 / 2 : ℝ) • (Pf *ᵥ u_half + Pb *ᵥ u_half)
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ hH.det_pos.ne'.isUnit
  have hbound : ∀ τ : ℝ, 0 < τ →
      ‖u_next τ - w‖ ≤ (dt * τ * κPara)⁻¹ * ‖WithLp.toLp 2 (H *ᵥ (u_half - w))‖ := by
    intro τ hτ
    have h2 := ((isSplitStep_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hstep τ hτ.le)).2
    have hGeq : (H + (dt * τ * κPara) • (1 : Matrix ι ι ℝ)) *ᵥ (u_next τ - w) =
        H *ᵥ (u_half - w) := by
      have hmul := congr_arg (H *ᵥ ·) h2
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hHinv,
        Matrix.one_mulVec] at hmul
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i; have hi := congr_fun hmul i
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    let d := u_next τ - w
    have hdot := congr_arg (d ⬝ᵥ ·) hGeq
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hdot
    have hdH : 0 ≤ d ⬝ᵥ (H *ᵥ d) := hH.posSemidef.dotProduct_mulVec_nonneg d
    have hdrhs : d ⬝ᵥ (H *ᵥ (u_half - w)) ≤
        ‖WithLp.toLp 2 d‖ * ‖WithLp.toLp 2 (H *ᵥ (u_half - w))‖ := by
      rw [show d ⬝ᵥ (H *ᵥ (u_half - w)) =
          ⟪WithLp.toLp 2 d, WithLp.toLp 2 (H *ᵥ (u_half - w))⟫ from by
        simpa using (Matrix.inner_toEuclideanCLM (1 : Matrix ι ι ℝ) _ _).symm]
      exact real_inner_le_norm _ _
    have hd_sq : d ⬝ᵥ d = ‖WithLp.toLp 2 d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have hc : 0 < dt * τ * κPara := by positivity
    have hnorm_euc : ‖WithLp.toLp 2 d‖ ≤
        (dt * τ * κPara)⁻¹ * ‖WithLp.toLp 2 (H *ᵥ (u_half - w))‖ := by
      by_cases hd0 : ‖WithLp.toLp 2 d‖ = 0
      · rw [hd0]; positivity
      · have hd_pos : 0 < ‖WithLp.toLp 2 d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
        have hmul_le : (dt * τ * κPara) * ‖WithLp.toLp 2 d‖ ^ 2 ≤
            ‖WithLp.toLp 2 d‖ * ‖WithLp.toLp 2 (H *ᵥ (u_half - w))‖ := by
          rw [← hd_sq]; linarith
        rw [sq, ← mul_assoc] at hmul_le
        have h1 : (dt * τ * κPara) * ‖WithLp.toLp 2 d‖ ≤ ‖WithLp.toLp 2 (H *ᵥ (u_half - w))‖ :=
          le_of_mul_le_mul_right (hmul_le.trans_eq (mul_comm _ _)) hd_pos
        exact (le_inv_mul_iff₀ hc).mpr h1
    have hpi_le : ‖d‖ ≤ ‖WithLp.toLp 2 d‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 d))).2 fun i ↦ ?_
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq] using Finset.single_le_sum (f := fun j ↦ d j ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact hpi_le.trans hnorm_euc
  have hlin : Filter.Tendsto (fun τ : ℝ ↦ dt * τ * κPara) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.const_mul_atTop hdt).atTop_mul_const hκ
  have hzero : Filter.Tendsto (fun τ : ℝ ↦
      (dt * τ * κPara)⁻¹ * ‖WithLp.toLp 2 (H *ᵥ (u_half - w))‖) Filter.atTop (𝓝 0) := by
    simpa using hlin.inv_tendsto_atTop.mul_const ‖WithLp.toLp 2 (H *ᵥ (u_half - w))‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun τ hτ ↦ hbound τ (by linarith)⟩)

/-- Non-vacuity witness for `splitStep_singleStep_perpMat_normL2_le` on the `3×2` `sbp21` grid
with Crank–Nicolson $\theta = 1 / 2$, `H2d`, and `F_l = 0, F_half = 0`. -/
theorem exists_splitStep_sbp21_witness :
    ∃ (dx dy θ dt κPerp κPara τPara τx0 τx1 τx2 τy0 τy1 τy2 : ℝ)
      (hx : Fin 3 → ℝ) (hy : Fin 2 → ℝ) (Dx Dxx Mx Rx : Matrix (Fin 3) (Fin 3) ℝ)
      (Dy Dyy My Ry : Matrix (Fin 2) (Fin 2) ℝ)
      (Pf Pb PiF PiB : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ)
      (σf σb : Equiv.Perm (Fin 3 × Fin 2)) (u_l u_half u_next : Fin 3 × Fin 2 → ℝ),
      0 < dx ∧ 0 < dy ∧ θ = 1 / 2 ∧ 0 < dt ∧ 0 < κPerp ∧ 0 < κPara ∧ 0 < τPara ∧
      (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx ∧
      IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry ∧
      τx1 = 1 ∧ τx0 = -(1 + τx2) ∧ 0 ≤ τx2 ∧ τy1 = -(1 / 2 : ℝ) ∧ τy2 = 1 / 2 ∧
      τy0 ≤ -(κPerp / (4 * dy)) * ((hy ⟨0, by decide⟩)⁻¹ + (hy ⟨1, by decide⟩)⁻¹) ∧
      Pf = PiF * σf.permMatrix ℝ ∧ Pb = PiB * σb.permMatrix ℝ ∧ ‖PiF‖ ≤ 1 ∧ ‖PiB‖ ≤ 1 ∧
      σf ≠ 1 ∧ u_l ≠ 0 ∧
      alphaH2L2 hx hy (by decide) (by decide) < betaH2L2 hx hy (by decide) (by decide) ∧
      IsSplitStep (H2d dx dy hx hy) (perpMat dx dy hx hy (by decide) (by decide)
        Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2) Pf Pb θ dt τPara κPara u_l u_half u_next 0 0 ∧
      normL2 dx dy u_next ≤ (betaH2L2 hx hy (by decide) (by decide) /
        alphaH2L2 hx hy (by decide) (by decide)) ^ 2 * normL2 dx dy u_l := by
  let hx : Fin 3 → ℝ := fun i ↦ if i.1 = 0 ∨ i.1 = 2 then 1 / 2 else 1
  let hy : Fin 2 → ℝ := fun _ ↦ 1 / 2; let Dx := sbp21Diff 3 0 1; let Dy := sbp21Diff 2 0 1
  let Dxx := compatibleSecondDerivOp (fun i ↦ (1 / 2 : ℝ) * hx i) (fun _ ↦ 1) Dx 0
  let Dyy := compatibleSecondDerivOp (fun j ↦ (1 : ℝ) * hy j) (fun _ ↦ 1) Dy 0
  let H := H2d (1 / 2) 1 hx hy
  let Pperp := perpMat (1 / 2) 1 hx hy (by decide) (by decide) Dx Dxx Dy Dyy 1 (-1) 1 (-1)
    (-(1 / 2)) (1 / 2)
  let σf : Equiv.Perm (Fin 3 × Fin 2) := Equiv.swap (0, 0) (2, 0)
  let I : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ := 1
  let Pf := I * σf.permMatrix ℝ; let Pb := I * (1 : Equiv.Perm (Fin 3 × Fin 2)).permMatrix ℝ
  let u_l : Fin 3 × Fin 2 → ℝ := fun p ↦ if p = (1, 0) then 1 else 0
  let u_half := ((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) - ((1 / 2 : ℝ) * 1) • Pperp)⁻¹ *ᵥ
    (((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) + ((1 - 1 / 2 : ℝ) * 1) • Pperp) *ᵥ u_l)
  let u_next := ((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) + (1 * 1 * 1 : ℝ) • H⁻¹)⁻¹ *ᵥ
    (u_half + ((1 / 2 : ℝ) * 1 * 1 * 1) • (H⁻¹ *ᵥ (Pf *ᵥ u_half + Pb *ᵥ u_half)))
  have hhx : ∀ i, 0 < hx i := fun i ↦ by fin_cases i <;> norm_num [hx]
  have hhy : ∀ j, 0 < hy j := fun _ ↦ by norm_num [hy]
  have mkC {m : ℕ} {c : ℝ} {h : Fin m → ℝ} {D : Matrix (Fin m) (Fin m) ℝ} (hc : 0 < c)
      (hh : ∀ i, 0 < h i) := isCompatibleSecondDerivSBP_compatibleSecondDerivOp
    (hx := fun i ↦ c * h i) (κ := fun _ ↦ 1) (Dx := D) (R := 0)
    (fun i ↦ mul_pos hc (hh i)) (fun _ ↦ zero_le_one) Matrix.PosSemidef.zero
  have hcx := mkC (c := 1 / 2) (D := Dx) (by norm_num) hhx; have hcy := mkC (D := Dy) one_pos hhy
  have hτy0 : (-1 : ℝ) ≤ -(1 / (4 * 1)) * ((hy ⟨0, by decide⟩)⁻¹ + (hy ⟨1, by decide⟩)⁻¹) := by
    norm_num [hy]
  have hH : H.PosDef := H2d_posDef (by norm_num) one_pos hhx hhy
  have hPerp := perpMat_H_dissipative_sharp (τx0 := -1) (τx2 := 0) (by decide : 2 ≤ 3)
    (by decide : 2 ≤ 2) (by norm_num) one_pos zero_le_one hhx hhy hcx hcy rfl (by norm_num) le_rfl
    rfl rfl hτy0
  have hαβ : alphaH2L2 hx hy (by decide) (by decide) < betaH2L2 hx hy (by decide) (by decide) := by
    have hp := minWeight2D_pos (by decide) (by decide) hhx hhy; rw [alphaH2L2_def, betaH2L2_def]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hp) (Real.sqrt_lt_sqrt hp.le (lt_of_le_of_lt
      ((minWeight2D_le hx hy (by decide) (by decide) 0 0).trans_eq (by norm_num [hx, hy]))
      (lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2)
        ((le_maxWeight2D hx hy (by decide) (by decide) 1 0).trans_eq' (by norm_num [hx, hy])))))
  have hu1 : IsUnit ((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) -
      ((1 / 2 : ℝ) * 1) • Pperp) :=
    isUnit_one_sub_smul hH hPerp (by norm_num)
  have hu2 : IsUnit ((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) + (1 * 1 * 1 : ℝ) • H⁻¹) :=
    isUnit_one_add_smul_inv hH (by norm_num)
  have hst1 : ((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) - ((1 / 2 : ℝ) * 1) • Pperp) *ᵥ
      u_half =
      ((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) + ((1 - 1 / 2 : ℝ) * 1) • Pperp) *ᵥ u_l +
        ((1 / 2 : ℝ) * 1) • (0 : Fin 3 × Fin 2 → ℝ) +
        ((1 - 1 / 2 : ℝ) * 1) • (0 : Fin 3 × Fin 2 → ℝ) := by
    simp only [u_half, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu1), Matrix.one_mul,
      smul_zero, add_zero]
  have hst2 : ((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) + (1 * 1 * 1 : ℝ) • H⁻¹) *ᵥ
      u_next = u_half + ((1 / 2 : ℝ) * 1 * 1 * 1) • (H⁻¹ *ᵥ (Pf *ᵥ u_half + Pb *ᵥ u_half)) := by
    simp only [u_next, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2), Matrix.one_mulVec]
  have hstep : IsSplitStep H Pperp Pf Pb (1 / 2) 1 1 1 u_l u_half u_next 0 0 :=
    (isSplitStep_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hst1, (isSplitStep_stage2_iff u_half u_next).mpr hst2⟩
  exact ⟨1 / 2, 1, 1 / 2, 1, 1, 1, 1, -1, 1, 0, -1, -(1 / 2), 1 / 2, hx, hy, Dx, Dxx, _, 0,
    Dy, Dyy, _, 0, Pf, Pb, 1, 1, σf, 1, u_l, u_half, u_next, by norm_num, one_pos, rfl, one_pos,
    one_pos, one_pos, one_pos, hhx, hhy, hcx, hcy, rfl, by norm_num, le_rfl, rfl, rfl, hτy0, rfl,
    rfl, by simp, by simp,
    fun h ↦ by simpa [σf] using congr_fun (congr_arg DFunLike.coe h) (0, 0),
    fun h ↦ by simpa [u_l] using congr_fun h ((1, 0) : Fin 3 × Fin 2),
    hαβ, hstep, splitStep_singleStep_perpMat_normL2_le (by decide : 2 ≤ 3) (by decide : 2 ≤ 2)
      (by norm_num) one_pos zero_le_one zero_le_one zero_le_one hhx hhy hcx hcy rfl (by norm_num)
      le_rfl rfl rfl hτy0 le_rfl zero_le_one rfl rfl (by simp [I]) (by simp [I]) hstep⟩

end FullyDiscreteStability

end Papers.arxiv_2306_00423
