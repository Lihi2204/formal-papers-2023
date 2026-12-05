module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, "An efficient
   two-grid fourth-order compact difference scheme with variable-step BDF2 method for the
   semilinear parabolic equation", arXiv:2310.09599, https://arxiv.org/abs/2310.09599, DOI:
   https://doi.org/10.1051/m2an/2024008. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09599.LagrangeInterp
public import Papers.arxiv_2310_09599.TwoGridInterp

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Tactic

/-!
# Variable-Step Two-Grid Fine-Grid Scheme (`arXiv:2310.09599`, Section 4)

Second half of Section 4 of Zhang and Fu (`arXiv:2310.09599`, DOI `10.1051/m2an/2024008`) for the
Dirichlet semilinear parabolic problem:

- `dirichlet_fine_unique_solva`: existence and global uniqueness of the linearized fine-grid scheme
  `\eqref{sch:fine_equ1}` under `4 \sqrt{3} K_f \tau \le 1`.
- `thm_conver_fine`, `thm_conver_fine_wellposed`, `thm_conver_fine_asymptotic`: fine-grid
  `O(\tau^2 + h^4 + H^7)` error estimate (`thm:Conver_Fine`), end-to-end two-grid well-posedness,
  and asymptotic `o(H^{1/2})` smallness verification.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_09599

open NumericalAnalysis NumericalAnalysis.VariableBDF2
open scoped BigOperators InnerProductSpace

/-! ### 3. Unique Solvability of the Linearized Fine-Grid Scheme (`\eqref{sch:fine_equ1}`) -/

section FineSolvability

variable {Nx Ny : ℕ}

private lemma normH_le_mul_of_abs_le {hx hy L : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (hL : 0 ≤ L)
    {w q : GridFun Nx Ny} (h : ∀ p, |q p| ≤ L * |w p|) :
    normH hx hy q ≤ L * normH hx hy w := by
  rw [normH_def, normH_def, ← Real.sqrt_sq hL, ← Real.sqrt_mul (sq_nonneg L)]
  refine Real.sqrt_le_sqrt ?_
  rw [innerH_def, innerH_def]
  calc hx * hy * ∑ p : Fin (Nx - 1) × Fin (Ny - 1), q (iIdx p.1, iIdx p.2) * q (iIdx p.1, iIdx p.2)
      ≤ hx * hy * ∑ p : Fin (Nx - 1) × Fin (Ny - 1),
          L ^ 2 * (w (iIdx p.1, iIdx p.2) * w (iIdx p.1, iIdx p.2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (mul_nonneg hhx hhy)
        have hsq : q (iIdx p.1, iIdx p.2) ^ 2 ≤ (L * |w (iIdx p.1, iIdx p.2)|) ^ 2 := by
          rw [← sq_abs (q _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (h (iIdx p.1, iIdx p.2)) 2
        rw [mul_pow, sq_abs, sq (q _), sq (w _)] at hsq
        exact hsq
    _ = L ^ 2 * (hx * hy * ∑ p : Fin (Nx - 1) × Fin (Ny - 1),
          w (iIdx p.1, iIdx p.2) * w (iIdx p.1, iIdx p.2)) := by
        rw [← Finset.mul_sum]; ring

private lemma normH_le_of_abs_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    {w q : GridFun Nx Ny} (h : ∀ p, |q p| ≤ |w p|) :
    normH hx hy q ≤ normH hx hy w := by
  simpa using normH_le_mul_of_abs_le hhx hhy zero_le_one (fun p ↦ by simpa using h p)

private lemma bdf2Kernel_zero_ge_inv_tau {t τ : ℕ → ℝ} {N n : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) (hn : n ∈ Finset.Icc 1 N) :
    1 / τ n ≤ bdf2Kernel τ n 0 := by
  have hnIcc := Finset.mem_Icc.mp hn
  have hτn : 0 < τ n := hmesh.tau_pos hn
  by_cases hn1 : n = 1
  · subst hn1; rw [bdf2Kernel_one_zero]
  · have hn2 : 2 ≤ n := by omega
    have hτp : 0 < τ (n - 1) := hmesh.tau_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hr : 0 < stepRatio τ n := stepRatio_pos hn2 hτn hτp
    rw [bdf2Kernel_zero τ n, div_le_div_iff₀ hτn (mul_pos hτn (by linarith))]
    nlinarith

private lemma bdf2Diff_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) {w₁ w₂ : ℕ → E} {n : ℕ} (h : ∀ k ≤ n, w₁ k = w₂ k) :
    bdf2Diff τ w₁ n = bdf2Diff τ w₂ n := by
  rw [bdf2Diff_def, bdf2Diff_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkIcc := Finset.mem_Icc.mp hk
  rw [h k hkIcc.2, h (k - 1) (by omega)]

private lemma bdf2Diff_split_top {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (uPrev : ℕ → E) (uNew : E) {n : ℕ} (hn : 1 ≤ n) :
    bdf2Diff τ (fun k ↦ if k = n then uNew else uPrev k) n =
      bdf2Kernel τ n 0 • uNew -
        (if n = 1 then bdf2Kernel τ 1 0 • uPrev 0
         else (bdf2Kernel τ n 0 - bdf2Kernel τ n 1) • uPrev (n - 1) +
           bdf2Kernel τ n 1 • uPrev (n - 2)) := by
  by_cases hn1 : n = 1
  · subst hn1; rw [bdf2Diff_one, bdf2Kernel_one_zero]; simp [smul_sub]
  · have hn2 : 2 ≤ n := by omega
    rw [bdf2Diff_of_two_le τ _ hn2]
    have h1 : n - 1 ≠ n := by omega
    have h2 : n - 2 ≠ n := by omega
    simp only [↓reduceIte, h1, h2, hn1, smul_sub, sub_smul]; abel

private lemma bdf2Diff_of_zero_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) {w : ℕ → E} {n : ℕ} (hn : 1 ≤ n) (hz : ∀ k < n, w k = 0) :
    bdf2Diff τ w n = bdf2Kernel τ n 0 • w n := by
  by_cases hn1 : n = 1
  · subst hn1; rw [bdf2Diff_one, bdf2Kernel_one_zero, hz 0 (by omega), sub_zero]
  · have hn2 : 2 ≤ n := by omega
    rw [bdf2Diff_of_two_le τ w hn2, hz (n - 1) (by omega), hz (n - 2) (by omega)]
    simp

private lemma continuous_discreteL2_apply {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)] (p : ι) :
    Continuous (fun u : DiscreteL2Space ι w ↦ u p) := by
  have h : (fun u : DiscreteL2Space ι w ↦ u p) =
      fun u ↦ (Real.sqrt w)⁻¹ * DiscreteL2Space.euclideanEquiv u p := by
    ext u
    rw [DiscreteL2Space.euclideanEquiv_apply,
      inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr Fact.out)]
  rw [h]
  exact continuous_const.mul ((PiLp.continuous_apply 2 _ p).comp
    DiscreteL2Space.euclideanEquiv.continuous)

private lemma continuous_discreteL2_of_apply {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {F : DiscreteL2Space ι w → DiscreteL2Space ι w}
    (hF : ∀ p, Continuous (fun u ↦ F u p)) : Continuous F := by
  have h : F = fun u ↦ DiscreteL2Space.euclideanEquiv.symm
      (WithLp.toLp 2 fun p ↦ Real.sqrt w * F u p) := by
    ext u p
    rw [DiscreteL2Space.euclideanEquiv_symm_apply]
    exact (inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr Fact.out) _).symm
  rw [h]
  exact DiscreteL2Space.euclideanEquiv.symm.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ continuous_const.mul (hF p)))

private lemma continuous_fromInteriorL2_apply {hx hy : ℝ} [Fact (0 < hx * hy)]
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun u : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy) ↦
      fromInteriorL2 hx hy u p) := by
  simp only [fromInteriorL2_apply]; split_ifs
  · exact continuous_discreteL2_apply _
  · exact continuous_const

private lemma continuous_compactX_apply {α : Type*} [TopologicalSpace α]
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ compactX (F a) p) := by
  simp only [compactX_apply]; split_ifs
  · exact (((hF _).add (continuous_const.mul (hF _))).add (hF _)).div_const _
  · exact hF p

private lemma continuous_compactY_apply {α : Type*} [TopologicalSpace α]
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ compactY (F a) p) := by
  simp only [compactY_apply]; split_ifs
  · exact (((hF _).add (continuous_const.mul (hF _))).add (hF _)).div_const _
  · exact hF p

private lemma continuous_compactOp_apply {α : Type*} [TopologicalSpace α]
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ compactOp (F a) p) := by
  simp only [compactOp_apply]
  exact continuous_compactX_apply (continuous_compactY_apply hF) p

private lemma continuous_diff2X_apply {α : Type*} [TopologicalSpace α] {hx : ℝ}
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ diff2X hx (F a) p) := by
  simp only [diff2X_apply]; split_ifs
  · exact (((hF _).sub (continuous_const.mul (hF _))).add (hF _)).div_const _
  · exact continuous_const

private lemma continuous_diff2Y_apply {α : Type*} [TopologicalSpace α] {hy : ℝ}
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ diff2Y hy (F a) p) := by
  simp only [diff2Y_apply]; split_ifs
  · exact (((hF _).sub (continuous_const.mul (hF _))).add (hF _)).div_const _
  · exact continuous_const

private lemma continuous_compactLaplacian_apply {α : Type*} [TopologicalSpace α] {hx hy : ℝ}
    {F : α → GridFun Nx Ny} (hF : ∀ p, Continuous (fun a ↦ F a p))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    Continuous (fun a ↦ compactLaplacian hx hy (F a) p) := by
  simp only [compactLaplacian_apply]
  exact (continuous_compactX_apply (continuous_diff2Y_apply hF) p).add
    (continuous_compactY_apply (continuous_diff2X_apply hF) p)

private lemma innerH_compactOp_mul_le {hx hy Kf : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (hKf : 0 ≤ Kf)
    {a w : GridFun Nx Ny} (ha : ∀ p, |a p| ≤ Kf) (hw : IsZeroBoundary w) :
    innerH hx hy (compactOp (fun p ↦ a p * w p)) w ≤ Real.sqrt 3 * Kf * normA hx hy w ^ 2 := by
  have hqw_zb : IsZeroBoundary (fun p ↦ a p * w p) := (isZeroBoundary_iff _).mpr fun p hp ↦ by
    simp [isZeroBoundary_apply hw p hp]
  have hqw_norm : normH hx hy (fun p ↦ a p * w p) ≤ Kf * normH hx hy w :=
    normH_le_mul_of_abs_le hhx hhy hKf fun p ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha p) (abs_nonneg _)
  have hna : 0 ≤ normA hx hy w := normA_nonneg hx hy w
  calc innerH hx hy (compactOp (fun p ↦ a p * w p)) w
      ≤ |innerH hx hy (compactOp (fun p ↦ a p * w p)) w| := le_abs_self _
    _ ≤ normA hx hy (fun p ↦ a p * w p) * normA hx hy w :=
        innerH_compactOp_le hhx hhy hqw_zb hw
    _ ≤ normH hx hy (fun p ↦ a p * w p) * normA hx hy w :=
        mul_le_mul_of_nonneg_right (normA_le_normH hhx hhy hqw_zb) hna
    _ ≤ (Kf * normH hx hy w) * normA hx hy w := mul_le_mul_of_nonneg_right hqw_norm hna
    _ ≤ (Kf * (Real.sqrt 3 * normA hx hy w)) * normA hx hy w := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (normH_le_sqrt_three_mul_normA hhx hhy hw) hKf) hna
    _ = Real.sqrt 3 * Kf * normA hx hy w ^ 2 := by ring

private lemma exists_dirichlet_fine_step {Lx Ly T c m M δ Kf : ℝ} {Nx Ny Mx My N n : ℕ}
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    {bdry : ℕ → GridFun (Mx * Nx) (My * Ny)} {uH : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (hN : 1 ≤ N) (hn : n ∈ Finset.Icc 1 N)
    (hmesh : IsTimeMesh t τ N T) (hKf : 0 ≤ Kf) (hf : HasLocalC2Bound f m M δ Kf)
    (hstep : 4 * Real.sqrt 3 * Kf * maxStep τ N ≤ 1)
    (huH_mem : ∀ p, interp2D Nx Ny Mx My (uH n) p ∈ Set.Icc (m - δ) (M + δ))
    (uPrev : ℕ → GridFun (Mx * Nx) (My * Ny)) :
    ∃ uNew : GridFun (Mx * Nx) (My * Ny),
      (∀ p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1),
        (p.1.1 = 0 ∨ p.1.1 = Mx * Nx ∨ p.2.1 = 0 ∨ p.2.1 = My * Ny) → uNew p = bdry n p) ∧
      ∀ p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1),
        let q := (iIdx p.1, iIdx p.2)
        bdf2Diff τ (fun k ↦ compactOp (if k = n then uNew else uPrev k)) n q -
            c * compactLaplacian (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) uNew q =
          compactOp (dirichletNewtonF f (interp2D Nx Ny Mx My (uH n)) uNew) q +
            compactOp (sampleGrid Lx Ly (Mx * Nx) (My * Ny) (fun x y ↦ g x y (t n))) q := by
  set hx := gridStep Lx (Mx * Nx)
  set hy := gridStep Ly (My * Ny)
  have hhx : 0 < hx := gridStep_pos hLx (by nlinarith)
  have hhy : 0 < hy := gridStep_pos hLy (by nlinarith)
  have hτmax : 0 < maxStep τ N := maxStep_pos hmesh hN
  have hτn : 0 < τ n := hmesh.tau_pos hn
  set b0 := bdf2Kernel τ n 0
  have hb0_ge : 1 / maxStep τ N ≤ b0 :=
    (one_div_le_one_div_of_le hτn (tau_le_maxStep hn)).trans (bdf2Kernel_zero_ge_inv_tau hmesh hn)
  have hb0_pos : 0 < b0 := lt_of_lt_of_le (one_div_pos.mpr hτmax) hb0_ge
  have h4Kf_le : 4 * Real.sqrt 3 * Kf ≤ b0 := ((le_div_iff₀ hτmax).mpr hstep).trans hb0_ge
  have hcoerc_pos : 0 < (b0 - Real.sqrt 3 * Kf) / 3 := by
    have : 0 ≤ Real.sqrt 3 * Kf := by positivity
    linarith
  set uHInt := interp2D Nx Ny Mx My (uH n)
  set β := boundaryMask (bdry n)
  set gGrid := sampleGrid Lx Ly (Mx * Nx) (My * Ny) (fun x y ↦ g x y (t n))
  set Gn : GridFun (Mx * Nx) (My * Ny) :=
    if n = 1 then bdf2Kernel τ 1 0 • compactOp (uPrev 0)
    else (bdf2Kernel τ n 0 - bdf2Kernel τ n 1) • compactOp (uPrev (n - 1)) +
      bdf2Kernel τ n 1 • compactOp (uPrev (n - 2))
  set R0 : GridFun (Mx * Nx) (My * Ny) :=
    Gn - b0 • compactOp β + c • compactLaplacian hx hy β +
      compactOp (dirichletNewtonF f uHInt β) + compactOp gGrid
  let qMap : GridFun (Mx * Nx) (My * Ny) → GridFun (Mx * Nx) (My * Ny) :=
    fun w r ↦ deriv f (uHInt r) * w r
  let Tgrid : GridFun (Mx * Nx) (My * Ny) → GridFun (Mx * Nx) (My * Ny) := fun w ↦
    b0 • compactOp (w + β) - Gn - c • compactLaplacian hx hy (w + β) -
      compactOp (dirichletNewtonF f uHInt (w + β)) - compactOp gGrid
  have hTgrid_eq : ∀ w : GridFun (Mx * Nx) (My * Ny),
      Tgrid w = b0 • compactOp w - c • compactLaplacian hx hy w - compactOp (qMap w) - R0 := by
    intro w
    have hfsplit : dirichletNewtonF f uHInt (w + β) = qMap w + dirichletNewtonF f uHInt β := by
      ext r; simp only [dirichletNewtonF_apply, Pi.add_apply, qMap]; ring
    simp only [Tgrid, R0, compactOp_add, compactLaplacian_add, smul_add, hfsplit]
    abel
  have : Fact (0 < hx * hy) := ⟨mul_pos hhx hhy⟩
  let P : DiscreteL2Space (Fin (Mx * Nx - 1) × Fin (My * Ny - 1)) (hx * hy) →
      DiscreteL2Space (Fin (Mx * Nx - 1) × Fin (My * Ny - 1)) (hx * hy) :=
    fun ξ ↦ toInteriorL2 hx hy (Tgrid (fromInteriorL2 hx hy ξ))
  have hP_cont : Continuous P := by
    refine continuous_discreteL2_of_apply fun p ↦ ?_
    simp only [P, toInteriorL2_apply, Tgrid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have harg : ∀ r, Continuous
        (fun ξ : DiscreteL2Space (Fin (Mx * Nx - 1) × Fin (My * Ny - 1)) (hx * hy) ↦
          (fromInteriorL2 hx hy ξ + β) r) :=
      fun r ↦ (continuous_fromInteriorL2_apply r).add continuous_const
    have hcomp1 : Continuous
        fun ξ : DiscreteL2Space (Fin (Mx * Nx - 1) × Fin (My * Ny - 1)) (hx * hy) ↦
          b0 * compactOp (fromInteriorL2 hx hy ξ + β) (iIdx p.1, iIdx p.2) :=
      continuous_const.mul (continuous_compactOp_apply harg (iIdx p.1, iIdx p.2))
    have hcomp2 : Continuous
        fun ξ : DiscreteL2Space (Fin (Mx * Nx - 1) × Fin (My * Ny - 1)) (hx * hy) ↦
          c * compactLaplacian hx hy (fromInteriorL2 hx hy ξ + β) (iIdx p.1, iIdx p.2) :=
      continuous_const.mul (continuous_compactLaplacian_apply harg (iIdx p.1, iIdx p.2))
    have hcomp3 : Continuous
        fun ξ : DiscreteL2Space (Fin (Mx * Nx - 1) × Fin (My * Ny - 1)) (hx * hy) ↦
          compactOp (dirichletNewtonF f uHInt (fromInteriorL2 hx hy ξ + β))
            (iIdx p.1, iIdx p.2) := by
      refine continuous_compactOp_apply (fun r ↦ ?_) (iIdx p.1, iIdx p.2)
      simp only [dirichletNewtonF_apply]
      exact continuous_const.add (continuous_const.mul ((harg r).sub continuous_const))
    exact (((hcomp1.sub continuous_const).sub hcomp2).sub hcomp3).sub continuous_const
  have hcoerc : ∀ ξ : DiscreteL2Space (Fin (Mx * Nx - 1) × Fin (My * Ny - 1)) (hx * hy),
      ((b0 - Real.sqrt 3 * Kf) / 3) * ‖ξ‖ ^ 2 - normH hx hy R0 * ‖ξ‖ ≤ ⟪P ξ, ξ⟫_ℝ := by
    intro ξ
    set w := fromInteriorL2 hx hy ξ
    have hw : IsZeroBoundary w := isZeroBoundary_fromInteriorL2 hx hy ξ
    have hnorm : ‖ξ‖ = normH hx hy w := by simpa [w] using norm_toInteriorL2_eq_normH hx hy w
    have hinner : ⟪P ξ, ξ⟫_ℝ = innerH hx hy (Tgrid w) w := by
      simpa [P, w] using inner_toInteriorL2_eq_innerH hx hy (Tgrid w) w
    rw [hinner, hnorm, hTgrid_eq w, innerH_sub_left, innerH_sub_left, innerH_sub_left,
      innerH_smul_left, innerH_smul_left, ← normA_sq hhx.le hhy.le hw]
    have hS3 : 0 ≤ -(c * innerH hx hy (compactLaplacian hx hy w) w) := by
      rw [← mul_neg]
      exact mul_nonneg hc (neg_innerH_compactLaplacian_nonneg hhx hhy hw)
    have hS4 : innerH hx hy (compactOp (qMap w)) w ≤ Real.sqrt 3 * Kf * normA hx hy w ^ 2 :=
      innerH_compactOp_mul_le hhx.le hhy.le hKf (fun r ↦ hf.abs_deriv_le (huH_mem r)) hw
    have hS5 : innerH hx hy R0 w ≤ normH hx hy R0 * normH hx hy w :=
      innerH_le_normH_mul_normH hhx.le hhy.le R0 w
    have hnormA_lb : ((b0 - Real.sqrt 3 * Kf) / 3) * normH hx hy w ^ 2 ≤
        (b0 - Real.sqrt 3 * Kf) * normA hx hy w ^ 2 := by
      have h1 := (compact_norm_equiv hhx.le hhy.le hw).1
      nlinarith
    linarith
  obtain ⟨ξ, _, hPξ⟩ := exists_zero_of_quadratic_inner_lower_bound hP_cont hcoerc_pos
    (lt_add_one (max 0 (normH hx hy R0 / ((b0 - Real.sqrt 3 * Kf) / 3)))) hcoerc
  refine ⟨fromInteriorL2 hx hy ξ + β, fun p hp ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [β]
    rw [Pi.add_apply, isZeroBoundary_apply (isZeroBoundary_fromInteriorL2 hx hy ξ) p hp, zero_add,
      boundaryMask_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
  · have hq0 : Tgrid (fromInteriorL2 hx hy ξ) (iIdx p.1, iIdx p.2) = 0 := by
      have hp0 : P ξ p = 0 := by rw [hPξ]; rfl
      exact (toInteriorL2_apply hx hy _ p).symm.trans hp0
    have hbdf : bdf2Diff τ (fun k ↦ compactOp (if k = n then fromInteriorL2 hx hy ξ + β
        else uPrev k)) n = b0 • compactOp (fromInteriorL2 hx hy ξ + β) - Gn := by
      have hfn : (fun k ↦ compactOp (if k = n then fromInteriorL2 hx hy ξ + β else uPrev k)) =
          fun k ↦
            if k = n then compactOp (fromInteriorL2 hx hy ξ + β) else compactOp (uPrev k) := by
        ext k r; split_ifs <;> rfl
      rw [hfn]
      exact bdf2Diff_split_top τ (fun k ↦ compactOp (uPrev k))
        (compactOp (fromInteriorL2 hx hy ξ + β)) (Finset.mem_Icc.mp hn).1
    dsimp only
    rw [hbdf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Tgrid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hq0
    linarith

private lemma innerH_congr_interior {hx hy : ℝ} {w₁ w₂ q : GridFun Nx Ny}
    (h : ∀ p : Fin (Nx - 1) × Fin (Ny - 1), w₁ (iIdx p.1, iIdx p.2) = w₂ (iIdx p.1, iIdx p.2)) :
    innerH hx hy w₁ q = innerH hx hy w₂ q := by
  rw [innerH_def, innerH_def]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ congrArg (· * _) (h p)

/-- Existence and global uniqueness of the linearized fine-grid compact difference scheme
`\eqref{sch:fine_equ1}` under `4 \sqrt{3} K_f \tau \le 1` and `\Pi_H u_H^n \in B_\delta`. -/
theorem dirichlet_fine_unique_solva {Lx Ly T c m M δ Kf : ℝ} {Nx Ny Mx My N : ℕ}
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    {u0 : GridFun (Mx * Nx) (My * Ny)} {bdry : ℕ → GridFun (Mx * Nx) (My * Ny)}
    {uH : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (hN : 1 ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hKf : 0 ≤ Kf) (hf : HasLocalC2Bound f m M δ Kf)
    (hstep : 4 * Real.sqrt 3 * Kf * maxStep τ N ≤ 1)
    (huH_mem : ∀ n ∈ Finset.Icc 1 N, ∀ p, interp2D Nx Ny Mx My (uH n) p ∈ Set.Icc (m - δ) (M + δ)) :
    ∃ uFine : ℕ → GridFun (Mx * Nx) (My * Ny),
      IsDirichletFineSol Lx Ly c Nx Ny Mx My N f g t τ u0 bdry uH uFine ∧
        ∀ uFine' : ℕ → GridFun (Mx * Nx) (My * Ny),
          IsDirichletFineSol Lx Ly c Nx Ny Mx My N f g t τ u0 bdry uH uFine' →
            ∀ n ≤ N, uFine' n = uFine n := by
  -- Step-by-step existence by induction on `k ≤ N`
  have hind : ∀ k ≤ N, ∃ uFine : ℕ → GridFun (Mx * Nx) (My * Ny),
      uFine 0 = u0 ∧
      (∀ n ∈ Finset.Icc 1 k, ∀ p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1),
        (p.1.1 = 0 ∨ p.1.1 = Mx * Nx ∨ p.2.1 = 0 ∨ p.2.1 = My * Ny) → uFine n p = bdry n p) ∧
      ∀ n ∈ Finset.Icc 1 k, ∀ p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1),
        let q := (iIdx p.1, iIdx p.2)
        bdf2Diff τ (fun j ↦ compactOp (uFine j)) n q -
            c * compactLaplacian (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) (uFine n) q =
          compactOp (dirichletNewtonF f (interp2D Nx Ny Mx My (uH n)) (uFine n)) q +
            compactOp (sampleGrid Lx Ly (Mx * Nx) (My * Ny) (fun x y ↦ g x y (t n))) q := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ ↦ u0, rfl, fun _ hn ↦ by simp at hn, fun _ hn ↦ by simp at hn⟩
    | succ k ih =>
      intro hkN
      obtain ⟨uPrev, h0, hbd, heq⟩ := ih (by omega)
      have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hkN⟩
      obtain ⟨uNew, hbdNew, heqNew⟩ := exists_dirichlet_fine_step hLx hLy hc hNx hNy hMx hMy hN
        hk1 hmesh hKf hf hstep (huH_mem (k + 1) hk1) uPrev
      refine ⟨fun j ↦ if j = k + 1 then uNew else uPrev j, by simp [h0], fun n hn p hp ↦ ?_,
        fun n hn p ↦ ?_⟩
      · have hnIcc := Finset.mem_Icc.mp hn
        by_cases hnk : n = k + 1
        · subst hnk; simpa using hbdNew p hp
        · simp only [hnk, ↓reduceIte]
          exact hbd n (Finset.mem_Icc.mpr ⟨hnIcc.1, by omega⟩) p hp
      · have hnIcc := Finset.mem_Icc.mp hn
        by_cases hnk : n = k + 1
        · subst hnk; simpa using heqNew p
        · have hcongr : bdf2Diff τ (fun j ↦ compactOp (if j = k + 1 then uNew else uPrev j)) n =
              bdf2Diff τ (fun j ↦ compactOp (uPrev j)) n :=
            bdf2Diff_congr τ fun j hj ↦ by
              have : j ≠ k + 1 := by omega
              simp [this]
          dsimp only; rw [hcongr]; simp only [hnk, ↓reduceIte]
          exact heq n (Finset.mem_Icc.mpr ⟨hnIcc.1, by omega⟩) p
  obtain ⟨uFine, h0, hbd, heq⟩ := hind N le_rfl
  refine ⟨uFine, (isDirichletFineSol_iff ..).mpr ⟨h0, hbd, heq⟩, fun uFine' hu' ↦ ?_⟩
  have hu' := (isDirichletFineSol_iff ..).mp hu'
  -- Global uniqueness by strong induction on `n ≤ N`
  set hx := gridStep Lx (Mx * Nx)
  set hy := gridStep Ly (My * Ny)
  have hMxNx : 2 ≤ Mx * Nx := le_trans (by omega) (Nat.le_mul_of_pos_left Nx hMx)
  have hMyNy : 2 ≤ My * Ny := le_trans (by omega) (Nat.le_mul_of_pos_left Ny hMy)
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hτmax : 0 < maxStep τ N := maxStep_pos hmesh hN
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnN
    by_cases hn0 : n = 0
    · subst hn0; exact hu'.1.trans h0.symm
    · have hnIcc : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hnN⟩
      set v := uFine' n - uFine n
      have hv_zb : IsZeroBoundary v := isZeroBoundary_of_eq_on_boundary fun p hp ↦ by
        rw [hu'.2.1 n hnIcc p hp, hbd n hnIcc p hp]
      set uHInt := interp2D Nx Ny Mx My (uH n)
      set b0 := bdf2Kernel τ n 0
      have hb0_ge : 1 / maxStep τ N ≤ b0 :=
        (one_div_le_one_div_of_le (hmesh.tau_pos hnIcc) (tau_le_maxStep hnIcc)).trans
          (bdf2Kernel_zero_ge_inv_tau hmesh hnIcc)
      have hb0_pos : 0 < b0 := lt_of_lt_of_le (one_div_pos.mpr hτmax) hb0_ge
      have h4Kf_le : 4 * Real.sqrt 3 * Kf ≤ b0 := ((le_div_iff₀ hτmax).mpr hstep).trans hb0_ge
      have hcoeff_pos : 0 < b0 - Real.sqrt 3 * Kf := by
        have : 0 ≤ Real.sqrt 3 * Kf := by positivity
        linarith
      have hdiff_int : ∀ p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1),
          (b0 • compactOp v - c • compactLaplacian hx hy v -
              compactOp (fun r ↦ deriv f (uHInt r) * v r)) (iIdx p.1, iIdx p.2) =
            (0 : GridFun (Mx * Nx) (My * Ny)) (iIdx p.1, iIdx p.2) := by
        intro p
        have h1 := hu'.2.2 n hnIcc p
        have h2 := heq n hnIcc p
        dsimp only at h1 h2
        have hbdf : bdf2Diff τ (fun k ↦ compactOp (uFine' k - uFine k)) n = b0 • compactOp v :=
          bdf2Diff_of_zero_lt τ (by omega) fun k hk ↦ by
            rw [ih k hk (by omega), sub_self, compactOp_zero]
        have hfn1 : (fun k ↦ compactOp (uFine' k - uFine k)) =
            fun k ↦ compactOp (uFine' k) - compactOp (uFine k) := funext fun k ↦ compactOp_sub _ _
        have hfn2 : dirichletNewtonF f uHInt (uFine' n) - dirichletNewtonF f uHInt (uFine n) =
            fun r ↦ deriv f (uHInt r) * v r := by
          ext r; simp only [Pi.sub_apply, dirichletNewtonF_apply, v]; ring
        have hbdf_pt := congrFun hbdf (iIdx p.1, iIdx p.2)
        rw [hfn1, bdf2Diff_sub, Pi.sub_apply] at hbdf_pt
        have hlap_pt : compactLaplacian hx hy v (iIdx p.1, iIdx p.2) =
            compactLaplacian hx hy (uFine' n) (iIdx p.1, iIdx p.2) -
              compactLaplacian hx hy (uFine n) (iIdx p.1, iIdx p.2) := by
          rw [compactLaplacian_sub, Pi.sub_apply]
        have hnewt_pt : compactOp (fun r ↦ deriv f (uHInt r) * v r) (iIdx p.1, iIdx p.2) =
            compactOp (dirichletNewtonF f uHInt (uFine' n)) (iIdx p.1, iIdx p.2) -
              compactOp (dirichletNewtonF f uHInt (uFine n)) (iIdx p.1, iIdx p.2) := by
          rw [← hfn2, compactOp_sub, Pi.sub_apply]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hbdf_pt ⊢
        dsimp only [hx, hy, uHInt] at h1 h2 hlap_pt hnewt_pt ⊢
        rw [← hbdf_pt, hlap_pt, hnewt_pt]
        linarith
      have hinner := innerH_congr_interior (hx := hx) (hy := hy) (q := v) hdiff_int
      rw [innerH_sub_left, innerH_sub_left, innerH_smul_left, innerH_smul_left, innerH_zero_left,
        ← normA_sq hhx.le hhy.le hv_zb] at hinner
      have hlap : 0 ≤ -(c * innerH hx hy (compactLaplacian hx hy v) v) := by
        rw [← mul_neg]
        exact mul_nonneg hc (neg_innerH_compactLaplacian_nonneg hhx hhy hv_zb)
      have hnonlin : innerH hx hy (compactOp (fun r ↦ deriv f (uHInt r) * v r)) v ≤
          Real.sqrt 3 * Kf * normA hx hy v ^ 2 :=
        innerH_compactOp_mul_le hhx.le hhy.le hKf
          (fun r ↦ hf.abs_deriv_le (huH_mem n hnIcc r)) hv_zb
      have hsq_le : (b0 - Real.sqrt 3 * Kf) * normA hx hy v ^ 2 ≤ 0 := by linarith
      have hna0 : normA hx hy v = 0 := by
        have h1 : normA hx hy v ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le hcoeff_pos
        exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
      have hh0 : normH hx hy v = 0 := le_antisymm
        ((normH_le_sqrt_three_mul_normA hhx.le hhy.le hv_zb).trans (by rw [hna0, mul_zero]))
        (normH_nonneg hx hy v)
      exact sub_eq_zero.mp ((normH_eq_zero_iff hhx hhy hv_zb).mp hh0)

end FineSolvability

/-! ### 4. Fine-Grid Convergence (`thm:Conver_Fine`), End-to-End Two-Grid Well-Posedness, and
Asymptotic Corollary -/

section FineConvergence

variable {Nx Ny : ℕ}

private lemma sum_Icc_telescope (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (a k - a (k - 1)) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

private lemma innerH_sum_left {ι : Type*} (s : Finset ι) (hx hy : ℝ)
    (w : ι → GridFun Nx Ny) (q : GridFun Nx Ny) :
    innerH hx hy (∑ i ∈ s, w i) q = ∑ i ∈ s, innerH hx hy (w i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerH_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, innerH_add_left, ih, Finset.sum_insert ha]

/-- Theorem `thm:Conver_Fine`: discrete `L^2` error estimate
`\|U^n - u_h^n\|_h \le C_{11}(\tau^2 + h^4 + H^7)` for the linearized fine-grid scheme
`\eqref{sch:fine_equ1}` driven by a coarse-grid solution `u_H` satisfying the coarse error bound
under general (possibly inhomogeneous) Dirichlet boundary conditions. -/
theorem thm_conver_fine {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 M4 ρ : ℝ} {Nx Ny Mx My N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    {uH : ℕ → GridFun Nx Ny} {uFine : ℕ → GridFun (Mx * Nx) (My * Ny)}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (hN : 1 ≤ N) (hδ : 0 < δ) (hKf : 0 ≤ Kf)
    (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hM4 : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ s ∈ Set.Icc 0 T,
      |iteratedDeriv 4 (fun z ↦ u z y s) x| ≤ M4 ∧ |iteratedDeriv 4 (fun z ↦ u x z s) y| ≤ M4)
    (hf : HasLocalC2Bound f m M δ Kf) (hstep : 4 * Real.sqrt 3 * Kf * maxStep τ N ≤ 1)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hsmall_interp : twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
      ((max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
        max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3) ≤ δ)
    (hsmall_prod : (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
      2 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3 ≤ 1)
    (huH_bd : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (exactGrid Lx Ly Nx Ny u t n - uH n))
    (huH_err : ∀ n ∈ Finset.Icc 1 N,
      normH (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH n) ≤
        dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4))
    (huFine : IsDirichletFineSol Lx Ly c Nx Ny Mx My N f g t τ
      (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t 0)
      (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t) uH uFine) :
    ∀ n ∈ Finset.Icc 1 N,
      normH (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny))
          (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - uFine n) ≤
        twoGridConstC11 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
          (maxStep τ N ^ 2 +
            max (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) ^ 4 +
            max (gridStep Lx Nx) (gridStep Ly Ny) ^ 7) := by
  set Hx := gridStep Lx Nx
  set Hy := gridStep Ly Ny
  set H := max Hx Hy
  set hx := gridStep Lx (Mx * Nx)
  set hy := gridStep Ly (My * Ny)
  set h := max hx hy
  set Uh := exactGrid Lx Ly (Mx * Nx) (My * Ny) u t
  set UH := exactGrid Lx Ly Nx Ny u t
  set R := truncErr Lx Ly c (Mx * Nx) (My * Ny) u t τ
  set C5 := truncConstC5 Lx Ly Mt2
  set C6 := truncConstC6 Lx Ly Mt3
  set C7 := truncConstC7 Lx Ly c Ms6
  set C8 := dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6
  set C9 := twoGridConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4
  set C10 := twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ
  have hMxNx : 1 ≤ Mx * Nx := Nat.mul_pos hMx (by omega)
  have hMyNy : 1 ≤ My * Ny := Nat.mul_pos hMy (by omega)
  have hHx : 0 < Hx := gridStep_pos hLx (by omega)
  have hHy : 0 < Hy := gridStep_pos hLy (by omega)
  have hH_pos : 0 < H := lt_of_lt_of_le hHx (le_max_left Hx Hy)
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hT_pos : 0 < T := hmesh.T_pos hN
  have hreg' := (isRegularSolution_iff ..).mp hreg
  have huFine' := (isDirichletFineSol_iff ..).mp huFine
  have h0x : (0 : ℝ) ∈ Set.Icc 0 Lx := ⟨le_rfl, hLx.le⟩
  have h0y : (0 : ℝ) ∈ Set.Icc 0 Ly := ⟨le_rfl, hLy.le⟩
  have h0t : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hMt2 : 0 ≤ Mt2 := (abs_nonneg _).trans (hreg'.2.2.1 0 h0x 0 h0y 0 h0t).2.1
  have hMt3 : 0 ≤ Mt3 := (abs_nonneg _).trans (hreg'.2.2.1 0 h0x 0 h0y 0 h0t).2.2
  have hMs6 : 0 ≤ Ms6 := (abs_nonneg _).trans (hreg'.2.2.2 0 h0x 0 h0y 0 h0t).2.2.1
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hM4 0 h0x 0 h0y 0 h0t).1
  have hC5 : 0 ≤ C5 := by simp only [C5, truncConstC5_def]; positivity
  have hC6 : 0 ≤ C6 := by simp only [C6, truncConstC6_def]; positivity
  have hC7 : 0 ≤ C7 := by simp only [C7, truncConstC7_def]; positivity
  have hC8 : 0 ≤ C8 := by
    rw [show C8 = dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 from rfl, dirichletConstC8_def,
      dirichletConstC8Of_def]
    have hmax_nn : 0 ≤ max (2 * C5 + C6 * T) (3 * C7 * T) :=
      le_trans (by positivity) (le_max_right _ _)
    positivity
  have hC9 : 0 ≤ C9 := by
    rw [show C9 = twoGridConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 from rfl, twoGridConstC9_def,
      twoGridConstC9Of_apply, cubicErrConstC2_apply, cubicErrConstC1_apply]
    have := lagrangeConstC3_pos.le
    positivity
  have hC10 : 0 ≤ C10 := by
    rw [show C10 = twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ from rfl, twoGridConstC10_def,
      twoGridConstC10Of_apply, cubicErrConstC1_apply]
    have := lagrangeConstC4_pos.le
    positivity
  have hH1 : H ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 : (1 : ℝ) < H ^ 3 := by nlinarith [sq_nonneg H]
    have hnn : 0 ≤ H⁻¹ * maxStep τ N ^ 2 := by positivity
    linarith
  obtain ⟨_, _, hIntMem⟩ :=
    cor_inter_err hLx hLy hNx hNy hMx hMy hmesh hreg hM4 hρ hH1 hsmall_interp huH_bd huH_err
  -- Setup error grid functions and boundary vanishing
  set e : ℕ → GridFun (Mx * Nx) (My * Ny) := fun k ↦ Uh k - uFine k
  set uHInt : ℕ → GridFun (Mx * Nx) (My * Ny) := fun k ↦ interp2D Nx Ny Mx My (uH k)
  set df : ℕ → GridFun (Mx * Nx) (My * Ny) :=
    fun k r ↦ f (Uh k r) - dirichletNewtonF f (uHInt k) (uFine k) r
  set a : ℕ → ℝ := fun k ↦ normA hx hy (e k)
  have he0 : e 0 = 0 := sub_eq_zero.mpr huFine'.1.symm
  have he_zb : ∀ k ≤ N, IsZeroBoundary (e k) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [he0]; exact isZeroBoundary_zero
    · exact isZeroBoundary_of_eq_on_boundary fun p hp ↦
        (huFine'.2.1 k (Finset.mem_Icc.mpr ⟨by omega, hk⟩) p hp).symm
  -- Error equation `\eqref{EE:TG_e1}`
  have heq : ∀ n ∈ Finset.Icc 1 N, ∀ p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1),
      let q := (iIdx p.1, iIdx p.2)
      bdf2Diff τ (fun k ↦ compactOp (e k)) n q - c * compactLaplacian hx hy (e n) q =
        compactOp (df n) q + R n q := by
    intro n hn p
    have hnIcc := Finset.mem_Icc.mp hn
    have hex := congrFun (exact_residual_eq (Nx := Mx * Nx) (Ny := My * Ny) hLx.le hLy.le
      hMxNx hMyNy hnIcc.2 hmesh hreg) (iIdx p.1, iIdx p.2)
    have hfine := huFine'.2.2 n hn p
    have hfn1 : (fun k ↦ compactOp (e k)) = fun k ↦ compactOp (Uh k) - compactOp (uFine k) :=
      funext fun k ↦ compactOp_sub _ _
    have hfn2 : df n = (fun r ↦ f (Uh n r)) - dirichletNewtonF f (uHInt n) (uFine n) := rfl
    dsimp only at hfine ⊢
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hex
    rw [hfn1, bdf2Diff_sub, Pi.sub_apply, compactLaplacian_sub, Pi.sub_apply, hfn2, compactOp_sub,
      Pi.sub_apply]
    linarith
  -- Bound on `innerH hx hy (compactOp (df m')) (e k)` (`\eqref{EE:TG_e3}`) for general Dirichlet BC
  have hnonlin_pt : ∀ m' ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
      innerH hx hy (compactOp (df m')) (e k) ≤
        Real.sqrt 3 * Kf * a m' * a k +
          (1 / 2 : ℝ) * C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7) * a k := by
    intro m' hm' k hk
    have hm'Icc := Finset.mem_Icc.mp hm'
    have hkIcc := Finset.mem_Icc.mp hk
    have hak : 0 ≤ a k := normA_nonneg hx hy (e k)
    let lin : GridFun (Mx * Nx) (My * Ny) := fun r ↦ deriv f (uHInt m' r) * e m' r
    let rem : GridFun (Mx * Nx) (My * Ny) := fun r ↦
      f (Uh m' r) - (f (uHInt m' r) + deriv f (uHInt m' r) * (Uh m' r - uHInt m' r))
    have hdf_split : df m' = lin + interiorMask rem + boundaryMask rem := by
      ext r
      simp only [df, lin, rem, dirichletNewtonF_apply, e, Pi.add_apply, Pi.sub_apply,
        boundaryMask_def]
      ring
    have hlin_zb : IsZeroBoundary lin := (isZeroBoundary_iff _).mpr fun p hp ↦ by
      simp only [lin, isZeroBoundary_apply (he_zb m' hm'Icc.2) p hp, mul_zero]
    have hrem_pt : ∀ r, |rem r| ≤ (Kf / 2) * (Uh m' r - uHInt m' r) ^ 2 := fun r ↦ by
      have hUr_Icc : Uh m' r ∈ Set.Icc (m - δ) (M + δ) := by
        have hUr : Uh m' r ∈ Set.Icc m M := by
          dsimp only [Uh]; rw [exactGrid_apply]
          exact hreg'.2.1 _ (gridCoord_mem_Icc hLx.le (by omega) r.1) _
            (gridCoord_mem_Icc hLy.le (by omega) r.2) _ (hmesh.mem_Icc hm'Icc.2)
        exact ⟨by linarith [hUr.1], by linarith [hUr.2]⟩
      exact taylor_linear_remainder_le hf hUr_Icc (hIntMem m' hm' r)
    -- Term 1: linearized part `lin \in \mathcal{V}_h^0`
    have hterm_lin : innerH hx hy (compactOp lin) (e k) ≤ Real.sqrt 3 * Kf * a m' * a k := by
      have hlin_norm : normH hx hy lin ≤ Kf * normH hx hy (e m') :=
        normH_le_mul_of_abs_le hhx.le hhy.le hKf fun r ↦ by
          dsimp only [lin]
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf.abs_deriv_le (hIntMem m' hm' r)) (abs_nonneg _)
      calc innerH hx hy (compactOp lin) (e k)
          ≤ |innerH hx hy (compactOp lin) (e k)| := le_abs_self _
        _ ≤ normA hx hy lin * a k := innerH_compactOp_le hhx.le hhy.le hlin_zb (he_zb k hkIcc.2)
        _ ≤ normH hx hy lin * a k :=
            mul_le_mul_of_nonneg_right (normA_le_normH hhx.le hhy.le hlin_zb) hak
        _ ≤ (Kf * normH hx hy (e m')) * a k := mul_le_mul_of_nonneg_right hlin_norm hak
        _ ≤ (Kf * (Real.sqrt 3 * a m')) * a k := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (normH_le_sqrt_three_mul_normA hhx.le hhy.le (he_zb m' hm'Icc.2)) hKf) hak
        _ = Real.sqrt 3 * Kf * a m' * a k := by ring
    -- Split `Uh m' - uHInt m' = d1 + d2` with sharpened `32/33` bounds on `d1`
    set d1 : GridFun (Mx * Nx) (My * Ny) := Uh m' - interp2D Nx Ny Mx My (UH m')
    set d2 : GridFun (Mx * Nx) (My * Ny) := interp2D Nx Ny Mx My (UH m' - uH m')
    have hd_eq : Uh m' - uHInt m' = d1 + d2 := by
      ext r; simp only [d1, d2, uHInt, Pi.sub_apply, Pi.add_apply, interp2D_sub]; ring
    have hw_reg : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
        ContDiffAt ℝ 4 (fun s ↦ u s y (t m')) x ∧ ContDiffAt ℝ 4 (fun s ↦ u x s (t m')) y ∧
          |iteratedDeriv 4 (fun s ↦ u s y (t m')) x| ≤ M4 ∧
          |iteratedDeriv 4 (fun s ↦ u x s (t m')) y| ≤ M4 := fun x hx' y hy' ↦ by
      have ht' := hmesh.mem_Icc hm'Icc.2
      have hsp := hreg'.2.2.2 x hx' y hy' (t m') ht'
      have h4 := hM4 x hx' y hy' (t m') ht'
      exact ⟨hsp.1.of_le (by norm_num), hsp.2.1.of_le (by norm_num), h4.1, h4.2⟩
    have hd1_inf : normInf d1 ≤ (32 / 33 : ℝ) * cubicErrConstC1 M4 * H ^ 4 := by
      simpa only [d1, Uh, UH, exactGrid_def, sampleGrid_def] using
        cubic_interp_error_inf_sharp hLx hLy hNx hNy hMx hMy hw_reg
    have hd1_L2 : normH hx hy d1 ≤ (32 / 33 : ℝ) * cubicErrConstC2 Lx Ly M4 * H ^ 4 := by
      simpa only [d1, Uh, UH, hx, hy, exactGrid_def, sampleGrid_def] using
        cubic_interp_error_L2_sharp hLx hLy hNx hNy hMx hMy hw_reg
    have hd2_L2 : normH hx hy d2 ≤ lagrangeConstC3 * C8 * (maxStep τ N ^ 2 + H ^ 4) := by
      calc normH hx hy d2
          = normH (Hx / (Mx : ℝ)) (Hy / (My : ℝ)) d2 := by
              rw [show hx = Hx / (Mx : ℝ) from gridStep_mul Lx Mx Nx,
                show hy = Hy / (My : ℝ) from gridStep_mul Ly My Ny]
        _ ≤ lagrangeConstC3 * normH Hx Hy (UH m' - uH m') :=
              lagrange_bounds_L2 hHx hHy hNx hNy hMx hMy (huH_bd m' hm')
        _ ≤ lagrangeConstC3 * (C8 * (maxStep τ N ^ 2 + H ^ 4)) :=
              mul_le_mul_of_nonneg_left (huH_err m' hm') lagrangeConstC3_pos.le
        _ = lagrangeConstC3 * C8 * (maxStep τ N ^ 2 + H ^ 4) := by ring
    have hd2_inf : normInf d2 ≤
        Real.sqrt ρ * lagrangeConstC4 * C8 * (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := by
      have hH3 : H⁻¹ * H ^ 4 = H ^ 3 := by field_simp [hH_pos.ne']
      calc normInf d2
          ≤ lagrangeConstC4 * normInf (UH m' - uH m') :=
            (lagrange_bounds_Inf_zeroBoundary hNx hNy hMx hMy (huH_bd m' hm')).2
        _ ≤ lagrangeConstC4 * (Real.sqrt ρ * H⁻¹ * normH Hx Hy (UH m' - uH m')) :=
            mul_le_mul_of_nonneg_left (inverse_ineq_zeroBoundary hHx hHy hρ (huH_bd m' hm'))
              lagrangeConstC4_pos.le
        _ ≤ lagrangeConstC4 * (Real.sqrt ρ * H⁻¹ * (C8 * (maxStep τ N ^ 2 + H ^ 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (huH_err m' hm') (by positivity))
              lagrangeConstC4_pos.le
        _ = Real.sqrt ρ * lagrangeConstC4 * C8 * (H⁻¹ * maxStep τ N ^ 2 + H⁻¹ * H ^ 4) := by ring
        _ = Real.sqrt ρ * lagrangeConstC4 * C8 * (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := by rw [hH3]
    set A1 : ℝ := cubicErrConstC2 Lx Ly M4 * H ^ 4
    set A2 : ℝ := lagrangeConstC3 * C8 * (maxStep τ N ^ 2 + H ^ 4)
    set B1 : ℝ := cubicErrConstC1 M4 * H ^ 3
    set B2 : ℝ := Real.sqrt ρ * lagrangeConstC4 * C8 * (H⁻¹ * maxStep τ N ^ 2 + H ^ 3)
    have hC1_nn : 0 ≤ cubicErrConstC1 M4 := by rw [cubicErrConstC1_apply]; positivity
    have hC2_nn : 0 ≤ cubicErrConstC2 Lx Ly M4 := by rw [cubicErrConstC2_apply]; positivity
    have hA1_nn : 0 ≤ A1 := by positivity
    have hA2_nn : 0 ≤ A2 := mul_nonneg (mul_nonneg lagrangeConstC3_pos.le hC8) (by positivity)
    have hB1_nn : 0 ≤ B1 := by positivity
    have hB2_nn : 0 ≤ B2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) lagrangeConstC4_pos.le) hC8)
        (by positivity)
    have hH4_le_H3 : H ^ 4 ≤ H ^ 3 := by
      calc H ^ 4 = H ^ 3 * H := by ring
        _ ≤ H ^ 3 * 1 := mul_le_mul_of_nonneg_left hH1 (pow_nonneg hH_pos.le 3)
        _ = H ^ 3 := mul_one _
    have hdiff_L2 : normH hx hy (Uh m' - uHInt m') ≤ (32 / 33 : ℝ) * A1 + A2 := by
      rw [hd_eq]
      calc normH hx hy (d1 + d2) ≤ normH hx hy d1 + normH hx hy d2 :=
            normH_add_le hhx.le hhy.le d1 d2
        _ ≤ (32 / 33 : ℝ) * A1 + A2 :=
            add_le_add (by simpa only [A1, mul_assoc] using hd1_L2) hd2_L2
    have hdiff_inf : normInf (Uh m' - uHInt m') ≤ (32 / 33 : ℝ) * B1 + B2 := by
      rw [hd_eq]
      have hd1_inf3 : normInf d1 ≤ (32 / 33 : ℝ) * B1 :=
        hd1_inf.trans (by
          dsimp only [B1]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH4_le_H3 hC1_nn)
            (by norm_num))
      calc normInf (d1 + d2) ≤ normInf d1 + normInf d2 := normInf_add_le d1 d2
        _ ≤ (32 / 33 : ℝ) * B1 + B2 := add_le_add hd1_inf3 hd2_inf
    -- Term 2: interior part `interiorMask rem \in \mathcal{V}_h^0`
    have hterm_int : innerH hx hy (compactOp (interiorMask rem)) (e k) ≤
        (Kf / 2) * (((32 / 33 : ℝ) * B1 + B2) * ((32 / 33 : ℝ) * A1 + A2)) * a k := by
      have hrem_norm : normH hx hy (interiorMask rem) ≤
          (Kf / 2) * normInf (Uh m' - uHInt m') * normH hx hy (Uh m' - uHInt m') :=
        normH_le_mul_of_abs_le hhx.le hhy.le
          (mul_nonneg (by positivity) (normInf_nonneg _)) fun r ↦ by
            have hmask : |interiorMask rem r| ≤ |rem r| := by
              rw [interiorMask_apply]; split_ifs
              · rw [abs_zero]; exact abs_nonneg _
              · exact le_rfl
            have hsq : (Uh m' r - uHInt m' r) ^ 2 ≤
                normInf (Uh m' - uHInt m') * |Uh m' r - uHInt m' r| := by
              rw [← sq_abs, sq]
              exact mul_le_mul_of_nonneg_right (abs_apply_le_normInf (Uh m' - uHInt m') r)
                (abs_nonneg _)
            calc |interiorMask rem r| ≤ |rem r| := hmask
              _ ≤ (Kf / 2) * (Uh m' r - uHInt m' r) ^ 2 := hrem_pt r
              _ ≤ (Kf / 2) * (normInf (Uh m' - uHInt m') * |Uh m' r - uHInt m' r|) :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
              _ = (Kf / 2) * normInf (Uh m' - uHInt m') * |(Uh m' - uHInt m') r| := by
                  simp only [Pi.sub_apply]; ring
      calc innerH hx hy (compactOp (interiorMask rem)) (e k)
          ≤ |innerH hx hy (compactOp (interiorMask rem)) (e k)| := le_abs_self _
        _ ≤ normA hx hy (interiorMask rem) * a k :=
            innerH_compactOp_le hhx.le hhy.le (isZeroBoundary_interiorMask rem) (he_zb k hkIcc.2)
        _ ≤ normH hx hy (interiorMask rem) * a k :=
            mul_le_mul_of_nonneg_right (normA_le_normH hhx.le hhy.le
              (isZeroBoundary_interiorMask rem)) hak
        _ ≤ ((Kf / 2) * (normInf (Uh m' - uHInt m') * normH hx hy (Uh m' - uHInt m'))) * a k := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hrem_norm hak
        _ ≤ ((Kf / 2) * (((32 / 33 : ℝ) * B1 + B2) * ((32 / 33 : ℝ) * A1 + A2))) * a k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul hdiff_inf hdiff_L2 (normH_nonneg hx hy _) (by positivity))
                (by positivity)) hak
    -- Term 3: boundary trace `boundaryMask rem`
    have hterm_bdry : innerH hx hy (compactOp (boundaryMask rem)) (e k) ≤
        (Kf / 2) * ((32 / 847 : ℝ) * (A1 * B1)) * a k := by
      have hd2_zb : IsZeroBoundary d2 := isZeroBoundary_interp2D hNx hNy hMx hMy (huH_bd m' hm')
      set Bbdry : ℝ := (Kf / 2) * ((16 / 121 : ℝ) * cubicErrConstC1 M4 ^ 2 * H ^ 8)
      have hBbdry_nn : 0 ≤ Bbdry := by positivity
      have hrem_bdry : ∀ p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1),
          (p.1.1 = 0 ∨ p.1.1 = Mx * Nx ∨ p.2.1 = 0 ∨ p.2.1 = My * Ny) → |rem p| ≤ Bbdry := by
        intro p hp
        have hd2_0 : d2 p = 0 := isZeroBoundary_apply hd2_zb p hp
        have hdiff_p : Uh m' p - uHInt m' p = d1 p := by
          have := congrFun hd_eq p
          simp only [Pi.sub_apply, Pi.add_apply, hd2_0, add_zero] at this
          exact this
        have hd1_p : |d1 p| ≤ (4 / 11 : ℝ) * cubicErrConstC1 M4 * H ^ 4 := by
          have h1 := cubic_interp_error_boundary_le hLx hLy hNx hNy hMx hMy hw_reg hp
          calc |d1 p| ≤ (1 / 24 : ℝ) * M4 * H ^ 4 := by
                simpa only [d1, Uh, UH, exactGrid_def, sampleGrid_def] using h1
            _ = (4 / 11 : ℝ) * cubicErrConstC1 M4 * H ^ 4 := by
                rw [cubicErrConstC1_apply]; ring
        have hsq : (Uh m' p - uHInt m' p) ^ 2 ≤
            (16 / 121 : ℝ) * cubicErrConstC1 M4 ^ 2 * H ^ 8 := by
          rw [hdiff_p, ← sq_abs]
          calc |d1 p| ^ 2 ≤ ((4 / 11 : ℝ) * cubicErrConstC1 M4 * H ^ 4) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hd1_p 2
            _ = (16 / 121 : ℝ) * cubicErrConstC1 M4 ^ 2 * H ^ 8 := by ring
        exact (hrem_pt p).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      have h3MxNx : 3 ≤ Mx * Nx := hNx.trans (Nat.le_mul_of_pos_left Nx (by omega))
      have h3MyNy : 3 ≤ My * Ny := hNy.trans (Nat.le_mul_of_pos_left Ny (by omega))
      have hcomp_bdry : normH hx hy (compactOp (boundaryMask rem)) ≤
          (1 / 7 : ℝ) * Real.sqrt (Lx * Ly) * Bbdry :=
        normH_compactOp_boundaryMask_le hLx hLy h3MxNx h3MyNy hBbdry_nn hrem_bdry
      have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hH8_le : cubicErrConstC1 M4 * cubicErrConstC2 Lx Ly M4 * H ^ 8 ≤ A1 * B1 := by
        dsimp only [A1, B1]
        have h1 : H ^ 8 ≤ H ^ 7 := by
          calc H ^ 8 = H ^ 7 * H := by ring
            _ ≤ H ^ 7 * 1 := mul_le_mul_of_nonneg_left hH1 (pow_nonneg hH_pos.le 7)
            _ = H ^ 7 := mul_one _
        calc cubicErrConstC1 M4 * cubicErrConstC2 Lx Ly M4 * H ^ 8
            ≤ cubicErrConstC1 M4 * cubicErrConstC2 Lx Ly M4 * H ^ 7 :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hC1_nn hC2_nn)
          _ = cubicErrConstC2 Lx Ly M4 * H ^ 4 * (cubicErrConstC1 M4 * H ^ 3) := by ring
      calc innerH hx hy (compactOp (boundaryMask rem)) (e k)
          ≤ normH hx hy (compactOp (boundaryMask rem)) * normH hx hy (e k) :=
            innerH_le_normH_mul_normH hhx.le hhy.le _ _
        _ ≤ ((1 / 7 : ℝ) * Real.sqrt (Lx * Ly) * Bbdry) * (Real.sqrt 3 * a k) :=
            mul_le_mul hcomp_bdry
              (normH_le_sqrt_three_mul_normA hhx.le hhy.le (he_zb k hkIcc.2))
              (normH_nonneg hx hy _) (by positivity)
        _ ≤ ((1 / 7 : ℝ) * Real.sqrt (Lx * Ly) * Bbdry) * (2 * a k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt3_le hak) (by positivity)
        _ = (Kf / 2) * ((32 / 847 : ℝ) *
              (cubicErrConstC1 M4 * cubicErrConstC2 Lx Ly M4 * H ^ 8)) * a k := by
            dsimp only [Bbdry]; rw [cubicErrConstC2_apply]; ring
        _ ≤ (Kf / 2) * ((32 / 847 : ℝ) * (A1 * B1)) * a k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hH8_le (by norm_num)) (by positivity)) hak
    -- Absorb boundary trace into `(A1 + A2) * (B1 + B2) ≤ C9 * C10 * (τ^2 + H^7)`
    have hcomb : ((32 / 33 : ℝ) * B1 + B2) * ((32 / 33 : ℝ) * A1 + A2) +
        (32 / 847 : ℝ) * (A1 * B1) ≤ C9 * C10 * (maxStep τ N ^ 2 + H ^ 7) := by
      have hstep1 : ((32 / 33 : ℝ) * B1 + B2) * ((32 / 33 : ℝ) * A1 + A2) +
          (32 / 847 : ℝ) * (A1 * B1) ≤ (B1 + B2) * (A1 + A2) := by
        have hgap : (B1 + B2) * (A1 + A2) -
            (((32 / 33 : ℝ) * B1 + B2) * ((32 / 33 : ℝ) * A1 + A2) +
              (32 / 847 : ℝ) * (A1 * B1)) =
            (167 / 7623 : ℝ) * (A1 * B1) + (1 / 33 : ℝ) * (A1 * B2) +
              (1 / 33 : ℝ) * (A2 * B1) := by ring
        have hgap_nn : 0 ≤ (167 / 7623 : ℝ) * (A1 * B1) + (1 / 33 : ℝ) * (A1 * B2) +
            (1 / 33 : ℝ) * (A2 * B1) := by positivity
        linarith
      have hA_le : A1 + A2 ≤ C9 * (maxStep τ N ^ 2 + H ^ 4) := by
        have h1 : A1 ≤ cubicErrConstC2 Lx Ly M4 * (maxStep τ N ^ 2 + H ^ 4) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hC2_nn
        have h2 : cubicErrConstC2 Lx Ly M4 * (maxStep τ N ^ 2 + H ^ 4) + A2 =
            C9 * (maxStep τ N ^ 2 + H ^ 4) := by
          dsimp only [A2, C9]; rw [twoGridConstC9_def, twoGridConstC9Of_apply]; ring
        linarith
      have hB_le : B1 + B2 ≤ C10 * (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := by
        have h1 : B1 ≤ cubicErrConstC1 M4 * (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC1_nn
        have h2 : cubicErrConstC1 M4 * (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) + B2 =
            C10 * (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) := by
          dsimp only [B2, C10]; rw [twoGridConstC10_def, twoGridConstC10Of_apply]; ring
        linarith
      have halg : (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) * (maxStep τ N ^ 2 + H ^ 4) =
          (H⁻¹ * maxStep τ N ^ 2 + 2 * H ^ 3) * maxStep τ N ^ 2 + H ^ 7 := by
        have hH3 : H⁻¹ * H ^ 4 = H ^ 3 := by field_simp [hH_pos.ne']
        calc (H⁻¹ * maxStep τ N ^ 2 + H ^ 3) * (maxStep τ N ^ 2 + H ^ 4)
            = H⁻¹ * maxStep τ N ^ 2 * maxStep τ N ^ 2 + (H⁻¹ * H ^ 4) * maxStep τ N ^ 2 +
                H ^ 3 * maxStep τ N ^ 2 + H ^ 7 := by ring
          _ = (H⁻¹ * maxStep τ N ^ 2 + 2 * H ^ 3) * maxStep τ N ^ 2 + H ^ 7 := by rw [hH3]; ring
      calc ((32 / 33 : ℝ) * B1 + B2) * ((32 / 33 : ℝ) * A1 + A2) + (32 / 847 : ℝ) * (A1 * B1)
          ≤ (B1 + B2) * (A1 + A2) := hstep1
        _ ≤ (C10 * (H⁻¹ * maxStep τ N ^ 2 + H ^ 3)) * (C9 * (maxStep τ N ^ 2 + H ^ 4)) :=
            mul_le_mul hB_le hA_le (add_nonneg hA1_nn hA2_nn) (by positivity)
        _ = C9 * C10 * ((H⁻¹ * maxStep τ N ^ 2 + H ^ 3) * (maxStep τ N ^ 2 + H ^ 4)) := by ring
        _ = C9 * C10 * ((H⁻¹ * maxStep τ N ^ 2 + 2 * H ^ 3) * maxStep τ N ^ 2 + H ^ 7) := by
            rw [halg]
        _ ≤ C9 * C10 * (1 * maxStep τ N ^ 2 + H ^ 7) := mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hsmall_prod (sq_nonneg _)) le_rfl)
            (mul_nonneg hC9 hC10)
        _ = C9 * C10 * (maxStep τ N ^ 2 + H ^ 7) := by ring
    have hinner_split : innerH hx hy (compactOp (df m')) (e k) =
        innerH hx hy (compactOp lin) (e k) +
          innerH hx hy (compactOp (interiorMask rem)) (e k) +
          innerH hx hy (compactOp (boundaryMask rem)) (e k) := by
      rw [hdf_split, compactOp_add, compactOp_add, innerH_add_left, innerH_add_left]
    rw [hinner_split]
    have hsum_rem : innerH hx hy (compactOp (interiorMask rem)) (e k) +
        innerH hx hy (compactOp (boundaryMask rem)) (e k) ≤
        (1 / 2 : ℝ) * C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7) * a k := by
      calc innerH hx hy (compactOp (interiorMask rem)) (e k) +
              innerH hx hy (compactOp (boundaryMask rem)) (e k)
          ≤ (Kf / 2) * (((32 / 33 : ℝ) * B1 + B2) * ((32 / 33 : ℝ) * A1 + A2)) * a k +
              (Kf / 2) * ((32 / 847 : ℝ) * (A1 * B1)) * a k := add_le_add hterm_int hterm_bdry
        _ = (Kf / 2) * ((((32 / 33 : ℝ) * B1 + B2) * ((32 / 33 : ℝ) * A1 + A2)) +
              (32 / 847 : ℝ) * (A1 * B1)) * a k := by ring
        _ ≤ (Kf / 2) * (C9 * C10 * (maxStep τ N ^ 2 + H ^ 7)) * a k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by positivity)) hak
        _ = (1 / 2 : ℝ) * C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7) * a k := by ring
    linarith
  -- Quadratic DOC energy inequality (`\eqref{EE:TG_e2}`)
  have hτpos : ∀ k ∈ Finset.Icc 1 N, 0 < τ k := fun k hk ↦ hmesh.tau_pos hk
  have hquad : ∀ n ∈ Finset.Icc 1 N,
      a n ^ 2 ≤
        2 * Real.sqrt 3 * Kf *
          ∑ k ∈ Finset.Icc 1 n, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' +
        C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7) *
          ∑ k ∈ Finset.Icc 1 n, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') +
        2 * Real.sqrt 3 *
          ∑ k ∈ Finset.Icc 1 n, a k *
            ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') := by
    intro n hn
    have hnIcc := Finset.mem_Icc.mp hn
    have hstep_k : ∀ k ∈ Finset.Icc 1 n,
        2 * innerH hx hy (compactOp (e k - e (k - 1))) (e k) -
          2 * c * ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (compactLaplacian hx hy (e m')) (e k) =
        2 * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (e k) +
          2 * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * innerH hx hy (R m') (e k) := by
      intro k hk
      have hkIcc := Finset.mem_Icc.mp hk
      have hτk : ∀ j ∈ Finset.Icc 1 k, 0 < τ j := fun j hj ↦
        hτpos j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans (hkIcc.2.trans hnIcc.2)⟩)
      have hdoc_id :
          ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') • bdf2Diff τ (fun j ↦ compactOp (e j)) m' =
            compactOp (e k - e (k - 1)) := by
        rw [sum_docKernel_smul_bdf2Diff (fun j ↦ compactOp (e j)) hkIcc.1 hτk, ← compactOp_sub]
      have hint_eq : ∀ p : Fin (Mx * Nx - 1) × Fin (My * Ny - 1),
          (compactOp (e k - e (k - 1)) -
            c • ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') • compactLaplacian hx hy (e m'))
              (iIdx p.1, iIdx p.2) =
          (∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') • compactOp (df m') +
            ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') • R m') (iIdx p.1, iIdx p.2) := by
        intro p
        rw [← hdoc_id]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' hm' ↦ ?_
        have hm'Icc := Finset.mem_Icc.mp hm'
        have hm'N : m' ∈ Finset.Icc 1 N :=
          Finset.mem_Icc.mpr ⟨hm'Icc.1, hm'Icc.2.trans (hkIcc.2.trans hnIcc.2)⟩
        have hpt := heq m' hm'N p
        dsimp only at hpt
        have hmul := congrArg (fun x ↦ docKernel τ k (k - m') * x) hpt
        linarith
      have hinner := innerH_congr_interior (hx := hx) (hy := hy) (q := e k) hint_eq
      rw [innerH_sub_left, innerH_smul_left, innerH_add_left, innerH_sum_left, innerH_sum_left,
        innerH_sum_left] at hinner
      simp only [innerH_smul_left] at hinner
      linarith
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 n, 2 * innerH hx hy (compactOp (e k - e (k - 1))) (e k) -
          2 * c * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (compactLaplacian hx hy (e m')) (e k) =
        2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (e k) +
          2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (R m') (e k) := by
      simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using
        Finset.sum_congr rfl hstep_k
    have htime : a n ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 n, 2 * innerH hx hy (compactOp (e k - e (k - 1))) (e k) := by
      have htele : a n ^ 2 = ∑ k ∈ Finset.Icc 1 n, (a k ^ 2 - a (k - 1) ^ 2) := by
        rw [sum_Icc_telescope (fun k ↦ a k ^ 2) n]; simp [a, he0]
      rw [htele]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkIcc := Finset.mem_Icc.mp hk
      have hsub := innerH_compactOp_sub_self hhx.le hhy.le
        (he_zb k (hkIcc.2.trans hnIcc.2)) (he_zb (k - 1) (by omega))
      linarith [sq_nonneg (normA hx hy (e k - e (k - 1)))]
    have hlap : 0 ≤ -(2 * c * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
        docKernel τ k (k - m') * innerH hx hy (compactLaplacian hx hy (e m')) (e k)) := by
      have hpsd := neg_kernel_sum_compactLaplacian_nonneg (n := n)
        (θ := fun k m' ↦ docKernel τ k (k - m'))
        (fun w ↦ docKernel_posSemidef
          (fun k hk ↦ hτpos k (Finset.Icc_subset_Icc_right hnIcc.2 hk))
          (fun k hk ↦ hratio.le (Finset.Icc_subset_Icc_right hnIcc.2 hk)) w)
        hhx hhy (fun m' hm' ↦ he_zb m' ((Finset.mem_Icc.mp hm').2.trans hnIcc.2))
      rw [← mul_neg]; exact mul_nonneg (by positivity) hpsd
    have hnonlin :
        2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (e k) ≤
          2 * Real.sqrt 3 * Kf *
            ∑ k ∈ Finset.Icc 1 n, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' +
          C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7) *
            ∑ k ∈ Finset.Icc 1 n, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') := by
      calc 2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (e k)
          = ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              2 * docKernel τ k (k - m') * innerH hx hy (compactOp (df m')) (e k) := by
            simp only [Finset.mul_sum, mul_assoc]
        _ ≤ ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              (2 * Real.sqrt 3 * Kf * (a k * (docKernel τ k (k - m') * a m')) +
                C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7) * (a k * docKernel τ k (k - m'))) := by
            refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun m' hm' ↦ ?_
            have hkIcc := Finset.mem_Icc.mp hk
            have hm'Icc := Finset.mem_Icc.mp hm'
            have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hkIcc.1, hkIcc.2.trans hnIcc.2⟩
            have hm'N : m' ∈ Finset.Icc 1 N :=
              Finset.mem_Icc.mpr ⟨hm'Icc.1, hm'Icc.2.trans (hkIcc.2.trans hnIcc.2)⟩
            have hθ : 0 ≤ docKernel τ k (k - m') :=
              (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans hnIcc.2) hτpos).le
            have hmul := mul_le_mul_of_nonneg_left (hnonlin_pt m' hm'N k hkN)
              (by positivity : 0 ≤ 2 * docKernel τ k (k - m'))
            linarith
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have hres :
        2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
            docKernel τ k (k - m') * innerH hx hy (R m') (e k) ≤
          2 * Real.sqrt 3 *
            ∑ k ∈ Finset.Icc 1 n, a k *
              ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') := by
      calc 2 * ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              docKernel τ k (k - m') * innerH hx hy (R m') (e k)
          = ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              2 * docKernel τ k (k - m') * innerH hx hy (R m') (e k) := by
            simp only [Finset.mul_sum, mul_assoc]
        _ ≤ ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              2 * Real.sqrt 3 * (a k * (docKernel τ k (k - m') * normH hx hy (R m'))) := by
            refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun m' hm' ↦ ?_
            have hkIcc := Finset.mem_Icc.mp hk
            have hm'Icc := Finset.mem_Icc.mp hm'
            have hθ : 0 ≤ docKernel τ k (k - m') :=
              (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans hnIcc.2) hτpos).le
            have hcs : innerH hx hy (R m') (e k) ≤ Real.sqrt 3 * normH hx hy (R m') * a k := by
              calc innerH hx hy (R m') (e k)
                  ≤ normH hx hy (R m') * normH hx hy (e k) :=
                    innerH_le_normH_mul_normH hhx.le hhy.le _ _
                _ ≤ normH hx hy (R m') * (Real.sqrt 3 * a k) := mul_le_mul_of_nonneg_left
                    (normH_le_sqrt_three_mul_normA hhx.le hhy.le (he_zb k (hkIcc.2.trans hnIcc.2)))
                    (normH_nonneg hx hy _)
                _ = Real.sqrt 3 * normH hx hy (R m') * a k := by ring
            have hmul := mul_le_mul_of_nonneg_left hcs
              (by positivity : 0 ≤ 2 * docKernel τ k (k - m'))
            linarith
        _ = _ := by simp only [Finset.mul_sum]
    linarith
  -- Derive linear Grönwall recurrence (`\eqref{EE:non_e9}`)
  set B0 : ℝ := (4 * Real.sqrt 3 * C5 + 2 * Real.sqrt 3 * C6 * T + C9 * C10 * Kf * T) *
      maxStep τ N ^ 2 + 6 * Real.sqrt 3 * C7 * T * h ^ 4 + C9 * C10 * Kf * T * H ^ 7
  have hB0_nn : 0 ≤ B0 := by positivity
  have hsum_ξ : ∀ n, ∑ k ∈ Finset.Icc 0 n, (if k = 0 then 2 * B0 else 0) = 2 * B0 := fun n ↦ by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [hk0]
    · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩) h0
  have hrec : ∀ n ∈ Finset.Icc 1 N,
      a n ≤ 4 * Real.sqrt 3 * Kf * ∑ k ∈ Finset.Icc 1 (n - 1), τ k * a k +
        ∑ k ∈ Finset.Icc 0 n, (if k = 0 then 2 * B0 else 0) := by
    intro n hn
    rw [hsum_ξ n]
    have hnIcc := Finset.mem_Icc.mp hn
    obtain ⟨ns, hns, hns_max⟩ := Finset.exists_max_image (Finset.Icc 1 n) a
      (Finset.nonempty_Icc.mpr hnIcc.1)
    have hnsIcc := Finset.mem_Icc.mp hns
    have hnsN : ns ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hnsIcc.1, hnsIcc.2.trans hnIcc.2⟩
    have han_le : a n ≤ a ns := hns_max n (Finset.mem_Icc.mpr ⟨hnIcc.1, le_rfl⟩)
    have hlin_ns : a ns ≤
        2 * Real.sqrt 3 * Kf * ∑ k ∈ Finset.Icc 1 ns, τ k * a k +
        C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7) * ∑ k ∈ Finset.Icc 1 ns, τ k +
        2 * Real.sqrt 3 * ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k,
          docKernel τ k (k - m') * normH hx hy (R m') := by
      by_cases hans0 : a ns = 0
      · rw [hans0]
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
          exact mul_nonneg (hτpos k (Finset.Icc_subset_Icc_right (hnsIcc.2.trans hnIcc.2) hk)).le
            (normA_nonneg hx hy _)
        · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
          exact (hτpos k (Finset.Icc_subset_Icc_right (hnsIcc.2.trans hnIcc.2) hk)).le
        · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦
            Finset.sum_nonneg fun m' hm' ↦ ?_)
          have hkIcc := Finset.mem_Icc.mp hk
          have hm'Icc := Finset.mem_Icc.mp hm'
          exact mul_nonneg
            (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans (hnsIcc.2.trans hnIcc.2)) hτpos).le
            (normH_nonneg hx hy _)
      · have hans_pos : 0 < a ns := lt_of_le_of_ne (normA_nonneg hx hy _) (Ne.symm hans0)
        have hq := hquad ns hnsN
        have hterm1 :
            ∑ k ∈ Finset.Icc 1 ns, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' ≤
              a ns * ∑ k ∈ Finset.Icc 1 ns, τ k * a k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkIcc := Finset.mem_Icc.mp hk
          have hinner_le :
              ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m' ≤ τ k * a ns := by
            calc ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a m'
                ≤ ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * a ns := by
                  refine Finset.sum_le_sum fun m' hm' ↦ ?_
                  have hm'Icc := Finset.mem_Icc.mp hm'
                  exact mul_le_mul_of_nonneg_left
                    (hns_max m' (Finset.mem_Icc.mpr ⟨hm'Icc.1, hm'Icc.2.trans
                      (hkIcc.2.trans hnsIcc.2)⟩))
                    (docKernel_pos hm'Icc.1 hm'Icc.2
                      (hkIcc.2.trans (hnsIcc.2.trans hnIcc.2)) hτpos).le
              _ = (∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m')) * a ns := (Finset.sum_mul ..).symm
              _ = τ k * a ns := by rw [sum_docKernel_row τ hkIcc.1]
          have hmul := mul_le_mul_of_nonneg_left hinner_le (normA_nonneg hx hy (e k))
          linarith
        have hterm2 :
            ∑ k ∈ Finset.Icc 1 ns, a k * ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') ≤
              a ns * ∑ k ∈ Finset.Icc 1 ns, τ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkIcc := Finset.mem_Icc.mp hk
          rw [sum_docKernel_row τ hkIcc.1]
          exact mul_le_mul_of_nonneg_right
            (hns_max k (Finset.mem_Icc.mpr ⟨hkIcc.1, hkIcc.2.trans hnsIcc.2⟩))
            (hτpos k (Finset.Icc_subset_Icc_right (hnsIcc.2.trans hnIcc.2) hk)).le
        have hterm3 :
            ∑ k ∈ Finset.Icc 1 ns, a k *
                ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') ≤
              a ns * ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k,
                docKernel τ k (k - m') * normH hx hy (R m') := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkIcc := Finset.mem_Icc.mp hk
          have hsum_nn : 0 ≤ ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') :=
            Finset.sum_nonneg fun m' hm' ↦ by
              have hm'Icc := Finset.mem_Icc.mp hm'
              exact mul_nonneg
                (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans (hnsIcc.2.trans hnIcc.2)) hτpos).le
                (normH_nonneg hx hy _)
          exact mul_le_mul_of_nonneg_right
            (hns_max k (Finset.mem_Icc.mpr ⟨hkIcc.1, hkIcc.2.trans hnsIcc.2⟩)) hsum_nn
        have hmul_le : a ns * a ns ≤ a ns * (2 * Real.sqrt 3 * Kf *
              ∑ k ∈ Finset.Icc 1 ns, τ k * a k +
            C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7) * ∑ k ∈ Finset.Icc 1 ns, τ k +
            2 * Real.sqrt 3 * ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k,
              docKernel τ k (k - m') * normH hx hy (R m')) := by
          have h1 := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 2 * Real.sqrt 3 * Kf)
          have h2 := mul_le_mul_of_nonneg_left hterm2
            (by positivity : 0 ≤ C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7))
          have h3 := mul_le_mul_of_nonneg_left hterm3 (by positivity : 0 ≤ 2 * Real.sqrt 3)
          rw [sq] at hq
          linarith
        exact le_of_mul_le_mul_left hmul_le hans_pos
    have hext1 : ∑ k ∈ Finset.Icc 1 ns, τ k * a k ≤ ∑ k ∈ Finset.Icc 1 n, τ k * a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnsIcc.2)
        fun k hk _ ↦ mul_nonneg (hτpos k (Finset.Icc_subset_Icc_right hnIcc.2 hk)).le
          (normA_nonneg hx hy _)
    have hext2 : ∑ k ∈ Finset.Icc 1 ns, τ k ≤ T := by
      rw [← hmesh.sum_tau_eq_T]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (hnsIcc.2.trans hnIcc.2)) fun k hk _ ↦ (hτpos k hk).le
    have hext3 :
        ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k, docKernel τ k (k - m') * normH hx hy (R m') ≤
          (2 * C5 + C6 * T) * maxStep τ N ^ 2 + 3 * C7 * T * h ^ 4 := by
      have hsub :
          ∑ k ∈ Finset.Icc 1 ns, ∑ m' ∈ Finset.Icc 1 k,
              docKernel τ k (k - m') * normH hx hy (R m') ≤
            ∑ k ∈ Finset.Icc 1 n, ∑ m' ∈ Finset.Icc 1 k,
              docKernel τ k (k - m') * normH hx hy (R m') :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnsIcc.2)
          fun k hk _ ↦ Finset.sum_nonneg fun m' hm' ↦ by
            have hkIcc := Finset.mem_Icc.mp hk
            have hm'Icc := Finset.mem_Icc.mp hm'
            exact mul_nonneg (docKernel_pos hm'Icc.1 hm'Icc.2 (hkIcc.2.trans hnIcc.2) hτpos).le
              (normH_nonneg hx hy _)
      refine hsub.trans (sum_docKernel_trunc_le hnIcc.1 hnIcc.2 hmesh hC5 hC6 hC7 ?_ ?_)
      · exact truncErr_normH_one_le hLx hLy hMxNx hMyNy hN hmesh hreg
      · intro m' hm'
        exact truncErr_normH_le hLx hLy hMxNx hMyNy
          (Finset.mem_Icc.mp hm').1 ((Finset.mem_Icc.mp hm').2.trans hnIcc.2) hmesh hreg
    have hsplit : ∑ k ∈ Finset.Icc 1 n, τ k * a k =
        (∑ k ∈ Finset.Icc 1 (n - 1), τ k * a k) + τ n * a n := by
      have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    have hcoeff : 2 * Real.sqrt 3 * Kf * τ n ≤ 1 / 2 := by
      have hmul : 4 * Real.sqrt 3 * Kf * τ n ≤ 4 * Real.sqrt 3 * Kf * maxStep τ N :=
        mul_le_mul_of_nonneg_left (tau_le_maxStep hn) (by positivity)
      linarith
    have hhalf : 2 * Real.sqrt 3 * Kf * (τ n * a n) ≤ (1 / 2) * a n := by
      have := mul_le_mul_of_nonneg_right hcoeff (normA_nonneg hx hy (e n))
      linarith
    have h1 := mul_le_mul_of_nonneg_left hext1 (by positivity : 0 ≤ 2 * Real.sqrt 3 * Kf)
    have h2 := mul_le_mul_of_nonneg_left hext2
      (by positivity : 0 ≤ C9 * C10 * Kf * (maxStep τ N ^ 2 + H ^ 7))
    have h3 := mul_le_mul_of_nonneg_left hext3 (by positivity : 0 ≤ 2 * Real.sqrt 3)
    rw [hsplit] at h1
    dsimp only [B0]
    linarith
  -- Apply variable-step discrete Grönwall lemma
  have hgron := variableStep_discrete_gronwall (τ := τ)
    (ξ := fun k ↦ if k = 0 then 2 * B0 else 0)
    (w := a) (lam := 4 * Real.sqrt 3 * Kf) (N := N)
    (by positivity) (fun k hk ↦ (hmesh.tau_pos hk).le)
    (fun k _ ↦ by split_ifs <;> positivity) hrec
  intro n hn
  have hnIcc := Finset.mem_Icc.mp hn
  have hτsum_le : ∑ k ∈ Finset.Icc 1 (n - 1), τ k ≤ T := by
    rw [← hmesh.sum_tau_eq_T]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun j hj _ ↦ (hmesh.tau_pos hj).le
  have hexp_le : Real.exp (4 * Real.sqrt 3 * Kf * ∑ k ∈ Finset.Icc 1 (n - 1), τ k) ≤
      Real.exp (4 * Real.sqrt 3 * Kf * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτsum_le (by positivity))
  have ha_le : a n ≤ Real.exp (4 * Real.sqrt 3 * Kf * T) * (2 * B0) := by
    have hg := hgron n hn
    rw [hsum_ξ n] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
  set Mmax := max (4 * Real.sqrt 3 * C5 + 2 * Real.sqrt 3 * C6 * T + C9 * C10 * Kf * T)
      (6 * Real.sqrt 3 * C7 * T)
  have hB0_le : B0 ≤ Mmax * (maxStep τ N ^ 2 + h ^ 4 + H ^ 7) := by
    have h1 : (4 * Real.sqrt 3 * C5 + 2 * Real.sqrt 3 * C6 * T + C9 * C10 * Kf * T) *
        maxStep τ N ^ 2 ≤ Mmax * maxStep τ N ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : (6 * Real.sqrt 3 * C7 * T) * h ^ 4 ≤ Mmax * h ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h3 : C9 * C10 * Kf * T * H ^ 7 ≤ Mmax * H ^ 7 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hnn : 0 ≤ 4 * Real.sqrt 3 * C5 + 2 * Real.sqrt 3 * C6 * T := by positivity
      exact (le_add_of_nonneg_left hnn).trans (le_max_left _ _)
    dsimp only [B0]; linarith
  calc normH hx hy (e n)
      ≤ Real.sqrt 3 * a n := normH_le_sqrt_three_mul_normA hhx.le hhy.le (he_zb n hnIcc.2)
    _ ≤ Real.sqrt 3 * (Real.exp (4 * Real.sqrt 3 * Kf * T) * (2 * B0)) :=
        mul_le_mul_of_nonneg_left ha_le (Real.sqrt_nonneg 3)
    _ = 2 * Real.sqrt 3 * Real.exp (4 * Real.sqrt 3 * Kf * T) * B0 := by ring
    _ ≤ 2 * Real.sqrt 3 * Real.exp (4 * Real.sqrt 3 * Kf * T) *
          (Mmax * (maxStep τ N ^ 2 + h ^ 4 + H ^ 7)) :=
        mul_le_mul_of_nonneg_left hB0_le (by positivity)
    _ = twoGridConstC11 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ * (maxStep τ N ^ 2 + h ^ 4 + H ^ 7) := by
        rw [twoGridConstC11_def, twoGridConstC11Of_apply]; ring

/-- End-to-end two-grid well-posedness and convergence theorem combining `thm:Conver_Coarse`,
`cor:Inter_err`, `dirichlet_fine_unique_solva`, and `thm:Conver_Fine` for general (possibly
inhomogeneous) Dirichlet boundary conditions. -/
theorem thm_conver_fine_wellposed {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 M4 ρ : ℝ} {Nx Ny Mx My N : ℕ}
    {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hc : 0 ≤ c) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (hN : 1 ≤ N) (hδ : 0 < δ) (hKf : 0 ≤ Kf)
    (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hM4 : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ s ∈ Set.Icc 0 T,
      |iteratedDeriv 4 (fun z ↦ u z y s) x| ≤ M4 ∧ |iteratedDeriv 4 (fun z ↦ u x z s) y| ≤ M4)
    (hf : HasLocalC2Bound f m M δ Kf) (hstep : 4 * Real.sqrt 3 * Kf * maxStep τ N ≤ 1)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hsmall_coarse : Real.sqrt ρ * (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ *
      dirichletConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
        (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) ≤ δ)
    (hsmall_interp : twoGridConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
      ((max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
        max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3) ≤ δ)
    (hsmall_prod : (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
      2 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3 ≤ 1) :
    ∃ (uH : ℕ → GridFun Nx Ny) (uFine : ℕ → GridFun (Mx * Nx) (My * Ny)),
      IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
          (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uH ∧
        (∀ uH' : ℕ → GridFun Nx Ny,
          IsDirichletNonlinearSol Lx Ly c Nx Ny N f g t τ
              (exactGrid Lx Ly Nx Ny u t 0) (exactGrid Lx Ly Nx Ny u t) uH' →
            (∀ n ∈ Finset.Icc 1 N, ∀ p, uH' n p ∈ Set.Icc (m - δ) (M + δ)) →
            ∀ n ≤ N, uH' n = uH n) ∧
        (∀ n ∈ Finset.Icc 1 N, ∀ p, interp2D Nx Ny Mx My (uH n) p ∈ Set.Icc (m - δ) (M + δ)) ∧
        IsDirichletFineSol Lx Ly c Nx Ny Mx My N f g t τ
          (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t 0)
          (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t) uH uFine ∧
        (∀ uFine' : ℕ → GridFun (Mx * Nx) (My * Ny),
          IsDirichletFineSol Lx Ly c Nx Ny Mx My N f g t τ
              (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t 0)
              (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t) uH uFine' →
            ∀ n ≤ N, uFine' n = uFine n) ∧
        (∀ n ∈ Finset.Icc 1 N,
          normH (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny))
              (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - uFine n) ≤
            twoGridConstC11 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
              (maxStep τ N ^ 2 +
                max (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) ^ 4 +
                max (gridStep Lx Nx) (gridStep Ly Ny) ^ 7)) := by
  obtain ⟨uH, huH_sol, _, huH_err, huH_uniq, _⟩ :=
    thm_conver_coarse hLx hLy hc (by omega) (by omega) hN hδ hKf hmesh hratio hreg hf hstep hρ
      hsmall_coarse
  have huH_bd : ∀ n ∈ Finset.Icc 1 N, IsZeroBoundary (exactGrid Lx Ly Nx Ny u t n - uH n) :=
    fun n hn ↦ isZeroBoundary_of_eq_on_boundary fun p hp ↦
      (((isDirichletNonlinearSol_iff ..).mp huH_sol).2.1 n hn p hp).symm
  have hH1 : max (gridStep Lx Nx) (gridStep Ly Ny) ≤ 1 := by
    set H := max (gridStep Lx Nx) (gridStep Ly Ny)
    have hH_pos : 0 < H := lt_of_lt_of_le (gridStep_pos hLx (by omega)) (le_max_left _ _)
    by_contra hgt
    push Not at hgt
    have h1 : (1 : ℝ) < H ^ 3 := by nlinarith [sq_nonneg H]
    have hnn : 0 ≤ H⁻¹ * maxStep τ N ^ 2 := by positivity
    linarith
  obtain ⟨_, _, huH_int_mem⟩ :=
    cor_inter_err hLx hLy hNx hNy hMx hMy hmesh hreg hM4 hρ hH1 hsmall_interp huH_bd huH_err
  obtain ⟨uFine, huFine_sol, huFine_uniq⟩ :=
    dirichlet_fine_unique_solva hLx hLy hc hNx hNy hMx hMy hN hmesh hKf hf hstep huH_int_mem
      (u0 := exactGrid Lx Ly (Mx * Nx) (My * Ny) u t 0)
      (bdry := exactGrid Lx Ly (Mx * Nx) (My * Ny) u t)
  have herr := thm_conver_fine hLx hLy hc hNx hNy hMx hMy hN hδ hKf hmesh hratio hreg hM4 hf
    hstep hρ hsmall_interp hsmall_prod huH_bd huH_err huFine_sol
  exact ⟨uH, uFine, huH_sol, huH_uniq, huH_int_mem, huFine_sol, huFine_uniq, herr⟩

/-- Asymptotic `o(H^{1/2})` verification for the two-grid scheme: if `H_k > 0`, `H_k \to 0`, and
`\tau_k / \sqrt{H_k} \to 0`, then `H_k \le 1` and all three smallness conditions of
`thm_conver_fine` and `thm_conver_fine_wellposed` hold eventually. -/
theorem thm_conver_fine_asymptotic {HSeq τSeq : ℕ → ℝ} {ρ C8 C10 δ : ℝ}
    (hδ : 0 < δ) (hpos : ∀ k, 0 < HSeq k)
    (hH : Filter.Tendsto HSeq Filter.atTop (nhds 0))
    (hτ : Filter.Tendsto (fun k ↦ τSeq k / Real.sqrt (HSeq k)) Filter.atTop (nhds 0)) :
    ∀ᶠ k in Filter.atTop,
      HSeq k ≤ 1 ∧
      Real.sqrt ρ * (HSeq k)⁻¹ * C8 * (τSeq k ^ 2 + HSeq k ^ 4) ≤ δ ∧
      C10 * ((HSeq k)⁻¹ * τSeq k ^ 2 + HSeq k ^ 3) ≤ δ ∧
      (HSeq k)⁻¹ * τSeq k ^ 2 + 2 * HSeq k ^ 3 ≤ 1 := by
  have h1 : ∀ᶠ k in Filter.atTop, HSeq k ≤ 1 :=
    (hH.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hk ↦ hk.le
  have h2 : ∀ᶠ k in Filter.atTop,
      Real.sqrt ρ * (HSeq k)⁻¹ * C8 * (τSeq k ^ 2 + HSeq k ^ 4) ≤ δ :=
    thm_conver_non_new_asymptotic hδ hpos hH hτ
  have hratio_sq : Filter.Tendsto (fun k ↦ (HSeq k)⁻¹ * τSeq k ^ 2) Filter.atTop (nhds 0) := by
    have heq : (fun k ↦ (HSeq k)⁻¹ * τSeq k ^ 2) = fun k ↦ (τSeq k / Real.sqrt (HSeq k)) ^ 2 := by
      ext k
      have hk : 0 < HSeq k := hpos k
      rw [div_pow, Real.sq_sqrt hk.le]
      field_simp [hk.ne']
    rw [heq]
    simpa using hτ.pow 2
  have hcube : Filter.Tendsto (fun k ↦ HSeq k ^ 3) Filter.atTop (nhds 0) := by
    simpa using hH.pow 3
  have h3 : ∀ᶠ k in Filter.atTop, C10 * ((HSeq k)⁻¹ * τSeq k ^ 2 + HSeq k ^ 3) ≤ δ := by
    have hlim : Filter.Tendsto (fun k ↦ C10 * ((HSeq k)⁻¹ * τSeq k ^ 2 + HSeq k ^ 3))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C10)).mul (hratio_sq.add hcube)
    exact (hlim.eventually (gt_mem_nhds hδ)).mono fun _ hk ↦ hk.le
  have h4 : ∀ᶠ k in Filter.atTop, (HSeq k)⁻¹ * τSeq k ^ 2 + 2 * HSeq k ^ 3 ≤ 1 := by
    have hlim : Filter.Tendsto (fun k ↦ (HSeq k)⁻¹ * τSeq k ^ 2 + 2 * HSeq k ^ 3)
        Filter.atTop (nhds 0) := by
      simpa using hratio_sq.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hcube)
    exact (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hk ↦ hk.le
  filter_upwards [h1, h2, h3, h4] with k hk1 hk2 hk3 hk4
  exact ⟨hk1, hk2, hk3, hk4⟩

end FineConvergence

end Papers.arxiv_2310_09599
