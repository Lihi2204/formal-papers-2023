module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import Papers.arxiv_2307_15596.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2307_15596.ContinuousFramework
import Papers.arxiv_2307_15596.Preliminaries

/-!
# Section 3.3 (Part 1): Inexact Proximal Gradient Method and Stationarity

Formalization of Section 3.3 part 1 (`Inexact Proximal Gradient Method`, `main.tex:709-992`)
of `arXiv:2307.15596v1` ("Inexact Proximal Methods for Weakly Convex Functions" by Pham Duy
Khanh, Boris S. Mordukhovich, Vo Thanh Phat, and Dat Ba Tran), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Composite proximal characterization (`Remark 3.13`, `main.tex:720-741`):
  `compositeProxOp_isMinOn_quadApprox`, `compositeProxOp_fermat`, `continuous_forwardStep`,
  `continuous_compositeProxOp`, `continuous_gradMap`, `stationary_of_gradMap_eq_zero`.
- IPGM scheme reduction (`Proposition 3.14`, `main.tex:764-818`):
  `InexactPGM.rho_mul_lam_lt`, `InexactPGM.eps_pos_all`, `InexactPGM.r_pos_all`,
  `InexactPGM.p_mem_dom`, `InexactPGM.norm_p_sub_compositeProxOp_le`,
  `InexactPGM.x_succ_eq_add_step_smul_dir`, `InexactPGM.lam_le_step`,
  `InexactPGM.step_le_two_mul_lam`, `InexactPGM.norm_gSeq_sub_gradMap_le`,
  `InexactPGM.inner_gradMap_dir_le`, `InexactPGM.toInexactZeroScheme`.
- Weak `ε`-subdifferential decomposition (`Proposition 3.15`, `main.tex:823-853`):
  `InexactPGM.exists_weakEpsSubdiff_decomp`.
- One-step direction-norm estimate (`Proposition 3.16`, `main.tex:858-923`):
  `ipgmC1_pos`, `ipgmC2_pos`, `ipgmConst_pos`, `ipgmSurrogateConst_pos`,
  `InexactPGM.dir_norm_sq_est_ereal`, `InexactPGM.dir_norm_sq_est`.
- Adaptive descent (`Remark 3.18`, `main.tex:987-992`) and convergence (`Theorem 3.17`,
  `main.tex:927-985`): `InexactPGM.adaptive_descent_ereal`, `InexactPGM.adaptive_descent`,
  `InexactPGM.apply_x_ne_top_of_gt_notMem_nullIter`, `stationarity_of_pgm`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.15596v1`):

- `\eqref{argmin subproblem}`, `\eqref{def xi k}`, and `Remark 3.13`
  (`\label{prop: prox property}`, `main.tex:720-741`).
- `Proposition 3.14` (`\label{tk < 2 lambda}`, `main.tex:764-818`).
- `Proposition 3.15` (`\label{prop: algorithm}`, `main.tex:823-853`).
- `Proposition 3.16` (`\label{prop dk goes 0}`, `main.tex:858-923`).
- `Theorem 3.17` (`\label{stationarity of pgm}`, `main.tex:927-985`) and `Remark 3.18`
  (`\label{remark descent}`, `main.tex:987-992`).

Note on initial iterate `x 0`: when `x 0 ∉ dom g`, the extended-real estimates
`InexactPGM.dir_norm_sq_est_ereal` and `InexactPGM.adaptive_descent_ereal` remain valid for
all `k`, while the real-valued descent estimates hold from the first post-non-null iterate
`k ≥ k₀ + 1` onward (`InexactPGM.apply_x_ne_top_of_gt_notMem_nullIter`).
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace

/-! ### Composite Proximal Characterization and Continuity -/

section CompositeProxSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The composite proximal point `compositeProxOp f g lam x` globally minimizes the quadratic
approximation `y ↦ f x + ⟪gradient f x, y - x⟫_ℝ + ‖y - x‖ ^ 2 / (2 * lam) + g y`. -/
theorem compositeProxOp_isMinOn_quadApprox {f : H → ℝ} {g : H → EReal} {ϱ lam : ℝ}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    IsMinOn
      (fun y : H ↦
        ((f x + ⟪gradient f x, y - x⟫_ℝ + ‖y - x‖ ^ 2 / (2 * lam) : ℝ) : EReal) + g y)
      Set.univ (compositeProxOp f g lam x) := by
  have hp_mem : compositeProxOp f g lam x ∈
      VariationalAnalysis.highOrderProxOp g 2 lam (forwardStep f lam x) :=
    compositeProxOp_apply f g lam x ▸
      proxOp_mem_highOrderProxOp_of_weaklyConvex hg hlam hrho_lam (forwardStep f lam x)
  have hp_min := VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hp_mem
  have hrew : ∀ y : H,
      ((f x + ⟪gradient f x, y - x⟫_ℝ + ‖y - x‖ ^ 2 / (2 * lam) : ℝ) : EReal) + g y =
        VariationalAnalysis.highOrderProxObj g 2 lam (forwardStep f lam x) y +
          ((f x - (lam / 2) * ‖gradient f x‖ ^ 2 : ℝ) : EReal) := fun y ↦ by
    rw [VariationalAnalysis.highOrderProxObj_apply, forwardStep_apply, Real.rpow_two,
      add_assoc (g y), ← EReal.coe_add, add_comm (g y)]
    congr 2
    have hnorm : ‖(x - lam • gradient f x) - y‖ ^ 2 =
        ‖y - x‖ ^ 2 + 2 * lam * ⟪gradient f x, y - x⟫_ℝ + lam ^ 2 * ‖gradient f x‖ ^ 2 := by
      rw [show (x - lam • gradient f x) - y = -((y - x) + lam • gradient f x) by module,
        norm_neg, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow,
        real_inner_smul_right, real_inner_comm (y - x) (gradient f x)]
      ring
    rw [hnorm]; field_simp [hlam.ne']; ring
  rw [isMinOn_univ_iff] at hp_min ⊢
  exact fun y ↦ by rw [hrew, hrew]; exact add_le_add_left (hp_min y) _

/-- First-order Fermat optimality inclusion for `compositeProxOp f g lam x`: there exists a
limiting subgradient `ξ ∈ innerLimitingSubdiff g (compositeProxOp f g lam x)` satisfying
`0 = gradient f x + lam⁻¹ • (compositeProxOp f g lam x - x) + ξ`. -/
theorem compositeProxOp_fermat {f : H → ℝ} {g : H → EReal} {ϱ lam : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) (x : H) :
    ∃ ξ ∈ VariationalAnalysis.innerLimitingSubdiff g (compositeProxOp f g lam x),
      0 = gradient f x + lam⁻¹ • (compositeProxOp f g lam x - x) + ξ := by
  have hp_mem : compositeProxOp f g lam x ∈
      VariationalAnalysis.highOrderProxOp g 2 lam (forwardStep f lam x) :=
    compositeProxOp_apply f g lam x ▸
      proxOp_mem_highOrderProxOp_of_weaklyConvex hg hlam hrho_lam (forwardStep f lam x)
  have hsub :=
    VariationalAnalysis.mem_limitingSubdiff_of_mem_highOrderProxOp one_lt_two hlam hp_mem
  rw [show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero, mul_one, one_div, ← map_smul] at hsub
  refine ⟨lam⁻¹ • (forwardStep f lam x - compositeProxOp f g lam x),
    VariationalAnalysis.mem_innerLimitingSubdiff_iff.2 hsub, ?_⟩
  rw [forwardStep_apply, ← (hf.differentiable one_ne_zero x).hasGradientAt.gradient]
  simp only [smul_sub, inv_smul_smul₀ hlam.ne']; module

/-- Continuity of the forward gradient step `forwardStep f lam` when `f` is `C¹`. -/
theorem continuous_forwardStep {f : H → ℝ} {lam : ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (forwardStep f lam) := by
  rw [forwardStep_def]
  exact continuous_id.sub (continuous_const.smul (hf.continuous_gradient one_ne_zero))

/-- Continuity of the composite proximal mapping `compositeProxOp f g lam` when `f` is `C¹`,
`g` is `ϱ`-weakly convex, `0 < lam`, and `ϱ * lam < 1`. -/
theorem continuous_compositeProxOp {f : H → ℝ} {g : H → EReal} {ϱ lam : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) :
    Continuous (compositeProxOp f g lam) := by
  rw [compositeProxOp_def]
  exact (proxOp_lipschitzWith_of_weaklyConvex hg hlam hrho_lam).continuous.comp
    (continuous_forwardStep hf)

/-- Continuity of the proximal gradient mapping `gradMap f g lam` when `f` is `C¹`,
`g` is `ϱ`-weakly convex, `0 < lam`, and `ϱ * lam < 1`. -/
theorem continuous_gradMap {f : H → ℝ} {g : H → EReal} {ϱ lam : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) :
    Continuous (gradMap f g lam) := by
  rw [gradMap_def]
  exact continuous_const.smul
    (continuous_id.sub (continuous_compositeProxOp hf hg hlam hrho_lam))

/-- If `gradMap f g lam x = 0`, then `x` is a fixed point of `compositeProxOp f g lam` and
`0 ∈ innerLimitingSubdiff (f + g) x`. -/
theorem stationary_of_gradMap_eq_zero {f : H → ℝ} {g : H → EReal} {ϱ lam : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) {x : H} (hzero : gradMap f g lam x = 0) :
    compositeProxOp f g lam x = x ∧
      (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal) + g z) x := by
  rw [gradMap_apply, smul_eq_zero] at hzero
  have hfix : compositeProxOp f g lam x = x :=
    hzero.elim (fun hinv ↦ False.elim (inv_ne_zero hlam.ne' hinv))
      (fun hsub ↦ (sub_eq_zero.1 hsub).symm)
  refine ⟨hfix, ?_⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := compositeProxOp_fermat hf hg hlam hrho_lam x
  rw [hfix] at hξ_mem
  rw [hfix, sub_self, smul_zero, add_zero] at hξ_eq
  have hneg_mem : -gradient f x ∈ VariationalAnalysis.innerLimitingSubdiff g x := by
    rwa [show -gradient f x = ξ by
      simpa [add_comm, sub_eq_add_neg, add_assoc] using congrArg (· - gradient f x) hξ_eq]
  have hfd : fderiv ℝ f x = innerSL ℝ (gradient f x) := by
    ext v
    exact (((hf.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt).fderiv ▸
      rfl : fderiv ℝ f x v = innerSL ℝ (gradient f x) v)
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    show (fun z ↦ (f z : EReal) + g z) = fun z ↦ g z + (f z : EReal) from
      funext fun z ↦ add_comm _ _,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf.contDiffAt,
    map_zero, zero_sub, hfd, ← map_neg]
  exact VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 hneg_mem

end CompositeProxSection

/-! ### IPGM Invariants and Zero-Finding Scheme Reduction -/

section IPGMSchemeSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Compatibility `ϱ * A.lam < 1` deduced from `0 < L`, `0 ≤ ϱ`, and `(L + ϱ) * A.lam < 1`. -/
theorem InexactPGM.rho_mul_lam_lt {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    ϱ * A.lam < 1 := by
  have hL : 0 < L := (satisfiesDescent_iff.1 hf).1
  have hϱ : 0 ≤ ϱ := (isWeaklyConvex_iff.1 hg).1
  nlinarith [A.lam_pos, A.step_lt]

/-- Every tolerance radius `A.eps k` in `InexactPGM` is strictly positive. -/
theorem InexactPGM.eps_pos_all {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (k : ℕ) : 0 < A.eps k := by
  induction k with
  | zero => exact A.eps_pos
  | succ k ih => rw [A.eps_succ k]; split_ifs <;> [exact mul_pos A.theta_mem.1 ih; exact ih]

/-- Every threshold radius `A.r k` in `InexactPGM` is strictly positive. -/
theorem InexactPGM.r_pos_all {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (k : ℕ) : 0 < A.r k := by
  induction k with
  | zero => exact A.r_pos
  | succ k ih => rw [A.r_succ k]; split_ifs <;> [exact mul_pos A.mu_mem.1 ih; exact ih]

private lemma inv_lam_sub_rho_pos {lam ϱ : ℝ} (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) :
    0 < lam⁻¹ - ϱ := by
  have h1 : 0 < (1 - ϱ * lam) / lam := div_pos (sub_pos.2 hrho_lam) hlam
  rwa [sub_div, one_div, mul_div_cancel_right₀ _ hlam.ne'] at h1

/-- Every inexact proximal iterate `A.p k` belongs to the effective domain `dom g`. -/
theorem InexactPGM.p_mem_dom {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hg : IsWeaklyConvex ϱ g) (k : ℕ) :
    g (A.p k) ≠ ⊥ ∧ g (A.p k) ≠ ⊤ := by
  refine ⟨(isWeaklyConvex_iff.1 hg).2.1.ne_bot (A.p k), fun htop ↦ ?_⟩
  have hobj_ne_top : VariationalAnalysis.highOrderProxObj g 2 A.lam
      (forwardStep f A.lam (A.x k)) (A.p k) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top (highOrderMoreauEnv_ne_top_of_weaklyConvex hg _)
      (EReal.coe_ne_top _)) (A.p_spec k)
  rw [VariationalAnalysis.highOrderProxObj_apply, htop,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hobj_ne_top
  exact hobj_ne_top rfl

/-- Proximal approximation error bound `‖A.p k - compositeProxOp f g A.lam (A.x k)‖`. -/
theorem InexactPGM.norm_p_sub_compositeProxOp_le {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) (k : ℕ) :
    ‖A.p k - compositeProxOp f g A.lam (A.x k)‖ ≤
      min (A.lam * A.eps k) (Real.sqrt (2 * A.rho k / (A.lam⁻¹ - ϱ))) := by
  have hrl : ϱ * A.lam < 1 := A.rho_mul_lam_lt hf hg
  have hc_pos : 0 < A.lam⁻¹ - ϱ := inv_lam_sub_rho_pos A.lam_pos hrl
  set z : H := forwardStep f A.lam (A.x k)
  have hle_ereal := (proxObj_quadratic_growth_of_weaklyConvex hg A.lam_pos hrl z (A.p k)).trans
    (A.p_spec k)
  rw [← EReal.coe_toReal (highOrderMoreauEnv_ne_top_of_weaklyConvex (lam := A.lam) hg z)
      (highOrderMoreauEnv_ne_bot_of_weaklyConvex hg A.lam_pos hrl z),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_ereal
  have hquad : ((A.lam⁻¹ - ϱ) / 2) * ‖A.p k - compositeProxOp f g A.lam (A.x k)‖ ^ 2 ≤
      min (A.lam * (1 - A.lam * ϱ) * A.eps k ^ 2 / 2) (A.rho k) := by
    rw [compositeProxOp_apply]; linarith
  refine le_min ?_ ?_
  · have hid : ((A.lam⁻¹ - ϱ) / 2) * (A.lam * A.eps k) ^ 2 =
        A.lam * (1 - A.lam * ϱ) * A.eps k ^ 2 / 2 := by field_simp [A.lam_pos.ne']
    have hsqrt := Real.sqrt_le_sqrt
      (le_of_mul_le_mul_left (hid.symm ▸ hquad.trans (min_le_left _ _)) (half_pos hc_pos))
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg A.lam_pos.le (A.eps_pos_all k).le)] at hsqrt
  · have h2 : ‖A.p k - compositeProxOp f g A.lam (A.x k)‖ ^ 2 ≤
        2 * A.rho k / (A.lam⁻¹ - ϱ) := by
      rw [le_div_iff₀ hc_pos]; linarith [hquad.trans (min_le_right _ _)]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h2

private lemma norm_dir_eq_of_gt {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) {k : ℕ} (hlt : A.r k + A.eps k < ‖A.gSeq k‖) :
    ‖A.dir k‖ = ‖A.gSeq k‖ - A.eps k := by
  have hg_pos : 0 < ‖A.gSeq k‖ := lt_trans (add_pos (A.r_pos_all k) (A.eps_pos_all k)) hlt
  have hdiff_pos : 0 < ‖A.gSeq k‖ - A.eps k := by linarith [A.r_pos_all k]
  rw [A.dir_of_lt hlt, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (div_pos hdiff_pos hg_pos), div_mul_cancel₀ _ hg_pos.ne']

private lemma gt_of_dir_ne_zero {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) {k : ℕ} (hd : A.dir k ≠ 0) :
    A.r k + A.eps k < ‖A.gSeq k‖ := by
  by_contra hnot; push Not at hnot; exact hd (A.dir_of_le hnot)

/-- Iterate update identity `A.x (k + 1) = A.x k + A.step k • A.dir k`. -/
theorem InexactPGM.x_succ_eq_add_step_smul_dir {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (k : ℕ) :
    A.x (k + 1) = A.x k + A.step k • A.dir k := by
  by_cases hle : ‖A.gSeq k‖ ≤ A.r k + A.eps k
  · rw [A.x_succ k, ite_eq_left hle, A.dir_of_le hle, smul_zero, add_zero]
  · have hlt : A.r k + A.eps k < ‖A.gSeq k‖ := lt_of_not_ge hle
    have hg_pos : 0 < ‖A.gSeq k‖ := lt_trans (add_pos (A.r_pos_all k) (A.eps_pos_all k)) hlt
    have hdiff_pos : 0 < ‖A.gSeq k‖ - A.eps k := by linarith [A.r_pos_all k]
    have hd_norm := norm_dir_eq_of_gt A hlt
    have hd_ne : A.dir k ≠ 0 := fun hz ↦ by
      rw [hz, norm_zero] at hd_norm; linarith [A.r_pos_all k]
    rw [A.x_succ k, ite_eq_right hle, A.step_of_dir_ne_zero hd_ne, hd_norm, A.dir_of_lt hlt,
      smul_smul, mul_neg, neg_smul, show A.lam * (‖A.gSeq k‖ / (‖A.gSeq k‖ - A.eps k)) *
        ((‖A.gSeq k‖ - A.eps k) / ‖A.gSeq k‖) = A.lam by field_simp [hg_pos.ne', hdiff_pos.ne'],
      A.gSeq_eq k, smul_inv_smul₀ A.lam_pos.ne']
    abel

/-- Lower stepsize bound `A.lam ≤ A.step k` for every `k`. -/
theorem InexactPGM.lam_le_step {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (k : ℕ) : A.lam ≤ A.step k := by
  by_cases hd : A.dir k = 0
  · rw [A.step_of_dir_eq_zero hd]; linarith [A.lam_pos]
  · have hlt := gt_of_dir_ne_zero A hd
    have hdiff_pos : 0 < ‖A.gSeq k‖ - A.eps k := by linarith [A.r_pos_all k]
    rw [A.step_of_dir_ne_zero hd, norm_dir_eq_of_gt A hlt]
    exact le_mul_of_one_le_right A.lam_pos.le
      ((one_le_div hdiff_pos).2 (by linarith [A.eps_pos_all k]))

/-- Upper stepsize bound `A.step k ≤ 2 * A.lam` whenever `A.eps k ≤ A.r k`. -/
theorem InexactPGM.step_le_two_mul_lam {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) {k : ℕ} (hle : A.eps k ≤ A.r k) : A.step k ≤ 2 * A.lam := by
  by_cases hd : A.dir k = 0
  · rw [A.step_of_dir_eq_zero hd]
  · have hlt := gt_of_dir_ne_zero A hd
    have hdiff_pos : 0 < ‖A.gSeq k‖ - A.eps k := by linarith [A.r_pos_all k]
    rw [A.step_of_dir_ne_zero hd, norm_dir_eq_of_gt A hlt, mul_comm 2 A.lam]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hdiff_pos).2 (by linarith)) A.lam_pos.le

/-- Gradient-mapping approximation error `‖A.gSeq k - gradMap f g A.lam (A.x k)‖ ≤ A.eps k`. -/
theorem InexactPGM.norm_gSeq_sub_gradMap_le {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) (k : ℕ) :
    ‖A.gSeq k - gradMap f g A.lam (A.x k)‖ ≤ A.eps k := by
  rw [A.gSeq_eq k, gradMap_apply, ← smul_sub,
    show (A.x k - A.p k) - (A.x k - compositeProxOp f g A.lam (A.x k)) =
      -(A.p k - compositeProxOp f g A.lam (A.x k)) by abel,
    norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 A.lam_pos.le)]
  calc A.lam⁻¹ * ‖A.p k - compositeProxOp f g A.lam (A.x k)‖
      ≤ A.lam⁻¹ * (A.lam * A.eps k) := mul_le_mul_of_nonneg_left
        ((A.norm_p_sub_compositeProxOp_le hf hg k).trans (min_le_left _ _))
        (inv_nonneg.2 A.lam_pos.le)
    _ = A.eps k := inv_mul_cancel_left₀ A.lam_pos.ne' _

/-- Canonical realization of `InexactPGM` as an `InexactZeroScheme (gradMap f g A.lam)`. -/
noncomputable def InexactPGM.toInexactZeroScheme {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    InexactZeroScheme (gradMap f g A.lam) where
  x := A.x
  g := A.gSeq
  d := A.dir
  eps := A.eps
  r := A.r
  t := A.step
  mu := A.mu
  theta := A.theta
  eps_pos := A.eps_pos
  r_pos := A.r_pos
  mu_mem := A.mu_mem
  theta_mem := A.theta_mem
  g_spec := A.norm_gSeq_sub_gradMap_le hf hg
  r_succ := A.r_succ
  eps_succ := A.eps_succ
  d_eq := A.dir_def
  t_pos := fun k ↦ lt_of_lt_of_le A.lam_pos (A.lam_le_step k)
  x_succ := A.x_succ_eq_add_step_smul_dir

/-- Iterate field of `InexactPGM.toInexactZeroScheme`. -/
@[simp] theorem InexactPGM.toInexactZeroScheme_x {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hf hg).x = A.x := by rfl

/-- Inexact evaluation field of `InexactPGM.toInexactZeroScheme`. -/
@[simp] theorem InexactPGM.toInexactZeroScheme_g {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hf hg).g = A.gSeq := by rfl

/-- Search-direction field of `InexactPGM.toInexactZeroScheme`. -/
@[simp] theorem InexactPGM.toInexactZeroScheme_d {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hf hg).d = A.dir := by rfl

/-- Tolerance field of `InexactPGM.toInexactZeroScheme`. -/
@[simp] theorem InexactPGM.toInexactZeroScheme_eps {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hf hg).eps = A.eps := by rfl

/-- Null-step threshold field of `InexactPGM.toInexactZeroScheme`. -/
@[simp] theorem InexactPGM.toInexactZeroScheme_r {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hf hg).r = A.r := by rfl

/-- Stepsize field of `InexactPGM.toInexactZeroScheme`. -/
@[simp] theorem InexactPGM.toInexactZeroScheme_t {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hf hg).t = A.step := by rfl

/-- Reduction factor `mu` of `InexactPGM.toInexactZeroScheme`. -/
@[simp] theorem InexactPGM.toInexactZeroScheme_mu {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hf hg).mu = A.mu := by rfl

/-- Reduction factor `theta` of `InexactPGM.toInexactZeroScheme`. -/
@[simp] theorem InexactPGM.toInexactZeroScheme_theta {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hf hg).theta = A.theta := by rfl

/-- Descent inner-product estimate `⟪gradMap f g A.lam (A.x k), A.dir k⟫_ℝ ≤ -‖A.dir k‖ ^ 2`. -/
theorem InexactPGM.inner_gradMap_dir_le {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) (k : ℕ) :
    ⟪gradMap f g A.lam (A.x k), A.dir k⟫_ℝ ≤ -‖A.dir k‖ ^ 2 :=
  (A.toInexactZeroScheme hf hg).inner_grad_d_le_neg_norm_d_sq k

end IPGMSchemeSection

/-! ### Weak ε-Subdifferential Decomposition of Inexact Proximal Steps -/

section WeakEpsDecompSection

private lemma convex_epigraph_half_norm_sq_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (z : H) {lam : ℝ} (hlam : 0 < lam) :
    Convex ℝ {p : H × ℝ | ((‖p.1 - z‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    EReal.coe_le_coe_iff, div_le_iff₀ (show (0 : ℝ) < 2 * lam by positivity)] at hx₁ hx₂ ⊢
  have hvec : (a • x₁ + b • x₂) - z = a • (x₁ - z) + b • (x₂ - z) := by
    calc (a • x₁ + b • x₂) - z = (a • x₁ + b • x₂) - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x₁ - z) + b • (x₂ - z) := by module
  have hsq1 : ‖a • (x₁ - z) + b • (x₂ - z)‖ ^ 2 ≤ (a * ‖x₁ - z‖ + b * ‖x₂ - z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) 2
  have hsq2 : (a * ‖x₁ - z‖ + b * ‖x₂ - z‖) ^ 2 ≤ a * ‖x₁ - z‖ ^ 2 + b * ‖x₂ - z‖ ^ 2 := by
    have h1 : (a + b) * (a * ‖x₁ - z‖ ^ 2 + b * ‖x₂ - z‖ ^ 2) =
        a * ‖x₁ - z‖ ^ 2 + b * ‖x₂ - z‖ ^ 2 := by rw [hab, one_mul]
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖x₁ - z‖ - ‖x₂ - z‖)]
  rw [hvec]; nlinarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]

private lemma convex_effDom_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ϱ : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g) :
    Convex ℝ {z : H | g z ≠ ⊤} := by
  have hs_prop := shiftQuad_isProperPotential hg
  intro x hx y hy a b ha hb hab htop
  simp only [Set.mem_ofPred_eq] at hx hy
  have hcomb := shiftQuad_convex_epigraph hg
    (show (x, (shiftQuad g ϱ x).toReal) ∈ {p : H × ℝ | shiftQuad g ϱ p.1 ≤ (p.2 : EReal)} from
      (EReal.coe_toReal (by rw [shiftQuad_apply]; exact EReal.add_ne_top hx (EReal.coe_ne_top _))
        (hs_prop.ne_bot x)).ge)
    (show (y, (shiftQuad g ϱ y).toReal) ∈ {p : H × ℝ | shiftQuad g ϱ p.1 ≤ (p.2 : EReal)} from
      (EReal.coe_toReal (by rw [shiftQuad_apply]; exact EReal.add_ne_top hy (EReal.coe_ne_top _))
        (hs_prop.ne_bot y)).ge) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
  have hcomb_top : shiftQuad g ϱ (a • x + b • y) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
  rw [shiftQuad_apply, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hcomb_top
  exact hcomb_top rfl

/-- Weak `ε`-subdifferential optimality decomposition for each inexact proximal step `A.p k`. -/
theorem InexactPGM.exists_weakEpsSubdiff_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ} (A : InexactPGM f g L ϱ)
    (hg : IsWeaklyConvex ϱ g) (k : ℕ) :
    ∃ ξ ∈ weakEpsSubdiff g (A.rho k) ϱ (A.p k),
      ∃ e : H, ‖e‖ ≤ Real.sqrt (2 * A.lam * A.rho k) ∧
        0 = ξ + A.lam⁻¹ • (A.p k - forwardStep f A.lam (A.x k) + e) := by
  set z : H := forwardStep f A.lam (A.x k)
  let h : H → EReal := fun y ↦ ((‖y - z‖ ^ 2 / (2 * A.lam) : ℝ) : EReal)
  have hsum_eq : ∀ y : H, (g + h) y = VariationalAnalysis.highOrderProxObj g 2 A.lam z y :=
    fun y ↦ by
      simp only [Pi.add_apply, h, VariationalAnalysis.highOrderProxObj_apply, Real.rpow_two,
        norm_sub_rev z y]
  have hp_dom := A.p_mem_dom hg k
  have hsum_bot : (g + h) (A.p k) ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hp_dom.1, EReal.coe_ne_bot _⟩
  have hsum_top : (g + h) (A.p k) ≠ ⊤ := EReal.add_ne_top hp_dom.2 (EReal.coe_ne_top _)
  have h0_mem : (0 : H) ∈ weakEpsSubdiff (g + h) (A.rho k) (ϱ + 0) (A.p k) := by
    rw [zero_mem_weakEpsSubdiff_iff]
    refine ⟨A.rho_nonneg k, add_nonneg (isWeaklyConvex_iff.1 hg).1 le_rfl, hsum_bot, hsum_top,
      fun y ↦ ?_⟩
    have hspec : (g + h) (A.p k) ≤ (g + h) y + ((A.rho k : ℝ) : EReal) := by
      rw [hsum_eq (A.p k), hsum_eq y]
      calc VariationalAnalysis.highOrderProxObj g 2 A.lam z (A.p k)
          ≤ VariationalAnalysis.highOrderMoreauEnv g 2 A.lam z +
              ((min (A.lam * (1 - A.lam * ϱ) * A.eps k ^ 2 / 2) (A.rho k) : ℝ) : EReal) :=
            A.p_spec k
        _ ≤ VariationalAnalysis.highOrderMoreauEnv g 2 A.lam z + ((A.rho k : ℝ) : EReal) :=
            add_le_add_right (EReal.coe_le_coe_iff.2 (min_le_right _ _)) _
        _ ≤ VariationalAnalysis.highOrderProxObj g 2 A.lam z y + ((A.rho k : ℝ) : EReal) :=
            add_le_add_left (VariationalAnalysis.highOrderMoreauEnv_le g 2 A.lam z y) _
    refine hspec.trans (add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _)
    have hnn : 0 ≤ (ϱ + 0) / 2 * ‖y - A.p k‖ ^ 2 := by
      have := (isWeaklyConvex_iff.1 hg).1; positivity
    linarith
  have hh_wc : IsWeaklyConvex 0 h :=
    isWeaklyConvex_of_convex le_rfl
      ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
      (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
      (convex_epigraph_half_norm_sq_div z A.lam_pos)
  have hqual : (intrinsicInterior ℝ {y : H | g y ≠ ⊤} ∩
      intrinsicInterior ℝ {y : H | h y ≠ ⊤}).Nonempty := by
    have hh_dom : {y : H | h y ≠ ⊤} = Set.univ := by ext y; simp [h]
    have hh_int : intrinsicInterior ℝ {y : H | h y ≠ ⊤} = Set.univ := by
      rw [hh_dom]; simp [intrinsicInterior]
    rw [hh_int, Set.inter_univ]
    exact Set.Nonempty.intrinsicInterior (convex_effDom_of_weaklyConvex hg)
      (isWeaklyConvex_iff.1 hg).2.1.exists_ne_top
  have hsum_mem := weakEpsSubdiff_sum_subset_of_intrinsicInterior hg hh_wc (A.rho_nonneg k)
    hqual (A.p k) h0_mem
  obtain ⟨ξ, hξ, v, hv, hv_eq⟩ := Set.mem_add.1 hsum_mem
  rw [weakEpsSubdiff_zero_eq_epsSubdifferential h (A.rho_nonneg k) (A.p k),
    epsSubdiff_half_norm_sq_div z A.lam_pos (A.p k)] at hv
  obtain ⟨e, he_sq, rfl⟩ := hv
  have he_norm : ‖e‖ ≤ Real.sqrt (2 * A.lam * A.rho k) := by
    have hs := Real.sqrt_le_sqrt he_sq
    rwa [Real.sqrt_sq (norm_nonneg e)] at hs
  exact ⟨ξ, hξ, e, he_norm, hv_eq.symm⟩

end WeakEpsDecompSection

/-! ### Constants, One-Step Direction Estimate, and Adaptive Descent -/

section EstimateAndDescentSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Positivity of `ipgmC1 L ϱ lam` when `0 < lam` and `(L + ϱ) * lam < 1`. -/
theorem ipgmC1_pos {L ϱ lam : ℝ} (hlam : 0 < lam) (hlt : (L + ϱ) * lam < 1) :
    0 < ipgmC1 L ϱ lam := by
  rw [ipgmC1_def]; nlinarith

/-- Positivity of `ipgmC2 ϱ lam` when `0 < lam` and `ϱ * lam < 1`. -/
theorem ipgmC2_pos {ϱ lam : ℝ} (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) :
    0 < ipgmC2 ϱ lam := by
  rw [ipgmC2_def]
  have hc_pos : 0 < 2 / (lam⁻¹ - ϱ) := div_pos two_pos (inv_lam_sub_rho_pos hlam hrho_lam)
  linarith [Real.sqrt_pos.2 hc_pos, Real.sqrt_pos.2 (show (0 : ℝ) < 2 * lam by positivity)]

/-- Positivity of `ipgmConst L ϱ lam` when `0 < lam`, `ϱ * lam < 1`, and `(L + ϱ) * lam < 1`. -/
theorem ipgmConst_pos {L ϱ lam : ℝ} (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1)
    (hlt : (L + ϱ) * lam < 1) :
    0 < ipgmConst L ϱ lam := by
  rw [ipgmConst_def]
  have hc1 := ipgmC1_pos hlam hlt
  have hc2 := ipgmC2_pos hlam hrho_lam
  exact lt_min (div_pos (sq_pos_of_pos hc1) (by positivity)) (by linarith)

/-- Positivity of `ipgmSurrogateConst L ϱ lam` when `0 < lam`, `ϱ * lam < 1`, and
`(L + ϱ) * lam < 1`. -/
theorem ipgmSurrogateConst_pos {L ϱ lam : ℝ} (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1)
    (hlt : (L + ϱ) * lam < 1) :
    0 < ipgmSurrogateConst L ϱ lam := by
  rw [ipgmSurrogateConst_def]
  exact lt_min (div_pos (mul_pos hlam (by linarith)) two_pos) (ipgmConst_pos hlam hrho_lam hlt)

private lemma x_succ_eq_p_of_notMem_nullIter {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) {k : ℕ} (hk : k ∉ nullIterSet A.x) : A.x (k + 1) = A.p k := by
  have hgt : A.r k + A.eps k < ‖A.gSeq k‖ := by
    by_contra hle; push Not at hle
    exact hk (mem_nullIterSet_iff.2 (by rw [A.x_succ k, ite_eq_left hle]))
  rw [A.x_succ k, ite_eq_right (not_le_of_gt hgt)]

private lemma dir_eq_zero_of_mem_nullIter {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) {k : ℕ} (hk : k ∈ nullIterSet A.x) : A.dir k = 0 := by
  have hx := mem_nullIterSet_iff.1 hk
  rw [A.x_succ_eq_add_step_smul_dir k, add_eq_left, smul_eq_zero] at hx
  exact hx.resolve_left (lt_of_lt_of_le A.lam_pos (A.lam_le_step k)).ne'

/-- Real-valued one-step direction-norm estimate at any iterate `A.x k` in `dom g` satisfying
`A.eps k ≤ A.r k`. -/
theorem InexactPGM.dir_norm_sq_est [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g)
    {k : ℕ} (hle : A.eps k ≤ A.r k) (hdom : g (A.x k) ≠ ⊤) :
    ipgmC1 L ϱ A.lam * ‖A.dir k‖ ^ 2 ≤
      (f (A.x k) + (g (A.x k)).toReal) - (f (A.x (k + 1)) + (g (A.x (k + 1))).toReal) +
        ipgmC2 ϱ A.lam * Real.sqrt (A.rho k) * ‖A.dir k‖ + A.rho k := by
  by_cases hnull : k ∈ nullIterSet A.x
  · rw [mem_nullIterSet_iff.1 hnull, dir_eq_zero_of_mem_nullIter A hnull, norm_zero, sq,
      mul_zero, mul_zero, mul_zero, sub_self, zero_add, zero_add]
    exact A.rho_nonneg k
  · have hx_next := x_succ_eq_p_of_notMem_nullIter A hnull
    have ⟨_, hf_c1, hdesc⟩ := satisfiesDescent_iff.1 hf
    have ⟨_, hg_prop, _⟩ := isWeaklyConvex_iff.1 hg
    have hrl : ϱ * A.lam < 1 := A.rho_mul_lam_lt hf hg
    obtain ⟨ξ_lam, _, hξ_lam_eq⟩ := compositeProxOp_fermat hf_c1 hg A.lam_pos hrl (A.x k)
    obtain ⟨ξ_k, hξ_k_mem, e, he_norm, hξ_k_eq⟩ := A.exists_weakEpsSubdiff_decomp hg k
    have ht_pos : 0 < A.step k := lt_of_lt_of_le A.lam_pos (A.lam_le_step k)
    have ht_le : A.step k ≤ 2 * A.lam := A.step_le_two_mul_lam hle
    have hstep_vec : A.x (k + 1) - A.x k = A.step k • A.dir k := by
      rw [A.x_succ_eq_add_step_smul_dir k, add_sub_cancel_left]
    have hstep_norm : ‖A.x (k + 1) - A.x k‖ = A.step k * ‖A.dir k‖ := by
      rw [hstep_vec, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hgrad_split : gradient f (A.x k) = gradMap f g A.lam (A.x k) - ξ_lam := by
      rw [gradMap_apply, show A.lam⁻¹ • (A.x k - compositeProxOp f g A.lam (A.x k)) =
          -(A.lam⁻¹ • (compositeProxOp f g A.lam (A.x k) - A.x k)) by rw [← smul_neg, neg_sub]]
      calc gradient f (A.x k)
          = (gradient f (A.x k) + A.lam⁻¹ • (compositeProxOp f g A.lam (A.x k) - A.x k) +
              ξ_lam) - A.lam⁻¹ • (compositeProxOp f g A.lam (A.x k) - A.x k) - ξ_lam := by module
        _ = -(A.lam⁻¹ • (compositeProxOp f g A.lam (A.x k) - A.x k)) - ξ_lam := by
            rw [← hξ_lam_eq]; module
    have hf_ineq : f (A.x (k + 1)) ≤ f (A.x k) - A.step k * ‖A.dir k‖ ^ 2 +
        (L * A.step k ^ 2 / 2) * ‖A.dir k‖ ^ 2 + ⟪ξ_lam, A.x k - A.x (k + 1)⟫_ℝ := by
      have hd := hdesc (A.x (k + 1)) (A.x k)
      have hinner_grad : ⟪gradient f (A.x k), A.x (k + 1) - A.x k⟫_ℝ =
          A.step k * ⟪gradMap f g A.lam (A.x k), A.dir k⟫_ℝ +
            ⟪ξ_lam, A.x k - A.x (k + 1)⟫_ℝ := by
        rw [hgrad_split, inner_sub_left, hstep_vec, real_inner_smul_right,
          ← neg_sub (A.x (k + 1)) (A.x k), inner_neg_right, hstep_vec, real_inner_smul_right]
        ring
      have hinner_dir := mul_le_mul_of_nonneg_left (A.inner_gradMap_dir_le hf hg k) ht_pos.le
      rw [hinner_grad, hstep_norm, mul_pow] at hd
      linarith
    have hgx1_dom := A.p_mem_dom hg k
    rw [← hx_next] at hgx1_dom
    have hg_weak : (g (A.x (k + 1))).toReal + ⟪ξ_k, A.x k - A.x (k + 1)⟫_ℝ ≤
        (g (A.x k)).toReal + (ϱ * A.step k ^ 2 / 2) * ‖A.dir k‖ ^ 2 + A.rho k := by
      have hweak_ereal := ((mem_weakEpsSubdiff_iff.1 hξ_k_mem).2.2.2.2 (A.x k))
      rw [← hx_next, ← EReal.coe_toReal hgx1_dom.2 hgx1_dom.1,
        ← EReal.coe_toReal hdom (hg_prop.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff,
        norm_sub_rev (A.x k) (A.x (k + 1)), hstep_norm, mul_pow] at hweak_ereal
      linarith
    have hdiff_ξ : ξ_lam - ξ_k =
        A.lam⁻¹ • (A.p k - compositeProxOp f g A.lam (A.x k) + e) := by
      have hlam_form : 0 = ξ_lam + A.lam⁻¹ •
          (compositeProxOp f g A.lam (A.x k) - forwardStep f A.lam (A.x k)) := by
        rw [hξ_lam_eq, forwardStep_apply, smul_sub, smul_sub, smul_sub,
          inv_smul_smul₀ A.lam_pos.ne']
        module
      have hsub := congrArg₂ (· - ·) hlam_form hξ_k_eq
      rw [sub_self, show (ξ_lam + A.lam⁻¹ •
            (compositeProxOp f g A.lam (A.x k) - forwardStep f A.lam (A.x k))) -
          (ξ_k + A.lam⁻¹ • (A.p k - forwardStep f A.lam (A.x k) + e)) =
          (ξ_lam - ξ_k) - A.lam⁻¹ • (A.p k - compositeProxOp f g A.lam (A.x k) + e) from by
        simp only [smul_add, smul_sub]; module] at hsub
      exact sub_eq_zero.1 hsub.symm
    have herr_inner : ⟪ξ_lam - ξ_k, A.x k - A.x (k + 1)⟫_ℝ ≤
        ipgmC2 ϱ A.lam * Real.sqrt (A.rho k) * ‖A.dir k‖ := by
      have hc_inv : 0 < A.lam⁻¹ - ϱ := inv_lam_sub_rho_pos A.lam_pos hrl
      have hC2_prod : Real.sqrt (2 * A.rho k / (A.lam⁻¹ - ϱ)) + Real.sqrt (2 * A.lam * A.rho k) =
          (ipgmC2 ϱ A.lam / 2) * Real.sqrt (A.rho k) := by
        rw [ipgmC2_def, show 2 * A.rho k / (A.lam⁻¹ - ϱ) = (2 / (A.lam⁻¹ - ϱ)) * A.rho k by ring,
          Real.sqrt_mul (div_nonneg two_pos.le hc_inv.le),
          Real.sqrt_mul (mul_nonneg two_pos.le A.lam_pos.le)]
        ring
      have hnorm_ξ : ‖ξ_lam - ξ_k‖ ≤
          A.lam⁻¹ * ((ipgmC2 ϱ A.lam / 2) * Real.sqrt (A.rho k)) := by
        rw [← hC2_prod, hdiff_ξ, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 A.lam_pos.le)]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
          ((A.norm_p_sub_compositeProxOp_le hf hg k).trans (min_le_right _ _)) he_norm))
          (inv_nonneg.2 A.lam_pos.le)
      have hratio : A.lam⁻¹ * A.step k ≤ 2 := by
        calc A.lam⁻¹ * A.step k ≤ A.lam⁻¹ * (2 * A.lam) :=
              mul_le_mul_of_nonneg_left ht_le (inv_nonneg.2 A.lam_pos.le)
          _ = 2 := by field_simp [A.lam_pos.ne']
      calc ⟪ξ_lam - ξ_k, A.x k - A.x (k + 1)⟫_ℝ
          ≤ ‖ξ_lam - ξ_k‖ * ‖A.x k - A.x (k + 1)‖ := real_inner_le_norm _ _
        _ ≤ (A.lam⁻¹ * ((ipgmC2 ϱ A.lam / 2) * Real.sqrt (A.rho k))) *
              (A.step k * ‖A.dir k‖) := by
            rw [norm_sub_rev (A.x k) (A.x (k + 1)), hstep_norm]
            exact mul_le_mul_of_nonneg_right hnorm_ξ (mul_nonneg ht_pos.le (norm_nonneg _))
        _ = (A.lam⁻¹ * A.step k) * ((ipgmC2 ϱ A.lam / 2) * Real.sqrt (A.rho k) * ‖A.dir k‖) := by
            ring
        _ ≤ 2 * ((ipgmC2 ϱ A.lam / 2) * Real.sqrt (A.rho k) * ‖A.dir k‖) :=
            mul_le_mul_of_nonneg_right hratio
              (by have := (ipgmC2_pos A.lam_pos hrl).le; positivity)
        _ = ipgmC2 ϱ A.lam * Real.sqrt (A.rho k) * ‖A.dir k‖ := by ring
    have hsplit_inner : ⟪ξ_lam, A.x k - A.x (k + 1)⟫_ℝ =
        ⟪ξ_k, A.x k - A.x (k + 1)⟫_ℝ + ⟪ξ_lam - ξ_k, A.x k - A.x (k + 1)⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hC1_le : ipgmC1 L ϱ A.lam ≤ A.step k - (L + ϱ) * A.step k ^ 2 / 2 := by
      rw [ipgmC1_def, show A.step k - (L + ϱ) * A.step k ^ 2 / 2 =
          A.step k * (1 - (L + ϱ) * (A.step k / 2)) by ring]
      exact mul_le_mul (A.lam_le_step k) (by nlinarith [A.lam_le_step k, ht_le])
        (by linarith [A.step_lt]) ht_pos.le
    have hC1_sq := mul_le_mul_of_nonneg_right hC1_le (sq_nonneg ‖A.dir k‖)
    linarith

/-- Extended-real one-step direction-norm estimate holding for every `k : ℕ` (including when
`A.x k ∉ dom g`). -/
theorem InexactPGM.dir_norm_sq_est_ereal [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal}
    {L ϱ : ℝ} (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g)
    {k : ℕ} (hle : A.eps k ≤ A.r k) :
    ((f (A.x (k + 1)) : EReal) + g (A.x (k + 1))) +
        ((ipgmC1 L ϱ A.lam * ‖A.dir k‖ ^ 2 : ℝ) : EReal) ≤
      ((f (A.x k) : EReal) + g (A.x k)) +
        ((ipgmC2 ϱ A.lam * Real.sqrt (A.rho k) * ‖A.dir k‖ + A.rho k : ℝ) : EReal) := by
  by_cases hnull : k ∈ nullIterSet A.x
  · rw [mem_nullIterSet_iff.1 hnull, dir_eq_zero_of_mem_nullIter A hnull, norm_zero, sq,
      mul_zero, mul_zero, mul_zero, zero_add]
    exact add_le_add_right (EReal.coe_le_coe_iff.2 (A.rho_nonneg k)) _
  · by_cases hdom : g (A.x k) = ⊤
    · rw [hdom, EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · have hgx1_dom := A.p_mem_dom hg k
      rw [← x_succ_eq_p_of_notMem_nullIter A hnull] at hgx1_dom
      have hest := A.dir_norm_sq_est hf hg hle hdom
      rw [← EReal.coe_toReal hgx1_dom.2 hgx1_dom.1,
        ← EReal.coe_toReal hdom ((isWeaklyConvex_iff.1 hg).2.1.ne_bot _), ← EReal.coe_add,
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

private lemma eps_le_r_all_pgm {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ} (A : InexactPGM f g L ϱ)
    (heps : A.eps 0 ≤ A.r 0) (htm : A.theta ≤ A.mu) (k : ℕ) : A.eps k ≤ A.r k := by
  induction k with
  | zero => exact heps
  | succ k ih =>
    rw [A.eps_succ k, A.r_succ k]
    split_ifs
    · exact mul_le_mul htm ih (A.eps_pos_all k).le A.mu_mem.1.le
    · exact ih

/-- Real-valued monotonic adaptive descent at any iterate `A.x k` in `dom g` when
`A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2`. -/
theorem InexactPGM.adaptive_descent [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal}
    {L ϱ : ℝ} (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g)
    (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (hrho : ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2)
    {k : ℕ} (hdom : g (A.x k) ≠ ⊤) :
    (ipgmC1 L ϱ A.lam / 4) * ‖A.dir k‖ ^ 2 ≤
      (f (A.x k) + (g (A.x k)).toReal) - (f (A.x (k + 1)) + (g (A.x (k + 1))).toReal) := by
  by_cases hnull : k ∈ nullIterSet A.x
  · rw [mem_nullIterSet_iff.1 hnull, dir_eq_zero_of_mem_nullIter A hnull, norm_zero, sq,
      mul_zero, mul_zero, sub_self]
  · have hle := eps_le_r_all_pgm A heps_le htheta_le k
    have hd_ge := (A.toInexactZeroScheme hf hg).eps_le_norm_d_of_notMem_nullIter hnull hle
    have hrl := A.rho_mul_lam_lt hf hg
    have hc1 := ipgmC1_pos A.lam_pos A.step_lt
    have hc2 := ipgmC2_pos A.lam_pos hrl
    have hC_le1 : ipgmConst L ϱ A.lam ≤ ipgmC1 L ϱ A.lam ^ 2 / (4 * ipgmC2 ϱ A.lam ^ 2) :=
      ipgmConst_def L ϱ A.lam ▸ min_le_left _ _
    have hC_le2 : ipgmConst L ϱ A.lam ≤ ipgmC1 L ϱ A.lam / 4 :=
      ipgmConst_def L ϱ A.lam ▸ min_le_right _ _
    have hsqrt_le : Real.sqrt (A.rho k) ≤
        ipgmC1 L ϱ A.lam / (2 * ipgmC2 ϱ A.lam) * ‖A.dir k‖ := by
      have hrho_le1 : A.rho k ≤ (ipgmC1 L ϱ A.lam / (2 * ipgmC2 ϱ A.lam) * A.eps k) ^ 2 := by
        rw [hrho k, show (ipgmC1 L ϱ A.lam / (2 * ipgmC2 ϱ A.lam) * A.eps k) ^ 2 =
            (ipgmC1 L ϱ A.lam ^ 2 / (4 * ipgmC2 ϱ A.lam ^ 2)) * A.eps k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hC_le1 (sq_nonneg _)
      have h1 := Real.sqrt_le_sqrt hrho_le1
      rw [Real.sqrt_sq (by have := (A.eps_pos_all k).le; positivity)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hd_ge (by positivity))
    have hterm1 : ipgmC2 ϱ A.lam * Real.sqrt (A.rho k) * ‖A.dir k‖ ≤
        (ipgmC1 L ϱ A.lam / 2) * ‖A.dir k‖ ^ 2 := by
      calc ipgmC2 ϱ A.lam * Real.sqrt (A.rho k) * ‖A.dir k‖
          ≤ ipgmC2 ϱ A.lam * (ipgmC1 L ϱ A.lam / (2 * ipgmC2 ϱ A.lam) * ‖A.dir k‖) *
              ‖A.dir k‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hc2.le) (norm_nonneg _)
        _ = (ipgmC1 L ϱ A.lam / 2) * ‖A.dir k‖ ^ 2 := by field_simp [hc2.ne']
    have hterm2 : A.rho k ≤ (ipgmC1 L ϱ A.lam / 4) * ‖A.dir k‖ ^ 2 := by
      rw [hrho k]
      calc ipgmConst L ϱ A.lam * A.eps k ^ 2
          ≤ (ipgmC1 L ϱ A.lam / 4) * A.eps k ^ 2 :=
            mul_le_mul_of_nonneg_right hC_le2 (sq_nonneg _)
        _ ≤ (ipgmC1 L ϱ A.lam / 4) * ‖A.dir k‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (A.eps_pos_all k).le hd_ge 2)
              (by positivity)
    linarith [A.dir_norm_sq_est hf hg hle hdom]

/-- Extended-real monotonic adaptive descent holding for all `k : ℕ` when
`A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2`. -/
theorem InexactPGM.adaptive_descent_ereal [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal}
    {L ϱ : ℝ} (A : InexactPGM f g L ϱ) (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g)
    (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (hrho : ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2) (k : ℕ) :
    ((f (A.x (k + 1)) : EReal) + g (A.x (k + 1))) +
        (((ipgmC1 L ϱ A.lam / 4) * ‖A.dir k‖ ^ 2 : ℝ) : EReal) ≤
      (f (A.x k) : EReal) + g (A.x k) := by
  by_cases hnull : k ∈ nullIterSet A.x
  · rw [mem_nullIterSet_iff.1 hnull, dir_eq_zero_of_mem_nullIter A hnull, norm_zero, sq,
      mul_zero, mul_zero, EReal.coe_zero, add_zero]
  · by_cases hdom : g (A.x k) = ⊤
    · rw [hdom, EReal.coe_add_top]; exact le_top
    · have hgx1_dom := A.p_mem_dom hg k
      rw [← x_succ_eq_p_of_notMem_nullIter A hnull] at hgx1_dom
      have hdesc := A.adaptive_descent hf hg heps_le htheta_le hrho hdom
      rw [← EReal.coe_toReal hgx1_dom.2 hgx1_dom.1,
        ← EReal.coe_toReal hdom ((isWeaklyConvex_iff.1 hg).2.1.ne_bot _), ← EReal.coe_add,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Once a non-null iteration `k₀ ∉ nullIterSet A.x` occurs, every subsequent iterate `A.x k`
(`k > k₀`) lies in `dom g`. -/
theorem InexactPGM.apply_x_ne_top_of_gt_notMem_nullIter {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hg : IsWeaklyConvex ϱ g)
    {k₀ k : ℕ} (hk₀ : k₀ ∉ nullIterSet A.x) (hlt : k₀ < k) :
    g (A.x k) ≠ ⊤ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  clear hlt
  induction d with
  | zero =>
    rw [Nat.add_zero, x_succ_eq_p_of_notMem_nullIter A hk₀]
    exact (A.p_mem_dom hg k₀).2
  | succ d ih =>
    rw [← Nat.add_assoc, A.x_succ (k₀ + 1 + d)]
    split_ifs
    · exact ih
    · exact (A.p_mem_dom hg _).2

private lemma sum_range_shift_sub_succ (φ : ℕ → ℝ) (k₁ n : ℕ) :
    ∑ j ∈ Finset.range n, (φ (k₁ + j) - φ (k₁ + (j + 1))) = φ k₁ - φ (k₁ + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring

/-- Global subsequential stationarity and Ostrowski convergence for `InexactPGM` under lower
boundedness of `f + g` along the iterates and either summable subproblem errors or adaptive
errors `A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2`. -/
theorem stationarity_of_pgm [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (hf : SatisfiesDescent f L) (hg : IsWeaklyConvex ϱ g) (A : InexactPGM f g L ϱ)
    (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (herr : Summable A.rho ∨ ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2)
    (hbdd : ∃ m : ℝ, ∀ k : ℕ, (m : EReal) ≤ (f (A.x k) : EReal) + g (A.x k)) :
    (Tendsto A.eps atTop (𝓝 0) ∧ Tendsto A.r atTop (𝓝 0)) ∧
    ((∀ xBar ∈ Optimization.clusterSet A.x,
      (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal) + g z) xBar) ∧
      Tendsto (fun k : ℕ ↦ ‖A.x k - A.x (k + 1)‖) atTop (𝓝 0)) ∧
    (Bornology.IsBounded (Set.range A.x) →
      (Optimization.clusterSet A.x).Nonempty ∧
      IsCompact (Optimization.clusterSet A.x) ∧
      IsConnected (Optimization.clusterSet A.x)) ∧
    (∀ xBar ∈ Optimization.clusterSet A.x,
      (∃ U ∈ 𝓝 xBar, U ∩ Optimization.clusterSet A.x = {xBar}) →
      Tendsto A.x atTop (𝓝 xBar)) := by
  let S := A.toInexactZeroScheme hf hg
  have hrl : ϱ * A.lam < 1 := A.rho_mul_lam_lt hf hg
  have hsum_d : Summable (fun k : ℕ ↦ ‖A.dir k‖ ^ 2) := by
    by_cases hall_null : ∀ k : ℕ, k ∈ nullIterSet A.x
    · have hzero : (fun k : ℕ ↦ ‖A.dir k‖ ^ 2) = fun _ ↦ 0 := funext fun k ↦ by
        simp [dir_eq_zero_of_mem_nullIter A (hall_null k)]
      rw [hzero]; exact summable_zero
    · push Not at hall_null
      obtain ⟨k₀, hk₀⟩ := hall_null
      let k₁ : ℕ := k₀ + 1
      have hdom : ∀ j : ℕ, g (A.x (k₁ + j)) ≠ ⊤ := fun j ↦
        A.apply_x_ne_top_of_gt_notMem_nullIter hg hk₀ (by omega)
      have hg_prop := (isWeaklyConvex_iff.1 hg).2.1
      let φr : ℕ → ℝ := fun k ↦ f (A.x k) + (g (A.x k)).toReal
      obtain ⟨m, hm⟩ := hbdd
      have hm_le : ∀ j : ℕ, m ≤ φr (k₁ + j) := fun j ↦ by
        have hmk := hm (k₁ + j)
        rwa [← EReal.coe_toReal (hdom j) (hg_prop.ne_bot _), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hmk
      have hc1 := ipgmC1_pos A.lam_pos A.step_lt
      have hc2 := ipgmC2_pos A.lam_pos hrl
      have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n, (φr (k₁ + j) - φr (k₁ + j + 1)) =
          φr k₁ - φr (k₁ + n) := fun n ↦ by
        simpa only [Nat.add_assoc] using sum_range_shift_sub_succ φr k₁ n
      have hsum_shift : Summable (fun j : ℕ ↦ ‖A.dir (k₁ + j)‖ ^ 2) := by
        rcases herr with herr_sum | herr_adapt
        · let R_sum : ℝ := ∑' k : ℕ, A.rho k
          have hR_nn : 0 ≤ R_sum := tsum_nonneg A.rho_nonneg
          let c₃ : ℝ := φr k₁ - m + R_sum
          let c₄ : ℝ := ipgmC2 ϱ A.lam * Real.sqrt R_sum
          let B : ℝ := c₄ / (2 * ipgmC1 L ϱ A.lam) +
            Real.sqrt ((c₃ + c₄ ^ 2 / (4 * ipgmC1 L ϱ A.lam)) / ipgmC1 L ϱ A.lam)
          refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := B ^ 2) fun n ↦ ?_
          set Sd : ℝ := ∑ j ∈ Finset.range n, ‖A.dir (k₁ + j)‖ ^ 2
          have hSd_nn : 0 ≤ Sd := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hrho_part : ∑ j ∈ Finset.range n, A.rho (k₁ + j) ≤ R_sum := by
            have hadd := Finset.sum_range_add A.rho k₁ n
            have hpre : 0 ≤ ∑ j ∈ Finset.range k₁, A.rho j :=
              Finset.sum_nonneg fun _ _ ↦ A.rho_nonneg _
            linarith [herr_sum.sum_le_tsum (Finset.range (k₁ + n)) fun _ _ ↦ A.rho_nonneg _]
          have hcs : ∑ j ∈ Finset.range n, Real.sqrt (A.rho (k₁ + j)) * ‖A.dir (k₁ + j)‖ ≤
              Real.sqrt R_sum * Real.sqrt Sd := by
            have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
              (fun j ↦ Real.sqrt (A.rho (k₁ + j))) (fun j ↦ ‖A.dir (k₁ + j)‖)
            rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (A.rho_nonneg _)] at hsq
            have hsqrt := Real.sqrt_le_sqrt
              (hsq.trans (mul_le_mul_of_nonneg_right hrho_part hSd_nn))
            rwa [Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦
                mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
              Real.sqrt_mul hR_nn] at hsqrt
          have hstep_sum : ipgmC1 L ϱ A.lam * Sd ≤
              (φr k₁ - φr (k₁ + n)) + ipgmC2 ϱ A.lam * (Real.sqrt R_sum * Real.sqrt Sd) +
                R_sum := by
            have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) ↦
              A.dir_norm_sq_est hf hg (eps_le_r_all_pgm A heps_le htheta_le (k₁ + j)) (hdom j)
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, htel n,
              show (∑ j ∈ Finset.range n,
                  ipgmC2 ϱ A.lam * Real.sqrt (A.rho (k₁ + j)) * ‖A.dir (k₁ + j)‖) =
                ipgmC2 ϱ A.lam *
                  ∑ j ∈ Finset.range n, Real.sqrt (A.rho (k₁ + j)) * ‖A.dir (k₁ + j)‖ from by
                simp_rw [mul_assoc, ← Finset.mul_sum]] at h1
            linarith [mul_le_mul_of_nonneg_left hcs hc2.le]
          have hcomp_sq : ipgmC1 L ϱ A.lam * (Real.sqrt Sd - c₄ / (2 * ipgmC1 L ϱ A.lam)) ^ 2 ≤
              c₃ + c₄ ^ 2 / (4 * ipgmC1 L ϱ A.lam) := by
            have hid : ipgmC1 L ϱ A.lam * (Real.sqrt Sd - c₄ / (2 * ipgmC1 L ϱ A.lam)) ^ 2 =
                ipgmC1 L ϱ A.lam * Sd - c₄ * Real.sqrt Sd + c₄ ^ 2 / (4 * ipgmC1 L ϱ A.lam) := by
              rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hSd_nn]; field_simp [hc1.ne']; ring
            have hm_n := hm_le n; dsimp only [c₃, c₄] at *; linarith
          have hsqrt_bnd : Real.sqrt Sd ≤ B := by
            have h1 := Real.sqrt_le_sqrt ((le_div_iff₀' hc1).2 hcomp_sq)
            rw [Real.sqrt_sq_eq_abs] at h1
            have h2 := le_trans (le_abs_self _) h1
            dsimp only [B]; linarith
          simpa only [Real.sq_sqrt hSd_nn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_bnd 2
        · refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
            (c := (φr k₁ - m) / (ipgmC1 L ϱ A.lam / 4)) fun n ↦ ?_
          have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) ↦
            A.adaptive_descent hf hg heps_le htheta_le herr_adapt (hdom j)
          rw [← Finset.mul_sum, htel n] at h1
          exact (le_div_iff₀' (by linarith)).2 (by linarith [hm_le n])
      exact (summable_nat_add_iff k₁).1 (hsum_shift.congr fun j ↦ by rw [Nat.add_comm j k₁])
  have hconv := convergence_zero_scheme S
    (continuous_gradMap (satisfiesDescent_iff.1 hf).2.1 hg A.lam_pos hrl)
    ⟨2 * A.lam, fun k ↦ A.step_le_two_mul_lam (eps_le_r_all_pgm A heps_le htheta_le k)⟩ hsum_d
  rcases hconv with ⟨⟨heps_lim, hr_lim⟩, hG_zero, hsum_step, host, hisol⟩
  have hstep_lim : Tendsto (fun k : ℕ ↦ ‖A.x k - A.x (k + 1)‖) atTop (𝓝 0) := by
    have hsum_step' : Summable (fun k : ℕ ↦ ‖A.x (k + 1) - A.x k‖ ^ 2) := by
      dsimp [S] at hsum_step; simpa [A.toInexactZeroScheme_x hf hg] using hsum_step
    have h1 : Tendsto (fun k : ℕ ↦ Real.sqrt (‖A.x (k + 1) - A.x k‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsum_step'.tendsto_atTop_zero
    exact h1.congr fun k ↦ by rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  have hstat : ∀ xBar ∈ Optimization.clusterSet A.x,
      (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal) + g z) xBar :=
    fun xBar hxBar ↦ (stationary_of_gradMap_eq_zero (satisfiesDescent_iff.1 hf).2.1 hg A.lam_pos
      hrl (hG_zero xBar hxBar)).2
  exact ⟨⟨heps_lim, hr_lim⟩, ⟨hstat, hstep_lim⟩, host, hisol⟩

end EstimateAndDescentSection

end Papers.arxiv_2307_15596
