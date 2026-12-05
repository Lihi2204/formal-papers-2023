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
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 3.2 Inexact Proximal Point Method for Weakly Convex Functions

Formalization of Section 3.2 (`Inexact Proximal Point Method`, `main.tex:604-707`) of
`arXiv:2307.15596v1` ("Inexact Proximal Methods for Weakly Convex Functions" by Pham Duy Khanh,
Boris S. Mordukhovich, Vo Thanh Phat, and Dat Ba Tran):

- `Proposition 3.9`: `C¹`-smoothness, explicit gradient formula,
  `λ⁻¹`-descent property, and stationarity transfer for the Moreau envelope of a weakly convex
  function (`hasGradientAt_moreauEnv_of_weaklyConvex`, `gradient_moreauEnv_of_weaklyConvex`,
  `contDiff_one_moreauEnv_of_weaklyConvex`, `satisfiesDescent_moreauEnv_of_weaklyConvex`,
  `stationary_of_moreauEnv_stationary`).
- `Remark 3.10`: reduction of `InexactPPM` to
  `InexactZeroScheme (gradient e_λ g)` (`InexactPPM.norm_gSeq_sub_gradient_le`,
  `InexactPPM.toInexactZeroScheme`).
- `Theorem 3.11`: subsequential convergence, cluster-set
  properties, and convergence from an isolated cluster point under `¬ Tendsto ‖x k‖`
  (`convergence_ppm`).
- `Theorem 3.12`: full-sequence convergence and R-linear /
  polynomial convergence rates under the Kurdyka–Łojasiewicz property (`convergence_kl_ppm`,
  `convergence_kl_ppm_rates`).
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace NNReal

/-! ### Moreau Envelope Properties (`Proposition 3.9`) -/

section MoreauProperties

private lemma toReal_highOrderMoreauEnv_weaklyConvex_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ϱ lam : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g)
    (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (z : H) :
    (VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal =
      (TauCeti.moreauYosida (shiftQuad g ϱ) (lam / (1 - ϱ * lam)).toNNReal
        ((1 - ϱ * lam)⁻¹ • z)).toReal -
        (ϱ / (2 * (1 - ϱ * lam))) * ‖z‖ ^ 2 := by
  have heq := highOrderMoreauEnv_weaklyConvex_eq_moreauYosida_shiftQuad g hlam hrho_lam z
  have hbot := highOrderMoreauEnv_ne_bot_of_weaklyConvex hg hlam hrho_lam z
  have htop := highOrderMoreauEnv_ne_top_of_weaklyConvex hg (lam := lam) z
  have htoReal := congrArg EReal.toReal heq
  rw [EReal.toReal_add htop hbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe] at htoReal
  linarith

/-- `Proposition 3.9(i)` (Fréchet differentiability and gradient formula): for a `ϱ`-weakly
convex function `g : H → EReal`, `0 < lam`, and `ϱ * lam < 1`, the real-valued Moreau envelope
`z ↦ (e_λ g(z)).toReal` has gradient `λ⁻¹ (x - prox_{λ g}(x))` at every `x : H`. -/
theorem hasGradientAt_moreauEnv_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    HasGradientAt (fun z : H ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal)
      (lam⁻¹ • (x - proxOp g lam x)) x := by
  let c : ℝ := 1 - ϱ * lam
  have hc_pos : 0 < c := sub_pos.2 hrho_lam
  let α : ℝ := c⁻¹
  let τ : ℝ≥0 := (lam / c).toNNReal
  have hτ_pos : 0 < τ := Real.toNNReal_pos.2 (div_pos hlam hc_pos)
  have hτ_coe : (τ : ℝ) = lam / c := Real.coe_toNNReal _ (div_pos hlam hc_pos).le
  let M : H → ℝ := fun z ↦ (TauCeti.moreauYosida (shiftQuad g ϱ) τ z).toReal
  have hM_grad : HasGradientAt M
      ((τ : ℝ)⁻¹ • (α • x - VariationalAnalysis.proximalOp (shiftQuad g ϱ) τ (α • x)))
      (α • x) :=
    VariationalAnalysis.hasGradientAt_toReal_moreauYosida
      (shiftQuad_isProperPotential hg) (shiftQuad_convex_epigraph hg) (shiftQuad_lsc hg)
      hτ_pos (α • x)
  have hM_comp : HasGradientAt (fun z : H ↦ M (α • z))
      (α • ((τ : ℝ)⁻¹ • (α • x - VariationalAnalysis.proximalOp (shiftQuad g ϱ) τ (α • x))))
      x := by
    have hfd : HasFDerivAt (fun z : H ↦ M (α • z))
        (InnerProductSpace.toDual ℝ H
          (α • ((τ : ℝ)⁻¹ •
            (α • x - VariationalAnalysis.proximalOp (shiftQuad g ϱ) τ (α • x)))))
        x :=
      (hM_grad.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul α)).congr_fderiv (by
        ext w
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
        change ⟪(τ : ℝ)⁻¹ • (α • x - VariationalAnalysis.proximalOp (shiftQuad g ϱ) τ (α • x)),
            α • w⟫_ℝ =
          ⟪α • ((τ : ℝ)⁻¹ • (α • x - VariationalAnalysis.proximalOp (shiftQuad g ϱ) τ (α • x))),
            w⟫_ℝ
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_left]
        ring)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt
  have hq_grad : HasGradientAt (fun z : H ↦ (ϱ / (2 * c)) * ‖z‖ ^ 2) ((ϱ / c) • x) x := by
    have hfd : HasFDerivAt (fun z : H ↦ (ϱ / (2 * c)) * ‖z‖ ^ 2)
        (InnerProductSpace.toDual ℝ H ((ϱ / c) • x)) x :=
      (((hasFDerivAt_id x).norm_sq).const_mul (ϱ / (2 * c))).congr_fderiv (by
        ext w
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          id_eq, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]
        change (ϱ / (2 * c)) * ((2 : ℝ) * ⟪x, w⟫_ℝ) = ⟪(ϱ / c) • x, w⟫_ℝ
        rw [real_inner_smul_left]
        field_simp [hc_pos.ne'])
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt
  have hsub : HasGradientAt ((fun z : H ↦ M (α • z)) - fun z : H ↦ (ϱ / (2 * c)) * ‖z‖ ^ 2)
      (α • ((τ : ℝ)⁻¹ • (α • x - VariationalAnalysis.proximalOp (shiftQuad g ϱ) τ (α • x))) -
        (ϱ / c) • x) x := by
    simpa only [← map_sub, LinearIsometryEquiv.symm_apply_apply] using
      (hM_comp.hasFDerivAt.sub hq_grad.hasFDerivAt).hasGradientAt
  have hfun : ((fun z : H ↦ M (α • z)) - fun z : H ↦ (ϱ / (2 * c)) * ‖z‖ ^ 2) =
      fun z : H ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal :=
    funext fun z ↦ by
      rw [Pi.sub_apply, toReal_highOrderMoreauEnv_weaklyConvex_eq hg hlam hrho_lam z]
  have hvec :
      α • ((τ : ℝ)⁻¹ • (α • x - VariationalAnalysis.proximalOp (shiftQuad g ϱ) τ (α • x))) -
        (ϱ / c) • x = lam⁻¹ • (x - proxOp g lam x) := by
    rw [← proxOp_weaklyConvex_eq_proximalOp_shiftQuad hg hlam hrho_lam x]
    have h1 : α * ((τ : ℝ)⁻¹ * α) - ϱ / c = lam⁻¹ := by
      rw [hτ_coe]; dsimp only [α, c]; field_simp [hc_pos.ne', hlam.ne']
    have h2 : α * (τ : ℝ)⁻¹ = lam⁻¹ := by
      rw [hτ_coe]; dsimp only [α]; field_simp [hc_pos.ne', hlam.ne']
    calc α • ((τ : ℝ)⁻¹ • (α • x - proxOp g lam x)) - (ϱ / c) • x
        = (α * ((τ : ℝ)⁻¹ * α) - ϱ / c) • x - (α * (τ : ℝ)⁻¹) • proxOp g lam x := by
            simp only [smul_sub, smul_smul]; rw [sub_smul]; abel
      _ = lam⁻¹ • (x - proxOp g lam x) := by rw [h1, h2, smul_sub]
  rwa [hfun, hvec] at hsub

/-- `Proposition 3.9(i)` (gradient formula):
`gradient (fun z ↦ (e_λ g z).toReal) x = λ⁻¹ (x - prox_{λ g}(x))`. -/
theorem gradient_moreauEnv_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    gradient (fun z : H ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal) x =
      lam⁻¹ • (x - proxOp g lam x) :=
  (hasGradientAt_moreauEnv_of_weaklyConvex hg hlam hrho_lam x).gradient

/-- `Proposition 3.9(i)` (`C¹` smoothness): the real-valued Moreau envelope
`z ↦ (e_λ g z).toReal` of a `ϱ`-weakly convex function is `C¹`-smooth when `0 < lam` and
`ϱ * lam < 1`. -/
theorem contDiff_one_moreauEnv_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) :
    ContDiff ℝ 1 (fun z : H ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal) := by
  let e : H → ℝ := fun z ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal
  have hdiff : Differentiable ℝ e := fun z ↦
    (hasGradientAt_moreauEnv_of_weaklyConvex hg hlam hrho_lam z).differentiableAt
  have hfderiv : fderiv ℝ e = fun z : H ↦
      InnerProductSpace.toDual ℝ H (lam⁻¹ • (z - proxOp g lam z)) :=
    funext fun z ↦ (hasGradientAt_moreauEnv_of_weaklyConvex hg hlam hrho_lam z).hasFDerivAt.fderiv
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, ?_⟩
  rw [hfderiv]
  have hprox_cont : Continuous (proxOp g lam) :=
    (proxOp_lipschitzWith_of_weaklyConvex hg hlam hrho_lam).continuous
  exact (InnerProductSpace.toDual ℝ H).continuous.comp
    (continuous_const.smul (continuous_id.sub hprox_cont))

/-- `Proposition 3.9(ii)`: the real-valued Moreau envelope `z ↦ (e_λ g z).toReal` of a
`ϱ`-weakly convex function satisfies the descent condition with constant `λ⁻¹` when `0 < lam`
and `ϱ * lam < 1`. -/
theorem satisfiesDescent_moreauEnv_of_weaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) :
    SatisfiesDescent
      (fun z : H ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal) lam⁻¹ := by
  rw [satisfiesDescent_iff_convexOn (contDiff_one_moreauEnv_of_weaklyConvex hg hlam hrho_lam)
    (inv_pos.2 hlam)]
  have hϱ : 0 ≤ ϱ := (isWeaklyConvex_iff.1 hg).1
  let lam' : ℝ := if ϱ = 0 then lam + 1 else (lam + ϱ⁻¹) / 2
  have hlam'_gt : lam < lam' := by
    by_cases h0 : ϱ = 0
    · simp only [lam', h0, ↓reduceIte]; linarith
    · simp only [lam', h0, ↓reduceIte]
      have hϱ_pos : 0 < ϱ := lt_of_le_of_ne hϱ (Ne.symm h0)
      have hlt : lam < ϱ⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hϱ_pos]; linarith
      linarith
  have hlam'_pos : 0 < lam' := hlam.trans hlam'_gt
  have hrho_lam' : ϱ * lam' < 1 := by
    by_cases h0 : ϱ = 0
    · simp [h0]
    · simp only [lam', h0, ↓reduceIte]
      have hϱ_pos : 0 < ϱ := lt_of_le_of_ne hϱ (Ne.symm h0)
      have hlt : lam < ϱ⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hϱ_pos]; linarith
      have hmul : ϱ * ((lam + ϱ⁻¹) / 2) < ϱ * ϱ⁻¹ := mul_lt_mul_of_pos_left (by linarith) hϱ_pos
      simpa [mul_inv_cancel₀ h0] using hmul
  have hthresh : ENNReal.ofReal lam < VariationalAnalysis.highOrderProxThreshold g 2 := by
    have hne : VariationalAnalysis.highOrderMoreauEnv g 2 lam' 0 ≠ ⊥ :=
      highOrderMoreauEnv_ne_bot_of_weaklyConvex hg hlam'_pos hrho_lam' 0
    have hle : ENNReal.ofReal lam' ≤ VariationalAnalysis.highOrderProxThreshold g 2 := by
      rw [VariationalAnalysis.highOrderProxThreshold_def]
      exact le_sSup ⟨lam', hlam'_pos, rfl, 0, bot_lt_iff_ne_bot.2 hne⟩
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hlam'_pos).2 hlam'_gt) hle
  have hg_prop := (isWeaklyConvex_iff.1 hg).2.1
  have hconv := VariationalAnalysis.convexOn_toReal_asplundFun hg_prop hlam hthresh
  refine hconv.congr fun z _ ↦ ?_
  dsimp only
  rw [VariationalAnalysis.toReal_asplundFun_eq_sub_toReal_highOrderMoreauEnv
    hg_prop hlam hthresh z]
  ring

/-- `Proposition 3.9(iii)`: every stationary point of `z ↦ (e_λ g z).toReal` is a fixed point
of `prox_{λ g}` and a stationary point of `g` (`0 ∈ ∂g(x)`). -/
theorem stationary_of_moreauEnv_stationary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) {x : H}
    (hstat : gradient (fun z : H ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal) x =
      0) :
    proxOp g lam x = x ∧ (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff g x ∧
      (0 : H →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff g x := by
  rw [gradient_moreauEnv_of_weaklyConvex hg hlam hrho_lam x, smul_eq_zero,
    or_iff_right (inv_ne_zero hlam.ne'), sub_eq_zero] at hstat
  have hprox_eq : proxOp g lam x = x := hstat.symm
  have hx_mem : x ∈ VariationalAnalysis.highOrderProxOp g 2 lam x := by
    simpa [hprox_eq] using proxOp_mem_highOrderProxOp_of_weaklyConvex hg hlam hrho_lam x
  have hmin : IsMinOn (VariationalAnalysis.highOrderProxObj g 2 lam x) Set.univ x :=
    VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hx_mem
  have hbot_obj : VariationalAnalysis.highOrderProxObj g 2 lam x x ≠ ⊥ := by
    rw [hx_mem.2.2]
    exact VariationalAnalysis.highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp hx_mem
  have htop_obj : VariationalAnalysis.highOrderProxObj g 2 lam x x ≠ ⊤ := by
    rw [hx_mem.2.2]
    exact VariationalAnalysis.highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp hx_mem
  have h0_obj : (0 : H →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (VariationalAnalysis.highOrderProxObj g 2 lam x) x :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin hbot_obj htop_obj
      (hmin.isLocalMin Filter.univ_mem)
  have hq_fd : HasFDerivAt (fun y : H ↦ ‖x - y‖ ^ 2 / (2 * lam)) (0 : H →L[ℝ] ℝ) x := by
    have hfd := VariationalAnalysis.hasFDerivAt_rpow_norm_sub_div_right x x one_lt_two hlam
    simpa [Real.rpow_two, sub_self, map_zero, smul_zero, neg_zero] using hfd
  have hobj_eq : VariationalAnalysis.highOrderProxObj g 2 lam x =
      fun y : H ↦ g y + ((‖x - y‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
    ext y; simp [VariationalAnalysis.highOrderProxObj_apply]
  rw [hobj_eq, VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq_fd,
    sub_zero] at h0_obj
  have h0_lim : (0 : H →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff g x :=
    VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff g x h0_obj
  have h0_inner : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff g x := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]; exact h0_lim
  exact ⟨hprox_eq, h0_inner, h0_lim⟩

end MoreauProperties

/-! ### Reduction to the Continuous Zero-Finding Scheme (`Remark 3.10`) -/

section Reduction

/-- `Remark 3.10`: in `InexactPPM`, `gSeq k` approximates `gradient (e_λ g) (x k)` to within
tolerance `eps k`. -/
theorem InexactPPM.norm_gSeq_sub_gradient_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) (k : ℕ) :
    ‖A.gSeq k - gradient (fun z : H ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 A.lam z).toReal)
      (A.x k)‖ ≤ A.eps k := by
  rw [gradient_moreauEnv_of_weaklyConvex hg A.lam_pos A.rho_mul_lam_lt (A.x k), A.gSeq_eq k,
    ← smul_sub, show (A.x k - A.p k) - (A.x k - proxOp g A.lam (A.x k)) =
      proxOp g A.lam (A.x k) - A.p k by abel,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 A.lam_pos.le), norm_sub_rev]
  calc A.lam⁻¹ * ‖A.p k - proxOp g A.lam (A.x k)‖
      ≤ A.lam⁻¹ * (A.lam * A.eps k) :=
        mul_le_mul_of_nonneg_left (A.p_spec k) (inv_nonneg.2 A.lam_pos.le)
    _ = A.eps k := inv_mul_cancel_left₀ A.lam_pos.ne' _

/-- `Remark 3.10`: realization of `InexactPPM` as an `InexactZeroScheme` for the gradient
`gradient (fun z ↦ (e_λ g z).toReal)`. -/
noncomputable def InexactPPM.toInexactZeroScheme {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) :
    InexactZeroScheme
      (gradient (fun z : H ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 A.lam z).toReal)) where
  x := A.x
  g := A.gSeq
  d := A.d
  eps := A.eps
  r := A.r
  t := A.t
  mu := A.mu
  theta := A.theta
  eps_pos := A.eps_pos
  r_pos := A.r_pos
  mu_mem := A.mu_mem
  theta_mem := A.theta_mem
  g_spec := A.norm_gSeq_sub_gradient_le hg
  r_succ := A.r_succ
  eps_succ := A.eps_succ
  d_eq := A.d_eq
  t_pos := fun k ↦ A.tau₁_pos.trans_le (A.t_mem k).1
  x_succ := A.x_succ

/-- Projection `.x` of `InexactPPM.toInexactZeroScheme`. -/
@[simp]
theorem InexactPPM.toInexactZeroScheme_x {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hg).x = A.x := by rfl

/-- Projection `.g` of `InexactPPM.toInexactZeroScheme`. -/
@[simp]
theorem InexactPPM.toInexactZeroScheme_g {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hg).g = A.gSeq := by rfl

/-- Projection `.d` of `InexactPPM.toInexactZeroScheme`. -/
@[simp]
theorem InexactPPM.toInexactZeroScheme_d {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hg).d = A.d := by rfl

/-- Projection `.eps` of `InexactPPM.toInexactZeroScheme`. -/
@[simp]
theorem InexactPPM.toInexactZeroScheme_eps {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hg).eps = A.eps := by rfl

/-- Projection `.r` of `InexactPPM.toInexactZeroScheme`. -/
@[simp]
theorem InexactPPM.toInexactZeroScheme_r {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hg).r = A.r := by rfl

/-- Projection `.t` of `InexactPPM.toInexactZeroScheme`. -/
@[simp]
theorem InexactPPM.toInexactZeroScheme_t {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hg).t = A.t := by rfl

/-- Projection `.mu` of `InexactPPM.toInexactZeroScheme`. -/
@[simp]
theorem InexactPPM.toInexactZeroScheme_mu {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hg).mu = A.mu := by rfl

/-- Projection `.theta` of `InexactPPM.toInexactZeroScheme`. -/
@[simp]
theorem InexactPPM.toInexactZeroScheme_theta {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal} {ϱ : ℝ}
    (A : InexactPPM g ϱ) (hg : IsWeaklyConvex ϱ g) :
    (A.toInexactZeroScheme hg).theta = A.theta := by rfl

end Reduction

/-! ### Convergence Theorems (`Theorem 3.11` and `Theorem 3.12`) -/

section ConvergenceTheorems

private lemma coe_toReal_highOrderMoreauEnv_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) :
    (fun z : H ↦ ((VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal : EReal)) =
      VariationalAnalysis.highOrderMoreauEnv g 2 lam :=
  funext fun z ↦ EReal.coe_toReal (highOrderMoreauEnv_ne_top_of_weaklyConvex hg z)
    (highOrderMoreauEnv_ne_bot_of_weaklyConvex hg hlam hrho_lam z)

/-- `Theorem 3.11`: convergence of `InexactPPM` under
`¬ Tendsto (fun k ↦ ‖A.x k‖) atTop atTop` for any `ϱ ≥ 0` (`IsWeaklyConvex ϱ g`). -/
theorem convergence_ppm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [ProperSpace H] {ϱ : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (A : InexactPPM g ϱ)
    (hnot_unbdd : ¬ Tendsto (fun k : ℕ ↦ ‖A.x k‖) atTop atTop) :
    (Tendsto A.eps atTop (𝓝 0) ∧ Tendsto A.r atTop (𝓝 0)) ∧
    (∀ xBar ∈ Optimization.clusterSet A.x,
      (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff g xBar) ∧
    (Bornology.IsBounded (Set.range A.x) →
      (Optimization.clusterSet A.x).Nonempty ∧
      IsCompact (Optimization.clusterSet A.x) ∧
      IsConnected (Optimization.clusterSet A.x)) ∧
    (∀ xBar ∈ Optimization.clusterSet A.x,
      (∃ U ∈ 𝓝 xBar, U ∩ Optimization.clusterSet A.x = {xBar}) →
      Tendsto A.x atTop (𝓝 xBar)) := by
  let e : H → ℝ := fun z ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 A.lam z).toReal
  let S := A.toInexactZeroScheme hg
  have he_cd : ContDiff ℝ 1 e :=
    contDiff_one_moreauEnv_of_weaklyConvex hg A.lam_pos A.rho_mul_lam_lt
  have he_desc : SatisfiesDescent e A.lam⁻¹ :=
    satisfiesDescent_moreauEnv_of_weaklyConvex hg A.lam_pos A.rho_mul_lam_lt
  have htau₂ : A.tau₂ < 2 / A.lam⁻¹ := by
    rw [div_inv_eq_mul]; exact A.tau₂_lt
  have hc_nonneg : 0 ≤ A.tau₁ * (1 - (A.lam⁻¹ / 2) * A.tau₂) := by
    have hmul : A.lam⁻¹ * A.tau₂ < 2 := (lt_div_iff₀' (inv_pos.2 A.lam_pos)).1 htau₂
    exact mul_nonneg A.tau₁_pos.le (by linarith)
  have he_anti : Antitone (fun k : ℕ ↦ e (A.x k)) := antitone_nat_of_succ_le fun k ↦ by
    have hstep := S.descent_step he_desc htau₂ (by simpa [S] using A.t_mem k)
    have hnonneg : 0 ≤ A.tau₁ * (1 - (A.lam⁻¹ / 2) * A.tau₂) * ‖S.d k‖ ^ 2 :=
      mul_nonneg hc_nonneg (sq_nonneg _)
    simp only [S, InexactPPM.toInexactZeroScheme_x] at hstep
    linarith
  rw [tendsto_atTop_atTop] at hnot_unbdd
  push Not at hnot_unbdd
  obtain ⟨b, hb⟩ := hnot_unbdd
  let R : ℝ := max b 0
  obtain ⟨z₀, _, hz₀_min⟩ := (isCompact_closedBall (0 : H) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (le_max_right b 0)⟩ he_cd.continuous.continuousOn
  have hbdd : BddBelow (Set.range (e ∘ S.x)) := by
    refine ⟨e z₀, Set.forall_mem_range.2 fun k ↦ ?_⟩
    obtain ⟨j, hkj, hjb⟩ := hb k
    have hj_ball : A.x j ∈ Metric.closedBall (0 : H) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hjb.le.trans (le_max_left b 0)
    have h1 : e z₀ ≤ e (A.x j) := hz₀_min hj_ball
    have h2 : e (A.x j) ≤ e (A.x k) := he_anti hkj
    simpa [S] using h1.trans h2
  obtain ⟨h1, h2, h3, h4⟩ := convergence_irg_constant he_desc S A.tau₁_pos htau₂
    (fun k ↦ by simpa [S] using A.t_mem k) hbdd
  refine ⟨by simpa [S] using h1, fun xBar hxBar ↦ ?_, by simpa [S] using h3,
    by simpa [S] using h4⟩
  have hstat : gradient e xBar = 0 := h2 xBar (by simpa [S] using hxBar)
  exact (stationary_of_moreauEnv_stationary hg A.lam_pos A.rho_mul_lam_lt hstat).2.1

/-- `Theorem 3.12` (`\label{convergence KL ppm}`, global convergence, generalizing the source by
omitting the redundant initial condition `A.eps 0 ≤ A.r 0`): if `A.theta ≤ A.mu` and the
Moreau envelope `e_λ g` has the KL property at a cluster point `xBar`, then `A.x k → xBar` and
`0 ∈ ∂g(xBar)`. -/
theorem convergence_kl_ppm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ϱ : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g)
    (A : InexactPPM g ϱ) (htheta_le : A.theta ≤ A.mu)
    {xBar : H} (hxBar : xBar ∈ Optimization.clusterSet A.x)
    (hkl : HasKLPropertyAt (VariationalAnalysis.highOrderMoreauEnv g 2 A.lam) xBar) :
    Tendsto A.x atTop (𝓝 xBar) ∧
      (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff g xBar := by
  let e : H → ℝ := fun z ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 A.lam z).toReal
  let S := A.toInexactZeroScheme hg
  have he_desc : SatisfiesDescent e A.lam⁻¹ :=
    satisfiesDescent_moreauEnv_of_weaklyConvex hg A.lam_pos A.rho_mul_lam_lt
  have htau₂ : A.tau₂ < 2 / A.lam⁻¹ := by
    rw [div_inv_eq_mul]; exact A.tau₂_lt
  have hkl' : HasKLPropertyAt (fun z : H ↦ (e z : EReal)) xBar := by
    simpa only [e, coe_toReal_highOrderMoreauEnv_eq hg A.lam_pos A.rho_mul_lam_lt] using hkl
  obtain ⟨hlim, hgrad⟩ := convergence_irg_kl he_desc S A.tau₁_pos htau₂
    (fun k ↦ by simpa [S] using A.t_mem k)
    (by simpa [S] using htheta_le) (by simpa [S] using hxBar) hkl'
  exact ⟨by simpa [S] using hlim,
    (stationary_of_moreauEnv_stationary hg A.lam_pos A.rho_mul_lam_lt hgrad).2.1⟩

/-- `Theorem 3.12` (`\label{convergence KL ppm}`, convergence rates, generalizing the source by
omitting `A.eps 0 ≤ A.r 0`): under a power-law KL property with exponent `q ∈ (0, 1)` when
`(nullIterSet A.x)ᶜ` is infinite, `nonNullSeq A.x` converges R-linearly for `q ≤ 1 / 2` and at
polynomial rate `O(k ^ (-((1 - q) / (2 * q - 1))))` for `1 / 2 < q`. -/
theorem convergence_kl_ppm_rates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ϱ : ℝ} {g : H → EReal} (hg : IsWeaklyConvex ϱ g)
    (A : InexactPPM g ϱ) (htheta_le : A.theta ≤ A.mu)
    {xBar : H} (hxBar : xBar ∈ Optimization.clusterSet A.x)
    (hinf : (nullIterSet A.x)ᶜ.Infinite)
    {M q : ℝ} (hM : 0 < M) (hq : q ∈ Set.Ioo 0 1)
    (hkl : HasDesingularizedKLAt (VariationalAnalysis.highOrderMoreauEnv g 2 A.lam) xBar
      (klPowerFun M q)) :
    (q ≤ 1 / 2 → Optimization.ConvergesRLinearlyTo (nonNullSeq A.x) xBar) ∧
    (1 / 2 < q →
      ∃ γ > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N,
        ‖nonNullSeq A.x k - xBar‖ ≤ γ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  let e : H → ℝ := fun z ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 A.lam z).toReal
  let S := A.toInexactZeroScheme hg
  have he_desc : SatisfiesDescent e A.lam⁻¹ :=
    satisfiesDescent_moreauEnv_of_weaklyConvex hg A.lam_pos A.rho_mul_lam_lt
  have htau₂ : A.tau₂ < 2 / A.lam⁻¹ := by
    rw [div_inv_eq_mul]; exact A.tau₂_lt
  have hkl' : HasDesingularizedKLAt (fun z : H ↦ (e z : EReal)) xBar (klPowerFun M q) := by
    simpa only [e, coe_toReal_highOrderMoreauEnv_eq hg A.lam_pos A.rho_mul_lam_lt] using hkl
  have hrates := convergence_irg_kl_rates he_desc S A.tau₁_pos htau₂
    (fun k ↦ by simpa [S] using A.t_mem k)
    (by simpa [S] using htheta_le) (by simpa [S] using hxBar)
    (by simpa [S] using hinf) hM hq hkl'
  simpa [S] using hrates

end ConvergenceTheorems

end Papers.arxiv_2307_15596
