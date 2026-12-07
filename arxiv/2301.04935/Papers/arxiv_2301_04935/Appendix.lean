module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v2),
   https://arxiv.org/abs/2301.04935v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import Papers.arxiv_2301_04935.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Auxiliary Series Bounds and Moreau Envelope Gradient Comparison

Auxiliary analytical estimates for composite first-order optimization on real Hilbert spaces:

* Harmonic partial-sum upper bound `sum_inv_succ_le_one_add_log` and reciprocal square-root
  partial-sum lower bound `two_mul_sqrt_add_one_sub_two_le_sum_inv_sqrt`.
* Two-sided norm comparison `norm_grad_moreauEnv_vs_proxGradMapping` between the proximal gradient
  mapping `TauCeti.gradMapping g φ (Real.toNNReal L⁻¹) x` and the Moreau envelope gradient of
  `TauCeti.erealCompositeObj f φ` at parameter `Real.toNNReal (2 * L)⁻¹`.

## Main declarations

* `Papers.arxiv_2301_04935.sum_inv_succ_le_one_add_log`
* `Papers.arxiv_2301_04935.two_mul_sqrt_add_one_sub_two_le_sum_inv_sqrt`
* `Papers.arxiv_2301_04935.norm_grad_moreauEnv_vs_proxGradMapping`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v2`: Appendix B (`lem:env-gradient-mapping` and `lem:bound-series`). The proximal
gradient mapping and composite objective reuse `TauCeti.gradMapping`, `TauCeti.erealCompositeObj`,
and `TauCeti.compositeObj`.

## Formalization Notes

None.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section

/-! ### Harmonic and reciprocal square-root series estimates -/

section BoundSeries

/-- Harmonic sum upper bound: for `1 ≤ K`, `∑ k ∈ range K, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log K`. -/
theorem sum_inv_succ_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log (K : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, inv_one]
  have hlog := Optimization.sum_inv_succ_le_log m
  have hbij : ∑ k ∈ Finset.range m, ((k + 1 : ℕ) + 1 : ℝ)⁻¹ =
      ∑ t ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + 1) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.2 ⟨Nat.succ_pos k, Finset.mem_range.1 hk⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun t ht ↦ ⟨t - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 ht; omega),
        by have := Finset.mem_Icc.1 ht; omega⟩)
      (fun k _ ↦ by simp [one_div])
  have hcm : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hbij, hcm]
  linarith

/-- One-step integral lower bound for `s ↦ (s + 1)^{-1/2}`:
`2 * (√(k + 2) - √(k + 1)) ≤ 1 / √(k + 1)`. -/
private lemma two_mul_sqrt_succ_sub_le_inv_sqrt (k : ℕ) :
    2 * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hsq1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1.le
  have hsq2 : Real.sqrt ((k : ℝ) + 2) ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt hk2.le
  have hpos1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 hk1
  have hpos2 : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.2 hk2
  have hle : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
  have hdiff : (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) *
      (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) = 1 := by nlinarith
  have hden : 2 * Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1) := by
    linarith
  rw [le_div_iff₀ hpos1]
  nlinarith [sub_nonneg.2 hle]

/-- Reciprocal square-root sum lower bound: for every `K : ℕ`,
`2 * Real.sqrt (K + 1) - 2 ≤ ∑ k ∈ range K, 1 / Real.sqrt (k + 1)`. -/
theorem two_mul_sqrt_add_one_sub_two_le_sum_inv_sqrt (K : ℕ) :
    2 * Real.sqrt ((K : ℝ) + 1) - 2 ≤ ∑ k ∈ Finset.range K, 1 / Real.sqrt ((k : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := two_mul_sqrt_succ_sub_le_inv_sqrt k
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

end BoundSeries

/-! ### Moreau envelope gradient vs. proximal gradient mapping -/

section EnvGradientMappingDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma epigraph_convex_comb {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {p y : E} (hp : φ p ≠ ⊤) (hy : φ y ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    φ ((1 - t) • p + t • y) ≤ (((1 - t) * (φ p).toReal + t * (φ y).toReal : ℝ) : EReal) := by
  have hp_mem : (p, (φ p).toReal) ∈ {q : E × ℝ | φ q.1 ≤ q.2} :=
    (EReal.coe_toReal hp (hφ.isProper.ne_bot p)).symm.le
  have hy_mem : (y, (φ y).toReal) ∈ {q : E × ℝ | φ q.1 ≤ q.2} :=
    (EReal.coe_toReal hy (hφ.isProper.ne_bot y)).symm.le
  simpa [smul_eq_mul] using
    hφ.convex_epigraph hp_mem hy_mem (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)

end EnvGradientMappingDefs

section EnvGradientMapping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma half_inv_lipschitz_params {L lam : ℝ} {f : E → ℝ} {g : E → E} {φ : E → EReal}
    (hf : TauCeti.HasLipschitzGrad L f g) (hφ : IsPhiAssum lam φ) (hL : 0 < L) :
    NonsmoothOptimization.IsWeaklyConvex L f ∧
      ((Real.toNNReal (2 * L)⁻¹ : ℝ≥0) : ℝ) * (L - lam) < 1 := by
  refine ⟨NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad
      (fun z ↦ hasGradientAt_iff_hasFDerivAt.2 (hf.hasFDerivAt z)) hf.lipschitz, ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), mul_comm, ← div_eq_mul_inv, div_lt_one (by positivity)]
  linarith [hφ.nonneg]

private lemma secant_compositeReal_proximal_ineq {L lam : ℝ} {f : E → ℝ} {g : E → E}
    {φ : E → EReal} (hf : TauCeti.HasLipschitzGrad L f g) (hφ : IsPhiAssum lam φ)
    (hL : 0 < L) (x y : E) (hy : φ y ≠ ⊤) :
    let η : ℝ≥0 := Real.toNNReal (2 * L)⁻¹
    let p : E := VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x
    TauCeti.compositeObj f φ p + L * ‖x - p‖ ^ 2 + (L / 2) * ‖p - y‖ ^ 2 ≤
      TauCeti.compositeObj f φ y + L * ‖x - y‖ ^ 2 := by
  intro η p
  have hη : 0 < η := Real.toNNReal_pos.2 (by positivity)
  have hη_coe : (η : ℝ) = (2 * L)⁻¹ := Real.coe_toNNReal _ (by positivity)
  obtain ⟨hwc, hcond⟩ := half_inv_lipschitz_params hf hφ hL
  have hp_top := apply_phi_proximalOp_compositeEReal_ne_top hwc hf.continuous hφ hη hcond x
  have h2η : 2 * (η : ℝ) = L⁻¹ := by rw [hη_coe]; field_simp
  have hmin (z : E) (hz : φ z ≠ ⊤) :
      TauCeti.compositeObj f φ p + L * ‖x - p‖ ^ 2 ≤
        TauCeti.compositeObj f φ z + L * ‖x - z‖ ^ 2 := by
    have h := compositeReal_proximalOp_add_le hwc hf.continuous hφ hη hcond x z hz
    simp only [h2η, div_inv_eq_mul, mul_comm _ L] at h
    exact h
  have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (L / 2) * (1 - t) * ‖p - y‖ ^ 2 ≤
        (TauCeti.compositeObj f φ y + L * ‖x - y‖ ^ 2) -
          (TauCeti.compositeObj f φ p + L * ‖x - p‖ ^ 2) := by
    intro t ht
    set w : E := (1 - t) • p + t • y
    have hcomb := epigraph_convex_comb hφ hp_top hy ht.1.le ht.2.le
    have hw_top : φ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    have hφ_w : (φ w).toReal ≤ (1 - t) * (φ p).toReal + t * (φ y).toReal := by
      rwa [← EReal.coe_toReal hw_top (hφ.isProper.ne_bot w), EReal.coe_le_coe_iff] at hcomb
    have hf_w := NonsmoothOptimization.isWeaklyConvex_iff_secant.1 hwc p y
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hx_w : ‖x - w‖ ^ 2 =
        (1 - t) * ‖x - p‖ ^ 2 + t * ‖x - y‖ ^ 2 - t * (1 - t) * ‖p - y‖ ^ 2 := by
      have hsub : x - w = (1 - t) • (x - p) + t • (x - y) := by
        dsimp only [w]
        calc x - ((1 - t) • p + t • y) = ((1 - t) + t) • x - ((1 - t) • p + t • y) := by
              rw [sub_add_cancel, one_smul]
          _ = (1 - t) • (x - p) + t • (x - y) := by module
      have hpar : 2 * ⟪x - p, x - y⟫ = ‖x - p‖ ^ 2 + ‖x - y‖ ^ 2 - ‖p - y‖ ^ 2 := by
        have h := norm_sub_sq_real (x - p) (x - y)
        rw [show (x - p) - (x - y) = y - p by abel, norm_sub_rev y p] at h
        linarith
      rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le),
        Real.norm_of_nonneg ht.1.le, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
      linear_combination t * (1 - t) * hpar
    have hm := hmin w hw_top
    simp only [TauCeti.compositeObj_def] at hm ⊢
    rw [hx_w] at hm
    have hmul : t * ((L / 2) * (1 - t) * ‖p - y‖ ^ 2) ≤
        t * ((f y + (φ y).toReal + L * ‖x - y‖ ^ 2) -
          (f p + (φ p).toReal + L * ‖x - p‖ ^ 2)) := by
      nlinarith [mul_le_mul_of_nonneg_left (show (1 - t) * f p + t * f y +
          (L / 2) * (1 - t) * t * ‖p - y‖ ^ 2 ≥ f w from by linarith) (zero_le_one' ℝ)]
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (L / 2) * (1 - t) * ‖p - y‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((L / 2) * (1 - 0) * ‖p - y‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  simp only [sub_zero, mul_one] at hle
  linarith

private lemma neg_grad_sub_two_smul_mem_subdiff {L lam : ℝ} {f : E → ℝ} {g : E → E}
    {φ : E → EReal} (hf : TauCeti.HasLipschitzGrad L f g) (hφ : IsPhiAssum lam φ)
    (hL : 0 < L) (x : E) :
    let η : ℝ≥0 := Real.toNNReal (2 * L)⁻¹
    let p : E := VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x
    (-(g p + (2 * L) • (p - x)) ∈ TauCeti.subdifferential (innerₗ E) φ p) := by
  intro η p
  have hη : 0 < η := Real.toNNReal_pos.2 (by positivity)
  have hη_coe : (η : ℝ) = (2 * L)⁻¹ := Real.coe_toNNReal _ (by positivity)
  obtain ⟨hwc, hcond⟩ := half_inv_lipschitz_params hf hφ hL
  have hp_top := apply_phi_proximalOp_compositeEReal_ne_top hwc hf.continuous hφ hη hcond x
  have h2η : 2 * (η : ℝ) = L⁻¹ := by rw [hη_coe]; field_simp
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hφ.isProper.ne_bot
    hp_top).2 fun y hy ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  let ψq : E → ℝ := fun z ↦ f z + L * ‖z - x‖ ^ 2
  have hderiv_ψq : HasFDerivAt ψq (innerSL ℝ (g p + (2 * L) • (p - x))) p := by
    have hf_d := hf.hasFDerivAt p
    have hn_d : HasFDerivAt (fun z : E ↦ L * ‖z - x‖ ^ 2)
        (innerSL ℝ ((2 * L) • (p - x))) p := by
      refine (((hasFDerivAt_id p).sub_const x).norm_sq.const_mul L).congr_fderiv ?_
      ext v
      simp [innerSL_apply_apply]
      ring
    refine (hf_d.add hn_d).congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply]
  let line : ℝ → E := fun t ↦ p + t • (y - p)
  have hline : HasDerivAt line (y - p) 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - p)).const_add p
  have hcomp : HasDerivAt (ψq ∘ line) ⟪g p + (2 * L) • (p - x), y - p⟫ 0 := by
    have hp0 : line 0 = p := by simp [line]
    exact ((hp0 ▸ hderiv_ψq).comp_hasDerivAt 0 hline).congr_deriv (by
      simp only [hp0, innerSL_apply_apply, inner_add_left, real_inner_smul_left, inner_sub_left])
  have hslope_lim : Tendsto (slope (ψq ∘ line) 0) (𝓝[>] 0)
      (𝓝 ⟪g p + (2 * L) • (p - x), y - p⟫) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hcomp.hasDerivWithinAt
  have hslope_ge : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (φ p).toReal - (φ y).toReal ≤ slope (ψq ∘ line) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb := epigraph_convex_comb hφ hp_top hy ht.1.le ht.2.le
    have hw_eq : (1 - t) • p + t • y = line t := by dsimp only [line]; module
    rw [hw_eq] at hcomb
    have hw_top : φ (line t) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    have hφ_w : (φ (line t)).toReal ≤ (1 - t) * (φ p).toReal + t * (φ y).toReal := by
      rwa [← EReal.coe_toReal hw_top (hφ.isProper.ne_bot _), EReal.coe_le_coe_iff] at hcomb
    have hmin := compositeReal_proximalOp_add_le hwc hf.continuous hφ hη hcond x (line t) hw_top
    simp only [h2η, div_inv_eq_mul, mul_comm _ L, TauCeti.compositeObj_def,
      norm_sub_rev x (line t)] at hmin
    change f p + (φ p).toReal + L * ‖x - p‖ ^ 2 ≤
      f (line t) + (φ (line t)).toReal + L * ‖line t - x‖ ^ 2 at hmin
    rw [norm_sub_rev x p] at hmin
    simp only [slope_def_field, Function.comp_apply, sub_zero, show line 0 = p by simp [line]]
    rw [le_div_iff₀ ht.1]
    dsimp only [ψq]
    nlinarith only [hmin, hφ_w, ht.1]
  have hge := ge_of_tendsto hslope_lim hslope_ge
  change (φ p).toReal + -⟪g p + (2 * L) • (p - x), y - p⟫ ≤ (φ y).toReal
  linarith only [hge]

/-- Two-sided norm comparison between the Moreau envelope gradient of
`TauCeti.erealCompositeObj f φ` at parameter `Real.toNNReal (2 * L)⁻¹` and the proximal gradient
mapping `TauCeti.gradMapping g φ (Real.toNNReal L⁻¹) x` for `L`-smooth `f` (`0 < L`) and
`IsPhiAssum lam φ`. -/
theorem norm_grad_moreauEnv_vs_proxGradMapping {L lam : ℝ} {f : E → ℝ} {g : E → E}
    {φ : E → EReal} (hf : TauCeti.HasLipschitzGrad L f g) (hφ : IsPhiAssum lam φ)
    (hL : 0 < L) (x : E) :
    (1 / 4 : ℝ) *
        ‖gradient (fun z ↦
          (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ)
            (Real.toNNReal (2 * L)⁻¹) z).toReal) x‖ ≤
        ‖TauCeti.gradMapping g φ (Real.toNNReal L⁻¹) x‖ ∧
      ‖TauCeti.gradMapping g φ (Real.toNNReal L⁻¹) x‖ ≤
        (3 / 2 : ℝ) * (1 + 1 / Real.sqrt 2) *
          ‖gradient (fun z ↦
            (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ)
              (Real.toNNReal (2 * L)⁻¹) z).toReal) x‖ := by
  set η : ℝ≥0 := Real.toNNReal (2 * L)⁻¹
  set τ : ℝ≥0 := Real.toNNReal L⁻¹
  have hη : 0 < η := Real.toNNReal_pos.2 (by positivity)
  have hτ : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hη_coe : (η : ℝ) = (2 * L)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hτ_coe : (τ : ℝ) = L⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hL).le
  obtain ⟨hwc, hcond⟩ := half_inv_lipschitz_params hf hφ hL
  set p : E := VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x
  set q : E := VariationalAnalysis.proximalOp φ τ (x - L⁻¹ • g x)
  have hp_top := apply_phi_proximalOp_compositeEReal_ne_top hwc hf.continuous hφ hη hcond x
  have hq_top : φ q ≠ ⊤ := VariationalAnalysis.apply_proximalOp_ne_top hφ.isProper
    hφ.convex_epigraph hφ.lsc hτ (x - L⁻¹ • g x)
  have hgrad_norm :
      ‖gradient
          (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal) x‖ =
        2 * L * ‖x - p‖ := by
    rw [gradient_toReal_moreauYosida_compositeEReal hwc hf.continuous hφ hη hcond x, hη_coe,
      inv_inv, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hstep_eq : TauCeti.proxGradStep g φ τ x = q := by
    dsimp only [q]
    classical
    simp only [TauCeti.proxGradStep_def, hτ_coe, TauCeti.proximalMap_def,
      VariationalAnalysis.proximalOp_def]
  have hmap_norm : ‖TauCeti.gradMapping g φ τ x‖ = L * ‖x - q‖ := by
    rw [TauCeti.gradMapping_of_pos g φ hτ x, hτ_coe, inv_inv, hstep_eq, norm_smul,
      Real.norm_of_nonneg hL.le]
  have hpq_le_xq : ‖p - q‖ ≤ ‖x - q‖ := by
    have hsec := secant_compositeReal_proximal_ineq hf hφ hL x q hq_top
    have hq_opt := VariationalAnalysis.toReal_proximalOp_add_le_toReal hφ.isProper
      hφ.isStronglyConvex hφ.nonneg hφ.lsc hτ (x - L⁻¹ • g x) hp_top
    change (φ q).toReal + (τ : ℝ)⁻¹ * ⟪x - L⁻¹ • g x - q, p - q⟫ +
        (lam / 2) * ‖p - q‖ ^ 2 ≤ (φ p).toReal at hq_opt
    rw [hτ_coe, inv_inv, show x - L⁻¹ • g x - q = (x - q) - L⁻¹ • g x by abel,
      inner_sub_left, real_inner_smul_left, mul_sub, ← mul_assoc,
      mul_inv_cancel₀ hL.ne', one_mul] at hq_opt
    have hfg_1 := hf.apply_le_add_inner_add_div_norm_sq x q
    have hfg_2 := hf.neg.apply_le_add_inner_add_div_norm_sq x p
    simp only [Pi.neg_apply, inner_neg_left] at hfg_2
    have hinner : ⟪g x, q - x⟫ - ⟪g x, p - x⟫ + ⟪g x, p - q⟫ = 0 := by
      rw [← inner_sub_right, ← inner_add_right,
        show (q - x) - (p - x) + (p - q) = (0 : E) by abel, inner_zero_right]
    have hpol : 2 * ⟪x - q, p - q⟫ = ‖x - q‖ ^ 2 + ‖p - q‖ ^ 2 - ‖x - p‖ ^ 2 := by
      have h1 : x - p = (x - q) - (p - q) := by abel
      have h2 := norm_sub_sq_real (x - q) (p - q)
      rw [← h1] at h2
      linarith
    have hlam_nn : 0 ≤ (lam / 2) * ‖p - q‖ ^ 2 :=
      mul_nonneg (div_nonneg hφ.nonneg (by norm_num)) (sq_nonneg _)
    rw [norm_sub_rev q x] at hfg_1
    rw [norm_sub_rev p x] at hfg_2
    change f p + (φ p).toReal + L * ‖x - p‖ ^ 2 + (L / 2) * ‖p - q‖ ^ 2 ≤
      f q + (φ q).toReal + L * ‖x - q‖ ^ 2 at hsec
    have hpolL : L * ⟪x - q, p - q⟫ = (L / 2) * (‖x - q‖ ^ 2 + ‖p - q‖ ^ 2 - ‖x - p‖ ^ 2) := by
      linear_combination (L / 2) * hpol
    have hsq_le : L * ‖p - q‖ ^ 2 ≤ L * ‖x - q‖ ^ 2 := by
      linarith only [hsec, hq_opt, hfg_1, hfg_2, hinner, hpolL, hlam_nn]
    have hsq_le' : ‖p - q‖ ^ 2 ≤ ‖x - q‖ ^ 2 := le_of_mul_le_mul_left hsq_le hL
    by_contra! hgt
    nlinarith [norm_nonneg (p - q), norm_nonneg (x - q)]
  have hlower : (1 / 2 : ℝ) * ‖x - p‖ ≤ ‖x - q‖ := by
    have htri : ‖x - p‖ ≤ ‖x - q‖ + ‖p - q‖ := by
      simpa [sub_add_sub_cancel, norm_sub_rev p q] using norm_add_le (x - q) (q - p)
    linarith
  have hpq_le_xp : ‖q - p‖ ≤ 2 * ‖x - p‖ := by
    have hsub_p := neg_grad_sub_two_smul_mem_subdiff hf hφ hL x
    have hsub_q : (τ : ℝ)⁻¹ • (x - L⁻¹ • g x - q) ∈ TauCeti.subdifferential (innerₗ E) φ q :=
      VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hφ.isProper hφ.convex_epigraph
        hφ.lsc hτ (x - L⁻¹ • g x)
    rw [hτ_coe, inv_inv, show (L • (x - L⁻¹ • g x - q) : E) = -(g x + L • (q - x)) by
        rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]; module] at hsub_q
    have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ E) hsub_p hsub_q
    rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
    change ⟪q - p, -(g p + (2 * L) • (p - x))⟫ ≤ ⟪q - p, -(g x + L • (q - x))⟫ at hmono
    have hid : ⟪q - p, -(g x + L • (q - x))⟫ - ⟪q - p, -(g p + (2 * L) • (p - x))⟫ =
        ⟪q - p, g p - g x⟫ + L * ⟪q - p, p - x⟫ - L * ‖q - p‖ ^ 2 := by
      rw [← inner_sub_right]
      have hvec : -(g x + L • (q - x)) - -(g p + (2 * L) • (p - x)) =
          (g p - g x) + L • (p - x) - L • (q - p) := by module
      rw [hvec, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hmono' : 0 ≤ ⟪q - p, g p - g x⟫ + L * ⟪q - p, p - x⟫ - L * ‖q - p‖ ^ 2 := by
      linarith only [hmono, hid]
    have hcs1 : ⟪q - p, g p - g x⟫ ≤ L * ‖q - p‖ * ‖x - p‖ := by
      calc ⟪q - p, g p - g x⟫ ≤ ‖q - p‖ * ‖g p - g x‖ := real_inner_le_norm _ _
        _ ≤ ‖q - p‖ * (L * ‖p - x‖) :=
            mul_le_mul_of_nonneg_left (hf.lipschitz p x) (norm_nonneg _)
        _ = L * ‖q - p‖ * ‖x - p‖ := by rw [norm_sub_rev p x]; ring
    have hcs2 : L * ⟪q - p, p - x⟫ ≤ L * ‖q - p‖ * ‖x - p‖ := by
      have := mul_le_mul_of_nonneg_left (real_inner_le_norm (q - p) (p - x)) hL.le
      rwa [norm_sub_rev p x, ← mul_assoc] at this
    have hsq : L * ‖q - p‖ ^ 2 ≤ 2 * L * ‖q - p‖ * ‖x - p‖ := by linarith only [hmono', hcs1, hcs2]
    by_cases hqp : ‖q - p‖ = 0
    · rw [hqp]; positivity
    · have hqp_pos : 0 < ‖q - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hqp)
      have hqp_mul : L * ‖q - p‖ * ‖q - p‖ ≤ L * ‖q - p‖ * (2 * ‖x - p‖) := by
        calc L * ‖q - p‖ * ‖q - p‖ = L * ‖q - p‖ ^ 2 := by rw [mul_assoc, sq]
          _ ≤ 2 * L * ‖q - p‖ * ‖x - p‖ := hsq
          _ = L * ‖q - p‖ * (2 * ‖x - p‖) := by ring
      exact le_of_mul_le_mul_left hqp_mul (mul_pos hL hqp_pos)
  have hupper : ‖x - q‖ ≤ 3 * ‖x - p‖ := by
    have htri : ‖x - q‖ ≤ ‖x - p‖ + ‖p - q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - p) (p - q)
    rw [norm_sub_rev p q] at htri
    linarith
  have hsqrt2 : (1 : ℝ) ≤ 1 + 1 / Real.sqrt 2 := by
    linarith [show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
  refine ⟨?_, ?_⟩
  · rw [hgrad_norm, hmap_norm]
    linarith [mul_le_mul_of_nonneg_left hlower hL.le]
  · rw [hgrad_norm, hmap_norm]
    have hsharp : L * ‖x - q‖ ≤ (3 / 2 : ℝ) * (2 * L * ‖x - p‖) := by
      linarith [mul_le_mul_of_nonneg_left hupper hL.le]
    have hnn : 0 ≤ 2 * L * ‖x - p‖ := by positivity
    calc L * ‖x - q‖ ≤ (3 / 2 : ℝ) * (2 * L * ‖x - p‖) := hsharp
      _ = (3 / 2 : ℝ) * 1 * (2 * L * ‖x - p‖) := by ring
      _ ≤ (3 / 2 : ℝ) * (1 + 1 / Real.sqrt 2) * (2 * L * ‖x - p‖) := by gcongr

end EnvGradientMapping

end

end Papers.arxiv_2301_04935

end
