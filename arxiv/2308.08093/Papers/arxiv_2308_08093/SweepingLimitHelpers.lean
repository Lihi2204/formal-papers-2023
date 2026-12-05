module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Emilio Vilches,
   "Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes",
   arXiv:2308.08093, https://arxiv.org/abs/2308.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08093.AlgorithmInclusion
public import Papers.arxiv_2308_08093.ConvergenceTools
public import PaperLib.Analysis.ODE.SweepingProcess.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Shared Convergence, AC, Weak-Topology, and Uniqueness Helpers

This module provides shared technical lemmas used across the prox-regular, subsmooth, and fixed-set
convergence proofs of Sections 4–6 of Juan Guillermo Garrido and Emilio Vilches,
*"Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes"*
(`arXiv:2308.08093`), using only standard Lean axioms:

- `isEquiUniformlySubsmooth_of_isUniformlyProxRegular`: every uniformly `ρ`-prox-regular family
  of sets is equi-uniformly subsmooth.
- `ae_norm_le_of_monotone_hypH2`: pointwise a.e. norm bound on `F(t, x)` from the monotonicity
  condition and `(ℋ_2^F)`.
- `isAbsolutelyContinuousOn_norm_sq_sub`, `integrableOn_norm_deriv_of_ac`: Hilbert AC utilities.
- `mem_of_tendsto_toWeakSpace_of_closed_convex`, `tendsto_toWeakSpace_of_tendsto`,
  `isClosed_add_of_bounded_convex`, `ereal_limsup_add_le`: weak-closure and `EReal` limsup helpers.
- `tendsto_stepSize_zero`, `tendsto_sqrt_eps_and_ratio`, `toReal_inv_ofReal`: tolerance and step
  size limit helpers.
- `thm2_prox_unique`: uniqueness of solutions to the perturbed sweeping process in the uniformly
  prox-regular case.
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace Pointwise
open Filter Metric Set Topology MeasureTheory PaperLib

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Equi-uniform subsmoothness of uniformly prox-regular families -/

/-- Every family of uniformly `ρ`-prox-regular subsets (`ρ > 0`) of a Hilbert space is
equi-uniformly subsmooth. -/
theorem isEquiUniformlySubsmooth_of_isUniformlyProxRegular [CompleteSpace H] {ι : Type*}
    {S : ι → Set H} {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hS : ∀ i : ι, Optimization.IsUniformlyProxRegular (S i) ρ) :
    IsEquiUniformlySubsmooth S := by
  rw [isEquiUniformlySubsmooth_iff]
  refine ⟨fun i ↦ (hS i).isClosed, fun ε hε ↦ ?_⟩
  let r : ℝ := (ρ⁻¹).toReal
  have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
  let δ : ℝ := if r = 0 then 1 else ε / r
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hr0
    · exact zero_lt_one
    · exact div_pos hε (lt_of_le_of_ne hr_nn (Ne.symm hr0))
  refine ⟨δ, hδ_pos, fun i x₁ hx₁ x₂ hx₂ hdist ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  have hnc₁ : ξ₁ ∈ Optimization.proximalNormalCone (S i) x₁ ∩ Metric.closedBall 0 1 := by
    rwa [← clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular (hS i) hρ hx₁]
  have hnc₂ : ξ₂ ∈ Optimization.proximalNormalCone (S i) x₂ ∩ Metric.closedBall 0 1 := by
    rwa [← clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular (hS i) hρ hx₂]
  have hhypo := (hS i).hypomonotone x₂ hx₂ ξ₂ hnc₂ x₁ hx₁ ξ₁ hnc₁
  have hnorm_eq : ‖x₂ - x₁‖ = ‖x₁ - x₂‖ := norm_sub_rev x₂ x₁
  have hr_mul_le : r * ‖x₂ - x₁‖ ≤ ε := by
    by_cases hr0 : r = 0
    · simp [hr0, hε.le]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      have hle : ‖x₂ - x₁‖ ≤ ε / r := by
        rw [hnorm_eq]
        simpa [δ, hr0] using hdist
      calc r * ‖x₂ - x₁‖ ≤ r * (ε / r) := mul_le_mul_of_nonneg_left hle hr_pos.le
        _ = ε := mul_div_cancel₀ ε hr0
  have hsq_le : r * ‖x₂ - x₁‖ ^ 2 ≤ ε * ‖x₂ - x₁‖ := by
    calc r * ‖x₂ - x₁‖ ^ 2 = (r * ‖x₂ - x₁‖) * ‖x₂ - x₁‖ := by ring
      _ ≤ ε * ‖x₂ - x₁‖ := mul_le_mul_of_nonneg_right hr_mul_le (norm_nonneg _)
  change -(r * ‖x₂ - x₁‖ ^ 2) ≤ ⟪ξ₂ - ξ₁, x₂ - x₁⟫_ℝ at hhypo
  linarith

/-! ### Pointwise norm bound from monotonicity and `(ℋ_2^F)` -/

/-- Under `(ℋ_2^F)` and the one-sided monotonicity condition with nonnegative `k`, every vector
`y ∈ F(t, x)` satisfies `‖y‖ ≤ k(t) + h(x) + L_h` for a.e. `t ∈ [0, T]` and all `x ∈ H`. -/
theorem ae_norm_le_of_monotone_hypH2 {T L_h : ℝ} {F : ℝ → H → Set H} {h : H → ℝ} {k : ℝ → ℝ}
    (hF : IsValidPerturbation T F) (hH2 : HypH2 T F h L_h)
    (hk_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ k t)
    (hmono : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x x' : H, ∀ y ∈ F t x, ∀ y' ∈ F t x',
      ⟪y - y', x - x'⟫_ℝ ≤ k t * ‖x - x'‖ ^ 2) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ∀ x : H, ∀ y ∈ F t x, ‖y‖ ≤ k t + h x + L_h := by
  obtain ⟨hLh_nn, hh_nn, hh_lip, hH2_ae⟩ := hypH2_iff.mp hH2
  filter_upwards [hH2_ae, ae_restrict_mem measurableSet_Icc] with t ht_dist ht_Icc
  intro x y hy
  by_cases hy0 : y = 0
  · subst hy0
    rw [norm_zero]
    linarith [hk_nn t ht_Icc, hh_nn x, hLh_nn]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : H := ‖y‖⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    have hyu : ⟪y, u⟫_ℝ = ‖y‖ := by
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hy_pos.ne']
    let x' : H := x - u
    have hxx' : x - x' = u := by dsimp only [x']; abel
    have hx'x_norm : ‖x' - x‖ = 1 := by
      rw [norm_sub_rev, hxx', hu_norm]
    have hne' : (F t x').Nonempty := (isValidPerturbation_iff.mp hF t ht_Icc x').1
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨y', hy'F, hy'dist⟩ := (Metric.infDist_lt_iff hne').mp
      (show Metric.infDist 0 (F t x') < Metric.infDist 0 (F t x') + δ by linarith)
    rw [dist_zero_left] at hy'dist
    have hh_x' : h x' ≤ h x + L_h := by
      have h1 := (le_abs_self (h x' - h x)).trans (hh_lip x' x)
      rw [hx'x_norm, mul_one] at h1
      linarith
    have hy'_bound : ‖y'‖ < h x + L_h + δ := by
      linarith [ht_dist x', hh_x']
    have hinner_le : ⟪y - y', u⟫_ℝ ≤ k t := by
      have hm := hmono t ht_Icc x x' y hy y' hy'F
      rw [hxx', hu_norm, one_pow, mul_one] at hm
      exact hm
    have hy'u : ⟪y', u⟫_ℝ ≤ ‖y'‖ := by
      calc ⟪y', u⟫_ℝ ≤ ‖y'‖ * ‖u‖ := real_inner_le_norm y' u
        _ = ‖y'‖ := by rw [hu_norm, mul_one]
    rw [inner_sub_left, hyu] at hinner_le
    linarith

/-! ### AC, weak-topology, and limit helpers -/

/-- Absolute continuity and a.e. derivative of `t ↦ ‖u t - v t‖ ^ 2` for Hilbert-space AC curves. -/
theorem isAbsolutelyContinuousOn_norm_sq_sub [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T)
    {u v : ℝ → H} (hu : ODE.IsAbsolutelyContinuousOn u 0 T)
    (hv : ODE.IsAbsolutelyContinuousOn v 0 T) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ ‖u t - v t‖ ^ 2) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        HasDerivAt (fun s ↦ ‖u s - v s‖ ^ 2) (2 * ⟪deriv u t - deriv v t, u t - v t⟫_ℝ) t := by
  have hnorm_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ ‖u t - v t‖) 0 T :=
    ODE.isAbsolutelyContinuousOn_norm_sub_hilbert hT hu hv
  have hnorm_aci : AbsolutelyContinuousOnInterval (fun t ↦ ‖u t - v t‖) 0 T :=
    (ODE.isAbsolutelyContinuousOn_iff_absolutelyContinuousOnInterval_hilbert hT).mp hnorm_ac
  have hsq_aci : AbsolutelyContinuousOnInterval (fun t ↦ ‖u t - v t‖ ^ 2) 0 T := by
    have heq : (fun t ↦ ‖u t - v t‖ ^ 2) = fun t ↦ ‖u t - v t‖ * ‖u t - v t‖ := by
      ext t; exact sq _
    rw [heq]
    exact hnorm_aci.mul hnorm_aci
  refine ⟨(ODE.isAbsolutelyContinuousOn_iff_absolutelyContinuousOnInterval_hilbert hT).mpr hsq_aci,
    ?_⟩
  obtain ⟨u', hu'_int, hu'_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hu
  obtain ⟨v', hv'_int, hv'_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hv
  filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hu'_int hu'_rep,
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv'_int hv'_rep] with t hut hvt
  have hsub := hut.sub hvt
  have hinner := hsub.inner ℝ hsub
  have heq_fun : (fun s ↦ ⟪(u - v) s, (u - v) s⟫_ℝ) = fun s ↦ ‖u s - v s‖ ^ 2 := by
    ext s; exact real_inner_self_eq_norm_sq (u s - v s)
  rw [heq_fun] at hinner
  refine hinner.congr_deriv ?_
  rw [hut.deriv, hvt.deriv, Pi.sub_apply, real_inner_comm (u t - v t) (u' t - v' t)]
  ring

/-- The derivative norm of a Bochner absolutely continuous curve on `[0, T]` is integrable on
`Icc 0 T`. -/
theorem integrableOn_norm_deriv_of_ac [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → H} (hu : ODE.IsAbsolutelyContinuousOn u 0 T) :
    IntegrableOn (fun t ↦ ‖deriv u t‖) (Set.Icc (0 : ℝ) T) volume := by
  obtain ⟨v, hv_int, hv_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hu
  have hv_on : IntegrableOn v (Set.Icc (0 : ℝ) T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hv_int
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), ‖deriv u t‖ = ‖v t‖ := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv_int hv_rep] with t ht
    rw [ht.deriv]
  exact hv_on.norm.congr (ae_eq_symm hae)

/-- Every closed convex subset of a Hilbert space is weakly sequentially closed. -/
theorem mem_of_tendsto_toWeakSpace_of_closed_convex {A : Set H}
    (hA_cl : IsClosed A) (hA_conv : Convex ℝ A) {a : ℕ → H} {a₀ : H}
    (ha_mem : ∀ n, a n ∈ A)
    (ha_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (a n)) atTop (𝓝 (toWeakSpace ℝ H a₀))) :
    a₀ ∈ A := by
  by_contra hnot
  obtain ⟨f, u, hfu_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hA_conv hA_cl hnot
  have hf_cont : Continuous (fun w : WeakSpace ℝ H ↦ f ((toWeakSpace ℝ H).symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip f
  have hf_lim : Tendsto (fun n ↦ f (a n)) atTop (𝓝 (f a₀)) := by
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
      hf_cont.continuousAt.tendsto.comp ha_weak
  have hle : f a₀ ≤ u :=
    le_of_tendsto hf_lim (Eventually.of_forall fun n ↦ (hfu_lt (a n) (ha_mem n)).le)
  linarith

/-- Strong convergence implies weak convergence in a normed space. -/
theorem tendsto_toWeakSpace_of_tendsto {u : ℕ → H} {u₀ : H}
    (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)) :=
  (WeakBilin.continuous_of_continuous_eval (B := (topDualPairing ℝ H).flip)
    (g := toWeakSpace ℝ H) fun f ↦ f.continuous).continuousAt.tendsto.comp hu

/-- The Minkowski sum of a bounded closed convex set and a closed convex set in a Hilbert space
is closed. -/
theorem isClosed_add_of_bounded_convex [CompleteSpace H] {A B : Set H}
    (hA_cl : IsClosed A) (hA_conv : Convex ℝ A) {R : ℝ} (hA_bd : ∀ a ∈ A, ‖a‖ ≤ R)
    (hB_cl : IsClosed B) (hB_conv : Convex ℝ B) :
    IsClosed (A + B) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu huz
  have hpair : ∀ n, ∃ p : H × H, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = u n := fun n ↦ by
    rcases Set.mem_add.mp (hu n) with ⟨a, ha, b, hb, hab⟩
    exact ⟨⟨a, b⟩, ha, hb, hab⟩
  let a : ℕ → H := fun n ↦ (hpair n).choose.1
  let b : ℕ → H := fun n ↦ (hpair n).choose.2
  have ha_mem : ∀ n, a n ∈ A := fun n ↦ (hpair n).choose_spec.1
  have hb_mem : ∀ n, b n ∈ B := fun n ↦ (hpair n).choose_spec.2.1
  have hab_eq : ∀ n, a n + b n = u n := fun n ↦ (hpair n).choose_spec.2.2
  obtain ⟨a₀, _, ψ, hψ_mono, ha_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (fun n ↦ hA_bd (a n) (ha_mem n))
  have ha₀A : a₀ ∈ A :=
    mem_of_tendsto_toWeakSpace_of_closed_convex hA_cl hA_conv (fun k ↦ ha_mem (ψ k)) ha_weak
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (u (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z)) :=
    tendsto_toWeakSpace_of_tendsto (huz.comp hψ_mono.tendsto_atTop)
  have hb_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ H (b (ψ k))) atTop (𝓝 (toWeakSpace ℝ H (z - a₀))) := by
    have hsub := hu_weak.sub ha_weak
    refine hsub.congr fun k ↦ ?_
    rw [← map_sub]
    congr 1
    exact (eq_sub_of_add_eq' (hab_eq (ψ k))).symm
  have hb₀B : z - a₀ ∈ B :=
    mem_of_tendsto_toWeakSpace_of_closed_convex hB_cl hB_conv (fun k ↦ hb_mem (ψ k)) hb_weak
  exact Set.mem_add.mpr ⟨a₀, ha₀A, z - a₀, hb₀B, add_sub_cancel a₀ z⟩

/-- Subadditivity of `Filter.limsup` for `EReal`-valued sequences bounded above by finite reals. -/
theorem ereal_limsup_add_le {f g : ℕ → EReal} {Mf Mg : ℝ}
    (hf : ∀ n, f n ≤ (Mf : EReal)) (hg : ∀ n, g n ≤ (Mg : EReal)) :
    Filter.limsup (fun n ↦ f n + g n) atTop ≤
      Filter.limsup f atTop + Filter.limsup g atTop := by
  have hLf_le : Filter.limsup f atTop ≤ (Mf : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hf)
  have hLg_le : Filter.limsup g atTop ≤ (Mg : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hg)
  cases hLf : Filter.limsup f atTop with
  | top =>
    rw [hLf] at hLf_le
    exact absurd hLf_le (not_le_of_gt (EReal.coe_lt_top Mf))
  | bot =>
    have hbot : Filter.limsup (fun n ↦ f n + g n) atTop = ⊥ := by
      rw [eq_bot_iff]
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      induction c using EReal.rec with
      | bot => exact absurd hc (lt_irrefl _)
      | top => exact le_top
      | coe r =>
        have hlt : Filter.limsup f atTop < ((r - Mg : ℝ) : EReal) := by
          rw [hLf]; exact EReal.bot_lt_coe _
        have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
        refine Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn ↦ ?_)
        calc f n + g n ≤ ((r - Mg : ℝ) : EReal) + (Mg : EReal) := add_le_add hn.le (hg n)
          _ = (r : EReal) := by rw [← EReal.coe_add, sub_add_cancel]
    rw [hbot]
    exact bot_le
  | coe a =>
    cases hLg : Filter.limsup g atTop with
    | top =>
      rw [hLg] at hLg_le
      exact absurd hLg_le (not_le_of_gt (EReal.coe_lt_top Mg))
    | bot =>
      have hbot : Filter.limsup (fun n ↦ f n + g n) atTop = ⊥ := by
        rw [eq_bot_iff]
        refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
        induction c using EReal.rec with
        | bot => exact absurd hc (lt_irrefl _)
        | top => exact le_top
        | coe r =>
          have hlt : Filter.limsup g atTop < ((r - Mf : ℝ) : EReal) := by
            rw [hLg]; exact EReal.bot_lt_coe _
          have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
          refine Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn ↦ ?_)
          calc f n + g n ≤ (Mf : EReal) + ((r - Mf : ℝ) : EReal) := add_le_add (hf n) hn.le
            _ = (r : EReal) := by rw [← EReal.coe_add, add_sub_cancel]
      rw [hbot]
      exact bot_le
    | coe b =>
      rw [← EReal.coe_add]
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      induction c using EReal.rec with
      | bot => exact absurd hc (not_lt_of_ge bot_le)
      | top => exact le_top
      | coe r =>
        have hr : a + b < r := EReal.coe_lt_coe_iff.mp hc
        set δ : ℝ := (r - (a + b)) / 2
        have hδ : 0 < δ := by positivity
        have hev1 : ∀ᶠ n in atTop, f n < ((a + δ : ℝ) : EReal) :=
          Filter.eventually_lt_of_limsup_lt
            (by rw [hLf, EReal.coe_lt_coe_iff]; linarith) (by isBoundedDefault)
        have hev2 : ∀ᶠ n in atTop, g n < ((b + δ : ℝ) : EReal) :=
          Filter.eventually_lt_of_limsup_lt
            (by rw [hLg, EReal.coe_lt_coe_iff]; linarith) (by isBoundedDefault)
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hev1, hev2] with n hn1 hn2
        calc f n + g n ≤ ((a + δ : ℝ) : EReal) + ((b + δ : ℝ) : EReal) :=
              add_le_add hn1.le hn2.le
          _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; dsimp only [δ]; ring

/-- Step size `μ_n = T / (n + 1)` converges to `0`. -/
theorem tendsto_stepSize_zero (T : ℝ) :
    Tendsto (fun n : ℕ ↦ stepSize T n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ T * (1 / ((n : ℝ) + 1))) atTop (𝓝 (T * 0)) :=
    tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero] at h1
  refine h1.congr fun n ↦ ?_
  rw [stepSize_def, Nat.cast_add, Nat.cast_one]
  ring

/-- For an admissible tolerance sequence, `√ε_n / μ_n → 0` and `√ε_n → 0`. -/
theorem tendsto_sqrt_eps_and_ratio {T : ℝ} (hT : 0 < T) {ε : ℕ → ℝ}
    (hε : IsAdmissibleTolerance T ε) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (ε n) / stepSize T n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
  obtain ⟨hε_pos, hε_lim⟩ := isAdmissibleTolerance_iff.mp hε
  have hratio : Tendsto (fun n : ℕ ↦ Real.sqrt (ε n) / stepSize T n) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hε_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.sqrt_div (hε_pos n).le, Real.sqrt_sq (stepSize_pos hT n).le]
  have hsqrt_eps : Tendsto (fun n : ℕ ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
    have hmul := hratio.mul (tendsto_stepSize_zero T)
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    exact div_mul_cancel₀ _ (stepSize_pos hT n).ne'
  exact ⟨hratio, hsqrt_eps⟩

/-- `((ENNReal.ofReal ρ)⁻¹).toReal = ρ⁻¹` for positive real `ρ`. -/
theorem toReal_inv_ofReal {ρ : ℝ} (hρ : 0 < ρ) :
    ((ENNReal.ofReal ρ)⁻¹).toReal = ρ⁻¹ := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hρ.le]

/-! ### Uniqueness in the uniformly prox-regular case -/

/-- Uniqueness of solutions for the perturbed sweeping process in the uniformly prox-regular case
under `(ℋ_2^F)` and the one-sided monotonicity condition `\eqref{monotonicity}`. -/
theorem thm2_prox_unique [CompleteSpace H] {T ρ L_h : ℝ} {C : ℝ → Set H}
    {F : ℝ → H → Set H} {h : H → ℝ} {k : ℝ → ℝ} {x₀ : H}
    (hT : 0 < T) (hρ : 0 < ρ)
    (hC_prox : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Optimization.IsUniformlyProxRegular (C t) (ENNReal.ofReal ρ))
    (hF : IsValidPerturbation T F) (hH2 : HypH2 T F h L_h)
    (hk_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ k t)
    (hk_int : IntervalIntegrable k volume 0 T)
    (hmono : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x x' : H, ∀ y ∈ F t x, ∀ y' ∈ F t x',
      ⟪y - y', x - x'⟫_ℝ ≤ k t * ‖x - x'‖ ^ 2)
    {x₁ x₂ : ℝ → H}
    (hx₁ : IsPerturbedSweepingSol T C F x₀ x₁) (hx₂ : IsPerturbedSweepingSol T C F x₀ x₂) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, x₁ t = x₂ t := by
  obtain ⟨hx₁_ac, hx₁_0, hx₁_mem, hx₁_incl⟩ := isPerturbedSweepingSol_iff.mp hx₁
  obtain ⟨hx₂_ac, hx₂_0, hx₂_mem, hx₂_incl⟩ := isPerturbedSweepingSol_iff.mp hx₂
  obtain ⟨hLh_nn, _, hh_lip, _⟩ := hypH2_iff.mp hH2
  have hx₁_cont : ContinuousOn x₁ (Set.Icc (0 : ℝ) T) := by
    simpa only [Set.uIcc_of_le hT.le] using
      ((ODE.isAbsolutelyContinuousOn_iff_absolutelyContinuousOnInterval_hilbert hT.le).mp
        hx₁_ac).continuousOn
  have hx₂_cont : ContinuousOn x₂ (Set.Icc (0 : ℝ) T) := by
    simpa only [Set.uIcc_of_le hT.le] using
      ((ODE.isAbsolutelyContinuousOn_iff_absolutelyContinuousOnInterval_hilbert hT.le).mp
        hx₂_ac).continuousOn
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn hx₁_cont).isBounded.subset_closedBall
    (0 : H)
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn hx₂_cont).isBounded.subset_closedBall
    (0 : H)
  let R : ℝ := max (max R₁ R₂) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  let M_h : ℝ := h 0 + L_h * R
  have hh_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, h (x₁ t) ≤ M_h ∧ h (x₂ t) ≤ M_h := by
    intro t ht
    have h1 : ‖x₁ t‖ ≤ R := by
      have hm := hR₁ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans ((le_max_left R₁ R₂).trans (le_max_left _ 0))
    have h2 : ‖x₂ t‖ ≤ R := by
      have hm := hR₂ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans ((le_max_right R₁ R₂).trans (le_max_left _ 0))
    refine ⟨?_, ?_⟩
    · have hl := (le_abs_self (h (x₁ t) - h 0)).trans (hh_lip (x₁ t) 0)
      rw [sub_zero] at hl
      have := mul_le_mul_of_nonneg_left h1 hLh_nn
      dsimp only [M_h]; linarith
    · have hl := (le_abs_self (h (x₂ t) - h 0)).trans (hh_lip (x₂ t) 0)
      rw [sub_zero] at hl
      have := mul_le_mul_of_nonneg_left h2 hLh_nn
      dsimp only [M_h]; linarith
  obtain ⟨hsq_ac, hsq_deriv⟩ := isAbsolutelyContinuousOn_norm_sq_sub hT.le hx₁_ac hx₂_ac
  have hk_on : IntegrableOn k (Set.Icc (0 : ℝ) T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hk_int
  have hd₁_on := integrableOn_norm_deriv_of_ac hT.le hx₁_ac
  have hd₂_on := integrableOn_norm_deriv_of_ac hT.le hx₂_ac
  let β : ℝ → ℝ := fun t ↦
    2 * k t + ρ⁻¹ * (‖deriv x₁ t‖ + ‖deriv x₂ t‖ + 2 * k t + 2 * M_h + 2 * L_h)
  have hβ_on : IntegrableOn β (Set.Icc (0 : ℝ) T) volume := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ 2 * M_h + 2 * L_h) (Set.Icc (0 : ℝ) T) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hinner : IntegrableOn
        (fun t ↦ ‖deriv x₁ t‖ + ‖deriv x₂ t‖ + 2 * k t + (2 * M_h + 2 * L_h))
        (Set.Icc (0 : ℝ) T) volume :=
      ((hd₁_on.add hd₂_on).add (hk_on.const_mul 2)).add hconst
    exact (hk_on.const_mul 2).add (IntegrableOn.congr_fun (hinner.const_mul ρ⁻¹)
      (fun t _ ↦ by ring) measurableSet_Icc)
  have hae_F := ae_norm_le_of_monotone_hypH2 hF hH2 hk_nn hmono
  have hρ_pos_enn : (0 : ℝ≥0∞) < ENNReal.ofReal ρ := ENNReal.ofReal_pos.mpr hρ
  have hgron_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      deriv (fun s ↦ ‖x₁ s - x₂ s‖ ^ 2) t ≤ 0 + β t * ‖x₁ t - x₂ t‖ ^ 2 := by
    filter_upwards [hsq_deriv, hx₁_incl, hx₂_incl, hae_F, ae_restrict_mem measurableSet_Icc]
      with t hdt hinc₁ hinc₂ hF_bd ht_Icc
    rw [hdt.deriv, zero_add]
    rcases Set.mem_add.mp hinc₁ with ⟨nv₁, hnv₁, w₁, hw₁, heq₁⟩
    rcases Set.mem_add.mp hinc₂ with ⟨nv₂, hnv₂, w₂, hw₂, heq₂⟩
    let v₁ : H := -nv₁
    let v₂ : H := -nv₂
    have hv₁_cl : v₁ ∈ VariationalAnalysis.clarkeNormalCone (C t) (x₁ t) := by
      simpa [v₁] using Set.mem_neg.mp hnv₁
    have hv₂_cl : v₂ ∈ VariationalAnalysis.clarkeNormalCone (C t) (x₂ t) := by
      simpa [v₂] using Set.mem_neg.mp hnv₂
    have hv₁_p : v₁ ∈ Optimization.proximalNormalCone (C t) (x₁ t) := by
      rwa [← clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular
        (hC_prox t ht_Icc) hρ_pos_enn (hx₁_mem t ht_Icc)]
    have hv₂_p : v₂ ∈ Optimization.proximalNormalCone (C t) (x₂ t) := by
      rwa [← clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular
        (hC_prox t ht_Icc) hρ_pos_enn (hx₂_mem t ht_Icc)]
    have hdx₁ : deriv x₁ t = -v₁ + w₁ := by rw [← heq₁]; simp [v₁]
    have hdx₂ : deriv x₂ t = -v₂ + w₂ := by rw [← heq₂]; simp [v₂]
    have hv₁_norm : ‖v₁‖ ≤ ‖deriv x₁ t‖ + k t + M_h + L_h := by
      have hrew : v₁ = w₁ - deriv x₁ t := by rw [hdx₁]; abel
      have hw₁_le : ‖w₁‖ ≤ k t + M_h + L_h := by
        linarith [hF_bd (x₁ t) w₁ hw₁, (hh_bd t ht_Icc).1]
      calc ‖v₁‖ = ‖w₁ - deriv x₁ t‖ := by rw [hrew]
        _ ≤ ‖w₁‖ + ‖deriv x₁ t‖ := norm_sub_le _ _
        _ ≤ ‖deriv x₁ t‖ + k t + M_h + L_h := by linarith
    have hv₂_norm : ‖v₂‖ ≤ ‖deriv x₂ t‖ + k t + M_h + L_h := by
      have hrew : v₂ = w₂ - deriv x₂ t := by rw [hdx₂]; abel
      have hw₂_le : ‖w₂‖ ≤ k t + M_h + L_h := by
        linarith [hF_bd (x₂ t) w₂ hw₂, (hh_bd t ht_Icc).2]
      calc ‖v₂‖ = ‖w₂ - deriv x₂ t‖ := by rw [hrew]
        _ ≤ ‖w₂‖ + ‖deriv x₂ t‖ := norm_sub_le _ _
        _ ≤ ‖deriv x₂ t‖ + k t + M_h + L_h := by linarith
    have hp₁ := (hC_prox t ht_Icc).inner_le (hx₁_mem t ht_Icc) hv₁_p (hx₂_mem t ht_Icc)
    have hp₂ := (hC_prox t ht_Icc).inner_le (hx₂_mem t ht_Icc) hv₂_p (hx₁_mem t ht_Icc)
    rw [toReal_inv_ofReal hρ, norm_sub_rev (x₂ t) (x₁ t)] at hp₁
    rw [toReal_inv_ofReal hρ] at hp₂
    have hm := hmono t ht_Icc (x₁ t) (x₂ t) w₁ hw₁ w₂ hw₂
    have hsplit : ⟪deriv x₁ t - deriv x₂ t, x₁ t - x₂ t⟫_ℝ =
        ⟪v₁, x₂ t - x₁ t⟫_ℝ + ⟪v₂, x₁ t - x₂ t⟫_ℝ + ⟪w₁ - w₂, x₁ t - x₂ t⟫_ℝ := by
      rw [hdx₁, hdx₂]
      have h1 : ⟪(-v₁ + w₁) - (-v₂ + w₂), x₁ t - x₂ t⟫_ℝ =
          ⟪-v₁, x₁ t - x₂ t⟫_ℝ + ⟪v₂, x₁ t - x₂ t⟫_ℝ + ⟪w₁ - w₂, x₁ t - x₂ t⟫_ℝ := by
        rw [← inner_add_left, ← inner_add_left]
        congr 1; abel
      rw [h1, inner_neg_left, ← inner_neg_right, neg_sub]
    rw [hsplit]
    have hρ_inv_nn : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
    have hsq_nn : 0 ≤ ‖x₁ t - x₂ t‖ ^ 2 := sq_nonneg _
    have hcoeff : ρ⁻¹ * ‖v₁‖ + ρ⁻¹ * ‖v₂‖ + 2 * k t ≤ β t := by
      dsimp only [β]
      have hsum : ‖v₁‖ + ‖v₂‖ ≤
          ‖deriv x₁ t‖ + ‖deriv x₂ t‖ + 2 * k t + 2 * M_h + 2 * L_h := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hρ_inv_nn
      linarith
    calc 2 * (⟪v₁, x₂ t - x₁ t⟫_ℝ + ⟪v₂, x₁ t - x₂ t⟫_ℝ + ⟪w₁ - w₂, x₁ t - x₂ t⟫_ℝ)
        ≤ 2 * (((ρ⁻¹ * ‖v₁‖ / 2) * ‖x₁ t - x₂ t‖ ^ 2) +
            ((ρ⁻¹ * ‖v₂‖ / 2) * ‖x₁ t - x₂ t‖ ^ 2) + k t * ‖x₁ t - x₂ t‖ ^ 2) := by linarith
      _ = (ρ⁻¹ * ‖v₁‖ + ρ⁻¹ * ‖v₂‖ + 2 * k t) * ‖x₁ t - x₂ t‖ ^ 2 := by ring
      _ ≤ β t * ‖x₁ t - x₂ t‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff hsq_nn
  have hgron := ODE.gronwall_ac_le hT.le hsq_ac
    (integrableOn_zero) hβ_on hgron_deriv
  intro t ht
  have hle := hgron t ht
  rw [hx₁_0, hx₂_0, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul, zero_add] at hle
  simp only [zero_mul, intervalIntegral.integral_zero] at hle
  have hnorm0 : ‖x₁ t - x₂ t‖ = 0 := by nlinarith [norm_nonneg (x₁ t - x₂ t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end

end Papers.arxiv_2308_08093
