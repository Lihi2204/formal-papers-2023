module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.HillCodimInertia
public import Papers.arxiv_2310_03467.HillSpectrum
public import Papers.arxiv_2310_03467.JacobiSturmPicone
public import Papers.arxiv_2310_03467.OddCutoffH1
public import Papers.arxiv_2310_03467.PeriodMonotonicity
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding
public import Papers.arxiv_2310_03467.WaveODE

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Analysis of Odd Periodic Standing Waves (arXiv:2310.03467, Proposition 3.2)

This module proves Proposition 3.2 (`proposition_3_2_spectral_odd`) for odd $C^2$ $L$-periodic
waves strictly positive on $(0, L/2)$, including the rigorous Sturm–Picone and piecewise-$C^1$
cut-off proof of $\ker(\mathcal{L}_{1,\mathrm{odd}}) = \{0\}$ (`ker_hillOp1_odd_eq_zero`,
establishing $\lambda_1^{(1)} > 0$ and repairing the erroneous $\lambda_1^{(1)} = 0$ claim in
Section 3.2 of arXiv:2310.03467).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open PeriodicSobolev (toL2 toLower val_add val_smul val_toLower val_zero toL2_apply toL2_toLower)
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

private theorem odd_wave_symm_quarter {L α ω : ℝ} (hL : 0 < L) (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ_sol : IsPeriodicWaveSol L α ω φ) (hφ_odd : ∀ x, φ (-x) = -φ x)
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) (L / 2), 0 < φ x) : ∀ x : ℝ, φ (L / 2 - x) = φ x := by
  obtain ⟨hφ_c2, hφ_per, hφ_ode⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  have hφ0 : φ 0 = 0 := by have := hφ_odd 0; rw [neg_zero] at this; linarith
  have hφL2 : φ (L / 2) = 0 := by
    have h1 := hφ_per (-(L / 2)); rw [show -(L / 2) + L = L / 2 by ring, hφ_odd] at h1; linarith
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (half_pos hL).le)
    hφ_c2.continuous.continuousOn
  have hφx₀ : 0 < φ x₀ :=
    (hφ_pos (L / 4) ⟨by linarith, by linarith⟩).trans_le (hmax ⟨by linarith, by linarith⟩)
  have hx₀_oo : x₀ ∈ Ioo (0 : ℝ) (L / 2) :=
    ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by rw [← h, hφ0] at hφx₀; linarith,
     lt_of_le_of_ne hx₀.2 fun h ↦ by rw [h, hφL2] at hφx₀; linarith⟩
  have hrefl := wave_ode_reflect_of_deriv_zero (ω := ω) (c₂ := 1) hL hα hφ_c2 hφ_per
    (fun x ↦ by simpa using sub_eq_zero.1 (hφ_ode x))
    (hmax.isLocalMax (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2)).deriv_eq_zero
  have h2x₀ : 2 * x₀ = L / 2 := by
    rcases lt_trichotomy (2 * x₀) (L / 2) with hlt | heq | hgt
    · have := hφ_pos (2 * x₀) ⟨by linarith [hx₀_oo.1], hlt⟩
      have h0 := hrefl 0; simp [hφ0] at h0; linarith
    · exact heq
    · have := hφ_pos (2 * x₀ - L / 2) ⟨by linarith, by linarith [hx₀_oo.2]⟩
      have h0 := hrefl (L / 2); rw [hφL2] at h0; linarith
  intro x; rw [← h2x₀]; exact hrefl x

private theorem hillOp1_odd_neg_inertia {L α ω : ℝ} [hL : Fact (0 < L)] (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ_sol : IsPeriodicWaveSol L α ω φ) (hφ_odd : ∀ x, φ (-x) = -φ x)
    (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) (L / 2), 0 < φ x)
    (hcodim : ∀ v : H1Per L, IsOddL2 v.val →
      (∫ x in (0 : ℝ)..L, |φ x| ^ α * φ x * eval1D v x) = 0 →
      0 ≤ hillForm1 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 v v)
    (bo : HilbertBasis ℕ ℝ (oddL2Submodule L)) (ev_o : ℕ → ℝ) (eo : ℕ → H2Per L)
    (hmono_o : Monotone ev_o) (hbo : ∀ n, toL2 (eo n) = (bo n : L2Per L))
    (heo : ∀ n, hillOpGen (continuous_potential1 (ω := ω) hα
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous)
      (periodic_potential1 (α := α) (ω := ω) ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1)
      (eo n) = ev_o n • toL2 (eo n)) : ev_o 0 < 0 ∧ ∀ n ≥ 1, 0 ≤ ev_o n := by
  obtain ⟨hφ_c2, hφ_per, _⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  have hq1_c := continuous_potential1 (ω := ω) hα hφ_c2.continuous
  have hq1_p := periodic_potential1 (α := α) (ω := ω) hφ_per
  have hq1_ev (x : ℝ) : potential1 α ω φ (-x) = potential1 α ω φ x := by
    simp only [potential1_apply, hφ_odd x, abs_neg]
  let φH2 := ofContDiffPeriodicH2 φ hφ_c2 hφ_per
  have hφ_o2 : IsOddL2 φH2.val := isOddL2_ofContDiffPeriodicH2 hφ_c2 hφ_per hφ_odd
  have hφ_m : toL2 φH2 ∈ oddL2Submodule L := (mem_oddL2Submodule_iff _).2 (by rwa [toL2_apply])
  have hLφ_o : hillOpGen hq1_c hq1_p φH2 ∈ oddL2Submodule L := by
    rw [hillOpGen_apply]
    exact Submodule.add_mem _ (by
      rw [mem_oddL2Submodule_iff, isOddL2_def]; intro k; rw [torusCosCoeff_neg_periodic hL.out,
        toL2_apply, torusCosCoeff_periodicLaplacianL, (isOddL2_def φH2.val).1 hφ_o2 k]; ring)
      (mulPotentialCLM_maps_odd hq1_c hq1_p hq1_ev hφ_m)
  have hq4 : L / 4 ∈ Ioo (0 : ℝ) (L / 2) := ⟨by linarith [hL.out], by linarith [hL.out]⟩
  have heo' (n : ℕ) : -toL2 (periodicLaplacianL 1 L 0 (eo n)) +
      mulPotentialCLM L (potential1 α ω φ) hq1_c hq1_p (toL2 (eo n)) = ev_o n • toL2 (eo n) := by
    rw [← hillOpGen_apply]; exact heo n
  rw [hillOpGen_apply] at hLφ_o
  exact hill_neg_inertia_eq_one_of_codim_one hq1_c hq1_p (oddL2Submodule L).subtypeₗᵢ
    bo ev_o eo hmono_o hbo heo' ⟨φH2, ⟨_, hφ_m⟩, ⟨_, hLφ_o⟩, rfl, rfl, (by
      have h := inner_hillOp1_waveSol_neg hα hφ_sol ⟨L / 4, ⟨hq4.1.le, by linarith [hL.out]⟩,
        (hφ_pos _ hq4).ne'⟩
      rwa [hillOp1_apply] at h)⟩
    ((weightFunctional1 hα hφ_c2.continuous).comp (toLower (by omega : 1 ≤ 2)).toLinearMap)
    fun v ⟨vH, hvH⟩ hℓ ↦ by
      rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, weightFunctional1_apply] at hℓ
      rw [← hillOp1_apply (hα := hα) (hφ_cont := hφ_c2.continuous) (hφ_per := hφ_per),
        ← hillForm1_toLower_eq_inner hα φ hφ_c2.continuous hφ_per]
      exact hcodim _ (by
        rw [val_toLower, ← toL2_apply, hvH]; exact (mem_oddL2Submodule_iff _).1 vH.2) hℓ

/-- **Rigorous kernel triviality on the odd sector (`ker(L_{1,odd}) = {0}`).**
For an odd $C^2$ $L$-periodic wave solution `φ` strictly positive on $(0, L/2)$ satisfying the
codimension-1 second-variation bound on odd $H^1$ functions, `hillOp1` has trivial odd kernel.
This repairs the erroneous assertion $\lambda_1^{(1)} = 0$ in Section 3.2 of arXiv:2310.03467. -/
theorem ker_hillOp1_odd_eq_zero {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) {φ : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ)
    (hφ_odd : ∀ x : ℝ, φ (-x) = -φ x) (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) (L / 2), 0 < φ x)
    (hcodim : ∀ v : H1Per L, IsOddL2 v.val →
      (∫ x in (0 : ℝ)..L, |φ x| ^ α * φ x * eval1D v x) = 0 →
      0 ≤ hillForm1 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 v v)
    (u : H2Per L) (hu_odd : IsOddL2 u.val)
    (hker : hillOp1 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
      ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 u = 0) : u = 0 := by
  obtain ⟨hφ_c2, hφ_per, hφ_ode⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  obtain ⟨hφ'_c2, hφ'_ode⟩ := contDiff_two_deriv_of_waveSol hα hφ_sol
  have hq1_c := continuous_potential1 (ω := ω) hα hφ_c2.continuous
  have hq1_p := periodic_potential1 (α := α) (ω := ω) hφ_per
  have hq1_ev (x : ℝ) : potential1 α ω φ (-x) = potential1 α ω φ x := by
    simp only [potential1_apply, hφ_odd x, abs_neg]
  have hφ_sym := odd_wave_symm_quarter hL.out hα hφ_sol hφ_odd hφ_pos
  have hq1_sym (x : ℝ) : potential1 α ω φ (L / 2 - x) = potential1 α ω φ x := by
    simp only [potential1_apply, hφ_sym x]
  have hq4 : L / 4 ∈ Ioo (0 : ℝ) (L / 2) := ⟨by linarith [hL.out], by linarith [hL.out]⟩
  have hφ'_q : deriv φ (L / 4) = 0 := deriv_eq_zero_of_symm hφ_c2 fun x ↦ by
    rw [show 2 * (L / 4) - x = L / 2 - x by ring]; exact hφ_sym x
  have hφ0 : φ 0 = 0 := by have := hφ_odd 0; rw [neg_zero] at this; linarith
  have hφ'_0 : deriv φ 0 ≠ 0 := ODE.quasiDeriv_ne_zero_of_eq_zero
    (continuousOn_const (c := (1 : ℝ)))
    ((continuous_const (y := (0 : ℝ))).sub
      (continuous_potential2 (ω := ω) hα hφ_c2.continuous)).continuousOn
    (isSturmLiouvilleSolOn_of_ode (μ := 0) (q := potential2 α ω φ) hφ_c2 fun x ↦ by
      rw [potential2_apply]; linarith [hφ_ode x])
    ⟨L / 4, ⟨hq4.1.le, hq4.2.le⟩, (hφ_pos _ hq4).ne'⟩ (left_mem_Icc.2 (half_pos hL.out).le) hφ0
  have hφ''_q : deriv (deriv φ) (L / 4) ≠ 0 := fun h0 ↦ hφ'_0
    (secondOrder_ode_unique_zero_periodic_q hL.out hq1_c hq1_p hφ'_c2 hφ'_ode hφ'_q h0 0)
  rw [hillOp1_apply, ← hillOpGen_apply] at hker
  obtain ⟨hu_c2, hu_ode⟩ := hillOpGen_eigen_c2 hq1_c hq1_p 0 u (by rw [zero_smul]; exact hker)
  let U := eval1D (toLower (by omega : 1 ≤ 2) u); have hU_c2 : ContDiff ℝ 2 U := hu_c2
  have hu_o1 : IsOddL2 (toLower (by omega : 1 ≤ 2) u).val := by rwa [val_toLower]
  have hU_per : Function.Periodic U L := eval1D_periodic hL.out.ne' _
  have hU_0 : U 0 = 0 := eval1D_odd_zero hu_o1
  have hU_L2 : U (L / 2) = 0 := eval1D_odd_half_period hu_o1
  have hU_ode (x : ℝ) : -(deriv (deriv U) x) + potential1 α ω φ x * U x = 0 := by
    simpa [U] using hu_ode x
  -- Step 1: Symmetry of `U` around `L / 4`.
  obtain ⟨huo_c2, _, huo_ode⟩ := reflected_comb_ode hU_c2 hU_per hq1_sym
    (fun x ↦ by rw [zero_mul]; exact hU_ode x) (-1)
  have huo_eq := secondOrder_ode_sub_smul_eq_zero (x₀ := L / 4) hL.out hq1_c hq1_p huo_c2 hφ'_c2
    (fun t ↦ by simpa using huo_ode t) hφ'_ode (by rw [show L / 2 - L / 4 = L / 4 by ring]; ring)
    hφ'_q hφ''_q
  have hc₀ : deriv (fun x ↦ (U x + (-1) * U (L / 2 - x)) / 2) (L / 4) /
      deriv (deriv φ) (L / 4) = 0 := (mul_eq_zero.1 (by
    have h0 := huo_eq 0; rw [sub_zero, hU_0, hU_L2] at h0; linarith)).resolve_right hφ'_0
  have hU_sym (x : ℝ) : U (L / 2 - x) = U x := by
    have := huo_eq x; rw [hc₀, zero_mul] at this; linarith
  have hdU_q : deriv U (L / 4) = 0 := deriv_eq_zero_of_symm hU_c2 fun x ↦ by
    rw [show 2 * (L / 4) - x = L / 2 - x by ring]; exact hU_sym x
  -- Step 2: Sturm–Picone with the negative odd eigenfunction forces a zero in `(0, L/4)`.
  by_contra hu_ne
  have hU_q_ne : U (L / 4) ≠ 0 := fun h0 ↦ hu_ne (eq_zero_H2_of_eval1D_eq_zero
    (secondOrder_ode_unique_zero_periodic_q hL.out hq1_c hq1_p hU_c2 hU_ode h0 hdU_q))
  obtain ⟨bo, ev_o, eo, hmo, _, heo_o, hbo, heo, heo_c2⟩ :=
    exists_hill_hilbertBasis_odd L hq1_c hq1_p hq1_ev
  have heo' (n : ℕ) : hillOpGen hq1_c hq1_p (eo n) = ev_o n • toL2 (eo n) := by
    rw [hillOpGen_apply]; exact heo n
  have hev_neg :=
    (hillOp1_odd_neg_inertia hα hφ_sol hφ_odd hφ_pos hcodim bo ev_o eo hmo hbo heo').1
  have heo0_o1 : IsOddL2 (toLower (by omega : 1 ≤ 2) (eo 0)).val := by
    rw [val_toLower]; exact (mem_oddSubmodule_iff _).1 (heo_o 0)
  obtain ⟨x_z, hxz, hUxz⟩ := sturm_zero_in_half hL.out hq1_c (heo_c2 0).1 hU_c2 (heo_c2 0).2
    hU_ode hev_neg (eval1D_odd_zero heo0_o1) (eval1D_odd_half_period heo0_o1)
    (exists_mem_Icc_ne_zero_of_odd_ne_zero ((mem_oddSubmodule_iff _).1 (heo_o 0))
      (eigvec_ne_zero_of_basis (oddL2Submodule L).subtypeₗᵢ bo (hbo 0)))
  obtain ⟨x₁, hx₁, hUx₁⟩ : ∃ x₁ ∈ Ioo (0 : ℝ) (L / 4), U x₁ = 0 := by
    rcases lt_trichotomy x_z (L / 4) with hlt | heq | hgt
    · exact ⟨x_z, ⟨hxz.1, hlt⟩, hUxz⟩
    · exact (hU_q_ne (heq ▸ hUxz)).elim
    · exact ⟨L / 2 - x_z, ⟨by linarith [hxz.2], by linarith⟩, by rw [hU_sym, hUxz]⟩
  -- Step 3: Two disjoint odd cut-offs `v₁, v₂` on `[0, x₁]` and `[x₁, L/2 - x₁]`.
  let Q := hillForm1 L α ω hα φ hφ_c2.continuous hφ_per
  let x₂ : ℝ := L / 2 - x₁; have hx₁x₂ : x₁ < x₂ := by dsimp [x₂]; linarith [hx₁.2]
  have hx₂L : x₂ < L / 2 := by dsimp [x₂]; linarith [hx₁.1]
  have hUx₂ : U x₂ = 0 := by dsimp [x₂]; rw [hU_sym, hUx₁]
  obtain ⟨v₁, hv₁_o, hv₁_ev, hv₁_gr⟩ := exists_oddCutoff_H1 (L := L) (u := U)
    le_rfl hx₁.1 (by linarith [hx₁.2]) (hU_c2.of_le (by norm_num)) hU_0 hUx₁
  obtain ⟨v₂, hv₂_o, hv₂_ev, hv₂_gr⟩ := exists_oddCutoff_H1 (L := L) (u := U)
    hx₁.1.le hx₁x₂ hx₂L.le (hU_c2.of_le (by norm_num)) hUx₁ hUx₂
  obtain ⟨v₁₂, _, hv₁₂_ev, hv₁₂_gr⟩ := exists_oddCutoff_H1 (L := L) (u := U)
    le_rfl (hx₁.1.trans hx₁x₂) hx₂L.le (hU_c2.of_le (by norm_num)) hU_0 hUx₂
  have hv₁₂_eq : v₁ + v₂ = v₁₂ := sub_eq_zero.1 <| eq_zero_of_eval1D_eq_zero fun x ↦ by
    rw [eval1D_sub, eval1D_add, hv₁_ev, hv₂_ev, hv₁₂_ev,
      oddCutoffFun_add_split U hx₁.1.le hx₁x₂.le x, sub_self]
  have hQ11 : Q v₁ v₁ = 0 := hillForm1_oddCutoff_self_eq_zero (ω := ω) hα hφ_c2.continuous hφ_per
    (fun x ↦ by rw [hφ_odd, abs_neg]) le_rfl hx₁.1 (by linarith [hx₁.2]) hU_c2 hU_0 hUx₁
    (fun x _ ↦ hU_ode x) hv₁_ev hv₁_gr
  have hQ22 : Q v₂ v₂ = 0 := hillForm1_oddCutoff_self_eq_zero (ω := ω) hα hφ_c2.continuous hφ_per
    (fun x ↦ by rw [hφ_odd, abs_neg]) hx₁.1.le hx₁x₂ hx₂L.le hU_c2 hUx₁ hUx₂
    (fun x _ ↦ hU_ode x) hv₂_ev hv₂_gr
  have hQ12_sum : Q (v₁ + v₂) (v₁ + v₂) = 0 := by
    rw [hv₁₂_eq]; exact hillForm1_oddCutoff_self_eq_zero (ω := ω) hα hφ_c2.continuous hφ_per
      (fun x ↦ by rw [hφ_odd, abs_neg]) le_rfl (hx₁.1.trans hx₁x₂) hx₂L.le hU_c2 hU_0 hUx₂
      (fun x _ ↦ hU_ode x) hv₁₂_ev hv₁₂_gr
  have hQ12 : Q v₁ v₂ = 0 := by
    dsimp only [Q] at hQ11 hQ22 hQ12_sum ⊢
    rw [hillForm1_add_left, hillForm1_add_right, hillForm1_add_right, hQ11, hQ22,
      hillForm1_symm v₂ v₁] at hQ12_sum; linarith
  -- Step 4: Nonzero `w = a • v₁ + b • v₂` in the constraint hyperplane minimizes `Q`.
  let Φ : ℝ → ℝ := fun x ↦ |φ x| ^ α * φ x
  have hΦ_c1 : ContDiff ℝ 1 Φ := contDiff_one_iff_deriv.2 ⟨fun x ↦ ((hasDerivAt_abs_rpow_mul hα
      (φ x)).comp x (hφ_c2.differentiable (by norm_num) x).hasDerivAt).differentiableAt, by
    rw [show deriv Φ = fun x ↦ (α + 1) * |φ x| ^ α * deriv φ x from funext fun x ↦
      ((hasDerivAt_abs_rpow_mul hα (φ x)).comp x
        (hφ_c2.differentiable (by norm_num) x).hasDerivAt).deriv]
    exact (continuous_const.mul (hφ_c2.continuous.abs.rpow_const fun _ ↦ Or.inr hα.le)).mul
      (hφ_c2.continuous_deriv (by norm_num))⟩
  have hΦ_per : Function.Periodic Φ L := fun x ↦ by dsimp [Φ]; rw [hφ_per x]
  let ΦH1 := ofContDiffPeriodicH1 Φ hΦ_c1 hΦ_per
  have hΦ_o1 : IsOddL2 ΦH1.val := isOddL2_of_odd_contDiff hΦ_c1 hΦ_per fun x ↦ by
    dsimp [Φ]; rw [hφ_odd x, abs_neg]; ring
  let ℓ₁ : H1Per L →ₗ[ℝ] ℝ := weightFunctional1 hα hφ_c2.continuous
  have hℓ₁_in (v : H1Per L) : ℓ₁ v = ⟪toL2 ΦH1, toL2 v⟫_ℝ := by
    rw [inner_toL2_eq_intervalIntegral ΦH1 v]
    dsimp only [ℓ₁]; rw [weightFunctional1_apply]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [congrFun (eval1D_ofContDiffPeriodicH1 Φ hΦ_c1 hΦ_per) x]
  obtain ⟨a, b, hab_ne, hw_ℓ⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ₁ (a • v₁ + b • v₂) = 0 := by
    by_cases h1 : ℓ₁ v₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1]⟩
    · exact ⟨ℓ₁ v₂, -ℓ₁ v₁, Or.inr (neg_ne_zero.2 h1), by simp; ring⟩
  let w : H1Per L := a • v₁ + b • v₂
  have hw_odd : IsOddL2 w.val := isOddL2_add_smul a b hv₁_o hv₂_o
  have hw_Q0 : Q w w = 0 := by
    dsimp only [Q] at hQ11 hQ22 hQ12 ⊢
    simp only [w, hillForm1_add_left, hillForm1_add_right, hillForm1_smul_left,
      hillForm1_smul_right, hQ11, hQ22, hQ12, hillForm1_symm v₂ v₁]; ring
  have heval_w {x : ℝ} (hx0 : 0 < x) (hxL : x < L / 2) :
      eval1D w x = a * (if 0 < x ∧ x < x₁ then U x else 0) +
        b * (if x₁ < x ∧ x < x₂ then U x else 0) := by
    rw [eval1D_add, eval1D_smul, eval1D_smul, hv₁_ev, hv₂_ev,
      odd_cutoff_eval_eq le_rfl hx₁.1 (by linarith [hx₁.2]) hUx₁ hx0 hxL,
      odd_cutoff_eval_eq hx₁.1.le hx₁x₂ hx₂L.le hUx₂ hx0 hxL]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hev0 (x : ℝ) : eval1D w x = 0 := by rw [hw0, eval1D_zero]
    rcases hab_ne with ha_ne | hb_ne
    · have hU_loc : U =ᶠ[𝓝 (x₁ / 2)] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds
          (show x₁ / 2 ∈ Ioo 0 x₁ from ⟨by linarith [hx₁.1], by linarith [hx₁.1]⟩)] with x hx
        have h0 := hev0 x; rw [heval_w hx.1 (by linarith [hx.2, hx₁.2])] at h0
        simp only [hx.1, hx.2, and_self, show ¬(x₁ < x ∧ x < x₂) from fun h ↦ by
          linarith [hx.2, h.1], ↓reduceIte] at h0
        exact (mul_eq_zero.1 (by linarith : a * U x = 0)).resolve_left ha_ne
      exact hu_ne (eq_zero_H2_of_eval1D_eq_zero (secondOrder_ode_unique_zero_periodic_q
        (x₀ := x₁ / 2) hL.out hq1_c hq1_p hU_c2 hU_ode hU_loc.eq_of_nhds
        (by rw [hU_loc.deriv_eq]; simp)))
    · have h0 := hev0 (L / 4); rw [heval_w hq4.1 hq4.2] at h0
      simp only [show ¬(0 < L / 4 ∧ L / 4 < x₁) from fun h ↦ by linarith [h.2, hx₁.2],
        show x₁ < L / 4 ∧ L / 4 < x₂ from ⟨hx₁.2, by dsimp [x₂]; linarith [hx₁.2]⟩,
        and_self, ↓reduceIte] at h0
      exact hU_q_ne ((mul_eq_zero.1 (by linarith : b * U (L / 4) = 0)).resolve_left hb_ne)
  -- Step 5: Euler–Lagrange + `H2`/`C^2` bootstrap gives contradiction on `(x₂, L/2)`.
  have hEL (h : H1Per L) (hh_odd : IsOddL2 h.val) (hh_ℓ : ℓ₁ h = 0) : Q w h = 0 := by
    have hpoly (t : ℝ) : 0 ≤ 2 * t * Q w h + t ^ 2 * Q h h := by
      have hnn := hcodim (w + t • h) (by simpa using isOddL2_add_smul 1 t hw_odd hh_odd) (by
        have hlin : ℓ₁ (w + t • h) = 0 := by simp [w, hw_ℓ, hh_ℓ]
        dsimp only [ℓ₁] at hlin; rwa [weightFunctional1_apply] at hlin)
      dsimp only [Q] at hw_Q0 ⊢
      rw [hillForm1_add_left w (t • h), hillForm1_add_right w w (t • h),
        hillForm1_add_right (t • h) w (t • h), hillForm1_smul_left t h w,
        hillForm1_smul_right t w h, hillForm1_smul_left t h (t • h),
        hillForm1_smul_right t h h, hw_Q0, hillForm1_symm h w] at hnn; linarith
    by_contra hne
    set B := Q w h; set C := Q h h
    have hden : (0 : ℝ) < |C| + 1 := by linarith [abs_nonneg C]
    have h1 := hpoly (-B / (|C| + 1))
    have h3 := mul_le_mul_of_nonneg_left (show C ≤ |C| + 1 by linarith [le_abs_self C])
      (sq_nonneg (-B / (|C| + 1)))
    have h4 : 2 * (-B / (|C| + 1)) * B + (-B / (|C| + 1)) ^ 2 * (|C| + 1) =
        -(B ^ 2 / (|C| + 1)) := by field_simp [hden.ne']; ring
    linarith [div_pos (sq_pos_of_ne_zero hne) hden]
  have hℓ₁_Φ_pos : 0 < ℓ₁ ΦH1 := by
    dsimp only [ℓ₁]; rw [weightFunctional1_apply]
    rw [show (∫ x in (0 : ℝ)..L, |φ x| ^ α * φ x * eval1D ΦH1 x) =
        ∫ x in (0 : ℝ)..L, Φ x * Φ x from intervalIntegral.integral_congr
      fun x _ ↦ by rw [congrFun (eval1D_ofContDiffPeriodicH1 Φ hΦ_c1 hΦ_per) x]]
    exact intervalIntegral.integral_pos hL.out (hΦ_c1.continuous.mul hΦ_c1.continuous).continuousOn
      (fun _ _ ↦ mul_self_nonneg _) ⟨L / 4, ⟨hq4.1.le, by linarith [hL.out]⟩, mul_self_pos.2
        (mul_ne_zero (Real.rpow_pos_of_pos (abs_pos.2 (hφ_pos _ hq4).ne') α).ne'
          (hφ_pos _ hq4).ne')⟩
  let c : ℝ := Q w ΦH1 / ℓ₁ ΦH1
  let fL2 : L2Per L := c • toL2 ΦH1 - mulPotentialCLM L (potential1 α ω φ) hq1_c hq1_p (toL2 w)
  have hfL2_odd : IsOddL2 fL2 := (mem_oddL2Submodule_iff _).1 <| Submodule.sub_mem _
    (Submodule.smul_mem _ c ((mem_oddL2Submodule_iff _).2 (by rwa [toL2_apply])))
    (mulPotentialCLM_maps_odd hq1_c hq1_p hq1_ev
      ((mem_oddL2Submodule_iff _).2 (by rwa [toL2_apply])))
  have hweak (v : H1Per L) (hv : v ∈ oddSubmodule L 1) :
      periodicGradInner 1 L w v = ⟪fL2, toL2 v⟫_ℝ := by
    let t : ℝ := ℓ₁ v / ℓ₁ ΦH1
    have hvt_odd : IsOddL2 (v - t • ΦH1).val := by
      have h1 := isOddL2_add_smul 1 (-t) ((mem_oddSubmodule_iff _).1 hv) hΦ_o1
      rwa [one_smul, neg_smul, ← sub_eq_add_neg] at h1
    have h0 := hEL (v - t • ΦH1) hvt_odd
      (by simp only [map_sub, map_smul, smul_eq_mul, t]; field_simp [hℓ₁_Φ_pos.ne']; ring)
    dsimp only [Q] at h0
    rw [sub_eq_add_neg, hillForm1_add_right, ← neg_one_smul ℝ (t • ΦH1), hillForm1_smul_right,
      hillForm1_smul_right] at h0
    have hQ : Q w v = c * ℓ₁ v := by
      dsimp [Q, c, t] at h0 ⊢; field_simp [hℓ₁_Φ_pos.ne'] at h0 ⊢; linarith
    dsimp only [Q] at hQ; rw [hillForm1_apply] at hQ
    rw [inner_sub_left, inner_smul_left, conj_trivial, ← hℓ₁_in v]; linarith
  obtain ⟨w2, _, hw2_lo, hw2_lap⟩ := exists_H2_odd_of_weak_laplacian_odd hw_odd hfL2_odd hweak
  let F : ℝ → ℝ := fun x ↦ c * Φ x - potential1 α ω φ x * eval1D w x
  have hF_per : Function.Periodic F L := fun x ↦ by
    dsimp [F]; rw [hΦ_per x, hq1_p x, eval1D_periodic hL.out.ne' w x]
  obtain ⟨hw_c2, hw_ode⟩ := contDiff_two_of_H2_laplacian_eq_cont w2
    (show Continuous F from (continuous_const.mul hΦ_c1.continuous).sub
      (hq1_c.mul (continuous_eval1D w))) hF_per (by
      rw [hw2_lap]
      filter_upwards [Lp.coeFn_sub (c • toL2 ΦH1)
          (mulPotentialCLM L (potential1 α ω φ) hq1_c hq1_p (toL2 w)),
        Lp.coeFn_smul c (toL2 ΦH1), mulPotentialCLM_coeFn hq1_c hq1_p (toL2 w),
        evalTorus_ae_eq ΦH1, evalTorus_ae_eq w] with z hsub hsm hq hΦz hwz
      obtain ⟨x, rfl⟩ := exists_toTorus1_eq hL.out.ne' z
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toL2_apply] at hsub hsm hq
      dsimp only [fL2]; simp only [toL2_apply]
      rw [hsub, hsm, hq, hΦz, hwz, ← eval1D_eq_evalTorus, ← eval1D_eq_evalTorus,
        congrFun (eval1D_ofContDiffPeriodicH1 Φ hΦ_c1 hΦ_per) x,
        liftPeriodicToTorus_toTorus1 hL.out.ne' _ hq1_p x,
        liftPeriodicToTorus_toTorus1 hL.out.ne' _ hF_per x])
  rw [hw2_lo] at hw_c2 hw_ode
  let m : ℝ := (x₂ + L / 2) / 2
  have hm_oo : m ∈ Ioo x₂ (L / 2) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hw_loc (x : ℝ) (hx : x ∈ Ioo x₂ (L / 2)) : eval1D w =ᶠ[𝓝 x] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [heval_w (by linarith [hy.1, hx₁.1, hx₁x₂]) hy.2]
    simp [show ¬(0 < y ∧ y < x₁) from fun h ↦ by linarith [hy.1, hx₁x₂, h.2],
      show ¬(x₁ < y ∧ y < x₂) from fun h ↦ by linarith [hy.1, h.2]]
  have hwm : eval1D w m = 0 := (hw_loc m hm_oo).eq_of_nhds
  have hdwm : deriv (eval1D w) m = 0 := by rw [(hw_loc m hm_oo).deriv_eq]; simp
  have hddwm : deriv (deriv (eval1D w)) m = 0 := by
    have hd : deriv (eval1D w) =ᶠ[𝓝 m] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hm_oo] with x hx; rw [(hw_loc x hx).deriv_eq]; simp
    rw [hd.deriv_eq]; simp
  have hφm : 0 < φ m := hφ_pos m ⟨by linarith [hm_oo.1, hx₁.1, hx₁x₂], hm_oo.2⟩
  have hc0 : c = 0 := (mul_eq_zero.1 (by
    have h := hw_ode m; change -(deriv (deriv (eval1D w)) m) = c * Φ m - potential1 α ω φ m *
      eval1D w m at h; rw [hwm, hddwm] at h; linarith)).resolve_right
    (mul_ne_zero (Real.rpow_pos_of_pos (abs_pos.2 hφm.ne') α).ne' hφm.ne')
  exact hw_ne (eq_zero_of_eval1D_eq_zero (secondOrder_ode_unique_zero_periodic_q (x₀ := m) hL.out
    hq1_c hq1_p hw_c2 (fun x ↦ by
      have h := hw_ode x; change -(deriv (deriv (eval1D w)) x) = c * Φ x - potential1 α ω φ x *
        eval1D w x at h; rw [hc0, zero_mul, zero_sub] at h; linarith) hwm hdwm))

/-- **Proposition 3.2 (odd periodic waves, with corrected positive second eigenvalue
$\lambda_1^{(1)} > 0$).**
Let `φ` be an odd $C^2$ $L$-periodic wave solution of $-\varphi'' + \omega \varphi -
|\varphi|^\alpha \varphi = 0$ strictly positive on $(0, L/2)$ satisfying the codimension-1
second-variation bound on odd $H^1$ functions. Then on the odd sector:
- `hillOp1` has one simple negative eigenvalue and strictly positive remaining spectrum
  ($\lambda_1^{(1)} > 0$, trivial odd kernel),
- `hillOp2` is nonnegative with simple zero eigenvalue spanned by `φ` and positive remaining
  spectrum,
- `diagOpL` has one simple negative eigenvalue, a simple zero eigenvalue spanned by `(0, φ)`,
  and positive discrete remaining spectrum tending to $+\infty$. -/
theorem proposition_3_2_spectral_odd {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) {φ : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ)
    (hφ_odd : ∀ x : ℝ, φ (-x) = -φ x) (hφ_pos : ∀ x ∈ Ioo (0 : ℝ) (L / 2), 0 < φ x)
    (hcodim : ∀ v : H1Per L, IsOddL2 v.val →
      (∫ x in (0 : ℝ)..L, |φ x| ^ α * φ x * eval1D v x) = 0 →
      0 ≤ hillForm1 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 v v) :
    ∃ (basis₁ : HilbertBasis ℕ ℝ (oddL2Submodule L)) (eigval₁ : ℕ → ℝ) (eigvec₁ : ℕ → H2Per L)
      (basis₂ : HilbertBasis ℕ ℝ (oddL2Submodule L)) (eigval₂ : ℕ → ℝ) (eigvec₂ : ℕ → H2Per L),
      let hφ_c2 := ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1
      let hφ_per := ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1
      let φH2 := ofContDiffPeriodicH2 φ hφ_c2 hφ_per
      Monotone eigval₁ ∧ Tendsto eigval₁ atTop atTop ∧
      (∀ n, eigvec₁ n ∈ oddSubmodule L 2) ∧ (∀ n, toL2 (eigvec₁ n) = (basis₁ n : L2Per L)) ∧
      (∀ n, hillOp1 L α ω hα φ hφ_c2.continuous hφ_per (eigvec₁ n) =
        eigval₁ n • toL2 (eigvec₁ n)) ∧
      eigval₁ 0 < 0 ∧ (∀ n ≥ 1, 0 < eigval₁ n) ∧
      (∀ u : H2Per L, IsOddL2 u.val → hillOp1 L α ω hα φ hφ_c2.continuous hφ_per u = 0 → u = 0) ∧
      Monotone eigval₂ ∧ Tendsto eigval₂ atTop atTop ∧
      (∀ n, eigvec₂ n ∈ oddSubmodule L 2) ∧ (∀ n, toL2 (eigvec₂ n) = (basis₂ n : L2Per L)) ∧
      (∀ n, hillOp2 L α ω hα φ hφ_c2.continuous hφ_per (eigvec₂ n) =
        eigval₂ n • toL2 (eigvec₂ n)) ∧
      eigval₂ 0 = 0 ∧ (∀ n ≥ 1, 0 < eigval₂ n) ∧
      (∀ u : H2Per L, IsOddL2 u.val →
        (hillOp2 L α ω hα φ hφ_c2.continuous hφ_per u = 0 ↔ ∃ c : ℝ, u = c • φH2)) ∧
      φH2 ≠ 0 ∧
      diagOpL L α ω hα φ hφ_c2.continuous hφ_per (WithLp.toLp 2 (eigvec₁ 0, 0)) =
        eigval₁ 0 • prodH2ToL2 L (WithLp.toLp 2 (eigvec₁ 0, 0)) ∧
      (∀ uv : ProdH2Per L, IsOddL2 (WithLp.fst uv).val → IsOddL2 (WithLp.snd uv).val →
        (diagOpL L α ω hα φ hφ_c2.continuous hφ_per uv = 0 ↔
          ∃ c : ℝ, uv = c • WithLp.toLp 2 ((0 : H2Per L), φH2))) := by
  obtain ⟨hφ_c2, hφ_per, _⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  have hq1_c := continuous_potential1 (ω := ω) hα hφ_c2.continuous
  have hq1_p := periodic_potential1 (α := α) (ω := ω) hφ_per
  have hq2_c := continuous_potential2 (ω := ω) hα hφ_c2.continuous
  have hq2_p := periodic_potential2 (α := α) (ω := ω) hφ_per
  have hq1_ev (x : ℝ) : potential1 α ω φ (-x) = potential1 α ω φ x := by
    simp only [potential1_apply, hφ_odd x, abs_neg]
  have hq2_ev (x : ℝ) : potential2 α ω φ (-x) = potential2 α ω φ x := by
    simp only [potential2_apply, hφ_odd x, abs_neg]
  let φH2 := ofContDiffPeriodicH2 φ hφ_c2 hφ_per
  have hφ_o2 : IsOddL2 φH2.val := isOddL2_ofContDiffPeriodicH2 hφ_c2 hφ_per hφ_odd
  have hφ_ne : φH2 ≠ 0 := ofContDiffPeriodicH2_ne_zero_of_ne hφ_c2 hφ_per
    (hφ_pos (L / 4) ⟨by linarith [hL.out], by linarith [hL.out]⟩).ne'
  obtain ⟨b₁, ev₁, e₁, hm₁, ht₁, ho₁, hb₁, he₁, _⟩ :=
    exists_hill_hilbertBasis_odd L hq1_c hq1_p hq1_ev
  obtain ⟨b₂, ev₂, e₂, hm₂, ht₂, ho₂, hb₂, he₂, _⟩ :=
    exists_hill_hilbertBasis_odd L hq2_c hq2_p hq2_ev
  have he₁' (n : ℕ) : hillOpGen hq1_c hq1_p (e₁ n) = ev₁ n • toL2 (e₁ n) := by
    rw [hillOpGen_apply]; exact he₁ n
  have he₂' (n : ℕ) : hillOpGen hq2_c hq2_p (e₂ n) = ev₂ n • toL2 (e₂ n) := by
    rw [hillOpGen_apply]; exact he₂ n
  have hker1 := ker_hillOp1_odd_eq_zero hα hφ_sol hφ_odd hφ_pos hcodim
  obtain ⟨hL2_nn, hL2_ker⟩ := hillOp2_odd_nonneg_and_ker_of_pos_half hα hφ_sol hφ_odd hφ_pos
  obtain ⟨hev1_0, hev1_1⟩ := hillOp1_odd_neg_inertia hα hφ_sol hφ_odd hφ_pos hcodim b₁ ev₁ e₁ hm₁
    hb₁ he₁'
  have hev2_0 : ev₂ 0 = 0 := by
    have hφ_m : toL2 φH2 ∈ oddL2Submodule L :=
      (mem_oddL2Submodule_iff _).2 (by rw [toL2_apply]; exact hφ_o2)
    have hnn := hL2_nn (ev₂ 0) (e₂ 0) ((mem_oddSubmodule_iff _).1 (ho₂ 0))
      (eigvec_ne_zero_of_basis (oddL2Submodule L).subtypeₗᵢ b₂ (hb₂ 0))
      (by rw [hillOp2_apply, he₂ 0])
    obtain ⟨n, hn⟩ := exists_eigval_eq_zero_of_ker hq2_c hq2_p (oddL2Submodule L).subtypeₗᵢ b₂
      ev₂ e₂ hb₂ he₂' hφ_ne (wH := ⟨toL2 φH2, hφ_m⟩)
      rfl (by
        simpa only [hillOp2_apply, ← hillOpGen_apply] using
          (hL2_ker φH2 hφ_o2).2 ⟨1, (one_smul ℝ φH2).symm⟩)
    exact le_antisymm ((hm₂ (Nat.zero_le n)).trans hn.le) hnn
  exact ⟨b₁, ev₁, e₁, b₂, ev₂, e₂, hm₁, ht₁, ho₁, hb₁, fun n ↦ by rw [hillOp1_apply, he₁ n],
    hev1_0, fun n hn ↦ lt_of_le_of_ne (hev1_1 n hn) fun h0 ↦ eigvec_ne_zero_of_basis
      (oddL2Submodule L).subtypeₗᵢ b₁ (hb₁ n) (hker1 _ ((mem_oddSubmodule_iff _).1 (ho₁ n))
        (by rw [hillOp1_apply, he₁ n, ← h0, zero_smul])),
    hker1, hm₂, ht₂, ho₂, hb₂, fun n ↦ by rw [hillOp2_apply, he₂ n], hev2_0,
    eigval_pos_of_simple_ker hq2_c hq2_p (oddL2Submodule L).subtypeₗᵢ b₂ ev₂ e₂ hm₂ hb₂ he₂'
      hev2_0 (fun n hn ↦ (hL2_ker _ ((mem_oddSubmodule_iff _).1 (ho₂ n))).1
        (by rwa [hillOp2_apply, ← hillOpGen_apply])),
    hL2_ker, hφ_ne, diagOpL_fst_eig hα hφ_c2.continuous hφ_per (by rw [hillOp1_apply, he₁ 0]),
    fun uv hfst hsnd ↦ diagOpL_ker_of_trivial_fst (P := fun u : H2Per L ↦ IsOddL2 u.val) hα
      hφ_c2.continuous hφ_per (fun c ↦ by simpa using isOddL2_add_smul c 0 hφ_o2 hφ_o2)
      hker1 hL2_ker hfst hsnd⟩

end Papers.arxiv_2310_03467
