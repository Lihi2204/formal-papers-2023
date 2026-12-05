module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistühler,
   "On Phase Boundaries in Relativistic Korteweg Fluids", arXiv:2308.12135 (v1),
   https://arxiv.org/abs/2308.12135. Original paper copyright (c) 2023 Heinrich Freistühler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2308_12135.TravelingWaveODE
public import Papers.arxiv_2308_12135.KortewegQuadrature

/-!
# Co-existing Barotropic Phase Boundaries in Relativistic Korteweg Fluids

Formalization of the main existence theorem for barotropic relativistic Korteweg phase boundaries
(`\label{statptsandhetorbs}`, Theorem 4.1, `lines 417–446`), its concrete polynomial Van der Waals
instantiation, and a theorem-level necessity check on the vapor-pressure reachability condition
from Section 4 of Heinrich Freistühler, *On Phase Boundaries in Relativistic Korteweg Fluids*
(`arXiv:2308.12135v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `exists_barotropicPhaseBoundaries`: for any Van der Waals equation of state `r` satisfying
  vapor-branch pressure reachability and any positive $C^2$ capillarity `κ`, there exist
  $\bar m > 0$, a continuous injective 1-parameter family of distinct liquid/vapor Rankine–Hugoniot
  end states on $[0, \bar m)$, and $C^3(\mathbb{R})$ monotone forward and backward heteroclinic
  profiles solving the 4D barotropic Euler–Korteweg equations and companion conservation law.
- `barotropicPhaseBoundaries_polyVdW`: concrete intended-domain instantiation on `polyVdW` with
  unit capillarity $\kappa \equiv 1$.
- `not_exists_staticPhaseBoundary_rBoundedVdW`: for `rBoundedVdW` and $\kappa \equiv 1$, no $C^3$
  static Korteweg phase boundary connects $(0, 2)$ to $(3, \infty)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12135

open Filter Set
open scoped Topology

/-! ### Helper lemmas for Rankine–Hugoniot end states and heteroclinic limits -/

private lemma tendsto_phaseTriple_of_tendsto_density {m νLim : ℝ} {ν : ℝ → ℝ} {l : Filter ℝ}
    (hνLim : 0 < νLim) (hlim : Tendsto ν l (𝓝 νLim)) :
    Tendsto
      (fun s ↦ (ν s, Real.sqrt (1 + (m / ν s) ^ 2), m / ν s)) l
      (𝓝 (νLim, Real.sqrt (1 + (m / νLim) ^ 2), m / νLim)) := by
  have hU1 : Tendsto (fun s ↦ m / ν s) l (𝓝 (m / νLim)) :=
    tendsto_const_nhds.div hlim hνLim.ne'
  have hU0 : Tendsto (fun s ↦ Real.sqrt (1 + (m / ν s) ^ 2)) l
      (𝓝 (Real.sqrt (1 + (m / νLim) ^ 2))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add (hU1.pow 2))
  exact hlim.prodMk_nhds (hU0.prodMk_nhds hU1)

private lemma rankineHugoniot_of_reducedRH_nonneg {r : ℝ → ℝ} [IsBarotropicFluidEOS r]
    {m c q1 ν : ℝ} (hm : 0 ≤ m) (hc : 0 < c) (hν : 0 < ν) (hred : reducedRH r m c q1 ν) :
    let U1 := m / ν
    let U0 := Real.sqrt (1 + U1 ^ 2)
    rankineHugoniotEuler r (c * m) q1 ν U0 U1 ∧ rankineHugoniotMass m ν U1 := by
  intro U1 U0
  have hpos : 0 < 1 + U1 ^ 2 := by positivity
  have hU0_pos : 0 < U0 := Real.sqrt_pos.mpr hpos
  have hunit : U0 ^ 2 - U1 ^ 2 = 1 := by
    dsimp only [U0]; rw [Real.sq_sqrt hpos.le]; ring
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · have hU1_0 : U1 = 0 := by simp [U1]
    have hU0_1 : U0 = 1 := by simp [U0, hU1_0]
    exact (rankineHugoniot_zero_iff_reducedRH hν hU0_pos hunit).mpr
      ⟨hU1_0, hU0_1, mul_zero c, c, hc, hred⟩
  · exact (rankineHugoniot_iff_reducedRH hm_pos hc hν hU0_pos hunit).mpr ⟨rfl, hred⟩

/-! ### Co-existing phase boundaries in barotropic Korteweg fluids -/

/-- Existence of a continuous 1-parameter family of co-existing right-facing and left-facing
barotropic Korteweg phase boundaries connecting liquid and vapor Rankine–Hugoniot states for small
nonnegative mass/entropy flux $m \in [0, \bar m)$. -/
theorem exists_barotropicPhaseBoundaries {r κ : ℝ → ℝ} {νA νB : ℝ}
    [IsVanDerWaalsEOS r νA νB]
    (hvapor : ∃ ν > νB, barotropicPressure r νA ≤ barotropicPressure r ν)
    (hκ_reg : ContDiffOn ℝ 2 κ (Ioi 0))
    (hκ_pos : ∀ ν ∈ Ioi (0 : ℝ), 0 < κ ν) :
    ∃ (mBar : ℝ) (νUnder U0Under U1Under νOver U0Over U1Over : ℝ → ℝ)
      (νRight U0Right U1Right νLeft U0Left U1Left : ℝ → ℝ → ℝ),
      0 < mBar ∧
      ContinuousOn (fun m ↦ (νUnder m, U0Under m, U1Under m)) (Ico 0 mBar) ∧
      ContinuousOn (fun m ↦ (νOver m, U0Over m, U1Over m)) (Ico 0 mBar) ∧
      InjOn (fun m ↦ (νUnder m, U0Under m, U1Under m)) (Ico 0 mBar) ∧
      ∀ m ∈ Ico 0 mBar,
        νUnder m ∈ Ioo 0 νA ∧ νOver m ∈ Ioi νB ∧
        (νUnder m, U0Under m, U1Under m) ≠ (νOver m, U0Over m, U1Over m) ∧
        IsFutureTimelike ![U0Under m, U1Under m, 0, 0] ∧
        IsFutureTimelike ![U0Over m, U1Over m, 0, 0] ∧
        (∃ q0 ≥ 0, ∃ q1 > 0,
          rankineHugoniotEuler r q0 q1 (νUnder m) (U0Under m) (U1Under m) ∧
          rankineHugoniotMass m (νUnder m) (U1Under m) ∧
          rankineHugoniotEuler r q0 q1 (νOver m) (U0Over m) (U1Over m) ∧
          rankineHugoniotMass m (νOver m) (U1Over m)) ∧
        ContDiff ℝ 3 (νRight m) ∧ ContDiff ℝ 3 (U0Right m) ∧ ContDiff ℝ 3 (U1Right m) ∧
        StrictMono (νRight m) ∧ (∀ s, 0 < νRight m s) ∧
        (∀ x, IsFutureTimelike (travelingWaveVel (U0Right m) (U1Right m) x)) ∧
        ContDiff ℝ 3 (νLeft m) ∧ ContDiff ℝ 3 (U0Left m) ∧ ContDiff ℝ 3 (U1Left m) ∧
        StrictAnti (νLeft m) ∧ (∀ s, 0 < νLeft m s) ∧
        (∀ x, IsFutureTimelike (travelingWaveVel (U0Left m) (U1Left m) x)) ∧
        (∀ x α, tensorDiv (kortewegStressTensor r κ (fun y ↦ νRight m (y 1))
          (travelingWaveVel (U0Right m) (U1Right m))) x α = 0) ∧
        (∀ x, vecDiv (fun y ↦ νRight m (y 1) •
          travelingWaveVel (U0Right m) (U1Right m) y) x = 0) ∧
        (∀ x α, tensorDiv (kortewegStressTensor r κ (fun y ↦ νLeft m (y 1))
          (travelingWaveVel (U0Left m) (U1Left m))) x α = 0) ∧
        (∀ x, vecDiv (fun y ↦ νLeft m (y 1) •
          travelingWaveVel (U0Left m) (U1Left m) y) x = 0) ∧
        Tendsto (fun s ↦ (νRight m s, U0Right m s, U1Right m s)) atBot
          (𝓝 (νUnder m, U0Under m, U1Under m)) ∧
        Tendsto (fun s ↦ (νRight m s, U0Right m s, U1Right m s)) atTop
          (𝓝 (νOver m, U0Over m, U1Over m)) ∧
        Tendsto (fun s ↦ (νLeft m s, U0Left m s, U1Left m s)) atBot
          (𝓝 (νOver m, U0Over m, U1Over m)) ∧
        Tendsto (fun s ↦ (νLeft m s, U0Left m s, U1Left m s)) atTop
          (𝓝 (νUnder m, U0Under m, U1Under m)) := by
  have hr_reg : ContDiffOn ℝ 2 r (Ioi 0) := IsVanDerWaalsEOS.contDiffOn_two (r := r)
  have hAB : νA < νB := IsVanDerWaalsEOS.hAB r
  obtain ⟨mBar, νMin, _, νMinus, _, νPlus, c, q1, hmBar_pos, hνMin_pos, _,
    hcontM, hcontP, _, _, _, _, hstat⟩ :=
    exists_kortewegPotential_stationaryPoints hvapor hκ_reg hκ_pos
  let νUnder : ℝ → ℝ := νMinus
  let U1Under : ℝ → ℝ := fun m ↦ m / νMinus m
  let U0Under : ℝ → ℝ := fun m ↦ Real.sqrt (1 + (U1Under m) ^ 2)
  let νOver : ℝ → ℝ := νPlus
  let U1Over : ℝ → ℝ := fun m ↦ m / νPlus m
  let U0Over : ℝ → ℝ := fun m ↦ Real.sqrt (1 + (U1Over m) ^ 2)
  have hquad_ex : ∀ m ∈ Ico 0 mBar,
      ∃ νF νB : ℝ → ℝ,
        ContDiff ℝ 3 νF ∧ ContDiff ℝ 3 νB ∧
        StrictMono νF ∧ StrictAnti νB ∧
        (∀ s, νF s ∈ Ioo (νMinus m) (νPlus m)) ∧ (∀ s, νB s ∈ Ioo (νMinus m) (νPlus m)) ∧
        (∀ s, 0 < deriv νF s) ∧ (∀ s, deriv νB s < 0) ∧
        (∀ s, deriv νF s = kortewegPhaseSpeed r κ m (c m) (q1 m) (νF s)) ∧
        (∀ s, deriv νB s = -kortewegPhaseSpeed r κ m (c m) (q1 m) (νB s)) ∧
        Tendsto νF atBot (𝓝 (νMinus m)) ∧ Tendsto νF atTop (𝓝 (νPlus m)) ∧
        Tendsto (deriv νF) atBot (𝓝 0) ∧ Tendsto (deriv νF) atTop (𝓝 0) ∧
        Tendsto νB atBot (𝓝 (νPlus m)) ∧ Tendsto νB atTop (𝓝 (νMinus m)) ∧
        Tendsto (deriv νB) atBot (𝓝 0) ∧ Tendsto (deriv νB) atTop (𝓝 0) ∧
        (∀ s, κ (νF s) * deriv (deriv νF) s =
          deriv r (νF s) - (deriv κ (νF s) / 2) * (deriv νF s) ^ 2 -
            deriv (kortewegRelTerm m (c m)) (νF s)) ∧
        (∀ s, κ (νB s) * deriv (deriv νB) s =
          deriv r (νB s) - (deriv κ (νB s) / 2) * (deriv νB s) ^ 2 -
            deriv (kortewegRelTerm m (c m)) (νB s)) := fun m hm ↦ by
    obtain ⟨hMinM, _, _, hMZ, hZP, hc_pos, _, _, _, hredM, hredP, _, _, _, _, _, _, _, _,
      _, _, _, _, hbarrier⟩ := hstat m (Ico_subset_Icc_self hm)
    have hνM_pos : 0 < νMinus m := hνMin_pos.trans hMinM.1
    have hMP : νMinus m < νPlus m := hMZ.trans hZP
    have hνP_pos : 0 < νPlus m := hνM_pos.trans hMP
    exact exists_kortewegQuadrature_heteroclinic hr_reg hκ_reg hκ_pos hνM_pos hMP
      (kortewegPotential1D_eq_neg_of_reducedRH hc_pos hνM_pos hredM)
      (kortewegPotential1D_eq_neg_of_reducedRH hc_pos hνP_pos hredP)
      (deriv_kortewegPotential1D_eq_zero_of_reducedRH hc_pos hνM_pos hredM)
      (deriv_kortewegPotential1D_eq_zero_of_reducedRH hc_pos hνP_pos hredP) hbarrier
  let νRight : ℝ → ℝ → ℝ := fun m ↦
    if hm : m ∈ Ico 0 mBar then Classical.choose (hquad_ex m hm) else fun _ ↦ 1
  let U1Right : ℝ → ℝ → ℝ := fun m s ↦ m / νRight m s
  let U0Right : ℝ → ℝ → ℝ := fun m s ↦ Real.sqrt (1 + (U1Right m s) ^ 2)
  let νLeft : ℝ → ℝ → ℝ := fun m ↦
    if hm : m ∈ Ico 0 mBar then Classical.choose (Classical.choose_spec (hquad_ex m hm))
    else fun _ ↦ 1
  let U1Left : ℝ → ℝ → ℝ := fun m s ↦ m / νLeft m s
  let U0Left : ℝ → ℝ → ℝ := fun m s ↦ Real.sqrt (1 + (U1Left m s) ^ 2)
  have hνM_pos_on : ∀ m ∈ Ico 0 mBar, 0 < νMinus m := fun m hm ↦
    hνMin_pos.trans (hstat m (Ico_subset_Icc_self hm)).1.1
  have hνP_pos_on : ∀ m ∈ Ico 0 mBar, 0 < νPlus m := fun m hm ↦ by
    have hs := hstat m (Ico_subset_Icc_self hm)
    exact (hνM_pos_on m hm).trans (hs.2.2.2.1.trans hs.2.2.2.2.1)
  have hcont_under : ContinuousOn (fun m ↦ (νUnder m, U0Under m, U1Under m)) (Ico 0 mBar) := by
    have hcM : ContinuousOn νMinus (Ico 0 mBar) := hcontM.mono Ico_subset_Icc_self
    have hcU1 : ContinuousOn U1Under (Ico 0 mBar) :=
      continuousOn_id.div hcM fun m hm ↦ (hνM_pos_on m hm).ne'
    have hcU0 : ContinuousOn U0Under (Ico 0 mBar) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hcU1.pow 2))
    exact hcM.prodMk (hcU0.prodMk hcU1)
  have hcont_over : ContinuousOn (fun m ↦ (νOver m, U0Over m, U1Over m)) (Ico 0 mBar) := by
    have hcP : ContinuousOn νPlus (Ico 0 mBar) := hcontP.mono Ico_subset_Icc_self
    have hcU1 : ContinuousOn U1Over (Ico 0 mBar) :=
      continuousOn_id.div hcP fun m hm ↦ (hνP_pos_on m hm).ne'
    have hcU0 : ContinuousOn U0Over (Ico 0 mBar) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hcU1.pow 2))
    exact hcP.prodMk (hcU0.prodMk hcU1)
  have hinj_under : InjOn (fun m ↦ (νUnder m, U0Under m, U1Under m)) (Ico 0 mBar) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : νMinus m₁ = νMinus m₂ := congrArg Prod.fst heq
    have h3 : m₁ / νMinus m₁ = m₂ / νMinus m₂ := congrArg (fun p ↦ p.2.2) heq
    calc m₁ = νMinus m₁ * (m₁ / νMinus m₁) := (mul_div_cancel₀ m₁ (hνM_pos_on m₁ hm₁).ne').symm
      _ = νMinus m₂ * (m₂ / νMinus m₂) := congr_arg₂ (· * ·) h1 h3
      _ = m₂ := mul_div_cancel₀ m₂ (hνM_pos_on m₂ hm₂).ne'
  refine ⟨mBar, νUnder, U0Under, U1Under, νOver, U0Over, U1Over,
    νRight, U0Right, U1Right, νLeft, U0Left, U1Left,
    hmBar_pos, hcont_under, hcont_over, hinj_under, fun m hm ↦ ?_⟩
  obtain ⟨hMinM, _, hMaxP, hMZ, hZP, hc_pos, hq1_pos, _, _, hredM, hredP, _, _, _, _, _, _, _,
    _, _, _, _, _, _⟩ := hstat m (Ico_subset_Icc_self hm)
  have hνM_pos : 0 < νMinus m := hνMin_pos.trans hMinM.1
  have hνP_pos : 0 < νPlus m := hνM_pos.trans (hMZ.trans hZP)
  have hUnder_in : νUnder m ∈ Ioo 0 νA := ⟨hνM_pos, hMinM.2⟩
  have hOver_in : νOver m ∈ Ioi νB := hMaxP.1
  have hne_end : (νUnder m, U0Under m, U1Under m) ≠ (νOver m, U0Over m, U1Over m) := fun h ↦
    (hMinM.2.trans (hAB.trans hMaxP.1)).ne (congrArg Prod.fst h)
  have hft_U : IsFutureTimelike ![U0Under m, U1Under m, 0, 0] :=
    (isFutureTimelike_travelingWaveVel_iff (fun _ ↦ U0Under m) (fun _ ↦ U1Under m) 0).mpr rfl
  have hft_O : IsFutureTimelike ![U0Over m, U1Over m, 0, 0] :=
    (isFutureTimelike_travelingWaveVel_iff (fun _ ↦ U0Over m) (fun _ ↦ U1Over m) 0).mpr rfl
  have hrh_U := rankineHugoniot_of_reducedRH_nonneg hm.1 hc_pos hνM_pos hredM
  have hrh_O := rankineHugoniot_of_reducedRH_nonneg hm.1 hc_pos hνP_pos hredP
  have hR_eq : νRight m = Classical.choose (hquad_ex m hm) := by
    simp only [νRight, hm, ↓reduceDIte]
  have hL_eq : νLeft m = Classical.choose (Classical.choose_spec (hquad_ex m hm)) := by
    simp only [νLeft, hm, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec (hquad_ex m hm))
  rw [← hL_eq] at hspec; rw [← hR_eq] at hspec
  obtain ⟨hR_C3, hL_C3, hR_mono, hL_anti, hR_mem, hL_mem, _, _, _, _,
    hR_bot, hR_top, _, _, hL_bot, hL_top, _, _, hR_ode, hL_ode⟩ := hspec
  have hR_pos : ∀ s, 0 < νRight m s := fun s ↦ hνM_pos.trans (hR_mem s).1
  have hL_pos : ∀ s, 0 < νLeft m s := fun s ↦ hνM_pos.trans (hL_mem s).1
  have hU1R_C3 : ContDiff ℝ 3 (U1Right m) :=
    contDiff_const.div hR_C3 fun s ↦ (hR_pos s).ne'
  have hU0R_C3 : ContDiff ℝ 3 (U0Right m) := contDiff_sqrt_one_add_sq hU1R_C3
  have hU1L_C3 : ContDiff ℝ 3 (U1Left m) :=
    contDiff_const.div hL_C3 fun s ↦ (hL_pos s).ne'
  have hU0L_C3 : ContDiff ℝ 3 (U0Left m) := contDiff_sqrt_one_add_sq hU1L_C3
  have hR_diff : Differentiable ℝ (νRight m) :=
    (hR_C3.of_le (by norm_num)).differentiable one_ne_zero
  have hL_diff : Differentiable ℝ (νLeft m) :=
    (hL_C3.of_le (by norm_num)).differentiable one_ne_zero
  have hR_barf : ∀ s,
      extendedLichnerowicz1D r κ (νRight m) s * Real.sqrt (1 + (m / νRight m s) ^ 2) = c m :=
    fun s ↦ (profileODE_iff_firstOrderSystem (hR_pos s)
      (fun t ↦ (hR_diff t).hasDerivAt)).mpr (hR_ode s)
  have hL_barf : ∀ s,
      extendedLichnerowicz1D r κ (νLeft m) s * Real.sqrt (1 + (m / νLeft m s) ^ 2) = c m :=
    fun s ↦ (profileODE_iff_firstOrderSystem (hL_pos s)
      (fun t ↦ (hL_diff t).hasDerivAt)).mpr (hL_ode s)
  have hR_pde := travelingWave_korteweg_sufficiency hr_reg hκ_reg hR_C3 hR_pos
    (fun _ ↦ rfl) (fun _ ↦ rfl) hR_barf
  have hL_pde := travelingWave_korteweg_sufficiency hr_reg hκ_reg hL_C3 hL_pos
    (fun _ ↦ rfl) (fun _ ↦ rfl) hL_barf
  exact ⟨hUnder_in, hOver_in, hne_end, hft_U, hft_O,
    ⟨c m * m, mul_nonneg hc_pos.le hm.1, q1 m, hq1_pos, hrh_U.1, hrh_U.2, hrh_O.1, hrh_O.2⟩,
    hR_C3, hU0R_C3, hU1R_C3, hR_mono, hR_pos,
    fun x ↦ (isFutureTimelike_travelingWaveVel_iff _ _ x).mpr rfl,
    hL_C3, hU0L_C3, hU1L_C3, hL_anti, hL_pos,
    fun x ↦ (isFutureTimelike_travelingWaveVel_iff _ _ x).mpr rfl,
    hR_pde.1, hR_pde.2, hL_pde.1, hL_pde.2,
    tendsto_phaseTriple_of_tendsto_density hνM_pos hR_bot,
    tendsto_phaseTriple_of_tendsto_density hνP_pos hR_top,
    tendsto_phaseTriple_of_tendsto_density hνP_pos hL_bot,
    tendsto_phaseTriple_of_tendsto_density hνM_pos hL_top⟩

/-! ### Concrete intended-domain instantiation and necessity of vapor pressure reachability -/

/-- Concrete intended-domain instantiation of `exists_barotropicPhaseBoundaries` on the quartic
Van der Waals equation of state `polyVdW` ($\nu_A = 2$, $\nu_B = 3$) with unit capillarity
$\kappa \equiv 1$. -/
theorem barotropicPhaseBoundaries_polyVdW :
    ∃ (mBar : ℝ) (νUnder U0Under U1Under νOver U0Over U1Over : ℝ → ℝ)
      (νRight U0Right U1Right νLeft U0Left U1Left : ℝ → ℝ → ℝ),
      0 < mBar ∧
      ContinuousOn (fun m ↦ (νUnder m, U0Under m, U1Under m)) (Ico 0 mBar) ∧
      ContinuousOn (fun m ↦ (νOver m, U0Over m, U1Over m)) (Ico 0 mBar) ∧
      InjOn (fun m ↦ (νUnder m, U0Under m, U1Under m)) (Ico 0 mBar) ∧
      ∀ m ∈ Ico 0 mBar,
        νUnder m ∈ Ioo 0 2 ∧ νOver m ∈ Ioi 3 ∧
        (νUnder m, U0Under m, U1Under m) ≠ (νOver m, U0Over m, U1Over m) ∧
        IsFutureTimelike ![U0Under m, U1Under m, 0, 0] ∧
        IsFutureTimelike ![U0Over m, U1Over m, 0, 0] ∧
        (∃ q0 ≥ 0, ∃ q1 > 0,
          rankineHugoniotEuler polyVdW q0 q1 (νUnder m) (U0Under m) (U1Under m) ∧
          rankineHugoniotMass m (νUnder m) (U1Under m) ∧
          rankineHugoniotEuler polyVdW q0 q1 (νOver m) (U0Over m) (U1Over m) ∧
          rankineHugoniotMass m (νOver m) (U1Over m)) ∧
        ContDiff ℝ 3 (νRight m) ∧ ContDiff ℝ 3 (U0Right m) ∧ ContDiff ℝ 3 (U1Right m) ∧
        StrictMono (νRight m) ∧ (∀ s, 0 < νRight m s) ∧
        (∀ x, IsFutureTimelike (travelingWaveVel (U0Right m) (U1Right m) x)) ∧
        ContDiff ℝ 3 (νLeft m) ∧ ContDiff ℝ 3 (U0Left m) ∧ ContDiff ℝ 3 (U1Left m) ∧
        StrictAnti (νLeft m) ∧ (∀ s, 0 < νLeft m s) ∧
        (∀ x, IsFutureTimelike (travelingWaveVel (U0Left m) (U1Left m) x)) ∧
        (∀ x α, tensorDiv (kortewegStressTensor polyVdW (fun _ ↦ 1) (fun y ↦ νRight m (y 1))
          (travelingWaveVel (U0Right m) (U1Right m))) x α = 0) ∧
        (∀ x, vecDiv (fun y ↦ νRight m (y 1) •
          travelingWaveVel (U0Right m) (U1Right m) y) x = 0) ∧
        (∀ x α, tensorDiv (kortewegStressTensor polyVdW (fun _ ↦ 1) (fun y ↦ νLeft m (y 1))
          (travelingWaveVel (U0Left m) (U1Left m))) x α = 0) ∧
        (∀ x, vecDiv (fun y ↦ νLeft m (y 1) •
          travelingWaveVel (U0Left m) (U1Left m) y) x = 0) ∧
        Tendsto (fun s ↦ (νRight m s, U0Right m s, U1Right m s)) atBot
          (𝓝 (νUnder m, U0Under m, U1Under m)) ∧
        Tendsto (fun s ↦ (νRight m s, U0Right m s, U1Right m s)) atTop
          (𝓝 (νOver m, U0Over m, U1Over m)) ∧
        Tendsto (fun s ↦ (νLeft m s, U0Left m s, U1Left m s)) atBot
          (𝓝 (νOver m, U0Over m, U1Over m)) ∧
        Tendsto (fun s ↦ (νLeft m s, U0Left m s, U1Left m s)) atTop
          (𝓝 (νUnder m, U0Under m, U1Under m)) :=
  exists_barotropicPhaseBoundaries exists_vapor_pressure_ge_polyVdW contDiffOn_const
    fun _ _ ↦ one_pos

/-- Theorem-level necessity of vapor-branch pressure reachability: for the bounded-vapor Van der
Waals equation of state `rBoundedVdW` on $(2, 3)$ with $\kappa \equiv 1$, no $C^3$ static phase
boundary ($U^0 \equiv 1$, $U^1 \equiv 0$) connects a liquid state $\nu_0^- \in (0, 2)$ to a vapor
state $\nu_0^+ \in (3, \infty)$ with asymptotically vanishing first and second derivatives. -/
theorem not_exists_staticPhaseBoundary_rBoundedVdW :
    ¬ ∃ (ν₀L ν₀R : ℝ) (ν : ℝ → ℝ),
      ν₀L ∈ Ioo 0 2 ∧ ν₀R ∈ Ioi 3 ∧
      ContDiff ℝ 3 ν ∧ (∀ s : ℝ, 0 < ν s) ∧
      (∀ x : Fin 4 → ℝ, ∀ α : Fin 4,
        tensorDiv (kortewegStressTensor rBoundedVdW (fun _ ↦ 1) (fun y ↦ ν (y 1))
          (travelingWaveVel (fun _ ↦ 1) (fun _ ↦ 0))) x α = 0) ∧
      Tendsto ν atBot (𝓝 ν₀L) ∧ Tendsto ν atTop (𝓝 ν₀R) ∧
      Tendsto (deriv ν) atBot (𝓝 0) ∧ Tendsto (deriv ν) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv ν)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv ν)) atTop (𝓝 0) := by
  rintro ⟨ν₀L, ν₀R, ν, hL_mem, hR_mem, hν_C3, hν_pos, hT_div,
    hν_bot, hν_top, hd1_bot, hd1_top, hd2_bot, hd2_top⟩
  let κ1 : ℝ → ℝ := fun _ ↦ 1
  let U0 : ℝ → ℝ := fun _ ↦ 1
  let U1 : ℝ → ℝ := fun _ ↦ 0
  have hr_reg : ContDiffOn ℝ 2 rBoundedVdW (Ioi 0) := contDiffOn_two_rBoundedVdW
  have hκ_reg : ContDiffOn ℝ 2 κ1 (Ioi 0) := contDiffOn_const
  have hvec_zero : ∀ x : Fin 4 → ℝ,
      vecDiv (fun y ↦ ν (y 1) • travelingWaveVel U0 U1 y) x = 0 := fun x ↦ by
    rw [vecDiv_travelingWaveVel]
    simp [U1]
  have hU_cd : ContDiff ℝ 1 (travelingWaveVel U0 U1) :=
    contDiff_travelingWaveVel contDiff_const contDiff_const
  have heom4 : ∀ x : Fin 4 → ℝ,
      vecDiv (fun y ↦ ν (y 1) • travelingWaveVel U0 U1 y) x = 0 ∧
      ∀ α : Fin 4,
        eulerEOM (extendedLichnerowicz rBoundedVdW κ1 (fun y ↦ ν (y 1)))
          (travelingWaveVel U0 U1) x α = 0 := fun x ↦ by
    refine ⟨hvec_zero x, fun α ↦ ?_⟩
    have hdiv := hT_div x α
    rw [tensorDiv_kortewegStressTensor_eq (hν_pos (x 1)) (contDiff_comp_one hν_C3).contDiffAt
      (fun γ ↦ ((contDiff_pi.mp hU_cd γ).differentiable one_ne_zero) x) hr_reg hκ_reg α,
      hvec_zero x, zero_mul, zero_mul, zero_add] at hdiv
    exact (mul_eq_zero.mp hdiv).resolve_left (hν_pos (x 1)).ne'
  obtain ⟨m, c, hU1_m, hbarf⟩ := (travelingWave_eom_iff hr_reg hκ_reg hν_C3
    contDiff_const contDiff_const hν_pos (fun _ ↦ by simp)).mp heom4
  have hm0 : m = 0 := (div_eq_zero_iff.mp (hU1_m 0).symm).resolve_right (hν_pos 0).ne'
  subst hm0
  have hbarf_eq_c : ∀ s : ℝ, deriv rBoundedVdW (ν s) - deriv (deriv ν) s = c := fun s ↦ by
    have hs := hbarf s
    simp only [zero_div, sq, mul_zero, add_zero, Real.sqrt_one, mul_one,
      extendedLichnerowicz1D_def, κ1, deriv_const, mul_zero, zero_mul, sub_zero, one_mul] at hs
    exact hs
  have hdr_cont : ContinuousOn (deriv rBoundedVdW) (Ioi 0) :=
    continuousOn_deriv_of_vdW (r := rBoundedVdW) (νA := 2) (νB := 3)
  have hL_pos : 0 < ν₀L := hL_mem.1
  have hR_pos : 0 < ν₀R := (by norm_num : (0 : ℝ) < 3).trans hR_mem
  have hc_lim_bot : Tendsto (fun s ↦ deriv rBoundedVdW (ν s) - deriv (deriv ν) s) atBot
      (𝓝 (deriv rBoundedVdW ν₀L)) := by
    simpa using ((hdr_cont.continuousAt (isOpen_Ioi.mem_nhds hL_pos)).tendsto.comp hν_bot).sub
      hd2_bot
  have hc_lim_top : Tendsto (fun s ↦ deriv rBoundedVdW (ν s) - deriv (deriv ν) s) atTop
      (𝓝 (deriv rBoundedVdW ν₀R)) := by
    simpa using ((hdr_cont.continuousAt (isOpen_Ioi.mem_nhds hR_pos)).tendsto.comp hν_top).sub
      hd2_top
  have hc_const_bot : Tendsto (fun s ↦ deriv rBoundedVdW (ν s) - deriv (deriv ν) s) atBot
      (𝓝 c) := by simp [funext hbarf_eq_c]
  have hc_const_top : Tendsto (fun s ↦ deriv rBoundedVdW (ν s) - deriv (deriv ν) s) atTop
      (𝓝 c) := by simp [funext hbarf_eq_c]
  have hc_eq_L : c = deriv rBoundedVdW ν₀L := tendsto_nhds_unique hc_const_bot hc_lim_bot
  have hc_eq_R : c = deriv rBoundedVdW ν₀R := tendsto_nhds_unique hc_const_top hc_lim_top
  have hc_pos : 0 < c := hc_eq_L ▸ IsBarotropicFluidEOS.deriv_pos (r := rBoundedVdW) hL_pos
  have hν_diff : Differentiable ℝ ν := (hν_C3.of_le (by norm_num)).differentiable one_ne_zero
  have hdν2 : ContDiff ℝ 2 (deriv ν) :=
    contDiffOn_univ.mp (hν_C3.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
  have hdν_diff : Differentiable ℝ (deriv ν) :=
    (hdν2.of_le (by norm_num)).differentiable one_ne_zero
  have hpode : ∀ s : ℝ, κ1 (ν s) * deriv (deriv ν) s =
      deriv rBoundedVdW (ν s) - (deriv κ1 (ν s) / 2) * (deriv ν s) ^ 2 -
        deriv (kortewegRelTerm 0 c) (ν s) := fun s ↦
    (profileODE_iff_firstOrderSystem (hν_pos s) (fun t ↦ (hν_diff t).hasDerivAt)).mp (hbarf s)
  have hJ_const : ∀ s : ℝ,
      kortewegFirstIntegral rBoundedVdW κ1 0 c (ν s) (deriv ν s) =
        kortewegFirstIntegral rBoundedVdW κ1 0 c (ν 0) (deriv ν 0) := fun s ↦
    kortewegFirstIntegral_const_of_firstOrderSystem hν_pos
      (fun t ↦ (hasDerivAt_rBoundedVdW (ν t)).differentiableAt)
      (fun _ ↦ differentiableAt_const 1)
      (fun t ↦ (hν_diff t).hasDerivAt) hdν_diff hpode s 0
  have hr_cont : Continuous rBoundedVdW :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_rBoundedVdW x).continuousAt
  have hrel_cont : Continuous (kortewegRelTerm 0 c) :=
    continuous_const.mul ((continuous_const.add (continuous_pow 2)).sqrt)
  have hJ_bot : Tendsto (fun s ↦ kortewegFirstIntegral rBoundedVdW κ1 0 c (ν s) (deriv ν s))
      atBot (𝓝 (kortewegFirstIntegral rBoundedVdW κ1 0 c ν₀L 0)) :=
    ((hr_cont.continuousAt.tendsto.comp hν_bot).sub
      (tendsto_const_nhds.mul (hd1_bot.pow 2))).sub (hrel_cont.continuousAt.tendsto.comp hν_bot)
  have hJ_top : Tendsto (fun s ↦ kortewegFirstIntegral rBoundedVdW κ1 0 c (ν s) (deriv ν s))
      atTop (𝓝 (kortewegFirstIntegral rBoundedVdW κ1 0 c ν₀R 0)) :=
    ((hr_cont.continuousAt.tendsto.comp hν_top).sub
      (tendsto_const_nhds.mul (hd1_top.pow 2))).sub (hrel_cont.continuousAt.tendsto.comp hν_top)
  have hJ_eq_bot : kortewegFirstIntegral rBoundedVdW κ1 0 c (ν 0) (deriv ν 0) =
      kortewegFirstIntegral rBoundedVdW κ1 0 c ν₀L 0 :=
    tendsto_nhds_unique (by simp [funext hJ_const]) hJ_bot
  have hJ_eq_top : kortewegFirstIntegral rBoundedVdW κ1 0 c (ν 0) (deriv ν 0) =
      kortewegFirstIntegral rBoundedVdW κ1 0 c ν₀R 0 :=
    tendsto_nhds_unique (by simp [funext hJ_const]) hJ_top
  have hJ_LR : kortewegFirstIntegral rBoundedVdW κ1 0 c ν₀L 0 =
      kortewegFirstIntegral rBoundedVdW κ1 0 c ν₀R 0 := hJ_eq_bot.symm.trans hJ_eq_top
  simp only [kortewegFirstIntegral_zero_right, kortewegPotential1D_def, kortewegRelTerm_def,
    zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hL_pos.le,
    Real.sqrt_sq hR_pos.le] at hJ_LR
  let q1 := barotropicPressure rBoundedVdW ν₀L
  have hq1_pos : 0 < q1 :=
    sub_pos.mpr (IsBarotropicFluidEOS.pressure_pos (r := rBoundedVdW) ν₀L hL_pos)
  have hp_R : barotropicPressure rBoundedVdW ν₀R = q1 := by
    dsimp [q1]; rw [barotropicPressure_def, barotropicPressure_def, ← hc_eq_L, ← hc_eq_R]
    linarith
  have hredL : reducedRH rBoundedVdW 0 c q1 ν₀L := by
    rw [reducedRH_def, ← hc_eq_L]
    simp [q1]
  have hredR : reducedRH rBoundedVdW 0 c q1 ν₀R := by
    rw [reducedRH_def, ← hc_eq_R, hp_R]
    simp
  exact not_exists_maxwellState_rBoundedVdW ⟨c, q1, ν₀L, ν₀R, hc_pos, hq1_pos, hL_mem, hR_mem,
    hredL, hredR⟩

end Papers.arxiv_2308_12135

end
