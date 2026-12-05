module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00197.BistableForce

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weak-Friction Heteroclinic Extrema, Energy Dissipation, and Gronwall Perturbation Bounds

Section 3.2 Part 1 (`mod-disp.tex` L925–1000, L1112–1116) of `arXiv:2301.00197`.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2301_00197

/-! ### 1. Bistable Potential, Energy Dissipation, and Clamped Lipschitz Extension -/

private lemma contPhiStress {φ : ℝ → ℝ} {S : Set ℝ} {uₗ uᵣ : ℝ} (hφ : ContinuousOn φ S) :
    ContinuousOn (phiStress φ uₗ uᵣ) S := by
  rw [phiStress_def]
  exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
    (hφ.sub continuousOn_const)

private lemma exists_clamped_lip {φ : ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hU_open : IsOpen U) (hU_sub : Icc a b ⊆ U) (hφ : ContDiffOn ℝ 1 φ U) :
    ∃ (φ_ext : ℝ → ℝ) (K : ℝ≥0),
      LipschitzWith K φ_ext ∧ (∀ u ∈ Icc a b, φ_ext u = φ u) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (((hφ.continuousOn_derivWithin
    hU_open.uniqueDiffOn le_rfl).congr fun _ hx ↦ (derivWithin_of_isOpen hU_open hx).symm).mono
      hU_sub)
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩; let cl : ℝ → ℝ := fun x ↦ max a (min b x)
  have hcl : ∀ u v : ℝ, |cl u - cl v| ≤ |u - v| := fun u v ↦ by
    have h1 : ∀ x y, cl x ≤ cl y + |x - y| := fun x y ↦ max_le
      (by linarith [le_max_left a (min b y), abs_nonneg (x - y)]) <| (le_total b y).elim
        (fun h ↦ by linarith [min_le_left b x, min_eq_left h, le_max_right a (min b y),
          abs_nonneg (x - y)])
        (fun h ↦ by linarith [min_le_right b x, min_eq_right h, le_max_right a (min b y),
          le_abs_self (x - y)])
    exact abs_le.mpr ⟨by linarith [h1 v u, abs_sub_comm u v], by linarith [h1 u v]⟩
  have hlip := Convex.lipschitzOnWith_of_nnNorm_deriv_le (C := K) (f := φ) (s := Icc a b)
    (fun x hx ↦ (hφ.differentiableOn one_ne_zero x (hU_sub hx)).differentiableAt
      (hU_open.mem_nhds (hU_sub hx)))
    (fun x hx ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hM x hx).trans (le_max_left M 0))
    (convex_Icc a b)
  exact ⟨fun x ↦ φ (cl x), K, LipschitzWith.of_dist_le_mul fun x y ↦
    (hlip.dist_le_mul _ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩ _
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩).trans
      (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hcl x y) K.2),
    fun u hu ↦ by simp [cl, min_eq_right hu.2, max_eq_right hu.1]⟩

private lemma deriv_translate_eq {v : ℝ → ℝ} (hv : Differentiable ℝ v) (a : ℝ) :
    deriv (fun τ ↦ v (τ + a)) = fun τ ↦ deriv v (τ + a) := funext fun τ ↦ by
  simpa [Function.comp_def] using
    ((hv (τ + a)).hasDerivAt.comp τ ((hasDerivAt_id τ).add_const a)).deriv

/-- Strict positivity `c* = 2 √(φ'(uᵣ)) > 0`. -/
theorem bistableCritDamping_pos {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) : 0 < bistableCritDamping φ uᵣ := by
  rw [bistableCritDamping_apply]; exact mul_pos two_pos (Real.sqrt_pos.mpr h.deriv_right_pos)

/-- Squared critical damping `(c*)² = 4 φ'(uᵣ)`. -/
theorem sq_bistableCritDamping {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    (bistableCritDamping φ uᵣ) ^ 2 = 4 * deriv φ uᵣ := by
  rw [bistableCritDamping_apply, mul_pow, Real.sq_sqrt h.deriv_right_pos.le]; ring

/-- Strict positivity `E_max = Φ(uₗ) > 0`. -/
theorem bistableMaxEnergy_pos {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s)) :
    0 < bistableMaxEnergy φ uₗ uᵣ := by
  obtain ⟨_, _, hsE, _, _⟩ := h.elasticity_embedding
  rw [← potentialMaxEnergy_phiStress h.left_zero]
  exact potentialMaxEnergy_pos h.lt_mid hsE
    ((contPhiStress hφ).mono (Icc_subset_Icc_right h.lt_barrier.le))

/-- Equal potential height `Φ(u_s) = E_max = Φ(uₗ)` at the outer barrier. -/
theorem bistablePotential_barrier_eq {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    bistablePotential φ uᵣ u_s = bistableMaxEnergy φ uₗ uᵣ := by
  rw [bistablePotential_apply, bistableMaxEnergy_apply, bistablePotential_apply]
  exact h.integral_eq

/-- Nonnegativity `0 ≤ Φ(u)` for all `u ∈ [uₗ, u_s]`. -/
theorem bistablePotential_nonneg_of_mem_Icc {φ : ℝ → ℝ} {uₗ uᵣ u_s u : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s))
    (hu : u ∈ Icc uₗ u_s) : 0 ≤ bistablePotential φ uᵣ u := by
  obtain ⟨hrh, _, hsE, hoE, _⟩ := h.elasticity_embedding; rw [← twPotential_phiStress h.left_zero]
  exact twPotential_nonneg_of_mem_Icc h.lt_mid hsE hoE hrh (contPhiStress hφ) hu

/-- Pointwise energy dissipation derivative `d/dτ E(u(τ), u'(τ)) = -c (u'(τ))²`. -/
theorem hasDerivAt_bistableEnergy_along_sol {φ : ℝ → ℝ} {U S : Set ℝ} {uₗ uᵣ u_s c τ : ℝ}
    {u : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContinuousOn φ U)
    (hlu : uₗ ≤ uᵣ) (hur : uᵣ ≤ u_s) (hu_sol : ODE.IsDampedSecondOrderSolutionOn φ c u S)
    (hτ : τ ∈ S) (hu_mem : u τ ∈ Icc uₗ u_s) :
    HasDerivAt (fun t ↦ bistableEnergy φ uᵣ (u t) (deriv u t)) (-c * (deriv u τ) ^ 2) τ := by
  obtain ⟨hd1, hd2⟩ := hu_sol τ hτ
  have hpot : HasDerivAt (bistablePotential φ uᵣ) (φ (u τ)) (u τ) := by
    rw [bistablePotential_def]
    exact intervalIntegral.integral_hasDerivAt_right ((hφ.mono
      (((convex_Icc uₗ u_s).ordConnected.uIcc_subset ⟨hlu, hur⟩ hu_mem).trans hU_sub)
      ).intervalIntegrable) (hφ.stronglyMeasurableAtFilter hU_open _ (hU_sub hu_mem))
      (hφ.continuousAt (hU_open.mem_nhds (hU_sub hu_mem)))
  have hkin : HasDerivAt (fun t ↦ (deriv u t) ^ 2 / 2)
      (deriv u τ * (-c * deriv u τ - φ (u τ))) τ := ((hd2.pow 2).div_const 2).congr_deriv (by ring)
  exact ((hkin.add (hpot.comp τ hd1)).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ bistableEnergy_apply φ uᵣ _ _)

/-- Integrated energy dissipation `E(τ₂) - E(τ₁) = -c ∫_{τ₁}^{τ₂} (u'(t))² dt`. -/
theorem bistableEnergy_sub_eq_on {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c τ₁ τ₂ : ℝ} {u : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContinuousOn φ U)
    (hlu : uₗ ≤ uᵣ) (hur : uᵣ ≤ u_s)
    (hu_sol : ODE.IsDampedSecondOrderSolutionOn φ c u (uIcc τ₁ τ₂))
    (hu_mem : ∀ t ∈ uIcc τ₁ τ₂, u t ∈ Icc uₗ u_s) :
    bistableEnergy φ uᵣ (u τ₂) (deriv u τ₂) - bistableEnergy φ uᵣ (u τ₁) (deriv u τ₁) =
      -c * ∫ t in τ₁..τ₂, (deriv u t) ^ 2 := by
  have hdu : ContinuousOn (deriv u) (uIcc τ₁ τ₂) :=
    fun t ht ↦ (hu_sol t ht).2.continuousAt.continuousWithinAt
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
      hasDerivAt_bistableEnergy_along_sol hU_open hU_sub hφ hlu hur hu_sol ht (hu_mem t ht))
      ((continuousOn_const.mul (hdu.pow 2)).intervalIntegrable),
    intervalIntegral.integral_const_mul]

/-- Mechanical energy is antitone on `[τ₁, τ₂]` along any damped solution with `c ≥ 0`. -/
theorem bistableEnergy_antitone_on {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c τ₁ τ₂ : ℝ} {u : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContinuousOn φ U)
    (hlu : uₗ ≤ uᵣ) (hur : uᵣ ≤ u_s) (hc : 0 ≤ c) (hτ : τ₁ ≤ τ₂)
    (hu_sol : ODE.IsDampedSecondOrderSolutionOn φ c u (Icc τ₁ τ₂))
    (hu_mem : ∀ t ∈ Icc τ₁ τ₂, u t ∈ Icc uₗ u_s) :
    bistableEnergy φ uᵣ (u τ₂) (deriv u τ₂) ≤ bistableEnergy φ uᵣ (u τ₁) (deriv u τ₁) := by
  have hsub := bistableEnergy_sub_eq_on hU_open hU_sub hφ hlu hur
    (by rwa [uIcc_of_le hτ]) (by rwa [uIcc_of_le hτ])
  nlinarith [intervalIntegral.integral_nonneg (μ := volume) hτ fun t _ ↦ sq_nonneg (deriv u t)]

/-- Confinement in `(uₗ, u_s)`, strict energy bound `E < E_max`, and far-field limits. -/
theorem bistable_heteroclinic_confinement_and_limits {φ : ℝ → ℝ} {U : Set ℝ}
    {uₗ uᵣ u_s c : ℝ} {u : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c)
    (hu : ODE.IsDampedSecondOrderSolution φ c u) (hu_mem : ∀ τ, u τ ∈ Icc uₗ u_s)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ)) :
    (∀ τ, u τ ∈ Ioo uₗ u_s) ∧
      (∀ τ, bistableEnergy φ uᵣ (u τ) (deriv u τ) < bistableMaxEnergy φ uₗ uᵣ) ∧
      Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv u)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u)) atTop (𝓝 0) ∧
      Tendsto (fun τ ↦ bistableEnergy φ uᵣ (u τ) (deriv u τ)) atBot
        (𝓝 (bistableMaxEnergy φ uₗ uᵣ)) ∧
      Tendsto (fun τ ↦ bistableEnergy φ uᵣ (u τ) (deriv u τ)) atTop (𝓝 0) := by
  obtain ⟨hrh, _, _, hoE, _⟩ := h.elasticity_embedding
  obtain ⟨δ, hδ, hth⟩ := isCompact_Icc.exists_thickening_subset_open hU_open hU_sub
  let S : Set ℝ := Ioo (uₗ - δ) (u_s + δ)
  have hS_sub : S ⊆ U := fun x hx ↦ hth (Metric.mem_thickening_iff.mpr <|
    (le_or_gt x uₗ).elim (fun _ ↦ ⟨uₗ, left_mem_Icc.mpr h.lt_outer.le,
        by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hx.1]⟩)
      fun hax ↦ (le_or_gt x u_s).elim (fun _ ↦ ⟨x, ⟨hax.le, ‹_›⟩, by simp [hδ]⟩) fun _ ↦
        ⟨u_s, right_mem_Icc.mpr h.lt_outer.le,
          by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hx.2]⟩)
  have hIcc_S : Icc uₗ u_s ⊆ S := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hσS := (contDiffOn_phiStress uₗ uᵣ hφ).mono hS_sub
  obtain ⟨hIoo, hE_lt, _, hd_bot, hd_top, hdd_bot, hdd_top⟩ :=
    range_mem_Ioo_of_isDampedSecondOrderSolution isOpen_Ioo (convex_Ioo _ _) hIcc_S hσS
      h.lt_mid hrh hoE hc (by rwa [twForce_phiStress h.left_zero]) (fun τ ↦ hIcc_S (hu_mem τ))
      hbot htop
  have hΦ_at : ∀ z ∈ Icc uₗ u_s, ContinuousAt (bistablePotential φ uᵣ) z := fun z hz ↦
    (((continuous_twPotential_of_continuousOn (uₗ := uₗ) (s := phiSpeed φ uᵣ) (convex_Ioo _ _)
      (hIcc_S ⟨h.lt_mid.le, h.lt_barrier.le⟩) hσS.continuousOn).congr
      fun x _ ↦ (twPotential_phiStress h.left_zero uᵣ x).symm) z (hIcc_S hz)).continuousAt
      (isOpen_Ioo.mem_nhds (hIcc_S hz))
  have hΦ_bot : Tendsto (fun τ ↦ bistablePotential φ uᵣ (u τ)) atBot
      (𝓝 (bistableMaxEnergy φ uₗ uᵣ)) := by
    rw [bistableMaxEnergy_apply]
    exact (hΦ_at uₗ (left_mem_Icc.mpr h.lt_outer.le)).tendsto.comp hbot
  have hΦ_top : Tendsto (fun τ ↦ bistablePotential φ uᵣ (u τ)) atTop (𝓝 0) := by
    rw [← bistablePotential_right φ uᵣ]
    exact (hΦ_at uᵣ ⟨h.lt_mid.le, h.lt_barrier.le⟩).tendsto.comp htop
  refine ⟨hIoo, fun τ ↦ ?_, hd_bot, hd_top, hdd_bot, hdd_top,
    by simpa [bistableEnergy_apply] using ((hd_bot.pow 2).div_const 2).add hΦ_bot,
    by simpa [bistableEnergy_apply] using ((hd_top.pow 2).div_const 2).add hΦ_top⟩
  have hlt := hE_lt τ
  rwa [twEnergy_phiStress h.left_zero, twPotential_phiStress h.left_zero,
    ← bistableMaxEnergy_apply] at hlt

/-! ### 2. Critical-Point Dichotomy, Normalized Heteroclinics, and Alternating Extrema -/

private lemma deriv_sign_near_zero_pos {g : ℝ → ℝ} {τ₀ d : ℝ}
    (hg : HasDerivAt g d τ₀) (hg0 : g τ₀ = 0) (hd : 0 < d) :
    ∃ δ > 0, (∀ t ∈ Ioo (τ₀ - δ) τ₀, g t < 0) ∧ (∀ t ∈ Ioo τ₀ (τ₀ + δ), 0 < g t) := by
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hg) d hd
  have hq : ∀ {t}, t ≠ τ₀ → |t - τ₀| < δ → 0 < g t / (t - τ₀) := fun hne hdt ↦ by
    have h1 := hb hne (by rwa [Real.dist_eq])
    rw [Real.dist_eq, slope_def_field, hg0, sub_zero, abs_lt] at h1; linarith [h1.1]
  refine ⟨δ, hδ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hn := sub_neg.mpr ht.2
    simpa [div_mul_cancel₀ _ hn.ne] using mul_neg_of_pos_of_neg
      (hq (sub_ne_zero.mp hn.ne) (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)) hn
  · have hp := sub_pos.mpr ht.1
    simpa [div_mul_cancel₀ _ hp.ne'] using mul_pos
      (hq (sub_ne_zero.mp hp.ne') (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)) hp

private lemma exp_mul_deriv_hasDerivAt {φ : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : ODE.IsDampedSecondOrderSolution φ c u) (s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (c * r) * deriv u r) (Real.exp (c * s) * (-φ (u s))) s :=
  (((by simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp :
    HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s)).mul
    (hu.hasDerivAt_deriv s)).congr_deriv (by ring)

private lemma exists_first_hit {v : ℝ → ℝ} {uₗ a : ℝ} (hv : Continuous v)
    (hbot : Tendsto v atBot (𝓝 uₗ)) (ha : uₗ < a) (hreach : ∃ τ₁, a ≤ v τ₁) :
    ∃ τ₀ : ℝ, v τ₀ = a ∧ ∀ t < τ₀, v t < a := by
  obtain ⟨T_lo, hT_lo⟩ := eventually_atBot.mp (hbot.eventually (Iio_mem_nhds ha))
  have hS_bdd : BddBelow {τ : ℝ | a ≤ v τ} :=
    ⟨T_lo, fun τ hτ ↦ not_lt.mp fun hlt ↦ (hT_lo τ hlt.le).not_ge hτ⟩
  let τ₀ := sInf {τ : ℝ | a ≤ v τ}
  have hlt_b : ∀ t < τ₀, v t < a := fun t ht ↦ not_le.mp fun h ↦ (csInf_le hS_bdd h).not_gt ht
  refine ⟨τ₀, le_antisymm (not_lt.mp fun hgt ↦ ?_)
    ((isClosed_le continuous_const hv).csInf_mem hreach hS_bdd), hlt_b⟩
  obtain ⟨δ, _, hb⟩ := Metric.continuousAt_iff.mp hv.continuousAt (v τ₀ - a) (sub_pos.mpr hgt)
  have hd := hb (by rw [Real.dist_eq, abs_of_neg (by linarith : (τ₀ - δ / 2) - τ₀ < 0)]; linarith)
  rw [Real.dist_eq, abs_lt] at hd; linarith [hlt_b (τ₀ - δ / 2) (by linarith)]

/-- Every critical point `deriv u τ = 0` avoids `uᵣ` and is a strict extremum. -/
theorem bistable_heteroclinic_crit_dichotomy {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c τ : ℝ}
    {u : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hu : ODE.IsDampedSecondOrderSolution φ c u)
    (hu_mem : ∀ t, u t ∈ Ioo uₗ u_s) (hbot : Tendsto u atBot (𝓝 uₗ)) (hcrit : deriv u τ = 0) :
    u τ ≠ uᵣ ∧ ((u τ ∈ Ioo uᵣ u_s ∧ deriv (deriv u) τ < 0) ∨
      (u τ ∈ Ioo uₗ uᵣ ∧ 0 < deriv (deriv u) τ)) := by
  have hne : u τ ≠ uᵣ := fun hur ↦ by
    obtain ⟨φ_ext, _, hlip, heq⟩ := exists_clamped_lip h.lt_outer.le hU_open hU_sub hφ
    have hfg : EqOn φ φ_ext (Icc uₗ u_s) := fun x hx ↦ (heq x hx).symm
    have heq_u := ODE.eq_of_isDampedSecondOrderSolution hlip
      (hu.congr_of_mem (fun t ↦ Ioo_subset_Icc_self (hu_mem t)) hfg)
      ((ODE.isDampedSecondOrderSolution_const c h.right_zero).congr_of_mem (S := Icc uₗ u_s)
        (fun _ ↦ ⟨h.lt_mid.le, h.lt_barrier.le⟩) hfg) hur (by simp [hcrit])
    exact h.lt_mid.ne (tendsto_nhds_unique hbot (heq_u ▸ tendsto_const_nhds))
  have hdd : deriv (deriv u) τ = -φ (u τ) := by rw [hu.deriv_deriv_eq τ, hcrit]; ring
  exact (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ ⟨hne, Or.inr ⟨⟨(hu_mem τ).1, hlt⟩,
      by rw [hdd]; linarith [h.neg_on_Ioo _ ⟨(hu_mem τ).1, hlt⟩]⟩⟩)
    (fun hgt ↦ ⟨hne, Or.inl ⟨⟨hgt, (hu_mem τ).2⟩,
      by rw [hdd]; linarith [h.pos_on_Ioc _ ⟨hgt, (hu_mem τ).2.le⟩]⟩⟩)

private lemma deriv_pos_on_Iic_of_le_right {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c τ₀ : ℝ}
    {u : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c)
    (hu : ODE.IsDampedSecondOrderSolution φ c u) (hu_mem : ∀ t, u t ∈ Ioo uₗ u_s)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ))
    (hle : ∀ t < τ₀, u t < uᵣ) : ∀ t ≤ τ₀, 0 < deriv u t := by
  obtain ⟨_, _, hd_bot, _, _, _, _, _⟩ := bistable_heteroclinic_confinement_and_limits
    hU_open hU_sub hφ h hc hu (fun t ↦ Ioo_subset_Icc_self (hu_mem t)) hbot htop
  let g := fun t ↦ Real.exp (c * t) * deriv u t
  have hg_mono : StrictMonoOn g (Iic τ₀) := strictMonoOn_of_deriv_pos (convex_Iic τ₀)
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul hu.continuous_deriv).continuousOn
    fun t ht ↦ by
      rw [interior_Iic] at ht; rw [(exp_mul_deriv_hasDerivAt hu t).deriv]
      exact mul_pos (Real.exp_pos _) (neg_pos.mpr (h.neg_on_Ioo (u t) ⟨(hu_mem t).1, hle t ht⟩))
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)).mul hd_bot
  intro t ht
  have h0 : 0 ≤ g (t - 1) := le_of_tendsto hg_bot (eventually_le_atBot (t - 1) |>.mono fun s hs ↦
    hg_mono.monotoneOn (by simp [mem_Iic]; linarith) (by simp [mem_Iic]; linarith) hs)
  exact pos_of_mul_pos_right (h0.trans_lt (hg_mono (by simp [mem_Iic]; linarith) ht (by linarith)))
    (Real.exp_pos _).le

/-- **Unique midpoint-normalized bistable heteroclinic** (`c > 0`). -/
theorem exists_unique_midpoint_bistable_heteroclinic {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c) :
    ∃! u : ℝ → ℝ, ODE.IsDampedSecondOrderSolution φ c u ∧
      (∀ τ, u τ ∈ Ioo uₗ u_s) ∧ Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
      u 0 = (uₗ + uᵣ) / 2 ∧ (∀ τ ≤ 0, u τ ≤ (uₗ + uᵣ) / 2) ∧ (∀ τ ≤ 0, 0 < deriv u τ) := by
  obtain ⟨v, hv_sol, hv_Ioo, hv_bot, hv_top, _, _, _, _, huniq⟩ :=
    exists_unique_bistable_heteroclinic hU_open hU_sub hφ h hc
  let umid := (uₗ + uᵣ) / 2
  obtain ⟨T_hi, hT_hi⟩ :=
    (hv_top.eventually (Ioi_mem_nhds (by dsimp [umid]; linarith [h.lt_mid] : umid < uᵣ))).exists
  obtain ⟨τ₀, hv_τ₀, hlt_before⟩ := exists_first_hit hv_sol.continuous hv_bot
    (by dsimp [umid]; linarith [h.lt_mid]) ⟨T_hi, hT_hi.le⟩
  have hdv_pos := deriv_pos_on_Iic_of_le_right hU_open hU_sub hφ h hc hv_sol hv_Ioo hv_bot hv_top
    fun t ht ↦ (hlt_before t ht).trans (by dsimp [umid]; linarith [h.lt_mid])
  refine ⟨fun τ ↦ v (τ + τ₀), ⟨hv_sol.translate τ₀, fun τ ↦ hv_Ioo (τ + τ₀),
    hv_bot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    hv_top.comp (tendsto_id.atTop_add tendsto_const_nhds), by simpa [umid] using hv_τ₀,
    fun τ hτ ↦ (eq_or_lt_of_le hτ).elim (fun h0 ↦ by simp [h0, hv_τ₀, umid])
      (fun hlt ↦ (hlt_before (τ + τ₀) (by linarith)).le), fun τ hτ ↦ by
        rw [deriv_translate_eq hv_sol.differentiable τ₀]; exact hdv_pos _ (by linarith)⟩, ?_⟩
  rintro w ⟨hw_sol, hw_Ioo, hw_bot, hw_top, hw0, hw_le, _⟩
  obtain ⟨s₁, hs₁, _⟩ := huniq w hw_sol (fun τ ↦ Ioo_subset_Icc_self (hw_Ioo τ)) hw_bot hw_top
  have hs₁_eq : s₁ = τ₀ := by
    rcases lt_trichotomy s₁ τ₀ with hlt | rfl | hgt
    · linarith [hlt_before s₁ hlt, show v s₁ = umid by simpa [hw0, umid] using (hs₁ 0).symm]
    · rfl
    · obtain ⟨δ', hδ', _, hpos_r⟩ := deriv_sign_near_zero_pos
        ((hv_sol.hasDerivAt τ₀).sub_const umid) (by simp [hv_τ₀]) (hdv_pos τ₀ le_rfl)
      let ε := min (s₁ - τ₀) (δ' / 2)
      have hp := hpos_r (τ₀ + ε) ⟨by linarith [lt_min (sub_pos.mpr hgt) (half_pos hδ')],
        by linarith [min_le_right (s₁ - τ₀) (δ' / 2)]⟩
      have hle_w := hw_le (τ₀ + ε - s₁) (by linarith [min_le_left (s₁ - τ₀) (δ' / 2)])
      rw [hs₁, sub_add_cancel] at hle_w; have hp' : 0 < v (τ₀ + ε) - (uₗ + uᵣ) / 2 := hp; linarith
  ext τ; simp [hs₁ τ, hs₁_eq]

private lemma underdamped_oscillatory_bistable {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ}
    {u : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc_pos : 0 ≤ c) (hc_lt : c < bistableCritDamping φ uᵣ)
    (hu : ODE.IsDampedSecondOrderSolution φ c u) (hbot : Tendsto u atBot (𝓝 uₗ))
    (htop : Tendsto u atTop (𝓝 uᵣ)) :
    ∀ T : ℝ, (∃ τ₁ > T, uᵣ < u τ₁) ∧ (∃ τ₂ > T, u τ₂ < uᵣ) := by
  obtain ⟨hrh, hL, _, _, _⟩ := h.elasticity_embedding
  have hsq : c ^ 2 < 4 * deriv φ uᵣ :=
    sq_bistableCritDamping h ▸ (sq_lt_sq₀ hc_pos (bistableCritDamping_pos h).le).mpr hc_lt
  have hα : |saddleAlphaRight (phiStress φ uₗ uᵣ) uᵣ (phiSpeed φ uᵣ)| = deriv φ uᵣ := by
    rw [saddleAlphaRight_apply, deriv_phiStress (differentiableAt_of_deriv_ne_zero
      h.deriv_right_pos.ne'), abs_of_neg (by linarith [h.deriv_right_pos])]; ring
  exact oscillatory_tail_of_underdamped_twoShock hU_open (hU_sub ⟨h.lt_mid.le, h.lt_barrier.le⟩)
    (contDiffOn_phiStress uₗ uᵣ hφ) h.lt_mid hrh hL (hα ▸ hsq)
    (by rwa [twForce_phiStress h.left_zero]) hbot htop

private lemma exists_crit_after {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ} {u : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc_pos : 0 ≤ c) (hc_lt : c < bistableCritDamping φ uᵣ)
    (hu : ODE.IsDampedSecondOrderSolution φ c u) (hbot : Tendsto u atBot (𝓝 uₗ))
    (htop : Tendsto u atTop (𝓝 uᵣ)) (t₀ : ℝ) : ∃ τ > t₀, deriv u τ = 0 := by
  by_contra hno; push Not at hno
  have hosc := underdamped_oscillatory_bistable hU_open hU_sub hφ h hc_pos hc_lt hu hbot htop
  rcases lt_or_gt_of_ne (hno (t₀ + 1) (by linarith)) with hn0 | hp0
  · have hn : ∀ t ≥ t₀ + 1, deriv u t < 0 := fun t ht ↦ by_contra fun hge ↦ by
      obtain ⟨ξ, hξ, h0⟩ := intermediate_value_Icc ht hu.continuous_deriv.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv u (t₀ + 1)) (deriv u t) from ⟨hn0.le, not_lt.mp hge⟩)
      exact hno ξ (by linarith [hξ.1]) h0
    have ha := strictAntiOn_of_deriv_neg (convex_Ici (t₀ + 1)) hu.continuous.continuousOn
      fun t ht ↦ hn t (by rw [interior_Ici] at ht; exact ht.le)
    obtain ⟨τ₂, hτ₂, _⟩ := (hosc (t₀ + 1)).2; obtain ⟨τ₁, hτ₁, _⟩ := (hosc τ₂).1
    linarith [ha hτ₂.le (hτ₂.le.trans hτ₁.le) hτ₁]
  · have hp : ∀ t ≥ t₀ + 1, 0 < deriv u t := fun t ht ↦ by_contra fun hle ↦ by
      obtain ⟨ξ, hξ, h0⟩ := intermediate_value_Icc' ht hu.continuous_deriv.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv u t) (deriv u (t₀ + 1)) from ⟨not_lt.mp hle, hp0.le⟩)
      exact hno ξ (by linarith [hξ.1]) h0
    have hm := strictMonoOn_of_deriv_pos (convex_Ici (t₀ + 1)) hu.continuous.continuousOn
      fun t ht ↦ hp t (by rw [interior_Ici] at ht; exact ht.le)
    obtain ⟨τ₁, hτ₁, _⟩ := (hosc (t₀ + 1)).1; obtain ⟨τ₂, hτ₂, _⟩ := (hosc τ₁).2
    linarith [hm hτ₁.le (hτ₁.le.trans hτ₂.le) hτ₂]

/-- **Unique first-maximum-normalized bistable heteroclinic** (`0 < c < c*`). -/
theorem exists_unique_firstMax_bistable_heteroclinic {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : c ∈ Ioo 0 (bistableCritDamping φ uᵣ)) :
    ∃! u : ℝ → ℝ, ODE.IsDampedSecondOrderSolution φ c u ∧
      (∀ τ, u τ ∈ Ioo uₗ u_s) ∧ Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
      deriv u 0 = 0 ∧ u 0 ∈ Ioo uᵣ u_s ∧ (∀ τ < 0, 0 < deriv u τ) := by
  obtain ⟨v, hv_sol, hv_Ioo, hv_bot, hv_top, _, _, _, _, huniq⟩ :=
    exists_unique_bistable_heteroclinic hU_open hU_sub hφ h hc.1
  obtain ⟨τ₁, _, hτ₁⟩ := (underdamped_oscillatory_bistable hU_open hU_sub hφ h hc.1.le hc.2 hv_sol
    hv_bot hv_top 0).1
  obtain ⟨τ_r, hv_τ_r, hlt_r⟩ := exists_first_hit hv_sol.continuous hv_bot h.lt_mid ⟨τ₁, hτ₁.le⟩
  have hdv_pos_r :=
    deriv_pos_on_Iic_of_le_right hU_open hU_sub hφ h hc.1 hv_sol hv_Ioo hv_bot hv_top hlt_r
  let Sc : Set ℝ := {τ : ℝ | τ_r ≤ τ ∧ deriv v τ = 0}
  obtain ⟨τ_c, hτ_c_gt, hτ_c_d⟩ :=
    exists_crit_after hU_open hU_sub hφ h hc.1.le hc.2 hv_sol hv_bot hv_top τ_r
  have hSc_bdd : BddBelow Sc := ⟨τ_r, fun _ hτ ↦ hτ.1⟩; let τ₀ := sInf Sc
  obtain ⟨hτ₀_ge, hτ₀_d⟩ : τ_r ≤ τ₀ ∧ deriv v τ₀ = 0 :=
    (isClosed_Ici.inter (isClosed_eq hv_sol.continuous_deriv continuous_const)).csInf_mem
      ⟨τ_c, hτ_c_gt.le, hτ_c_d⟩ hSc_bdd
  have hτ₀_gt : τ_r < τ₀ := lt_of_le_of_ne hτ₀_ge fun e ↦ (hdv_pos_r τ_r le_rfl).ne' (e ▸ hτ₀_d)
  have hdv_pos_before : ∀ t < τ₀, 0 < deriv v t := fun t ht ↦
    (le_or_gt t τ_r).elim (hdv_pos_r t) fun hgt ↦ by_contra fun hnp ↦ by
      obtain ⟨ξ, hξ, h0⟩ := intermediate_value_Icc' hgt.le hv_sol.continuous_deriv.continuousOn
        ⟨not_lt.mp hnp, (hdv_pos_r τ_r le_rfl).le⟩
      exact (csInf_le hSc_bdd ⟨hξ.1, h0⟩).not_gt (hξ.2.trans_lt ht)
  have hv_τ₀_gt : uᵣ < v τ₀ := hv_τ_r ▸ strictMonoOn_of_deriv_pos (convex_Icc τ_r τ₀)
    hv_sol.continuous.continuousOn
    (fun t ht ↦ hdv_pos_before t (interior_Icc (a := τ_r) (b := τ₀) ▸ ht).2)
    (left_mem_Icc.mpr hτ₀_gt.le) (right_mem_Icc.mpr hτ₀_gt.le) hτ₀_gt
  have hdu := deriv_translate_eq hv_sol.differentiable τ₀
  refine ⟨fun τ ↦ v (τ + τ₀), ⟨hv_sol.translate τ₀, fun τ ↦ hv_Ioo (τ + τ₀),
    hv_bot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    hv_top.comp (tendsto_id.atTop_add tendsto_const_nhds),
    by rw [hdu]; simpa using hτ₀_d, ⟨by simpa using hv_τ₀_gt, by simpa using (hv_Ioo τ₀).2⟩,
    fun τ hτ ↦ by rw [hdu]; exact hdv_pos_before (τ + τ₀) (by linarith)⟩, ?_⟩
  rintro w ⟨hw_sol, hw_Ioo, hw_bot, hw_top, hdw0, _, hdw_pos⟩
  obtain ⟨s₁, hs₁, _⟩ := huniq w hw_sol (fun τ ↦ Ioo_subset_Icc_self (hw_Ioo τ)) hw_bot hw_top
  have hdw : deriv w = fun τ ↦ deriv v (τ + s₁) :=
    (funext hs₁ : w = fun t ↦ v (t + s₁)) ▸ deriv_translate_eq hv_sol.differentiable s₁
  have hs₁_eq : s₁ = τ₀ := by
    rcases lt_trichotomy s₁ τ₀ with hlt | rfl | hgt
    · rw [hdw] at hdw0; simp only [zero_add] at hdw0; linarith [hdv_pos_before s₁ hlt]
    · rfl
    · have hp := hdw_pos (τ₀ - s₁) (by linarith)
      rw [hdw] at hp; simp only [sub_add_cancel] at hp; linarith [hτ₀_d]
  ext τ; simp [hs₁ τ, hs₁_eq]

/-- Next critical time `sInf {τ > t | deriv u τ = 0}` after `t`. -/
def nextCritTime (u : ℝ → ℝ) (t : ℝ) : ℝ := sInf {τ : ℝ | t < τ ∧ deriv u τ = 0}
theorem nextCritTime_def (u : ℝ → ℝ) (t : ℝ) :
    nextCritTime u t = sInf {τ : ℝ | t < τ ∧ deriv u τ = 0} := by rfl

private def bistableExtremaPair (u : ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 => let y := nextCritTime u (bistableExtremaPair u n).1; (nextCritTime u y, y)

/-- Consecutive local maxima `x₀ = 0 < x₁ < x₂ < ⋯`. -/
def bistableMaxSeq (u : ℝ → ℝ) (n : ℕ) : ℝ := (bistableExtremaPair u n).1
/-- Consecutive local minima `y₁ < y₂ < ⋯` (`y₀ = 0` dummy). -/
def bistableMinSeq (u : ℝ → ℝ) (n : ℕ) : ℝ := (bistableExtremaPair u n).2

@[simp] theorem bistableMaxSeq_zero (u : ℝ → ℝ) : bistableMaxSeq u 0 = 0 := by rfl
@[simp] theorem bistableMinSeq_zero (u : ℝ → ℝ) : bistableMinSeq u 0 = 0 := by rfl
@[simp] theorem bistableMinSeq_succ (u : ℝ → ℝ) (n : ℕ) :
    bistableMinSeq u (n + 1) = nextCritTime u (bistableMaxSeq u n) := by rfl
@[simp] theorem bistableMaxSeq_succ (u : ℝ → ℝ) (n : ℕ) :
    bistableMaxSeq u (n + 1) = nextCritTime u (bistableMinSeq u (n + 1)) := by rfl

private lemma nextCritTime_step {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c t₀ sgn : ℝ} {u : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : c ∈ Ioo 0 (bistableCritDamping φ uᵣ))
    (hu : ODE.IsDampedSecondOrderSolution φ c u) (hu_mem : ∀ τ, u τ ∈ Ioo uₗ u_s)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ))
    (hsgn : sgn ≠ 0) (hd0 : deriv u t₀ = 0) (hdd0 : 0 < sgn * (-c * deriv u t₀ - φ (u t₀))) :
    t₀ < nextCritTime u t₀ ∧ deriv u (nextCritTime u t₀) = 0 ∧
      sgn * deriv (deriv u) (nextCritTime u t₀) < 0 ∧
      (∀ τ ∈ Ioo t₀ (nextCritTime u t₀), 0 < sgn * deriv u τ) := by
  obtain ⟨δ, _, _, hpos_δ⟩ := deriv_sign_near_zero_pos
    ((hu.hasDerivAt_deriv t₀).const_mul sgn) (by simp [hd0]) hdd0
  let S : Set ℝ := {τ : ℝ | t₀ < τ ∧ deriv u τ = 0}
  obtain ⟨τ_c, hτ_c_gt, hτ_c_d⟩ :=
    exists_crit_after hU_open hU_sub hφ h hc.1.le hc.2 hu hbot htop t₀
  have hS_ge : ∀ τ ∈ S, t₀ + δ ≤ τ := fun τ hτ ↦ not_lt.mp fun hlt ↦ by
    have hp := hpos_δ τ ⟨hτ.1, hlt⟩; rw [hτ.2, mul_zero] at hp; exact lt_irrefl 0 hp
  have hS_bdd : BddBelow S := ⟨t₀ + δ, hS_ge⟩
  have hS_closed : IsClosed S := by
    rw [show S = {τ : ℝ | t₀ + δ ≤ τ ∧ deriv u τ = 0} from
      Set.ext fun τ ↦ ⟨fun hτ ↦ ⟨hS_ge τ hτ, hτ.2⟩, fun hτ ↦ ⟨by linarith [hτ.1], hτ.2⟩⟩]
    exact isClosed_Ici.inter (isClosed_eq hu.continuous_deriv continuous_const)
  have ht1_mem : nextCritTime u t₀ ∈ S := by
    rw [nextCritTime_def]; exact hS_closed.csInf_mem ⟨τ_c, hτ_c_gt, hτ_c_d⟩ hS_bdd
  have hpos_Ioo : ∀ τ ∈ Ioo t₀ (nextCritTime u t₀), 0 < sgn * deriv u τ := fun τ hτ ↦
    (lt_or_ge τ (t₀ + δ)).elim (fun hlt ↦ hpos_δ τ ⟨hτ.1, hlt⟩) fun _ ↦ by_contra fun hnp ↦ by
      obtain ⟨ξ, hξ, h0⟩ := intermediate_value_Icc' (by linarith : t₀ + δ / 2 ≤ τ)
        (continuous_const.mul hu.continuous_deriv).continuousOn
        ⟨not_lt.mp hnp, (hpos_δ (t₀ + δ / 2) ⟨by linarith, by linarith⟩).le⟩
      rw [nextCritTime_def] at hτ
      exact (csInf_le hS_bdd ⟨by linarith [hξ.1], (mul_eq_zero.mp h0).resolve_left hsgn⟩).not_gt
        (hξ.2.trans_lt hτ.2)
  obtain ⟨_, hcases⟩ :=
    bistable_heteroclinic_crit_dichotomy hU_open hU_sub hφ h hu hu_mem hbot ht1_mem.2
  have hdd_ne := hcases.elim (fun hc1 ↦ hc1.2.ne) (fun hc2 ↦ hc2.2.ne')
  refine ⟨ht1_mem.1, ht1_mem.2, by_contra fun hge ↦ ?_, hpos_Ioo⟩; push Not at hge
  obtain ⟨δ', _, hneg_left, _⟩ := deriv_sign_near_zero_pos
    ((hu.hasDerivAt_deriv (nextCritTime u t₀)).const_mul sgn) (by simp [ht1_mem.2])
    (by rw [← hu.deriv_deriv_eq]; exact lt_of_le_of_ne hge (mul_ne_zero hsgn hdd_ne).symm)
  let m := (t₀ + nextCritTime u t₀) / 2; let l := nextCritTime u t₀ - δ' / 2; let ξ := max m l
  have hξ_lt : ξ < nextCritTime u t₀ :=
    max_lt (by dsimp [m]; linarith [ht1_mem.1]) (by dsimp [l]; linarith)
  have hm_le : m ≤ ξ := le_max_left m l; have hl_le : l ≤ ξ := le_max_right m l
  dsimp [m, l] at hm_le hl_le
  linarith [hneg_left ξ ⟨by linarith, hξ_lt⟩, hpos_Ioo ξ ⟨by linarith [ht1_mem.1], hξ_lt⟩]

/-- Complete alternating-extrema properties of `bistableMaxSeq` and `bistableMinSeq`. -/
theorem bistableExtrema_properties {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ} {u_c : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : c ∈ Ioo 0 (bistableCritDamping φ uᵣ))
    (hu : ODE.IsDampedSecondOrderSolution φ c u_c) (hu_mem : ∀ τ, u_c τ ∈ Ioo uₗ u_s)
    (hbot : Tendsto u_c atBot (𝓝 uₗ)) (htop : Tendsto u_c atTop (𝓝 uᵣ))
    (hd0 : deriv u_c 0 = 0) (hu0 : u_c 0 ∈ Ioo uᵣ u_s) :
    (∀ n : ℕ,
      bistableMaxSeq u_c n < bistableMinSeq u_c (n + 1) ∧
      bistableMinSeq u_c (n + 1) < bistableMaxSeq u_c (n + 1) ∧
      deriv u_c (bistableMaxSeq u_c n) = 0 ∧ u_c (bistableMaxSeq u_c n) ∈ Ioo uᵣ u_s ∧
      deriv u_c (bistableMinSeq u_c (n + 1)) = 0 ∧ u_c (bistableMinSeq u_c (n + 1)) ∈ Ioo uₗ uᵣ ∧
      (∀ τ ∈ Ioo (bistableMaxSeq u_c n) (bistableMinSeq u_c (n + 1)), deriv u_c τ < 0) ∧
      (∀ τ ∈ Ioo (bistableMinSeq u_c (n + 1)) (bistableMaxSeq u_c (n + 1)), 0 < deriv u_c τ)) ∧
      StrictMono (bistableMaxSeq u_c) ∧ StrictMono (fun n ↦ bistableMinSeq u_c (n + 1)) ∧
      Tendsto (bistableMaxSeq u_c) atTop atTop ∧ Tendsto (bistableMinSeq u_c) atTop atTop := by
  have step_max : ∀ t₀, deriv u_c t₀ = 0 → u_c t₀ ∈ Ioo uᵣ u_s →
      t₀ < nextCritTime u_c t₀ ∧ deriv u_c (nextCritTime u_c t₀) = 0 ∧
        u_c (nextCritTime u_c t₀) ∈ Ioo uₗ uᵣ ∧
        (∀ τ ∈ Ioo t₀ (nextCritTime u_c t₀), deriv u_c τ < 0) := fun t₀ hdt hut ↦ by
    obtain ⟨hlt, hd1, _, hpos⟩ := nextCritTime_step hU_open hU_sub hφ h hc hu hu_mem hbot htop
      (by norm_num : (-1 : ℝ) ≠ 0) hdt (by rw [hdt]; linarith [h.pos_on_Ioc _ ⟨hut.1, hut.2.le⟩])
    obtain ⟨_, hc1⟩ := bistable_heteroclinic_crit_dichotomy hU_open hU_sub hφ h hu hu_mem hbot hd1
    exact ⟨hlt, hd1, hc1.elim (fun h1 ↦ by linarith [h1.2]) (·.1),
      fun τ hτ ↦ by linarith [hpos τ hτ]⟩
  have step_min : ∀ t₀, deriv u_c t₀ = 0 → u_c t₀ ∈ Ioo uₗ uᵣ →
      t₀ < nextCritTime u_c t₀ ∧ deriv u_c (nextCritTime u_c t₀) = 0 ∧
        u_c (nextCritTime u_c t₀) ∈ Ioo uᵣ u_s ∧
        (∀ τ ∈ Ioo t₀ (nextCritTime u_c t₀), 0 < deriv u_c τ) := fun t₀ hdt hut ↦ by
    obtain ⟨hlt, hd1, _, hpos⟩ := nextCritTime_step hU_open hU_sub hφ h hc hu hu_mem hbot htop
      one_ne_zero hdt (by rw [hdt]; linarith [h.neg_on_Ioo _ hut])
    obtain ⟨_, hc1⟩ := bistable_heteroclinic_crit_dichotomy hU_open hU_sub hφ h hu hu_mem hbot hd1
    exact ⟨hlt, hd1, hc1.elim (·.1) (fun h2 ↦ by linarith [h2.2]),
      fun τ hτ ↦ by linarith [hpos τ hτ]⟩
  have hmax : ∀ n : ℕ, deriv u_c (bistableMaxSeq u_c n) = 0 ∧
      u_c (bistableMaxSeq u_c n) ∈ Ioo uᵣ u_s := fun n ↦ by
    induction n with
    | zero => simp [hd0, hu0]
    | succ _ ih =>
      obtain ⟨_, hdy, huy, _⟩ := step_max _ ih.1 ih.2
      obtain ⟨_, hdx, hux, _⟩ := step_min _ hdy huy; simp [hdx, hux]
  have hall : ∀ n : ℕ, bistableMaxSeq u_c n < bistableMinSeq u_c (n + 1) ∧
      bistableMinSeq u_c (n + 1) < bistableMaxSeq u_c (n + 1) ∧
      deriv u_c (bistableMaxSeq u_c n) = 0 ∧ u_c (bistableMaxSeq u_c n) ∈ Ioo uᵣ u_s ∧
      deriv u_c (bistableMinSeq u_c (n + 1)) = 0 ∧ u_c (bistableMinSeq u_c (n + 1)) ∈ Ioo uₗ uᵣ ∧
      (∀ τ ∈ Ioo (bistableMaxSeq u_c n) (bistableMinSeq u_c (n + 1)), deriv u_c τ < 0) ∧
      (∀ τ ∈ Ioo (bistableMinSeq u_c (n + 1)) (bistableMaxSeq u_c (n + 1)), 0 < deriv u_c τ) :=
    fun n ↦ by
      obtain ⟨hdx, hux⟩ := hmax n; obtain ⟨hlt1, hdy, huy, hneg⟩ := step_max _ hdx hux
      obtain ⟨hlt2, _, _, hpos⟩ := step_min _ hdy huy
      exact ⟨hlt1, hlt2, hdx, hux, hdy, huy, hneg, hpos⟩
  have hmono_x := strictMono_nat_of_lt_succ fun n ↦ (hall n).1.trans (hall n).2.1
  have htop_x : Tendsto (bistableMaxSeq u_c) atTop atTop :=
    hmono_x.monotone.tendsto_atTop_atTop_iff.mpr fun B ↦ by_contra fun hbdd ↦ by
      push Not at hbdd
      have hlim_x := tendsto_atTop_ciSup hmono_x.monotone
        ⟨B, by rintro _ ⟨n, rfl⟩; exact (hbdd n).le⟩
      have hlim_y := tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_x
        (hlim_x.comp (tendsto_add_atTop_nat 1)) (fun n ↦ (hall n).1.le) (fun n ↦ (hall n).2.1.le)
      have hdL := tendsto_nhds_unique (hu.continuous_deriv.continuousAt.tendsto.comp hlim_x)
        (tendsto_const_nhds.congr fun n ↦ ((hall n).2.2.1).symm)
      exact (bistable_heteroclinic_crit_dichotomy hU_open hU_sub hφ h hu hu_mem hbot hdL).1
        (le_antisymm (le_of_tendsto (hu.continuous.continuousAt.tendsto.comp hlim_y)
          (Eventually.of_forall fun n ↦ (hall n).2.2.2.2.2.1.2.le))
          (ge_of_tendsto (hu.continuous.continuousAt.tendsto.comp hlim_x)
            (Eventually.of_forall fun n ↦ (hall n).2.2.2.1.1.le)))
  exact ⟨hall, hmono_x, strictMono_nat_of_lt_succ fun n ↦ (hall n).2.1.trans (hall (n + 1)).1,
    htop_x, by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact tendsto_atTop_mono (fun n ↦ (hall n).1.le) htop_x⟩

/-! ### 3. Far-Field Energy Drop `\eqref{ECInf}` & Gronwall Bounds `\eqref{Gr}`, `\eqref{GrEx}` -/

/-- **Far-field energy dissipation identity `\eqref{ECInf}`**. -/
theorem bistableEnergy_drop_from_atBot {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ} {u_c : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c)
    (hu : ODE.IsDampedSecondOrderSolution φ c u_c) (hu_mem : ∀ τ, u_c τ ∈ Icc uₗ u_s)
    (hbot : Tendsto u_c atBot (𝓝 uₗ)) (htop : Tendsto u_c atTop (𝓝 uᵣ))
    (hd0 : deriv u_c 0 = 0) :
    Tendsto (fun R ↦ c * ∫ t in (-R)..0, (deriv u_c t) ^ 2) atTop
      (𝓝 (bistableMaxEnergy φ uₗ uᵣ - bistableEnergy φ uᵣ (u_c 0) 0)) := by
  obtain ⟨_, _, _, _, _, _, hE_bot, _⟩ :=
    bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ h hc hu hu_mem hbot htop
  refine ((hE_bot.comp tendsto_neg_atTop_atBot).sub tendsto_const_nhds).congr'
    (eventually_ge_atTop (0 : ℝ) |>.mono fun R _ ↦ ?_)
  have hsub := bistableEnergy_sub_eq_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
    (hu.on (uIcc (-R) 0)) (fun t _ ↦ hu_mem t)
  rw [hd0] at hsub; dsimp only [Function.comp_def]; linarith

private lemma bistable_gronwall_core {φ φ_ext : ℝ → ℝ} {uₗ u_s c τ₀ a b M : ℝ}
    {K : ℝ≥0} {u_c u_0 : ℝ → ℝ} (hlip : LipschitzWith K φ_ext)
    (heq : ∀ u ∈ Icc uₗ u_s, φ_ext u = φ u) (hτ₀ : τ₀ ∈ Icc a b)
    (huc : ODE.IsDampedSecondOrderSolutionOn φ c u_c (Icc a b))
    (hu0 : ODE.IsDampedSecondOrderSolutionOn φ 0 u_0 (Icc a b))
    (huc_mem : ∀ t ∈ Icc a b, u_c t ∈ Icc uₗ u_s) (hu0_mem : ∀ t ∈ Icc a b, u_0 t ∈ Icc uₗ u_s)
    (h0 : u_c τ₀ = u_0 τ₀) (h1 : deriv u_c τ₀ = deriv u_0 τ₀)
    (hM : ∀ s ∈ Icc a b, |deriv u_c s| ≤ M) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    |u_c τ - u_0 τ| + |deriv u_c τ - deriv u_0 τ| ≤
      2 * gronwallBound 0 (max 1 (K : ℝ)) (|c| * M) |τ - τ₀| := by
  have hgr := ODE.dist_pair_le_gronwallBound_of_isDampedSecondOrderSolution hlip hτ₀
    (fun s hs ↦ ⟨(huc s hs).1, by rw [heq _ (huc_mem s hs)]; exact (huc s hs).2⟩)
    (fun s hs ↦ ⟨(hu0 s hs).1, by rw [heq _ (hu0_mem s hs)]; exact (hu0 s hs).2⟩) hM τ hτ
  rw [show ‖(u_0 τ₀ - u_c τ₀, deriv u_0 τ₀ - deriv u_c τ₀)‖ = 0 by simp [h0, h1],
    abs_zero, zero_add, zero_sub, abs_neg] at hgr
  have hsum : |u_c τ - u_0 τ| + |deriv u_c τ - deriv u_0 τ| ≤
      2 * ‖(u_0 τ - u_c τ, deriv u_0 τ - deriv u_c τ)‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_sub_comm (u_0 τ), abs_sub_comm (deriv u_0 τ)]
    linarith [le_max_left |u_c τ - u_0 τ| |deriv u_c τ - deriv u_0 τ|,
      le_max_right |u_c τ - u_0 τ| |deriv u_c τ - deriv u_0 τ|]
  exact hsum.trans (mul_le_mul_of_nonneg_left hgr zero_le_two)

/-- **Finite-horizon Gronwall comparison `\eqref{Gr}`**. -/
theorem gronwall_damped_vs_conservative {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K_T > 0, ∃ Kbar_T > 0, ∀ {c τ₀ : ℝ} {u_c u_0 : ℝ → ℝ},
      ODE.IsDampedSecondOrderSolutionOn φ c u_c (Icc (τ₀ - T) (τ₀ + T)) →
      ODE.IsDampedSecondOrderSolutionOn φ 0 u_0 (Icc (τ₀ - T) (τ₀ + T)) →
      (∀ t ∈ Icc (τ₀ - T) (τ₀ + T), u_c t ∈ Icc uₗ u_s) →
      (∀ t ∈ Icc (τ₀ - T) (τ₀ + T), u_0 t ∈ Icc uₗ u_s) →
      u_c τ₀ = u_0 τ₀ → deriv u_c τ₀ = deriv u_0 τ₀ →
      ∀ τ ∈ Icc (τ₀ - T) (τ₀ + T),
        |deriv u_c τ - deriv u_0 τ| + |u_c τ - u_0 τ| ≤
          |c| * K_T * sSup ((fun ζ ↦ |deriv u_c ζ|) '' Icc (τ₀ - T) (τ₀ + T)) ∧
        ((∀ t ∈ Icc (τ₀ - T) (τ₀ + T),
            bistableEnergy φ uᵣ (u_c t) (deriv u_c t) ≤ bistableMaxEnergy φ uₗ uᵣ) →
          |deriv u_c τ - deriv u_0 τ| + |u_c τ - u_0 τ| ≤ |c| * Kbar_T) := by
  obtain ⟨φ_ext, K, hlip, heq⟩ := exists_clamped_lip h.lt_outer.le hU_open hU_sub hφ
  let L := max 1 (K : ℝ); have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_T := 2 * (Real.exp (L * T) - 1) / L + 1
  have hKT : 0 < K_T := by
    have : 1 ≤ Real.exp (L * T) := Real.one_le_exp (mul_nonneg hL.le hT); dsimp [K_T]; positivity
  have hEmax := bistableMaxEnergy_pos h (hφ.continuousOn.mono hU_sub)
  refine ⟨K_T, hKT, K_T * Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ),
    mul_pos hKT (Real.sqrt_pos.mpr (by positivity)),
    fun {c τ₀ u_c u_0} huc hu0 huc_m hu0_m h0 h1 τ hτ ↦ ?_⟩
  let I := Icc (τ₀ - T) (τ₀ + T); have hτ₀_I : τ₀ ∈ I := ⟨by linarith, by linarith⟩
  have hbdd : BddAbove ((fun ζ ↦ |deriv u_c ζ|) '' I) :=
    (isCompact_Icc.image_of_continuousOn fun ζ hζ ↦
      continuous_abs.continuousAt.comp_continuousWithinAt
        (huc ζ hζ).2.continuousAt.continuousWithinAt).bddAbove
  let M_w := sSup ((fun ζ ↦ |deriv u_c ζ|) '' I)
  have hMw : ∀ ζ ∈ I, |deriv u_c ζ| ≤ M_w := fun ζ hζ ↦ le_csSup hbdd ⟨ζ, hζ, rfl⟩
  have hMw_nn : 0 ≤ M_w := (abs_nonneg _).trans (hMw τ₀ hτ₀_I)
  have hmono : gronwallBound 0 L (|c| * M_w) |τ - τ₀| ≤
      |c| * M_w * ((Real.exp (L * T) - 1) / L) :=
    (gronwallBound_mono (le_rfl : (0 : ℝ) ≤ 0) (mul_nonneg (abs_nonneg c) hMw_nn) hL.le
      (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ : |τ - τ₀| ≤ T)).trans_eq
        (by rw [congrFun (gronwallBound_of_K_ne_0 hL.ne') T]; ring)
  have hmain : |deriv u_c τ - deriv u_0 τ| + |u_c τ - u_0 τ| ≤ |c| * K_T * M_w := by
    rw [add_comm]
    refine ((bistable_gronwall_core hlip heq hτ₀_I huc hu0 huc_m hu0_m h0 h1 hMw hτ).trans
      (mul_le_mul_of_nonneg_left hmono zero_le_two)).trans ?_
    rw [show 2 * (|c| * M_w * ((Real.exp (L * T) - 1) / L)) =
      |c| * (2 * (Real.exp (L * T) - 1) / L) * M_w by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by dsimp [K_T]; linarith) (abs_nonneg c)) hMw_nn
  refine ⟨hmain, fun hE_le ↦ ?_⟩
  have hMw_le : M_w ≤ Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ) := by
    refine csSup_le ⟨|deriv u_c τ₀|, τ₀, hτ₀_I, rfl⟩ ?_; rintro _ ⟨ζ, hζ, rfl⟩
    have hΦ := bistablePotential_nonneg_of_mem_Icc h (hφ.continuousOn.mono hU_sub) (huc_m ζ hζ)
    have hEζ := hE_le ζ hζ; rw [bistableEnergy_apply] at hEζ
    dsimp only; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  exact (hmain.trans (mul_le_mul_of_nonneg_left hMw_le
    (mul_nonneg (abs_nonneg c) hKT.le))).trans_eq (by ring)

/-- **Exponential Gronwall comparison `\eqref{GrEx}`**. -/
theorem gronwall_small_energy_exp {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    ∃ L > 0, ∀ {c τ₀ : ℝ} {u_c u_0 : ℝ → ℝ}, 0 ≤ c →
      ODE.IsDampedSecondOrderSolutionOn φ c u_c (Ici τ₀) →
      ODE.IsDampedSecondOrderSolutionOn φ 0 u_0 (Ici τ₀) →
      (∀ t ≥ τ₀, u_c t ∈ Icc uₗ u_s) → (∀ t ≥ τ₀, u_0 t ∈ Icc uₗ u_s) →
      u_c τ₀ = u_0 τ₀ → deriv u_c τ₀ = deriv u_0 τ₀ → ∀ τ ≥ τ₀,
        |u_c τ - u_0 τ| + |deriv u_c τ - deriv u_0 τ| ≤
          c * Real.sqrt (bistableEnergy φ uᵣ (u_c τ₀) (deriv u_c τ₀)) *
            Real.exp (L * (τ - τ₀)) := by
  obtain ⟨φ_ext, K, hlip, heq⟩ := exists_clamped_lip h.lt_outer.le hU_open hU_sub hφ
  let K' : ℝ≥0 := K + 3; let L : ℝ := (K' : ℝ)
  have hL_ge3 : 3 ≤ L := by dsimp [L, K']; linarith [K.coe_nonneg]
  refine ⟨L, by linarith, fun {c τ₀ u_c u_0} hc huc hu0 huc_m hu0_m h0 h1 τ hτ ↦ ?_⟩
  let E₀ := bistableEnergy φ uᵣ (u_c τ₀) (deriv u_c τ₀)
  have hM : ∀ s ∈ Icc τ₀ τ, |deriv u_c s| ≤ Real.sqrt 2 * Real.sqrt E₀ := fun s hs ↦ by
    have hE := bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le
      h.lt_barrier.le hc hs.1 (huc.mono fun _ ht ↦ ht.1) (fun _ ht ↦ huc_m _ ht.1)
    have hΦ := bistablePotential_nonneg_of_mem_Icc h (hφ.continuousOn.mono hU_sub) (huc_m s hs.1)
    rw [bistableEnergy_apply] at hE; rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcore := bistable_gronwall_core (hlip.weaken (by simp [K'] : K ≤ K')) heq
    (left_mem_Icc.mpr hτ) (huc.mono fun _ ht ↦ ht.1) (hu0.mono fun _ ht ↦ ht.1)
    (fun _ ht ↦ huc_m _ ht.1) (fun _ ht ↦ hu0_m _ ht.1) h0 h1 hM (right_mem_Icc.mpr hτ)
  rw [show max (1 : ℝ) (K' : ℝ) = L from max_eq_right (by linarith), abs_of_nonneg hc,
    abs_of_nonneg (sub_nonneg.mpr hτ), gronwallBound_of_K_ne_0 (by linarith : L ≠ 0)] at hcore
  have h2s2 : 2 * Real.sqrt 2 ≤ L := ((sq_le_sq₀ (by positivity) (by positivity)).mp
    (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)).trans hL_ge3
  have hexp_nn : 0 ≤ Real.exp (L * (τ - τ₀)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr hτ)))
  calc |u_c τ - u_0 τ| + |deriv u_c τ - deriv u_0 τ|
      ≤ ((2 * Real.sqrt 2) / L) * (c * Real.sqrt E₀ * (Real.exp (L * (τ - τ₀)) - 1)) :=
        hcore.trans_eq (by ring)
    _ ≤ 1 * (c * Real.sqrt E₀ * (Real.exp (L * (τ - τ₀)) - 1)) :=
        mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr h2s2) (by positivity)
    _ ≤ c * Real.sqrt E₀ * Real.exp (L * (τ - τ₀)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc (Real.sqrt_nonneg _))

private lemma integral_sq_deriv_ge_div_sub {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (deriv u t) t) (hdu_cont : ContinuousOn (deriv u) (Icc a b)) :
    (u b - u a) ^ 2 / (b - a) ≤ ∫ t in a..b, (deriv u t) ^ 2 := by
  let A := (u b - u a) / (b - a); have hdu_u : ContinuousOn (deriv u) (uIcc a b) := by
    rwa [uIcc_of_le hab.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hu t (uIcc_of_le hab.le ▸ ht)) hdu_u.intervalIntegrable
  have hnn : 0 ≤ ∫ t in a..b, (deriv u t - A) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ ↦ sq_nonneg (deriv u t - A)
  have hi1 : IntervalIntegrable (fun t ↦ (deriv u t) ^ 2) volume a b :=
    (hdu_u.pow 2).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ 2 * A * deriv u t) volume a b :=
    (hdu_u.intervalIntegrable (μ := volume)).const_mul (2 * A)
  rw [show (fun t ↦ (deriv u t - A) ^ 2) = fun t ↦ (deriv u t) ^ 2 - 2 * A * deriv u t + A ^ 2 by
      funext _; ring, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hftc,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  have : 2 * A * (u b - u a) - (b - a) * A ^ 2 = (u b - u a) ^ 2 / (b - a) := by
    dsimp [A]; field_simp [(sub_pos.mpr hab).ne']; ring
  linarith

private lemma energy_drop_ge_of_subinterval {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ}
    {u_c : ℝ → ℝ} (a b : ℝ) (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c)
    (hu : ODE.IsDampedSecondOrderSolution φ c u_c) (hu_mem : ∀ τ, u_c τ ∈ Ioo uₗ u_s)
    (hbot : Tendsto u_c atBot (𝓝 uₗ)) (htop : Tendsto u_c atTop (𝓝 uᵣ))
    (hd0 : deriv u_c 0 = 0) (hb0 : b ≤ 0) :
    c * ∫ t in a..b, (deriv u_c t) ^ 2 ≤
      bistableMaxEnergy φ uₗ uᵣ - bistableEnergy φ uᵣ (u_c 0) 0 := by
  have hsq : Continuous (fun t ↦ (deriv u_c t) ^ 2) := hu.continuous_deriv.pow 2
  refine ge_of_tendsto (bistableEnergy_drop_from_atBot hU_open hU_sub hφ h hc hu
    (fun τ ↦ Ioo_subset_Icc_self (hu_mem τ)) hbot htop hd0)
    (eventually_ge_atTop (-a) |>.mono fun R _ ↦ ?_)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hsq.intervalIntegrable (μ := volume) (-R) a) (hsq.intervalIntegrable (μ := volume) a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hsq.intervalIntegrable (μ := volume) (-R) b) (hsq.intervalIntegrable (μ := volume) b 0)
  nlinarith [intervalIntegral.integral_nonneg (μ := volume) (a := -R) (b := a)
      (by linarith) fun t _ ↦ sq_nonneg (deriv u_c t),
    intervalIntegral.integral_nonneg (μ := volume) (a := b) (b := 0)
      hb0 fun t _ ↦ sq_nonneg (deriv u_c t)]

/-- **Initial first-maximum energy drop `\eqref{w2ineq}`**. -/
theorem firstMax_energy_zero_drop {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    (∃ κ_all > 0, ∀ {c : ℝ} {u_c : ℝ → ℝ}, c ∈ Ioo 0 (bistableCritDamping φ uᵣ) →
      ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo uₗ u_s) →
      Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
      deriv u_c 0 = 0 → u_c 0 ∈ Ioo uᵣ u_s → (∀ τ < 0, 0 < deriv u_c τ) →
      bistableEnergy φ uᵣ (u_c 0) 0 ≤ bistableMaxEnergy φ uₗ uᵣ - κ_all * c) ∧
    (∃ c₀ > 0, ∃ K > 0, ∀ {c : ℝ} {u_c : ℝ → ℝ},
      c ∈ Ioo 0 (min c₀ (bistableCritDamping φ uᵣ)) →
      ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo uₗ u_s) →
      Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
      deriv u_c 0 = 0 → u_c 0 ∈ Ioo uᵣ u_s → (∀ τ < 0, 0 < deriv u_c τ) →
      K ≤ ∫ t in (-1 : ℝ)..0, (deriv u_c t) ^ 2 ∧
        bistableEnergy φ uᵣ (u_c 0) 0 ≤ bistableMaxEnergy φ uₗ uᵣ - K * c) := by
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  have hEmax_pos := bistableMaxEnergy_pos h hφ_cont
  let M_v := Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ)
  let a₁ := (2 * uₗ + uᵣ) / 3; let a₂ := (uₗ + 2 * uᵣ) / 3
  have ha12 : a₁ < a₂ := by dsimp [a₁, a₂]; linarith [h.lt_mid]
  obtain ⟨u_min, hu_min, hmin_on⟩ := isCompact_Icc.exists_isMinOn ⟨a₁, left_mem_Icc.mpr ha12.le⟩
    (hφ_cont.neg.mono fun x hx ↦ ⟨by dsimp [a₁] at hx; linarith [hx.1, h.lt_mid],
      by dsimp [a₂] at hx; linarith [hx.2, h.lt_mid, h.lt_barrier]⟩)
  let m₀ := -φ u_min; have hm₀ : 0 < m₀ := neg_pos.mpr (h.neg_on_Ioo u_min
    ⟨by dsimp [a₁] at hu_min; linarith [hu_min.1, h.lt_mid],
     by dsimp [a₂] at hu_min; linarith [hu_min.2, h.lt_mid]⟩)
  let T_c := (M_v + bistableCritDamping φ uᵣ * (a₂ - a₁)) / m₀
  have hTc : 0 < T_c := div_pos (add_pos (Real.sqrt_pos.mpr (by positivity))
    (mul_pos (bistableCritDamping_pos h) (sub_pos.mpr ha12))) hm₀
  let κ_all := (a₂ - a₁) ^ 2 / T_c
  have hvel_ub : ∀ {c : ℝ} {u_c : ℝ → ℝ}, 0 < c → ODE.IsDampedSecondOrderSolution φ c u_c →
      (∀ τ, u_c τ ∈ Ioo uₗ u_s) → Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
      ∀ t, 0 ≤ deriv u_c t → deriv u_c t ≤ M_v := fun hc hu hu_m hbot htop t hdn ↦ by
    have hE := (bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ h hc hu
      (fun τ ↦ Ioo_subset_Icc_self (hu_m τ)) hbot htop).2.1 t
    have hΦ := bistablePotential_nonneg_of_mem_Icc h hφ_cont (Ioo_subset_Icc_self (hu_m t))
    rw [bistableEnergy_apply] at hE; rw [← Real.sqrt_sq hdn]; exact Real.sqrt_le_sqrt (by linarith)
  have hpart1 : ∀ {c : ℝ} {u_c : ℝ → ℝ}, c ∈ Ioo 0 (bistableCritDamping φ uᵣ) →
      ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo uₗ u_s) →
      Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
      deriv u_c 0 = 0 → u_c 0 ∈ Ioo uᵣ u_s → (∀ τ < 0, 0 < deriv u_c τ) →
      bistableEnergy φ uᵣ (u_c 0) 0 ≤ bistableMaxEnergy φ uₗ uᵣ - κ_all * c := by
    intro c u_c hc hu hu_m hbot htop hd0 hu0 hd_pos
    obtain ⟨T_lo, hT_lo⟩ := eventually_atBot.mp
      (hbot.eventually (Iio_mem_nhds (by dsimp [a₁]; linarith [h.lt_mid] : uₗ < a₁)))
    let T₀ := min T_lo (-1); have hT₀ : T₀ < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hmono : StrictMonoOn u_c (Icc T₀ 0) := strictMonoOn_of_deriv_pos (convex_Icc T₀ 0)
      hu.continuous.continuousOn fun t ht ↦ hd_pos t (interior_Icc (a := T₀) (b := 0) ▸ ht).2
    have hu0_gt : a₂ < u_c 0 := by dsimp [a₂]; linarith [h.lt_mid, hu0.1]
    obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Ioo hT₀.le hu.continuous.continuousOn
      ⟨hT_lo T₀ (min_le_left _ _), ha12.trans hu0_gt⟩
    obtain ⟨t₂, ht₂, ht₂_eq⟩ := intermediate_value_Ioo ht₁.2.le hu.continuous.continuousOn
      ⟨ht₁_eq.symm ▸ ha12, hu0_gt⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ deriv u_c t + c * u_c t)
      (fun t ↦ -φ (u_c t)) ht₂.1
      (hu.continuous_deriv.add (continuous_const.mul hu.continuous)).continuousOn
      fun t _ ↦ ((hu.hasDerivAt_deriv t).add ((hu.hasDerivAt t).const_mul c)).congr_deriv (by ring)
    have hφξ : m₀ ≤ -φ (u_c ξ) := hmin_on ⟨ht₁_eq ▸ hmono.monotoneOn ⟨ht₁.1.le, ht₁.2.le⟩
        ⟨ht₁.1.le.trans hξ.1.le, hξ.2.le.trans ht₂.2.le⟩ hξ.1.le,
      ht₂_eq ▸ hmono.monotoneOn ⟨ht₁.1.le.trans hξ.1.le, hξ.2.le.trans ht₂.2.le⟩
        ⟨ht₁.1.le.trans ht₂.1.le, ht₂.2.le⟩ hξ.2.le⟩
    have ht12_le : t₂ - t₁ ≤ T_c := by
      rw [hslope, le_div_iff₀ (sub_pos.mpr ht₂.1)] at hφξ; rw [le_div_iff₀ hm₀, ht₁_eq, ht₂_eq] at *
      nlinarith [hvel_ub hc.1 hu hu_m hbot htop t₂ (hd_pos t₂ ht₂.2).le, hd_pos t₁ ht₁.2,
        hc.2, sub_pos.mpr ha12]
    have hint_ge := (show κ_all ≤ (u_c t₂ - u_c t₁) ^ 2 / (t₂ - t₁) by
      rw [ht₁_eq, ht₂_eq]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr ht₂.1) ht12_le
      ).trans (integral_sq_deriv_ge_div_sub ht₂.1 (fun t _ ↦ hu.hasDerivAt t)
        hu.continuous_deriv.continuousOn)
    nlinarith [energy_drop_ge_of_subinterval t₁ t₂ hU_open hU_sub hφ h hc.1 hu hu_m hbot htop
      hd0 ht₂.2.le, hc.1]
  obtain ⟨M_φ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  let M_φ' := max M_φ 1; have hMφ' : 0 < M_φ' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let E_mid := bistableMaxEnergy φ uₗ uᵣ / 2; let δ_u := min (E_mid / M_φ') ((u_s - uᵣ) / 2)
  let u_mid := uᵣ + δ_u; let u_half := uᵣ + δ_u / 2
  have hδu : 0 < δ_u :=
    lt_min (div_pos (half_pos hEmax_pos) hMφ') (half_pos (sub_pos.mpr h.lt_barrier))
  have huh_lt : u_half < u_mid := by dsimp [u_half, u_mid]; linarith
  have hum_lt : u_mid < u_s := by
    dsimp [u_mid, δ_u]; linarith [min_le_right (E_mid / M_φ') ((u_s - uᵣ) / 2), h.lt_barrier]
  obtain ⟨v_min, hv_min, hv_min_on⟩ := isCompact_Icc.exists_isMinOn
    ⟨u_half, left_mem_Icc.mpr (huh_lt.le.trans hum_lt.le)⟩
    (hφ_cont.mono (Icc_subset_Icc (by dsimp [u_half]; linarith [h.lt_mid]) le_rfl))
  let m_r := φ v_min; have hmr : 0 < m_r :=
    h.pos_on_Ioc v_min ⟨by dsimp [u_half] at hv_min; linarith [hv_min.1], hv_min.2⟩
  let C_drop := M_v * (u_s - uₗ)
  have hCdrop : 0 < C_drop := mul_pos (Real.sqrt_pos.mpr (by positivity)) (sub_pos.mpr h.lt_outer)
  let c₀ := E_mid / (2 * C_drop); let K := min ((u_mid - u_half) ^ 2) (m_r ^ 2 / 3)
  refine ⟨⟨κ_all, div_pos (sq_pos_of_pos (sub_pos.mpr ha12)) hTc, hpart1⟩,
    c₀, div_pos (half_pos hEmax_pos) (by positivity), K,
    lt_min (sq_pos_of_pos (sub_pos.mpr huh_lt)) (by positivity),
    fun {c u_c} hc hu hu_m hbot htop hd0 hu0 hd_pos ↦ ?_⟩
  have hE0_ge : E_mid ≤ bistablePotential φ uᵣ (u_c 0) := by
    have hdrop_le : bistableMaxEnergy φ uₗ uᵣ - bistableEnergy φ uᵣ (u_c 0) 0 ≤ c * C_drop := by
      refine le_of_tendsto (bistableEnergy_drop_from_atBot hU_open hU_sub hφ h hc.1 hu
        (fun τ ↦ Ioo_subset_Icc_self (hu_m τ)) hbot htop hd0)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun R _ ↦ ?_)
      have h1 := intervalIntegral.integral_mono_on (by linarith : -R ≤ 0)
        ((hu.continuous_deriv.pow 2).intervalIntegrable (μ := volume) (-R) 0)
        ((hu.continuous_deriv.intervalIntegrable (μ := volume) (-R) 0).const_mul M_v) fun t ht ↦ by
          have hdn : 0 ≤ deriv u_c t := (eq_or_lt_of_le ht.2).elim (fun e ↦ by rw [e, hd0])
            (fun hlt ↦ (hd_pos t hlt).le)
          have hdu_le := hvel_ub hc.1 hu hu_m hbot htop t hdn
          change (deriv u_c t) ^ 2 ≤ M_v * deriv u_c t; nlinarith
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hu.hasDerivAt t) (hu.continuous_deriv.intervalIntegrable (-R) 0)] at h1
      exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
        (by linarith [(hu_m 0).2, (hu_m (-R)).1]) (Real.sqrt_nonneg _))) hc.1.le
    rw [bistableEnergy_apply] at hdrop_le
    have hmul := (mul_le_mul_of_nonneg_right (hc.2.trans_le (min_le_left _ _)).le
      hCdrop.le).trans_eq (by dsimp [c₀]; field_simp [hCdrop.ne'] : c₀ * C_drop = E_mid / 2)
    dsimp [E_mid] at *; linarith
  have hu0_ge : u_mid ≤ u_c 0 := by
    have hφi : IntervalIntegrable φ volume uᵣ (u_c 0) :=
      (hφ_cont.mono (by rw [uIcc_of_le hu0.1.le]; exact Icc_subset_Icc h.lt_mid.le hu0.2.le)
        ).intervalIntegrable (μ := volume)
    have h1 := intervalIntegral.integral_mono_on hu0.1.le hφi intervalIntegrable_const
      fun t ht ↦ (le_abs_self (φ t)).trans ((by
        simpa [Real.norm_eq_abs] using hMφ t ⟨h.lt_mid.le.trans ht.1, ht.2.trans hu0.2.le⟩ :
          |φ t| ≤ M_φ).trans (le_max_left M_φ 1))
    rw [intervalIntegral.integral_const, smul_eq_mul, ← bistablePotential_apply] at h1
    have hdiv : E_mid / M_φ' ≤ u_c 0 - uᵣ := (div_le_iff₀ hMφ').mpr (by nlinarith)
    dsimp [u_mid, δ_u]; linarith [min_le_left (E_mid / M_φ') ((u_s - uᵣ) / 2)]
  have hint_unit : K ≤ ∫ t in (-1 : ℝ)..0, (deriv u_c t) ^ 2 := by
    by_cases hcross : u_c (-1) ≤ u_half
    · have hge := integral_sq_deriv_ge_div_sub (by norm_num : (-1 : ℝ) < 0)
        (fun t _ ↦ hu.hasDerivAt t) hu.continuous_deriv.continuousOn
      rw [show (0 : ℝ) - (-1) = 1 by norm_num, div_one] at hge
      exact (min_le_left _ _).trans (((sq_le_sq₀ (sub_nonneg.mpr huh_lt.le) (by linarith)).mpr
        (by linarith)).trans hge)
    · push Not at hcross
      have hmono_u := monotoneOn_of_deriv_nonneg (convex_Icc (-1) 0) hu.continuous.continuousOn
        hu.differentiable.differentiableOn fun t ht ↦
          (hd_pos t (interior_Icc (a := (-1 : ℝ)) (b := 0) ▸ ht).2).le
      have hvel_lb : ∀ t ∈ Icc (-1) 0, m_r * (-t) ≤ deriv u_c t := fun t ht ↦
        (eq_or_lt_of_le ht.2).elim (fun h0 ↦ by simp [h0, hd0]) fun hlt ↦ by
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv u_c)
            (fun s ↦ -c * deriv u_c s - φ (u_c s)) hlt hu.continuous_deriv.continuousOn
            (fun s _ ↦ hu.hasDerivAt_deriv s)
          have hφξ : m_r ≤ φ (u_c ξ) := hv_min_on ⟨hcross.le.trans (hmono_u (left_mem_Icc.mpr
            (by norm_num)) ⟨ht.1.trans hξ.1.le, hξ.2.le⟩ (ht.1.trans hξ.1.le)), (hu_m ξ).2.le⟩
          have hle : (deriv u_c 0 - deriv u_c t) / (0 - t) ≤ -m_r := by
            rw [← hslope]; nlinarith [hd_pos ξ hξ.2, hc.1]
          rw [hd0, zero_sub, zero_sub, div_le_iff₀ (neg_pos.mpr hlt)] at hle; linarith
      have hcont_f : Continuous (fun t : ℝ ↦ (m_r * (-t)) ^ 2) :=
        (continuous_const.mul continuous_neg).pow 2
      have hpoly : ∫ t in (-1 : ℝ)..0, (m_r * (-t)) ^ 2 = m_r ^ 2 / 3 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
          (((hasDerivAt_pow 3 t).const_mul (m_r ^ 2)).div_const 3).congr_deriv (by ring))
          (hcont_f.intervalIntegrable (-1) 0)]; ring
      exact (min_le_right _ _).trans (hpoly ▸ intervalIntegral.integral_mono_on (by norm_num)
        (hcont_f.intervalIntegrable (-1) 0) ((hu.continuous_deriv.pow 2).intervalIntegrable (-1) 0)
        fun t ht ↦ (sq_le_sq₀ (mul_nonneg hmr.le (by linarith [ht.2]))
          ((mul_nonneg hmr.le (by linarith [ht.2])).trans (hvel_lb t ht))).mpr (hvel_lb t ht))
  have hsub_u :=
    energy_drop_ge_of_subinterval (-1) 0 hU_open hU_sub hφ h hc.1 hu hu_m hbot htop hd0 le_rfl
  exact ⟨hint_unit, by nlinarith [hc.1]⟩

/-! ### 4. Conservative Turning Points, Period, and Vanishing-Damping Limit `\eqref{converg}` -/

/-- Left turning point `u₁(E) ∈ [uₗ, uᵣ]` of `u'' + φ(u) = 0`. -/
def bistableTurningLeft (φ : ℝ → ℝ) (uₗ uᵣ E : ℝ) : ℝ :=
  turningLeft (phiStress φ uₗ uᵣ) uₗ uᵣ (phiSpeed φ uᵣ) E
theorem bistableTurningLeft_def (φ : ℝ → ℝ) (uₗ uᵣ E : ℝ) :
    bistableTurningLeft φ uₗ uᵣ E =
      turningLeft (phiStress φ uₗ uᵣ) uₗ uᵣ (phiSpeed φ uᵣ) E := by rfl

/-- Right turning point `u₂(E) ∈ [uᵣ, u_s]` of `u'' + φ(u) = 0`. -/
def bistableTurningRight (φ : ℝ → ℝ) (uₗ uᵣ u_s E : ℝ) : ℝ :=
  turningRight (phiStress φ uₗ uᵣ) uₗ uᵣ u_s (phiSpeed φ uᵣ) E
theorem bistableTurningRight_def (φ : ℝ → ℝ) (uₗ uᵣ u_s E : ℝ) :
    bistableTurningRight φ uₗ uᵣ u_s E =
      turningRight (phiStress φ uₗ uᵣ) uₗ uᵣ u_s (phiSpeed φ uᵣ) E := by rfl

/-- Conservative period `T(E)` of the periodic orbit at energy `E ∈ (0, E_max)`. -/
def bistableHamPeriod (φ : ℝ → ℝ) (uₗ uᵣ u_s E : ℝ) : ℝ :=
  hamPeriod (phiStress φ uₗ uᵣ) uₗ uᵣ u_s (phiSpeed φ uᵣ) E
theorem bistableHamPeriod_def (φ : ℝ → ℝ) (uₗ uᵣ u_s E : ℝ) :
    bistableHamPeriod φ uₗ uᵣ u_s E =
      hamPeriod (phiStress φ uₗ uᵣ) uₗ uᵣ u_s (phiSpeed φ uᵣ) E := by rfl

/-- **Vanishing-friction half-period and period convergence `\eqref{converg}`**. -/
theorem tendsto_halfPeriod_and_period_as_damping_zero {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s E : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hE : E ∈ Ioo 0 (bistableMaxEnergy φ uₗ uᵣ)) :
    let T := bistableHamPeriod φ uₗ uᵣ u_s E; let u₁ := bistableTurningLeft φ uₗ uᵣ E
    ∀ ε > 0, ∃ c₀ > 0, ∀ {c : ℝ} {u_c : ℝ → ℝ}, c ∈ Ioo 0 c₀ →
      ODE.IsDampedSecondOrderSolution φ c u_c → u_c 0 = u₁ → deriv u_c 0 = 0 →
      ∃ x_c y_c : ℝ, 0 < x_c ∧ x_c < y_c ∧ deriv u_c x_c = 0 ∧ deriv u_c y_c = 0 ∧
        (∀ τ ∈ Ioo 0 x_c, 0 < deriv u_c τ) ∧ (∀ τ ∈ Ioo x_c y_c, deriv u_c τ < 0) ∧
        |x_c - T / 2| < ε ∧ |y_c - T| < ε := by
  intro T u₁ ε hε; obtain ⟨hrh, _, hsE, hoE, _⟩ := h.elasticity_embedding
  have hσ_cont := contPhiStress (hφ.continuousOn.mono hU_sub) (uₗ := uₗ) (uᵣ := uᵣ)
  have hE_tw : E ∈ Ioo 0 (potentialMaxEnergy (phiStress φ uₗ uᵣ) uₗ uᵣ (phiSpeed φ uᵣ)) := by
    rwa [potentialMaxEnergy_phiStress h.left_zero]
  obtain ⟨u₀, hu₀_tw, hu₀_per, _, hu₀_0, hu₀_half, hdu₀_0, _, _,
    hu₀_E, hu₀_mem, hdu₀_pos, hdu₀_neg⟩ :=
      exists_periodicOrbit_of_energy h.lt_mid hsE hoE hrh hσ_cont hE_tw
  let u₂ := bistableTurningRight φ uₗ uᵣ u_s E
  rw [← bistableHamPeriod_def] at hu₀_per hu₀_half hdu₀_pos hdu₀_neg
  rw [← bistableTurningLeft_def] at hu₀_0; rw [← bistableTurningRight_def] at hu₀_half
  have hu₀_sol : ODE.IsDampedSecondOrderSolution φ 0 u₀ := by
    rwa [twForce_phiStress h.left_zero] at hu₀_tw
  have hT_pos : 0 < T := hamPeriod_pos h.lt_mid hsE hoE hrh hσ_cont hE_tw
  have hu₁_oo :=
    turningLeft_mem_Ioo h.lt_mid hsE (hσ_cont.mono (Icc_subset_Icc_right h.lt_barrier.le)) hE_tw
  have hu₂_oo :=
    turningRight_mem_Ioo hoE hrh (hσ_cont.mono (Icc_subset_Icc_left h.lt_mid.le)) hE_tw
  have hu₀_Icc : ∀ t, u₀ t ∈ Icc uₗ u_s :=
    fun t ↦ ⟨hu₁_oo.1.le.trans (hu₀_mem t).1, (hu₀_mem t).2.trans hu₂_oo.2.le⟩
  have hdu₀_T : deriv u₀ T = 0 := by
    have hd := deriv_translate_eq hu₀_sol.differentiable T
    rw [show (fun t ↦ u₀ (t + T)) = u₀ from funext hu₀_per] at hd
    simpa [hdu₀_0] using (congrFun hd 0).symm
  have hu₀_T : u₀ T = u₁ := by simpa using (hu₀_per 0).trans hu₀_0
  let M₀ := Real.sqrt (2 * E) + 1; have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hu₀_lip : ∀ s t, |u₀ s - u₀ t| ≤ M₀ * |s - t| := fun s t ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (hu₀_sol.hasDerivAt r).hasDerivWithinAt) (fun r _ ↦ by
        have hEr := hu₀_E r; rw [twEnergy_phiStress h.left_zero, bistableEnergy_apply] at hEr
        have hΦ := bistablePotential_nonneg_of_mem_Icc h (hφ.continuousOn.mono hU_sub) (hu₀_Icc r)
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt (by linarith : deriv u₀ r ^ 2 ≤ 2 * E)).trans
          (by dsimp [M₀]; linarith)) convex_univ (mem_univ t) (mem_univ s)
  let r₁ := (uᵣ - u₁) / 2; let r₂ := (u₂ - uᵣ) / 2
  have hr₁ : 0 < r₁ := half_pos (sub_pos.mpr hu₁_oo.2)
  have hr₂ : 0 < r₂ := half_pos (sub_pos.mpr hu₂_oo.1)
  let η := min (min (ε / 2) (T / 8)) (min r₁ r₂ / (2 * M₀))
  have hη : 0 < η :=
    lt_min (lt_min (half_pos hε) (by linarith)) (div_pos (lt_min hr₁ hr₂) (by positivity))
  have hη_eps : η < ε :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hε)
  have hη_T8 : η ≤ T / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hM₀η : M₀ * η ≤ min r₁ r₂ / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    hM₀_pos.le).trans_eq (by field_simp [hM₀_pos.ne'])
  have hpos_Tp : 0 < deriv u₀ (T + η) := hdu₀_T ▸ strictMonoOn_of_deriv_pos (convex_Icc T (T + η))
    hu₀_sol.continuous_deriv.continuousOn (fun s hs ↦ by
      rw [interior_Icc] at hs; rw [hu₀_sol.deriv_deriv_eq s, neg_zero, zero_mul, zero_sub]
      have hup := (abs_le.mp (hu₀_T ▸ (hu₀_lip s T).trans (by
        rw [abs_of_pos (by linarith [hs.1])]; nlinarith [hs.2, min_le_left r₁ r₂]) :
          |u₀ s - u₁| ≤ r₁ / 2)).2
      exact neg_pos.mpr (h.neg_on_Ioo (u₀ s) ⟨hu₁_oo.1.trans_le (hu₀_mem s).1,
        by linarith [hu₁_oo.2, show r₁ = (uᵣ - u₁) / 2 from rfl]⟩))
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := isCompact_Icc.exists_isMinOn ⟨η, left_mem_Icc.mpr (by linarith)⟩
    (hu₀_sol.continuous_deriv.continuousOn (s := Icc η (T / 2 - η)))
  obtain ⟨s₂, hs₂_mem, hs₂_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨T / 2 + η, left_mem_Icc.mpr (by linarith)⟩
      (hu₀_sol.continuous_deriv.continuousOn (s := Icc (T / 2 + η) (T - η)))
  let m_d := min (min (min (deriv u₀ s₁) (-deriv u₀ s₂)) (deriv u₀ (T + η))) (min (r₁ / 2) (r₂ / 2))
  have hmd : 0 < m_d := lt_min (lt_min (lt_min
    (hdu₀_pos s₁ ⟨by linarith [hs₁_mem.1], by linarith [hs₁_mem.2]⟩)
    (neg_pos.mpr (hdu₀_neg s₂ ⟨by linarith [hs₂_mem.1], by linarith [hs₂_mem.2]⟩))) hpos_Tp)
    (lt_min (half_pos hr₁) (half_pos hr₂))
  obtain ⟨L_gr, hLgr, hgr_exp⟩ := gronwall_small_energy_exp hU_open hU_sub hφ h
  let M_gr := Real.sqrt E * Real.exp (L_gr * (T + η))
  have hMgr : 0 < M_gr := mul_pos (Real.sqrt_pos.mpr hE.1) (Real.exp_pos _)
  refine ⟨min (m_d / (2 * M_gr)) (min (bistableCritDamping φ uᵣ) 1),
    lt_min (div_pos hmd (by positivity)) (lt_min (bistableCritDamping_pos h) zero_lt_one),
    fun {c u_c} hc huc hu_c0 hdu_c0 ↦ ?_⟩
  have hE_uc0 : bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0) = E := by
    have hE0 := hu₀_E 0; rw [twEnergy_phiStress h.left_zero, hu₀_0, hdu₀_0] at hE0
    rwa [hu_c0, hdu_c0]
  have huc_Ioo : ∀ t ≥ 0, u_c t ∈ Ioo uₗ u_s := fun t ht ↦
    (invariantDomain_forward_invariant hU_open hU_sub (contPhiStress hφ.continuousOn) h.lt_mid hrh
      hoE hc.1.le (by rwa [twForce_phiStress h.left_zero]) (by
        rw [mem_invariantDomainInterior_iff_twEnergy_lt, twEnergy_phiStress h.left_zero,
          twPotential_phiStress h.left_zero, hE_uc0, ← bistableMaxEnergy_apply]
        exact ⟨⟨hu_c0 ▸ hu₁_oo.1, hu_c0 ▸ hu₁_oo.2.trans h.lt_barrier⟩, hE.2⟩) t ht).1.1
  have hclose : ∀ t ∈ Icc 0 (T + η),
      |u_c t - u₀ t| + |deriv u_c t - deriv u₀ t| < m_d := fun t ht ↦ by
    have hgr := hgr_exp hc.1.le (huc.on (Ici 0)) (hu₀_sol.on (Ici 0))
      (fun s hs ↦ Ioo_subset_Icc_self (huc_Ioo s hs)) (fun s _ ↦ hu₀_Icc s)
      (hu_c0.trans hu₀_0.symm) (hdu_c0.trans hdu₀_0.symm) t ht.1
    rw [hE_uc0, sub_zero] at hgr
    have hbd1 : c * Real.sqrt E * Real.exp (L_gr * t) ≤ c * M_gr := by
      dsimp [M_gr]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hLgr.le)) (Real.sqrt_nonneg _)) hc.1.le
    have hbd2 : c * M_gr < m_d / 2 := (mul_lt_mul_of_pos_right (hc.2.trans_le (min_le_left _ _))
      hMgr).trans_eq (by field_simp [hMgr.ne'])
    linarith
  let g := fun s ↦ Real.exp (c * s) * deriv u_c s
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul huc.continuous_deriv
  have hg_mono_left : ∀ a b t₀, 0 ≤ a → b ≤ T + η → u₀ t₀ = u₁ →
      (∀ s ∈ Ioo a b, |s - t₀| < η) → StrictMonoOn g (Icc a b) := fun a b t₀ ha hb ht0 hnear ↦
    strictMonoOn_of_deriv_pos (convex_Icc a b) hg_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs
      have hup := (abs_le.mp (ht0 ▸ (hu₀_lip s t₀).trans
        (by nlinarith [hnear s hs, min_le_left r₁ r₂]) : |u₀ s - u₁| ≤ r₁ / 2)).2
      have hcl := hclose s ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
      have hmd1 : m_d ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hab2 := (abs_lt.mp (show |u_c s - u₀ s| < m_d by
        linarith [abs_nonneg (deriv u_c s - deriv u₀ s)])).2
      rw [(exp_mul_deriv_hasDerivAt huc s).deriv]
      exact mul_pos (Real.exp_pos _) (neg_pos.mpr (h.neg_on_Ioo (u_c s)
        ⟨(huc_Ioo s (ha.trans hs.1.le)).1,
          by linarith [hu₁_oo.2, show r₁ = (uᵣ - u₁) / 2 from rfl]⟩))
  have hg_anti_half : StrictAntiOn g (Icc (T / 2 - η) (T / 2 + η)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hg_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs
      have hlip : |u₀ s - u₂| ≤ r₂ / 2 := by
        have hst : |s - T / 2| < η := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [show u₂ = u₀ (T / 2) from hu₀_half.symm]
        exact (hu₀_lip s (T / 2)).trans (by nlinarith [min_le_right r₁ r₂])
      have hlo := (abs_le.mp hlip).1; have hcl := hclose s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hmd2 : m_d ≤ r₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hab := (abs_lt.mp (show |u_c s - u₀ s| < m_d by
        linarith [abs_nonneg (deriv u_c s - deriv u₀ s)])).1
      rw [(exp_mul_deriv_hasDerivAt huc s).deriv]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr (h.pos_on_Ioc (u_c s)
        ⟨by linarith [hu₂_oo.1, show r₂ = (u₂ - uᵣ) / 2 from rfl],
          (huc_Ioo s (by linarith [hs.1])).2.le⟩))
  have hd_cl : ∀ t ∈ Icc 0 (T + η), |deriv u_c t - deriv u₀ t| < m_d := fun t ht ↦ by
    linarith [hclose t ht, abs_nonneg (u_c t - u₀ t)]
  have hpos_mid : ∀ t ∈ Icc η (T / 2 - η), 0 < deriv u_c t := fun t ht ↦ by
    have hcl := (abs_lt.mp (hd_cl t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
    have hm : m_d ≤ deriv u₀ s₁ :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hmin_t : deriv u₀ s₁ ≤ deriv u₀ t := hs₁_min ht; linarith
  have hneg_mid : ∀ t ∈ Icc (T / 2 + η) (T - η), deriv u_c t < 0 := fun t ht ↦ by
    have hcl := (abs_lt.mp (hd_cl t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2
    have hm : m_d ≤ -deriv u₀ s₂ :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hmax_t : deriv u₀ t ≤ deriv u₀ s₂ := hs₂_max ht; linarith
  have hpos_end : 0 < deriv u_c (T + η) := by
    have hcl := (abs_lt.mp (hd_cl (T + η) ⟨by linarith, le_rfl⟩)).1
    have hm : m_d ≤ deriv u₀ (T + η) := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨x_c, hxc_mem, hd_xc⟩ := intermediate_value_Icc' (by linarith : T / 2 - η ≤ T / 2 + η)
    huc.continuous_deriv.continuousOn ⟨(hneg_mid (T / 2 + η) ⟨le_rfl, by linarith⟩).le,
      (hpos_mid (T / 2 - η) ⟨by linarith, le_rfl⟩).le⟩
  obtain ⟨y_c, hyc_mem, hd_yc⟩ := intermediate_value_Icc (by linarith : T - η ≤ T + η)
    huc.continuous_deriv.continuousOn ⟨(hneg_mid (T - η) ⟨by linarith, le_rfl⟩).le, hpos_end.le⟩
  have hg_xc : g x_c = 0 := by simp [g, hd_xc]
  have hg_yc : g y_c = 0 := by simp [g, hd_yc]
  have hg0 : g 0 = 0 := by simp [g, hdu_c0]
  refine ⟨x_c, y_c, by linarith [hxc_mem.1], by linarith [hxc_mem.2, hyc_mem.1], hd_xc, hd_yc,
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_,
    abs_lt.mpr ⟨by linarith [hxc_mem.1], by linarith [hxc_mem.2]⟩,
    abs_lt.mpr ⟨by linarith [hyc_mem.1], by linarith [hyc_mem.2]⟩⟩
  · refine (le_or_gt τ η).elim (fun h1 ↦ ?_) fun h1 ↦ (le_or_gt τ (T / 2 - η)).elim
        (fun h2 ↦ hpos_mid τ ⟨h1.le, h2⟩) fun h2 ↦ pos_of_mul_pos_right
          (hg_xc ▸ hg_anti_half ⟨h2.le, hτ.2.le.trans hxc_mem.2⟩ hxc_mem hτ.2) (Real.exp_pos _).le
    have hm := hg_mono_left 0 η 0 le_rfl (by linarith) hu₀_0 (fun s hs ↦ by
      rw [sub_zero, abs_of_pos hs.1]; exact hs.2) (left_mem_Icc.mpr hη.le) ⟨hτ.1.le, h1⟩ hτ.1
    rw [hg0] at hm; exact pos_of_mul_pos_right hm (Real.exp_pos _).le
  · refine (le_or_gt τ (T / 2 + η)).elim (fun h1 ↦ neg_of_mul_neg_right
      (hg_xc ▸ hg_anti_half hxc_mem ⟨hxc_mem.1.trans hτ.1.le, h1⟩ hτ.1) (Real.exp_pos _).le)
      fun h1 ↦ (le_or_gt τ (T - η)).elim (fun h2 ↦ hneg_mid τ ⟨h1.le, h2⟩) fun h2 ↦ ?_
    have hm := hg_mono_left (T - η) (T + η) T (by linarith) le_rfl hu₀_T (fun s hs ↦
      abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      ⟨h2.le, hτ.2.le.trans hyc_mem.2⟩ hyc_mem hτ.2
    rw [hg_yc] at hm; exact neg_of_mul_neg_right hm (Real.exp_pos _).le

end Papers.arxiv_2301_00197
