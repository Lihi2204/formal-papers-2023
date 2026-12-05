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

public import Papers.arxiv_2301_00197.ElasticityLinearized
public import Papers.arxiv_2301_00197.WeakFrictionDecay

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Elasticity Statement Discrepancy Counterexamples and Sharp Repairs (`arXiv:2301.00197`)

This module formalizes disproofs and sharp repairs under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the mathematical discrepancies in Sections 2–3 of
`mod-disp.tex` (see `ErrataQHD.lean` for Section 4 QHD errata),
on genuine canonical carriers satisfying all standing and local hypotheses of the paper:

1. `erratum_saddle_manifold_swap` (Section 2.3, line 610): `r_- = (1, λ_-)^T` (`λ_- < 0`) spans
   the stable manifold and `r_+ = (1, λ_+)^T` (`λ_+ > 0`) spans the unstable manifold, whereas
   line 610 swaps the labels "unstable" and "stable".
2. `erratum_boundary_quotient_disproof` (Section 2.3, line 655): `(σ(u) - σ(u_-)) / (u - u_+)`
   does not satisfy `< s² - α` near `u_s` on the benchmark `σ(u) = √u, u_- = 4, u_+ = 5`; the
   intended quotient uses `σ(u_+)`.
3. `erratum_outer_barrier_endpoint_disproof` (Section 2.3/3, lines 508–510, 655, 659, 764, 777,
   1071, 1156): `\eqref{shockoE}` only assumes `σ(u) - σ(u_+) - s²(u - u_+) < 0` on the open
   interval `(u_+, u_s)`, which permits `φ(u_s) = 0`; on smooth strictly hyperbolic `σ(u) = 4 u +
   u (u - 1) (u - 2)` (`uₗ = 0, uᵣ = 1, u_s = 2, s = 2`), all of `(H_L)`, `(H_{sE})`, and `(H_{oE})`
   hold yet `φ(u_s) = 0`, refuting closed-endpoint `\eqref{estim2}`, `\eqref{hypphi2}`,
   `\eqref{hphi2}`, line 1071, and the repaired lines 655/659 boundary bounds, and backing the
   sharp endpoint positivity hypothesis `0 < twForce σ uₗ s u_s` (automatic under `(H_{gn})`).
4. `erratum_defPhi3_disproof`, `erratum_defPhi3_sqrtStress_disproof` (Section 3, lines 735,
   752–754, 1138, 1145): defining `Φ(u) = ∫_{u_-}^u φ(z) dz` (`\eqref{defPhi3}`) makes
   `Φ(u_+) = -E_max < 0` and `Φ(u_-) = 0 ≠ E_max`, repaired by `twPotential` (`\eqref{defnPhi}`).
5. `erratum_well_potential_endpoints_disproof`, `erratum_middle_integral_disproof_of_lt`,
   `erratum_middle_integral_sqrtStress_disproof` (Section 3.1, lines 864, 867): line 864's strict
   `0 < Φ(u) < E_m` fails at `u = u_+, u_+ - α, u_+ + β`, and line 867 writes `β - α` instead of
   the interval length `α + β`; on the benchmark `σ(u) = √u, u_- = 4, u_+ = 5`, every valid
   potential well `(α, β, E_m)` satisfies `β < α`, refuting the upper bound for all `E ∈ (E_m,
   E_max)`.
6. `erratum_small_energy_decay_disproof`, `erratum_small_energy_decay_sqrtStress_disproof`
   (Section 3.2, lines 1107–1110): `E' ≥ -c E` and `E(τ) ≥ E(τ₀) exp(-c(τ - τ₀))` omit a factor
   of `2`, failing at and immediately after any zero-crossing `u(τ₀) = u_+` with `u'(τ₀) ≠ 0`
   (repaired by `bistableEnergy_deriv_ge_neg_two_mul` and `bistableEnergy_ge_exp_neg_two_mul`).
7. `erratum_linearized_alpha_disproof`, `erratum_linearized_alpha_sqrtStress_disproof`
   (Section 3.4, line 1214): `α = φ(u_+) = 0`, whereas the linearized restoring coefficient is
   `ω₀ = φ'(u_+) = s² - σ'(u_+) > 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 1. Section 2.3 Errata: Saddle Eigenspaces (Line 610) and Barrier Quotient (Line 655) -/

section ExistenceProofErrata

/-- **Disproof and repair of `mod-disp.tex` line 610 (saddle manifold swap)**: for `αₗ > 0`, the
linearized saddle system `(u', w') = (w, αₗ u - c w)` at `(uₗ, 0)` has eigenvalues `λ_- < 0 < λ_+`.
The vector `(1, λ_-)` generates an exponentially decaying forward mode `τ ↦ exp(λ_- τ) • (1, λ_-)`
(`→ (0, 0)` as `τ → +∞`, spanning the **stable** manifold), while `(1, λ_+)` generates an
exponentially decaying backward mode `τ ↦ exp(λ_+ τ) • (1, λ_+)` (`→ (0, 0)` as `τ → -∞`,
spanning the **unstable** manifold), reversing line 610's assignment. -/
theorem erratum_saddle_manifold_swap {αₗ : ℝ} (hα : 0 < αₗ) (c : ℝ) :
    let lamP := saddleEigenvaluePlus αₗ c
    let lamM := saddleEigenvalueMinus αₗ c
    lamM < 0 ∧ 0 < lamP ∧
      (lamP, αₗ * 1 - c * lamP) = lamP • ((1 : ℝ), lamP) ∧
      (lamM, αₗ * 1 - c * lamM) = lamM • ((1 : ℝ), lamM) ∧
      (∀ τ : ℝ,
        HasDerivAt (fun t ↦ Real.exp (lamM * t) • ((1 : ℝ), lamM))
          ((Real.exp (lamM * τ) • ((1 : ℝ), lamM)).2,
            αₗ * (Real.exp (lamM * τ) • ((1 : ℝ), lamM)).1 -
              c * (Real.exp (lamM * τ) • ((1 : ℝ), lamM)).2) τ) ∧
      (∀ τ : ℝ,
        HasDerivAt (fun t ↦ Real.exp (lamP * t) • ((1 : ℝ), lamP))
          ((Real.exp (lamP * τ) • ((1 : ℝ), lamP)).2,
            αₗ * (Real.exp (lamP * τ) • ((1 : ℝ), lamP)).1 -
              c * (Real.exp (lamP * τ) • ((1 : ℝ), lamP)).2) τ) ∧
      Tendsto (fun τ : ℝ ↦ Real.exp (lamM * τ) • ((1 : ℝ), lamM)) atTop (𝓝 (0, 0)) ∧
      Tendsto (fun τ : ℝ ↦ Real.exp (lamM * τ)) atBot atTop ∧
      Tendsto (fun τ : ℝ ↦ Real.exp (lamP * τ) • ((1 : ℝ), lamP)) atBot (𝓝 (0, 0)) ∧
      Tendsto (fun τ : ℝ ↦ Real.exp (lamP * τ)) atTop atTop := by
  intro lamP lamM
  have hdisc : 0 ≤ c ^ 2 + 4 * αₗ := by positivity
  obtain ⟨hep, hem⟩ := saddleEigenvalue_eigenvectors hdisc
  obtain ⟨hcp, hcm⟩ := saddleEigenvalue_char_poly hdisc
  have hlamM : lamM < 0 := saddleEigenvalueMinus_neg hα c
  have hlamP : 0 < lamP := saddleEigenvaluePlus_pos hα c
  have hode : ∀ lam : ℝ, lam ^ 2 + c * lam - αₗ = 0 → ∀ τ : ℝ,
      HasDerivAt (fun t ↦ Real.exp (lam * t) • ((1 : ℝ), lam))
        ((Real.exp (lam * τ) • ((1 : ℝ), lam)).2,
          αₗ * (Real.exp (lam * τ) • ((1 : ℝ), lam)).1 -
            c * (Real.exp (lam * τ) • ((1 : ℝ), lam)).2) τ := fun lam hpoly τ ↦ by
    have heq : (fun t : ℝ ↦ Real.exp (lam * t) • ((1 : ℝ), lam)) =
        fun t ↦ (Real.exp (lam * t) * 1, Real.exp (lam * t) * lam) := rfl
    rw [heq]
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) (lam * Real.exp (lam * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul lam).exp
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t) * 1)
        (lam * Real.exp (lam * τ)) τ := by
      simpa [mul_one] using hexp.mul_const (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t) * lam)
        (lam * Real.exp (lam * τ) * lam) τ := hexp.mul_const lam
    refine (hd1.prodMk hd2).congr_deriv ?_
    ext
    · simp only [Prod.smul_snd, smul_eq_mul]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination Real.exp (lam * τ) * hpoly
  have hm_atTop : Tendsto (fun τ : ℝ ↦ Real.exp (lamM * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlamM)
  have hm_atBot : Tendsto (fun τ : ℝ ↦ Real.exp (lamM * τ)) atBot atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg hlamM)
  have hp_atBot : Tendsto (fun τ : ℝ ↦ Real.exp (lamP * τ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hlamP)
  have hp_atTop : Tendsto (fun τ : ℝ ↦ Real.exp (lamP * τ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlamP)
  refine ⟨hlamM, hlamP, hep, hem, hode lamM hcm, hode lamP hcp, ?_, hm_atBot, ?_, hp_atTop⟩
  · simpa only [show (0 : ℝ) • ((1 : ℝ), lamM) = (0, 0) by ext <;> simp] using
      hm_atTop.smul_const ((1 : ℝ), lamM)
  · simpa only [show (0 : ℝ) • ((1 : ℝ), lamP) = (0, 0) by ext <;> simp] using
      hp_atBot.smul_const ((1 : ℝ), lamP)

/-- **Disproof of `mod-disp.tex` line 655 (`σ(u_-)` vs `σ(u_+)` typo)** on the benchmark
`σ(u) = √u`, `uₗ = 4`, `uᵣ = 5`, `s = √(√5 - 2)`: the barrier satisfies `u_s < 6`, and for every
`u ∈ (uᵣ, u_s]` we have `s² < (σ(u) - σ(uₗ)) / (u - uᵣ)`, refuting the claimed bound
`(σ(u) - σ(uₗ)) / (u - uᵣ) < s² - α` for every `α > 0`. The true quotient
`(σ(u) - σ(uᵣ)) / (u - uᵣ) < s²` underlies `invariantDomain_boundary_sq_bounds`. -/
theorem erratum_boundary_quotient_disproof :
    let σ : ℝ → ℝ := Real.sqrt
    let uₗ : ℝ := 4
    let uᵣ : ℝ := 5
    let s : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    ∃ u_s : ℝ, HasOuterPotentialBarrier σ uₗ uᵣ u_s s ∧ u_s < 6 ∧
      ∀ α > 0, ∀ u ∈ Set.Ioc uᵣ u_s,
        ¬ ((σ u - σ uₗ) / (u - uᵣ) < s ^ 2 - α) ∧ (σ u - σ uᵣ) / (u - uᵣ) < s ^ 2 := by
  intro σ uₗ uᵣ s
  obtain ⟨_, _, _, _, hs_pos, hrh, _, _, _, _, u_s, hoE, _⟩ := sqrtStress_witness
  have h5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_hi : Real.sqrt 5 < 22361 / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22361 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h6_hi : Real.sqrt 6 < 245 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 245 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_sq : s ^ 2 = Real.sqrt 5 - 2 := Real.sq_sqrt (by linarith)
  let F : ℝ → ℝ := fun z ↦ (2 / 3 : ℝ) * (z * Real.sqrt z) - 2 * z - (s ^ 2 / 2) * (z - 4) ^ 2
  have hF_deriv : ∀ z ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.sqrt z - 2 - s ^ 2 * (z - 4)) z := fun z hz ↦ by
    have hd_zrt : HasDerivAt (fun x : ℝ ↦ x * Real.sqrt x) ((3 / 2 : ℝ) * Real.sqrt z) z := by
      have h1 := (hasDerivAt_id z).mul (Real.hasDerivAt_sqrt hz.ne')
      refine h1.congr_deriv ?_
      have hsq : z / Real.sqrt z = Real.sqrt z := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hz).ne', Real.mul_self_sqrt hz.le]
      dsimp only [id_eq]
      calc 1 * Real.sqrt z + z * (1 / (2 * Real.sqrt z))
          = Real.sqrt z + (z / Real.sqrt z) / 2 := by ring
        _ = (3 / 2 : ℝ) * Real.sqrt z := by rw [hsq]; ring
    have hd_sq : HasDerivAt (fun x : ℝ ↦ (s ^ 2 / 2) * (x - 4) ^ 2) (s ^ 2 * (z - 4)) z := by
      simpa using ((((hasDerivAt_id z).sub_const 4).pow 2).const_mul (s ^ 2 / 2)).congr_deriv
        (by simp; ring)
    exact (((hd_zrt.const_mul (2 / 3 : ℝ)).sub ((hasDerivAt_id z).const_mul 2)).sub hd_sq
      ).congr_deriv (by ring)
  have hcont_g : ContinuousOn (fun z ↦ Real.sqrt z - 2 - s ^ 2 * (z - 4)) (Set.Ici 4) := by
    refine ((Real.continuous_sqrt.continuousOn).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hΦ4_val : twPotential σ uₗ uᵣ s 4 = F 5 - F 4 := by
    rw [twPotential_apply]
    have h4 : (Real.sqrt 4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h45 : (fun z ↦ σ z - σ uₗ - s ^ 2 * (z - uₗ)) =
        fun z ↦ Real.sqrt z - 2 - s ^ 2 * (z - 4) := funext fun z ↦ by
      dsimp [σ, uₗ]; rw [h4]
    dsimp only [uᵣ]
    rw [h45]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz ↦ hF_deriv z (by
        rw [uIcc_of_le (by norm_num)] at hz
        exact lt_of_lt_of_le (by norm_num) hz.1))
      ((hcont_g.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Ici_self)
        ).intervalIntegrable)
  have hΦ6_val : twPotential σ uₗ uᵣ s 6 = F 5 - F 6 := by
    rw [twPotential_eq_neg_integral]
    have h4 : (Real.sqrt 4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h56 : (fun z ↦ σ z - σ uₗ - s ^ 2 * (z - uₗ)) =
        fun z ↦ Real.sqrt z - 2 - s ^ 2 * (z - 4) := funext fun z ↦ by
      dsimp [σ, uₗ]; rw [h4]
    dsimp only [uᵣ]
    rw [h56]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (5 : ℝ)) (b := 6)
      (fun z hz ↦ hF_deriv z (by
        rw [uIcc_of_le (by norm_num)] at hz
        exact lt_of_lt_of_le (by norm_num) hz.1))
      ((hcont_g.mono (by
        rw [uIcc_of_le (by norm_num)]
        exact Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num)))).intervalIntegrable)
    linarith
  have hΦ4_lt : twPotential σ uₗ uᵣ s 4 < 3 / 1000 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hΦ4_val]
    dsimp [F]; rw [h4, hs_sq]; linarith
  have hΦ6_gt : 7 / 1000 < twPotential σ uₗ uᵣ s 6 := by
    rw [hΦ6_val]
    dsimp [F]; rw [hs_sq]; linarith
  have hΦ_mono_ge5 : StrictMonoOn (twPotential σ uₗ uᵣ s) (Set.Ici 5) := by
    have hcont5 : ContinuousOn σ (Set.Ici 5) := Real.continuous_sqrt.continuousOn
    refine strictMonoOn_of_deriv_pos (convex_Ici 5)
      (continuous_twPotential_of_continuousOn (convex_Ici 5)
        (show uᵣ ∈ Set.Ici (5 : ℝ) from by dsimp [uᵣ]; exact le_rfl) hcont5) fun z hz ↦ ?_
    rw [interior_Ici] at hz
    have hz_pos : z ∈ Set.Ioi (0 : ℝ) := lt_trans (by norm_num) hz
    have hdΦ := hasDerivAt_twPotential_of_continuousOn isOpen_Ioi hz_pos
      Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn (uₗ := uₗ) (uᵣ := uᵣ)
      (s := s) (u := z)
    rw [hdΦ.deriv, twForce_eq_sub_right_of_rh hrh]
    have hz5 : (5 : ℝ) < z := hz
    have hg : ∀ w ∈ Set.Icc 5 z,
        HasDerivAt (fun x ↦ Real.sqrt x - Real.sqrt 5 - s ^ 2 * (x - 5))
          (1 / (2 * Real.sqrt w) - s ^ 2) w := fun w hw ↦ by
      have hw_ne : w ≠ 0 := by linarith [hw.1]
      exact (((Real.hasDerivAt_sqrt hw_ne).sub_const _).sub
        (((hasDerivAt_id w).sub_const 5).const_mul (s ^ 2))).congr_deriv (by ring)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x ↦ Real.sqrt x - Real.sqrt 5 - s ^ 2 * (x - 5))
      (fun x ↦ 1 / (2 * Real.sqrt x) - s ^ 2) hz5
      ((Real.continuous_sqrt.continuousOn.sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      fun w hw ↦ hg w (Ioo_subset_Icc_self hw)
    have hrt_ξ : Real.sqrt 5 < Real.sqrt ξ := Real.sqrt_lt_sqrt (by norm_num) hξ.1
    have hd_neg : 1 / (2 * Real.sqrt ξ) - s ^ 2 < 0 := by
      have h1 : 1 / (2 * Real.sqrt ξ) < 1 / (2 * Real.sqrt 5) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have h2 : 1 / (2 * Real.sqrt 5) < s ^ 2 := by
        rw [div_lt_iff₀ (by positivity), hs_sq]; nlinarith
      linarith
    have hnum_neg : Real.sqrt z - Real.sqrt 5 - s ^ 2 * (z - 5) < 0 := by
      have hmul := (div_lt_iff₀ (sub_pos.mpr hz5)).mp (hslope ▸ hd_neg)
      simpa using hmul
    change -(σ z - σ uᵣ - s ^ 2 * (z - uᵣ)) > 0
    simpa [σ, uᵣ] using neg_pos.mpr hnum_neg
  have hus_lt_6 : u_s < 6 := by
    by_contra hle; push Not at hle
    have hus_mem : u_s ∈ Set.Ici (5 : ℝ) := hoE.1.le
    have h1 := hΦ_mono_ge5.monotoneOn (by norm_num : (6 : ℝ) ∈ Set.Ici 5) hus_mem hle
    have h2 : twPotential σ uₗ uᵣ s u_s = twPotential σ uₗ uᵣ s 4 := hoE.2.1
    linarith
  refine ⟨u_s, hoE, hus_lt_6, fun α hα u hu ↦ ⟨?_, ?_⟩⟩
  · have hu_lt_6 : u < 6 := hu.2.trans_lt hus_lt_6
    have hu_sub_pos : 0 < u - uᵣ := sub_pos.mpr hu.1
    have hu_sub_lt : u - uᵣ < 1 := by dsimp [uᵣ]; linarith
    have hnum_gt : s ^ 2 < σ u - σ uₗ := by
      have h4 : σ uₗ = 2 := by
        dsimp [σ, uₗ]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h5 : Real.sqrt 5 < Real.sqrt u := Real.sqrt_lt_sqrt (by norm_num) hu.1
      rw [h4]; dsimp [σ]; rw [hs_sq]; linarith
    have hquot : s ^ 2 < (σ u - σ uₗ) / (u - uᵣ) := by
      rw [lt_div_iff₀ hu_sub_pos]
      exact (mul_lt_of_lt_one_right (sq_pos_of_pos hs_pos) hu_sub_lt).trans hnum_gt
    linarith
  · rcases lt_or_eq_of_le hu.2 with hu_lt | heq
    · exact (div_lt_iff₀ (sub_pos.mpr hu.1)).mpr (by linarith [hoE.2.2 u ⟨hu.1, hu_lt⟩])
    · subst heq
      have h5_neg : σ u - σ uᵣ - s ^ 2 * (u - uᵣ) < 0 := by
        have hur_lt : uᵣ < u := hoE.1
        have hg : ∀ w ∈ Set.Icc uᵣ u,
            HasDerivAt (fun x ↦ Real.sqrt x - Real.sqrt 5 - s ^ 2 * (x - 5))
              (1 / (2 * Real.sqrt w) - s ^ 2) w := fun w hw ↦ by
          have hw_ne : w ≠ 0 := by dsimp [uᵣ] at hw; linarith [hw.1]
          exact (((Real.hasDerivAt_sqrt hw_ne).sub_const _).sub
            (((hasDerivAt_id w).sub_const 5).const_mul (s ^ 2))).congr_deriv (by ring)
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun x ↦ Real.sqrt x - Real.sqrt 5 - s ^ 2 * (x - 5))
          (fun x ↦ 1 / (2 * Real.sqrt x) - s ^ 2) hur_lt
          ((Real.continuous_sqrt.continuousOn.sub continuousOn_const).sub
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
          fun w hw ↦ hg w (Ioo_subset_Icc_self hw)
        have h5ξ : (5 : ℝ) < ξ := hξ.1
        have hrt_lt : Real.sqrt 5 < Real.sqrt ξ := Real.sqrt_lt_sqrt (by norm_num) h5ξ
        have h1 : 1 / (2 * Real.sqrt ξ) < 1 / (2 * Real.sqrt 5) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have h2 : 1 / (2 * Real.sqrt 5) < s ^ 2 := by
          rw [div_lt_iff₀ (by positivity), hs_sq]; nlinarith
        have hd_neg : 1 / (2 * Real.sqrt ξ) - s ^ 2 < 0 := by linarith
        have hslope' : (Real.sqrt u - Real.sqrt 5 - s ^ 2 * (u - 5) -
            (Real.sqrt uᵣ - Real.sqrt 5 - s ^ 2 * (uᵣ - 5))) / (u - uᵣ) =
            1 / (2 * Real.sqrt ξ) - s ^ 2 := hslope.symm
        have hsub0 : Real.sqrt uᵣ - Real.sqrt 5 - s ^ 2 * (uᵣ - 5) = 0 := by
          dsimp [uᵣ]; ring
        rw [hsub0, sub_zero] at hslope'
        have hlt_mul := (div_lt_iff₀ (sub_pos.mpr hur_lt)).mp (hslope' ▸ hd_neg)
        dsimp [σ, uᵣ] at hlt_mul ⊢
        linarith
      exact (div_lt_iff₀ (sub_pos.mpr hoE.1)).mpr (by linarith)

end ExistenceProofErrata

/-! ### 3. Section 2.3/3 Erratum: Open vs. Closed Outer Barrier Endpoint `φ(u_s) > 0`
(Lines 508–510, 655, 659, 764, 777, 1071, 1156) -/

section OuterBarrierEndpointErratum

/-- **Disproof of closed-interval positivity `0 < φ(u)` on `(u_+, u_s]` (`mod-disp.tex` lines 655,
659, `\eqref{estim2}` line 764, `\eqref{hypphi2}` line 777, line 1071, `\eqref{hphi2}` line 1156)
under `(H_L)`, `(H_{sE})`, `(H_{oE})`**: on the smooth globally strictly hyperbolic stress
`σ(u) = 4 u + u (u - 1) (u - 2)` with `uₗ = 0`, `vₗ = 0`, `uᵣ = 1`, `vᵣ = -2`, `u_s = 2`, `s = 2`,
every hypothesis `IsRankineHugoniot`, `HasLaxTwoShockCond`, `HasStrictWendroffE`, and
`HasOuterPotentialBarrier` holds, yet `φ(u_s) = 0`, refuting `0 < twForce σ uₗ s u_s`,
`HasBistableForceHyp`, `\eqref{estim2}`, `\eqref{hypphi2}`, line 1071, and the repaired lines
655/659 boundary bounds at `u_s`. Under `(H_{gn})` (`shock_hypotheses_of_gn`), `0 < twForce` holds
at `u_s`, backing the sharp endpoint positivity hypothesis `(hpos_s : 0 < twForce σ uₗ s u_s)` in
`ElasticityConvergence.lean`, `BistableForce.lean`, `Existence.lean`, and `PeriodEstimates.lean`. -/
theorem erratum_outer_barrier_endpoint_disproof :
    let σ : ℝ → ℝ := fun u ↦ 4 * u + u * (u - 1) * (u - 2)
    let uₗ : ℝ := 0
    let vₗ : ℝ := 0
    let uᵣ : ℝ := 1
    let vᵣ : ℝ := -2
    let u_s : ℝ := 2
    let s : ℝ := 2
    ContDiff ℝ 2 σ ∧ (∀ u : ℝ, 0 < deriv σ u) ∧
      uₗ < uᵣ ∧ uᵣ < u_s ∧ 0 < s ∧
      IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s ∧
      HasLaxTwoShockCond σ uₗ uᵣ s ∧
      HasStrictWendroffE σ uₗ uᵣ s ∧
      HasOuterPotentialBarrier σ uₗ uᵣ u_s s ∧
      twForce σ uₗ s u_s = 0 ∧
      ¬ (0 < twForce σ uₗ s u_s) ∧
      ¬ HasBistableForceHyp (twForce σ uₗ s) uₗ uᵣ u_s ∧
      (¬ ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Set.Ioc uᵣ u_s,
        σ u - σ uᵣ - s ^ 2 * (u - uᵣ) < -m * (u - uᵣ)) ∧
      (¬ ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Set.Ioc uᵣ u_s,
        m * (u - uᵣ) < twForce σ uₗ s u - twForce σ uₗ s uᵣ) ∧
      (∀ α : ℝ, 0 < α → ¬ ((σ u_s - σ uᵣ) / (u_s - uᵣ) < s ^ 2 - α)) ∧
      (∀ α : ℝ, 0 < α → ∃ u_lo < u_s, ∀ u ∈ Set.Ioo u_lo u_s,
        ¬ (α * (u_s - u) * (u + u_s - 2 * uᵣ) ≤
          2 * (twPotential σ uₗ uᵣ s u_s - twPotential σ uₗ uᵣ s u))) := by
  intro σ uₗ vₗ uᵣ vᵣ u_s s
  have hσ_cd : ContDiff ℝ 2 σ :=
    (contDiff_const.mul contDiff_id).add
      ((contDiff_id.mul (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const))
  have hσ_deriv : ∀ u : ℝ, HasDerivAt σ (3 * (u - 1) ^ 2 + 3) u := fun u ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 u := by
      simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * (x - 1)) (1 * (u - 1) + u * 1) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_id u).sub_const 1)
    have hd3 : HasDerivAt (fun x : ℝ ↦ x * (x - 1) * (x - 2))
        ((1 * (u - 1) + u * 1) * (u - 2) + u * (u - 1) * 1) u :=
      hd2.mul ((hasDerivAt_id u).sub_const 2)
    exact (hd1.add hd3).congr_deriv (by ring)
  have hderiv_eq : ∀ u : ℝ, deriv σ u = 3 * (u - 1) ^ 2 + 3 := fun u ↦ (hσ_deriv u).deriv
  have hderiv_pos : ∀ u : ℝ, 0 < deriv σ u := fun u ↦ by rw [hderiv_eq]; positivity
  have hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s := by
    rw [isRankineHugoniot_iff]
    dsimp [σ, uₗ, vₗ, uᵣ, vᵣ, s]
    norm_num
  have hLax : HasLaxTwoShockCond σ uₗ uᵣ s := by
    rw [hasLaxTwoShockCond_iff, hderiv_eq uᵣ, hderiv_eq uₗ]
    dsimp [uₗ, uᵣ, s]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · calc Real.sqrt (3 * (1 - 1) ^ 2 + 3) = Real.sqrt 3 := by ring_nf
        _ < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    · calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (3 * (0 - 1) ^ 2 + 3) := by
            apply Real.sqrt_lt_sqrt (by norm_num); norm_num
  have hsE : HasStrictWendroffE σ uₗ uᵣ s := by
    rw [hasStrictWendroffE_iff]
    intro u hu
    have hfac : σ u - σ uₗ - s ^ 2 * (u - uₗ) = u * (1 - u) * (2 - u) := by
      dsimp [σ, uₗ, s]; ring
    rw [hfac]
    have h1 : 0 < u := hu.1
    have h2 : 0 < 1 - u := sub_pos.mpr hu.2
    have h3 : 0 < 2 - u := by linarith [hu.2]
    positivity
  let P : ℝ → ℝ := fun u ↦ -(u - 1) ^ 4 / 4 + (u - 1) ^ 2 / 2
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (twForce σ uₗ s u) u := fun u ↦ by
    have hd4 : HasDerivAt (fun x : ℝ ↦ -(x - 1) ^ 4 / 4) (-(u - 1) ^ 3) u := by
      have h1 := (((hasDerivAt_id u).sub_const 1).pow 4).neg.div_const 4
      exact h1.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2 / 2) (u - 1) u := by
      have h1 := (((hasDerivAt_id u).sub_const 1).pow 2).div_const 2
      exact h1.congr_deriv (by simp only [id_eq, Nat.cast_ofNat]; ring)
    refine (hd4.add hd2).congr_deriv ?_
    rw [twForce_apply]
    dsimp [σ, uₗ, s]
    ring
  have hΦ_eq : ∀ u : ℝ, twPotential σ uₗ uᵣ s u = P u := fun u ↦ by
    rw [twPotential_eq_integral_twForce]
    have hc : ContinuousOn (twForce σ uₗ s) (Set.uIcc uᵣ u) :=
      (continuousOn_twForce hσ_cd.continuous.continuousOn).mono (subset_univ _)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hP_deriv z)
      hc.intervalIntegrable
    have hP1 : P uᵣ = 0 := by dsimp [P, uᵣ]; norm_num
    linarith
  have hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s := by
    rw [hasOuterPotentialBarrier_iff, hΦ_eq u_s, hΦ_eq uₗ]
    refine ⟨by norm_num [uᵣ, u_s], by dsimp [P, uₗ, u_s]; norm_num, fun u hu ↦ ?_⟩
    have hfac : σ u - σ uᵣ - s ^ 2 * (u - uᵣ) = -(u * (u - 1) * (2 - u)) := by
      dsimp [σ, uᵣ, s]; ring
    rw [hfac]
    have h1 : 0 < u := lt_trans (by norm_num [uᵣ]) hu.1
    have h2 : 0 < u - 1 := sub_pos.mpr hu.1
    have h3 : 0 < 2 - u := sub_pos.mpr hu.2
    nlinarith [mul_pos (mul_pos h1 h2) h3]
  have hφ_us : twForce σ uₗ s u_s = 0 := by
    rw [twForce_apply]; dsimp [σ, uₗ, u_s, s]; norm_num
  have hsub_us : σ u_s - σ uᵣ - s ^ 2 * (u_s - uᵣ) = 0 := by
    dsimp [σ, uᵣ, u_s, s]; norm_num
  have hus_mem : u_s ∈ Set.Ioc uᵣ u_s := ⟨hoE.1, le_rfl⟩
  refine ⟨hσ_cd, hderiv_pos, by norm_num [uₗ, uᵣ], by norm_num [uᵣ, u_s], by norm_num [s],
    hrh, hLax, hsE, hoE, hφ_us, by rw [hφ_us]; exact lt_irrefl 0,
    fun hB ↦ by linarith [hB.pos_barrier], ?_, ?_, ?_, ?_⟩
  · rintro ⟨m, hm, hbd⟩
    have h := hbd u_s hus_mem
    rw [hsub_us] at h
    dsimp [uᵣ, u_s] at h
    linarith
  · rintro ⟨m, hm, hbd⟩
    have h := hbd u_s hus_mem
    rw [hφ_us, twForce_right_of_rh hrh, sub_zero] at h
    dsimp [uᵣ, u_s] at h
    linarith
  · intro α hα hlt
    have hq : (σ u_s - σ uᵣ) / (u_s - uᵣ) = s ^ 2 := by
      dsimp [σ, uᵣ, u_s, s]; norm_num
    linarith
  · intro α hα
    refine ⟨max (3 / 2 : ℝ) (2 - α), max_lt (by norm_num [u_s]) (by dsimp [u_s]; linarith), ?_⟩
    intro u hu
    have hu_lo : (3 / 2 : ℝ) < u := lt_of_le_of_lt (le_max_left _ _) hu.1
    have hu_α : 2 - α < u := lt_of_le_of_lt (le_max_right _ _) hu.1
    have hu_hi : u < 2 := hu.2
    have h2mu_pos : 0 < 2 - u := sub_pos.mpr hu_hi
    have hu_pos : 0 < u := lt_trans (by norm_num) hu_lo
    have hdiff_eq : 2 * (twPotential σ uₗ uᵣ s u_s - twPotential σ uₗ uᵣ s u) =
        u ^ 2 * (2 - u) ^ 2 / 2 := by
      rw [hΦ_eq u_s, hΦ_eq u]
      dsimp [P, u_s]; ring
    have hlin_eq : α * (u_s - u) * (u + u_s - 2 * uᵣ) = α * (u * (2 - u)) := by
      dsimp [uᵣ, u_s]; ring
    rw [hdiff_eq, hlin_eq]
    have hlt_factor : u * (2 - u) / 2 < α := by nlinarith
    nlinarith [mul_pos hu_pos h2mu_pos]

end OuterBarrierEndpointErratum

/-! ### 4. Section 3 Errata: `defPhi3` Potential Sign (Lines 735, 752–754, 1138, 1145) -/

section DefPhi3Erratum

/-- **Disproof of `mod-disp.tex` `\eqref{defPhi3}` (line 735) and repairs (`\eqref{defnPhi}` /
`twPotential`)**: integrating `φ` from `uₗ` gives `Φ_left(u) < 0` on `(uₗ, uᵣ]`, `Φ_left(uᵣ) =
-E_max ≠ 0`, and `Φ_left(uₗ) = 0 ≠ E_max`. Under `twPotential` (`\eqref{defnPhi}`), `Φ(uᵣ) = 0`
and `Φ(uₗ) = E_max > 0`. -/
theorem erratum_defPhi3_disproof {σ : ℝ → ℝ} {uₗ uᵣ s : ℝ}
    (hlu : uₗ < uᵣ) (hσ : ContinuousOn σ (Set.Icc uₗ uᵣ))
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) :
    let Φ_left : ℝ → ℝ := fun u ↦ ∫ z in uₗ..u, twForce σ uₗ s z
    Φ_left uₗ = 0 ∧ Φ_left uₗ ≠ potentialMaxEnergy σ uₗ uᵣ s ∧
      Φ_left uᵣ = -potentialMaxEnergy σ uₗ uᵣ s ∧ Φ_left uᵣ < 0 ∧ Φ_left uᵣ ≠ 0 ∧
      (∀ u ∈ Set.Ioc uₗ uᵣ, Φ_left u < 0) ∧
      twPotential σ uₗ uᵣ s uᵣ = 0 ∧
      twPotential σ uₗ uᵣ s uₗ = potentialMaxEnergy σ uₗ uᵣ s ∧
      0 < potentialMaxEnergy σ uₗ uᵣ s ∧
      ∀ u : ℝ, twPotential σ uₗ uᵣ s u = bistablePotential (twForce σ uₗ s) uᵣ u := by
  intro Φ_left
  have hEmax_pos : 0 < potentialMaxEnergy σ uₗ uᵣ s := potentialMaxEnergy_pos hlu hsE hσ
  have h_eq : ∀ u ∈ Set.Icc uₗ uᵣ,
      Φ_left u = twPotential σ uₗ uᵣ s u - potentialMaxEnergy σ uₗ uᵣ s := fun u hu ↦ by
    rw [potentialMaxEnergy_apply, twPotential_eq_integral_twForce,
      twPotential_eq_integral_twForce]
    dsimp [Φ_left]
    have hi_lu : IntervalIntegrable (twForce σ uₗ s) volume uₗ u :=
      (continuousOn_twForce (hσ.mono (by
        rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2))).intervalIntegrable
    have hi_ur : IntervalIntegrable (twForce σ uₗ s) volume u uᵣ :=
      (continuousOn_twForce (hσ.mono (by
        rw [uIcc_of_le hu.2]; exact Icc_subset_Icc_left hu.1))).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi_lu hi_ur
    have hsym_u : ∫ z in uᵣ..u, twForce σ uₗ s z = -(∫ z in u..uᵣ, twForce σ uₗ s z) :=
      intervalIntegral.integral_symm u uᵣ
    have hsym_l : ∫ z in uᵣ..uₗ, twForce σ uₗ s z = -(∫ z in uₗ..uᵣ, twForce σ uₗ s z) :=
      intervalIntegral.integral_symm uₗ uᵣ
    rw [hsym_u, hsym_l]
    linarith
  have h_l0 : Φ_left uₗ = 0 := by dsimp [Φ_left]; simp
  have h_r : Φ_left uᵣ = -potentialMaxEnergy σ uₗ uᵣ s := by
    rw [h_eq uᵣ (right_mem_Icc.mpr hlu.le), twPotential_right, zero_sub]
  refine ⟨h_l0, by rw [h_l0]; exact hEmax_pos.ne, h_r, by linarith, by linarith, fun u hu ↦ ?_,
    twPotential_right σ uₗ uᵣ s, rfl, hEmax_pos, fun u ↦ by
      rw [twPotential_eq_integral_twForce, bistablePotential_apply]⟩
  rw [h_eq u (Ioc_subset_Icc_self hu)]
  have hlt := strictAntiOn_twPotential_left hlu hsE hσ (left_mem_Icc.mpr hlu.le)
    (Ioc_subset_Icc_self hu) hu.1
  rw [← potentialMaxEnergy_apply] at hlt
  linarith

/-- Concrete non-vacuity witness for `erratum_defPhi3_disproof` on `σ(u) = √u`, `uₗ = 4`,
`uᵣ = 5`, `s = √(√5 - 2)` (lines 735, 752–754, 1138, 1145). -/
theorem erratum_defPhi3_sqrtStress_disproof :
    let σ : ℝ → ℝ := Real.sqrt
    let uₗ : ℝ := 4
    let uᵣ : ℝ := 5
    let s : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    let Φ_left : ℝ → ℝ := fun u ↦ ∫ z in uₗ..u, twForce σ uₗ s z
    Φ_left uₗ = 0 ∧ Φ_left uₗ ≠ potentialMaxEnergy σ uₗ uᵣ s ∧
      Φ_left uᵣ = -potentialMaxEnergy σ uₗ uᵣ s ∧ Φ_left uᵣ < 0 ∧
      (∀ u ∈ Set.Ioc uₗ uᵣ, Φ_left u < 0) ∧
      twPotential σ uₗ uᵣ s uᵣ = 0 ∧
      twPotential σ uₗ uᵣ s uₗ = potentialMaxEnergy σ uₗ uᵣ s ∧
      0 < potentialMaxEnergy σ uₗ uᵣ s := by
  intro σ uₗ uᵣ s Φ_left
  obtain ⟨hσ_cd, _, _, hlu, _, _, _, hsE, _, _, _, _, _⟩ := sqrtStress_witness
  have hσ_cont : ContinuousOn σ (Set.Icc uₗ uᵣ) :=
    hσ_cd.continuousOn.mono fun u hu ↦ hu.1
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, _⟩ := erratum_defPhi3_disproof hlu hσ_cont hsE
  exact ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩

end DefPhi3Erratum

/-! ### 5. Section 3.1 Errata: Well Endpoints (Line 864) and Middle Integral (Line 867) -/

section MiddleIntegralErratum

/-- **Disproof and repair of `mod-disp.tex` line 864 (closed-well endpoints)**: on the closed
interval `[uᵣ - α, uᵣ + β]`, `Φ(uᵣ) = 0` refutes `0 < Φ(u)`, while `Φ(uᵣ - α) = Φ(uᵣ + β) = E_m`
refutes `Φ(u) < E_m`. The repaired statements are `0 ≤ Φ(u) ≤ E_m` on `[uᵣ - α, uᵣ + β]`,
`0 < Φ(u)` for `u ≠ uᵣ`, and `Φ(u) < E_m` on the open interval `(uᵣ - α, uᵣ + β)`. -/
theorem erratum_well_potential_endpoints_disproof {σ : ℝ → ℝ}
    {uₗ vₗ uᵣ vᵣ u_s s α β E_m : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hσ : ContinuousOn σ (Set.Icc uₗ u_s))
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_lo : uₗ ≤ uᵣ - α) (hβ_hi : uᵣ + β ≤ u_s)
    (hΦα : twPotential σ uₗ uᵣ s (uᵣ - α) = E_m)
    (hΦβ : twPotential σ uₗ uᵣ s (uᵣ + β) = E_m) :
    uᵣ ∈ Set.Icc (uᵣ - α) (uᵣ + β) ∧
      (uᵣ - α) ∈ Set.Icc (uᵣ - α) (uᵣ + β) ∧
      (uᵣ + β) ∈ Set.Icc (uᵣ - α) (uᵣ + β) ∧
      twPotential σ uₗ uᵣ s uᵣ = 0 ∧
      ¬ (0 < twPotential σ uₗ uᵣ s uᵣ) ∧
      ¬ (twPotential σ uₗ uᵣ s (uᵣ - α) < E_m) ∧
      ¬ (twPotential σ uₗ uᵣ s (uᵣ + β) < E_m) ∧
      (∀ u ∈ Set.Icc (uᵣ - α) (uᵣ + β),
        0 ≤ twPotential σ uₗ uᵣ s u ∧ twPotential σ uₗ uᵣ s u ≤ E_m) ∧
      (∀ u ∈ Set.Ioo (uᵣ - α) (uᵣ + β), twPotential σ uₗ uᵣ s u < E_m) ∧
      (∀ u ∈ Set.Icc (uᵣ - α) (uᵣ + β), u ≠ uᵣ → 0 < twPotential σ uₗ uᵣ s u) := by
  have hur_mem : uᵣ ∈ Set.Icc (uᵣ - α) (uᵣ + β) := ⟨by linarith, by linarith⟩
  have hlo_mem : uᵣ - α ∈ Set.Icc (uᵣ - α) (uᵣ + β) := ⟨le_rfl, by linarith⟩
  have hhi_mem : uᵣ + β ∈ Set.Icc (uᵣ - α) (uᵣ + β) := ⟨by linarith, le_rfl⟩
  refine ⟨hur_mem, hlo_mem, hhi_mem, twPotential_right σ uₗ uᵣ s,
    by rw [twPotential_right]; exact lt_irrefl 0, by linarith [hΦα], by linarith [hΦβ],
    fun u hu ↦ ⟨twPotential_nonneg_of_mem_Icc hlu hsE hO hrh hσ
        ⟨hα_lo.trans hu.1, hu.2.trans hβ_hi⟩, ?_⟩,
    fun u hu ↦ twPotential_lt_of_mem_Ioo_well hlu hsE hO hrh hσ hα_lo hβ_hi hΦα hΦβ hu,
    fun u hu hne ↦ twPotential_pos_of_mem_Icc_ne hlu hsE hO hrh hσ
      ⟨hα_lo.trans hu.1, hu.2.trans hβ_hi⟩ hne⟩
  rcases le_or_gt u uᵣ with hle | hgt
  · rw [← hΦα]
    exact (strictAntiOn_twPotential_left hlu hsE
      (hσ.mono (Icc_subset_Icc_right hO.1.le))).antitoneOn
      ⟨hα_lo, by linarith⟩ ⟨hα_lo.trans hu.1, hle⟩ hu.1
  · rw [← hΦβ]
    exact (strictMonoOn_twPotential_right hO hrh
      (hσ.mono (Icc_subset_Icc_left hlu.le))).monotoneOn
      ⟨hgt.le, hu.2.trans hβ_hi⟩ ⟨by linarith, hβ_hi⟩ hu.2

/-- **Disproof of `mod-disp.tex` line 867 when `β < α`**: the upper bound `≤ (β - α) / √(2(E -
E_m))` is negative while the integral on `[uᵣ - α, uᵣ + β]` is strictly positive and satisfies
`middle_integral_bounds` with length `α + β`. -/
theorem erratum_middle_integral_disproof_of_lt {σ : ℝ → ℝ}
    {uₗ vₗ uᵣ vᵣ u_s s α β E_m E : ℝ}
    (hlu : uₗ < uᵣ) (hsE : HasStrictWendroffE σ uₗ uᵣ s)
    (hO : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hσ : ContinuousOn σ (Set.Icc uₗ u_s))
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_lo : uₗ ≤ uᵣ - α) (hβ_hi : uᵣ + β ≤ u_s)
    (hΦα : twPotential σ uₗ uᵣ s (uᵣ - α) = E_m)
    (hΦβ : twPotential σ uₗ uᵣ s (uᵣ + β) = E_m)
    (hEm_pos : 0 < E_m) (hE : E ∈ Set.Ioo E_m (potentialMaxEnergy σ uₗ uᵣ s))
    (hβα : β < α) :
    let I := ∫ u in (uᵣ - α)..(uᵣ + β), (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹
    (β - α) / Real.sqrt (2 * (E - E_m)) < 0 ∧
      0 < (α + β) / Real.sqrt (2 * E) ∧
      (α + β) / Real.sqrt (2 * E) < I ∧
      I < (α + β) / Real.sqrt (2 * (E - E_m)) ∧
      ¬ (I ≤ (β - α) / Real.sqrt (2 * (E - E_m))) := by
  intro I
  obtain ⟨hlo, hhi⟩ := middle_integral_bounds hlu hsE hO hrh hσ hα_pos hβ_pos hα_lo hβ_hi
    hΦα hΦβ hEm_pos ⟨hE.1.le, hE.2⟩
  have h1 : (β - α) / Real.sqrt (2 * (E - E_m)) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hβα) (Real.sqrt_pos.mpr (by linarith [hE.1]))
  have h2 : 0 < (α + β) / Real.sqrt (2 * E) :=
    div_pos (add_pos hα_pos hβ_pos) (Real.sqrt_pos.mpr (by linarith [hEm_pos, hE.1]))
  have h3 := hhi hE.1
  exact ⟨h1, h2, hlo, h3, by linarith⟩

private lemma sqrtStress_outerBarrier_lt_six {u_s : ℝ}
    (hO : HasOuterPotentialBarrier Real.sqrt 4 5 u_s (Real.sqrt (Real.sqrt 5 - 2))) :
    u_s < 6 := by
  obtain ⟨u_s0, hO0, hus0_lt, _⟩ := erratum_boundary_quotient_disproof
  obtain ⟨_, _, _, _, _, hrh, _, _, _, _, _⟩ := sqrtStress_witness
  rcases lt_trichotomy u_s u_s0 with hlt | rfl | hgt
  · have hmono := strictMonoOn_twPotential_right hO0 hrh Real.continuous_sqrt.continuousOn
      ⟨hO.1.le, hlt.le⟩ (right_mem_Icc.mpr hO0.1.le) hlt
    linarith [hO.2.1, hO0.2.1]
  · exact hus0_lt
  · have hmono := strictMonoOn_twPotential_right hO hrh Real.continuous_sqrt.continuousOn
      ⟨hO0.1.le, hgt.le⟩ (right_mem_Icc.mpr hO.1.le) hgt
    linarith [hO.2.1, hO0.2.1]

/-- **Unconditional disproof of `mod-disp.tex` line 867 on the benchmark `σ(u) = √u`, `uₗ = 4`,
`uᵣ = 5`, `s = √(√5 - 2)`**: valid convex wells exist, and for **every** well `(α, β, E_m)` on
`[4, u_s]` (`u_s < 6`), asymmetry of `Φ` forces `β < α`, refuting the upper bound of line 867 for
every `E ∈ (E_m, E_max)`. -/
theorem erratum_middle_integral_sqrtStress_disproof :
    let σ : ℝ → ℝ := Real.sqrt
    let uₗ : ℝ := 4
    let uᵣ : ℝ := 5
    let s : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    (∃ u_s α β E_m : ℝ, HasOuterPotentialBarrier σ uₗ uᵣ u_s s ∧
      0 < α ∧ 0 < β ∧ 0 < E_m ∧ uₗ ≤ uᵣ - α ∧ uᵣ + β ≤ u_s ∧
      twPotential σ uₗ uᵣ s (uᵣ - α) = E_m ∧ twPotential σ uₗ uᵣ s (uᵣ + β) = E_m ∧
      E_m < potentialMaxEnergy σ uₗ uᵣ s) ∧
    ∀ u_s α β E_m : ℝ, HasOuterPotentialBarrier σ uₗ uᵣ u_s s →
      0 < α → 0 < β → 0 < E_m → uₗ ≤ uᵣ - α → uᵣ + β ≤ u_s →
      twPotential σ uₗ uᵣ s (uᵣ - α) = E_m → twPotential σ uₗ uᵣ s (uᵣ + β) = E_m →
      E_m < potentialMaxEnergy σ uₗ uᵣ s →
      β < α ∧ ∀ E ∈ Set.Ioo E_m (potentialMaxEnergy σ uₗ uᵣ s),
        let I := ∫ u in (uᵣ - α)..(uᵣ + β), (Real.sqrt (2 * (E - twPotential σ uₗ uᵣ s u)))⁻¹
        (β - α) / Real.sqrt (2 * (E - E_m)) < 0 ∧
          (α + β) / Real.sqrt (2 * E) < I ∧
          I < (α + β) / Real.sqrt (2 * (E - E_m)) ∧
          ¬ (I ≤ (β - α) / Real.sqrt (2 * (E - E_m))) := by
  intro σ uₗ uᵣ s
  obtain ⟨_, _, _, hlu, _, hrh, hLax, hsE, _, _, u_s0, hoE0, _⟩ := sqrtStress_witness
  have hU_sub : Set.Icc uₗ u_s0 ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦
    lt_of_lt_of_le (by norm_num [uₗ]) hu.1
  have hσ_cd1 : ContDiffOn ℝ 1 σ (Set.Ioi (0 : ℝ)) := fun u hu ↦
    (Real.contDiffAt_sqrt (ne_of_gt hu)).contDiffWithinAt
  obtain ⟨α₀, β₀, Em₀, hα₀, hβ₀, hEm₀, hlo₀, hhi₀, hΦα₀, hΦβ₀, hmax₀, _⟩ :=
    exists_convex_well_params hlu hLax hsE hoE0 hrh isOpen_Ioi hU_sub hσ_cd1
  refine ⟨⟨u_s0, α₀, β₀, Em₀, hoE0, hα₀, hβ₀, hEm₀, hlo₀.le, hhi₀.le, hΦα₀, hΦβ₀, hmax₀⟩, ?_⟩
  intro u_s α β E_m hO hα_pos hβ_pos hEm_pos hα_lo hβ_hi hΦα hΦβ hEm_max
  have hus_lt_6 : u_s < 6 := sqrtStress_outerBarrier_lt_six hO
  have hβ_lt_1 : β < 1 := by dsimp [uᵣ] at hβ_hi; linarith
  have h5mβ_mem : uᵣ - β ∈ Set.Icc uₗ uᵣ := ⟨by dsimp [uₗ, uᵣ]; linarith, by linarith⟩
  have h5mα_mem : uᵣ - α ∈ Set.Icc uₗ uᵣ := ⟨hα_lo, by linarith⟩
  have hσ_cont_all : ContinuousOn σ (Set.Icc uₗ u_s) := Real.continuous_sqrt.continuousOn
  have hσ_cont_L : ContinuousOn σ (Set.Icc uₗ uᵣ) := Real.continuous_sqrt.continuousOn
  let g : ℝ → ℝ := fun x ↦ twPotential σ uₗ uᵣ s (uᵣ - x) - twPotential σ uₗ uᵣ s (uᵣ + x)
  have hg_deriv : ∀ x ∈ Set.Icc 0 β,
      HasDerivAt g (Real.sqrt (uᵣ - x) + Real.sqrt (uᵣ + x) - 2 * Real.sqrt uᵣ) x := by
    intro x hx
    have hmx_pos : 0 < uᵣ - x := by dsimp [uᵣ]; linarith [hx.2]
    have hpx_pos : 0 < uᵣ + x := by dsimp [uᵣ]; linarith [hx.1]
    have hΦL := (hasDerivAt_twPotential_of_continuousOn isOpen_Ioi hmx_pos
      Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn (uₗ := uₗ)
      (uᵣ := uᵣ) (s := s) (u := uᵣ - x)).comp x ((hasDerivAt_const x uᵣ).sub (hasDerivAt_id x))
    have hΦR := (hasDerivAt_twPotential_of_continuousOn isOpen_Ioi hpx_pos
      Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn (uₗ := uₗ)
      (uᵣ := uᵣ) (s := s) (u := uᵣ + x)).comp x ((hasDerivAt_const x uᵣ).add (hasDerivAt_id x))
    refine (hΦL.sub hΦR).congr_deriv ?_
    rw [twForce_eq_sub_right_of_rh hrh, twForce_eq_sub_right_of_rh hrh]
    ring
  have hg_anti : StrictAntiOn g (Set.Icc 0 β) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 β)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hg_deriv x (Ioo_subset_Icc_self hx)).deriv]
    have h5mx_pos : 0 ≤ uᵣ - x := by dsimp [uᵣ]; linarith [hx.2]
    have h5px_pos : 0 ≤ uᵣ + x := by dsimp [uᵣ]; linarith [hx.1]
    have hprod_lt : (uᵣ - x) * (uᵣ + x) < 25 := by dsimp [uᵣ]; nlinarith [hx.1]
    have hrt_prod : Real.sqrt ((uᵣ - x) * (uᵣ + x)) < 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_lt_sqrt (mul_nonneg h5mx_pos h5px_pos) (by norm_num; linarith)
    have hsum_sq : (Real.sqrt (uᵣ - x) + Real.sqrt (uᵣ + x)) ^ 2 <
        (2 * Real.sqrt uᵣ) ^ 2 := by
      have hsq1 : (Real.sqrt (uᵣ - x)) ^ 2 = uᵣ - x := Real.sq_sqrt h5mx_pos
      have hsq2 : (Real.sqrt (uᵣ + x)) ^ 2 = uᵣ + x := Real.sq_sqrt h5px_pos
      have hsqr : (Real.sqrt uᵣ) ^ 2 = uᵣ := Real.sq_sqrt (by norm_num [uᵣ])
      have hmul : Real.sqrt (uᵣ - x) * Real.sqrt (uᵣ + x) =
          Real.sqrt ((uᵣ - x) * (uᵣ + x)) := (Real.sqrt_mul h5mx_pos _).symm
      dsimp [uᵣ] at hsq1 hsq2 hsqr ⊢
      nlinarith
    have hpos_sum : 0 ≤ Real.sqrt (uᵣ - x) + Real.sqrt (uᵣ + x) := by positivity
    have hpos_r : 0 ≤ 2 * Real.sqrt uᵣ := by positivity
    have hlt_abs : |Real.sqrt (uᵣ - x) + Real.sqrt (uᵣ + x)| < |2 * Real.sqrt uᵣ| :=
      sq_lt_sq.mp hsum_sq
    rw [abs_of_nonneg hpos_sum, abs_of_nonneg hpos_r] at hlt_abs
    linarith
  have hgβ_neg : g β < 0 := by
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hg_anti (left_mem_Icc.mpr hβ_pos.le) (right_mem_Icc.mpr hβ_pos.le) hβ_pos
  have hΦ_lt : twPotential σ uₗ uᵣ s (uᵣ - β) < twPotential σ uₗ uᵣ s (uᵣ - α) := by
    dsimp [g] at hgβ_neg; linarith [hΦα, hΦβ]
  have hβα : β < α := by
    by_contra hle; push Not at hle
    have hmono := (strictAntiOn_twPotential_left hlu hsE hσ_cont_L).antitoneOn
      h5mβ_mem h5mα_mem (by linarith)
    linarith
  refine ⟨hβα, fun E hE ↦ ?_⟩
  obtain ⟨h1, _, h3, h4, h5⟩ := erratum_middle_integral_disproof_of_lt hlu hsE hO hrh hσ_cont_all
    hα_pos hβ_pos hα_lo hβ_hi hΦα hΦβ hEm_pos hE hβα
  exact ⟨h1, h3, h4, h5⟩

end MiddleIntegralErratum

/-! ### 6. Section 3.2 Errata: Small-Energy Exponential Decay Factor 2 (Lines 1107–1110) -/

section SmallEnergyDecayErratum

/-- **Disproof of `mod-disp.tex` lines 1107–1110 (`E' ≥ -c E` and `E(τ) ≥ E(τ₀) e^{-c(τ-τ₀)}`)
and sharp repairs**: whenever a damped bistable solution crosses `uᵣ` (`u τ₀ = uᵣ`, `u' τ₀ ≠ 0`)
with `c > 0`, `E'(τ₀) = -2 c E(τ₀) < -c E(τ₀)` and `E(τ) < E(τ₀) exp(-c(τ - τ₀))` on an open
interval `(τ₀, τ₁)`, while the repaired factor-`2` bounds hold everywhere. -/
theorem erratum_small_energy_decay_disproof {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c τ₀ : ℝ}
    {u : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Set.Icc uₗ u_s ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c)
    (hu : ODE.IsDampedSecondOrderSolution φ c u) (hu_mem : ∀ τ, u τ ∈ Set.Icc uₗ u_s)
    (hcross : u τ₀ = uᵣ) (hvel : deriv u τ₀ ≠ 0) :
    let E : ℝ → ℝ := fun τ ↦ bistableEnergy φ uᵣ (u τ) (deriv u τ)
    0 < E τ₀ ∧ deriv E τ₀ = -2 * c * E τ₀ ∧ deriv E τ₀ < -c * E τ₀ ∧
      (∃ τ₁ > τ₀, ∀ τ ∈ Set.Ioo τ₀ τ₁, E τ < E τ₀ * Real.exp (-c * (τ - τ₀))) ∧
      (∀ τ : ℝ, -2 * c * E τ ≤ deriv E τ) ∧
      ∀ τ ≥ τ₀, E τ₀ * Real.exp (-2 * c * (τ - τ₀)) ≤ E τ := by
  intro E
  have hE0_val : E τ₀ = (deriv u τ₀) ^ 2 / 2 := by
    simp [E, bistableEnergy_apply, hcross]
  have hE0_pos : 0 < E τ₀ := by rw [hE0_val]; exact div_pos (sq_pos_of_ne_zero hvel) two_pos
  have hdE : ∀ τ : ℝ, HasDerivAt E (-c * (deriv u τ) ^ 2) τ := fun τ ↦
    hasDerivAt_bistableEnergy_along_sol hU_open hU_sub hφ.continuousOn h.lt_mid.le
      h.lt_barrier.le (hu.on univ) trivial (hu_mem τ)
  have hdE0 : deriv E τ₀ = -2 * c * E τ₀ := by
    rw [(hdE τ₀).deriv, hE0_val]; ring
  have hdE0_lt : deriv E τ₀ < -c * E τ₀ := by rw [hdE0]; nlinarith
  let g : ℝ → ℝ := fun τ ↦ Real.exp (c * τ) * E τ
  have hg_deriv : HasDerivAt g (Real.exp (c * τ₀) * (-c * E τ₀)) τ₀ := by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (c * τ)) (c * Real.exp (c * τ₀)) τ₀ := by
      simpa [mul_comm] using ((hasDerivAt_id τ₀).const_mul c).exp
    have hmul := hexp.mul (hdE τ₀)
    refine hmul.congr_deriv ?_
    have hsq : (deriv u τ₀) ^ 2 = 2 * E τ₀ := by rw [hE0_val]; ring
    rw [hsq]; ring
  have hg_slope : Tendsto (fun τ ↦ (g τ - g τ₀) / (τ - τ₀)) (𝓝[≠] τ₀)
      (𝓝 (Real.exp (c * τ₀) * (-c * E τ₀))) := by
    exact (hasDerivAt_iff_tendsto_slope.mp hg_deriv).congr'
      (Eventually.of_forall fun τ ↦ slope_def_field g τ₀ τ)
  have hneg_lim : Real.exp (c * τ₀) * (-c * E τ₀) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (by nlinarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_slope
    (-(Real.exp (c * τ₀) * (-c * E τ₀))) (neg_pos.mpr hneg_lim)
  have hinterval : ∀ τ ∈ Set.Ioo τ₀ (τ₀ + δ), E τ < E τ₀ * Real.exp (-c * (τ - τ₀)) := by
    intro τ hτ
    have hne : τ ≠ τ₀ := hτ.1.ne'
    have hdist : dist τ τ₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]; linarith [hτ.2]
    have hsl := hball hne hdist
    rw [Real.dist_eq, abs_lt] at hsl
    have hslope_neg : (g τ - g τ₀) / (τ - τ₀) < 0 := by linarith [hsl.2]
    have hg_lt : g τ < g τ₀ := by
      have hmul := mul_neg_of_neg_of_pos hslope_neg (sub_pos.mpr hτ.1)
      rw [div_mul_cancel₀ _ (sub_pos.mpr hτ.1).ne'] at hmul
      linarith
    have hmul := mul_lt_mul_of_pos_left hg_lt (Real.exp_pos (-c * τ))
    have hlhs : Real.exp (-c * τ) * g τ = E τ := by
      dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    have hrhs : Real.exp (-c * τ) * g τ₀ = E τ₀ * Real.exp (-c * (τ - τ₀)) := by
      dsimp [g]
      calc Real.exp (-c * τ) * (Real.exp (c * τ₀) * E τ₀)
          = E τ₀ * (Real.exp (-c * τ) * Real.exp (c * τ₀)) := by ring
        _ = E τ₀ * Real.exp (-c * (τ - τ₀)) := by rw [← Real.exp_add]; ring_nf
    linarith
  refine ⟨hE0_pos, hdE0, hdE0_lt, ⟨τ₀ + δ, by linarith, hinterval⟩,
    fun τ ↦ bistableEnergy_deriv_ge_neg_two_mul hU_open hU_sub hφ.continuousOn h hc.le
      (hu.on univ) trivial (hu_mem τ),
    fun τ hτ ↦ bistableEnergy_ge_exp_neg_two_mul hU_open hU_sub hφ.continuousOn h hc.le hτ
      (hu.on (Set.Icc τ₀ τ)) fun t _ ↦ hu_mem t⟩

/-- **Concrete small-energy disproof of lines 1107–1110 on the benchmark traveling wave**
(`σ(u) = √u`, `uₗ = 4`, `uᵣ = 5`, `s = √(√5 - 2)`, `ε = 1/100`, `δ = 1`, `c = s/100`): for **every**
small-energy threshold `E_m > 0`, there exist `τ₀ < τ₁` such that the mechanical energy remains in
`(0, E_m)` throughout `[τ₀, τ₁]` while violating `E'(τ₀) ≥ -c E(τ₀)` and `E(τ) ≥ E(τ₀) e^{-c(τ-τ₀)}`
on `(τ₀, τ₁)`. -/
theorem erratum_small_energy_decay_sqrtStress_disproof :
    let σ : ℝ → ℝ := Real.sqrt
    let uₗ : ℝ := 4
    let uᵣ : ℝ := 5
    let s : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    let vₗ : ℝ := 1
    let vᵣ : ℝ := 1 - s
    let c : ℝ := s * (1 / 100) / Real.sqrt 1
    ∃ u v : ℝ → ℝ, IsElasticityTravelingWave σ (1 / 100) 1 s uₗ vₗ uᵣ vᵣ u v ∧
      ∀ {E_m : ℝ}, 0 < E_m → ∃ τ₀ τ₁ : ℝ, τ₀ < τ₁ ∧
        let E : ℝ → ℝ := fun τ ↦ bistableEnergy (twForce σ uₗ s) uᵣ (u τ) (deriv u τ)
        (∀ τ ∈ Set.Icc τ₀ τ₁, E τ ∈ Set.Ioo 0 E_m) ∧
          deriv E τ₀ < -c * E τ₀ ∧
          (∀ τ ∈ Set.Ioo τ₀ τ₁, E τ < E τ₀ * Real.exp (-c * (τ - τ₀))) ∧
          ∀ τ ≥ τ₀, E τ₀ * Real.exp (-2 * c * (τ - τ₀)) ≤ E τ := by
  intro σ uₗ uᵣ s vₗ vᵣ c
  obtain ⟨_, _, _, hlu, _, hrh, hLax, hsE, _, _, u_s, hoE, hpos_us⟩ := sqrtStress_witness
  have hsub : Set.Icc uₗ u_s ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦
    lt_of_lt_of_le (by norm_num [uₗ]) hx.1
  have hσ_cd : ContDiffOn ℝ 1 σ (Set.Ioi (0 : ℝ)) := fun x hx ↦
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have hφ_cd : ContDiffOn ℝ 1 (twForce σ uₗ s) (Set.Ioi (0 : ℝ)) :=
    ((hσ_cd.sub contDiffOn_const).sub
      (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))).neg
  obtain ⟨u, v, htw, hu_Ioo, _, _⟩ := exists_unique_travelingWave_twoShock_of_mem
    isOpen_Ioi (convex_Ioi (0 : ℝ)) hsub hσ_cd (ε := 1 / 100) (δ := 1) (by norm_num) one_pos
    hlu hrh hLax hsE hoE
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have h5_lt : Real.sqrt 5 < 9 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_sq : s ^ 2 = Real.sqrt 5 - 2 := Real.sq_sqrt (sub_pos.mpr h5_gt).le
  have hα_abs : |saddleAlphaRight σ uᵣ s| = s ^ 2 - 1 / (2 * Real.sqrt 5) := by
    rw [abs_of_neg hLax.saddleAlphaRight_neg, saddleAlphaRight_apply,
      (Real.hasDerivAt_sqrt (by norm_num [uᵣ] : uᵣ ≠ 0)).deriv]
    ring
  have hα_lb : 1 / 200 < |saddleAlphaRight σ uᵣ s| := by
    rw [hα_abs, hs_sq]
    have h5_223' : (223 / 100 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : 1 / (2 * Real.sqrt 5) < 50 / 223 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hunder : c ^ 2 < 4 * |saddleAlphaRight σ uᵣ s| := by
    have hc2 : c ^ 2 < 1 / 50 := by
      dsimp [c]
      rw [Real.sqrt_one, div_one, mul_pow, hs_sq]
      linarith
    linarith [hα_lb]
  have hosc := oscillatory_tail_travelingWave_twoShock isOpen_Ioi
    (by norm_num [uₗ] : uₗ ∈ Set.Ioi (0 : ℝ)) (by norm_num [uᵣ] : uᵣ ∈ Set.Ioi (0 : ℝ))
    hσ_cd hlu hLax htw hunder
  obtain ⟨_, _, hu_ode⟩ := ode_of_isElasticityTravelingWave htw
    (hσ_cd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (by norm_num [uₗ])))
    (hσ_cd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (by norm_num [uᵣ])))
  have hB : HasBistableForceHyp (twForce σ uₗ s) uₗ uᵣ u_s :=
    hasBistableForceHyp_twForce hlu hrh hLax hsE hoE hpos_us
  obtain ⟨_, _, _, _, _, _, _, hE_top⟩ := bistable_heteroclinic_confinement_and_limits
    isOpen_Ioi hsub hφ_cd hB hc_pos hu_ode (fun τ ↦ Ioo_subset_Icc_self (hu_Ioo τ))
    htw.2.2.2.1 htw.2.2.2.2.1
  refine ⟨u, v, htw, fun {E_m} hEm ↦ ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hE_top.eventually (Iio_mem_nhds hEm))
  obtain ⟨τ_a, hτ_a_gt, hua⟩ := (hosc T).2
  obtain ⟨τ_b, hτ_b_gt, hub⟩ := (hosc τ_a).1
  obtain ⟨τ₀, hτ₀_mem, hcross⟩ := intermediate_value_Icc hτ_b_gt.le
    hu_ode.continuous.continuousOn ⟨hua.le, hub.le⟩
  have hvel : deriv u τ₀ ≠ 0 := fun hcrit ↦
    (bistable_heteroclinic_crit_dichotomy isOpen_Ioi hsub hφ_cd hB hu_ode hu_Ioo
      htw.2.2.2.1 hcrit).1 hcross
  obtain ⟨hE0_pos, _, hdE0_lt, ⟨τ₁, hτ₁_gt, hlt_exp⟩, _, hge_exp⟩ :=
    erratum_small_energy_decay_disproof isOpen_Ioi hsub hφ_cd hB hc_pos hu_ode
      (fun τ ↦ Ioo_subset_Icc_self (hu_Ioo τ)) hcross hvel
  have hE0_lt : bistableEnergy (twForce σ uₗ s) uᵣ (u τ₀) (deriv u τ₀) < E_m :=
    hT τ₀ (hτ_a_gt.le.trans hτ₀_mem.1)
  refine ⟨τ₀, τ₁, hτ₁_gt, fun τ hτ ↦ ⟨?_, ?_⟩, hdE0_lt, hlt_exp, hge_exp⟩
  · have hmul : 0 < bistableEnergy (twForce σ uₗ s) uᵣ (u τ₀) (deriv u τ₀) *
        Real.exp (-2 * c * (τ - τ₀)) := mul_pos hE0_pos (Real.exp_pos _)
    exact hmul.trans_le (hge_exp τ hτ.1)
  · have hanti := bistableEnergy_antitone_on isOpen_Ioi hsub hφ_cd.continuousOn hlu.le
      hoE.1.le hc_pos.le hτ.1 (hu_ode.on (Set.Icc τ₀ τ)) fun t _ ↦ Ioo_subset_Icc_self (hu_Ioo t)
    exact hanti.trans_lt hE0_lt

end SmallEnergyDecayErratum

/-! ### 7. Section 3.4 Erratum: Linearized Restoring Coefficient `α = φ(u_+)` (Line 1214) -/

section LinearizedAlphaErratum

/-- **Disproof and repair of `mod-disp.tex` line 1214 (`α = φ(u_+) > 0`)**: under
Rankine–Hugoniot and `(H_L)`, `φ(uᵣ) = 0` whereas the true linearization coefficient at `uᵣ` is
`ω₀ = φ'(uᵣ) = s² - σ'(uᵣ) > 0`, for which `linearizedElasticityWave A ω₀ c β` solves
`u'' + c u' + ω₀ u = 0` when `c² < 4 ω₀`. -/
theorem erratum_linearized_alpha_disproof {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : HasLaxTwoShockCond σ uₗ uᵣ s) :
    twForce σ uₗ s uᵣ = 0 ∧ ¬ (0 < twForce σ uₗ s uᵣ) ∧
      deriv (twForce σ uₗ s) uᵣ = s ^ 2 - deriv σ uᵣ ∧
      0 < deriv (twForce σ uₗ s) uᵣ ∧
      ∀ {A c β : ℝ}, c ^ 2 < 4 * deriv (twForce σ uₗ s) uᵣ →
        ODE.IsDampedSecondOrderSolution (fun u ↦ deriv (twForce σ uₗ s) uᵣ * u) c
          (linearizedElasticityWave A (deriv (twForce σ uₗ s) uᵣ) c β) :=
  ⟨twForce_right_of_rh hrh, by rw [twForce_right_of_rh hrh]; exact lt_irrefl 0,
    deriv_twForce (differentiableAt_of_deriv_ne_zero hL.2.1.ne'), hL.deriv_twForce_right_pos,
    fun hunder ↦ linearizedElasticityWave_solves_ode hunder⟩

/-- Concrete non-vacuity benchmark witness for `erratum_linearized_alpha_disproof` on
`σ(u) = √u`, `uₗ = 4`, `uᵣ = 5`, `s = √(√5 - 2)`. -/
theorem erratum_linearized_alpha_sqrtStress_disproof :
    let σ : ℝ → ℝ := Real.sqrt
    let uₗ : ℝ := 4
    let uᵣ : ℝ := 5
    let s : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    twForce σ uₗ s uᵣ = 0 ∧ ¬ (0 < twForce σ uₗ s uᵣ) ∧
      deriv (twForce σ uₗ s) uᵣ = s ^ 2 - 1 / (2 * Real.sqrt 5) ∧
      0 < deriv (twForce σ uₗ s) uᵣ := by
  intro σ uₗ uᵣ s
  obtain ⟨_, _, _, _, _, hrh, hLax, _, _, _, _, _, _⟩ := sqrtStress_witness
  obtain ⟨h1, h2, h3, h4, _⟩ := erratum_linearized_alpha_disproof hrh hLax
  rw [(Real.hasDerivAt_sqrt (by norm_num [uᵣ] : uᵣ ≠ 0)).deriv] at h3
  change deriv (twForce σ uₗ s) uᵣ = s ^ 2 - 1 / (2 * Real.sqrt 5) at h3
  exact ⟨h1, h2, h3, h4⟩

end LinearizedAlphaErratum

end Papers.arxiv_2301_00197
