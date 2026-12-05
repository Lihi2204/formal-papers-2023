module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2311_03165.LiquidEstimates

/-!
# Liquid-Phase Fixed-Point Solution and Parametric Continuity

Contraction proof, unique fixed-point solution `StefanJoule.liquidSol`, and parametric continuity
of the rescaled solution `StefanJoule.liquidRescale` and boundary functionals `integE1`, `auxI`,
`fluxQ` on `(α₀, xiBar1Rep ...)` for Section 3 of Julieta Bollati, Adriana C. Briozzo,
Stanislav N. Kharin, and Targyn A. Nauryz, *Mathematical model of thermal phenomena of closure
electrical contact with Joule heat source and nonlinear thermal coefficients* (`arXiv:2311.03165`,
`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`, lines 729–776 and
846–902).

## Main declarations

* **Contraction and fixed point**: `StefanJoule.contractingWith_liquidOp`,
  `StefanJoule.existsUnique_liquidOp_fixedPt`.
* **Unique liquid solution**: `StefanJoule.liquidSol`, `StefanJoule.liquidSol_def`,
  `StefanJoule.continuous_liquidSol`, `StefanJoule.liquidSol_continuousOn`,
  `StefanJoule.liquidSol_eq`, `StefanJoule.liquidSol_right`, `StefanJoule.liquidSol_eq_of_eq`.
* **Parametric continuity**: `StefanJoule.liquidRescale`, `StefanJoule.liquidRescale_def`,
  `StefanJoule.liquidRescale_apply`, `StefanJoule.continuousOn_liquidSol_rescale`,
  `StefanJoule.continuousOn_integE1_liquidSol`, `StefanJoule.continuousOn_auxI_liquidSol`,
  `StefanJoule.continuousOn_fluxQ_liquidSol`.

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* `\label{th1}` (`\eqref{64}`): `StefanJoule.contractingWith_liquidOp`.
* `\label{th1-a}` (`\eqref{33}`): `StefanJoule.existsUnique_liquidOp_fixedPt`,
  `StefanJoule.liquidSol`, `StefanJoule.liquidSol_eq`, `StefanJoule.liquidSol_eq_of_eq`.
* `\label{existencia-xi}` (continuity of liquid-phase boundary terms):
  `StefanJoule.continuousOn_liquidSol_rescale`, `StefanJoule.continuousOn_integE1_liquidSol`,
  `StefanJoule.continuousOn_auxI_liquidSol`, `StefanJoule.continuousOn_fluxQ_liquidSol`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

private lemma lip_nonneg {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x y, |f x - f y| ≤ C * |x - y|) : 0 ≤ C := by
  simpa using (abs_nonneg (f 1 - f 0)).trans (hf 1 0)

private lemma intervalIntegral_affine_unit (f : ℝ → ℝ) (a b : ℝ) :
    ∫ v in a..b, f v = (b - a) * ∫ r in (0 : ℝ)..1, f (a + r * (b - a)) := by
  have h1 : (b - a) * ∫ r in (0 : ℝ)..1, f (a + r * (b - a)) =
      ∫ x in (0 : ℝ)..(b - a), f (a + x) := by
    simpa [smul_eq_mul] using
      intervalIntegral.smul_integral_comp_mul_right (fun x ↦ f (a + x)) (b - a) (a := 0) (b := 1)
  rw [h1, intervalIntegral.integral_comp_add_left f a]; simp

/-! ### Contraction and fixed point of `liquidOp` -/

/-- Contraction property of `StefanJoule.liquidOp` for `α₀ < ξ < xiBar1Rep ...`. -/
theorem contractingWith_liquidOp {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hLt : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hL₁pos : ∀ x, 0 < L₁ x) (hαξ : α₀ < ξ)
    (hξbar : ξ < xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) :
    ContractingWith
      ⟨epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ,
        epsilon1Rep_nonneg hP.le hLm hNM.le ((hK₁ 0).1.trans (hK₁ 0).2)
          (by simpa using (abs_nonneg (N₁ 1 - N₁ 0)).trans (hN₁lip 1 0))
          hLt.le (by simpa using (abs_nonneg (K₁ 1 - K₁ 0)).trans (hK₁lip 1 0)) hα₀ hαξ.le⟩
      (liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ.le hcN₁ hcL₁ hcK₁ hL₁pos) := by
  have hKM : 0 ≤ K_M := (hK₁ 0).1.trans (hK₁ 0).2
  have hNt := lip_nonneg hN₁lip; have hKt := lip_nonneg hK₁lip
  have heps0 := epsilon1Rep_nonneg (a := a) (k := k) hP.le hLm hNM.le hKM hNt hLt.le hKt hα₀ hαξ.le
  refine ⟨epsilon1Rep_lt_one ha hP hLm hNM hKM hNt hLt hKt hα₀ hαξ.le hξbar,
    LipschitzWith.of_dist_le_mul fun u₁ v₁ ↦ ?_⟩
  change dist _ _ ≤ epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ * dist u₁ v₁
  rw [ContinuousMap.dist_le (mul_nonneg heps0 (dist_nonneg : 0 ≤ dist u₁ v₁))]
  intro η
  rw [Real.dist_eq, liquidOp_apply, liquidOp_apply]
  have hchi_ξ := abs_chi1_sub_le (a := a) hα₀ hαξ.le ⟨hαξ.le, le_rfl⟩ hLm hL₁ hN₁ hN₁lip hL₁lip
    u₁ v₁
  have hchi_η := abs_chi1_sub_le (a := a) hα₀ hαξ.le η.2 hLm hL₁ hN₁ hN₁lip hL₁lip u₁ v₁
  have hchi_mono := (strictMonoOn_tildeChi1 a hLm hNM.le hNt hLt hα₀).monotoneOn
    η.2.1 hαξ.le η.2.2
  have hphi := abs_phi1_sub_phi1_sub_le (a := a) (k := k) hα₀ hαξ.le η.2 hLm hL₁ hN₁ hK₁
    hN₁lip hL₁lip hK₁lip u₁ v₁
  have htri := (abs_sub _ _).trans (add_le_add hchi_ξ
    (hchi_η.trans (mul_le_mul_of_nonneg_right hchi_mono (dist_nonneg : 0 ≤ dist u₁ v₁))))
  have h1 : |α₀ ^ 2 * Pstar * ((chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) ξ -
          chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) ξ) -
        (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) η.1 -
          chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) η.1))| ≤
      2 * α₀ ^ 2 * Pstar * tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀ ξ * dist u₁ v₁ := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ α₀ ^ 2 * Pstar by positivity)]
    have hm := mul_le_mul_of_nonneg_left htri (show 0 ≤ α₀ ^ 2 * Pstar by positivity)
    linarith only [hm]
  rw [show (α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) ξ -
          chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) η.1) +
        (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) ξ -
          phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) η.1)) -
      (α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) ξ -
          chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) η.1) +
        (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) ξ -
          phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) η.1)) =
      α₀ ^ 2 * Pstar * ((chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) ξ -
          chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) ξ) -
        (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) η.1 -
          chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) η.1)) +
      ((phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) ξ -
          phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le u₁) η.1) -
        (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) ξ -
          phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le v₁) η.1)) by ring, epsilon1Rep_def]
  exact ((abs_add_le _ _).trans (add_le_add h1 hphi)).trans_eq (by ring)

/-- Existence and uniqueness of the fixed point of `StefanJoule.liquidOp` for
`α₀ < ξ < xiBar1Rep ...`. -/
theorem existsUnique_liquidOp_fixedPt {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hLt : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hL₁pos : ∀ x, 0 < L₁ x) (hαξ : α₀ < ξ)
    (hξbar : ξ < xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) :
    ∃! u : C(Set.Icc α₀ ξ, ℝ),
      liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ.le hcN₁ hcL₁ hcK₁ hL₁pos u = u := by
  have hcw := contractingWith_liquidOp ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁
    hN₁lip hL₁lip hK₁lip hcN₁ hcL₁ hcK₁ hL₁pos hαξ hξbar
  exact ⟨hcw.fixedPoint _, hcw.fixedPoint_isFixedPt, fun u hu ↦ hcw.fixedPoint_unique hu⟩

/-! ### Unique liquid-phase solution and parametric continuity -/

/-- Canonical liquid-phase similarity temperature profile $u_1(\eta; \xi)$ on `[α₀, ξ]`, extended
by projection outside `[α₀, ξ]`. -/
def liquidSol (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) : ℝ → ℝ :=
  fun η ↦
    if h : α₀ ≤ ξ then
      liquidExt α₀ ξ h
        (Classical.epsilon fun u : C(Set.Icc α₀ ξ, ℝ) ↦
          ∀ τ : Set.Icc α₀ ξ,
            u τ = α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ h u) ξ -
                  chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ h u) τ.1) +
                (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ h u) ξ -
                  phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ h u) τ.1)) η
    else 0

/-- Defining formula for `StefanJoule.liquidSol`. -/
theorem liquidSol_def (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ η : ℝ) :
    liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ η =
      if h : α₀ ≤ ξ then
        liquidExt α₀ ξ h
          (Classical.epsilon fun u : C(Set.Icc α₀ ξ, ℝ) ↦
            ∀ τ : Set.Icc α₀ ξ,
              u τ = α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ h u) ξ -
                    chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ h u) τ.1) +
                  (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ h u) ξ -
                    phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ h u) τ.1)) η
      else 0 := rfl

/-- Global continuity of `StefanJoule.liquidSol` in the spatial similarity variable `η`. -/
@[fun_prop]
theorem continuous_liquidSol (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) :
    Continuous (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) := by
  rw [funext fun η ↦ liquidSol_def a k Pstar N₁ L₁ K₁ α₀ ξ η]
  split_ifs with h
  · exact continuous_liquidExt α₀ ξ h _
  · exact continuous_const

/-- Continuity of `StefanJoule.liquidSol` on `[α₀, ξ]`. -/
theorem liquidSol_continuousOn (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ) :
    ContinuousOn (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) (Set.Icc α₀ ξ) :=
  (continuous_liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ).continuousOn

/-- `StefanJoule.liquidSol` satisfies the liquid-phase integral equation on `[α₀, ξ]`. -/
theorem liquidSol_eq {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ η : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hLt : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) (hαξ : α₀ < ξ)
    (hξbar : ξ < xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀)
    (hη : η ∈ Set.Icc α₀ ξ) :
    liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ η =
      α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) ξ -
          chi1 a N₁ L₁ α₀ (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) η) +
        (phi1 a k N₁ L₁ K₁ α₀ (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) ξ -
          phi1 a k N₁ L₁ K₁ α₀ (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) η) := by
  have hcN₁ := continuous_of_abs_sub_le hN₁lip; have hcL₁ := continuous_of_abs_sub_le hL₁lip
  have hcK₁ := continuous_of_abs_sub_le hK₁lip
  have hL₁pos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_liquidOp_fixedPt ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁
    hN₁lip hL₁lip hK₁lip hcN₁ hcL₁ hcK₁ hL₁pos hαξ hξbar
  let P : C(Set.Icc α₀ ξ, ℝ) → Prop := fun u ↦
    ∀ τ : Set.Icc α₀ ξ, u τ = α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le u) ξ -
        chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ.le u) τ.1) +
      (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le u) ξ -
        phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ.le u) τ.1)
  have hspec := Classical.epsilon_spec (⟨u₀, fun τ ↦ by
    rw [← liquidOp_apply (hα₀ := hα₀) (hαξ := hαξ.le) (hcN₁ := hcN₁)
      (hcL₁ := hcL₁) (hcK₁ := hcK₁) (hL₁pos := hL₁pos), hu₀]⟩ : ∃ u, P u)
  have hcongr : ∀ x ∈ Set.Icc α₀ ξ,
      liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ x = liquidExt α₀ ξ hαξ.le (Classical.epsilon P) x := by
    intro x _; rw [liquidSol_def, dite_eq_left hαξ.le]
  have hsol_η : liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ η = Classical.epsilon P ⟨η, hη⟩ := by
    rw [hcongr η hη, liquidExt_of_mem hαξ.le _ hη]
  rw [hsol_η, hspec ⟨η, hη⟩,
    chi1_congr (u₁ := liquidExt α₀ ξ hαξ.le (Classical.epsilon P))
      (v₁ := liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) (fun x hx ↦ (hcongr x hx).symm) ⟨hαξ.le, le_rfl⟩,
    chi1_congr (u₁ := liquidExt α₀ ξ hαξ.le (Classical.epsilon P))
      (v₁ := liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) (fun x hx ↦ (hcongr x hx).symm) hη,
    phi1_congr (u₁ := liquidExt α₀ ξ hαξ.le (Classical.epsilon P))
      (v₁ := liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) (fun x hx ↦ (hcongr x hx).symm) ⟨hαξ.le, le_rfl⟩,
    phi1_congr (u₁ := liquidExt α₀ ξ hαξ.le (Classical.epsilon P))
      (v₁ := liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) (fun x hx ↦ (hcongr x hx).symm) hη]

/-- `StefanJoule.liquidSol` vanishes at the free boundary `η = ξ`. -/
theorem liquidSol_right {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hLt : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) (hαξ : α₀ < ξ)
    (hξbar : ξ < xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) :
    liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ ξ = 0 := by
  simpa using liquidSol_eq ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁ hN₁lip hL₁lip hK₁lip hαξ hξbar
    ⟨hαξ.le, le_rfl⟩

/-- Uniqueness of `StefanJoule.liquidSol`: any function `u₁` continuous on `[α₀, ξ]` solving the
liquid-phase integral equation agrees with `StefanJoule.liquidSol` everywhere on `[α₀, ξ]`. -/
theorem liquidSol_eq_of_eq {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ : ℝ}
    {N₁ L₁ K₁ u₁ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hLt : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) (hαξ : α₀ < ξ)
    (hξbar : ξ < xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀)
    (hu₁_cont : ContinuousOn u₁ (Set.Icc α₀ ξ))
    (hu₁_eq : ∀ η ∈ Set.Icc α₀ ξ,
      u₁ η = α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ u₁ ξ - chi1 a N₁ L₁ α₀ u₁ η) +
          (phi1 a k N₁ L₁ K₁ α₀ u₁ ξ - phi1 a k N₁ L₁ K₁ α₀ u₁ η)) :
    ∀ η ∈ Set.Icc α₀ ξ, u₁ η = liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ η := by
  have hcN₁ := continuous_of_abs_sub_le hN₁lip; have hcL₁ := continuous_of_abs_sub_le hL₁lip
  have hcK₁ := continuous_of_abs_sub_le hK₁lip
  have hL₁pos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  let mkC : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc α₀ ξ) → C(Set.Icc α₀ ξ, ℝ) := fun g hg ↦
    ⟨fun η ↦ g η.1, hg.comp_continuous continuous_subtype_val fun η ↦ η.2⟩
  have hfix : ∀ (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc α₀ ξ)),
      (∀ η ∈ Set.Icc α₀ ξ, g η = α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ g ξ - chi1 a N₁ L₁ α₀ g η) +
        (phi1 a k N₁ L₁ K₁ α₀ g ξ - phi1 a k N₁ L₁ K₁ α₀ g η)) →
      liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ.le hcN₁ hcL₁ hcK₁ hL₁pos (mkC g hg) =
        mkC g hg := by
    intro g hg heq; ext η
    have hc : ∀ x ∈ Set.Icc α₀ ξ, liquidExt α₀ ξ hαξ.le (mkC g hg) x = g x :=
      fun x hx ↦ liquidExt_of_mem hαξ.le (mkC g hg) hx
    rw [liquidOp_apply, chi1_congr hc ⟨hαξ.le, le_rfl⟩, chi1_congr hc η.2,
      phi1_congr hc ⟨hαξ.le, le_rfl⟩, phi1_congr hc η.2]
    exact (heq η.1 η.2).symm
  have heqC := (existsUnique_liquidOp_fixedPt ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁
    hN₁lip hL₁lip hK₁lip hcN₁ hcL₁ hcK₁ hL₁pos hαξ hξbar).unique (hfix u₁ hu₁_cont hu₁_eq)
    (hfix (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ)
      (liquidSol_continuousOn a k Pstar N₁ L₁ K₁ α₀ ξ)
      fun _ hη ↦ liquidSol_eq ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁ hN₁lip hL₁lip hK₁lip
        hαξ hξbar hη)
  intro η hη; exact congrArg (fun f : C(Set.Icc α₀ ξ, ℝ) ↦ f ⟨η, hη⟩) heqC

/-- Unit-interval rescaling `τ ↦ liquidSol ... ξ (α₀ + τ * (ξ - α₀))` in `C(Set.Icc 0 1, ℝ)`. -/
def liquidRescale (a k Pstar α₀ ξ : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun τ : Set.Icc (0 : ℝ) 1 ↦ liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ (α₀ + τ.1 * (ξ - α₀)),
    (continuous_liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ).comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const))⟩

/-- Defining formula for `StefanJoule.liquidRescale`. -/
theorem liquidRescale_def (a k Pstar α₀ ξ : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) :
    liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁ =
      ⟨fun τ : Set.Icc (0 : ℝ) 1 ↦ liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ (α₀ + τ.1 * (ξ - α₀)),
        (liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁).continuous⟩ := rfl

/-- Pointwise evaluation formula for `StefanJoule.liquidRescale`. -/
@[simp, grind =]
theorem liquidRescale_apply (a k Pstar α₀ ξ : ℝ) (N₁ L₁ K₁ : ℝ → ℝ)
    (τ : Set.Icc (0 : ℝ) 1) :
    liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁ τ =
      liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ (α₀ + τ.1 * (ξ - α₀)) := rfl

private def fromUnit (α₀ ξ : ℝ) (w : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc α₀ ξ, ℝ) :=
  ⟨fun η ↦ w (Set.projIcc 0 1 zero_le_one ((η.1 - α₀) / (ξ - α₀))),
    w.continuous.comp ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
      ((continuous_subtype_val.sub continuous_const).div_const _))⟩

private def eRescale (a α₀ : ℝ) (N₁ L₁ : ℝ → ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) (ξ r : ℝ) : ℝ :=
  Real.exp (-2 * a ^ 2 * (ξ - α₀) * (r * ∫ q in (0 : ℝ)..1, (α₀ + (q * r) * (ξ - α₀)) *
    (N₁ (liquidExt 0 1 zero_le_one w (q * r)) / L₁ (liquidExt 0 1 zero_le_one w (q * r)))))

private def iRescale (a α₀ : ℝ) (N₁ L₁ K₁ : ℝ → ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) (ξ r : ℝ) : ℝ :=
  (ξ - α₀) * (r * ∫ q in (0 : ℝ)..1, K₁ (liquidExt 0 1 zero_le_one w (q * r)) /
    ((α₀ + (q * r) * (ξ - α₀)) ^ 2 * eRescale a α₀ N₁ L₁ w ξ (q * r)))

private lemma rescale_mem_Icc {α₀ ξ r : ℝ} (hαξ : α₀ ≤ ξ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    α₀ + r * (ξ - α₀) ∈ Set.Icc α₀ ξ := ⟨by nlinarith [hr.1, hαξ], by nlinarith [hr.2, hαξ]⟩

private lemma mul_mem_unit {q r : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    q * r ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hq.1 hr.1, by nlinarith [hq.1, hq.2, hr.1, hr.2]⟩

private lemma convex_mem_unit {τ r : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    τ + r * (1 - τ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hτ.1, hτ.2, hr.1], by nlinarith [hτ.1, hτ.2, hr.2]⟩

private lemma integE1_rescale_eq {a α₀ ξ r : ℝ} {N₁ L₁ u : ℝ → ℝ}
    {w : C(Set.Icc (0 : ℝ) 1, ℝ)} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (huw : ∀ (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1), u (α₀ + q * (ξ - α₀)) = w ⟨q, hq⟩) :
    integE1 a N₁ L₁ α₀ u (α₀ + r * (ξ - α₀)) = eRescale a α₀ N₁ L₁ w ξ r := by
  rw [integE1_def, eRescale, intervalIntegral_affine_unit]
  congr 1
  have hcongr : ∫ q in (0 : ℝ)..1, (α₀ + q * (α₀ + r * (ξ - α₀) - α₀)) *
        (N₁ (u (α₀ + q * (α₀ + r * (ξ - α₀) - α₀))) /
          L₁ (u (α₀ + q * (α₀ + r * (ξ - α₀) - α₀)))) =
      ∫ q in (0 : ℝ)..1, (α₀ + (q * r) * (ξ - α₀)) *
        (N₁ (liquidExt 0 1 zero_le_one w (q * r)) /
          L₁ (liquidExt 0 1 zero_le_one w (q * r))) := by
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hq
    have hqr := mul_mem_unit hq hr
    rw [liquidExt_of_mem zero_le_one w hqr, ← huw (q * r) hqr]
    have harg : α₀ + q * (α₀ + r * (ξ - α₀) - α₀) = α₀ + (q * r) * (ξ - α₀) := by ring
    rw [harg]
  rw [hcongr, show α₀ + r * (ξ - α₀) - α₀ = (ξ - α₀) * r by ring]; ring

private lemma auxI_rescale_eq {a α₀ ξ r : ℝ} {N₁ L₁ K₁ u : ℝ → ℝ}
    {w : C(Set.Icc (0 : ℝ) 1, ℝ)} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (huw : ∀ (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1), u (α₀ + q * (ξ - α₀)) = w ⟨q, hq⟩) :
    auxI a N₁ L₁ K₁ α₀ (α₀ + r * (ξ - α₀)) u = iRescale a α₀ N₁ L₁ K₁ w ξ r := by
  rw [auxI_def, iRescale, intervalIntegral_affine_unit]
  have hcongr : ∫ q in (0 : ℝ)..1, K₁ (u (α₀ + q * (α₀ + r * (ξ - α₀) - α₀))) /
        ((α₀ + q * (α₀ + r * (ξ - α₀) - α₀)) ^ 2 *
          integE1 a N₁ L₁ α₀ u (α₀ + q * (α₀ + r * (ξ - α₀) - α₀))) =
      ∫ q in (0 : ℝ)..1, K₁ (liquidExt 0 1 zero_le_one w (q * r)) /
        ((α₀ + (q * r) * (ξ - α₀)) ^ 2 * eRescale a α₀ N₁ L₁ w ξ (q * r)) := by
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hq
    have hqr := mul_mem_unit hq hr
    have harg : α₀ + q * (α₀ + r * (ξ - α₀) - α₀) = α₀ + (q * r) * (ξ - α₀) := by ring
    rw [harg, liquidExt_of_mem zero_le_one w hqr, ← huw (q * r) hqr, ← integE1_rescale_eq hqr huw]
  rw [hcongr, show α₀ + r * (ξ - α₀) - α₀ = (ξ - α₀) * r by ring]; ring

private lemma continuous_liquidExt_eval :
    Continuous (fun x : C(Set.Icc (0 : ℝ) 1, ℝ) × ℝ ↦ liquidExt 0 1 zero_le_one x.1 x.2) := by
  have heq : (fun x : C(Set.Icc (0 : ℝ) 1, ℝ) × ℝ ↦ liquidExt 0 1 zero_le_one x.1 x.2) =
      fun x ↦ x.1 (Set.projIcc 0 1 zero_le_one x.2) := rfl
  rw [heq]
  exact (continuous_eval (X := Set.Icc (0 : ℝ) 1) (Y := ℝ)).comp (continuous_fst.prodMk
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_snd))

private lemma continuousOn_eRescale {P : Type*} [TopologicalSpace P]
    {a α₀ : ℝ} {N₁ L₁ : ℝ → ℝ} {s : Set P} {ξFun : P → ℝ} {wFun : P → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hξ : ContinuousOn ξFun s) (hw : ContinuousOn wFun s)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hL₁pos : ∀ x, 0 < L₁ x) :
    ContinuousOn (fun p : P × ℝ ↦ eRescale a α₀ N₁ L₁ (wFun p.1) (ξFun p.1) p.2)
      (s ×ˢ Set.Icc (0 : ℝ) 1) := by
  let D := (s ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.uIcc (0 : ℝ) 1
  have hp_w : ContinuousOn (fun x : (P × ℝ) × ℝ ↦ wFun x.1.1) D :=
    hw.comp (continuous_fst.comp continuous_fst).continuousOn fun _ hx ↦ hx.1.1
  have hp_ξ : ContinuousOn (fun x : (P × ℝ) × ℝ ↦ ξFun x.1.1) D :=
    hξ.comp (continuous_fst.comp continuous_fst).continuousOn fun _ hx ↦ hx.1.1
  have hp_qr : ContinuousOn (fun x : (P × ℝ) × ℝ ↦ x.2 * x.1.2) D :=
    (continuous_snd.mul (continuous_snd.comp continuous_fst)).continuousOn
  have hp_ext := continuous_liquidExt_eval.comp_continuousOn (hp_w.prodMk hp_qr)
  have hF : ContinuousOn (fun x : (P × ℝ) × ℝ ↦
      (α₀ + (x.2 * x.1.2) * (ξFun x.1.1 - α₀)) *
        (N₁ (liquidExt 0 1 zero_le_one (wFun x.1.1) (x.2 * x.1.2)) /
          L₁ (liquidExt 0 1 zero_le_one (wFun x.1.1) (x.2 * x.1.2)))) D :=
    (continuousOn_const.add (hp_qr.mul (hp_ξ.sub continuousOn_const))).mul
      ((hcN₁.continuousOn.comp hp_ext (mapsTo_image _ _)).div
        (hcL₁.continuousOn.comp hp_ext (mapsTo_image _ _)) fun _ _ ↦ (hL₁pos _).ne')
  exact Real.continuous_exp.continuousOn.comp
    ((continuousOn_const.mul ((hξ.comp continuous_fst.continuousOn
      fun _ (hp : _ ∈ s ×ˢ Set.Icc (0 : ℝ) 1) ↦ hp.1).sub
      continuousOn_const)).mul (continuous_snd.continuousOn.mul
        (continuousOn_intervalIntegral_param hF))) fun _ _ ↦ Set.mem_univ _

private lemma continuousOn_iRescale {P : Type*} [TopologicalSpace P]
    {a α₀ : ℝ} {N₁ L₁ K₁ : ℝ → ℝ} (s : Set P) {ξFun : P → ℝ}
    {wFun : P → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hα₀ : 0 < α₀) (hξ : ContinuousOn ξFun s) (hξ_ge : ∀ p ∈ s, α₀ ≤ ξFun p)
    (hw : ContinuousOn wFun s)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hL₁pos : ∀ x, 0 < L₁ x) :
    ContinuousOn (fun p : P × ℝ ↦ iRescale a α₀ N₁ L₁ K₁ (wFun p.1) (ξFun p.1) p.2)
      (s ×ˢ Set.Icc (0 : ℝ) 1) := by
  let D := (s ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.uIcc (0 : ℝ) 1
  have he := continuousOn_eRescale (a := a) (α₀ := α₀) hξ hw hcN₁ hcL₁ hL₁pos
  have hp_w : ContinuousOn (fun x : (P × ℝ) × ℝ ↦ wFun x.1.1) D :=
    hw.comp (continuous_fst.comp continuous_fst).continuousOn fun _ hx ↦ hx.1.1
  have hp_ξ : ContinuousOn (fun x : (P × ℝ) × ℝ ↦ ξFun x.1.1) D :=
    hξ.comp (continuous_fst.comp continuous_fst).continuousOn fun _ hx ↦ hx.1.1
  have hp_qr : ContinuousOn (fun x : (P × ℝ) × ℝ ↦ x.2 * x.1.2) D :=
    (continuous_snd.mul (continuous_snd.comp continuous_fst)).continuousOn
  have hp_ext := continuous_liquidExt_eval.comp_continuousOn (hp_w.prodMk hp_qr)
  have hp_e : ContinuousOn (fun x : (P × ℝ) × ℝ ↦
      eRescale a α₀ N₁ L₁ (wFun x.1.1) (ξFun x.1.1) (x.2 * x.1.2)) D :=
    he.comp ((continuous_fst.comp continuous_fst).continuousOn.prodMk hp_qr) fun x hx ↦ by
      rw [Set.mem_prod, Set.uIcc_of_le zero_le_one] at hx; exact ⟨hx.1.1, mul_mem_unit hx.2 hx.1.2⟩
  have hF : ContinuousOn (fun x : (P × ℝ) × ℝ ↦
      K₁ (liquidExt 0 1 zero_le_one (wFun x.1.1) (x.2 * x.1.2)) /
        ((α₀ + (x.2 * x.1.2) * (ξFun x.1.1 - α₀)) ^ 2 *
          eRescale a α₀ N₁ L₁ (wFun x.1.1) (ξFun x.1.1) (x.2 * x.1.2))) D :=
    (hcK₁.continuousOn.comp hp_ext (mapsTo_image _ _)).div
      (((continuousOn_const.add (hp_qr.mul (hp_ξ.sub continuousOn_const))).pow 2).mul hp_e)
      fun x hx ↦ by
        rw [Set.mem_prod, Set.uIcc_of_le zero_le_one] at hx
        have h1 : 0 ≤ ξFun x.1.1 - α₀ := sub_nonneg.mpr (hξ_ge _ hx.1.1)
        have hpos : 0 < α₀ + (x.2 * x.1.2) * (ξFun x.1.1 - α₀) := by
          nlinarith [(mul_mem_unit hx.2 hx.1.2).1]
        exact mul_ne_zero (pow_ne_zero 2 hpos.ne') (Real.exp_pos _).ne'
  exact ((hξ.comp continuous_fst.continuousOn
    fun _ (hp : _ ∈ s ×ˢ Set.Icc (0 : ℝ) 1) ↦ hp.1).sub continuousOn_const).mul
    (continuous_snd.continuousOn.mul (continuousOn_intervalIntegral_param hF))

private def liquidTVal (a k Pstar α₀ α₀' ξ₀' : ℝ) (hle : α₀' ≤ ξ₀') (N₁ L₁ K₁ : ℝ → ℝ)
    (w : C(Set.Icc (0 : ℝ) 1, ℝ)) (p : ℝ × Set.Icc (0 : ℝ) 1) : ℝ :=
  let ξ := (Set.projIcc α₀' ξ₀' hle p.1).1
  α₀ ^ 2 * Pstar * ((ξ - α₀) * (1 - p.2.1) * ∫ r in (0 : ℝ)..1,
    eRescale a α₀ N₁ L₁ w ξ (p.2.1 + r * (1 - p.2.1)) /
      ((α₀ + (p.2.1 + r * (1 - p.2.1)) * (ξ - α₀)) ^ 2 *
        L₁ (liquidExt 0 1 zero_le_one w (p.2.1 + r * (1 - p.2.1))))) +
  k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * (ξ - α₀) * (1 - p.2.1) * ∫ r in (0 : ℝ)..1,
    (eRescale a α₀ N₁ L₁ w ξ (p.2.1 + r * (1 - p.2.1)) /
      ((α₀ + (p.2.1 + r * (1 - p.2.1)) * (ξ - α₀)) ^ 2 *
        L₁ (liquidExt 0 1 zero_le_one w (p.2.1 + r * (1 - p.2.1))))) *
      iRescale a α₀ N₁ L₁ K₁ w ξ (p.2.1 + r * (1 - p.2.1))

private lemma continuous_liquidTVal {a k Pstar α₀ α₀' ξ₀' : ℝ} (hα₀ : 0 < α₀) (hα₀' : α₀ ≤ α₀')
    (hle : α₀' ≤ ξ₀') {N₁ L₁ K₁ : ℝ → ℝ} (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁pos : ∀ x, 0 < L₁ x) (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Continuous (liquidTVal a k Pstar α₀ α₀' ξ₀' hle N₁ L₁ K₁ w) := by
  let ξProj : ℝ → ℝ := fun ξ ↦ (Set.projIcc α₀' ξ₀' hle ξ).1
  have hξProj_cont : Continuous ξProj := continuous_subtype_val.comp continuous_projIcc
  have hξProj_ge : ∀ ξ : ℝ, α₀ ≤ ξProj ξ := fun ξ ↦ hα₀'.trans (Set.projIcc α₀' ξ₀' hle ξ).2.1
  have he := continuousOn_eRescale (a := a) (α₀ := α₀) (N₁ := N₁) (L₁ := L₁)
    (hξProj_cont.continuousOn (s := Set.univ))
    (continuousOn_const (s := Set.univ) (c := w)) hcN₁ hcL₁ hL₁pos
  have hi := continuousOn_iRescale (a := a) (α₀ := α₀) (N₁ := N₁) (L₁ := L₁) (K₁ := K₁)
    Set.univ hα₀ (hξProj_cont.continuousOn (s := Set.univ)) (fun ξ _ ↦ hξProj_ge ξ)
    (continuousOn_const (s := Set.univ) (c := w)) hcN₁ hcL₁ hcK₁ hL₁pos
  let D := (Set.univ : Set (ℝ × Set.Icc (0 : ℝ) 1)) ×ˢ Set.uIcc (0 : ℝ) 1
  let hcomb_fn : (ℝ × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun x ↦ x.1.2.1 + x.2 * (1 - x.1.2.1)
  have hcomb : ContinuousOn hcomb_fn D :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).add
      (continuous_snd.mul (continuous_const.sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))).continuousOn
  have hF1 : ContinuousOn (fun x : (ℝ × Set.Icc (0 : ℝ) 1) × ℝ ↦
      eRescale a α₀ N₁ L₁ w (ξProj x.1.1) (hcomb_fn x) /
        ((α₀ + hcomb_fn x * (ξProj x.1.1 - α₀)) ^ 2 *
          L₁ (liquidExt 0 1 zero_le_one w (hcomb_fn x)))) D := by
    have h_e := he.comp ((continuous_fst.comp continuous_fst).continuousOn.prodMk hcomb)
      fun x hx ↦ by
        rw [Set.mem_prod, Set.uIcc_of_le zero_le_one] at hx
        exact ⟨trivial, convex_mem_unit x.1.2.2 hx.2⟩
    have h_L := hcL₁.continuousOn.comp
      ((continuous_liquidExt 0 1 zero_le_one w).continuousOn.comp hcomb (mapsTo_image _ _))
      (mapsTo_image _ _)
    refine h_e.div (((continuousOn_const.add (hcomb.mul ((hξProj_cont.comp
      (continuous_fst.comp continuous_fst)).continuousOn.sub continuousOn_const))).pow 2).mul
      h_L) fun x hx ↦ ?_
    rw [Set.mem_prod, Set.uIcc_of_le zero_le_one] at hx
    have h1 : 0 ≤ ξProj x.1.1 - α₀ := sub_nonneg.mpr (hξProj_ge x.1.1)
    have hpos : 0 < α₀ + hcomb_fn x * (ξProj x.1.1 - α₀) := by
      nlinarith [(convex_mem_unit x.1.2.2 hx.2).1]
    exact mul_ne_zero (pow_ne_zero 2 hpos.ne') (hL₁pos _).ne'
  have h_i : ContinuousOn (fun x : (ℝ × Set.Icc (0 : ℝ) 1) × ℝ ↦
      iRescale a α₀ N₁ L₁ K₁ w (ξProj x.1.1) (hcomb_fn x)) D :=
    hi.comp ((continuous_fst.comp continuous_fst).continuousOn.prodMk hcomb) fun x hx ↦ by
      rw [Set.mem_prod, Set.uIcc_of_le zero_le_one] at hx
      exact ⟨trivial, convex_mem_unit x.1.2.2 hx.2⟩
  rw [← continuousOn_univ]
  have hξ_p := (hξProj_cont.comp
    (continuous_fst : Continuous fun p : ℝ × Set.Icc (0 : ℝ) 1 ↦ p.1)).continuousOn
    (s := Set.univ)
  have hτ_p := (continuous_subtype_val.comp continuous_snd).continuousOn
    (s := (Set.univ : Set (ℝ × Set.Icc (0 : ℝ) 1)))
  exact (continuousOn_const.mul (((hξ_p.sub continuousOn_const).mul
    (continuousOn_const.sub hτ_p)).mul (continuousOn_intervalIntegral_param hF1))).add
    (((continuousOn_const.mul (hξ_p.sub continuousOn_const)).mul
      (continuousOn_const.sub hτ_p)).mul (continuousOn_intervalIntegral_param (hF1.mul h_i)))

private lemma liquidTVal_eq_op {a k Pstar α₀ α₀' ξ₀' : ℝ} (hα₀ : 0 < α₀)
    (hle : α₀' ≤ ξ₀') {N₁ L₁ K₁ : ℝ → ℝ} (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁pos : ∀ x, 0 < L₁ x)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc α₀' ξ₀') (hαξ : α₀ < ξ) (w : C(Set.Icc (0 : ℝ) 1, ℝ))
    (τ : Set.Icc (0 : ℝ) 1) :
    liquidTVal a k Pstar α₀ α₀' ξ₀' hle N₁ L₁ K₁ w (ξ, τ) =
      liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ.le hcN₁ hcL₁ hcK₁ hL₁pos
        (fromUnit α₀ ξ w) ⟨α₀ + τ.1 * (ξ - α₀), rescale_mem_Icc hαξ.le τ.2⟩ := by
  let u := liquidExt α₀ ξ hαξ.le (fromUnit α₀ ξ w)
  have huw : ∀ (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1),
      liquidExt α₀ ξ hαξ.le (fromUnit α₀ ξ w) (α₀ + q * (ξ - α₀)) = w ⟨q, hq⟩ := by
    intro q hq
    rw [liquidExt_of_mem hαξ.le (fromUnit α₀ ξ w) (rescale_mem_Icc hαξ.le hq)]
    change w (Set.projIcc 0 1 zero_le_one ((α₀ + q * (ξ - α₀) - α₀) / (ξ - α₀))) = w ⟨q, hq⟩
    rw [show (α₀ + q * (ξ - α₀) - α₀) / (ξ - α₀) = q by field_simp [(sub_pos.mpr hαξ).ne']; ring,
      Set.projIcc_of_mem zero_le_one hq]
  have hτmem := rescale_mem_Icc hαξ.le τ.2
  have hI1 := integrable_chi1_Icc (a := a) hα₀ hτmem.1 hL₁pos hcN₁ hcL₁
    (continuous_liquidExt α₀ ξ hαξ.le (fromUnit α₀ ξ w))
  have hI2 : IntervalIntegrable (fun v ↦ integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v)))
      volume (α₀ + τ.1 * (ξ - α₀)) ξ :=
    ((continuous_integE1_of_continuous a α₀ (continuous_liquidExt α₀ ξ hαξ.le
      (fromUnit α₀ ξ w)) hcN₁ hcL₁ hL₁pos).continuousOn.div
      ((continuousOn_pow 2).mul (hcL₁.comp (continuous_liquidExt α₀ ξ hαξ.le
        (fromUnit α₀ ξ w))).continuousOn) (s := Set.Icc (α₀ + τ.1 * (ξ - α₀)) ξ)
      fun _ hv ↦ mul_ne_zero (pow_ne_zero 2 (hα₀.trans_le (hτmem.1.trans hv.1)).ne')
        (hL₁pos _).ne').intervalIntegrable_of_Icc hτmem.2
  have hchi_eq : chi1 a N₁ L₁ α₀ u ξ - chi1 a N₁ L₁ α₀ u (α₀ + τ.1 * (ξ - α₀)) =
      (ξ - α₀) * (1 - τ.1) * ∫ r in (0 : ℝ)..1,
        eRescale a α₀ N₁ L₁ w ξ (τ.1 + r * (1 - τ.1)) /
          ((α₀ + (τ.1 + r * (1 - τ.1)) * (ξ - α₀)) ^ 2 *
            L₁ (liquidExt 0 1 zero_le_one w (τ.1 + r * (1 - τ.1)))) := by
    rw [chi1_def, chi1_def, ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
      show ∀ x y : ℝ, x + y - x = y from fun x y ↦ by ring, intervalIntegral_affine_unit,
      show ξ - (α₀ + τ.1 * (ξ - α₀)) = (ξ - α₀) * (1 - τ.1) by ring]
    congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hconv := convex_mem_unit τ.2 hr
    rw [show α₀ + τ.1 * (ξ - α₀) + r * ((ξ - α₀) * (1 - τ.1)) =
        α₀ + (τ.1 + r * (1 - τ.1)) * (ξ - α₀) by ring,
      integE1_rescale_eq hconv huw, liquidExt_of_mem zero_le_one w hconv,
      show liquidExt α₀ ξ hαξ.le (fromUnit α₀ ξ w) (α₀ + (τ.1 + r * (1 - τ.1)) * (ξ - α₀)) =
        w ⟨τ.1 + r * (1 - τ.1), hconv⟩ from huw _ hconv]
  have hphi_eq : phi1 a k N₁ L₁ K₁ α₀ u ξ - phi1 a k N₁ L₁ K₁ α₀ u (α₀ + τ.1 * (ξ - α₀)) =
      k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * (ξ - α₀) * (1 - τ.1) * ∫ r in (0 : ℝ)..1,
        (eRescale a α₀ N₁ L₁ w ξ (τ.1 + r * (1 - τ.1)) /
          ((α₀ + (τ.1 + r * (1 - τ.1)) * (ξ - α₀)) ^ 2 *
            L₁ (liquidExt 0 1 zero_le_one w (τ.1 + r * (1 - τ.1))))) *
          iRescale a α₀ N₁ L₁ K₁ w ξ (τ.1 + r * (1 - τ.1)) := by
    rw [phi1_sub_eq_integral hα₀ hτmem.1 hτmem.2 (continuous_liquidExt α₀ ξ hαξ.le
      (fromUnit α₀ ξ w)).continuousOn hcN₁ hcL₁ hcK₁ hL₁pos, intervalIntegral_affine_unit,
      show ξ - (α₀ + τ.1 * (ξ - α₀)) = (ξ - α₀) * (1 - τ.1) by ring, ← mul_assoc, ← mul_assoc]
    congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hconv := convex_mem_unit τ.2 hr
    rw [show α₀ + τ.1 * (ξ - α₀) + r * ((ξ - α₀) * (1 - τ.1)) =
        α₀ + (τ.1 + r * (1 - τ.1)) * (ξ - α₀) by ring,
      integE1_rescale_eq hconv huw, auxI_rescale_eq hconv huw,
      liquidExt_of_mem zero_le_one w hconv,
      show liquidExt α₀ ξ hαξ.le (fromUnit α₀ ξ w) (α₀ + (τ.1 + r * (1 - τ.1)) * (ξ - α₀)) =
        w ⟨τ.1 + r * (1 - τ.1), hconv⟩ from huw _ hconv]
  rw [liquidOp_apply]; dsimp only [liquidTVal]
  rw [show (Set.projIcc α₀' ξ₀' hle ξ).1 = ξ by simp [Set.projIcc_of_mem hle hξ], ← hchi_eq,
    ← hphi_eq]

/-- Parametric continuity of the rescaled unique liquid solution
`ξ ↦ liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁` on `(α₀, xiBar1Rep ...)` into `C(Set.Icc 0 1, ℝ)`. -/
theorem continuousOn_liquidSol_rescale {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hLt : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) :
    ContinuousOn (fun ξ ↦ liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁)
      (Set.Ioo α₀ (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀)) := by
  have hcN₁ := continuous_of_abs_sub_le hN₁lip; have hcL₁ := continuous_of_abs_sub_le hL₁lip
  have hcK₁ := continuous_of_abs_sub_le hK₁lip
  have hL₁pos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hKM : 0 ≤ K_M := (hK₁ 0).1.trans (hK₁ 0).2
  have hNt := lip_nonneg hN₁lip; have hKt := lip_nonneg hK₁lip
  set xibar := xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀
  intro ξ₀ hξ₀
  set α₀' := (α₀ + ξ₀) / 2; set ξ₀' := (ξ₀ + xibar) / 2
  have hα₀' : α₀ < α₀' := by dsimp only [α₀']; linarith [hξ₀.1]
  have hα'ξ₀ : α₀' < ξ₀ := by dsimp only [α₀']; linarith [hξ₀.1]
  have hξ₀ξ' : ξ₀ < ξ₀' := by dsimp only [ξ₀']; linarith [hξ₀.2]
  have hξ'bar : ξ₀' < xibar := by dsimp only [ξ₀']; linarith [hξ₀.2]
  have hle : α₀' ≤ ξ₀' := (hα'ξ₀.trans hξ₀ξ').le
  let T : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ξ w ↦
    ⟨fun τ ↦ liquidTVal a k Pstar α₀ α₀' ξ₀' hle N₁ L₁ K₁ w (ξ, τ),
      (continuous_liquidTVal hα₀ hα₀'.le hle hcN₁ hcL₁ hcK₁ hL₁pos w).comp
        (continuous_const.prodMk continuous_id)⟩
  let K : ℝ≥0 := ⟨epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ₀',
    epsilon1Rep_nonneg hP.le hLm hNM.le hKM hNt hLt.le hKt hα₀ (hα₀'.trans (hα'ξ₀.trans hξ₀ξ')).le⟩
  have hK_lt : K < 1 := epsilon1Rep_lt_one ha hP hLm hNM hKM hNt hLt hKt hα₀
    (hα₀'.trans (hα'ξ₀.trans hξ₀ξ')).le hξ'bar
  have hLip : ∀ ξ ∈ Set.Icc α₀' ξ₀', LipschitzWith K (T ξ) := by
    intro ξ hξ
    have hαξ : α₀ < ξ := hα₀'.trans_le hξ.1
    have hcw := contractingWith_liquidOp ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁
      hN₁lip hL₁lip hK₁lip hcN₁ hcL₁ hcK₁ hL₁pos hαξ (hξ.2.trans_lt hξ'bar)
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    refine (ContinuousMap.dist_le
      (mul_nonneg (NNReal.coe_nonneg K) (dist_nonneg : 0 ≤ dist w₁ w₂))).mpr fun τ ↦ ?_
    rw [Real.dist_eq]
    change |liquidTVal a k Pstar α₀ α₀' ξ₀' hle N₁ L₁ K₁ w₁ (ξ, τ) -
        liquidTVal a k Pstar α₀ α₀' ξ₀' hle N₁ L₁ K₁ w₂ (ξ, τ)| ≤ (K : ℝ) * dist w₁ w₂
    rw [liquidTVal_eq_op hα₀ hle hcN₁ hcL₁ hcK₁ hL₁pos hξ hαξ w₁ τ,
      liquidTVal_eq_op hα₀ hle hcN₁ hcL₁ hcK₁ hL₁pos hξ hαξ w₂ τ, ← Real.dist_eq]
    have hfrom : dist (fromUnit α₀ ξ w₁) (fromUnit α₀ ξ w₂) ≤ dist w₁ w₂ :=
      (ContinuousMap.dist_le (dist_nonneg : 0 ≤ dist w₁ w₂)).mpr fun η ↦
        ContinuousMap.dist_apply_le_dist (Set.projIcc 0 1 zero_le_one ((η.1 - α₀) / (ξ - α₀)))
    have heps_mono := (strictMonoOn_epsilon1Rep (a := a) (k := k) hP hLm hNM.le hKM hNt hLt hKt
      hα₀).monotoneOn hαξ.le (hαξ.le.trans hξ.2) hξ.2
    calc dist (liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ.le hcN₁ hcL₁ hcK₁ hL₁pos
            (fromUnit α₀ ξ w₁) ⟨α₀ + τ.1 * (ξ - α₀), rescale_mem_Icc hαξ.le τ.2⟩)
          (liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ.le hcN₁ hcL₁ hcK₁ hL₁pos
            (fromUnit α₀ ξ w₂) ⟨α₀ + τ.1 * (ξ - α₀), rescale_mem_Icc hαξ.le τ.2⟩)
        ≤ dist (liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ.le hcN₁ hcL₁ hcK₁ hL₁pos
              (fromUnit α₀ ξ w₁))
            (liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ.le hcN₁ hcL₁ hcK₁ hL₁pos
              (fromUnit α₀ ξ w₂)) := ContinuousMap.dist_apply_le_dist _
      _ ≤ epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ *
            dist (fromUnit α₀ ξ w₁) (fromUnit α₀ ξ w₂) := hcw.2.dist_le_mul _ _
      _ ≤ (K : ℝ) * dist w₁ w₂ := mul_le_mul heps_mono hfrom dist_nonneg (NNReal.coe_nonneg K)
  have hFix : ∀ ξ ∈ Set.Icc α₀' ξ₀',
      Function.IsFixedPt (T ξ) (liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁) := by
    intro ξ hξ; have hαξ : α₀ < ξ := hα₀'.trans_le hξ.1; ext τ
    change liquidTVal a k Pstar α₀ α₀' ξ₀' hle N₁ L₁ K₁
      (liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁) (ξ, τ) = _
    rw [liquidTVal_eq_op hα₀ hle hcN₁ hcL₁ hcK₁ hL₁pos hξ hαξ _ τ, liquidOp_apply]
    have hcongr : ∀ η ∈ Set.Icc α₀ ξ,
        liquidExt α₀ ξ hαξ.le (fromUnit α₀ ξ (liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁)) η =
          liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ η := by
      intro η hη
      rw [liquidExt_of_mem hαξ.le _ hη]
      have hdiv : (η - α₀) / (ξ - α₀) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hη.1) (sub_pos.mpr hαξ).le,
          (div_le_one (sub_pos.mpr hαξ)).mpr (sub_le_sub_right hη.2 α₀)⟩
      change liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁
        (Set.projIcc 0 1 zero_le_one ((η - α₀) / (ξ - α₀))) = _
      rw [Set.projIcc_of_mem zero_le_one hdiv, liquidRescale_apply,
        show α₀ + ((η - α₀) / (ξ - α₀)) * (ξ - α₀) = η by
          field_simp [(sub_pos.mpr hαξ).ne']; ring]
    rw [chi1_congr hcongr ⟨hαξ.le, le_rfl⟩, chi1_congr hcongr (rescale_mem_Icc hαξ.le τ.2),
      phi1_congr hcongr ⟨hαξ.le, le_rfl⟩, phi1_congr hcongr (rescale_mem_Icc hαξ.le τ.2)]
    exact (liquidSol_eq ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁ hN₁lip hL₁lip hK₁lip hαξ
      (hξ.2.trans_lt hξ'bar) (rescale_mem_Icc hαξ.le τ.2)).symm
  have hCont : ∀ w : C(Set.Icc (0 : ℝ) 1, ℝ), ContinuousOn (fun ξ ↦ T ξ w) (Set.Icc α₀' ξ₀') :=
    fun w ↦ (ContinuousMap.continuous_of_continuous_uncurry (fun ξ ↦ T ξ w)
      (continuous_liquidTVal hα₀ hα₀'.le hle hcN₁ hcL₁ hcK₁ hL₁pos w)).continuousOn
  exact ((continuousOn_fixedPt_of_param hK_lt hLip hFix hCont).continuousAt
    (Icc_mem_nhds hα'ξ₀ hξ₀ξ')).continuousWithinAt

/-- Continuity of `ξ ↦ integE1 a N₁ L₁ α₀ (liquidSol ... ξ) ξ` on `(α₀, xiBar1Rep ...)`. -/
theorem continuousOn_integE1_liquidSol {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hLt : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) :
    ContinuousOn
      (fun ξ ↦ integE1 a N₁ L₁ α₀ (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ) ξ)
      (Set.Ioo α₀ (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀)) := by
  have hsol := continuousOn_liquidSol_rescale (k := k) (Pstar := Pstar) (K_M := K_M)
    (Ktilde₁ := Ktilde₁) ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁ hN₁lip hL₁lip hK₁lip
  have he := continuousOn_eRescale (a := a) (α₀ := α₀)
    (s := Set.Ioo α₀ (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀))
    continuousOn_id hsol (continuous_of_abs_sub_le hN₁lip) (continuous_of_abs_sub_le hL₁lip)
    (fun x ↦ hLm.trans_le (hL₁ x))
  refine (he.comp (continuous_id.prodMk continuous_const).continuousOn
    fun ξ hξ ↦ ⟨hξ, zero_le_one, le_rfl⟩).congr ?_
  intro ξ _
  simpa using integE1_rescale_eq (a := a) (N₁ := N₁) (L₁ := L₁)
    (w := liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁) ⟨zero_le_one, le_rfl⟩ fun _ _ ↦ rfl

/-- Continuity of `ξ ↦ auxI a N₁ L₁ K₁ α₀ ξ (liquidSol ... ξ)` on `(α₀, xiBar1Rep ...)`. -/
theorem continuousOn_auxI_liquidSol {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hLt : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) :
    ContinuousOn
      (fun ξ ↦ auxI a N₁ L₁ K₁ α₀ ξ (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ))
      (Set.Ioo α₀ (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀)) := by
  have hsol := continuousOn_liquidSol_rescale (k := k) (Pstar := Pstar) (K_M := K_M)
    (Ktilde₁ := Ktilde₁) ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁ hN₁lip hL₁lip hK₁lip
  have hi := continuousOn_iRescale (a := a) (α₀ := α₀)
    (Set.Ioo α₀ (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀))
    hα₀ continuousOn_id (fun ξ hξ ↦ hξ.1.le) hsol (continuous_of_abs_sub_le hN₁lip)
    (continuous_of_abs_sub_le hL₁lip) (continuous_of_abs_sub_le hK₁lip)
    (fun x ↦ hLm.trans_le (hL₁ x))
  refine (hi.comp (continuous_id.prodMk continuous_const).continuousOn
    fun ξ hξ ↦ ⟨hξ, zero_le_one, le_rfl⟩).congr ?_
  intro ξ _
  simpa using auxI_rescale_eq (a := a) (N₁ := N₁) (L₁ := L₁) (K₁ := K₁)
    (w := liquidRescale a k Pstar α₀ ξ N₁ L₁ K₁) ⟨zero_le_one, le_rfl⟩ fun _ _ ↦ rfl

/-- Continuity of `ξ ↦ fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ (liquidSol ... ξ)` on
`(α₀, xiBar1Rep ...)`. -/
theorem continuousOn_fluxQ_liquidSol {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hLt : 0 < Ltilde₁)
    (hα₀ : 0 < α₀) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) :
    ContinuousOn
      (fun ξ ↦ fluxQ a k Pstar N₁ L₁ K₁ α₀ ξ (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ))
      (Set.Ioo α₀ (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀)) := by
  rw [funext fun ξ ↦ fluxQ_def a k Pstar N₁ L₁ K₁ α₀ ξ (liquidSol a k Pstar N₁ L₁ K₁ α₀ ξ)]
  exact continuousOn_const.add ((continuousOn_const.mul
    (continuousOn_auxI_liquidSol ha hP hLm hNM hLt hα₀ hL₁ hN₁ hK₁ hN₁lip hL₁lip hK₁lip)).div_const
    _)

end StefanJoule
end Papers.arxiv_2311_03165

end
