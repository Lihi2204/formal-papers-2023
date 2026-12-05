module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.GasNetwork

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Vacuity Witnesses for Single-Pipe and Network Gas Mixture PDEs

Concrete steady-state moving-flow and counterexample witnesses instantiating `IsEulerPipePDE` and
`IsGasNetworkPDE` on `threeNodeNetwork` and `trunkGasPipe` from Section 2 (`arXiv:2303.17692`).

## Main declarations

- `exists_isEulerPipePDE_movingFlow`: moving steady isothermal Euler flow along a descending pipe.
- `exists_not_isEulerPipePDE`: negative non-tautology witness on a horizontal pipe.
- `exists_isGasNetworkPDE_threeNode`: nontrivial steady-state moving-flow witness for
  `IsGasNetworkPDE` and `IsMixtureTotalPDE` on `threeNodeNetwork` with `threeNodeControls`.

## Source correspondence

- `main.tex` (, ,
  –).

## Formalization Notes

None.
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators

namespace Papers.arxiv_2303_17692

section ConcretePDEWitnesses

/-- Positive non-vacuity witness for `IsEulerPipePDE`: a moving steady isothermal flow along a
uniformly descending pipe whose elevation gradient balances Darcy–Weisbach friction. -/
theorem exists_isEulerPipePDE_movingFlow :
    IsEulerPipePDE trunkGasPipe 10 377 9.8
      (fun x ↦ (darcyWeisbachGrad trunkGasPipe.friction trunkGasPipe.diameter 50 10 /
        (50 * 9.8)) * x)
      (fun _ _ ↦ 50) (fun _ _ ↦ 10) (fun _ _ ↦ 377 ^ 2 * 50) := by
  refine ⟨by norm_num, fun t _ x _ ↦ ⟨rfl, ?_⟩⟩
  set c := darcyWeisbachGrad trunkGasPipe.friction trunkGasPipe.diameter 50 10 / (50 * 9.8)
  refine ⟨0, 0, 0, 0, c, hasDerivAt_const t (50 : ℝ), hasDerivAt_const x ((50 : ℝ) * 10),
    by norm_num, hasDerivAt_const t ((50 : ℝ) * 10),
    hasDerivAt_const x ((377 : ℝ) ^ 2 * 50 + 50 * 10 ^ 2),
    by simpa using (hasDerivAt_id x).const_mul c, ?_⟩
  have hg : (50 : ℝ) * 9.8 ≠ 0 := by norm_num
  change 0 + 0 = darcyWeisbachGrad trunkGasPipe.friction trunkGasPipe.diameter 50 10 -
    50 * 9.8 * (darcyWeisbachGrad trunkGasPipe.friction trunkGasPipe.diameter 50 10 / (50 * 9.8))
  field_simp [hg]; ring

/-- Negative non-tautology witness for `IsEulerPipePDE`: a flat horizontal pipe with constant
positive density and nonzero velocity violates momentum conservation. -/
theorem exists_not_isEulerPipePDE :
    ¬ IsEulerPipePDE trunkGasPipe 10 377 9.8 (fun _ ↦ 0)
      (fun _ _ ↦ 50) (fun _ _ ↦ 10) (fun _ _ ↦ 377 ^ 2 * 50) := by
  intro ⟨_, hpts⟩
  obtain ⟨_, dρt, dMomx, dMomt, dFluxx, dhx, _, _, _, hmt, hfx, hhx, hbal⟩ :=
    hpts 0 ⟨le_rfl, by norm_num⟩ 0 ⟨le_rfl, trunkGasPipe.length_pos.le⟩
  have hmt0 : dMomt = 0 := hmt.unique (hasDerivAt_const 0 ((50 : ℝ) * 10))
  have hfx0 : dFluxx = 0 := hfx.unique (hasDerivAt_const 0 ((377 : ℝ) ^ 2 * 50 + 50 * 10 ^ 2))
  have hhx0 : dhx = 0 := hhx.unique (hasDerivAt_const 0 (0 : ℝ))
  rw [hmt0, hfx0, hhx0, mul_zero, sub_zero, add_zero] at hbal
  have hneg := darcyWeisbachGrad_neg_of_pos trunkGasPipe.friction_pos trunkGasPipe.diameter_pos
    (by norm_num : (0 : ℝ) < 50) (by norm_num : (0 : ℝ) < 10)
  linarith

private lemma sqrtSteady_differentiableAt (p : GasPipe) (c ρIn a x : ℝ) (hx : x ∈ Icc 0 p.length)
    (hc : 0 < c) (hbound : c * p.length < ρIn ^ 2) :
    DifferentiableAt ℝ (fun ξ ↦ a * Real.sqrt (ρIn ^ 2 - c * ξ)) x := by
  have hpos : 0 < ρIn ^ 2 - c * x := by
    have hcx := mul_le_mul_of_nonneg_left hx.2 hc.le; linarith
  have hlin : HasDerivAt (fun ξ ↦ ρIn ^ 2 - c * ξ) (-c) x := by
    simpa using ((hasDerivAt_id x).const_mul c).const_sub (ρIn ^ 2)
  exact ((hlin.sqrt hpos.ne').const_mul a).differentiableAt

private lemma sqrtSteady_isPartialDensityPipePDE
    (p : GasPipe) (w : GasMixtureWaveSpeeds) (T η φ ρIn : ℝ)
    (hT : 0 < T) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hφ : 0 < φ)
    (hc_bound :
      (p.friction * φ ^ 2 / (p.diameter * mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - η) η)) *
        p.length < ρIn ^ 2) :
    let c := p.friction * φ ^ 2 / (p.diameter * mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - η) η)
    let ρ := fun (_ : ℝ) x ↦ Real.sqrt (ρIn ^ 2 - c * x)
    IsPartialDensityPipePDE p w T
      (fun t x ↦ (1 - η) * ρ t x) (fun t x ↦ η * ρ t x) (fun _ _ ↦ φ) := by
  intro c ρ
  have hS_pos := mixtureWaveSpeedSq_pos w.sigma1_pos w.sigma2_pos hη0 hη1
  have hc_pos : 0 < c :=
    div_pos (mul_pos p.friction_pos (sq_pos_of_pos hφ)) (mul_pos p.diameter_pos hS_pos)
  have hrad_pos : ∀ x ∈ Icc 0 p.length, 0 < ρIn ^ 2 - c * x := fun x hx ↦ by
    have hcx := mul_le_mul_of_nonneg_left hx.2 hc_pos.le; linarith
  refine ⟨hT, fun t _ x hx ↦ ?_, fun t _ x hx ↦ ?_⟩
  · have hsum : (1 - η) * ρ t x + η * ρ t x = ρ t x := by ring
    rw [hsum]; exact Real.sqrt_pos.mpr (hrad_pos x hx)
  · have hrad_ne : ρIn ^ 2 - c * x ≠ 0 := (hrad_pos x hx).ne'
    have hρx_pos : 0 < ρ t x := Real.sqrt_pos.mpr (hrad_pos x hx)
    have hlin : HasDerivAt (fun ξ ↦ ρIn ^ 2 - c * ξ) (-c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).const_sub (ρIn ^ 2)
    have hsqrt : HasDerivAt (fun ξ ↦ Real.sqrt (ρIn ^ 2 - c * ξ))
        (-c / (2 * Real.sqrt (ρIn ^ 2 - c * x))) x := hlin.sqrt hrad_ne
    have hev_pos : ∀ᶠ ξ in 𝓝 x, 0 < ρIn ^ 2 - c * ξ :=
      hlin.continuousAt (Ioi_mem_nhds (hrad_pos x hx))
    have hev_ρ : ∀ᶠ ξ in 𝓝 x, ρ t ξ ≠ 0 :=
      hev_pos.mono fun _ hξ ↦ (Real.sqrt_pos.mpr hξ).ne'
    have hF₁x :
        HasDerivAt (fun ξ ↦ ((1 - η) * ρ t ξ / ((1 - η) * ρ t ξ + η * ρ t ξ)) * φ) 0 x := by
      refine (hasDerivAt_const x ((1 - η) * φ)).congr_of_eventuallyEq (hev_ρ.mono fun ξ hξ ↦ ?_)
      have hs : (1 - η) * ρ t ξ + η * ρ t ξ = ρ t ξ := by ring
      dsimp only; rw [hs]; field_simp [hξ]
    have hF₂x :
        HasDerivAt (fun ξ ↦ (η * ρ t ξ / ((1 - η) * ρ t ξ + η * ρ t ξ)) * φ) 0 x := by
      refine (hasDerivAt_const x (η * φ)).congr_of_eventuallyEq (hev_ρ.mono fun ξ hξ ↦ ?_)
      have hs : (1 - η) * ρ t ξ + η * ρ t ξ = ρ t ξ := by ring
      dsimp only; rw [hs]; field_simp [hξ]
    have hPx :
        HasDerivAt (fun ξ ↦ w.sigma1 ^ 2 * ((1 - η) * ρ t ξ) + w.sigma2 ^ 2 * (η * ρ t ξ))
          (mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - η) η *
            (-c / (2 * Real.sqrt (ρIn ^ 2 - c * x)))) x := by
      have hmul := hsqrt.const_mul (mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - η) η)
      have hfun :
          (fun ξ ↦ mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - η) η * Real.sqrt (ρIn ^ 2 - c * ξ)) =
            fun ξ ↦ w.sigma1 ^ 2 * ((1 - η) * ρ t ξ) + w.sigma2 ^ 2 * (η * ρ t ξ) := by
        ext ξ; dsimp only [ρ]; rw [mixtureWaveSpeedSq_def]; ring
      rwa [hfun] at hmul
    refine ⟨0, 0, 0, 0, _,
      hasDerivAt_const t ((1 - η) * Real.sqrt (ρIn ^ 2 - c * x)), hF₁x, by norm_num,
      hasDerivAt_const t (η * Real.sqrt (ρIn ^ 2 - c * x)), hF₂x, by norm_num, hPx, ?_⟩
    have hsum : (1 - η) * ρ t x + η * ρ t x = ρ t x := by ring
    rw [hsum, abs_of_pos hφ]
    change mixtureWaveSpeedSq w.sigma1 w.sigma2 (1 - η) η * (-c / (2 * ρ t x)) =
      -(p.friction / (2 * p.diameter)) * (φ * φ / ρ t x)
    dsimp only [c]; field_simp [hS_pos.ne', p.diameter_pos.ne', hρx_pos.ne']

private lemma threeNode_inEdges_inj (i : Fin threeNodeNetwork.injCount) :
    threeNodeNetwork.inEdges (threeNodeNetwork.injNode i) = {⟨0, by decide⟩} := by
  ext k; fin_cases i; fin_cases k <;>
    simp only [GasNetwork.mem_inEdges, Finset.mem_singleton, Fin.ext_iff,
      GasNetwork.injNode_val] <;> decide

private lemma threeNode_outEdges_inj (i : Fin threeNodeNetwork.injCount) :
    threeNodeNetwork.outEdges (threeNodeNetwork.injNode i) = {⟨1, by decide⟩} := by
  ext k; fin_cases i; fin_cases k <;>
    simp only [GasNetwork.mem_outEdges, Finset.mem_singleton, Fin.ext_iff,
      GasNetwork.injNode_val] <;> decide

private lemma threeNode_inEdges_withdraw (i : Fin threeNodeNetwork.withdrawCount) :
    threeNodeNetwork.inEdges (threeNodeNetwork.withdrawNode i) = {⟨1, by decide⟩} := by
  ext k; fin_cases i; fin_cases k <;>
    simp only [GasNetwork.mem_inEdges, Finset.mem_singleton, Fin.ext_iff,
      GasNetwork.withdrawNode_val] <;> decide

private lemma threeNode_outEdges_withdraw (i : Fin threeNodeNetwork.withdrawCount) :
    threeNodeNetwork.outEdges (threeNodeNetwork.withdrawNode i) = ∅ := by
  ext k; fin_cases i; fin_cases k <;>
    simp only [GasNetwork.mem_outEdges, Finset.notMem_empty, iff_false] <;>
    intro h <;> have hv := congrArg Fin.val h <;>
    simp only [GasNetwork.withdrawNode_val] at hv <;> revert hv <;> decide

private lemma threeNode_steady_bc
    {η φ₀ φ₁ c₀ c₁ ρIn₀ ρIn₁ : ℝ}
    (hη_eq : η = 1 / 50)
    (hφ₁_eq : φ₁ = (trunkGasPipe.crossSectionArea * φ₀ + 5) / branchGasPipe.crossSectionArea)
    (hφ₁_pos : 0 < φ₁) (hρIn₀_eq : ρIn₀ = threeNodeControls.muUnder 0 * 50)
    (hρIn₀_pos : 0 < ρIn₀) (hρIn₁_eq : ρIn₁ = threeNodeControls.muUnder 1 *
      (Real.sqrt (ρIn₀ ^ 2 - c₀ * trunkGasPipe.length) / threeNodeControls.muOver 0))
    (hρIn₁_pos : 0 < ρIn₁)
    (hρOut₀_pos : 0 < Real.sqrt (ρIn₀ ^ 2 - c₀ * trunkGasPipe.length))
    (hρOut₁_pos : 0 < Real.sqrt (ρIn₁ ^ 2 - c₁ * branchGasPipe.length)) :
    let ρOut₀ := Real.sqrt (ρIn₀ ^ 2 - c₀ * trunkGasPipe.length)
    let ρN₁ := ρOut₀ / threeNodeControls.muOver 0
    let ρOut₁ := Real.sqrt (ρIn₁ ^ 2 - c₁ * branchGasPipe.length)
    let ρN₂ := ρOut₁ / threeNodeControls.muOver 1
    let ϱTot : Fin threeNodeNetwork.edgeCount → ℝ → ℝ := fun k x ↦
      if k.val = 0 then Real.sqrt (ρIn₀ ^ 2 - c₀ * x) else Real.sqrt (ρIn₁ ^ 2 - c₁ * x)
    let ϱ₁ : Fin threeNodeNetwork.edgeCount → ℝ → ℝ := fun k x ↦ (1 - η) * ϱTot k x
    let ϱ₂ : Fin threeNodeNetwork.edgeCount → ℝ → ℝ := fun k x ↦ η * ϱTot k x
    IsNetworkBoundaryCondition threeNodeNetwork 10 (fun _ ↦ threeNodeControls)
      (fun _ _ ↦ 49) (fun _ _ ↦ 1) (fun _ _ ↦ 5) (fun _ _ ↦ η)
      (fun _ _ ↦ branchGasPipe.crossSectionArea * φ₁)
      (fun k _ x ↦ ϱ₁ k x) (fun k _ x ↦ ϱ₂ k x)
      (fun k _ _ ↦ if k.val = 0 then φ₀ else φ₁)
      (fun _ j ↦ (1 - η) * (if j.val = 0 then ρN₁ else ρN₂))
      (fun _ j ↦ η * (if j.val = 0 then ρN₁ else ρN₂)) := by
  intro ρOut₀ ρN₁ ρOut₁ ρN₂ ϱTot ϱ₁ ϱ₂
  let e0 : Fin threeNodeNetwork.edgeCount := ⟨0, by decide⟩
  let e1 : Fin threeNodeNetwork.edgeCount := ⟨1, by decide⟩
  have hχ₁_pos := branchGasPipe.crossSectionArea_pos
  have hρN₁_pos : 0 < ρN₁ := div_pos hρOut₀_pos (by linarith [threeNodeControls.one_le_muOver 0])
  have hρN₂_pos : 0 < ρN₂ := div_pos hρOut₁_pos (by linarith [threeNodeControls.one_le_muOver 1])
  have hρ₀0 : ϱTot e0 0 = ρIn₀ := by
    dsimp only [ϱTot, e0]; simp only [ite_true, mul_zero, sub_zero]
    exact Real.sqrt_sq hρIn₀_pos.le
  have hρ₁0 : ϱTot e1 0 = ρIn₁ := by
    dsimp only [ϱTot, e1]; simp only [Nat.one_ne_zero, ite_false, mul_zero, sub_zero]
    exact Real.sqrt_sq hρIn₁_pos.le
  have hsum₀L : ϱ₁ e0 trunkGasPipe.length + ϱ₂ e0 trunkGasPipe.length =
      ϱTot e0 trunkGasPipe.length := by dsimp only [ϱ₁, ϱ₂]; ring
  have hsum₁0 : ϱ₁ e1 0 + ϱ₂ e1 0 = ϱTot e1 0 := by dsimp only [ϱ₁, ϱ₂]; ring
  have hsum₁L : ϱ₁ e1 branchGasPipe.length + ϱ₂ e1 branchGasPipe.length =
      ϱTot e1 branchGasPipe.length := by dsimp only [ϱ₁, ϱ₂]; ring
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ i; fin_cases i; exact ⟨by norm_num, by norm_num, by norm_num⟩
  · intro _ _ j; fin_cases j
    · exact ⟨mul_nonneg (by norm_num [hη_eq]) hρN₁_pos.le,
        mul_nonneg (by norm_num [hη_eq]) hρN₁_pos.le,
        by rw [← add_mul]; norm_num [hη_eq]; exact hρN₁_pos⟩
    · exact ⟨mul_nonneg (by norm_num [hη_eq]) hρN₂_pos.le,
        mul_nonneg (by norm_num [hη_eq]) hρN₂_pos.le,
        by rw [← add_mul]; norm_num [hη_eq]; exact hρN₂_pos⟩
  · intro _ _ i; fin_cases i; exact ⟨by norm_num, by norm_num [hη_eq], by norm_num [hη_eq]⟩
  · intro _ _ i; fin_cases i; exact (mul_pos hχ₁_pos hφ₁_pos).le
  · intro _ _ k i j hsrc htgt; fin_cases i; fin_cases k
    · have hj : j.val = 0 := by
        have := congrArg Fin.val htgt; rw [GasNetwork.nonSlackNode_val] at this
        change 1 = 1 + j.val at this; omega
      have hj0 : j = ⟨0, by decide⟩ := Fin.ext hj
      have hμne : threeNodeControls.muOver 0 ≠ 0 := by linarith [threeNodeControls.one_le_muOver 0]
      rw [hj0]; refine ⟨?_, ?_, ?_, ?_⟩
      · change (1 - η) * ϱTot e0 0 = threeNodeControls.muUnder 0 * 49
        rw [hρ₀0, hρIn₀_eq, hη_eq]; ring
      · change η * ϱTot e0 0 = threeNodeControls.muUnder 0 * 1
        rw [hρ₀0, hρIn₀_eq, hη_eq]; ring
      · change (1 - η) * ρOut₀ = threeNodeControls.muOver 0 * ((1 - η) * ρN₁)
        dsimp only [ρN₁]; field_simp [hμne]
      · change η * ρOut₀ = threeNodeControls.muOver 0 * (η * ρN₁)
        dsimp only [ρN₁]; field_simp [hμne]
    · have := congrArg Fin.val hsrc; rw [GasNetwork.slackNode_val] at this
      change 1 = 0 at this; omega
  · intro _ _ k i j hsrc htgt; fin_cases k
    · have := congrArg Fin.val hsrc; rw [GasNetwork.nonSlackNode_val] at this
      change 0 = 1 + i.val at this; omega
    · have hi : i.val = 0 := by
        have := congrArg Fin.val hsrc; rw [GasNetwork.nonSlackNode_val] at this
        change 1 = 1 + i.val at this; omega
      have hj : j.val = 1 := by
        have := congrArg Fin.val htgt; rw [GasNetwork.nonSlackNode_val] at this
        change 2 = 1 + j.val at this; omega
      have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
      have hj1 : j = ⟨1, by decide⟩ := Fin.ext hj
      have hμne : threeNodeControls.muOver 1 ≠ 0 := by linarith [threeNodeControls.one_le_muOver 1]
      rw [hi0, hj1]; refine ⟨?_, ?_, ?_, ?_⟩
      · change (1 - η) * ϱTot e1 0 = threeNodeControls.muUnder 1 * ((1 - η) * ρN₁)
        rw [hρ₁0, hρIn₁_eq]; ring
      · change η * ϱTot e1 0 = threeNodeControls.muUnder 1 * (η * ρN₁)
        rw [hρ₁0, hρIn₁_eq]; ring
      · change (1 - η) * ρOut₁ = threeNodeControls.muOver 1 * ((1 - η) * ρN₂)
        dsimp only [ρN₂]; field_simp [hμne]
      · change η * ρOut₁ = threeNodeControls.muOver 1 * (η * ρN₂)
        dsimp only [ρN₂]; field_simp [hμne]
  · intro _ _ i m
    rw [nodalSpeciesFluxBalance_def, threeNode_inEdges_inj i, threeNode_outEdges_inj i,
      Finset.sum_singleton, Finset.sum_singleton]
    have hρ₀L_ne : ϱTot e0 trunkGasPipe.length ≠ 0 := by
      dsimp only [ϱTot, e0]; simp only [ite_true]; exact hρOut₀_pos.ne'
    have hρ₁0_ne : ϱTot e1 0 ≠ 0 := by rw [hρ₁0]; exact hρIn₁_pos.ne'
    fin_cases i; fin_cases m
    · change -(1 - η) * 5 = trunkGasPipe.crossSectionArea *
          massFraction (ϱ₁ e0 trunkGasPipe.length) (ϱ₂ e0 trunkGasPipe.length) 0 * φ₀ -
        branchGasPipe.crossSectionArea * massFraction (ϱ₁ e1 0) (ϱ₂ e1 0) 0 * φ₁
      rw [massFraction_zero, massFraction_zero, hsum₀L, hsum₁0, hφ₁_eq]; dsimp only [ϱ₁]
      field_simp [hρ₀L_ne, hρ₁0_ne, hχ₁_pos.ne']; ring
    · change -η * 5 = trunkGasPipe.crossSectionArea *
          massFraction (ϱ₁ e0 trunkGasPipe.length) (ϱ₂ e0 trunkGasPipe.length) 1 * φ₀ -
        branchGasPipe.crossSectionArea * massFraction (ϱ₁ e1 0) (ϱ₂ e1 0) 1 * φ₁
      rw [massFraction_one, massFraction_one, hsum₀L, hsum₁0, hφ₁_eq]; dsimp only [ϱ₂]
      field_simp [hρ₀L_ne, hρ₁0_ne, hχ₁_pos.ne']; ring
  · intro _ _ i m
    rw [nodalSpeciesFluxBalance_def, threeNode_inEdges_withdraw i,
      threeNode_outEdges_withdraw i, Finset.sum_singleton, Finset.sum_empty, sub_zero]
    have hρ₁L_ne : ϱTot e1 branchGasPipe.length ≠ 0 := by
      dsimp only [ϱTot, e1]; simp only [Nat.one_ne_zero, ite_false]; exact hρOut₁_pos.ne'
    have hsumN : (1 - η) * ρN₂ + η * ρN₂ = ρN₂ := by ring
    fin_cases i; fin_cases m
    · change massFraction ((1 - η) * ρN₂) (η * ρN₂) 0 * (branchGasPipe.crossSectionArea * φ₁) =
        branchGasPipe.crossSectionArea *
          massFraction (ϱ₁ e1 branchGasPipe.length) (ϱ₂ e1 branchGasPipe.length) 0 * φ₁
      rw [massFraction_zero, massFraction_zero, hsumN, hsum₁L]; dsimp only [ϱ₁]
      field_simp [hρ₁L_ne, hρN₂_pos.ne']
    · change massFraction ((1 - η) * ρN₂) (η * ρN₂) 1 * (branchGasPipe.crossSectionArea * φ₁) =
        branchGasPipe.crossSectionArea *
          massFraction (ϱ₁ e1 branchGasPipe.length) (ϱ₂ e1 branchGasPipe.length) 1 * φ₁
      rw [massFraction_one, massFraction_one, hsumN, hsum₁L]; dsimp only [ϱ₂]
      field_simp [hρ₁L_ne, hρN₂_pos.ne']

/-- Concrete nontrivial steady-state moving-flow solution of `IsGasNetworkPDE` (equations
`(3)-(8)`) on `threeNodeNetwork` with `threeNodeControls`, positive injection $q_0 = 5$,
positive withdrawal $w_0 > 0$, distinct pipeline segments, and hydrogen-methane mixing
($\eta_2 = 1/50$). -/
theorem exists_isGasNetworkPDE_threeNode :
    ∃ (ctrl : ℝ → NetworkControls threeNodeNetwork.edgeCount)
      (s₁ s₂ : ℝ → Fin threeNodeNetwork.slackCount → ℝ)
      (q β₂ : ℝ → Fin threeNodeNetwork.injCount → ℝ)
      (w : ℝ → Fin threeNodeNetwork.withdrawCount → ℝ)
      (ρ₁ ρ₂ φ : Fin threeNodeNetwork.edgeCount → ℝ → ℝ → ℝ)
      (ρNode₁ ρNode₂ : ℝ → Fin threeNodeNetwork.nonSlackCount → ℝ),
      IsGasNetworkPDE threeNodeNetwork 10 ctrl s₁ s₂ q β₂ w ρ₁ ρ₂ φ ρNode₁ ρNode₂ ∧
      (∀ k, IsMixtureTotalPDE (threeNodeNetwork.pipe k) threeNodeNetwork.waves 10
        (fun t x ↦ ρ₁ k t x + ρ₂ k t x) (φ k)
        (fun t x ↦ ρ₂ k t x / (ρ₁ k t x + ρ₂ k t x))) := by
  let η : ℝ := 1 / 50
  let S := mixtureWaveSpeedSq hydrogenMethaneWaveSpeeds.sigma1
    hydrogenMethaneWaveSpeeds.sigma2 (1 - η) η
  let φ₀ : ℝ := 10
  let φ₁ := (trunkGasPipe.crossSectionArea * φ₀ + 5) / branchGasPipe.crossSectionArea
  let c₀ := trunkGasPipe.friction * φ₀ ^ 2 / (trunkGasPipe.diameter * S)
  let c₁ := branchGasPipe.friction * φ₁ ^ 2 / (branchGasPipe.diameter * S)
  let ρIn₀ := threeNodeControls.muUnder 0 * 50
  let ρOut₀ := Real.sqrt (ρIn₀ ^ 2 - c₀ * trunkGasPipe.length)
  let ρN₁ := ρOut₀ / threeNodeControls.muOver 0
  let ρIn₁ := threeNodeControls.muUnder 1 * ρN₁
  let ρOut₁ := Real.sqrt (ρIn₁ ^ 2 - c₁ * branchGasPipe.length)
  let ρN₂ := ρOut₁ / threeNodeControls.muOver 1
  have hS_gt : 100000 < S := by
    dsimp only [S, η]; rw [mixtureWaveSpeedSq_def]; simp; norm_num
  have hS_pos : 0 < S := by linarith
  have hχ₀_pos := trunkGasPipe.crossSectionArea_pos
  have hχ₁_pos := branchGasPipe.crossSectionArea_pos
  have hχ₀_lt : trunkGasPipe.crossSectionArea < 1 := by
    rw [GasPipe.crossSectionArea_def, PipeFlow.crossSectionArea_def, trunkGasPipe_diameter]
    nlinarith only [Real.pi_lt_four]
  have hχ₁_gt : (3 / 10 : ℝ) < branchGasPipe.crossSectionArea := by
    rw [GasPipe.crossSectionArea_def, PipeFlow.crossSectionArea_def, branchGasPipe_diameter]
    nlinarith only [Real.pi_gt_three]
  have hφ₀_pos : 0 < φ₀ := by norm_num
  have hφ₁_pos : 0 < φ₁ := div_pos (by linarith [mul_pos hχ₀_pos hφ₀_pos]) hχ₁_pos
  have hφ₁_lt : φ₁ < 50 := by
    dsimp only [φ₁]; rw [div_lt_iff₀ hχ₁_pos]; nlinarith only [hχ₀_lt, hχ₁_gt]
  have hρIn₀_eq : ρIn₀ = 53.39 := by dsimp only [ρIn₀]; simp; norm_num
  have hρIn₀_pos : 0 < ρIn₀ := by linarith
  have hc₀_pos : 0 < c₀ :=
    div_pos (mul_pos trunkGasPipe.friction_pos (sq_pos_of_pos hφ₀_pos))
      (mul_pos trunkGasPipe.diameter_pos hS_pos)
  have hc₁_pos : 0 < c₁ :=
    div_pos (mul_pos branchGasPipe.friction_pos (sq_pos_of_pos hφ₁_pos))
      (mul_pos branchGasPipe.diameter_pos hS_pos)
  have hc₀_bound : c₀ * trunkGasPipe.length < 1 := by
    dsimp only [c₀]
    rw [trunkGasPipe_friction, trunkGasPipe_diameter, trunkGasPipe_length]
    rw [div_mul_eq_mul_div, div_lt_one (by nlinarith only [hS_gt])]
    nlinarith only [hS_gt]
  have hrad₀_gt : 2849 < ρIn₀ ^ 2 - c₀ * trunkGasPipe.length := by
    rw [hρIn₀_eq]; linarith [show (2850 : ℝ) < 53.39 ^ 2 by norm_num]
  have hbound₀ : c₀ * trunkGasPipe.length < ρIn₀ ^ 2 := by linarith
  have hρOut₀_pos : 0 < ρOut₀ := Real.sqrt_pos.mpr (by linarith)
  have hρOut₀_sq : ρOut₀ ^ 2 = ρIn₀ ^ 2 - c₀ * trunkGasPipe.length := Real.sq_sqrt (by linarith)
  have hρN₁_pos : 0 < ρN₁ := div_pos hρOut₀_pos (by linarith [threeNodeControls.one_le_muOver 0])
  have hρIn₁_pos : 0 < ρIn₁ :=
    mul_pos (by linarith [threeNodeControls.one_le_muUnder 1]) hρN₁_pos
  have hρN₁_sq_gt : 2700 < ρN₁ ^ 2 := by
    dsimp only [ρN₁]; rw [threeNodeControls_muOver]
    simp only [Fin.isValue, ite_true]
    rw [div_pow, lt_div_iff₀ (by norm_num)]; linarith [hρOut₀_sq, hrad₀_gt]
  have hρIn₁_sq_gt : 2700 < ρIn₁ ^ 2 := by
    dsimp only [ρIn₁]
    have hμ : 1 ≤ threeNodeControls.muUnder 1 := threeNodeControls.one_le_muUnder 1
    have hsq : 1 ≤ threeNodeControls.muUnder 1 ^ 2 := by nlinarith only [hμ]
    nlinarith only [hρN₁_sq_gt, hsq]
  have hc₁_bound : c₁ * branchGasPipe.length < 60 := by
    dsimp only [c₁]
    rw [branchGasPipe_friction, branchGasPipe_diameter, branchGasPipe_length]
    have hφ₁_sq : φ₁ ^ 2 < 2500 := by nlinarith only [hφ₁_pos, hφ₁_lt]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by nlinarith only [hS_gt])]
    nlinarith only [hφ₁_sq, hS_gt]
  have hbound₁ : c₁ * branchGasPipe.length < ρIn₁ ^ 2 := by linarith
  have hρOut₁_pos : 0 < ρOut₁ := Real.sqrt_pos.mpr (by linarith)
  let ϱTot : Fin threeNodeNetwork.edgeCount → ℝ → ℝ := fun k x ↦
    if k.val = 0 then Real.sqrt (ρIn₀ ^ 2 - c₀ * x) else Real.sqrt (ρIn₁ ^ 2 - c₁ * x)
  let ϱ₁ : Fin threeNodeNetwork.edgeCount → ℝ → ℝ := fun k x ↦ (1 - η) * ϱTot k x
  let ϱ₂ : Fin threeNodeNetwork.edgeCount → ℝ → ℝ := fun k x ↦ η * ϱTot k x
  let ϕ : Fin threeNodeNetwork.edgeCount → ℝ → ℝ := fun k _ ↦ if k.val = 0 then φ₀ else φ₁
  let ϱNode₁ : Fin threeNodeNetwork.nonSlackCount → ℝ :=
    fun j ↦ (1 - η) * (if j.val = 0 then ρN₁ else ρN₂)
  let ϱNode₂ : Fin threeNodeNetwork.nonSlackCount → ℝ :=
    fun j ↦ η * (if j.val = 0 then ρN₁ else ρN₂)
  let ρ₁ : Fin threeNodeNetwork.edgeCount → ℝ → ℝ → ℝ := fun k _ x ↦ ϱ₁ k x
  let ρ₂ : Fin threeNodeNetwork.edgeCount → ℝ → ℝ → ℝ := fun k _ x ↦ ϱ₂ k x
  let φ : Fin threeNodeNetwork.edgeCount → ℝ → ℝ → ℝ := fun k _ x ↦ ϕ k x
  have hPDE_edges : ∀ k : Fin threeNodeNetwork.edgeCount,
      IsPartialDensityPipePDE (threeNodeNetwork.pipe k) threeNodeNetwork.waves 10
        (ρ₁ k) (ρ₂ k) (φ k) := fun k ↦ by
    fin_cases k
    · exact sqrtSteady_isPartialDensityPipePDE trunkGasPipe hydrogenMethaneWaveSpeeds 10
        η φ₀ ρIn₀ (by norm_num) (by norm_num [η]) (by norm_num [η]) hφ₀_pos hbound₀
    · exact sqrtSteady_isPartialDensityPipePDE branchGasPipe hydrogenMethaneWaveSpeeds 10
        η φ₁ ρIn₁ (by norm_num) (by norm_num [η]) (by norm_num [η]) hφ₁_pos hbound₁
  have hBC := threeNode_steady_bc rfl rfl hφ₁_pos rfl hρIn₀_pos rfl hρIn₁_pos
    hρOut₀_pos hρOut₁_pos
  have hIC : IsSteadyStateInitialCondition threeNodeNetwork 10 (fun _ ↦ threeNodeControls)
      (fun _ _ ↦ 49) (fun _ _ ↦ 1) (fun _ _ ↦ 5) (fun _ _ ↦ η)
      (fun _ _ ↦ branchGasPipe.crossSectionArea * φ₁) ρ₁ ρ₂ :=
    ⟨ϱ₁, ϱ₂, ϕ, ϱNode₁, ϱNode₂, ⟨hPDE_edges, hBC⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  refine ⟨_, _, _, _, _, _, ρ₁, ρ₂, φ, _, _, ⟨hPDE_edges, hBC, hIC⟩, fun k ↦ ?_⟩
  refine (isPartialDensityPipePDE_iff_isMixtureTotalPDE (threeNodeNetwork.pipe k)
    threeNodeNetwork.waves 10 (ρ₁ k) (ρ₂ k) (φ k) (hPDE_edges k).2.1 ?_ ?_).mp
    (hPDE_edges k)
  · intro _ _ x hx; fin_cases k
    · exact sqrtSteady_differentiableAt trunkGasPipe c₀ ρIn₀ (1 - η) x hx hc₀_pos hbound₀
    · exact sqrtSteady_differentiableAt branchGasPipe c₁ ρIn₁ (1 - η) x hx hc₁_pos hbound₁
  · intro _ _ x hx; fin_cases k
    · exact sqrtSteady_differentiableAt trunkGasPipe c₀ ρIn₀ η x hx hc₀_pos hbound₀
    · exact sqrtSteady_differentiableAt branchGasPipe c₁ ρIn₁ η x hx hc₁_pos hbound₁

end ConcretePDEWitnesses

end Papers.arxiv_2303_17692
