module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13292.ClusterOptimality
public import Papers.arxiv_2301_13292.EntropyFunctional
public import Papers.arxiv_2301_13292.EntropySolution
public import Papers.arxiv_2301_13292.RiemannJump
public import Papers.arxiv_2301_13292.SelfSimilarReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2301_13292.PiecewiseGaussian
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Backward Direction of the Variational Equivalence for Riemann Entropy Solutions

Formalizes the backward direction of Theorem 1 of E. Yu. Panov,
*On the structure of entropy solutions to the Riemann problem for a degenerate nonlinear parabolic
equation* (arXiv:2301.13292), under standard Lean axioms: every constrained minimizer
`ξ ∈ riemannCone` of `riemannEntropy` generates a parabolic entropy solution
`riemannSelfSimilarSol hn uNode vVal aVal ξ` to the Riemann problem.

## Main declarations

- `isParabolicEntropySolution_riemannSelfSimilarSol_of_isMinOn`: backward direction of
  Theorem 1 (`\label{th1}`, `NonltDiff.tex:383-397`).

## Source correspondence

`NonltDiff.tex`:
- Section 4 (`\label{4a}`, lines 378–397):
  `isParabolicEntropySolution_riemannSelfSimilarSol_of_isMinOn`.

## Formalization Notes

None in this module (the partial-derivative discrepancy at `NonltDiff.tex:388` is isolated in
`Papers.arxiv_2301_13292.ClusterOptimality`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

section BackwardVariational

private noncomputable def clampedBreak {n : ℕ} {hn : 0 < n} (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (A₀ B₀ : ℝ) (i : ℕ) : ℝ :=
  if hi0 : i = 0 then A₀
  else if hi : i ≤ riemannDim hn aVal then
    ξ ⟨i - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hi0) zero_lt_one).trans_le hi⟩
  else B₀

private lemma clampedBreak_zero {n : ℕ} {hn : 0 < n} (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (A₀ B₀ : ℝ) :
    clampedBreak aVal ξ A₀ B₀ 0 = A₀ := by simp [clampedBreak]

private lemma clampedBreak_of_pos_le {n : ℕ} {hn : 0 < n} (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (A₀ B₀ : ℝ) {i : ℕ} (hi0 : 0 < i)
    (hid : i ≤ riemannDim hn aVal) :
    clampedBreak aVal ξ A₀ B₀ i = ξ ⟨i - 1, (Nat.sub_lt hi0 zero_lt_one).trans_le hid⟩ := by
  simp [clampedBreak, hi0.ne', hid]

private lemma clampedBreak_of_gt {n : ℕ} {hn : 0 < n} (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (A₀ B₀ : ℝ) {i : ℕ}
    (hid : riemannDim hn aVal < i) :
    clampedBreak aVal ξ A₀ B₀ i = B₀ := by
  simp [clampedBreak, (Nat.zero_lt_of_lt hid).ne', hid.not_ge]

private noncomputable def leftEndpointTerm {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (k : ℝ) (Ψ : ℝ → ℝ)
    (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  if 0 < i then
    if hid : i ≤ riemannDim hn aVal then
      let c := b i
      let uR := uNode ⟨i, Nat.lt_succ_of_le (hid.trans (riemannDim_le hn aVal))⟩
      let AR' := riemannRightDiffDeriv hn uNode vVal aVal ξ i
      let sR :=
        if hin : i < n then
          if 0 < aVal ⟨i, hin⟩ then (if uR < k then (-1 : ℝ) else 1)
          else Real.sign (uR - k)
        else Real.sign (uR - k)
      bdryFluxTerm (advectiveFlux (pwConstV uNode vVal))
        (diffusionPotential (pwConstA uNode aVal)) k c (Ψ c) (deriv Ψ c) sR uR AR'
    else 0
  else 0

private noncomputable def rightEndpointTerm {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (k : ℝ) (Ψ : ℝ → ℝ)
    (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  if hid : i < riemannDim hn aVal then
    let c := b (i + 1)
    let uL := uNode ⟨riemannClusterLeftIdx aVal (i + 1), Nat.lt_succ_of_le
      ((riemannClusterLeftIdx_le aVal (i + 1)).trans (hid.trans_le (riemannDim_le hn aVal)))⟩
    let AL' := riemannLeftDiffDeriv hn uNode vVal aVal ξ (i + 1)
    let hin : i < n := hid.trans_le (riemannDim_le hn aVal)
    let sL :=
      if 0 < aVal ⟨i, hin⟩ then
        (if k < uNode ⟨i + 1, Nat.succ_lt_succ hin⟩ then (1 : ℝ) else -1)
      else Real.sign (uL - k)
    bdryFluxTerm (advectiveFlux (pwConstV uNode vVal))
      (diffusionPotential (pwConstA uNode aVal)) k c (Ψ c) (deriv Ψ c) sL uL AL'
  else 0

private lemma intervalIntegral_clampedPiece_ge {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    (k : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2) {T₁ T₂ A₀ B₀ : ℝ}
    (hf_nn : ∀ p, 0 ≤ f p) (hT : T₁ ≤ T₂)
    (hΨA₀ : selfSimProfile f T₁ T₂ A₀ = 0 ∧ deriv (selfSimProfile f T₁ T₂) A₀ = 0)
    (hΨB₀ : selfSimProfile f T₁ T₂ B₀ = 0 ∧ deriv (selfSimProfile f T₁ T₂) B₀ = 0)
    (hJ_int : Integrable (fun y ↦
      -|riemannAnsatz hn uNode vVal aVal ξ y - k| *
          deriv (fun z ↦ z * selfSimProfile f T₁ T₂ z) y +
        Real.sign (riemannAnsatz hn uNode vVal aVal ξ y - k) *
          ((advectiveFlux (pwConstV uNode vVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
              advectiveFlux (pwConstV uNode vVal) k) *
            deriv (selfSimProfile f T₁ T₂) y +
            (diffusionPotential (pwConstA uNode aVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
              diffusionPotential (pwConstA uNode aVal) k) *
              deriv (deriv (selfSimProfile f T₁ T₂)) y)) volume)
    {i : ℕ} (hid : i ≤ riemannDim hn aVal)
    (hbi : clampedBreak aVal ξ A₀ B₀ i < clampedBreak aVal ξ A₀ B₀ (i + 1)) :
    rightEndpointTerm hn uNode vVal aVal ξ k (selfSimProfile f T₁ T₂)
        (clampedBreak aVal ξ A₀ B₀) i -
      leftEndpointTerm hn uNode vVal aVal ξ k (selfSimProfile f T₁ T₂)
        (clampedBreak aVal ξ A₀ B₀) i ≤
      ∫ y in clampedBreak aVal ξ A₀ B₀ i..clampedBreak aVal ξ A₀ B₀ (i + 1),
        -|riemannAnsatz hn uNode vVal aVal ξ y - k| *
            deriv (fun z ↦ z * selfSimProfile f T₁ T₂ z) y +
          Real.sign (riemannAnsatz hn uNode vVal aVal ξ y - k) *
            ((advectiveFlux (pwConstV uNode vVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
                advectiveFlux (pwConstV uNode vVal) k) *
              deriv (selfSimProfile f T₁ T₂) y +
              (diffusionPotential (pwConstA uNode aVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
                diffusionPotential (pwConstA uNode aVal) k) *
                deriv (deriv (selfSimProfile f T₁ T₂)) y) := by
  let b := clampedBreak aVal ξ A₀ B₀
  let w := riemannAnsatz hn uNode vVal aVal ξ
  let φ := advectiveFlux (pwConstV uNode vVal)
  let A := diffusionPotential (pwConstA uNode aVal)
  let Ψ := selfSimProfile f T₁ T₂
  have hrb_le : riemannBreak hn aVal ξ i ≤ (b i : EReal) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [riemannBreak_zero]; exact bot_le
    · rw [show b i = ξ ⟨i - 1, (Nat.sub_lt hi0 zero_lt_one).trans_le hid⟩ from
        clampedBreak_of_pos_le aVal ξ A₀ B₀ hi0 hid]
      have h_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi0
      conv_lhs =>
        rw [← h_eq, riemannBreak_succ hn aVal ξ ((Nat.sub_lt hi0 zero_lt_one).trans_le hid)]
  have hbr_le : (b (i + 1) : EReal) ≤ riemannBreak hn aVal ξ (i + 1) := by
    by_cases hi_lt : i < riemannDim hn aVal
    · have hi1 : i + 1 ≤ riemannDim hn aVal := hi_lt
      rw [show b (i + 1) = ξ ⟨i, hi_lt⟩ from
        clampedBreak_of_pos_le aVal ξ A₀ B₀ (Nat.succ_pos i) hi1]
      rw [riemannBreak_succ hn aVal ξ hi_lt]
    · have heq : i = riemannDim hn aVal := le_antisymm hid (le_of_not_gt hi_lt)
      subst heq
      rw [riemannBreak_succ_dim]
      exact le_top
  have hrb_lt : riemannBreak hn aVal ξ i < riemannBreak hn aVal ξ (i + 1) :=
    hrb_le.trans_lt ((EReal.coe_lt_coe_iff.mpr hbi).trans_le hbr_le)
  have hleft_zero : i = 0 → ∀ s w0 D0,
      bdryFluxTerm φ A k (b 0) (Ψ (b 0)) (deriv Ψ (b 0)) s w0 D0 =
        leftEndpointTerm hn uNode vVal aVal ξ k Ψ b 0 := by
    rintro rfl s w0 D0
    have hb0 : b 0 = A₀ := clampedBreak_zero aVal ξ A₀ B₀
    dsimp only [Ψ]
    rw [hb0, hΨA₀.1, hΨA₀.2, bdryFluxTerm_apply, mul_zero, mul_zero, add_zero, mul_zero,
      leftEndpointTerm, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]
  have hright_zero : i = riemannDim hn aVal → ∀ s w1 D1,
      bdryFluxTerm φ A k (b (riemannDim hn aVal + 1)) (Ψ (b (riemannDim hn aVal + 1)))
        (deriv Ψ (b (riemannDim hn aVal + 1))) s w1 D1 =
        rightEndpointTerm hn uNode vVal aVal ξ k Ψ b (riemannDim hn aVal) := by
    rintro rfl s w1 D1
    have hbd1 : b (riemannDim hn aVal + 1) = B₀ :=
      clampedBreak_of_gt aVal ξ A₀ B₀ (Nat.lt_succ_self _)
    dsimp only [Ψ]
    rw [hbd1, hΨB₀.1, hΨB₀.2, bdryFluxTerm_apply, mul_zero, mul_zero, add_zero, mul_zero,
      rightEndpointTerm, dite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))]
  by_cases hpos : ∃ hin : i < n, 0 < aVal ⟨i, hin⟩
  · obtain ⟨hin, ha⟩ := hpos
    let L := extGaussCDF ((riemannBreak hn aVal ξ i - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩)
    let R := extGaussCDF ((riemannBreak hn aVal ξ (i + 1) - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩)
    have hD_pos : 0 < R - L := cdf_sub_div_pos_of_lt (v := vVal ⟨i, hin⟩) ha hrb_lt
    let g : ℝ → ℝ := fun y ↦ uNode ⟨i, Nat.lt_succ_of_lt hin⟩ +
      (uNode ⟨i + 1, Nat.succ_lt_succ hin⟩ - uNode ⟨i, Nat.lt_succ_of_lt hin⟩) *
        ((cdf (gaussianReal 0 1) ((y - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩) - L) / (R - L))
    have hg_cont : Continuous g := continuous_pieceGauss _ _ _ _ L (R - L)
    have hg_mono : StrictMono g := by
      intro x y hxy
      have hdu : 0 < uNode ⟨i + 1, Nat.succ_lt_succ hin⟩ -
          uNode ⟨i, Nat.lt_succ_of_lt hin⟩ :=
        sub_pos.mpr (hu_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
      have hcdf := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
        (div_lt_div_of_pos_right (sub_lt_sub_right hxy (vVal ⟨i, hin⟩)) ha)
      dsimp only [g]; gcongr
    have hw_eq_g : ∀ y ∈ Set.Ioo (b i) (b (i + 1)), w y = g y := fun y hy ↦
      riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hξ hid hin ha
        (hrb_le.trans_lt (EReal.coe_lt_coe_iff.mpr hy.1))
        ((EReal.coe_lt_coe_iff.mpr hy.2).trans_le hbr_le)
    let C := aVal ⟨i, hin⟩ *
      (uNode ⟨i + 1, Nat.succ_lt_succ hin⟩ - uNode ⟨i, Nat.lt_succ_of_lt hin⟩) / (R - L)
    have hdA_eq_C : ∀ y ∈ Set.Ioo (b i) (b (i + 1)),
        deriv (A ∘ w) y = C * gaussianPDFReal 0 1 ((y - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩) :=
      fun y hy ↦ by
        rw [show A ∘ w = fun z ↦ ∫ s in (0 : ℝ)..w z, pwConstA uNode aVal s ^ 2 from
          funext fun z ↦ diffusionPotential_apply _ _]
        exact deriv_diffFlux_riemannAnsatz_Ioo_pos hu_mono vVal hξ hid hin ha
          (hrb_le.trans_lt (EReal.coe_lt_coe_iff.mpr hy.1))
          ((EReal.coe_lt_coe_iff.mpr hy.2).trans_le hbr_le)
    have hC_pos : 0 < C := by
      have hdu : 0 < uNode ⟨i + 1, Nat.succ_lt_succ hin⟩ -
          uNode ⟨i, Nat.lt_succ_of_lt hin⟩ :=
        sub_pos.mpr (hu_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
      exact div_pos (mul_pos ha hdu) hD_pos
    have htw : ∀ {α β : ℝ}, b i ≤ α → α < β → β ≤ b (i + 1) →
        Tendsto w (𝓝[>] α) (𝓝 (g α)) ∧ Tendsto w (𝓝[<] β) (𝓝 (g β)) ∧
        Tendsto (deriv (A ∘ w)) (𝓝[>] α)
          (𝓝 (C * gaussianPDFReal 0 1 ((α - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩))) ∧
        Tendsto (deriv (A ∘ w)) (𝓝[<] β)
          (𝓝 (C * gaussianPDFReal 0 1 ((β - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩))) := by
      intro α β hα hαβ hβ
      have hev1 : ∀ᶠ y in 𝓝[>] α, y ∈ Set.Ioo (b i) (b (i + 1)) :=
        Filter.Eventually.mono (Ioo_mem_nhdsGT hαβ) fun y hy ↦ ⟨hα.trans_lt hy.1, hy.2.trans_le hβ⟩
      have hev2 : ∀ᶠ y in 𝓝[<] β, y ∈ Set.Ioo (b i) (b (i + 1)) :=
        Filter.Eventually.mono (Ioo_mem_nhdsLT hαβ) fun y hy ↦ ⟨hα.trans_lt hy.1, hy.2.trans_le hβ⟩
      refine ⟨(hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev1.mono fun y hy ↦ (hw_eq_g y hy).symm),
        (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hev2.mono fun y hy ↦ (hw_eq_g y hy).symm),
        (tendsto_mul_gaussianPDFReal (F := 𝓝[>] α) (c := α)
          (tendsto_id.mono_left nhdsWithin_le_nhds) C (vVal ⟨i, hin⟩) (aVal ⟨i, hin⟩)).congr'
          (hev1.mono fun y hy ↦ (hdA_eq_C y hy).symm),
        (tendsto_mul_gaussianPDFReal (F := 𝓝[<] β) (c := β)
          (tendsto_id.mono_left nhdsWithin_le_nhds) C (vVal ⟨i, hin⟩) (aVal ⟨i, hin⟩)).congr'
          (hev2.mono fun y hy ↦ (hdA_eq_C y hy).symm)⟩
    have hg_left : ∀ hi0 : 0 < i, g (b i) = uNode ⟨i, Nat.lt_succ_of_lt hin⟩ ∧
        C * gaussianPDFReal 0 1 ((b i - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩) =
          riemannRightDiffDeriv hn uNode vVal aVal ξ i := fun hi0 ↦ by
      have hbi_eq : riemannBreak hn aVal ξ i = (b i : EReal) := by
        rw [show b i = ξ ⟨i - 1, (Nat.sub_lt hi0 zero_lt_one).trans_le hid⟩ from
          clampedBreak_of_pos_le aVal ξ A₀ B₀ hi0 hid]
        have h_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi0
        conv_lhs =>
          rw [← h_eq, riemannBreak_succ hn aVal ξ ((Nat.sub_lt hi0 zero_lt_one).trans_le hid)]
      have hcdf : cdf (gaussianReal 0 1) ((b i - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩) = L := by
        simp [L, hbi_eq, ← EReal.coe_sub, ← EReal.coe_div]
      have hxi : ξ ⟨i - 1, (Nat.sub_lt hi0 zero_lt_one).trans_le hid⟩ = b i :=
        (clampedBreak_of_pos_le aVal ξ A₀ B₀ hi0 hid).symm
      refine ⟨by simp [g, hcdf], ?_⟩
      rw [riemannRightDiffDeriv_of_pos uNode vVal ξ hi0 hid hin ha, hxi]
    have hg_right : ∀ hid_lt : i < riemannDim hn aVal,
        g (b (i + 1)) = uNode ⟨i + 1, Nat.succ_lt_succ hin⟩ ∧
        C * gaussianPDFReal 0 1 ((b (i + 1) - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩) =
          riemannLeftDiffDeriv hn uNode vVal aVal ξ (i + 1) := fun hid_lt ↦ by
      have hbi1_eq : riemannBreak hn aVal ξ (i + 1) = (b (i + 1) : EReal) := by
        rw [show b (i + 1) = ξ ⟨i, hid_lt⟩ from
          clampedBreak_of_pos_le aVal ξ A₀ B₀ (Nat.succ_pos i) hid_lt]
        exact riemannBreak_succ hn aVal ξ hid_lt
      have hcdf : cdf (gaussianReal 0 1) ((b (i + 1) - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩) = R := by
        simp [R, hbi1_eq, ← EReal.coe_sub, ← EReal.coe_div]
      have hxi : ξ ⟨i, hid_lt⟩ = b (i + 1) :=
        (clampedBreak_of_pos_le aVal ξ A₀ B₀ (Nat.succ_pos i) hid_lt).symm
      refine ⟨by simp [g, hcdf, div_self hD_pos.ne'], ?_⟩
      rw [riemannLeftDiffDeriv_of_pos uNode vVal ξ (Nat.succ_pos i) hid_lt (by
        simpa [Nat.succ_sub_one] using ha)]
      simp only [Nat.succ_sub_one, hxi]
      rfl
    have hL_match : ∀ sL,
        (0 < i → sL = if uNode ⟨i, Nat.lt_succ_of_lt hin⟩ < k then -1 else 1) →
        bdryFluxTerm φ A k (b i) (Ψ (b i)) (deriv Ψ (b i)) sL (g (b i))
          (C * gaussianPDFReal 0 1 ((b i - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩)) =
        leftEndpointTerm hn uNode vVal aVal ξ k Ψ b i := fun sL hsL ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hleft_zero rfl sL _ _
      · obtain ⟨hg0, hC0⟩ := hg_left hi0
        rw [hg0, hC0, hsL hi0]
        simp only [leftEndpointTerm, hi0, ↓reduceIte, hid, hin, ↓reduceDIte, ha, φ, A]
    have hR_match : ∀ sR, (i < riemannDim hn aVal →
          sR = if k < uNode ⟨i + 1, Nat.succ_lt_succ hin⟩ then 1 else -1) →
        bdryFluxTerm φ A k (b (i + 1)) (Ψ (b (i + 1))) (deriv Ψ (b (i + 1))) sR (g (b (i + 1)))
          (C * gaussianPDFReal 0 1 ((b (i + 1) - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩)) =
        rightEndpointTerm hn uNode vVal aVal ξ k Ψ b i := fun sR hsR ↦ by
      rcases eq_or_lt_of_le hid with rfl | hid_lt
      · exact hright_zero rfl sR _ _
      · obtain ⟨hg1, hC1⟩ := hg_right hid_lt
        have hcl := riemannClusterLeftIdx_of_pos (Nat.zero_lt_succ i) (Nat.succ_le_of_lt hin)
          (by simpa [Nat.succ_sub_one] using ha)
        rw [hg1, hC1, hsR hid_lt]
        simp only [rightEndpointTerm, hid_lt, ↓reduceDIte, ha, ↓reduceIte, hcl, φ, A]
    rcases le_or_gt k (g (b i)) with hkL | hkL
    · obtain ⟨hw1, hw2, hd1, hd2⟩ := htw le_rfl hbi le_rfl
      have hs : ∀ y ∈ Set.Ioo (b i) (b (i + 1)),
          Real.sign (w y - k) = 1 ∧ |w y - k| = 1 * (w y - k) := fun y hy ↦ by
        have hlt : k < w y := by rw [hw_eq_g y hy]; exact hkL.trans_lt (hg_mono hy.1)
        exact ⟨Real.sign_of_pos (sub_pos.mpr hlt), by rw [one_mul, abs_of_pos (sub_pos.mpr hlt)]⟩
      rw [piecewise_ibp_Ioo hu_mono vVal aVal hξ k f T₁ T₂ 1 hid hbi hrb_le hbr_le hs hw1 hw2
          hd1 hd2 hJ_int.intervalIntegrable,
        hL_match 1 (fun hi0 ↦ by rw [(hg_left hi0).1] at hkL; simp [hkL.not_gt]),
        hR_match 1 (fun hid_lt ↦ by
          have hlt : k < uNode ⟨i + 1, Nat.succ_lt_succ hin⟩ := by
            rw [← (hg_right hid_lt).1]; exact hkL.trans_lt (hg_mono hbi)
          simp [hlt])]
    · rcases le_or_gt (g (b (i + 1))) k with hkR | hkR
      · obtain ⟨hw1, hw2, hd1, hd2⟩ := htw le_rfl hbi le_rfl
        have hs : ∀ y ∈ Set.Ioo (b i) (b (i + 1)),
            Real.sign (w y - k) = -1 ∧ |w y - k| = (-1) * (w y - k) := fun y hy ↦ by
          have hlt : w y < k := by rw [hw_eq_g y hy]; exact (hg_mono hy.2).trans_le hkR
          exact ⟨Real.sign_of_neg (sub_neg.mpr hlt),
            by rw [abs_of_neg (sub_neg.mpr hlt)]; ring⟩
        rw [piecewise_ibp_Ioo hu_mono vVal aVal hξ k f T₁ T₂ (-1) hid hbi hrb_le hbr_le hs hw1 hw2
            hd1 hd2 hJ_int.intervalIntegrable,
          hL_match (-1) (fun hi0 ↦ by
            have hlt : uNode ⟨i, Nat.lt_succ_of_lt hin⟩ < k := by
              rw [← (hg_left hi0).1]; exact (hg_mono hbi).trans_le hkR
            simp [hlt]),
          hR_match (-1) (fun hid_lt ↦ by rw [(hg_right hid_lt).1] at hkR; simp [hkR.not_gt])]
      · obtain ⟨y₀, hy₀, hgy₀⟩ := intermediate_value_Ioo hbi.le hg_cont.continuousOn ⟨hkL, hkR⟩
        have h1_int : IntervalIntegrable _ volume (b i) y₀ := hJ_int.intervalIntegrable
        have h2_int : IntervalIntegrable _ volume y₀ (b (i + 1)) := hJ_int.intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int]
        obtain ⟨hw1, hw2, hd1, hd2⟩ := htw le_rfl hy₀.1 hy₀.2.le
        obtain ⟨hw3, hw4, hd3, hd4⟩ := htw hy₀.1.le hy₀.2 le_rfl
        have hs1 : ∀ y ∈ Set.Ioo (b i) y₀,
            Real.sign (w y - k) = -1 ∧ |w y - k| = (-1) * (w y - k) := fun y hy ↦ by
          have hlt : w y < k := by
            rw [hw_eq_g y ⟨hy.1, hy.2.trans hy₀.2⟩, ← hgy₀]; exact hg_mono hy.2
          exact ⟨Real.sign_of_neg (sub_neg.mpr hlt),
            by rw [abs_of_neg (sub_neg.mpr hlt)]; ring⟩
        have hs2 : ∀ y ∈ Set.Ioo y₀ (b (i + 1)),
            Real.sign (w y - k) = 1 ∧ |w y - k| = 1 * (w y - k) := fun y hy ↦ by
          have hlt : k < w y := by
            rw [hw_eq_g y ⟨hy₀.1.trans hy.1, hy.2⟩, ← hgy₀]; exact hg_mono hy.1
          exact ⟨Real.sign_of_pos (sub_pos.mpr hlt), by rw [one_mul, abs_of_pos (sub_pos.mpr hlt)]⟩
        have hy₀_gt : riemannBreak hn aVal ξ i ≤ (y₀ : EReal) :=
          hrb_le.trans (EReal.coe_le_coe_iff.mpr hy₀.1.le)
        have hy₀_lt : (y₀ : EReal) ≤ riemannBreak hn aVal ξ (i + 1) :=
          (EReal.coe_le_coe_iff.mpr hy₀.2.le).trans hbr_le
        rw [piecewise_ibp_Ioo hu_mono vVal aVal hξ k f T₁ T₂ (-1) hid hy₀.1 hrb_le hy₀_lt hs1
            hw1 hw2 hd1 hd2 h1_int,
          piecewise_ibp_Ioo hu_mono vVal aVal hξ k f T₁ T₂ 1 hid hy₀.2 hy₀_gt hbr_le hs2
            hw3 hw4 hd3 hd4 h2_int,
          hL_match (-1) (fun hi0 ↦ by rw [(hg_left hi0).1] at hkL; simp [hkL]),
          hR_match 1 (fun hid_lt ↦ by rw [(hg_right hid_lt).1] at hkR; simp [hkR])]
        let Dy₀ := C * gaussianPDFReal 0 1 ((y₀ - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩)
        have hDy₀_nn : 0 ≤ Dy₀ := mul_nonneg hC_pos.le (gaussianPDFReal_nonneg 0 1 _)
        have hΨy₀_nn : 0 ≤ Ψ y₀ := selfSimProfile_nonneg hf_nn hT y₀
        have hjmp : bdryFluxTerm φ A k y₀ (Ψ y₀) (deriv Ψ y₀) (-1) (g y₀) Dy₀ -
            bdryFluxTerm φ A k y₀ (Ψ y₀) (deriv Ψ y₀) 1 (g y₀) Dy₀ = 2 * Dy₀ * Ψ y₀ := by
          rw [hgy₀, bdryFluxTerm_apply, bdryFluxTerm_apply]; ring
        linarith [show 0 ≤ 2 * Dy₀ * Ψ y₀ by positivity]
  · have ha0 : ∀ hin : i < n, aVal ⟨i, hin⟩ ≤ 0 := fun hin ↦ not_lt.mp fun h ↦ hpos ⟨hin, h⟩
    let uc := uNode ⟨i, Nat.lt_succ_of_le (hid.trans (riemannDim_le hn aVal))⟩
    let s := Real.sign (uc - k)
    have hw_eq : ∀ y ∈ Set.Ioo (b i) (b (i + 1)), w y = uc := fun y hy ↦
      riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hid ha0
        (hrb_le.trans_lt (EReal.coe_lt_coe_iff.mpr hy.1))
        ((EReal.coe_lt_coe_iff.mpr hy.2).trans_le hbr_le)
    have hdA_eq : ∀ y ∈ Set.Ioo (b i) (b (i + 1)), deriv (A ∘ w) y = 0 := fun y hy ↦ by
      rw [show A ∘ w = fun z ↦ ∫ s in (0 : ℝ)..w z, pwConstA uNode aVal s ^ 2 from
        funext fun z ↦ diffusionPotential_apply _ _]
      exact (hasDerivAt_diffFlux_riemannAnsatz_Ioo_zero uNode vVal hξ hid ha0
        (hrb_le.trans_lt (EReal.coe_lt_coe_iff.mpr hy.1))
        ((EReal.coe_lt_coe_iff.mpr hy.2).trans_le hbr_le)).deriv
    have hev1 : ∀ᶠ y in 𝓝[>] b i, y ∈ Set.Ioo (b i) (b (i + 1)) := Ioo_mem_nhdsGT hbi
    have hev2 : ∀ᶠ y in 𝓝[<] b (i + 1), y ∈ Set.Ioo (b i) (b (i + 1)) := Ioo_mem_nhdsLT hbi
    have hs : ∀ y ∈ Set.Ioo (b i) (b (i + 1)),
        Real.sign (w y - k) = s ∧ |w y - k| = s * (w y - k) := fun y hy ↦ by
      rw [hw_eq y hy]
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy uc k with h | rfl | h
      · simp [s, Real.sign_of_neg (sub_neg.mpr h), abs_of_neg (sub_neg.mpr h)]
      · simp [s]
      · simp [s, Real.sign_of_pos (sub_pos.mpr h), abs_of_pos (sub_pos.mpr h)]
    rw [piecewise_ibp_Ioo hu_mono vVal aVal hξ k f T₁ T₂ s hid hbi hrb_le hbr_le hs
      (tendsto_const_nhds.congr' (hev1.mono fun y hy ↦ (hw_eq y hy).symm))
      (tendsto_const_nhds.congr' (hev2.mono fun y hy ↦ (hw_eq y hy).symm))
      (tendsto_const_nhds.congr' (hev1.mono fun y hy ↦ (hdA_eq y hy).symm))
      (tendsto_const_nhds.congr' (hev2.mono fun y hy ↦ (hdA_eq y hy).symm))
      hJ_int.intervalIntegrable]
    have hL : bdryFluxTerm φ A k (b i) (Ψ (b i)) (deriv Ψ (b i)) s uc 0 =
        leftEndpointTerm hn uNode vVal aVal ξ k Ψ b i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hleft_zero rfl s uc 0
      · by_cases hin : i < n
        · simp only [leftEndpointTerm, hi0, ↓reduceIte, hid, hin, ↓reduceDIte,
            not_lt.mpr (ha0 hin), riemannRightDiffDeriv_of_nonpos uNode vVal ξ ha0, φ, A, s, uc]
        · simp only [leftEndpointTerm, hi0, ↓reduceIte, hid, hin, ↓reduceDIte,
            riemannRightDiffDeriv_of_nonpos uNode vVal ξ ha0, φ, A, s, uc]
    have hR : bdryFluxTerm φ A k (b (i + 1)) (Ψ (b (i + 1))) (deriv Ψ (b (i + 1))) s uc 0 =
        rightEndpointTerm hn uNode vVal aVal ξ k Ψ b i := by
      rcases eq_or_lt_of_le hid with rfl | hid_lt
      · exact hright_zero rfl s uc 0
      · have hin : i < n := hid_lt.trans_le (riemannDim_le hn aVal)
        have hnp := riemannClusterLeftIdx_of_nonpos (Nat.zero_lt_succ i) (Nat.succ_le_of_lt hin)
          (by simpa [Nat.succ_sub_one] using ha0 hin)
        have hAL0 := riemannLeftDiffDeriv_of_nonpos uNode vVal ξ (Nat.zero_lt_succ i) hid_lt
          (by simpa [Nat.succ_sub_one] using ha0 hin)
        simp only [rightEndpointTerm, hid_lt, ↓reduceDIte, not_lt.mpr (ha0 hin), ↓reduceIte,
          hAL0, uc, hnp, Nat.succ_sub_one, φ, A, s]
    rw [hL, hR]

/-- **Backward direction of Theorem 1**: every constrained minimizer `ξ ∈ Ω`
of `riemannEntropy` yields an entropy solution `riemannSelfSimilarSol ... ξ` of Panov's
degenerate parabolic Riemann problem. -/
theorem isParabolicEntropySolution_riemannSelfSimilarSol_of_isMinOn {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {aVal : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ aVal i) {ξ : Fin (riemannDim hn aVal) → ℝ}
    (hξ : ξ ∈ riemannCone hn aVal)
    (hmin : IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ) :
    IsParabolicEntropySolution (pwConstV uNode vVal) (pwConstA uNode aVal) (riemannInit uNode)
      (riemannSelfSimilarSol hn uNode vVal aVal ξ) := by
  have hadm := (mem_riemannCone_iff hn aVal ξ).mp hξ
  have hcond :=
    (isMinOn_riemannEntropy_iff_all_clusters_rh_oleinik hu_mono vVal ha_nonneg hξ).mp hmin
  rw [isParabolicEntropySolution_iff]
  refine ⟨memLp_top_riemannSelfSimilarSol hu_mono vVal aVal ξ,
    locallyIntegrableOn_diffusion_sq_riemannSelfSimilarSol hu_mono vVal aVal ξ,
    fun k f hf_nn ↦ ?_,
    fun c₁ c₂ ↦ trace_riemannSelfSimilarSol hu_mono vVal hadm.monotone c₁ c₂⟩
  simp only [riemannSelfSimilarSol_apply]
  obtain ⟨T₁, T₂, R, hT₁, hT, hR, hbox⟩ := exists_box_subset_upperHalfPlanePi f
  rw [integral_selfSimilar_entropy_eq_oneDim hu_mono vVal aVal ξ k hT₁ hT hR hbox]
  let w := riemannAnsatz hn uNode vVal aVal ξ
  let φ := advectiveFlux (pwConstV uNode vVal)
  let A := diffusionPotential (pwConstA uNode aVal)
  let Ψ := selfSimProfile f T₁ T₂
  let J : ℝ → ℝ := fun y ↦ -|w y - k| * deriv (fun z ↦ z * Ψ z) y +
    Real.sign (w y - k) * ((φ (w y) - φ k) * deriv Ψ y + (A (w y) - A k) * deriv (deriv Ψ) y)
  change 0 ≤ ∫ y : ℝ, J y
  have hcd_Ψ : ContDiff ℝ 2 Ψ := contDiff_selfSimProfile f T₁ T₂
  have hΨ_cont : Continuous Ψ := hcd_Ψ.continuous
  have hdΨ_cont : Continuous (deriv Ψ) := hcd_Ψ.continuous_deriv (by norm_num)
  have hcd1 : ContDiff ℝ 1 (deriv Ψ) :=
    (contDiff_succ_iff_deriv.mp (hcd_Ψ : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) Ψ)).2.2
  have hddΨ_cont : Continuous (deriv (deriv Ψ)) := hcd1.continuous_deriv le_rfl
  have hJ_meas : Measurable J := by
    have hw_meas : Measurable w := measurable_riemannAnsatz hu_mono vVal ξ
    have hdmul_cont : Continuous (deriv (fun z ↦ z * Ψ z)) := by
      have heq : deriv (fun z ↦ z * Ψ z) = fun z ↦ Ψ z + z * deriv Ψ z := funext fun z ↦ by
        simpa [one_mul] using
          ((hasDerivAt_id z).fun_mul ((hcd_Ψ.differentiable (by norm_num) z).hasDerivAt)).deriv
      rw [heq]; exact hΨ_cont.add (continuous_id.mul hdΨ_cont)
    exact ((continuous_abs.measurable.comp (hw_meas.sub measurable_const)).neg.mul
        hdmul_cont.measurable).add
      ((measurable_real_sign.comp (hw_meas.sub measurable_const)).mul
        ((((continuous_pwConstV_advectiveFlux uNode vVal).measurable.comp hw_meas).sub
            measurable_const |>.mul hdΨ_cont.measurable).add
          ((((continuous_pwConstA_diffusionPotential uNode aVal).measurable.comp hw_meas).sub
              measurable_const).mul hddΨ_cont.measurable)))
  have hJ_zero : ∀ {y : ℝ}, R / T₁ ≤ |y| → J y = 0 := fun {y} hy ↦ by
    have h0 := selfSimProfile_eq_zero_of_abs_ge hT₁ hT.le hR.le hbox hy
    obtain ⟨h1, h2⟩ := deriv_selfSimProfile_eq_zero_of_abs_ge hT₁ hT.le hR.le hbox hy
    have h3 : deriv (fun z ↦ z * Ψ z) y = 0 := by
      have hd :=
        ((hasDerivAt_id' y).fun_mul ((hcd_Ψ.differentiable (by norm_num) y).hasDerivAt)).deriv
      dsimp only [Ψ] at hd h0 h1 ⊢
      rw [hd, h0, h1]; ring
    dsimp only [J, Ψ]; rw [h1, h2, h3]; ring
  let B₀ : ℝ := max (R / T₁) (∑ i : Fin (riemannDim hn aVal), |ξ i|) + 1
  let A₀ : ℝ := -B₀
  have hB₀_gt : R / T₁ < B₀ := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hB₀_pos : 0 < B₀ := lt_of_le_of_lt (div_nonneg hR.le hT₁.le) hB₀_gt
  have hAB : A₀ < B₀ := by dsimp only [A₀]; linarith
  have hA₀_lt : ∀ j : Fin (riemannDim hn aVal), A₀ < ξ j := fun j ↦ by
    have hj : |ξ j| ≤ ∑ i : Fin (riemannDim hn aVal), |ξ i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (ξ i)) (Finset.mem_univ j)
    have hlt : |ξ j| < B₀ := hj.trans_lt (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
    dsimp only [A₀]; exact (abs_lt.mp hlt).1
  have hB₀_lt : ∀ j : Fin (riemannDim hn aVal), ξ j < B₀ := fun j ↦ by
    have hj : |ξ j| ≤ ∑ i : Fin (riemannDim hn aVal), |ξ i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (ξ i)) (Finset.mem_univ j)
    have hlt : |ξ j| < B₀ := hj.trans_lt (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
    exact (abs_lt.mp hlt).2
  have hJ_supp : Function.support J ⊆ Set.Ioc A₀ B₀ := fun y hy ↦ by
    by_contra hnmem
    have hy_abs : R / T₁ ≤ |y| := by
      rcases le_or_gt (R / T₁) |y| with h | h
      · exact h
      · exfalso; apply hnmem
        have ha := abs_lt.mp (h.trans hB₀_gt)
        exact ⟨ha.1, ha.2.le⟩
    exact hy (hJ_zero hy_abs)
  have hJ_int : Integrable J volume := by
    let K := Set.Icc A₀ B₀
    have hIcc : IsCompact (Set.Icc (uNode 0) (uNode (Fin.last n))) := isCompact_Icc
    obtain ⟨M₁, hM₁⟩ := hIcc.exists_bound_of_continuousOn
      ((continuous_id.sub continuous_const).abs.continuousOn : ContinuousOn (fun u ↦ |u - k|) _)
    obtain ⟨M₂, hM₂⟩ := hIcc.exists_bound_of_continuousOn
      (((continuous_pwConstV_advectiveFlux uNode vVal).sub continuous_const).continuousOn :
        ContinuousOn (fun u ↦ φ u - φ k) _)
    obtain ⟨M₃, hM₃⟩ := hIcc.exists_bound_of_continuousOn
      (((continuous_pwConstA_diffusionPotential uNode aVal).sub continuous_const).continuousOn :
        ContinuousOn (fun u ↦ A u - A k) _)
    have hdmul_cont : Continuous (deriv (fun z ↦ z * Ψ z)) := by
      have heq : deriv (fun z ↦ z * Ψ z) = fun z ↦ Ψ z + z * deriv Ψ z := funext fun z ↦ by
        simpa [one_mul] using
          ((hasDerivAt_id z).fun_mul ((hcd_Ψ.differentiable (by norm_num) z).hasDerivAt)).deriv
      rw [heq]; exact hΨ_cont.add (continuous_id.mul hdΨ_cont)
    obtain ⟨C₁, hC₁⟩ :=
      (isCompact_Icc (a := A₀) (b := B₀)).exists_bound_of_continuousOn hdmul_cont.continuousOn
    obtain ⟨C₂, hC₂⟩ :=
      (isCompact_Icc (a := A₀) (b := B₀)).exists_bound_of_continuousOn hdΨ_cont.continuousOn
    obtain ⟨C₃, hC₃⟩ :=
      (isCompact_Icc (a := A₀) (b := B₀)).exists_bound_of_continuousOn hddΨ_cont.continuousOn
    let CJ : ℝ := |M₁| * |C₁| + |M₂| * |C₂| + |M₃| * |C₃|
    have h_on : IntegrableOn J K volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := CJ)).mono'
        hJ_meas.aestronglyMeasurable.restrict <| by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          have hmem := riemannAnsatz_mem_Icc hu_mono vVal ξ y
          have b1 : |w y - k| ≤ |M₁| := by
            have := hM₁ (w y) hmem; rw [Real.norm_eq_abs, abs_abs] at this
            exact this.trans (le_abs_self M₁)
          have b2 : |φ (w y) - φ k| ≤ |M₂| := by
            have := hM₂ (w y) hmem; rw [Real.norm_eq_abs] at this
            exact this.trans (le_abs_self M₂)
          have b3 : |A (w y) - A k| ≤ |M₃| := by
            have := hM₃ (w y) hmem; rw [Real.norm_eq_abs] at this
            exact this.trans (le_abs_self M₃)
          have d1 : |deriv (fun z ↦ z * Ψ z) y| ≤ |C₁| := by
            have := hC₁ y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self C₁)
          have d2 : |deriv Ψ y| ≤ |C₂| := by
            have := hC₂ y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self C₂)
          have d3 : |deriv (deriv Ψ) y| ≤ |C₃| := by
            have := hC₃ y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self C₃)
          have hs := abs_real_sign_le_one (w y - k)
          rw [Real.norm_eq_abs]
          dsimp only [J]
          calc |-|w y - k| * deriv (fun z ↦ z * Ψ z) y + Real.sign (w y - k) *
                  ((φ (w y) - φ k) * deriv Ψ y + (A (w y) - A k) * deriv (deriv Ψ) y)|
              ≤ |w y - k| * |deriv (fun z ↦ z * Ψ z) y| + |Real.sign (w y - k)| *
                  (|φ (w y) - φ k| * |deriv Ψ y| + |A (w y) - A k| * |deriv (deriv Ψ) y|) := by
                refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_neg, abs_abs]) ?_)
                rw [abs_mul]; gcongr
                exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))
            _ ≤ |M₁| * |C₁| + 1 * (|M₂| * |C₂| + |M₃| * |C₃|) := by gcongr
            _ = CJ := by dsimp only [CJ]; ring
    exact (integrableOn_iff_integrable_of_support_subset
      (fun y hy ↦ Set.Ioc_subset_Icc_self (hJ_supp hy))).mp h_on
  let b := clampedBreak aVal ξ A₀ B₀
  have hΨA₀ : Ψ A₀ = 0 ∧ deriv Ψ A₀ = 0 :=
    ⟨selfSimProfile_eq_zero_of_abs_ge hT₁ hT.le hR.le hbox (by
      rw [show |A₀| = B₀ from by dsimp only [A₀]; rw [abs_neg, abs_of_pos hB₀_pos]]
      exact hB₀_gt.le),
    (deriv_selfSimProfile_eq_zero_of_abs_ge hT₁ hT.le hR.le hbox (by
      rw [show |A₀| = B₀ from by dsimp only [A₀]; rw [abs_neg, abs_of_pos hB₀_pos]]
      exact hB₀_gt.le)).1⟩
  have hΨB₀ : Ψ B₀ = 0 ∧ deriv Ψ B₀ = 0 :=
    ⟨selfSimProfile_eq_zero_of_abs_ge hT₁ hT.le hR.le hbox (by
      rw [abs_of_pos hB₀_pos]; exact hB₀_gt.le),
    (deriv_selfSimProfile_eq_zero_of_abs_ge hT₁ hT.le hR.le hbox (by
      rw [abs_of_pos hB₀_pos]; exact hB₀_gt.le)).1⟩
  have hind : ∀ m : ℕ, m ≤ riemannDim hn aVal → (m = 0 ∨ b m < b (m + 1)) →
      leftEndpointTerm hn uNode vVal aVal ξ k Ψ b m ≤
        ∑ i ∈ Finset.range m, ∫ y in b i..b (i + 1), J y := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hgap
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [leftEndpointTerm]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hgap' := hgap.resolve_left hm0
        obtain ⟨kc, lc, hkl, hkm, hml⟩ := exists_maximalCluster hadm.monotone hm_pos hm
        have hlc : lc = m := by
          by_contra hne
          have hm1 : m + 1 ≤ lc := lt_of_le_of_ne hml (Ne.symm hne)
          have heq1 := hkl.xi_eq hkm hml
          have heq2 := hkl.xi_eq (hkm.trans (Nat.le_succ m)) hm1
          have hb_eq : b m = b (m + 1) := by
            dsimp only [b]
            rw [clampedBreak_of_pos_le aVal ξ A₀ B₀ hm_pos hm,
              clampedBreak_of_pos_le aVal ξ A₀ B₀ (Nat.succ_pos m) (hm1.trans hkl.le_dim)]
            exact heq1.trans heq2.symm
          exact hgap'.ne hb_eq
        subst hlc
        have hkc1 := hkl.one_le
        let i₀ : ℕ := kc - 1
        have hi₀_lt : i₀ < lc := by omega
        have hi₀_gap : i₀ = 0 ∨ b i₀ < b (i₀ + 1) := by
          rcases eq_or_ne i₀ 0 with hi₀0 | hi₀0
          · exact Or.inl hi₀0
          · right
            have hi₀_pos : 0 < i₀ := Nat.pos_of_ne_zero hi₀0
            have hlt := hkl.riemannBreak_left_lt
            have hbi₀ : b i₀ = ξ ⟨i₀ - 1,
                (Nat.sub_lt hi₀_pos zero_lt_one).trans_le (hi₀_lt.le.trans hm)⟩ :=
              clampedBreak_of_pos_le aVal ξ A₀ B₀ hi₀_pos (hi₀_lt.le.trans hm)
            have hi₀_succ_eq : i₀ + 1 = kc := Nat.sub_add_cancel hkc1
            have hbkc : b (i₀ + 1) = ξ ⟨kc - 1,
                (Nat.sub_lt hkc1 zero_lt_one).trans_le (hkl.le.trans hm)⟩ := by
              rw [hi₀_succ_eq]
              exact clampedBreak_of_pos_le aVal ξ A₀ B₀ hkc1 (hkl.le.trans hm)
            have hrbi₀ : riemannBreak hn aVal ξ i₀ = (b i₀ : EReal) := by
              rw [hbi₀]
              have h_eq : (i₀ - 1) + 1 = i₀ := Nat.sub_add_cancel hi₀_pos
              conv_lhs =>
                rw [← h_eq, riemannBreak_succ hn aVal ξ
                  ((Nat.sub_lt hi₀_pos zero_lt_one).trans_le (hi₀_lt.le.trans hm))]
            rw [hrbi₀, EReal.coe_lt_coe_iff] at hlt
            rwa [hbkc]
        have hi₀_lt_succ : b i₀ < b (i₀ + 1) := by
          rcases hi₀_gap with hi₀0 | hlt
          · rw [hi₀0, zero_add]
            have hd_pos : 0 < riemannDim hn aVal := hm_pos.trans_le hm
            dsimp only [b]
            rw [clampedBreak_zero, clampedBreak_of_pos_le aVal ξ A₀ B₀ zero_lt_one hd_pos]
            exact hA₀_lt _
          · exact hlt
        have hprev := ih i₀ hi₀_lt (hi₀_lt.le.trans hm) hi₀_gap
        have hpiece := intervalIntegral_clampedPiece_ge hu_mono vVal aVal hadm.monotone k f hf_nn
          hT.le hΨA₀ hΨB₀ hJ_int (hi₀_lt.le.trans hm) hi₀_lt_succ
        have hzero_mid : ∑ j ∈ Finset.Ico (i₀ + 1) lc, ∫ y in b j..b (j + 1), J y = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            have heq1 := hkl.xi_eq (by omega : kc ≤ j) hj2.le
            have heq2 := hkl.xi_eq (by omega : kc ≤ j + 1) hj2
            have hb_eq : b j = b (j + 1) := by
              dsimp only [b]
              rw [clampedBreak_of_pos_le aVal ξ A₀ B₀ (by omega : 0 < j) (hj2.le.trans hm),
                clampedBreak_of_pos_le aVal ξ A₀ B₀ (Nat.succ_pos j) (hj2.trans_le hm)]
              exact heq1.trans heq2.symm
            rw [hb_eq, intervalIntegral.integral_same]
        have hsum_eq : ∑ i ∈ Finset.range lc, ∫ y in b i..b (i + 1), J y =
            (∑ i ∈ Finset.range i₀, ∫ y in b i..b (i + 1), J y) +
              (∫ y in b i₀..b (i₀ + 1), J y) +
              ∑ j ∈ Finset.Ico (i₀ + 1) lc, ∫ y in b j..b (j + 1), J y := by
          rw [← Finset.sum_range_add_sum_Ico (fun i ↦ ∫ y in b i..b (i + 1), J y) hi₀_lt.le,
            Finset.sum_eq_sum_Ico_succ_bot hi₀_lt, add_assoc]
        obtain ⟨hA_jump, hRH, hOl⟩ := hcond kc lc hkl
        have hkc_lt_d : i₀ < riemannDim hn aVal := hi₀_lt.trans_le hm
        have hi₀_succ : i₀ + 1 = kc := Nat.sub_add_cancel hkc1
        let c : ℝ := ξ ⟨kc - 1, (Nat.sub_lt hkc1 zero_lt_one).trans_le (hkl.le.trans hm)⟩
        have hbkc : b kc = c := by
          dsimp only [b]
          exact clampedBreak_of_pos_le aVal ξ A₀ B₀ hkc1 (hkl.le.trans hm)
        have hblc : b lc = c := by
          dsimp only [b]
          rw [clampedBreak_of_pos_le aVal ξ A₀ B₀ hm_pos hm]
          exact hkl.xi_eq hkl.le le_rfl
        have hpair : 0 ≤ rightEndpointTerm hn uNode vVal aVal ξ k Ψ b i₀ -
            leftEndpointTerm hn uNode vVal aVal ξ k Ψ b lc := by
          simp only [rightEndpointTerm, hkc_lt_d, ↓reduceDIte,
            leftEndpointTerm, hm_pos, ↓reduceIte, hm]
          simp only [hi₀_succ, hbkc, hblc]
          let uL := uNode ⟨riemannClusterLeftIdx aVal kc, Nat.lt_succ_of_le
            ((riemannClusterLeftIdx_le aVal kc).trans
              (hkl.le.trans (hm.trans (riemannDim_le hn aVal))))⟩
          let uR := uNode ⟨lc, Nat.lt_succ_of_le (hm.trans (riemannDim_le hn aVal))⟩
          let AL' := riemannLeftDiffDeriv hn uNode vVal aVal ξ kc
          let AR' := riemannRightDiffDeriv hn uNode vVal aVal ξ lc
          have huLR : uL ≤ uR := hu_mono.monotone
            (Fin.mk_le_mk.mpr ((riemannClusterLeftIdx_le aVal kc).trans hkl.le))
          have hA_eq' : A uR - A uL = 0 := by
            simpa [A, diffusionPotential_apply] using hA_jump
          have hRH' : -c * (uR - uL) + (φ uR - φ uL) - (AR' - AL') = 0 := by
            simpa [φ, advectiveFlux_apply, c] using hRH
          have hOl' : ∀ w ∈ Set.Icc uL uR, -c * (uR - w) + (φ uR - φ w) - AR' ≤ 0 := by
            simpa [φ, advectiveFlux_apply, c] using hOl
          have hAL' : 0 ≤ AL' := riemannLeftDiffDeriv_nonneg hu_mono vVal hadm kc
          have hAR' : 0 ≤ AR' := riemannRightDiffDeriv_nonneg hu_mono vVal hadm lc
          have hΨc : 0 ≤ Ψ c := selfSimProfile_nonneg hf_nn hT.le c
          refine cluster_boundary_sum_nonneg (monotone_diffusionPotential_pwConstA uNode aVal)
            huLR hA_eq' hRH' hOl' hAL' hAR' hΨc ?_ ?_
          · have hk_n : kc ≤ n := (hkl.le.trans hm).trans (riemannDim_le hn aVal)
            have hi₀_n : i₀ < n := hkc_lt_d.trans_le (riemannDim_le hn aVal)
            split_ifs with ha_i₀ hku
            · have hpos_kc := riemannClusterLeftIdx_of_pos hkc1 hk_n (by simpa [i₀] using ha_i₀)
              simp only [hpos_kc]
              exact ⟨fun _ ↦ trivial, fun h ↦ absurd (hku.trans h) (lt_irrefl _),
                fun h ↦ absurd h hku.ne'⟩
            · have hpos_kc := riemannClusterLeftIdx_of_pos hkc1 hk_n (by simpa [i₀] using ha_i₀)
              simp only [hpos_kc]
              exact ⟨fun h ↦ absurd h hku, fun _ ↦ trivial, fun _ ↦ by ring⟩
            · have hnp : aVal ⟨kc - 1, (Nat.sub_lt hkc1 zero_lt_one).trans_le hk_n⟩ ≤ 0 :=
                not_lt.mp ha_i₀
              have hAL0 : AL' = 0 := riemannLeftDiffDeriv_of_nonpos uNode vVal ξ hkc1
                (hkl.le.trans hm) hnp
              dsimp only [AL'] at hAL0
              exact ⟨fun h ↦ by simp [Real.sign_of_pos (sub_pos.mpr h)],
                fun h ↦ by simp [Real.sign_of_neg (sub_neg.mpr h)],
                fun _ ↦ by rw [hAL0, neg_zero, mul_zero]⟩
          · split_ifs with hlcn ha_lc huk
            · exact ⟨fun h ↦ absurd (huk.trans h) (lt_irrefl _), fun _ ↦ rfl,
                fun h ↦ absurd h huk.ne⟩
            · exact ⟨fun _ ↦ rfl, fun h ↦ absurd h huk, fun _ ↦ by ring⟩
            · have hAR0 : AR' = 0 :=
                riemannRightDiffDeriv_of_nonpos uNode vVal ξ (fun _ ↦ not_lt.mp ha_lc)
              dsimp only [AR'] at hAR0
              exact ⟨fun h ↦ by simp [Real.sign_of_pos (sub_pos.mpr h)],
                fun h ↦ by simp [Real.sign_of_neg (sub_neg.mpr h)],
                fun _ ↦ by rw [hAR0, neg_zero, mul_zero]⟩
            · have hAR0 : AR' = 0 :=
                riemannRightDiffDeriv_of_nonpos uNode vVal ξ (fun h ↦ absurd h hlcn)
              dsimp only [AR'] at hAR0
              exact ⟨fun h ↦ by simp [Real.sign_of_pos (sub_pos.mpr h)],
                fun h ↦ by simp [Real.sign_of_neg (sub_neg.mpr h)],
                fun _ ↦ by rw [hAR0, neg_zero, mul_zero]⟩
        linarith
  have hd_gap : b (riemannDim hn aVal) < b (riemannDim hn aVal + 1) := by
    dsimp only [b]
    rw [clampedBreak_of_gt aVal ξ A₀ B₀ (Nat.lt_succ_self _)]
    rcases Nat.eq_zero_or_pos (riemannDim hn aVal) with hd0 | hd_pos
    · rw [hd0, clampedBreak_zero]; exact hAB
    · rw [clampedBreak_of_pos_le aVal ξ A₀ B₀ hd_pos le_rfl]
      exact hB₀_lt _
  have hd_ind := hind (riemannDim hn aVal) le_rfl (Or.inr hd_gap)
  have hd_last := intervalIntegral_clampedPiece_ge hu_mono vVal aVal hadm.monotone k f hf_nn
    hT.le hΨA₀ hΨB₀ hJ_int le_rfl hd_gap
  have hR_d : rightEndpointTerm hn uNode vVal aVal ξ k Ψ b (riemannDim hn aVal) = 0 := by
    rw [rightEndpointTerm, dite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))]
  have hsum_all : (∑ i ∈ Finset.range (riemannDim hn aVal + 1), ∫ y in b i..b (i + 1), J y) =
      ∫ y in A₀..B₀, J y := by
    have hb0 : b 0 = A₀ := clampedBreak_zero aVal ξ A₀ B₀
    have hbd1 : b (riemannDim hn aVal + 1) = B₀ :=
      clampedBreak_of_gt aVal ξ A₀ B₀ (Nat.lt_succ_self _)
    rw [← hb0, ← hbd1]
    exact intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ hJ_int.intervalIntegrable
  have hint_eq : (∫ y in A₀..B₀, J y) = ∫ y : ℝ, J y :=
    intervalIntegral.integral_eq_integral_of_support_subset hJ_supp
  rw [← hint_eq, ← hsum_all, Finset.sum_range_succ]
  linarith

end BackwardVariational

end Papers.arxiv_2301_13292
