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

public import Papers.arxiv_2301_13292.EntropyFunctional
public import Papers.arxiv_2301_13292.EntropySolution
public import Papers.arxiv_2301_13292.SelfSimilarReduction
public import Papers.arxiv_2301_13292.VariationalBackward

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2301_13292.ClusterOptimality
import Papers.arxiv_2301_13292.OleinikCondition
import Papers.arxiv_2301_13292.PiecewiseGaussian
import Papers.arxiv_2301_13292.RankineHugoniot
import Papers.arxiv_2301_13292.RiemannJump
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Variational Equivalence for Self-Similar Riemann Entropy Solutions

Formalizes Theorem 1 of E. Yu. Panov, *On the structure of entropy solutions to
the Riemann problem for a degenerate nonlinear parabolic equation* (arXiv:2301.13292), together
with existence, uniqueness, and a non-vacuous mixed parabolic-hyperbolic witness, under standard
Lean axioms.

## Main declarations

- `isMinOn_of_isParabolicEntropySolution_riemannSelfSimilarSol`: forward implication of
  Theorem 1.
- `isParabolicEntropySolution_riemannSelfSimilarSol_iff_isMinOn`: full variational equivalence
  (Theorem 1).
- `riemannSelfSimilarSol_minimizer_isParabolicEntropySolution`,
  `eq_riemannEntropyMinimizer_of_isParabolicEntropySolution`,
  `existsUnique_riemannSelfSimilarSol_isParabolicEntropySolution`: existence and uniqueness of the
  self-similar Riemann entropy solution via the unique cone minimizer.
- `mixedRiemann_n3_entropy_witness`: concrete `n = 3` non-vacuity witness with mixed
  parabolic (`a = 1`) and hyperbolic (`a = 0`) intervals.

## Source correspondence

`NonltDiff.tex`:
- Section 4 (`\label{th1}`, lines 364–397):
  `isParabolicEntropySolution_riemannSelfSimilarSol_iff_isMinOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Local integrability and smooth ray-extension helpers -/

private lemma locallyIntegrable_pwConstV {n : ℕ} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) : LocallyIntegrable (pwConstV uNode vVal) volume :=
  (memLp_top_pwConstV uNode vVal).locallyIntegrable le_top

private lemma locallyIntegrable_pwConstA_sq {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (aVal : Fin n → ℝ) :
    LocallyIntegrable (fun s ↦ pwConstA uNode aVal s ^ 2) volume := by
  have heq : (fun s ↦ pwConstA uNode aVal s ^ 2) = pwConst uNode (fun k ↦ aVal k ^ 2) :=
    funext fun s ↦ by rw [pwConstA_sq_eq hu_mono, pwConst_def]
  rw [heq]
  exact (memLp_top_pwConst uNode (fun k ↦ aVal k ^ 2)).locallyIntegrable le_top

private lemma exists_ereal_between_left {a : EReal} {c : ℝ} (hac : a < (c : EReal)) :
    ∃ yL : ℝ, a < (yL : EReal) ∧ yL < c := by
  cases a with
  | bot => exact ⟨c - 1, EReal.bot_lt_coe _, sub_one_lt c⟩
  | coe x =>
    rw [EReal.coe_lt_coe_iff] at hac
    exact ⟨(x + c) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
  | top => exact False.elim (not_top_lt hac)

private lemma exists_ereal_between_right {c : ℝ} {b : EReal} (hcb : (c : EReal) < b) :
    ∃ yR : ℝ, c < yR ∧ (yR : EReal) < b := by
  cases b with
  | bot => exact False.elim (not_lt_bot hcb)
  | coe x =>
    rw [EReal.coe_lt_coe_iff] at hcb
    exact ⟨(c + x) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨c + 1, lt_add_one c, EReal.coe_lt_top _⟩

private lemma contDiffOn_comp_snd_div_fst {w : ℝ → ℝ} (hw : ContDiff ℝ (2 : ℕ∞) w)
    {U : Set (ℝ × ℝ)} (hU : ∀ p ∈ U, p.1 ≠ 0) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ w (p.2 / p.1)) U :=
  hw.comp_contDiffOn (contDiff_snd.contDiffOn.div contDiff_fst.contDiffOn hU)

private lemma exists_left_ray_extension {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal)
    {k l : ℕ} (hkl : IsMaximalCluster hn aVal ξ k l) {yL yR : ℝ}
    (hyL1 : riemannBreak hn aVal ξ (k - 1) < (yL : EReal)) :
    let d := riemannDim hn aVal
    let hk_idx : k - 1 < d := (Nat.sub_lt hkl.one_le zero_lt_one).trans_le (hkl.le.trans hkl.le_dim)
    let c := ξ ⟨k - 1, hk_idx⟩
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ yL * p.1 < p.2 ∧ p.2 < yR * p.1}
    let γ : ℝ → ℝ := fun t ↦ c * t
    ∃ uL phiL AL : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 uL U ∧ ContDiffOn ℝ 1 phiL U ∧ ContDiffOn ℝ 2 AL U ∧
      Set.EqOn (riemannSelfSimilarSol hn uNode vVal aVal ξ) uL (U ∩ {p | p.2 < γ p.1}) ∧
      Set.EqOn (fun p ↦ advectiveFlux (pwConstV uNode vVal)
        (riemannSelfSimilarSol hn uNode vVal aVal ξ p)) phiL (U ∩ {p | p.2 < γ p.1}) ∧
      Set.EqOn (fun p ↦ diffusionPotential (pwConstA uNode aVal)
        (riemannSelfSimilarSol hn uNode vVal aVal ξ p)) AL (U ∩ {p | p.2 < γ p.1}) ∧
      uL (1, c) = uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
        ((riemannClusterLeftIdx_le aVal k).trans
          ((hkl.le.trans hkl.le_dim).trans (riemannDim_le hn aVal)))⟩ ∧
      deriv (fun y ↦ AL (1, y)) c = riemannLeftDiffDeriv hn uNode vVal aVal ξ k := by
  intro d hk_idx c U γ
  have hadm : IsAdmissibleRiemannVec hn aVal ξ := (mem_riemannCone_iff hn aVal ξ).mp hξ
  have hk1 : 1 ≤ k := hkl.one_le
  have hkd : k ≤ d := hkl.le.trans hkl.le_dim
  have hkn : k ≤ n := hkd.trans (riemannDim_le hn aVal)
  have hk1_n : k - 1 < n := (Nat.sub_lt hk1 zero_lt_one).trans_le hkn
  have hk1_d : k - 1 ≤ d := (Nat.sub_le k 1).trans hkd
  have hU_ne : ∀ p ∈ U, p.1 ≠ 0 := fun _ hp ↦ hp.1.ne'
  have h_mem_Ioo : ∀ p ∈ U ∩ {p | p.2 < γ p.1},
      riemannBreak hn aVal ξ (k - 1) < ((p.2 / p.1 : ℝ) : EReal) ∧
        ((p.2 / p.1 : ℝ) : EReal) < riemannBreak hn aVal ξ ((k - 1) + 1) := by
    intro p ⟨hpU, hpL⟩
    have hp1 : 0 < p.1 := hpU.1
    have hlt1 : yL < p.2 / p.1 := (lt_div_iff₀ hp1).mpr hpU.2.1
    have hlt2 : p.2 / p.1 < c := (div_lt_iff₀ hp1).mpr (by simpa [γ] using hpL)
    refine ⟨hyL1.trans (EReal.coe_lt_coe_iff.mpr hlt1), ?_⟩
    rw [Nat.sub_add_cancel hk1, hkl.riemannBreak_eq le_rfl hkl.le]
    exact EReal.coe_lt_coe_iff.mpr hlt2
  by_cases ha : 0 < aVal ⟨k - 1, hk1_n⟩
  · let j : Fin n := ⟨k - 1, hk1_n⟩
    let u₀ : ℝ := uNode j.castSucc
    let u₁ : ℝ := uNode j.succ
    let v : ℝ := vVal j
    let a : ℝ := aVal j
    let L : ℝ := extGaussCDF ((riemannBreak hn aVal ξ (k - 1) - (v : EReal)) / (a : EReal))
    let R : ℝ := extGaussCDF ((riemannBreak hn aVal ξ k - (v : EReal)) / (a : EReal))
    let D : ℝ := R - L
    let wL : ℝ → ℝ :=
      fun y ↦ u₀ + (u₁ - u₀) * ((cdf (gaussianReal 0 1) ((y - v) / a) - L) / D)
    let uL : ℝ × ℝ → ℝ := fun p ↦ wL (p.2 / p.1)
    let phiL : ℝ × ℝ → ℝ :=
      fun p ↦ (∫ s in 0..u₀, pwConstV uNode vVal s) + v * (wL (p.2 / p.1) - u₀)
    let AL : ℝ × ℝ → ℝ :=
      fun p ↦ (∫ s in 0..u₀, pwConstA uNode aVal s ^ 2) + a ^ 2 * (wL (p.2 / p.1) - u₀)
    have hD_pos : 0 < D := by
      have hbr : riemannBreak hn aVal ξ (k - 1) < riemannBreak hn aVal ξ k :=
        hkl.riemannBreak_left_lt.trans_eq (hkl.riemannBreak_eq le_rfl hkl.le).symm
      exact cdf_sub_div_pos_of_lt ha hbr
    have hwL_cd : ContDiff ℝ (2 : ℕ∞) wL := contDiff_pieceGauss 2 u₀ u₁ v a L D
    have huL_cd2 : ContDiffOn ℝ 2 uL U := contDiffOn_comp_snd_div_fst hwL_cd hU_ne
    have h_diff_cd2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ wL (p.2 / p.1) - u₀) U :=
      huL_cd2.sub contDiffOn_const
    refine ⟨uL, phiL, AL, huL_cd2.of_le (by norm_num),
      (contDiffOn_const.add (contDiffOn_const.mul h_diff_cd2)).of_le (by norm_num),
      contDiffOn_const.add (contDiffOn_const.mul h_diff_cd2), ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      rw [riemannSelfSimilarSol_apply]
      have h_eq := riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hadm.monotone hk1_d hk1_n ha hx1 hx2
      simpa [uL, wL, u₀, u₁, v, a, L, R, D, j, Nat.sub_add_cancel hk1] using h_eq
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      have h_mem := riemannAnsatz_mem_Ioo_of_mem_Ioo_pos hu_mono vVal hadm.monotone
        hk1_d hk1_n ha hx1 hx2
      have h_eq := riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hadm.monotone hk1_d hk1_n ha hx1 hx2
      have hw_mem : wL (p.2 / p.1) ∈ Set.Icc u₀ u₁ := by
        have hIcc : riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) ∈ Set.Icc u₀ u₁ :=
          Set.Ioo_subset_Icc_self (by simpa [u₀, u₁, j, Nat.sub_add_cancel hk1] using h_mem)
        have heq' : riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) = wL (p.2 / p.1) := by
          simpa [wL, u₀, u₁, v, a, L, R, D, j, Nat.sub_add_cancel hk1] using h_eq
        rwa [← heq']
      dsimp only
      rw [advectiveFlux_apply, riemannSelfSimilarSol_apply, h_eq]
      have h_int := intervalIntegral_zero_pwConstV_of_mem_Icc hu_mono vVal hw_mem
      simpa [phiL, wL, u₀, u₁, v, a, L, R, D, j, Nat.sub_add_cancel hk1] using h_int
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      have h_mem := riemannAnsatz_mem_Ioo_of_mem_Ioo_pos hu_mono vVal hadm.monotone
        hk1_d hk1_n ha hx1 hx2
      have h_eq := riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hadm.monotone hk1_d hk1_n ha hx1 hx2
      have hw_mem : wL (p.2 / p.1) ∈ Set.Icc u₀ u₁ := by
        have hIcc : riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) ∈ Set.Icc u₀ u₁ :=
          Set.Ioo_subset_Icc_self (by simpa [u₀, u₁, j, Nat.sub_add_cancel hk1] using h_mem)
        have heq' : riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) = wL (p.2 / p.1) := by
          simpa [wL, u₀, u₁, v, a, L, R, D, j, Nat.sub_add_cancel hk1] using h_eq
        rwa [← heq']
      dsimp only
      rw [diffusionPotential_apply, riemannSelfSimilarSol_apply, h_eq]
      have h_int := intervalIntegral_zero_pwConstA_sq_of_mem_Icc hu_mono aVal hw_mem
      simpa [AL, wL, u₀, u₁, v, a, L, R, D, j, Nat.sub_add_cancel hk1] using h_int
    · have hR_eq : R = cdf (gaussianReal 0 1) ((c - v) / a) := by
        dsimp only [R]
        rw [hkl.riemannBreak_eq le_rfl hkl.le, ← EReal.coe_sub, ← EReal.coe_div, extGaussCDF_coe]
      have h_left_idx : riemannClusterLeftIdx aVal k = k :=
        riemannClusterLeftIdx_of_pos hk1 hkn ha
      dsimp only [uL, wL]
      rw [div_one, ← hR_eq, show R - L = D from rfl, div_self hD_pos.ne', mul_one, add_sub_cancel]
      exact congrArg uNode (Fin.ext (by simp [j, Nat.sub_add_cancel hk1, h_left_idx]))
    · have hw_deriv : HasDerivAt wL
          ((u₁ - u₀) / (a * D) * gaussianPDFReal 0 1 ((c - v) / a)) c :=
        hasDerivAt_pieceGauss u₀ u₁ v a L D c ha.ne' hD_pos.ne'
      have hA_deriv : HasDerivAt (fun y ↦ AL (1, y))
          (a ^ 2 * ((u₁ - u₀) / (a * D) * gaussianPDFReal 0 1 ((c - v) / a))) c := by
        have h_base := ((hw_deriv.sub_const u₀).const_mul (a ^ 2)).const_add
          (∫ s in 0..u₀, pwConstA uNode aVal s ^ 2)
        simpa [AL, div_one] using h_base
      rw [hA_deriv.deriv, riemannLeftDiffDeriv_of_pos uNode vVal ξ hk1 hkd ha]
      have ha0 : a ≠ 0 := ha.ne'
      have hD0 : D ≠ 0 := hD_pos.ne'
      have h_succ : uNode j.succ = uNode ⟨k, Nat.lt_succ_of_le hkn⟩ :=
        congrArg uNode (Fin.ext (by simp [j, Nat.sub_add_cancel hk1]))
      have h_cast : uNode j.castSucc = uNode ⟨k - 1, Nat.lt_succ_of_le hk1_n.le⟩ := rfl
      dsimp only [u₀, u₁, v, a, D, R, L]
      rw [h_succ, h_cast]
      dsimp only [j, c]
      field_simp
  · have ha_np : aVal ⟨k - 1, hk1_n⟩ ≤ 0 := not_lt.mp ha
    have h_left_idx : riemannClusterLeftIdx aVal k = k - 1 :=
      riemannClusterLeftIdx_of_nonpos hk1 hkn ha_np
    let uC : ℝ := uNode ⟨k - 1, Nat.lt_succ_of_le hk1_n.le⟩
    refine ⟨fun _ ↦ uC, fun _ ↦ advectiveFlux (pwConstV uNode vVal) uC,
      fun _ ↦ diffusionPotential (pwConstA uNode aVal) uC,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      rw [riemannSelfSimilarSol_apply]
      exact riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hadm.monotone hk1_d
        (fun _ ↦ ha_np) hx1 hx2
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      dsimp only
      rw [riemannSelfSimilarSol_apply,
        riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hadm.monotone hk1_d (fun _ ↦ ha_np) hx1 hx2]
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      dsimp only
      rw [riemannSelfSimilarSol_apply,
        riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hadm.monotone hk1_d (fun _ ↦ ha_np) hx1 hx2]
    · exact congrArg uNode (Fin.ext (by simp [h_left_idx]))
    · rw [deriv_const, riemannLeftDiffDeriv_of_nonpos uNode vVal ξ hk1 hkd ha_np]

private lemma exists_right_ray_extension {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal)
    {k l : ℕ} (hkl : IsMaximalCluster hn aVal ξ k l) {yL yR : ℝ}
    (hyR2 : (yR : EReal) < riemannBreak hn aVal ξ (l + 1)) :
    let d := riemannDim hn aVal
    let hk_idx : k - 1 < d := (Nat.sub_lt hkl.one_le zero_lt_one).trans_le (hkl.le.trans hkl.le_dim)
    let c := ξ ⟨k - 1, hk_idx⟩
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ yL * p.1 < p.2 ∧ p.2 < yR * p.1}
    let γ : ℝ → ℝ := fun t ↦ c * t
    ∃ uR phiR AR : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 uR U ∧ ContDiffOn ℝ 1 phiR U ∧ ContDiffOn ℝ 2 AR U ∧
      Set.EqOn (riemannSelfSimilarSol hn uNode vVal aVal ξ) uR (U ∩ {p | γ p.1 < p.2}) ∧
      Set.EqOn (fun p ↦ advectiveFlux (pwConstV uNode vVal)
        (riemannSelfSimilarSol hn uNode vVal aVal ξ p)) phiR (U ∩ {p | γ p.1 < p.2}) ∧
      Set.EqOn (fun p ↦ diffusionPotential (pwConstA uNode aVal)
        (riemannSelfSimilarSol hn uNode vVal aVal ξ p)) AR (U ∩ {p | γ p.1 < p.2}) ∧
      uR (1, c) = uNode ⟨l, Nat.lt_succ_of_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩ ∧
      deriv (fun y ↦ AR (1, y)) c = riemannRightDiffDeriv hn uNode vVal aVal ξ l := by
  intro d hk_idx c U γ
  have hadm : IsAdmissibleRiemannVec hn aVal ξ := (mem_riemannCone_iff hn aVal ξ).mp hξ
  have hl1 : 1 ≤ l := hkl.one_le.trans hkl.le
  have hld : l ≤ d := hkl.le_dim
  have hln_le : l ≤ n := hld.trans (riemannDim_le hn aVal)
  have hU_ne : ∀ p ∈ U, p.1 ≠ 0 := fun _ hp ↦ hp.1.ne'
  have h_mem_Ioo : ∀ p ∈ U ∩ {p | γ p.1 < p.2},
      riemannBreak hn aVal ξ l < ((p.2 / p.1 : ℝ) : EReal) ∧
        ((p.2 / p.1 : ℝ) : EReal) < riemannBreak hn aVal ξ (l + 1) := by
    intro p ⟨hpU, hpR⟩
    have hp1 : 0 < p.1 := hpU.1
    have hlt1 : c < p.2 / p.1 := (lt_div_iff₀ hp1).mpr (by simpa [γ] using hpR)
    have hlt2 : p.2 / p.1 < yR := (div_lt_iff₀ hp1).mpr hpU.2.2
    refine ⟨?_, (EReal.coe_lt_coe_iff.mpr hlt2).trans hyR2⟩
    rw [hkl.riemannBreak_eq hkl.le le_rfl]
    exact EReal.coe_lt_coe_iff.mpr hlt1
  by_cases h_pos : ∃ hln : l < n, 0 < aVal ⟨l, hln⟩
  · obtain ⟨hln, ha⟩ := h_pos
    let j : Fin n := ⟨l, hln⟩
    let u₀ : ℝ := uNode j.castSucc
    let u₁ : ℝ := uNode j.succ
    let v : ℝ := vVal j
    let a : ℝ := aVal j
    let L : ℝ := extGaussCDF ((riemannBreak hn aVal ξ l - (v : EReal)) / (a : EReal))
    let R : ℝ := extGaussCDF ((riemannBreak hn aVal ξ (l + 1) - (v : EReal)) / (a : EReal))
    let D : ℝ := R - L
    let wR : ℝ → ℝ :=
      fun y ↦ u₀ + (u₁ - u₀) * ((cdf (gaussianReal 0 1) ((y - v) / a) - L) / D)
    let uR : ℝ × ℝ → ℝ := fun p ↦ wR (p.2 / p.1)
    let phiR : ℝ × ℝ → ℝ :=
      fun p ↦ (∫ s in 0..u₀, pwConstV uNode vVal s) + v * (wR (p.2 / p.1) - u₀)
    let AR : ℝ × ℝ → ℝ :=
      fun p ↦ (∫ s in 0..u₀, pwConstA uNode aVal s ^ 2) + a ^ 2 * (wR (p.2 / p.1) - u₀)
    have hD_pos : 0 < D := by
      have hbr : riemannBreak hn aVal ξ l < riemannBreak hn aVal ξ (l + 1) :=
        (hkl.riemannBreak_eq hkl.le le_rfl).trans_lt hkl.lt_riemannBreak_right
      exact cdf_sub_div_pos_of_lt ha hbr
    have hwR_cd : ContDiff ℝ (2 : ℕ∞) wR := contDiff_pieceGauss 2 u₀ u₁ v a L D
    have huR_cd2 : ContDiffOn ℝ 2 uR U := contDiffOn_comp_snd_div_fst hwR_cd hU_ne
    have h_diff_cd2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ wR (p.2 / p.1) - u₀) U :=
      huR_cd2.sub contDiffOn_const
    refine ⟨uR, phiR, AR, huR_cd2.of_le (by norm_num),
      (contDiffOn_const.add (contDiffOn_const.mul h_diff_cd2)).of_le (by norm_num),
      contDiffOn_const.add (contDiffOn_const.mul h_diff_cd2), ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      rw [riemannSelfSimilarSol_apply]
      have h_eq := riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hadm.monotone hld hln ha hx1 hx2
      simpa [uR, wR, u₀, u₁, v, a, L, R, D, j] using h_eq
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      have h_mem := riemannAnsatz_mem_Ioo_of_mem_Ioo_pos hu_mono vVal hadm.monotone
        hld hln ha hx1 hx2
      have h_eq := riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hadm.monotone hld hln ha hx1 hx2
      have hw_mem : wR (p.2 / p.1) ∈ Set.Icc u₀ u₁ := by
        have hIcc : riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) ∈ Set.Icc u₀ u₁ :=
          Set.Ioo_subset_Icc_self (by simpa [u₀, u₁, j] using h_mem)
        have heq' : riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) = wR (p.2 / p.1) := by
          simpa [wR, u₀, u₁, v, a, L, R, D, j] using h_eq
        rwa [← heq']
      dsimp only
      rw [advectiveFlux_apply, riemannSelfSimilarSol_apply, h_eq]
      have h_int := intervalIntegral_zero_pwConstV_of_mem_Icc hu_mono vVal hw_mem
      simpa [phiR, wR, u₀, u₁, v, a, L, R, D, j] using h_int
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      have h_mem := riemannAnsatz_mem_Ioo_of_mem_Ioo_pos hu_mono vVal hadm.monotone
        hld hln ha hx1 hx2
      have h_eq := riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hadm.monotone hld hln ha hx1 hx2
      have hw_mem : wR (p.2 / p.1) ∈ Set.Icc u₀ u₁ := by
        have hIcc : riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) ∈ Set.Icc u₀ u₁ :=
          Set.Ioo_subset_Icc_self (by simpa [u₀, u₁, j] using h_mem)
        have heq' : riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) = wR (p.2 / p.1) := by
          simpa [wR, u₀, u₁, v, a, L, R, D, j] using h_eq
        rwa [← heq']
      dsimp only
      rw [diffusionPotential_apply, riemannSelfSimilarSol_apply, h_eq]
      have h_int := intervalIntegral_zero_pwConstA_sq_of_mem_Icc hu_mono aVal hw_mem
      simpa [AR, wR, u₀, u₁, v, a, L, R, D, j] using h_int
    · have hL_eq : L = cdf (gaussianReal 0 1) ((c - v) / a) := by
        dsimp only [L]
        rw [hkl.riemannBreak_eq hkl.le le_rfl, ← EReal.coe_sub, ← EReal.coe_div, extGaussCDF_coe]
      dsimp only [uR, wR]
      rw [div_one, ← hL_eq, sub_self, zero_div, mul_zero, add_zero]
      rfl
    · have hw_deriv : HasDerivAt wR
          ((u₁ - u₀) / (a * D) * gaussianPDFReal 0 1 ((c - v) / a)) c :=
        hasDerivAt_pieceGauss u₀ u₁ v a L D c ha.ne' hD_pos.ne'
      have hA_deriv : HasDerivAt (fun y ↦ AR (1, y))
          (a ^ 2 * ((u₁ - u₀) / (a * D) * gaussianPDFReal 0 1 ((c - v) / a))) c := by
        have h_base := ((hw_deriv.sub_const u₀).const_mul (a ^ 2)).const_add
          (∫ s in 0..u₀, pwConstA uNode aVal s ^ 2)
        simpa [AR, div_one] using h_base
      have hxi_eq : ξ ⟨l - 1, (Nat.sub_lt hl1 zero_lt_one).trans_le hld⟩ = c :=
        hkl.xi_eq hkl.le le_rfl
      rw [hA_deriv.deriv, riemannRightDiffDeriv_of_pos uNode vVal ξ hl1 hld hln ha, hxi_eq]
      have ha0 : a ≠ 0 := ha.ne'
      have hD0 : D ≠ 0 := hD_pos.ne'
      have h_succ : uNode j.succ = uNode ⟨l + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hln)⟩ := rfl
      have h_cast : uNode j.castSucc = uNode ⟨l, Nat.lt_succ_of_le hln_le⟩ := rfl
      dsimp only [u₀, u₁, v, a, D, R, L]
      rw [h_succ, h_cast]
      dsimp only [j]
      field_simp
  · have ha_np : ∀ hln : l < n, aVal ⟨l, hln⟩ ≤ 0 :=
      fun hln ↦ not_lt.mp fun ha ↦ h_pos ⟨hln, ha⟩
    let uC : ℝ := uNode ⟨l, Nat.lt_succ_of_le hln_le⟩
    refine ⟨fun _ ↦ uC, fun _ ↦ advectiveFlux (pwConstV uNode vVal) uC,
      fun _ ↦ diffusionPotential (pwConstA uNode aVal) uC,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, rfl, ?_⟩
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      rw [riemannSelfSimilarSol_apply]
      exact riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hadm.monotone hld ha_np hx1 hx2
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      dsimp only
      rw [riemannSelfSimilarSol_apply,
        riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hadm.monotone hld ha_np hx1 hx2]
    · intro p hp
      obtain ⟨hx1, hx2⟩ := h_mem_Ioo p hp
      dsimp only
      rw [riemannSelfSimilarSol_apply,
        riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hadm.monotone hld ha_np hx1 hx2]
    · rw [deriv_const, riemannRightDiffDeriv_of_nonpos uNode vVal ξ ha_np]

/-! ### 2. Main variational equivalence, uniqueness, and mixed witness -/

/-- Forward implication of Theorem 1: if the self-similar Riemann ansatz
`riemannSelfSimilarSol` is a parabolic entropy solution on `Π = {t > 0}`, then its break
vector `ξ` minimizes `riemannEntropy` over `riemannCone`. -/
theorem isMinOn_of_isParabolicEntropySolution_riemannSelfSimilarSol
    {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ aVal i)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal)
    (hsol : IsParabolicEntropySolution (pwConstV uNode vVal) (pwConstA uNode aVal)
      (riemannInit uNode) (riemannSelfSimilarSol hn uNode vVal aVal ξ)) :
    IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ := by
  have hadm : IsAdmissibleRiemannVec hn aVal ξ := (mem_riemannCone_iff hn aVal ξ).mp hξ
  have hv_loc : LocallyIntegrable (pwConstV uNode vVal) volume :=
    locallyIntegrable_pwConstV uNode vVal
  have ha_loc : LocallyIntegrable (fun s ↦ pwConstA uNode aVal s ^ 2) volume :=
    locallyIntegrable_pwConstA_sq hu_mono aVal
  have hweak : IsParabolicWeakSolution (pwConstV uNode vVal) (pwConstA uNode aVal)
      (riemannInit uNode) (riemannSelfSimilarSol hn uNode vVal aVal ξ) :=
    hsol.isParabolicWeakSolution hv_loc ha_loc
  rw [isMinOn_riemannEntropy_iff_all_clusters_rh_oleinik hu_mono vVal ha_nonneg hξ]
  intro k l hkl
  have hk_idx : k - 1 < riemannDim hn aVal :=
    (Nat.sub_lt hkl.one_le zero_lt_one).trans_le (hkl.le.trans hkl.le_dim)
  let c : ℝ := ξ ⟨k - 1, hk_idx⟩
  obtain ⟨yL, hyL1, hyL2⟩ := exists_ereal_between_left hkl.riemannBreak_left_lt
  obtain ⟨yR, hyR1, hyR2⟩ := exists_ereal_between_right hkl.lt_riemannBreak_right
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ yL * p.1 < p.2 ∧ p.2 < yR * p.1}
  let γ : ℝ → ℝ := fun t ↦ c * t
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt (continuous_const.mul continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_const.mul continuous_fst)))
  have hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)) := fun p hp ↦
    (mem_coe_upperHalfPlanePi p).mpr hp.1
  have hγ : ContDiff ℝ 1 γ := contDiff_const.mul contDiff_id
  have ht₀ : (1, γ 1) ∈ U := ⟨one_pos, by simpa [γ] using hyL2, by simpa [γ] using hyR1⟩
  have h_dγ : deriv γ 1 = c := by simp [γ]
  obtain ⟨uL, phiL, AL, huL_cd, hphiL_cd, hAL_cd, huL_eq, hphiL_eq, hAL_eq, huL_val, hAL_der⟩ :=
    exists_left_ray_extension hu_mono vVal hξ hkl (yR := yR) hyL1
  obtain ⟨uR, phiR, AR, huR_cd, hphiR_cd, hAR_cd, huR_eq, hphiR_eq, hAR_eq, huR_val, hAR_der⟩ :=
    exists_right_ray_extension hu_mono vVal hξ hkl (yL := yL) hyR2
  obtain ⟨hphiL_val, hphiR_val⟩ := phi_eq_advectiveFlux_of_eqOn_sides hv_loc hU_open
    huL_cd.continuousOn hphiL_cd.continuousOn huR_cd.continuousOn hphiR_cd.continuousOn
    huL_eq hphiL_eq huR_eq hphiR_eq ht₀
  have h_rh := rankineHugoniot_of_isParabolicWeakSolution hweak hU_open hU_sub hγ
    huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  simp only [γ, mul_one] at huL_val hAL_der huR_val hAR_der hphiL_val hphiR_val h_rh
  rw [h_dγ, huL_val, huR_val, hphiL_val, hphiR_val, huL_val, huR_val, hAL_der, hAR_der,
    one_mul] at h_rh
  refine ⟨diffFlux_jump_eq_zero hu_mono ha_nonneg hadm hkl.one_le hkl.le hkl.le_dim
    (fun i hi1 hi2 ↦ hkl.riemannBreak_eq hi1 hi2), ?_, ?_⟩
  · simpa [advectiveFlux_apply, c] using h_rh
  · intro w hw
    have hu_le : uNode ⟨riemannClusterLeftIdx aVal k, Nat.lt_succ_of_le
        ((riemannClusterLeftIdx_le aVal k).trans
          ((hkl.le.trans hkl.le_dim).trans (riemannDim_le hn aVal)))⟩ ≤
        uNode ⟨l, Nat.lt_succ_of_le (hkl.le_dim.trans (riemannDim_le hn aVal))⟩ :=
      hu_mono.monotone (Fin.mk_le_mk.mpr ((riemannClusterLeftIdx_le aVal k).trans hkl.le))
    rcases lt_or_eq_of_le hu_le with hlt | heq
    · have hlt' : uL (1, γ 1) < uR (1, γ 1) := by
        simp only [γ, mul_one]; rw [huL_val, huR_val]; exact hlt
      have hw' : w ∈ Set.Icc (uL (1, γ 1)) (uR (1, γ 1)) := by
        simp only [γ, mul_one]; rw [huL_val, huR_val]; exact hw
      have h_ol := oleinik_of_isParabolicEntropySolution hsol hv_loc ha_loc hU_open hU_sub hγ
        huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq
        huR_eq hphiR_eq hAR_eq ht₀ hlt' w hw'
      simp only [γ, mul_one] at h_ol
      rw [h_dγ, huR_val, hphiR_val, huR_val, hAR_der, one_mul] at h_ol
      simp only [advectiveFlux_apply] at h_ol
      dsimp only [c] at h_ol
      linarith
    · have hw_eq : w = uNode ⟨l, Nat.lt_succ_of_le
          (hkl.le_dim.trans (riemannDim_le hn aVal))⟩ := by
        have hw1 := hw.1
        rw [heq] at hw1
        exact le_antisymm hw.2 hw1
      rw [hw_eq, sub_self, mul_zero, sub_self, add_zero, zero_sub, neg_nonpos]
      exact riemannRightDiffDeriv_nonneg hu_mono vVal hadm l

/-- Theorem 1: a self-similar Riemann ansatz `riemannSelfSimilarSol` with
`ξ ∈ riemannCone` is a parabolic entropy solution if and only if `ξ` minimizes `riemannEntropy`
over `riemannCone`. -/
theorem isParabolicEntropySolution_riemannSelfSimilarSol_iff_isMinOn
    {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ aVal i)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal) :
    IsParabolicEntropySolution (pwConstV uNode vVal) (pwConstA uNode aVal)
        (riemannInit uNode) (riemannSelfSimilarSol hn uNode vVal aVal ξ) ↔
      IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) ξ :=
  ⟨isMinOn_of_isParabolicEntropySolution_riemannSelfSimilarSol hu_mono vVal ha_nonneg hξ,
    isParabolicEntropySolution_riemannSelfSimilarSol_of_isMinOn hu_mono vVal ha_nonneg hξ⟩

/-- The self-similar ansatz evaluated at the unique variational minimizer
`riemannEntropyMinimizer` is a parabolic entropy solution. -/
theorem riemannSelfSimilarSol_minimizer_isParabolicEntropySolution
    {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ aVal i) :
    IsParabolicEntropySolution (pwConstV uNode vVal) (pwConstA uNode aVal)
      (riemannInit uNode)
      (riemannSelfSimilarSol hn uNode vVal aVal (riemannEntropyMinimizer hn uNode vVal aVal)) :=
  isParabolicEntropySolution_riemannSelfSimilarSol_of_isMinOn hu_mono vVal ha_nonneg
    (riemannEntropyMinimizer_mem_riemannCone hu_mono vVal ha_nonneg)
    (isMinOn_riemannEntropyMinimizer hu_mono vVal ha_nonneg)

/-- Uniqueness of the self-similar break vector: any `ξ ∈ riemannCone` yielding a parabolic
entropy solution equals `riemannEntropyMinimizer`. -/
theorem eq_riemannEntropyMinimizer_of_isParabolicEntropySolution
    {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ aVal i)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : ξ ∈ riemannCone hn aVal)
    (hsol : IsParabolicEntropySolution (pwConstV uNode vVal) (pwConstA uNode aVal)
      (riemannInit uNode) (riemannSelfSimilarSol hn uNode vVal aVal ξ)) :
    ξ = riemannEntropyMinimizer hn uNode vVal aVal :=
  riemannEntropyMinimizer_eq_of_isMinOn hu_mono vVal ha_nonneg hξ
    (isMinOn_of_isParabolicEntropySolution_riemannSelfSimilarSol hu_mono vVal ha_nonneg hξ hsol)

/-- Existence and uniqueness of the self-similar Riemann entropy solution within
`riemannCone`. -/
theorem existsUnique_riemannSelfSimilarSol_isParabolicEntropySolution
    {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ aVal i) :
    ∃! ξ ∈ riemannCone hn aVal,
      IsParabolicEntropySolution (pwConstV uNode vVal) (pwConstA uNode aVal)
        (riemannInit uNode) (riemannSelfSimilarSol hn uNode vVal aVal ξ) :=
  ⟨riemannEntropyMinimizer hn uNode vVal aVal,
    ⟨riemannEntropyMinimizer_mem_riemannCone hu_mono vVal ha_nonneg,
      riemannSelfSimilarSol_minimizer_isParabolicEntropySolution hu_mono vVal ha_nonneg⟩,
    fun _ ⟨hξ, hsol⟩ ↦
      eq_riemannEntropyMinimizer_of_isParabolicEntropySolution hu_mono vVal ha_nonneg hξ hsol⟩

/-- Non-vacuity witness on a mixed parabolic-hyperbolic `n = 3` Riemann datum (`aVal = ![1, 0, 1]`):
there exists a self-similar parabolic entropy solution in `riemannCone` taking values in both
parabolic intervals `(0, 1)` and `(2, 3)`. -/
theorem mixedRiemann_n3_entropy_witness :
    let uNode : Fin 4 → ℝ := ![0, 1, 2, 3]
    let vVal : Fin 3 → ℝ := ![-1, 0, 1]
    let aVal : Fin 3 → ℝ := ![1, 0, 1]
    let hn : 0 < 3 := Nat.succ_pos 2
    ∃ ξ ∈ riemannCone hn aVal,
      IsParabolicEntropySolution (pwConstV uNode vVal) (pwConstA uNode aVal)
        (riemannInit uNode) (riemannSelfSimilarSol hn uNode vVal aVal ξ) ∧
      ∃ y₁ y₂ : ℝ,
        riemannSelfSimilarSol hn uNode vVal aVal ξ (1, y₁) ∈ Set.Ioo 0 1 ∧
        riemannSelfSimilarSol hn uNode vVal aVal ξ (1, y₂) ∈ Set.Ioo 2 3 := by
  intro uNode vVal aVal hn
  have hu_mono : StrictMono uNode :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [uNode]
  have ha_nonneg : ∀ i : Fin 3, 0 ≤ aVal i := fun i ↦ by fin_cases i <;> norm_num [aVal]
  have ha0 : 0 < aVal ⟨0, by decide⟩ := by norm_num [aVal]
  have ha2 : 0 < aVal ⟨2, by decide⟩ := by norm_num [aVal]
  let ξ₀ := riemannEntropyMinimizer hn uNode vVal aVal
  have hξ₀_cone : ξ₀ ∈ riemannCone hn aVal :=
    riemannEntropyMinimizer_mem_riemannCone hu_mono vVal ha_nonneg
  have hξ₀_adm : IsAdmissibleRiemannVec hn aVal ξ₀ := (mem_riemannCone_iff hn aVal ξ₀).mp hξ₀_cone
  have hsol : IsParabolicEntropySolution (pwConstV uNode vVal) (pwConstA uNode aVal)
      (riemannInit uNode) (riemannSelfSimilarSol hn uNode vVal aVal ξ₀) :=
    riemannSelfSimilarSol_minimizer_isParabolicEntropySolution hu_mono vVal ha_nonneg
  have hd : riemannDim hn aVal = 2 := riemannDim_of_pos hn ha2
  let y₁ : ℝ := ξ₀ ⟨0, by omega⟩ - 1
  let y₂ : ℝ := ξ₀ ⟨1, by omega⟩ + 1
  have hy₁ : riemannSelfSimilarSol hn uNode vVal aVal ξ₀ (1, y₁) ∈ Set.Ioo 0 1 := by
    rw [riemannSelfSimilarSol_apply, div_one]
    have hx1 : riemannBreak hn aVal ξ₀ 0 < (y₁ : EReal) := by
      rw [riemannBreak_zero]; exact EReal.bot_lt_coe _
    have hx2 : (y₁ : EReal) < riemannBreak hn aVal ξ₀ 1 := by
      rw [riemannBreak_succ hn aVal ξ₀ (by omega : 0 < riemannDim hn aVal), EReal.coe_lt_coe_iff]
      exact sub_one_lt _
    have hmem := riemannAnsatz_mem_Ioo_of_mem_Ioo_pos hu_mono vVal hξ₀_adm.monotone
      (Nat.zero_le _) (by decide : 0 < 3) ha0 hx1 hx2
    simpa [uNode] using hmem
  have hy₂ : riemannSelfSimilarSol hn uNode vVal aVal ξ₀ (1, y₂) ∈ Set.Ioo 2 3 := by
    rw [riemannSelfSimilarSol_apply, div_one]
    have hx1 : riemannBreak hn aVal ξ₀ 2 < (y₂ : EReal) := by
      rw [riemannBreak_succ hn aVal ξ₀ (by omega : 1 < riemannDim hn aVal), EReal.coe_lt_coe_iff]
      exact lt_add_one _
    have hx2 : (y₂ : EReal) < riemannBreak hn aVal ξ₀ 3 := by
      have h3 : riemannBreak hn aVal ξ₀ 3 = ⊤ := by
        simpa [hd] using riemannBreak_succ_dim hn aVal ξ₀
      rw [h3]; exact EReal.coe_lt_top _
    have hmem := riemannAnsatz_mem_Ioo_of_mem_Ioo_pos hu_mono vVal hξ₀_adm.monotone
      (by omega : 2 ≤ riemannDim hn aVal) (by decide : 2 < 3) ha2 hx1 hx2
    simpa [uNode] using hmem
  exact ⟨ξ₀, hξ₀_cone, hsol, y₁, y₂, hy₁, hy₂⟩

end Papers.arxiv_2301_13292
