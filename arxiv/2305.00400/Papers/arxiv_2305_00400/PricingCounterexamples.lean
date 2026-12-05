module

/- Source paper attribution (adapted work): Shourya Bose, Kejun Chen, and Yu Zhang,
"On LinDistFlow Model Congestion Pricing: Bounding the Changes in Power Tariffs",
arXiv:2305.00400 (2023-04-30), https://arxiv.org/abs/2305.00400.
Copyright © 2023 Shourya Bose, Kejun Chen, and Yu Zhang.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
AI-generated Lean 4 adaptation with no author endorsement. -/

public import Papers.arxiv_2305_00400.MarginalPricing

import TauCeti.Analysis.Convex.Differentiability

/-!
# Counterexamples and Sharpness Witnesses for Theorem 1 (`arXiv:2305.00400v1`)

This module constructs compiling counterexamples on `case4baNetwork` with branch-impedance OPF
instances (`LinDistFlowOpf.ofBranchImpedances`) demonstrating sharpness of two conditions in
Theorem 1 of Bose, Chen, and Zhang (`arXiv:2305.00400v1`, compiled
`ISIECameraReady.tex` before `\end{document}`):

1. **Multiplier-projection equality in Theorem 1 (`\label{prop:1}`, lines 387–395)**:
   on `errataVoltageOpf : LinDistFlowOpf case4baNetwork`, all hypotheses of Theorem 1 hold (Slater
   feasibility, Assumption 1 KKT, differentiability of `reducedOptVal`, nonempty binding set `{1}`,
   `K > 0`, empty uncongested binding set, nonzero flow marginal cost), yet the reactive load
   marginal price jumps by `2 > √2 = K ∑ |C^{flow}|` when `P.linGᵀ *ᵥ Γ₁.lam ≠ P.linGᵀ *ᵥ Γ₂.lam`.
2. **Non-strict positivity of `K_{f̄₁}` (`\label{prop:1}`, line 394)**:
   on `case4baKZeroOpf : LinDistFlowOpf case4baNetwork` (with `λ₁* = λ₂* = 0`), every hypothesis
   of Theorem 1 and its repaired statement holds jointly with binding branch `{0}` and flow
   marginal cost `-1`, yet `congestionBoundConst case4baNetwork {0} = 0` because branch `0` serves
   only generator bus `c4g₀`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2305_00400`:
- `errataVoltageOpf`, `erratum_thm1_missing_lam_eq_counterexample`.
- `case4baKZeroOpf`, `erratum_thm1_K_strict_pos_counterexample`.

## Source correspondence

`ISIECameraReady.tex` (`arXiv:2305.00400v1`, compiled text before
`\end{document}`):
- Theorem 1 (`\label{prop:1}`, lines 387–395).

## Formalization notes

- `erratum_thm1_missing_lam_eq_counterexample` witnesses why `P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam`
  is an explicit hypothesis in `MarginalPricing.lean` (`loadMarginalCost_sub_abs_le`).
- `erratum_thm1_K_strict_pos_counterexample` witnesses why `0 ≤ congestionBoundConst` (rather than
  `0 < congestionBoundConst`) is the sharp lower bound when a binding branch is upstream of no
  load buses.
-/

@[expose] public section

namespace Papers.arxiv_2305_00400

open Finset Matrix Relation
open scoped BigOperators InnerProductSpace Topology

/-! ### 1. Shared `case4baNetwork` helpers and Theorem 1 hypothesis sharpness witnesses -/

private lemma norm_pair_le_add (a b : ℝ) : ‖WithLp.toLp 2 (a, b)‖ ≤ |a| + |b| := by
  have hsplit : WithLp.toLp 2 (a, b) = WithLp.toLp 2 (a, (0 : ℝ)) + WithLp.toLp 2 ((0 : ℝ), b) := by
    rw [← WithLp.toLp_add]; simp
  rw [hsplit]
  refine (norm_add_le _ _).trans_eq ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs, Real.norm_eq_abs]

private def c4g₀ : GenBus case4baNetwork := ⟨0, by rw [case4baNetwork_isGen]; rfl⟩
private def c4l₁ : LoadBus case4baNetwork := ⟨1, by rw [case4baNetwork_isGen]; rfl⟩
private def c4l₂ : LoadBus case4baNetwork := ⟨2, by rw [case4baNetwork_isGen]; rfl⟩

private lemma e_genBus_eq (g : GenBus case4baNetwork) : g = c4g₀ := by
  rcases g with ⟨i, hi⟩; rw [case4baNetwork_isGen] at hi
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    first | rfl | exact absurd hi (by decide)

private lemma e_loadBus_cases (l : LoadBus case4baNetwork) : l = c4l₁ ∨ l = c4l₂ := by
  rcases l with ⟨i, hi⟩; rw [case4baNetwork_isGen] at hi
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hi (by decide)

private lemma e_sum_gen (f : GenBus case4baNetwork → ℝ) :
    ∑ g : GenBus case4baNetwork, f g = f c4g₀ := by
  refine Finset.sum_eq_single c4g₀ ?_ ?_
  · intro g _ hne; exact absurd (e_genBus_eq g) hne
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma e_sum_load (f : LoadBus case4baNetwork → ℝ) :
    ∑ l : LoadBus case4baNetwork, f l = f c4l₁ + f c4l₂ := by
  have hne : c4l₁ ≠ c4l₂ := fun h ↦ by
    have hv := congrArg Subtype.val h
    change (1 : Fin 3) = 2 at hv
    norm_num at hv
  rw [← Finset.sum_pair hne]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact e_loadBus_cases l

private lemma c4_branchFlows_eval (pg qg : GenVec case4baNetwork)
    (ℓ : LoadDemand case4baNetwork) :
    case4baNetwork.branchFlowVec 0 pg qg ℓ = WithLp.toLp 2 (-pg.ofLp c4g₀, -qg.ofLp c4g₀) ∧
      case4baNetwork.branchFlowVec 1 pg qg ℓ =
        WithLp.toLp 2 (-pg.ofLp c4g₀ - loadRealDemand ℓ c4l₁,
          -qg.ofLp c4g₀ - loadImagDemand ℓ c4l₁) ∧
      case4baNetwork.branchFlowVec 2 pg qg ℓ =
        WithLp.toLp 2 (-loadRealDemand ℓ c4l₂, -loadImagDemand ℓ c4l₂) := by
  have hre := case4baNetwork_branchRealFlow pg ℓ
  have him := case4baNetwork_branchImagFlow qg ℓ
  refine ⟨?_, ?_, ?_⟩ <;> rw [case4baNetwork.branchFlowVec_def]
  · rw [hre.1, him.1]; rfl
  · rw [hre.2.1, him.2.1]; rfl
  · rw [hre.2.2, him.2.2]; rfl

private lemma nhds_small_zero_load :
    ∀ᶠ ℓ' : LoadDemand case4baNetwork in 𝓝 0,
      |ℓ'.ofLp (.inl c4l₁)| ≤ 1 / 8 ∧ |ℓ'.ofLp (.inl c4l₂)| ≤ 1 / 8 ∧
        |ℓ'.ofLp (.inr c4l₁)| ≤ 1 / 8 ∧ |ℓ'.ofLp (.inr c4l₂)| ≤ 1 / 8 := by
  have hlt : ∀ u : LoadBus case4baNetwork ⊕ LoadBus case4baNetwork,
      ∀ᶠ ℓ' : LoadDemand case4baNetwork in 𝓝 0, |ℓ'.ofLp u| < 1 / 8 := fun u ↦
    (isOpen_lt (PiLp.continuous_apply 2
      (fun _ : LoadBus case4baNetwork ⊕ LoadBus case4baNetwork ↦ ℝ) u).abs
      continuous_const).mem_nhds (by norm_num)
  refine ((hlt (.inl c4l₁)).and ((hlt (.inl c4l₂)).and
    ((hlt (.inr c4l₁)).and (hlt (.inr c4l₂))))).mono fun ℓ' h ↦
    ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

private lemma nhds_small_branchLimit (fBar : BranchLimit 3) :
    ∀ᶠ f' in 𝓝 fBar,
      |f'.ofLp 0 - fBar.ofLp 0| ≤ 1 / 8 ∧ |f'.ofLp 1 - fBar.ofLp 1| ≤ 1 / 8 ∧
        |f'.ofLp 2 - fBar.ofLp 2| ≤ 1 / 8 := by
  have hlt : ∀ i : Fin 3, ∀ᶠ f' : BranchLimit 3 in 𝓝 fBar, |f'.ofLp i - fBar.ofLp i| < 1 / 8 :=
    fun i ↦ (isOpen_lt
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).sub continuous_const).abs
      continuous_const).mem_nhds (by norm_num)
  refine ((hlt 0).and ((hlt 1).and (hlt 2))).mono fun f' h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩

private lemma abs_fst_le_norm2 (a b : ℝ) : |a| ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  have hsq : |a| ^ 2 ≤ ‖WithLp.toLp 2 (a, b)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : ‖(WithLp.toLp 2 (a, b)).fst‖ = |a| := Real.norm_eq_abs a
    rw [hfst, sq_abs]
    linarith [sq_nonneg ‖(WithLp.toLp 2 (a, b)).snd‖]
  nlinarith [abs_nonneg a, norm_nonneg (WithLp.toLp 2 (a, b))]

private lemma c4_linCons_non_row1_lt {P : LinDistFlowOpf case4baNetwork}
    (hR : P.R = case4baNetwork.canonicalR) (hX : P.X = case4baNetwork.canonicalX)
    (hv0 : P.v0 = 1) (hvMin : P.vMin = fun _ ↦ 9 / 10)
    (hvMax0 : 11 / 10 ≤ P.vMax 0) (hvMax2 : 11 / 10 ≤ P.vMax 2)
    (hpsMin : P.psMin = -10) (hpsMax : P.psMax = 10)
    (hqsMin : P.qsMin = -10) (hqsMax : P.qsMax = 10)
    {pg qg : GenVec case4baNetwork} {ℓ : LoadDemand case4baNetwork}
    (hp0 : -1 ≤ pg.ofLp c4g₀ ∧ pg.ofLp c4g₀ ≤ 9 / 2)
    (hq0 : -1 ≤ qg.ofLp c4g₀ ∧ qg.ofLp c4g₀ ≤ 1)
    (hp1 : |ℓ.ofLp (.inl c4l₁)| ≤ 1 / 8) (hp2 : |ℓ.ofLp (.inl c4l₂)| ≤ 1 / 8)
    (hq1 : |ℓ.ofLp (.inr c4l₁)| ≤ 1 / 8) (hq2 : |ℓ.ofLp (.inr c4l₂)| ≤ 1 / 8)
    {r : LinConsIdx 3} (hr : r ≠ .inl 1) :
    (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r < (P.linG *ᵥ ℓ.ofLp + P.linH) r := by
  have hp1b := abs_le.mp hp1; have hp2b := abs_le.mp hp2
  have hq1b := abs_le.mp hq1; have hq2b := abs_le.mp hq2
  have hg0 : c4g₀.1 = 0 := rfl; have hl1 : c4l₁.1 = 1 := rfl; have hl2 : c4l₂.1 = 2 := rfl
  rcases r with k | k | f4
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, e_sum_gen,
      e_sum_load, P.linMp_inl, P.linMq_inl, P.linG_inl_inl, P.linG_inl_inr, P.linH_inl,
      hR, hX, hv0]
    rw [hg0, hl1, hl2]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp only [case4baNetwork_canonicalR_apply, case4baNetwork_canonicalX_apply]; linarith
    · exact absurd rfl hr
    · simp only [case4baNetwork_canonicalR_apply, case4baNetwork_canonicalX_apply]; linarith
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, e_sum_gen,
      e_sum_load, P.linMp_inr_inl, P.linMq_inr_inl, P.linG_inr_inl_inl, P.linG_inr_inl_inr,
      P.linH_inr_inl, hR, hX, hv0, hvMin]
    rw [hg0, hl1, hl2]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp only [case4baNetwork_canonicalR_apply, case4baNetwork_canonicalX_apply] <;> linarith
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, e_sum_gen,
      e_sum_load]
    rcases (by fin_cases f4 <;> simp : f4 = 0 ∨ f4 = 1 ∨ f4 = 2 ∨ f4 = 3) with
      rfl | rfl | rfl | rfl
    · simp only [P.linMp_inr_inr_zero, P.linMq_inr_inr_zero, P.linG_inr_inr_zero_inl,
        P.linG_inr_inr_zero_inr, P.linH_inr_inr_zero, hpsMax]; linarith
    · simp only [P.linMp_inr_inr_one, P.linMq_inr_inr_one, P.linG_inr_inr_one_inl,
        P.linG_inr_inr_one_inr, P.linH_inr_inr_one, hpsMin]; linarith
    · simp only [P.linMp_inr_inr_two, P.linMq_inr_inr_two, P.linG_inr_inr_two_inl,
        P.linG_inr_inr_two_inr, P.linH_inr_inr_two, hqsMax]; linarith
    · simp only [P.linMp_inr_inr_three, P.linMq_inr_inr_three, P.linG_inr_inr_three_inl,
        P.linG_inr_inr_three_inr, P.linH_inr_inr_three, hqsMin]; linarith

private lemma c4_linCons_row1_eval {P : LinDistFlowOpf case4baNetwork}
    (hR : P.R = case4baNetwork.canonicalR) (hX : P.X = case4baNetwork.canonicalX)
    (hv0 : P.v0 = 1) (pg qg : GenVec case4baNetwork) (ℓ : LoadDemand case4baNetwork) :
    ((P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inl 1) ≤ (P.linG *ᵥ ℓ.ofLp + P.linH) (.inl 1) ↔
      (3 / 500) * pg.ofLp c4g₀ + (3 / 250) * qg.ofLp c4g₀ +
        (3 / 500) * ℓ.ofLp (.inl c4l₁) + (3 / 250) * ℓ.ofLp (.inr c4l₁) ≤ P.vMax 1 - 1) ∧
    ((P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) (.inl 1) < (P.linG *ᵥ ℓ.ofLp + P.linH) (.inl 1) ↔
      (3 / 500) * pg.ofLp c4g₀ + (3 / 250) * qg.ofLp c4g₀ +
        (3 / 500) * ℓ.ofLp (.inl c4l₁) + (3 / 250) * ℓ.ofLp (.inr c4l₁) < P.vMax 1 - 1) := by
  have hg0 : c4g₀.1 = 0 := rfl; have hl1 : c4l₁.1 = 1 := rfl; have hl2 : c4l₂.1 = 2 := rfl
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, e_sum_gen,
    e_sum_load, P.linMp_inl, P.linMq_inl, P.linG_inl_inl, P.linG_inl_inr, P.linH_inl,
    hR, hX, hv0, hg0, hl1, hl2, case4baNetwork_canonicalR_apply, case4baNetwork_canonicalX_apply]
  constructor <;> exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma c4_branchFlows_zero_lt (fBar : BranchLimit 3) (hf0 : 0 < fBar.ofLp 0)
    (hf1 : 0 < fBar.ofLp 1) (hf2 : 0 < fBar.ofLp 2) :
    ∀ i : Fin 3, ‖case4baNetwork.branchFlowVec i 0 0 0‖ < fBar.ofLp i := by
  have hev := c4_branchFlows_eval (0 : GenVec case4baNetwork) 0 0
  intro i
  fin_cases i
  · change ‖case4baNetwork.branchFlowVec 0 0 0 0‖ < fBar.ofLp 0
    rw [hev.1]; simp [hf0]
  · change ‖case4baNetwork.branchFlowVec 1 0 0 0‖ < fBar.ofLp 1
    rw [hev.2.1]; simp [loadRealDemand_apply, loadImagDemand_apply, hf1]
  · change ‖case4baNetwork.branchFlowVec 2 0 0 0‖ < fBar.ofLp 2
    rw [hev.2.2]; simp [loadRealDemand_apply, loadImagDemand_apply, hf2]

private lemma c4_branchFlows_uncongested_lt {pg qg : GenVec case4baNetwork}
    {ℓ : LoadDemand case4baNetwork} {fBar : BranchLimit 3}
    (hpg : |pg.ofLp c4g₀| ≤ 5) (hqg : |qg.ofLp c4g₀| ≤ 1)
    (hp1 : |ℓ.ofLp (.inl c4l₁)| ≤ 1 / 8) (hp2 : |ℓ.ofLp (.inl c4l₂)| ≤ 1 / 8)
    (hq1 : |ℓ.ofLp (.inr c4l₁)| ≤ 1 / 8) (hq2 : |ℓ.ofLp (.inr c4l₂)| ≤ 1 / 8)
    (hf0 : 9 ≤ fBar.ofLp 0) (hf1 : 9 ≤ fBar.ofLp 1) (hf2 : 9 ≤ fBar.ofLp 2) :
    ∀ i : Fin 3, ‖case4baNetwork.branchFlowVec i pg qg ℓ‖ < fBar.ofLp i := by
  have hev := c4_branchFlows_eval pg qg ℓ
  have h0 : |pg.ofLp c4g₀| + |qg.ofLp c4g₀| ≤ 6 := by linarith
  have hp1b := abs_le.mp hp1; have hq1b := abs_le.mp hq1; have hpgb := abs_le.mp hpg
  have hqgb := abs_le.mp hqg
  have h1a : |-pg.ofLp c4g₀ - ℓ.ofLp (.inl c4l₁)| ≤ 5 + 1 / 8 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h1b : |-qg.ofLp c4g₀ - ℓ.ofLp (.inr c4l₁)| ≤ 1 + 1 / 8 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  intro i
  fin_cases i
  · change ‖case4baNetwork.branchFlowVec 0 pg qg ℓ‖ < fBar.ofLp 0
    rw [hev.1]; exact (norm_pair_le_add _ _).trans_lt (by rw [abs_neg, abs_neg]; linarith)
  · change ‖case4baNetwork.branchFlowVec 1 pg qg ℓ‖ < fBar.ofLp 1
    rw [hev.2.1]
    simp only [loadRealDemand_apply, loadImagDemand_apply]
    exact (norm_pair_le_add _ _).trans_lt (by linarith)
  · change ‖case4baNetwork.branchFlowVec 2 pg qg ℓ‖ < fBar.ofLp 2
    rw [hev.2.2]
    simp only [loadRealDemand_apply, loadImagDemand_apply]
    exact (norm_pair_le_add _ _).trans_lt (by rw [abs_neg, abs_neg]; linarith)

private lemma c4_bindingBranches_empty_of_lt {pg qg : GenVec case4baNetwork}
    {ℓ : LoadDemand case4baNetwork} {fBar : BranchLimit 3}
    (hlt : ∀ i : Fin 3, ‖case4baNetwork.branchFlowVec i pg qg ℓ‖ < fBar.ofLp i) :
    case4baNetwork.bindingBranches pg qg ℓ fBar = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [case4baNetwork.mem_bindingBranches_iff] at hi
  exact (hlt i).ne hi

private lemma c4_branchFlow_unit_norms {pg qg : GenVec case4baNetwork}
    (hp : pg.ofLp c4g₀ = 1) (hq : qg = 0) :
    ‖case4baNetwork.branchFlowVec 0 pg qg 0‖ = 1 ∧
      ‖case4baNetwork.branchFlowVec 1 pg qg 0‖ = 1 ∧
      ‖case4baNetwork.branchFlowVec 2 pg qg 0‖ = 0 := by
  subst hq
  have hev := c4_branchFlows_eval pg 0 0
  refine ⟨?_, ?_, ?_⟩
  · rw [hev.1]; simp [hp, WithLp.norm_toLp_fst]
  · rw [hev.2.1]; simp [hp, loadRealDemand_apply, loadImagDemand_apply, WithLp.norm_toLp_fst]
  · rw [hev.2.2]; simp [loadRealDemand_apply, loadImagDemand_apply]

/-- Radial LDF-OPF on `case4baNetwork` constructed from canonical branch impedances, with tight
voltage ceiling `vMax(1) = 1 + 3/250`, cost `c̃_g = -1`, `p_g ∈ [-1, 5]`, and `q_g ∈ [-1, 2]`. -/
noncomputable def errataVoltageOpf : LinDistFlowOpf case4baNetwork :=
  LinDistFlowOpf.ofBranchImpedances case4baNetwork
    1 (fun _ ↦ 9 / 10) (fun k ↦ if k = 1 then 1 + 3 / 250 else 11 / 10)
    (fun _ ↦ 1) 2 (fun _ ↦ -1) (fun _ ↦ 5) (fun _ ↦ -1) (fun _ ↦ 2)
    (-10) 10 (-10) 10

private lemma evOpf_R : errataVoltageOpf.R = case4baNetwork.canonicalR := rfl
private lemma evOpf_X : errataVoltageOpf.X = case4baNetwork.canonicalX := rfl
private lemma evOpf_v0 : errataVoltageOpf.v0 = 1 := rfl
private lemma evOpf_vMin : errataVoltageOpf.vMin = fun _ ↦ 9 / 10 := rfl
private lemma evOpf_vMax :
    errataVoltageOpf.vMax = fun k ↦ if k = 1 then 1 + 3 / 250 else 11 / 10 := rfl
private lemma evOpf_cGen : errataVoltageOpf.cGen = fun _ ↦ 1 := rfl
private lemma evOpf_cSlack : errataVoltageOpf.cSlack = 2 := rfl
private lemma evOpf_pgMin : errataVoltageOpf.pgMin = fun _ ↦ -1 := rfl
private lemma evOpf_pgMax : errataVoltageOpf.pgMax = fun _ ↦ 5 := rfl
private lemma evOpf_qgMin : errataVoltageOpf.qgMin = fun _ ↦ -1 := rfl
private lemma evOpf_qgMax : errataVoltageOpf.qgMax = fun _ ↦ 2 := rfl
private lemma evOpf_psMin : errataVoltageOpf.psMin = -10 := rfl
private lemma evOpf_psMax : errataVoltageOpf.psMax = 10 := rfl
private lemma evOpf_qsMin : errataVoltageOpf.qsMin = -10 := rfl
private lemma evOpf_qsMax : errataVoltageOpf.qsMax = 10 := rfl

private lemma c4_neg_reducedObj_eq {P : LinDistFlowOpf case4baNetwork}
    (hcG : P.cGen = fun _ ↦ 1) (hcS : P.cSlack = 2) (pg : GenVec case4baNetwork) :
    P.reducedObj pg = -pg.ofLp c4g₀ := by
  rw [P.reducedObj_def, PiLp.inner_apply, e_sum_gen]
  simp only [P.tildeCg_apply, hcG, hcS, RCLike.inner_apply, conj_trivial]; ring

private lemma c4_slater_zero_of_linCons {P : LinDistFlowOpf case4baNetwork}
    (hlin : ∀ r : LinConsIdx 3,
      (P.linMp *ᵥ (0 : GenVec case4baNetwork).ofLp +
          P.linMq *ᵥ (0 : GenVec case4baNetwork).ofLp) r <
        (P.linG *ᵥ (0 : LoadDemand case4baNetwork).ofLp + P.linH) r)
    (hbox : P.pgMin c4g₀ < 0 ∧ 0 < P.pgMax c4g₀ ∧ P.qgMin c4g₀ < 0 ∧ 0 < P.qgMax c4g₀)
    {fBar : BranchLimit 3} (hf0 : 0 < fBar.ofLp 0) (hf1 : 0 < fBar.ofLp 1)
    (hf2 : 0 < fBar.ofLp 2) :
    P.ReducedSlater 0 fBar := by
  rw [P.reducedSlater_def]
  exact ⟨0, 0, hlin, fun g ↦ by simpa [e_genBus_eq g] using hbox,
    c4_branchFlows_zero_lt fBar hf0 hf1 hf2⟩

private lemma evOpf_linCons_le {pg qg : GenVec case4baNetwork} {ℓ : LoadDemand case4baNetwork}
    (hp0 : -1 ≤ pg.ofLp c4g₀ ∧ pg.ofLp c4g₀ ≤ 9 / 2)
    (hq0 : -1 ≤ qg.ofLp c4g₀ ∧ qg.ofLp c4g₀ ≤ 1)
    (hp1 : |ℓ.ofLp (.inl c4l₁)| ≤ 1 / 8) (hp2 : |ℓ.ofLp (.inl c4l₂)| ≤ 1 / 8)
    (hq1 : |ℓ.ofLp (.inr c4l₁)| ≤ 1 / 8) (hq2 : |ℓ.ofLp (.inr c4l₂)| ≤ 1 / 8)
    (hv1 : (3 / 500) * pg.ofLp c4g₀ + (3 / 250) * qg.ofLp c4g₀ +
      (3 / 500) * ℓ.ofLp (.inl c4l₁) + (3 / 250) * ℓ.ofLp (.inr c4l₁) ≤ 3 / 250) :
    ∀ r : LinConsIdx 3,
      (errataVoltageOpf.linMp *ᵥ pg.ofLp + errataVoltageOpf.linMq *ᵥ qg.ofLp) r ≤
        (errataVoltageOpf.linG *ᵥ ℓ.ofLp + errataVoltageOpf.linH) r := by
  intro r
  by_cases hr : r = .inl 1
  · subst hr; exact ((c4_linCons_row1_eval evOpf_R evOpf_X evOpf_v0 pg qg ℓ).1).mpr
      (by simpa [evOpf_vMax] using hv1)
  · exact (c4_linCons_non_row1_lt evOpf_R evOpf_X evOpf_v0 evOpf_vMin
      (by simp [evOpf_vMax]) (by simp [evOpf_vMax]) evOpf_psMin evOpf_psMax
      evOpf_qsMin evOpf_qsMax hp0 hq0 hp1 hp2 hq1 hq2 hr).le

private lemma evOpf_slater_zero (fBar : BranchLimit 3) (hf0 : 0 < fBar.ofLp 0)
    (hf1 : 0 < fBar.ofLp 1) (hf2 : 0 < fBar.ofLp 2) :
    errataVoltageOpf.ReducedSlater 0 fBar :=
  c4_slater_zero_of_linCons (fun r ↦ by
    by_cases hr : r = .inl 1
    · subst hr; exact ((c4_linCons_row1_eval evOpf_R evOpf_X evOpf_v0 0 0 0).2).mpr
        (by simp [evOpf_vMax])
    · exact c4_linCons_non_row1_lt evOpf_R evOpf_X evOpf_v0 evOpf_vMin
        (by simp [evOpf_vMax]) (by simp [evOpf_vMax]) evOpf_psMin evOpf_psMax
        evOpf_qsMin evOpf_qsMax (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr)
    (by norm_num [evOpf_pgMin, evOpf_pgMax, evOpf_qgMin, evOpf_qgMax]) hf0 hf1 hf2

private lemma evOpf_optVal_branch1 (ℓ : LoadDemand case4baNetwork) (fBar : BranchLimit 3)
    (hf0 : 9 ≤ fBar.ofLp 0) (hf1 : 7 / 8 ≤ fBar.ofLp 1) (hf1' : fBar.ofLp 1 ≤ 9 / 8)
    (hf2 : 9 ≤ fBar.ofLp 2) (hℓp₁ : |ℓ.ofLp (.inl c4l₁)| ≤ 1 / 8)
    (hℓp₂ : |ℓ.ofLp (.inl c4l₂)| ≤ 1 / 8) (hℓq₁ : |ℓ.ofLp (.inr c4l₁)| ≤ 1 / 8)
    (hℓq₂ : |ℓ.ofLp (.inr c4l₂)| ≤ 1 / 8) :
    errataVoltageOpf.reducedOptVal ℓ fBar =
      ((-(fBar.ofLp 1 - ℓ.ofLp (.inl c4l₁)) : ℝ) : EReal) := by
  let pg : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ fBar.ofLp 1 - ℓ.ofLp (.inl c4l₁)
  let qg : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ -ℓ.ofLp (.inr c4l₁)
  have hp1 := abs_le.mp hℓp₁; have hp2 := abs_le.mp hℓp₂
  have hq1 := abs_le.mp hℓq₁; have hq2 := abs_le.mp hℓq₂
  have hfeas : errataVoltageOpf.ReducedFeasible ℓ fBar pg qg := by
    rw [errataVoltageOpf.reducedFeasible_iff]
    refine ⟨evOpf_linCons_le (by simp [pg]; constructor <;> linarith)
        (by simp [qg]; constructor <;> linarith) hℓp₁ hℓp₂ hℓq₁ hℓq₂
        (by simp [pg, qg]; linarith), fun _ ↦ ?_, fun i ↦ ?_⟩
    · simp only [evOpf_pgMin, evOpf_pgMax, evOpf_qgMin, evOpf_qgMax, pg, qg]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hev := c4_branchFlows_eval pg qg ℓ
      fin_cases i
      · change ‖case4baNetwork.branchFlowVec 0 pg qg ℓ‖ ≤ fBar.ofLp 0
        rw [hev.1]; refine (norm_pair_le_add _ _).trans ?_; simp only [pg, qg, abs_neg]
        have h1 : |fBar.ofLp 1 - ℓ.ofLp (.inl c4l₁)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      · change ‖case4baNetwork.branchFlowVec 1 pg qg ℓ‖ ≤ fBar.ofLp 1
        rw [hev.2.1]
        have hfst : -pg.ofLp c4g₀ - loadRealDemand ℓ c4l₁ = -fBar.ofLp 1 := by
          simp [pg, loadRealDemand_apply]
        have hsnd : -qg.ofLp c4g₀ - loadImagDemand ℓ c4l₁ = 0 := by
          simp [qg, loadImagDemand_apply]
        rw [hfst, hsnd, WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by linarith)]
      · change ‖case4baNetwork.branchFlowVec 2 pg qg ℓ‖ ≤ fBar.ofLp 2
        rw [hev.2.2]; refine (norm_pair_le_add _ _).trans ?_
        simp only [loadRealDemand_apply, loadImagDemand_apply, abs_neg]; linarith
  refine le_antisymm ?_ ?_
  · rw [errataVoltageOpf.reducedOptVal_def]
    refine le_trans (sInf_le ⟨(pg, qg), hfeas, rfl⟩) ?_
    dsimp only; rw [c4_neg_reducedObj_eq evOpf_cGen evOpf_cSlack]
  · rw [errataVoltageOpf.reducedOptVal_def]; refine le_sInf ?_
    rintro _ ⟨⟨pg', qg'⟩, hfeas', rfl⟩
    rw [EReal.coe_le_coe_iff, c4_neg_reducedObj_eq evOpf_cGen evOpf_cSlack]
    have hcon := (errataVoltageOpf.reducedFeasible_iff.mp hfeas').2.2 1
    rw [(c4_branchFlows_eval pg' qg' ℓ).2.1, loadRealDemand_apply] at hcon
    linarith [(abs_le.mp ((abs_fst_le_norm2 _ _).trans hcon)).1]

private lemma evOpf_optVal_uncongested (ℓ : LoadDemand case4baNetwork) (fBar : BranchLimit 3)
    (hf0 : 9 ≤ fBar.ofLp 0) (hf1 : 9 ≤ fBar.ofLp 1) (hf2 : 9 ≤ fBar.ofLp 2)
    (hℓp₁ : |ℓ.ofLp (.inl c4l₁)| ≤ 1 / 8) (hℓp₂ : |ℓ.ofLp (.inl c4l₂)| ≤ 1 / 8)
    (hℓq₁ : |ℓ.ofLp (.inr c4l₁)| ≤ 1 / 8) (hℓq₂ : |ℓ.ofLp (.inr c4l₂)| ≤ 1 / 8) :
    errataVoltageOpf.reducedOptVal ℓ fBar =
      ((-4 + ℓ.ofLp (.inl c4l₁) + 2 * ℓ.ofLp (.inr c4l₁) : ℝ) : EReal) := by
  let pg : GenVec case4baNetwork :=
    WithLp.toLp 2 fun _ ↦ 4 - ℓ.ofLp (.inl c4l₁) - 2 * ℓ.ofLp (.inr c4l₁)
  let qg : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ -1
  have hp1 := abs_le.mp hℓp₁; have hq1 := abs_le.mp hℓq₁
  have hfeas : errataVoltageOpf.ReducedFeasible ℓ fBar pg qg := by
    rw [errataVoltageOpf.reducedFeasible_iff]
    refine ⟨evOpf_linCons_le (by simp [pg]; constructor <;> linarith)
        (by simp [qg]) hℓp₁ hℓp₂ hℓq₁ hℓq₂ (by simp [pg, qg]; linarith),
        fun _ ↦ by simp only [evOpf_pgMin, evOpf_pgMax, evOpf_qgMin, evOpf_qgMax, pg, qg]
                   exact ⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun i ↦ (c4_branchFlows_uncongested_lt
          (abs_le.mpr ⟨by simp [pg]; linarith, by simp [pg]; linarith⟩)
          (by simp [qg]) hℓp₁ hℓp₂ hℓq₁ hℓq₂ hf0 hf1 hf2 i).le⟩
  refine le_antisymm ?_ ?_
  · rw [errataVoltageOpf.reducedOptVal_def]
    refine le_trans (sInf_le ⟨(pg, qg), hfeas, rfl⟩) ?_
    dsimp only; rw [EReal.coe_le_coe_iff, c4_neg_reducedObj_eq evOpf_cGen evOpf_cSlack,
      WithLp.ofLp_toLp]; linarith
  · rw [errataVoltageOpf.reducedOptVal_def]; refine le_sInf ?_
    rintro _ ⟨⟨pg', qg'⟩, hfeas', rfl⟩
    rw [EReal.coe_le_coe_iff, c4_neg_reducedObj_eq evOpf_cGen evOpf_cSlack]
    have hlin := (errataVoltageOpf.reducedFeasible_iff.mp hfeas').1 (.inl 1)
    have hqg : -1 ≤ qg'.ofLp c4g₀ :=
      evOpf_qgMin ▸ (errataVoltageOpf.reducedFeasible_iff.mp hfeas').2.1 c4g₀ |>.2.2.1
    have hv1 := ((c4_linCons_row1_eval evOpf_R evOpf_X evOpf_v0 pg' qg' ℓ).1).mp hlin
    simp only [evOpf_vMax, ite_true] at hv1; linarith

private def evFBar1 : BranchLimit 3 :=
  WithLp.toLp 2 fun i ↦ match i with | 0 => 10 | 1 => 1 | 2 => 10
private def evFBar2 : BranchLimit 3 := WithLp.toLp 2 fun _ ↦ 10
private def evPg1 : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ 1
private def evQg1 : GenVec case4baNetwork := 0
private def evGamma1 : DualMultipliers case4baNetwork := {
  lam := 0, alphaLb := 0, alphaUb := 0, betaLb := 0, betaUb := 0
  theta := fun i ↦ if i = 1 then 1 else 0, phi := 0, mu := fun i ↦ if i = 1 then 1 else 0
}
private def evPg2 : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ 4
private def evQg2 : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ -1
private noncomputable def evGamma2 : DualMultipliers case4baNetwork := {
  lam := fun r ↦ if r = .inl 1 then 500 / 3 else 0, alphaLb := 0, alphaUb := 0
  betaLb := fun _ ↦ 2, betaUb := 0, theta := 0, phi := 0, mu := 0
}

private lemma evLam2_sum (f : LinConsIdx 3 → ℝ) :
    (∑ r : LinConsIdx 3, f r * (if r = (.inl 1 : LinConsIdx 3) then (500 / 3 : ℝ) else 0)) =
      (500 / 3) * f (.inl 1) := by
  rw [Finset.sum_eq_single (.inl 1 : LinConsIdx 3)]
  · simp [mul_comm]
  · intro r _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma evOpf_kkt1 :
    errataVoltageOpf.ReducedSlater 0 evFBar1 ∧
      errataVoltageOpf.IsAssumption1Kkt 0 evFBar1 evPg1 evQg1 evGamma1 := by
  have hf₁ : evFBar1.ofLp 0 = 10 ∧ evFBar1.ofLp 1 = 1 ∧ evFBar1.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hS₁ := evOpf_slater_zero evFBar1 (by rw [hf₁.1]; norm_num) (by rw [hf₁.2.1]; norm_num)
    (by rw [hf₁.2.2]; norm_num)
  have hfn₁ := c4_branchFlow_unit_norms (pg := evPg1) (qg := evQg1) rfl rfl
  have hfeas₁ : errataVoltageOpf.ReducedFeasible 0 evFBar1 evPg1 evQg1 := by
    rw [errataVoltageOpf.reducedFeasible_iff]
    refine ⟨evOpf_linCons_le (by norm_num [evPg1]) (by norm_num [evQg1])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [evPg1, evQg1]),
        fun _ ↦ by norm_num [evPg1, evQg1, evOpf_pgMin, evOpf_pgMax, evOpf_qgMin, evOpf_qgMax],
        fun i ↦ ?_⟩
    fin_cases i
    · change ‖case4baNetwork.branchFlowVec 0 evPg1 evQg1 0‖ ≤ evFBar1.ofLp 0
      rw [hfn₁.1, hf₁.1]; norm_num
    · change ‖case4baNetwork.branchFlowVec 1 evPg1 evQg1 0‖ ≤ evFBar1.ofLp 1
      rw [hfn₁.2.1, hf₁.2.1]
    · change ‖case4baNetwork.branchFlowVec 2 evPg1 evQg1 0‖ ≤ evFBar1.ofLp 2
      rw [hfn₁.2.2, hf₁.2.2]; norm_num
  have hopt₁ : errataVoltageOpf.IsReducedOptimal 0 evFBar1 evPg1 evQg1 := by
    rw [errataVoltageOpf.isReducedOptimal_iff]
    refine ⟨hfeas₁, fun pg' qg' hfeas' ↦ ?_⟩
    rw [c4_neg_reducedObj_eq evOpf_cGen evOpf_cSlack, c4_neg_reducedObj_eq evOpf_cGen evOpf_cSlack]
    have hcon := (errataVoltageOpf.reducedFeasible_iff.mp hfeas').2.2 1
    rw [(c4_branchFlows_eval pg' qg' 0).2.1] at hcon
    simp only [loadRealDemand_apply, PiLp.zero_apply, sub_zero] at hcon
    have habs : |-pg'.ofLp c4g₀| ≤ 1 := by
      simpa [hf₁.2.1] using (abs_fst_le_norm2 _ _).trans hcon
    have hpg1 : evPg1.ofLp c4g₀ = 1 := rfl
    linarith [(abs_le.mp habs).1]
  have hdualFeas₁ : errataVoltageOpf.DualFeasible evGamma1 := by
    rw [errataVoltageOpf.dualFeasible_iff]
    refine ⟨?_, ?_, fun i ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩,
      fun i ↦ ?_⟩
    · ext g; rw [e_genBus_eq g]
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, errataVoltageOpf.tildeCg_apply,
        evOpf_cGen, evOpf_cSlack, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      dsimp only [evGamma1]
      rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide), case4baNetwork_rVec_one]; norm_num
    · ext g; simp [evGamma1]
    · fin_cases i <;> simp [evGamma1, WithLp.norm_toLp_fst]
    · fin_cases i <;> simp [evGamma1]
  have hdualOpt₁ : errataVoltageOpf.IsDualOptimal 0 evFBar1 evGamma1 := by
    rw [errataVoltageOpf.isDualOptimal_iff]
    refine ⟨hdualFeas₁, fun Γ' hΓ' ↦ ?_⟩
    have hle := errataVoltageOpf.dualObj_le_reducedObj hfeas₁ hΓ'
    have hro : errataVoltageOpf.reducedObj evPg1 = -1 := by
      rw [c4_neg_reducedObj_eq evOpf_cGen evOpf_cSlack]; rfl
    have hdo : errataVoltageOpf.dualObj 0 evFBar1 evGamma1 = -1 := by
      rw [errataVoltageOpf.dualObj_def]; simp [evGamma1, hf₁.2.1]
    linarith
  refine ⟨hS₁, ?_⟩; rw [errataVoltageOpf.isAssumption1Kkt_iff]
  exact ⟨hopt₁, hdualOpt₁, by simp [evGamma1], by simp [evGamma1], by simp [evGamma1],
    by simp [evGamma1], by simp [evGamma1]⟩

private lemma evOpf_kkt2 :
    errataVoltageOpf.ReducedSlater 0 evFBar2 ∧
      errataVoltageOpf.IsAssumption1Kkt 0 evFBar2 evPg2 evQg2 evGamma2 ∧
      ∀ i : Fin 3, ‖case4baNetwork.branchFlowVec i evPg2 evQg2 0‖ < evFBar2.ofLp i := by
  have hf₂ : evFBar2.ofLp 0 = 10 ∧ evFBar2.ofLp 1 = 10 ∧ evFBar2.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hS₂ := evOpf_slater_zero evFBar2 (by rw [hf₂.1]; norm_num) (by rw [hf₂.2.1]; norm_num)
    (by rw [hf₂.2.2]; norm_num)
  have hflt₂ : ∀ i : Fin 3, ‖case4baNetwork.branchFlowVec i evPg2 evQg2 0‖ < evFBar2.ofLp i :=
    c4_branchFlows_uncongested_lt (by norm_num [evPg2]) (by norm_num [evQg2])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hf₂.1]; norm_num) (by rw [hf₂.2.1]; norm_num) (by rw [hf₂.2.2]; norm_num)
  have hfeas₂ : errataVoltageOpf.ReducedFeasible 0 evFBar2 evPg2 evQg2 := by
    rw [errataVoltageOpf.reducedFeasible_iff]
    refine ⟨evOpf_linCons_le (by norm_num [evPg2]) (by norm_num [evQg2])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [evPg2, evQg2]),
        fun _ ↦ by norm_num [evPg2, evQg2, evOpf_pgMin, evOpf_pgMax, evOpf_qgMin, evOpf_qgMax],
        fun i ↦ (hflt₂ i).le⟩
  have hopt₂ : errataVoltageOpf.IsReducedOptimal 0 evFBar2 evPg2 evQg2 := by
    rw [errataVoltageOpf.isReducedOptimal_iff]
    refine ⟨hfeas₂, fun pg' qg' hfeas' ↦ ?_⟩
    have hval := evOpf_optVal_uncongested 0 evFBar2 (by rw [hf₂.1]; norm_num)
      (by rw [hf₂.2.1]; norm_num) (by rw [hf₂.2.2]; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hle : ((-4 : ℝ) : EReal) ≤ (errataVoltageOpf.reducedObj pg' : EReal) := by
      have h1 : errataVoltageOpf.reducedOptVal 0 evFBar2 ≤
          (errataVoltageOpf.reducedObj pg' : EReal) := by
        rw [errataVoltageOpf.reducedOptVal_def]; exact sInf_le ⟨(pg', qg'), hfeas', rfl⟩
      simpa [hval] using h1
    have h4 : -4 ≤ errataVoltageOpf.reducedObj pg' := EReal.coe_le_coe_iff.mp hle
    have hro : errataVoltageOpf.reducedObj evPg2 = -4 := by
      rw [c4_neg_reducedObj_eq evOpf_cGen evOpf_cSlack]; rfl
    linarith
  have hdualFeas₂ : errataVoltageOpf.DualFeasible evGamma2 := by
    rw [errataVoltageOpf.dualFeasible_iff]
    refine ⟨?_, ?_, fun _ ↦ by simp [evGamma2], fun r ↦ ?_,
      fun _ ↦ ⟨le_rfl, le_rfl, by norm_num [evGamma2], le_rfl⟩, fun _ ↦ le_rfl⟩
    · ext g; rw [e_genBus_eq g]
      have hg0 : c4g₀.1 = 0 := rfl
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, errataVoltageOpf.tildeCg_apply,
        evOpf_cGen, evOpf_cSlack, Matrix.mulVec, dotProduct, Matrix.transpose_apply, evGamma2]
      rw [Finset.sum_eq_zero (fun _ _ ↦ zero_smul ℝ _),
        evLam2_sum (fun r ↦ errataVoltageOpf.linMp r c4g₀),
        errataVoltageOpf.linMp_inl, evOpf_R, hg0, case4baNetwork_canonicalR_apply]; norm_num
    · ext g; rw [e_genBus_eq g]
      have hg0 : c4g₀.1 = 0 := rfl
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, evGamma2]
      rw [Finset.sum_eq_zero (fun _ _ ↦ zero_smul ℝ _),
        evLam2_sum (fun r ↦ errataVoltageOpf.linMq r c4g₀),
        errataVoltageOpf.linMq_inl, evOpf_X, hg0, case4baNetwork_canonicalX_apply]; norm_num
    · simp only [evGamma2]; split_ifs <;> norm_num
  have hdualOpt₂ : errataVoltageOpf.IsDualOptimal 0 evFBar2 evGamma2 := by
    rw [errataVoltageOpf.isDualOptimal_iff]
    refine ⟨hdualFeas₂, fun Γ' hΓ' ↦ ?_⟩
    have hle := errataVoltageOpf.dualObj_le_reducedObj hfeas₂ hΓ'
    have hro : errataVoltageOpf.reducedObj evPg2 = -4 := by
      rw [c4_neg_reducedObj_eq evOpf_cGen evOpf_cSlack]; rfl
    have hdo : errataVoltageOpf.dualObj 0 evFBar2 evGamma2 = -4 := by
      rw [errataVoltageOpf.dualObj_def]
      simp only [evGamma2, dotProduct, e_sum_gen, evOpf_qgMin, WithLp.ofLp_zero]
      rw [evLam2_sum (fun r ↦ (errataVoltageOpf.linG *ᵥ 0 + errataVoltageOpf.linH) r),
        Matrix.mulVec_zero, zero_add, errataVoltageOpf.linH_inl, evOpf_v0, evOpf_vMax]; norm_num
    linarith
  refine ⟨hS₂, ?_, hflt₂⟩
  rw [errataVoltageOpf.isAssumption1Kkt_iff]
  refine ⟨hopt₂, hdualOpt₂, ?_, by simp [evGamma2], by simp [evGamma2], ?_, by simp [evGamma2]⟩
  · simp only [dotProduct]
    rw [Finset.sum_eq_single (.inl 1 : LinConsIdx 3)]
    · simp only [evGamma2, ite_true, mul_eq_zero, or_iff_right (by norm_num : (500 / 3 : ℝ) ≠ 0),
        Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, e_sum_gen, PiLp.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, errataVoltageOpf.linMp_inl,
        errataVoltageOpf.linMq_inl, errataVoltageOpf.linH_inl, evOpf_R, evOpf_X, evOpf_v0,
        evOpf_vMax]
      have hg0 : c4g₀.1 = 0 := rfl
      rw [hg0, case4baNetwork_canonicalR_apply, case4baNetwork_canonicalX_apply]
      norm_num [evPg2, evQg2]
    · intro r _ hne; simp [evGamma2, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [dotProduct, evGamma2, evOpf_qgMin, evQg2]

private lemma evOpf_diff :
    DifferentiableAt ℝ (fun f' ↦ (errataVoltageOpf.reducedOptVal 0 f').toReal) evFBar1 ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (errataVoltageOpf.reducedOptVal ℓ' evFBar1).toReal) 0 ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (errataVoltageOpf.reducedOptVal ℓ' evFBar2).toReal) 0 := by
  have hf₁ : evFBar1.ofLp 0 = 10 ∧ evFBar1.ofLp 1 = 1 ∧ evFBar1.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hf₂ : evFBar2.ofLp 0 = 10 ∧ evFBar2.ofLp 1 = 10 ∧ evFBar2.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have hev : (fun f' : BranchLimit 3 ↦ (errataVoltageOpf.reducedOptVal 0 f').toReal) =ᶠ[𝓝 evFBar1]
        fun f' ↦ -(EuclideanSpace.proj 1 f') := by
      refine (nhds_small_branchLimit evFBar1).mono fun f' hf' ↦ ?_
      dsimp only
      have h0b := abs_le.mp hf'.1; have h1b := abs_le.mp hf'.2.1; have h2b := abs_le.mp hf'.2.2
      rw [hf₁.1] at h0b; rw [hf₁.2.1] at h1b; rw [hf₁.2.2] at h2b
      have hval := evOpf_optVal_branch1 0 f' (by linarith) (by linarith) (by linarith) (by linarith)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hval, EReal.toReal_coe]; simp [EuclideanSpace.proj]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiableAt.neg.congr_of_eventuallyEq
      hev
  · have hev : (fun ℓ' : LoadDemand case4baNetwork ↦
          (errataVoltageOpf.reducedOptVal ℓ' evFBar1).toReal) =ᶠ[𝓝 0]
        fun ℓ' ↦ -1 + EuclideanSpace.proj
          (𝕜 := ℝ) (ι := LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) (.inl c4l₁) ℓ' := by
      refine nhds_small_zero_load.mono fun ℓ' hℓ' ↦ ?_
      dsimp only
      have hval := evOpf_optVal_branch1 ℓ' evFBar1 (by rw [hf₁.1]; norm_num)
        (by rw [hf₁.2.1]; norm_num) (by rw [hf₁.2.1]; norm_num) (by rw [hf₁.2.2]; norm_num)
        hℓ'.1 hℓ'.2.1 hℓ'.2.2.1 hℓ'.2.2.2
      rw [hval, EReal.toReal_coe, hf₁.2.1]; simp only [EuclideanSpace.proj, PiLp.proj_apply]; ring
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := LoadBus case4baNetwork ⊕ LoadBus case4baNetwork)
      (.inl c4l₁)).differentiableAt.const_add (-1 : ℝ)).congr_of_eventuallyEq hev
  · have hev : (fun ℓ' : LoadDemand case4baNetwork ↦
          (errataVoltageOpf.reducedOptVal ℓ' evFBar2).toReal) =ᶠ[𝓝 0]
        fun ℓ' ↦ -4 +
          EuclideanSpace.proj (𝕜 := ℝ) (ι := LoadBus case4baNetwork ⊕ LoadBus case4baNetwork)
            (.inl c4l₁) ℓ' +
          2 * EuclideanSpace.proj (𝕜 := ℝ) (ι := LoadBus case4baNetwork ⊕ LoadBus case4baNetwork)
            (.inr c4l₁) ℓ' := by
      refine nhds_small_zero_load.mono fun ℓ' hℓ' ↦ ?_
      dsimp only
      have hval := evOpf_optVal_uncongested ℓ' evFBar2 (by rw [hf₂.1]; norm_num)
        (by rw [hf₂.2.1]; norm_num) (by rw [hf₂.2.2]; norm_num) hℓ'.1 hℓ'.2.1 hℓ'.2.2.1 hℓ'.2.2.2
      rw [hval, EReal.toReal_coe]; simp [EuclideanSpace.proj]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := LoadBus case4baNetwork ⊕ LoadBus case4baNetwork)
      (.inl c4l₁)).differentiableAt.const_add (-4 : ℝ)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := LoadBus case4baNetwork ⊕ LoadBus case4baNetwork)
        (.inr c4l₁)).differentiableAt.const_mul 2)).congr_of_eventuallyEq hev

/-- Counterexample on `errataVoltageOpf` showing that omitting the dual equality hypothesis
`P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam` falsifies the congestion tariff bound: all other
hypotheses hold (`I₁ = {1}`, `K = √2 > 0`, `I₂ = ∅`, `0 < ∑ |C^{flow}|`), yet the reactive
load marginal price jumps by `2 > √2`. -/
theorem erratum_thm1_missing_lam_eq_counterexample :
    ∃ (ℓ : LoadDemand case4baNetwork) (fBar₁ fBar₂ : BranchLimit 3)
      (pg₁ qg₁ pg₂ qg₂ : GenVec case4baNetwork) (Γ₁ Γ₂ : DualMultipliers case4baNetwork),
      errataVoltageOpf.ReducedSlater ℓ fBar₁ ∧
      errataVoltageOpf.ReducedSlater ℓ fBar₂ ∧
      errataVoltageOpf.IsAssumption1Kkt ℓ fBar₁ pg₁ qg₁ Γ₁ ∧
      errataVoltageOpf.IsAssumption1Kkt ℓ fBar₂ pg₂ qg₂ Γ₂ ∧
      DifferentiableAt ℝ (fun f' ↦ (errataVoltageOpf.reducedOptVal ℓ f').toReal) fBar₁ ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (errataVoltageOpf.reducedOptVal ℓ' fBar₁).toReal) ℓ ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (errataVoltageOpf.reducedOptVal ℓ' fBar₂).toReal) ℓ ∧
      (case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁).Nonempty ∧
      0 < congestionBoundConst case4baNetwork
        (case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁) ∧
      case4baNetwork.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅ ∧
      0 < ∑ j ∈ case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁,
        |(errataVoltageOpf.flowMarginalCost ℓ fBar₁).ofLp j| ∧
      congestionBoundConst case4baNetwork (case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁) *
          ∑ j ∈ case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁,
            |(errataVoltageOpf.flowMarginalCost ℓ fBar₁).ofLp j| <
        |(errataVoltageOpf.loadMarginalCost ℓ fBar₁).ofLp
            (.inr ⟨1, by rw [case4baNetwork_isGen]; rfl⟩) -
          (errataVoltageOpf.loadMarginalCost ℓ fBar₂).ofLp
            (.inr ⟨1, by rw [case4baNetwork_isGen]; rfl⟩)| := by
  obtain ⟨hS₁, hKkt₁⟩ := evOpf_kkt1
  obtain ⟨hS₂, hKkt₂, hflt₂⟩ := evOpf_kkt2
  obtain ⟨hdifff₁, hdiffℓ₁, hdiffℓ₂⟩ := evOpf_diff
  have hf₁ : evFBar1.ofLp 0 = 10 ∧ evFBar1.ofLp 1 = 1 ∧ evFBar1.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hfn₁ := c4_branchFlow_unit_norms (pg := evPg1) (qg := evQg1) rfl rfl
  have hI₁ : case4baNetwork.bindingBranches evPg1 evQg1 0 evFBar1 = {1} := by
    ext i; rw [case4baNetwork.mem_bindingBranches_iff, Finset.mem_singleton]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [hfn₁.1, hf₁.1]; norm_num
    · rw [hfn₁.2.1, hf₁.2.1]; simp
    · rw [hfn₁.2.2, hf₁.2.2]; norm_num
  have hI₂ := c4_bindingBranches_empty_of_lt hflt₂
  have hKval : congestionBoundConst case4baNetwork
      (case4baNetwork.bindingBranches evPg1 evQg1 0 evFBar1) = Real.sqrt 2 := by
    rw [hI₁, congestionBoundConst_def, dite_eq_left (Finset.singleton_nonempty 1),
      Finset.sup'_singleton]
    have hnorms := case4baNetwork_norms_branch_one
    have hprod_sq : ‖WithLp.toLp 2 (case4baNetwork.sVec 1, case4baNetwork.tVec 1)‖ ^ 2 = 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖case4baNetwork.sVec 1‖ ^ 2 + ‖case4baNetwork.tVec 1‖ ^ 2 = 2
      rw [← case4baNetwork.norm_sVec_eq_norm_tVec 1, hnorms.2.1]; norm_num
    have hprod : ‖WithLp.toLp 2 (case4baNetwork.sVec 1, case4baNetwork.tVec 1)‖ = Real.sqrt 2 := by
      rw [← hprod_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorms.2.2, Nat.cast_one, Real.sqrt_one, one_mul, hprod]
  have hflowSum : ∑ j ∈ case4baNetwork.bindingBranches evPg1 evQg1 0 evFBar1,
      |(errataVoltageOpf.flowMarginalCost 0 evFBar1).ofLp j| = 1 := by
    rw [hI₁, Finset.sum_singleton, hKkt₁.flowMarginalCost_apply_eq_of_reducedSlater hS₁ hdifff₁ 1]
    simp [evGamma1]
  have hjmp : |(errataVoltageOpf.loadMarginalCost 0 evFBar1).ofLp (.inr c4l₁) -
      (errataVoltageOpf.loadMarginalCost 0 evFBar2).ofLp (.inr c4l₁)| = 2 := by
    rw [hKkt₁.loadMarginalCost_eq_congestedLoadCost_of_reducedSlater hS₁ hdiffℓ₁,
      hKkt₂.loadMarginalCost_eq_of_bindingBranches_empty hI₂
        hS₂.eventually_reducedOptVal_ne_top_loadDemand hdiffℓ₂,
      errataVoltageOpf.congestedLoadCost_apply, hI₁, Finset.sum_singleton]
    have hG : (errataVoltageOpf.linGᵀ *ᵥ evGamma2.lam) (.inr c4l₁) = -2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; dsimp only [evGamma2]
      rw [evLam2_sum (fun r ↦ errataVoltageOpf.linG r (.inr c4l₁)), errataVoltageOpf.linG_inl_inr,
        evOpf_X]
      have hl1 : c4l₁.1 = 1 := rfl
      rw [hl1, case4baNetwork_canonicalX_apply]; norm_num
    simp [evGamma1, case4baNetwork_sVec_one, hG]
  have hlt_sqrt : Real.sqrt 2 * 1 < 2 := by
    rw [mul_one, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨0, evFBar1, evFBar2, evPg1, evQg1, evPg2, evQg2, evGamma1, evGamma2, hS₁, hS₂, hKkt₁,
    hKkt₂, hdifff₁, hdiffℓ₁, hdiffℓ₂, by rw [hI₁]; exact Finset.singleton_nonempty 1,
    by rw [hKval]; positivity, hI₂, by rw [hflowSum]; norm_num, ?_⟩
  change congestionBoundConst case4baNetwork _ * _ <
    |(errataVoltageOpf.loadMarginalCost 0 evFBar1).ofLp (.inr c4l₁) -
      (errataVoltageOpf.loadMarginalCost 0 evFBar2).ofLp (.inr c4l₁)|
  rw [hKval, hflowSum, hjmp]; exact hlt_sqrt

/-- Canonical branch-impedance LDF-OPF on `case4baNetwork` with `v₀ = 1`, `v ∈ [0.9, 1.1]`,
`c_g = 1`, `c_s = 2` (`c̃_g = -1`), `p_g ∈ [-1, 2]`, and `q_g ∈ [-1, 1]`, yielding congested
binding branch `{0}` with zero congestion bound constant `K_{f̄₁} = 0`. -/
noncomputable def case4baKZeroOpf : LinDistFlowOpf case4baNetwork :=
  LinDistFlowOpf.ofBranchImpedances case4baNetwork
    1 (fun _ ↦ 9 / 10) (fun _ ↦ 11 / 10) (fun _ ↦ 1) 2
    (fun _ ↦ -1) (fun _ ↦ 2) (fun _ ↦ -1) (fun _ ↦ 1) (-10) 10 (-10) 10

private lemma kzOpf_R : case4baKZeroOpf.R = case4baNetwork.canonicalR := rfl
private lemma kzOpf_X : case4baKZeroOpf.X = case4baNetwork.canonicalX := rfl
private lemma kzOpf_v0 : case4baKZeroOpf.v0 = 1 := rfl
private lemma kzOpf_vMin : case4baKZeroOpf.vMin = fun _ ↦ 9 / 10 := rfl
private lemma kzOpf_vMax : case4baKZeroOpf.vMax = fun _ ↦ 11 / 10 := rfl
private lemma kzOpf_cGen : case4baKZeroOpf.cGen = fun _ ↦ 1 := rfl
private lemma kzOpf_cSlack : case4baKZeroOpf.cSlack = 2 := rfl
private lemma kzOpf_pgMin : case4baKZeroOpf.pgMin = fun _ ↦ -1 := rfl
private lemma kzOpf_pgMax : case4baKZeroOpf.pgMax = fun _ ↦ 2 := rfl
private lemma kzOpf_qgMin : case4baKZeroOpf.qgMin = fun _ ↦ -1 := rfl
private lemma kzOpf_qgMax : case4baKZeroOpf.qgMax = fun _ ↦ 1 := rfl
private lemma kzOpf_psMin : case4baKZeroOpf.psMin = -10 := rfl
private lemma kzOpf_psMax : case4baKZeroOpf.psMax = 10 := rfl
private lemma kzOpf_qsMin : case4baKZeroOpf.qsMin = -10 := rfl
private lemma kzOpf_qsMax : case4baKZeroOpf.qsMax = 10 := rfl

private lemma kzOpf_linCons_strict {pg qg : GenVec case4baNetwork} {ℓ : LoadDemand case4baNetwork}
    (hp0 : -1 ≤ pg.ofLp c4g₀ ∧ pg.ofLp c4g₀ ≤ 2) (hq0 : -1 ≤ qg.ofLp c4g₀ ∧ qg.ofLp c4g₀ ≤ 1)
    (hp1 : |ℓ.ofLp (.inl c4l₁)| ≤ 1 / 8) (hp2 : |ℓ.ofLp (.inl c4l₂)| ≤ 1 / 8)
    (hq1 : |ℓ.ofLp (.inr c4l₁)| ≤ 1 / 8) (hq2 : |ℓ.ofLp (.inr c4l₂)| ≤ 1 / 8) :
    ∀ r : LinConsIdx 3,
      (case4baKZeroOpf.linMp *ᵥ pg.ofLp + case4baKZeroOpf.linMq *ᵥ qg.ofLp) r <
        (case4baKZeroOpf.linG *ᵥ ℓ.ofLp + case4baKZeroOpf.linH) r := by
  intro r
  by_cases hr : r = .inl 1
  · subst hr; have hp1b := abs_le.mp hp1; have hq1b := abs_le.mp hq1
    refine ((c4_linCons_row1_eval kzOpf_R kzOpf_X kzOpf_v0 pg qg ℓ).2).mpr ?_
    rw [kzOpf_vMax]; linarith
  · exact c4_linCons_non_row1_lt kzOpf_R kzOpf_X kzOpf_v0 kzOpf_vMin
      (by simp [kzOpf_vMax]) (by simp [kzOpf_vMax]) kzOpf_psMin kzOpf_psMax
      kzOpf_qsMin kzOpf_qsMax ⟨hp0.1, by linarith⟩ hq0 hp1 hp2 hq1 hq2 hr

private lemma kzOpf_optVal_branch0 (ℓ : LoadDemand case4baNetwork) (fBar : BranchLimit 3)
    (hf0 : 7 / 8 ≤ fBar.ofLp 0) (hf0' : fBar.ofLp 0 ≤ 9 / 8) (hf1 : 9 ≤ fBar.ofLp 1)
    (hf2 : 9 ≤ fBar.ofLp 2) (hℓp₁ : |ℓ.ofLp (.inl c4l₁)| ≤ 1 / 8)
    (hℓp₂ : |ℓ.ofLp (.inl c4l₂)| ≤ 1 / 8) (hℓq₁ : |ℓ.ofLp (.inr c4l₁)| ≤ 1 / 8)
    (hℓq₂ : |ℓ.ofLp (.inr c4l₂)| ≤ 1 / 8) :
    case4baKZeroOpf.reducedOptVal ℓ fBar = ((-fBar.ofLp 0 : ℝ) : EReal) := by
  let pg : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ fBar.ofLp 0
  let qg : GenVec case4baNetwork := 0
  have hp1 := abs_le.mp hℓp₁; have hp2 := abs_le.mp hℓp₂
  have hq1 := abs_le.mp hℓq₁; have hq2 := abs_le.mp hℓq₂
  have hfeas : case4baKZeroOpf.ReducedFeasible ℓ fBar pg qg := by
    rw [case4baKZeroOpf.reducedFeasible_iff]
    refine ⟨fun r ↦ (kzOpf_linCons_strict (by simp [pg]; constructor <;> linarith)
        (by simp [qg]) hℓp₁ hℓp₂ hℓq₁ hℓq₂ r).le,
        fun _ ↦ by simp only [pg, qg, kzOpf_pgMin, kzOpf_pgMax, kzOpf_qgMin, kzOpf_qgMax,
                      PiLp.zero_apply]; exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩,
        fun i ↦ ?_⟩
    have hev := c4_branchFlows_eval pg qg ℓ
    fin_cases i
    · change ‖case4baNetwork.branchFlowVec 0 pg qg ℓ‖ ≤ fBar.ofLp 0
      rw [hev.1]; simp [pg, qg, WithLp.norm_toLp_fst, abs_of_nonneg (by linarith : 0 ≤ fBar.ofLp 0)]
    · change ‖case4baNetwork.branchFlowVec 1 pg qg ℓ‖ ≤ fBar.ofLp 1
      rw [hev.2.1]; refine (norm_pair_le_add _ _).trans ?_
      have h1 : |-fBar.ofLp 0 - loadRealDemand ℓ c4l₁| ≤ 2 := by
        simp only [loadRealDemand_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [pg, qg, PiLp.zero_apply, neg_zero, zero_sub, loadImagDemand_apply, abs_neg]
      linarith
    · change ‖case4baNetwork.branchFlowVec 2 pg qg ℓ‖ ≤ fBar.ofLp 2
      rw [hev.2.2]; refine (norm_pair_le_add _ _).trans ?_
      simp only [loadRealDemand_apply, loadImagDemand_apply, abs_neg]; linarith
  refine le_antisymm ?_ ?_
  · rw [case4baKZeroOpf.reducedOptVal_def]
    refine le_trans (sInf_le ⟨(pg, qg), hfeas, rfl⟩) ?_
    dsimp only; rw [c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack]
  · rw [case4baKZeroOpf.reducedOptVal_def]; refine le_sInf ?_
    rintro _ ⟨⟨pg', qg'⟩, hfeas', rfl⟩
    rw [EReal.coe_le_coe_iff, c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack]
    have hcon := (case4baKZeroOpf.reducedFeasible_iff.mp hfeas').2.2 0
    rw [(c4_branchFlows_eval pg' qg' ℓ).1] at hcon
    linarith [(abs_le.mp ((abs_fst_le_norm2 _ _).trans hcon)).1]

private lemma kzOpf_optVal_uncongested (ℓ : LoadDemand case4baNetwork) (fBar : BranchLimit 3)
    (hf0 : 9 ≤ fBar.ofLp 0) (hf1 : 9 ≤ fBar.ofLp 1) (hf2 : 9 ≤ fBar.ofLp 2)
    (hℓp₁ : |ℓ.ofLp (.inl c4l₁)| ≤ 1 / 8) (hℓp₂ : |ℓ.ofLp (.inl c4l₂)| ≤ 1 / 8)
    (hℓq₁ : |ℓ.ofLp (.inr c4l₁)| ≤ 1 / 8) (hℓq₂ : |ℓ.ofLp (.inr c4l₂)| ≤ 1 / 8) :
    case4baKZeroOpf.reducedOptVal ℓ fBar = ((-2 : ℝ) : EReal) := by
  let pg : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ 2
  let qg : GenVec case4baNetwork := 0
  have hfeas : case4baKZeroOpf.ReducedFeasible ℓ fBar pg qg := by
    rw [case4baKZeroOpf.reducedFeasible_iff]
    refine ⟨fun r ↦ (kzOpf_linCons_strict (by simp [pg]; norm_num) (by simp [qg])
        hℓp₁ hℓp₂ hℓq₁ hℓq₂ r).le,
        fun _ ↦ by simp [pg, qg, kzOpf_pgMin, kzOpf_pgMax, kzOpf_qgMin, kzOpf_qgMax]; norm_num,
        fun i ↦ (c4_branchFlows_uncongested_lt (by simp [pg]; norm_num) (by simp [qg])
          hℓp₁ hℓp₂ hℓq₁ hℓq₂ hf0 hf1 hf2 i).le⟩
  refine le_antisymm ?_ ?_
  · rw [case4baKZeroOpf.reducedOptVal_def]
    refine le_trans (sInf_le ⟨(pg, qg), hfeas, rfl⟩) ?_
    dsimp only; rw [c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack]
  · rw [case4baKZeroOpf.reducedOptVal_def]; refine le_sInf ?_
    rintro _ ⟨⟨pg', qg'⟩, hfeas', rfl⟩
    rw [EReal.coe_le_coe_iff, c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack]
    have hbox := (case4baKZeroOpf.reducedFeasible_iff.mp hfeas').2.1 c4g₀
    rw [kzOpf_pgMax] at hbox; linarith

private def kzFBar1 : BranchLimit 3 :=
  WithLp.toLp 2 fun i ↦ match i with | 0 => 1 | 1 => 10 | 2 => 10
private def kzFBar2 : BranchLimit 3 := WithLp.toLp 2 fun _ ↦ 10
private def kzPg1 : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ 1
private def kzQg1 : GenVec case4baNetwork := 0
private noncomputable def kzGamma1 : DualMultipliers case4baNetwork := {
  lam := 0, alphaLb := 0, alphaUb := 0, betaLb := 0, betaUb := 0
  theta := fun i ↦ if i = 0 then 1 else 0, phi := 0, mu := fun i ↦ if i = 0 then 1 else 0
}
private def kzPg2 : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ 2
private def kzQg2 : GenVec case4baNetwork := 0
private noncomputable def kzGamma2 : DualMultipliers case4baNetwork := {
  lam := 0, alphaLb := 0, alphaUb := fun _ ↦ 1, betaLb := 0, betaUb := 0
  theta := 0, phi := 0, mu := 0
}

private lemma kzOpf_slater_zero (fBar : BranchLimit 3)
    (h0 : 0 < fBar.ofLp 0) (h1 : 0 < fBar.ofLp 1) (h2 : 0 < fBar.ofLp 2) :
    case4baKZeroOpf.ReducedSlater 0 fBar :=
  c4_slater_zero_of_linCons
    (kzOpf_linCons_strict (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by simp [kzOpf_pgMin, kzOpf_pgMax, kzOpf_qgMin, kzOpf_qgMax]) h0 h1 h2

private lemma kzOpf_kkt1 :
    case4baKZeroOpf.ReducedSlater 0 kzFBar1 ∧
      case4baKZeroOpf.IsAssumption1Kkt 0 kzFBar1 kzPg1 kzQg1 kzGamma1 := by
  have hf₁ : kzFBar1.ofLp 0 = 1 ∧ kzFBar1.ofLp 1 = 10 ∧ kzFBar1.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hS₁ := kzOpf_slater_zero kzFBar1 (by rw [hf₁.1]; norm_num) (by rw [hf₁.2.1]; norm_num)
    (by rw [hf₁.2.2]; norm_num)
  have hfn₁ := c4_branchFlow_unit_norms (pg := kzPg1) (qg := kzQg1) rfl rfl
  have hfeas₁ : case4baKZeroOpf.ReducedFeasible 0 kzFBar1 kzPg1 kzQg1 := by
    rw [case4baKZeroOpf.reducedFeasible_iff]
    refine ⟨fun r ↦ (kzOpf_linCons_strict (by norm_num [kzPg1]) (by norm_num [kzQg1])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) r).le,
        fun _ ↦ by norm_num [kzPg1, kzQg1, kzOpf_pgMin, kzOpf_pgMax, kzOpf_qgMin, kzOpf_qgMax],
        fun i ↦ ?_⟩
    fin_cases i
    · change ‖case4baNetwork.branchFlowVec 0 kzPg1 kzQg1 0‖ ≤ kzFBar1.ofLp 0
      rw [hfn₁.1, hf₁.1]
    · change ‖case4baNetwork.branchFlowVec 1 kzPg1 kzQg1 0‖ ≤ kzFBar1.ofLp 1
      rw [hfn₁.2.1, hf₁.2.1]; norm_num
    · change ‖case4baNetwork.branchFlowVec 2 kzPg1 kzQg1 0‖ ≤ kzFBar1.ofLp 2
      rw [hfn₁.2.2, hf₁.2.2]; norm_num
  have hopt₁ : case4baKZeroOpf.IsReducedOptimal 0 kzFBar1 kzPg1 kzQg1 := by
    rw [case4baKZeroOpf.isReducedOptimal_iff]
    refine ⟨hfeas₁, fun pg' qg' hfeas' ↦ ?_⟩
    rw [c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack, c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack]
    have hcon := (case4baKZeroOpf.reducedFeasible_iff.mp hfeas').2.2 0
    rw [(c4_branchFlows_eval pg' qg' 0).1] at hcon
    have habs : |-pg'.ofLp c4g₀| ≤ 1 := by
      simpa [hf₁.1] using (abs_fst_le_norm2 _ _).trans hcon
    have hpg1 : kzPg1.ofLp c4g₀ = 1 := rfl
    linarith [(abs_le.mp habs).1]
  have hr0_val : (case4baNetwork.rVec 0).ofLp c4g₀ = -1 := by
    have hc0 : c4g₀.1 = 0 := rfl
    rw [case4baNetwork.rVec_apply, case4baNetwork_flowMatrix_apply, hc0]; rfl
  have hdualFeas₁ : case4baKZeroOpf.DualFeasible kzGamma1 := by
    rw [case4baKZeroOpf.dualFeasible_iff]
    refine ⟨?_, ?_, fun i ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩,
      fun i ↦ ?_⟩
    · ext g; rw [e_genBus_eq g]
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, case4baKZeroOpf.tildeCg_apply,
        kzOpf_cGen, kzOpf_cSlack, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      dsimp only [kzGamma1]
      rw [ite_eq_left_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide), hr0_val]; norm_num
    · ext g; simp [kzGamma1]
    · fin_cases i <;> simp [kzGamma1, WithLp.norm_toLp_fst]
    · fin_cases i <;> simp [kzGamma1]
  have hdualOpt₁ : case4baKZeroOpf.IsDualOptimal 0 kzFBar1 kzGamma1 := by
    rw [case4baKZeroOpf.isDualOptimal_iff]
    refine ⟨hdualFeas₁, fun Γ' hΓ' ↦ ?_⟩
    have hle := case4baKZeroOpf.dualObj_le_reducedObj hfeas₁ hΓ'
    have hro : case4baKZeroOpf.reducedObj kzPg1 = -1 := by
      rw [c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack]; rfl
    have hdo : case4baKZeroOpf.dualObj 0 kzFBar1 kzGamma1 = -1 := by
      rw [case4baKZeroOpf.dualObj_def]; simp [kzGamma1, hf₁.1]
    linarith
  refine ⟨hS₁, ?_⟩; rw [case4baKZeroOpf.isAssumption1Kkt_iff]
  exact ⟨hopt₁, hdualOpt₁, by simp [kzGamma1], by simp [kzGamma1], by simp [kzGamma1],
    by simp [kzGamma1], by simp [kzGamma1]⟩

private lemma kzOpf_kkt2 :
    case4baKZeroOpf.ReducedSlater 0 kzFBar2 ∧
      case4baKZeroOpf.IsAssumption1Kkt 0 kzFBar2 kzPg2 kzQg2 kzGamma2 ∧
      ∀ i : Fin 3, ‖case4baNetwork.branchFlowVec i kzPg2 kzQg2 0‖ < kzFBar2.ofLp i := by
  have hf₂ : kzFBar2.ofLp 0 = 10 ∧ kzFBar2.ofLp 1 = 10 ∧ kzFBar2.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hS₂ := kzOpf_slater_zero kzFBar2 (by rw [hf₂.1]; norm_num) (by rw [hf₂.2.1]; norm_num)
    (by rw [hf₂.2.2]; norm_num)
  have hflt₂ : ∀ i : Fin 3, ‖case4baNetwork.branchFlowVec i kzPg2 kzQg2 0‖ < kzFBar2.ofLp i :=
    c4_branchFlows_uncongested_lt (by norm_num [kzPg2]) (by norm_num [kzQg2])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hf₂.1]; norm_num) (by rw [hf₂.2.1]; norm_num) (by rw [hf₂.2.2]; norm_num)
  have hfeas₂ : case4baKZeroOpf.ReducedFeasible 0 kzFBar2 kzPg2 kzQg2 := by
    rw [case4baKZeroOpf.reducedFeasible_iff]
    refine ⟨fun r ↦ (kzOpf_linCons_strict (by norm_num [kzPg2]) (by norm_num [kzQg2])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) r).le,
        fun _ ↦ by norm_num [kzPg2, kzQg2, kzOpf_pgMin, kzOpf_pgMax, kzOpf_qgMin, kzOpf_qgMax],
        fun i ↦ (hflt₂ i).le⟩
  have hopt₂ : case4baKZeroOpf.IsReducedOptimal 0 kzFBar2 kzPg2 kzQg2 := by
    rw [case4baKZeroOpf.isReducedOptimal_iff]
    refine ⟨hfeas₂, fun pg' qg' hfeas' ↦ ?_⟩
    rw [c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack, c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack]
    have hbox := (case4baKZeroOpf.reducedFeasible_iff.mp hfeas').2.1 c4g₀
    rw [kzOpf_pgMax] at hbox; have hpg2 : kzPg2.ofLp c4g₀ = 2 := rfl; linarith
  have hdualFeas₂ : case4baKZeroOpf.DualFeasible kzGamma2 := by
    rw [case4baKZeroOpf.dualFeasible_iff]
    refine ⟨?_, by simp [kzGamma2], fun _ ↦ by simp [kzGamma2], fun _ ↦ le_rfl,
      fun _ ↦ ⟨le_rfl, zero_le_one, le_rfl, le_rfl⟩, fun _ ↦ le_rfl⟩
    ext g; simp [kzGamma2, kzOpf_cGen, kzOpf_cSlack]; norm_num
  have hdualOpt₂ : case4baKZeroOpf.IsDualOptimal 0 kzFBar2 kzGamma2 := by
    rw [case4baKZeroOpf.isDualOptimal_iff]
    refine ⟨hdualFeas₂, fun Γ' hΓ' ↦ ?_⟩
    have hle := case4baKZeroOpf.dualObj_le_reducedObj hfeas₂ hΓ'
    have hro : case4baKZeroOpf.reducedObj kzPg2 = -2 := by
      rw [c4_neg_reducedObj_eq kzOpf_cGen kzOpf_cSlack]; rfl
    have hdo : case4baKZeroOpf.dualObj 0 kzFBar2 kzGamma2 = -2 := by
      rw [case4baKZeroOpf.dualObj_def]
      simp only [kzGamma2, dotProduct, e_sum_gen, kzOpf_pgMax]; norm_num
    linarith
  refine ⟨hS₂, ?_, hflt₂⟩
  rw [case4baKZeroOpf.isAssumption1Kkt_iff]
  refine ⟨hopt₂, hdualOpt₂, by simp [kzGamma2], by simp [kzGamma2], ?_, by simp [kzGamma2],
    by simp [kzGamma2]⟩
  simp only [dotProduct, e_sum_gen, kzGamma2, kzOpf_pgMax, kzPg2]; norm_num

/-- Counterexample showing that `0 < congestionBoundConst` can fail even when all congestion-bound
hypotheses hold (`ReducedSlater`, `IsAssumption1Kkt`, `P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam`,
differentiability, nonempty congested binding set `{0}`, and nonzero flow marginal cost): on
`case4baKZeroOpf`, `congestionBoundConst case4baNetwork {0} = 0`. -/
theorem erratum_thm1_K_strict_pos_counterexample :
    ∃ (ℓ : LoadDemand case4baNetwork) (fBar₁ fBar₂ : BranchLimit 3)
      (pg₁ qg₁ pg₂ qg₂ : GenVec case4baNetwork) (Γ₁ Γ₂ : DualMultipliers case4baNetwork),
      case4baKZeroOpf.ReducedSlater ℓ fBar₁ ∧
      case4baKZeroOpf.ReducedSlater ℓ fBar₂ ∧
      case4baKZeroOpf.IsAssumption1Kkt ℓ fBar₁ pg₁ qg₁ Γ₁ ∧
      case4baKZeroOpf.IsAssumption1Kkt ℓ fBar₂ pg₂ qg₂ Γ₂ ∧
      case4baKZeroOpf.linGᵀ *ᵥ Γ₁.lam = case4baKZeroOpf.linGᵀ *ᵥ Γ₂.lam ∧
      DifferentiableAt ℝ (fun f' ↦ (case4baKZeroOpf.reducedOptVal ℓ f').toReal) fBar₁ ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (case4baKZeroOpf.reducedOptVal ℓ' fBar₁).toReal) ℓ ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (case4baKZeroOpf.reducedOptVal ℓ' fBar₂).toReal) ℓ ∧
      (case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁).Nonempty ∧
      case4baNetwork.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅ ∧
      0 < ∑ j ∈ case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁,
        |(case4baKZeroOpf.flowMarginalCost ℓ fBar₁).ofLp j| ∧
      congestionBoundConst case4baNetwork
        (case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁) = 0 := by
  obtain ⟨hS₁, hKkt₁⟩ := kzOpf_kkt1
  obtain ⟨hS₂, hKkt₂, hflt₂⟩ := kzOpf_kkt2
  have hf₁ : kzFBar1.ofLp 0 = 1 ∧ kzFBar1.ofLp 1 = 10 ∧ kzFBar1.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hf₂ : kzFBar2.ofLp 0 = 10 ∧ kzFBar2.ofLp 1 = 10 ∧ kzFBar2.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hfn₁ := c4_branchFlow_unit_norms (pg := kzPg1) (qg := kzQg1) rfl rfl
  have hdifff₁ :
      DifferentiableAt ℝ (fun f' ↦ (case4baKZeroOpf.reducedOptVal 0 f').toReal) kzFBar1 := by
    have hev :
        (fun f' : BranchLimit 3 ↦ (case4baKZeroOpf.reducedOptVal 0 f').toReal) =ᶠ[𝓝 kzFBar1]
          fun f' ↦ -(EuclideanSpace.proj 0 f') := by
      refine (nhds_small_branchLimit kzFBar1).mono fun f' hf' ↦ ?_
      dsimp only
      have h0b := abs_le.mp hf'.1; have h1b := abs_le.mp hf'.2.1; have h2b := abs_le.mp hf'.2.2
      rw [hf₁.1] at h0b; rw [hf₁.2.1] at h1b; rw [hf₁.2.2] at h2b
      have hval := kzOpf_optVal_branch0 0 f' (by linarith) (by linarith) (by linarith) (by linarith)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hval, EReal.toReal_coe]; simp [EuclideanSpace.proj]
    exact (EuclideanSpace.proj
      (𝕜 := ℝ) (ι := Fin 3) 0).differentiableAt.neg.congr_of_eventuallyEq hev
  have hdiffℓ₁ :
      DifferentiableAt ℝ (fun ℓ' ↦ (case4baKZeroOpf.reducedOptVal ℓ' kzFBar1).toReal) 0 :=
    (differentiableAt_const (-1 : ℝ)).congr_of_eventuallyEq <|
      nhds_small_zero_load.mono fun ℓ' hℓ' ↦ by
        dsimp only
        have hval := kzOpf_optVal_branch0 ℓ' kzFBar1 (by rw [hf₁.1]; norm_num)
          (by rw [hf₁.1]; norm_num) (by rw [hf₁.2.1]; norm_num) (by rw [hf₁.2.2]; norm_num)
          hℓ'.1 hℓ'.2.1 hℓ'.2.2.1 hℓ'.2.2.2
        rw [hval, EReal.toReal_coe, hf₁.1]
  have hdiffℓ₂ :
      DifferentiableAt ℝ (fun ℓ' ↦ (case4baKZeroOpf.reducedOptVal ℓ' kzFBar2).toReal) 0 :=
    (differentiableAt_const (-2 : ℝ)).congr_of_eventuallyEq <|
      nhds_small_zero_load.mono fun ℓ' hℓ' ↦ by
        dsimp only
        have hval := kzOpf_optVal_uncongested ℓ' kzFBar2 (by rw [hf₂.1]; norm_num)
          (by rw [hf₂.2.1]; norm_num) (by rw [hf₂.2.2]; norm_num)
          hℓ'.1 hℓ'.2.1 hℓ'.2.2.1 hℓ'.2.2.2
        rw [hval, EReal.toReal_coe]
  have hI₁ : case4baNetwork.bindingBranches kzPg1 kzQg1 0 kzFBar1 = {0} := by
    ext i; rw [case4baNetwork.mem_bindingBranches_iff, Finset.mem_singleton]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [hfn₁.1, hf₁.1]; simp
    · rw [hfn₁.2.1, hf₁.2.1]; norm_num
    · rw [hfn₁.2.2, hf₁.2.2]; norm_num
  have hI₂ := c4_bindingBranches_empty_of_lt hflt₂
  have hK0 : congestionBoundConst case4baNetwork
      (case4baNetwork.bindingBranches kzPg1 kzQg1 0 kzFBar1) = 0 := by
    rw [hI₁, congestionBoundConst_eq_sqrt_two_mul_sup' case4baNetwork (Finset.singleton_nonempty 0),
      Finset.sup'_singleton]
    have hdown0 : case4baNetwork.downstreamSet (0 : Fin 3).succ = {1} := by
      ext v; rw [case4baNetwork.mem_downstreamSet_iff, show case4baNetwork.digraph = case4baDigraph
        by rw [case4baNetwork_def]]
      change ReflTransGen case4baDigraph.Adj 1 v ↔ v ∈ ({1} : Finset (Fin 4))
      refine ⟨fun h ↦ ?_, fun hv ↦ (Finset.mem_singleton.mp hv) ▸ ReflTransGen.refl⟩
      rcases h.cases_head with rfl | ⟨u, h1u, _⟩
      · exact Finset.mem_singleton_self 1
      · rw [case4baDigraph_adj] at h1u
        rcases h1u with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
    have hinter : case4baNetwork.downstreamSet (0 : Fin 3).succ ∩ case4baNetwork.loadBusFinset =
        ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_inter, hdown0, Finset.mem_singleton,
        case4baNetwork.mem_loadBusFinset_iff] at hv
      rcases hv with ⟨rfl, ⟨l, hl⟩⟩
      rcases e_loadBus_cases l with rfl | rfl <;> exact absurd (congrArg Fin.val hl) (by decide)
    rw [hinter, Finset.card_empty, Nat.cast_zero, mul_zero]
  have hflowSum : 0 < ∑ j ∈ case4baNetwork.bindingBranches kzPg1 kzQg1 0 kzFBar1,
      |(case4baKZeroOpf.flowMarginalCost 0 kzFBar1).ofLp j| := by
    rw [hI₁, Finset.sum_singleton, hKkt₁.flowMarginalCost_apply_eq_of_reducedSlater hS₁ hdifff₁ 0]
    simp [kzGamma1]
  exact ⟨0, kzFBar1, kzFBar2, kzPg1, kzQg1, kzPg2, kzQg2, kzGamma1, kzGamma2, hS₁, hS₂, hKkt₁,
    hKkt₂, by simp [kzGamma1, kzGamma2], hdifff₁, hdiffℓ₁, hdiffℓ₂,
    by rw [hI₁]; exact Finset.singleton_nonempty 0, hI₂, hflowSum, hK0⟩


end Papers.arxiv_2305_00400
