module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionysis Kalogerias, Spyridon Pougkakiotis,
   "Strong Duality Relations in Nonconvex Risk-Constrained Learning", arXiv:2312.01110 (v1),
   https://arxiv.org/abs/2312.01110. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01110.FunctionalStrongDuality
public import Papers.arxiv_2312_01110.RiskConstrainedLearningSetup

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Strong Duality for Risk-Constrained Learning (Theorem 3)

This module formalizes Section III (`\label{thm: final result}`, `article.tex:375–382`) of
Dionysis Kalogerias and Spyridon Pougkakiotis, *"Strong Duality Relations in Nonconvex
Risk-Constrained Learning"* (`arXiv:2312.01110v1`, `article.tex`):

1. **Slater's condition and weak duality (`SlaterRCL`, `dualFunRCL_le_primalOptValRCL`,
   `dualOptValRCL_le_primalOptValRCL`)**: strict feasibility and weak duality for `(RCL)` and
   `(RCL0)`.
2. **Embedding `(RCL0)` into `(RCP)` (`toRCP`, `toRCP_assumption1`)**: realization of `(RCL0)`
   as an instance of `(RCP)` on $\mathcal{D}_{\boldsymbol{X}_0}$ (`article.tex:380–382`).
3. **Theorem 3 (`thm_final_result_of_convex_closure`, `OuterRiskEnvelopesL1Compact`,
   `thm_final_result_repaired`, `thm_final_result_of_singleton_outer_envelopes`,
   `thm_final_result_outer_expectation`)**: strong duality for `(RCL)` and `(RCL0)` from closure
   convexity, under $L^1(\mathcal{D}_{\boldsymbol{X}_0})$-precompact outer risk envelopes
   (`OuterRiskEnvelopesL1Compact`, proved via `clipMaskedEnvelope` and
   `abs_clipEnvelopeBound_sub_le`), and unconditionally for singleton or expectation outer risk
   measures with arbitrary inner conditional risk mappings (`README.md#formalization-notes`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2312_01110.RiskConstrainedLearning.SlaterRCL`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.toRCP`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.toRCP_assumption1`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.thm_final_result_of_convex_closure`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.OuterRiskEnvelopesL1Compact`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.thm_final_result_repaired`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.thm_final_result_of_singleton_outer_envelopes`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.thm_final_result_outer_expectation`
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2312_01110

namespace RiskConstrainedLearning

variable {Ω : Type*} [MeasurableSpace Ω] {d k m : ℕ} (rcl : RiskConstrainedLearning Ω d k m)

section WeakDualityAndSlater

/-- **Slater's constraint qualification for `(RCL)` (`article.tex:377`)**: existence of a policy
$\boldsymbol{f}_S \in \mathcal{F}$ strictly satisfying all risk constraints. -/
def SlaterRCL : Prop :=
  ∃ fS ∈ rcl.policySet, ∀ i : Fin m, rcl.constraintRCL fS i < rcl.c i

theorem slaterRCL_def :
    rcl.SlaterRCL =
      (∃ fS ∈ rcl.policySet, ∀ i : Fin m, rcl.constraintRCL fS i < rcl.c i) := by rfl

@[simp]
theorem slaterRCL_iff :
    rcl.SlaterRCL ↔ ∃ fS ∈ rcl.policySet, ∀ i : Fin m, rcl.constraintRCL fS i < rcl.c i := by
  rfl

/-- Under `Assumption2` and `Assumption3`, Slater's constraint qualification for `(RCL)` is
equivalent to strict feasibility for `(RCL0)`. -/
theorem slaterRCL_iff_slaterRCL0 (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3) :
    rcl.SlaterRCL ↔
      ∃ fS ∈ rcl.policySet, ∀ i : Fin m, rcl.constraintRCL0 fS i < rcl.c i := by
  have hC := (rcl.thm_problem_reformulation hassu2 hassu3).2.1
  rw [rcl.slaterRCL_iff]
  exact exists_congr fun fS ↦ and_congr_right fun hfS ↦
    forall_congr' fun i ↦ by rw [hC fS hfS i]

/-- Slater's strict feasibility implies primal feasibility in `(RCL)`. -/
theorem isFeasibleRCL_of_slater (hslater : rcl.SlaterRCL) :
    ∃ f, rcl.IsFeasibleRCL f := by
  obtain ⟨fS, hfS, hstrict⟩ := rcl.slaterRCL_iff.mp hslater
  exact ⟨fS, (rcl.isFeasibleRCL_iff).mpr ⟨hfS, fun i ↦ (hstrict i).le⟩⟩

/-- For any primal-feasible policy $\boldsymbol{f}$ and $\boldsymbol{\lambda} \ge \mathbf{0}$,
$L_{\mathrm{RCL}}(\boldsymbol{f}, \boldsymbol{\lambda}) \le
\rho_0(\widehat{\rho}_0(\ell_0(\boldsymbol{f}(\boldsymbol{X}_0), Y_0) \mid
\boldsymbol{X}_0))$. -/
theorem lagrangianRCL_le_objectiveRCL_of_feasible
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hfeas : rcl.IsFeasibleRCL f)
    {lam : Fin m → ℝ} (hlam : ∀ i : Fin m, 0 ≤ lam i) :
    rcl.lagrangianRCL f lam ≤ rcl.objectiveRCL f := by
  rcases (rcl.isFeasibleRCL_iff).mp hfeas with ⟨_, hc⟩
  rw [rcl.lagrangianRCL_def]
  have hsum : ∑ i : Fin m, lam i * (rcl.constraintRCL f i - rcl.c i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (sub_nonpos.mpr (hc i))
  linarith

/-- For any primal-feasible policy $\boldsymbol{f}$ for `(RCL0)` and $\boldsymbol{\lambda} \ge
\mathbf{0}$, $L_{\mathrm{RCL0}}(\boldsymbol{f}, \boldsymbol{\lambda}) \le
\rho_0(F_0(\boldsymbol{f}(\boldsymbol{X}_0), \boldsymbol{X}_0))$. -/
theorem lagrangianRCL0_le_objectiveRCL0_of_feasible
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hfeas : rcl.IsFeasibleRCL0 f)
    {lam : Fin m → ℝ} (hlam : ∀ i : Fin m, 0 ≤ lam i) :
    rcl.lagrangianRCL0 f lam ≤ rcl.objectiveRCL0 f := by
  rcases (rcl.isFeasibleRCL0_iff).mp hfeas with ⟨_, hc⟩
  rw [rcl.lagrangianRCL0_def]
  have hsum : ∑ i : Fin m, lam i * (rcl.constraintRCL0 f i - rcl.c i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (sub_nonpos.mpr (hc i))
  linarith

/-- Lower bound criterion for the `(RCL)` dual function
$d_{\mathrm{RCL}}(\boldsymbol{\lambda})$. -/
theorem le_dualFunRCL_of_forall_le_lagrangian
    (hne : rcl.policySet.Nonempty) {lam : Fin m → ℝ} {M : ℝ}
    (hM : ∀ f ∈ rcl.policySet, M ≤ rcl.lagrangianRCL f lam) :
    M ≤ rcl.dualFunRCL lam := by
  rw [rcl.dualFunRCL_def]
  obtain ⟨f₀, hf₀⟩ := hne
  refine le_csInf ⟨rcl.lagrangianRCL f₀ lam, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact hM f hf

/-- **Weak duality for `(RCL)` at a fixed dual multiplier**: whenever `(RCL)` is primal-feasible
and $L_{\mathrm{RCL}}(\cdot, \boldsymbol{\lambda})$ is bounded below on $\mathcal{F}$ with
$\boldsymbol{\lambda} \ge \mathbf{0}$, $d_{\mathrm{RCL}}(\boldsymbol{\lambda}) \le
\mathsf{P}^*_{\mathrm{RCL}}$. -/
theorem dualFunRCL_le_primalOptValRCL
    {f₀ : (Fin d → ℝ) → (Fin k → ℝ)} (hfeas₀ : rcl.IsFeasibleRCL f₀)
    {lam : Fin m → ℝ} (hlam : ∀ i : Fin m, 0 ≤ lam i)
    (hbdd : BddBelow ((fun f ↦ rcl.lagrangianRCL f lam) '' rcl.policySet)) :
    rcl.dualFunRCL lam ≤ rcl.primalOptValRCL := by
  rw [rcl.primalOptValRCL_def]
  refine le_csInf ⟨rcl.objectiveRCL f₀, f₀, hfeas₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [rcl.dualFunRCL_def]
  exact (csInf_le hbdd ⟨f, ((rcl.isFeasibleRCL_iff).mp hf).1, rfl⟩).trans
    (rcl.lagrangianRCL_le_objectiveRCL_of_feasible hf hlam)

/-- **Weak duality for `(RCL)` ($\mathsf{D}^*_{\mathrm{RCL}} \le
\mathsf{P}^*_{\mathrm{RCL}}$)**: whenever `(RCL)` is primal-feasible and admits a nonnegative
multiplier on which $L_{\mathrm{RCL}}(\cdot, \boldsymbol{\lambda})$ is bounded below on
$\mathcal{F}$, $\mathsf{D}^*_{\mathrm{RCL}} \le \mathsf{P}^*_{\mathrm{RCL}}$. -/
theorem dualOptValRCL_le_primalOptValRCL
    {f₀ : (Fin d → ℝ) → (Fin k → ℝ)} (hfeas₀ : rcl.IsFeasibleRCL f₀)
    (hdual : {lam : Fin m → ℝ | (∀ i, 0 ≤ lam i) ∧
      BddBelow ((fun f ↦ rcl.lagrangianRCL f lam) '' rcl.policySet)}.Nonempty) :
    rcl.dualOptValRCL ≤ rcl.primalOptValRCL := by
  rw [rcl.dualOptValRCL_def]
  obtain ⟨lam₀, hlam₀⟩ := hdual
  refine csSup_le ⟨rcl.dualFunRCL lam₀, lam₀, hlam₀, rfl⟩ ?_
  rintro _ ⟨lam, ⟨hlam, hbdd⟩, rfl⟩
  exact rcl.dualFunRCL_le_primalOptValRCL hfeas₀ hlam hbdd

end WeakDualityAndSlater

section EmbeddingIntoRCP

private theorem transport_risk_eval {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} (h : P₁ = P₂) (r : ConvexLscPosHomRisk P₁) (Z : α → ℝ) :
    (h ▸ r).eval Z = r.eval Z := by
  subst h; rfl

private theorem transport_hasL1Precompact {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} (h : P₁ = P₂) (r : ConvexLscPosHomRisk P₁) :
    (h ▸ r).HasL1PrecompactDualEnvelope ↔ r.HasL1PrecompactDualEnvelope := by
  subst h; rfl

private theorem transport_env_risk {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} (h : P₁ = P₂) (env : RiskEnvelopeMeasure P₁) (Z : α → ℝ) :
    (h ▸ env).risk Z = env.risk Z := by
  subst h; rfl

private theorem transport_env_envelope {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} (h : P₁ = P₂) (env : RiskEnvelopeMeasure P₁) :
    (h ▸ env).envelope = env.envelope := by
  subst h; rfl

/-- Embedding of `(RCL0)` into the base functional risk-constrained program `(RCP)` on
$\mathcal{D}_{\boldsymbol{X}_0}$ (`article.tex:380–382`). -/
noncomputable def toRCP : RiskConstrainedProgram d k (m + 1) 0 where
  P := rcl.DX0
  g0 := fun x ↦ x 0
  g := fun _ j ↦ Fin.elim0 j
  f := fun z x ↦ Fin.cases (-rcl.F0 z x) (fun i ↦ -rcl.Gi i z x)
  ρ := Fin.cases (rcl.DX0_def.symm ▸ rcl.ρ0) (fun i ↦ rcl.rhoTilde i)
  serviceSet := {x : Fin (m + 1) → ℝ | ∀ i : Fin m, x i.succ = -rcl.c i}
  policySet := rcl.policySet

@[simp]
theorem toRCP_P : rcl.toRCP.P = rcl.DX0 := by rfl

@[simp]
theorem toRCP_policySet : rcl.toRCP.policySet = rcl.policySet := by rfl

@[simp]
theorem toRCP_serviceSet :
    rcl.toRCP.serviceSet = {x : Fin (m + 1) → ℝ | ∀ i : Fin m, x i.succ = -rcl.c i} := by rfl

@[simp]
theorem toRCP_g0_apply (x : Fin (m + 1) → ℝ) : rcl.toRCP.g0 x = x 0 := by rfl

@[simp]
theorem toRCP_g_apply (x : Fin (m + 1) → ℝ) (j : Fin 0) :
    rcl.toRCP.g x j = Fin.elim0 j := by rfl

@[simp]
theorem toRCP_f_zero (z : Fin k → ℝ) (x : Fin d → ℝ) :
    rcl.toRCP.f z x 0 = -rcl.F0 z x := by rfl

@[simp]
theorem toRCP_f_succ (z : Fin k → ℝ) (x : Fin d → ℝ) (i : Fin m) :
    rcl.toRCP.f z x i.succ = -rcl.Gi i z x := by rfl

/-- Canonical service vector $(t, -c_0, \dots, -c_{m-1}) \in \mathbb{R}^{m+1}$ in
`rcl.toRCP.serviceSet`. -/
def toRCPServiceVec (t : ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases t (fun i ↦ -rcl.c i)

@[simp]
theorem toRCPServiceVec_zero (t : ℝ) : rcl.toRCPServiceVec t 0 = t := by rfl

@[simp]
theorem toRCPServiceVec_succ (t : ℝ) (i : Fin m) :
    rcl.toRCPServiceVec t i.succ = -rcl.c i := by rfl

theorem toRCPServiceVec_mem_serviceSet (t : ℝ) :
    rcl.toRCPServiceVec t ∈ rcl.toRCP.serviceSet := by
  rw [rcl.toRCP_serviceSet]
  intro i
  exact rcl.toRCPServiceVec_succ t i

theorem toRCP_negRiskNegF_zero (p : (Fin d → ℝ) → (Fin k → ℝ)) :
    rcl.toRCP.negRiskNegF p 0 = -rcl.objectiveRCL0 p := by
  rw [RiskConstrainedProgram.negRiskNegF_apply, rcl.objectiveRCL0_def]
  dsimp [toRCP]
  simp [transport_risk_eval]

theorem toRCP_negRiskNegF_succ (p : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) :
    rcl.toRCP.negRiskNegF p i.succ = -rcl.constraintRCL0 p i := by
  rw [RiskConstrainedProgram.negRiskNegF_apply, rcl.constraintRCL0_def]
  dsimp [toRCP]
  simp

/-- Every feasible policy $\boldsymbol{p}$ for `(RCL0)` yields a feasible pair in `rcl.toRCP`
with service coordinate $-\rho_0(F_0(\boldsymbol{p}(\boldsymbol{X}_0), \boldsymbol{X}_0))$. -/
theorem toRCP_isPrimalFeasible_of_isFeasibleRCL0
    {p : (Fin d → ℝ) → (Fin k → ℝ)} (hp : rcl.IsFeasibleRCL0 p) :
    rcl.toRCP.IsPrimalFeasible (rcl.toRCPServiceVec (-rcl.objectiveRCL0 p)) p := by
  rcases (rcl.isFeasibleRCL0_iff).mp hp with ⟨hpP, hpc⟩
  refine (rcl.toRCP.isPrimalFeasible_iff).mpr
    ⟨rcl.toRCPServiceVec_mem_serviceSet _, ?_, ?_, fun j ↦ Fin.elim0 j⟩
  · simpa only [rcl.toRCP_policySet] using hpP
  · refine Fin.cases ?_ (fun i ↦ ?_)
    · rw [rcl.toRCPServiceVec_zero, rcl.toRCP_negRiskNegF_zero]
    · rw [rcl.toRCPServiceVec_succ, rcl.toRCP_negRiskNegF_succ]
      exact neg_le_neg (hpc i)

/-- Every primal-feasible pair $(\boldsymbol{x}, \boldsymbol{p})$ for `rcl.toRCP` projects to a
feasible policy $\boldsymbol{p}$ for `(RCL0)`. -/
theorem isFeasibleRCL0_of_toRCP_isPrimalFeasible
    {x : Fin (m + 1) → ℝ} {p : (Fin d → ℝ) → (Fin k → ℝ)}
    (hfeas : rcl.toRCP.IsPrimalFeasible x p) :
    rcl.IsFeasibleRCL0 p := by
  rcases (rcl.toRCP.isPrimalFeasible_iff).mp hfeas with ⟨hx, hp, hxr, _⟩
  rw [rcl.toRCP_serviceSet] at hx
  rw [rcl.toRCP_policySet] at hp
  refine (rcl.isFeasibleRCL0_iff).mpr ⟨hp, fun i ↦ ?_⟩
  have hi := hxr i.succ
  rw [rcl.toRCP_negRiskNegF_succ, hx i] at hi
  linarith

/-- Primal optimal value identity: $\mathsf{P}^*_{\mathrm{toRCP}} =
-\mathsf{P}^*_{\mathrm{RCL0}}$. -/
theorem toRCP_primalOptVal_eq_neg_primalOptValRCL0 :
    rcl.toRCP.primalOptVal = -rcl.primalOptValRCL0 := by
  rw [RiskConstrainedProgram.primalOptVal_def, rcl.primalOptValRCL0_def]
  by_cases hne : (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f}).Nonempty
  · by_cases hbdd : BddBelow (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f})
    · obtain ⟨_, f₀, hf₀, rfl⟩ := hne
      have hne_toRCP : rcl.toRCP.primalObjSet.Nonempty :=
        ⟨-rcl.objectiveRCL0 f₀, rcl.toRCP.mem_primalObjSet_iff.mpr
          ⟨rcl.toRCPServiceVec (-rcl.objectiveRCL0 f₀), f₀,
            rcl.toRCP_isPrimalFeasible_of_isFeasibleRCL0 hf₀, by
              rw [rcl.toRCP_g0_apply, rcl.toRCPServiceVec_zero]⟩⟩
      have hle : sSup rcl.toRCP.primalObjSet ≤
          -sInf (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f}) := by
        refine csSup_le hne_toRCP ?_
        intro v hv
        rcases rcl.toRCP.mem_primalObjSet_iff.mp hv with ⟨x, p, hfeas, rfl⟩
        have hp := rcl.isFeasibleRCL0_of_toRCP_isPrimalFeasible hfeas
        have hx0 := ((rcl.toRCP.isPrimalFeasible_iff).mp hfeas).2.2.1 0
        rw [rcl.toRCP_negRiskNegF_zero] at hx0
        have hinf : sInf (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f}) ≤
            rcl.objectiveRCL0 p :=
          csInf_le hbdd ⟨p, hp, rfl⟩
        rw [rcl.toRCP_g0_apply]
        linarith
      have hbdd_toRCP : BddAbove rcl.toRCP.primalObjSet := by
        refine ⟨-sInf (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f}), fun v hv ↦ ?_⟩
        rcases rcl.toRCP.mem_primalObjSet_iff.mp hv with ⟨x, p, hfeas, rfl⟩
        have hp := rcl.isFeasibleRCL0_of_toRCP_isPrimalFeasible hfeas
        have hx0 := ((rcl.toRCP.isPrimalFeasible_iff).mp hfeas).2.2.1 0
        rw [rcl.toRCP_negRiskNegF_zero] at hx0
        have hinf : sInf (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f}) ≤
            rcl.objectiveRCL0 p :=
          csInf_le hbdd ⟨p, hp, rfl⟩
        rw [rcl.toRCP_g0_apply]
        linarith
      have hge : -sInf (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f}) ≤
          sSup rcl.toRCP.primalObjSet := by
        have h1 : -sSup rcl.toRCP.primalObjSet ≤
            sInf (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f}) := by
          refine le_csInf ⟨rcl.objectiveRCL0 f₀, f₀, hf₀, rfl⟩ ?_
          rintro _ ⟨p, hp, rfl⟩
          have hmem : -rcl.objectiveRCL0 p ∈ rcl.toRCP.primalObjSet :=
            rcl.toRCP.mem_primalObjSet_iff.mpr
              ⟨rcl.toRCPServiceVec (-rcl.objectiveRCL0 p), p,
                rcl.toRCP_isPrimalFeasible_of_isFeasibleRCL0 hp, by
                  rw [rcl.toRCP_g0_apply, rcl.toRCPServiceVec_zero]⟩
          linarith [le_csSup hbdd_toRCP hmem]
        linarith
      exact le_antisymm hle hge
    · have hnb : ¬ BddAbove rcl.toRCP.primalObjSet := by
        rintro ⟨M, hM⟩
        apply hbdd
        refine ⟨-M, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have hmem : -rcl.objectiveRCL0 p ∈ rcl.toRCP.primalObjSet :=
          rcl.toRCP.mem_primalObjSet_iff.mpr
            ⟨rcl.toRCPServiceVec (-rcl.objectiveRCL0 p), p,
              rcl.toRCP_isPrimalFeasible_of_isFeasibleRCL0 hp, by
                rw [rcl.toRCP_g0_apply, rcl.toRCPServiceVec_zero]⟩
        linarith [hM hmem]
      rw [Real.sSup_of_not_bddAbove hnb, Real.sInf_of_not_bddBelow hbdd, neg_zero]
  · have hempty : rcl.toRCP.primalObjSet = ∅ := by
      ext v
      simp only [RiskConstrainedProgram.mem_primalObjSet_iff, mem_empty_iff_false, iff_false]
      rintro ⟨x, p, hfeas, _⟩
      exact hne ⟨rcl.objectiveRCL0 p, p, rcl.isFeasibleRCL0_of_toRCP_isPrimalFeasible hfeas, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne, hempty, Real.sSup_empty, Real.sInf_empty, neg_zero]

/-- Under `Assumption2`, `Assumption3`, `SlaterRCL`, and lower boundedness of the `(RCL)`
primal objective, the embedded functional program `rcl.toRCP` satisfies `Assumption1`
(`article.tex:380–382`). -/
theorem toRCP_assumption1 (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    (hslater : rcl.SlaterRCL)
    (hbdd : BddBelow (rcl.objectiveRCL '' {f | rcl.IsFeasibleRCL f})) :
    rcl.toRCP.Assumption1 := by
  have hconv : Convex ℝ rcl.toRCP.serviceSet := by
    rw [rcl.toRCP_serviceSet]
    intro x hx y hy a b _ _ hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx i, hy i]
    calc a * -rcl.c i + b * -rcl.c i = (a + b) * -rcl.c i := by ring
      _ = -rcl.c i := by rw [hab, one_mul]
  have hconc0 : ConcaveOn ℝ rcl.toRCP.serviceSet rcl.toRCP.g0 := by
    refine ⟨hconv, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [toRCP_g0_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact le_rfl
  obtain ⟨fS, hfS, hstrict⟩ := (rcl.slaterRCL_iff_slaterRCL0 hassu2 hassu3).mp hslater
  have hRef := rcl.thm_problem_reformulation hassu2 hassu3
  have hbdd_toRCP : BddAbove rcl.toRCP.primalObjSet := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨-M, fun v hv ↦ ?_⟩
    rcases rcl.toRCP.mem_primalObjSet_iff.mp hv with ⟨x, p, hfeas, rfl⟩
    have hp0 := rcl.isFeasibleRCL0_of_toRCP_isPrimalFeasible hfeas
    have hp : rcl.IsFeasibleRCL p := (hRef.2.2.1 p).mp hp0
    have hx0 := ((rcl.toRCP.isPrimalFeasible_iff).mp hfeas).2.2.1 0
    rw [rcl.toRCP_negRiskNegF_zero] at hx0
    have hMp : M ≤ rcl.objectiveRCL p := hM ⟨p, hp, rfl⟩
    rw [rcl.objectiveRCL0_eq_objectiveRCL] at hx0
    rw [rcl.toRCP_g0_apply]
    linarith
  refine
    { isProbabilityMeasure := rcl.isProb_DX0
      concave_g0 := hconc0
      concave_g := fun j ↦ Fin.elim0 j
      convex_serviceSet := hconv
      decomposable_policySet := by
        rw [rcl.toRCP_policySet]
        exact hassu3.decomposable_policySet
      isAtomless_P := hassu2.atomless_DX0
      integrable_f := fun p hp ↦ by
        rw [rcl.toRCP_policySet] at hp
        dsimp [toRCP]
        rw [integrable_pi_iff]
        refine Fin.cases ?_ (fun i ↦ ?_)
        · simpa using (rcl.integrable_F0 hassu3 hp).neg
        · simpa using (rcl.integrable_Gi hassu2 hassu3 hp i).neg
      slater := by
        refine ⟨rcl.toRCPServiceVec (-rcl.objectiveRCL0 fS - 1),
          rcl.toRCPServiceVec_mem_serviceSet _, fS, by simpa [rcl.toRCP_policySet] using hfS,
          Fin.cases ?_ (fun i ↦ ?_), fun j ↦ Fin.elim0 j⟩
        · rw [rcl.toRCPServiceVec_zero, rcl.toRCP_negRiskNegF_zero]
          linarith
        · rw [rcl.toRCPServiceVec_succ, rcl.toRCP_negRiskNegF_succ]
          linarith [hstrict i]
      bddAbove_primalObjSet := hbdd_toRCP }

/-- Evaluation of `rcl.toRCP.lagrangian` at the service vector `rcl.toRCPServiceVec t`. -/
theorem toRCP_lagrangian_toRCPServiceVec (t : ℝ) (p : (Fin d → ℝ) → (Fin k → ℝ))
    (lam' : Fin (m + 1) → ℝ) (mu : Fin 0 → ℝ) :
    rcl.toRCP.lagrangian (rcl.toRCPServiceVec t) p lam' mu =
      (1 - lam' 0) * t - lam' 0 * rcl.objectiveRCL0 p -
        ∑ i : Fin m, lam' i.succ * (rcl.constraintRCL0 p i - rcl.c i) := by
  rw [RiskConstrainedProgram.lagrangian_def, rcl.toRCP_g0_apply, rcl.toRCPServiceVec_zero,
    Fin.sum_univ_succ, rcl.toRCP_negRiskNegF_zero, rcl.toRCPServiceVec_zero]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    rcl.toRCP_negRiskNegF_succ, rcl.toRCPServiceVec_succ]
  have hsum : ∑ i : Fin m, lam' i.succ * (-rcl.constraintRCL0 p i - -rcl.c i) =
      -∑ i : Fin m, lam' i.succ * (rcl.constraintRCL0 p i - rcl.c i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

end EmbeddingIntoRCP

section Theorem3

/-- **Theorem 3 from Closure Convexity (`\label{thm: final result}`, `article.tex:376–382`)**:
under `Assumption2`, `Assumption3`, `SlaterRCL`, lower boundedness of `(RCL)`, and convexity of
$\mathrm{cl}(\mathcal{C}_{\mathrm{toRCP}})$, both `(RCL)` and `(RCL0)` exhibit strong duality
with optimal nonnegative Lagrange multipliers $\boldsymbol{\lambda}^* \ge \mathbf{0}$. -/
theorem thm_final_result_of_convex_closure
    (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    (hslater : rcl.SlaterRCL)
    (hbdd : BddBelow (rcl.objectiveRCL '' {f | rcl.IsFeasibleRCL f}))
    (hconv : Convex ℝ (closure rcl.toRCP.utilityConstraintSet)) :
    ∃ lam : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ f ∈ rcl.policySet, rcl.primalOptValRCL ≤ rcl.lagrangianRCL f lam) ∧
      rcl.dualFunRCL lam = rcl.primalOptValRCL ∧
      rcl.primalOptValRCL = rcl.dualOptValRCL ∧
      rcl.dualFunRCL0 lam = rcl.primalOptValRCL0 ∧
      rcl.primalOptValRCL0 = rcl.dualOptValRCL0 := by
  have hassu1 := rcl.toRCP_assumption1 hassu2 hassu3 hslater hbdd
  obtain ⟨lam', mu, hlam', _, hlag_le, _, _⟩ :=
    rcl.toRCP.thm_main_of_convex_closure hassu1 hconv
  obtain ⟨fS, hfS, hstrict⟩ := rcl.slaterRCL_iff.mp hslater
  have hlam0 : lam' 0 = 1 := by
    by_contra hne
    let C : ℝ := -lam' 0 * rcl.objectiveRCL0 fS -
      ∑ i : Fin m, lam' i.succ * (rcl.constraintRCL0 fS i - rcl.c i)
    let t : ℝ := (rcl.toRCP.primalOptVal - C + 1) / (1 - lam' 0)
    have hle := hlag_le (rcl.toRCPServiceVec t) (rcl.toRCPServiceVec_mem_serviceSet t) fS
      (by simpa [rcl.toRCP_policySet] using hfS)
    rw [rcl.toRCP_lagrangian_toRCPServiceVec] at hle
    have hne' : 1 - lam' 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hmul : (1 - lam' 0) * t = rcl.toRCP.primalOptVal - C + 1 := by
      dsimp [t]
      exact mul_div_cancel₀ _ hne'
    have hval : (1 - lam' 0) * t - lam' 0 * rcl.objectiveRCL0 fS -
        ∑ i : Fin m, lam' i.succ * (rcl.constraintRCL0 fS i - rcl.c i) =
        rcl.toRCP.primalOptVal + 1 := by
      dsimp [C] at hmul ⊢
      linarith
    linarith
  let lam : Fin m → ℝ := fun i ↦ lam' i.succ
  have hlam_nonneg : ∀ i : Fin m, 0 ≤ lam i := fun i ↦ hlam' i.succ
  have hRef := rcl.thm_problem_reformulation hassu2 hassu3
  have hLag_ge : ∀ f ∈ rcl.policySet, rcl.primalOptValRCL ≤ rcl.lagrangianRCL f lam := by
    intro f hf
    have hle := hlag_le (rcl.toRCPServiceVec 0) (rcl.toRCPServiceVec_mem_serviceSet 0) f
      (by simpa [rcl.toRCP_policySet] using hf)
    rw [rcl.toRCP_lagrangian_toRCPServiceVec, hlam0, sub_self, zero_mul, zero_sub, one_mul,
      rcl.toRCP_primalOptVal_eq_neg_primalOptValRCL0] at hle
    have hlag0 : rcl.primalOptValRCL0 ≤ rcl.lagrangianRCL0 f lam := by
      rw [rcl.lagrangianRCL0_def]
      linarith
    rw [← hRef.2.2.2.2.2.1, ← hRef.2.2.2.1 f hf lam]
    exact hlag0
  have hbdd_lag : BddBelow ((fun f ↦ rcl.lagrangianRCL f lam) '' rcl.policySet) := by
    refine ⟨rcl.primalOptValRCL, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact hLag_ge f hf
  have hfS_feas : rcl.IsFeasibleRCL fS :=
    (rcl.isFeasibleRCL_iff).mpr ⟨hfS, fun i ↦ (hstrict i).le⟩
  have hprimal_le_dual : rcl.primalOptValRCL ≤ rcl.dualFunRCL lam :=
    rcl.le_dualFunRCL_of_forall_le_lagrangian ⟨fS, hfS⟩ hLag_ge
  have hdual_le_primal : rcl.dualFunRCL lam ≤ rcl.primalOptValRCL :=
    rcl.dualFunRCL_le_primalOptValRCL hfS_feas hlam_nonneg hbdd_lag
  have hdual_eq : rcl.dualFunRCL lam = rcl.primalOptValRCL :=
    le_antisymm hdual_le_primal hprimal_le_dual
  have hdualOpt_le : rcl.dualOptValRCL ≤ rcl.primalOptValRCL :=
    rcl.dualOptValRCL_le_primalOptValRCL hfS_feas ⟨lam, hlam_nonneg, hbdd_lag⟩
  have hprimal_le_dualOpt : rcl.primalOptValRCL ≤ rcl.dualOptValRCL := by
    rw [← hdual_eq, rcl.dualOptValRCL_def]
    refine le_csSup ⟨rcl.primalOptValRCL, ?_⟩ ⟨lam, ⟨hlam_nonneg, hbdd_lag⟩, rfl⟩
    rintro _ ⟨lam'', ⟨hlam'', hbdd''⟩, rfl⟩
    exact rcl.dualFunRCL_le_primalOptValRCL hfS_feas hlam'' hbdd''
  have hgap : rcl.primalOptValRCL = rcl.dualOptValRCL :=
    le_antisymm hprimal_le_dualOpt hdualOpt_le
  refine ⟨lam, hlam_nonneg, hLag_ge, hdual_eq, hgap, ?_, ?_⟩
  · rw [hRef.2.2.2.2.1 lam, hRef.2.2.2.2.2.1, hdual_eq]
  · rw [hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2, hgap]

/-- **$L^1(\mathcal{D}_{\boldsymbol{X}_0})$-Precompactness of Outer Risk Envelopes**: the
objective risk $\rho_0$ and each pulled-back constraint risk $\widetilde{\rho}_i$ admit
$L^1(\mathcal{D}_{\boldsymbol{X}_0})$-precompact dual risk envelopes
(`README.md#formalization-notes`). -/
def OuterRiskEnvelopesL1Compact : Prop :=
  rcl.ρ0.HasL1PrecompactDualEnvelope ∧
    ∀ i : Fin m, (rcl.rhoTilde i).HasL1PrecompactDualEnvelope

theorem outerRiskEnvelopesL1Compact_def :
    rcl.OuterRiskEnvelopesL1Compact =
      (rcl.ρ0.HasL1PrecompactDualEnvelope ∧
        ∀ i : Fin m, (rcl.rhoTilde i).HasL1PrecompactDualEnvelope) := by rfl

@[simp]
theorem outerRiskEnvelopesL1Compact_iff :
    rcl.OuterRiskEnvelopesL1Compact ↔
      rcl.ρ0.HasL1PrecompactDualEnvelope ∧
        ∀ i : Fin m, (rcl.rhoTilde i).HasL1PrecompactDualEnvelope := by rfl

/-- If a representing envelope `env : RiskEnvelopeMeasure (rcl.DX i)` of `rcl.ρ i` admits
finite $L^1(\mathcal{D}_{\boldsymbol{X}_0})$ $\varepsilon$-nets, then under `Assumption2`
its clipped-masked pullback `rcl.clipMaskedEnvelope i env` witnesses
`(rcl.rhoTilde i).HasL1PrecompactDualEnvelope`. -/
theorem hasL1PrecompactDualEnvelope_rhoTilde_of_l1Precompact_DX0
    (hassu2 : rcl.Assumption2) {i : Fin m}
    (env : RiskEnvelopeMeasure (rcl.DX i))
    (hrep : ∀ W, Integrable W (rcl.DX i) → env.risk W = (rcl.ρ i).eval W)
    (hnet : ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ (M : ℕ) (lam : Fin M → (Fin d → ℝ) → ℝ),
        (∀ k, lam k ∈ env.envelope) ∧
        ∀ ⦃ζ⦄, ζ ∈ env.envelope →
          ∃ k : Fin M, Integrable (fun x ↦ |ζ x - lam k x|) rcl.DX0 ∧
            ∫ x, |ζ x - lam k x| ∂rcl.DX0 < δ) :
    (rcl.rhoTilde i).HasL1PrecompactDualEnvelope := by
  let env' := rcl.clipMaskedEnvelope i env
  refine ((rcl.rhoTilde i).hasL1PrecompactDualEnvelope_iff).mpr ⟨env', ?_, ?_⟩
  · intro Z hZ
    exact (rcl.clipMaskedEnvelope_risk_eq hassu2 i env hrep hZ).2.2
  · rw [RiskEnvelopeMeasure.isL1Precompact_iff]
    intro δ hδ
    obtain ⟨M, lam, hlam_mem, hlam_net⟩ := hnet hδ
    let lam' : Fin M → (Fin d → ℝ) → ℝ := fun k x ↦
      if 0 < rcl.rnWeight i x then clipEnvelopeBound env.bound (lam k x) else 0
    refine ⟨M, lam', fun k ↦ ?_, fun ζ' hζ' ↦ ?_⟩
    · rw [rcl.clipMaskedEnvelope_envelope]
      exact ⟨lam k, hlam_mem k, rfl⟩
    · rw [rcl.clipMaskedEnvelope_envelope] at hζ'
      rcases hζ' with ⟨ζ, hζ_mem, rfl⟩
      obtain ⟨k, hk_int, hk_lt⟩ := hlam_net hζ_mem
      refine ⟨k, lt_of_le_of_lt ?_ hk_lt⟩
      have hlam'_mem : lam' k ∈ env'.envelope := by
        rw [rcl.clipMaskedEnvelope_envelope]
        exact ⟨lam k, hlam_mem k, rfl⟩
      have hζ'_mem : (fun x ↦ if 0 < rcl.rnWeight i x then
          clipEnvelopeBound env.bound (ζ x) else 0) ∈ env'.envelope := by
        rw [rcl.clipMaskedEnvelope_envelope]
        exact ⟨ζ, hζ_mem, rfl⟩
      have hsub_int : Integrable (fun x ↦ |(if 0 < rcl.rnWeight i x then
          clipEnvelopeBound env.bound (ζ x) else 0) - lam' k x|) rcl.DX0 := by
        refine Integrable.mono' (integrable_const (2 * env'.bound))
          (((env'.measurable_of_mem hζ'_mem).sub
            (env'.measurable_of_mem hlam'_mem)).norm.aestronglyMeasurable) ?_
        filter_upwards [env'.ae_abs_le_of_mem hζ'_mem, env'.ae_abs_le_of_mem hlam'_mem]
          with x hx1 hx2
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith)
      refine integral_mono hsub_int hk_int fun x ↦ ?_
      dsimp only [lam']
      by_cases hx : 0 < rcl.rnWeight i x
      · simp only [hx, ↓reduceIte]
        exact abs_clipEnvelopeBound_sub_le env.bound (ζ x) (lam k x)
      · simp [hx]

/-- Construct `OuterRiskEnvelopesL1Compact` from `rcl.ρ0.HasL1PrecompactDualEnvelope` and a
family of representing envelopes on $\mathcal{D}_{\boldsymbol{X}_i}$ admitting finite
$L^1(\mathcal{D}_{\boldsymbol{X}_0})$ $\varepsilon$-nets. -/
theorem OuterRiskEnvelopesL1Compact.of_l1Precompact_DX0
    (hassu2 : rcl.Assumption2)
    (hl0 : rcl.ρ0.HasL1PrecompactDualEnvelope)
    (env : ∀ i : Fin m, RiskEnvelopeMeasure (rcl.DX i))
    (hrep : ∀ i Z, Integrable Z (rcl.DX i) → (env i).risk Z = (rcl.ρ i).eval Z)
    (hnet : ∀ i, ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ (M : ℕ) (lam : Fin M → (Fin d → ℝ) → ℝ),
        (∀ k, lam k ∈ (env i).envelope) ∧
        ∀ ⦃ζ⦄, ζ ∈ (env i).envelope →
          ∃ k : Fin M, Integrable (fun x ↦ |ζ x - lam k x|) rcl.DX0 ∧
            ∫ x, |ζ x - lam k x| ∂rcl.DX0 < δ) :
    rcl.OuterRiskEnvelopesL1Compact :=
  (rcl.outerRiskEnvelopesL1Compact_iff).mpr
    ⟨hl0, fun i ↦ rcl.hasL1PrecompactDualEnvelope_rhoTilde_of_l1Precompact_DX0
      hassu2 (env i) (hrep i) (hnet i)⟩

/-- Under `Assumption2`, if `rcl.ρ i` has a singleton dual risk envelope, then so does its
clipped-masked pullback `rcl.rhoTilde i`. -/
theorem hasSingletonDualEnvelope_rhoTilde (hassu2 : rcl.Assumption2)
    {i : Fin m} (hsing : (rcl.ρ i).HasSingletonDualEnvelope) :
    (rcl.rhoTilde i).HasSingletonDualEnvelope := by
  obtain ⟨env, hrep, ζ₀, hsing_env⟩ :=
    (ConvexLscPosHomRisk.hasSingletonDualEnvelope_iff _).mp hsing
  let envDX : RiskEnvelopeMeasure (rcl.DX i) := (rcl.DX_def i).symm ▸ env
  have hrepDX : ∀ W, Integrable W (rcl.DX i) → envDX.risk W = (rcl.ρ i).eval W := by
    intro W hW
    dsimp [envDX]
    rw [transport_env_risk]
    exact hrep W (rcl.DX_def i ▸ hW)
  refine (ConvexLscPosHomRisk.hasSingletonDualEnvelope_iff _).mpr
    ⟨rcl.clipMaskedEnvelope i envDX, ?_,
      fun x ↦ if 0 < rcl.rnWeight i x then clipEnvelopeBound envDX.bound (ζ₀ x) else 0, ?_⟩
  · intro Z hZ
    exact (rcl.clipMaskedEnvelope_risk_eq hassu2 i envDX hrepDX hZ).2.2
  · rw [rcl.clipMaskedEnvelope_envelope]
    dsimp [envDX]
    rw [transport_env_envelope, hsing_env, Set.image_singleton]

/-- Under `Assumption2`, singleton dual risk envelopes for $\rho_0$ and all $\rho_i$ imply
`OuterRiskEnvelopesL1Compact`. -/
theorem OuterRiskEnvelopesL1Compact.of_singleton_envelopes
    (hassu2 : rcl.Assumption2)
    (hsing0 : rcl.ρ0.HasSingletonDualEnvelope)
    (hsing : ∀ i : Fin m, (rcl.ρ i).HasSingletonDualEnvelope) :
    rcl.OuterRiskEnvelopesL1Compact :=
  (rcl.outerRiskEnvelopesL1Compact_iff).mpr
    ⟨hsing0.hasL1PrecompactDualEnvelope, fun i ↦
      (rcl.hasSingletonDualEnvelope_rhoTilde hassu2 (hsing i)).hasL1PrecompactDualEnvelope⟩

/-- `OuterRiskEnvelopesL1Compact` implies `rcl.toRCP.RiskEnvelopesL1Compact`. -/
theorem toRCP_riskEnvelopesL1Compact (hl1 : rcl.OuterRiskEnvelopesL1Compact) :
    rcl.toRCP.RiskEnvelopesL1Compact := by
  rcases (rcl.outerRiskEnvelopesL1Compact_iff).mp hl1 with ⟨hl0, hli⟩
  rw [RiskConstrainedProgram.riskEnvelopesL1Compact_iff]
  refine Fin.cases ?_ (fun i ↦ ?_)
  · dsimp [toRCP]
    exact (transport_hasL1Precompact rcl.DX0_def.symm rcl.ρ0).mpr hl0
  · dsimp [toRCP]
    exact hli i

/-- **Repaired Theorem 3 (`\label{thm: final result}`, `article.tex:376–382`; see
`README.md#formalization-notes`)**:
under `Assumption2`, `Assumption3`, `SlaterRCL`, lower boundedness of `(RCL)`, and
`OuterRiskEnvelopesL1Compact`, both `(RCL)` and `(RCL0)` exhibit strong duality with optimal
nonnegative Lagrange multipliers $\boldsymbol{\lambda}^* \ge \mathbf{0}$. -/
theorem thm_final_result_repaired
    (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    (hslater : rcl.SlaterRCL)
    (hbdd : BddBelow (rcl.objectiveRCL '' {f | rcl.IsFeasibleRCL f}))
    (hl1 : rcl.OuterRiskEnvelopesL1Compact) :
    ∃ lam : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ f ∈ rcl.policySet, rcl.primalOptValRCL ≤ rcl.lagrangianRCL f lam) ∧
      rcl.dualFunRCL lam = rcl.primalOptValRCL ∧
      rcl.primalOptValRCL = rcl.dualOptValRCL ∧
      rcl.dualFunRCL0 lam = rcl.primalOptValRCL0 ∧
      rcl.primalOptValRCL0 = rcl.dualOptValRCL0 :=
  rcl.thm_final_result_of_convex_closure hassu2 hassu3 hslater hbdd
    (rcl.toRCP.convex_closure_utilityConstraintSet
      (rcl.toRCP_assumption1 hassu2 hassu3 hslater hbdd)
      (rcl.toRCP_riskEnvelopesL1Compact hl1))

/-- **Unconditional Theorem 3 for Singleton Outer Dual Envelopes (`article.tex:376–382`)**:
when $\rho_0$ and each $\rho_i$ admit singleton dual risk envelopes, `(RCL)` and `(RCL0)` exhibit
strong duality under `Assumption2`, `Assumption3`, `SlaterRCL`, and lower boundedness of `(RCL)`
for arbitrary (possibly nonconvex) inner conditional risk mappings $\widehat{\rho}_0,
\widehat{\rho}_i$. -/
theorem thm_final_result_of_singleton_outer_envelopes
    (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    (hslater : rcl.SlaterRCL)
    (hbdd : BddBelow (rcl.objectiveRCL '' {f | rcl.IsFeasibleRCL f}))
    (hsing0 : rcl.ρ0.HasSingletonDualEnvelope)
    (hsing : ∀ i : Fin m, (rcl.ρ i).HasSingletonDualEnvelope) :
    ∃ lam : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ f ∈ rcl.policySet, rcl.primalOptValRCL ≤ rcl.lagrangianRCL f lam) ∧
      rcl.dualFunRCL lam = rcl.primalOptValRCL ∧
      rcl.primalOptValRCL = rcl.dualOptValRCL ∧
      rcl.dualFunRCL0 lam = rcl.primalOptValRCL0 ∧
      rcl.primalOptValRCL0 = rcl.dualOptValRCL0 :=
  rcl.thm_final_result_repaired hassu2 hassu3 hslater hbdd
    (OuterRiskEnvelopesL1Compact.of_singleton_envelopes rcl hassu2 hsing0 hsing)

/-- **Unconditional Theorem 3 for Expectation Outer Risk (`article.tex:376–384`)**: when the
outer risk measures are expectations ($\rho_0 = \mathbb{E}_{\mathcal{D}_{\boldsymbol{X}_0}}$,
$\rho_i = \mathbb{E}_{\mathcal{D}_{\boldsymbol{X}_i}}$) and the inner conditional risk mappings
$\widehat{\rho}_0, \widehat{\rho}_i$ are arbitrary, `(RCL)` and `(RCL0)` exhibit strong duality
under `Assumption2`, `Assumption3`, `SlaterRCL`, and lower boundedness of `(RCL)`. -/
theorem thm_final_result_outer_expectation
    (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    (hslater : rcl.SlaterRCL)
    (hbdd : BddBelow (rcl.objectiveRCL '' {f | rcl.IsFeasibleRCL f}))
    (hexp0 : rcl.ρ0 = expectationRisk (rcl.μ.map rcl.X0))
    (hexp : ∀ i : Fin m, rcl.ρ i = expectationRisk (rcl.μ.map (rcl.X i))) :
    ∃ lam : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ f ∈ rcl.policySet, rcl.primalOptValRCL ≤ rcl.lagrangianRCL f lam) ∧
      rcl.dualFunRCL lam = rcl.primalOptValRCL ∧
      rcl.primalOptValRCL = rcl.dualOptValRCL ∧
      rcl.dualFunRCL0 lam = rcl.primalOptValRCL0 ∧
      rcl.primalOptValRCL0 = rcl.dualOptValRCL0 :=
  rcl.thm_final_result_of_singleton_outer_envelopes hassu2 hassu3 hslater hbdd
    (hexp0.symm ▸ hasSingletonDualEnvelope_expectationRisk (rcl.μ.map rcl.X0))
    (fun i ↦ (hexp i).symm ▸ hasSingletonDualEnvelope_expectationRisk (rcl.μ.map (rcl.X i)))

end Theorem3

end RiskConstrainedLearning

end Papers.arxiv_2312_01110
