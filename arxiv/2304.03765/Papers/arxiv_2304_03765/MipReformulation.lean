module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Brown, Saumya Sinha, Andrew Schaefer,
   "Markov Decision Process Design: A Framework for Integrating Strategic and Operational
   Decisions", arXiv:2304.03765 (v4), https://arxiv.org/abs/2304.03765v4. Original paper
   copyright (c) 2023 Seth Brown, Saumya Sinha, and Andrew J. Schaefer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03765.BilevelFormulation
public import Papers.arxiv_2304_03765.DualBellmanLP
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

/-!
# MDP Design: Nonlinear and Linearized Big-$M$ Single-Level MIP Reformulation

Formalization of the single-level nonlinear and Big-$M$ mixed-integer linear reformulations
(`\eqref{eqn:mip_reform}`, ll. 313–327) and Big-$M$ parameter validity results (l. 353) in
Section 2.2 of Seth Brown, Saumya Sinha, and Andrew Schaefer, *Markov Decision Process Design: A
Framework for Integrating Strategic and Operational Decisions* (`arXiv:2304.03765v4`), built on
`Papers.arxiv_2304_03765.BilevelFormulation`, `Papers.arxiv_2304_03765.DualBellmanLP`, and
`PaperLib.Optimization.IntegerProgramming.BlockFixing`.

## Main declarations

- **Formulations**: `MdpDesignProgram.mipReformObj`, `IsNonlinearMipFeasible`,
  `nonlinearMipFeasibleSet`, `IsNonlinearMipOptimal`, `IsMipReformFeasible`,
  `isMipReformFeasible_iff_bigMUpper`, `mipReformFeasibleSet`, `IsMipReformOptimal`
  (with `_def`, `_apply`, `_iff`, `mem_*_iff`).
- **Forward soundness & nonlinear equivalences**: `IsMipReformFeasible.complementary_slackness`,
  `IsMipReformFeasible.indUpper_flow`, `IsMipReformFeasible.indUpper_slack`,
  `IsMipReformFeasible.isNonlinearMipFeasible`,
  `IsNonlinearMipFeasible.initDist_dotProduct_eq_scenarioRecourse`,
  `IsNonlinearMipFeasible.bilevelObj_eq_designObjective`,
  `IsNonlinearMipFeasible.eq_optValue_of_initDist_pos`, `isNonlinearMipFeasible_optWitness`,
  `isNonlinearMipOptimal_iff_isDesignOptimal`, `isDesignOptimal_iff_exists_isNonlinearMipOptimal`,
  `isBilevelOptimal_iff_exists_isNonlinearMipOptimal_optValue`,
  `exists_isBilevelOptimal_iff_exists_isNonlinearMipOptimal`,
  `nonlinearMipObj_image_eq_designObjective_image`, `sInf_nonlinearMipObj_eq_sInf_designObjective`.
- **Big-$M$ sufficiency & optimality**: `MdpDesignProgram.isMipReformFeasible_optWitness`,
  `isMipReformFeasible_optWitness_of_costBounds`, `isMipReformFeasible_optWitness_of_nonneg`,
  `isMipReformFeasible_optWitness_of_stateMaxOutcomeBound_of_nonneg`,
  `isMipReformFeasible_optWitness_of_stateMaxOutcomeBound_of_nonneg_of_bddAbove`,
  `isMipReformFeasible_optWitness_of_stateMinMaxOutcomeBound`,
  `isMipReformOptimal_iff_isDesignOptimal_of_stateBounds`, `isMipReformOptimal_iff_isDesignOptimal`,
  `isMipReformOptimal_iff_isDesignOptimal_of_nonneg`,
  `isMipReformOptimal_iff_isDesignOptimal_of_stateMaxOutcomeBound_of_nonneg`,
  `isMipReformOptimal_iff_isDesignOptimal_of_stateMaxOutcomeBound_of_nonneg_of_bddAbove`,
  `isMipReformOptimal_iff_isDesignOptimal_of_stateMinMaxOutcomeBound`,
  `isDesignOptimal_iff_exists_isMipReformOptimal`, `mipReformObj_image_eq_designObjective_image`,
  `sInf_mipReformObj_eq_sInf_designObjective`.
- **Statement discrepancies**: `Papers.arxiv_2304_03765.exists_swappedDualFlow_mip_invalid`,
  `Papers.arxiv_2304_03765.exists_wellFormed_mipReform_infeasible_of_paperBigM`.

## Formalization Notes

1. Line 322 (`\eqref{eqn:mip_reform}`) writes `\gamma_{a,j,k}` instead of `\gamma_{j,a,k}`,
   ill-typed for `\mathcal{S}^k \neq \mathcal{A}^k` and invalid for `\mathcal{S}^k = \mathcal{A}^k`
   (`exists_swappedDualFlow_mip_invalid`).
2. Line 353 (`M'_{s,k}` and `M'_k = t^k / (1 - \lambda_k)`) requires nonnegative immediate costs
   (`isMipReformOptimal_iff_isDesignOptimal_of_stateMaxOutcomeBound_of_nonneg`,
   `isMipReformOptimal_iff_isDesignOptimal_of_stateMaxOutcomeBound_of_nonneg_of_bddAbove`,
   `isMipReformOptimal_iff_isDesignOptimal_of_nonneg`) and can render `\eqref{eqn:mip_reform}`
   infeasible under negative immediate costs
   (`exists_wellFormed_mipReform_infeasible_of_paperBigM`); under signed costs,
   `M'_{s,k} = stateMaxOutcomeBound k s - stateMinOutcomeBound k s`
   (`isMipReformOptimal_iff_isDesignOptimal_of_stateMinMaxOutcomeBound`) and
   `(cMax k - cMin k) / (1 - \lambda_k)` (`isMipReformOptimal_iff_isDesignOptimal`) suffice.
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

namespace MdpDesignProgram

/-! ### 1. Nonlinear and Linearized Big-$M$ Single-Level MIP Formulations -/

section MipDefs

variable {M N K : Type*} {S A : K → Type*} [Fintype N] [∀ k, Fintype (S k)]
variable (P : MdpDesignProgram M N K S A)

/-- Objective `cᵀ x + ∑ k, q_k (α^k)ᵀ v^k` of `\eqref{eqn:mip_reform}`. -/
def mipReformObj [Fintype K] (x : N → ℝ) (v : ∀ k, S k → ℝ) : ℝ :=
  P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ v k)
/-- Definitional formula for `mipReformObj`. -/
lemma mipReformObj_def [Fintype K] : P.mipReformObj =
    fun x v ↦ P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ v k) := by rfl
/-- Pointwise evaluation of `mipReformObj` at `(x, v)`. -/
@[simp, grind =]
lemma mipReformObj_apply [Fintype K] (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.mipReformObj x v = P.designCost ⬝ᵥ x + ∑ k, P.scenarioProb k * (P.initDist k ⬝ᵥ v k) := by rfl
/-- Coincidence of `mipReformObj` with the multi-follower bilevel objective `bilevelObj`. -/
lemma mipReformObj_eq_bilevelObj [Fintype K] (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.mipReformObj x v = P.bilevelObj x v := by
  rw [mipReformObj_apply, bilevelObj_apply]

section WithActionFintype

variable [∀ k, Fintype (A k)]

/-- Feasibility predicate for the nonlinear complementary-slackness single-level MIP. -/
def IsNonlinearMipFeasible (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) : Prop :=
  P.IsDesignFeasible x ∧ (∀ k, P.IsBellmanLPFeasible k x (v k)) ∧
    (∀ k, P.IsDualMdpLPFeasible k (fun s ↦ P.scenarioProb k * P.initDist k s) (γ k)) ∧
    ∀ k s a, γ k (s, a) *
      (P.immediateCost k s a x + P.discount k * ∑ j, P.transition k s a j * v k j - v k s) = 0
/-- Definitional formula for `IsNonlinearMipFeasible`. -/
lemma isNonlinearMipFeasible_def (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) :
    P.IsNonlinearMipFeasible x v γ = (P.IsDesignFeasible x ∧
      (∀ k, P.IsBellmanLPFeasible k x (v k)) ∧
      (∀ k, P.IsDualMdpLPFeasible k (fun s ↦ P.scenarioProb k * P.initDist k s) (γ k)) ∧
      ∀ k s a, γ k (s, a) * (P.immediateCost k s a x +
        P.discount k * ∑ j, P.transition k s a j * v k j - v k s) = 0) := by rfl
/-- Characterization of `IsNonlinearMipFeasible`. -/
@[simp, grind =]
lemma isNonlinearMipFeasible_iff (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) :
    P.IsNonlinearMipFeasible x v γ ↔ P.IsDesignFeasible x ∧
      (∀ k, P.IsBellmanLPFeasible k x (v k)) ∧
      (∀ k, P.IsDualMdpLPFeasible k (fun s ↦ P.scenarioProb k * P.initDist k s) (γ k)) ∧
      ∀ k s a, γ k (s, a) * (P.immediateCost k s a x +
        P.discount k * ∑ j, P.transition k s a j * v k j - v k s) = 0 := Iff.rfl

/-- Feasible set of the nonlinear complementary-slackness single-level MIP. -/
def nonlinearMipFeasibleSet : Set ((N → ℝ) × (∀ k, S k → ℝ) × (∀ k, S k × A k → ℝ)) :=
  {p | P.IsNonlinearMipFeasible p.1 p.2.1 p.2.2}
/-- Definitional formula for `nonlinearMipFeasibleSet`. -/
lemma nonlinearMipFeasibleSet_def :
    P.nonlinearMipFeasibleSet = {p | P.IsNonlinearMipFeasible p.1 p.2.1 p.2.2} := by rfl
/-- Membership characterization for `nonlinearMipFeasibleSet`. -/
@[simp, grind =]
lemma mem_nonlinearMipFeasibleSet_iff (p : (N → ℝ) × (∀ k, S k → ℝ) × (∀ k, S k × A k → ℝ)) :
    p ∈ P.nonlinearMipFeasibleSet ↔ P.IsNonlinearMipFeasible p.1 p.2.1 p.2.2 := Iff.rfl

/-- Global optimality predicate for the nonlinear complementary-slackness single-level MIP. -/
def IsNonlinearMipOptimal [Fintype K] (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) : Prop :=
  P.IsNonlinearMipFeasible x v γ ∧
    IsMinOn (fun p ↦ P.bilevelObj p.1 p.2.1) P.nonlinearMipFeasibleSet (x, v, γ)
/-- Definitional formula for `IsNonlinearMipOptimal`. -/
lemma isNonlinearMipOptimal_def [Fintype K] (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) : P.IsNonlinearMipOptimal x v γ = (P.IsNonlinearMipFeasible x v γ ∧
      IsMinOn (fun p ↦ P.bilevelObj p.1 p.2.1) P.nonlinearMipFeasibleSet (x, v, γ)) := by rfl
/-- Characterization of `IsNonlinearMipOptimal`. -/
@[simp, grind =]
lemma isNonlinearMipOptimal_iff [Fintype K] (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) : P.IsNonlinearMipOptimal x v γ ↔ P.IsNonlinearMipFeasible x v γ ∧
      IsMinOn (fun p ↦ P.bilevelObj p.1 p.2.1) P.nonlinearMipFeasibleSet (x, v, γ) := Iff.rfl

/-- Feasibility predicate for `\eqref{eqn:mip_reform}` with corrected flow index `γ k (j, a)`
and Big-$M$ constants `M, M' : ∀ k, S k → ℝ`. -/
def IsMipReformFeasible (M M' : ∀ k, S k → ℝ) (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) : Prop :=
  P.IsDesignFeasible x ∧ (∀ k, P.IsBellmanLPFeasible k x (v k)) ∧
    (∀ k, P.IsDualMdpLPFeasible k (fun s ↦ P.scenarioProb k * P.initDist k s) (γ k)) ∧
    (∀ k s a, γ k (s, a) ≤ M k s * δ k s a) ∧ (∀ k s a, P.immediateCost k s a x +
      P.discount k * ∑ j, P.transition k s a j * v k j - v k s ≤ M' k s * (1 - δ k s a)) ∧
    ∀ k s a, Optimization.IsBinary (δ k s a)
/-- Definitional formula for `IsMipReformFeasible`. -/
lemma isMipReformFeasible_def (M M' : ∀ k, S k → ℝ) (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformFeasible M M' x v γ δ = (P.IsDesignFeasible x ∧
      (∀ k, P.IsBellmanLPFeasible k x (v k)) ∧
      (∀ k, P.IsDualMdpLPFeasible k (fun s ↦ P.scenarioProb k * P.initDist k s) (γ k)) ∧
      (∀ k s a, γ k (s, a) ≤ M k s * δ k s a) ∧ (∀ k s a, P.immediateCost k s a x +
        P.discount k * ∑ j, P.transition k s a j * v k j - v k s ≤ M' k s * (1 - δ k s a)) ∧
      ∀ k s a, Optimization.IsBinary (δ k s a)) := by rfl
/-- Characterization of `IsMipReformFeasible`. -/
@[simp, grind =]
lemma isMipReformFeasible_iff (M M' : ∀ k, S k → ℝ) (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformFeasible M M' x v γ δ ↔ P.IsDesignFeasible x ∧
      (∀ k, P.IsBellmanLPFeasible k x (v k)) ∧
      (∀ k, P.IsDualMdpLPFeasible k (fun s ↦ P.scenarioProb k * P.initDist k s) (γ k)) ∧
      (∀ k s a, γ k (s, a) ≤ M k s * δ k s a) ∧ (∀ k s a, P.immediateCost k s a x +
        P.discount k * ∑ j, P.transition k s a j * v k j - v k s ≤ M' k s * (1 - δ k s a)) ∧
      ∀ k s a, Optimization.IsBinary (δ k s a) := Iff.rfl

/-- Big-$M$ upper-linearization characterization of `IsMipReformFeasible` via
`Optimization.BigMUpper`. -/
theorem isMipReformFeasible_iff_bigMUpper (M M' : ∀ k, S k → ℝ) (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformFeasible M M' x v γ δ ↔ P.IsDesignFeasible x ∧
      (∀ k, P.IsBellmanLPFeasible k x (v k)) ∧
      (∀ k, P.IsDualMdpLPFeasible k (fun s ↦ P.scenarioProb k * P.initDist k s) (γ k)) ∧
      (∀ k s a, Optimization.BigMUpper (γ k (s, a)) 0 (M k s) (1 - δ k s a)) ∧
      (∀ k s a, Optimization.BigMUpper (P.immediateCost k s a x +
        P.discount k * ∑ j, P.transition k s a j * v k j - v k s) 0 (M' k s) (δ k s a)) ∧
      ∀ k s a, Optimization.IsBinary (δ k s a) := by
  rw [isMipReformFeasible_iff]
  simp only [Optimization.bigMUpper_iff, sub_sub_cancel, sub_nonpos]

/-- Feasible region of the linearized single-level Big-$M$ MIP reformulation. -/
def mipReformFeasibleSet (M M' : ∀ k, S k → ℝ) :
    Set ((N → ℝ) × (∀ k, S k → ℝ) × (∀ k, S k × A k → ℝ) × (∀ k, S k → A k → ℝ)) :=
  {p | P.IsMipReformFeasible M M' p.1 p.2.1 p.2.2.1 p.2.2.2}
/-- Definitional formula for `mipReformFeasibleSet`. -/
lemma mipReformFeasibleSet_def (M M' : ∀ k, S k → ℝ) :
    P.mipReformFeasibleSet M M' = {p | P.IsMipReformFeasible M M' p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  rfl
/-- Membership characterization for `mipReformFeasibleSet`. -/
@[simp, grind =]
lemma mem_mipReformFeasibleSet_iff (M M' : ∀ k, S k → ℝ)
    (p : (N → ℝ) × (∀ k, S k → ℝ) × (∀ k, S k × A k → ℝ) × (∀ k, S k → A k → ℝ)) :
    p ∈ P.mipReformFeasibleSet M M' ↔ P.IsMipReformFeasible M M' p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Iff.rfl

/-- Global optimality predicate for the linearized single-level Big-$M$ MIP reformulation. -/
def IsMipReformOptimal [Fintype K] (M M' : ∀ k, S k → ℝ) (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) : Prop :=
  P.IsMipReformFeasible M M' x v γ δ ∧
    IsMinOn (fun p ↦ P.mipReformObj p.1 p.2.1) (P.mipReformFeasibleSet M M') (x, v, γ, δ)
/-- Definitional formula for `IsMipReformOptimal`. -/
lemma isMipReformOptimal_def [Fintype K] (M M' : ∀ k, S k → ℝ) (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformOptimal M M' x v γ δ = (P.IsMipReformFeasible M M' x v γ δ ∧
      IsMinOn (fun p ↦ P.mipReformObj p.1 p.2.1) (P.mipReformFeasibleSet M M') (x, v, γ, δ)) := by
        rfl
/-- Characterization of `IsMipReformOptimal`. -/
@[simp, grind =]
lemma isMipReformOptimal_iff [Fintype K] (M M' : ∀ k, S k → ℝ) (x : N → ℝ) (v : ∀ k, S k → ℝ)
    (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformOptimal M M' x v γ δ ↔ P.IsMipReformFeasible M M' x v γ δ ∧
      IsMinOn (fun p ↦ P.mipReformObj p.1 p.2.1) (P.mipReformFeasibleSet M M') (x, v, γ, δ) :=
        Iff.rfl

end WithActionFintype

end MipDefs

/-! ### 2. Forward Soundness and Nonlinear MIP Equivalences -/

section ForwardSoundnessAndNonlinear

variable {M N K : Type*} {S A : K → Type*} [Fintype N] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]

/-- Unconditional complementary slackness for the Big-$M$ MIP: `0 < γ k (s, a)` forces
`δ k s a = 1` and binds the Bellman inequality at `(k, s, a)` with zero hypotheses on `M, M'`. -/
theorem IsMipReformFeasible.complementary_slackness {P : MdpDesignProgram M N K S A}
    {M_b M'_b : ∀ k, S k → ℝ} {x : N → ℝ} {v : ∀ k, S k → ℝ} {γ : ∀ k, S k × A k → ℝ}
    {δ : ∀ k, S k → A k → ℝ} (h : P.IsMipReformFeasible M_b M'_b x v γ δ)
    {k : K} {s : S k} {a : A k} (hpos : 0 < γ k (s, a)) :
    δ k s a = 1 ∧
      v k s = P.immediateCost k s a x + P.discount k * ∑ j, P.transition k s a j * v k j := by
  obtain ⟨_, hv, _, hγM, hslackM', hbin⟩ := (isMipReformFeasible_def P M_b M'_b x v γ δ).mp h
  have hδ1 : δ k s a = 1 := (hbin k s a).eq_one_of_ne_zero fun hδ0 ↦ by
    have hle := hγM k s a; rw [hδ0, mul_zero] at hle; linarith
  have hslack := hslackM' k s a; rw [hδ1, sub_self, mul_zero] at hslack
  have hbell := ((isBellmanLPFeasible_iff P k x (v k)).mp (hv k)) s a
  rw [← P.immediateCost_apply] at hbell; exact ⟨hδ1, by linarith⟩

/-- Unconditional indicator upper constraint on the dual flow: `1 - δ k s a = 1` forces
`γ k (s, a) ≤ 0`. -/
theorem IsMipReformFeasible.indUpper_flow {P : MdpDesignProgram M N K S A}
    {M_b M'_b : ∀ k, S k → ℝ} {x : N → ℝ} {v : ∀ k, S k → ℝ} {γ : ∀ k, S k × A k → ℝ}
    {δ : ∀ k, S k → A k → ℝ} (h : P.IsMipReformFeasible M_b M'_b x v γ δ)
    (k : K) (s : S k) (a : A k) :
    Optimization.IndUpper (γ k (s, a)) 0 (1 - δ k s a) := by
  obtain ⟨_, _, _, hbigM, _, hbin⟩ := (P.isMipReformFeasible_iff_bigMUpper M_b M'_b x v γ δ).mp h
  have hMeff : γ k (s, a) - 0 ≤ max (M_b k s) (γ k (s, a)) := by
    rw [sub_zero]; exact le_max_right _ _
  refine (Optimization.bigMUpper_iff_indUpper (hbin k s a).one_sub hMeff).mp ?_
  rcases hbin k s a with h0 | h1
  · have hb := hbigM k s a
    rw [Optimization.bigMUpper_iff, sub_sub_cancel, h0, mul_zero] at hb ⊢
    exact hb
  · rw [Optimization.bigMUpper_iff, sub_sub_cancel, h1, mul_one]
    exact sub_nonpos.mpr (le_max_right _ _)

/-- Unconditional indicator upper constraint on the Bellman slack: `δ k s a = 1` forces
`immediateCost + λ ∑ p v - v ≤ 0`. -/
theorem IsMipReformFeasible.indUpper_slack {P : MdpDesignProgram M N K S A}
    {M_b M'_b : ∀ k, S k → ℝ} {x : N → ℝ} {v : ∀ k, S k → ℝ} {γ : ∀ k, S k × A k → ℝ}
    {δ : ∀ k, S k → A k → ℝ} (h : P.IsMipReformFeasible M_b M'_b x v γ δ)
    (k : K) (s : S k) (a : A k) :
    Optimization.IndUpper (P.immediateCost k s a x +
      P.discount k * ∑ j, P.transition k s a j * v k j - v k s) 0 (δ k s a) := by
  obtain ⟨_, _, _, _, hbigM, hbin⟩ := (P.isMipReformFeasible_iff_bigMUpper M_b M'_b x v γ δ).mp h
  set slack := P.immediateCost k s a x +
    P.discount k * ∑ j, P.transition k s a j * v k j - v k s
  have hMeff : slack - 0 ≤ max (M'_b k s) slack := by
    rw [sub_zero]; exact le_max_right _ _
  refine (Optimization.bigMUpper_iff_indUpper (hbin k s a) hMeff).mp ?_
  rcases hbin k s a with h0 | h1
  · simp only [Optimization.bigMUpper_iff, h0, sub_zero, mul_one]
    exact sub_nonpos.mpr (le_max_right _ _)
  · have hb := hbigM k s a
    simp only [Optimization.bigMUpper_iff, h1, sub_self, mul_zero] at hb ⊢
    exact hb

/-- Unconditional forward soundness: every Big-$M$ MIP-feasible tuple `(x, v, γ, δ)` projects
to a nonlinear MIP-feasible tuple `(x, v, γ)` without lower-bound hypotheses on `M, M'`. -/
theorem IsMipReformFeasible.isNonlinearMipFeasible {P : MdpDesignProgram M N K S A}
    {M_b M'_b : ∀ k, S k → ℝ} {x : N → ℝ} {v : ∀ k, S k → ℝ} {γ : ∀ k, S k × A k → ℝ}
    {δ : ∀ k, S k → A k → ℝ} (h : P.IsMipReformFeasible M_b M'_b x v γ δ) :
    P.IsNonlinearMipFeasible x v γ := by
  obtain ⟨hx, hv, hγ, _, _, _⟩ := (isMipReformFeasible_def P M_b M'_b x v γ δ).mp h
  refine ⟨hx, hv, hγ, fun k s a ↦ ?_⟩
  rcases ((isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P k _ (γ k)).mp
      (hγ k)).nonneg s a |>.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · rw [← (h.complementary_slackness hpos).2, sub_self, mul_zero]

section WithWellFormed

variable [Fintype M] [Fintype K] [∀ k, Nonempty (A k)]

/-- Any nonlinear MIP-feasible tuple `(x, v, γ)` of a well-formed program attains exact scenario
recourse `P.initDist k ⬝ᵥ v k = P.scenarioRecourse k x`. -/
theorem IsNonlinearMipFeasible.initDist_dotProduct_eq_scenarioRecourse
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) {x : N → ℝ} {v : ∀ k, S k → ℝ}
    {γ : ∀ k, S k × A k → ℝ} (h : P.IsNonlinearMipFeasible x v γ) (k : K) :
    P.initDist k ⬝ᵥ v k = P.scenarioRecourse k x := by
  obtain ⟨_, hv, hγ, hcs⟩ := (isNonlinearMipFeasible_def P x v γ).mp h
  have hcs_eq := (dualLP_complementary_slackness_iff (hv k) (hγ k)).mpr fun s a hpos ↦ by
    linarith [(mul_eq_zero.mp (hcs k s a)).resolve_left hpos.ne']
  have hle_primal : ∑ s, (P.scenarioProb k * P.initDist k s) * v k s ≤
      ∑ s, (P.scenarioProb k * P.initDist k s) * P.optValue k x s := Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (P.le_optValue_of_isBellmanLPFeasible hP k x (hv k) s)
      (mul_nonneg (hP.scenarioProb_nonneg k) (hP.initDist_nonneg k s))
  have hle_dual := dualLP_weak_duality (P.isBellmanLPFeasible_optValue hP k x) (hγ k)
  rw [scenarioRecourse_eq_sum]; refine mul_left_cancel₀ (hP.scenarioProb_pos k).ne' ?_
  rw [Finset.mul_sum]; simpa only [dotProduct, Finset.mul_sum, mul_assoc] using
    le_antisymm hle_primal (hle_dual.trans hcs_eq.symm.le)

/-- On any nonlinear MIP-feasible tuple `(x, v, γ)`, `P.bilevelObj x v = P.designObjective x`. -/
theorem IsNonlinearMipFeasible.bilevelObj_eq_designObjective {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {x : N → ℝ} {v : ∀ k, S k → ℝ} {γ : ∀ k, S k × A k → ℝ}
    (h : P.IsNonlinearMipFeasible x v γ) : P.bilevelObj x v = P.designObjective x := by
  rw [bilevelObj_apply, designObjective_apply]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [h.initDist_dotProduct_eq_scenarioRecourse hP k, scenarioRecourse_apply])

/-- At every state `s` with `0 < P.initDist k s`, any nonlinear MIP-feasible tuple satisfies
`v k s = P.optValue k x s`. -/
theorem IsNonlinearMipFeasible.eq_optValue_of_initDist_pos {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {x : N → ℝ} {v : ∀ k, S k → ℝ} {γ : ∀ k, S k × A k → ℝ}
    (h : P.IsNonlinearMipFeasible x v γ) {k : K} {s : S k} (hs : 0 < P.initDist k s) :
    v k s = P.optValue k x s := by
  have hle := P.le_optValue_of_isBellmanLPFeasible hP k x
    (((isNonlinearMipFeasible_def P x v γ).mp h).2.1 k)
  have hdiff : ∑ s', P.initDist k s' * (P.optValue k x s' - v k s') = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    change (P.initDist k ⬝ᵥ P.optValue k x) - (P.initDist k ⬝ᵥ v k) = 0
    rw [← scenarioRecourse_apply, h.initDist_dotProduct_eq_scenarioRecourse hP k, sub_self]
  exact (sub_eq_zero.mp (((Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
    mul_nonneg (hP.initDist_nonneg k s') (sub_nonneg.mpr (hle s'))).mp hdiff s
      (Finset.mem_univ s) |> mul_eq_zero.mp).resolve_left hs.ne')).symm

/-- Canonical nonlinear MIP lift `(x, fun k ↦ P.optValue k x, fun k ↦ P.dualLPOptimalFlow k x)`. -/
theorem isNonlinearMipFeasible_optWitness {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    {x : N → ℝ} (hx : P.IsDesignFeasible x) :
    P.IsNonlinearMipFeasible x (fun k ↦ P.optValue k x) (fun k ↦ P.dualLPOptimalFlow k x) := by
  refine ⟨hx, fun k ↦ P.isBellmanLPFeasible_optValue hP k x,
    fun k ↦ P.isDualMdpLPFeasible_dualLPOptimalFlow hP k x, fun k s a ↦ ?_⟩
  have hdual_eq : ∑ s', (P.scenarioProb k * P.initDist k s') * P.optValue k x s' =
      P.dualLPObj k x (P.dualLPOptimalFlow k x) := by
    rw [P.dualLPObj_dualLPOptimalFlow hP k x, scenarioRecourse_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  have hcs := (dualLP_complementary_slackness_iff (P.isBellmanLPFeasible_optValue hP k x)
    (P.isDualMdpLPFeasible_dualLPOptimalFlow hP k x)).mp hdual_eq
  dsimp only
  rcases ((isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P k _ _).mp
      (P.isDualMdpLPFeasible_dualLPOptimalFlow hP k x)).nonneg s a |>.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · rw [← hcs s a hpos, sub_self, mul_zero]

/-- `(x, v, γ)` is nonlinear MIP optimal iff `x` is design-optimal and `(x, v, γ)` is feasible. -/
theorem isNonlinearMipOptimal_iff_isDesignOptimal {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) :
    P.IsNonlinearMipOptimal x v γ ↔ P.IsDesignOptimal x ∧ P.IsNonlinearMipFeasible x v γ := by
  rw [isNonlinearMipOptimal_def, isDesignOptimal_def]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨⟨((isNonlinearMipFeasible_def P x v γ).mp hfeas).1, fun y hy ↦ ?_⟩,
      hfeas⟩, fun ⟨⟨_, hmin⟩, hfeas⟩ ↦ ⟨hfeas, fun p hp ↦ ?_⟩⟩
  · have hy_feas := isNonlinearMipFeasible_optWitness hP
      ((mem_designFeasibleSet_iff_isDesignFeasible P y).mp hy)
    have hle := hmin ((mem_nonlinearMipFeasibleSet_iff P
      (y, fun k ↦ P.optValue k y, fun k ↦ P.dualLPOptimalFlow k y)).mpr hy_feas)
    change P.bilevelObj x v ≤ P.bilevelObj y (fun k ↦ P.optValue k y) at hle
    rwa [hfeas.bilevelObj_eq_designObjective hP, hy_feas.bilevelObj_eq_designObjective hP] at hle
  · have hp_feas := (mem_nonlinearMipFeasibleSet_iff P p).mp hp
    have hle := hmin ((mem_designFeasibleSet_iff_isDesignFeasible P p.1).mpr
      ((isNonlinearMipFeasible_def P p.1 p.2.1 p.2.2).mp hp_feas).1)
    change P.bilevelObj x v ≤ P.bilevelObj p.1 p.2.1
    rwa [hfeas.bilevelObj_eq_designObjective hP, hp_feas.bilevelObj_eq_designObjective hP]

/-- `x` is design-optimal iff there exist `(v, γ)` making `(x, v, γ)` nonlinear MIP optimal. -/
theorem isDesignOptimal_iff_exists_isNonlinearMipOptimal {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) : P.IsDesignOptimal x ↔ ∃ v γ, P.IsNonlinearMipOptimal x v γ :=
  ⟨fun hx ↦ ⟨_, _, (isNonlinearMipOptimal_iff_isDesignOptimal hP x _ _).mpr
      ⟨hx, isNonlinearMipFeasible_optWitness hP ((isDesignOptimal_def P x).mp hx).1⟩⟩,
    fun ⟨v, γ, hopt⟩ ↦ ((isNonlinearMipOptimal_iff_isDesignOptimal hP x v γ).mp hopt).1⟩
/-- Equivalence between multi-follower bilevel optimality and nonlinear MIP optimality when
`v k = P.optValue k x`. -/
theorem isBilevelOptimal_iff_exists_isNonlinearMipOptimal_optValue
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) (x : N → ℝ) (v : ∀ k, S k → ℝ) :
    P.IsBilevelOptimal x v ↔
      (∃ γ, P.IsNonlinearMipOptimal x v γ) ∧ ∀ k, v k = P.optValue k x := by
  rw [isBilevelOptimal_iff_isDesignOptimal hP x v]
  refine ⟨fun ⟨hx, hv⟩ ↦ ⟨⟨fun k ↦ P.dualLPOptimalFlow k x, ?_⟩, hv⟩,
    fun ⟨⟨γ, hopt⟩, hv⟩ ↦ ⟨((isNonlinearMipOptimal_iff_isDesignOptimal hP x v γ).mp hopt).1, hv⟩⟩
  rw [funext hv, isNonlinearMipOptimal_iff_isDesignOptimal hP]
  exact ⟨hx, isNonlinearMipFeasible_optWitness hP ((isDesignOptimal_def P x).mp hx).1⟩
/-- Exact equivalence of existential bilevel optimality and existential nonlinear MIP optimality. -/
theorem exists_isBilevelOptimal_iff_exists_isNonlinearMipOptimal {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) (x : N → ℝ) :
    (∃ v, P.IsBilevelOptimal x v) ↔ ∃ v γ, P.IsNonlinearMipOptimal x v γ :=
  (isDesignOptimal_iff_exists_isBilevelOptimal hP x).symm.trans
    (isDesignOptimal_iff_exists_isNonlinearMipOptimal hP x)
/-- Exact image identity between nonlinear MIP objective values and `P.designObjective`. -/
theorem nonlinearMipObj_image_eq_designObjective_image {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) : (fun p ↦ P.bilevelObj p.1 p.2.1) '' P.nonlinearMipFeasibleSet =
      P.designObjective '' P.designFeasibleSet := by
  ext r; simp only [Set.mem_image, mem_nonlinearMipFeasibleSet_iff,
    mem_designFeasibleSet_iff_isDesignFeasible]
  refine ⟨fun ⟨p, hp, hEq⟩ ↦ ⟨p.1, ((isNonlinearMipFeasible_def P p.1 p.2.1 p.2.2).mp hp).1,
      hEq ▸ (hp.bilevelObj_eq_designObjective hP).symm⟩, fun ⟨x, hx, hEq⟩ ↦ ?_⟩
  have hfeas := isNonlinearMipFeasible_optWitness hP hx
  exact ⟨(x, fun k ↦ P.optValue k x, fun k ↦ P.dualLPOptimalFlow k x), hfeas,
    (hfeas.bilevelObj_eq_designObjective hP).trans hEq⟩
/-- Exact equality of optimal values (`sInf`) for the nonlinear MIP and design program. -/
theorem sInf_nonlinearMipObj_eq_sInf_designObjective {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) : sInf ((fun p ↦ P.bilevelObj p.1 p.2.1) '' P.nonlinearMipFeasibleSet) =
      sInf (P.designObjective '' P.designFeasibleSet) :=
  congrArg sInf (nonlinearMipObj_image_eq_designObjective_image hP)

/-- Any Big-$M$ MIP-feasible tuple attains `P.initDist k ⬝ᵥ v k = P.scenarioRecourse k x`. -/
theorem IsMipReformFeasible.initDist_dotProduct_eq_scenarioRecourse
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) {M_b M'_b : ∀ k, S k → ℝ} {x : N → ℝ}
    {v : ∀ k, S k → ℝ} {γ : ∀ k, S k × A k → ℝ} {δ : ∀ k, S k → A k → ℝ}
    (h : P.IsMipReformFeasible M_b M'_b x v γ δ) (k : K) :
    P.initDist k ⬝ᵥ v k = P.scenarioRecourse k x :=
  h.isNonlinearMipFeasible.initDist_dotProduct_eq_scenarioRecourse hP k
/-- On any Big-$M$ MIP-feasible tuple, `P.mipReformObj x v = P.designObjective x`. -/
theorem IsMipReformFeasible.mipReformObj_eq_designObjective {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {M_b M'_b : ∀ k, S k → ℝ} {x : N → ℝ} {v : ∀ k, S k → ℝ}
    {γ : ∀ k, S k × A k → ℝ} {δ : ∀ k, S k → A k → ℝ}
    (h : P.IsMipReformFeasible M_b M'_b x v γ δ) : P.mipReformObj x v = P.designObjective x :=
  (P.mipReformObj_eq_bilevelObj x v).trans
    (h.isNonlinearMipFeasible.bilevelObj_eq_designObjective hP)
/-- At every state `s` with `0 < P.initDist k s`, any Big-$M$ MIP-feasible tuple satisfies
`v k s = P.optValue k x s`. -/
theorem IsMipReformFeasible.eq_optValue_of_initDist_pos {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {M_b M'_b : ∀ k, S k → ℝ} {x : N → ℝ} {v : ∀ k, S k → ℝ}
    {γ : ∀ k, S k × A k → ℝ} {δ : ∀ k, S k → A k → ℝ}
    (h : P.IsMipReformFeasible M_b M'_b x v γ δ) {k : K} {s : S k} (hs : 0 < P.initDist k s) :
    v k s = P.optValue k x s :=
  h.isNonlinearMipFeasible.eq_optValue_of_initDist_pos hP hs

end WithWellFormed
end ForwardSoundnessAndNonlinear

/-! ### 3. Big-$M$ Parameter Sufficiency and Exact Optimality Equivalence -/

section BigMSufficiencyAndEquivalence

variable {M N K : Type*} {S A : K → Type*}
variable [Fintype M] [Fintype N] [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)]
variable [∀ k, Nonempty (A k)]

/-- Core backward sufficiency lift: any feasible `x` lifts to `(x, optValue, γ, δ)` when `M`
dominates `stateMaxVisitBound` and `M'` dominates the Bellman slack of `optValue`. -/
theorem isMipReformFeasible_optWitness {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    {M_b M'_b : ∀ k, S k → ℝ} {x : N → ℝ} (hx : P.IsDesignFeasible x)
    (hM : ∀ k s, P.stateMaxVisitBound k s ≤ M_b k s)
    (hM' : ∀ k s a, P.immediateCost k s a x +
      P.discount k * ∑ j, P.transition k s a j * P.optValue k x j - P.optValue k x s ≤ M'_b k s) :
    ∃ γ δ, P.IsMipReformFeasible M_b M'_b x (fun k ↦ P.optValue k x) γ δ := by
  classical
  let dStar : ∀ k, S k → A k := fun k ↦ ProbabilityTheory.mdpGreedyRule
    (P.transition k) (fun s a ↦ P.immediateCost k s a x) (P.discount k)
  let δ : ∀ k, S k → A k → ℝ := fun k s a ↦ if a = dStar k s then 1 else 0
  refine ⟨fun k ↦ P.dualLPOptimalFlow k x, δ, hx, fun k ↦ P.isBellmanLPFeasible_optValue hP k x,
    fun k ↦ P.isDualMdpLPFeasible_dualLPOptimalFlow hP k x, fun k s a ↦ ?_, fun k s a ↦ ?_,
    fun k s a ↦ Optimization.isBinary_ite _⟩
  · by_cases ha : a = dStar k s
    · have hδ : δ k s a = 1 := by simp [δ, ha]
      rw [hδ, mul_one]
      exact ((P.isDualMdpLPFeasible_dualLPOptimalFlow hP k x).le_stateMaxVisitBound hP s a).trans
        (hM k s)
    · have hδ : δ k s a = 0 := by simp [δ, ha]
      rw [hδ, mul_zero]; exact (P.dualLPOptimalFlow_apply_of_ne k x ha).le
  · by_cases ha : a = dStar k s
    · dsimp only [δ]; simp only [ha, ↓reduceIte, sub_self, mul_zero]
      have hfp := congr_fun (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
        (hP.transition_kernel k) (fun s' a' ↦ P.immediateCost k s' a' x) (hP.discount_nonneg k)
        (hP.discount_lt_one k)
        (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix (dStar k))) s
      rw [ProbabilityTheory.mdpPolicyBellmanOp_apply,
        ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix,
        ProbabilityTheory.mdpPolicyValue_mdpGreedyRule (hP.transition_kernel k) _
          (hP.discount_nonneg k) (hP.discount_lt_one k)] at hfp
      simp only [ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hfp
      rw [optValue_def, hfp, sub_self]
    · dsimp only [δ]; simp only [ha, ↓reduceIte, sub_zero, mul_one]; exact hM' k s a

/-- Signed cost sufficiency: `M ≥ stateMaxVisitBound` and `M' ≥ (cMax - cMin) / (1 - λ_k)`. -/
theorem isMipReformFeasible_optWitness_of_costBounds {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {M_b M'_b : ∀ k, S k → ℝ} {cMin cMax : K → ℝ} {x : N → ℝ}
    (hx : P.IsDesignFeasible x)
    (hc : ∀ k s a, cMin k ≤ P.immediateCost k s a x ∧ P.immediateCost k s a x ≤ cMax k)
    (hM : ∀ k s, P.stateMaxVisitBound k s ≤ M_b k s)
    (hM' : ∀ k s, (cMax k - cMin k) / (1 - P.discount k) ≤ M'_b k s) :
    ∃ γ δ, P.IsMipReformFeasible M_b M'_b x (fun k ↦ P.optValue k x) γ δ :=
  isMipReformFeasible_optWitness hP hx hM fun k s a ↦
    (bellmanSlack_optValue_le_of_costBounds hP k (hc k) s a).trans (hM' k s)
/-- Nonnegative cost sufficiency with `M_k = 1 / (1 - λ_k)` and `M'_k = t^k / (1 - λ_k)`. -/
theorem isMipReformFeasible_optWitness_of_nonneg {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {tMax : K → ℝ} {x : N → ℝ} (hx : P.IsDesignFeasible x)
    (hc : ∀ k s a, 0 ≤ P.immediateCost k s a x ∧ P.immediateCost k s a x ≤ tMax k) :
    ∃ γ δ, P.IsMipReformFeasible (fun k _ ↦ 1 / (1 - P.discount k))
      (fun k _ ↦ tMax k / (1 - P.discount k)) x (fun k ↦ P.optValue k x) γ δ :=
  isMipReformFeasible_optWitness_of_costBounds hP hx hc
    (fun k s ↦ stateMaxVisitBound_le_one_div_one_sub hP k s) (fun _ _ ↦ by rw [sub_zero])
/-- Nonnegative cost sufficiency with state-dependent Big-$M$ bounds `M_{s,k} = stateMaxVisitBound`
and `M'_{s,k} = stateMaxOutcomeBound` (Section 2.2, line 353). -/
theorem isMipReformFeasible_optWitness_of_stateMaxOutcomeBound_of_nonneg
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) {tMax : K → ℝ}
    (hc : ∀ x ∈ P.designFeasibleSet, ∀ k s a,
      0 ≤ P.immediateCost k s a x ∧ P.immediateCost k s a x ≤ tMax k)
    {x : N → ℝ} (hx : P.IsDesignFeasible x) :
    ∃ γ δ, P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k) (fun k ↦ P.stateMaxOutcomeBound k)
      x (fun k ↦ P.optValue k x) γ δ := by
  have hxmem : x ∈ P.designFeasibleSet := (mem_designFeasibleSet_iff_isDesignFeasible P x).mpr hx
  exact isMipReformFeasible_optWitness hP hx (fun _ _ ↦ le_rfl) fun k s a ↦
    bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg hP k hxmem
      (fun s' a' ↦ (hc x hxmem k s' a').1) s a
      (bddAbove_image_policyValue_of_costBounds hP k (fun y hy s' a' ↦ (hc y hy k s' a').2) s)
/-- Nonnegative cost sufficiency with state-dependent Big-$M$ bounds `M_{s,k} = stateMaxVisitBound`
and `M'_{s,k} = stateMaxOutcomeBound` assuming only `BddAbove` of policy values (Section 2.2,
line 353). -/
theorem isMipReformFeasible_optWitness_of_stateMaxOutcomeBound_of_nonneg_of_bddAbove
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (hnn : ∀ y ∈ P.designFeasibleSet, ∀ k s a, 0 ≤ P.immediateCost k s a y)
    (hbdd : ∀ k s, BddAbove ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ)))
    {x : N → ℝ} (hx : P.IsDesignFeasible x) :
    ∃ γ δ, P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k) (fun k ↦ P.stateMaxOutcomeBound k)
      x (fun k ↦ P.optValue k x) γ δ := by
  have hxmem : x ∈ P.designFeasibleSet := (mem_designFeasibleSet_iff_isDesignFeasible P x).mpr hx
  exact isMipReformFeasible_optWitness hP hx (fun _ _ ↦ le_rfl) fun k s a ↦
    bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg_of_bddAbove hP k hxmem
      (fun y hy s' a' ↦ hnn y hy k s' a') s a (hbdd k s)
/-- Signed cost sufficiency with state-dependent Big-$M$ bounds `M_{s,k} = stateMaxVisitBound`
and `M'_{s,k} = stateMaxOutcomeBound - stateMinOutcomeBound`. -/
theorem isMipReformFeasible_optWitness_of_stateMinMaxOutcomeBound
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (hbddAbove : ∀ k s, BddAbove ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ)))
    (hbddBelow : ∀ k s, BddBelow ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ)))
    {x : N → ℝ} (hx : P.IsDesignFeasible x) :
    ∃ γ δ, P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k)
      (fun k s ↦ P.stateMaxOutcomeBound k s - P.stateMinOutcomeBound k s)
      x (fun k ↦ P.optValue k x) γ δ := by
  have hxmem : x ∈ P.designFeasibleSet := (mem_designFeasibleSet_iff_isDesignFeasible P x).mpr hx
  exact isMipReformFeasible_optWitness hP hx (fun _ _ ↦ le_rfl) fun k s a ↦
    bellmanSlack_optValue_le_stateMaxOutcomeBound_sub_stateMinOutcomeBound hP k hxmem s a
      (hbddAbove k s) (hbddBelow k s)
/-- Exact MIP-to-design optimality equivalence under state-dependent Big-$M$ bounds. -/
theorem isMipReformOptimal_iff_isDesignOptimal_of_stateBounds {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {M_b M'_b : ∀ k, S k → ℝ}
    (hM : ∀ k s, P.stateMaxVisitBound k s ≤ M_b k s)
    (hM' : ∀ x ∈ P.designFeasibleSet, ∀ k s a, P.immediateCost k s a x +
      P.discount k * ∑ j, P.transition k s a j * P.optValue k x j - P.optValue k x s ≤ M'_b k s)
    (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformOptimal M_b M'_b x v γ δ ↔
      P.IsDesignOptimal x ∧ P.IsMipReformFeasible M_b M'_b x v γ δ := by
  rw [isMipReformOptimal_def, isDesignOptimal_def]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨⟨((isMipReformFeasible_def P M_b M'_b x v γ δ).mp hfeas).1,
      fun y hy ↦ ?_⟩, hfeas⟩, fun ⟨⟨_, hmin⟩, hfeas⟩ ↦ ⟨hfeas, fun p hp ↦ ?_⟩⟩
  · obtain ⟨γy, δy, hy_feas⟩ := isMipReformFeasible_optWitness hP
      ((mem_designFeasibleSet_iff_isDesignFeasible P y).mp hy) hM (hM' y hy)
    have hle := hmin ((mem_mipReformFeasibleSet_iff P M_b M'_b
      (y, fun k ↦ P.optValue k y, γy, δy)).mpr hy_feas)
    change P.mipReformObj x v ≤ P.mipReformObj y (fun k ↦ P.optValue k y) at hle
    rwa [hfeas.mipReformObj_eq_designObjective hP,
      hy_feas.mipReformObj_eq_designObjective hP] at hle
  · have hp_feas := (mem_mipReformFeasibleSet_iff P M_b M'_b p).mp hp
    have hle := hmin ((mem_designFeasibleSet_iff_isDesignFeasible P p.1).mpr
      ((isMipReformFeasible_def P M_b M'_b p.1 p.2.1 p.2.2.1 p.2.2.2).mp hp_feas).1)
    change P.mipReformObj x v ≤ P.mipReformObj p.1 p.2.1
    rwa [hfeas.mipReformObj_eq_designObjective hP, hp_feas.mipReformObj_eq_designObjective hP]
/-- Exact MIP-to-design optimality equivalence under signed costs `[cMin, cMax]`. -/
theorem isMipReformOptimal_iff_isDesignOptimal {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {M_b M'_b : ∀ k, S k → ℝ} {cMin cMax : K → ℝ}
    (hc : ∀ x ∈ P.designFeasibleSet, ∀ k s a,
      cMin k ≤ P.immediateCost k s a x ∧ P.immediateCost k s a x ≤ cMax k)
    (hM : ∀ k s, P.stateMaxVisitBound k s ≤ M_b k s)
    (hM' : ∀ k s, (cMax k - cMin k) / (1 - P.discount k) ≤ M'_b k s)
    (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformOptimal M_b M'_b x v γ δ ↔
      P.IsDesignOptimal x ∧ P.IsMipReformFeasible M_b M'_b x v γ δ :=
  isMipReformOptimal_iff_isDesignOptimal_of_stateBounds hP hM
    (fun y hy k s a ↦ (bellmanSlack_optValue_le_of_costBounds hP k (hc y hy k) s a).trans (hM' k s))
    x v γ δ
/-- Exact MIP-to-design optimality equivalence for nonnegative costs `0 ≤ cost ≤ tMax` using
`M_k = 1 / (1 - λ_k)` and `M'_k = t^k / (1 - λ_k)`. -/
theorem isMipReformOptimal_iff_isDesignOptimal_of_nonneg {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {tMax : K → ℝ} (hc : ∀ x ∈ P.designFeasibleSet, ∀ k s a,
      0 ≤ P.immediateCost k s a x ∧ P.immediateCost k s a x ≤ tMax k)
    (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformOptimal (fun k _ ↦ 1 / (1 - P.discount k))
        (fun k _ ↦ tMax k / (1 - P.discount k)) x v γ δ ↔
      P.IsDesignOptimal x ∧ P.IsMipReformFeasible (fun k _ ↦ 1 / (1 - P.discount k))
        (fun k _ ↦ tMax k / (1 - P.discount k)) x v γ δ :=
  isMipReformOptimal_iff_isDesignOptimal hP hc
    (fun k s ↦ stateMaxVisitBound_le_one_div_one_sub hP k s) (fun _ _ ↦ by rw [sub_zero]) x v γ δ
/-- Exact MIP-to-design optimality equivalence for nonnegative costs `0 ≤ cost ≤ tMax` using
state-dependent Big-$M$ parameters `M_{s,k} = P.stateMaxVisitBound k s` and
`M'_{s,k} = P.stateMaxOutcomeBound k s` (Section 2.2, line 353). -/
theorem isMipReformOptimal_iff_isDesignOptimal_of_stateMaxOutcomeBound_of_nonneg
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed) {tMax : K → ℝ}
    (hc : ∀ x ∈ P.designFeasibleSet, ∀ k s a,
      0 ≤ P.immediateCost k s a x ∧ P.immediateCost k s a x ≤ tMax k)
    (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformOptimal (fun k ↦ P.stateMaxVisitBound k) (fun k ↦ P.stateMaxOutcomeBound k)
        x v γ δ ↔ P.IsDesignOptimal x ∧
      P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k) (fun k ↦ P.stateMaxOutcomeBound k)
        x v γ δ :=
  isMipReformOptimal_iff_isDesignOptimal_of_stateBounds hP (fun _ _ ↦ le_rfl)
    (fun y hy k s a ↦ bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg hP k hy
      (fun s' a' ↦ (hc y hy k s' a').1) s a
      (bddAbove_image_policyValue_of_costBounds hP k (fun z hz s' a' ↦ (hc z hz k s' a').2) s))
    x v γ δ
/-- Exact MIP-to-design optimality equivalence for nonnegative costs over `P.designFeasibleSet`
using `M_{s,k} = P.stateMaxVisitBound k s` and `M'_{s,k} = P.stateMaxOutcomeBound k s` under
`BddAbove` (Section 2.2, line 353). -/
theorem isMipReformOptimal_iff_isDesignOptimal_of_stateMaxOutcomeBound_of_nonneg_of_bddAbove
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (hnn : ∀ y ∈ P.designFeasibleSet, ∀ k s a, 0 ≤ P.immediateCost k s a y)
    (hbdd : ∀ k s, BddAbove ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ)))
    (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformOptimal (fun k ↦ P.stateMaxVisitBound k) (fun k ↦ P.stateMaxOutcomeBound k)
        x v γ δ ↔ P.IsDesignOptimal x ∧
      P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k) (fun k ↦ P.stateMaxOutcomeBound k)
        x v γ δ :=
  isMipReformOptimal_iff_isDesignOptimal_of_stateBounds hP (fun _ _ ↦ le_rfl)
    (fun _ hy k s a ↦ bellmanSlack_optValue_le_stateMaxOutcomeBound_of_nonneg_of_bddAbove hP k hy
      (fun z hz s' a' ↦ hnn z hz k s' a') s a (hbdd k s))
    x v γ δ
/-- Exact MIP-to-design optimality equivalence for general signed costs using
`M_{s,k} = P.stateMaxVisitBound k s` and
`M'_{s,k} = P.stateMaxOutcomeBound k s - P.stateMinOutcomeBound k s`. -/
theorem isMipReformOptimal_iff_isDesignOptimal_of_stateMinMaxOutcomeBound
    {P : MdpDesignProgram M N K S A} (hP : P.WellFormed)
    (hbddAbove : ∀ k s, BddAbove ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ)))
    (hbddBelow : ∀ k s, BddBelow ((fun p : (N → ℝ) × (S k → A k) ↦ P.policyValue k p.2 p.1 s) ''
      (P.designFeasibleSet ×ˢ Set.univ)))
    (x : N → ℝ) (v : ∀ k, S k → ℝ) (γ : ∀ k, S k × A k → ℝ) (δ : ∀ k, S k → A k → ℝ) :
    P.IsMipReformOptimal (fun k ↦ P.stateMaxVisitBound k)
        (fun k s ↦ P.stateMaxOutcomeBound k s - P.stateMinOutcomeBound k s) x v γ δ ↔
      P.IsDesignOptimal x ∧ P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k)
        (fun k s ↦ P.stateMaxOutcomeBound k s - P.stateMinOutcomeBound k s) x v γ δ :=
  isMipReformOptimal_iff_isDesignOptimal_of_stateBounds hP (fun _ _ ↦ le_rfl)
    (fun _ hy k s a ↦ bellmanSlack_optValue_le_stateMaxOutcomeBound_sub_stateMinOutcomeBound
      hP k hy s a (hbddAbove k s) (hbddBelow k s))
    x v γ δ
/-- Existential equivalence between design optimality and Big-$M$ MIP optimality. -/
theorem isDesignOptimal_iff_exists_isMipReformOptimal {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {M_b M'_b : ∀ k, S k → ℝ}
    (hM : ∀ k s, P.stateMaxVisitBound k s ≤ M_b k s)
    (hM' : ∀ x ∈ P.designFeasibleSet, ∀ k s a, P.immediateCost k s a x +
      P.discount k * ∑ j, P.transition k s a j * P.optValue k x j - P.optValue k x s ≤ M'_b k s)
    (x : N → ℝ) : P.IsDesignOptimal x ↔ ∃ v γ δ, P.IsMipReformOptimal M_b M'_b x v γ δ := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, _, _, hopt⟩ ↦
    ((isMipReformOptimal_iff_isDesignOptimal_of_stateBounds hP hM hM' x _ _ _).mp hopt).1⟩
  have hx0 := ((isDesignOptimal_def P x).mp hx).1
  obtain ⟨γ, δ, hfeas⟩ := isMipReformFeasible_optWitness hP hx0 hM
    (hM' x ((mem_designFeasibleSet_iff_isDesignFeasible P x).mpr hx0))
  exact ⟨_, γ, δ,
    (isMipReformOptimal_iff_isDesignOptimal_of_stateBounds hP hM hM' x _ γ δ).mpr ⟨hx, hfeas⟩⟩
/-- Exact image identity between Big-$M$ MIP objective values and `P.designObjective`. -/
theorem mipReformObj_image_eq_designObjective_image {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {M_b M'_b : ∀ k, S k → ℝ}
    (hM : ∀ k s, P.stateMaxVisitBound k s ≤ M_b k s)
    (hM' : ∀ x ∈ P.designFeasibleSet, ∀ k s a, P.immediateCost k s a x +
      P.discount k * ∑ j, P.transition k s a j * P.optValue k x j - P.optValue k x s ≤ M'_b k s) :
    (fun p ↦ P.mipReformObj p.1 p.2.1) '' P.mipReformFeasibleSet M_b M'_b =
      P.designObjective '' P.designFeasibleSet := by
  ext r; simp only [Set.mem_image, mem_mipReformFeasibleSet_iff,
    mem_designFeasibleSet_iff_isDesignFeasible]
  refine ⟨fun ⟨p, hp, hEq⟩ ↦ ⟨p.1,
      ((isMipReformFeasible_def P M_b M'_b p.1 p.2.1 p.2.2.1 p.2.2.2).mp hp).1,
      hEq ▸ (hp.mipReformObj_eq_designObjective hP).symm⟩, fun ⟨x, hx, hEq⟩ ↦ ?_⟩
  obtain ⟨γ, δ, hfeas⟩ := isMipReformFeasible_optWitness hP hx hM
    (hM' x ((mem_designFeasibleSet_iff_isDesignFeasible P x).mpr hx))
  exact ⟨(x, fun k ↦ P.optValue k x, γ, δ), hfeas,
    (hfeas.mipReformObj_eq_designObjective hP).trans hEq⟩
/-- Exact equality of optimal values (`sInf`) for the Big-$M$ MIP and design program. -/
theorem sInf_mipReformObj_eq_sInf_designObjective {P : MdpDesignProgram M N K S A}
    (hP : P.WellFormed) {M_b M'_b : ∀ k, S k → ℝ}
    (hM : ∀ k s, P.stateMaxVisitBound k s ≤ M_b k s)
    (hM' : ∀ x ∈ P.designFeasibleSet, ∀ k s a, P.immediateCost k s a x +
      P.discount k * ∑ j, P.transition k s a j * P.optValue k x j - P.optValue k x s ≤ M'_b k s) :
    sInf ((fun p ↦ P.mipReformObj p.1 p.2.1) '' P.mipReformFeasibleSet M_b M'_b) =
      sInf (P.designObjective '' P.designFeasibleSet) :=
  congrArg sInf (mipReformObj_image_eq_designObjective_image hP hM hM')

end BigMSufficiencyAndEquivalence
end MdpDesignProgram

/-! ### 4. Statement Discrepancy Counterexamples -/

section Discrepancies

open MdpDesignProgram

private abbrev discrepancyProgram {S' A' : Type*}
    (transition : Fin 1 → S' → A' → S' → ℝ) (costConst : Fin 1 → S' → A' → ℝ)
    (discount : Fin 1 → ℝ) (initDist : Fin 1 → S' → ℝ) :
    MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ S') (fun _ ↦ A') :=
  { designCost := 0, constraintMat := 0, constraintRhs := 0, feasibleSet := intPoints (Fin 1),
    intIndices := Set.univ, scenarioProb := fun _ ↦ 1, transition := transition,
    costCoeff := 0, costConst := costConst, discount := discount, initDist := initDist }

private lemma isDesignFeasible_discrepancyProgram_zero {S' A' : Type*}
    (transition : Fin 1 → S' → A' → S' → ℝ) (costConst : Fin 1 → S' → A' → ℝ)
    (discount : Fin 1 → ℝ) (initDist : Fin 1 → S' → ℝ) :
    (discrepancyProgram transition costConst discount initDist).IsDesignFeasible 0 :=
  (isDesignFeasible_iff _ _).mpr ⟨by simp, zero_mem_intPoints⟩

private lemma wellFormed_discrepancyProgram {S' A' : Type*} [Fintype S']
    (transition : Fin 1 → S' → A' → S' → ℝ) (costConst : Fin 1 → S' → A' → ℝ)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (initDist : Fin 1 → S' → ℝ)
    (hker : ProbabilityTheory.IsMDPTransitionKernel (transition 0))
    (hinit0 : ∀ s, 0 ≤ initDist 0 s) (hinit1 : ∑ s, initDist 0 s = 1) :
    (discrepancyProgram transition costConst (fun _ ↦ d) initDist).WellFormed :=
  { feasible_subset_mixedInt := fun _ hy j _ ↦ mem_intPoints_iff.mp hy j
    scenarioProb_pos := fun _ ↦ zero_lt_one, sum_scenarioProb_eq_one := by simp
    discount_pos := fun _ ↦ hd0, discount_lt_one := fun _ ↦ hd1
    transition_kernel := fun k ↦ by fin_cases k; exact hker
    initDist_nonneg := fun k s ↦ by fin_cases k; exact hinit0 s
    sum_initDist_eq_one := fun k ↦ by fin_cases k; exact hinit1 }

/-- Statement discrepancy 1 counterexample (`\eqref{eqn:mip_reform}`, line 322): with swapped-index
flow `γ k (a, j)` instead of `γ k (j, a)`, a well-formed MDP design program with costs in `[0, 10]`
and `M_k = 1 / (1 - λ_k)`, `M'_k = 10 / (1 - λ_k)` admits a sub-optimal solution `-1 < 0`. -/
theorem exists_swappedDualFlow_mip_invalid :
    ∃ (P : MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (x : Fin 1 → ℝ) (v : ∀ _ : Fin 1, Fin 2 → ℝ)
      (γ : ∀ _ : Fin 1, Fin 2 × Fin 2 → ℝ) (δ : ∀ _ : Fin 1, Fin 2 → Fin 2 → ℝ),
      P.WellFormed ∧ P.IsDesignFeasible x ∧ P.IsDesignOptimal x ∧
        (∀ k s a, 0 ≤ P.immediateCost k s a x ∧ P.immediateCost k s a x ≤ 10) ∧
        (∀ k, P.IsBellmanLPFeasible k x (v k)) ∧ (∀ k s a, 0 ≤ γ k (s, a)) ∧
        (∀ k s, (∑ a, γ k (s, a)) - P.discount k * ∑ a, ∑ j, γ k (a, j) * P.transition k j a s =
          P.scenarioProb k * P.initDist k s) ∧
        (∀ k s a, γ k (s, a) ≤ (1 / (1 - P.discount k)) * δ k s a) ∧
        (∀ k s a, P.immediateCost k s a x + P.discount k * ∑ j, P.transition k s a j * v k j -
          v k s ≤ (10 / (1 - P.discount k)) * (1 - δ k s a)) ∧
        (∀ k s a, Optimization.IsBinary (δ k s a)) ∧ P.mipReformObj x v < P.designObjective x := by
  let P := discrepancyProgram
    (fun _ (_ : Fin 2) a s' ↦
      if a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0))
    (fun _ (s : Fin 2) (_ : Fin 2) ↦ if s = 0 then 0 else 10) (fun _ ↦ 1 / 2)
    (fun _ (s : Fin 2) ↦ if s = 0 then 1 else 0)
  let x : Fin 1 → ℝ := 0; let v : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ s ↦ if s = 0 then -1 else -2
  let γ : ∀ _ : Fin 1, Fin 2 × Fin 2 → ℝ := fun _ sa ↦ if sa = (0, 1) then 2 else 0
  let δ : ∀ _ : Fin 1, Fin 2 → Fin 2 → ℝ := fun _ s a ↦ if s = 0 ∧ a = 1 then 1 else 0
  have hwf : P.WellFormed := wellFormed_discrepancyProgram _ _ (by norm_num) (by norm_num) _
    (ProbabilityTheory.isMDPTransitionKernel_iff.mpr fun a ↦
      ⟨fun s s' ↦ by fin_cases a <;> fin_cases s <;> fin_cases s' <;> norm_num,
        fun s ↦ by fin_cases a <;> fin_cases s <;> norm_num [Fin.sum_univ_two]⟩)
    (fun s ↦ by fin_cases s <;> norm_num) (by norm_num [Fin.sum_univ_two])
  have hfeas : P.IsDesignFeasible x := isDesignFeasible_discrepancyProgram_zero _ _ _ _
  have hopt : P.optValue 0 x = fun s ↦ if s = 0 then 0 else 10 := by
    rw [optValue_def]
    refine (ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt (hwf.transition_kernel 0) _
      (hwf.discount_nonneg 0) (hwf.discount_lt_one 0) ?_).symm
    ext s; rw [ProbabilityTheory.mdpBellmanValueOp_apply]
    fin_cases s <;> dsimp <;> refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [P, Fin.sum_univ_two]))
      (Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ by
        fin_cases a <;> norm_num [P, immediateCost_apply, Fin.sum_univ_two])
  have hdesOpt : P.IsDesignOptimal x := by
    rw [isDesignOptimal_def]
    refine ⟨hfeas, fun y _ ↦ ?_⟩
    have hx0 : P.designObjective x = 0 := by
      rw [designObjective_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        dotProduct, Fin.sum_univ_two, hopt]
      norm_num [P, x]
    have hy0 : 0 ≤ P.designObjective y := by
      rw [designObjective_apply]
      have hdc : P.designCost ⬝ᵥ y = 0 := by simp [P]
      rw [hdc, zero_add]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hwf.scenarioProb_nonneg k) ?_
      refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (hwf.initDist_nonneg k s) ?_
      refine optValue_nonneg_of_cost_nonneg hwf k (fun s' a' ↦ ?_) s
      fin_cases k; fin_cases s' <;> fin_cases a' <;> norm_num [P, dotProduct]
    exact hx0.le.trans hy0
  refine ⟨P, x, v, γ, δ, hwf, hfeas, hdesOpt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k s a; fin_cases k; fin_cases s <;> fin_cases a <;> norm_num [P, dotProduct]
  · intro k; rw [isBellmanLPFeasible_iff]; intro s a; fin_cases k
    fin_cases s <;> fin_cases a <;> norm_num [P, v, x, dotProduct, Fin.sum_univ_two]
  · intro k s a; fin_cases k; fin_cases s <;> fin_cases a <;> norm_num [γ]
  · intro k s; fin_cases k; fin_cases s <;> norm_num [P, γ, Fin.sum_univ_two]
  · intro k s a; fin_cases k; fin_cases s <;> fin_cases a <;> norm_num [P, γ, δ]
  · intro k s a; fin_cases k; fin_cases s <;> fin_cases a <;>
      norm_num [P, v, δ, x, dotProduct, Fin.sum_univ_two]
  · intro k s a; fin_cases k; fin_cases s <;> fin_cases a <;> simp [δ, Optimization.isBinary_iff]
  · rw [mipReformObj_apply, designObjective_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      dotProduct, Fin.sum_univ_two, hopt]; norm_num [P, x, v]

/-- Statement discrepancy 2 counterexample (line 353): for a well-formed program with negative
immediate costs (`-2` and `2`, so `t^k = 2`), both `M'_{0,0} = P.stateMaxOutcomeBound 0 0` and
`M'_k = t^k / (1 - λ_k)` equal `2 / (1 - P.discount 0) = 8 / 3`, which renders the MIP
infeasible at a design-feasible `x`, whereas both `stateMaxOutcomeBound - stateMinOutcomeBound`
and `(cMax - cMin) / (1 - λ_k) = 16 / 3` are feasible. -/
theorem exists_wellFormed_mipReform_infeasible_of_paperBigM :
    ∃ (P : MdpDesignProgram (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) (fun _ ↦ Fin 2))
      (x : Fin 1 → ℝ), P.WellFormed ∧ P.IsDesignFeasible x ∧
        (∀ y ∈ P.designFeasibleSet, ∀ k s a,
          -2 ≤ P.immediateCost k s a y ∧ P.immediateCost k s a y ≤ 2) ∧
        P.stateMaxOutcomeBound 0 0 = 2 / (1 - P.discount 0) ∧
        (¬ ∃ v γ δ, P.IsMipReformFeasible (fun k _ ↦ 1 / (1 - P.discount k))
          (fun k _ ↦ (2 : ℝ) / (1 - P.discount k)) x v γ δ) ∧
        (¬ ∃ v γ δ, P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k)
          (fun k ↦ P.stateMaxOutcomeBound k) x v γ δ) ∧
        (∃ v γ δ, P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k)
          (fun k s ↦ P.stateMaxOutcomeBound k s - P.stateMinOutcomeBound k s) x v γ δ) ∧
        (∃ v γ δ, P.IsMipReformFeasible (fun k _ ↦ 1 / (1 - P.discount k))
          (fun k _ ↦ (2 - (-2 : ℝ)) / (1 - P.discount k)) x v γ δ) := by
  let P := discrepancyProgram (fun _ (_ : Fin 1) (_ : Fin 2) (_ : Fin 1) ↦ 1)
    (fun _ (_ : Fin 1) a ↦ if a = 0 then -2 else 2) (fun _ ↦ 1 / 4) (fun _ (_ : Fin 1) ↦ 1)
  let x : Fin 1 → ℝ := 0
  have hwf : P.WellFormed := wellFormed_discrepancyProgram _ _ (by norm_num) (by norm_num) _
    (ProbabilityTheory.isMDPTransitionKernel_iff.mpr fun _ ↦ ⟨fun _ _ ↦ zero_le_one, by simp⟩)
    (fun _ ↦ zero_le_one) (by simp)
  have hfeas : P.IsDesignFeasible x := isDesignFeasible_discrepancyProgram_zero _ _ _ _
  have hcost : ∀ a : Fin 2, P.immediateCost 0 0 a x = if a = 0 then -2 else 2 := fun a ↦ by
    fin_cases a <;> norm_num [P, dotProduct]
  have hc : ∀ y ∈ P.designFeasibleSet, ∀ k s a,
      -2 ≤ P.immediateCost k s a y ∧ P.immediateCost k s a y ≤ 2 := fun _ _ k s a ↦ by
    fin_cases k; fin_cases s; fin_cases a <;> norm_num [P, dotProduct]
  have hm' : P.stateMaxOutcomeBound 0 0 = 2 / (1 - P.discount 0) := by
    have hxmem : x ∈ P.designFeasibleSet :=
      (mem_designFeasibleSet_iff_isDesignFeasible P x).mpr hfeas
    refine le_antisymm (stateMaxOutcomeBound_le_div_one_sub hwf 0 ⟨x, hxmem⟩
      (fun y hy s' a' ↦ (hc y hy 0 s' a').2) 0) ?_
    let d₁ : Fin 1 → Fin 2 := fun _ ↦ 1
    have hpol1 : P.policyValue 0 d₁ x 0 = 2 / (1 - P.discount 0) := by
      have hfp := congr_fun (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
        (hwf.transition_kernel 0) (fun s' a' ↦ P.immediateCost 0 s' a' x)
        (hwf.discount_nonneg 0) (hwf.discount_lt_one 0)
        (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d₁)) 0
      simp only [ProbabilityTheory.mdpPolicyBellmanOp_apply,
        ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix,
        ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hfp
      have htr1 : ∑ s' : Fin 1, P.transition 0 0 (d₁ 0) s' * P.policyValue 0 d₁ x s' =
          P.policyValue 0 d₁ x 0 := by simp [P]
      have hd1 : P.discount 0 = 1 / 4 := rfl
      rw [policyValue_def] at htr1 ⊢
      rw [hcost 1, htr1, hd1] at hfp; simp only [one_ne_zero, ↓reduceIte] at hfp; rw [hd1]; linarith
    rw [← hpol1, stateMaxOutcomeBound_apply]
    exact le_csSup (bddAbove_image_policyValue_of_costBounds hwf 0
      (fun y hy s' a' ↦ (hc y hy 0 s' a').2) 0) ⟨(x, d₁), ⟨hxmem, Set.mem_univ _⟩, rfl⟩
  have hbad1 : ¬ ∃ v γ δ, P.IsMipReformFeasible (fun k _ ↦ 1 / (1 - P.discount k))
      (fun k _ ↦ (2 : ℝ) / (1 - P.discount k)) x v γ δ := by
    rintro ⟨v, γ, δ, hmip⟩
    obtain ⟨_, hv, hγ, hγM, hslackM', hbin⟩ := (isMipReformFeasible_def P _ _ x v γ δ).mp hmip
    have htr : ∀ a : Fin 2, ∑ j : Fin 1, P.transition 0 0 a j * v 0 j = v 0 0 := fun _ ↦ by simp [P]
    have hdisc : P.discount 0 = 1 / 4 := rfl
    have hv0 : v 0 0 ≤ -8 / 3 := by
      have hb := ((isBellmanLPFeasible_iff P 0 x (v 0)).mp (hv 0)) 0 0
      simp only [htr, hdisc] at hb; norm_num [P] at hb; linarith
    have hδ1_0 : δ 0 0 1 = 0 := (Optimization.isBinary_iff _).mp (hbin 0 0 1) |>.resolve_right
      fun h1 ↦ by
        have hs := hslackM' 0 0 1; rw [h1, hcost 1, htr 1, hdisc] at hs; norm_num at hs; linarith
    have hγ1_0 : γ 0 (0, 1) = 0 := by
      have hk := (isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow P 0 _ _).mp (hγ 0)
      have hle := hγM 0 0 1; rw [hδ1_0, mul_zero] at hle; exact le_antisymm hle (hk.nonneg 0 1)
    have hγ0_pos : 0 < γ 0 (0, 0) := by
      have hflow := ((isDualMdpLPFeasible_iff P 0 _ _).mp (hγ 0)).2 0
      simp only [P, Fin.sum_univ_two, Fin.sum_univ_one, hγ1_0] at hflow; norm_num at hflow; linarith
    have hv_eq : v 0 0 = -8 / 3 := by
      have hcs := (hmip.complementary_slackness hγ0_pos).2
      rw [hcost 0, htr 0, hdisc] at hcs; norm_num at hcs; linarith
    have hbad := hslackM' 0 0 1; rw [hδ1_0, hcost 1, htr 1, hdisc, hv_eq] at hbad; norm_num at hbad
  have hbad2 : ¬ ∃ v γ δ, P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k)
      (fun k ↦ P.stateMaxOutcomeBound k) x v γ δ := by
    rintro ⟨v, γ, δ, hmip⟩
    obtain ⟨hx', hv, hγ, hγM, hslackM', hbin⟩ := (isMipReformFeasible_def P _ _ x v γ δ).mp hmip
    refine hbad1 ⟨v, γ, δ, (isMipReformFeasible_def P _ _ x v γ δ).mpr ⟨hx', hv, hγ, ?_, ?_, hbin⟩⟩
    · intro k s a
      obtain rfl : k = 0 := Subsingleton.elim _ _
      obtain rfl : s = 0 := Subsingleton.elim _ _
      exact (hγM 0 0 a).trans (mul_le_mul_of_nonneg_right
        (stateMaxVisitBound_le_one_div_one_sub hwf 0 0) (hbin 0 0 a).nonneg)
    · intro k s a
      obtain rfl : k = 0 := Subsingleton.elim _ _
      obtain rfl : s = 0 := Subsingleton.elim _ _
      have hs := hslackM' 0 0 a
      rwa [hm'] at hs
  have hgoodState : ∃ v γ δ, P.IsMipReformFeasible (fun k ↦ P.stateMaxVisitBound k)
      (fun k s ↦ P.stateMaxOutcomeBound k s - P.stateMinOutcomeBound k s) x v γ δ := by
    obtain ⟨γ, δ, hgood'⟩ := isMipReformFeasible_optWitness_of_stateMinMaxOutcomeBound hwf
      (fun k s ↦ bddAbove_image_policyValue_of_costBounds hwf k
        (fun y hy s' a' ↦ (hc y hy k s' a').2) s)
      (fun k s ↦ bddBelow_image_policyValue_of_costBounds hwf k
        (fun y hy s' a' ↦ (hc y hy k s' a').1) s)
      hfeas
    exact ⟨fun k ↦ P.optValue k x, γ, δ, hgood'⟩
  obtain ⟨γ, δ, hgood⟩ := isMipReformFeasible_optWitness_of_costBounds hwf hfeas
    (hc x ((mem_designFeasibleSet_iff_isDesignFeasible P x).mpr hfeas))
    (fun k s ↦ stateMaxVisitBound_le_one_div_one_sub hwf k s) (fun _ _ ↦ le_rfl)
  exact ⟨P, x, hwf, hfeas, hc, hm', hbad1, hbad2, hgoodState, ⟨fun k ↦ P.optValue k x, γ, δ, hgood⟩⟩

end Discrepancies
end Papers.arxiv_2304_03765
