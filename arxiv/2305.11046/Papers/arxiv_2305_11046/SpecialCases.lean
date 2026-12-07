module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, George Orfanides, Tim
   Hoheisel, "Difference of Submodular Minimization via DC Programming", arXiv:2305.11046 (v2),
   https://arxiv.org/abs/2305.11046. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11046.Decomposition
public import PaperLib.InformationTheory.Entropy.ConditionalPolymatroid

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Special Cases of DS Minimization and Applications

Formalization of Appendix F (`appendix-proofs.tex:477-664`) and the Section 5 DS formulations for
speech corpus selection and mutual-information feature selection (`experiments.tex:55-74`) of
El Halabi, Orfanides, and Hoheisel (`arXiv:2305.11046v2`) under standard Lean axioms:

1. **Weak DR-modularity and lattice `(α, β)`-modularity**: definitions, monotonicity and sign
   characterizations of valid parameters, equivalence with `(1, 1)` submodularity, supermodularity,
   and modularity, and the lattice inequalities relating weak DR-submodularity and weak
   DR-supermodularity to `α`-submodularity and `β`-supermodularity.
2. **Approximately submodular minimization**: global approximation guarantees for `ε`-strong local
   minima of `α`-submodular functions (undivided for all `0 < α`, divided for `1 / 2 < α`, with a
   normalized monotone-submodular DS counterexample on `Fin 2` at `α = 1 / 3` and the `α = 1`
   submodular corollary), `ε`-strong local minima of `G - H` with submodular `G` and `β`-weakly
   DR-supermodular `H`, the Halabi–Jegelka greedy supergradient inequality for `β`-weakly
   DR-supermodular `H` on `ℝ_+^E`, and the rounded `(ε, 0)`-criticality guarantee (plus its
   `β = 1` modular-`H` global-optimality corollary).
3. **Approximately supermodular minimization**: promotion of `ε`-local minima of supermodular
   functions to `(ε |E|)`-strong local minima, general `1 / (3 β²)` and symmetric `1 / (2 β)`
   approximation guarantees for non-positive `β`-supermodular functions, and their `β = 1`
   specializations.
4. **Applications and joint non-vacuity**: speech corpus selection (`G` square-root set cover, `H`
   partitioned square-root modular utility with explicit `(1, β)`-weak DR-modularity bound),
   mutual-information feature selection (`G(X) = λ |X| + H(U_X | C)`, `H(X) = H(U_X)`), and a
   concrete `Fin 4` speech corpus instance satisfying all standing DS and weak-DR hypotheses
   simultaneously with `ρ = 1 > 0` and non-constant objective.

## Main declarations

* `Papers.arxiv_2305_11046.IsAlphaWeaklyDRSubmodular`,
  `Papers.arxiv_2305_11046.IsBetaWeaklyDRSupermodular`,
  `Papers.arxiv_2305_11046.IsWeaklyDRModular`, `Papers.arxiv_2305_11046.IsAlphaSubmodular`,
  `Papers.arxiv_2305_11046.IsBetaSupermodular`, `Papers.arxiv_2305_11046.IsApproxModular`.
* `Papers.arxiv_2305_11046.isAlphaWeaklyDRSubmodular_iff_inter_add_union`,
  `Papers.arxiv_2305_11046.IsAlphaWeaklyDRSubmodular.isAlphaSubmodular`,
  `Papers.arxiv_2305_11046.isBetaWeaklyDRSupermodular_iff_inter_add_union`,
  `Papers.arxiv_2305_11046.IsBetaWeaklyDRSupermodular.isBetaSupermodular`.
* `Papers.arxiv_2305_11046.localMinApproxSub_mul_le`,
  `Papers.arxiv_2305_11046.localMinApproxSub_le_div`,
  `Papers.arxiv_2305_11046.exists_alphaSubmodular_counterexample_le_half`,
  `Papers.arxiv_2305_11046.localMinSubmodular_le`.
* `Papers.arxiv_2305_11046.localMinWDRSub_le`,
  `Papers.arxiv_2305_11046.beta_mul_lovaszExtension_le_greedyVec`,
  `Papers.arxiv_2305_11046.localMinWDRSub_weaker_le`,
  `Papers.arxiv_2305_11046.localMinModularH_critical_le`.
* `Papers.arxiv_2305_11046.isEpsStrongLocalMin_of_supermodular`,
  `Papers.arxiv_2305_11046.localMinBetaSupermodular_min_le`,
  `Papers.arxiv_2305_11046.localMinBetaSupermodular_symm_le`,
  `Papers.arxiv_2305_11046.localMinSupermodular_corollaries`.
* `Papers.arxiv_2305_11046.speechG`, `Papers.arxiv_2305_11046.speechH`,
  `Papers.arxiv_2305_11046.speechF`, `Papers.arxiv_2305_11046.isPolymatroidFn_speechG`,
  `Papers.arxiv_2305_11046.isPolymatroidFn_speechH`,
  `Papers.arxiv_2305_11046.isWeaklyDRModular_speechH`,
  `Papers.arxiv_2305_11046.featureG`, `Papers.arxiv_2305_11046.featureH`,
  `Papers.arxiv_2305_11046.featureF`, `Papers.arxiv_2305_11046.isPolymatroidFn_featureG`,
  `Papers.arxiv_2305_11046.isPolymatroidFn_featureH`,
  `Papers.arxiv_2305_11046.featureG_sub_featureH`,
  `Papers.arxiv_2305_11046.speech_corpus_joint_nonvacuity_fin_four`.

## Source correspondence

Formalizes Appendix F (`appendix-proofs.tex:477-664`) and Section 5 (`experiments.tex:55-74`) of
El Halabi–Orfanides–Hoheisel (`arXiv:2305.11046v2`):

* `appendix-proofs.tex` (`\label{def:WDR}`, lines 485–505):
  `IsAlphaWeaklyDRSubmodular`, `IsBetaWeaklyDRSupermodular`, `IsWeaklyDRModular`,
  `IsAlphaSubmodular`, `IsBetaSupermodular`, `IsApproxModular`, parameter-range and `(1, 1)`
  equivalence theorems.
* `appendix-proofs.tex` (`\label{prop:WDR-WSub}`,
  lines 508–540): `isAlphaWeaklyDRSubmodular_iff_inter_add_union`,
  `IsAlphaWeaklyDRSubmodular.isAlphaSubmodular`,
  `isBetaWeaklyDRSupermodular_iff_inter_add_union`,
  `IsBetaWeaklyDRSupermodular.isBetaSupermodular`.
* `appendix-proofs.tex` (`\label{prop:localMinApproxSub}`, lines 555–566):
  `localMinApproxSub_mul_le`, `localMinApproxSub_le_div`,
  `exists_alphaSubmodular_counterexample_le_half`, `localMinSubmodular_le`.
* `appendix-proofs.tex` (`\label{prop:localMinWDRSub}`, lines 569–607): `localMinWDRSub_le`,
  `beta_mul_lovaszExtension_le_greedyVec`, `localMinWDRSub_weaker_le`,
  `localMinModularH_critical_le`.
* `appendix-proofs.tex` (`\label{prop:localMinStrong}`,
  lines 621–659): `isEpsStrongLocalMin_of_supermodular`, `localMinBetaSupermodular_min_le`,
  `localMinBetaSupermodular_symm_le`, `localMinSupermodular_corollaries`.
* `experiments.tex` (lines 55–74): `speechG`, `speechH`, `speechF`, `isPolymatroidFn_speechG`,
  `isPolymatroidFn_speechH`, `isWeaklyDRModular_speechH`, `featureG`, `featureH`, `featureF`,
  `isPolymatroidFn_featureG`, `isPolymatroidFn_featureH`, `featureG_sub_featureH`,
  `speech_corpus_joint_nonvacuity_fin_four`.

## Formalization Notes

In `appendix-proofs.tex` line 556, the final proof step divides
`(2 α - 1) F(X̂) ≤ F(X*) + 2 ε α` by `2 α - 1` without assuming `α > 1 / 2`. For `0 < α ≤ 1 / 2`,
`2 α - 1 ≤ 0` reverses the inequality (or divides by zero at `α = 1 / 2`), as witnessed on a
normalized monotone-submodular DS decomposition on `Fin 2` at `α = 1 / 3` by
`exists_alphaSubmodular_counterexample_le_half`; both the undivided bound
(`localMinApproxSub_mul_le`, valid for all `0 < α`) and the divided bound for `1 / 2 < α`
(`localMinApproxSub_le_div`) are proved here. In addition, Proposition F.5 uses the paper's
standing normalization `H(∅) = 0` so that `(1 - 1 / β) H(X̂ ∩ X*) ≤ 0`, and in the proof of
Proposition F.6, the cited Lemma 1 of El Halabi and Jegelka (2020) holds
on `ℝ_+^E` (hence on `[0, 1]^E`, including `x* = 1_{X*}` where Proposition F.6 applies it).
-/

public section
noncomputable section

open Filter Set Topology Optimization MeasureTheory InformationTheory
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_11046

/-! ### Weak DR-modularity and lattice `(α, β)`-modularity -/

section ApproxModularityDefs

variable {E : Type*}

/-- A set function `F : Finset E → ℝ` is `α`-*weakly DR-submodular* if `0 < α` and
`α * marginalReturn F i B ≤ marginalReturn F i A` whenever `A ⊆ B` and `i ∉ B`. -/
def IsAlphaWeaklyDRSubmodular [DecidableEq E] (F : Finset E → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ i ∉ B, α * marginalReturn F i B ≤ marginalReturn F i A

/-- A set function `F : Finset E → ℝ` is `β`-*weakly DR-supermodular* if `0 < β` and
`β * marginalReturn F i A ≤ marginalReturn F i B` whenever `A ⊆ B` and `i ∉ B`. -/
def IsBetaWeaklyDRSupermodular [DecidableEq E] (F : Finset E → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ i ∉ B, β * marginalReturn F i A ≤ marginalReturn F i B

/-- A set function `F : Finset E → ℝ` is `(α, β)`-*weakly DR-modular* if it is both `α`-weakly
DR-submodular and `β`-weakly DR-supermodular. -/
def IsWeaklyDRModular [DecidableEq E] (F : Finset E → ℝ) (α β : ℝ) : Prop :=
  IsAlphaWeaklyDRSubmodular F α ∧ IsBetaWeaklyDRSupermodular F β

/-- A set function `F : Finset E → ℝ` is `α`-*submodular* if `0 < α` and
`α * (F (A ∪ B) + F (A ∩ B)) ≤ F A + F B` for all `A, B : Finset E`. -/
def IsAlphaSubmodular [DecidableEq E] (F : Finset E → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ A B : Finset E, α * (F (A ∪ B) + F (A ∩ B)) ≤ F A + F B

/-- A set function `F : Finset E → ℝ` is `β`-*supermodular* if `0 < β` and
`β * (F A + F B) ≤ F (A ∪ B) + F (A ∩ B)` for all `A, B : Finset E`. -/
def IsBetaSupermodular [DecidableEq E] (F : Finset E → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ A B : Finset E, β * (F A + F B) ≤ F (A ∪ B) + F (A ∩ B)

/-- A set function `F : Finset E → ℝ` is `(α, β)`-*modular* if it is both `α`-submodular and
`β`-supermodular. -/
def IsApproxModular [DecidableEq E] (F : Finset E → ℝ) (α β : ℝ) : Prop :=
  IsAlphaSubmodular F α ∧ IsBetaSupermodular F β

/-- Definitional unfolding of `IsAlphaWeaklyDRSubmodular`. -/
theorem isAlphaWeaklyDRSubmodular_def [DecidableEq E] (F : Finset E → ℝ) (α : ℝ) :
    IsAlphaWeaklyDRSubmodular F α ↔
      0 < α ∧ ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ i ∉ B,
        α * marginalReturn F i B ≤ marginalReturn F i A := by rfl

/-- Definitional unfolding of `IsBetaWeaklyDRSupermodular`. -/
theorem isBetaWeaklyDRSupermodular_def [DecidableEq E] (F : Finset E → ℝ) (β : ℝ) :
    IsBetaWeaklyDRSupermodular F β ↔
      0 < β ∧ ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ i ∉ B,
        β * marginalReturn F i A ≤ marginalReturn F i B := by rfl

/-- Definitional unfolding of `IsWeaklyDRModular`. -/
theorem isWeaklyDRModular_def [DecidableEq E] (F : Finset E → ℝ) (α β : ℝ) :
    IsWeaklyDRModular F α β ↔
      IsAlphaWeaklyDRSubmodular F α ∧ IsBetaWeaklyDRSupermodular F β := by rfl

/-- Definitional unfolding of `IsAlphaSubmodular`. -/
theorem isAlphaSubmodular_def [DecidableEq E] (F : Finset E → ℝ) (α : ℝ) :
    IsAlphaSubmodular F α ↔
      0 < α ∧ ∀ A B : Finset E, α * (F (A ∪ B) + F (A ∩ B)) ≤ F A + F B := by rfl

/-- Definitional unfolding of `IsBetaSupermodular`. -/
theorem isBetaSupermodular_def [DecidableEq E] (F : Finset E → ℝ) (β : ℝ) :
    IsBetaSupermodular F β ↔
      0 < β ∧ ∀ A B : Finset E, β * (F A + F B) ≤ F (A ∪ B) + F (A ∩ B) := by rfl

/-- Definitional unfolding of `IsApproxModular`. -/
theorem isApproxModular_def [DecidableEq E] (F : Finset E → ℝ) (α β : ℝ) :
    IsApproxModular F α β ↔ IsAlphaSubmodular F α ∧ IsBetaSupermodular F β := by rfl

@[simp, grind =]
theorem isAlphaWeaklyDRSubmodular_iff [DecidableEq E] {F : Finset E → ℝ} {α : ℝ} :
    IsAlphaWeaklyDRSubmodular F α ↔
      0 < α ∧ ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ i ∉ B,
        α * marginalReturn F i B ≤ marginalReturn F i A := by rfl

@[simp, grind =]
theorem isBetaWeaklyDRSupermodular_iff [DecidableEq E] {F : Finset E → ℝ} {β : ℝ} :
    IsBetaWeaklyDRSupermodular F β ↔
      0 < β ∧ ∀ ⦃A B : Finset E⦄, A ⊆ B → ∀ i ∉ B,
        β * marginalReturn F i A ≤ marginalReturn F i B := by rfl

@[simp, grind =]
theorem isWeaklyDRModular_iff [DecidableEq E] {F : Finset E → ℝ} {α β : ℝ} :
    IsWeaklyDRModular F α β ↔
      IsAlphaWeaklyDRSubmodular F α ∧ IsBetaWeaklyDRSupermodular F β := by rfl

@[simp, grind =]
theorem isAlphaSubmodular_iff [DecidableEq E] {F : Finset E → ℝ} {α : ℝ} :
    IsAlphaSubmodular F α ↔
      0 < α ∧ ∀ A B : Finset E, α * (F (A ∪ B) + F (A ∩ B)) ≤ F A + F B := by rfl

@[simp, grind =]
theorem isBetaSupermodular_iff [DecidableEq E] {F : Finset E → ℝ} {β : ℝ} :
    IsBetaSupermodular F β ↔
      0 < β ∧ ∀ A B : Finset E, β * (F A + F B) ≤ F (A ∪ B) + F (A ∩ B) := by rfl

@[simp, grind =]
theorem isApproxModular_iff [DecidableEq E] {F : Finset E → ℝ} {α β : ℝ} :
    IsApproxModular F α β ↔ IsAlphaSubmodular F α ∧ IsBetaSupermodular F β := by rfl

/-! ### Duality, parameter ranges, and `(1, 1)` characterizations -/

private lemma isBetaWeaklyDRSupermodular_iff_neg [DecidableEq E] {F : Finset E → ℝ} {β : ℝ} :
    IsBetaWeaklyDRSupermodular F β ↔ IsAlphaWeaklyDRSubmodular (fun S ↦ -F S) (1 / β) := by
  rw [isBetaWeaklyDRSupermodular_iff, isAlphaWeaklyDRSubmodular_iff]
  constructor
  · rintro ⟨hβ, h⟩
    refine ⟨one_div_pos.2 hβ, fun A B hAB i hiB ↦ ?_⟩
    rw [marginalReturn_neg, marginalReturn_neg]
    have h1 := h hAB i hiB
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ]
    linarith
  · rintro ⟨hβinv, h⟩
    have hβ : 0 < β := one_div_pos.1 hβinv
    refine ⟨hβ, fun A B hAB i hiB ↦ ?_⟩
    have h1 := h hAB i hiB
    rw [marginalReturn_neg, marginalReturn_neg, div_mul_eq_mul_div, div_le_iff₀ hβ] at h1
    linarith

private lemma not_antitone_of_monotone_of_ne {F : Finset E → ℝ}
    (hmono : Monotone F) (hne : ∃ S T : Finset E, F S ≠ F T) : ¬ Antitone F := by
  classical
  intro hanti
  obtain ⟨S, T, hST⟩ := hne
  have hS : F S = F (S ∩ T) :=
    le_antisymm (hanti Finset.inter_subset_left) (hmono Finset.inter_subset_left)
  have hT : F T = F (S ∩ T) :=
    le_antisymm (hanti Finset.inter_subset_right) (hmono Finset.inter_subset_right)
  exact hST (hS.trans hT.symm)

/-- Any `α`-weakly DR-submodular function with `α < 1` is monotone (non-decreasing). -/
theorem IsAlphaWeaklyDRSubmodular.monotone_of_lt_one [DecidableEq E] {F : Finset E → ℝ} {α : ℝ}
    (h : IsAlphaWeaklyDRSubmodular F α) (hα : α < 1) : Monotone F := by
  rw [monotone_iff_marginalReturn_nonneg]
  intro S e heS
  have hself := h.2 Subset.rfl e heS
  nlinarith

/-- Any `α`-weakly DR-submodular function with `1 < α` is antitone (non-increasing). -/
theorem IsAlphaWeaklyDRSubmodular.antitone_of_one_lt [DecidableEq E] {F : Finset E → ℝ} {α : ℝ}
    (h : IsAlphaWeaklyDRSubmodular F α) (hα : 1 < α) : Antitone F := by
  have hneg : Monotone (fun S ↦ -F S) := by
    rw [monotone_iff_marginalReturn_nonneg]
    intro S e heS
    rw [marginalReturn_neg]
    have hself := h.2 Subset.rfl e heS
    nlinarith
  intro A B hAB
  linarith [hneg hAB]

/-- Parameter bounds for `IsAlphaWeaklyDRSubmodular`: non-constant monotone `F` forces
`α ∈ (0, 1]`, non-constant antitone `F` forces `1 ≤ α`, and non-monotone `F` forces `α = 1`. -/
theorem IsAlphaWeaklyDRSubmodular.param_bounds [DecidableEq E] {F : Finset E → ℝ} {α : ℝ}
    (h : IsAlphaWeaklyDRSubmodular F α) :
    (Monotone F → (∃ S T, F S ≠ F T) → α ∈ Set.Ioc 0 1) ∧
      (Antitone F → (∃ S T, F S ≠ F T) → 1 ≤ α) ∧
      (¬ Monotone F → ¬ Antitone F → α = 1) := by
  refine ⟨fun hm hne ↦ ⟨h.1, le_of_not_gt fun hgt ↦
      not_antitone_of_monotone_of_ne hm hne (h.antitone_of_one_lt hgt)⟩,
    fun ha hne ↦ le_of_not_gt fun hlt ↦
      not_antitone_of_monotone_of_ne (h.monotone_of_lt_one hlt) hne ha,
    fun hnm hna ↦ le_antisymm
      (le_of_not_gt fun hgt ↦ hna (h.antitone_of_one_lt hgt))
      (le_of_not_gt fun hlt ↦ hnm (h.monotone_of_lt_one hlt))⟩

/-- Any `β`-weakly DR-supermodular function with `β < 1` is monotone (non-decreasing). -/
theorem IsBetaWeaklyDRSupermodular.monotone_of_lt_one [DecidableEq E] {F : Finset E → ℝ} {β : ℝ}
    (h : IsBetaWeaklyDRSupermodular F β) (hβ : β < 1) : Monotone F := by
  have hneg := (isBetaWeaklyDRSupermodular_iff_neg.1 h).antitone_of_one_lt
    (one_lt_one_div h.1 hβ)
  intro A B hAB
  linarith [hneg hAB]

/-- Any `β`-weakly DR-supermodular function with `1 < β` is antitone (non-increasing). -/
theorem IsBetaWeaklyDRSupermodular.antitone_of_one_lt [DecidableEq E] {F : Finset E → ℝ} {β : ℝ}
    (h : IsBetaWeaklyDRSupermodular F β) (hβ : 1 < β) : Antitone F := by
  have hneg := (isBetaWeaklyDRSupermodular_iff_neg.1 h).monotone_of_lt_one
    ((div_lt_one h.1).2 hβ)
  intro A B hAB
  linarith [hneg hAB]

/-- Parameter bounds for `IsBetaWeaklyDRSupermodular`: non-constant monotone `F` forces
`β ∈ (0, 1]`, non-constant antitone `F` forces `1 ≤ β`, and non-monotone `F` forces `β = 1`. -/
theorem IsBetaWeaklyDRSupermodular.param_bounds [DecidableEq E] {F : Finset E → ℝ} {β : ℝ}
    (h : IsBetaWeaklyDRSupermodular F β) :
    (Monotone F → (∃ S T, F S ≠ F T) → β ∈ Set.Ioc 0 1) ∧
      (Antitone F → (∃ S T, F S ≠ F T) → 1 ≤ β) ∧
      (¬ Monotone F → ¬ Antitone F → β = 1) := by
  refine ⟨fun hm hne ↦ ⟨h.1, le_of_not_gt fun hgt ↦
      not_antitone_of_monotone_of_ne hm hne (h.antitone_of_one_lt hgt)⟩,
    fun ha hne ↦ le_of_not_gt fun hlt ↦
      not_antitone_of_monotone_of_ne (h.monotone_of_lt_one hlt) hne ha,
    fun hnm hna ↦ le_antisymm
      (le_of_not_gt fun hgt ↦ hna (h.antitone_of_one_lt hgt))
      (le_of_not_gt fun hlt ↦ hnm (h.monotone_of_lt_one hlt))⟩

/-- `1`-weak DR-submodularity is equivalent to submodularity (`TauCeti.IsSubmodular`). -/
theorem isAlphaWeaklyDRSubmodular_one_iff [DecidableEq E] {F : Finset E → ℝ} :
    IsAlphaWeaklyDRSubmodular F 1 ↔ TauCeti.IsSubmodular F := by
  rw [isAlphaWeaklyDRSubmodular_iff, isSubmodular_iff_marginalReturn_antitone]
  simp only [zero_lt_one, one_mul, true_and]

/-- `1`-weak DR-supermodularity is equivalent to supermodularity. -/
theorem isBetaWeaklyDRSupermodular_one_iff [DecidableEq E] {F : Finset E → ℝ} :
    IsBetaWeaklyDRSupermodular F 1 ↔ TauCeti.IsSubmodular (fun S ↦ -F S) := by
  rw [isBetaWeaklyDRSupermodular_iff_neg, div_one, isAlphaWeaklyDRSubmodular_one_iff]

/-- `(1, 1)`-weak DR-modularity is equivalent to modularity
`∀ A B, F (A ∪ B) + F (A ∩ B) = F A + F B`. -/
theorem isWeaklyDRModular_one_one_iff [DecidableEq E] {F : Finset E → ℝ} :
    IsWeaklyDRModular F 1 1 ↔ ∀ A B : Finset E, F (A ∪ B) + F (A ∩ B) = F A + F B := by
  rw [isWeaklyDRModular_iff, isAlphaWeaklyDRSubmodular_one_iff,
    isBetaWeaklyDRSupermodular_one_iff, TauCeti.isSubmodular_def, TauCeti.isSubmodular_def]
  constructor
  · rintro ⟨hsub, hsup⟩ A B
    have h1 := hsub A B
    have h2 := hsup A B
    change -F (A ∪ B) + -F (A ∩ B) ≤ -F A + -F B at h2
    linarith
  · intro hmod
    refine ⟨fun A B ↦ (hmod A B).le, fun A B ↦ ?_⟩
    have h := hmod A B
    change -F (A ∪ B) + -F (A ∩ B) ≤ -F A + -F B
    linarith

/-- Sign and parameter bounds for `IsAlphaSubmodular`: `α < 1` forces `0 ≤ F`, `1 < α` forces
`F ≤ 0`, existence of `F S > 0` forces `α ∈ (0, 1]`, existence of `F S < 0` forces `1 ≤ α`, and
sign-indefinite `F` forces `α = 1`. -/
theorem IsAlphaSubmodular.param_bounds [DecidableEq E] {F : Finset E → ℝ} {α : ℝ}
    (h : IsAlphaSubmodular F α) :
    (α < 1 → ∀ S, 0 ≤ F S) ∧
      (1 < α → ∀ S, F S ≤ 0) ∧
      ((∃ S, 0 < F S) → α ∈ Set.Ioc 0 1) ∧
      ((∃ S, F S < 0) → 1 ≤ α) ∧
      (¬ (∀ S, 0 ≤ F S) → ¬ (∀ S, F S ≤ 0) → α = 1) := by
  have hdiag : ∀ S : Finset E, α * F S ≤ F S := fun S ↦ by
    have hS := h.2 S S
    simp at hS
    linarith
  refine ⟨fun hlt S ↦ by nlinarith [hdiag S],
    fun hgt S ↦ by nlinarith [hdiag S],
    fun ⟨S, hS⟩ ↦ ⟨h.1, by nlinarith [hdiag S]⟩,
    fun ⟨S, hS⟩ ↦ by nlinarith [hdiag S],
    fun hnn hnp ↦ ?_⟩
  push Not at hnn hnp
  obtain ⟨S₁, hS₁⟩ := hnn
  obtain ⟨S₂, hS₂⟩ := hnp
  nlinarith [hdiag S₁, hdiag S₂]

/-- Sign and parameter bounds for `IsBetaSupermodular`: `β < 1` forces `0 ≤ F`, `1 < β` forces
`F ≤ 0`, existence of `F S > 0` forces `β ∈ (0, 1]`, existence of `F S < 0` forces `1 ≤ β`, and
sign-indefinite `F` forces `β = 1`. -/
theorem IsBetaSupermodular.param_bounds [DecidableEq E] {F : Finset E → ℝ} {β : ℝ}
    (h : IsBetaSupermodular F β) :
    (β < 1 → ∀ S, 0 ≤ F S) ∧
      (1 < β → ∀ S, F S ≤ 0) ∧
      ((∃ S, 0 < F S) → β ∈ Set.Ioc 0 1) ∧
      ((∃ S, F S < 0) → 1 ≤ β) ∧
      (¬ (∀ S, 0 ≤ F S) → ¬ (∀ S, F S ≤ 0) → β = 1) := by
  have hdiag : ∀ S : Finset E, β * F S ≤ F S := fun S ↦ by
    have hS := h.2 S S
    simp at hS
    linarith
  refine ⟨fun hlt S ↦ by nlinarith [hdiag S],
    fun hgt S ↦ by nlinarith [hdiag S],
    fun ⟨S, hS⟩ ↦ ⟨h.1, by nlinarith [hdiag S]⟩,
    fun ⟨S, hS⟩ ↦ by nlinarith [hdiag S],
    fun hnn hnp ↦ ?_⟩
  push Not at hnn hnp
  obtain ⟨S₁, hS₁⟩ := hnn
  obtain ⟨S₂, hS₂⟩ := hnp
  nlinarith [hdiag S₁, hdiag S₂]

/-- `1`-submodularity is equivalent to submodularity (`TauCeti.IsSubmodular`). -/
theorem isAlphaSubmodular_one_iff [DecidableEq E] {F : Finset E → ℝ} :
    IsAlphaSubmodular F 1 ↔ TauCeti.IsSubmodular F := by
  rw [isAlphaSubmodular_iff, TauCeti.isSubmodular_def]
  simp only [zero_lt_one, one_mul, true_and]

/-- `1`-supermodularity is equivalent to supermodularity. -/
theorem isBetaSupermodular_one_iff [DecidableEq E] {F : Finset E → ℝ} :
    IsBetaSupermodular F 1 ↔ TauCeti.IsSubmodular (fun S ↦ -F S) := by
  rw [isBetaSupermodular_iff, TauCeti.isSubmodular_def]
  simp only [zero_lt_one, one_mul, true_and]
  refine ⟨fun h A B ↦ ?_, fun h A B ↦ ?_⟩
  · have h1 := h A B
    change -F (A ∪ B) + -F (A ∩ B) ≤ -F A + -F B
    linarith
  · have h1 := h A B
    change -F (A ∪ B) + -F (A ∩ B) ≤ -F A + -F B at h1
    linarith

/-- `(1, 1)`-modularity is equivalent to modularity
`∀ A B, F (A ∪ B) + F (A ∩ B) = F A + F B`. -/
theorem isApproxModular_one_one_iff [DecidableEq E] {F : Finset E → ℝ} :
    IsApproxModular F 1 1 ↔ ∀ A B : Finset E, F (A ∪ B) + F (A ∩ B) = F A + F B := by
  rw [isApproxModular_iff, isAlphaSubmodular_one_iff, isBetaSupermodular_one_iff,
    ← isAlphaWeaklyDRSubmodular_one_iff, ← isBetaWeaklyDRSupermodular_one_iff,
    ← isWeaklyDRModular_iff, isWeaklyDRModular_one_one_iff]

/-! ### Relating weak DR-modularity to `(α, β)`-modularity -/

/-- For `0 < α`, `F` is `α`-weakly DR-submodular if and only if
`F (A ∩ B) + α * F (A ∪ B) ≤ F A + α * F B` for all `A, B : Finset E`. -/
theorem isAlphaWeaklyDRSubmodular_iff_inter_add_union [DecidableEq E] {F : Finset E → ℝ} {α : ℝ}
    (hα : 0 < α) :
    IsAlphaWeaklyDRSubmodular F α ↔
      ∀ A B : Finset E, F (A ∩ B) + α * F (A ∪ B) ≤ F A + α * F B := by
  rw [isAlphaWeaklyDRSubmodular_iff]
  refine ⟨fun ⟨_, hDR⟩ A B ↦ ?_, fun hlat ↦ ⟨hα, fun A' B' hAB i hiB ↦ ?_⟩⟩
  · have htelescope : ∀ D : Finset E, Disjoint D B →
        α * (F (B ∪ D) - F B) ≤ F ((A ∩ B) ∪ D) - F (A ∩ B) := by
      intro D
      refine Finset.induction_on D (by simp) fun j D hjD ih hdisj ↦ ?_
      rw [Finset.disjoint_insert_left] at hdisj
      have hjBD : j ∉ B ∪ D := by simp [hdisj.1, hjD]
      have hsub : (A ∩ B) ∪ D ⊆ B ∪ D :=
        Finset.union_subset_union Finset.inter_subset_right Subset.rfl
      have hstep := hDR hsub j hjBD
      rw [marginalReturn_def, marginalReturn_def] at hstep
      have hih := ih hdisj.2
      have hu1 : B ∪ insert j D = insert j (B ∪ D) := Finset.union_insert j B D
      have hu2 : (A ∩ B) ∪ insert j D = insert j ((A ∩ B) ∪ D) :=
        Finset.union_insert j (A ∩ B) D
      rw [hu1, hu2]
      linarith
    have hmain := htelescope (A \ B) Finset.sdiff_disjoint
    have hAB1 : (A ∩ B) ∪ (A \ B) = A := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hAB2 : B ∪ (A \ B) = A ∪ B := by rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
    rw [hAB1, hAB2] at hmain
    linarith
  · have h := hlat (insert i A') B'
    have hinter : insert i A' ∩ B' = A' := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ hx1.resolve_left fun hxi ↦ hiB (hxi ▸ hx2),
        fun hx ↦ ⟨Or.inr hx, hAB hx⟩⟩
    have hunion : insert i A' ∪ B' = insert i B' := by
      rw [Finset.insert_union, Finset.union_eq_right.2 hAB]
    rw [hinter, hunion] at h
    rw [marginalReturn_def, marginalReturn_def]
    linarith

/-- Any normalized (`F ∅ = 0`) `α`-weakly DR-submodular function is `α`-submodular. -/
theorem IsAlphaWeaklyDRSubmodular.isAlphaSubmodular [DecidableEq E] {F : Finset E → ℝ} {α : ℝ}
    (h : IsAlphaWeaklyDRSubmodular F α) (h0 : F ∅ = 0) : IsAlphaSubmodular F α := by
  have hscale : ∀ X : Finset E, α * F X ≤ F X := fun X ↦ by
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · have hnn : 0 ≤ F X := h0 ▸ h.monotone_of_lt_one hlt (Finset.empty_subset X)
      nlinarith
    · linarith
    · have hnp : F X ≤ 0 := h0 ▸ h.antitone_of_one_lt hgt (Finset.empty_subset X)
      nlinarith
  refine isAlphaSubmodular_iff.2 ⟨h.1, fun A B ↦ ?_⟩
  have hlat := (isAlphaWeaklyDRSubmodular_iff_inter_add_union h.1).1 h A B
  linarith [hscale B, hscale (A ∩ B)]

/-- For `0 < β`, `F` is `β`-weakly DR-supermodular if and only if
`F A + (1 / β) * F B ≤ F (A ∩ B) + (1 / β) * F (A ∪ B)` for all `A, B : Finset E`. -/
theorem isBetaWeaklyDRSupermodular_iff_inter_add_union [DecidableEq E] {F : Finset E → ℝ} {β : ℝ}
    (hβ : 0 < β) :
    IsBetaWeaklyDRSupermodular F β ↔
      ∀ A B : Finset E, F A + (1 / β) * F B ≤ F (A ∩ B) + (1 / β) * F (A ∪ B) := by
  rw [isBetaWeaklyDRSupermodular_iff_neg,
    isAlphaWeaklyDRSubmodular_iff_inter_add_union (one_div_pos.2 hβ)]
  exact ⟨fun h A B ↦ by linarith [h A B], fun h A B ↦ by linarith [h A B]⟩

/-- Any normalized (`F ∅ = 0`) `β`-weakly DR-supermodular function is `β`-supermodular. -/
theorem IsBetaWeaklyDRSupermodular.isBetaSupermodular [DecidableEq E] {F : Finset E → ℝ} {β : ℝ}
    (h : IsBetaWeaklyDRSupermodular F β) (h0 : F ∅ = 0) : IsBetaSupermodular F β := by
  have hneg : (fun S ↦ -F S) ∅ = 0 := by simp [h0]
  have hsub := (isBetaWeaklyDRSupermodular_iff_neg.1 h).isAlphaSubmodular hneg
  rw [isAlphaSubmodular_iff] at hsub
  refine isBetaSupermodular_iff.2 ⟨h.1, fun A B ↦ ?_⟩
  have hAB := hsub.2 A B
  have hpos := h.1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos] at hAB
  linarith

end ApproxModularityDefs

/-! ### Approximately submodular minimization (`sec:ApproxSub`) -/

section ApproxSubmodularMin

private lemma exists_eq_sInf_range {E : Type*} [Finite E] (F : Finset E → ℝ) :
    ∃ XStar : Finset E, F XStar = sInf (Set.range F) ∧ IsMinOn F Set.univ XStar := by
  let _ := Fintype.ofFinite E
  obtain ⟨XStar, _, hmin⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  have hmin_univ : IsMinOn F Set.univ XStar := fun Y _ ↦ hmin Y (Finset.mem_univ Y)
  refine ⟨XStar, le_antisymm ?_ ?_, hmin_univ⟩
  · refine le_csInf (Set.range_nonempty F) ?_
    rintro _ ⟨Y, rfl⟩
    exact hmin_univ (Set.mem_univ Y)
  · exact csInf_le ⟨F XStar, by rintro _ ⟨Y, rfl⟩; exact hmin_univ (Set.mem_univ Y)⟩ ⟨XStar, rfl⟩

/-- **Undivided `α`-submodular strong-local-minimum bound (valid for all `0 < α`)**: if `F` is
`α`-submodular and `XHat` is an `ε`-strong local minimum of `F`, then
`(2 * α - 1) * F XHat ≤ F XStar + 2 * ε * α` for every `XStar`, and on `[Finite E]`,
`(2 * α - 1) * F XHat ≤ sInf (Set.range F) + 2 * ε * α`. -/
theorem localMinApproxSub_mul_le {E : Type*} [DecidableEq E] {F : Finset E → ℝ} {α ε : ℝ}
    (hF : IsAlphaSubmodular F α) {XHat : Finset E} (hXHat : IsEpsStrongLocalMin F ε XHat) :
    (∀ XStar : Finset E, (2 * α - 1) * F XHat ≤ F XStar + 2 * ε * α) ∧
      ∀ [Finite E], (2 * α - 1) * F XHat ≤ sInf (Set.range F) + 2 * ε * α := by
  rw [isAlphaSubmodular_iff] at hF
  rw [isEpsStrongLocalMin_iff] at hXHat
  have hpt : ∀ XStar : Finset E, (2 * α - 1) * F XHat ≤ F XStar + 2 * ε * α := fun XStar ↦ by
    have h1 := hXHat.2 (XHat ∪ XStar) Finset.subset_union_left
    have h2 := hXHat.1 (XHat ∩ XStar) Finset.inter_subset_left
    have h3 := hF.2 XHat XStar
    have hsum : 2 * F XHat ≤ F (XHat ∪ XStar) + F (XHat ∩ XStar) + 2 * ε := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hF.1.le
    linarith
  refine ⟨hpt, fun [Finite E] ↦ ?_⟩
  obtain ⟨XStar, hXStar, _⟩ := exists_eq_sInf_range F
  exact hXStar ▸ hpt XStar

/-- **Divided `α`-submodular strong-local-minimum bound (valid for `1 / 2 < α`)**: if `F` is
`α`-submodular with `1 / 2 < α` on a finite ground set `E`, any `ε`-strong local minimum `XHat`
satisfies `F XHat ≤ (sInf (Set.range F) + 2 * ε * α) / (2 * α - 1)`. -/
theorem localMinApproxSub_le_div {E : Type*} [Finite E] [DecidableEq E] {F : Finset E → ℝ}
    {α ε : ℝ} (hF : IsAlphaSubmodular F α) (hα : 1 / 2 < α) {XHat : Finset E}
    (hXHat : IsEpsStrongLocalMin F ε XHat) :
    F XHat ≤ (sInf (Set.range F) + 2 * ε * α) / (2 * α - 1) := by
  rw [le_div_iff₀ (by linarith)]
  simpa only [mul_comm (F XHat)] using (localMinApproxSub_mul_le hF hXHat).2

/-- **Genuine-carrier DS counterexample for `0 < α ≤ 1 / 2`** (`α = 1 / 3`, `ε = 1` on `Fin 2`):
there exist normalized monotone submodular set functions `G, H : Finset (Fin 2) → ℝ` whose
difference `F = G - H` is `(1 / 3)`-submodular and attains its global minimum `0` at the
`1`-strong local minimum `∅`, yet `F ∅ = 0 > -2 = (sInf (Set.range F) + 2 * 1 * (1 / 3)) /
(2 * (1 / 3) - 1)`. -/
theorem exists_alphaSubmodular_counterexample_le_half :
    let G : Finset (Fin 2) → ℝ := fun X ↦ 2 * (X.card : ℝ)
    let H : Finset (Fin 2) → ℝ := fun X ↦ min (X.card : ℝ) 1
    let F : Finset (Fin 2) → ℝ := fun X ↦ G X - H X
    IsPolymatroidFn G ∧
      IsPolymatroidFn H ∧
      IsAlphaSubmodular F (1 / 3) ∧
      IsEpsStrongLocalMin F 1 ∅ ∧
      sInf (Set.range F) = 0 ∧
      (sInf (Set.range F) + 2 * 1 * (1 / 3 : ℝ)) / (2 * (1 / 3 : ℝ) - 1) < F ∅ := by
  intro G H F
  have hG : IsPolymatroidFn G := by
    have heq : G = fun X : Finset (Fin 2) ↦ (2 : ℝ) • ∑ _ ∈ X, (1 : ℝ) := by
      ext X; simp [G, smul_eq_mul]
    rw [heq]
    exact (isPolymatroidFn_finsetSum fun _ ↦ zero_le_one).smul zero_le_two
  have hH_eq : H = weightedSetCover (fun _ : Fin 2 ↦ ({0} : Finset (Fin 1))) (fun _ ↦ 1) := by
    ext X
    rw [weightedSetCover_def]
    rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp [H]
    · have hbi : X.biUnion (fun _ : Fin 2 ↦ ({0} : Finset (Fin 1))) = {0} := by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_singleton]
        exact ⟨fun ⟨_, _, ha⟩ ↦ ha, fun ha ↦ ⟨e, he, ha⟩⟩
      have hge : (1 : ℝ) ≤ (X.card : ℝ) := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨e, he⟩)
      simp [H, hbi, min_eq_right hge]
  have hH : IsPolymatroidFn H := hH_eq ▸
    isPolymatroidFn_weightedSetCover _ (fun _ ↦ zero_le_one)
  have hF_card : ∀ X : Finset (Fin 2),
      (X = ∅ → F X = 0) ∧ (X.card = 1 → F X = 1) ∧ (X.card = 2 → F X = 3) := fun X ↦ by
    refine ⟨fun hX ↦ by simp [hX, F, G, H],
      fun hc ↦ by simp [F, G, H, hc]; norm_num,
      fun hc ↦ by simp [F, G, H, hc]; norm_num⟩
  have hF_nonneg : ∀ X : Finset (Fin 2), 0 ≤ F X := fun X ↦ by
    have hle : X.card ≤ 2 := Finset.card_le_univ X
    rcases Nat.eq_zero_or_pos X.card with hc0 | hcpos
    · rw [(hF_card X).1 (Finset.card_eq_zero.1 hc0)]
    · have hc12 : X.card = 1 ∨ X.card = 2 := by omega
      rcases hc12 with hc1 | hc2
      · rw [(hF_card X).2.1 hc1]; norm_num
      · rw [(hF_card X).2.2 hc2]; norm_num
  have hF_alpha : IsAlphaSubmodular F (1 / 3) := by
    refine isAlphaSubmodular_iff.2 ⟨by norm_num, fun A B ↦ ?_⟩
    by_cases hsub : A ⊆ B
    · rw [Finset.union_eq_right.2 hsub, Finset.inter_eq_left.2 hsub]
      linarith [hF_nonneg A, hF_nonneg B]
    · by_cases hsup : B ⊆ A
      · rw [Finset.union_eq_left.2 hsup, Finset.inter_eq_right.2 hsup]
        linarith [hF_nonneg A, hF_nonneg B]
      · have hA_le : A.card ≤ 2 := Finset.card_le_univ A
        have hB_le : B.card ≤ 2 := Finset.card_le_univ B
        have hA1 : A.card = 1 := by
          have hne0 : A.card ≠ 0 := fun h0 ↦ hsub (Finset.card_eq_zero.1 h0 ▸ Finset.empty_subset B)
          have hne2 : A.card ≠ 2 := fun h2 ↦ hsup
            ((Finset.eq_univ_of_card A h2) ▸ Finset.subset_univ B)
          omega
        have hB1 : B.card = 1 := by
          have hne0 : B.card ≠ 0 := fun h0 ↦ hsup (Finset.card_eq_zero.1 h0 ▸ Finset.empty_subset A)
          have hne2 : B.card ≠ 2 := fun h2 ↦ hsub
            ((Finset.eq_univ_of_card B h2) ▸ Finset.subset_univ A)
          omega
        have hAB_le : (A ∪ B).card ≤ 2 := Finset.card_le_univ _
        have hFU_le : F (A ∪ B) ≤ 3 := by
          rcases Nat.eq_zero_or_pos (A ∪ B).card with hc0 | hcpos
          · rw [(hF_card _).1 (Finset.card_eq_zero.1 hc0)]; norm_num
          · have hc12 : (A ∪ B).card = 1 ∨ (A ∪ B).card = 2 := by omega
            rcases hc12 with hc1 | hc2
            · rw [(hF_card _).2.1 hc1]; norm_num
            · rw [(hF_card _).2.2 hc2]
        have hFI : F (A ∩ B) = 0 := by
          have hlt : (A ∩ B).card < 1 := by
            rw [← hA1]
            exact Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left,
                fun heq ↦ hsub (Finset.inter_eq_left.1 heq)⟩)
          exact (hF_card _).1 (Finset.card_eq_zero.1 (by omega))
        rw [(hF_card A).2.1 hA1, (hF_card B).2.1 hB1, hFI]
        linarith
  have hF0 : F ∅ = 0 := (hF_card ∅).1 rfl
  have hmin0 : IsMinOn F Set.univ ∅ := fun Y _ ↦ by change F ∅ ≤ F Y; rw [hF0]; exact hF_nonneg Y
  have hstrong : IsEpsStrongLocalMin F 1 ∅ :=
    isEpsStrongLocalMin_of_isMinOn zero_le_one hmin0
  have hsInf : sInf (Set.range F) = 0 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨Y, rfl⟩; exact hF_nonneg Y⟩ ⟨∅, hF0⟩
    · refine le_csInf (Set.range_nonempty F) ?_
      rintro _ ⟨Y, rfl⟩
      exact hF_nonneg Y
  refine ⟨hG, hH, hF_alpha, hstrong, hsInf, ?_⟩
  rw [hsInf, hF0]
  norm_num

/-- **`α = 1` submodular strong-local-minimum corollary**: for submodular `F`, any `ε`-strong local
minimum `XHat` is a `(2 * ε)`-global minimum (`F XHat ≤ F XStar + 2 * ε` and
`F XHat ≤ sInf (Set.range F) + 2 * ε`). -/
theorem localMinSubmodular_le {E : Type*} [DecidableEq E] {F : Finset E → ℝ} {ε : ℝ}
    (hF : TauCeti.IsSubmodular F) {XHat : Finset E} (hXHat : IsEpsStrongLocalMin F ε XHat) :
    (∀ XStar : Finset E, F XHat ≤ F XStar + 2 * ε) ∧
      ∀ [Finite E], F XHat ≤ sInf (Set.range F) + 2 * ε := by
  have h := localMinApproxSub_mul_le (isAlphaSubmodular_one_iff.2 hF) hXHat
  refine ⟨fun XStar ↦ by linarith [h.1 XStar], fun [Finite E] ↦ by linarith [h.2]⟩

/-- **Strong-local-minimum approximation for submodular minus `β`-weakly DR-supermodular**:
if `G` is submodular and `H` is normalized (`H ∅ = 0`) and `β`-weakly DR-supermodular, then any
`ε`-strong local minimum `XHat` of `G - H` satisfies
`G XHat - H XHat ≤ G XStar - β * H XStar + 2 * ε` for every `XStar : Finset E`. -/
theorem localMinWDRSub_le {E : Type*} [DecidableEq E] {G H : Finset E → ℝ} {β ε : ℝ}
    (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : IsBetaWeaklyDRSupermodular H β)
    {XHat : Finset E} (hXHat : IsEpsStrongLocalMin (fun S ↦ G S - H S) ε XHat)
    (XStar : Finset E) :
    G XHat - H XHat ≤ G XStar - β * H XStar + 2 * ε := by
  rw [isEpsStrongLocalMin_iff] at hXHat
  have h1 := hXHat.2 (XHat ∪ XStar) Finset.subset_union_left
  have h2 := hXHat.1 (XHat ∩ XStar) Finset.inter_subset_left
  have hGsub := hG.apply XHat XStar
  have hHlat := (isBetaWeaklyDRSupermodular_iff_inter_add_union hH.1).1 hH XStar XHat
  rw [Finset.inter_comm XStar XHat, Finset.union_comm XStar XHat] at hHlat
  have hHscale : H (XHat ∩ XStar) ≤ (1 / β) * H (XHat ∩ XStar) := by
    rcases lt_trichotomy β 1 with hlt | rfl | hgt
    · have hnn : 0 ≤ H (XHat ∩ XStar) :=
        hH0 ▸ hH.monotone_of_lt_one hlt (Finset.empty_subset _)
      have hgt1 : 1 ≤ 1 / β := (one_le_div hH.1).2 hlt.le
      nlinarith
    · simp
    · have hnp : H (XHat ∩ XStar) ≤ 0 :=
        hH0 ▸ hH.antitone_of_one_lt hgt (Finset.empty_subset _)
      have hlt1 : 1 / β ≤ 1 := (div_le_one hH.1).2 hgt.le
      nlinarith
  have hHcomb : (1 / β) * H XHat + H XStar ≤
      (1 / β) * (H (XHat ∪ XStar) + H (XHat ∩ XStar)) := by linarith
  have hHmul : H XHat + β * H XStar ≤ H (XHat ∪ XStar) + H (XHat ∩ XStar) := by
    have hm := mul_le_mul_of_nonneg_left hHcomb hH.1.le
    have hb1 : β * (1 / β) = 1 := mul_one_div_cancel hH.1.ne'
    have hleft : β * ((1 / β) * H XHat + H XStar) = H XHat + β * H XStar := by
      calc β * ((1 / β) * H XHat + H XStar) = (β * (1 / β)) * H XHat + β * H XStar := by ring
        _ = H XHat + β * H XStar := by rw [hb1, one_mul]
    have hright : β * ((1 / β) * (H (XHat ∪ XStar) + H (XHat ∩ XStar))) =
        H (XHat ∪ XStar) + H (XHat ∩ XStar) := by
      calc β * ((1 / β) * (H (XHat ∪ XStar) + H (XHat ∩ XStar))) =
          (β * (1 / β)) * (H (XHat ∪ XStar) + H (XHat ∩ XStar)) := by ring
        _ = H (XHat ∪ XStar) + H (XHat ∩ XStar) := by rw [hb1, one_mul]
    linarith
  linarith

private lemma sum_fin_succ_sub_castSucc :
    ∀ {d : ℕ} (u : Fin (d + 1) → ℝ),
      ∑ j : Fin d, (u j.succ - u j.castSucc) = u (Fin.last d) - u 0
  | 0, u => by simp
  | m + 1, u => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc (fun j : Fin (m + 1) ↦ u j.castSucc)
    have hmid : ∑ i : Fin m, (u i.castSucc.succ - u i.castSucc.castSucc) =
        ∑ i : Fin m, (u i.succ.castSucc - u i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]
    rw [hmid]
    simp only [Fin.castSucc_zero] at ih
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast]
    linarith

/-- **Greedy supergradient inequality for `β`-weakly DR-supermodular set functions**
(El Halabi–Jegelka, Lemma 1): if `H ∅ = 0`, `H` is `β`-weakly DR-supermodular, `σ` sorts `xHat`
nonincreasingly, and `∀ e, 0 ≤ x e`, then
`β * lovaszExtension H x ≤ lovaszExtension H xHat + ∑ e, greedyVec H σ e * (x e - xHat e)`. -/
theorem beta_mul_lovaszExtension_le_greedyVec {E : Type*} [Fintype E] [DecidableEq E]
    {H : Finset E → ℝ} (hH0 : H ∅ = 0) {β : ℝ} (hH : IsBetaWeaklyDRSupermodular H β)
    {xHat x : E → ℝ} {σ : Fin (Fintype.card E) ≃ E} (hxHatσ : Antitone (xHat ∘ σ))
    (hx : ∀ e : E, 0 ≤ x e) :
    β * lovaszExtension H x ≤
      lovaszExtension H xHat + ∑ e : E, greedyVec H σ e * (x e - xHat e) := by
  have hcancel : lovaszExtension H xHat + ∑ e : E, greedyVec H σ e * (x e - xHat e) =
      ∑ e : E, x e * greedyVec H σ e := by
    rw [lovaszExtension_eq_sum_greedyVec H hxHatσ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hcancel]
  have hset : ∀ S : Finset E, β * H S ≤ ∑ e ∈ S, greedyVec H σ e := fun S ↦ by
    have htel : ∑ i : Fin (Fintype.card E),
        (H (S ∩ chainPrefix σ i.succ) - H (S ∩ chainPrefix σ i.castSucc)) = H S := by
      have hsum := sum_fin_succ_sub_castSucc (fun k : Fin (Fintype.card E + 1) ↦
        H (S ∩ chainPrefix σ k))
      rw [chainPrefix_last, Finset.inter_univ, chainPrefix_zero, Finset.inter_empty, hH0,
        sub_zero] at hsum
      exact hsum
    have hsum_S : ∑ e ∈ S, greedyVec H σ e =
        ∑ i : Fin (Fintype.card E), if σ i ∈ S then greedyVec H σ (σ i) else 0 := by
      rw [Equiv.sum_comp σ (fun e ↦ if e ∈ S then greedyVec H σ e else 0),
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [← htel, Finset.mul_sum, hsum_S]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : σ i ∈ S
    · simp only [hi, ite_true]
      have hsucc : S ∩ chainPrefix σ i.succ = insert (σ i) (S ∩ chainPrefix σ i.castSucc) := by
        rw [chainPrefix_succ]
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨haS, ha⟩ ↦ ha.elim Or.inl fun h2 ↦ Or.inr ⟨haS, h2⟩,
          fun h ↦ h.elim (fun ha ↦ ⟨ha ▸ hi, Or.inl ha⟩) fun ⟨haS, ha⟩ ↦ ⟨haS, Or.inr ha⟩⟩
      rw [hsucc, ← marginalReturn_def, greedyVec_sigma_eq_marginalReturn]
      exact hH.2 Finset.inter_subset_right (σ i) (notMem_chainPrefix_castSucc σ i)
    · simp only [hi, ite_false]
      have hsucc : S ∩ chainPrefix σ i.succ = S ∩ chainPrefix σ i.castSucc := by
        rw [chainPrefix_succ]
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨haS, ha⟩ ↦ ⟨haS, ha.resolve_left fun hai ↦ hi (hai ▸ haS)⟩,
          fun ⟨haS, ha⟩ ↦ ⟨haS, Or.inr ha⟩⟩
      rw [hsucc, sub_self, mul_zero]
  let f : Finset E → ℝ := fun S ↦ -β * H S
  have hf0 : f ∅ = 0 := by simp [f, hH0]
  have hmem_ext : (fun e : E ↦ -greedyVec H σ e) ∈ extendedPolymatroid f := by
    rw [mem_extendedPolymatroid_iff]
    intro S
    rw [Finset.sum_neg_distrib]
    dsimp only [f]
    linarith [hset S]
  obtain ⟨τ, hxτ⟩ := exists_equiv_antitone x
  have hpart := sum_mul_le_sum_mul_greedyVec_of_mem_extendedPolymatroid hf0 hx hxτ hmem_ext
  have hl_neg : ∑ e : E, x e * greedyVec f τ e = -β * lovaszExtension H x := by
    rw [lovaszExtension_eq_sum_greedyVec H hxτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨i, rfl⟩ := τ.surjective e
    rw [greedyVec_sigma, greedyVec_sigma]
    dsimp only [f]
    ring
  have hpart' : -(∑ e : E, x e * greedyVec H σ e) ≤ -β * lovaszExtension H x := by
    calc -(∑ e : E, x e * greedyVec H σ e) = ∑ e : E, x e * (-greedyVec H σ e) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ ≤ ∑ e : E, x e * greedyVec f τ e := hpart
      _ = -β * lovaszExtension H x := hl_neg
  linarith

/-- **Rounded `(ε, 0)`-criticality approximation for submodular minus `β`-weakly DR-supermodular**:
if `G ∅ = 0`, `G` is submodular, `H ∅ = 0`, `H` is `β`-weakly DR-supermodular, `0 ≤ ρ`,
`yHat ∈ ∂_ε (dsG G ρ)(xHat)`, and `yHat - ρ • xHat = WithLp.toLp 2 (greedyVec H σ)` for a
nonincreasing enumeration `σ` of `xHat`, then `XHat = roundSet (G - H) xHat` satisfies
`G XHat - H XHat ≤ G XStar - β * H XStar + epsRegBound ρ (Real.sqrt |E|) ε` for every `XStar`. -/
theorem localMinWDRSub_weaker_le {E : Type*} [Fintype E] [DecidableEq E]
    {G H : Finset E → ℝ} (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G)
    (hH0 : H ∅ = 0) {β : ℝ} (hH : IsBetaWeaklyDRSupermodular H β)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) {xHat yHat : EuclideanSpace ℝ E}
    (hyHat_g : yHat ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) ε xHat)
    {σ : Fin (Fintype.card E) ≃ E} (hxHatσ : Antitone (xHat.ofLp ∘ σ))
    (hyHat_greedy : yHat - ρ • xHat = WithLp.toLp 2 (greedyVec H σ))
    (XStar : Finset E) :
    G (roundSet (fun S ↦ G S - H S) xHat) - H (roundSet (fun S ↦ G S - H S) xHat) ≤
      G XStar - β * H XStar + epsRegBound ρ (Real.sqrt (Fintype.card E)) ε := by
  have hxHat_mem : xHat ∈ hypercubeSet E :=
    dsG_ne_top_iff.1 (TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      hyHat_g)
  have htrans := mem_epsSubdifferential_dsG0_of_dsG hG0 hG hρ hyHat_g
  rw [hyHat_greedy, TauCeti.mem_epsSubdifferential_iff] at htrans
  let xStar : EuclideanSpace ℝ E := indicatorLp XStar
  have hxStar_mem : xStar ∈ hypercubeSet E := indicatorLp_mem_hypercubeSet XStar
  have hg_ineq := htrans.2.2 xStar
  rw [dsG0_of_mem hxHat_mem, dsG0_of_mem hxStar_mem, innerₗ_apply_apply, real_inner_comm,
    Optimization.euclideanSpace_inner_eq_sum, ← EReal.coe_add, EReal.coe_le_coe_iff] at hg_ineq
  have hxStar_nonneg : ∀ e : E, 0 ≤ xStar.ofLp e := fun e ↦
    ((mem_hypercubeSet_iff.1 hxStar_mem) e).1
  have hh_ineq := beta_mul_lovaszExtension_le_greedyVec hH0 hH hxHatσ hxStar_nonneg
  have hinner_eq : ∑ e : E, (WithLp.toLp 2 (greedyVec H σ)).ofLp e * (xStar - xHat).ofLp e =
      ∑ e : E, greedyVec H σ e * (xStar.ofLp e - xHat.ofLp e) :=
    Finset.sum_congr rfl fun e _ ↦ by simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rw [hinner_eq] at hg_ineq
  have hg_ext : lovaszExtension G xStar.ofLp = G XStar :=
    lovaszExtension_indicatorLp_of_map_empty hG0 XStar
  have hh_ext : lovaszExtension H xStar.ofLp = H XStar :=
    lovaszExtension_indicatorLp_of_map_empty hH0 XStar
  rw [hg_ext] at hg_ineq
  rw [hh_ext] at hh_ineq
  have hF0 : (fun S ↦ G S - H S) ∅ = 0 := by simp [hG0, hH0]
  have hround := roundSet_le_lovaszExtension (F := fun S ↦ G S - H S) hF0 hxHat_mem
  rw [lovaszExtension_sub_left] at hround
  linarith

/-- **Modular-`H` (`β = 1`) criticality corollary**: when `G` is normalized submodular and `H` is
normalized modular (`∀ A B, H (A ∪ B) + H (A ∩ B) = H A + H B`), `∂ (dsH H ρ)(xHat)` is a
singleton for all `0 ≤ ρ`, so *every* `(ε, 0)`-critical point `xHat` of `(dsG G ρ, dsH H ρ)` rounds
to an `epsRegBound ρ (Real.sqrt |E|) ε`-global minimizer of `G - H`. -/
theorem localMinModularH_critical_le {E : Type*} [Fintype E] [DecidableEq E]
    {G H : Finset E → ℝ} (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G)
    (hH0 : H ∅ = 0) (hH_mod : ∀ A B : Finset E, H (A ∪ B) + H (A ∩ B) = H A + H B)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) {xHat : EuclideanSpace ℝ E}
    (hcrit : IsCriticalPoint (dsG G ρ) (dsH H ρ) ε 0 xHat) :
    G (roundSet (fun S ↦ G S - H S) xHat) - H (roundSet (fun S ↦ G S - H S) xHat) ≤
      sInf (Set.range fun S ↦ G S - H S) + epsRegBound ρ (Real.sqrt (Fintype.card E)) ε := by
  have hH_sum : ∀ S : Finset E, H S = ∑ e ∈ S, H {e} := by
    intro S
    refine Finset.induction_on S hH0 fun a S haS ih ↦ ?_
    have hm := hH_mod {a} S
    have hu : {a} ∪ S = insert a S := Finset.singleton_union a S
    have hi : {a} ∩ S = ∅ := Finset.singleton_inter_of_notMem haS
    rw [hu, hi, hH0, add_zero] at hm
    rw [hm, ih, Finset.sum_insert haS]
  have hWDR := isWeaklyDRModular_one_one_iff.2 hH_mod
  have hH_sub : TauCeti.IsSubmodular H := isAlphaWeaklyDRSubmodular_one_iff.1 hWDR.1
  obtain ⟨yHat, hyHat_g, hyHat_h0⟩ := isCriticalPoint_iff.1 hcrit
  rw [TauCeti.epsSubdifferential_zero, mem_subdifferential_dsH_iff hH0 hH_sub hρ,
    mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hyHat_h0
  obtain ⟨⟨hle, htot⟩, _⟩ := hyHat_h0
  obtain ⟨σ, hxHatσ⟩ := exists_equiv_antitone xHat.ofLp
  have hgv : ∀ e : E, greedyVec H σ e = H {e} := fun e ↦ by
    obtain ⟨i, rfl⟩ := σ.surjective e
    rw [greedyVec_sigma, chainPrefix_succ, hH_sum, hH_sum,
      Finset.sum_insert (notMem_chainPrefix_castSucc σ i), add_sub_cancel_right]
  have hyHat_eq : yHat - ρ • xHat = WithLp.toLp 2 (greedyVec H σ) := by
    have htot' : ∑ e : E, (yHat - ρ • xHat).ofLp e = ∑ e : E, H {e} := htot.trans (hH_sum _)
    have hpt : ∀ e : E, (yHat - ρ • xHat).ofLp e ≤ H {e} := fun e ↦ by simpa using hle {e}
    have heq_all : ∀ e : E, (yHat - ρ • xHat).ofLp e = H {e} := fun e ↦ by
      by_contra hne
      have hlt : (yHat - ρ • xHat).ofLp e < H {e} := lt_of_le_of_ne (hpt e) hne
      have hstrict : ∑ a : E, (yHat - ρ • xHat).ofLp a < ∑ a : E, H {a} :=
        Finset.sum_lt_sum (fun a _ ↦ hpt a) ⟨e, Finset.mem_univ e, hlt⟩
      linarith
    ext e
    simp only [heq_all e, hgv e]
  obtain ⟨XStar, hXStar, _⟩ := exists_eq_sInf_range (fun S ↦ G S - H S)
  have hres := localMinWDRSub_weaker_le hG0 hG hH0 hWDR.2 hρ hyHat_g hxHatσ hyHat_eq XStar
  rw [one_mul] at hres
  exact hXStar ▸ hres

end ApproxSubmodularMin

/-! ### Approximately supermodular minimization -/

section ApproxSupermodularMin

/-- **Promotion of `ε`-local minima of supermodular functions to `(ε |E|)`-strong local minima**
(Feige–Mirrokni–Vondrák, Lemma 3.3): if `F` is supermodular and `X` is an `ε`-local minimum of `F`,
then `F X ≤ F Y + ε * |(X ∆ Y)|` for every `Y ⊆ X` or `X ⊆ Y`, and on `[Fintype E]`,
`IsEpsStrongLocalMin F (ε * Fintype.card E) X`. -/
theorem isEpsStrongLocalMin_of_supermodular {E : Type*} [DecidableEq E] {F : Finset E → ℝ}
    {ε : ℝ} (hF : TauCeti.IsSubmodular (fun S ↦ -F S)) {X : Finset E}
    (hX : IsEpsLocalMin F ε X) :
    (∀ Y : Finset E, Y ⊆ X → F X ≤ F Y + ε * ((X \ Y).card : ℝ)) ∧
      (∀ Y : Finset E, X ⊆ Y → F X ≤ F Y + ε * ((Y \ X).card : ℝ)) ∧
      ∀ [Fintype E], IsEpsStrongLocalMin F (ε * Fintype.card E) X := by
  rw [isEpsLocalMin_iff] at hX
  obtain ⟨hε, hins, her⟩ := hX
  have hsup : ∀ A B : Finset E, F A + F B ≤ F (A ∪ B) + F (A ∩ B) := fun A B ↦ by
    have h := hF.apply A B
    change -F (A ∪ B) + -F (A ∩ B) ≤ -F A + -F B at h
    linarith
  have hsub_ind : ∀ D : Finset E, D ⊆ X → F X - F (X \ D) ≤ ε * (D.card : ℝ) := by
    intro D
    refine Finset.induction_on D (by simp) fun a D haD ih haDX ↦ ?_
    have haX : a ∈ X := haDX (Finset.mem_insert_self a D)
    have hDX : D ⊆ X := (Finset.subset_insert a D).trans haDX
    have hstep_sup := hsup (X.erase a) (X \ D)
    have hunion : X.erase a ∪ (X \ D) = X := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
      by_cases hxa : x = a
      · subst hxa; simp [haX, haD]
      · exact ⟨fun h ↦ h.elim And.right And.left, fun hx ↦ Or.inl ⟨hxa, hx⟩⟩
    have hinter : X.erase a ∩ (X \ D) = X \ insert a D := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      tauto
    rw [hunion, hinter] at hstep_sup
    have ha_loc := her a haX
    have hih := ih hDX
    rw [Finset.card_insert_of_notMem haD, Nat.cast_add, Nat.cast_one]
    linarith
  have hsup_ind : ∀ D : Finset E, Disjoint D X → F X - F (X ∪ D) ≤ ε * (D.card : ℝ) := by
    intro D
    refine Finset.induction_on D (by simp) fun a D haD ih hdisj ↦ ?_
    rw [Finset.disjoint_insert_left] at hdisj
    have hstep_sup := hsup (insert a X) (X ∪ D)
    have hunion : insert a X ∪ (X ∪ D) = X ∪ insert a D := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hinter : insert a X ∩ (X ∪ D) = X := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
      refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left fun hxa ↦ ?_, fun hx ↦ ⟨Or.inr hx, Or.inl hx⟩⟩
      subst hxa
      exact h2.elim hdisj.1 haD
    rw [hunion, hinter] at hstep_sup
    have ha_loc := hins a hdisj.1
    have hih := ih hdisj.2
    rw [Finset.card_insert_of_notMem haD, Nat.cast_add, Nat.cast_one]
    linarith
  have h1 : ∀ Y : Finset E, Y ⊆ X → F X ≤ F Y + ε * ((X \ Y).card : ℝ) := fun Y hYX ↦ by
    have h := hsub_ind (X \ Y) Finset.sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hYX] at h
    linarith
  have h2 : ∀ Y : Finset E, X ⊆ Y → F X ≤ F Y + ε * ((Y \ X).card : ℝ) := fun Y hXY ↦ by
    have h := hsup_ind (Y \ X) Finset.sdiff_disjoint
    rw [Finset.union_sdiff_of_subset hXY] at h
    linarith
  refine ⟨h1, h2, fun [Fintype E] ↦ isEpsStrongLocalMin_iff.2 ⟨fun Y hYX ↦ ?_, fun Y hXY ↦ ?_⟩⟩
  · have hcard : ((X \ Y).card : ℝ) ≤ (Fintype.card E : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_univ _)
    linarith [h1 Y hYX, mul_le_mul_of_nonneg_left hcard hε]
  · have hcard : ((Y \ X).card : ℝ) ≤ (Fintype.card E : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_univ _)
    linarith [h2 Y hXY, mul_le_mul_of_nonneg_left hcard hε]

/-- **General non-positive `β`-supermodular strong-local-minimum guarantee**: if `F ≤ 0` and `F`
is `β`-supermodular on a finite ground set `E`, any `ε`-strong local minimum `XHat` satisfies
`min (F XHat) (F (Finset.univ \ XHat)) ≤ (1 / (3 * β ^ 2)) * sInf (Set.range F) + (2 / 3) * ε`. -/
theorem localMinBetaSupermodular_min_le {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} {β ε : ℝ} (hnonpos : ∀ S : Finset E, F S ≤ 0)
    (hF : IsBetaSupermodular F β) {XHat : Finset E} (hXHat : IsEpsStrongLocalMin F ε XHat) :
    min (F XHat) (F (Finset.univ \ XHat)) ≤
      (1 / (3 * β ^ 2)) * sInf (Set.range F) + (2 / 3) * ε := by
  obtain ⟨XStar, hXStar, _⟩ := exists_eq_sInf_range F
  rw [← hXStar]
  rw [isBetaSupermodular_iff] at hF
  rw [isEpsStrongLocalMin_iff] at hXHat
  have hβ := hF.1
  have hdiag : ∀ S : Finset E, F S ≤ (1 / β) * F S := fun S ↦ by
    have hS := hF.2 S S
    simp at hS
    rw [one_div_mul_eq_div, le_div_iff₀ hβ]
    linarith
  have h1 := hXHat.1 (XHat ∩ XStar) Finset.inter_subset_left
  have h2 := hXHat.2 (XHat ∪ XStar) Finset.subset_union_left
  have hstep1 : F (XHat ∪ XStar) + F (Finset.univ \ XHat) ≤
      (1 / β) * (F (XStar \ XHat) + F Finset.univ) := by
    have h := hF.2 (XHat ∪ XStar) (Finset.univ \ XHat)
    have hunion : (XHat ∪ XStar) ∪ (Finset.univ \ XHat) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ]; tauto
    have hinter : (XHat ∪ XStar) ∩ (Finset.univ \ XHat) = XStar \ XHat := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ]
      tauto
    rw [hunion, hinter] at h
    rw [one_div_mul_eq_div, le_div_iff₀ hβ]
    linarith
  have hstep2 : F (XHat ∩ XStar) + F (XStar \ XHat) ≤ (1 / β) * (F XStar + F ∅) := by
    have h := hF.2 (XHat ∩ XStar) (XStar \ XHat)
    have hunion : (XHat ∩ XStar) ∪ (XStar \ XHat) = XStar := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hinter : (XHat ∩ XStar) ∩ (XStar \ XHat) = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]; tauto
    rw [hunion, hinter] at h
    rw [one_div_mul_eq_div, le_div_iff₀ hβ]
    linarith
  have hcomb1 : 2 * F XHat + F (Finset.univ \ XHat) ≤
      (1 / β) * (F (XHat ∩ XStar) + F (XStar \ XHat) + F Finset.univ) + 2 * ε := by
    have hd := hdiag (XHat ∩ XStar)
    linarith
  have hcomb2 : (1 / β) * (F (XHat ∩ XStar) + F (XStar \ XHat) + F Finset.univ) ≤
      (1 / β ^ 2) * (F XStar + F ∅ + F Finset.univ) := by
    have hd := hdiag Finset.univ
    have hsum : F (XHat ∩ XStar) + F (XStar \ XHat) + F Finset.univ ≤
        (1 / β) * (F XStar + F ∅ + F Finset.univ) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum (one_div_pos.2 hβ).le
    calc (1 / β) * (F (XHat ∩ XStar) + F (XStar \ XHat) + F Finset.univ)
        ≤ (1 / β) * ((1 / β) * (F XStar + F ∅ + F Finset.univ)) := hm
      _ = (1 / β ^ 2) * (F XStar + F ∅ + F Finset.univ) := by ring
  have hnp_extra : (1 / β ^ 2) * (F XStar + F ∅ + F Finset.univ) ≤ (1 / β ^ 2) * F XStar := by
    have hpos_sq : 0 ≤ 1 / β ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith [hnonpos ∅, hnonpos Finset.univ]) hpos_sq
  have hmin_le : 3 * min (F XHat) (F (Finset.univ \ XHat)) ≤
      2 * F XHat + F (Finset.univ \ XHat) := by
    linarith [min_le_left (F XHat) (F (Finset.univ \ XHat)),
      min_le_right (F XHat) (F (Finset.univ \ XHat))]
  have h3 : 3 * min (F XHat) (F (Finset.univ \ XHat)) ≤ (1 / β ^ 2) * F XStar + 2 * ε := by
    linarith
  have hdiv : (1 / (3 * β ^ 2)) * F XStar = (1 / 3) * ((1 / β ^ 2) * F XStar) := by ring
  linarith

/-- **Symmetric non-positive `β`-supermodular strong-local-minimum guarantee**: if `F ≤ 0`, `F` is
`β`-supermodular, and `∀ S, F (Finset.univ \ S) = F S`, any `ε`-strong local minimum `XHat`
satisfies `F XHat ≤ (1 / (2 * β)) * sInf (Set.range F) + ε`. -/
theorem localMinBetaSupermodular_symm_le {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} {β ε : ℝ} (hnonpos : ∀ S : Finset E, F S ≤ 0)
    (hF : IsBetaSupermodular F β) (hsym : ∀ S : Finset E, F (Finset.univ \ S) = F S)
    {XHat : Finset E} (hXHat : IsEpsStrongLocalMin F ε XHat) :
    F XHat ≤ (1 / (2 * β)) * sInf (Set.range F) + ε := by
  obtain ⟨XStar, hXStar, _⟩ := exists_eq_sInf_range F
  rw [← hXStar]
  rw [isBetaSupermodular_iff] at hF
  rw [isEpsStrongLocalMin_iff] at hXHat
  have hβ := hF.1
  have h1 := hXHat.1 (XHat ∩ XStar) Finset.inter_subset_left
  have h2 := hXHat.2 (XHat ∪ (Finset.univ \ XStar)) Finset.subset_union_left
  have hcomp : Finset.univ \ (XHat ∪ (Finset.univ \ XStar)) = XStar \ XHat := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ]
    tauto
  have hsym_eq : F (XHat ∪ (Finset.univ \ XStar)) = F (XStar \ XHat) := by
    rw [← hsym (XHat ∪ (Finset.univ \ XStar)), hcomp]
  have hstep : F (XHat ∩ XStar) + F (XStar \ XHat) ≤ (1 / β) * (F XStar + F ∅) := by
    have h := hF.2 (XHat ∩ XStar) (XStar \ XHat)
    have hunion : (XHat ∩ XStar) ∪ (XStar \ XHat) = XStar := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hinter : (XHat ∩ XStar) ∩ (XStar \ XHat) = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty]; tauto
    rw [hunion, hinter] at h
    rw [one_div_mul_eq_div, le_div_iff₀ hβ]
    linarith
  have hnp0 : (1 / β) * (F XStar + F ∅) ≤ (1 / β) * F XStar :=
    mul_le_mul_of_nonneg_left (by linarith [hnonpos ∅]) (one_div_pos.2 hβ).le
  have h2F : 2 * F XHat ≤ (1 / β) * F XStar + 2 * ε := by linarith
  have hdiv : (1 / (2 * β)) * F XStar = (1 / 2) * ((1 / β) * F XStar) := by ring
  linarith

/-- **`β = 1` non-positive supermodular corollaries** for both `ε`-strong local minima and
`ε`-local minima (general `1 / 3` and symmetric `1 / 2` bounds). -/
theorem localMinSupermodular_corollaries {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hnonpos : ∀ S : Finset E, F S ≤ 0)
    (hF : TauCeti.IsSubmodular (fun S ↦ -F S)) :
    (∀ {ε : ℝ} {XHat : Finset E}, IsEpsStrongLocalMin F ε XHat →
      min (F XHat) (F (Finset.univ \ XHat)) ≤ (1 / 3) * sInf (Set.range F) + (2 / 3) * ε) ∧
    ((∀ S : Finset E, F (Finset.univ \ S) = F S) →
      ∀ {ε : ℝ} {XHat : Finset E}, IsEpsStrongLocalMin F ε XHat →
        F XHat ≤ (1 / 2) * sInf (Set.range F) + ε) ∧
    (∀ {ε : ℝ} {XHat : Finset E}, IsEpsLocalMin F ε XHat →
      min (F XHat) (F (Finset.univ \ XHat)) ≤
        (1 / 3) * sInf (Set.range F) + (2 / 3) * (ε * Fintype.card E)) ∧
    ((∀ S : Finset E, F (Finset.univ \ S) = F S) →
      ∀ {ε : ℝ} {XHat : Finset E}, IsEpsLocalMin F ε XHat →
        F XHat ≤ (1 / 2) * sInf (Set.range F) + ε * Fintype.card E) := by
  have h1 := isBetaSupermodular_one_iff.2 hF
  refine ⟨fun hXHat ↦ by simpa using localMinBetaSupermodular_min_le hnonpos h1 hXHat,
    fun hsym _ _ hXHat ↦ by simpa using localMinBetaSupermodular_symm_le hnonpos h1 hsym hXHat,
    fun hXHat ↦ by
      have hs := (isEpsStrongLocalMin_of_supermodular hF hXHat).2.2
      simpa using localMinBetaSupermodular_min_le hnonpos h1 hs,
    fun hsym _ _ hXHat ↦ by
      have hs := (isEpsStrongLocalMin_of_supermodular hF hXHat).2.2
      simpa using localMinBetaSupermodular_symm_le hnonpos h1 hsym hs⟩

end ApproxSupermodularMin

/-! ### Section 5 applications: speech corpus selection and feature selection -/

section SpeechCorpusSelection

/-- Vocabulary-cost submodular term `G(X) = lam * √(weightedSetCover U w X)` in speech corpus
selection. -/
def speechG {E W : Type*} [DecidableEq W] (lam : ℝ) (U : E → Finset W) (w : W → ℝ)
    (X : Finset E) : ℝ :=
  lam * Real.sqrt (weightedSetCover U w X)

/-- Partitioned utterance-utility submodular term `H(X) = ∑ i, √(∑ e ∈ X ∩ Vpart i, m e)` in speech
corpus selection. -/
def speechH {E ι : Type*} [DecidableEq E] [Fintype ι] (Vpart : ι → Finset E) (m : E → ℝ)
    (X : Finset E) : ℝ :=
  ∑ i : ι, Real.sqrt (∑ e ∈ X ∩ Vpart i, m e)

/-- Speech corpus selection DS objective `F(X) = speechG lam U w X - speechH Vpart m X`. -/
def speechF {E W ι : Type*} [DecidableEq E] [DecidableEq W] [Fintype ι]
    (lam : ℝ) (U : E → Finset W) (w : W → ℝ) (Vpart : ι → Finset E) (m : E → ℝ)
    (X : Finset E) : ℝ :=
  speechG lam U w X - speechH Vpart m X

/-- Definitional formula for `speechG`. -/
theorem speechG_def {E W : Type*} [DecidableEq W] (lam : ℝ) (U : E → Finset W) (w : W → ℝ)
    (X : Finset E) :
    speechG lam U w X = lam * Real.sqrt (weightedSetCover U w X) := by rfl

/-- Definitional formula for `speechH`. -/
theorem speechH_def {E ι : Type*} [DecidableEq E] [Fintype ι] (Vpart : ι → Finset E)
    (m : E → ℝ) (X : Finset E) :
    speechH Vpart m X = ∑ i : ι, Real.sqrt (∑ e ∈ X ∩ Vpart i, m e) := by rfl

/-- Definitional formula for `speechF`. -/
theorem speechF_def {E W ι : Type*} [DecidableEq E] [DecidableEq W] [Fintype ι]
    (lam : ℝ) (U : E → Finset W) (w : W → ℝ) (Vpart : ι → Finset E) (m : E → ℝ)
    (X : Finset E) :
    speechF lam U w Vpart m X = speechG lam U w X - speechH Vpart m X := by rfl

@[simp, grind =]
theorem speechG_apply {E W : Type*} [DecidableEq W] (lam : ℝ) (U : E → Finset W) (w : W → ℝ)
    (X : Finset E) :
    speechG lam U w X = lam * Real.sqrt (weightedSetCover U w X) := by rfl

@[simp, grind =]
theorem speechH_apply {E ι : Type*} [DecidableEq E] [Fintype ι] (Vpart : ι → Finset E)
    (m : E → ℝ) (X : Finset E) :
    speechH Vpart m X = ∑ i : ι, Real.sqrt (∑ e ∈ X ∩ Vpart i, m e) := by rfl

@[simp, grind =]
theorem speechF_apply {E W ι : Type*} [DecidableEq E] [DecidableEq W] [Fintype ι]
    (lam : ℝ) (U : E → Finset W) (w : W → ℝ) (Vpart : ι → Finset E) (m : E → ℝ)
    (X : Finset E) :
    speechF lam U w Vpart m X = speechG lam U w X - speechH Vpart m X := by rfl

/-- Whenever `0 ≤ lam` and `0 ≤ w`, `speechG lam U w` is a normalized monotone submodular
function. -/
theorem isPolymatroidFn_speechG {E W : Type*} [DecidableEq E] [DecidableEq W] {lam : ℝ}
    (hlam : 0 ≤ lam) (U : E → Finset W) {w : W → ℝ} (hw : ∀ a : W, 0 ≤ w a) :
    IsPolymatroidFn (speechG lam U w) :=
  (isPolymatroidFn_sqrt_weightedSetCover U hw).smul hlam

/-- Whenever `0 ≤ m`, `speechH Vpart m` is a normalized monotone submodular function. -/
theorem isPolymatroidFn_speechH {E ι : Type*} [DecidableEq E] [Fintype ι]
    (Vpart : ι → Finset E) {m : E → ℝ} (hm : ∀ e : E, 0 ≤ m e) :
    IsPolymatroidFn (speechH Vpart m) := by
  classical
  have hterm : ∀ i : ι,
      IsPolymatroidFn (fun X : Finset E ↦ Real.sqrt (∑ e ∈ X ∩ Vpart i, m e)) := fun i ↦ by
    let Ui : E → Finset E := fun e ↦ if e ∈ Vpart i then {e} else ∅
    have hc_eq : (fun X : Finset E ↦ Real.sqrt (∑ e ∈ X ∩ Vpart i, m e)) =
        fun X : Finset E ↦ Real.sqrt (weightedSetCover Ui m X) := by
      ext X
      rw [weightedSetCover_def]
      congr 2
      ext e
      simp only [Finset.mem_inter, Finset.mem_biUnion, Ui]
      constructor
      · rintro ⟨heX, heV⟩
        exact ⟨e, heX, by simp [heV]⟩
      · rintro ⟨a, haX, ha⟩
        split_ifs at ha with haV
        · obtain rfl := Finset.mem_singleton.1 ha
          exact ⟨haX, haV⟩
        · exact absurd ha (Finset.notMem_empty e)
    rw [hc_eq]
    exact isPolymatroidFn_sqrt_weightedSetCover Ui hm
  have hsum : ∀ s : Finset ι,
      IsPolymatroidFn (fun X : Finset E ↦ ∑ i ∈ s, Real.sqrt (∑ e ∈ X ∩ Vpart i, m e)) := by
    intro s
    refine Finset.induction_on s ?_ fun i s hi ih ↦ ?_
    · simp only [Finset.sum_empty]
      exact ⟨rfl, monotone_const, TauCeti.isSubmodular_const 0⟩
    · have heq : (fun X : Finset E ↦ ∑ j ∈ insert i s, Real.sqrt (∑ e ∈ X ∩ Vpart j, m e)) =
          fun X ↦ Real.sqrt (∑ e ∈ X ∩ Vpart i, m e) +
            ∑ j ∈ s, Real.sqrt (∑ e ∈ X ∩ Vpart j, m e) := by
        ext X; exact Finset.sum_insert hi
      rw [heq]
      exact (hterm i).add ih
  exact hsum Finset.univ

/-- **`(1, β)`-weak DR-modularity of `speechH`**: when `(Vpart i)_{i : ι}` partitions `E`
(`∀ e, ∃! i, e ∈ Vpart i`) on `[Nonempty E]` and `∀ e, 0 < m e`, `speechH Vpart m` is
`(1, β)`-weakly DR-modular with `0 < β ≤ 1` for every `0 < β` bounded above by
`(1 / 2) * Real.sqrt (m j / ∑ a ∈ Vpart i, m a)` across all `i : ι` and `j ∈ Vpart i`, and in
particular for the minimum `β₀` of that ratio over `Finset.univ.sigma Vpart`. -/
theorem isWeaklyDRModular_speechH {E ι : Type*} [DecidableEq E] [Nonempty E]
    [Fintype ι] {Vpart : ι → Finset E} (hpart : ∀ e : E, ∃! i : ι, e ∈ Vpart i)
    {m : E → ℝ} (hm : ∀ e : E, 0 < m e) :
    let hne : ((Finset.univ : Finset ι).sigma Vpart).Nonempty :=
      let ⟨e₀⟩ := ‹Nonempty E›
      let ⟨i₀, hi₀, _⟩ := hpart e₀
      ⟨⟨i₀, e₀⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let β₀ : ℝ := ((Finset.univ : Finset ι).sigma Vpart).inf' hne
      (fun p ↦ (1 / 2) * Real.sqrt (m p.2 / ∑ a ∈ Vpart p.1, m a))
    0 < β₀ ∧ β₀ ≤ 1 ∧ IsWeaklyDRModular (speechH Vpart m) 1 β₀ ∧
      ∀ β : ℝ, 0 < β →
        (∀ (i : ι), ∀ j ∈ Vpart i, β ≤ (1 / 2) * Real.sqrt (m j / ∑ a ∈ Vpart i, m a)) →
        IsWeaklyDRModular (speechH Vpart m) 1 β := by
  classical
  intro hne β₀
  have hm_nn : ∀ e : E, 0 ≤ m e := fun e ↦ (hm e).le
  have hpoly := isPolymatroidFn_speechH Vpart hm_nn
  have h1sub : IsAlphaWeaklyDRSubmodular (speechH Vpart m) 1 :=
    isAlphaWeaklyDRSubmodular_one_iff.2 hpoly.submodular
  have hmr_eq : ∀ (A : Finset E) {j : E} (hjA : j ∉ A) {i₀ : ι} (hji₀ : j ∈ Vpart i₀),
      marginalReturn (speechH Vpart m) j A =
        Real.sqrt ((∑ e ∈ A ∩ Vpart i₀, m e) + m j) - Real.sqrt (∑ e ∈ A ∩ Vpart i₀, m e) := by
    intro A j hjA i₀ hji₀
    rw [marginalReturn_def, speechH_apply, speechH_apply, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i₀]
    · have hins : insert j A ∩ Vpart i₀ = insert j (A ∩ Vpart i₀) := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun haA ↦ Or.inr ⟨haA, h2⟩,
          fun h ↦ h.elim (fun haj ↦ ⟨Or.inl haj, haj ▸ hji₀⟩) fun ⟨haA, haV⟩ ↦ ⟨Or.inr haA, haV⟩⟩
      have hj_ni : j ∉ A ∩ Vpart i₀ := fun h ↦ hjA (Finset.mem_inter.1 h).1
      rw [hins, Finset.sum_insert hj_ni, add_comm (m j)]
    · intro i _ hi_ne
      have hj_ni : j ∉ Vpart i := fun hji ↦ hi_ne ((hpart j).unique hji hji₀)
      have heq : insert j A ∩ Vpart i = A ∩ Vpart i := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left fun haj ↦ hj_ni (haj ▸ h2), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [heq, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hwdr_of_le : ∀ β : ℝ, 0 < β →
      (∀ (i : ι), ∀ j ∈ Vpart i, β ≤ (1 / 2) * Real.sqrt (m j / ∑ a ∈ Vpart i, m a)) →
      IsWeaklyDRModular (speechH Vpart m) 1 β := by
    intro β hβ hbound
    refine ⟨h1sub, hβ, fun A B hAB j hjB ↦ ?_⟩
    obtain ⟨i₀, hji₀, _⟩ := hpart j
    have hjA : j ∉ A := fun hjA ↦ hjB (hAB hjA)
    set sB : ℝ := ∑ e ∈ B ∩ Vpart i₀, m e
    set M : ℝ := ∑ a ∈ Vpart i₀, m a
    have hsB_nn : 0 ≤ sB := Finset.sum_nonneg fun e _ ↦ hm_nn e
    have hmj_pos : 0 < m j := hm j
    have hsBmj_le : sB + m j ≤ M := by
      have hsub : insert j (B ∩ Vpart i₀) ⊆ Vpart i₀ := by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha'
        · exact hji₀
        · exact (Finset.mem_inter.1 ha').2
      have hj_ni : j ∉ B ∩ Vpart i₀ := fun h ↦ hjB (Finset.mem_inter.1 h).1
      have hsum_ins : ∑ a ∈ insert j (B ∩ Vpart i₀), m a = sB + m j := by
        rw [Finset.sum_insert hj_ni, add_comm]
      rw [← hsum_ins]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hm_nn a
    have hM_pos : 0 < M := by linarith
    have hdenom_pos : 0 < Real.sqrt (sB + m j) + Real.sqrt sB :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_nonneg _)
    have hdenom_le : Real.sqrt (sB + m j) + Real.sqrt sB ≤ 2 * Real.sqrt M := by
      have h1 : Real.sqrt (sB + m j) ≤ Real.sqrt M := Real.sqrt_le_sqrt hsBmj_le
      have h2 : Real.sqrt sB ≤ Real.sqrt M := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hdiff_B : marginalReturn (speechH Vpart m) j B =
        m j / (Real.sqrt (sB + m j) + Real.sqrt sB) := by
      rw [hmr_eq B hjB hji₀, eq_div_iff hdenom_pos.ne']
      have hsq1 : Real.sqrt (sB + m j) ^ 2 = sB + m j := Real.sq_sqrt (by linarith)
      have hsq2 : Real.sqrt sB ^ 2 = sB := Real.sq_sqrt hsB_nn
      nlinarith
    have hmr_empty : marginalReturn (speechH Vpart m) j ∅ = Real.sqrt (m j) := by
      rw [hmr_eq ∅ (Finset.notMem_empty j) hji₀, Finset.empty_inter, Finset.sum_empty,
        zero_add, Real.sqrt_zero, sub_zero]
    have hmr_A_le : marginalReturn (speechH Vpart m) j A ≤ Real.sqrt (m j) :=
      hmr_empty ▸ hpoly.marginalReturn_le_of_subset (Finset.empty_subset A) j
    have hmr_A_nn : 0 ≤ marginalReturn (speechH Vpart m) j A := hpoly.marginalReturn_nonneg j A
    have hratio : (1 / 2) * Real.sqrt (m j / M) * Real.sqrt (m j) =
        m j / (2 * Real.sqrt M) := by
      rw [Real.sqrt_div hmj_pos.le]
      have hsq : Real.sqrt (m j) * Real.sqrt (m j) = m j := Real.mul_self_sqrt hmj_pos.le
      have hsqrtM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM_pos).ne'
      field_simp [hsqrtM]
      linarith
    calc β * marginalReturn (speechH Vpart m) j A
        ≤ ((1 / 2) * Real.sqrt (m j / M)) * Real.sqrt (m j) :=
          mul_le_mul (hbound i₀ j hji₀) hmr_A_le hmr_A_nn (by positivity)
      _ = m j / (2 * Real.sqrt M) := hratio
      _ ≤ m j / (Real.sqrt (sB + m j) + Real.sqrt sB) :=
          div_le_div_of_nonneg_left hmj_pos.le hdenom_pos hdenom_le
      _ = marginalReturn (speechH Vpart m) j B := hdiff_B.symm
  have hβ₀_pos : 0 < β₀ := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hp_mem : p.2 ∈ Vpart p.1 := (Finset.mem_sigma.1 hp).2
    have hM_pos : 0 < ∑ a ∈ Vpart p.1, m a :=
      Finset.sum_pos (fun a _ ↦ hm a) ⟨p.2, hp_mem⟩
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 (div_pos (hm p.2) hM_pos))
  have hβ₀_le : ∀ (i : ι), ∀ j ∈ Vpart i,
      β₀ ≤ (1 / 2) * Real.sqrt (m j / ∑ a ∈ Vpart i, m a) := fun i j hji ↦ by
    have hmem : (⟨i, j⟩ : Sigma fun _ : ι ↦ E) ∈ (Finset.univ : Finset ι).sigma Vpart :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ i, hji⟩
    exact Finset.inf'_le (fun p ↦ (1 / 2) * Real.sqrt (m p.2 / ∑ a ∈ Vpart p.1, m a)) hmem
  have hwdr₀ := hwdr_of_le β₀ hβ₀_pos hβ₀_le
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨i₀, hi₀, _⟩ := hpart e₀
  have hβ₀_le_one : β₀ ≤ 1 := by
    calc β₀ ≤ (1 / 2) * Real.sqrt (m e₀ / ∑ a ∈ Vpart i₀, m a) := hβ₀_le i₀ e₀ hi₀
      _ ≤ (1 / 2) * Real.sqrt 1 := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
        have hle_sum : m e₀ ≤ ∑ a ∈ Vpart i₀, m a :=
          Finset.single_le_sum (fun a _ ↦ hm_nn a) hi₀
        have hpos_sum : 0 < ∑ a ∈ Vpart i₀, m a := lt_of_lt_of_le (hm e₀) hle_sum
        exact (div_le_one hpos_sum).2 hle_sum
      _ ≤ 1 := by rw [Real.sqrt_one]; norm_num
  exact ⟨hβ₀_pos, hβ₀_le_one, hwdr₀, hwdr_of_le⟩

end SpeechCorpusSelection

section FeatureSelection

variable {Ω I Y : Type*} [MeasurableSpace Ω] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [Fintype Y] [MeasurableSpace Y]

/-- Feature-selection convex term `G(S) = lam * |S| + H(U_S | C)`. -/
def featureG (lam : ℝ) (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω) (S : Finset I) : ℝ :=
  lam * (S.card : ℝ) + subsetCondEntropyRVReal U C P S

/-- Feature-selection subtracted submodular entropy term `H(S) = H(U_S)`. -/
def featureH (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) : ℝ :=
  subsetEntropyRVReal U P S

/-- Mutual-information feature-selection objective `F(S) = lam * |S| - I(U_S; C)`. -/
def featureF (lam : ℝ) (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω) (S : Finset I) : ℝ :=
  lam * (S.card : ℝ) - subsetMutualInfoRVReal U C P S

/-- Definitional formula for `featureG`. -/
theorem featureG_def (lam : ℝ) (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) :
    featureG lam U C P S = lam * (S.card : ℝ) + subsetCondEntropyRVReal U C P S := by rfl

/-- Definitional formula for `featureH`. -/
theorem featureH_def (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) :
    featureH U P S = subsetEntropyRVReal U P S := by rfl

/-- Definitional formula for `featureF`. -/
theorem featureF_def (lam : ℝ) (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) :
    featureF lam U C P S = lam * (S.card : ℝ) - subsetMutualInfoRVReal U C P S := by rfl

@[simp, grind =]
theorem featureG_apply (lam : ℝ) (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) :
    featureG lam U C P S = lam * (S.card : ℝ) + subsetCondEntropyRVReal U C P S := by rfl

@[simp, grind =]
theorem featureH_apply (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) :
    featureH U P S = subsetEntropyRVReal U P S := by rfl

@[simp, grind =]
theorem featureF_apply (lam : ℝ) (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) :
    featureF lam U C P S = lam * (S.card : ℝ) - subsetMutualInfoRVReal U C P S := by rfl

/-- Under `0 ≤ lam`, a probability measure `P`, measurable singletons, and a.e.-measurability of
`U` and `C`, `featureG lam U C P` is a normalized monotone submodular function. -/
theorem isPolymatroidFn_featureG [DecidableEq I] [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] {lam : ℝ} (hlam : 0 ≤ lam)
    {U : ∀ i : I, Ω → X i} {C : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hC : AEMeasurable C P) :
    IsPolymatroidFn (featureG lam U C P) := by
  have hcard : IsPolymatroidFn (fun S : Finset I ↦ lam * (S.card : ℝ)) := by
    have heq : (fun S : Finset I ↦ lam * (S.card : ℝ)) =
        fun S : Finset I ↦ lam • ∑ _ ∈ S, (1 : ℝ) := by ext S; simp [smul_eq_mul]
    rw [heq]
    exact (isPolymatroidFn_finsetSum fun _ ↦ zero_le_one).smul hlam
  have hcond_rk := isPolymatroidRank_subsetCondEntropyRVReal hU hC
  exact hcard.add ⟨hcond_rk.map_empty, hcond_rk.mono, hcond_rk.isSubmodular⟩

/-- Under a probability measure `P`, measurable singletons, and a.e.-measurability of `U`,
`featureH U P` is a normalized monotone submodular function. -/
theorem isPolymatroidFn_featureH [DecidableEq I] [∀ i, MeasurableSingletonClass (X i)]
    {U : ∀ i : I, Ω → X i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) :
    IsPolymatroidFn (featureH U P) := by
  have hrk := isPolymatroidRank_subsetEntropyRVReal hU
  exact ⟨hrk.map_empty, hrk.mono, hrk.isSubmodular⟩

/-- Exact DS identity `featureG lam U C P S - featureH U P S = featureF lam U C P S`
(`λ |S| + H(U_S | C) - H(U_S) = λ |S| - I(U_S; C)`). -/
theorem featureG_sub_featureH (lam : ℝ) (U : ∀ i : I, Ω → X i) (C : Ω → Y) (P : Measure Ω)
    (S : Finset I) :
    featureG lam U C P S - featureH U P S = featureF lam U C P S := by
  rw [featureG_apply, featureH_apply, featureF_apply, add_sub_assoc,
    ← subsetMutualInfoRVReal_sub_eq_ds]
  ring

end FeatureSelection

/-! ### Intended-domain joint non-vacuity sanity check -/

section JointNonVacuity

/-- Concrete non-degenerate speech corpus selection instance on `Fin 4` with `ρ = 1 > 0` satisfying
all standing DS and `(1, β)`-weak DR-modularity hypotheses simultaneously with a genuinely
non-constant objective `F = G - H`. -/
theorem speech_corpus_joint_nonvacuity_fin_four :
    let U : Fin 4 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0}, {2}]
    let w : Fin 3 → ℝ := fun _ ↦ 1
    let Vpart : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    let m : Fin 4 → ℝ := fun _ ↦ 1
    let G : Finset (Fin 4) → ℝ := speechG 1 U w
    let H : Finset (Fin 4) → ℝ := speechH Vpart m
    let F : Finset (Fin 4) → ℝ := speechF 1 U w Vpart m
    IsPolymatroidFn G ∧ IsPolymatroidFn H ∧
      (∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ IsWeaklyDRModular H 1 β) ∧
      TauCeti.InGamma0 (dsG G 1) ∧ TauCeti.InGamma0 (dsH H 1) ∧
      IsStronglyConvexEReal (dsG G 1) 1 ∧ IsStronglyConvexEReal (dsH H 1) 1 ∧
      F ∅ = 0 ∧ F {0, 2} < 0 ∧ 0 < F {0, 1} - F {0, 2} := by
  intro U w Vpart m G H F
  have hG : IsPolymatroidFn G := isPolymatroidFn_speechG zero_le_one U fun _ ↦ zero_le_one
  have hH : IsPolymatroidFn H := isPolymatroidFn_speechH Vpart fun _ ↦ zero_le_one
  have hpart : ∀ e : Fin 4, ∃! i : Fin 2, e ∈ Vpart i := by
    intro e; fin_cases e
    · exact ⟨0, by simp [Vpart], fun i hi ↦ by fin_cases i <;> simp [Vpart] at hi ⊢⟩
    · exact ⟨0, by simp [Vpart], fun i hi ↦ by fin_cases i <;> simp [Vpart] at hi ⊢⟩
    · exact ⟨1, by simp [Vpart], fun i hi ↦ by fin_cases i <;> simp [Vpart] at hi ⊢⟩
    · exact ⟨1, by simp [Vpart], fun i hi ↦ by fin_cases i <;> simp [Vpart] at hi ⊢⟩
  obtain ⟨hβ_pos, hβ_le, hwdr, _⟩ := isWeaklyDRModular_speechH hpart (m := m) (fun _ ↦ zero_lt_one)
  have hF0 : F ∅ = 0 := by change G ∅ - H ∅ = 0; rw [hG.map_empty, hH.map_empty, sub_self]
  have hF02 : F {0, 2} = Real.sqrt 2 - 2 := by
    have hG02 : G {0, 2} = Real.sqrt 2 := by
      simp only [G, speechG_apply, one_mul, weightedSetCover_def, w, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hc : (({0, 2} : Finset (Fin 4)).biUnion U).card = 2 := by decide
      rw [hc, Nat.cast_ofNat]
    have hH02 : H {0, 2} = 2 := by
      simp only [H, speechH_apply, Fin.sum_univ_two, m, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc0 : (({0, 2} : Finset (Fin 4)) ∩ Vpart 0).card = 1 := by decide
      have hc1 : (({0, 2} : Finset (Fin 4)) ∩ Vpart 1).card = 1 := by decide
      rw [hc0, hc1]; norm_num
    change G {0, 2} - H {0, 2} = Real.sqrt 2 - 2
    rw [hG02, hH02]
  have hF01 : F {0, 1} = Real.sqrt 3 - Real.sqrt 2 := by
    have hG01 : G {0, 1} = Real.sqrt 3 := by
      simp only [G, speechG_apply, one_mul, weightedSetCover_def, w, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hc : (({0, 1} : Finset (Fin 4)).biUnion U).card = 3 := by decide
      rw [hc, Nat.cast_ofNat]
    have hH01 : H {0, 1} = Real.sqrt 2 := by
      simp only [H, speechH_apply, Fin.sum_univ_two, m, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc0 : (({0, 1} : Finset (Fin 4)) ∩ Vpart 0).card = 2 := by decide
      have hc1 : (({0, 1} : Finset (Fin 4)) ∩ Vpart 1).card = 0 := by decide
      rw [hc0, hc1]; simp
    change G {0, 1} - H {0, 1} = Real.sqrt 3 - Real.sqrt 2
    rw [hG01, hH01]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hsqrt2_lt3 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hG, hH, ⟨_, hβ_pos, hβ_le, hwdr⟩,
    inGamma0_dsG hG.map_empty hG.submodular zero_le_one,
    inGamma0_dsH hH.map_empty hH.submodular zero_le_one,
    isStronglyConvexEReal_dsG hG.map_empty hG.submodular zero_le_one,
    isStronglyConvexEReal_dsH hH.map_empty hH.submodular zero_le_one,
    hF0, by rw [hF02]; linarith, by rw [hF01, hF02]; linarith⟩

end JointNonVacuity

end Papers.arxiv_2305_11046

end
end
