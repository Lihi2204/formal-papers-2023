module

/- Source paper attribution (adapted work):
   Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen,
   "Causal Entropy and Information Gain for Measuring Causal Control",
   arXiv:2309.07703 (v1, 2023), https://arxiv.org/abs/2309.07703
   Copyright © 2023 Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and
   Thijs van Ommen.
   Source licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2309_07703.StructuralCausalModel

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Causal Entropy, Causal Information Gain, and Total Causal Effect

Formalization of Sections 4, 5, 6, and Appendix B of
Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen,
*Causal Entropy and Information Gain for Measuring Causal Control* (`arXiv:2309.07703v1`).

## Main declarations

- **Causal entropy (Section 4)**:
  - `StructuralCausalModel.postInterventionEntropy`: pointwise interventional entropy
    $H(Y \mid \mathrm{do}(X = x)) := H_{Y \sim p^{\mathrm{do}(X = x)}_Y}(Y)$.
  - `StructuralCausalModel.causalEntropy`: causal entropy
    $H_c(Y \mid \mathrm{do}(X \sim X')) :=
      \mathbb{E}_{x \sim p_{X'}}[H(Y \mid \mathrm{do}(X = x))]$.
  - `StructuralCausalModel.causalEntropy_eq_varEntropy_of_not_hasTotalCausalEffect`,
    `StructuralCausalModel.hasTotalCausalEffect_of_causalEntropy_ne_varEntropy`:
    if $X$ has no total causal effect on $Y$, then $H_c(Y \mid \mathrm{do}(X \sim X')) = H(Y)$ for
    every intervention protocol $X'$.
  - `StructuralCausalModel.causalEntropy_swap_eq_varEntropy_of_ne`,
    `StructuralCausalModel.causalEntropy_swap_eq_varEntropy_of_ne_or_varEntropy_eq_zero`:
    if $H_c(Y \mid \mathrm{do}(X \sim X')) \ne H(Y)$ for some protocol $X'$ and $X \ne Y$ (or
    $H(X) = 0$), then $H_c(X \mid \mathrm{do}(Y \sim Y')) = H(X)$ for every protocol $Y'$.
- **Causal information gain and specificity (Section 5, Section 6)**:
  - `StructuralCausalModel.causalInfoGain`: causal information gain
    $I_c(Y \mid \mathrm{do}(X \sim X')) := H(Y) - H_c(Y \mid \mathrm{do}(X \sim X'))$.
  - `StructuralCausalModel.hasTotalCausalEffect_of_causalInfoGain_ne_zero`:
    non-zero causal information gain implies a total causal effect $X \to Y$.
  - `StructuralCausalModel.causalInfoGain_eq_zero_or_swap_eq_zero`,
    `StructuralCausalModel.causalInfoGain_eq_zero_or_swap_eq_zero_of_ne_or_varEntropy_eq_zero`:
    for distinct endogenous variables $X \ne Y$ (or $H(X) = 0$), at least one of
    $I_c(Y \mid \mathrm{do}(X \sim X'))$ or $I_c(X \mid \mathrm{do}(Y \sim Y'))$ vanishes.
  - `StructuralCausalModel.uniformCausalEntropy`,
    `StructuralCausalModel.causalSpecificity`: uniform-protocol causal
    entropy and causal mutual information / specificity.
- **Three-variable binary SCM counterexample (Appendix B)**:
  - `Papers.arxiv_2309_07703.bernoulliFin2`, `Papers.arxiv_2309_07703.AppendixBVar`,
    `Papers.arxiv_2309_07703.appendixBSCM`: the three-variable binary SCM on $(M, X, Y)$ with noise
    parameter $q \in [0, 1]$.
  - `Papers.arxiv_2309_07703.hasTotalCausalEffect_appendixBSCM`,
    `Papers.arxiv_2309_07703.not_hasTotalCausalEffect_appendixBSCM_half`,
    `Papers.arxiv_2309_07703.hasTotalCausalEffect_appendixBSCM_iff`,
    `Papers.arxiv_2309_07703.causalEntropy_appendixBSCM_eq_varEntropy`,
    `Papers.arxiv_2309_07703.causalInfoGain_appendixBSCM_eq_zero`,
    `Papers.arxiv_2309_07703.exists_hasTotalCausalEffect_and_forall_causalEntropy_eq_varEntropy`,
    `Papers.arxiv_2309_07703.exists_hasTotalCausalEffect_and_forall_causalInfoGain_eq_zero`,
    `Papers.arxiv_2309_07703.exists_forall_not_causalEntropy_swap_eq_varEntropy`,
    `Papers.arxiv_2309_07703.exists_forall_causalInfoGain_ne_zero_and_swap_ne_zero`:
    proof that the converses of the total-effect implications for causal entropy and causal
    information gain (including uniform-protocol specificity) fail for every
    $q \in [0, 1] \setminus \{1/2\}$ (and fail to have a total causal effect at $q = 1/2$),
    together with counterexamples showing that Corollaries 1 and 2 fail when $X = Y$ and
    $H(X) > 0$.

## Source correspondence

- Definition 7, Eq. (5) (`ecai23_article.tex:357-367`):
  `StructuralCausalModel.postInterventionEntropy`,
  `StructuralCausalModel.causalEntropy`
- Proposition 1, Appendix B (`ecai23_article.tex:374-378, 583-619`):
  `StructuralCausalModel.causalEntropy_eq_varEntropy_of_not_hasTotalCausalEffect`,
  `StructuralCausalModel.hasTotalCausalEffect_of_causalEntropy_ne_varEntropy`,
  `Papers.arxiv_2309_07703.appendixBSCM`,
  `Papers.arxiv_2309_07703.hasTotalCausalEffect_appendixBSCM`,
  `Papers.arxiv_2309_07703.not_hasTotalCausalEffect_appendixBSCM_half`,
  `Papers.arxiv_2309_07703.hasTotalCausalEffect_appendixBSCM_iff`,
  `Papers.arxiv_2309_07703.causalEntropy_appendixBSCM_eq_varEntropy`,
  `Papers.arxiv_2309_07703.exists_hasTotalCausalEffect_and_forall_causalEntropy_eq_varEntropy`
- Corollary 1 (`ecai23_article.tex:387-396`):
  `StructuralCausalModel.causalEntropy_swap_eq_varEntropy_of_ne`,
  `StructuralCausalModel.causalEntropy_swap_eq_varEntropy_of_ne_or_varEntropy_eq_zero`,
  `Papers.arxiv_2309_07703.exists_forall_not_causalEntropy_swap_eq_varEntropy`
- Definition 8, Eq. (6) (`ecai23_article.tex:410-419`):
  `StructuralCausalModel.causalInfoGain`
- Proposition 2 (`ecai23_article.tex:427-435`):
  `StructuralCausalModel.hasTotalCausalEffect_of_causalInfoGain_ne_zero`,
  `Papers.arxiv_2309_07703.causalInfoGain_appendixBSCM_eq_zero`,
  `Papers.arxiv_2309_07703.exists_hasTotalCausalEffect_and_forall_causalInfoGain_eq_zero`
- Corollary 2 (`ecai23_article.tex:437-445`):
  `StructuralCausalModel.causalInfoGain_eq_zero_or_swap_eq_zero`,
  `StructuralCausalModel.causalInfoGain_eq_zero_or_swap_eq_zero_of_ne_or_varEntropy_eq_zero`,
  `Papers.arxiv_2309_07703.exists_forall_causalInfoGain_ne_zero_and_swap_ne_zero`
- Uniform intervention protocols and causal specificity (`ecai23_article.tex:447-449, 504-518`):
  `StructuralCausalModel.uniformCausalEntropy`,
  `StructuralCausalModel.causalSpecificity`,
  `Papers.arxiv_2309_07703.causalSpecificity_appendixBSCM_eq_zero`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Function Relation

namespace Papers.«arxiv_2309_07703»

open InformationTheory

universe u

namespace StructuralCausalModel

variable {V : Type u} [Fintype V] [DecidableEq V] {R : V → Type u} [∀ i, Fintype (R i)]

/-! ### Causal Entropy and Total Causal Effect -/

/-- Pointwise post-intervention base-$2$ entropy
$H(Y \mid \mathrm{do}(X = x)) := H_{Y \sim p^{\mathrm{do}(X = x)}_Y}(Y)$ of endogenous variable $Y$
under the atomic intervention $\mathrm{do}(X = x)$. -/
@[expose] def postInterventionEntropy (C : StructuralCausalModel V R) (Y X : V) (x : R X) : ℝ :=
  shannonEntropyBits (C.postInterventionMarginal X x Y)

/-- Definitional unfolding of `StructuralCausalModel.postInterventionEntropy`. -/
lemma postInterventionEntropy_def (C : StructuralCausalModel V R) (Y X : V) (x : R X) :
    C.postInterventionEntropy Y X x =
      shannonEntropyBits (C.postInterventionMarginal X x Y) := rfl

/-- Pointwise post-intervention entropy $H(Y \mid \mathrm{do}(X = x))$ is nonnegative. -/
theorem postInterventionEntropy_nonneg (C : StructuralCausalModel V R) (Y X : V) (x : R X) :
    0 ≤ C.postInterventionEntropy Y X x :=
  shannonEntropyBits_nonneg (C.postInterventionMarginal X x Y)

/-- Under $\mathrm{do}(X = x)$, the post-intervention entropy of the intervened variable $X$
itself vanishes because $p^{\mathrm{do}(X = x)}_X$ is a point mass at $x$. -/
@[simp, grind =] theorem postInterventionEntropy_self (C : StructuralCausalModel V R)
    (X : V) (x : R X) :
    C.postInterventionEntropy X X x = 0 := by
  rw [postInterventionEntropy_def, postInterventionMarginal_self, shannonEntropyBits_pure]

/-- If $Y$ is not a directed descendant of $X$ in $G^{\mathcal{C}}$, then
$H(Y \mid \mathrm{do}(X = x)) = H(Y)$ for every $x \in R_X$. -/
theorem postInterventionEntropy_eq_varEntropy_of_not_reflTransGen
    (C : StructuralCausalModel V R) {X Y : V} (hnot : ¬ ReflTransGen C.graph.Adj X Y) (x : R X) :
    C.postInterventionEntropy Y X x = C.varEntropy Y := by
  rw [postInterventionEntropy_def, varEntropy_def,
    C.postInterventionMarginal_eq_entailedMarginal_of_not_reflTransGen hnot x]

/-- Causal entropy
$H_c(Y \mid \mathrm{do}(X \sim X')) := \mathbb{E}_{x \sim p_{X'}}[H(Y \mid \mathrm{do}(X = x))]$
of endogenous variable $Y$ given an intervention protocol $p_{X'} : \mathrm{PMF}(R_X)$ over atomic
interventions on $X$. -/
@[expose] def causalEntropy (C : StructuralCausalModel V R) (Y X : V) (protocol : PMF (R X)) : ℝ :=
  ∑ x : R X, (protocol x).toReal * C.postInterventionEntropy Y X x

/-- Definitional unfolding of `StructuralCausalModel.causalEntropy`. -/
lemma causalEntropy_def (C : StructuralCausalModel V R) (Y X : V) (protocol : PMF (R X)) :
    C.causalEntropy Y X protocol =
      ∑ x : R X, (protocol x).toReal * C.postInterventionEntropy Y X x := rfl

/-- Causal entropy $H_c(Y \mid \mathrm{do}(X \sim X'))$ is nonnegative. -/
theorem causalEntropy_nonneg (C : StructuralCausalModel V R) (Y X : V) (protocol : PMF (R X)) :
    0 ≤ C.causalEntropy Y X protocol :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (C.postInterventionEntropy_nonneg Y X x)

/-- For a point-mass intervention protocol $\delta_x$ (`PMF.pure x`), causal entropy reduces to the
pointwise post-intervention entropy $H(Y \mid \mathrm{do}(X = x))$. -/
@[simp, grind =] theorem causalEntropy_pure (C : StructuralCausalModel V R) (Y X : V) (x : R X) :
    C.causalEntropy Y X (PMF.pure x) = C.postInterventionEntropy Y X x := by
  classical
  rw [causalEntropy_def, Finset.sum_eq_single x]
  · simp [PMF.pure_apply]
  · intro x' _ hx'
    simp [PMF.pure_apply, hx']
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- Intervening on $X$ itself under any intervention protocol leaves zero causal entropy
$H_c(X \mid \mathrm{do}(X \sim X')) = 0$. -/
@[simp, grind =] theorem causalEntropy_self (C : StructuralCausalModel V R) (X : V)
    (protocol : PMF (R X)) :
    C.causalEntropy X X protocol = 0 := by
  simp [causalEntropy_def]

/-- If the pointwise post-intervention entropy $H(Y \mid \mathrm{do}(X = x))$ equals a constant $c$
for all $x \in R_X$, then $H_c(Y \mid \mathrm{do}(X \sim X')) = c$ for every intervention protocol
$X'$. -/
theorem causalEntropy_eq_const_of_forall (C : StructuralCausalModel V R) (Y X : V)
    (protocol : PMF (R X)) {c : ℝ} (h : ∀ x : R X, C.postInterventionEntropy Y X x = c) :
    C.causalEntropy Y X protocol = c := by
  rw [C.causalEntropy_def]
  simp_rw [h, ← Finset.sum_mul, protocol.sum_toReal_eq_one, one_mul]

/-- If there is no total causal effect of $X$ on $Y$ in $\mathcal{C}$, then
$H_c(Y \mid \mathrm{do}(X \sim X')) = H(Y)$ for every intervention protocol $X'$ for $X$. -/
theorem causalEntropy_eq_varEntropy_of_not_hasTotalCausalEffect
    (C : StructuralCausalModel V R) {X Y : V} (h : ¬ C.HasTotalCausalEffect X Y)
    (protocol : PMF (R X)) :
    C.causalEntropy Y X protocol = C.varEntropy Y := by
  refine C.causalEntropy_eq_const_of_forall Y X protocol fun x ↦ ?_
  rw [postInterventionEntropy_def, varEntropy_def, (C.not_hasTotalCausalEffect_iff X Y).mp h x]

/-- If $H_c(Y \mid \mathrm{do}(X \sim X')) \ne H(Y)$ for some intervention protocol $X'$ for $X$,
then $X$ has a total causal effect on $Y$. -/
theorem hasTotalCausalEffect_of_causalEntropy_ne_varEntropy
    (C : StructuralCausalModel V R) {X Y : V} {protocol : PMF (R X)}
    (h : C.causalEntropy Y X protocol ≠ C.varEntropy Y) :
    C.HasTotalCausalEffect X Y := by
  by_contra hnot
  exact h (C.causalEntropy_eq_varEntropy_of_not_hasTotalCausalEffect hnot protocol)

/-- For any distinct endogenous variables $X \ne Y$, if
$H_c(Y \mid \mathrm{do}(X \sim X')) \ne H(Y)$ for some intervention protocol $X'$ for $X$, then
$H_c(X \mid \mathrm{do}(Y \sim Y')) = H(X)$ for every intervention protocol $Y'$ for $Y$. -/
theorem causalEntropy_swap_eq_varEntropy_of_ne
    (C : StructuralCausalModel V R) {X Y : V} (hXY : X ≠ Y) {protocolX : PMF (R X)}
    (h : C.causalEntropy Y X protocolX ≠ C.varEntropy Y) (protocolY : PMF (R Y)) :
    C.causalEntropy X Y protocolY = C.varEntropy X :=
  C.causalEntropy_eq_varEntropy_of_not_hasTotalCausalEffect
    ((C.hasTotalCausalEffect_of_causalEntropy_ne_varEntropy h).not_symm hXY) protocolY

/-- Sharp form of Corollary 1: if $X \ne Y$ or $H(X) = 0$, and
$H_c(Y \mid \mathrm{do}(X \sim X')) \ne H(Y)$ for some intervention protocol $X'$ for $X$, then
$H_c(X \mid \mathrm{do}(Y \sim Y')) = H(X)$ for every intervention protocol $Y'$ for $Y$. -/
theorem causalEntropy_swap_eq_varEntropy_of_ne_or_varEntropy_eq_zero
    (C : StructuralCausalModel V R) {X Y : V} (h : X ≠ Y ∨ C.varEntropy X = 0)
    {protocolX : PMF (R X)} (hH : C.causalEntropy Y X protocolX ≠ C.varEntropy Y)
    (protocolY : PMF (R Y)) :
    C.causalEntropy X Y protocolY = C.varEntropy X := by
  rcases eq_or_ne X Y with rfl | hXY
  · rcases h with hne | h0
    · exact False.elim (hne rfl)
    · exfalso
      apply hH
      rw [C.causalEntropy_self, h0]
  · exact C.causalEntropy_swap_eq_varEntropy_of_ne hXY hH protocolY

/-! ### Causal Information Gain and Specificity -/

/-- Causal information gain
$I_c(Y \mid \mathrm{do}(X \sim X')) := H(Y) - H_c(Y \mid \mathrm{do}(X \sim X'))$ of $Y$ for $X$
given an intervention protocol $p_{X'} : \mathrm{PMF}(R_X)$. -/
@[expose] def causalInfoGain (C : StructuralCausalModel V R) (Y X : V) (protocol : PMF (R X)) : ℝ :=
  C.varEntropy Y - C.causalEntropy Y X protocol

/-- Definitional unfolding of `StructuralCausalModel.causalInfoGain`. -/
lemma causalInfoGain_def (C : StructuralCausalModel V R) (Y X : V) (protocol : PMF (R X)) :
    C.causalInfoGain Y X protocol = C.varEntropy Y - C.causalEntropy Y X protocol := rfl

/-- For a point-mass intervention protocol $\delta_x$ (`PMF.pure x`), causal information gain
equals $H(Y) - H(Y \mid \mathrm{do}(X = x))$. -/
@[simp, grind =] theorem causalInfoGain_pure (C : StructuralCausalModel V R) (Y X : V) (x : R X) :
    C.causalInfoGain Y X (PMF.pure x) = C.varEntropy Y - C.postInterventionEntropy Y X x := by
  rw [causalInfoGain_def, causalEntropy_pure]

/-- The causal information gain of intervening on $X$ itself under any protocol equals $H(X)$. -/
@[simp, grind =] theorem causalInfoGain_self (C : StructuralCausalModel V R) (X : V)
    (protocol : PMF (R X)) :
    C.causalInfoGain X X protocol = C.varEntropy X := by
  rw [causalInfoGain_def, causalEntropy_self, sub_zero]

/-- Causal information gain vanishes if and only if causal entropy equals prior entropy:
$I_c(Y \mid \mathrm{do}(X \sim X')) = 0 \iff H_c(Y \mid \mathrm{do}(X \sim X')) = H(Y)$. -/
theorem causalInfoGain_eq_zero_iff (C : StructuralCausalModel V R) (Y X : V)
    (protocol : PMF (R X)) :
    C.causalInfoGain Y X protocol = 0 ↔ C.causalEntropy Y X protocol = C.varEntropy Y := by
  rw [C.causalInfoGain_def, sub_eq_zero, eq_comm]

/-- Causal information gain is non-zero if and only if causal entropy differs from prior entropy:
$I_c(Y \mid \mathrm{do}(X \sim X')) \ne 0 \iff H_c(Y \mid \mathrm{do}(X \sim X')) \ne H(Y)$. -/
theorem causalInfoGain_ne_zero_iff (C : StructuralCausalModel V R) (Y X : V)
    (protocol : PMF (R X)) :
    C.causalInfoGain Y X protocol ≠ 0 ↔ C.causalEntropy Y X protocol ≠ C.varEntropy Y :=
  (C.causalInfoGain_eq_zero_iff Y X protocol).not

/-- If $X$ has no total causal effect on $Y$, then $I_c(Y \mid \mathrm{do}(X \sim X')) = 0$ for
every intervention protocol $X'$ for $X$. -/
theorem causalInfoGain_eq_zero_of_not_hasTotalCausalEffect
    (C : StructuralCausalModel V R) {X Y : V} (h : ¬ C.HasTotalCausalEffect X Y)
    (protocol : PMF (R X)) :
    C.causalInfoGain Y X protocol = 0 :=
  (C.causalInfoGain_eq_zero_iff Y X protocol).mpr
    (C.causalEntropy_eq_varEntropy_of_not_hasTotalCausalEffect h protocol)

/-- If $I_c(Y \mid \mathrm{do}(X \sim X')) \ne 0$ for some intervention protocol $X'$ for $X$,
then $X$ has a total causal effect on $Y$ ($X \to Y$). -/
theorem hasTotalCausalEffect_of_causalInfoGain_ne_zero
    (C : StructuralCausalModel V R) {X Y : V} {protocol : PMF (R X)}
    (h : C.causalInfoGain Y X protocol ≠ 0) :
    C.HasTotalCausalEffect X Y :=
  C.hasTotalCausalEffect_of_causalEntropy_ne_varEntropy
    ((C.causalInfoGain_ne_zero_iff Y X protocol).mp h)

/-- For any distinct endogenous variables $X \ne Y$ and any intervention protocols $X'$ and $Y'$
for $X$ and $Y$, at least one of $I_c(Y \mid \mathrm{do}(X \sim X'))$ or
$I_c(X \mid \mathrm{do}(Y \sim Y'))$ is zero. -/
theorem causalInfoGain_eq_zero_or_swap_eq_zero
    (C : StructuralCausalModel V R) {X Y : V} (hXY : X ≠ Y)
    (protocolX : PMF (R X)) (protocolY : PMF (R Y)) :
    C.causalInfoGain Y X protocolX = 0 ∨ C.causalInfoGain X Y protocolY = 0 := by
  by_cases h : C.causalInfoGain Y X protocolX = 0
  · exact Or.inl h
  · refine Or.inr ((C.causalInfoGain_eq_zero_iff X Y protocolY).mpr ?_)
    exact C.causalEntropy_swap_eq_varEntropy_of_ne hXY
      ((C.causalInfoGain_ne_zero_iff Y X protocolX).mp h) protocolY

/-- Sharp form of Corollary 2: if $X \ne Y$ or $H(X) = 0$, then for any intervention protocols
$X'$ and $Y'$, at least one of $I_c(Y \mid \mathrm{do}(X \sim X'))$ or
$I_c(X \mid \mathrm{do}(Y \sim Y'))$ is zero. -/
theorem causalInfoGain_eq_zero_or_swap_eq_zero_of_ne_or_varEntropy_eq_zero
    (C : StructuralCausalModel V R) {X Y : V} (h : X ≠ Y ∨ C.varEntropy X = 0)
    (protocolX : PMF (R X)) (protocolY : PMF (R Y)) :
    C.causalInfoGain Y X protocolX = 0 ∨ C.causalInfoGain X Y protocolY = 0 := by
  by_cases h0 : C.causalInfoGain Y X protocolX = 0
  · exact Or.inl h0
  · refine Or.inr ((C.causalInfoGain_eq_zero_iff X Y protocolY).mpr ?_)
    exact C.causalEntropy_swap_eq_varEntropy_of_ne_or_varEntropy_eq_zero h
      ((C.causalInfoGain_ne_zero_iff Y X protocolX).mp h0) protocolY

/-- Causal entropy under the uniform intervention protocol `PMF.uniformFintype (R X)` on a
nonempty finite range $R_X$. -/
@[expose] def uniformCausalEntropy (C : StructuralCausalModel V R) (Y X : V) [Nonempty (R X)] : ℝ :=
  C.causalEntropy Y X (PMF.uniformFintype (R X))

/-- Definitional unfolding of `StructuralCausalModel.uniformCausalEntropy`. -/
lemma uniformCausalEntropy_def (C : StructuralCausalModel V R) (Y X : V) [Nonempty (R X)] :
    C.uniformCausalEntropy Y X = C.causalEntropy Y X (PMF.uniformFintype (R X)) := rfl

/-- Causal information gain under the uniform intervention protocol `PMF.uniformFintype (R X)`
(corresponding to Griffiths et al.'s causal mutual information / specificity). -/
@[expose] def causalSpecificity (C : StructuralCausalModel V R) (Y X : V) [Nonempty (R X)] : ℝ :=
  C.causalInfoGain Y X (PMF.uniformFintype (R X))

/-- Definitional unfolding of `StructuralCausalModel.causalSpecificity`. -/
lemma causalSpecificity_def (C : StructuralCausalModel V R) (Y X : V) [Nonempty (R X)] :
    C.causalSpecificity Y X = C.causalInfoGain Y X (PMF.uniformFintype (R X)) := rfl

/-- Causal specificity is the difference between prior entropy $H(Y)$ and uniform-protocol causal
entropy. -/
theorem causalSpecificity_eq_varEntropy_sub_uniformCausalEntropy
    (C : StructuralCausalModel V R) (Y X : V) [Nonempty (R X)] :
    C.causalSpecificity Y X = C.varEntropy Y - C.uniformCausalEntropy Y X := rfl

/-- Non-zero causal specificity implies a total causal effect $X \to Y$. -/
theorem hasTotalCausalEffect_of_causalSpecificity_ne_zero
    (C : StructuralCausalModel V R) {X Y : V} [Nonempty (R X)]
    (h : C.causalSpecificity Y X ≠ 0) :
    C.HasTotalCausalEffect X Y :=
  C.hasTotalCausalEffect_of_causalInfoGain_ne_zero h

omit [DecidableEq V] [∀ i, Fintype (R i)] in
/-- The coordinate projection of `C.jointNoiseDist` onto variable $i$ is `C.noiseDist i`. -/
theorem map_coord_jointNoiseDist (C : StructuralCausalModel V R) (i : V) :
    C.jointNoiseDist.map (fun n ↦ n i) = C.noiseDist i := by
  classical
  ext xi
  rw [PMF.map_apply, tsum_fintype]
  let S := ∀ j : {k : V // k ≠ i}, C.NoiseRange j.1
  let eOrig : (C.NoiseRange i × S) ≃ (∀ j, C.NoiseRange j) :=
    { toFun := fun ⟨ni, s⟩ j ↦ if hj : j = i then cast (congrArg C.NoiseRange hj.symm) ni
        else s ⟨j, hj⟩
      invFun := fun n ↦ (n i, fun j ↦ n j.1)
      left_inv := fun ⟨ni, s⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
      right_inv := fun n ↦ funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  rw [← eOrig.sum_comp, Fintype.sum_prod_type]
  have hProdOrig : ∀ (ni : C.NoiseRange i) (s : S),
      C.jointNoiseDist (eOrig (ni, s)) =
        C.noiseDist i ni * ∏ j : {k : V // k ≠ i}, C.noiseDist j.1 (s j) := fun ni s ↦ by
    rw [jointNoiseDist_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [eOrig]
    · refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [eOrig, hne]
  have hSumS : ∑ s : S, ∏ j : {k : V // k ≠ i}, C.noiseDist j.1 (s j) = 1 := by
    let pS : PMF S := PMF.pi fun j : {k : V // k ≠ i} ↦ C.noiseDist j.1
    exact (tsum_fintype fun s ↦ pS s).symm.trans pS.tsum_coe
  rw [Finset.sum_eq_single xi]
  · simp_rw [hProdOrig xi]
    have he : ∀ s : S, (if xi = eOrig (xi, s) i then C.noiseDist i xi *
        ∏ j : {k : V // k ≠ i}, C.noiseDist j.1 (s j) else 0) =
      C.noiseDist i xi * ∏ j : {k : V // k ≠ i}, C.noiseDist j.1 (s j) := fun s ↦ by
      simp [eOrig]
    simp_rw [he, ← Finset.mul_sum, hSumS, mul_one]
  · intro ni _ hni
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have he : eOrig (ni, s) i = ni := by simp [eOrig]
    simp [he, hni.symm]
  · intro h; exact False.elim (h (Finset.mem_univ xi))

omit [DecidableEq V] [∀ i, Fintype (R i)] in
/-- Pushing forward `C.jointNoiseDist` by `g ∘ (fun n ↦ n i)` equals `(C.noiseDist i).map g`. -/
theorem map_comp_coord_jointNoiseDist {β : Type*} (C : StructuralCausalModel V R) (i : V)
    (g : C.NoiseRange i → β) :
    C.jointNoiseDist.map (fun n ↦ g (n i)) = (C.noiseDist i).map g := by
  change C.jointNoiseDist.map (g ∘ fun n ↦ n i) = _
  rw [← PMF.map_comp, C.map_coord_jointNoiseDist i]

end StructuralCausalModel

/-! ### Three-Variable Binary SCM Counterexample (Appendix B) -/

/-- Any directed graph admitting a strictly increasing rank function into `ℕ` is acyclic. -/
theorem isAcyclic_of_rank {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ {u v : V}, D.Adj u v → f u < f v) : D.IsAcyclic := by
  have htrans : ∀ {u v : V}, TransGen D.Adj u v → f u < f v := by
    intro u v huv
    induction huv with
    | single hadj => exact hf hadj
    | tail _ hadj ih => exact ih.trans (hf hadj)
  exact fun v hv ↦ lt_irrefl (f v) (htrans hv)

/-- Bernoulli distribution $\mathrm{Bern}(q)$ on `Fin 2` ($0$ with probability $1 - q$, $1$ with
probability $q$) for $q \in [0, 1]$. -/
@[expose] def bernoulliFin2 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype
    (fun i : Fin 2 ↦ if i = 1 then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
    (by
      rw [Fin.sum_univ_two]
      dsimp
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `bernoulliFin2`. -/
lemma bernoulliFin2_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliFin2 q hq0 hq1 =
      PMF.ofFintype
        (fun i : Fin 2 ↦ if i = 1 then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
        (by
          rw [Fin.sum_univ_two]
          dsimp
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel,
            ENNReal.ofReal_one]) := rfl

/-- Evaluation of `bernoulliFin2 q hq0 hq1` at $0 \in \mathrm{Fin}\ 2$. -/
@[simp, grind =] lemma bernoulliFin2_apply_zero (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliFin2 q hq0 hq1 0 = ENNReal.ofReal (1 - q) := rfl

/-- Evaluation of `bernoulliFin2 q hq0 hq1` at $1 \in \mathrm{Fin}\ 2$. -/
@[simp, grind =] lemma bernoulliFin2_apply_one (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliFin2 q hq0 hq1 1 = ENNReal.ofReal q := rfl

/-- Real mass `(bernoulliFin2 q hq0 hq1 0).toReal = 1 - q`. -/
lemma toReal_bernoulliFin2_zero (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliFin2 q hq0 hq1 0).toReal = 1 - q :=
  ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)

/-- Real mass `(bernoulliFin2 q hq0 hq1 1).toReal = q`. -/
lemma toReal_bernoulliFin2_one (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliFin2 q hq0 hq1 1).toReal = q :=
  ENNReal.toReal_ofReal hq0

/-- Two Bernoulli distributions on `Fin 2` are equal if and only if their parameters coincide. -/
theorem bernoulliFin2_eq_iff {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) :
    bernoulliFin2 q₁ hq₁0 hq₁1 = bernoulliFin2 q₂ hq₂0 hq₂1 ↔ q₁ = q₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h1 := congrArg (fun p : PMF (Fin 2) ↦ (p 1).toReal) h
  simpa [hq₁0, hq₂0] using h1

/-- Flipping `0 ↔ 1` via `(· + 1)` on `Fin 2` pushes `bernoulliFin2 q` to
`bernoulliFin2 (1 - q)`. -/
theorem map_add_one_bernoulliFin2 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliFin2 q hq0 hq1).map (fun x : Fin 2 ↦ x + 1) =
      bernoulliFin2 (1 - q) (sub_nonneg.mpr hq1) (sub_le_self 1 hq0) := by
  ext i
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
  fin_cases i
  · dsimp
    simp [sub_sub_cancel]
  · dsimp
    simp

/-- Base-$2$ Shannon entropy of $\mathrm{Bern}(q)$ is symmetric under $q \mapsto 1 - q$:
$H(\mathrm{Bern}(1 - q)) = H(\mathrm{Bern}(q))$. -/
theorem shannonEntropyBits_bernoulliFin2_one_sub (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    shannonEntropyBits (bernoulliFin2 (1 - q) (sub_nonneg.mpr hq1) (sub_le_self 1 hq0)) =
      shannonEntropyBits (bernoulliFin2 q hq0 hq1) := by
  rw [shannonEntropyBits_def, shannonEntropyBits_def, pmfEntropyBase_def, pmfEntropyBase_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [sub_sub_cancel, add_comm]

/-- Endogenous variable indices $\{M, X, Y\}$ of the three-variable binary SCM counterexample from
Appendix B. -/
inductive AppendixBVar : Type
  /-- Binary confounder / mediator parent $M$. -/
  | M : AppendixBVar
  /-- Binary cause variable $X$. -/
  | X : AppendixBVar
  /-- Binary effect variable $Y$. -/
  | Y : AppendixBVar
  deriving DecidableEq

instance instFintypeAppendixBVar : Fintype AppendixBVar where
  elems := {.M, .X, .Y}
  complete v := by cases v <;> simp

/-- Topological index `AppendixBVar ≃ Fin 3` mapping `M ↦ 0`, `X ↦ 1`, `Y ↦ 2`. -/
@[expose] def appendixBVarEquivFin3 : AppendixBVar ≃ Fin 3 where
  toFun
    | .M => 0
    | .X => 1
    | .Y => 2
  invFun
    | ⟨0, _⟩ => .M
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Causal graph $G^{\mathcal{C}}$ of the Appendix B SCM on $\{M, X, Y\}$ with directed edges
$M \to X$, $M \to Y$, and $X \to Y$. -/
@[expose] def appendixBGraph : Digraph AppendixBVar where
  Adj u v :=
    match u, v with
    | .M, .X => True
    | .M, .Y => True
    | .X, .Y => True
    | _, _ => False

/-- The causal graph `appendixBGraph` is acyclic (a DAG). -/
theorem isAcyclic_appendixBGraph : appendixBGraph.IsAcyclic := by
  refine isAcyclic_of_rank (f := fun v ↦ (appendixBVarEquivFin3 v).val) ?_
  intro u v huv
  cases u <;> cases v <;> simp [appendixBGraph, appendixBVarEquivFin3] at huv ⊢

/-- The three-variable binary SCM $\mathcal{C}_q$ on $\{M, X, Y\}$ with parameter $q \in [0, 1]$:
- $f_M(N_M) = N_M$,
- $f_X(M, N_X) = (N_X + 1) \bmod 2$ if $M = 1$ and $N_X$ if $M = 0$,
- $f_Y(M, X) = X$ if $M = 1$ and $(X + 1) \bmod 2$ if $M = 0$,
- $N_M, N_X \sim \mathrm{Bern}(q)$ (and $N_Y \sim \delta_0$). -/
@[expose] def appendixBSCM (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    StructuralCausalModel AppendixBVar (fun _ ↦ Fin 2) where
  NoiseRange _ := Fin 2
  graph := appendixBGraph
  isAcyclic := isAcyclic_appendixBGraph
  assign v parents noise :=
    match v with
    | .M => noise
    | .X =>
        let m := parents ⟨.M, Digraph.mem_inNeighborSet_iff.mpr trivial⟩
        if m = 1 then noise + 1 else noise
    | .Y =>
        let m := parents ⟨.M, Digraph.mem_inNeighborSet_iff.mpr trivial⟩
        let x := parents ⟨.X, Digraph.mem_inNeighborSet_iff.mpr trivial⟩
        if m = 1 then x else x + 1
  noiseDist
    | .M => bernoulliFin2 q hq0 hq1
    | .X => bernoulliFin2 q hq0 hq1
    | .Y => PMF.pure 0

/-- Evaluation of $M$ on noise realization $n$ in `appendixBSCM`: $M = N_M$. -/
@[simp, grind =] theorem evalNoise_appendixBSCM_M (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : AppendixBVar → Fin 2) :
    (appendixBSCM q hq0 hq1).evalNoise n .M = n .M := by
  rw [(appendixBSCM q hq0 hq1).evalNoise_apply n .M]
  rfl

/-- Evaluation of $X$ on noise realization $n$ in `appendixBSCM`:
$X = N_X + 1$ when $N_M = 1$, and $X = N_X$ when $N_M = 0$. -/
@[simp, grind =] theorem evalNoise_appendixBSCM_X (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : AppendixBVar → Fin 2) :
    (appendixBSCM q hq0 hq1).evalNoise n .X =
      if n .M = 1 then n .X + 1 else n .X := by
  rw [(appendixBSCM q hq0 hq1).evalNoise_apply n .X]
  change (if (appendixBSCM q hq0 hq1).evalNoise n .M = 1 then n .X + 1 else n .X) = _
  rw [evalNoise_appendixBSCM_M]

/-- Evaluation of $Y$ on noise realization $n$ in `appendixBSCM`: in both cases $N_M = 1$ and
$N_M = 0$, the mediation through $M$ and $X$ cancels $N_M$, yielding $Y = (N_X + 1) \bmod 2$. -/
@[simp, grind =] theorem evalNoise_appendixBSCM_Y (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : AppendixBVar → Fin 2) :
    (appendixBSCM q hq0 hq1).evalNoise n .Y = n .X + 1 := by
  rw [(appendixBSCM q hq0 hq1).evalNoise_apply n .Y]
  change (if (appendixBSCM q hq0 hq1).evalNoise n .M = 1 then
      (appendixBSCM q hq0 hq1).evalNoise n .X
    else (appendixBSCM q hq0 hq1).evalNoise n .X + 1) = n .X + 1
  rw [evalNoise_appendixBSCM_M, evalNoise_appendixBSCM_X]
  generalize n .M = m, n .X = x
  fin_cases m <;> fin_cases x <;> decide

/-- Under the atomic intervention $\mathrm{do}(X = 0)$ on `appendixBSCM`, $Y$ evaluates to
$N_M + 1$. -/
@[simp, grind =] theorem intervenedEval_appendixBSCM_X_zero_Y (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : AppendixBVar → Fin 2) :
    (appendixBSCM q hq0 hq1).intervenedEval .X 0 n .Y = n .M + 1 := by
  have hM : (appendixBSCM q hq0 hq1).intervenedEval .X 0 n .M = n .M := by
    rw [(appendixBSCM q hq0 hq1).intervenedEval_of_ne .X 0 n (by decide)]
    rfl
  rw [(appendixBSCM q hq0 hq1).intervenedEval_of_ne .X 0 n (by decide)]
  change (if (appendixBSCM q hq0 hq1).intervenedEval .X 0 n .M = 1 then
      (appendixBSCM q hq0 hq1).intervenedEval .X 0 n .X
    else (appendixBSCM q hq0 hq1).intervenedEval .X 0 n .X + 1) = n .M + 1
  rw [hM, (appendixBSCM q hq0 hq1).intervenedEval_self .X 0 n]
  generalize n .M = m
  fin_cases m <;> decide

/-- Under the atomic intervention $\mathrm{do}(X = 1)$ on `appendixBSCM`, $Y$ evaluates to $N_M$. -/
@[simp, grind =] theorem intervenedEval_appendixBSCM_X_one_Y (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : AppendixBVar → Fin 2) :
    (appendixBSCM q hq0 hq1).intervenedEval .X 1 n .Y = n .M := by
  have hM : (appendixBSCM q hq0 hq1).intervenedEval .X 1 n .M = n .M := by
    rw [(appendixBSCM q hq0 hq1).intervenedEval_of_ne .X 1 n (by decide)]
    rfl
  rw [(appendixBSCM q hq0 hq1).intervenedEval_of_ne .X 1 n (by decide)]
  change (if (appendixBSCM q hq0 hq1).intervenedEval .X 1 n .M = 1 then
      (appendixBSCM q hq0 hq1).intervenedEval .X 1 n .X
    else (appendixBSCM q hq0 hq1).intervenedEval .X 1 n .X + 1) = n .M
  rw [hM, (appendixBSCM q hq0 hq1).intervenedEval_self .X 1 n]
  generalize n .M = m
  fin_cases m <;> decide

/-- In `appendixBSCM q hq0 hq1`, the observational marginal distribution of $Y$ is
$\mathrm{Bern}(1 - q)$. -/
theorem entailedMarginal_appendixBSCM_Y (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (appendixBSCM q hq0 hq1).entailedMarginal .Y =
      bernoulliFin2 (1 - q) (sub_nonneg.mpr hq1) (sub_le_self 1 hq0) := by
  rw [StructuralCausalModel.entailedMarginal_eq_map_jointNoiseDist]
  have hfun : (fun n : AppendixBVar → Fin 2 ↦
        (appendixBSCM q hq0 hq1).evalNoise n .Y) =
      (fun n : AppendixBVar → Fin 2 ↦ (fun x : Fin 2 ↦ x + 1) (n .X)) := by
    funext n
    exact evalNoise_appendixBSCM_Y q hq0 hq1 n
  have hmap : (appendixBSCM q hq0 hq1).jointNoiseDist.map
        (fun n ↦ (appendixBSCM q hq0 hq1).evalNoise n .Y) =
      (appendixBSCM q hq0 hq1).jointNoiseDist.map (fun n ↦ (fun x : Fin 2 ↦ x + 1) (n .X)) :=
    congrArg (PMF.map · (appendixBSCM q hq0 hq1).jointNoiseDist) hfun
  have hcomp : (appendixBSCM q hq0 hq1).jointNoiseDist.map
        (fun n ↦ (fun x : Fin 2 ↦ x + 1) (n .X)) =
      (bernoulliFin2 q hq0 hq1).map (fun x : Fin 2 ↦ x + 1) :=
    (appendixBSCM q hq0 hq1).map_comp_coord_jointNoiseDist .X (fun x : Fin 2 ↦ x + 1)
  exact (hmap.trans hcomp).trans (map_add_one_bernoulliFin2 q hq0 hq1)

/-- In `appendixBSCM q hq0 hq1`, the post-intervention marginal $p^{\mathrm{do}(X = 0)}_Y$ is
$\mathrm{Bern}(1 - q)$. -/
theorem postInterventionMarginal_appendixBSCM_X_zero_Y (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (appendixBSCM q hq0 hq1).postInterventionMarginal .X 0 .Y =
      bernoulliFin2 (1 - q) (sub_nonneg.mpr hq1) (sub_le_self 1 hq0) := by
  rw [StructuralCausalModel.postInterventionMarginal_eq_map_jointNoiseDist]
  have hfun : (fun n : AppendixBVar → Fin 2 ↦
        (appendixBSCM q hq0 hq1).intervenedEval .X 0 n .Y) =
      (fun n : AppendixBVar → Fin 2 ↦ (fun x : Fin 2 ↦ x + 1) (n .M)) := by
    funext n
    exact intervenedEval_appendixBSCM_X_zero_Y q hq0 hq1 n
  have hmap : (appendixBSCM q hq0 hq1).jointNoiseDist.map
        (fun n ↦ (appendixBSCM q hq0 hq1).intervenedEval .X 0 n .Y) =
      (appendixBSCM q hq0 hq1).jointNoiseDist.map (fun n ↦ (fun x : Fin 2 ↦ x + 1) (n .M)) :=
    congrArg (PMF.map · (appendixBSCM q hq0 hq1).jointNoiseDist) hfun
  have hcomp : (appendixBSCM q hq0 hq1).jointNoiseDist.map
        (fun n ↦ (fun x : Fin 2 ↦ x + 1) (n .M)) =
      (bernoulliFin2 q hq0 hq1).map (fun x : Fin 2 ↦ x + 1) :=
    (appendixBSCM q hq0 hq1).map_comp_coord_jointNoiseDist .M (fun x : Fin 2 ↦ x + 1)
  exact (hmap.trans hcomp).trans (map_add_one_bernoulliFin2 q hq0 hq1)

/-- In `appendixBSCM q hq0 hq1`, the post-intervention marginal $p^{\mathrm{do}(X = 1)}_Y$ is
$\mathrm{Bern}(q)$. -/
theorem postInterventionMarginal_appendixBSCM_X_one_Y (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (appendixBSCM q hq0 hq1).postInterventionMarginal .X 1 .Y =
      bernoulliFin2 q hq0 hq1 := by
  rw [StructuralCausalModel.postInterventionMarginal_eq_map_jointNoiseDist]
  have hfun : (fun n : AppendixBVar → Fin 2 ↦
        (appendixBSCM q hq0 hq1).intervenedEval .X 1 n .Y) =
      (fun n : AppendixBVar → Fin 2 ↦ n .M) := by
    funext n
    exact intervenedEval_appendixBSCM_X_one_Y q hq0 hq1 n
  have hmap : (appendixBSCM q hq0 hq1).jointNoiseDist.map
        (fun n ↦ (appendixBSCM q hq0 hq1).intervenedEval .X 1 n .Y) =
      (appendixBSCM q hq0 hq1).jointNoiseDist.map (fun n ↦ n .M) :=
    congrArg (PMF.map · (appendixBSCM q hq0 hq1).jointNoiseDist) hfun
  exact hmap.trans ((appendixBSCM q hq0 hq1).map_coord_jointNoiseDist .M)

/-- For every $q \in [0, 1]$ with $q \ne 1/2$, $X$ has a total causal effect on $Y$ in
`appendixBSCM q hq0 hq1` because $p^{\mathrm{do}(X = 1)}_Y = \mathrm{Bern}(q) \ne
\mathrm{Bern}(1 - q) = p_Y$. -/
theorem hasTotalCausalEffect_appendixBSCM {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq_half : q ≠ 1 / 2) :
    (appendixBSCM q hq0 hq1).HasTotalCausalEffect .X .Y := by
  refine ⟨1, ?_⟩
  rw [postInterventionMarginal_appendixBSCM_X_one_Y, entailedMarginal_appendixBSCM_Y,
    Ne, bernoulliFin2_eq_iff]
  intro h
  exact hq_half (by linarith)

/-- At $q = 1 / 2$, $\mathrm{Bern}(1 - q) = \mathrm{Bern}(q) = \mathrm{Bern}(1 / 2)$, so $X$ has
no total causal effect on $Y$ in `appendixBSCM (1 / 2)`. -/
theorem not_hasTotalCausalEffect_appendixBSCM_half :
    ¬ (appendixBSCM (1 / 2) (by norm_num) (by norm_num)).HasTotalCausalEffect .X .Y := by
  rw [StructuralCausalModel.not_hasTotalCausalEffect_iff]
  intro x
  fin_cases x
  · change (appendixBSCM (1 / 2) (by norm_num) (by norm_num)).postInterventionMarginal .X 0 .Y = _
    rw [postInterventionMarginal_appendixBSCM_X_zero_Y, entailedMarginal_appendixBSCM_Y]
  · change (appendixBSCM (1 / 2) (by norm_num) (by norm_num)).postInterventionMarginal .X 1 .Y = _
    rw [postInterventionMarginal_appendixBSCM_X_one_Y, entailedMarginal_appendixBSCM_Y,
      bernoulliFin2_eq_iff]
    norm_num

/-- Sharp characterization of total causal effect in `appendixBSCM q`: $X \to Y$ holds if and
only if $q \ne 1 / 2$. -/
theorem hasTotalCausalEffect_appendixBSCM_iff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (appendixBSCM q hq0 hq1).HasTotalCausalEffect .X .Y ↔ q ≠ 1 / 2 := by
  constructor
  · intro h hhalf
    subst hhalf
    exact not_hasTotalCausalEffect_appendixBSCM_half h
  · exact hasTotalCausalEffect_appendixBSCM hq0 hq1

/-- For every $q \in [0, 1]$ and every $x \in \mathrm{Fin}\ 2$, the pointwise post-intervention
entropy $H(Y \mid \mathrm{do}(X = x))$ in `appendixBSCM q hq0 hq1` equals the prior entropy
$H(Y)$. -/
theorem postInterventionEntropy_appendixBSCM_eq_varEntropy (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Fin 2) :
    (appendixBSCM q hq0 hq1).postInterventionEntropy .Y .X x =
      (appendixBSCM q hq0 hq1).varEntropy .Y := by
  rw [StructuralCausalModel.postInterventionEntropy_def, StructuralCausalModel.varEntropy_def,
    entailedMarginal_appendixBSCM_Y]
  fin_cases x
  · change shannonEntropyBits
      ((appendixBSCM q hq0 hq1).postInterventionMarginal .X 0 .Y) = _
    rw [postInterventionMarginal_appendixBSCM_X_zero_Y]
  · change shannonEntropyBits
      ((appendixBSCM q hq0 hq1).postInterventionMarginal .X 1 .Y) = _
    rw [postInterventionMarginal_appendixBSCM_X_one_Y,
      shannonEntropyBits_bernoulliFin2_one_sub]

/-- For every $q \in [0, 1]$ and every intervention protocol $X'$, the causal entropy
$H_c(Y \mid \mathrm{do}(X \sim X'))$ in `appendixBSCM q hq0 hq1` equals the prior entropy $H(Y)$. -/
theorem causalEntropy_appendixBSCM_eq_varEntropy (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (protocol : PMF (Fin 2)) :
    (appendixBSCM q hq0 hq1).causalEntropy .Y .X protocol =
      (appendixBSCM q hq0 hq1).varEntropy .Y :=
  (appendixBSCM q hq0 hq1).causalEntropy_eq_const_of_forall .Y .X protocol
    (postInterventionEntropy_appendixBSCM_eq_varEntropy q hq0 hq1)

/-- For every $q \in [0, 1]$ and every intervention protocol $X'$, the causal information gain
$I_c(Y \mid \mathrm{do}(X \sim X'))$ in `appendixBSCM q hq0 hq1` vanishes. -/
theorem causalInfoGain_appendixBSCM_eq_zero (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (protocol : PMF (Fin 2)) :
    (appendixBSCM q hq0 hq1).causalInfoGain .Y .X protocol = 0 :=
  ((appendixBSCM q hq0 hq1).causalInfoGain_eq_zero_iff .Y .X protocol).mpr
    (causalEntropy_appendixBSCM_eq_varEntropy q hq0 hq1 protocol)

/-- For every $q \in [0, 1]$, the uniform-protocol causal specificity of $X$ on $Y$ in
`appendixBSCM q hq0 hq1` vanishes. -/
theorem causalSpecificity_appendixBSCM_eq_zero (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (appendixBSCM q hq0 hq1).causalSpecificity .Y .X = 0 :=
  causalInfoGain_appendixBSCM_eq_zero q hq0 hq1 (PMF.uniformFintype (Fin 2))

/-- There exist a discrete SCM $\mathcal{C}$ and distinct endogenous variables $v_1 \ne v_2$ such
that $v_1$ has a total causal effect on $v_2$, yet
$H_c(v_2 \mid \mathrm{do}(v_1 \sim X')) = H(v_2)$ for every intervention protocol $X'$. -/
theorem exists_hasTotalCausalEffect_and_forall_causalEntropy_eq_varEntropy :
    ∃ (C : StructuralCausalModel AppendixBVar (fun _ ↦ Fin 2)) (v₁ v₂ : AppendixBVar),
      v₁ ≠ v₂ ∧ C.HasTotalCausalEffect v₁ v₂ ∧
        ∀ protocol : PMF (Fin 2), C.causalEntropy v₂ v₁ protocol = C.varEntropy v₂ :=
  ⟨appendixBSCM (1 / 4) (by norm_num) (by norm_num), .X, .Y, by decide,
    hasTotalCausalEffect_appendixBSCM (by norm_num) (by norm_num) (by norm_num),
    causalEntropy_appendixBSCM_eq_varEntropy (1 / 4) (by norm_num) (by norm_num)⟩

/-- There exist a discrete SCM $\mathcal{C}$ and distinct endogenous variables $v_1 \ne v_2$ such
that $v_1$ has a total causal effect on $v_2$, yet
$I_c(v_2 \mid \mathrm{do}(v_1 \sim X')) = 0$ for every intervention protocol $X'$ (and in
particular `C.causalSpecificity v₂ v₁ = 0`). -/
theorem exists_hasTotalCausalEffect_and_forall_causalInfoGain_eq_zero :
    ∃ (C : StructuralCausalModel AppendixBVar (fun _ ↦ Fin 2)) (v₁ v₂ : AppendixBVar),
      v₁ ≠ v₂ ∧ C.HasTotalCausalEffect v₁ v₂ ∧
        (∀ protocol : PMF (Fin 2), C.causalInfoGain v₂ v₁ protocol = 0) ∧
        C.causalSpecificity v₂ v₁ = 0 :=
  ⟨appendixBSCM (1 / 4) (by norm_num) (by norm_num), .X, .Y, by decide,
    hasTotalCausalEffect_appendixBSCM (by norm_num) (by norm_num) (by norm_num),
    causalInfoGain_appendixBSCM_eq_zero (1 / 4) (by norm_num) (by norm_num),
    causalSpecificity_appendixBSCM_eq_zero (1 / 4) (by norm_num) (by norm_num)⟩

/-- At $q = 1 / 2$, $Y \sim \mathrm{Bern}(1 / 2)$ in `appendixBSCM (1 / 2)`, so $H(Y) = 1$. -/
theorem varEntropy_appendixBSCM_half_Y :
    (appendixBSCM (1 / 2) (by norm_num) (by norm_num)).varEntropy .Y = 1 := by
  rw [StructuralCausalModel.varEntropy_def, entailedMarginal_appendixBSCM_Y,
    shannonEntropyBits_eq_neg_sum_logb, Fin.sum_univ_two]
  have h0 :
      ((bernoulliFin2 (1 - 1 / 2 : ℝ) (by norm_num) (by norm_num) 0).toReal) = 1 / 2 := by
    rw [toReal_bernoulliFin2_zero]
    norm_num
  have h1 :
      ((bernoulliFin2 (1 - 1 / 2 : ℝ) (by norm_num) (by norm_num) 1).toReal) = 1 / 2 := by
    rw [toReal_bernoulliFin2_one]
    norm_num
  rw [h0, h1]
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [Real.logb, one_div, Real.log_inv, neg_div,
      div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]
  rw [hlog]
  norm_num

/-- Counterexample showing that Corollary 1 fails without $X \ne Y$ (or $H(X) = 0$): taking
$X = Y$ with $H(X) > 0$ gives $H_c(X \mid \mathrm{do}(X \sim X')) = 0 \ne H(X)$ for every
intervention protocol $X'$. -/
theorem exists_forall_not_causalEntropy_swap_eq_varEntropy :
    ∃ (C : StructuralCausalModel AppendixBVar (fun _ ↦ Fin 2)) (v₁ v₂ : AppendixBVar),
      ∀ (protocolX protocolY : PMF (Fin 2)),
        C.causalEntropy v₂ v₁ protocolX ≠ C.varEntropy v₂ ∧
          C.causalEntropy v₁ v₂ protocolY ≠ C.varEntropy v₁ := by
  refine ⟨appendixBSCM (1 / 2) (by norm_num) (by norm_num), .Y, .Y, fun pX pY ↦ ?_⟩
  simp only [StructuralCausalModel.causalEntropy_self, varEntropy_appendixBSCM_half_Y]
  norm_num

/-- Counterexample showing that Corollary 2 fails without $X \ne Y$ (or $H(X) = 0$): taking
$X = Y$ with $H(X) > 0$ gives $I_c(X \mid \mathrm{do}(X \sim X')) = H(X) \ne 0$ for every
intervention protocol $X'$. -/
theorem exists_forall_causalInfoGain_ne_zero_and_swap_ne_zero :
    ∃ (C : StructuralCausalModel AppendixBVar (fun _ ↦ Fin 2)) (v₁ v₂ : AppendixBVar),
      ∀ (protocolX protocolY : PMF (Fin 2)),
        C.causalInfoGain v₂ v₁ protocolX ≠ 0 ∧
          C.causalInfoGain v₁ v₂ protocolY ≠ 0 := by
  refine ⟨appendixBSCM (1 / 2) (by norm_num) (by norm_num), .Y, .Y, fun pX pY ↦ ?_⟩
  simp only [StructuralCausalModel.causalInfoGain_self, varEntropy_appendixBSCM_half_Y]
  norm_num

attribute [nolint defsWithUnderscore]
  StructuralCausalModel.postInterventionEntropy
  StructuralCausalModel.causalEntropy
  StructuralCausalModel.causalInfoGain
  StructuralCausalModel.uniformCausalEntropy
  StructuralCausalModel.causalSpecificity
  bernoulliFin2
  instDecidableEqAppendixBVar
  instFintypeAppendixBVar
  appendixBVarEquivFin3
  appendixBGraph
  appendixBSCM

end Papers.«arxiv_2309_07703»
