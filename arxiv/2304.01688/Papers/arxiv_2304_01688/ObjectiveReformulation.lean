module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01688.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.Data.EReal.Operations

/-!
# $\Gamma$-Counterparts for Uncertain Objectives: LP Dualization and Dual-Variable Elimination

General objective-uncertainty reformulations of `Papers.arxiv_2304_01688.gammaCounterpart`
requiring zero concavity, linearity, or compactness assumptions on the objective functions or
uncertainty sets:

1. **General LP-dualization reformulation**: `Papers.arxiv_2304_01688.remodelFeasible`,
   `Papers.arxiv_2304_01688.remodelCounterpart`, unconditional `EReal` equivalence
   `Papers.arxiv_2304_01688.gammaCounterpart_eq_remodelCounterpart`, and real-valued `sInf`
   equivalence `Papers.arxiv_2304_01688.sInf_gammaCounterpart_eq_sInf_remodel`.
2. **General dual-variable elimination**: `Papers.arxiv_2304_01688.noFenchelSubObj`,
   `Papers.arxiv_2304_01688.noFenchelCounterpart`, unconditional `EReal` equivalence
   `Papers.arxiv_2304_01688.gammaCounterpart_eq_noFenchelCounterpart`, transitive equivalence
   `Papers.arxiv_2304_01688.remodelCounterpart_eq_noFenchelCounterpart`, and real-valued
   `sInf` equivalence `Papers.arxiv_2304_01688.sInf_gammaCounterpart_eq_iInf_noFenchel`.
3. **Non-vacuity witnesses**: explicit `Fin 2`, `Γ = 1` binary linear, non-concave quadratic, and
   real-valued `sInf` reformulation witnesses
   (`Papers.arxiv_2304_01688.fin2_comb_and_gamma_counterpart_witness`,
   `Papers.arxiv_2304_01688.fin2_nonlinear_gamma_counterpart_witness`,
   `Papers.arxiv_2304_01688.fin2_remodel_and_noFenchel_sInf_witness`).

## Main declarations

- `Papers.arxiv_2304_01688.remodelFeasible`,
  `Papers.arxiv_2304_01688.mem_remodelFeasible_iff_sSup`,
  `Papers.arxiv_2304_01688.remodelCounterpart`,
  `Papers.arxiv_2304_01688.gammaCounterpart_eq_remodelCounterpart`,
  `Papers.arxiv_2304_01688.sInf_gammaCounterpart_eq_sInf_remodel`.
- `Papers.arxiv_2304_01688.noFenchelSubObj`,
  `Papers.arxiv_2304_01688.noFenchelCounterpart`,
  `Papers.arxiv_2304_01688.gammaCounterpart_eq_noFenchelCounterpart`,
  `Papers.arxiv_2304_01688.remodelCounterpart_eq_noFenchelCounterpart`,
  `Papers.arxiv_2304_01688.sInf_gammaCounterpart_eq_iInf_noFenchel`.
- `Papers.arxiv_2304_01688.fin2_comb_and_gamma_counterpart_witness`,
  `Papers.arxiv_2304_01688.fin2_nonlinear_gamma_counterpart_witness`,
  `Papers.arxiv_2304_01688.fin2_remodel_and_noFenchel_sInf_witness`.

## Source correspondence

Corresponds to `arXiv:2304.01688v1`, `Non_Linear_Objective_Functions_OR.tex`
(`\label{sec:Non_Linear_Objective_Functions}`, lines 3--205):

- `\label{Lem:ReModel}` and `\label{Prob:GeneralReModel}` (lines 6--46):
  `remodelFeasible`, `remodelCounterpart`, `gammaCounterpart_eq_remodelCounterpart`,
  `sInf_gammaCounterpart_eq_sInf_remodel`.
- `\label{Rem:NoFenchel}` and `\label{Prob:GammaCombCounterpartWithoutFenchel}` (lines 114--205):
  `noFenchelSubObj`, `noFenchelCounterpart`, `gammaCounterpart_eq_noFenchelCounterpart`,
  `remodelCounterpart_eq_noFenchelCounterpart`, `sInf_gammaCounterpart_eq_iInf_noFenchel`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private `EReal` helpers -/

section Helpers

private lemma coe_finset_sum_ereal {γ : Type*} (s : Finset γ) (g : γ → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_add, ih]

private lemma coe_max_ereal (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma coe_min_ereal (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

end Helpers

/-! ### Section 1: General LP-dualization reformulation -/

section RemodelDuality

/-- Feasible set of the LP-dualized $\Gamma$-counterpart: triples `(x, p, θ)` with `x ∈ X`,
`p ≥ 0`, `θ ≥ 0`, and `gammaDeviation (f i) (U i) (uBar i) x ≤ (p i + θ : EReal)` for every
`i : ι`. -/
def remodelFeasible {ι α : Type*} {β : ι → Type*}
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) :
    Set (α × (ι → ℝ) × ℝ) :=
  {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
    ∀ i, gammaDeviation (f i) (U i) (uBar i) xpθ.1 ≤ ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)}

lemma remodelFeasible_def {ι α : Type*} {β : ι → Type*}
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) :
    remodelFeasible X f U uBar =
      {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        ∀ i, gammaDeviation (f i) (U i) (uBar i) xpθ.1 ≤
          ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)} := rfl

@[simp, grind =]
lemma mem_remodelFeasible_iff {ι α : Type*} {β : ι → Type*}
    {X : Set α} {f : ∀ i, α → β i → ℝ} {U : ∀ i, Set (β i)} {uBar : ∀ i, β i}
    {xpθ : α × (ι → ℝ) × ℝ} :
    xpθ ∈ remodelFeasible X f U uBar ↔
      xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        ∀ i, gammaDeviation (f i) (U i) (uBar i) xpθ.1 ≤
          ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal) := Iff.rfl

/-- Real `sSup` characterization of `remodelFeasible` when `uBar i ∈ U i` and each `f i x '' U i`
is bounded above on `X`. -/
theorem mem_remodelFeasible_iff_sSup {ι α : Type*} {β : ι → Type*}
    {X : Set α} {f : ∀ i, α → β i → ℝ} {U : ∀ i, Set (β i)} {uBar : ∀ i, β i}
    (huBar : ∀ i, uBar i ∈ U i) (hU_bdd : ∀ x ∈ X, ∀ i, BddAbove (f i x '' U i))
    {x : α} {p : ι → ℝ} {θ : ℝ} :
    (x, p, θ) ∈ remodelFeasible X f U uBar ↔
      x ∈ X ∧ (∀ i, 0 ≤ p i) ∧ 0 ≤ θ ∧
        ∀ i, sSup (f i x '' U i) - f i x (uBar i) ≤ p i + θ := by
  rw [mem_remodelFeasible_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ ?_
  rw [gammaDeviation_eq_coe_sSup_sub (f i) (huBar i) (hU_bdd x hx i), EReal.coe_le_coe_iff]

/-- LP-dualized $\Gamma$-counterpart optimal value
$\inf_{(x, p, \theta) \in \mathrm{remodelFeasible}} \left\{ \Gamma \theta +
\sum_{i \in \iota} (f_i(x, \overline{u}^i) + p_i) \right\}$ in `EReal`. -/
noncomputable def remodelCounterpart {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) : EReal :=
  ⨅ xpθ ∈ remodelFeasible X f U uBar,
    (((Γ : ℝ) * xpθ.2.2 + ∑ i : ι, (f i xpθ.1 (uBar i) + xpθ.2.1 i) : ℝ) : EReal)

lemma remodelCounterpart_def {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) :
    remodelCounterpart X f U uBar = fun (Γ : ℕ) ↦
      ⨅ xpθ ∈ remodelFeasible X f U uBar,
        (((Γ : ℝ) * xpθ.2.2 + ∑ i : ι, (f i xpθ.1 (uBar i) + xpθ.2.1 i) : ℝ) : EReal) := rfl

@[grind =]
lemma remodelCounterpart_apply {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    remodelCounterpart X f U uBar Γ =
      ⨅ xpθ ∈ remodelFeasible X f U uBar,
        (((Γ : ℝ) * xpθ.2.2 + ∑ i : ι, (f i xpθ.1 (uBar i) + xpθ.2.1 i) : ℝ) : EReal) := rfl

@[simp, grind =]
lemma remodelCounterpart_empty {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    remodelCounterpart (∅ : Set α) f U uBar Γ = ⊤ := by
  have hempty : remodelFeasible (∅ : Set α) f U uBar = ∅ := by
    ext xpθ
    simp
  simp [remodelCounterpart_apply, hempty]

private lemma discreteBudgetMax_eq_dual_attained {ι : Type*} [Fintype ι] (Γ : ℕ) (a : ι → ℝ) :
    (∀ θ : ℝ, ∀ p : ι → ℝ, Optimization.IsBertsimasSimDualFeasible a θ p →
      Optimization.discreteBudgetMax Γ a ≤ (Γ : ℝ) * θ + ∑ i : ι, p i) ∧
    ∃ θStar : ℝ, ∃ pStar : ι → ℝ,
      Optimization.IsBertsimasSimDualFeasible a θStar pStar ∧
        Optimization.discreteBudgetMax Γ a = (Γ : ℝ) * θStar + ∑ i : ι, pStar i := by
  obtain ⟨δStar, hδStar_ext, θStar, pStar, hdualStar, hEqStar⟩ :=
    Optimization.exists_extremePoint_and_bertsimasSimDual_eq (Nat.cast_nonneg Γ) a
  have hprimal : IsGreatest ((fun δ ↦ ∑ i, a i * δ i) '' Optimization.budgetPolytope ι (Γ : ℝ))
      (∑ i, a i * δStar i) :=
    ⟨⟨δStar, extremePoints_subset hδStar_ext, rfl⟩, by
      rintro _ ⟨δ, hδ, rfl⟩
      exact (Optimization.bertsimasSim_weak_duality hδ hdualStar).trans_eq hEqStar.symm⟩
  have hdMax : Optimization.discreteBudgetMax Γ a = ∑ i, a i * δStar i := by
    rw [Optimization.discreteBudgetMax_eq_sSup_budgetPolytope Γ a, hprimal.csSup_eq]
  refine ⟨fun θ p hdual ↦ ?_, θStar, pStar, hdualStar, hdMax.trans hEqStar⟩
  rw [hdMax]
  exact Optimization.bertsimasSim_weak_duality (extremePoints_subset hδStar_ext) hdual

/-- **General LP-dualization reformulation**: for any finite index type `ι`, budget `1 ≤ Γ`, and
nominal parameters `uBar i ∈ U i` (with zero concavity, linearity, or compactness assumptions on
`f` or `U`), `gammaCounterpart` equals `remodelCounterpart` in `EReal`. -/
theorem gammaCounterpart_eq_remodelCounterpart {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (huBar : ∀ i, uBar i ∈ U i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X f U uBar Γ = remodelCounterpart X f U uBar Γ := by
  have hiter : remodelCounterpart X f U uBar Γ =
      ⨅ x ∈ X, ⨅ (p : ι → ℝ) (θ : ℝ)
        (_ : (∀ i, 0 ≤ p i) ∧ 0 ≤ θ ∧
          ∀ i, gammaDeviation (f i) (U i) (uBar i) x ≤ ((p i + θ : ℝ) : EReal)),
        (((Γ : ℝ) * θ + ∑ i : ι, (f i x (uBar i) + p i) : ℝ) : EReal) := by
    rw [remodelCounterpart_apply]
    refine le_antisymm ?_ ?_
    · exact le_iInf₂ fun x hx ↦ le_iInf fun p ↦ le_iInf fun θ ↦ le_iInf fun hpθ ↦
        iInf₂_le (x, p, θ) ⟨hx, hpθ.1, hpθ.2.1, hpθ.2.2⟩
    · exact le_iInf₂ fun ⟨x, p, θ⟩ ⟨hx, hp, hθ, hdom⟩ ↦
        iInf₂_le_of_le x hx (iInf_le_of_le p (iInf_le_of_le θ (iInf_le _ ⟨hp, hθ, hdom⟩)))
  rw [gammaCounterpart_apply, hiter]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
  by_cases htop : ∃ i₀ : ι, gammaDeviation (f i₀) (U i₀) (uBar i₀) x = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    rw [gammaSubsetObj_sup_eq_top_of_exists_top hΓ hi₀]
    refine (top_unique (le_iInf fun p ↦ le_iInf fun θ ↦ le_iInf fun hpθ ↦ ?_)).symm
    have hbad := hpθ.2.2 i₀
    rw [hi₀, top_le_iff] at hbad
    exact absurd hbad (EReal.coe_ne_top _)
  · push Not at htop
    rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar Γ htop]
    let a : ι → ℝ := fun i ↦ (gammaDeviation (f i) (U i) (uBar i) x).toReal
    have ha_coe : ∀ i, ((a i : ℝ) : EReal) = gammaDeviation (f i) (U i) (uBar i) x :=
      fun i ↦ EReal.coe_toReal (htop i) (gammaDeviation_ne_bot (f i) (huBar i) x)
    obtain ⟨hweak, θStar, pStar, hdualStar, hEqStar⟩ := discreteBudgetMax_eq_dual_attained Γ a
    refine le_antisymm ?_ ?_
    · refine le_iInf fun p ↦ le_iInf fun θ ↦ le_iInf fun ⟨hp, hθ, hdom⟩ ↦ ?_
      have hdual : Optimization.IsBertsimasSimDualFeasible a θ p := by
        rw [Optimization.isBertsimasSimDualFeasible_iff]
        refine ⟨hθ, hp, fun i ↦ ?_⟩
        have hi := hdom i
        rw [← ha_coe i, EReal.coe_le_coe_iff, add_comm] at hi
        exact hi
      rw [EReal.coe_le_coe_iff, Finset.sum_add_distrib]
      linarith [hweak θ p hdual]
    · obtain ⟨hθStar, hpStar, hdomStar⟩ :=
        Optimization.isBertsimasSimDualFeasible_iff.mp hdualStar
      have hfeas : (∀ i, 0 ≤ pStar i) ∧ 0 ≤ θStar ∧
          ∀ i, gammaDeviation (f i) (U i) (uBar i) x ≤ ((pStar i + θStar : ℝ) : EReal) := by
        refine ⟨hpStar, hθStar, fun i ↦ ?_⟩
        rw [← ha_coe i, EReal.coe_le_coe_iff, add_comm]
        exact hdomStar i
      refine iInf_le_of_le pStar (iInf_le_of_le θStar (iInf_le_of_le hfeas ?_))
      rw [EReal.coe_le_coe_iff, Finset.sum_add_distrib]
      linarith [hEqStar]

/-- Real-valued `sInf` corollary of the LP-dualization reformulation when `X` is nonempty, every
term image `f i x '' U i` is bounded above on `X`, and the robust objective is bounded below on
`X`. -/
theorem sInf_gammaCounterpart_eq_sInf_remodel {ι α : Type*} {β : ι → Type*} [Fintype ι]
    {X : Set α} (hX : X.Nonempty) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) (huBar : ∀ i, uBar i ∈ U i)
    (hU_bdd : ∀ x ∈ X, ∀ i, BddAbove (f i x '' U i)) (Γ : ℕ)
    (hbdd : BddBelow ((fun x ↦ (∑ i : ι, f i x (uBar i)) +
      Optimization.discreteBudgetMax Γ (fun i ↦ sSup (f i x '' U i) - f i x (uBar i))) '' X)) :
    sInf ((fun x ↦ (∑ i : ι, f i x (uBar i)) +
      Optimization.discreteBudgetMax Γ
        (fun i ↦ sSup (f i x '' U i) - f i x (uBar i))) '' X) =
      sInf ((fun xpθ : α × (ι → ℝ) × ℝ ↦
        (Γ : ℝ) * xpθ.2.2 + ∑ i : ι, (f i xpθ.1 (uBar i) + xpθ.2.1 i)) ''
          remodelFeasible X f U uBar) := by
  let g₁ : α → ℝ := fun x ↦ (∑ i : ι, f i x (uBar i)) +
    Optimization.discreteBudgetMax Γ (fun i ↦ sSup (f i x '' U i) - f i x (uBar i))
  let g₂ : α × (ι → ℝ) × ℝ → ℝ := fun xpθ ↦
    (Γ : ℝ) * xpθ.2.2 + ∑ i : ι, (f i xpθ.1 (uBar i) + xpθ.2.1 i)
  change sInf (g₁ '' X) = sInf (g₂ '' remodelFeasible X f U uBar)
  have hweak_all : ∀ xpθ ∈ remodelFeasible X f U uBar, g₁ xpθ.1 ≤ g₂ xpθ := by
    rintro ⟨x, p, θ⟩ hpθ
    obtain ⟨hx, hp, hθ, hdom⟩ :=
      (mem_remodelFeasible_iff_sSup huBar hU_bdd).mp hpθ
    have hdual : Optimization.IsBertsimasSimDualFeasible
        (fun i ↦ sSup (f i x '' U i) - f i x (uBar i)) θ p :=
      Optimization.isBertsimasSimDualFeasible_iff.mpr ⟨hθ, hp, fun i ↦ by linarith [hdom i]⟩
    have hw := (discreteBudgetMax_eq_dual_attained Γ
      (fun i ↦ sSup (f i x '' U i) - f i x (uBar i))).1 θ p hdual
    dsimp [g₁, g₂]
    rw [Finset.sum_add_distrib]
    linarith
  have hatt_all : ∀ x ∈ X, ∃ p : ι → ℝ, ∃ θ : ℝ,
      (x, p, θ) ∈ remodelFeasible X f U uBar ∧ g₂ (x, p, θ) = g₁ x := fun x hx ↦ by
    obtain ⟨_, θStar, pStar, hdualStar, hEqStar⟩ := discreteBudgetMax_eq_dual_attained Γ
      (fun i ↦ sSup (f i x '' U i) - f i x (uBar i))
    obtain ⟨hθStar, hpStar, hdomStar⟩ := Optimization.isBertsimasSimDualFeasible_iff.mp hdualStar
    refine ⟨pStar, θStar, (mem_remodelFeasible_iff_sSup huBar hU_bdd).mpr
      ⟨hx, hpStar, hθStar, fun i ↦ by linarith [hdomStar i]⟩, ?_⟩
    dsimp [g₁, g₂]
    rw [Finset.sum_add_distrib]
    linarith
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨p₀, θ₀, hmem₀, _⟩ := hatt_all x₀ hx₀
  obtain ⟨M, hM⟩ := hbdd
  have hbdd₂ : BddBelow (g₂ '' remodelFeasible X f U uBar) :=
    ⟨M, by rintro _ ⟨xpθ, hxpθ, rfl⟩; exact (hM ⟨xpθ.1, hxpθ.1, rfl⟩).trans (hweak_all xpθ hxpθ)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨g₂ (x₀, p₀, θ₀), ⟨(x₀, p₀, θ₀), hmem₀, rfl⟩⟩ ?_
    rintro _ ⟨xpθ, hxpθ, rfl⟩
    exact (csInf_le ⟨M, hM⟩ ⟨xpθ.1, hxpθ.1, rfl⟩).trans (hweak_all xpθ hxpθ)
  · refine le_csInf ⟨g₁ x₀, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, θ, hmem, hEq⟩ := hatt_all x hx
    rw [← hEq]
    exact csInf_le hbdd₂ ⟨(x, p, θ), hmem, rfl⟩

end RemodelDuality

/-! ### Section 2: Dual-variable elimination without Fenchel duality -/

section NoFenchelElimination

/-- Threshold subproblem value at `k : Option ι` obtained by eliminating `(p, θ)` from
`remodelCounterpart`, where `none` corresponds to threshold $0$ ($\theta^0(x) = 0$) and `some j`
corresponds to threshold $\theta^j(x) = \sup_{u^j \in \mathcal{U}_j} f_j(x, u^j) -
f_j(x, \overline{u}^j)$. -/
noncomputable def noFenchelSubObj {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (Γ : ℕ) (k : Option ι) : EReal :=
  ⨅ x ∈ X,
    ((Γ : EReal) * Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (f j) (U j) (uBar j) x) +
      ∑ i : ι, ((f i x (uBar i) : EReal) +
        max 0 (gammaDeviation (f i) (U i) (uBar i) x -
          Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (f j) (U j) (uBar j) x))))

lemma noFenchelSubObj_def {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    noFenchelSubObj X f U uBar Γ = fun k ↦
      ⨅ x ∈ X,
        ((Γ : EReal) * Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (f j) (U j) (uBar j) x) +
          ∑ i : ι, ((f i x (uBar i) : EReal) +
            max 0 (gammaDeviation (f i) (U i) (uBar i) x -
              Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (f j) (U j) (uBar j) x)))) := rfl

@[grind =]
lemma noFenchelSubObj_apply {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (Γ : ℕ) (k : Option ι) :
    noFenchelSubObj X f U uBar Γ k =
      ⨅ x ∈ X,
        ((Γ : EReal) * Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (f j) (U j) (uBar j) x) +
          ∑ i : ι, ((f i x (uBar i) : EReal) +
            max 0 (gammaDeviation (f i) (U i) (uBar i) x -
              Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (f j) (U j) (uBar j) x)))) := rfl

@[simp, grind =]
lemma noFenchelSubObj_none {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    noFenchelSubObj X f U uBar Γ none =
      ⨅ x ∈ X, ∑ i : ι, ((f i x (uBar i) : EReal) +
        max 0 (gammaDeviation (f i) (U i) (uBar i) x)) := by
  simp [noFenchelSubObj_apply]

@[simp, grind =]
lemma noFenchelSubObj_some {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) (j : ι) :
    noFenchelSubObj X f U uBar Γ (some j) =
      ⨅ x ∈ X, ((Γ : EReal) * gammaDeviation (f j) (U j) (uBar j) x +
        ∑ i : ι, ((f i x (uBar i) : EReal) +
          max 0 (gammaDeviation (f i) (U i) (uBar i) x -
            gammaDeviation (f j) (U j) (uBar j) x))) := by
  simp [noFenchelSubObj_apply]

@[simp, grind =]
lemma noFenchelSubObj_empty {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) (k : Option ι) :
    noFenchelSubObj (∅ : Set α) f U uBar Γ k = ⊤ := by
  simp [noFenchelSubObj_apply]

/-- Dual-variable-eliminated $\Gamma$-counterpart
$\inf_{k \in \mathrm{Option}\,\iota} \mathrm{noFenchelSubObj}(X, f, U, \overline{u}, \Gamma, k)$
retaining the original feasible set `X` without auxiliary variables `(p, θ)`. -/
noncomputable def noFenchelCounterpart {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) : EReal :=
  ⨅ k : Option ι, noFenchelSubObj X f U uBar Γ k

lemma noFenchelCounterpart_def {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) :
    noFenchelCounterpart X f U uBar = fun (Γ : ℕ) ↦
      ⨅ k : Option ι, noFenchelSubObj X f U uBar Γ k := rfl

@[grind =]
lemma noFenchelCounterpart_apply {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    noFenchelCounterpart X f U uBar Γ = ⨅ k : Option ι, noFenchelSubObj X f U uBar Γ k := rfl

@[simp, grind =]
lemma noFenchelCounterpart_empty {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    noFenchelCounterpart (∅ : Set α) f U uBar Γ = ⊤ := by
  simp [noFenchelCounterpart_apply]

/-- **General dual-variable elimination theorem**: for any finite index type `ι`, budget `1 ≤ Γ`,
and nominal parameters `uBar i ∈ U i` (with no assumptions on `f` or `U`), `gammaCounterpart`
equals `noFenchelCounterpart` in `EReal`. -/
theorem gammaCounterpart_eq_noFenchelCounterpart {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (huBar : ∀ i, uBar i ∈ U i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X f U uBar Γ = noFenchelCounterpart X f U uBar Γ := by
  have hcomm : noFenchelCounterpart X f U uBar Γ =
      ⨅ x ∈ X, ⨅ k : Option ι,
        ((Γ : EReal) * Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (f j) (U j) (uBar j) x) +
          ∑ i : ι, ((f i x (uBar i) : EReal) +
            max 0 (gammaDeviation (f i) (U i) (uBar i) x -
              Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (f j) (U j) (uBar j) x)))) := by
    rw [noFenchelCounterpart_apply]
    simp_rw [noFenchelSubObj_apply]
    exact le_antisymm
      (le_iInf₂ fun x hx ↦ le_iInf fun k ↦ (iInf_le _ k).trans (iInf₂_le x hx))
      (le_iInf fun k ↦ le_iInf₂ fun x hx ↦ (iInf₂_le x hx).trans (iInf_le _ k))
  rw [gammaCounterpart_apply, hcomm]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
  let θ_fn : Option ι → EReal := fun k ↦
    Option.elim k (0 : EReal) (fun j ↦ gammaDeviation (f j) (U j) (uBar j) x)
  have hθ_nonneg : ∀ k : Option ι, 0 ≤ θ_fn k := fun k ↦ by
    cases k with
    | none => exact le_rfl
    | some j => exact gammaDeviation_nonneg (f j) (huBar j) x
  have hsum_ne_bot : ∀ (s : Finset ι) (t : EReal),
      (∑ i ∈ s, ((f i x (uBar i) : EReal) +
        max 0 (gammaDeviation (f i) (U i) (uBar i) x - t))) ≠ ⊥ := fun s t ↦ by
    have hle : ((∑ i ∈ s, f i x (uBar i) : ℝ) : EReal) ≤
        ∑ i ∈ s, ((f i x (uBar i) : EReal) +
          max 0 (gammaDeviation (f i) (U i) (uBar i) x - t)) := by
      rw [coe_finset_sum_ereal]
      exact Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (le_max_left 0 _)
    exact (lt_of_lt_of_le (EReal.bot_lt_coe _) hle).ne'
  by_cases htop : ∃ i₀ : ι, gammaDeviation (f i₀) (U i₀) (uBar i₀) x = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    rw [gammaSubsetObj_sup_eq_top_of_exists_top hΓ hi₀]
    refine (top_unique (le_iInf fun k ↦ ?_)).symm
    change ⊤ ≤ (Γ : EReal) * θ_fn k +
      ∑ i : ι, ((f i x (uBar i) : EReal) +
        max 0 (gammaDeviation (f i) (U i) (uBar i) x - θ_fn k))
    rcases eq_or_ne (θ_fn k) ⊤ with hk_top | hk_ne_top
    · have hΓ_pos : (0 : ℝ) < (Γ : ℝ) := Nat.cast_pos.mpr hΓ
      rw [hk_top, ← EReal.coe_natCast, EReal.coe_mul_top_of_pos hΓ_pos,
        EReal.top_add_of_ne_bot (hsum_ne_bot Finset.univ ⊤)]
    · classical
      have hk_ne_bot : θ_fn k ≠ ⊥ := (lt_of_lt_of_le EReal.bot_lt_zero (hθ_nonneg k)).ne'
      lift θ_fn k to ℝ using ⟨hk_ne_top, hk_ne_bot⟩ with r
      have hfirst_ne_bot : ((Γ : EReal) * (r : EReal)) ≠ ⊥ := by
        rw [← EReal.coe_natCast, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
      have hsum_top : (∑ i : ι, ((f i x (uBar i) : EReal) +
          max 0 (gammaDeviation (f i) (U i) (uBar i) x - (r : EReal)))) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi₀_top : (f i₀ x (uBar i₀) : EReal) +
            max 0 (gammaDeviation (f i₀) (U i₀) (uBar i₀) x - (r : EReal)) = ⊤ := by
          rw [hi₀, show (⊤ : EReal) - (r : EReal) = ⊤ from rfl, max_eq_right le_top,
            EReal.coe_add_top]
        rw [hi₀_top, EReal.top_add_of_ne_bot (hsum_ne_bot (Finset.univ.erase i₀) (r : EReal))]
      rw [hsum_top, EReal.add_top_of_ne_bot hfirst_ne_bot]
  · push Not at htop
    rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar Γ htop]
    let a : ι → ℝ := fun i ↦ (gammaDeviation (f i) (U i) (uBar i) x).toReal
    have ha_coe : ∀ i, ((a i : ℝ) : EReal) = gammaDeviation (f i) (U i) (uBar i) x :=
      fun i ↦ EReal.coe_toReal (htop i) (gammaDeviation_ne_bot (f i) (huBar i) x)
    have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by
      rw [← EReal.coe_le_coe_iff, ha_coe i, EReal.coe_zero]
      exact gammaDeviation_nonneg (f i) (huBar i) x
    have hθ_coe : ∀ k : Option ι, θ_fn k = ((Option.elim k 0 a : ℝ) : EReal) := fun k ↦ by
      cases k with
      | none => simp [θ_fn]
      | some j => simp [θ_fn, ha_coe j]
    rw [Optimization.discreteBudgetMax_eq_iInf_threshold Γ ha_nonneg]
    have hpull : (((∑ i : ι, f i x (uBar i)) +
        ⨅ k : Option ι, ((Γ : ℝ) * Option.elim k 0 a +
          ∑ j : ι, max 0 (a j - Option.elim k 0 a)) : ℝ) : EReal) =
        ⨅ k : Option ι, ((((∑ i : ι, f i x (uBar i)) +
          ((Γ : ℝ) * Option.elim k 0 a +
            ∑ j : ι, max 0 (a j - Option.elim k 0 a))) : ℝ) : EReal) := by
      have hleast := Optimization.isLeast_threshold_discreteBudgetMax Γ ha_nonneg
      obtain ⟨k₀, hk₀⟩ := hleast.1
      have hle : ∀ k : Option ι,
          (Γ : ℝ) * Option.elim k₀ 0 a + ∑ j : ι, max 0 (a j - Option.elim k₀ 0 a) ≤
            (Γ : ℝ) * Option.elim k 0 a + ∑ j : ι, max 0 (a j - Option.elim k 0 a) :=
        fun k ↦ hk₀.trans_le (hleast.2 ⟨k, rfl⟩)
      have hleast' : IsLeast (Set.range fun k : Option ι ↦
          (Γ : ℝ) * Option.elim k 0 a + ∑ j : ι, max 0 (a j - Option.elim k 0 a))
          ((Γ : ℝ) * Option.elim k₀ 0 a + ∑ j : ι, max 0 (a j - Option.elim k₀ 0 a)) :=
        ⟨⟨k₀, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hle k⟩
      have hcsInf : (⨅ k : Option ι, ((Γ : ℝ) * Option.elim k 0 a +
          ∑ j : ι, max 0 (a j - Option.elim k 0 a))) =
          (Γ : ℝ) * Option.elim k₀ 0 a + ∑ j : ι, max 0 (a j - Option.elim k₀ 0 a) :=
        hleast'.csInf_eq
      rw [hcsInf]
      exact le_antisymm
        (le_iInf fun k ↦ EReal.coe_le_coe_iff.mpr (add_le_add_right (hle k) _))
        (iInf_le _ k₀)
    rw [hpull]
    refine iInf_congr fun k ↦ ?_
    change (((∑ i : ι, f i x (uBar i)) +
        ((Γ : ℝ) * Option.elim k 0 a + ∑ j : ι, max 0 (a j - Option.elim k 0 a)) : ℝ) : EReal) =
      (Γ : EReal) * θ_fn k + ∑ i : ι, ((f i x (uBar i) : EReal) +
        max 0 (gammaDeviation (f i) (U i) (uBar i) x - θ_fn k))
    rw [hθ_coe k]
    have hsum_eq : (∑ i : ι, ((f i x (uBar i) : EReal) +
        max 0 (gammaDeviation (f i) (U i) (uBar i) x - ((Option.elim k 0 a : ℝ) : EReal)))) =
        ((∑ i : ι, (f i x (uBar i) + max 0 (a i - Option.elim k 0 a)) : ℝ) : EReal) := by
      rw [coe_finset_sum_ereal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ha_coe i, ← EReal.coe_sub, ← EReal.coe_zero, ← coe_max_ereal, ← EReal.coe_add]
    rw [hsum_eq, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    rw [Finset.sum_add_distrib]
    ring

/-- Equivalence between `remodelCounterpart` and `noFenchelCounterpart` in `EReal` for `1 ≤ Γ` and
`∀ i, uBar i ∈ U i`. -/
theorem remodelCounterpart_eq_noFenchelCounterpart {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (huBar : ∀ i, uBar i ∈ U i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    remodelCounterpart X f U uBar Γ = noFenchelCounterpart X f U uBar Γ :=
  (gammaCounterpart_eq_remodelCounterpart X f U uBar huBar hΓ).symm.trans
    (gammaCounterpart_eq_noFenchelCounterpart X f U uBar huBar hΓ)

/-- Real-valued `sInf` corollary of the dual-variable-eliminated reformulation when `X` is
nonempty, every `f i x '' U i` is bounded above on `X`, and the robust objective is bounded below
on `X`. -/
theorem sInf_gammaCounterpart_eq_iInf_noFenchel {ι α : Type*} {β : ι → Type*} [Fintype ι]
    {X : Set α} (hX : X.Nonempty) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i))
    (uBar : ∀ i, β i) (huBar : ∀ i, uBar i ∈ U i)
    (hU_bdd : ∀ x ∈ X, ∀ i, BddAbove (f i x '' U i)) (Γ : ℕ)
    (hbdd : BddBelow ((fun x ↦ (∑ i : ι, f i x (uBar i)) +
      Optimization.discreteBudgetMax Γ (fun i ↦ sSup (f i x '' U i) - f i x (uBar i))) '' X)) :
    sInf ((fun x ↦ (∑ i : ι, f i x (uBar i)) +
      Optimization.discreteBudgetMax Γ
        (fun i ↦ sSup (f i x '' U i) - f i x (uBar i))) '' X) =
      ⨅ k : Option ι, sInf ((fun x ↦
        (Γ : ℝ) * Option.elim k 0 (fun j ↦ sSup (f j x '' U j) - f j x (uBar j)) +
          ∑ i : ι, (f i x (uBar i) +
            max 0 ((sSup (f i x '' U i) - f i x (uBar i)) -
              Option.elim k 0 (fun j ↦ sSup (f j x '' U j) - f j x (uBar j))))) '' X) := by
  let θ_real : α → ι → ℝ := fun x i ↦ sSup (f i x '' U i) - f i x (uBar i)
  let g₀ : α → ℝ := fun x ↦ (∑ i : ι, f i x (uBar i)) + Optimization.discreteBudgetMax Γ (θ_real x)
  let g_k : Option ι → α → ℝ := fun k x ↦
    (Γ : ℝ) * Option.elim k 0 (θ_real x) +
      ∑ i : ι, (f i x (uBar i) + max 0 (θ_real x i - Option.elim k 0 (θ_real x)))
  change sInf (g₀ '' X) = ⨅ k : Option ι, sInf (g_k k '' X)
  have hθ_nonneg : ∀ x ∈ X, ∀ i, 0 ≤ θ_real x i := fun x hx i ↦
    sub_nonneg.mpr (le_csSup (hU_bdd x hx i) ⟨uBar i, huBar i, rfl⟩)
  have hle_pt : ∀ k : Option ι, ∀ x ∈ X, g₀ x ≤ g_k k x := fun k x hx ↦ by
    have hthr := Optimization.discreteBudgetMax_le_threshold Γ (hθ_nonneg x hx) k
    dsimp [g₀, g_k]
    rw [Finset.sum_add_distrib]
    linarith
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_k : ∀ k : Option ι, BddBelow (g_k k '' X) := fun k ↦
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hM ⟨x, hx, rfl⟩).trans (hle_pt k x hx)⟩
  obtain ⟨x₀, hx₀⟩ := hX
  have hbdd_inf : BddBelow (Set.range fun k : Option ι ↦ sInf (g_k k '' X)) :=
    Set.Finite.bddBelow (Set.finite_range _)
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun k ↦ le_csInf ⟨g_k k x₀, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le ⟨M, hM⟩ ⟨x, hx, rfl⟩).trans (hle_pt k x hx)
  · refine le_csInf ⟨g₀ x₀, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := Optimization.exists_threshold_eq_discreteBudgetMax Γ (hθ_nonneg x hx)
    have hgk_eq : g_k k x = g₀ x := by
      dsimp [g₀, g_k]
      rw [Finset.sum_add_distrib]
      linarith
    rw [← hgk_eq]
    exact (ciInf_le hbdd_inf k).trans (csInf_le (hbdd_k k) ⟨x, hx, rfl⟩)

end NoFenchelElimination

/-! ### Section 3: Concrete non-vacuity witnesses on `Fin 2` -/

section NonVacuityWitnesses

/-- Non-vacuity witness on `Fin 2` at budget `Γ = 1` with binary feasible set
`X = {![1, 0], ![0, 1]}`, nominal costs `cBar = ![2, 5]`, and cost deviations `Δc = ![6, 1]`:
nominally `![1, 0]` has strictly lower cost (`2 < 5`), whereas under `Γ = 1` robustness `![0, 1]`
uniquely attains the optimal value `6` across `combGammaCounterpart`, `combThresholdCounterpart`,
`gammaCounterpart`, `remodelCounterpart`, and `noFenchelCounterpart`. -/
theorem fin2_comb_and_gamma_counterpart_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let cBar : Fin 2 → ℝ := ![2, 5]
    let Δc : Fin 2 → ℝ := ![6, 1]
    let f : Fin 2 → (Fin 2 → ℝ) → ℝ → ℝ := fun i x u ↦ u * x i
    let U : Fin 2 → Set ℝ := fun i ↦ Set.Icc (cBar i) (cBar i + Δc i)
    combGammaCounterpart X cBar Δc 1 = 6 ∧
      combThresholdCounterpart X cBar Δc 1 = 6 ∧
      gammaCounterpart X f U cBar 1 = 6 ∧
      remodelCounterpart X f U cBar 1 = 6 ∧
      noFenchelCounterpart X f U cBar 1 = 6 := by
  intro X cBar Δc f U
  have hXbin : ∀ x ∈ X, ∀ i : Fin 2, Optimization.IsBinary (x i) := by
    rintro x (rfl | rfl) i <;> fin_cases i <;> simp [Optimization.isBinary_iff]
  have hΔc : ∀ i : Fin 2, 0 ≤ Δc i := fun i ↦ by fin_cases i <;> norm_num [Δc]
  have huBar : ∀ i : Fin 2, cBar i ∈ U i := fun i ↦ ⟨le_rfl, le_add_of_nonneg_right (hΔc i)⟩
  have hval1 : Optimization.discreteBudgetMax 1
      (fun i : Fin 2 ↦ Δc i * (![1, 0] : Fin 2 → ℝ) i) = 6 := by
    refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S _ ↦ ?_) ?_
    · have hsub : ∑ i ∈ S, Δc i * (![1, 0] : Fin 2 → ℝ) i ≤
          ∑ i : Fin 2, Δc i * (![1, 0] : Fin 2 → ℝ) i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ by
          fin_cases i <;> norm_num [Δc]
      refine hsub.trans ?_
      rw [Fin.sum_univ_two]
      norm_num [Δc]
    · have hle := Optimization.sum_le_discreteBudgetMax (Γ := 1)
        (w := fun i : Fin 2 ↦ Δc i * (![1, 0] : Fin 2 → ℝ) i) (S := {0}) (by simp)
      simpa [Δc] using hle
  have hval2 : Optimization.discreteBudgetMax 1
      (fun i : Fin 2 ↦ Δc i * (![0, 1] : Fin 2 → ℝ) i) = 1 := by
    refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S _ ↦ ?_) ?_
    · have hsub : ∑ i ∈ S, Δc i * (![0, 1] : Fin 2 → ℝ) i ≤
          ∑ i : Fin 2, Δc i * (![0, 1] : Fin 2 → ℝ) i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ by
          fin_cases i <;> norm_num [Δc]
      refine hsub.trans ?_
      rw [Fin.sum_univ_two]
      norm_num [Δc]
    · have hle := Optimization.sum_le_discreteBudgetMax (Γ := 1)
        (w := fun i : Fin 2 ↦ Δc i * (![0, 1] : Fin 2 → ℝ) i) (S := {1}) (by simp)
      simpa [Δc] using hle
  have hcomb : combGammaCounterpart X cBar Δc 1 = 6 := by
    rw [combGammaCounterpart_apply]
    have hpair : (⨅ x ∈ X, (((∑ i : Fin 2, cBar i * x i) +
        Optimization.discreteBudgetMax 1 (fun i ↦ Δc i * x i) : ℝ) : EReal)) =
        min (((∑ i : Fin 2, cBar i * (![1, 0] : Fin 2 → ℝ) i) +
            Optimization.discreteBudgetMax 1
              (fun i ↦ Δc i * (![1, 0] : Fin 2 → ℝ) i) : ℝ) : EReal)
          (((∑ i : Fin 2, cBar i * (![0, 1] : Fin 2 → ℝ) i) +
            Optimization.discreteBudgetMax 1
              (fun i ↦ Δc i * (![0, 1] : Fin 2 → ℝ) i) : ℝ) : EReal) :=
      iInf_pair
    rw [hpair, hval1, hval2, Fin.sum_univ_two, Fin.sum_univ_two, ← coe_min_ereal]
    exact congrArg Real.toEReal (by norm_num [cBar])
  have hthresh : combThresholdCounterpart X cBar Δc 1 = 6 := by
    rw [← combGammaCounterpart_eq_combThresholdCounterpart hXbin cBar hΔc 1, hcomb]
  have hgamma : gammaCounterpart X f U cBar 1 = 6 := by
    rw [gammaCounterpart_interval_eq_combGammaCounterpart_of_isBinary hXbin cBar hΔc 1, hcomb]
  have hremodel : remodelCounterpart X f U cBar 1 = 6 := by
    rw [← gammaCounterpart_eq_remodelCounterpart X f U cBar huBar (le_refl 1), hgamma]
  have hnofenchel : noFenchelCounterpart X f U cBar 1 = 6 := by
    rw [← gammaCounterpart_eq_noFenchelCounterpart X f U cBar huBar (le_refl 1), hgamma]
  exact ⟨hcomb, hthresh, hgamma, hremodel, hnofenchel⟩

/-- Non-vacuity witness for genuinely nonlinear, non-concave objective uncertainty on `Fin 2` at
budget `Γ = 1`: for `f i x u = (x i + u) ^ 2` (convex quadratic in `u`), `U 0 = [0, 2]`,
`U 1 = [0, 1]`, `uBar = ![0, 0]`, and `X = {![1, 0], ![0, 1]}`, all three general formulations
(`gammaCounterpart`, `remodelCounterpart`, `noFenchelCounterpart`) evaluate to `5`. -/
theorem fin2_nonlinear_gamma_counterpart_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let f : Fin 2 → (Fin 2 → ℝ) → ℝ → ℝ := fun i x u ↦ (x i + u) ^ 2
    let U : Fin 2 → Set ℝ := ![Set.Icc 0 2, Set.Icc 0 1]
    let uBar : Fin 2 → ℝ := ![0, 0]
    gammaCounterpart X f U uBar 1 = 5 ∧
      remodelCounterpart X f U uBar 1 = 5 ∧
      noFenchelCounterpart X f U uBar 1 = 5 := by
  intro X f U uBar
  have huBar : ∀ i : Fin 2, uBar i ∈ U i := fun i ↦ by fin_cases i <;> simp [U, uBar]
  have hsup_sq : ∀ {c d : ℝ}, 0 ≤ c → 0 ≤ d →
      gammaTermSup (fun _ u : ℝ ↦ (c + u) ^ 2) (Set.Icc 0 d) (0 : ℝ) =
        (((c + d) ^ 2 : ℝ) : EReal) := fun {c d} hc hd ↦ by
    have hmem : d ∈ Set.Icc (0 : ℝ) d := ⟨hd, le_rfl⟩
    refine le_antisymm (iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · nlinarith [hu.1, hu.2]
    · exact le_gammaTermSup (fun _ u : ℝ ↦ (c + u) ^ 2) hmem 0
  have hdev_eq : ∀ (x : Fin 2 → ℝ), (∀ i, 0 ≤ x i) →
      (∀ i : Fin 2, gammaDeviation (f i) (U i) (uBar i) x =
        ((((x i + (![2, 1] : Fin 2 → ℝ) i) ^ 2 - x i ^ 2 : ℝ) : EReal))) := fun x hx i ↦ by
    fin_cases i
    · have h := hsup_sq (hx 0) (by norm_num : (0 : ℝ) ≤ 2)
      rw [gammaDeviation_apply]
      change gammaTermSup (fun _ u : ℝ ↦ (x 0 + u) ^ 2) (Set.Icc 0 2) 0 -
          (((x 0 + 0) ^ 2 : ℝ) : EReal) = _
      rw [h, ← EReal.coe_sub]
      simp
    · have h := hsup_sq (hx 1) (by norm_num : (0 : ℝ) ≤ 1)
      rw [gammaDeviation_apply]
      change gammaTermSup (fun _ u : ℝ ↦ (x 1 + u) ^ 2) (Set.Icc 0 1) 0 -
          (((x 1 + 0) ^ 2 : ℝ) : EReal) = _
      rw [h, ← EReal.coe_sub]
      simp
  have hgamma : gammaCounterpart X f U uBar 1 = 5 := by
    rw [gammaCounterpart_apply]
    have hpt : ∀ (x : Fin 2 → ℝ), (∀ i, 0 ≤ x i) →
        (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
          gammaSubsetObj f U uBar S x) =
          (((x 0 ^ 2 + x 1 ^ 2) +
            max ((x 0 + 2) ^ 2 - x 0 ^ 2) ((x 1 + 1) ^ 2 - x 1 ^ 2) : ℝ) : EReal) := fun x hx ↦ by
      have hfin : ∀ i : Fin 2, gammaDeviation (f i) (U i) (uBar i) x ≠ ⊤ := fun i ↦ by
        rw [hdev_eq x hx i]; exact EReal.coe_ne_top _
      rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar 1 hfin]
      congr 1
      have hnom : (∑ i : Fin 2, f i x (uBar i)) = x 0 ^ 2 + x 1 ^ 2 := by
        rw [Fin.sum_univ_two]; simp [f, uBar]
      have htoReal : (fun i : Fin 2 ↦ (gammaDeviation (f i) (U i) (uBar i) x).toReal) =
          fun i : Fin 2 ↦ (x i + (![2, 1] : Fin 2 → ℝ) i) ^ 2 - x i ^ 2 := by
        ext i; rw [hdev_eq x hx i, EReal.toReal_coe]
      rw [hnom, htoReal]
      congr 1
      refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_) ?_
      · interval_cases hcard : S.card
        · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
          exact le_trans (by nlinarith [hx 0])
            (le_max_left ((x 0 + 2) ^ 2 - x 0 ^ 2) ((x 1 + 1) ^ 2 - x 1 ^ 2))
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
          fin_cases i
          · simp
          · simp
      · refine max_le ?_ ?_
        · have h0 := Optimization.sum_le_discreteBudgetMax (Γ := 1)
            (w := fun i : Fin 2 ↦ (x i + (![2, 1] : Fin 2 → ℝ) i) ^ 2 - x i ^ 2)
            (S := {0}) (by simp)
          simpa using h0
        · have h1 := Optimization.sum_le_discreteBudgetMax (Γ := 1)
            (w := fun i : Fin 2 ↦ (x i + (![2, 1] : Fin 2 → ℝ) i) ^ 2 - x i ^ 2)
            (S := {1}) (by simp)
          simpa using h1
    rw [iInf_pair, hpt ![1, 0] (fun i ↦ by fin_cases i <;> norm_num),
      hpt ![0, 1] (fun i ↦ by fin_cases i <;> norm_num), ← coe_min_ereal]
    exact congrArg Real.toEReal (by norm_num)
  exact ⟨hgamma,
    (gammaCounterpart_eq_remodelCounterpart X f U uBar huBar (le_refl 1)).symm.trans hgamma,
    (gammaCounterpart_eq_noFenchelCounterpart X f U uBar huBar (le_refl 1)).symm.trans hgamma⟩

/-- Real-valued `sInf` non-vacuity witness on `Fin 2` at budget `Γ = 1` with binary feasible set
`X = {![1, 0], ![0, 1]}`, `cBar = ![2, 5]`, and `Δc = ![6, 1]`, witnessing both
`sInf_gammaCounterpart_eq_sInf_remodel` and `sInf_gammaCounterpart_eq_iInf_noFenchel` with
optimal value `6`. -/
theorem fin2_remodel_and_noFenchel_sInf_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let cBar : Fin 2 → ℝ := ![2, 5]
    let Δc : Fin 2 → ℝ := ![6, 1]
    let f : Fin 2 → (Fin 2 → ℝ) → ℝ → ℝ := fun i x u ↦ u * x i
    let U : Fin 2 → Set ℝ := fun i ↦ Set.Icc (cBar i) (cBar i + Δc i)
    sInf ((fun x ↦ (∑ i : Fin 2, f i x (cBar i)) +
      Optimization.discreteBudgetMax 1
        (fun i ↦ sSup (f i x '' U i) - f i x (cBar i))) '' X) = 6 ∧
      sInf ((fun xpθ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
        (1 : ℝ) * xpθ.2.2 + ∑ i : Fin 2, (f i xpθ.1 (cBar i) + xpθ.2.1 i)) ''
          remodelFeasible X f U cBar) = 6 ∧
      (⨅ k : Option (Fin 2), sInf ((fun x ↦
        (1 : ℝ) * Option.elim k 0 (fun j ↦ sSup (f j x '' U j) - f j x (cBar j)) +
          ∑ i : Fin 2, (f i x (cBar i) +
            max 0 ((sSup (f i x '' U i) - f i x (cBar i)) -
              Option.elim k 0 (fun j ↦ sSup (f j x '' U j) - f j x (cBar j))))) '' X)) = 6 := by
  intro X cBar Δc f U
  have hXne : X.Nonempty := ⟨![1, 0], by simp [X]⟩
  have hΔc : ∀ i : Fin 2, 0 ≤ Δc i := fun i ↦ by fin_cases i <;> norm_num [Δc]
  have huBar : ∀ i : Fin 2, cBar i ∈ U i := fun i ↦ ⟨le_rfl, le_add_of_nonneg_right (hΔc i)⟩
  have hx_nonneg : ∀ x ∈ X, ∀ i : Fin 2, 0 ≤ x i := by
    rintro x (rfl | rfl) i <;> fin_cases i <;> norm_num
  have hgreatest : ∀ x ∈ X, ∀ i : Fin 2,
      IsGreatest (f i x '' U i) ((cBar i + Δc i) * x i) := fun x hx i ↦ by
    refine ⟨⟨cBar i + Δc i, ⟨le_add_of_nonneg_right (hΔc i), le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_right hu.2 (hx_nonneg x hx i)
  have hU_bdd : ∀ x ∈ X, ∀ i : Fin 2, BddAbove (f i x '' U i) :=
    fun x hx i ↦ (hgreatest x hx i).bddAbove
  have hdev_eq : ∀ x ∈ X, ∀ i : Fin 2,
      sSup (f i x '' U i) - f i x (cBar i) = Δc i * x i := fun x hx i ↦ by
    rw [(hgreatest x hx i).csSup_eq]
    dsimp [f]
    ring
  have hdmax1 : ∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) →
      Optimization.discreteBudgetMax 1 w = max (w 0) (w 1) := fun w hw ↦ by
    refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_) ?_
    · interval_cases hcard : S.card
      · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
        exact le_trans (hw 0) (le_max_left (w 0) (w 1))
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
        fin_cases i
        · simp
        · simp
    · refine max_le ?_ ?_
      · simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := w) (S := {0}) (by simp)
      · simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := w) (S := {1}) (by simp)
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ (∑ i : Fin 2, f i x (cBar i)) +
    Optimization.discreteBudgetMax 1 (fun i ↦ sSup (f i x '' U i) - f i x (cBar i))
  have hg_eq : ∀ x ∈ X, g x = (∑ i : Fin 2, cBar i * x i) + max (Δc 0 * x 0) (Δc 1 * x 1) := by
    intro x hx
    have hw : (fun i : Fin 2 ↦ sSup (f i x '' U i) - f i x (cBar i)) = fun i ↦ Δc i * x i :=
      funext (hdev_eq x hx)
    dsimp [g, f]
    rw [hw, hdmax1 _ fun i ↦ mul_nonneg (hΔc i) (hx_nonneg x hx i)]
  have hx1 : (![1, 0] : Fin 2 → ℝ) ∈ X := by simp [X]
  have hx2 : (![0, 1] : Fin 2 → ℝ) ∈ X := by simp [X]
  have hg1 : g ![1, 0] = 8 := by
    rw [hg_eq ![1, 0] hx1, Fin.sum_univ_two]
    norm_num [cBar, Δc]
  have hg2 : g ![0, 1] = 6 := by
    rw [hg_eq ![0, 1] hx2, Fin.sum_univ_two]
    norm_num [cBar, Δc]
  have hleast : IsLeast (g '' X) 6 := by
    refine ⟨⟨![0, 1], hx2, hg2⟩, ?_⟩
    rintro _ ⟨x, rfl | rfl, rfl⟩
    · exact hg1 ▸ by norm_num
    · exact hg2 ▸ le_rfl
  have hsInf : sInf (g '' X) = 6 := hleast.csInf_eq
  have hremodel : sInf ((fun xpθ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
      (1 : ℝ) * xpθ.2.2 + ∑ i : Fin 2, (f i xpθ.1 (cBar i) + xpθ.2.1 i)) ''
        remodelFeasible X f U cBar) = 6 := by
    have h := (sInf_gammaCounterpart_eq_sInf_remodel hXne f U cBar huBar hU_bdd 1
      ⟨6, hleast.2⟩).symm.trans hsInf
    simpa only [Nat.cast_one] using h
  have hnofenchel : (⨅ k : Option (Fin 2), sInf ((fun x ↦
      (1 : ℝ) * Option.elim k 0 (fun j ↦ sSup (f j x '' U j) - f j x (cBar j)) +
        ∑ i : Fin 2, (f i x (cBar i) +
          max 0 ((sSup (f i x '' U i) - f i x (cBar i)) -
            Option.elim k 0 (fun j ↦ sSup (f j x '' U j) - f j x (cBar j))))) '' X)) = 6 := by
    have h := (sInf_gammaCounterpart_eq_iInf_noFenchel hXne f U cBar huBar hU_bdd 1
      ⟨6, hleast.2⟩).symm.trans hsInf
    simpa only [Nat.cast_one] using h
  exact ⟨hsInf, hremodel, hnofenchel⟩

end NonVacuityWitnesses

end Papers.arxiv_2304_01688
