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

public import PaperLib.Optimization.Robust.BudgetedUncertainty.DiscreteReduction

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.FinCases
import TauCeti.Data.EReal.Operations

/-!
# $\Gamma$-Counterparts for Robust Nonlinear Combinatorial and Discrete Optimization: Core Model

Core definitions and linear/interval reductions for uncorrelated $\Gamma$-counterparts of discrete
and mixed-integer nonlinear optimization problems with uncertain objectives:

1. **Combinatorial $\Gamma$-counterpart and Bertsimas--Sim oracle reformulation**:
   `Papers.arxiv_2304_01688.combGammaCounterpart` and
   `Papers.arxiv_2304_01688.combThresholdCounterpart`, together with the `EReal` oracle
   identity `Papers.arxiv_2304_01688.combGammaCounterpart_eq_combThresholdCounterpart`, the
   `Fin n` specialization
   `Papers.arxiv_2304_01688.combGammaCounterpart_fin_eq_combThresholdCounterpart`, and the
   real-valued `sInf` corollary `Papers.arxiv_2304_01688.sInf_combGammaCounterpart_eq`.
2. **General nonlinear $\Gamma$-counterpart framework**: termwise worst-case value
   `Papers.arxiv_2304_01688.gammaTermSup`, worst-case deviation
   `Papers.arxiv_2304_01688.gammaDeviation`, subset-contaminated objective
   `Papers.arxiv_2304_01688.gammaSubsetObj`, and general $\Gamma$-counterpart
   `Papers.arxiv_2304_01688.gammaCounterpart`, together with the nominal-plus-deviation
   decomposition `Papers.arxiv_2304_01688.gammaSubsetObj_eq_add_sum_deviation`, linear
   uncertainty reductions `Papers.arxiv_2304_01688.gammaCounterpart_linear_eq_shifted` and
   `Papers.arxiv_2304_01688.gammaCounterpart_linear_attained_eq`, and interval-uncertainty
   recovery of `combGammaCounterpart`
   (`Papers.arxiv_2304_01688.gammaCounterpart_interval_eq_combGammaCounterpart`,
   `Papers.arxiv_2304_01688.gammaCounterpart_interval_eq_combGammaCounterpart_of_isBinary`).

## Source correspondence

Corresponds to `arXiv:2304.01688v1`:

- `Revisiting_OR.tex` (`\label{sec:Rev}`, lines 3--30):
  `\label{Prob:NomComb}`,
  and `\label{Prob:RobustCounterpartComb}`.
- `Generalization_OR.tex` (`\label{Sec:General}`, lines 1--58):
  `\label{Prob:GeneralNomOpt}`, and linear/interval reductions (lines 44--57).
-/

@[expose] public section

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private `EReal` and finite-set helpers -/

section Helpers

private lemma coe_finset_sum_ereal {γ : Type*} (s : Finset γ) (g : γ → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_add, ih]

private lemma coe_sSup_eq_biSup_ereal {β : Type*} {U : Set β} (hU : U.Nonempty)
    {g : β → ℝ} (hbdd : BddAbove (g '' U)) :
    ((sSup (g '' U) : ℝ) : EReal) = ⨆ u ∈ U, (g u : EReal) := by
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨M, hM⟩ := hbdd
  have hne_bot : (⨆ u ∈ U, (g u : EReal)) ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe (g u₀))
      (le_iSup₂ (f := fun u _ ↦ (g u : EReal)) u₀ hu₀)).ne'
  have hne_top : (⨆ u ∈ U, (g u : EReal)) ≠ ⊤ := fun htop ↦
    EReal.coe_ne_top M (top_le_iff.mp
      (htop ▸ iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (hM ⟨u, hu, rfl⟩)))
  have hreal := EReal.coe_toReal hne_top hne_bot
  refine le_antisymm ?_
    (iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (le_csSup ⟨M, hM⟩ ⟨u, hu, rfl⟩))
  rw [← hreal, EReal.coe_le_coe_iff]
  refine csSup_le (Set.Nonempty.image g ⟨u₀, hu₀⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [← EReal.coe_le_coe_iff, hreal]
  exact le_iSup₂ (f := fun v _ ↦ (g v : EReal)) u hu

private lemma coe_discreteBudgetMax_eq_biSup_ereal {ι : Type*} [Fintype ι] (Γ : ℕ)
    (c₀ : ℝ) (w : ι → ℝ) :
    ((c₀ + Optimization.discreteBudgetMax Γ w : ℝ) : EReal) =
      ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        ((c₀ + ∑ i ∈ S, w i : ℝ) : EReal) := by
  obtain ⟨S₀, hS₀_le, hS₀_eq⟩ := Optimization.exists_finset_card_le_eq_discreteBudgetMax Γ w
  have hS₀_mem : S₀ ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S₀), hS₀_le⟩
  refine le_antisymm ?_ (iSup₂_le fun S hS ↦ EReal.coe_le_coe_iff.mpr ?_)
  · rw [← hS₀_eq]
    exact le_iSup₂ (f := fun S _ ↦ ((c₀ + ∑ i ∈ S, w i : ℝ) : EReal)) S₀ hS₀_mem
  · exact add_le_add_right (Optimization.sum_le_discreteBudgetMax (Finset.mem_filter.mp hS).2) c₀

private lemma finite_of_forall_isBinary {ι : Type*} [Finite ι] {X : Set (ι → ℝ)}
    (hX : ∀ x ∈ X, ∀ i, Optimization.IsBinary (x i)) : X.Finite := by
  have h01 : ({(0 : ℝ), 1} : Set ℝ).Finite := (Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)
  refine (Set.Finite.pi fun _ : ι ↦ h01).subset fun x hx i _ ↦ ?_
  rcases (Optimization.isBinary_iff (x i)).mp (hX x hx i) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr h1

end Helpers

/-! ### Section 1: Combinatorial $\Gamma$-counterpart and Bertsimas--Sim oracle reformulation -/

section CombinatorialGamma

variable {ι : Type*} [Fintype ι]

/-- Combinatorial $\Gamma$-counterpart optimal value
$\inf_{x \in \mathcal{X}} \left\{ \overline{c}^\top x +
\max_{|\mathcal{S}| \le \Gamma} \sum_{i \in \mathcal{S}} \Delta c_i x_i \right\}$ in `EReal` over a
feasible set `X : Set (ι → ℝ)` with nominal costs `cBar`, nonnegative cost deviations `Δc`, and
integer uncertainty budget `Γ`. -/
noncomputable def combGammaCounterpart (X : Set (ι → ℝ)) (cBar Δc : ι → ℝ) (Γ : ℕ) : EReal :=
  ⨅ x ∈ X, (((∑ i : ι, cBar i * x i) +
    Optimization.discreteBudgetMax Γ (fun i ↦ Δc i * x i) : ℝ) : EReal)

lemma combGammaCounterpart_def (X : Set (ι → ℝ)) (cBar Δc : ι → ℝ) :
    combGammaCounterpart X cBar Δc = fun (Γ : ℕ) ↦
      ⨅ x ∈ X, (((∑ i : ι, cBar i * x i) +
        Optimization.discreteBudgetMax Γ (fun i ↦ Δc i * x i) : ℝ) : EReal) := rfl

@[grind =]
lemma combGammaCounterpart_apply (X : Set (ι → ℝ)) (cBar Δc : ι → ℝ) (Γ : ℕ) :
    combGammaCounterpart X cBar Δc Γ =
      ⨅ x ∈ X, (((∑ i : ι, cBar i * x i) +
        Optimization.discreteBudgetMax Γ (fun i ↦ Δc i * x i) : ℝ) : EReal) := rfl

@[simp, grind =]
lemma combGammaCounterpart_empty (cBar Δc : ι → ℝ) (Γ : ℕ) :
    combGammaCounterpart (∅ : Set (ι → ℝ)) cBar Δc Γ = ⊤ := by
  simp [combGammaCounterpart_apply]

@[simp, grind =]
lemma combGammaCounterpart_zero (X : Set (ι → ℝ)) (cBar Δc : ι → ℝ) :
    combGammaCounterpart X cBar Δc 0 = ⨅ x ∈ X, ((∑ i : ι, cBar i * x i : ℝ) : EReal) := by
  simp [combGammaCounterpart_apply]

/-- Explicit subset-sum supremum form of `combGammaCounterpart` over subsets `S : Finset ι` of
cardinality at most `Γ`. -/
theorem combGammaCounterpart_eq_iInf_sup (X : Set (ι → ℝ)) (cBar Δc : ι → ℝ) (Γ : ℕ) :
    combGammaCounterpart X cBar Δc Γ =
      ⨅ x ∈ X, ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        (((∑ i : ι, cBar i * x i) + ∑ i ∈ S, Δc i * x i : ℝ) : EReal) :=
  iInf_congr fun x ↦ iInf_congr fun _ ↦
    coe_discreteBudgetMax_eq_biSup_ereal Γ (∑ i : ι, cBar i * x i) (fun i ↦ Δc i * x i)

/-- Bertsimas--Sim threshold oracle reformulation
$\min_{k \in \mathrm{Option}\,\iota} \left\{ \Gamma \Delta c_k +
\inf_{x \in \mathcal{X}} \left( \overline{c}^\top x +
\sum_{j \in \iota} \max\{0, \Delta c_j - \Delta c_k\} x_j \right) \right\}$ in `EReal`, where
`none` represents index $0$ with $\Delta c_0 = 0$. -/
noncomputable def combThresholdCounterpart (X : Set (ι → ℝ)) (cBar Δc : ι → ℝ) (Γ : ℕ) : EReal :=
  ⨅ k : Option ι, ((Γ : EReal) * ((Option.elim k 0 Δc : ℝ) : EReal) +
    ⨅ x ∈ X, (((∑ j : ι, cBar j * x j) +
      ∑ j : ι, max 0 (Δc j - Option.elim k 0 Δc) * x j : ℝ) : EReal))

lemma combThresholdCounterpart_def (X : Set (ι → ℝ)) (cBar Δc : ι → ℝ) :
    combThresholdCounterpart X cBar Δc = fun (Γ : ℕ) ↦
      ⨅ k : Option ι, ((Γ : EReal) * ((Option.elim k 0 Δc : ℝ) : EReal) +
        ⨅ x ∈ X, (((∑ j : ι, cBar j * x j) +
          ∑ j : ι, max 0 (Δc j - Option.elim k 0 Δc) * x j : ℝ) : EReal)) := rfl

@[grind =]
lemma combThresholdCounterpart_apply (X : Set (ι → ℝ)) (cBar Δc : ι → ℝ) (Γ : ℕ) :
    combThresholdCounterpart X cBar Δc Γ =
      ⨅ k : Option ι, ((Γ : EReal) * ((Option.elim k 0 Δc : ℝ) : EReal) +
        ⨅ x ∈ X, (((∑ j : ι, cBar j * x j) +
          ∑ j : ι, max 0 (Δc j - Option.elim k 0 Δc) * x j : ℝ) : EReal)) := rfl

@[simp, grind =]
lemma combThresholdCounterpart_empty (cBar Δc : ι → ℝ) (Γ : ℕ) :
    combThresholdCounterpart (∅ : Set (ι → ℝ)) cBar Δc Γ = ⊤ := by
  rw [combThresholdCounterpart_apply]
  refine top_unique (le_iInf fun k ↦ ?_)
  rw [iInf_emptyset, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_add_top]

/-- **Bertsimas--Sim oracle reformulation for binary programs**: for any binary feasible set
`X ⊆ {0, 1}^ι`, nominal vector `cBar`, nonnegative cost deviations `Δc`, and budget `Γ : ℕ`,
`combGammaCounterpart` coincides with `combThresholdCounterpart` in `EReal`. -/
theorem combGammaCounterpart_eq_combThresholdCounterpart {X : Set (ι → ℝ)}
    (hX : ∀ x ∈ X, ∀ i, Optimization.IsBinary (x i)) (cBar : ι → ℝ)
    {Δc : ι → ℝ} (hΔc : ∀ i, 0 ≤ Δc i) (Γ : ℕ) :
    combGammaCounterpart X cBar Δc Γ = combThresholdCounterpart X cBar Δc Γ :=
  Optimization.iInf_add_discreteBudgetMax_eq_iInf X (fun x ↦ ∑ i : ι, cBar i * x i) hΔc
    (fun x i ↦ x i) hX Γ

/-- Real-valued `sInf` Bertsimas--Sim oracle reformulation on a nonempty binary feasible set
`X ⊆ {0, 1}^ι`: because `{0, 1}^ι` is finite, lower boundedness holds automatically. -/
theorem sInf_combGammaCounterpart_eq {X : Set (ι → ℝ)} (hXne : X.Nonempty)
    (hX : ∀ x ∈ X, ∀ i, Optimization.IsBinary (x i)) (cBar : ι → ℝ)
    {Δc : ι → ℝ} (hΔc : ∀ i, 0 ≤ Δc i) (Γ : ℕ) :
    sInf ((fun x : ι → ℝ ↦ (∑ i : ι, cBar i * x i) +
      Optimization.discreteBudgetMax Γ (fun i ↦ Δc i * x i)) '' X) =
      ⨅ k : Option ι, ((Γ : ℝ) * Option.elim k 0 Δc +
        sInf ((fun x : ι → ℝ ↦ (∑ j : ι, cBar j * x j) +
          ∑ j : ι, max 0 (Δc j - Option.elim k 0 Δc) * x j) '' X)) :=
  Optimization.sInf_add_discreteBudgetMax_eq_iInf hXne (fun x ↦ ∑ i : ι, cBar i * x i) hΔc
    (fun x i ↦ x i) hX Γ ((finite_of_forall_isBinary hX).image _).bddBelow

/-- `Fin n` specialization of `combGammaCounterpart_eq_combThresholdCounterpart` over
`X : Set (Fin n → ℝ)` and threshold index type `Option (Fin n)`. -/
theorem combGammaCounterpart_fin_eq_combThresholdCounterpart {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ i, Optimization.IsBinary (x i)) (cBar : Fin n → ℝ)
    {Δc : Fin n → ℝ} (hΔc : ∀ i, 0 ≤ Δc i) (Γ : ℕ) :
    combGammaCounterpart X cBar Δc Γ = combThresholdCounterpart X cBar Δc Γ :=
  combGammaCounterpart_eq_combThresholdCounterpart hX cBar hΔc Γ

end CombinatorialGamma

/-! ### Section 2: General nonlinear $\Gamma$-counterpart and linear/interval reductions -/

section GeneralGammaFramework

/-- Termwise worst-case objective value $\sup_{u \in U} f(x, u)$ in `EReal` for a function
`f : α → β → ℝ` over an uncertainty set `U : Set β` at decision `x : α`. -/
noncomputable def gammaTermSup {α β : Type*} (f : α → β → ℝ) (U : Set β) (x : α) : EReal :=
  ⨆ u ∈ U, (f x u : EReal)

lemma gammaTermSup_def {α β : Type*} (f : α → β → ℝ) (U : Set β) :
    gammaTermSup f U = fun x ↦ ⨆ u ∈ U, (f x u : EReal) := rfl

@[grind =]
lemma gammaTermSup_apply {α β : Type*} (f : α → β → ℝ) (U : Set β) (x : α) :
    gammaTermSup f U x = ⨆ u ∈ U, (f x u : EReal) := rfl

@[simp, grind =]
lemma gammaTermSup_empty {α β : Type*} (f : α → β → ℝ) (x : α) :
    gammaTermSup f (∅ : Set β) x = ⊥ := by
  simp [gammaTermSup_apply]

@[simp, grind =]
lemma gammaTermSup_singleton {α β : Type*} (f : α → β → ℝ) (u₀ : β) (x : α) :
    gammaTermSup f {u₀} x = (f x u₀ : EReal) := by
  simp [gammaTermSup_apply]

/-- Evaluating `f x u` at any `u ∈ U` lower-bounds `gammaTermSup f U x`. -/
theorem le_gammaTermSup {α β : Type*} (f : α → β → ℝ) {U : Set β} {u : β} (hu : u ∈ U) (x : α) :
    (f x u : EReal) ≤ gammaTermSup f U x :=
  le_iSup₂ (f := fun v _ ↦ (f x v : EReal)) u hu

/-- When `U` is nonempty, `gammaTermSup f U x` is never `⊥`. -/
theorem gammaTermSup_ne_bot {α β : Type*} (f : α → β → ℝ) {U : Set β}
    (hU : U.Nonempty) (x : α) :
    gammaTermSup f U x ≠ ⊥ := by
  obtain ⟨u₀, hu₀⟩ := hU
  exact (lt_of_lt_of_le (EReal.bot_lt_coe (f x u₀)) (le_gammaTermSup f hu₀ x)).ne'

/-- When `U` is nonempty and `f x '' U` is bounded above in `ℝ`, `gammaTermSup f U x` equals the
coercion of `sSup (f x '' U)`. -/
theorem gammaTermSup_eq_coe_sSup {α β : Type*} (f : α → β → ℝ) {U : Set β} (hU : U.Nonempty)
    {x : α} (hbdd : BddAbove (f x '' U)) :
    gammaTermSup f U x = ((sSup (f x '' U) : ℝ) : EReal) :=
  (coe_sSup_eq_biSup_ereal hU hbdd).symm

/-- Termwise worst-case deviation $\theta(x) = \sup_{u \in U} f(x, u) - f(x, \overline{u})$ in
`EReal` relative to a nominal parameter `uBar : β`. -/
noncomputable def gammaDeviation {α β : Type*} (f : α → β → ℝ) (U : Set β) (uBar : β) (x : α) :
    EReal :=
  gammaTermSup f U x - (f x uBar : EReal)

lemma gammaDeviation_def {α β : Type*} (f : α → β → ℝ) (U : Set β) (uBar : β) :
    gammaDeviation f U uBar = fun x ↦ gammaTermSup f U x - (f x uBar : EReal) := rfl

@[grind =]
lemma gammaDeviation_apply {α β : Type*} (f : α → β → ℝ) (U : Set β) (uBar : β) (x : α) :
    gammaDeviation f U uBar x = gammaTermSup f U x - (f x uBar : EReal) := rfl

@[simp, grind =]
lemma gammaDeviation_singleton {α β : Type*} (f : α → β → ℝ) (uBar : β) (x : α) :
    gammaDeviation f {uBar} uBar x = 0 := by
  rw [gammaDeviation_apply, gammaTermSup_singleton, ← EReal.coe_sub, sub_self, EReal.coe_zero]

/-- `gammaDeviation` commutes the real nominal subtraction inside the supremum over `U`. -/
theorem gammaDeviation_eq_iSup_sub {α β : Type*} (f : α → β → ℝ) (U : Set β) (uBar : β) (x : α) :
    gammaDeviation f U uBar x = ⨆ u ∈ U, ((f x u - f x uBar : ℝ) : EReal) := by
  rw [gammaDeviation_apply, gammaTermSup_apply, ← EReal.iSup_sub_coe]
  refine iSup_congr fun u ↦ ?_
  by_cases hu : u ∈ U <;> simp [hu, ← EReal.coe_sub]

/-- Whenever the nominal parameter `uBar` lies in `U`, `gammaDeviation f U uBar x` is
nonnegative. -/
theorem gammaDeviation_nonneg {α β : Type*} (f : α → β → ℝ) {U : Set β} {uBar : β}
    (huBar : uBar ∈ U) (x : α) :
    0 ≤ gammaDeviation f U uBar x := by
  rw [gammaDeviation_eq_iSup_sub]
  simpa using le_iSup₂ (f := fun u _ ↦ ((f x u - f x uBar : ℝ) : EReal)) uBar huBar

/-- Whenever `uBar ∈ U`, `gammaDeviation f U uBar x` is never `⊥`. -/
theorem gammaDeviation_ne_bot {α β : Type*} (f : α → β → ℝ) {U : Set β} {uBar : β}
    (huBar : uBar ∈ U) (x : α) :
    gammaDeviation f U uBar x ≠ ⊥ :=
  (lt_of_lt_of_le EReal.bot_lt_zero (gammaDeviation_nonneg f huBar x)).ne'

/-- Exact decomposition `gammaTermSup f U x = f x uBar + gammaDeviation f U uBar x` in `EReal`
without finiteness assumptions. -/
theorem gammaTermSup_eq_coe_add_gammaDeviation {α β : Type*} (f : α → β → ℝ) (U : Set β)
    (uBar : β) (x : α) :
    gammaTermSup f U x = (f x uBar : EReal) + gammaDeviation f U uBar x := by
  rw [gammaDeviation_apply, add_comm, EReal.sub_add_cancel]

/-- Real `sSup` formula for `gammaDeviation` when `uBar ∈ U` and `f x '' U` is bounded above. -/
theorem gammaDeviation_eq_coe_sSup_sub {α β : Type*} (f : α → β → ℝ) {U : Set β} {uBar : β}
    (huBar : uBar ∈ U) {x : α} (hbdd : BddAbove (f x '' U)) :
    gammaDeviation f U uBar x = ((sSup (f x '' U) - f x uBar : ℝ) : EReal) := by
  rw [gammaDeviation_apply, gammaTermSup_eq_coe_sSup f ⟨uBar, huBar⟩ hbdd, ← EReal.coe_sub]

/-- Subset-contaminated objective
$\sum_{i \in S} \sup_{u^i \in \mathcal{U}_i} f_i(x, u^i) +
\sum_{i \in \iota \setminus S} f_i(x, \overline{u}^i)$ in `EReal` for a deviating index subset
`S : Finset ι`. -/
noncomputable def gammaSubsetObj {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (S : Finset ι) (x : α) : EReal :=
  let _ := Classical.decEq ι
  (∑ i ∈ S, gammaTermSup (f i) (U i) x) + ∑ i ∈ Finset.univ \ S, (f i x (uBar i) : EReal)

lemma gammaSubsetObj_def {ι α : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (S : Finset ι) :
    gammaSubsetObj f U uBar S = fun x ↦
      (∑ i ∈ S, gammaTermSup (f i) (U i) x) + ∑ i ∈ Finset.univ \ S, (f i x (uBar i) : EReal) := by
  funext x
  unfold gammaSubsetObj
  dsimp only
  have hs : @SDiff.sdiff (Finset ι) (@Finset.instSDiff ι (Classical.decEq ι)) Finset.univ S =
      Finset.univ \ S := by
    ext i
    simp
  rw [hs]

@[grind =]
lemma gammaSubsetObj_apply {ι α : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (S : Finset ι) (x : α) :
    gammaSubsetObj f U uBar S x =
      (∑ i ∈ S, gammaTermSup (f i) (U i) x) + ∑ i ∈ Finset.univ \ S, (f i x (uBar i) : EReal) :=
  congrFun (gammaSubsetObj_def f U uBar S) x

@[simp, grind =]
lemma gammaSubsetObj_empty {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (x : α) :
    gammaSubsetObj f U uBar ∅ x = ((∑ i : ι, f i x (uBar i) : ℝ) : EReal) := by
  classical
  rw [gammaSubsetObj_apply, coe_finset_sum_ereal]
  simp

@[simp, grind =]
lemma gammaSubsetObj_univ {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (x : α) :
    gammaSubsetObj f U uBar Finset.univ x = ∑ i : ι, gammaTermSup (f i) (U i) x := by
  classical
  rw [gammaSubsetObj_apply]
  simp

/-- **Nominal-plus-deviation decomposition**: for every subset `S : Finset ι` and decision `x : α`,
`gammaSubsetObj f U uBar S x` decomposes in `EReal` into the total nominal objective plus the sum
over `S` of `gammaDeviation`. -/
theorem gammaSubsetObj_eq_add_sum_deviation {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i)
    (S : Finset ι) (x : α) :
    gammaSubsetObj f U uBar S x =
      ((∑ i : ι, f i x (uBar i) : ℝ) : EReal) +
        ∑ i ∈ S, gammaDeviation (f i) (U i) (uBar i) x := by
  classical
  rw [gammaSubsetObj_apply]
  calc (∑ i ∈ S, gammaTermSup (f i) (U i) x) + ∑ i ∈ Finset.univ \ S, (f i x (uBar i) : EReal)
      = (∑ i ∈ S, ((f i x (uBar i) : EReal) + gammaDeviation (f i) (U i) (uBar i) x)) +
          ∑ i ∈ Finset.univ \ S, (f i x (uBar i) : EReal) := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦
          gammaTermSup_eq_coe_add_gammaDeviation (f i) (U i) (uBar i) x
    _ = ((∑ i ∈ Finset.univ \ S, (f i x (uBar i) : EReal)) +
          ∑ i ∈ S, (f i x (uBar i) : EReal)) +
          ∑ i ∈ S, gammaDeviation (f i) (U i) (uBar i) x := by
        rw [Finset.sum_add_distrib]
        ac_rfl
    _ = ((∑ i : ι, f i x (uBar i) : ℝ) : EReal) +
          ∑ i ∈ S, gammaDeviation (f i) (U i) (uBar i) x := by
        rw [Finset.sum_sdiff (Finset.subset_univ S), ← coe_finset_sum_ereal]

/-- When `1 ≤ Γ` and some index `i₀` has infinite worst-case deviation at `x`, the inner budgeted
supremum of `gammaSubsetObj` equals `⊤`. -/
theorem gammaSubsetObj_sup_eq_top_of_exists_top {ι α : Type*} {β : ι → Type*} [Fintype ι]
    {f : ∀ i, α → β i → ℝ} {U : ∀ i, Set (β i)} {uBar : ∀ i, β i} {Γ : ℕ} (hΓ : 1 ≤ Γ)
    {x : α} {i₀ : ι} (hi₀ : gammaDeviation (f i₀) (U i₀) (uBar i₀) x = ⊤) :
    (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
      gammaSubsetObj f U uBar S x) = ⊤ := by
  refine top_unique ?_
  have hmem : ({i₀} : Finset ι) ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simpa using hΓ⟩
  have hval : gammaSubsetObj f U uBar {i₀} x = ⊤ := by
    rw [gammaSubsetObj_eq_add_sum_deviation, Finset.sum_singleton, hi₀, EReal.coe_add_top]
  exact hval ▸ le_iSup₂ (f := fun S _ ↦ gammaSubsetObj f U uBar S x) {i₀} hmem

/-- When `∀ i, uBar i ∈ U i` and every `gammaDeviation` at `x` is finite (`≠ ⊤`), the inner
budgeted supremum of `gammaSubsetObj` equals the nominal sum plus `discreteBudgetMax` of the real
deviations `(gammaDeviation (f i) (U i) (uBar i) x).toReal`. -/
theorem gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top {ι α : Type*} {β : ι → Type*}
    [Fintype ι] {f : ∀ i, α → β i → ℝ} {U : ∀ i, Set (β i)} {uBar : ∀ i, β i}
    (huBar : ∀ i, uBar i ∈ U i) (Γ : ℕ) {x : α}
    (hfin : ∀ i, gammaDeviation (f i) (U i) (uBar i) x ≠ ⊤) :
    (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
      gammaSubsetObj f U uBar S x) =
      (((∑ i : ι, f i x (uBar i)) +
        Optimization.discreteBudgetMax Γ
          (fun i ↦ (gammaDeviation (f i) (U i) (uBar i) x).toReal) : ℝ) : EReal) := by
  rw [coe_discreteBudgetMax_eq_biSup_ereal]
  refine iSup_congr fun S ↦ iSup_congr fun _ ↦ ?_
  rw [gammaSubsetObj_eq_add_sum_deviation, EReal.coe_add, coe_finset_sum_ereal S]
  refine congrArg (((∑ i : ι, f i x (uBar i) : ℝ) : EReal) + ·) ?_
  exact Finset.sum_congr rfl fun i _ ↦
    (EReal.coe_toReal (hfin i) (gammaDeviation_ne_bot (f i) (huBar i) x)).symm

/-- **General $\Gamma$-counterpart**
$\inf_{x \in \mathcal{X}} \sup_{\mathcal{S} \subseteq \iota : |\mathcal{S}| \le \Gamma}
\left\{ \sum_{i \in \mathcal{S}} \sup_{u^i \in \mathcal{U}_i} f_i(x, u^i) +
\sum_{i \in \iota \setminus \mathcal{S}} f_i(x, \overline{u}^i) \right\}$ in `EReal` for an
arbitrary decision set `X : Set α`, index family `ι`, objective terms `f`, uncorrelated uncertainty
sets `U`, nominal parameters `uBar`, and integer budget `Γ : ℕ`. -/
noncomputable def gammaCounterpart {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) : EReal :=
  ⨅ x ∈ X, ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
    gammaSubsetObj f U uBar S x

lemma gammaCounterpart_def {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) :
    gammaCounterpart X f U uBar = fun (Γ : ℕ) ↦
      ⨅ x ∈ X, ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        gammaSubsetObj f U uBar S x := rfl

@[grind =]
lemma gammaCounterpart_apply {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    gammaCounterpart X f U uBar Γ =
      ⨅ x ∈ X, ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        gammaSubsetObj f U uBar S x := rfl

@[simp, grind =]
lemma gammaCounterpart_empty {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    gammaCounterpart (∅ : Set α) f U uBar Γ = ⊤ := by
  simp [gammaCounterpart_apply]

@[simp, grind =]
lemma gammaCounterpart_zero {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) :
    gammaCounterpart X f U uBar 0 = ⨅ x ∈ X, ((∑ i : ι, f i x (uBar i) : ℝ) : EReal) := by
  rw [gammaCounterpart_apply]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
  have hfilter : Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ 0) = {∅} := by
    ext S
    simp
  rw [hfilter]
  simp

/-- Equivalent formulation of `gammaCounterpart` indexing subsets over
`(Finset.univ : Finset (Finset ι)).filter (·.card ≤ Γ)`. -/
theorem gammaCounterpart_eq_biSup_filter {ι α : Type*} {β : ι → Type*} [Fintype ι]
    (X : Set α) (f : ∀ i, α → β i → ℝ) (U : ∀ i, Set (β i)) (uBar : ∀ i, β i) (Γ : ℕ) :
    gammaCounterpart X f U uBar Γ =
      ⨅ x ∈ X, ⨆ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S ↦ S.card ≤ Γ),
        gammaSubsetObj f U uBar S x := by
  rw [gammaCounterpart_apply]
  have hset : Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ) =
      (Finset.univ : Finset (Finset ι)).filter (fun S ↦ S.card ≤ Γ) := by
    ext S
    simp
  rw [hset]

/-- **Linear-uncertainty shifted-set reduction**: when each term has the bilinear form
`f i x u = B i u (l i x)` for `ℝ`-linear pairings `B i : E i →ₗ[ℝ] F i →ₗ[ℝ] ℝ`, `gammaCounterpart`
rewrites as the nominal sum plus the budgeted supremum over shifted uncertainty sets
`(· - uBar i) '' U i`. -/
theorem gammaCounterpart_linear_eq_shifted {ι α : Type*} {E F : ι → Type*} [Fintype ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℝ (F i)]
    (X : Set α) (B : ∀ i, E i →ₗ[ℝ] F i →ₗ[ℝ] ℝ) (l : ∀ i, α → F i)
    (U : ∀ i, Set (E i)) (uBar : ∀ i, E i) (Γ : ℕ) :
    gammaCounterpart X (fun i x u ↦ B i u (l i x)) U uBar Γ =
      ⨅ x ∈ X, (((∑ i : ι, B i (uBar i) (l i x) : ℝ) : EReal) +
        ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
          ∑ i ∈ S, ⨆ z ∈ (· - uBar i) '' U i, ((B i z (l i x) : ℝ) : EReal)) := by
  rw [gammaCounterpart_apply]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
  have hdev : ∀ i : ι, gammaDeviation (fun y u ↦ B i u (l i y)) (U i) (uBar i) x =
      ⨆ z ∈ (· - uBar i) '' U i, ((B i z (l i x) : ℝ) : EReal) := fun i ↦ by
    rw [gammaDeviation_eq_iSup_sub, iSup_image]
    refine iSup_congr fun u ↦ iSup_congr fun _ ↦ ?_
    rw [map_sub, LinearMap.sub_apply]
  have hpull : ∀ (c : ℝ) (g : Finset ι → EReal),
      (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ), ((c : EReal) + g S)) =
        (c : EReal) + ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ), g S := by
    intro c g
    let P := Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ)
    have h1 : (⨆ S ∈ P, ((c : EReal) + g S)) = ⨆ S : {S // S ∈ P}, ((c : EReal) + g S.1) :=
      iSup_subtype'
    have h2 : (⨆ S ∈ P, g S) = ⨆ S : {S // S ∈ P}, g S.1 := iSup_subtype'
    rw [h1, h2]
    simpa [sub_eq_add_neg, EReal.coe_neg, add_comm] using
      (EReal.iSup_sub_coe (fun S : {S // S ∈ P} ↦ g S.1) (-c))
  calc ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        gammaSubsetObj (fun i y u ↦ B i u (l i y)) U uBar S x
      = ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
          (((∑ i : ι, B i (uBar i) (l i x) : ℝ) : EReal) +
            ∑ i ∈ S, ⨆ z ∈ (· - uBar i) '' U i, ((B i z (l i x) : ℝ) : EReal)) := by
        refine iSup_congr fun S ↦ iSup_congr fun _ ↦ ?_
        rw [gammaSubsetObj_eq_add_sum_deviation]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ hdev i
    _ = ((∑ i : ι, B i (uBar i) (l i x) : ℝ) : EReal) +
          ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
            ∑ i ∈ S, ⨆ z ∈ (· - uBar i) '' U i, ((B i z (l i x) : ℝ) : EReal) :=
        hpull _ _

/-- **Linear-uncertainty reduction with attained worst-case scenarios**: when for each `x ∈ X` and
`i : ι`, `w x i ∈ U i` attains the maximum of `u ↦ B i u (l i x)` over `U i`, `gammaCounterpart`
reduces to `discreteBudgetMax` with weights `B i (w x i - uBar i) (l i x)`. -/
theorem gammaCounterpart_linear_attained_eq {ι α : Type*} {E F : ι → Type*} [Fintype ι]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℝ (F i)]
    {X : Set α} (B : ∀ i, E i →ₗ[ℝ] F i →ₗ[ℝ] ℝ) (l : ∀ i, α → F i)
    (U : ∀ i, Set (E i)) (uBar : ∀ i, E i) {w : α → ∀ i, E i}
    (hw : ∀ x ∈ X, ∀ i, IsGreatest ((fun u ↦ B i u (l i x)) '' U i) (B i (w x i) (l i x)))
    (Γ : ℕ) :
    gammaCounterpart X (fun i x u ↦ B i u (l i x)) U uBar Γ =
      ⨅ x ∈ X, (((∑ i : ι, B i (uBar i) (l i x)) +
        Optimization.discreteBudgetMax Γ
          (fun i ↦ B i (w x i - uBar i) (l i x)) : ℝ) : EReal) := by
  rw [gammaCounterpart_apply]
  refine iInf_congr fun x ↦ iInf_congr fun hx ↦ ?_
  rw [coe_discreteBudgetMax_eq_biSup_ereal]
  refine iSup_congr fun S ↦ iSup_congr fun _ ↦ ?_
  rw [gammaSubsetObj_eq_add_sum_deviation, EReal.coe_add, coe_finset_sum_ereal S]
  refine congrArg (((∑ i : ι, B i (uBar i) (l i x) : ℝ) : EReal) + ·)
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  obtain ⟨⟨u₀, hu₀, hEq₀⟩, hmax⟩ := hw x hx i
  have hsup : gammaTermSup (fun y u ↦ B i u (l i y)) (U i) x =
      ((B i (w x i) (l i x) : ℝ) : EReal) :=
    le_antisymm
      (iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (hmax ⟨u, hu, rfl⟩))
      (hEq₀ ▸ le_gammaTermSup (fun y u ↦ B i u (l i y)) hu₀ x)
  rw [gammaDeviation_apply, hsup, ← EReal.coe_sub, map_sub, LinearMap.sub_apply]

/-- **Interval-uncertainty specialization to `combGammaCounterpart`**: on nonnegative decision
vectors `x ∈ X` (`∀ i, 0 ≤ x i`) with interval uncertainty `Set.Icc (cBar i) (cBar i + Δc i)`
(`0 ≤ Δc i`) and linear coordinate terms `f i x c = c * x i`, `gammaCounterpart` recovers
`combGammaCounterpart X cBar Δc Γ`. -/
theorem gammaCounterpart_interval_eq_combGammaCounterpart {ι : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} (hx_nonneg : ∀ x ∈ X, ∀ i, 0 ≤ x i) (cBar : ι → ℝ)
    {Δc : ι → ℝ} (hΔc : ∀ i, 0 ≤ Δc i) (Γ : ℕ) :
    gammaCounterpart X (fun i (x : ι → ℝ) c ↦ c * x i)
      (fun i ↦ Set.Icc (cBar i) (cBar i + Δc i)) cBar Γ =
      combGammaCounterpart X cBar Δc Γ := by
  let B : ι → ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.mul ℝ ℝ
  have hatt : ∀ x ∈ X, ∀ i : ι,
      IsGreatest ((fun c : ℝ ↦ B i c (x i)) '' Set.Icc (cBar i) (cBar i + Δc i))
        (B i (cBar i + Δc i) (x i)) := fun x hx i ↦ by
    refine ⟨⟨cBar i + Δc i, ⟨le_add_of_nonneg_right (hΔc i), le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact mul_le_mul_of_nonneg_right hc.2 (hx_nonneg x hx i)
  have hlin := gammaCounterpart_linear_attained_eq B (fun i (x : ι → ℝ) ↦ x i)
    (fun i ↦ Set.Icc (cBar i) (cBar i + Δc i)) cBar hatt Γ
  simpa [B, combGammaCounterpart_apply, add_sub_cancel_left] using hlin

/-- Binary-domain corollary of `gammaCounterpart_interval_eq_combGammaCounterpart` for
`X ⊆ {0, 1}^ι`. -/
theorem gammaCounterpart_interval_eq_combGammaCounterpart_of_isBinary {ι : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} (hX : ∀ x ∈ X, ∀ i, Optimization.IsBinary (x i)) (cBar : ι → ℝ)
    {Δc : ι → ℝ} (hΔc : ∀ i, 0 ≤ Δc i) (Γ : ℕ) :
    gammaCounterpart X (fun i (x : ι → ℝ) c ↦ c * x i)
      (fun i ↦ Set.Icc (cBar i) (cBar i + Δc i)) cBar Γ =
      combGammaCounterpart X cBar Δc Γ :=
  gammaCounterpart_interval_eq_combGammaCounterpart (fun x hx i ↦ (hX x hx i).nonneg) cBar hΔc Γ

end GeneralGammaFramework

end Papers.arxiv_2304_01688
