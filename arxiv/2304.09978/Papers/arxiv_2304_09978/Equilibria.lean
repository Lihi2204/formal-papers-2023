module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Marris, Ian Gemp, Georgios Piliouras,
   "Equilibrium-Invariant Embedding, Metric Space, and Fundamental Set of $2\times2$ Normal-Form
   Games", arXiv:2304.09978 (v1), https://arxiv.org/abs/2304.09978. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Normal-Form Game Deviation Gains and Approximate Equilibrium Concepts

This module formalizes the deviation gains and approximate equilibrium solution concepts for
finite $N$-player normal-form games on `Convexity.StdSimplex`, matching Section 2 and the
two-strategy equilibrium equivalence of Section 3.2 of `arXiv:2304.09978v1`.

## Main declarations

- `Papers.«arxiv-2304.09978».wsceGain`, `Papers.«arxiv-2304.09978».ceGain`,
  `Papers.«arxiv-2304.09978».cceGain`: WSCE, CE, and CCE deviation gains and their summation
  identities.
- `Papers.«arxiv-2304.09978».marginalWeight`: player marginal distribution of a joint strategy
  distribution on $\prod_j A_j$.
- `Papers.«arxiv-2304.09978».IsEpsWSCE`, `Papers.«arxiv-2304.09978».IsEpsCE`,
  `Papers.«arxiv-2304.09978».IsEpsCCE`, `Papers.«arxiv-2304.09978».IsEpsNE`,
  `Papers.«arxiv-2304.09978».IsEpsWSNE`: approximate correlated, coarse correlated, mixed Nash, and
  well-supported equilibrium predicates (with per-player-action tolerances and constant-per-player
  specializations).
- `Papers.«arxiv-2304.09978».isEpsWSCE_zero_iff_isEpsCE`,
  `Papers.«arxiv-2304.09978».isEpsCE_zero_iff_isCorrelatedEquilibrium`,
  `Papers.«arxiv-2304.09978».isEpsNE_zero_iff_isMixedNashEquilibrium`,
  `Papers.«arxiv-2304.09978».isEpsWSNE_zero_iff_isEpsNE`: exact zero-approximation equivalences
  connecting to `GameTheory.IsCorrelatedEquilibrium` and `GameTheory.IsMixedNashEquilibrium`.
- `Papers.«arxiv-2304.09978».isEpsCCE_iff_isEpsCE_of_card_eq_two`: equivalence of $\varepsilon$-CCE
  and $\varepsilon$-CE for $N$-player binary-strategy games.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.09978v1`):

- `\label{eq:wsce_def}`: `wsceGain`, `marginalWeight`, `IsEpsWSCE`, `isEpsWSCE_iff_cond`.
- `\label{eq:ce_def}`: `ceGain`, `IsEpsCE`, `sum_ceGain_eq_cceGain`,
  `isEpsWSCE_zero_iff_isEpsCE`, `isEpsCE_zero_iff_isCorrelatedEquilibrium`.
- `\label{eq:cce_def}`: `cceGain`, `IsEpsCCE`, `IsEpsCE.isEpsCCE_zero`.
- `\label{eq:ne_def}`: `IsEpsNE`, `isEpsNE_iff_isEpsCE`,
  `isEpsNE_zero_iff_isMixedNashEquilibrium`.
- `\label{eq:wsne_def}`: `IsEpsWSNE`, `isEpsWSNE_iff_isEpsWSCE`,
  `isEpsWSNE_zero_iff_isEpsNE`.
- `\label{remark:two_strategy_cce}`: `isEpsCCE_iff_isEpsCE_of_card_eq_two`.
-/

@[expose] public section

namespace Papers.arxiv_2304_09978

section DeviationGains

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

/-- Deviation gain $A^{\mathrm{WSCE}}_p(a'_p, a''_p, a) = G_p(a'_p, a_{-p}) - G_p(a''_p, a_{-p})$
for player $p$ switching from recommended action $a''_p$ to $a'_p$ given opponent actions in $a$. -/
def wsceGain (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' a'' : A p) (a : ∀ j, A j) : ℝ :=
  G p (Function.update a p a') - G p (Function.update a p a'')

/-- Definitional equality for `wsceGain`. -/
theorem wsceGain_def (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' a'' : A p) (a : ∀ j, A j) :
    wsceGain G p a' a'' a = G p (Function.update a p a') - G p (Function.update a p a'') :=
  rfl

/-- Pointwise evaluation formula for `wsceGain`. -/
@[simp, grind =]
theorem wsceGain_apply (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' a'' : A p) (a : ∀ j, A j) :
    wsceGain G p a' a'' a = G p (Function.update a p a') - G p (Function.update a p a'') :=
  rfl

/-- Invariance of `wsceGain` under replacing player $p$'s coordinate in `a`. -/
theorem wsceGain_update_self (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' a'' x : A p)
    (a : ∀ j, A j) :
    wsceGain G p a' a'' (Function.update a p x) = wsceGain G p a' a'' a := by
  simp only [wsceGain_apply, Function.update_idem]

/-- Correlated equilibrium deviation gain $A^{\mathrm{CE}}_p(a'_p, a''_p, a)$, equal to
`wsceGain G p a' a'' a` when $a_p = a''_p$ and $0$ otherwise. -/
def ceGain [∀ i, DecidableEq (A i)] (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' a'' : A p)
    (a : ∀ j, A j) : ℝ :=
  if a p = a'' then G p (Function.update a p a') - G p a else 0

/-- Definitional equality for `ceGain`. -/
theorem ceGain_def [∀ i, DecidableEq (A i)] (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' a'' : A p)
    (a : ∀ j, A j) :
    ceGain G p a' a'' a = if a p = a'' then G p (Function.update a p a') - G p a else 0 :=
  rfl

/-- Pointwise evaluation formula for `ceGain`. -/
@[grind =]
theorem ceGain_apply [∀ i, DecidableEq (A i)] (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' a'' : A p)
    (a : ∀ j, A j) :
    ceGain G p a' a'' a = if a p = a'' then G p (Function.update a p a') - G p a else 0 :=
  rfl

/-- `ceGain` vanishes whenever $a_p = a''_p$ equals the deviation action $a'_p$. -/
@[simp]
theorem ceGain_self [∀ i, DecidableEq (A i)] (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' : A p)
    (a : ∀ j, A j) :
    ceGain G p a' a' a = 0 := by
  simp only [ceGain_apply]
  split_ifs with h
  · rw [← h, Function.update_eq_self, sub_self]
  · rfl

/-- When $a_p = a''_p$, `ceGain G p a' a'' a` equals `wsceGain G p a' a'' a`. -/
theorem ceGain_eq_wsceGain_of_eq [∀ i, DecidableEq (A i)] (G : ι → (∀ j, A j) → ℝ) (p : ι)
    {a' a'' : A p} {a : ∀ j, A j} (h : a p = a'') :
    ceGain G p a' a'' a = wsceGain G p a' a'' a := by
  have hupd : Function.update a p a'' = a := by
    rw [← h]; exact Function.update_eq_self p a
  simp only [ceGain_apply, h, ↓reduceIte, wsceGain_apply, hupd]

/-- Coarse correlated equilibrium deviation gain
$A^{\mathrm{CCE}}_p(a'_p, a) = G_p(a'_p, a_{-p}) - G_p(a)$. -/
def cceGain (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' : A p) (a : ∀ j, A j) : ℝ :=
  G p (Function.update a p a') - G p a

/-- Definitional equality for `cceGain`. -/
theorem cceGain_def (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' : A p) (a : ∀ j, A j) :
    cceGain G p a' a = G p (Function.update a p a') - G p a :=
  rfl

/-- Pointwise evaluation formula for `cceGain`. -/
@[simp, grind =]
theorem cceGain_apply (G : ι → (∀ j, A j) → ℝ) (p : ι) (a' : A p) (a : ∀ j, A j) :
    cceGain G p a' a = G p (Function.update a p a') - G p a :=
  rfl

/-- Summing `ceGain G p a' a'' a` over all recommended actions $a''_p$ recovers
`cceGain G p a' a`. -/
@[simp]
theorem sum_ceGain_eq_cceGain (G : ι → (∀ j, A j) → ℝ) (p : ι) [Fintype (A p)]
    [∀ i, DecidableEq (A i)] (a' : A p) (a : ∀ j, A j) :
    ∑ a'' : A p, ceGain G p a' a'' a = cceGain G p a' a := by
  rw [Finset.sum_eq_single (a p)]
  · simp [ceGain_apply, cceGain_apply]
  · intro a'' _ hne
    simp [ceGain_apply, hne.symm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Summing `ceGain G p a' a'' a` over player $p$'s coordinate $a_p$ recovers `wsceGain`. -/
@[simp]
theorem sum_update_ceGain_eq_wsceGain (G : ι → (∀ j, A j) → ℝ) (p : ι) [Fintype (A p)]
    [∀ i, DecidableEq (A i)] (a' a'' : A p) (a : ∀ j, A j) :
    ∑ x : A p, ceGain G p a' a'' (Function.update a p x) = wsceGain G p a' a'' a := by
  rw [Finset.sum_eq_single a'']
  · simp [ceGain_apply, wsceGain_apply]
  · intro x _ hne
    simp [ceGain_apply, hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end DeviationGains

section Equilibria

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

section MarginalAndCorrelated

variable [∀ i, DecidableEq (A i)]

/-- Marginal probability assigned by joint distribution $\sigma \in \Delta(\prod_j A_j)$ to action
$a''_p \in A_p$ of player $p$. -/
noncomputable def marginalWeight (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (p : ι)
    (a'' : A p) : ℝ :=
  ∑ a : (∀ j, A j) with a p = a'', σ.weights a

/-- Definitional equality for `marginalWeight`. -/
theorem marginalWeight_def (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (p : ι) (a'' : A p) :
    marginalWeight σ p a'' = ∑ a : (∀ j, A j) with a p = a'', σ.weights a :=
  rfl

/-- Pointwise evaluation formula for `marginalWeight`. -/
@[grind =]
theorem marginalWeight_apply (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (p : ι) (a'' : A p) :
    marginalWeight σ p a'' = ∑ a : (∀ j, A j) with a p = a'', σ.weights a :=
  rfl

/-- Marginal weights are nonnegative. -/
theorem marginalWeight_nonneg (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (p : ι) (a'' : A p) :
    0 ≤ marginalWeight σ p a'' :=
  Finset.sum_nonneg fun a _ ↦ σ.weights_nonneg a

/-- Marginal weights sum to $1$ over $A_p$. -/
@[simp]
theorem sum_marginalWeight (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (p : ι) :
    ∑ a'' : A p, marginalWeight σ p a'' = 1 := by
  simp only [marginalWeight_apply]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j ↦ a p)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact σ.total_of_fintype

/-- Marginal weights are bounded above by $1$. -/
theorem marginalWeight_le_one (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (p : ι) (a'' : A p) :
    marginalWeight σ p a'' ≤ 1 := by
  calc
    marginalWeight σ p a'' ≤ ∑ x : A p, marginalWeight σ p x :=
      Finset.single_le_sum (fun x _ ↦ marginalWeight_nonneg σ p x) (Finset.mem_univ a'')
    _ = 1 := sum_marginalWeight σ p

/-- Marginal weight of an independent product `GameTheory.productStdSimplex μ` equals
`(μ p).weights a''`. -/
@[simp]
theorem marginalWeight_productStdSimplex (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (p : ι)
    (a'' : A p) :
    marginalWeight (GameTheory.productStdSimplex μ) p a'' = (μ p).weights a'' := by
  simp only [marginalWeight_apply, GameTheory.weights_productStdSimplex_apply]
  let f (j : ι) (x : A j) : ℝ :=
    if h : j = p then (if h ▸ x = a'' then (μ p).weights a'' else 0) else (μ j).weights x
  have heq :
      (∑ a : (∀ j, A j) with a p = a'', ∏ j, (μ j).weights (a j)) =
        ∑ a : (∀ j, A j), ∏ j, f j (a j) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun a : ∀ j, A j ↦ a p = a'') Finset.univ)]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hap : a p = a'' := (Finset.mem_filter.mp ha).2
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjp : j = p
      · subst hjp; simp [f, hap]
      · simp [f, hjp]
    · intro a _ ha
      have hne : a p ≠ a'' := fun heq ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [f, hne])
  rw [heq, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  have hp_sum : (∑ x : A p, f p x) = (μ p).weights a'' := by
    simp [f]
  have hother : (∏ j ∈ Finset.univ.erase p, ∑ x : A j, f j x) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hjp : j ≠ p := Finset.ne_of_mem_erase hj
    simp [f, hjp, (μ j).total_of_fintype]
  rw [hp_sum, hother, mul_one]

/-- Joint distribution $\sigma$ is an $\varepsilon$-Well-Supported Correlated Equilibrium
($\varepsilon$-WSCE) if for every player $p$ and pair $a''_p \neq a'_p$ in $A_p$, the conditional
expected deviation gain satisfies $\sum_{a_{-p}} \sigma(a_{-p} \mid a''_p) A^{\mathrm{WSCE}}_p \le
\varepsilon_p(a''_p)$ in cleared-denominator form (automatic when $\sigma_p(a''_p) = 0$). -/
def IsEpsWSCE (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ∀ p, A p → ℝ) : Prop :=
  ∀ p (a' a'' : A p), a'' ≠ a' →
    ∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a ≤
      marginalWeight σ p a'' * ε p a''

/-- Definitional equality for `IsEpsWSCE`. -/
theorem isEpsWSCE_def (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ∀ p, A p → ℝ) :
    IsEpsWSCE G σ ε =
      (∀ p (a' a'' : A p), a'' ≠ a' →
        ∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a ≤
          marginalWeight σ p a'' * ε p a'') :=
  rfl

/-- Logical characterization of `IsEpsWSCE`. -/
@[grind =]
theorem isEpsWSCE_iff (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ∀ p, A p → ℝ) :
    IsEpsWSCE G σ ε ↔
      ∀ p (a' a'' : A p), a'' ≠ a' →
        ∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a ≤
          marginalWeight σ p a'' * ε p a'' :=
  Iff.rfl

/-- Conditional-probability form of `IsEpsWSCE`: on every positive-marginal action
$a''_p$, `IsEpsWSCE` holds iff $\sum_{a_{-p}} (\sigma(a''_p, a_{-p}) / \sigma_p(a''_p))
A^{\mathrm{WSCE}}_p \le \varepsilon_p(a''_p)$. -/
theorem isEpsWSCE_iff_cond (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ∀ p, A p → ℝ) :
    IsEpsWSCE G σ ε ↔
      ∀ p (a' a'' : A p), a'' ≠ a' → 0 < marginalWeight σ p a'' →
        ∑ a : (∀ j, A j) with a p = a'',
          (σ.weights a / marginalWeight σ p a'') * wsceGain G p a' a'' a ≤ ε p a'' := by
  simp only [isEpsWSCE_iff]
  refine forall₃_congr fun p a' a'' ↦ forall_congr' fun _ ↦ ?_
  by_cases hpos : 0 < marginalWeight σ p a''
  · simp only [hpos, forall_true_left]
    have hsum :
        (∑ a : (∀ j, A j) with a p = a'',
          (σ.weights a / marginalWeight σ p a'') * wsceGain G p a' a'' a) =
          (∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a) /
            marginalWeight σ p a'' := by
      have hterm : ∀ a : (∀ j, A j),
          (σ.weights a / marginalWeight σ p a'') * wsceGain G p a' a'' a =
            (σ.weights a * wsceGain G p a' a'' a) * (marginalWeight σ p a'')⁻¹ :=
        fun a ↦ by ring
      simp_rw [hterm, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [hsum, div_le_iff₀ hpos, mul_comm (ε p a'')]
  · have hzero : marginalWeight σ p a'' = 0 :=
      le_antisymm (le_of_not_gt hpos) (marginalWeight_nonneg σ p a'')
    have hwt : ∀ a : (∀ j, A j), a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a p = a'') →
        σ.weights a = 0 := by
      intro a ha
      exact Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ σ.weights_nonneg x) |>.mp hzero a ha
    have hlhs : (∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [hwt a ha]
    rw [hlhs, hzero]
    simp

/-- Joint distribution $\sigma$ is an $\varepsilon$-Correlated Equilibrium ($\varepsilon$-CE) if
every player-$p$ pairwise deviation $(a''_p \to a'_p)$ satisfies
$\sum_a \sigma(a) A^{\mathrm{CE}}_p(a'_p, a''_p, a) \le \varepsilon_p(a''_p)$. -/
def IsEpsCE (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ∀ p, A p → ℝ) : Prop :=
  ∀ p (a' a'' : A p), a'' ≠ a' →
    ∑ a : (∀ j, A j), σ.weights a * ceGain G p a' a'' a ≤ ε p a''

/-- Definitional equality for `IsEpsCE`. -/
theorem isEpsCE_def (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ∀ p, A p → ℝ) :
    IsEpsCE G σ ε =
      (∀ p (a' a'' : A p), a'' ≠ a' →
        ∑ a : (∀ j, A j), σ.weights a * ceGain G p a' a'' a ≤ ε p a'') :=
  rfl

/-- Logical characterization of `IsEpsCE`. -/
@[grind =]
theorem isEpsCE_iff (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ∀ p, A p → ℝ) :
    IsEpsCE G σ ε ↔
      ∀ p (a' a'' : A p), a'' ≠ a' →
        ∑ a : (∀ j, A j), σ.weights a * ceGain G p a' a'' a ≤ ε p a'' :=
  Iff.rfl

/-- Filtered sum characterization of `IsEpsCE`: $\sum_a \sigma(a) A^{\mathrm{CE}}_p(a'_p, a''_p, a)$
equals $\sum_{a : a_p = a''_p} \sigma(a) A^{\mathrm{WSCE}}_p(a'_p, a''_p, a)$. -/
theorem sum_ceGain_eq_sum_filter_wsceGain (G : ι → (∀ j, A j) → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (p : ι) (a' a'' : A p) :
    (∑ a : (∀ j, A j), σ.weights a * ceGain G p a' a'' a) =
      ∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a := by
  rw [← Finset.sum_subset (Finset.filter_subset (fun a : ∀ j, A j ↦ a p = a'') Finset.univ)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [ceGain_eq_wsceGain_of_eq G p (Finset.mem_filter.mp ha).2]
  · intro a _ ha
    have hne : a p ≠ a'' := fun heq ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩)
    simp [ceGain_apply, hne]

/-- Cleared-denominator filter characterization of `IsEpsCE`. -/
theorem isEpsCE_iff_filter (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ∀ p, A p → ℝ) :
    IsEpsCE G σ ε ↔
      ∀ p (a' a'' : A p), a'' ≠ a' →
        ∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a ≤ ε p a'' := by
  simp only [isEpsCE_iff, sum_ceGain_eq_sum_filter_wsceGain]

/-- When $\varepsilon = 0$, $\varepsilon$-WSCE and $\varepsilon$-CE coincide. -/
theorem isEpsWSCE_zero_iff_isEpsCE (G : ι → (∀ j, A j) → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    IsEpsWSCE G σ (fun _ _ ↦ 0) ↔ IsEpsCE G σ (fun _ _ ↦ 0) := by
  simp only [isEpsWSCE_iff, isEpsCE_iff_filter, mul_zero]

/-- When $\varepsilon = 0$, `IsEpsCE` coincides with `GameTheory.IsCorrelatedEquilibrium`. -/
theorem isEpsCE_zero_iff_isCorrelatedEquilibrium (G : ι → (∀ j, A j) → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    IsEpsCE G σ (fun _ _ ↦ 0) ↔ GameTheory.IsCorrelatedEquilibrium G σ := by
  rw [isEpsCE_iff_filter, GameTheory.isCorrelatedEquilibrium_iff_pairwise]
  constructor
  · intro h p a'' a'
    by_cases heq : a'' = a'
    · subst heq
      have h0 :
          (∑ a : (∀ j, A j) with a p = a'',
            σ.weights a * (G p (Function.update a p a'') - G p a)) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hap : a p = a'' := (Finset.mem_filter.mp ha).2
        have hupd : Function.update a p a'' = a := by
          rw [← hap]; exact Function.update_eq_self p a
        simp [hupd]
      exact h0.le
    · have hsum :
          (∑ a : (∀ j, A j) with a p = a'',
            σ.weights a * (G p (Function.update a p a') - G p a)) =
            ∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hap : a p = a'' := (Finset.mem_filter.mp ha).2
        have hupd : Function.update a p a'' = a := by
          rw [← hap]; exact Function.update_eq_self p a
        simp [wsceGain_apply, hupd]
      rw [hsum]
      exact h p a' a'' heq
  · intro h p a' a'' _
    have hsum :
        (∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a) =
          ∑ a : (∀ j, A j) with a p = a'',
            σ.weights a * (G p (Function.update a p a') - G p a) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hap : a p = a'' := (Finset.mem_filter.mp ha).2
      have hupd : Function.update a p a'' = a := by
        rw [← hap]; exact Function.update_eq_self p a
      simp [wsceGain_apply, hupd]
    rw [hsum]
    exact h p a'' a'

/-- For nonnegative tolerances $\varepsilon_p(a''_p) \ge 0$, every $\varepsilon$-WSCE is an
$\varepsilon$-CE. -/
theorem IsEpsWSCE.isEpsCE {G : ι → (∀ j, A j) → ℝ} {σ : Convexity.StdSimplex ℝ (∀ j, A j)}
    {ε : ∀ p, A p → ℝ} (hε : ∀ p a'', 0 ≤ ε p a'') (h : IsEpsWSCE G σ ε) :
    IsEpsCE G σ ε := by
  rw [isEpsCE_iff_filter]
  intro p a' a'' hne
  exact (h p a' a'' hne).trans (mul_le_of_le_one_left (hε p a'') (marginalWeight_le_one σ p a''))

end MarginalAndCorrelated

/-- Joint distribution $\sigma$ is an $\varepsilon$-Coarse Correlated Equilibrium
($\varepsilon$-CCE) if every player-$p$ unconditional deviation to $a'_p \in A_p$ satisfies
$\sum_a \sigma(a) A^{\mathrm{CCE}}_p(a'_p, a) \le \varepsilon_p$. -/
def IsEpsCCE (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ι → ℝ) : Prop :=
  ∀ p (a' : A p), ∑ a : (∀ j, A j), σ.weights a * cceGain G p a' a ≤ ε p

/-- Definitional equality for `IsEpsCCE`. -/
theorem isEpsCCE_def (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ι → ℝ) :
    IsEpsCCE G σ ε =
      (∀ p (a' : A p), ∑ a : (∀ j, A j), σ.weights a * cceGain G p a' a ≤ ε p) :=
  rfl

/-- Logical characterization of `IsEpsCCE`. -/
@[grind =]
theorem isEpsCCE_iff (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (ε : ι → ℝ) :
    IsEpsCCE G σ ε ↔
      ∀ p (a' : A p), ∑ a : (∀ j, A j), σ.weights a * cceGain G p a' a ≤ ε p :=
  Iff.rfl

/-- Every $0$-CE is a $0$-CCE. -/
theorem IsEpsCE.isEpsCCE_zero [∀ i, DecidableEq (A i)] {G : ι → (∀ j, A j) → ℝ}
    {σ : Convexity.StdSimplex ℝ (∀ j, A j)} (h : IsEpsCE G σ (fun _ _ ↦ 0)) :
    IsEpsCCE G σ (fun _ ↦ 0) := by
  intro p a'
  have hsum :
      (∑ a : (∀ j, A j), σ.weights a * cceGain G p a' a) =
        ∑ a'' : A p, ∑ a : (∀ j, A j), σ.weights a * ceGain G p a' a'' a := by
    have hinner : ∀ a : ∀ j, A j,
        σ.weights a * cceGain G p a' a =
          ∑ a'' : A p, σ.weights a * ceGain G p a' a'' a := fun a ↦ by
      rw [← sum_ceGain_eq_cceGain G p a' a, Finset.mul_sum]
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hsum]
  refine Finset.sum_nonpos fun a'' _ ↦ ?_
  by_cases heq : a'' = a'
  · subst heq; simp
  · exact h p a' a'' heq

/-- For $N$-player games where every player has exactly two strategies, $\varepsilon$-CCE and
$\varepsilon$-CE coincide for every approximation vector $\varepsilon : \iota \to \mathbb{R}$. -/
theorem isEpsCCE_iff_isEpsCE_of_card_eq_two [∀ i, DecidableEq (A i)]
    (G : ι → (∀ j, A j) → ℝ) (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (ε : ι → ℝ)
    (hcard : ∀ p, Fintype.card (A p) = 2) :
    IsEpsCCE G σ ε ↔ IsEpsCE G σ (fun p _ ↦ ε p) := by
  have hgain (p : ι) (a' a'' : A p) (hne : a'' ≠ a') :
      (∑ a : (∀ j, A j), σ.weights a * cceGain G p a' a) =
        ∑ a : (∀ j, A j), σ.weights a * ceGain G p a' a'' a := by
    have huniv : (Finset.univ : Finset (A p)) = {a', a''} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_univ, hcard p, Finset.card_pair hne.symm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← sum_ceGain_eq_cceGain G p a' a, huniv, Finset.sum_pair hne.symm, ceGain_self, zero_add]
  constructor
  · intro h p a' a'' hne
    rw [← hgain p a' a'' hne]
    exact h p a'
  · intro h p a'
    have h2 : 1 < (Finset.univ : Finset (A p)).card := by rw [Finset.card_univ, hcard p]; omega
    obtain ⟨a₁, _, a₂, _, h12⟩ := Finset.one_lt_card.mp h2
    have hex : ∃ a'' : A p, a'' ≠ a' := by
      by_cases h1 : a₁ = a'
      · exact ⟨a₂, fun heq ↦ h12 (h1.trans heq.symm)⟩
      · exact ⟨a₁, h1⟩
    obtain ⟨a'', hne⟩ := hex
    rw [hgain p a' a'' hne]
    exact h p a' a'' hne

section Nash

variable [∀ i, DecidableEq (A i)]

/-- Marginal strategy profile $\mu : \forall i, \Delta(A_i)$ is an $\varepsilon$-Nash equilibrium
($\varepsilon$-NE) if its independent product distribution is an $\varepsilon$-CE. -/
def IsEpsNE (G : ι → (∀ j, A j) → ℝ) (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (ε : ∀ p, A p → ℝ) : Prop :=
  ∀ p (a' a'' : A p), a'' ≠ a' →
    ∑ a : (∀ j, A j), (GameTheory.productStdSimplex μ).weights a * ceGain G p a' a'' a ≤
      ε p a''

/-- Definitional equality for `IsEpsNE`. -/
theorem isEpsNE_def (G : ι → (∀ j, A j) → ℝ) (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (ε : ∀ p, A p → ℝ) :
    IsEpsNE G μ ε = IsEpsCE G (GameTheory.productStdSimplex μ) ε :=
  rfl

/-- Equivalence between `IsEpsNE` and `IsEpsCE` of `productStdSimplex μ`. -/
@[simp, grind =]
theorem isEpsNE_iff_isEpsCE (G : ι → (∀ j, A j) → ℝ) (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (ε : ∀ p, A p → ℝ) :
    IsEpsNE G μ ε ↔ IsEpsCE G (GameTheory.productStdSimplex μ) ε :=
  Iff.rfl

/-- Auxiliary identity reducing `ceGain` expectation under `productStdSimplex μ` to marginal
weight times unilateral mixed payoff difference. -/
private theorem sum_productStdSimplex_ceGain_eq (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (p : ι) (a' a'' : A p) :
    (∑ a : (∀ j, A j), (GameTheory.productStdSimplex μ).weights a * ceGain G p a' a'' a) =
      (μ p).weights a'' *
        (GameTheory.mixedPayoff G p (Function.update μ p (.single a')) -
          GameTheory.mixedPayoff G p (Function.update μ p (.single a''))) := by
  rw [sum_ceGain_eq_sum_filter_wsceGain]
  have hsingle (c : A p) :
      (∑ a : (∀ j, A j) with a p = a'',
        (GameTheory.productStdSimplex μ).weights a * G p (Function.update a p c)) =
        (μ p).weights a'' * GameTheory.mixedPayoff G p (Function.update μ p (.single c)) := by
    rw [GameTheory.mixedPayoff_apply]
    have hfilt :
        (∑ a' : (∀ j, A j),
          (∏ j, (Function.update μ p (.single c) j).weights (a' j)) * G p a') =
          ∑ a' : (∀ j, A j) with a' p = c,
            (∏ j, (Function.update μ p (.single c) j).weights (a' j)) * G p a' := by
      refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun x _ hx ↦ ?_).symm
      have hne : x p ≠ c := fun hc ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩)
      have hp0 : ∏ j, (Function.update μ p (.single c) j).weights (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p)
          (by simp [Finsupp.single_eq_of_ne' (Ne.symm hne)])
      rw [hp0, zero_mul]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_nbij (fun a ↦ Function.update a p c) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self p c a⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      have h1 : a₁ p = a'' := (Finset.mem_filter.mp ha₁).2
      have h2 : a₂ p = a'' := (Finset.mem_filter.mp ha₂).2
      calc
        a₁ = Function.update (Function.update a₁ p c) p a'' := by simp [h1]
        _ = Function.update (Function.update a₂ p c) p a'' := by rw [heq]
        _ = a₂ := by simp [h2]
    · intro x hx
      have hc : x p = c := (Finset.mem_filter.mp hx).2
      exact ⟨Function.update x p a'',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self p a'' x⟩, by simp [hc]⟩
    · intro a ha
      have hb : a p = a'' := (Finset.mem_filter.mp ha).2
      rw [GameTheory.weights_productStdSimplex_apply, ← mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ (Function.update μ p (.single c) j).weights (Function.update a p c j))
          (Finset.mem_univ p)]
      simp only [hb, Function.update_self, Convexity.StdSimplex.weights_single,
        Finsupp.single_eq_same, one_mul]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  have hsub :
      (∑ a : (∀ j, A j) with a p = a'',
        (GameTheory.productStdSimplex μ).weights a * wsceGain G p a' a'' a) =
        (∑ a : (∀ j, A j) with a p = a'',
          (GameTheory.productStdSimplex μ).weights a * G p (Function.update a p a')) -
        (∑ a : (∀ j, A j) with a p = a'',
          (GameTheory.productStdSimplex μ).weights a * G p (Function.update a p a'')) := by
    simp only [wsceGain_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hsub, hsingle a', hsingle a'', mul_sub]

/-- When $\varepsilon = 0$, `IsEpsNE` coincides with `GameTheory.IsMixedNashEquilibrium`. -/
theorem isEpsNE_zero_iff_isMixedNashEquilibrium (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    IsEpsNE G μ (fun _ _ ↦ 0) ↔ GameTheory.IsMixedNashEquilibrium G μ := by
  rw [isEpsNE_iff_isEpsCE, isEpsCE_iff, GameTheory.isMixedNashEquilibrium_iff_support]
  constructor
  · intro h p a'' a' hpos
    by_cases heq : a'' = a'
    · subst heq; exact le_rfl
    · have hineq := h p a' a'' heq
      rw [sum_productStdSimplex_ceGain_eq] at hineq
      have hdiff :
          GameTheory.mixedPayoff G p (Function.update μ p (.single a')) -
            GameTheory.mixedPayoff G p (Function.update μ p (.single a'')) ≤ 0 :=
        nonpos_of_mul_nonpos_right hineq hpos
      exact sub_nonpos.mp hdiff
  · intro h p a' a'' _
    rw [sum_productStdSimplex_ceGain_eq]
    by_cases h0 : (μ p).weights a'' = 0
    · simp [h0]
    · have hpos : 0 < (μ p).weights a'' :=
        lt_of_le_of_ne ((μ p).weights_nonneg a'') (Ne.symm h0)
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr (h p a'' a' hpos))

end Nash

section WSNE

/-- Marginal strategy profile $\mu : \forall i, \Delta(A_i)$ is an $\varepsilon$-Well-Supported
Nash Equilibrium ($\varepsilon$-WSNE) if for every player $p$, every strategy $a''_p$ in the
support of $\mu_p$ ($0 < \mu_p(a''_p)$), and every alternative $a'_p \neq a''_p$, the unilateral
expected deviation gain is at most $\varepsilon_p(a''_p)$. -/
def IsEpsWSNE (G : ι → (∀ j, A j) → ℝ) (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (ε : ∀ p, A p → ℝ) : Prop :=
  ∀ p (a' a'' : A p), a'' ≠ a' → 0 < (μ p).weights a'' →
    GameTheory.mixedPayoff G p (Function.update μ p (.single a')) -
      GameTheory.mixedPayoff G p (Function.update μ p (.single a'')) ≤ ε p a''

/-- Definitional equality for `IsEpsWSNE`. -/
theorem isEpsWSNE_def (G : ι → (∀ j, A j) → ℝ) (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (ε : ∀ p, A p → ℝ) :
    IsEpsWSNE G μ ε =
      (∀ p (a' a'' : A p), a'' ≠ a' → 0 < (μ p).weights a'' →
        GameTheory.mixedPayoff G p (Function.update μ p (.single a')) -
          GameTheory.mixedPayoff G p (Function.update μ p (.single a'')) ≤ ε p a'') :=
  rfl

/-- Logical characterization of `IsEpsWSNE`. -/
@[grind =]
theorem isEpsWSNE_iff (G : ι → (∀ j, A j) → ℝ) (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (ε : ∀ p, A p → ℝ) :
    IsEpsWSNE G μ ε ↔
      ∀ p (a' a'' : A p), a'' ≠ a' → 0 < (μ p).weights a'' →
        GameTheory.mixedPayoff G p (Function.update μ p (.single a')) -
          GameTheory.mixedPayoff G p (Function.update μ p (.single a'')) ≤ ε p a'' :=
  Iff.rfl

/-- Equivalence between `IsEpsWSNE` and `IsEpsWSCE` of the independent product distribution
`GameTheory.productStdSimplex μ`. -/
@[simp, grind =]
theorem isEpsWSNE_iff_isEpsWSCE [∀ i, DecidableEq (A i)] (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (ε : ∀ p, A p → ℝ) :
    IsEpsWSNE G μ ε ↔ IsEpsWSCE G (GameTheory.productStdSimplex μ) ε := by
  rw [isEpsWSNE_iff, isEpsWSCE_iff]
  refine forall₃_congr fun p a' a'' ↦ forall_congr' fun _ ↦ ?_
  rw [marginalWeight_productStdSimplex]
  have hsum :
      (∑ a : (∀ j, A j) with a p = a'',
        (GameTheory.productStdSimplex μ).weights a * wsceGain G p a' a'' a) =
        (μ p).weights a'' *
          (GameTheory.mixedPayoff G p (Function.update μ p (.single a')) -
            GameTheory.mixedPayoff G p (Function.update μ p (.single a''))) := by
    rw [← sum_ceGain_eq_sum_filter_wsceGain, sum_productStdSimplex_ceGain_eq]
  rw [hsum]
  by_cases hpos : 0 < (μ p).weights a''
  · simp [hpos, mul_le_mul_iff_right₀ hpos]
  · have hzero : (μ p).weights a'' = 0 :=
      le_antisymm (le_of_not_gt hpos) ((μ p).weights_nonneg a'')
    simp [hzero]

/-- When $\varepsilon = 0$, `IsEpsWSNE` coincides with `IsEpsNE`. -/
theorem isEpsWSNE_zero_iff_isEpsNE [∀ i, DecidableEq (A i)] (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    IsEpsWSNE G μ (fun _ _ ↦ 0) ↔ IsEpsNE G μ (fun _ _ ↦ 0) := by
  rw [isEpsWSNE_iff_isEpsWSCE, isEpsNE_iff_isEpsCE, isEpsWSCE_zero_iff_isEpsCE]

end WSNE

end Equilibria

end Papers.arxiv_2304_09978

end
