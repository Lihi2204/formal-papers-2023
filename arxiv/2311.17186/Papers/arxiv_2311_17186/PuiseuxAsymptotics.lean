module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2311_17186.PuiseuxExpansion

import Mathlib.Analysis.Calculus.Taylor

/-!
# Order of Asynchrony, Puiseux Branch Ansatz, and Component-Order Invariants

Formalizes fully synchrony-breaking steady-state branches, their order of asynchrony $\bar{p}$,
the formal Puiseux-type branch ansatz (`Hypernetwork.HasPuiseuxAnsatz`), and component-order
invariants $\hat{p}$ (`Hypernetwork.paperHatOrder`) and $\tilde{p}$
(`Hypernetwork.genericComponentOrder`) from Section 4 of Sören von der Gracht, Eddie Nijholt, and
Bob Rink, *Higher order interactions lead to "reluctant" synchrony breaking* (`arXiv:2311.17186v3`).

## Main declarations

- **Synchrony-breaking branches and order of asynchrony**: `Hypernetwork.IsSteadyStateBranch`,
  `Hypernetwork.IsFullySyncBreaking`, `Hypernetwork.pairOrder`, `Hypernetwork.asynchronyOrder`,
  `Hypernetwork.hasAsymptoticPower_vandermondeProd`, `Hypernetwork.pairOrder_le_asynchronyOrder`,
  `Hypernetwork.pairOrder_lt_asynchronyOrder`, `Hypernetwork.asynchronyOrder_pos`.
- **Puiseux branch ansatz and component orders**: `Hypernetwork.HasPuiseuxAnsatz`,
  `Hypernetwork.HasPuiseuxAnsatz.of_contDiffAt_infty`,
  `Hypernetwork.HasPuiseuxAnsatz.of_contDiffAt`,
  `Hypernetwork.HasPuiseuxAnsatz.tendsto_zero`, `Hypernetwork.compOrder`,
  `Hypernetwork.minCompOrder`, `Hypernetwork.sumOrder`, `Hypernetwork.paperHatOrder`,
  `Hypernetwork.genericComponentOrder`, `Hypernetwork.paperHatOrder_lt_asynchronyOrder`,
  `Hypernetwork.two_mul_minCompOrder_lt_asynchronyOrder`,
  `Hypernetwork.genericComponentOrder_lt_asynchronyOrder`,
  `Hypernetwork.genericComponentOrder_eq_paperHatOrder_of_one_le`,
  `Hypernetwork.genericComponentOrder_eq_paperHatOrder_of_hasAsymptoticPower_sum`.

## Source correspondence

Corresponds to Section 4 (lines 456–498) of `main.tex`:
- `\label{def:orderandorderofasyn}` and `\label{differ4nces}`:
  `Hypernetwork.IsSteadyStateBranch`, `Hypernetwork.IsFullySyncBreaking`, `Hypernetwork.pairOrder`,
  `Hypernetwork.asynchronyOrder`, `Hypernetwork.hasAsymptoticPower_vandermondeProd`.
- `\label{eq:formalpowerseries}`, and `\label{phatpbar}`:
  `Hypernetwork.HasPuiseuxAnsatz`, `Hypernetwork.pairOrder_mem_grid_and_gridCoeff_ne`,
  `Hypernetwork.min_compOrder_le_pairOrder`, `Hypernetwork.compOrder`, `Hypernetwork.minCompOrder`,
  `Hypernetwork.paperHatOrder`, `Hypernetwork.genericComponentOrder`,
  `Hypernetwork.paperHatOrder_lt_asynchronyOrder`,
  `Hypernetwork.genericComponentOrder_lt_asynchronyOrder`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Asymptotics
open scoped Topology BigOperators ContDiff

namespace Papers.arxiv_2311_17186.Hypernetwork

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_pos_nhdsGT_zero : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), 0 < lam :=
  eventually_mem_nhdsWithin

private lemma eventually_rpow_ne_zero (p : ℝ) : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), lam ^ p ≠ 0 :=
  eventually_pos_nhdsGT_zero.mono fun _ hlam ↦ (Real.rpow_pos_of_pos hlam p).ne'

private lemma isLittleO_rpow_of_lt {p q : ℝ} (hpq : p < q) :
    (fun lam : ℝ ↦ lam ^ q) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  isLittleO_of_tendsto' ((eventually_rpow_ne_zero p).mono fun _ hne h0 ↦ absurd h0 hne)
    ((tendsto_rpow_nhdsGT_zero (sub_pos.mpr hpq)).congr' <|
      eventually_pos_nhdsGT_zero.mono fun _ hlam ↦ Real.rpow_sub hlam q p)

private lemma isBigO_rpow_of_le {p q : ℝ} (hpq : p ≤ q) :
    (fun lam : ℝ ↦ lam ^ q) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  hpq.eq_or_lt.elim (fun h ↦ h ▸ isBigO_refl _ _) fun hlt ↦ (isLittleO_rpow_of_lt hlt).isBigO

/-! ### Synchrony-Breaking Steady-State Branches and Order of Asynchrony -/

section AsynchronyOrderDefs

/-- Local steady-state branch condition $f(x(\lambda), \lambda) = 0$ as $\lambda \to 0^+$. -/
def IsSteadyStateBranch {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ᶠ lam in 𝓝[>] (0 : ℝ), f (x lam) lam = 0
lemma isSteadyStateBranch_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ)) :
    IsSteadyStateBranch f x = (∀ᶠ lam in 𝓝[>] (0 : ℝ), f (x lam) lam = 0) := rfl
@[simp, grind =] lemma isSteadyStateBranch_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} :
    IsSteadyStateBranch f x ↔ ∀ᶠ lam in 𝓝[>] (0 : ℝ), f (x lam) lam = 0 := Iff.rfl

/-- Full synchrony-breaking: for all $j < i$, $x_i(\lambda) - x_j(\lambda) \sim \lambda^{p_{i,j}}$
with $p_{i,j} > 0$. -/
def IsFullySyncBreaking {n : ℕ} (x : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ i j : Fin n, j < i → ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p
lemma isFullySyncBreaking_def {n : ℕ} (x : ℝ → (Fin n → ℝ)) :
    IsFullySyncBreaking x = (∀ i j : Fin n, j < i →
      ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p) := rfl
@[simp, grind =] lemma isFullySyncBreaking_iff {n : ℕ} {x : ℝ → (Fin n → ℝ)} :
    IsFullySyncBreaking x ↔ ∀ i j : Fin n, j < i →
      ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p := Iff.rfl

/-- Pairwise leading exponent $p_{i,j} > 0$ of $x_i(\lambda) - x_j(\lambda)$ ($0$ if none). -/
noncomputable def pairOrder {n : ℕ} (x : ℝ → (Fin n → ℝ)) (i j : Fin n) : ℝ := by
  classical
  exact if h : ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p then
    Classical.choose h else 0
lemma pairOrder_def {n : ℕ} (x : ℝ → (Fin n → ℝ)) (i j : Fin n)
    [Decidable (∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p)] :
    pairOrder x i j = if h : ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p then
      Classical.choose h else 0 := by rw [pairOrder]; congr
@[simp] lemma pairOrder_self {n : ℕ} (x : ℝ → (Fin n → ℝ)) (i : Fin n) : pairOrder x i i = 0 := by
  classical
  have hnot : ¬ ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i - x lam i) p := by
    rintro ⟨p, _, hp⟩
    have hO : (fun lam : ℝ ↦ x lam i - x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (p + 1)) := by
      simpa only [sub_self] using isBigO_zero (fun lam : ℝ ↦ lam ^ (p + 1)) (𝓝[>] (0 : ℝ))
    exact not_hasAsymptoticPower_of_isBigO_gt hO (lt_add_one p) hp
  rw [pairOrder_def, dite_eq_right hnot]

/-- Order of asynchrony $\bar{p} = \sum_i \sum_{j < i} p_{i,j}$ of a branch. -/
noncomputable def asynchronyOrder {n : ℕ} (x : ℝ → (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Iio i, pairOrder x i j
lemma asynchronyOrder_def {n : ℕ} (x : ℝ → (Fin n → ℝ)) :
    asynchronyOrder x = ∑ i : Fin n, ∑ j ∈ Finset.Iio i, pairOrder x i j := rfl

end AsynchronyOrderDefs

section AsynchronyOrderLemmas

variable {n : ℕ} {x : ℝ → (Fin n → ℝ)}

/-- If $x_i(\lambda) - x_j(\lambda) \sim \lambda^p$ with $p > 0$, then `pairOrder x i j = p`. -/
theorem pairOrder_eq_of_hasAsymptoticPower {i j : Fin n} {p : ℝ} (hp : 0 < p)
    (h : HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p) : pairOrder x i j = p := by
  classical
  have hex : ∃ q > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i - x lam j) q := ⟨p, hp, h⟩
  rw [pairOrder_def, dite_eq_left hex]; exact (Classical.choose_spec hex).2.exp_unique h

/-- For a fully synchrony-breaking branch, `pairOrder x i j > 0` whenever $j < i$. -/
theorem pairOrder_pos (hx : IsFullySyncBreaking x) {i j : Fin n} (hji : j < i) :
    0 < pairOrder x i j := by
  classical rw [pairOrder_def, dite_eq_left (hx i j hji)]
  exact (Classical.choose_spec (hx i j hji)).1

/-- For `IsFullySyncBreaking x` and $j < i$, $x_i - x_j$ has asymptotic power `pairOrder x i j`. -/
theorem hasAsymptoticPower_sub_pairOrder (hx : IsFullySyncBreaking x) {i j : Fin n} (hji : j < i) :
    HasAsymptoticPower (fun lam ↦ x lam i - x lam j) (pairOrder x i j) := by
  classical rw [pairOrder_def, dite_eq_left (hx i j hji)]
  exact (Classical.choose_spec (hx i j hji)).2

/-- Symmetry of `pairOrder`: swapping indices negates the difference and preserves its exponent. -/
theorem pairOrder_symm (x : ℝ → (Fin n → ℝ)) (i j : Fin n) :
    pairOrder x j i = pairOrder x i j := by
  classical
  have hequiv : ∀ p : ℝ, HasAsymptoticPower (fun lam ↦ x lam j - x lam i) p ↔
      HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p := fun _ ↦
    ⟨fun h ↦ by simpa only [neg_sub] using h.neg, fun h ↦ by simpa only [neg_sub] using h.neg⟩
  by_cases hex : ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i - x lam j) p
  · obtain ⟨p, hp, hpow⟩ := hex
    rw [pairOrder_eq_of_hasAsymptoticPower hp hpow,
      pairOrder_eq_of_hasAsymptoticPower hp ((hequiv p).mpr hpow)]
  · have hex' : ¬ ∃ p > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam j - x lam i) p :=
      fun ⟨p, hp, hpow⟩ ↦ hex ⟨p, hp, (hequiv p).mp hpow⟩
    rw [pairOrder_def, dite_eq_right hex', pairOrder_def, dite_eq_right hex]

private lemma asynchronyOrder_eq_sum_sigma (x : ℝ → (Fin n → ℝ)) :
    asynchronyOrder x =
      ∑ p ∈ Finset.univ.sigma (fun a : Fin n ↦ Finset.Iio a), pairOrder x p.1 p.2 :=
  Finset.sum_sigma' Finset.univ (fun a ↦ Finset.Iio a) (fun a b ↦ pairOrder x a b)

private lemma sum_subset_le_asynchronyOrder (hx : IsFullySyncBreaking x)
    {t : Finset (Σ _ : Fin n, Fin n)} (ht : ∀ q ∈ t, q.2 < q.1) :
    ∑ q ∈ t, pairOrder x q.1 q.2 ≤ asynchronyOrder x := by
  rw [asynchronyOrder_eq_sum_sigma]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ Finset.mem_sigma.mpr
    ⟨Finset.mem_univ _, Finset.mem_Iio.mpr (ht q hq)⟩) fun q hqs _ ↦ ?_
  exact (pairOrder_pos hx (Finset.mem_Iio.mp (Finset.mem_sigma.mp hqs).2)).le

/-- Vandermonde product $\prod_i \prod_{j < i} (x_i - x_j)$ has power `asynchronyOrder x`. -/
theorem hasAsymptoticPower_vandermondeProd (hx : IsFullySyncBreaking x) :
    HasAsymptoticPower (fun lam ↦ ∏ i : Fin n, ∏ j ∈ Finset.Iio i, (x lam i - x lam j))
      (asynchronyOrder x) :=
  asynchronyOrder_def x ▸ HasAsymptoticPower.finset_prod Finset.univ fun i _ ↦
    HasAsymptoticPower.finset_prod (Finset.Iio i) fun _ hj ↦
      hasAsymptoticPower_sub_pairOrder hx (Finset.mem_Iio.mp hj)

/-- Along a fully synchrony-breaking branch, `pairOrder x i j ≤ asynchronyOrder x` for $j < i$. -/
theorem pairOrder_le_asynchronyOrder (hx : IsFullySyncBreaking x) {i j : Fin n} (hji : j < i) :
    pairOrder x i j ≤ asynchronyOrder x := by
  simpa using sum_subset_le_asynchronyOrder hx (t := {⟨i, j⟩})
    fun q hq ↦ Finset.mem_singleton.mp hq ▸ hji

/-- For $n \ge 2$, a fully synchrony-breaking branch has strictly positive order of asynchrony. -/
theorem asynchronyOrder_pos (hn : 2 ≤ n) (hx : IsFullySyncBreaking x) : 0 < asynchronyOrder x := by
  have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  exact (pairOrder_pos hx h01).trans_le (pairOrder_le_asynchronyOrder hx h01)

/-- For $n \ge 3$ and $j < i$, `pairOrder x i j < asynchronyOrder x`. -/
theorem pairOrder_lt_asynchronyOrder (hn : 3 ≤ n) (hx : IsFullySyncBreaking x)
    {i j : Fin n} (hji : j < i) : pairOrder x i j < asynchronyOrder x := by
  classical
  have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card :=
    calc ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      _ < (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hex : ∃ p' : Σ a : Fin n, Fin n, p'.2 < p'.1 ∧ p' ≠ ⟨i, j⟩ := by
    rcases lt_or_gt_of_ne hk.1 with hki | hik
    · exact ⟨⟨i, k⟩, hki, fun h ↦ hk.2 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩
    · exact ⟨⟨k, i⟩, hik, fun h ↦ hk.1 (Sigma.mk.inj_iff.mp h).1⟩
  obtain ⟨p', hp'lt, hp'ne⟩ := hex
  have hle := sum_subset_le_asynchronyOrder hx (t := {⟨i, j⟩, p'}) fun q hq ↦
    (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ hji) fun h ↦ Finset.mem_singleton.mp h ▸ hp'lt
  rw [Finset.sum_pair hp'ne.symm] at hle
  linarith [pairOrder_pos hx hp'lt]

end AsynchronyOrderLemmas

/-! ### Branch Ansatz, Intrinsic Component Orders, $\hat{p}$, and Repaired $\tilde{p}$ -/

section BranchAnsatzDefs

/-- Formal Puiseux-type branch ansatz over some finite grid $\Upsilon \subseteq (0, \bar{p}]$. -/
def HasPuiseuxAnsatz {n : ℕ} (x : ℝ → (Fin n → ℝ)) : Prop :=
  ∃ Υ : Finset ℝ, IsExponentGrid Υ (asynchronyOrder x) ∧
    ∀ i : Fin n, HasGridExpansion Υ (asynchronyOrder x) (fun lam ↦ x lam i)
lemma hasPuiseuxAnsatz_def {n : ℕ} (x : ℝ → (Fin n → ℝ)) :
    HasPuiseuxAnsatz x = (∃ Υ : Finset ℝ, IsExponentGrid Υ (asynchronyOrder x) ∧
      ∀ i : Fin n, HasGridExpansion Υ (asynchronyOrder x) (fun lam ↦ x lam i)) := rfl
@[simp, grind =] lemma hasPuiseuxAnsatz_iff {n : ℕ} {x : ℝ → (Fin n → ℝ)} :
    HasPuiseuxAnsatz x ↔ ∃ Υ : Finset ℝ, IsExponentGrid Υ (asynchronyOrder x) ∧
      ∀ i : Fin n, HasGridExpansion Υ (asynchronyOrder x) (fun lam ↦ x lam i) := Iff.rfl

/-- Intrinsic leading exponent $s_i \in (0, \infty]$ of $x_i(\lambda)$ ($\top$ if none). -/
noncomputable def compOrder {n : ℕ} (x : ℝ → (Fin n → ℝ)) (i : Fin n) : WithTop ℝ := by
  classical
  exact if h : ∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i) s then
    ((Classical.choose h : ℝ) : WithTop ℝ) else ⊤
lemma compOrder_def {n : ℕ} (x : ℝ → (Fin n → ℝ)) (i : Fin n)
    [Decidable (∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i) s)] :
    compOrder x i = if h : ∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i) s then
      ((Classical.choose h : ℝ) : WithTop ℝ) else ⊤ := by rw [compOrder]; congr

/-- Minimum finite component order $\min_i s_i \in \mathbb{R}$ ($0$ when all orders are $\top$). -/
noncomputable def minCompOrder {n : ℕ} (x : ℝ → (Fin n → ℝ)) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    match ((Finset.univ : Finset (Fin n)).image (compOrder x)).min' (h.image _) with
    | (s : ℝ) => s | ⊤ => 0 else 0
lemma minCompOrder_def {n : ℕ} (x : ℝ → (Fin n → ℝ)) :
    minCompOrder x = if h : (Finset.univ : Finset (Fin n)).Nonempty then
      match ((Finset.univ : Finset (Fin n)).image (compOrder x)).min' (h.image _) with
      | (s : ℝ) => s | ⊤ => 0 else 0 := rfl

/-- Intrinsic leading exponent of the component sum $\sum_i x_i(\lambda)$ ($\top$ if none). -/
noncomputable def sumOrder {n : ℕ} (x : ℝ → (Fin n → ℝ)) : WithTop ℝ := by
  classical
  exact if h : ∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) s then
    ((Classical.choose h : ℝ) : WithTop ℝ) else ⊤
lemma sumOrder_def {n : ℕ} (x : ℝ → (Fin n → ℝ))
    [Decidable (∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) s)] :
    sumOrder x = if h : ∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) s then
      ((Classical.choose h : ℝ) : WithTop ℝ) else ⊤ := by rw [sumOrder]; congr

/-- Exponent $\hat{p} = \min(\min_i s_i, 1)$ from the core branch analysis. -/
noncomputable def paperHatOrder {n : ℕ} (x : ℝ → (Fin n → ℝ)) : ℝ := min (minCompOrder x) 1
lemma paperHatOrder_def {n : ℕ} (x : ℝ → (Fin n → ℝ)) :
    paperHatOrder x = min (minCompOrder x) 1 := rfl

/-- Generic auxiliary-node exponent $\tilde{p} = \min(s_{\Sigma}, \min(2 \min_i s_i, 1))$. -/
noncomputable def genericComponentOrder {n : ℕ} (x : ℝ → (Fin n → ℝ)) : ℝ := by
  classical
  exact if h : ∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) s then
    min (Classical.choose h) (min (2 * minCompOrder x) 1) else min (2 * minCompOrder x) 1
lemma genericComponentOrder_def {n : ℕ} (x : ℝ → (Fin n → ℝ))
    [Decidable (∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) s)] :
    genericComponentOrder x =
      if h : ∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) s then
        min (Classical.choose h) (min (2 * minCompOrder x) 1) else min (2 * minCompOrder x) 1 := by
  rw [genericComponentOrder]; congr

end BranchAnsatzDefs

section BranchAnsatzTheorems

variable {n : ℕ} {x : ℝ → (Fin n → ℝ)}

/-- Upgrading `HasPuiseuxAnsatz` to a closed grid $\Upsilon \subseteq (0, \bar{p}]$ ($n \ge 2$). -/
theorem HasPuiseuxAnsatz.exists_closedExponentGrid (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) :
    ∃ Υ : Finset ℝ, IsClosedExponentGrid Υ (asynchronyOrder x) ∧
      ∀ i : Fin n, HasGridExpansion Υ (asynchronyOrder x) (fun lam ↦ x lam i) := by
  obtain ⟨Υ₀, hΥ₀, hw₀⟩ := hA
  obtain ⟨Υ, hsub, hclosed⟩ := exists_closedExponentGrid_superset hΥ₀ (asynchronyOrder_pos hn hx)
  exact ⟨Υ, hclosed, fun i ↦ (hw₀ i).mono_grid hsub hclosed.1⟩

/-- For $j < i$, `pairOrder x i j ∈ Υ` and $x_i, x_j$ have distinct coefficients there. -/
theorem pairOrder_mem_grid_and_gridCoeff_ne (hx : IsFullySyncBreaking x) {Υ : Finset ℝ}
    (hw : ∀ i : Fin n, HasGridExpansion Υ (asynchronyOrder x) (fun lam ↦ x lam i))
    {i j : Fin n} (hji : j < i) :
    pairOrder x i j ∈ Υ ∧
      gridCoeff Υ (asynchronyOrder x) (fun lam ↦ x lam i) (pairOrder x i j) ≠
        gridCoeff Υ (asynchronyOrder x) (fun lam ↦ x lam j) (pairOrder x i j) := by
  let pBar : ℝ := asynchronyOrder x; let d : ℝ → ℝ := fun lam ↦ x lam i - x lam j
  have hd : HasGridExpansion Υ pBar d := (hw i).sub (hw j)
  have hpow_d : HasAsymptoticPower d (pairOrder x i j) := hasAsymptoticPower_sub_pairOrder hx hji
  by_cases hsupp : (gridSupport Υ pBar d).Nonempty
  · let p₀ : ℝ := (gridSupport Υ pBar d).min' hsupp
    have hp_eq := hpow_d.exp_unique (hd.hasAsymptoticPower_of_nonempty_supp hsupp)
    rcases mem_gridSupport_iff.mp (Finset.min'_mem _ hsupp) with ⟨hp₀Υ, hp₀ne⟩
    rw [hp_eq]; refine ⟨hp₀Υ, fun heq ↦ hp₀ne ?_⟩
    dsimp only [d]; rw [gridCoeff_sub (hw i) (hw j) p₀, heq, sub_self]
  · obtain ⟨ε, hε, hO⟩ := hd.isBigO_of_gridSupport_eq_empty
      (Finset.not_nonempty_iff_eq_empty.mp hsupp)
    exact False.elim <| not_hasAsymptoticPower_of_isBigO_gt hO
      (by linarith [pairOrder_le_asynchronyOrder hx hji]) hpow_d

/-- Over a closed grid supporting a fully synchrony-breaking branch ($n \ge 2$),
$\bar{p} \in \Upsilon$. -/
theorem asynchronyOrder_mem_of_isClosedExponentGrid (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    {Υ : Finset ℝ} (hΥ : IsClosedExponentGrid Υ (asynchronyOrder x))
    (hw : ∀ i : Fin n, HasGridExpansion Υ (asynchronyOrder x) (fun lam ↦ x lam i)) :
    asynchronyOrder x ∈ Υ := by
  have hs_ne : (Finset.univ.sigma fun a : Fin n ↦ Finset.Iio a).Nonempty :=
    ⟨⟨⟨1, by omega⟩, ⟨0, by omega⟩⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (by omega))⟩⟩
  rw [asynchronyOrder_eq_sum_sigma]
  exact hΥ.nonempty_sum_mem hs_ne
    (fun p hp ↦ (pairOrder_mem_grid_and_gridCoeff_ne hx hw
      (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2)).1) (asynchronyOrder_eq_sum_sigma x).symm.le

/-- Any $C^\infty$ fully synchrony-breaking branch ($n \ge 2$, $x(0) = 0$) satisfies
`HasPuiseuxAnsatz`. -/
theorem HasPuiseuxAnsatz.of_contDiffAt_infty (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hx0 : x 0 = 0) (hsmooth : ∀ i : Fin n, ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun lam ↦ x lam i) 0) :
    HasPuiseuxAnsatz x := by
  let pBar : ℝ := asynchronyOrder x; have hpBar : 0 < pBar := asynchronyOrder_pos hn hx
  obtain ⟨N, hN⟩ := exists_nat_gt pBar
  have hN1 : 1 ≤ N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; simp only [Nat.cast_zero] at hN; linarith
  let S_le : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ ↦ (k : ℝ) ≤ pBar
  let S_gt : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ ↦ ¬ (k : ℝ) ≤ pBar
  have hgt_ne : S_gt.Nonempty :=
    ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩, not_le_of_gt hN⟩⟩
  let k₀ : ℕ := S_gt.min' hgt_ne; have hk₀_mem : k₀ ∈ S_gt := Finset.min'_mem S_gt hgt_ne
  have hk₀_gt : pBar < (k₀ : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_le_N : k₀ ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₀_mem).1).2
  let ε : ℝ := (k₀ : ℝ) - pBar; have hpBar_ε : pBar + ε = (k₀ : ℝ) := by dsimp only [ε]; ring
  let Υ : Finset ℝ := S_le.image (Nat.cast : ℕ → ℝ)
  have hΥ : IsExponentGrid Υ pBar := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkle⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hkIcc).1
    exact ⟨by linarith, hkle⟩
  refine ⟨Υ, hΥ, fun i ↦ ⟨hΥ, ?_⟩⟩
  let f : ℝ → ℝ := fun lam ↦ x lam i; have hf0 : f 0 = 0 := by simpa [f] using congrFun hx0 i
  obtain ⟨u, hu_nhds, hcont_u⟩ :=
    (hsmooth i).contDiffOn (m := (N : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let I : Set ℝ := Set.Ioo (-r) r
  have hI_sub : I ⊆ u := fun y hy ↦ hr_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hy
  have ho := taylor_isLittleO (convex_Ioo (-r) r) ⟨by linarith, hr_pos⟩ (hcont_u.mono hI_sub)
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds (by linarith) hr_pos)] at ho
  have hpow_N : (fun lam : ℝ ↦ (lam - 0) ^ N) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (N : ℝ)) :=
    eventually_pos_nhdsGT_zero.mono fun lam _ ↦ by dsimp only; rw [sub_zero, Real.rpow_natCast]
  have htaylor_O := ((ho.mono nhdsWithin_le_nhds).isBigO.trans (EventuallyEq.isBigO hpow_N)).trans
    (isBigO_rpow_of_le (p := pBar + ε) (by rw [hpBar_ε]; exact_mod_cast hk₀_le_N))
  let c : ℕ → ℝ := fun k ↦ (Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k f I 0
  let A : ℝ → ℝ := fun p ↦ ∑ k ∈ Finset.range (N + 1), if (k : ℝ) = p then c k else 0
  have hA_eval : ∀ k ∈ Finset.Icc 1 N, A (k : ℝ) = c k := fun k hk ↦ by
    have hkr := Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    have heq_ite : ∀ m ∈ Finset.range (N + 1),
        (if (m : ℝ) = (k : ℝ) then c m else 0) = if m = k then c m else 0 :=
      fun _ _ ↦ by simp [Nat.cast_inj]
    dsimp only [A]; rw [Finset.sum_congr rfl heq_ite, Finset.sum_ite_eq' _ k c, ite_eq_left hkr]
  have hhigh_O : (fun t : ℝ ↦ ∑ k ∈ S_gt, c k * t ^ k) =O[𝓝[>] 0] (fun t ↦ t ^ (pBar + ε)) :=
    IsBigO.fun_sum fun k hk ↦ by
      have hk₀_le_k : pBar + ε ≤ (k : ℝ) := by rw [hpBar_ε]; exact_mod_cast Finset.min'_le S_gt k hk
      have heq : (fun lam : ℝ ↦ c k * lam ^ k) =ᶠ[𝓝[>] 0] (fun lam ↦ c k * lam ^ (k : ℝ)) :=
        eventually_pos_nhdsGT_zero.mono fun _ _ ↦ by dsimp only; rw [Real.rpow_natCast]
      exact (EventuallyEq.isBigO heq).trans ((isBigO_rpow_of_le hk₀_le_k).const_mul_left (c k))
  refine ⟨A, ε, sub_pos.mpr hk₀_gt, (htaylor_O.add hhigh_O).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_pos_nhdsGT_zero] with lam _; rw [taylor_within_apply]
  have hrange_eq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum_taylor : ∑ k ∈ Finset.range (N + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (lam - 0) ^ k) • iteratedDerivWithin k f I 0 =
      ∑ k ∈ Finset.Icc 1 N, c k * lam ^ k := by
    rw [hrange_eq, Finset.sum_insert (by simp), show ((Nat.factorial 0 : ℝ)⁻¹ * (lam - 0) ^ 0) •
      iteratedDerivWithin 0 f I 0 = 0 by simp [hf0], zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c]; rw [sub_zero, smul_eq_mul]; ring
  have hsum_Υ : ∑ p ∈ Υ, A p * lam ^ p = ∑ k ∈ S_le, c k * lam ^ k := by
    dsimp only [Υ]; rw [Finset.sum_image fun _ _ _ _ hab ↦ Nat.cast_injective hab]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hA_eval k (Finset.mem_filter.mp hk).1, Real.rpow_natCast]
  rw [hsum_taylor, hsum_Υ, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
    (fun k : ℕ ↦ (k : ℝ) ≤ pBar)]; dsimp only [S_le, S_gt]; ring

/-- Analytic (`ContDiffAt ℝ ⊤`) fully synchrony-breaking branches ($n \ge 2$, $x(0) = 0$) satisfy
`HasPuiseuxAnsatz`. -/
theorem HasPuiseuxAnsatz.of_contDiffAt (hn : 2 ≤ n) (hx : IsFullySyncBreaking x) (hx0 : x 0 = 0)
    (hsmooth : ∀ i : Fin n, ContDiffAt ℝ (⊤ : ℕ∞ω) (fun lam ↦ x lam i) 0) : HasPuiseuxAnsatz x :=
  HasPuiseuxAnsatz.of_contDiffAt_infty hn hx hx0 fun i ↦ (hsmooth i).of_le le_top

/-- Any fully synchrony-breaking branch ($n \ge 2$) satisfying `HasPuiseuxAnsatz` tends to $0$. -/
theorem HasPuiseuxAnsatz.tendsto_zero (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpBar : 0 < asynchronyOrder x := asynchronyOrder_pos hn hx
  obtain ⟨Υ, hΥ, hw⟩ := hA; refine tendsto_pi_nhds.mpr fun i ↦ ?_
  obtain ⟨A, ε, hε, hO⟩ := (hw i).2
  have hrem := hO.trans_tendsto (tendsto_rpow_nhdsGT_zero (by linarith))
  have hsum : Tendsto (fun lam ↦ ∑ p ∈ Υ, A p * lam ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    by_cases hne : Υ.Nonempty
    · let pMin : ℝ := Υ.min' hne
      have hOsum : (fun lam ↦ ∑ p ∈ Υ, A p * lam ^ p) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ pMin) :=
        IsBigO.fun_sum fun p hp ↦ (isBigO_rpow_of_le (Finset.min'_le Υ p hp)).const_mul_left (A p)
      exact hOsum.trans_tendsto (tendsto_rpow_nhdsGT_zero (hΥ pMin (Finset.min'_mem Υ hne)).1)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  simpa only [sub_add_cancel, add_zero, Pi.zero_apply] using hrem.add hsum

/-- If $x_i(\lambda) \sim \lambda^s$ with $s > 0$, then `compOrder x i = s`. -/
theorem compOrder_eq_coe_of_hasAsymptoticPower {i : Fin n} {s : ℝ} (hs : 0 < s)
    (h : HasAsymptoticPower (fun lam ↦ x lam i) s) : compOrder x i = (s : WithTop ℝ) := by
  classical
  have hex : ∃ r > (0 : ℝ), HasAsymptoticPower (fun lam ↦ x lam i) r := ⟨s, hs, h⟩
  rw [compOrder_def, dite_eq_left hex, WithTop.coe_inj]
  exact (Classical.choose_spec hex).2.exp_unique h

private lemma compOrder_eq_min_gridSupport {Υ : Finset ℝ} {i : Fin n}
    (hw : HasGridExpansion Υ (asynchronyOrder x) (fun lam ↦ x lam i))
    (hsupp : (gridSupport Υ (asynchronyOrder x) (fun lam ↦ x lam i)).Nonempty) :
    let s₀ := (gridSupport Υ (asynchronyOrder x) (fun lam ↦ x lam i)).min' hsupp
    HasAsymptoticPower (fun lam ↦ x lam i) s₀ ∧ compOrder x i = (s₀ : WithTop ℝ) := by
  intro s₀
  have hs₀_pos : 0 < s₀ := (hw.1 s₀ (mem_gridSupport_iff.mp (Finset.min'_mem _ hsupp)).1).1
  have hpow := hw.hasAsymptoticPower_of_nonempty_supp hsupp
  exact ⟨hpow, compOrder_eq_coe_of_hasAsymptoticPower hs₀_pos hpow⟩

/-- Under `HasPuiseuxAnsatz`, $\min(s_i, s_j) \le p_{i,j}$ for every $j < i$. -/
theorem min_compOrder_le_pairOrder (hx : IsFullySyncBreaking x) (hA : HasPuiseuxAnsatz x)
    {i j : Fin n} (hji : j < i) :
    min (compOrder x i) (compOrder x j) ≤ (pairOrder x i j : WithTop ℝ) := by
  obtain ⟨Υ, _, hw⟩ := hA; let pBar : ℝ := asynchronyOrder x; let pij : ℝ := pairOrder x i j
  obtain ⟨hpij_mem, hcoeff_ne⟩ := pairOrder_mem_grid_and_gridCoeff_ne hx hw hji
  have hor : gridCoeff Υ pBar (fun lam ↦ x lam i) pij ≠ 0 ∨
      gridCoeff Υ pBar (fun lam ↦ x lam j) pij ≠ 0 := by
    by_contra hboth; push Not at hboth; exact hcoeff_ne (hboth.1.trans hboth.2.symm)
  rcases hor with hci | hcj
  · have hpij_supp := mem_gridSupport_iff.mpr ⟨hpij_mem, hci⟩
    have ⟨_, hcomp⟩ := compOrder_eq_min_gridSupport (hw i) ⟨pij, hpij_supp⟩
    exact (min_le_left _ _).trans (hcomp ▸ WithTop.coe_le_coe.mpr (Finset.min'_le _ pij hpij_supp))
  · have hpij_supp := mem_gridSupport_iff.mpr ⟨hpij_mem, hcj⟩
    have ⟨_, hcomp⟩ := compOrder_eq_min_gridSupport (hw j) ⟨pij, hpij_supp⟩
    exact (min_le_right _ _).trans (hcomp ▸ WithTop.coe_le_coe.mpr (Finset.min'_le _ pij hpij_supp))

private lemma coe_minCompOrder_eq_min' (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (minCompOrder x : WithTop ℝ) =
      ((Finset.univ : Finset (Fin n)).image (compOrder x)).min' (hne.image _) := by
  intro hne
  let m : WithTop ℝ := ((Finset.univ : Finset (Fin n)).image (compOrder x)).min' (hne.image _)
  have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  have hm_lt_top : m < ⊤ :=
    (le_min (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).trans
      (min_compOrder_le_pairOrder hx hA h01) |>.trans_lt (WithTop.coe_lt_top _)
  rw [minCompOrder_def, dite_eq_left hne]
  cases hm : ((Finset.univ : Finset (Fin n)).image (compOrder x)).min' (hne.image _) with
  | top => exact absurd hm hm_lt_top.ne
  | coe _ => rfl

/-- For $n \ge 2$, `minCompOrder x` bounds every component order `compOrder x i` from below. -/
theorem coe_minCompOrder_le_compOrder (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) (i : Fin n) : (minCompOrder x : WithTop ℝ) ≤ compOrder x i := by
  rw [coe_minCompOrder_eq_min' hn hx hA]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- For $n \ge 2$, some component attains `minCompOrder x`. -/
theorem exists_compOrder_eq_minCompOrder (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) : ∃ i : Fin n, compOrder x i = (minCompOrder x : WithTop ℝ) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((Finset.univ : Finset (Fin n)).image (compOrder x)) (hne.image _))
  exact ⟨i, hi.trans (coe_minCompOrder_eq_min' hn hx hA).symm⟩

/-- For $n \ge 2$, `0 < minCompOrder x` along a fully synchrony-breaking Puiseux branch. -/
theorem minCompOrder_pos (hn : 2 ≤ n) (hx : IsFullySyncBreaking x) (hA : HasPuiseuxAnsatz x) :
    0 < minCompOrder x := by
  classical
  obtain ⟨i, hi⟩ := exists_compOrder_eq_minCompOrder hn hx hA
  rw [compOrder_def] at hi; split_ifs at hi with hex
  · exact WithTop.coe_inj.mp hi ▸ (Classical.choose_spec hex).1
  · exact absurd hi (WithTop.coe_lt_top (minCompOrder x)).ne'

/-- Under `HasPuiseuxAnsatz`, `minCompOrder x ≤ pairOrder x i j` for every $j < i$. -/
theorem minCompOrder_le_pairOrder (hx : IsFullySyncBreaking x) (hA : HasPuiseuxAnsatz x)
    {i j : Fin n} (hji : j < i) : minCompOrder x ≤ pairOrder x i j := by
  have hn : 2 ≤ n := by have := Fin.lt_def.mp hji; have := i.isLt; omega
  exact WithTop.coe_le_coe.mp <|
    (le_min (coe_minCompOrder_le_compOrder hn hx hA i)
      (coe_minCompOrder_le_compOrder hn hx hA j)).trans (min_compOrder_le_pairOrder hx hA hji)

private lemma isBigO_comp_minCompOrder (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) (i : Fin n) :
    (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ minCompOrder x) := by
  obtain ⟨Υ, hΥ, hw⟩ := hA
  by_cases hsupp : (gridSupport Υ (asynchronyOrder x) (fun lam ↦ x lam i)).Nonempty
  · obtain ⟨hpow, hcomp⟩ := compOrder_eq_min_gridSupport (hw i) hsupp
    have hle := WithTop.coe_le_coe.mp (hcomp ▸ coe_minCompOrder_le_compOrder hn hx ⟨Υ, hΥ, hw⟩ i)
    exact hpow.isBigO.trans (isBigO_rpow_of_le hle)
  · obtain ⟨ε, hε, hO⟩ := (hw i).isBigO_of_gridSupport_eq_empty
      (Finset.not_nonempty_iff_eq_empty.mp hsupp)
    have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
    have hmin_le := (minCompOrder_le_pairOrder hx ⟨Υ, hΥ, hw⟩ h01).trans
      (pairOrder_le_asynchronyOrder hx h01)
    exact hO.trans (isBigO_rpow_of_le (by linarith))

private lemma isBigO_sum_minCompOrder (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) :
    (fun lam ↦ ∑ i : Fin n, x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ minCompOrder x) :=
  IsBigO.fun_sum fun i _ ↦ isBigO_comp_minCompOrder hn hx hA i

/-- If $\sum_i x_i(\lambda) \sim \lambda^s$ with $s > 0$, then `sumOrder x = s`. -/
theorem sumOrder_eq_coe_of_hasAsymptoticPower {s : ℝ} (hs : 0 < s)
    (h : HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) s) :
    sumOrder x = (s : WithTop ℝ) := by
  classical
  have hex : ∃ r > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) r := ⟨s, hs, h⟩
  rw [sumOrder_def, dite_eq_left hex, WithTop.coe_inj]
  exact (Classical.choose_spec hex).2.exp_unique h

/-- Under `HasPuiseuxAnsatz` ($n \ge 2$), any leading exponent $s$ of $\sum_i x_i(\lambda)$
satisfies `minCompOrder x ≤ s`. -/
theorem minCompOrder_le_of_hasAsymptoticPower_sum (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) {s : ℝ}
    (hsum : HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) s) : minCompOrder x ≤ s := by
  by_contra hlt
  exact not_hasAsymptoticPower_of_isBigO_gt (isBigO_sum_minCompOrder hn hx hA)
    (lt_of_not_ge hlt) hsum

/-- Under `HasPuiseuxAnsatz` ($n \ge 2$), `(minCompOrder x : WithTop ℝ) ≤ sumOrder x`. -/
theorem coe_minCompOrder_le_sumOrder (hn : 2 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) : (minCompOrder x : WithTop ℝ) ≤ sumOrder x := by
  classical rw [sumOrder_def]; split_ifs with hex
  · exact WithTop.coe_le_coe.mpr
      (minCompOrder_le_of_hasAsymptoticPower_sum hn hx hA (Classical.choose_spec hex).2)
  · exact le_top

/-- Strict positivity `0 < paperHatOrder x` for $n \ge 2$ under `HasPuiseuxAnsatz`. -/
theorem paperHatOrder_pos (hn : 2 ≤ n) (hx : IsFullySyncBreaking x) (hA : HasPuiseuxAnsatz x) :
    0 < paperHatOrder x := lt_min (minCompOrder_pos hn hx hA) zero_lt_one

/-- For $n \ge 3$, `paperHatOrder x < asynchronyOrder x`. -/
theorem paperHatOrder_lt_asynchronyOrder (hn : 3 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) : paperHatOrder x < asynchronyOrder x := by
  have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  exact (min_le_left _ _).trans (minCompOrder_le_pairOrder hx hA h01) |>.trans_lt
    (pairOrder_lt_asynchronyOrder hn hx h01)

/-- For $n \ge 3$, `2 * minCompOrder x < asynchronyOrder x` (in fact $3 \min_i s_i \le \bar{p}$). -/
theorem two_mul_minCompOrder_lt_asynchronyOrder (hn : 3 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) : 2 * minCompOrder x < asynchronyOrder x := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩; let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
  have h02 : i₀ < i₂ := Fin.mk_lt_mk.mpr (by omega)
  have h12 : i₁ < i₂ := Fin.mk_lt_mk.mpr (by omega)
  let p₁ : Σ a : Fin n, Fin n := ⟨i₁, i₀⟩; let p₂ : Σ a : Fin n, Fin n := ⟨i₂, i₀⟩
  let p₃ : Σ a : Fin n, Fin n := ⟨i₂, i₁⟩
  have h1_not_23 : p₁ ∉ ({p₂, p₃} : Finset (Σ a : Fin n, Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congrArg (fun q ↦ q.1.val) h; dsimp [p₁, p₂, i₁, i₂] at this; omega,
           fun h ↦ by have := congrArg (fun q ↦ q.1.val) h; dsimp [p₁, p₃, i₁, i₂] at this; omega⟩
  have h2_ne_3 : p₂ ≠ p₃ := fun h ↦ by
    have := congrArg (fun q ↦ q.2.val) h; dsimp [p₂, p₃, i₀, i₁] at this; omega
  have hle := sum_subset_le_asynchronyOrder hx (t := {p₁, p₂, p₃}) fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact h01
    · exact (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ h02)
        fun h ↦ Finset.mem_singleton.mp h ▸ h12
  rw [Finset.sum_insert h1_not_23, Finset.sum_pair h2_ne_3] at hle
  linarith [minCompOrder_pos (by omega) hx hA, minCompOrder_le_pairOrder hx hA h01,
    minCompOrder_le_pairOrder hx hA h02, minCompOrder_le_pairOrder hx hA h12]

/-- Strict positivity `0 < genericComponentOrder x` for $n \ge 3$ under `HasPuiseuxAnsatz`. -/
theorem genericComponentOrder_pos (hn : 3 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) : 0 < genericComponentOrder x := by
  classical
  have hmin2 : 0 < min (2 * minCompOrder x) 1 :=
    lt_min (by linarith [minCompOrder_pos (by omega) hx hA]) zero_lt_one
  rw [genericComponentOrder_def]; split_ifs with hex
  · exact lt_min (Classical.choose_spec hex).1 hmin2
  · exact hmin2

/-- Comparison `paperHatOrder x ≤ genericComponentOrder x` for $n \ge 3$. -/
theorem paperHatOrder_le_genericComponentOrder (hn : 3 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) : paperHatOrder x ≤ genericComponentOrder x := by
  classical
  have hle_quad : paperHatOrder x ≤ min (2 * minCompOrder x) 1 :=
    le_min ((min_le_left _ _).trans (by linarith [minCompOrder_pos (by omega) hx hA]))
      (min_le_right _ _)
  rw [genericComponentOrder_def]; split_ifs with hex
  · exact le_min ((min_le_left _ _).trans
      (minCompOrder_le_of_hasAsymptoticPower_sum (by omega) hx hA (Classical.choose_spec hex).2))
      hle_quad
  · exact hle_quad

/-- Strict separation `genericComponentOrder x < asynchronyOrder x` for $n \ge 3$. -/
theorem genericComponentOrder_lt_asynchronyOrder (hn : 3 ≤ n) (hx : IsFullySyncBreaking x)
    (hA : HasPuiseuxAnsatz x) : genericComponentOrder x < asynchronyOrder x := by
  classical
  have hle : genericComponentOrder x ≤ 2 * minCompOrder x := by
    rw [genericComponentOrder_def]; split_ifs
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact min_le_left _ _
  exact hle.trans_lt (two_mul_minCompOrder_lt_asynchronyOrder hn hx hA)

/-- Whenever $1 \le \min_i s_i$, `genericComponentOrder x = paperHatOrder x`. -/
theorem genericComponentOrder_eq_paperHatOrder_of_one_le (hn : 3 ≤ n)
    (hx : IsFullySyncBreaking x) (hA : HasPuiseuxAnsatz x) (h1 : 1 ≤ minCompOrder x) :
    genericComponentOrder x = paperHatOrder x := by
  classical
  rw [genericComponentOrder_def, show paperHatOrder x = 1 from min_eq_right h1,
    show min (2 * minCompOrder x) 1 = 1 from min_eq_right (by linarith)]
  split_ifs with hex
  · exact min_eq_right (h1.trans (minCompOrder_le_of_hasAsymptoticPower_sum (by omega) hx hA
      (Classical.choose_spec hex).2))
  · rfl

/-- If $\sum_i x_i \sim \lambda^{\min_i s_i}$, `genericComponentOrder x = paperHatOrder x`. -/
theorem genericComponentOrder_eq_paperHatOrder_of_hasAsymptoticPower_sum (hn : 3 ≤ n)
    (hx : IsFullySyncBreaking x) (hA : HasPuiseuxAnsatz x)
    (hsum : HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) (minCompOrder x)) :
    genericComponentOrder x = paperHatOrder x := by
  classical
  have hpos : 0 < minCompOrder x := minCompOrder_pos (by omega) hx hA
  have hex : ∃ s > (0 : ℝ), HasAsymptoticPower (fun lam ↦ ∑ i : Fin n, x lam i) s :=
    ⟨minCompOrder x, hpos, hsum⟩
  rw [genericComponentOrder_def, dite_eq_left hex, (Classical.choose_spec hex).2.exp_unique hsum,
    paperHatOrder_def, ← min_assoc, min_eq_left (by linarith : minCompOrder x ≤ 2 * minCompOrder x)]

end BranchAnsatzTheorems

end Papers.arxiv_2311_17186.Hypernetwork
