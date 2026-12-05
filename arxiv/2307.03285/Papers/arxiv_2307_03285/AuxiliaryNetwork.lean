module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Bérczi-Kovács, András Frank, "A
   network flow approach to a common generalization of Clar and Fries numbers",
   arXiv:2307.03285, https://arxiv.org/abs/2307.03285, DOI:
   https://doi.org/10.1016/j.disc.2024.114145. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import Papers.arxiv_2307_03285.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Digraph, Primal-Dual Network Formulations, and Cover Projections

This module formalizes under standard Lean axioms the doubled digraph $\overleftrightarrow{D}$,
in-covers, out-covers, circular covers, dicut-reorientation cost invariance, weak min-max duality,
the three-layer auxiliary digraph $D^* = (V^*, A^*)$, total unimodularity of its incidence matrix
$Q^*$, primal circulation and dual tension polyhedra, extraction of source-sink pairs from integral
dual potentials, and rerouting/projection of primal circulations to circular covers for E.
Bérczi-Kovács and A. Frank, *A network flow approach to a common generalization of Clar and Fries
numbers* (`arXiv:2307.03285`).

## Main declarations

* `Papers.arxiv_2307_03285.arcCost`, `Papers.arxiv_2307_03285.reorientedArcCost`,
  `Papers.arxiv_2307_03285.IsInCover`, `Papers.arxiv_2307_03285.IsOutCover`,
  `Papers.arxiv_2307_03285.IsCover`, `Papers.arxiv_2307_03285.IsCircularCover`,
  `Papers.arxiv_2307_03285.circularCoverCost`,
  `Papers.arxiv_2307_03285.reorientedArcCost_eq_sub_potentialDiff`,
  `Papers.arxiv_2307_03285.assignmentCost_arcCost_eq_reorientedArcCost`,
  `Papers.arxiv_2307_03285.soSiWeight_le_circularCoverCost`.
* `Papers.arxiv_2307_03285.StarNode`, `Papers.arxiv_2307_03285.StarHom`,
  `Papers.arxiv_2307_03285.card_starNode`, `Papers.arxiv_2307_03285.card_arc_starHom`,
  `Papers.arxiv_2307_03285.starLower`, `Papers.arxiv_2307_03285.starCost`,
  `Papers.arxiv_2307_03285.starIncMatrix`,
  `Papers.arxiv_2307_03285.isTotallyUnimodular_starIncMatrix`,
  `Papers.arxiv_2307_03285.IsPrimalCirculation`,
  `Papers.arxiv_2307_03285.exists_isPrimalCirculation`,
  `Papers.arxiv_2307_03285.IsDualSolution`, `Papers.arxiv_2307_03285.starPotentialWeight`,
  `Papers.arxiv_2307_03285.assignmentCost_starLower_eq_starPotentialWeight`,
  `Papers.arxiv_2307_03285.starPotentialWeight_le_assignmentCost_starCost`.
* `Papers.arxiv_2307_03285.isSmallDropping_mid_of_isDualSolution`,
  `Papers.arxiv_2307_03285.yStar_vert_sum_eq_zero_or_one`,
  `Papers.arxiv_2307_03285.soSiOutOfDual`, `Papers.arxiv_2307_03285.soSiInOfDual`,
  `Papers.arxiv_2307_03285.isSoSiPair_of_int_isDualSolution`.
* `Papers.arxiv_2307_03285.reroutePrimalCirculation`,
  `Papers.arxiv_2307_03285.isPrimalCirculation_reroute`,
  `Papers.arxiv_2307_03285.rawCoverOfPrimal`,
  `Papers.arxiv_2307_03285.absorbedCoverOfPrimal`,
  `Papers.arxiv_2307_03285.isCircularCover_absorbedCoverOfPrimal`,
  `Papers.arxiv_2307_03285.twoNodeArcHom`,
  `Papers.arxiv_2307_03285.twoNodeRawCover_counterexample`.

## Source correspondence

* `\label{subsec:MT}` (Section 4.1): doubled digraph $\overleftrightarrow{D}$, covers, circular
  covers, and Eq. `\label{(cdef)}`.
* `\label{subsec:circulation}` (Section 4.2) and Figure `\label{fig:D*}`: auxiliary digraph $D^*$,
  Eqs. `\label{(f*def)}`, and `\label{(Mdef)}`.
* Section 4.3: `\label{steady2}`, Eq. `\label{(YoYidef)}`,
  Eq. `\label{(yoyi)}`, and Eq. `\label{(rezgeq)}`.
* `\label{fotetel.biz}` (Section 4.4): rerouting on middle-layer arcs, Eq. `\label{(zozidef)}`,
  Eq. `\label{(kibefed)}`, and Eq. `\label{(kibeleq)}`.
* `\label{mainproof}` (Section 5.1): `\label{cekvi}`, and `\label{cDz}`.

## Formalization Notes

* `\label{fotetel.biz}` (Section 4.4) and `\label{optrez}` (Section 5.2): Section 4.4 reroutes
  positive middle-layer flow only on $A$-arcs $uv \in A$, leaving $0$-cost reverse middle arcs
  $uv \in \overleftarrow{A}$ unconstrained; `\label{optrez}` then applies raw formula
  `\label{(zozidef)}` directly to an arbitrary optimal solution $z^*$ of `\label{(optprimal)}`. On
  the 2-node connected loopless digraph `twoNodeArcHom` ($0 \to 1$, $w_{\mathrm{o}} = (1, 0)$,
  $w_{\mathrm{i}} = (0, 1)$), `twoNodeUnreroutedPrimal` is an optimal integral primal circulation
  of minimum cost $2$ with $z^*(uv) = 0$ on all $uv \in A$ and $z^*(10) = 2$ on
  $10 \in \overleftarrow{A}$, yet `rawCoverOfPrimal` fails flow conservation in
  $\overleftrightarrow{D}$ (`twoNodeRawCover_counterexample`). Rerouting all
  $\overleftrightarrow{A}$ middle-layer arcs via `reroutePrimalCirculation` (equivalently
  `absorbedCoverOfPrimal`) yields a valid circular cover of the same cost for every primal feasible
  circulation.
-/

@[expose] public section

namespace Papers.arxiv_2307_03285

open Finset
open scoped Matrix

/-! ### Doubled digraph $\overleftrightarrow{D}$, circular covers, and weak duality -/

section DoubledDigraphAndCovers
variable {V : Type*}
/-- The doubled arrow family `TauCeti.ResidualHom Q` is loopless iff `Q` is loopless. -/
theorem isLoopless_residualHom_iff {Q : V → V → Type*} :
    IsLoopless (TauCeti.ResidualHom Q) ↔ IsLoopless Q :=
  ⟨fun h v ↦ ⟨fun e ↦ (h v).false (.inl e)⟩,
   fun h v ↦ ⟨fun a ↦ a.elim (h v).false (h v).false⟩⟩
/-- Looplessness transfers from `Q` to `TauCeti.ResidualHom Q`. -/
theorem IsLoopless.residualHom {Q : V → V → Type*} (h : IsLoopless Q) :
    IsLoopless (TauCeti.ResidualHom Q) := isLoopless_residualHom_iff.mpr h
/-- The doubled digraph $\overleftrightarrow{D}$ has $2 |A|$ arcs. -/
theorem card_arc_residualHom [Fintype V] (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] :
    Fintype.card (Arc (TauCeti.ResidualHom Q)) = 2 * Fintype.card (Arc Q) := by
  change Fintype.card (Σ u v, TauCeti.ResidualHom Q u v) = 2 * Fintype.card (Σ u v, Q u v)
  simp only [Fintype.card_sigma, Fintype.card_sum, sum_add_distrib, two_mul]
  rw [sum_comm (f := fun u v ↦ Fintype.card (Q v u))]
/-- Characteristic cost $c = \chi_A$ on $\overleftrightarrow{A}$, assigning $1$ to forward copies
of $A$-arcs and $0$ to reverse copies in $\overleftarrow{A}$. -/
def arcCost (Q : V → V → Type*) (K : Type*) [Zero K] [One K] :
    TauCeti.Assignment (TauCeti.ResidualHom Q) K :=
  fun _ _ a ↦ match a with | .inl _ => 1 | .inr _ => 0
theorem arcCost_def (Q : V → V → Type*) (K : Type*) [Zero K] [One K] :
    arcCost Q K = fun _ _ a ↦ match a with | .inl _ => 1 | .inr _ => 0 := rfl
@[simp, grind =] theorem arcCost_inl {Q : V → V → Type*} (K : Type*) [Zero K] [One K] {u v : V}
    (e : Q u v) : arcCost Q K (.inl e : TauCeti.ResidualHom Q u v) = 1 := rfl
@[simp, grind =] theorem arcCost_inr {Q : V → V → Type*} (K : Type*) [Zero K] [One K] {u v : V}
    (e : Q v u) : arcCost Q K (.inr e : TauCeti.ResidualHom Q u v) = 0 := rfl
/-- Over a preordered type with $0 \le 1$, `arcCost` is arrowwise nonnegative. -/
theorem arcCost_nonneg {Q : V → V → Type*} {K : Type*} [Zero K] [One K] [Preorder K]
    [ZeroLEOneClass K] : 0 ≤ arcCost Q K := by
  intro _ _ a; rcases a with _ | _ <;> simp
/-- Characteristic cost $c' = \chi_{A'}$ on $\overleftrightarrow{A}$ of the reorientation
`TauCeti.ReorientedHom Q σ`: $1$ on unreversed forward copies `.inl e` ($\neg \sigma(e)$) and on
reversed backward copies `.inr e` ($\sigma(e)$), and $0$ otherwise. -/
def reorientedArcCost (Q : V → V → Type*) (σ : ∀ ⦃u v : V⦄, Q u v → Bool) (K : Type*)
    [Zero K] [One K] : TauCeti.Assignment (TauCeti.ResidualHom Q) K :=
  fun _ _ a ↦ match a with | .inl e => if ¬ σ e then 1 else 0 | .inr e => if σ e then 1 else 0
theorem reorientedArcCost_def (Q : V → V → Type*) (σ : ∀ ⦃u v : V⦄, Q u v → Bool) (K : Type*)
    [Zero K] [One K] : reorientedArcCost Q σ K = fun _ _ a ↦ match a with
      | .inl e => if ¬ σ e then 1 else 0 | .inr e => if σ e then 1 else 0 := rfl
@[simp, grind =] theorem reorientedArcCost_inl {Q : V → V → Type*} (σ : ∀ ⦃u v : V⦄, Q u v → Bool)
    (K : Type*) [Zero K] [One K] {u v : V} (e : Q u v) :
    reorientedArcCost Q σ K (.inl e : TauCeti.ResidualHom Q u v) = if ¬ σ e then 1 else 0 := rfl
@[simp, grind =] theorem reorientedArcCost_inr {Q : V → V → Type*} (σ : ∀ ⦃u v : V⦄, Q u v → Bool)
    (K : Type*) [Zero K] [One K] {u v : V} (e : Q v u) :
    reorientedArcCost Q σ K (.inr e : TauCeti.ResidualHom Q u v) = if σ e then 1 else 0 := rfl
/-- Over a preordered type with $0 \le 1$, `reorientedArcCost` is arrowwise nonnegative. -/
theorem reorientedArcCost_nonneg {Q : V → V → Type*} (σ : ∀ ⦃u v : V⦄, Q u v → Bool) {K : Type*}
    [Zero K] [One K] [Preorder K] [ZeroLEOneClass K] : 0 ≤ reorientedArcCost Q σ K := by
  intro _ _ a; rcases a with e | e <;> simp only [reorientedArcCost_inl, reorientedArcCost_inr] <;>
    split_ifs <;> simp

section Covers
variable [Fintype V] (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] {K : Type*}
/-- A nonnegative vector $z_{\mathrm{i}}$ on $\overleftrightarrow{A}$ is an *in-cover* of
$w_{\mathrm{i}}$ if $\varrho_{z_{\mathrm{i}}}(v) \ge w_{\mathrm{i}}(v)$ at every node $v \in V$. -/
def IsInCover [AddCommMonoid K] [LE K] (w_i : V → K)
    (z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K) : Prop :=
  0 ≤ z_i ∧ ∀ v : V, w_i v ≤ inWeightNode z_i v
theorem isInCover_def [AddCommMonoid K] [LE K] (w_i : V → K)
    (z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K) :
    IsInCover Q w_i z_i = (0 ≤ z_i ∧ ∀ v : V, w_i v ≤ inWeightNode z_i v) := rfl
@[simp, grind =] theorem isInCover_iff [AddCommMonoid K] [LE K] {w_i : V → K}
    {z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K} :
    IsInCover Q w_i z_i ↔ 0 ≤ z_i ∧ ∀ v : V, w_i v ≤ inWeightNode z_i v := Iff.rfl
/-- A nonnegative vector $z_{\mathrm{o}}$ on $\overleftrightarrow{A}$ is an *out-cover* of
$w_{\mathrm{o}}$ if $\delta_{z_{\mathrm{o}}}(v) \ge w_{\mathrm{o}}(v)$ at every node $v \in V$. -/
def IsOutCover [AddCommMonoid K] [LE K] (w_o : V → K)
    (z_o : TauCeti.Assignment (TauCeti.ResidualHom Q) K) : Prop :=
  0 ≤ z_o ∧ ∀ v : V, w_o v ≤ outWeightNode z_o v
theorem isOutCover_def [AddCommMonoid K] [LE K] (w_o : V → K)
    (z_o : TauCeti.Assignment (TauCeti.ResidualHom Q) K) :
    IsOutCover Q w_o z_o = (0 ≤ z_o ∧ ∀ v : V, w_o v ≤ outWeightNode z_o v) := rfl
@[simp, grind =] theorem isOutCover_iff [AddCommMonoid K] [LE K] {w_o : V → K}
    {z_o : TauCeti.Assignment (TauCeti.ResidualHom Q) K} :
    IsOutCover Q w_o z_o ↔ 0 ≤ z_o ∧ ∀ v : V, w_o v ≤ outWeightNode z_o v := Iff.rfl
/-- A pair $(z_{\mathrm{o}}, z_{\mathrm{i}})$ on $\overleftrightarrow{A}$ is a *cover* of
$(w_{\mathrm{o}}, w_{\mathrm{i}})$ if $z_{\mathrm{o}}$ is an out-cover of $w_{\mathrm{o}}$ and
$z_{\mathrm{i}}$ is an in-cover of $w_{\mathrm{i}}$. -/
def IsCover [AddCommMonoid K] [LE K] (w_o w_i : V → K)
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K) : Prop :=
  IsOutCover Q w_o z_o ∧ IsInCover Q w_i z_i
theorem isCover_def [AddCommMonoid K] [LE K] (w_o w_i : V → K)
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K) :
    IsCover Q w_o w_i z_o z_i = (IsOutCover Q w_o z_o ∧ IsInCover Q w_i z_i) := rfl
@[simp, grind =] theorem isCover_iff [AddCommMonoid K] [LE K] {w_o w_i : V → K}
    {z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K} :
    IsCover Q w_o w_i z_o z_i ↔ IsOutCover Q w_o z_o ∧ IsInCover Q w_i z_i := Iff.rfl
/-- A pair $(z_{\mathrm{o}}, z_{\mathrm{i}})$ on $\overleftrightarrow{A}$ is a *circular cover* of
$(w_{\mathrm{o}}, w_{\mathrm{i}})$ if it covers $(w_{\mathrm{o}}, w_{\mathrm{i}})$ and
$z_{\mathrm{o}} + z_{\mathrm{i}}$ is a circulation in $\overleftrightarrow{D}$. -/
def IsCircularCover [AddCommGroup K] [LE K] (w_o w_i : V → K)
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K) : Prop :=
  0 ≤ z_o ∧ 0 ≤ z_i ∧ (∀ v : V, w_o v ≤ outWeightNode z_o v) ∧
    (∀ v : V, w_i v ≤ inWeightNode z_i v) ∧ TauCeti.IsCirculation (z_o + z_i)
theorem isCircularCover_def [AddCommGroup K] [LE K] (w_o w_i : V → K)
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K) :
    IsCircularCover Q w_o w_i z_o z_i =
      (0 ≤ z_o ∧ 0 ≤ z_i ∧ (∀ v : V, w_o v ≤ outWeightNode z_o v) ∧
        (∀ v : V, w_i v ≤ inWeightNode z_i v) ∧ TauCeti.IsCirculation (z_o + z_i)) := rfl
@[simp, grind =] theorem isCircularCover_iff [AddCommGroup K] [LE K] {w_o w_i : V → K}
    {z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K} :
    IsCircularCover Q w_o w_i z_o z_i ↔
      0 ≤ z_o ∧ 0 ≤ z_i ∧ (∀ v : V, w_o v ≤ outWeightNode z_o v) ∧
        (∀ v : V, w_i v ≤ inWeightNode z_i v) ∧ TauCeti.IsCirculation (z_o + z_i) := Iff.rfl
/-- Characterization of `IsCircularCover` in terms of `IsCover` and `TauCeti.IsCirculation`. -/
theorem isCircularCover_iff_isCover_and_isCirculation [AddCommGroup K] [LE K] {w_o w_i : V → K}
    {z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K} :
    IsCircularCover Q w_o w_i z_o z_i ↔
      IsCover Q w_o w_i z_o z_i ∧ TauCeti.IsCirculation (z_o + z_i) := by
  simp only [isCircularCover_iff, isCover_iff, isOutCover_iff, isInCover_iff]; tauto
variable {Q}
/-- Total $c$-cost $c(z_{\mathrm{o}} + z_{\mathrm{i}}) = c z_{\mathrm{o}} + c z_{\mathrm{i}}$ of a
cover pair $(z_{\mathrm{o}}, z_{\mathrm{i}})$ on $\overleftrightarrow{D}$. -/
def circularCoverCost [Semiring K]
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K) : K :=
  TauCeti.assignmentCost (arcCost Q K) (z_o + z_i)
theorem circularCoverCost_def [Semiring K]
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K) :
    circularCoverCost z_o z_i = TauCeti.assignmentCost (arcCost Q K) (z_o + z_i) := rfl
/-- Additivity $c(z_{\mathrm{o}} + z_{\mathrm{i}}) = c z_{\mathrm{o}} + c z_{\mathrm{i}}$ of
`circularCoverCost`. -/
theorem circularCoverCost_eq_add [Semiring K]
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K) :
    circularCoverCost z_o z_i =
      TauCeti.assignmentCost (arcCost Q K) z_o + TauCeti.assignmentCost (arcCost Q K) z_i :=
  TauCeti.assignmentCost_add_right (arcCost Q K) z_o z_i
end Covers
/-- When $\sigma$ reverses the arcs with $\Delta_\pi(e) = 1$ for a small-dropping potential
$\pi : V \to \mathbb{Z}$, the reoriented cost satisfies $c' = c - \Delta_\pi$ on
$\overleftrightarrow{A}$. -/
theorem reorientedArcCost_eq_sub_potentialDiff {Q : V → V → Type*}
    {σ : ∀ ⦃u v : V⦄, Q u v → Bool} {π : V → ℤ} (hdrop : IsSmallDropping Q π)
    (hσ : ∀ ⦃u v : V⦄ (e : Q u v), σ e = decide (π v - π u = 1))
    (K : Type*) [AddGroupWithOne K] :
    reorientedArcCost Q σ K =
      arcCost Q K - TauCeti.potentialDiff (fun v ↦ (π v : K)) := by
  funext u v a; rcases a with e | e
  · simp only [reorientedArcCost_inl, Pi.sub_apply, arcCost_inl, TauCeti.potentialDiff_apply, hσ e,
      decide_eq_true_eq]
    rcases hdrop e with h0 | h1
    · have hne : π v - π u ≠ 1 := by omega
      have hcast : (π v : K) - (π u : K) = 0 := by rw [← Int.cast_sub, h0, Int.cast_zero]
      simp [hne, hcast]
    · have hcast : (π v : K) - (π u : K) = 1 := by rw [← Int.cast_sub, h1, Int.cast_one]
      simp [h1, hcast]
  · simp only [reorientedArcCost_inr, Pi.sub_apply, arcCost_inr, TauCeti.potentialDiff_apply, hσ e,
      decide_eq_true_eq, zero_sub]
    rcases hdrop e with h0 | h1
    · have hne : π u - π v ≠ 1 := by omega
      have hcast : -((π v : K) - (π u : K)) = 0 := by
        rw [neg_sub, ← Int.cast_sub, h0, Int.cast_zero]
      simp [hne, hcast]
    · have hcast : -((π v : K) - (π u : K)) = 1 := by rw [neg_sub, ← Int.cast_sub, h1, Int.cast_one]
      simp [h1, hcast]
/-- Every dicut-equivalent reorientation $\sigma$ admits a small-dropping potential
$\pi : V \to \mathbb{Z}$ with $c' = c - \Delta_\pi$ on $\overleftrightarrow{A}$. -/
theorem exists_reorientedArcCost_eq_sub_potentialDiff [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {σ : ∀ ⦃u v : V⦄, Q u v → Bool} (hσ : IsDicutEquivReorientation Q σ)
    (K : Type*) [AddGroupWithOne K] :
    ∃ π : V → ℤ, IsSmallDropping Q π ∧
      reorientedArcCost Q σ K = arcCost Q K - TauCeti.potentialDiff (fun v ↦ (π v : K)) := by
  obtain ⟨π, hdrop, hσ_eq⟩ := (isDicutEquivReorientation_iff_exists_int_potential Q).mp hσ
  exact ⟨π, hdrop, reorientedArcCost_eq_sub_potentialDiff hdrop hσ_eq K⟩
/-- **Dicut-reorientation circulation cost invariance.** For any dicut-equivalent reorientation
$\sigma$ of `Q` and any circulation $z$ on $\overleftrightarrow{D}$ over a ring `K` (without
requiring $0 \le z$), $c z = c' z$. -/
theorem assignmentCost_arcCost_eq_reorientedArcCost [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {K : Type*} [Ring K]
    {σ : ∀ ⦃u v : V⦄, Q u v → Bool} (hσ : IsDicutEquivReorientation Q σ)
    {z : TauCeti.Assignment (TauCeti.ResidualHom Q) K} (hz : TauCeti.IsCirculation z) :
    TauCeti.assignmentCost (arcCost Q K) z =
      TauCeti.assignmentCost (reorientedArcCost Q σ K) z := by
  obtain ⟨π, -, heq⟩ := exists_reorientedArcCost_eq_sub_potentialDiff hσ K
  rw [heq, TauCeti.assignmentCost_sub_left, hz.assignmentCost_potentialDiff_eq_zero, sub_zero]
private lemma reorientedArcCost_eq_one_of_isSourceNode {Q : V → V → Type*}
    {σ : ∀ ⦃u v : V⦄, Q u v → Bool} {K : Type*} [Zero K] [One K] {u : V}
    (hsrc : IsSourceNode (TauCeti.ReorientedHom Q σ) u) {v : V} (a : TauCeti.ResidualHom Q u v) :
    reorientedArcCost Q σ K a = 1 := by
  rcases a with e | e
  · exact ite_eq_left_iff.mpr fun h ↦ absurd (not_not.mp h) fun hs ↦ (hsrc v).false (.inr ⟨e, hs⟩)
  · exact ite_eq_left_iff.mpr fun h ↦ False.elim ((hsrc v).false (.inl ⟨e, h⟩))
private lemma reorientedArcCost_eq_one_of_isSinkNode {Q : V → V → Type*}
    {σ : ∀ ⦃u v : V⦄, Q u v → Bool} {K : Type*} [Zero K] [One K] {v : V}
    (hsink : IsSinkNode (TauCeti.ReorientedHom Q σ) v) {u : V} (a : TauCeti.ResidualHom Q u v) :
    reorientedArcCost Q σ K a = 1 := by
  rcases a with e | e
  · exact ite_eq_left_iff.mpr fun h ↦ absurd (not_not.mp h) fun hs ↦ (hsink u).false (.inr ⟨e, hs⟩)
  · exact ite_eq_left_iff.mpr fun h ↦ False.elim ((hsink u).false (.inl ⟨e, h⟩))

/-- **Weak min-max duality between source-sink pairs and circular covers.** Over any linearly
ordered commutative ring `K`, if $(Y_{\mathrm{o}}, Y_{\mathrm{i}})$ is a source-sink pair in `Q` and
$(z_{\mathrm{o}}, z_{\mathrm{i}})$ is a circular cover of $(w_{\mathrm{o}}, w_{\mathrm{i}})$, then
$\widetilde{w}_{\mathrm{o}}(Y_{\mathrm{o}}) + \widetilde{w}_{\mathrm{i}}(Y_{\mathrm{i}}) \le
c(z_{\mathrm{o}} + z_{\mathrm{i}})$. -/
theorem soSiWeight_le_circularCoverCost [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {w_o w_i : V → K} {Y_o Y_i : Finset V}
    {z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) K}
    (hsosi : IsSoSiPair Q Y_o Y_i) (hcov : IsCircularCover Q w_o w_i z_o z_i) :
    setWeight w_o Y_o + setWeight w_i Y_i ≤ circularCoverCost z_o z_i := by
  obtain ⟨-, σ, hσ, hsrc, hsink⟩ := hsosi
  obtain ⟨hzo0, hzi0, hwo, hwi, hcirc⟩ := hcov
  rw [circularCoverCost_def, assignmentCost_arcCost_eq_reorientedArcCost hσ hcirc,
    TauCeti.assignmentCost_add_right]
  have hc_nonneg : 0 ≤ reorientedArcCost Q σ K := reorientedArcCost_nonneg σ
  have hle_o : setWeight w_o Y_o ≤ TauCeti.assignmentCost (reorientedArcCost Q σ K) z_o :=
    calc
      setWeight w_o Y_o = ∑ u ∈ Y_o, w_o u := rfl
      _ ≤ ∑ u ∈ Y_o, outWeightNode z_o u := sum_le_sum fun u _ ↦ hwo u
      _ = ∑ u ∈ Y_o, ∑ v : V, ∑ a : TauCeti.ResidualHom Q u v,
            z_o a • reorientedArcCost Q σ K a :=
          sum_congr rfl fun u hu ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun a _ ↦ by
            rw [reorientedArcCost_eq_one_of_isSourceNode (hsrc u hu) a, smul_eq_mul, mul_one]
      _ ≤ ∑ u : V, ∑ v : V, ∑ a : TauCeti.ResidualHom Q u v,
            z_o a • reorientedArcCost Q σ K a :=
          sum_le_sum_of_subset_of_nonneg (subset_univ Y_o) fun u _ _ ↦
            sum_nonneg fun v _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (hzo0 u v a) (hc_nonneg u v a)
      _ = TauCeti.assignmentCost (reorientedArcCost Q σ K) z_o := rfl
  have hle_i : setWeight w_i Y_i ≤ TauCeti.assignmentCost (reorientedArcCost Q σ K) z_i :=
    calc
      setWeight w_i Y_i = ∑ v ∈ Y_i, w_i v := rfl
      _ ≤ ∑ v ∈ Y_i, inWeightNode z_i v := sum_le_sum fun v _ ↦ hwi v
      _ = ∑ v ∈ Y_i, ∑ u : V, ∑ a : TauCeti.ResidualHom Q u v,
            z_i a • reorientedArcCost Q σ K a :=
          sum_congr rfl fun v hv ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun a _ ↦ by
            rw [reorientedArcCost_eq_one_of_isSinkNode (hsink v hv) a, smul_eq_mul, mul_one]
      _ ≤ ∑ v : V, ∑ u : V, ∑ a : TauCeti.ResidualHom Q u v,
            z_i a • reorientedArcCost Q σ K a :=
          sum_le_sum_of_subset_of_nonneg (subset_univ Y_i) fun v _ _ ↦
            sum_nonneg fun u _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (hzi0 u v a) (hc_nonneg u v a)
      _ = TauCeti.assignmentCost (reorientedArcCost Q σ K) z_i := by
          rw [TauCeti.assignmentCost_def, sum_comm]
  exact add_le_add hle_o hle_i
end DoubledDigraphAndCovers

/-! ### Auxiliary digraph $D^* = (V^*, A^*)$, incidence matrix $Q^*$, and primal/dual polyhedra -/

section AuxiliaryDigraph

/-- Node set $V^* = V_{\mathrm{o}} \sqcup V \sqcup V_{\mathrm{i}}$ of the auxiliary digraph $D^*$.
-/
inductive StarNode (V : Type*) : Type _
  | outCopy (v : V)
  | mid (v : V)
  | inCopy (v : V)
  deriving DecidableEq

/-- Canonical equivalence between `StarNode V` and `V ⊕ V ⊕ V`. -/
def starNodeEquiv (V : Type*) : StarNode V ≃ V ⊕ V ⊕ V where
  toFun | .outCopy v => .inl v | .mid v => .inr (.inl v) | .inCopy v => .inr (.inr v)
  invFun | .inl v => .outCopy v | .inr (.inl v) => .mid v | .inr (.inr v) => .inCopy v
  left_inv p := by cases p <;> rfl
  right_inv s := by rcases s with _ | (_ | _) <;> rfl

instance instFiniteStarNode {V : Type*} [Finite V] : Finite (StarNode V) :=
  Finite.of_equiv (V ⊕ V ⊕ V) (starNodeEquiv V).symm
instance instFintypeStarNode {V : Type*} [Fintype V] : Fintype (StarNode V) :=
  Fintype.ofEquiv (V ⊕ V ⊕ V) (starNodeEquiv V).symm

/-- The auxiliary node set $V^*$ has $3 |V|$ nodes. -/
theorem card_starNode (V : Type*) [Fintype V] :
    Fintype.card (StarNode V) = 3 * Fintype.card V := by
  rw [Fintype.card_congr (starNodeEquiv V), Fintype.card_sum, Fintype.card_sum]; omega

/-- Decomposition of a finite sum over `StarNode V` into its three horizontal layers. -/
theorem sum_starNode {V M : Type*} [Fintype V] [AddCommMonoid M] (f : StarNode V → M) :
    (∑ p : StarNode V, f p) =
      (∑ v : V, f (.outCopy v)) + (∑ v : V, f (.mid v)) + (∑ v : V, f (.inCopy v)) := by
  rw [← Fintype.sum_equiv (starNodeEquiv V).symm _ f fun _ ↦ rfl]
  simp only [Fintype.sum_sum_type, starNodeEquiv, Equiv.coe_fn_symm_mk, add_assoc]

/-- Explicit arrow family $A^*$ of the auxiliary digraph $D^* = (V^*, A^*)$, consisting of the
downward vertical arcs $v_{\mathrm{i}} v$ and $v v_{\mathrm{o}}$ for $v \in V$ and the three copies
$u v$, $u v_{\mathrm{i}}$, and $u_{\mathrm{o}} v$ for every $u v \in \overleftrightarrow{A}$. -/
inductive StarHom {V : Type*} (Q : V → V → Type*) : StarNode V → StarNode V → Type _
  | vertIn (v : V) : StarHom Q (.inCopy v) (.mid v)
  | vertOut (v : V) : StarHom Q (.mid v) (.outCopy v)
  | midArc {u v : V} (a : TauCeti.ResidualHom Q u v) : StarHom Q (.mid u) (.mid v)
  | toIn {u v : V} (a : TauCeti.ResidualHom Q u v) : StarHom Q (.mid u) (.inCopy v)
  | fromOut {u v : V} (a : TauCeti.ResidualHom Q u v) : StarHom Q (.outCopy u) (.mid v)

/-- Type-level classification of `StarHom Q p q` for each pair of nodes `(p, q)` in $V^*$. -/
def starHomEquiv.{u, v} {V : Type u} (Q : V → V → Type v) :
    (p q : StarNode V) → StarHom Q p q ≃
      match p, q with
      | .inCopy u, .mid w => ULift.{v} (PLift (u = w))
      | .mid u, .outCopy w => ULift.{v} (PLift (u = w))
      | .mid u, .mid w => TauCeti.ResidualHom Q u w
      | .mid u, .inCopy w => TauCeti.ResidualHom Q u w
      | .outCopy u, .mid w => TauCeti.ResidualHom Q u w
      | _, _ => PEmpty.{v + 1}
  | .inCopy u, .mid _ =>
    ⟨fun a ↦ by cases a; exact ⟨⟨rfl⟩⟩, fun h ↦ h.down.down ▸ .vertIn u,
     fun a ↦ by cases a; rfl, fun ⟨⟨h⟩⟩ ↦ by subst h; rfl⟩
  | .mid u, .outCopy _ =>
    ⟨fun a ↦ by cases a; exact ⟨⟨rfl⟩⟩, fun h ↦ h.down.down ▸ .vertOut u,
     fun a ↦ by cases a; rfl, fun ⟨⟨h⟩⟩ ↦ by subst h; rfl⟩
  | .mid _, .mid _ =>
    ⟨fun a ↦ match a with | .midArc b => b, .midArc, fun a ↦ by cases a; rfl, fun _ ↦ rfl⟩
  | .mid _, .inCopy _ =>
    ⟨fun a ↦ match a with | .toIn b => b, .toIn, fun a ↦ by cases a; rfl, fun _ ↦ rfl⟩
  | .outCopy _, .mid _ =>
    ⟨fun a ↦ match a with | .fromOut b => b, .fromOut, fun a ↦ by cases a; rfl, fun _ ↦ rfl⟩
  | .outCopy _, .outCopy _ =>
    ⟨fun a ↦ (nomatch a), PEmpty.elim, fun a ↦ (nomatch a), fun x ↦ x.elim⟩
  | .outCopy _, .inCopy _ =>
    ⟨fun a ↦ (nomatch a), PEmpty.elim, fun a ↦ (nomatch a), fun x ↦ x.elim⟩
  | .inCopy _, .outCopy _ =>
    ⟨fun a ↦ (nomatch a), PEmpty.elim, fun a ↦ (nomatch a), fun x ↦ x.elim⟩
  | .inCopy _, .inCopy _ =>
    ⟨fun a ↦ (nomatch a), PEmpty.elim, fun a ↦ (nomatch a), fun x ↦ x.elim⟩

instance instFintypeStarHom {V : Type*} [DecidableEq V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] (p q : StarNode V) : Fintype (StarHom Q p q) :=
  match p, q with
  | .inCopy _, .mid _ | .mid _, .outCopy _ | .mid _, .mid _ | .mid _, .inCopy _
  | .outCopy _, .mid _ | .outCopy _, .outCopy _ | .outCopy _, .inCopy _
  | .inCopy _, .outCopy _ | .inCopy _, .inCopy _ => Fintype.ofEquiv _ (starHomEquiv Q _ _).symm
instance instFiniteStarHom {V : Type*} (Q : V → V → Type*) [∀ u v, Finite (Q u v)]
    (p q : StarNode V) : Finite (StarHom Q p q) := by
  have _ : ∀ u v, Finite (TauCeti.ResidualHom Q u v) := fun u v ↦ by
    have _ := Fintype.ofFinite (Q u v); have _ := Fintype.ofFinite (Q v u)
    exact Finite.of_fintype (Q u v ⊕ Q v u)
  cases p <;> cases q <;> exact Finite.of_equiv _ (starHomEquiv Q _ _).symm
instance instDecidableEqStarHom {V : Type*} (Q : V → V → Type*)
    [∀ u v, DecidableEq (Q u v)] (p q : StarNode V) : DecidableEq (StarHom Q p q) :=
  match p, q with
  | .inCopy _, .mid _ | .mid _, .outCopy _ | .mid _, .mid _ | .mid _, .inCopy _
  | .outCopy _, .mid _ | .outCopy _, .outCopy _ | .outCopy _, .inCopy _
  | .inCopy _, .outCopy _ | .inCopy _, .inCopy _ => (starHomEquiv Q _ _).decidableEq

/-- The auxiliary digraph `StarHom Q` is loopless iff `Q` is loopless. -/
@[grind =] theorem isLoopless_starHom_iff {V : Type*} {Q : V → V → Type*} :
    IsLoopless (StarHom Q) ↔ IsLoopless Q := by
  refine ⟨fun h v ↦ ⟨fun e ↦ (h (.mid v)).false (.midArc (.inl e))⟩, fun h p ↦ ⟨fun a ↦ ?_⟩⟩
  cases p with
  | outCopy v => exact (starHomEquiv Q (.outCopy v) (.outCopy v) a).elim
  | inCopy v => exact (starHomEquiv Q (.inCopy v) (.inCopy v) a).elim
  | mid v => exact (h.residualHom v).false (starHomEquiv Q (.mid v) (.mid v) a)
/-- Looplessness transfers from `Q` to `StarHom Q`. -/
theorem IsLoopless.starHom {V : Type*} {Q : V → V → Type*} (h : IsLoopless Q) :
    IsLoopless (StarHom Q) := isLoopless_starHom_iff.mpr h

section StarHomPairSums
variable {V M : Type*} [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)]
  [AddCommMonoid M]
private lemma sum_starHom_vertIn (v : V) (f : StarHom Q (.inCopy v) (.mid v) → M) :
    (∑ a : StarHom Q (.inCopy v) (.mid v), f a) = f (.vertIn v) := by
  let _ : Unique (ULift (PLift (v = v))) := ⟨⟨⟨⟨rfl⟩⟩⟩, fun ⟨⟨_⟩⟩ ↦ rfl⟩
  rw [← Fintype.sum_equiv (starHomEquiv Q (.inCopy v) (.mid v)).symm _ f fun _ ↦ rfl]
  exact Fintype.sum_unique _
private lemma sum_starHom_vertIn_of_ne {u v : V} (h : u ≠ v)
    (f : StarHom Q (.inCopy u) (.mid v) → M) :
    (∑ a : StarHom Q (.inCopy u) (.mid v), f a) = 0 :=
  have _ : IsEmpty (StarHom Q (.inCopy u) (.mid v)) :=
    ⟨fun a ↦ h (starHomEquiv Q (.inCopy u) (.mid v) a).down.down⟩
  Fintype.sum_empty f
private lemma sum_starHom_vertOut (v : V) (f : StarHom Q (.mid v) (.outCopy v) → M) :
    (∑ a : StarHom Q (.mid v) (.outCopy v), f a) = f (.vertOut v) := by
  let _ : Unique (ULift (PLift (v = v))) := ⟨⟨⟨⟨rfl⟩⟩⟩, fun ⟨⟨_⟩⟩ ↦ rfl⟩
  rw [← Fintype.sum_equiv (starHomEquiv Q (.mid v) (.outCopy v)).symm _ f fun _ ↦ rfl]
  exact Fintype.sum_unique _
private lemma sum_starHom_vertOut_of_ne {u v : V} (h : u ≠ v)
    (f : StarHom Q (.mid u) (.outCopy v) → M) :
    (∑ a : StarHom Q (.mid u) (.outCopy v), f a) = 0 :=
  have _ : IsEmpty (StarHom Q (.mid u) (.outCopy v)) :=
    ⟨fun a ↦ h (starHomEquiv Q (.mid u) (.outCopy v) a).down.down⟩
  Fintype.sum_empty f
private lemma sum_starHom_midArc (u v : V) (f : StarHom Q (.mid u) (.mid v) → M) :
    (∑ a : StarHom Q (.mid u) (.mid v), f a) =
      ∑ b : TauCeti.ResidualHom Q u v, f (.midArc b) := by
  rw [← Fintype.sum_equiv (starHomEquiv Q (.mid u) (.mid v)).symm _ f fun _ ↦ rfl]; rfl
private lemma sum_starHom_toIn (u v : V) (f : StarHom Q (.mid u) (.inCopy v) → M) :
    (∑ a : StarHom Q (.mid u) (.inCopy v), f a) =
      ∑ b : TauCeti.ResidualHom Q u v, f (.toIn b) := by
  rw [← Fintype.sum_equiv (starHomEquiv Q (.mid u) (.inCopy v)).symm _ f fun _ ↦ rfl]; rfl
private lemma sum_starHom_fromOut (u v : V) (f : StarHom Q (.outCopy u) (.mid v) → M) :
    (∑ a : StarHom Q (.outCopy u) (.mid v), f a) =
      ∑ b : TauCeti.ResidualHom Q u v, f (.fromOut b) := by
  rw [← Fintype.sum_equiv (starHomEquiv Q (.outCopy u) (.mid v)).symm _ f fun _ ↦ rfl]; rfl
@[simp] private lemma sum_starHom_outCopy_outCopy (u v : V)
    (f : StarHom Q (.outCopy u) (.outCopy v) → M) :
    (∑ a : StarHom Q (.outCopy u) (.outCopy v), f a) = 0 :=
  have _ : IsEmpty (StarHom Q (.outCopy u) (.outCopy v)) :=
    ⟨fun a ↦ (starHomEquiv Q (.outCopy u) (.outCopy v) a).elim⟩
  Fintype.sum_empty f
@[simp] private lemma sum_starHom_outCopy_inCopy (u v : V)
    (f : StarHom Q (.outCopy u) (.inCopy v) → M) :
    (∑ a : StarHom Q (.outCopy u) (.inCopy v), f a) = 0 :=
  have _ : IsEmpty (StarHom Q (.outCopy u) (.inCopy v)) :=
    ⟨fun a ↦ (starHomEquiv Q (.outCopy u) (.inCopy v) a).elim⟩
  Fintype.sum_empty f
@[simp] private lemma sum_starHom_inCopy_outCopy (u v : V)
    (f : StarHom Q (.inCopy u) (.outCopy v) → M) :
    (∑ a : StarHom Q (.inCopy u) (.outCopy v), f a) = 0 :=
  have _ : IsEmpty (StarHom Q (.inCopy u) (.outCopy v)) :=
    ⟨fun a ↦ (starHomEquiv Q (.inCopy u) (.outCopy v) a).elim⟩
  Fintype.sum_empty f
@[simp] private lemma sum_starHom_inCopy_inCopy (u v : V)
    (f : StarHom Q (.inCopy u) (.inCopy v) → M) :
    (∑ a : StarHom Q (.inCopy u) (.inCopy v), f a) = 0 :=
  have _ : IsEmpty (StarHom Q (.inCopy u) (.inCopy v)) :=
    ⟨fun a ↦ (starHomEquiv Q (.inCopy u) (.inCopy v) a).elim⟩
  Fintype.sum_empty f
end StarHomPairSums

section StarSums
variable {V M : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
  [∀ u v, Fintype (Q u v)] [AddCommMonoid M]
/-- Incoming weight at `StarNode.outCopy v` equals the value on the unique arc `vertOut v`. -/
@[simp, grind =] theorem inWeightNode_starHom_outCopy (z : TauCeti.Assignment (StarHom Q) M)
    (v : V) : inWeightNode z (.outCopy v) = z (.vertOut v) := by
  rw [inWeightNode_def, sum_starNode]
  simp only [sum_starHom_outCopy_outCopy, sum_starHom_inCopy_outCopy, sum_const_zero, zero_add,
    add_zero]
  rw [Fintype.sum_eq_single v (fun u hu ↦ sum_starHom_vertOut_of_ne hu _), sum_starHom_vertOut]
/-- Outgoing weight at `StarNode.outCopy u` sums `fromOut` over outgoing residual arcs. -/
@[simp, grind =] theorem outWeightNode_starHom_outCopy (z : TauCeti.Assignment (StarHom Q) M)
    (u : V) :
    outWeightNode z (.outCopy u) = ∑ v : V, ∑ a : TauCeti.ResidualHom Q u v, z (.fromOut a) := by
  rw [outWeightNode_def, sum_starNode]
  simp only [sum_starHom_outCopy_outCopy, sum_starHom_outCopy_inCopy, sum_const_zero, zero_add,
    add_zero, sum_starHom_fromOut]
/-- Incoming weight at `StarNode.inCopy v` sums `toIn` over incoming residual arcs. -/
@[simp, grind =] theorem inWeightNode_starHom_inCopy (z : TauCeti.Assignment (StarHom Q) M)
    (v : V) :
    inWeightNode z (.inCopy v) = ∑ u : V, ∑ a : TauCeti.ResidualHom Q u v, z (.toIn a) := by
  rw [inWeightNode_def, sum_starNode]
  simp only [sum_starHom_outCopy_inCopy, sum_starHom_inCopy_inCopy, sum_const_zero, zero_add,
    add_zero, sum_starHom_toIn]
/-- Outgoing weight at `StarNode.inCopy v` equals the value on the unique arc `vertIn v`. -/
@[simp, grind =] theorem outWeightNode_starHom_inCopy (z : TauCeti.Assignment (StarHom Q) M)
    (v : V) : outWeightNode z (.inCopy v) = z (.vertIn v) := by
  rw [outWeightNode_def, sum_starNode]
  simp only [sum_starHom_inCopy_outCopy, sum_starHom_inCopy_inCopy, sum_const_zero, zero_add,
    add_zero]
  rw [Fintype.sum_eq_single v (fun w hw ↦ sum_starHom_vertIn_of_ne hw.symm _), sum_starHom_vertIn]
/-- Incoming weight at `StarNode.mid v` decomposes into `fromOut`, `midArc`, and `vertIn`. -/
theorem inWeightNode_starHom_mid (z : TauCeti.Assignment (StarHom Q) M) (v : V) :
    inWeightNode z (.mid v) =
      (∑ u : V, ∑ a : TauCeti.ResidualHom Q u v, z (.fromOut a)) +
      (∑ u : V, ∑ a : TauCeti.ResidualHom Q u v, z (.midArc a)) + z (.vertIn v) := by
  rw [inWeightNode_def, sum_starNode]; simp only [sum_starHom_fromOut, sum_starHom_midArc]
  congr 1; rw [Fintype.sum_eq_single v (fun u hu ↦ sum_starHom_vertIn_of_ne hu _),
    sum_starHom_vertIn]
/-- Outgoing weight at `StarNode.mid u` decomposes into `vertOut`, `midArc`, and `toIn`. -/
theorem outWeightNode_starHom_mid (z : TauCeti.Assignment (StarHom Q) M) (u : V) :
    outWeightNode z (.mid u) =
      z (.vertOut u) + (∑ v : V, ∑ a : TauCeti.ResidualHom Q u v, z (.midArc a)) +
      (∑ v : V, ∑ a : TauCeti.ResidualHom Q u v, z (.toIn a)) := by
  rw [outWeightNode_def, sum_starNode]; simp only [sum_starHom_midArc, sum_starHom_toIn]
  congr 2; rw [Fintype.sum_eq_single u (fun v hv ↦ sum_starHom_vertOut_of_ne hv.symm _),
    sum_starHom_vertOut]
/-- Explicit decomposition of `TauCeti.assignmentCost` on `StarHom Q` into the five constructor
families. -/
theorem assignmentCost_starHom {K L : Type*} [Semiring K] [AddCommMonoid L] [Module K L]
    (c : TauCeti.Assignment (StarHom Q) L) (f : TauCeti.Assignment (StarHom Q) K) :
    TauCeti.assignmentCost c f =
      (∑ u : V, ∑ v : V, ∑ a : TauCeti.ResidualHom Q u v, f (.fromOut a) • c (.fromOut a)) +
      ((∑ u : V, f (.vertOut u) • c (.vertOut u)) +
        (∑ u : V, ∑ v : V, ∑ a : TauCeti.ResidualHom Q u v, f (.midArc a) • c (.midArc a)) +
        (∑ u : V, ∑ v : V, ∑ a : TauCeti.ResidualHom Q u v, f (.toIn a) • c (.toIn a))) +
      (∑ v : V, f (.vertIn v) • c (.vertIn v)) := by
  rw [TauCeti.assignmentCost_def, sum_starNode]; congr 1
  · congr 1
    · refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_starNode]
      simp only [sum_starHom_outCopy_outCopy, sum_starHom_outCopy_inCopy, sum_const_zero,
        zero_add, add_zero, sum_starHom_fromOut]
    · simp only [← sum_add_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_starNode]; simp only [sum_starHom_midArc, sum_starHom_toIn]; congr 2
      rw [Fintype.sum_eq_single u (fun v hv ↦ sum_starHom_vertOut_of_ne hv.symm _),
        sum_starHom_vertOut]
  · refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_starNode]
    simp only [sum_starHom_inCopy_outCopy, sum_starHom_inCopy_inCopy, sum_const_zero, zero_add,
      add_zero]
    rw [Fintype.sum_eq_single u (fun v hv ↦ sum_starHom_vertIn_of_ne hv.symm _),
      sum_starHom_vertIn]
end StarSums
/-- The auxiliary digraph $D^*$ has $2 |V| + 6 |A|$ arcs. -/
theorem card_arc_starHom {V : Type*} [Fintype V] [DecidableEq V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] :
    Fintype.card (Arc (StarHom Q)) = 2 * Fintype.card V + 6 * Fintype.card (Arc Q) := by
  have h1 : Fintype.card (Arc (StarHom Q)) =
      TauCeti.assignmentCost (1 : TauCeti.Assignment (StarHom Q) ℕ)
        (1 : TauCeti.Assignment (StarHom Q) ℕ) := by
    change Fintype.card (Σ p q, StarHom Q p q) = _; simp [TauCeti.assignmentCost_def]
  have hres : (∑ u : V, ∑ v : V, ∑ _ : TauCeti.ResidualHom Q u v, (1 : ℕ)) =
      2 * Fintype.card (Arc Q) := by
    rw [← card_arc_residualHom Q]; change _ = Fintype.card (Σ u v, TauCeti.ResidualHom Q u v); simp
  rw [h1, assignmentCost_starHom]; simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [hres]; simp only [sum_const, card_univ, smul_eq_mul, mul_one]; omega

/-- Lower-bound function $f^*$ on $A^*$: $w_{\mathrm{i}}(v)$ on $v_{\mathrm{i}} v$,
$w_{\mathrm{o}}(v)$ on $v v_{\mathrm{o}}$, and $0$ on all other arcs. -/
def starLower {V K : Type*} {Q : V → V → Type*} [Zero K] (w_o w_i : V → K) :
    TauCeti.Assignment (StarHom Q) K :=
  fun _ _ a ↦ match a with
    | .vertIn v => w_i v | .vertOut v => w_o v | .midArc _ | .toIn _ | .fromOut _ => 0
theorem starLower_def {V K : Type*} {Q : V → V → Type*} [Zero K] (w_o w_i : V → K) :
    starLower (Q := Q) w_o w_i = fun _ _ a ↦ match a with
      | .vertIn v => w_i v | .vertOut v => w_o v | .midArc _ | .toIn _ | .fromOut _ => 0 := rfl
@[simp, grind =] theorem starLower_vertIn {V K : Type*} {Q : V → V → Type*} [Zero K]
    (w_o w_i : V → K) (v : V) : starLower (Q := Q) w_o w_i (.vertIn v) = w_i v := rfl
@[simp, grind =] theorem starLower_vertOut {V K : Type*} {Q : V → V → Type*} [Zero K]
    (w_o w_i : V → K) (v : V) : starLower (Q := Q) w_o w_i (.vertOut v) = w_o v := rfl
@[simp, grind =] theorem starLower_midArc {V K : Type*} {Q : V → V → Type*} [Zero K]
    (w_o w_i : V → K) {u v : V} (a : TauCeti.ResidualHom Q u v) :
    starLower (Q := Q) w_o w_i (.midArc a) = 0 := rfl
@[simp, grind =] theorem starLower_toIn {V K : Type*} {Q : V → V → Type*} [Zero K]
    (w_o w_i : V → K) {u v : V} (a : TauCeti.ResidualHom Q u v) :
    starLower (Q := Q) w_o w_i (.toIn a) = 0 := rfl
@[simp, grind =] theorem starLower_fromOut {V K : Type*} {Q : V → V → Type*} [Zero K]
    (w_o w_i : V → K) {u v : V} (a : TauCeti.ResidualHom Q u v) :
    starLower (Q := Q) w_o w_i (.fromOut a) = 0 := rfl
/-- When $w_{\mathrm{o}} \ge 0$ and $w_{\mathrm{i}} \ge 0$, `starLower w_o w_i` is nonnegative. -/
theorem starLower_nonneg {V K : Type*} {Q : V → V → Type*} [Zero K] [Preorder K]
    {w_o w_i : V → K} (ho : 0 ≤ w_o) (hi : 0 ≤ w_i) : 0 ≤ starLower (Q := Q) w_o w_i := by
  intro _ _ a; cases a with
  | vertIn v => exact hi v | vertOut v => exact ho v
  | midArc _ | toIn _ | fromOut _ => exact le_rfl
/-- Primal $(0, 1)$-cost function $c^*$ on $A^*$: $1$ on forward $A$-copies $u v$,
$u v_{\mathrm{i}}$, and $u_{\mathrm{o}} v$, and $0$ on all vertical and reverse arcs. -/
def starCost {V : Type*} (Q : V → V → Type*) (K : Type*) [Zero K] [One K] :
    TauCeti.Assignment (StarHom Q) K :=
  fun _ _ a ↦ match a with
    | .midArc (.inl _) | .toIn (.inl _) | .fromOut (.inl _) => 1
    | .vertIn _ | .vertOut _ | .midArc (.inr _) | .toIn (.inr _) | .fromOut (.inr _) => 0
theorem starCost_def {V : Type*} (Q : V → V → Type*) (K : Type*) [Zero K] [One K] :
    starCost Q K = fun _ _ a ↦ match a with
      | .midArc (.inl _) | .toIn (.inl _) | .fromOut (.inl _) => 1
      | .vertIn _ | .vertOut _ | .midArc (.inr _) | .toIn (.inr _) | .fromOut (.inr _) => 0 := rfl
@[simp, grind =] theorem starCost_vertIn {V : Type*} (Q : V → V → Type*) (K : Type*)
    [Zero K] [One K] (v : V) : starCost Q K (.vertIn v) = 0 := rfl
@[simp, grind =] theorem starCost_vertOut {V : Type*} (Q : V → V → Type*) (K : Type*)
    [Zero K] [One K] (v : V) : starCost Q K (.vertOut v) = 0 := rfl
@[simp, grind =] theorem starCost_midArc_inl {V : Type*} (Q : V → V → Type*) (K : Type*)
    [Zero K] [One K] {u v : V} (e : Q u v) : starCost Q K (.midArc (.inl e)) = 1 := rfl
@[simp, grind =] theorem starCost_midArc_inr {V : Type*} (Q : V → V → Type*) (K : Type*)
    [Zero K] [One K] {u v : V} (e : Q v u) : starCost Q K (.midArc (.inr e)) = 0 := rfl
@[simp, grind =] theorem starCost_toIn_inl {V : Type*} (Q : V → V → Type*) (K : Type*)
    [Zero K] [One K] {u v : V} (e : Q u v) : starCost Q K (.toIn (.inl e)) = 1 := rfl
@[simp, grind =] theorem starCost_toIn_inr {V : Type*} (Q : V → V → Type*) (K : Type*)
    [Zero K] [One K] {u v : V} (e : Q v u) : starCost Q K (.toIn (.inr e)) = 0 := rfl
@[simp, grind =] theorem starCost_fromOut_inl {V : Type*} (Q : V → V → Type*) (K : Type*)
    [Zero K] [One K] {u v : V} (e : Q u v) : starCost Q K (.fromOut (.inl e)) = 1 := rfl
@[simp, grind =] theorem starCost_fromOut_inr {V : Type*} (Q : V → V → Type*) (K : Type*)
    [Zero K] [One K] {u v : V} (e : Q v u) : starCost Q K (.fromOut (.inr e)) = 0 := rfl
/-- Over a preordered type with $0 \le 1$, `starCost` is arrowwise nonnegative. -/
theorem starCost_nonneg {V : Type*} (Q : V → V → Type*) {K : Type*} [Zero K] [One K]
    [Preorder K] [ZeroLEOneClass K] : 0 ≤ starCost Q K := by
  intro _ _ a; rcases a with _ | _ | (_ | _) | (_ | _) | (_ | _) <;> simp
/-- Explicit formula for `TauCeti.assignmentCost (starCost Q K) z` summing over forward $A$-copies.
-/
theorem assignmentCost_starCost_eq {V K : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] [Semiring K]
    (z : TauCeti.Assignment (StarHom Q) K) :
    TauCeti.assignmentCost (starCost Q K) z =
      ∑ u : V, ∑ v : V, ∑ e : Q u v,
        (z (.fromOut (.inl e)) + z (.midArc (.inl e)) + z (.toIn (.inl e))) := by
  rw [assignmentCost_starHom]
  simp only [starCost_vertIn, starCost_vertOut, Fintype.sum_sum_type, starCost_fromOut_inl,
    starCost_fromOut_inr, starCost_midArc_inl, starCost_midArc_inr, starCost_toIn_inl,
    starCost_toIn_inr, smul_eq_mul, mul_one, mul_zero, sum_const_zero, zero_add, add_zero,
    ← sum_add_distrib, add_assoc]
/-- The $(0, \pm 1)$-valued arc-node incidence matrix $Q^*$ of $D^*$, whose rows are indexed by
`Arc (StarHom Q)` and columns by `StarNode V`, with row `⟨p, q, a⟩` equal to
`Pi.single q 1 - Pi.single p 1`. -/
def starIncMatrix {V : Type*} [DecidableEq V] (Q : V → V → Type*) (R : Type*)
    [Zero R] [One R] [Sub R] : Matrix (Arc (StarHom Q)) (StarNode V) R :=
  Matrix.of fun e j ↦
    Pi.single (M := fun _ ↦ R) e.2.1 1 j - Pi.single (M := fun _ ↦ R) e.1 1 j
theorem starIncMatrix_def {V : Type*} [DecidableEq V] (Q : V → V → Type*) (R : Type*)
    [Zero R] [One R] [Sub R] :
    starIncMatrix Q R = Matrix.of fun e j ↦
      Pi.single (M := fun _ ↦ R) e.2.1 1 j - Pi.single (M := fun _ ↦ R) e.1 1 j := rfl
@[simp, grind =] theorem starIncMatrix_apply {V : Type*} [DecidableEq V] (Q : V → V → Type*)
    (R : Type*) [Zero R] [One R] [Sub R] (e : Arc (StarHom Q)) (j : StarNode V) :
    starIncMatrix Q R e j =
      Pi.single (M := fun _ ↦ R) e.2.1 1 j - Pi.single (M := fun _ ↦ R) e.1 1 j := rfl
/-- **Poincaré–Heller–Tompkins total unimodularity of $Q^*$.** Over any commutative ring `R`, the
auxiliary incidence matrix `starIncMatrix Q R` is totally unimodular. -/
theorem isTotallyUnimodular_starIncMatrix {V : Type*} [DecidableEq V] (Q : V → V → Type*)
    (R : Type*) [CommRing R] : (starIncMatrix Q R).IsTotallyUnimodular :=
  Matrix.isTotallyUnimodular_of_differenceOrUnitRows fun e ↦
    ⟨some e.2.1, some e.1, funext fun _ ↦ rfl⟩
/-- Left-multiplying `(starIncMatrix Q K)ᵀ` against a bundled arc assignment computes node excess
`TauCeti.excessAt` on `StarHom Q`. -/
theorem starIncMatrix_transpose_mulVec_eq_excessAt {V K : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] [Ring K]
    (xStar : TauCeti.Assignment (StarHom Q) K) :
    (starIncMatrix Q K)ᵀ *ᵥ (fun e : Arc (StarHom Q) ↦ xStar e.2.2) =
      TauCeti.excessAt xStar := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, starIncMatrix_apply, sub_mul]
  change (∑ e : Σ p : StarNode V, Σ q : StarNode V, StarHom Q p q,
      (Pi.single (M := fun _ ↦ K) e.2.1 1 r * xStar e.2.2 -
        Pi.single (M := fun _ ↦ K) e.1 1 r * xStar e.2.2)) = _
  simp only [Fintype.sum_sigma, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul]
  rw [TauCeti.excessAt_def]; congr 1
  · refine sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_eq_single r fun q hq ↦ sum_eq_zero fun _ _ ↦ by simp [hq.symm]]; simp
  · rw [Fintype.sum_eq_single r fun p hp ↦ sum_eq_zero fun _ _ ↦
      sum_eq_zero fun _ _ ↦ by simp [hp.symm]]; simp
/-- Applying `starIncMatrix Q K` to a node potential `πStar` computes the coboundary tension
`πStar q - πStar p` on every bundled arc `⟨p, q, a⟩`. -/
@[simp, grind =] theorem starIncMatrix_mulVec_apply {V K : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [Ring K] (πStar : StarNode V → K) {p q : StarNode V}
    (a : StarHom Q p q) :
    (starIncMatrix Q K *ᵥ πStar) ⟨p, q, a⟩ = πStar q - πStar p := by
  have hrow : starIncMatrix Q K ⟨p, q, a⟩ =
      Matrix.optionSingle (some q) (1 : K) - Matrix.optionSingle (some p) (1 : K) :=
    funext fun _ ↦ rfl
  change starIncMatrix Q K ⟨p, q, a⟩ ⬝ᵥ πStar = πStar q - πStar p
  rw [hrow, sub_dotProduct, Matrix.optionSingle_one_dotProduct,
    Matrix.optionSingle_one_dotProduct]; rfl
/-- Primal feasible circulation predicate $x^* \in R_{\mathrm{pr}}$ on $D^*$: $x^*$ is a
circulation satisfying $x^* \ge f^*$. -/
def IsPrimalCirculation {V K : Type*} [Fintype V] [DecidableEq V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] [AddCommGroup K] [LE K] (w_o w_i : V → K)
    (xStar : TauCeti.Assignment (StarHom Q) K) : Prop :=
  TauCeti.IsCirculation xStar ∧ starLower w_o w_i ≤ xStar
theorem isPrimalCirculation_def {V K : Type*} [Fintype V] [DecidableEq V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] [AddCommGroup K] [LE K] (w_o w_i : V → K)
    (xStar : TauCeti.Assignment (StarHom Q) K) :
    IsPrimalCirculation Q w_o w_i xStar =
      (TauCeti.IsCirculation xStar ∧ starLower w_o w_i ≤ xStar) := rfl
@[simp, grind =] theorem isPrimalCirculation_iff {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [AddCommGroup K] [LE K] {w_o w_i : V → K}
    {xStar : TauCeti.Assignment (StarHom Q) K} :
    IsPrimalCirculation Q w_o w_i xStar ↔
      TauCeti.IsCirculation xStar ∧ starLower w_o w_i ≤ xStar := Iff.rfl
/-- Matrix-vector characterization of `IsPrimalCirculation` via `(starIncMatrix Q K)ᵀ *ᵥ x^* = 0`.
-/
theorem isPrimalCirculation_iff_starIncMatrix {V K : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] [Ring K] [LE K] (w_o w_i : V → K)
    (xStar : TauCeti.Assignment (StarHom Q) K) :
    IsPrimalCirculation Q w_o w_i xStar ↔
      (starIncMatrix Q K)ᵀ *ᵥ (fun e : Arc (StarHom Q) ↦ xStar e.2.2) = 0 ∧
        starLower w_o w_i ≤ xStar := by
  rw [isPrimalCirculation_iff, starIncMatrix_transpose_mulVec_eq_excessAt, funext_iff,
    TauCeti.isCirculation_iff]; rfl
/-- Mapping an integer primal circulation into an ordered ring preserves `IsPrimalCirculation`. -/
theorem IsPrimalCirculation.map_intCast {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [Ring K] [PartialOrder K] [IsOrderedRing K]
    {w_o w_i : V → ℤ} {xStar : TauCeti.Assignment (StarHom Q) ℤ}
    (hx : IsPrimalCirculation Q w_o w_i xStar) :
    IsPrimalCirculation Q (fun v ↦ (w_o v : K)) (fun v ↦ (w_i v : K))
      (xStar.map (Int.castAddHom K)) := by
  refine ⟨(TauCeti.isCirculation_iff _).mpr fun p ↦ ?_, fun p q a ↦ ?_⟩
  · rw [← TauCeti.map_excessAt, (TauCeti.isCirculation_iff xStar).mp hx.1 p, map_zero]
  · have hle := Int.cast_mono (R := K) (hx.2 p q a); cases a <;> simpa using hle

private noncomputable def primalOutCycleFlow {V K : Type*} {Q : V → V → Type*} [AddCommGroup K]
    {v u : V} (a : TauCeti.ResidualHom Q v u) (q : K) : TauCeti.Assignment (StarHom Q) K :=
  TauCeti.Assignment.single (.vertOut v) q + TauCeti.Assignment.single (.fromOut a) q +
    TauCeti.Assignment.single (.midArc (TauCeti.ResidualHom.symm a)) q
private noncomputable def primalInCycleFlow {V K : Type*} {Q : V → V → Type*} [AddCommGroup K]
    {v u : V} (a : TauCeti.ResidualHom Q v u) (q : K) : TauCeti.Assignment (StarHom Q) K :=
  TauCeti.Assignment.single (.midArc a) q +
    TauCeti.Assignment.single (.toIn (TauCeti.ResidualHom.symm a)) q +
    TauCeti.Assignment.single (.vertIn v) q
private lemma single_nonneg {V K : Type*} {R : V → V → Type*} [Zero K] [Preorder K] {x y : V}
    (e : R x y) {q : K} (hq : 0 ≤ q) : 0 ≤ TauCeti.Assignment.single e q := fun _ _ _ ↦ by
  rw [TauCeti.Assignment.single_apply]; split_ifs <;> [exact hq; exact le_rfl]
private lemma isCirculation_primalOutCycleFlow {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [AddCommGroup K] {v u : V}
    (a : TauCeti.ResidualHom Q v u) (q : K) :
    TauCeti.IsCirculation (primalOutCycleFlow a q) :=
  (TauCeti.isCirculation_iff _).mpr fun r ↦ by
    simp only [primalOutCycleFlow, TauCeti.excessAt_add, TauCeti.excessAt_single]; abel
private lemma isCirculation_primalInCycleFlow {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [AddCommGroup K] {v u : V}
    (a : TauCeti.ResidualHom Q v u) (q : K) :
    TauCeti.IsCirculation (primalInCycleFlow a q) :=
  (TauCeti.isCirculation_iff _).mpr fun r ↦ by
    simp only [primalInCycleFlow, TauCeti.excessAt_add, TauCeti.excessAt_single]; abel

/-- **Existence of a feasible primal circulation in $D^*$.** In any weakly connected digraph `Q` on
at least two nodes, every pair of nonnegative node weights $(w_{\mathrm{o}}, w_{\mathrm{i}})$ over
an ordered additive commutative group `K` (including `ℤ` and `ℝ`) admits a primal feasible
circulation `xStar`. -/
theorem exists_isPrimalCirculation {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V)
    {w_o w_i : V → K} (ho : 0 ≤ w_o) (hi : 0 ≤ w_i) :
    ∃ xStar : TauCeti.Assignment (StarHom Q) K, IsPrimalCirculation Q w_o w_i xStar := by
  classical
  have hex : ∀ v : V, ∃ u : V, Nonempty (TauCeti.ResidualHom Q v u) := fun v ↦ by
    rcases exists_incident_arc_of_isWeaklyConnected hconn hcard v with ⟨u, ⟨e⟩⟩ | ⟨u, ⟨e⟩⟩
    exacts [⟨u, ⟨.inl e⟩⟩, ⟨u, ⟨.inr e⟩⟩]
  choose u_of hu_of using hex
  let a_of (v : V) : TauCeti.ResidualHom Q v (u_of v) := (hu_of v).some
  let term (v : V) : TauCeti.Assignment (StarHom Q) K :=
    primalOutCycleFlow (a_of v) (w_o v) + primalInCycleFlow (a_of v) (w_i v)
  have hterm_nonneg : ∀ v : V, 0 ≤ term v := fun v ↦
    add_nonneg
      (add_nonneg (add_nonneg (single_nonneg _ (ho v)) (single_nonneg _ (ho v)))
        (single_nonneg _ (ho v)))
      (add_nonneg (add_nonneg (single_nonneg _ (hi v)) (single_nonneg _ (hi v)))
        (single_nonneg _ (hi v)))
  refine ⟨∑ v : V, term v, ?_, fun p q a ↦ ?_⟩
  · rw [TauCeti.isCirculation_iff_mem_ker]
    exact sum_mem fun v _ ↦ (TauCeti.isCirculation_iff_mem_ker (term v)).mp
      ((isCirculation_primalOutCycleFlow _ _).add (isCirculation_primalInCycleFlow _ _))
  · have hsum_app : (∑ v : V, term v) a = ∑ v : V, term v a := by
      have : ∀ (s : Finset V), (∑ v ∈ s, term v) a = ∑ v ∈ s, term v a := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih =>
          rw [sum_insert hx, sum_insert hx]
          change term x a + (∑ v ∈ s, term v) a = term x a + ∑ v ∈ s, term v a; rw [ih]
      exact this univ
    rw [hsum_app]; cases a with
    | vertOut v₀ =>
      let e₀ : StarHom Q (.mid v₀) (.outCopy v₀) := .vertOut v₀
      refine le_trans ?_ (single_le_sum (fun v _ ↦ hterm_nonneg v _ _ e₀) (mem_univ v₀))
      have h1 : TauCeti.Assignment.single e₀ (w_o v₀) e₀ = w_o v₀ :=
        TauCeti.Assignment.single_apply_self _ _
      have hle1 : TauCeti.Assignment.single e₀ (w_o v₀) e₀ ≤
          primalOutCycleFlow (a_of v₀) (w_o v₀) e₀ := by
        simp only [primalOutCycleFlow, Pi.add_apply]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (single_nonneg _ (ho v₀) _ _ _))
          (single_nonneg _ (ho v₀) _ _ _)
      exact (starLower_vertOut w_o w_i v₀).trans_le ((h1.symm.trans_le hle1).trans
        (le_add_of_nonneg_right (add_nonneg
          (add_nonneg (single_nonneg _ (hi v₀) _ _ _) (single_nonneg _ (hi v₀) _ _ _))
          (single_nonneg _ (hi v₀) _ _ _))))
    | vertIn v₀ =>
      let e₀ : StarHom Q (.inCopy v₀) (.mid v₀) := .vertIn v₀
      refine le_trans ?_ (single_le_sum (fun v _ ↦ hterm_nonneg v _ _ e₀) (mem_univ v₀))
      have h1 : TauCeti.Assignment.single e₀ (w_i v₀) e₀ = w_i v₀ :=
        TauCeti.Assignment.single_apply_self _ _
      have hle1 : TauCeti.Assignment.single e₀ (w_i v₀) e₀ ≤
          primalInCycleFlow (a_of v₀) (w_i v₀) e₀ := by
        simp only [primalInCycleFlow, Pi.add_apply]
        exact le_add_of_nonneg_left
          (add_nonneg (single_nonneg _ (hi v₀) _ _ _) (single_nonneg _ (hi v₀) _ _ _))
      exact (starLower_vertIn w_o w_i v₀).trans_le ((h1.symm.trans_le hle1).trans
        (le_add_of_nonneg_left (add_nonneg
          (add_nonneg (single_nonneg _ (ho v₀) _ _ _) (single_nonneg _ (ho v₀) _ _ _))
          (single_nonneg _ (ho v₀) _ _ _))))
    | midArc _ | toIn _ | fromOut _ => exact sum_nonneg fun v _ ↦ hterm_nonneg v _ _ _

/-- Dual solution predicate $(\pi^*, y^*) \in R_{\mathrm{du}}$ on $D^*$:
$\Delta_{\pi^*}(a) + y^*(a) = c^*(a)$ on every arc $a \in A^*$ and $y^* \ge 0$. -/
def IsDualSolution {V K : Type*} (Q : V → V → Type*) [AddCommGroup K] [One K] [LE K]
    (πStar : StarNode V → K) (yStar : TauCeti.Assignment (StarHom Q) K) : Prop :=
  (∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q), (πStar q - πStar p) + yStar a = starCost Q K a) ∧
    0 ≤ yStar
theorem isDualSolution_def {V K : Type*} (Q : V → V → Type*) [AddCommGroup K] [One K] [LE K]
    (πStar : StarNode V → K) (yStar : TauCeti.Assignment (StarHom Q) K) :
    IsDualSolution Q πStar yStar =
      ((∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q),
          (πStar q - πStar p) + yStar a = starCost Q K a) ∧ 0 ≤ yStar) := rfl
@[simp, grind =] theorem isDualSolution_iff {V K : Type*} {Q : V → V → Type*} [AddCommGroup K]
    [One K] [LE K] {πStar : StarNode V → K} {yStar : TauCeti.Assignment (StarHom Q) K} :
    IsDualSolution Q πStar yStar ↔
      (∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q),
        (πStar q - πStar p) + yStar a = starCost Q K a) ∧ 0 ≤ yStar := Iff.rfl
/-- Matrix-vector characterization of `IsDualSolution` via `starIncMatrix Q K *ᵥ πStar + y^* = c^*`.
-/
theorem isDualSolution_iff_starIncMatrix {V K : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [Ring K] [LE K] (πStar : StarNode V → K)
    (yStar : TauCeti.Assignment (StarHom Q) K) :
    IsDualSolution Q πStar yStar ↔
      starIncMatrix Q K *ᵥ πStar + (fun e : Arc (StarHom Q) ↦ yStar e.2.2) =
        (fun e : Arc (StarHom Q) ↦ starCost Q K e.2.2) ∧ 0 ≤ yStar := by
  rw [isDualSolution_iff]
  refine and_congr_left' ⟨fun h ↦ funext fun ⟨p, q, a⟩ ↦ ?_, fun h p q a ↦ ?_⟩
  · change (starIncMatrix Q K *ᵥ πStar) ⟨p, q, a⟩ + yStar a = starCost Q K a
    rw [starIncMatrix_mulVec_apply, h a]
  · simpa only [Pi.add_apply, starIncMatrix_mulVec_apply] using congrFun h ⟨p, q, a⟩
/-- On the vertical arc $v_{\mathrm{i}} v$, any dual solution satisfies
$y^*(v_{\mathrm{i}} v) = -\Delta_{\pi^*}(v_{\mathrm{i}} v) = \pi^*(v_{\mathrm{i}}) - \pi^*(v)$. -/
theorem yStar_vertIn_eq {V K : Type*} {Q : V → V → Type*} [AddCommGroup K] [One K] [LE K]
    {πStar : StarNode V → K} {yStar : TauCeti.Assignment (StarHom Q) K}
    (h : IsDualSolution Q πStar yStar) (v : V) :
    yStar (StarHom.vertIn v) = πStar (.inCopy v) - πStar (.mid v) := by
  have hv := h.1 (StarHom.vertIn v); rw [starCost_vertIn] at hv
  exact eq_of_sub_eq_zero (by rw [← hv]; abel)
/-- On the vertical arc $v v_{\mathrm{o}}$, any dual solution satisfies
$y^*(v v_{\mathrm{o}}) = -\Delta_{\pi^*}(v v_{\mathrm{o}}) = \pi^*(v) - \pi^*(v_{\mathrm{o}})$. -/
theorem yStar_vertOut_eq {V K : Type*} {Q : V → V → Type*} [AddCommGroup K] [One K] [LE K]
    {πStar : StarNode V → K} {yStar : TauCeti.Assignment (StarHom Q) K}
    (h : IsDualSolution Q πStar yStar) (v : V) :
    yStar (StarHom.vertOut v) = πStar (.mid v) - πStar (.outCopy v) := by
  have hv := h.1 (StarHom.vertOut v); rw [starCost_vertOut] at hv
  exact eq_of_sub_eq_zero (by rw [← hv]; abel)
/-- `IsDualSolution Q πStar yStar` holds iff $y^* = c^* - \Delta_{\pi^*}$ and $\pi^*$ is bounded
above by $c^*$ on every arc of $D^*$. -/
theorem isDualSolution_iff_eq_and_le {V K : Type*} {Q : V → V → Type*} [AddCommGroup K] [One K]
    [PartialOrder K] [IsOrderedAddMonoid K] {πStar : StarNode V → K}
    {yStar : TauCeti.Assignment (StarHom Q) K} :
    IsDualSolution Q πStar yStar ↔
      yStar = starCost Q K - TauCeti.potentialDiff πStar ∧
        ∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q), πStar q - πStar p ≤ starCost Q K a := by
  constructor
  · rintro ⟨heq, hnonneg⟩
    refine ⟨funext fun _ ↦ funext fun _ ↦ funext fun a ↦ eq_sub_of_add_eq' (heq a), fun p q a ↦ ?_⟩
    have h : 0 ≤ yStar a := hnonneg p q a; rw [eq_sub_of_add_eq' (heq a)] at h
    exact sub_nonneg.mp h
  · rintro ⟨rfl, hle⟩; refine ⟨fun p q a ↦ ?_, fun p q a ↦ sub_nonneg.mpr (hle a)⟩
    simp only [Pi.sub_apply, TauCeti.potentialDiff_apply]; abel
private lemma coe_le_starCost_withTop_iff {V K : Type*} {Q : V → V → Type*} [Zero K] [One K]
    [Preorder K] {x : K} {p q : StarNode V} (a : StarHom Q p q) :
    (↑x : WithTop K) ≤ starCost Q (WithTop K) a ↔ x ≤ starCost Q K a := by
  have hcoe : starCost Q (WithTop K) a = (↑(starCost Q K a) : WithTop K) := by
    rcases a with _ | _ | (_ | _) | (_ | _) | (_ | _) <;> rfl
  rw [hcoe, WithTop.coe_le_coe]
/-- Pairing $\pi^*$ with $y^* = c^* - \Delta_{\pi^*}$ lies in $R_{\mathrm{du}}$ iff $\pi^*$ is a
$c^*$-feasible potential (`IsUpperFeasiblePotential (starCost Q (WithTop K)) πStar`). -/
theorem isDualSolution_sub_potentialDiff_iff_isUpperFeasiblePotential {V K : Type*}
    {Q : V → V → Type*} [AddCommGroup K] [One K] [PartialOrder K] [IsOrderedAddMonoid K]
    (πStar : StarNode V → K) :
    IsDualSolution Q πStar (starCost Q K - TauCeti.potentialDiff πStar) ↔
      IsUpperFeasiblePotential (starCost Q (WithTop K)) πStar := by
  rw [isDualSolution_iff_eq_and_le, ← isFeasiblePotential_bot_iff, isFeasiblePotential_def]
  simp only [true_and, bot_le, coe_le_starCost_withTop_iff]
/-- The polyhedron of $c^*$-feasible potentials is the projection of $R_{\mathrm{du}}$ onto
$\pi^*$. -/
theorem exists_isDualSolution_iff_isUpperFeasiblePotential {V K : Type*} {Q : V → V → Type*}
    [AddCommGroup K] [One K] [PartialOrder K] [IsOrderedAddMonoid K] (πStar : StarNode V → K) :
    (∃ yStar : TauCeti.Assignment (StarHom Q) K, IsDualSolution Q πStar yStar) ↔
      IsUpperFeasiblePotential (starCost Q (WithTop K)) πStar :=
  ⟨fun ⟨_, hy⟩ ↦ (isDualSolution_sub_potentialDiff_iff_isUpperFeasiblePotential πStar).mp
    (isDualSolution_iff_eq_and_le.mp hy |>.1 ▸ hy),
   fun h ↦ ⟨_, (isDualSolution_sub_potentialDiff_iff_isUpperFeasiblePotential πStar).mpr h⟩⟩
/-- Translating $\pi^*$ by a constant preserves `IsDualSolution` with the same slack $y^*$. -/
theorem IsDualSolution.add_const {V K : Type*} {Q : V → V → Type*} [AddCommGroup K] [One K] [LE K]
    {πStar : StarNode V → K} {yStar : TauCeti.Assignment (StarHom Q) K}
    (h : IsDualSolution Q πStar yStar) (c : K) :
    IsDualSolution Q (fun p ↦ πStar p + c) yStar :=
  ⟨fun _ _ a ↦ by simpa only [add_sub_add_right_eq_sub] using h.1 a, h.2⟩
/-- Dual objective weight $M(\pi^*) = \sum_{v \in V} \bigl(w_{\mathrm{o}}(v)(\pi^*(v) -
\pi^*(v_{\mathrm{o}})) + w_{\mathrm{i}}(v)(\pi^*(v_{\mathrm{i}}) - \pi^*(v))\bigr)$ of a potential
$\pi^*$ on $D^*$. -/
def starPotentialWeight {V K : Type*} [Fintype V] [Ring K]
    (w_o w_i : V → K) (πStar : StarNode V → K) : K :=
  ∑ v : V, (w_o v * (πStar (.mid v) - πStar (.outCopy v)) +
    w_i v * (πStar (.inCopy v) - πStar (.mid v)))
theorem starPotentialWeight_def {V K : Type*} [Fintype V] [Ring K]
    (w_o w_i : V → K) (πStar : StarNode V → K) :
    starPotentialWeight w_o w_i πStar =
      ∑ v : V, (w_o v * (πStar (.mid v) - πStar (.outCopy v)) +
        w_i v * (πStar (.inCopy v) - πStar (.mid v))) := rfl
/-- Translating $\pi^*$ by a constant leaves $M(\pi^*)$ invariant. -/
theorem starPotentialWeight_add_const {V K : Type*} [Fintype V] [Ring K]
    (w_o w_i : V → K) (πStar : StarNode V → K) (c : K) :
    starPotentialWeight w_o w_i (fun p ↦ πStar p + c) = starPotentialWeight w_o w_i πStar := by
  simp only [starPotentialWeight_def, add_sub_add_right_eq_sub]
/-- For any dual solution $(\pi^*, y^*) \in R_{\mathrm{du}}$, the dual objective $f^* y^*$ equals
$M(\pi^*)$. -/
theorem assignmentCost_starLower_eq_starPotentialWeight {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [CommRing K] [LE K] (w_o w_i : V → K)
    {πStar : StarNode V → K} {yStar : TauCeti.Assignment (StarHom Q) K}
    (h : IsDualSolution Q πStar yStar) :
    TauCeti.assignmentCost (starLower (Q := Q) w_o w_i) yStar =
      starPotentialWeight w_o w_i πStar := by
  rw [assignmentCost_starHom, starPotentialWeight_def, sum_add_distrib]
  simp only [starLower_fromOut, starLower_midArc, starLower_toIn, starLower_vertOut,
    starLower_vertIn, smul_eq_mul, mul_zero, sum_const_zero, zero_add, add_zero]; congr 1
  · exact sum_congr rfl fun v _ ↦ by rw [yStar_vertOut_eq h v, mul_comm]
  · exact sum_congr rfl fun v _ ↦ by rw [yStar_vertIn_eq h v, mul_comm]
/-- **Weak linear programming duality on $D^*$.** Over any ordered commutative ring `K`, for any
primal circulation $x^* \in R_{\mathrm{pr}}$ and dual solution $(\pi^*, y^*) \in R_{\mathrm{du}}$,
$M(\pi^*) \le c^* x^*$. -/
theorem starPotentialWeight_le_assignmentCost_starCost {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {w_o w_i : V → K} {xStar : TauCeti.Assignment (StarHom Q) K}
    {πStar : StarNode V → K} {yStar : TauCeti.Assignment (StarHom Q) K}
    (hx : IsPrimalCirculation Q w_o w_i xStar) (hy : IsDualSolution Q πStar yStar) :
    starPotentialWeight w_o w_i πStar ≤ TauCeti.assignmentCost (starCost Q K) xStar := by
  rw [← assignmentCost_starLower_eq_starPotentialWeight w_o w_i hy]
  have hsym : TauCeti.assignmentCost (starLower (Q := Q) w_o w_i) yStar =
      TauCeti.assignmentCost yStar (starLower (Q := Q) w_o w_i) := by
    simp only [TauCeti.assignmentCost_def, smul_eq_mul, mul_comm]
  have hmono : TauCeti.assignmentCost yStar (starLower (Q := Q) w_o w_i) ≤
      TauCeti.assignmentCost yStar xStar := by
    simp only [TauCeti.assignmentCost_def, smul_eq_mul]
    exact sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_right (hx.2 p q a) (hy.2 p q a)
  calc
    TauCeti.assignmentCost (starLower (Q := Q) w_o w_i) yStar
        ≤ TauCeti.assignmentCost yStar xStar := hsym.trans_le hmono
    _ = TauCeti.assignmentCost (starCost Q K) xStar := by
        rw [(isDualSolution_iff_eq_and_le.mp hy).1, TauCeti.assignmentCost_sub_left,
          hx.1.assignmentCost_potentialDiff_eq_zero πStar, sub_zero]
end AuxiliaryDigraph

/-! ### From integral dual potentials in $D^*$ to source-sink pairs in $D$ -/

section DualToSoSi
/-- For any integral dual solution $(\pi^*, y^*) \in R_{\mathrm{du}}$, the middle-layer restriction
$v \mapsto \pi^*(v)$ is small-dropping on `Q`. -/
theorem isSmallDropping_mid_of_isDualSolution {V : Type*} {Q : V → V → Type*}
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (h : IsDualSolution Q πStar yStar) :
    IsSmallDropping Q (fun v ↦ πStar (.mid v)) := by
  rw [isSmallDropping_iff_bounds]; intro u v e
  have hle := (isDualSolution_iff_eq_and_le.mp h).2
  have h1 : πStar (.mid v) - πStar (.mid u) ≤ 1 := hle (.midArc (.inl e))
  have h2 : πStar (.mid u) - πStar (.mid v) ≤ 0 := hle (.midArc (.inr e)); omega
/-- In a weakly connected digraph `Q` on at least two nodes, every integral dual solution
$(\pi^*, y^*)$ satisfies $y^*(v_{\mathrm{i}} v) + y^*(v v_{\mathrm{o}}) \in \{0, 1\}$ at every node
$v \in V$. -/
theorem yStar_vert_sum_eq_zero_or_one {V : Type*} [Fintype V] {Q : V → V → Type*}
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (h : IsDualSolution Q πStar yStar) (v : V) :
    yStar (StarHom.vertIn v) + yStar (StarHom.vertOut v) = 0 ∨
      yStar (StarHom.vertIn v) + yStar (StarHom.vertOut v) = 1 := by
  have hin_nonneg : 0 ≤ yStar (StarHom.vertIn v) := h.2 _ _ (.vertIn v)
  have hout_nonneg : 0 ≤ yStar (StarHom.vertOut v) := h.2 _ _ (.vertOut v)
  have hsum_eq : yStar (StarHom.vertIn v) + yStar (StarHom.vertOut v) =
      πStar (.inCopy v) - πStar (.outCopy v) := by
    rw [yStar_vertIn_eq h v, yStar_vertOut_eq h v]; ring
  have hle := (isDualSolution_iff_eq_and_le.mp h).2
  rcases exists_incident_arc_of_isWeaklyConnected hconn hcard v with ⟨u, ⟨e⟩⟩ | ⟨u, ⟨e⟩⟩
  · have h1 : πStar (.inCopy v) - πStar (.mid u) ≤ 0 := hle (.toIn (.inr e))
    have h2 : πStar (.mid u) - πStar (.outCopy v) ≤ 1 := hle (.fromOut (.inl e)); omega
  · have h1 : πStar (.inCopy v) - πStar (.mid u) ≤ 1 := hle (.toIn (.inl e))
    have h2 : πStar (.mid u) - πStar (.outCopy v) ≤ 0 := hle (.fromOut (.inr e)); omega
/-- Under weak connectivity and $|V| \ge 2$, $y^*(v_{\mathrm{i}} v) \in \{0, 1\}$. -/
theorem yStar_vertIn_eq_zero_or_one {V : Type*} [Fintype V] {Q : V → V → Type*}
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (h : IsDualSolution Q πStar yStar) (v : V) :
    yStar (StarHom.vertIn v) = 0 ∨ yStar (StarHom.vertIn v) = 1 := by
  have := yStar_vert_sum_eq_zero_or_one hconn hcard h v
  have : 0 ≤ yStar (.vertIn v) := h.2 _ _ (.vertIn v)
  have : 0 ≤ yStar (.vertOut v) := h.2 _ _ (.vertOut v); omega
/-- Under weak connectivity and $|V| \ge 2$, $y^*(v v_{\mathrm{o}}) \in \{0, 1\}$. -/
theorem yStar_vertOut_eq_zero_or_one {V : Type*} [Fintype V] {Q : V → V → Type*}
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (h : IsDualSolution Q πStar yStar) (v : V) :
    yStar (StarHom.vertOut v) = 0 ∨ yStar (StarHom.vertOut v) = 1 := by
  have := yStar_vert_sum_eq_zero_or_one hconn hcard h v
  have : 0 ≤ yStar (.vertIn v) := h.2 _ _ (.vertIn v)
  have : 0 ≤ yStar (.vertOut v) := h.2 _ _ (.vertOut v); omega
/-- Candidate source subset $Y_{\mathrm{o}} = \{v \in V : y^*(v v_{\mathrm{o}}) = 1\}$ extracted
from an integral dual slack $y^*$. -/
def soSiOutOfDual {V : Type*} [Fintype V] {Q : V → V → Type*}
    (yStar : TauCeti.Assignment (StarHom Q) ℤ) : Finset V :=
  univ.filter fun v ↦ yStar (StarHom.vertOut v) = 1
theorem soSiOutOfDual_def {V : Type*} [Fintype V] {Q : V → V → Type*}
    (yStar : TauCeti.Assignment (StarHom Q) ℤ) :
    soSiOutOfDual yStar = univ.filter fun v ↦ yStar (StarHom.vertOut v) = 1 := rfl
@[simp, grind =] theorem mem_soSiOutOfDual_iff {V : Type*} [Fintype V] {Q : V → V → Type*}
    {yStar : TauCeti.Assignment (StarHom Q) ℤ} {v : V} :
    v ∈ soSiOutOfDual yStar ↔ yStar (StarHom.vertOut v) = 1 := by simp [soSiOutOfDual]
/-- Candidate sink subset $Y_{\mathrm{i}} = \{v \in V : y^*(v_{\mathrm{i}} v) = 1\}$ extracted from
an integral dual slack $y^*$. -/
def soSiInOfDual {V : Type*} [Fintype V] {Q : V → V → Type*}
    (yStar : TauCeti.Assignment (StarHom Q) ℤ) : Finset V :=
  univ.filter fun v ↦ yStar (StarHom.vertIn v) = 1
theorem soSiInOfDual_def {V : Type*} [Fintype V] {Q : V → V → Type*}
    (yStar : TauCeti.Assignment (StarHom Q) ℤ) :
    soSiInOfDual yStar = univ.filter fun v ↦ yStar (StarHom.vertIn v) = 1 := rfl
@[simp, grind =] theorem mem_soSiInOfDual_iff {V : Type*} [Fintype V] {Q : V → V → Type*}
    {yStar : TauCeti.Assignment (StarHom Q) ℤ} {v : V} :
    v ∈ soSiInOfDual yStar ↔ yStar (StarHom.vertIn v) = 1 := by simp [soSiInOfDual]
/-- Under weak connectivity and $|V| \ge 2$, the extracted subsets
$(Y_{\mathrm{o}}, Y_{\mathrm{i}})$ of an integral dual solution form a source-sink pair in `Q`. -/
theorem isSoSiPair_soSiOfDual {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (hdual : IsDualSolution Q πStar yStar) :
    IsSoSiPair Q (soSiOutOfDual yStar) (soSiInOfDual yStar) := by
  have hdisj : Disjoint (soSiOutOfDual yStar) (soSiInOfDual yStar) := by
    rw [Finset.disjoint_left]; intro v hvo hvi
    rw [mem_soSiOutOfDual_iff] at hvo; rw [mem_soSiInOfDual_iff] at hvi
    have := yStar_vert_sum_eq_zero_or_one hconn hcard hdual v; omega
  rw [isSoSiPair_iff_exists_smallDropping Q hdisj]
  have hdrop := isSmallDropping_mid_of_isDualSolution hdual
  have hle := (isDualSolution_iff_eq_and_le.mp hdual).2
  refine ⟨fun v ↦ πStar (.mid v), hdrop, fun s t e hinc ↦ ?_, fun s t e hcor ↦ ?_⟩
  · have hbounds := (isSmallDropping_iff_bounds.mp hdrop) e; dsimp only at hbounds ⊢
    rcases hinc with ht_o | hs_i
    · have hyt : πStar (.mid t) - πStar (.outCopy t) = 1 :=
        (yStar_vertOut_eq hdual t).symm.trans (mem_soSiOutOfDual_iff.mp ht_o)
      have h1 : πStar (.mid s) - πStar (.outCopy t) ≤ 0 := hle (.fromOut (.inr e)); omega
    · have hys : πStar (.inCopy s) - πStar (.mid s) = 1 :=
        (yStar_vertIn_eq hdual s).symm.trans (mem_soSiInOfDual_iff.mp hs_i)
      have h1 : πStar (.inCopy s) - πStar (.mid t) ≤ 0 := hle (.toIn (.inr e)); omega
  · have hbounds := (isSmallDropping_iff_bounds.mp hdrop) e; dsimp only at hbounds ⊢
    rcases hcor with hs_o | ht_i
    · have hys : πStar (.mid s) - πStar (.outCopy s) = 1 :=
        (yStar_vertOut_eq hdual s).symm.trans (mem_soSiOutOfDual_iff.mp hs_o)
      have h1 : πStar (.mid t) - πStar (.outCopy s) ≤ 1 := hle (.fromOut (.inl e)); omega
    · have hyt : πStar (.inCopy t) - πStar (.mid t) = 1 :=
        (yStar_vertIn_eq hdual t).symm.trans (mem_soSiInOfDual_iff.mp ht_i)
      have h1 : πStar (.inCopy t) - πStar (.mid s) ≤ 1 := hle (.toIn (.inl e)); omega
/-- Under weak connectivity and $|V| \ge 2$, the $(w_{\mathrm{o}}, w_{\mathrm{i}})$-weight of
`(soSiOutOfDual yStar, soSiInOfDual yStar)` over any ring `K` equals $M(\pi^*)$. -/
theorem setWeight_soSiOfDual_eq_starPotentialWeight {V K : Type*} [Fintype V]
    {Q : V → V → Type*} [Ring K] (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (hdual : IsDualSolution Q πStar yStar) (w_o w_i : V → K) :
    setWeight w_o (soSiOutOfDual yStar) + setWeight w_i (soSiInOfDual yStar) =
      starPotentialWeight w_o w_i (fun p ↦ (πStar p : K)) := by
  rw [setWeight_def, setWeight_def, soSiOutOfDual_def, soSiInOfDual_def, sum_filter, sum_filter,
    starPotentialWeight_def, sum_add_distrib]; congr 1
  · refine sum_congr rfl fun v _ ↦ ?_
    have hvo := yStar_vertOut_eq hdual v
    rcases yStar_vertOut_eq_zero_or_one hconn hcard hdual v with h0 | h1
    · have hc : (πStar (.mid v) : K) - (πStar (.outCopy v) : K) = 0 := by
        rw [← Int.cast_sub, ← hvo, h0, Int.cast_zero]
      simp [h0, hc]
    · have hc : (πStar (.mid v) : K) - (πStar (.outCopy v) : K) = 1 := by
        rw [← Int.cast_sub, ← hvo, h1, Int.cast_one]
      simp [h1, hc]
  · refine sum_congr rfl fun v _ ↦ ?_
    have hvi := yStar_vertIn_eq hdual v
    rcases yStar_vertIn_eq_zero_or_one hconn hcard hdual v with h0 | h1
    · have hc : (πStar (.inCopy v) : K) - (πStar (.mid v) : K) = 0 := by
        rw [← Int.cast_sub, ← hvi, h0, Int.cast_zero]
      simp [h0, hc]
    · have hc : (πStar (.inCopy v) : K) - (πStar (.mid v) : K) = 1 := by
        rw [← Int.cast_sub, ← hvi, h1, Int.cast_one]
      simp [h1, hc]
/-- **Extraction of a source-sink pair of weight $M(\pi^*)$ from an integral dual solution.** In a
weakly connected digraph `Q` on at least two nodes, for every integral dual solution
$(\pi^*, y^*) \in R_{\mathrm{du}}$ and weight pair $(w_{\mathrm{o}}, w_{\mathrm{i}})$ over a ring
`K`, `(soSiOutOfDual yStar, soSiInOfDual yStar)` is a source-sink pair with
$\widetilde{w}_{\mathrm{o}}(Y_{\mathrm{o}}) + \widetilde{w}_{\mathrm{i}}(Y_{\mathrm{i}}) =
M(\pi^*)$. -/
theorem isSoSiPair_of_int_isDualSolution {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] [Ring K]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (hdual : IsDualSolution Q πStar yStar) (w_o w_i : V → K) :
    IsSoSiPair Q (soSiOutOfDual yStar) (soSiInOfDual yStar) ∧
      setWeight w_o (soSiOutOfDual yStar) + setWeight w_i (soSiInOfDual yStar) =
        starPotentialWeight w_o w_i (fun p ↦ (πStar p : K)) :=
  ⟨isSoSiPair_soSiOfDual hconn hcard hdual,
   setWeight_soSiOfDual_eq_starPotentialWeight hconn hcard hdual w_o w_i⟩
end DualToSoSi

/-! ### From primal circulations in $D^*$ to circular covers and unrerouted counterexample -/

section PrimalToCover
/-- Reroutes all middle-layer flow on $u v \in \overleftrightarrow{A}$ through the two-arc detours
$u \to v_{\mathrm{i}} \to v$ in $D^*$, zeroing every `StarHom.midArc` value while preserving
circulation conservation, $f^*$-feasibility, $c^*$-cost, and integrality. -/
def reroutePrimalCirculation {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [AddCommMonoid K]
    (zStar : TauCeti.Assignment (StarHom Q) K) : TauCeti.Assignment (StarHom Q) K :=
  fun _ _ a ↦ match a with
    | .vertIn v =>
        zStar (.vertIn v) + ∑ u : V, ∑ b : TauCeti.ResidualHom Q u v, zStar (.midArc b)
    | .vertOut v => zStar (.vertOut v) | .midArc _ => 0
    | .toIn b => zStar (.toIn b) + zStar (.midArc b) | .fromOut b => zStar (.fromOut b)
theorem reroutePrimalCirculation_def {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [AddCommMonoid K] (zStar : TauCeti.Assignment (StarHom Q) K) :
    reroutePrimalCirculation zStar = fun _ _ a ↦ match a with
      | .vertIn v =>
          zStar (.vertIn v) + ∑ u : V, ∑ b : TauCeti.ResidualHom Q u v, zStar (.midArc b)
      | .vertOut v => zStar (.vertOut v) | .midArc _ => 0
      | .toIn b => zStar (.toIn b) + zStar (.midArc b) | .fromOut b => zStar (.fromOut b) := rfl
@[simp, grind =] theorem reroute_vertIn {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [AddCommMonoid K] (zStar : TauCeti.Assignment (StarHom Q) K) (v : V) :
    reroutePrimalCirculation zStar (.vertIn v) =
      zStar (.vertIn v) + ∑ u : V, ∑ b : TauCeti.ResidualHom Q u v, zStar (.midArc b) := rfl
@[simp, grind =] theorem reroute_vertOut {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [AddCommMonoid K] (zStar : TauCeti.Assignment (StarHom Q) K) (v : V) :
    reroutePrimalCirculation zStar (.vertOut v) = zStar (.vertOut v) := rfl
@[simp, grind =] theorem reroute_midArc_eq_zero {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [AddCommMonoid K] (zStar : TauCeti.Assignment (StarHom Q) K)
    {u v : V} (a : TauCeti.ResidualHom Q u v) :
    reroutePrimalCirculation zStar (.midArc a) = 0 := rfl
@[simp, grind =] theorem reroute_toIn {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [AddCommMonoid K] (zStar : TauCeti.Assignment (StarHom Q) K)
    {u v : V} (a : TauCeti.ResidualHom Q u v) :
    reroutePrimalCirculation zStar (.toIn a) = zStar (.toIn a) + zStar (.midArc a) := rfl
@[simp, grind =] theorem reroute_fromOut {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [AddCommMonoid K] (zStar : TauCeti.Assignment (StarHom Q) K)
    {u v : V} (a : TauCeti.ResidualHom Q u v) :
    reroutePrimalCirculation zStar (.fromOut a) = zStar (.fromOut a) := rfl
/-- Rerouting preserves flow conservation on $D^*$. -/
theorem IsCirculation.reroutePrimalCirculation {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [AddCommGroup K]
    {zStar : TauCeti.Assignment (StarHom Q) K} (hz : TauCeti.IsCirculation zStar) :
    TauCeti.IsCirculation (Papers.arxiv_2307_03285.reroutePrimalCirculation zStar) := by
  rw [isCirculation_iff_inWeightNode_eq_outWeightNode] at hz ⊢
  intro p; cases p with
  | outCopy v =>
    simpa only [inWeightNode_starHom_outCopy, outWeightNode_starHom_outCopy, reroute_vertOut,
      reroute_fromOut] using hz (.outCopy v)
  | inCopy v =>
    have hzv := hz (.inCopy v)
    rw [inWeightNode_starHom_inCopy, outWeightNode_starHom_inCopy] at hzv ⊢
    simp only [reroute_toIn, reroute_vertIn, sum_add_distrib, hzv]
  | mid v =>
    have hzv := hz (.mid v)
    rw [inWeightNode_starHom_mid, outWeightNode_starHom_mid] at hzv ⊢
    simp only [reroute_fromOut, reroute_midArc_eq_zero, reroute_vertIn, reroute_vertOut,
      reroute_toIn, sum_const_zero, add_zero, sum_add_distrib]
    abel_nf at hzv ⊢; exact hzv
/-- Rerouting preserves `IsPrimalCirculation`. -/
theorem isPrimalCirculation_reroute {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {w_o w_i : V → K} {zStar : TauCeti.Assignment (StarHom Q) K}
    (hz : IsPrimalCirculation Q w_o w_i zStar) :
    IsPrimalCirculation Q w_o w_i (reroutePrimalCirculation zStar) := by
  refine ⟨IsCirculation.reroutePrimalCirculation hz.1, fun p q a ↦ ?_⟩
  cases a with
  | vertIn v =>
    exact (hz.2 _ _ (.vertIn v)).trans (le_add_of_nonneg_right
      (sum_nonneg fun u _ ↦ sum_nonneg fun b _ ↦ hz.2 _ _ (.midArc b)))
  | vertOut v => exact hz.2 _ _ (.vertOut v) | midArc _ => exact le_rfl
  | toIn b => exact add_nonneg (hz.2 _ _ (.toIn b)) (hz.2 _ _ (.midArc b))
  | fromOut b => exact hz.2 _ _ (.fromOut b)
/-- Rerouting preserves total $c^*$-cost. -/
@[simp, grind =] theorem assignmentCost_starCost_reroute {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [Semiring K]
    (zStar : TauCeti.Assignment (StarHom Q) K) :
    TauCeti.assignmentCost (starCost Q K) (reroutePrimalCirculation zStar) =
      TauCeti.assignmentCost (starCost Q K) zStar := by
  rw [assignmentCost_starCost_eq, assignmentCost_starCost_eq]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun e _ ↦ ?_
  simp only [reroute_fromOut, reroute_midArc_eq_zero, reroute_toIn, add_zero]; ac_rfl
/-- Rerouting preserves membership in any additive submonoid (in particular `Set.range Int.cast`).
-/
theorem reroutePrimalCirculation_mem {V K S : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [AddCommMonoid K] [SetLike S K] [AddSubmonoidClass S K] {H : S}
    {zStar : TauCeti.Assignment (StarHom Q) K}
    (hz : ∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q), zStar a ∈ H) {p q : StarNode V}
    (a : StarHom Q p q) : reroutePrimalCirculation zStar a ∈ H := by
  cases a with
  | vertIn _ => exact add_mem (hz _) (sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ hz _)
  | vertOut _ | fromOut _ => exact hz _ | midArc _ => exact zero_mem H
  | toIn _ => exact add_mem (hz _) (hz _)
/-- Rerouting preserves integer-valuedness in `Set.range (Int.cast : ℤ → K)`. -/
theorem reroutePrimalCirculation_mem_range_intCast {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [Ring K] {zStar : TauCeti.Assignment (StarHom Q) K}
    (hz : ∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q), zStar a ∈ Set.range (Int.cast : ℤ → K))
    {p q : StarNode V} (a : StarHom Q p q) :
    reroutePrimalCirculation zStar a ∈ Set.range (Int.cast : ℤ → K) := by
  have hmem : ∀ ⦃p q⦄ (b : StarHom Q p q), zStar b ∈ AddMonoidHom.mrange (Int.castAddHom K) := hz
  exact reroutePrimalCirculation_mem hmem a
/-- Raw projection $(z_{\mathrm{o}}, z_{\mathrm{i}})$ assigning $z_{\mathrm{o}}(u v) =
z^*(u_{\mathrm{o}} v)$ and $z_{\mathrm{i}}(u v) = z^*(u v_{\mathrm{i}})$ on
$\overleftrightarrow{A}$. -/
def rawCoverOfPrimal {V K : Type*} {Q : V → V → Type*}
    (zStar : TauCeti.Assignment (StarHom Q) K) :
    TauCeti.Assignment (TauCeti.ResidualHom Q) K ×
      TauCeti.Assignment (TauCeti.ResidualHom Q) K :=
  (fun _ _ a ↦ zStar (.fromOut a), fun _ _ a ↦ zStar (.toIn a))
theorem rawCoverOfPrimal_def {V K : Type*} {Q : V → V → Type*}
    (zStar : TauCeti.Assignment (StarHom Q) K) :
    rawCoverOfPrimal zStar = (fun _ _ a ↦ zStar (.fromOut a), fun _ _ a ↦ zStar (.toIn a)) := rfl
@[simp, grind =] theorem rawCoverOfPrimal_fst_apply {V K : Type*} {Q : V → V → Type*}
    (zStar : TauCeti.Assignment (StarHom Q) K) {u v : V} (a : TauCeti.ResidualHom Q u v) :
    (rawCoverOfPrimal zStar).1 a = zStar (.fromOut a) := rfl
@[simp, grind =] theorem rawCoverOfPrimal_snd_apply {V K : Type*} {Q : V → V → Type*}
    (zStar : TauCeti.Assignment (StarHom Q) K) {u v : V} (a : TauCeti.ResidualHom Q u v) :
    (rawCoverOfPrimal zStar).2 a = zStar (.toIn a) := rfl
/-- Rerouted (absorbed) projection $(z_{\mathrm{o}}, z_{\mathrm{i}})$ assigning
$z_{\mathrm{o}}(u v) = z^*(u_{\mathrm{o}} v)$ and
$z_{\mathrm{i}}(u v) = z^*(u v_{\mathrm{i}}) + z^*(u v)$ on $\overleftrightarrow{A}$. -/
def absorbedCoverOfPrimal {V K : Type*} {Q : V → V → Type*} [Add K]
    (zStar : TauCeti.Assignment (StarHom Q) K) :
    TauCeti.Assignment (TauCeti.ResidualHom Q) K ×
      TauCeti.Assignment (TauCeti.ResidualHom Q) K :=
  (fun _ _ a ↦ zStar (.fromOut a), fun _ _ a ↦ zStar (.toIn a) + zStar (.midArc a))
theorem absorbedCoverOfPrimal_def {V K : Type*} {Q : V → V → Type*} [Add K]
    (zStar : TauCeti.Assignment (StarHom Q) K) :
    absorbedCoverOfPrimal zStar =
      (fun _ _ a ↦ zStar (.fromOut a), fun _ _ a ↦ zStar (.toIn a) + zStar (.midArc a)) := rfl
@[simp, grind =] theorem absorbedCoverOfPrimal_fst_apply {V K : Type*} {Q : V → V → Type*} [Add K]
    (zStar : TauCeti.Assignment (StarHom Q) K) {u v : V} (a : TauCeti.ResidualHom Q u v) :
    (absorbedCoverOfPrimal zStar).1 a = zStar (.fromOut a) := rfl
@[simp, grind =] theorem absorbedCoverOfPrimal_snd_apply {V K : Type*} {Q : V → V → Type*} [Add K]
    (zStar : TauCeti.Assignment (StarHom Q) K) {u v : V} (a : TauCeti.ResidualHom Q u v) :
    (absorbedCoverOfPrimal zStar).2 a = zStar (.toIn a) + zStar (.midArc a) := rfl
/-- Applying `rawCoverOfPrimal` after `reroutePrimalCirculation` coincides with
`absorbedCoverOfPrimal`. -/
@[simp, grind =] theorem rawCoverOfPrimal_reroute {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [AddCommMonoid K] (zStar : TauCeti.Assignment (StarHom Q) K) :
    rawCoverOfPrimal (reroutePrimalCirculation zStar) = absorbedCoverOfPrimal zStar := rfl
/-- When `zStar` vanishes on all middle-layer arcs `StarHom.midArc a`, `rawCoverOfPrimal zStar` and
`absorbedCoverOfPrimal zStar` agree. -/
theorem rawCoverOfPrimal_eq_absorbedCoverOfPrimal_of_midArc_eq_zero {V K : Type*}
    {Q : V → V → Type*} [AddZeroClass K] {zStar : TauCeti.Assignment (StarHom Q) K}
    (hmid : ∀ ⦃u v : V⦄ (a : TauCeti.ResidualHom Q u v), zStar (.midArc a) = 0) :
    rawCoverOfPrimal zStar = absorbedCoverOfPrimal zStar := by
  ext <;> [rfl; simp [hmid]]
/-- Outgoing node weight of `(absorbedCoverOfPrimal zStar).1` at $u$ equals $z^*(u u_{\mathrm{o}})$
for any circulation $z^*$ on $D^*$. -/
theorem outWeightNode_absorbedCoverOfPrimal_fst {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [AddCommGroup K]
    {zStar : TauCeti.Assignment (StarHom Q) K} (hz : TauCeti.IsCirculation zStar) (u : V) :
    outWeightNode (absorbedCoverOfPrimal zStar).1 u = zStar (.vertOut u) := by
  have hu := (isCirculation_iff_inWeightNode_eq_outWeightNode zStar).mp hz (.outCopy u)
  rw [inWeightNode_starHom_outCopy, outWeightNode_starHom_outCopy] at hu; exact hu.symm
/-- Incoming node weight of `(absorbedCoverOfPrimal zStar).2` at $u$ equals
$z^*(u_{\mathrm{i}} u) + \sum_w \sum_a z^*(\mathrm{midArc}\,a)$ for any circulation $z^*$ on $D^*$.
-/
theorem inWeightNode_absorbedCoverOfPrimal_snd {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [AddCommGroup K]
    {zStar : TauCeti.Assignment (StarHom Q) K} (hz : TauCeti.IsCirculation zStar) (u : V) :
    inWeightNode (absorbedCoverOfPrimal zStar).2 u =
      zStar (.vertIn u) + ∑ w : V, ∑ a : TauCeti.ResidualHom Q w u, zStar (.midArc a) := by
  have hu := (isCirculation_iff_inWeightNode_eq_outWeightNode zStar).mp hz (.inCopy u)
  rw [inWeightNode_starHom_inCopy, outWeightNode_starHom_inCopy] at hu
  simp only [inWeightNode_def, absorbedCoverOfPrimal_snd_apply, sum_add_distrib, hu]
/-- **Projection of feasible circulations in $D^*$ to circular covers.** For every primal feasible
circulation $z^* \in R_{\mathrm{pr}}$, `absorbedCoverOfPrimal zStar` is a circular cover of
$(w_{\mathrm{o}}, w_{\mathrm{i}})$ in $\overleftrightarrow{D}$. -/
theorem isCircularCover_absorbedCoverOfPrimal {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {w_o w_i : V → K} {zStar : TauCeti.Assignment (StarHom Q) K}
    (hz : IsPrimalCirculation Q w_o w_i zStar) :
    IsCircularCover Q w_o w_i (absorbedCoverOfPrimal zStar).1
      (absorbedCoverOfPrimal zStar).2 := by
  refine ⟨fun u v a ↦ hz.2 _ _ (.fromOut a),
    fun u v a ↦ add_nonneg (hz.2 _ _ (.toIn a)) (hz.2 _ _ (.midArc a)),
    fun u ↦ (hz.2 _ _ (.vertOut u)).trans_eq (outWeightNode_absorbedCoverOfPrimal_fst hz.1 u).symm,
    fun u ↦ ?_, ?_⟩
  · rw [inWeightNode_absorbedCoverOfPrimal_snd hz.1 u]
    exact (hz.2 _ _ (.vertIn u)).trans (le_add_of_nonneg_right
      (sum_nonneg fun w _ ↦ sum_nonneg fun a _ ↦ hz.2 _ _ (.midArc a)))
  · rw [isCirculation_iff_inWeightNode_eq_outWeightNode]; intro v
    have hmid := (isCirculation_iff_inWeightNode_eq_outWeightNode zStar).mp hz.1 (.mid v)
    have hin := (isCirculation_iff_inWeightNode_eq_outWeightNode zStar).mp hz.1 (.inCopy v)
    have hout := (isCirculation_iff_inWeightNode_eq_outWeightNode zStar).mp hz.1 (.outCopy v)
    rw [inWeightNode_starHom_inCopy, outWeightNode_starHom_inCopy] at hin
    rw [inWeightNode_starHom_outCopy, outWeightNode_starHom_outCopy] at hout
    rw [inWeightNode_starHom_mid, outWeightNode_starHom_mid, ← hin, hout] at hmid
    simp only [inWeightNode_def, outWeightNode_def, Pi.add_apply, absorbedCoverOfPrimal_fst_apply,
      absorbedCoverOfPrimal_snd_apply, sum_add_distrib]
    abel_nf at hmid ⊢; exact hmid
/-- The $c$-cost of `absorbedCoverOfPrimal zStar` equals the $c^*$-cost of $z^*$. -/
theorem circularCoverCost_absorbedCoverOfPrimal {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [Semiring K]
    (zStar : TauCeti.Assignment (StarHom Q) K) :
    circularCoverCost (Q := Q) (absorbedCoverOfPrimal zStar).1 (absorbedCoverOfPrimal zStar).2 =
      TauCeti.assignmentCost (starCost Q K) zStar := by
  rw [circularCoverCost_def, TauCeti.assignmentCost_def, assignmentCost_starCost_eq]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  simp only [Fintype.sum_sum_type, arcCost_inl, arcCost_inr, smul_eq_mul, mul_one, mul_zero,
    sum_const_zero, add_zero, Pi.add_apply, absorbedCoverOfPrimal_fst_apply,
    absorbedCoverOfPrimal_snd_apply]
  exact sum_congr rfl fun _ _ ↦ by ac_rfl
/-- `absorbedCoverOfPrimal` preserves integer-valuedness in `Set.range (Int.cast : ℤ → K)`. -/
theorem absorbedCoverOfPrimal_mem_range_intCast {V K : Type*} {Q : V → V → Type*} [Ring K]
    {zStar : TauCeti.Assignment (StarHom Q) K}
    (hz : ∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q), zStar a ∈ Set.range (Int.cast : ℤ → K))
    {u v : V} (a : TauCeti.ResidualHom Q u v) :
    (absorbedCoverOfPrimal zStar).1 a ∈ Set.range (Int.cast : ℤ → K) ∧
      (absorbedCoverOfPrimal zStar).2 a ∈ Set.range (Int.cast : ℤ → K) := by
  refine ⟨hz (.fromOut a), ?_⟩
  obtain ⟨m, hm⟩ := hz (.toIn a); obtain ⟨n, hn⟩ := hz (.midArc a)
  exact ⟨m + n, by simp [hm, hn]⟩
/-- When all middle-layer arcs carry zero flow, `rawCoverOfPrimal zStar` is a circular cover of
`circularCoverCost` equal to `assignmentCost (starCost Q K) zStar`. -/
theorem isCircularCover_rawCoverOfPrimal_of_midArc_eq_zero {V K : Type*} [Fintype V]
    [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [Ring K] [PartialOrder K]
    [IsOrderedAddMonoid K] {w_o w_i : V → K} {zStar : TauCeti.Assignment (StarHom Q) K}
    (hz : IsPrimalCirculation Q w_o w_i zStar)
    (hmid : ∀ ⦃u v : V⦄ (a : TauCeti.ResidualHom Q u v), zStar (.midArc a) = 0) :
    IsCircularCover Q w_o w_i (rawCoverOfPrimal zStar).1 (rawCoverOfPrimal zStar).2 ∧
      circularCoverCost (Q := Q) (rawCoverOfPrimal zStar).1 (rawCoverOfPrimal zStar).2 =
        TauCeti.assignmentCost (starCost Q K) zStar := by
  rw [rawCoverOfPrimal_eq_absorbedCoverOfPrimal_of_midArc_eq_zero hmid]
  exact ⟨isCircularCover_absorbedCoverOfPrimal hz, circularCoverCost_absorbedCoverOfPrimal zStar⟩
end PrimalToCover

/-! ### Two-node counterexample to unrerouted raw projection on optimal primal circulations -/

section RawCoverCounterexample

/-- Connected loopless 2-node digraph on `Fin 2` with a single arc $0 \to 1$. -/
def twoNodeArcHom (u v : Fin 2) : Type := PLift (u = 0 ∧ v = 1)
instance instFintypeTwoNodeArcHom (u v : Fin 2) : Fintype (twoNodeArcHom u v) :=
  inferInstanceAs (Fintype (PLift (u = 0 ∧ v = 1)))
instance instDecidableEqTwoNodeArcHom (u v : Fin 2) : DecidableEq (twoNodeArcHom u v) :=
  inferInstanceAs (DecidableEq (PLift (u = 0 ∧ v = 1)))

/-- Explicit optimal primal circulation on `StarHom twoNodeArcHom` for $w_{\mathrm{o}} = (1, 0)$
and $w_{\mathrm{i}} = (0, 1)$, sending $1$ unit along $0 \to 0_{\mathrm{o}} \to 1 \to 0$ and $1$
unit along $0 \to 1_{\mathrm{i}} \to 1 \to 0$ using the $0$-cost reverse middle arc $1 \to 0 \in
\overleftarrow{A}$, while keeping $z^*(uv) = 0$ on all $uv \in A$. -/
def twoNodeUnreroutedPrimal (K : Type*) [Zero K] [One K] [Add K] :
    TauCeti.Assignment (StarHom twoNodeArcHom) K :=
  fun _ _ a ↦ match a with
    | .vertOut 0 | .vertIn 1 | .fromOut (.inl _) | .toIn (.inl _) => 1
    | .midArc (.inr _) => 1 + 1
    | .vertOut 1 | .vertIn 0 | .fromOut (.inr _) | .toIn (.inr _) | .midArc (.inl _) => 0

private def twoNodeOptimalDualPot (K : Type*) [Zero K] [One K] [Neg K] :
    StarNode (Fin 2) → K
  | .outCopy 0 => -1 | .inCopy 1 => 1 | .outCopy 1 | .mid _ | .inCopy 0 => 0

/-- On the connected loopless 2-node digraph `twoNodeArcHom` with nonnegative integer weights
$w_{\mathrm{o}} = (1, 0)$ and $w_{\mathrm{i}} = (0, 1)$ (over any linearly ordered commutative ring
`K`, including `ℤ` and `ℝ`), `twoNodeUnreroutedPrimal K` is an optimal primal circulation of
minimum cost $2$ satisfying $z^*(u v) = 0$ on all forward arcs $u v \in A$, yet its unrerouted
`rawCoverOfPrimal` fails to be a circulation (and hence fails `IsCircularCover`) in
$\overleftrightarrow{D}$. -/
theorem twoNodeRawCover_counterexample (K : Type*) [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    IsLoopless twoNodeArcHom ∧ IsWeaklyConnected twoNodeArcHom ∧ 2 ≤ Fintype.card (Fin 2) ∧
    (0 : Fin 2 → K) ≤ ![1, 0] ∧ (0 : Fin 2 → K) ≤ ![0, 1] ∧
    IsPrimalCirculation twoNodeArcHom (![1, 0] : Fin 2 → K) (![0, 1] : Fin 2 → K)
      (twoNodeUnreroutedPrimal K) ∧
    (∀ ⦃u v : Fin 2⦄ (e : twoNodeArcHom u v),
      twoNodeUnreroutedPrimal K (.midArc (.inl e)) = 0) ∧
    TauCeti.assignmentCost (starCost twoNodeArcHom K) (twoNodeUnreroutedPrimal K) = 2 ∧
    (∀ xStar : TauCeti.Assignment (StarHom twoNodeArcHom) K,
      IsPrimalCirculation twoNodeArcHom (![1, 0] : Fin 2 → K) (![0, 1] : Fin 2 → K) xStar →
      2 ≤ TauCeti.assignmentCost (starCost twoNodeArcHom K) xStar) ∧
    ¬ TauCeti.IsCirculation
        ((rawCoverOfPrimal (twoNodeUnreroutedPrimal K)).1 +
          (rawCoverOfPrimal (twoNodeUnreroutedPrimal K)).2) ∧
    ¬ IsCircularCover twoNodeArcHom (![1, 0] : Fin 2 → K) (![0, 1] : Fin 2 → K)
        (rawCoverOfPrimal (twoNodeUnreroutedPrimal K)).1
        (rawCoverOfPrimal (twoNodeUnreroutedPrimal K)).2 := by
  let Q₀ := twoNodeArcHom
  have hloop : IsLoopless Q₀ := fun v ↦ ⟨fun e ↦ by fin_cases v <;> exact absurd e.down (by decide)⟩
  have h01 : (underlyingSimpleGraph Q₀).Adj 0 1 := ⟨by decide, .inl ⟨⟨by decide⟩⟩⟩
  have hr0 : ∀ v : Fin 2, (underlyingSimpleGraph Q₀).Reachable 0 v := fun v ↦ by
    fin_cases v; exacts [.refl 0, h01.reachable]
  have hwo0 : (0 : Fin 2 → K) ≤ ![1, 0] := fun i ↦ by fin_cases i <;> simp
  have hwi0 : (0 : Fin 2 → K) ≤ ![0, 1] := fun i ↦ by fin_cases i <;> simp
  have _ : IsEmpty (twoNodeArcHom 0 0) := ⟨fun e ↦ nomatch e.down.2⟩
  have _ : IsEmpty (twoNodeArcHom 1 0) := ⟨fun e ↦ nomatch e.down.1⟩
  have _ : IsEmpty (twoNodeArcHom 1 1) := ⟨fun e ↦ nomatch e.down.1⟩
  have _ : Unique (twoNodeArcHom 0 1) := ⟨⟨⟨⟨rfl, rfl⟩⟩⟩, fun ⟨_⟩ ↦ rfl⟩
  have hcirc : TauCeti.IsCirculation (twoNodeUnreroutedPrimal K) := by
    rw [isCirculation_iff_inWeightNode_eq_outWeightNode]; intro p
    cases p with
    | outCopy v =>
      rw [inWeightNode_starHom_outCopy, outWeightNode_starHom_outCopy, Fin.sum_univ_two]
      fin_cases v <;> simp [Fintype.sum_sum_type, twoNodeUnreroutedPrimal]
    | inCopy v =>
      rw [inWeightNode_starHom_inCopy, outWeightNode_starHom_inCopy, Fin.sum_univ_two]
      fin_cases v <;> simp [Fintype.sum_sum_type, twoNodeUnreroutedPrimal]
    | mid v =>
      rw [inWeightNode_starHom_mid, outWeightNode_starHom_mid, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases v <;> simp [Fintype.sum_sum_type, twoNodeUnreroutedPrimal]
  have hprimal : IsPrimalCirculation Q₀ (![1, 0] : Fin 2 → K) (![0, 1] : Fin 2 → K)
      (twoNodeUnreroutedPrimal K) := by
    refine ⟨hcirc, fun p q a ↦ ?_⟩
    cases a with
    | vertOut v | vertIn v => fin_cases v <;> simp [twoNodeUnreroutedPrimal]
    | midArc b => rcases b with _ | _ <;> simp [twoNodeUnreroutedPrimal, add_nonneg zero_le_one]
    | toIn b | fromOut b => rcases b with _ | _ <;> simp [twoNodeUnreroutedPrimal]
  have hcost : TauCeti.assignmentCost (starCost Q₀ K) (twoNodeUnreroutedPrimal K) = 2 := by
    rw [assignmentCost_starCost_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [twoNodeUnreroutedPrimal]; ring
  have hdual : IsDualSolution Q₀ (twoNodeOptimalDualPot K)
      (starCost Q₀ K - TauCeti.potentialDiff (twoNodeOptimalDualPot K)) := by
    rw [isDualSolution_iff_eq_and_le]; refine ⟨rfl, fun p q a ↦ ?_⟩
    cases a with
    | vertIn v | vertOut v => fin_cases v <;> simp [twoNodeOptimalDualPot]
    | midArc b | toIn b | fromOut b =>
      rcases b with e | e <;> obtain ⟨rfl, rfl⟩ := e.down <;> simp [twoNodeOptimalDualPot]
  have hpot_wt : starPotentialWeight (![1, 0] : Fin 2 → K) (![0, 1] : Fin 2 → K)
      (twoNodeOptimalDualPot K) = 2 := by
    rw [starPotentialWeight_def, Fin.sum_univ_two]; simp [twoNodeOptimalDualPot]; ring
  have hnot_circ : ¬ TauCeti.IsCirculation
      ((rawCoverOfPrimal (twoNodeUnreroutedPrimal K)).1 +
        (rawCoverOfPrimal (twoNodeUnreroutedPrimal K)).2) := by
    intro hc
    have h0 := (TauCeti.isCirculation_iff _).mp hc 0
    rw [TauCeti.excessAt_def, Fin.sum_univ_two, Fin.sum_univ_two] at h0
    simp only [Fintype.sum_sum_type, Pi.add_apply, rawCoverOfPrimal_fst_apply,
      rawCoverOfPrimal_snd_apply, Fintype.sum_empty, Fintype.sum_unique,
      twoNodeUnreroutedPrimal] at h0
    exact (two_pos (α := K)).ne' (by linear_combination -h0)
  exact ⟨hloop, ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩, by decide, hwo0, hwi0, hprimal,
    fun _ _ _ ↦ rfl, hcost,
    fun xStar hx ↦ hpot_wt ▸ starPotentialWeight_le_assignmentCost_starCost hx hdual,
    hnot_circ, fun hcov ↦ hnot_circ hcov.2.2.2.2⟩
end RawCoverCounterexample

end Papers.arxiv_2307_03285
