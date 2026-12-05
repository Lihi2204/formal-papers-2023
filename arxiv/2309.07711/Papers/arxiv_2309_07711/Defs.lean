module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego A. Tejada-Arango, Germán
   Morales-España, Lauren Clisby, Ni Wang, Abel S. Siqueira, Ali Subayu, Laurent Soucasse, Zhi
   Gao, "Tulipa Energy Model: Mathematical Formulation", arXiv:2309.07711,
   https://arxiv.org/abs/2309.07711. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Tulipa Energy Model: Core Formulation Definitions

Formalization of the compiled formulation in `Tulipa-formulation.tex` (lines 1–618,
Secs. 1–5; `arXiv:2309.07711`, 2023-09-14) on directed asset graphs with heterogeneous
per-asset temporal resolutions.

## Main declarations

- **Carriers**: `BalanceSense`, `BalanceSense.rel`, `AssetNetwork` (`inAssets`, `outAssets`),
  `TemporalGrid` (`auxActiveSteps`, `auxActiveAux`, `baseActiveSteps`, `aggRow`/`aggCol`
  bridges), `AssetParameters`, `DispatchVars` (`AddCommGroup`, `Module ℝ`, field eval lemmas).
- **Constraints (Eqs. (1)–(7))**: `assetBalanceLHS`, `assetBalanceRHS`, `AssetBalanceAt`,
  `AssetBalanceConstraint`, `ConversionBalanceAt`, `ProductionBalanceAt`, `ConsumptionBalanceAt`,
  `TransportBalanceAt`, `TransportUnitEffBalanceAt`, `StorageBalanceAt`, `MaxProdAt`,
  `MaxProdConstraint`, `MinProdAt`, `MinProdConstraint`, `ReserveReqAt`, `ReserveReqConstraint`,
  `invWindow`, `AssetWithInvAt`, `AssetWithInvConstraint`, `InvPotentialAt`,
  `InvPotentialConstraint`, `AssetWithoutInvAt`, `AssetWithoutInvConstraint`,
  `ZeroInvOutsideInvestable`.
- **Objective & optimality (Eq. (8))**: `investmentCost`, `operationalCost`, `totalCost`,
  `IsLPFeasible`, `IsNonnegDomain`, `IsIntegralDispatch`, `IsMILPFeasible`, `IsLPOptimal`,
  `IsMILPOptimal`, `IsNonnegLPOptimal`, `IsNonnegMILPOptimal`.

## Source correspondence

Compiled `Tulipa-formulation.tex` (lines 1–618, `arXiv:2309.07711`): Secs. 1–2.5 (carriers,
parameters, variables, with Sec. 2.2 defining `\mathcal{A}_b` for balance-constrained assets,
matching `a ∈ G.balance`); Sec. 3.1 (`\label{sec:balance_constraint}`, Eq. (1)
`\label{eq:asset_constraint}`, Secs. 3.1.1–3.1.5); Sec. 3.2 (`\label{sec:operation_limits}`,
Eqs. (2)–(3) `\label{eq:max_prod}`); Sec. 3.3
(`\label{sec:reserve_requirement}`, Eq. (4) `\label{eq:reserve_requirement}`); Sec. 3.4
(Eqs. (5)–(7) `\label{eq:asset_with_investment}`); Sec. 4 (Eq. (8) `\label{eq:ob_total_cost}`).

## Formalization Notes

- Eq. (4) (`\label{eq:reserve_requirement}`, line 565 of `arXiv:2309.07711`) prints `\alpha`
  in the inner temporal sum while binding `a \in \Omega_{ar}`; `ReserveReqAt` uses `a`.
-/

@[expose] public section

namespace Optimization

/-! ### Index aggregation and partition overlap matrices -/

/-- Support of row `p` of a real matrix `M` consisting of entries with `0 < M p τ`. -/
noncomputable def aggRowSupport {P T : Type*} [Fintype T] (M : Matrix P T ℝ) (p : P) : Finset T :=
  @Finset.filter T (fun τ ↦ 0 < M p τ) (Classical.decPred _) Finset.univ

/-- Support of column `t` of a real matrix `M` consisting of entries with `0 < M p t`. -/
noncomputable def aggColSupport {P T : Type*} [Fintype P] (M : Matrix P T ℝ) (t : T) : Finset P :=
  @Finset.filter P (fun p ↦ 0 < M p t) (Classical.decPred _) Finset.univ

@[simp]
lemma mem_aggRowSupport {P T : Type*} [Fintype T] (M : Matrix P T ℝ) (p : P) (τ : T) :
    τ ∈ aggRowSupport M p ↔ 0 < M p τ := by
  simp [aggRowSupport]

@[simp]
lemma mem_aggColSupport {P T : Type*} [Fintype P] (M : Matrix P T ℝ) (p : P) (t : T) :
    p ∈ aggColSupport M t ↔ 0 < M p t := by
  simp [aggColSupport]

/-- Positive-weight row aggregation `∑_{τ : 0 < M p τ} M p τ * x τ`. -/
noncomputable def aggRow {P T : Type*} [Fintype T] (M : Matrix P T ℝ) (x : T → ℝ) (p : P) : ℝ :=
  ∑ τ ∈ aggRowSupport M p, M p τ * x τ

/-- Positive-weight column aggregation `∑_{p : 0 < M p t} M p t * y p`. -/
noncomputable def aggCol {P T : Type*} [Fintype P] (M : Matrix P T ℝ) (y : P → ℝ) (t : T) : ℝ :=
  ∑ p ∈ aggColSupport M t, M p t * y p

lemma aggRow_def {P T : Type*} [Fintype T] (M : Matrix P T ℝ) (x : T → ℝ) (p : P) :
    aggRow M x p = ∑ τ ∈ aggRowSupport M p, M p τ * x τ := rfl

lemma aggCol_def {P T : Type*} [Fintype P] (M : Matrix P T ℝ) (y : P → ℝ) (t : T) :
    aggCol M y t = ∑ p ∈ aggColSupport M t, M p t * y p := rfl

/-- Filtering a superset `s ⊇ aggRowSupport M p` by `0 < M p τ` reproduces `aggRow M x p`. -/
theorem sum_filter_pos_eq_aggRow {P T : Type*} [Fintype T] {M : Matrix P T ℝ} {x : T → ℝ}
    {p : P} {s : Finset T} [DecidablePred fun τ ↦ 0 < M p τ]
    (hsub : aggRowSupport M p ⊆ s) :
    ∑ τ ∈ s.filter (fun τ ↦ 0 < M p τ), M p τ * x τ = aggRow M x p := by
  rw [aggRow_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext τ
  simp only [Finset.mem_filter, mem_aggRowSupport]
  exact ⟨fun ⟨_, hτ⟩ ↦ hτ, fun hτ ↦ ⟨hsub ((mem_aggRowSupport M p τ).mpr hτ), hτ⟩⟩

/-- A matrix `M : Matrix P T ℝ` is conservative if all entries are nonnegative and every column
sums to `1`. -/
def IsConservativeAgg {P T : Type*} [Fintype P] (M : Matrix P T ℝ) : Prop :=
  (∀ p t, 0 ≤ M p t) ∧ ∀ t, ∑ p : P, M p t = 1

/-- For a conservative aggregation matrix, `aggCol M 1 t = 1`. -/
theorem aggCol_one_of_isConservativeAgg {P T : Type*} [Fintype P] {M : Matrix P T ℝ}
    (hcons : IsConservativeAgg M) (t : T) : aggCol M (1 : P → ℝ) t = 1 := by
  rw [aggCol_def, ← hcons.2 t]
  simp only [Pi.one_apply, mul_one]
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  rw [mem_aggColSupport] at hp
  exact le_antisymm (not_lt.mp hp) (hcons.1 p t)

/-- For a conservative aggregation matrix, summing `aggRow M x p` over all `p` equals
`∑ τ, x τ`. -/
theorem sum_aggRow_eq_sum_of_isConservativeAgg {P T : Type*} [Fintype P] [Fintype T]
    {M : Matrix P T ℝ} (hcons : IsConservativeAgg M) (x : T → ℝ) :
    ∑ p : P, aggRow M x p = ∑ τ : T, x τ := by
  have hrow : ∀ p : P, aggRow M x p = ∑ τ : T, M p τ * x τ := fun p ↦ by
    rw [aggRow_def]
    refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
    rw [mem_aggRowSupport] at hτ
    rw [le_antisymm (not_lt.mp hτ) (hcons.1 p τ), zero_mul]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← Finset.sum_mul, hcons.2 τ, one_mul]

/-- The identity matrix is conservative. -/
theorem isConservativeAgg_one {T : Type*} [Fintype T] [DecidableEq T] :
    IsConservativeAgg (1 : Matrix T T ℝ) := by
  refine ⟨fun p t ↦ ?_, fun t ↦ ?_⟩
  · by_cases h : p = t <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]

/-- Length of the intersection `[a, b] ∩ [c, d]`. -/
def exactOverlapLen (a b c d : ℝ) : ℝ := max 0 (min b d - max a c)

lemma exactOverlapLen_def (a b c d : ℝ) :
    exactOverlapLen a b c d = max 0 (min b d - max a c) := rfl

/-- Fraction of `[c, d]` covered by `[a, b]`. -/
noncomputable def exactOverlapFraction (a b c d : ℝ) : ℝ :=
  exactOverlapLen a b c d / (d - c)

lemma exactOverlapFraction_def (a b c d : ℝ) :
    exactOverlapFraction a b c d = exactOverlapLen a b c d / (d - c) := rfl

/-- If `[c, d] ⊆ [a, b]` with `c < d`, the overlap fraction is `1`. -/
theorem exactOverlapFraction_eq_one_of_subset {a b c d : ℝ}
    (hlt : c < d) (hac : a ≤ c) (hdb : d ≤ b) :
    exactOverlapFraction a b c d = 1 := by
  rw [exactOverlapFraction_def, exactOverlapLen_def, min_eq_right hdb, max_eq_right hac,
    max_eq_right (sub_nonneg.mpr hlt.le), div_self (sub_ne_zero.mpr hlt.ne')]

/-- If `d ≤ a`, `[a, b]` and `[c, d]` have zero overlap fraction. -/
theorem exactOverlapFraction_eq_zero_of_le_left {a b c d : ℝ} (hda : d ≤ a) :
    exactOverlapFraction a b c d = 0 := by
  rw [exactOverlapFraction_def, exactOverlapLen_def]
  have hle : min b d - max a c ≤ 0 := by linarith [min_le_right b d, le_max_left a c]
  rw [max_eq_left hle, zero_div]

/-- If `b ≤ c`, `[a, b]` and `[c, d]` have zero overlap fraction. -/
theorem exactOverlapFraction_eq_zero_of_le_right {a b c d : ℝ} (hbc : b ≤ c) :
    exactOverlapFraction a b c d = 0 := by
  rw [exactOverlapFraction_def, exactOverlapLen_def]
  have hle : min b d - max a c ≤ 0 := by linarith [min_le_left b d, le_max_right a c]
  rw [max_eq_left hle, zero_div]

/-- Uniform partition of `[0, n * step]` with grid spacing `step`. -/
def uniformPartition (step : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i ↦ (i.val : ℝ) * step

lemma uniformPartition_apply (step : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    uniformPartition step n i = (i.val : ℝ) * step := rfl

/-- A uniform partition with positive step is strictly monotone. -/
theorem uniformPartition_strictMono {step : ℝ} (hs : 0 < step) (n : ℕ) :
    StrictMono (uniformPartition step n) := fun _ _ hij ↦
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hs

/-- Matrix of exact overlap fractions between partitions `gP` and `gT`. -/
noncomputable def partitionOverlapMatrix {P T : ℕ}
    (gP : Fin (P + 1) → ℝ) (gT : Fin (T + 1) → ℝ) : Matrix (Fin P) (Fin T) ℝ :=
  Matrix.of fun p τ ↦
    exactOverlapFraction (gP p.castSucc) (gP p.succ) (gT τ.castSucc) (gT τ.succ)

lemma partitionOverlapMatrix_apply {P T : ℕ}
    (gP : Fin (P + 1) → ℝ) (gT : Fin (T + 1) → ℝ) (p : Fin P) (τ : Fin T) :
    partitionOverlapMatrix gP gT p τ =
      exactOverlapFraction (gP p.castSucc) (gP p.succ) (gT τ.castSucc) (gT τ.succ) := rfl

/-- Entries of `partitionOverlapMatrix` are nonnegative when `gT` is strictly increasing. -/
theorem partitionOverlapMatrix_nonneg {P T : ℕ}
    {gP : Fin (P + 1) → ℝ} {gT : Fin (T + 1) → ℝ}
    (hgT : ∀ τ : Fin T, gT τ.castSucc < gT τ.succ) (p : Fin P) (τ : Fin T) :
    0 ≤ partitionOverlapMatrix gP gT p τ := by
  rw [partitionOverlapMatrix_apply, exactOverlapFraction_def, exactOverlapLen_def]
  exact div_nonneg (le_max_left _ _) (sub_pos.mpr (hgT τ)).le

private lemma exactOverlapLen_eq_clamp_sub {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    exactOverlapLen a b c d = max c (min d b) - max c (min d a) := by
  rw [exactOverlapLen_def]
  by_cases hbc : b ≤ c
  · have hac : a ≤ c := hab.trans hbc
    have hbd : b ≤ d := hbc.trans hcd
    have had : a ≤ d := hac.trans hcd
    rw [min_eq_right hbd, min_eq_right had, max_eq_left hbc, max_eq_left hac, sub_self]
    exact max_eq_left (by linarith [min_le_left b d, le_max_right a c])
  · push Not at hbc
    by_cases hda : d ≤ a
    · have hdb : d ≤ b := hda.trans hab
      rw [min_eq_left hdb, min_eq_left hda, sub_self]
      exact max_eq_left (by linarith [min_le_right b d, le_max_left a c])
    · push Not at hda
      have h1 : max c (min d b) = min b d := by
        rw [min_comm d b, max_eq_right (le_min hbc.le hcd)]
      have h2 : max c (min d a) = max a c := by
        rw [min_eq_right hda.le, max_comm]
      rw [h1, h2, max_eq_right]
      have hmax_le : max a c ≤ min b d := max_le (le_min hab hda.le) (le_min hbc.le hcd)
      linarith

private lemma sum_clamp_sub {P : ℕ} (g : Fin (P + 1) → ℝ) (c d : ℝ) :
    ∑ p : Fin P, (max c (min d (g p.succ)) - max c (min d (g p.castSucc))) =
      max c (min d (g (Fin.last P))) - max c (min d (g 0)) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [ih (fun i ↦ g i.castSucc)]
    rw [Fin.succ_last, Fin.castSucc_zero]
    ring

/-- Uniform partitions covering the same total horizon yield a conservative overlap matrix. -/
theorem isConservativeAgg_partitionOverlapMatrix_uniform {P T : ℕ} {stepP stepT : ℝ}
    (hP : 0 < stepP) (hT : 0 < stepT) (hEq : (P : ℝ) * stepP = (T : ℝ) * stepT) :
    IsConservativeAgg
      (partitionOverlapMatrix (uniformPartition stepP P) (uniformPartition stepT T)) := by
  refine ⟨fun p τ ↦ partitionOverlapMatrix_nonneg
    (fun t ↦ uniformPartition_strictMono hT T (Fin.castSucc_lt_succ (i := t))) p τ, fun τ ↦ ?_⟩
  set c := uniformPartition stepT T τ.castSucc
  set d := uniformPartition stepT T τ.succ
  have hlt : c < d := uniformPartition_strictMono hT T (Fin.castSucc_lt_succ (i := τ))
  have hc0 : (0 : ℝ) ≤ c := mul_nonneg (Nat.cast_nonneg _) hT.le
  have hdT : d ≤ (T : ℝ) * stepT :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr τ.isLt) hT.le
  have hsum : ∑ p : Fin P,
      exactOverlapLen (uniformPartition stepP P p.castSucc)
        (uniformPartition stepP P p.succ) c d = d - c := by
    have hterm : ∀ p : Fin P,
        exactOverlapLen (uniformPartition stepP P p.castSucc)
          (uniformPartition stepP P p.succ) c d =
          max c (min d (uniformPartition stepP P p.succ)) -
            max c (min d (uniformPartition stepP P p.castSucc)) := fun p ↦
      exactOverlapLen_eq_clamp_sub
        (uniformPartition_strictMono hP P (Fin.castSucc_lt_succ (i := p))).le hlt.le
    simp_rw [hterm]
    rw [sum_clamp_sub]
    have h0 : uniformPartition stepP P 0 = 0 := by simp [uniformPartition_apply]
    have hlast : uniformPartition stepP P (Fin.last P) = (P : ℝ) * stepP := by
      simp [uniformPartition_apply]
    rw [h0, hlast, hEq, min_eq_left hdT, max_eq_right hlt.le,
      min_eq_right (hc0.trans hlt.le), max_eq_left hc0]
  simp only [partitionOverlapMatrix_apply, exactOverlapFraction_def]
  rw [← Finset.sum_div, hsum, div_self (sub_ne_zero.mpr hlt.ne')]

end Optimization

namespace Optimization.Tulipa

/-! ### Balance constraint sense and directed asset network -/

/-- Relational sense (`=`, `≥`, or `≤`) of an asset's balance constraint. -/
inductive BalanceSense | eq | ge | le deriving DecidableEq, Repr

namespace BalanceSense

/-- Interprets a `BalanceSense` as a binary relation on `ℝ`. -/
def rel : BalanceSense → ℝ → ℝ → Prop
  | eq, x, y => x = y
  | ge, x, y => y ≤ x
  | le, x, y => x ≤ y

@[simp, grind =] lemma rel_eq (x y : ℝ) : rel .eq x y ↔ x = y := Iff.rfl
@[simp, grind =] lemma rel_ge (x y : ℝ) : rel .ge x y ↔ y ≤ x := Iff.rfl
@[simp, grind =] lemma rel_le (x y : ℝ) : rel .le x y ↔ x ≤ y := Iff.rfl
lemma rel_zero (s : BalanceSense) : s.rel 0 0 := by cases s <;> simp
lemma rel_add {s : BalanceSense} {x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : s.rel x₁ y₁) (h₂ : s.rel x₂ y₂) : s.rel (x₁ + x₂) (y₁ + y₂) := by
  cases s <;> simp only [rel_eq, rel_ge, rel_le] at h₁ h₂ ⊢ <;> linarith
lemma rel_smul_nonneg {s : BalanceSense} {c x y : ℝ}
    (hc : 0 ≤ c) (h : s.rel x y) : s.rel (c * x) (c * y) := by
  cases s with
  | eq => simp only [rel_eq] at h ⊢; rw [h]
  | ge => simp only [rel_ge] at h ⊢; exact mul_le_mul_of_nonneg_left h hc
  | le => simp only [rel_le] at h ⊢; exact mul_le_mul_of_nonneg_left h hc

end BalanceSense

/-- Directed energy-system asset network with technology, balance, and investment subsets. -/
@[ext]
structure AssetNetwork (Asset : Type*) where
  /-- Directed graph of admissible energy flows between assets. -/
  graph : Digraph Asset
  /-- Conversion assets ($\mathcal{A}_{cv}$). -/
  conversion : Finset Asset
  /-- Production assets ($\mathcal{A}_{p}$). -/
  production : Finset Asset
  /-- Consumption assets ($\mathcal{A}_{c}$). -/
  consumption : Finset Asset
  /-- Transport assets ($\mathcal{A}_{t}$). -/
  transport : Finset Asset
  /-- Storage assets ($\mathcal{A}_{s}$). -/
  storage : Finset Asset
  /-- Assets subject to the balance constraint method ($\mathcal{A}_{b}$). -/
  balance : Finset Asset
  /-- Assets eligible for capacity investment ($\mathcal{A}_{i}$). -/
  investable : Finset Asset
  /-- Balance constraint sense (`=`, `≥`, or `≤`) for each asset. -/
  sense : Asset → BalanceSense

namespace AssetNetwork
section
variable {Asset : Type*} [Fintype Asset] (G : AssetNetwork Asset)

/-- Input assets $\mathcal{A}^{in}(a)$ with a directed edge `(α, a)` into `a`. -/
noncomputable def inAssets (a : Asset) : Finset Asset :=
  @Finset.filter Asset (fun α ↦ G.graph.Adj α a) (Classical.decPred _) Finset.univ
/-- Output assets $\mathcal{A}^{out}(a)$ with a directed edge `(a, α)` out of `a`. -/
noncomputable def outAssets (a : Asset) : Finset Asset :=
  @Finset.filter Asset (fun α ↦ G.graph.Adj a α) (Classical.decPred _) Finset.univ
lemma inAssets_def (a : Asset) : G.inAssets a =
    @Finset.filter Asset (fun α ↦ G.graph.Adj α a) (Classical.decPred _) Finset.univ := rfl
lemma outAssets_def (a : Asset) : G.outAssets a =
    @Finset.filter Asset (fun α ↦ G.graph.Adj a α) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] lemma mem_inAssets_iff (a α : Asset) : α ∈ G.inAssets a ↔ G.graph.Adj α a := by
  rw [inAssets_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ α)
@[simp, grind =] lemma mem_outAssets_iff (a α : Asset) :
    α ∈ G.outAssets a ↔ G.graph.Adj a α := by
  rw [outAssets_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ α)
@[grind =] lemma mem_inAssets_iff_mem_outAssets (a α : Asset) :
    α ∈ G.inAssets a ↔ a ∈ G.outAssets α := by simp only [mem_inAssets_iff, mem_outAssets_iff]
end
end AssetNetwork

/-! ### Multi-resolution temporal grid and index-aggregation bridges -/

/-- Multi-year, multi-period, heterogeneous-resolution temporal and reserve grid for Tulipa. -/
@[ext]
structure TemporalGrid (Asset Period TimeStep AuxStep Reserve : Type*) where
  /-- Milestone years ($\mathcal{Y}_m$). -/
  milestoneYears : Finset ℕ
  /-- Representative periods ($\mathcal{K}$). -/
  periods : Finset Period
  /-- Base lowest-resolution time steps ($\mathcal{T}$). -/
  baseSteps : Finset TimeStep
  /-- Time steps defined for each asset ($\tau(a)$). -/
  assetSteps : Asset → Finset TimeStep
  /-- Auxiliary time steps ($\mathcal{P}$) for multi-resolution constraints. -/
  auxSteps : Finset AuxStep
  /-- System reserve types ($\mathcal{R}$). -/
  reserves : Finset Reserve
  /-- Upwards reserves ($\mathcal{R}^+_a$) provided by asset `a`. -/
  upReserves : Asset → Finset Reserve
  /-- Downwards reserves ($\mathcal{R}^-_a$) provided by asset `a`. -/
  downReserves : Asset → Finset Reserve
  /-- Assets ($\Omega_{ar}$) eligible to provide reserve type `r`. -/
  reserveProviders : Reserve → Finset Asset
  /-- Predecessor time-step map ($\tau \mapsto \tau - 1$) for inter-step storage balance. -/
  prevStep : TimeStep → TimeStep
  /-- Temporal mapping matrices $M_{\alpha p \tau}$ between auxiliary and asset steps. -/
  aggAux : Asset → Matrix AuxStep TimeStep ℝ
  /-- Temporal mapping matrices $M_{\alpha t \tau}$ between base and asset steps. -/
  aggBase : Asset → Matrix TimeStep TimeStep ℝ

namespace TemporalGrid
section ActiveSets
variable {Asset Period TimeStep AuxStep Reserve : Type*}
  (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)

/-- Active asset time steps `τ ∈ H.assetSteps α` with `0 < H.aggAux α p τ`. -/
noncomputable def auxActiveSteps (α : Asset) (p : AuxStep) : Finset TimeStep :=
  @Finset.filter TimeStep (fun τ ↦ 0 < H.aggAux α p τ) (Classical.decPred _) (H.assetSteps α)
/-- Active auxiliary steps `p ∈ H.auxSteps` with `0 < H.aggAux a p t`. -/
noncomputable def auxActiveAux (a : Asset) (t : TimeStep) : Finset AuxStep :=
  @Finset.filter AuxStep (fun p ↦ 0 < H.aggAux a p t) (Classical.decPred _) H.auxSteps
/-- Active asset time steps `τ ∈ H.assetSteps α` with `0 < H.aggBase α t τ`. -/
noncomputable def baseActiveSteps (α : Asset) (t : TimeStep) : Finset TimeStep :=
  @Finset.filter TimeStep (fun τ ↦ 0 < H.aggBase α t τ) (Classical.decPred _) (H.assetSteps α)
lemma auxActiveSteps_def (α : Asset) (p : AuxStep) : H.auxActiveSteps α p =
    @Finset.filter TimeStep (fun τ ↦ 0 < H.aggAux α p τ) (Classical.decPred _)
      (H.assetSteps α) := rfl
lemma auxActiveAux_def (a : Asset) (t : TimeStep) : H.auxActiveAux a t =
    @Finset.filter AuxStep (fun p ↦ 0 < H.aggAux a p t) (Classical.decPred _) H.auxSteps := rfl
lemma baseActiveSteps_def (α : Asset) (t : TimeStep) : H.baseActiveSteps α t =
    @Finset.filter TimeStep (fun τ ↦ 0 < H.aggBase α t τ) (Classical.decPred _)
      (H.assetSteps α) := rfl
@[simp, grind =] lemma mem_auxActiveSteps_iff (α : Asset) (p : AuxStep) (τ : TimeStep) :
    τ ∈ H.auxActiveSteps α p ↔ τ ∈ H.assetSteps α ∧ 0 < H.aggAux α p τ :=
  by rw [auxActiveSteps_def, @Finset.mem_filter _ _ (Classical.decPred _)]
@[simp, grind =] lemma mem_auxActiveAux_iff (a : Asset) (t : TimeStep) (p : AuxStep) :
    p ∈ H.auxActiveAux a t ↔ p ∈ H.auxSteps ∧ 0 < H.aggAux a p t :=
  by rw [auxActiveAux_def, @Finset.mem_filter _ _ (Classical.decPred _)]
@[simp, grind =] lemma mem_baseActiveSteps_iff (α : Asset) (t τ : TimeStep) :
    τ ∈ H.baseActiveSteps α t ↔ τ ∈ H.assetSteps α ∧ 0 < H.aggBase α t τ :=
  by rw [baseActiveSteps_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Bridge from `H.auxActiveSteps` summation to `Optimization.aggRow` under support inclusion. -/
theorem sum_auxActiveSteps_eq_aggRow [Fintype TimeStep] {α : Asset} {p : AuxStep}
    (x : TimeStep → ℝ) (hsub : Optimization.aggRowSupport (H.aggAux α) p ⊆ H.assetSteps α) :
    ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * x τ = Optimization.aggRow (H.aggAux α) x p := by
  classical
  rw [auxActiveSteps_def]; exact Optimization.sum_filter_pos_eq_aggRow hsub
/-- Bridge from `H.auxActiveAux` summation to `Optimization.aggCol` under support inclusion. -/
theorem sum_auxActiveAux_eq_aggCol [Fintype AuxStep] {a : Asset} {t : TimeStep}
    (y : AuxStep → ℝ) (hsub : Optimization.aggColSupport (H.aggAux a) t ⊆ H.auxSteps) :
    ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * y p = Optimization.aggCol (H.aggAux a) y t := by
  rw [Optimization.aggCol_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p; rw [mem_auxActiveAux_iff, Optimization.mem_aggColSupport]
  exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hsub ((Optimization.mem_aggColSupport _ p t).mpr hp), hp⟩⟩
/-- Bridge from `H.baseActiveSteps` summation to `Optimization.aggRow` under support inclusion. -/
theorem sum_baseActiveSteps_eq_aggRow [Fintype TimeStep] {α : Asset} {t : TimeStep}
    (x : TimeStep → ℝ) (hsub : Optimization.aggRowSupport (H.aggBase α) t ⊆ H.assetSteps α) :
    ∑ τ ∈ H.baseActiveSteps α t, H.aggBase α t τ * x τ =
      Optimization.aggRow (H.aggBase α) x t := by
  classical
  rw [baseActiveSteps_def]; exact Optimization.sum_filter_pos_eq_aggRow hsub

end ActiveSets
end TemporalGrid

/-! ### Model parameters and dispatch variable vector space -/

/-- Numerical parameters of the Tulipa capacity-expansion and dispatch model (Section 2.3). -/
@[ext]
structure AssetParameters (Asset Period TimeStep AuxStep Reserve : Type*) where
  /-- Maximum capacity per unit ($\overline{F}_a$). -/
  capBound : Asset → ℝ
  /-- Maximum potential capacity ($\overline{F}^{max}_{ya}$). -/
  potCap : ℕ → Asset → ℝ
  /-- Maximum production profile ($\tilde{F}^{max}_{yakp}$). -/
  prodMax : ℕ → Asset → Period → AuxStep → ℝ
  /-- Minimum production profile ($\tilde{F}^{min}_{yakp}$). -/
  prodMin : ℕ → Asset → Period → AuxStep → ℝ
  /-- Initial installed units ($\overline{U}_{ya}$). -/
  initUnits : ℕ → Asset → ℝ
  /-- Storage inflows ($S^I_{yakt}$). -/
  inflow : ℕ → Asset → Period → TimeStep → ℝ
  /-- Conversion efficiency ($\eta_{a\alpha}$). -/
  efficiency : Asset → Asset → ℝ
  /-- Minimum reserve requirement ($R_{yrkp}$). -/
  reserveReq : ℕ → Reserve → Period → AuxStep → ℝ
  /-- Demand profile ($D_{yakt}$). -/
  demand : ℕ → Asset → Period → TimeStep → ℝ
  /-- Production availability profile ($P_{yakt}$). -/
  production : ℕ → Asset → Period → TimeStep → ℝ
  /-- Asset lifetime in years ($LT_a$). -/
  lifetime : Asset → ℕ
  /-- Weight of milestone year $y$ ($W^m_y$). -/
  yearWeight : ℕ → ℝ
  /-- Weight of representative period $k$ in year $y$ ($W^{op}_{yk}$). -/
  periodWeight : ℕ → Period → ℝ
  /-- Variable operational cost ($C^{op}_{ya}$). -/
  varOpCost : ℕ → Asset → ℝ
  /-- Total unit investment cost ($C^T_{ya}$). -/
  invCost : ℕ → Asset → ℝ
  /-- Salvage value ($SV_{ya}$). -/
  salvageVal : ℕ → Asset → ℝ
  /-- Discount interest rate ($IR$). -/
  interestRate : ℝ

/-- Decision variables of the Tulipa energy model (Sections 2.4–2.5), valued in `ℝ` so that
both the continuous LP relaxation and integer MILP share the same real vector space. -/
@[ext]
structure DispatchVars (Asset Period TimeStep Reserve : Type*) where
  /-- Flow $f_{ya\alpha kt}$ from asset `a` to asset `α`. -/
  flow : ℕ → Asset → Asset → Period → TimeStep → ℝ
  /-- Reserve provision $r_{yarkt}$ of asset `a` toward reserve type `r`. -/
  reserve : ℕ → Asset → Reserve → Period → TimeStep → ℝ
  /-- Storage level $s_{yakt}$ of asset `a`. -/
  storage : ℕ → Asset → Period → TimeStep → ℝ
  /-- Number of units on $u_{yakt}$. -/
  unitsOn : ℕ → Asset → Period → TimeStep → ℝ
  /-- Invested number of units $\overline{u}_{ya}$. -/
  unitsInv : ℕ → Asset → ℝ

namespace DispatchVars
section VectorSpace
variable {Asset Period TimeStep Reserve : Type*}

/-- Componentwise zero dispatch variables. -/
instance : Zero (DispatchVars Asset Period TimeStep Reserve) where
  zero := { flow := 0, reserve := 0, storage := 0, unitsOn := 0, unitsInv := 0 }
/-- Componentwise addition of dispatch variables. -/
instance : Add (DispatchVars Asset Period TimeStep Reserve) where
  add v₁ v₂ :=
    { flow := v₁.flow + v₂.flow, reserve := v₁.reserve + v₂.reserve
      storage := v₁.storage + v₂.storage, unitsOn := v₁.unitsOn + v₂.unitsOn
      unitsInv := v₁.unitsInv + v₂.unitsInv }
/-- Componentwise negation of dispatch variables. -/
instance : Neg (DispatchVars Asset Period TimeStep Reserve) where
  neg v :=
    { flow := -v.flow, reserve := -v.reserve, storage := -v.storage
      unitsOn := -v.unitsOn, unitsInv := -v.unitsInv }
/-- Componentwise subtraction of dispatch variables. -/
instance : Sub (DispatchVars Asset Period TimeStep Reserve) where
  sub v₁ v₂ :=
    { flow := v₁.flow - v₂.flow, reserve := v₁.reserve - v₂.reserve
      storage := v₁.storage - v₂.storage, unitsOn := v₁.unitsOn - v₂.unitsOn
      unitsInv := v₁.unitsInv - v₂.unitsInv }
/-- Componentwise real scalar multiplication of dispatch variables. -/
instance : SMul ℝ (DispatchVars Asset Period TimeStep Reserve) where
  smul c v :=
    { flow := c • v.flow, reserve := c • v.reserve, storage := c • v.storage
      unitsOn := c • v.unitsOn, unitsInv := c • v.unitsInv }

section FieldEval
variable (c : ℝ) (v v₁ v₂ : DispatchVars Asset Period TimeStep Reserve)
  (y : ℕ) (a α : Asset) (r : Reserve) (k : Period) (t : TimeStep)
@[simp, grind =] lemma zero_flow :
    (0 : DispatchVars Asset Period TimeStep Reserve).flow y a α k t = 0 := rfl
@[simp, grind =] lemma add_flow :
    (v₁ + v₂).flow y a α k t = v₁.flow y a α k t + v₂.flow y a α k t := rfl
@[simp, grind =] lemma neg_flow : (-v).flow y a α k t = -v.flow y a α k t := rfl
@[simp, grind =] lemma sub_flow :
    (v₁ - v₂).flow y a α k t = v₁.flow y a α k t - v₂.flow y a α k t := rfl
@[simp, grind =] lemma smul_flow : (c • v).flow y a α k t = c * v.flow y a α k t := rfl
@[simp, grind =] lemma zero_reserve :
    (0 : DispatchVars Asset Period TimeStep Reserve).reserve y a r k t = 0 := rfl
@[simp, grind =] lemma add_reserve :
    (v₁ + v₂).reserve y a r k t = v₁.reserve y a r k t + v₂.reserve y a r k t := rfl
@[simp, grind =] lemma neg_reserve : (-v).reserve y a r k t = -v.reserve y a r k t := rfl
@[simp, grind =] lemma sub_reserve :
    (v₁ - v₂).reserve y a r k t = v₁.reserve y a r k t - v₂.reserve y a r k t := rfl
@[simp, grind =] lemma smul_reserve : (c • v).reserve y a r k t = c * v.reserve y a r k t := rfl
@[simp, grind =] lemma zero_storage :
    (0 : DispatchVars Asset Period TimeStep Reserve).storage y a k t = 0 := rfl
@[simp, grind =] lemma add_storage :
    (v₁ + v₂).storage y a k t = v₁.storage y a k t + v₂.storage y a k t := rfl
@[simp, grind =] lemma neg_storage : (-v).storage y a k t = -v.storage y a k t := rfl
@[simp, grind =] lemma sub_storage :
    (v₁ - v₂).storage y a k t = v₁.storage y a k t - v₂.storage y a k t := rfl
@[simp, grind =] lemma smul_storage : (c • v).storage y a k t = c * v.storage y a k t := rfl
@[simp, grind =] lemma zero_unitsOn :
    (0 : DispatchVars Asset Period TimeStep Reserve).unitsOn y a k t = 0 := rfl
@[simp, grind =] lemma add_unitsOn :
    (v₁ + v₂).unitsOn y a k t = v₁.unitsOn y a k t + v₂.unitsOn y a k t := rfl
@[simp, grind =] lemma neg_unitsOn : (-v).unitsOn y a k t = -v.unitsOn y a k t := rfl
@[simp, grind =] lemma sub_unitsOn :
    (v₁ - v₂).unitsOn y a k t = v₁.unitsOn y a k t - v₂.unitsOn y a k t := rfl
@[simp, grind =] lemma smul_unitsOn : (c • v).unitsOn y a k t = c * v.unitsOn y a k t := rfl
@[simp, grind =] lemma zero_unitsInv :
    (0 : DispatchVars Asset Period TimeStep Reserve).unitsInv y a = 0 := rfl
@[simp, grind =] lemma add_unitsInv :
    (v₁ + v₂).unitsInv y a = v₁.unitsInv y a + v₂.unitsInv y a := rfl
@[simp, grind =] lemma neg_unitsInv : (-v).unitsInv y a = -v.unitsInv y a := rfl
@[simp, grind =] lemma sub_unitsInv :
    (v₁ - v₂).unitsInv y a = v₁.unitsInv y a - v₂.unitsInv y a := rfl
@[simp, grind =] lemma smul_unitsInv : (c • v).unitsInv y a = c * v.unitsInv y a := rfl
end FieldEval

/-- Componentwise `AddCommGroup` structure on `DispatchVars`. -/
instance : AddCommGroup (DispatchVars Asset Period TimeStep Reserve) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
/-- Componentwise `Module ℝ` structure on `DispatchVars`. -/
instance : Module ℝ (DispatchVars Asset Period TimeStep Reserve) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp
end VectorSpace
end DispatchVars

/-! ### Asset balance constraints (Eq. (1) and Section 3.1.1–3.1.5) -/

section BalanceConstraints
variable {Asset Period TimeStep AuxStep Reserve : Type*} [Fintype Asset]
  (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
  (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
  (v : DispatchVars Asset Period TimeStep Reserve) (y : ℕ) (a : Asset) (k : Period) (p : AuxStep)

/-- Left-hand side of the general asset balance constraint (Eq. (1)) at `(y, a, k, p)`. -/
noncomputable def assetBalanceLHS : ℝ :=
  (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) +
    (@ite ℝ (a ∈ G.production) (Classical.propDecidable _)
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.production y a k τ) 0) +
    (@ite ℝ (a ∈ G.storage) (Classical.propDecidable _)
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ *
        (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ)) 0)
/-- Right-hand side of the general asset balance constraint (Eq. (1)) at `(y, a, k, p)`. -/
noncomputable def assetBalanceRHS : ℝ :=
  (∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
      H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α)) +
    (@ite ℝ (a ∈ G.consumption) (Classical.propDecidable _)
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.demand y a k τ) 0)
lemma assetBalanceLHS_def : assetBalanceLHS G H C v y a k p =
    (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) +
      (@ite ℝ (a ∈ G.production) (Classical.propDecidable _)
        (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.production y a k τ) 0) +
      (@ite ℝ (a ∈ G.storage) (Classical.propDecidable _)
        (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ *
          (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ)) 0) := rfl
lemma assetBalanceRHS_def : assetBalanceRHS G H C v y a k p =
    (∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
        H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α)) +
      (@ite ℝ (a ∈ G.consumption) (Classical.propDecidable _)
        (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.demand y a k τ) 0) := rfl

/-- Pointwise asset balance constraint (Eq. (1)) at `(y, a, k, p)`. -/
def AssetBalanceAt : Prop :=
  (G.sense a).rel (assetBalanceLHS G H C v y a k p) (assetBalanceRHS G H C v y a k p)
lemma assetBalanceAt_def : AssetBalanceAt G H C v y a k p =
    (G.sense a).rel (assetBalanceLHS G H C v y a k p) (assetBalanceRHS G H C v y a k p) := rfl
@[simp, grind =] lemma assetBalanceAt_iff : AssetBalanceAt G H C v y a k p ↔
    (G.sense a).rel (assetBalanceLHS G H C v y a k p) (assetBalanceRHS G H C v y a k p) :=
  Iff.rfl
/-- Global asset balance constraint (Eq. (1)) over `y ∈ H.milestoneYears`, `a ∈ G.balance`,
`k ∈ H.periods`, and `p ∈ H.auxSteps`. -/
def AssetBalanceConstraint : Prop :=
  ∀ y ∈ H.milestoneYears, ∀ a ∈ G.balance, ∀ k ∈ H.periods, ∀ p ∈ H.auxSteps,
    AssetBalanceAt G H C v y a k p
lemma assetBalanceConstraint_def : AssetBalanceConstraint G H C v =
    (∀ y ∈ H.milestoneYears, ∀ a ∈ G.balance, ∀ k ∈ H.periods, ∀ p ∈ H.auxSteps,
      AssetBalanceAt G H C v y a k p) := rfl
@[simp, grind =] lemma assetBalanceConstraint_iff : AssetBalanceConstraint G H C v ↔
    ∀ y ∈ H.milestoneYears, ∀ a ∈ G.balance, ∀ k ∈ H.periods, ∀ p ∈ H.auxSteps,
      AssetBalanceAt G H C v y a k p := Iff.rfl
/-- Balance constraint specialized to conversion assets (Section 3.1.1). -/
def ConversionBalanceAt : Prop :=
  (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) =
    ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
      H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α)
@[simp, grind =] lemma conversionBalanceAt_iff : ConversionBalanceAt G H C v y a k p ↔
    (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) =
      ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
        H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α) := Iff.rfl
/-- Balance constraint specialized to production assets with unit efficiency (Section 3.1.2). -/
def ProductionBalanceAt : Prop :=
  (G.sense a).rel (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.production y a k τ)
    (∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y a α k τ)
@[simp, grind =] lemma productionBalanceAt_iff : ProductionBalanceAt G H C v y a k p ↔
    (G.sense a).rel (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.production y a k τ)
      (∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y a α k τ) :=
  Iff.rfl
/-- Balance constraint specialized to consumption assets (Section 3.1.3). -/
def ConsumptionBalanceAt : Prop :=
  (G.sense a).rel
    (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ)
    (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.demand y a k τ)
@[simp, grind =] lemma consumptionBalanceAt_iff : ConsumptionBalanceAt G H C v y a k p ↔
    (G.sense a).rel
      (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ)
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.demand y a k τ) := Iff.rfl
/-- Balance constraint displayed for transport assets (Section 3.1.4). -/
def TransportBalanceAt : Prop :=
  (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) =
    ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
      H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α)
@[simp, grind =] lemma transportBalanceAt_iff : TransportBalanceAt G H C v y a k p ↔
    (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) =
      ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
        H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α) := Iff.rfl
/-- Balance constraint for transport assets with $\eta_{a\alpha} = 1$ (Section 3.1.4). -/
def TransportUnitEffBalanceAt : Prop :=
  (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) =
    ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y a α k τ
@[simp, grind =] lemma transportUnitEffBalanceAt_iff : TransportUnitEffBalanceAt G H v y a k p ↔
    (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) =
      ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y a α k τ :=
  Iff.rfl
/-- Balance constraint specialized to storage assets (Section 3.1.5). -/
def StorageBalanceAt : Prop :=
  (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) +
    (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ *
      (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ)) =
    ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
      H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α)
@[simp, grind =] lemma storageBalanceAt_iff : StorageBalanceAt G H C v y a k p ↔
    (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y α a k τ) +
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ *
        (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ)) =
      ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
        H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α) := Iff.rfl
end BalanceConstraints

/-! ### Operation limit, reserve requirement, and investment constraints (Eqs. (2)–(7)) -/

section OperationLimits
variable {Asset Period TimeStep AuxStep Reserve : Type*} [Fintype Asset]
  (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
  (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
  (v : DispatchVars Asset Period TimeStep Reserve) (y : ℕ) (a : Asset) (k : Period) (t : TimeStep)

/-- Pointwise maximum output flow limit (Eq. (2)) at `(y, a, k, t)`. -/
def MaxProdAt : Prop :=
  (∑ α ∈ G.outAssets a, v.flow y a α k t) + (∑ r ∈ H.upReserves a, v.reserve y a r k t) ≤
    C.capBound a * v.unitsOn y a k t * ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMax y a k p
@[simp, grind =] lemma maxProdAt_iff : MaxProdAt G H C v y a k t ↔
    (∑ α ∈ G.outAssets a, v.flow y a α k t) + (∑ r ∈ H.upReserves a, v.reserve y a r k t) ≤
      C.capBound a * v.unitsOn y a k t *
        ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMax y a k p := Iff.rfl
/-- Global maximum output flow limit (Eq. (2)). -/
def MaxProdConstraint : Prop :=
  ∀ y ∈ H.milestoneYears, ∀ a : Asset, ∀ k ∈ H.periods, ∀ t ∈ H.assetSteps a,
    MaxProdAt G H C v y a k t
@[simp, grind =] lemma maxProdConstraint_iff : MaxProdConstraint G H C v ↔
    ∀ y ∈ H.milestoneYears, ∀ a : Asset, ∀ k ∈ H.periods, ∀ t ∈ H.assetSteps a,
      MaxProdAt G H C v y a k t := Iff.rfl
/-- Pointwise minimum output flow limit (Eq. (3)) at `(y, a, k, t)`. -/
def MinProdAt : Prop :=
  C.capBound a * v.unitsOn y a k t *
      (∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMin y a k p) ≤
    (∑ α ∈ G.outAssets a, v.flow y a α k t) - (∑ r ∈ H.downReserves a, v.reserve y a r k t)
@[simp, grind =] lemma minProdAt_iff : MinProdAt G H C v y a k t ↔
    C.capBound a * v.unitsOn y a k t *
        (∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMin y a k p) ≤
      (∑ α ∈ G.outAssets a, v.flow y a α k t) - (∑ r ∈ H.downReserves a, v.reserve y a r k t) :=
  Iff.rfl
/-- Global minimum output flow limit (Eq. (3)). -/
def MinProdConstraint : Prop :=
  ∀ y ∈ H.milestoneYears, ∀ a : Asset, ∀ k ∈ H.periods, ∀ t ∈ H.assetSteps a,
    MinProdAt G H C v y a k t
@[simp, grind =] lemma minProdConstraint_iff : MinProdConstraint G H C v ↔
    ∀ y ∈ H.milestoneYears, ∀ a : Asset, ∀ k ∈ H.periods, ∀ t ∈ H.assetSteps a,
      MinProdAt G H C v y a k t := Iff.rfl
end OperationLimits

section ReservesAndInvestment
variable {Asset Period TimeStep AuxStep Reserve : Type*}
  (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
  (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
  (v : DispatchVars Asset Period TimeStep Reserve)
  (y : ℕ) (a : Asset) (r : Reserve) (k : Period) (t : TimeStep) (p : AuxStep)

/-- Pointwise reserve requirement constraint (Eq. (4), with inner temporal index `a`). -/
def ReserveReqAt : Prop :=
  C.reserveReq y r k p ≤
    ∑ a ∈ H.reserveProviders r, ∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * v.reserve y a r k τ
@[simp, grind =] lemma reserveReqAt_iff : ReserveReqAt H C v y r k p ↔ C.reserveReq y r k p ≤
    ∑ a ∈ H.reserveProviders r, ∑ τ ∈ H.auxActiveSteps a p,
      H.aggAux a p τ * v.reserve y a r k τ := Iff.rfl
/-- Global reserve requirement constraint (Eq. (4)). -/
def ReserveReqConstraint : Prop :=
  ∀ y ∈ H.milestoneYears, ∀ r ∈ H.reserves, ∀ k ∈ H.periods, ∀ p ∈ H.auxSteps,
    ReserveReqAt H C v y r k p
@[simp, grind =] lemma reserveReqConstraint_iff : ReserveReqConstraint H C v ↔
    ∀ y ∈ H.milestoneYears, ∀ r ∈ H.reserves, ∀ k ∈ H.periods, ∀ p ∈ H.auxSteps,
      ReserveReqAt H C v y r k p := Iff.rfl
/-- Cumulative investment lookback window `[\max(y - LT_a + 1, 0), y]` (Eqs. (5)–(6)). -/
def invWindow (y lifetime : ℕ) : Finset ℕ :=
  Finset.Icc (Int.toNat (max ((y : ℤ) - lifetime + 1) 0)) y
lemma invWindow_def (y lifetime : ℕ) :
    invWindow y lifetime = Finset.Icc (Int.toNat (max ((y : ℤ) - lifetime + 1) 0)) y := rfl
/-- `invWindow y lifetime` equals the natural-number interval `Finset.Icc (y + 1 - lifetime) y`. -/
theorem invWindow_eq_Icc_sub (y lifetime : ℕ) :
    invWindow y lifetime = Finset.Icc (y + 1 - lifetime) y := by
  have hlo : Int.toNat (max ((y : ℤ) - lifetime + 1) 0) = y + 1 - lifetime := by omega
  rw [invWindow_def, hlo]
@[simp, grind =] lemma mem_invWindow_iff (y lifetime ψ : ℕ) :
    ψ ∈ invWindow y lifetime ↔ y < ψ + lifetime ∧ ψ ≤ y := by
  rw [invWindow_eq_Icc_sub, Finset.mem_Icc]; omega
/-- Pointwise unit availability bound for an investable asset (Eq. (5)). -/
def AssetWithInvAt : Prop :=
  v.unitsOn y a k t ≤ C.initUnits y a + ∑ ψ ∈ invWindow y (C.lifetime a), v.unitsInv ψ a
@[simp, grind =] lemma assetWithInvAt_iff : AssetWithInvAt C v y a k t ↔
    v.unitsOn y a k t ≤ C.initUnits y a + ∑ ψ ∈ invWindow y (C.lifetime a), v.unitsInv ψ a :=
  Iff.rfl
/-- Global unit availability bound for investable assets (Eq. (5)). -/
def AssetWithInvConstraint : Prop :=
  ∀ y ∈ H.milestoneYears, ∀ a ∈ G.investable, ∀ k ∈ H.periods, ∀ t ∈ H.assetSteps a,
    AssetWithInvAt C v y a k t
@[simp, grind =] lemma assetWithInvConstraint_iff : AssetWithInvConstraint G H C v ↔
    ∀ y ∈ H.milestoneYears, ∀ a ∈ G.investable, ∀ k ∈ H.periods, ∀ t ∈ H.assetSteps a,
      AssetWithInvAt C v y a k t := Iff.rfl
/-- Pointwise cumulative investment potential bound (Eq. (6)). -/
def InvPotentialAt : Prop :=
  C.capBound a * ∑ ψ ∈ invWindow y (C.lifetime a), v.unitsInv ψ a ≤ C.potCap y a
@[simp, grind =] lemma invPotentialAt_iff : InvPotentialAt C v y a ↔
    C.capBound a * ∑ ψ ∈ invWindow y (C.lifetime a), v.unitsInv ψ a ≤ C.potCap y a := Iff.rfl
/-- Global cumulative investment potential bound (Eq. (6)). -/
def InvPotentialConstraint : Prop :=
  ∀ y ∈ H.milestoneYears, ∀ a ∈ G.investable, InvPotentialAt C v y a
@[simp, grind =] lemma invPotentialConstraint_iff : InvPotentialConstraint G H C v ↔
    ∀ y ∈ H.milestoneYears, ∀ a ∈ G.investable, InvPotentialAt C v y a := Iff.rfl
/-- Pointwise unit availability bound for a non-investable asset (Eq. (7)). -/
def AssetWithoutInvAt : Prop := v.unitsOn y a k t ≤ C.initUnits y a
@[simp, grind =] lemma assetWithoutInvAt_iff :
    AssetWithoutInvAt C v y a k t ↔ v.unitsOn y a k t ≤ C.initUnits y a := Iff.rfl
/-- Global unit availability bound for non-investable assets (Eq. (7)). -/
def AssetWithoutInvConstraint : Prop :=
  ∀ y ∈ H.milestoneYears, ∀ a : Asset, a ∉ G.investable →
    ∀ k ∈ H.periods, ∀ t ∈ H.assetSteps a, AssetWithoutInvAt C v y a k t
@[simp, grind =] lemma assetWithoutInvConstraint_iff : AssetWithoutInvConstraint G H C v ↔
    ∀ y ∈ H.milestoneYears, ∀ a : Asset, a ∉ G.investable →
      ∀ k ∈ H.periods, ∀ t ∈ H.assetSteps a, AssetWithoutInvAt C v y a k t := Iff.rfl
/-- Zero-investment restriction for assets outside `G.investable` (Section 3.4.2). -/
def ZeroInvOutsideInvestable : Prop := ∀ y : ℕ, ∀ a : Asset, a ∉ G.investable → v.unitsInv y a = 0
@[simp, grind =] lemma zeroInvOutsideInvestable_iff : ZeroInvOutsideInvestable G v ↔
    ∀ y : ℕ, ∀ a : Asset, a ∉ G.investable → v.unitsInv y a = 0 := Iff.rfl
end ReservesAndInvestment

/-! ### Discounted total cost objective (Eq. (8)) -/

section Objective
variable {Asset Period TimeStep AuxStep Reserve : Type*}
  (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
  (C : AssetParameters Asset Period TimeStep AuxStep Reserve)

/-- Discounted total investment cost $C^I$ (Eq. (8)). -/
noncomputable def investmentCost (v : DispatchVars Asset Period TimeStep Reserve) : ℝ :=
  ∑ y ∈ H.milestoneYears, ∑ a ∈ G.investable,
    (1 / (1 + C.interestRate) ^ y) * (C.invCost y a - C.salvageVal y a) *
      C.capBound a * v.unitsInv y a
lemma investmentCost_def (v : DispatchVars Asset Period TimeStep Reserve) :
    investmentCost G H C v = ∑ y ∈ H.milestoneYears, ∑ a ∈ G.investable,
      (1 / (1 + C.interestRate) ^ y) * (C.invCost y a - C.salvageVal y a) *
        C.capBound a * v.unitsInv y a := rfl
@[simp] lemma investmentCost_add (v₁ v₂ : DispatchVars Asset Period TimeStep Reserve) :
    investmentCost G H C (v₁ + v₂) = investmentCost G H C v₁ + investmentCost G H C v₂ := by
  simp only [investmentCost_def, DispatchVars.add_unitsInv, mul_add, Finset.sum_add_distrib]
@[simp] lemma investmentCost_smul (c : ℝ) (v : DispatchVars Asset Period TimeStep Reserve) :
    investmentCost G H C (c • v) = c * investmentCost G H C v := by
  simp only [investmentCost_def, DispatchVars.smul_unitsInv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
end Objective

section OperationalAndTotal
variable {Asset Period TimeStep AuxStep Reserve : Type*} [Fintype Asset]
  (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
  (C : AssetParameters Asset Period TimeStep AuxStep Reserve)

/-- Discounted total operational cost $C^O$ (Eq. (8)). -/
noncomputable def operationalCost (v : DispatchVars Asset Period TimeStep Reserve) : ℝ :=
  ∑ y ∈ H.milestoneYears, (1 / (1 + C.interestRate) ^ y) * C.yearWeight y *
    ∑ a : Asset, C.varOpCost y a * ∑ α ∈ G.outAssets a, ∑ k ∈ H.periods, C.periodWeight y k *
      ∑ t ∈ H.baseSteps, ∑ τ ∈ H.baseActiveSteps α t, H.aggBase α t τ * v.flow y a α k τ
/-- Total discounted investment and operational cost $C^I + C^O$ (Eq. (8)). -/
noncomputable def totalCost (v : DispatchVars Asset Period TimeStep Reserve) : ℝ :=
  investmentCost G H C v + operationalCost G H C v
lemma operationalCost_def (v : DispatchVars Asset Period TimeStep Reserve) :
    operationalCost G H C v =
      ∑ y ∈ H.milestoneYears, (1 / (1 + C.interestRate) ^ y) * C.yearWeight y *
        ∑ a : Asset, C.varOpCost y a * ∑ α ∈ G.outAssets a, ∑ k ∈ H.periods, C.periodWeight y k *
          ∑ t ∈ H.baseSteps, ∑ τ ∈ H.baseActiveSteps α t, H.aggBase α t τ * v.flow y a α k τ :=
  rfl
lemma totalCost_def (v : DispatchVars Asset Period TimeStep Reserve) :
    totalCost G H C v = investmentCost G H C v + operationalCost G H C v := rfl
@[simp] lemma operationalCost_add (v₁ v₂ : DispatchVars Asset Period TimeStep Reserve) :
    operationalCost G H C (v₁ + v₂) = operationalCost G H C v₁ + operationalCost G H C v₂ := by
  simp only [operationalCost_def, DispatchVars.add_flow, mul_add, Finset.sum_add_distrib]
@[simp] lemma operationalCost_smul (c : ℝ) (v : DispatchVars Asset Period TimeStep Reserve) :
    operationalCost G H C (c • v) = c * operationalCost G H C v := by
  simp only [operationalCost_def, DispatchVars.smul_flow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] lemma totalCost_zero : totalCost G H C 0 = 0 := by
  simp [totalCost_def, investmentCost_def, operationalCost_def]
@[simp] lemma totalCost_add (v₁ v₂ : DispatchVars Asset Period TimeStep Reserve) :
    totalCost G H C (v₁ + v₂) = totalCost G H C v₁ + totalCost G H C v₂ := by
  simp only [totalCost_def, investmentCost_add, operationalCost_add]; ring
@[simp] lemma totalCost_neg (v : DispatchVars Asset Period TimeStep Reserve) :
    totalCost G H C (-v) = -totalCost G H C v := by
  simp [totalCost_def, investmentCost_def, operationalCost_def, Finset.sum_neg_distrib]; ring
@[simp] lemma totalCost_sub (v₁ v₂ : DispatchVars Asset Period TimeStep Reserve) :
    totalCost G H C (v₁ - v₂) = totalCost G H C v₁ - totalCost G H C v₂ := by
  simp [totalCost_def, investmentCost_def, operationalCost_def, mul_sub, Finset.sum_sub_distrib]
  ring
@[simp] lemma totalCost_smul (c : ℝ) (v : DispatchVars Asset Period TimeStep Reserve) :
    totalCost G H C (c • v) = c * totalCost G H C v := by
  simp only [totalCost_def, investmentCost_smul, operationalCost_smul]; ring
end OperationalAndTotal

/-! ### Feasibility and optimality predicates (LP relaxation and MILP) -/

section DomainPredicates
variable {Asset Period TimeStep Reserve : Type*} (v : DispatchVars Asset Period TimeStep Reserve)

/-- Nonnegativity domain predicate on reserve, units-on, and investment variables. -/
def IsNonnegDomain : Prop :=
  (∀ y a r k t, 0 ≤ v.reserve y a r k t) ∧ (∀ y a k t, 0 ≤ v.unitsOn y a k t) ∧
    ∀ y a, 0 ≤ v.unitsInv y a
lemma isNonnegDomain_def : IsNonnegDomain v =
    ((∀ y a r k t, 0 ≤ v.reserve y a r k t) ∧ (∀ y a k t, 0 ≤ v.unitsOn y a k t) ∧
      ∀ y a, 0 ≤ v.unitsInv y a) := rfl
@[simp, grind =] lemma isNonnegDomain_iff : IsNonnegDomain v ↔
    (∀ y a r k t, 0 ≤ v.reserve y a r k t) ∧ (∀ y a k t, 0 ≤ v.unitsOn y a k t) ∧
      ∀ y a, 0 ≤ v.unitsInv y a := Iff.rfl
/-- Integrality condition for unit commitment and investment variables (Section 2.5). -/
def IsIntegralDispatch : Prop :=
  (∀ y a k t, ∃ z : ℤ, (z : ℝ) = v.unitsOn y a k t) ∧ ∀ y a, ∃ z : ℤ, (z : ℝ) = v.unitsInv y a
lemma isIntegralDispatch_def : IsIntegralDispatch v =
    ((∀ y a k t, ∃ z : ℤ, (z : ℝ) = v.unitsOn y a k t) ∧
      ∀ y a, ∃ z : ℤ, (z : ℝ) = v.unitsInv y a) := rfl
@[simp, grind =] lemma isIntegralDispatch_iff : IsIntegralDispatch v ↔
    (∀ y a k t, ∃ z : ℤ, (z : ℝ) = v.unitsOn y a k t) ∧
      ∀ y a, ∃ z : ℤ, (z : ℝ) = v.unitsInv y a := Iff.rfl
/-- Characterization of `IsIntegralDispatch` via membership in `intPoints`. -/
theorem isIntegralDispatch_iff_intPoints : IsIntegralDispatch v ↔
    (∀ y a k, v.unitsOn y a k ∈ intPoints TimeStep) ∧ ∀ y, v.unitsInv y ∈ intPoints Asset := by
  simp only [isIntegralDispatch_iff, mem_intPoints_iff]
section Projections
variable {v}
theorem IsNonnegDomain.reserve_nonneg (h : IsNonnegDomain v)
    (y : ℕ) (a : Asset) (r : Reserve) (k : Period) (t : TimeStep) :
    0 ≤ v.reserve y a r k t := h.1 y a r k t
theorem IsNonnegDomain.unitsOn_nonneg (h : IsNonnegDomain v)
    (y : ℕ) (a : Asset) (k : Period) (t : TimeStep) : 0 ≤ v.unitsOn y a k t := h.2.1 y a k t
theorem IsNonnegDomain.unitsInv_nonneg (h : IsNonnegDomain v) (y : ℕ) (a : Asset) :
    0 ≤ v.unitsInv y a := h.2.2 y a
theorem IsIntegralDispatch.unitsOn_int (h : IsIntegralDispatch v)
    (y : ℕ) (a : Asset) (k : Period) (t : TimeStep) :
    ∃ z : ℤ, (z : ℝ) = v.unitsOn y a k t := h.1 y a k t
theorem IsIntegralDispatch.unitsInv_int (h : IsIntegralDispatch v) (y : ℕ) (a : Asset) :
    ∃ z : ℤ, (z : ℝ) = v.unitsInv y a := h.2 y a
end Projections
end DomainPredicates

section ProblemFeasibilityAndOptimality
variable {Asset Period TimeStep AuxStep Reserve : Type*} [Fintype Asset]
  (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
  (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
  (v : DispatchVars Asset Period TimeStep Reserve)

/-- Continuous LP relaxation feasibility: conjunction of Eqs. (1)–(7) and zero investment outside
`G.investable`. -/
def IsLPFeasible : Prop :=
  AssetBalanceConstraint G H C v ∧ MaxProdConstraint G H C v ∧ MinProdConstraint G H C v ∧
    ReserveReqConstraint H C v ∧ AssetWithInvConstraint G H C v ∧ InvPotentialConstraint G H C v ∧
    AssetWithoutInvConstraint G H C v ∧ ZeroInvOutsideInvestable G v
lemma isLPFeasible_def : IsLPFeasible G H C v =
    (AssetBalanceConstraint G H C v ∧ MaxProdConstraint G H C v ∧ MinProdConstraint G H C v ∧
      ReserveReqConstraint H C v ∧ AssetWithInvConstraint G H C v ∧
      InvPotentialConstraint G H C v ∧ AssetWithoutInvConstraint G H C v ∧
      ZeroInvOutsideInvestable G v) := rfl
@[simp, grind =] lemma isLPFeasible_iff : IsLPFeasible G H C v ↔
    AssetBalanceConstraint G H C v ∧ MaxProdConstraint G H C v ∧ MinProdConstraint G H C v ∧
      ReserveReqConstraint H C v ∧ AssetWithInvConstraint G H C v ∧
      InvPotentialConstraint G H C v ∧ AssetWithoutInvConstraint G H C v ∧
      ZeroInvOutsideInvestable G v := Iff.rfl
/-- Mixed-integer linear program (MILP) feasibility: LP feasibility together with integrality of
`unitsOn` and `unitsInv`. -/
def IsMILPFeasible : Prop := IsLPFeasible G H C v ∧ IsIntegralDispatch v
lemma isMILPFeasible_def :
    IsMILPFeasible G H C v = (IsLPFeasible G H C v ∧ IsIntegralDispatch v) := rfl
@[simp, grind =] lemma isMILPFeasible_iff :
    IsMILPFeasible G H C v ↔ IsLPFeasible G H C v ∧ IsIntegralDispatch v := Iff.rfl
/-- Global optimality for the continuous LP relaxation (Eq. (8)). -/
def IsLPOptimal : Prop :=
  IsLPFeasible G H C v ∧ ∀ v', IsLPFeasible G H C v' → totalCost G H C v ≤ totalCost G H C v'
lemma isLPOptimal_def : IsLPOptimal G H C v = (IsLPFeasible G H C v ∧
    ∀ v', IsLPFeasible G H C v' → totalCost G H C v ≤ totalCost G H C v') := rfl
@[simp, grind =] lemma isLPOptimal_iff : IsLPOptimal G H C v ↔ IsLPFeasible G H C v ∧
    ∀ v', IsLPFeasible G H C v' → totalCost G H C v ≤ totalCost G H C v' := Iff.rfl
/-- Global optimality for the MILP formulation (Eq. (8)). -/
def IsMILPOptimal : Prop :=
  IsMILPFeasible G H C v ∧ ∀ v', IsMILPFeasible G H C v' → totalCost G H C v ≤ totalCost G H C v'
lemma isMILPOptimal_def : IsMILPOptimal G H C v = (IsMILPFeasible G H C v ∧
    ∀ v', IsMILPFeasible G H C v' → totalCost G H C v ≤ totalCost G H C v') := rfl
@[simp, grind =] lemma isMILPOptimal_iff : IsMILPOptimal G H C v ↔ IsMILPFeasible G H C v ∧
    ∀ v', IsMILPFeasible G H C v' → totalCost G H C v ≤ totalCost G H C v' := Iff.rfl
/-- Global optimality for the continuous LP relaxation restricted to `IsNonnegDomain`. -/
def IsNonnegLPOptimal : Prop :=
  IsLPFeasible G H C v ∧ IsNonnegDomain v ∧
    ∀ v', IsLPFeasible G H C v' → IsNonnegDomain v' → totalCost G H C v ≤ totalCost G H C v'
lemma isNonnegLPOptimal_def : IsNonnegLPOptimal G H C v = (IsLPFeasible G H C v ∧ IsNonnegDomain v ∧
    ∀ v', IsLPFeasible G H C v' → IsNonnegDomain v' → totalCost G H C v ≤ totalCost G H C v') := rfl
@[simp, grind =] lemma isNonnegLPOptimal_iff : IsNonnegLPOptimal G H C v ↔
    IsLPFeasible G H C v ∧ IsNonnegDomain v ∧
      ∀ v', IsLPFeasible G H C v' → IsNonnegDomain v' → totalCost G H C v ≤ totalCost G H C v' :=
  Iff.rfl
/-- Global optimality for the MILP formulation restricted to `IsNonnegDomain`. -/
def IsNonnegMILPOptimal : Prop :=
  IsMILPFeasible G H C v ∧ IsNonnegDomain v ∧
    ∀ v', IsMILPFeasible G H C v' → IsNonnegDomain v' → totalCost G H C v ≤ totalCost G H C v'
lemma isNonnegMILPOptimal_def : IsNonnegMILPOptimal G H C v = (IsMILPFeasible G H C v ∧
    IsNonnegDomain v ∧ ∀ v', IsMILPFeasible G H C v' → IsNonnegDomain v' →
      totalCost G H C v ≤ totalCost G H C v') := rfl
@[simp, grind =] lemma isNonnegMILPOptimal_iff : IsNonnegMILPOptimal G H C v ↔
    IsMILPFeasible G H C v ∧ IsNonnegDomain v ∧
      ∀ v', IsMILPFeasible G H C v' → IsNonnegDomain v' → totalCost G H C v ≤ totalCost G H C v' :=
  Iff.rfl

section Projections
variable {G} {H} {C} {v}

theorem IsLPFeasible.assetBalance (h : IsLPFeasible G H C v) : AssetBalanceConstraint G H C v := h.1
theorem IsLPFeasible.maxProd (h : IsLPFeasible G H C v) : MaxProdConstraint G H C v := h.2.1
theorem IsLPFeasible.minProd (h : IsLPFeasible G H C v) : MinProdConstraint G H C v := h.2.2.1
theorem IsLPFeasible.reserveReq (h : IsLPFeasible G H C v) : ReserveReqConstraint H C v := h.2.2.2.1
theorem IsLPFeasible.assetWithInv (h : IsLPFeasible G H C v) :
    AssetWithInvConstraint G H C v := h.2.2.2.2.1
theorem IsLPFeasible.invPotential (h : IsLPFeasible G H C v) :
    InvPotentialConstraint G H C v := h.2.2.2.2.2.1
theorem IsLPFeasible.assetWithoutInv (h : IsLPFeasible G H C v) :
    AssetWithoutInvConstraint G H C v := h.2.2.2.2.2.2.1
theorem IsLPFeasible.zeroInvOutsideInvestable (h : IsLPFeasible G H C v) :
    ZeroInvOutsideInvestable G v := h.2.2.2.2.2.2.2
theorem IsMILPFeasible.isLPFeasible (h : IsMILPFeasible G H C v) : IsLPFeasible G H C v := h.1
theorem IsMILPFeasible.isIntegralDispatch (h : IsMILPFeasible G H C v) :
    IsIntegralDispatch v := h.2
theorem IsLPOptimal.isLPFeasible (h : IsLPOptimal G H C v) : IsLPFeasible G H C v := h.1
theorem IsLPOptimal.le_of_isLPFeasible (h : IsLPOptimal G H C v)
    {v' : DispatchVars Asset Period TimeStep Reserve} (hv' : IsLPFeasible G H C v') :
    totalCost G H C v ≤ totalCost G H C v' := h.2 v' hv'
theorem IsLPOptimal.isMinOn (h : IsLPOptimal G H C v) :
    IsMinOn (totalCost G H C) {w | IsLPFeasible G H C w} v := fun _ hw ↦ h.le_of_isLPFeasible hw
theorem IsLPOptimal.isMILPOptimal_of_isIntegralDispatch (hopt : IsLPOptimal G H C v)
    (hint : IsIntegralDispatch v) : IsMILPOptimal G H C v :=
  ⟨⟨hopt.isLPFeasible, hint⟩, fun _ hv' ↦ hopt.le_of_isLPFeasible hv'.isLPFeasible⟩
theorem IsMILPOptimal.isMILPFeasible (h : IsMILPOptimal G H C v) : IsMILPFeasible G H C v := h.1
theorem IsMILPOptimal.le_of_isMILPFeasible (h : IsMILPOptimal G H C v)
    {v' : DispatchVars Asset Period TimeStep Reserve} (hv' : IsMILPFeasible G H C v') :
    totalCost G H C v ≤ totalCost G H C v' := h.2 v' hv'
theorem IsMILPOptimal.isMinOn (h : IsMILPOptimal G H C v) :
    IsMinOn (totalCost G H C) {w | IsMILPFeasible G H C w} v := fun _ hw ↦ h.le_of_isMILPFeasible hw
theorem IsNonnegLPOptimal.isLPFeasible (h : IsNonnegLPOptimal G H C v) :
    IsLPFeasible G H C v := h.1
theorem IsNonnegLPOptimal.isNonnegDomain (h : IsNonnegLPOptimal G H C v) : IsNonnegDomain v := h.2.1
theorem IsNonnegLPOptimal.le_of_isLPFeasible (h : IsNonnegLPOptimal G H C v)
    {v' : DispatchVars Asset Period TimeStep Reserve}
    (hv' : IsLPFeasible G H C v') (hnn' : IsNonnegDomain v') :
    totalCost G H C v ≤ totalCost G H C v' := h.2.2 v' hv' hnn'
theorem IsNonnegLPOptimal.isMinOn (h : IsNonnegLPOptimal G H C v) :
    IsMinOn (totalCost G H C) {w | IsLPFeasible G H C w ∧ IsNonnegDomain w} v :=
  fun _ ⟨hw, hnn⟩ ↦ h.le_of_isLPFeasible hw hnn
theorem IsNonnegLPOptimal.isNonnegMILPOptimal_of_isIntegralDispatch
    (hopt : IsNonnegLPOptimal G H C v) (hint : IsIntegralDispatch v) :
    IsNonnegMILPOptimal G H C v :=
  ⟨⟨hopt.isLPFeasible, hint⟩, hopt.isNonnegDomain,
    fun _ hv' hnn' ↦ hopt.le_of_isLPFeasible hv'.isLPFeasible hnn'⟩
theorem IsNonnegMILPOptimal.isMILPFeasible (h : IsNonnegMILPOptimal G H C v) :
    IsMILPFeasible G H C v := h.1
theorem IsNonnegMILPOptimal.isNonnegDomain (h : IsNonnegMILPOptimal G H C v) :
    IsNonnegDomain v := h.2.1
theorem IsNonnegMILPOptimal.le_of_isMILPFeasible (h : IsNonnegMILPOptimal G H C v)
    {v' : DispatchVars Asset Period TimeStep Reserve}
    (hv' : IsMILPFeasible G H C v') (hnn' : IsNonnegDomain v') :
    totalCost G H C v ≤ totalCost G H C v' := h.2.2 v' hv' hnn'
theorem IsNonnegMILPOptimal.isMinOn (h : IsNonnegMILPOptimal G H C v) :
    IsMinOn (totalCost G H C) {w | IsMILPFeasible G H C w ∧ IsNonnegDomain w} v :=
  fun _ ⟨hw, hnn⟩ ↦ h.le_of_isMILPFeasible hw hnn
end Projections
end ProblemFeasibilityAndOptimality

end Optimization.Tulipa
