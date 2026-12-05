module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2310_19369.NetworkDuality

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# Network-Constrained Basis-Oriented Time Series Aggregation

Weighted representative-period aggregation, Zipkin-style aggregation lower bound, and exact
zero-error Basis-Oriented aggregation theorems (via shared optimal dual solutions and
`Finpartition.ofSetoid (Setoid.ker duals)`) for the nodal network Economic Dispatch LP `(3a)–(3f)`
from Section III-A of Cardona-Vasquez,
Klatzer, and Wogrin (`arXiv:2310.19369v1`).

## Main declarations

- `Papers.arxiv_2310_19369.nwClusterCf`, `Papers.arxiv_2310_19369.nwClusterDemand`,
  `Papers.arxiv_2310_19369.nwClusterAvg`.
- `Papers.arxiv_2310_19369.nwAggObj`, `Papers.arxiv_2310_19369.IsNwAggFeasible`,
  `Papers.arxiv_2310_19369.IsNwAggOptimal`, `Papers.arxiv_2310_19369.nwFullOptVal`,
  `Papers.arxiv_2310_19369.nwAggOptVal`.
- `Papers.arxiv_2310_19369.isNwAggFeasible_nwClusterAvg`,
  `Papers.arxiv_2310_19369.nwAggObj_nwClusterAvg`,
  `Papers.arxiv_2310_19369.nwAgg_opt_le_nwFull_opt`,
  `Papers.arxiv_2310_19369.nwAgg_exact_of_shared_dual`,
  `Papers.arxiv_2310_19369.basisOriented_nw_zero_error`.

## Source correspondence

- `bare_jrnl.tex`, Section III-A (`\label{ssec:basisNetwork}`,
  lines 749–765): centroid aggregation of `(3a)–(3f)` over `Finpartition` and exact zero-error
  Basis-Oriented TSA under shared hourly dual solutions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Cluster centroids and weighted network aggregation definitions -/

section ClusterMaps
variable {K Node W Th : Type*}

/-- Cluster-average capacity factor on a subset `C : Finset K`. -/
noncomputable def nwClusterCf (cf : K → ℝ) (C : Finset K) : ℝ := (∑ k ∈ C, cf k) / (C.card : ℝ)

lemma nwClusterCf_def (cf : K → ℝ) (C : Finset K) :
    nwClusterCf cf C = (∑ k ∈ C, cf k) / (C.card : ℝ) := rfl

@[simp, grind =]
lemma nwClusterCf_apply (cf : K → ℝ) (C : Finset K) :
    nwClusterCf cf C = (∑ k ∈ C, cf k) / (C.card : ℝ) := rfl

/-- Cluster-average nodal demand on a subset `C : Finset K`. -/
noncomputable def nwClusterDemand (demand : K → Node → ℝ) (C : Finset K) (i : Node) : ℝ :=
  (∑ k ∈ C, demand k i) / (C.card : ℝ)

lemma nwClusterDemand_def (demand : K → Node → ℝ) (C : Finset K) (i : Node) :
    nwClusterDemand demand C i = (∑ k ∈ C, demand k i) / (C.card : ℝ) := rfl

@[simp, grind =]
lemma nwClusterDemand_apply (demand : K → Node → ℝ) (C : Finset K) (i : Node) :
    nwClusterDemand demand C i = (∑ k ∈ C, demand k i) / (C.card : ℝ) := rfl

/-- Cluster-averaged dispatch schedule constructed from an hourly schedule `x`. -/
noncomputable def nwClusterAvg (x : K → NwHourlyDispatch Node W Th) (C : Finset K) :
    NwHourlyDispatch Node W Th where
  pW := fun w ↦ (∑ k ∈ C, (x k).pW w) / (C.card : ℝ)
  pT := fun t ↦ (∑ k ∈ C, (x k).pT t) / (C.card : ℝ)
  nsp := fun i ↦ (∑ k ∈ C, (x k).nsp i) / (C.card : ℝ)
  f := fun i j ↦ (∑ k ∈ C, (x k).f i j) / (C.card : ℝ)

lemma nwClusterAvg_def (x : K → NwHourlyDispatch Node W Th) (C : Finset K) :
    nwClusterAvg x C =
      { pW := fun w ↦ (∑ k ∈ C, (x k).pW w) / (C.card : ℝ)
        pT := fun t ↦ (∑ k ∈ C, (x k).pT t) / (C.card : ℝ)
        nsp := fun i ↦ (∑ k ∈ C, (x k).nsp i) / (C.card : ℝ)
        f := fun i j ↦ (∑ k ∈ C, (x k).f i j) / (C.card : ℝ) } := rfl

private lemma card_mul_sum_div {ι : Type*} (C : Finset K) (s : Finset ι) (a : ι → ℝ)
    (g : K → ι → ℝ) (hcne : (C.card : ℝ) ≠ 0) : (C.card : ℝ) * ∑ i ∈ s,
      a i * ((∑ k ∈ C, g k i) / (C.card : ℝ)) = ∑ k ∈ C, ∑ i ∈ s, a i * g k i := by
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (C.card : ℝ) * (a i * ((∑ k ∈ C, g k i) / (C.card : ℝ))) =
      a i * ((C.card : ℝ) * ((∑ k ∈ C, g k i) / (C.card : ℝ))) by ring,
    mul_div_cancel₀ _ hcne, Finset.mul_sum]

private lemma sum_ite_bus_div {ι : Type*} [Fintype ι] (C : Finset K) (bus : ι → Node) (i : Node)
    (g : K → ι → ℝ) :
    let _ := Classical.decEq Node
    (∑ u, if bus u = i then (∑ k ∈ C, g k u) / (C.card : ℝ) else 0) =
      (∑ k ∈ C, ∑ u, if bus u = i then g k u else 0) / (C.card : ℝ) := by
  classical
  intro _; rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp

end ClusterMaps

/-! ### 2. Aggregation lower bound and exact Basis-Oriented network TSA -/

section ClusterAlgebra
variable {K Node W Th : Type*} [Fintype Node] [Fintype W] [Fintype Th]

private lemma card_mul_nwHourlyObj_clusterAvg (net : NodalNetwork Node W Th)
    (x : K → NwHourlyDispatch Node W Th) {C : Finset K} (hcne : (C.card : ℝ) ≠ 0) :
    (C.card : ℝ) * nwHourlyObj net (nwClusterAvg x C) = ∑ k ∈ C, nwHourlyObj net (x k) := by
  simp only [nwHourlyObj_def, nwClusterAvg_def]
  have hf : (C.card : ℝ) * ∑ i, ∑ j, net.cN * ((∑ k ∈ C, (x k).f j i) / (C.card : ℝ)) =
      ∑ k ∈ C, ∑ i, ∑ j, net.cN * (x k).f j i := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ card_mul_sum_div C Finset.univ (fun _ ↦ net.cN)
      (fun k j ↦ (x k).f j i) hcne).trans Finset.sum_comm
  rw [mul_add, mul_add, mul_add, card_mul_sum_div C Finset.univ net.cW (fun k w ↦ (x k).pW w) hcne,
    card_mul_sum_div C Finset.univ net.cT (fun k t ↦ (x k).pT t) hcne,
    card_mul_sum_div C Finset.univ (fun _ ↦ net.cNsp) (fun k i ↦ (x k).nsp i) hcne, hf]
  simp only [Finset.sum_add_distrib]

private lemma nwHourlyDualObj_cluster (net : NodalNetwork Node W Th) (cf : K → ℝ)
    (demand : K → Node → ℝ) (d : NwHourlyDual Node W Th) {C : Finset K} (hC : (0 : ℝ) < C.card) :
    (C.card : ℝ) * nwHourlyDualObj net (nwClusterCf cf C) (nwClusterDemand demand C) d =
      ∑ k ∈ C, nwHourlyDualObj net (cf k) (demand k) d := by
  have hcne : (C.card : ℝ) ≠ 0 := hC.ne'
  simp only [nwHourlyDualObj_def, nwClusterCf_apply, nwClusterDemand_apply]
  have h2 : (C.card : ℝ) * ∑ w, ((net.cW w - d.lam (net.windBus w) + d.muW w) * net.pWMin w -
        d.muW w * (((∑ k ∈ C, cf k) / (C.card : ℝ)) * net.pWMax w)) = ∑ k ∈ C, ∑ w,
      ((net.cW w - d.lam (net.windBus w) + d.muW w) * net.pWMin w -
        d.muW w * (cf k * net.pWMax w)) := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    refine congrArg₂ (· - ·) rfl ?_
    rw [show (C.card : ℝ) * (d.muW w * (((∑ k ∈ C, cf k) / (C.card : ℝ)) * net.pWMax w)) =
        (d.muW w * net.pWMax w) * ((C.card : ℝ) * ((∑ k ∈ C, cf k) / (C.card : ℝ))) by ring,
      mul_div_cancel₀ _ hcne, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hconst : ∀ a : ℝ, (C.card : ℝ) * a = ∑ _k ∈ C, a := fun a ↦ by simp
  rw [mul_sub, mul_sub, mul_sub, mul_add, mul_add, card_mul_sum_div C Finset.univ d.lam demand hcne,
    h2, hconst (∑ t, ((net.cT t - d.lam (net.thermBus t) + d.muT t) * net.pTMin t -
      d.muT t * net.pTMax t)), hconst (∑ i, d.nuOut i * net.outCap i),
    hconst (∑ i, d.nuIn i * net.inCap i), hconst (∑ i, ∑ j, d.muLine i j * net.lineCap i j)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

end ClusterAlgebra

section Aggregation
variable {K Node W Th : Type*} [Fintype K] [DecidableEq K]
  [Fintype Node] [Fintype W] [Fintype Th]

/-- Weighted aggregated network ED objective over a partition `P` of `Finset.univ : Finset K`. -/
def nwAggObj (net : NodalNetwork Node W Th) (P : Finpartition (Finset.univ : Finset K))
    (xAgg : Finset K → NwHourlyDispatch Node W Th) : ℝ :=
  ∑ C ∈ P.parts, (C.card : ℝ) * nwHourlyObj net (xAgg C)

lemma nwAggObj_def (net : NodalNetwork Node W Th)
    (P : Finpartition (Finset.univ : Finset K)) (xAgg : Finset K → NwHourlyDispatch Node W Th) :
    nwAggObj net P xAgg = ∑ C ∈ P.parts, (C.card : ℝ) * nwHourlyObj net (xAgg C) := rfl

/-- Feasibility of a representative-period schedule `xAgg` for the aggregated network ED LP
over `P`. -/
def IsNwAggFeasible (net : NodalNetwork Node W Th)
    (P : Finpartition (Finset.univ : Finset K)) (cf : K → ℝ) (demand : K → Node → ℝ)
    (xAgg : Finset K → NwHourlyDispatch Node W Th) : Prop :=
  ∀ C ∈ P.parts, IsNwHourlyFeasible net (nwClusterCf cf C) (nwClusterDemand demand C) (xAgg C)

@[simp, grind =]
lemma isNwAggFeasible_iff {net : NodalNetwork Node W Th}
    {P : Finpartition (Finset.univ : Finset K)} {cf : K → ℝ} {demand : K → Node → ℝ}
    {xAgg : Finset K → NwHourlyDispatch Node W Th} : IsNwAggFeasible net P cf demand xAgg ↔
      ∀ C ∈ P.parts, IsNwHourlyFeasible net (nwClusterCf cf C) (nwClusterDemand demand C)
        (xAgg C) := Iff.rfl

/-- Optimality of a representative-period schedule `xAgg` for the aggregated network ED LP
over `P`. -/
def IsNwAggOptimal (net : NodalNetwork Node W Th)
    (P : Finpartition (Finset.univ : Finset K)) (cf : K → ℝ) (demand : K → Node → ℝ)
    (xAgg : Finset K → NwHourlyDispatch Node W Th) : Prop :=
  IsNwAggFeasible net P cf demand xAgg ∧
    ∀ xAgg', IsNwAggFeasible net P cf demand xAgg' → nwAggObj net P xAgg ≤ nwAggObj net P xAgg'

@[simp, grind =]
lemma isNwAggOptimal_iff {net : NodalNetwork Node W Th}
    {P : Finpartition (Finset.univ : Finset K)} {cf : K → ℝ} {demand : K → Node → ℝ}
    {xAgg : Finset K → NwHourlyDispatch Node W Th} : IsNwAggOptimal net P cf demand xAgg ↔
      IsNwAggFeasible net P cf demand xAgg ∧ ∀ xAgg', IsNwAggFeasible net P cf demand xAgg' →
        nwAggObj net P xAgg ≤ nwAggObj net P xAgg' := Iff.rfl

/-- Optimal objective value (`sInf`) of the full network-constrained economic dispatch LP. -/
noncomputable def nwFullOptVal (net : NodalNetwork Node W Th) (cf : K → ℝ)
    (demand : K → Node → ℝ) : ℝ :=
  sInf ((nwFullObj net) '' {x | IsNwFullFeasible net cf demand x})

omit [DecidableEq K] in
lemma nwFullOptVal_def (net : NodalNetwork Node W Th) (cf : K → ℝ) (demand : K → Node → ℝ) :
    nwFullOptVal net cf demand =
      sInf ((nwFullObj net) '' {x | IsNwFullFeasible net cf demand x}) := rfl

/-- Optimal objective value (`sInf`) of the weighted aggregated network ED LP over partition `P`.
-/
noncomputable def nwAggOptVal (net : NodalNetwork Node W Th)
    (P : Finpartition (Finset.univ : Finset K)) (cf : K → ℝ) (demand : K → Node → ℝ) : ℝ :=
  sInf ((nwAggObj net P) '' {xAgg | IsNwAggFeasible net P cf demand xAgg})

lemma nwAggOptVal_def (net : NodalNetwork Node W Th)
    (P : Finpartition (Finset.univ : Finset K)) (cf : K → ℝ) (demand : K → Node → ℝ) :
    nwAggOptVal net P cf demand =
      sInf ((nwAggObj net P) '' {xAgg | IsNwAggFeasible net P cf demand xAgg}) := rfl

private lemma part_card_pos_of_mem {P : Finpartition (Finset.univ : Finset K)} {C : Finset K}
    (hC : C ∈ P.parts) : (0 : ℝ) < (C.card : ℝ) :=
  Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hC)).card_pos

private lemma sum_parts_eq_univ (P : Finpartition (Finset.univ : Finset K))
    (g : K → ℝ) : ∑ C ∈ P.parts, ∑ k ∈ C, g k = ∑ k : K, g k := by
  have hb : P.parts.biUnion id = Finset.univ := P.biUnion_parts
  calc ∑ C ∈ P.parts, ∑ k ∈ C, g k
      = ∑ k ∈ P.parts.biUnion id, g k := (Finset.sum_biUnion P.supIndep.pairwiseDisjoint).symm
    _ = ∑ k : K, g k := by rw [hb]

/-- Averaging any full-feasible hourly dispatch over the parts of `P` yields an aggregated-feasible
representative-period dispatch. -/
theorem isNwAggFeasible_nwClusterAvg {net : NodalNetwork Node W Th}
    {P : Finpartition (Finset.univ : Finset K)} {cf : K → ℝ} {demand : K → Node → ℝ}
    {x : K → NwHourlyDispatch Node W Th} (hx : IsNwFullFeasible net cf demand x) :
    IsNwAggFeasible net P cf demand (nwClusterAvg x) := by
  intro C hC; have hcpos : (0 : ℝ) < (C.card : ℝ) := part_card_pos_of_mem hC
  have hle_div {f : K → ℝ} {b : ℝ} (h : ∀ k ∈ C, b ≤ f k) : b ≤ (∑ k ∈ C, f k) / (C.card : ℝ) :=
    (le_div_iff₀ hcpos).mpr (by simpa [mul_comm] using Finset.sum_le_sum h)
  have hdiv_le {f : K → ℝ} {b : ℝ} (h : ∀ k ∈ C, f k ≤ b) : (∑ k ∈ C, f k) / (C.card : ℝ) ≤ b :=
    (div_le_iff₀ hcpos).mpr (by simpa [mul_comm] using Finset.sum_le_sum h)
  refine ⟨fun w ↦ ⟨hle_div fun k _ ↦ ((hx k).1 w).1, ?_⟩,
    fun t ↦ ⟨hle_div fun k _ ↦ ((hx k).2.1 t).1, hdiv_le fun k _ ↦ ((hx k).2.1 t).2⟩,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ div_nonneg (Finset.sum_nonneg fun k _ ↦ (hx k).2.2.2.2.2.1 i) hcpos.le,
    fun i j ↦ ⟨div_nonneg (Finset.sum_nonneg fun k _ ↦ ((hx k).2.2.2.2.2.2 i j).1) hcpos.le,
      hdiv_le fun k _ ↦ ((hx k).2.2.2.2.2.2 i j).2⟩⟩
  · rw [nwClusterAvg_def, nwClusterCf_apply, div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hcpos).mpr <|
      (Finset.sum_le_sum fun k _ ↦ ((hx k).1 w).2).trans_eq (Finset.sum_mul _ _ _).symm
  · have hsum_div (g : K → Node → ℝ) :
        (∑ j, (∑ k ∈ C, g k j) / (C.card : ℝ)) = (∑ k ∈ C, ∑ j, g k j) / (C.card : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_comm]
    rw [nwBusGen_def]; dsimp only [nwClusterAvg, nwClusterDemand]
    rw [hsum_div (fun k j ↦ (x k).f j i), hsum_div (fun k j ↦ (x k).f i j),
      sum_ite_bus_div C net.windBus i (fun k w ↦ (x k).pW w),
      sum_ite_bus_div C net.thermBus i (fun k t ↦ (x k).pT t)]
    simp_rw [← sub_div, ← add_div]; refine congrArg (· / (C.card : ℝ)) ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simpa [nwBusGen_def] using (hx k).2.2.1 i
  · simp_rw [nwClusterAvg, ← Finset.sum_div]; rw [Finset.sum_comm]
    exact hdiv_le fun k _ ↦ (hx k).2.2.2.1 i
  · simp_rw [nwClusterAvg, ← Finset.sum_div]; rw [Finset.sum_comm]
    exact hdiv_le fun k _ ↦ (hx k).2.2.2.2.1 i

/-- Cluster-averaging preserves the total network ED objective exactly. -/
theorem nwAggObj_nwClusterAvg (net : NodalNetwork Node W Th)
    (P : Finpartition (Finset.univ : Finset K)) (x : K → NwHourlyDispatch Node W Th) :
    nwAggObj net P (nwClusterAvg x) = nwFullObj net x := by
  classical
  rw [nwAggObj_def, nwFullObj_eq_sum_nwHourlyObj,
    ← sum_parts_eq_univ P (fun k ↦ nwHourlyObj net (x k))]
  exact Finset.sum_congr rfl fun C hC ↦
    card_mul_nwHourlyObj_clusterAvg net x (part_card_pos_of_mem hC).ne'

/-- **Universal aggregation lower bound**: for every partition `P` of the time horizon, the
optimal objective value of the weighted aggregated network ED LP is at most the optimal objective
value of the full network ED LP. -/
theorem nwAgg_opt_le_nwFull_opt (net : NodalNetwork Node W Th)
    (P : Finpartition (Finset.univ : Finset K)) (cf : K → ℝ) (demand : K → Node → ℝ)
    (hfeas : ∃ x, IsNwFullFeasible net cf demand x) :
    nwAggOptVal net P cf demand ≤ nwFullOptVal net cf demand := by
  obtain ⟨x₀, hx₀⟩ := hfeas; obtain ⟨d₀, hd₀⟩ := exists_isNwHourlyDualFeasible net
  have hne : ((nwFullObj net) '' {x | IsNwFullFeasible net cf demand x}).Nonempty :=
    ⟨nwFullObj net x₀, x₀, hx₀, rfl⟩
  have hbdd_agg :
      BddBelow ((nwAggObj net P) '' {xAgg | IsNwAggFeasible net P cf demand xAgg}) := by
    refine ⟨∑ C ∈ P.parts, (C.card : ℝ) *
      nwHourlyDualObj net (nwClusterCf cf C) (nwClusterDemand demand C) d₀, ?_⟩
    rintro _ ⟨xAgg, hxAgg, rfl⟩; rw [nwAggObj_def]
    exact Finset.sum_le_sum fun C hC ↦
      mul_le_mul_of_nonneg_left (nwHourly_weak_duality (hxAgg C hC) hd₀)
        (part_card_pos_of_mem hC).le
  rw [nwAggOptVal_def, nwFullOptVal_def]; refine le_csInf hne ?_
  rintro _ ⟨x, hx, rfl⟩
  calc sInf ((nwAggObj net P) '' {xAgg | IsNwAggFeasible net P cf demand xAgg})
      ≤ nwAggObj net P (nwClusterAvg x) :=
        csInf_le hbdd_agg ⟨nwClusterAvg x, isNwAggFeasible_nwClusterAvg hx, rfl⟩
    _ = nwFullObj net x := nwAggObj_nwClusterAvg net P x

/-- **Exact zero-error network Basis-Oriented TSA theorem**: if `x` is optimal for the full
network ED LP and on every cluster `C ∈ P.parts` there exists a single hourly dual solution that
is dual-optimal for every hour `k ∈ C`, then the cluster-averaged schedule `nwClusterAvg x` is
optimal for the aggregated network ED LP and achieves exact zero objective error. -/
theorem nwAgg_exact_of_shared_dual (net : NodalNetwork Node W Th)
    (P : Finpartition (Finset.univ : Finset K)) (cf : K → ℝ) (demand : K → Node → ℝ)
    (x : K → NwHourlyDispatch Node W Th) (hx : IsNwFullOptimal net cf demand x)
    (hd : ∀ C ∈ P.parts, ∃ d, ∀ k ∈ C, IsNwHourlyDualOptimal net (cf k) (demand k) d) :
    IsNwAggOptimal net P cf demand (nwClusterAvg x) ∧
      nwAggObj net P (nwClusterAvg x) = nwFullObj net x ∧
      nwAggOptVal net P cf demand = nwFullOptVal net cf demand := by
  classical
  have hx_hr := (isNwFullOptimal_iff_forall_isNwHourlyOptimal net cf demand x).mp hx
  have hagg_feas : IsNwAggFeasible net P cf demand (nwClusterAvg x) :=
    isNwAggFeasible_nwClusterAvg hx.1
  have hcluster_opt : ∀ C ∈ P.parts, ∀ y,
      IsNwHourlyFeasible net (nwClusterCf cf C) (nwClusterDemand demand C) y →
      nwHourlyObj net (nwClusterAvg x C) ≤ nwHourlyObj net y := by
    intro C hC y hy; obtain ⟨d, hdC⟩ := hd C hC
    have hcpos : (0 : ℝ) < (C.card : ℝ) := part_card_pos_of_mem hC
    have hk_gap : ∀ k ∈ C, nwHourlyObj net (x k) = nwHourlyDualObj net (cf k) (demand k) d := by
      intro k hk; obtain ⟨d', hd', _⟩ := exists_nwHourlyDualOptimal_of_isNwHourlyOptimal (hx_hr k)
      have h1 := (hdC k hk).2 d' hd'.1; have h2 := hd'.2 d (hdC k hk).1; linarith
    have hcard_eq : (C.card : ℝ) * nwHourlyObj net (nwClusterAvg x C) =
        (C.card : ℝ) * nwHourlyDualObj net (nwClusterCf cf C) (nwClusterDemand demand C) d := by
      rw [card_mul_nwHourlyObj_clusterAvg net x hcpos.ne',
        nwHourlyDualObj_cluster net cf demand d hcpos]
      exact Finset.sum_congr rfl hk_gap
    have hobj_eq := mul_left_cancel₀ hcpos.ne' hcard_eq
    obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hC)
    linarith [nwHourly_weak_duality hy (hdC k₀ hk₀).1]
  have hagg_opt : IsNwAggOptimal net P cf demand (nwClusterAvg x) := ⟨hagg_feas, fun xAgg' hx' ↦ by
    rw [nwAggObj_def, nwAggObj_def]; exact Finset.sum_le_sum fun C hC ↦ mul_le_mul_of_nonneg_left
      (hcluster_opt C hC (xAgg' C) (hx' C hC)) (part_card_pos_of_mem hC).le⟩
  have hobj_eq := nwAggObj_nwClusterAvg net P x
  have hfull_val : nwFullOptVal net cf demand = nwFullObj net x := by
    rw [nwFullOptVal_def]; exact (show IsLeast ((nwFullObj net) ''
      {x' | IsNwFullFeasible net cf demand x'}) (nwFullObj net x) from
      ⟨⟨x, hx.1, rfl⟩, fun _ ⟨_, hx', h⟩ ↦ h ▸ hx.2 _ hx'⟩).csInf_eq
  have hagg_val : nwAggOptVal net P cf demand = nwAggObj net P (nwClusterAvg x) := by
    rw [nwAggOptVal_def]; exact (show IsLeast ((nwAggObj net P) ''
      {xAgg | IsNwAggFeasible net P cf demand xAgg}) (nwAggObj net P (nwClusterAvg x)) from
      ⟨⟨nwClusterAvg x, hagg_feas, rfl⟩, fun _ ⟨_, hx', h⟩ ↦ h ▸ hagg_opt.2 _ hx'⟩).csInf_eq
  exact ⟨hagg_opt, hobj_eq, by rw [hagg_val, hfull_val, hobj_eq]⟩

/-- **Basis-Oriented Network Zero-Error Partition Theorem**: grouping hours by the fibers of
an hourly dual-optimal selector `duals : K → NwHourlyDual Node W Th` via
`Finpartition.ofSetoid (Setoid.ker duals)` yields at most `(Set.range duals).ncard`
clusters with exact zero objective aggregation error. -/
theorem basisOriented_nw_zero_error (net : NodalNetwork Node W Th)
    (cf : K → ℝ) (demand : K → Node → ℝ) (x : K → NwHourlyDispatch Node W Th)
    (hx : IsNwFullOptimal net cf demand x) (duals : K → NwHourlyDual Node W Th)
    (hduals : ∀ k, IsNwHourlyDualOptimal net (cf k) (demand k) (duals k)) :
    ∃ P : Finpartition (Finset.univ : Finset K),
      P.parts.card ≤ (Set.range duals).ncard ∧
      IsNwAggOptimal net P cf demand (nwClusterAvg x) ∧
      nwAggObj net P (nwClusterAvg x) = nwFullObj net x ∧
      nwAggOptVal net P cf demand = nwFullOptVal net cf demand := by
  classical
  let s : Setoid K := Setoid.ker duals
  let P : Finpartition (Finset.univ : Finset K) := Finpartition.ofSetoid s
  have hP : P.parts = Finset.univ.image fun a : K ↦ Finset.univ.filter fun b ↦ s.r a b := rfl
  have hrange : (Finset.univ.image duals).card = (Set.range duals).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hcard : P.parts.card ≤ (Set.range duals).ncard := by
    rw [← hrange]
    let f : NwHourlyDual Node W Th → Finset K := fun d ↦ Finset.univ.filter fun b ↦ d = duals b
    refine (Finset.card_le_card (t := (Finset.univ.image duals).image f) fun cl hcl ↦ ?_).trans
      Finset.card_image_le
    rw [hP, Finset.mem_image] at hcl; obtain ⟨a, _, rfl⟩ := hcl
    exact Finset.mem_image.mpr ⟨duals a, Finset.mem_image_of_mem duals (Finset.mem_univ a),
      by ext b; simp [f, s]⟩
  have hshared : ∀ C ∈ P.parts, ∃ d, ∀ k ∈ C, IsNwHourlyDualOptimal net (cf k) (demand k) d := by
    intro C hC; rw [hP, Finset.mem_image] at hC; obtain ⟨a, _, rfl⟩ := hC
    refine ⟨duals a, fun k hk ↦ ?_⟩
    have hEq : duals a = duals k := (Finset.mem_filter.mp hk).2
    simpa [← hEq] using hduals k
  obtain ⟨hopt, hobj, hval⟩ := nwAgg_exact_of_shared_dual net P cf demand x hx hshared
  exact ⟨P, hcard, hopt, hobj, hval⟩

end Aggregation

end Papers.arxiv_2310_19369
