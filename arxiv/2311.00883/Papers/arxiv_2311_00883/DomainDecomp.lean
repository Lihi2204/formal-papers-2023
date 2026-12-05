module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Gabriel Farcas, Rayomand P. Gundevia,
   Ramakanth Munipalli, Karen E. Willcox, "Domain decomposition for data-driven reduced modeling
   of large-scale systems", arXiv:2311.00883 (v1), https://arxiv.org/abs/2311.00883v1, DOI:
   https://doi.org/10.2514/1.J063715. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00883.SingleDomain
public import Papers.arxiv_2311_00883.Reconstruction

import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Domain-Decomposed Governing Equations and DD-k Operator Inference

This module formalizes the domain-decomposed governing full-order equations and the overlapping
domain-decomposed Operator Inference (DD-$k$ OpInf) framework from `arXiv:2311.00883v1` under
standard Lean axioms: subdomain coverings, rectangular chain and periodic annular adjacency
topologies, and the strict overlapping degree-of-freedom inequality $\sum_{i=1}^k n_i > n$;
coupled subdomain ODE systems and their equivalence with full-domain governing equations;
subdomain POD snapshot projections, coupled DD-$k$ quadratic ROMs with linear interface coupling,
operator uniqueness, and initial-condition-preserving full-domain trajectory reconstruction;
subdomain-wise and row-wise decoupling of the Tikhonov-regularized DD-$k$ OpInf least-squares
problem, closed-form block-diagonal normal-equation $\exists!$ minimizers, and exponential $m^{2k}$
versus $m^2$ hyperparameter grid scaling; and a concrete three-subdomain overlapping witness on
`Fin 6`.

## Main declarations

- `Papers.arxiv_2311_00883.rectChainAdj`, `Papers.arxiv_2311_00883.annular3Adj`,
  `Papers.arxiv_2311_00883.periodicRingAdj`,
  `Papers.arxiv_2311_00883.card_le_sum_card_of_biUnion_univ`,
  `Papers.arxiv_2311_00883.sum_card_eq_iff_pairwiseDisjoint`,
  `Papers.arxiv_2311_00883.lt_sum_card_iff_exists_inter_nonempty`.
- `Papers.arxiv_2311_00883.restrictSubdomain`, `Papers.arxiv_2311_00883.restrictSnapshots`,
  `Papers.arxiv_2311_00883.IsDdFomTrajectory`,
  `Papers.arxiv_2311_00883.isFomTrajectory_iff_isDdFomTrajectory`.
- `Papers.arxiv_2311_00883.ddProjectSnapshots`, `Papers.arxiv_2311_00883.ddQuadRomField`,
  `Papers.arxiv_2311_00883.ddSymQuadRomField`,
  `Papers.arxiv_2311_00883.ddSymQuadRomField_eq_forall_iff`,
  `Papers.arxiv_2311_00883.ddSymQuadCplRomField`,
  `Papers.arxiv_2311_00883.IsDdRomTrajectory`,
  `Papers.arxiv_2311_00883.ddReconstructTrajectory`,
  `Papers.arxiv_2311_00883.ddReconstructTrajectory_init_eq`.
- `Papers.arxiv_2311_00883.ddSubdomainObjective`,
  `Papers.arxiv_2311_00883.ddSubdomainSymObjective`,
  `Papers.arxiv_2311_00883.ddTotalSymObjective`,
  `Papers.arxiv_2311_00883.minimizer_ddTotalSymObjective_iff_forall_subdomain`,
  `Papers.arxiv_2311_00883.DdQuadCplSymParamIdx`,
  `Papers.arxiv_2311_00883.ddSubdomainQuadCplRowCoeffCount`,
  `Papers.arxiv_2311_00883.card_ddQuadCplSymParamIdx`,
  `Papers.arxiv_2311_00883.ddSubdomainQuadCplRowCoeffCount_le_of_injective`,
  `Papers.arxiv_2311_00883.ddSubdomainSymObjective_eq_sum_rows`,
  `Papers.arxiv_2311_00883.existsUnique_minimizer_ddSubdomainSymObjective`,
  `Papers.arxiv_2311_00883.existsUnique_minimizer_ddTotalSymObjective`,
  `Papers.arxiv_2311_00883.existsUnique_minimizer_ddSubdomainObjective`,
  `Papers.arxiv_2311_00883.card_hyperparamGrid`,
  `Papers.arxiv_2311_00883.sharedHyperparamGrid_lt_ddHyperparamGrid`,
  `Papers.arxiv_2311_00883.dd3BenchmarkSubdomains`.

## Source correspondence

- `\label{sec:novelty}`, `\label{fig:DD_ex}` (`DD_OpInf_final.tex`,
  lines 170–204, 261–266, 418–420): `rectChainAdj`, `annular3Adj`, `periodicRingAdj`,
  `card_le_sum_card_of_biUnion_univ`, `sum_card_eq_iff_pairwiseDisjoint`,
  `lt_sum_card_iff_exists_inter_nonempty`.
- `\label{eq:DD_FOM}` (`DD_OpInf_final.tex`, lines 180–192): `restrictSubdomain`,
  `restrictSnapshots`, `IsDdFomTrajectory`, `isFomTrajectory_iff_isDdFomTrajectory`.
- `\label{subsec:DD_OpInf}`,
  `\label{eq:DD_OpInf_time_cont}` (`DD_OpInf_final.tex`, lines 215–260, 287–298):
  `ddProjectSnapshots`, `ddQuadRomField`, `ddSymQuadRomField`,
  `ddSymQuadRomField_eq_forall_iff`, `ddSymQuadCplRomField`, `DdQuadCplSymParamIdx`,
  `ddSubdomainQuadCplRowCoeffCount`, `card_ddQuadCplSymParamIdx`,
  `ddSubdomainQuadCplRowCoeffCount_le_of_injective`, `IsDdRomTrajectory`,
  `ddReconstructTrajectory`, `ddReconstructTrajectory_init_eq`.
- `\label{eq:DD_OpInf_subdom_regularization_time_cont}` (`DD_OpInf_final.tex`, lines 267–280):
  `ddSubdomainObjective`, `ddSubdomainSymObjective`, `ddTotalSymObjective`,
  `minimizer_ddTotalSymObjective_iff_forall_subdomain`,
  `ddSubdomainSymObjective_eq_sum_rows`, `existsUnique_minimizer_ddSubdomainSymObjective`,
  `existsUnique_minimizer_ddTotalSymObjective`, `existsUnique_minimizer_ddSubdomainObjective`,
  `card_hyperparamGrid`, `sharedHyperparamGrid_lt_ddHyperparamGrid`. Note that in
  `\label{eq:DD_OpInf_subdom_regularization_time_cont}` (line 270), the quadratic penalty term is
  printed with an unbound subscript $j$ as
  $\lambda_q^{(i)} \lVert \hat{\mathbf{H}}_{i, j}\rVert_F^2$, where the interior quadratic operator
  $\hat{\mathbf{H}}_{i, i} \in \mathbb{R}^{r_i \times r_i^2}$ introduced on line 268 is intended.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2311_00883

/-! ### Part 1: Subdomain Coverings, Adjacency Topologies, and Overlapping DOF Inequality -/

/-- Three-subdomain linear-chain adjacency map `0 ↦ {1}`, `1 ↦ {0, 2}`, `2 ↦ {1}` for a
rectangular domain decomposed from left to right into three overlapping subdomains. -/
def rectChainAdj : Fin 3 → Finset (Fin 3) := ![{1}, {0, 2}, {1}]

/-- Definitional formula for `rectChainAdj`. -/
theorem rectChainAdj_def : rectChainAdj = ![{1}, {0, 2}, {1}] := rfl

/-- Evaluation of `rectChainAdj` on subdomain `0`. -/
@[simp, grind =] theorem rectChainAdj_zero : rectChainAdj 0 = {1} := rfl

/-- Evaluation of `rectChainAdj` on subdomain `1`. -/
@[simp, grind =] theorem rectChainAdj_one : rectChainAdj 1 = {0, 2} := rfl

/-- Evaluation of `rectChainAdj` on subdomain `2`. -/
@[simp, grind =] theorem rectChainAdj_two : rectChainAdj 2 = {1} := rfl

/-- Irreflexivity of `rectChainAdj`: no subdomain is adjacent to itself. -/
@[simp] theorem notMem_rectChainAdj_self (i : Fin 3) : i ∉ rectChainAdj i := by
  fin_cases i <;> decide

/-- Symmetry of `rectChainAdj`: `j ∈ rectChainAdj i ↔ i ∈ rectChainAdj j`. -/
theorem mem_rectChainAdj_comm (i j : Fin 3) : j ∈ rectChainAdj i ↔ i ∈ rectChainAdj j := by
  fin_cases i <;> fin_cases j <;> decide

/-- All-to-all three-sector annular adjacency map `i ↦ Finset.univ.erase i`, where each of the
three periodic annular sectors overlaps with the other two. -/
def annular3Adj (i : Fin 3) : Finset (Fin 3) := Finset.univ.erase i

/-- Definitional formula for `annular3Adj`. -/
theorem annular3Adj_def (i : Fin 3) : annular3Adj i = Finset.univ.erase i := rfl

/-- Membership characterization for `annular3Adj`. -/
@[simp, grind =] theorem mem_annular3Adj_iff {i j : Fin 3} : j ∈ annular3Adj i ↔ j ≠ i := by
  simp [annular3Adj]

/-- Irreflexivity of `annular3Adj`. -/
theorem notMem_annular3Adj_self (i : Fin 3) : i ∉ annular3Adj i := by
  simp [annular3Adj]

/-- Symmetry of `annular3Adj`. -/
theorem mem_annular3Adj_comm (i j : Fin 3) : j ∈ annular3Adj i ↔ i ∈ annular3Adj j := by
  simp [ne_comm]

/-- Every sector in `annular3Adj` has exactly `2` adjacent sectors. -/
@[simp, grind =] theorem card_annular3Adj (i : Fin 3) : (annular3Adj i).card = 2 := by
  fin_cases i <;> decide

/-- Periodic ring adjacency topology on `Fin k` (`k ≥ 1`), connecting each sector `i` to its cyclic
predecessor `(i + k - 1) mod k` and cyclic successor `(i + 1) mod k`, excluding `i` itself. -/
def periodicRingAdj (k : ℕ) [NeZero k] (i : Fin k) : Finset (Fin k) :=
  ({⟨(i.1 + k - 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩,
    ⟨(i.1 + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩} : Finset (Fin k)).erase i

/-- Definitional formula for `periodicRingAdj`. -/
theorem periodicRingAdj_def (k : ℕ) [NeZero k] (i : Fin k) :
    periodicRingAdj k i =
      ({⟨(i.1 + k - 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩,
        ⟨(i.1 + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩} : Finset (Fin k)).erase i := rfl

/-- Membership characterization for `periodicRingAdj`. -/
@[simp, grind =] theorem mem_periodicRingAdj_iff {k : ℕ} [NeZero k] {i j : Fin k} :
    j ∈ periodicRingAdj k i ↔
      j ≠ i ∧ (j.1 = (i.1 + k - 1) % k ∨ j.1 = (i.1 + 1) % k) := by
  simp only [periodicRingAdj, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]

/-- Irreflexivity of `periodicRingAdj`: `i ∉ periodicRingAdj k i`. -/
theorem notMem_periodicRingAdj_self (k : ℕ) [NeZero k] (i : Fin k) :
    i ∉ periodicRingAdj k i :=
  Finset.notMem_erase i _

private lemma mod_pred_iff_succ_mod {k a b : ℕ} (ha : a < k) (hb : b < k) :
    b = (a + k - 1) % k ↔ a = (b + 1) % k := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    by_cases hbk : b + 1 = k
    · rw [hbk, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hmod : (a + k - 1) % k = a - 1 := by
      have : a + k - 1 = k + (a - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hbk : b + 1 = k
    · rw [hbk, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Symmetry of `periodicRingAdj`: `j ∈ periodicRingAdj k i ↔ i ∈ periodicRingAdj k j`. -/
theorem mem_periodicRingAdj_comm {k : ℕ} [NeZero k] (i j : Fin k) :
    j ∈ periodicRingAdj k i ↔ i ∈ periodicRingAdj k j := by
  rw [mem_periodicRingAdj_iff, mem_periodicRingAdj_iff, ne_comm]
  refine and_congr_right fun _ ↦ ?_
  rw [mod_pred_iff_succ_mod i.isLt j.isLt, ← mod_pred_iff_succ_mod j.isLt i.isLt, or_comm]

/-- For `k = 3`, `periodicRingAdj 3` coincides identically with `annular3Adj`. -/
theorem periodicRingAdj_three : periodicRingAdj 3 = annular3Adj := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- For every ring size `k ≥ 3`, each sector `i : Fin k` has exactly `2` periodic neighbors. -/
theorem card_periodicRingAdj_eq_two {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    (periodicRingAdj k i).card = 2 := by
  have hi : i.1 < k := i.isLt
  let prev : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩
  let next : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩
  have hsucc : ∀ x < k, x ≠ (x + 1) % k := fun x hx h ↦ by
    by_cases hlast : x + 1 = k
    · rw [hlast, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  have hip : i ≠ prev := fun h ↦
    hsucc i.1 hi ((mod_pred_iff_succ_mod hi hi).mp (congrArg Fin.val h))
  have hin : i ≠ next := fun h ↦ hsucc i.1 hi (congrArg Fin.val h)
  have hpn : prev ≠ next := fun h ↦ by
    have h1 := (mod_pred_iff_succ_mod hi next.isLt).mp (congrArg Fin.val h).symm
    by_cases hlast1 : i.1 + 1 = k
    · have hn0 : next.1 = 0 := by simp [next, hlast1]
      rw [hn0, zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · have hn : next.1 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hn] at h1
      by_cases hlast2 : i.1 + 1 + 1 = k
      · rw [hlast2, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hnot : i ∉ ({prev, next} : Finset (Fin k)) := by simp [hip, hin]
  change (({prev, next} : Finset (Fin k)).erase i).card = 2
  rw [Finset.erase_eq_of_notMem hnot, Finset.card_pair hpn]

/-- In the four-sector periodic annular split (`k = 4`), every sector has `2` neighbors. -/
@[simp, grind =] theorem card_periodicRingAdj_four (i : Fin 4) :
    (periodicRingAdj 4 i).card = 2 :=
  card_periodicRingAdj_eq_two (by decide) i

/-- **Covering Cardinality Bound.** If a family of `k` finite subsets `S : Fin k → Finset α` covers
`Finset.univ`, the total degree-of-freedom count `Fintype.card α` is at most `∑ i, (S i).card`. -/
theorem card_le_sum_card_of_biUnion_univ {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {S : Fin k → Finset α} (hcov : Finset.univ.biUnion S = Finset.univ) :
    Fintype.card α ≤ ∑ i : Fin k, (S i).card := by
  calc Fintype.card α = (Finset.univ : Finset α).card := (Finset.card_univ).symm
    _ = (Finset.univ.biUnion S).card := by rw [hcov]
    _ ≤ ∑ i ∈ Finset.univ, (S i).card := Finset.card_biUnion_le

private lemma sum_card_eq_sum_fiber_card {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (S : Fin k → Finset α) :
    ∑ i : Fin k, (S i).card =
      ∑ a : α, (Finset.univ.filter (fun i : Fin k ↦ a ∈ S i)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hswap : ∀ i : Fin k, (∑ _ ∈ S i, (1 : ℕ)) = ∑ a : α, if a ∈ S i then 1 else 0 :=
    fun i ↦ by rw [← Finset.sum_filter, Finset.filter_univ_mem]
  simp_rw [hswap]
  exact Finset.sum_comm

/-- **Non-Overlapping Equality Characterization.** Under a full-domain covering
`Finset.univ.biUnion S = Finset.univ`, `∑ i, (S i).card = Fintype.card α` holds if and only if the
subdomains `S` are pairwise disjoint. -/
theorem sum_card_eq_iff_pairwiseDisjoint {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {S : Fin k → Finset α} (hcov : Finset.univ.biUnion S = Finset.univ) :
    (∑ i : Fin k, (S i).card = Fintype.card α) ↔ (Set.univ : Set (Fin k)).PairwiseDisjoint S := by
  refine ⟨fun heq i _ j _ hij ↦ ?_, fun hdisj ↦ ?_⟩
  · change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro a hai haj
    have hge1 : ∀ x : α, 1 ≤ (Finset.univ.filter (fun l : Fin k ↦ x ∈ S l)).card := fun x ↦ by
      have hx : x ∈ Finset.univ.biUnion S := by rw [hcov]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hx with ⟨l, _, hxl⟩
      exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hxl⟩⟩
    have hge2 : 2 ≤ (Finset.univ.filter (fun l : Fin k ↦ a ∈ S l)).card := by
      have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ.filter (fun l : Fin k ↦ a ∈ S l) := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hlj
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩
        · rw [Finset.mem_singleton.mp hlj]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩
      calc 2 = ({i, j} : Finset (Fin k)).card := (Finset.card_pair hij).symm
        _ ≤ (Finset.univ.filter (fun l : Fin k ↦ a ∈ S l)).card := Finset.card_le_card hsub
    have hlt : Fintype.card α < ∑ l : Fin k, (S l).card := by
      rw [ ← Finset.card_univ, Finset.card_eq_sum_ones, sum_card_eq_sum_fiber_card]
      exact Finset.sum_lt_sum (fun x _ ↦ hge1 x) ⟨a, Finset.mem_univ a, hge2⟩
    omega
  · rw [← Finset.card_univ, ← hcov]
    exact (Finset.card_biUnion (fun i _ j _ hij ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hij)).symm

/-- **Strict Overlapping Degree-of-Freedom Inequality (`∑_{i=1}^k n_i > n`).** For any covering
`Finset.univ.biUnion S = Finset.univ`, the strict inequality
`Fintype.card α < ∑ i : Fin k, (S i).card` holds if and only if at least two distinct subdomains
have a nonempty overlap `(S i ∩ S j).Nonempty`. -/
theorem lt_sum_card_iff_exists_inter_nonempty {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {S : Fin k → Finset α} (hcov : Finset.univ.biUnion S = Finset.univ) :
    Fintype.card α < ∑ i : Fin k, (S i).card ↔
      ∃ i j : Fin k, i ≠ j ∧ (S i ∩ S j).Nonempty := by
  have hle := card_le_sum_card_of_biUnion_univ hcov
  have hlt_iff : Fintype.card α < ∑ i : Fin k, (S i).card ↔
      ¬ (∑ i : Fin k, (S i).card = Fintype.card α) :=
    ⟨fun h heq ↦ (ne_of_lt h) heq.symm, fun hne ↦ lt_of_le_of_ne hle (Ne.symm hne)⟩
  rw [hlt_iff, sum_card_eq_iff_pairwiseDisjoint hcov]
  simp only [Set.PairwiseDisjoint, Set.Pairwise, Set.mem_univ, forall_true_left,
    Function.onFun, Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  push Not
  rfl

/-! ### Part 2: Domain-Decomposed Governing Equations (`IsDdFomTrajectory`) -/

/-- Restricts a full-domain state vector `q : Fin n → ℝ` to the degrees of freedom `{a // a ∈ S_i}`
belonging to subdomain `S_i`. -/
def restrictSubdomain {n : ℕ} (S_i : Finset (Fin n)) (q : Fin n → ℝ) :
    {a : Fin n // a ∈ S_i} → ℝ :=
  fun a ↦ q a.1

/-- Definitional formula for `restrictSubdomain`. -/
theorem restrictSubdomain_def {n : ℕ} (S_i : Finset (Fin n)) (q : Fin n → ℝ) :
    restrictSubdomain S_i q = fun a ↦ q a.1 := rfl

/-- Coordinate evaluation of `restrictSubdomain`. -/
@[simp, grind =] theorem restrictSubdomain_apply {n : ℕ} (S_i : Finset (Fin n)) (q : Fin n → ℝ)
    (a : {a : Fin n // a ∈ S_i}) : restrictSubdomain S_i q a = q a.1 := rfl

/-- Restricting a zero-extended subdomain vector to the same subdomain `S_i` is the identity. -/
@[simp, grind =] theorem restrictSubdomain_zeroExtendSubdomain {n : ℕ} (S_i : Finset (Fin n))
    (q_i : {a : Fin n // a ∈ S_i} → ℝ) :
    restrictSubdomain S_i (zeroExtendSubdomain S_i q_i) = q_i := by
  ext ⟨a, ha⟩; simp [ha]

/-- Zero-extending `restrictSubdomain S_i q` agrees with `q` at every `a ∈ S_i`. -/
@[grind =] theorem zeroExtendSubdomain_restrictSubdomain_of_mem {n : ℕ}
    (S_i : Finset (Fin n)) (q : Fin n → ℝ) {a : Fin n} (ha : a ∈ S_i) :
    zeroExtendSubdomain S_i (restrictSubdomain S_i q) a = q a := by
  simp [ha]

/-- Reconstructing `restrictSubdomain (S i) q` under a supported discrete partition of unity
recovers `q` identically. -/
theorem reconstructFullDomain_restrictSubdomain_eq {k n : ℕ}
    (S : Fin k → Finset (Fin n)) (r_vec : Fin k → Fin n → ℝ) (q : Fin n → ℝ)
    (h_supp : ∀ (i : Fin k) (a : Fin n), r_vec i a ≠ 0 → a ∈ S i)
    (h_pou : ∀ a : Fin n, ∑ i : Fin k, r_vec i a = 1) :
    reconstructFullDomain S r_vec (fun i ↦ restrictSubdomain (S i) q) = q :=
  reconstructFullDomain_eq_of_partitionOfUnity S r_vec _ q h_supp h_pou fun _ _ _ ↦ rfl

/-- Subdomain snapshot matrix `Q^{(i)} ∈ ℝ^{S_i × n_t}` obtained by restricting the rows of a
full-domain snapshot matrix `Q ∈ ℝ^{n × n_t}` to `S_i`. -/
def restrictSnapshots {n n_t : ℕ} (S_i : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n_t) ℝ) :
    Matrix {a : Fin n // a ∈ S_i} (Fin n_t) ℝ :=
  fun a m ↦ Q a.1 m

/-- Definitional formula for `restrictSnapshots`. -/
theorem restrictSnapshots_def {n n_t : ℕ} (S_i : Finset (Fin n)) (Q : Matrix (Fin n) (Fin n_t) ℝ) :
    restrictSnapshots S_i Q = fun a m ↦ Q a.1 m := rfl

/-- Entrywise evaluation of `restrictSnapshots`. -/
@[simp, grind =] theorem restrictSnapshots_apply {n n_t : ℕ} (S_i : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n_t) ℝ) (a : {a : Fin n // a ∈ S_i}) (m : Fin n_t) :
    restrictSnapshots S_i Q a m = Q a.1 m := rfl

/-- Restricting `snapshotCols q times` to `S_i` yields the subdomain trajectory at `times`. -/
theorem restrictSnapshots_snapshotCols {n n_t : ℕ} (S_i : Finset (Fin n))
    (q : ℝ → (Fin n → ℝ)) (times : Fin n_t → ℝ) (a : {a : Fin n // a ∈ S_i}) (m : Fin n_t) :
    restrictSnapshots S_i (snapshotCols q times) a m = restrictSubdomain S_i (q (times m)) a := rfl

/-- Coupled domain-decomposed full-order ODE trajectory predicate on `[t_init, t_final]`: for every
subdomain `i : Fin k`, `q_sub i t_init = q_sub_init i` and the time derivative of `q_sub i` equals
the sum of the interior vector field `f_int i` and interface couplings `∑_{j ∈ adj i} f_cpl i j`. -/
def IsDdFomTrajectory {k n : ℕ} (S : Fin k → Finset (Fin n)) (adj : Fin k → Finset (Fin k))
    (t_init t_final : ℝ)
    (f_int : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ))
    (f_cpl : ∀ i j : Fin k, ℝ → ({a : Fin n // a ∈ S j} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ))
    (q_sub_init : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ)
    (q_sub : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ)) : Prop :=
  ∀ i : Fin k, q_sub i t_init = q_sub_init i ∧
    ∀ t ∈ Set.Icc t_init t_final, ∀ a : {a : Fin n // a ∈ S i},
      HasDerivWithinAt (fun τ ↦ q_sub i τ a)
        (f_int i t (q_sub i t) a + ∑ j ∈ adj i, f_cpl i j t (q_sub j t) a)
        (Set.Icc t_init t_final) t

/-- Definitional unfolding of `IsDdFomTrajectory`. -/
theorem isDdFomTrajectory_def {k n : ℕ} (S : Fin k → Finset (Fin n))
    (adj : Fin k → Finset (Fin k)) (t_init t_final : ℝ)
    (f_int : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ))
    (f_cpl : ∀ i j : Fin k, ℝ → ({a : Fin n // a ∈ S j} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ))
    (q_sub_init : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ)
    (q_sub : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ)) :
    IsDdFomTrajectory S adj t_init t_final f_int f_cpl q_sub_init q_sub ↔
      ∀ i : Fin k, q_sub i t_init = q_sub_init i ∧
        ∀ t ∈ Set.Icc t_init t_final, ∀ a : {a : Fin n // a ∈ S i},
          HasDerivWithinAt (fun τ ↦ q_sub i τ a)
            (f_int i t (q_sub i t) a + ∑ j ∈ adj i, f_cpl i j t (q_sub j t) a)
            (Set.Icc t_init t_final) t := Iff.rfl

/-- Simplification characterization of `IsDdFomTrajectory`. -/
@[simp, grind =] theorem isDdFomTrajectory_iff {k n : ℕ} {S : Fin k → Finset (Fin n)}
    {adj : Fin k → Finset (Fin k)} {t_init t_final : ℝ}
    {f_int : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ)}
    {f_cpl : ∀ i j : Fin k, ℝ → ({a : Fin n // a ∈ S j} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ)}
    {q_sub_init : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ}
    {q_sub : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ)} :
    IsDdFomTrajectory S adj t_init t_final f_int f_cpl q_sub_init q_sub ↔
      ∀ i : Fin k, q_sub i t_init = q_sub_init i ∧
        ∀ t ∈ Set.Icc t_init t_final, ∀ a : {a : Fin n // a ∈ S i},
          HasDerivWithinAt (fun τ ↦ q_sub i τ a)
            (f_int i t (q_sub i t) a + ∑ j ∈ adj i, f_cpl i j t (q_sub j t) a)
            (Set.Icc t_init t_final) t := Iff.rfl

/-- Subdomain initial-condition projection from `IsDdFomTrajectory`. -/
theorem IsDdFomTrajectory.init_eq {k n : ℕ} {S : Fin k → Finset (Fin n)}
    {adj : Fin k → Finset (Fin k)} {t_init t_final : ℝ}
    {f_int : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ)}
    {f_cpl : ∀ i j : Fin k, ℝ → ({a : Fin n // a ∈ S j} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ)}
    {q_sub_init : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ}
    {q_sub : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ)}
    (hq : IsDdFomTrajectory S adj t_init t_final f_int f_cpl q_sub_init q_sub) (i : Fin k) :
    q_sub i t_init = q_sub_init i := (hq i).1

/-- Subdomain componentwise derivative projection from `IsDdFomTrajectory`. -/
theorem IsDdFomTrajectory.hasDerivWithinAt {k n : ℕ} {S : Fin k → Finset (Fin n)}
    {adj : Fin k → Finset (Fin k)} {t_init t_final : ℝ}
    {f_int : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ)}
    {f_cpl : ∀ i j : Fin k, ℝ → ({a : Fin n // a ∈ S j} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ)}
    {q_sub_init : ∀ i : Fin k, {a : Fin n // a ∈ S i} → ℝ}
    {q_sub : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ)}
    (hq : IsDdFomTrajectory S adj t_init t_final f_int f_cpl q_sub_init q_sub)
    (i : Fin k) {t : ℝ} (ht : t ∈ Set.Icc t_init t_final) (a : {a : Fin n // a ∈ S i}) :
    HasDerivWithinAt (fun τ ↦ q_sub i τ a)
      (f_int i t (q_sub i t) a + ∑ j ∈ adj i, f_cpl i j t (q_sub j t) a)
      (Set.Icc t_init t_final) t := (hq i).2 t ht a

/-- **Full-Domain vs. Coupled-Subdomain FOM Equivalence Theorem.** When the subdomains `S` cover
`Fin n` (with or without overlap) and the full-order right-hand side `f` decomposes on each
subdomain `S i` into `f_int i` plus `∑_{j ∈ adj i} f_cpl i j`, a trajectory `q : ℝ → (Fin n → ℝ)`
solves the full-domain IVP `IsFomTrajectory` if and only if its subdomain restrictions solve the
coupled subdomain ODE system `IsDdFomTrajectory`. -/
theorem isFomTrajectory_iff_isDdFomTrajectory {k n : ℕ}
    {S : Fin k → Finset (Fin n)} (hcov : Finset.univ.biUnion S = Finset.univ)
    (adj : Fin k → Finset (Fin k)) (t_init t_final : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (f_int : ∀ i : Fin k, ℝ → ({a : Fin n // a ∈ S i} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ))
    (f_cpl : ∀ i j : Fin k, ℝ → ({a : Fin n // a ∈ S j} → ℝ) → ({a : Fin n // a ∈ S i} → ℝ))
    (hf : ∀ (t : ℝ) (q : Fin n → ℝ) (i : Fin k) (a : {a : Fin n // a ∈ S i}),
      f t q a.1 = f_int i t (restrictSubdomain (S i) q) a +
        ∑ j ∈ adj i, f_cpl i j t (restrictSubdomain (S j) q) a)
    (q_init : Fin n → ℝ) (q : ℝ → (Fin n → ℝ)) :
    IsFomTrajectory t_init t_final f q_init q ↔
      IsDdFomTrajectory S adj t_init t_final f_int f_cpl
        (fun i ↦ restrictSubdomain (S i) q_init)
        (fun i t ↦ restrictSubdomain (S i) (q t)) := by
  have hmem_sub : ∀ a : Fin n, ∃ i : Fin k, a ∈ S i := fun a ↦ by
    have ha : a ∈ Finset.univ.biUnion S := by rw [hcov]; exact Finset.mem_univ a
    rcases Finset.mem_biUnion.mp ha with ⟨i, _, hai⟩
    exact ⟨i, hai⟩
  constructor
  · intro hq i
    refine ⟨by dsimp only; rw [hq.init_eq], fun t ht a ↦ ?_⟩
    simpa only [restrictSubdomain_apply, ← hf t (q t) i a] using hq.hasDerivWithinAt ht a.1
  · intro hdd
    refine ⟨?_, fun t ht a ↦ ?_⟩
    · ext a
      rcases hmem_sub a with ⟨i, hai⟩
      exact congrFun (hdd.init_eq i) ⟨a, hai⟩
    · rcases hmem_sub a with ⟨i, hai⟩
      have hderiv := hdd.hasDerivWithinAt i ht ⟨a, hai⟩
      simpa only [restrictSubdomain_apply, ← hf t (q t) i ⟨a, hai⟩] using hderiv

/-! ### Part 3: Subdomain POD Projections and Coupled DD-k Quadratic ROM -/

/-- Subdomain reduced snapshot projection `Q_hat^{(i)} = (V_r^{(i)})ᵀ * Q^{(i)} ∈ ℝ^{r_i × n_t}`
for a subdomain degree-of-freedom index type `idx`. -/
def ddProjectSnapshots {idx : Type*} [Fintype idx] {r_i n_t : ℕ}
    (V_r : Matrix idx (Fin r_i) ℝ) (Q_i : Matrix idx (Fin n_t) ℝ) :
    Matrix (Fin r_i) (Fin n_t) ℝ :=
  V_rᵀ * Q_i

/-- Definitional formula for `ddProjectSnapshots`. -/
theorem ddProjectSnapshots_def {idx : Type*} [Fintype idx] {r_i n_t : ℕ}
    (V_r : Matrix idx (Fin r_i) ℝ) (Q_i : Matrix idx (Fin n_t) ℝ) :
    ddProjectSnapshots V_r Q_i = V_rᵀ * Q_i := rfl

/-- Entrywise inner-product evaluation of `ddProjectSnapshots`. -/
@[simp, grind =] theorem ddProjectSnapshots_apply {idx : Type*} [Fintype idx] {r_i n_t : ℕ}
    (V_r : Matrix idx (Fin r_i) ℝ) (Q_i : Matrix idx (Fin n_t) ℝ)
    (l : Fin r_i) (m : Fin n_t) :
    ddProjectSnapshots V_r Q_i l m = ∑ a : idx, V_r a l * Q_i a m := by
  simp [ddProjectSnapshots, Matrix.mul_apply]

/-- When `idx = Fin n_i`, `ddProjectSnapshots` coincides identically with `projectSnapshots`. -/
theorem ddProjectSnapshots_eq_projectSnapshots {n_i r_i n_t : ℕ}
    (V_r : Matrix (Fin n_i) (Fin r_i) ℝ) (Q_i : Matrix (Fin n_i) (Fin n_t) ℝ) :
    ddProjectSnapshots V_r Q_i = projectSnapshots V_r Q_i := by
  rw [ddProjectSnapshots_def, projectSnapshots_def]

/-- Each column `m` of `ddProjectSnapshots V_r Q_i` coincides with `projectSubdomainInit` applied
to the `m`-th snapshot column of `Q_i`. -/
theorem ddProjectSnapshots_col_eq_projectSubdomainInit {idx : Type*} [Fintype idx] {r_i n_t : ℕ}
    (V_r : Matrix idx (Fin r_i) ℝ) (Q_i : Matrix idx (Fin n_t) ℝ) (m : Fin n_t) :
    (fun l : Fin r_i ↦ ddProjectSnapshots V_r Q_i l m) =
      projectSubdomainInit V_r (fun a ↦ Q_i a m) := by
  ext l; simp [ddProjectSnapshots_apply, projectSubdomainInit_apply]

/-- Coupled DD-$k$ quadratic ROM vector field in full Kronecker form (`r_i × r_i²` interior
quadratic operator `H_int i` plus linear coupling `∑_{j ∈ adj i} A_cpl i j *ᵥ q_hat j`). -/
def ddQuadRomField {k : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i) × Fin (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat : ∀ i : Fin k, Fin (r i) → ℝ) (i : Fin k) : Fin (r i) → ℝ :=
  (A_int i) *ᵥ (q_hat i) + (H_int i) *ᵥ kronVec (q_hat i) +
    ∑ j ∈ adj i, (A_cpl i j) *ᵥ (q_hat j)

/-- Definitional formula for `ddQuadRomField`. -/
theorem ddQuadRomField_def {k : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i) × Fin (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat : ∀ i : Fin k, Fin (r i) → ℝ) (i : Fin k) :
    ddQuadRomField adj A_int H_int A_cpl q_hat i =
      (A_int i) *ᵥ (q_hat i) + (H_int i) *ᵥ kronVec (q_hat i) +
        ∑ j ∈ adj i, (A_cpl i j) *ᵥ (q_hat j) := rfl

/-- Coordinate evaluation of `ddQuadRomField`. -/
@[simp, grind =] theorem ddQuadRomField_apply {k : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i) × Fin (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat : ∀ i : Fin k, Fin (r i) → ℝ) (i : Fin k) (m : Fin (r i)) :
    ddQuadRomField adj A_int H_int A_cpl q_hat i m =
      ((A_int i) *ᵥ (q_hat i)) m + ((H_int i) *ᵥ kronVec (q_hat i)) m +
        (∑ j ∈ adj i, (A_cpl i j) *ᵥ (q_hat j)) m := rfl

/-- Coupled DD-$k$ quadratic ROM vector field in non-redundant symmetric form (`SymPair (r i)`
interior quadratic operator `H_sym i` plus linear interface coupling). -/
def ddSymQuadRomField {k : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_sym : ∀ i : Fin k, Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat : ∀ i : Fin k, Fin (r i) → ℝ) (i : Fin k) : Fin (r i) → ℝ :=
  (A_int i) *ᵥ (q_hat i) + (H_sym i) *ᵥ symQuadVec (q_hat i) +
    ∑ j ∈ adj i, (A_cpl i j) *ᵥ (q_hat j)

/-- Definitional formula for `ddSymQuadRomField`. -/
theorem ddSymQuadRomField_def {k : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_sym : ∀ i : Fin k, Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat : ∀ i : Fin k, Fin (r i) → ℝ) (i : Fin k) :
    ddSymQuadRomField adj A_int H_sym A_cpl q_hat i =
      (A_int i) *ᵥ (q_hat i) + (H_sym i) *ᵥ symQuadVec (q_hat i) +
        ∑ j ∈ adj i, (A_cpl i j) *ᵥ (q_hat j) := rfl

/-- Coordinate evaluation of `ddSymQuadRomField`. -/
@[simp, grind =] theorem ddSymQuadRomField_apply {k : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_sym : ∀ i : Fin k, Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat : ∀ i : Fin k, Fin (r i) → ℝ) (i : Fin k) (m : Fin (r i)) :
    ddSymQuadRomField adj A_int H_sym A_cpl q_hat i m =
      ((A_int i) *ᵥ (q_hat i)) m + ((H_sym i) *ᵥ symQuadVec (q_hat i)) m +
        (∑ j ∈ adj i, (A_cpl i j) *ᵥ (q_hat j)) m := rfl

/-- Compressing each interior quadratic operator `H_int l` via `compressQuadOp` preserves the
coupled DD-$k$ ROM vector field identically. -/
@[simp] theorem ddSymQuadRomField_compressQuadOp {k : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i) × Fin (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat : ∀ i : Fin k, Fin (r i) → ℝ) (i : Fin k) :
    ddSymQuadRomField adj A_int (fun l ↦ compressQuadOp (H_int l)) A_cpl q_hat i =
      ddQuadRomField adj A_int H_int A_cpl q_hat i := by
  rw [ddSymQuadRomField_def, ddQuadRomField_def, compressQuadOp_mulVec_symQuadVec]

/-- Lifting each symmetric interior quadratic operator `H_sym l` via `liftSymQuadOp` preserves the
coupled DD-$k$ ROM vector field identically. -/
@[simp] theorem ddQuadRomField_liftSymQuadOp {k : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_sym : ∀ i : Fin k, Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat : ∀ i : Fin k, Fin (r i) → ℝ) (i : Fin k) :
    ddQuadRomField adj A_int (fun l ↦ liftSymQuadOp (H_sym l)) A_cpl q_hat i =
      ddSymQuadRomField adj A_int H_sym A_cpl q_hat i := by
  rw [ddQuadRomField_def, ddSymQuadRomField_def, liftSymQuadOp_mulVec_kronVec]

/-- **Simultaneous Uniqueness of DD-$k$ Interior and Coupling Operators.** Under irreflexivity
`i ∉ adj i`, the `i`-th subdomain's coupled ROM map `q_hat ↦ ddSymQuadRomField ... q_hat i`
uniquely determines `A_int i`, `H_sym i`, and `A_cpl i j` for every adjacent `j ∈ adj i`. -/
theorem ddSymQuadRomField_eq_forall_iff {k : ℕ} {r : Fin k → ℕ}
    {adj : Fin k → Finset (Fin k)} {i : Fin k} (hi : i ∉ adj i)
    {A_int₁ A_int₂ : ∀ l : Fin k, Matrix (Fin (r l)) (Fin (r l)) ℝ}
    {H_sym₁ H_sym₂ : ∀ l : Fin k, Matrix (Fin (r l)) (SymPair (r l)) ℝ}
    {A_cpl₁ A_cpl₂ : ∀ l j : Fin k, Matrix (Fin (r l)) (Fin (r j)) ℝ} :
    (∀ q_hat : ∀ l : Fin k, Fin (r l) → ℝ,
      ddSymQuadRomField adj A_int₁ H_sym₁ A_cpl₁ q_hat i =
        ddSymQuadRomField adj A_int₂ H_sym₂ A_cpl₂ q_hat i) ↔
      A_int₁ i = A_int₂ i ∧ H_sym₁ i = H_sym₂ i ∧
        ∀ j ∈ adj i, A_cpl₁ i j = A_cpl₂ i j := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hH, hC⟩ q_hat ↦ ?_⟩
  · have hint_eq : ∀ u : Fin (r i) → ℝ,
        symQuadRomField (A_int₁ i) (H_sym₁ i) u =
          symQuadRomField (A_int₂ i) (H_sym₂ i) u := fun u ↦ by
      let q_u : ∀ l : Fin k, Fin (r l) → ℝ := fun l ↦ if hl : l = i then hl ▸ u else 0
      have hqi : q_u i = u := by simp [q_u]
      have hsum : ∀ (A_c : ∀ l j : Fin k, Matrix (Fin (r l)) (Fin (r j)) ℝ),
          ∑ j ∈ adj i, (A_c i j) *ᵥ (q_u j) = 0 := fun A_c ↦
        Finset.sum_eq_zero fun j hj ↦ by
          have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj)
          simp [q_u, hji]
      have hu := h q_u
      rw [ddSymQuadRomField_def, ddSymQuadRomField_def, hqi, hsum A_cpl₁, hsum A_cpl₂,
        add_zero, add_zero, ← symQuadRomField_def, ← symQuadRomField_def] at hu
      exact hu
    rcases symQuadRomField_eq_forall_iff.mp hint_eq with ⟨hA, hH⟩
    refine ⟨hA, hH, fun j₀ hj₀ ↦ ?_⟩
    have hij₀ : i ≠ j₀ := fun heq ↦ hi (heq ▸ hj₀)
    ext m c
    let q_c : ∀ l : Fin k, Fin (r l) → ℝ :=
      fun l ↦ if hl : l = j₀ then hl ▸ Pi.single c 1 else 0
    have hqi0 : q_c i = 0 := by simp [q_c, hij₀]
    have hqj0 : q_c j₀ = Pi.single c 1 := by simp [q_c]
    have hsym0 : symQuadVec (0 : Fin (r i) → ℝ) = 0 := by ext p; simp
    have hsum_single : ∀ (A_c : ∀ l j : Fin k, Matrix (Fin (r l)) (Fin (r j)) ℝ),
        ∑ j ∈ adj i, (A_c i j) *ᵥ (q_c j) = (A_c i j₀) *ᵥ Pi.single c 1 := fun A_c ↦ by
      rw [Finset.sum_eq_single j₀, hqj0]
      · intro j _ hjj₀; simp [q_c, hjj₀]
      · intro hnot; exact absurd hj₀ hnot
    have hc := congrArg (fun v ↦ v m) (h q_c)
    simp only [ddSymQuadRomField_def, hqi0, hsym0, Matrix.mulVec_zero, zero_add,
      hsum_single] at hc
    simpa [Matrix.mulVec_single] using hc
  · rw [ddSymQuadRomField_def, ddSymQuadRomField_def, hA, hH]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [hC j hj])

/-- Coupled DD-$k$ reduced-order vector field extending `ddSymQuadRomField` with symmetric
neighbor-quadratic coupling `∑ j ∈ adj i, (H_cpl i j) *ᵥ symQuadVec (q_hat j)`. -/
def ddSymQuadCplRomField {k : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_sym : ∀ i, Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_cpl : ∀ i j, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (H_cpl : ∀ i j, Matrix (Fin (r i)) (SymPair (r j)) ℝ)
    (q_hat : ∀ i, Fin (r i) → ℝ) (i : Fin k) : Fin (r i) → ℝ :=
  ddSymQuadRomField adj A_int H_sym A_cpl q_hat i + ∑ j ∈ adj i, (H_cpl i j) *ᵥ symQuadVec (q_hat j)

/-- Definitional formula for `ddSymQuadCplRomField`. -/
theorem ddSymQuadCplRomField_def {k : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (A_int : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_sym : ∀ i, Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_cpl : ∀ i j, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (H_cpl : ∀ i j, Matrix (Fin (r i)) (SymPair (r j)) ℝ)
    (q_hat : ∀ i, Fin (r i) → ℝ) (i : Fin k) :
    ddSymQuadCplRomField adj A_int H_sym A_cpl H_cpl q_hat i =
      ddSymQuadRomField adj A_int H_sym A_cpl q_hat i +
        ∑ j ∈ adj i, (H_cpl i j) *ᵥ symQuadVec (q_hat j) := rfl

/-- When neighbor-quadratic coupling vanishes (`H_cpl = 0`), `ddSymQuadCplRomField` reduces
identically to `ddSymQuadRomField`. -/
@[simp, grind =] theorem ddSymQuadCplRomField_zero {k : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k)) (A_int : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_sym : ∀ i, Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_cpl : ∀ i j, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat : ∀ i, Fin (r i) → ℝ) (i : Fin k) :
    ddSymQuadCplRomField adj A_int H_sym A_cpl 0 q_hat i =
      ddSymQuadRomField adj A_int H_sym A_cpl q_hat i := by
  simp [ddSymQuadCplRomField_def]

/-- Coupled continuous-time DD-$k$ reduced-order trajectory predicate on `[t_init, t_final]`. -/
def IsDdRomTrajectory {k : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (t_init t_final : ℝ)
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_sym : ∀ i : Fin k, Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat_init : ∀ i : Fin k, Fin (r i) → ℝ)
    (q_tilde : ∀ i : Fin k, ℝ → (Fin (r i) → ℝ)) : Prop :=
  ∀ i : Fin k, q_tilde i t_init = q_hat_init i ∧
    ∀ t ∈ Set.Icc t_init t_final, ∀ m : Fin (r i),
      HasDerivWithinAt (fun τ ↦ q_tilde i τ m)
        (ddSymQuadRomField adj A_int H_sym A_cpl (fun l ↦ q_tilde l t) i m)
        (Set.Icc t_init t_final) t

/-- Definitional unfolding of `IsDdRomTrajectory`. -/
theorem isDdRomTrajectory_def {k : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (t_init t_final : ℝ)
    (A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_sym : ∀ i : Fin k, Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ)
    (q_hat_init : ∀ i : Fin k, Fin (r i) → ℝ)
    (q_tilde : ∀ i : Fin k, ℝ → (Fin (r i) → ℝ)) :
    IsDdRomTrajectory adj t_init t_final A_int H_sym A_cpl q_hat_init q_tilde ↔
      ∀ i : Fin k, q_tilde i t_init = q_hat_init i ∧
        ∀ t ∈ Set.Icc t_init t_final, ∀ m : Fin (r i),
          HasDerivWithinAt (fun τ ↦ q_tilde i τ m)
            (ddSymQuadRomField adj A_int H_sym A_cpl (fun l ↦ q_tilde l t) i m)
            (Set.Icc t_init t_final) t := Iff.rfl

/-- Simplification characterization of `IsDdRomTrajectory`. -/
@[simp, grind =] theorem isDdRomTrajectory_iff {k : ℕ} {r : Fin k → ℕ}
    {adj : Fin k → Finset (Fin k)} {t_init t_final : ℝ}
    {A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ}
    {H_sym : ∀ i : Fin k, Matrix (Fin (r i)) (SymPair (r i)) ℝ}
    {A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ}
    {q_hat_init : ∀ i : Fin k, Fin (r i) → ℝ}
    {q_tilde : ∀ i : Fin k, ℝ → (Fin (r i) → ℝ)} :
    IsDdRomTrajectory adj t_init t_final A_int H_sym A_cpl q_hat_init q_tilde ↔
      ∀ i : Fin k, q_tilde i t_init = q_hat_init i ∧
        ∀ t ∈ Set.Icc t_init t_final, ∀ m : Fin (r i),
          HasDerivWithinAt (fun τ ↦ q_tilde i τ m)
            (ddSymQuadRomField adj A_int H_sym A_cpl (fun l ↦ q_tilde l t) i m)
            (Set.Icc t_init t_final) t := Iff.rfl

/-- End-to-end full-domain approximate trajectory `q_{DD-k}(t) ∈ ℝ^n` obtained by lifting each
subdomain reduced solution `q_tilde i t` via `liftSubdomainSol (V_r i)` and assembling across
subdomains via `reconstructFullDomain S r_vec`. -/
def ddReconstructTrajectory {k n : ℕ} {r : Fin k → ℕ}
    (S : Fin k → Finset (Fin n))
    (V_r : ∀ i : Fin k, Matrix {a : Fin n // a ∈ S i} (Fin (r i)) ℝ)
    (r_vec : Fin k → Fin n → ℝ)
    (q_tilde : ∀ i : Fin k, ℝ → (Fin (r i) → ℝ)) (t : ℝ) : Fin n → ℝ :=
  reconstructFullDomain S r_vec (fun i ↦ liftSubdomainSol (V_r i) (q_tilde i t))

/-- Definitional formula for `ddReconstructTrajectory`. -/
theorem ddReconstructTrajectory_def {k n : ℕ} {r : Fin k → ℕ}
    (S : Fin k → Finset (Fin n))
    (V_r : ∀ i : Fin k, Matrix {a : Fin n // a ∈ S i} (Fin (r i)) ℝ)
    (r_vec : Fin k → Fin n → ℝ)
    (q_tilde : ∀ i : Fin k, ℝ → (Fin (r i) → ℝ)) (t : ℝ) :
    ddReconstructTrajectory S V_r r_vec q_tilde t =
      reconstructFullDomain S r_vec (fun i ↦ liftSubdomainSol (V_r i) (q_tilde i t)) := rfl

/-- Coordinate evaluation of `ddReconstructTrajectory`. -/
@[simp, grind =] theorem ddReconstructTrajectory_apply {k n : ℕ} {r : Fin k → ℕ}
    (S : Fin k → Finset (Fin n))
    (V_r : ∀ i : Fin k, Matrix {a : Fin n // a ∈ S i} (Fin (r i)) ℝ)
    (r_vec : Fin k → Fin n → ℝ)
    (q_tilde : ∀ i : Fin k, ℝ → (Fin (r i) → ℝ)) (t : ℝ) (a : Fin n) :
    ddReconstructTrajectory S V_r r_vec q_tilde t a =
      ∑ i : Fin k, r_vec i a *
        zeroExtendSubdomain (S i) (liftSubdomainSol (V_r i) (q_tilde i t)) a := by
  rw [ddReconstructTrajectory_def, reconstructFullDomain_apply]

/-- **Exact Initial-State Recovery for Reconstructed DD-$k$ Trajectories.** Along any
`IsDdRomTrajectory` initialized from the POD-projected subdomain restrictions of `q_init`, if each
subdomain POD basis `V_r i` is column-orthonormal, `restrictSubdomain (S i) q_init` lies in the
column span of `V_r i`, and `r_vec` forms a discrete partition of unity supported on `S`, then the
reconstructed full-domain trajectory at `t = t_init` equals `q_init` identically. -/
theorem ddReconstructTrajectory_init_eq {k n : ℕ} {r : Fin k → ℕ}
    {S : Fin k → Finset (Fin n)} {adj : Fin k → Finset (Fin k)}
    {t_init t_final : ℝ}
    {V_r : ∀ i : Fin k, Matrix {a : Fin n // a ∈ S i} (Fin (r i)) ℝ}
    {A_int : ∀ i : Fin k, Matrix (Fin (r i)) (Fin (r i)) ℝ}
    {H_sym : ∀ i : Fin k, Matrix (Fin (r i)) (SymPair (r i)) ℝ}
    {A_cpl : ∀ i j : Fin k, Matrix (Fin (r i)) (Fin (r j)) ℝ}
    {q_init : Fin n → ℝ} {q_tilde : ∀ i : Fin k, ℝ → (Fin (r i) → ℝ)}
    {r_vec : Fin k → Fin n → ℝ}
    (hq : IsDdRomTrajectory adj t_init t_final A_int H_sym A_cpl
      (fun i ↦ projectSubdomainInit (V_r i) (restrictSubdomain (S i) q_init)) q_tilde)
    (h_orth : ∀ i : Fin k, (V_r i)ᵀ * (V_r i) = 1)
    (h_span : ∀ i : Fin k, ∃ c : Fin (r i) → ℝ,
      (V_r i) *ᵥ c = restrictSubdomain (S i) q_init)
    (h_supp : ∀ (i : Fin k) (a : Fin n), r_vec i a ≠ 0 → a ∈ S i)
    (h_pou : ∀ a : Fin n, ∑ i : Fin k, r_vec i a = 1) :
    ddReconstructTrajectory S V_r r_vec q_tilde t_init = q_init := by
  rw [ddReconstructTrajectory_def]
  refine reconstructFullDomain_liftSubdomainSol_eq S r V_r (fun i ↦ q_tilde i t_init)
    r_vec q_init h_supp h_pou fun i a ha ↦ ?_
  rw [(hq i).1,
    liftSubdomainSol_projectSubdomainInit_of_mem_colSpan (V_r i) (h_orth i) (h_span i),
    restrictSubdomain_apply]

/-! ### Part 4: Decoupled DD-k OpInf Least Squares, Global `∃!`, and Hyperparameter Scaling -/

/-- Operator triple `(A_{i,i}, H_{i,i}, (A_{i,j})_{j ∈ adj i})` for subdomain `i` in full
Kronecker form. -/
abbrev DdSubdomainOps {k : ℕ} (r : Fin k → ℕ) (adj : Fin k → Finset (Fin k)) (i : Fin k) : Type :=
  Matrix (Fin (r i)) (Fin (r i)) ℝ ×
    Matrix (Fin (r i)) (Fin (r i) × Fin (r i)) ℝ ×
    (∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ)

/-- Operator triple `(A_{i,i}, H_{i,i}, (A_{i,j})_{j ∈ adj i})` for subdomain `i` in non-redundant
symmetric `SymPair (r i)` form. -/
abbrev DdSubdomainSymOps {k : ℕ} (r : Fin k → ℕ) (adj : Fin k → Finset (Fin k))
    (i : Fin k) : Type :=
  Matrix (Fin (r i)) (Fin (r i)) ℝ ×
    Matrix (Fin (r i)) (SymPair (r i)) ℝ ×
    (∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ)

open scoped Matrix.Norms.Frobenius in
/-- Tikhonov-regularized OpInf least-squares objective for subdomain `i : Fin k` with full
`r_i × r_i²` interior quadratic operator `H_ii` and coupling operators `A_ij` (`j ∈ adj i`). -/
noncomputable def ddSubdomainObjective {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    (lam_l lam_q : ℝ) (i : Fin k)
    (A_ii : Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_ii : Matrix (Fin (r i)) (Fin (r i) × Fin (r i)) ℝ)
    (A_ij : ∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ) : ℝ :=
  ‖(Q_hat i)ᵀ * A_iiᵀ + (khatriRaoSelf (Q_hat i))ᵀ * H_iiᵀ +
      (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ * (A_ij j)ᵀ) - (Q_dot i)ᵀ‖ ^ 2 +
    lam_l * (‖A_ii‖ ^ 2 + ∑ j : {j : Fin k // j ∈ adj i}, ‖A_ij j‖ ^ 2) +
    lam_q * ‖H_ii‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional formula for `ddSubdomainObjective`. -/
theorem ddSubdomainObjective_def {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (i : Fin k)
    (A_ii : Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (H_ii : Matrix (Fin (r i)) (Fin (r i) × Fin (r i)) ℝ)
    (A_ij : ∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ) :
    ddSubdomainObjective adj Q_hat Q_dot lam_l lam_q i A_ii H_ii A_ij =
      ‖(Q_hat i)ᵀ * A_iiᵀ + (khatriRaoSelf (Q_hat i))ᵀ * H_iiᵀ +
          (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ * (A_ij j)ᵀ) - (Q_dot i)ᵀ‖ ^ 2 +
        lam_l * (‖A_ii‖ ^ 2 + ∑ j : {j : Fin k // j ∈ adj i}, ‖A_ij j‖ ^ 2) +
        lam_q * ‖H_ii‖ ^ 2 := rfl

open scoped Matrix.Norms.Frobenius in
/-- Tikhonov-regularized OpInf least-squares objective for subdomain `i : Fin k` with
non-redundant `SymPair (r i)` interior quadratic operator `H_ii` and coupling operators `A_ij`
(`j ∈ adj i`). -/
noncomputable def ddSubdomainSymObjective {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    (lam_l lam_q : ℝ) (i : Fin k)
    (A_ii : Matrix (Fin (r i)) (Fin (r i)) ℝ) (H_ii : Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_ij : ∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ) : ℝ :=
  ‖(Q_hat i)ᵀ * A_iiᵀ + (symKhatriRaoSelf (Q_hat i))ᵀ * H_iiᵀ +
      (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ * (A_ij j)ᵀ) - (Q_dot i)ᵀ‖ ^ 2 +
    lam_l * (‖A_ii‖ ^ 2 + ∑ j : {j : Fin k // j ∈ adj i}, ‖A_ij j‖ ^ 2) +
    lam_q * ‖H_ii‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional formula for `ddSubdomainSymObjective`. -/
theorem ddSubdomainSymObjective_def {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (i : Fin k)
    (A_ii : Matrix (Fin (r i)) (Fin (r i)) ℝ) (H_ii : Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_ij : ∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ) :
    ddSubdomainSymObjective adj Q_hat Q_dot lam_l lam_q i A_ii H_ii A_ij =
      ‖(Q_hat i)ᵀ * A_iiᵀ + (symKhatriRaoSelf (Q_hat i))ᵀ * H_iiᵀ +
          (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ * (A_ij j)ᵀ) - (Q_dot i)ᵀ‖ ^ 2 +
        lam_l * (‖A_ii‖ ^ 2 + ∑ j : {j : Fin k // j ∈ adj i}, ‖A_ij j‖ ^ 2) +
        lam_q * ‖H_ii‖ ^ 2 := rfl

/-- At `lam_q = 0` and `2 ≤ r i`, the full Kronecker subdomain objective `ddSubdomainObjective` is
invariant under `skewQuadPerturb` and therefore never admits a unique minimizer. -/
theorem not_existsUnique_minimizer_ddSubdomainObjective_zero {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    (lam_l : ℝ) {i : Fin k} (hr : 2 ≤ r i) :
    ¬ ∃! p : DdSubdomainOps r adj i,
        ∀ p' : DdSubdomainOps r adj i,
          ddSubdomainObjective adj Q_hat Q_dot lam_l 0 i p.1 p.2.1 p.2.2 ≤
            ddSubdomainObjective adj Q_hat Q_dot lam_l 0 i p'.1 p'.2.1 p'.2.2 := by
  rintro ⟨⟨A_ii, H_ii, A_ij⟩, hmin, huniq⟩
  have hzero : (khatriRaoSelf (Q_hat i))ᵀ * (skewQuadPerturb hr 1)ᵀ = 0 := by
    ext m l
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrArg (fun v ↦ v l) (skewQuadPerturb_mulVec_kronVec hr 1 (fun a ↦ Q_hat i a m))
  have hinv : ddSubdomainObjective adj Q_hat Q_dot lam_l 0 i A_ii
      (H_ii + skewQuadPerturb hr 1) A_ij =
      ddSubdomainObjective adj Q_hat Q_dot lam_l 0 i A_ii H_ii A_ij := by
    simp [ddSubdomainObjective_def, Matrix.transpose_add, Matrix.mul_add, hzero]
  have hmin' : ∀ p' : DdSubdomainOps r adj i,
      ddSubdomainObjective adj Q_hat Q_dot lam_l 0 i A_ii (H_ii + skewQuadPerturb hr 1) A_ij ≤
        ddSubdomainObjective adj Q_hat Q_dot lam_l 0 i p'.1 p'.2.1 p'.2.2 := fun p' ↦ by
    rw [hinv]; exact hmin p'
  have heq := congrArg (fun p : DdSubdomainOps r adj i ↦ p.2.1)
    (huniq (A_ii, H_ii + skewQuadPerturb hr 1, A_ij) hmin')
  exact skewQuadPerturb_ne_zero hr one_ne_zero (add_left_cancel (heq.trans (add_zero _).symm))

/-- Global $k$-subdomain DD-$k$ OpInf objective summing `ddSubdomainSymObjective` across all
`i : Fin k` with subdomain regularization hyperparameters `lam_l i, lam_q i`. -/
noncomputable def ddTotalSymObjective {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    (lam_l lam_q : Fin k → ℝ) (ops : ∀ i : Fin k, DdSubdomainSymOps r adj i) : ℝ :=
  ∑ i : Fin k, ddSubdomainSymObjective adj Q_hat Q_dot (lam_l i) (lam_q i) i
    (ops i).1 (ops i).2.1 (ops i).2.2

/-- Definitional formula for `ddTotalSymObjective`. -/
theorem ddTotalSymObjective_def {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : Fin k → ℝ)
    (ops : ∀ i : Fin k, DdSubdomainSymOps r adj i) :
    ddTotalSymObjective adj Q_hat Q_dot lam_l lam_q ops =
      ∑ i : Fin k, ddSubdomainSymObjective adj Q_hat Q_dot (lam_l i) (lam_q i) i
        (ops i).1 (ops i).2.1 (ops i).2.2 := rfl

/-- Global $k$-subdomain DD-$k$ OpInf objective in full Kronecker form. -/
noncomputable def ddTotalObjective {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : Fin k → ℝ)
    (ops : ∀ i : Fin k, DdSubdomainOps r adj i) : ℝ :=
  ∑ i : Fin k, ddSubdomainObjective adj Q_hat Q_dot (lam_l i) (lam_q i) i
    (ops i).1 (ops i).2.1 (ops i).2.2

/-- Definitional formula for `ddTotalObjective`. -/
theorem ddTotalObjective_def {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : Fin k → ℝ)
    (ops : ∀ i : Fin k, DdSubdomainOps r adj i) :
    ddTotalObjective adj Q_hat Q_dot lam_l lam_q ops =
      ∑ i : Fin k, ddSubdomainObjective adj Q_hat Q_dot (lam_l i) (lam_q i) i
        (ops i).1 (ops i).2.1 (ops i).2.2 := rfl

/-- **Exact $k$-Subdomain Decoupling of DD-$k$ OpInf (`ddTotalSymObjective`).** -/
theorem minimizer_ddTotalSymObjective_iff_forall_subdomain {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : Fin k → ℝ)
    (ops : ∀ i : Fin k, DdSubdomainSymOps r adj i) :
    (∀ ops' : ∀ i : Fin k, DdSubdomainSymOps r adj i,
      ddTotalSymObjective adj Q_hat Q_dot lam_l lam_q ops ≤
        ddTotalSymObjective adj Q_hat Q_dot lam_l lam_q ops') ↔
      ∀ i : Fin k, ∀ p' : DdSubdomainSymOps r adj i,
        ddSubdomainSymObjective adj Q_hat Q_dot (lam_l i) (lam_q i) i
          (ops i).1 (ops i).2.1 (ops i).2.2 ≤
          ddSubdomainSymObjective adj Q_hat Q_dot (lam_l i) (lam_q i) i p'.1 p'.2.1 p'.2.2 := by
  refine ⟨fun h i p' ↦ ?_, fun h ops' ↦ Finset.sum_le_sum fun i _ ↦ h i (ops' i)⟩
  let ops' : ∀ l : Fin k, DdSubdomainSymOps r adj l :=
    fun l ↦ if hl : l = i then hl ▸ p' else ops l
  have hle := sub_nonneg.mpr (h ops')
  simp only [ddTotalSymObjective_def] at hle
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at hle
  · simpa only [ops', ↓reduceDIte, sub_nonneg] using hle
  · intro l _ hli; simp [ops', hli]
  · simp

/-- **Exact $k$-Subdomain Decoupling of Full-Kronecker DD-$k$ OpInf (`ddTotalObjective`).** -/
theorem minimizer_ddTotalObjective_iff_forall_subdomain {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : Fin k → ℝ)
    (ops : ∀ i : Fin k, DdSubdomainOps r adj i) :
    (∀ ops' : ∀ i : Fin k, DdSubdomainOps r adj i,
      ddTotalObjective adj Q_hat Q_dot lam_l lam_q ops ≤
        ddTotalObjective adj Q_hat Q_dot lam_l lam_q ops') ↔
      ∀ i : Fin k, ∀ p' : DdSubdomainOps r adj i,
        ddSubdomainObjective adj Q_hat Q_dot (lam_l i) (lam_q i) i
          (ops i).1 (ops i).2.1 (ops i).2.2 ≤
          ddSubdomainObjective adj Q_hat Q_dot (lam_l i) (lam_q i) i p'.1 p'.2.1 p'.2.2 := by
  refine ⟨fun h i p' ↦ ?_, fun h ops' ↦ Finset.sum_le_sum fun i _ ↦ h i (ops' i)⟩
  let ops' : ∀ l : Fin k, DdSubdomainOps r adj l :=
    fun l ↦ if hl : l = i then hl ▸ p' else ops l
  have hle := sub_nonneg.mpr (h ops')
  simp only [ddTotalObjective_def] at hle
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at hle
  · simpa only [ops', ↓reduceDIte, sub_nonneg] using hle
  · intro l _ hli; simp [ops', hli]
  · simp

/-- Combined per-row parameter index for subdomain `i` in non-redundant symmetric DD-$k$ OpInf. -/
abbrev DdSymParamIdx {k : ℕ} (r : Fin k → ℕ) (adj : Fin k → Finset (Fin k)) (i : Fin k) : Type :=
  Fin (r i) ⊕ SymPair (r i) ⊕ (Σ j : {j : Fin k // j ∈ adj i}, Fin (r j.1))

/-- Exact per-row unknown coefficient count `r_i + r_i(r_i + 1)/2 + ∑_{j ∈ adj i} r_j`. -/
theorem card_ddSymParamIdx {k : ℕ} (r : Fin k → ℕ) (adj : Fin k → Finset (Fin k)) (i : Fin k) :
    Fintype.card (DdSymParamIdx r adj i) = r i + r i * (r i + 1) / 2 + ∑ j ∈ adj i, r j := by
  have hsig : Fintype.card (Σ j : {j : Fin k // j ∈ adj i}, Fin (r j.1)) = ∑ j ∈ adj i, r j := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Finset.univ_eq_attach]
    exact Finset.sum_attach (adj i) r
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_symPair, hsig, add_assoc]

/-- Combined per-row parameter index for subdomain `i` in symmetric quadratic-coupled DD-$k$ OpInf,
including interior and adjacent neighbor linear and quadratic blocks. -/
abbrev DdQuadCplSymParamIdx {k : ℕ} (r : Fin k → ℕ) (adj : Fin k → Finset (Fin k))
    (i : Fin k) : Type :=
  Fin (r i) ⊕ SymPair (r i) ⊕
    (Σ j : {j : Fin k // j ∈ adj i}, Fin (r j.1) ⊕ SymPair (r j.1))

/-- Per-row unknown coefficient count for symmetric quadratic-coupled DD-$k$ OpInf. -/
def ddSubdomainQuadCplRowCoeffCount {k : ℕ} (adj : Fin k → Finset (Fin k)) (r : Fin k → ℕ)
    (i : Fin k) : ℕ :=
  sdRowCoeffCount (r i) + ∑ j ∈ adj i, sdRowCoeffCount (r j)

/-- Definitional formula for `ddSubdomainQuadCplRowCoeffCount`. -/
theorem ddSubdomainQuadCplRowCoeffCount_def {k : ℕ} (adj : Fin k → Finset (Fin k))
    (r : Fin k → ℕ) (i : Fin k) :
    ddSubdomainQuadCplRowCoeffCount adj r i =
      sdRowCoeffCount (r i) + ∑ j ∈ adj i, sdRowCoeffCount (r j) := rfl

/-- Cardinality of `DdQuadCplSymParamIdx r adj i` equals `ddSubdomainQuadCplRowCoeffCount`. -/
theorem card_ddQuadCplSymParamIdx {k : ℕ} (r : Fin k → ℕ) (adj : Fin k → Finset (Fin k))
    (i : Fin k) :
    Fintype.card (DdQuadCplSymParamIdx r adj i) = ddSubdomainQuadCplRowCoeffCount adj r i := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin, card_symPair, Fintype.card_sum, ← sdRowCoeffCount_def,
    Finset.univ_eq_attach]
  rw [Finset.sum_attach (adj i) (fun j ↦ sdRowCoeffCount (r j)),
    ddSubdomainQuadCplRowCoeffCount_def, sdRowCoeffCount_def, add_assoc]

/-- Full column rank of a quadratic-coupled DD-$k$ design matrix
`D : Matrix (Fin n_samples) (DdQuadCplSymParamIdx r adj i) ℝ` bounds unknowns by `n_samples`. -/
theorem ddSubdomainQuadCplRowCoeffCount_le_of_injective {k n_samples : ℕ}
    {adj : Fin k → Finset (Fin k)} {r : Fin k → ℕ} {i : Fin k}
    {D : Matrix (Fin n_samples) (DdQuadCplSymParamIdx r adj i) ℝ}
    (hinj : Function.Injective D.mulVecLin) :
    ddSubdomainQuadCplRowCoeffCount adj r i ≤ n_samples := by
  have hcard : Fintype.card (DdQuadCplSymParamIdx r adj i) ≤ Fintype.card (Fin n_samples) := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  rwa [card_ddQuadCplSymParamIdx, Fintype.card_fin] at hcard

/-- Per-row Tikhonov DD-$k$ OpInf objective for row `m : Fin (r i)` of subdomain `i` in
non-redundant `SymPair (r i)` form. -/
noncomputable def ddRowSymObjective {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (i : Fin k) (m : Fin (r i)) (a_row : Fin (r i) → ℝ) (h_row : SymPair (r i) → ℝ)
    (c_row : ∀ j : {j : Fin k // j ∈ adj i}, Fin (r j.1) → ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((Q_hat i)ᵀ *ᵥ a_row + (symKhatriRaoSelf (Q_hat i))ᵀ *ᵥ h_row +
      (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ *ᵥ c_row j) - Q_dot i m)‖ ^ 2 +
    lam_l * (‖WithLp.toLp 2 a_row‖ ^ 2 +
      ∑ j : {j : Fin k // j ∈ adj i}, ‖WithLp.toLp 2 (c_row j)‖ ^ 2) +
    lam_q * ‖WithLp.toLp 2 h_row‖ ^ 2

/-- Definitional formula for `ddRowSymObjective`. -/
theorem ddRowSymObjective_def {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (i : Fin k) (m : Fin (r i)) (a_row : Fin (r i) → ℝ) (h_row : SymPair (r i) → ℝ)
    (c_row : ∀ j : {j : Fin k // j ∈ adj i}, Fin (r j.1) → ℝ) :
    ddRowSymObjective adj Q_hat Q_dot lam_l lam_q i m a_row h_row c_row =
      ‖WithLp.toLp 2 ((Q_hat i)ᵀ *ᵥ a_row + (symKhatriRaoSelf (Q_hat i))ᵀ *ᵥ h_row +
          (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ *ᵥ c_row j) - Q_dot i m)‖ ^ 2 +
        lam_l * (‖WithLp.toLp 2 a_row‖ ^ 2 +
          ∑ j : {j : Fin k // j ∈ adj i}, ‖WithLp.toLp 2 (c_row j)‖ ^ 2) +
        lam_q * ‖WithLp.toLp 2 h_row‖ ^ 2 := rfl

private lemma dd_euclidean_norm_toLp_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ a : ι, (v a) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
private lemma ddSubdomainObjective_eq_sum_rows_gen {k n_t : ℕ} {r : Fin k → ℕ}
    {κ : Type*} [Fintype κ] (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    (i : Fin k) (Z_i : Matrix κ (Fin n_t) ℝ) (lam_l lam_q : ℝ)
    (A_ii : Matrix (Fin (r i)) (Fin (r i)) ℝ) (H_ii : Matrix (Fin (r i)) κ ℝ)
    (A_ij : ∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ) :
    ‖(Q_hat i)ᵀ * A_iiᵀ + Z_iᵀ * H_iiᵀ +
        (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ * (A_ij j)ᵀ) - (Q_dot i)ᵀ‖ ^ 2 +
      lam_l * (‖A_ii‖ ^ 2 + ∑ j : {j : Fin k // j ∈ adj i}, ‖A_ij j‖ ^ 2) +
      lam_q * ‖H_ii‖ ^ 2 =
      ∑ m : Fin (r i),
        (‖WithLp.toLp 2 ((Q_hat i)ᵀ *ᵥ A_ii m + Z_iᵀ *ᵥ H_ii m +
            (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ *ᵥ A_ij j m) - Q_dot i m)‖ ^ 2 +
          lam_l * (‖WithLp.toLp 2 (A_ii m)‖ ^ 2 +
            ∑ j : {j : Fin k // j ∈ adj i}, ‖WithLp.toLp 2 (A_ij j m)‖ ^ 2) +
          lam_q * ‖WithLp.toLp 2 (H_ii m)‖ ^ 2) := by
  rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq A_ii, frobenius_norm_sq_eq H_ii]
  have hcpl_norm : ∑ j : {j : Fin k // j ∈ adj i}, ‖A_ij j‖ ^ 2 =
      ∑ m : Fin (r i), ∑ j : {j : Fin k // j ∈ adj i}, ∑ b : Fin (r j.1), (A_ij j m b) ^ 2 := by
    simp_rw [frobenius_norm_sq_eq]; exact Finset.sum_comm
  rw [hcpl_norm]
  simp_rw [dd_euclidean_norm_toLp_sq]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n_t)))
    (t := (Finset.univ : Finset (Fin (r i))))]
  have hres : ∑ m : Fin (r i), ∑ t : Fin n_t,
      (((Q_hat i)ᵀ * A_iiᵀ + Z_iᵀ * H_iiᵀ +
        (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ * (A_ij j)ᵀ) - (Q_dot i)ᵀ) t m) ^ 2 =
      ∑ m : Fin (r i), ∑ t : Fin n_t,
        (((Q_hat i)ᵀ *ᵥ A_ii m + Z_iᵀ *ᵥ H_ii m +
          (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ *ᵥ A_ij j m) - Q_dot i m) t) ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t _ ↦ by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply]
  rw [hres, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]

/-- **Row-Wise Additive Decoupling of `ddSubdomainSymObjective` into `r_i` Independent Rows.** -/
theorem ddSubdomainSymObjective_eq_sum_rows {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (i : Fin k)
    (A_ii : Matrix (Fin (r i)) (Fin (r i)) ℝ) (H_ii : Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_ij : ∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ) :
    ddSubdomainSymObjective adj Q_hat Q_dot lam_l lam_q i A_ii H_ii A_ij =
      ∑ m : Fin (r i), ddRowSymObjective adj Q_hat Q_dot lam_l lam_q i m
        (A_ii m) (H_ii m) (fun j ↦ A_ij j m) :=
  ddSubdomainObjective_eq_sum_rows_gen adj Q_hat Q_dot i (symKhatriRaoSelf (Q_hat i))
    lam_l lam_q A_ii H_ii A_ij

private lemma dd_sum_rows_minimizer_iff {r_i : ℕ} {α β ι : Type*} {γ : ι → Type*}
    (J : Fin r_i → (α → ℝ) → (β → ℝ) → (∀ j : ι, γ j → ℝ) → ℝ)
    (A : Matrix (Fin r_i) α ℝ) (H : Matrix (Fin r_i) β ℝ)
    (C : ∀ j : ι, Matrix (Fin r_i) (γ j) ℝ) :
    (∀ (A' : Matrix (Fin r_i) α ℝ) (H' : Matrix (Fin r_i) β ℝ)
        (C' : ∀ j : ι, Matrix (Fin r_i) (γ j) ℝ),
      ∑ m : Fin r_i, J m (A m) (H m) (fun j ↦ C j m) ≤
        ∑ m : Fin r_i, J m (A' m) (H' m) (fun j ↦ C' j m)) ↔
      ∀ m : Fin r_i, ∀ (a' : α → ℝ) (h' : β → ℝ) (c' : ∀ j : ι, γ j → ℝ),
        J m (A m) (H m) (fun j ↦ C j m) ≤ J m a' h' c' := by
  refine ⟨fun h m a' h' c' ↦ ?_,
    fun h A' H' C' ↦ Finset.sum_le_sum fun m _ ↦ h m (A' m) (H' m) (fun j ↦ C' j m)⟩
  let A' : Matrix (Fin r_i) α ℝ := fun l ↦ if l = m then a' else A l
  let H' : Matrix (Fin r_i) β ℝ := fun l ↦ if l = m then h' else H l
  let C' : ∀ j : ι, Matrix (Fin r_i) (γ j) ℝ := fun j l ↦ if l = m then c' j else C j l
  have hle := sub_nonneg.mpr (h A' H' C')
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m] at hle
  · simpa only [A', H', C', ↓reduceIte, sub_nonneg] using hle
  · intro l _ hlm; dsimp [A', H', C']; simp [hlm]
  · simp

/-- `(A_ii, H_ii, A_ij)` minimizes `ddSubdomainSymObjective` iff each row `m : Fin (r i)`
independently minimizes `ddRowSymObjective`. -/
theorem minimizer_ddSubdomainSymObjective_iff_forall_row {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (i : Fin k)
    (A_ii : Matrix (Fin (r i)) (Fin (r i)) ℝ) (H_ii : Matrix (Fin (r i)) (SymPair (r i)) ℝ)
    (A_ij : ∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ) :
    (∀ (A' : Matrix (Fin (r i)) (Fin (r i)) ℝ) (H' : Matrix (Fin (r i)) (SymPair (r i)) ℝ)
        (C' : ∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ),
      ddSubdomainSymObjective adj Q_hat Q_dot lam_l lam_q i A_ii H_ii A_ij ≤
        ddSubdomainSymObjective adj Q_hat Q_dot lam_l lam_q i A' H' C') ↔
      ∀ m : Fin (r i), ∀ (a' : Fin (r i) → ℝ) (h' : SymPair (r i) → ℝ)
          (c' : ∀ j : {j : Fin k // j ∈ adj i}, Fin (r j.1) → ℝ),
        ddRowSymObjective adj Q_hat Q_dot lam_l lam_q i m
          (A_ii m) (H_ii m) (fun j ↦ A_ij j m) ≤
          ddRowSymObjective adj Q_hat Q_dot lam_l lam_q i m a' h' c' := by
  simp_rw [ddSubdomainSymObjective_eq_sum_rows]
  exact dd_sum_rows_minimizer_iff _ A_ii H_ii A_ij

/-- Subdomain design matrix `D_i ∈ ℝ^{n_t × DdSymParamIdx r adj i}` concatenating `(Q_hat i)ᵀ`,
`(symKhatriRaoSelf (Q_hat i))ᵀ`, and `(Q_hat j)ᵀ` for `j ∈ adj i`. -/
def ddSubdomainSymDesignMatrix {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (i : Fin k) :
    Matrix (Fin n_t) (DdSymParamIdx r adj i) ℝ :=
  fun t idx ↦ match idx with
    | .inl a => Q_hat i a t
    | .inr (.inl p) => symKhatriRaoSelf (Q_hat i) p t
    | .inr (.inr ⟨j, b⟩) => Q_hat j.1 b t

/-- Definitional formula for `ddSubdomainSymDesignMatrix`. -/
theorem ddSubdomainSymDesignMatrix_def {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (i : Fin k) :
    ddSubdomainSymDesignMatrix adj Q_hat i = fun t idx ↦ match idx with
      | .inl a => Q_hat i a t
      | .inr (.inl p) => symKhatriRaoSelf (Q_hat i) p t
      | .inr (.inr ⟨j, b⟩) => Q_hat j.1 b t := rfl

/-- Diagonal Tikhonov penalty matrix `Λ_i` weighting interior and coupling linear blocks by
`lam_l` and the interior quadratic block by `lam_q`. -/
def ddSubdomainSymPenaltyMatrix {k : ℕ} (r : Fin k → ℕ) (adj : Fin k → Finset (Fin k))
    (lam_l lam_q : ℝ) (i : Fin k) : Matrix (DdSymParamIdx r adj i) (DdSymParamIdx r adj i) ℝ :=
  Matrix.diagonal fun idx ↦ match idx with
    | .inl _ => lam_l
    | .inr (.inl _) => lam_q
    | .inr (.inr _) => lam_l

/-- Definitional formula for `ddSubdomainSymPenaltyMatrix`. -/
theorem ddSubdomainSymPenaltyMatrix_def {k : ℕ} (r : Fin k → ℕ) (adj : Fin k → Finset (Fin k))
    (lam_l lam_q : ℝ) (i : Fin k) :
    ddSubdomainSymPenaltyMatrix r adj lam_l lam_q i = Matrix.diagonal fun idx ↦ match idx with
      | .inl _ => lam_l
      | .inr (.inl _) => lam_q
      | .inr (.inr _) => lam_l := rfl

/-- Closed-form normal-equation solution matrix `(D_iᵀ * D_i + Λ_i)⁻¹ * D_iᵀ * (Q_dot i)ᵀ`. -/
noncomputable def ddSubdomainSymNormalSol {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (i : Fin k) :
    Matrix (DdSymParamIdx r adj i) (Fin (r i)) ℝ :=
  ((ddSubdomainSymDesignMatrix adj Q_hat i)ᵀ * ddSubdomainSymDesignMatrix adj Q_hat i +
      ddSubdomainSymPenaltyMatrix r adj lam_l lam_q i)⁻¹ *
    (ddSubdomainSymDesignMatrix adj Q_hat i)ᵀ * (Q_dot i)ᵀ

/-- Definitional formula for `ddSubdomainSymNormalSol`. -/
theorem ddSubdomainSymNormalSol_def {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (i : Fin k) :
    ddSubdomainSymNormalSol adj Q_hat Q_dot lam_l lam_q i =
      ((ddSubdomainSymDesignMatrix adj Q_hat i)ᵀ * ddSubdomainSymDesignMatrix adj Q_hat i +
          ddSubdomainSymPenaltyMatrix r adj lam_l lam_q i)⁻¹ *
        (ddSubdomainSymDesignMatrix adj Q_hat i)ᵀ * (Q_dot i)ᵀ := rfl

/-- Learned interior linear operator `A_{i,i}` extracted from `ddSubdomainSymNormalSol`. -/
noncomputable def ddLearnedIntLin {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (i : Fin k) :
    Matrix (Fin (r i)) (Fin (r i)) ℝ :=
  fun m a ↦ ddSubdomainSymNormalSol adj Q_hat Q_dot lam_l lam_q i (.inl a) m

/-- Learned interior symmetric quadratic operator `H_{i,i}` from `ddSubdomainSymNormalSol`. -/
noncomputable def ddLearnedIntQuad {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (i : Fin k) :
    Matrix (Fin (r i)) (SymPair (r i)) ℝ :=
  fun m p ↦ ddSubdomainSymNormalSol adj Q_hat Q_dot lam_l lam_q i (.inr (.inl p)) m

/-- Learned interface coupling operators `A_{i,j}` (`j ∈ adj i`) from `ddSubdomainSymNormalSol`. -/
noncomputable def ddLearnedCplLin {k n_t : ℕ} {r : Fin k → ℕ} (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (lam_l lam_q : ℝ) (i : Fin k)
    (j : {j : Fin k // j ∈ adj i}) : Matrix (Fin (r i)) (Fin (r j.1)) ℝ :=
  fun m b ↦ ddSubdomainSymNormalSol adj Q_hat Q_dot lam_l lam_q i (.inr (.inr ⟨j, b⟩)) m

private def ddGenDesignMatrix {k n_t : ℕ} {r : Fin k → ℕ} {κ : Type*}
    (adj : Fin k → Finset (Fin k)) (Q_hat : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    (i : Fin k) (Z_i : Matrix κ (Fin n_t) ℝ) :
    Matrix (Fin n_t) (Fin (r i) ⊕ κ ⊕ (Σ j : {j : Fin k // j ∈ adj i}, Fin (r j.1))) ℝ :=
  fun t idx ↦ match idx with
    | .inl a => Q_hat i a t | .inr (.inl p) => Z_i p t | .inr (.inr ⟨j, b⟩) => Q_hat j.1 b t

private def ddGenPenaltyWeights {k : ℕ} (r : Fin k → ℕ) (adj : Fin k → Finset (Fin k))
    {κ : Type*} (i : Fin k) (lam_l lam_q : ℝ) :
    Fin (r i) ⊕ κ ⊕ (Σ j : {j : Fin k // j ∈ adj i}, Fin (r j.1)) → ℝ
  | .inl _ => lam_l | .inr (.inl _) => lam_q | .inr (.inr _) => lam_l

private lemma dd_row_tikhonov_unique_gen {k n_t : ℕ} {r : Fin k → ℕ}
    {κ : Type*} [Fintype κ] [DecidableEq κ] (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) (i : Fin k)
    (Z_i : Matrix κ (Fin n_t) ℝ) {lam_l lam_q : ℝ} (hlam_l : 0 < lam_l) (hlam_q : 0 < lam_q)
    (m : Fin (r i)) :
    let D := ddGenDesignMatrix adj Q_hat i Z_i
    let w := ddGenPenaltyWeights r adj (κ := κ) i lam_l lam_q
    let x_star := (Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot i m)
    let a_star : Fin (r i) → ℝ := fun a ↦ x_star (.inl a)
    let h_star : κ → ℝ := fun p ↦ x_star (.inr (.inl p))
    let c_star : ∀ j : {j : Fin k // j ∈ adj i}, Fin (r j.1) → ℝ :=
      fun j b ↦ x_star (.inr (.inr ⟨j, b⟩))
    let rowJ := fun (a : Fin (r i) → ℝ) (h : κ → ℝ)
        (c : ∀ j : {j : Fin k // j ∈ adj i}, Fin (r j.1) → ℝ) ↦
      ‖WithLp.toLp 2 ((Q_hat i)ᵀ *ᵥ a + Z_iᵀ *ᵥ h +
          (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ *ᵥ c j) - Q_dot i m)‖ ^ 2 +
        lam_l * (‖WithLp.toLp 2 a‖ ^ 2 +
          ∑ j : {j : Fin k // j ∈ adj i}, ‖WithLp.toLp 2 (c j)‖ ^ 2) +
        lam_q * ‖WithLp.toLp 2 h‖ ^ 2
    (∀ a' h' c', rowJ a_star h_star c_star ≤ rowJ a' h' c') ∧
      ∀ a' h' c', (∀ a'' h'' c'', rowJ a' h' c' ≤ rowJ a'' h'' c'') →
        a' = a_star ∧ h' = h_star ∧ c' = c_star := by
  intro D w x_star a_star h_star c_star rowJ
  have hw : ∀ idx, 0 < w idx := fun idx ↦ by rcases idx with _ | (_ | _) <;> assumption
  obtain ⟨hmin, huniq⟩ := weighted_tikhonov_unique_min D (Q_dot i m) hw
  let pack := fun (a : Fin (r i) → ℝ) (h : κ → ℝ)
      (c : ∀ j : {j : Fin k // j ∈ adj i}, Fin (r j.1) → ℝ)
      (idx : Fin (r i) ⊕ κ ⊕ (Σ j : {j : Fin k // j ∈ adj i}, Fin (r j.1))) ↦
    match idx with | .inl u => a u | .inr (.inl p) => h p | .inr (.inr ⟨j, b⟩) => c j b
  have heq_J : ∀ a h c, rowJ a h c = (∑ t : Fin n_t, ((D *ᵥ pack a h c - Q_dot i m) t) ^ 2) +
      ∑ idx, w idx * (pack a h c idx) ^ 2 := fun a h c ↦ by
    dsimp only [rowJ]; simp_rw [dd_euclidean_norm_toLp_sq]
    have hD : D *ᵥ pack a h c = (Q_hat i)ᵀ *ᵥ a + Z_iᵀ *ᵥ h +
        ∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ *ᵥ c j := by
      ext t
      simp only [D, ddGenDesignMatrix, pack, Matrix.mulVec, dotProduct, Pi.add_apply,
        Finset.sum_apply, Matrix.transpose_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
      exact (add_assoc _ _ _).symm
    have hW : ∑ idx, w idx * (pack a h c idx) ^ 2 = lam_l * ((∑ u : Fin (r i), (a u) ^ 2) +
          ∑ j : {j : Fin k // j ∈ adj i}, ∑ b : Fin (r j.1), (c j b) ^ 2) +
          lam_q * (∑ p : κ, (h p) ^ 2) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
      dsimp only [w, ddGenPenaltyWeights, pack]; simp only [← Finset.mul_sum]; ring
    rw [hD, hW, add_assoc]
  have hpack_star : pack a_star h_star c_star = x_star := by
    ext idx; rcases idx with _ | (_ | ⟨_, _⟩) <;> rfl
  refine ⟨fun a' h' c' ↦ ?_, fun a' h' c' hopt ↦ ?_⟩
  · rw [heq_J, heq_J, hpack_star]; exact hmin (pack a' h' c')
  · have hsum_opt : ∀ x, (∑ t : Fin n_t, ((D *ᵥ pack a' h' c' - Q_dot i m) t) ^ 2) +
          ∑ idx, w idx * (pack a' h' c' idx) ^ 2 ≤
        (∑ t : Fin n_t, ((D *ᵥ x - Q_dot i m) t) ^ 2) + ∑ idx, w idx * (x idx) ^ 2 := fun x ↦ by
      have hx : x = pack (fun u ↦ x (.inl u)) (fun p ↦ x (.inr (.inl p)))
          (fun j b ↦ x (.inr (.inr ⟨j, b⟩))) := by
        ext idx; rcases idx with _ | (_ | ⟨_, _⟩) <;> rfl
      rw [hx, ← heq_J, ← heq_J]; exact hopt _ _ _
    have heq : pack a' h' c' = pack a_star h_star c_star :=
      (huniq (pack a' h' c') hsum_opt).trans hpack_star.symm
    exact ⟨funext fun u ↦ congrArg (fun v ↦ v (.inl u)) heq,
      funext fun p ↦ congrArg (fun v ↦ v (.inr (.inl p))) heq,
      funext fun j ↦ funext fun b ↦ congrArg (fun v ↦ v (.inr (.inr ⟨j, b⟩))) heq⟩

private lemma ddSubdomainSymNormalSol_eq_mulVec {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    (lam_l lam_q : ℝ) (i : Fin k) (m : Fin (r i)) (idx : DdSymParamIdx r adj i) :
    ddSubdomainSymNormalSol adj Q_hat Q_dot lam_l lam_q i idx m =
      (((ddGenDesignMatrix adj Q_hat i (symKhatriRaoSelf (Q_hat i)))ᵀ *
          ddGenDesignMatrix adj Q_hat i (symKhatriRaoSelf (Q_hat i)) +
          Matrix.diagonal (ddGenPenaltyWeights r adj (κ := SymPair (r i)) i lam_l lam_q))⁻¹ *ᵥ
        ((ddGenDesignMatrix adj Q_hat i (symKhatriRaoSelf (Q_hat i)))ᵀ *ᵥ Q_dot i m)) idx := by
  let D := ddSubdomainSymDesignMatrix adj Q_hat i
  let Λ := ddSubdomainSymPenaltyMatrix r adj lam_l lam_q i
  have hD : D = ddGenDesignMatrix adj Q_hat i (symKhatriRaoSelf (Q_hat i)) := by
    ext t idx'; rcases idx' with _ | (_ | ⟨_, _⟩) <;> rfl
  have hΛ : Λ = Matrix.diagonal (ddGenPenaltyWeights r adj (κ := SymPair (r i)) i lam_l lam_q) := by
    ext a b; rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
      simp [Λ, ddSubdomainSymPenaltyMatrix, ddGenPenaltyWeights, Matrix.diagonal_apply]
  rw [← hD, ← hΛ]
  have h1 : (((Dᵀ * D + Λ)⁻¹ * Dᵀ) *ᵥ Q_dot i m) idx =
      ((Dᵀ * D + Λ)⁻¹ * Dᵀ * (Q_dot i)ᵀ) idx m := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  have h2 : (((Dᵀ * D + Λ)⁻¹ * Dᵀ) *ᵥ Q_dot i m) idx =
      ((Dᵀ * D + Λ)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot i m)) idx := by rw [Matrix.mulVec_mulVec]
  exact h1.symm.trans h2

private lemma ddRowSymObjective_unique_min {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k)) (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    {lam_l lam_q : ℝ} (hlam_l : 0 < lam_l) (hlam_q : 0 < lam_q) (i : Fin k) (m : Fin (r i)) :
    let A_star := ddLearnedIntLin adj Q_hat Q_dot lam_l lam_q i
    let H_star := ddLearnedIntQuad adj Q_hat Q_dot lam_l lam_q i
    let C_star := ddLearnedCplLin adj Q_hat Q_dot lam_l lam_q i
    (∀ a' h' c', ddRowSymObjective adj Q_hat Q_dot lam_l lam_q i m
        (A_star m) (H_star m) (fun j ↦ C_star j m) ≤
        ddRowSymObjective adj Q_hat Q_dot lam_l lam_q i m a' h' c') ∧
    ∀ a' h' c', (∀ a'' h'' c'', ddRowSymObjective adj Q_hat Q_dot lam_l lam_q i m a' h' c' ≤
        ddRowSymObjective adj Q_hat Q_dot lam_l lam_q i m a'' h'' c'') →
      a' = A_star m ∧ h' = H_star m ∧ c' = fun j ↦ C_star j m := by
  intro A_star H_star C_star
  let D := ddGenDesignMatrix adj Q_hat i (symKhatriRaoSelf (Q_hat i))
  let w := ddGenPenaltyWeights r adj (κ := SymPair (r i)) i lam_l lam_q
  have hgen := dd_row_tikhonov_unique_gen adj Q_hat Q_dot i (symKhatriRaoSelf (Q_hat i))
    hlam_l hlam_q m
  have ha : A_star m = fun a ↦ ((Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot i m)) (.inl a) :=
    funext fun a ↦ ddSubdomainSymNormalSol_eq_mulVec adj Q_hat Q_dot lam_l lam_q i m (.inl a)
  have hh : H_star m = fun p ↦
      ((Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot i m)) (.inr (.inl p)) :=
    funext fun p ↦ ddSubdomainSymNormalSol_eq_mulVec adj Q_hat Q_dot lam_l lam_q i m (.inr (.inl p))
  have hc : (fun j ↦ C_star j m) = fun j b ↦
      ((Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot i m)) (.inr (.inr ⟨j, b⟩)) :=
    funext fun j ↦ funext fun b ↦
      ddSubdomainSymNormalSol_eq_mulVec adj Q_hat Q_dot lam_l lam_q i m (.inr (.inr ⟨j, b⟩))
  rw [ha, hh, hc]; exact hgen

/-- **Global Existence and Uniqueness (`∃!`) for Subdomain DD-$k$ OpInf.** When `0 < lam_l` and
`0 < lam_q`, `(ddLearnedIntLin, ddLearnedIntQuad, ddLearnedCplLin)` is the unique global minimizer
of `ddSubdomainSymObjective` for subdomain `i : Fin k`. -/
theorem existsUnique_minimizer_ddSubdomainSymObjective {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    {lam_l lam_q : ℝ} (hlam_l : 0 < lam_l) (hlam_q : 0 < lam_q) (i : Fin k) :
    ∃! p : DdSubdomainSymOps r adj i, ∀ p' : DdSubdomainSymOps r adj i,
        ddSubdomainSymObjective adj Q_hat Q_dot lam_l lam_q i p.1 p.2.1 p.2.2 ≤
          ddSubdomainSymObjective adj Q_hat Q_dot lam_l lam_q i p'.1 p'.2.1 p'.2.2 := by
  let A_star := ddLearnedIntLin adj Q_hat Q_dot lam_l lam_q i
  let H_star := ddLearnedIntQuad adj Q_hat Q_dot lam_l lam_q i
  let C_star := ddLearnedCplLin adj Q_hat Q_dot lam_l lam_q i
  have hrow := fun m ↦ ddRowSymObjective_unique_min adj Q_hat Q_dot hlam_l hlam_q i m
  refine ⟨(A_star, H_star, C_star), fun ⟨A', H', C'⟩ ↦
    (minimizer_ddSubdomainSymObjective_iff_forall_row adj Q_hat Q_dot lam_l lam_q i
      A_star H_star C_star).mpr (fun m ↦ (hrow m).1) A' H' C', ?_⟩
  rintro ⟨A', H', C'⟩ hopt
  have hrows := (minimizer_ddSubdomainSymObjective_iff_forall_row adj Q_hat Q_dot lam_l lam_q i
    A' H' C').mp (fun A'' H'' C'' ↦ hopt (A'', H'', C''))
  have hEq := fun m ↦ (hrow m).2 (A' m) (H' m) (fun j ↦ C' j m) (hrows m)
  refine Prod.ext (funext fun m ↦ (hEq m).1) (Prod.ext (funext fun m ↦ (hEq m).2.1) ?_)
  ext j m b; exact congrFun (congrFun (hEq m).2.2 j) b

/-- **Global Existence and Uniqueness (`∃!`) for Total $k$-Subdomain DD-$k$ OpInf.** When
`0 < lam_l i` and `0 < lam_q i` for every `i : Fin k`, `ddTotalSymObjective` admits a unique
global minimizer across all $k$ subdomains. -/
theorem existsUnique_minimizer_ddTotalSymObjective {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ) {lam_l lam_q : Fin k → ℝ}
    (hlam_l : ∀ i : Fin k, 0 < lam_l i) (hlam_q : ∀ i : Fin k, 0 < lam_q i) :
    ∃! ops : ∀ i : Fin k, DdSubdomainSymOps r adj i,
      ∀ ops' : ∀ i : Fin k, DdSubdomainSymOps r adj i,
        ddTotalSymObjective adj Q_hat Q_dot lam_l lam_q ops ≤
          ddTotalSymObjective adj Q_hat Q_dot lam_l lam_q ops' := by
  have hsub := fun i ↦
    existsUnique_minimizer_ddSubdomainSymObjective adj Q_hat Q_dot (hlam_l i) (hlam_q i) i
  refine ⟨fun i ↦ (hsub i).choose,
    (minimizer_ddTotalSymObjective_iff_forall_subdomain adj Q_hat Q_dot lam_l lam_q _).mpr
      fun i ↦ (hsub i).choose_spec.1,
    fun ops' hopt ↦ funext fun i ↦ (hsub i).choose_spec.2 (ops' i)
      ((minimizer_ddTotalSymObjective_iff_forall_subdomain adj Q_hat Q_dot lam_l lam_q ops').mp
        hopt i)⟩

/-- **Global Existence and Uniqueness (`∃!`) for Full-Kronecker Subdomain DD-$k$ OpInf** when
both regularization parameters `lam_l` and `lam_q` are strictly positive. -/
theorem existsUnique_minimizer_ddSubdomainObjective {k n_t : ℕ} {r : Fin k → ℕ}
    (adj : Fin k → Finset (Fin k))
    (Q_hat Q_dot : ∀ l : Fin k, Matrix (Fin (r l)) (Fin n_t) ℝ)
    {lam_l lam_q : ℝ} (hlam_l : 0 < lam_l) (hlam_q : 0 < lam_q) (i : Fin k) :
    ∃! p : DdSubdomainOps r adj i, ∀ p' : DdSubdomainOps r adj i,
        ddSubdomainObjective adj Q_hat Q_dot lam_l lam_q i p.1 p.2.1 p.2.2 ≤
          ddSubdomainObjective adj Q_hat Q_dot lam_l lam_q i p'.1 p'.2.1 p'.2.2 := by
  let D := ddGenDesignMatrix adj Q_hat i (khatriRaoSelf (Q_hat i))
  let w := ddGenPenaltyWeights r adj (κ := Fin (r i) × Fin (r i)) i lam_l lam_q
  let x_row (m : Fin (r i)) := (Dᵀ * D + Matrix.diagonal w)⁻¹ *ᵥ (Dᵀ *ᵥ Q_dot i m)
  let A_star : Matrix (Fin (r i)) (Fin (r i)) ℝ := fun m a ↦ x_row m (.inl a)
  let H_star : Matrix (Fin (r i)) (Fin (r i) × Fin (r i)) ℝ :=
    fun m q ↦ x_row m (.inr (.inl q))
  let C_star : ∀ j : {j : Fin k // j ∈ adj i}, Matrix (Fin (r i)) (Fin (r j.1)) ℝ :=
    fun j m b ↦ x_row m (.inr (.inr ⟨j, b⟩))
  have hrow := fun m ↦ dd_row_tikhonov_unique_gen adj Q_hat Q_dot i (khatriRaoSelf (Q_hat i))
    hlam_l hlam_q m
  let rowF : Fin (r i) → (Fin (r i) → ℝ) → (Fin (r i) × Fin (r i) → ℝ) →
      (∀ j : {j : Fin k // j ∈ adj i}, Fin (r j.1) → ℝ) → ℝ := fun m a h c ↦
    ‖WithLp.toLp 2 ((Q_hat i)ᵀ *ᵥ a + (khatriRaoSelf (Q_hat i))ᵀ *ᵥ h +
        (∑ j : {j : Fin k // j ∈ adj i}, (Q_hat j.1)ᵀ *ᵥ c j) - Q_dot i m)‖ ^ 2 +
      lam_l * (‖WithLp.toLp 2 a‖ ^ 2 +
        ∑ j : {j : Fin k // j ∈ adj i}, ‖WithLp.toLp 2 (c j)‖ ^ 2) +
      lam_q * ‖WithLp.toLp 2 h‖ ^ 2
  have heq_obj : ∀ A H C, ddSubdomainObjective adj Q_hat Q_dot lam_l lam_q i A H C =
      ∑ m : Fin (r i), rowF m (A m) (H m) (fun j ↦ C j m) := fun A H C ↦
    ddSubdomainObjective_eq_sum_rows_gen adj Q_hat Q_dot i (khatriRaoSelf (Q_hat i))
      lam_l lam_q A H C
  refine ⟨(A_star, H_star, C_star), fun ⟨A', H', C'⟩ ↦ ?_, ?_⟩
  · rw [heq_obj, heq_obj]
    exact Finset.sum_le_sum fun m _ ↦ (hrow m).1 (A' m) (H' m) (fun j ↦ C' j m)
  · intro ⟨A', H', C'⟩ hopt
    have hrows : ∀ m a'' h'' c'', rowF m (A' m) (H' m) (fun j ↦ C' j m) ≤ rowF m a'' h'' c'' :=
      (dd_sum_rows_minimizer_iff rowF A' H' C').mp fun A'' H'' C'' ↦ by
        rw [← heq_obj, ← heq_obj]; exact hopt (A'', H'', C'')
    have hEq := fun m ↦ (hrow m).2 (A' m) (H' m) (fun j ↦ C' j m) (hrows m)
    refine Prod.ext (funext fun m ↦ (hEq m).1) (Prod.ext (funext fun m ↦ (hEq m).2.1) ?_)
    ext j m b; exact congrFun (congrFun (hEq m).2.2 j) b

/-- Cardinality of the full $k$-subdomain regularization hyperparameter grid `Fin k → G_l × G_q`
equals `(|G_l| * |G_q|) ^ k`. -/
theorem card_hyperparamGrid (k : ℕ) (G_l G_q : Type*)
    [Fintype G_l] [Fintype G_q] :
    Fintype.card (Fin k → G_l × G_q) = (Fintype.card G_l * Fintype.card G_q) ^ k := by
  simp [Fintype.card_prod, Fintype.card_fin]

/-- **Exponential Scaling of Per-Subdomain Hyperparameter Search (`m^2 < m^{2k}`).** Whenever
there are at least two candidate values per hyperparameter (`2 ≤ m`) and at least two subdomains
(`2 ≤ k`), independent per-subdomain tuning strictly exceeds a single shared hyperparameter pair. -/
theorem sharedHyperparamGrid_lt_ddHyperparamGrid {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    Fintype.card (Fin m × Fin m) < Fintype.card (Fin k → Fin m × Fin m) := by
  have h1 : Fintype.card (Fin m × Fin m) = m ^ 2 := by
    simp [Fintype.card_prod, Fintype.card_fin, pow_two]
  have h2 : Fintype.card (Fin k → Fin m × Fin m) = m ^ (2 * k) := by
    simp [Fintype.card_prod, Fintype.card_fin, ← pow_two, ← pow_mul]
  rw [h1, h2]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-! ### Part 5: Concrete Non-Degenerate Overlapping Intended-Domain Witness (`k = 3, n = 6`) -/

/-- Explicit covering of `Fin 6` by three overlapping subdomains `S 0 = {0, 1, 2}`,
`S 1 = {1, 2, 3, 4}`, and `S 2 = {3, 4, 5}`, realizing the chain adjacency `rectChainAdj`. -/
def dd3BenchmarkSubdomains : Fin 3 → Finset (Fin 6) :=
  ![{0, 1, 2}, {1, 2, 3, 4}, {3, 4, 5}]

/-- Definitional formula for `dd3BenchmarkSubdomains`. -/
theorem dd3BenchmarkSubdomains_def :
    dd3BenchmarkSubdomains = ![{0, 1, 2}, {1, 2, 3, 4}, {3, 4, 5}] := rfl

/-- The three overlapping benchmark subdomains cover all of `Fin 6`. -/
theorem dd3BenchmarkSubdomains_biUnion_univ :
    Finset.univ.biUnion dd3BenchmarkSubdomains = Finset.univ := by decide

/-- Strict overlapping degree-of-freedom excess `6 < ∑ i, (dd3BenchmarkSubdomains i).card`. -/
theorem dd3BenchmarkSubdomains_card_gt :
    Fintype.card (Fin 6) < ∑ i : Fin 3, (dd3BenchmarkSubdomains i).card := by decide

/-- Adjacent subdomain overlaps `{1, 2}` and `{3, 4}` for `dd3BenchmarkSubdomains`. -/
theorem dd3BenchmarkSubdomains_overlaps :
    dd3BenchmarkSubdomains 0 ∩ dd3BenchmarkSubdomains 1 = {1, 2} ∧
      dd3BenchmarkSubdomains 1 ∩ dd3BenchmarkSubdomains 2 = {3, 4} := by decide

/-- End-to-end DD-3 intended-domain summary on `Fin 6` with `rectChainAdj` coupling,
non-degenerate quadratic POD reduced dimensions `r = ![2, 2, 2]`, and positive regularizers
`lam_l = 1`, `lam_q = 1`. -/
theorem dd3Benchmark_summary
    (t_init t_final : ℝ) (f : ℝ → (Fin 6 → ℝ) → (Fin 6 → ℝ))
    (f_int : ∀ i : Fin 3, ℝ → ({a : Fin 6 // a ∈ dd3BenchmarkSubdomains i} → ℝ) →
      ({a : Fin 6 // a ∈ dd3BenchmarkSubdomains i} → ℝ))
    (f_cpl : ∀ i j : Fin 3, ℝ → ({a : Fin 6 // a ∈ dd3BenchmarkSubdomains j} → ℝ) →
      ({a : Fin 6 // a ∈ dd3BenchmarkSubdomains i} → ℝ))
    (hf : ∀ (t : ℝ) (q : Fin 6 → ℝ) (i : Fin 3)
        (a : {a : Fin 6 // a ∈ dd3BenchmarkSubdomains i}),
      f t q a.1 = f_int i t (restrictSubdomain (dd3BenchmarkSubdomains i) q) a +
        ∑ j ∈ rectChainAdj i, f_cpl i j t (restrictSubdomain (dd3BenchmarkSubdomains j) q) a)
    (q_init : Fin 6 → ℝ) (q : ℝ → (Fin 6 → ℝ))
    {n_t : ℕ} (Q_hat Q_dot : ∀ l : Fin 3, Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) l)) (Fin n_t) ℝ) :
    Fintype.card (Fin 6) < ∑ i : Fin 3, (dd3BenchmarkSubdomains i).card ∧
      (IsFomTrajectory t_init t_final f q_init q ↔
        IsDdFomTrajectory dd3BenchmarkSubdomains rectChainAdj t_init t_final f_int f_cpl
          (fun i ↦ restrictSubdomain (dd3BenchmarkSubdomains i) q_init)
          (fun i t ↦ restrictSubdomain (dd3BenchmarkSubdomains i) (q t))) ∧
      (∀ i : Fin 3, i ∉ rectChainAdj i) ∧
      (∃! ops : ∀ i : Fin 3, DdSubdomainSymOps (![2, 2, 2]) rectChainAdj i,
        ∀ ops' : ∀ i : Fin 3, DdSubdomainSymOps (![2, 2, 2]) rectChainAdj i,
          ddTotalSymObjective rectChainAdj Q_hat Q_dot (fun _ ↦ 1) (fun _ ↦ 1) ops ≤
            ddTotalSymObjective rectChainAdj Q_hat Q_dot (fun _ ↦ 1) (fun _ ↦ 1) ops') :=
  ⟨dd3BenchmarkSubdomains_card_gt,
    isFomTrajectory_iff_isDdFomTrajectory dd3BenchmarkSubdomains_biUnion_univ rectChainAdj
      t_init t_final f f_int f_cpl hf q_init q,
    notMem_rectChainAdj_self,
    existsUnique_minimizer_ddTotalSymObjective rectChainAdj Q_hat Q_dot
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)⟩

end Papers.arxiv_2311_00883
