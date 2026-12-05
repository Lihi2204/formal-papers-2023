module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenglin Fan, Ping Li, Hanyu Peng, "Faster
   Algorithms for Generalized Mean Densest Subgraph Problem", arXiv:2310.11377,
   https://arxiv.org/abs/2310.11377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Mean Densest Subgraph: Core Definitions and Semantic API

This module formalizes the technical preliminaries (Section 2, `main.tex:288-316`) and the
vertex-removal loss value (Definition 3.2, `main.tex:338-344`) of Chenglin Fan,
Ping Li, and Hanyu Peng, *"Faster Algorithms for Generalized Mean Densest Subgraph Problem"*
(`arXiv:2310.11377`), built directly on `Mathlib.Combinatorics.SimpleGraph.Finite`.

## Main definitions

- `inducedNeighbors`: the induced neighborhood `N(v) ∩ S` for `v ∈ S` (empty for `v ∉ S`).
- `inducedDegree`: the induced degree `d_v(S) = |N(v) ∩ S|` for `v ∈ S` (and `0` for `v ∉ S`).
- `pPowerDensity`: the `p`-th-power degree objective `f_p(S) = ∑ v ∈ S, d_v(S)^p / |S|`.
- `pDensity`: the `p`-mean density `M_p(S) = f_p(S)^(1/p)`.
- `lossValue`: the vertex-removal loss `Δ_v(S)` from Definition 3.2.
- `IsOptimalPPowerSubgraph`, `IsOptimalPDensitySubgraph`: optimality predicates for `f_p` and `M_p`.

## Main results

- `sum_inducedDegree_eq_two_mul_card_edgeFinset`,
  `pPowerDensity_one_eq_two_mul_card_edgeFinset_div`: handshaking formula
  `f_1(S) = 2 * |E(G[S])| / |S|` (`main.tex:297`).
- `isOptimalPDensitySubgraph_iff_isOptimalPPowerSubgraph`: for `p > 0`, maximizing `M_p` is
  equivalent to maximizing `f_p` (`main.tex:316`).
- `sum_rpow_sub_erase_eq_lossValue`, `pPowerDensity_erase`: exact deletion identities for `Δ_v(S)`.
-/

public section

namespace Papers.arxiv_2310_11377

variable {V : Type*}

/-- The neighborhood `N(v) ∩ S` of a vertex `v` in the subgraph induced by `S` (empty if `v ∉ S`),
matching Section 2 (`main.tex:290-291`). -/
noncomputable def inducedNeighbors (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  let _ : Decidable (v ∈ S) := Classical.propDecidable _
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  if v ∈ S then S.filter (G.Adj v) else ∅

/-- The induced degree `d_v(S) = |N(v) ∩ S|` for `v ∈ S`, and `0` for `v ∉ S`
(`main.tex:291`). -/
noncomputable def inducedDegree (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (inducedNeighbors G S v).card

/-- The `p`-th-power degree objective `f_p(S) = ∑ v ∈ S, d_v(S)^p / |S|` (`main.tex:308`), equal
to `0` when `S = ∅`. -/
noncomputable def pPowerDensity (G : SimpleGraph V) (p : ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, (inducedDegree G S v : ℝ) ^ p / (S.card : ℝ)

/-- The `p`-density `M_p(S) = f_p(S)^(1/p)` (`main.tex:313`). -/
noncomputable def pDensity (G : SimpleGraph V) (p : ℝ) (S : Finset V) : ℝ :=
  (pPowerDensity G p S) ^ (1 / p)

/-- The loss/decrease value `Δ_v(S) = d_v(S)^p + ∑_{u ∈ N(v) ∩ S} (d_u(S)^p - (d_u(S) - 1)^p)`
resulting from removing `v` from `S` (Definition 3.2, `main.tex:338-344`). -/
noncomputable def lossValue (G : SimpleGraph V) (p : ℝ) (S : Finset V) (v : V) : ℝ :=
  (inducedDegree G S v : ℝ) ^ p +
    ∑ u ∈ inducedNeighbors G S v,
      ((inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p)

/-- `T` maximizes the `p`-th-power degree objective `f_p` among all finite vertex subsets. -/
def IsOptimalPPowerSubgraph (G : SimpleGraph V) (p : ℝ) (T : Finset V) : Prop :=
  ∀ S : Finset V, pPowerDensity G p S ≤ pPowerDensity G p T

/-- `T` maximizes the `p`-density `M_p` among all finite vertex subsets. -/
def IsOptimalPDensitySubgraph (G : SimpleGraph V) (p : ℝ) (T : Finset V) : Prop :=
  ∀ S : Finset V, pDensity G p S ≤ pDensity G p T

/-- Characterization of `IsOptimalPPowerSubgraph`. -/
theorem isOptimalPPowerSubgraph_iff {G : SimpleGraph V} {p : ℝ} {T : Finset V} :
    IsOptimalPPowerSubgraph G p T ↔ ∀ S : Finset V, pPowerDensity G p S ≤ pPowerDensity G p T := by
  rfl

/-- Applying optimality of `T` for `f_p` to any finite vertex subset `S`. -/
theorem IsOptimalPPowerSubgraph.le {G : SimpleGraph V} {p : ℝ} {T : Finset V}
    (hT : IsOptimalPPowerSubgraph G p T) (S : Finset V) :
    pPowerDensity G p S ≤ pPowerDensity G p T :=
  hT S

/-- Characterization of `IsOptimalPDensitySubgraph`. -/
theorem isOptimalPDensitySubgraph_iff {G : SimpleGraph V} {p : ℝ} {T : Finset V} :
    IsOptimalPDensitySubgraph G p T ↔ ∀ S : Finset V, pDensity G p S ≤ pDensity G p T := by
  rfl

/-- Applying optimality of `T` for `M_p` to any finite vertex subset `S`. -/
theorem IsOptimalPDensitySubgraph.le {G : SimpleGraph V} {p : ℝ} {T : Finset V}
    (hT : IsOptimalPDensitySubgraph G p T) (S : Finset V) :
    pDensity G p S ≤ pDensity G p T :=
  hT S

section InducedNeighborsAPI

variable {G : SimpleGraph V} {S T : Finset V} {u v : V}

/-- Membership characterization of `inducedNeighbors`. -/
theorem mem_inducedNeighbors :
    u ∈ inducedNeighbors G S v ↔ v ∈ S ∧ u ∈ S ∧ G.Adj v u := by
  classical
  unfold inducedNeighbors
  split_ifs with hv
  · simp only [Finset.mem_filter, hv, true_and]
  · simp only [Finset.notMem_empty, hv, false_and]

/-- `inducedNeighbors G S v` is empty when `v ∉ S`. -/
theorem inducedNeighbors_eq_empty_of_notMem (hv : v ∉ S) :
    inducedNeighbors G S v = ∅ := by
  ext u
  simp [mem_inducedNeighbors, hv]

/-- `inducedNeighbors G ∅ v = ∅`. -/
@[simp]
theorem inducedNeighbors_empty (G : SimpleGraph V) (v : V) :
    inducedNeighbors G ∅ v = ∅ :=
  inducedNeighbors_eq_empty_of_notMem (Finset.notMem_empty v)

/-- `inducedNeighbors G S v` agrees with `S.filter (G.Adj v)` when `v ∈ S`. -/
theorem inducedNeighbors_eq_filter [DecidableRel G.Adj] (hv : v ∈ S) :
    inducedNeighbors G S v = S.filter (G.Adj v) := by
  ext u
  simp [mem_inducedNeighbors, hv]

/-- `inducedNeighbors G S v` is a subset of `S`. -/
theorem inducedNeighbors_subset : inducedNeighbors G S v ⊆ S := by
  intro u hu
  exact (mem_inducedNeighbors.mp hu).2.1

/-- Symmetry of membership in `inducedNeighbors`. -/
theorem mem_inducedNeighbors_comm :
    u ∈ inducedNeighbors G S v ↔ v ∈ inducedNeighbors G S u := by
  simp only [mem_inducedNeighbors]
  exact ⟨fun ⟨hv, hu, h⟩ ↦ ⟨hu, hv, h.symm⟩, fun ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩

/-- No vertex belongs to its own induced neighborhood. -/
@[simp]
theorem notMem_inducedNeighbors_self (G : SimpleGraph V) (S : Finset V) (v : V) :
    v ∉ inducedNeighbors G S v := by
  intro hv
  exact G.loopless.irrefl v (mem_inducedNeighbors.mp hv).2.2

/-- Monotonicity of `inducedNeighbors` under subset inclusion. -/
@[gcongr]
theorem inducedNeighbors_mono (hST : S ⊆ T) :
    inducedNeighbors G S v ⊆ inducedNeighbors G T v := by
  intro u hu
  rcases mem_inducedNeighbors.mp hu with ⟨hvS, huS, hadj⟩
  exact mem_inducedNeighbors.mpr ⟨hST hvS, hST huS, hadj⟩

/-- Every vertex in `inducedNeighbors G S v` is distinct from `v`. -/
theorem ne_of_mem_inducedNeighbors (hu : u ∈ inducedNeighbors G S v) : u ≠ v := by
  intro h
  subst h
  exact notMem_inducedNeighbors_self G S u hu

/-- Erasing a neighbor `v` from `S` erases `v` from `inducedNeighbors G S u`. -/
theorem inducedNeighbors_erase_of_mem [DecidableEq V] (hu : u ∈ inducedNeighbors G S v) :
    inducedNeighbors G (S.erase v) u = (inducedNeighbors G S u).erase v := by
  ext w
  have huv : u ≠ v := ne_of_mem_inducedNeighbors hu
  simp only [mem_inducedNeighbors, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, huS⟩, ⟨hwv, hwS⟩, hadj⟩
    exact ⟨hwv, huS, hwS, hadj⟩
  · rintro ⟨hwv, huS, hwS, hadj⟩
    exact ⟨⟨huv, huS⟩, ⟨hwv, hwS⟩, hadj⟩

/-- Erasing a non-neighbor `v` from `S` does not change `inducedNeighbors G S u`. -/
theorem inducedNeighbors_erase_of_notMem [DecidableEq V] (huS : u ∈ S) (huv : u ≠ v)
    (hu : u ∉ inducedNeighbors G S v) :
    inducedNeighbors G (S.erase v) u = inducedNeighbors G S u := by
  ext w
  simp only [mem_inducedNeighbors, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, huS'⟩, ⟨_, hwS⟩, hadj⟩
    exact ⟨huS', hwS, hadj⟩
  · rintro ⟨huS', hwS, hadj⟩
    refine ⟨⟨huv, huS'⟩, ⟨?_, hwS⟩, hadj⟩
    rintro rfl
    exact hu (mem_inducedNeighbors.mpr ⟨hwS, huS, hadj.symm⟩)

/-- `inducedDegree G S v` equals the cardinality of `inducedNeighbors G S v`. -/
theorem inducedDegree_eq_card_inducedNeighbors (G : SimpleGraph V) (S : Finset V) (v : V) :
    inducedDegree G S v = (inducedNeighbors G S v).card := by
  rfl

/-- `inducedDegree G S v = 0` when `v ∉ S`. -/
theorem inducedDegree_eq_zero_of_notMem (hv : v ∉ S) :
    inducedDegree G S v = 0 := by
  simp [inducedDegree, inducedNeighbors_eq_empty_of_notMem hv]

/-- `inducedDegree G ∅ v = 0`. -/
@[simp]
theorem inducedDegree_empty (G : SimpleGraph V) (v : V) :
    inducedDegree G ∅ v = 0 :=
  inducedDegree_eq_zero_of_notMem (Finset.notMem_empty v)

/-- `inducedDegree G {u} v = 0` for any singleton. -/
@[simp]
theorem inducedDegree_singleton (G : SimpleGraph V) (u v : V) :
    inducedDegree G {u} v = 0 := by
  classical
  unfold inducedDegree
  have h : inducedNeighbors G {u} v = ∅ := by
    ext w
    simp only [mem_inducedNeighbors, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, rfl, hadj⟩
    exact G.loopless.irrefl _ hadj
  simp [h]

/-- `inducedDegree G S v` equals `(S.filter (G.Adj v)).card` for `v ∈ S`. -/
theorem inducedDegree_eq_card_filter [DecidableRel G.Adj] (hv : v ∈ S) :
    inducedDegree G S v = (S.filter (G.Adj v)).card := by
  rw [inducedDegree, inducedNeighbors_eq_filter hv]

/-- `inducedDegree G S v` agrees with `(G.induce (S : Set V)).degree ⟨v, hv⟩`. -/
theorem inducedDegree_eq_degree_induce [DecidableRel G.Adj] (hv : v ∈ S) :
    inducedDegree G S v = (G.induce (S : Set V)).degree ⟨v, hv⟩ := by
  rw [inducedDegree_eq_card_filter hv, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩)
    (fun _ hw ↦ ((G.induce (S : Set V)).mem_neighborFinset ⟨v, hv⟩ _).mpr
      (Finset.mem_filter.mp hw).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr
      ⟨w.2, ((G.induce (S : Set V)).mem_neighborFinset ⟨v, hv⟩ w).mp hw⟩, Subtype.ext rfl⟩)

/-- Monotonicity of `inducedDegree` under subset inclusion. -/
@[gcongr]
theorem inducedDegree_mono (hST : S ⊆ T) :
    inducedDegree G S v ≤ inducedDegree G T v :=
  Finset.card_le_card (inducedNeighbors_mono hST)

/-- On a finite graph, `inducedDegree G S v ≤ G.degree v`. -/
theorem inducedDegree_le_degree [Fintype V] [DecidableRel G.Adj] :
    inducedDegree G S v ≤ G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun u hu ↦ ?_
  rw [SimpleGraph.mem_neighborFinset]
  exact (mem_inducedNeighbors.mp hu).2.2

/-- Every induced neighbor of `v` in `S` has positive induced degree in `S`. -/
theorem inducedDegree_pos_of_mem_inducedNeighbors (hu : u ∈ inducedNeighbors G S v) :
    0 < inducedDegree G S u := by
  rw [inducedDegree, Finset.card_pos]
  exact ⟨v, mem_inducedNeighbors_comm.mp hu⟩

/-- Removing an adjacent vertex `v` decreases `d_u(S)` by `1`. -/
theorem inducedDegree_erase_of_mem [DecidableEq V] (hu : u ∈ inducedNeighbors G S v) :
    inducedDegree G (S.erase v) u = inducedDegree G S u - 1 := by
  rw [inducedDegree, inducedNeighbors_erase_of_mem hu,
    Finset.card_erase_of_mem (mem_inducedNeighbors_comm.mp hu), inducedDegree]

/-- Real-cast version of `inducedDegree_erase_of_mem`. -/
theorem inducedDegree_erase_cast_of_mem [DecidableEq V] (hu : u ∈ inducedNeighbors G S v) :
    (inducedDegree G (S.erase v) u : ℝ) = (inducedDegree G S u : ℝ) - 1 := by
  have hpos : 1 ≤ inducedDegree G S u := inducedDegree_pos_of_mem_inducedNeighbors hu
  rw [inducedDegree_erase_of_mem hu, Nat.cast_sub hpos, Nat.cast_one]

/-- Removing a non-adjacent vertex `v` leaves `d_u(S)` unchanged. -/
theorem inducedDegree_erase_of_notMem [DecidableEq V] (huS : u ∈ S) (huv : u ≠ v)
    (hu : u ∉ inducedNeighbors G S v) :
    inducedDegree G (S.erase v) u = inducedDegree G S u := by
  rw [inducedDegree, inducedNeighbors_erase_of_notMem huS huv hu, inducedDegree]

/-- Handshaking sum on an induced subgraph: `∑ v ∈ S, d_v(S) = 2 * |E(G[S])|` (`main.tex:297`). -/
theorem sum_inducedDegree_eq_two_mul_card_edgeFinset [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, inducedDegree G S v = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  classical
  rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact inducedDegree_eq_degree_induce v.2

end InducedNeighborsAPI

section DensityAPI

variable {G : SimpleGraph V} {p : ℝ} {S T : Finset V}

/-- `pPowerDensity G p S` equals `(∑ v ∈ S, d_v(S)^p) / |S|`. -/
theorem pPowerDensity_eq_sum_div (G : SimpleGraph V) (p : ℝ) (S : Finset V) :
    pPowerDensity G p S = (∑ v ∈ S, (inducedDegree G S v : ℝ) ^ p) / (S.card : ℝ) := by
  rw [pPowerDensity, Finset.sum_div]

/-- `pPowerDensity G p ∅ = 0`. -/
@[simp]
theorem pPowerDensity_empty (G : SimpleGraph V) (p : ℝ) :
    pPowerDensity G p ∅ = 0 := by
  simp [pPowerDensity]

/-- `pPowerDensity G p {v} = 0` for `p > 0`. -/
theorem pPowerDensity_singleton (G : SimpleGraph V) {p : ℝ} (hp : 0 < p) (v : V) :
    pPowerDensity G p {v} = 0 := by
  simp [pPowerDensity, Real.zero_rpow (ne_of_gt hp)]

/-- `pPowerDensity G p S` is nonnegative. -/
theorem pPowerDensity_nonneg (G : SimpleGraph V) (p : ℝ) (S : Finset V) :
    0 ≤ pPowerDensity G p S := by
  rw [pPowerDensity_eq_sum_div]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Nat.cast_nonneg _)

/-- For nonempty `S`, `f_p(S) * |S| = ∑ v ∈ S, d_v(S)^p`. -/
theorem pPowerDensity_mul_card (hS : S.Nonempty) :
    pPowerDensity G p S * (S.card : ℝ) = ∑ v ∈ S, (inducedDegree G S v : ℝ) ^ p := by
  rw [pPowerDensity_eq_sum_div,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))]

/-- For `p = 1`, `pPowerDensity G 1 S = 2 * |E(G[S])| / |S|` (`main.tex:297`). -/
theorem pPowerDensity_one_eq_two_mul_card_edgeFinset_div [DecidableRel G.Adj] (S : Finset V) :
    pPowerDensity G 1 S = (2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ)) / (S.card : ℝ) := by
  rw [pPowerDensity_eq_sum_div]
  congr 1
  have h := congrArg (Nat.cast (R := ℝ)) (sum_inducedDegree_eq_two_mul_card_edgeFinset (G := G) S)
  push_cast at h
  simpa only [Real.rpow_one] using h

/-- `pDensity G p S` is nonnegative. -/
theorem pDensity_nonneg (G : SimpleGraph V) (p : ℝ) (S : Finset V) :
    0 ≤ pDensity G p S :=
  Real.rpow_nonneg (pPowerDensity_nonneg G p S) _

/-- `pDensity G p ∅ = 0` for `p ≠ 0`. -/
theorem pDensity_empty (G : SimpleGraph V) {p : ℝ} (hp : p ≠ 0) :
    pDensity G p ∅ = 0 := by
  rw [pDensity, pPowerDensity_empty, Real.zero_rpow (one_div_ne_zero hp)]

/-- Raising `M_p(S)` to the `p`-th power recovers `f_p(S)` for `p ≠ 0` (`main.tex:316`). -/
theorem pDensity_rpow_eq (G : SimpleGraph V) {p : ℝ} (hp : p ≠ 0) (S : Finset V) :
    (pDensity G p S) ^ p = pPowerDensity G p S := by
  rw [pDensity, one_div, Real.rpow_inv_rpow (pPowerDensity_nonneg G p S) hp]

/-- For `p > 0`, `M_p(S) ≤ M_p(T)` iff `f_p(S) ≤ f_p(T)`. -/
theorem pDensity_le_iff_pPowerDensity_le {p : ℝ} (hp : 0 < p) :
    pDensity G p S ≤ pDensity G p T ↔ pPowerDensity G p S ≤ pPowerDensity G p T := by
  constructor
  · intro h
    have hpow := Real.rpow_le_rpow (pDensity_nonneg G p S) h (le_of_lt hp)
    rwa [pDensity_rpow_eq G (ne_of_gt hp), pDensity_rpow_eq G (ne_of_gt hp)] at hpow
  · intro h
    exact Real.rpow_le_rpow (pPowerDensity_nonneg G p S) h (by positivity)

/-- For `p > 0`, maximizing `M_p(S)` is equivalent to maximizing `f_p(S)` (`main.tex:316`). -/
theorem isOptimalPDensitySubgraph_iff_isOptimalPPowerSubgraph {p : ℝ} (hp : 0 < p) :
    IsOptimalPDensitySubgraph G p T ↔ IsOptimalPPowerSubgraph G p T := by
  constructor
  · intro h S
    exact (pDensity_le_iff_pPowerDensity_le hp).mp (h S)
  · intro h S
    exact (pDensity_le_iff_pPowerDensity_le hp).mpr (h S)

/-- Multiplying `f_p(S)` by `c ≥ 0` lifts to `c^(1/p) * M_p(S) ≥ M_p(T)` for `p > 0`. -/
theorem pDensity_approx_of_pPowerDensity_approx {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (h : pPowerDensity G p T ≤ c * pPowerDensity G p S) :
    pDensity G p T ≤ c ^ (1 / p) * pDensity G p S := by
  calc
    pDensity G p T = (pPowerDensity G p T) ^ (1 / p) := rfl
    _ ≤ (c * pPowerDensity G p S) ^ (1 / p) :=
      Real.rpow_le_rpow (pPowerDensity_nonneg G p T) h (by positivity)
    _ = c ^ (1 / p) * pDensity G p S :=
      Real.mul_rpow hc (pPowerDensity_nonneg G p S)

/-- Every finite graph has an optimal `p`-th-power densest subgraph. -/
theorem exists_isOptimalPPowerSubgraph [Finite V] (G : SimpleGraph V) (p : ℝ) :
    ∃ T : Finset V, IsOptimalPPowerSubgraph G p T := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, -, hT⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Finset V)) (pPowerDensity G p)
      ⟨∅, Finset.mem_univ _⟩
  exact ⟨T, fun S ↦ hT S (Finset.mem_univ S)⟩

/-- Every finite graph has an optimal `p`-mean densest subgraph. -/
theorem exists_isOptimalPDensitySubgraph [Finite V] (G : SimpleGraph V) {p : ℝ} (hp : 0 < p) :
    ∃ T : Finset V, IsOptimalPDensitySubgraph G p T := by
  obtain ⟨T, hT⟩ := exists_isOptimalPPowerSubgraph G p
  exact ⟨T, (isOptimalPDensitySubgraph_iff_isOptimalPPowerSubgraph hp).mpr hT⟩

end DensityAPI

section LossValueAPI

variable {G : SimpleGraph V} {p : ℝ} {S : Finset V} {v : V}

/-- Expansion of `lossValue` into the self-degree term and induced-neighbor marginal drops
(`main.tex:342`). -/
theorem lossValue_eq_add_sum (G : SimpleGraph V) (p : ℝ) (S : Finset V) (v : V) :
    lossValue G p S v =
      (inducedDegree G S v : ℝ) ^ p +
        ∑ u ∈ inducedNeighbors G S v,
          ((inducedDegree G S u : ℝ) ^ p - ((inducedDegree G S u : ℝ) - 1) ^ p) := by
  rfl

/-- For `p > 0`, `lossValue G p S v` is nonnegative. -/
theorem lossValue_nonneg {p : ℝ} (hp : 0 < p) (G : SimpleGraph V) (S : Finset V) (v : V) :
    0 ≤ lossValue G p S v := by
  unfold lossValue
  apply add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine Finset.sum_nonneg fun u hu ↦ ?_
  have h1 : (1 : ℝ) ≤ (inducedDegree G S u : ℝ) := by
    exact_mod_cast inducedDegree_pos_of_mem_inducedNeighbors hu
  have hsub : (0 : ℝ) ≤ (inducedDegree G S u : ℝ) - 1 := by linarith
  have hle : ((inducedDegree G S u : ℝ) - 1) ^ p ≤ (inducedDegree G S u : ℝ) ^ p :=
    Real.rpow_le_rpow hsub (by linarith) (le_of_lt hp)
  linarith

/-- For `p = 1`, `Δ_v(S) = 2 * d_v(S)`. -/
theorem lossValue_one (G : SimpleGraph V) (S : Finset V) (v : V) :
    lossValue G 1 S v = 2 * (inducedDegree G S v : ℝ) := by
  unfold lossValue
  simp only [Real.rpow_one, sub_sub_cancel, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [inducedDegree]
  ring

/-- Exact removal identity: removing `v ∈ S` reduces `∑ w ∈ S, d_w(S)^p` by exactly `Δ_v(S)`. -/
theorem sum_rpow_sub_erase_eq_lossValue [DecidableEq V] (hv : v ∈ S) :
    (∑ w ∈ S, (inducedDegree G S w : ℝ) ^ p) -
        (∑ w ∈ S.erase v, (inducedDegree G (S.erase v) w : ℝ) ^ p) =
      lossValue G p S v := by
  classical
  have hsplit : ∑ w ∈ S, (inducedDegree G S w : ℝ) ^ p =
      (inducedDegree G S v : ℝ) ^ p + ∑ w ∈ S.erase v, (inducedDegree G S w : ℝ) ^ p :=
    (Finset.add_sum_erase S (fun w ↦ (inducedDegree G S w : ℝ) ^ p) hv).symm
  rw [hsplit, add_sub_assoc, ← Finset.sum_sub_distrib, lossValue]
  congr 1
  have hsub : inducedNeighbors G S v ⊆ S.erase v := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨ne_of_mem_inducedNeighbors hu, inducedNeighbors_subset hu⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [inducedDegree_erase_cast_of_mem hu]
  · intro u huS huN
    rcases Finset.mem_erase.mp huS with ⟨huv, huS'⟩
    rw [inducedDegree_erase_of_notMem huS' huv huN, sub_self]

/-- Exact density update upon removing a single vertex `v ∈ S` when `1 < S.card`
(`main.tex:330, 355, 409`). -/
theorem pPowerDensity_erase [DecidableEq V] (hv : v ∈ S) (hcard : 1 < S.card) :
    pPowerDensity G p (S.erase v) =
      (pPowerDensity G p S * (S.card : ℝ) - lossValue G p S v) / ((S.card : ℝ) - 1) := by
  have hS : S.Nonempty := ⟨v, hv⟩
  have hcard_erase : ((S.erase v).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hv, Nat.cast_sub (by omega), Nat.cast_one]
  rw [pPowerDensity_eq_sum_div, hcard_erase, pPowerDensity_mul_card hS]
  congr 1
  linarith [sum_rpow_sub_erase_eq_lossValue (G := G) (p := p) hv]

end LossValueAPI

end Papers.arxiv_2310_11377
