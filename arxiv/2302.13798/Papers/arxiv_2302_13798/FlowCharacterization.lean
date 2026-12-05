module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mendes Oulamara, Alex Auvolat, "An
   algorithm for geo-distributed and redundant storage in Garage", arXiv:2302.13798,
   https://arxiv.org/abs/2302.13798. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13798.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Flow Characterization of Realizable Assignments (`arXiv:2302.13798`, Sections 2.1–2.2)

This module proves **Proposition 1** (`main.tex`, lines 166–173) characterizing realizable
partition assignments in terms of maximum flows of value `ρ_N · P` in `G(s)`, together with
monotonicity and upper bounds for the partition-size dichotomy (Section 2.1) and the embedding
of restricted flows from `G_{|α'}` into `G(s)` (Section 2.2).

## Main results

* `Cluster.flow_value_le`, `Cluster.isMaxFlow_of_value_eq`,
  `Cluster.source_arcs_saturated_of_value_eq`: maximum possible flow value in `G(s)` is `ρ_N · P`,
  and achieving it forces saturation of all outgoing source arcs.
* `Cluster.proposition_one`: **Proposition 1** (`main.tex`, lines 166–173) — `α` is realizable
  with partition size `s > 0` iff there exists a maximal flow `f` in `G(s)` of value `ρ_N · P`
  matching `α`.
* `Cluster.isRealizable_of_le`, `Cluster.not_isRealizable_upper_bound`: antitonicity of
  realizability in `s` and the dichotomy upper bound `s⁺ = 1 + (∑ n, c_n) / ρ_N`.
* `Cluster.embedRestrictedFlow`: embedding of any flow on `G_{|α'}` into `G(s)` preserving flow
  value (Section 2.2, line 220).
-/

public section

namespace Papers.arxiv_2302_13798

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section FlowProperties

variable {Node Zone Part : Type*} [Fintype Node] [Fintype Zone] [Fintype Part]
variable [DecidableEq Zone] [DecidableEq Part]

/-- The source cut `{.source}` in `G(s)` has capacity `ρ_N · P`. -/
theorem Cluster.cutCapacity_singleton_source [DecidableEq Node] (C : Cluster Node Zone Part)
    (s : ℕ) :
    (C.flowNetwork s).cutCapacity {.source} = C.rhoN * Fintype.card Part := by
  have hcap0 : (C.flowNetwork s).cap .source .source = 0 :=
    C.flowNetwork_cap_eq_zero_of_layer_ne s (by simp)
  have hsum : (C.flowNetwork s).cutCapacity {.source} =
      ∑ v : Vertex Node Zone Part, (C.flowNetwork s).cap .source v := by
    simp only [Network.cutCapacity, Finset.sum_singleton]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.source : Vertex Node Zone Part)), hcap0,
      zero_add, Finset.sdiff_singleton_eq_erase]
  rw [hsum, sum_vertex]
  have hzero :
      (C.flowNetwork s).cap .source .source = 0 ∧
      (C.flowNetwork s).cap .source .sink = 0 ∧
      (∀ p z, (C.flowNetwork s).cap .source (.partZone p z) = 0) ∧
      (∀ n, (C.flowNetwork s).cap .source (.node n) = 0) :=
    ⟨C.flowNetwork_cap_eq_zero_of_layer_ne s (by simp),
     C.flowNetwork_cap_eq_zero_of_layer_ne s (by simp),
     fun _ _ ↦ C.flowNetwork_cap_eq_zero_of_layer_ne s (by simp),
     fun _ ↦ C.flowNetwork_cap_eq_zero_of_layer_ne s (by simp)⟩
  simp only [hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2,
    Cluster.flowNetwork_cap_source_partPos, Cluster.flowNetwork_cap_source_partNeg,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_zero, add_zero,
    zero_add]
  have hmul : Fintype.card Part * C.rhoZ + Fintype.card Part * (C.rhoN - C.rhoZ) =
      Fintype.card Part * C.rhoN := by
    rw [← Nat.mul_add, Nat.add_sub_of_le C.rhoZ_le_rhoN]
  rw [hmul, Nat.mul_comm]

/-- Every feasible flow in `G(s)` has value at most `ρ_N · P`. -/
theorem Cluster.flow_value_le (C : Cluster Node Zone Part) {s : ℕ}
    (f : (C.flowNetwork s).Flow) :
    f.value ≤ (C.rhoN * Fintype.card Part : ℤ) := by
  classical
  have h := f.value_le_source_outCap
  rw [Cluster.flowNetwork_s, C.cutCapacity_singleton_source s] at h
  exact_mod_cast h

/-- Any feasible flow in `G(s)` achieving value `ρ_N · P` is automatically a maximum flow. -/
theorem Cluster.isMaxFlow_of_value_eq (C : Cluster Node Zone Part) {s : ℕ}
    {f : (C.flowNetwork s).Flow} (hval : f.value = (C.rhoN * Fintype.card Part : ℤ)) :
    f.IsMaxFlow :=
  fun g ↦ hval ▸ C.flow_value_le g

/-- The value of any flow `f` in `G(s)` equals the total flow leaving `.source` into the
`partPos` and `partNeg` vertices. -/
theorem Cluster.flow_value_eq_sum_source (C : Cluster Node Zone Part) {s : ℕ}
    (f : (C.flowNetwork s).Flow) :
    f.value =
      ((∑ p : Part, f .source (.partPos p)) + (∑ p : Part, f .source (.partNeg p)) : ℕ) := by
  have hin : ∀ u : Vertex Node Zone Part, f u .source = 0 := fun u ↦
    Nat.eq_zero_of_le_zero
      ((f.le_cap u .source).trans_eq (C.flowNetwork_cap_eq_zero_into_source s u))
  have hout0 : f .source .source = 0 ∧ f .source .sink = 0 ∧
      (∀ p z, f .source (.partZone p z) = 0) ∧ (∀ n, f .source (.node n) = 0) :=
    ⟨hin .source, C.flow_eq_zero_of_layer_ne f (by simp),
     fun _ _ ↦ C.flow_eq_zero_of_layer_ne f (by simp),
     fun _ ↦ C.flow_eq_zero_of_layer_ne f (by simp)⟩
  simp only [Network.Flow.value, Network.Flow.netOut, Cluster.flowNetwork_s, hin,
    Nat.cast_zero, Finset.sum_const_zero, sub_zero]
  rw [sum_vertex]
  simp only [hout0.1, hout0.2.1, hout0.2.2.1, hout0.2.2.2, Nat.cast_zero,
    Finset.sum_const_zero, add_zero, zero_add, Nat.cast_add, Nat.cast_sum]

/-- If a flow `f` in `G(s)` has value `ρ_N · P`, then every outgoing source arc `(s, p+)` and
`(s, p-)` is saturated. -/
theorem Cluster.source_arcs_saturated_of_value_eq (C : Cluster Node Zone Part) {s : ℕ}
    {f : (C.flowNetwork s).Flow} (hval : f.value = (C.rhoN * Fintype.card Part : ℤ)) :
    (∀ p : Part, f .source (.partPos p) = C.rhoZ) ∧
      (∀ p : Part, f .source (.partNeg p) = C.rhoN - C.rhoZ) := by
  have hsum_int := C.flow_value_eq_sum_source f
  rw [hval] at hsum_int
  have hsum : (∑ p : Part, f .source (.partPos p)) + (∑ p : Part, f .source (.partNeg p)) =
      C.rhoN * Fintype.card Part := by
    exact_mod_cast hsum_int.symm
  have hpos_le : ∀ p : Part, f .source (.partPos p) ≤ C.rhoZ := fun p ↦ by
    simpa only [Cluster.flowNetwork_cap_source_partPos] using f.le_cap .source (.partPos p)
  have hneg_le : ∀ p : Part, f .source (.partNeg p) ≤ C.rhoN - C.rhoZ := fun p ↦ by
    simpa only [Cluster.flowNetwork_cap_source_partNeg] using f.le_cap .source (.partNeg p)
  have hpos_sum_le : ∑ p : Part, f .source (.partPos p) ≤ ∑ _p : Part, C.rhoZ :=
    Finset.sum_le_sum fun p _ ↦ hpos_le p
  have hneg_sum_le : ∑ p : Part, f .source (.partNeg p) ≤ ∑ _p : Part, (C.rhoN - C.rhoZ) :=
    Finset.sum_le_sum fun p _ ↦ hneg_le p
  have htot : (∑ _p : Part, C.rhoZ) + (∑ _p : Part, (C.rhoN - C.rhoZ)) =
      C.rhoN * Fintype.card Part := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    rw [← Nat.mul_add, Nat.add_sub_of_le C.rhoZ_le_rhoN, Nat.mul_comm]
  have hpos_eq : ∑ p : Part, f .source (.partPos p) = ∑ _p : Part, C.rhoZ := by omega
  have hneg_eq : ∑ p : Part, f .source (.partNeg p) = ∑ _p : Part, (C.rhoN - C.rhoZ) := by omega
  constructor
  · intro p
    exact (Finset.sum_eq_sum_iff_of_le fun q _ ↦ hpos_le q).mp hpos_eq p (Finset.mem_univ p)
  · intro p
    exact (Finset.sum_eq_sum_iff_of_le fun q _ ↦ hneg_le q).mp hneg_eq p (Finset.mem_univ p)

private theorem conserve_layer1 (C : Cluster Node Zone Part) {s : ℕ}
    (f : (C.flowNetwork s).Flow) {v : Vertex Node Zone Part} (hv : vertexLayer v = 1) :
    f .source v = ∑ q : Part, ∑ z : Zone, f v (.partZone q z) := by
  have hcons := f.conserve v
    (by rw [Cluster.flowNetwork_s]; intro h; subst h; simp at hv)
    (by rw [Cluster.flowNetwork_t]; intro h; subst h; simp at hv)
  have hin : ∀ u, vertexLayer u ≠ 0 → f u v = 0 := fun u hu ↦
    C.flow_eq_zero_of_layer_ne f (by omega)
  have hout : ∀ w, vertexLayer w ≠ 2 → f v w = 0 := fun w hw ↦
    C.flow_eq_zero_of_layer_ne f (by omega)
  rw [sum_vertex, sum_vertex] at hcons
  simpa [hin, hout] using hcons

/-- Flow conservation at `partPos p`: total flow to `x_{p,z}` equals `f(s, p+)`. -/
theorem Cluster.sum_partPos_out (C : Cluster Node Zone Part) {s : ℕ}
    (f : (C.flowNetwork s).Flow) (p : Part) :
    ∑ z : Zone, f (.partPos p) (.partZone p z) = f .source (.partPos p) := by
  have hcons := conserve_layer1 C f (vertexLayer_partPos p)
  have hne : ∀ q : Part, q ≠ p → ∀ z : Zone, f (.partPos p) (.partZone q z) = 0 := by
    intro q hqp z
    have hle := f.le_cap (.partPos p) (.partZone q z)
    simp only [Cluster.flowNetwork_cap_partPos_partZone, Ne.symm hqp, ↓reduceIte] at hle
    exact Nat.eq_zero_of_le_zero hle
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ Finset.sum_eq_zero fun z _ ↦ hne q hqp z)
    (fun h ↦ absurd (Finset.mem_univ p) h)] at hcons
  exact hcons.symm

/-- Flow conservation at `partNeg p`: total flow to `x_{p,z}` equals `f(s, p-)`. -/
theorem Cluster.sum_partNeg_out (C : Cluster Node Zone Part) {s : ℕ}
    (f : (C.flowNetwork s).Flow) (p : Part) :
    ∑ z : Zone, f (.partNeg p) (.partZone p z) = f .source (.partNeg p) := by
  have hcons := conserve_layer1 C f (vertexLayer_partNeg p)
  have hne : ∀ q : Part, q ≠ p → ∀ z : Zone, f (.partNeg p) (.partZone q z) = 0 := by
    intro q hqp z
    have hle := f.le_cap (.partNeg p) (.partZone q z)
    simp only [Cluster.flowNetwork_cap_partNeg_partZone, Ne.symm hqp, ↓reduceIte] at hle
    exact Nat.eq_zero_of_le_zero hle
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ Finset.sum_eq_zero fun z _ ↦ hne q hqp z)
    (fun h ↦ absurd (Finset.mem_univ p) h)] at hcons
  exact hcons.symm

/-- Flow conservation at `partZone p z`: total flow into nodes in zone `z` equals the sum of
flows from `partPos p` and `partNeg p`. -/
theorem Cluster.sum_partZone_out (C : Cluster Node Zone Part) {s : ℕ}
    (f : (C.flowNetwork s).Flow) (p : Part) (z : Zone) :
    ∑ n ∈ Finset.univ.filter (fun n : Node ↦ C.zone n = z), f (.partZone p z) (.node n) =
      f (.partPos p) (.partZone p z) + f (.partNeg p) (.partZone p z) := by
  have hcons := f.conserve (.partZone p z)
    (by rw [Cluster.flowNetwork_s]; simp) (by rw [Cluster.flowNetwork_t]; simp)
  have hin : ∀ u, vertexLayer u ≠ 1 → f u (.partZone p z) = 0 := fun u hu ↦
    C.flow_eq_zero_of_layer_ne f (by simp only [vertexLayer_partZone]; omega)
  have hout : ∀ w, vertexLayer w ≠ 3 → f (.partZone p z) w = 0 := fun w hw ↦
    C.flow_eq_zero_of_layer_ne f (by simp only [vertexLayer_partZone]; omega)
  rw [sum_vertex, sum_vertex] at hcons
  simp only [hin .source (by simp), hin .sink (by simp),
    fun q z' ↦ hin (.partZone q z') (by simp), fun n ↦ hin (.node n) (by simp),
    hout .source (by simp), hout .sink (by simp),
    fun q ↦ hout (.partPos q) (by simp), fun q ↦ hout (.partNeg q) (by simp),
    fun q z' ↦ hout (.partZone q z') (by simp),
    Finset.sum_const_zero, add_zero, zero_add] at hcons
  have hpos_ne : ∀ q : Part, q ≠ p → f (.partPos q) (.partZone p z) = 0 := by
    intro q hqp
    have hle := f.le_cap (.partPos q) (.partZone p z)
    simp only [Cluster.flowNetwork_cap_partPos_partZone, hqp, ↓reduceIte] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hneg_ne : ∀ q : Part, q ≠ p → f (.partNeg q) (.partZone p z) = 0 := by
    intro q hqp
    have hle := f.le_cap (.partNeg q) (.partZone p z)
    simp only [Cluster.flowNetwork_cap_partNeg_partZone, hqp, ↓reduceIte] at hle
    exact Nat.eq_zero_of_le_zero hle
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ hpos_ne q hqp) (fun h ↦ absurd (Finset.mem_univ p) h),
    Finset.sum_eq_single p (fun q _ hqp ↦ hneg_ne q hqp) (fun h ↦ absurd (Finset.mem_univ p) h)]
    at hcons
  rw [hcons]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn ↦ ?_
  have hz : C.zone n ≠ z := by simpa [Finset.mem_filter] using hn
  exact C.flow_partZone_node_eq_zero_of_ne_zone f p hz

/-- Flow conservation at `node n`: the number of partitions assigned to `n` equals `f(n, t)`. -/
theorem Cluster.nodeLoad_assignmentOfFlow_eq [DecidableEq Node] (C : Cluster Node Zone Part)
    {s : ℕ} (f : (C.flowNetwork s).Flow) (n : Node) :
    nodeLoad (C.assignmentOfFlow f) n = f (.node n) .sink := by
  have hcons := f.conserve (.node n)
    (by rw [Cluster.flowNetwork_s]; simp) (by rw [Cluster.flowNetwork_t]; simp)
  have hin : ∀ u, vertexLayer u ≠ 2 → f u (.node n) = 0 := fun u hu ↦
    C.flow_eq_zero_of_layer_ne f (by simp only [vertexLayer_node]; omega)
  have hout : ∀ w, vertexLayer w ≠ 4 → f (.node n) w = 0 := fun w hw ↦
    C.flow_eq_zero_of_layer_ne f (by simp only [vertexLayer_node]; omega)
  rw [sum_vertex, sum_vertex] at hcons
  simp only [hin .source (by simp), hin .sink (by simp),
    fun q ↦ hin (.partPos q) (by simp), fun q ↦ hin (.partNeg q) (by simp),
    fun m ↦ hin (.node m) (by simp),
    hout .source (by simp), fun q ↦ hout (.partPos q) (by simp),
    fun q ↦ hout (.partNeg q) (by simp), fun q z ↦ hout (.partZone q z) (by simp),
    fun m ↦ hout (.node m) (by simp),
    Finset.sum_const_zero, add_zero, zero_add] at hcons
  have hinner : ∀ p : Part, ∑ z : Zone, f (.partZone p z) (.node n) =
      f (.partZone p (C.zone n)) (.node n) := fun p ↦
    Finset.sum_eq_single (C.zone n)
      (fun z _ hz ↦ C.flow_partZone_node_eq_zero_of_ne_zone f p (Ne.symm hz))
      (fun h ↦ absurd (Finset.mem_univ _) h)
  simp only [hinner] at hcons
  rw [nodeLoad_eq_sum, ← hcons]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hle := C.flow_partZone_node_le_one f p (C.zone n) n
  simp only [Cluster.mem_assignmentOfFlow_iff]
  split_ifs with h1 <;> omega

/-! ### Proposition 1 (`main.tex`, lines 166–173) -/

/-- The assignment reconstructed from any flow `f` in `G(s)` of value `ρ_N · P` is realizable
with partition size `s > 0`. -/
theorem Cluster.isRealizable_assignmentOfFlow [DecidableEq Node] (C : Cluster Node Zone Part)
    {s : ℕ} (hs : 0 < s) {f : (C.flowNetwork s).Flow}
    (hval : f.value = (C.rhoN * Fintype.card Part : ℤ)) :
    C.IsRealizable s (C.assignmentOfFlow f) := by
  obtain ⟨hpos_sat, hneg_sat⟩ := C.source_arcs_saturated_of_value_eq hval
  rw [C.isRealizable_iff_div hs]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun n ↦ ?_⟩
  · rw [C.card_assignmentOfFlow_eq_sum f p]
    have hfib : (∑ n : Node, f (.partZone p (C.zone n)) (.node n)) =
        ∑ z : Zone, ∑ n ∈ Finset.univ.filter (fun n : Node ↦ C.zone n = z),
          f (.partZone p z) (.node n) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := C.zone) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
      rw [(Finset.mem_filter.mp hn).2]
    rw [hfib]
    simp_rw [C.sum_partZone_out f p]
    rw [Finset.sum_add_distrib, C.sum_partPos_out f p, C.sum_partNeg_out f p,
      hpos_sat p, hneg_sat p, Nat.add_sub_of_le C.rhoZ_le_rhoN]
  · let S : Finset Zone := Finset.univ.filter fun z : Zone ↦ f (.partPos p) (.partZone p z) = 1
    have hS_card : S.card = C.rhoZ := by
      have hsum := C.sum_partPos_out f p
      rw [hpos_sat p] at hsum
      rw [← hsum]
      simp only [S, Finset.card_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hle : f (.partPos p) (.partZone p z) ≤ 1 := by
        simpa [Cluster.flowNetwork_cap_partPos_partZone] using f.le_cap (.partPos p) (.partZone p z)
      split_ifs with h1 <;> omega
    have hS_sub : S ⊆ (C.assignmentOfFlow f p).image C.zone := by
      intro z hz
      have h1 : f (.partPos p) (.partZone p z) = 1 := (Finset.mem_filter.mp hz).2
      have hsum_pos :
          0 < ∑ n ∈ Finset.univ.filter (fun n : Node ↦ C.zone n = z),
            f (.partZone p z) (.node n) := by
        rw [C.sum_partZone_out f p z, h1]
        omega
      obtain ⟨n, hn_mem, hn_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
      have hzn : C.zone n = z := (Finset.mem_filter.mp hn_mem).2
      have hfn : f (.partZone p (C.zone n)) (.node n) = 1 := by
        have hle := C.flow_partZone_node_le_one f p z n
        rw [hzn]
        omega
      exact Finset.mem_image.mpr ⟨n, (C.mem_assignmentOfFlow_iff f p n).mpr hfn, hzn⟩
    exact hS_card ▸ Finset.card_le_card hS_sub
  · rw [C.nodeLoad_assignmentOfFlow_eq f n]
    simpa [Cluster.flowNetwork_cap_node_sink] using f.le_cap (.node n) .sink

/-- From any realizable assignment `α` at partition size `s > 0`, construct a maximum flow `f` in
`G(s)` of value `ρ_N · P` matching `α`. -/
theorem Cluster.exists_flow_of_isRealizable [DecidableEq Node] (C : Cluster Node Zone Part)
    {s : ℕ} (hs : 0 < s) {α : Part → Finset Node} (hα : C.IsRealizable s α) :
    ∃ f : (C.flowNetwork s).Flow,
      f.IsMaxFlow ∧
      f.value = (C.rhoN * Fintype.card Part : ℤ) ∧
      C.MatchesAssignment f α := by
  obtain ⟨hrep, hscat, hcap⟩ := (C.isRealizable_iff_div hs α).mp hα
  have hS_ex : ∀ p : Part, ∃ S : Finset Zone, S ⊆ (α p).image C.zone ∧ S.card = C.rhoZ :=
    fun p ↦ Finset.exists_subset_card_eq (hscat p)
  choose S hS_sub hS_card using hS_ex
  let zoneCount : Part → Zone → ℕ :=
    fun p z ↦ ((α p).filter fun n : Node ↦ C.zone n = z).card
  have hzoneCount_pos : ∀ p z, z ∈ S p → 1 ≤ zoneCount p z := by
    intro p z hz
    obtain ⟨n, hnα, hzn⟩ := Finset.mem_image.mp (hS_sub p hz)
    exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨hnα, hzn⟩⟩
  have hsum_zoneCount : ∀ p : Part, ∑ z : Zone, zoneCount p z = C.rhoN := by
    intro p
    calc ∑ z : Zone, zoneCount p z
        = ∑ z : Zone, ∑ n ∈ (α p).filter (fun n : Node ↦ C.zone n = z), (1 : ℕ) := by
            simp [zoneCount]
      _ = ∑ n ∈ α p, (1 : ℕ) :=
            Finset.sum_fiberwise_of_maps_to (g := C.zone) (fun _ _ ↦ Finset.mem_univ _) _
      _ = (α p).card := by simp
      _ = C.rhoN := hrep p
  let posFlow : Part → Zone → ℕ := fun p z ↦ if z ∈ S p then 1 else 0
  let negFlow : Part → Zone → ℕ := fun p z ↦ zoneCount p z - posFlow p z
  have hsum_posFlow : ∀ p : Part, ∑ z : Zone, posFlow p z = C.rhoZ := by
    intro p
    simp only [posFlow, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hS_card p
  have hpos_le_zc : ∀ p z, posFlow p z ≤ zoneCount p z := by
    intro p z
    by_cases hz : z ∈ S p
    · simpa [posFlow, hz] using hzoneCount_pos p z hz
    · simp [posFlow, hz]
  have hsum_negFlow : ∀ p : Part, ∑ z : Zone, negFlow p z = C.rhoN - C.rhoZ := by
    intro p
    have hadd : (∑ z : Zone, negFlow p z) + (∑ z : Zone, posFlow p z) =
        ∑ z : Zone, zoneCount p z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ Nat.sub_add_cancel (hpos_le_zc p z)
    rw [hsum_posFlow p, hsum_zoneCount p] at hadd
    omega
  let f : (C.flowNetwork s).Flow :=
    C.mkFlow s (fun _ ↦ C.rhoZ) (fun _ ↦ C.rhoN - C.rhoZ) posFlow negFlow
      (fun p n ↦ if n ∈ α p then 1 else 0) (nodeLoad α)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun p z ↦ by dsimp only [posFlow]; split_ifs <;> omega)
      (fun p z ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ z)).trans_eq
          (hsum_negFlow p))
      (fun p n ↦ by split_ifs <;> omega)
      hcap
      (fun p ↦ (hsum_posFlow p).symm)
      (fun p ↦ (hsum_negFlow p).symm)
      (fun p z ↦ by
        have hadd : posFlow p z + negFlow p z = zoneCount p z := by
          dsimp only [negFlow]
          rw [Nat.add_comm]
          exact Nat.sub_add_cancel (hpos_le_zc p z)
        rw [hadd]
        have hfilt_eq : (α p).filter (fun n : Node ↦ C.zone n = z) =
            Finset.univ.filter (fun n : Node ↦ C.zone n = z ∧ n ∈ α p) := by
          ext n
          simp [and_comm]
        rw [show zoneCount p z = ((α p).filter fun n : Node ↦ C.zone n = z).card from rfl,
          hfilt_eq, Finset.card_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hzn : C.zone n = z <;> by_cases hn : n ∈ α p <;> simp [hzn, hn])
      (fun n ↦ (nodeLoad_eq_sum α n).symm)
  have hval : f.value = (C.rhoN * Fintype.card Part : ℤ) := by
    rw [C.flow_value_eq_sum_source f]
    simp only [f, Cluster.mkFlow_source_partPos, Cluster.mkFlow_source_partNeg,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    rw [← Nat.mul_add, Nat.add_sub_of_le C.rhoZ_le_rhoN, Nat.mul_comm, Nat.cast_mul]
  refine ⟨f, C.isMaxFlow_of_value_eq hval, hval, (C.matchesAssignment_iff f α).mpr fun p z n ↦ ?_⟩
  simp only [f, Cluster.mkFlow_partZone_node]
  by_cases hzn : z = C.zone n <;> by_cases hn : n ∈ α p <;> simp [hzn, hn, eq_comm]

/-- **Proposition 1** (`main.tex`, lines 166–173): An assignment `α` is realizable with partition
size `s > 0` and replication/scattering factors `(ρ_N, ρ_Z)` if and only if there exists a maximal
flow `f` in `G(s)` with total flow `ρ_N · P` whose used `(x_{p,z}, n)` arcs are exactly those for
which `p` is associated to `n` in `α`. -/
theorem Cluster.proposition_one [DecidableEq Node] (C : Cluster Node Zone Part) {s : ℕ}
    (hs : 0 < s) (α : Part → Finset Node) :
    C.IsRealizable s α ↔
      ∃ f : (C.flowNetwork s).Flow,
        f.IsMaxFlow ∧
        f.value = (C.rhoN * Fintype.card Part : ℤ) ∧
        C.MatchesAssignment f α := by
  constructor
  · exact C.exists_flow_of_isRealizable hs
  · rintro ⟨f, _, hval, hmatch⟩
    have heq := (C.matchesAssignment_iff_assignmentOfFlow_eq f α).mp hmatch
    exact heq ▸ C.isRealizable_assignmentOfFlow hs hval

/-- Corollary of Proposition 1: some realizable assignment exists at size `s > 0` iff `G(s)`
admits a maximal flow of value `ρ_N · P`. -/
theorem Cluster.exists_isRealizable_iff_exists_maxFlow [DecidableEq Node]
    (C : Cluster Node Zone Part) {s : ℕ} (hs : 0 < s) :
    (∃ α : Part → Finset Node, C.IsRealizable s α) ↔
      ∃ f : (C.flowNetwork s).Flow,
        f.IsMaxFlow ∧ f.value = (C.rhoN * Fintype.card Part : ℤ) := by
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨f, hmax, hval, _⟩ := (C.proposition_one hs α).mp hα
    exact ⟨f, hmax, hval⟩
  · rintro ⟨f, _, hval⟩
    exact ⟨C.assignmentOfFlow f, C.isRealizable_assignmentOfFlow hs hval⟩

/-! ### Restricted Network `G_{|α'}` Embedding (Section 2.2) -/

/-- Any feasible flow `f̃` on the restricted network `G_{|α'}` embeds directly as a feasible flow
on `G(s)` with identical arc flows and flow value (`main.tex`, Section 2.2, line 220). -/
def Cluster.embedRestrictedFlow [DecidableEq Node] (C : Cluster Node Zone Part) {s : ℕ}
    (α' : Part → Finset Node) (f : (C.restrictedNetwork s α').Flow) :
    (C.flowNetwork s).Flow where
  toFun := f.toFun
  le_cap u v := (f.le_cap u v).trans (C.restrictedCap_le_flowCap s α' u v)
  conserve v hvs hvt := by
    rw [Cluster.flowNetwork_s] at hvs
    rw [Cluster.flowNetwork_t] at hvt
    exact f.conserve v (by rw [Cluster.restrictedNetwork_s]; exact hvs)
      (by rw [Cluster.restrictedNetwork_t]; exact hvt)

theorem Cluster.embedRestrictedFlow_apply [DecidableEq Node] (C : Cluster Node Zone Part) {s : ℕ}
    (α' : Part → Finset Node) (f : (C.restrictedNetwork s α').Flow)
    (u v : Vertex Node Zone Part) :
    C.embedRestrictedFlow α' f u v = f u v := by rfl

theorem Cluster.embedRestrictedFlow_value [DecidableEq Node] (C : Cluster Node Zone Part) {s : ℕ}
    (α' : Part → Finset Node) (f : (C.restrictedNetwork s α').Flow) :
    (C.embedRestrictedFlow α' f).value = f.value := by
  simp only [Network.Flow.value, Network.Flow.netOut, Cluster.flowNetwork_s,
    Cluster.restrictedNetwork_s, Cluster.embedRestrictedFlow_apply]

end FlowProperties

/-! ### Antitonicity and Dichotomy Upper Bound (Section 2.1) -/

section DichotomyBounds

/-- Realizability is antitone in the partition size `s`: any assignment realizable at `s₂` is
realizable at any smaller `s₁ ≤ s₂`. -/
theorem Cluster.isRealizable_of_le {Node Zone Part : Type*} [Fintype Part]
    [DecidableEq Node] [DecidableEq Zone] (C : Cluster Node Zone Part) {s₁ s₂ : ℕ}
    (hle : s₁ ≤ s₂) {α : Part → Finset Node} (hα : C.IsRealizable s₂ α) :
    C.IsRealizable s₁ α := by
  obtain ⟨hrep, hscat, hcap⟩ := (C.isRealizable_iff s₂ α).mp hα
  exact (C.isRealizable_iff s₁ α).mpr
    ⟨hrep, hscat, fun n ↦ (Nat.mul_le_mul_left _ hle).trans (hcap n)⟩

/-- Upper bound used in `Compute Partition Size` (`main.tex`, line 190): when `Part` is nonempty,
any realizable partition size `s` satisfies `s ≤ (∑ n, C.cap n) / C.rhoN` (in fact
`s ≤ (∑ n, C.cap n) / (C.rhoN * Fintype.card Part)`), so `s⁺ = 1 + (∑ n, C.cap n) / C.rhoN` is
never realizable. -/
theorem Cluster.partitionSize_le_totalCap_div_rhoN {Node Zone Part : Type*}
    [Fintype Node] [Fintype Part] [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) [Nonempty Part]
    {s : ℕ} {α : Part → Finset Node} (hα : C.IsRealizable s α) :
    s ≤ (∑ n : Node, C.cap n) / C.rhoN := by
  obtain ⟨hrep, _, hcap⟩ := (C.isRealizable_iff s α).mp hα
  have hrhoN_pos : 0 < C.rhoN := lt_of_lt_of_le (by omega) (C.one_le_rhoZ.trans C.rhoZ_le_rhoN)
  have hP_pos : 1 ≤ Fintype.card Part := Fintype.card_pos
  have hsum : (∑ n : Node, nodeLoad α n) * s ≤ ∑ n : Node, C.cap n := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ ↦ hcap n
  have hloads : ∑ n : Node, nodeLoad α n = Fintype.card Part * C.rhoN := by
    rw [sum_nodeLoad]
    simp [hrep]
  rw [hloads] at hsum
  have hle_mul : s * C.rhoN ≤ ∑ n : Node, C.cap n := by
    calc s * C.rhoN = 1 * C.rhoN * s := by rw [Nat.one_mul, Nat.mul_comm]
      _ ≤ Fintype.card Part * C.rhoN * s :=
          Nat.mul_le_mul_right s (Nat.mul_le_mul_right C.rhoN hP_pos)
      _ ≤ ∑ n : Node, C.cap n := hsum
  exact (Nat.le_div_iff_mul_le hrhoN_pos).mpr hle_mul

theorem Cluster.not_isRealizable_upper_bound {Node Zone Part : Type*}
    [Fintype Node] [Fintype Part] [DecidableEq Node] [DecidableEq Zone]
    (C : Cluster Node Zone Part) [Nonempty Part] :
    ¬ ∃ α : Part → Finset Node, C.IsRealizable (1 + (∑ n : Node, C.cap n) / C.rhoN) α := by
  rintro ⟨α, hα⟩
  have hle := C.partitionSize_le_totalCap_div_rhoN hα
  omega

end DichotomyBounds

end Papers.arxiv_2302_13798
