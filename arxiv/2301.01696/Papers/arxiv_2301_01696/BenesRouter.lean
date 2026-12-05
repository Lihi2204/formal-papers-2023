module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.BenesGraph
public import Papers.arxiv_2301_01696.Defs
public import Papers.arxiv_2301_01696.FractureTheory

/-!
# Line Graphs, 1-Subdivisions, and Embedded `BenesRouter` Instances

This module defines the canonical `lineGraph` and `subdivGraph` operators and the unified
`BenesRouter Q d` permutation-routing interface, instantiating it for both
`subdivGraph (wBenes d)` (`6 d · 2^d` vertices) and `lineGraph (cbBenes d)` (`6 d · 2^d` vertices).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity

/-! ### 4. Canonical Line Graph, 1-Subdivision, and `BenesRouter` Interface -/

section LineAndSubdiv

private theorem mul_add_div_N {a b s : ℕ} (hb : b < s) : (a * s + b) / s = a := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem mul_add_mod_N {a b s : ℕ} (hb : b < s) : (a * s + b) % s = b := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Canonical **line graph** `L(H)` of `H`: vertices are indices `0, ..., H.edgeList.length - 1`
of undirected edges of `H`; two distinct edge indices are adjacent iff they share an endpoint. -/
@[expose]
def lineGraph (H : Graph) : Graph :=
  let es := H.edgeList
  let m := es.length
  { vertices := List.range m
    edges := (List.range m).flatMap fun i =>
      let e₁ := es.getD i (0, 0)
      (List.range m).filterMap fun j =>
        let e₂ := es.getD j (0, 0)
        if i < j && (e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2) then
          some (i, j)
        else none }

theorem lineGraph_def (H : Graph) :
    lineGraph H = (
      let es := H.edgeList
      let m := es.length
      { vertices := List.range m
        edges := (List.range m).flatMap fun i =>
          let e₁ := es.getD i (0, 0)
          (List.range m).filterMap fun j =>
            let e₂ := es.getD j (0, 0)
            if i < j && (e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2) then
              some (i, j)
            else none }) := rfl

theorem lineGraph_eq_fun :
    lineGraph = fun H =>
      let es := H.edgeList
      let m := es.length
      { vertices := List.range m
        edges := (List.range m).flatMap fun i =>
          let e₁ := es.getD i (0, 0)
          (List.range m).filterMap fun j =>
            let e₂ := es.getD j (0, 0)
            if i < j && (e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2) then
              some (i, j)
            else none } := rfl

theorem lineGraph_adj_iff (H : Graph) {i j : ℕ} :
    (lineGraph H).toSimpleGraph.Adj i j ↔
      i < H.edgeList.length ∧ j < H.edgeList.length ∧ i ≠ j ∧
      let e₁ := H.edgeList.getD i (0, 0)
      let e₂ := H.edgeList.getD j (0, 0)
      e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2 := by
  unfold lineGraph Graph.toSimpleGraph
  simp only [SimpleGraph.fromRel_adj, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨hne, ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩⟩
    · split_ifs at h with hc
      cases Option.some.inj h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ⟨ha, hb, hne, by tauto⟩
    · split_ifs at h with hc
      cases Option.some.inj h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ⟨hb, ha, hne, by tauto⟩
  · rintro ⟨hi, hj, hne, hshare⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · left
      refine ⟨i, hi, j, hj, ?_⟩
      simp only [List.getD_eq_getElem?_getD] at hshare ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, ite_eq_left_iff,
        not_and, not_or, reduceCtorEq, imp_false, not_imp, Decidable.not_not, and_imp]
      exact ⟨hlt, by tauto⟩
    · right
      refine ⟨j, hj, i, hi, ?_⟩
      simp only [List.getD_eq_getElem?_getD] at hshare ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, ite_eq_left_iff,
        not_and, not_or, reduceCtorEq, imp_false, not_imp, Decidable.not_not, and_imp]
      exact ⟨hlt, by tauto⟩

/-- Canonical **1-subdivision** `H^2` of `H`: vertices `0, ..., n - 1` correspond to
`H.distinctVertices` (`n = H.distinctVertices.length`) and vertices `n + e`
(`e < H.edgeList.length`)
are the subdivision vertices for each undirected edge `e` of `H`. -/
@[expose]
def subdivGraph (H : Graph) : Graph :=
  let vs := H.distinctVertices
  let n := vs.length
  let es := H.edgeList
  { vertices := List.range (n + es.length)
    edges := (List.range es.length).flatMap fun e =>
      let p := es.getD e (0, 0)
      [(vs.idxOf p.1, n + e), (vs.idxOf p.2, n + e)] }

theorem subdivGraph_def (H : Graph) :
    subdivGraph H = (
      let vs := H.distinctVertices
      let n := vs.length
      let es := H.edgeList
      { vertices := List.range (n + es.length)
        edges := (List.range es.length).flatMap fun e =>
          let p := es.getD e (0, 0)
          [(vs.idxOf p.1, n + e), (vs.idxOf p.2, n + e)] }) := rfl

theorem subdivGraph_eq_fun :
    subdivGraph = fun H =>
      let vs := H.distinctVertices
      let n := vs.length
      let es := H.edgeList
      { vertices := List.range (n + es.length)
        edges := (List.range es.length).flatMap fun e =>
          let p := es.getD e (0, 0)
          [(vs.idxOf p.1, n + e), (vs.idxOf p.2, n + e)] } := rfl

theorem subdivGraph_adj_iff (H : Graph) {u v : ℕ} :
    (subdivGraph H).toSimpleGraph.Adj u v ↔
      ∃ e < H.edgeList.length,
        let p := H.edgeList.getD e (0, 0)
        (v = H.distinctVertices.length + e ∧
          (u = H.distinctVertices.idxOf p.1 ∨ u = H.distinctVertices.idxOf p.2)) ∨
        (u = H.distinctVertices.length + e ∧
          (v = H.distinctVertices.idxOf p.1 ∨ v = H.distinctVertices.idxOf p.2)) := by
  unfold subdivGraph Graph.toSimpleGraph
  simp only [SimpleGraph.fromRel_adj, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact ⟨e, he, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨e, he, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact ⟨e, he, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨e, he, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  · rintro ⟨e, he, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
    · have hmem := H.of_mem_edgeList (H.getD_edgeList_mem he)
      have hidx : H.distinctVertices.idxOf (H.edgeList.getD e (0, 0)).1 <
          H.distinctVertices.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hmem.2.2.1)
      exact ⟨by omega, Or.inl ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
    · have hmem := H.of_mem_edgeList (H.getD_edgeList_mem he)
      have hidx : H.distinctVertices.idxOf (H.edgeList.getD e (0, 0)).2 <
          H.distinctVertices.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hmem.2.2.2)
      exact ⟨by omega, Or.inl ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
    · have hmem := H.of_mem_edgeList (H.getD_edgeList_mem he)
      have hidx : H.distinctVertices.idxOf (H.edgeList.getD e (0, 0)).1 <
          H.distinctVertices.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hmem.2.2.1)
      exact ⟨by omega, Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
    · have hmem := H.of_mem_edgeList (H.getD_edgeList_mem he)
      have hidx : H.distinctVertices.idxOf (H.edgeList.getD e (0, 0)).2 <
          H.distinctVertices.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hmem.2.2.2)
      exact ⟨by omega, Or.inr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- For any `r`-regular graph `H`, `2 * H.edgeList.length = r * H.distinctVertices.length`. -/
theorem two_mul_edgeList_length_of_regular (H : Graph) (r : ℕ)
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = r) :
    2 * H.edgeList.length = r * H.distinctVertices.length := by
  classical
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges H.induced
  have hsum : ∑ v : {u // u ∈ H.vertices}, H.induced.degree v =
      r * H.distinctVertices.length := by
    simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    congr 1
    rw [Fintype.card_congr H.vertexEquiv.symm, Fintype.card_fin]
  have hedge : H.edgeList.length = H.induced.edgeFinset.card := by
    rw [← Fintype.card_fin H.edgeList.length]
    refine Finset.card_bij
      (fun (i : Fin H.edgeList.length) _ =>
        let e := H.edgeList.getD i.1 (0, 0)
        let h := H.of_mem_edgeList (H.getD_edgeList_mem i.2)
        s((⟨e.1, h.2.2.1⟩ : {u // u ∈ H.vertices}), (⟨e.2, h.2.2.2⟩ : {u // u ∈ H.vertices})))
      (fun i _ => ?_)
      (fun i₁ _ i₂ _ hEq => ?_)
      (fun e he => ?_)
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      have h := H.of_mem_edgeList (H.getD_edgeList_mem i.2)
      exact (H.induced_adj.trans H.toSimpleGraph_adj).mpr ⟨h.2.1, Or.inl h.1⟩
    · rw [Sym2.eq_iff] at hEq
      have hrel : H.edgeList.getD i₁.1 (0, 0) = H.edgeList.getD i₂.1 (0, 0) ∨
          H.edgeList.getD i₁.1 (0, 0) = (H.edgeList.getD i₂.1 (0, 0)).swap := by
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
        · right; exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      exact Fin.ext (H.eq_of_getD_edgeList i₁.2 i₂.2 hrel)
    · induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases H.exists_mem_edgeList he with h1 | h2
        · obtain ⟨i, hi, hget⟩ := H.exists_getD_edgeList h1
          refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_iff]; left
          exact ⟨Subtype.ext (congrArg Prod.fst hget), Subtype.ext (congrArg Prod.snd hget)⟩
        · obtain ⟨i, hi, hget⟩ := H.exists_getD_edgeList h2
          refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_iff]; right
          exact ⟨Subtype.ext (congrArg Prod.fst hget), Subtype.ext (congrArg Prod.snd hget)⟩
  omega

/-- A **Beneš permutation router** embedded in a concrete graph `Q`: `2 ^ d` input ports, `2 ^ d`
output ports (pairwise disjoint), and for every permutation `π : Equiv.Perm (Fin (2 ^ d))`,
`2 ^ d` vertex-disjoint paths in `Q` connecting `inPort a` to `outPort (π a)`. -/
structure BenesRouter (Q : Graph) (d : ℕ) where
  /-- Input port vertices in `Q`. -/
  inPort : Fin (2 ^ d) → ℕ
  /-- Output port vertices in `Q`. -/
  outPort : Fin (2 ^ d) → ℕ
  /-- Every input port is a declared vertex of `Q`. -/
  inPort_mem : ∀ a, inPort a ∈ Q.vertices
  /-- Every output port is a declared vertex of `Q`. -/
  outPort_mem : ∀ b, outPort b ∈ Q.vertices
  /-- Input ports are distinct. -/
  inPort_inj : Function.Injective inPort
  /-- Output ports are distinct. -/
  outPort_inj : Function.Injective outPort
  /-- Input and output ports are disjoint. -/
  ports_disjoint : ∀ a b, inPort a ≠ outPort b
  /-- Vertex-disjoint routing paths for every permutation `π`. -/
  routePaths : Equiv.Perm (Fin (2 ^ d)) → Fin (2 ^ d) → List ℕ
  /-- Every routing path is nonempty. -/
  path_nonempty : ∀ π a, routePaths π a ≠ []
  /-- Every routing path starts at `inPort a`. -/
  path_head : ∀ π a, (routePaths π a).head (path_nonempty π a) = inPort a
  /-- Every routing path ends at `outPort (π a)`. -/
  path_last : ∀ π a, (routePaths π a).getLast (path_nonempty π a) = outPort (π a)
  /-- Every vertex on a routing path is a declared vertex of `Q`. -/
  path_mem : ∀ π a, ∀ v ∈ routePaths π a, v ∈ Q.vertices
  /-- Consecutive vertices on each routing path are adjacent in `Q`. -/
  path_chain : ∀ π a, (routePaths π a).IsChain Q.toSimpleGraph.Adj
  /-- Distinct routing paths are vertex-disjoint. -/
  paths_disjoint : ∀ π a₁ a₂, a₁ ≠ a₂ → ∀ v ∈ routePaths π a₁, v ∉ routePaths π a₂

/-- Lookup the edge index of `{u, v}` in `H.edgeList` (given `H.induced.Adj`). -/
noncomputable def edgeIdxOf (H : Graph) {u v : {x // x ∈ H.vertices}} (h : H.induced.Adj u v) :
    Fin H.edgeList.length :=
  ⟨(by
      rcases H.exists_mem_edgeList h with h1 | h2
      · obtain ⟨i, hi, hget⟩ := H.exists_getD_edgeList h1; exact ⟨i, hi, Or.inl hget⟩
      · obtain ⟨i, hi, hget⟩ := H.exists_getD_edgeList h2; exact ⟨i, hi, Or.inr hget⟩ :
      ∃ i < H.edgeList.length,
        H.edgeList.getD i (0, 0) = (u.1, v.1) ∨ H.edgeList.getD i (0, 0) = (v.1, u.1)).choose,
    by
      have hex : ∃ i < H.edgeList.length,
          H.edgeList.getD i (0, 0) = (u.1, v.1) ∨ H.edgeList.getD i (0, 0) = (v.1, u.1) := by
        rcases H.exists_mem_edgeList h with h1 | h2
        · obtain ⟨i, hi, hget⟩ := H.exists_getD_edgeList h1; exact ⟨i, hi, Or.inl hget⟩
        · obtain ⟨i, hi, hget⟩ := H.exists_getD_edgeList h2; exact ⟨i, hi, Or.inr hget⟩
      exact hex.choose_spec.1⟩

theorem edgeIdxOf_spec (H : Graph) {u v : {x // x ∈ H.vertices}} (h : H.induced.Adj u v) :
    H.edgeList.getD (edgeIdxOf H h).1 (0, 0) = (u.1, v.1) ∨
    H.edgeList.getD (edgeIdxOf H h).1 (0, 0) = (v.1, u.1) := by
  unfold edgeIdxOf
  have hex : ∃ i < H.edgeList.length,
      H.edgeList.getD i (0, 0) = (u.1, v.1) ∨ H.edgeList.getD i (0, 0) = (v.1, u.1) := by
    rcases H.exists_mem_edgeList h with h1 | h2
    · obtain ⟨i, hi, hget⟩ := H.exists_getD_edgeList h1; exact ⟨i, hi, Or.inl hget⟩
    · obtain ⟨i, hi, hget⟩ := H.exists_getD_edgeList h2; exact ⟨i, hi, Or.inr hget⟩
  exact hex.choose_spec.2

theorem edgeIdxOf_eq_iff (H : Graph) {u₁ v₁ u₂ v₂ : {x // x ∈ H.vertices}}
    (h₁ : H.induced.Adj u₁ v₁) (h₂ : H.induced.Adj u₂ v₂) :
    (edgeIdxOf H h₁).1 = (edgeIdxOf H h₂).1 ↔
      (u₁.1 = u₂.1 ∧ v₁.1 = v₂.1) ∨ (u₁.1 = v₂.1 ∧ v₁.1 = u₂.1) := by
  constructor
  · intro hEq
    have hs1 := edgeIdxOf_spec H h₁
    have hs2 := edgeIdxOf_spec H h₂
    rw [hEq] at hs1
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
    · left; exact Prod.mk.inj (h1.symm.trans h2)
    · right; exact Prod.mk.inj (h1.symm.trans h2)
    · right; have := Prod.mk.inj (h1.symm.trans h2); exact ⟨this.2, this.1⟩
    · left; have := Prod.mk.inj (h1.symm.trans h2); exact ⟨this.2, this.1⟩
  · intro h
    have hs1 := edgeIdxOf_spec H h₁
    have hs2 := edgeIdxOf_spec H h₂
    refine H.eq_of_getD_edgeList (edgeIdxOf H h₁).2 (edgeIdxOf H h₂).2 ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hs1
    · rcases hs1 with a | a <;> rcases hs2 with b | b
      · left; rw [a, b]
      · right; rw [a, b]; rfl
      · right; rw [a, b]; rfl
      · left; rw [a, b]
    · rcases hs1 with a | a <;> rcases hs2 with b | b
      · right; rw [a, b]; rfl
      · left; rw [a, b]
      · left; rw [a, b]
      · right; rw [a, b]; rfl

/-- Interleaved vertex/midpoint path `v 0, m 0, v 1, m 1, ..., v (L - 1)`. -/
private def benesInterleave (L : ℕ) (vert : (s : ℕ) → s < L → ℕ)
    (mid : (s : ℕ) → s + 1 < L → ℕ) (s : ℕ) (hs : s < L) : List ℕ :=
  if hnext : s + 1 < L then
    vert s hs :: mid s hnext :: benesInterleave L vert mid (s + 1) hnext
  else [vert s hs]
termination_by L - 1 - s

private theorem benesInterleave_ne {L : ℕ} {vert : (s : ℕ) → s < L → ℕ}
    {mid : (s : ℕ) → s + 1 < L → ℕ} (s : ℕ) (hs : s < L) :
    benesInterleave L vert mid s hs ≠ [] := by
  unfold benesInterleave; split_ifs <;> simp

private theorem benesInterleave_head {L : ℕ} {vert : (s : ℕ) → s < L → ℕ}
    {mid : (s : ℕ) → s + 1 < L → ℕ} (s : ℕ) (hs : s < L) :
    (benesInterleave L vert mid s hs).head (benesInterleave_ne s hs) = vert s hs := by
  unfold benesInterleave; split_ifs <;> rfl

private theorem benesInterleave_last {L : ℕ} {vert : (s : ℕ) → s < L → ℕ}
    {mid : (s : ℕ) → s + 1 < L → ℕ} (s : ℕ) (hs : s < L) :
    (benesInterleave L vert mid s hs).getLast (benesInterleave_ne s hs) =
      vert (L - 1) (by omega) := by
  induction k : L - 1 - s generalizing s with
  | zero =>
    have hs_eq : s = L - 1 := by omega
    subst hs_eq
    unfold benesInterleave
    have hnot : ¬(L - 1 + 1 < L) := by omega
    simp [hnot]
  | succ k ih =>
    have hnext : s + 1 < L := by omega
    unfold benesInterleave
    simp only [hnext, ↓reduceDIte]
    rw [List.getLast_cons (by simp), List.getLast_cons (benesInterleave_ne (s + 1) hnext)]
    exact ih (s + 1) hnext (by omega)

private theorem benesInterleave_mem {L : ℕ} {vert : (s : ℕ) → s < L → ℕ}
    {mid : (s : ℕ) → s + 1 < L → ℕ} (s : ℕ) (hs : s < L) {v : ℕ}
    (hv : v ∈ benesInterleave L vert mid s hs) :
    (∃ (t : Fin L), v = vert t.1 t.2) ∨ (∃ (t : ℕ) (ht : t + 1 < L), v = mid t ht) := by
  induction k : L - 1 - s generalizing s with
  | zero =>
    have hs_eq : s = L - 1 := by omega
    subst hs_eq
    unfold benesInterleave at hv
    have hnot : ¬(L - 1 + 1 < L) := by omega
    simp only [hnot, ↓reduceDIte, List.mem_singleton] at hv
    exact Or.inl ⟨⟨L - 1, hs⟩, hv⟩
  | succ k ih =>
    have hnext : s + 1 < L := by omega
    unfold benesInterleave at hv
    simp only [hnext, ↓reduceDIte, List.mem_cons] at hv
    rcases hv with rfl | rfl | hv'
    · exact Or.inl ⟨⟨s, hs⟩, rfl⟩
    · exact Or.inr ⟨s, hnext, rfl⟩
    · exact ih (s + 1) hnext hv' (by omega)

private theorem benesInterleave_chain {L : ℕ} {R : ℕ → ℕ → Prop}
    {vert : (s : ℕ) → s < L → ℕ} {mid : (s : ℕ) → s + 1 < L → ℕ}
    (hstep : ∀ s (h : s + 1 < L),
      R (vert s (by omega)) (mid s h) ∧ R (mid s h) (vert (s + 1) h))
    (s : ℕ) (hs : s < L) :
    (benesInterleave L vert mid s hs).IsChain R := by
  induction k : L - 1 - s generalizing s with
  | zero =>
    have hs_eq : s = L - 1 := by omega
    subst hs_eq
    unfold benesInterleave
    have hnot : ¬(L - 1 + 1 < L) := by omega
    simp [hnot]
  | succ k ih =>
    have hnext : s + 1 < L := by omega
    unfold benesInterleave
    simp only [hnext, ↓reduceDIte]
    have htail := ih (s + 1) hnext (by omega)
    cases hgl : benesInterleave L vert mid (s + 1) hnext with
    | nil => exact absurd hgl (benesInterleave_ne (s + 1) hnext)
    | cons w ws =>
      have hw_eq : w = vert (s + 1) hnext := by
        have := benesInterleave_head (L := L) (vert := vert) (mid := mid) (s + 1) hnext
        simp only [hgl, List.head_cons] at this
        exact this
      subst hw_eq
      rw [hgl] at htail
      exact List.IsChain.cons_cons (hstep s hnext).1
        (List.IsChain.cons_cons (hstep s hnext).2 htail)

/-- `subdivGraph (wBenes d)` (`d ≥ 2`) admits a `BenesRouter` with `6 d · 2^d` vertices and no
isolated vertices. -/
noncomputable def benesRouter_subdivWBenes {d : ℕ} (hd : 2 ≤ d) :
    BenesRouter (subdivGraph (wBenes d)) d := by
  let H := wBenes d
  let N := 2 ^ d
  let n := 2 * d * N
  have hvs : H.distinctVertices = List.range n := by
    have hnod : H.vertices.Nodup := List.nodup_range
    unfold Graph.distinctVertices selectDistinct
    have hfilt : (H.vertices.zipIdx.filter fun e =>
        (List.replicate H.vertices.length true).getD e.2 false &&
          decide (H.vertices.idxOf e.1 = e.2)) = H.vertices.zipIdx := by
      rw [List.filter_eq_self]
      rintro ⟨u, i⟩ hmem
      obtain ⟨hi, hu⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
      rw [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem?_getD,
        List.getElem?_replicate_of_lt hi]
      exact ⟨rfl, hu ▸ List.Nodup.idxOf_getElem hnod i hi⟩
    rw [hfilt]
    exact List.ext_getElem (by simp [H, wBenes_def, n, N]) fun i hi _ => by simp [H, wBenes_def, n,
      N]
  have hn : H.distinctVertices.length = n := by rw [hvs, List.length_range]
  have hidx : ∀ u < n, H.distinctVertices.idxOf u = u := fun u hu => by
    rw [hvs]
    have h := List.Nodup.idxOf_getElem List.nodup_range u (by simpa using hu)
    simpa using h
  have hmemH : ∀ u < n, u ∈ H.vertices := fun u hu => List.mem_range.mpr hu
  have hlt_n : ∀ {s : ℕ} {x : Fin N}, s < 2 * d → s * N + x.1 < n := fun {s x} hs => by
    have hx := x.2; dsimp only [n]; nlinarith
  have hadj_step : ∀ (s : ℕ) (hs : s + 1 < 2 * d) (x y : Fin N),
      y.1 = x.1 ∨ y.1 = flipBit (benesBit d s) x.1 →
      H.induced.Adj ⟨s * N + x.1, hmemH _ (hlt_n (by omega))⟩
        ⟨(s + 1) * N + y.1, hmemH _ (hlt_n hs)⟩ := fun s hs x y hxy => by
    have hdiv : (s * N + x.1) / N = s := mul_add_div_N x.2
    have hmod : (s * N + x.1) % N = x.1 := mul_add_mod_N x.2
    have hsf : (s + 1) % (2 * d) = s + 1 := Nat.mod_eq_of_lt hs
    refine (wBenes_adj_iff hd).mpr ⟨hlt_n (by omega), hlt_n hs, ?_⟩
    rcases hxy with hxy | hxy
    · exact ⟨⟨0, by decide⟩, by simp [wBenesNbr_def, hdiv, hmod, hsf, hxy, N]⟩
    · exact ⟨⟨1, by decide⟩, by simp [wBenesNbr_def, hdiv, hmod, hsf, hxy, N]⟩
  let mkRoute (π : Equiv.Perm (Fin N)) := (exists_benes_routing d (by omega) π).choose
  let mkRouteSpec (π : Equiv.Perm (Fin N)) := (exists_benes_routing d (by omega) π).choose_spec
  let vertFn (π : Equiv.Perm (Fin N)) (a : Fin N) (s : ℕ) (hs : s < 2 * d) : ℕ :=
    s * N + (mkRoute π ⟨s, hs⟩ a).1
  let midFn (π : Equiv.Perm (Fin N)) (a : Fin N) (s : ℕ) (hs : s + 1 < 2 * d) : ℕ :=
    n + (edgeIdxOf H (hadj_step s hs (mkRoute π ⟨s, by omega⟩ a) (mkRoute π ⟨s + 1, hs⟩ a)
      ((mkRouteSpec π).2.2 s hs a))).1
  refine
    { inPort := fun a => a.1
      outPort := fun b => (2 * d - 1) * N + b.1
      inPort_mem := fun a => List.mem_range.mpr (by
        rw [hn]
        exact Nat.lt_of_lt_of_le (by simpa using hlt_n (s := 0) (x := a) (by omega))
          (Nat.le_add_right _ _))
      outPort_mem := fun b => List.mem_range.mpr (by
        rw [hn]; exact Nat.lt_of_lt_of_le (hlt_n (by omega)) (Nat.le_add_right _ _))
      inPort_inj := fun a₁ a₂ h => Fin.ext h
      outPort_inj := fun b₁ b₂ h => Fin.ext (Nat.add_left_cancel h)
      ports_disjoint := fun a b h => by
        have ha : a.1 < N := a.2
        have hb : b.1 < N := b.2
        have h1 : 1 ≤ 2 * d - 1 := by omega
        nlinarith
      routePaths := fun π a => benesInterleave (2 * d) (vertFn π a) (midFn π a) 0 (by omega)
      path_nonempty := fun π a => benesInterleave_ne 0 (by omega)
      path_head := fun π a => by
        rw [benesInterleave_head]
        dsimp only [vertFn, mkRoute]
        rw [(mkRouteSpec π).1]; simp
      path_last := fun π a => by
        rw [benesInterleave_last]
        dsimp only [vertFn, mkRoute]
        rw [(mkRouteSpec π).2.1]
      path_mem := fun π a v hv => by
        rcases benesInterleave_mem 0 (by omega) hv with ⟨t, rfl⟩ | ⟨t, ht, rfl⟩
        · exact List.mem_range.mpr (by
            rw [hn]; exact Nat.lt_of_lt_of_le (hlt_n t.2) (Nat.le_add_right _ _))
        · exact List.mem_range.mpr (by
            rw [hn]; exact Nat.add_lt_add_left (edgeIdxOf H _).2 n)
      path_chain := fun π a => benesInterleave_chain (fun s hnext => by
        dsimp only [vertFn, midFn]
        set hadj := hadj_step s hnext (mkRoute π ⟨s, by omega⟩ a) (mkRoute π ⟨s + 1, hnext⟩ a)
          ((mkRouteSpec π).2.2 s hnext a)
        set e := edgeIdxOf H hadj
        have hspec := edgeIdxOf_spec H hadj
        have hu_lt : s * N + (mkRoute π ⟨s, by omega⟩ a).1 < n := hlt_n (by omega)
        have hv_lt : (s + 1) * N + (mkRoute π ⟨s + 1, hnext⟩ a).1 < n := hlt_n hnext
        refine ⟨?_, ?_⟩
        · rw [subdivGraph_adj_iff]
          refine ⟨e.1, e.2, Or.inl ⟨by rw [hn], ?_⟩⟩
          rcases hspec with h1 | h1 <;> rw [h1]
          · left; exact (hidx _ hu_lt).symm
          · right; exact (hidx _ hu_lt).symm
        · rw [subdivGraph_adj_iff]
          refine ⟨e.1, e.2, Or.inr ⟨by rw [hn], ?_⟩⟩
          rcases hspec with h1 | h1 <;> rw [h1]
          · right; exact (hidx _ hv_lt).symm
          · left; exact (hidx _ hv_lt).symm) 0 (by omega)
      paths_disjoint := fun π a₁ a₂ hne v hv₁ hv₂ => ?_ }
  rcases benesInterleave_mem 0 (by omega) hv₁ with ⟨t₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩ <;>
  rcases benesInterleave_mem 0 (by omega) hv₂ with ⟨t₂, hEq⟩ | ⟨t₂, ht₂, hEq⟩
  · dsimp only [vertFn] at hEq
    have hdiv := congrArg (· / N) hEq
    have hmod := congrArg (· % N) hEq
    rw [mul_add_div_N (mkRoute π t₁ a₁).2, mul_add_div_N (mkRoute π t₂ a₂).2] at hdiv
    rw [mul_add_mod_N (mkRoute π t₁ a₁).2, mul_add_mod_N (mkRoute π t₂ a₂).2] at hmod
    have ht_eq : t₁ = t₂ := Fin.ext hdiv
    subst ht_eq
    exact hne ((mkRoute π t₁).injective (Fin.ext hmod))
  · dsimp only [vertFn, midFn] at hEq
    have hlt : t₁.1 * N + (mkRoute π ⟨t₁.1, t₁.2⟩ a₁).1 < n := hlt_n t₁.2
    omega
  · dsimp only [vertFn, midFn] at hEq
    have hlt : t₂.1 * N + (mkRoute π ⟨t₂.1, t₂.2⟩ a₂).1 < n := hlt_n t₂.2
    omega
  · dsimp only [midFn] at hEq
    have he_eq : (edgeIdxOf H _).1 = (edgeIdxOf H _).1 := Nat.add_left_cancel hEq
    rw [edgeIdxOf_eq_iff] at he_eq
    rcases he_eq with ⟨hu, _⟩ | ⟨hu, hv⟩
    · have hdiv := congrArg (· / N) hu
      have hmod := congrArg (· % N) hu
      rw [mul_add_div_N (mkRoute π ⟨t₁, by omega⟩ a₁).2,
        mul_add_div_N (mkRoute π ⟨t₂, by omega⟩ a₂).2] at hdiv
      rw [mul_add_mod_N (mkRoute π ⟨t₁, by omega⟩ a₁).2,
        mul_add_mod_N (mkRoute π ⟨t₂, by omega⟩ a₂).2] at hmod
      subst hdiv
      exact hne ((mkRoute π ⟨t₁, by omega⟩).injective (Fin.ext hmod))
    · have hdiv1 := congrArg (· / N) hu
      have hdiv2 := congrArg (· / N) hv
      rw [mul_add_div_N (mkRoute π ⟨t₁, by omega⟩ a₁).2,
        mul_add_div_N (mkRoute π ⟨t₂ + 1, ht₂⟩ a₂).2] at hdiv1
      rw [mul_add_div_N (mkRoute π ⟨t₁ + 1, ht₁⟩ a₁).2,
        mul_add_div_N (mkRoute π ⟨t₂, by omega⟩ a₂).2] at hdiv2
      omega

/-- `lineGraph (cbBenes d)` (`d ≥ 2`) admits a `BenesRouter` with `6 d · 2^d` vertices and no
isolated vertices. -/
noncomputable def benesRouter_lineCBBenes {d : ℕ} (hd : 2 ≤ d) :
    BenesRouter (lineGraph (cbBenes d)) d := by
  let H := cbBenes d
  let N := 2 ^ d
  let n := 4 * d * N
  have hmemH : ∀ u < n, u ∈ H.vertices := fun u hu => List.mem_range.mpr hu
  have hlt_n : ∀ {t : ℕ} {x : Fin N}, t < 4 * d → t * N + x.1 < n := fun {t x} ht => by
    have hx := x.2; dsimp only [n]; nlinarith
  have hadj_split : ∀ (s : ℕ) (hs : s < 2 * d) (x : Fin N),
      H.induced.Adj ⟨(2 * s) * N + x.1, hmemH _ (hlt_n (by omega))⟩
        ⟨(2 * s + 1) * N + x.1, hmemH _ (hlt_n (by omega))⟩ := fun s hs x => by
    have hdiv : ((2 * s) * N + x.1) / N = 2 * s := mul_add_div_N x.2
    have hmod : ((2 * s) * N + x.1) % N = x.1 := mul_add_mod_N x.2
    refine (cbBenes_adj_iff hd).mpr ⟨hlt_n (by omega), hlt_n (by omega), ⟨0, by decide⟩, ?_⟩
    simp [cbBenesNbr_def, hdiv, hmod, N]
  have hadj_fwd : ∀ (s : ℕ) (hs : s + 1 < 2 * d) (x y : Fin N),
      y.1 = x.1 ∨ y.1 = flipBit (benesBit d s) x.1 →
      H.induced.Adj ⟨(2 * s + 1) * N + x.1, hmemH _ (hlt_n (by omega))⟩
        ⟨(2 * (s + 1)) * N + y.1, hmemH _ (hlt_n (by omega))⟩ := fun s hs x y hxy => by
    have hdiv : ((2 * s + 1) * N + x.1) / N = 2 * s + 1 := mul_add_div_N x.2
    have hmod : ((2 * s + 1) * N + x.1) % N = x.1 := mul_add_mod_N x.2
    have hsf : (s + 1) % (2 * d) = s + 1 := Nat.mod_eq_of_lt hs
    refine (cbBenes_adj_iff hd).mpr ⟨hlt_n (by omega), hlt_n (by omega), ?_⟩
    rcases hxy with hxy | hxy
    · exact ⟨⟨1, by decide⟩, by
        simp [cbBenesNbr_def, hdiv, hmod, show (2 * s + 1) / 2 = s by omega, hsf, hxy, N]⟩
    · exact ⟨⟨2, by decide⟩, by
        simp [cbBenesNbr_def, hdiv, hmod, show (2 * s + 1) / 2 = s by omega, hsf, hxy, N]⟩
  let splitVert (s : ℕ) (hs : s < 2 * d) (x : Fin N) : ℕ :=
    (edgeIdxOf H (hadj_split s hs x)).1
  let fwdVert (s : ℕ) (hs : s + 1 < 2 * d) (x y : Fin N)
      (hxy : y.1 = x.1 ∨ y.1 = flipBit (benesBit d s) x.1) : ℕ :=
    (edgeIdxOf H (hadj_fwd s hs x y hxy)).1
  let mkRoute (π : Equiv.Perm (Fin N)) := (exists_benes_routing d (by omega) π).choose
  let mkRouteSpec (π : Equiv.Perm (Fin N)) := (exists_benes_routing d (by omega) π).choose_spec
  let vertFn (π : Equiv.Perm (Fin N)) (a : Fin N) (s : ℕ) (hs : s < 2 * d) : ℕ :=
    splitVert s hs (mkRoute π ⟨s, hs⟩ a)
  let midFn (π : Equiv.Perm (Fin N)) (a : Fin N) (s : ℕ) (hs : s + 1 < 2 * d) : ℕ :=
    fwdVert s hs (mkRoute π ⟨s, by omega⟩ a) (mkRoute π ⟨s + 1, hs⟩ a)
      ((mkRouteSpec π).2.2 s hs a)
  have hline_share : ∀ {u₁ v₁ u₂ v₂ : {x // x ∈ H.vertices}}
      (h₁ : H.induced.Adj u₁ v₁) (h₂ : H.induced.Adj u₂ v₂),
      (edgeIdxOf H h₁).1 ≠ (edgeIdxOf H h₂).1 →
      (u₁.1 = u₂.1 ∨ u₁.1 = v₂.1 ∨ v₁.1 = u₂.1 ∨ v₁.1 = v₂.1) →
      (lineGraph H).toSimpleGraph.Adj (edgeIdxOf H h₁).1 (edgeIdxOf H h₂).1 := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne hsh
    rw [lineGraph_adj_iff]
    refine ⟨(edgeIdxOf H h₁).2, (edgeIdxOf H h₂).2, hne, ?_⟩
    rcases edgeIdxOf_spec H h₁ with a | a <;> rcases edgeIdxOf_spec H h₂ with b | b <;>
      rw [a, b] <;> dsimp only <;> tauto
  refine
    { inPort := fun a => splitVert 0 (by omega) a
      outPort := fun b => splitVert (2 * d - 1) (by omega) b
      inPort_mem := fun a => List.mem_range.mpr (edgeIdxOf H _).2
      outPort_mem := fun b => List.mem_range.mpr (edgeIdxOf H _).2
      inPort_inj := fun a₁ a₂ hEq => by
        rw [edgeIdxOf_eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Fin.ext (by simpa using h1)
        · have hd1 := congrArg (· / N) h1
          rw [mul_add_div_N a₁.2, mul_add_div_N a₂.2] at hd1; omega
      outPort_inj := fun b₁ b₂ hEq => by
        rw [edgeIdxOf_eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Fin.ext (Nat.add_left_cancel h1)
        · have hd1 := congrArg (· / N) h1
          rw [mul_add_div_N b₁.2, mul_add_div_N b₂.2] at hd1; omega
      ports_disjoint := fun a b hEq => by
        rw [edgeIdxOf_eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hd1 := congrArg (· / N) h1
          rw [mul_add_div_N a.2, mul_add_div_N b.2] at hd1; omega
        · have hd1 := congrArg (· / N) h1
          rw [mul_add_div_N a.2, mul_add_div_N b.2] at hd1; omega
      routePaths := fun π a => benesInterleave (2 * d) (vertFn π a) (midFn π a) 0 (by omega)
      path_nonempty := fun π a => benesInterleave_ne 0 (by omega)
      path_head := fun π a => by
        rw [benesInterleave_head]
        dsimp only [vertFn, mkRoute]
        rw [(mkRouteSpec π).1]; rfl
      path_last := fun π a => by
        rw [benesInterleave_last]
        dsimp only [vertFn]
        exact congrArg (splitVert (2 * d - 1) (by omega))
          (congrArg (fun f : Equiv.Perm (Fin N) => f a) (mkRouteSpec π).2.1)
      path_mem := fun π a v hv => by
        rcases benesInterleave_mem 0 (by omega) hv with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · exact List.mem_range.mpr (edgeIdxOf H _).2
        · exact List.mem_range.mpr (edgeIdxOf H _).2
      path_chain := fun π a => benesInterleave_chain (fun s hnext => by
        dsimp only [vertFn, midFn]
        set x := mkRoute π ⟨s, by omega⟩ a
        set y := mkRoute π ⟨s + 1, hnext⟩ a
        have hne1 : splitVert s (by omega) x ≠
            fwdVert s hnext x y ((mkRouteSpec π).2.2 s hnext a) := by
          intro hEq
          rw [edgeIdxOf_eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have hd1 := congrArg (· / N) h1
            rw [mul_add_div_N x.2, mul_add_div_N x.2] at hd1; omega
          · have hd1 := congrArg (· / N) h1
            rw [mul_add_div_N x.2, mul_add_div_N y.2] at hd1; omega
        have hne2 : fwdVert s hnext x y ((mkRouteSpec π).2.2 s hnext a) ≠
            splitVert (s + 1) hnext y := by
          intro hEq
          rw [edgeIdxOf_eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have hd1 := congrArg (· / N) h1
            rw [mul_add_div_N x.2, mul_add_div_N y.2] at hd1; omega
          · have hd1 := congrArg (· / N) h1
            rw [mul_add_div_N x.2, mul_add_div_N y.2] at hd1; omega
        exact ⟨hline_share (hadj_split s (by omega) x)
            (hadj_fwd s hnext x y ((mkRouteSpec π).2.2 s hnext a))
            hne1 (Or.inr (Or.inr (Or.inl rfl))),
          hline_share (hadj_fwd s hnext x y ((mkRouteSpec π).2.2 s hnext a))
            (hadj_split (s + 1) hnext y) hne2 (Or.inr (Or.inr (Or.inl rfl)))⟩) 0 (by omega)
      paths_disjoint := fun π a₁ a₂ hne v hv₁ hv₂ => ?_ }
  rcases benesInterleave_mem 0 (by omega) hv₁ with ⟨t₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩ <;>
  rcases benesInterleave_mem 0 (by omega) hv₂ with ⟨t₂, hEq⟩ | ⟨t₂, ht₂, hEq⟩
  · dsimp only [vertFn] at hEq
    rw [edgeIdxOf_eq_iff] at hEq
    rcases hEq with ⟨hu, _⟩ | ⟨hu, _⟩
    · have hdiv := congrArg (· / N) hu
      have hmod := congrArg (· % N) hu
      rw [mul_add_div_N (mkRoute π t₁ a₁).2, mul_add_div_N (mkRoute π t₂ a₂).2] at hdiv
      rw [mul_add_mod_N (mkRoute π t₁ a₁).2, mul_add_mod_N (mkRoute π t₂ a₂).2] at hmod
      have ht_eq : t₁ = t₂ := Fin.ext (by omega)
      subst ht_eq
      exact hne ((mkRoute π t₁).injective (Fin.ext hmod))
    · have hdiv := congrArg (· / N) hu
      rw [mul_add_div_N (mkRoute π t₁ a₁).2, mul_add_div_N (mkRoute π t₂ a₂).2] at hdiv
      omega
  · dsimp only [vertFn, midFn] at hEq
    rw [edgeIdxOf_eq_iff] at hEq
    rcases hEq with ⟨hu, _⟩ | ⟨hu, hv⟩
    · have hdiv := congrArg (· / N) hu
      rw [mul_add_div_N (mkRoute π t₁ a₁).2,
        mul_add_div_N (mkRoute π ⟨t₂, by omega⟩ a₂).2] at hdiv
      omega
    · have hdiv1 := congrArg (· / N) hu
      have hdiv2 := congrArg (· / N) hv
      rw [mul_add_div_N (mkRoute π t₁ a₁).2,
        mul_add_div_N (mkRoute π ⟨t₂ + 1, ht₂⟩ a₂).2] at hdiv1
      rw [mul_add_div_N (mkRoute π t₁ a₁).2,
        mul_add_div_N (mkRoute π ⟨t₂, by omega⟩ a₂).2] at hdiv2
      omega
  · dsimp only [vertFn, midFn] at hEq
    rw [edgeIdxOf_eq_iff] at hEq
    rcases hEq with ⟨hu, _⟩ | ⟨hu, hv⟩
    · have hdiv := congrArg (· / N) hu
      rw [mul_add_div_N (mkRoute π ⟨t₁, by omega⟩ a₁).2,
        mul_add_div_N (mkRoute π t₂ a₂).2] at hdiv
      omega
    · have hdiv1 := congrArg (· / N) hu
      have hdiv2 := congrArg (· / N) hv
      rw [mul_add_div_N (mkRoute π ⟨t₁, by omega⟩ a₁).2,
        mul_add_div_N (mkRoute π t₂ a₂).2] at hdiv1
      rw [mul_add_div_N (mkRoute π ⟨t₁ + 1, ht₁⟩ a₁).2,
        mul_add_div_N (mkRoute π t₂ a₂).2] at hdiv2
      omega
  · dsimp only [midFn] at hEq
    rw [edgeIdxOf_eq_iff] at hEq
    rcases hEq with ⟨hu, _⟩ | ⟨hu, _⟩
    · have hdiv := congrArg (· / N) hu
      have hmod := congrArg (· % N) hu
      rw [mul_add_div_N (mkRoute π ⟨t₁, by omega⟩ a₁).2,
        mul_add_div_N (mkRoute π ⟨t₂, by omega⟩ a₂).2] at hdiv
      rw [mul_add_mod_N (mkRoute π ⟨t₁, by omega⟩ a₁).2,
        mul_add_mod_N (mkRoute π ⟨t₂, by omega⟩ a₂).2] at hmod
      have ht_eq : t₁ = t₂ := by omega
      subst ht_eq
      exact hne ((mkRoute π ⟨t₁, by omega⟩).injective (Fin.ext hmod))
    · have hdiv := congrArg (· / N) hu
      rw [mul_add_div_N (mkRoute π ⟨t₁, by omega⟩ a₁).2,
        mul_add_div_N (mkRoute π ⟨t₂ + 1, ht₂⟩ a₂).2] at hdiv
      omega

theorem subdivWBenes_distinctVertices_length {d : ℕ} (hd : 2 ≤ d) :
    (subdivGraph (wBenes d)).distinctVertices.length = 6 * d * 2 ^ d := by
  have hreg := two_mul_edgeList_length_of_regular (wBenes d) 4 (wBenes_degree hd)
  have hdv : (wBenes d).distinctVertices.length = 2 * d * 2 ^ d := by
    rw [Graph.length_distinctVertices, wBenes_def, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range]
  have he : (wBenes d).edgeList.length = 4 * d * 2 ^ d := by
    rw [hdv] at hreg; linarith
  rw [Graph.length_distinctVertices, subdivGraph, List.toFinset_card_of_nodup List.nodup_range,
    List.length_range, hdv, he]
  ring

theorem lineCBBenes_distinctVertices_length {d : ℕ} (hd : 2 ≤ d) :
    (lineGraph (cbBenes d)).distinctVertices.length = 6 * d * 2 ^ d := by
  have hreg := two_mul_edgeList_length_of_regular (cbBenes d) 3 (cbBenes_degree hd)
  have hdv : (cbBenes d).distinctVertices.length = 4 * d * 2 ^ d := by
    rw [Graph.length_distinctVertices, cbBenes_def, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range]
  have he : (cbBenes d).edgeList.length = 6 * d * 2 ^ d := by
    rw [hdv] at hreg; linarith
  rw [Graph.length_distinctVertices, lineGraph, List.toFinset_card_of_nodup List.nodup_range,
    List.length_range, he]

theorem subdivGraph_noIsolated {H : Graph} (hH : NoIsolated H.induced) :
    NoIsolated (subdivGraph H).induced := by
  intro ⟨u, hu⟩
  have hlt : u < H.distinctVertices.length + H.edgeList.length := List.mem_range.mp hu
  by_cases h1 : u < H.distinctVertices.length
  · let v₀ : {x // x ∈ H.vertices} :=
      ⟨H.distinctVertices[u], Graph.mem_distinctVertices.mp (List.getElem_mem h1)⟩
    obtain ⟨w₀, hadj⟩ := hH v₀
    let e := edgeIdxOf H hadj
    refine ⟨⟨H.distinctVertices.length + e.1, List.mem_range.mpr (by omega)⟩, ?_⟩
    rw [Graph.induced_adj, subdivGraph_adj_iff]
    refine ⟨e.1, e.2, Or.inl ⟨rfl, ?_⟩⟩
    have hidx : H.distinctVertices.idxOf v₀.1 = u :=
      List.Nodup.idxOf_getElem H.nodup_distinctVertices u h1
    rcases edgeIdxOf_spec H hadj with hs | hs <;> rw [hs]
    · left; exact hidx.symm
    · right; exact hidx.symm
  · let e : ℕ := u - H.distinctVertices.length
    have he : e < H.edgeList.length := by omega
    have hmem := H.of_mem_edgeList (H.getD_edgeList_mem he)
    let i := H.distinctVertices.idxOf (H.edgeList.getD e (0, 0)).1
    have hi : i < H.distinctVertices.length :=
      List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hmem.2.2.1)
    refine ⟨⟨i, List.mem_range.mpr (by omega)⟩, ?_⟩
    rw [Graph.induced_adj, subdivGraph_adj_iff]
    exact ⟨e, he, Or.inr ⟨by dsimp only; omega, Or.inl rfl⟩⟩

theorem lineGraph_noIsolated_of_regular {H : Graph} {r : ℕ} (hr : 2 ≤ r)
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = r) :
    NoIsolated (lineGraph H).induced := by
  classical
  intro ⟨i, hi⟩
  have hilt : i < H.edgeList.length := List.mem_range.mp hi
  let e := H.edgeList.getD i (0, 0)
  have hmem := H.of_mem_edgeList (H.getD_edgeList_mem hilt)
  let u : {x // x ∈ H.vertices} := ⟨e.1, hmem.2.2.1⟩
  let v : {x // x ∈ H.vertices} := ⟨e.2, hmem.2.2.2⟩
  have hdeg : 2 ≤ (H.induced.neighborFinset u).card := by
    rw [← SimpleGraph.degree, hreg u]; exact hr
  have hv_mem : v ∈ H.induced.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset]
    exact (H.induced_adj.trans H.toSimpleGraph_adj).mpr ⟨hmem.2.1, Or.inl hmem.1⟩
  obtain ⟨w, hw_mem, hw_ne⟩ :=
    Finset.exists_mem_ne (by omega : 1 < (H.induced.neighborFinset u).card) v
  have hadj_uw : H.induced.Adj u w := (SimpleGraph.mem_neighborFinset H.induced u w).mp hw_mem
  let j := edgeIdxOf H hadj_uw
  have hij : i ≠ j.1 := by
    intro hEq
    have hs := edgeIdxOf_spec H hadj_uw
    rw [← hEq] at hs
    rcases hs with h1 | h1
    · exact hw_ne (Subtype.ext (congrArg Prod.snd h1).symm)
    · exact hmem.2.1 (congrArg Prod.snd h1).symm
  refine ⟨⟨j.1, List.mem_range.mpr j.2⟩, ?_⟩
  rw [Graph.induced_adj, lineGraph_adj_iff]
  refine ⟨hilt, j.2, hij, ?_⟩
  rcases edgeIdxOf_spec H hadj_uw with hs | hs <;> rw [hs] <;> dsimp only
  · left; rfl
  · right; left; rfl

end LineAndSubdiv

end Papers.arxiv_2301_01696
