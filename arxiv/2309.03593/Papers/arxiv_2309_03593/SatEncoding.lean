module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Tim Coopmans, Alfons
   Laarman, "Quantum Graph-State Synthesis with SAT", arXiv:2309.03593,
   https://arxiv.org/abs/2309.03593. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03593.GraphOps
public import Papers.arxiv_2309_03593.BinaryEncoding
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT and CNF Encoding for Quantum Graph-State Synthesis

This module formalizes Section 3.1 and Appendix A of Sebastiaan Brand, Tim Coopmans, and Alfons
Laarman, *Quantum Graph-State Synthesis with SAT* (`arXiv:2309.03593`, `\label{sec:encoding}`
and `\label{app:cnf}`): the graph encoding (`encodeGraphCNF`, Definition 3.1), single-operation
CNF encodings (`vdCNF`, `lcCNF`, `efCNF`, `idCNF`), the combined transition relation
(`rGlobalCNF`, Equations (4)–(7)), and exact clause and variable counts (`rGlobalCNF_length_eq`,
`rGlobalCNF_length_le`, `card_stepVar`). Bounded model checking and the decision reduction to
`Cslib.Complexity.SAT` live in `Papers.arxiv_2309_03593.BoundedModelChecking`.

## Main definitions

* `Papers.arxiv_2309_03593.EdgePair`: ordered vertex pairs `(u, v)` with `u < v` representing
  `𝕌 = {(u, v) ∈ V × V | u < v}` (`main.tex:618`).
* `Papers.arxiv_2309_03593.encodeGraphCNF`, `decodeGraph`: graph encoding and decoding
  (Definition 3.1).
* `Papers.arxiv_2309_03593.vdCNF`, `lcCNF`, `efCNF`, `idCNF`, `lcAuxCNF`: CNF encodings of
  vertex deletion, local complementation, edge flip, and identity (Equations (1)–(3) and
  Appendix A).
* `Papers.arxiv_2309_03593.rGlobalCNF`, `StepVar`: combined CNF transition relation
  (Equation (7)) and its single-step variable type.

## Main results

* `Papers.arxiv_2309_03593.eval_vdCNF_iff`, `eval_lcCNF_iff`, `eval_efCNF_iff`,
  `eval_idCNF_iff`: exact soundness and completeness of each operation's CNF encoding.
* `Papers.arxiv_2309_03593.eval_rGlobalCNF_iff`: exact single-step transition soundness and
  completeness.
* `Papers.arxiv_2309_03593.rGlobalCNF_length_eq`, `rGlobalCNF_length_le`,
  `card_stepVar`: exact clause count, sharp upper bound, and exact variable count.
-/

public section

namespace Papers.arxiv_2309_03593

open Cslib.Logic.PL

/-! ### Unordered edge pairs `𝕌 = {(u, v) ∈ V × V | u < v}` (`main.tex:618`) -/

/-- An ordered pair `(fst, snd)` of vertices in `Fin n` with `fst < snd`, representing an
element of `𝕌 = {(u, v) ∈ V × V | u < v}` (`main.tex:618`). -/
@[ext]
structure EdgePair (n : ℕ) where
  /-- Smaller vertex `u`. -/
  fst : Fin n
  /-- Larger vertex `v`. -/
  snd : Fin n
  /-- Strict ordering `u < v`. -/
  lt : fst < snd
  deriving DecidableEq

namespace EdgePair

/-- Canonical `EdgePair` for any two distinct vertices `u ≠ v`. -/
def ofNe {n : ℕ} {u v : Fin n} (h : u ≠ v) : EdgePair n :=
  if hlt : u < v then ⟨u, v, hlt⟩
  else ⟨v, u, lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

/-- `ofNe` is symmetric in `u` and `v`. -/
theorem ofNe_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    ofNe h.symm = ofNe h := by
  unfold ofNe
  by_cases hlt : u < v
  · have hnot : ¬v < u := not_lt_of_gt hlt
    simp [hlt, hnot]
  · have hvlt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) h.symm
    simp [hlt, hvlt]

/-- `ofNe` recovers an existing `EdgePair` from its endpoints. -/
@[simp]
theorem ofNe_mk {n : ℕ} (e : EdgePair n) : ofNe (ne_of_lt e.lt) = e := by
  ext <;> simp [ofNe, e.lt]

/-- Endpoint equality characterization for `ofNe`. -/
theorem ofNe_eq_iff {n : ℕ} {u v : Fin n} (h : u ≠ v) (e : EdgePair n) :
    ofNe h = e ↔ (u = e.fst ∧ v = e.snd) ∨ (u = e.snd ∧ v = e.fst) := by
  constructor
  · intro heq
    unfold ofNe at heq
    by_cases hlt : u < v
    · simp only [hlt, ↓reduceDIte] at heq
      left
      exact ⟨congrArg EdgePair.fst heq, congrArg EdgePair.snd heq⟩
    · simp only [hlt, ↓reduceDIte] at heq
      right
      exact ⟨congrArg EdgePair.snd heq, congrArg EdgePair.fst heq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ofNe_mk e
    · rw [ofNe_symm]; exact ofNe_mk e

/-- The endpoints of `EdgePair.ofNe h` are `{u, v}` in sorted order. -/
theorem ofNe_endpoints {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    ((ofNe h).fst = u ∧ (ofNe h).snd = v) ∨ ((ofNe h).fst = v ∧ (ofNe h).snd = u) := by
  rcases (ofNe_eq_iff h (ofNe h)).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

end EdgePair

/-- Canonical list enumerating all `n(n - 1)/2` elements of `EdgePair n`. -/
def edgePairs (n : ℕ) : List (EdgePair n) :=
  (List.finRange n).flatMap fun u ↦
    ((List.finRange n).filterMap fun v ↦
      if h : u < v then some ⟨u, v, h⟩ else none)

/-- Every `EdgePair n` appears in `edgePairs n`. -/
@[simp]
theorem mem_edgePairs {n : ℕ} (e : EdgePair n) : e ∈ edgePairs n := by
  simp only [edgePairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  refine ⟨e.fst, e.snd, ?_⟩
  simp [e.lt]

/-- `edgePairs n` has no duplicate elements. -/
theorem edgePairs_nodup (n : ℕ) : (edgePairs n).Nodup := by
  rw [edgePairs, List.nodup_flatMap]
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    have hf : ((List.finRange n).filterMap fun v ↦
        if h : u < v then some (⟨u, v, h⟩ : EdgePair n) else none).Nodup := by
      refine List.Nodup.filterMap ?_ hnd
      intro a b c ha hb
      split_ifs at ha hb
      · injection ha with ha'; injection hb with hb'
        rw [← ha'] at hb'
        exact (congrArg EdgePair.snd hb').symm
      · simp at hb
      · simp at ha
      · simp at ha
    exact (List.nodup_iff_injective_getElem.mp hf) hij
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun u _ v _ huv e heu hev ↦ ?_
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at heu hev
    rcases heu with ⟨w₁, hw₁⟩
    rcases hev with ⟨w₂, hw₂⟩
    split_ifs at hw₁ hw₂
    injection hw₁ with hw₁'
    injection hw₂ with hw₂'
    have h1 : u = e.fst := congrArg EdgePair.fst hw₁'
    have h2 : v = e.fst := congrArg EdgePair.fst hw₂'
    exact huv (h1.trans h2.symm)

/-- The number of pairs in `edgePairs n` with `fst = u` is `n - 1 - u.val`. -/
private theorem length_filterMap_gt (n : ℕ) (u : Fin n) :
    ((List.finRange n).filterMap fun v ↦
      if h : u < v then some (⟨u, v, h⟩ : EdgePair n) else none).length = n - 1 - u.val := by
  have hnodup : ((List.finRange n).filterMap fun v ↦
      if h : u < v then some (⟨u, v, h⟩ : EdgePair n) else none).Nodup := by
    refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
    intro a b c ha hb
    split_ifs at ha hb
    · injection ha with ha'; injection hb with hb'
      rw [← ha'] at hb'
      exact (congrArg EdgePair.snd hb').symm
    · simp at hb
    · simp at ha
    · simp at ha
  have hcard := List.toFinset_card_of_nodup hnodup
  rw [← hcard]
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ u < v
  have hbij : ((List.finRange n).filterMap fun v ↦
      if h : u < v then some (⟨u, v, h⟩ : EdgePair n) else none).toFinset.card = S.card := by
    refine Finset.card_bij (fun e _ ↦ e.snd) ?_ ?_ ?_
    · intro e he
      simp only [List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and] at he
      rcases he with ⟨v, hv⟩
      split_ifs at hv with hlt
      injection hv with hv'
      subst hv'
      simp [S, hlt]
    · intro e₁ he₁ e₂ he₂ hsnd
      simp only [List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and] at he₁ he₂
      rcases he₁ with ⟨v₁, hv₁⟩
      rcases he₂ with ⟨v₂, hv₂⟩
      split_ifs at hv₁ hv₂
      injection hv₁ with hv₁'
      injection hv₂ with hv₂'
      subst hv₁'; subst hv₂'
      ext
      · rfl
      · exact congrArg Fin.val hsnd
    · intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨⟨u, v, hv⟩, ?_, rfl⟩
      simp only [List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨v, by simp [hv]⟩
  rw [hbij]
  have hScard : S.card = (Finset.Ioo u.val n).card := by
    refine Finset.card_bij (fun v _ ↦ v.val) ?_ ?_ ?_
    · intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_Ioo.mpr ⟨hv, v.isLt⟩
    · intro v₁ _ v₂ _ h; exact Fin.ext h
    · intro k hk
      rcases Finset.mem_Ioo.mp hk with ⟨huk, hkn⟩
      exact ⟨⟨k, hkn⟩, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact huk,
        rfl⟩
  rw [hScard, Nat.card_Ioo]
  omega

private theorem two_mul_choose_two (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have hcases : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hcases with h | h
  · rw [h]
    have hmul : 2 * (n / 2) * (2 * (n / 2) - 1) = 2 * ((n / 2) * (2 * (n / 2) - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  · rw [h]
    have hmul : (2 * (n / 2) + 1) * (2 * (n / 2) + 1 - 1) =
        2 * ((2 * (n / 2) + 1) * (n / 2)) := by
      simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]

/-- Exact count of unordered pairs (`main.tex:618`): `(edgePairs n).length = n * (n - 1) / 2`. -/
theorem edgePairs_length (n : ℕ) : (edgePairs n).length = n * (n - 1) / 2 := by
  rw [edgePairs, List.length_flatMap]
  simp_rw [length_filterMap_gt]
  have hsum' : ((List.finRange n).map fun u : Fin n ↦ n - 1 - u.val).sum =
      ∑ u : Fin n, (n - 1 - u.val) := by
    rw [← Fin.sum_univ_def]
  rw [hsum']
  have hrange : ∑ u : Fin n, (n - 1 - u.val) = ∑ i ∈ Finset.range n, i := by
    refine Finset.sum_bij (fun (u : Fin n) _ ↦ n - 1 - u.val) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_range.mpr (by omega)
    · intro u₁ _ u₂ _ h
      ext; omega
    · intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      refine ⟨⟨n - 1 - k, by omega⟩, Finset.mem_univ _, ?_⟩
      simp; omega
    · intro _ _; rfl
  rw [hrange]
  have hsum_id : ∀ k : ℕ, ∑ i ∈ Finset.range k, i = k * (k - 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hdiv := two_mul_choose_two k
      have hdiv' := two_mul_choose_two (k + 1)
      have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ k' => simp only [Nat.add_sub_cancel]; ring
      simp only [Nat.add_sub_cancel] at hdiv' ⊢
      omega
  exact hsum_id n

/-- `Fintype` instance for `EdgePair n`. -/
instance instFintypeEdgePair (n : ℕ) : Fintype (EdgePair n) where
  elems := (edgePairs n).toFinset
  complete e := List.mem_toFinset.mpr (mem_edgePairs e)

/-- Exact cardinality of `EdgePair n` (`main.tex:618`): `n * (n - 1) / 2`. -/
theorem card_edgePair (n : ℕ) : Fintype.card (EdgePair n) = n * (n - 1) / 2 := by
  change (edgePairs n).toFinset.card = _
  rw [List.toFinset_card_of_nodup (edgePairs_nodup n), edgePairs_length]

/-- Number of edge pairs in `edgePairs n` incident to a fixed vertex `k : Fin n`. -/
private theorem countP_incident_edgePairs {n : ℕ} (k : Fin n) :
    (edgePairs n).countP (fun e ↦ decide (e.fst = k ∨ e.snd = k)) = n - 1 := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((edgePairs n).filter fun e ↦ decide (e.fst = k ∨ e.snd = k)).Nodup :=
    (edgePairs_nodup n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hbij : ((edgePairs n).filter fun e ↦ decide (e.fst = k ∨ e.snd = k)).toFinset.card =
      (Finset.univ.erase k).card := by
    refine Finset.card_bij (fun e _ ↦ if e.fst = k then e.snd else e.fst) ?_ ?_ ?_
    · intro e he
      simp only [List.mem_toFinset, List.mem_filter, mem_edgePairs, true_and, decide_eq_true_eq]
        at he
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases h1 : e.fst = k
      · simp only [h1, ↓reduceIte]
        exact (ne_of_lt (h1 ▸ e.lt)).symm
      · simp only [h1, ↓reduceIte]
        exact h1
    · intro e₁ he₁ e₂ he₂ heq
      simp only [List.mem_toFinset, List.mem_filter, mem_edgePairs, true_and, decide_eq_true_eq]
        at he₁ he₂
      have hother1 : (if e₁.fst = k then e₁.snd else e₁.fst) ≠ k := by
        split_ifs with h1
        · exact (ne_of_lt (h1 ▸ e₁.lt)).symm
        · exact h1
      have h1_eq : e₁ = EdgePair.ofNe hother1 := by
        symm
        rw [EdgePair.ofNe_eq_iff]
        by_cases h1 : e₁.fst = k
        · have heq' : (if e₁.fst = k then e₁.snd else e₁.fst) = e₁.snd := by simp [h1]
          rw [heq']; exact Or.inr ⟨rfl, h1.symm⟩
        · have heq' : (if e₁.fst = k then e₁.snd else e₁.fst) = e₁.fst := by simp [h1]
          rw [heq']; exact Or.inl ⟨rfl, (he₁.resolve_left h1).symm⟩
      have h2_eq : e₂ = EdgePair.ofNe (heq ▸ hother1) := by
        symm
        rw [EdgePair.ofNe_eq_iff]
        by_cases h2 : e₂.fst = k
        · have heq' : (if e₂.fst = k then e₂.snd else e₂.fst) = e₂.snd := by simp [h2]
          rw [heq']; exact Or.inr ⟨rfl, h2.symm⟩
        · have heq' : (if e₂.fst = k then e₂.snd else e₂.fst) = e₂.fst := by simp [h2]
          rw [heq']; exact Or.inl ⟨rfl, (he₂.resolve_left h2).symm⟩
      rw [h1_eq, h2_eq]
      congr 1
    · intro v hv
      have hvk : v ≠ k := (Finset.mem_erase.mp hv).1
      refine ⟨EdgePair.ofNe hvk, ?_, ?_⟩
      · simp only [List.mem_toFinset, List.mem_filter, mem_edgePairs, true_and, decide_eq_true_eq]
        rcases EdgePair.ofNe_endpoints hvk with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr h2
        · exact Or.inl h1
      · rcases EdgePair.ofNe_endpoints hvk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, hvk]
        · simp [h1, h2]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

/-! ### Graph encoding and decoding (Definition 3.1) -/

/-- Decode a Boolean edge assignment `EdgePair n → Bool` into a `SimpleGraph (Fin n)`. -/
def decodeGraph {n : ℕ} (assign : EdgePair n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, assign (EdgePair.ofNe h) = true
  symm := ⟨fun _ _ ⟨h, ha⟩ ↦ ⟨h.symm, by rwa [EdgePair.ofNe_symm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization of `decodeGraph`. -/
theorem decodeGraph_adj {n : ℕ} (assign : EdgePair n → Bool) (u v : Fin n) :
    (decodeGraph assign).Adj u v ↔ ∃ h : u ≠ v, assign (EdgePair.ofNe h) = true := by
  rfl

/-- On an ordered `EdgePair`, adjacency in `decodeGraph assign` is simply `assign e = true`. -/
@[simp]
theorem decodeGraph_adj_edgePair {n : ℕ} (assign : EdgePair n → Bool) (e : EdgePair n) :
    (decodeGraph assign).Adj e.fst e.snd ↔ assign e = true := by
  rw [decodeGraph_adj]
  constructor
  · rintro ⟨_, h⟩
    simpa [EdgePair.ofNe_mk] using h
  · intro h
    exact ⟨ne_of_lt e.lt, by simpa [EdgePair.ofNe_mk] using h⟩

/-- Two graphs on `Fin n` are equal iff they agree on every `EdgePair n`. -/
theorem simpleGraph_eq_iff_edgePair {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) :
    G₁ = G₂ ↔ ∀ e : EdgePair n, G₁.Adj e.fst e.snd ↔ G₂.Adj e.fst e.snd := by
  constructor
  · rintro rfl _; exact Iff.rfl
  · intro h
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hlt : u < v
      · exact h ⟨u, v, hlt⟩
      · have hvlt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm huv)
        rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := G₂)]
        exact h ⟨v, u, hvlt⟩

/-- **Definition 3.1 (`\label{def:graph-enc}`, `main.tex:616-619`)**: CNF encoding of an
undirected graph `G` on `Fin n` as a conjunction of `n(n - 1)/2` unit literals over
`var : EdgePair n → V`. -/
def encodeGraphCNF {n : ℕ} {V : Type*} (var : EdgePair n → V)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : CNF V :=
  (edgePairs n).map fun e ↦ [(var e, decide (G.Adj e.fst e.snd))]

/-- `encodeGraphCNF` contains exactly `n(n - 1)/2` unit clauses. -/
theorem encodeGraphCNF_length {n : ℕ} {V : Type*} (var : EdgePair n → V)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (encodeGraphCNF var G).length = n * (n - 1) / 2 := by
  simp [encodeGraphCNF, edgePairs_length]

/-- Exact soundness and completeness of Definition 3.1 (`encodeGraphCNF`). -/
theorem eval_encodeGraphCNF_iff {n : ℕ} {V : Type*} (var : EdgePair n → V)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : V → Bool) :
    (encodeGraphCNF var G).eval σ = true ↔ decodeGraph (σ ∘ var) = G := by
  rw [encodeGraphCNF, CNF.eval_map_eq_true_iff, simpleGraph_eq_iff_edgePair]
  constructor
  · intro h e
    have he := h e (mem_edgePairs e)
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff] at he
    rw [decodeGraph_adj_edgePair]
    simp only [Function.comp_apply, he, decide_eq_true_eq]
  · intro h e _
    have he := h e
    rw [decodeGraph_adj_edgePair] at he
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff]
    by_cases hadj : G.Adj e.fst e.snd
    · simpa [Function.comp_apply, hadj] using he
    · simpa [Function.comp_apply, hadj] using he

/-! ### Single-operation CNF encodings (§3.1 Equations (1)–(3) and Appendix A) -/

section SingleOps

variable {V : Type*}

/-- 2-clause CNF encoding of the biconditional `a ↔ b`: `(a ∨ ¬b) ∧ (¬a ∨ b)`. -/
def iffCNF (a b : V) : CNF V :=
  [[(a, true), (b, false)], [(a, false), (b, true)]]

/-- Exact semantics of `iffCNF`. -/
theorem eval_iffCNF_iff (a b : V) (σ : V → Bool) :
    (iffCNF a b).eval σ = true ↔ σ a = σ b := by
  simp only [iffCNF, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ a <;> cases σ b <;> decide

/-- 2-clause CNF encoding of exclusive-or `a ⊕ b`: `(a ∨ b) ∧ (¬a ∨ ¬b)`. -/
def xorCNF (a b : V) : CNF V :=
  [[(a, true), (b, true)], [(a, false), (b, false)]]

/-- Exact semantics of `xorCNF`. -/
theorem eval_xorCNF_iff (a b : V) (σ : V → Bool) :
    (xorCNF a b).eval σ = true ↔ σ a = !σ b := by
  simp only [xorCNF, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ a <;> cases σ b <;> decide

/-- **Appendix A 6-clause CNF formula `g` (`main.tex:938-951`)** encoding
`c ↔ ¬((a ∧ b) ⊕ ¬d)` for `a = x_{uk}`, `b = x_{vk}`, `c = x'_{uv}`, `d = x_{uv}`. -/
def lcAuxCNF (a b c d : V) : CNF V :=
  [ [(a, false), (b, false), (c, true), (d, true)],
    [(a, false), (b, false), (c, false), (d, false)],
    [(a, true), (c, true), (d, false)],
    [(b, true), (c, true), (d, false)],
    [(a, true), (c, false), (d, true)],
    [(b, true), (c, false), (d, true)] ]

/-- Exact equivalence of `lcAuxCNF` with the Boolean formula in Equation (2) (`main.tex:640`):
`x'_{uv} ↔ ¬((x_{uk} ∧ x_{vk}) ⊕ ¬x_{uv})`. -/
theorem eval_lcAuxCNF_iff_eq2 (a b c d : V) (σ : V → Bool) :
    (lcAuxCNF a b c d).eval σ = true ↔ σ c = !(xor (σ a && σ b) (!σ d)) := by
  simp only [lcAuxCNF, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ a <;> cases σ b <;> cases σ c <;> cases σ d <;> decide

/-- Simplified XOR form of `lcAuxCNF`: `σ c = xor (σ a && σ b) (σ d)`. -/
theorem eval_lcAuxCNF_iff (a b c d : V) (σ : V → Bool) :
    (lcAuxCNF a b c d).eval σ = true ↔ σ c = xor (σ a && σ b) (σ d) := by
  rw [eval_lcAuxCNF_iff_eq2]
  cases σ a <;> cases σ b <;> cases σ c <;> cases σ d <;> decide

/-- **Equation (1) & Appendix A (`\label{eq:vd-k}`, `main.tex:624,905`)**: CNF encoding `VD_k^CNF`
of vertex deletion at `k` over all pairs `(u, v) ∈ 𝕌`. -/
def vdCNF {n : ℕ} (xVar x'Var : EdgePair n → V) (k : Fin n) : CNF V :=
  (edgePairs n).flatMap fun e ↦
    if e.fst = k ∨ e.snd = k then [[(x'Var e, false)]]
    else iffCNF (x'Var e) (xVar e)

/-- Exact soundness and completeness of `vdCNF`. -/
theorem eval_vdCNF_iff {n : ℕ} (xVar x'Var : EdgePair n → V) (k : Fin n) (σ : V → Bool) :
    (vdCNF xVar x'Var k).eval σ = true ↔
      decodeGraph (σ ∘ x'Var) = vertexDelete (decodeGraph (σ ∘ xVar)) k := by
  rw [vdCNF, CNF.eval_flatMap_eq_true_iff, simpleGraph_eq_iff_edgePair]
  constructor
  · intro h e
    have he := h e (mem_edgePairs e)
    rw [decodeGraph_adj_edgePair, vertexDelete_adj, decodeGraph_adj_edgePair]
    by_cases hinc : e.fst = k ∨ e.snd = k
    · simp only [hinc, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff] at he
      simp only [Function.comp_apply, he, Bool.false_eq_true, false_iff, not_and]
      intro _ h1 h2
      exact hinc.elim h1 h2
    · simp only [hinc, ↓reduceIte, eval_iffCNF_iff] at he
      push Not at hinc
      simp only [Function.comp_apply, he, hinc.1, hinc.2, ne_eq, not_false_eq_true, and_true]
  · intro h e _
    have he := h e
    rw [decodeGraph_adj_edgePair, vertexDelete_adj, decodeGraph_adj_edgePair] at he
    by_cases hinc : e.fst = k ∨ e.snd = k
    · simp only [hinc, ↓reduceIte]
      have hfalse : σ (x'Var e) = false := by
        cases hval : σ (x'Var e)
        · rfl
        · have ⟨_, h1, h2⟩ := he.mp (by simpa [Function.comp_apply] using hval)
          exact (hinc.elim h1 h2).elim
      simp [hfalse]
    · simp only [hinc, ↓reduceIte, eval_iffCNF_iff]
      push Not at hinc
      simp only [Function.comp_apply, hinc.1, hinc.2, ne_eq, not_false_eq_true, and_true] at he
      cases h1 : σ (x'Var e) <;> cases h2 : σ (xVar e) <;> simp_all

/-- Exact clause count of `vdCNF`: `(n - 1) ^ 2` for `n ≥ 1` (and `0` for `n = 0`). -/
theorem vdCNF_length {n : ℕ} (xVar x'Var : EdgePair n → V) (k : Fin n) :
    (vdCNF xVar x'Var k).length = (n - 1) * (n - 1) := by
  rw [vdCNF, List.length_flatMap]
  have hsum : ∀ (l : List (EdgePair n)),
      (l.map fun e ↦ (if e.fst = k ∨ e.snd = k then [[(x'Var e, false)]]
        else iffCNF (x'Var e) (xVar e)).length).sum +
      l.countP (fun e ↦ decide (e.fst = k ∨ e.snd = k)) = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons]
      by_cases h : e.fst = k ∨ e.snd = k
      · simp only [h, ↓reduceIte, decide_true, List.length_cons, List.length_nil]
        omega
      · have hlen : (iffCNF (x'Var e) (xVar e)).length = 2 := rfl
        simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, hlen]
        omega
  have h1 := hsum (edgePairs n)
  rw [countP_incident_edgePairs k, edgePairs_length, two_mul_choose_two] at h1
  have hmul : n * (n - 1) = (n - 1) * (n - 1) + (n - 1) := by
    cases n with
    | zero => exact Fin.elim0 k
    | succ m => simp [Nat.succ_mul]
  omega

/-- **Equation (2) & Appendix A (`\label{eq:lc-k}`, `main.tex:637,921`)**: CNF encoding `LC_k^CNF`
of local complementation at `k` over all pairs `(u, v) ∈ 𝕌`. -/
def lcCNF {n : ℕ} (xVar x'Var : EdgePair n → V) (k : Fin n) : CNF V :=
  (edgePairs n).flatMap fun e ↦
    if h : e.fst ≠ k ∧ e.snd ≠ k then
      lcAuxCNF (xVar (EdgePair.ofNe h.1)) (xVar (EdgePair.ofNe h.2)) (x'Var e) (xVar e)
    else
      iffCNF (x'Var e) (xVar e)

/-- Exact soundness and completeness of `lcCNF`. -/
theorem eval_lcCNF_iff {n : ℕ} (xVar x'Var : EdgePair n → V) (k : Fin n) (σ : V → Bool) :
    (lcCNF xVar x'Var k).eval σ = true ↔
      decodeGraph (σ ∘ x'Var) = localComp (decodeGraph (σ ∘ xVar)) k := by
  rw [lcCNF, CNF.eval_flatMap_eq_true_iff, simpleGraph_eq_iff_edgePair]
  constructor
  · intro h e
    have he := h e (mem_edgePairs e)
    rw [decodeGraph_adj_edgePair, localComp_adj, decodeGraph_adj_edgePair]
    have hne : e.fst ≠ e.snd := ne_of_lt e.lt
    split_ifs at he with hnotk
    · rw [eval_lcAuxCNF_iff] at he
      have hadj1 : (decodeGraph (σ ∘ xVar)).Adj e.fst k ↔
          σ (xVar (EdgePair.ofNe hnotk.1)) = true := by
        rw [decodeGraph_adj]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hnotk.1, h⟩⟩
      have hadj2 : (decodeGraph (σ ∘ xVar)).Adj e.snd k ↔
          σ (xVar (EdgePair.ofNe hnotk.2)) = true := by
        rw [decodeGraph_adj]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hnotk.2, h⟩⟩
      rw [hadj1, hadj2]
      simp only [Function.comp_apply, he, hne, ne_eq, not_false_eq_true, true_and]
      cases σ (xVar (EdgePair.ofNe hnotk.1)) <;>
        cases σ (xVar (EdgePair.ofNe hnotk.2)) <;>
        cases σ (xVar e) <;> decide
    · rw [eval_iffCNF_iff] at he
      have hor : e.fst = k ∨ e.snd = k := by tauto
      have hno_both : ¬((decodeGraph (σ ∘ xVar)).Adj e.fst k ∧
          (decodeGraph (σ ∘ xVar)).Adj e.snd k) := by
        rintro ⟨h1, h2⟩
        rcases hor with rfl | rfl
        · exact (decodeGraph (σ ∘ xVar)).loopless.irrefl _ h1
        · exact (decodeGraph (σ ∘ xVar)).loopless.irrefl _ h2
      simp only [Function.comp_apply, he, hne, ne_eq, not_false_eq_true, true_and, hno_both,
        not_false_eq_true, iff_true]
  · intro h e _
    have he := h e
    rw [decodeGraph_adj_edgePair, localComp_adj, decodeGraph_adj_edgePair] at he
    have hne : e.fst ≠ e.snd := ne_of_lt e.lt
    split_ifs with hnotk
    · rw [eval_lcAuxCNF_iff]
      have hadj1 : (decodeGraph (σ ∘ xVar)).Adj e.fst k ↔
          σ (xVar (EdgePair.ofNe hnotk.1)) = true := by
        rw [decodeGraph_adj]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hnotk.1, h⟩⟩
      have hadj2 : (decodeGraph (σ ∘ xVar)).Adj e.snd k ↔
          σ (xVar (EdgePair.ofNe hnotk.2)) = true := by
        rw [decodeGraph_adj]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hnotk.2, h⟩⟩
      rw [hadj1, hadj2] at he
      simp only [Function.comp_apply, hne, ne_eq, not_false_eq_true, true_and] at he
      cases h1 : σ (xVar (EdgePair.ofNe hnotk.1)) <;>
        cases h2 : σ (xVar (EdgePair.ofNe hnotk.2)) <;>
        cases h3 : σ (x'Var e) <;>
        cases h4 : σ (xVar e) <;>
        simp [h1, h2, h3, h4] at he ⊢
    · rw [eval_iffCNF_iff]
      have hor : e.fst = k ∨ e.snd = k := by tauto
      have hno_both : ¬((decodeGraph (σ ∘ xVar)).Adj e.fst k ∧
          (decodeGraph (σ ∘ xVar)).Adj e.snd k) := by
        rintro ⟨h1, h2⟩
        rcases hor with rfl | rfl
        · exact (decodeGraph (σ ∘ xVar)).loopless.irrefl _ h1
        · exact (decodeGraph (σ ∘ xVar)).loopless.irrefl _ h2
      simp only [Function.comp_apply, hne, ne_eq, not_false_eq_true, true_and, hno_both,
        not_false_eq_true, iff_true] at he
      cases h1 : σ (x'Var e) <;> cases h2 : σ (xVar e) <;> simp_all

/-- Exact clause count of `lcCNF`: `(n - 1) * (3 * n - 4)` for `n ≥ 1`. -/
theorem lcCNF_length {n : ℕ} (xVar x'Var : EdgePair n → V) (k : Fin n) :
    (lcCNF xVar x'Var k).length = (n - 1) * (3 * n - 4) := by
  rw [lcCNF, List.length_flatMap]
  have hsum : ∀ (l : List (EdgePair n)),
      (l.map fun e ↦ (if h : e.fst ≠ k ∧ e.snd ≠ k then
        lcAuxCNF (xVar (EdgePair.ofNe h.1)) (xVar (EdgePair.ofNe h.2)) (x'Var e) (xVar e)
        else iffCNF (x'Var e) (xVar e)).length).sum +
      4 * l.countP (fun e ↦ decide (e.fst = k ∨ e.snd = k)) = 6 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons]
      split_ifs with h1 h2 h3
      · exfalso; simp only [decide_eq_true_eq] at h2; tauto
      · have hlen : (lcAuxCNF (xVar (EdgePair.ofNe h1.1)) (xVar (EdgePair.ofNe h1.2))
            (x'Var e) (xVar e)).length = 6 := rfl
        rw [hlen]
        omega
      · have hlen : (iffCNF (x'Var e) (xVar e)).length = 2 := rfl
        rw [hlen]
        omega
      · exfalso; simp only [decide_eq_true_eq] at h3; tauto
  have h1 := hsum (edgePairs n)
  rw [countP_incident_edgePairs k, edgePairs_length] at h1
  have h6 : 6 * (n * (n - 1) / 2) = 3 * (n * (n - 1)) := by
    have h2 := two_mul_choose_two n
    omega
  rw [h6] at h1
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    cases m with
    | zero => simp at h1 ⊢; omega
    | succ m' =>
      have hpoly : 3 * ((m' + 1 + 1) * (m' + 1)) =
          (m' + 1) * (3 * (m' + 1 + 1) - 4) + 4 * (m' + 1) := by
        have hsub : 3 * (m' + 1 + 1) - 4 = 3 * m' + 2 := by omega
        rw [hsub]
        ring
      simp only [Nat.add_sub_cancel] at h1 ⊢
      omega

/-- **Equation (3) & Appendix A (`\label{eq:ef-i}`, `main.tex:680,961`)**: CNF encoding `EF_i^CNF`
of flipping edge `target : EdgePair n`. -/
def efCNF {n : ℕ} (xVar x'Var : EdgePair n → V) (target : EdgePair n) : CNF V :=
  (edgePairs n).flatMap fun e ↦
    if e = target then xorCNF (x'Var e) (xVar e)
    else iffCNF (x'Var e) (xVar e)

/-- Exact soundness and completeness of `efCNF`. -/
theorem eval_efCNF_iff {n : ℕ} (xVar x'Var : EdgePair n → V) (target : EdgePair n)
    (σ : V → Bool) :
    (efCNF xVar x'Var target).eval σ = true ↔
      decodeGraph (σ ∘ x'Var) = edgeFlip (decodeGraph (σ ∘ xVar)) target.fst target.snd := by
  rw [efCNF, CNF.eval_flatMap_eq_true_iff, simpleGraph_eq_iff_edgePair]
  have hpair : ∀ e : EdgePair n,
      ((e.fst = target.fst ∧ e.snd = target.snd) ∨ (e.fst = target.snd ∧ e.snd = target.fst)) ↔
        e = target := fun e ↦ by
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact EdgePair.ext h1 h2
      · exfalso
        have := e.lt
        have := target.lt
        omega
    · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
  constructor
  · intro h e
    have he := h e (mem_edgePairs e)
    rw [decodeGraph_adj_edgePair, edgeFlip_adj, decodeGraph_adj_edgePair, hpair e]
    have hne : e.fst ≠ e.snd := ne_of_lt e.lt
    by_cases het : e = target
    · simp only [het, ↓reduceIte, eval_xorCNF_iff] at he
      subst het
      simp only [Function.comp_apply, he, hne, ne_eq, not_false_eq_true, true_and]
      cases σ (xVar e) <;> simp
    · simp only [het, ↓reduceIte, eval_iffCNF_iff] at he
      simp only [Function.comp_apply, he, hne, het, ne_eq, not_false_eq_true, true_and, iff_true]
  · intro h e _
    have he := h e
    rw [decodeGraph_adj_edgePair, edgeFlip_adj, decodeGraph_adj_edgePair, hpair e] at he
    have hne : e.fst ≠ e.snd := ne_of_lt e.lt
    by_cases het : e = target
    · simp only [het, ↓reduceIte, eval_xorCNF_iff]
      subst het
      simp only [Function.comp_apply, hne, ne_eq, not_false_eq_true, true_and] at he
      cases h1 : σ (x'Var e) <;> cases h2 : σ (xVar e) <;> simp_all
    · simp only [het, ↓reduceIte, eval_iffCNF_iff]
      simp only [Function.comp_apply, hne, het, ne_eq, not_false_eq_true, true_and, iff_true] at he
      cases h1 : σ (x'Var e) <;> cases h2 : σ (xVar e) <;> simp_all

/-- Exact clause count of `efCNF`: `n * (n - 1)`. -/
theorem efCNF_length {n : ℕ} (xVar x'Var : EdgePair n → V) (target : EdgePair n) :
    (efCNF xVar x'Var target).length = n * (n - 1) := by
  rw [efCNF, List.length_flatMap]
  have hlen : ∀ e : EdgePair n,
      (if e = target then xorCNF (x'Var e) (xVar e) else iffCNF (x'Var e) (xVar e)).length = 2 := by
    intro e; split_ifs <;> rfl
  simp only [hlen, List.map_const', List.sum_replicate, smul_eq_mul, edgePairs_length]
  rw [mul_comm, two_mul_choose_two]

/-- Identity transition CNF `Id^CNF` (`main.tex:715,1014`). -/
def idCNF {n : ℕ} (xVar x'Var : EdgePair n → V) : CNF V :=
  (edgePairs n).flatMap fun e ↦ iffCNF (x'Var e) (xVar e)

/-- Exact soundness and completeness of `idCNF`. -/
theorem eval_idCNF_iff {n : ℕ} (xVar x'Var : EdgePair n → V) (σ : V → Bool) :
    (idCNF xVar x'Var).eval σ = true ↔
      decodeGraph (σ ∘ x'Var) = decodeGraph (σ ∘ xVar) := by
  rw [idCNF, CNF.eval_flatMap_eq_true_iff, simpleGraph_eq_iff_edgePair]
  constructor
  · intro h e
    have he := h e (mem_edgePairs e)
    rw [eval_iffCNF_iff] at he
    simp [decodeGraph_adj_edgePair, Function.comp_apply, he]
  · intro h e _
    have he := h e
    rw [decodeGraph_adj_edgePair, decodeGraph_adj_edgePair] at he
    rw [eval_iffCNF_iff]
    cases h1 : σ (x'Var e) <;> cases h2 : σ (xVar e) <;> simp_all

/-- Exact clause count of `idCNF`: `n * (n - 1)`. -/
theorem idCNF_length {n : ℕ} (xVar x'Var : EdgePair n → V) :
    (idCNF xVar x'Var).length = n * (n - 1) := by
  rw [idCNF, List.length_flatMap]
  have hlen : ∀ e : EdgePair n, (iffCNF (x'Var e) (xVar e)).length = 2 := fun _ ↦ rfl
  simp only [hlen, List.map_const', List.sum_replicate, smul_eq_mul, edgePairs_length]
  rw [mul_comm, two_mul_choose_two]

end SingleOps

/-! ### Global transition relation `R_global` (Equations (4)–(7), `main.tex:690-731`) -/

/-- Bit width `m = ⌈log₂(max(|V|, |D|) + 1)⌉` (`main.tex:690,716`). -/
def bitWidth (n dLen : ℕ) : ℕ :=
  Nat.clog 2 (max n dLen + 1)

/-- Defining equation for `bitWidth`. -/
theorem bitWidth_eq (n dLen : ℕ) : bitWidth n dLen = Nat.clog 2 (max n dLen + 1) := by
  rfl

/-- `max n dLen < 2 ^ bitWidth n dLen`. -/
theorem max_lt_two_pow_bitWidth (n dLen : ℕ) : max n dLen < 2 ^ bitWidth n dLen := by
  rw [bitWidth_eq]
  have h := Nat.le_pow_clog (by decide : 1 < 2) (max n dLen + 1)
  omega

/-- Allowed edge-flip set in `Fin n × Fin n` extracted from an indexed list
`D : List (EdgePair n)`. -/
def allowedEdgeSet {n : ℕ} (D : List (EdgePair n)) : Set (Fin n × Fin n) :=
  { p | ∃ e ∈ D, p = (e.fst, e.snd) }

/-- Membership characterization for `allowedEdgeSet`. -/
theorem mem_allowedEdgeSet {n : ℕ} (D : List (EdgePair n)) (p : Fin n × Fin n) :
    p ∈ allowedEdgeSet D ↔ ∃ e ∈ D, p = (e.fst, e.snd) := by
  rfl

/-- `allowedEdgeSet [] = ∅`. -/
@[simp]
theorem allowedEdgeSet_nil (n : ℕ) : allowedEdgeSet ([] : List (EdgePair n)) = ∅ := by
  ext p
  simp [mem_allowedEdgeSet]

section GlobalTransition

variable {V : Type*}

/-- **Equation (4) in CNF (`\label{eq:all-lc}`, `main.tex:696,993`)**:
`R_LC^CNF(x, x') = ⋀_{k ∈ V} ((y = k ∧ z = 0) → LC_k^CNF(x, x'))`. -/
def rLCCNF {n m : ℕ} (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V) : CNF V :=
  (List.finRange n).flatMap fun k ↦
    cnfOrClause (cnfNeq yVar k.val ++ cnfNeq zVar 0) (lcCNF xVar x'Var k)

/-- **Equation (5) in CNF (`\label{eq:all-vd}`, `main.tex:702,1000`)**:
`R_VD^CNF(x, x') = ⋀_{k ∈ V} ((y = k ∧ z = 1) → VD_k^CNF(x, x'))`. -/
def rVDCNF {n m : ℕ} (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V) : CNF V :=
  (List.finRange n).flatMap fun k ↦
    cnfOrClause (cnfNeq yVar k.val ++ cnfNeq zVar 1) (vdCNF xVar x'Var k)

/-- **Equation (6) in CNF (`\label{eq:all-ef}`, `main.tex:708,1007`)** (0-indexed to match `C`):
`R_EF^CNF(x, x') = ⋀_{i < |D|} ((y = i ∧ z = 2) → EF_i^CNF(x, x'))`. -/
def rEFCNF {n m : ℕ} (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V)
    (D : List (EdgePair n)) : CNF V :=
  (List.finRange D.length).flatMap fun i ↦
    cnfOrClause (cnfNeq yVar i.val ++ cnfNeq zVar 2) (efCNF xVar x'Var (D.get i))

/-- **Identity transition in CNF (`main.tex:715,1014`)**:
`R_Id^CNF(x, x') = (z = 3) → Id^CNF(x, x')`. -/
def rIdCNF {n : ℕ} (xVar x'Var : EdgePair n → V) (zVar : Fin 2 → V) : CNF V :=
  cnfOrClause (cnfNeq zVar 3) (idCNF xVar x'Var)

/-- **Repaired range constraint `C^CNF` (`main.tex:715,1020-1029`)** encoding
`(y < n ∨ z = 2) ∧ (y < dLen ∨ z ≠ 2)` in CNF using `z = z₀ + 2 z₁` (`z = 2 ↔ ¬z₀ ∧ z₁`). -/
def rangeConstraintCNF {m : ℕ} (n dLen : ℕ) (yVar : Fin m → V) (zVar : Fin 2 → V) : CNF V :=
  let cV : CNF V :=
    if n = 0 then [[(zVar 0, false)], [(zVar 1, true)]]
    else (cnfLeq yVar (n - 1)).flatMap fun c ↦
      [c ++ [(zVar 0, false)], c ++ [(zVar 1, true)]]
  let cD : CNF V :=
    if dLen = 0 then [[(zVar 0, true), (zVar 1, false)]]
    else cnfOrClause [(zVar 0, true), (zVar 1, false)] (cnfLeq yVar (dLen - 1))
  cV ++ cD

/-- **Equation (7) in CNF (`\label{eq:R-global}`, `main.tex:730`)**:
`R_global^CNF = R_LC^CNF ∧ R_VD^CNF ∧ R_EF^CNF ∧ R_Id^CNF ∧ C^CNF`. -/
def rGlobalCNF {n m : ℕ} (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V)
    (D : List (EdgePair n)) : CNF V :=
  rLCCNF xVar x'Var yVar zVar ++
  rVDCNF xVar x'Var yVar zVar ++
  rEFCNF xVar x'Var yVar zVar D ++
  rIdCNF xVar x'Var zVar ++
  rangeConstraintCNF n D.length yVar zVar

private theorem clause_eval_append (σ : V → Bool) (c₁ c₂ : Clause V) :
    (c₁ ++ c₂).eval σ = true ↔ c₁.eval σ = true ∨ c₂.eval σ = true := by
  simp only [Clause.eval_eq_true_iff, List.mem_append]
  constructor
  · rintro ⟨l, h1 | h2, hσ⟩
    · exact Or.inl ⟨l, h1, hσ⟩
    · exact Or.inr ⟨l, h2, hσ⟩
  · rintro (⟨l, h1, hσ⟩ | ⟨l, h2, hσ⟩)
    · exact ⟨l, Or.inl h1, hσ⟩
    · exact ⟨l, Or.inr h2, hσ⟩

private theorem bitsToNat_fin2_eq_two_iff (f : Fin 2 → Bool) :
    bitsToNat f = 2 ↔ f 0 = false ∧ f 1 = true := by
  rw [bitsToNat_succ, bitsToNat_succ, bitsToNat_zero]
  have h1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
  rw [h1]
  cases f 0 <;> cases f 1 <;> simp

/-- Exact semantics of `rangeConstraintCNF`. -/
theorem eval_rangeConstraintCNF_iff {m : ℕ} {n dLen : ℕ} (hm : max n dLen ≤ 2 ^ m)
    (yVar : Fin m → V) (zVar : Fin 2 → V) (σ : V → Bool) :
    (rangeConstraintCNF n dLen yVar zVar).eval σ = true ↔
      (bitsToNat (σ ∘ yVar) < n ∨ bitsToNat (σ ∘ zVar) = 2) ∧
      (bitsToNat (σ ∘ yVar) < dLen ∨ bitsToNat (σ ∘ zVar) ≠ 2) := by
  have hz2 : bitsToNat (σ ∘ zVar) = 2 ↔ σ (zVar 0) = false ∧ σ (zVar 1) = true :=
    bitsToNat_fin2_eq_two_iff (σ ∘ zVar)
  simp only [rangeConstraintCNF, CNF.eval_append, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · cases n with
    | zero =>
      simp only [↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff,
        Nat.not_lt_zero, false_or, hz2]
    | succ n' =>
      have hlt : n' < 2 ^ m := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, CNF.eval_flatMap_eq_true_iff,
        CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true]
      have hiff : (∀ c ∈ cnfLeq yVar n', (c ++ [(zVar 0, false)]).eval σ = true ∧
          (c ++ [(zVar 1, true)]).eval σ = true) ↔
          (cnfLeq yVar n').eval σ = true ∨ (σ (zVar 0) = false ∧ σ (zVar 1) = true) := by
        rw [CNF.eval_eq_true_iff]
        have hstep : ∀ c : Clause V,
            ((c ++ [(zVar 0, false)]).eval σ = true ∧ (c ++ [(zVar 1, true)]).eval σ = true) ↔
              (c.eval σ = true ∨ (σ (zVar 0) = false ∧ σ (zVar 1) = true)) := fun c ↦ by
          rw [clause_eval_append, clause_eval_append]
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff]
          tauto
        simp_rw [hstep]
        by_cases hz : σ (zVar 0) = false ∧ σ (zVar 1) = true
        · simp [hz]
        · simp [hz]
      rw [hiff, eval_cnfLeq_iff yVar hlt, hz2, Nat.lt_succ_iff]
  · cases dLen with
    | zero =>
      simp only [↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Literal.eval_eq_true_iff,
        Nat.not_lt_zero, false_or, ne_eq, hz2]
      cases σ (zVar 0) <;> cases σ (zVar 1) <;> simp
    | succ d' =>
      have hlt : d' < 2 ^ m := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_cnfOrClause_iff,
        eval_cnfLeq_iff yVar hlt, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
        Bool.or_eq_true, Literal.eval_eq_true_iff, ne_eq, hz2, Nat.lt_succ_iff]
      cases σ (zVar 0) <;> cases σ (zVar 1) <;> simp [or_comm]

/-- Exact semantics of `rLCCNF`. -/
theorem eval_rLCCNF_iff {n m : ℕ} (hn : n ≤ 2 ^ m)
    (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V) (σ : V → Bool) :
    (rLCCNF xVar x'Var yVar zVar).eval σ = true ↔
      ∀ k : Fin n, bitsToNat (σ ∘ yVar) = k.val → bitsToNat (σ ∘ zVar) = 0 →
        decodeGraph (σ ∘ x'Var) = localComp (decodeGraph (σ ∘ xVar)) k := by
  simp only [rLCCNF, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies,
    eval_cnfOrClause_iff, clause_eval_append, eval_lcCNF_iff]
  refine forall_congr' fun k ↦ ?_
  have hk : k.val < 2 ^ m := lt_of_lt_of_le k.isLt hn
  rw [eval_cnfNeq_iff yVar hk, eval_cnfNeq_iff zVar (by decide : 0 < 2 ^ 2)]
  tauto

/-- Exact semantics of `rVDCNF`. -/
theorem eval_rVDCNF_iff {n m : ℕ} (hn : n ≤ 2 ^ m)
    (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V) (σ : V → Bool) :
    (rVDCNF xVar x'Var yVar zVar).eval σ = true ↔
      ∀ k : Fin n, bitsToNat (σ ∘ yVar) = k.val → bitsToNat (σ ∘ zVar) = 1 →
        decodeGraph (σ ∘ x'Var) = vertexDelete (decodeGraph (σ ∘ xVar)) k := by
  simp only [rVDCNF, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies,
    eval_cnfOrClause_iff, clause_eval_append, eval_vdCNF_iff]
  refine forall_congr' fun k ↦ ?_
  have hk : k.val < 2 ^ m := lt_of_lt_of_le k.isLt hn
  rw [eval_cnfNeq_iff yVar hk, eval_cnfNeq_iff zVar (by decide : 1 < 2 ^ 2)]
  tauto

/-- Exact semantics of `rEFCNF`. -/
theorem eval_rEFCNF_iff {n m : ℕ} {D : List (EdgePair n)} (hd : D.length ≤ 2 ^ m)
    (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V) (σ : V → Bool) :
    (rEFCNF xVar x'Var yVar zVar D).eval σ = true ↔
      ∀ i : Fin D.length, bitsToNat (σ ∘ yVar) = i.val → bitsToNat (σ ∘ zVar) = 2 →
        decodeGraph (σ ∘ x'Var) =
          edgeFlip (decodeGraph (σ ∘ xVar)) (D.get i).fst (D.get i).snd := by
  simp only [rEFCNF, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies,
    eval_cnfOrClause_iff, clause_eval_append, eval_efCNF_iff]
  refine forall_congr' fun i ↦ ?_
  have hi : i.val < 2 ^ m := lt_of_lt_of_le i.isLt hd
  rw [eval_cnfNeq_iff yVar hi, eval_cnfNeq_iff zVar (by decide : 2 < 2 ^ 2)]
  tauto

/-- Exact semantics of `rIdCNF`. -/
theorem eval_rIdCNF_iff {n : ℕ} (xVar x'Var : EdgePair n → V) (zVar : Fin 2 → V) (σ : V → Bool) :
    (rIdCNF xVar x'Var zVar).eval σ = true ↔
      bitsToNat (σ ∘ zVar) = 3 → decodeGraph (σ ∘ x'Var) = decodeGraph (σ ∘ xVar) := by
  simp only [rIdCNF, eval_cnfOrClause_iff, eval_idCNF_iff,
    eval_cnfNeq_iff zVar (by decide : 3 < 2 ^ 2)]
  tauto

/-- Exact single-step semantics of `rGlobalCNF`: satisfied iff the selected operation `(z, y)`
is in range and transforms `decodeGraph (σ ∘ xVar)` into `decodeGraph (σ ∘ x'Var)`. -/
theorem eval_rGlobalCNF_iff {n m : ℕ} {D : List (EdgePair n)} (hm : max n D.length ≤ 2 ^ m)
    (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V) (σ : V → Bool) :
    (rGlobalCNF xVar x'Var yVar zVar D).eval σ = true ↔
      let G := decodeGraph (σ ∘ xVar)
      let G' := decodeGraph (σ ∘ x'Var)
      let y := bitsToNat (σ ∘ yVar)
      let z := bitsToNat (σ ∘ zVar)
      (z = 0 ∧ ∃ h : y < n, G' = localComp G ⟨y, h⟩) ∨
      (z = 1 ∧ ∃ h : y < n, G' = vertexDelete G ⟨y, h⟩) ∨
      (z = 2 ∧ ∃ h : y < D.length,
        G' = edgeFlip G (D.get ⟨y, h⟩).fst (D.get ⟨y, h⟩).snd) ∨
      (z = 3 ∧ y < n ∧ G' = G) := by
  simp only [rGlobalCNF, CNF.eval_append, Bool.and_eq_true]
  rw [eval_rangeConstraintCNF_iff hm,
    eval_rLCCNF_iff (le_trans (le_max_left _ _) hm),
    eval_rVDCNF_iff (le_trans (le_max_left _ _) hm),
    eval_rEFCNF_iff (le_trans (le_max_right _ _) hm),
    eval_rIdCNF_iff]
  have hzlt : bitsToNat (σ ∘ zVar) < 4 := by
    have := bitsToNat_lt (σ ∘ zVar)
    omega
  set y := bitsToNat (σ ∘ yVar)
  set z := bitsToNat (σ ∘ zVar)
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hCV, hCD⟩
    have hz_cases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
    rcases hz_cases with hz | hz | hz | hz
    · have hyn : y < n := hCV.resolve_right (by omega)
      exact Or.inl ⟨hz, hyn, h1 ⟨y, hyn⟩ rfl hz⟩
    · have hyn : y < n := hCV.resolve_right (by omega)
      exact Or.inr (Or.inl ⟨hz, hyn, h2 ⟨y, hyn⟩ rfl hz⟩)
    · have hyd : y < D.length := hCD.resolve_right (by omega)
      exact Or.inr (Or.inr (Or.inl ⟨hz, hyd, h3 ⟨y, hyd⟩ rfl hz⟩))
    · have hyn : y < n := hCV.resolve_right (by omega)
      exact Or.inr (Or.inr (Or.inr ⟨hz, hyn, h4 hz⟩))
  · rintro (⟨hz, hyn, heq⟩ | ⟨hz, hyn, heq⟩ | ⟨hz, hyd, heq⟩ | ⟨hz, hyn, heq⟩)
    · refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, Or.inl hyn, Or.inr (by omega)⟩
      · intro k hk _; have : k = ⟨y, hyn⟩ := Fin.ext hk.symm; simpa [this] using heq
      · intro _ _ h; omega
      · intro _ _ h; omega
      · intro h; omega
    · refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, Or.inl hyn, Or.inr (by omega)⟩
      · intro _ _ h; omega
      · intro k hk _; have : k = ⟨y, hyn⟩ := Fin.ext hk.symm; simpa [this] using heq
      · intro _ _ h; omega
      · intro h; omega
    · refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, Or.inr hz, Or.inl hyd⟩
      · intro _ _ h; omega
      · intro _ _ h; omega
      · intro i hi _; have : i = ⟨y, hyd⟩ := Fin.ext hi.symm; simpa [this] using heq
      · intro h; omega
    · refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, Or.inl hyn, Or.inr (by omega)⟩
      · intro _ _ h; omega
      · intro _ _ h; omega
      · intro _ _ h; omega
      · intro _; exact heq

/-! ### Exact CNF clause count and variable count (`main.tex:716`) -/

/-- Exact clause count of `rLCCNF`: `n * (n - 1) * (3 * n - 4)`. -/
theorem rLCCNF_length {n m : ℕ} (xVar x'Var : EdgePair n → V) (yVar : Fin m → V)
    (zVar : Fin 2 → V) :
    (rLCCNF xVar x'Var yVar zVar).length = n * ((n - 1) * (3 * n - 4)) := by
  rw [rLCCNF, List.length_flatMap]
  simp only [cnfOrClause_length, lcCNF_length, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]

/-- Exact clause count of `rVDCNF`: `n * (n - 1) ^ 2`. -/
theorem rVDCNF_length {n m : ℕ} (xVar x'Var : EdgePair n → V) (yVar : Fin m → V)
    (zVar : Fin 2 → V) :
    (rVDCNF xVar x'Var yVar zVar).length = n * ((n - 1) * (n - 1)) := by
  rw [rVDCNF, List.length_flatMap]
  simp only [cnfOrClause_length, vdCNF_length, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]

/-- Exact clause count of `rEFCNF`: `|D| * n * (n - 1)`. -/
theorem rEFCNF_length {n m : ℕ} (xVar x'Var : EdgePair n → V) (yVar : Fin m → V)
    (zVar : Fin 2 → V) (D : List (EdgePair n)) :
    (rEFCNF xVar x'Var yVar zVar D).length = D.length * (n * (n - 1)) := by
  rw [rEFCNF, List.length_flatMap]
  simp only [cnfOrClause_length, efCNF_length, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]

/-- Exact clause count of `rIdCNF`: `n * (n - 1)`. -/
theorem rIdCNF_length {n : ℕ} (xVar x'Var : EdgePair n → V) (zVar : Fin 2 → V) :
    (rIdCNF xVar x'Var zVar).length = n * (n - 1) := by
  rw [rIdCNF, cnfOrClause_length, idCNF_length]

/-- Upper bound on the clause count of `rangeConstraintCNF`: at most `3 * m + 1` (for `n ≥ 1`). -/
theorem rangeConstraintCNF_length_le {m : ℕ} {n dLen : ℕ} (hn : 1 ≤ n)
    (yVar : Fin m → V) (zVar : Fin 2 → V) :
    (rangeConstraintCNF n dLen yVar zVar).length ≤ 3 * m + 1 := by
  simp only [rangeConstraintCNF, List.length_append]
  have h1 : (if n = 0 then [[(zVar 0, false)], [(zVar 1, true)]]
      else (cnfLeq yVar (n - 1)).flatMap fun c ↦
        [c ++ [(zVar 0, false)], c ++ [(zVar 1, true)]]).length ≤ 2 * m := by
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte, List.length_flatMap]
    have hmap : ((cnfLeq yVar (n - 1)).map fun c ↦
        [c ++ [(zVar 0, false)], c ++ [(zVar 1, true)]].length).sum =
        2 * (cnfLeq yVar (n - 1)).length := by
      simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
        smul_eq_mul]
      omega
    rw [hmap]
    have := cnfLeq_length_le yVar (n - 1)
    omega
  have h2 : (if dLen = 0 then [[(zVar 0, true), (zVar 1, false)]]
      else cnfOrClause [(zVar 0, true), (zVar 1, false)]
        (cnfLeq yVar (dLen - 1))).length ≤ m + 1 := by
    by_cases hd : dLen = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte, cnfOrClause_length]
      have := cnfLeq_length_le yVar (dLen - 1)
      omega
  exact le_trans (Nat.add_le_add h1 h2) (by omega)

/-- **Exact clause count of `rGlobalCNF`** (repairing `main.tex:716`): for `n ≥ 1`,
`(rGlobalCNF ...).length = 4 * n ^ 3 - 8 * n ^ 2 + 4 * n + |D| * n * (n - 1) + |C^CNF|`. -/
theorem rGlobalCNF_length_eq {n m : ℕ} (hn : 1 ≤ n)
    (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V)
    (D : List (EdgePair n)) :
    (rGlobalCNF xVar x'Var yVar zVar D).length =
      (4 * n ^ 3 + 4 * n - 8 * n ^ 2) + D.length * (n * (n - 1)) +
        (rangeConstraintCNF n D.length yVar zVar).length := by
  simp only [rGlobalCNF, List.length_append, rLCCNF_length, rVDCNF_length, rEFCNF_length,
    rIdCNF_length]
  have hpoly : n * ((n - 1) * (3 * n - 4)) + n * ((n - 1) * (n - 1)) + n * (n - 1) =
      4 * n ^ 3 + 4 * n - 8 * n ^ 2 := by
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => decide
      | succ k' =>
        have hsub : 3 * (k' + 2) - 4 = 3 * k' + 2 := by omega
        have hsub2 : 4 * (k' + 2) ^ 3 + 4 * (k' + 2) - 8 * (k' + 2) ^ 2 =
            4 * k' ^ 3 + 16 * k' ^ 2 + 20 * k' + 8 := by
          have heq : 4 * (k' + 2) ^ 3 + 4 * (k' + 2) =
              (4 * k' ^ 3 + 16 * k' ^ 2 + 20 * k' + 8) + 8 * (k' + 2) ^ 2 := by ring
          rw [heq, Nat.add_sub_cancel]
        simp only [Nat.add_sub_cancel]
        rw [hsub, hsub2]
        ring
  omega

/-- **Sharp upper bound on the clause count of `rGlobalCNF`** (`main.tex:716` repaired):
for `n ≥ 1`, `(rGlobalCNF ...).length ≤ 4 * n ^ 3 + |D| * n ^ 2 + 3 * m + 1`. -/
theorem rGlobalCNF_length_le {n m : ℕ} (hn : 1 ≤ n)
    (xVar x'Var : EdgePair n → V) (yVar : Fin m → V) (zVar : Fin 2 → V)
    (D : List (EdgePair n)) :
    (rGlobalCNF xVar x'Var yVar zVar D).length ≤ 4 * n ^ 3 + D.length * n ^ 2 + 3 * m + 1 := by
  rw [rGlobalCNF_length_eq hn]
  have hC := rangeConstraintCNF_length_le (dLen := D.length) hn yVar zVar
  have h1 : 4 * n ^ 3 + 4 * n - 8 * n ^ 2 ≤ 4 * n ^ 3 := by
    have : 4 * n ≤ 8 * n ^ 2 := by nlinarith
    omega
  have h2 : D.length * (n * (n - 1)) ≤ D.length * n ^ 2 := by
    apply Nat.mul_le_mul_left
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    simpa [sq] using this
  omega

end GlobalTransition

/-- Variable type of a single transition relation `R_global(x, x')` (`main.tex:716`). -/
inductive StepVar (n m : ℕ) : Type
  | /-- Current graph edge variable `x_{uv}`. -/
    curEdge (e : EdgePair n)
  | /-- Next graph edge variable `x'_{uv}`. -/
    nextEdge (e : EdgePair n)
  | /-- Operation index bit `y_i`. -/
    opArg (i : Fin m)
  | /-- Operation kind bit `z_j`. -/
    opKind (j : Fin 2)
  deriving DecidableEq

/-- Equivalence between `StepVar n m` and a sum of finite index types. -/
def stepVarEquiv (n m : ℕ) :
    StepVar n m ≃ (EdgePair n ⊕ EdgePair n) ⊕ (Fin m ⊕ Fin 2) where
  toFun
    | .curEdge e => Sum.inl (Sum.inl e)
    | .nextEdge e => Sum.inl (Sum.inr e)
    | .opArg i => Sum.inr (Sum.inl i)
    | .opKind j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (Sum.inl e) => .curEdge e
    | Sum.inl (Sum.inr e) => .nextEdge e
    | Sum.inr (Sum.inl i) => .opArg i
    | Sum.inr (Sum.inr j) => .opKind j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (e | e) | (i | j) <;> rfl

/-- `Fintype` instance for `StepVar n m`. -/
instance instFintypeStepVar (n m : ℕ) : Fintype (StepVar n m) :=
  Fintype.ofEquiv _ (stepVarEquiv n m).symm

/-- **Exact variable count of `R_global` (`main.tex:716` repaired)**:
`Fintype.card (StepVar n m) = n * (n - 1) + m + 2` (accounting for the `2` selector bits `z`). -/
theorem card_stepVar (n m : ℕ) : Fintype.card (StepVar n m) = n * (n - 1) + m + 2 := by
  rw [Fintype.card_congr (stepVarEquiv n m)]
  simp only [Fintype.card_sum, card_edgePair, Fintype.card_fin]
  have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    have hcases : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
    rcases hcases with h | h
    · rw [h]
      have hmul : 2 * (n / 2) * (2 * (n / 2) - 1) = 2 * ((n / 2) * (2 * (n / 2) - 1)) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    · rw [h]
      have hmul : (2 * (n / 2) + 1) * (2 * (n / 2) + 1 - 1) =
          2 * ((2 * (n / 2) + 1) * (n / 2)) := by
        simp only [Nat.add_sub_cancel]; ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
  omega


end Papers.arxiv_2309_03593
