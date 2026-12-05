module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2302_09652.GraphDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributed Graph Models and Bit-Level Communication Protocols

This module builds on `GraphDefs.lean` to define the distributed graph and multiparty
communication models of Chun Jiang Zhu, *Communication-Efficient Distributed Graph Clustering and
Sparsification under Duplication Models* (`arXiv:2302.09652`,
`main.tex`):

1. **Distributed graph models** (§1–§2): `DistributedGraph`, `DistributedGraph.unionGraph`,
   `DistributedGraph.IsNonDuplication`, and `DistributedWeightedGraph`.
2. **Multiparty Number-in-Hand blackboard model** (§1): `BlackboardProtocol` and
   `RandomizedBlackboardProtocol` with exact bit-cost (`depth`, `cost`), combinatorial-box
   (`leaf_box`), leaf-count (`card_leavesFinset_le`), and silent-player invariance lemmas.
3. **Multiparty coordinator message-passing model** (§1): `MessagePassingProtocol` and
   `RandomizedMessagePassingProtocol` with per-site private views (`runWithViews`), bit-cost
   (`depth`, `cost`), sequential composition (`bind`), and probability monotonicity lemmas.

## Main definitions

- `DistributedGraph`, `DistributedWeightedGraph`
- `BlackboardProtocol`, `RandomizedBlackboardProtocol`
- `MessagePassingProtocol`, `RandomizedMessagePassingProtocol`
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09652

/-! ### 1. Distributed Graph Models (Duplication and Non-Duplication) -/

/-- A distributed unweighted graph on vertex set `V` observed across `s` remote sites, where site
`i : Fin s` holds the local edge set of `D i`. Edge sets of distinct sites may overlap
(duplication model). -/
abbrev DistributedGraph (s : ℕ) (V : Type*) := Fin s → SimpleGraph V

namespace DistributedGraph

variable {s : ℕ} {V : Type*}

/-- The global union graph `G = (V, ⋃_{i=1}^s E_i)` formed by combining all sites' edge sets. -/
@[expose] def unionGraph (D : DistributedGraph s V) : SimpleGraph V :=
  ⨆ i : Fin s, D i

/-- An edge belongs to the union graph iff at least one site holds it. -/
theorem unionGraph_adj (D : DistributedGraph s V) (u v : V) :
    D.unionGraph.Adj u v ↔ ∃ i : Fin s, (D i).Adj u v := by
  simp [unionGraph]

/-- Each site's local graph is a subgraph of the global union graph. -/
theorem le_unionGraph (D : DistributedGraph s V) (i : Fin s) :
    D i ≤ D.unionGraph :=
  le_iSup D i

/-- The non-duplication condition: distinct sites hold edge-disjoint local graphs. -/
def IsNonDuplication (D : DistributedGraph s V) : Prop :=
  ∀ i j : Fin s, i ≠ j → Disjoint (D i) (D j)

/-- Characterization of the non-duplication condition in terms of edge adjacency. -/
theorem isNonDuplication_iff (D : DistributedGraph s V) :
    D.IsNonDuplication ↔ ∀ i j : Fin s, i ≠ j → ∀ u v : V, (D i).Adj u v → ¬ (D j).Adj u v := by
  constructor
  · intro h i j hij u v hi hj
    have hbot : (D i ⊓ D j).Adj u v := ⟨hi, hj⟩
    rw [disjoint_iff.mp (h i j hij)] at hbot
    exact hbot
  · intro h i j hij
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    exact h i j hij u v

end DistributedGraph

/-- A distributed weighted graph on vertex set `V` observed across `s` sites, with a consistent
symmetric nonnegative loopless weight function `weight` on edges of `V`. -/
@[ext]
structure DistributedWeightedGraph (s : ℕ) (V : Type*) where
  /-- Local edge set held by each site `i : Fin s`. -/
  sites : DistributedGraph s V
  /-- Edge weight function `W(u, v)` shared across duplicated edge copies. -/
  weight : V → V → ℝ
  /-- Edge weights are nonnegative. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Self-loop weights vanish. -/
  weight_self : ∀ v, weight v v = 0

namespace DistributedWeightedGraph

variable {s : ℕ} {V : Type*}

/-- Underlying unweighted union graph of a distributed weighted graph. -/
@[expose] def unionSimpleGraph (D : DistributedWeightedGraph s V) : SimpleGraph V :=
  D.sites.unionGraph

/-- Global weighted graph `G = (V, E, W)` obtained by taking the union of all sites' edges with
weights given by `D.weight` on present edges and `0` on absent edges. -/
noncomputable def toWeightedGraph (D : DistributedWeightedGraph s V) : WeightedGraph V where
  weight u v := by
    classical
    exact if D.unionSimpleGraph.Adj u v then D.weight u v else 0
  weight_nonneg u v := by
    classical
    split_ifs
    · exact D.weight_nonneg u v
    · exact le_rfl
  weight_symm u v := by
    classical
    simp only [D.unionSimpleGraph.adj_comm, D.weight_symm]
  weight_self v := by
    classical
    simp

/-- Evaluation of the global weight function on an edge of the union graph. -/
theorem toWeightedGraph_weight_of_adj (D : DistributedWeightedGraph s V) {u v : V}
    (h : D.unionSimpleGraph.Adj u v) :
    D.toWeightedGraph.weight u v = D.weight u v := by
  classical
  change (if D.unionSimpleGraph.Adj u v then D.weight u v else 0) = D.weight u v
  simp [h]

/-- Evaluation of the global weight function on a non-edge of the union graph. -/
theorem toWeightedGraph_weight_of_not_adj (D : DistributedWeightedGraph s V) {u v : V}
    (h : ¬ D.unionSimpleGraph.Adj u v) :
    D.toWeightedGraph.weight u v = 0 := by
  classical
  change (if D.unionSimpleGraph.Adj u v then D.weight u v else 0) = 0
  simp [h]

/-- Non-duplication condition for a distributed weighted graph. -/
@[expose] def IsNonDuplication (D : DistributedWeightedGraph s V) : Prop :=
  D.sites.IsNonDuplication

end DistributedWeightedGraph

/-! ### 2. Multiparty Blackboard Communication Model -/

/-- A deterministic `s`-party Number-in-Hand blackboard (broadcast) protocol tree with player inputs
`X : Fin s → Type*` and output type `Z`. At each internal node, one player writes a single bit to
the shared blackboard as a function of its local input and the transcript so far (encoded by tree
position). -/
inductive BlackboardProtocol (s : ℕ) (X : Fin s → Type*) (Z : Type*)
  | output (z : Z)
  | speak (player : Fin s) (bit : X player → Bool)
      (onFalse onTrue : BlackboardProtocol s X Z)

namespace BlackboardProtocol

variable {s : ℕ} {X : Fin s → Type*} {Z Z' : Type*}

/-- Execute a blackboard protocol on an `s`-tuple of local inputs. -/
@[expose] def run : BlackboardProtocol s X Z → (∀ i : Fin s, X i) → Z
  | .output z, _ => z
  | .speak i f p₀ p₁, x => if f (x i) then p₁.run x else p₀.run x

/-- Worst-case communication cost (in bits written to the blackboard) of a protocol. -/
@[expose] def depth : BlackboardProtocol s X Z → ℕ
  | .output _ => 0
  | .speak _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- The bit transcript written to the blackboard on input `x`. -/
@[expose] def leaf : BlackboardProtocol s X Z → (∀ i : Fin s, X i) → List Bool
  | .output _, _ => []
  | .speak i f p₀ p₁, x =>
      if f (x i) then true :: p₁.leaf x else false :: p₀.leaf x

/-- The finite set of all transcripts corresponding to leaves of the protocol tree. -/
@[expose] def leavesFinset : BlackboardProtocol s X Z → Finset (List Bool)
  | .output _ => {[]}
  | .speak _ _ p₀ p₁ =>
      (p₀.leavesFinset.image (List.cons false)) ∪ (p₁.leavesFinset.image (List.cons true))

/-- The set of players that write at least one bit during execution on input `x`. -/
@[expose] def speakers : BlackboardProtocol s X Z → (∀ i : Fin s, X i) → Finset (Fin s)
  | .output _, _ => ∅
  | .speak i f p₀ p₁, x =>
      insert i (if f (x i) then p₁.speakers x else p₀.speakers x)

@[simp]
theorem run_output (z : Z) (x : ∀ i, X i) :
    (BlackboardProtocol.output z : BlackboardProtocol s X Z).run x = z := rfl

/-- Executing a `speak` node branches on the speaker's transmitted bit. -/
theorem run_speak (i : Fin s) (f : X i → Bool) (p₀ p₁ : BlackboardProtocol s X Z)
    (x : ∀ j, X j) :
    (BlackboardProtocol.speak i f p₀ p₁).run x = if f (x i) then p₁.run x else p₀.run x := rfl

@[simp]
theorem depth_output (z : Z) :
    (BlackboardProtocol.output z : BlackboardProtocol s X Z).depth = 0 := rfl

/-- Depth of a `speak` node is `max p₀.depth p₁.depth + 1`. -/
theorem depth_speak (i : Fin s) (f : X i → Bool) (p₀ p₁ : BlackboardProtocol s X Z) :
    (BlackboardProtocol.speak i f p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

/-- The transcript produced on any input belongs to `leavesFinset`. -/
theorem leaf_mem_leavesFinset :
    ∀ (p : BlackboardProtocol s X Z) (x : ∀ i, X i), p.leaf x ∈ p.leavesFinset
  | .output _, _ => by simp [leaf, leavesFinset]
  | .speak i f p₀ p₁, x => by
      simp only [leaf, leavesFinset]
      split_ifs
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (leaf_mem_leavesFinset p₁ x))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (leaf_mem_leavesFinset p₀ x))

/-- A blackboard protocol of bit depth `d` has at most `2 ^ d` distinct transcripts. -/
theorem card_leavesFinset_le :
    ∀ (p : BlackboardProtocol s X Z), p.leavesFinset.card ≤ 2 ^ p.depth
  | .output _ => by simp [leavesFinset, depth]
  | .speak _ _ p₀ p₁ => by
      simp only [leavesFinset, depth]
      calc ((p₀.leavesFinset.image (List.cons false)) ∪
              (p₁.leavesFinset.image (List.cons true))).card
          ≤ (p₀.leavesFinset.image (List.cons false)).card +
              (p₁.leavesFinset.image (List.cons true)).card := Finset.card_union_le _ _
        _ ≤ p₀.leavesFinset.card + p₁.leavesFinset.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 ^ p₀.depth + 2 ^ p₁.depth :=
            Nat.add_le_add (card_leavesFinset_le p₀) (card_leavesFinset_le p₁)
        _ ≤ 2 ^ max p₀.depth p₁.depth + 2 ^ max p₀.depth p₁.depth :=
            Nat.add_le_add
              (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
              (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
        _ = 2 ^ (max p₀.depth p₁.depth + 1) := by ring

/-- The output of a protocol is uniquely determined by its transcript. -/
theorem run_eq_of_leaf_eq :
    ∀ (p : BlackboardProtocol s X Z) {x y : ∀ i, X i},
      p.leaf x = p.leaf y → p.run x = p.run y
  | .output _, _, _, _ => rfl
  | .speak i f p₀ p₁, x, y, h => by
      simp only [leaf] at h
      simp only [run]
      cases hx : f (x i) <;> cases hy : f (y i)
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at h ⊢
        exact run_eq_of_leaf_eq p₀ h
      · simp [hx, hy] at h
      · simp [hx, hy] at h
      · simp only [hx, hy, ↓reduceIte, List.cons.injEq, true_and] at h ⊢
        exact run_eq_of_leaf_eq p₁ h

/-- **Combinatorial-box (multiparty rectangle) property**: if two inputs `x` and `y` produce the
same blackboard transcript, then any coordinatewise hybrid `z` with `z i ∈ {x i, y i}` produces
the exact same transcript and output. -/
theorem leaf_box :
    ∀ (p : BlackboardProtocol s X Z) {x y z : ∀ i, X i},
      p.leaf x = p.leaf y →
      (∀ i, z i = x i ∨ z i = y i) →
      p.leaf z = p.leaf x ∧ p.run z = p.run x
  | .output _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .speak i f p₀ p₁, x, y, z, hxy, hz => by
      simp only [leaf] at hxy ⊢
      simp only [run]
      cases hx : f (x i) <;> cases hy : f (y i)
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at hxy ⊢
        have hzi : f (z i) = false := by
          rcases hz i with h | h <;> simp [h, hx, hy]
        simp only [hzi, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
        exact leaf_box p₀ hxy hz
      · simp [hx, hy] at hxy
      · simp [hx, hy] at hxy
      · simp only [hx, hy, ↓reduceIte, List.cons.injEq, true_and] at hxy ⊢
        have hzi : f (z i) = true := by
          rcases hz i with h | h <;> simp [h, hx, hy]
        simp only [hzi, ↓reduceIte, List.cons.injEq, true_and]
        exact leaf_box p₁ hxy hz

/-- At most `p.depth` distinct players speak along any execution of `p`. -/
theorem speakers_card_le_depth :
    ∀ (p : BlackboardProtocol s X Z) (x : ∀ i, X i), (p.speakers x).card ≤ p.depth
  | .output _, _ => by simp [speakers, depth]
  | .speak i f p₀ p₁, x => by
      simp only [speakers, depth]
      split_ifs
      · calc (insert i (p₁.speakers x)).card
            ≤ (p₁.speakers x).card + 1 := Finset.card_insert_le _ _
          _ ≤ p₁.depth + 1 := Nat.add_le_add_right (speakers_card_le_depth p₁ x) 1
          _ ≤ max p₀.depth p₁.depth + 1 := Nat.add_le_add_right (le_max_right _ _) 1
      · calc (insert i (p₀.speakers x)).card
            ≤ (p₀.speakers x).card + 1 := Finset.card_insert_le _ _
          _ ≤ p₀.depth + 1 := Nat.add_le_add_right (speakers_card_le_depth p₀ x) 1
          _ ≤ max p₀.depth p₁.depth + 1 := Nat.add_le_add_right (le_max_left _ _) 1

/-- Changing inputs of players who never speak on `x` leaves the protocol output unchanged. -/
theorem run_eq_of_eq_on_speakers :
    ∀ (p : BlackboardProtocol s X Z) {x y : ∀ i, X i},
      (∀ i ∈ p.speakers x, y i = x i) → p.run y = p.run x
  | .output _, _, _, _ => rfl
  | .speak i f p₀ p₁, x, y, h => by
      have hi : y i = x i := h i (by simp [speakers])
      simp only [run, hi]
      cases hx : f (x i)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine run_eq_of_eq_on_speakers p₀ fun j hj ↦ h j ?_
        simp [speakers, hx, hj]
      · simp only [↓reduceIte]
        refine run_eq_of_eq_on_speakers p₁ fun j hj ↦ h j ?_
        simp [speakers, hx, hj]

/-- Sequential composition of blackboard protocols. -/
@[expose] def bind : BlackboardProtocol s X Z → (Z → BlackboardProtocol s X Z') →
    BlackboardProtocol s X Z'
  | .output z, k => k z
  | .speak i f p₀ p₁, k => .speak i f (p₀.bind k) (p₁.bind k)

/-- Running a sequentially composed protocol runs the first and passes its output to the second. -/
theorem run_bind :
    ∀ (p : BlackboardProtocol s X Z) (k : Z → BlackboardProtocol s X Z') (x : ∀ i, X i),
      (p.bind k).run x = (k (p.run x)).run x
  | .output _, _, _ => rfl
  | .speak i f p₀ p₁, k, x => by
      simp only [bind, run]
      split_ifs <;> exact run_bind _ k x

/-- Communication cost of sequential composition is bounded by the sum of depths. -/
theorem depth_bind_le :
    ∀ (p : BlackboardProtocol s X Z) (k : Z → BlackboardProtocol s X Z') {d : ℕ},
      (∀ z, (k z).depth ≤ d) → (p.bind k).depth ≤ p.depth + d
  | .output z, k, d, hk => by simpa [bind, depth] using hk z
  | .speak i f p₀ p₁, k, d, hk => by
      simp only [bind, depth]
      have h₀ := depth_bind_le p₀ k hk
      have h₁ := depth_bind_le p₁ k hk
      omega

/-- Post-compose the output of a blackboard protocol without additional communication. -/
@[expose] def map (g : Z → Z') (p : BlackboardProtocol s X Z) : BlackboardProtocol s X Z' :=
  p.bind fun z ↦ .output (g z)

/-- Running `p.map g` applies `g` to `p.run`. -/
theorem run_map (g : Z → Z') (p : BlackboardProtocol s X Z) (x : ∀ i, X i) :
    (p.map g).run x = g (p.run x) := by
  simp [map, run_bind]

/-- Post-composition does not increase bit depth. -/
theorem depth_map_le (g : Z → Z') (p : BlackboardProtocol s X Z) :
    (p.map g).depth ≤ p.depth := by
  simpa [map] using depth_bind_le p (fun z ↦ .output (g z)) (d := 0) (fun _ ↦ le_rfl)

/-- Player `i` broadcasts an `m`-bit vector `bits (x i)` to the blackboard and continues with
`cont`. -/
@[expose] def sendBits (i : Fin s) :
    ∀ (m : ℕ), (X i → Fin m → Bool) → ((Fin m → Bool) → BlackboardProtocol s X Z) →
      BlackboardProtocol s X Z
  | 0, _, cont => cont Fin.elim0
  | m + 1, bits, cont =>
      .speak i (fun xi ↦ bits xi 0)
        (sendBits i m (fun xi j ↦ bits xi j.succ) (fun rest ↦ cont (Fin.cons false rest)))
        (sendBits i m (fun xi j ↦ bits xi j.succ) (fun rest ↦ cont (Fin.cons true rest)))

/-- Executing `sendBits` delivers the exact bit vector to the continuation. -/
theorem run_sendBits (i : Fin s) :
    ∀ (m : ℕ) (bits : X i → Fin m → Bool) (cont : (Fin m → Bool) → BlackboardProtocol s X Z)
      (x : ∀ j, X j),
      (sendBits i m bits cont).run x = (cont (bits (x i))).run x
  | 0, bits, cont, x => by
      have h : bits (x i) = Fin.elim0 := by funext j; exact j.elim0
      simp [sendBits, h]
  | m + 1, bits, cont, x => by
      simp only [sendBits, run]
      cases h0 : bits (x i) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [run_sendBits i m]
        congr 2
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [h0]
        · intro k; simp
      · simp only [↓reduceIte]
        rw [run_sendBits i m]
        congr 2
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [h0]
        · intro k; simp

/-- Depth bound for broadcasting `m` bits followed by a continuation of depth at most `d`. -/
theorem depth_sendBits_le (i : Fin s) :
    ∀ (m : ℕ) (bits : X i → Fin m → Bool) (cont : (Fin m → Bool) → BlackboardProtocol s X Z)
      {d : ℕ}, (∀ b, (cont b).depth ≤ d) → (sendBits i m bits cont).depth ≤ m + d
  | 0, _, cont, d, hcont => by simpa [sendBits] using hcont Fin.elim0
  | m + 1, bits, cont, d, hcont => by
      simp only [sendBits, depth]
      have h₀ := depth_sendBits_le i m (fun xi j ↦ bits xi j.succ)
        (fun rest ↦ cont (Fin.cons false rest)) (fun _ ↦ hcont _)
      have h₁ := depth_sendBits_le i m (fun xi j ↦ bits xi j.succ)
        (fun rest ↦ cont (Fin.cons true rest)) (fun _ ↦ hcont _)
      omega

/-- Encode a natural number `< 2 ^ m` in binary as `Fin m → Bool`. -/
@[expose] def natToBits (m : ℕ) (k : ℕ) : Fin m → Bool :=
  fun j ↦ Nat.testBit k j.1

/-- Decode `Fin m → Bool` back to a natural number. -/
@[expose] def bitsToNat : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat (fun j ↦ b j.succ)

/-- Binary decoding inverts `natToBits` for all `k < 2 ^ m`. -/
theorem bitsToNat_natToBits : ∀ (m k : ℕ), k < 2 ^ m → bitsToNat (natToBits m k) = k
  | 0, k, hk => by
      have : k = 0 := by simpa using hk
      simp [bitsToNat, this]
  | m + 1, k, hk => by
      have hdiv : k / 2 < 2 ^ m := by
        rw [pow_succ'] at hk
        omega
      have hrec : bitsToNat (fun j : Fin m ↦ natToBits (m + 1) k j.succ) = k / 2 := by
        have heq : (fun j : Fin m ↦ natToBits (m + 1) k j.succ) = natToBits m (k / 2) := by
          funext j
          simp [natToBits, Nat.testBit_div_two]
        rw [heq]
        exact bitsToNat_natToBits m (k / 2) hdiv
      rw [bitsToNat, hrec]
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
      have hmod : (if decide (k % 2 = 1) = true then 1 else 0) = k % 2 := by
        by_cases h : k % 2 = 1
        · simp [h]
        · simp [h]; omega
      rw [hmod]
      omega

/-- Reindex a blackboard protocol along playerwise input maps. -/
@[expose] def comap {Y : Fin s → Type*} (g : ∀ i, Y i → X i) :
    BlackboardProtocol s X Z → BlackboardProtocol s Y Z
  | .output z => .output z
  | .speak i f p₀ p₁ => .speak i (fun yi ↦ f (g i yi)) (p₀.comap g) (p₁.comap g)

/-- Running a comapped protocol applies `g` coordinatewise before running `p`. -/
theorem run_comap {Y : Fin s → Type*} (g : ∀ i, Y i → X i) :
    ∀ (p : BlackboardProtocol s X Z) (y : ∀ i, Y i),
      (p.comap g).run y = p.run (fun i ↦ g i (y i))
  | .output _, _ => rfl
  | .speak i f p₀ p₁, y => by
      simp only [comap, run]
      split_ifs <;> exact run_comap g _ y

/-- Comapping preserves bit depth exactly. -/
theorem depth_comap {Y : Fin s → Type*} (g : ∀ i, Y i → X i) :
    ∀ (p : BlackboardProtocol s X Z), (p.comap g).depth = p.depth
  | .output _ => rfl
  | .speak _ _ p₀ p₁ => by simp [comap, depth, depth_comap g p₀, depth_comap g p₁]

end BlackboardProtocol

/-- A public-coin randomized `s`-party blackboard protocol, represented as a finite probability
distribution over deterministic blackboard protocols. -/
structure RandomizedBlackboardProtocol (s : ℕ) (X : Fin s → Type*) (Z : Type*) where
  /-- Number of discrete public-coin outcomes. -/
  numCoins : ℕ
  /-- Public-coin probability distribution on `Fin numCoins`. -/
  dist : PMF (Fin numCoins)
  /-- Deterministic blackboard protocol executed for each public-coin outcome. -/
  proto : Fin numCoins → BlackboardProtocol s X Z

namespace RandomizedBlackboardProtocol

variable {s : ℕ} {X : Fin s → Type*} {Z : Type*}

/-- Worst-case communication cost (in bits) across all public-coin outcomes. -/
noncomputable def cost (P : RandomizedBlackboardProtocol s X Z) : ℕ :=
  Finset.univ.sup fun r ↦ (P.proto r).depth

/-- Every public-coin branch has depth at most `P.cost`. -/
theorem depth_le_cost (P : RandomizedBlackboardProtocol s X Z) (r : Fin P.numCoins) :
    (P.proto r).depth ≤ P.cost :=
  Finset.le_sup (f := fun r ↦ (P.proto r).depth) (Finset.mem_univ r)

/-- Worst-case cost is at most `d` iff every coin branch has depth at most `d`. -/
theorem cost_le_iff (P : RandomizedBlackboardProtocol s X Z) (d : ℕ) :
    P.cost ≤ d ↔ ∀ r : Fin P.numCoins, (P.proto r).depth ≤ d := by
  simp [cost]

/-- Probability that `P` on input `x` produces an output satisfying predicate `Q`. -/
noncomputable def probSatisfies (P : RandomizedBlackboardProtocol s X Z)
    (x : ∀ i : Fin s, X i) (Q : Z → Prop) : ℝ := by
  classical
  exact ∑ r : Fin P.numCoins, if Q ((P.proto r).run x) then (P.dist r).toReal else 0

/-- Failure probability `1 - P.probSatisfies x Q` expressed as the sum of coin weights on failing
branches. -/
theorem one_sub_probSatisfies_eq (P : RandomizedBlackboardProtocol s X Z)
    (x : ∀ i, X i) (Q : Z → Prop) :
    1 - P.probSatisfies x Q =
      ∑ r : Fin P.numCoins,
        @ite _ (¬ Q ((P.proto r).run x)) (Classical.propDecidable _) (P.dist r).toReal 0 := by
  classical
  have hsum_one : ∑ r : Fin P.numCoins, (P.dist r).toReal = 1 := by
    have h1 : (∑ r : Fin P.numCoins, P.dist r) = 1 := by
      have hts := P.dist.tsum_coe
      rwa [tsum_eq_sum (s := Finset.univ) fun r hr ↦ absurd (Finset.mem_univ r) hr] at hts
    rw [← ENNReal.toReal_sum fun r _ ↦ P.dist.apply_ne_top r, h1, ENNReal.toReal_one]
  unfold probSatisfies
  have hpart : (∑ r : Fin P.numCoins, if Q ((P.proto r).run x) then (P.dist r).toReal else 0) +
      (∑ r : Fin P.numCoins,
        @ite _ (¬ Q ((P.proto r).run x)) (Classical.propDecidable _) (P.dist r).toReal 0) =
      ∑ r : Fin P.numCoins, (P.dist r).toReal := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hQ : Q ((P.proto r).run x) <;> simp [hQ]
  linarith

/-- Monotonicity of `probSatisfies` with respect to implication of output predicates. -/
theorem probSatisfies_mono (P : RandomizedBlackboardProtocol s X Z)
    (x : ∀ i, X i) {Q₁ Q₂ : Z → Prop} (himp : ∀ z, Q₁ z → Q₂ z) :
    P.probSatisfies x Q₁ ≤ P.probSatisfies x Q₂ := by
  classical
  unfold probSatisfies
  refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases h1 : Q₁ ((P.proto r).run x)
  · simp [h1, himp _ h1]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

/-- Exact sum representation of `probSatisfies`. -/
theorem probSatisfies_eq_sum (P : RandomizedBlackboardProtocol s X Z)
    (x : ∀ i, X i) (Q : Z → Prop) :
    P.probSatisfies x Q =
      ∑ r : Fin P.numCoins,
        @ite _ (Q ((P.proto r).run x)) (Classical.propDecidable _) (P.dist r).toReal 0 := by rfl

/-- Embed a deterministic blackboard protocol as a 1-coin randomized protocol. -/
noncomputable def ofDeterministic (p : BlackboardProtocol s X Z) :
    RandomizedBlackboardProtocol s X Z where
  numCoins := 1
  dist := PMF.pure 0
  proto := fun _ ↦ p

/-- The cost of a deterministic protocol embedded as randomized equals its depth. -/
theorem cost_ofDeterministic (p : BlackboardProtocol s X Z) :
    (ofDeterministic p).cost = p.depth := by
  change (Finset.univ : Finset (Fin 1)).sup (fun _ ↦ p.depth) = p.depth
  simp

/-- A deterministic protocol satisfying `Q` succeeds with probability `1`. -/
theorem probSatisfies_ofDeterministic_eq_one (p : BlackboardProtocol s X Z)
    {x : ∀ i, X i} {Q : Z → Prop} (hQ : Q (p.run x)) :
    (ofDeterministic p).probSatisfies x Q = 1 := by
  classical
  change (∑ r : Fin 1, if Q (p.run x) then (PMF.pure (0 : Fin 1) r).toReal else 0) = 1
  simp [hQ]

/-- Comap a randomized blackboard protocol along local playerwise input maps. -/
def comap {Y : Fin s → Type*} (g : ∀ i, Y i → X i)
    (P : RandomizedBlackboardProtocol s X Z) : RandomizedBlackboardProtocol s Y Z where
  numCoins := P.numCoins
  dist := P.dist
  proto := fun r ↦ (P.proto r).comap g

/-- Comapping preserves randomized communication cost. -/
theorem cost_comap {Y : Fin s → Type*} (g : ∀ i, Y i → X i)
    (P : RandomizedBlackboardProtocol s X Z) :
    (P.comap g).cost = P.cost := by
  change (Finset.univ : Finset (Fin P.numCoins)).sup (fun r ↦ ((P.proto r).comap g).depth) =
    (Finset.univ : Finset (Fin P.numCoins)).sup (fun r ↦ (P.proto r).depth)
  simp [BlackboardProtocol.depth_comap]

/-- Comapping preserves success probability. -/
theorem probSatisfies_comap {Y : Fin s → Type*} (g : ∀ i, Y i → X i)
    (P : RandomizedBlackboardProtocol s X Z) (y : ∀ i, Y i) (Q : Z → Prop) :
    (P.comap g).probSatisfies y Q = P.probSatisfies (fun i ↦ g i (y i)) Q := by
  classical
  change (∑ r : Fin P.numCoins,
      if Q (((P.proto r).comap g).run y) then (P.dist r).toReal else 0) =
    ∑ r : Fin P.numCoins,
      if Q ((P.proto r).run (fun i ↦ g i (y i))) then (P.dist r).toReal else 0
  simp [BlackboardProtocol.run_comap]

/-- Post-compose a randomized blackboard protocol with a deterministic coordinator computation. -/
def map {Z' : Type*} (h : Z → Z') (P : RandomizedBlackboardProtocol s X Z) :
    RandomizedBlackboardProtocol s X Z' where
  numCoins := P.numCoins
  dist := P.dist
  proto := fun r ↦ (P.proto r).map h

/-- Post-composition does not increase randomized communication cost. -/
theorem cost_map_le {Z' : Type*} (h : Z → Z') (P : RandomizedBlackboardProtocol s X Z) :
    (P.map h).cost ≤ P.cost := by
  refine Finset.sup_le fun r _ ↦ ?_
  exact (BlackboardProtocol.depth_map_le h (P.proto r)).trans (P.depth_le_cost r)

/-- Post-composition transforms output predicates via pullback along `h`. -/
theorem probSatisfies_map {Z' : Type*} (h : Z → Z') (P : RandomizedBlackboardProtocol s X Z)
    (x : ∀ i, X i) (Q : Z' → Prop) :
    (P.map h).probSatisfies x Q = P.probSatisfies x (fun z ↦ Q (h z)) := by
  classical
  change (∑ r : Fin P.numCoins,
      if Q (((P.proto r).map h).run x) then (P.dist r).toReal else 0) =
    ∑ r : Fin P.numCoins,
      if Q (h ((P.proto r).run x)) then (P.dist r).toReal else 0
  simp [BlackboardProtocol.run_map]

end RandomizedBlackboardProtocol

/-! ### 3. Multiparty Coordinator Message-Passing Model -/

/-- A deterministic `s`-party coordinator message-passing protocol tree. Each site `i : Fin s`
communicates exclusively with a distinguished coordinator:
- `siteToCoord i bit p₀ p₁`: site `i` sends 1 bit depending only on its input `X i` and the list of
  bits explicitly sent to site `i` by the coordinator so far;
- `coordToSite i msg cont`: the coordinator sends 1 bit `msg` (determined by the coordinator's
  transcript up to this node) to site `i`, appending it to site `i`'s private view.
Every bit in either direction contributes `1` to `depth`. -/
inductive MessagePassingProtocol (s : ℕ) (X : Fin s → Type*) (Z : Type*)
  | output (z : Z)
  | siteToCoord (player : Fin s) (bit : X player → List Bool → Bool)
      (onFalse onTrue : MessagePassingProtocol s X Z)
  | coordToSite (player : Fin s) (msg : Bool)
      (cont : MessagePassingProtocol s X Z)

namespace MessagePassingProtocol

variable {s : ℕ} {X : Fin s → Type*} {Z Z' : Type*}

/-- Execute a message-passing protocol given current per-site views of bits received from the
coordinator. -/
@[expose] def runWithViews :
    MessagePassingProtocol s X Z → (∀ i : Fin s, X i) → (Fin s → List Bool) → Z
  | .output z, _, _ => z
  | .siteToCoord i f p₀ p₁, x, views =>
      if f (x i) (views i) then p₁.runWithViews x views else p₀.runWithViews x views
  | .coordToSite i msg cont, x, views =>
      cont.runWithViews x (fun j ↦ if j = i then views j ++ [msg] else views j)

/-- Execute a message-passing protocol from empty initial views. -/
@[expose] def run (p : MessagePassingProtocol s X Z) (x : ∀ i : Fin s, X i) : Z :=
  p.runWithViews x (fun _ ↦ [])

/-- Executing `run` starts `runWithViews` from empty per-site views. -/
theorem run_eq_runWithViews (p : MessagePassingProtocol s X Z) (x : ∀ i : Fin s, X i) :
    p.run x = p.runWithViews x (fun _ ↦ []) := rfl

/-- Executing an `output` message-passing node returns `z`. -/
theorem runWithViews_output (z : Z) (x : ∀ i, X i) (views : Fin s → List Bool) :
    (MessagePassingProtocol.output z : MessagePassingProtocol s X Z).runWithViews x views = z :=
  rfl

/-- Executing a `siteToCoord` node branches on the site's transmitted bit. -/
theorem runWithViews_siteToCoord (i : Fin s) (f : X i → List Bool → Bool)
    (p₀ p₁ : MessagePassingProtocol s X Z) (x : ∀ j, X j) (views : Fin s → List Bool) :
    (MessagePassingProtocol.siteToCoord i f p₀ p₁).runWithViews x views =
      if f (x i) (views i) then p₁.runWithViews x views else p₀.runWithViews x views := rfl

/-- Executing a `coordToSite` node appends `msg` to site `i`'s view. -/
theorem runWithViews_coordToSite (i : Fin s) (msg : Bool)
    (cont : MessagePassingProtocol s X Z) (x : ∀ j, X j) (views : Fin s → List Bool) :
    (MessagePassingProtocol.coordToSite i msg cont).runWithViews x views =
      cont.runWithViews x (fun j ↦ if j = i then views j ++ [msg] else views j) := rfl

/-- Worst-case total number of bits exchanged between sites and coordinator. -/
@[expose] def depth : MessagePassingProtocol s X Z → ℕ
  | .output _ => 0
  | .siteToCoord _ _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | .coordToSite _ _ cont => cont.depth + 1

/-- Sequential composition of message-passing protocols. -/
@[expose] def bind : MessagePassingProtocol s X Z → (Z → MessagePassingProtocol s X Z') →
    MessagePassingProtocol s X Z'
  | .output z, k => k z
  | .siteToCoord i f p₀ p₁, k => .siteToCoord i f (p₀.bind k) (p₁.bind k)
  | .coordToSite i msg cont, k => .coordToSite i msg (cont.bind k)

/-- The per-site views after executing `p` starting from initial `views`. -/
@[expose] def finalViews :
    MessagePassingProtocol s X Z → (∀ i : Fin s, X i) → (Fin s → List Bool) → (Fin s → List Bool)
  | .output _, _, views => views
  | .siteToCoord i f p₀ p₁, x, views =>
      if f (x i) (views i) then p₁.finalViews x views else p₀.finalViews x views
  | .coordToSite i msg cont, x, views =>
      cont.finalViews x (fun j ↦ if j = i then views j ++ [msg] else views j)

/-- An `output` node leaves per-site views unchanged. -/
theorem finalViews_output (z : Z) (x : ∀ i, X i) (views : Fin s → List Bool) :
    (MessagePassingProtocol.output z : MessagePassingProtocol s X Z).finalViews x views = views :=
  rfl

/-- `finalViews` of a `siteToCoord` node branches on the site's transmitted bit. -/
theorem finalViews_siteToCoord (i : Fin s) (f : X i → List Bool → Bool)
    (p₀ p₁ : MessagePassingProtocol s X Z) (x : ∀ j, X j) (views : Fin s → List Bool) :
    (MessagePassingProtocol.siteToCoord i f p₀ p₁).finalViews x views =
      if f (x i) (views i) then p₁.finalViews x views else p₀.finalViews x views := rfl

/-- `finalViews` of a `coordToSite` node appends `msg` to site `i`'s view. -/
theorem finalViews_coordToSite (i : Fin s) (msg : Bool)
    (cont : MessagePassingProtocol s X Z) (x : ∀ j, X j) (views : Fin s → List Bool) :
    (MessagePassingProtocol.coordToSite i msg cont).finalViews x views =
      cont.finalViews x (fun j ↦ if j = i then views j ++ [msg] else views j) := rfl

/-- Final views after sequentially composing `p` with `k`. -/
theorem finalViews_bind :
    ∀ (p : MessagePassingProtocol s X Z) (k : Z → MessagePassingProtocol s X Z')
      (x : ∀ i, X i) (views : Fin s → List Bool),
      (p.bind k).finalViews x views =
        (k (p.runWithViews x views)).finalViews x (p.finalViews x views)
  | .output _, _, _, _ => rfl
  | .siteToCoord i f p₀ p₁, k, x, views => by
      simp only [bind, runWithViews, finalViews]
      split_ifs <;> exact finalViews_bind _ k x views
  | .coordToSite i msg cont, k, x, views => by
      simp only [bind, runWithViews, finalViews]
      exact finalViews_bind cont k x _

/-- Running a sequentially composed message-passing protocol threads the updated site views. -/
theorem runWithViews_bind :
    ∀ (p : MessagePassingProtocol s X Z) (k : Z → MessagePassingProtocol s X Z')
      (x : ∀ i, X i) (views : Fin s → List Bool),
      (p.bind k).runWithViews x views =
        (k (p.runWithViews x views)).runWithViews x (p.finalViews x views)
  | .output _, _, _, _ => rfl
  | .siteToCoord i f p₀ p₁, k, x, views => by
      simp only [bind, runWithViews, finalViews]
      split_ifs <;> exact runWithViews_bind _ k x views
  | .coordToSite i msg cont, k, x, views => by
      simp only [bind, runWithViews, finalViews]
      exact runWithViews_bind cont k x _

/-- Depth bound for sequentially composed message-passing protocols. -/
theorem depth_bind_le :
    ∀ (p : MessagePassingProtocol s X Z) (k : Z → MessagePassingProtocol s X Z') {d : ℕ},
      (∀ z, (k z).depth ≤ d) → (p.bind k).depth ≤ p.depth + d
  | .output z, k, d, hk => by simpa [bind, depth] using hk z
  | .siteToCoord _ _ p₀ p₁, k, d, hk => by
      simp only [bind, depth]
      have h₀ := depth_bind_le p₀ k hk
      have h₁ := depth_bind_le p₁ k hk
      omega
  | .coordToSite _ _ cont, k, d, hk => by
      simp only [bind, depth]
      have h := depth_bind_le cont k hk
      omega

/-- Site `i` sends `m` bits (computed from its local input and private view) to the coordinator. -/
@[expose] def siteSendBits (i : Fin s) :
    ∀ (m : ℕ), (X i → List Bool → Fin m → Bool) →
      ((Fin m → Bool) → MessagePassingProtocol s X Z) → MessagePassingProtocol s X Z
  | 0, _, cont => cont Fin.elim0
  | m + 1, bits, cont =>
      .siteToCoord i (fun xi vi ↦ bits xi vi 0)
        (siteSendBits i m (fun xi vi j ↦ bits xi vi j.succ) (fun rest ↦ cont (Fin.cons false rest)))
        (siteSendBits i m (fun xi vi j ↦ bits xi vi j.succ) (fun rest ↦ cont (Fin.cons true rest)))

/-- Executing `siteSendBits` delivers the exact bit vector to the coordinator continuation without
altering any site's view. -/
theorem runWithViews_siteSendBits (i : Fin s) :
    ∀ (m : ℕ) (bits : X i → List Bool → Fin m → Bool)
      (cont : (Fin m → Bool) → MessagePassingProtocol s X Z)
      (x : ∀ j, X j) (views : Fin s → List Bool),
      (siteSendBits i m bits cont).runWithViews x views =
        (cont (bits (x i) (views i))).runWithViews x views
  | 0, bits, cont, x, views => by
      have h : bits (x i) (views i) = Fin.elim0 := by funext j; exact j.elim0
      simp [siteSendBits, h]
  | m + 1, bits, cont, x, views => by
      simp only [siteSendBits, runWithViews]
      cases h0 : bits (x i) (views i) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [runWithViews_siteSendBits i m]
        congr 2
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [h0]
        · intro k; simp
      · simp only [↓reduceIte]
        rw [runWithViews_siteSendBits i m]
        congr 2
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [h0]
        · intro k; simp

/-- Executing `siteSendBits` does not modify any site's private view. -/
theorem finalViews_siteSendBits (i : Fin s) :
    ∀ (m : ℕ) (bits : X i → List Bool → Fin m → Bool)
      (cont : (Fin m → Bool) → MessagePassingProtocol s X Z)
      (x : ∀ j, X j) (views : Fin s → List Bool),
      (siteSendBits i m bits cont).finalViews x views =
        (cont (bits (x i) (views i))).finalViews x views
  | 0, bits, cont, x, views => by
      have h : bits (x i) (views i) = Fin.elim0 := by funext j; exact j.elim0
      simp [siteSendBits, h]
  | m + 1, bits, cont, x, views => by
      simp only [siteSendBits, finalViews]
      cases h0 : bits (x i) (views i) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [finalViews_siteSendBits i m]
        congr 2
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [h0]
        · intro k; simp
      · simp only [↓reduceIte]
        rw [finalViews_siteSendBits i m]
        congr 2
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [h0]
        · intro k; simp

/-- Depth bound for `siteSendBits`. -/
theorem depth_siteSendBits_le (i : Fin s) :
    ∀ (m : ℕ) (bits : X i → List Bool → Fin m → Bool)
      (cont : (Fin m → Bool) → MessagePassingProtocol s X Z) {d : ℕ},
      (∀ b, (cont b).depth ≤ d) → (siteSendBits i m bits cont).depth ≤ m + d
  | 0, _, cont, d, hcont => by simpa [siteSendBits] using hcont Fin.elim0
  | m + 1, bits, cont, d, hcont => by
      simp only [siteSendBits, depth]
      have h₀ := depth_siteSendBits_le i m (fun xi vi j ↦ bits xi vi j.succ)
        (fun rest ↦ cont (Fin.cons false rest)) (fun _ ↦ hcont _)
      have h₁ := depth_siteSendBits_le i m (fun xi vi j ↦ bits xi vi j.succ)
        (fun rest ↦ cont (Fin.cons true rest)) (fun _ ↦ hcont _)
      omega

/-- The coordinator sends a list of bits `msgs` to site `i` and continues with `cont`. -/
@[expose] def coordSendList (i : Fin s) :
    List Bool → MessagePassingProtocol s X Z → MessagePassingProtocol s X Z
  | [], cont => cont
  | b :: bs, cont => .coordToSite i b (coordSendList i bs cont)

/-- Executing `coordSendList` appends `msgs` to site `i`'s view and leaves all other views
unchanged. -/
theorem runWithViews_coordSendList (i : Fin s) :
    ∀ (msgs : List Bool) (cont : MessagePassingProtocol s X Z)
      (x : ∀ j, X j) (views : Fin s → List Bool),
      (coordSendList i msgs cont).runWithViews x views =
        cont.runWithViews x (fun j ↦ if j = i then views j ++ msgs else views j)
  | [], cont, x, views => by
      simp [coordSendList]
  | b :: bs, cont, x, views => by
      simp only [coordSendList, runWithViews]
      rw [runWithViews_coordSendList i bs cont x]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj, List.append_assoc]

/-- Final views after `coordSendList` append `msgs` to site `i`'s view before running `cont`. -/
theorem finalViews_coordSendList (i : Fin s) :
    ∀ (msgs : List Bool) (cont : MessagePassingProtocol s X Z)
      (x : ∀ j, X j) (views : Fin s → List Bool),
      (coordSendList i msgs cont).finalViews x views =
        cont.finalViews x (fun j ↦ if j = i then views j ++ msgs else views j)
  | [], cont, x, views => by
      simp [coordSendList]
  | b :: bs, cont, x, views => by
      simp only [coordSendList, finalViews]
      rw [finalViews_coordSendList i bs cont x]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj, List.append_assoc]

/-- Depth of `coordSendList` equals `msgs.length + cont.depth`. -/
theorem depth_coordSendList (i : Fin s) :
    ∀ (msgs : List Bool) (cont : MessagePassingProtocol s X Z),
      (coordSendList i msgs cont).depth = msgs.length + cont.depth
  | [], _ => by simp [coordSendList]
  | b :: bs, cont => by
      simp [coordSendList, depth, depth_coordSendList i bs cont]
      omega

/-- Post-compose the coordinator's final output without extra communication. -/
@[expose] def map (g : Z → Z') (p : MessagePassingProtocol s X Z) :
    MessagePassingProtocol s X Z' :=
  p.bind fun z ↦ .output (g z)

/-- Executing `p.map g` with views applies `g` to `p.runWithViews`. -/
theorem runWithViews_map (g : Z → Z') (p : MessagePassingProtocol s X Z) (x : ∀ i, X i)
    (views : Fin s → List Bool) :
    (p.map g).runWithViews x views = g (p.runWithViews x views) := by
  simp [map, runWithViews_bind, runWithViews]

/-- Post-composition does not change `finalViews`. -/
theorem finalViews_map (g : Z → Z') (p : MessagePassingProtocol s X Z) (x : ∀ i, X i)
    (views : Fin s → List Bool) :
    (p.map g).finalViews x views = p.finalViews x views := by
  simp [map, finalViews_bind, finalViews]

/-- Executing `p.map g` applies `g` to `p.run`. -/
theorem run_map (g : Z → Z') (p : MessagePassingProtocol s X Z) (x : ∀ i, X i) :
    (p.map g).run x = g (p.run x) := by
  simp [map, run, runWithViews_bind, runWithViews]

/-- Post-composition does not increase message-passing depth. -/
theorem depth_map_le (g : Z → Z') (p : MessagePassingProtocol s X Z) :
    (p.map g).depth ≤ p.depth := by
  simpa [map] using depth_bind_le p (fun z ↦ .output (g z)) (d := 0) (fun _ ↦ le_rfl)

end MessagePassingProtocol

/-- A public-coin randomized `s`-party coordinator message-passing protocol. -/
structure RandomizedMessagePassingProtocol (s : ℕ) (X : Fin s → Type*) (Z : Type*) where
  /-- Number of discrete public-coin outcomes. -/
  numCoins : ℕ
  /-- Public-coin probability distribution on `Fin numCoins`. -/
  dist : PMF (Fin numCoins)
  /-- Deterministic message-passing protocol executed for each coin outcome. -/
  proto : Fin numCoins → MessagePassingProtocol s X Z

namespace RandomizedMessagePassingProtocol

variable {s : ℕ} {X : Fin s → Type*} {Z : Type*}

/-- Worst-case communication cost (in bits) across all public-coin outcomes. -/
noncomputable def cost (P : RandomizedMessagePassingProtocol s X Z) : ℕ :=
  Finset.univ.sup fun r ↦ (P.proto r).depth

/-- Every public-coin branch has depth at most `P.cost`. -/
theorem depth_le_cost (P : RandomizedMessagePassingProtocol s X Z) (r : Fin P.numCoins) :
    (P.proto r).depth ≤ P.cost :=
  Finset.le_sup (f := fun r ↦ (P.proto r).depth) (Finset.mem_univ r)

/-- Worst-case cost is at most `d` iff every coin branch has depth at most `d`. -/
theorem cost_le_iff (P : RandomizedMessagePassingProtocol s X Z) (d : ℕ) :
    P.cost ≤ d ↔ ∀ r : Fin P.numCoins, (P.proto r).depth ≤ d := by
  simp [cost]

/-- Probability that `P` on input `x` produces an output satisfying predicate `Q`. -/
noncomputable def probSatisfies (P : RandomizedMessagePassingProtocol s X Z)
    (x : ∀ i : Fin s, X i) (Q : Z → Prop) : ℝ := by
  classical
  exact ∑ r : Fin P.numCoins, if Q ((P.proto r).run x) then (P.dist r).toReal else 0

/-- Failure probability `1 - P.probSatisfies x Q` expressed as the sum of coin weights on failing
branches. -/
theorem one_sub_probSatisfies_eq (P : RandomizedMessagePassingProtocol s X Z)
    (x : ∀ i, X i) (Q : Z → Prop) :
    1 - P.probSatisfies x Q =
      ∑ r : Fin P.numCoins,
        @ite _ (¬ Q ((P.proto r).run x)) (Classical.propDecidable _) (P.dist r).toReal 0 := by
  classical
  have hsum_one : ∑ r : Fin P.numCoins, (P.dist r).toReal = 1 := by
    have h1 : (∑ r : Fin P.numCoins, P.dist r) = 1 := by
      have hts := P.dist.tsum_coe
      rwa [tsum_eq_sum (s := Finset.univ) fun r hr ↦ absurd (Finset.mem_univ r) hr] at hts
    rw [← ENNReal.toReal_sum fun r _ ↦ P.dist.apply_ne_top r, h1, ENNReal.toReal_one]
  unfold probSatisfies
  have hpart : (∑ r : Fin P.numCoins, if Q ((P.proto r).run x) then (P.dist r).toReal else 0) +
      (∑ r : Fin P.numCoins,
        @ite _ (¬ Q ((P.proto r).run x)) (Classical.propDecidable _) (P.dist r).toReal 0) =
      ∑ r : Fin P.numCoins, (P.dist r).toReal := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hQ : Q ((P.proto r).run x) <;> simp [hQ]
  linarith

/-- Monotonicity of `probSatisfies` with respect to implication of output predicates. -/
theorem probSatisfies_mono (P : RandomizedMessagePassingProtocol s X Z)
    (x : ∀ i, X i) {Q₁ Q₂ : Z → Prop} (himp : ∀ z, Q₁ z → Q₂ z) :
    P.probSatisfies x Q₁ ≤ P.probSatisfies x Q₂ := by
  classical
  unfold probSatisfies
  refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases h1 : Q₁ ((P.proto r).run x)
  · simp [h1, himp _ h1]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

/-- Exact sum representation of `probSatisfies`. -/
theorem probSatisfies_eq_sum (P : RandomizedMessagePassingProtocol s X Z)
    (x : ∀ i, X i) (Q : Z → Prop) :
    P.probSatisfies x Q =
      ∑ r : Fin P.numCoins,
        @ite _ (Q ((P.proto r).run x)) (Classical.propDecidable _) (P.dist r).toReal 0 := by rfl

/-- Embed a deterministic message-passing protocol as a 1-coin randomized protocol. -/
noncomputable def ofDeterministic (p : MessagePassingProtocol s X Z) :
    RandomizedMessagePassingProtocol s X Z where
  numCoins := 1
  dist := PMF.pure 0
  proto := fun _ ↦ p

/-- Post-compose the coordinator's output without extra communication. -/
def map {Z' : Type*} (h : Z → Z') (P : RandomizedMessagePassingProtocol s X Z) :
    RandomizedMessagePassingProtocol s X Z' where
  numCoins := P.numCoins
  dist := P.dist
  proto := fun r ↦ (P.proto r).map h

/-- Post-composition does not increase message-passing cost. -/
theorem cost_map_le {Z' : Type*} (h : Z → Z') (P : RandomizedMessagePassingProtocol s X Z) :
    (P.map h).cost ≤ P.cost := by
  refine Finset.sup_le fun r _ ↦ ?_
  exact (MessagePassingProtocol.depth_map_le h (P.proto r)).trans (P.depth_le_cost r)

/-- Post-composition transforms output predicates via pullback along `h`. -/
theorem probSatisfies_map {Z' : Type*} (h : Z → Z') (P : RandomizedMessagePassingProtocol s X Z)
    (x : ∀ i, X i) (Q : Z' → Prop) :
    (P.map h).probSatisfies x Q = P.probSatisfies x (fun z ↦ Q (h z)) := by
  classical
  change (∑ r : Fin P.numCoins,
      if Q (((P.proto r).map h).run x) then (P.dist r).toReal else 0) =
    ∑ r : Fin P.numCoins,
      if Q (h ((P.proto r).run x)) then (P.dist r).toReal else 0
  simp [MessagePassingProtocol.run_map]

end RandomizedMessagePassingProtocol

end Papers.arxiv_2302_09652
