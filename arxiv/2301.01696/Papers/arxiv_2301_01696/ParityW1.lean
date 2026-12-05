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

public import Papers.arxiv_2301_01696.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# `⊕W[1]` Containment of `⊕Sub(ℋ)`

This file proves that for every graph class `ℋ`, the parameterised modular subgraph counting
problem `⊕Sub(ℋ)` reduces to `⊕Clique` via a non-adaptive XOR parameterised Turing reduction
(`paritySub_fptQueryList_parityClique`, `paritySub_in_parityW1`).

The construction uses an exact order-preserving `k`-partite clique expansion: for a pattern `H`
with `k` distinct vertices and host `G` with `n` distinct vertices, every subgraph copy `S` of `H`
in `G` has a unique strictly increasing vertex enumeration `ι : Fin k ↪o Fin n` and induces a
unique simple graph `M` on `Fin k` isomorphic to `H`. Enumerating all distinct adjacency matrices
`M` isomorphic to `H` via `permsBounded k pad` and `dedupFirst` gives
`#Sub(H → G) = ∑ M, #Clique_k(cliqueExpansion H G M)`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Bounded Permutation Enumeration -/

section Permutations

/-- Insert `x` at every position `0, …, xs.length` of `xs`. -/
@[expose]
def insertEverywhere (x : ℕ) (xs : List ℕ) : List (List ℕ) :=
  (List.range (xs.length + 1)).map fun i => xs.take i ++ [x] ++ xs.drop i

theorem length_insertEverywhere (x : ℕ) (xs : List ℕ) :
    (insertEverywhere x xs).length = xs.length + 1 := by
  simp [insertEverywhere]

theorem mem_insertEverywhere_iff {x : ℕ} {xs p : List ℕ} :
    p ∈ insertEverywhere x xs ↔ ∃ i ≤ xs.length, p = xs.take i ++ [x] ++ xs.drop i := by
  simp only [insertEverywhere, List.mem_map, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem perm_of_mem_insertEverywhere {x : ℕ} {xs p : List ℕ} (hp : p ∈ insertEverywhere x xs) :
    p.Perm (x :: xs) := by
  rcases mem_insertEverywhere_iff.mp hp with ⟨i, _, rfl⟩
  have hmid : (xs.take i ++ [x] ++ xs.drop i).Perm (x :: (xs.take i ++ xs.drop i)) := by
    simpa [List.append_assoc] using List.perm_middle (l₁ := xs.take i) (l₂ := xs.drop i) (a := x)
  simpa [List.take_append_drop] using hmid

theorem exists_mem_insertEverywhere_of_perm {x : ℕ} {xs p : List ℕ} (hp : p.Perm (x :: xs)) :
    ∃ ys : List ℕ, ys.Perm xs ∧ p ∈ insertEverywhere x ys := by
  have hx : x ∈ p := hp.mem_iff.mpr List.mem_cons_self
  rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
  refine ⟨l₁ ++ l₂, ?_, ?_⟩
  · have hmid : (l₁ ++ x :: l₂).Perm (x :: (l₁ ++ l₂)) := List.perm_middle
    exact (List.perm_cons x).mp (hmid.symm.trans hp)
  · rw [mem_insertEverywhere_iff]
    refine ⟨l₁.length, by simp, ?_⟩
    simp

/-- All permutations of `List.range k`, truncated at each step to length at most `pad`. -/
@[expose]
def permsBounded (k pad : ℕ) : List (List ℕ) :=
  (List.range k).foldl
    (fun acc x => (acc.flatMap fun p => insertEverywhere x p).take pad)
    [[]]

theorem permsBounded_step_props (k pad : ℕ) :
    ∀ p ∈ permsBounded k pad, p.length = k ∧ ∀ y ∈ p, y < k := by
  have hgen : ∀ (m : ℕ),
      ∀ p ∈ (List.range m).foldl
        (fun acc x => (acc.flatMap fun p => insertEverywhere x p).take pad) [[]],
      p.length = m ∧ ∀ y ∈ p, y < m := by
    intro m
    induction m with
    | zero =>
      intro p hp
      simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, fun _ h => absurd h (List.not_mem_nil)⟩
    | succ m ih =>
      intro p hp
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hp
      have hp' := List.mem_of_mem_take hp
      rw [List.mem_flatMap] at hp'
      rcases hp' with ⟨q, hq, hins⟩
      rcases ih q hq with ⟨hqlen, hqlt⟩
      have hperm := perm_of_mem_insertEverywhere hins
      refine ⟨by rw [hperm.length_eq, List.length_cons, hqlen], fun y hy => ?_⟩
      rw [hperm.mem_iff, List.mem_cons] at hy
      rcases hy with rfl | hyq
      · omega
      · exact Nat.lt_succ_of_lt (hqlt y hyq)
  exact hgen k

theorem permsBounded_length_le (k pad : ℕ) :
    (permsBounded k pad).length ≤ max 1 pad := by
  unfold permsBounded
  cases k with
  | zero => simp
  | succ m =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_take]
    omega

theorem permsBounded_complete {k pad : ℕ} (hpad : k.factorial ≤ pad) :
    (permsBounded k pad).length = k.factorial ∧
    ∀ p : List ℕ, p ∈ permsBounded k pad ↔ p.Perm (List.range k) := by
  induction k with
  | zero =>
    simp [permsBounded]
  | succ m ih =>
    have hm : m.factorial ≤ pad :=
      (Nat.factorial_le (Nat.le_succ m)).trans hpad
    rcases ih hm with ⟨hlen, hmem⟩
    have hflat_len :
        ((permsBounded m pad).flatMap fun p => insertEverywhere m p).length =
          (m + 1).factorial := by
      rw [List.length_flatMap]
      have hall : ∀ p ∈ permsBounded m pad, (insertEverywhere m p).length = m + 1 := by
        intro p hp
        rw [length_insertEverywhere, (permsBounded_step_props m pad p hp).1]
      have hmap : ((permsBounded m pad).map fun p => (insertEverywhere m p).length) =
          List.replicate (permsBounded m pad).length (m + 1) := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_map, List.getElem_replicate]
        exact hall _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, smul_eq_mul, hlen, Nat.factorial_succ, Nat.mul_comm]
    have hstep : permsBounded (m + 1) pad =
        (permsBounded m pad).flatMap fun p => insertEverywhere m p := by
      unfold permsBounded
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact List.take_of_length_le (hflat_len.le.trans hpad)
    refine ⟨by rw [hstep, hflat_len], fun p => ?_⟩
    rw [hstep, List.mem_flatMap]
    have hrange : (m :: List.range m).Perm (List.range (m + 1)) := by
      rw [List.range_succ]
      simpa using (List.perm_append_singleton m (List.range m)).symm
    constructor
    · rintro ⟨q, hq, hins⟩
      have hqperm : q.Perm (List.range m) := (hmem q).mp hq
      exact (perm_of_mem_insertEverywhere hins).trans ((hqperm.cons m).trans hrange)
    · intro hp
      have hp' : p.Perm (m :: List.range m) := hp.trans hrange.symm
      rcases exists_mem_insertEverywhere_of_perm hp' with ⟨ys, hys, hins⟩
      exact ⟨ys, (hmem ys).mpr hys, hins⟩

private theorem computableInPolyTime_insertEverywhere :
    ComputableInPolyTime (fun p : ℕ × List ℕ => insertEverywhere p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList (encList encUnary)) := by
  unfold insertEverywhere
  have hlen : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length + 1)
      (encPair encUnary (encList encUnary)) encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length (enc := encUnary)).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const 1)
  have hrng : ComputableInPolyTime (fun p : ℕ × List ℕ => List.range (p.2.length + 1))
      (encPair encUnary (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ => q.1.2.take q.2 ++ [q.1.1] ++ q.1.2.drop q.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) := by
    have hxs : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.2)
        (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) :=
      (ComputableInPolyTime.snd encUnary (encList encUnary)).comp (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.1)
        (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encUnary)).comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.2)
        (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listTakeWithInput hxs hi)
        (ComputableInPolyTime.cons' hx (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.listDropWithInput hxs hi)
  exact ComputableInPolyTime.mapWithInput hrng hbody

private theorem computableInPolyTime_permsBounded :
    ComputableInPolyTime (fun p : ℕ × ℕ => permsBounded p.1 p.2)
      (encPair encUnary encUnary) (encList (encList encUnary)) := by
  unfold permsBounded
  let encQ := encPair (encPair (encPair encUnary encUnary) (encList (encList encUnary))) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
        (q.1.2.flatMap fun r => insertEverywhere q.2 r).take q.1.1.2)
      encQ (encList (encList encUnary)) := by
    have hacc : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ => q.1.2) encQ (encList (encList encUnary)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hpad : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ => q.1.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hflat : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
          q.1.2.flatMap fun r => insertEverywhere q.2 r) encQ (encList (encList encUnary)) :=
      ComputableInPolyTime.flatMapWithInput hacc
        (computableInPolyTime_insertEverywhere.comp
          (ComputableInPolyTime.pair (enc₁ := encUnary) (enc₂ := encList encUnary)
            (hx.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _)))
    exact ComputableInPolyTime.listTakeWithInput hflat hpad
  refine ComputableInPolyTime.foldlWith
    (encP := encPair encUnary encUnary) (encA := encUnary)
    (encL := encList encUnary) (encB := encList (encList encUnary))
    (par := id) (list := fun p => List.range p.1) (init := fun _ => [[]])
    (step := fun p acc x => (acc.flatMap fun r => insertEverywhere x r).take p.2)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.const [[]])
    hstep
    (B := fun p => (p.2 + 1) * (2 * (p.1 * (2 * p.1 + 1)) + 1))
    ?_ ?_
  · refine PolyBounded.of_forall_le 16 3 fun p => ?_
    set L := (encPair encUnary encUnary p).length
    have hlen : L = 2 * p.1 + 1 + p.2 := by simp [L]
    have h1 : p.1 ≤ L := by omega
    have h2 : p.2 + 1 ≤ L + 1 := by omega
    have hsq : 2 * (p.1 * (2 * p.1 + 1)) + 1 ≤ 6 * (L + 1) ^ 2 := by nlinarith
    have hmul : (p.2 + 1) * (2 * (p.1 * (2 * p.1 + 1)) + 1) ≤ (L + 1) * (6 * (L + 1) ^ 2) :=
      Nat.mul_le_mul h2 hsq
    have hpow : (L + 1) * (6 * (L + 1) ^ 2) ≤ 16 * (L + 1) ^ 3 := by
      have hring : (L + 1) * (6 * (L + 1) ^ 2) = 6 * (L + 1) ^ 3 := by ring
      omega
    exact hmul.trans hpow
  · intro p i hi
    have hi' : i ≤ p.1 := by simpa using hi
    have htake : (List.range p.1).take i = List.range i := by
      rw [List.take_range, Nat.min_eq_left hi']
    rw [htake]
    have hlen_le : (permsBounded i p.2).length ≤ p.2 + 1 := by
      have := permsBounded_length_le i p.2
      omega
    have hel_le : ∀ q ∈ permsBounded i p.2,
        (encList encUnary q).length ≤ p.1 * (2 * p.1 + 1) := by
      intro q hq
      rcases permsBounded_step_props i p.2 q hq with ⟨hqlen, hqlt⟩
      have hb : ∀ y ∈ q, (encUnary y).length ≤ p.1 := fun y hy => by
        simp only [encUnary_apply, List.length_replicate]
        exact (hqlt y hy).le.trans hi'
      have hle := length_encList_le encUnary q (b := p.1) hb
      rw [hqlen] at hle
      nlinarith
    have houter := length_encList_le (encList encUnary) (permsBounded i p.2)
      (b := p.1 * (2 * p.1 + 1)) hel_le
    change (encList (encList encUnary) (permsBounded i p.2)).length ≤
      (p.2 + 1) * (2 * (p.1 * (2 * p.1 + 1)) + 1)
    exact houter.trans (Nat.mul_le_mul_right _ hlen_le)

theorem isComputable_nat_factorial : IsComputable Nat.factorial encNat encNat := by
  have hcomp : Computable Nat.factorial := by
    have hstep : Computable (fun p : ℕ × (ℕ × ℕ) => p.2.2 * (p.2.1 + 1)) := by
      have h1 : Computable (fun p : ℕ × (ℕ × ℕ) => p.2.2) :=
        (Primrec.snd.comp Primrec.snd).to_comp
      have h2 : Computable (fun p : ℕ × (ℕ × ℕ) => p.2.1 + 1) :=
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp
      exact Computable₂.comp Primrec.nat_mul.to_comp.to₂ h1 h2
    have h0 : Computable (fun _ : ℕ => (1 : ℕ)) := Computable.const (α := ℕ) 1
    have hr : Partrec (fun n : ℕ =>
        Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
          (fun k ih => ih.bind fun acc => Part.some (acc * (k + 1))) n) :=
      Partrec.nat_rec Computable.id h0 hstep.partrec.to₂
    exact hr.of_eq fun n => by
      induction n with
      | zero => rfl
      | succ k ih =>
        change (Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
          (fun k ih => ih.bind fun acc => Part.some (acc * (k + 1))) k).bind
          (fun acc => Part.some (acc * (k + 1))) = _
        rw [ih]
        simp [Part.bind_some, Nat.factorial_succ, Nat.mul_comm]
  exact isComputable_nat_of_computable hcomp

end Permutations

/-! ### Adjacency Matrices and Order-Preserving `k`-Partite Clique Expansion -/

section CliqueExpansion

/-- Flat `k × k` Boolean adjacency matrix of `H` under vertex permutation `σ` of `List.range k`. -/
@[expose]
def permAdjMat (H : Graph) (σ : List ℕ) : List Bool :=
  let hs := H.distinctVertices
  let k := hs.length
  (List.range k).flatMap fun i =>
    (List.range k).map fun j =>
      H.adjBool (hs.getD (σ.getD i 0) 0) (hs.getD (σ.getD j 0) 0)

theorem length_permAdjMat (H : Graph) (σ : List ℕ) :
    (permAdjMat H σ).length = H.distinctVertices.length * H.distinctVertices.length := by
  unfold permAdjMat
  set k := H.distinctVertices.length
  rw [List.length_flatMap]
  have hmap : ((List.range k).map fun i =>
      ((List.range k).map fun j =>
        H.adjBool (H.distinctVertices.getD (σ.getD i 0) 0)
          (H.distinctVertices.getD (σ.getD j 0) 0)).length) =
      List.replicate k k := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

theorem getD_permAdjMat (H : Graph) (σ : List ℕ) {i j : ℕ}
    (hi : i < H.distinctVertices.length) (hj : j < H.distinctVertices.length) :
    (permAdjMat H σ).getD (i * H.distinctVertices.length + j) false =
      H.adjBool (H.distinctVertices.getD (σ.getD i 0) 0)
        (H.distinctVertices.getD (σ.getD j 0) 0) := by
  unfold permAdjMat
  set hs := H.distinctVertices
  set k := hs.length
  have hgen : ∀ (m : ℕ) (f : ℕ → ℕ → Bool), i < m → j < k →
      ((List.range m).flatMap fun a => (List.range k).map fun b => f a b).getD (i * k + j) false =
        f i j := by
    intro m f
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro him hjk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range m).flatMap fun a => (List.range k).map fun b => f a b).length =
          m * k := by
        rw [List.length_flatMap]
        have : ((List.range m).map fun a => ((List.range k).map fun b => f a b).length) =
            List.replicate m k := by
          refine List.ext_getElem (by simp) fun a ha _ => by simp
        rw [this, List.sum_replicate, smul_eq_mul]
      by_cases hlt : i < m
      · have hidx : i * k + j <
            ((List.range m).flatMap fun a => (List.range k).map fun b => f a b).length := by
          rw [hlen]
          have : (i + 1) * k ≤ m * k := Nat.mul_le_mul_right k hlt
          linarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx,
          ← List.getD_eq_getElem?_getD]
        exact ih hlt hjk
      · have heq : i = m := by omega
        subst heq
        have hge : ((List.range i).flatMap fun a => (List.range k).map fun b => f a b).length ≤
            i * k + j := by rw [hlen]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen]
        have hsub : i * k + j - i * k = j := by omega
        rw [hsub, List.getElem?_map, List.getElem?_range hjk]
        rfl
  exact hgen k (fun a b => H.adjBool (hs.getD (σ.getD a 0) 0) (hs.getD (σ.getD b 0) 0)) hi hj

/-- The order-preserving `k`-partite clique expansion `cliqueExpansion H G mat`:
vertices are `(i, u) ↦ i * (n + 1) + u` for `i < k, u < n`, and `(i, u)` is adjacent to `(j, v)`
for `i < j` iff `u < v` and every edge `(i, j)` of `mat` maps to an edge `(u, v)` of `G`. -/
@[expose]
def cliqueExpansion (H G : Graph) (mat : List Bool) : CliqueInstance :=
  let k := H.distinctVertices.length
  let gs := G.distinctVertices
  let n := gs.length
  let verts := (List.range k).flatMap fun i =>
    (List.range n).map fun u => i * (n + 1) + u
  let edges := (List.range k).flatMap fun i =>
    (List.range k).flatMap fun j =>
      (List.range n).flatMap fun u =>
        ((List.range n).filter fun v =>
          decide (i < j) && decide (u < v) &&
            (!(mat.getD (i * k + j) false) || G.adjBool (gs.getD u 0) (gs.getD v 0))).map
          fun v => (i * (n + 1) + u, j * (n + 1) + v)
  ⟨⟨verts, edges⟩, k⟩

/-- The simple graph on `Fin k` induced by a symmetric irreflexive flat adjacency matrix `mat`. -/
@[expose]
def graphOfMat (k : ℕ) (mat : List Bool) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (mat.getD (i.1 * k + j.1) false = true ∨ mat.getD (j.1 * k + i.1) false = true)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem graphOfMat_permAdjMat_adj (H : Graph) (σ : List ℕ) (i j : Fin H.distinctVertices.length) :
    (graphOfMat H.distinctVertices.length (permAdjMat H σ)).Adj i j ↔
      H.toSimpleGraph.Adj (H.distinctVertices.getD (σ.getD i.1 0) 0)
        (H.distinctVertices.getD (σ.getD j.1 0) 0) := by
  simp only [graphOfMat, getD_permAdjMat H σ i.2 j.2, getD_permAdjMat H σ j.2 i.2,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    exact H.toSimpleGraph.loopless.irrefl _ h

theorem permAdjMat_eq_iff (H : Graph) {σ₁ σ₂ : List ℕ} :
    permAdjMat H σ₁ = permAdjMat H σ₂ ↔
      graphOfMat H.distinctVertices.length (permAdjMat H σ₁) =
        graphOfMat H.distinctVertices.length (permAdjMat H σ₂) := by
  constructor
  · intro h; rw [h]
  · intro h
    refine List.ext_getElem (by rw [length_permAdjMat, length_permAdjMat]) fun idx h1 h2 => ?_
    have h1' : idx < H.distinctVertices.length * H.distinctVertices.length := by
      rwa [length_permAdjMat] at h1
    have hk : 0 < H.distinctVertices.length := by
      by_contra h0
      have hk0 : H.distinctVertices.length = 0 := by omega
      rw [hk0] at h1'
      omega
    set k := H.distinctVertices.length
    have hi : idx / k < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : idx % k < k := Nat.mod_lt idx hk
    have hidx : (idx / k) * k + idx % k = idx := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx k
    have hget1 : (permAdjMat H σ₁)[idx] =
        (permAdjMat H σ₁).getD ((idx / k) * k + idx % k) false := by
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
    have hget2 : (permAdjMat H σ₂)[idx] =
        (permAdjMat H σ₂).getD ((idx / k) * k + idx % k) false := by
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [hget1, hget2, getD_permAdjMat H σ₁ hi hj, getD_permAdjMat H σ₂ hi hj]
    have hadj : (graphOfMat k (permAdjMat H σ₁)).Adj ⟨idx / k, hi⟩ ⟨idx % k, hj⟩ ↔
        (graphOfMat k (permAdjMat H σ₂)).Adj ⟨idx / k, hi⟩ ⟨idx % k, hj⟩ := by
      rw [h]
    rw [graphOfMat_permAdjMat_adj, graphOfMat_permAdjMat_adj] at hadj
    rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff]
    exact hadj

theorem permAdjMat_iso (H : Graph) {σ : List ℕ}
    (hσ : σ.Perm (List.range H.distinctVertices.length)) :
    Nonempty (H.induced ≃g graphOfMat H.distinctVertices.length (permAdjMat H σ)) := by
  set k := H.distinctVertices.length
  have hlen : σ.length = k := by rw [hσ.length_eq, List.length_range]
  have hnodup : σ.Nodup := hσ.nodup_iff.mpr List.nodup_range
  let f : Fin k → Fin k := fun i =>
    ⟨σ.getD i.1 0, by
      have hi : i.1 < σ.length := by omega
      have hmem : σ.getD i.1 0 ∈ σ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
      exact List.mem_range.mp (hσ.mem_iff.mp hmem)⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hi : i.1 < σ.length := by omega
    have hj : j.1 < σ.length := by omega
    have hval : σ[i.1] = σ[j.1] := by
      have := congrArg Fin.val hij
      simpa [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj] using this
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)
  let eFin : Fin k ≃ Fin k := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨{
    toEquiv := H.vertexEquiv.symm.trans eFin.symm
    map_rel_iff' := by
      intro u v
      have hu : (H.vertexEquiv (eFin (eFin.symm (H.vertexEquiv.symm u))) : ℕ) = u.1 := by simp
      have hv : (H.vertexEquiv (eFin (eFin.symm (H.vertexEquiv.symm v))) : ℕ) = v.1 := by simp
      rw [graphOfMat_permAdjMat_adj]
      dsimp only [Equiv.trans_apply]
      have h1 : H.distinctVertices.getD
          (σ.getD (eFin.symm (H.vertexEquiv.symm u)).1 0) 0 = u.1 := by
        have := H.vertexEquiv_apply (eFin (eFin.symm (H.vertexEquiv.symm u)))
        change (H.vertexEquiv (eFin (eFin.symm (H.vertexEquiv.symm u))) : ℕ) =
          H.distinctVertices.getD (σ.getD (eFin.symm (H.vertexEquiv.symm u)).1 0) 0 at this
        exact this.symm.trans hu
      have h2 : H.distinctVertices.getD
          (σ.getD (eFin.symm (H.vertexEquiv.symm v)).1 0) 0 = v.1 := by
        have := H.vertexEquiv_apply (eFin (eFin.symm (H.vertexEquiv.symm v)))
        change (H.vertexEquiv (eFin (eFin.symm (H.vertexEquiv.symm v))) : ℕ) =
          H.distinctVertices.getD (σ.getD (eFin.symm (H.vertexEquiv.symm v)).1 0) 0 at this
        exact this.symm.trans hv
      rw [h1, h2]
      rfl
  }⟩

theorem exists_perm_of_iso (H : Graph) {M : SimpleGraph (Fin H.distinctVertices.length)}
    (e : H.induced ≃g M) :
    ∃ σ : List ℕ, σ.Perm (List.range H.distinctVertices.length) ∧
      graphOfMat H.distinctVertices.length (permAdjMat H σ) = M := by
  set k := H.distinctVertices.length
  let g : Fin k ≃ Fin k := e.toEquiv.symm.trans H.vertexEquiv.symm
  let σ : List ℕ := (List.range k).map fun i => if h : i < k then (g ⟨i, h⟩).1 else 0
  have hσ_perm : σ.Perm (List.range k) := by
    have hnodup : σ.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      simp only [hi, hj, ↓reduceDIte] at hij
      have hfin : g ⟨i, hi⟩ = g ⟨j, hj⟩ := Fin.ext hij
      have := g.injective hfin
      exact congrArg Fin.val this
    refine (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr fun a => ?_
    simp only [σ, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [hi, ↓reduceDIte]
      exact (g ⟨i, hi⟩).2
    · intro ha
      refine ⟨(g.symm ⟨a, ha⟩).1, (g.symm ⟨a, ha⟩).2, ?_⟩
      simp
  refine ⟨σ, hσ_perm, ?_⟩
  ext i j
  rw [graphOfMat_permAdjMat_adj]
  have hget : ∀ a : Fin k, σ.getD a.1 0 = (g a).1 := fun a => by
    simp only [σ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a.2,
      Option.map_some, Option.getD_some, a.2, ↓reduceDIte]
  rw [hget i, hget j]
  have h1 : H.distinctVertices.getD (g i).1 0 = (e.symm i : ℕ) := by
    rw [← H.vertexEquiv_apply (g i)]
    simp [g]; rfl
  have h2 : H.distinctVertices.getD (g j).1 0 = (e.symm j : ℕ) := by
    rw [← H.vertexEquiv_apply (g j)]
    simp [g]; rfl
  rw [h1, h2]
  simpa using e.symm.map_rel_iff (a := i) (b := j)

/-- Helper: code `i * (n + 1) + u` is injective on `i < k, u < n`. -/
private theorem code_inj {n i₁ i₂ u₁ u₂ : ℕ} (hu₁ : u₁ < n) (hu₂ : u₂ < n)
    (h : i₁ * (n + 1) + u₁ = i₂ * (n + 1) + u₂) : i₁ = i₂ ∧ u₁ = u₂ := by
  have hmod := congrArg (· % (n + 1)) h
  have hdiv := congrArg (· / (n + 1)) h
  have h1 : (i₁ * (n + 1) + u₁) % (n + 1) = u₁ := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (i₂ * (n + 1) + u₂) % (n + 1) = u₂ := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h3 : (i₁ * (n + 1) + u₁) / (n + 1) = i₁ := by
    rw [Nat.mul_comm i₁, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h4 : (i₂ * (n + 1) + u₂) / (n + 1) = i₂ := by
    rw [Nat.mul_comm i₂, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  exact ⟨by omega, by omega⟩

/-- Characterize vertices and edges of `(cliqueExpansion H G mat).graph`. -/
theorem mem_cliqueExpansion_verts {H G : Graph} {mat : List Bool} {x : ℕ} :
    x ∈ (cliqueExpansion H G mat).graph.vertices ↔
      ∃ i < H.distinctVertices.length, ∃ u < G.distinctVertices.length,
        x = i * (G.distinctVertices.length + 1) + u := by
  simp only [cliqueExpansion, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, u, hu, rfl⟩; exact ⟨i, hi, u, hu, rfl⟩
  · rintro ⟨i, hi, u, hu, rfl⟩; exact ⟨i, hi, u, hu, rfl⟩

theorem cliqueExpansion_adj_iff {H G : Graph} {mat : List Bool}
    {i j : Fin H.distinctVertices.length} {u v : Fin G.distinctVertices.length} :
    (cliqueExpansion H G mat).graph.toSimpleGraph.Adj
        (i.1 * (G.distinctVertices.length + 1) + u.1)
        (j.1 * (G.distinctVertices.length + 1) + v.1) ↔
      (i < j ∧ u < v ∧
        (mat.getD (i.1 * H.distinctVertices.length + j.1) false = true →
          G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v))) ∨
      (j < i ∧ v < u ∧
        (mat.getD (j.1 * H.distinctVertices.length + i.1) false = true →
          G.induced.Adj (G.vertexEquiv v) (G.vertexEquiv u))) := by
  have hedge : ∀ (a b : Fin H.distinctVertices.length) (c d : Fin G.distinctVertices.length),
      (a.1 * (G.distinctVertices.length + 1) + c.1,
        b.1 * (G.distinctVertices.length + 1) + d.1) ∈ (cliqueExpansion H G mat).graph.edges ↔
        a < b ∧ c < d ∧
          (mat.getD (a.1 * H.distinctVertices.length + b.1) false = true →
            G.induced.Adj (G.vertexEquiv c) (G.vertexEquiv d)) := by
    intro a b c d
    simp only [cliqueExpansion, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨i', hi', j', hj', u', hu', v', ⟨hv', ⟨⟨hij, huv⟩, hcond⟩⟩, h1, h2⟩
      rcases code_inj hu' c.2 h1 with ⟨rfl, rfl⟩
      rcases code_inj hv' d.2 h2 with ⟨rfl, rfl⟩
      refine ⟨hij, huv, fun hm => ?_⟩
      rcases hcond with hfalse | hadj
      · rw [hfalse] at hm; exact absurd hm (by decide)
      · rw [Graph.adjBool_eq_true_iff] at hadj
        rw [Graph.induced_adj, G.vertexEquiv_apply, G.vertexEquiv_apply]
        exact hadj
    · rintro ⟨hab, hcd, hcond⟩
      refine ⟨a.1, a.2, b.1, b.2, c.1, c.2, d.1, ⟨d.2, ⟨⟨hab, hcd⟩, ?_⟩⟩, rfl, rfl⟩
      cases hm : mat.getD (a.1 * H.distinctVertices.length + b.1) false with
      | false => exact Or.inl rfl
      | true =>
        right
        rw [Graph.adjBool_eq_true_iff]
        have h := hcond hm
        rw [Graph.induced_adj, G.vertexEquiv_apply, G.vertexEquiv_apply] at h
        exact h
  rw [Graph.toSimpleGraph_adj, hedge i j u v, hedge j i v u]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    intro heq
    rcases code_inj u.2 v.2 heq with ⟨hij, _⟩
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega

/-- Order-preserving edge-respecting maps `Fin k → Fin n` for a flat matrix `mat`. -/
def ValidCliqueMaps (H G : Graph) (mat : List Bool) : Type :=
  {ι : Fin H.distinctVertices.length → Fin G.distinctVertices.length //
    ∀ i j : Fin H.distinctVertices.length, i < j →
      ι i < ι j ∧
      (mat.getD (i.1 * H.distinctVertices.length + j.1) false = true →
        G.induced.Adj (G.vertexEquiv (ι i)) (G.vertexEquiv (ι j)))}

/-- Exact bijection between `k`-cliques of `(cliqueExpansion H G mat).graph.induced` and
`ValidCliqueMaps H G mat`. -/
noncomputable def cliqueCopiesEquivValidMaps (H G : Graph) (mat : List Bool) :
    SubgraphCopies (⊤ : SimpleGraph (Fin H.distinctVertices.length))
        (cliqueExpansion H G mat).graph.induced ≃
      ValidCliqueMaps H G mat := by
  classical
  set k := H.distinctVertices.length
  set n := G.distinctVertices.length
  set E := (cliqueExpansion H G mat).graph
  let mkV : Fin k → Fin n → {x // x ∈ E.vertices} := fun i u =>
    ⟨i.1 * (n + 1) + u.1, mem_cliqueExpansion_verts.mpr ⟨i.1, i.2, u.1, u.2, rfl⟩⟩
  have hmkV_inj : ∀ {i₁ i₂ u₁ u₂}, mkV i₁ u₁ = mkV i₂ u₂ → i₁ = i₂ ∧ u₁ = u₂ := by
    intro i₁ i₂ u₁ u₂ h
    have := code_inj u₁.2 u₂.2 (congrArg Subtype.val h)
    exact ⟨Fin.ext this.1, Fin.ext this.2⟩
  let fstOf : {x // x ∈ E.vertices} → Fin k := fun x =>
    let h := mem_cliqueExpansion_verts.mp x.2
    ⟨h.choose, h.choose_spec.1⟩
  let sndOf : {x // x ∈ E.vertices} → Fin n := fun x =>
    let h := mem_cliqueExpansion_verts.mp x.2
    ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩
  have hmkV_eta : ∀ x : {x // x ∈ E.vertices}, mkV (fstOf x) (sndOf x) = x := fun x => by
    apply Subtype.ext
    exact (mem_cliqueExpansion_verts.mp x.2).choose_spec.2.choose_spec.2.symm
  have hfst_mkV : ∀ i u, fstOf (mkV i u) = i := fun i u =>
    (hmkV_inj (hmkV_eta (mkV i u))).1
  have hsnd_mkV : ∀ i u, sndOf (mkV i u) = u := fun i u =>
    (hmkV_inj (hmkV_eta (mkV i u))).2
  have hpartEquiv : ∀ (S : E.induced.Subgraph) (e : (⊤ : SimpleGraph (Fin k)) ≃g S.coe),
      Function.Injective (fun a : Fin k => fstOf (e a).1) := by
    intro S e a b hab
    dsimp only at hab
    by_contra hne
    have hadj : E.induced.Adj (e a).1 (e b).1 :=
      S.adj_sub ((e.map_rel_iff).mpr hne)
    rw [← hmkV_eta (e a).1, ← hmkV_eta (e b).1] at hadj
    have h' := cliqueExpansion_adj_iff.mp hadj
    rw [hab] at h'
    rcases h' with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  let toFun : SubgraphCopies (⊤ : SimpleGraph (Fin k)) E.induced → ValidCliqueMaps H G mat :=
    fun ⟨S, hS⟩ => by
      let e : (⊤ : SimpleGraph (Fin k)) ≃g S.coe := (Classical.choice hS).symm
      let ePart : Fin k ≃ Fin k :=
        Equiv.ofBijective (fun a => fstOf (e a).1)
          (Finite.injective_iff_bijective.mp (hpartEquiv S e))
      refine ⟨fun i => sndOf (e (ePart.symm i)).1, fun i j hij => ?_⟩
      have hne : ePart.symm i ≠ ePart.symm j := fun h =>
        ne_of_lt hij (ePart.symm.injective h)
      have hadj : E.induced.Adj (e (ePart.symm i)).1 (e (ePart.symm j)).1 :=
        S.adj_sub ((e.map_rel_iff).mpr hne)
      rw [← hmkV_eta (e (ePart.symm i)).1, ← hmkV_eta (e (ePart.symm j)).1] at hadj
      have hfi : fstOf (e (ePart.symm i)).1 = i := ePart.apply_symm_apply i
      have hfj : fstOf (e (ePart.symm j)).1 = j := ePart.apply_symm_apply j
      rw [hfi, hfj] at hadj
      rcases cliqueExpansion_adj_iff.mp hadj with ⟨_, huv, hcond⟩ | ⟨hji, _⟩
      · exact ⟨huv, hcond⟩
      · exact absurd (hij.trans hji) (lt_irrefl _)
  let invFun : ValidCliqueMaps H G mat → SubgraphCopies (⊤ : SimpleGraph (Fin k)) E.induced :=
    fun ⟨ι, hι⟩ => by
      let S : E.induced.Subgraph :=
        { verts := Set.range fun i => mkV i (ι i)
          Adj := fun x y => x ∈ Set.range (fun i => mkV i (ι i)) ∧
            y ∈ Set.range (fun i => mkV i (ι i)) ∧ x ≠ y
          adj_sub := by
            rintro _ _ ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hne⟩
            have hij : i ≠ j := fun h => hne (by subst h; rfl)
            rw [Graph.induced_adj, cliqueExpansion_adj_iff]
            rcases lt_or_gt_of_ne hij with h | h
            · exact Or.inl ⟨h, hι i j h⟩
            · exact Or.inr ⟨h, hι j i h⟩
          edge_vert := fun h => h.1
          symm := ⟨fun _ _ ⟨hx, hy, hne⟩ => ⟨hy, hx, hne.symm⟩⟩ }
      have hS : Nonempty (S.coe ≃g (⊤ : SimpleGraph (Fin k))) := by
        have hinj : Function.Injective (fun i : Fin k => (⟨mkV i (ι i), ⟨i, rfl⟩⟩ : S.verts)) := by
          intro i j h
          exact (hmkV_inj (congrArg Subtype.val h)).1
        have hsurj : Function.Surjective
            (fun i : Fin k => (⟨mkV i (ι i), ⟨i, rfl⟩⟩ : S.verts)) := by
          rintro ⟨x, i, rfl⟩; exact ⟨i, rfl⟩
        let eIso : (⊤ : SimpleGraph (Fin k)) ≃g S.coe :=
          { toEquiv := Equiv.ofBijective _ ⟨hinj, hsurj⟩
            map_rel_iff' := by
              intro i j
              simp only [SimpleGraph.top_adj, SimpleGraph.Subgraph.coe_adj, S]
              constructor
              · rintro ⟨_, _, hne⟩
                intro h; exact hne (by subst h; rfl)
              · intro hne
                refine ⟨⟨i, rfl⟩, ⟨j, rfl⟩, fun h => hne (hmkV_inj h).1⟩ }
        exact ⟨eIso.symm⟩
      exact ⟨S, hS⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨S, hS⟩
    apply Subtype.ext
    let e : (⊤ : SimpleGraph (Fin k)) ≃g S.coe := (Classical.choice hS).symm
    let ePart : Fin k ≃ Fin k :=
      Equiv.ofBijective (fun a => fstOf (e a).1)
        (Finite.injective_iff_bijective.mp (hpartEquiv S e))
    have hverts : ∀ z, z ∈ Set.range (fun i => mkV i (sndOf (e (ePart.symm i)).1)) ↔
        z ∈ S.verts := fun z => by
      constructor
      · rintro ⟨i, rfl⟩
        have hfi : fstOf (e (ePart.symm i)).1 = i := ePart.apply_symm_apply i
        have hmk := hmkV_eta (e (ePart.symm i)).1
        rw [hfi] at hmk
        dsimp only
        rw [hmk]
        exact (e (ePart.symm i)).2
      · intro hz
        let a := e.symm ⟨z, hz⟩
        refine ⟨ePart a, ?_⟩
        have hfi : fstOf (e a).1 = ePart a := rfl
        have hmk := hmkV_eta (e a).1
        rw [hfi] at hmk
        dsimp only
        rw [ePart.symm_apply_apply, hmk]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    ext x y
    · exact hverts x
    · change (x ∈ Set.range (fun i => mkV i (sndOf (e (ePart.symm i)).1)) ∧
        y ∈ Set.range (fun i => mkV i (sndOf (e (ePart.symm i)).1)) ∧ x ≠ y) ↔ S.Adj x y
      rw [hverts x, hverts y]
      constructor
      · rintro ⟨hx, hy, hne⟩
        have hne' : e.symm ⟨x, hx⟩ ≠ e.symm ⟨y, hy⟩ := fun h =>
          hne (congrArg Subtype.val (e.symm.injective h))
        have hadj : S.coe.Adj (e (e.symm ⟨x, hx⟩)) (e (e.symm ⟨y, hy⟩)) :=
          e.map_rel_iff.mpr hne'
        simpa using hadj
      · intro hxy
        exact ⟨S.edge_vert hxy, S.edge_vert hxy.symm, E.induced.ne_of_adj (S.adj_sub hxy)⟩
  · rintro ⟨ι, hι⟩
    apply Subtype.ext
    funext i
    dsimp only [toFun, invFun]
    set S : E.induced.Subgraph := (invFun ⟨ι, hι⟩).1
    let e : (⊤ : SimpleGraph (Fin k)) ≃g S.coe := (Classical.choice (invFun ⟨ι, hι⟩).2).symm
    let ePart : Fin k ≃ Fin k :=
      Equiv.ofBijective (fun a => fstOf (e a).1)
        (Finite.injective_iff_bijective.mp (hpartEquiv S e))
    have hmem : (e (ePart.symm i)).1 ∈ S.verts := (e (ePart.symm i)).2
    rcases hmem with ⟨j, hj⟩
    have hfst : fstOf (e (ePart.symm i)).1 = i := ePart.apply_symm_apply i
    rw [← hj, hfst_mkV] at hfst
    subst hfst
    change sndOf (e (ePart.symm j)).1 = ι j
    rw [← hj, hsnd_mkV]

private theorem card_vertexFilter_eq {H G : Graph} {S : G.induced.Subgraph}
    (hS : S ∈ SubgraphCopies H.induced G.induced) :
    (@Finset.filter _ (fun u : Fin G.distinctVertices.length => G.vertexEquiv u ∈ S.verts)
      (Classical.decPred _) Finset.univ).card = H.distinctVertices.length := by
  classical
  let e : H.induced ≃g S.coe := (Classical.choice hS).symm
  have hbij : (Finset.univ.filter fun u : Fin G.distinctVertices.length =>
      G.vertexEquiv u ∈ S.verts).card = Fintype.card S.verts := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun x :
        (Finset.univ.filter fun u : Fin G.distinctVertices.length =>
          G.vertexEquiv u ∈ S.verts) =>
          (⟨G.vertexEquiv x.1, (Finset.mem_filter.mp x.2).2⟩ : S.verts)) ⟨?_, ?_⟩
    · intro a b hab
      exact Subtype.ext (G.vertexEquiv.injective (congrArg Subtype.val hab))
    · rintro ⟨v, hv⟩
      refine ⟨⟨G.vertexEquiv.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩⟩, ?_⟩
      exact Subtype.ext (G.vertexEquiv.apply_symm_apply v)
  rw [hbij, ← Fintype.card_of_bijective e.bijective, Graph.card_vertexSubtype,
    ← Graph.length_distinctVertices]

private noncomputable def subgraphCopyOrderEmb {H G : Graph}
    (x : SubgraphCopies H.induced G.induced) :
    Fin H.distinctVertices.length ↪o Fin G.distinctVertices.length :=
  let := Classical.propDecidable
  (Finset.univ.filter fun u : Fin G.distinctVertices.length =>
    G.vertexEquiv u ∈ x.1.verts).orderEmbOfFin (card_vertexFilter_eq x.2)

private theorem range_subgraphCopyOrderEmb {H G : Graph}
    (x : SubgraphCopies H.induced G.induced) :
    Set.range (fun i => G.vertexEquiv (subgraphCopyOrderEmb x i)) = x.1.verts := by
  classical
  ext v
  simp only [Set.mem_range, subgraphCopyOrderEmb]
  constructor
  · rintro ⟨i, rfl⟩
    let s := Finset.univ.filter fun u : Fin G.distinctVertices.length =>
      G.vertexEquiv u ∈ x.1.verts
    exact (Finset.mem_filter.mp (s.orderEmbOfFin_mem (card_vertexFilter_eq x.2) i)).2
  · intro hv
    have hu : G.vertexEquiv.symm v ∈ Finset.univ.filter
        (fun u : Fin G.distinctVertices.length => G.vertexEquiv u ∈ x.1.verts) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩
    have hrange : G.vertexEquiv.symm v ∈ Set.range
        ((Finset.univ.filter fun u : Fin G.distinctVertices.length =>
          G.vertexEquiv u ∈ x.1.verts).orderEmbOfFin (card_vertexFilter_eq x.2)) := by
      rw [Finset.range_orderEmbOfFin]; exact hu
    rcases hrange with ⟨i, hi⟩
    exact ⟨i, by rw [hi, G.vertexEquiv.apply_symm_apply]⟩

private noncomputable def subgraphCopyVertEquiv {H G : Graph}
    (x : SubgraphCopies H.induced G.induced) :
    Fin H.distinctVertices.length ≃ x.1.verts :=
  Equiv.ofBijective
    (fun i => ⟨G.vertexEquiv (subgraphCopyOrderEmb x i),
      by rw [← range_subgraphCopyOrderEmb x]; exact ⟨i, rfl⟩⟩)
    ⟨fun i j h => (subgraphCopyOrderEmb x).injective
        (G.vertexEquiv.injective (congrArg Subtype.val h)),
     fun ⟨v, hv⟩ => by
       rw [← range_subgraphCopyOrderEmb x] at hv
       rcases hv with ⟨i, hi⟩
       exact ⟨i, Subtype.ext hi⟩⟩

private noncomputable def subgraphCopyIso (H G : Graph)
    (x : SubgraphCopies H.induced G.induced) :
    H.induced ≃g x.1.coe.comap (subgraphCopyVertEquiv x) where
  toEquiv := (Classical.choice x.2).symm.toEquiv.trans (subgraphCopyVertEquiv x).symm
  map_rel_iff' := fun {a b} => by
    simpa using (Classical.choice x.2).symm.map_rel_iff (a := a) (b := b)

private noncomputable def subgraphCopyMat (H G : Graph)
    (x : SubgraphCopies H.induced G.induced) : List Bool :=
  permAdjMat H (exists_perm_of_iso H (subgraphCopyIso H G x)).choose

private theorem subgraphCopyMat_spec (H G : Graph) (x : SubgraphCopies H.induced G.induced) :
    (∃ σ : List ℕ, σ.Perm (List.range H.distinctVertices.length) ∧
      permAdjMat H σ = subgraphCopyMat H G x) ∧
    ∀ i j : Fin H.distinctVertices.length,
      (graphOfMat H.distinctVertices.length (subgraphCopyMat H G x)).Adj i j ↔
        x.1.Adj (G.vertexEquiv (subgraphCopyOrderEmb x i))
          (G.vertexEquiv (subgraphCopyOrderEmb x j)) := by
  have hspec := (exists_perm_of_iso H (subgraphCopyIso H G x)).choose_spec
  refine ⟨⟨_, hspec.1, rfl⟩, fun i j => ?_⟩
  unfold subgraphCopyMat
  rw [hspec.2]
  rfl

private noncomputable def subgraphCopyFwd (H G : Graph) {pad : ℕ}
    (hpad : H.distinctVertices.length.factorial ≤ pad)
    (x : SubgraphCopies H.induced G.induced) :
    Σ mat : {m // m ∈ dedupFirst ((permsBounded H.distinctVertices.length pad).map
      (permAdjMat H))}, ValidCliqueMaps H G mat.1 := by
  have hcomplete := (permsBounded_complete hpad).2
  have hspec := subgraphCopyMat_spec H G x
  have hmat_mem : subgraphCopyMat H G x ∈
      dedupFirst ((permsBounded H.distinctVertices.length pad).map (permAdjMat H)) := by
    rw [mem_dedupFirst, List.mem_map]
    rcases hspec.1 with ⟨σ, hσ, heq⟩
    exact ⟨σ, (hcomplete σ).mpr hσ, heq⟩
  refine ⟨⟨subgraphCopyMat H G x, hmat_mem⟩,
    ⟨subgraphCopyOrderEmb x,
      fun i j hij => ⟨(subgraphCopyOrderEmb x).strictMono hij, fun hm => ?_⟩⟩⟩
  have hadj : (graphOfMat H.distinctVertices.length (subgraphCopyMat H G x)).Adj i j :=
    ⟨ne_of_lt hij, Or.inl hm⟩
  exact x.1.adj_sub ((hspec.2 i j).mp hadj)

private noncomputable def subgraphCopyBwd (H G : Graph) {pad : ℕ}
    (hpad : H.distinctVertices.length.factorial ≤ pad)
    (y : Σ mat : {m // m ∈ dedupFirst ((permsBounded H.distinctVertices.length pad).map
      (permAdjMat H))}, ValidCliqueMaps H G mat.1) :
    SubgraphCopies H.induced G.induced := by
  classical
  rcases y with ⟨⟨mat, hmat⟩, ⟨ι, hι⟩⟩
  have hcomplete := (permsBounded_complete hpad).2
  have hσ : ∃ σ : List ℕ, σ.Perm (List.range H.distinctVertices.length) ∧
      permAdjMat H σ = mat := by
    rw [mem_dedupFirst, List.mem_map] at hmat
    rcases hmat with ⟨σ, hσ, rfl⟩
    exact ⟨σ, (hcomplete σ).mp hσ, rfl⟩
  have hsymm : ∀ a b : Fin H.distinctVertices.length,
      mat.getD (a.1 * H.distinctVertices.length + b.1) false =
        mat.getD (b.1 * H.distinctVertices.length + a.1) false := by
    rcases hσ with ⟨σ, _, rfl⟩
    intro a b
    rw [getD_permAdjMat H σ a.2 b.2, getD_permAdjMat H σ b.2 a.2, Bool.eq_iff_iff,
      Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff]
    exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
  have hι_inj : Function.Injective ι := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (ne_of_lt (hι a b h).1)
    · rfl
    · exact absurd hab.symm (ne_of_lt (hι b a h).1)
  let S : G.induced.Subgraph :=
    { verts := Set.range fun i => G.vertexEquiv (ι i)
      Adj := fun x y => ∃ i j : Fin H.distinctVertices.length,
        G.vertexEquiv (ι i) = x ∧ G.vertexEquiv (ι j) = y ∧
        (graphOfMat H.distinctVertices.length mat).Adj i j
      adj_sub := by
        rintro x y ⟨i, j, rfl, rfl, hadj⟩
        rcases lt_or_gt_of_ne hadj.1 with h | h
        · have hm : mat.getD (i.1 * H.distinctVertices.length + j.1) false = true := by
            rcases hadj.2 with h1 | h2
            · exact h1
            · rwa [hsymm i j]
          exact (hι i j h).2 hm
        · have hm : mat.getD (j.1 * H.distinctVertices.length + i.1) false = true := by
            rcases hadj.2 with h1 | h2
            · rwa [hsymm j i]
            · exact h2
          exact ((hι j i h).2 hm).symm
      edge_vert := by rintro x y ⟨i, _, rfl, _, _⟩; exact ⟨i, rfl⟩
      symm := ⟨by rintro x y ⟨i, j, rfl, rfl, hadj⟩; exact ⟨j, i, rfl, rfl, hadj.symm⟩⟩ }
  have hS : Nonempty (S.coe ≃g H.induced) := by
    rcases hσ with ⟨σ, hσperm, rfl⟩
    rcases permAdjMat_iso H hσperm with ⟨eH⟩
    let eVert : Fin H.distinctVertices.length ≃ S.verts :=
      Equiv.ofBijective (fun i => ⟨G.vertexEquiv (ι i), ⟨i, rfl⟩⟩)
        ⟨fun a b h => hι_inj (G.vertexEquiv.injective (congrArg Subtype.val h)),
         fun ⟨x, i, hx⟩ => ⟨i, Subtype.ext hx⟩⟩
    let eIso : H.induced ≃g S.coe := eH.trans
      { toEquiv := eVert
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.Subgraph.coe_adj, S, eVert]
          constructor
          · rintro ⟨i, j, hi, hj, hadj⟩
            have hi' : i = a := hι_inj (G.vertexEquiv.injective hi)
            have hj' : j = b := hι_inj (G.vertexEquiv.injective hj)
            subst hi'; subst hj'
            exact hadj
          · intro hadj
            exact ⟨a, b, rfl, rfl, hadj⟩ }
    exact ⟨eIso.symm⟩
  exact ⟨S, hS⟩

/-- Exact bijection between subgraph copies of `H` in `G` and pairs `(mat, ι)` with `mat ∈ mats`
and `ι : ValidCliqueMaps H G mat`. -/
private noncomputable def subgraphCopiesEquivSigmaValidMaps (H G : Graph) {pad : ℕ}
    (hpad : H.distinctVertices.length.factorial ≤ pad) :
    let mats := dedupFirst ((permsBounded H.distinctVertices.length pad).map (permAdjMat H))
    SubgraphCopies H.induced G.induced ≃
      Σ mat : {m // m ∈ mats}, ValidCliqueMaps H G mat.1 := by
  classical
  intro mats
  set k := H.distinctVertices.length
  refine Equiv.mk (subgraphCopyFwd H G hpad) (subgraphCopyBwd H G hpad) ?_ ?_
  · intro x
    apply Subtype.ext
    have hverts := range_subgraphCopyOrderEmb x
    have hspec := (subgraphCopyMat_spec H G x).2
    ext u v
    · exact Set.ext_iff.mp hverts u
    · change (∃ i j : Fin k, G.vertexEquiv (subgraphCopyOrderEmb x i) = u ∧
        G.vertexEquiv (subgraphCopyOrderEmb x j) = v ∧
        (graphOfMat k (subgraphCopyMat H G x)).Adj i j) ↔ x.1.Adj u v
      constructor
      · rintro ⟨i, j, rfl, rfl, hadj⟩
        exact (hspec i j).mp hadj
      · intro huv
        have hu : u ∈ Set.range (fun i => G.vertexEquiv (subgraphCopyOrderEmb x i)) :=
          hverts.symm ▸ x.1.edge_vert huv
        have hv : v ∈ Set.range (fun i => G.vertexEquiv (subgraphCopyOrderEmb x i)) :=
          hverts.symm ▸ x.1.edge_vert huv.symm
        rcases hu with ⟨i, rfl⟩
        rcases hv with ⟨j, rfl⟩
        exact ⟨i, j, rfl, rfl, (hspec i j).mpr huv⟩
  · rintro ⟨⟨mat, hmat⟩, ⟨ι, hι⟩⟩
    have hι_strict : StrictMono ι := fun a b hab => (hι a b hab).1
    let ιEmb : Fin k ↪o Fin G.distinctVertices.length := OrderEmbedding.ofStrictMono ι hι_strict
    set x := subgraphCopyBwd H G hpad ⟨⟨mat, hmat⟩, ⟨ι, hι⟩⟩
    have hx_verts : x.1.verts = Set.range (fun i => G.vertexEquiv (ι i)) := rfl
    have hι_eq : (subgraphCopyOrderEmb x : Fin k → Fin G.distinctVertices.length) = ι := by
      have hrange : Set.range (subgraphCopyOrderEmb x) = Set.range ιEmb := by
        ext u
        simp only [Set.mem_range]
        change (∃ i, subgraphCopyOrderEmb x i = u) ↔ ∃ j, ι j = u
        constructor
        · rintro ⟨i, hi⟩
          have hmem : G.vertexEquiv u ∈ x.1.verts := by
            rw [← hi, ← range_subgraphCopyOrderEmb x]; exact ⟨i, rfl⟩
          rw [hx_verts] at hmem
          rcases hmem with ⟨j, hj⟩
          exact ⟨j, G.vertexEquiv.injective hj⟩
        · rintro ⟨j, rfl⟩
          have hmem : G.vertexEquiv (ι j) ∈ Set.range
              (fun i => G.vertexEquiv (subgraphCopyOrderEmb x i)) := by
            rw [range_subgraphCopyOrderEmb x, hx_verts]; exact ⟨j, rfl⟩
          rcases hmem with ⟨i, hi⟩
          exact ⟨i, G.vertexEquiv.injective hi⟩
      exact congrArg DFunLike.coe (OrderEmbedding.eq_of_range_eq hrange)
    have hmat_eq : subgraphCopyMat H G x = mat := by
      have hcomplete := (permsBounded_complete hpad).2
      rw [mem_dedupFirst, List.mem_map] at hmat
      rcases hmat with ⟨σ, _, rfl⟩
      rcases (subgraphCopyMat_spec H G x).1 with ⟨σ', _, hσ'⟩
      rw [← hσ', permAdjMat_eq_iff, hσ']
      ext a b
      rw [(subgraphCopyMat_spec H G x).2 a b, hι_eq]
      change (∃ i j : Fin k, G.vertexEquiv (ι i) = G.vertexEquiv (ι a) ∧
        G.vertexEquiv (ι j) = G.vertexEquiv (ι b) ∧
        (graphOfMat k (permAdjMat H σ)).Adj i j) ↔ (graphOfMat k (permAdjMat H σ)).Adj a b
      constructor
      · rintro ⟨i, j, hi, hj, hadj⟩
        have hi' : i = a := hι_strict.injective (G.vertexEquiv.injective hi)
        have hj' : j = b := hι_strict.injective (G.vertexEquiv.injective hj)
        subst hi'; subst hj'
        exact hadj
      · intro hadj
        exact ⟨a, b, rfl, rfl, hadj⟩
    refine Sigma.ext (Subtype.ext hmat_eq) ?_
    have hcoe : ∀ (m₁ m₂ : {m // m ∈ mats}) (v₁ : ValidCliqueMaps H G m₁.1)
        (v₂ : ValidCliqueMaps H G m₂.1), m₁ = m₂ → v₁.1 = v₂.1 → HEq v₁ v₂ := by
      rintro m₁ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ rfl h
      subst h
      rfl
    exact hcoe _ _ _ _ (Subtype.ext hmat_eq) hι_eq

/-- Exact identity: for `k! ≤ pad`, `#Sub(H → G)` equals the sum of `#Clique_k` over all
deduplicated permuted adjacency matrices in
`dedupFirst ((permsBounded k pad).map (permAdjMat H))`. -/
theorem subgraphCount_eq_sum_cliqueExpansion (H G : Graph) {pad : ℕ}
    (hpad : H.distinctVertices.length.factorial ≤ pad) :
    let mats := dedupFirst ((permsBounded H.distinctVertices.length pad).map (permAdjMat H))
    subgraphCount H.induced G.induced =
      (mats.map fun mat =>
        subgraphCount (⊤ : SimpleGraph (Fin H.distinctVertices.length))
          (cliqueExpansion H G mat).graph.induced).sum := by
  classical
  intro mats
  set k := H.distinctVertices.length
  let eAll : SubgraphCopies H.induced G.induced ≃
      Σ mat : {m // m ∈ mats},
        SubgraphCopies (⊤ : SimpleGraph (Fin k)) (cliqueExpansion H G mat.1).graph.induced :=
    (subgraphCopiesEquivSigmaValidMaps H G hpad).trans
      (Equiv.sigmaCongrRight fun mat => (cliqueCopiesEquivValidMaps H G mat.1).symm)
  simp only [subgraphCount_def]
  change Nat.card (SubgraphCopies H.induced G.induced) =
    (mats.map fun mat =>
      Nat.card (SubgraphCopies (⊤ : SimpleGraph (Fin k))
        (cliqueExpansion H G mat).graph.induced)).sum
  rw [Nat.card_congr eAll, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum : (∑ mat : {m // m ∈ mats},
      Fintype.card (SubgraphCopies (⊤ : SimpleGraph (Fin k))
        (cliqueExpansion H G mat.1).graph.induced)) =
      ∑ mat ∈ mats.toFinset,
        Nat.card (SubgraphCopies (⊤ : SimpleGraph (Fin k))
          (cliqueExpansion H G mat).graph.induced) := by
    have hattach : (∑ mat : {m // m ∈ mats},
        Fintype.card (SubgraphCopies (⊤ : SimpleGraph (Fin k))
          (cliqueExpansion H G mat.1).graph.induced)) =
        ∑ mat ∈ mats.toFinset.attach,
          Nat.card (SubgraphCopies (⊤ : SimpleGraph (Fin k))
            (cliqueExpansion H G mat.1).graph.induced) := by
      refine Finset.sum_nbij (fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun y _ => ⟨⟨y.1, List.mem_toFinset.mp y.2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => (Nat.card_eq_fintype_card).symm)
    rw [hattach]
    exact Finset.sum_attach mats.toFinset (fun mat =>
      Nat.card (SubgraphCopies (⊤ : SimpleGraph (Fin k))
        (cliqueExpansion H G mat).graph.induced))
  rw [hsum, List.sum_toFinset _ (nodup_dedupFirst _)]

end CliqueExpansion

/-! ### Polynomial-Time Certification and `⊕W[1]` Containment Theorem -/

section ParityW1Containment

private theorem computableInPolyTime_permAdjMat :
    ComputableInPolyTime (fun p : Graph × List ℕ => permAdjMat p.1 p.2)
      (encPair encGraph (encList encUnary)) encBits := by
  have hlist : ComputableInPolyTime (fun p : Graph × List ℕ => permAdjMat p.1 p.2)
      (encPair encGraph (encList encUnary)) (encList encBool) := by
    unfold permAdjMat
    have hhs : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices)
        (encPair encGraph (encList encUnary)) (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices.comp (ComputableInPolyTime.fst _ _)
    have hk : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices.length)
        (encPair encGraph (encList encUnary)) encUnary :=
      (ComputableInPolyTime.length (enc := encNat)).comp hhs
    have hrng : ComputableInPolyTime
        (fun p : Graph × List ℕ => List.range p.1.distinctVertices.length)
        (encPair encGraph (encList encUnary)) (encList encUnary) :=
      ComputableInPolyTime.range.comp hk
    have hinner : ComputableInPolyTime
        (fun q : (Graph × List ℕ) × ℕ =>
          (List.range q.1.1.distinctVertices.length).map fun j =>
            q.1.1.adjBool
              (q.1.1.distinctVertices.getD (q.1.2.getD q.2 0) 0)
              (q.1.1.distinctVertices.getD (q.1.2.getD j 0) 0))
        (encPair (encPair encGraph (encList encUnary)) encUnary) (encList encBool) := by
      refine ComputableInPolyTime.mapWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_
      have hG : ComputableInPolyTime (fun r : ((Graph × List ℕ) × ℕ) × ℕ => r.1.1.1)
          (encPair (encPair (encPair encGraph (encList encUnary)) encUnary) encUnary) encGraph :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hhs' : ComputableInPolyTime
          (fun r : ((Graph × List ℕ) × ℕ) × ℕ => r.1.1.1.distinctVertices)
          (encPair (encPair (encPair encGraph (encList encUnary)) encUnary) encUnary)
          (encList encNat) :=
        Graph.computableInPolyTime_distinctVertices.comp hG
      have hσ : ComputableInPolyTime (fun r : ((Graph × List ℕ) × ℕ) × ℕ => r.1.1.2)
          (encPair (encPair (encPair encGraph (encList encUnary)) encUnary) encUnary)
          (encList encUnary) :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hi : ComputableInPolyTime (fun r : ((Graph × List ℕ) × ℕ) × ℕ => r.1.2)
          (encPair (encPair (encPair encGraph (encList encUnary)) encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hj : ComputableInPolyTime (fun r : ((Graph × List ℕ) × ℕ) × ℕ => r.2)
          (encPair (encPair (encPair encGraph (encList encUnary)) encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hu : ComputableInPolyTime
          (fun r : ((Graph × List ℕ) × ℕ) × ℕ =>
            r.1.1.1.distinctVertices.getD (r.1.1.2.getD r.1.2 0) 0)
          (encPair (encPair (encPair encGraph (encList encUnary)) encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput hhs'
          (ComputableInPolyTime.listGetDWithInput hσ hi 0) 0
      have hv : ComputableInPolyTime
          (fun r : ((Graph × List ℕ) × ℕ) × ℕ =>
            r.1.1.1.distinctVertices.getD (r.1.1.2.getD r.2 0) 0)
          (encPair (encPair (encPair encGraph (encList encUnary)) encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput hhs'
          (ComputableInPolyTime.listGetDWithInput hσ hj 0) 0
      exact Graph.computableInPolyTime_adjBool_comp hG hu hv
    exact ComputableInPolyTime.flatMapWithInput hrng hinner
  -- Convert `encList encBool` output to `encBits`
  have hconv : ComputableInPolyTime (id : List Bool → List Bool) (encList encBool) encBits := by
    have hfold : ComputableInPolyTime
        (fun bs : List Bool => bs.foldl (fun acc b => acc ++ [b]) [])
        (encList encBool) encBits := by
      refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encList encBool)
        (encB := encBits) (list := id) (init := fun _ => [])
        (step := fun acc b => acc ++ [b])
        ComputableInPolyTime.id' (ComputableInPolyTime.const [])
        (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst _ _)
          (ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.snd encBits encBool)
            fun _ => rfl))
        (B := fun bs => (encList encBool bs).length)
        (PolyBounded.of_forall_le 1 1 fun bs => by simp)
        fun bs i _ => ?_
      have hlen : ((bs.take i).foldl (fun acc b => acc ++ [b]) []).length =
          (bs.take i).length := by
        have hgen : ∀ (l : List Bool) (acc : List Bool),
            (l.foldl (fun a b => a ++ [b]) acc).length = acc.length + l.length := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons x xs ih =>
            intro acc
            rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
            omega
        simpa using hgen (bs.take i) []
      change ((bs.take i).foldl (fun acc b => acc ++ [b]) []).length ≤ (encList encBool bs).length
      rw [hlen, List.length_take]
      have hbl : bs.length ≤ (encList encBool bs).length :=
        length_le_length_encList encBool bs
      omega
    have heq : (id : List Bool → List Bool) =
        fun bs => bs.foldl (fun acc b => acc ++ [b]) [] := by
      funext bs
      have hgen : ∀ (l acc : List Bool), l.foldl (fun a b => a ++ [b]) acc = acc ++ l := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih => intro acc; simp [ih, List.append_assoc]
      simpa using (hgen bs []).symm
    rw [heq]; exact hfold
  exact hconv.comp hlist

private theorem computableInPolyTime_cliqueExpansion :
    ComputableInPolyTime (fun p : (Graph × Graph) × List Bool => cliqueExpansion p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encGraph) encBits) encCliqueInstance := by
  unfold cliqueExpansion
  have hH : ComputableInPolyTime (fun p : (Graph × Graph) × List Bool => p.1.1)
      (encPair (encPair encGraph encGraph) encBits) encGraph :=
    (ComputableInPolyTime.fst encGraph encGraph).comp (ComputableInPolyTime.fst _ _)
  have hG : ComputableInPolyTime (fun p : (Graph × Graph) × List Bool => p.1.2)
      (encPair (encPair encGraph encGraph) encBits) encGraph :=
    (ComputableInPolyTime.snd encGraph encGraph).comp (ComputableInPolyTime.fst _ _)
  have hmat : ComputableInPolyTime (fun p : (Graph × Graph) × List Bool => p.2)
      (encPair (encPair encGraph encGraph) encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hk : ComputableInPolyTime
      (fun p : (Graph × Graph) × List Bool => p.1.1.distinctVertices.length)
      (encPair (encPair encGraph encGraph) encBits) encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp
      (Graph.computableInPolyTime_distinctVertices.comp hH)
  have hgs : ComputableInPolyTime
      (fun p : (Graph × Graph) × List Bool => p.1.2.distinctVertices)
      (encPair (encPair encGraph encGraph) encBits) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime
      (fun p : (Graph × Graph) × List Bool => p.1.2.distinctVertices.length)
      (encPair (encPair encGraph encGraph) encBits) encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hgs
  have hrk : ComputableInPolyTime
      (fun p : (Graph × Graph) × List Bool => List.range p.1.1.distinctVertices.length)
      (encPair (encPair encGraph encGraph) encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp hk
  have hrn : ComputableInPolyTime
      (fun p : (Graph × Graph) × List Bool => List.range p.1.2.distinctVertices.length)
      (encPair (encPair encGraph encGraph) encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  have hverts : ComputableInPolyTime
      (fun p : (Graph × Graph) × List Bool =>
        (List.range p.1.1.distinctVertices.length).flatMap fun i =>
          (List.range p.1.2.distinctVertices.length).map fun u =>
            i * (p.1.2.distinctVertices.length + 1) + u)
      (encPair (encPair encGraph encGraph) encBits) (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    refine ComputableInPolyTime.mapWithInput (hrn.comp (ComputableInPolyTime.fst _ _)) ?_
    let encR := encPair (encPair (encPair (encPair encGraph encGraph) encBits) encUnary) encUnary
    have hi : ComputableInPolyTime (fun r : (((Graph × Graph) × List Bool) × ℕ) × ℕ => r.1.2)
        encR encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hu : ComputableInPolyTime (fun r : (((Graph × Graph) × List Bool) × ℕ) × ℕ => r.2)
        encR encUnary :=
      ComputableInPolyTime.snd _ _
    have hn' : ComputableInPolyTime
        (fun r : (((Graph × Graph) × List Bool) × ℕ) × ℕ => r.1.1.1.2.distinctVertices.length)
        encR encUnary :=
      hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hi
          (ComputableInPolyTime.unary_add' hn' (ComputableInPolyTime.const 1)))
        hu)
  have hedges : ComputableInPolyTime
      (fun p : (Graph × Graph) × List Bool =>
        (List.range p.1.1.distinctVertices.length).flatMap fun i =>
          (List.range p.1.1.distinctVertices.length).flatMap fun j =>
            (List.range p.1.2.distinctVertices.length).flatMap fun u =>
              ((List.range p.1.2.distinctVertices.length).filter fun v =>
                decide (i < j) && decide (u < v) &&
                  (!(p.2.getD (i * p.1.1.distinctVertices.length + j) false) ||
                    p.1.2.adjBool (p.1.2.distinctVertices.getD u 0)
                      (p.1.2.distinctVertices.getD v 0))).map
                fun v => (i * (p.1.2.distinctVertices.length + 1) + u,
                  j * (p.1.2.distinctVertices.length + 1) + v))
      (encPair (encPair encGraph encGraph) encBits) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    refine ComputableInPolyTime.flatMapWithInput (hrk.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    -- State at this level: s = (((p, i), j), u)
    let encS := encPair (encPair (encPair (encPair (encPair encGraph encGraph) encBits)
      encUnary) encUnary) encUnary
    have hp : ComputableInPolyTime
        (fun s : ((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ => s.1.1.1) encS
        (encPair (encPair encGraph encGraph) encBits) :=
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime
        (fun s : ((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ => s.1.1.2) encS encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hj : ComputableInPolyTime
        (fun s : ((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ => s.1.2) encS encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hu : ComputableInPolyTime
        (fun s : ((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ => s.2) encS encUnary :=
      ComputableInPolyTime.snd _ _
    have hfilt : ComputableInPolyTime
        (fun s : ((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ =>
          (List.range s.1.1.1.1.2.distinctVertices.length).filter fun v =>
            decide (s.1.1.2 < s.1.2) && decide (s.2 < v) &&
              (!(s.1.1.1.2.getD (s.1.1.2 * s.1.1.1.1.1.distinctVertices.length + s.1.2) false) ||
                s.1.1.1.1.2.adjBool (s.1.1.1.1.2.distinctVertices.getD s.2 0)
                  (s.1.1.1.1.2.distinctVertices.getD v 0)))
        encS (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrn.comp hp) ?_
      have hp' := hp.comp (ComputableInPolyTime.fst encS encUnary)
      have hi' := hi.comp (ComputableInPolyTime.fst encS encUnary)
      have hj' := hj.comp (ComputableInPolyTime.fst encS encUnary)
      have hu' := hu.comp (ComputableInPolyTime.fst encS encUnary)
      have hv' : ComputableInPolyTime
          (fun t : (((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => t.2)
          (encPair encS encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hij : ComputableInPolyTime
          (fun t : (((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
            decide (t.1.1.1.2 < t.1.1.2))
          (encPair encS encUnary) encBool :=
        ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp hi')
          (ComputableInPolyTime.unary_to_binary.comp hj')
      have huv : ComputableInPolyTime
          (fun t : (((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
            decide (t.1.2 < t.2))
          (encPair encS encUnary) encBool :=
        ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp hu')
          (ComputableInPolyTime.unary_to_binary.comp hv')
      have hidx : ComputableInPolyTime
          (fun t : (((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
            t.1.1.1.2 * t.1.1.1.1.1.1.distinctVertices.length + t.1.1.2)
          (encPair encS encUnary) encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' hi' (hk.comp hp')) hj'
      have hnotm : ComputableInPolyTime
          (fun t : (((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
            !(t.1.1.1.1.2.getD (t.1.1.1.2 * t.1.1.1.1.1.1.distinctVertices.length + t.1.1.2) false))
          (encPair encS encUnary) encBool :=
        ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.bitsGetDWithInput (hmat.comp hp') hidx false)
      have hadj : ComputableInPolyTime
          (fun t : (((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
            t.1.1.1.1.1.2.adjBool
              (t.1.1.1.1.1.2.distinctVertices.getD t.1.2 0)
              (t.1.1.1.1.1.2.distinctVertices.getD t.2 0))
          (encPair encS encUnary) encBool :=
        Graph.computableInPolyTime_adjBool_comp (hG.comp hp')
          (ComputableInPolyTime.listGetDWithInput (hgs.comp hp') hu' 0)
          (ComputableInPolyTime.listGetDWithInput (hgs.comp hp') hv' 0)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hij huv)
        (ComputableInPolyTime.bool_or' hnotm hadj)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hp' := hp.comp (ComputableInPolyTime.fst encS encUnary)
    have hi' := hi.comp (ComputableInPolyTime.fst encS encUnary)
    have hj' := hj.comp (ComputableInPolyTime.fst encS encUnary)
    have hu' := hu.comp (ComputableInPolyTime.fst encS encUnary)
    have hv' : ComputableInPolyTime
        (fun t : (((((Graph × Graph) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => t.2)
        (encPair encS encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hn1 := ComputableInPolyTime.unary_add' (hn.comp hp') (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi' hn1) hu'))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hj' hn1) hv'))
  have hgraph : ComputableInPolyTime
      (fun p : (Graph × Graph) × List Bool => (cliqueExpansion p.1.1 p.1.2 p.2).graph)
      (encPair (encPair encGraph encGraph) encBits) encGraph :=
    encGraph_mk_polyTime hverts hedges
  exact encCliqueInstance_mk_polyTime hgraph (ComputableInPolyTime.unary_to_binary.comp hk)

private def permAdjMats (p : Graph × ℕ) : List (List Bool) :=
  dedupFirst ((permsBounded p.1.distinctVertices.length p.2).map (permAdjMat p.1))

private theorem computableInPolyTime_permAdjMats :
    ComputableInPolyTime permAdjMats (encPair encGraph encUnary) (encList encBits) := by
  unfold permAdjMats
  let encP := encPair encGraph encUnary
  let encL := encList encUnary
  have hH : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encP encGraph :=
    ComputableInPolyTime.fst encGraph encUnary
  have hk : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
      encP encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp
      (Graph.computableInPolyTime_distinctVertices.comp hH)
  have hperms : ComputableInPolyTime
      (fun p : Graph × ℕ => permsBounded p.1.distinctVertices.length p.2)
      encP (encList encL) :=
    computableInPolyTime_permsBounded.comp (hk.prod (ComputableInPolyTime.snd encGraph encUnary))
  have hmats0 : ComputableInPolyTime
      (fun p : Graph × ℕ => (permsBounded p.1.distinctVertices.length p.2).map (permAdjMat p.1))
      encP (encList encBits) := by
    have hproj : ComputableInPolyTime (fun q : (Graph × ℕ) × List ℕ => (q.1.1, q.2))
        (encPair encP encL) (encPair encGraph encL) :=
      (hH.comp (ComputableInPolyTime.fst encP encL)).prod (ComputableInPolyTime.snd encP encL)
    have hf : ComputableInPolyTime (fun q : (Graph × ℕ) × List ℕ => permAdjMat q.1.1 q.2)
        (encPair encP encL) encBits := by
      change ComputableInPolyTime
        ((fun p : Graph × List ℕ => permAdjMat p.1 p.2) ∘
          fun q : (Graph × ℕ) × List ℕ => (q.1.1, q.2))
        (encPair encP encL) encBits
      exact computableInPolyTime_permAdjMat.comp hproj
    exact ComputableInPolyTime.mapWithInput
      (f := fun (p : Graph × ℕ) (σ : List ℕ) => permAdjMat p.1 σ) hperms hf
  exact (computableInPolyTime_dedupFirst encBits).comp hmats0

/-- Raw query list on `SubInstance × ℕ` (independent of `ℋ`). -/
private def paritySubQueriesRaw (p : SubInstance × ℕ) : List CliqueInstance :=
  (permAdjMats (p.1.pattern, p.2)).map fun mat => cliqueExpansion p.1.pattern p.1.host mat

private theorem computableInPolyTime_paritySubQueriesRaw :
    ComputableInPolyTime paritySubQueriesRaw
      (encPair encSubInstance encUnary) (encList encCliqueInstance) := by
  let encGG := encPair encGraph encGraph
  let encQ := encPair encGG encUnary
  have hpair : ComputableInPolyTime
      (fun q : (Graph × Graph) × ℕ =>
        (permAdjMats (q.1.1, q.2)).map fun mat => cliqueExpansion q.1.1 q.1.2 mat)
      encQ (encList encCliqueInstance) := by
    have hmats : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => permAdjMats (q.1.1, q.2))
        encQ (encList encBits) :=
      computableInPolyTime_permAdjMats.comp
        (((ComputableInPolyTime.fst encGraph encGraph).comp
          (ComputableInPolyTime.fst encGG encUnary)).prod
            (ComputableInPolyTime.snd encGG encUnary))
    have hproj : ComputableInPolyTime
        (fun r : ((Graph × Graph) × ℕ) × List Bool => (r.1.1, r.2))
        (encPair encQ encBits) (encPair encGG encBits) :=
      ((ComputableInPolyTime.fst encGG encUnary).comp
        (ComputableInPolyTime.fst encQ encBits)).prod (ComputableInPolyTime.snd encQ encBits)
    have hf : ComputableInPolyTime
        (fun r : ((Graph × Graph) × ℕ) × List Bool => cliqueExpansion r.1.1.1 r.1.1.2 r.2)
        (encPair encQ encBits) encCliqueInstance := by
      change ComputableInPolyTime
        ((fun p : (Graph × Graph) × List Bool => cliqueExpansion p.1.1 p.1.2 p.2) ∘
          fun r : ((Graph × Graph) × ℕ) × List Bool => (r.1.1, r.2))
        (encPair encQ encBits) encCliqueInstance
      exact computableInPolyTime_cliqueExpansion.comp hproj
    exact ComputableInPolyTime.mapWithInput
      (f := fun (q : (Graph × Graph) × ℕ) (mat : List Bool) => cliqueExpansion q.1.1 q.1.2 mat)
      hmats hf
  have htoPair : ComputableInPolyTime
      (fun p : SubInstance × ℕ => ((p.1.pattern, p.1.host), p.2))
      (encPair encSubInstance encUnary) encQ :=
    ((encSubInstance_pattern_polyTime (ComputableInPolyTime.fst encSubInstance encUnary)).prod
      (encSubInstance_host_polyTime (ComputableInPolyTime.fst encSubInstance encUnary))).prod
      (ComputableInPolyTime.snd encSubInstance encUnary)
  change ComputableInPolyTime
    ((fun q : (Graph × Graph) × ℕ =>
      (permAdjMats (q.1.1, q.2)).map fun mat => cliqueExpansion q.1.1 q.1.2 mat) ∘
      fun p : SubInstance × ℕ => ((p.1.pattern, p.1.host), p.2))
    (encPair encSubInstance encUnary) (encList encCliqueInstance)
  exact hpair.comp htoPair

/-- Non-adaptive XOR parameterised reduction from `⊕Sub(ℋ)` to `⊕Clique` for any graph class `ℋ`. -/
noncomputable def paritySub_fptQueryList_parityClique (ℋ : Set Graph) :
    FPTQueryListReduction (encSubInstanceOn ℋ) encCliqueInstance
      (paramSub ℋ) CliqueInstance.m (ParitySub ℋ) ParityClique :=
  FPTQueryListReduction.of_xor
    (queries := fun p => paritySubQueriesRaw (p.1.1, p.2))
    (f := Nat.factorial) (g := id)
    isComputable_nat_factorial (isComputable_id encNat)
    (computableInPolyTime_paritySubQueriesRaw.comp
      (ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.id' (encIn := encPair (encSubInstanceOn ℋ) encUnary))
        fun _ => rfl))
    (by
      classical
      intro a pad hpad
      have hk_le : a.1.pattern.distinctVertices.length ≤ paramSub ℋ a := by
        rw [paramSub_def, graphSize_def, Graph.length_distinctVertices]
        have h1 := a.1.pattern.vertices.toFinset_card_le; omega
      have hcount := subgraphCount_eq_sum_cliqueExpansion a.1.pattern a.1.host
        ((Nat.factorial_le hk_le).trans hpad)
      dsimp only at hcount
      set mats := permAdjMats (a.1.pattern, pad)
      have hodd : ∀ (l : List (List Bool)) (f : List Bool → ℕ),
          Odd (l.map f).sum ↔ Odd (l.countP fun m => decide (Odd (f m))) := by
        intro l f
        induction l with
        | nil => simp
        | cons m ms ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, Nat.odd_iff] at ih ⊢
          by_cases hm : f m % 2 = 1 <;> simp [hm] <;> omega
      change Odd ((mats.map fun mat => cliqueExpansion a.1.pattern a.1.host mat).countP
        fun b => decide (b ∈ ParityClique)) ↔
        Odd (subgraphCount a.1.pattern.induced a.1.host.induced)
      rw [hcount, hodd, List.countP_map]
      have hcp : mats.countP ((fun b => decide (b ∈ ParityClique)) ∘
            fun mat => cliqueExpansion a.1.pattern a.1.host mat) =
          mats.countP (fun m => decide (Odd (subgraphCount
            (⊤ : SimpleGraph (Fin a.1.pattern.distinctVertices.length))
            (cliqueExpansion a.1.pattern a.1.host m).graph.induced))) := by
        apply List.countP_congr; intro m _
        rw [Function.comp_apply, decide_eq_true_iff, decide_eq_true_iff]
        rfl
      rw [hcp]; rfl)
    (by
      intro a _ _ b hb
      simp only [paritySubQueriesRaw, List.mem_map] at hb
      rcases hb with ⟨mat, _, rfl⟩
      change a.1.pattern.distinctVertices.length ≤ graphSize a.1.pattern
      rw [graphSize_def, Graph.length_distinctVertices]
      have h1 := a.1.pattern.vertices.toFinset_card_le; omega)

/-- Every parameterised subgraph counting problem `⊕Sub(ℋ)` lies in `⊕W[1]`:
`⊕Sub(ℋ) ≤^{fpt}_T ⊕Clique`. -/
theorem paritySub_in_parityW1 (ℋ : Set Graph) :
    FPTTuringReducible (encSubInstanceOn ℋ) encCliqueInstance
      (paramSub ℋ) CliqueInstance.m (ParitySub ℋ) ParityClique :=
  (paritySub_fptQueryList_parityClique ℋ).toFPTTuringReducible

end ParityW1Containment

end Papers.arxiv_2301_01696
