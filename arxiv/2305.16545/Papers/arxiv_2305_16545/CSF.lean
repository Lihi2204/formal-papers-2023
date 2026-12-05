module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Coleman, David Torres Ramos, Vihan
   Lakshman, Chen Luo, Anshumali Shrivastava, "CARAMEL: A Succinct Read-Only Lookup Table via
   Compressed Static Functions", arXiv:2305.16545, https://arxiv.org/abs/2305.16545. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2305_16545.CodingEntropy
public import Papers.arxiv_2305_16545.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CARAMEL: Linear-System CSFs, Bloom-Enhanced CSFs, and Matrix Lookup Arrays

This module formalizes the concrete data structures and space/query guarantees of CARAMEL
(`arXiv:2305.16545`):

* **Linear-System CSF** (`LinearSystemCSF`, `main.tex:260-299`): binary linear system over
  `ZMod 2` with shifted hash lookups and prefix-free `CodeTree` decoding, proving lossless
  static-function evaluation (`LinearSystemCSF.eval_eq_of_solves`), full-row-rank solvability
  (`exists_solVec_of_surjective_mulVecLin`), Theorem 1 (`\label{thm:csf_size}`, `main.tex:296-299`),
  and constant-in-`N` query probe complexity (`LinearSystemCSF.evalSteps_le_maxDepth`).
* **Bloom Filter & Bloom-Enhanced CSF** (`BloomFilter`, `BloomEnhancedCSF`, `main.tex:328-371`):
  concrete bit-array Bloom filter with proved
  zero-false-negatives (`BloomFilter.query_build_of_mem`), lossless prefiltered retrieval
  (`BloomEnhancedCSF.eval_eq`), and a formalization-note counterexample for the literal
  `K_C = K \ K_B` pseudocode typo in Algorithm 1 (`main.tex:350`).
* **CARAMEL Matrix Array & Corollary 1** (`CaramelArray`, `main.tex:467-468`): per-column array of
  plain or Bloom-enhanced CSFs with lossless lookup (`CaramelArray.lookup_eq`), constant entry-query
  probes, sharp Huffman space bound (`caramel_space_huffman`), `O(N ∑_i H₀(A_i))` bound under
  positive entropy floor or dyadic lengths (`caramel_space_bigO_entropy`,
  `caramel_space_dyadic_exact`), formalization-note counterexample on skewed columns
  (`skewed_column_exceeds_O_entropy`), and concrete non-degenerate inhabitants.
-/

public section

namespace Papers.arxiv_2305_16545

open Cslib.Algorithms.Lean.Huffman
open scoped BigOperators

section LinearSystemCSF

variable {U Val : Type*}

/-- A linear-system-based Compressed Static Function over `ZMod 2` (`main.tex:260-299`):
stores a binary solution vector `solVec : Fin tableLen → ZMod 2`, `numHashes` hash functions
`hashes`, a prefix-free decoding tree `codeTree`, and its codebook storage cost `codebookBits`. -/
@[ext]
structure LinearSystemCSF (U Val : Type*) where
  /-- Length of the binary solution vector `g ∈ (ZMod 2)^tableLen`. -/
  tableLen : ℕ
  /-- Number of hash functions `s` per bit equation (e.g. `s = 3`). -/
  numHashes : ℕ
  /-- Hash functions mapping keys to indices in `Fin tableLen`. -/
  hashes : Fin numHashes → U → Fin tableLen
  /-- Binary solution vector `g` of the `ZMod 2` linear system. -/
  solVec : Fin tableLen → ZMod 2
  /-- Prefix-free binary decoding tree representing the instantaneous code `e`. -/
  codeTree : CodeTree Val
  /-- Space (in bits) to store the codebook for `codeTree` (`D_V + D_e`). -/
  codebookBits : ℕ

/-- Evaluate the `offset`-th encoded bit of key `k` by XORing `solVec` at the shifted hash
positions `(h_r(k) + offset) mod tableLen` (`main.tex:292`). -/
def LinearSystemCSF.bitAt (csf : LinearSystemCSF U Val) (k : U) (offset : ℕ) : Bool :=
  if h : 0 < csf.tableLen then
    let xorSum : ZMod 2 :=
      ∑ r : Fin csf.numHashes,
        csf.solVec ⟨((csf.hashes r k).val + offset) % csf.tableLen, Nat.mod_lt _ h⟩
    decide (xorSum = 1)
  else
    false

/-- Walk a prefix-free `CodeTree` from bit offset `offset` using `csf.bitAt k`. -/
def LinearSystemCSF.walkTree (csf : LinearSystemCSF U Val) (k : U) :
    CodeTree Val → ℕ → Val
  | .leaf v, _ => v
  | .branch l r, offset =>
    if csf.bitAt k offset then csf.walkTree k r (offset + 1)
    else csf.walkTree k l (offset + 1)

/-- Number of bit probes performed while walking `T` from `offset`. -/
def LinearSystemCSF.walkSteps (csf : LinearSystemCSF U Val) (k : U) :
    CodeTree Val → ℕ → ℕ
  | .leaf _, _ => 0
  | .branch l r, offset =>
    1 + if csf.bitAt k offset then csf.walkSteps k r (offset + 1)
        else csf.walkSteps k l (offset + 1)

/-- Evaluate the compressed static function on key `k` (`main.tex:292`). -/
def LinearSystemCSF.eval (csf : LinearSystemCSF U Val) (k : U) : Val :=
  csf.walkTree k csf.codeTree 0

/-- Total storage size in bits: length of `solVec` plus codebook storage (`main.tex:297`). -/
def LinearSystemCSF.bitSize (csf : LinearSystemCSF U Val) : ℕ :=
  csf.tableLen + csf.codebookBits

/-- Maximum number of `solVec` bit accesses performed by a single `eval` query. -/
def LinearSystemCSF.maxTableProbes (csf : LinearSystemCSF U Val) : ℕ :=
  csf.numHashes * csf.codeTree.maxDepth

/-- `csf.SolvesLinearSystem K v` asserts that for every key `k ∈ K`, `v k` has a codeword `cw` in
`csf.codeTree.codewords` whose every bit `cw[j]` is reproduced by `csf.bitAt k j`
(i.e. `solVec` solves the binary linear system of `main.tex:264-292`). -/
def LinearSystemCSF.SolvesLinearSystem (csf : LinearSystemCSF U Val)
    (K : Finset U) (v : U → Val) : Prop :=
  ∀ k ∈ K, ∃ cw : List Bool, (v k, cw) ∈ csf.codeTree.codewords ∧
    ∀ (j : ℕ) (hj : j < cw.length), csf.bitAt k j = cw[j]

private theorem walkTree_eq_of_mem_codewords (csf : LinearSystemCSF U Val) (k : U)
    (T : CodeTree Val) (offset : ℕ) {x : Val} {cw : List Bool}
    (hmem : (x, cw) ∈ T.codewords)
    (hbits : ∀ (j : ℕ) (hj : j < cw.length), csf.bitAt k (offset + j) = cw[j]) :
    csf.walkTree k T offset = x := by
  induction T generalizing offset cw with
  | leaf a =>
    simp only [CodeTree.codewords, List.mem_singleton, Prod.mk.injEq] at hmem
    simpa [LinearSystemCSF.walkTree] using hmem.1.symm
  | branch l r ihl ihr =>
    simp only [CodeTree.codewords, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨⟨a, tail⟩, ha, heq⟩ | ⟨⟨a, tail⟩, ha, heq⟩
    · injection heq with hax hcw
      subst hax; subst hcw
      have h0 : csf.bitAt k offset = false := by
        have h := hbits 0 (by simp)
        simpa only [Nat.add_zero, List.getElem_cons_zero] using h
      simp only [LinearSystemCSF.walkTree, h0, Bool.false_eq_true, ↓reduceIte]
      refine ihl (offset + 1) ha fun j hj => ?_
      have hstep := hbits (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep
    · injection heq with hax hcw
      subst hax; subst hcw
      have h0 : csf.bitAt k offset = true := by
        have h := hbits 0 (by simp)
        simpa only [Nat.add_zero, List.getElem_cons_zero] using h
      simp only [LinearSystemCSF.walkTree, h0, ↓reduceIte]
      refine ihr (offset + 1) ha fun j hj => ?_
      have hstep := hbits (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep

/-- **Lossless CSF Retrieval**: whenever `csf` solves the binary linear system on `(K, v)`,
`csf.eval` is a valid static function satisfying `csf.eval k = v k` for all `k ∈ K`. -/
theorem LinearSystemCSF.eval_eq_of_solves (csf : LinearSystemCSF U Val)
    {K : Finset U} {v : U → Val} (hsol : csf.SolvesLinearSystem K v) :
    IsStaticFunction K v csf.eval := by
  rw [isStaticFunction_iff]
  intro k hk
  rcases hsol k hk with ⟨cw, hmem, hbits⟩
  exact walkTree_eq_of_mem_codewords csf k csf.codeTree 0 hmem (by simpa using hbits)

/-- **Query Step Bound (`O(1)` in `N`)**: walking `T` reads at most `T.maxDepth` encoded bits,
completely independent of the number of stored keys `N`. -/
theorem LinearSystemCSF.walkSteps_le_maxDepth (csf : LinearSystemCSF U Val) (k : U)
    (T : CodeTree Val) (offset : ℕ) :
    csf.walkSteps k T offset ≤ T.maxDepth := by
  induction T generalizing offset with
  | leaf _ => simp [LinearSystemCSF.walkSteps, CodeTree.maxDepth]
  | branch l r ihl ihr =>
    simp only [LinearSystemCSF.walkSteps, CodeTree.maxDepth]
    split_ifs
    · have := ihr (offset + 1); omega
    · have := ihl (offset + 1); omega

/-- **Linear-System Solvability over `ZMod 2`** (`main.tex:262-294`): whenever the binary equation
matrix `M : Matrix (Fin numEqs) (Fin tableLen) (ZMod 2)` has surjective row-evaluation map
(full row rank), there exists a solution vector `g : Fin tableLen → ZMod 2` for every bit
vector `rhs`. -/
theorem exists_solVec_of_surjective_mulVecLin {numEqs tableLen : ℕ}
    (M : Matrix (Fin numEqs) (Fin tableLen) (ZMod 2))
    (hsurj : Function.Surjective (Matrix.mulVecLin M))
    (rhs : Fin numEqs → ZMod 2) :
    ∃ g : Fin tableLen → ZMod 2, M.mulVec g = rhs :=
  hsurj rhs

/-- Exact conversion between summing code lengths over keys `k ∈ K` and summing over the value
multiset `V = valueMultiset K v` weighted by symbol counts. -/
theorem sum_key_length_eq_sum_multiset_count [DecidableEq Val]
    (K : Finset U) (v : U → Val) (len : Val → ℕ) :
    ∑ k ∈ K, len (v k) =
      ∑ x ∈ (valueMultiset K v).toFinset, (valueMultiset K v).count x * len x := by
  rw [toFinset_valueMultiset,
    ← Finset.sum_fiberwise_of_maps_to (g := v) (t := K.image v)
      (fun k hk => Finset.mem_image_of_mem v hk)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [count_valueMultiset]
  have hcongr : ∑ k ∈ K.filter (fun k => v k = x), len (v k) =
      ∑ _k ∈ K.filter (fun k => v k = x), len x :=
    Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]

/-- **Theorem 1 (`\label{thm:csf_size}`, `main.tex:296-299`)**: for a prefix-free encoding `e` of
`V = valueMultiset K v` with code lengths `l_e(x) = (e x).length`, a `LinearSystemCSF` whose
solution vector occupies at most `δ_s * ∑_{k ∈ K} l_e(v k)` bits has total bit size at most
`δ_s * ∑_{x ∈ supp(V)} #(x) * l_e(x) + codebookBits`. -/
theorem csf_size [DecidableEq Val] {K : Finset U} {v : U → Val}
    {e : Val → List Bool} {δ_s : ℝ} {csf : LinearSystemCSF U Val}
    (htable : (csf.tableLen : ℝ) ≤ δ_s * (∑ k ∈ K, ((e (v k)).length : ℝ))) :
    (csf.bitSize : ℝ) ≤
      δ_s * (∑ x ∈ (valueMultiset K v).toFinset,
        ((valueMultiset K v).count x : ℝ) * ((e x).length : ℝ)) +
      (csf.codebookBits : ℝ) := by
  have hsum : (∑ k ∈ K, ((e (v k)).length : ℝ)) =
      ∑ x ∈ (valueMultiset K v).toFinset,
        ((valueMultiset K v).count x : ℝ) * ((e x).length : ℝ) := by
    exact_mod_cast sum_key_length_eq_sum_multiset_count K v (fun x => (e x).length)
  rw [LinearSystemCSF.bitSize, Nat.cast_add, ← hsum]
  linarith

/-- **Huffman-Coded CSF Entropy Space Bound** (`main.tex:296-301`): when a `LinearSystemCSF` uses
a Huffman code tree `T` for the nonempty value multiset `V = valueMultiset K v` with expansion
factor `δ_s ≥ 0`, its bit size is bounded by `δ_s * N * (H₀(V) + 1) + codebookBits`. -/
theorem csf_size_huffman {U Val : Type} [DecidableEq Val] {K : Finset U} (hK : K.Nonempty)
    {v : U → Val} {δ_s : ℝ} (hδ : 0 ≤ δ_s) {csf : LinearSystemCSF U Val}
    (hT : huffman (fun x => (valueMultiset K v).count x) (valueMultiset K v).toFinset.toList =
      some csf.codeTree)
    (htable : (csf.tableLen : ℝ) ≤
      δ_s * ((csf.codeTree.weightedPathLength (fun x => (valueMultiset K v).count x) : ℕ) : ℝ)) :
    (csf.bitSize : ℝ) ≤
      δ_s * ((K.card : ℝ) * (empiricalEntropy (valueMultiset K v) + 1)) +
      (csf.codebookBits : ℝ) := by
  have hV_ne : valueMultiset K v ≠ 0 := by
    intro h0
    have hc := congrArg Multiset.card h0
    simp only [card_valueMultiset, Multiset.card_zero] at hc
    exact hK.ne_empty (Finset.card_eq_zero.mp hc)
  have hent := huffman_weightedPathLength_lt_entropy_add_one hV_ne hT
  rw [card_valueMultiset] at hent
  have hmul := mul_le_mul_of_nonneg_left (le_of_lt hent) hδ
  rw [LinearSystemCSF.bitSize, Nat.cast_add]
  linarith

end LinearSystemCSF

section BloomFilterAndEnhancedCSF

variable {U Val : Type*}

/-- Concrete bit-array Bloom filter (`main.tex:342-347, 479`). -/
@[ext]
structure BloomFilter (U : Type*) where
  /-- Number of bits `b` in the Bloom filter array. -/
  numBits : ℕ
  /-- Number of hash functions. -/
  numHashes : ℕ
  /-- Hash functions mapping keys to bit positions. -/
  hashes : Fin numHashes → U → Fin numBits
  /-- Underlying bit array. -/
  bits : Fin numBits → Bool

/-- Construct a Bloom filter inserting every key in `S : Finset U` (`main.tex:344-347`). -/
def BloomFilter.build {numBits numHashes : ℕ}
    (hashes : Fin numHashes → U → Fin numBits) (S : Finset U) : BloomFilter U where
  numBits := numBits
  numHashes := numHashes
  hashes := hashes
  bits := fun b => decide (∃ k ∈ S, ∃ r : Fin numHashes, hashes r k = b)

/-- Query membership in a Bloom filter: returns `true` iff all `numHashes` bit positions are set. -/
def BloomFilter.query (bf : BloomFilter U) (k : U) : Bool :=
  decide (∀ r : Fin bf.numHashes, bf.bits (bf.hashes r k) = true)

/-- **Zero False Negatives of Bloom Filters**: every key inserted into `BloomFilter.build hashes S`
queries `true`. -/
theorem BloomFilter.query_build_of_mem {numBits numHashes : ℕ}
    (hashes : Fin numHashes → U → Fin numBits) {S : Finset U} {k : U} (hk : k ∈ S) :
    (BloomFilter.build hashes S).query k = true := by
  simp only [BloomFilter.query, BloomFilter.build, decide_eq_true_eq]
  intro r
  exact ⟨k, hk, r, rfl⟩

/-- A Bloom-enhanced Compressed Static Function (`main.tex:341-352, 370`): stores the dominant
value `mode = v₀`, a Bloom filter `filter` indexing non-dominant keys, and a fallback `csf`
covering all keys for which `filter.query k = true`. -/
@[ext]
structure BloomEnhancedCSF (U Val : Type*) where
  /-- Most frequent ("dominating") value `v₀`. -/
  mode : Val
  /-- Pre-filter Bloom filter storing `{k ∈ K | v(k) ≠ mode}`. -/
  filter : BloomFilter U
  /-- Fallback CSF storing `(k, v(k))` for all `k ∈ K` with `filter.query k = true`. -/
  csf : LinearSystemCSF U Val

/-- Query a Bloom-enhanced CSF (`main.tex:370`): if the Bloom filter returns `true`, query `csf`;
otherwise return the stored dominant value `mode`. -/
def BloomEnhancedCSF.eval (bcsf : BloomEnhancedCSF U Val) (k : U) : Val :=
  if bcsf.filter.query k then bcsf.csf.eval k else bcsf.mode

/-- Total bit size of a Bloom-enhanced CSF: Bloom filter bit array plus fallback CSF bits. -/
def BloomEnhancedCSF.bitSize (bcsf : BloomEnhancedCSF U Val) : ℕ :=
  bcsf.filter.numBits + bcsf.csf.bitSize

/-- Maximum bit probes per query: Bloom filter hash checks plus fallback CSF probes. -/
def BloomEnhancedCSF.maxTableProbes (bcsf : BloomEnhancedCSF U Val) : ℕ :=
  bcsf.filter.numHashes + bcsf.csf.maxTableProbes

/-- **Lossless Retrieval for Bloom-Enhanced CSFs** (`main.tex:370`): if `filter` has no false
negatives on non-dominant keys `{k ∈ K | v(k) ≠ mode}` and `csf` solves the linear system on all
keys passing through the filter (`{k ∈ K | filter.query k = true}`, including any false positives),
then `bcsf.eval` recovers `v k` exactly for every `k ∈ K`. -/
theorem BloomEnhancedCSF.eval_eq (bcsf : BloomEnhancedCSF U Val)
    {K : Finset U} {v : U → Val}
    (hno_fn : ∀ k ∈ K, v k ≠ bcsf.mode → bcsf.filter.query k = true)
    (hsol : bcsf.csf.SolvesLinearSystem (K.filter fun k => bcsf.filter.query k = true) v) :
    IsStaticFunction K v bcsf.eval := by
  rw [isStaticFunction_iff]
  intro k hk
  unfold BloomEnhancedCSF.eval
  cases hq : bcsf.filter.query k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_contra hne
    have ht := hno_fn k hk (Ne.symm hne)
    rw [hq] at ht
    exact Bool.false_ne_true ht
  · simp only [↓reduceIte]
    have hmem : k ∈ K.filter (fun k => bcsf.filter.query k = true) :=
      Finset.mem_filter.mpr ⟨hk, hq⟩
    exact isStaticFunction_iff.mp (bcsf.csf.eval_eq_of_solves hsol) k hmem

/-- Formalization Note (Algorithm 1, `main.tex:350`):
Line 350 of Algorithm 1 writes `K_C = K \ K_B` (the keys with value `v₀`) instead of the keys
passing the Bloom filter `{k ∈ K | BF(k) = true}` described in the prose (`main.tex:370`).
When `K_C = K \ K_B` and `csf` is built on the constant-valued set `(K_C, {v₀})`, any non-dominant
key `k ∈ K_B` queries `filter.query k = true` and receives `mode ≠ v k`, breaking losslessness. -/
theorem alg1_literal_complement_fails :
    ∃ (K : Finset (Fin 3)) (v : Fin 3 → ℤ) (bcsf : BloomEnhancedCSF (Fin 3) ℤ),
      bcsf.mode = 0 ∧
      (∀ k ∈ K, v k ≠ bcsf.mode → bcsf.filter.query k = true) ∧
      bcsf.csf.SolvesLinearSystem (K.filter fun k => v k = bcsf.mode) v ∧
      ¬ IsStaticFunction K v bcsf.eval := by
  let K : Finset (Fin 3) := Finset.univ
  let v : Fin 3 → ℤ := fun k => if k = 2 then 1 else 0
  let hashesBF : Fin 1 → Fin 3 → Fin 3 := fun _ k => k
  let bf : BloomFilter (Fin 3) := BloomFilter.build hashesBF (K.filter fun k => v k ≠ 0)
  -- A minimal 0-bit CSF for the constant value `0` on `K \ K_B = {0, 1}`.
  let csf : LinearSystemCSF (Fin 3) ℤ := {
    tableLen := 0
    numHashes := 0
    hashes := fun r => Fin.elim0 r
    solVec := fun i => Fin.elim0 i
    codeTree := .leaf 0
    codebookBits := 1
  }
  let bcsf : BloomEnhancedCSF (Fin 3) ℤ := ⟨0, bf, csf⟩
  refine ⟨K, v, bcsf, rfl, ?_, ?_, ?_⟩
  · intro k hk hne
    exact BloomFilter.query_build_of_mem hashesBF (Finset.mem_filter.mpr ⟨hk, hne⟩)
  · intro k hk
    have hv0 : v k = 0 := (Finset.mem_filter.mp hk).2
    refine ⟨[], ?_, fun j hj => by simp at hj⟩
    simp [bcsf, csf, hv0, CodeTree.codewords]
  · intro hstat
    have h2 := isStaticFunction_iff.mp hstat 2 (Finset.mem_univ 2)
    have hq2 : bf.query 2 = true :=
      BloomFilter.query_build_of_mem hashesBF
        (Finset.mem_filter.mpr ⟨Finset.mem_univ 2, by simp [v]⟩)
    have heval : bcsf.eval 2 = 0 := by
      simp [BloomEnhancedCSF.eval, bcsf, hq2, LinearSystemCSF.eval, LinearSystemCSF.walkTree, csf]
    rw [heval] at h2
    simp [v] at h2

end BloomFilterAndEnhancedCSF

section CaramelArrayAndCorollary1

/-- Per-column storage in CARAMEL: either a plain `LinearSystemCSF` or a `BloomEnhancedCSF`. -/
inductive ColumnStore (U Val : Type*) : Type _
  | plain (csf : LinearSystemCSF U Val) : ColumnStore U Val
  | bloom (bcsf : BloomEnhancedCSF U Val) : ColumnStore U Val

/-- Evaluate a column store on key `k`. -/
def ColumnStore.eval {U Val : Type*} : ColumnStore U Val → U → Val
  | .plain csf, k => csf.eval k
  | .bloom bcsf, k => bcsf.eval k

/-- Total bit size of a column store. -/
def ColumnStore.bitSize {U Val : Type*} : ColumnStore U Val → ℕ
  | .plain csf => csf.bitSize
  | .bloom bcsf => bcsf.bitSize

/-- Codebook storage cost (in bits) of a column store. -/
def ColumnStore.codebookBits {U Val : Type*} : ColumnStore U Val → ℕ
  | .plain csf => csf.codebookBits
  | .bloom bcsf => bcsf.csf.codebookBits

/-- Worst-case table probes per single-column lookup. -/
def ColumnStore.maxTableProbes {U Val : Type*} : ColumnStore U Val → ℕ
  | .plain csf => csf.maxTableProbes
  | .bloom bcsf => bcsf.maxTableProbes

/-- Correctness predicate for a single column store with respect to `(K, v)`. -/
def ColumnStore.IsValidFor {U Val : Type*} (K : Finset U) (v : U → Val) :
    ColumnStore U Val → Prop
  | .plain csf => csf.SolvesLinearSystem K v
  | .bloom bcsf =>
      (∀ k ∈ K, v k ≠ bcsf.mode → bcsf.filter.query k = true) ∧
      bcsf.csf.SolvesLinearSystem (K.filter fun k => bcsf.filter.query k = true) v

theorem ColumnStore.eval_eq_of_isValidFor {U Val : Type*} {K : Finset U} {v : U → Val}
    {col : ColumnStore U Val} (hval : col.IsValidFor K v) :
    IsStaticFunction K v col.eval := by
  cases col with
  | plain csf => exact csf.eval_eq_of_solves hval
  | bloom bcsf => exact bcsf.eval_eq hval.1 hval.2

/-- **CARAMEL Matrix Lookup Table** (`main.tex:326, 467`): an array of `m` independent column
stores (each a plain or Bloom-enhanced CSF) representing an `N × m` matrix `A`. -/
@[ext]
structure CaramelArray (N m : ℕ) (Val : Type*) where
  /-- One column store per matrix column `j : Fin m`. -/
  cols : Fin m → ColumnStore (Fin N) Val

/-- Random-access entry lookup `(r, j) ↦ A_{r, j}` inspecting only column `j` (`main.tex:206, 467`).
-/
def CaramelArray.lookup {N m : ℕ} {Val : Type*} (C : CaramelArray N m Val)
    (r : Fin N) (j : Fin m) : Val :=
  (C.cols j).eval r

/-- Full row lookup `r ↦ (A_{r, 0}, ..., A_{r, m-1})` (`main.tex:206, 237`). -/
def CaramelArray.lookupRow {N m : ℕ} {Val : Type*} (C : CaramelArray N m Val)
    (r : Fin N) : Fin m → Val :=
  fun j => C.lookup r j

/-- Total storage size of CARAMEL in bits, summed across all `m` columns. -/
def CaramelArray.totalBitSize {N m : ℕ} {Val : Type*} (C : CaramelArray N m Val) : ℕ :=
  ∑ j : Fin m, (C.cols j).bitSize

/-- **Lossless CARAMEL Matrix Retrieval**: if every column store is valid for column `j` of `A`,
then `C.lookup r j = A r j` for all `(r, j)` and `C.lookupRow r = A r` for all `r`. -/
theorem CaramelArray.lookup_eq {N m : ℕ} {Val : Type*} (A : Matrix (Fin N) (Fin m) Val)
    (C : CaramelArray N m Val)
    (hvalid : ∀ j : Fin m, (C.cols j).IsValidFor Finset.univ (fun r => A r j)) :
    (∀ r j, C.lookup r j = A r j) ∧ (∀ r, C.lookupRow r = A r) := by
  have hpt : ∀ r j, C.lookup r j = A r j := fun r j =>
    isStaticFunction_iff.mp ((C.cols j).eval_eq_of_isValidFor (hvalid j)) r (Finset.mem_univ r)
  exact ⟨hpt, fun r => funext fun j => hpt r j⟩

/-- **Corollary 1 (Sharp Huffman Space Bound, `main.tex:467-468`)**: for any `N × m` integer matrix
`A` (`N ≥ 1`), if each column `j` is represented by a Huffman-coded `LinearSystemCSF` with
expansion constant `δ_s ≥ 0`, then CARAMEL occupies at most
`δ_s * N * ∑_{j=1}^m (H₀(A_j) + 1) + ∑_{j=1}^m codebookBits_j` bits. -/
theorem caramel_space_huffman {N m : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin m) ℤ)
    {δ_s : ℝ} (hδ : 0 ≤ δ_s) (csfs : Fin m → LinearSystemCSF (Fin N) ℤ)
    (hHuf : ∀ j : Fin m,
      huffman (fun x => (columnMultiset A j).count x) (columnMultiset A j).toFinset.toList =
        some (csfs j).codeTree)
    (htable : ∀ j : Fin m, ((csfs j).tableLen : ℝ) ≤
      δ_s *
        (((csfs j).codeTree.weightedPathLength (fun x => (columnMultiset A j).count x) : ℕ) : ℝ)) :
    let C : CaramelArray N m ℤ := ⟨fun j => .plain (csfs j)⟩
    (C.totalBitSize : ℝ) ≤
      δ_s * (N : ℝ) * ∑ j : Fin m, (empiricalEntropy (columnMultiset A j) + 1) +
      ∑ j : Fin m, ((csfs j).codebookBits : ℝ) := by
  intro C
  have hKne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  have hcol : ∀ j : Fin m, ((csfs j).bitSize : ℝ) ≤
      δ_s * ((N : ℝ) * (empiricalEntropy (columnMultiset A j) + 1)) +
      ((csfs j).codebookBits : ℝ) := by
    intro j
    have hval_eq : valueMultiset (Finset.univ : Finset (Fin N)) (fun r => A r j) =
        columnMultiset A j := valueMultiset_univ_column A j
    have hbound := csf_size_huffman hKne hδ (hval_eq.symm ▸ hHuf j) (hval_eq.symm ▸ htable j)
    simpa [hval_eq] using hbound
  have hsum : (C.totalBitSize : ℝ) = ∑ j : Fin m, ((csfs j).bitSize : ℝ) := by
    simp [CaramelArray.totalBitSize, C, ColumnStore.bitSize]
  rw [hsum]
  calc
    ∑ j : Fin m, ((csfs j).bitSize : ℝ)
      ≤ ∑ j : Fin m, (δ_s * ((N : ℝ) * (empiricalEntropy (columnMultiset A j) + 1)) +
          ((csfs j).codebookBits : ℝ)) := Finset.sum_le_sum fun j _ => hcol j
    _ = (∑ j : Fin m, δ_s * ((N : ℝ) * (empiricalEntropy (columnMultiset A j) + 1))) +
        ∑ j : Fin m, ((csfs j).codebookBits : ℝ) := Finset.sum_add_distrib
    _ = δ_s * (N : ℝ) * ∑ j : Fin m, (empiricalEntropy (columnMultiset A j) + 1) +
        ∑ j : Fin m, ((csfs j).codebookBits : ℝ) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]

/-- **Corollary 1 (`O(N ∑_i H₀(A_i))` Bound Under Positive Entropy Floor, `main.tex:467`)**:
when every column satisfies `0 < c₀ ≤ H₀(A_j)`, the `+1` Huffman rounding overhead is absorbed into
a constant factor `(1 + 1 / c₀)`, yielding total bit size at most
`δ_s * (1 + 1 / c₀) * N * ∑_j H₀(A_j) + ∑_j codebookBits_j`. -/
theorem caramel_space_bigO_entropy {N m : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin m) ℤ)
    {δ_s c₀ : ℝ} (hδ : 0 ≤ δ_s) (hc₀ : 0 < c₀)
    (hfloor : ∀ j : Fin m, c₀ ≤ empiricalEntropy (columnMultiset A j))
    (csfs : Fin m → LinearSystemCSF (Fin N) ℤ)
    (hHuf : ∀ j : Fin m,
      huffman (fun x => (columnMultiset A j).count x) (columnMultiset A j).toFinset.toList =
        some (csfs j).codeTree)
    (htable : ∀ j : Fin m, ((csfs j).tableLen : ℝ) ≤
      δ_s *
        (((csfs j).codeTree.weightedPathLength (fun x => (columnMultiset A j).count x) : ℕ) : ℝ)) :
    let C : CaramelArray N m ℤ := ⟨fun j => .plain (csfs j)⟩
    (C.totalBitSize : ℝ) ≤
      δ_s * (1 + 1 / c₀) * ((N : ℝ) * totalColumnEntropy A) +
      ∑ j : Fin m, ((csfs j).codebookBits : ℝ) := by
  intro C
  have h1 := caramel_space_huffman hN A hδ csfs hHuf htable
  have hsum_le : ∑ j : Fin m, (empiricalEntropy (columnMultiset A j) + 1) ≤
      (1 + 1 / c₀) * totalColumnEntropy A := by
    rw [totalColumnEntropy_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := hfloor j
    have hdiv : (1 : ℝ) ≤ (1 / c₀) * empiricalEntropy (columnMultiset A j) := by
      rw [one_div, inv_mul_eq_div, one_le_div hc₀]
      exact hj
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hδ (Nat.cast_nonneg N))
  linarith

/-- **Corollary 1 (Exact Dyadic Case, `main.tex:301, 467`)**: when each column's prefix-free code
lengths match `log₂(N / #(v))` exactly, CARAMEL occupies at most
`δ_s * N * ∑_j H₀(A_j) + ∑_j codebookBits_j` bits with zero per-key rounding overhead. -/
theorem caramel_space_dyadic_exact {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ)
    {δ_s : ℝ} (csfs : Fin m → LinearSystemCSF (Fin N) ℤ)
    (e : Fin m → ℤ → List Bool)
    (hdyadic : ∀ j : Fin m, ∀ x ∈ (columnMultiset A j).toFinset,
      ((e j x).length : ℝ) =
        Real.logb 2 (((columnMultiset A j).card : ℝ) / ((columnMultiset A j).count x : ℝ)))
    (htable : ∀ j : Fin m, ((csfs j).tableLen : ℝ) ≤
      δ_s * ∑ r : Fin N, ((e j (A r j)).length : ℝ)) :
    let C : CaramelArray N m ℤ := ⟨fun j => .plain (csfs j)⟩
    (C.totalBitSize : ℝ) ≤
      δ_s * ((N : ℝ) * totalColumnEntropy A) + ∑ j : Fin m, ((csfs j).codebookBits : ℝ) := by
  intro C
  have hcol : ∀ j : Fin m, ((csfs j).bitSize : ℝ) ≤
      δ_s * ((N : ℝ) * empiricalEntropy (columnMultiset A j)) +
      ((csfs j).codebookBits : ℝ) := by
    intro j
    have hval_eq : valueMultiset (Finset.univ : Finset (Fin N)) (fun r => A r j) =
        columnMultiset A j := valueMultiset_univ_column A j
    have hsz := csf_size (K := (Finset.univ : Finset (Fin N))) (v := fun r => A r j)
      (e := e j) (δ_s := δ_s) (csf := csfs j) (htable j)
    rw [hval_eq, sum_codeword_length_eq_mul_empiricalEntropy_of_dyadic _ _ (hdyadic j),
      card_columnMultiset] at hsz
    exact hsz
  have hsum : (C.totalBitSize : ℝ) = ∑ j : Fin m, ((csfs j).bitSize : ℝ) := by
    simp [CaramelArray.totalBitSize, C, ColumnStore.bitSize]
  rw [hsum]
  calc
    ∑ j : Fin m, ((csfs j).bitSize : ℝ)
      ≤ ∑ j : Fin m, (δ_s * ((N : ℝ) * empiricalEntropy (columnMultiset A j)) +
          ((csfs j).codebookBits : ℝ)) := Finset.sum_le_sum fun j _ => hcol j
    _ = (∑ j : Fin m, δ_s * ((N : ℝ) * empiricalEntropy (columnMultiset A j))) +
        ∑ j : Fin m, ((csfs j).codebookBits : ℝ) := Finset.sum_add_distrib
    _ = δ_s * ((N : ℝ) * totalColumnEntropy A) +
        ∑ j : Fin m, ((csfs j).codebookBits : ℝ) := by
          rw [totalColumnEntropy_eq_sum, Finset.mul_sum, Finset.mul_sum]

/-- Skewed multiset of `N` values consisting of `N - 1` copies of `0` and one copy of `1`. -/
def skewedTwoMultiset (N : ℕ) : Multiset ℤ :=
  Multiset.replicate (N - 1) 0 + {1}

/-- Formalization Note (Corollary 1, `main.tex:467`):
On `skewedTwoMultiset N` (`N ≥ 2`), every injective binary prefix-free code uses total encoded
length at least `N` bits, whereas `N * H₀(V) ≤ log₂ N + 2`. Consequently, there is no constant `C`
such that prefix-free CSF space is `≤ C * (N * H₀(V))` without either the `+ 1` per-key Huffman
term or a positive entropy floor. -/
theorem skewed_column_exceeds_O_entropy :
    (∀ (N : ℕ), 2 ≤ N →
      ∀ (code : ℤ → List Bool),
        Set.InjOn code ((skewedTwoMultiset N).toFinset : Set ℤ) →
        InformationTheory.IsPrefixFree (code '' ((skewedTwoMultiset N).toFinset : Set ℤ)) →
        (N : ℝ) ≤ ∑ v ∈ (skewedTwoMultiset N).toFinset,
          ((skewedTwoMultiset N).count v : ℝ) * ((code v).length : ℝ)) ∧
    (∀ (N : ℕ), 2 ≤ N →
      ((skewedTwoMultiset N).card : ℝ) * empiricalEntropy (skewedTwoMultiset N) ≤
        Real.logb 2 (N : ℝ) + 2) ∧
    (¬ ∃ C : ℝ, ∀ (N : ℕ), 2 ≤ N →
      (N : ℝ) ≤ C * (((skewedTwoMultiset N).card : ℝ) *
        empiricalEntropy (skewedTwoMultiset N))) := by
  have hsupp : ∀ {N : ℕ}, 2 ≤ N → (skewedTwoMultiset N).toFinset = ({0, 1} : Finset ℤ) := by
    intro N hN
    ext x
    simp only [skewedTwoMultiset, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨_, rfl⟩ | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨by omega, rfl⟩
      · exact Or.inr rfl
  have hcard : ∀ {N : ℕ}, 2 ≤ N → (skewedTwoMultiset N).card = N := by
    intro N hN
    simp only [skewedTwoMultiset, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_singleton]
    omega
  have hc0 : ∀ {N : ℕ}, 2 ≤ N → (skewedTwoMultiset N).count 0 = N - 1 := by
    intro N _
    simp [skewedTwoMultiset]
  have hc1 : ∀ {N : ℕ}, 2 ≤ N → (skewedTwoMultiset N).count 1 = 1 := by
    intro N _
    simp [skewedTwoMultiset, Multiset.count_replicate]
  have hpart1 : ∀ (N : ℕ), 2 ≤ N →
      ∀ (code : ℤ → List Bool),
        Set.InjOn code ((skewedTwoMultiset N).toFinset : Set ℤ) →
        InformationTheory.IsPrefixFree (code '' ((skewedTwoMultiset N).toFinset : Set ℤ)) →
        (N : ℝ) ≤ ∑ v ∈ (skewedTwoMultiset N).toFinset,
          ((skewedTwoMultiset N).count v : ℝ) * ((code v).length : ℝ) := by
    intro N hN code hinj hpf
    have hs := hsupp hN
    have h0_mem : (0 : ℤ) ∈ ((skewedTwoMultiset N).toFinset : Set ℤ) := by rw [hs]; simp
    have h1_mem : (1 : ℤ) ∈ ((skewedTwoMultiset N).toFinset : Set ℤ) := by rw [hs]; simp
    have hne_cw : code 0 ≠ code 1 := fun h => by
      have := hinj h0_mem h1_mem h
      omega
    have hlen0 : 1 ≤ (code 0).length := by
      by_contra hlt
      have hnil : code 0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hpref : code 0 <+: code 1 := hnil ▸ List.nil_prefix
      exact hne_cw (hpf (code 0) ⟨0, h0_mem, rfl⟩ (code 1) ⟨1, h1_mem, rfl⟩ hpref)
    have hlen1 : 1 ≤ (code 1).length := by
      by_contra hlt
      have hnil : code 1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hpref : code 1 <+: code 0 := hnil ▸ List.nil_prefix
      exact hne_cw (hpf (code 1) ⟨1, h1_mem, rfl⟩ (code 0) ⟨0, h0_mem, rfl⟩ hpref).symm
    rw [hs, Finset.sum_pair (by decide), hc0 hN, hc1 hN]
    simp only [Nat.cast_one, one_mul]
    have h0R : (1 : ℝ) ≤ ((code 0).length : ℝ) := by exact_mod_cast hlen0
    have h1R : (1 : ℝ) ≤ ((code 1).length : ℝ) := by exact_mod_cast hlen1
    have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    have hnonneg : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpart2 : ∀ (N : ℕ), 2 ≤ N →
      ((skewedTwoMultiset N).card : ℝ) * empiricalEntropy (skewedTwoMultiset N) ≤
        Real.logb 2 (N : ℝ) + 2 := by
    intro N hN
    rw [← sum_logb_inv_freq_eq_mul_empiricalEntropy, hsupp hN, Finset.sum_pair (by decide),
      hcard hN, hc0 hN, hc1 hN]
    simp only [Nat.cast_one, one_mul, div_one]
    have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hratio_pos : (0 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) := by positivity
    have hlog_le : Real.log ((N : ℝ) / ((N : ℝ) - 1)) ≤ 1 / ((N : ℝ) - 1) := by
      have h := Real.log_le_sub_one_of_pos hratio_pos
      have heq : (N : ℝ) / ((N : ℝ) - 1) - 1 = 1 / ((N : ℝ) - 1) := by
        field_simp [ne_of_gt hN1_pos]
        ring
      linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at hexp_neg
        have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hexp_neg
        simpa [inv_inv] using hinv
      calc
        (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_le
    have hterm0 : ((N - 1 : ℕ) : ℝ) * Real.logb 2 ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ≤ 2 := by
      rw [hsub, Real.logb]
      have hmul : ((N : ℝ) - 1) * Real.log ((N : ℝ) / ((N : ℝ) - 1)) ≤ 1 := by
        calc
          ((N : ℝ) - 1) * Real.log ((N : ℝ) / ((N : ℝ) - 1))
            ≤ ((N : ℝ) - 1) * (1 / ((N : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hlog_le (le_of_lt hN1_pos)
          _ = 1 := by field_simp [ne_of_gt hN1_pos]
      have hdiv_le : ((N : ℝ) - 1) * (Real.log ((N : ℝ) / ((N : ℝ) - 1)) / Real.log 2) ≤
          1 / Real.log 2 := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hmul (by linarith)
      have hinv_le : 1 / Real.log 2 ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    linarith
  refine ⟨hpart1, hpart2, ?_⟩
  rintro ⟨C, hC⟩
  -- Pick `k` with `2^k ≥ 2` and `2^k > max 0 C * (k + 2)`.
  obtain ⟨k, hk⟩ := exists_nat_gt (max (4 * max 0 C + 4) 4)
  have hk4 : 4 ≤ k := by
    have : (4 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
    exact_mod_cast le_of_lt this
  have hN2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hbound := hC (2 ^ k) hN2
  have hent := hpart2 (2 ^ k) hN2
  have hlog2k : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog2k] at hent
  have hnonneg_ent : 0 ≤ ((skewedTwoMultiset (2 ^ k)).card : ℝ) *
      empiricalEntropy (skewedTwoMultiset (2 ^ k)) :=
    mul_nonneg (Nat.cast_nonneg _) (empiricalEntropy_nonneg _)
  have hC_bound : C * (((skewedTwoMultiset (2 ^ k)).card : ℝ) *
      empiricalEntropy (skewedTwoMultiset (2 ^ k))) ≤ max 0 C * ((k : ℝ) + 2) := by
    calc
      C * (((skewedTwoMultiset (2 ^ k)).card : ℝ) *
          empiricalEntropy (skewedTwoMultiset (2 ^ k)))
        ≤ max 0 C * (((skewedTwoMultiset (2 ^ k)).card : ℝ) *
            empiricalEntropy (skewedTwoMultiset (2 ^ k))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg_ent
      _ ≤ max 0 C * ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hent (le_max_left _ _)
  -- Elementary bound: `k^2 ≤ 2^k` for `k ≥ 4`, while `max 0 C * (k + 2) < k^2` since
  -- `4 * max 0 C + 4 < k`.
  have hpow_sq : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hn with h4 | hlt
      · have hm3 : m = 3 := by omega
        subst hm3
        decide
      · have hm4 : 4 ≤ m := by omega
        have ihm := ih hm4
        have hstep : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
        omega
  have hsq_le : ((k : ℝ) * (k : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hpow_sq k hk4
  have hC_lt_k : 4 * max 0 C + 4 < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_pos : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hmax_nonneg : (0 : ℝ) ≤ max 0 C := le_max_left _ _
  have hstrict : max 0 C * ((k : ℝ) + 2) < (k : ℝ) * (k : ℝ) := by nlinarith
  linarith

end CaramelArrayAndCorollary1

section ConcreteWitnesses

/-- Concrete non-degenerate `3 × 2` CARAMEL witness exercising BOTH a plain `LinearSystemCSF`
(column 0: three distinct values `{10, 20, 30}` with prefix-free lengths `(1, 2, 2)` solved over
`ZMod 2`) AND a `BloomEnhancedCSF` (column 1: mode `0` with one non-dominant key and a deliberate
Bloom filter false positive on key `1`), verifying lossless recovery `C.lookup r j = A r j`. -/
theorem caramel_concrete_witness :
    let A : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun i j =>
      match j.1, i.1 with
      | 0, 0 => 10
      | 0, 1 => 20
      | 0, _ => 30
      | _, 0 => 0
      | _, 1 => 0
      | _, _ => 7
    ∃ C : CaramelArray 3 2 ℤ,
      (∀ j : Fin 2, (C.cols j).IsValidFor Finset.univ (fun r => A r j)) ∧
      (∀ r j, C.lookup r j = A r j) ∧
      C.totalBitSize = 11 := by
  intro A
  -- Column 0: values `(10, 20, 30)`, tree `branch (leaf 10) (branch (leaf 20) (leaf 30))`,
  -- codewords: `10 ↦ [false]`, `20 ↦ [true, false]`, `30 ↦ [true, true]`.
  -- `tableLen = 5`, `numHashes = 1`, `hashes 0 k = {0↦0, 1↦1, 2↦3}`,
  -- `solVec = [0, 1, 0, 1, 1]`.
  let csf0 : LinearSystemCSF (Fin 3) ℤ := {
    tableLen := 5
    numHashes := 1
    hashes := fun _ k =>
      match k.1 with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
    solVec := fun i => match i.1 with | 1 => 1 | 3 => 1 | 4 => 1 | _ => 0
    codeTree := .branch (.leaf 10) (.branch (.leaf 20) (.leaf 30))
    codebookBits := 2
  }
  -- Column 1: values `(0, 0, 7)`, mode `0`. Bloom filter of `2` bits mapping `0 ↦ 0`, `1 ↦ 1`,
  -- `2 ↦ 1` inserts `K_B = {2}`, setting bit `1` (causing a genuine false positive on key `1`!).
  -- Fallback CSF covers `{1, 2}` with values `(0, 7)` using 1-bit codewords `[false]`, `[true]`.
  let bf1 : BloomFilter (Fin 3) :=
    BloomFilter.build (numBits := 2) (numHashes := 1)
      (fun _ k => match k.1 with | 0 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩)
      ({2} : Finset (Fin 3))
  let csf1 : LinearSystemCSF (Fin 3) ℤ := {
    tableLen := 2
    numHashes := 1
    hashes := fun _ k => match k.1 with | 1 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
    solVec := fun i => match i.1 with | 0 => 0 | _ => 1
    codeTree := .branch (.leaf 0) (.leaf 7)
    codebookBits := 0
  }
  let bcsf1 : BloomEnhancedCSF (Fin 3) ℤ := ⟨0, bf1, csf1⟩
  let C : CaramelArray 3 2 ℤ := ⟨fun j => if j = 0 then .plain csf0 else .bloom bcsf1⟩
  have hvalid0 : (C.cols 0).IsValidFor Finset.univ (fun r => A r 0) := by
    intro k _
    fin_cases k
    · exact ⟨[false], by decide, fun j hj => by
        simp only [List.length_cons, List.length_nil] at hj
        interval_cases j
        rfl⟩
    · exact ⟨[true, false], by decide, fun j hj => by
        simp only [List.length_cons, List.length_nil] at hj
        interval_cases j <;> rfl⟩
    · exact ⟨[true, true], by decide, fun j hj => by
        simp only [List.length_cons, List.length_nil] at hj
        interval_cases j <;> rfl⟩
  have hvalid1 : (C.cols 1).IsValidFor Finset.univ (fun r => A r 1) := by
    refine ⟨?_, ?_⟩
    · intro k _ hne
      fin_cases k
      · exfalso; exact hne rfl
      · exfalso; exact hne rfl
      · decide
    · intro k hk
      fin_cases k
      · exfalso
        have hq : bf1.query 0 = true := (Finset.mem_filter.mp hk).2
        have hqf : bf1.query 0 = false := by decide
        rw [hqf] at hq
        exact Bool.false_ne_true hq
      · exact ⟨[false], by decide, fun j hj => by
          simp only [List.length_cons, List.length_nil] at hj
          interval_cases j; rfl⟩
      · exact ⟨[true], by decide, fun j hj => by
          simp only [List.length_cons, List.length_nil] at hj
          interval_cases j; rfl⟩
  have hvalid : ∀ j : Fin 2, (C.cols j).IsValidFor Finset.univ (fun r => A r j) := by
    intro j
    fin_cases j
    · exact hvalid0
    · exact hvalid1
  refine ⟨C, hvalid, (C.lookup_eq A hvalid).1, ?_⟩
  decide

end ConcreteWitnesses

end Papers.arxiv_2305_16545
