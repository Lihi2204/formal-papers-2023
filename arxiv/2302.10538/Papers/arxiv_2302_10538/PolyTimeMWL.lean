module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs
public import Papers.arxiv_2302_10538.MWLAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Equivalence-Matrix $\mathsf{mwl}$ Partition Refinement and Invariant

Defines base-`n` indexing, `List Bool` equivalence-matrix initialization, $\mathfrak{S}_{2t}$
half-round refinement, multiset-counting full-round refinement, and `mwlMatrixRun`, and proves its
round-`r` correctness invariant (`mwlMatrixRun_correct`, Theorem 1.4 / `thm:main5`, Section 5 of
`final-theoretics.tex`, `arXiv:2302.10538v3`).
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section BaseNIndexing

/-- Decode `idx : ℕ` in base `n` into a `k`-tuple of vertices in `Fin n`. -/
@[expose] def tupleOfNat (n k idx : ℕ) (hn : 0 < n) : Fin k → Fin n :=
  fun i ↦ ⟨(idx / n ^ i.1) % n, Nat.mod_lt _ hn⟩

/-- Encode a `k`-tuple `v : Fin k → Fin n` in base `n`. -/
@[expose] def natOfTuple (n k : ℕ) (v : Fin k → Fin n) : ℕ :=
  ∑ i : Fin k, (v i).1 * n ^ i.1

private lemma tupleOfNat_succ_apply (n k idx : ℕ) (hn : 0 < n) (i : Fin k) :
    tupleOfNat n (k + 1) idx hn i.succ = tupleOfNat n k (idx / n) hn i := by
  ext; simp [tupleOfNat, pow_succ', Nat.div_div_eq_div_mul]

private lemma natOfTuple_succ (n k : ℕ) (v : Fin (k + 1) → Fin n) :
    natOfTuple n (k + 1) v = (v 0).1 + n * natOfTuple n k (fun i ↦ v i.succ) := by
  simp only [natOfTuple, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ', Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

lemma natOfTuple_lt {n k : ℕ} (v : Fin k → Fin n) : natOfTuple n k v < n ^ k := by
  induction k with
  | zero => simp [natOfTuple]
  | succ k ih =>
    rw [natOfTuple_succ, pow_succ']; have hv0 := (v 0).2; have htl :=
      ih (fun i ↦ v i.succ); nlinarith

lemma natOfTuple_tupleOfNat {n k idx : ℕ} (hn : 0 < n) (hidx : idx < n ^ k) :
    natOfTuple n k (tupleOfNat n k idx hn) = idx := by
  induction k generalizing idx with
  | zero => simp only [pow_zero] at hidx; simp [natOfTuple]; omega
  | succ k ih =>
    rw [natOfTuple_succ]
    have h0 : (tupleOfNat n (k + 1) idx hn 0).1 = idx % n := by simp [tupleOfNat]
    have hdiv : idx / n < n ^ k := by rw [pow_succ'] at hidx; exact Nat.div_lt_of_lt_mul hidx
    have hc : (fun i : Fin k ↦ tupleOfNat n (k + 1) idx hn i.succ) =
        tupleOfNat n k (idx / n) hn := funext fun i ↦ tupleOfNat_succ_apply n k idx hn i
    rw [h0, hc, ih hdiv, add_comm, Nat.div_add_mod]

lemma tupleOfNat_natOfTuple {n k : ℕ} (hn : 0 < n) (v : Fin k → Fin n) :
    tupleOfNat n k (natOfTuple n k v) hn = v := by
  induction k with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp only [tupleOfNat]
      rw [Fin.val_zero, pow_zero, Nat.div_one, natOfTuple_succ, add_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (v 0).2]
    · simp only [tupleOfNat_succ_apply, natOfTuple_succ]
      rw [show ((v 0).1 + n * natOfTuple n k (fun m ↦ v m.succ)) / n =
        natOfTuple n k (fun m ↦ v m.succ) by
        rw [add_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (v 0).2, add_zero], ih]

/-- Equivalence between `Fin (n ^ k)` and `Fin k → Fin n` for `0 < n`. -/
@[expose] def finPowEquivTuple (n k : ℕ) (hn : 0 < n) : Fin (n ^ k) ≃ (Fin k → Fin n) where
  toFun idx := tupleOfNat n k idx.1 hn; invFun v := ⟨natOfTuple n k v, natOfTuple_lt v⟩
  left_inv idx := Fin.ext (natOfTuple_tupleOfNat hn idx.2); right_inv v :=
    tupleOfNat_natOfTuple hn v

/-- Decode `idx : ℕ` into a pair of `t`-tuples in `(Fin t → Fin n) × (Fin t → Fin n)`. -/
@[expose] def pairOfNat (n t idx : ℕ) (hn : 0 < n) : (Fin t → Fin n) × (Fin t → Fin n) :=
  (tupleOfNat n t (idx % n ^ t) hn, tupleOfNat n t (idx / n ^ t) hn)

/-- Encode a pair of `t`-tuples into a natural number `< n ^ (2 * t)`. -/
@[expose] def natOfPair (n t : ℕ) (p : (Fin t → Fin n) × (Fin t → Fin n)) : ℕ :=
  natOfTuple n t p.1 + n ^ t * natOfTuple n t p.2

lemma natOfPair_lt {n t : ℕ} (p : (Fin t → Fin n) × (Fin t →
    Fin n)) : natOfPair n t p < n ^ (2 * t) := by
  rw [natOfPair, two_mul, pow_add]; have h1 := natOfTuple_lt p.1; have h2 :=
    natOfTuple_lt p.2; nlinarith

/-- Equivalence between `Fin (n ^ (2 * t))` and `(Fin t → Fin n) × (Fin t → Fin n)`. -/
@[expose] def finPairEquiv (n t : ℕ) (hn : 0 < n) :
    Fin (n ^ (2 * t)) ≃ (Fin t → Fin n) × (Fin t → Fin n) where
  toFun idx := pairOfNat n t idx.1 hn; invFun p := ⟨natOfPair n t p, natOfPair_lt p⟩
  left_inv idx := Fin.ext <| by
    have hnt := pow_pos hn t; have hlt : idx.1 < n ^ t * n ^ t := by
      simpa [two_mul, pow_add] using idx.2
    simp only [natOfPair, pairOfNat]
    rw [natOfTuple_tupleOfNat hn (Nat.mod_lt _ hnt),
      natOfTuple_tupleOfNat hn (Nat.div_lt_of_lt_mul hlt), add_comm, Nat.div_add_mod]
  right_inv p := by
    have hnt := pow_pos hn t; have h1 := natOfTuple_lt p.1; simp only [pairOfNat, natOfPair]
    rw [show (natOfTuple n t p.1 + n ^ t * natOfTuple n t p.2) % n ^ t = natOfTuple n t p.1 by
        rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1],
      show (natOfTuple n t p.1 + n ^ t * natOfTuple n t p.2) / n ^ t = natOfTuple n t p.2 by
        rw [add_comm, Nat.mul_add_div hnt, Nat.div_eq_of_lt h1, add_zero],
      tupleOfNat_natOfTuple, tupleOfNat_natOfTuple]

lemma pairOfNat_natOfPair {n t : ℕ} (hn : 0 < n) (p : (Fin t → Fin n) × (Fin t → Fin n)) :
    pairOfNat n t (natOfPair n t p) hn = p := (finPairEquiv n t hn).right_inv p

private lemma mod_pow_div_pow_mod {n t i idx : ℕ} (hn : 0 < n) (hi : i < t) :
    ((idx % n ^ t) / n ^ i) % n = (idx / n ^ i) % n := by
  obtain ⟨m, hm⟩ : ∃ m, t = i + (1 + m) := ⟨t - i - 1, by omega⟩
  rw [hm, pow_add, pow_add, pow_one]; have hnm : 0 < n * n ^ m := mul_pos hn (pow_pos hn m)
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right n (n ^ m))]

lemma concatTuple_pairOfNat {n t idx : ℕ} (hn : 0 < n) :
    concatTuple (pairOfNat n t idx hn).1 (pairOfNat n t idx hn).2 =
      tupleOfNat n (2 * t) idx hn := by
  ext k; rcases hk : (joinFin t).symm k with i | j
  · have hki : k = joinFin t (.inl i) := (Equiv.symm_apply_eq (joinFin t)).mp hk
    subst hki; rw [concatTuple_inl, pairOfNat]; dsimp only [tupleOfNat]; rw [joinFin_inl]
    simpa [Fin.val_cast, Fin.val_castAdd] using mod_pow_div_pow_mod hn i.2
  · have hkj : k = joinFin t (.inr j) := (Equiv.symm_apply_eq (joinFin t)).mp hk
    subst hkj; rw [concatTuple_inr, pairOfNat]; dsimp only [tupleOfNat]; rw [joinFin_inr]
    simp only [Fin.val_cast, Fin.val_natAdd, Nat.div_div_eq_div_mul, ← pow_add]

lemma natOfTuple_concatTuple {n t : ℕ} (u v : Fin t → Fin n) :
    natOfTuple n (2 * t) (concatTuple u v) = natOfPair n t (u, v) := by
  rw [natOfTuple, natOfPair, natOfTuple, natOfTuple, Finset.mul_sum, ← Equiv.sum_comp (joinFin t),
    Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [concatTuple_inl, joinFin_inl]; simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [concatTuple_inr, joinFin_inr]; simp only [Fin.val_cast, Fin.val_natAdd, pow_add]; ring

/-- Apply permutation `σ : Equiv.Perm (Fin (2 * t))` to a base-`n` index in `[0, n ^ (2 * t))`. -/
@[expose] def permIdxBase (n t : ℕ) (σ : Equiv.Perm (Fin (2 * t))) (idx : ℕ) : ℕ :=
  ((List.finRange (2 * t)).map fun k ↦ ((idx / n ^ (σ k).1) % n) * n ^ k.1).sum

/-- Apply permutation `σ` to an index `a ∈ [0, 2 * n ^ (2 * t))`. -/
@[expose] def permIdx (n t : ℕ) (σ : Equiv.Perm (Fin (2 * t))) (a : ℕ) : ℕ :=
  let N := n ^ (2 * t)
  if a < N then permIdxBase n t σ a else N + permIdxBase n t σ (a - N)

lemma permIdx_apply (n t : ℕ) (σ : Equiv.Perm (Fin (2 * t))) (a : ℕ) : permIdx n t σ a =
    if a < n ^ (2 * t) then permIdxBase n t σ a else n ^ (2 * t) +
      permIdxBase n t σ (a - n ^ (2 * t)) :=
  rfl

lemma permIdxBase_eq_natOfPair {n t idx : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin (2 * t))) :
    permIdxBase n t σ idx =
      natOfPair n t (permLeft σ (pairOfNat n t idx hn).1 (pairOfNat n t idx hn).2,
        permRight σ (pairOfNat n t idx hn).1 (pairOfNat n t idx hn).2) := by
  rw [← natOfTuple_concatTuple, natOfTuple, permIdxBase,
    ← List.sum_toFinset _ (List.nodup_finRange _)]
  simp only [List.toFinset_finRange]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [concatTuple_permLeft_permRight, concatTuple_pairOfNat hn]; rfl

lemma permIdx_lt {n t a : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin (2 * t))) :
    permIdx n t σ a < 2 * n ^ (2 * t) := by
  rw [permIdx]; split_ifs
  · have := permIdxBase_eq_natOfPair hn σ (idx := a) ▸ natOfPair_lt _; omega
  · have := permIdxBase_eq_natOfPair hn σ (idx := a - n ^ (2 * t)) ▸ natOfPair_lt _; omega

/-- Row-extension index `rowPair n t a w` replacing the second `t`-tuple of `a` with `w`. -/
@[expose] def rowPair (n t a w : ℕ) : ℕ :=
  let Nt := n ^ t; let N := n ^ (2 * t)
  if a < N then (a % Nt) + Nt * w else N + ((a - N) % Nt) + Nt * w

lemma rowPair_apply (n t a w : ℕ) : rowPair n t a w =
    if a < n ^ (2 * t) then (a % n ^ t) + n ^ t * w
    else n ^ (2 * t) + ((a - n ^ (2 * t)) % n ^ t) + n ^ t * w := rfl

/-- Column-extension index `colPair n t w a` replacing the first `t`-tuple of `a` with `w`. -/
@[expose] def colPair (n t w a : ℕ) : ℕ :=
  let Nt := n ^ t; let N := n ^ (2 * t)
  if a < N then w + Nt * (a / Nt) else N + w + Nt * ((a - N) / Nt)

lemma colPair_apply (n t w a : ℕ) : colPair n t w a =
    if a < n ^ (2 * t) then w + n ^ t * (a / n ^ t)
    else n ^ (2 * t) + w + n ^ t * ((a - n ^ (2 * t)) / n ^ t) := rfl

private lemma pow_two_mul (n t : ℕ) : n ^ t * n ^ t = n ^ (2 * t) := by rw [two_mul, pow_add]

lemma rowPair_lt {n t a w : ℕ} (hn : 0 < n) (hw : w < n ^ t) :
    rowPair n t a w < 2 * n ^ (2 * t) := by
  rw [rowPair]; have hmod : ∀ x, x % n ^ t < n ^ t := fun x ↦ Nat.mod_lt x (pow_pos hn t)
  split_ifs <;> [have := hmod a; have := hmod (a - n ^ (2 * t))] <;> nlinarith [pow_two_mul n t]

lemma colPair_lt {n t a w : ℕ} (ha : a < 2 * n ^ (2 * t)) (hw : w < n ^ t) :
    colPair n t w a < 2 * n ^ (2 * t) := by
  rw [colPair]; split_ifs with h
  · have hdiv : a / n ^ t < n ^ t := by rw [← pow_two_mul] at h; exact Nat.div_lt_of_lt_mul h
    nlinarith [pow_two_mul n t]
  · have hdiv : (a - n ^ (2 * t)) / n ^ t < n ^ t :=
      Nat.div_lt_of_lt_mul (by rw [pow_two_mul]; omega)
    nlinarith [pow_two_mul n t]
end BaseNIndexing

section MatrixAlgorithm
/-- Extract the vertex count of `I : SimpleGraph.FinGraph` from its encoding length. -/
@[expose] noncomputable def nOf (I : SimpleGraph.FinGraph) : ℕ :=
  Nat.sqrt (SimpleGraph.encodeFinGraph I).length

@[simp] lemma nOf_eq (I : SimpleGraph.FinGraph) : nOf I = I.1 := by
  rw [nOf, SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Adjacency bit of vertex pair `(u, v)` in `p.1` (if `a < N`) or `p.2` (if `N ≤ a`). -/
@[expose]
noncomputable def adjBit (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph) (n N a u v : ℕ) : Bool :=
  if a < N then (SimpleGraph.encodeFinGraph p.1).getD (u * n + v) false
  else (SimpleGraph.encodeFinGraph p.2).getD (u * n + v) false

lemma adjBit_apply (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph) (n N a u v : ℕ) :
    adjBit p n N a u v = if a < N then (SimpleGraph.encodeFinGraph p.1).getD (u * n + v) false
    else (SimpleGraph.encodeFinGraph p.2).getD (u * n + v) false := rfl

/-- Initial equivalence-matrix entry at flattened index `ab` comparing atomic relation types. -/
@[expose] noncomputable def mwlInitEntry (t : ℕ)
    (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph) (ab : ℕ) : Bool :=
  let n := nOf p.1; let N := n ^ (2 * t); let Mdim := 2 * N
  let a := ab / Mdim; let b := ab % Mdim
  let a' := if a < N then a else a - N; let b' := if b < N then b else b - N
  (List.finRange (2 * t)).all fun i ↦ (List.finRange (2 * t)).all fun j ↦
    let ai := (a' / n ^ i.1) % n; let aj := (a' / n ^ j.1) % n
    let bi := (b' / n ^ i.1) % n; let bj := (b' / n ^ j.1) % n
    (decide (ai = aj) == decide (bi = bj)) && (adjBit p n N a ai aj == adjBit p n N b bi bj)

/-- Initial round-`0` equivalence matrix `M₀` of size `(2 * N) * (2 * N)`. -/
@[expose] noncomputable def mwlInitMatrix (t : ℕ)
    (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph) : List Bool :=
  let Mdim := 2 * (nOf p.1) ^ (2 * t)
  (List.range (Mdim * Mdim)).map (fun ab ↦ mwlInitEntry t p ab)

@[simp] lemma length_mwlInitMatrix (t : ℕ) (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph) :
    (mwlInitMatrix t p).length = (2 * (nOf p.1) ^ (2 * t)) * (2 * (nOf p.1) ^ (2 * t)) := by
  simp [mwlInitMatrix]

/-- Half-round equivalence-matrix entry at flattened index `ab` enforcing
$\mathfrak{S}_{2t}$-invariance. -/
@[expose] noncomputable def mwlHalfEntry (t : ℕ) (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph)
    (M : List Bool) (ab : ℕ) : Bool :=
  let n := nOf p.1; let Mdim := 2 * n ^ (2 * t)
  (Finset.univ : Finset (Equiv.Perm (Fin (2 * t)))).toList.all fun σ ↦
    M.getD (permIdx n t σ (ab / Mdim) * Mdim + permIdx n t σ (ab % Mdim)) false

/-- Half-round equivalence matrix `M' = mwlHalfMatrix t p M`. -/
@[expose] noncomputable def mwlHalfMatrix (t : ℕ) (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph)
    (M : List Bool) : List Bool :=
  let Mdim := 2 * (nOf p.1) ^ (2 * t)
  (List.range (Mdim * Mdim)).map (fun ab ↦ mwlHalfEntry t p M ab)

/-- Check whether the `w`-extended half-color pair of `x` matches the `w₁`-extended pair of `y`. -/
@[expose] def mwlMatchPair (n t Mdim : ℕ) (M' : List Bool) (x w y w₁ : ℕ) : Bool :=
  M'.getD (rowPair n t x w * Mdim + rowPair n t y w₁) false &&
    M'.getD (colPair n t w x * Mdim + colPair n t w₁ y) false

/-- Check equality of `w`-extension half-color multisets at indices `a` and `b`. -/
@[expose] def mwlSameMultiset (n t : ℕ) (M' : List Bool) (a b : ℕ) : Bool :=
  let Nt := n ^ t; let Mdim := 2 * n ^ (2 * t)
  let c1 := (List.range Nt).all fun w₁ ↦ decide
    (((List.range Nt).filter fun w ↦ mwlMatchPair n t Mdim M' a w a w₁).length =
      ((List.range Nt).filter fun w ↦ mwlMatchPair n t Mdim M' b w a w₁).length)
  let c2 := (List.range Nt).all fun w₂ ↦ decide
    (((List.range Nt).filter fun w ↦ mwlMatchPair n t Mdim M' a w b w₂).length =
      ((List.range Nt).filter fun w ↦ mwlMatchPair n t Mdim M' b w b w₂).length)
  c1 && c2

/-- Full-round equivalence-matrix refinement step `M_r ↦ M_{r+1}`. -/
@[expose] noncomputable def mwlFullStep (t : ℕ) (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph)
    (M : List Bool) : List Bool :=
  let n := nOf p.1; let Mdim := 2 * n ^ (2 * t); let M' := mwlHalfMatrix t p M
  (List.range (Mdim * Mdim)).map fun ab ↦
    M'.getD ab false && mwlSameMultiset n t M' (ab / Mdim) (ab % Mdim)

@[simp] lemma length_mwlFullStep (t : ℕ) (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph)
    (M : List Bool) :
    (mwlFullStep t p M).length = (2 * (nOf p.1) ^ (2 * t)) * (2 * (nOf p.1) ^ (2 * t)) := by
  simp [mwlFullStep]
/-- Iterated equivalence matrix after `n₁ ^ (2 * t)` full rounds of
$t$-dimensional $\mathsf{mwl}$. -/
@[expose] noncomputable def mwlMatrixRun (t : ℕ)
    (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph) : List Bool :=
  Computability.iterUnary (fun q ↦ mwlFullStep t q.1.1 q.2) (mwlInitMatrix t)
    p ((nOf p.1) ^ (2 * t))
end MatrixAlgorithm
section Correctness
private lemma mul_add_lt_mul {a b M : ℕ} (ha : a < M) (hb : b < M) : a * M + b < M * M := by
  nlinarith
private lemma mul_add_div_eq {a b M : ℕ} (hb : b < M) : (a * M + b) / M = a := by
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
private lemma mul_add_mod_eq {a b M : ℕ} (hb : b < M) : (a * M + b) % M = b := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma encodeFinGraph_getD (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  have hlen : i.1 * I.1 + j.1 < (SimpleGraph.encodeFinGraph I).length := by
    rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hf_len : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hf_len a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.2]) =
        (f (L[k]'hk))[j.1]'(by rw [hf_len]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hf_len]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hf_len]; nlinarith)]
        have hsub : (k + 1) * I.1 + j.1 - (f a).length = k * I.1 + j.1 := by
          rw [hf_len, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa [SimpleGraph.encodeFinGraph_def I, f] using haux (List.finRange I.1) i.1 (by simp)

/-- Color of a disjoint-sum pair `(u, v)` in `G` (`.inl`) or `H` (`.inr`) at round `r`. -/
@[expose] noncomputable def sumColor {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (t r : ℕ) :
    (Fin t → V) × (Fin t → V) ⊕ (Fin t → V) × (Fin t → V) → MWLColor t r
  | .inl a => mwlColor G t r a.1 a.2 | .inr b => mwlColor H t r b.1 b.2

private noncomputable def sumHalfColor {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (t r : ℕ) :
    (Fin t → V) × (Fin t → V) ⊕ (Fin t → V) × (Fin t → V) → MWLHalfColor t r
  | .inl a => mwlHalfColor G t r a.1 a.2 | .inr b => mwlHalfColor H t r b.1 b.2

private def sumPairPerm {V : Type*} {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) :
    (Fin t → V) × (Fin t → V) ⊕ (Fin t → V) × (Fin t → V) →
    (Fin t → V) × (Fin t → V) ⊕ (Fin t → V) × (Fin t → V)
  | .inl a => .inl (permLeft σ a.1 a.2, permRight σ a.1 a.2)
  | .inr b => .inr (permLeft σ b.1 b.2, permRight σ b.1 b.2)

private lemma sumHalfColor_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (t r : ℕ)
    (x : (Fin t → V) × (Fin t → V) ⊕ (Fin t → V) × (Fin t → V)) (σ : Equiv.Perm (Fin (2 * t))) :
    sumHalfColor G H t r x σ = sumColor G H t r (sumPairPerm σ x) := by cases x <;> rfl

private noncomputable def sumBag {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (t r : ℕ) :
    (Fin t → V) × (Fin t → V) ⊕ (Fin t → V) × (Fin t → V) →
      Multiset (MWLHalfColor t r × MWLHalfColor t r)
  | .inl a => Finset.univ.val.map fun w ↦ (mwlHalfColor G t r a.1 w, mwlHalfColor G t r w a.2)
  | .inr b => Finset.univ.val.map fun w ↦ (mwlHalfColor H t r b.1 w, mwlHalfColor H t r w b.2)

/-- Decode index `a < 2 * n ^ (2 * t)` into a disjoint-sum pair of `t`-tuples. -/
@[expose] noncomputable def decodeSumPair (n t a : ℕ) (hn : 0 < n) :
    (Fin t → Fin n) × (Fin t → Fin n) ⊕ (Fin t → Fin n) × (Fin t → Fin n) :=
  if a < n ^ (2 * t) then .inl (pairOfNat n t a hn)
  else .inr (pairOfNat n t (a - n ^ (2 * t)) hn)

lemma decodeSumPair_lt {n t a : ℕ} (hn : 0 < n) (ha : a < n ^ (2 * t)) :
    decodeSumPair n t a hn = .inl (pairOfNat n t a hn) := by simp [decodeSumPair, ha]
lemma decodeSumPair_ge {n t a : ℕ} (hn : 0 < n) (ha : n ^ (2 * t) ≤ a) :
    decodeSumPair n t a hn = .inr (pairOfNat n t (a - n ^ (2 * t)) hn) := by
  simp [decodeSumPair, show ¬ (a < n ^ (2 * t)) by omega]

private lemma decodeSumPair_permIdx {n t a : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin (2 * t))) :
    decodeSumPair n t (permIdx n t σ a) hn = sumPairPerm σ (decodeSumPair n t a hn) := by
  rw [permIdx, decodeSumPair, decodeSumPair]
  by_cases haN : a < n ^ (2 * t)
  · have hlt : permIdxBase n t σ a < n ^ (2 * t) := by
      rw [permIdxBase_eq_natOfPair hn σ]; exact natOfPair_lt _
    simp only [haN, ↓reduceIte, hlt, sumPairPerm, Sum.inl.injEq]
    rw [permIdxBase_eq_natOfPair hn σ, pairOfNat_natOfPair hn]
  · have hge : ¬ (n ^ (2 * t) + permIdxBase n t σ (a - n ^ (2 * t)) < n ^ (2 * t)) :=
      Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [haN, ↓reduceIte, hge, sumPairPerm, Sum.inr.injEq]
    rw [Nat.add_sub_cancel_left, permIdxBase_eq_natOfPair hn σ, pairOfNat_natOfPair hn]

private lemma decodeSumPair_rowPair {n t a w : ℕ} (hn : 0 < n) (hw : w < n ^ t) :
    decodeSumPair n t (rowPair n t a w) hn =
      match decodeSumPair n t a hn with
      | .inl p => .inl (p.1, tupleOfNat n t w hn)
      | .inr q => .inr (q.1, tupleOfNat n t w hn) := by
  rw [rowPair, decodeSumPair, decodeSumPair]
  have hmod : ∀ x, x % n ^ t < n ^ t := fun x ↦ Nat.mod_lt x (pow_pos hn t)
  by_cases haN : a < n ^ (2 * t)
  · have hlt : a % n ^ t + n ^ t * w < n ^ (2 * t) := by
      rw [← pow_two_mul]; have := hmod a; nlinarith [pow_two_mul n t]
    simp only [haN, ↓reduceIte, hlt]
    simp [pairOfNat, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (pow_pos hn t),
      Nat.mod_eq_of_lt (hmod a), Nat.div_eq_of_lt (hmod a)]
  · have hge : ¬ (n ^ (2 * t) + (a - n ^ (2 * t)) % n ^ t + n ^ t * w < n ^ (2 * t)) := by
      rw [add_assoc]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [haN, ↓reduceIte, hge]
    rw [show n ^ (2 * t) + (a - n ^ (2 * t)) % n ^ t + n ^ t * w - n ^ (2 * t) =
      (a - n ^ (2 * t)) % n ^ t + n ^ t * w by rw [add_assoc, Nat.add_sub_cancel_left]]
    simp [pairOfNat, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (pow_pos hn t),
      Nat.mod_eq_of_lt (hmod (a - n ^ (2 * t))), Nat.div_eq_of_lt (hmod (a - n ^ (2 * t)))]

private lemma decodeSumPair_colPair {n t a w : ℕ} (hn : 0 < n) (ha : a < 2 * n ^ (2 * t))
    (hw : w < n ^ t) :
    decodeSumPair n t (colPair n t w a) hn =
      match decodeSumPair n t a hn with
      | .inl p => .inl (tupleOfNat n t w hn, p.2)
      | .inr q => .inr (tupleOfNat n t w hn, q.2) := by
  rw [colPair, decodeSumPair, decodeSumPair]
  by_cases haN : a < n ^ (2 * t)
  · have hdiv : a / n ^ t < n ^ t := by rw [← pow_two_mul] at haN; exact Nat.div_lt_of_lt_mul haN
    have hlt : w + n ^ t * (a / n ^ t) < n ^ (2 * t) := by
      rw [← pow_two_mul]; nlinarith [pow_two_mul n t]
    simp only [haN, ↓reduceIte, hlt]
    simp [pairOfNat, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (pow_pos hn t),
      Nat.mod_eq_of_lt hw, Nat.div_eq_of_lt hw]
  · have hge : ¬ (n ^ (2 * t) + w + n ^ t * ((a - n ^ (2 * t)) / n ^ t) < n ^ (2 * t)) := by
      rw [add_assoc]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hsub : a - n ^ (2 * t) < n ^ (2 * t) := by omega
    simp only [haN, ↓reduceIte, hge]
    rw [show n ^ (2 * t) + w + n ^ t * ((a - n ^ (2 * t)) / n ^ t) - n ^ (2 * t) =
      w + n ^ t * ((a - n ^ (2 * t)) / n ^ t) by rw [add_assoc, Nat.add_sub_cancel_left]]
    simp [pairOfNat, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (pow_pos hn t),
      Nat.mod_eq_of_lt hw, Nat.div_eq_of_lt hw]

/-- Convert a `List.range N` Boolean filter length into a `Finset.univ` filter cardinality via an
equivalence `Fin N ≃ α`. -/
lemma filter_range_length_eq_count {N : ℕ} {α : Type*} [Fintype α] (e : Fin N ≃ α)
    (f : ℕ → Bool) (g : α → Bool) (hfg : ∀ i : Fin N, f i.1 = g (e i)) :
    ((List.range N).filter f).length = (Finset.univ.filter fun x : α ↦ g x = true).card := by
  have hlen : ∀ k ≤ N, ((List.range k).filter f).length =
      (Finset.univ.filter fun i : Fin N ↦ i.1 < k ∧ f i.1 = true).card := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
      by_cases hfk : f k = true
      · rw [show (Finset.univ.filter fun i : Fin N ↦ i.1 < k + 1 ∧ f i.1 = true) =
            insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin N ↦ i.1 < k ∧ f i.1 = true) by
            ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff]
            exact ⟨fun ⟨_, h2⟩ ↦ if hik : i.1 = k then .inl hik else .inr ⟨by omega, h2⟩,
              fun h ↦ h.elim (fun hik ↦ ⟨by omega, hik ▸ hfk⟩) (fun ⟨_, h2⟩ ↦ ⟨by omega, h2⟩)⟩,
          Finset.card_insert_of_notMem (by simp)]; simp [hfk]
      · have hf_false : f k = false := Bool.eq_false_iff.mpr hfk
        rw [show (Finset.univ.filter fun i : Fin N ↦ i.1 < k + 1 ∧ f i.1 = true) =
            Finset.univ.filter fun i : Fin N ↦ i.1 < k ∧ f i.1 = true by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun hik ↦
              hfk (hik ▸ h2), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩]
        simp [hf_false]
  rw [show ((List.range N).filter f).length =
      (Finset.univ.filter fun i : Fin N ↦ f i.1 = true).card by simpa using hlen N le_rfl]
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa [hfg] using hi)
    (fun _ _ _ _ h ↦ e.injective h) fun x hx ↦
    ⟨e.symm x, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; simpa [hfg],
      e.apply_symm_apply x⟩

/-- Correctness invariant for the flattened round-`r` equivalence matrix `M`. -/
@[expose] def MatrixCorrect (t n : ℕ) (hn : 0 < n) (G H : SimpleGraph (Fin n))
    (r : ℕ) (M : List Bool) : Prop :=
  let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
  let Mdim := 2 * n ^ (2 * t)
  M.length = Mdim * Mdim ∧ ∀ a b, a < Mdim → b < Mdim →
    (M.getD (a * Mdim + b) false = true ↔
      sumColor G H t r (decodeSumPair n t a hn) = sumColor G H t r (decodeSumPair n t b hn))

private lemma mwlInitEntry_correct {t n : ℕ} (hn : 0 < n) (G H : SimpleGraph (Fin n))
    {a b : ℕ} (hb : b < 2 * n ^ (2 * t)) :
    let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
    mwlInitEntry t (⟨n, G⟩, ⟨n, H⟩) (a * (2 * n ^ (2 * t)) + b) = true ↔
      sumColor G H t 0 (decodeSumPair n t a hn) = sumColor G H t 0 (decodeSumPair n t b hn) := by
  let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
  let N := n ^ (2 * t); let Mdim := 2 * N
  rw [mwlInitEntry]; simp only [nOf_eq]; rw [mul_add_div_eq hb, mul_add_mod_eq hb]
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, beq_iff_eq, decide_eq_decide,
    forall_true_left]
  have hadj (x : ℕ) (i j : Fin (2 * t)) :
      adjBit (⟨n, G⟩, ⟨n, H⟩) n N x (((if x < N then x else x - N) / n ^ i.1) % n)
          (((if x < N then x else x - N) / n ^ j.1) % n) = true ↔
        match decodeSumPair n t x hn with
        | .inl q => G.Adj (concatTuple q.1 q.2 i) (concatTuple q.1 q.2 j)
        | .inr q => H.Adj (concatTuple q.1 q.2 i) (concatTuple q.1 q.2 j) := by
    rw [adjBit, decodeSumPair]; by_cases hx : x < N
    · simp only [hx, show x < n ^ (2 * t) from hx, ↓reduceIte]; rw [concatTuple_pairOfNat hn]
      dsimp only [tupleOfNat]
      have hget := encodeFinGraph_getD ⟨n, G⟩ ⟨(x / n ^ i.1) % n, Nat.mod_lt _ hn⟩
        ⟨(x / n ^ j.1) % n, Nat.mod_lt _ hn⟩; dsimp only at hget; rw [hget]; simp
    · simp only [hx, show ¬ (x < n ^ (2 * t)) from hx, ↓reduceIte]; rw [concatTuple_pairOfNat hn]
      dsimp only [tupleOfNat]
      have hget := encodeFinGraph_getD ⟨n, H⟩ ⟨((x - N) / n ^ i.1) % n, Nat.mod_lt _ hn⟩
        ⟨((x - N) / n ^ j.1) % n, Nat.mod_lt _ hn⟩; dsimp only at hget; rw [hget]; simp [N]
  have heq (x : ℕ) (i j : Fin (2 * t)) :
      ((if x < N then x else x - N) / n ^ i.1) % n =
          ((if x < N then x else x - N) / n ^ j.1) % n ↔
        match decodeSumPair n t x hn with
        | .inl q | .inr q => concatTuple q.1 q.2 i = concatTuple q.1 q.2 j := by
    rw [decodeSumPair]; by_cases hx : x < N
    · simp only [hx, show x < n ^ (2 * t) from hx, ↓reduceIte]; rw [concatTuple_pairOfNat hn]
      dsimp only [tupleOfNat]; simp [Fin.ext_iff]
    · simp only [hx, show ¬ (x < n ^ (2 * t)) from hx, ↓reduceIte]; rw [concatTuple_pairOfNat hn]
      dsimp only [tupleOfNat]; simp [Fin.ext_iff, N]
  rcases hda : decodeSumPair n t a hn with qa | qa <;>
    rcases hdb : decodeSumPair n t b hn with qb | qb <;>
    · simp only [sumColor, mwlColor_zero]
      change _ ↔ relMatMWL _ (concatTuple qa.1 qa.2) = relMatMWL _ (concatTuple qb.1 qb.2)
      rw [relMatMWL_eq_iff, sameRelType_iff]
      constructor <;> intro h i j <;> obtain ⟨h1, h2⟩ := h i j
      · rw [heq a i j, heq b i j, hda, hdb] at h1
        rw [Bool.eq_iff_iff, hadj, hadj, hda, hdb] at h2; exact ⟨h1, h2⟩
      · exact ⟨by rw [heq a i j, heq b i j, hda, hdb]; exact h1,
          by rw [Bool.eq_iff_iff, hadj, hadj, hda, hdb]; exact h2⟩

private lemma mwlInitMatrix_correct {t n : ℕ} (hn : 0 < n) (G H : SimpleGraph (Fin n)) :
    MatrixCorrect t n hn G H 0 (mwlInitMatrix t (⟨n, G⟩, ⟨n, H⟩)) := by
  classical
  refine ⟨by simp [mwlInitMatrix], fun a b ha hb ↦ ?_⟩
  rw [mwlInitMatrix]; simp only [nOf_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using mul_add_lt_mul ha hb),
    Option.getD_some, List.getElem_map, List.getElem_range]
  exact mwlInitEntry_correct hn G H hb

private lemma mwlHalfMatrix_correct {t n : ℕ} (hn : 0 < n) (G H : SimpleGraph (Fin n))
    {r : ℕ} {M : List Bool} (hM : MatrixCorrect t n hn G H r M) :
    let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
    let Mdim := 2 * n ^ (2 * t); let M' := mwlHalfMatrix t (⟨n, G⟩, ⟨n, H⟩) M
    M'.length = Mdim * Mdim ∧ ∀ a b, a < Mdim → b < Mdim →
      (M'.getD (a * Mdim + b) false = true ↔
        sumHalfColor G H t r (decodeSumPair n t a hn) =
          sumHalfColor G H t r (decodeSumPair n t b hn)) := by
  classical
  let Mdim := 2 * n ^ (2 * t)
  refine ⟨by simp [mwlHalfMatrix, nOf_eq], fun a b ha hb ↦ ?_⟩
  rw [mwlHalfMatrix]; simp only [nOf_eq]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa [Mdim] using mul_add_lt_mul ha hb), Option.getD_some,
    List.getElem_map, List.getElem_range, mwlHalfEntry]
  simp only [nOf_eq, mul_add_div_eq hb, mul_add_mod_eq hb, List.all_eq_true, Finset.mem_toList,
    Finset.mem_univ, forall_true_left]
  rw [funext_iff]; refine forall_congr' fun σ ↦ ?_
  rw [sumHalfColor_apply, sumHalfColor_apply, ← decodeSumPair_permIdx hn σ,
    ← decodeSumPair_permIdx hn σ]
  exact hM.2 _ _ (permIdx_lt hn σ) (permIdx_lt hn σ)

private lemma mwlFullStep_correct {t n : ℕ} (hn : 0 < n) (G H : SimpleGraph (Fin n))
    {r : ℕ} {M : List Bool} (hM : MatrixCorrect t n hn G H r M) :
    MatrixCorrect t n hn G H (r + 1) (mwlFullStep t (⟨n, G⟩, ⟨n, H⟩) M) := by
  classical
  let Nt := n ^ t; let Mdim := 2 * n ^ (2 * t); let M' := mwlHalfMatrix t (⟨n, G⟩, ⟨n, H⟩) M
  have hM' := mwlHalfMatrix_correct hn G H hM
  refine ⟨by simp [mwlFullStep, nOf_eq], fun a b ha hb ↦ ?_⟩
  rw [mwlFullStep]; simp only [nOf_eq]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa [Mdim] using mul_add_lt_mul ha hb), Option.getD_some,
    List.getElem_map, List.getElem_range, mul_add_div_eq hb, mul_add_mod_eq hb]
  have hbag_cnt (x y : ℕ) (hx : x < Mdim) (hy : y < Mdim) (w₁ : Fin Nt) :
      ((List.range Nt).filter fun w ↦ mwlMatchPair n t Mdim M' x w y w₁.1).length =
        (sumBag G H t r (decodeSumPair n t x hn)).count
          (sumHalfColor G H t r (decodeSumPair n t (rowPair n t y w₁.1) hn),
           sumHalfColor G H t r (decodeSumPair n t (colPair n t w₁.1 y) hn)) := by
    let target :=
      (sumHalfColor G H t r (decodeSumPair n t (rowPair n t y w₁.1) hn),
       sumHalfColor G H t r (decodeSumPair n t (colPair n t w₁.1 y) hn))
    have heq_f (w : Fin Nt) : mwlMatchPair n t Mdim M' x w.1 y w₁.1 = decide
        ((sumHalfColor G H t r (decodeSumPair n t (rowPair n t x w.1) hn),
          sumHalfColor G H t r (decodeSumPair n t (colPair n t w.1 x) hn)) = target) := by
      rw [Bool.eq_iff_iff, mwlMatchPair, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
      exact and_congr (hM'.2 _ _ (rowPair_lt hn w.2) (rowPair_lt hn w₁.2))
        (hM'.2 _ _ (colPair_lt hx w.2) (colPair_lt hy w₁.2))
    rcases hdx : decodeSumPair n t x hn with px | qx
    · rw [filter_range_length_eq_count (finPowEquivTuple n t hn) _
        (fun u ↦ decide ((mwlHalfColor G t r px.1 u, mwlHalfColor G t r u px.2) = target))
        fun w ↦ by
          rw [heq_f w, decodeSumPair_rowPair hn w.2, decodeSumPair_colPair hn hx w.2, hdx]; rfl]
      simp only [decide_eq_true_eq, sumBag, count_map_univ]; rfl
    · rw [filter_range_length_eq_count (finPowEquivTuple n t hn) _
        (fun u ↦ decide ((mwlHalfColor H t r qx.1 u, mwlHalfColor H t r u qx.2) = target))
        fun w ↦ by
          rw [heq_f w, decodeSumPair_rowPair hn w.2, decodeSumPair_colPair hn hx w.2, hdx]; rfl]
      simp only [decide_eq_true_eq, sumBag, count_map_univ]; rfl
  have hbag_target (y : ℕ) (hy : y < Mdim) (c : MWLHalfColor t r × MWLHalfColor t r)
      (hc : c ∈ sumBag G H t r (decodeSumPair n t y hn)) : ∃ w₁ : Fin Nt, c =
      (sumHalfColor G H t r (decodeSumPair n t (rowPair n t y w₁.1) hn),
       sumHalfColor G H t r (decodeSumPair n t (colPair n t w₁.1 y) hn)) := by
    rcases hdy : decodeSumPair n t y hn with py | qy <;> rw [hdy] at hc <;>
    · simp only [sumBag, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨u, rfl⟩
      refine ⟨(finPowEquivTuple n t hn).symm u, ?_⟩
      have hu : tupleOfNat n t ((finPowEquivTuple n t hn).symm u).1 hn = u :=
        (finPowEquivTuple n t hn).apply_symm_apply u
      rw [decodeSumPair_rowPair hn ((finPowEquivTuple n t hn).symm u).2,
        decodeSumPair_colPair hn hy ((finPowEquivTuple n t hn).symm u).2, hdy, hu]; rfl
  have hbag_iff : mwlSameMultiset n t M' a b = true ↔
      sumBag G H t r (decodeSumPair n t a hn) = sumBag G H t r (decodeSumPair n t b hn) := by
    rw [mwlSameMultiset]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hc1, hc2⟩; refine Multiset.ext.mpr fun c ↦ ?_
      by_cases hca : c ∈ sumBag G H t r (decodeSumPair n t a hn)
      · obtain ⟨w₁, rfl⟩ := hbag_target a ha c hca
        rw [← hbag_cnt a a ha ha w₁, ← hbag_cnt b a hb ha w₁]; exact hc1 w₁.1 w₁.2
      · by_cases hcb : c ∈ sumBag G H t r (decodeSumPair n t b hn)
        · obtain ⟨w₂, rfl⟩ := hbag_target b hb c hcb
          rw [← hbag_cnt a b ha hb w₂, ← hbag_cnt b b hb hb w₂]; exact hc2 w₂.1 w₂.2
        · rw [Multiset.count_eq_zero.mpr hca, Multiset.count_eq_zero.mpr hcb]
    · intro hbag; refine ⟨fun w₁ hw₁ ↦ ?_, fun w₂ hw₂ ↦ ?_⟩
      · rw [hbag_cnt a a ha ha ⟨w₁, hw₁⟩, hbag_cnt b a hb ha ⟨w₁, hw₁⟩, hbag]
      · rw [hbag_cnt a b ha hb ⟨w₂, hw₂⟩, hbag_cnt b b hb hb ⟨w₂, hw₂⟩, hbag]
  have hcol_iff : sumColor G H t (r + 1) (decodeSumPair n t a hn) =
      sumColor G H t (r + 1) (decodeSumPair n t b hn) ↔
        sumHalfColor G H t r (decodeSumPair n t a hn) =
          sumHalfColor G H t r (decodeSumPair n t b hn) ∧
        sumBag G H t r (decodeSumPair n t a hn) = sumBag G H t r (decodeSumPair n t b hn) := by
    cases decodeSumPair n t a hn <;> cases decodeSumPair n t b hn <;>
      · simp only [sumColor, sumHalfColor, sumBag, mwlColor_succ]; exact Prod.ext_iff
  rw [Bool.and_eq_true, hM'.2 a b ha hb, hbag_iff, hcol_iff]

/-- Correctness of `mwlMatrixRun` after `n ^ (2 * t)` full rounds of refinement. -/
theorem mwlMatrixRun_correct {t n : ℕ} (hn : 0 < n) (G H : SimpleGraph (Fin n)) :
    MatrixCorrect t n hn G H (n ^ (2 * t)) (mwlMatrixRun t (⟨n, G⟩, ⟨n, H⟩)) := by
  rw [mwlMatrixRun]; simp only [nOf_eq]
  have hiter : ∀ k : ℕ, MatrixCorrect t n hn G H k (Computability.iterUnary
      (fun q ↦ mwlFullStep t q.1.1 q.2) (mwlInitMatrix t) (⟨n, G⟩, ⟨n, H⟩) k) := fun k ↦ by
    induction k with
    | zero => rw [Computability.iterUnary_zero]; exact mwlInitMatrix_correct hn G H
    | succ k ih => rw [Computability.iterUnary_succ]; exact mwlFullStep_correct hn G H ih
  exact hiter (n ^ (2 * t))
end Correctness
end Papers.arxiv_2302_10538
