module

/- Source paper attribution (adapted work):
   Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and Simone Sisneros-Thiry,
   "Representations of integers as quotients of sums of distinct powers of three",
   arXiv:2308.07252v1 (2023-08-14), https://arxiv.org/abs/2308.07252v1.
   Copyright © 2023 Katie Anders, Madeline Locus Dawsey, Bruce Reznick, Simone Sisneros-Thiry.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode) without warranties (Section 5).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
   The authors and licensors do not endorse this formalization (no endorsement is implied). -/

public import Papers.arxiv_2308_07252.Basic
public import TauCeti.Combinatorics.Digraph.Basic

import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Newman
import PaperLib.NumberTheory.Polynomial.NewmanPolynomial.DigitUniqueness

/-!
# Multiplication Transducer Digraphs and Walk Decompositions

Formalization of the base-$3$ multiplication transducer algorithm, directed graphs, walk-trace
correspondence, indecomposable/decomposable walk decompositions, and non-representability
certificates (Section 1.2 and Section 5.1 of Anders, Dawsey, Reznick, and Sisneros-Thiry,
`arXiv:2308.07252v1`).

## Main declarations

- **Transducer step and directed graphs**:
  - `Papers.arxiv_2308_07252.transducerStep`, `Papers.arxiv_2308_07252.transducerStep_iff_eq`,
    `Papers.arxiv_2308_07252.transducerStep_le_half`,
    `Papers.arxiv_2308_07252.transducerStep.unique_of_qBit`,
    `Papers.arxiv_2308_07252.transducerStep.unique_of_pBit`,
    `Papers.arxiv_2308_07252.transducerNextCarry`.
  - `Papers.arxiv_2308_07252.transducerDigraph`,
    `Papers.arxiv_2308_07252.activeTransducerVertices`,
    `Papers.arxiv_2308_07252.activeTransducerDigraph`.
- **Binary digit lists and Newman polynomials**:
  - `Papers.arxiv_2308_07252.bitsToPoly`, `Papers.arxiv_2308_07252.isNewmanPoly_bitsToPoly`,
    `Papers.arxiv_2308_07252.eval_bitsToPoly`, `Papers.arxiv_2308_07252.coeff_bitsToPoly`,
    `Papers.arxiv_2308_07252.bitsToPoly_append`, `Papers.arxiv_2308_07252.polyToBits`,
    `Papers.arxiv_2308_07252.bitsToPoly_polyToBits`,
    `Papers.arxiv_2308_07252.polyToBits_bitsToPoly`.
- **Valid traces, fundamental identity, and walk equivalence**:
  - `Papers.arxiv_2308_07252.IsValidTransducerTrace`, `Papers.arxiv_2308_07252.traceCarries`,
    `Papers.arxiv_2308_07252.isValidTransducerTraceBool`,
    `Papers.arxiv_2308_07252.isValidTransducerTraceBool_eq_true_iff`,
    `Papers.arxiv_2308_07252.IsValidTransducerTrace.eval_eq`,
    `Papers.arxiv_2308_07252.isTernaryQuotientRep_iff_exists_validTrace`,
    `Papers.arxiv_2308_07252.isTernaryQuotientRep_of_validTrace_bool`,
    `Papers.arxiv_2308_07252.mem_ternaryQuotientSet_iff_reflTransGen`,
    `Papers.arxiv_2308_07252.exists_qBit_false_tail_of_mem_ternaryDistinctPowSet`.
## Source correspondence

- `arXiv:2308.07252v1`:
  - Section 1.2:
    `Papers.arxiv_2308_07252.transducerStep`, `Papers.arxiv_2308_07252.IsValidTransducerTrace`,
    `Papers.arxiv_2308_07252.IsValidTransducerTrace.eval_eq`,
    `Papers.arxiv_2308_07252.isTernaryQuotientRep_iff_exists_validTrace`,
    `Papers.arxiv_2308_07252.exists_qBit_false_tail_of_mem_ternaryDistinctPowSet`.
  - Example `\label{22 example}`, Figure `\label{22digraph}`, Figure `\label{subgraphoftransducer}`:
    `Papers.arxiv_2308_07252.example_22_indecomposable_reps`.
  - Section 5.1 (*Properties of the Directed Graphs*):
    `Papers.arxiv_2308_07252.transducerDigraph`,
    `Papers.arxiv_2308_07252.transducerStep_le_half`,
    `Papers.arxiv_2308_07252.activeTransducerVertices`,
    `Papers.arxiv_2308_07252.activeTransducerDigraph`,
    `Papers.arxiv_2308_07252.mem_ternaryQuotientSet_iff_reflTransGen`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07252

open Polynomial

/-! ### Labeled Transition Step and Multiplication Transducer Digraph -/

section TransducerStep

/-- One step of the base-$3$ multiplication transducer for $m \in \mathbb{N}$ ($m \equiv 1
\pmod{3}$) from carry $v$ to carry $w$, emitting ternary bit `pBit` for $p$ and `qBit` for $q$. -/
def transducerStep (m v w : ℕ) (pBit qBit : Bool) : Prop :=
  if v % 3 = 0 then
    (w = v / 3 ∧ pBit = false ∧ qBit = false) ∨
      (w = v / 3 + (m - 1) / 3 ∧ pBit = true ∧ qBit = true)
  else if v % 3 = 1 then
    w = v / 3 ∧ pBit = true ∧ qBit = false
  else
    w = v / 3 + (m - 1) / 3 + 1 ∧ pBit = false ∧ qBit = true

/-- Unfolding characterization of `Papers.arxiv_2308_07252.transducerStep`. -/
theorem transducerStep_def (m v w : ℕ) (pBit qBit : Bool) :
    transducerStep m v w pBit qBit ↔
      if v % 3 = 0 then
        (w = v / 3 ∧ pBit = false ∧ qBit = false) ∨
          (w = v / 3 + (m - 1) / 3 ∧ pBit = true ∧ qBit = true)
      else if v % 3 = 1 then w = v / 3 ∧ pBit = true ∧ qBit = false
      else w = v / 3 + (m - 1) / 3 + 1 ∧ pBit = false ∧ qBit = true := Iff.rfl

/-- Decidability of `Papers.arxiv_2308_07252.transducerStep`. -/
instance instDecidableTransducerStep (m v w : ℕ) (pBit qBit : Bool) :
    Decidable (transducerStep m v w pBit qBit) :=
  decidable_of_iff' _ (transducerStep_def m v w pBit qBit)

/-- Transitions out of carry $0$ are either `(false, false)` to $0$ or `(true, true)` to
$\lfloor (m - 1)/3 \rfloor$. -/
@[simp, grind =]
theorem transducerStep_zero_left_iff (m w : ℕ) (pb qb : Bool) :
    transducerStep m 0 w pb qb ↔
      (w = 0 ∧ pb = false ∧ qb = false) ∨ (w = (m - 1) / 3 ∧ pb = true ∧ qb = true) := by
  simp [transducerStep_def]

/-- Initial `(true, true)` transition from carry $0$ to $\lfloor (m - 1)/3 \rfloor$. -/
theorem transducerStep_zero_true_true (m : ℕ) :
    transducerStep m 0 ((m - 1) / 3) true true := by simp

/-- Self-loop `(false, false)` transition at carry $0$. -/
theorem transducerStep_zero_false_false (m : ℕ) :
    transducerStep m 0 0 false false := by simp

/-- **Step equation**: when $m \equiv 1 \pmod{3}$, a transition `(pb, qb)` from $v$ to $w$ holds
if and only if $m \cdot \mathrm{qb} + v = \mathrm{pb} + 3 w$. -/
theorem transducerStep_iff_eq {m v w : ℕ} {pb qb : Bool} (hm : m % 3 = 1) :
    transducerStep m v w pb qb ↔ m * qb.toNat + v = pb.toNat + 3 * w := by
  rw [transducerStep_def]
  rcases pb <;> rcases qb <;> split_ifs <;> simp <;> omega

/-- When $m \ge 1$ and $m \equiv 1 \pmod{3}$, every transition preserves $v \le \lfloor m/2
\rfloor$. -/
theorem transducerStep_le_half {m v w : ℕ} {pb qb : Bool}
    (hm : 1 ≤ m) (hm3 : m % 3 = 1) (hv : v ≤ m / 2)
    (hstep : transducerStep m v w pb qb) : w ≤ m / 2 := by
  have hm1 : 1 ≤ m := hm
  have heq := (transducerStep_iff_eq hm3).mp hstep
  have hpb : pb.toNat ≤ 1 := Bool.toNat_le pb
  have hmq : m * qb.toNat ≤ m := by cases qb <;> simp
  omega

/-- Determinism in `(v, qBit)`: target carry and `pBit` are uniquely determined by `(m, v, qBit)`.
-/
theorem transducerStep.unique_of_qBit {m v w₁ w₂ : ℕ} {pb₁ pb₂ qb : Bool}
    (h₁ : transducerStep m v w₁ pb₁ qb) (h₂ : transducerStep m v w₂ pb₂ qb) :
    w₁ = w₂ ∧ pb₁ = pb₂ := by
  rw [transducerStep_def] at h₁ h₂
  split_ifs at h₁ h₂
  · rcases h₁ with ⟨rfl, rfl, hq₁⟩ | ⟨rfl, rfl, hq₁⟩ <;>
      rcases h₂ with ⟨rfl, rfl, hq₂⟩ | ⟨rfl, rfl, hq₂⟩ <;> simp_all
  · rcases h₁ with ⟨rfl, rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
  · rcases h₁ with ⟨rfl, rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩

/-- Determinism in `(v, pBit)`: target carry and `qBit` are uniquely determined by `(m, v, pBit)`.
-/
theorem transducerStep.unique_of_pBit {m v w₁ w₂ : ℕ} {pb qb₁ qb₂ : Bool}
    (h₁ : transducerStep m v w₁ pb qb₁) (h₂ : transducerStep m v w₂ pb qb₂) :
    w₁ = w₂ ∧ qb₁ = qb₂ := by
  rw [transducerStep_def] at h₁ h₂
  split_ifs at h₁ h₂
  · rcases h₁ with ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ <;>
      rcases h₂ with ⟨rfl, hp₂, rfl⟩ | ⟨rfl, hp₂, rfl⟩ <;> simp_all
  · rcases h₁ with ⟨rfl, rfl, rfl⟩; rcases h₂ with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h₁ with ⟨rfl, rfl, rfl⟩; rcases h₂ with ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩

/-- Any transition into carry $0$ emitting `pBit = false` starts at $0$ with `qBit = false`. -/
theorem transducerStep_right_zero_of_pBit_false {m v : ℕ} {qb : Bool}
    (hm : 1 ≤ m) (hm3 : m % 3 = 1) (hstep : transducerStep m v 0 false qb) :
    v = 0 ∧ qb = false := by
  have hm1 : 1 ≤ m := hm
  have heq := (transducerStep_iff_eq hm3).mp hstep
  cases qb
  · exact ⟨by simpa using heq, rfl⟩
  · simp only [Bool.toNat_true, mul_one, Bool.toNat_false, mul_zero, add_zero] at heq; omega

/-- Deterministic next-carry map determined by `(m, v, qb)`. -/
def transducerNextCarry (m v : ℕ) (qb : Bool) : ℕ :=
  if v % 3 = 0 then if qb then v / 3 + (m - 1) / 3 else v / 3
  else if v % 3 = 1 then v / 3
  else v / 3 + (m - 1) / 3 + 1

/-- Unfolding equation for `Papers.arxiv_2308_07252.transducerNextCarry`. -/
theorem transducerNextCarry_def (m v : ℕ) (qb : Bool) :
    transducerNextCarry m v qb =
      if v % 3 = 0 then if qb then v / 3 + (m - 1) / 3 else v / 3
      else if v % 3 = 1 then v / 3
      else v / 3 + (m - 1) / 3 + 1 := rfl

/-- Any transition `transducerStep m v w pb qb` lands at `transducerNextCarry m v qb`. -/
theorem transducerNextCarry_eq_of_transducerStep {m v w : ℕ} {pb qb : Bool}
    (hstep : transducerStep m v w pb qb) : w = transducerNextCarry m v qb := by
  rw [transducerStep_def] at hstep; rw [transducerNextCarry_def]
  split_ifs at hstep ⊢
  all_goals rcases hstep with ⟨rfl, _, hq⟩ | ⟨rfl, _, hq⟩ <;> simp_all

/-- The full multiplication transducer digraph on $\{0, \dots, \lfloor m / 2 \rfloor\}$. -/
def transducerDigraph (m : ℕ) : Digraph (Fin (m / 2 + 1)) where
  Adj u v := ∃ pb qb : Bool, transducerStep m u.val v.val pb qb

/-- Unfolding equation for `Papers.arxiv_2308_07252.transducerDigraph`. -/
theorem transducerDigraph_def (m : ℕ) :
    transducerDigraph m =
      { Adj := fun u v ↦ ∃ pb qb : Bool, transducerStep m u.val v.val pb qb } := rfl

/-- Adjacency characterization for `Papers.arxiv_2308_07252.transducerDigraph`. -/
@[simp, grind =] theorem transducerDigraph_adj (m : ℕ) (u v : Fin (m / 2 + 1)) :
    (transducerDigraph m).Adj u v ↔ ∃ pb qb : Bool, transducerStep m u.val v.val pb qb := Iff.rfl

/-- Active vertex set of the multiplication transducer digraph: $0$ and vertices reachable from
$\lfloor (m - 1)/3 \rfloor$ that can reach $0$. -/
def activeTransducerVertices (m : ℕ) : Set (Fin (m / 2 + 1)) :=
  {v | v.val = 0 ∨
    (Relation.ReflTransGen (transducerDigraph m).Adj ⟨(m - 1) / 3, by omega⟩ v ∧
      Relation.ReflTransGen (transducerDigraph m).Adj v 0)}

/-- Unfolding equation for `Papers.arxiv_2308_07252.activeTransducerVertices`. -/
theorem activeTransducerVertices_def (m : ℕ) :
    activeTransducerVertices m = {v | v.val = 0 ∨
      (Relation.ReflTransGen (transducerDigraph m).Adj ⟨(m - 1) / 3, by omega⟩ v ∧
        Relation.ReflTransGen (transducerDigraph m).Adj v 0)} := rfl

/-- Membership characterization for `Papers.arxiv_2308_07252.activeTransducerVertices`. -/
@[simp, grind =] theorem mem_activeTransducerVertices_iff (m : ℕ) (v : Fin (m / 2 + 1)) :
    v ∈ activeTransducerVertices m ↔ v.val = 0 ∨
      (Relation.ReflTransGen (transducerDigraph m).Adj ⟨(m - 1) / 3, by omega⟩ v ∧
        Relation.ReflTransGen (transducerDigraph m).Adj v 0) := Iff.rfl

/-- The active multiplication transducer digraph induced on `activeTransducerVertices m`. -/
def activeTransducerDigraph (m : ℕ) : Digraph (activeTransducerVertices m) :=
  (transducerDigraph m).induce (activeTransducerVertices m)

/-- Unfolding equation for `Papers.arxiv_2308_07252.activeTransducerDigraph`. -/
theorem activeTransducerDigraph_def (m : ℕ) :
    activeTransducerDigraph m = (transducerDigraph m).induce (activeTransducerVertices m) := rfl

/-- Adjacency characterization for `Papers.arxiv_2308_07252.activeTransducerDigraph`. -/
@[simp, grind =] theorem activeTransducerDigraph_adj (m : ℕ) (u v : activeTransducerVertices m) :
    (activeTransducerDigraph m).Adj u v ↔
      ∃ pb qb : Bool, transducerStep m u.1.val v.1.val pb qb := by
  rw [activeTransducerDigraph_def, Digraph.induce_adj, transducerDigraph_adj]

end TransducerStep

/-! ### Binary Bit Lists and Polynomial Correspondence -/

section BitsAndPolynomials

/-- Convert a little-endian list of Boolean digits to a $\{0, 1\}$-polynomial in $\mathbb{Z}[X]$.
-/
noncomputable def bitsToPoly : List Bool → ℤ[X]
  | [] => 0
  | b :: bs => C (if b then 1 else 0) + X * bitsToPoly bs

/-- Unfolding equation for `Papers.arxiv_2308_07252.bitsToPoly`. -/
theorem bitsToPoly_def (bs : List Bool) :
    bitsToPoly bs = match bs with
      | [] => 0
      | b :: bs' => C (if b then 1 else 0) + X * bitsToPoly bs' := by cases bs <;> rfl

/-- Empty bit list maps to $0$. -/
@[simp, grind =] theorem bitsToPoly_nil : bitsToPoly [] = 0 := rfl

/-- Cons step for `Papers.arxiv_2308_07252.bitsToPoly`. -/
@[simp, grind =] theorem bitsToPoly_cons (b : Bool) (bs : List Bool) :
    bitsToPoly (b :: bs) = C (if b then 1 else 0) + X * bitsToPoly bs := rfl

/-- Coefficient formula for `Papers.arxiv_2308_07252.bitsToPoly`. -/
@[simp] theorem coeff_bitsToPoly (bs : List Bool) (k : ℕ) :
    (bitsToPoly bs).coeff k = if bs[k]? = some true then 1 else 0 := by
  induction bs generalizing k with
  | nil => simp
  | cons b bs ih => cases k with | zero => cases b <;> simp | succ k =>
      cases b <;> simp [coeff_X_mul, ih, coeff_one]

/-- A bit list starting with `true` encodes a Newman polynomial. -/
theorem isNewmanPoly_bitsToPoly {bs : List Bool} (hbs : bs.head? = some true) :
    (bitsToPoly bs).IsNewmanPoly := by
  rw [isNewmanPoly_iff]
  exact ⟨fun k ↦ by rw [coeff_bitsToPoly]; split_ifs <;> simp, by cases bs <;> simp_all⟩

/-- Explicit evaluation formula for `Papers.arxiv_2308_07252.bitsToPoly`. -/
theorem eval_bitsToPoly (bs : List Bool) (x : ℤ) :
    (bitsToPoly bs).eval x =
      ∑ i ∈ Finset.range bs.length, (if bs[i]? = some true then (1 : ℤ) else 0) * x ^ i := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [bitsToPoly_cons, eval_add, eval_C, eval_mul, eval_X, ih, List.length_cons,
      Finset.sum_range_succ', Finset.mul_sum]
    have htail :
        (∑ k ∈ Finset.range bs.length,
          x * ((if bs[k]? = some true then (1 : ℤ) else 0) * x ^ k)) =
          ∑ k ∈ Finset.range bs.length,
            (if (b :: bs)[k + 1]? = some true then (1 : ℤ) else 0) * x ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [List.getElem?_cons_succ, pow_succ']; ring
    rw [htail, add_comm]; cases b <;> simp

/-- Concatenation formula for `Papers.arxiv_2308_07252.bitsToPoly`. -/
theorem bitsToPoly_append (bs₁ bs₂ : List Bool) :
    bitsToPoly (bs₁ ++ bs₂) = bitsToPoly bs₁ + X ^ bs₁.length * bitsToPoly bs₂ := by
  induction bs₁ with
  | nil => simp
  | cons b bs₁ ih =>
    simp only [List.cons_append, bitsToPoly_cons, ih, List.length_cons, pow_succ']; ring

/-- A list of `false`s maps to the zero polynomial. -/
@[simp] theorem bitsToPoly_replicate_false (k : ℕ) :
    bitsToPoly (List.replicate k false) = 0 := by
  induction k with | zero => simp | succ k ih => rw [List.replicate_succ, bitsToPoly_cons, ih]; simp

/-- Appending `false`s leaves `Papers.arxiv_2308_07252.bitsToPoly` unchanged. -/
@[simp] theorem bitsToPoly_append_replicate_false (bs : List Bool) (k : ℕ) :
    bitsToPoly (bs ++ List.replicate k false) = bitsToPoly bs := by
  rw [bitsToPoly_append, bitsToPoly_replicate_false, mul_zero, add_zero]

/-- For a nonempty bit list `bs`, `(bitsToPoly bs).natDegree < bs.length`. -/
theorem natDegree_bitsToPoly_lt {bs : List Bool} (hbs : bs ≠ []) :
    (bitsToPoly bs).natDegree < bs.length := by
  have hle : (bitsToPoly bs).natDegree ≤ bs.length - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_bitsToPoly, List.getElem?_eq_none (by omega)]; simp
  have hpos : 0 < bs.length := List.length_pos_of_ne_nil hbs; omega

/-- If `bs` ends with `true`, then `(bitsToPoly bs).natDegree + 1 = bs.length`. -/
theorem natDegree_bitsToPoly_add_one_eq {bs : List Bool} (hlast : bs.getLast? = some true) :
    (bitsToPoly bs).natDegree + 1 = bs.length := by
  have hne : bs ≠ [] := by intro h0; subst h0; simp at hlast
  have hlt := natDegree_bitsToPoly_lt hne
  have hcoeff : (bitsToPoly bs).coeff (bs.length - 1) = 1 := by
    rw [coeff_bitsToPoly, ← List.getLast?_eq_getElem?, hlast]; simp
  have hle : bs.length - 1 ≤ (bitsToPoly bs).natDegree :=
    le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  omega

/-- Two bit lists of equal length with equal `bitsToPoly` images are identical. -/
theorem eq_of_length_eq_of_bitsToPoly_eq {bs₁ bs₂ : List Bool}
    (hlen : bs₁.length = bs₂.length) (hpoly : bitsToPoly bs₁ = bitsToPoly bs₂) : bs₁ = bs₂ := by
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff i) hpoly
  rw [coeff_bitsToPoly, coeff_bitsToPoly, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂] at hcoeff
  cases hb₁ : bs₁[i] <;> cases hb₂ : bs₂[i] <;> simp_all

/-- Extract the little-endian list of Boolean coefficients of length `p.natDegree + 1`. -/
noncomputable def polyToBits (p : ℤ[X]) : List Bool :=
  (List.range (p.natDegree + 1)).map fun k ↦ decide (p.coeff k = 1)

/-- Unfolding equation for `Papers.arxiv_2308_07252.polyToBits`. -/
theorem polyToBits_def (p : ℤ[X]) :
    polyToBits p = (List.range (p.natDegree + 1)).map fun k ↦ decide (p.coeff k = 1) := rfl

/-- Length of `Papers.arxiv_2308_07252.polyToBits`. -/
@[simp, grind =] theorem length_polyToBits (p : ℤ[X]) :
    (polyToBits p).length = p.natDegree + 1 := by simp [polyToBits_def]

/-- For a Newman polynomial `p`, `polyToBits p` starts with `true`. -/
theorem head?_polyToBits {p : ℤ[X]} (hp : p.IsNewmanPoly) : (polyToBits p).head? = some true := by
  rw [polyToBits_def, List.range_succ_eq_map, List.map_cons, List.head?_cons]
  simp [hp.coeff_zero_eq_one]

/-- For a Newman polynomial `p`, `polyToBits p` ends with `true`. -/
theorem getLast?_polyToBits {p : ℤ[X]} (hp : p.IsNewmanPoly) :
    (polyToBits p).getLast? = some true := by
  rw [polyToBits_def, List.range_succ, List.map_append, List.map_singleton,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  simp [hp.coeff_natDegree_eq_one]

/-- Left inverse: `bitsToPoly (polyToBits p) = p` for any Newman polynomial `p`. -/
theorem bitsToPoly_polyToBits {p : ℤ[X]} (hp : p.IsNewmanPoly) : bitsToPoly (polyToBits p) = p := by
  ext k; rw [coeff_bitsToPoly, polyToBits_def, List.getElem?_map]
  by_cases hk : k < p.natDegree + 1
  · rw [List.getElem?_range hk]; rcases hp.coeff_eq_zero_or_one k with h | h <;> simp [h]
  · rw [List.getElem?_eq_none (by simpa using hk), coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- Right inverse: `polyToBits (bitsToPoly bs) = bs` when `bs` starts and ends with `true`. -/
theorem polyToBits_bitsToPoly {bs : List Bool}
    (hhead : bs.head? = some true) (hlast : bs.getLast? = some true) :
    polyToBits (bitsToPoly bs) = bs := by
  have hlen : (polyToBits (bitsToPoly bs)).length = bs.length := by
    rw [length_polyToBits, natDegree_bitsToPoly_add_one_eq hlast]
  exact eq_of_length_eq_of_bitsToPoly_eq hlen
    (bitsToPoly_polyToBits (isNewmanPoly_bitsToPoly hhead))

end BitsAndPolynomials

/-! ### Valid Traces, Fundamental Identity, and Walk Equivalence -/

section TracesAndWalks

/-- Validity of a sequence of `(pBit, qBit)` pairs as a walk in the multiplication transducer for
`m` starting at carry `v_start` and ending at carry `v_end`. -/
def IsValidTransducerTrace (m v_start v_end : ℕ) : List (Bool × Bool) → Prop
  | [] => v_start = v_end
  | (pb, qb) :: rest =>
    ∃ w, transducerStep m v_start w pb qb ∧ IsValidTransducerTrace m w v_end rest

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsValidTransducerTrace`. -/
theorem isValidTransducerTrace_def (m v_start v_end : ℕ) (tr : List (Bool × Bool)) :
    IsValidTransducerTrace m v_start v_end tr ↔ match tr with
      | [] => v_start = v_end
      | (pb, qb) :: rest =>
        ∃ w, transducerStep m v_start w pb qb ∧ IsValidTransducerTrace m w v_end rest := by
  cases tr <;> rfl

/-- Empty trace is valid iff start and end carries agree. -/
@[simp, grind =] theorem isValidTransducerTrace_nil (m v_start v_end : ℕ) :
    IsValidTransducerTrace m v_start v_end [] ↔ v_start = v_end := Iff.rfl

/-- Cons step for `Papers.arxiv_2308_07252.IsValidTransducerTrace`. -/
@[simp, grind =] theorem isValidTransducerTrace_cons (m v_start v_end : ℕ) (pb qb : Bool)
    (rest : List (Bool × Bool)) :
    IsValidTransducerTrace m v_start v_end ((pb, qb) :: rest) ↔
      ∃ w, transducerStep m v_start w pb qb ∧ IsValidTransducerTrace m w v_end rest := Iff.rfl

/-- Trace concatenation splits at an intermediate carry. -/
theorem isValidTransducerTrace_append (m v₀ v₂ : ℕ) (tr₁ tr₂ : List (Bool × Bool)) :
    IsValidTransducerTrace m v₀ v₂ (tr₁ ++ tr₂) ↔
      ∃ v₁, IsValidTransducerTrace m v₀ v₁ tr₁ ∧ IsValidTransducerTrace m v₁ v₂ tr₂ := by
  induction tr₁ generalizing v₀ with
  | nil => simp only [List.nil_append, isValidTransducerTrace_nil]
           exact ⟨fun h ↦ ⟨v₀, rfl, h⟩, fun ⟨_, h0, h⟩ ↦ h0 ▸ h⟩
  | cons step rest ih =>
    rcases step with ⟨pb, qb⟩
    simp only [List.cons_append, isValidTransducerTrace_cons]
    refine ⟨fun ⟨w, hstep, hrest⟩ ↦ ?_, fun ⟨v₁, ⟨w, hstep, h₁⟩, h₂⟩ ↦ ?_⟩
    · obtain ⟨v₁, h₁, h₂⟩ := (ih w).mp hrest; exact ⟨v₁, ⟨w, hstep, h₁⟩, h₂⟩
    · exact ⟨w, hstep, (ih w).mpr ⟨v₁, h₁, h₂⟩⟩

/-- Determinism of valid traces from the `pBit` sequence. -/
theorem IsValidTransducerTrace.unique_of_fst {m v v₁ v₂ : ℕ} {tr₁ tr₂ : List (Bool × Bool)}
    (h₁ : IsValidTransducerTrace m v v₁ tr₁) (h₂ : IsValidTransducerTrace m v v₂ tr₂)
    (hfst : tr₁.map Prod.fst = tr₂.map Prod.fst) : tr₁ = tr₂ ∧ v₁ = v₂ := by
  induction tr₁ generalizing v tr₂ with
  | nil =>
    cases tr₂ with
    | nil => rw [isValidTransducerTrace_nil] at h₁ h₂; exact ⟨rfl, h₁.symm.trans h₂⟩
    | cons _ _ => simp at hfst
  | cons s₁ rest₁ ih =>
    cases tr₂ with
    | nil => simp at hfst
    | cons s₂ rest₂ =>
      rcases s₁ with ⟨pb₁, qb₁⟩; rcases s₂ with ⟨pb₂, qb₂⟩
      simp only [List.map_cons, List.cons.injEq] at hfst
      rcases hfst with ⟨rfl, hrest⟩
      obtain ⟨w₁, hs₁, hr₁⟩ := h₁; obtain ⟨w₂, hs₂, hr₂⟩ := h₂
      obtain ⟨rfl, rfl⟩ := transducerStep.unique_of_pBit hs₁ hs₂
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ hrest; exact ⟨rfl, rfl⟩

/-- Determinism of valid traces from the `qBit` sequence. -/
theorem IsValidTransducerTrace.unique_of_snd {m v v₁ v₂ : ℕ} {tr₁ tr₂ : List (Bool × Bool)}
    (h₁ : IsValidTransducerTrace m v v₁ tr₁) (h₂ : IsValidTransducerTrace m v v₂ tr₂)
    (hsnd : tr₁.map Prod.snd = tr₂.map Prod.snd) : tr₁ = tr₂ ∧ v₁ = v₂ := by
  induction tr₁ generalizing v tr₂ with
  | nil =>
    cases tr₂ with
    | nil => rw [isValidTransducerTrace_nil] at h₁ h₂; exact ⟨rfl, h₁.symm.trans h₂⟩
    | cons _ _ => simp at hsnd
  | cons s₁ rest₁ ih =>
    cases tr₂ with
    | nil => simp at hsnd
    | cons s₂ rest₂ =>
      rcases s₁ with ⟨pb₁, qb₁⟩; rcases s₂ with ⟨pb₂, qb₂⟩
      simp only [List.map_cons, List.cons.injEq] at hsnd
      rcases hsnd with ⟨rfl, hrest⟩
      obtain ⟨w₁, hs₁, hr₁⟩ := h₁; obtain ⟨w₂, hs₂, hr₂⟩ := h₂
      obtain ⟨rfl, rfl⟩ := transducerStep.unique_of_qBit hs₁ hs₂
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ hrest; exact ⟨rfl, rfl⟩

/-- Strictly interior carries visited along a trace starting from `v` (empty if length $\le 1$). -/
def traceCarries (m v : ℕ) : List (Bool × Bool) → List ℕ
  | [] => []
  | (_, qb) :: rest => match rest with
    | [] => []
    | _ :: _ => let w := transducerNextCarry m v qb; w :: traceCarries m w rest

/-- Unfolding equation for `Papers.arxiv_2308_07252.traceCarries`. -/
theorem traceCarries_def (m v : ℕ) (tr : List (Bool × Bool)) :
    traceCarries m v tr = match tr with
      | [] => []
      | [_] => []
      | (_, qb) :: rest@(_ :: _) => transducerNextCarry m v qb ::
          traceCarries m (transducerNextCarry m v qb) rest := by
  cases tr with | nil => rfl | cons _ r => cases r <;> rfl

/-- Empty trace has no interior carries. -/
@[simp, grind =] theorem traceCarries_nil (m v : ℕ) : traceCarries m v [] = [] := rfl

/-- Single-step trace has no strictly interior carries. -/
@[simp, grind =] theorem traceCarries_singleton (m v : ℕ) (s : Bool × Bool) :
    traceCarries m v [s] = [] := rfl

/-- Recursive step for `Papers.arxiv_2308_07252.traceCarries` on traces of length at least $2$. -/
@[simp, grind =] theorem traceCarries_cons_cons (m v : ℕ) (pb qb : Bool) (s : Bool × Bool)
    (rest : List (Bool × Bool)) :
    traceCarries m v ((pb, qb) :: s :: rest) =
      transducerNextCarry m v qb :: traceCarries m (transducerNextCarry m v qb) (s :: rest) := rfl

/-- Strictly interior carries of a concatenation of two nonempty valid traces. -/
theorem traceCarries_append {m v₀ v₁ : ℕ} {tr₁ tr₂ : List (Bool × Bool)}
    (h₁ : tr₁ ≠ []) (h₂ : tr₂ ≠ []) (htrace : IsValidTransducerTrace m v₀ v₁ tr₁) :
    traceCarries m v₀ (tr₁ ++ tr₂) =
      traceCarries m v₀ tr₁ ++ [v₁] ++ traceCarries m v₁ tr₂ := by
  induction tr₁ generalizing v₀ with
  | nil => exact absurd rfl h₁
  | cons step₁ rest₁ ih =>
    rcases step₁ with ⟨pb, qb⟩
    obtain ⟨w, hstep, hrest⟩ := htrace
    have hw : w = transducerNextCarry m v₀ qb := transducerNextCarry_eq_of_transducerStep hstep
    cases rest₁ with
    | nil =>
      rw [isValidTransducerTrace_nil] at hrest; subst hrest
      cases tr₂ with | nil => exact absurd rfl h₂ | cons s₂ r₂ =>
        rw [List.singleton_append, traceCarries_cons_cons, ← hw]; simp
    | cons s₁ r₁ =>
      have hih := ih (List.cons_ne_nil s₁ r₁) hrest
      rw [List.cons_append] at hih
      rw [List.cons_append, List.cons_append, traceCarries_cons_cons, traceCarries_cons_cons,
        ← hw, hih]; simp

/-- A carry `u` appears as a strictly interior carry iff the trace splits at `u`. -/
theorem mem_traceCarries_iff_split {m v₀ v_end u : ℕ} {tr : List (Bool × Bool)}
    (htrace : IsValidTransducerTrace m v₀ v_end tr) :
    u ∈ traceCarries m v₀ tr ↔
      ∃ tr₁ tr₂ : List (Bool × Bool), tr₁ ≠ [] ∧ tr₂ ≠ [] ∧ tr = tr₁ ++ tr₂ ∧
        IsValidTransducerTrace m v₀ u tr₁ ∧ IsValidTransducerTrace m u v_end tr₂ := by
  constructor
  · intro hu
    induction tr generalizing v₀ with
    | nil => simp at hu
    | cons step rest ih =>
      rcases step with ⟨pb, qb⟩
      cases rest with
      | nil => simp at hu
      | cons s r =>
        obtain ⟨w, hstep, hrest⟩ := htrace
        have hw : w = transducerNextCarry m v₀ qb := transducerNextCarry_eq_of_transducerStep hstep
        rw [traceCarries_cons_cons, ← hw, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact ⟨[(pb, qb)], s :: r, List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl,
            ⟨u, hstep, rfl⟩, hrest⟩
        · obtain ⟨r₁, r₂, hr₁, hr₂, heq, htr₁, htr₂⟩ := ih hrest hu'
          exact ⟨(pb, qb) :: r₁, r₂, List.cons_ne_nil _ _, hr₂, by rw [heq]; rfl,
            ⟨w, hstep, htr₁⟩, htr₂⟩
  · rintro ⟨tr₁, tr₂, h₁, h₂, rfl, htr₁, _⟩
    rw [traceCarries_append h₁ h₂ htr₁]; simp

/-- Every carry along a valid trace starting at $v \le \lfloor m/2 \rfloor$ is at most $\lfloor
m/2 \rfloor$. -/
theorem IsValidTransducerTrace.le_half {m v v' : ℕ} {tr : List (Bool × Bool)}
    (hm : 1 ≤ m) (hm3 : m % 3 = 1) (hv : v ≤ m / 2)
    (htrace : IsValidTransducerTrace m v v' tr) : v' ≤ m / 2 := by
  induction tr generalizing v with
  | nil => rw [isValidTransducerTrace_nil] at htrace; exact htrace ▸ hv
  | cons _ _ ih =>
    obtain ⟨_, hstep, hrest⟩ := htrace; exact ih (transducerStep_le_half hm hm3 hv hstep) hrest

/-- Every interior carry in `traceCarries` along a trace starting at $v \le \lfloor m/2 \rfloor$
is at most $\lfloor m/2 \rfloor$. -/
theorem IsValidTransducerTrace.traceCarries_le_half {m v v' : ℕ} {tr : List (Bool × Bool)}
    (hm : 1 ≤ m) (hm3 : m % 3 = 1) (hv : v ≤ m / 2)
    (htrace : IsValidTransducerTrace m v v' tr) : ∀ u ∈ traceCarries m v tr, u ≤ m / 2 := by
  intro u hu
  obtain ⟨tr₁, _, _, _, _, htr₁, _⟩ := (mem_traceCarries_iff_split htrace).mp hu
  exact htr₁.le_half hm hm3 hv

/-- Fast decidable verifier for `Papers.arxiv_2308_07252.IsValidTransducerTrace`. -/
def isValidTransducerTraceBool (m v_start v_end : ℕ) : List (Bool × Bool) → Bool
  | [] => decide (v_start = v_end)
  | (pb, qb) :: rest =>
    let w := transducerNextCarry m v_start qb
    decide (transducerStep m v_start w pb qb) && isValidTransducerTraceBool m w v_end rest

/-- Unfolding equation for `Papers.arxiv_2308_07252.isValidTransducerTraceBool`. -/
theorem isValidTransducerTraceBool_def (m v_start v_end : ℕ) (tr : List (Bool × Bool)) :
    isValidTransducerTraceBool m v_start v_end tr = match tr with
      | [] => decide (v_start = v_end)
      | (pb, qb) :: rest =>
        decide (transducerStep m v_start (transducerNextCarry m v_start qb) pb qb) &&
          isValidTransducerTraceBool m (transducerNextCarry m v_start qb) v_end rest := by
  cases tr <;> rfl

/-- Base case for `Papers.arxiv_2308_07252.isValidTransducerTraceBool`. -/
@[simp, grind =] theorem isValidTransducerTraceBool_nil (m v_start v_end : ℕ) :
    isValidTransducerTraceBool m v_start v_end [] = decide (v_start = v_end) := rfl

/-- Cons step for `Papers.arxiv_2308_07252.isValidTransducerTraceBool`. -/
@[simp, grind =] theorem isValidTransducerTraceBool_cons (m v_start v_end : ℕ) (pb qb : Bool)
    (rest : List (Bool × Bool)) :
    isValidTransducerTraceBool m v_start v_end ((pb, qb) :: rest) =
      (decide (transducerStep m v_start (transducerNextCarry m v_start qb) pb qb) &&
        isValidTransducerTraceBool m (transducerNextCarry m v_start qb) v_end rest) := rfl

/-- Equivalence between `isValidTransducerTraceBool` and `IsValidTransducerTrace`. -/
theorem isValidTransducerTraceBool_eq_true_iff (m v_start v_end : ℕ) (tr : List (Bool × Bool)) :
    isValidTransducerTraceBool m v_start v_end tr = true ↔
      IsValidTransducerTrace m v_start v_end tr := by
  induction tr generalizing v_start with
  | nil => simp
  | cons step rest ih =>
    rcases step with ⟨pb, qb⟩
    rw [isValidTransducerTraceBool_cons, isValidTransducerTrace_cons, Bool.and_eq_true,
      decide_eq_true_eq, ih]
    refine ⟨fun ⟨hs, hr⟩ ↦ ⟨_, hs, hr⟩, fun ⟨w, hs, hr⟩ ↦ ?_⟩
    obtain rfl := transducerNextCarry_eq_of_transducerStep hs; exact ⟨hs, hr⟩

/-- Decidability of `Papers.arxiv_2308_07252.IsValidTransducerTrace`. -/
instance instDecidableIsValidTransducerTrace (m v_start v_end : ℕ) (tr : List (Bool × Bool)) :
    Decidable (IsValidTransducerTrace m v_start v_end tr) :=
  decidable_of_iff (isValidTransducerTraceBool m v_start v_end tr = true)
    (isValidTransducerTraceBool_eq_true_iff m v_start v_end tr)

/-- **Fundamental trace identity**: for $m \equiv 1 \pmod{3}$, a valid trace from carry $v$ to
carry $v'$ satisfies $m \cdot q(3) + v = p(3) + 3^{|tr|} v'$. -/
theorem IsValidTransducerTrace.eval_eq {m v v' : ℕ} {tr : List (Bool × Bool)} (hm : m % 3 = 1)
    (htrace : IsValidTransducerTrace m v v' tr) :
    (m : ℤ) * (bitsToPoly (tr.map Prod.snd)).eval 3 + (v : ℤ) =
      (bitsToPoly (tr.map Prod.fst)).eval 3 + (3 : ℤ) ^ tr.length * (v' : ℤ) := by
  induction tr generalizing v with
  | nil => rw [isValidTransducerTrace_nil] at htrace; subst htrace; simp
  | cons step rest ih =>
    rcases step with ⟨pb, qb⟩; obtain ⟨w, hstep, hrest⟩ := htrace
    have heq_nat : m * qb.toNat + v = pb.toNat + 3 * w := (transducerStep_iff_eq hm).mp hstep
    have heq_int :
        (m : ℤ) * (if qb then 1 else 0) + (v : ℤ) = (if pb then 1 else 0) + 3 * (w : ℤ) := by
      have hcast : ((m * qb.toNat + v : ℕ) : ℤ) = ((pb.toNat + 3 * w : ℕ) : ℤ) := by
        exact_mod_cast heq_nat
      cases pb <;> cases qb <;> simp at hcast ⊢ <;> linarith
    have hih := ih hrest
    simp only [List.map_cons, bitsToPoly_cons, eval_add, eval_C, eval_mul, eval_X,
      List.length_cons, pow_succ']
    linarith

private lemma exists_validTrace_of_eval_eq {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 1) :
    ∀ (L : ℕ) (v : ℕ) (a b : ℤ[X]),
      (∀ k, a.coeff k = 0 ∨ a.coeff k = 1) → (∀ k, b.coeff k = 0 ∨ b.coeff k = 1) →
      (∀ k ≥ L, a.coeff k = 0) → (∀ k ≥ L, b.coeff k = 0) →
      (m : ℤ) * b.eval 3 + (v : ℤ) = a.eval 3 →
      IsValidTransducerTrace m v 0
        ((List.range L).map fun k ↦ (decide (a.coeff k = 1), decide (b.coeff k = 1))) := by
  intro L
  induction L with
  | zero =>
    intro v a b _ _ haL hbL heval
    have ha0 : a = 0 := by ext k; exact haL k (Nat.zero_le k)
    have hb0 : b = 0 := by ext k; exact hbL k (Nat.zero_le k)
    rw [ha0, hb0, eval_zero, mul_zero, zero_add] at heval
    simp only [List.range_zero, List.map_nil, isValidTransducerTrace_nil]; omega
  | succ L ih =>
    intro v a b ha hb haL hbL heval
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    let pb : Bool := decide (a.coeff 0 = 1); let qb : Bool := decide (b.coeff 0 = 1)
    have ha0_eq : (pb.toNat : ℤ) = a.coeff 0 := by rcases ha 0 with h | h <;> simp [pb, h]
    have hb0_eq : (qb.toNat : ℤ) = b.coeff 0 := by rcases hb 0 with h | h <;> simp [qb, h]
    have ha_eval : a.eval 3 = a.coeff 0 + 3 * a.divX.eval 3 := by
      conv_lhs => rw [← X_mul_divX_add a]
      simp; ring
    have hb_eval : b.eval 3 = b.coeff 0 + 3 * b.divX.eval 3 := by
      conv_lhs => rw [← X_mul_divX_add b]
      simp; ring
    let wInt : ℤ := a.divX.eval 3 - (m : ℤ) * b.divX.eval 3
    have hw_mul : 3 * wInt = (m : ℤ) * (qb.toNat : ℤ) + (v : ℤ) - (pb.toNat : ℤ) := by
      dsimp [wInt]; rw [ha_eval, hb_eval, ← ha0_eq, ← hb0_eq] at heval; linarith
    have hw_nonneg : 0 ≤ wInt := by
      have hqb_nonneg : (0 : ℤ) ≤ (qb.toNat : ℤ) := Int.natCast_nonneg _
      have hpb_le : (pb.toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le pb
      have hprod : (0 : ℤ) ≤ (m : ℤ) * (qb.toNat : ℤ) := by positivity
      omega
    let w : ℕ := wInt.toNat
    have hw_cast : (w : ℤ) = wInt := Int.toNat_of_nonneg hw_nonneg
    have hstep : transducerStep m v w pb qb := by
      rw [transducerStep_iff_eq hm3]
      have hcast : ((m * qb.toNat + v : ℕ) : ℤ) = ((pb.toNat + 3 * w : ℕ) : ℤ) := by
        push_cast; linarith [hw_mul, hw_cast]
      exact Int.ofNat.inj hcast
    have hih := ih w a.divX b.divX (fun k ↦ by rw [coeff_divX]; exact ha (k + 1))
      (fun k ↦ by rw [coeff_divX]; exact hb (k + 1))
      (fun k hk ↦ by rw [coeff_divX]; exact haL (k + 1) (by omega))
      (fun k hk ↦ by rw [coeff_divX]; exact hbL (k + 1) (by omega))
      (by dsimp [wInt] at hw_cast; linarith)
    have hmap : (List.range L).map
        ((fun k ↦ (decide (a.coeff k = 1), decide (b.coeff k = 1))) ∘ Nat.succ) =
        (List.range L).map fun k ↦ (decide (a.divX.coeff k = 1), decide (b.divX.coeff k = 1)) :=
      List.map_congr_left fun k _ ↦ by simp [coeff_divX]
    rw [hmap]; exact ⟨w, hstep, hih⟩

/-- For any ternary quotient representation `(p, q)` of `m`, `q.natDegree ≤ p.natDegree`. -/
theorem natDegree_right_le_left_of_isTernaryQuotientRep {m : ℤ} {p q : ℤ[X]}
    (h : IsTernaryQuotientRep m p q) : q.natDegree ≤ p.natDegree := by
  have hm_pos : 0 < m := h.pos; have hm_mod : m ≡ 1 [ZMOD 3] := h.modEq_one
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [h.1.eq_of_eval_eq (by decide : (2 : ℤ) ≤ 3) h.2.1 (by linarith [h.2.2])]
  · have hm4 : (4 : ℤ) ≤ m := by change m % 3 = 1 % 3 at hm_mod; omega
    have hq_lo := h.2.1.eval_ge_pow (by decide : (1 : ℤ) ≤ 3)
    have hp_hi := h.1.eval_mul_sub_one_lt (by decide : (2 : ℤ) ≤ 3)
    have h4m : 4 * q.eval 3 ≤ m * q.eval 3 :=
      mul_le_mul_of_nonneg_right hm4 (h.2.1.eval_pos (by decide)).le
    have hpow : (8 : ℤ) * (3 : ℤ) ^ q.natDegree < (3 : ℤ) ^ (p.natDegree + 1) := by
      linarith [h.2.2]
    by_contra hlt
    have hpow_le : (3 : ℤ) ^ (p.natDegree + 1) ≤ (3 : ℤ) ^ q.natDegree :=
      pow_le_pow_right₀ (by decide) (by omega)
    have hq_pos : (0 : ℤ) < (3 : ℤ) ^ q.natDegree := by positivity
    linarith

/-- Minimal-length valid trace realizing a ternary quotient representation `(p, q)` of `m`. -/
theorem IsTernaryQuotientRep.exists_minimal_validTrace {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 1)
    {p q : ℤ[X]} (hrep : IsTernaryQuotientRep (m : ℤ) p q) :
    ∃ tr : List (Bool × Bool), tr.head? = some (true, true) ∧ IsValidTransducerTrace m 0 0 tr ∧
      tr.length = p.natDegree + 1 ∧ p = bitsToPoly (tr.map Prod.fst) ∧
      q = bitsToPoly (tr.map Prod.snd) := by
  let L : ℕ := p.natDegree + 1
  let tr : List (Bool × Bool) :=
    (List.range L).map fun k ↦ (decide (p.coeff k = 1), decide (q.coeff k = 1))
  have hdeg_qp : q.natDegree ≤ p.natDegree := natDegree_right_le_left_of_isTernaryQuotientRep hrep
  have htrace : IsValidTransducerTrace m 0 0 tr :=
    exists_validTrace_of_eval_eq hm hm3 L 0 p q hrep.1.coeff_eq_zero_or_one
      hrep.2.1.coeff_eq_zero_or_one (fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega))
      (fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)) (by simpa using hrep.2.2)
  have hhead : tr.head? = some (true, true) := by
    simp [tr, L, List.range_succ_eq_map, hrep.1.coeff_zero_eq_one, hrep.2.1.coeff_zero_eq_one]
  have hp_eq : p = bitsToPoly (tr.map Prod.fst) := by
    have hmap : tr.map Prod.fst = polyToBits p := by simp [tr, L, polyToBits_def, Function.comp_def]
    rw [hmap, bitsToPoly_polyToBits hrep.1]
  have hq_eq : q = bitsToPoly (tr.map Prod.snd) := by
    ext k; rw [coeff_bitsToPoly, List.getElem?_map, List.getElem?_map]
    by_cases hk : k < L
    · rw [List.getElem?_range hk]; rcases hrep.2.1.coeff_eq_zero_or_one k with h | h <;> simp [h]
    · rw [List.getElem?_eq_none (by simpa using hk), coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  exact ⟨tr, hhead, htrace, by simp [tr, L], hp_eq, hq_eq⟩

/-- **Walk–representation equivalence**: for $m \ge 1$ with $m \equiv 1 \pmod{3}$, $(p, q)$ is a
ternary quotient representation of $m$ if and only if $(p, q)$ is generated by a valid closed
transducer trace at $0$ starting with `(true, true)`. -/
theorem isTernaryQuotientRep_iff_exists_validTrace {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 1)
    (p q : ℤ[X]) :
    IsTernaryQuotientRep (m : ℤ) p q ↔
      ∃ tr : List (Bool × Bool), tr.head? = some (true, true) ∧
        IsValidTransducerTrace m 0 0 tr ∧ p = bitsToPoly (tr.map Prod.fst) ∧
        q = bitsToPoly (tr.map Prod.snd) := by
  constructor
  · intro hrep; obtain ⟨tr, hhead, htrace, -, hp, hq⟩ := hrep.exists_minimal_validTrace hm hm3
    exact ⟨tr, hhead, htrace, hp, hq⟩
  · rintro ⟨tr, hhead, htrace, rfl, rfl⟩
    refine ⟨isNewmanPoly_bitsToPoly (by cases tr <;> simp_all),
      isNewmanPoly_bitsToPoly (by cases tr <;> simp_all), by simpa using htrace.eval_eq hm3⟩

/-- Fast decidable certificate producing a ternary quotient representation from a Boolean-verified
transducer trace. -/
theorem isTernaryQuotientRep_of_validTrace_bool {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 1)
    (tr : List (Bool × Bool)) (hhead : tr.head? = some (true, true))
    (htrace : isValidTransducerTraceBool m 0 0 tr = true) :
    IsTernaryQuotientRep (m : ℤ) (bitsToPoly (tr.map Prod.fst)) (bitsToPoly (tr.map Prod.snd)) :=
  (isTernaryQuotientRep_iff_exists_validTrace hm hm3 _ _).mpr
    ⟨tr, hhead, (isValidTransducerTraceBool_eq_true_iff m 0 0 tr).mp htrace, rfl, rfl⟩

/-- Reachability in `Papers.arxiv_2308_07252.transducerDigraph` is equivalent to existence of a
valid trace.
-/
theorem reflTransGen_transducerDigraph_iff_exists_validTrace {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 1)
    (u v : Fin (m / 2 + 1)) :
    Relation.ReflTransGen (transducerDigraph m).Adj u v ↔
      ∃ tr : List (Bool × Bool), IsValidTransducerTrace m u.val v.val tr := by
  constructor
  · intro h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | @head a c hac _ ih =>
      obtain ⟨pb, qb, hstep⟩ := (transducerDigraph_adj m a c).mp hac
      obtain ⟨rest, hrest⟩ := ih; exact ⟨(pb, qb) :: rest, ⟨c.val, hstep, hrest⟩⟩
  · rintro ⟨tr, htrace⟩; induction tr generalizing u with
    | nil => rw [isValidTransducerTrace_nil] at htrace; rw [Fin.ext htrace]
    | cons step rest ih =>
      rcases step with ⟨pb, qb⟩; obtain ⟨w, hstep, hrest⟩ := htrace
      have hw : w ≤ m / 2 := transducerStep_le_half hm hm3 (Nat.lt_succ_iff.mp u.isLt) hstep
      exact Relation.ReflTransGen.head
        ((transducerDigraph_adj m u ⟨w, Nat.lt_succ_of_le hw⟩).mpr ⟨pb, qb, hstep⟩)
        (ih ⟨w, Nat.lt_succ_of_le hw⟩ hrest)

/-- Every vertex reached in a valid closed trace at $0$ starting with `(true, true)` belongs to
`Papers.arxiv_2308_07252.activeTransducerVertices`. -/
theorem IsValidTransducerTrace.mem_activeTransducerVertices {m u : ℕ}
    (hm : 1 ≤ m) (hm3 : m % 3 = 1) {tr : List (Bool × Bool)}
    (hhead : tr.head? = some (true, true)) (htrace : IsValidTransducerTrace m 0 0 tr)
    (hu : u ∈ traceCarries m 0 tr) :
    ∃ hu_lt : u < m / 2 + 1, (⟨u, hu_lt⟩ : Fin (m / 2 + 1)) ∈ activeTransducerVertices m := by
  have hu_le : u ≤ m / 2 := htrace.traceCarries_le_half hm hm3 (Nat.zero_le _) u hu
  refine ⟨Nat.lt_succ_of_le hu_le, ?_⟩
  obtain ⟨tr₁, tr₂, h₁, _, hsplit, htr₁, htr₂⟩ := (mem_traceCarries_iff_split htrace).mp hu
  cases tr₁ with
  | nil => exact absurd rfl h₁
  | cons step rest₁ =>
    have hstep_eq : step = (true, true) := by
      have hh : (step :: (rest₁ ++ tr₂)).head? = some (true, true) := by simpa [hsplit] using hhead
      simpa using hh
    subst hstep_eq; obtain ⟨w, hstep0, hrest₁⟩ := htr₁
    rw [transducerStep_zero_left_iff] at hstep0
    rcases hstep0 with ⟨_, hfalse, _⟩ | ⟨rfl, _, _⟩
    · simp at hfalse
    · exact Or.inr ⟨(reflTransGen_transducerDigraph_iff_exists_validTrace hm hm3
          ⟨(m - 1) / 3, by omega⟩ ⟨u, Nat.lt_succ_of_le hu_le⟩).mpr ⟨rest₁, hrest₁⟩,
        (reflTransGen_transducerDigraph_iff_exists_validTrace hm hm3
          ⟨u, Nat.lt_succ_of_le hu_le⟩ 0).mpr ⟨tr₂, htr₂⟩⟩

/-- **Digraph reachability characterization**: for $m \ge 1$ with $m \equiv 1 \pmod{3}$, $m \in
\mathcal{A}/\mathcal{A}$ if and only if $0$ is reachable from $\lfloor (m - 1)/3 \rfloor$ in
`Papers.arxiv_2308_07252.transducerDigraph m`. -/
theorem mem_ternaryQuotientSet_iff_reflTransGen {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 1) :
    (m : ℤ) ∈ ternaryQuotientSet ↔
      Relation.ReflTransGen (transducerDigraph m).Adj ⟨(m - 1) / 3, by omega⟩ 0 := by
  rw [mem_ternaryQuotientSet_iff_exists_rep]; constructor
  · rintro ⟨p, q, hrep⟩
    obtain ⟨tr, hhead, htrace, -, -⟩ :=
      (isTernaryQuotientRep_iff_exists_validTrace hm hm3 p q).mp hrep
    cases tr with
    | nil => simp at hhead
    | cons step rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      obtain ⟨w, hstep0, hrest⟩ := htrace; rw [transducerStep_zero_left_iff] at hstep0
      rcases hstep0 with ⟨_, hfalse, _⟩ | ⟨rfl, _, _⟩
      · simp at hfalse
      · exact (reflTransGen_transducerDigraph_iff_exists_validTrace hm hm3
          ⟨(m - 1) / 3, by omega⟩ 0).mpr ⟨rest, hrest⟩
  · intro hreach
    obtain ⟨rest, hrest⟩ := (reflTransGen_transducerDigraph_iff_exists_validTrace hm hm3
      ⟨(m - 1) / 3, by omega⟩ 0).mp hreach
    let tr := (true, true) :: rest
    have htrace : IsValidTransducerTrace m 0 0 tr :=
      ⟨(m - 1) / 3, transducerStep_zero_true_true m, hrest⟩
    exact ⟨bitsToPoly (tr.map Prod.fst), bitsToPoly (tr.map Prod.snd),
      (isTernaryQuotientRep_iff_exists_validTrace hm hm3 _ _).mpr ⟨tr, rfl, htrace, rfl, rfl⟩⟩

/-- **Termination at a sum of distinct powers of $3$**: if a valid trace from $0$ starting with
`(true, true)` reaches a carry $w \in \mathcal{A}$, appending the deterministic `qBit = false`
trace of the base-$3$ expansion of $w$ completes a ternary quotient representation of $m$. -/
theorem exists_qBit_false_tail_of_mem_ternaryDistinctPowSet
    {m w : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 1) {tr : List (Bool × Bool)}
    (hhead : tr.head? = some (true, true)) (htrace : IsValidTransducerTrace m 0 w tr)
    (hw : w ∈ ternaryDistinctPowSet) :
    ∃ (tr_tail : List (Bool × Bool)) (r : ℤ[X]), r.IsNewmanPoly ∧ r.eval 3 = (w : ℤ) ∧
      (∀ e ∈ tr_tail, e.2 = false) ∧ IsValidTransducerTrace m w 0 tr_tail ∧
      bitsToPoly ((tr ++ tr_tail).map Prod.fst) = bitsToPoly (tr.map Prod.fst) + X ^ tr.length * r ∧
      bitsToPoly ((tr ++ tr_tail).map Prod.snd) = bitsToPoly (tr.map Prod.snd) ∧
      IsTernaryQuotientRep (m : ℤ)
        (bitsToPoly (tr.map Prod.fst) + X ^ tr.length * r) (bitsToPoly (tr.map Prod.snd)) := by
  obtain ⟨r, hr, hwr⟩ := (mem_ternaryDistinctPowSet_iff w).mp hw
  let L : ℕ := r.natDegree + 1
  let tr_tail : List (Bool × Bool) :=
    (List.range L).map fun k ↦ (decide (r.coeff k = 1), decide ((0 : ℤ[X]).coeff k = 1))
  have htail_valid : IsValidTransducerTrace m w 0 tr_tail :=
    exists_validTrace_of_eval_eq hm hm3 L w r 0 hr.coeff_eq_zero_or_one (fun _ ↦ Or.inl rfl)
      (fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)) (fun _ _ ↦ rfl) (by simp [hwr])
  have hq_false : ∀ e ∈ tr_tail, e.2 = false := fun e he ↦ by
    simp only [tr_tail, List.mem_map, List.mem_range] at he; obtain ⟨k, _, rfl⟩ := he; simp
  have hfst_eq : bitsToPoly ((tr ++ tr_tail).map Prod.fst) =
      bitsToPoly (tr.map Prod.fst) + X ^ tr.length * r := by
    have hmap_tail : tr_tail.map Prod.fst = polyToBits r := by
      simp [tr_tail, L, polyToBits_def, Function.comp_def]
    rw [List.map_append, bitsToPoly_append, List.length_map, hmap_tail, bitsToPoly_polyToBits hr]
  have hsnd_eq : bitsToPoly ((tr ++ tr_tail).map Prod.snd) = bitsToPoly (tr.map Prod.snd) := by
    have hmap_tail : tr_tail.map Prod.snd = List.replicate L false := by
      apply List.ext_getElem (by simp [tr_tail]); intro i _ _; simp [tr_tail]
    rw [List.map_append, hmap_tail, bitsToPoly_append_replicate_false]
  have hfull : IsValidTransducerTrace m 0 0 (tr ++ tr_tail) :=
    (isValidTransducerTrace_append m 0 0 tr tr_tail).mpr ⟨w, htrace, htail_valid⟩
  have hhead_full : (tr ++ tr_tail).head? = some (true, true) := by cases tr <;> simp_all
  have hrep : IsTernaryQuotientRep (m : ℤ)
      (bitsToPoly (tr.map Prod.fst) + X ^ tr.length * r) (bitsToPoly (tr.map Prod.snd)) := by
    rw [← hfst_eq, ← hsnd_eq]
    exact (isTernaryQuotientRep_iff_exists_validTrace hm hm3 _ _).mpr
      ⟨tr ++ tr_tail, hhead_full, hfull, rfl, rfl⟩
  exact ⟨tr_tail, r, hr, hwr.symm, hq_false, htail_valid, hfst_eq, hsnd_eq, hrep⟩

end TracesAndWalks

end Papers.arxiv_2308_07252
