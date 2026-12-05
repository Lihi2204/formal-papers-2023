module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for Derandomization of Quantum Algorithm for Triangle Finding

This module formalizes the foundational definitions for Guanzhong Li and Lvzhou Li,
*Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`):

* **Bit-register encoding and XOR oracle** (`main.tex:104-111`, Eq. (1)): edge weights
  `a : Fin M` are encoded in `Nat.clog 2 M` qubits (`WeightBits M := Fin (Nat.clog 2 M) → ZMod 2`),
  giving the involutive bitwise-XOR value oracle `weightOracleStep M` (`O² = I`) via
  `Cslib.Quantum.valueOracle` and `Cslib.Quantum.addStep`.
* **Triangle sum promised problem** (`main.tex:113-120`, Definition 1 `prob:triangle_sum`):
  undirected edge-weighted simple graphs (`WeightedGraph n M`), target triangles
  (`IsTargetTriangle`), the at-most-one-triangle promise (`HasAtMostOneTargetTriangle`),
  and deterministic solvability (`TriangleSumSolves`) via `Cslib.Quantum.runValue` and
  `Cslib.Quantum.measureOut`.
* **Triangle finding specialization** (`main.tex:128-135`, Corollary 1): simple graph triangles
  (`IsGraphTriangle`) and the `M = 4, d = 3` reduction (`adjWeightedGraph`).
* **Compositional quantum query programs** (`QProg`): a concrete unitary/query-count
  representation compiling directly to `Cslib.Quantum.runValue` with sequential composition,
  inversion (using `O² = I`), iteration, workspace lifting, classical control, and single-query
  register loading (`QProg.querySlot`).
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum

/-! ### Bit-register encoding and involutive XOR oracle (Eq. (1)) -/

/-- The `⌈log₂ M⌉`-qubit bit-register storing edge weights in `[M] = {0, …, M - 1}` under
bitwise XOR (addition in `ZMod 2`). -/
abbrev WeightBits (M : ℕ) := Fin (Nat.clog 2 M) → ZMod 2

/-- Binary encoding of a weight `a ∈ [M]` into `Nat.clog 2 M` qubits. -/
def encodeWeight (M : ℕ) (a : Fin M) : WeightBits M :=
  fun k ↦ (((a.val / 2 ^ k.val) % 2 : ℕ) : ZMod 2)

/-- Binary decoding of `Nat.clog 2 M` qubits back into a natural number. -/
def decodeWeight (M : ℕ) (v : WeightBits M) : ℕ :=
  ∑ k : Fin (Nat.clog 2 M), (v k).val * 2 ^ k.val

private theorem zmod_two_natCast_val (x : ℕ) : (((x % 2 : ℕ) : ZMod 2)).val = x % 2 := by
  have h : x % 2 < 2 := Nat.mod_lt x (by decide)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

private theorem binary_sum_eq (m x : ℕ) :
    (∑ k : Fin m, ((x / 2 ^ k.val) % 2) * 2 ^ k.val) = x % 2 ^ m := by
  induction m generalizing x with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hdiv : ∀ k : Fin m, x / (2 * 2 ^ k.val) = (x / 2) / 2 ^ k.val := fun k ↦ by
      rw [Nat.div_div_eq_div_mul]
    simp_rw [hdiv]
    have hmul :
        (∑ k : Fin m, ((x / 2) / 2 ^ k.val % 2) * (2 * 2 ^ k.val)) =
          2 * ∑ k : Fin m, ((x / 2) / 2 ^ k.val % 2) * 2 ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hmul, ih (x / 2)]
    have hmod : x % (2 * 2 ^ m) = x % 2 + 2 * ((x / 2) % 2 ^ m) := by
      have h1 := Nat.div_add_mod x 2
      have h2 := Nat.div_add_mod (x / 2) (2 ^ m)
      have hlt : x % 2 + 2 * ((x / 2) % 2 ^ m) < 2 * 2 ^ m := by
        have ha : x % 2 < 2 := Nat.mod_lt x (by decide)
        have hb : (x / 2) % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
        omega
      have heq : x = (2 * 2 ^ m) * ((x / 2) / 2 ^ m) + (x % 2 + 2 * ((x / 2) % 2 ^ m)) := by
        linarith
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact hmod.symm

/-- Decoding `encodeWeight M a` recovers `a.val` for every `a : Fin M`. -/
theorem decodeWeight_encodeWeight (M : ℕ) (a : Fin M) :
    decodeWeight M (encodeWeight M a) = a.val := by
  unfold decodeWeight encodeWeight
  simp_rw [zmod_two_natCast_val]
  rw [binary_sum_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt (Nat.le_pow_clog (by decide) M))

/-- `encodeWeight M` is injective on `Fin M`. -/
theorem encodeWeight_injective (M : ℕ) : Function.Injective (encodeWeight M) := by
  intro a b hab
  apply Fin.ext
  have := congrArg (decodeWeight M) hab
  rwa [decodeWeight_encodeWeight, decodeWeight_encodeWeight] at this

/-- Every element of `WeightBits M` is its own additive inverse (`v ⊕ v = 0`). -/
theorem weightBits_add_self (M : ℕ) (v : WeightBits M) : v + v = 0 := by
  ext k
  change v k + v k = 0
  generalize v k = b
  fin_cases b <;> decide

/-- Encoding `0 : Fin M` yields the all-zero bitstring. -/
theorem encodeWeight_zero (M : ℕ) (hM : 0 < M) : encodeWeight M ⟨0, hM⟩ = 0 := by
  ext k
  simp [encodeWeight]

/-- The per-entry unitary step `|b⟩ ↦ |b ⊕ A_{i,j}⟩` of the triangle-sum edge-weight oracle
(Eq. (1), `main.tex:107-111`), instantiated via `Cslib.Quantum.addStep`. -/
noncomputable def weightOracleStep (M : ℕ) (a : Fin M) :
    EuclideanSpace ℂ (WeightBits M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WeightBits M) :=
  addStep (encodeWeight M a)

/-- Coordinate evaluation of `weightOracleStep M a`. -/
@[simp] theorem weightOracleStep_apply (M : ℕ) (a : Fin M)
    (φ : EuclideanSpace ℂ (WeightBits M)) (v : WeightBits M) :
    (weightOracleStep M a φ).ofLp v = φ.ofLp (v - encodeWeight M a) := by
  exact addStep_apply (encodeWeight M a) φ v

/-- Action of `weightOracleStep M a` on computational basis states: `|b⟩ ↦ |b ⊕ a⟩`. -/
theorem weightOracleStep_ket (M : ℕ) (a : Fin M) (b : WeightBits M) :
    weightOracleStep M a (ket b) = ket (b + encodeWeight M a) := by
  exact addStep_ket (encodeWeight M a) b

/-- The bitwise-XOR oracle step is an involution (`O² = I`, `main.tex:111`). -/
theorem weightOracleStep_involutive (M : ℕ) (a : Fin M)
    (φ : EuclideanSpace ℂ (WeightBits M)) :
    weightOracleStep M a (weightOracleStep M a φ) = φ := by
  ext v
  simp only [weightOracleStep_apply, sub_sub]
  rw [weightBits_add_self, sub_zero]

/-- The inverse of `weightOracleStep M a` equals itself. -/
theorem weightOracleStep_symm (M : ℕ) (a : Fin M) :
    (weightOracleStep M a).symm = weightOracleStep M a := by
  apply LinearIsometryEquiv.ext
  intro φ
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (weightOracleStep_involutive M a φ).symm

/-- Querying a zero-weight entry acts as the identity. -/
theorem weightOracleStep_zero (M : ℕ) (hM : 0 < M)
    (φ : EuclideanSpace ℂ (WeightBits M)) :
    weightOracleStep M ⟨0, hM⟩ φ = φ := by
  ext v
  simp [weightOracleStep_apply, encodeWeight_zero M hM]

/-! ### Weighted simple graphs and the triangle sum promised problem (Definition 1) -/

/-- An undirected edge-weighted simple graph on `n` vertices with weights in `[M]`,
represented by its symmetric zero-diagonal edge-weight matrix `A ∈ [M]^{n × n}`
(`main.tex:104-105`). -/
@[ext] structure WeightedGraph (n M : ℕ) where
  /-- Edge-weight matrix entry `A_{i,j} ∈ [M]`. -/
  weight : Fin n × Fin n → Fin M
  /-- Undirectedness: `A_{i,j} = A_{j,i}`. -/
  symm : ∀ i j : Fin n, weight (i, j) = weight (j, i)
  /-- Simple graph (no self-loops): diagonal entries are `0`. -/
  diag_zero : ∀ i : Fin n, (weight (i, i)).val = 0

/-- A 3-vertex subset `T ⊆ [n]` is a **target triangle** of `(G, d)` if `T = {a, b, c}` has
cardinality `3` and `A_{a,b} + A_{b,c} + A_{c,a} ≡ d (mod M)` (Definition 1, `main.tex:113-119`,
Eq. (2)). -/
@[expose] def IsTargetTriangle {n M : ℕ} (G : WeightedGraph n M) (d : Fin M)
    (T : Finset (Fin n)) : Prop :=
  T.card = 3 ∧ ∃ a b c : Fin n, T = {a, b, c} ∧
    ((G.weight (a, b)).val + (G.weight (b, c)).val + (G.weight (c, a)).val) % M = d.val

theorem isTargetTriangle_iff {n M : ℕ} (G : WeightedGraph n M) (d : Fin M)
    (T : Finset (Fin n)) :
    IsTargetTriangle G d T ↔
      T.card = 3 ∧ ∃ a b c : Fin n, T = {a, b, c} ∧
        ((G.weight (a, b)).val + (G.weight (b, c)).val + (G.weight (c, a)).val) % M = d.val :=
  Iff.rfl

private theorem sum_perm_eq {n M : ℕ} (G : WeightedGraph n M) (a b c a' b' c' : Fin n)
    (hab' : a' ≠ b') (hbc' : b' ≠ c') (hca' : c' ≠ a')
    (ha' : a' = a ∨ a' = b ∨ a' = c) (hb' : b' = a ∨ b' = b ∨ b' = c)
    (hc' : c' = a ∨ c' = b ∨ c' = c) :
    (G.weight (a, b)).val + (G.weight (b, c)).val + (G.weight (c, a)).val =
      (G.weight (a', b')).val + (G.weight (b', c')).val + (G.weight (c', a')).val := by
  have hs1 : (G.weight (a, b)).val = (G.weight (b, a)).val := congrArg Fin.val (G.symm a b)
  have hs2 : (G.weight (b, c)).val = (G.weight (c, b)).val := congrArg Fin.val (G.symm b c)
  have hs3 : (G.weight (c, a)).val = (G.weight (a, c)).val := congrArg Fin.val (G.symm c a)
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab'
    | exact absurd rfl hbc'
    | exact absurd rfl hca'
    | omega

/-- Helper: given any three pairwise distinct vertices `a, b, c` forming `T = {a, b, c}`,
`IsTargetTriangle G d T` holds iff `A_{a,b} + A_{b,c} + A_{c,a} ≡ d (mod M)`. -/
theorem isTargetTriangle_triple_iff {n M : ℕ} (G : WeightedGraph n M) (d : Fin M)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsTargetTriangle G d ({a, b, c} : Finset (Fin n)) ↔
      ((G.weight (a, b)).val + (G.weight (b, c)).val + (G.weight (c, a)).val) % M = d.val := by
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hca.symm]
  constructor
  · rintro ⟨_, a', b', c', hEq, hsum⟩
    have ha' : a' ∈ ({a, b, c} : Finset (Fin n)) := by rw [hEq]; simp
    have hb' : b' ∈ ({a, b, c} : Finset (Fin n)) := by rw [hEq]; simp
    have hc' : c' ∈ ({a, b, c} : Finset (Fin n)) := by rw [hEq]; simp
    have hcard' : ({a', b', c'} : Finset (Fin n)).card = 3 := by rw [← hEq, hcard]
    have hab' : a' ≠ b' := by
      intro h; subst h
      have hle : ({a', a', c'} : Finset (Fin n)).card ≤ 2 := by
        rw [Finset.insert_eq_of_mem (by simp)]
        exact Finset.card_le_two
      omega
    have hbc' : b' ≠ c' := by
      intro h; subst h
      have hle : ({a', b', b'} : Finset (Fin n)).card ≤ 2 := by
        have : ({a', b', b'} : Finset (Fin n)) = {a', b'} := by ext x; simp
        rw [this]
        exact Finset.card_le_two
      omega
    have hca' : c' ≠ a' := by
      intro h; subst h
      have hle : ({c', b', c'} : Finset (Fin n)).card ≤ 2 := by
        have : ({c', b', c'} : Finset (Fin n)) = {c', b'} := by ext x; simp [or_comm]
        rw [this]
        exact Finset.card_le_two
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb' hc'
    rw [sum_perm_eq G a b c a' b' c' hab' hbc' hca' ha' hb' hc', hsum]
  · intro hsum
    exact ⟨hcard, a, b, c, rfl, hsum⟩

/-- The promise of the **triangle sum promised problem** (`main.tex:120`): the graph `G` contains
at most one target triangle with edge-weight sum `d (mod M)`. -/
@[expose] def HasAtMostOneTargetTriangle {n M : ℕ} (G : WeightedGraph n M) (d : Fin M) : Prop :=
  ∀ T₁ T₂ : Finset (Fin n), IsTargetTriangle G d T₁ → IsTargetTriangle G d T₂ → T₁ = T₂

theorem HasAtMostOneTargetTriangle.unique {n M : ℕ} {G : WeightedGraph n M} {d : Fin M}
    (h : HasAtMostOneTargetTriangle G d) {T₁ T₂ : Finset (Fin n)}
    (h₁ : IsTargetTriangle G d T₁) (h₂ : IsTargetTriangle G d T₂) : T₁ = T₂ :=
  h T₁ T₂ h₁ h₂

/-- A `T`-query quantum value-query algorithm `(U, ψ₀, out)` in the `Cslib.Quantum.runValue`
model **deterministically solves** the triangle sum promised problem for `(n, M, d)` if, on every
`WeightedGraph n M` with at most one target triangle, measuring the final state and applying `out`
returns `some Δ` with probability `1` when `Δ` is the unique target triangle and returns `none`
with probability `1` when no target triangle exists (`main.tex:123-126`). -/
@[expose] def TriangleSumSolves {n M : ℕ} (d : Fin M) {W : Type*} [Fintype W] (T : ℕ)
    (U : ℕ → ValueState (Fin n × Fin n) (WeightBits M) W →ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) W)
    (ψ₀ : ValueState (Fin n × Fin n) (WeightBits M) W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : (Fin n × Fin n) × WeightBits M × W → Option (Finset (Fin n))) : Prop :=
  ∀ (G : WeightedGraph n M), HasAtMostOneTargetTriangle G d →
    (∀ Δ : Finset (Fin n), IsTargetTriangle G d Δ →
      measureOut (runValue (weightOracleStep M) U ψ₀ G.weight T)
        (by rw [norm_runValue, hψ₀]) out = PMF.pure (some Δ)) ∧
    ((∀ Δ : Finset (Fin n), ¬ IsTargetTriangle G d Δ) →
      measureOut (runValue (weightOracleStep M) U ψ₀ G.weight T)
        (by rw [norm_runValue, hψ₀]) out = PMF.pure none)

/-! ### Triangle finding as a special case (Corollary 1, `main.tex:128-135`) -/

/-- A 3-vertex subset `T ⊆ [n]` is a triangle in a simple graph `G : SimpleGraph (Fin n)`. -/
@[expose] def IsGraphTriangle {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  T.card = 3 ∧ ∃ a b c : Fin n, T = {a, b, c} ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a

/-- The promise that a simple graph `G` contains at most one triangle. -/
@[expose] def HasAtMostOneGraphTriangle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ T₁ T₂ : Finset (Fin n), IsGraphTriangle G T₁ → IsGraphTriangle G T₂ → T₁ = T₂

/-- Adjacency-matrix embedding of a simple graph `G` into `WeightedGraph n 4` with edge weights
in `{0, 1} ⊆ [4]` (`main.tex:133`). -/
@[expose] def adjWeightedGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    WeightedGraph n 4 where
  weight p := if G.Adj p.1 p.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  symm i j := by simp only [G.adj_comm]
  diag_zero i := by simp

/-- Setting `M = 4, d = 3` and `A ∈ {0, 1}^{n × n}` reduces triangle finding to the triangle sum
problem (`main.tex:132-135`). -/
theorem isTargetTriangle_adjWeightedGraph_iff {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T : Finset (Fin n)) :
    IsTargetTriangle (adjWeightedGraph G) ⟨3, by decide⟩ T ↔ IsGraphTriangle G T := by
  constructor
  · rintro ⟨hcard, a, b, c, hEq, hsum⟩
    refine ⟨hcard, a, b, c, hEq, ?_⟩
    simp only [adjWeightedGraph] at hsum
    by_cases hab : G.Adj a b <;> by_cases hbc : G.Adj b c <;> by_cases hca : G.Adj c a <;>
      simp [hab, hbc, hca] at hsum ⊢
  · rintro ⟨hcard, a, b, c, hEq, hab, hbc, hca⟩
    exact ⟨hcard, a, b, c, hEq, by simp [adjWeightedGraph, hab, hbc, hca]⟩

/-- The at-most-one-triangle promise transfers cleanly under `adjWeightedGraph`. -/
theorem hasAtMostOneTargetTriangle_adjWeightedGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : HasAtMostOneGraphTriangle G) :
    HasAtMostOneTargetTriangle (adjWeightedGraph G) ⟨3, by decide⟩ := by
  intro T₁ T₂ h₁ h₂
  rw [isTargetTriangle_adjWeightedGraph_iff] at h₁ h₂
  exact hG T₁ T₂ h₁ h₂

/-! ### Compositional quantum query programs (`QProg`) -/

/-- A `QProg ι V W` is an explicit `queries`-query quantum value-query subroutine on
`ValueState ι V W`, given by `queries + 1` input-independent unitary operators
`steps 0, …, steps queries` interleaved with `queries` oracle calls. -/
structure QProg (ι V W : Type*) [Fintype ι] [Fintype V] [Fintype W] where
  /-- Number of oracle queries made by this subroutine. -/
  queries : ℕ
  /-- Input-independent unitaries `U₀, U₁, …, U_queries`. -/
  steps : Fin (queries + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W

section QProgAPI

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Evaluate a sequence of `q + 1` unitaries interleaved with `q` oracle calls to
`valueOracle step x`. -/
noncomputable def evalSteps (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (x : ι → α) :
    ∀ q : ℕ, (Fin (q + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) →
      (ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W)
  | 0, U => U 0
  | q + 1, U =>
      (evalSteps step x q (fun i ↦ U i.castSucc)).trans
        ((valueOracle step x).trans (U (Fin.last (q + 1))))

/-- The input-dependent unitary implemented by a quantum query program `P` on oracle input `x`. -/
noncomputable def QProg.eval (P : QProg ι V W)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W :=
  evalSteps step x P.queries P.steps

/-- Extend the `Fin (P.queries + 1)` unitary sequence of `P` to `ℕ → ...` for
`Cslib.Quantum.runValue`. -/
noncomputable def QProg.toSeq (P : QProg ι V W) :
    ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W :=
  fun t ↦ if h : t < P.queries + 1 then (P.steps ⟨t, h⟩).toLinearIsometry else LinearIsometry.id

private theorem evalSteps_eq_runValue
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α)
    (q : ℕ) (U : Fin (q + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W)
    (Vseq : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (hV : ∀ (i : Fin (q + 1)), Vseq i.val = (U i).toLinearIsometry)
    (ψ₀ : ValueState ι V W) :
    evalSteps step x q U ψ₀ = runValue step Vseq ψ₀ x q := by
  induction q with
  | zero =>
    simp only [evalSteps, runValue]
    have h0 := hV 0
    exact congrArg (fun f ↦ f ψ₀) h0.symm
  | succ q ih =>
    simp only [evalSteps, LinearIsometryEquiv.trans_apply, runValue]
    have hprev := ih (fun i ↦ U i.castSucc) (fun i ↦ hV i.castSucc)
    rw [hprev]
    have hlast := hV (Fin.last (q + 1))
    exact congrArg (fun f ↦ f (valueOracle step x (runValue step Vseq ψ₀ x q))) hlast.symm

/-- Executing `P.eval step x ψ₀` coincides identically with `Cslib.Quantum.runValue` after
`P.queries` queries. -/
theorem QProg.eval_eq_runValue (P : QProg ι V W)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α)
    (ψ₀ : ValueState ι V W) :
    P.eval step x ψ₀ = runValue step P.toSeq ψ₀ x P.queries := by
  refine evalSteps_eq_runValue step x P.queries P.steps P.toSeq ?_ ψ₀
  intro i
  simp [QProg.toSeq, i.isLt]

/-- A 0-query program implementing a fixed input-independent unitary `U`. -/
noncomputable def QProg.ofUnitary (U : ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) :
    QProg ι V W where
  queries := 0
  steps _ := U

@[simp] theorem QProg.queries_ofUnitary (U : ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) :
    (QProg.ofUnitary U).queries = 0 := by
  rfl

@[simp] theorem QProg.eval_ofUnitary (U : ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    (QProg.ofUnitary U).eval step x = U := by
  rfl

/-- The 1-query program calling `valueOracle step x` directly. -/
noncomputable def QProg.singleQuery : QProg ι V W where
  queries := 1
  steps _ := LinearIsometryEquiv.refl ℂ _

@[simp] theorem QProg.queries_singleQuery :
    (QProg.singleQuery (ι := ι) (V := V) (W := W)).queries = 1 := by
  rfl

@[simp] theorem QProg.eval_singleQuery
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    (QProg.singleQuery (ι := ι) (V := V) (W := W)).eval step x = valueOracle step x := by
  ext ψ p
  simp [QProg.eval, QProg.singleQuery, evalSteps]

private noncomputable def appendSteps {q₁ q₂ : ℕ}
    (U₁ : Fin (q₁ + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W)
    (U₂ : Fin (q₂ + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) :
    Fin (q₁ + q₂ + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W :=
  fun i ↦
    if hlt : i.val < q₁ then
      U₁ ⟨i.val, by omega⟩
    else if heq : i.val = q₁ then
      (U₁ (Fin.last q₁)).trans (U₂ 0)
    else
      U₂ ⟨i.val - q₁, by omega⟩

private theorem evalSteps_append
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α)
    {q₁ q₂ : ℕ}
    (U₁ : Fin (q₁ + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W)
    (U₂ : Fin (q₂ + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) :
    evalSteps step x (q₁ + q₂) (appendSteps U₁ U₂) =
      (evalSteps step x q₁ U₁).trans (evalSteps step x q₂ U₂) := by
  induction q₂ with
  | zero =>
    have hlast : appendSteps U₁ U₂ (Fin.last q₁) = (U₁ (Fin.last q₁)).trans (U₂ 0) := by
      simp [appendSteps]
    cases q₁ with
    | zero =>
      ext ψ p
      simp [evalSteps, appendSteps]
    | succ q₁ =>
      have hcast :
          (fun i : Fin (q₁ + 1) ↦ appendSteps U₁ U₂ i.castSucc) =
            (fun i : Fin (q₁ + 1) ↦ U₁ i.castSucc) := by
        funext i
        have hi : i.val < q₁ + 1 := i.isLt
        simp only [appendSteps, Fin.val_castSucc, hi, ↓reduceDIte]
        rfl
      ext ψ p
      simp only [evalSteps, hcast, hlast, LinearIsometryEquiv.trans_apply]
  | succ q₂ ih =>
    have hcast :
        (fun i : Fin (q₁ + q₂ + 1) ↦ appendSteps U₁ U₂ i.castSucc) =
          appendSteps U₁ (fun i : Fin (q₂ + 1) ↦ U₂ i.castSucc) := by
      funext i
      by_cases hlt : i.val < q₁
      · simp [appendSteps, hlt]
      · by_cases heq : i.val = q₁
        · simp [appendSteps, heq]
        · simp only [appendSteps, Fin.val_castSucc, hlt, ↓reduceDIte, heq]
          rfl
    have hlast : appendSteps U₁ U₂ (Fin.last (q₁ + q₂ + 1)) = U₂ (Fin.last (q₂ + 1)) := by
      have h1 : ¬ (q₁ + q₂ + 1 < q₁) := by omega
      have h2 : ¬ (q₁ + q₂ + 1 = q₁) := by omega
      simp only [appendSteps, Fin.val_last, h1, ↓reduceDIte, h2]
      congr 1
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    have hlhs :
        evalSteps step x (q₁ + (q₂ + 1)) (appendSteps U₁ U₂) =
          (evalSteps step x (q₁ + q₂) (fun i ↦ appendSteps U₁ U₂ i.castSucc)).trans
            ((valueOracle step x).trans (appendSteps U₁ U₂ (Fin.last (q₁ + q₂ + 1)))) := rfl
    rw [hlhs, hcast, hlast, ih (fun i ↦ U₂ i.castSucc)]
    ext ψ p
    simp [evalSteps, LinearIsometryEquiv.trans_apply]

/-- Sequential composition `P₂.comp P₁` (applying `P₁` first, then `P₂`), using
`P₁.queries + P₂.queries` queries. -/
noncomputable def QProg.comp (P₂ P₁ : QProg ι V W) : QProg ι V W where
  queries := P₁.queries + P₂.queries
  steps := appendSteps P₁.steps P₂.steps

@[simp] theorem QProg.queries_comp (P₂ P₁ : QProg ι V W) :
    (P₂.comp P₁).queries = P₁.queries + P₂.queries := by
  rfl

@[simp] theorem QProg.eval_comp (P₂ P₁ : QProg ι V W)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    (P₂.comp P₁).eval step x = (P₁.eval step x).trans (P₂.eval step x) :=
  evalSteps_append step x P₁.steps P₂.steps

/-- Iterating a program `P` `k` times, using `k * P.queries` queries. -/
noncomputable def QProg.pow (P : QProg ι V W) : ℕ → QProg ι V W
  | 0 => QProg.ofUnitary (LinearIsometryEquiv.refl ℂ _)
  | k + 1 => P.comp (P.pow k)

@[simp] theorem QProg.queries_pow (P : QProg ι V W) (k : ℕ) :
    (P.pow k).queries = k * P.queries := by
  induction k with
  | zero => simp [QProg.pow]
  | succ k ih =>
    simp only [QProg.pow, QProg.queries_comp, ih]
    ring

/-- Evaluating `P.pow k` iterates `P.eval step x` `k` times. -/
theorem QProg.eval_pow_apply (P : QProg ι V W) (k : ℕ)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α)
    (ψ : ValueState ι V W) :
    (P.pow k).eval step x ψ = (P.eval step x)^[k] ψ := by
  induction k with
  | zero => simp [QProg.pow]
  | succ k ih =>
    rw [QProg.pow, QProg.eval_comp, LinearIsometryEquiv.trans_apply, ih,
      Function.iterate_succ_apply']

/-- Exact adjoint/inverse program `P.symm` (reversing the unitary sequence and taking inverses),
requiring the same number of queries whenever the oracle step is involutive (`O† = O`). -/
noncomputable def QProg.symm (P : QProg ι V W) : QProg ι V W where
  queries := P.queries
  steps i := (P.steps i.rev).symm

@[simp] theorem QProg.queries_symm (P : QProg ι V W) : P.symm.queries = P.queries := by
  rfl

private theorem valueOracle_symm_eq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (hinv : ∀ a, (step a).symm = step a) (x : ι → α) :
    (valueOracle (W := W) step x).symm = valueOracle step x := by
  apply LinearIsometryEquiv.ext
  intro ψ
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext ⟨i, v, w⟩
  simp only [valueOracle_apply]
  have hinner :
      (WithLp.toLp 2 fun v' ↦
          (step (x i) (WithLp.toLp 2 fun v'' ↦ ψ.ofLp (i, v'', w))).ofLp v') =
        step (x i) (WithLp.toLp 2 fun v'' ↦ ψ.ofLp (i, v'', w)) := by
    ext v'; rfl
  rw [hinner]
  have hstep : step (x i) (step (x i) (WithLp.toLp 2 fun v' ↦ ψ.ofLp (i, v', w))) =
      WithLp.toLp 2 fun v' ↦ ψ.ofLp (i, v', w) := by
    have hs := hinv (x i)
    have h1 := (step (x i)).symm_apply_apply (WithLp.toLp 2 fun v' ↦ ψ.ofLp (i, v', w))
    rwa [hs] at h1
  rw [hstep]

private theorem evalSteps_succ_head
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    ∀ (q : ℕ) (U : Fin (q + 2) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W),
      evalSteps step x (q + 1) U =
        (U 0).trans ((valueOracle step x).trans (evalSteps step x q (fun j ↦ U j.succ)))
  | 0, U => by
    ext ψ p
    simp [evalSteps]
  | q + 1, U => by
    have ih := evalSteps_succ_head step x q (fun i ↦ U i.castSucc)
    have hsucc : (fun j : Fin (q + 1) ↦ (U j.succ.castSucc)) =
        (fun j : Fin (q + 1) ↦ (fun k : Fin (q + 2) ↦ U k.succ) j.castSucc) := by
      funext j
      rfl
    change (evalSteps step x (q + 1) (fun i ↦ U i.castSucc)).trans
        ((valueOracle step x).trans (U (Fin.last (q + 2)))) = _
    rw [ih]
    have h0 : U (0 : Fin (q + 2)).castSucc = U 0 := rfl
    have hlast : U (Fin.last (q + 2)) = U (Fin.last (q + 1)).succ := by
      congr 1
    rw [h0, hsucc, hlast]
    ext ψ p
    simp [evalSteps, LinearIsometryEquiv.trans_apply]

private theorem evalSteps_symm
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (hinv : ∀ a, (step a).symm = step a) (x : ι → α) :
    ∀ (q : ℕ) (U : Fin (q + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W),
      evalSteps step x q (fun i ↦ (U i.rev).symm) = (evalSteps step x q U).symm
  | 0, U => by
    ext ψ p
    simp [evalSteps]
  | q + 1, U => by
    have hO : (valueOracle (W := W) step x).symm = valueOracle step x :=
      valueOracle_symm_eq step hinv x
    have hrev_succ :
        (fun i : Fin (q + 1) ↦ (U i.castSucc.rev).symm) =
          fun i : Fin (q + 1) ↦ ((fun j : Fin (q + 1) ↦ U j.succ) i.rev).symm := by
      funext i
      congr 2
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
      omega
    have hlast_rev : (Fin.last (q + 1)).rev = (0 : Fin (q + 2)) := by
      apply Fin.ext; simp
    calc
      evalSteps step x (q + 1) (fun i ↦ (U i.rev).symm)
          = (evalSteps step x q (fun i ↦ (U i.castSucc.rev).symm)).trans
              ((valueOracle step x).trans (U (Fin.last (q + 1)).rev).symm) := rfl
      _ = (evalSteps step x q (fun j ↦ U j.succ)).symm.trans
              ((valueOracle step x).trans (U 0).symm) := by
            rw [hrev_succ, evalSteps_symm step hinv x q (fun j ↦ U j.succ), hlast_rev]
      _ = ((U 0).trans ((valueOracle step x).trans
              (evalSteps step x q (fun j ↦ U j.succ)))).symm := by
            ext ψ p
            simp [LinearIsometryEquiv.trans_apply, hO]
      _ = (evalSteps step x (q + 1) U).symm := by rw [← evalSteps_succ_head]

/-- When every oracle step is involutive (`(step a).symm = step a`), `P.symm` implements
`(P.eval step x).symm`. -/
@[simp] theorem QProg.eval_symm (P : QProg ι V W)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (hinv : ∀ a, (step a).symm = step a) (x : ι → α) :
    P.symm.eval step x = (P.eval step x).symm :=
  evalSteps_symm step hinv x P.queries P.steps

/-- Reindex the workspace register of a quantum query program along an equivalence `e : W₁ ≃ W₂`. -/
noncomputable def QProg.reindexWork {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (P : QProg ι V W₁) : QProg ι V W₂ where
  queries := P.queries
  steps k :=
    let iso : ValueState ι V W₁ ≃ₗᵢ[ℂ] ValueState ι V W₂ :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodCongr (.refl ι) (Equiv.prodCongr (.refl V) e))
    iso.symm.trans ((P.steps k).trans iso)

@[simp] theorem QProg.queries_reindexWork {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (P : QProg ι V W₁) : (P.reindexWork e).queries = P.queries := by
  rfl

private theorem valueOracle_reindexWork_apply {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α)
    (ψ : ValueState ι V W₁) :
    let iso : ValueState ι V W₁ ≃ₗᵢ[ℂ] ValueState ι V W₂ :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodCongr (.refl ι) (Equiv.prodCongr (.refl V) e))
    valueOracle step x (iso ψ) = iso (valueOracle step x ψ) := by
  intro iso
  ext ⟨i, v, w₂⟩
  change (valueOracle step x (iso ψ)).ofLp (i, v, w₂) =
    (valueOracle step x ψ).ofLp (i, v, e.symm w₂)
  simp only [valueOracle_apply]
  congr 2

private theorem evalSteps_reindexWork {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α)
    (q : ℕ) (U : Fin (q + 1) → ValueState ι V W₁ ≃ₗᵢ[ℂ] ValueState ι V W₁) :
    let iso : ValueState ι V W₁ ≃ₗᵢ[ℂ] ValueState ι V W₂ :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodCongr (.refl ι) (Equiv.prodCongr (.refl V) e))
    evalSteps step x q (fun k ↦ iso.symm.trans ((U k).trans iso)) =
      iso.symm.trans ((evalSteps step x q U).trans iso) := by
  intro iso
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [evalSteps]
    rw [ih (fun i ↦ U i.castSucc)]
    apply LinearIsometryEquiv.ext
    intro ψ
    simp only [LinearIsometryEquiv.trans_apply]
    rw [valueOracle_reindexWork_apply e step x, LinearIsometryEquiv.symm_apply_apply]

/-- Evaluating `P.reindexWork e` conjugates `P.eval step x` by the workspace reindexing
isometry. -/
theorem QProg.eval_reindexWork {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (P : QProg ι V W₁)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    let iso : ValueState ι V W₁ ≃ₗᵢ[ℂ] ValueState ι V W₂ :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodCongr (.refl ι) (Equiv.prodCongr (.refl V) e))
    (P.reindexWork e).eval step x = iso.symm.trans ((P.eval step x).trans iso) :=
  evalSteps_reindexWork e step x P.queries P.steps

/-- Apply a family of unitaries `F g` fiberwise over a classical control register `G` in the
workspace `W × G`. -/
noncomputable def fiberUnitary {G : Type*} [Fintype G]
    (F : G → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) :
    ValueState ι V (W × G) ≃ₗᵢ[ℂ] ValueState ι V (W × G) :=
  let e : (ι × V × (W × G)) ≃ (G × (ι × V × W)) :=
    { toFun := fun (i, v, w, g) ↦ (g, i, v, w)
      invFun := fun (g, i, v, w) ↦ (i, v, w, g)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let iso1 : ValueState ι V (W × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (G × (ι × V × W)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let curry : EuclideanSpace ℂ (G × (ι × V × W)) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : G ↦ ValueState ι V W) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd G (ι × V × W)).symm).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ : G ↦ fun _ : ι × V × W ↦ ℂ))
  (iso1.trans curry).trans ((LinearIsometryEquiv.piLpCongrRight 2 F).trans (iso1.trans curry).symm)

/-- Coordinate evaluation of `fiberUnitary F` at `(i, v, w, g)`. -/
@[simp] theorem fiberUnitary_apply {G : Type*} [Fintype G]
    (F : G → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W)
    (ψ : ValueState ι V (W × G)) (i : ι) (v : V) (w : W) (g : G) :
    (fiberUnitary F ψ).ofLp (i, v, w, g) =
      (F g (WithLp.toLp 2 fun p : ι × V × W ↦ ψ.ofLp (p.1, p.2.1, p.2.2, g))).ofLp (i, v, w) := by
  rfl

/-- Classically controlled quantum query program: given a family `P g` of `q`-query programs
indexed by a classical register `g : G`, runs `P g` on each `g`-fiber using `q` queries total. -/
noncomputable def QProg.controlled {G : Type*} [Fintype G] (q : ℕ)
    (P : G → QProg ι V W) (hq : ∀ g, (P g).queries = q) : QProg ι V (W × G) where
  queries := q
  steps k := fiberUnitary fun g ↦ (P g).steps ⟨k.val, by rw [hq g]; exact k.isLt⟩

@[simp] theorem QProg.queries_controlled {G : Type*} [Fintype G] (q : ℕ)
    (P : G → QProg ι V W) (hq : ∀ g, (P g).queries = q) :
    (QProg.controlled q P hq).queries = q := by
  rfl

private theorem fiberUnitary_trans {G : Type*} [Fintype G]
    (F₁ F₂ : G → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) :
    (fiberUnitary F₁).trans (fiberUnitary F₂) = fiberUnitary (fun g ↦ (F₁ g).trans (F₂ g)) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨i, v, w, g⟩
  simp only [LinearIsometryEquiv.trans_apply, fiberUnitary_apply]

private theorem valueOracle_eq_fiberUnitary {G : Type*} [Fintype G]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    valueOracle (W := W × G) step x = fiberUnitary (fun _ : G ↦ valueOracle step x) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨i, v, w, g⟩
  simp only [fiberUnitary_apply, valueOracle_apply]

private theorem evalSteps_eq_of_queries_eq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α)
    {q₁ q₂ : ℕ} (h : q₁ = q₂)
    (U : Fin (q₂ + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) :
    evalSteps step x q₁ (fun k ↦ U ⟨k.val, h ▸ k.isLt⟩) = evalSteps step x q₂ U := by
  subst h
  rfl

/-- Evaluating a classically controlled program applies `(P g).eval step x` on each `g`-fiber. -/
theorem QProg.eval_controlled {G : Type*} [Fintype G] (q : ℕ)
    (P : G → QProg ι V W) (hq : ∀ g, (P g).queries = q)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    (QProg.controlled q P hq).eval step x = fiberUnitary (fun g ↦ (P g).eval step x) := by
  have hgen :
      ∀ (m : ℕ) (U : G → Fin (m + 1) → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W),
        evalSteps step x m (fun k ↦ fiberUnitary fun g ↦ U g k) =
          fiberUnitary fun g ↦ evalSteps step x m (U g) := by
    intro m U
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [evalSteps]
      rw [ih (fun g i ↦ U g i.castSucc), valueOracle_eq_fiberUnitary,
        fiberUnitary_trans, fiberUnitary_trans]
  have hmain := hgen q (fun g k ↦ (P g).steps ⟨k.val, by rw [hq g]; exact k.isLt⟩)
  refine hmain.trans ?_
  congr 1
  funext g
  exact evalSteps_eq_of_queries_eq step x (hq g).symm (P g).steps

/-- Lift a quantum query program `P : QProg ι V W` to `W × G`, acting identically on `G`. -/
noncomputable def QProg.liftLeft (G : Type*) [Fintype G] (P : QProg ι V W) :
    QProg ι V (W × G) :=
  QProg.controlled P.queries (fun _ ↦ P) (fun _ ↦ rfl)

@[simp] theorem QProg.queries_liftLeft (G : Type*) [Fintype G] (P : QProg ι V W) :
    (P.liftLeft G).queries = P.queries := by
  rfl

/-- Evaluating `P.liftLeft G` applies `P.eval step x` independently on every `G`-fiber. -/
theorem QProg.eval_liftLeft (G : Type*) [Fintype G] (P : QProg ι V W)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    (P.liftLeft G).eval step x = fiberUnitary (fun _ : G ↦ P.eval step x) :=
  QProg.eval_controlled P.queries (fun _ ↦ P) (fun _ ↦ rfl) step x

end QProgAPI

/-! ### Single-query register loading (`QProg.querySlot`) -/

/-- Addition modulo `n` on `Fin n` (valid for all `n : ℕ`). -/
def finModAdd {n : ℕ} (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- Subtraction modulo `n` on `Fin n` (valid for all `n : ℕ`). -/
def finModSub {n : ℕ} (a b : Fin n) : Fin n :=
  ⟨(a.val + n - b.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- `finModSub` is a left inverse to `finModAdd`. -/
theorem finModSub_finModAdd {n : ℕ} (a b : Fin n) : finModSub (finModAdd a b) b = a := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  simp only [finModSub, finModAdd]
  have h1 : (a.val + b.val) % n + n - b.val = (a.val + b.val) % n + (n - b.val) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + b.val + (n - b.val) = a.val + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- `finModAdd` is a left inverse to `finModSub`. -/
theorem finModAdd_finModSub {n : ℕ} (a b : Fin n) : finModAdd (finModSub a b) b = a := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  simp only [finModSub, finModAdd]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + n - b.val + b.val = a.val + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Adding `0` on the left is the identity. -/
theorem finModAdd_zero_left {n : ℕ} (hn : 0 < n) (b : Fin n) :
    finModAdd ⟨0, hn⟩ b = b := by
  apply Fin.ext
  simp [finModAdd, Nat.mod_eq_of_lt b.isLt]

/-- Coordinatewise addition modulo `n` on edge indices `Fin n × Fin n`. -/
def pairModAdd {n : ℕ} (p q : Fin n × Fin n) : Fin n × Fin n :=
  (finModAdd p.1 q.1, finModAdd p.2 q.2)

/-- Coordinatewise subtraction modulo `n` on edge indices `Fin n × Fin n`. -/
def pairModSub {n : ℕ} (p q : Fin n × Fin n) : Fin n × Fin n :=
  (finModSub p.1 q.1, finModSub p.2 q.2)

/-- `pairModSub` is a left inverse to `pairModAdd`. -/
theorem pairModSub_pairModAdd {n : ℕ} (p q : Fin n × Fin n) :
    pairModSub (pairModAdd p q) q = p :=
  Prod.ext (finModSub_finModAdd p.1 q.1) (finModSub_finModAdd p.2 q.2)

/-- `pairModAdd` is a left inverse to `pairModSub`. -/
theorem pairModAdd_pairModSub {n : ℕ} (p q : Fin n × Fin n) :
    pairModAdd (pairModSub p q) q = p :=
  Prod.ext (finModAdd_finModSub p.1 q.1) (finModAdd_finModSub p.2 q.2)

/-- Basis permutation swapping `(i₀, v₀, e.symm (v, w'))` with
`(pairModAdd i₀ (addr w'), v, e.symm (v₀, w'))` to route a workspace register slot `v` through
the oracle at address `addr w'`. -/
def querySlotPerm {n : ℕ} {V W W' : Type*} (e : W ≃ V × W') (addr : W' → Fin n × Fin n) :
    Equiv.Perm ((Fin n × Fin n) × V × W) where
  toFun p :=
    let vw := e p.2.2
    (pairModAdd p.1 (addr vw.2), vw.1, e.symm (p.2.1, vw.2))
  invFun q :=
    let v0w := e q.2.2
    (pairModSub q.1 (addr v0w.2), v0w.1, e.symm (q.2.1, v0w.2))
  left_inv p := by
    rcases p with ⟨i, v0, w⟩
    simp only [Equiv.apply_symm_apply, pairModSub_pairModAdd, Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv q := by
    rcases q with ⟨j, v, w⟩
    simp only [Equiv.apply_symm_apply, pairModAdd_pairModSub, Prod.mk.eta, Equiv.symm_apply_apply]

/-- A 1-query program that, on computational basis states with oracle index register `(0, 0)`,
XORs `encodeWeight M (A (addr w'))` into the workspace `V`-slot isolated by `e : W ≃ V × W'`,
leaving `(0, 0)`, the auxiliary oracle answer register `v₀`, and `w'` untouched. -/
noncomputable def QProg.querySlot {n : ℕ} {V W W' : Type*} [Fintype V] [Fintype W]
    (e : W ≃ V × W') (addr : W' → Fin n × Fin n) :
    QProg (Fin n × Fin n) V W :=
  let U : ValueState (Fin n × Fin n) V W ≃ₗᵢ[ℂ] ValueState (Fin n × Fin n) V W :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (querySlotPerm e addr)
  (QProg.ofUnitary U.symm).comp (QProg.singleQuery.comp (QProg.ofUnitary U))

@[simp] theorem QProg.queries_querySlot {n : ℕ} {V W W' : Type*} [Fintype V] [Fintype W]
    (e : W ≃ V × W') (addr : W' → Fin n × Fin n) :
    (QProg.querySlot e addr).queries = 1 := by
  rfl

private theorem piLpCongrLeft_ofLp {P Q : Type*} [Fintype P] [Fintype Q] (σ : P ≃ Q)
    (ψ : EuclideanSpace ℂ P) (q : Q) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ ψ).ofLp q = ψ.ofLp (σ.symm q) :=
  rfl

private theorem piLpCongrLeft_symm_ofLp {P Q : Type*} [Fintype P] [Fintype Q] (σ : P ≃ Q)
    (ψ : EuclideanSpace ℂ Q) (p : P) :
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ).symm ψ).ofLp p = ψ.ofLp (σ p) := by
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- Action of `QProg.querySlot` on a computational basis state `|(i₀, v₀, e.symm (v, w'))⟩`:
leaves `i₀`, `v₀`, and `w'` fixed and adds `encodeWeight M (A (pairModAdd i₀ (addr w')))`
into `v`. When `i₀ = (0, 0)`, this queries `A (addr w')`. -/
theorem QProg.eval_querySlot_ket {n M : ℕ} {W W' : Type*} [Fintype W] [DecidableEq W]
    (e : W ≃ WeightBits M × W') (addr : W' → Fin n × Fin n)
    (A : Fin n × Fin n → Fin M) (i₀ : Fin n × Fin n) (v₀ v : WeightBits M) (w' : W') :
    (QProg.querySlot e addr).eval (weightOracleStep M) A (ket (i₀, v₀, e.symm (v, w'))) =
      ket (i₀, v₀, e.symm (v + encodeWeight M (A (pairModAdd i₀ (addr w'))), w')) := by
  ext ⟨j, u, w⟩
  simp only [QProg.querySlot, QProg.eval_comp, QProg.eval_ofUnitary, QProg.eval_singleQuery,
    LinearIsometryEquiv.trans_apply, piLpCongrLeft_symm_ofLp]
  simp only [querySlotPerm, Equiv.coe_fn_mk, valueOracle_apply, weightOracleStep_apply,
    piLpCongrLeft_ofLp, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, pairModSub_pairModAdd,
    ket_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, hw⟩
    subst h1; subst h2
    have hw' := congrArg e hw
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at hw'
    rcases hw' with ⟨hv, hw''⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext (eq_add_of_sub_eq (by simpa [hw''] using hv)) hw''
  · intro h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, hw⟩
    subst h1; subst h2; subst hw
    simp only [Equiv.apply_symm_apply, add_sub_cancel_right]

/-- Specialization of `QProg.eval_querySlot_ket` at the standard initial oracle index
`i₀ = (0, 0)`. -/
theorem QProg.eval_querySlot_ket_zero {n M : ℕ} (hn : 0 < n) {W W' : Type*} [Fintype W]
    [DecidableEq W] (e : W ≃ WeightBits M × W') (addr : W' → Fin n × Fin n)
    (A : Fin n × Fin n → Fin M) (v₀ v : WeightBits M) (w' : W') :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    (QProg.querySlot e addr).eval (weightOracleStep M) A (ket (zeroIdx, v₀, e.symm (v, w'))) =
      ket (zeroIdx, v₀, e.symm (v + encodeWeight M (A (addr w')), w')) := by
  intro zeroIdx
  rw [QProg.eval_querySlot_ket]
  have hzero : pairModAdd zeroIdx (addr w') = addr w' :=
    Prod.ext (finModAdd_zero_left hn _) (finModAdd_zero_left hn _)
  rw [hzero]

end Papers.arxiv_2309_13268
