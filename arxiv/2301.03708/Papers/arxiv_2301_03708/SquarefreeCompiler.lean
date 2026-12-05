module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.Defs
public import Papers.arxiv_2301_03708.DiophantineCircuit

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Squarefree Positive-Integer Compiler (`NatEq → CapSharpComp × PosIntPoly`)

Defines `capSharpMaxSC C x = 1 + ∑_{t ∈ C.terms} ∏_{k ∈ t} x_k` and compiles any finite list of
elementary `ℕ`-equations `eqs : List NatEq` primitive recursively into a `(CapSharpComp,
PosIntPoly)` pair `(C, P)` such that:
`(∀ x : Fin C.numVars → ℕ, (∀ k, 1 ≤ x k) → capSharpMaxSC C x ≤ P.evalCast _ x) ↔
  ¬ ∃ y : ℕ → ℕ, ∀ eq ∈ eqs, eq.holds y`.
-/

public section

namespace Papers.arxiv_2301_03708

/-! ## 1. Worst-Case State Complexity Polynomial of a `(∩, ♯)`-Composition -/

/-- The worst-case deterministic state complexity polynomial `1 + ∑_j ∏_{k ∈ β_j} x_k` of a
`(∩, ♯)`-composition `C`. -/
def capSharpMaxSC (C : CapSharpComp) (x : Fin C.numVars → ℕ) : ℕ :=
  1 + (C.terms.map fun t => (t.map fun k => if hk : k < C.numVars then x ⟨k, hk⟩ else 1).prod).sum

theorem capSharpMaxSC_eq (C : CapSharpComp) (x : Fin C.numVars → ℕ) :
    capSharpMaxSC C x =
      1 + (C.terms.map fun t =>
        (t.map fun k => if hk : k < C.numVars then x ⟨k, hk⟩ else 1).prod).sum := by
  rfl

theorem capSharpMaxSC_pos (C : CapSharpComp) (x : Fin C.numVars → ℕ) :
    1 ≤ capSharpMaxSC C x := by
  rw [capSharpMaxSC_eq]; omega

/-! ## 2. Squarefree Positive-Integer Equations (`PosEq`) -/

section SquarefreeCompiler

/-- Primitive positive-integer equations over `x : Fin M → ℕ` (`∀ k, 1 ≤ x k`) whose squared
residual expands with strictly squarefree negative cross-terms. -/
private inductive PosEq : Type where
  | eqConst (a c : ℕ)
  | eqCopy (a b : ℕ)
  | eqAdd (a b c : ℕ)
  | eqMul (a b c : ℕ)

private def PosEq.Valid (M : ℕ) : PosEq → Prop
  | .eqConst a c => a < M ∧ 1 ≤ c
  | .eqCopy a b => a < M ∧ b < M ∧ a ≠ b
  | .eqAdd a b c => a < M ∧ b < M ∧ c < M ∧ a ≠ c ∧ b ≠ c
  | .eqMul a b c => a < M ∧ b < M ∧ c < M ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private def PosEq.holds (x : ℕ → ℕ) : PosEq → Prop
  | .eqConst a c => x a = c
  | .eqCopy a b => x a = x b
  | .eqAdd a b c => x a + x b = x c
  | .eqMul a b c => x a * x b = x c

/-- Exponent vector of length `M` placing `e₁` at `a` and `e₂` at `b` (summing if `a = b`). -/
private def expVec2 (M a e₁ b e₂ : ℕ) : List ℕ :=
  (List.range M).map fun i => (if i = a then e₁ else 0) + (if i = b then e₂ else 0)

private theorem expVec2_length (M a e₁ b e₂ : ℕ) : (expVec2 M a e₁ b e₂).length = M := by
  simp [expVec2]

private theorem evalMonomial_expVec2 {M a e₁ b e₂ c : ℕ} (ha : a < M) (hb : b < M)
    (x : Fin M → ℕ) :
    evalMonomial (c, expVec2 M a e₁ b e₂) x = c * (x ⟨a, ha⟩ ^ e₁ * x ⟨b, hb⟩ ^ e₂) := by
  rw [evalMonomial_eq]
  congr 1
  have hget : ∀ i : Fin M, (expVec2 M a e₁ b e₂).getD i.1 0 =
      (if i.1 = a then e₁ else 0) + (if i.1 = b then e₂ else 0) := fun i => by
    simp [expVec2, List.getD_eq_getElem?_getD, i.2]
  simp_rw [hget, pow_add]
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ i : Fin M, x i ^ (if i.1 = a then e₁ else 0) = x ⟨a, ha⟩ ^ e₁ := by
    rw [Finset.prod_eq_single ⟨a, ha⟩]
    · simp
    · intro i _ hne
      have : i.1 ≠ a := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∏ i : Fin M, x i ^ (if i.1 = b then e₂ else 0) = x ⟨b, hb⟩ ^ e₂ := by
    rw [Finset.prod_eq_single ⟨b, hb⟩]
    · simp
    · intro i _ hne
      have : i.1 ≠ b := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

private theorem evalMonomial_zero_exp {M c : ℕ} (x : Fin M → ℕ) :
    evalMonomial (c, List.replicate M 0) x = c := by
  rw [evalMonomial_eq]
  simp [List.getD_eq_getElem?_getD]

/-- Positive monomials of a single `PosEq`'s squared residual. -/
private def PosEq.posMonos (M : ℕ) : PosEq → List (ℕ × List ℕ)
  | .eqConst a c => [(1, expVec2 M a 2 a 0), (c * c, List.replicate M 0)]
  | .eqCopy a b => [(1, expVec2 M a 2 a 0), (1, expVec2 M b 2 b 0)]
  | .eqAdd a b c =>
      [(1, expVec2 M a 2 a 0), (1, expVec2 M b 2 b 0), (1, expVec2 M c 2 c 0),
       (2, expVec2 M a 1 b 1)]
  | .eqMul a b c => [(1, expVec2 M a 2 b 2), (1, expVec2 M c 2 c 0)]

/-- Squarefree negative terms of a single `PosEq`'s squared residual. -/
private def PosEq.negTerms : PosEq → List (List ℕ)
  | .eqConst a c => List.replicate (2 * c) [a]
  | .eqCopy a b => [[a, b], [a, b]]
  | .eqAdd a b c => [[a, c], [a, c], [b, c], [b, c]]
  | .eqMul a b c => [[a, b, c], [a, b, c]]

private theorem PosEq.posMonos_valid {M : ℕ} {e : PosEq} (hv : e.Valid M) :
    ∀ m ∈ e.posMonos M, 1 ≤ m.1 ∧ m.2.length = M := by
  cases e with
  | eqConst a c =>
    rcases hv with ⟨_, hc⟩
    intro m hm
    simp only [posMonos, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨le_rfl, expVec2_length M a 2 a 0⟩
    · exact ⟨by nlinarith, List.length_replicate⟩
  | eqCopy a b =>
    intro m hm
    simp only [posMonos, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact ⟨le_rfl, expVec2_length ..⟩
  | eqAdd a b c =>
    intro m hm
    simp only [posMonos, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, expVec2_length ..⟩
    · exact ⟨le_rfl, expVec2_length ..⟩
    · exact ⟨le_rfl, expVec2_length ..⟩
    · exact ⟨by norm_num, expVec2_length ..⟩
  | eqMul a b c =>
    intro m hm
    simp only [posMonos, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact ⟨le_rfl, expVec2_length ..⟩

private theorem PosEq.negTerms_valid {M : ℕ} {e : PosEq} (hv : e.Valid M) :
    ∀ t ∈ e.negTerms, t ≠ [] ∧ t.Nodup ∧ ∀ k ∈ t, k < M := by
  cases e with
  | eqConst a c =>
    rcases hv with ⟨ha, _⟩
    intro t ht
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
    exact ⟨by simp, by simp, fun k hk => by simp only [List.mem_singleton] at hk; omega⟩
  | eqCopy a b =>
    rcases hv with ⟨ha, hb, hab⟩
    intro t ht
    simp only [negTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      exact ⟨by simp, by simp [hab], fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> omega⟩
  | eqAdd a b c =>
    rcases hv with ⟨ha, hb, hc, hac, hbc⟩
    intro t ht
    simp only [negTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by simp [hac], fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> omega⟩
    · exact ⟨by simp, by simp [hac], fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> omega⟩
    · exact ⟨by simp, by simp [hbc], fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> omega⟩
    · exact ⟨by simp, by simp [hbc], fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> omega⟩
  | eqMul a b c =>
    rcases hv with ⟨ha, hb, hc, hab, hac, hbc⟩
    intro t ht
    simp only [negTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      exact ⟨by simp, by simp [hab, hac, hbc], fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> omega⟩

/-- Sum of evaluated negative terms on `x : Fin M → ℕ`. -/
private def evalNegTerms {M : ℕ} (ts : List (List ℕ)) (x : Fin M → ℕ) : ℕ :=
  (ts.map fun t => (t.map fun k => if hk : k < M then x ⟨k, hk⟩ else 1).prod).sum

/-- Residual identity: `posVal - negVal = (residual)^2 ≥ 0`, with equality iff `e.holds x`. -/
private theorem PosEq.residual_spec {M : ℕ} {e : PosEq} (hv : e.Valid M) (x : Fin M → ℕ) :
    let posVal := ((e.posMonos M).map fun m => evalMonomial m x).sum
    let negVal := evalNegTerms e.negTerms x
    negVal ≤ posVal ∧
      (negVal = posVal ↔ e.holds (fun i => if hi : i < M then x ⟨i, hi⟩ else 0)) := by
  cases e with
  | eqConst a c =>
    rcases hv with ⟨ha, _⟩
    have hpos : ((PosEq.eqConst a c).posMonos M |>.map fun m => evalMonomial m x).sum =
        x ⟨a, ha⟩ ^ 2 + c * c := by
      simp [PosEq.posMonos, evalMonomial_expVec2 ha ha, evalMonomial_zero_exp]
    have hneg : evalNegTerms (PosEq.eqConst a c).negTerms x = 2 * c * x ⟨a, ha⟩ := by
      simp [evalNegTerms, PosEq.negTerms, ha]
    dsimp only
    rw [hpos, hneg]
    have hsq : ((x ⟨a, ha⟩ ^ 2 + c * c : ℕ) : ℤ) - ((2 * c * x ⟨a, ha⟩ : ℕ) : ℤ) =
        ((x ⟨a, ha⟩ : ℤ) - (c : ℤ)) ^ 2 := by push_cast; ring
    have hle : 2 * c * x ⟨a, ha⟩ ≤ x ⟨a, ha⟩ ^ 2 + c * c := by
      have hnn : (0 : ℤ) ≤ ((x ⟨a, ha⟩ : ℤ) - (c : ℤ)) ^ 2 := sq_nonneg _
      omega
    refine ⟨hle, ?_⟩
    simp only [PosEq.holds, ha, ↓reduceDIte]
    constructor
    · intro heq
      have h0 : ((x ⟨a, ha⟩ : ℤ) - (c : ℤ)) ^ 2 = 0 := by omega
      have h1 : (x ⟨a, ha⟩ : ℤ) - (c : ℤ) = 0 := sq_eq_zero_iff.mp h0
      omega
    · intro heq; rw [heq]; ring
  | eqCopy a b =>
    rcases hv with ⟨ha, hb, _⟩
    have hpos : ((PosEq.eqCopy a b).posMonos M |>.map fun m => evalMonomial m x).sum =
        x ⟨a, ha⟩ ^ 2 + x ⟨b, hb⟩ ^ 2 := by
      simp [PosEq.posMonos, evalMonomial_expVec2 ha ha, evalMonomial_expVec2 hb hb]
    have hneg : evalNegTerms (PosEq.eqCopy a b).negTerms x = 2 * (x ⟨a, ha⟩ * x ⟨b, hb⟩) := by
      simp only [evalNegTerms, PosEq.negTerms, List.map_cons, List.map_nil, ha, hb, ↓reduceDIte,
        List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
      ring
    dsimp only
    rw [hpos, hneg]
    have hsq : ((x ⟨a, ha⟩ ^ 2 + x ⟨b, hb⟩ ^ 2 : ℕ) : ℤ) -
        ((2 * (x ⟨a, ha⟩ * x ⟨b, hb⟩) : ℕ) : ℤ) = ((x ⟨a, ha⟩ : ℤ) - (x ⟨b, hb⟩ : ℤ)) ^ 2 := by
      push_cast; ring
    have hle : 2 * (x ⟨a, ha⟩ * x ⟨b, hb⟩) ≤ x ⟨a, ha⟩ ^ 2 + x ⟨b, hb⟩ ^ 2 := by
      have hnn : (0 : ℤ) ≤ ((x ⟨a, ha⟩ : ℤ) - (x ⟨b, hb⟩ : ℤ)) ^ 2 := sq_nonneg _
      omega
    refine ⟨hle, ?_⟩
    simp only [PosEq.holds, ha, hb, ↓reduceDIte]
    constructor
    · intro heq
      have h0 : ((x ⟨a, ha⟩ : ℤ) - (x ⟨b, hb⟩ : ℤ)) ^ 2 = 0 := by omega
      have h1 : (x ⟨a, ha⟩ : ℤ) - (x ⟨b, hb⟩ : ℤ) = 0 := sq_eq_zero_iff.mp h0
      omega
    · intro heq; rw [heq]; ring
  | eqAdd a b c =>
    rcases hv with ⟨ha, hb, hc, _, _⟩
    have hpos : ((PosEq.eqAdd a b c).posMonos M |>.map fun m => evalMonomial m x).sum =
        x ⟨a, ha⟩ ^ 2 + x ⟨b, hb⟩ ^ 2 + x ⟨c, hc⟩ ^ 2 + 2 * (x ⟨a, ha⟩ * x ⟨b, hb⟩) := by
      simp only [PosEq.posMonos, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        evalMonomial_expVec2 ha ha, evalMonomial_expVec2 hb hb, evalMonomial_expVec2 hc hc,
        evalMonomial_expVec2 ha hb, pow_zero, pow_one, mul_one, one_mul, add_zero]
      ring
    have hneg : evalNegTerms (PosEq.eqAdd a b c).negTerms x =
        2 * (x ⟨a, ha⟩ * x ⟨c, hc⟩) + 2 * (x ⟨b, hb⟩ * x ⟨c, hc⟩) := by
      simp only [evalNegTerms, PosEq.negTerms, List.map_cons, List.map_nil, ha, hb, hc, ↓reduceDIte,
        List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
      ring
    dsimp only
    rw [hpos, hneg]
    have hsq : ((x ⟨a, ha⟩ ^ 2 + x ⟨b, hb⟩ ^ 2 + x ⟨c, hc⟩ ^ 2 +
          2 * (x ⟨a, ha⟩ * x ⟨b, hb⟩) : ℕ) : ℤ) -
        ((2 * (x ⟨a, ha⟩ * x ⟨c, hc⟩) + 2 * (x ⟨b, hb⟩ * x ⟨c, hc⟩) : ℕ) : ℤ) =
        ((x ⟨a, ha⟩ : ℤ) + (x ⟨b, hb⟩ : ℤ) - (x ⟨c, hc⟩ : ℤ)) ^ 2 := by
      push_cast; ring
    have hle : 2 * (x ⟨a, ha⟩ * x ⟨c, hc⟩) + 2 * (x ⟨b, hb⟩ * x ⟨c, hc⟩) ≤
        x ⟨a, ha⟩ ^ 2 + x ⟨b, hb⟩ ^ 2 + x ⟨c, hc⟩ ^ 2 + 2 * (x ⟨a, ha⟩ * x ⟨b, hb⟩) := by
      have hnn : (0 : ℤ) ≤ ((x ⟨a, ha⟩ : ℤ) + (x ⟨b, hb⟩ : ℤ) - (x ⟨c, hc⟩ : ℤ)) ^ 2 := sq_nonneg _
      omega
    refine ⟨hle, ?_⟩
    simp only [PosEq.holds, ha, hb, hc, ↓reduceDIte]
    constructor
    · intro heq
      have h0 : ((x ⟨a, ha⟩ : ℤ) + (x ⟨b, hb⟩ : ℤ) - (x ⟨c, hc⟩ : ℤ)) ^ 2 = 0 := by omega
      have h1 : (x ⟨a, ha⟩ : ℤ) + (x ⟨b, hb⟩ : ℤ) - (x ⟨c, hc⟩ : ℤ) = 0 := sq_eq_zero_iff.mp h0
      omega
    · intro heq; rw [← heq]; ring
  | eqMul a b c =>
    rcases hv with ⟨ha, hb, hc, _, _, _⟩
    have hpos : ((PosEq.eqMul a b c).posMonos M |>.map fun m => evalMonomial m x).sum =
        x ⟨a, ha⟩ ^ 2 * x ⟨b, hb⟩ ^ 2 + x ⟨c, hc⟩ ^ 2 := by
      simp [PosEq.posMonos, evalMonomial_expVec2 ha hb, evalMonomial_expVec2 hc hc]
    have hneg : evalNegTerms (PosEq.eqMul a b c).negTerms x =
        2 * (x ⟨a, ha⟩ * x ⟨b, hb⟩ * x ⟨c, hc⟩) := by
      simp only [evalNegTerms, PosEq.negTerms, List.map_cons, List.map_nil, ha, hb, hc, ↓reduceDIte,
        List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
      ring
    dsimp only
    rw [hpos, hneg]
    have hsq : ((x ⟨a, ha⟩ ^ 2 * x ⟨b, hb⟩ ^ 2 + x ⟨c, hc⟩ ^ 2 : ℕ) : ℤ) -
        ((2 * (x ⟨a, ha⟩ * x ⟨b, hb⟩ * x ⟨c, hc⟩) : ℕ) : ℤ) =
        ((x ⟨a, ha⟩ : ℤ) * (x ⟨b, hb⟩ : ℤ) - (x ⟨c, hc⟩ : ℤ)) ^ 2 := by
      push_cast; ring
    have hle : 2 * (x ⟨a, ha⟩ * x ⟨b, hb⟩ * x ⟨c, hc⟩) ≤
        x ⟨a, ha⟩ ^ 2 * x ⟨b, hb⟩ ^ 2 + x ⟨c, hc⟩ ^ 2 := by
      have hnn : (0 : ℤ) ≤ ((x ⟨a, ha⟩ : ℤ) * (x ⟨b, hb⟩ : ℤ) - (x ⟨c, hc⟩ : ℤ)) ^ 2 := sq_nonneg _
      omega
    refine ⟨hle, ?_⟩
    simp only [PosEq.holds, ha, hb, hc, ↓reduceDIte]
    constructor
    · intro heq
      have h0 : ((x ⟨a, ha⟩ : ℤ) * (x ⟨b, hb⟩ : ℤ) - (x ⟨c, hc⟩ : ℤ)) ^ 2 = 0 := by omega
      have h1 : (x ⟨a, ha⟩ : ℤ) * (x ⟨b, hb⟩ : ℤ) - (x ⟨c, hc⟩ : ℤ) = 0 := sq_eq_zero_iff.mp h0
      exact_mod_cast (sub_eq_zero.mp h1)
    · intro heq; rw [← heq]; ring

/-! ## 3. Lowering `NatEq` to `PosEq` and Compiling to `(CapSharpComp, PosIntPoly)` -/

/-- Lower a single `NatEq` (with wires shifted by `+1` so wire `0` is constant `1`) into
squarefree `PosEq`s using fresh auxiliary wires starting at `nextVar`. -/
private def lowerNatEq (nextVar : ℕ) : NatEq → ℕ × List PosEq
  | .const a c => (nextVar, [.eqConst (a + 1) (c + 1)])
  | .copy a b => (nextVar + 1, [.eqCopy (a + 1) nextVar, .eqCopy (b + 1) nextVar])
  | .add a b c => (nextVar + 1, [.eqAdd (a + 1) (b + 1) nextVar, .eqAdd (c + 1) 0 nextVar])
  | .mul a b c =>
      let b₁ := nextVar
      let p := nextVar + 1
      let two := nextVar + 2
      let s₁ := nextVar + 3
      let s₂ := nextVar + 4
      (nextVar + 5,
        [.eqCopy (b + 1) b₁, .eqMul (a + 1) b₁ p, .eqAdd 0 0 two,
         .eqAdd p two s₁, .eqAdd (a + 1) b₁ s₂, .eqAdd s₂ (c + 1) s₁])

private theorem lowerNatEq_mono (nextVar : ℕ) (eq : NatEq) :
    nextVar ≤ (lowerNatEq nextVar eq).1 := by
  cases eq <;> simp [lowerNatEq]

private theorem lowerNatEq_valid {nextVar M : ℕ} {eq : NatEq}
    (heq : eq.bound + 1 ≤ nextVar) (hM : (lowerNatEq nextVar eq).1 ≤ M) :
    ∀ pe ∈ (lowerNatEq nextVar eq).2, pe.Valid M := by
  cases eq with
  | const a c =>
    simp only [NatEq.bound_const, lowerNatEq, List.mem_singleton] at heq hM ⊢
    rintro pe rfl; exact ⟨by omega, by omega⟩
  | copy a b =>
    simp only [NatEq.bound_copy, lowerNatEq, List.mem_cons, List.not_mem_nil, or_false] at heq hM ⊢
    rintro pe (rfl | rfl) <;> exact ⟨by omega, by omega, by omega⟩
  | add a b c =>
    simp only [NatEq.bound_add, lowerNatEq, List.mem_cons, List.not_mem_nil, or_false] at heq hM ⊢
    rintro pe (rfl | rfl) <;> exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  | mul a b c =>
    simp only [NatEq.bound_mul, lowerNatEq, List.mem_cons, List.not_mem_nil, or_false] at heq hM ⊢
    rintro pe (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem lowerNatEq_sound {nextVar : ℕ} {eq : NatEq} {x : ℕ → ℕ}
    (hx0 : x 0 = 1) (hxpos : ∀ i, 1 ≤ x i)
    (hpe : ∀ pe ∈ (lowerNatEq nextVar eq).2, pe.holds x) :
    eq.holds (fun i => x (i + 1) - 1) := by
  cases eq with
  | const a c =>
    have h1 : x (a + 1) = c + 1 := hpe (.eqConst (a + 1) (c + 1)) (by simp [lowerNatEq])
    simp [NatEq.holds_const, h1]
  | copy a b =>
    have h1 : x (a + 1) = x nextVar := hpe (.eqCopy (a + 1) nextVar) (by simp [lowerNatEq])
    have h2 : x (b + 1) = x nextVar := hpe (.eqCopy (b + 1) nextVar) (by simp [lowerNatEq])
    simp [NatEq.holds_copy, h1, h2]
  | add a b c =>
    have h1 : x (a + 1) + x (b + 1) = x nextVar :=
      hpe (.eqAdd (a + 1) (b + 1) nextVar) (by simp [lowerNatEq])
    have h2 : x (c + 1) + x 0 = x nextVar :=
      hpe (.eqAdd (c + 1) 0 nextVar) (by simp [lowerNatEq])
    have ha := hxpos (a + 1); have hb := hxpos (b + 1); have hc := hxpos (c + 1)
    simp only [NatEq.holds_add]
    omega
  | mul a b c =>
    have h1 : x (b + 1) = x nextVar := hpe (.eqCopy (b + 1) nextVar) (by simp [lowerNatEq])
    have h2 : x (a + 1) * x nextVar = x (nextVar + 1) :=
      hpe (.eqMul (a + 1) nextVar (nextVar + 1)) (by simp [lowerNatEq])
    have htwo : x 0 + x 0 = x (nextVar + 2) :=
      hpe (.eqAdd 0 0 (nextVar + 2)) (by simp [lowerNatEq])
    have h3 : x (nextVar + 1) + x (nextVar + 2) = x (nextVar + 3) :=
      hpe (.eqAdd (nextVar + 1) (nextVar + 2) (nextVar + 3)) (by simp [lowerNatEq])
    have h4 : x (a + 1) + x nextVar = x (nextVar + 4) :=
      hpe (.eqAdd (a + 1) nextVar (nextVar + 4)) (by simp [lowerNatEq])
    have h5 : x (nextVar + 4) + x (c + 1) = x (nextVar + 3) :=
      hpe (.eqAdd (nextVar + 4) (c + 1) (nextVar + 3)) (by simp [lowerNatEq])
    have ha := hxpos (a + 1); have hb := hxpos (b + 1); have hc := hxpos (c + 1)
    simp only [NatEq.holds_mul]
    zify [ha, hb, hc]
    zify at h1 h2 htwo h3 h4 h5 hx0
    nlinarith

private theorem lowerNatEq_complete {nextVar : ℕ} {eq : NatEq} (heq : eq.bound + 1 ≤ nextVar)
    {x : ℕ → ℕ} (hx0 : x 0 = 1) (hxpos : ∀ i, 1 ≤ x i)
    (hholds : eq.holds (fun i => x (i + 1) - 1)) :
    ∃ x' : ℕ → ℕ, (∀ i < nextVar, x' i = x i) ∧ (∀ i, 1 ≤ x' i) ∧
      ∀ pe ∈ (lowerNatEq nextVar eq).2, pe.holds x' := by
  cases eq with
  | const a c =>
    simp only [NatEq.holds_const] at hholds
    have ha := hxpos (a + 1)
    refine ⟨x, fun _ _ => rfl, hxpos, ?_⟩
    simp only [lowerNatEq, List.mem_singleton, forall_eq, PosEq.holds]
    omega
  | copy a b =>
    simp only [NatEq.bound_copy] at heq
    simp only [NatEq.holds_copy] at hholds
    have ha := hxpos (a + 1); have hb := hxpos (b + 1)
    let x' : ℕ → ℕ := fun i => if i = nextVar then x (a + 1) else x i
    refine ⟨x', fun i hi => by simp [x', show i ≠ nextVar by omega],
      fun i => by dsimp only [x']; split_ifs <;> exact hxpos _, ?_⟩
    intro pe hpe
    simp only [lowerNatEq, List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl
    · simp only [PosEq.holds, x', show a + 1 ≠ nextVar by omega, ↓reduceIte]
    · simp only [PosEq.holds, x', show b + 1 ≠ nextVar by omega, ↓reduceIte]; omega
  | add a b c =>
    simp only [NatEq.bound_add] at heq
    simp only [NatEq.holds_add] at hholds
    have ha := hxpos (a + 1); have hb := hxpos (b + 1); have hc := hxpos (c + 1)
    let x' : ℕ → ℕ := fun i => if i = nextVar then x (a + 1) + x (b + 1) else x i
    refine ⟨x', fun i hi => by simp [x', show i ≠ nextVar by omega],
      fun i => by
        dsimp only [x']
        by_cases hi : i = nextVar
        · simp only [hi, ↓reduceIte]; omega
        · simp only [hi, ↓reduceIte]; exact hxpos i, ?_⟩
    intro pe hpe
    simp only [lowerNatEq, List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl
    · simp only [PosEq.holds, x', show a + 1 ≠ nextVar by omega, show b + 1 ≠ nextVar by omega,
        ↓reduceIte]
    · simp only [PosEq.holds, x', show c + 1 ≠ nextVar by omega, show (0 : ℕ) ≠ nextVar by omega,
        ↓reduceIte, hx0]; omega
  | mul a b c =>
    simp only [NatEq.bound_mul] at heq
    simp only [NatEq.holds_mul] at hholds
    have ha := hxpos (a + 1); have hb := hxpos (b + 1); have hc := hxpos (c + 1)
    let x' : ℕ → ℕ := fun i =>
      if i < nextVar then x i
      else match i - nextVar with
      | 0 => x (b + 1)
      | 1 => x (a + 1) * x (b + 1)
      | 2 => 2
      | 3 => x (a + 1) * x (b + 1) + 2
      | 4 => x (a + 1) + x (b + 1)
      | _ => 1
    have hkeep : ∀ i < nextVar, x' i = x i := fun i hi => by simp [x', hi]
    have hge : ∀ r : ℕ, x' (nextVar + r) = match r with
        | 0 => x (b + 1)
        | 1 => x (a + 1) * x (b + 1)
        | 2 => 2
        | 3 => x (a + 1) * x (b + 1) + 2
        | 4 => x (a + 1) + x (b + 1)
        | _ => 1 := fun r => by
      have hnot : ¬ (nextVar + r < nextVar) := by omega
      simp [x', hnot]
    have hpos' : ∀ i, 1 ≤ x' i := fun i => by
      by_cases hi : i < nextVar
      · rw [hkeep i hi]; exact hxpos i
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
        rw [hge r]
        rcases r with _ | _ | _ | _ | _ | r
        · exact hb
        · exact Nat.mul_pos ha hb
        · change 1 ≤ 2; omega
        · change 1 ≤ x (a + 1) * x (b + 1) + 2; omega
        · change 1 ≤ x (a + 1) + x (b + 1); omega
        · exact le_rfl
    have hge0 : x' nextVar = x (b + 1) := hge 0
    have hmul_eq : x (a + 1) + x (b + 1) + x (c + 1) = x (a + 1) * x (b + 1) + 2 := by
      zify [ha, hb, hc] at hholds ⊢
      nlinarith
    refine ⟨x', hkeep, hpos', ?_⟩
    intro pe hpe
    simp only [lowerNatEq, List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [PosEq.holds, hkeep (b + 1) (by omega), hge0]
    · simp only [PosEq.holds, hkeep (a + 1) (by omega), hge0, hge 1]
    · simp only [PosEq.holds, hkeep 0 (by omega), hx0, hge 2]
    · simp only [PosEq.holds, hge 1, hge 2, hge 3]
    · simp only [PosEq.holds, hkeep (a + 1) (by omega), hge0, hge 4]
    · simp only [PosEq.holds, hkeep (c + 1) (by omega), hge 4, hge 3]
      exact hmul_eq

/-- Lower an entire `List NatEq` starting from `nextVar`, accumulating `(finalVar, posEqs)`. -/
private def lowerNatEqsAux (nextVar : ℕ) : List NatEq → ℕ × List PosEq
  | [] => (nextVar, [])
  | eq :: eqs =>
      let r1 := lowerNatEq nextVar eq
      let r2 := lowerNatEqsAux r1.1 eqs
      (r2.1, r1.2 ++ r2.2)

private theorem lowerNatEqsAux_mono (nextVar : ℕ) (eqs : List NatEq) :
    nextVar ≤ (lowerNatEqsAux nextVar eqs).1 := by
  induction eqs generalizing nextVar with
  | nil => simp [lowerNatEqsAux]
  | cons eq eqs ih =>
    simp only [lowerNatEqsAux]
    exact (lowerNatEq_mono nextVar eq).trans (ih _)

private theorem lowerNatEqsAux_valid {nextVar M : ℕ} {eqs : List NatEq}
    (hbd : ∀ eq ∈ eqs, eq.bound + 1 ≤ nextVar) (hM : (lowerNatEqsAux nextVar eqs).1 ≤ M) :
    ∀ pe ∈ (lowerNatEqsAux nextVar eqs).2, pe.Valid M := by
  induction eqs generalizing nextVar with
  | nil => simp [lowerNatEqsAux]
  | cons eq eqs ih =>
    simp only [lowerNatEqsAux, List.mem_append] at hM ⊢
    have h1 := lowerNatEq_mono nextVar eq
    have h2 := lowerNatEqsAux_mono (lowerNatEq nextVar eq).1 eqs
    rintro pe (hpe | hpe)
    · exact lowerNatEq_valid (hbd eq (by simp)) (h2.trans hM) pe hpe
    · exact ih (fun e he => (hbd e (by simp [he])).trans h1) hM pe hpe

private theorem lowerNatEqsAux_sound {nextVar : ℕ} {eqs : List NatEq} {x : ℕ → ℕ}
    (hx0 : x 0 = 1) (hxpos : ∀ i, 1 ≤ x i)
    (hpe : ∀ pe ∈ (lowerNatEqsAux nextVar eqs).2, pe.holds x) :
    ∀ eq ∈ eqs, eq.holds (fun i => x (i + 1) - 1) := by
  induction eqs generalizing nextVar with
  | nil => simp
  | cons eq eqs ih =>
    simp only [lowerNatEqsAux, List.mem_append] at hpe
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact lowerNatEq_sound hx0 hxpos fun pe h => hpe pe (Or.inl h)
    · exact ih (fun pe h => hpe pe (Or.inr h)) e he'

private theorem lowerNatEqsAux_complete {nextVar : ℕ} {eqs : List NatEq}
    (hbd : ∀ eq ∈ eqs, eq.bound + 1 ≤ nextVar)
    {x : ℕ → ℕ} (hx0 : x 0 = 1) (hxpos : ∀ i, 1 ≤ x i)
    (hholds : ∀ eq ∈ eqs, eq.holds (fun i => x (i + 1) - 1)) :
    ∃ x' : ℕ → ℕ, (∀ i < nextVar, x' i = x i) ∧ (∀ i, 1 ≤ x' i) ∧
      ∀ pe ∈ (lowerNatEqsAux nextVar eqs).2, pe.holds x' := by
  induction eqs generalizing nextVar x with
  | nil => exact ⟨x, fun _ _ => rfl, hxpos, by simp [lowerNatEqsAux]⟩
  | cons eq eqs ih =>
    have heq_bd : eq.bound + 1 ≤ nextVar := hbd eq (by simp)
    obtain ⟨x₁, hx₁_keep, hx₁_pos, hx₁_pe⟩ :=
      lowerNatEq_complete heq_bd hx0 hxpos (hholds eq (by simp))
    have hmono : nextVar ≤ (lowerNatEq nextVar eq).1 := lowerNatEq_mono nextVar eq
    have hx₁0 : x₁ 0 = 1 := by
      have h0 : 0 < nextVar := by omega
      rw [hx₁_keep 0 h0, hx0]
    have hholds₁ : ∀ e ∈ eqs, e.holds (fun i => x₁ (i + 1) - 1) := fun e he => by
      have he_bd : e.bound + 1 ≤ nextVar := hbd e (by simp [he])
      exact (NatEq.holds_congr fun i hi => by
        rw [hx₁_keep (i + 1) (by omega)]).mpr (hholds e (by simp [he]))
    obtain ⟨x₂, hx₂_keep, hx₂_pos, hx₂_pe⟩ :=
      ih (fun e he => (hbd e (by simp [he])).trans hmono) hx₁0 hx₁_pos hholds₁
    refine ⟨x₂, fun i hi => (hx₂_keep i (lt_of_lt_of_le hi hmono)).trans (hx₁_keep i hi),
      hx₂_pos, ?_⟩
    simp only [lowerNatEqsAux, List.mem_append]
    rintro pe (hpe | hpe)
    · have hv := lowerNatEq_valid heq_bd le_rfl pe hpe
      have hsame : pe.holds x₂ ↔ pe.holds x₁ := by
        cases pe with
        | eqConst a c =>
          rcases hv with ⟨ha, _⟩; simp [PosEq.holds, hx₂_keep a ha]
        | eqCopy a b =>
          rcases hv with ⟨ha, hb, _⟩; simp [PosEq.holds, hx₂_keep a ha, hx₂_keep b hb]
        | eqAdd a b c =>
          rcases hv with ⟨ha, hb, hc, _, _⟩
          simp [PosEq.holds, hx₂_keep a ha, hx₂_keep b hb, hx₂_keep c hc]
        | eqMul a b c =>
          rcases hv with ⟨ha, hb, hc, _, _, _⟩
          simp [PosEq.holds, hx₂_keep a ha, hx₂_keep b hb, hx₂_keep c hc]
      exact hsame.mpr (hx₁_pe pe hpe)
    · exact hx₂_pe pe hpe

/-- Maximum wire bound across a list of `NatEq`. -/
def natEqsMaxBound (eqs : List NatEq) : ℕ :=
  eqs.foldl (fun acc eq => max acc eq.bound) 1

private theorem natEqsMaxBound_pos (eqs : List NatEq) : 1 ≤ natEqsMaxBound eqs := by
  have h : ∀ (l : List NatEq) (init : ℕ), init ≤ l.foldl (fun acc eq => max acc eq.bound) init := by
    intro l; induction l with
    | nil => intro init; exact le_rfl
    | cons eq l ih => intro init; exact (le_max_left _ _).trans (ih _)
  exact h eqs 1

private theorem natEqsMaxBound_ge {eqs : List NatEq} {eq : NatEq} (heq : eq ∈ eqs) :
    eq.bound ≤ natEqsMaxBound eqs := by
  have h : ∀ (l : List NatEq) (init : ℕ), ∀ e ∈ l,
      e.bound ≤ l.foldl (fun acc eq => max acc eq.bound) init := by
    intro l; induction l with
    | nil => intro _ _ h; simp at h
    | cons a l ih =>
      intro init e he
      rcases List.mem_cons.mp he with rfl | he'
      · have hmono : ∀ (l' : List NatEq) (x : ℕ),
            x ≤ l'.foldl (fun acc eq => max acc eq.bound) x := by
          intro l'; induction l' with
          | nil => intro x; exact le_rfl
          | cons _ _ ih' => intro x; exact (le_max_left _ _).trans (ih' _)
        exact (le_max_right _ _).trans (hmono l _)
      · exact ih _ e he'
  exact h eqs 1 eq heq

/-- Compile a `List NatEq` directly to raw `(M, terms, monomials)` for `CapSharpComp` and
`PosIntPoly`. -/
private def compileRaw (eqs : List NatEq) : ℕ × List (List ℕ) × List (ℕ × List ℕ) :=
  let startVar := natEqsMaxBound eqs + 1
  let lowered := lowerNatEqsAux startVar eqs
  let M := lowered.1
  let pes := PosEq.eqConst 0 1 :: lowered.2
  (M, pes.flatMap PosEq.negTerms, pes.flatMap (PosEq.posMonos M))

private theorem compileRaw_valid (eqs : List NatEq) :
    let r := compileRaw eqs
    IsValidCapSharpRaw (r.1, r.2.1) ∧ IsValidPosIntPolyRaw (r.1, r.2.2) := by
  dsimp only [compileRaw]
  set startVar := natEqsMaxBound eqs + 1
  set lowered := lowerNatEqsAux startVar eqs
  set M := lowered.1
  set pes := PosEq.eqConst 0 1 :: lowered.2
  have hstart : 2 ≤ startVar := by have := natEqsMaxBound_pos eqs; omega
  have hM_ge : startVar ≤ M := lowerNatEqsAux_mono startVar eqs
  have hpes_valid : ∀ pe ∈ pes, pe.Valid M := by
    intro pe hpe
    rcases List.mem_cons.mp hpe with rfl | hpe'
    · exact ⟨by omega, le_rfl⟩
    · exact lowerNatEqsAux_valid
        (fun eq heq => Nat.add_le_add_right (natEqsMaxBound_ge heq) 1) le_rfl pe hpe'
  constructor
  · refine ⟨by omega, ?_, ?_⟩
    · simp only [pes, List.flatMap_cons, PosEq.negTerms, List.length_append, List.length_replicate]
      omega
    · intro t ht
      rw [List.mem_flatMap] at ht
      obtain ⟨pe, hpe, ht'⟩ := ht
      exact PosEq.negTerms_valid (hpes_valid pe hpe) t ht'
  · refine ⟨?_, ?_⟩
    · simp [pes, PosEq.posMonos]
    · intro m hm
      rw [List.mem_flatMap] at hm
      obtain ⟨pe, hpe, hm'⟩ := hm
      exact PosEq.posMonos_valid (hpes_valid pe hpe) m hm'

/-- Compile a `List NatEq` into a `(CapSharpComp, PosIntPoly)` pair over `ℕ_+`. -/
def compileNatEqs (eqs : List NatEq) : CapSharpComp × PosIntPoly :=
  let r := compileRaw eqs
  let hv := compileRaw_valid eqs
  ({ numVars := r.1
     two_le_numVars := hv.1.1
     terms := r.2.1
     two_le_terms := hv.1.2.1
     terms_nonempty := fun t ht => (hv.1.2.2 t ht).1
     terms_nodup := fun t ht => (hv.1.2.2 t ht).2.1
     terms_lt := fun t ht => (hv.1.2.2 t ht).2.2 },
   { numVars := r.1
     monomials := r.2.2
     monomials_nonempty := hv.2.1
     coeff_pos := fun m hm => (hv.2.2 m hm).1
     exps_len := fun m hm => (hv.2.2 m hm).2 })

theorem compileNatEqs_numVars (eqs : List NatEq) :
    (compileNatEqs eqs).2.numVars = (compileNatEqs eqs).1.numVars := by
  rfl

/-- Main semantic correctness theorem of the squarefree `ℕ_+` compiler:
`capSharpMaxSC C x ≤ P(x)` holds for all `x ∈ ℕ_+^M` iff `eqs` has NO solution over `ℕ`. -/
theorem compileNatEqs_spec (eqs : List NatEq) :
    let C := (compileNatEqs eqs).1
    let P := (compileNatEqs eqs).2
    (∀ x : Fin C.numVars → ℕ, (∀ k, 1 ≤ x k) →
      capSharpMaxSC C x ≤ P.evalCast (compileNatEqs_numVars eqs) x) ↔
    ¬ ∃ y : ℕ → ℕ, ∀ eq ∈ eqs, eq.holds y := by
  set startVar := natEqsMaxBound eqs + 1
  set lowered := lowerNatEqsAux startVar eqs
  set M := lowered.1
  set pes := PosEq.eqConst 0 1 :: lowered.2
  have hstart : 2 ≤ startVar := by have := natEqsMaxBound_pos eqs; omega
  have hM_ge : startVar ≤ M := lowerNatEqsAux_mono startVar eqs
  have hpes_valid : ∀ pe ∈ pes, pe.Valid M := by
    intro pe hpe
    rcases List.mem_cons.mp hpe with rfl | hpe'
    · exact ⟨by omega, le_rfl⟩
    · exact lowerNatEqsAux_valid
        (fun eq heq => Nat.add_le_add_right (natEqsMaxBound_ge heq) 1) le_rfl pe hpe'
  have hsum_rel : ∀ (l : List PosEq), (∀ pe ∈ l, pe.Valid M) → ∀ x : Fin M → ℕ,
      let negS := evalNegTerms (l.flatMap PosEq.negTerms) x
      let posS := ((l.flatMap (PosEq.posMonos M)).map fun m => evalMonomial m x).sum
      negS ≤ posS ∧
        (negS = posS ↔ ∀ pe ∈ l, pe.holds (fun i => if hi : i < M then x ⟨i, hi⟩ else 0)) := by
    intro l
    induction l with
    | nil => intro _ x; simp [evalNegTerms]
    | cons pe l ih =>
      intro hv x
      have h1 := PosEq.residual_spec (hv pe (by simp)) x
      have h2 := ih (fun e he => hv e (by simp [he])) x
      have hneg_eq : evalNegTerms ((pe :: l).flatMap PosEq.negTerms) x =
          evalNegTerms pe.negTerms x + evalNegTerms (l.flatMap PosEq.negTerms) x := by
        simp [evalNegTerms, List.flatMap_cons, List.map_append, List.sum_append]
      have hpos_eq : (((pe :: l).flatMap (PosEq.posMonos M)).map fun m => evalMonomial m x).sum =
          ((pe.posMonos M).map fun m => evalMonomial m x).sum +
          ((l.flatMap (PosEq.posMonos M)).map fun m => evalMonomial m x).sum := by
        simp [List.flatMap_cons, List.map_append, List.sum_append]
      dsimp only
      rw [hneg_eq, hpos_eq]
      refine ⟨Nat.add_le_add h1.1 h2.1, ?_⟩
      constructor
      · intro heq e he
        have heq1 : evalNegTerms pe.negTerms x =
            ((pe.posMonos M).map fun m => evalMonomial m x).sum := by omega
        have heq2 : evalNegTerms (l.flatMap PosEq.negTerms) x =
            ((l.flatMap (PosEq.posMonos M)).map fun m => evalMonomial m x).sum := by omega
        rcases List.mem_cons.mp he with rfl | he'
        · exact h1.2.mp heq1
        · exact h2.2.mp heq2 e he'
      · intro hall
        rw [h1.2.mpr (hall pe (by simp)), h2.2.mpr (fun e he => hall e (by simp [he]))]
  have hineq_iff : ∀ x : Fin M → ℕ,
      (1 + evalNegTerms (pes.flatMap PosEq.negTerms) x ≤
        ((pes.flatMap (PosEq.posMonos M)).map fun m => evalMonomial m x).sum) ↔
      ¬ ∀ pe ∈ pes, pe.holds (fun i => if hi : i < M then x ⟨i, hi⟩ else 0) := fun x => by
    obtain ⟨hle, heq_iff⟩ := hsum_rel pes hpes_valid x
    constructor
    · intro h hall
      have heq := heq_iff.mpr hall
      omega
    · intro hnot
      have hne : evalNegTerms (pes.flatMap PosEq.negTerms) x ≠
          ((pes.flatMap (PosEq.posMonos M)).map fun m => evalMonomial m x).sum := fun h =>
        hnot (heq_iff.mp h)
      omega
  have hcap_eq : ∀ x : Fin M → ℕ,
      capSharpMaxSC (compileNatEqs eqs).1 x = 1 + evalNegTerms (pes.flatMap PosEq.negTerms) x :=
    fun _ => rfl
  have hpoly_eq : ∀ x : Fin M → ℕ,
      (compileNatEqs eqs).2.evalCast (compileNatEqs_numVars eqs) x =
      ((pes.flatMap (PosEq.posMonos M)).map fun m => evalMonomial m x).sum :=
    fun x =>
      (PosIntPoly.evalCast_eq (compileNatEqs eqs).2 (compileNatEqs_numVars eqs) x).trans
        (PosIntPoly.eval_eq (compileNatEqs eqs).2 _)
  change (∀ x : Fin M → ℕ, (∀ k, 1 ≤ x k) →
      capSharpMaxSC (compileNatEqs eqs).1 x ≤
        (compileNatEqs eqs).2.evalCast (compileNatEqs_numVars eqs) x) ↔
    ¬ ∃ y : ℕ → ℕ, ∀ eq ∈ eqs, eq.holds y
  constructor
  · intro hforall ⟨y, hy⟩
    let x₀ : ℕ → ℕ := fun i => if i = 0 then 1 else y (i - 1) + 1
    have hx₀0 : x₀ 0 = 1 := rfl
    have hx₀pos : ∀ i, 1 ≤ x₀ i := fun i => by dsimp only [x₀]; split_ifs <;> omega
    have hholds : ∀ eq ∈ eqs, eq.holds (fun i => x₀ (i + 1) - 1) := fun eq heq => by
      simpa [x₀] using hy eq heq
    obtain ⟨x', hx'_keep, hx'_pos, hx'_pe⟩ :=
      lowerNatEqsAux_complete (fun eq heq => Nat.add_le_add_right (natEqsMaxBound_ge heq) 1)
        hx₀0 hx₀pos hholds
    let xFin : Fin M → ℕ := fun i => x' i.1
    have hbad := hforall xFin (fun k => hx'_pos k.1)
    rw [hcap_eq, hpoly_eq, hineq_iff] at hbad
    refine hbad fun pe hpe => ?_
    have hv := hpes_valid pe hpe
    have hagree : ∀ i < M, (if hi : i < M then xFin ⟨i, hi⟩ else 0) = x' i := fun i hi => by
      simp [hi, xFin]
    have hpe_iff : pe.holds (fun i => if hi : i < M then xFin ⟨i, hi⟩ else 0) ↔ pe.holds x' := by
      cases pe with
      | eqConst a c => rcases hv with ⟨ha, _⟩; simp [PosEq.holds, hagree a ha]
      | eqCopy a b => rcases hv with ⟨ha, hb, _⟩; simp [PosEq.holds, hagree a ha, hagree b hb]
      | eqAdd a b c =>
        rcases hv with ⟨ha, hb, hc, _, _⟩
        simp [PosEq.holds, hagree a ha, hagree b hb, hagree c hc]
      | eqMul a b c =>
        rcases hv with ⟨ha, hb, hc, _, _, _⟩
        simp [PosEq.holds, hagree a ha, hagree b hb, hagree c hc]
    rw [hpe_iff]
    rcases List.mem_cons.mp hpe with rfl | hpe'
    · simp only [PosEq.holds]
      rw [hx'_keep 0 (by omega), hx₀0]
    · exact hx'_pe pe hpe'
  · intro hnosol x hxpos
    rw [hcap_eq, hpoly_eq, hineq_iff]
    intro hpes_holds
    let xf : ℕ → ℕ := fun i => if hi : i < M then x ⟨i, hi⟩ else 1
    have hxf_pos : ∀ i, 1 ≤ xf i := fun i => by
      dsimp only [xf]
      by_cases hi : i < M
      · simp only [hi, ↓reduceDIte]; exact hxpos ⟨i, hi⟩
      · simp only [hi, ↓reduceDIte]; exact le_rfl
    have hxf_holds : ∀ pe ∈ pes, pe.holds xf := fun pe hpe => by
      have hv := hpes_valid pe hpe
      have h0 := hpes_holds pe hpe
      cases pe with
      | eqConst a c => rcases hv with ⟨ha, _⟩; simpa [PosEq.holds, xf, ha] using h0
      | eqCopy a b => rcases hv with ⟨ha, hb, _⟩; simpa [PosEq.holds, xf, ha, hb] using h0
      | eqAdd a b c =>
        rcases hv with ⟨ha, hb, hc, _, _⟩; simpa [PosEq.holds, xf, ha, hb, hc] using h0
      | eqMul a b c =>
        rcases hv with ⟨ha, hb, hc, _, _, _⟩; simpa [PosEq.holds, xf, ha, hb, hc] using h0
    have hx0 : xf 0 = 1 := hxf_holds (.eqConst 0 1) (by simp [pes])
    have hy : ∀ eq ∈ eqs, eq.holds (fun i => xf (i + 1) - 1) :=
      lowerNatEqsAux_sound (nextVar := startVar) hx0 hxf_pos fun pe hpe =>
        hxf_holds pe (List.mem_cons_of_mem _ hpe)
    exact hnosol ⟨fun i => xf (i + 1) - 1, hy⟩

/-! ## 4. Primitive Recursiveness of `compileNatEqs` -/

private def posEqEquiv : PosEq ≃ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) where
  toFun
    | .eqConst a c => Sum.inl (a, c)
    | .eqCopy a b => Sum.inr (Sum.inl (a, b))
    | .eqAdd a b c => Sum.inr (Sum.inr (Sum.inl (a, b, c)))
    | .eqMul a b c => Sum.inr (Sum.inr (Sum.inr (a, b, c)))
  invFun
    | Sum.inl (a, c) => .eqConst a c
    | Sum.inr (Sum.inl (a, b)) => .eqCopy a b
    | Sum.inr (Sum.inr (Sum.inl (a, b, c))) => .eqAdd a b c
    | Sum.inr (Sum.inr (Sum.inr (a, b, c))) => .eqMul a b c
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with ⟨a, c⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rfl

private instance instPrimcodablePosEq : Primcodable PosEq :=
  Primcodable.ofEquiv _ posEqEquiv

private theorem primrec_list_replicate {α β : Type} [Primcodable α] [Primcodable β]
    {fn : α → ℕ} {fx : α → β} (hfn : Primrec fn) (hfx : Primrec fx) :
    Primrec fun a => List.replicate (fn a) (fx a) := by
  have hg : Primrec₂ fun (a : α) (_ : ℕ) => fx a := hfx.comp Primrec.fst
  exact (Primrec.list_map (Primrec.list_range.comp hfn) hg).of_eq fun a => by
    simp [List.map_const']

private theorem primrec_expVec2 :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ => expVec2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold expVec2
  refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
  have ha : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
      if q.2 = q.1.2.1 then q.1.2.2.1 else 0 :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const 0)
  have hb : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
      if q.2 = q.1.2.2.2.1 then q.1.2.2.2.2 else 0 :=
    Primrec.ite
      (Primrec.eq.comp Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.const 0)
  exact Primrec.nat_add.comp ha hb

private theorem primrec_sum_elim {α β γ σ : Type} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Primcodable σ]
    {f : α → β ⊕ γ} {g : α → β → σ} {h : α → γ → σ}
    (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2)
    (hh : Primrec fun p : α × γ => h p.1 p.2) :
    Primrec fun a => Sum.elim (g a) (h a) (f a) :=
  (Primrec.sumCasesOn hf hg hh).of_eq fun a => by cases f a <;> rfl

private theorem primrec_posEq_negTerms : Primrec PosEq.negTerms := by
  let A := (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  let B := (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  let C := (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  have h1 : Primrec fun q : A × (ℕ × ℕ) => List.replicate (2 * q.2.2) [q.2.1] :=
    primrec_list_replicate (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
  have h2 : Primrec fun q : (A × B) × (ℕ × ℕ) => [[q.2.1, q.2.2], [q.2.1, q.2.2]] := by
    have hpair : Primrec fun q : (A × B) × (ℕ × ℕ) => [q.2.1, q.2.2] :=
      Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
    exact Primrec.list_cons.comp hpair (Primrec.list_cons.comp hpair (Primrec.const []))
  have h3 : Primrec fun q : ((A × B) × C) × (ℕ × ℕ × ℕ) =>
      [[q.2.1, q.2.2.2], [q.2.1, q.2.2.2], [q.2.2.1, q.2.2.2], [q.2.2.1, q.2.2.2]] := by
    have hac : Primrec fun q : ((A × B) × C) × (ℕ × ℕ × ℕ) => [q.2.1, q.2.2.2] :=
      Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const []))
    have hbc : Primrec fun q : ((A × B) × C) × (ℕ × ℕ × ℕ) => [q.2.2.1, q.2.2.2] :=
      Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const []))
    exact Primrec.list_cons.comp hac
      (Primrec.list_cons.comp hac (Primrec.list_cons.comp hbc
        (Primrec.list_cons.comp hbc (Primrec.const []))))
  have h4 : Primrec fun q : ((A × B) × C) × (ℕ × ℕ × ℕ) =>
      [[q.2.1, q.2.2.1, q.2.2.2], [q.2.1, q.2.2.1, q.2.2.2]] := by
    have habc : Primrec fun q : ((A × B) × C) × (ℕ × ℕ × ℕ) => [q.2.1, q.2.2.1, q.2.2.2] :=
      Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const [])))
    exact Primrec.list_cons.comp habc (Primrec.list_cons.comp habc (Primrec.const []))
  have hsum : Primrec fun x : A =>
      Sum.elim
        (fun p : ℕ × ℕ => List.replicate (2 * p.2) [p.1])
        (Sum.elim
          (fun p : ℕ × ℕ => [[p.1, p.2], [p.1, p.2]])
          (Sum.elim
            (fun p : ℕ × ℕ × ℕ => [[p.1, p.2.2], [p.1, p.2.2], [p.2.1, p.2.2], [p.2.1, p.2.2]])
            (fun p : ℕ × ℕ × ℕ => [[p.1, p.2.1, p.2.2], [p.1, p.2.1, p.2.2]]))) x :=
    primrec_sum_elim Primrec.id h1
      (primrec_sum_elim Primrec.snd h2 (primrec_sum_elim Primrec.snd h3 h4))
  exact (hsum.comp (Primrec.of_equiv (e := posEqEquiv))).of_eq fun e => by cases e <;> rfl

private theorem primrec_posEq_posMonos : Primrec₂ PosEq.posMonos := by
  let A := ℕ × ((ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))
  let B := (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  let C := (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  have hev {α : Type} [Primcodable α] {fM fa fe1 fb fe2 : α → ℕ}
      (hM : Primrec fM) (ha : Primrec fa) (he1 : Primrec fe1)
      (hb : Primrec fb) (he2 : Primrec fe2) :
      Primrec fun x => expVec2 (fM x) (fa x) (fe1 x) (fb x) (fe2 x) :=
    primrec_expVec2.comp
      (Primrec.pair hM (Primrec.pair ha (Primrec.pair he1 (Primrec.pair hb he2))))
  have h1 : Primrec fun q : A × (ℕ × ℕ) =>
      [(1, expVec2 q.1.1 q.2.1 2 q.2.1 0), (q.2.2 * q.2.2, List.replicate q.1.1 0)] :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 1)
        (hev (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (Primrec.const 2)
          (Primrec.fst.comp Primrec.snd) (Primrec.const 0)))
      (Primrec.list_cons.comp
        (Primrec.pair
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
          (primrec_list_replicate (Primrec.fst.comp Primrec.fst) (Primrec.const 0)))
        (Primrec.const []))
  have h2 : Primrec fun q : (A × B) × (ℕ × ℕ) =>
      [(1, expVec2 q.1.1.1 q.2.1 2 q.2.1 0), (1, expVec2 q.1.1.1 q.2.2 2 q.2.2 0)] :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 1)
        (hev (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
          (Primrec.const 2) (Primrec.fst.comp Primrec.snd) (Primrec.const 0)))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 1)
          (hev (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)
            (Primrec.const 2) (Primrec.snd.comp Primrec.snd) (Primrec.const 0)))
        (Primrec.const []))
  have h3 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) =>
      [(1, expVec2 r.1.1.1.1 r.2.1 2 r.2.1 0), (1, expVec2 r.1.1.1.1 r.2.2.1 2 r.2.2.1 0),
       (1, expVec2 r.1.1.1.1 r.2.2.2 2 r.2.2.2 0), (2, expVec2 r.1.1.1.1 r.2.1 1 r.2.2.1 1)] := by
    have hM : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have ha : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.1 := Primrec.fst.comp Primrec.snd
    have hb : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hc : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 1) (hev hM ha (Primrec.const 2) ha (Primrec.const 0)))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 1) (hev hM hb (Primrec.const 2) hb (Primrec.const 0)))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const 1) (hev hM hc (Primrec.const 2) hc (Primrec.const 0)))
          (Primrec.list_cons.comp
            (Primrec.pair (Primrec.const 2) (hev hM ha (Primrec.const 1) hb (Primrec.const 1)))
            (Primrec.const []))))
  have h4 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) =>
      [(1, expVec2 r.1.1.1.1 r.2.1 2 r.2.2.1 2), (1, expVec2 r.1.1.1.1 r.2.2.2 2 r.2.2.2 0)] := by
    have hM : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have ha : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.1 := Primrec.fst.comp Primrec.snd
    have hb : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hc : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 1) (hev hM ha (Primrec.const 2) hb (Primrec.const 2)))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 1) (hev hM hc (Primrec.const 2) hc (Primrec.const 0)))
        (Primrec.const []))
  have hsum : Primrec fun q : A =>
      Sum.elim
        (fun p : ℕ × ℕ => [(1, expVec2 q.1 p.1 2 p.1 0), (p.2 * p.2, List.replicate q.1 0)])
        (Sum.elim
          (fun p : ℕ × ℕ => [(1, expVec2 q.1 p.1 2 p.1 0), (1, expVec2 q.1 p.2 2 p.2 0)])
          (Sum.elim
            (fun p : ℕ × ℕ × ℕ =>
              [(1, expVec2 q.1 p.1 2 p.1 0), (1, expVec2 q.1 p.2.1 2 p.2.1 0),
               (1, expVec2 q.1 p.2.2 2 p.2.2 0), (2, expVec2 q.1 p.1 1 p.2.1 1)])
            (fun p : ℕ × ℕ × ℕ =>
              [(1, expVec2 q.1 p.1 2 p.2.1 2), (1, expVec2 q.1 p.2.2 2 p.2.2 0)]))) q.2 :=
    primrec_sum_elim Primrec.snd h1
      (primrec_sum_elim Primrec.snd h2 (primrec_sum_elim Primrec.snd h3 h4))
  exact (hsum.comp (Primrec.pair Primrec.fst
    ((Primrec.of_equiv (e := posEqEquiv)).comp Primrec.snd))).of_eq fun ⟨M, e⟩ => by
      cases e <;> rfl

private theorem primrec₂_lowerNatEq : Primrec₂ lowerNatEq := by
  let A := ℕ × ((ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))
  let B := (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  let C := (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  have hc : Primrec₂ PosEq.eqConst :=
    (Primrec.of_equiv_symm (e := posEqEquiv)).comp
      (Primrec.sumInl.comp (Primrec.pair Primrec.fst Primrec.snd))
  have hcp : Primrec₂ PosEq.eqCopy :=
    (Primrec.of_equiv_symm (e := posEqEquiv)).comp
      (Primrec.sumInr.comp (Primrec.sumInl.comp (Primrec.pair Primrec.fst Primrec.snd)))
  have ha : Primrec fun p : ℕ × ℕ × ℕ => PosEq.eqAdd p.1 p.2.1 p.2.2 :=
    (Primrec.of_equiv_symm (e := posEqEquiv)).comp
      (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id)))
  have hm : Primrec fun p : ℕ × ℕ × ℕ => PosEq.eqMul p.1 p.2.1 p.2.2 :=
    (Primrec.of_equiv_symm (e := posEqEquiv)).comp
      (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.id)))
  have h1 : Primrec fun q : A × (ℕ × ℕ) =>
      (q.1.1, [PosEq.eqConst (q.2.1 + 1) (q.2.2 + 1)]) :=
    Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp
        (hc.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const []))
  have h2 : Primrec fun q : (A × B) × (ℕ × ℕ) =>
      (q.1.1.1 + 1, [PosEq.eqCopy (q.2.1 + 1) q.1.1.1, PosEq.eqCopy (q.2.2 + 1) q.1.1.1]) :=
    Primrec.pair (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_cons.comp
        (hcp.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.list_cons.comp
          (hcp.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.const [])))
  have h3 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) =>
      (r.1.1.1.1 + 1, [PosEq.eqAdd (r.2.1 + 1) (r.2.2.1 + 1) r.1.1.1.1,
        PosEq.eqAdd (r.2.2.2 + 1) 0 r.1.1.1.1]) := by
    have hn : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have ha1 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.1 + 1 :=
      Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
    have hb1 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.2.1 + 1 :=
      Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have hc1 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.2.2 + 1 :=
      Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.pair (Primrec.succ.comp hn)
      (Primrec.list_cons.comp (ha.comp (Primrec.pair ha1 (Primrec.pair hb1 hn)))
        (Primrec.list_cons.comp (ha.comp (Primrec.pair hc1 (Primrec.pair (Primrec.const 0) hn)))
          (Primrec.const [])))
  have h4 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) =>
      (r.1.1.1.1 + 5,
        [PosEq.eqCopy (r.2.2.1 + 1) r.1.1.1.1,
         PosEq.eqMul (r.2.1 + 1) r.1.1.1.1 (r.1.1.1.1 + 1),
         PosEq.eqAdd 0 0 (r.1.1.1.1 + 2),
         PosEq.eqAdd (r.1.1.1.1 + 1) (r.1.1.1.1 + 2) (r.1.1.1.1 + 3),
         PosEq.eqAdd (r.2.1 + 1) r.1.1.1.1 (r.1.1.1.1 + 4),
         PosEq.eqAdd (r.1.1.1.1 + 4) (r.2.2.2 + 1) (r.1.1.1.1 + 3)]) := by
    have hn : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hn1 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.1.1.1.1 + 1 := Primrec.succ.comp hn
    have hn2 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.1.1.1.1 + 2 :=
      Primrec.nat_add.comp hn (Primrec.const 2)
    have hn3 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.1.1.1.1 + 3 :=
      Primrec.nat_add.comp hn (Primrec.const 3)
    have hn4 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.1.1.1.1 + 4 :=
      Primrec.nat_add.comp hn (Primrec.const 4)
    have hn5 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.1.1.1.1 + 5 :=
      Primrec.nat_add.comp hn (Primrec.const 5)
    have ha1 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.1 + 1 :=
      Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
    have hb1 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.2.1 + 1 :=
      Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have hc1 : Primrec fun r : ((A × B) × C) × (ℕ × ℕ × ℕ) => r.2.2.2 + 1 :=
      Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.pair hn5
      (Primrec.list_cons.comp (hcp.comp hb1 hn)
        (Primrec.list_cons.comp (hm.comp (Primrec.pair ha1 (Primrec.pair hn hn1)))
          (Primrec.list_cons.comp
            (ha.comp (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0) hn2)))
            (Primrec.list_cons.comp (ha.comp (Primrec.pair hn1 (Primrec.pair hn2 hn3)))
              (Primrec.list_cons.comp (ha.comp (Primrec.pair ha1 (Primrec.pair hn hn4)))
                (Primrec.list_cons.comp (ha.comp (Primrec.pair hn4 (Primrec.pair hc1 hn3)))
                  (Primrec.const [])))))))
  have hsum : Primrec fun q : A =>
      Sum.elim
        (fun p : ℕ × ℕ => (q.1, [PosEq.eqConst (p.1 + 1) (p.2 + 1)]))
        (Sum.elim
          (fun p : ℕ × ℕ =>
            (q.1 + 1, [PosEq.eqCopy (p.1 + 1) q.1, PosEq.eqCopy (p.2 + 1) q.1]))
          (Sum.elim
            (fun p : ℕ × ℕ × ℕ =>
              (q.1 + 1, [PosEq.eqAdd (p.1 + 1) (p.2.1 + 1) q.1,
                PosEq.eqAdd (p.2.2 + 1) 0 q.1]))
            (fun p : ℕ × ℕ × ℕ =>
              (q.1 + 5,
                [PosEq.eqCopy (p.2.1 + 1) q.1, PosEq.eqMul (p.1 + 1) q.1 (q.1 + 1),
                 PosEq.eqAdd 0 0 (q.1 + 2), PosEq.eqAdd (q.1 + 1) (q.1 + 2) (q.1 + 3),
                 PosEq.eqAdd (p.1 + 1) q.1 (q.1 + 4),
                 PosEq.eqAdd (q.1 + 4) (p.2.2 + 1) (q.1 + 3)])))) q.2 :=
    primrec_sum_elim Primrec.snd h1
      (primrec_sum_elim Primrec.snd h2 (primrec_sum_elim Primrec.snd h3 h4))
  exact (hsum.comp (Primrec.pair Primrec.fst
    ((Primrec.of_equiv (e := natEqEquiv)).comp Primrec.snd))).of_eq fun ⟨n, eq⟩ => by
      cases eq <;> simp [lowerNatEq]

private theorem primrec_lowerNatEqsAux : Primrec₂ lowerNatEqsAux := by
  have hstep : Primrec₂ fun (_ : ℕ × List NatEq) (sb : (ℕ × List PosEq) × NatEq) =>
      ((lowerNatEq sb.1.1 sb.2).1, sb.1.2 ++ (lowerNatEq sb.1.1 sb.2).2) :=
    Primrec.pair
      (Primrec.fst.comp (primrec₂_lowerNatEq.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_append.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (primrec₂_lowerNatEq.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd))))
  have hfold : Primrec fun p : ℕ × List NatEq =>
      p.2.foldl (fun (acc : ℕ × List PosEq) (eq : NatEq) =>
        ((lowerNatEq acc.1 eq).1, acc.2 ++ (lowerNatEq acc.1 eq).2)) (p.1, []) :=
    Primrec.list_foldl Primrec.snd (Primrec.pair Primrec.fst (Primrec.const [])) hstep
  refine hfold.of_eq fun ⟨n, eqs⟩ => ?_
  have haux : ∀ (l : List NatEq) (nv : ℕ) (acc : List PosEq),
      l.foldl (fun (s : ℕ × List PosEq) (eq : NatEq) =>
        ((lowerNatEq s.1 eq).1, s.2 ++ (lowerNatEq s.1 eq).2)) (nv, acc) =
      ((lowerNatEqsAux nv l).1, acc ++ (lowerNatEqsAux nv l).2) := by
    intro l
    induction l with
    | nil => intro nv acc; simp [lowerNatEqsAux]
    | cons eq l ih =>
      intro nv acc
      simp only [List.foldl_cons, lowerNatEqsAux, ih, List.append_assoc]
  simpa using haux eqs n []

theorem primrec_compileNatEqs : Primrec compileNatEqs := by
  have hmaxStep : Primrec₂ fun (_ : List NatEq) (sb : ℕ × NatEq) => max sb.1 sb.2.bound :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (primrec_natEq_bound.comp (Primrec.snd.comp Primrec.snd))
  have hmax : Primrec natEqsMaxBound :=
    Primrec.list_foldl Primrec.id (Primrec.const 1) hmaxStep
  have hlow : Primrec fun eqs : List NatEq => lowerNatEqsAux (natEqsMaxBound eqs + 1) eqs :=
    primrec_lowerNatEqsAux.comp (Primrec.succ.comp hmax) Primrec.id
  have hpes : Primrec fun eqs : List NatEq =>
      PosEq.eqConst 0 1 :: (lowerNatEqsAux (natEqsMaxBound eqs + 1) eqs).2 :=
    Primrec.list_cons.comp (Primrec.const (PosEq.eqConst 0 1)) (Primrec.snd.comp hlow)
  have hM : Primrec fun eqs : List NatEq => (lowerNatEqsAux (natEqsMaxBound eqs + 1) eqs).1 :=
    Primrec.fst.comp hlow
  have hneg : Primrec fun eqs : List NatEq =>
      (PosEq.eqConst 0 1 :: (lowerNatEqsAux (natEqsMaxBound eqs + 1) eqs).2).flatMap
        PosEq.negTerms :=
    Primrec.list_flatMap hpes (primrec_posEq_negTerms.comp Primrec.snd)
  have hpos : Primrec fun eqs : List NatEq =>
      (PosEq.eqConst 0 1 :: (lowerNatEqsAux (natEqsMaxBound eqs + 1) eqs).2).flatMap
        (PosEq.posMonos (lowerNatEqsAux (natEqsMaxBound eqs + 1) eqs).1) :=
    Primrec.list_flatMap hpes (primrec_posEq_posMonos.comp (hM.comp Primrec.fst) Primrec.snd)
  have hC : Primrec fun eqs => (compileNatEqs eqs).1 :=
    primrec_mk_capSharpComp (Primrec.pair hM hneg)
  have hP : Primrec fun eqs => (compileNatEqs eqs).2 :=
    primrec_mk_posIntPoly (Primrec.pair hM hpos)
  exact Primrec.pair hC hP

end SquarefreeCompiler

end Papers.arxiv_2301_03708
