module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2311_06582.ArrayTheory
public import Papers.arxiv_2311_06582.IntegerBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_06582.GenPowerCard

/-!
# Generalised Powers with Sums: Decision Procedure Phases and Verifier (`main.tex:176-257`)

This module formalizes the core semantic constructions, decision-procedure phases, and polynomial-
time verifier for the theory of generalised powers with sums in Section 4 (`main.tex:176-257`) and
Appendices A–B (`main.tex:452-505`) of Rodrigo Raya, *Combinatory Array Logic with Sums*
(`arXiv:2311.06582`).

## Main definitions

* `FinArraySum`: finite-support summation `σ̄ = ∑ ⟅ c̄(n) | P(c̄(n)) ⟆` over `n : ℕ`.
* `GenPowerSumsInstance`, `encGenPowerSums`, `GenPowerSumsSat`: Definition `def:sums`
  (`main.tex:181-189`) for quantifier-free Presburger set and multiset interpretations.
* `GenPowerSumsWitness`, `encGenPowerSumsWitness`, `checkGenPowerSums`: compact certificate and
  polynomial-time verifier used in `SumsNP.lean` to prove `GenPowerSumsSat ∈ NP encGenPowerSums`.

## Main results

* `multiset_elimination_iff`: **Proposition `lem:msetelim`** (`main.tex:232-242`, Appendix B
  `main.tex:484-505`), equivalence of finite-support multiset comprehension sums with `sumStar`.
* `phase1_indicator_iff`, `phase1_compl_iff`, `phase1_union_iff`, `phase1_inter_iff`,
  `phase1_ite_card_eq_sum`: **Phase 1** (Appendix A `main.tex:208-217, 452-481`), semantic
  soundness of Boolean-algebra and cardinality elimination via `{0, 1}`-valued indicator arrays.
* `phase2_literal_equiv_counterexample`: refutes the literal equivalence between Eq. (3) and
  Eq. (4) (`main.tex:219-225`) over `I = ℕ` when no padding vector exists.
* `phase2_set_elim_iff`: sharp repair of **Phase 2** (`main.tex:219-225`), adding the existential
  padding guard `∃ z, (∀ j, φ j z) ∧ (φ₀ z → z = 0)`.
* `existential_set_interp_encodes_sigma2_presburger`: shows that allowing existential Presburger
  formulas in set interpretations `φ₁` (`main.tex:188`) together with `S₁ = ∅` encodes full
  `Σ₂`-Presburger arithmetic (`∃ x ∀ y, ψ(x, y)`).
* `checkGenPowerSums_sound` and `computableInPolyTime_checkGenPowerSums`: soundness and
  polynomial-time computability of the verifier for `GenPowerSumsSat`.
-/

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open Finset Matrix

namespace Papers.arxiv_2311_06582

public section

/-! ### 1. Finite-support array summation and Proposition `lem:msetelim` -/

/-- Finite-support multiset summation over `n : ℕ`: `{n | P (c n) ∧ c n ≠ 0}` is contained in
some `Finset ℕ` and `σ k = ∑ n ∈ S, if P (c n) then c n k else 0` for every coordinate `k`. -/
@[expose] def FinArraySum {d : ℕ} (c : ℕ → Fin d → ℕ) (P : (Fin d → ℕ) → Prop)
    (σ : Fin d → ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ n, P (c n) → c n ≠ 0 → n ∈ S) ∧
    ∀ k : Fin d, σ k = ∑ n ∈ S, by classical exact if P (c n) then c n k else 0

/-- `FinArraySum` is equivalent to finiteness of `{n | P (c n) ∧ c n ≠ 0}` together with the
coordinatewise sum over that exact support. -/
theorem finArraySum_iff_finite_support {d : ℕ} (c : ℕ → Fin d → ℕ) (P : (Fin d → ℕ) → Prop)
    (σ : Fin d → ℕ) :
    FinArraySum c P σ ↔
      ∃ hfin : ({n : ℕ | P (c n) ∧ c n ≠ 0}).Finite,
        ∀ k : Fin d, σ k = ∑ n ∈ hfin.toFinset, c n k := by
  classical
  constructor
  · rintro ⟨S, hsupp, hsum⟩
    have hsub : {n : ℕ | P (c n) ∧ c n ≠ 0} ⊆ (S : Set ℕ) := fun n hn => hsupp n hn.1 hn.2
    have hfin : ({n : ℕ | P (c n) ∧ c n ≠ 0}).Finite := S.finite_toSet.subset hsub
    refine ⟨hfin, fun k => ?_⟩
    rw [hsum k]
    have hsubF : hfin.toFinset ⊆ S := fun n hn => by
      have := hfin.mem_toFinset.mp hn
      exact hsupp n this.1 this.2
    rw [← Finset.sum_subset hsubF]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hmem := hfin.mem_toFinset.mp hn
      simp [hmem.1]
    · intro n _ hn_not
      have hnot : ¬ (P (c n) ∧ c n ≠ 0) := fun h => hn_not (hfin.mem_toFinset.mpr h)
      split_ifs with hP
      · have hz : c n = 0 := by
          by_contra hne; exact hnot ⟨hP, hne⟩
        simp [hz]
      · rfl
  · rintro ⟨hfin, hsum⟩
    refine ⟨hfin.toFinset, fun n hP hne => hfin.mem_toFinset.mpr ⟨hP, hne⟩, fun k => ?_⟩
    rw [hsum k]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmem := hfin.mem_toFinset.mp hn
    simp [hmem.1]

/-- The finite-support sum vector `σ` is uniquely determined by `c` and `P`. -/
theorem finArraySum_unique {d : ℕ} {c : ℕ → Fin d → ℕ} {P : (Fin d → ℕ) → Prop}
    {σ₁ σ₂ : Fin d → ℕ} (h₁ : FinArraySum c P σ₁) (h₂ : FinArraySum c P σ₂) :
    σ₁ = σ₂ := by
  obtain ⟨hf₁, hs₁⟩ := (finArraySum_iff_finite_support c P σ₁).mp h₁
  obtain ⟨hf₂, hs₂⟩ := (finArraySum_iff_finite_support c P σ₂).mp h₂
  funext k
  rw [hs₁ k, hs₂ k]

/-- **Proposition `lem:msetelim` (Multiset elimination, `main.tex:232-242`, Appendix B
`main.tex:484-505`)**:
`(∃ σ c, ψ σ ∧ σ = ∑_{n ∈ ℕ} ⟅ c(n) | φ(c(n)) ⟆) ↔ (∃ σ, ψ σ ∧ σ ∈ {k | φ k}^*)`. -/
theorem multiset_elimination_iff {d : ℕ} (ψ φ : (Fin d → ℕ) → Prop) :
    (∃ (σ : Fin d → ℕ) (c : ℕ → Fin d → ℕ), ψ σ ∧ FinArraySum c φ σ) ↔
      (∃ σ : Fin d → ℕ, ψ σ ∧ σ ∈ sumStar {k : Fin d → ℕ | φ k}) := by
  classical
  constructor
  · rintro ⟨σ, c, hψ, S, hsupp, hsum⟩
    let S' : Finset ℕ := S.filter fun n => φ (c n)
    let l : List ℕ := S'.toList
    refine ⟨σ, hψ, l.length, fun i => c (l[i.1]'i.2), fun i => ?_, ?_⟩
    · have hmem : l[i.1]'i.2 ∈ S' := Finset.mem_toList.mp (List.getElem_mem i.2)
      exact (Finset.mem_filter.mp hmem).2
    · intro k
      rw [hsum k]
      have hfilt : (∑ n ∈ S, if φ (c n) then c n k else 0) = ∑ n ∈ S', c n k := by
        rw [Finset.sum_filter]
      rw [hfilt]
      have hlist : (∑ n ∈ S', c n k) = (l.map fun n => c n k).sum := by
        rw [← Finset.toList_toFinset S', List.sum_toFinset _ S'.nodup_toList]
      rw [hlist]
      have hfin : (∑ i : Fin l.length, c (l[i.1]'i.2) k) = (l.map fun n => c n k).sum := by
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp); intro i hi1 hi2; simp
      exact hfin.symm
  · rintro ⟨σ, hψ, N, x, hx, hsum⟩
    let c : ℕ → Fin d → ℕ := fun n => if h : n < N then x ⟨n, h⟩ else 0
    refine ⟨σ, c, hψ, Finset.range N, ?_, ?_⟩
    · intro n _ hne
      by_contra hn
      rw [Finset.mem_range] at hn
      exact hne (by simp [c, hn])
    · intro k
      rw [hsum k, ← Fin.sum_univ_eq_sum_range (fun n => if φ (c n) then c n k else 0)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hφ : φ (x r) := hx r
      simp [c, r.2, hφ]

/-! ### 2. Phase 1: Boolean Algebra with Cardinalities Rewrite Rules (Appendix A) -/

/-- Appendix A (`main.tex:455-464`): Every subset `S ⊆ ℕ` corresponds bijectively to a `{0, 1}`-
valued indicator array `b : ℕ → ℕ` via `S = {i | b i = 1}`. -/
theorem phase1_indicator_iff (S : Set ℕ) :
    ∃! b : ℕ → ℕ, (∀ i, b i = 0 ∨ b i = 1) ∧ S = {i : ℕ | b i = 1} := by
  classical
  refine ⟨fun i => if i ∈ S then 1 else 0,
    ⟨fun i => by dsimp only; split_ifs <;> simp, by ext i; simp⟩, ?_⟩
  rintro b ⟨hb01, hS⟩
  funext i
  have hi : i ∈ S ↔ b i = 1 := by rw [hS]; rfl
  rcases hb01 i with h0 | h1
  · have hnot : i ∉ S := fun h => by have := hi.mp h; omega
    simp [hnot, h0]
  · simp [hi.mpr h1, h1]

/-- Appendix A (`main.tex:467`): Complement rewrite rule `S_j^c = {i | c_j(i) = 0}` under
`∀ i, c_j(i) = 0 ∨ c_j(i) = 1`. -/
theorem phase1_compl_iff {b : ℕ → ℕ} (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ({i : ℕ | b i = 1})ᶜ = {i : ℕ | b i = 0} := by
  ext i
  rcases hb i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Appendix A (`main.tex:468`): Union rewrite rule
`S_j ∪ S_k = {i | c_j(i) = 1 ∨ c_k(i) = 1}`. -/
theorem phase1_union_iff (b₁ b₂ : ℕ → ℕ) :
    {i : ℕ | b₁ i = 1} ∪ {i : ℕ | b₂ i = 1} = {i : ℕ | b₁ i = 1 ∨ b₂ i = 1} :=
  rfl

/-- Appendix A (`main.tex:469`): Intersection rewrite rule
`S_j ∩ S_k = {i | c_j(i) = 1 ∧ c_k(i) = 1}`. -/
theorem phase1_inter_iff (b₁ b₂ : ℕ → ℕ) :
    {i : ℕ | b₁ i = 1} ∩ {i : ℕ | b₂ i = 1} = {i : ℕ | b₁ i = 1 ∧ b₂ i = 1} :=
  rfl

/-- Appendix A (`main.tex:472-480`): Cardinality-to-sum rewrite rule. For
`x(i) = ite(φ(c(i)), 1, 0)`, `|{i | φ(c(i))}| = k` (with finite cardinality) holds iff
`FinArraySum (fun i _ => x i) (fun _ => True) (fun _ => k)`. -/
theorem phase1_ite_card_eq_sum {α : Type*} (c : ℕ → α) (φ : α → Prop) [DecidablePred φ] (k : ℕ) :
    let x : ℕ → Fin 1 → ℕ := fun i _ => if φ (c i) then 1 else 0
    ({i : ℕ | φ (c i)}.Finite ∧ ({i : ℕ | φ (c i)}).ncard = k) ↔
      FinArraySum x (fun _ => True) (fun _ => k) := by
  intro x
  rw [finArraySum_iff_finite_support]
  have hset : {n : ℕ | True ∧ x n ≠ 0} = {i : ℕ | φ (c i)} := by
    ext i
    simp only [Set.mem_ofPred_eq, true_and, ne_eq, funext_iff, Fin.forall_fin_one, x]
    split_ifs with h <;> simp [h]
  rw [hset]
  constructor
  · rintro ⟨hfin, hcard⟩
    refine ⟨hfin, fun _ => ?_⟩
    rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
    have hsum : (∑ n ∈ hfin.toFinset, x n 0) = ∑ _n ∈ hfin.toFinset, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hφ : φ (c n) := hfin.mem_toFinset.mp hn
      simp [x, hφ]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
  · rintro ⟨hfin, hsum⟩
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have h0 := hsum 0
    have h1 : (∑ n ∈ hfin.toFinset, x n 0) = hfin.toFinset.card := by
      calc (∑ n ∈ hfin.toFinset, x n 0) = ∑ _n ∈ hfin.toFinset, (1 : ℕ) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hφ : φ (c n) := hfin.mem_toFinset.mp hn
            simp [x, hφ]
        _ = hfin.toFinset.card := by simp
    omega

/-! ### 3. Phase 2: Set Interpretation Elimination (`main.tex:219-225`) — Counterexample & Repair -/

/-- **Counterexample to literal Phase 2 equivalence (`main.tex:219-225`, Eq. 3 ↔ Eq. 4)**:
With `d = 1`, `k = 1`, `ψ(σ) ≡ (σ 0 = 0)`, `φ₀(v) ≡ True`, and `φ₁(v) ≡ (1 ≤ v 0)`:
* Eq. (4) (`ψ(σ) ∧ σ = ∑ ⟅ c(n) | φ₀(c(n)) ∧ φ₁(c(n)) ⟆`) is satisfiable (take `c ≡ 0, σ = 0`);
* Eq. (3) (`ψ(σ) ∧ (∀ n, φ₁(c(n))) ∧ σ = ∑ ⟅ c(n) | φ₀(c(n)) ⟆`) is unsatisfiable on `I = ℕ`
  because `∀ n, c(n) ≥ 1` forces infinitely many nonzero summands. -/
theorem phase2_literal_equiv_counterexample :
    let ψ : (Fin 1 → ℕ) → Prop := fun σ => σ 0 = 0
    let φ₀ : (Fin 1 → ℕ) → Prop := fun _ => True
    let φ₁ : (Fin 1 → ℕ) → Prop := fun v => 1 ≤ v 0
    (∃ (σ : Fin 1 → ℕ) (c : ℕ → Fin 1 → ℕ),
      ψ σ ∧ FinArraySum c (fun v => φ₀ v ∧ φ₁ v) σ) ∧
    ¬ (∃ (σ : Fin 1 → ℕ) (c : ℕ → Fin 1 → ℕ),
      ψ σ ∧ (∀ n : ℕ, φ₁ (c n)) ∧ FinArraySum c φ₀ σ) := by
  dsimp only
  constructor
  · refine ⟨0, fun _ _ => 0, rfl, ∅, ?_, fun k => by fin_cases k; simp⟩
    intro n h _
    exact absurd h.2 (by dsimp only; omega)
  · rintro ⟨σ, c, _, hall, S, hsupp, _⟩
    let n₀ := S.sup id + 1
    have hnot : n₀ ∉ S := fun hmem => by
      have hle : id n₀ ≤ S.sup id := Finset.le_sup (f := id) hmem
      simp only [id, n₀] at hle
      omega
    have hne : c n₀ ≠ 0 := fun hz => by
      have h1 := hall n₀
      rw [hz] at h1
      simp at h1
    exact hnot (hsupp n₀ trivial hne)

/-- **Sharp repair of Phase 2 (`main.tex:219-225`, Eq. 3 ↔ Eq. 4)**:
Over `I = ℕ`, Eq. (3) is equisatisfiable with Eq. (4) conjoined with the existence of a padding
vector `z` satisfying all universal set interpretations `φ j z` and contributing zero to the sum
(`φ₀ z → z = 0`). -/
theorem phase2_set_elim_iff {d k : ℕ} (ψ : (Fin d → ℕ) → Prop)
    (φ₀ : (Fin d → ℕ) → Prop) (φ : Fin k → (Fin d → ℕ) → Prop) :
    (∃ (σ : Fin d → ℕ) (c : ℕ → Fin d → ℕ),
      ψ σ ∧ (∀ j : Fin k, ∀ n : ℕ, φ j (c n)) ∧ FinArraySum c φ₀ σ) ↔
    ((∃ z : Fin d → ℕ, (∀ j : Fin k, φ j z) ∧ (φ₀ z → z = 0)) ∧
      ∃ (σ : Fin d → ℕ) (c : ℕ → Fin d → ℕ),
        ψ σ ∧ FinArraySum c (fun v => φ₀ v ∧ ∀ j : Fin k, φ j v) σ) := by
  classical
  constructor
  · rintro ⟨σ, c, hψ, hall, S, hsupp, hsum⟩
    refine ⟨?_, σ, c, hψ, S, ?_, ?_⟩
    · let n₀ := S.sup id + 1
      have hnot : n₀ ∉ S := fun hmem => by
        have hle : id n₀ ≤ S.sup id := Finset.le_sup (f := id) hmem
        simp only [id, n₀] at hle
        omega
      refine ⟨c n₀, fun j => hall j n₀, fun hφ0 => ?_⟩
      by_contra hne
      exact hnot (hsupp n₀ hφ0 hne)
    · intro n hP hne
      exact hsupp n hP.1 hne
    · intro r
      rw [hsum r]
      refine Finset.sum_congr rfl fun n _ => ?_
      have heq : (φ₀ (c n) ∧ ∀ j : Fin k, φ j (c n)) ↔ φ₀ (c n) :=
        ⟨fun h => h.1, fun h => ⟨h, fun j => hall j n⟩⟩
      simp [heq]
  · rintro ⟨⟨z, hφz, hz0⟩, σ, c, hψ, S, hsupp, hsum⟩
    let c' : ℕ → Fin d → ℕ := fun n =>
      if n ∈ S ∧ φ₀ (c n) ∧ ∀ j : Fin k, φ j (c n) then c n else z
    refine ⟨σ, c', hψ, ?_, S, ?_, ?_⟩
    · intro j n
      simp only [c']
      split_ifs with h
      · exact h.2.2 j
      · exact hφz j
    · intro n hφ0 hne
      by_contra hnot
      have hc' : c' n = z := by simp [c', hnot]
      rw [hc'] at hφ0 hne
      exact hne (hz0 hφ0)
    · intro r
      rw [hsum r]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hcond : φ₀ (c n) ∧ ∀ j : Fin k, φ j (c n)
      · have hc' : c' n = c n := by simp [c', hn, hcond]
        simp [hc', hcond]
      · have hc' : c' n = z := by simp [c', hn, hcond]
        simp only [hcond, ↓reduceIte, hc']
        split_ifs with hφ0z
        · rw [hz0 hφ0z]; rfl
        · rfl

/-! ### 4. Definition `def:sums` (`main.tex:181-189`) and `Σ₂`-Presburger note -/

/-- **Definition `def:sums` (`main.tex:181-189`)**: Instance of the theory of generalised powers
with sums over `I = ℕ` and quantifier-free Presburger set/multiset interpretations:
`F(S_1, …, S_k, σ̄, extra) ∧ ⋀_r S_r = {n | φ_r(c̄(n))} ∧ σ̄ = ∑ ⟅ c̄(n) | φ₀(c̄(n)) ⟆`. -/
@[ext]
structure GenPowerSumsInstance where
  /-- Number of array variables `c_0, …, c_{numArrays - 1} : ℕ → ℕ` (and sum coordinates `σ̄`). -/
  numArrays : ℕ
  /-- Number of extra integer variables in `baFormula`. -/
  extraVars : ℕ
  /-- Quantifier-free LIA formulas `φ_0, …, φ_{k-1}` over `c̄(n)` defining `S_0, …, S_{k-1}`. -/
  setInterps : List QFLIAFormula
  /-- Quantifier-free LIA filter formula `φ₀` over `c̄(n)` in `σ̄ = ∑ ⟅ c̄(n) | φ₀(c̄(n)) ⟆`. -/
  sumFilter : QFLIAFormula
  /-- Set expressions `T_0, …, T_{q-1}` whose finite cardinalities `|T_j|` enter `baFormula`. -/
  cardExprs : List SetExpr
  /-- Set inclusions `(E_r, F_r)` whose truth bits (`1` if `E_r ⊆ F_r`, `0` else) enter
  `baFormula`. -/
  inclusions : List (SetExpr × SetExpr)
  /-- Quantifier-free LIA formula over `cardVals ++ incVals ++ List.ofFn σ ++ List.ofFn extra`. -/
  baFormula : QFLIAFormula
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `GenPowerSumsInstance`. -/
@[expose] def encGenPowerSums : GenPowerSumsInstance ↪ List Bool :=
  ⟨fun P =>
      encPair
        (encPair (encPair encUnary encUnary) (encPair (encList encQFLIA) encQFLIA))
        (encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))) encQFLIA)
        (((P.numArrays, P.extraVars), (P.setInterps, P.sumFilter)),
          ((P.cardExprs, P.inclusions), P.baFormula)),
    fun a b h => by
      have hp := (encPair
        (encPair (encPair encUnary encUnary) (encPair (encList encQFLIA) encQFLIA))
        (encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr)))
          encQFLIA)).injective h
      simp only [Prod.mk.injEq] at hp
      exact GenPowerSumsInstance.ext hp.1.1.1 hp.1.1.2 hp.1.2.1 hp.1.2.2
        hp.2.1.1 hp.2.1.2 hp.2.2⟩

/-- Satisfiability of a `GenPowerSumsInstance` (`main.tex:181-189`). -/
@[expose] def GenPowerSumsSat : Set GenPowerSumsInstance :=
  {P | ∃ (c : ℕ → Fin P.numArrays → ℕ) (σ : Fin P.numArrays → ℕ) (extra : Fin P.extraVars → ℕ),
    let S : ℕ → Set ℕ := fun r =>
      if hr : r < P.setInterps.length then
        {i : ℕ | (P.setInterps[r]).Holds (c i)}
      else ∅
    (∀ T ∈ P.cardExprs, (T.evalSet S).Finite) ∧
    FinArraySum c (fun v => P.sumFilter.Holds v) σ ∧
    let cardVals : List ℕ := P.cardExprs.map fun T => (T.evalSet S).ncard
    let incVals : List ℕ := P.inclusions.map fun ef =>
      by classical exact if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0
    P.baFormula.eval (cardVals ++ incVals ++ List.ofFn σ ++ List.ofFn extra) = true}

/-- **Formalization Note (`main.tex:188`)**: Allowing existential Presburger formulas
`φ₁(x) ≡ ∃ y, ¬ ψ(x, y)` in the set interpretations together with `S₁ = ∅` encodes arbitrary
`Σ₂`-Presburger sentences `∃ x ∈ ℕ^d, ∀ y ∈ ℕ^m, ψ(x, y)` (`Σ₂^P`-complete), explaining why the
`NP` decision procedure in Appendix A and Appendix C requires quantifier-free `φ₀, …, φ_k`. -/
theorem existential_set_interp_encodes_sigma2_presburger {d m : ℕ} (ψ : QFLIAFormula) :
    (∃ c : ℕ → Fin d → ℕ,
      ({i : ℕ | ∃ y : Fin m → ℕ, ¬ ψ.Holds (appendFin (c i) y)} : Set ℕ) = ∅) ↔
    (∃ x : Fin d → ℕ, ∀ y : Fin m → ℕ, ψ.Holds (appendFin x y)) := by
  constructor
  · rintro ⟨c, hemp⟩
    refine ⟨c 0, fun y => ?_⟩
    by_contra hnot
    have h0 : (0 : ℕ) ∈ ({i : ℕ | ∃ y : Fin m → ℕ, ¬ ψ.Holds (appendFin (c i) y)} : Set ℕ) :=
      ⟨y, hnot⟩
    rw [hemp] at h0
    exact h0
  · rintro ⟨x, hall⟩
    refine ⟨fun _ => x, ?_⟩
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_not]
    exact hall

/-! ### 5. Compact Certificate, Verifier, Soundness, and PolyTime Computability -/

/-- Certificate for `GenPowerSumsSat`:
`(extra, (infRegs, finRegs))` where:
* `extra` assigns the `P.extraVars` extra integer variables;
* `infRegs` is a nonempty list of `(β, v)` for infinite index regions (realizing `β` on
  `setInterps`, excluded from all `cardExprs`, and satisfying `φ₀(v) → v = 0`);
* `finRegs` is a list of `(β, cnt, v)` for finite index blocks (each occurring `cnt` times,
  contributing `cnt` to `|T|` when `T(β) = true` and `cnt * v` to `σ` when `φ₀(v) = true`). -/
abbrev GenPowerSumsWitness : Type :=
  List ℕ × (List (List Bool × List ℕ) × List (List Bool × ℕ × List ℕ))

/-- Canonical binary encoding of `GenPowerSumsWitness`. -/
@[expose] def encGenPowerSumsWitness : GenPowerSumsWitness ↪ List Bool :=
  encPair
    (encList encNat)
    (encPair
      (encList (encPair encBits (encList encNat)))
      (encList (encPair encBits (encPair encNat (encList encNat)))))

theorem encGenPowerSumsWitness_apply (w : GenPowerSumsWitness) :
    encGenPowerSumsWitness w =
      encPair (encList encNat)
        (encPair
          (encList (encPair encBits (encList encNat)))
          (encList (encPair encBits (encPair encNat (encList encNat))))) w := rfl

/-- Decoder for `encGenPowerSumsWitness`. -/
def decGenPowerSumsWitness : Decoder encGenPowerSumsWitness :=
  .pair (.list .nat)
    (.pair (.list (.pair .bits (.list .nat)))
      (.list (.pair .bits (.pair .nat (.list .nat)))))

/-- Polynomial-time verifier for `GenPowerSumsSat`. -/
@[expose] def checkGenPowerSums (x : GenPowerSumsInstance × GenPowerSumsWitness) : Bool :=
  let P := x.1
  let extra := x.2.1
  let infRegs := x.2.2.1
  let finRegs := x.2.2.2
  decide (extra.length = P.extraVars) &&
  !(infRegs.isEmpty) &&
  infRegs.all (fun r =>
    checkRegionSig P.numArrays P.setInterps [] r.1 r.2 &&
    P.cardExprs.all (fun T => !(T.evalBool r.1)) &&
    (!(P.sumFilter.eval r.2) || r.2.all (fun v => decide (v = 0)))) &&
  finRegs.all (fun reg => checkRegionSig P.numArrays P.setInterps [] reg.1 reg.2.2) &&
  let cardVals := P.cardExprs.map fun T =>
    (finRegs.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum
  let incVals := P.inclusions.map fun ef =>
    if infRegs.any (fun r => ef.1.evalBool r.1 && !(ef.2.evalBool r.1)) ||
        finRegs.any (fun reg =>
          decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
    then 0 else 1
  let sumVec := (List.range P.numArrays).map fun j =>
    (finRegs.map fun reg =>
      if P.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum
  P.baFormula.eval (cardVals ++ incVals ++ sumVec ++ extra)

theorem checkGenPowerSums_eq_true_iff (P : GenPowerSumsInstance) (w : GenPowerSumsWitness) :
    checkGenPowerSums (P, w) = true ↔
      ((((w.1.length = P.extraVars ∧ w.2.1 ≠ []) ∧
        ∀ r ∈ w.2.1,
          (checkRegionSig P.numArrays P.setInterps [] r.1 r.2 = true ∧
            ∀ T ∈ P.cardExprs, T.evalBool r.1 = false) ∧
          (!(P.sumFilter.eval r.2) || r.2.all (fun v => decide (v = 0))) = true) ∧
        ∀ reg ∈ w.2.2, checkRegionSig P.numArrays P.setInterps [] reg.1 reg.2.2 = true) ∧
      P.baFormula.eval
        ((P.cardExprs.map fun T =>
            (w.2.2.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum) ++
          (P.inclusions.map fun ef =>
            if w.2.1.any (fun r => ef.1.evalBool r.1 && !(ef.2.evalBool r.1)) ||
                w.2.2.any (fun reg =>
                  decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
            then 0 else 1) ++
          ((List.range P.numArrays).map fun j =>
            (w.2.2.map fun reg =>
              if P.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum) ++
          w.1) = true) := by
  cases P
  simp only [checkGenPowerSums, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true]

/-! #### Soundness of `checkGenPowerSums` -/

/-- Piecewise block lookup for `finRegs` (used for indices `< totalFin`). -/
private def finBlockPair : List (List Bool × ℕ × List ℕ) → ℕ → List Bool × List ℕ
  | [], _ => ([], [])
  | (β, cnt, v) :: rest, i => if i < cnt then (β, v) else finBlockPair rest (i - cnt)

private lemma sum_range_finBlockPair (g : List Bool × List ℕ → ℕ) :
    ∀ finRegs : List (List Bool × ℕ × List ℕ),
      ∑ i ∈ Finset.range (finRegs.map (·.2.1)).sum, g (finBlockPair finRegs i) =
        (finRegs.map fun reg => reg.2.1 * g (reg.1, reg.2.2)).sum
  | [] => by simp
  | (β, cnt, v) :: rest => by
    simp only [List.map_cons, List.sum_cons, Finset.sum_range_add]
    have h1 : ∑ i ∈ Finset.range cnt, g (finBlockPair ((β, cnt, v) :: rest) i) =
        cnt * g (β, v) := by
      have hcongr : ∑ i ∈ Finset.range cnt, g (finBlockPair ((β, cnt, v) :: rest) i) =
          ∑ _i ∈ Finset.range cnt, g (β, v) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [finBlockPair, Finset.mem_range.mp hi]
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h2 : ∑ i ∈ Finset.range (rest.map (·.2.1)).sum,
        g (finBlockPair ((β, cnt, v) :: rest) (cnt + i)) =
        ∑ i ∈ Finset.range (rest.map (·.2.1)).sum, g (finBlockPair rest i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [finBlockPair]
    rw [h1, h2, sum_range_finBlockPair g rest]

private lemma finBlockPair_mem :
    ∀ (finRegs : List (List Bool × ℕ × List ℕ)) (i : ℕ),
      i < (finRegs.map (·.2.1)).sum →
      ∃ reg ∈ finRegs, 0 < reg.2.1 ∧ finBlockPair finRegs i = (reg.1, reg.2.2)
  | [], _, hi => by simp at hi
  | (β, cnt, v) :: rest, i, hi => by
    simp only [List.map_cons, List.sum_cons] at hi
    by_cases h : i < cnt
    · exact ⟨(β, cnt, v), List.mem_cons_self .., by dsimp only; omega, by simp [finBlockPair, h]⟩
    · obtain ⟨reg, hmem, hpos, heq⟩ := finBlockPair_mem rest (i - cnt) (by omega)
      exact ⟨reg, List.mem_cons_of_mem _ hmem, hpos, by simp [finBlockPair, h, heq]⟩

private lemma exists_idx_finBlockPair :
    ∀ (finRegs : List (List Bool × ℕ × List ℕ)) (reg : List Bool × ℕ × List ℕ),
      reg ∈ finRegs → 0 < reg.2.1 →
      ∃ i < (finRegs.map (·.2.1)).sum, finBlockPair finRegs i = (reg.1, reg.2.2)
  | [], _, hmem, _ => by simp at hmem
  | (β, cnt, v) :: rest, reg, hmem, hpos => by
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · refine ⟨0, ?_, by simp [finBlockPair, hpos]⟩
      dsimp only at hpos
      simp only [List.map_cons, List.sum_cons]; omega
    · obtain ⟨i, hi, heq⟩ := exists_idx_finBlockPair rest reg hmem' hpos
      refine ⟨cnt + i, ?_, by simp [finBlockPair, heq]⟩
      simp only [List.map_cons, List.sum_cons]; omega

private lemma checkRegionSig_empty_iff {d : ℕ} {setInterps : List QFLIAFormula}
    {β : List Bool} {v : List ℕ}
    (h : checkRegionSig d setInterps [] β v = true) :
    β.length = setInterps.length ∧ v.length = d ∧
    ∀ r (hr : r < setInterps.length),
      (setInterps[r]).Holds (fun j : Fin d => v.getD j.1 0) ↔ β.getD r false = true := by
  rw [checkRegionSig_eq_true_iff] at h
  obtain ⟨⟨hβ, hv⟩, hall⟩ := h
  refine ⟨hβ, hv, fun r hr => ?_⟩
  have hmem : (setInterps[r], r) ∈ setInterps.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨r, by simp [hr], by simp⟩
  have hev := hall (setInterps[r], r) hmem
  simp only [List.append_nil] at hev
  have hof : List.ofFn (fun j : Fin d => v.getD j.1 0) = v := by
    apply List.ext_getElem (by simp [hv])
    intro j hj _
    simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ (by omega)]
  rw [← hof] at hev
  rw [← (setInterps[r]).eval_ofFn_iff (fun j : Fin d => v.getD j.1 0), hev]

/-- **Soundness of `checkGenPowerSums`**: any witness accepted by `checkGenPowerSums` constructs a
genuine satisfying model `(c, σ, extra)` of `GenPowerSumsSat`. -/
theorem checkGenPowerSums_sound {P : GenPowerSumsInstance} {w : GenPowerSumsWitness}
    (h : checkGenPowerSums (P, w) = true) : P ∈ GenPowerSumsSat := by
  classical
  rcases w with ⟨extra, infRegs, finRegs⟩
  simp only [checkGenPowerSums, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hexLen, hinfNe⟩, hinfAll⟩, hfinAll⟩, hba⟩ := h
  set totalFin := (finRegs.map (·.2.1)).sum
  have hinfPos : 0 < infRegs.length := List.length_pos_iff.mpr hinfNe
  let pairAt : ℕ → List Bool × List ℕ := fun i =>
    if i < totalFin then finBlockPair finRegs i
    else infRegs[(i - totalFin) % infRegs.length]'(Nat.mod_lt _ hinfPos)
  let c : ℕ → Fin P.numArrays → ℕ := fun i j => (pairAt i).2.getD j.1 0
  let sumVecList : List ℕ := (List.range P.numArrays).map fun j =>
    (finRegs.map fun reg =>
      if P.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum
  let σ : Fin P.numArrays → ℕ := fun j => sumVecList.getD j.1 0
  let extraFin : Fin P.extraVars → ℕ := fun j => extra.getD j.1 0
  have hpair_sig : ∀ i : ℕ,
      checkRegionSig P.numArrays P.setInterps [] (pairAt i).1 (pairAt i).2 = true := by
    intro i
    simp only [pairAt]
    split_ifs with hi
    · obtain ⟨reg, hmem, _, heq⟩ := finBlockPair_mem finRegs i hi
      rw [heq]
      exact hfinAll reg hmem
    · have hmem := List.getElem_mem (Nat.mod_lt (i - totalFin) hinfPos)
      exact ((hinfAll _ hmem).1).1
  let S : ℕ → Set ℕ := fun r =>
    if hr : r < P.setInterps.length then {i : ℕ | (P.setInterps[r]).Holds (c i)} else ∅
  have hS_eval : ∀ (T : SetExpr) (i : ℕ), i ∈ T.evalSet S ↔ T.evalBool (pairAt i).1 = true := by
    intro T i
    obtain ⟨hβlen, _, hsig⟩ := checkRegionSig_empty_iff (hpair_sig i)
    induction T with
    | empty => simp
    | univ => simp
    | var r =>
      simp only [SetExpr.evalSet_var, SetExpr.evalBool_var, S]
      by_cases hr : r < P.setInterps.length
      · simp only [hr, ↓reduceDIte, Set.mem_ofPred_eq]
        exact hsig r hr
      · simp only [hr, ↓reduceDIte, Set.mem_empty_iff_false, false_iff, Bool.not_eq_true]
        exact List.getD_eq_default _ _ (by omega)
    | compl E ih => simp [ih]
    | union E₁ E₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | inter E₁ E₂ ih₁ ih₂ => simp [ih₁, ih₂]
  have hc_ofFn : ∀ i : ℕ, List.ofFn (c i) = (pairAt i).2 := by
    intro i
    obtain ⟨_, hvlen, _⟩ := checkRegionSig_empty_iff (hpair_sig i)
    apply List.ext_getElem (by simp [hvlen])
    intro j hj _
    simp only [List.getElem_ofFn, c, List.getD_eq_getElem _ _ (by omega)]
  have hsumFilter_iff : ∀ i : ℕ,
      P.sumFilter.Holds (c i) ↔ P.sumFilter.eval (pairAt i).2 = true := by
    intro i
    rw [← hc_ofFn i, P.sumFilter.eval_ofFn_iff]
  refine ⟨c, σ, extraFin, ?_, ?_, ?_⟩
  · -- 1. Finiteness of all `cardExprs`
    intro T hT
    have hsub : T.evalSet S ⊆ (Finset.range totalFin : Set ℕ) := by
      intro i hi
      rw [hS_eval T i] at hi
      by_contra hnot
      rw [Finset.mem_coe, Finset.mem_range] at hnot
      have hpa : pairAt i = infRegs[(i - totalFin) % infRegs.length]'(Nat.mod_lt _ hinfPos) := by
        simp [pairAt, hnot]
      rw [hpa] at hi
      have hmem := List.getElem_mem (Nat.mod_lt (i - totalFin) hinfPos)
      have hcardFalse := ((hinfAll _ hmem).1).2 T hT
      simp [hi] at hcardFalse
    exact (Finset.range totalFin).finite_toSet.subset hsub
  · -- 2. `FinArraySum c (fun v => P.sumFilter.Holds v) σ`
    refine ⟨Finset.range totalFin, ?_, ?_⟩
    · intro i hφ hne
      rw [Finset.mem_range]
      by_contra hge
      have hpa : pairAt i = infRegs[(i - totalFin) % infRegs.length]'(Nat.mod_lt _ hinfPos) := by
        simp [pairAt, hge]
      have hmem := List.getElem_mem (Nat.mod_lt (i - totalFin) hinfPos)
      have hzero_or := (hinfAll _ hmem).2
      rw [hsumFilter_iff i, hpa] at hφ
      simp only [Bool.or_eq_true, Bool.not_eq_true', hφ, Bool.true_eq_false, false_or,
        List.all_eq_true, decide_eq_true_eq] at hzero_or
      apply hne
      funext j
      simp only [Pi.zero_apply, c, hpa]
      by_cases hj : j.1 < (infRegs[(i - totalFin) % infRegs.length]'(Nat.mod_lt _ hinfPos)).2.length
      · rw [List.getD_eq_getElem _ _ hj]
        exact hzero_or _ (List.getElem_mem hj)
      · exact List.getD_eq_default _ _ (by omega)
    · intro k
      have hσk : σ k = (finRegs.map fun reg =>
          if P.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD k.1 0 else 0).sum := by
        have hklt : k.1 < sumVecList.length := by
          simp only [sumVecList, List.length_map, List.length_range]; exact k.2
        simp only [σ, List.getD_eq_getElem _ _ hklt, sumVecList, List.getElem_map,
          List.getElem_range]
      rw [hσk]
      have hLHS := sum_range_finBlockPair
        (fun p => if P.sumFilter.eval p.2 then p.2.getD k.1 0 else 0) finRegs
      have hcongr1 : (∑ i ∈ Finset.range totalFin,
          by classical exact if P.sumFilter.Holds (c i) then c i k else 0) =
          ∑ i ∈ Finset.range totalFin,
            if P.sumFilter.eval (finBlockPair finRegs i).2 then
              (finBlockPair finRegs i).2.getD k.1 0
            else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < totalFin := Finset.mem_range.mp hi
        have hpa : pairAt i = finBlockPair finRegs i := by simp [pairAt, hlt]
        have hiff : P.sumFilter.Holds (c i) ↔
          P.sumFilter.eval (finBlockPair finRegs i).2 = true := by
          simpa [hpa] using hsumFilter_iff i
        by_cases hp : P.sumFilter.eval (finBlockPair finRegs i).2 = true
        · have hhold : P.sumFilter.Holds (c i) := hiff.mpr hp
          simp only [hhold, hp, ↓reduceIte]
          simp only [c, hpa]
        · have hnp : ¬ P.sumFilter.Holds (c i) := fun hc => hp (hiff.mp hc)
          simp only [hnp, Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
      rw [hcongr1, hLHS]
      congr 1
      refine List.map_congr_left fun reg _ => ?_
      split_ifs <;> simp
  · -- 3. `baFormula` evaluation
    have hcardEq : (P.cardExprs.map fun T => (T.evalSet S).ncard) =
        P.cardExprs.map fun T =>
          (finRegs.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum := by
      refine List.map_congr_left fun T hT => ?_
      have hsub : T.evalSet S ⊆ (Finset.range totalFin : Set ℕ) := by
        intro i hi
        rw [hS_eval T i] at hi
        by_contra hnot
        rw [Finset.mem_coe, Finset.mem_range] at hnot
        have hpa : pairAt i = infRegs[(i - totalFin) % infRegs.length]'(Nat.mod_lt _ hinfPos) := by
          simp [pairAt, hnot]
        rw [hpa] at hi
        have hmem := List.getElem_mem (Nat.mod_lt (i - totalFin) hinfPos)
        have hcf := ((hinfAll _ hmem).1).2 T hT
        simp [hi] at hcf
      have hfilt : T.evalSet S =
          (((Finset.range totalFin).filter fun i => T.evalBool (finBlockPair finRegs i).1) :
            Set ℕ) := by
        ext i
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hi
          have hlt : i < totalFin := Finset.mem_range.mp (hsub hi)
          exact ⟨hlt, by simpa [pairAt, hlt] using (hS_eval T i).mp hi⟩
        · rintro ⟨hlt, hbool⟩
          exact (hS_eval T i).mpr (by simpa [pairAt, hlt] using hbool)
      rw [hfilt, Set.ncard_coe_finset, Finset.card_filter]
      have hsum := sum_range_finBlockPair (fun p => if T.evalBool p.1 then 1 else 0) finRegs
      rw [hsum]
      congr 1
      refine List.map_congr_left fun reg _ => ?_
      split_ifs <;> simp
    have hincEq : (P.inclusions.map fun ef => if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0) =
        P.inclusions.map fun ef =>
          if infRegs.any (fun r => ef.1.evalBool r.1 && !(ef.2.evalBool r.1)) ||
              finRegs.any (fun reg =>
                decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
          then 0 else 1 := by
      refine List.map_congr_left fun ef _ => ?_
      have hiff : ¬ (ef.1.evalSet S ⊆ ef.2.evalSet S) ↔
          (infRegs.any (fun r => ef.1.evalBool r.1 && !(ef.2.evalBool r.1)) ||
            finRegs.any (fun reg =>
              decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))) = true := by
        simp only [Set.not_subset, hS_eval, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, Bool.not_eq_true]
        constructor
        · rintro ⟨i, h1, h2⟩
          by_cases hi : i < totalFin
          · right
            have hpa : pairAt i = finBlockPair finRegs i := by simp [pairAt, hi]
            rw [hpa] at h1 h2
            obtain ⟨reg, hmem, hpos, heq⟩ := finBlockPair_mem finRegs i hi
            rw [heq] at h1 h2
            exact ⟨reg, hmem, ⟨hpos, h1⟩, h2⟩
          · left
            have hpa : pairAt i =
                infRegs[(i - totalFin) % infRegs.length]'(Nat.mod_lt _ hinfPos) := by
              simp [pairAt, hi]
            rw [hpa] at h1 h2
            exact ⟨_, List.getElem_mem (Nat.mod_lt (i - totalFin) hinfPos), h1, h2⟩
        · rintro (⟨r, hmem, h1, h2⟩ | ⟨reg, hmem, ⟨hpos, h1⟩, h2⟩)
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
            refine ⟨totalFin + idx, ?_, ?_⟩
            · have hpa : pairAt (totalFin + idx) = infRegs[idx] := by
                simp only [pairAt, show ¬(totalFin + idx < totalFin) by omega, ↓reduceIte,
                  Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hidx]
              simpa [hpa] using h1
            · have hpa : pairAt (totalFin + idx) = infRegs[idx] := by
                simp only [pairAt, show ¬(totalFin + idx < totalFin) by omega, ↓reduceIte,
                  Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hidx]
              simpa [hpa] using h2
          · obtain ⟨i, hi, heq⟩ := exists_idx_finBlockPair finRegs reg hmem hpos
            have hi' : i < totalFin := hi
            have hpa : pairAt i = (reg.1, reg.2.2) := by simp [pairAt, hi', heq]
            exact ⟨i, by rw [hpa]; exact h1, by rw [hpa]; exact h2⟩
      by_cases hsub : ef.1.evalSet S ⊆ ef.2.evalSet S
      · have hbf : (infRegs.any (fun r => ef.1.evalBool r.1 && !(ef.2.evalBool r.1)) ||
            finRegs.any (fun reg =>
              decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))) = false :=
          Bool.eq_false_iff.mpr fun ht => hiff.mpr ht hsub
        simp only [hsub, hbf, Bool.false_eq_true, ↓reduceIte]
      · simp only [hsub, hiff.mp hsub, ↓reduceIte]
    have hσEq : List.ofFn σ = sumVecList := by
      apply List.ext_getElem (by simp [sumVecList])
      intro j hj _
      have hj' : j < sumVecList.length := by
        simp only [List.length_ofFn] at hj
        simp only [sumVecList, List.length_map, List.length_range]; exact hj
      simp only [List.getElem_ofFn, σ, List.getD_eq_getElem _ _ hj']
    have hexEq : List.ofFn extraFin = extra := by
      apply List.ext_getElem (by simp [hexLen])
      intro j hj _
      simp only [List.getElem_ofFn, extraFin, List.getD_eq_getElem _ _ (by omega)]
    rw [hcardEq, hincEq, hσEq, hexEq]
    exact hba

/-! #### Polynomial-time computability of `checkGenPowerSums` -/

/-- **Polynomial-time computability of `checkGenPowerSums`**. -/
theorem computableInPolyTime_checkGenPowerSums :
    ComputableInPolyTime checkGenPowerSums
      (encPair encGenPowerSums encGenPowerSumsWitness) encBool := by
  let encX := encPair encGenPowerSums encGenPowerSumsWitness
  have hP : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness =>
        (((x.1.numArrays, x.1.extraVars), (x.1.setInterps, x.1.sumFilter)),
          ((x.1.cardExprs, x.1.inclusions), x.1.baFormula)))
      encX
      (encPair
        (encPair (encPair encUnary encUnary) (encPair (encList encQFLIA) encQFLIA))
        (encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))) encQFLIA))
          :=
    (of_eq (f := fun P : GenPowerSumsInstance =>
        (((P.numArrays, P.extraVars), (P.setInterps, P.sumFilter)),
          ((P.cardExprs, P.inclusions), P.baFormula)))
      (encIn := encGenPowerSums)
      (encOut := encPair
        (encPair (encPair encUnary encUnary) (encPair (encList encQFLIA) encQFLIA))
        (encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))) encQFLIA))
      fun _ => rfl).comp (fst _ _)
  have hnA := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp hP))
  have hnE := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp hP))
  have hSI := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hP))
  have hSF := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp hP))
  have hCE := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp hP))
  have hInc := (snd _ _).comp ((fst _ _).comp ((snd _ _).comp hP))
  have hBA := (snd _ _).comp ((snd _ _).comp hP)
  have hextra : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness => x.2.1)
      encX (encList encNat) :=
    (fst _ _).comp (snd encGenPowerSums encGenPowerSumsWitness)
  have hinfRegs : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness => x.2.2.1)
      encX (encList (encPair encBits (encList encNat))) :=
    (fst _ _).comp ((snd _ _).comp (snd encGenPowerSums encGenPowerSumsWitness))
  have hfinRegs : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness => x.2.2.2)
      encX (encList (encPair encBits (encPair encNat (encList encNat)))) :=
    (snd _ _).comp ((snd _ _).comp (snd encGenPowerSums encGenPowerSumsWitness))
  have hc1 : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness => decide (x.2.1.length = x.1.extraVars))
      encX encBool := unary_eq' ((length_list encNat).comp hextra) hnE
  have hc2 : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness => !(x.2.2.1.isEmpty))
      encX encBool :=
    bool_not.comp ((listIsEmpty' (encPair encBits (encList encNat))).comp hinfRegs)
  have hc3 : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness =>
        x.2.2.1.all fun r =>
          checkRegionSig x.1.numArrays x.1.setInterps [] r.1 r.2 &&
          x.1.cardExprs.all (fun T => !(T.evalBool r.1)) &&
          (!(x.1.sumFilter.eval r.2) || r.2.all (fun v => decide (v = 0))))
      encX encBool := by
    apply allWithInput hinfRegs
    let encR := encPair encX (encPair encBits (encList encNat))
    have hsig : ComputableInPolyTime
        (fun y : (GenPowerSumsInstance × GenPowerSumsWitness) × (List Bool × List ℕ) =>
          checkRegionSig y.1.1.numArrays y.1.1.setInterps [] y.2.1 y.2.2)
        encR encBool :=
      computableInPolyTime_checkRegionSig.comp
        ((((hnA.comp (fst _ _)).prod (hSI.comp (fst _ _))).prod (const [])).prod (snd _ _))
    have hce : ComputableInPolyTime
        (fun y : (GenPowerSumsInstance × GenPowerSumsWitness) × (List Bool × List ℕ) =>
          y.1.1.cardExprs.all fun T => !(T.evalBool y.2.1))
        encR encBool := by
      apply allWithInput (hCE.comp (fst _ _))
      exact bool_not.comp (computableInPolyTime_evalSetExprBool.comp
        ((snd _ _).prod ((fst _ _).comp ((snd _ _).comp (fst _ _)))))
    have hsf : ComputableInPolyTime
        (fun y : (GenPowerSumsInstance × GenPowerSumsWitness) × (List Bool × List ℕ) =>
          !(y.1.1.sumFilter.eval y.2.2))
        encR encBool :=
      bool_not.comp (computableInPolyTime_evalQFLIA.comp
        ((hSF.comp (fst _ _)).prod ((snd _ _).comp (snd _ _))))
    have hall0 : ComputableInPolyTime
        (fun y : (GenPowerSumsInstance × GenPowerSumsWitness) × (List Bool × List ℕ) =>
          y.2.2.all fun v => decide (v = 0))
        encR encBool := by
      apply allWithInput ((snd _ _).comp (snd _ _))
      exact decide_eq' (snd _ _) (const (0 : ℕ))
    exact bool_and' (bool_and' hsig hce) (bool_or' hsf hall0)
  have hc4 : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness =>
        x.2.2.2.all fun reg => checkRegionSig x.1.numArrays x.1.setInterps [] reg.1 reg.2.2)
      encX encBool := by
    apply allWithInput hfinRegs
    exact computableInPolyTime_checkRegionSig.comp
      ((((hnA.comp (fst _ _)).prod (hSI.comp (fst _ _))).prod (const [])).prod
        (((fst _ _).comp (snd _ _)).prod ((snd _ _).comp ((snd _ _).comp (snd _ _)))))
  have hcardVals : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness =>
        x.1.cardExprs.map fun T =>
          (x.2.2.2.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum)
      encX (encList encNat) := by
    apply mapWithInput hCE
    apply binary_sum.comp
    apply mapWithInput (hfinRegs.comp (fst _ _))
    let encY := encPair (encPair encX encSetExpr)
      (encPair encBits (encPair encNat (encList encNat)))
    have hcond : ComputableInPolyTime
        (fun y : ((GenPowerSumsInstance × GenPowerSumsWitness) × SetExpr) ×
            (List Bool × ℕ × List ℕ) => y.1.2.evalBool y.2.1)
        encY encBool :=
      computableInPolyTime_evalSetExprBool.comp
        (((snd _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _)))
    have hcnt : ComputableInPolyTime
        (fun y : ((GenPowerSumsInstance × GenPowerSumsWitness) × SetExpr) ×
            (List Bool × ℕ × List ℕ) => y.2.2.1)
        encY encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
    exact ite' hcond hcnt (const 0)
  have hincVals : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness =>
        x.1.inclusions.map fun ef =>
          if x.2.2.1.any (fun r => ef.1.evalBool r.1 && !(ef.2.evalBool r.1)) ||
              x.2.2.2.any (fun reg =>
                decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
          then 0 else 1)
      encX (encList encNat) := by
    apply mapWithInput hInc
    let encZ := encPair encX (encPair encSetExpr encSetExpr)
    have hinf_bad : ComputableInPolyTime
        (fun z : (GenPowerSumsInstance × GenPowerSumsWitness) × (SetExpr × SetExpr) =>
          z.1.2.2.1.any fun r => z.2.1.evalBool r.1 && !(z.2.2.evalBool r.1))
        encZ encBool := by
      apply anyWithInput (hinfRegs.comp (fst _ _))
      let encW := encPair encZ (encPair encBits (encList encNat))
      have he1 : ComputableInPolyTime
          (fun w : ((GenPowerSumsInstance × GenPowerSumsWitness) × (SetExpr × SetExpr)) ×
              (List Bool × List ℕ) => w.1.2.1.evalBool w.2.1)
          encW encBool :=
        computableInPolyTime_evalSetExprBool.comp
          (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))
      have he2 : ComputableInPolyTime
          (fun w : ((GenPowerSumsInstance × GenPowerSumsWitness) × (SetExpr × SetExpr)) ×
              (List Bool × List ℕ) => !(w.1.2.2.evalBool w.2.1))
          encW encBool :=
        bool_not.comp (computableInPolyTime_evalSetExprBool.comp
          (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _))))
      exact bool_and' he1 he2
    have hfin_bad : ComputableInPolyTime
        (fun z : (GenPowerSumsInstance × GenPowerSumsWitness) × (SetExpr × SetExpr) =>
          z.1.2.2.2.any fun reg =>
            decide (0 < reg.2.1) && z.2.1.evalBool reg.1 && !(z.2.2.evalBool reg.1))
        encZ encBool := by
      apply anyWithInput (hfinRegs.comp (fst _ _))
      let encW := encPair encZ (encPair encBits (encPair encNat (encList encNat)))
      have hpos : ComputableInPolyTime
          (fun w : ((GenPowerSumsInstance × GenPowerSumsWitness) × (SetExpr × SetExpr)) ×
              (List Bool × ℕ × List ℕ) => decide (0 < w.2.2.1))
          encW encBool :=
        binary_lt' (const 0) ((fst _ _).comp ((snd _ _).comp (snd _ _)))
      have he1 : ComputableInPolyTime
          (fun w : ((GenPowerSumsInstance × GenPowerSumsWitness) × (SetExpr × SetExpr)) ×
              (List Bool × ℕ × List ℕ) => w.1.2.1.evalBool w.2.1)
          encW encBool :=
        computableInPolyTime_evalSetExprBool.comp
          (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))
      have he2 : ComputableInPolyTime
          (fun w : ((GenPowerSumsInstance × GenPowerSumsWitness) × (SetExpr × SetExpr)) ×
              (List Bool × ℕ × List ℕ) => !(w.1.2.2.evalBool w.2.1))
          encW encBool :=
        bool_not.comp (computableInPolyTime_evalSetExprBool.comp
          (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _))))
      exact bool_and' (bool_and' hpos he1) he2
    exact ite' (bool_or' hinf_bad hfin_bad) (const 0) (const 1)
  have hsumVec : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness =>
        (List.range x.1.numArrays).map fun j =>
          (x.2.2.2.map fun reg =>
            if x.1.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum)
      encX (encList encNat) := by
    apply mapWithInput (range.comp hnA)
    apply binary_sum.comp
    apply mapWithInput (hfinRegs.comp (fst _ _))
    let encY := encPair (encPair encX encUnary) (encPair encBits (encPair encNat (encList encNat)))
    have hsf : ComputableInPolyTime
        (fun y : ((GenPowerSumsInstance × GenPowerSumsWitness) × ℕ) ×
            (List Bool × ℕ × List ℕ) => y.1.1.1.sumFilter.eval y.2.2.2)
        encY encBool :=
      computableInPolyTime_evalQFLIA.comp
        ((hSF.comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp ((snd _ _).comp (snd _ _))))
    have hcnt : ComputableInPolyTime
        (fun y : ((GenPowerSumsInstance × GenPowerSumsWitness) × ℕ) ×
            (List Bool × ℕ × List ℕ) => y.2.2.1)
        encY encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
    have hget : ComputableInPolyTime
        (fun y : ((GenPowerSumsInstance × GenPowerSumsWitness) × ℕ) ×
            (List Bool × ℕ × List ℕ) => y.2.2.2.getD y.1.2 0)
        encY encNat :=
      listGetDWithInput ((snd _ _).comp ((snd _ _).comp (snd _ _))) ((snd _ _).comp (fst _ _)) 0
    have hprod : ComputableInPolyTime
        (fun y : ((GenPowerSumsInstance × GenPowerSumsWitness) × ℕ) ×
            (List Bool × ℕ × List ℕ) => y.2.2.1 * y.2.2.2.getD y.1.2 0)
        encY encNat := binary_mul.comp (hcnt.prod hget)
    exact ite' hsf hprod (const 0)
  have hallVals := (listAppend encNat).comp
    (((listAppend encNat).comp
      (((listAppend encNat).comp (hcardVals.prod hincVals)).prod hsumVec)).prod hextra)
  have hc5 : ComputableInPolyTime
      (fun x : GenPowerSumsInstance × GenPowerSumsWitness =>
        x.1.baFormula.eval
          ((x.1.cardExprs.map fun T =>
              (x.2.2.2.map fun reg => if T.evalBool reg.1 then reg.2.1 else 0).sum) ++
            (x.1.inclusions.map fun ef =>
              if x.2.2.1.any (fun r => ef.1.evalBool r.1 && !(ef.2.evalBool r.1)) ||
                  x.2.2.2.any (fun reg =>
                    decide (0 < reg.2.1) && ef.1.evalBool reg.1 && !(ef.2.evalBool reg.1))
              then 0 else 1) ++
            ((List.range x.1.numArrays).map fun j =>
              (x.2.2.2.map fun reg =>
                if x.1.sumFilter.eval reg.2.2 then reg.2.1 * reg.2.2.getD j 0 else 0).sum) ++
            x.2.1))
      encX encBool := computableInPolyTime_evalQFLIA.comp (hBA.prod hallVals)
  exact bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5


/-! ### 1. Instance encoding bounds and region semilinear decomposition -/

theorem encGenPowerSums_bounds (P : GenPowerSumsInstance) :
    P.numArrays ≤ (encGenPowerSums P).length ∧
    P.extraVars ≤ (encGenPowerSums P).length ∧
    P.setInterps.length ≤ (encGenPowerSums P).length ∧
    P.cardExprs.length ≤ (encGenPowerSums P).length ∧
    P.inclusions.length ≤ (encGenPowerSums P).length ∧
    (encQFLIA P.sumFilter).length ≤ (encGenPowerSums P).length ∧
    (encQFLIA P.baFormula).length ≤ (encGenPowerSums P).length ∧
    ∀ θ ∈ P.setInterps, (encQFLIA θ).length ≤ (encGenPowerSums P).length := by
  let enc1 := encPair (encPair encUnary encUnary) (encPair (encList encQFLIA) encQFLIA)
  let enc2 := encPair (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr)))
    encQFLIA
  have h1 : (enc1 ((P.numArrays, P.extraVars), (P.setInterps, P.sumFilter))).length ≤
      (encGenPowerSums P).length :=
    length_le_encPair_left enc1 enc2
      (((P.numArrays, P.extraVars), (P.setInterps, P.sumFilter)),
        ((P.cardExprs, P.inclusions), P.baFormula))
  have h2 : (enc2 ((P.cardExprs, P.inclusions), P.baFormula)).length ≤
      (encGenPowerSums P).length :=
    length_le_encPair_right enc1 enc2
      (((P.numArrays, P.extraVars), (P.setInterps, P.sumFilter)),
        ((P.cardExprs, P.inclusions), P.baFormula))
  have h11 := (length_le_encPair_left (encPair encUnary encUnary)
    (encPair (encList encQFLIA) encQFLIA)
    ((P.numArrays, P.extraVars), (P.setInterps, P.sumFilter))).trans h1
  have h12 := (length_le_encPair_right (encPair encUnary encUnary)
    (encPair (encList encQFLIA) encQFLIA)
    ((P.numArrays, P.extraVars), (P.setInterps, P.sumFilter))).trans h1
  have h21 := (length_le_encPair_left
    (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))) encQFLIA
    ((P.cardExprs, P.inclusions), P.baFormula)).trans h2
  have hSI := (length_le_encPair_left (encList encQFLIA) encQFLIA
    (P.setInterps, P.sumFilter)).trans h12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun θ hθ => ?_⟩
  · exact (show P.numArrays = (encUnary P.numArrays).length by simp).le.trans
      ((length_le_encPair_left encUnary encUnary (P.numArrays, P.extraVars)).trans h11)
  · exact (show P.extraVars = (encUnary P.extraVars).length by simp).le.trans
      ((length_le_encPair_right encUnary encUnary (P.numArrays, P.extraVars)).trans h11)
  · exact (length_le_length_encList encQFLIA P.setInterps).trans hSI
  · exact (length_le_length_encList encSetExpr P.cardExprs).trans
      ((length_le_encPair_left (encList encSetExpr)
        (encList (encPair encSetExpr encSetExpr)) (P.cardExprs, P.inclusions)).trans h21)
  · exact (length_le_length_encList (encPair encSetExpr encSetExpr) P.inclusions).trans
      ((length_le_encPair_right (encList encSetExpr)
        (encList (encPair encSetExpr encSetExpr)) (P.cardExprs, P.inclusions)).trans h21)
  · exact (length_le_encPair_right (encList encQFLIA) encQFLIA
      (P.setInterps, P.sumFilter)).trans h12
  · exact (length_le_encPair_right
      (encPair (encList encSetExpr) (encList (encPair encSetExpr encSetExpr))) encQFLIA
      ((P.cardExprs, P.inclusions), P.baFormula)).trans h2
  · exact (length_le_encList_of_mem encQFLIA hθ).trans hSI

/-- Monotonicity of `hilbertBasisCoordBound` in its row count `r`. -/
theorem hilbertBasisCoordBound_mono_r {r₁ r₂ n B : ℕ} (h : r₁ ≤ r₂) :
    hilbertBasisCoordBound r₁ n B ≤ hilbertBasisCoordBound r₂ n B := by
  rw [hilbertBasisCoordBound_eq, hilbertBasisCoordBound_eq]
  have h1 : n + r₁ + 1 ≤ n + r₂ + 1 := by omega
  have h2 : (r₁ * (B + 1)) ^ r₁ ≤ (r₂ * (B + 1)) ^ r₂ := by
    rcases eq_or_ne r₁ 0 with rfl | hr1
    · simp only [pow_zero]
      rcases eq_or_ne r₂ 0 with rfl | hr2
      · simp
      · exact Nat.one_le_pow r₂ _ (Nat.mul_pos (Nat.pos_of_ne_zero hr2) (Nat.succ_pos B))
    · have hr2 : 0 < r₂ := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hr1) h
      calc (r₁ * (B + 1)) ^ r₁ ≤ (r₂ * (B + 1)) ^ r₁ :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) r₁
        _ ≤ (r₂ * (B + 1)) ^ r₂ :=
            Nat.pow_le_pow_right (Nat.mul_pos hr2 (Nat.succ_pos B)) h
  exact Nat.mul_le_mul h1 h2

/-- Helper bounding a single `LinearIneq` coming from `dnfAux pol φ` when
`(encQFLIA φ).length ≤ L`. -/
theorem dnfAux_entry_bound {φ : QFLIAFormula} {L : ℕ} (hL : (encQFLIA φ).length ≤ L)
    (pol : Bool) {C : List LinearIneq} (hC : C ∈ φ.dnfAux pol) {a : LinearIneq} (ha : a ∈ C) :
    (∀ c ∈ a.coeffs, |c| ≤ ((2 ^ L + 1 : ℕ) : ℤ)) ∧ |a.rhs| ≤ ((2 ^ L + 1 : ℕ) : ℤ) := by
  have htwo : ((2 ^ (encQFLIA φ).length + 1 : ℕ) : ℤ) ≤ ((2 ^ L + 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hL) 1
  obtain ⟨a₀, ha₀, heq⟩ := dnfAux_atoms_from_toPN pol φ C hC a ha
  have htok_mem : QFLIAToken.atom a₀ ∈ φ.toRPN := List.mem_reverse.mpr ha₀
  have htok_len : (encQFLIAToken (.atom a₀)).length ≤ (encQFLIA φ).length :=
    length_le_encList_of_mem encQFLIAToken htok_mem
  have hineq_len : (encLinearIneq a₀).length ≤ (encQFLIA φ).length :=
    (length_le_encPair_right encUnary encLinearIneq (5, a₀)).trans htok_len
  have hlen_le : ∀ z : ℤ, (encIntBin z).length ≤ (encQFLIA φ).length →
      |z| ≤ (2 ^ (encQFLIA φ).length : ℕ) := fun z hz => by
    rw [length_encIntBin] at hz
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))).le
  have hcoeffs_len : ∀ c ∈ a₀.coeffs, (encIntBin c).length ≤ (encQFLIA φ).length := fun c hc =>
    (length_le_encList_of_mem encIntBin hc).trans
      ((length_le_encPair_left (encList encIntBin) encIntBin (a₀.coeffs, a₀.rhs)).trans hineq_len)
  have hrhs_len : (encIntBin a₀.rhs).length ≤ (encQFLIA φ).length :=
    (length_le_encPair_right (encList encIntBin) encIntBin (a₀.coeffs, a₀.rhs)).trans hineq_len
  rcases heq with rfl | rfl
  · refine ⟨fun c hc => ((hlen_le c (hcoeffs_len c hc)).trans (by omega)).trans htwo,
      ((hlen_le a.rhs hrhs_len).trans (by omega)).trans htwo⟩
  · refine ⟨fun c hc => ?_, ?_⟩
    · simp only [LinearIneq.neg_coeffs, List.mem_map] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := hc
      rw [abs_neg]
      exact ((hlen_le c₀ (hcoeffs_len c₀ hc₀)).trans (by omega)).trans htwo
    · simp only [LinearIneq.neg_rhs]
      have h1 := hlen_le a₀.rhs hrhs_len
      have h2 : |-a₀.rhs - 1| ≤ |-a₀.rhs| + |(-1 : ℤ)| := abs_add_le (-a₀.rhs) (-1)
      rw [abs_neg] at h2
      norm_num at h2
      have h3 : |-a₀.rhs - 1| ≤ ((2 ^ (encQFLIA φ).length + 1 : ℕ) : ℤ) := by
        push_cast at h1 ⊢; omega
      exact h3.trans htwo

/-- **Region semilinear decomposition**: for any vector `v₀ : Fin P.numArrays → ℕ` realizing
polarity `b₀` on `P.sumFilter` and Venn signature `β` on `P.setInterps`, there exist a base
`a : Fin P.numArrays → ℕ`, a finite set of periods `periods`, and multipliers `μ` with:
* all coordinates bounded by `H := hilbertBasisCoordBound ((L + 1) * L) P.numArrays (2 ^ L + 1)`;
* `v₀ = a + ∑ p ∈ periods, μ p • p`;
* EVERY `a + ∑ p ∈ periods, α p • p` realizes the exact same `(b₀, β)`. -/
theorem region_semilinear_decomp (P : GenPowerSumsInstance)
    (b₀ : Bool) (β : Fin P.setInterps.length → Bool) (v₀ : Fin P.numArrays → ℕ)
    (hb₀ : if b₀ then P.sumFilter.Holds v₀ else ¬ P.sumFilter.Holds v₀)
    (hβ : ∀ r : Fin P.setInterps.length,
      if β r then (P.setInterps[r.1]).Holds v₀ else ¬ (P.setInterps[r.1]).Holds v₀) :
    let L := (encGenPowerSums P).length
    let H := hilbertBasisCoordBound ((L + 1) * L) P.numArrays (2 ^ L + 1)
    ∃ (a : Fin P.numArrays → ℕ) (periods : Finset (Fin P.numArrays → ℕ))
      (μ : (Fin P.numArrays → ℕ) → ℕ),
      (∀ j, a j ≤ H) ∧
      (∀ p ∈ periods, ∀ j, p j ≤ H) ∧
      (∀ j, v₀ j = a j + ∑ p ∈ periods, μ p * p j) ∧
      (∀ α : (Fin P.numArrays → ℕ) → ℕ,
        let v : Fin P.numArrays → ℕ := fun j => a j + ∑ p ∈ periods, α p * p j
        (if b₀ then P.sumFilter.Holds v else ¬ P.sumFilter.Holds v) ∧
        ∀ r : Fin P.setInterps.length,
          if β r then (P.setInterps[r.1]).Holds v else ¬ (P.setInterps[r.1]).Holds v) := by
  classical
  set L := (encGenPowerSums P).length
  set H := hilbertBasisCoordBound ((L + 1) * L) P.numArrays (2 ^ L + 1)
  obtain ⟨_, _, hk_le, _, _, hsf_le, _, hθ_le⟩ := encGenPowerSums_bounds P
  obtain ⟨C₀, hC₀_mem, hC₀_holds⟩ := (dnfAux_holds_iff b₀ P.sumFilter v₀).mpr hb₀
  have hexC : ∀ r : Fin P.setInterps.length,
      ∃ C ∈ (P.setInterps[r.1]).dnfAux (β r), ∀ ineq ∈ C, ineq.Holds v₀ := fun r =>
    (dnfAux_holds_iff (β r) P.setInterps[r.1] v₀).mpr (hβ r)
  choose Cr hCr_mem hCr_holds using hexC
  let allIneqs : List LinearIneq :=
    C₀ ++ ((List.finRange P.setInterps.length).flatMap fun r => Cr r)
  let rRows := allIneqs.length
  let A : Matrix (Fin rRows) (Fin P.numArrays) ℤ :=
    fun i j => (allIneqs[i.1]).coeffs.getD j.1 0
  let b : Fin rRows → ℤ := fun i => (allIneqs[i.1]).rhs
  have hrRows_le : rRows ≤ (L + 1) * L := by
    have hC0_le : C₀.length ≤ L :=
      ((dnfAux_length_le b₀ P.sumFilter C₀ hC₀_mem).trans P.sumFilter.atomCount_le_enc_length).trans
        hsf_le
    have hflat_le : ((List.finRange P.setInterps.length).flatMap fun r => Cr r).length ≤ L * L := by
      have hgen : ∀ l : List (Fin P.setInterps.length), (l.flatMap fun r => Cr r).length ≤
        l.length * L := by
        intro l
        induction l with
        | nil => simp
        | cons r rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have hCr_le : (Cr r).length ≤ L :=
            ((dnfAux_length_le _ _ _ (hCr_mem r)).trans
              (P.setInterps[r.1]).atomCount_le_enc_length).trans
                (hθ_le _ (List.getElem_mem r.2))
          nlinarith
      exact (hgen (List.finRange P.setInterps.length)).trans
        (by rw [List.length_finRange]; exact Nat.mul_le_mul_right L hk_le)
    simp only [rRows, allIneqs, List.length_append]
    nlinarith
  have hineq_bd : ∀ ineq ∈ allIneqs,
      (∀ c ∈ ineq.coeffs, |c| ≤ ((2 ^ L + 1 : ℕ) : ℤ)) ∧ |ineq.rhs| ≤ ((2 ^ L + 1 : ℕ) : ℤ) := by
    intro ineq hineq
    simp only [allIneqs, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hineq
    rcases hineq with h0 | ⟨r, hr⟩
    · exact dnfAux_entry_bound hsf_le b₀ hC₀_mem h0
    · exact dnfAux_entry_bound (hθ_le _ (List.getElem_mem r.2)) (β r) (hCr_mem r) hr
  have hA_bd : ∀ i j, |A i j| ≤ ((2 ^ L + 1 : ℕ) : ℤ) := by
    intro i j
    have hmem := List.getElem_mem i.2
    have hbd := (hineq_bd _ hmem).1
    simp only [A]
    by_cases hj : j.1 < (allIneqs[i.1]).coeffs.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact hbd _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega), abs_zero]
      exact Nat.cast_nonneg _
  have hb_bd : ∀ i, |b i| ≤ ((2 ^ L + 1 : ℕ) : ℤ) := fun i => (hineq_bd _ (List.getElem_mem i.2)).2
  obtain ⟨bases, periods, hbases, hperiods, hiff⟩ := polyhedron_semilinear_decomp A b hA_bd hb_bd
  have hv₀_sol : A *ᵥ (fun j => (v₀ j : ℤ)) ≤ b := by
    intro i
    have hmem := List.getElem_mem i.2
    simp only [allIneqs, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hmem
    rcases hmem with h0 | ⟨r, hr⟩
    · exact hC₀_holds _ h0
    · exact hCr_holds r _ hr
  obtain ⟨a, ha_mem, μ, hv₀_eq⟩ := (hiff v₀).mp hv₀_sol
  have hHmono : hilbertBasisCoordBound rRows P.numArrays (2 ^ L + 1) ≤ H :=
    hilbertBasisCoordBound_mono_r hrRows_le
  refine ⟨a, periods, μ, fun j => ((hbases a ha_mem).2 j).trans hHmono,
    fun p hp j => ((hperiods p hp).2 j).trans hHmono, hv₀_eq, fun α => ?_⟩
  let v : Fin P.numArrays → ℕ := fun j => a j + ∑ p ∈ periods, α p * p j
  have hv_sol : A *ᵥ (fun j => (v j : ℤ)) ≤ b := (hiff v).mpr ⟨a, ha_mem, α, fun _ => rfl⟩
  have hall_holds : ∀ ineq ∈ allIneqs, ineq.Holds v := by
    intro ineq hineq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hineq
    exact hv_sol ⟨idx, hidx⟩
  refine ⟨(dnfAux_holds_iff b₀ P.sumFilter v).mp ⟨C₀, hC₀_mem, fun ineq hi =>
      hall_holds ineq (List.mem_append_left _ hi)⟩, fun r => ?_⟩
  refine (dnfAux_holds_iff (β r) P.setInterps[r.1] v).mp ⟨Cr r, hCr_mem r, fun ineq hi => ?_⟩
  refine hall_holds ineq (List.mem_append_right _ ?_)
  exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hi⟩


theorem size_caratheodoryBound_le (d M : ℕ) :
    caratheodoryBound d M ≤ 2 * d * (4 * d + M.size + 4) := by
  rw [caratheodoryBound_eq]
  apply Nat.mul_le_mul_left (2 * d)
  have h1 := Nat.size_mul_le (4 * d) (M + 1)
  have h2 := Nat.size_add_le M 1
  have h3 := Nat.size_le_self (4 * d)
  have h4 : (1 : ℕ).size = 1 := Nat.size_one
  omega

theorem size_hilbertBasisCoordBound_le (r n L : ℕ) (hn : n ≤ L) :
    (hilbertBasisCoordBound r n (2 ^ L + 1)).size ≤ 2 * L + r + 1 + r * (r + L + 3) + 4 := by
  rw [hilbertBasisCoordBound_eq]
  have h1 := Nat.size_mul_le (n + r + 1) ((r * (2 ^ L + 1 + 1)) ^ r)
  have h2 := Nat.size_pow_le (r * (2 ^ L + 1 + 1)) r
  have h3 := Nat.size_mul_le r (2 ^ L + 1 + 1)
  have h4 : (2 ^ L + 1 + 1).size ≤ L + 2 := by
    apply Nat.size_le.mpr
    have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega
  have h8 := Nat.size_le_self (n + r + 1)
  have h9 := Nat.size_le_self r
  have hmul : r * (r * (2 ^ L + 1 + 1)).size ≤ r * (r + L + 3) :=
    Nat.mul_le_mul_left r (by omega)
  omega

/-- Concatenates cardinality, inclusion, sum, and extra-variable vectors for `baFormula`. -/
def sumsBaInput {q m d e : ℕ} (cardFn : Fin q → ℕ) (incVal : Fin m → ℕ)
    (sumFn : Fin d → ℕ) (exFn : Fin e → ℕ) : Fin (q + m + d + e) → ℕ :=
  appendFin (appendFin (appendFin cardFn incVal) sumFn) exFn

/-- List representation of `sumsBaInput`. -/
theorem sums_baInput_ofFn {q m d e : ℕ} (cardFn : Fin q → ℕ) (incVal : Fin m → ℕ)
    (sumFn : Fin d → ℕ) (exFn : Fin e → ℕ) :
    List.ofFn (sumsBaInput cardFn incVal sumFn exFn) =
      List.ofFn cardFn ++ List.ofFn incVal ++ List.ofFn sumFn ++ List.ofFn exFn := by
  simp only [sumsBaInput, ofFn_appendFin]

/-- Block decomposition of a linear form evaluated on `sumsBaInput`. -/
theorem sums_ba_dot_split {q m d e : ℕ} (cs : List ℤ) (cardFn : Fin q → ℕ)
    (incVal : Fin m → ℕ) (sumFn : Fin d → ℕ) (exFn : Fin e → ℕ) :
    (∑ idx : Fin (q + m + d + e),
        cs.getD idx.1 0 * (sumsBaInput cardFn incVal sumFn exFn idx : ℤ)) =
      (∑ t : Fin q, cs.getD t.1 0 * (cardFn t : ℤ)) +
      (∑ r : Fin m, cs.getD (q + r.1) 0 * (incVal r : ℤ)) +
      (∑ j : Fin d, cs.getD (q + m + j.1) 0 * (sumFn j : ℤ)) +
      (∑ l : Fin e, cs.getD (q + m + d + l.1) 0 * (exFn l : ℤ)) := by
  let g : ℕ → ℤ := fun u =>
    if hu : u < q + m + d + e then
      cs.getD u 0 * (sumsBaInput cardFn incVal sumFn exFn ⟨u, hu⟩ : ℤ)
    else 0
  have hlhs : (∑ idx : Fin (q + m + d + e),
      cs.getD idx.1 0 * (sumsBaInput cardFn incVal sumFn exFn idx : ℤ)) =
      ∑ u ∈ Finset.range (q + m + d + e), g u := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun idx _ => by simp [g, idx.2]
  rw [hlhs, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => by
      simp [g, sumsBaInput, appendFin_of_lt, show t.1 < q + m + d + e by omega,
        show t.1 < q + m + d by omega, show t.1 < q + m by omega, t.2]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => by
      simp [g, sumsBaInput, appendFin_of_lt, appendFin_of_ge, show q + r.1 < q + m + d + e by omega,
        show q + r.1 < q + m + d by omega, show q + r.1 < q + m by omega,
        show ¬(q + r.1 < q) by omega]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      have hsub : q + m + j.1 - (q + m) = j.1 := by omega
      simp [g, sumsBaInput, appendFin_of_lt, appendFin_of_ge,
        show q + m + j.1 < q + m + d + e by omega,
        show q + m + j.1 < q + m + d by omega, show ¬(q + m + j.1 < q + m) by omega, hsub]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun l _ => by
      have hsub : q + m + d + l.1 - (q + m + d) = l.1 := by omega
      simp [g, sumsBaInput, appendFin_of_ge, show q + m + d + l.1 < q + m + d + e by omega,
        show ¬(q + m + d + l.1 < q + m + d) by omega, hsub]

/-- Non-degenerate intended-domain witness for `GenPowerSumsSat`:
two arrays `c₀, c₁ : ℕ → ℕ` with `S₀ = {i | c₀ i = 2}`, `S₁ = {i | c₁ i = 3}`,
`|S₀| = 2`, `S₀ ⊆ S₁`, sum filter `φ₀(c₀, c₁) ≡ c₀ ≥ 1`, and sums `σ₀ = 4, σ₁ = 6`. -/
theorem genPowerSumsSat_nondegenerate_witness :
    ({ numArrays := 2
       extraVars := 0
       setInterps :=
         [.and (.atom ⟨[1, 0], 2⟩) (.atom ⟨[-1, 0], -2⟩),
          .and (.atom ⟨[0, 1], 3⟩) (.atom ⟨[0, -1], -3⟩)]
       sumFilter := .atom ⟨[-1, 0], -1⟩
       cardExprs := [.var 0]
       inclusions := [(.var 0, .var 1)]
       baFormula :=
         .and (.and (.atom ⟨[1, 0, 0, 0], 2⟩) (.atom ⟨[-1, 0, 0, 0], -2⟩))
           (.and (.atom ⟨[0, -1, 0, 0], -1⟩)
             (.and (.and (.atom ⟨[0, 0, 1, 0], 4⟩) (.atom ⟨[0, 0, -1, 0], -4⟩))
               (.and (.atom ⟨[0, 0, 0, 1], 6⟩) (.atom ⟨[0, 0, 0, -1], -6⟩)))) } :
      GenPowerSumsInstance) ∈ GenPowerSumsSat := by
  let c : ℕ → Fin 2 → ℕ := fun i j =>
    if i < 2 then (if j.1 = 0 then 2 else 3) else 0
  let σ : Fin 2 → ℕ := fun j => if j.1 = 0 then 4 else 6
  have hS0 : ({i : ℕ | (QFLIAFormula.and (.atom ⟨[1, 0], 2⟩) (.atom ⟨[-1, 0], -2⟩)).Holds (c i)}) =
      Set.Iio 2 := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    by_cases hi : i < 2 <;>
    · simp only [hi, iff_true, iff_false, QFLIAFormula.holds_and, QFLIAFormula.holds_atom,
        LinearIneq.holds_iff_sum_le, Fin.sum_univ_two, c, Fin.val_zero, Fin.val_one, ↓reduceIte]
      decide
  have hS1 : ({i : ℕ | (QFLIAFormula.and (.atom ⟨[0, 1], 3⟩) (.atom ⟨[0, -1], -3⟩)).Holds (c i)}) =
      Set.Iio 2 := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    by_cases hi : i < 2 <;>
    · simp only [hi, iff_true, iff_false, QFLIAFormula.holds_and, QFLIAFormula.holds_atom,
        LinearIneq.holds_iff_sum_le, Fin.sum_univ_two, c, Fin.val_zero, Fin.val_one, ↓reduceIte]
      decide
  let interps : List QFLIAFormula :=
    [.and (.atom ⟨[1, 0], 2⟩) (.atom ⟨[-1, 0], -2⟩),
     .and (.atom ⟨[0, 1], 3⟩) (.atom ⟨[0, -1], -3⟩)]
  let sets : ℕ → Set ℕ := fun r =>
    if hr : r < interps.length then {i | (interps[r]).Holds (c i)} else ∅
  have hE0 : (SetExpr.var 0).evalSet sets = Set.Iio 2 := by
    simpa [sets, interps] using hS0
  have hE1 : (SetExpr.var 1).evalSet sets = Set.Iio 2 := by
    simpa [sets, interps] using hS1
  have hcard2 : (Set.Iio (2 : ℕ)).ncard = 2 := by
    rw [show Set.Iio (2 : ℕ) = ((Finset.range 2 : Finset ℕ) : Set ℕ) by ext x; simp]
    rw [Set.ncard_coe_finset, Finset.card_range]
  refine ⟨c, σ, Fin.elim0, ?_, ?_, ?_⟩
  · intro T hT
    simp only [List.mem_singleton] at hT; subst hT
    change ((SetExpr.var 0).evalSet sets).Finite
    rw [hE0]; exact Set.finite_Iio 2
  · refine ⟨Finset.range 2, ?_, ?_⟩
    · intro i _ hne
      rw [Finset.mem_range]
      by_contra hlt
      exact hne (funext fun j => by simp only [c, hlt, ↓reduceIte, Pi.zero_apply])
    · intro k
      fin_cases k <;>
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, σ, c,
          QFLIAFormula.holds_atom, LinearIneq.holds_iff_sum_le, Fin.sum_univ_two, Fin.val_zero,
          Fin.val_one, List.getD_cons_zero, List.getD_cons_succ]
        decide
  · change QFLIAFormula.eval _
      (([SetExpr.var 0].map fun T => (T.evalSet sets).ncard) ++
       ([(SetExpr.var 0, SetExpr.var 1)].map fun ef =>
         by classical exact if ef.1.evalSet sets ⊆ ef.2.evalSet sets then 1 else 0) ++
       List.ofFn σ ++ List.ofFn Fin.elim0) = true
    simp only [List.map_cons, List.map_nil, hE0, hE1, hcard2, subset_rfl, ↓reduceIte,
      List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.val_zero, Fin.val_succ, Nat.zero_add,
      Nat.one_ne_zero, List.append_nil, σ]
    have hlst : ([2] ++ [1] ++ [4, 6]) = List.ofFn ![2, 1, 4, 6] := by decide
    rw [hlst, QFLIAFormula.eval_ofFn_iff]
    simp only [QFLIAFormula.holds_and, QFLIAFormula.holds_atom, LinearIneq.holds_iff_sum_le,
      Fin.sum_univ_four]
    decide

end

end Papers.arxiv_2311_06582
