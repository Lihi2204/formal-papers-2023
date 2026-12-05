module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, Robert P. Streit, "Parallel
   Algorithms for Equilevel Predicates", arXiv:2311.06206, https://arxiv.org/abs/2311.06206.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2311_06206.Lattice
public import Papers.arxiv_2311_06206.LevelConjunctiveNP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Equilevel Predicates with the Helpful Property (Section 4)

This module formalizes Section 4 of Vijay K. Garg and Robert P. Streit,
*Parallel Algorithms for Equilevel Predicates* (`arXiv:2311.06206`, `main.tex:447-601`):

* **Literal vs. repaired Helpful Property (`main.tex:460-470`)**:
  We formalize the literal universal formula `IsLiteralHelpful` / `HasLiteralHelpfulProperty` and
  prove (`eq_top_of_hasLiteralHelpfulProperty`, `bipartiteExampleGraph_not_hasLiteralHelpful`)
  that quantifying over all `G ∈ L` with premise `B(L)` forces every satisfiable equilevel
  predicate to hold solely at `⊤` (failing on the paper's own bipartite-matching example at
  `main.tex:386-387`). Conditioning on extensibility `∃ H ≥ G, B H` and non-top advanceability
  gives the faithful `IsHelpful` / `HasHelpfulProperty`.
* **Algorithm 1 (`Equilevel`, `fig:alg-equi`, `main.tex:496-509`)** and
  **Theorem `thm:equi-helpful` (`main.tex:514-525`)**:
  Both combinatorial soundness/completeness/minimality (`equilevelDetect_correct`, within
  `≤ |P| ≤ n * m` steps) and genuine Turing-machine polynomial-time detection in
  `Cslib.Complexity.P` (`PolyTimeHelpfulFamily.detectProblem_mem_P`).
* **Theorem (`main.tex:592-600`)**:
  If either `VertexCover` or `LevelConjunctive` admits a polynomial-time helpful property, then
  `P = NP` (`P_eq_NP_of_polyTimeHelpful_vertexCover`,
  `P_eq_NP_of_polyTimeHelpful_levelConjunctive`).
* **Section 4 Examples 1, 2, 3 (`main.tex:537-581`)**:
  Maximum-cardinality bipartite matching (via Hall's Marriage Theorem and submodular tight-set
  augmentation), spanning trees of a connected graph, and maximal linearly independent subsets
  (bases) of a finite family of vectors over a division ring all satisfy `HasHelpfulProperty`.
-/

public section

namespace Papers.arxiv_2311_06206

open Cslib.Complexity Turing.MultiTapeTM Finset

/-! ## Literal Definition Counterexample (`main.tex:460-470`) -/

/-- The literal `helpful(i, G, B)` formula from `main.tex:468-469`:
`B(L) → ∃ H > G, H[i] > G[i] ∧ B(H)`. -/
@[expose] def IsLiteralHelpful {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (i : Fin n) (G : P.Ideal) : Prop :=
  Detectable P B → ∃ H : P.Ideal, G < H ∧ P.coord G i < P.coord H i ∧ B H

/-- The literal Helpful Property from `main.tex:460-470`, quantified over all `G ∈ L`. -/
@[expose] def HasLiteralHelpfulProperty {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) : Prop :=
  ∀ G : P.Ideal, ¬ B G → (A G).Nonempty ∧ ∀ i ∈ A G, IsLiteralHelpful P B i G

/-- Any satisfiable equilevel predicate satisfying the literal universal `HasLiteralHelpfulProperty`
must hold exclusively at `⊤` (since applying `G = ⊤` leaves no `H > ⊤`). -/
theorem eq_top_of_hasLiteralHelpfulProperty {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (hequi : IsEquilevel P B)
    (hhelp : HasLiteralHelpfulProperty P B A) (hdet : Detectable P B) :
    ∀ G : P.Ideal, B G ↔ G = ⊤ := by
  have htop : B ⊤ := by
    by_contra hnot
    obtain ⟨⟨i, hi⟩, hall⟩ := hhelp ⊤ hnot
    obtain ⟨H, hgt, -, -⟩ := hall i hi hdet
    exact not_lt_of_ge (le_top : H ≤ ⊤) hgt
  intro G
  constructor
  · intro hG
    exact P.eq_of_le_of_level_eq le_top (hequi G ⊤ hG htop)
  · rintro rfl
    exact htop

/-- Counterexample (`main.tex:386-387, 460-470`): the paper's 3x3 bipartite matching equilevel
predicate (`bipartiteExampleGraph`) does not satisfy the literal `HasLiteralHelpfulProperty`. -/
theorem bipartiteExampleGraph_not_hasLiteralHelpful :
    ¬ ∃ A : (ChainPoset.boolLattice 3).Ideal → Finset (Fin 3),
      HasLiteralHelpfulProperty (ChainPoset.boolLattice 3)
        (maxMatchableLeftPred bipartiteExampleGraph) A := by
  rintro ⟨A, hA⟩
  obtain ⟨h02, -, hnotall⟩ := bipartiteExampleGraph_maxMatchable
  have heq := eq_top_of_hasLiteralHelpfulProperty
    (isEquilevel_maxMatchableLeft bipartiteExampleGraph) hA ⟨_, h02⟩
  have htop_eq : (ChainPoset.boolLatticeEquivFinset 3).symm {0, 1, 2} = ⊤ := by
    apply (ChainPoset.boolLatticeEquivFinset 3).injective
    rw [OrderIso.apply_symm_apply]
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton, ChainPoset.mem_boolLatticeEquivFinset_iff,
      ChainPoset.coord_top, ChainPoset.boolLattice_chainLen]
    fin_cases i <;> simp
  exact hnotall (htop_eq ▸ (heq ⊤).2 rfl)

/-! ## Extensible Helpful Property, Online Access & Algorithm 1 (`Equilevel`) -/

/-- Repaired extensible `helpful(i, G, B)` (`main.tex:460-477`): whenever `G` can be extended to
some satisfying state `H ≥ G`, there exists a satisfying `H > G` advancing strictly on chain `i`.
-/
@[expose] def IsHelpful {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (i : Fin n) (G : P.Ideal) : Prop :=
  (∃ H : P.Ideal, G ≤ H ∧ B H) → ∃ H : P.Ideal, G < H ∧ P.coord G i < P.coord H i ∧ B H

/-- **Definition (Helpful Property)** (`main.tex:460-470`, sharpened to non-top advanceable indices
on extensible states): whenever `¬ B G` and `G ≠ ⊤`, `A G` returns a nonempty set of advanceable
indices `i` satisfying `IsHelpful P B i G`. -/
@[expose] def HasHelpfulProperty {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) : Prop :=
  ∀ G : P.Ideal, ¬ B G → G ≠ ⊤ →
    (A G).Nonempty ∧ ∀ i ∈ A G, P.coord G i < P.chainLen i ∧ IsHelpful P B i G

/-- **Online access property** (`main.tex:482-484, 527-532`): an index-selection operator `A` is
*online* at `G` if its output depends only on the predicate restricted to the downset `{H | H ≤ G}`.
-/
@[expose] def IsOnlineOperator {n : ℕ} (P : ChainPoset n)
    (A : (P.Ideal → Prop) → P.Ideal → Finset (Fin n)) : Prop :=
  ∀ (B₁ B₂ : P.Ideal → Prop) (G : P.Ideal),
    (∀ H : P.Ideal, H ≤ G → (B₁ H ↔ B₂ H)) → A B₁ G = A B₂ G

/-- One iteration of Algorithm 1 (`Equilevel`, `main.tex:496-509`): if `B G` or `G = ⊤`, stay put;
otherwise advance `G` on a chosen advanceable index `i ∈ A G`. -/
noncomputable def equilevelStep {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) (G : P.Ideal) : P.Ideal := by
  classical
  by_cases hB : B G
  · exact G
  · by_cases htop : G = ⊤
    · exact ⊤
    · by_cases hex : ∃ i ∈ A G, P.coord G i < P.chainLen i
      · exact P.advance G (Classical.choose hex) (Classical.choose_spec hex).2
      · exact G

/-- **Algorithm 1 (`Equilevel`, `fig:alg-equi`, `main.tex:496-509`)**: starting from `⊥`, iterate
`equilevelStep` for `|P|` steps and return `some G` if `B G` holds, else `none` (`null`). -/
noncomputable def equilevelDetect {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) : Option P.Ideal := by
  classical
  let G := (equilevelStep P B A)^[P.posetCard] ⊥
  exact if B G then some G else none

/-- Loop invariant for Algorithm 1 (`Equilevel`): after `k` iterations, extensibility is preserved
and either `B G`, `G = ⊤`, or `k ≤ |G|`. -/
theorem equilevelStep_iterate_inv {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (hhelp : HasHelpfulProperty P B A) (k : ℕ) :
    let G := (equilevelStep P B A)^[k] ⊥
    (Detectable P B → ∃ H : P.Ideal, G ≤ H ∧ B H) ∧ (B G ∨ G = ⊤ ∨ k ≤ P.level G) := by
  induction k with
  | zero =>
    refine ⟨fun ⟨H, hH⟩ => ⟨H, bot_le, hH⟩, Or.inr (Or.inr (Nat.zero_le _))⟩
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    set G := (equilevelStep P B A)^[k] ⊥
    rcases ih with ⟨hext, hprog⟩
    classical
    unfold equilevelStep
    split_ifs with hB htop hex
    · exact ⟨hext, Or.inl hB⟩
    · exact ⟨htop ▸ hext, Or.inr (Or.inl rfl)⟩
    · have hiA : Classical.choose hex ∈ A G := (Classical.choose_spec hex).1
      have hlt_len : P.coord G (Classical.choose hex) < P.chainLen (Classical.choose hex) :=
        (Classical.choose_spec hex).2
      obtain ⟨_, hall⟩ := hhelp G hB htop
      have hHelpful_i : IsHelpful P B (Classical.choose hex) G := (hall _ hiA).2
      refine ⟨?_, ?_⟩
      · intro hdet
        obtain ⟨H, hGH, hcoord, hBH⟩ := hHelpful_i (hext hdet)
        exact ⟨H, P.advance_le_of_le_of_lt hlt_len hGH.le hcoord, hBH⟩
      · rcases hprog with hBG | hGtop | hk
        · exact absurd hBG hB
        · exact absurd hGtop htop
        · right; right
          have hlt : P.level G < P.level (P.advance G (Classical.choose hex) hlt_len) :=
            P.level_lt_level (P.lt_advance G (Classical.choose hex) hlt_len)
          omega
    · obtain ⟨⟨i₀, hi₀⟩, hall⟩ := hhelp G hB htop
      exact absurd ⟨i₀, hi₀, (hall i₀ hi₀).1⟩ hex

/-- **Theorem `thm:equi-helpful` (Combinatorial Correctness & Minimality, `main.tex:514-525`)**:
Algorithm 1 (`Equilevel`) runs for at most `|P| ≤ n * m` steps, detects `B` accurately, and when
`B` is equilevel returns a minimal satisfying global state. -/
theorem equilevelDetect_correct {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (hhelp : HasHelpfulProperty P B A) :
    ((equilevelDetect P B A).isSome ↔ Detectable P B) ∧
    (∀ G, equilevelDetect P B A = some G → B G) ∧
    (IsEquilevel P B → ∀ G, equilevelDetect P B A = some G →
      ∀ H : P.Ideal, B H → H ≤ G → H = G) := by
  classical
  have hinv := equilevelStep_iterate_inv hhelp P.posetCard
  dsimp only at hinv
  set G := (equilevelStep P B A)^[P.posetCard] ⊥
  have hBG_or_top : B G ∨ G = ⊤ := by
    rcases hinv.2 with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inr (P.eq_top_of_level_eq_posetCard (le_antisymm (P.level_le_posetCard G) h3))
  have hdet_iff : B G ↔ Detectable P B := by
    constructor
    · intro hBG; exact ⟨G, hBG⟩
    · intro hdet
      rcases hBG_or_top with hBG | htop
      · exact hBG
      · obtain ⟨H, hGH, hBH⟩ := hinv.1 hdet
        have hHtop : H = ⊤ := le_antisymm le_top (htop ▸ hGH)
        exact (htop.trans hHtop.symm) ▸ hBH
  have heq_detect : equilevelDetect P B A = if B G then some G else none := by
    unfold equilevelDetect
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heq_detect]
    split_ifs with hB
    · simp [hdet_iff.1 hB]
    · simp [mt hdet_iff.2 hB]
  · intro G' hEq
    rw [heq_detect] at hEq
    split_ifs at hEq with hB
    · cases hEq
      exact hB
  · intro hequi G' hEq H hBH hHG
    rw [heq_detect] at hEq
    have hBG' : B G' := by
      split_ifs at hEq with hB
      · cases hEq
        exact hB
    exact hequi.eq_of_le hBH hBG' hHG

/-! ## Polynomial-Time Complexity (Theorem `thm:equi-helpful` in `Cslib.Complexity.P`) -/

/-- A uniform family of equilevel predicate detection problems equipped with a polynomial-time
helpful-property advancement oracle (`main.tex:514-525`). -/
structure PolyTimeHelpfulFamily (I : Type) (enc : I ↪ List Bool) where
  /-- Number of chains `n(x)` for instance `x`. -/
  numChains : I → ℕ
  /-- Chain-decomposed poset `P(x)` generating the finite distributive lattice `L(x)`. -/
  poset : (x : I) → ChainPoset (numChains x)
  /-- Predicate `B_x` on `L(x)`. -/
  pred : (x : I) → (poset x).Ideal → Prop
  /-- Every `B_x` is equilevel. -/
  isEquilevel : ∀ x, IsEquilevel (poset x) (pred x)
  /-- Polynomial-time constructor of the bottom state vector `[0, ..., 0]`. -/
  initState : I → List ℕ
  /-- `initState` is computable in polynomial time. -/
  initState_polyTime : ComputableInPolyTime initState enc (encList encNat)
  /-- `initState x` is the coordinate vector of `⊥`. -/
  initState_eq : ∀ x, initState x = List.ofFn fun i : Fin (numChains x) => (poset x).coord ⊥ i
  /-- Polynomial-time predicate checker `B_x(G)` on coordinate vectors. -/
  predCheck : I × List ℕ → Bool
  /-- `predCheck` is computable in polynomial time. -/
  predCheck_polyTime : ComputableInPolyTime predCheck (encPair enc (encList encNat)) encBool
  /-- `predCheck` agrees with `pred x G` on valid coordinate vectors. -/
  predCheck_eq : ∀ x (G : (poset x).Ideal),
    predCheck (x, List.ofFn fun i => (poset x).coord G i) = true ↔ pred x G
  /-- Polynomial-time check for `G = ⊤`. -/
  isTopCheck : I × List ℕ → Bool
  /-- `isTopCheck` is computable in polynomial time. -/
  isTopCheck_polyTime : ComputableInPolyTime isTopCheck (encPair enc (encList encNat)) encBool
  /-- `isTopCheck` agrees with `G = ⊤` on valid coordinate vectors. -/
  isTopCheck_eq : ∀ x (G : (poset x).Ideal),
    isTopCheck (x, List.ofFn fun i => (poset x).coord G i) = true ↔ G = ⊤
  /-- Polynomial-time helpful-property advancement step on coordinate vectors. -/
  helpfulStep : I × List ℕ → List ℕ
  /-- `helpfulStep` is computable in polynomial time. -/
  helpfulStep_polyTime :
    ComputableInPolyTime helpfulStep (encPair enc (encList encNat)) (encList encNat)
  /-- Whenever `¬ B_x(G)` and `G ≠ ⊤`, `helpfulStep` advances `G` along an advanceable helpful
  index `i`. -/
  helpfulStep_spec : ∀ x (G : (poset x).Ideal), ¬ pred x G → G ≠ ⊤ →
    ∃ (i : Fin (numChains x)) (hi : (poset x).coord G i < (poset x).chainLen i),
      IsHelpful (poset x) (pred x) i G ∧
      helpfulStep (x, List.ofFn fun j => (poset x).coord G j) =
        List.ofFn fun j => (poset x).coord ((poset x).advance G i hi) j
  /-- Unary polynomial bound on the poset size `|P(x)| ≤ n(x) * m(x)`. -/
  maxSteps : I → ℕ
  /-- `maxSteps` is computable in polynomial time in unary. -/
  maxSteps_polyTime : ComputableInPolyTime maxSteps enc encUnary
  /-- `maxSteps x` bounds the poset cardinality `|P(x)|`. -/
  posetCard_le : ∀ x, (poset x).posetCard ≤ maxSteps x

namespace PolyTimeHelpfulFamily

/-- The decision problem associated with a `PolyTimeHelpfulFamily`: decide whether `B_x(L_x)`. -/
@[expose] def DetectProblem {I : Type} {enc : I ↪ List Bool}
    (F : PolyTimeHelpfulFamily I enc) : Set I :=
  {x | Detectable (F.poset x) (F.pred x)}

private theorem length_encNat_le_self (k : ℕ) : (encNat k).length ≤ k := by
  induction k using Nat.binaryRec with
  | zero =>
    change (Nat.bits 0).length ≤ 0
    simp
  | bit b n ih =>
    change (Nat.bits (Nat.bit b n)).length ≤ Nat.bit b n
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all), List.length_cons]
      have hih : (Nat.bits n).length ≤ n := ih
      cases b with
      | false =>
        have hn : n ≠ 0 := fun hn => h ⟨hn, rfl⟩
        simp only [Nat.bit_false]
        omega
      | true =>
        simp only [Nat.bit_true]
        omega

private theorem length_encList_nat_le_of_all_le {l : List ℕ} {B : ℕ}
    (hle : ∀ a ∈ l, a ≤ B) : (encList encNat l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have ha : a ≤ B := hle a (by simp)
    have hrest := ih (fun b hb => hle b (by simp [hb]))
    have hnat : (encNat a).length ≤ a := length_encNat_le_self a
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

/-- **Theorem `thm:equi-helpful` (`main.tex:514-525`)**: Every equilevel predicate family with a
polynomial-time helpful property is decidable in polynomial time (`Cslib.Complexity.P`). -/
theorem detectProblem_mem_P {I : Type} {enc : I ↪ List Bool}
    (F : PolyTimeHelpfulFamily I enc) : F.DetectProblem ∈ P enc := by
  let step : I → List ℕ → List ℕ := fun x v =>
    if F.predCheck (x, v) || F.isTopCheck (x, v) then v else F.helpfulStep (x, v)
  have hstep : ComputableInPolyTime (fun p : I × List ℕ => step p.1 p.2)
      (encPair enc (encList encNat)) (encList encNat) := by
    have hcond : ComputableInPolyTime
        (fun p : I × List ℕ => F.predCheck p || F.isTopCheck p)
        (encPair enc (encList encNat)) encBool :=
      ComputableInPolyTime.bool_or' F.predCheck_polyTime F.isTopCheck_polyTime
    exact ComputableInPolyTime.ite' hcond (ComputableInPolyTime.snd enc (encList encNat))
      F.helpfulStep_polyTime
  let inv : I → ℕ → List ℕ → Prop := fun x k v =>
    ∃ G : (F.poset x).Ideal,
      v = (List.ofFn fun i => (F.poset x).coord G i) ∧
      (Detectable (F.poset x) (F.pred x) → ∃ H : (F.poset x).Ideal, G ≤ H ∧ F.pred x H) ∧
      (F.pred x G ∨ G = ⊤ ∨ k ≤ (F.poset x).level G)
  have hnum_poly : PolyBounded (fun x => (enc x).length) F.numChains := by
    refine F.initState_polyTime.polyBounded_length.mono fun x => ?_
    have hlen : F.numChains x = (F.initState x).length := by
      rw [F.initState_eq x, List.length_ofFn]
    rw [hlen]
    exact length_le_length_encList encNat (F.initState x)
  have hmax_poly : PolyBounded (fun x => (enc x).length) F.maxSteps :=
    F.maxSteps_polyTime.polyBounded
  let size : I → ℕ := fun x => F.numChains x * (2 * F.maxSteps x + 1)
  have hsize : PolyBounded (fun x => (enc x).length) size := by
    have h1 : PolyBounded (fun x => (enc x).length) (fun x => 2 * F.maxSteps x + 1) :=
      ((PolyBounded.const 2).mul hmax_poly).add (PolyBounded.const 1)
    exact hnum_poly.mul h1
  have hiter := ComputableInPolyTime.iterateWith_spec (par := id) (count := F.maxSteps)
    (init := F.initState) (step := step) ComputableInPolyTime.id' F.maxSteps_polyTime
    F.initState_polyTime hstep inv
    (fun x => ⟨⊥, F.initState_eq x, fun ⟨H, hH⟩ => ⟨H, bot_le, hH⟩,
      Or.inr (Or.inr (Nat.zero_le _))⟩)
    (fun x k v _ hinv => by
      rcases hinv with ⟨G, rfl, hext, hprog⟩
      dsimp only [step]
      split_ifs with hcond
      · rcases Bool.or_eq_true_iff.1 hcond with h1 | h2
        · exact ⟨G, rfl, hext, Or.inl ((F.predCheck_eq x G).1 h1)⟩
        · exact ⟨G, rfl, hext, Or.inr (Or.inl ((F.isTopCheck_eq x G).1 h2))⟩
      · have hBG : ¬ F.pred x G := fun h =>
          hcond (Bool.or_eq_true_iff.2 (Or.inl ((F.predCheck_eq x G).2 h)))
        have htop : G ≠ ⊤ := fun h =>
          hcond (Bool.or_eq_true_iff.2 (Or.inr ((F.isTopCheck_eq x G).2 h)))
        obtain ⟨i, hi, hHelpful, hstepEq⟩ := F.helpfulStep_spec x G hBG htop
        refine ⟨(F.poset x).advance G i hi, hstepEq, ?_, ?_⟩
        · intro hdet
          obtain ⟨H, hGH, hcoord, hBH⟩ := hHelpful (hext hdet)
          exact ⟨H, (F.poset x).advance_le_of_le_of_lt hi hGH.le hcoord, hBH⟩
        · rcases hprog with h1 | h2 | hk
          · exact absurd h1 hBG
          · exact absurd h2 htop
          · right; right
            have hlt := (F.poset x).level_lt_level ((F.poset x).lt_advance G i hi)
            omega)
    hsize
    (fun x _ v _ hinv => by
      rcases hinv with ⟨G, rfl, -, -⟩
      have hbound : ∀ a ∈ (List.ofFn fun i => (F.poset x).coord G i), a ≤ F.maxSteps x := by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        have h1 : (F.poset x).coord G i ≤ (F.poset x).level G := by
          rw [← (F.poset x).sum_coord_eq_level]
          exact Finset.single_le_sum (f := fun j => (F.poset x).coord G j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact h1.trans (((F.poset x).level_le_posetCard G).trans (F.posetCard_le x))
      have hlen := length_encList_nat_le_of_all_le hbound
      simpa [size, List.length_ofFn] using hlen)
  let decider : I → Bool := fun x => F.predCheck (x, (step x)^[F.maxSteps x] (F.initState x))
  have hdec : ComputableInPolyTime decider enc encBool :=
    F.predCheck_polyTime.comp (ComputableInPolyTime.id'.prod hiter.1)
  refine mem_P.2 ⟨decider, hdec, fun x => ?_⟩
  obtain ⟨G, hGeq, hext, hprog⟩ := hiter.2 x
  dsimp only [decider, id] at hGeq ⊢
  rw [hGeq, F.predCheck_eq x G]
  constructor
  · intro hdet
    rcases hprog with hBG | htop | hlev
    · exact hBG
    · obtain ⟨H, hGH, hBH⟩ := hext hdet
      have hHtop : H = ⊤ := le_antisymm le_top (htop ▸ hGH)
      exact (htop.trans hHtop.symm) ▸ hBH
    · have htop : G = ⊤ :=
        (F.poset x).eq_top_of_level_eq_posetCard
          (le_antisymm ((F.poset x).level_le_posetCard G) ((F.posetCard_le x).trans hlev))
      obtain ⟨H, hGH, hBH⟩ := hext hdet
      have hHtop : H = ⊤ := le_antisymm le_top (htop ▸ hGH)
      exact (htop.trans hHtop.symm) ▸ hBH
  · intro hBG
    exact ⟨G, hBG⟩

end PolyTimeHelpfulFamily

/-! ## Theorem 3: No Helpful Property for NP-Complete Predicates Unless P = NP -/

/-- **Theorem (`main.tex:592-600`, Vertex Cover form)**: If `VertexCover` admits a polynomial-time
helpful property, then `P = NP` for every encoding of instances. -/
theorem P_eq_NP_of_polyTimeHelpful_vertexCover
    (F : PolyTimeHelpfulFamily VertexCoverInstance encVertexCoverInstance)
    (hF : F.DetectProblem = VertexCover) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  VertexCover_npComplete.P_eq_NP_of_mem_P (hF ▸ F.detectProblem_mem_P) enc

/-- **Theorem (`main.tex:592-600`, Level-`k` Conjunctive form)**: If `LevelConjunctive` admits a
polynomial-time helpful property, then `P = NP` for every encoding of instances. -/
theorem P_eq_NP_of_polyTimeHelpful_levelConjunctive
    (F : PolyTimeHelpfulFamily LevelConjunctiveInstance encLevelConjunctiveInstance)
    (hF : F.DetectProblem = LevelConjunctive) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  LevelConjunctive_npComplete.P_eq_NP_of_mem_P (hF ▸ F.detectProblem_mem_P) enc

/-! ## Section 4 Examples 1, 2, 3 (`main.tex:537-581`) -/

private theorem boolLattice_not_mem_nonempty {m : ℕ} (I : (ChainPoset.boolLattice m).Ideal)
    (hneTop : I ≠ ⊤) :
    (Finset.univ.filter fun i => i ∉ ChainPoset.boolLatticeEquivFinset m I).Nonempty := by
  obtain ⟨i, hi⟩ := (ChainPoset.boolLattice m).ne_top_iff_exists_coord_lt.1 hneTop
  refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  rw [ChainPoset.mem_boolLatticeEquivFinset_iff]
  have h1 := ChainPoset.boolLattice_chainLen m i
  omega

private theorem boolLattice_coord_lt_of_not_mem {m : ℕ} (I : (ChainPoset.boolLattice m).Ideal)
    {i : Fin m} (hi : i ∉ ChainPoset.boolLatticeEquivFinset m I) :
    (ChainPoset.boolLattice m).coord I i < (ChainPoset.boolLattice m).chainLen i := by
  rw [ChainPoset.mem_boolLatticeEquivFinset_iff] at hi
  have hle := (ChainPoset.boolLattice m).coord_le_chainLen I i
  have h1 := ChainPoset.boolLattice_chainLen m i
  omega

section BipartiteMatchingExample

variable {m r : ℕ} (G : Fin m × Fin r → Bool)

private def bipNeighborhood (S : Finset (Fin m)) : Finset (Fin r) :=
  S.biUnion fun u => Finset.univ.filter fun v => G (u, v) = true

private theorem isMatchableLeft_iff_hall (S : Finset (Fin m)) :
    IsMatchableLeft G S ↔ ∀ A ⊆ S, A.card ≤ (bipNeighborhood G A).card := by
  have hhall :
      (∀ A ⊆ S, A.card ≤ (bipNeighborhood G A).card) ↔
      ∃ f : S → Fin r, Function.Injective f ∧ ∀ x : S, G (x.1, f x) = true := by
    have hsub :
        (∀ A ⊆ S, A.card ≤ (bipNeighborhood G A).card) ↔
        ∀ s : Finset S, s.card ≤ (s.biUnion fun u : S =>
          Finset.univ.filter fun v => G (u.1, v) = true).card := by
      constructor
      · intro h s
        have hmap := h (s.image Subtype.val) (by
          intro u hu
          obtain ⟨⟨u', hu'⟩, -, rfl⟩ := Finset.mem_image.1 hu
          exact hu')
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hmap
        unfold bipNeighborhood at hmap
        have heq : (s.image Subtype.val).biUnion
            (fun u => Finset.univ.filter fun v => G (u, v) = true) =
            s.biUnion (fun u => Finset.univ.filter fun v => G (u.1, v) = true) := by
          ext v; simp
        rwa [heq] at hmap
      · intro h A hAS
        let s : Finset S := S.attach.filter fun u => u.1 ∈ A
        have hs_img : s.image Subtype.val = A := by
          ext u
          simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
          exact ⟨fun ⟨a, ha, heq⟩ => heq ▸ ha, fun hu => ⟨⟨u, hAS hu⟩, hu, rfl⟩⟩
        have hs := h s
        rw [← hs_img, Finset.card_image_of_injective _ Subtype.val_injective]
        unfold bipNeighborhood
        have heq : (s.image Subtype.val).biUnion
            (fun u => Finset.univ.filter fun v => G (u, v) = true) =
            s.biUnion (fun u => Finset.univ.filter fun v => G (u.1, v) = true) := by
          ext v; simp
        rwa [heq]
    rw [hsub, Finset.all_card_le_biUnion_card_iff_existsInjective']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hhall]
  constructor
  · rintro ⟨M, hM, rfl⟩
    have hex : ∀ u : M.image Prod.fst, ∃ v : Fin r, (u.1, v) ∈ M := by
      rintro ⟨u, hu⟩
      obtain ⟨⟨u', v⟩, huv, hu'⟩ := Finset.mem_image.1 hu
      exact ⟨v, show (u, v) ∈ M from hu' ▸ huv⟩
    choose f hf using hex
    refine ⟨f, ?_, fun u => hM.1 (u.1, f u) (hf u)⟩
    intro u₁ u₂ heq
    apply Subtype.ext
    exact hM.2.2 u₁.1 u₂.1 (f u₁) (hf u₁) (heq ▸ hf u₂)
  · rintro ⟨f, hinj, hmem⟩
    let M : Finset (Fin m × Fin r) := S.attach.image fun u => (u.1, f u)
    refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 he
      exact hmem u
    · intro u v₁ v₂ h₁ h₂
      obtain ⟨u₁, -, heq₁⟩ := Finset.mem_image.1 h₁
      obtain ⟨u₂, -, heq₂⟩ := Finset.mem_image.1 h₂
      have hu : u₁ = u₂ := Subtype.ext ((Prod.mk.inj heq₁).1.trans (Prod.mk.inj heq₂).1.symm)
      subst hu
      exact (Prod.mk.inj heq₁).2.symm.trans (Prod.mk.inj heq₂).2
    · intro u₁ u₂ v h₁ h₂
      obtain ⟨a₁, -, heq₁⟩ := Finset.mem_image.1 h₁
      obtain ⟨a₂, -, heq₂⟩ := Finset.mem_image.1 h₂
      have hfa : f a₁ = f a₂ := (Prod.mk.inj heq₁).2.trans (Prod.mk.inj heq₂).2.symm
      have ha : a₁ = a₂ := hinj hfa
      subst ha
      exact (Prod.mk.inj heq₁).1.symm.trans (Prod.mk.inj heq₂).1
    · ext u
      simp only [M, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact a.2
      · intro hu
        exact ⟨(u, f ⟨u, hu⟩), ⟨⟨u, hu⟩, rfl⟩, rfl⟩

/-- **Transversal Matroid Augmentation Property for Bipartite Matchings**: if `V` and `W` are
matchable left-subsets with `|V| < |W|`, then there exists `u ∈ W \ V` such that `insert u V` is
matchable. Proved cleanly via Hall's Marriage Theorem and submodularity of tight sets. -/
theorem exists_insert_isMatchableLeft_of_card_lt {V W : Finset (Fin m)}
    (hV : IsMatchableLeft G V) (hW : IsMatchableLeft G W) (hlt : V.card < W.card) :
    ∃ u ∈ W \ V, IsMatchableLeft G (insert u V) := by
  classical
  have hHallV := (isMatchableLeft_iff_hall G V).1 hV
  have hHallW := (isMatchableLeft_iff_hall G W).1 hW
  by_contra hnone
  push Not at hnone
  have hbad : ∀ u ∈ W \ V, ∃ B ⊆ V, (bipNeighborhood G B).card = B.card ∧
      bipNeighborhood G {u} ⊆ bipNeighborhood G B := by
    intro u hu
    have hnot := hnone u hu
    rw [isMatchableLeft_iff_hall] at hnot
    push Not at hnot
    obtain ⟨A, hAsub, hAcard⟩ := hnot
    set B := A.erase u
    have hBV : B ⊆ V := by
      intro x hx
      have hxA := Finset.mem_of_mem_erase hx
      have hne := Finset.ne_of_mem_erase hx
      exact (Finset.mem_insert.1 (hAsub hxA)).resolve_left hne
    have hBcard : B.card ≤ (bipNeighborhood G B).card := hHallV B hBV
    have hNB_sub_NA : bipNeighborhood G B ⊆ bipNeighborhood G A :=
      Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset u A)
    have hNB_le_NA : (bipNeighborhood G B).card ≤ (bipNeighborhood G A).card :=
      Finset.card_le_card hNB_sub_NA
    have huA : u ∈ A := by
      by_contra huA
      have hAB : B = A := Finset.erase_eq_of_notMem huA
      rw [hAB] at hBcard
      omega
    have hcard_eq : A.card = B.card + 1 := (Finset.card_erase_add_one huA).symm
    have hNB_eq_card : (bipNeighborhood G B).card = B.card := by omega
    have hNA_eq_NB : bipNeighborhood G B = bipNeighborhood G A :=
      Finset.eq_of_subset_of_card_le hNB_sub_NA (by omega)
    refine ⟨B, hBV, hNB_eq_card, ?_⟩
    rw [hNA_eq_NB]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.singleton_subset_iff.2 huA)
  -- Submodularity: tight subsets of V are closed under union.
  have htight_union : ∀ X Y : Finset (Fin m),
      X ⊆ V → (bipNeighborhood G X).card = X.card →
      Y ⊆ V → (bipNeighborhood G Y).card = Y.card →
      X ∪ Y ⊆ V ∧ (bipNeighborhood G (X ∪ Y)).card = (X ∪ Y).card := by
    intro X Y hXV hX hYV hY
    have hXYV : X ∪ Y ⊆ V := Finset.union_subset hXV hYV
    have hXiV : X ∩ Y ⊆ V := Finset.inter_subset_left.trans hXV
    have hNu : bipNeighborhood G (X ∪ Y) = bipNeighborhood G X ∪ bipNeighborhood G Y := by
      unfold bipNeighborhood
      exact Finset.union_biUnion
    have hNi : bipNeighborhood G (X ∩ Y) ⊆ bipNeighborhood G X ∩ bipNeighborhood G Y := by
      intro v hv
      simp only [bipNeighborhood, Finset.mem_biUnion, Finset.mem_inter] at hv ⊢
      obtain ⟨a, ⟨haX, haY⟩, hav⟩ := hv
      exact ⟨⟨a, haX, hav⟩, ⟨a, haY, hav⟩⟩
    have h1 := Finset.card_union_add_card_inter (bipNeighborhood G X) (bipNeighborhood G Y)
    have h2 := Finset.card_union_add_card_inter X Y
    have h3 : (bipNeighborhood G (X ∩ Y)).card ≤ (bipNeighborhood G X ∩ bipNeighborhood G Y).card :=
      Finset.card_le_card hNi
    have h4 := hHallV (X ∩ Y) hXiV
    have h5 := hHallV (X ∪ Y) hXYV
    rw [hNu] at h5 ⊢
    exact ⟨hXYV, by omega⟩
  -- Inductively combine tight sets B_u over all u ∈ W \ V.
  have hexT : ∀ S : Finset (Fin m), S ⊆ W \ V →
      ∃ T ⊆ V, (bipNeighborhood G T).card = T.card ∧
        ∀ u ∈ S, bipNeighborhood G {u} ⊆ bipNeighborhood G T := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, Finset.empty_subset V, by simp [bipNeighborhood], by simp⟩
    | @insert a S ha ih =>
      intro hsub
      obtain ⟨T, hTV, hTcard, hTS⟩ := ih (Finset.subset_insert a S |>.trans hsub)
      obtain ⟨B, hBV, hBcard, hBa⟩ := hbad a (hsub (Finset.mem_insert_self a S))
      obtain ⟨hUTV, hUTcard⟩ := htight_union B T hBV hBcard hTV hTcard
      refine ⟨B ∪ T, hUTV, hUTcard, fun u hu => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | huS
      · exact hBa.trans (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left)
      · exact (hTS u huS).trans
          (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_right)
  obtain ⟨T, hTV, hTcard, hTcov⟩ := hexT (W \ V) (Subset.refl _)
  let Q : Finset (Fin m) := (W \ V) ∪ (T ∩ W)
  have hQW : Q ⊆ W := Finset.union_subset Finset.sdiff_subset Finset.inter_subset_right
  have hNQ_sub : bipNeighborhood G Q ⊆ bipNeighborhood G T := by
    intro v hv
    simp only [Q, bipNeighborhood, Finset.mem_biUnion, Finset.mem_union, Finset.mem_inter] at hv
    obtain ⟨u, hu | ⟨huT, -⟩, huv⟩ := hv
    · exact hTcov u hu (by simp [bipNeighborhood, huv])
    · exact Finset.mem_biUnion.2 ⟨u, huT, huv⟩
  have hdisj : Disjoint (W \ V) (T ∩ W) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_sdiff.1 hu1).2 (hTV (Finset.mem_inter.1 hu2).1)
  have hQcard : Q.card = (W \ V).card + (T ∩ W).card := Finset.card_union_of_disjoint hdisj
  have hTW_sdiff : (T \ W).card ≤ (V \ W).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hTV (Subset.refl W))
  have hW_split : W.card = (W \ V).card + (W ∩ V).card :=
    (Finset.card_sdiff_add_card_inter W V).symm
  have hV_split : V.card = (V \ W).card + (V ∩ W).card :=
    (Finset.card_sdiff_add_card_inter V W).symm
  have hinter_comm : (W ∩ V).card = (V ∩ W).card := by rw [Finset.inter_comm]
  have hT_split : T.card = (T \ W).card + (T ∩ W).card :=
    (Finset.card_sdiff_add_card_inter T W).symm
  have hHallQ := hHallW Q hQW
  have hNQ_le := Finset.card_le_card hNQ_sub
  omega

/-- **Section 4, Example 1 (`main.tex:537-559`)**: Maximum-cardinality bipartite matching satisfies
the helpful property: from any non-maximum matchable set `V ⊆ L`, every vertex `i ∉ V` such that
`insert i V` is matchable is helpful (extends to a maximum-cardinality matchable set). -/
theorem hasHelpfulProperty_maxMatchableLeft :
    ∃ A : (ChainPoset.boolLattice m).Ideal → Finset (Fin m),
      HasHelpfulProperty (ChainPoset.boolLattice m) (maxMatchableLeftPred G) A := by
  classical
  let e := ChainPoset.boolLatticeEquivFinset m
  -- Any matchable set `V` extends to a maximum-size matchable set `H ⊇ V`.
  have hextend : ∀ V : Finset (Fin m), IsMatchableLeft G V →
      ∃ H : Finset (Fin m), V ⊆ H ∧ IsMatchableLeft G H ∧
        ∀ W : Finset (Fin m), IsMatchableLeft G W → W.card ≤ H.card := by
    intro V hV
    have hrec : ∀ k : ℕ, ∀ V : Finset (Fin m), m - V.card ≤ k → IsMatchableLeft G V →
        ∃ H : Finset (Fin m), V ⊆ H ∧ IsMatchableLeft G H ∧
          ∀ W : Finset (Fin m), IsMatchableLeft G W → W.card ≤ H.card := by
      intro k
      induction k with
      | zero =>
        intro V hk hV
        refine ⟨V, Subset.refl V, hV, fun W _ => ?_⟩
        have hWle : W.card ≤ m := by simpa using Finset.card_le_univ W
        omega
      | succ k ih =>
        intro V hk hV
        by_cases hmax : ∀ W : Finset (Fin m), IsMatchableLeft G W → W.card ≤ V.card
        · exact ⟨V, Subset.refl V, hV, hmax⟩
        · push Not at hmax
          obtain ⟨W, hW, hlt⟩ := hmax
          obtain ⟨u, hu, hins⟩ := exists_insert_isMatchableLeft_of_card_lt G hV hW hlt
          have huV : u ∉ V := (Finset.mem_sdiff.1 hu).2
          have hcard : (insert u V).card = V.card + 1 := Finset.card_insert_of_notMem huV
          obtain ⟨H, hsub, hH, hHmax⟩ := ih (insert u V) (by omega) hins
          exact ⟨H, (Finset.subset_insert u V).trans hsub, hH, hHmax⟩
    exact hrec m V (by omega) hV
  let A : (ChainPoset.boolLattice m).Ideal → Finset (Fin m) := fun I =>
    let V := e I
    let cand := Finset.univ.filter fun i => i ∉ V ∧ IsMatchableLeft G (insert i V)
    if cand.Nonempty then cand else Finset.univ.filter fun i => i ∉ V
  refine ⟨A, fun I hnotB hneTop => ?_⟩
  have hcomp_ne := boolLattice_not_mem_nonempty I hneTop
  have hadv : ∀ i, i ∉ e I → (ChainPoset.boolLattice m).coord I i <
      (ChainPoset.boolLattice m).chainLen i := fun _ hi => boolLattice_coord_lt_of_not_mem I hi
  dsimp only [A]
  split_ifs with hcand
  · refine ⟨hcand, fun i hi => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨hadv i hi.1, fun _ => ?_⟩
    obtain ⟨H, hsub, hHm, hHmax⟩ := hextend (insert i (e I)) hi.2
    refine ⟨e.symm H, ?_, ?_, ?_⟩
    · have hle : I ≤ e.symm H := by
        rw [← e.le_iff_le, OrderIso.apply_symm_apply]
        exact (Finset.subset_insert i (e I)).trans hsub
      exact lt_of_le_of_ne hle fun heq => by
        have hiH : i ∈ H := hsub (Finset.mem_insert_self i _)
        have : e I = H := by rw [heq, OrderIso.apply_symm_apply]
        exact hi.1 (this ▸ hiH)
    · have hI0 : (ChainPoset.boolLattice m).coord I i = 0 := by
        have h1 := hadv i hi.1
        have hlen := ChainPoset.boolLattice_chainLen m i
        omega
      have hH1 : (ChainPoset.boolLattice m).coord (e.symm H) i = 1 := by
        rw [← ChainPoset.mem_boolLatticeEquivFinset_iff, OrderIso.apply_symm_apply]
        exact hsub (Finset.mem_insert_self i _)
      omega
    · rw [maxMatchableLeftPred_iff]
      simpa [e] using ⟨hHm, hHmax⟩
  · refine ⟨hcomp_ne, fun i hi => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨hadv i hi, fun ⟨H, hIH, hBH⟩ => ?_⟩
    -- If `H ≥ I` satisfies `B`, then `e I ⊆ e H` is matchable and strictly smaller than `e H`.
    have hsub : e I ⊆ e H := e.monotone hIH
    have hImatch : IsMatchableLeft G (e I) := by
      obtain ⟨M, hM, hMeq⟩ := hBH.1
      refine ⟨M.filter fun p => p.1 ∈ e I,
        ⟨fun p hp => hM.1 p (Finset.mem_filter.1 hp).1,
         fun u v₁ v₂ h₁ h₂ => hM.2.1 u v₁ v₂ (Finset.mem_filter.1 h₁).1 (Finset.mem_filter.1 h₂).1,
         fun u₁ u₂ v h₁ h₂ => hM.2.2 u₁ u₂ v (Finset.mem_filter.1 h₁).1 (Finset.mem_filter.1 h₂).1⟩,
        ?_⟩
      ext u
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨u', v⟩, ⟨-, hu'⟩, rfl⟩; exact hu'
      · intro hu
        have huH : u ∈ M.image Prod.fst := hMeq.symm ▸ hsub hu
        obtain ⟨⟨u', v⟩, huv, rfl⟩ := Finset.mem_image.1 huH
        exact ⟨(u', v), ⟨huv, hu⟩, rfl⟩
    have hlt_card : (e I).card < (e H).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩)
      exact hnotB ((e.injective heq) ▸ hBH)
    obtain ⟨u, hu, hins⟩ := exists_insert_isMatchableLeft_of_card_lt G hImatch hBH.1 hlt_card
    exact absurd ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hu).2, hins⟩⟩ hcand

end BipartiteMatchingExample

section SpanningTreeExample

/-- **Section 4, Example 2 (`main.tex:561-571`)**: Spanning trees of a finite graph satisfy the
helpful property: whenever `S` is a proper subset of a spanning tree, any edge `e ∉ S` not forming
a cycle with `S` (`(edgeSubgraph edge (insert e S)).IsAcyclic`) extends to a spanning tree. -/
theorem hasHelpfulProperty_spanningTree {V : Type*} {m : ℕ}
    (edge : Fin m → Sym2 V) :
    ∃ A : (ChainPoset.boolLattice m).Ideal → Finset (Fin m),
      HasHelpfulProperty (ChainPoset.boolLattice m) (spanningTreePred edge) A := by
  classical
  let eIso := ChainPoset.boolLatticeEquivFinset m
  let Gfull : SimpleGraph V := edgeSubgraph edge Finset.univ
  have hedge_le : ∀ S : Finset (Fin m), edgeSubgraph edge S ≤ Gfull := fun S =>
    edgeSubgraph_mono edge (Finset.subset_univ S)
  -- Every maximal acyclic subgraph of a connected graph is a spanning tree.
  have hmax_isTree : ∀ {H : SimpleGraph V}, Gfull.Connected →
      Maximal (fun K => K ≤ Gfull ∧ K.IsAcyclic) H → H.IsTree := by
    intro H hconn hmax
    have : Nonempty V := hconn.nonempty
    refine ⟨?_, hmax.1.2⟩
    refine ⟨fun u v => ?_⟩
    have hreach : Gfull.Reachable u v := hconn u v
    induction hreach with
    | _ =>
      rename_i p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        by_cases hH : H.Reachable a b
        · exact hH
        · -- Adding edge `{a, b}` keeps `H` acyclic, contradicting maximality.
          let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
          have hH'_le : H' ≤ Gfull := by
            refine sup_le hmax.1.1 ?_
            intro x y hxy
            rw [SimpleGraph.fromEdgeSet_adj] at hxy
            rcases hxy with ⟨hmem, _⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact hab.symm
          have hbridge_ab : H'.IsBridge s(a, b) := by
            rw [SimpleGraph.isBridge_iff]
            intro hreach_del
            apply hH
            refine hreach_del.mono fun u' v' huv' => ?_
            rcases huv' with ⟨hH' | h1, hne_ab⟩
            · exact hH'
            · exact absurd h1 hne_ab
          have hH'_acyc : H'.IsAcyclic := by
            rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
            intro f hf
            have hmem' : f ∈ H.edgeSet ∨ f = s(a, b) := by
              rw [SimpleGraph.edgeSet_sup] at hf
              rcases hf with hfH | hf1
              · exact Or.inl hfH
              · rw [SimpleGraph.edgeSet_fromEdgeSet] at hf1
                exact Or.inr (Set.mem_singleton_iff.1 hf1.1)
            rcases hmem' with hfH | rfl
            · rw [SimpleGraph.isBridge_iff_forall_cycle_notMem hf]
              induction f using Sym2.ind with
              | _ x y =>
                intro u₀ p hp hmem_p
                by_cases hab_p : s(a, b) ∈ p.edges
                · exact hbridge_ab.notMem_edges_of_isCycle hp hab_p
                · have hHwalk : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
                    intro e he
                    have he' := p.edges_subset_edgeSet he
                    rw [SimpleGraph.edgeSet_sup] at he'
                    rcases he' with heH | he1
                    · exact heH
                    · rw [SimpleGraph.edgeSet_fromEdgeSet] at he1
                      exact absurd (Set.mem_singleton_iff.1 he1.1) (fun h => hab_p (h ▸ he))
                  let q : H.Walk u₀ u₀ := p.transfer H (fun e he => hHwalk e he)
                  have hqcyc : q.IsCycle := by simpa [q] using hp
                  have hqmem : s(x, y) ∈ q.edges := by simpa [q] using hmem_p
                  have hbr : H.IsBridge s(x, y) :=
                    SimpleGraph.isAcyclic_iff_forall_isBridge.1 hmax.1.2 hfH
                  exact hbr.notMem_edges_of_isCycle hqcyc hqmem
            · exact hbridge_ab
          have hH'_le_H : H' ≤ H := hmax.2 ⟨hH'_le, hH'_acyc⟩ le_sup_left
          have hadj_H : H.Adj a b :=
            hH'_le_H (Or.inr (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨rfl, hab.ne⟩))
          exact hadj_H.reachable
  -- Extend any acyclic edge set `S` (when `Gfull` is connected) to a spanning tree `T ⊇ S`.
  have hextend : ∀ S : Finset (Fin m), Gfull.Connected → (edgeSubgraph edge S).IsAcyclic →
      ∃ T : Finset (Fin m), S ⊆ T ∧ (edgeSubgraph edge T).IsTree := by
    intro S hconn hacyc
    obtain ⟨H', hSH', hmax⟩ := SimpleGraph.exists_maximal_isAcyclic_of_le_isAcyclic
      (hedge_le S) hacyc
    have htree : H'.IsTree := hmax_isTree hconn hmax
    let T : Finset (Fin m) := S ∪ Finset.univ.filter fun i => edge i ∈ H'.edgeSet
    have hTeq : edgeSubgraph edge T = H' := by
      ext u v
      rw [edgeSubgraph_adj]
      constructor
      · rintro ⟨⟨i, hiT, heq⟩, hne⟩
        rcases Finset.mem_union.1 hiT with hiS | hiH
        · apply hSH'
          rw [edgeSubgraph_adj]
          exact ⟨⟨i, hiS, heq⟩, hne⟩
        · exact (SimpleGraph.mem_edgeSet H').1 (heq ▸ (Finset.mem_filter.1 hiH).2)
      · intro huv
        have huvG : (edgeSubgraph edge Finset.univ).Adj u v := hmax.1.1 huv
        rw [edgeSubgraph_adj] at huvG
        obtain ⟨⟨i, -, heq⟩, hne⟩ := huvG
        refine ⟨⟨i, Finset.mem_union.2 (Or.inr
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq ▸ huv⟩)), heq⟩, hne⟩
    exact ⟨T, Finset.subset_union_left, hTeq ▸ htree⟩
  let A : (ChainPoset.boolLattice m).Ideal → Finset (Fin m) := fun I =>
    let S := eIso I
    let cand := Finset.univ.filter fun i => i ∉ S ∧ (edgeSubgraph edge (insert i S)).IsAcyclic
    if cand.Nonempty then cand else Finset.univ.filter fun i => i ∉ S
  refine ⟨A, fun I hnotB hneTop => ?_⟩
  have hcomp_ne := boolLattice_not_mem_nonempty I hneTop
  have hadv : ∀ i, i ∉ eIso I → (ChainPoset.boolLattice m).coord I i <
      (ChainPoset.boolLattice m).chainLen i := fun _ hi => boolLattice_coord_lt_of_not_mem I hi
  dsimp only [A]
  split_ifs with hcand
  · refine ⟨hcand, fun i hi => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨hadv i hi.1, fun ⟨H, _, hBH⟩ => ?_⟩
    have hconn : Gfull.Connected := hBH.connected.mono (hedge_le (eIso H))
    obtain ⟨T, hsub, hTtree⟩ := hextend (insert i (eIso I)) hconn hi.2
    refine ⟨eIso.symm T, ?_, ?_, ?_⟩
    · have hle : I ≤ eIso.symm T := by
        rw [← eIso.le_iff_le, OrderIso.apply_symm_apply]
        exact (Finset.subset_insert i (eIso I)).trans hsub
      exact lt_of_le_of_ne hle fun heq =>
        hi.1 ((by rw [heq, OrderIso.apply_symm_apply] : eIso I = T) ▸
          hsub (Finset.mem_insert_self i _))
    · have hI0 : (ChainPoset.boolLattice m).coord I i = 0 := by
        have h1 := hadv i hi.1
        have hlen := ChainPoset.boolLattice_chainLen m i
        omega
      have hT1 : (ChainPoset.boolLattice m).coord (eIso.symm T) i = 1 := by
        rw [← ChainPoset.mem_boolLatticeEquivFinset_iff, OrderIso.apply_symm_apply]
        exact hsub (Finset.mem_insert_self i _)
      omega
    · rw [spanningTreePred_iff]
      simpa [eIso] using hTtree
  · refine ⟨hcomp_ne, fun i hi => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨hadv i hi, fun ⟨H, hIH, hBH⟩ => ?_⟩
    have hsub : eIso I ⊆ eIso H := eIso.monotone hIH
    have hssub : eIso I ⊂ eIso H := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq =>
      hnotB ((eIso.injective heq) ▸ hBH)⟩
    obtain ⟨j, hjH, hjI⟩ := Finset.exists_of_ssubset hssub
    have hleH : edgeSubgraph edge (insert j (eIso I)) ≤ edgeSubgraph edge (eIso H) :=
      edgeSubgraph_mono edge (Finset.insert_subset_iff.2 ⟨hjH, hsub⟩)
    have hacyc : (edgeSubgraph edge (insert j (eIso I))).IsAcyclic := hBH.isAcyclic.anti hleH
    exact absurd ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjI, hacyc⟩⟩ hcand

end SpanningTreeExample

section VectorBasisExample

/-- **Section 4, Example 3 (`main.tex:573-581`)**: Basis-set-of-vectors predicate on a finite
family of vectors `v : Fin m → V` over a division ring `K`: `S ⊆ Fin m` is linearly independent
and maximal with respect to linear independence inside `Fin m`. -/
def vectorBasisPred (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {m : ℕ} (v : Fin m → V) : (ChainPoset.boolLattice m).Ideal → Prop :=
  fun I =>
    let S := ChainPoset.boolLatticeEquivFinset m I
    LinearIndepOn K v (S : Set (Fin m)) ∧
    ∀ i : Fin m, i ∉ S → ¬ LinearIndepOn K v ((insert i S : Finset (Fin m)) : Set (Fin m))

/-- A subset `S ⊆ Fin m` satisfies `vectorBasisPred` iff it is linearly independent and spans
all vectors `{v i | i : Fin m}`. -/
theorem vectorBasisPred_iff_span (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {m : ℕ} (v : Fin m → V) (I : (ChainPoset.boolLattice m).Ideal) :
    vectorBasisPred K v I ↔
      LinearIndepOn K v (ChainPoset.boolLatticeEquivFinset m I : Set (Fin m)) ∧
      Set.range v ⊆
        Submodule.span K (v '' (ChainPoset.boolLatticeEquivFinset m I : Set (Fin m))) := by
  let S := ChainPoset.boolLatticeEquivFinset m I
  constructor
  · rintro ⟨hind, hmax⟩
    refine ⟨hind, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ S
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
    · by_contra hnot
      have hins : LinearIndepOn K v ((insert i S : Finset (Fin m)) : Set (Fin m)) := by
        rw [Finset.coe_insert]
        exact linearIndepOn_insert (by simpa using hi) |>.2 ⟨hind, hnot⟩
      exact hmax i hi hins
  · rintro ⟨hind, hspan⟩
    refine ⟨hind, fun i hi hins => ?_⟩
    rw [Finset.coe_insert] at hins
    have hnot : v i ∉ Submodule.span K (v '' (S : Set (Fin m))) :=
      (linearIndepOn_insert (by simpa using hi) |>.1 hins).2
    exact hnot (hspan ⟨i, rfl⟩)

/-- All maximal linearly independent subsets of `v : Fin m → V` have the same size (namely the
dimension of `Submodule.span K (Set.range v)`), so `vectorBasisPred` is equilevel. -/
theorem isEquilevel_vectorBasis (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {m : ℕ} (v : Fin m → V) :
    IsEquilevel (ChainPoset.boolLattice m) (vectorBasisPred K v) := by
  intro I J hI hJ
  rw [ChainPoset.level_boolLattice_eq_card, ChainPoset.level_boolLattice_eq_card]
  obtain ⟨hindI, hspanI⟩ := (vectorBasisPred_iff_span K v I).1 hI
  obtain ⟨hindJ, hspanJ⟩ := (vectorBasisPred_iff_span K v J).1 hJ
  let M := Submodule.span K (Set.range v)
  have hspanEqI :
      Submodule.span K (v '' (ChainPoset.boolLatticeEquivFinset m I : Set (Fin m))) = M :=
    le_antisymm (Submodule.span_mono (Set.image_subset_range v _)) (Submodule.span_le.2 hspanI)
  have hspanEqJ :
      Submodule.span K (v '' (ChainPoset.boolLatticeEquivFinset m J : Set (Fin m))) = M :=
    le_antisymm (Submodule.span_mono (Set.image_subset_range v _)) (Submodule.span_le.2 hspanJ)
  have hmemTop : ∀ S : Finset (Fin m),
      Submodule.span K (v '' (S : Set (Fin m))) = M →
      ⊤ ≤ Submodule.span K (Set.range fun i : S =>
        (⟨v i.1, Submodule.subset_span ⟨i.1, rfl⟩⟩ : M)) := by
    intro S hS ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.map M.subtype
        (Submodule.span K (Set.range fun i : S =>
          (⟨v i.1, Submodule.subset_span ⟨i.1, rfl⟩⟩ : M))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      have hrange : Set.range (M.subtype ∘ fun i : S =>
          (⟨v i.1, Submodule.subset_span ⟨i.1, rfl⟩⟩ : M)) = v '' (S : Set (Fin m)) := by
        ext y
        simp [Set.mem_image]
      rw [hrange, hS]
      exact hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hx'
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hy_eq ▸ hy
  let bI : Module.Basis (ChainPoset.boolLatticeEquivFinset m I) K M :=
    Module.Basis.mk
      (v := fun i => ⟨v i.1, Submodule.subset_span ⟨i.1, rfl⟩⟩)
      (LinearIndependent.of_comp M.subtype hindI)
      (hmemTop _ hspanEqI)
  let bJ : Module.Basis (ChainPoset.boolLatticeEquivFinset m J) K M :=
    Module.Basis.mk
      (v := fun i => ⟨v i.1, Submodule.subset_span ⟨i.1, rfl⟩⟩)
      (LinearIndependent.of_comp M.subtype hindJ)
      (hmemTop _ hspanEqJ)
  have h1 := Module.finrank_eq_card_basis bI
  have h2 := Module.finrank_eq_card_basis bJ
  simp only [Fintype.card_coe] at h1 h2
  exact h1.symm.trans h2

/-- **Section 4, Example 3 (`main.tex:573-581`)**: Computing a basis of a finite set of vectors
satisfies the helpful property: any vector `v i` linearly independent from `G` extends to a basis.
-/
theorem hasHelpfulProperty_vectorBasis (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {m : ℕ} (v : Fin m → V) :
    ∃ A : (ChainPoset.boolLattice m).Ideal → Finset (Fin m),
      HasHelpfulProperty (ChainPoset.boolLattice m) (vectorBasisPred K v) A := by
  classical
  let eIso := ChainPoset.boolLatticeEquivFinset m
  let A : (ChainPoset.boolLattice m).Ideal → Finset (Fin m) := fun I =>
    let S := eIso I
    let cand := Finset.univ.filter fun i =>
      i ∉ S ∧ LinearIndepOn K v ((insert i S : Finset (Fin m)) : Set (Fin m))
    if cand.Nonempty then cand else Finset.univ.filter fun i => i ∉ S
  refine ⟨A, fun I hnotB hneTop => ?_⟩
  have hcomp_ne := boolLattice_not_mem_nonempty I hneTop
  have hadv : ∀ i, i ∉ eIso I → (ChainPoset.boolLattice m).coord I i <
      (ChainPoset.boolLattice m).chainLen i := fun _ hi => boolLattice_coord_lt_of_not_mem I hi
  dsimp only [A]
  split_ifs with hcand
  · refine ⟨hcand, fun i hi => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨hadv i hi.1, fun _ => ?_⟩
    obtain ⟨b, -, hsub, hspan, hind⟩ := exists_linearIndepOn_extension hi.2 (Set.subset_univ _)
    let Bfin : Finset (Fin m) := b.toFinset
    have hBcoe : (Bfin : Set (Fin m)) = b := Set.coe_toFinset b
    refine ⟨eIso.symm Bfin, ?_, ?_, ?_⟩
    · have hle : I ≤ eIso.symm Bfin := by
        rw [← eIso.le_iff_le, OrderIso.apply_symm_apply]
        intro x hx
        exact (Set.mem_toFinset).2 (hsub (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx)))
      exact lt_of_le_of_ne hle fun heq =>
        hi.1 ((by rw [heq, OrderIso.apply_symm_apply] : eIso I = Bfin) ▸
          (Set.mem_toFinset.2 (hsub (Finset.mem_coe.2 (Finset.mem_insert_self i _)))))
    · have hI0 : (ChainPoset.boolLattice m).coord I i = 0 := by
        have h1 := hadv i hi.1
        have hlen : (ChainPoset.boolLattice m).chainLen i = 1 :=
          ChainPoset.productChains_chainLen _ i
        omega
      have hB1 : (ChainPoset.boolLattice m).coord (eIso.symm Bfin) i = 1 := by
        rw [← ChainPoset.mem_boolLatticeEquivFinset_iff, OrderIso.apply_symm_apply]
        exact Set.mem_toFinset.2 (hsub (Finset.mem_coe.2 (Finset.mem_insert_self i _)))
      omega
    · rw [vectorBasisPred_iff_span]
      rw [Set.image_univ] at hspan
      simpa [eIso, hBcoe] using ⟨hind, hspan⟩
  · refine ⟨hcomp_ne, fun i hi => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨hadv i hi, fun ⟨H, hIH, hBH⟩ => ?_⟩
    have hsub : eIso I ⊆ eIso H := eIso.monotone hIH
    have hssub : eIso I ⊂ eIso H := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq =>
      hnotB ((eIso.injective heq) ▸ hBH)⟩
    obtain ⟨j, hjH, hjI⟩ := Finset.exists_of_ssubset hssub
    have hins : LinearIndepOn K v ((insert j (eIso I) : Finset (Fin m)) : Set (Fin m)) :=
      hBH.1.mono (Finset.coe_subset.2 (Finset.insert_subset_iff.2 ⟨hjH, hsub⟩))
    exact absurd ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjI, hins⟩⟩ hcand

end VectorBasisExample

end Papers.arxiv_2311_06206
