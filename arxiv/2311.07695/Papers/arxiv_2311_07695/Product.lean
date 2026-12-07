module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Murali, Ashutosh Trivedi, Majid
   Zamani, "Co-Buchi Barrier Certificates for Discrete-time Dynamical Systems",
   arXiv:2311.07695v1, https://arxiv.org/abs/2311.07695. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07695.Barrier

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Synchronous Product Construction and Verification against $k$-UCAs, UCAs, and NBAs

This module formalizes Section 4 of Murali, Trivedi, and Zamani,
*Co-Büchi Barrier Certificates for Discrete-time Dynamical Systems* (`arXiv:2311.07695v1`,
`main.tex:348-423`).

## Main definitions

- `Papers.arxiv_2311_07695.productSystem`: synchronous product `\hSys = (\hX, \hX_0, \hf)` of a
  discrete-time dynamical system `\Sys` and an automaton `\Aa` (`main.tex:355-368`).
- `Papers.arxiv_2311_07695.productAcceptSet`: product accepting region
  `\hX_{Acc} = \Xx × Q_{Acc}` (`main.tex:367`).
- `Papers.arxiv_2311_07695.IsProductCoBuchiBarrier`: co-Büchi barrier certificate on the
  synchronous product (Definition 4.1, `def:cbar_prod`, `main.tex:375-388`).

## Main results

- `Papers.arxiv_2311_07695.isProductCoBuchiBarrier_iff_finsetMax`: equivalence of conditions
  (14)–(15) with the finite-maximum formulation (`eq:prod_cond_4`–`eq:prod_cond_5`) for finite
  automaton state sets.
- `Papers.arxiv_2311_07695.traces_le_boundedUCA_of_isProductCoBuchiBarrier`: Theorem 3
  (CBBC imply containment, `thm:barrier_UCA`, `main.tex:390-397`).
- `Papers.arxiv_2311_07695.traces_le_uca_of_isProductCoBuchiBarrier` and
  `Papers.arxiv_2311_07695.traces_disjoint_buchi_of_isProductCoBuchiBarrier`: verification
  against UCAs and NBAs (Section 4.3, `main.tex:411-422`).
-/

public section

open Set
open Cslib Cslib.Automata Cslib.Automata.NA Cslib.Automata.ωAcceptor

namespace Papers.arxiv_2311_07695

variable {X Q Symbol : Type*}

/-! ### Synchronous product construction (Section 4.1) -/

/-- The synchronous product `\hSys = (\hX, \hX_0, \hf)` of a deterministic system `S` under
labeling `L` and an automaton `A` (`main.tex:355-368`). -/
def productSystem (S : DiscreteSystem X) (L : X → Symbol) (A : NA.Buchi Q Symbol) :
    NondetSystem (X × Q) where
  stateSet := S.stateSet ×ˢ Set.univ
  init := S.init ×ˢ A.start
  init_subset := by
    rintro ⟨x, q⟩ ⟨hx, _⟩
    exact ⟨S.init_subset hx, trivial⟩
  rel := { p : (X × Q) × (X × Q) | p.2.1 = S.step p.1.1 ∧ A.Tr p.1.2 (L p.1.1) p.2.2 }
  rel_mapsTo := by
    rintro ⟨x, q⟩ ⟨x', q'⟩ ⟨hx, _⟩ ⟨hx', _⟩
    dsimp only at hx'
    exact ⟨hx' ▸ S.step_mapsTo hx, trivial⟩

/-- The product accepting set `\hX_{Acc} = \Xx × Q_{Acc}` (`main.tex:367`). -/
def productAcceptSet (S : DiscreteSystem X) (A : NA.Buchi Q Symbol) : Set (X × Q) :=
  S.stateSet ×ˢ A.accept

/-- A pair `(xs, ρ)` consisting of a state sequence of `S` and a run of `A` on `xs.map L` forms a
state sequence of `productSystem S L A` (`main.tex:371`). -/
theorem isStateSeq_product_zip {S : DiscreteSystem X} {L : X → Symbol} {A : NA.Buchi Q Symbol}
    {xs : ωSequence X} {ρ : ωSequence Q} (hxs : S.IsStateSeq xs) (hρ : A.Run (xs.map L) ρ) :
    (productSystem S L A).IsStateSeq (ωSequence.zip Prod.mk xs ρ) where
  init_mem := ⟨hxs.init_mem, hρ.start⟩
  rel_step t := ⟨hxs.step_eq t, hρ.trans t⟩

/-- Conversely, every state sequence of `productSystem S L A` decomposes into a state sequence
of `S` and a run of `A` on the induced trace. -/
theorem product_stateSeq_iff {S : DiscreteSystem X} {L : X → Symbol} {A : NA.Buchi Q Symbol}
    {ps : ωSequence (X × Q)} :
    (productSystem S L A).IsStateSeq ps ↔
      S.IsStateSeq (ps.map Prod.fst) ∧
        A.Run ((ps.map Prod.fst).map L) (ps.map Prod.snd) := by
  constructor
  · intro h
    refine ⟨⟨h.init_mem.1, fun t ↦ (h.rel_step t).1⟩, ⟨h.init_mem.2, fun t ↦ (h.rel_step t).2⟩⟩
  · rintro ⟨hxs, hρ⟩
    exact ⟨⟨hxs.init_mem, hρ.start⟩, fun t ↦ ⟨hxs.step_eq t, hρ.trans t⟩⟩

/-- Along any state sequence `xs` of `S` and run `ρ` of `A`, visiting `productAcceptSet S A` in
the product is equivalent to visiting `A.accept` in `ρ`. -/
theorem visitsAtMost_product_iff {S : DiscreteSystem X} {A : NA.Buchi Q Symbol}
    {xs : ωSequence X} {ρ : ωSequence Q} (hxs : S.IsStateSeq xs) (k : ℕ) :
    VisitsAtMost (ωSequence.zip Prod.mk xs ρ) (productAcceptSet S A) k ↔
      VisitsAtMost ρ A.accept k := by
  refine visitsAtMost_congr fun t ↦ ?_
  simp only [productAcceptSet, Set.mem_prod, ωSequence.zip]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxs.mem_stateSet t, h⟩⟩

/-! ### Co-Büchi barrier certificates for the synchronous product (Definition 4.1 & Theorem 3) -/

/-- Definition 4.1 (`def:cbar_prod`, `main.tex:375-388`): a function `B : X → Q → ℕ → ℝ` is a
co-Büchi barrier certificate for the synchronous product of `S` (under labeling `L`) and the
$k$-UCA `toBoundedUCA A k`. -/
structure IsProductCoBuchiBarrier (S : DiscreteSystem X) (L : X → Symbol) (A : NA.Buchi Q Symbol)
    (k : ℕ) (B : X → Q → ℕ → ℝ) : Prop where
  /-- Condition (11) (`eq:prod_cond_1`): `B x q 0 ≤ 0` for `x ∈ \Xx_0`, `q ∈ Q_0 \ Q_{Acc}`. -/
  init_not_acc : ∀ x ∈ S.init, ∀ q ∈ A.start \ A.accept, B x q 0 ≤ 0
  /-- Condition (12) (`eq:prod_cond_2`): `B x q 1 ≤ 0` for `x ∈ \Xx_0`, `q ∈ Q_0 ∩ Q_{Acc}`. -/
  init_acc : ∀ x ∈ S.init, ∀ q ∈ A.start ∩ A.accept, B x q 1 ≤ 0
  /-- Condition (13) (`eq:prod_cond_3`): `B x q (k + 1) > 0` for `x ∈ \Xx`, `q ∈ Q_{Acc}`. -/
  exceed_pos : ∀ x ∈ S.stateSet, ∀ q ∈ A.accept, 0 < B x q (k + 1)
  /-- Condition (14) (`eq:prod_cond_4`): `B (f x) q' ℓ ≤ B x q ℓ` for `q' ∈ δ(q, L x) \ Q_{Acc}`
  and `ℓ ≤ k`. -/
  step_not_acc : ∀ x ∈ S.stateSet, ∀ ℓ ≤ k, ∀ q q' : Q,
    A.Tr q (L x) q' → q' ∉ A.accept → B (S.step x) q' ℓ ≤ B x q ℓ
  /-- Condition (15) (`eq:prod_cond_5`): `B (f x) q' (ℓ + 1) ≤ B x q ℓ` for
  `q' ∈ δ(q, L x) ∩ Q_{Acc}` and `ℓ ≤ k`. -/
  step_acc : ∀ x ∈ S.stateSet, ∀ ℓ ≤ k, ∀ q q' : Q,
    A.Tr q (L x) q' → q' ∈ A.accept → B (S.step x) q' (ℓ + 1) ≤ B x q ℓ

/-- Equivalence between `IsProductCoBuchiBarrier` and the explicit finite-maximum inequalities
`max_j {B (f x) q_j ℓ} ≤ B x q_i ℓ` and `max_j {B (f x) q_j (ℓ + 1)} ≤ B x q_i ℓ`
(`eq:prod_cond_4`–`eq:prod_cond_5`, `main.tex:385-386`). -/
theorem isProductCoBuchiBarrier_iff_finsetMax (S : DiscreteSystem X) (L : X → Symbol)
    (A : NA.Buchi Q Symbol) (k : ℕ) (B : X → Q → ℕ → ℝ) :
    IsProductCoBuchiBarrier S L A k B ↔
      (∀ x ∈ S.init, ∀ q ∈ A.start \ A.accept, B x q 0 ≤ 0) ∧
      (∀ x ∈ S.init, ∀ q ∈ A.start ∩ A.accept, B x q 1 ≤ 0) ∧
      (∀ x ∈ S.stateSet, ∀ q ∈ A.accept, 0 < B x q (k + 1)) ∧
      (∀ x ∈ S.stateSet, ∀ ℓ ≤ k, ∀ q : Q,
        ∀ (s : Finset Q) (hs : s.Nonempty),
          (∀ q' ∈ s, A.Tr q (L x) q' ∧ q' ∉ A.accept) →
          s.sup' hs (fun q' ↦ B (S.step x) q' ℓ) ≤ B x q ℓ) ∧
      (∀ x ∈ S.stateSet, ∀ ℓ ≤ k, ∀ q : Q,
        ∀ (s : Finset Q) (hs : s.Nonempty),
          (∀ q' ∈ s, A.Tr q (L x) q' ∧ q' ∈ A.accept) →
          s.sup' hs (fun q' ↦ B (S.step x) q' (ℓ + 1)) ≤ B x q ℓ) := by
  constructor
  · intro h
    refine ⟨h.init_not_acc, h.init_acc, h.exceed_pos, ?_, ?_⟩
    · intro x hx ℓ hℓ q s hs hmem
      refine Finset.sup'_le hs _ fun q' hq' ↦ ?_
      exact h.step_not_acc x hx ℓ hℓ q q' (hmem q' hq').1 (hmem q' hq').2
    · intro x hx ℓ hℓ q s hs hmem
      refine Finset.sup'_le hs _ fun q' hq' ↦ ?_
      exact h.step_acc x hx ℓ hℓ q q' (hmem q' hq').1 (hmem q' hq').2
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · intro x hx ℓ hℓ q q' htr hnot
      have hs := h4 x hx ℓ hℓ q {q'} (Finset.singleton_nonempty q')
        (by intro r hr; rw [Finset.mem_singleton.mp hr]; exact ⟨htr, hnot⟩)
      simpa using hs
    · intro x hx ℓ hℓ q q' htr hacc
      have hs := h5 x hx ℓ hℓ q {q'} (Finset.singleton_nonempty q')
        (by intro r hr; rw [Finset.mem_singleton.mp hr]; exact ⟨htr, hacc⟩)
      simpa using hs

/-- A product CBBC is a CBBC on the nondeterministic synchronous product `productSystem S L A`
with target region `productAcceptSet S A` (`main.tex:395`). -/
theorem IsProductCoBuchiBarrier.toNondetCoBuchiBarrier {S : DiscreteSystem X} {L : X → Symbol}
    {A : NA.Buchi Q Symbol} {k : ℕ} {B : X → Q → ℕ → ℝ} (hB : IsProductCoBuchiBarrier S L A k B) :
    (productSystem S L A).IsCoBuchiBarrier (productAcceptSet S A) k (fun p ℓ ↦ B p.1 p.2 ℓ) where
  init_not_mem := by
    rintro ⟨x, q⟩ ⟨⟨hx, hq⟩, hnot⟩
    have hqNot : q ∉ A.accept := fun hqAcc ↦ hnot ⟨S.init_subset hx, hqAcc⟩
    exact hB.init_not_acc x hx q ⟨hq, hqNot⟩
  init_mem := by
    rintro ⟨x, q⟩ ⟨⟨hx, hq⟩, ⟨_, hqAcc⟩⟩
    exact hB.init_acc x hx q ⟨hq, hqAcc⟩
  exceed_pos := by
    rintro ⟨x, q⟩ ⟨hx, hqAcc⟩
    exact hB.exceed_pos x hx q hqAcc
  step_not_mem := by
    rintro ⟨x, q⟩ ⟨hx, _⟩ ⟨x', q'⟩ ⟨hx', htr⟩ ℓ hℓ hnot
    dsimp only at hx'
    subst hx'
    have hqNot : q' ∉ A.accept := fun hqAcc ↦ hnot ⟨S.step_mapsTo hx, hqAcc⟩
    have hle := hB.step_not_acc x hx ℓ hℓ q q' htr hqNot
    linarith
  step_mem := by
    rintro ⟨x, q⟩ ⟨hx, _⟩ ⟨x', q'⟩ ⟨hx', htr⟩ ℓ hℓ ⟨_, hqAcc⟩
    dsimp only at hx'
    subst hx'
    have hle := hB.step_acc x hx ℓ hℓ q q' htr hqAcc
    linarith

/-- Theorem 3 (CBBC imply containment, `thm:barrier_UCA`, `main.tex:390-397`): the existence of a
product co-Büchi barrier certificate `B` satisfying conditions (11)–(15) implies
`TR(\Sys, \Ll) ⊆ L(\Aa_{c,k})`. -/
theorem traces_le_boundedUCA_of_isProductCoBuchiBarrier {S : DiscreteSystem X} {L : X → Symbol}
    {A : NA.Buchi Q Symbol} {k : ℕ} {B : X → Q → ℕ → ℝ} (hB : IsProductCoBuchiBarrier S L A k B) :
    S.traces L ≤ language (toBoundedUCA A k) := by
  intro w hw
  change w ∈ S.traces L at hw
  change w ∈ language (toBoundedUCA A k)
  rw [DiscreteSystem.mem_traces_iff] at hw
  obtain ⟨xs, hxs, rfl⟩ := hw
  rw [mem_language, boundedUCA_accepts_iff]
  intro ρ hρ
  have hρA : A.Run (xs.map L) ρ := (run_toBoundedUCA_iff A k (xs.map L) ρ).mp hρ
  have hseq := isStateSeq_product_zip hxs hρA
  have hvis := NondetSystem.visitsAtMost_of_isCoBuchiBarrier hB.toNondetCoBuchiBarrier hseq
  rw [toBoundedUCA_accept, toBoundedUCA_bound]
  exact (visitsAtMost_product_iff hxs k).mp hvis

/-! ### Verification against UCAs and NBAs (Section 4.3) -/

/-- Section 4.3 (`main.tex:413-418`): a product CBBC for any bound `k` certifies that all traces of
`S` under `L` belong to the UCA language `L(\Aa_c)`. -/
theorem traces_le_uca_of_isProductCoBuchiBarrier {S : DiscreteSystem X} {L : X → Symbol}
    {A : NA.Buchi Q Symbol} {k : ℕ} {B : X → Q → ℕ → ℝ} (hB : IsProductCoBuchiBarrier S L A k B) :
    S.traces L ≤ language (toUCA A) :=
  traces_le_uca_of_le_boundedUCA S L A k (traces_le_boundedUCA_of_isProductCoBuchiBarrier hB)

/-- Section 4.3 (`main.tex:420-422`): a product CBBC for any bound `k` certifies that no trace of
`S` under `L` belongs to the NBA language `L(\Aa_b)`. -/
theorem traces_disjoint_buchi_of_isProductCoBuchiBarrier {S : DiscreteSystem X} {L : X → Symbol}
    {A : NA.Buchi Q Symbol} {k : ℕ} {B : X → Q → ℕ → ℝ} (hB : IsProductCoBuchiBarrier S L A k B) :
    ∀ w ∈ S.traces L, w ∉ language A := by
  intro w hw hmem
  have hle := traces_le_boundedUCA_of_isProductCoBuchiBarrier hB hw
  have hdisj := disjoint_language_boundedUCA_buchi A k
  rw [disjoint_iff] at hdisj
  have hbot : w ∈ (language (toBoundedUCA A k) ⊓ language A : ωLanguage Symbol) := ⟨hle, hmem⟩
  rw [hdisj] at hbot
  exact hbot

end Papers.arxiv_2311_07695
