module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben DalFavero, Rahul Sarkar, Jeremiah
   Rowland, Daan Camps, Nicolas Sawaya, Ryan LaRose, "Measurement reduction for expectation
   values via fine-grained commutativity", arXiv:2312.11840, https://arxiv.org/abs/2312.11840.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11840.CliffordGroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symplectic Counting Lemmas and Clifford Diagonalization Gate Complexity Lower Bound

This module formalizes Appendix Lemmas 2 and 3 (`lem:helper2`, `lem:helper3`, `main.tex:538-555`)
and Theorem 4 (`thm:lower-bound`, `main.tex:292-298,559-585`) of DalFavero et al.,
*Measurement reduction for expectation values via fine-grained commutativity* (`arXiv:2312.11840`):

1. **Appendix Lemma 3 (`lem:helper3`, `main.tex:549-555`)**: the number of unordered `r`-element
   linearly independent subsets of `Fin t → ZMod 2` (or any `t`-dimensional `ZMod 2`-vector space)
   equals `(1 / r!) * ∏ k < r, (2 ^ t - 2 ^ k)`.
2. **Appendix Lemma 2 (`lem:helper2`, `eq:helper2`, `main.tex:538-545`)**: the number of unordered
   `r`-element sets of independent commuting `n`-qubit Paulis (modulo phase factors) equals
   `(1 / r!) * ∏ k < r, (4 ^ n / 2 ^ k - 2 ^ k)`.
3. **Theorem 4 (`thm:lower-bound`, `main.tex:292-298,559-585`)**: for `n ≥ 2` and `r ≤ n`, if
   `d < (∑ k < r, log₂ (1 + 2 ^ (n - k))) / log₂ (n ^ 2 + n + 1)`, then there exists a set of `r`
   independent commuting `n`-qubit Pauli strings (pairwise distinct modulo phases) not
   simultaneously diagonalized by any unitary in `cliffordReachable n d`.
-/

public section

namespace Papers.arxiv_2312_11840

open InformationTheory.Coding Cslib.Quantum

section AppendixLemmas2And3

/-- Unordered `r`-element linearly independent subsets of a `ZMod 2`-vector space `V`. -/
def indepSubsets (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (r : ℕ) : Set (Finset V) :=
  {s | s.card = r ∧ LinearIndependent (ZMod 2) ((↑) : s → V)}

/-- Ordered `r`-tuples of linearly independent vectors in a `ZMod 2`-vector space `V`. -/
def orderedIndepTuples (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (r : ℕ) :
    Set (Fin r → V) :=
  {f | LinearIndependent (ZMod 2) f}

/-- Shared step lemma: appending a vector outside `span (range g)` to a linearly independent
`Fin r`-family over `ZMod 2` produces a linearly independent `Fin (r + 1)`-family. -/
private lemma linearIndependent_snoc_of_notMem_span {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {r : ℕ} {g : Fin r → V} (hgli : LinearIndependent (ZMod 2) g)
    {v : V} (hvnot : v ∉ Submodule.span (ZMod 2) (Set.range g)) :
    LinearIndependent (ZMod 2) (Fin.snoc g v) := by
  let f : Fin (r + 1) → V := Fin.snoc g v
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_cases hlast : Fin.last r ∈ s
  · have hclast : c (Fin.last r) = 0 := by
      by_contra hc0
      have hc1 : c (Fin.last r) = 1 := by
        have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        exact (hcases _).resolve_left hc0
      have hsum := Finset.add_sum_erase s (fun j ↦ c j • f j) hlast
      rw [hc, hc1, one_smul] at hsum
      have hv_eq : v = ∑ j ∈ s.erase (Fin.last r), c j • f j := by
        have h2 : v + ∑ j ∈ s.erase (Fin.last r), c j • f j = 0 := by simpa [f] using hsum
        have hneg : v = -(∑ j ∈ s.erase (Fin.last r), c j • f j) :=
          eq_neg_of_add_eq_zero_left h2
        have hchar : ∀ w : V, -w = w := fun w ↦ by
          have h1 : ((1 : ZMod 2) + 1) • w = 0 := by
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [h11, zero_smul]
          rw [add_smul, one_smul] at h1
          exact (eq_neg_of_add_eq_zero_left h1).symm
        rwa [hchar] at hneg
      apply hvnot
      rw [hv_eq]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hj)
      exact Submodule.subset_span ⟨k, by simp [f]⟩
    by_cases hilast : i = Fin.last r
    · subst hilast; exact hclast
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hilast
      let s' : Finset (Fin r) :=
        (s.erase (Fin.last r)).preimage Fin.castSucc (Fin.castSucc_injective r).injOn
      have hsum0 : ∑ j ∈ s', c j.castSucc • g j = 0 := by
        have h1 := Finset.add_sum_erase s (fun j ↦ c j • f j) hlast
        rw [hc, hclast, zero_smul, zero_add] at h1
        rw [← h1]
        refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_preimage.mp hj
        · intro j₁ _ j₂ _ hEq; exact Fin.castSucc_injective r hEq
        · intro a ha
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase ha)
          exact ⟨j, Finset.mem_preimage.mpr ha, rfl⟩
        · intro j _; simp [f]
      exact (linearIndependent_iff'.mp hgli) s' (fun j ↦ c j.castSucc) hsum0 k
        (Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last k, hi⟩))
  · have hilast : i ≠ Fin.last r := fun h ↦ hlast (h ▸ hi)
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hilast
    let s' : Finset (Fin r) := s.preimage Fin.castSucc (Fin.castSucc_injective r).injOn
    have hsum0 : ∑ j ∈ s', c j.castSucc • g j = 0 := by
      rw [← hc]
      refine Finset.sum_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_preimage.mp hj
      · intro j₁ _ j₂ _ hEq; exact Fin.castSucc_injective r hEq
      · intro a ha
        have hne : a ≠ Fin.last r := fun h ↦ hlast (h ▸ ha)
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        exact ⟨j, Finset.mem_preimage.mpr ha, rfl⟩
      · intro j _; simp
    exact (linearIndependent_iff'.mp hgli) s' (fun j ↦ c j.castSucc) hsum0 k
      (Finset.mem_preimage.mpr hi)

private lemma card_orderedIndepTuples_eq (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {t : ℕ} (ht : Module.finrank (ZMod 2) V = t) (r : ℕ) :
    (orderedIndepTuples V r).ncard = ∏ k ∈ Finset.range r, (2 ^ t - 2 ^ k) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcardV : Fintype.card V = 2 ^ t := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Module.finBasis (ZMod 2) V).equivFun.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, ht]
  induction r with
  | zero =>
    rw [Finset.prod_range_zero]
    have hset : orderedIndepTuples V 0 = Set.univ := by
      ext f; simp [orderedIndepTuples]
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      pow_zero]
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih]
    let Sprev : Finset (Fin r → V) := (orderedIndepTuples V r).toFinset
    let Scurr : Finset (Fin (r + 1) → V) := (orderedIndepTuples V (r + 1)).toFinset
    have hcurr_eq : (orderedIndepTuples V (r + 1)).ncard = Scurr.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hprev_eq : (orderedIndepTuples V r).ncard = Sprev.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [hcurr_eq, hprev_eq]
    let fiber : (Fin r → V) → Finset V := fun g ↦
      Finset.univ.filter fun v ↦ v ∉ Submodule.span (ZMod 2) (Set.range g)
    have hfiber_card : ∀ g ∈ Sprev, (fiber g).card = 2 ^ t - 2 ^ r := by
      intro g hg
      have hgli : LinearIndependent (ZMod 2) g := Set.mem_toFinset.mp hg
      let W := Submodule.span (ZMod 2) (Set.range g)
      let fW : Finset V := Finset.univ.filter (fun v : V ↦ v ∈ W)
      have hWdim : Module.finrank (ZMod 2) W = r := by
        rw [finrank_span_eq_card hgli, Fintype.card_fin]
      have hWcard : fW.card = 2 ^ r := by
        have h1 : fW.card = Fintype.card W := by
          change (Finset.univ.filter (fun v : V ↦ v ∈ W)).card = _
          rw [Fintype.card_subtype]
        rw [h1, ← Nat.card_eq_fintype_card,
          Nat.card_congr (Module.finBasis (ZMod 2) W).equivFun.toEquiv,
          Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hWdim]
      have hdiff : fiber g = Finset.univ \ fW := by
        ext v; simp [fiber, fW, W]
      rw [hdiff, Finset.card_sdiff_of_subset (Finset.subset_univ fW), Finset.card_univ,
        hcardV, hWcard]
    have hbij : Scurr.card = (Sprev.sigma fiber).card := by
      refine Finset.card_bij
        (fun f _ ↦ ⟨Fin.init f, f (Fin.last r)⟩) ?_ ?_ ?_
      · intro f hf
        have hfli : LinearIndependent (ZMod 2) f := Set.mem_toFinset.mp hf
        rw [Finset.mem_sigma, Set.mem_toFinset, Finset.mem_filter]
        refine ⟨hfli.comp Fin.castSucc (Fin.castSucc_injective r), Finset.mem_univ _, ?_⟩
        intro hmem
        have hnotmem := hfli.notMem_span_image
          (s := Set.range (Fin.castSucc : Fin r → Fin (r + 1))) (x := Fin.last r)
          (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
        rw [← Set.range_comp] at hnotmem
        exact hnotmem hmem
      · intro f₁ _ f₂ _ hEq
        have hinit : Fin.init f₁ = Fin.init f₂ := congrArg Sigma.fst hEq
        have hlast : f₁ (Fin.last r) = f₂ (Fin.last r) := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
        funext i
        refine Fin.lastCases hlast (fun j ↦ congrFun hinit j) i
      · rintro ⟨g, v⟩ hgv
        rw [Finset.mem_sigma, Set.mem_toFinset, Finset.mem_filter] at hgv
        obtain ⟨hgli, _, hvnot⟩ := hgv
        let f : Fin (r + 1) → V := Fin.snoc g v
        have hfli : LinearIndependent (ZMod 2) f := linearIndependent_snoc_of_notMem_span hgli hvnot
        refine ⟨f, Set.mem_toFinset.mpr hfli, ?_⟩
        have hinit : Fin.init f = g := by funext j; simp [f, Fin.init]
        have hlast : f (Fin.last r) = v := by simp [f]
        exact Sigma.ext hinit (heq_of_eq hlast)
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul,
      mul_comm]

/-- Counting unordered `r`-element linearly independent subsets via the `r!`-to-1 map from
ordered `r`-tuples. -/
theorem factorial_mul_ncard_indepSubsets (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {t : ℕ} (ht : Module.finrank (ZMod 2) V = t) (r : ℕ) :
    r.factorial * (indepSubsets V r).ncard = ∏ k ∈ Finset.range r, (2 ^ t - 2 ^ k) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Sord : Finset (Fin r → V) := (orderedIndepTuples V r).toFinset
  let Sunord : Finset (Finset V) := (indepSubsets V r).toFinset
  have hord_eq : (orderedIndepTuples V r).ncard = Sord.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hunord_eq : (indepSubsets V r).ncard = Sunord.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [hunord_eq, ← card_orderedIndepTuples_eq V ht r, hord_eq]
  have hcard : Sord.card = ∑ s ∈ Sunord, (Sord.filter fun f ↦ Finset.univ.image f = s).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hf
        have hfli : LinearIndependent (ZMod 2) f := Set.mem_toFinset.mp hf
        refine ⟨Finset.univ.image f, Set.mem_toFinset.mpr ⟨?_, ?_⟩, hf, rfl⟩
        · rw [Finset.card_image_of_injective _ hfli.injective, Finset.card_univ, Fintype.card_fin]
        · let heqv : Fin r ≃ (Finset.univ.image f) :=
            Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
              ⟨fun i j h ↦ hfli.injective (congrArg Subtype.val h),
               fun ⟨v, hv⟩ ↦ by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
                exact ⟨i, rfl⟩⟩
          have hcomp : LinearIndependent (ZMod 2) (Subtype.val ∘ ⇑heqv) := by
            have hfeq : (Subtype.val ∘ ⇑heqv) = f := funext fun i ↦ rfl
            rwa [hfeq]
          exact (linearIndependent_equiv heqv).mp hcomp
      · rintro ⟨_, _, hf, _⟩; exact hf
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
  rw [hcard]
  have hfiber : ∀ s ∈ Sunord, (Sord.filter fun f ↦ Finset.univ.image f = s).card = r.factorial := by
    intro s hs
    obtain ⟨hcard_s, hli_s⟩ := Set.mem_toFinset.mp hs
    have hbij : (Sord.filter fun f ↦ Finset.univ.image f = s).card =
        Fintype.card (Fin r ≃ s) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun f hf ↦ Equiv.ofBijective
          (fun i ↦ ⟨f i, by
            rw [← (Finset.mem_filter.mp hf).2]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
          ⟨fun i j hEq ↦ (Set.mem_toFinset.mp (Finset.mem_filter.mp hf).1).injective
              (congrArg Subtype.val hEq),
           fun ⟨v, hv⟩ ↦ by
            rw [← (Finset.mem_filter.mp hf).2] at hv
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
            exact ⟨i, rfl⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro f₁ _ f₂ _ hEq
        funext i
        exact congrArg Subtype.val (Equiv.congr_fun hEq i)
      · intro e _
        refine ⟨fun i ↦ (e i).1, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr ?_, ?_⟩, ?_⟩
        · exact (linearIndependent_equiv e).mpr hli_s
        · ext v
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (e i).2
          · intro hv; exact ⟨e.symm ⟨v, hv⟩, by simp⟩
        · ext i; rfl
    rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hcard_s])), Fintype.card_fin]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Appendix Lemma 3 (`lem:helper3`, `main.tex:549-555`)**:
For any `t : ℕ` and `r ≤ t`, the number of distinct unordered `r`-element linearly independent
subsets of `Fin t → ZMod 2` equals `(1 / r!) * ∏ k < r, (2 ^ t - 2 ^ k)`. -/
theorem lem_helper3 (t r : ℕ) (hr : r ≤ t) :
    ((indepSubsets (Fin t → ZMod 2) r).ncard : ℝ) =
      (1 / (r.factorial : ℝ)) * ∏ k ∈ Finset.range r, ((2 : ℝ) ^ t - (2 : ℝ) ^ k) := by
  have hdim : Module.finrank (ZMod 2) (Fin t → ZMod 2) = t := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one]
  have hnat := factorial_mul_ncard_indepSubsets (Fin t → ZMod 2) hdim r
  have hcast : ((r.factorial * (indepSubsets (Fin t → ZMod 2) r).ncard : ℕ) : ℝ) =
      ((∏ k ∈ Finset.range r, (2 ^ t - 2 ^ k) : ℕ) : ℝ) := congrArg Nat.cast hnat
  push_cast at hcast
  have hprod : (∏ k ∈ Finset.range r, (((2 ^ t - 2 ^ k : ℕ) : ℝ))) =
      ∏ k ∈ Finset.range r, ((2 : ℝ) ^ t - (2 : ℝ) ^ k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hklt : k < r := Finset.mem_range.mp hk
    have hle : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  rw [hprod] at hcast
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [← hcast, one_div, inv_mul_cancel_left₀ hfac_ne]

/-- Unordered `r`-element sets of linearly independent pairwise-commuting `n`-qubit Pauli strings
(represented modulo phase factors by their binary symplectic vectors). -/
def commIndepPauliSets (n r : ℕ) : Set (Finset (Fin n → ZMod 2 × ZMod 2)) :=
  {s | s.card = r ∧ LinearIndependent (ZMod 2) ((↑) : s → (Fin n → ZMod 2 × ZMod 2)) ∧
    ∀ u ∈ s, ∀ v ∈ s, PauliOp.symplecticInner u v = 0}

/-- Ordered `r`-tuples of linearly independent pairwise-commuting `n`-qubit Pauli strings
(modulo phase factors). -/
def orderedCommIndepTuples (n r : ℕ) : Set (Fin r → (Fin n → ZMod 2 × ZMod 2)) :=
  {f | LinearIndependent (ZMod 2) f ∧ ∀ i j : Fin r, PauliOp.symplecticInner (f i) (f j) = 0}

private lemma card_orderedCommIndepTuples_eq (n r : ℕ) (hr : r ≤ n) :
    (orderedCommIndepTuples n r).ncard = ∏ k ∈ Finset.range r, (4 ^ n / 2 ^ k - 2 ^ k) := by
  classical
  induction r with
  | zero =>
    rw [Finset.prod_range_zero]
    have hset : orderedCommIndepTuples n 0 = Set.univ := by
      ext f; simp [orderedCommIndepTuples]
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      pow_zero]
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    let Sprev : Finset (Fin r → (Fin n → ZMod 2 × ZMod 2)) :=
      (orderedCommIndepTuples n r).toFinset
    let Scurr : Finset (Fin (r + 1) → (Fin n → ZMod 2 × ZMod 2)) :=
      (orderedCommIndepTuples n (r + 1)).toFinset
    have hcurr_eq : (orderedCommIndepTuples n (r + 1)).ncard = Scurr.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hprev_eq : (orderedCommIndepTuples n r).ncard = Sprev.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [hcurr_eq, hprev_eq]
    let fiber : (Fin r → (Fin n → ZMod 2 × ZMod 2)) → Finset (Fin n → ZMod 2 × ZMod 2) :=
      fun g ↦ Finset.univ.filter fun v ↦
        v ∈ PauliOp.symplecticBilin.orthogonal (Submodule.span (ZMod 2) (Set.range g)) ∧
        v ∉ Submodule.span (ZMod 2) (Set.range g)
    have hfiber_card : ∀ g ∈ Sprev, (fiber g).card = 4 ^ n / 2 ^ r - 2 ^ r := by
      intro g hg
      obtain ⟨hgli, hgcomm⟩ := Set.mem_toFinset.mp hg
      let W := Submodule.span (ZMod 2) (Set.range g)
      let Wperp := PauliOp.symplecticBilin.orthogonal W
      have hiso : W ≤ Wperp := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        change g j ∈ Wperp
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro u hu
        refine Submodule.span_induction (p := fun x _ ↦ PauliOp.symplecticBilin x (g j) = 0)
          ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨i, rfl⟩; rw [PauliOp.symplecticBilin_apply]; exact hgcomm i j
        · simp
        · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
        · intro c x _ hx; rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
      have hWdim : Module.finrank (ZMod 2) W = r := by
        rw [finrank_span_eq_card hgli, Fintype.card_fin]
      have hWperp_dim : Module.finrank (ZMod 2) Wperp = 2 * n - r := by
        rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin,
          finrank_symplecticSpace, Fintype.card_fin, hWdim]
      let fW := Finset.univ.filter (fun v : Fin n → ZMod 2 × ZMod 2 ↦ v ∈ W)
      let fWperp := Finset.univ.filter (fun v : Fin n → ZMod 2 × ZMod 2 ↦ v ∈ Wperp)
      have hsub : fW ⊆ fWperp := by
        intro v hv
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, hiso hv.2⟩
      have hdiff : fiber g = fWperp \ fW := by
        ext v; simp [fiber, fW, fWperp, W, Wperp]
      have hWcard : fW.card = 2 ^ r := by
        rw [card_filter_submodule_symplectic, hWdim]
      have hWperp_card : fWperp.card = 2 ^ (2 * n - r) := by
        rw [card_filter_submodule_symplectic, hWperp_dim]
      have hdiv : 4 ^ n / 2 ^ r = 2 ^ (2 * n - r) := by
        have h4 : 4 ^ n = 2 ^ r * 2 ^ (2 * n - r) := by
          calc 4 ^ n = (2 ^ 2) ^ n := by norm_num
            _ = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
            _ = 2 ^ (r + (2 * n - r)) := by congr 1; omega
            _ = 2 ^ r * 2 ^ (2 * n - r) := pow_add 2 r (2 * n - r)
        rw [h4, Nat.mul_div_right _ (pow_pos (by decide) r)]
      rw [hdiff, Finset.card_sdiff_of_subset hsub, hWperp_card, hWcard, hdiv]
    have hbij : Scurr.card = (Sprev.sigma fiber).card := by
      refine Finset.card_bij
        (fun f _ ↦ ⟨Fin.init f, f (Fin.last r)⟩) ?_ ?_ ?_
      · intro f hf
        obtain ⟨hfli, hfcomm⟩ := Set.mem_toFinset.mp hf
        rw [Finset.mem_sigma, Set.mem_toFinset, Finset.mem_filter]
        refine ⟨⟨hfli.comp Fin.castSucc (Fin.castSucc_injective r),
          fun i j ↦ hfcomm i.castSucc j.castSucc⟩, Finset.mem_univ _, ?_, ?_⟩
        · rw [LinearMap.BilinForm.mem_orthogonal_iff]
          intro u hu
          refine Submodule.span_induction
            (p := fun x _ ↦ PauliOp.symplecticBilin x (f (Fin.last r)) = 0) ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨i, rfl⟩
            rw [PauliOp.symplecticBilin_apply]
            exact hfcomm i.castSucc (Fin.last r)
          · simp
          · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
          · intro c x _ hx; rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
        · intro hmem
          have hnotmem := hfli.notMem_span_image
            (s := Set.range (Fin.castSucc : Fin r → Fin (r + 1))) (x := Fin.last r)
            (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
          rw [← Set.range_comp] at hnotmem
          exact hnotmem hmem
      · intro f₁ _ f₂ _ hEq
        have hinit : Fin.init f₁ = Fin.init f₂ := congrArg Sigma.fst hEq
        have hlast : f₁ (Fin.last r) = f₂ (Fin.last r) := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
        funext i
        refine Fin.lastCases hlast (fun j ↦ congrFun hinit j) i
      · rintro ⟨g, v⟩ hgv
        rw [Finset.mem_sigma, Set.mem_toFinset, Finset.mem_filter] at hgv
        obtain ⟨⟨hgli, hgcomm⟩, _, hvorth, hvnot⟩ := hgv
        let f : Fin (r + 1) → (Fin n → ZMod 2 × ZMod 2) := Fin.snoc g v
        have hfli : LinearIndependent (ZMod 2) f := linearIndependent_snoc_of_notMem_span hgli hvnot
        have hfcomm : ∀ i j : Fin (r + 1), PauliOp.symplecticInner (f i) (f j) = 0 := by
          intro i j
          refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun j' ↦ ?_) j) i
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp only [f, Fin.snoc_last]
              rw [PauliOp.symplecticInner_def]
              refine Finset.sum_eq_zero fun q _ ↦ ?_
              have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
              rw [mul_comm (v q).2 (v q).1, h2]
            · simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
              rw [PauliOp.symplecticInner_comm, ← PauliOp.symplecticBilin_apply]
              exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hvorth) (g j')
                (Submodule.subset_span ⟨j', rfl⟩)
          · simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
            rw [← PauliOp.symplecticBilin_apply]
            exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hvorth) (g i')
              (Submodule.subset_span ⟨i', rfl⟩)
          · simp only [f, Fin.snoc_castSucc]
            exact hgcomm i' j'
        refine ⟨f, Set.mem_toFinset.mpr ⟨hfli, hfcomm⟩, ?_⟩
        have hinit : Fin.init f = g := by funext j; simp [f, Fin.init]
        have hlast : f (Fin.last r) = v := by simp [f]
        exact Sigma.ext hinit (heq_of_eq hlast)
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul,
      mul_comm]

/-- Exact `ℕ` factorial identity for Appendix Lemma 2 (`lem:helper2`, `main.tex:538-545`). -/
theorem factorial_mul_ncard_commIndepPauliSets (n r : ℕ) (hr : r ≤ n) :
    r.factorial * (commIndepPauliSets n r).ncard =
      ∏ k ∈ Finset.range r, (4 ^ n / 2 ^ k - 2 ^ k) := by
  classical
  let Sord : Finset (Fin r → (Fin n → ZMod 2 × ZMod 2)) :=
    (orderedCommIndepTuples n r).toFinset
  let Sunord : Finset (Finset (Fin n → ZMod 2 × ZMod 2)) :=
    (commIndepPauliSets n r).toFinset
  have hord_eq : (orderedCommIndepTuples n r).ncard = Sord.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hunord_eq : (commIndepPauliSets n r).ncard = Sunord.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [hunord_eq, ← card_orderedCommIndepTuples_eq n r hr, hord_eq]
  have hcard : Sord.card = ∑ s ∈ Sunord, (Sord.filter fun f ↦ Finset.univ.image f = s).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hf
        obtain ⟨hfli, hfcomm⟩ := Set.mem_toFinset.mp hf
        refine ⟨Finset.univ.image f, Set.mem_toFinset.mpr ⟨?_, ?_, ?_⟩, hf, rfl⟩
        · rw [Finset.card_image_of_injective _ hfli.injective, Finset.card_univ, Fintype.card_fin]
        · let heqv : Fin r ≃ (Finset.univ.image f) :=
            Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
              ⟨fun i j h ↦ hfli.injective (congrArg Subtype.val h),
               fun ⟨v, hv⟩ ↦ by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
                exact ⟨i, rfl⟩⟩
          have hcomp : LinearIndependent (ZMod 2) (Subtype.val ∘ ⇑heqv) := by
            have hfeq : (Subtype.val ∘ ⇑heqv) = f := funext fun i ↦ rfl
            rwa [hfeq]
          exact (linearIndependent_equiv heqv).mp hcomp
        · intro u hu v hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact hfcomm i j
      · rintro ⟨_, _, hf, _⟩; exact hf
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
  rw [hcard]
  have hfiber : ∀ s ∈ Sunord, (Sord.filter fun f ↦ Finset.univ.image f = s).card = r.factorial := by
    intro s hs
    obtain ⟨hcard_s, hli_s, hcomm_s⟩ := Set.mem_toFinset.mp hs
    have hbij : (Sord.filter fun f ↦ Finset.univ.image f = s).card =
        Fintype.card (Fin r ≃ s) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun f hf ↦ Equiv.ofBijective
          (fun i ↦ ⟨f i, by
            rw [← (Finset.mem_filter.mp hf).2]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
          ⟨fun i j hEq ↦ (Set.mem_toFinset.mp (Finset.mem_filter.mp hf).1).1.injective
              (congrArg Subtype.val hEq),
           fun ⟨v, hv⟩ ↦ by
            rw [← (Finset.mem_filter.mp hf).2] at hv
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
            exact ⟨i, rfl⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro f₁ _ f₂ _ hEq
        funext i
        exact congrArg Subtype.val (Equiv.congr_fun hEq i)
      · intro e _
        refine ⟨fun i ↦ (e i).1, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact (linearIndependent_equiv e).mpr hli_s
        · intro i j; exact hcomm_s (e i).1 (e i).2 (e j).1 (e j).2
        · ext v
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (e i).2
          · intro hv; exact ⟨e.symm ⟨v, hv⟩, by simp⟩
        · apply Equiv.ext; intro i; exact Subtype.ext rfl
    rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hcard_s])), Fintype.card_fin]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Appendix Lemma 2 (`lem:helper2`, `eq:helper2`, `main.tex:538-545`)**:
For `1 ≤ n` and `r ≤ n`, the number of distinct unordered sets of `r` independent commuting
`n`-qubit Paulis (modulo phase factors) equals
`(1 / r!) * ∏ k < r, (4 ^ n / 2 ^ k - 2 ^ k)`. -/
theorem lem_helper2 (n r : ℕ) (hr : r ≤ n) :
    ((commIndepPauliSets n r).ncard : ℝ) =
      (1 / (r.factorial : ℝ)) *
        ∏ k ∈ Finset.range r, ((4 : ℝ) ^ n / (2 : ℝ) ^ k - (2 : ℝ) ^ k) := by
  have hnat := factorial_mul_ncard_commIndepPauliSets n r hr
  have hcast : ((r.factorial * (commIndepPauliSets n r).ncard : ℕ) : ℝ) =
      ((∏ k ∈ Finset.range r, (4 ^ n / 2 ^ k - 2 ^ k) : ℕ) : ℝ) := congrArg Nat.cast hnat
  push_cast at hcast
  have hprod : (∏ k ∈ Finset.range r, (((4 ^ n / 2 ^ k - 2 ^ k : ℕ) : ℝ))) =
      ∏ k ∈ Finset.range r, ((4 : ℝ) ^ n / (2 : ℝ) ^ k - (2 : ℝ) ^ k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hklt : k < r := Finset.mem_range.mp hk
    have h4 : 4 ^ n = 2 ^ k * 2 ^ (2 * n - k) := by
      calc 4 ^ n = (2 ^ 2) ^ n := by norm_num
        _ = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
        _ = 2 ^ (k + (2 * n - k)) := by congr 1; omega
        _ = 2 ^ k * 2 ^ (2 * n - k) := pow_add 2 k (2 * n - k)
    have hdiv : 4 ^ n / 2 ^ k = 2 ^ (2 * n - k) := by
      rw [h4, Nat.mul_div_right _ (pow_pos (by decide) k)]
    have hle : 2 ^ k ≤ 4 ^ n / 2 ^ k := by
      rw [hdiv]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.cast_sub hle, hdiv]
    have h4r : (4 : ℝ) ^ n / (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * n - k) := by
      have h4' : (4 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * n - k) := by exact_mod_cast h4
      rw [h4', mul_div_cancel_left₀ _ (pow_ne_zero k (by norm_num))]
    rw [h4r]
    push_cast
    rfl
  rw [hprod] at hcast
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [← hcast, one_div, inv_mul_cancel_left₀ hfac_ne]

end AppendixLemmas2And3

section Theorem4LowerBound

/-- **Theorem 4 (`thm:lower-bound`, `main.tex:292-298`, proof `main.tex:559-585`)**:
Consider the gate set `{CNOT, H, S, I}` on `n ≥ 2` qubits, and let `𝒰 = cliffordReachable n d` be
the set of distinct Clifford unitaries obtainable by `d` applications of gates from this set.
For any `r ≤ n`, whenever
`d < (∑ k < r, log₂ (1 + 2 ^ (n - k))) / log₂ (n ^ 2 + n + 1)`,
there exists a set `S` of `r` independent commuting `n`-qubit Pauli strings (none equal modulo
phase factors) that are not simultaneously diagonalized upon conjugation by any unitary `U ∈ 𝒰`. -/
theorem clifford_diagonalization_lower_bound {n r d : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (hd : (d : ℝ) <
      (∑ k ∈ Finset.range r, Real.logb 2 (1 + (2 : ℝ) ^ (n - k))) /
        Real.logb 2 ((n : ℝ) ^ 2 + n + 1)) :
    ∃ S : Finset (PauliOp (Fin n)),
      S.card = r ∧
      Set.InjOn PauliOp.symplecticVec (S : Set (PauliOp (Fin n))) ∧
      (∀ P ∈ S, ∀ Q ∈ S, Commute P Q) ∧
      LinearIndependent (ZMod 2) (fun P : S ↦ P.1.symplecticVec) ∧
      ∀ U ∈ cliffordReachable n d, ¬ ∀ P ∈ S, IsDiagonalizedBy U P := by
  classical
  -- Step 1: Exponentiate the logarithmic inequality to `(n^2 + n + 1)^d < ∏_{k<r} (1 + 2^(n-k))`.
  have hbase_gt1 : (1 : ℝ) < (n : ℝ) ^ 2 + n + 1 := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) ^ 2 + n + 1) :=
    Real.logb_pos (by norm_num) hbase_gt1
  have hmul_lt : (d : ℝ) * Real.logb 2 ((n : ℝ) ^ 2 + n + 1) <
      ∑ k ∈ Finset.range r, Real.logb 2 (1 + (2 : ℝ) ^ (n - k)) :=
    (lt_div_iff₀ hlog_pos).mp hd
  have hprod_pos : ∀ k ∈ Finset.range r, (1 + (2 : ℝ) ^ (n - k)) ≠ 0 := by
    intro k _; positivity
  have hlog_lhs : (d : ℝ) * Real.logb 2 ((n : ℝ) ^ 2 + n + 1) =
      Real.logb 2 (((n : ℝ) ^ 2 + n + 1) ^ d) := by
    rw [Real.logb_pow]
  have hlog_rhs : (∑ k ∈ Finset.range r, Real.logb 2 (1 + (2 : ℝ) ^ (n - k))) =
      Real.logb 2 (∏ k ∈ Finset.range r, (1 + (2 : ℝ) ^ (n - k))) :=
    (Real.logb_prod (Finset.range r) (fun k ↦ 1 + (2 : ℝ) ^ (n - k)) hprod_pos).symm
  rw [hlog_lhs, hlog_rhs] at hmul_lt
  have hpow_lt_real : (((n : ℝ) ^ 2 + n + 1) ^ d) <
      ∏ k ∈ Finset.range r, (1 + (2 : ℝ) ^ (n - k)) := by
    have hpos1 : 0 < ((n : ℝ) ^ 2 + n + 1) ^ d := by positivity
    have hpos2 : 0 < ∏ k ∈ Finset.range r, (1 + (2 : ℝ) ^ (n - k)) :=
      Finset.prod_pos fun k _ ↦ by positivity
    exact (Real.logb_lt_logb_iff (by norm_num) hpos1 hpos2).mp hmul_lt
  -- Step 2: Multiply by `∏_{k<r} (2^n - 2^k)` to obtain the exact `ℕ` counting inequality.
  have hpow_lt_nat : (n ^ 2 + n + 1) ^ d < ∏ k ∈ Finset.range r, (1 + 2 ^ (n - k)) := by
    exact_mod_cast hpow_lt_real
  have hfactor_id : ∀ k ∈ Finset.range r,
      (1 + 2 ^ (n - k)) * (2 ^ n - 2 ^ k) = 4 ^ n / 2 ^ k - 2 ^ k := by
    intro k hk
    have hklt : k < r := Finset.mem_range.mp hk
    have h4 : 4 ^ n = 2 ^ k * 2 ^ (2 * n - k) := by
      calc 4 ^ n = (2 ^ 2) ^ n := by norm_num
        _ = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
        _ = 2 ^ (k + (2 * n - k)) := by congr 1; omega
        _ = 2 ^ k * 2 ^ (2 * n - k) := pow_add 2 k (2 * n - k)
    have hdiv : 4 ^ n / 2 ^ k = 2 ^ (2 * n - k) := by
      rw [h4, Nat.mul_div_right _ (pow_pos (by decide) k)]
    rw [hdiv]
    have hpow_n : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
      rw [← pow_add]; congr 1; omega
    have hpow_2n : 2 ^ (2 * n - k) = 2 ^ k * (2 ^ (n - k) * 2 ^ (n - k)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    zify [Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k ≤ n by omega),
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k ≤ 2 * n - k by omega)]
    have hpow_n_z : ((2 : ℤ) ^ n) = (2 : ℤ) ^ k * (2 : ℤ) ^ (n - k) := by exact_mod_cast hpow_n
    have hpow_2n_z : ((2 : ℤ) ^ (2 * n - k)) =
        (2 : ℤ) ^ k * ((2 : ℤ) ^ (n - k) * (2 : ℤ) ^ (n - k)) := by exact_mod_cast hpow_2n
    rw [hpow_n_z, hpow_2n_z]
    ring
  have hdiag_pos : 0 < ∏ k ∈ Finset.range r, (2 ^ n - 2 ^ k) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    have hklt : k < r := Finset.mem_range.mp hk
    have hlt : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hprod_lt : (n ^ 2 + n + 1) ^ d * ∏ k ∈ Finset.range r, (2 ^ n - 2 ^ k) <
      ∏ k ∈ Finset.range r, (4 ^ n / 2 ^ k - 2 ^ k) := by
    calc (n ^ 2 + n + 1) ^ d * ∏ k ∈ Finset.range r, (2 ^ n - 2 ^ k)
        < (∏ k ∈ Finset.range r, (1 + 2 ^ (n - k))) * ∏ k ∈ Finset.range r, (2 ^ n - 2 ^ k) :=
          Nat.mul_lt_mul_of_pos_right hpow_lt_nat hdiag_pos
      _ = ∏ k ∈ Finset.range r, ((1 + 2 ^ (n - k)) * (2 ^ n - 2 ^ k)) :=
          (Finset.prod_mul_distrib).symm
      _ = ∏ k ∈ Finset.range r, (4 ^ n / 2 ^ k - 2 ^ k) :=
          Finset.prod_congr rfl hfactor_id
  -- Step 3: For each `U ∈ 𝒰`, count the sets in `commIndepPauliSets n r` diagonalized by `U`.
  obtain ⟨hU_fin, hU_card⟩ := cliffordReachable_finite_and_ncard_le n d
  let Ufin : Finset (Matrix.unitaryGroup (Fin n → Bool) ℂ) := hU_fin.toFinset
  let diagSetsFor : Matrix.unitaryGroup (Fin n → Bool) ℂ →
      Finset (Finset (Fin n → ZMod 2 × ZMod 2)) := fun U ↦
    (commIndepPauliSets n r).toFinset.filter fun s ↦
      ∀ v ∈ s, IsDiagonalizedBy U (PauliOp.ofLocalFactors 0 v)
  have hdiag_le : ∀ U ∈ Ufin,
      r.factorial * (diagSetsFor U).card ≤ ∏ k ∈ Finset.range r, (2 ^ n - 2 ^ k) := by
    intro U hU
    have hUmem : U ∈ cliffordReachable n d := hU_fin.mem_toFinset.mp hU
    let Uc : CliffordGroup n := ⟨U, cliffordReachable_subset_cliffordGroup n d hUmem⟩
    have hcard_le : (diagSetsFor U).card ≤ (indepSubsets (diagSymplecticSubspace Uc) r).ncard := by
      let W := diagSymplecticSubspace Uc
      let target : Finset (Finset W) := (indepSubsets W r).toFinset
      rw [show (indepSubsets W r).ncard = target.card by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]]
      refine Finset.card_le_card_of_injOn (fun s ↦ s.image (fun v ↦
        if hv : v ∈ W then ⟨v, hv⟩ else 0)) ?_ ?_
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset] at hs
        obtain ⟨⟨hcards, hlis, _⟩, hdiag_s⟩ := hs
        rw [Finset.mem_coe, Set.mem_toFinset]
        have hmemW : ∀ v ∈ s, v ∈ W :=
          fun v hv ↦ (mem_diagSymplecticSubspace_iff Uc v).mpr (hdiag_s v hv)
        have hcard_img : (s.image (fun v ↦ if hv : v ∈ W then (⟨v, hv⟩ : W) else 0)).card = r := by
          rw [Finset.card_image_of_injOn, hcards]
          intro v₁ hv₁ v₂ hv₂ hEq
          simp only [hmemW v₁ hv₁, hmemW v₂ hv₂, ↓reduceDIte] at hEq
          exact congrArg Subtype.val hEq
        refine ⟨hcard_img, ?_⟩
        let img := s.image (fun v ↦ if hv : v ∈ W then (⟨v, hv⟩ : W) else 0)
        have hsub_val : LinearIndependent (ZMod 2)
            (fun x : img ↦ (x.1 : Fin n → ZMod 2 × ZMod 2)) := by
          let e : img ≃ s :=
            Equiv.ofBijective
              (fun x ↦ ⟨x.1.1, by
                obtain ⟨v, hv, hxv⟩ := Finset.mem_image.mp x.2
                simp only [hmemW v hv, ↓reduceDIte] at hxv
                rw [← hxv]; exact hv⟩)
              ⟨fun x₁ x₂ hEq ↦ Subtype.ext (Subtype.ext (congrArg (fun z : s ↦ z.1) hEq)),
               fun ⟨v, hv⟩ ↦ ⟨⟨⟨v, hmemW v hv⟩, by
                refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
                simp [hmemW v hv]⟩, rfl⟩⟩
          have hfn : (fun x : img ↦ (x.1 : Fin n → ZMod 2 × ZMod 2)) =
              ((↑) : s → Fin n → ZMod 2 × ZMod 2) ∘ ⇑e :=
            funext fun _ ↦ rfl
          rw [hfn]
          exact (linearIndependent_equiv e).mpr hlis
        exact hsub_val.of_comp W.subtype
      · intro s₁ hs₁ s₂ hs₂ hEq
        dsimp only at hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
        have h1 : ∀ v ∈ s₁, v ∈ W :=
          fun v hv ↦ (mem_diagSymplecticSubspace_iff Uc v).mpr (hs₁.2 v hv)
        have h2 : ∀ v ∈ s₂, v ∈ W :=
          fun v hv ↦ (mem_diagSymplecticSubspace_iff Uc v).mpr (hs₂.2 v hv)
        ext v
        constructor <;> intro hv
        · have hmem : (⟨v, h1 v hv⟩ : W) ∈
              s₁.image (fun u ↦ if hu : u ∈ W then (⟨u, hu⟩ : W) else 0) :=
            Finset.mem_image.mpr ⟨v, hv, by simp [h1 v hv]⟩
          rw [hEq] at hmem
          obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hmem
          simp only [h2 u hu, ↓reduceDIte] at huv
          have hvu : u = v := congrArg Subtype.val huv
          rwa [← hvu]
        · have hmem : (⟨v, h2 v hv⟩ : W) ∈
              s₂.image (fun u ↦ if hu : u ∈ W then (⟨u, hu⟩ : W) else 0) :=
            Finset.mem_image.mpr ⟨v, hv, by simp [h2 v hv]⟩
          rw [← hEq] at hmem
          obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hmem
          simp only [h1 u hu, ↓reduceDIte] at huv
          have hvu : u = v := congrArg Subtype.val huv
          rwa [← hvu]
    calc r.factorial * (diagSetsFor U).card
        ≤ r.factorial * (indepSubsets (diagSymplecticSubspace Uc) r).ncard :=
          Nat.mul_le_mul_left _ hcard_le
      _ = ∏ k ∈ Finset.range r, (2 ^ n - 2 ^ k) :=
          factorial_mul_ncard_indepSubsets (diagSymplecticSubspace Uc)
            (finrank_diagSymplecticSubspace Uc) r
  -- Step 4: Union bound over all `U ∈ Ufin`.
  let covered := Ufin.biUnion diagSetsFor
  have hcov_card : r.factorial * covered.card < r.factorial * (commIndepPauliSets n r).ncard := by
    rw [factorial_mul_ncard_commIndepPauliSets n r hr]
    have hUfin_card : Ufin.card ≤ (n ^ 2 + n + 1) ^ d := by
      rwa [← Set.ncard_coe_finset, hU_fin.coe_toFinset]
    calc r.factorial * covered.card
        ≤ r.factorial * ∑ U ∈ Ufin, (diagSetsFor U).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ U ∈ Ufin, r.factorial * (diagSetsFor U).card := Finset.mul_sum ..
      _ ≤ ∑ _U ∈ Ufin, ∏ k ∈ Finset.range r, (2 ^ n - 2 ^ k) :=
          Finset.sum_le_sum fun U hU ↦ hdiag_le U hU
      _ = Ufin.card * ∏ k ∈ Finset.range r, (2 ^ n - 2 ^ k) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n ^ 2 + n + 1) ^ d * ∏ k ∈ Finset.range r, (2 ^ n - 2 ^ k) :=
          Nat.mul_le_mul_right _ hUfin_card
      _ < ∏ k ∈ Finset.range r, (4 ^ n / 2 ^ k - 2 ^ k) := hprod_lt
  have hcov_lt : covered.card < (commIndepPauliSets n r).toFinset.card := by
    have h1 : covered.card < (commIndepPauliSets n r).ncard :=
      Nat.lt_of_mul_lt_mul_left hcov_card
    have h2 : (commIndepPauliSets n r).ncard = (commIndepPauliSets n r).toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    omega
  have hnot_sub : ¬ (commIndepPauliSets n r).toFinset ⊆ covered := fun hsub ↦
    not_lt_of_ge (Finset.card_le_card hsub) hcov_lt
  obtain ⟨s, hs_mem, hs_not_cov⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨hs_card, hs_li, hs_comm⟩ := Set.mem_toFinset.mp hs_mem
  -- Step 5: Lift `s : Finset (Fin n → ZMod 2 × ZMod 2)` to `S : Finset (PauliOp (Fin n))`.
  let S : Finset (PauliOp (Fin n)) := s.image (PauliOp.ofLocalFactors 0)
  have hinj_loc : Function.Injective (PauliOp.ofLocalFactors (ι := Fin n) 0) := fun u v h ↦ by
    have := congrArg PauliOp.symplecticVec h
    simpa using this
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj_loc, hs_card]
  · intro P hP Q hQ hPQ
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hQ
    rw [PauliOp.symplecticVec_ofLocalFactors, PauliOp.symplecticVec_ofLocalFactors] at hPQ
    rw [hPQ]
  · intro P hP Q hQ
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hQ
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticVec_ofLocalFactors,
      PauliOp.symplecticVec_ofLocalFactors]
    exact hs_comm u hu v hv
  · let e : S ≃ s :=
      Equiv.ofBijective
        (fun P ↦ ⟨P.1.symplecticVec, by
          obtain ⟨v, hv, hvP⟩ := Finset.mem_image.mp P.2
          rw [← hvP, PauliOp.symplecticVec_ofLocalFactors]
          exact hv⟩)
        ⟨fun P₁ P₂ hEq ↦ by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp P₁.2
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp P₂.2
          have h1 := congrArg Subtype.val hEq
          dsimp only at h1
          rw [← hu, ← hv, PauliOp.symplecticVec_ofLocalFactors,
            PauliOp.symplecticVec_ofLocalFactors] at h1
          exact Subtype.ext (by rw [← hu, ← hv, h1]),
         fun ⟨v, hv⟩ ↦ ⟨⟨PauliOp.ofLocalFactors 0 v, Finset.mem_image_of_mem _ hv⟩,
          Subtype.ext (PauliOp.symplecticVec_ofLocalFactors 0 v)⟩⟩
    exact (linearIndependent_equiv e).mpr hs_li
  · intro U hU hdiag
    apply hs_not_cov
    rw [Finset.mem_biUnion]
    refine ⟨U, hU_fin.mem_toFinset.mpr hU, Finset.mem_filter.mpr ⟨hs_mem, ?_⟩⟩
    intro v hv
    exact hdiag (PauliOp.ofLocalFactors 0 v) (Finset.mem_image_of_mem _ hv)

/-- Concrete non-vacuity witness for Theorem 4 (`thm:lower-bound`): for `n = 2`, `r = 2`, `d = 1`,
the logarithmic hypothesis `1 < (log₂ 5 + log₂ 3) / log₂ 7` holds (since `7 < 15`), so `1`-gate
Clifford circuits cannot simultaneously diagonalize all pairs of independent commuting `2`-qubit
Pauli strings. -/
theorem clifford_diagonalization_lower_bound_witness :
    (1 : ℝ) <
      (∑ k ∈ Finset.range 2, Real.logb 2 (1 + (2 : ℝ) ^ (2 - k))) /
        Real.logb 2 ((2 : ℝ) ^ 2 + 2 + 1) := by
  have hlog7 : 0 < Real.logb 2 ((2 : ℝ) ^ 2 + 2 + 1) :=
    Real.logb_pos (by norm_num) (by norm_num)
  rw [lt_div_iff₀ hlog7, one_mul, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num only
  rw [← Real.logb_mul (by norm_num) (by norm_num)]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end Theorem4LowerBound

end Papers.arxiv_2312_11840
