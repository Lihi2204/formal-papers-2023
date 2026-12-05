module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miquel Ortega, Juanjo Rué, Oriol Serra,
   "Product-free sets in the free group", arXiv:2302.03748, https://arxiv.org/abs/2302.03748,
   DOI: https://doi.org/10.1112/mtk.12255. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProductFree
public import Papers.arxiv_2302_03748.LayerMeasure

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2302_03748.SemigroupBound
import Papers.arxiv_2302_03748.Tightness
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Sharp Upper Density Bounds for Strongly $k$-Product-Free Sets in Free Groups

This module formalizes the cyclically reduced conjugation reduction, main sharp density theorems,
the Łuczak–Schoen $k$-product-free density conjecture, and sharpness/separation witnesses on
`FreeGroup α` for `kproductfree.tex`:

1. **Cyclically reduced conjugation decomposition (`FG.IsAdmissibleConjTriple`, `FG.conjPiece`)**:
   Every non-identity word `g ∈ FreeGroup α` belongs to a unique conjugation piece
   `conjPiece w x y = {w * c * w⁻¹ | c ∈ endpointSubsemigroup x y \ {1}}` indexed by an admissible
   triple `(w, x, y)` where `w * c * w⁻¹` admits no cancellation.
2. **Exact measure scaling, tail decay, and finite-prefix reduction**: Conjugation by `w⁻¹`
   preserves strong `k`-product-freeness and scales `(layerMeasure α).real` on `conjPiece w x y`
   by `((2 * |α| - 1) ^ (2 * |w|))⁻¹`. For `|α| = 1` every admissible triple has `w = 1`; for
   `|α| ≥ 2` the conjugator tail `|w| > ℓ₀` has uniformly small relative measure in every ball
   `ballSet α n`. Applying the endpoint-subsemigroup bound on the finitely many pieces `|w| ≤ ℓ₀`
   completes the reduction.
3. **Main theorems**: Every strongly `k`-product-free subset (`k ≥ 2`) of `FreeGroup α` over a
   finite alphabet `α` has upper asymptotic density at most `1 / k`; in particular every
   product-free subset has upper asymptotic density at most `1 / 2`.
4. **Conjecture and non-vacuity/sharpness witnesses**: Formalizes the $k$-product-free upper
   density conjecture `1 / Nat.leastNonDivisorPred k` (proved at `k = 2`), exact attainment at
   every `k ≥ 2` on nonempty finite alphabets, unconditional non-degenerate joint-hypothesis
   witnesses on `FreeGroup (Fin 2)`, and separation on `FreeGroup (Fin 2)` at `k = 4` showing that
   strong `k`-product-freeness is strictly needed.

## Main declarations

- `FG.IsAdmissibleConjTriple`, `FG.isAdmissibleConjTriple_def`,
  `FG.isAdmissibleConjTriple_iff`, `FG.conjPiece`, `FG.conjPiece_def`,
  `FG.mem_conjPiece_iff`, `FG.mem_conjPiece_iff_conj_inv_mem`,
  `FG.conj_inv_image_conjPiece`.
- `FG.IsAdmissibleConjTriple.reducedWord_conj`,
  `FG.isAdmissibleConjTriple_iff_forall_reducedWord_conj`,
  `FG.IsAdmissibleConjTriple.wordLen_conj`,
  `FG.IsAdmissibleConjTriple.wordLen_eq_of_mem_conjPiece`,
  `FG.IsAdmissibleConjTriple.eq_one_of_subsingleton`,
  `FG.existsUnique_isAdmissibleConjTriple_mem_conjPiece`,
  `FG.pairwiseDisjoint_conjPiece`, `FG.biUnion_conjPiece_eq_compl_one`.
- `FG.isStronglyMulFree_conj_inv_image_inter_conjPiece`,
  `FG.conj_inv_image_inter_conjPiece_subset`,
  `FG.layerMeasure_real_inter_ballSet_of_subset_conjPiece`,
  `FG.exists_tail_conjPiece_layerMeasure_real_le`,
  `FG.eventually_finite_conjPiece_layerMeasure_real_le`.
- `FG.upperLayerDensity_le_inv_of_isStronglyMulFree`,
  `FG.upperLayerDensity_le_half_of_isMulFree`.
- `FG.KProductFreeDensityConjectureAt`, `FG.KProductFreeDensityConjecture`,
  `FG.kProductFreeDensityConjectureAt_def`, `FG.kProductFreeDensityConjecture_def`,
  `FG.kProductFreeDensityConjectureAt_iff`, `FG.kProductFreeDensityConjecture_iff`,
  `FG.kProductFreeDensityConjectureAt_two`.
- `FG.exists_isStronglyMulFree_upperLayerDensity_eq`,
  `FG.exists_isMulFree_upperLayerDensity_eq_half`,
  `FG.exists_isKMulFree_four_upperLayerDensity_gt_quarter`,
  `FG.nonvacuity_upperLayerDensity_le_inv_of_isStronglyMulFree`,
  `FG.nonvacuity_upperLayerDensity_le_half_of_isMulFree`.

## Source correspondence

Corresponds to `kproductfree.tex`:
-  (Section 2): `FG.IsAdmissibleConjTriple`,
  `FG.conjPiece`, `FG.existsUnique_isAdmissibleConjTriple_mem_conjPiece`,
  `FG.pairwiseDisjoint_conjPiece`, `FG.biUnion_conjPiece_eq_compl_one`,
  `FG.layerMeasure_real_inter_ballSet_of_subset_conjPiece`,
  `FG.exists_tail_conjPiece_layerMeasure_real_le`,
  `FG.eventually_finite_conjPiece_layerMeasure_real_le`.
-  (Section 1 & Section 2):
  `FG.upperLayerDensity_le_inv_of_isStronglyMulFree`,
  `FG.exists_isStronglyMulFree_upperLayerDensity_eq`,
  `FG.nonvacuity_upperLayerDensity_le_inv_of_isStronglyMulFree`.
-  (Section 1): `FG.upperLayerDensity_le_half_of_isMulFree`,
  `FG.exists_isMulFree_upperLayerDensity_eq_half`,
  `FG.nonvacuity_upperLayerDensity_le_half_of_isMulFree`.
-  (Section 4): `FG.KProductFreeDensityConjectureAt`,
  `FG.KProductFreeDensityConjecture`, `FG.kProductFreeDensityConjectureAt_two`,
  `FG.exists_isKMulFree_four_upperLayerDensity_gt_quarter`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2302_03748

open scoped FG

namespace FG

open _root_.FreeGroup

/-! ### 1. Cyclically Reduced Conjugation Decomposition -/

section ConjugationDecomposition

variable {α : Type*}

/-- A triple `(w, x, y)` in `FreeGroup α` is an *admissible conjugation triple* if
`x, y ∈ signedAlphabet α`, `x ≠ y⁻¹`, and neither join in `w * c * w⁻¹` cancels for words `c`
starting with `x` and ending with `y`. -/
def IsAdmissibleConjTriple (w x y : FreeGroup α) : Prop :=
  x ∈ signedAlphabet α ∧ y ∈ signedAlphabet α ∧ x ≠ y⁻¹ ∧
    ∀ a ∈ (reducedWord w).getLast?,
      (a.1, !a.2) ∉ (reducedWord x).head? ∧ a ∉ (reducedWord y).getLast?

/-- Definitional unfolding of `IsAdmissibleConjTriple`. -/
lemma isAdmissibleConjTriple_def (w x y : FreeGroup α) :
    IsAdmissibleConjTriple w x y =
      (x ∈ signedAlphabet α ∧ y ∈ signedAlphabet α ∧ x ≠ y⁻¹ ∧
        ∀ a ∈ (reducedWord w).getLast?,
          (a.1, !a.2) ∉ (reducedWord x).head? ∧ a ∉ (reducedWord y).getLast?) := rfl

@[grind =]
lemma isAdmissibleConjTriple_iff {w x y : FreeGroup α} :
    IsAdmissibleConjTriple w x y ↔
      x ∈ signedAlphabet α ∧ y ∈ signedAlphabet α ∧ x ≠ y⁻¹ ∧
        ∀ a ∈ (reducedWord w).getLast?,
          (a.1, !a.2) ∉ (reducedWord x).head? ∧ a ∉ (reducedWord y).getLast? := Iff.rfl

/-- The conjugation piece `{w * c * w⁻¹ | c ∈ endpointSubsemigroup x y \ {1}}` associated with
`(w, x, y)` in `FreeGroup α`. -/
def conjPiece (w x y : FreeGroup α) : Set (FreeGroup α) :=
  {g : FreeGroup α | ∃ c ∈ endpointSubsemigroup x y \ {1}, w * c * w⁻¹ = g}

/-- Definitional unfolding of `conjPiece`. -/
lemma conjPiece_def (w x y : FreeGroup α) :
    conjPiece w x y =
      {g : FreeGroup α | ∃ c ∈ endpointSubsemigroup x y \ {1}, w * c * w⁻¹ = g} := rfl

@[simp, grind =]
lemma mem_conjPiece_iff {w x y g : FreeGroup α} :
    g ∈ conjPiece w x y ↔ ∃ c ∈ endpointSubsemigroup x y \ {1}, w * c * w⁻¹ = g := Iff.rfl

/-- Membership in `conjPiece w x y` is equivalent to `MulAut.conj w⁻¹ g` lying in
`endpointSubsemigroup x y \ {1}`. -/
theorem mem_conjPiece_iff_conj_inv_mem {w x y g : FreeGroup α} :
    g ∈ conjPiece w x y ↔ MulAut.conj w⁻¹ g ∈ endpointSubsemigroup x y \ {1} := by
  rw [mem_conjPiece_iff]
  refine ⟨fun ⟨c, hc, hwc⟩ ↦ hwc ▸ by simpa [mul_assoc] using hc,
    fun h ↦ ⟨MulAut.conj w⁻¹ g, h, by simp [mul_assoc]⟩⟩

/-- Conjugating `conjPiece w x y` by `w⁻¹` recovers `endpointSubsemigroup x y \ {1}`. -/
theorem conj_inv_image_conjPiece (w x y : FreeGroup α) :
    MulAut.conj w⁻¹ '' conjPiece w x y = endpointSubsemigroup x y \ {1} := by
  ext c; simp only [Set.mem_image, mem_conjPiece_iff_conj_inv_mem]
  exact ⟨fun ⟨_, hg, hgc⟩ ↦ hgc ▸ hg,
    fun hc ↦ ⟨MulAut.conj w c, by simpa [mul_assoc] using hc, by simp [mul_assoc]⟩⟩

private lemma reducedWord_ne_nil_of_ne_one {c : FreeGroup α} (hc : c ≠ 1) :
    (reducedWord c) ≠ [] := fun hnil ↦
  hc (reducedWord_injective (hnil.trans reducedWord_one.symm))

private lemma letter_ne_inv_of_ne_inv {x y : FreeGroup α} {px py : α × Bool}
    (hpx : (reducedWord x) = [px]) (hpy : (reducedWord y) = [py]) (hxy : x ≠ y⁻¹) :
    px ≠ (py.1, !py.2) := fun heq ↦
  hxy (reducedWord_injective (by rw [hpx, reducedWord_inv, hpy, heq]; rfl))

private lemma head?_and_getLast?_of_mem_endpointSubsemigroup {x y c : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α)
    (hc : c ∈ endpointSubsemigroup x y \ {1}) :
    (reducedWord c).head? = (reducedWord x).head? ∧
      (reducedWord c).getLast? = (reducedWord y).getLast? := by
  obtain ⟨px, hpx, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hx
  obtain ⟨py, hpy, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hy
  obtain ⟨hpref, hsuf⟩ := (mem_endpointSubsemigroup_iff.mp hc.1).resolve_left hc.2
  rw [hpx] at hpref ⊢; rw [hpy] at hsuf ⊢
  obtain ⟨t₁, ht₁⟩ := hpref; obtain ⟨t₂, ht₂⟩ := hsuf
  exact ⟨by rw [← ht₁]; rfl, by rw [← ht₂, List.getLast?_append_of_ne_nil _ (by simp)]⟩

/-- If `(w, x, y)` is an admissible conjugation triple and `c ∈ endpointSubsemigroup x y \ {1}`,
then `reducedWord (w * c * w⁻¹) = reducedWord w ++ reducedWord c ++ invRev (reducedWord w)`. -/
theorem IsAdmissibleConjTriple.reducedWord_conj {w x y c : FreeGroup α}
    (h : IsAdmissibleConjTriple w x y) (hc : c ∈ endpointSubsemigroup x y \ {1}) :
    (reducedWord (w * c * w⁻¹)) = (reducedWord w) ++ (reducedWord c) ++ invRev (reducedWord w) := by
  obtain ⟨hx, hy, _, hjoin⟩ := isAdmissibleConjTriple_iff.mp h
  obtain ⟨hhead_eq, hlast_eq⟩ := head?_and_getLast?_of_mem_endpointSubsemigroup hx hy hc
  have hred : IsReduced ((reducedWord w) ++ (reducedWord c) ++ invRev (reducedWord w)) :=
    IsReduced.append_append_invRev (isReduced_reducedWord w) (isReduced_reducedWord c)
      (reducedWord_ne_nil_of_ne_one hc.2)
      (fun a ha ↦ hhead_eq.symm ▸ (hjoin a ha).1)
      (fun a ha ↦ hlast_eq.symm ▸ (hjoin a ha).2)
  have hmk : w * c * w⁻¹ = mk ((reducedWord w) ++ (reducedWord c) ++ invRev (reducedWord w)) := by
    rw [← mul_mk, ← mul_mk, ← inv_mk, mk_reducedWord, mk_reducedWord]
  rw [hmk, reducedWord_mk_of_isReduced hred]

/-- Characterization of `IsAdmissibleConjTriple` by absence of cancellation in `w * c * w⁻¹` for
all `c ∈ endpointSubsemigroup x y \ {1}`. -/
theorem isAdmissibleConjTriple_iff_forall_reducedWord_conj {w x y : FreeGroup α} :
    IsAdmissibleConjTriple w x y ↔
      x ∈ signedAlphabet α ∧ y ∈ signedAlphabet α ∧ x ≠ y⁻¹ ∧
        ∀ c ∈ endpointSubsemigroup x y \ {1},
          reducedWord (w * c * w⁻¹) =
            reducedWord w ++ reducedWord c ++ invRev (reducedWord w) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun c hc ↦ h.reducedWord_conj hc⟩, ?_⟩
  rintro ⟨hx, hy, hxy, hall⟩
  refine ⟨hx, hy, hxy, fun a ha ↦ ?_⟩
  obtain ⟨px, hpx, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hx
  obtain ⟨py, hpy, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hy
  have hpxy := letter_ne_inv_of_ne_inv hpx hpy hxy
  have hpair_red : IsReduced [px, py] := by
    refine List.isChain_cons_cons.mpr ⟨fun h1 ↦ ?_, List.isChain_singleton _⟩
    rcases px with ⟨_, _ | _⟩ <;> rcases py with ⟨_, _ | _⟩ <;> simp_all
  let c : FreeGroup α := mk [px, py]
  have hc_rw : (reducedWord c) = [px, py] := reducedWord_mk_of_isReduced hpair_red
  have hc_mem : c ∈ endpointSubsemigroup x y \ {1} := by
    refine ⟨mem_endpointSubsemigroup_iff.mpr (Or.inr ?_), fun h1 ↦ by
      have := hc_rw.symm.trans (h1 ▸ reducedWord_one); simp at this⟩
    rw [hpx, hpy, hc_rw]; exact ⟨⟨[py], rfl⟩, ⟨[px], rfl⟩⟩
  have hred : IsReduced ((reducedWord w) ++ [px, py] ++ invRev (reducedWord w)) := by
    rw [← hc_rw, ← hall c hc_mem]; exact isReduced_reducedWord _
  have hleft := (List.isChain_append.mp (List.isChain_append.mp hred).1).2.2
  have hright := (List.isChain_append.mp hred).2.2
  constructor
  · intro hmem
    rw [hpx, List.head?_cons, Option.mem_def, Option.some.injEq] at hmem
    have hrel := hleft a ha px (by simp)
    rcases a with ⟨_, _ | _⟩ <;> rcases px with ⟨_, _ | _⟩ <;> simp_all
  · intro hmem
    rw [hpy, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hmem
    have hpy_last : py ∈ ((reducedWord w) ++ [px, py]).getLast? := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp
    have hinv_head : (a.1, !a.2) ∈ (invRev (reducedWord w)).head? := by
      simp only [invRev, List.head?_reverse, List.getLast?_map, Option.mem_def,
        Option.map_eq_some_iff]
      exact ⟨a, Option.mem_def.mp ha, rfl⟩
    have hrel := hright py hpy_last (a.1, !a.2) hinv_head
    rcases a with ⟨_, _ | _⟩ <;> rcases py with ⟨_, _ | _⟩ <;> simp_all

/-- Length additivity `(wordLen (w * c * w⁻¹)) = 2 * (wordLen w) + (wordLen c)` for an admissible
conjugation triple `(w, x, y)` and `c ∈ endpointSubsemigroup x y \ {1}`. -/
theorem IsAdmissibleConjTriple.wordLen_conj {w x y c : FreeGroup α}
    (h : IsAdmissibleConjTriple w x y) (hc : c ∈ endpointSubsemigroup x y \ {1}) :
    (wordLen (w * c * w⁻¹)) = 2 * (wordLen w) + (wordLen c) := by
  simp only [wordLen_def, h.reducedWord_conj hc, List.length_append, invRev_length]
  omega

/-- Length identity `(wordLen g) = 2 * (wordLen w) + (wordLen (MulAut.conj w⁻¹ g))` for
`g ∈ conjPiece w x y` when `(w, x, y)` is an admissible conjugation triple. -/
theorem IsAdmissibleConjTriple.wordLen_eq_of_mem_conjPiece {w x y g : FreeGroup α}
    (h : IsAdmissibleConjTriple w x y) (hg : g ∈ conjPiece w x y) :
    (wordLen g) = 2 * (wordLen w) + (wordLen (MulAut.conj w⁻¹ g)) := by
  obtain ⟨c, hc, rfl⟩ := mem_conjPiece_iff.mp hg
  have hconj : MulAut.conj w⁻¹ (w * c * w⁻¹) = c := by simp [mul_assoc]
  rw [hconj, h.wordLen_conj hc]

/-- Over a subsingleton alphabet (`|α| ≤ 1`), every admissible conjugation triple `(w, x, y)` has
trivial conjugating prefix `w = 1`. -/
theorem IsAdmissibleConjTriple.eq_one_of_subsingleton [Subsingleton α] {w x y : FreeGroup α}
    (h : IsAdmissibleConjTriple w x y) : w = 1 := by
  obtain ⟨hx, hy, hxy, hjoin⟩ := isAdmissibleConjTriple_iff.mp h
  obtain ⟨px, hpx, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hx
  obtain ⟨py, hpy, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hy
  by_contra hw1
  have hw_ne : (reducedWord w) ≠ [] := reducedWord_ne_nil_of_ne_one hw1
  let a : α × Bool := (reducedWord w).getLast hw_ne
  have ha : a ∈ (reducedWord w).getLast? := Option.mem_def.mpr (List.getLast?_eq_some_getLast hw_ne)
  obtain ⟨h1, h2⟩ := hjoin a ha
  rw [hpx, List.head?_cons, Option.mem_def, Option.some.injEq] at h1
  rw [hpy, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at h2
  have hpxy := letter_ne_inv_of_ne_inv hpx hpy hxy
  rcases a with ⟨a₁, ba⟩; rcases px with ⟨x₁, bx⟩; rcases py with ⟨y₁, by_⟩
  have hax : a₁ = x₁ := Subsingleton.elim a₁ x₁
  have hay : a₁ = y₁ := Subsingleton.elim a₁ y₁
  subst hax hay
  cases ba <;> cases bx <;> cases by_ <;> simp_all

private lemma reduceCyclically_of_isCyclicallyReduced [DecidableEq α] {C : List (α × Bool)}
    (hC : IsCyclicallyReduced C) :
    reduceCyclically C = C ∧ reduceCyclically.conjugator C = [] := by
  induction C using List.bidirectionalRec with
  | nil => simp
  | singleton a => simp
  | cons_append a M b _ =>
    have hrel := (isCyclicallyReduced_cons_append_iff.mp hC).2
    have hneg : ¬ (b.1 = a.1 ∧ (!b.2) = a.2) := fun ⟨h1, h2⟩ ↦ by
      have hb := hrel h1
      cases h : b.2 <;> simp_all
    simp only [reduceCyclically.cons_append, reduceCyclically.conjugator.cons_append,
      hneg, ↓reduceIte, List.cons_append, and_self]

private lemma reduceCyclically_append_append_invRev [DecidableEq α] (W : List (α × Bool))
    {C : List (α × Bool)} (hC : IsCyclicallyReduced C) :
    reduceCyclically (W ++ C ++ invRev W) = C ∧
      reduceCyclically.conjugator (W ++ C ++ invRev W) = W := by
  induction W with
  | nil => simpa [invRev] using reduceCyclically_of_isCyclicallyReduced hC
  | cons a W' ih =>
    have hinv : invRev (a :: W') = invRev W' ++ [(a.1, !a.2)] := by simp [invRev]
    have hrew : (a :: W') ++ C ++ invRev (a :: W') =
        a :: ((W' ++ C ++ invRev W') ++ [(a.1, !a.2)]) := by
      rw [hinv, List.cons_append, List.cons_append, ← List.append_assoc]
    rw [hrew, reduceCyclically.cons_append, reduceCyclically.conjugator.cons_append]
    simp only [Bool.not_not, and_self, ↓reduceIte, ih]

private lemma isCyclicallyReduced_of_mem_endpointSubsemigroup {x y c : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hc : c ∈ endpointSubsemigroup x y \ {1}) : IsCyclicallyReduced (reducedWord c) := by
  refine isCyclicallyReduced_iff.mpr ⟨isReduced_reducedWord c, fun a ha b hb h1 ↦ ?_⟩
  obtain ⟨px, hpx, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hx
  obtain ⟨py, hpy, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hy
  obtain ⟨hhead, hlast⟩ := head?_and_getLast?_of_mem_endpointSubsemigroup hx hy hc
  rw [hlast, hpy, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
  rw [hhead, hpx, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
  subst ha hb
  have hpxy := letter_ne_inv_of_ne_inv hpx hpy hxy
  rcases px with ⟨_, _ | _⟩ <;> rcases py with ⟨_, _ | _⟩ <;> simp_all

/-- **Unique cyclically reduced conjugation decomposition**: every non-identity element
`g : FreeGroup α` lies in `conjPiece w x y` for a unique admissible conjugation triple `(w, x, y)`.
-/
theorem existsUnique_isAdmissibleConjTriple_mem_conjPiece {g : FreeGroup α} (hg : g ≠ 1) :
    ∃! p : FreeGroup α × FreeGroup α × FreeGroup α,
      IsAdmissibleConjTriple p.1 p.2.1 p.2.2 ∧ g ∈ conjPiece p.1 p.2.1 p.2.2 := by
  classical
  let L : List (α × Bool) := (reducedWord g)
  let W : List (α × Bool) := reduceCyclically.conjugator L
  let C : List (α × Bool) := reduceCyclically L
  have hdecomp : W ++ C ++ invRev W = L := reduceCyclically.conj_conjugator_reduceCyclically L
  have hL_red : IsReduced L := isReduced_reducedWord g
  have hW_red : IsReduced W :=
    hL_red.infix ⟨[], C ++ invRev W, by rw [List.nil_append, ← List.append_assoc, hdecomp]⟩
  have hC_cyc : IsCyclicallyReduced C := reduceCyclically.isCyclicallyReduced hL_red
  have hC_red : IsReduced C := hC_cyc.isReduced
  have hC_ne : C ≠ [] := by
    change reduceCyclically (reducedWord g) ≠ []
    rw [reducedWord_eq_toWord, Ne, reduceCyclically_toWord_eq_nil_iff]
    exact hg
  let px : α × Bool := C.head hC_ne
  let py : α × Bool := C.getLast hC_ne
  let w : FreeGroup α := mk W
  let c : FreeGroup α := mk C
  let x : FreeGroup α := mk [px]
  let y : FreeGroup α := mk [py]
  have hw_rw : (reducedWord w) = W := reducedWord_mk_of_isReduced hW_red
  have hc_rw : (reducedWord c) = C := reducedWord_mk_of_isReduced hC_red
  have hx_rw : (reducedWord x) = [px] := reducedWord_mk_of_isReduced IsReduced.singleton
  have hy_rw : (reducedWord y) = [py] := reducedWord_mk_of_isReduced IsReduced.singleton
  have hx_mem : x ∈ signedAlphabet α := by
    rw [signedAlphabet_eq_sphereSet_one, mem_sphereSet_iff, wordLen_def, hx_rw]; rfl
  have hy_mem : y ∈ signedAlphabet α := by
    rw [signedAlphabet_eq_sphereSet_one, mem_sphereSet_iff, wordLen_def, hy_rw]; rfl
  have hxy : x ≠ y⁻¹ := by
    intro heq
    have hrw := congrArg reducedWord heq
    rw [hx_rw, reducedWord_inv, hy_rw] at hrw
    have hpx_eq : px = (py.1, !py.2) := List.singleton_injective hrw
    have hrel := (isCyclicallyReduced_iff.mp hC_cyc).2 py
      (Option.mem_def.mpr (List.getLast?_eq_some_getLast hC_ne)) px
      (Option.mem_def.mpr (List.head?_eq_some_head hC_ne))
    rcases px with ⟨_, _ | _⟩ <;> rcases py with ⟨_, _ | _⟩ <;> simp_all
  have hadm : IsAdmissibleConjTriple w x y := by
    refine ⟨hx_mem, hy_mem, hxy, fun a ha ↦ ?_⟩
    rw [hw_rw] at ha
    have hred_all : IsReduced (W ++ C ++ invRev W) := hdecomp ▸ hL_red
    have hleft := (List.isChain_append.mp (List.isChain_append.mp hred_all).1).2.2
    have hright := (List.isChain_append.mp hred_all).2.2
    constructor
    · intro hmem
      rw [hx_rw, List.head?_cons, Option.mem_def, Option.some.injEq] at hmem
      have hrel := hleft a ha px (Option.mem_def.mpr (List.head?_eq_some_head hC_ne))
      rcases a with ⟨_, _ | _⟩ <;> rcases px with ⟨_, _ | _⟩ <;> simp_all
    · intro hmem
      rw [hy_rw, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hmem
      have hpy_last : py ∈ (W ++ C).getLast? := by
        rw [List.getLast?_append_of_ne_nil _ hC_ne]
        exact Option.mem_def.mpr (List.getLast?_eq_some_getLast hC_ne)
      have hinv_head : (a.1, !a.2) ∈ (invRev W).head? := by
        simp only [invRev, List.head?_reverse, List.getLast?_map, Option.mem_def,
          Option.map_eq_some_iff]
        exact ⟨a, Option.mem_def.mp ha, rfl⟩
      have hrel := hright py hpy_last (a.1, !a.2) hinv_head
      rcases a with ⟨_, _ | _⟩ <;> rcases py with ⟨_, _ | _⟩ <;> simp_all
  have hc_mem : c ∈ endpointSubsemigroup x y \ {1} := by
    refine ⟨mem_endpointSubsemigroup_iff.mpr (Or.inr ?_), fun h1 ↦
      hC_ne (hc_rw.symm.trans (h1 ▸ reducedWord_one))⟩
    rw [hx_rw, hy_rw, hc_rw]
    exact ⟨⟨C.tail, by simp [px]⟩,
      ⟨C.dropLast, by simpa [py] using List.dropLast_append_getLast hC_ne⟩⟩
  have hg_mem : g ∈ conjPiece w x y := by
    refine mem_conjPiece_iff.mpr ⟨c, hc_mem, ?_⟩
    dsimp only [w, c]
    rw [inv_mk, mul_mk, mul_mk, hdecomp, mk_reducedWord]
  refine ⟨(w, x, y), ⟨hadm, hg_mem⟩, ?_⟩
  rintro ⟨w', x', y'⟩ ⟨hadm', hg'⟩
  obtain ⟨c', hc', hwc'⟩ := mem_conjPiece_iff.mp hg'
  have hcyc' : IsCyclicallyReduced (reducedWord c') :=
    isCyclicallyReduced_of_mem_endpointSubsemigroup hadm'.1 hadm'.2.1 hadm'.2.2.1 hc'
  have hL_eq : L = (reducedWord w') ++ (reducedWord c') ++ invRev (reducedWord w') := by
    dsimp only [L]; rw [← hwc', hadm'.reducedWord_conj hc']
  obtain ⟨hC_eq, hW_eq⟩ := reduceCyclically_append_append_invRev (reducedWord w') hcyc'
  have hC' : C = (reducedWord c') := by dsimp only [C]; rw [hL_eq, hC_eq]
  have hW' : W = (reducedWord w') := by dsimp only [W]; rw [hL_eq, hW_eq]
  have hw_eq : w' = w := reducedWord_injective (hW'.symm.trans hw_rw.symm)
  obtain ⟨hhead', hlast'⟩ := head?_and_getLast?_of_mem_endpointSubsemigroup hadm'.1 hadm'.2.1 hc'
  obtain ⟨px', hpx', -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hadm'.1
  obtain ⟨py', hpy', -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hadm'.2.1
  have hx_eq : x' = x := by
    have h1 : some px' = some px := by
      rw [← List.head?_cons (a := px') (l := []), ← hpx', ← hhead', ← hC',
        List.head?_eq_some_head hC_ne]
    exact reducedWord_injective (by rw [hpx', hx_rw, Option.some.inj h1])
  have hy_eq : y' = y := by
    have h1 : some py' = some py := by
      rw [← List.getLast?_singleton (a := py'), ← hpy', ← hlast', ← hC',
        List.getLast?_eq_some_getLast hC_ne]
    exact reducedWord_injective (by rw [hpy', hy_rw, Option.some.inj h1])
  exact Prod.ext hw_eq (Prod.ext hx_eq hy_eq)

/-- Conjugation pieces indexed by distinct admissible triples are pairwise disjoint. -/
theorem pairwiseDisjoint_conjPiece :
    ({p : FreeGroup α × FreeGroup α × FreeGroup α |
      IsAdmissibleConjTriple p.1 p.2.1 p.2.2}).PairwiseDisjoint
        (fun p ↦ conjPiece p.1 p.2.1 p.2.2) := fun p₁ hp₁ p₂ hp₂ hne ↦
  Set.disjoint_left.mpr fun g hg₁ hg₂ ↦ by
    have hg1 : g ≠ 1 := by
      obtain ⟨c, hc, rfl⟩ := mem_conjPiece_iff.mp hg₁
      exact fun h1 ↦ hc.2 (by simpa [mul_assoc] using congrArg (MulAut.conj p₁.1⁻¹) h1)
    obtain ⟨_, -, huniq⟩ := existsUnique_isAdmissibleConjTriple_mem_conjPiece hg1
    exact hne ((huniq p₁ ⟨hp₁, hg₁⟩).trans (huniq p₂ ⟨hp₂, hg₂⟩).symm)

/-- The union of `conjPiece w x y` over all admissible conjugation triples `(w, x, y)` equals
`{g : FreeGroup α | g ≠ 1}`. -/
theorem biUnion_conjPiece_eq_compl_one :
    (⋃ p ∈ {p : FreeGroup α × FreeGroup α × FreeGroup α |
      IsAdmissibleConjTriple p.1 p.2.1 p.2.2}, conjPiece p.1 p.2.1 p.2.2) =
      {g : FreeGroup α | g ≠ 1} := by
  ext g; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨p, _, hg⟩ h1 ↦ ?_, fun hg ↦ ?_⟩
  · subst h1; obtain ⟨c, hc, hwc⟩ := mem_conjPiece_iff.mp hg
    exact hc.2 (by simpa [mul_assoc] using congrArg (MulAut.conj p.1⁻¹) hwc)
  · obtain ⟨p, hp, -⟩ := existsUnique_isAdmissibleConjTriple_mem_conjPiece hg
    exact ⟨p, hp.1, hp.2⟩

/-- Conjugating `S ∩ conjPiece w x y` by `w⁻¹` preserves strong `k`-product-freeness. -/
theorem isStronglyMulFree_conj_inv_image_inter_conjPiece {w x y : FreeGroup α} {k : ℕ}
    {S : Set (FreeGroup α)} (hS : S.IsStronglyMulFree k) :
    (MulAut.conj w⁻¹ '' (S ∩ conjPiece w x y)).IsStronglyMulFree k :=
  (MulEquiv.isStronglyMulFree_image_iff (MulAut.conj w⁻¹)).mpr (hS.mono Set.inter_subset_left)

/-- Conjugating `S ∩ conjPiece w x y` by `w⁻¹` maps into `endpointSubsemigroup x y \ {1}`. -/
theorem conj_inv_image_inter_conjPiece_subset {w x y : FreeGroup α} (S : Set (FreeGroup α)) :
    MulAut.conj w⁻¹ '' (S ∩ conjPiece w x y) ⊆ endpointSubsemigroup x y \ {1} :=
  (Set.image_mono Set.inter_subset_right).trans_eq (conj_inv_image_conjPiece w x y)

end ConjugationDecomposition

/-! ### 2. Exact Measure Scaling, Tail Bound, and Finite-Prefix Bound -/

section ReductionEstimates

variable {α : Type*}

private lemma layerMeasure_real_singleton_eq_scale [Finite α] [Nonempty α]
    {g c : FreeGroup α} (hc : c ≠ 1) {m : ℕ} (hlen : (wordLen g) = m + (wordLen c)) :
    (layerMeasure α).real {g} =
      ((2 * (Nat.card α : ℝ) - 1) ^ m)⁻¹ * (layerMeasure α).real {c} := by
  let _ := Fintype.ofFinite α
  have hc_pos : 1 ≤ (wordLen c) :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (wordLen_eq_zero_iff.not.mpr hc))
  have hg1 : g ≠ 1 := fun h1 ↦ by rw [h1, wordLen_one] at hlen; omega
  rw [layerMeasure_real_singleton_eq hg1, layerMeasure_real_singleton_eq hc,
    Nat.card_eq_fintype_card, hlen]
  have hsub : m + (wordLen c) - 1 = m + ((wordLen c) - 1) := by omega
  have hq_pos : (1 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hden1 : (2 * (Fintype.card α : ℝ)) ≠ 0 := by linarith
  have hden2 : (2 * (Fintype.card α : ℝ) - 1) ≠ 0 := by linarith
  rw [hsub, pow_add]
  field_simp [hden1, hden2]

/-- **Exact measure-scaling identity** on a conjugation piece: for an admissible triple `(w, x, y)`
and any `A ⊆ conjPiece w x y`,
`(layerMeasure α).real (A ∩ ballSet α n) = ((2 * |α| - 1) ^ (2 * |w|))⁻¹ *
(layerMeasure α).real ((MulAut.conj w⁻¹ '' A) ∩ ballSet α (n - 2 * |w|))`. -/
theorem layerMeasure_real_inter_ballSet_of_subset_conjPiece [Finite α] [Nonempty α]
    {w x y : FreeGroup α} (h : IsAdmissibleConjTriple w x y)
    {A : Set (FreeGroup α)} (hA : A ⊆ conjPiece w x y) (n : ℕ) :
    (layerMeasure α).real (A ∩ ballSet α n) =
      ((2 * (Nat.card α : ℝ) - 1) ^ (2 * (wordLen w)))⁻¹ *
        (layerMeasure α).real ((MulAut.conj w⁻¹ '' A) ∩ ballSet α (n - 2 * (wordLen w))) := by
  let e := MulAut.conj w⁻¹
  have hfinA : (A ∩ ballSet α n).Finite := (finite_ballSet α n).subset Set.inter_subset_right
  have hfinB : ((e '' A) ∩ ballSet α (n - 2 * (wordLen w))).Finite :=
    (finite_ballSet α (n - 2 * (wordLen w))).subset Set.inter_subset_right
  have hmem_iff : ∀ g ∈ A, (g ∈ ballSet α n ↔ e g ∈ ballSet α (n - 2 * (wordLen w))) := by
    intro g hgA; have hg_piece := hA hgA
    have he_pos : 1 ≤ (wordLen (e g)) := Nat.succ_le_of_lt (Nat.pos_of_ne_zero
      (wordLen_eq_zero_iff.not.mpr (mem_conjPiece_iff_conj_inv_mem.mp hg_piece).2))
    have hlen : wordLen g = 2 * wordLen w + wordLen (e g) :=
      h.wordLen_eq_of_mem_conjPiece hg_piece
    simp only [mem_ballSet_iff]; omega
  rw [layerMeasure_real_eq_sum_toFinset hfinA, layerMeasure_real_eq_sum_toFinset hfinB,
    Finset.mul_sum]
  refine Finset.sum_bij (fun g _ ↦ e g)
    (fun g hg ↦ by
      obtain ⟨hgA, hgn⟩ := hfinA.mem_toFinset.mp hg
      exact hfinB.mem_toFinset.mpr ⟨Set.mem_image_of_mem e hgA, (hmem_iff g hgA).mp hgn⟩)
    (fun _ _ _ _ heq ↦ e.injective heq)
    (fun c hc ↦ by
      obtain ⟨⟨g, hgA, rfl⟩, hcn⟩ := hfinB.mem_toFinset.mp hc
      exact ⟨g, hfinA.mem_toFinset.mpr ⟨hgA, (hmem_iff g hgA).mpr hcn⟩, rfl⟩)
    (fun g hg ↦ by
      have hg_piece := hA (hfinA.mem_toFinset.mp hg).1
      exact layerMeasure_real_singleton_eq_scale
        (mem_conjPiece_iff_conj_inv_mem.mp hg_piece).2 (h.wordLen_eq_of_mem_conjPiece hg_piece))

private lemma sum_Ioc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ℓ₀ n : ℕ) :
    ∑ ℓ ∈ Finset.Ioc ℓ₀ n, r ^ ℓ ≤ r ^ (ℓ₀ + 1) / (1 - r) := by
  by_cases hle : n ≤ ℓ₀
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 _) (by linarith)
  · have hbij : ∑ ℓ ∈ Finset.Ioc ℓ₀ n, r ^ ℓ =
        r ^ (ℓ₀ + 1) * ∑ j ∈ Finset.range (n - ℓ₀), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ - (ℓ₀ + 1))
        (fun ℓ hℓ ↦ by simp only [Finset.mem_Ioc, Finset.mem_range] at hℓ ⊢; omega)
        (fun _ h₁ _ h₂ heq ↦ by simp only [Finset.mem_Ioc] at h₁ h₂; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_range] at hj
          exact ⟨ℓ₀ + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun ℓ hℓ ↦ by
          simp only [Finset.mem_Ioc] at hℓ
          rw [← pow_add, show ℓ₀ + 1 + (ℓ - (ℓ₀ + 1)) = ℓ by omega])
    rw [hbij, geom_sum_eq hr1.ne]
    have hdiv : (r ^ (n - ℓ₀) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      rw [← neg_sub (1 : ℝ) (r ^ (n - ℓ₀)), ← neg_sub (1 : ℝ) r, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (n - ℓ₀)]) (by linarith)
    exact (mul_le_mul_of_nonneg_left hdiv (pow_nonneg hr0 _)).trans_eq (by ring)

private lemma layerMeasure_real_biUnion_le [Finite α] {ι : Type*} (s : Finset ι)
    {f : ι → Set (FreeGroup α)} (hf : ∀ i ∈ s, (f i).Finite) :
    (layerMeasure α).real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, (layerMeasure α).real (f i) := by
  have hle := MeasureTheory.measure_biUnion_finset_le (μ := layerMeasure α) s f
  have htop : (∑ i ∈ s, layerMeasure α (f i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i hi ↦ layerMeasure_lt_top_of_finite (hf i hi)).ne
  have hto := ENNReal.toReal_mono htop hle
  rwa [ENNReal.toReal_sum fun i hi ↦ layerMeasure_ne_top_of_finite (hf i hi)] at hto

private lemma layerMeasure_real_conjOrbit_inter_ballSet_le [Finite α] [Nonempty α]
    (w : FreeGroup α) (n : ℕ) :
    (layerMeasure α).real
        ({g : FreeGroup α | ∃ x y, IsAdmissibleConjTriple w x y ∧ g ∈ conjPiece w x y} ∩
          ballSet α n) ≤
      ((2 * (Nat.card α : ℝ) - 1) ^ (2 * (wordLen w)))⁻¹ * (layerMeasure α).real (ballSet α n) := by
  let O : Set (FreeGroup α) :=
    {g : FreeGroup α | ∃ x y, IsAdmissibleConjTriple w x y ∧ g ∈ conjPiece w x y}
  let e := MulAut.conj w⁻¹
  have hfinO : (O ∩ ballSet α n).Finite := (finite_ballSet α n).subset Set.inter_subset_right
  have hfinImg : (e '' (O ∩ ballSet α n)).Finite := hfinO.image e
  have hsub_ball : e '' (O ∩ ballSet α n) ⊆ ballSet α n := by
    rintro _ ⟨g, ⟨⟨x, y, hadm, hg_piece⟩, hgn⟩, rfl⟩
    have hlen := hadm.wordLen_eq_of_mem_conjPiece hg_piece
    have : (wordLen g) ≤ n := mem_ballSet_iff.mp hgn
    exact mem_ballSet_iff.mpr (by dsimp only [e]; omega)
  have heq : (layerMeasure α).real (O ∩ ballSet α n) =
      ((2 * (Nat.card α : ℝ) - 1) ^ (2 * (wordLen w)))⁻¹ *
        (layerMeasure α).real (e '' (O ∩ ballSet α n)) := by
    rw [layerMeasure_real_eq_sum_toFinset hfinO, layerMeasure_real_eq_sum_toFinset hfinImg,
      Finset.mul_sum]
    refine Finset.sum_bij (fun g _ ↦ e g)
      (fun g hg ↦ hfinImg.mem_toFinset.mpr (Set.mem_image_of_mem e (hfinO.mem_toFinset.mp hg)))
      (fun _ _ _ _ heq ↦ e.injective heq)
      (fun c hc ↦ by
        obtain ⟨g, hg, rfl⟩ := hfinImg.mem_toFinset.mp hc
        exact ⟨g, hfinO.mem_toFinset.mpr hg, rfl⟩)
      (fun g hg ↦ by
        obtain ⟨⟨x, y, hadm, hg_piece⟩, -⟩ := hfinO.mem_toFinset.mp hg
        exact layerMeasure_real_singleton_eq_scale
          (mem_conjPiece_iff_conj_inv_mem.mp hg_piece).2
          (hadm.wordLen_eq_of_mem_conjPiece hg_piece))
  have hq_ge : (1 : ℝ) ≤ (Nat.card α : ℝ) := Nat.one_le_cast.mpr Nat.card_pos
  have hscale_nn : 0 ≤ ((2 * (Nat.card α : ℝ) - 1) ^ (2 * (wordLen w)))⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (by linarith) _)
  rw [heq]
  exact mul_le_mul_of_nonneg_left (layerMeasure_real_mono hsub_ball (finite_ballSet α n)) hscale_nn

/-- **Conjugator tail bound**: for any nonempty finite alphabet `α` and `ε > 0`, there exists
`ℓ₀ : ℕ` such that the words with conjugating prefix of length `> ℓ₀` occupy at most an
`ε`-fraction of `(layerMeasure α).real (ballSet α n)` uniformly for all `n : ℕ`. -/
theorem exists_tail_conjPiece_layerMeasure_real_le [Finite α] [Nonempty α]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀ : ℕ, ∀ n : ℕ,
      (layerMeasure α).real
          ({g : FreeGroup α | ∃ w x y, IsAdmissibleConjTriple w x y ∧
            ℓ₀ < (wordLen w) ∧ g ∈ conjPiece w x y} ∩ ballSet α n) ≤
        ε * (layerMeasure α).real (ballSet α n) := by
  by_cases hcard : 2 ≤ Nat.card α
  · let _ := Fintype.ofFinite α
    have hq_nat : 2 ≤ Fintype.card α := by rwa [Nat.card_eq_fintype_card] at hcard
    let q : ℝ := (Nat.card α : ℝ)
    have hq_ge : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hcard
    let r : ℝ := (2 * q - 1)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (by linarith)
    have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have htend : Filter.Tendsto (fun ℓ₀ : ℕ ↦ 2 * q * (r ^ (ℓ₀ + 1) / (1 - r)))
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun ℓ₀ : ℕ ↦ r ^ (ℓ₀ + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa using ((hpow.div_const (1 - r)).const_mul (2 * q))
    obtain ⟨ℓ₀, hℓ₀⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    refine ⟨ℓ₀, fun n ↦ ?_⟩
    let O : FreeGroup α → Set (FreeGroup α) := fun w ↦
      {g : FreeGroup α | ∃ x y, IsAdmissibleConjTriple w x y ∧ g ∈ conjPiece w x y}
    let T : Set (FreeGroup α) :=
      {g : FreeGroup α | ∃ w x y, IsAdmissibleConjTriple w x y ∧
        ℓ₀ < (wordLen w) ∧ g ∈ conjPiece w x y}
    have hcov : T ∩ ballSet α n ⊆
        ⋃ ℓ ∈ Finset.Ioc ℓ₀ n, ⋃ w ∈ (finite_sphereSet α ℓ).toFinset, O w ∩ ballSet α n := by
      rintro g ⟨⟨w, x, y, hadm, hgt, hg_piece⟩, hgn⟩
      have he_pos : 1 ≤ (wordLen (MulAut.conj w⁻¹ g)) :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero
          (wordLen_eq_zero_iff.not.mpr (mem_conjPiece_iff_conj_inv_mem.mp hg_piece).2))
      have hlen := hadm.wordLen_eq_of_mem_conjPiece hg_piece
      have hg_le : (wordLen g) ≤ n := mem_ballSet_iff.mp hgn
      refine Set.mem_iUnion₂.mpr ⟨(wordLen w), Finset.mem_Ioc.mpr ⟨hgt, by omega⟩,
        Set.mem_iUnion₂.mpr ⟨w, (finite_sphereSet α (wordLen w)).mem_toFinset.mpr rfl,
          ⟨x, y, hadm, hg_piece⟩, hgn⟩⟩
    have hUfin : (⋃ ℓ ∈ Finset.Ioc ℓ₀ n,
        ⋃ w ∈ (finite_sphereSet α ℓ).toFinset, O w ∩ ballSet α n).Finite :=
      (Finset.Ioc ℓ₀ n).finite_toSet.biUnion fun ℓ _ ↦
        (finite_sphereSet α ℓ).toFinset.finite_toSet.biUnion fun _ _ ↦
          (finite_ballSet α n).subset Set.inter_subset_right
    have hlayer_le : ∀ ℓ ∈ Finset.Ioc ℓ₀ n,
        ∑ w ∈ (finite_sphereSet α ℓ).toFinset, (layerMeasure α).real (O w ∩ ballSet α n) ≤
          2 * q * r ^ ℓ * (layerMeasure α).real (ballSet α n) := by
      intro ℓ hℓ
      have hℓ_pos : 1 ≤ ℓ := by have := (Finset.mem_Ioc.mp hℓ).1; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ_pos
      have hsum_w :
          ∑ w ∈ (finite_sphereSet α (m + 1)).toFinset, (layerMeasure α).real (O w ∩ ballSet α n) ≤
            ∑ _w ∈ (finite_sphereSet α (m + 1)).toFinset,
              ((2 * q - 1) ^ (2 * (m + 1)))⁻¹ * (layerMeasure α).real (ballSet α n) :=
        Finset.sum_le_sum fun w hw ↦ by
          have hwl : (wordLen w) = m + 1 :=
            mem_sphereSet_iff.mp ((finite_sphereSet α (m + 1)).mem_toFinset.mp hw)
          have hle := layerMeasure_real_conjOrbit_inter_ballSet_le w n
          rwa [hwl] at hle
      rw [Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card _ (finite_sphereSet α (m + 1)), ← Nat.card_coe_set_eq,
        natCard_sphereSet_succ] at hsum_w
      refine hsum_w.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ MeasureTheory.measureReal_nonneg
      have hcast : ((2 * Fintype.card α * (2 * Fintype.card α - 1) ^ m : ℕ) : ℝ) =
          2 * q * (2 * q - 1) ^ m := by
        have hsub : 1 ≤ 2 * Fintype.card α := by omega
        push_cast [Nat.cast_sub hsub]; simp [q, Nat.card_eq_fintype_card]
      rw [hcast]
      have hden : (2 * q - 1) ≠ 0 := by linarith
      have hid : 2 * q * (2 * q - 1) ^ m * ((2 * q - 1) ^ (2 * (m + 1)))⁻¹ =
          2 * q * r ^ (m + 1) * r := by
        simp only [r, inv_pow, show 2 * (m + 1) = m + (m + 1) + 1 by omega, pow_add, pow_one]
        field_simp [hden]
      rw [hid]; exact mul_le_of_le_one_right (by positivity) hr_lt.le
    calc (layerMeasure α).real (T ∩ ballSet α n)
        ≤ (layerMeasure α).real (⋃ ℓ ∈ Finset.Ioc ℓ₀ n,
            ⋃ w ∈ (finite_sphereSet α ℓ).toFinset, O w ∩ ballSet α n) :=
          layerMeasure_real_mono hcov hUfin
      _ ≤ ∑ ℓ ∈ Finset.Ioc ℓ₀ n, (layerMeasure α).real
            (⋃ w ∈ (finite_sphereSet α ℓ).toFinset, O w ∩ ballSet α n) :=
          layerMeasure_real_biUnion_le (Finset.Ioc ℓ₀ n) fun ℓ _ ↦
            (finite_sphereSet α ℓ).toFinset.finite_toSet.biUnion fun _ _ ↦
              (finite_ballSet α n).subset Set.inter_subset_right
      _ ≤ ∑ ℓ ∈ Finset.Ioc ℓ₀ n,
            ∑ w ∈ (finite_sphereSet α ℓ).toFinset, (layerMeasure α).real (O w ∩ ballSet α n) :=
          Finset.sum_le_sum fun ℓ _ ↦ layerMeasure_real_biUnion_le _ fun _ _ ↦
            (finite_ballSet α n).subset Set.inter_subset_right
      _ ≤ ∑ ℓ ∈ Finset.Ioc ℓ₀ n, 2 * q * r ^ ℓ * (layerMeasure α).real (ballSet α n) :=
          Finset.sum_le_sum hlayer_le
      _ = 2 * q * (∑ ℓ ∈ Finset.Ioc ℓ₀ n, r ^ ℓ) * (layerMeasure α).real (ballSet α n) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ 2 * q * (r ^ (ℓ₀ + 1) / (1 - r)) * (layerMeasure α).real (ballSet α n) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_Ioc_pow_le hr_pos.le hr_lt ℓ₀ n) (by positivity))
            MeasureTheory.measureReal_nonneg
      _ ≤ ε * (layerMeasure α).real (ballSet α n) :=
          mul_le_mul_of_nonneg_right hℓ₀.le MeasureTheory.measureReal_nonneg
  · have h1 : Nat.card α = 1 := by have hpos : 0 < Nat.card α := Nat.card_pos; omega
    have : Subsingleton α := (Nat.card_eq_one_iff_unique.mp h1).1
    refine ⟨0, fun n ↦ ?_⟩
    have hemp : {g : FreeGroup α | ∃ w x y, IsAdmissibleConjTriple w x y ∧
        0 < (wordLen w) ∧ g ∈ conjPiece w x y} ∩ ballSet α n = ∅ := by
      ext g; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨w, x, y, hadm, hpos, -⟩, -⟩
      rw [hadm.eq_one_of_subsingleton, wordLen_one] at hpos
      exact lt_irrefl 0 hpos
    rw [hemp, MeasureTheory.measureReal_empty]
    exact mul_nonneg hε.le MeasureTheory.measureReal_nonneg

private lemma eventually_endpointSubsemigroup_diff_one_pos [Finite α] [Nonempty α]
    {x y : FreeGroup α} (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹) :
    ∀ᶠ m : ℕ in Filter.atTop,
      0 < (layerMeasure α).real ((endpointSubsemigroup x y \ {1}) ∩ ballSet α m) := by
  classical
  have htend := tendsto_layerMeasure_real_inter_ballSet_atTop
    (isDenseSubset_endpointSubsemigroup hx hy hxy)
  filter_upwards [htend.eventually_gt_atTop (1 : ℝ)] with m hm
  have hcov : endpointSubsemigroup x y ∩ ballSet α m ⊆
      ((endpointSubsemigroup x y \ {1}) ∩ ballSet α m) ∪ {1} := fun g ⟨hgG, hgm⟩ ↦
    if hg1 : g = 1 then Or.inr hg1 else Or.inl ⟨⟨hgG, hg1⟩, hgm⟩
  have h1 : (layerMeasure α).real ({1} : Set (FreeGroup α)) = 1 := by
    rw [← sphereSet_zero, layerMeasure_real_sphereSet]
  have hle := (layerMeasure_real_mono hcov
    (((finite_ballSet α m).subset Set.inter_subset_right).union (Set.finite_singleton 1))).trans
      (MeasureTheory.measureReal_union_le _ _)
  rw [h1] at hle; linarith

/-- **Finite-prefix bound**: for any nonempty finite alphabet `α`, `k ≥ 2`, strongly
`k`-product-free `S ⊆ FreeGroup α`, `ε > 0`, and cutoff `ℓ₀ : ℕ`, the union of pieces with
`|w| ≤ ℓ₀` eventually has `(layerMeasure α).real` at most `(1 / k + ε) * μ(B_n)`. -/
theorem eventually_finite_conjPiece_layerMeasure_real_le [Finite α] [Nonempty α]
    {k : ℕ} (hk : 2 ≤ k) {S : Set (FreeGroup α)} (hS : S.IsStronglyMulFree k)
    {ε : ℝ} (hε : 0 < ε) (ℓ₀ : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real
          ((S ∩ {g : FreeGroup α | ∃ w x y, IsAdmissibleConjTriple w x y ∧
            (wordLen w) ≤ ℓ₀ ∧ g ∈ conjPiece w x y}) ∩ ballSet α n) ≤
        (1 / (k : ℝ) + ε) * (layerMeasure α).real (ballSet α n) := by
  let I : Set (FreeGroup α × FreeGroup α × FreeGroup α) :=
    {p | IsAdmissibleConjTriple p.1 p.2.1 p.2.2 ∧ (wordLen p.1) ≤ ℓ₀}
  have hIfin : I.Finite := by
    have hsub : I ⊆ ballSet α ℓ₀ ×ˢ (signedAlphabet α ×ˢ signedAlphabet α) := fun p hp ↦
      ⟨mem_ballSet_iff.mpr hp.2, hp.1.1, hp.1.2.1⟩
    have hsig : (signedAlphabet α).Finite := by
      rw [signedAlphabet_eq_sphereSet_one]; exact finite_sphereSet α 1
    exact ((finite_ballSet α ℓ₀).prod (hsig.prod hsig)).subset hsub
  have hpiece : ∀ p ∈ hIfin.toFinset, ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real ((S ∩ conjPiece p.1 p.2.1 p.2.2) ∩ ballSet α n) ≤
        (1 / (k : ℝ) + ε) * (layerMeasure α).real (conjPiece p.1 p.2.1 p.2.2 ∩ ballSet α n) := by
    rintro ⟨w, x, y⟩ hp
    have hadm : IsAdmissibleConjTriple w x y := (hIfin.mem_toFinset.mp hp).1
    obtain ⟨hx, hy, hxy, -⟩ := isAdmissibleConjTriple_iff.mp hadm
    let Ap : Set (FreeGroup α) := MulAut.conj w⁻¹ '' (S ∩ conjPiece w x y)
    have hAp_sub1 : Ap ⊆ endpointSubsemigroup x y \ {1} :=
      conj_inv_image_inter_conjPiece_subset S
    have hAp_sub : Ap ⊆ endpointSubsemigroup x y := hAp_sub1.trans Set.sdiff_subset
    have hAp_free : Ap.IsStronglyMulFree k :=
      isStronglyMulFree_conj_inv_image_inter_conjPiece hS
    have hdens : relUpperLayerDensity (endpointSubsemigroup x y \ {1}) Ap < 1 / (k : ℝ) + ε := by
      rw [relUpperLayerDensity_endpointSubsemigroup_diff_singleton_one hx hy hxy]
      exact (relUpperLayerDensity_endpointSubsemigroup_le hx hy hxy hk hAp_sub hAp_free).trans_lt
        (by linarith)
    have hev_m : ∀ᶠ m : ℕ in Filter.atTop,
        (layerMeasure α).real (Ap ∩ ballSet α m) ≤
          (1 / (k : ℝ) + ε) *
            (layerMeasure α).real ((endpointSubsemigroup x y \ {1}) ∩ ballSet α m) := by
      have hlt := Filter.eventually_lt_of_limsup_lt (u := fun m : ℕ ↦
        (layerMeasure α).real (Ap ∩ ballSet α m) /
          (layerMeasure α).real ((endpointSubsemigroup x y \ {1}) ∩ ballSet α m))
        (by rwa [← relUpperLayerDensity_def]) (isBoundedUnder_relUpperLayerDensity hAp_sub1)
      filter_upwards [hlt, eventually_endpointSubsemigroup_diff_one_pos hx hy hxy] with m hm hpos
      exact ((div_lt_iff₀ hpos).mp hm).le
    have hev_n : ∀ᶠ n : ℕ in Filter.atTop,
        (layerMeasure α).real (Ap ∩ ballSet α (n - 2 * (wordLen w))) ≤
          (1 / (k : ℝ) + ε) *
            (layerMeasure α).real
              ((endpointSubsemigroup x y \ {1}) ∩ ballSet α (n - 2 * (wordLen w))) :=
      (Filter.tendsto_sub_atTop_nat (2 * (wordLen w))).eventually hev_m
    have hq_ge : (1 : ℝ) ≤ (Nat.card α : ℝ) := Nat.one_le_cast.mpr Nat.card_pos
    have hscale_nn : 0 ≤ ((2 * (Nat.card α : ℝ) - 1) ^ (2 * (wordLen w)))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (by linarith) _)
    refine hev_n.mono fun n hn ↦ ?_
    rw [layerMeasure_real_inter_ballSet_of_subset_conjPiece hadm Set.inter_subset_right n,
      layerMeasure_real_inter_ballSet_of_subset_conjPiece hadm subset_rfl n,
      conj_inv_image_conjPiece]
    have hmul := mul_le_mul_of_nonneg_left hn hscale_nn
    simpa [Ap, mul_left_comm, mul_assoc] using hmul
  refine ((Filter.eventually_all_finset hIfin.toFinset).mpr hpiece).mono fun n hn ↦ ?_
  let F : Set (FreeGroup α) :=
    {g : FreeGroup α | ∃ w x y, IsAdmissibleConjTriple w x y ∧
      (wordLen w) ≤ ℓ₀ ∧ g ∈ conjPiece w x y}
  have hF_eq : F ∩ ballSet α n =
      ⋃ p ∈ hIfin.toFinset, conjPiece p.1 p.2.1 p.2.2 ∩ ballSet α n := by
    ext g
    simp only [F, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, hIfin.mem_toFinset, I]
    constructor
    · rintro ⟨⟨w, x, y, hadm, hle, hg⟩, hgn⟩; exact ⟨(w, x, y), ⟨hadm, hle⟩, hg, hgn⟩
    · rintro ⟨⟨w, x, y⟩, ⟨hadm, hle⟩, hg, hgn⟩; exact ⟨⟨w, x, y, hadm, hle, hg⟩, hgn⟩
  have hSF_eq : (S ∩ F) ∩ ballSet α n =
      ⋃ p ∈ hIfin.toFinset, (S ∩ conjPiece p.1 p.2.1 p.2.2) ∩ ballSet α n := by
    rw [Set.inter_assoc, hF_eq, Set.inter_iUnion₂]
    exact Set.iUnion₂_congr fun _ _ ↦ (Set.inter_assoc _ _ _).symm
  have hdisj : (hIfin.toFinset : Set (FreeGroup α × FreeGroup α × FreeGroup α)).PairwiseDisjoint
      (fun p ↦ conjPiece p.1 p.2.1 p.2.2 ∩ ballSet α n) := fun p₁ hp₁ p₂ hp₂ hne ↦
    (pairwiseDisjoint_conjPiece (hIfin.mem_toFinset.mp hp₁).1
      (hIfin.mem_toFinset.mp hp₂).1 hne).mono Set.inter_subset_left Set.inter_subset_left
  have hSdisj : (hIfin.toFinset : Set (FreeGroup α × FreeGroup α × FreeGroup α)).PairwiseDisjoint
      (fun p ↦ (S ∩ conjPiece p.1 p.2.1 p.2.2) ∩ ballSet α n) := fun p₁ hp₁ p₂ hp₂ hne ↦
    (hdisj hp₁ hp₂ hne).mono
      (Set.inter_subset_inter_left _ Set.inter_subset_right)
      (Set.inter_subset_inter_left _ Set.inter_subset_right)
  have hsum_le : (layerMeasure α).real ((S ∩ F) ∩ ballSet α n) ≤
      (1 / (k : ℝ) + ε) * (layerMeasure α).real (F ∩ ballSet α n) := by
    rw [hSF_eq, hF_eq,
      layerMeasure_real_biUnion hIfin.toFinset hSdisj
        (fun _ _ ↦ (finite_ballSet α n).subset Set.inter_subset_right),
      layerMeasure_real_biUnion hIfin.toFinset hdisj
        (fun _ _ ↦ (finite_ballSet α n).subset Set.inter_subset_right),
      Finset.mul_sum]
    exact Finset.sum_le_sum hn
  exact hsum_le.trans (mul_le_mul_of_nonneg_left
    (layerMeasure_real_mono Set.inter_subset_right (finite_ballSet α n)) (by positivity))

end ReductionEstimates

/-! ### 3. Main Density Bounds for Strongly $k$-Product-Free and Product-Free Sets -/

section MainTheorems

/-- **Upper density bound for strongly $k$-product-free subsets of a free group**: for any finite
alphabet `α` and `k ≥ 2`, every strongly `k`-product-free subset `S ⊆ FreeGroup α` satisfies
`upperLayerDensity S ≤ 1 / k`. -/
theorem upperLayerDensity_le_inv_of_isStronglyMulFree {α : Type*} [Finite α] {k : ℕ}
    (hk : 2 ≤ k) {S : Set (FreeGroup α)} (hS : S.IsStronglyMulFree k) :
    upperLayerDensity S ≤ 1 / (k : ℝ) := by
  by_cases hne : Nonempty α
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨ℓ₀, htail⟩ := exists_tail_conjPiece_layerMeasure_real_le (α := α) (half_pos hδ)
    have hfin := eventually_finite_conjPiece_layerMeasure_real_le hk hS (half_pos hδ) ℓ₀
    refine upperLayerDensity_le_of_eventually_le (hfin.mono fun n hn ↦ ?_)
    let F : Set (FreeGroup α) :=
      {g : FreeGroup α | ∃ w x y, IsAdmissibleConjTriple w x y ∧
        (wordLen w) ≤ ℓ₀ ∧ g ∈ conjPiece w x y}
    let T : Set (FreeGroup α) :=
      {g : FreeGroup α | ∃ w x y, IsAdmissibleConjTriple w x y ∧
        ℓ₀ < (wordLen w) ∧ g ∈ conjPiece w x y}
    have hcov : S ∩ ballSet α n ⊆ ((S ∩ F) ∩ ballSet α n) ∪ (T ∩ ballSet α n) := by
      rintro g ⟨hgS, hgn⟩
      have hg1 : g ≠ 1 := fun h1 ↦ hS.one_notMem hk (h1 ▸ hgS)
      obtain ⟨⟨w, x, y⟩, ⟨hadm, hg_piece⟩, -⟩ :=
        existsUnique_isAdmissibleConjTriple_mem_conjPiece hg1
      by_cases hw : (wordLen w) ≤ ℓ₀
      · exact Or.inl ⟨⟨hgS, w, x, y, hadm, hw, hg_piece⟩, hgn⟩
      · exact Or.inr ⟨⟨w, x, y, hadm, Nat.lt_of_not_ge hw, hg_piece⟩, hgn⟩
    have hS_le : (layerMeasure α).real (S ∩ ballSet α n) ≤
        (1 / (k : ℝ) + δ) * (layerMeasure α).real (ballSet α n) := by
      have hmono := (layerMeasure_real_mono hcov
        (((finite_ballSet α n).subset Set.inter_subset_right).union
          ((finite_ballSet α n).subset Set.inter_subset_right))).trans
        (MeasureTheory.measureReal_union_le _ _)
      have htn := htail n
      linarith
    have hb_pos : 0 < (layerMeasure α).real (ballSet α n) := by
      rw [layerMeasure_real_ballSet]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    exact (div_le_iff₀ hb_pos).mpr hS_le
  · have hEmpty : IsEmpty α := not_nonempty_iff.mp hne
    have hS_empty : S = ∅ := Set.eq_empty_of_forall_notMem fun g hgS ↦ by
      have hg1 : g = 1 := reducedWord_injective <| by
        cases hrw : (reducedWord g) with
        | nil => exact reducedWord_one.symm
        | cons p _ => exact hEmpty.elim p.1
      exact hS.one_notMem hk (hg1 ▸ hgS)
    refine upperLayerDensity_le_of_eventually_le (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [hS_empty, Set.empty_inter, MeasureTheory.measureReal_empty, zero_div]
    positivity

/-- **Upper density bound for product-free subsets of a free group**: for any finite alphabet `α`,
every product-free subset `S ⊆ FreeGroup α` satisfies `upperLayerDensity S ≤ 1 / 2`. -/
theorem upperLayerDensity_le_half_of_isMulFree {α : Type*} [Finite α]
    {S : Set (FreeGroup α)} (hS : S.IsMulFree) :
    upperLayerDensity S ≤ 1 / 2 := by
  simpa using upperLayerDensity_le_inv_of_isStronglyMulFree (k := 2) le_rfl
    (Set.isStronglyMulFree_two_iff.mpr hS)

end MainTheorems

/-! ### 4. The $k$-Product-Free Density Conjecture -/

section Conjecture

/-- The conjectured sharp upper density bound `1 / Nat.leastNonDivisorPred k` for `k`-product-free
subsets of `FreeGroup α` over finite alphabets `α : Type u`. -/
def KProductFreeDensityConjectureAt.{u} (k : ℕ) : Prop :=
  ∀ (α : Type u) [Finite α] (S : Set (FreeGroup α)),
    S.IsKMulFree k → upperLayerDensity S ≤ 1 / (Nat.leastNonDivisorPred k : ℝ)

/-- The conjecture that for every `k ≥ 2` and finite alphabet `α : Type u`, every
`k`-product-free subset of `FreeGroup α` has upper asymptotic density at most
`1 / Nat.leastNonDivisorPred k`. -/
def KProductFreeDensityConjecture.{u} : Prop :=
  ∀ k : ℕ, 2 ≤ k → KProductFreeDensityConjectureAt.{u} k

/-- Definitional unfolding of `KProductFreeDensityConjectureAt`. -/
lemma kProductFreeDensityConjectureAt_def.{u} (k : ℕ) :
    KProductFreeDensityConjectureAt.{u} k =
      ∀ (α : Type u) [Finite α] (S : Set (FreeGroup α)),
        S.IsKMulFree k → upperLayerDensity S ≤ 1 / (Nat.leastNonDivisorPred k : ℝ) := rfl
/-- Definitional unfolding of `KProductFreeDensityConjecture`. -/
lemma kProductFreeDensityConjecture_def.{u} :
    KProductFreeDensityConjecture.{u} =
      ∀ k : ℕ, 2 ≤ k → KProductFreeDensityConjectureAt.{u} k := rfl
@[grind =]
lemma kProductFreeDensityConjectureAt_iff.{u} {k : ℕ} :
    KProductFreeDensityConjectureAt.{u} k ↔
      ∀ (α : Type u) [Finite α] (S : Set (FreeGroup α)),
        S.IsKMulFree k → upperLayerDensity S ≤ 1 / (Nat.leastNonDivisorPred k : ℝ) := Iff.rfl
@[grind =]
lemma kProductFreeDensityConjecture_iff.{u} :
    KProductFreeDensityConjecture.{u} ↔
      ∀ k : ℕ, 2 ≤ k → KProductFreeDensityConjectureAt.{u} k := Iff.rfl
/-- Base case `k = 2` of `KProductFreeDensityConjecture`. -/
theorem kProductFreeDensityConjectureAt_two.{u} : KProductFreeDensityConjectureAt.{u} 2 := by
  intro α _ S hS; rw [Nat.leastNonDivisorPred_two]
  simpa using upperLayerDensity_le_half_of_isMulFree (Set.isKMulFree_two_iff.mp hS)

end Conjecture

/-! ### 5. Non-Vacuity, Sharpness, and Hypothesis-Necessity Witnesses -/

section SharpnessWitnesses

/-- **Sharpness of the `1 / k` bound**: over any nonempty finite alphabet `α` and `k ≥ 2`, there
exists a strongly `k`-product-free subset of `FreeGroup α` of upper asymptotic density `1 / k`. -/
theorem exists_isStronglyMulFree_upperLayerDensity_eq {α : Type*} [Finite α] [Nonempty α]
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : Set (FreeGroup α), S.IsStronglyMulFree k ∧ upperLayerDensity S = 1 / (k : ℝ) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact ⟨congrOneModSet x k, isStronglyMulFree_congrOneModSet x k,
    upperLayerDensity_congrOneModSet x hk⟩

/-- **Sharpness of the `1 / 2` bound**: over any nonempty finite alphabet `α`, there exists a
product-free subset of `FreeGroup α` of upper asymptotic density `1 / 2`. -/
theorem exists_isMulFree_upperLayerDensity_eq_half {α : Type*} [Finite α] [Nonempty α] :
    ∃ S : Set (FreeGroup α), S.IsMulFree ∧ upperLayerDensity S = 1 / 2 := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact ⟨congrOneModSet x 2, isMulFree_congrOneModSet_two x, upperLayerDensity_congrOneModSet_two x⟩

/-- **Strict necessity of strong `k`-product-freeness on the non-abelian free group `F₂`**: in
`FreeGroup (Fin 2)`, `congrOneModSet 0 2` is `4`-product-free, not strongly `4`-product-free, and
has upper asymptotic density `1 / 2 > 1 / 4`. -/
theorem exists_isKMulFree_four_upperLayerDensity_gt_quarter :
    ∃ S : Set (FreeGroup (Fin 2)),
      S.IsKMulFree 4 ∧ ¬ S.IsStronglyMulFree 4 ∧ upperLayerDensity S = 1 / 2 := by
  refine ⟨congrOneModSet (0 : Fin 2) 2, ?_, ?_, upperLayerDensity_congrOneModSet_two (0 : Fin 2)⟩
  · simpa [Nat.leastNonDivisorPred_four] using
      isKMulFree_congrOneModSet_leastNonDivisorPred (0 : Fin 2) (k := 4) (by decide)
  · intro hstrong
    have h3 := hstrong.isKMulFree (ℓ := 3) (by decide) (by decide)
    have hprod : [of (0 : Fin 2), of (0 : Fin 2), of (0 : Fin 2)].prod ∈
        congrOneModSet (0 : Fin 2) 2 := by
      rw [mem_congrOneModSet_iff]
      simp only [List.prod_cons, List.prod_nil, mul_one, signedCountMod_mul,
        signedCountMod_of_self, ← ofAdd_add]
      congr 1
    exact (Set.isKMulFree_iff_forall_list (by decide)).mp h3
      [of (0 : Fin 2), of (0 : Fin 2), of (0 : Fin 2)] rfl (by simp) hprod

/-- Unconditional non-degenerate joint-hypothesis witness on `FreeGroup (Fin 2)` for
`upperLayerDensity_le_inv_of_isStronglyMulFree`. -/
theorem nonvacuity_upperLayerDensity_le_inv_of_isStronglyMulFree {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : Set (FreeGroup (Fin 2)),
      2 ≤ Nat.card (Fin 2) ∧
        S.Nonempty ∧
        S.IsStronglyMulFree k ∧
        upperLayerDensity S ≤ 1 / (k : ℝ) := by
  have hS := isStronglyMulFree_congrOneModSet (0 : Fin 2) k
  exact ⟨congrOneModSet (0 : Fin 2) k, by simp, ⟨of (0 : Fin 2), of_mem_congrOneModSet 0 k⟩,
    hS, upperLayerDensity_le_inv_of_isStronglyMulFree hk hS⟩

/-- Unconditional non-degenerate joint-hypothesis witness on `FreeGroup (Fin 2)` for
`upperLayerDensity_le_half_of_isMulFree`. -/
theorem nonvacuity_upperLayerDensity_le_half_of_isMulFree :
    ∃ S : Set (FreeGroup (Fin 2)),
      2 ≤ Nat.card (Fin 2) ∧
        S.Nonempty ∧
        S.IsMulFree ∧
        upperLayerDensity S ≤ 1 / 2 := by
  have hS := isMulFree_congrOneModSet_two (0 : Fin 2)
  exact ⟨congrOneModSet (0 : Fin 2) 2, by simp, ⟨of (0 : Fin 2), of_mem_congrOneModSet 0 2⟩,
    hS, upperLayerDensity_le_half_of_isMulFree hS⟩

end SharpnessWitnesses

end FG

end Papers.arxiv_2302_03748
