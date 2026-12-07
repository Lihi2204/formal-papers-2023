module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v3), https://arxiv.org/abs/2301.12685v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2301_12685.CoveringClaims
public import Papers.arxiv_2301_12685.CyclicWindow
public import Papers.arxiv_2301_12685.RearrangedClasses
public import Papers.arxiv_2301_12685.WorkerClasses

import Papers.arxiv_2301_12685.UnknownCountBound

/-!
# Worker-Class Rearrangement, Unknown-Count Bound, and Appendix B Witnesses

This module formalizes the Section IV-A2 worker-class rearrangement,
the incremental `A`-block decomposition, Lemma 1, Equation
`\label{eq:provehallfull}`, Corollary 2, Equation
`\label{eq:provehall}`, and the concrete worker-subset counterexamples on `n = 27` and `n = 35` for
Appendix B Claims 3, 4, and 5(a) from Anindya Bijoy Das, Aditya Ramamoorthy, David J. Love, and
Christopher G. Brinton, *"Distributed Matrix Computations with Low-weight Encodings"*
(`arXiv:2301.12685v3`), proved under standard Lean axioms.

## Main declarations

* `rearrangeKey`, `rearrangePerm`, `rearrangedDelta`, `rearrangedClassCard`,
  `rearrangedDelta_anti`, `rearrangedClassCard_tie`: Section IV-A2 sorting permutation, rearranged
  worker counts, class sizes, and tie-breaking invariants.
* `newBlocksA`, `add_le_sum_card_newBlocksA`, `sum_newBlocksA_mul_perBlockBound_le_card_biUnion`:
  incremental `A`-block decomposition and product lower bound.
* `lemma_no_of_unknowns_rhoSeq_chain`, `lemma_no_of_unknowns`, `cor_toy_example_eq_provehall`,
  `cor_toy_example`: explicit `\rho`-sequence prefix chains, Lemma 1, and Corollary 2.
* `claim_cover_worker_counterexample_n27`, `claim_excess_difference_worker_counterexample_n35`:
  concrete worker-subset witnesses on `n = 27` and `n = 35` for Appendix B Claims 3, 4, and 5(a).

## Source correspondence

* `\label{subsec:rearrange}` (Section IV-A2) -> `rearrangeKey`, `rearrangePerm`,
  `rearrangedDelta`, `rearrangedClassCard`, `rearrangedClassCard_eq_or_eq`,
  `rearrangedDelta_le_rearrangedClassCard`, `sum_rearrangedDelta`,
  `card_filter_rearrangedClassCard_eq_succ_le`, `rearrangedDelta_anti`, `rearrangedClassCard_tie`,
  `newBlocksA`, `newBlocksA_subset_cyclicWindow`, `pairwiseDisjoint_newBlocksA`,
  `biUnion_newBlocksA_filter_le`, `add_le_sum_card_newBlocksA`,
  `sum_newBlocksA_mul_perBlockBound_le_card_biUnion`.
* `\label{eq:provehallfull}`, `\label{lem:no_of_unknowns}` (Lemma 1) ->
  `lemma_no_of_unknowns_rhoSeq_chain`, `lemma_no_of_unknowns`.
* `\label{eq:provehall}`, `\label{cor:toy_example}` (Corollary 2) ->
  `cor_toy_example_eq_provehall`, `cor_toy_example`.
* `\label{cl:cover}`, `\label{cl:difference}` (Claims 3, 4, 5(a)) ->
  `claim_cover_worker_counterexample_n27`, `claim_excess_difference_worker_counterexample_n35`.

## Formalization Notes

* Claim 3 (`\label{cl:cover}`, `appendix_new.tex`, lines 62--68, `arXiv:2301.12685v3`) omits
  `\tilde{\delta}_j ≤ k_B` for `1 ≤ j ≤ k_A - ω_A`: on `(6, 4, 3, 2, 2)`, `W = Finset.univ \
  {2, 4, 5}` (`W.card = 24`) has `rearrangedDelta 6 4 3 W 1 = 5 > 4 = rhoSeq ... 1`
  (`¬ CoversItself`), yet `W.card ≤ (W.biUnion ...).card`
  (`claim_cover_worker_counterexample_n27`).
* Claims 4 and 5(a) (`\label{cl:excess}` and `\label{cl:difference}`, `appendix_new.tex`, lines
  83--93 and 103--115, `arXiv:2301.12685v3`) omit `\alpha ≤ k_A - \omega_A + 1` when asserting
  `CoversDisjoint` for `\calU_{\alpha - 1}`: on `(6, 5, 5, 4, 2)` (`n = 35`), `W = Finset.univ \
  (workerClass 6 5 5 5 ∪ {34})` (`W.card = 29 ≤ 30`) has `rearrangedDelta = ![6, 6, 6, 6, 5, 0]`
  (`\alpha = 4 > 3`, `\kappa = 5 > 2`, tail sum `11 ≤ 11`), refuting `CoversDisjoint` for
  `\calU_3` while `W.card ≤ (W.biUnion ...).card` holds
  (`claim_excess_difference_worker_counterexample_n35`).
-/

public section

namespace Papers.arxiv_2301_12685

/-! ### Section IV-A2: Worker-Class Rearrangement -/

/-- Lexicographic sorting key ordering worker classes by decreasing chosen worker count and
breaking ties by smaller class cardinality. -/
def rearrangeKey (k_A k_B s : ℕ) (W : Finset (Fin (k_A * k_B + s))) (q : Fin k_A) : ℕ :=
  (W ∩ workerClass k_A k_B s q).card * (k_B + 2) + (k_B + 1 - (workerClass k_A k_B s q).card)

/-- Definitional expansion of `rearrangeKey`. -/
theorem rearrangeKey_def (k_A k_B s : ℕ) (W : Finset (Fin (k_A * k_B + s)))
    (q : Fin k_A) : rearrangeKey k_A k_B s W q =
      (W ∩ workerClass k_A k_B s q).card * (k_B + 2) +
        (k_B + 1 - (workerClass k_A k_B s q).card) := by rfl

/-- Permutation on `Fin k_A` sorting worker classes in descending order of `rearrangeKey`. -/
def rearrangePerm (k_A k_B s : ℕ) (W : Finset (Fin (k_A * k_B + s))) :
    Equiv.Perm (Fin k_A) := Tuple.sortDesc (rearrangeKey k_A k_B s W)

/-- Definitional expansion of `rearrangePerm` as `Tuple.sortDesc (rearrangeKey k_A k_B s W)`. -/
theorem rearrangePerm_def (k_A k_B s : ℕ) (W : Finset (Fin (k_A * k_B + s))) :
    rearrangePerm k_A k_B s W = Tuple.sortDesc (rearrangeKey k_A k_B s W) := by rfl

/-- Chosen worker count in the `i`-th rearranged worker class. -/
def rearrangedDelta (k_A k_B s : ℕ) (W : Finset (Fin (k_A * k_B + s))) (i : Fin k_A) : ℕ :=
  (W ∩ workerClass k_A k_B s (rearrangePerm k_A k_B s W i)).card

/-- Definitional expansion of `rearrangedDelta`. -/
theorem rearrangedDelta_def (k_A k_B s : ℕ) (W : Finset (Fin (k_A * k_B + s)))
    (i : Fin k_A) : rearrangedDelta k_A k_B s W i =
      (W ∩ workerClass k_A k_B s (rearrangePerm k_A k_B s W i)).card := by rfl

/-- Cardinality of the `i`-th rearranged worker class. -/
def rearrangedClassCard (k_A k_B s : ℕ) (W : Finset (Fin (k_A * k_B + s)))
    (i : Fin k_A) : ℕ :=
  (workerClass k_A k_B s (rearrangePerm k_A k_B s W i)).card

/-- Definitional expansion of `rearrangedClassCard`. -/
theorem rearrangedClassCard_def (k_A k_B s : ℕ) (W : Finset (Fin (k_A * k_B + s)))
    (i : Fin k_A) : rearrangedClassCard k_A k_B s W i =
      (workerClass k_A k_B s (rearrangePerm k_A k_B s W i)).card := by rfl

/-- When `s ≤ k_A`, every rearranged worker class has cardinality `k_B` or `k_B + 1`. -/
theorem rearrangedClassCard_eq_or_eq {k_A k_B s : ℕ} [NeZero k_A] (hs : s ≤ k_A)
    (W : Finset (Fin (k_A * k_B + s))) (i : Fin k_A) :
    rearrangedClassCard k_A k_B s W i = k_B ∨ rearrangedClassCard k_A k_B s W i = k_B + 1 :=
  card_workerClass_eq_or_eq hs (rearrangePerm k_A k_B s W i)

/-- Each `rearrangedDelta` is bounded above by the corresponding `rearrangedClassCard`. -/
theorem rearrangedDelta_le_rearrangedClassCard (k_A k_B s : ℕ)
    (W : Finset (Fin (k_A * k_B + s))) (i : Fin k_A) :
    rearrangedDelta k_A k_B s W i ≤ rearrangedClassCard k_A k_B s W i :=
  Finset.card_le_card Finset.inter_subset_right

/-- The sum of `rearrangedDelta k_A k_B s W i` over `i : Fin k_A` equals `W.card`. -/
theorem sum_rearrangedDelta (k_A k_B s : ℕ) [NeZero k_A] (W : Finset (Fin (k_A * k_B + s))) :
    ∑ i : Fin k_A, rearrangedDelta k_A k_B s W i = W.card := by
  simp only [rearrangedDelta_def]
  rw [Equiv.sum_comp (rearrangePerm k_A k_B s W) (fun q ↦ (W ∩ workerClass k_A k_B s q).card)]
  exact sum_card_inter_workerClass k_A k_B s W

/-- When `s ≤ k_A`, at most `s` rearranged worker classes have cardinality `k_B + 1`. -/
theorem card_filter_rearrangedClassCard_eq_succ_le {k_A k_B s : ℕ} [NeZero k_A] (hs : s ≤ k_A)
    (W : Finset (Fin (k_A * k_B + s))) :
    (Finset.univ.filter
      (fun i : Fin k_A ↦ rearrangedClassCard k_A k_B s W i = k_B + 1)).card ≤ s := by
  simp only [Finset.card_filter, rearrangedClassCard_def]
  rw [Equiv.sum_comp (rearrangePerm k_A k_B s W)
    (fun q ↦ if (workerClass k_A k_B s q).card = k_B + 1 then 1 else 0),
    ← Finset.card_filter, card_filter_card_workerClass_eq_succ hs]

private lemma rearrangeKey_rearrangePerm_anti {k_A k_B s : ℕ}
    (W : Finset (Fin (k_A * k_B + s))) {i j : Fin k_A} (hij : i ≤ j) :
    rearrangedDelta k_A k_B s W j * (k_B + 2) +
        (k_B + 1 - rearrangedClassCard k_A k_B s W j) ≤
      rearrangedDelta k_A k_B s W i * (k_B + 2) +
        (k_B + 1 - rearrangedClassCard k_A k_B s W i) := by
  have h : rearrangeKey k_A k_B s W (rearrangePerm k_A k_B s W j) ≤
      rearrangeKey k_A k_B s W (rearrangePerm k_A k_B s W i) := by
    rw [rearrangePerm_def]; exact Tuple.antitone_sortDesc (rearrangeKey k_A k_B s W) hij
  simpa only [rearrangeKey_def, ← rearrangedDelta_def, ← rearrangedClassCard_def] using h

/-- Antitone property of rearranged worker counts: `i ≤ j` implies `rearrangedDelta j ≤ i`. -/
theorem rearrangedDelta_anti (k_A k_B s : ℕ)
    (W : Finset (Fin (k_A * k_B + s))) {i j : Fin k_A} (hij : i ≤ j) :
    rearrangedDelta k_A k_B s W j ≤ rearrangedDelta k_A k_B s W i := by
  have hanti := rearrangeKey_rearrangePerm_anti W hij
  by_contra hlt
  have hmul := Nat.mul_le_mul_right (k_B + 2) (Nat.succ_le_of_lt (Nat.lt_of_not_le hlt))
  rw [Nat.add_one_mul] at hmul
  have := Nat.sub_le (k_B + 1) (rearrangedClassCard k_A k_B s W i); omega

/-- Tie-breaking property of rearranged class cardinalities: when `s ≤ k_A`, `i ≤ j`, and
`rearrangedDelta k_A k_B s W i = rearrangedDelta k_A k_B s W j`, smaller classes come first. -/
theorem rearrangedClassCard_tie {k_A k_B s : ℕ} [NeZero k_A] (hs : s ≤ k_A)
    (W : Finset (Fin (k_A * k_B + s))) {i j : Fin k_A} (hij : i ≤ j)
    (hδ : rearrangedDelta k_A k_B s W i = rearrangedDelta k_A k_B s W j) :
    rearrangedClassCard k_A k_B s W i ≤ rearrangedClassCard k_A k_B s W j := by
  have hanti := rearrangeKey_rearrangePerm_anti W hij; rw [hδ] at hanti
  have := rearrangedClassCard_eq_or_eq hs W i; have := rearrangedClassCard_eq_or_eq hs W j; omega

/-- Incremental `A`-blocks contributed by rearranged class `i` relative to `j.val < i.val`. -/
def newBlocksA (k_A ω_A : ℕ) [NeZero k_A] (π : Equiv.Perm (Fin k_A)) (i : Fin k_A) :
    Finset (Fin k_A) :=
  cyclicWindow k_A ω_A (π i).val \
    (Finset.univ.filter (fun j : Fin k_A ↦ j.val < i.val)).biUnion
      (fun j ↦ cyclicWindow k_A ω_A (π j).val)

/-- Definitional expansion of `newBlocksA`. -/
theorem newBlocksA_def (k_A ω_A : ℕ) [NeZero k_A] (π : Equiv.Perm (Fin k_A)) (i : Fin k_A) :
    newBlocksA k_A ω_A π i = cyclicWindow k_A ω_A (π i).val \
      (Finset.univ.filter (fun j : Fin k_A ↦ j.val < i.val)).biUnion
        (fun j ↦ cyclicWindow k_A ω_A (π j).val) := by rfl

/-- Each incremental `A`-block set `newBlocksA k_A ω_A π i` lies in
`cyclicWindow k_A ω_A (π i)`. -/
theorem newBlocksA_subset_cyclicWindow (k_A ω_A : ℕ) [NeZero k_A]
    (π : Equiv.Perm (Fin k_A)) (i : Fin k_A) :
    newBlocksA k_A ω_A π i ⊆ cyclicWindow k_A ω_A (π i).val := Finset.sdiff_subset

/-- The incremental `A`-block sets `newBlocksA k_A ω_A π i` are pairwise disjoint over
`Fin k_A`. -/
theorem pairwiseDisjoint_newBlocksA (k_A ω_A : ℕ) [NeZero k_A] (π : Equiv.Perm (Fin k_A)) :
    ((Finset.univ : Finset (Fin k_A)) : Set (Fin k_A)).PairwiseDisjoint
      (newBlocksA k_A ω_A π) := by
  intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
  rw [newBlocksA_def, Finset.mem_sdiff, Finset.mem_biUnion] at hu₁ hu₂
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact hu₂.2 ⟨i₁, by simp [hlt], hu₁.1⟩
  · exact hne rfl
  · exact hu₁.2 ⟨i₂, by simp [hgt], hu₂.1⟩

/-- For every prefix cutoff `t`, the union of `newBlocksA k_A ω_A π j` over `j.val ≤ t` equals the
union of `cyclicWindow k_A ω_A (π j).val` over `j.val ≤ t`. -/
theorem biUnion_newBlocksA_filter_le (k_A ω_A : ℕ) [NeZero k_A]
    (π : Equiv.Perm (Fin k_A)) (t : ℕ) :
    (Finset.univ.filter (fun j : Fin k_A ↦ j.val ≤ t)).biUnion (newBlocksA k_A ω_A π) =
      (Finset.univ.filter (fun j : Fin k_A ↦ j.val ≤ t)).biUnion
        (fun j ↦ cyclicWindow k_A ω_A (π j).val) := by
  apply Finset.Subset.antisymm
  · intro u hu; rw [Finset.mem_biUnion] at hu ⊢; rcases hu with ⟨j, hj, huj⟩
    exact ⟨j, hj, newBlocksA_subset_cyclicWindow k_A ω_A π j huj⟩
  · intro u hu; rw [Finset.mem_biUnion] at hu ⊢; classical
    set J := Finset.univ.filter
      (fun j : Fin k_A ↦ j.val ≤ t ∧ u ∈ cyclicWindow k_A ω_A (π j).val)
    have hJ : J.Nonempty := by
      rcases hu with ⟨j, hj, huj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, huj⟩⟩
    have hj₀ := (Finset.mem_filter.mp (Finset.min'_mem J hJ)).2
    refine ⟨J.min' hJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀.1⟩, ?_⟩
    rw [newBlocksA_def, Finset.mem_sdiff, Finset.mem_biUnion]
    refine ⟨hj₀.2, fun ⟨j', hj', huj'⟩ ↦ ?_⟩
    have hj'_lt : j' < J.min' hJ := (Finset.mem_filter.mp hj').2
    exact not_le_of_gt hj'_lt (Finset.min'_le J j'
      (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans (Nat.le_of_lt hj'_lt) hj₀.1, huj'⟩))

/-- Prefix sum lower bound `ω_A + t ≤ ∑_{j.val ≤ t} (newBlocksA k_A ω_A π j).card` for
`1 ≤ ω_A ≤ k_A` and `t ≤ k_A - ω_A`. -/
theorem add_le_sum_card_newBlocksA {k_A ω_A : ℕ} [NeZero k_A]
    (hω_A : 1 ≤ ω_A) (hω_Ak : ω_A ≤ k_A) (π : Equiv.Perm (Fin k_A)) {t : ℕ}
    (ht : t ≤ k_A - ω_A) :
    ω_A + t ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin k_A ↦ j.val ≤ t),
        (newBlocksA k_A ω_A π j).card := by
  set P := Finset.univ.filter (fun j : Fin k_A ↦ j.val ≤ t)
  have hdisj : (P : Set (Fin k_A)).PairwiseDisjoint (newBlocksA k_A ω_A π) :=
    (pairwiseDisjoint_newBlocksA k_A ω_A π).subset (Finset.coe_subset.mpr (Finset.subset_univ P))
  rw [← Finset.card_biUnion hdisj, biUnion_newBlocksA_filter_le]
  set S := P.image π
  have hbi : P.biUnion (fun j ↦ cyclicWindow k_A ω_A (π j).val) =
      S.biUnion (fun q ↦ cyclicWindow k_A ω_A q.val) := by ext x; simp [S]
  rw [hbi]
  have hS_card : S.card = t + 1 := by
    rw [Finset.card_image_of_injective P π.injective, card_filter_val_le k_A t (by omega)]
  have := claim_cyclicA (S := S) hω_A hω_Ak (by omega) (by omega); omega

/-- Disjoint product-block decomposition bounding
`∑ i, (newBlocksA k_A ω_A (rearrangePerm k_A k_B s W) i).card * perBlockBound ...` above by the
number of participating unknown block pairs in `W`. -/
theorem sum_newBlocksA_mul_perBlockBound_le_card_biUnion
    {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hs : s ≤ k_A) (hω_B : 1 ≤ ω_B) (hω_Bk : ω_B ≤ k_B) (W : Finset (Fin (k_A * k_B + s))) :
    ∑ i : Fin k_A, (newBlocksA k_A ω_A (rearrangePerm k_A k_B s W) i).card *
      perBlockBound ω_B k_B (rearrangedDelta k_A k_B s W i) (rearrangedClassCard k_A k_B s W i) ≤
      (W.biUnion (matMatUnknownSupport k_A k_B s ω_A ω_B)).card := by
  set π := rearrangePerm k_A k_B s W
  let U : Fin k_A → Finset (Fin k_A × Fin k_B) := fun i ↦ newBlocksA k_A ω_A π i ×ˢ
    ((W ∩ workerClass k_A k_B s (π i)).biUnion (matMatSupportB k_A k_B s ω_B))
  have hU_disj : ((Finset.univ : Finset (Fin k_A)) : Set (Fin k_A)).PairwiseDisjoint U :=
    fun i₁ hi₁ i₂ hi₂ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ Finset.disjoint_left.mp
      (pairwiseDisjoint_newBlocksA k_A ω_A π hi₁ hi₂ hne)
      (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1
  have hU_sub : (Finset.univ : Finset (Fin k_A)).biUnion U ⊆
      W.biUnion (matMatUnknownSupport k_A k_B s ω_A ω_B) := by
    intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpU⟩
    have hsub_prod : U i ⊆ (W ∩ workerClass k_A k_B s (π i)).biUnion
        (matMatUnknownSupport k_A k_B s ω_A ω_B) := by
      rw [biUnion_matMatUnknownSupport_of_subset_workerClass Finset.inter_subset_right]
      exact Finset.product_subset_product_left (newBlocksA_subset_cyclicWindow k_A ω_A π i)
    exact Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_left (hsub_prod hpU)
  calc
    ∑ i : Fin k_A, (newBlocksA k_A ω_A π i).card *
        perBlockBound ω_B k_B (rearrangedDelta k_A k_B s W i) (rearrangedClassCard k_A k_B s W i)
      ≤ ∑ i : Fin k_A, (U i).card := Finset.sum_le_sum fun i _ ↦ by
        simp only [U, Finset.card_product, rearrangedDelta_def, rearrangedClassCard_def]
        exact Nat.mul_le_mul_left _
          (perBlockBound_le_card_biUnion_matMatSupportB hs hω_B hω_Bk Finset.inter_subset_right)
    _ = ((Finset.univ : Finset (Fin k_A)).biUnion U).card := (Finset.card_biUnion hU_disj).symm
    _ ≤ (W.biUnion (matMatUnknownSupport k_A k_B s ω_A ω_B)).card := Finset.card_le_card hU_sub

/-! ### Lemma 1 and Corollary 2 -/

/-- Intermediate `rhoSeq` prefix-sum chain relating `W.card` to the active `rhoSeq` prefix sum and
the active `rhoSeq` prefix sum to `(W.biUnion (matMatUnknownSupport ...)).card`. -/
theorem lemma_no_of_unknowns_rhoSeq_chain {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B)
    (W : Finset (Fin (k_A * k_B + s))) (hW : W.card ≤ k_A * k_B) :
    W.card ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B (rearrangedDelta k_A k_B s W) (rearrangedClassCard k_A k_B s W) i ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B (rearrangedDelta k_A k_B s W) (rearrangedClassCard k_A k_B s W) i ≤
        (W.biUnion (matMatUnknownSupport k_A k_B s ω_A ω_B)).card := by
  have hsum_delta := sum_rearrangedDelta k_A k_B s W
  have h1 := sum_delta_le_sum_rhoSeq hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω
    (rearrangedDelta k_A k_B s W) (rearrangedClassCard k_A k_B s W)
    (rearrangedClassCard_eq_or_eq hs W) (card_filter_rearrangedClassCard_eq_succ_le hs W)
    (rearrangedDelta_le_rearrangedClassCard k_A k_B s W)
    (fun _ _ hij ↦ rearrangedDelta_anti k_A k_B s W hij)
    (fun _ _ hij htie ↦ rearrangedClassCard_tie hs W hij htie) (hsum_delta.trans_le hW)
  have h2 := sum_rhoSeq_le_sum_mul_perBlockBound (k_A := k_A) (ω_A := ω_A) (ω_B := ω_B)
    (k_B := k_B) (by omega) (by omega) (by omega) (by omega)
    (rearrangedDelta k_A k_B s W) (rearrangedClassCard k_A k_B s W)
    (fun i ↦ (newBlocksA k_A ω_A (rearrangePerm k_A k_B s W) i).card)
    (fun _ _ hij ↦ rearrangedDelta_anti k_A k_B s W hij)
    (fun _ _ hij htie ↦ rearrangedClassCard_tie hs W hij htie)
    (fun _ ht ↦ add_le_sum_card_newBlocksA (by omega) (by omega) _ ht)
  have h3 := sum_newBlocksA_mul_perBlockBound_le_card_biUnion
    (k_B := k_B) (ω_A := ω_A) (ω_B := ω_B) hs (by omega) (by omega) W
  exact ⟨hsum_delta.symm.trans_le h1, h2.trans h3⟩

/-- For `k_B ≤ k_A`, `s ≤ k_A`, `1 < ω_A < k_A`, `1 < ω_B < k_B`, `ω_B ≤ ω_A`, and
`s < ω_A * ω_B`, the number of participating unknown block pairs across any subset `W` of at most
`k_A * k_B` worker nodes is at least `W.card`. -/
theorem lemma_no_of_unknowns {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B)
    (W : Finset (Fin (k_A * k_B + s))) (hW : W.card ≤ k_A * k_B) :
    W.card ≤ (W.biUnion (matMatUnknownSupport k_A k_B s ω_A ω_B)).card :=
  have hchain := lemma_no_of_unknowns_rhoSeq_chain hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt
    hω_AB hs_ω W hW
  hchain.1.trans hchain.2

/-- Weight-two rearranged sum bound: for `3 ≤ k_B ≤ k_A`, `s ≤ 3`, and `W.card ≤ k_A * k_B`, the
sum of `rearrangedDelta k_A k_B s W` is at most the active weight-two `rhoSeq` prefix sum. -/
theorem cor_toy_example_eq_provehall {k_A k_B s : ℕ}
    (hk_B : 3 ≤ k_B) (hk_AB : k_B ≤ k_A) (hs : s ≤ 3)
    (W : Finset (Fin (k_A * k_B + s))) (hW : W.card ≤ k_A * k_B) :
    ∑ i : Fin k_A, rearrangedDelta k_A k_B s W i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - 2),
        rhoSeq 2 2 k_B (rearrangedDelta k_A k_B s W) (rearrangedClassCard k_A k_B s W) i := by
  have : NeZero k_A := ⟨by omega⟩
  have hs' : s ≤ k_A := by omega
  exact sum_delta_le_sum_rhoSeq_two hk_B hk_AB hs
    (rearrangedDelta k_A k_B s W) (rearrangedClassCard k_A k_B s W)
    (rearrangedClassCard_eq_or_eq hs' W) (card_filter_rearrangedClassCard_eq_succ_le hs' W)
    (rearrangedDelta_le_rearrangedClassCard k_A k_B s W)
    (fun _ _ hij ↦ rearrangedDelta_anti k_A k_B s W hij)
    (fun _ _ hij htie ↦ rearrangedClassCard_tie hs' W hij htie)
    ((sum_rearrangedDelta k_A k_B s W).trans_le hW)

/-- Weight-two unknown-count lower bound: for `3 ≤ k_B ≤ k_A`, `s ≤ 3`, and `ω_A = ω_B = 2`, the
number of participating unknown block pairs within any subset `W` of at most `k_A * k_B` worker
nodes is at least `W.card`. -/
theorem cor_toy_example {k_A k_B s : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_B : 3 ≤ k_B) (hk_AB : k_B ≤ k_A) (hs : s ≤ 3)
    (W : Finset (Fin (k_A * k_B + s))) (hW : W.card ≤ k_A * k_B) :
    W.card ≤ (W.biUnion (matMatUnknownSupport k_A k_B s 2 2)).card :=
  lemma_no_of_unknowns hk_AB (by omega) (by decide) (by omega) (by decide)
    (by omega) (by decide) (by omega) W hW

/-! ### Appendix B -/

/-- Concrete 24-worker subset `W = Finset.univ \ {2, 4, 5}` on `(k_A, k_B, s, ω_A, ω_B) =
(6, 4, 3, 2, 2)` whose rearranged second class (`i = 1`, `1 ≤ 6 - 2`) has `rearrangedDelta = 5`
and `rhoSeq = 4`, so `CoversItself` fails at `i = 1` while `W.card ≤ (W.biUnion ...).card`
holds. -/
theorem claim_cover_worker_counterexample_n27 :
    let W : Finset (Fin (6 * 4 + 3)) := Finset.univ \ {2, 4, 5}
    W.card = 6 * 4 ∧ ((1 : Fin 6).val ≤ 6 - 2) ∧ rearrangedDelta 6 4 3 W 1 = 5 ∧
      rhoSeq 2 2 4 (rearrangedDelta 6 4 3 W) (rearrangedClassCard 6 4 3 W) 1 = 4 ∧
      ¬ CoversItself 2 2 4 (rearrangedDelta 6 4 3 W) (rearrangedClassCard 6 4 3 W) 1 ∧
      W.card ≤ (W.biUnion (matMatUnknownSupport 6 4 3 2 2)).card := by
  dsimp only
  set W : Finset (Fin (6 * 4 + 3)) := Finset.univ \ {2, 4, 5}
  have hW_card : W.card = 6 * 4 := by decide
  have hδ1 : rearrangedDelta 6 4 3 W 1 = 5 := by
    have hc0 : (W ∩ workerClass 6 4 3 0).card = 5 := by simp only [workerClass_def]; decide
    have hc1 : (W ∩ workerClass 6 4 3 1).card = 5 := by simp only [workerClass_def]; decide
    have hne : (rearrangePerm 6 4 3 W).symm 0 ≠ (rearrangePerm 6 4 3 W).symm 1 :=
      (rearrangePerm 6 4 3 W).symm.injective.ne (by decide)
    have hge5 : 5 ≤ rearrangedDelta 6 4 3 W 1 := by
      by_cases h0 : (1 : Fin 6) ≤ (rearrangePerm 6 4 3 W).symm 0
      · simpa only [rearrangedDelta_def, Equiv.apply_symm_apply, hc0] using
          rearrangedDelta_anti 6 4 3 W h0
      · have h1 : (1 : Fin 6) ≤ (rearrangePerm 6 4 3 W).symm 1 := by
          have hv0 : ((rearrangePerm 6 4 3 W).symm 0).val = 0 := by omega
          exact Nat.pos_of_ne_zero fun hv1 ↦ hne (Fin.ext (hv0.trans hv1.symm))
        simpa only [rearrangedDelta_def, Equiv.apply_symm_apply, hc1] using
          rearrangedDelta_anti 6 4 3 W h1
    have hle5 : rearrangedDelta 6 4 3 W 1 ≤ 5 := by
      have hle := rearrangedDelta_le_rearrangedClassCard 6 4 3 W 1
      rcases rearrangedClassCard_eq_or_eq (by decide : 3 ≤ 6) W 1 with hc | hc <;> omega
    omega
  have hrho1 : rhoSeq 2 2 4 (rearrangedDelta 6 4 3 W) (rearrangedClassCard 6 4 3 W) 1 = 4 := by
    rw [rhoSeq_of_pos_of_le 2 2 4 _ _ (by decide) (by decide), rhoStep_def,
      perBlockBound_eq_of_ge (by decide) (by decide) (by omega)]
  have hnot : ¬ CoversItself 2 2 4 (rearrangedDelta 6 4 3 W) (rearrangedClassCard 6 4 3 W) 1 :=
    not_coversItself_of_pos_of_eq_succ (by decide) (by decide) _ _ (by decide) (by decide) hδ1
  exact ⟨hW_card, by decide, hδ1, hrho1, hnot,
    cor_toy_example (by decide) (by decide) (by decide) W (le_of_eq hW_card)⟩

/-- Concrete 29-worker subset `W = Finset.univ \ (workerClass 6 5 5 5 ∪ {34})` on valid coding
parameters `(k_A, k_B, s, ω_A, ω_B) = (6, 5, 5, 4, 2)` (`W.card = 29 ≤ 6 * 5 = 30`) whose
rearranged counts are `![6, 6, 6, 6, 5, 0]`: `α = 4 > 3 = k_A - ω_A + 1`, the tail sum over
`6 - 4 < i.val` is `11 ≤ (4 - 1) * 5 - 4`, and `κ = 5 > 2 = k_A - ω_A`, yet `{i | i.val < 4}`
fails `CoversDisjoint` with `{i | 6 - 4 < i.val}` while `W.card ≤ (W.biUnion ...).card` holds. -/
theorem claim_excess_difference_worker_counterexample_n35 :
    let W : Finset (Fin (6 * 5 + 5)) := Finset.univ \ (workerClass 6 5 5 5 ∪ {34})
    let δ := rearrangedDelta 6 5 5 W
    let c := rearrangedClassCard 6 5 5 W
    W.card = 29 ∧ W.card ≤ 6 * 5 ∧ δ = ![6, 6, 6, 6, 5, 0] ∧
      (∀ i : Fin 6, i.val < 4 → δ i = 5 + 1) ∧
      (∑ j ∈ Finset.univ.filter (fun i : Fin 6 ↦ 6 - 4 < i.val), δ j ≤ (4 - 1) * 5 - 4) ∧
      (∀ i : Fin 6, i.val < 5 → ¬ (δ i ≤ 5 - 1)) ∧ (δ 5 ≤ 5 - 1) ∧
      ¬ CoversDisjoint 4 2 5 δ c
        (Finset.univ.filter (fun i : Fin 6 ↦ i.val < 4))
        (Finset.univ.filter (fun i : Fin 6 ↦ 6 - 4 < i.val)) ∧
      W.card ≤ (W.biUnion (matMatUnknownSupport 6 5 5 4 2)).card := by
  dsimp only
  set W : Finset (Fin (6 * 5 + 5)) := Finset.univ \ (workerClass 6 5 5 5 ∪ {34})
  have hW_card : W.card = 29 := by simp only [W, workerClass_def]; decide
  have hsum : ∑ i : Fin 6, rearrangedDelta 6 5 5 W i = 29 :=
    (sum_rearrangedDelta 6 5 5 W).trans hW_card
  rw [Fin.sum_univ_six] at hsum
  have hle6 : ∀ i : Fin 6, rearrangedDelta 6 5 5 W i ≤ 6 := fun i ↦ by
    have := rearrangedDelta_le_rearrangedClassCard 6 5 5 W i
    rcases rearrangedClassCard_eq_or_eq (by decide : 5 ≤ 6) W i with hc | hc <;> omega
  have hc5 : (W ∩ workerClass 6 5 5 5).card = 0 := by simp only [W, workerClass_def]; decide
  have hδ5_le : rearrangedDelta 6 5 5 W 5 ≤ 0 := by
    have hq : (rearrangePerm 6 5 5 W).symm 5 ≤ 5 := Fin.le_last _
    simpa only [rearrangedDelta_def, Equiv.apply_symm_apply, hc5] using
      rearrangedDelta_anti 6 5 5 W hq
  have h01 := rearrangedDelta_anti 6 5 5 W (by decide : (0 : Fin 6) ≤ 1)
  have h12 := rearrangedDelta_anti 6 5 5 W (by decide : (1 : Fin 6) ≤ 2)
  have h23 := rearrangedDelta_anti 6 5 5 W (by decide : (2 : Fin 6) ≤ 3)
  have h34 := rearrangedDelta_anti 6 5 5 W (by decide : (3 : Fin 6) ≤ 4)
  have h0 := hle6 0
  have hδ_eq : rearrangedDelta 6 5 5 W = ![6, 6, 6, 6, 5, 0] := by
    ext i; fin_cases i <;> simp <;> omega
  refine ⟨hW_card, by omega, hδ_eq, ?_, ?_, ?_, ?_,
    not_coversDisjoint_of_gt (by decide) (by decide) _ _,
    lemma_no_of_unknowns (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) W (by omega)⟩ <;> (rw [hδ_eq]; decide)

end Papers.arxiv_2301_12685
