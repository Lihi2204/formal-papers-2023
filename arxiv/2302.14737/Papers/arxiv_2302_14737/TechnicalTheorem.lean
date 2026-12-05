module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Dmitrii Zakharov, "On the
   Erd\H{o}s--Ginzburg--Ziv Problem in large dimension", arXiv:2302.14737,
   https://arxiv.org/abs/2302.14737. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BorensteinCroot
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2302_14737.Preparations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small Iterated Sumsets Force Zero-Sum `p`-Element Subsets in `𝔽_p^n`

This module formalizes the inductive proof that subsets of `Fin n → ZMod p` with small iterated
sumset growth contain `p` distinct elements summing to `0`, following Sauermann and Zakharov
(*On the Erdős–Ginzburg–Ziv Problem in large dimension*, `arXiv:2302.14737v1`) in Lean with standard
axioms (plus the allowlisted Borenstein–Croot pillar `Finset.borenstein_croot_higher_bsg`):

1. **Bad Sums, Bad `ℓ`-Subsets, and Greedy Rainbow Replacement**:
   - `zeroSumTargetSubsets A ℓ w` collects all `ℓ`-element subsets of `A` summing to `w`, and
     `IsBadSum A ℓ p w` / `IsBadSubset A ℓ p B` formalize `p`-coverability of those `ℓ`-element
     representations inside `A`.
   - `containsZeroSumSubset_of_good_subset` combines bounded-multiplicity zero-sum `p`-tuples
     (`prop_repetitions_solutions_const`), rainbow partitioning (`lem_rainbow_sets`), and greedy
     disjoint `ℓ`-subset replacement to deduce `ContainsZeroSumSubset A p` from any sufficiently
     large subset `A' ⊆ A` free of bad `ℓ`-subsets.
2. **Deterministic Caro–Wei Bound and Base Case `c = 3 / 2`**:
   - We prove the deterministic Caro–Wei independent-set bound on `2`-uniform edge families and
     deduce the quadratic Turán inequality `(#V : ℝ) ^ 2 ≤ (#I : ℝ) * (2 * (#E : ℝ) + (#V : ℝ))`.
   - For `ℓ = 2`, distinct `2`-subsets with sum `w` are disjoint, bounding the total number of bad
     pairs by `p * #(A + A)` and establishing `lem_technical_three_halves`.
3. **Borenstein–Croot Wrapper, Finite Bernoulli Alteration, and Induction Step**:
   - `thm_borenstein_croot` exports the higher-uniformity Balog–Szemerédi–Gowers theorem in the
     paper namespace.
   - `exists_good_subset_of_bad_card_bound` proves the `ℓ`-uniform subset alteration bound via exact
     finite Bernoulli polynomial weights on `A.powerset` without measure-theoretic overhead.
   - `thm_technical` completes the induction over half-integer exponents `c = h / 2` (`h ≥ 3`) and
     extends by monotonicity of real powers to every exponent `c > 1`.

## Main declarations

* `Papers.arxiv_2302_14737.zeroSumTargetSubsets`,
  `Papers.arxiv_2302_14737.zeroSumTargetSubsets_def`,
  `Papers.arxiv_2302_14737.mem_zeroSumTargetSubsets_iff`,
  `Papers.arxiv_2302_14737.IsBadSum`,
  `Papers.arxiv_2302_14737.isBadSum_def`,
  `Papers.arxiv_2302_14737.isBadSum_iff`,
  `Papers.arxiv_2302_14737.IsBadSubset`,
  `Papers.arxiv_2302_14737.isBadSubset_def`,
  `Papers.arxiv_2302_14737.isBadSubset_iff`:
  target-sum `ℓ`-element subsets and `p`-coverable bad sums / bad `ℓ`-subsets.
* `Papers.arxiv_2302_14737.containsZeroSumSubset_of_good_subset`:
  shared greedy rainbow replacement engine producing `p` distinct elements of `A` summing to `0`.
* `Papers.arxiv_2302_14737.lem_technical_three_halves`:
  base case `c = 3 / 2`, `ℓ = 2` via pairwise disjointness of sum-`w` pairs and Caro–Wei.
* `Papers.arxiv_2302_14737.thm_borenstein_croot`:
  higher-uniformity Balog–Szemerédi–Gowers theorem for restricted `k`-tuple sumsets.
* `Papers.arxiv_2302_14737.exists_good_subset_of_bad_card_bound`:
  finite Bernoulli expectation and deletion lemma eliminating a sparse `ℓ`-uniform family.
* `Papers.arxiv_2302_14737.thm_technical`:
  main inductive small-sumset zero-sum theorem for all `c > 1`.

## Source correspondence

Corresponds to Section 2 and Section 4 of `main.tex`
(`arXiv:2302.14737v1`):
* Section 2.1: `thm_technical`.
* Section 4.1 (Induction beginning `c = 3 / 2`): `lem_technical_three_halves`, built on the Caro–Wei
  independent-set bound and `containsZeroSumSubset_of_good_subset`.
* Section 4.2:
  * `\label{thm-borenstein-croot}` -> `thm_borenstein_croot`.
  * Bad sums and bad `ℓ`-subsets -> `zeroSumTargetSubsets`, `IsBadSum`, `IsBadSubset`.
  * Probabilistic subset sampling and alteration ->
    `exists_good_subset_of_bad_card_bound`.
  * Rainbow greedy replacement and half-integer induction ->
    `containsZeroSumSubset_of_good_subset`, `thm_technical`.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2302_14737

/-! ### 1. Bad Sums, Bad `ℓ`-Subsets, and Greedy Rainbow Replacement -/

/-- The family of `ℓ`-element subsets of `A` whose elements sum to `w`. -/
def zeroSumTargetSubsets {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (ℓ : ℕ) (w : G) : Finset (Finset G) :=
  (A.powersetCard ℓ).filter fun B ↦ ∑ v ∈ B, v = w

/-- Definitional unfolding of `zeroSumTargetSubsets`. -/
theorem zeroSumTargetSubsets_def {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (ℓ : ℕ) (w : G) :
    zeroSumTargetSubsets A ℓ w = (A.powersetCard ℓ).filter fun B ↦ ∑ v ∈ B, v = w := by
  rfl

/-- Membership characterization for `zeroSumTargetSubsets`. -/
@[simp, grind =]
theorem mem_zeroSumTargetSubsets_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {ℓ : ℕ} {w : G} {B : Finset G} :
    B ∈ zeroSumTargetSubsets A ℓ w ↔ B ∈ A.powersetCard ℓ ∧ ∑ v ∈ B, v = w := by
  exact Finset.mem_filter

/-- A group element `w` is a bad sum for `(A, ℓ, p)` if `w ∈ ℓ • A` and the family of `ℓ`-element
subsets of `A` summing to `w` admits a set cover inside `A` of cardinality at most `p`. -/
def IsBadSum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (ℓ p : ℕ) (w : G) : Prop :=
  w ∈ ℓ • A ∧ HasSetCoverLe A (zeroSumTargetSubsets A ℓ w) p

/-- Definitional unfolding of `IsBadSum`. -/
theorem isBadSum_def {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (ℓ p : ℕ) (w : G) :
    IsBadSum A ℓ p w = (w ∈ ℓ • A ∧ HasSetCoverLe A (zeroSumTargetSubsets A ℓ w) p) := by
  rfl

/-- Equivalence characterization of `IsBadSum`. -/
theorem isBadSum_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {ℓ p : ℕ} {w : G} :
    IsBadSum A ℓ p w ↔ w ∈ ℓ • A ∧ HasSetCoverLe A (zeroSumTargetSubsets A ℓ w) p := by
  rfl

/-- An `ℓ`-element subset `B` of `A` is bad for `(A, ℓ, p)` if `B ∈ A.powersetCard ℓ` and its sum
`∑ v ∈ B, v` satisfies `IsBadSum A ℓ p`. -/
def IsBadSubset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (ℓ p : ℕ) (B : Finset G) : Prop :=
  B ∈ A.powersetCard ℓ ∧ IsBadSum A ℓ p (∑ v ∈ B, v)

/-- Definitional unfolding of `IsBadSubset`. -/
theorem isBadSubset_def {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (ℓ p : ℕ) (B : Finset G) :
    IsBadSubset A ℓ p B = (B ∈ A.powersetCard ℓ ∧ IsBadSum A ℓ p (∑ v ∈ B, v)) := by
  rfl

/-- Equivalence characterization of `IsBadSubset`. -/
theorem isBadSubset_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {ℓ p : ℕ} {B : Finset G} :
    IsBadSubset A ℓ p B ↔ B ∈ A.powersetCard ℓ ∧ IsBadSum A ℓ p (∑ v ∈ B, v) := by
  rfl

private lemma sum_mem_nsmul_of_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hBA : B ⊆ A) : (∑ v ∈ B, v) ∈ #B • A := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B₀ ha ih =>
    rw [Finset.card_insert_of_notMem ha, succ_nsmul', Finset.sum_insert ha]
    exact Finset.add_mem_add (hBA (Finset.mem_insert_self a B₀))
      (ih ((Finset.subset_insert a B₀).trans hBA))

private lemma sum_mem_nsmul_of_mem_powersetCard {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {ℓ : ℕ} (hB : B ∈ A.powersetCard ℓ) : (∑ v ∈ B, v) ∈ ℓ • A := by
  obtain ⟨hBA, hcard⟩ := Finset.mem_powersetCard.mp hB
  exact hcard ▸ sum_mem_nsmul_of_subset hBA

private lemma isBadSubset_iff_hasSetCoverLe_of_mem_powersetCard {G : Type*} [AddCommGroup G]
    [DecidableEq G] {A B : Finset G} {ℓ p : ℕ} (hB : B ∈ A.powersetCard ℓ) :
    IsBadSubset A ℓ p B ↔ HasSetCoverLe A (zeroSumTargetSubsets A ℓ (∑ v ∈ B, v)) p := by
  rw [isBadSubset_iff, isBadSum_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hB, sum_mem_nsmul_of_mem_powersetCard hB, h⟩⟩

/-- Shared greedy rainbow replacement lemma: if `A' ⊆ A ⊆ Fin n → ZMod p` satisfies
`p ^ 2 * (multicolorRepetitionConst (1 / ℓ)) ^ n < #A'` (`1 ≤ ℓ < p`) and contains no `ℓ`-subset
that is bad in `A`, then `A` contains `p` distinct elements summing to `0`. -/
theorem containsZeroSumSubset_of_good_subset {p n ℓ : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hℓ : 1 ≤ ℓ) (hℓp : ℓ < p) {A A' : Finset (Fin n → ZMod p)} (hA'A : A' ⊆ A)
    (hA'_card : (p : ℝ) ^ 2 * (multicolorRepetitionConst (1 / (ℓ : ℝ))) ^ n < (#A' : ℝ))
    (hgood : ∀ B ∈ A'.powersetCard ℓ, ¬ IsBadSubset A ℓ p B) :
    ContainsZeroSumSubset A p := by
  let lam : ℝ := 1 / (ℓ : ℝ)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one hℓ_pos]
    exact_mod_cast hℓ
  have hplam : 1 / lam < (p : ℝ) := by
    rw [one_div_one_div]
    exact_mod_cast hℓp
  obtain ⟨y, hyA', hysum, hymult⟩ :=
    prop_repetitions_solutions_const hlam0 hlam1 hp hplam hn hA'_card
  have hcol : ∀ v : Fin n → ZMod p,
      (#((Finset.univ : Finset (Fin p)).filter fun i ↦ y i = v) : ℝ) ≤ (p : ℝ) / (ℓ : ℝ) := by
    intro v
    have hv := hymult v
    rwa [one_div_mul_eq_div] at hv
  obtain ⟨P, hP_disj, hP_union, hP_card, hP_last, hP_inj⟩ :=
    lem_rainbow_sets hℓ hℓp.le (S := (Finset.univ : Finset (Fin p)))
      (by simp) y hcol
  let t : ℕ := p / ℓ
  let R : Finset (Fin n → ZMod p) := (P (Fin.last t)).image y
  have hRA : R ⊆ A := Finset.image_subset_iff.mpr fun i _ ↦ hA'A (hyA' i)
  have hR_card : #R = p - t * ℓ := by
    rw [Finset.card_image_of_injOn (hP_inj (Fin.last t))]
    exact hP_last
  have hR_sum : ∑ v ∈ R, v = ∑ i ∈ P (Fin.last t), y i :=
    Finset.sum_image (hP_inj (Fin.last t))
  let w : Fin t → (Fin n → ZMod p) := fun j ↦ ∑ i ∈ P j.castSucc, y i
  have hnot_cover : ∀ j : Fin t, ¬ HasSetCoverLe A (zeroSumTargetSubsets A ℓ (w j)) p := by
    intro j
    let B : Finset (Fin n → ZMod p) := (P j.castSucc).image y
    have hBA' : B ⊆ A' := Finset.image_subset_iff.mpr fun i _ ↦ hyA' i
    have hB_card : #B = ℓ := by
      rw [Finset.card_image_of_injOn (hP_inj j.castSucc)]
      exact hP_card j
    have hB_mem' : B ∈ A'.powersetCard ℓ := Finset.mem_powersetCard.mpr ⟨hBA', hB_card⟩
    have hB_mem : B ∈ A.powersetCard ℓ := Finset.powersetCard_mono hA'A hB_mem'
    have hB_sum : ∑ v ∈ B, v = w j := Finset.sum_image (hP_inj j.castSucc)
    have hnot_bad : ¬ IsBadSubset A ℓ p B := hgood B hB_mem'
    rw [isBadSubset_iff_hasSetCoverLe_of_mem_powersetCard hB_mem, hB_sum] at hnot_bad
    exact hnot_bad
  have hgreedy : ∀ m : ℕ, ∀ hm : m ≤ t,
      ∃ Q : Fin m → Finset (Fin n → ZMod p),
        (∀ j : Fin m, Q j ⊆ A ∧ #(Q j) = ℓ ∧ ∑ v ∈ Q j, v = w (Fin.castLE hm j)) ∧
        (∀ j : Fin m, Disjoint (Q j) R) ∧
        (Set.univ : Set (Fin m)).PairwiseDisjoint Q := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j _ ↦ j.elim0⟩
    | succ m ih =>
      intro hm1
      have hm : m ≤ t := Nat.le_of_succ_le hm1
      obtain ⟨Q, hQ_prop, hQ_disjR, hQ_disj⟩ := ih hm
      let U : Finset (Fin n → ZMod p) := R ∪ Finset.univ.biUnion Q
      have hUA : U ⊆ A :=
        Finset.union_subset hRA (Finset.biUnion_subset.mpr fun j _ ↦ (hQ_prop j).1)
      have hU_card : #U ≤ p := by
        have hbi_le : #(Finset.univ.biUnion Q) ≤ m * ℓ := by
          calc #(Finset.univ.biUnion Q)
            _ ≤ ∑ j : Fin m, #(Q j) := Finset.card_biUnion_le
            _ = ∑ _j : Fin m, ℓ := Finset.sum_congr rfl fun j _ ↦ (hQ_prop j).2.1
            _ = m * ℓ := by simp
        have hunion_le : #U ≤ #R + #(Finset.univ.biUnion Q) := Finset.card_union_le _ _
        have htl_le : t * ℓ ≤ p := Nat.div_mul_le_self p ℓ
        have hm1_le : (m + 1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ hm1
        have hm1_expand : (m + 1) * ℓ = m * ℓ + ℓ := Nat.succ_mul m ℓ
        omega
      let jm : Fin t := ⟨m, hm1⟩
      obtain ⟨X, hX_mem, hX_disjU⟩ :=
        (not_hasSetCoverLe_iff.mp (hnot_cover jm)) U hUA hU_card
      obtain ⟨hX_pow, hX_sum⟩ := mem_zeroSumTargetSubsets_iff.mp hX_mem
      obtain ⟨hXA, hX_card⟩ := Finset.mem_powersetCard.mp hX_pow
      have hX_disjR : Disjoint X R :=
        Finset.disjoint_of_subset_right Finset.subset_union_left hX_disjU
      have hX_disjQ : ∀ j : Fin m, Disjoint X (Q j) := fun j ↦
        Finset.disjoint_of_subset_right
          ((Finset.subset_biUnion_of_mem Q (Finset.mem_univ j)).trans Finset.subset_union_right)
          hX_disjU
      let Q' : Fin (m + 1) → Finset (Fin n → ZMod p) := Fin.lastCases X Q
      refine ⟨Q', ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · simp only [Q', Fin.lastCases_last]
          have hj_eq : Fin.castLE hm1 (Fin.last m) = jm := Fin.ext rfl
          rw [hj_eq]
          exact ⟨hXA, hX_card, hX_sum⟩
        · simp only [Q', Fin.lastCases_castSucc]
          have hj_eq : Fin.castLE hm1 j₀.castSucc = Fin.castLE hm j₀ := Fin.ext rfl
          rw [hj_eq]
          exact hQ_prop j₀
      · intro j
        refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · simpa [Q'] using hX_disjR
        · simpa [Q'] using hQ_disjR j₀
      · intro a _ b _ hab
        change Disjoint (Q' a) (Q' b)
        revert hab
        refine Fin.lastCases ?_ (fun ja ↦ ?_) a
        · refine Fin.lastCases (fun hab ↦ False.elim (hab rfl)) (fun jb _ ↦ ?_) b
          simpa [Q'] using hX_disjQ jb
        · refine Fin.lastCases (fun _ ↦ ?_) (fun jb hab ↦ ?_) b
          · simpa [Q'] using (hX_disjQ ja).symm
          · simp only [Q', Fin.lastCases_castSucc]
            exact hQ_disj (Set.mem_univ ja) (Set.mem_univ jb) fun h ↦ hab (congrArg Fin.castSucc h)
  obtain ⟨Q, hQ_prop, hQ_disjR, hQ_disj⟩ := hgreedy t le_rfl
  let B : Finset (Fin n → ZMod p) := R ∪ Finset.univ.biUnion Q
  have hBA : B ⊆ A :=
    Finset.union_subset hRA (Finset.biUnion_subset.mpr fun j _ ↦ (hQ_prop j).1)
  have hR_disj_bi : Disjoint R (Finset.univ.biUnion Q) := by
    refine Finset.disjoint_left.mpr fun v hvR hvQ ↦ ?_
    obtain ⟨j, _, hvQj⟩ := Finset.mem_biUnion.mp hvQ
    exact Finset.disjoint_left.mp (hQ_disjR j).symm hvR hvQj
  have hQ_disj' : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint Q := by
    simpa using hQ_disj
  have hB_card : #B = p := by
    rw [Finset.card_union_of_disjoint hR_disj_bi, hR_card, Finset.card_biUnion hQ_disj']
    have hsum_card : ∑ j : Fin t, #(Q j) = t * ℓ := by
      calc ∑ j : Fin t, #(Q j)
        _ = ∑ _j : Fin t, ℓ := Finset.sum_congr rfl fun j _ ↦ (hQ_prop j).2.1
        _ = t * ℓ := by simp
    rw [hsum_card]
    have htl_le : t * ℓ ≤ p := Nat.div_mul_le_self p ℓ
    omega
  have hB_sum : ∑ v ∈ B, v = 0 := by
    rw [Finset.sum_union hR_disj_bi, hR_sum, Finset.sum_biUnion hQ_disj']
    have hQ_sums : ∑ j : Fin t, ∑ v ∈ Q j, v = ∑ j : Fin t, ∑ i ∈ P j.castSucc, y i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := (hQ_prop j).2.2
      rwa [Fin.castLE_rfl] at hj
    rw [hQ_sums, add_comm, ← Fin.sum_univ_castSucc (f := fun idx : Fin (t + 1) ↦ ∑ i ∈ P idx, y i)]
    have hP_disj' :
        ((Finset.univ : Finset (Fin (t + 1))) : Set (Fin (t + 1))).PairwiseDisjoint P := by
      simpa using hP_disj
    rw [← Finset.sum_biUnion hP_disj', hP_union, hysum]
  exact containsZeroSumSubset_iff_exists_finset.mpr ⟨B, hBA, hB_card, hB_sum⟩

/-! ### 2. Deterministic Caro–Wei Bound and Base Case `c = 3 / 2` -/

private def graphDeg {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (v : α) : ℕ :=
  #(E.filter (v ∈ ·))

private lemma sum_graphDeg_eq_two_mul_card {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard 2) :
    ∑ v ∈ V, graphDeg E v = 2 * #E := by
  simp only [graphDeg, Finset.card_filter]
  rw [Finset.sum_comm]
  have h_each : ∀ e ∈ E, (∑ v ∈ V, if v ∈ e then 1 else 0) = 2 := by
    intro e he
    obtain ⟨heV, he_card⟩ := Finset.mem_powersetCard.mp (hE he)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr heV, he_card]
  rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

private lemma exists_indepSet_caro_wei_aux {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ (V : Finset α) (E : Finset (Finset α)),
      #V = n → E ⊆ V.powersetCard 2 →
      ∃ I ⊆ V, (∀ e ∈ E, ¬ e ⊆ I) ∧
        ∑ v ∈ V, (1 : ℝ) / ((graphDeg E v : ℝ) + 1) ≤ (#I : ℝ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V E hVn hE
    by_cases hV_ne : V.Nonempty
    · obtain ⟨u, huV, hu_min⟩ := Finset.exists_min_image V (graphDeg E) hV_ne
      let E_u : Finset (Finset α) := E.filter (u ∈ ·)
      let N : Finset α := insert u (E_u.biUnion fun e ↦ e.erase u)
      have hNV : N ⊆ V := by
        refine Finset.insert_subset_iff.mpr ⟨huV, Finset.biUnion_subset.mpr fun e he ↦ ?_⟩
        have heV := (Finset.mem_powersetCard.mp (hE (Finset.mem_filter.mp he).1)).1
        exact (Finset.erase_subset u e).trans heV
      have hN_card : #N ≤ graphDeg E u + 1 := by
        have hbi : #(E_u.biUnion fun e ↦ e.erase u) ≤ graphDeg E u := by
          calc #(E_u.biUnion fun e ↦ e.erase u)
            _ ≤ ∑ e ∈ E_u, #(e.erase u) := Finset.card_biUnion_le
            _ = ∑ _e ∈ E_u, 1 := by
                refine Finset.sum_congr rfl fun e he ↦ ?_
                obtain ⟨heE, hue⟩ := Finset.mem_filter.mp he
                have he2 := (Finset.mem_powersetCard.mp (hE heE)).2
                rw [Finset.card_erase_of_mem hue, he2]
            _ = graphDeg E u := by simp [E_u, graphDeg]
        exact (Finset.card_insert_le u _).trans (by omega)
      let V' : Finset α := V \ N
      let E' : Finset (Finset α) := E.filter (· ⊆ V')
      have hV'_lt : #V' < n := by
        rw [← hVn]
        refine Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦ ?_⟩
        exact (Finset.mem_sdiff.mp (hsub huV)).2 (Finset.mem_insert_self u _)
      have hE' : E' ⊆ V'.powersetCard 2 := by
        intro e he
        obtain ⟨heE, heV'⟩ := Finset.mem_filter.mp he
        exact Finset.mem_powersetCard.mpr ⟨heV', (Finset.mem_powersetCard.mp (hE heE)).2⟩
      obtain ⟨I', hI'V', hI'_indep, hI'_wt⟩ := ih #V' hV'_lt V' E' rfl hE'
      let I : Finset α := insert u I'
      have hu_notMem_I' : u ∉ I' := fun huI' ↦
        (Finset.mem_sdiff.mp (hI'V' huI')).2 (Finset.mem_insert_self u _)
      refine ⟨I, Finset.insert_subset_iff.mpr ⟨huV, hI'V'.trans Finset.sdiff_subset⟩, ?_, ?_⟩
      · intro e he heI
        by_cases hue : u ∈ e
        · have he2 := (Finset.mem_powersetCard.mp (hE he)).2
          have herase_pos : 0 < #(e.erase u) := by
            rw [Finset.card_erase_of_mem hue, he2]
            omega
          obtain ⟨w, hw_erase⟩ := Finset.card_pos.mp herase_pos
          obtain ⟨hw_ne, hwe⟩ := Finset.mem_erase.mp hw_erase
          have hwI' : w ∈ I' := by
            rcases Finset.mem_insert.mp (heI hwe) with rfl | hwI'
            · exact False.elim (hw_ne rfl)
            · exact hwI'
          have hwN : w ∈ N := Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hue⟩, hw_erase⟩)
          exact (Finset.mem_sdiff.mp (hI'V' hwI')).2 hwN
        · have heI' : e ⊆ I' := fun x hxe ↦ by
            rcases Finset.mem_insert.mp (heI hxe) with rfl | hxI'
            · exact False.elim (hue hxe)
            · exact hxI'
          exact hI'_indep e (Finset.mem_filter.mpr ⟨he, heI'.trans hI'V'⟩) heI'
      · have hsplit := (Finset.sum_sdiff hNV (f := fun v ↦ (1 : ℝ) / ((graphDeg E v : ℝ) + 1))).symm
        change (∑ v ∈ V, (1 : ℝ) / ((graphDeg E v : ℝ) + 1)) =
          (∑ v ∈ V', (1 : ℝ) / ((graphDeg E v : ℝ) + 1)) +
          (∑ v ∈ N, (1 : ℝ) / ((graphDeg E v : ℝ) + 1)) at hsplit
        have hV'_sum : ∑ v ∈ V', (1 : ℝ) / ((graphDeg E v : ℝ) + 1) ≤
            ∑ v ∈ V', (1 : ℝ) / ((graphDeg E' v : ℝ) + 1) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hdeg_le : graphDeg E' v ≤ graphDeg E v := by
            refine Finset.card_le_card fun e he ↦ ?_
            obtain ⟨heE', hve⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heE').1, hve⟩
          have hpos : (0 : ℝ) < (graphDeg E' v : ℝ) + 1 := by positivity
          exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hdeg_le 1)
        have hN_sum : ∑ v ∈ N, (1 : ℝ) / ((graphDeg E v : ℝ) + 1) ≤ 1 := by
          have hu_pos : (0 : ℝ) < (graphDeg E u : ℝ) + 1 := by positivity
          calc ∑ v ∈ N, (1 : ℝ) / ((graphDeg E v : ℝ) + 1)
            _ ≤ ∑ _v ∈ N, (1 : ℝ) / ((graphDeg E u : ℝ) + 1) := by
                refine Finset.sum_le_sum fun v hvN ↦ ?_
                have hmin := hu_min v (hNV hvN)
                exact one_div_le_one_div_of_le hu_pos
                  (by exact_mod_cast Nat.add_le_add_right hmin 1)
            _ = (#N : ℝ) / ((graphDeg E u : ℝ) + 1) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            _ ≤ ((graphDeg E u : ℝ) + 1) / ((graphDeg E u : ℝ) + 1) := by
                refine div_le_div_of_nonneg_right ?_ hu_pos.le
                exact_mod_cast hN_card
            _ = 1 := div_self hu_pos.ne'
        have hI_card : (#I : ℝ) = (#I' : ℝ) + 1 := by
          rw [Finset.card_insert_of_notMem hu_notMem_I']
          push_cast
          ring
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hV_ne
      subst hV_ne
      refine ⟨∅, Finset.Subset.rfl, fun e he _ ↦ ?_, by simp⟩
      obtain ⟨he0, hc2⟩ := Finset.mem_powersetCard.mp (hE he)
      rw [Finset.subset_empty.mp he0] at hc2
      simp at hc2

private lemma exists_indepSet_turan_bound {α : Type*}
    (V : Finset α) {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard 2) :
    ∃ I ⊆ V, (∀ e ∈ E, ¬ e ⊆ I) ∧ (#V : ℝ) ^ 2 ≤ (#I : ℝ) * (2 * (#E : ℝ) + (#V : ℝ)) := by
  classical
  obtain ⟨I, hIV, hI_indep, hI_cw⟩ := exists_indepSet_caro_wei_aux #V V E rfl hE
  refine ⟨I, hIV, hI_indep, ?_⟩
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul V
    (r := fun _ ↦ (1 : ℝ)) (f := fun v ↦ (1 : ℝ) / ((graphDeg E v : ℝ) + 1))
    (g := fun v ↦ (graphDeg E v : ℝ) + 1) (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (fun v _ ↦ by
      have hpos : (0 : ℝ) < (graphDeg E v : ℝ) + 1 := by positivity
      rw [one_pow, one_div_mul_cancel hpos.ne'])
  have hsum_deg : ∑ v ∈ V, ((graphDeg E v : ℝ) + 1) = 2 * (#E : ℝ) + (#V : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hhs : (∑ v ∈ V, (graphDeg E v : ℝ)) = 2 * (#E : ℝ) := by
      exact_mod_cast sum_graphDeg_eq_two_mul_card hE
    linarith
  rw [show ∑ _v ∈ V, (1 : ℝ) = (#V : ℝ) by simp, hsum_deg] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hI_cw (by positivity))

private lemma disjoint_of_mem_zeroSumTargetSubsets_two {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B₁ B₂ : Finset G} {w : G}
    (hB₁ : B₁ ∈ zeroSumTargetSubsets A 2 w) (hB₂ : B₂ ∈ zeroSumTargetSubsets A 2 w)
    (hne : B₁ ≠ B₂) : Disjoint B₁ B₂ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  obtain ⟨hpow₁, hsum₁⟩ := mem_zeroSumTargetSubsets_iff.mp hB₁
  obtain ⟨hpow₂, hsum₂⟩ := mem_zeroSumTargetSubsets_iff.mp hB₂
  obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem hx₁, (Finset.mem_powersetCard.mp hpow₁).2] : #(B₁.erase x) = 1)
  obtain ⟨y₂, hy₂⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem hx₂, (Finset.mem_powersetCard.mp hpow₂).2] : #(B₂.erase x) = 1)
  have hB₁_eq : B₁ = insert x {y₁} := by rw [← hy₁, Finset.insert_erase hx₁]
  have hB₂_eq : B₂ = insert x {y₂} := by rw [← hy₂, Finset.insert_erase hx₂]
  have hx_ny₁ : x ∉ ({y₁} : Finset G) := hy₁ ▸ Finset.notMem_erase x B₁
  have hx_ny₂ : x ∉ ({y₂} : Finset G) := hy₂ ▸ Finset.notMem_erase x B₂
  rw [hB₁_eq, Finset.sum_insert hx_ny₁, Finset.sum_singleton] at hsum₁
  rw [hB₂_eq, Finset.sum_insert hx_ny₂, Finset.sum_singleton] at hsum₂
  rw [hB₁_eq, hB₂_eq, add_left_cancel (hsum₁.trans hsum₂.symm)]

private lemma card_zeroSumTargetSubsets_two_le_of_hasSetCoverLe {G : Type*} [AddCommGroup G]
    [DecidableEq G] {A : Finset G} {p : ℕ} {w : G}
    (hcov : HasSetCoverLe A (zeroSumTargetSubsets A 2 w) p) :
    #(zeroSumTargetSubsets A 2 w) ≤ p := by
  classical
  obtain ⟨Z, _, hZ_card, hhit⟩ := (hasSetCoverLe_def A _ p).mp hcov
  let F := zeroSumTargetSubsets A 2 w
  let g : Finset G → G := fun B ↦ if hB : B ∈ F then (hhit B hB).choose else 0
  have hmem_g : ∀ {B : Finset G} (hB : B ∈ F), g B ∈ B ∩ Z := fun {B} hB ↦ by
    simp only [g, hB, ↓reduceDIte]; exact (hhit B hB).choose_spec
  have hmaps : Set.MapsTo g (F : Set (Finset G)) (Z : Set G) := fun B hB ↦
    Finset.mem_coe.mpr (Finset.mem_of_mem_inter_right (hmem_g (Finset.mem_coe.mp hB)))
  have hinj : Set.InjOn g (F : Set (Finset G)) := fun B₁ hB₁ B₂ hB₂ heq ↦ by
    by_contra hne
    have hdisj := disjoint_of_mem_zeroSumTargetSubsets_two
      (Finset.mem_coe.mp hB₁) (Finset.mem_coe.mp hB₂) hne
    have hm₁ := Finset.mem_of_mem_inter_left (hmem_g (Finset.mem_coe.mp hB₁))
    have hm₂ := heq ▸ Finset.mem_of_mem_inter_left (hmem_g (Finset.mem_coe.mp hB₂))
    exact Finset.disjoint_left.mp hdisj hm₁ hm₂
  exact (Finset.card_le_card_of_injOn g hmaps hinj).trans hZ_card

private lemma card_badSubsets_two_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (p : ℕ) [DecidablePred (IsBadSubset A 2 p)] :
    #((A.powersetCard 2).filter (IsBadSubset A 2 p)) ≤ p * #(A + A) := by
  let E_bad := (A.powersetCard 2).filter (IsBadSubset A 2 p)
  let fam : G → Finset (Finset G) := fun w ↦
    if #(zeroSumTargetSubsets A 2 w) ≤ p then zeroSumTargetSubsets A 2 w else ∅
  have hsub : E_bad ⊆ (A + A).biUnion fam := by
    intro B hB
    obtain ⟨hB_pow, hB_bad⟩ := Finset.mem_filter.mp hB
    obtain ⟨_, hw_mem, hw_cov⟩ := (isBadSubset_iff.mp hB_bad).imp_right isBadSum_iff.mp
    rw [two_nsmul] at hw_mem
    have hw_le := card_zeroSumTargetSubsets_two_le_of_hasSetCoverLe hw_cov
    refine Finset.mem_biUnion.mpr ⟨∑ v ∈ B, v, hw_mem, ?_⟩
    simp only [fam, hw_le, ↓reduceIte]
    exact mem_zeroSumTargetSubsets_iff.mpr ⟨hB_pow, rfl⟩
  calc #E_bad
    _ ≤ #((A + A).biUnion fam) := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ A + A, #(fam w) := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ A + A, p := Finset.sum_le_sum fun w _ ↦ by
        dsimp only [fam]; split_ifs with h; exacts [h, by simp]
    _ = p * #(A + A) := by simp [Nat.mul_comm]

/-- Base case `c = 3 / 2` (`ℓ = 2`): for every prime `p ≥ 3` and `n ≥ 1`, any subset
`A ⊆ Fin n → ZMod p` satisfying `9 * p ^ 6 * (multicolorRepetitionConst (1 / 2)) ^ (2 * n) ≤ #A`
and `#(A + A) ≤ (#A) ^ (3 / 2)` contains `p` distinct elements summing to `0`. -/
theorem lem_technical_three_halves {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod p)}
    (hA : 9 * (p : ℝ) ^ 6 * (multicolorRepetitionConst (1 / 2)) ^ (2 * n) ≤ (#A : ℝ))
    (hsum : (#(A + A) : ℝ) ≤ (#A : ℝ) ^ ((3 : ℝ) / 2)) :
    ContainsZeroSumSubset A p := by
  classical
  let C' : ℝ := multicolorRepetitionConst (1 / 2)
  have hC'4 : 4 ≤ C' := four_le_multicolorRepetitionConst (by norm_num) (by norm_num)
  have hC'1 : 1 ≤ C' := by linarith
  have hp3_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hC'_pow1 : 1 ≤ C' ^ (2 * n) := one_le_pow₀ hC'1
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by
    have hp6 : (1 : ℝ) ≤ (p : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by linarith
  let E_bad := (A.powersetCard 2).filter (IsBadSubset A 2 p)
  obtain ⟨A', hA'A, hA'_indep, hA'_turan⟩ :=
    exists_indepSet_turan_bound A (E := E_bad) (Finset.filter_subset _ _)
  have hE_le : (#E_bad : ℝ) ≤ (p : ℝ) * (#A : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (#E_bad : ℝ) ≤ (p : ℝ) * (#(A + A) : ℝ) := by
      exact_mod_cast card_badSubsets_two_le A p
    exact h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hA_le_rpow : (#A : ℝ) ≤ (#A : ℝ) ^ ((3 : ℝ) / 2) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hrpow_pos : 0 < (#A : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hA_pos _
  have hden_lt : 2 * (#E_bad : ℝ) + (#A : ℝ) < 3 * (p : ℝ) * (#A : ℝ) ^ ((3 : ℝ) / 2) := by
    have hlt_p : (#A : ℝ) ^ ((3 : ℝ) / 2) < (p : ℝ) * (#A : ℝ) ^ ((3 : ℝ) / 2) := by
      nlinarith
    linarith
  have hA'_pos : (0 : ℝ) < (#A' : ℝ) := by
    by_contra hle
    have hA'0 : (#A' : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [hA'0, zero_mul] at hA'_turan
    nlinarith
  have hsq_lt : (#A : ℝ) ^ 2 < 3 * (p : ℝ) * (#A' : ℝ) * (#A : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (#A : ℝ) ^ 2
      _ ≤ (#A' : ℝ) * (2 * (#E_bad : ℝ) + (#A : ℝ)) := hA'_turan
      _ < (#A' : ℝ) * (3 * (p : ℝ) * (#A : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_lt_mul_of_pos_left hden_lt hA'_pos
      _ = 3 * (p : ℝ) * (#A' : ℝ) * (#A : ℝ) ^ ((3 : ℝ) / 2) := by ring
  have hfour_lt : (#A : ℝ) ^ 4 < 9 * (p : ℝ) ^ 2 * (#A' : ℝ) ^ 2 * (#A : ℝ) ^ 3 := by
    have hpow2 : ((#A : ℝ) ^ 2) ^ 2 <
        (3 * (p : ℝ) * (#A' : ℝ) * (#A : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 :=
      pow_lt_pow_left₀ hsq_lt (by positivity) (by omega)
    have hrpow_sq : ((#A : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (#A : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((#A : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hA_pos.le]
      norm_num
    calc (#A : ℝ) ^ 4
      _ = ((#A : ℝ) ^ 2) ^ 2 := by ring
      _ < (3 * (p : ℝ) * (#A' : ℝ)) ^ 2 * ((#A : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
          linarith [show (3 * (p : ℝ) * (#A' : ℝ) * (#A : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 =
            (3 * (p : ℝ) * (#A' : ℝ)) ^ 2 * ((#A : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 by ring]
      _ = 9 * (p : ℝ) ^ 2 * (#A' : ℝ) ^ 2 * (#A : ℝ) ^ 3 := by
          rw [hrpow_sq]
          ring
  have hA_lt_sq : (#A : ℝ) < 9 * (p : ℝ) ^ 2 * (#A' : ℝ) ^ 2 := by
    have hA3_pos : 0 < (#A : ℝ) ^ 3 := by positivity
    nlinarith [show (#A : ℝ) ^ 4 = (#A : ℝ) * (#A : ℝ) ^ 3 by ring]
  have htarget_sq : ((p : ℝ) ^ 2 * C' ^ n) ^ 2 < (#A' : ℝ) ^ 2 := by
    have hp2_pos : 0 < 9 * (p : ℝ) ^ 2 := by positivity
    have h1 : 9 * (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * C' ^ n) ^ 2 =
        9 * (p : ℝ) ^ 6 * C' ^ (2 * n) := by
      have hc_pow : (C' ^ n) ^ 2 = C' ^ (2 * n) := by rw [← pow_mul, Nat.mul_comm]
      calc 9 * (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * C' ^ n) ^ 2
        _ = 9 * (p : ℝ) ^ 6 * (C' ^ n) ^ 2 := by ring
        _ = 9 * (p : ℝ) ^ 6 * C' ^ (2 * n) := by rw [hc_pow]
    nlinarith
  have hA'_card :
      (p : ℝ) ^ 2 * (multicolorRepetitionConst (1 / ((2 : ℕ) : ℝ))) ^ n < (#A' : ℝ) := by
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) htarget_sq
    simpa [C'] using hlt
  have hgood : ∀ B ∈ A'.powersetCard 2, ¬ IsBadSubset A 2 p B := by
    intro B hB hbad
    have hBA' : B ⊆ A' := (Finset.mem_powersetCard.mp hB).1
    have hB_mem : B ∈ E_bad :=
      Finset.mem_filter.mpr ⟨Finset.powersetCard_mono hA'A hB, hbad⟩
    exact hA'_indep B hB_mem hBA'
  exact containsZeroSumSubset_of_good_subset (ℓ := 2) hp hn (by omega) (by omega) hA'A hA'_card
    hgood

/-! ### 3. Higher-Uniformity Balog–Szemerédi–Gowers Theorem -/

/-- Higher-uniformity Balog–Szemerédi–Gowers theorem of Borenstein and Croot: for every
`0 < ε < 1 / 2` and `1 < c`, there exist `δ > 0` and `k₀ ≥ 1` such that for every `k ≥ k₀`, there
exists `N₀ ≥ 1` such that for any finite subset `A` of an abelian group with `#A ≥ N₀` and any
`S ⊆ A ^ k` with `(#A) ^ (k - δ) ≤ #S` and `#(Finset.tupleAddSumset S) ≤ (#A) ^ c`, some subset
`A' ⊆ A` satisfies `(#A) ^ (1 - ε) ≤ #A'` and `#(ℓ' • A') ≤ (#A') ^ (c * (1 + ε * ℓ'))` for all
`ℓ' ≥ 1`. -/
theorem thm_borenstein_croot {ε c : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hc : 1 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
          (A : Finset G) (S : Finset (Fin k → G)),
          N₀ ≤ #A →
          (∀ y ∈ S, ∀ i : Fin k, y i ∈ A) →
          (#A : ℝ) ^ ((k : ℝ) - δ) ≤ (#S : ℝ) →
          (#(Finset.tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ c →
          ∃ A' ⊆ A,
            (#A : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
            ∀ ℓ' : ℕ, 1 ≤ ℓ' →
              (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  exact Finset.borenstein_croot_higher_bsg hε₀ hε₁ hc

/-! ### 4. Finite Bernoulli Subset Alteration and Half-Integer Induction -/

private def bernWeight {α : Type*} [DecidableEq α] (A : Finset α) (q : ℝ) (S : Finset α) : ℝ :=
  q ^ #S * (1 - q) ^ #(A \ S)

private lemma sum_powerset_bernWeight_filter_subset {α : Type*} [DecidableEq α]
    (A : Finset α) (q : ℝ) :
    ∀ {B : Finset α}, B ⊆ A →
      ∑ S ∈ A.powerset, (if B ⊆ S then bernWeight A q S else 0) = q ^ #B := by
  induction A using Finset.induction_on with
  | empty =>
    intro B hB
    rw [Finset.subset_empty.mp hB]
    simp [bernWeight]
  | insert a A₀ ha ih =>
    intro B hB
    rw [Finset.powerset_insert]
    have hdisj : Disjoint A₀.powerset (A₀.powerset.image (insert a)) := by
      refine Finset.disjoint_left.mpr fun S hS₀ hS₁ ↦ ?_
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₁
      exact ha (Finset.mem_powerset.mp hS₀ (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (A₀.powerset : Set (Finset α)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have ha₁ : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
      have herase := congrArg (fun U : Finset α ↦ U.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using herase
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsdiff₀ : ∀ S ∈ A₀.powerset, bernWeight (insert a A₀) q S =
        (1 - q) * bernWeight A₀ q S := by
      intro S hS
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      have hsdiff_eq : insert a A₀ \ S = insert a (A₀ \ S) := by
        ext x
        by_cases hxa : x = a <;> simp [hxa, haS]
      have ha_not : a ∉ A₀ \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      rw [bernWeight, hsdiff_eq, Finset.card_insert_of_notMem ha_not, pow_succ', bernWeight]
      ring
    have hsdiff₁ : ∀ S ∈ A₀.powerset, bernWeight (insert a A₀) q (insert a S) =
        q * bernWeight A₀ q S := by
      intro S hS
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      have hsdiff_eq : insert a A₀ \ insert a S = A₀ \ S := by
        ext x
        by_cases hxa : x = a <;> simp [hxa, ha]
      rw [bernWeight, Finset.card_insert_of_notMem haS, hsdiff_eq, pow_succ', bernWeight]
      ring
    by_cases haB : a ∈ B
    · have hsum₀ : ∑ S ∈ A₀.powerset,
          (if B ⊆ S then bernWeight (insert a A₀) q S else 0) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hnBS : ¬ B ⊆ S := fun hBS ↦ ha (Finset.mem_powerset.mp hS (hBS haB))
        simp [hnBS]
      let B₀ : Finset α := B.erase a
      have hB₀A₀ : B₀ ⊆ A₀ := fun x hx ↦ by
        obtain ⟨hx_ne, hxB⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (hB hxB) with rfl | hxA₀
        · exact False.elim (hx_ne rfl)
        · exact hxA₀
      have hsum₁ : ∑ S ∈ A₀.powerset,
          (if B ⊆ insert a S then bernWeight (insert a A₀) q (insert a S) else 0) =
          q * ∑ S ∈ A₀.powerset, (if B₀ ⊆ S then bernWeight A₀ q S else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hiff : B ⊆ insert a S ↔ B₀ ⊆ S := by
          constructor
          · intro hBS x hx
            obtain ⟨hx_ne, hxB⟩ := Finset.mem_erase.mp hx
            rcases Finset.mem_insert.mp (hBS hxB) with rfl | hxS
            · exact False.elim (hx_ne rfl)
            · exact hxS
          · intro hB₀S
            rw [← Finset.insert_erase haB]
            exact Finset.insert_subset_insert a hB₀S
        simp only [hiff, hsdiff₁ S hS]
        split_ifs <;> ring
      have hcardB : #B = #B₀ + 1 := (Finset.card_erase_add_one haB).symm
      rw [hsum₀, zero_add, hsum₁, ih hB₀A₀, hcardB, pow_succ']
    · have hBA₀ : B ⊆ A₀ := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hB hx) with rfl | hxA₀
        · exact False.elim (haB hx)
        · exact hxA₀
      have hsum₀ : ∑ S ∈ A₀.powerset,
          (if B ⊆ S then bernWeight (insert a A₀) q S else 0) =
          (1 - q) * ∑ S ∈ A₀.powerset, (if B ⊆ S then bernWeight A₀ q S else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [hsdiff₀ S hS]
        split_ifs <;> ring
      have hsum₁ : ∑ S ∈ A₀.powerset,
          (if B ⊆ insert a S then bernWeight (insert a A₀) q (insert a S) else 0) =
          q * ∑ S ∈ A₀.powerset, (if B ⊆ S then bernWeight A₀ q S else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hiff : B ⊆ insert a S ↔ B ⊆ S := by
          refine ⟨fun hBS x hx ↦ ?_, fun hBS ↦ hBS.trans (Finset.subset_insert a S)⟩
          rcases Finset.mem_insert.mp (hBS hx) with rfl | hxS
          · exact False.elim (haB hx)
          · exact hxS
        simp only [hiff, hsdiff₁ S hS]
        split_ifs <;> ring
      rw [hsum₀, hsum₁, ih hBA₀]
      ring

private lemma exists_subset_erasing_nonempty_family {α : Type*}
    (S : Finset α) (G : Finset (Finset α)) (hne : ∀ B ∈ G, B.Nonempty) :
    ∃ A' ⊆ S, #S ≤ #A' + #G ∧ ∀ B ∈ G, ¬ B ⊆ A' := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨S, Finset.Subset.rfl, by simp, by simp⟩
  | insert B G₀ hBG₀ ih =>
    obtain ⟨A₀, hA₀S, hA₀_card, hA₀_hit⟩ :=
      ih fun B' hB' ↦ hne B' (Finset.mem_insert_of_mem hB')
    obtain ⟨x, hxB⟩ := hne B (Finset.mem_insert_self B G₀)
    let A' : Finset α := A₀.erase x
    have hA'A₀ : A' ⊆ A₀ := Finset.erase_subset x A₀
    have hcard_erase : #A₀ ≤ #A' + 1 := by
      by_cases hxA₀ : x ∈ A₀
      · exact (Finset.card_erase_add_one hxA₀).ge
      · simp [A', Finset.erase_eq_of_notMem hxA₀]
    refine ⟨A', hA'A₀.trans hA₀S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hBG₀]
      omega
    · intro B' hB' hsub
      rcases Finset.mem_insert.mp hB' with rfl | hB'G₀
      · exact Finset.notMem_erase x A₀ (hsub hxB)
      · exact hA₀_hit B' hB'G₀ (hsub.trans hA'A₀)

/-- Finite Bernoulli subset alteration lemma: for any finite ground set `A`, `1 ≤ ℓ`, `ℓ`-uniform
family `F ⊆ A.powersetCard ℓ`, and sampling parameter `0 ≤ q ≤ 1` with `(#F) * q ^ ℓ ≤ 1`, there
exists a subset `A' ⊆ A` with `q * (#A) - 1 ≤ #A'` containing no member of `F`. -/
theorem exists_good_subset_of_bad_card_bound {α : Type*}
    {A : Finset α} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {F : Finset (Finset α)}
    (hF : F ⊆ A.powersetCard ℓ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hbound : (#F : ℝ) * q ^ ℓ ≤ 1) :
    ∃ A' ⊆ A, q * (#A : ℝ) - 1 ≤ (#A' : ℝ) ∧ ∀ B ∈ F, ¬ B ⊆ A' := by
  classical
  have hw_nonneg : ∀ S ∈ A.powerset, 0 ≤ bernWeight A q S := by
    intro S _
    have h1q : 0 ≤ 1 - q := by linarith
    exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg h1q _)
  have hw_sum : ∑ S ∈ A.powerset, bernWeight A q S = 1 := by
    simpa using sum_powerset_bernWeight_filter_subset A q (Finset.empty_subset A)
  have hexp_card : ∑ S ∈ A.powerset, (#S : ℝ) * bernWeight A q S = q * (#A : ℝ) := by
    have h_each : ∀ S ∈ A.powerset,
        (#S : ℝ) * bernWeight A q S =
          ∑ x ∈ A, (if {x} ⊆ S then bernWeight A q S else 0) := by
      intro S hS
      have hSA : S ⊆ A := Finset.mem_powerset.mp hS
      have hfilter : A.filter (· ∈ S) = S := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSA]
      calc (#S : ℝ) * bernWeight A q S
        _ = (#(A.filter (· ∈ S)) : ℝ) * bernWeight A q S := by rw [hfilter]
        _ = (∑ x ∈ A, if x ∈ S then (1 : ℝ) else 0) * bernWeight A q S := by
            rw [Finset.card_filter, Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        _ = ∑ x ∈ A, (if {x} ⊆ S then bernWeight A q S else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [Finset.singleton_subset_iff]
            split_ifs <;> ring
    rw [Finset.sum_congr rfl h_each, Finset.sum_comm]
    have hx_sum : ∀ x ∈ A,
        ∑ S ∈ A.powerset, (if {x} ⊆ S then bernWeight A q S else 0) = q := by
      intro x hxA
      have h := sum_powerset_bernWeight_filter_subset A q (Finset.singleton_subset_iff.mpr hxA)
      simpa using h
    rw [Finset.sum_congr rfl hx_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hexp_bad : ∑ S ∈ A.powerset,
      (#(F.filter (· ⊆ S)) : ℝ) * bernWeight A q S = (#F : ℝ) * q ^ ℓ := by
    have h_each : ∀ S ∈ A.powerset,
        (#(F.filter (· ⊆ S)) : ℝ) * bernWeight A q S =
          ∑ B ∈ F, (if B ⊆ S then bernWeight A q S else 0) := by
      intro S _
      calc (#(F.filter (· ⊆ S)) : ℝ) * bernWeight A q S
        _ = (∑ B ∈ F, if B ⊆ S then (1 : ℝ) else 0) * bernWeight A q S := by
            rw [Finset.card_filter, Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        _ = ∑ B ∈ F, (if B ⊆ S then bernWeight A q S else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            split_ifs <;> ring
    rw [Finset.sum_congr rfl h_each, Finset.sum_comm]
    have hB_sum : ∀ B ∈ F,
        ∑ S ∈ A.powerset, (if B ⊆ S then bernWeight A q S else 0) = q ^ ℓ := by
      intro B hBF
      obtain ⟨hBA, hB_card⟩ := Finset.mem_powersetCard.mp (hF hBF)
      rw [sum_powerset_bernWeight_filter_subset A q hBA, hB_card]
    rw [Finset.sum_congr rfl hB_sum, Finset.sum_const, nsmul_eq_mul]
  let score : Finset α → ℝ := fun S ↦ (#S : ℝ) - (#(F.filter (· ⊆ S)) : ℝ)
  let μ : ℝ := q * (#A : ℝ) - (#F : ℝ) * q ^ ℓ
  have hexp_diff : ∑ S ∈ A.powerset, score S * bernWeight A q S = μ := by
    have hsub : ∀ S ∈ A.powerset, score S * bernWeight A q S =
        (#S : ℝ) * bernWeight A q S - (#(F.filter (· ⊆ S)) : ℝ) * bernWeight A q S :=
      fun _ _ ↦ sub_mul _ _ _
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, hexp_card, hexp_bad]
  have hex_S : ∃ S ∈ A.powerset, μ ≤ score S := by
    by_contra hlt_all
    push Not at hlt_all
    have hex_pos : ∃ S₀ ∈ A.powerset, 0 < bernWeight A q S₀ := by
      by_contra hall_le
      push Not at hall_le
      have hzero : ∑ S ∈ A.powerset, bernWeight A q S = 0 :=
        Finset.sum_eq_zero fun S hS ↦ le_antisymm (hall_le S hS) (hw_nonneg S hS)
      linarith
    obtain ⟨S₀, hS₀, hwS₀⟩ := hex_pos
    have hsum_lt : ∑ S ∈ A.powerset, score S * bernWeight A q S <
        ∑ S ∈ A.powerset, μ * bernWeight A q S :=
      Finset.sum_lt_sum
        (fun S hS ↦ mul_le_mul_of_nonneg_right (hlt_all S hS).le (hw_nonneg S hS))
        ⟨S₀, hS₀, mul_lt_mul_of_pos_right (hlt_all S₀ hS₀) hwS₀⟩
    rw [hexp_diff, ← Finset.mul_sum, hw_sum, mul_one] at hsum_lt
    exact lt_irrefl μ hsum_lt
  obtain ⟨S, hS_pow, hS_score⟩ := hex_S
  have hSA : S ⊆ A := Finset.mem_powerset.mp hS_pow
  have hne_F : ∀ B ∈ F.filter (· ⊆ S), B.Nonempty := by
    intro B hB
    have hB_card := (Finset.mem_powersetCard.mp (hF (Finset.mem_filter.mp hB).1)).2
    exact Finset.card_pos.mp (by omega)
  obtain ⟨A', hA'S, hA'_card, hA'_avoid⟩ :=
    exists_subset_erasing_nonempty_family S (F.filter (· ⊆ S)) hne_F
  refine ⟨A', hA'S.trans hSA, ?_, ?_⟩
  · have hcard_real : (#S : ℝ) ≤ (#A' : ℝ) + (#(F.filter (· ⊆ S)) : ℝ) := by
      exact_mod_cast hA'_card
    dsimp only [score, μ] at hS_score
    linarith
  · intro B hBF hBA'
    exact hA'_avoid B (Finset.mem_filter.mpr ⟨hBF, hBA'.trans hA'S⟩) hBA'

private lemma exists_badSubset_factorization {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (k p : ℕ) [DecidablePred (IsBadSubset A (k + 1) p)] :
    ∃ M : G → ℕ,
      (∀ y : G, M y ≤ #A) ∧
      ∑ y : G, M y ≤ p * #((k + 1) • A) ∧
      #((A.powersetCard (k + 1)).filter (IsBadSubset A (k + 1) p)) ≤
        ∑ y : G, M y *
          #((Fintype.piFinset fun _ : Fin k ↦ A).filter fun u ↦ ∑ i : Fin k, u i = y) := by
  classical
  let ℓ : ℕ := k + 1
  let badSums : Finset G :=
    (ℓ • A).filter fun w ↦ HasSetCoverLe A (zeroSumTargetSubsets A ℓ w) p
  let Z_cov : G → Finset G := fun w ↦
    if hw : HasSetCoverLe A (zeroSumTargetSubsets A ℓ w) p then
      ((hasSetCoverLe_def A _ p).mp hw).choose
    else ∅
  have hZ_card : ∀ w : G, #(Z_cov w) ≤ p := by
    intro w
    by_cases hw : HasSetCoverLe A (zeroSumTargetSubsets A ℓ w) p
    · simp only [Z_cov, hw, ↓reduceDIte]
      exact ((hasSetCoverLe_def A _ p).mp hw).choose_spec.2.1
    · simp only [Z_cov, hw, ↓reduceDIte, Finset.card_empty]
      exact Nat.zero_le p
  have hZ_hit : ∀ w ∈ badSums, ∀ B ∈ zeroSumTargetSubsets A ℓ w, (B ∩ Z_cov w).Nonempty := by
    intro w hw B hB
    have hcov : HasSetCoverLe A (zeroSumTargetSubsets A ℓ w) p := (Finset.mem_filter.mp hw).2
    simp only [Z_cov, hcov, ↓reduceDIte]
    exact ((hasSetCoverLe_def A _ p).mp hcov).choose_spec.2.2 B hB
  let tuplesOfSum : G → Finset (Fin k → G) := fun y ↦
    (Fintype.piFinset fun _ : Fin k ↦ A).filter fun u ↦ ∑ i : Fin k, u i = y
  let M_set : G → Finset G := fun y ↦
    A.filter fun z ↦ y + z ∈ badSums ∧ z ∈ Z_cov (y + z)
  let M : G → ℕ := fun y ↦ #(M_set y)
  refine ⟨M, fun _ ↦ Finset.card_filter_le _ _, ?_, ?_⟩
  · let P_pairs : Finset (G × G) :=
      ((Finset.univ : Finset G) ×ˢ A).filter fun yz ↦
        yz.1 + yz.2 ∈ badSums ∧ yz.2 ∈ Z_cov (yz.1 + yz.2)
    have hP_eq : ∑ y : G, M y = #P_pairs := by
      simp only [M, M_set, P_pairs, Finset.card_filter]
      exact (Finset.sum_product (Finset.univ : Finset G) A fun yz : G × G ↦
        if yz.1 + yz.2 ∈ badSums ∧ yz.2 ∈ Z_cov (yz.1 + yz.2) then (1 : ℕ) else 0).symm
    let Q_pairs : Finset (G × G) :=
      badSums.biUnion fun w ↦ (Z_cov w).image fun z ↦ (w - z, z)
    have hPQ : P_pairs ⊆ Q_pairs := fun ⟨y, z⟩ hyz ↦ by
      obtain ⟨_, hw_bad, hz_cov⟩ := Finset.mem_filter.mp hyz
      exact Finset.mem_biUnion.mpr ⟨y + z, hw_bad, Finset.mem_image.mpr ⟨z, hz_cov, by simp⟩⟩
    rw [hP_eq]
    calc #P_pairs
      _ ≤ #Q_pairs := Finset.card_le_card hPQ
      _ ≤ ∑ w ∈ badSums, #((Z_cov w).image fun z ↦ (w - z, z)) := Finset.card_biUnion_le
      _ ≤ ∑ w ∈ badSums, #(Z_cov w) := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _w ∈ badSums, p := Finset.sum_le_sum fun w _ ↦ hZ_card w
      _ = #badSums * p := by simp
      _ ≤ #(ℓ • A) * p := Nat.mul_le_mul_right p (Finset.card_filter_le _ _)
      _ = p * #(ℓ • A) := Nat.mul_comm _ _
  · let T_bad : Finset ((Fin k → G) × G) :=
      (Finset.univ : Finset G).biUnion fun y ↦ tuplesOfSum y ×ˢ M_set y
    have hF_sub : (A.powersetCard ℓ).filter (IsBadSubset A ℓ p) ⊆
        T_bad.image fun uz ↦ insert uz.2 (Finset.univ.image uz.1) := by
      intro B hB
      obtain ⟨hB_pow, hB_bad⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBA, hB_card⟩ := Finset.mem_powersetCard.mp hB_pow
      obtain ⟨_, hw_mem, hw_cov⟩ := (isBadSubset_iff.mp hB_bad).imp_right isBadSum_iff.mp
      let w : G := ∑ v ∈ B, v
      have hw_bad : w ∈ badSums := Finset.mem_filter.mpr ⟨hw_mem, hw_cov⟩
      obtain ⟨z, hz_inter⟩ :=
        hZ_hit w hw_bad B (mem_zeroSumTargetSubsets_iff.mpr ⟨hB_pow, rfl⟩)
      have hzB : z ∈ B := Finset.mem_of_mem_inter_left hz_inter
      have hzZ : z ∈ Z_cov w := Finset.mem_of_mem_inter_right hz_inter
      let B' : Finset G := B.erase z
      have hB'_card : #B' = k := by
        rw [Finset.card_erase_of_mem hzB, hB_card]
        rfl
      let e : Fin k ≃ B' := (B'.equivFin.trans (finCongr hB'_card)).symm
      let u : Fin k → G := fun i ↦ (e i : G)
      have hu_img : Finset.univ.image u = B' := by
        ext v
        simp only [u, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
      have hu_inj : Function.Injective u := Subtype.val_injective.comp e.injective
      let y : G := ∑ i : Fin k, u i
      have hy_eq : y = ∑ v ∈ B', v := by
        rw [← hu_img, Finset.sum_image fun _ _ _ _ h ↦ hu_inj h]
      have hyz : y + z = w := by
        rw [hy_eq]
        exact Finset.sum_erase_add B (fun v ↦ v) hzB
      have hu_tup : u ∈ tuplesOfSum y := Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ hBA (Finset.erase_subset z B (e i).2), rfl⟩
      have hz_M : z ∈ M_set y :=
        Finset.mem_filter.mpr ⟨hBA hzB, hyz.symm ▸ hw_bad, hyz.symm ▸ hzZ⟩
      refine Finset.mem_image.mpr ⟨(u, z), Finset.mem_biUnion.mpr
        ⟨y, Finset.mem_univ y, Finset.mem_product.mpr ⟨hu_tup, hz_M⟩⟩, ?_⟩
      rw [hu_img, Finset.insert_erase hzB]
    calc #((A.powersetCard (k + 1)).filter (IsBadSubset A (k + 1) p))
      _ ≤ #(T_bad.image fun uz ↦ insert uz.2 (Finset.univ.image uz.1)) :=
          Finset.card_le_card hF_sub
      _ ≤ #T_bad := Finset.card_image_le
      _ ≤ ∑ y : G, #(tuplesOfSum y ×ˢ M_set y) := Finset.card_biUnion_le
      _ = ∑ y : G, M y * #(tuplesOfSum y) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_product, Nat.mul_comm]

private lemma thm_technical_step {c : ℝ} (hc2 : 2 ≤ c)
    {ℓ' : ℕ} (hℓ'1 : 1 ≤ ℓ') {C' : ℝ} (hC'1 : 1 ≤ C') {p₀' : ℕ}
    (hIH_p : ∀ {p : ℕ}, p.Prime → p₀' ≤ p →
      ∃ D' : ℝ, 1 ≤ D' ∧ ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
        D' * C' ^ n ≤ (#A : ℝ) →
        (#(ℓ' • A) : ℝ) ≤ (#A : ℝ) ^ (c - 1 / 2) →
        ContainsZeroSumSubset A p) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ p₀ : ℕ,
      ∀ {p : ℕ}, p.Prime → p₀ ≤ p →
        ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
          D * C ^ n ≤ (#A : ℝ) →
          (#(ℓ • A) : ℝ) ≤ (#A : ℝ) ^ c →
          ContainsZeroSumSubset A p := by
  classical
  let c' : ℝ := c - 1 / 2
  let c'' : ℝ := c - 3 / 4
  have hc''1 : 1 < c'' := by dsimp only [c'']; linarith
  let ε : ℝ := min (1 / 4) (1 / (4 * c'' * (ℓ' : ℝ)))
  have hℓ'_pos : (0 : ℝ) < (ℓ' : ℝ) := by exact_mod_cast hℓ'1
  have hc''_pos : 0 < c'' := by linarith
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_half : ε < 1 / 2 := hε_quarter.trans_lt (by norm_num)
  have hε_exp : c'' * (1 + ε * (ℓ' : ℝ)) ≤ c' := by
    have hε_bound : ε ≤ 1 / (4 * c'' * (ℓ' : ℝ)) := min_le_right _ _
    have hprod_le : ε * (c'' * (ℓ' : ℝ)) ≤ 1 / 4 := by
      have hpos : 0 < c'' * (ℓ' : ℝ) := mul_pos hc''_pos hℓ'_pos
      calc ε * (c'' * (ℓ' : ℝ))
        _ ≤ (1 / (4 * c'' * (ℓ' : ℝ))) * (c'' * (ℓ' : ℝ)) :=
            mul_le_mul_of_nonneg_right hε_bound hpos.le
        _ = 1 / 4 := by have := hpos.ne'; field_simp
    calc c'' * (1 + ε * (ℓ' : ℝ))
      _ = c'' + ε * (c'' * (ℓ' : ℝ)) := by ring
      _ ≤ c'' + 1 / 4 := add_le_add le_rfl hprod_le
      _ = c' := by dsimp only [c', c'']; ring
  obtain ⟨δ, hδ0, hδ_quarter, k, _, N₀, hN₀1, hBC⟩ :=
    Finset.borenstein_croot_higher_bsg_single_k hε0 hε_half hc''1
  let ℓ : ℕ := k + 1
  have hℓ1 : 1 ≤ ℓ := by omega
  let K : ℝ := multicolorRepetitionConst (1 / (ℓ : ℝ))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hK1 : 1 ≤ K := by
    have hK4 := four_le_multicolorRepetitionConst (lam := 1 / (ℓ : ℝ)) (by positivity)
      ((div_le_one hℓ_pos).mpr (by exact_mod_cast hℓ1))
    linarith
  let C : ℝ := max (C' ^ 2) (K ^ ((ℓ : ℝ) / δ))
  have hC1 : 1 ≤ C := (one_le_pow₀ hC'1).trans (le_max_left _ _)
  let p₀ : ℕ := max p₀' (max N₀ (ℓ + 1))
  refine ⟨ℓ, hℓ1, C, hC1, p₀, fun {p} hp hp₀ ↦ ?_⟩
  have hp₀' : p₀' ≤ p := (le_max_left _ _).trans hp₀
  have hp_rest : max N₀ (ℓ + 1) ≤ p := (le_max_right _ _).trans hp₀
  have hN₀p : N₀ ≤ p := (le_max_left _ _).trans hp_rest
  have hℓp : ℓ < p := Nat.lt_of_succ_le ((le_max_right _ _).trans hp_rest)
  obtain ⟨D', hD'1, hIH⟩ := hIH_p hp hp₀'
  let D_main : ℝ :=
    (p : ℝ) ^ 4 * (p : ℝ) ^ (2 * (ℓ : ℝ) / δ) * (2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ)
  let D : ℝ := max (D' ^ 2) D_main
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hD_main_ge : (p : ℝ) ^ 4 ≤ D_main := by
    have hr1 : 1 ≤ (p : ℝ) ^ (2 * (ℓ : ℝ) / δ) := Real.one_le_rpow hp1_real (by positivity)
    have hr2 : 1 ≤ (2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ) := Real.one_le_rpow (by norm_num) (by positivity)
    calc (p : ℝ) ^ 4 = (p : ℝ) ^ 4 * 1 * 1 := by ring
      _ ≤ (p : ℝ) ^ 4 * (p : ℝ) ^ (2 * (ℓ : ℝ) / δ) * (2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ) := by gcongr
  have hD2 : 2 ≤ D := by
    have hp4_16 : (16 : ℝ) ≤ (p : ℝ) ^ 4 := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp2) 4
    exact (by linarith : (2 : ℝ) ≤ D_main).trans (le_max_right _ _)
  refine ⟨D, by linarith, fun {n} A hA_low hA_sum ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hcard_real : (#A : ℝ) ≤ 1 := by exact_mod_cast (by simpa using A.card_le_univ : #A ≤ 1)
    rw [pow_zero, mul_one] at hA_low
    linarith
  have hA_ge_D : D ≤ (#A : ℝ) := by
    calc D = D * 1 := (mul_one D).symm
      _ ≤ D * C ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hC1) (by linarith)
      _ ≤ (#A : ℝ) := hA_low
  have hA_N₀ : N₀ ≤ #A := by
    have hp_le_p4 : (p : ℝ) ≤ (p : ℝ) ^ 4 := by
      simpa using pow_le_pow_right₀ hp1_real (by omega : 1 ≤ 4)
    have hN₀_real : (N₀ : ℝ) ≤ (#A : ℝ) := by
      have hNp : (N₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hN₀p
      linarith [le_max_right (D' ^ 2) D_main]
    exact_mod_cast hN₀_real
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hN₀1.trans hA_N₀
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by linarith
  obtain ⟨M, hM_le, hsum_M, hF_bad_le⟩ := exists_badSubset_factorization A k p
  let tuplesOfSum : (Fin n → ZMod p) → Finset (Fin k → (Fin n → ZMod p)) := fun y ↦
    (Fintype.piFinset fun _ : Fin k ↦ A).filter fun u ↦ ∑ i : Fin k, u i = y
  let N : (Fin n → ZMod p) → ℕ := fun y ↦ #(tuplesOfSum y)
  have hsum_N : ∑ y : Fin n → ZMod p, N y = #A ^ k := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      (s := Fintype.piFinset fun _ : Fin k ↦ A) (t := (Finset.univ : Finset (Fin n → ZMod p)))
      (g := fun u : Fin k → (Fin n → ZMod p) ↦ ∑ i : Fin k, u i)
    simpa [N, tuplesOfSum, Fintype.card_piFinset] using hfib
  let F_bad := (A.powersetCard ℓ).filter (IsBadSubset A ℓ p)
  have hF_bad_le' : #F_bad ≤ ∑ y : Fin n → ZMod p, M y * N y := hF_bad_le
  let T : ℝ := (2 : ℝ) ^ (ℓ + 1) * (p : ℝ) ^ (2 * ℓ) * K ^ (ℓ * n)
  have hT_pos : 0 < T := by positivity
  let Y : Finset (Fin n → ZMod p) :=
    (Finset.univ : Finset (Fin n → ZMod p)).filter fun y ↦ (#A : ℝ) / T ≤ (M y : ℝ)
  have hTp_le_A : (T * (p : ℝ)) ^ 4 ≤ (#A : ℝ) := by
    have h4_lt : 4 < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    have hp8 : (p : ℝ) ^ (8 * ℓ) ≤ (p : ℝ) ^ (2 * (ℓ : ℝ) / δ) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hp1_real ?_
      have hle := mul_le_mul_of_nonneg_left h4_lt.le (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ))
      push_cast; linarith [show (2 * (ℓ : ℝ)) * (1 / δ) = 2 * (ℓ : ℝ) / δ by ring]
    have h2_4 : (2 : ℝ) ^ (4 * (ℓ + 1)) ≤ (2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hle := mul_le_mul_of_nonneg_left h4_lt.le (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) + 1)
      push_cast; linarith [show ((ℓ : ℝ) + 1) * (1 / δ) = ((ℓ : ℝ) + 1) / δ by ring]
    have hK_4 : K ^ (4 * ℓ) ≤ C := by
      refine (?_ : K ^ (4 * ℓ) ≤ K ^ ((ℓ : ℝ) / δ)).trans (le_max_right _ _)
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hK1 ?_
      have hle := mul_le_mul_of_nonneg_left h4_lt.le hℓ_pos.le
      push_cast; linarith [show (ℓ : ℝ) * (1 / δ) = (ℓ : ℝ) / δ by ring]
    have hK_pow : (K ^ (4 * ℓ)) ^ n ≤ C ^ n := pow_le_pow_left₀ (by positivity) hK_4 n
    have hD_part : (p : ℝ) ^ 4 * (p : ℝ) ^ (8 * ℓ) * (2 : ℝ) ^ (4 * (ℓ + 1)) ≤ D := by
      refine (?_ : _ ≤ D_main).trans (le_max_right _ _)
      dsimp only [D_main]; gcongr
    have hexpand : (T * (p : ℝ)) ^ 4 =
        ((p : ℝ) ^ 4 * (p : ℝ) ^ (8 * ℓ) * (2 : ℝ) ^ (4 * (ℓ + 1))) * (K ^ (4 * ℓ)) ^ n := by
      have hp_pow : ((p : ℝ) ^ (2 * ℓ)) ^ 4 = (p : ℝ) ^ (8 * ℓ) := by
        rw [← pow_mul, show 2 * ℓ * 4 = 8 * ℓ by ring]
      have h2_pow : ((2 : ℝ) ^ (ℓ + 1)) ^ 4 = (2 : ℝ) ^ (4 * (ℓ + 1)) := by
        rw [← pow_mul, Nat.mul_comm]
      have hK_exp : (K ^ (ℓ * n)) ^ 4 = (K ^ (4 * ℓ)) ^ n := by
        rw [← pow_mul, ← pow_mul, show ℓ * n * 4 = 4 * ℓ * n by ring]
      dsimp only [T]
      calc ((2 : ℝ) ^ (ℓ + 1) * (p : ℝ) ^ (2 * ℓ) * K ^ (ℓ * n) * (p : ℝ)) ^ 4
        _ = (p : ℝ) ^ 4 * ((p : ℝ) ^ (2 * ℓ)) ^ 4 * ((2 : ℝ) ^ (ℓ + 1)) ^ 4 *
              (K ^ (ℓ * n)) ^ 4 := by ring
        _ = ((p : ℝ) ^ 4 * (p : ℝ) ^ (8 * ℓ) * (2 : ℝ) ^ (4 * (ℓ + 1))) * (K ^ (4 * ℓ)) ^ n := by
            rw [hp_pow, h2_pow, hK_exp]
    rw [hexpand]
    exact (mul_le_mul hD_part hK_pow (by positivity) (by positivity)).trans hA_low
  have hTp_quarter : T * (p : ℝ) ≤ (#A : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hTp_le_A (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast (T * (p : ℝ)) 4, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hY_card : (#Y : ℝ) ≤ (#A : ℝ) ^ c'' := by
    have hmarkov : (#Y : ℝ) * ((#A : ℝ) / T) ≤ (p : ℝ) * (#A : ℝ) ^ c := by
      calc (#Y : ℝ) * ((#A : ℝ) / T)
        _ = ∑ _y ∈ Y, (#A : ℝ) / T := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Y, (M y : ℝ) := Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2
        _ ≤ ∑ y : Fin n → ZMod p, (M y : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        _ ≤ (p : ℝ) * (#(ℓ • A) : ℝ) := by exact_mod_cast hsum_M
        _ ≤ (p : ℝ) * (#A : ℝ) ^ c := mul_le_mul_of_nonneg_left hA_sum (by positivity)
    have hY_le1 : (#Y : ℝ) ≤ T * (p : ℝ) * (#A : ℝ) ^ (c - 1) := by
      rw [← le_div_iff₀ (div_pos hA_pos hT_pos)] at hmarkov
      refine hmarkov.trans_eq ?_
      rw [show (#A : ℝ) ^ c = (#A : ℝ) ^ (c - 1) * (#A : ℝ) by
        rw [← Real.rpow_add_one hA_pos.ne', sub_add_cancel]]
      field_simp
    calc (#Y : ℝ) ≤ T * (p : ℝ) * (#A : ℝ) ^ (c - 1) := hY_le1
      _ ≤ (#A : ℝ) ^ (1 / 4 : ℝ) * (#A : ℝ) ^ (c - 1) :=
          mul_le_mul_of_nonneg_right hTp_quarter (by positivity)
      _ = (#A : ℝ) ^ c'' := by rw [← Real.rpow_add hA_pos]; congr 1; dsimp only [c'']; ring
  let S : Finset (Fin k → (Fin n → ZMod p)) :=
    (Fintype.piFinset fun _ : Fin k ↦ A).filter fun u ↦ (∑ i : Fin k, u i) ∈ Y
  have hS_eq_biUnion : S = Y.biUnion tuplesOfSum := by
    ext u
    simp only [S, tuplesOfSum, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨huA, huY⟩ ↦ ⟨∑ i, u i, huY, huA, rfl⟩,
      by rintro ⟨_, hyY, huA, rfl⟩; exact ⟨huA, hyY⟩⟩
  have hS_card : #S = ∑ y ∈ Y, N y := by
    rw [hS_eq_biUnion, Finset.card_biUnion]
    intro y₁ _ y₂ _ hne
    exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
      hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  by_cases hcase : (#A : ℝ) ^ ((k : ℝ) - δ) ≤ (#S : ℝ)
  · have hSA : ∀ u ∈ S, ∀ i : Fin k, u i ∈ A := fun u hu i ↦
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 i
    have hS_sumset_sub : Finset.tupleAddSumset S ⊆ Y := fun x hx ↦ by
      obtain ⟨u, huS, rfl⟩ := Finset.mem_tupleAddSumset_iff.mp hx
      exact (Finset.mem_filter.mp huS).2
    have hS_sumset_le : (#(Finset.tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ c'' :=
      (Nat.cast_le.mpr (Finset.card_le_card hS_sumset_sub)).trans hY_card
    obtain ⟨A', hA'A, hA'_card, hA'_growth⟩ := hBC A S hA_N₀ hSA hcase hS_sumset_le
    have hA'_half : (#A : ℝ) ^ (1 / 2 : ℝ) ≤ (#A' : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : (1 / 2 : ℝ) ≤ 1 - ε)).trans hA'_card
    have hDC'_sq : (D' * C' ^ n) ^ 2 ≤ (#A : ℝ) := by
      have hD'_le : D' ^ 2 ≤ D := le_max_left _ _
      have hC'_le : (C' ^ 2) ^ n ≤ C ^ n := pow_le_pow_left₀ (by positivity) (le_max_left _ _) n
      calc (D' * C' ^ n) ^ 2
        _ = D' ^ 2 * (C' ^ 2) ^ n := by rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
        _ ≤ D * C ^ n := mul_le_mul hD'_le hC'_le (by positivity) (by positivity)
        _ ≤ (#A : ℝ) := hA_low
    have hA'_low : D' * C' ^ n ≤ (#A' : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hDC'_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (D' * C' ^ n) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1.trans hA'_half
    have hA'1 : (1 : ℝ) ≤ (#A' : ℝ) :=
      (one_le_mul_of_one_le_of_one_le hD'1 (one_le_pow₀ hC'1)).trans hA'_low
    have hA'_sum : (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ c' :=
      (hA'_growth ℓ' hℓ'1).trans (Real.rpow_le_rpow_of_exponent_le hA'1 hε_exp)
    exact (hIH A' hA'_low hA'_sum).mono hA'A
  · push Not at hcase
    have hT_le_Aδ : T ≤ (#A : ℝ) ^ δ := by
      have hT_rpow : T ^ (1 / δ) ≤ (#A : ℝ) := by
        have h1 : ((2 : ℝ) ^ (ℓ + 1)) ^ (1 / δ) = (2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ) := by
          rw [← Real.rpow_natCast (2 : ℝ) (ℓ + 1), ← Real.rpow_mul (by norm_num)]
          push_cast; rw [mul_one_div]
        have h2 : ((p : ℝ) ^ (2 * ℓ)) ^ (1 / δ) = (p : ℝ) ^ (2 * (ℓ : ℝ) / δ) := by
          rw [← Real.rpow_natCast (p : ℝ) (2 * ℓ), ← Real.rpow_mul (by positivity)]
          push_cast; rw [mul_one_div]
        have h3 : (K ^ (ℓ * n)) ^ (1 / δ) = (K ^ ((ℓ : ℝ) / δ)) ^ n := by
          rw [pow_mul K ℓ n, ← Real.rpow_natCast (K ^ ℓ) n,
            ← Real.rpow_mul (by positivity), mul_comm ((n : ℝ)) (1 / δ),
            Real.rpow_mul (by positivity), Real.rpow_natCast,
            ← Real.rpow_natCast K ℓ, ← Real.rpow_mul (by positivity), mul_one_div]
        have hmul : T ^ (1 / δ) =
            ((2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ) * (p : ℝ) ^ (2 * (ℓ : ℝ) / δ)) *
              (K ^ ((ℓ : ℝ) / δ)) ^ n := by
          dsimp only [T]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), h1, h2, h3]
        have hD_le : (2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ) * (p : ℝ) ^ (2 * (ℓ : ℝ) / δ) ≤ D := by
          refine (?_ : _ ≤ D_main).trans (le_max_right _ _)
          calc (2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ) * (p : ℝ) ^ (2 * (ℓ : ℝ) / δ)
            _ = 1 * ((p : ℝ) ^ (2 * (ℓ : ℝ) / δ) * (2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ)) := by ring
            _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ (2 * (ℓ : ℝ) / δ) * (2 : ℝ) ^ (((ℓ : ℝ) + 1) / δ)) :=
                mul_le_mul_of_nonneg_right (one_le_pow₀ hp1_real) (by positivity)
            _ = D_main := by dsimp only [D_main]; ring
        have hC_le : (K ^ ((ℓ : ℝ) / δ)) ^ n ≤ C ^ n :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) n
        rw [hmul]
        exact (mul_le_mul hD_le hC_le (by positivity) (by positivity)).trans hA_low
      have hpow := Real.rpow_le_rpow (by positivity) hT_rpow hδ0.le
      rwa [← Real.rpow_mul hT_pos.le, one_div_mul_cancel hδ0.ne', Real.rpow_one] at hpow
    have hS_le_div : (#S : ℝ) ≤ (#A : ℝ) ^ k / T := by
      rw [le_div_iff₀ hT_pos]
      calc (#S : ℝ) * T ≤ (#A : ℝ) ^ ((k : ℝ) - δ) * (#A : ℝ) ^ δ :=
            mul_le_mul hcase.le hT_le_Aδ hT_pos.le (by positivity)
        _ = (#A : ℝ) ^ k := by rw [← Real.rpow_add hA_pos, sub_add_cancel, Real.rpow_natCast]
    have hsum_Y : ∑ y ∈ Y, (M y : ℝ) * (N y : ℝ) ≤ (#A : ℝ) ^ ℓ / T := by
      calc ∑ y ∈ Y, (M y : ℝ) * (N y : ℝ)
        _ ≤ ∑ y ∈ Y, (#A : ℝ) * (N y : ℝ) := Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM_le y)) (Nat.cast_nonneg _)
        _ = (#A : ℝ) * (#S : ℝ) := by rw [← Finset.mul_sum, hS_card]; push_cast; rfl
        _ ≤ (#A : ℝ) * ((#A : ℝ) ^ k / T) := mul_le_mul_of_nonneg_left hS_le_div hA_pos.le
        _ = (#A : ℝ) ^ ℓ / T := by dsimp only [ℓ]; rw [pow_succ']; ring
    have hsum_notY : ∑ y ∈ Finset.univ \ Y, (M y : ℝ) * (N y : ℝ) ≤ (#A : ℝ) ^ ℓ / T := by
      calc ∑ y ∈ Finset.univ \ Y, (M y : ℝ) * (N y : ℝ)
        _ ≤ ∑ y ∈ Finset.univ \ Y, ((#A : ℝ) / T) * (N y : ℝ) := Finset.sum_le_sum fun y hy ↦ by
            have hny : y ∉ Y := (Finset.mem_sdiff.mp hy).2
            have hnot_ge : ¬ (#A : ℝ) / T ≤ (M y : ℝ) := fun hge ↦
              hny (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
            exact mul_le_mul_of_nonneg_right (lt_of_not_ge hnot_ge).le (Nat.cast_nonneg _)
        _ = ((#A : ℝ) / T) * ∑ y ∈ Finset.univ \ Y, (N y : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((#A : ℝ) / T) * ∑ y : Fin n → ZMod p, (N y : ℝ) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)
        _ = (#A : ℝ) ^ ℓ / T := by
            rw [show (∑ y : Fin n → ZMod p, (N y : ℝ)) = (#A : ℝ) ^ k by exact_mod_cast hsum_N]
            dsimp only [ℓ]; rw [pow_succ']; ring
    let W : ℝ := (2 : ℝ) ^ ℓ * (p : ℝ) ^ (2 * ℓ) * K ^ (ℓ * n)
    have hW_pos : 0 < W := by positivity
    have hTW : T = 2 * W := by dsimp only [T, W]; rw [pow_succ']; ring
    have hF_bad_real : (#F_bad : ℝ) ≤ (#A : ℝ) ^ ℓ / W := by
      have h1 : (#F_bad : ℝ) ≤ ∑ y : Fin n → ZMod p, (M y : ℝ) * (N y : ℝ) := by
        exact_mod_cast hF_bad_le'
      have hsplit := (Finset.sum_sdiff (Finset.subset_univ Y)
        (f := fun y : Fin n → ZMod p ↦ (M y : ℝ) * (N y : ℝ))).symm
      have h3 : (#A : ℝ) ^ ℓ / T + (#A : ℝ) ^ ℓ / T = (#A : ℝ) ^ ℓ / W := by
        rw [hTW]; field_simp; ring
      linarith
    let q : ℝ := 2 * (p : ℝ) ^ 2 * K ^ n / (#A : ℝ)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by
      rw [div_le_one hA_pos]
      have hnum_le_T : 2 * (p : ℝ) ^ 2 * K ^ n ≤ T := by
        dsimp only [T]
        have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ ℓ + 1)
        have hp_le := pow_le_pow_right₀ hp1_real (by omega : 2 ≤ 2 * ℓ)
        have hK_le := pow_le_pow_right₀ hK1 (Nat.le_mul_of_pos_left n hℓ1)
        gcongr
      have hAδ_le : (#A : ℝ) ^ δ ≤ (#A : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : δ ≤ 1)
      exact hnum_le_T.trans (hT_le_Aδ.trans hAδ_le)
    have hFq_le_one : (#F_bad : ℝ) * q ^ ℓ ≤ 1 := by
      have hq_pow : q ^ ℓ = W / (#A : ℝ) ^ ℓ := by
        dsimp only [q, W]
        rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n ℓ]
      have hAℓ_pos : 0 < (#A : ℝ) ^ ℓ := by positivity
      calc (#F_bad : ℝ) * q ^ ℓ
        _ ≤ ((#A : ℝ) ^ ℓ / W) * (W / (#A : ℝ) ^ ℓ) := by
            rw [hq_pow]; exact mul_le_mul_of_nonneg_right hF_bad_real (by positivity)
        _ = 1 := by field_simp
    obtain ⟨A', hA'A, hA'_card, hA'_avoid⟩ :=
      exists_good_subset_of_bad_card_bound hℓ1 (Finset.filter_subset _ _) hq0 hq1 hFq_le_one
    have hA'_gt : (p : ℝ) ^ 2 * K ^ n < (#A' : ℝ) := by
      have hqA : q * (#A : ℝ) = 2 * ((p : ℝ) ^ 2 * K ^ n) := by
        dsimp only [q]; rw [mul_assoc, div_mul_cancel₀ _ hA_pos.ne']
      have hpK_ge : (4 : ℝ) ≤ (p : ℝ) ^ 2 * K ^ n := by
        have hp2_ge : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp2) 2
        calc (4 : ℝ) = 4 * 1 := by norm_num
          _ ≤ (p : ℝ) ^ 2 * K ^ n :=
              mul_le_mul hp2_ge (one_le_pow₀ hK1) (by norm_num) (by positivity)
      linarith
    have hgood : ∀ B ∈ A'.powersetCard ℓ, ¬ IsBadSubset A ℓ p B := fun B hB hbad ↦
      hA'_avoid B (Finset.mem_filter.mpr ⟨Finset.powersetCard_mono hA'A hB, hbad⟩)
        (Finset.mem_powersetCard.mp hB).1
    exact containsZeroSumSubset_of_good_subset hp hn hℓ1 hℓp hA'A hA'_gt hgood

private lemma thm_technical_half_int (d : ℕ) :
    let c : ℝ := ((d + 3 : ℕ) : ℝ) / 2
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ p₀ : ℕ,
      ∀ {p : ℕ}, p.Prime → p₀ ≤ p →
        ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
          D * C ^ n ≤ (#A : ℝ) →
          (#(ℓ • A) : ℝ) ≤ (#A : ℝ) ^ c →
          ContainsZeroSumSubset A p := by
  induction d with
  | zero =>
    dsimp only
    let C₀ : ℝ := multicolorRepetitionConst (1 / 2)
    have hC₀4 : 4 ≤ C₀ := four_le_multicolorRepetitionConst (by norm_num) (by norm_num)
    refine ⟨2, by omega, C₀ ^ 2, by nlinarith, 3, fun {p} hp hp3 ↦ ?_⟩
    have hp6 : (1 : ℝ) ≤ (p : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    refine ⟨9 * (p : ℝ) ^ 6, by linarith, fun {n} A hA_low hA_sum ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      have hcard_real : (#A : ℝ) ≤ 1 := by exact_mod_cast (by simpa using A.card_le_univ : #A ≤ 1)
      rw [pow_zero, mul_one] at hA_low
      linarith
    · exact lem_technical_three_halves hp hp3 hn
        (by simpa only [C₀, ← pow_mul] using hA_low) (by rw [← two_nsmul]; simpa using hA_sum)
  | succ d ih =>
    dsimp only at ih ⊢
    obtain ⟨ℓ', hℓ'1, C', hC'1, p₀', hIH_p⟩ := ih
    have hc2 : (2 : ℝ) ≤ ((d + 1 + 3 : ℕ) : ℝ) / 2 := by
      have h4 : (4 : ℝ) ≤ ((d + 1 + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ d + 1 + 3)
      linarith
    have hc_sub : ((d + 1 + 3 : ℕ) : ℝ) / 2 - 1 / 2 = ((d + 3 : ℕ) : ℝ) / 2 := by push_cast; ring
    refine thm_technical_step (p₀' := p₀') hc2 hℓ'1 hC'1 fun {p} hp hp₀' ↦ ?_
    rw [hc_sub]
    exact hIH_p hp hp₀'

/-! ### 5. Main Small-Sumset Zero-Sum Theorem -/

/-- For every `c > 1`, there exist a positive integer `ℓ`, a constant `C ≥ 1`, and a prime
threshold `p₀` such that for every prime `p ≥ p₀`, there exists `D ≥ 1` such that for every `n : ℕ`
and every subset `A ⊆ Fin n → ZMod p` with `D * C ^ n ≤ #A` and `#(ℓ • A) ≤ (#A) ^ c`, `A` contains
`p` distinct elements summing to `0`. -/
theorem thm_technical {c : ℝ} (hc : 1 < c) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ p₀ : ℕ,
      ∀ {p : ℕ}, p.Prime → p₀ ≤ p →
        ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ} (A : Finset (Fin n → ZMod p)),
          D * C ^ n ≤ (#A : ℝ) →
          (#(ℓ • A) : ℝ) ≤ (#A : ℝ) ^ c →
          ContainsZeroSumSubset A p := by
  have h3 : 3 ≤ ⌈2 * c⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h3
  have hc_le : c ≤ ((d + 3 : ℕ) : ℝ) / 2 := by
    have hceil : 2 * c ≤ ((d + 3 : ℕ) : ℝ) := hd ▸ Nat.le_ceil (2 * c)
    linarith
  obtain ⟨ℓ, hℓ1, C, hC1, p₀, hp₀⟩ := thm_technical_half_int d
  refine ⟨ℓ, hℓ1, C, hC1, p₀, fun {p} hp hpp₀ ↦ ?_⟩
  obtain ⟨D, hD1, hmain⟩ := hp₀ hp hpp₀
  refine ⟨D, hD1, fun {n} A hA_low hA_sum ↦ ?_⟩
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) :=
    (one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ hC1)).trans hA_low
  exact hmain A hA_low (hA_sum.trans (Real.rpow_le_rpow_of_exponent_le hA1 hc_le))

end Papers.arxiv_2302_14737
