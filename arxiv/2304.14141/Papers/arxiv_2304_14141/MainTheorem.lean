module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "On subset sums of
   $\mathbb{Z}_n^{\times}$ which are equally distributed modulo $n$", arXiv:2304.14141 (v1),
   https://arxiv.org/abs/2304.14141, DOI: https://doi.org/10.1007/s00013-023-01853-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Papers.arxiv_2304_14141.Preliminary

/-!
# Main Theorems on Equidistributed Subset Sums of $\mathbb{Z}_n^{\times}$

This module formalizes the second half of Section 2 of `arXiv:2304.14141v1` (`main.tex:115-166`):

1. **Theorem 2.4 (`\label{pr}`, `main.tex:134-163`) and Remark 2 (`main.tex:164-166`)**:
   - Positive-sign sum $S^+$ (`blockPosSum`, `totalPosSum`) and negative-sign sum $S^-$
     (`blockNegSum`, `totalNegSum`) of signed $\pm 2^{j-1}$ blocks (`signedPowTwoBlock`,
     `totalBlockMultiset`).
   - Subset-sum shift identity (`multisetSubsetSums_signedPowTwoBlock`,
     `multisetSubsetSums_totalBlockMultiset`): shifting a block's signs from $+1$ to $\varepsilon_j$
     translates its subset sums by $S^-$.
   - Exact residue count formulas (`zmodSubsetSumCount_totalBlockMultiset_of_ne_zero`,
     `zmodSubsetSumCount_totalBlockMultiset_zero`) matching the displayed formulas on
     `main.tex:151-159`, proving Remark 2 (`remark_2_near_equidistribution`) and Theorem 2.4
     (`isZModEquidistributed_totalBlockMultiset`, `theorem_2_4`).
2. **Remark 1 (`\label{eq:4}`, `main.tex:130-132`)**:
   - Morrie's Law (`morrie_law_mul`, `morrie_law_div`):
     $2^k \prod_{j=0}^{k-1} \cos(2^j a) = \frac{\sin(2^k a)}{\sin a}$.
   - Folded-residue sine identity (`abs_sin_pi_mul_div_eq_sin_foldedResidue`) and the product and
     logarithmic identities (`prod_two_mul_sin_foldedResidue_eq`,
     `sum_log_two_mul_sin_foldedResidue_eq`) corresponding to Equations,, and.
3. **Theorem 2.3 (`\label{mtheor}`, `main.tex:116-129`) — Analytic Steps, Odd-Order Decomposition,
   and Even-Order Counterexample at $q = 17$**:
   - Root-of-unity evaluation (`prod_one_add_exp_eq_one_of_isEquidistributedMod`) and derivation of
     Equations and for any equidistributed multiset in
     $\mathbb{Z}_q^{\times}$ (`prod_two_mul_sin_foldedResidue_two_mul_eq`,
     `sum_log_sin_foldedResidue_two_mul_eq`).
   - Reduction from $\mathbb{Q}$-linear independence of $\{\log(2\sin(b\pi/q))\}$ to the
     folded-residue multiset invariance $\langle 2A \rangle = \langle A \rangle$
     (`map_foldedResidue_two_mul_eq_of_linearIndependent`).
   - Proof of the signed geometric-progression block decomposition whenever the multiplicative
     order $r$ of $2 \pmod q$ is odd
     (`exists_signedPowTwoMultiset_decomposition_of_odd_orderOfTwoMod`).
   - Explicit counterexample at the odd prime $q = 17$ ($r = 8$ even),
     $A = \{16, 2, 13, 9, 3, 6, 12, 7\} \subseteq \mathbb{Z}_{17}^{\times}$
     (`counterexampleSetQ17`, `counterexample_theorem_2_3_q17`, `not_theorem_2_3_literal`,
     `theorem_2_3_hypotheses_nonempty`), refuting the literal single-orbit block decomposition of
     Theorem 2.3 when $r$ is even.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2304_14141

/-! ### 1. Theorem 2.4 and Remark 2: Converse and Near-Equidistribution -/

section Theorem2_4

/-- The positive-sign sum $S^+$ of a single signed block `signedPowTwoBlock n r b ε`, summing the
elements of the form $b \cdot (+2^{j-1})$ (`main.tex:136`). -/
def blockPosSum (n r : ℕ) (b : ZMod n) (ε : Fin r → ℤ) : ZMod n :=
  ∑ j : Fin r, if ε j = 1 then b * (2 : ZMod n) ^ (j : ℕ) else 0

lemma blockPosSum_def (n r : ℕ) (b : ZMod n) (ε : Fin r → ℤ) :
    blockPosSum n r b ε =
      ∑ j : Fin r, if ε j = 1 then b * (2 : ZMod n) ^ (j : ℕ) else 0 := by rfl

/-- The negative-sign sum $S^-$ of a single signed block `signedPowTwoBlock n r b ε`, summing the
elements of the form $b \cdot (-2^{j-1})$ (`main.tex:136`). -/
def blockNegSum (n r : ℕ) (b : ZMod n) (ε : Fin r → ℤ) : ZMod n :=
  ∑ j : Fin r, if ε j = 1 then 0 else -(b * (2 : ZMod n) ^ (j : ℕ))

lemma blockNegSum_def (n r : ℕ) (b : ZMod n) (ε : Fin r → ℤ) :
    blockNegSum n r b ε =
      ∑ j : Fin r, if ε j = 1 then 0 else -(b * (2 : ZMod n) ^ (j : ℕ)) := by rfl

private lemma signed_term_eq_ite {n r : ℕ} (b : ZMod n) {ε : Fin r → ℤ} (hε : IsSignedVec ε)
    (j : Fin r) :
    b * (ε j : ZMod n) * (2 : ZMod n) ^ (j : ℕ) =
      if ε j = 1 then b * (2 : ZMod n) ^ (j : ℕ) else -(b * (2 : ZMod n) ^ (j : ℕ)) := by
  rcases (isSignedVec_iff ε).mp hε j with h1 | hm1
  · simp [h1]
  · have hne : (-1 : ℤ) ≠ 1 := by decide
    simp [hm1, hne]

/-- The sum of all elements in a signed block `signedPowTwoBlock n r b ε` equals $S^+ + S^-$
(`main.tex:136, 160`). -/
theorem sum_signedPowTwoBlock_eq_add {n r : ℕ} (b : ZMod n) {ε : Fin r → ℤ}
    (hε : IsSignedVec ε) :
    (signedPowTwoBlock n r b ε).sum = blockPosSum n r b ε + blockNegSum n r b ε := by
  rw [signedPowTwoBlock_def, blockPosSum_def, blockNegSum_def, ← Finset.sum_add_distrib,
    ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [signed_term_eq_ite b hε j]
  split_ifs <;> simp

/-- For any sign vector, $S^+ - S^- = b \sum_{j=0}^{r-1} 2^j$ (`main.tex:160`). -/
theorem blockPosSum_sub_blockNegSum (n r : ℕ) (b : ZMod n) (ε : Fin r → ℤ) :
    blockPosSum n r b ε - blockNegSum n r b ε =
      b * ∑ j ∈ Finset.range r, (2 : ZMod n) ^ j := by
  rw [blockPosSum_def, blockNegSum_def, ← Finset.sum_sub_distrib]
  have h1 :
      (∑ j : Fin r, ((if ε j = 1 then b * (2 : ZMod n) ^ (j : ℕ) else 0) -
        (if ε j = 1 then 0 else -(b * (2 : ZMod n) ^ (j : ℕ))))) =
      ∑ j : Fin r, b * (2 : ZMod n) ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [h1, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ b * (2 : ZMod n) ^ j), Finset.mul_sum]

private lemma sum_range_two_pow_zmod (n r : ℕ) :
    (∑ j ∈ Finset.range r, (2 : ZMod n) ^ j) = (2 : ZMod n) ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- When $2^r \equiv 1 \pmod n$, we have $S^+ = S^-$ for every signed block (`main.tex:160`). -/
theorem blockPosSum_eq_blockNegSum {n r : ℕ} (hr : (2 : ZMod n) ^ r = 1)
    (b : ZMod n) (ε : Fin r → ℤ) :
    blockPosSum n r b ε = blockNegSum n r b ε := by
  have hsub := blockPosSum_sub_blockNegSum n r b ε
  rw [sum_range_two_pow_zmod, hr, sub_self, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

private lemma multisetSubsetSums_cons_of_eq_map {G : Type*} [AddCommGroup G]
    (a d : G) (A B : Multiset G) (h : multisetSubsetSums A = B.map (· + d)) :
    multisetSubsetSums (a ::ₘ A) = (B + B.map (a + ·)).map (· + d) := by
  rw [multisetSubsetSums_cons, h, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 2
  ext x
  simp [add_assoc]

private lemma multisetSubsetSums_neg_cons_of_eq_map {G : Type*} [AddCommGroup G]
    (a d : G) (A B : Multiset G) (h : multisetSubsetSums A = B.map (· + d)) :
    multisetSubsetSums (-a ::ₘ A) = (B + B.map (a + ·)).map (· + (-a + d)) := by
  rw [multisetSubsetSums_cons, h, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    add_comm (B.map _)]
  congr 1
  · congr 1
    ext x
    simp only [Function.comp_apply]
    abel
  · congr 1
    ext x
    simp only [Function.comp_apply]
    abel

private lemma multisetSubsetSums_finset_ite_neg {ι G : Type*} [AddCommGroup G]
    (S : Finset ι) (x : ι → G) (p : ι → Prop) [DecidablePred p] :
    multisetSubsetSums (S.val.map (fun i ↦ if p i then x i else -x i)) =
      (multisetSubsetSums (S.val.map x)).map
        (· + ∑ i ∈ S, if p i then 0 else -x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.map_cons,
      Finset.sum_insert ha, multisetSubsetSums_cons (x a)]
    by_cases hpa : p a
    · simp only [hpa, ↓reduceIte, zero_add]
      exact multisetSubsetSums_cons_of_eq_map (x a) _ _ _ ih
    · simp only [hpa, ↓reduceIte]
      exact multisetSubsetSums_neg_cons_of_eq_map (x a) _ _ _ ih

private lemma map_univ_fin_eq_range (r : ℕ) :
    (Finset.univ : Finset (Fin r)).val.map (fun j : Fin r ↦ (j : ℕ)) =
      (Finset.range r).val := by
  refine Multiset.ext.mpr fun x ↦ ?_
  by_cases hx : x < r
  · have hmem1 : x ∈ (Finset.univ : Finset (Fin r)).val.map (fun j : Fin r ↦ (j : ℕ)) := by
      rw [Multiset.mem_map]
      exact ⟨⟨x, hx⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    have hnodup1 : ((Finset.univ : Finset (Fin r)).val.map (fun j : Fin r ↦ (j : ℕ))).Nodup :=
      (Finset.univ : Finset (Fin r)).nodup.map Fin.val_injective
    have hmem2 : x ∈ (Finset.range r).val := Finset.mem_val.mpr (Finset.mem_range.mpr hx)
    rw [Multiset.count_eq_one_of_mem hnodup1 hmem1,
      Multiset.count_eq_one_of_mem (Finset.range r).nodup hmem2]
  · have hnotMem1 : x ∉ (Finset.univ : Finset (Fin r)).val.map (fun j : Fin r ↦ (j : ℕ)) := by
      rw [Multiset.mem_map]
      rintro ⟨j, _, rfl⟩
      exact hx j.isLt
    have hnotMem2 : x ∉ (Finset.range r).val := by
      rw [Finset.mem_val, Finset.mem_range]
      exact hx
    rw [Multiset.count_eq_zero.mpr hnotMem1, Multiset.count_eq_zero.mpr hnotMem2]

/-- **Subset-sum shift identity for a single signed block (`main.tex:137-138`)**: the subset sums
of `signedPowTwoBlock n r b ε` are obtained from the subset sums of the unsigned block
$\{b \cdot 2^j : 0 \le j < r\}$ by shifting every sum by $S^-$ (`blockNegSum n r b ε`). -/
theorem multisetSubsetSums_signedPowTwoBlock {n r : ℕ} (b : ZMod n) {ε : Fin r → ℤ}
    (hε : IsSignedVec ε) :
    multisetSubsetSums (signedPowTwoBlock n r b ε) =
      (multisetSubsetSums ((Finset.range r).val.map (fun j : ℕ ↦ b * (2 : ZMod n) ^ j))).map
        (· + blockNegSum n r b ε) := by
  have hblock :
      signedPowTwoBlock n r b ε =
        (Finset.univ : Finset (Fin r)).val.map
          (fun j : Fin r ↦
            if ε j = 1 then b * (2 : ZMod n) ^ (j : ℕ) else -(b * (2 : ZMod n) ^ (j : ℕ))) := by
    rw [signedPowTwoBlock_def]
    refine Multiset.map_congr rfl fun j _ ↦ signed_term_eq_ite b hε j
  have hunsigned :
      (Finset.univ : Finset (Fin r)).val.map (fun j : Fin r ↦ b * (2 : ZMod n) ^ (j : ℕ)) =
        (Finset.range r).val.map (fun j : ℕ ↦ b * (2 : ZMod n) ^ j) := by
    rw [← map_univ_fin_eq_range r, Multiset.map_map]
    rfl
  rw [hblock, ← hunsigned, blockNegSum_def]
  exact multisetSubsetSums_finset_ite_neg Finset.univ
    (fun j : Fin r ↦ b * (2 : ZMod n) ^ (j : ℕ)) (fun j : Fin r ↦ ε j = 1)

/-- The combined multiset $A = \bigcup_{i=1}^t B_i$ of $t$ signed blocks of length $r$ with leaders
`b : Fin t → ZMod n` and sign vectors `ε : Fin t → Fin r → ℤ` (`main.tex:134`). -/
def totalBlockMultiset (n r t : ℕ) (b : Fin t → ZMod n) (ε : Fin t → Fin r → ℤ) :
    Multiset (ZMod n) :=
  (Finset.univ : Finset (Fin t)).val.bind (fun i ↦ signedPowTwoBlock n r (b i) (ε i))

lemma totalBlockMultiset_def (n r t : ℕ) (b : Fin t → ZMod n) (ε : Fin t → Fin r → ℤ) :
    totalBlockMultiset n r t b ε =
      (Finset.univ : Finset (Fin t)).val.bind (fun i ↦ signedPowTwoBlock n r (b i) (ε i)) := by
  rfl

@[simp, grind =]
theorem card_totalBlockMultiset (n r t : ℕ) (b : Fin t → ZMod n) (ε : Fin t → Fin r → ℤ) :
    (totalBlockMultiset n r t b ε).card = t * r := by
  rw [totalBlockMultiset_def, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
  simp [card_signedPowTwoBlock]

/-- The unsigned multiset of $t$ blocks $\{b_i \cdot 2^j : 0 \le j < r\}$ ($1 \le i \le t$) with all
signs equal to $+1$. -/
def unsignedBlockMultiset (n r t : ℕ) (b : Fin t → ZMod n) : Multiset (ZMod n) :=
  (Finset.univ : Finset (Fin t)).val.bind
    (fun i : Fin t ↦ (Finset.range r).val.map (fun j : ℕ ↦ b i * (2 : ZMod n) ^ j))

lemma unsignedBlockMultiset_def (n r t : ℕ) (b : Fin t → ZMod n) :
    unsignedBlockMultiset n r t b =
      (Finset.univ : Finset (Fin t)).val.bind
        (fun i : Fin t ↦ (Finset.range r).val.map (fun j : ℕ ↦ b i * (2 : ZMod n) ^ j)) := by
  rfl

@[simp, grind =]
theorem card_unsignedBlockMultiset (n r t : ℕ) (b : Fin t → ZMod n) :
    (unsignedBlockMultiset n r t b).card = t * r := by
  rw [unsignedBlockMultiset_def, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
  simp

/-- The total positive-sign sum $S^+ = \sum_{i=1}^t S_i^+$ across $t$ blocks (`main.tex:136`). -/
def totalPosSum (n r t : ℕ) (b : Fin t → ZMod n) (ε : Fin t → Fin r → ℤ) : ZMod n :=
  ∑ i : Fin t, blockPosSum n r (b i) (ε i)

lemma totalPosSum_def (n r t : ℕ) (b : Fin t → ZMod n) (ε : Fin t → Fin r → ℤ) :
    totalPosSum n r t b ε = ∑ i : Fin t, blockPosSum n r (b i) (ε i) := by rfl

/-- The total negative-sign sum $S^- = \sum_{i=1}^t S_i^-$ across $t$ blocks (`main.tex:136`). -/
def totalNegSum (n r t : ℕ) (b : Fin t → ZMod n) (ε : Fin t → Fin r → ℤ) : ZMod n :=
  ∑ i : Fin t, blockNegSum n r (b i) (ε i)

lemma totalNegSum_def (n r t : ℕ) (b : Fin t → ZMod n) (ε : Fin t → Fin r → ℤ) :
    totalNegSum n r t b ε = ∑ i : Fin t, blockNegSum n r (b i) (ε i) := by rfl

theorem sum_totalBlockMultiset_eq_add {n r t : ℕ} (b : Fin t → ZMod n)
    {ε : Fin t → Fin r → ℤ} (hε : ∀ i, IsSignedVec (ε i)) :
    (totalBlockMultiset n r t b ε).sum = totalPosSum n r t b ε + totalNegSum n r t b ε := by
  rw [totalBlockMultiset_def, totalPosSum_def, totalNegSum_def, Multiset.sum_bind,
    ← Finset.sum_add_distrib, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ sum_signedPowTwoBlock_eq_add (b i) (hε i)

theorem totalPosSum_eq_totalNegSum {n r t : ℕ} (hr : (2 : ZMod n) ^ r = 1)
    (b : Fin t → ZMod n) (ε : Fin t → Fin r → ℤ) :
    totalPosSum n r t b ε = totalNegSum n r t b ε := by
  rw [totalPosSum_def, totalNegSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ blockPosSum_eq_blockNegSum hr (b i) (ε i)

theorem totalNegSum_eq_zero_of_sum_eq_zero {n r t : ℕ} (hn : Odd n)
    (hr : (2 : ZMod n) ^ r = 1) (b : Fin t → ZMod n) {ε : Fin t → Fin r → ℤ}
    (hε : ∀ i, IsSignedVec (ε i)) (hsum : (totalBlockMultiset n r t b ε).sum = 0) :
    totalNegSum n r t b ε = 0 := by
  rw [sum_totalBlockMultiset_eq_add b hε, totalPosSum_eq_totalNegSum hr b ε,
    ← mul_two] at hsum
  have h2 : IsUnit (2 : ZMod n) := by
    rw [← coe_unitTwoMod n hn]
    exact (unitTwoMod n hn).isUnit
  exact h2.mul_left_eq_zero.mp hsum

private lemma multisetSubsetSums_add_of_eq_map {G : Type*} [AddCommMonoid G]
    {A₁ A₂ U₁ U₂ : Multiset G} {c₁ c₂ : G}
    (h₁ : multisetSubsetSums A₁ = (multisetSubsetSums U₁).map (· + c₁))
    (h₂ : multisetSubsetSums A₂ = (multisetSubsetSums U₂).map (· + c₂)) :
    multisetSubsetSums (A₁ + A₂) =
      (multisetSubsetSums (U₁ + U₂)).map (· + (c₁ + c₂)) := by
  rw [multisetSubsetSums_add, multisetSubsetSums_add, h₁, h₂, Multiset.bind_map,
    Multiset.map_bind]
  refine Multiset.bind_congr fun u₂ _ ↦ ?_
  rw [Multiset.map_map, Multiset.map_map]
  congr 1
  ext u₁
  simp [add_assoc, add_left_comm]

private lemma multisetSubsetSums_finset_bind_of_eq_map {ι G : Type*}
    [AddCommMonoid G] (S : Finset ι) (A U : ι → Multiset G) (c : ι → G)
    (h : ∀ i ∈ S, multisetSubsetSums (A i) = (multisetSubsetSums (U i)).map (· + c i)) :
    multisetSubsetSums (S.val.bind A) =
      (multisetSubsetSums (S.val.bind U)).map (· + ∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Multiset.cons_bind,
      Finset.sum_insert ha]
    exact multisetSubsetSums_add_of_eq_map (h a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Subset-sum shift identity for $t$ signed blocks (`main.tex:137-138`)**: the subset sums of
`totalBlockMultiset n r t b ε` equal the subset sums of `unsignedBlockMultiset n r t b` translated
by $S^- = \text{totalNegSum } n\ r\ t\ b\ \varepsilon$. -/
theorem multisetSubsetSums_totalBlockMultiset {n r t : ℕ} (b : Fin t → ZMod n)
    {ε : Fin t → Fin r → ℤ} (hε : ∀ i, IsSignedVec (ε i)) :
    multisetSubsetSums (totalBlockMultiset n r t b ε) =
      (multisetSubsetSums (unsignedBlockMultiset n r t b)).map
        (· + totalNegSum n r t b ε) := by
  rw [totalBlockMultiset_def, unsignedBlockMultiset_def, totalNegSum_def]
  exact multisetSubsetSums_finset_bind_of_eq_map Finset.univ
    (fun i : Fin t ↦ signedPowTwoBlock n r (b i) (ε i))
    (fun i : Fin t ↦ (Finset.range r).val.map (fun j : ℕ ↦ b i * (2 : ZMod n) ^ j))
    (fun i : Fin t ↦ blockNegSum n r (b i) (ε i))
    (fun i _ ↦ multisetSubsetSums_signedPowTwoBlock (b i) (hε i))

private lemma range_mul_map_two_pow_eq {n : ℕ} (b : ZMod n) (k : ℕ) :
    (Finset.range (k * orderOfTwoMod n)).val.map (fun j : ℕ ↦ b * (2 : ZMod n) ^ j) =
      ((Finset.range k).val.bind
        (fun _ ↦ (Finset.range (orderOfTwoMod n)).val.map
          (fun j : ℕ ↦ b * (2 : ZMod n) ^ j))) := by
  let r₀ := orderOfTwoMod n
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : k * r₀ ≤ (k + 1) * r₀ := Nat.mul_le_mul_right r₀ (Nat.le_succ k)
    have hsplit :
        Finset.range ((k + 1) * r₀) =
          Finset.range (k * r₀) ∪ Finset.Ico (k * r₀) ((k + 1) * r₀) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (k * r₀)) (Finset.Ico (k * r₀) ((k + 1) * r₀)) := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico] at hy
      omega
    have hval :
        (Finset.range ((k + 1) * r₀)).val =
          (Finset.range (k * r₀)).val + (Finset.Ico (k * r₀) ((k + 1) * r₀)).val := by
      rw [hsplit, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
    have hIco :
        (Finset.Ico (k * r₀) ((k + 1) * r₀)).val =
          (Finset.range r₀).val.map (fun j : ℕ ↦ k * r₀ + j) := by
      refine Multiset.ext.mpr fun x ↦ ?_
      by_cases hx : k * r₀ ≤ x ∧ x < (k + 1) * r₀
      · have hmem1 : x ∈ (Finset.Ico (k * r₀) ((k + 1) * r₀)).val :=
          Finset.mem_val.mpr (Finset.mem_Ico.mpr hx)
        rw [Multiset.count_eq_one_of_mem (Finset.Ico _ _).nodup hmem1]
        obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx.1
        rw [Multiset.count_map_eq_count' (fun j : ℕ ↦ k * r₀ + j) _
          (fun _ _ h ↦ Nat.add_left_cancel h)]
        have hy : y < r₀ := by
          have : (k + 1) * r₀ = k * r₀ + r₀ := add_one_mul k r₀
          omega
        exact (Multiset.count_eq_one_of_mem (Finset.range r₀).nodup
          (Finset.mem_val.mpr (Finset.mem_range.mpr hy))).symm
      · have hnotMem1 : x ∉ (Finset.Ico (k * r₀) ((k + 1) * r₀)).val := by
          rw [Finset.mem_val, Finset.mem_Ico]
          exact hx
        have hnotMem2 : x ∉ (Finset.range r₀).val.map (fun j : ℕ ↦ k * r₀ + j) := by
          rw [Multiset.mem_map]
          rintro ⟨j, hj, rfl⟩
          rw [Finset.mem_val, Finset.mem_range] at hj
          have : (k + 1) * r₀ = k * r₀ + r₀ := add_one_mul k r₀
          exact hx ⟨Nat.le_add_right _ _, by omega⟩
        rw [Multiset.count_eq_zero.mpr hnotMem1, Multiset.count_eq_zero.mpr hnotMem2]
    rw [hval, Multiset.map_add, ih, hIco, Multiset.map_map, Finset.range_add_one,
      Finset.insert_val_of_notMem Finset.notMem_range_self, Multiset.cons_bind, add_comm]
    congr 1
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    change b * (2 : ZMod n) ^ (k * orderOfTwoMod n + j) = b * (2 : ZMod n) ^ j
    rw [pow_add, mul_comm k (orderOfTwoMod n), pow_mul, two_pow_orderOfTwoMod_eq_one, one_pow,
      one_mul]

private lemma isZModEquidistributed_finset_bind {ι : Type*} {n : ℕ}
    (S : Finset ι) (f : ι → Multiset (ZMod n))
    (hf : ∀ i ∈ S, IsZModEquidistributed n (f i)) :
    IsZModEquidistributed n (S.val.bind f) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [isZModEquidistributed_iff]
    intro m₁ m₂
    simp
  | @insert a S ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind]
    exact isZModEquidistributed_add (hf a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isZModEquidistributed_range_two_pow {n r : ℕ} (hn : Odd n)
    (hr : (2 : ZMod n) ^ r = 1) {b : ZMod n} (hb : IsUnit b) :
    IsZModEquidistributed n ((Finset.range r).val.map (fun j : ℕ ↦ b * (2 : ZMod n) ^ j)) := by
  obtain ⟨k, hk⟩ := orderOfTwoMod_dvd_iff.mpr hr
  rw [hk, mul_comm (orderOfTwoMod n) k, range_mul_map_two_pow_eq b k]
  refine isZModEquidistributed_finset_bind (Finset.range k) _ fun _ _ ↦ ?_
  rw [← cosetPowTwoFinset_val hb]
  exact (isFinsetEquidistributedMod_iff n (cosetPowTwoFinset n b)).mp
    (isFinsetEquidistributedMod_cosetPowTwoFinset hn hb)

/-- The unsigned multiset of $t$ blocks $\{b_i \cdot 2^j : 0 \le j < r\}$ is equally distributed
modulo $n$ whenever $n$ is odd, $2^r \equiv 1 \pmod n$, and every leader $b_i$ is a unit. -/
theorem isZModEquidistributed_unsignedBlockMultiset {n r t : ℕ} (hn : Odd n)
    (hr : (2 : ZMod n) ^ r = 1) {b : Fin t → ZMod n} (hb : ∀ i, IsUnit (b i)) :
    IsZModEquidistributed n (unsignedBlockMultiset n r t b) := by
  rw [unsignedBlockMultiset_def]
  exact isZModEquidistributed_finset_bind Finset.univ _ fun i _ ↦
    isZModEquidistributed_range_two_pow hn hr (hb i)

private lemma count_multisetSubsetSums_eq {n : ℕ} (A : Multiset (ZMod n)) (m : ZMod n) :
    (multisetSubsetSums A).count m =
      zmodSubsetSumCount n A m + if m = 0 then 1 else 0 := by
  rw [← zero_add_nonemptyMultisetSubsetSums A, Multiset.count_cons, zmodSubsetSumCount_def]

private lemma count_map_add_right_zmod {n : ℕ} (S : Multiset (ZMod n)) (a m : ZMod n) :
    (S.map (· + a)).count m = S.count (m - a) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    simp [sub_eq_iff_eq_add]

/-- **Exact residue-count formula for $m \ne 0$ (`main.tex:151-154`)**: for $m \ne 0$, the number
$A_m$ of non-empty subset sums of `totalBlockMultiset n r t b ε` congruent to $m \pmod n$ is
$(2^{tr} - 1)/n + 1$ if $S^- = m$, and $(2^{tr} - 1)/n$ if $S^- \ne m$. -/
theorem zmodSubsetSumCount_totalBlockMultiset_of_ne_zero {n r t : ℕ} (hn : Odd n)
    (hr : (2 : ZMod n) ^ r = 1) {b : Fin t → ZMod n} (hb : ∀ i, IsUnit (b i))
    {ε : Fin t → Fin r → ℤ} (hε : ∀ i, IsSignedVec (ε i))
    {m : ZMod n} (hm : m ≠ 0) :
    zmodSubsetSumCount n (totalBlockMultiset n r t b ε) m =
      if totalNegSum n r t b ε = m then (2 ^ (t * r) - 1) / n + 1
      else (2 ^ (t * r) - 1) / n := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  have hcount := count_multisetSubsetSums_eq (totalBlockMultiset n r t b ε) m
  simp only [hm, ↓reduceIte, add_zero] at hcount
  rw [← hcount, multisetSubsetSums_totalBlockMultiset b hε, count_map_add_right_zmod,
    count_multisetSubsetSums_eq]
  have hU := isZModEquidistributed_unsignedBlockMultiset hn hr hb
  rw [zmodSubsetSumCount_eq_of_isZModEquidistributed hU, card_unsignedBlockMultiset]
  have hsub : (m - totalNegSum n r t b ε = 0) ↔ (totalNegSum n r t b ε = m) := by
    rw [sub_eq_zero, eq_comm]
  by_cases hS : totalNegSum n r t b ε = m
  · have h0 : m - totalNegSum n r t b ε = 0 := hsub.mpr hS
    simp [hS]
  · have h0 : m - totalNegSum n r t b ε ≠ 0 := fun h ↦ hS (hsub.mp h)
    simp [hS, h0]

/-- **Exact residue-count formula for $m = 0$ (`main.tex:156-159`)**: the number $A_0$ of non-empty
subset sums of `totalBlockMultiset n r t b ε` congruent to $0 \pmod n$ is $(2^{tr} - 1)/n$ if
$S^- = 0$, and $(2^{tr} - 1)/n - 1$ if $S^- \ne 0$. -/
theorem zmodSubsetSumCount_totalBlockMultiset_zero {n r t : ℕ} (hn : Odd n)
    (hr : (2 : ZMod n) ^ r = 1) {b : Fin t → ZMod n} (hb : ∀ i, IsUnit (b i))
    {ε : Fin t → Fin r → ℤ} (hε : ∀ i, IsSignedVec (ε i)) :
    zmodSubsetSumCount n (totalBlockMultiset n r t b ε) 0 =
      if totalNegSum n r t b ε = 0 then (2 ^ (t * r) - 1) / n
      else (2 ^ (t * r) - 1) / n - 1 := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  have hcount := count_multisetSubsetSums_eq (totalBlockMultiset n r t b ε) 0
  simp only [↓reduceIte] at hcount
  rw [multisetSubsetSums_totalBlockMultiset b hε, count_map_add_right_zmod,
    count_multisetSubsetSums_eq] at hcount
  have hU := isZModEquidistributed_unsignedBlockMultiset hn hr hb
  rw [zmodSubsetSumCount_eq_of_isZModEquidistributed hU, card_unsignedBlockMultiset] at hcount
  have hneg : ((0 : ZMod n) - totalNegSum n r t b ε = 0) ↔ (totalNegSum n r t b ε = 0) := by
    rw [zero_sub, neg_eq_zero]
  by_cases hS : totalNegSum n r t b ε = 0
  · have h0 : (0 : ZMod n) - totalNegSum n r t b ε = 0 := hneg.mpr hS
    simp only [h0, ↓reduceIte] at hcount
    simp only [hS, ↓reduceIte]
    omega
  · have h0 : (0 : ZMod n) - totalNegSum n r t b ε ≠ 0 := fun h ↦ hS (hneg.mp h)
    simp only [h0, ↓reduceIte, add_zero] at hcount
    simp only [hS, ↓reduceIte]
    omega

/-- **Remark 2 (`main.tex:164-166`)**: Without assuming $\sum_{a \in A} a \equiv 0 \pmod n$, all
residue classes $m \notin \{0, S^-\}$ occur $(2^{tr} - 1)/n$ times among the non-empty subset sums
of `totalBlockMultiset n r t b ε`, while the counts for $0$ and $S^-$ differ from
$(2^{tr} - 1)/n$ by at most $1$. -/
theorem remark_2_near_equidistribution {n r t : ℕ} (hn : Odd n)
    (hr : (2 : ZMod n) ^ r = 1) {b : Fin t → ZMod n} (hb : ∀ i, IsUnit (b i))
    {ε : Fin t → Fin r → ℤ} (hε : ∀ i, IsSignedVec (ε i)) :
    (∀ m : ZMod n, m ≠ 0 → m ≠ totalNegSum n r t b ε →
      zmodSubsetSumCount n (totalBlockMultiset n r t b ε) m = (2 ^ (t * r) - 1) / n) ∧
    (zmodSubsetSumCount n (totalBlockMultiset n r t b ε) (totalNegSum n r t b ε) =
      if totalNegSum n r t b ε = 0 then (2 ^ (t * r) - 1) / n
      else (2 ^ (t * r) - 1) / n + 1) ∧
    (zmodSubsetSumCount n (totalBlockMultiset n r t b ε) 0 =
      if totalNegSum n r t b ε = 0 then (2 ^ (t * r) - 1) / n
      else (2 ^ (t * r) - 1) / n - 1) := by
  refine ⟨?_, ?_, zmodSubsetSumCount_totalBlockMultiset_zero hn hr hb hε⟩
  · intro m hm0 hmS
    rw [zmodSubsetSumCount_totalBlockMultiset_of_ne_zero hn hr hb hε hm0]
    have hne : totalNegSum n r t b ε ≠ m := Ne.symm hmS
    simp [hne]
  · by_cases hS : totalNegSum n r t b ε = 0
    · rw [hS, zmodSubsetSumCount_totalBlockMultiset_zero hn hr hb hε]
      simp [hS]
    · rw [zmodSubsetSumCount_totalBlockMultiset_of_ne_zero hn hr hb hε hS]
      simp [hS]

/-- **Theorem 2.4 for `totalBlockMultiset` (`\label{pr}`, `main.tex:134-163`)**: When $n$ is odd,
$2^r \equiv 1 \pmod n$, each leader $b_i$ is a unit modulo $n$, and the total sum of
`totalBlockMultiset n r t b ε` is $0 \pmod n$, the non-empty subset sums of
`totalBlockMultiset n r t b ε` are equally distributed modulo $n$, with every residue class
appearing $(2^{tr} - 1)/n$ times. -/
theorem isZModEquidistributed_totalBlockMultiset {n r t : ℕ} (hn : Odd n)
    (hr : (2 : ZMod n) ^ r = 1) {b : Fin t → ZMod n} (hb : ∀ i, IsUnit (b i))
    {ε : Fin t → Fin r → ℤ} (hε : ∀ i, IsSignedVec (ε i))
    (hsum : (totalBlockMultiset n r t b ε).sum = 0) :
    IsZModEquidistributed n (totalBlockMultiset n r t b ε) ∧
    ∀ m : ZMod n,
      zmodSubsetSumCount n (totalBlockMultiset n r t b ε) m = (2 ^ (t * r) - 1) / n := by
  have hS : totalNegSum n r t b ε = 0 := totalNegSum_eq_zero_of_sum_eq_zero hn hr b hε hsum
  have hcount : ∀ m : ZMod n,
      zmodSubsetSumCount n (totalBlockMultiset n r t b ε) m = (2 ^ (t * r) - 1) / n := by
    intro m
    by_cases hm : m = 0
    · subst hm
      rw [zmodSubsetSumCount_totalBlockMultiset_zero hn hr hb hε]
      simp [hS]
    · rw [zmodSubsetSumCount_totalBlockMultiset_of_ne_zero hn hr hb hε hm, hS]
      simp [Ne.symm hm]
  refine ⟨?_, hcount⟩
  rw [isZModEquidistributed_iff]
  intro m₁ m₂
  rw [hcount m₁, hcount m₂]

private lemma finset_sum_multiset_eq_bind {ι α : Type*} (S : Finset ι) (B : ι → Multiset α) :
    (∑ i ∈ S, B i) = S.val.bind B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, Multiset.cons_bind, ih]

/-- **Theorem 2.4 (`\label{pr}`, `main.tex:134-163`)**: Let $n$ be odd and $2^r \equiv 1 \pmod n$.
If a multiset $A$ in $\mathbb{Z}_n$ decomposes as $A = \sum_{i=1}^t B_i$ where each block $B_i$
satisfies `IsSignedPowTwoMultiset n r (B i) (b i)` and $\sum_{a \in A} a = 0$ in $\mathbb{Z}_n$,
then the non-empty subset sums of $A$ are equally distributed modulo $n$, and every residue class
appears $(2^{|A|} - 1)/n$ times. -/
theorem theorem_2_4 {n r t : ℕ} (hn : Odd n) (hr : (2 : ZMod n) ^ r = 1)
    {A : Multiset (ZMod n)} {B : Fin t → Multiset (ZMod n)} {b : Fin t → ZMod n}
    (hA : A = ∑ i : Fin t, B i)
    (hB : ∀ i : Fin t, IsSignedPowTwoMultiset n r (B i) (b i))
    (hsum : A.sum = 0) :
    IsZModEquidistributed n A ∧
    ∀ m : ZMod n, zmodSubsetSumCount n A m = (2 ^ A.card - 1) / n := by
  have hB' : ∀ i : Fin t,
      IsUnit (b i) ∧ ∃ ε : Fin r → ℤ, IsSignedVec ε ∧ B i = signedPowTwoBlock n r (b i) ε :=
    fun i ↦ (isSignedPowTwoMultiset_iff n r (B i) (b i)).mp (hB i)
  have hb : ∀ i : Fin t, IsUnit (b i) := fun i ↦ (hB' i).1
  choose ε hε hB_eq using fun i : Fin t ↦ (hB' i).2
  have hA_eq : A = totalBlockMultiset n r t b ε := by
    rw [hA, totalBlockMultiset_def, finset_sum_multiset_eq_bind]
    exact Multiset.bind_congr fun i _ ↦ hB_eq i
  subst hA_eq
  obtain ⟨heq, hcount⟩ := isZModEquidistributed_totalBlockMultiset hn hr hb hε hsum
  refine ⟨heq, fun m ↦ ?_⟩
  rw [hcount m, card_totalBlockMultiset]

end Theorem2_4

/-! ### 2. Remark 1: Morrie's Law and Sine-Product Transposition -/

section Remark1

/-- **Morrie's Law, multiplicative form (`\label{eq:4}`, `main.tex:130`)**:
$2^k \sin a \prod_{j=0}^{k-1} \cos(2^j a) = \sin(2^k a)$. -/
theorem morrie_law_mul (k : ℕ) (a : ℝ) :
    (2 : ℝ) ^ k * Real.sin a * (∏ j ∈ Finset.range k, Real.cos ((2 : ℝ) ^ j * a)) =
      Real.sin ((2 : ℝ) ^ k * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    calc ((2 : ℝ) ^ k * 2) * Real.sin a *
            ((∏ j ∈ Finset.range k, Real.cos ((2 : ℝ) ^ j * a)) * Real.cos ((2 : ℝ) ^ k * a))
        = 2 * ((2 : ℝ) ^ k * Real.sin a * (∏ j ∈ Finset.range k, Real.cos ((2 : ℝ) ^ j * a))) *
            Real.cos ((2 : ℝ) ^ k * a) := by ring
      _ = 2 * Real.sin ((2 : ℝ) ^ k * a) * Real.cos ((2 : ℝ) ^ k * a) := by rw [ih]
      _ = Real.sin (2 * ((2 : ℝ) ^ k * a)) := (Real.sin_two_mul ((2 : ℝ) ^ k * a)).symm
      _ = Real.sin ((2 : ℝ) ^ k * 2 * a) := by ring_nf

/-- **Morrie's Law, quotient form (`\label{eq:4}`, `main.tex:130`)**:
$2^k \prod_{j=0}^{k-1} \cos(2^j a) = \frac{\sin(2^k a)}{\sin a}$ whenever $\sin a \ne 0$. -/
theorem morrie_law_div {k : ℕ} {a : ℝ} (ha : Real.sin a ≠ 0) :
    (2 : ℝ) ^ k * (∏ j ∈ Finset.range k, Real.cos ((2 : ℝ) ^ j * a)) =
      Real.sin ((2 : ℝ) ^ k * a) / Real.sin a := by
  rw [eq_div_iff ha, ← morrie_law_mul k a]
  ring

/-- For any positive integer $q$ and natural number $x$,
$|\sin(x \pi / q)| = \sin(\langle x \rangle \pi / q)$ (`main.tex:125, 131`). -/
theorem abs_sin_pi_mul_div_eq_sin_foldedResidue {q : ℕ} (hq : 0 < q) (x : ℕ) :
    |Real.sin ((x : ℝ) * Real.pi / (q : ℝ))| =
      Real.sin ((foldedResidue q x : ℝ) * Real.pi / (q : ℝ)) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let r := x % q
  have hr_lt : r < q := Nat.mod_lt x hq
  have hr_le : r ≤ q := le_of_lt hr_lt
  have hdiv : (x : ℝ) * Real.pi / (q : ℝ) =
      (r : ℝ) * Real.pi / (q : ℝ) + ((x / q : ℕ) : ℝ) * Real.pi := by
    have hx : (x : ℝ) = (r : ℝ) + (q : ℝ) * ((x / q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div x q).symm
    calc (x : ℝ) * Real.pi / (q : ℝ)
        = ((r : ℝ) + (q : ℝ) * ((x / q : ℕ) : ℝ)) * Real.pi / (q : ℝ) := by rw [hx]
      _ = (r : ℝ) * Real.pi / (q : ℝ) +
          (q : ℝ) * (((x / q : ℕ) : ℝ) * Real.pi) / (q : ℝ) := by ring
      _ = (r : ℝ) * Real.pi / (q : ℝ) + ((x / q : ℕ) : ℝ) * Real.pi := by
          rw [mul_div_cancel_left₀ _ hq_ne]
  have habs_mod :
      |Real.sin ((x : ℝ) * Real.pi / (q : ℝ))| =
        |Real.sin ((r : ℝ) * Real.pi / (q : ℝ))| := by
    rw [hdiv, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsin_nonneg : 0 ≤ Real.sin ((r : ℝ) * Real.pi / (q : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ hq_pos]
      nlinarith [Real.pi_pos, (Nat.cast_le.mpr hr_le : (r : ℝ) ≤ (q : ℝ))]
  rw [habs_mod, abs_of_nonneg hsin_nonneg, foldedResidue_def]
  change Real.sin ((r : ℝ) * Real.pi / (q : ℝ)) =
    Real.sin ((↑(min r (q - r)) : ℝ) * Real.pi / (q : ℝ))
  rcases min_cases r (q - r) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
  · rw [hmin, Nat.cast_sub hr_le]
    have hsub : ((q : ℝ) - (r : ℝ)) * Real.pi / (q : ℝ) =
        Real.pi - (r : ℝ) * Real.pi / (q : ℝ) := by
      calc ((q : ℝ) - (r : ℝ)) * Real.pi / (q : ℝ)
          = (q : ℝ) * Real.pi / (q : ℝ) - (r : ℝ) * Real.pi / (q : ℝ) := by ring
        _ = Real.pi - (r : ℝ) * Real.pi / (q : ℝ) := by
            rw [mul_div_cancel_left₀ _ hq_ne]
    rw [hsub, Real.sin_pi_sub]

/-- For $q > 0$ and $q \nmid x$, $\sin(\langle x \rangle \pi / q) > 0$ (`main.tex:126`). -/
theorem sin_foldedResidue_pos_of_not_dvd {q x : ℕ} (hq : 0 < q) (h : ¬ q ∣ x) :
    0 < Real.sin ((foldedResidue q x : ℝ) * Real.pi / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : 1 ≤ foldedResidue q x := foldedResidue_pos_of_not_dvd hq h
  have hlt : foldedResidue q x < q := by
    rw [foldedResidue_def]
    exact lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt x hq)
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hpos : (0 : ℝ) < (foldedResidue q x : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
    positivity
  · rw [div_lt_iff₀ hq_pos]
    have hlt' : (foldedResidue q x : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith [Real.pi_pos]

/-- **Equation to Equation (`main.tex:124-125, 131`)**:
if $\prod_{i=1}^k (2\sin(2\pi a_i / q)) = \pm \prod_{i=1}^k (2\sin(\pi a_i / q))$, then
$\prod_{i=1}^k (2\sin(\langle 2a_i \rangle \pi / q)) =
\prod_{i=1}^k (2\sin(\langle a_i \rangle \pi / q))$. -/
theorem prod_two_mul_sin_foldedResidue_eq {q k : ℕ} (hq : 0 < q) (a : Fin k → ℕ)
    (h : (∏ i : Fin k, (2 * Real.sin ((2 * a i : ℕ) * Real.pi / (q : ℝ)))) =
           ∏ i : Fin k, (2 * Real.sin ((a i : ℝ) * Real.pi / (q : ℝ))) ∨
         (∏ i : Fin k, (2 * Real.sin ((2 * a i : ℕ) * Real.pi / (q : ℝ)))) =
           -∏ i : Fin k, (2 * Real.sin ((a i : ℝ) * Real.pi / (q : ℝ)))) :
    (∏ i : Fin k, (2 * Real.sin ((foldedResidue q (2 * a i) : ℝ) * Real.pi / (q : ℝ)))) =
      ∏ i : Fin k, (2 * Real.sin ((foldedResidue q (a i) : ℝ) * Real.pi / (q : ℝ))) := by
  have habs :
      |∏ i : Fin k, (2 * Real.sin ((2 * a i : ℕ) * Real.pi / (q : ℝ)))| =
        |∏ i : Fin k, (2 * Real.sin ((a i : ℝ) * Real.pi / (q : ℝ)))| := by
    rcases h with h1 | h2
    · rw [h1]
    · rw [h2, abs_neg]
  have hrewrite : ∀ b : Fin k → ℕ,
      |∏ i : Fin k, (2 * Real.sin ((b i : ℝ) * Real.pi / (q : ℝ)))| =
        ∏ i : Fin k, (2 * Real.sin ((foldedResidue q (b i) : ℝ) * Real.pi / (q : ℝ))) := by
    intro b
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_sin_pi_mul_div_eq_sin_foldedResidue hq (b i)]
  rw [← hrewrite (fun i ↦ 2 * a i), ← hrewrite a, habs]

/-- **Equation to Equation (`main.tex:125`)**: taking logarithms
of Equation when no $a_i$ or $2a_i$ is divisible by $q$ yields equality of the
logarithmic sums. -/
theorem sum_log_two_mul_sin_foldedResidue_eq {q k : ℕ} (hq : 0 < q) (a : Fin k → ℕ)
    (ha : ∀ i : Fin k, ¬ q ∣ a i) (h2a : ∀ i : Fin k, ¬ q ∣ 2 * a i)
    (hprod :
      (∏ i : Fin k,
          (2 * Real.sin ((foldedResidue q (2 * a i) : ℝ) * Real.pi / (q : ℝ)))) =
        ∏ i : Fin k,
          (2 * Real.sin ((foldedResidue q (a i) : ℝ) * Real.pi / (q : ℝ)))) :
    (∑ i : Fin k,
        Real.log (2 * Real.sin ((foldedResidue q (2 * a i) : ℝ) * Real.pi / (q : ℝ)))) =
      ∑ i : Fin k,
        Real.log (2 * Real.sin ((foldedResidue q (a i) : ℝ) * Real.pi / (q : ℝ))) := by
  have hne1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      2 * Real.sin ((foldedResidue q (2 * a i) : ℝ) * Real.pi / (q : ℝ)) ≠ 0 := by
    intro i _
    exact (mul_pos (by norm_num) (sin_foldedResidue_pos_of_not_dvd hq (h2a i))).ne'
  have hne2 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      2 * Real.sin ((foldedResidue q (a i) : ℝ) * Real.pi / (q : ℝ)) ≠ 0 := by
    intro i _
    exact (mul_pos (by norm_num) (sin_foldedResidue_pos_of_not_dvd hq (ha i))).ne'
  rw [← Real.log_prod hne1, ← Real.log_prod hne2, hprod]

end Remark1

/-! ### 3. Theorem 2.3: Analytic Steps and Odd-Order Decomposition -/

section Theorem2_3

private lemma exp_two_pi_I_div_pow_eq_one {q : ℕ} (hq : 0 < q) :
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))) ^ q = 1 := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← Complex.exp_nat_mul]
  have hmul : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := mul_div_cancel₀ _ hq_ne
  rw [hmul, Complex.exp_two_pi_mul_I]

private lemma exp_two_pi_I_div_ne_one {q : ℕ} (hq : 3 ≤ q) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) ≠ 1 := by
  intro h1
  have him := congrArg Complex.im h1
  have hcast : 2 * (Real.pi : ℂ) * Complex.I / (q : ℂ) =
      (((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hcast, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (2 * Real.pi / (q : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hq_pos]
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith [Real.pi_pos]
  linarith

private lemma eval₂_subsetSumGeneratingPoly_exp (q : ℕ) (A : Multiset ℕ) :
    Polynomial.eval₂ (Int.castRingHom ℂ)
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)))
        (subsetSumGeneratingPoly A) =
      (A.map (fun a : ℕ ↦
        1 + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (q : ℂ)))).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [subsetSumGeneratingPoly_cons, Polynomial.eval₂_mul, ih, Multiset.map_cons,
      Multiset.prod_cons, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, ← Complex.exp_nat_mul]
    congr 2
    ring_nf

/-- **Root-of-unity evaluation (`main.tex:124`)**: if $q \ge 3$ and the non-empty subset sums of
$A$ are equally distributed modulo $q$, then evaluating $\prod_{a \in A} (1 + x^a)$ at
$\omega = e^{2\pi i / q}$ yields $\prod_{a \in A} (1 + e^{2\pi i a / q}) = 1$. -/
theorem prod_one_add_exp_eq_one_of_isEquidistributedMod {q : ℕ} (hq : 3 ≤ q) {A : Multiset ℕ}
    (hA : IsEquidistributedMod q A) :
    (A.map (fun a : ℕ ↦
      1 + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (q : ℂ)))).prod = 1 := by
  obtain ⟨R, _, hR⟩ := exists_poly_subsetSumGeneratingPoly_eq hq hA
  let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom ℂ) ω) hR
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_pow] at heval
  rw [exp_two_pi_I_div_pow_eq_one (by omega : 0 < q), sub_self, mul_zero, add_zero,
    eval₂_subsetSumGeneratingPoly_exp] at heval
  have hω_sub : ω - 1 ≠ 0 := sub_ne_zero.mpr (exp_two_pi_I_div_ne_one hq)
  exact mul_left_cancel₀ hω_sub (heval.trans (mul_one (ω - 1)).symm)

private lemma one_add_exp_two_mul_I (θ : ℝ) :
    1 + Complex.exp (2 * (θ : ℂ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have h2 : (2 : ℂ) * (θ : ℂ) * Complex.I = (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul, Real.sin_two_mul]
  push_cast
  ring

private lemma norm_one_add_exp_two_mul_I_mul_sin (θ : ℝ) :
    ‖1 + Complex.exp (2 * (θ : ℂ) * Complex.I)‖ * (2 * |Real.sin θ|) =
      2 * |Real.sin (2 * θ)| := by
  rw [one_add_exp_two_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.sin_two_mul]
  calc 2 * |Real.cos θ| * (2 * |Real.sin θ|)
      = 2 * (|(2 : ℝ)| * |Real.sin θ| * |Real.cos θ|) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
    _ = 2 * |2 * Real.sin θ * Real.cos θ| := by rw [← abs_mul, ← abs_mul]

/-- **Equation for an equidistributed multiset in $\mathbb{Z}_q$
(`main.tex:125`)**: if $q \ge 3$ and $A : \mathrm{Multiset}\,(\mathrm{ZMod}\,q)$ has non-empty
subset sums equally distributed modulo $q$, then
$\prod_{a \in A} 2\sin(\langle 2a \rangle \pi / q) =
\prod_{a \in A} 2\sin(\langle a \rangle \pi / q)$. -/
theorem prod_two_mul_sin_foldedResidue_two_mul_eq {q : ℕ} (hq : 3 ≤ q)
    {A : Multiset (ZMod q)} (hA : IsZModEquidistributed q A) :
    (A.map (fun a : ZMod q ↦
        2 * Real.sin ((foldedResidue q (2 * a.val) : ℝ) * Real.pi / (q : ℝ)))).prod =
      (A.map (fun a : ZMod q ↦
        2 * Real.sin ((foldedResidue q a.val : ℝ) * Real.pi / (q : ℝ)))).prod := by
  have : NeZero q := ⟨by omega⟩
  have hq_pos : 0 < q := by omega
  have hA' : IsEquidistributedMod q (A.map ZMod.val) :=
    (isEquidistributedMod_map_val_iff A).mpr hA
  have hprod1 := congrArg norm (prod_one_add_exp_eq_one_of_isEquidistributedMod hq hA')
  rw [norm_one, Multiset.norm_prod, Multiset.map_map, Multiset.map_map] at hprod1
  have hpoint : ∀ a : ZMod q,
      ‖1 + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ))‖ *
        (2 * Real.sin ((foldedResidue q a.val : ℝ) * Real.pi / (q : ℝ))) =
      2 * Real.sin ((foldedResidue q (2 * a.val) : ℝ) * Real.pi / (q : ℝ)) := by
    intro a
    let θ : ℝ := (a.val : ℝ) * Real.pi / (q : ℝ)
    have hexp :
        2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ) =
          2 * (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    have h2θ : 2 * θ = ((2 * a.val : ℕ) : ℝ) * Real.pi / (q : ℝ) := by
      simp only [θ]; push_cast; ring
    rw [hexp, ← abs_sin_pi_mul_div_eq_sin_foldedResidue hq_pos a.val,
      ← abs_sin_pi_mul_div_eq_sin_foldedResidue hq_pos (2 * a.val), ← h2θ]
    exact norm_one_add_exp_two_mul_I_mul_sin θ
  have hmul_prod : ∀ M : Multiset (ZMod q),
      (M.map (fun a : ZMod q ↦
          ‖1 + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ))‖)).prod *
        (M.map (fun a : ZMod q ↦
          2 * Real.sin ((foldedResidue q a.val : ℝ) * Real.pi / (q : ℝ)))).prod =
      (M.map (fun a : ZMod q ↦
          2 * Real.sin ((foldedResidue q (2 * a.val) : ℝ) * Real.pi / (q : ℝ)))).prod := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.prod_cons, Multiset.prod_cons, ← hpoint a, ← ih]
      ring
  have hfinal := hmul_prod A
  have h1 :
      (A.map (fun a : ZMod q ↦
        ‖1 + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ))‖)).prod = 1 :=
    hprod1
  rw [h1, one_mul] at hfinal
  exact hfinal.symm

private lemma prod_multiset_pos {M : Multiset ℝ} (h : ∀ x ∈ M, 0 < x) :
    0 < M.prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.prod_cons]
    exact mul_pos (h a (Multiset.mem_cons_self a M))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private lemma log_prod_multiset {M : Multiset ℝ} (h : ∀ x ∈ M, 0 < x) :
    Real.log M.prod = (M.map Real.log).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : 0 < a := h a (Multiset.mem_cons_self a M)
    have hM : ∀ x ∈ M, 0 < x := fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Real.log_mul ha.ne' (prod_multiset_pos hM).ne', ih hM]

private lemma not_dvd_val_of_isUnit {q : ℕ} (hq : 3 ≤ q) {a : ZMod q} (ha : IsUnit a) :
    ¬ q ∣ a.val := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  intro hdvd
  have h0 : a = 0 := by
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
    exact hdvd
  exact ha.ne_zero h0

private lemma not_dvd_two_mul_val_of_isUnit {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    {a : ZMod q} (ha : IsUnit a) :
    ¬ q ∣ 2 * a.val := by
  intro hdvd
  have hcop : Nat.Coprime q 2 := Nat.coprime_two_right.mpr hodd
  exact not_dvd_val_of_isUnit hq ha (hcop.dvd_of_dvd_mul_left hdvd)

/-- **Equation for an equidistributed multiset in $\mathbb{Z}_q^{\times}$
(`main.tex:125`)**: if $q \ge 3$ is odd, $A : \mathrm{Multiset}\,(\mathrm{ZMod}\,q)$ consists of
units, and $A$ has non-empty subset sums equally distributed modulo $q$, then
$\sum_{a \in A} \log(2\sin(\langle 2a \rangle \pi / q)) =
\sum_{a \in A} \log(2\sin(\langle a \rangle \pi / q))$. -/
theorem sum_log_sin_foldedResidue_two_mul_eq {q : ℕ} (hq : 3 ≤ q)
    {A : Multiset (ZMod q)} (hunits : ∀ a ∈ A, IsUnit a)
    (hA : IsZModEquidistributed q A) :
    (A.map (fun a : ZMod q ↦
        Real.log (2 * Real.sin ((foldedResidue q (2 * a.val) : ℝ) * Real.pi / (q : ℝ))))).sum =
      (A.map (fun a : ZMod q ↦
        Real.log (2 * Real.sin ((foldedResidue q a.val : ℝ) * Real.pi / (q : ℝ))))).sum := by
  by_cases hne : A = 0
  · subst hne; simp
  · have hodd : Odd q := odd_of_isZModEquidistributed hq hA hne
    have hq_pos : 0 < q := by omega
    have hpos1 : ∀ x ∈ A.map (fun a : ZMod q ↦
        2 * Real.sin ((foldedResidue q (2 * a.val) : ℝ) * Real.pi / (q : ℝ))), 0 < x := by
      intro x hx
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨a, haA, rfl⟩
      exact mul_pos (by norm_num)
        (sin_foldedResidue_pos_of_not_dvd hq_pos
          (not_dvd_two_mul_val_of_isUnit hq hodd (hunits a haA)))
    have hpos2 : ∀ x ∈ A.map (fun a : ZMod q ↦
        2 * Real.sin ((foldedResidue q a.val : ℝ) * Real.pi / (q : ℝ))), 0 < x := by
      intro x hx
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨a, haA, rfl⟩
      exact mul_pos (by norm_num)
        (sin_foldedResidue_pos_of_not_dvd hq_pos
          (not_dvd_val_of_isUnit hq (hunits a haA)))
    have hlog := congrArg Real.log (prod_two_mul_sin_foldedResidue_two_mul_eq hq hA)
    rw [log_prod_multiset hpos1, log_prod_multiset hpos2, Multiset.map_map,
      Multiset.map_map] at hlog
    exact hlog

private lemma sum_map_eq_sum_finset_count {α : Type*} [DecidableEq α]
    {S : Finset α} {M : Multiset α} (hM : ∀ x ∈ M, x ∈ S) (f : α → ℝ) :
    (M.map f).sum = ∑ x ∈ S, (M.count x : ℝ) * f x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have haS : a ∈ S := hM a (Multiset.mem_cons_self a M)
    have hMS : ∀ x ∈ M, x ∈ S := fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, ih hMS]
    have hsplit :
        ∑ x ∈ S, ((a ::ₘ M).count x : ℝ) * f x =
          ∑ x ∈ S, ((M.count x : ℝ) * f x + if x = a then f a else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxa : x = a
      · subst hxa; simp [add_mul, add_comm]
      · simp [Multiset.count_cons_of_ne hxa, hxa]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' S a]
    simp [haS, add_comm]

/-- If $f : \alpha \to \mathbb{R}$ is $\mathbb{Q}$-linearly independent on a finite set $S$
containing the supports of two multisets $M_1$ and $M_2$, then equality of sums
$\sum_{x \in M_1} f(x) = \sum_{x \in M_2} f(x)$ implies the multiset equality $M_1 = M_2$
(`main.tex:126`). -/
theorem multiset_eq_of_sum_map_eq_of_linearIndependent {α : Type*}
    {S : Finset α} {f : α → ℝ} (hli : LinearIndependent ℚ (fun x : S ↦ f x.1))
    {M₁ M₂ : Multiset α} (hM₁ : ∀ x ∈ M₁, x ∈ S) (hM₂ : ∀ x ∈ M₂, x ∈ S)
    (hsum : (M₁.map f).sum = (M₂.map f).sum) :
    M₁ = M₂ := by
  classical
  rw [sum_map_eq_sum_finset_count hM₁ f, sum_map_eq_sum_finset_count hM₂ f] at hsum
  have hsub : ∑ x ∈ S, ((M₁.count x : ℝ) - (M₂.count x : ℝ)) * f x = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hsum, sub_self]
  have hcoe :
      ∑ x : S, (((M₁.count x.1 : ℚ) - (M₂.count x.1 : ℚ)) • f x.1) = 0 := by
    rw [← Finset.sum_attach S (fun x ↦ ((M₁.count x : ℝ) - (M₂.count x : ℝ)) * f x)] at hsub
    convert hsub using 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Rat.smul_def]
    push_cast
    rfl
  have hzero := Fintype.linearIndependent_iff.mp hli
    (fun x : S ↦ (M₁.count x.1 : ℚ) - (M₂.count x.1 : ℚ)) hcoe
  refine Multiset.ext.mpr fun a ↦ ?_
  by_cases ha : a ∈ S
  · have hq := sub_eq_zero.mp (hzero ⟨a, ha⟩)
    exact_mod_cast hq
  · rw [Multiset.count_eq_zero.mpr (fun h ↦ ha (hM₁ a h)),
      Multiset.count_eq_zero.mpr (fun h ↦ ha (hM₂ a h))]

/-- **Reduction from $\mathbb{Q}$-linear independence of $\{\log(2\sin(b\pi/q))\}$ to folded-residue
multiset invariance (`main.tex:126-127`)**: if the values $\log(2\sin(b\pi/q))$ are
$\mathbb{Q}$-linearly independent on a finite set $S$ containing all folded residues
$\langle a \rangle$ and $\langle 2a \rangle$ ($a \in A$), then the multiset of folded residues of
$2A$ equals the multiset of folded residues of $A$. -/
theorem map_foldedResidue_two_mul_eq_of_linearIndependent {q : ℕ} (hq : 3 ≤ q)
    {A : Multiset (ZMod q)} (hunits : ∀ a ∈ A, IsUnit a)
    (hA : IsZModEquidistributed q A) {S : Finset ℕ}
    (hS₁ : ∀ a ∈ A, foldedResidue q (2 * a.val) ∈ S)
    (hS₂ : ∀ a ∈ A, foldedResidue q a.val ∈ S)
    (hli : LinearIndependent ℚ
      (fun b : S ↦ Real.log (2 * Real.sin ((b.1 : ℝ) * Real.pi / (q : ℝ))))) :
    A.map (fun a : ZMod q ↦ foldedResidue q (2 * a.val)) =
      A.map (fun a : ZMod q ↦ foldedResidue q a.val) := by
  let f : ℕ → ℝ := fun b ↦ Real.log (2 * Real.sin ((b : ℝ) * Real.pi / (q : ℝ)))
  have hM₁ : ∀ x ∈ A.map (fun a : ZMod q ↦ foldedResidue q (2 * a.val)), x ∈ S := by
    intro x hx; rw [Multiset.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩; exact hS₁ a ha
  have hM₂ : ∀ x ∈ A.map (fun a : ZMod q ↦ foldedResidue q a.val), x ∈ S := by
    intro x hx; rw [Multiset.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩; exact hS₂ a ha
  have hsum :
      ((A.map (fun a : ZMod q ↦ foldedResidue q (2 * a.val))).map f).sum =
        ((A.map (fun a : ZMod q ↦ foldedResidue q a.val)).map f).sum := by
    rw [Multiset.map_map, Multiset.map_map]
    exact sum_log_sin_foldedResidue_two_mul_eq hq hunits hA
  exact multiset_eq_of_sum_map_eq_of_linearIndependent hli hM₁ hM₂ hsum

private lemma foldedResidue_two_mul_val_eq {q : ℕ} (hq : 0 < q) (x : ZMod q) :
    foldedResidue q (2 * x.val) = foldedResidue q ((2 * x).val) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [foldedResidue_eq_iff_modEq_or_neg hq]
  left
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private lemma foldedResidue_signed_val_eq {q : ℕ} (hq : 0 < q) (x : ZMod q)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    foldedResidue q (((s : ZMod q) * x).val) = foldedResidue q x.val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [foldedResidue_eq_iff_modEq_or_neg hq]
  rcases hs with rfl | rfl
  · left; simp
  · right; simp

private lemma two_pow_ne_neg_two_pow_of_odd_orderOfTwoMod {q : ℕ} (hq : 3 ≤ q)
    (hodd_r : Odd (orderOfTwoMod q)) (i : ℕ) (j : Fin (orderOfTwoMod q)) :
    (2 : ZMod q) ^ i ≠ -((2 : ZMod q) ^ (j : ℕ)) := by
  intro hEq
  let r := orderOfTwoMod q
  have hj_le : (j : ℕ) ≤ r := le_of_lt j.isLt
  have hmul := congrArg (· * (2 : ZMod q) ^ (r - (j : ℕ))) hEq
  rw [← pow_add, neg_mul, ← pow_add, Nat.add_sub_of_le hj_le,
    two_pow_orderOfTwoMod_eq_one] at hmul
  let d := i + (r - (j : ℕ))
  have hd : (2 : ZMod q) ^ d = -1 := hmul
  have hd2 : (2 : ZMod q) ^ (2 * d) = 1 := by
    rw [mul_comm 2 d, pow_mul, hd, neg_one_sq]
  have hdvd2 : r ∣ 2 * d := orderOfTwoMod_dvd_iff.mpr hd2
  have hcop : Nat.Coprime r 2 := Nat.coprime_two_right.mpr hodd_r
  have hd1 : (2 : ZMod q) ^ d = 1 :=
    orderOfTwoMod_dvd_iff.mp (hcop.dvd_of_dvd_mul_left hdvd2)
  have h1_neg1 : (1 : ZMod q) = -1 := hd1.symm.trans hd
  have h2_zero : ((2 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_two, ← one_add_one_eq_two, ← sub_eq_zero_of_eq h1_neg1]
    ring
  have hdvd_q : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2_zero
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd_q
  omega

/-- When the multiplicative order $r$ of $2 \pmod q$ is odd ($q \ge 3$) and
$b \in \mathbb{Z}_q^{\times}$, the $r$ folded residues $\langle b \cdot 2^j \rangle$ ($0 \le j < r$)
are pairwise distinct (`main.tex:171`). -/
theorem foldedResidue_mul_two_pow_injective_of_odd_orderOfTwoMod {q : ℕ} (hq : 3 ≤ q)
    (hodd_r : Odd (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b) :
    Function.Injective
      (fun j : Fin (orderOfTwoMod q) ↦ foldedResidue q ((b * (2 : ZMod q) ^ (j : ℕ)).val)) := by
  have : NeZero q := ⟨by omega⟩
  intro i j hij
  rw [foldedResidue_eq_iff_modEq_or_neg (by omega : 0 < q), ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val] at hij
  rcases hij with hpos | hneg
  · have hpow : (2 : ZMod q) ^ (i : ℕ) = (2 : ZMod q) ^ (j : ℕ) := hb.mul_left_cancel hpos
    have hi : (i : ℕ) < orderOf (2 : ZMod q) := by
      rw [← orderOfTwoMod_def]; exact i.isLt
    have hj : (j : ℕ) < orderOf (2 : ZMod q) := by
      rw [← orderOfTwoMod_def]; exact j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj hpow)
  · rw [← mul_neg] at hneg
    have hpow : (2 : ZMod q) ^ (i : ℕ) = -((2 : ZMod q) ^ (j : ℕ)) := hb.mul_left_cancel hneg
    exact False.elim (two_pow_ne_neg_two_pow_of_odd_orderOfTwoMod hq hodd_r (i : ℕ) j hpow)

private lemma mem_map_foldedResidue_mul_two_pow {q : ℕ} (hq : 3 ≤ q)
    {A : Multiset (ZMod q)}
    (hinv : A.map (fun a : ZMod q ↦ foldedResidue q (2 * a.val)) =
      A.map (fun a : ZMod q ↦ foldedResidue q a.val))
    {b : ZMod q} (hbA : b ∈ A) (j : ℕ) :
    foldedResidue q ((b * (2 : ZMod q) ^ j).val) ∈
      A.map (fun a : ZMod q ↦ foldedResidue q a.val) := by
  have : NeZero q := ⟨by omega⟩
  have hq_pos : 0 < q := by omega
  induction j with
  | zero =>
    rw [pow_zero, mul_one, Multiset.mem_map]
    exact ⟨b, hbA, rfl⟩
  | succ j ih =>
    rw [Multiset.mem_map] at ih
    rcases ih with ⟨x, hxA, hxf⟩
    rw [foldedResidue_eq_iff_modEq_or_neg hq_pos, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at hxf
    have h2x : foldedResidue q (2 * x.val) =
        foldedResidue q ((b * (2 : ZMod q) ^ (j + 1)).val) := by
      rw [foldedResidue_two_mul_val_eq hq_pos x,
        foldedResidue_eq_iff_modEq_or_neg hq_pos, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      rcases hxf with h1 | h2
      · left; rw [h1, pow_succ]; ring
      · right; rw [h2, pow_succ]; ring
    rw [← h2x, ← hinv, Multiset.mem_map]
    exact ⟨x, hxA, rfl⟩

private lemma exists_sign_mem_of_mem_map_foldedResidue {q : ℕ} (hq : 3 ≤ q)
    {A : Multiset (ZMod q)} {y : ZMod q}
    (hy : foldedResidue q y.val ∈ A.map (fun a : ZMod q ↦ foldedResidue q a.val)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ y * (s : ZMod q) ∈ A := by
  have : NeZero q := ⟨by omega⟩
  rw [Multiset.mem_map] at hy
  rcases hy with ⟨a, haA, haf⟩
  rw [foldedResidue_eq_iff_modEq_or_neg (by omega : 0 < q), ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val] at haf
  rcases haf with rfl | rfl
  · exact ⟨1, Or.inl rfl, by simpa using haA⟩
  · exact ⟨-1, Or.inr rfl, by simpa using haA⟩

private lemma map_foldedResidue_signedPowTwoBlock {q : ℕ} (hq : 3 ≤ q)
    (b : ZMod q) {ε : Fin (orderOfTwoMod q) → ℤ} (hε : IsSignedVec ε) :
    (signedPowTwoBlock q (orderOfTwoMod q) b ε).map
        (fun a : ZMod q ↦ foldedResidue q a.val) =
      (Finset.univ : Finset (Fin (orderOfTwoMod q))).val.map
        (fun j : Fin (orderOfTwoMod q) ↦
          foldedResidue q ((b * (2 : ZMod q) ^ (j : ℕ)).val)) := by
  rw [signedPowTwoBlock_def, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply]
  have hcomm : b * (ε j : ZMod q) * (2 : ZMod q) ^ (j : ℕ) =
      (ε j : ZMod q) * (b * (2 : ZMod q) ^ (j : ℕ)) := by ring
  rw [hcomm, foldedResidue_signed_val_eq (by omega : 0 < q) _ ((isSignedVec_iff ε).mp hε j)]

private lemma map_foldedResidue_two_mul_signedPowTwoBlock {q : ℕ} (hq : 3 ≤ q)
    (hodd_q : Odd q) (b : ZMod q) {ε : Fin (orderOfTwoMod q) → ℤ} (hε : IsSignedVec ε) :
    (signedPowTwoBlock q (orderOfTwoMod q) b ε).map
        (fun a : ZMod q ↦ foldedResidue q (2 * a.val)) =
      (signedPowTwoBlock q (orderOfTwoMod q) b ε).map
        (fun a : ZMod q ↦ foldedResidue q a.val) := by
  let r := orderOfTwoMod q
  have hr : 0 < r := orderOfTwoMod_pos hodd_q
  rw [map_foldedResidue_signedPowTwoBlock hq b hε, signedPowTwoBlock_def, Multiset.map_map]
  have hpoint :
      (Finset.univ : Finset (Fin r)).val.map
          ((fun a : ZMod q ↦ foldedResidue q (2 * a.val)) ∘
            fun j : Fin r ↦ b * (ε j : ZMod q) * (2 : ZMod q) ^ (j : ℕ)) =
        (Finset.univ : Finset (Fin r)).val.map
          (fun j : Fin r ↦
            foldedResidue q ((b * (2 : ZMod q) ^ (((j : ℕ) + 1) % r)).val)) := by
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply]
    rw [foldedResidue_two_mul_val_eq (by omega : 0 < q)]
    have hmul :
        (2 : ZMod q) * (b * (ε j : ZMod q) * (2 : ZMod q) ^ (j : ℕ)) =
          (ε j : ZMod q) * (b * (2 : ZMod q) ^ (((j : ℕ) + 1) % r)) := by
      have hpow : (2 : ZMod q) ^ ((j : ℕ) + 1) =
          (2 : ZMod q) ^ (((j : ℕ) + 1) % r) := by
        conv_lhs => rw [← Nat.mod_add_div ((j : ℕ) + 1) r]
        rw [pow_add, pow_mul, two_pow_orderOfTwoMod_eq_one, one_pow, mul_one]
      calc (2 : ZMod q) * (b * (ε j : ZMod q) * (2 : ZMod q) ^ (j : ℕ))
          = (ε j : ZMod q) * (b * (2 : ZMod q) ^ ((j : ℕ) + 1)) := by
              rw [pow_succ]; ring
        _ = (ε j : ZMod q) * (b * (2 : ZMod q) ^ (((j : ℕ) + 1) % r)) := by rw [hpow]
    rw [hmul, foldedResidue_signed_val_eq (by omega : 0 < q) _ ((isSignedVec_iff ε).mp hε j)]
  rw [hpoint]
  let σ : Fin r → Fin r := fun j ↦ ⟨((j : ℕ) + 1) % r, Nat.mod_lt _ hr⟩
  have hσ_inj : Function.Injective σ := by
    intro j₁ j₂ h
    have hval := congrArg Fin.val h
    dsimp [σ] at hval
    have hj₁ := j₁.isLt
    have hj₂ := j₂.isLt
    by_cases h1 : (j₁ : ℕ) + 1 = r <;> by_cases h2 : (j₂ : ℕ) + 1 = r
    · exact Fin.ext (by omega)
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega : (j₂ : ℕ) + 1 < r)] at hval; omega
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega : (j₁ : ℕ) + 1 < r)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega : (j₁ : ℕ) + 1 < r),
        Nat.mod_eq_of_lt (by omega : (j₂ : ℕ) + 1 < r)] at hval
      exact Fin.ext (by omega)
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  have huniv_map : (Finset.univ : Finset (Fin r)).val.map σ =
      (Finset.univ : Finset (Fin r)).val := by
    refine Multiset.ext.mpr fun k ↦ ?_
    obtain ⟨j, rfl⟩ := hσ_surj k
    rw [Multiset.count_map_eq_count' σ _ (fun _ _ h ↦ hσ_inj h),
      Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin r)).nodup (Finset.mem_univ j),
      Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin r)).nodup (Finset.mem_univ (σ j))]
  have hcomp :
      (Finset.univ : Finset (Fin r)).val.map
          (fun j : Fin r ↦ foldedResidue q ((b * (2 : ZMod q) ^ (((j : ℕ) + 1) % r)).val)) =
        ((Finset.univ : Finset (Fin r)).val.map σ).map
          (fun k : Fin r ↦ foldedResidue q ((b * (2 : ZMod q) ^ (k : ℕ)).val)) := by
    rw [Multiset.map_map]; rfl
  rw [hcomp, huniv_map]

private lemma exists_signedPowTwoBlock_le_of_odd_orderOfTwoMod {q : ℕ} (hq : 3 ≤ q)
    (hodd_r : Odd (orderOfTwoMod q)) {A : Multiset (ZMod q)}
    (hinv : A.map (fun a : ZMod q ↦ foldedResidue q (2 * a.val)) =
      A.map (fun a : ZMod q ↦ foldedResidue q a.val))
    {b : ZMod q} (hbA : b ∈ A) (hb : IsUnit b) :
    ∃ ε : Fin (orderOfTwoMod q) → ℤ,
      IsSignedVec ε ∧ signedPowTwoBlock q (orderOfTwoMod q) b ε ≤ A := by
  let r := orderOfTwoMod q
  have hex : ∀ j : Fin r, ∃ s : ℤ,
      (s = 1 ∨ s = -1) ∧ b * (s : ZMod q) * (2 : ZMod q) ^ (j : ℕ) ∈ A := by
    intro j
    obtain ⟨s, hs, hmem⟩ := exists_sign_mem_of_mem_map_foldedResidue hq
      (mem_map_foldedResidue_mul_two_pow hq hinv hbA (j : ℕ))
    refine ⟨s, hs, ?_⟩
    have hcomm : b * (s : ZMod q) * (2 : ZMod q) ^ (j : ℕ) =
        b * (2 : ZMod q) ^ (j : ℕ) * (s : ZMod q) := by ring
    rw [hcomm]
    exact hmem
  choose ε hε hmem using hex
  have hε_vec : IsSignedVec ε := (isSignedVec_iff ε).mpr hε
  refine ⟨ε, hε_vec, ?_⟩
  have hnodup_map :
      ((signedPowTwoBlock q r b ε).map
        (fun a : ZMod q ↦ foldedResidue q a.val)).Nodup := by
    rw [map_foldedResidue_signedPowTwoBlock hq b hε_vec]
    exact (Finset.univ : Finset (Fin r)).nodup.map
      (foldedResidue_mul_two_pow_injective_of_odd_orderOfTwoMod hq hodd_r hb)
  have hnodup : (signedPowTwoBlock q r b ε).Nodup :=
    Multiset.Nodup.of_map _ hnodup_map
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ signedPowTwoBlock q r b ε
  · rw [Multiset.count_eq_one_of_mem hnodup hx]
    rw [signedPowTwoBlock_def, Multiset.mem_map] at hx
    rcases hx with ⟨j, _, rfl⟩
    exact Multiset.count_pos.mpr (hmem j)
  · rw [Multiset.count_eq_zero.mpr hx]
    exact Nat.zero_le _

/-- **Odd-order signed geometric-progression decomposition (`main.tex:126`)**: if $q \ge 3$ is odd,
the multiplicative order $r = \mathrm{orderOfTwoMod}\,q$ of $2 \pmod q$ is odd,
$A : \mathrm{Multiset}\,(\mathrm{ZMod}\,q)$ consists of units, and the folded-residue multiset is
invariant under multiplication by $2$ ($\langle 2A \rangle = \langle A \rangle$), then $A$
decomposes into $t = |A|/r$ signed blocks $B_1, \dots, B_t$ of size $r$ with ratio $\pm 2$. -/
theorem exists_signedPowTwoMultiset_decomposition_of_odd_orderOfTwoMod {q : ℕ} (hq : 3 ≤ q)
    (hodd_q : Odd q) (hodd_r : Odd (orderOfTwoMod q))
    {A : Multiset (ZMod q)} (hunits : ∀ a ∈ A, IsUnit a)
    (hinv : A.map (fun a : ZMod q ↦ foldedResidue q (2 * a.val)) =
      A.map (fun a : ZMod q ↦ foldedResidue q a.val)) :
    ∃ (t : ℕ) (B : Fin t → Multiset (ZMod q)) (b : Fin t → ZMod q),
      A = ∑ i : Fin t, B i ∧
      ∀ i : Fin t, IsSignedPowTwoMultiset q (orderOfTwoMod q) (B i) (b i) := by
  suffices h : ∀ c : ℕ, ∀ A : Multiset (ZMod q), A.card = c →
      (∀ a ∈ A, IsUnit a) →
      A.map (fun a : ZMod q ↦ foldedResidue q (2 * a.val)) =
        A.map (fun a : ZMod q ↦ foldedResidue q a.val) →
      ∃ (t : ℕ) (B : Fin t → Multiset (ZMod q)) (b : Fin t → ZMod q),
        A = ∑ i : Fin t, B i ∧
        ∀ i : Fin t, IsSignedPowTwoMultiset q (orderOfTwoMod q) (B i) (b i) by
    exact h A.card A rfl hunits hinv
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro A hcard hunits hinv
    by_cases hEmpty : A = 0
    · subst hEmpty
      exact ⟨0, Fin.elim0, Fin.elim0, by simp, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨b₀, hb₀A⟩ := Multiset.exists_mem_of_ne_zero hEmpty
      have hb₀ : IsUnit b₀ := hunits b₀ hb₀A
      obtain ⟨ε₀, hε₀, hle⟩ :=
        exists_signedPowTwoBlock_le_of_odd_orderOfTwoMod hq hodd_r hinv hb₀A hb₀
      let B₀ := signedPowTwoBlock q (orderOfTwoMod q) b₀ ε₀
      let A' := A - B₀
      have hsplit : A = A' + B₀ := (Multiset.sub_add_cancel hle).symm
      have hB₀_card : B₀.card = orderOfTwoMod q :=
        card_signedPowTwoBlock q (orderOfTwoMod q) b₀ ε₀
      have hr_pos : 0 < orderOfTwoMod q := orderOfTwoMod_pos hodd_q
      have hA'_lt : A'.card < c := by
        have hsum_card : c = A'.card + orderOfTwoMod q := by
          rw [← hcard, hsplit, Multiset.card_add, hB₀_card]
        omega
      have hA'_units : ∀ a ∈ A', IsUnit a :=
        fun a ha ↦ hunits a (Multiset.mem_of_le (Multiset.sub_le_self A B₀) ha)
      have hA'_inv :
          A'.map (fun a : ZMod q ↦ foldedResidue q (2 * a.val)) =
            A'.map (fun a : ZMod q ↦ foldedResidue q a.val) := by
        have hB₀_inv :
            B₀.map (fun a : ZMod q ↦ foldedResidue q (2 * a.val)) =
              B₀.map (fun a : ZMod q ↦ foldedResidue q a.val) :=
          map_foldedResidue_two_mul_signedPowTwoBlock hq hodd_q b₀ hε₀
        rw [hsplit, Multiset.map_add, Multiset.map_add, hB₀_inv] at hinv
        exact Multiset.add_left_inj.mp hinv
      obtain ⟨t, B, b, hA'_eq, hB⟩ := ih A'.card hA'_lt A' rfl hA'_units hA'_inv
      refine ⟨t + 1, Fin.snoc B B₀, Fin.snoc b b₀, ?_, ?_⟩
      · rw [Fin.sum_univ_castSucc, hsplit, hA'_eq]
        simp
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last, Fin.snoc_last, isSignedPowTwoMultiset_iff]
          exact ⟨hb₀, ε₀, hε₀, rfl⟩
        · intro j
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hB j

/-! ### 4. Public Disproof of Literal Theorem 2.3 at $q = 17$ ($r = 8$ Even) -/

/-- The explicit $8$-element counterexample set
$A = \{16, 2, 13, 9, 3, 6, 12, 7\} \subseteq \mathbb{Z}_{17}^{\times}$ at the odd prime $q = 17$,
constructed as the disjoint union of two $4$-element signed half-orbits $\{16, 2, 13, 9\}$ (from
the quadratic residue class $\langle 2 \rangle \bmod 17$) and $\{3, 6, 12, 7\}$ (from the
non-residue coset $3 \langle 2 \rangle \bmod 17$). -/
def counterexampleSetQ17 : Finset (ZMod 17) :=
  {16, 2, 13, 9, 3, 6, 12, 7}

lemma counterexampleSetQ17_def :
    counterexampleSetQ17 = ({16, 2, 13, 9, 3, 6, 12, 7} : Finset (ZMod 17)) := by rfl

@[simp, grind =]
theorem card_counterexampleSetQ17 :
    counterexampleSetQ17.card = 8 := by decide

theorem orderOfTwoMod_17 :
    orderOfTwoMod 17 = 8 := by
  rw [orderOfTwoMod_def]
  exact (orderOf_eq_iff (by decide : 0 < 8)).mpr (by decide)

private lemma prime_17 : Nat.Prime 17 := by decide

private lemma isPrimePow_17 : IsPrimePow 17 := prime_17.isPrimePow

private lemma odd_17 : Odd 17 := ⟨8, rfl⟩

theorem counterexampleSetQ17_subset_units :
    counterexampleSetQ17 ⊆ zmodUnitsFinset 17 := by
  intro x hx
  rw [mem_zmodUnitsFinset_iff, isUnit_iff_exists_inv]
  rw [counterexampleSetQ17_def] at hx
  revert hx
  revert x
  decide

private lemma counterexampleSetQ17_val_split :
    counterexampleSetQ17.val =
      (([16, 2, 13, 9] : List (ZMod 17)) : Multiset (ZMod 17)) +
      (([3, 6, 12, 7] : List (ZMod 17)) : Multiset (ZMod 17)) := by
  rw [counterexampleSetQ17_def]
  decide

theorem zmodSubsetSumCount_counterexampleSetQ17 (m : ZMod 17) :
    zmodSubsetSumCount 17 counterexampleSetQ17.val m = 15 := by
  rw [counterexampleSetQ17_val_split, zmodSubsetSumCount_add]
  simp only [zmodSubsetSumCount_def, nonemptyMultisetSubsetSums_def, multisetSubsetSums_def]
  revert m
  decide

/-- The non-empty subset sums of `counterexampleSetQ17` are equally distributed modulo $17$, with
every residue class in `ZMod 17` appearing $15 = (2^8 - 1)/17$ times. -/
theorem isFinsetEquidistributedMod_counterexampleSetQ17 :
    IsFinsetEquidistributedMod 17 counterexampleSetQ17 := by
  rw [isFinsetEquidistributedMod_iff, isZModEquidistributed_iff]
  intro m₁ m₂
  rw [zmodSubsetSumCount_counterexampleSetQ17 m₁,
    zmodSubsetSumCount_counterexampleSetQ17 m₂]

private lemma pow_eight_eq_of_mem_signedPowTwoBlock_17 {b x : ZMod 17} {ε : Fin 8 → ℤ}
    (hε : IsSignedVec ε) (hx : x ∈ signedPowTwoBlock 17 8 b ε) :
    x ^ 8 = b ^ 8 := by
  rw [signedPowTwoBlock_def, Multiset.mem_map] at hx
  rcases hx with ⟨j, _, rfl⟩
  rw [mul_pow, mul_pow, pow_right_comm ((2 : ZMod 17)) (j : ℕ) 8]
  have h2 : ((2 : ZMod 17) ^ 8) = 1 := by decide
  have hs : (ε j : ZMod 17) ^ 8 = 1 := by
    rcases (isSignedVec_iff ε).mp hε j with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; decide
  rw [h2, hs, one_pow, mul_one, mul_one]

/-- No single signed geometric progression block of length $r = 8$ in $\mathbb{Z}_{17}^{\times}$
with ratio $\pm 2$ equals `counterexampleSetQ17`. -/
theorem not_isSignedPowTwoFinset_counterexampleSetQ17 (b : ZMod 17) :
    ¬ IsSignedPowTwoFinset 17 (orderOfTwoMod 17) counterexampleSetQ17 b := by
  rw [orderOfTwoMod_17, isSignedPowTwoFinset_iff, isSignedPowTwoMultiset_iff]
  rintro ⟨_, ε, hε, hEq⟩
  have h2_mem : (2 : ZMod 17) ∈ signedPowTwoBlock 17 8 b ε := by
    rw [← hEq, counterexampleSetQ17_def]; decide
  have h3_mem : (3 : ZMod 17) ∈ signedPowTwoBlock 17 8 b ε := by
    rw [← hEq, counterexampleSetQ17_def]; decide
  have h2_pow := pow_eight_eq_of_mem_signedPowTwoBlock_17 hε h2_mem
  have h3_pow := pow_eight_eq_of_mem_signedPowTwoBlock_17 hε h3_mem
  have h23 : (2 : ZMod 17) ^ 8 = (3 : ZMod 17) ^ 8 := h2_pow.trans h3_pow.symm
  revert h23
  decide

/-- `counterexampleSetQ17` cannot be decomposed into a sum of signed $\pm 2^{j-1}$ blocks of length
$r = \mathrm{orderOfTwoMod}\,17 = 8$. -/
theorem not_exists_signedPowTwoMultiset_decomposition_counterexampleSetQ17 :
    ¬ ∃ (t : ℕ) (B : Fin t → Multiset (ZMod 17)) (b : Fin t → ZMod 17),
        counterexampleSetQ17.val = ∑ i : Fin t, B i ∧
        ∀ i : Fin t, IsSignedPowTwoMultiset 17 (orderOfTwoMod 17) (B i) (b i) := by
  rintro ⟨t, B, b, hEq, hB⟩
  have hcard := congrArg Multiset.card hEq
  have hcard_lhs : counterexampleSetQ17.val.card = 8 := card_counterexampleSetQ17
  have hcard_rhs : (∑ i : Fin t, B i).card = t * 8 := by
    rw [finset_sum_multiset_eq_bind, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
    simp [(hB _).card_eq, orderOfTwoMod_17]
  have ht1 : t = 1 := by omega
  subst ht1
  have hB0 : counterexampleSetQ17.val = B 0 := by simpa using hEq
  have hB0_finset : IsSignedPowTwoFinset 17 (orderOfTwoMod 17) counterexampleSetQ17 (b 0) := by
    rw [isSignedPowTwoFinset_iff, hB0]
    exact hB 0
  exact not_isSignedPowTwoFinset_counterexampleSetQ17 (b 0) hB0_finset

/-- **Combined counterexample theorem at $q = 17$ (`main.tex:116-129`)**: $q = 17$ is an odd prime
power ($17 \ge 3$, $r = \mathrm{orderOfTwoMod}\,17 = 8$), and `counterexampleSetQ17` is an
$8$-element subset of $\mathbb{Z}_{17}^{\times}$ whose non-empty subset sums are equally distributed
modulo $17$, yet `counterexampleSetQ17` does not decompose into $r$-element signed geometric
progression blocks $\{b_i \cdot (\pm 2^{j-1}) : 1 \le j \le r\}$. -/
theorem counterexample_theorem_2_3_q17 :
    3 ≤ 17 ∧ Odd 17 ∧ IsPrimePow 17 ∧
    counterexampleSetQ17 ⊆ zmodUnitsFinset 17 ∧
    counterexampleSetQ17.card = orderOfTwoMod 17 ∧
    IsFinsetEquidistributedMod 17 counterexampleSetQ17 ∧
    ¬ ∃ (t : ℕ) (B : Fin t → Multiset (ZMod 17)) (b : Fin t → ZMod 17),
        counterexampleSetQ17.val = ∑ i : Fin t, B i ∧
        ∀ i : Fin t, IsSignedPowTwoMultiset 17 (orderOfTwoMod 17) (B i) (b i) :=
  ⟨by decide, odd_17, isPrimePow_17, counterexampleSetQ17_subset_units,
   card_counterexampleSetQ17.trans orderOfTwoMod_17.symm,
   isFinsetEquidistributedMod_counterexampleSetQ17,
   not_exists_signedPowTwoMultiset_decomposition_counterexampleSetQ17⟩

/-- **Public standard-Lean-axioms disproof of literal Theorem 2.3 (`\label{mtheor}`,
`main.tex:116-122`)**: the universal claim that for every odd prime power $q \ge 3$ and every
multiset $A$ of units in $\mathbb{Z}_q^{\times}$ with equally distributed non-empty subset sums, $A$
decomposes into $r$-element blocks of the form $\{b_i \cdot (\pm 2^{j-1}) : 1 \le j \le r\}$
($r = \mathrm{orderOfTwoMod}\,q$) is false (refuted at $q = 17$, $r = 8$). -/
theorem not_theorem_2_3_literal :
    ¬ (∀ (q : ℕ), 3 ≤ q → Odd q → IsPrimePow q →
        ∀ (A : Multiset (ZMod q)), (∀ a ∈ A, IsUnit a) →
          IsZModEquidistributed q A →
          ∃ (t : ℕ) (B : Fin t → Multiset (ZMod q)) (b : Fin t → ZMod q),
            A = ∑ i : Fin t, B i ∧
            ∀ i : Fin t, IsSignedPowTwoMultiset q (orderOfTwoMod q) (B i) (b i)) := by
  intro hAll
  have hunits : ∀ a ∈ counterexampleSetQ17.val, IsUnit a := by
    intro a ha
    exact mem_zmodUnitsFinset_iff.mp (counterexampleSetQ17_subset_units ha)
  have heq : IsZModEquidistributed 17 counterexampleSetQ17.val :=
    (isFinsetEquidistributedMod_iff 17 counterexampleSetQ17).mp
      isFinsetEquidistributedMod_counterexampleSetQ17
  exact not_exists_signedPowTwoMultiset_decomposition_counterexampleSetQ17
    (hAll 17 (by decide) odd_17 isPrimePow_17 counterexampleSetQ17.val hunits heq)

/-- **Non-vacuity witness for the hypotheses of Theorem 2.3**: the standing hypotheses of
Theorem 2.3 ($q \ge 3$ an odd prime power and $A$ a non-empty multiset of units in
$\mathbb{Z}_q^{\times}$ with non-empty subset sums equally distributed modulo $q$) are jointly
inhabited at $q = 17$ by `counterexampleSetQ17.val`. -/
theorem theorem_2_3_hypotheses_nonempty :
    ∃ (q : ℕ) (A : Multiset (ZMod q)),
      3 ≤ q ∧ Odd q ∧ IsPrimePow q ∧ A ≠ 0 ∧ (∀ a ∈ A, IsUnit a) ∧
      IsZModEquidistributed q A := by
  have heq : IsZModEquidistributed 17 counterexampleSetQ17.val :=
    (isFinsetEquidistributedMod_iff 17 counterexampleSetQ17).mp
      isFinsetEquidistributedMod_counterexampleSetQ17
  refine ⟨17, counterexampleSetQ17.val, by decide, odd_17, isPrimePow_17, ?_, ?_, heq⟩
  · intro h0
    have hcard := congrArg Multiset.card h0
    rw [Finset.card_val, card_counterexampleSetQ17] at hcard
    contradiction
  · intro a ha
    exact mem_zmodUnitsFinset_iff.mp (counterexampleSetQ17_subset_units ha)

end Theorem2_3

end Papers.arxiv_2304_14141
