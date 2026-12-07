module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dima Grigoriev, Vladimir
   Shpilrain, "Digital signature schemes using non-square matrices or scrap automorphisms",
   arXiv:2306.08927 (v2), https://arxiv.org/abs/2306.08927v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sparse Polynomials, Hash-to-Vector Encoding, and Monomial Counting

This module formalizes the polynomial preliminaries and parameter counting results from
Jiale Chen, Dima Grigoriev, and Vladimir Shpilrain, *Digital signature schemes using non-square
matrices or scrap automorphisms* (`arXiv:2306.08927v2`):

1. **$t$-sparse polynomials** (Section 3.1): multivariate polynomials whose monomial support has
   cardinality `t`, together with support-cardinality and total-degree bounds for sums of
   monomials.
2. **Deterministic 512-bit hash-to-sparse-polynomial-vector conversion** (Section 3.4):
   decoding a 512-bit digest into variable indices, degree-at-most-10 monomials, and modular
   coefficients forming a vector of at-most-4-sparse polynomials (4-sparse when decoded monomials
   are distinct and coefficients are nonzero) over `ZMod q`.
3. **Monomial counting and parameter bounds** (Sections 4, 7, 11.5): equivalence between
   monomials of degree `d` in `n` variables and multisets of size `d` (`Nat.multichoose n d`
   and `multichoose_eq_choose`), keyspace and linear-attack bounds, and the exact counts
   (`scrap_monomials_pos_deg_le_three` and `scrap_monomials_deg_le_three`) for Section 11.5
   (including the off-by-one discrepancy in the paper's sum of binomials).

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_08927

section SparsePoly

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial is `t`-sparse if its monomial support has cardinality `t`
(Section 3.1). -/
@[expose, nolint defsWithUnderscore]
def IsTSparse (t : ℕ) (p : MvPolynomial σ R) : Prop :=
  p.support.card = t

/-- Unfolding characterization of `IsTSparse`. -/
@[simp]
theorem isTSparse_iff (t : ℕ) (p : MvPolynomial σ R) :
    IsTSparse t p ↔ p.support.card = t :=
  Iff.rfl

/-- The zero polynomial is `t`-sparse if and only if `t = 0`. -/
theorem isTSparse_zero_iff (t : ℕ) :
    IsTSparse t (0 : MvPolynomial σ R) ↔ t = 0 := by
  simp [eq_comm]

/-- A single monomial with nonzero coefficient is `1`-sparse. -/
theorem isTSparse_monomial {c : R} (hc : c ≠ 0) (m : σ →₀ ℕ) :
    IsTSparse 1 (MvPolynomial.monomial m c) := by
  classical
  simp [MvPolynomial.support_monomial, hc]

/-- A sum of `s.card` monomials has support cardinality at most `s.card`. -/
theorem support_card_sum_monomial_le {ι : Type*} (s : Finset ι)
    (m : ι → σ →₀ ℕ) (c : ι → R) :
    (∑ i ∈ s, MvPolynomial.monomial (m i) (c i)).support.card ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hmon : (MvPolynomial.monomial (m a) (c a)).support.card ≤ 1 :=
      (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
    calc
      (MvPolynomial.monomial (m a) (c a) +
          ∑ i ∈ s, MvPolynomial.monomial (m i) (c i)).support.card
        ≤ ((MvPolynomial.monomial (m a) (c a)).support ∪
            (∑ i ∈ s, MvPolynomial.monomial (m i) (c i)).support).card :=
          Finset.card_le_card MvPolynomial.support_add
      _ ≤ (MvPolynomial.monomial (m a) (c a)).support.card +
            (∑ i ∈ s, MvPolynomial.monomial (m i) (c i)).support.card :=
          Finset.card_union_le _ _
      _ ≤ 1 + s.card := Nat.add_le_add hmon ih
      _ = s.card + 1 := Nat.add_comm 1 s.card

/-- A sum of `s.card` monomials with distinct exponent vectors and nonzero coefficients is
`s.card`-sparse (Section 3.1). -/
theorem isTSparse_sum_monomial_of_inj {ι : Type*} (s : Finset ι)
    (m : ι → σ →₀ ℕ) (c : ι → R) (hm : Set.InjOn m s) (hc : ∀ i ∈ s, c i ≠ 0) :
    IsTSparse s.card (∑ i ∈ s, MvPolynomial.monomial (m i) (c i)) := by
  classical
  rw [isTSparse_iff]
  have hsub1 : ∀ s' : Finset ι,
      (∑ i ∈ s', MvPolynomial.monomial (m i) (c i)).support ⊆ s'.image m := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.image_insert]
      refine MvPolynomial.support_add.trans (Finset.union_subset ?_ ?_)
      · exact MvPolynomial.support_monomial_subset.trans
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      · exact ih.trans (Finset.subset_insert _ _)
  have hsub2 : s.image m ⊆ (∑ i ∈ s, MvPolynomial.monomial (m i) (c i)).support := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
    have hsum :
        (∑ j ∈ s, (MvPolynomial.monomial (m j) (c j)).coeff (m i)) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        exact fun hmj ↦ False.elim (hji (hm hj hi hmj))
      · intro hni
        exact False.elim (hni hi)
    rw [hsum]
    exact hc i hi
  rw [Finset.Subset.antisymm (hsub1 s) hsub2, Finset.card_image_of_injOn hm]

/-- If every monomial in a finite sum has total degree at most `d`, then the sum has total
degree at most `d`. -/
theorem totalDegree_sum_monomial_le {ι : Type*} (s : Finset ι)
    (m : ι → σ →₀ ℕ) (c : ι → R) (d : ℕ) (hd : ∀ i ∈ s, (m i).sum (fun _ e ↦ e) ≤ d) :
    (∑ i ∈ s, MvPolynomial.monomial (m i) (c i)).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (hd a (Finset.mem_insert_self a s))
    · exact ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)

end SparsePoly

section HashToVector

/-- Decode the `j`-th 6-bit block (`j : Fin 50`) of the first 300 bits of a 512-bit hash digest
into a variable index in `Fin 64` (Section 3.4, Step 2). -/
@[expose, nolint defsWithUnderscore]
def decodeVarIndex (B : Fin 512 → Bool) (j : Fin 50) : Fin 64 :=
  ⟨∑ b : Fin 6, if B ⟨6 * j.1 + b.1, by omega⟩ then 2 ^ (5 - b.1) else 0, by
    calc
      (∑ b : Fin 6, if B ⟨6 * j.1 + b.1, by omega⟩ then 2 ^ (5 - b.1) else 0)
        ≤ ∑ b : Fin 6, 2 ^ (5 - b.1) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          split_ifs <;> simp
      _ < 64 := by decide⟩

/-- Explicit formula for the numerical value of `decodeVarIndex`. -/
theorem decodeVarIndex_val (B : Fin 512 → Bool) (j : Fin 50) :
    (decodeVarIndex B j).1 =
      ∑ b : Fin 6, if B ⟨6 * j.1 + b.1, by omega⟩ then 2 ^ (5 - b.1) else 0 :=
  rfl

/-- On an all-zero digest, `decodeVarIndex` produces `0 : Fin 64` (showing that `6`-bit blocks
range over all `64` values `0..63`, aligning with `n = 64` in Section 4). -/
theorem decodeVarIndex_all_false (j : Fin 50) :
    decodeVarIndex (fun _ ↦ false) j = 0 := by
  ext
  simp [decodeVarIndex_val]

private theorem decodeVarIndex_bits6_surjective :
    ∀ v : Fin 64,
      (∑ b : Fin 6, if v.1.testBit (5 - b.1) then 2 ^ (5 - b.1) else 0) = v.1 := by
  decide

/-- Every variable index `v : Fin 64` is realized by `decodeVarIndex B j` for a suitable
`512`-bit digest `B` (Section 3.4, Step 2; `2 ^ 6 = 64` distinct values). -/
theorem decodeVarIndex_surjective (j : Fin 50) (v : Fin 64) :
    ∃ B : Fin 512 → Bool, decodeVarIndex B j = v := by
  refine ⟨fun i ↦ if h : 6 * j.1 ≤ i.1 ∧ i.1 < 6 * j.1 + 6 then
    v.1.testBit (5 - (i.1 - 6 * j.1)) else false, ?_⟩
  ext
  rw [decodeVarIndex_val]
  have hsum :
      (∑ b : Fin 6,
          if (if h : 6 * j.1 ≤ 6 * j.1 + b.1 ∧ 6 * j.1 + b.1 < 6 * j.1 + 6 then
              v.1.testBit (5 - (6 * j.1 + b.1 - 6 * j.1)) else false) then
            2 ^ (5 - b.1)
          else 0) =
        ∑ b : Fin 6, if v.1.testBit (5 - b.1) then 2 ^ (5 - b.1) else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : 6 * j.1 ≤ 6 * j.1 + b.1 ∧ 6 * j.1 + b.1 < 6 * j.1 + 6 := by omega
    simp [hb]
  rw [hsum, decodeVarIndex_bits6_surjective v]

/-- Decode the `s`-th 10-bit sub-block (`s : Fin 4`) of the `r`-th 40-bit block (`r : Fin 5`)
in bits `300..499` into a monomial of degree at most 10 over the selected variables
`decodeVarIndex B ⟨10 * s + u, _⟩` (Section 3.4, Step 3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def decodeHashMonomial (q : ℕ) (B : Fin 512 → Bool)
    (r : Fin 5) (s : Fin 4) : MvPolynomial (Fin 64) (ZMod q) :=
  ∏ u : Fin 10,
    if B ⟨300 + 40 * r.1 + 10 * s.1 + u.1, by omega⟩ then
      MvPolynomial.X (decodeVarIndex B ⟨10 * s.1 + u.1, by omega⟩)
    else 1

/-- Unfolding formula for `decodeHashMonomial`. -/
theorem decodeHashMonomial_def (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) (s : Fin 4) :
    decodeHashMonomial q B r s =
      ∏ u : Fin 10,
        if B ⟨300 + 40 * r.1 + 10 * s.1 + u.1, by omega⟩ then
          MvPolynomial.X (decodeVarIndex B ⟨10 * s.1 + u.1, by omega⟩)
        else 1 :=
  rfl

/-- Decoded exponent vector (`Fin 64 →₀ ℕ`) of the `s`-th monomial in the `r`-th component
of `hashToPolyVec` (Section 3.4, Step 3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def decodeHashExponent (B : Fin 512 → Bool) (r : Fin 5) (s : Fin 4) :
    Fin 64 →₀ ℕ :=
  ∑ u : Fin 10,
    if B ⟨300 + 40 * r.1 + 10 * s.1 + u.1, by omega⟩ then
      Finsupp.single (decodeVarIndex B ⟨10 * s.1 + u.1, by omega⟩) 1
    else 0

/-- Unfolding formula for `decodeHashExponent`. -/
theorem decodeHashExponent_def (B : Fin 512 → Bool) (r : Fin 5) (s : Fin 4) :
    decodeHashExponent B r s =
      ∑ u : Fin 10,
        if B ⟨300 + 40 * r.1 + 10 * s.1 + u.1, by omega⟩ then
          Finsupp.single (decodeVarIndex B ⟨10 * s.1 + u.1, by omega⟩) 1
        else 0 :=
  rfl

/-- Decode the `s`-th 3-bit sub-block (`s : Fin 4`) of the final 12 bits (`500..511`) of the
digest into a coefficient in `ZMod q` (Section 3.4, Step 4). -/
@[expose, nolint defsWithUnderscore]
def decodeHashCoeff (q : ℕ) (B : Fin 512 → Bool) (s : Fin 4) : ZMod q :=
  ((∑ b : Fin 3, if B ⟨500 + 3 * s.1 + b.1, by omega⟩ then 2 ^ (2 - b.1) else 0 : ℕ) : ZMod q)

/-- Unfolding formula for `decodeHashCoeff`. -/
theorem decodeHashCoeff_def (q : ℕ) (B : Fin 512 → Bool) (s : Fin 4) :
    decodeHashCoeff q B s =
      ((∑ b : Fin 3, if B ⟨500 + 3 * s.1 + b.1, by omega⟩ then 2 ^ (2 - b.1) else 0 : ℕ) :
        ZMod q) :=
  rfl

/-- Deterministic conversion of a 512-bit hash digest `B` into the `r`-th entry (`r : Fin 5`)
of a vector of at-most-4-sparse polynomials (4-sparse when decoded monomials are distinct and
coefficients are nonzero) of degree at most 10 in `MvPolynomial (Fin 64) (ZMod q)`
(Section 3.4). -/
@[expose, nolint defsWithUnderscore]
noncomputable def hashToPolyVec (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) :
    MvPolynomial (Fin 64) (ZMod q) :=
  ∑ s : Fin 4, MvPolynomial.C (decodeHashCoeff q B s) * decodeHashMonomial q B r s

/-- Unfolding formula for `hashToPolyVec`. -/
theorem hashToPolyVec_def (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) :
    hashToPolyVec q B r =
      ∑ s : Fin 4, MvPolynomial.C (decodeHashCoeff q B s) * decodeHashMonomial q B r s :=
  rfl

private theorem prod_ite_X_eq_monomial {ι σ R : Type*} [CommSemiring R]
    (S : Finset ι) (p : ι → Bool) (v : ι → σ) :
    (∏ u ∈ S, if p u then (MvPolynomial.X (v u) : MvPolynomial σ R) else 1) =
      MvPolynomial.monomial (∑ u ∈ S, if p u then Finsupp.single (v u) 1 else 0) 1 ∧
      (∑ u ∈ S, if p u then Finsupp.single (v u) 1 else 0).sum (fun _ e ↦ e) ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [MvPolynomial.monomial_zero']
  | insert a S ha ih =>
    rcases ih with ⟨hm_eq, hm_deg⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hm_eq, Finset.card_insert_of_notMem ha]
    cases p a
    · exact ⟨by simp, by simpa using hm_deg.trans (Nat.le_succ _)⟩
    · refine ⟨?_, ?_⟩
      · simp only [↓reduceIte]
        rw [← pow_one (MvPolynomial.X (v a)), ← MvPolynomial.monomial_single_add]
      · simp only [↓reduceIte]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
        omega

/-- Each `decodeHashMonomial q B r s` equals `MvPolynomial.monomial (decodeHashExponent B r s) 1`
with total degree at most `10` (Section 3.4, Step 3). -/
theorem decodeHashMonomial_eq_monomial (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) (s : Fin 4) :
    decodeHashMonomial q B r s = MvPolynomial.monomial (decodeHashExponent B r s) 1 ∧
      (decodeHashExponent B r s).sum (fun _ e ↦ e) ≤ 10 := by
  simpa [decodeHashMonomial_def, decodeHashExponent_def] using
    prod_ite_X_eq_monomial (R := ZMod q) Finset.univ
      (fun u : Fin 10 ↦ B ⟨300 + 40 * r.1 + 10 * s.1 + u.1, by omega⟩)
      (fun u : Fin 10 ↦ decodeVarIndex B ⟨10 * s.1 + u.1, by omega⟩)

/-- Each `decodeHashMonomial q B r s` is a single monic monomial of total degree at most `10`
(Section 3.4, Step 3). -/
theorem decodeHashMonomial_isMonomial (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) (s : Fin 4) :
    ∃ m : Fin 64 →₀ ℕ,
      decodeHashMonomial q B r s = MvPolynomial.monomial m 1 ∧ m.sum (fun _ e ↦ e) ≤ 10 :=
  ⟨decodeHashExponent B r s, decodeHashMonomial_eq_monomial q B r s⟩

/-- Explicit monomial-sum expansion of `hashToPolyVec q B r`. -/
theorem hashToPolyVec_eq_sum_monomial (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) :
    hashToPolyVec q B r =
      ∑ s : Fin 4, MvPolynomial.monomial (decodeHashExponent B r s) (decodeHashCoeff q B s) := by
  rw [hashToPolyVec_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(decodeHashMonomial_eq_monomial q B r s).1, MvPolynomial.C_mul_monomial, mul_one]

/-- Each polynomial `hashToPolyVec q B r` has support cardinality at most `4`
(Section 3.4, Step 4). -/
theorem hashToPolyVec_support_card_le (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) :
    (hashToPolyVec q B r).support.card ≤ 4 := by
  rw [hashToPolyVec_eq_sum_monomial]
  exact (support_card_sum_monomial_le Finset.univ (decodeHashExponent B r)
    (decodeHashCoeff q B)).trans (by simp)

/-- Each polynomial `hashToPolyVec q B r` has total degree at most `10` (Section 3.4). -/
theorem hashToPolyVec_totalDegree_le (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) :
    (hashToPolyVec q B r).totalDegree ≤ 10 := by
  rw [hashToPolyVec_eq_sum_monomial]
  exact totalDegree_sum_monomial_le Finset.univ (decodeHashExponent B r) (decodeHashCoeff q B)
    10 fun s _ ↦ (decodeHashMonomial_eq_monomial q B r s).2

/-- When the `4` decoded monomials in block `r` are pairwise distinct and all `4` decoded
coefficients are nonzero in `ZMod q`, `hashToPolyVec q B r` is literally `4`-sparse
(Section 3.4, Step 4). -/
theorem hashToPolyVec_isTSparse_four {q : ℕ} {B : Fin 512 → Bool} {r : Fin 5}
    (hinj : Function.Injective (decodeHashExponent B r))
    (hc : ∀ s : Fin 4, decodeHashCoeff q B s ≠ 0) :
    IsTSparse 4 (hashToPolyVec q B r) := by
  rw [hashToPolyVec_eq_sum_monomial]
  simpa using isTSparse_sum_monomial_of_inj Finset.univ (decodeHashExponent B r)
    (decodeHashCoeff q B) (fun _ _ _ _ h ↦ hinj h) (fun s _ ↦ hc s)

/-- Counterexample showing that exact `4`-sparsity in Section 3.4 Step 4 fails for arbitrary
digests over `ZMod 6`: on an all-zero digest, every `3`-bit coefficient block decodes to
`0 : ZMod 6`, so `hashToPolyVec 6 B r = 0`. -/
theorem hashToPolyVec_not_isTSparse_four_zero_coeff (r : Fin 5) :
    ¬ IsTSparse 4 (hashToPolyVec 6 (fun _ ↦ false) r) := by
  have h0 : ∀ s : Fin 4, decodeHashCoeff 6 (fun _ ↦ false) s = 0 := by
    intro s
    simp [decodeHashCoeff_def]
  have hp : hashToPolyVec 6 (fun _ ↦ false) r = 0 := by
    rw [hashToPolyVec_def]
    simp [h0]
  simp [hp]

/-- Counterexample showing that even when all four decoded coefficients are nonzero in `ZMod 6`,
monomial collisions make `(hashToPolyVec 6 B r).support.card < 4` (Section 3.4, Step 4). -/
theorem hashToPolyVec_not_isTSparse_four_collision (r : Fin 5) :
    ∃ B : Fin 512 → Bool,
      (∀ s : Fin 4, decodeHashCoeff 6 B s ≠ 0) ∧
      ¬ IsTSparse 4 (hashToPolyVec 6 B r) := by
  let B : Fin 512 → Bool := fun i ↦ 500 ≤ i.1 ∧ (i.1 - 500) % 3 = 2
  refine ⟨B, ?_, ?_⟩
  · intro s
    have hb : ∀ b : Fin 3,
        B ⟨500 + 3 * s.1 + b.1, by omega⟩ = decide (b.1 = 2) := by
      intro b
      fin_cases b <;> simp [B] <;> omega
    simp only [decodeHashCoeff_def, hb]
    decide
  · have hm : ∀ s : Fin 4, decodeHashMonomial 6 B r s = 1 := by
      intro s
      rw [decodeHashMonomial_def]
      refine Finset.prod_eq_one fun u _ ↦ ?_
      have hu : B ⟨300 + 40 * r.1 + 10 * s.1 + u.1, by omega⟩ = false := by
        simp [B]; omega
      simp [hu]
    have hc : ∀ s : Fin 4, decodeHashCoeff 6 B s = 1 := by
      intro s
      have hb : ∀ b : Fin 3,
          B ⟨500 + 3 * s.1 + b.1, by omega⟩ = decide (b.1 = 2) := by
        intro b
        fin_cases b <;> simp [B] <;> omega
      simp only [decodeHashCoeff_def, hb]
      decide
    have hp : hashToPolyVec 6 B r = MvPolynomial.C (4 : ZMod 6) := by
      rw [hashToPolyVec_def]
      simp only [hm, hc, mul_one, Fin.sum_univ_four]
      rw [← map_add, ← map_add, ← map_add]
      congr 1
    rw [hp, isTSparse_iff, MvPolynomial.support_C]
    have h4 : (4 : ZMod 6) ≠ 0 := by decide
    simp [h4]

/-- Non-vacuous witness: there exists a `512`-bit digest `B` whose `r = 0` component under
`hashToPolyVec 6 B` is literally `4`-sparse (Section 3.4). -/
theorem hashToPolyVec_isTSparse_four_witness :
    ∃ B : Fin 512 → Bool, IsTSparse 4 (hashToPolyVec 6 B 0) := by
  let B : Fin 512 → Bool := fun i ↦
    (i.1 = 6 * 10 + 5) ∨
    (i.1 = 6 * 20 + 4) ∨
    (i.1 = 6 * 30 + 4) ∨ (i.1 = 6 * 30 + 5) ∨
    (i.1 = 300) ∨ (i.1 = 310) ∨ (i.1 = 320) ∨ (i.1 = 330) ∨
    (500 ≤ i.1 ∧ (i.1 - 500) % 3 = 2)
  refine ⟨B, hashToPolyVec_isTSparse_four ?_ ?_⟩
  · have hexp : ∀ s : Fin 4,
        decodeHashExponent B 0 s = Finsupp.single (⟨s.1, by omega⟩ : Fin 64) 1 := by
      intro s
      rw [decodeHashExponent_def]
      have hterm : ∀ u : Fin 10,
          (if B ⟨300 + 40 * (0 : Fin 5).1 + 10 * s.1 + u.1, by omega⟩ then
              Finsupp.single (decodeVarIndex B ⟨10 * s.1 + u.1, by omega⟩) 1 else 0) =
            if u = 0 then
              Finsupp.single (decodeVarIndex B ⟨10 * s.1, by omega⟩) 1 else 0 := by
        intro u
        fin_cases s <;> fin_cases u <;> simp [B]
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      fin_cases s <;> ext <;> simp [decodeVarIndex_val, Fin.sum_univ_six, B]
    intro s₁ s₂ hs
    have h1 := hexp s₁
    have h2 := hexp s₂
    rw [h1, h2] at hs
    have hval := congrArg (fun f ↦ f ⟨s₁.1, by omega⟩) hs
    by_contra hne
    have hne' : (⟨s₁.1, by omega⟩ : Fin 64) ≠ ⟨s₂.1, by omega⟩ := fun h ↦
      hne (Fin.ext (congrArg (Fin.val : Fin 64 → ℕ) h))
    simp [hne'.symm] at hval
  · intro s
    have hb : ∀ b : Fin 3,
        B ⟨500 + 3 * s.1 + b.1, by omega⟩ = decide (b.1 = 2) := by
      intro b
      fin_cases b <;> simp [B] <;> omega
    simp only [decodeHashCoeff_def, hb]
    decide

end HashToVector

section MonomialCounting

/-- The multichoose function `Nat.multichoose n d` equals the stars-and-bars binomial
coefficient `(n + d - 1).choose d` (Section 7.1). -/
theorem multichoose_eq_choose (n d : ℕ) :
    Nat.multichoose n d = (n + d - 1).choose d :=
  Nat.multichoose_eq n d

/-- The number of monomials of exact total degree `d` in `n` variables equals
`Nat.multichoose n d` (Sections 7 and 11.5). -/
theorem card_monomials_of_degree (n d : ℕ) :
    Nat.card {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d} = Nat.multichoose n d := by
  let e : Sym (Fin n) d ≃ {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d} :=
    { toFun := fun s ↦ ⟨s.1.toFinsupp, (Multiset.toFinsupp_sum_eq s.1).trans s.2⟩
      invFun := fun m ↦ ⟨m.1.toMultiset, (Finsupp.card_toMultiset m.1).trans m.2⟩
      left_inv := fun s ↦ Subtype.ext (Multiset.toFinsupp_toMultiset s.1)
      right_inv := fun m ↦ Subtype.ext (Finsupp.toMultiset_toFinsupp m.1) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_fin_eq_multichoose]

private theorem choose_three (n : ℕ) :
    Nat.choose (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) / 6 := by
  have h1 : Nat.choose (n + 3) 3 * 6 = (n + 3) * (n + 2) * (n + 1) := by
    calc
      Nat.choose (n + 3) 3 * 6 = (Nat.choose (n + 3) 3 * 3) * 2 := by ring
      _ = (Nat.choose (n + 3) 2 * (n + 1)) * 2 := by
        rw [show Nat.choose (n + 3) 3 * 3 = Nat.choose (n + 3) 2 * (n + 1) by
          simpa using Nat.choose_succ_right_eq (n + 3) 2]
      _ = (Nat.choose (n + 3) 2 * 2) * (n + 1) := by ring
      _ = (Nat.choose (n + 3) 1 * (n + 2)) * (n + 1) := by
        rw [show Nat.choose (n + 3) 2 * 2 = Nat.choose (n + 3) 1 * (n + 2) by
          simpa using Nat.choose_succ_right_eq (n + 3) 1]
      _ = (n + 3) * (n + 2) * (n + 1) := by rw [Nat.choose_one_right]
  omega

private theorem choose_34_3 : Nat.choose 34 3 = 5984 := by
  rw [show (34 : ℕ) = 31 + 3 by norm_num, choose_three]

private theorem choose_33_2 : Nat.choose 33 2 = 528 := by
  rw [Nat.choose_two_right]

private theorem choose_33_3 : Nat.choose 33 3 = 5456 := by
  rw [show (33 : ℕ) = 30 + 3 by norm_num, choose_three]

private theorem choose_32_2 : Nat.choose 32 2 = 496 := by
  rw [Nat.choose_two_right]

private theorem choose_5983_3 : Nat.choose 5983 3 = 35676970031 := by
  rw [show (5983 : ℕ) = 5980 + 3 by norm_num, choose_three]

private theorem choose_6543_3 : Nat.choose 6543 3 = 46663827591 := by
  rw [show (6543 : ℕ) = 6540 + 3 by norm_num, choose_three]

private theorem choose_6544_3 : Nat.choose 6544 3 = 46685229744 := by
  rw [show (6544 : ℕ) = 6541 + 3 by norm_num, choose_three]

private theorem choose_6545_3 : Nat.choose 6545 3 = 46706638440 := by
  rw [show (6545 : ℕ) = 6542 + 3 by norm_num, choose_three]

/-- Section 7 / 7.1 bound: the number of monomials of degree `15` in `64` variables is
`Nat.multichoose 64 15 = Nat.choose 78 15`, which lies strictly between `2 ^ 51` and `2 ^ 52`. -/
theorem matrix_attack_monomial_bound :
    2 ^ 51 < Nat.multichoose 64 15 ∧ Nat.multichoose 64 15 < 2 ^ 52 := by
  rw [Nat.multichoose_eq, show 64 + 15 - 1 = 78 by norm_num,
    Nat.choose_eq_factorial_div_factorial (by norm_num)]
  constructor <;> decide

/-- Section 7 bound: the total number of unknown monomial coefficients across `15` polynomial
entries of degree `15` in `64` variables exceeds `2 ^ 55`. -/
theorem matrix_attack_unknowns_bound :
    2 ^ 55 < 15 * Nat.multichoose 64 15 := by
  rw [Nat.multichoose_eq, show 64 + 15 - 1 = 78 by norm_num,
    Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide

/-- Exact count of non-constant monomials of degree `1 ≤ d ≤ 3` in `32` variables:
`Nat.multichoose 32 3 + Nat.multichoose 32 2 + Nat.multichoose 32 1 = 6544` (Section 11.5). -/
theorem scrap_monomials_pos_deg_le_three :
    Nat.multichoose 32 3 + Nat.multichoose 32 2 + Nat.multichoose 32 1 = 6544 := by
  simp only [Nat.multichoose_eq]
  rw [show 32 + 3 - 1 = 34 by norm_num, show 32 + 2 - 1 = 33 by norm_num,
    show 32 + 1 - 1 = 32 by norm_num, choose_34_3, choose_33_2, Nat.choose_one_right]

/-- Exact count of non-constant monomials of degree `1 ≤ d ≤ 3` in `31` variables (used when
excluding `X_k` in an elementary triangular shear): `5983` (Sections 11.1 and 11.5). -/
theorem scrap_monomials_31_pos_deg_le_three :
    Nat.multichoose 31 3 + Nat.multichoose 31 2 + Nat.multichoose 31 1 = 5983 := by
  simp only [Nat.multichoose_eq]
  rw [show 31 + 3 - 1 = 33 by norm_num, show 31 + 2 - 1 = 32 by norm_num,
    show 31 + 1 - 1 = 31 by norm_num, choose_33_3, choose_32_2, Nat.choose_one_right]

/-- Exact count of all monomials (including degree `0`) of degree `d ≤ 3` in `32` variables:
`6545` (Section 11.5). -/
theorem scrap_monomials_deg_le_three :
    Nat.multichoose 32 3 + Nat.multichoose 32 2 + Nat.multichoose 32 1 + Nat.multichoose 32 0 =
      6545 := by
  rw [scrap_monomials_pos_deg_le_three, Nat.multichoose_zero_right]

/-- Counterexample witness for the Section 11.5 binomial sum: the paper writes
`Nat.choose 34 3 + Nat.choose 33 2 + Nat.choose 31 1 = 6543`, using `31` instead of `32` in the
degree-1 term, which differs by `1` from the true count `6544` of positive-degree monomials of
degree `≤ 3` in `32` variables. -/
theorem scrap_monomials_erratum_counterexample :
    Nat.choose 34 3 + Nat.choose 33 2 + Nat.choose 31 1 = 6543 ∧
      Nat.choose 34 3 + Nat.choose 33 2 + Nat.choose 31 1 ≠
        Nat.multichoose 32 3 + Nat.multichoose 32 2 + Nat.multichoose 32 1 := by
  rw [scrap_monomials_pos_deg_le_three, choose_34_3, choose_33_2, Nat.choose_one_right]
  norm_num

/-- Section 11.5 keyspace lower bounds for `3`-sparse polynomials over `ZMod 6`, elementary
automorphisms on `32` variables, and compositions of `16` elementary automorphisms (valid for
both the paper's `6543` and the corrected count `6544`). -/
theorem scrap_keyspace_lower_bound :
    2 ^ 42 < Nat.choose 6543 3 * 5 ^ 3 ∧
      2 ^ 42 < Nat.choose 6544 3 * 5 ^ 3 ∧
      2 ^ 47 < Nat.choose 6544 3 * 5 ^ 3 * 32 ∧
      2 ^ 672 < (Nat.choose 6543 3 * 5 ^ 3) ^ 16 := by
  have h1 : 2 ^ 42 < Nat.choose 6543 3 * 5 ^ 3 := by
    rw [choose_6543_3]
    norm_num
  have h2 : 2 ^ 42 < Nat.choose 6544 3 * 5 ^ 3 := by
    rw [choose_6544_3]
    norm_num
  have h3 : 2 ^ 47 < Nat.choose 6544 3 * 5 ^ 3 * 32 := by
    rw [choose_6544_3]
    norm_num
  have h4 : 2 ^ 672 < (Nat.choose 6543 3 * 5 ^ 3) ^ 16 := by
    calc
      2 ^ 672 = (2 ^ 42) ^ 16 := by rw [← pow_mul]
      _ < (Nat.choose 6543 3 * 5 ^ 3) ^ 16 := Nat.pow_lt_pow_left h1 (by norm_num)
  exact ⟨h1, h2, h3, h4⟩

private def monomialDegEquiv (n d : ℕ) :
    Sym (Fin n) d ≃ {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d} :=
  { toFun := fun s ↦ ⟨s.1.toFinsupp, (Multiset.toFinsupp_sum_eq s.1).trans s.2⟩
    invFun := fun m ↦ ⟨m.1.toMultiset, (Finsupp.card_toMultiset m.1).trans m.2⟩
    left_inv := fun s ↦ Subtype.ext (Multiset.toFinsupp_toMultiset s.1)
    right_inv := fun m ↦ Subtype.ext (Finsupp.toMultiset_toFinsupp m.1) }

private theorem finite_monomials_of_degree (n d : ℕ) :
    Finite {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d} :=
  Finite.of_equiv (Sym (Fin n) d) (monomialDegEquiv n d)

private def monomialPosDegLeThreeEquiv (n : ℕ) :
    (Σ d : Fin 3, {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d.1 + 1}) ≃
      {m : Fin n →₀ ℕ // 1 ≤ m.sum (fun _ e ↦ e) ∧ m.sum (fun _ e ↦ e) ≤ 3} :=
  { toFun := fun ⟨d, m⟩ ↦ ⟨m.1, by omega, by omega⟩
    invFun := fun m ↦
      ⟨⟨m.1.sum (fun _ e ↦ e) - 1, by omega⟩, ⟨m.1, by have hm := m.2; dsimp; omega⟩⟩
    left_inv := fun ⟨d, m⟩ ↦ by
      have hd : (⟨m.1.sum (fun _ e ↦ e) - 1, by omega⟩ : Fin 3) = d := Fin.ext (by dsimp; omega)
      have hgen : ∀ (d₁ d₂ : Fin 3), d₁ = d₂ →
          ∀ (m₀ : Fin n →₀ ℕ) (h₁ : m₀.sum (fun _ e ↦ e) = d₁.1 + 1)
            (h₂ : m₀.sum (fun _ e ↦ e) = d₂.1 + 1),
            (⟨d₁, ⟨m₀, h₁⟩⟩ :
              Σ d : Fin 3, {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d.1 + 1}) =
              ⟨d₂, ⟨m₀, h₂⟩⟩ := by
        rintro d₁ _ rfl m₀ h₁ h₂
        rfl
      exact hgen _ _ hd m.1 _ m.2
    right_inv := fun m ↦ Subtype.ext rfl }

private def monomialDegLeThreeEquiv (n : ℕ) :
    (Σ d : Fin 4, {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d.1}) ≃
      {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) ≤ 3} :=
  { toFun := fun ⟨d, m⟩ ↦ ⟨m.1, by omega⟩
    invFun := fun m ↦ ⟨⟨m.1.sum (fun _ e ↦ e), by omega⟩, ⟨m.1, rfl⟩⟩
    left_inv := fun ⟨d, m⟩ ↦ by
      have hd : (⟨m.1.sum (fun _ e ↦ e), by omega⟩ : Fin 4) = d := Fin.ext m.2
      have hgen : ∀ (d₁ d₂ : Fin 4), d₁ = d₂ →
          ∀ (m₀ : Fin n →₀ ℕ) (h₁ : m₀.sum (fun _ e ↦ e) = d₁.1)
            (h₂ : m₀.sum (fun _ e ↦ e) = d₂.1),
            (⟨d₁, ⟨m₀, h₁⟩⟩ :
              Σ d : Fin 4, {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d.1}) =
              ⟨d₂, ⟨m₀, h₂⟩⟩ := by
        rintro d₁ _ rfl m₀ h₁ h₂
        rfl
      exact hgen _ _ hd m.1 _ m.2
    right_inv := fun m ↦ Subtype.ext rfl }

private theorem finite_monomials_pos_deg_le_three (n : ℕ) :
    Finite {m : Fin n →₀ ℕ // 1 ≤ m.sum (fun _ e ↦ e) ∧ m.sum (fun _ e ↦ e) ≤ 3} := by
  have : ∀ d : Fin 3, Finite {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d.1 + 1} :=
    fun d ↦ finite_monomials_of_degree n (d.1 + 1)
  exact Finite.of_equiv _ (monomialPosDegLeThreeEquiv n)

private theorem finite_monomials_deg_le_three (n : ℕ) :
    Finite {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) ≤ 3} := by
  have : ∀ d : Fin 4, Finite {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d.1} :=
    fun d ↦ finite_monomials_of_degree n d.1
  exact Finite.of_equiv _ (monomialDegLeThreeEquiv n)

private theorem card_monomials_pos_deg_le_three (n : ℕ) :
    Nat.card {m : Fin n →₀ ℕ // 1 ≤ m.sum (fun _ e ↦ e) ∧ m.sum (fun _ e ↦ e) ≤ 3} =
      Nat.multichoose n 3 + Nat.multichoose n 2 + Nat.multichoose n 1 := by
  rw [← Nat.card_congr (monomialPosDegLeThreeEquiv n),
    @Nat.card_sigma (Fin 3) (fun d ↦ {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d.1 + 1})
      inferInstance (fun d ↦ finite_monomials_of_degree n (d.1 + 1)),
    Fin.sum_univ_three]
  simp only [card_monomials_of_degree]
  change Nat.multichoose n 1 + Nat.multichoose n 2 + Nat.multichoose n 3 = _
  ring

private theorem card_monomials_deg_le_three (n : ℕ) :
    Nat.card {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) ≤ 3} =
      Nat.multichoose n 3 + Nat.multichoose n 2 + Nat.multichoose n 1 + Nat.multichoose n 0 := by
  rw [← Nat.card_congr (monomialDegLeThreeEquiv n),
    @Nat.card_sigma (Fin 4) (fun d ↦ {m : Fin n →₀ ℕ // m.sum (fun _ e ↦ e) = d.1})
      inferInstance (fun d ↦ finite_monomials_of_degree n d.1),
    Fin.sum_univ_four]
  simp only [card_monomials_of_degree]
  change Nat.multichoose n 0 + Nat.multichoose n 1 + Nat.multichoose n 2 + Nat.multichoose n 3 = _
  ring

private noncomputable def monomialAvoidEquiv (k : Fin 32) :
    {m' : Fin 31 →₀ ℕ // 1 ≤ m'.sum (fun _ e ↦ e) ∧ m'.sum (fun _ e ↦ e) ≤ 3} ≃
      {m : Fin 32 →₀ ℕ // m k = 0 ∧ 1 ≤ m.sum (fun _ e ↦ e) ∧ m.sum (fun _ e ↦ e) ≤ 3} := by
  classical
  have hinj : Function.Injective k.succAbove := Fin.succAbove_right_injective
  have hnot : k ∉ Set.range k.succAbove := by
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne k j hj
  have hsum_map : ∀ m' : Fin 31 →₀ ℕ,
      (m'.mapDomain k.succAbove).sum (fun _ e ↦ e) = m'.sum (fun _ e ↦ e) := by
    intro m'
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  have hmap_apply : ∀ (m' : Fin 31 →₀ ℕ) (j : Fin 31),
      (m'.mapDomain k.succAbove) (k.succAbove j) = m' j := by
    intro m' j
    rw [Finsupp.mapDomain_apply]
    have hterm : (fun a m ↦ (Finsupp.single (k.succAbove a) m) (k.succAbove j)) =
        (fun a m ↦ if a = j then m else 0) := by
      funext a m
      simp [Finsupp.single_apply, hinj.eq_iff, eq_comm]
    rw [hterm, Finsupp.sum_ite_eq']
    by_cases h : m' j = 0 <;> simp [Finsupp.mem_support_iff, h]
  have hright : ∀ m : Fin 32 →₀ ℕ, m k = 0 →
      (m.comapDomain k.succAbove hinj.injOn).mapDomain k.succAbove = m := by
    intro m hmk
    ext i
    rcases eq_or_ne i k with rfl | hik
    · rw [Finsupp.mapDomain_of_notMem_range _ i
        (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne _ j hj), hmk]
    · rcases Fin.exists_succAbove_eq hik with ⟨j, rfl⟩
      rw [hmap_apply, Finsupp.comapDomain_apply]
  have hsum_comap : ∀ m : Fin 32 →₀ ℕ, m k = 0 →
      (m.comapDomain k.succAbove hinj.injOn).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) := by
    intro m hmk
    calc
      (m.comapDomain k.succAbove hinj.injOn).sum (fun _ e ↦ e)
        = ((m.comapDomain k.succAbove hinj.injOn).mapDomain k.succAbove).sum
            (fun _ e ↦ e) := (hsum_map _).symm
      _ = m.sum (fun _ e ↦ e) := by rw [hright m hmk]
  exact
    { toFun := fun m' ↦ ⟨m'.1.mapDomain k.succAbove,
        Finsupp.mapDomain_of_notMem_range m'.1 k hnot,
        by rw [hsum_map]; exact m'.2.1,
        by rw [hsum_map]; exact m'.2.2⟩
      invFun := fun m ↦ ⟨m.1.comapDomain k.succAbove hinj.injOn,
        by rw [hsum_comap m.1 m.2.1]; exact m.2.2.1,
        by rw [hsum_comap m.1 m.2.1]; exact m.2.2.2⟩
      left_inv := fun m' ↦ Subtype.ext (Finsupp.comapDomain_mapDomain k.succAbove hinj m'.1)
      right_inv := fun m ↦ Subtype.ext (hright m.1 m.2.1) }

private theorem finite_monomials_avoid_pos_deg_le_three (k : Fin 32) :
    Finite {m : Fin 32 →₀ ℕ // m k = 0 ∧ 1 ≤ m.sum (fun _ e ↦ e) ∧ m.sum (fun _ e ↦ e) ≤ 3} :=
  have := finite_monomials_pos_deg_le_three 31
  Finite.of_equiv _ (monomialAvoidEquiv k)

private theorem card_monomials_avoid_pos_deg_le_three (k : Fin 32) :
    Nat.card {m : Fin 32 →₀ ℕ // m k = 0 ∧ 1 ≤ m.sum (fun _ e ↦ e) ∧ m.sum (fun _ e ↦ e) ≤ 3} =
      5983 := by
  rw [← Nat.card_congr (monomialAvoidEquiv k), card_monomials_pos_deg_le_three,
    scrap_monomials_31_pos_deg_le_three]

private theorem finite_isTSparse_of_monomialSet {n t q : ℕ} [NeZero q]
    (M : Finset (Fin n →₀ ℕ)) :
    Finite {p : MvPolynomial (Fin n) (ZMod q) // IsTSparse t p ∧ ∀ m ∈ p.support, m ∈ M} := by
  refine Finite.of_injective
    (fun (p : {p : MvPolynomial (Fin n) (ZMod q) // IsTSparse t p ∧ ∀ m ∈ p.support, m ∈ M})
      (m : M) ↦ p.1.coeff m.1) ?_
  intro p₁ p₂ hp
  apply Subtype.ext
  ext m
  by_cases hm : m ∈ M
  · exact congrFun hp ⟨m, hm⟩
  · have h1 : m ∉ p₁.1.support := fun h ↦ hm (p₁.2.2 m h)
    have h2 : m ∉ p₂.1.support := fun h ↦ hm (p₂.2.2 m h)
    simp only [MvPolynomial.mem_support_iff, not_not] at h1 h2
    rw [h1, h2]

private theorem card_isTSparse_of_monomialSet {n t q : ℕ} [NeZero q]
    (M : Finset (Fin n →₀ ℕ)) :
    Nat.choose M.card t * (q - 1) ^ t ≤
      Nat.card {p : MvPolynomial (Fin n) (ZMod q) //
        IsTSparse t p ∧ ∀ m ∈ p.support, m ∈ M} := by
  classical
  let fP : Fintype
      {p : MvPolynomial (Fin n) (ZMod q) // IsTSparse t p ∧ ∀ m ∈ p.support, m ∈ M} :=
    @Fintype.ofFinite _ (finite_isTSparse_of_monomialSet M)
  let eA : ∀ A : M.powersetCard t, A.1 ≃ Fin t := fun A ↦
    Fintype.equivFinOfCardEq (by simpa using (Finset.mem_powersetCard.mp A.2).2)
  let mkRaw :
      (M.powersetCard t) × (Fin t → {c : ZMod q // c ≠ 0}) → MvPolynomial (Fin n) (ZMod q) :=
    fun ⟨A, g⟩ ↦ ∑ m : A.1, MvPolynomial.monomial m.1 (g (eA A m)).1
  have hsupp : ∀ (A : M.powersetCard t) (g : Fin t → {c : ZMod q // c ≠ 0}),
      (mkRaw ⟨A, g⟩).support = A.1 := by
    intro A g
    apply Finset.Subset.antisymm
    · intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      by_contra hnot
      have hzero : (∑ m' : A.1, (MvPolynomial.monomial m'.1 (g (eA A m')).1).coeff m) = 0 := by
        refine Finset.sum_eq_zero fun m' _ ↦ ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        rintro rfl
        exact hnot m'.2
      exact hm hzero
    · intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
      have hsum :
          (∑ m' : A.1, (MvPolynomial.monomial m'.1 (g (eA A m')).1).coeff m) =
            (g (eA A ⟨m, hm⟩)).1 := by
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro m' _ hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          exact False.elim (hne (Subtype.ext heq))
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum]
      exact (g (eA A ⟨m, hm⟩)).2
  let mkPoly :
      (M.powersetCard t) × (Fin t → {c : ZMod q // c ≠ 0}) →
        {p : MvPolynomial (Fin n) (ZMod q) // IsTSparse t p ∧ ∀ m ∈ p.support, m ∈ M} :=
    fun x ↦ ⟨mkRaw x,
      by rw [isTSparse_iff, hsupp]; exact (Finset.mem_powersetCard.mp x.1.2).2,
      fun m hm ↦ by rw [hsupp] at hm; exact (Finset.mem_powersetCard.mp x.1.2).1 hm⟩
  have hinj : Function.Injective mkPoly := by
    rintro ⟨A₁, g₁⟩ ⟨A₂, g₂⟩ heq
    have hraw : mkRaw ⟨A₁, g₁⟩ = mkRaw ⟨A₂, g₂⟩ := congrArg Subtype.val heq
    have hA_fin : A₁.1 = A₂.1 := by
      rw [← hsupp A₁ g₁, ← hsupp A₂ g₂, hraw]
    have hA : A₁ = A₂ := Subtype.ext hA_fin
    cases hA
    congr 1
    ext i
    let m : A₁.1 := (eA A₁).symm i
    have hc := congrArg (fun p : MvPolynomial (Fin n) (ZMod q) ↦ p.coeff m.1) hraw
    have hcoeff : ∀ g : Fin t → {c : ZMod q // c ≠ 0},
        (mkRaw ⟨A₁, g⟩).coeff m.1 = (g (eA A₁ m)).1 := by
      intro g
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · simp
      · intro m' _ hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq'
        exact False.elim (hne (Subtype.ext heq'))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hcoeff g₁, hcoeff g₂] at hc
    simpa [m] using hc
  have hcard_nz : Fintype.card {c : ZMod q // c ≠ 0} = q - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun c : ZMod q ↦ c ≠ 0)) =
        Finset.univ.erase (0 : ZMod q) := by
      ext c
      simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card q]
  have hle := @Fintype.card_le_of_injective _ _ inferInstance fP mkPoly hinj
  rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
    Fintype.card_fun, Fintype.card_fin, hcard_nz, ← @Nat.card_eq_fintype_card _ fP] at hle
  exact hle

private theorem card_le_of_inj_finite {α β : Type*} [Finite β] (f : α → β)
    (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  have hfin : Finite α := Finite.of_injective f hf
  let fA : Fintype α := @Fintype.ofFinite α hfin
  let fB : Fintype β := @Fintype.ofFinite β ‹_›
  rw [@Nat.card_eq_fintype_card α fA, @Nat.card_eq_fintype_card β fB]
  exact @Fintype.card_le_of_injective α β fA fB f hf

private theorem exists_finset_of_finite_pred {α : Type*} (P : α → Prop)
    (hfin : Finite {x : α // P x}) :
    ∃ M : Finset α, (∀ x, x ∈ M ↔ P x) ∧ M.card = Nat.card {x : α // P x} := by
  classical
  let fS : Fintype {x : α // P x} := @Fintype.ofFinite _ hfin
  let M : Finset α := @Set.toFinset α {x : α | P x} fS
  have hmem : ∀ x, x ∈ M ↔ P x := fun x ↦ by
    change x ∈ @Set.toFinset α {x : α | P x} fS ↔ P x
    rw [Set.mem_toFinset]
    rfl
  refine ⟨M, hmem, ?_⟩
  rw [@Nat.card_eq_fintype_card _ fS]
  exact (@Fintype.card_of_subtype α P M hmem fS).symm

/-- Genuine polynomial-set cardinality lower bound for Section 11.5: the number of `3`-sparse
polynomials of total degree at most `3` in `32` variables over `ZMod 6` is at least
`Nat.choose 6544 3 * 5 ^ 3` (and `Nat.choose 6545 3 * 5 ^ 3` when including constant terms),
strictly exceeding `2 ^ 42`. -/
theorem scrap_sparse_poly_card_lower_bound :
    Nat.choose 6544 3 * 5 ^ 3 ≤
      Nat.card {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} ∧
    Nat.choose 6545 3 * 5 ^ 3 ≤
      Nat.card {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} ∧
    2 ^ 42 <
      Nat.card {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} := by
  obtain ⟨M, hM_mem, hM_card⟩ :=
    exists_finset_of_finite_pred (fun m : Fin 32 →₀ ℕ ↦ m.sum (fun _ e ↦ e) ≤ 3)
      (finite_monomials_deg_le_three 32)
  rw [card_monomials_deg_le_three, scrap_monomials_deg_le_three] at hM_card
  have : Finite {p : MvPolynomial (Fin 32) (ZMod 6) //
      IsTSparse 3 p ∧ ∀ m ∈ p.support, m ∈ M} :=
    finite_isTSparse_of_monomialSet M
  have : Finite
      {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} :=
    Finite.of_injective
      (fun p : {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} ↦
        (⟨p.1, p.2.1, fun m hm ↦ (hM_mem m).mpr
          ((MvPolynomial.le_totalDegree hm).trans p.2.2)⟩ :
          {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ ∀ m ∈ p.support, m ∈ M}))
      (fun a b h ↦ Subtype.ext (congrArg (Subtype.val :
        {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ ∀ m ∈ p.support, m ∈ M} → _) h))
  have hsub :
      Nat.card {p : MvPolynomial (Fin 32) (ZMod 6) //
          IsTSparse 3 p ∧ ∀ m ∈ p.support, m ∈ M} ≤
        Nat.card {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} :=
    card_le_of_inj_finite
      (fun p : {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ ∀ m ∈ p.support, m ∈ M} ↦
        (⟨p.1, p.2.1, Finset.sup_le fun m hm ↦ (hM_mem m).mp (p.2.2 m hm)⟩ :
          {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3}))
      (fun a b h ↦ Subtype.ext (congrArg (Subtype.val :
        {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} → _) h))
  have h6545 :
      Nat.choose 6545 3 * 5 ^ 3 ≤
        Nat.card {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} := by
    have hbase := card_isTSparse_of_monomialSet (n := 32) (t := 3) (q := 6) M
    rw [hM_card, show (6 : ℕ) - 1 = 5 by norm_num] at hbase
    exact hbase.trans hsub
  have h6544 :
      Nat.choose 6544 3 * 5 ^ 3 ≤
        Nat.card {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} := by
    have hle : Nat.choose 6544 3 * 5 ^ 3 ≤ Nat.choose 6545 3 * 5 ^ 3 := by
      rw [choose_6544_3, choose_6545_3]
      norm_num
    exact hle.trans h6545
  have h242 :
      2 ^ 42 <
        Nat.card {p : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 p ∧ p.totalDegree ≤ 3} :=
    lt_of_lt_of_le scrap_keyspace_lower_bound.2.1 h6544
  exact ⟨h6544, h6545, h242⟩

/-- Genuine shear-polynomial cardinality lower bound for Section 11.1 and Section 11.5: for
each `k : Fin 32`, the number of `3`-sparse polynomials of total degree at most `3` not
involving `X_k` over `ZMod 6` is at least `Nat.choose 5983 3 * 5 ^ 3 > 2 ^ 42`. -/
theorem scrap_shear_poly_card_lower_bound (k : Fin 32) :
    Nat.choose 5983 3 * 5 ^ 3 ≤
      Nat.card {h : MvPolynomial (Fin 32) (ZMod 6) //
        IsTSparse 3 h ∧ h.totalDegree ≤ 3 ∧ k ∉ h.vars} ∧
    2 ^ 42 <
      Nat.card {h : MvPolynomial (Fin 32) (ZMod 6) //
        IsTSparse 3 h ∧ h.totalDegree ≤ 3 ∧ k ∉ h.vars} := by
  classical
  obtain ⟨Mk, hMk_mem, hMk_card⟩ :=
    exists_finset_of_finite_pred
      (fun m : Fin 32 →₀ ℕ ↦ m k = 0 ∧ 1 ≤ m.sum (fun _ e ↦ e) ∧ m.sum (fun _ e ↦ e) ≤ 3)
      (finite_monomials_avoid_pos_deg_le_three k)
  rw [card_monomials_avoid_pos_deg_le_three] at hMk_card
  obtain ⟨M, hM_mem, _⟩ :=
    exists_finset_of_finite_pred (fun m : Fin 32 →₀ ℕ ↦ m.sum (fun _ e ↦ e) ≤ 3)
      (finite_monomials_deg_le_three 32)
  have : Finite {h : MvPolynomial (Fin 32) (ZMod 6) //
      IsTSparse 3 h ∧ ∀ m ∈ h.support, m ∈ M} :=
    finite_isTSparse_of_monomialSet M
  have : Finite {h : MvPolynomial (Fin 32) (ZMod 6) //
      IsTSparse 3 h ∧ h.totalDegree ≤ 3 ∧ k ∉ h.vars} :=
    Finite.of_injective
      (fun h : {h : MvPolynomial (Fin 32) (ZMod 6) //
          IsTSparse 3 h ∧ h.totalDegree ≤ 3 ∧ k ∉ h.vars} ↦
        (⟨h.1, h.2.1, fun m hm ↦ (hM_mem m).mpr
          ((MvPolynomial.le_totalDegree hm).trans h.2.2.1)⟩ :
          {h : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 h ∧ ∀ m ∈ h.support, m ∈ M}))
      (fun a b heq ↦ Subtype.ext (congrArg (Subtype.val :
        {h : MvPolynomial (Fin 32) (ZMod 6) // IsTSparse 3 h ∧ ∀ m ∈ h.support, m ∈ M} → _) heq))
  have hsub :
      Nat.card {h : MvPolynomial (Fin 32) (ZMod 6) //
          IsTSparse 3 h ∧ ∀ m ∈ h.support, m ∈ Mk} ≤
        Nat.card {h : MvPolynomial (Fin 32) (ZMod 6) //
          IsTSparse 3 h ∧ h.totalDegree ≤ 3 ∧ k ∉ h.vars} := by
    refine card_le_of_inj_finite
      (fun h : {h : MvPolynomial (Fin 32) (ZMod 6) //
          IsTSparse 3 h ∧ ∀ m ∈ h.support, m ∈ Mk} ↦
        (⟨h.1, h.2.1, ?_, ?_⟩ :
          {h : MvPolynomial (Fin 32) (ZMod 6) //
            IsTSparse 3 h ∧ h.totalDegree ≤ 3 ∧ k ∉ h.vars}))
      (fun a b heq ↦ Subtype.ext (congrArg (Subtype.val :
        {h : MvPolynomial (Fin 32) (ZMod 6) //
          IsTSparse 3 h ∧ h.totalDegree ≤ 3 ∧ k ∉ h.vars} → _) heq))
    · exact Finset.sup_le fun m hm ↦ ((hMk_mem m).mp (h.2.2 m hm)).2.2
    · rw [MvPolynomial.vars_eq_support_biUnion_support, Finset.mem_biUnion]
      rintro ⟨m, hm, hkm⟩
      rw [Finsupp.mem_support_iff] at hkm
      exact hkm ((hMk_mem m).mp (h.2.2 m hm)).1
  have hbase := card_isTSparse_of_monomialSet (n := 32) (t := 3) (q := 6) Mk
  rw [hMk_card, show (6 : ℕ) - 1 = 5 by norm_num] at hbase
  have h5983 := hbase.trans hsub
  have h242 : 2 ^ 42 < Nat.choose 5983 3 * 5 ^ 3 := by
    rw [choose_5983_3]
    norm_num
  exact ⟨h5983, lt_of_lt_of_le h242 h5983⟩

end MonomialCounting

end Papers.arxiv_2306_08927

end
