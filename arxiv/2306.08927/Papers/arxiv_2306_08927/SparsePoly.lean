module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dima Grigoriev, Vladimir
   Shpilrain, "Digital signature schemes using non-square matrices or scrap automorphisms",
   arXiv:2306.08927 (v1), https://arxiv.org/abs/2306.08927v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sparse Polynomials, Hash-to-Vector Encoding, and Monomial Counting

This module formalizes the polynomial preliminaries and parameter counting results from
Jiale Chen, Dima Grigoriev, and Vladimir Shpilrain, *Digital signature schemes using non-square
matrices or scrap automorphisms* (`arXiv:2306.08927v1`):

1. **$t$-sparse polynomials** (Section 3.1): multivariate polynomials whose monomial support has
   cardinality `t`, together with support-cardinality and total-degree bounds for sums of
   monomials.
2. **Deterministic 512-bit hash-to-sparse-polynomial-vector conversion** (Section 3.4):
   decoding a 512-bit digest into variable indices, degree-at-most-10 monomials, and modular
   coefficients forming a vector of 4-sparse polynomials over `ZMod q`.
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
@[expose] def IsTSparse (t : ℕ) (p : MvPolynomial σ R) : Prop :=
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
@[expose] def decodeVarIndex (B : Fin 512 → Bool) (j : Fin 50) : Fin 64 :=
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

/-- Decode the `s`-th 10-bit sub-block (`s : Fin 4`) of the `r`-th 40-bit block (`r : Fin 5`)
in bits `300..499` into a monomial of degree at most 10 over the selected variables
`decodeVarIndex B ⟨10 * s + u, _⟩` (Section 3.4, Step 3). -/
@[expose] noncomputable def decodeHashMonomial (q : ℕ) (B : Fin 512 → Bool)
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

/-- Decode the `s`-th 3-bit sub-block (`s : Fin 4`) of the final 12 bits (`500..511`) of the
digest into a coefficient in `ZMod q` (Section 3.4, Step 4). -/
@[expose] def decodeHashCoeff (q : ℕ) (B : Fin 512 → Bool) (s : Fin 4) : ZMod q :=
  ((∑ b : Fin 3, if B ⟨500 + 3 * s.1 + b.1, by omega⟩ then 2 ^ (2 - b.1) else 0 : ℕ) : ZMod q)

/-- Unfolding formula for `decodeHashCoeff`. -/
theorem decodeHashCoeff_def (q : ℕ) (B : Fin 512 → Bool) (s : Fin 4) :
    decodeHashCoeff q B s =
      ((∑ b : Fin 3, if B ⟨500 + 3 * s.1 + b.1, by omega⟩ then 2 ^ (2 - b.1) else 0 : ℕ) :
        ZMod q) :=
  rfl

/-- Deterministic conversion of a 512-bit hash digest `B` into the `r`-th entry (`r : Fin 5`)
of a vector of 4-sparse polynomials of degree at most 10 in `MvPolynomial (Fin 64) (ZMod q)`
(Section 3.4). -/
@[expose] noncomputable def hashToPolyVec (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) :
    MvPolynomial (Fin 64) (ZMod q) :=
  ∑ s : Fin 4, MvPolynomial.C (decodeHashCoeff q B s) * decodeHashMonomial q B r s

/-- Unfolding formula for `hashToPolyVec`. -/
theorem hashToPolyVec_def (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) :
    hashToPolyVec q B r =
      ∑ s : Fin 4, MvPolynomial.C (decodeHashCoeff q B s) * decodeHashMonomial q B r s :=
  rfl

private theorem prod_ite_X_isMonomial {ι σ R : Type*} [CommSemiring R]
    (S : Finset ι) (p : ι → Bool) (v : ι → σ) :
    ∃ m : σ →₀ ℕ,
      (∏ u ∈ S, if p u then (MvPolynomial.X (v u) : MvPolynomial σ R) else 1) =
        MvPolynomial.monomial m 1 ∧ m.sum (fun _ e ↦ e) ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp [MvPolynomial.monomial_zero'], by simp⟩
  | insert a S ha ih =>
    rcases ih with ⟨m, hm_eq, hm_deg⟩
    rw [Finset.prod_insert ha, hm_eq, Finset.card_insert_of_notMem ha]
    cases p a
    · exact ⟨m, by simp, hm_deg.trans (Nat.le_succ _)⟩
    · refine ⟨Finsupp.single (v a) 1 + m, ?_, ?_⟩
      · simp only [↓reduceIte]
        rw [← pow_one (MvPolynomial.X (v a)), ← MvPolynomial.monomial_single_add]
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
        omega

/-- Each `decodeHashMonomial q B r s` is a single monic monomial of total degree at most `10`
(Section 3.4, Step 3). -/
theorem decodeHashMonomial_isMonomial (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) (s : Fin 4) :
    ∃ m : Fin 64 →₀ ℕ,
      decodeHashMonomial q B r s = MvPolynomial.monomial m 1 ∧ m.sum (fun _ e ↦ e) ≤ 10 := by
  simpa [decodeHashMonomial_def] using
    prod_ite_X_isMonomial (R := ZMod q) Finset.univ
      (fun u : Fin 10 ↦ B ⟨300 + 40 * r.1 + 10 * s.1 + u.1, by omega⟩)
      (fun u : Fin 10 ↦ decodeVarIndex B ⟨10 * s.1 + u.1, by omega⟩)

/-- Each polynomial `hashToPolyVec q B r` has support cardinality at most `4`
(Section 3.4, Step 4). -/
theorem hashToPolyVec_support_card_le (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) :
    (hashToPolyVec q B r).support.card ≤ 4 := by
  choose m hm_eq _ using decodeHashMonomial_isMonomial q B r
  have hpoly :
      hashToPolyVec q B r =
        ∑ s ∈ Finset.univ, MvPolynomial.monomial (m s) (decodeHashCoeff q B s) := by
    rw [hashToPolyVec_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hm_eq s, MvPolynomial.C_mul_monomial, mul_one]
  rw [hpoly]
  exact (support_card_sum_monomial_le Finset.univ m (decodeHashCoeff q B)).trans (by simp)

/-- Each polynomial `hashToPolyVec q B r` has total degree at most `10` (Section 3.4). -/
theorem hashToPolyVec_totalDegree_le (q : ℕ) (B : Fin 512 → Bool) (r : Fin 5) :
    (hashToPolyVec q B r).totalDegree ≤ 10 := by
  choose m hm_eq hm_deg using decodeHashMonomial_isMonomial q B r
  have hpoly :
      hashToPolyVec q B r =
        ∑ s ∈ Finset.univ, MvPolynomial.monomial (m s) (decodeHashCoeff q B s) := by
    rw [hashToPolyVec_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hm_eq s, MvPolynomial.C_mul_monomial, mul_one]
  rw [hpoly]
  exact totalDegree_sum_monomial_le Finset.univ m (decodeHashCoeff q B) 10 fun s _ ↦ hm_deg s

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

private theorem choose_6543_3 : Nat.choose 6543 3 = 46663827591 := by
  rw [show (6543 : ℕ) = 6540 + 3 by norm_num, choose_three]

private theorem choose_6544_3 : Nat.choose 6544 3 = 46685229744 := by
  rw [show (6544 : ℕ) = 6541 + 3 by norm_num, choose_three]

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

end MonomialCounting

end Papers.arxiv_2306_08927

end
