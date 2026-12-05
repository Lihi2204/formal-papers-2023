module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Evers, Markus Kontny, "A
   Generalized Representation of Fa\'a di Bruno's Formula Using Multivariate Bell Polynomials",
   arXiv:2312.10491, https://arxiv.org/abs/2312.10491. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_10491.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Univariate Partial Bell Polynomials and Faà di Bruno's Formula

This module formalizes Section 2 of Evers and Kontny (`arXiv:2312.10491v1`) under standard Lean
axioms, establishing the bridge between `partialBellPoly` and the canonical ordinary Bell
polynomial `ordBellPoly`, the algebraic and differential recurrence relations for univariate
partial Bell polynomials, the inductive proof of the univariate Faà di Bruno formula, and
counterexamples documenting the two compiled-source discrepancy items.

## Main declarations

* `partialBellPoly_eq_ordBellPoly`: factorial scaling identity relating `partialBellPoly` to
  `ordBellPoly`.
* `partialBellPoly_one`, `partialBellPoly_self`, `partialBellPoly_one_one`,
  `partialBellFunc_one_one`, `partialBellPoly_two_one`, `partialBellPoly_two_two`,
  `partialBellPoly_three_two`: boundary, diagonal, and low-order evaluations.
* `formalDeriv_partialBellPoly`: pure algebraic formal-derivative identity on Bell multi-index
  monomials, reused in the multivariate recurrence analysis.
* `partialBellPoly_recursion1`, `partialBellFunc_recursion1`, `hasDerivAt_partialBellFunc`,
  `deriv_partialBellFunc`, `partialBellFunc_succ_eq`: algebraic and differential recurrences for
  univariate partial Bell polynomials.
* `faaDiBruno_univariate`, `faaDiBruno_univariate_on`: univariate Faà di Bruno formula at a point
  and on open real domains, proved by induction on the derivative order `n`.
* `not_recursion1_if_zero_zero_eq_zero`, `bellAlphaCoeffNoFact`,
  `bellAlphaCoeff_no_factorial_ne_partialBellFunc_three_one`: counterexamples on smooth real
  functions documenting the compiled-source boundary and factorial-denominator discrepancies.

## Source correspondence

* Section 2, Definition 1:
  `partialBellPoly_eq_ordBellPoly`, `partialBellPoly_one_one`, `partialBellFunc_one_one`,
  `partialBellPoly_two_one`, `partialBellPoly_two_two`, `partialBellPoly_three_two`.
* Section 2, equations `\label{eq:recursion1}` and `\label{eq:recursion2}`:
  `partialBellPoly_recursion1`, `partialBellFunc_recursion1`, `formalDeriv_partialBellPoly`,
  `deriv_partialBellFunc`.
* Section 2, differentiation recurrence:
  `partialBellFunc_succ_eq`.
* Section 2, univariate Faà di Bruno formula:
  `faaDiBruno_univariate`, `faaDiBruno_univariate_on`.

## Formalization Notes

* Definition 1 states `B^g_{n,k} = 0` for `n = 0` and `k = 0` indiscriminately, whereas
  `B^g_{0,0} = 1` is required for `\label{eq:recursion1}` at `(n, k) = (1, 1)`; witnessed on
  `id : ℝ → ℝ` by `not_recursion1_if_zero_zero_eq_zero`.
* Section 4 displays `\alpha_j` with `l^{j_l}` in place of `(l!)^{j_l}` in the denominator;
  witnessed on `x ↦ x ^ 3` at `(n, k) = (3, 1)` by
  `bellAlphaCoeff_no_factorial_ne_partialBellFunc_three_one`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10491

open scoped Topology ContDiff

/-! ### Combinatorial Slot Bijection on Bell Multi-Indices -/

private theorem sum_fin_eq_of_le {α : Type*} [AddCommMonoid α] {M' M : ℕ} (hM : M' ≤ M)
    (f : ℕ → α) (hf : ∀ m, M' ≤ m → m < M → f m = 0) :
    (∑ r : Fin M', f r.val) = ∑ s : Fin M, f s.val := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact Finset.sum_subset (Finset.range_mono hM) fun m hm hnot ↦
    hf m (Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)) (Finset.mem_range.mp hm)

private theorem prod_fin_eq_of_le {α : Type*} [CommMonoid α] {M' M : ℕ} (hM : M' ≤ M)
    (f : ℕ → α) (hf : ∀ m, M' ≤ m → m < M → f m = 1) :
    (∏ r : Fin M', f r.val) = ∏ s : Fin M, f s.val := by
  rw [Fin.prod_univ_eq_prod_range, Fin.prod_univ_eq_prod_range]
  exact Finset.prod_subset (Finset.range_mono hM) fun m hm hnot ↦
    hf m (Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)) (Finset.mem_range.mp hm)

private def bellSlotDec {n k : ℕ} (l : Fin (n + 1 - k)) (j : Fin (n + 1 - k) → ℕ) :
    Fin (n - (l.val + 1) + 1 - (k - 1)) → ℕ :=
  fun r ↦ j ⟨r.val, by omega⟩ - if r.val = l.val then 1 else 0

private def bellSlotInc {n k : ℕ} (l : Fin (n + 1 - k))
    (j' : Fin (n - (l.val + 1) + 1 - (k - 1)) → ℕ) : Fin (n + 1 - k) → ℕ :=
  fun s ↦
    (if hs : s.val < n - (l.val + 1) + 1 - (k - 1) then j' ⟨s.val, hs⟩ else 0) +
      if s.val = l.val then 1 else 0

private theorem bellSlotDec_sums_and_vanish {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j : Fin (n + 1 - k) → ℕ} (hj : j ∈ bellMultiIndices n k)
    (hjl : 1 ≤ j l) :
    (∑ r : Fin (n + 1 - k), (j r - if r = l then 1 else 0) = k - 1) ∧
      (∑ r : Fin (n + 1 - k), (r.val + 1) * (j r - if r = l then 1 else 0) =
        n - (l.val + 1)) ∧
      ∀ s : Fin (n + 1 - k), n - (l.val + 1) + 1 - (k - 1) ≤ s.val →
        j s - (if s = l then 1 else 0) = 0 := by
  rcases mem_bellMultiIndices.mp hj with ⟨hsum_k, hsum_n⟩
  have hl_lt := l.isLt
  set d : Fin (n + 1 - k) → ℕ := fun r ↦ j r - if r = l then 1 else 0
  have hjd : ∀ r : Fin (n + 1 - k), j r = d r + if r = l then 1 else 0 := fun r ↦ by
    dsimp [d]; split_ifs with hrl
    · subst hrl; omega
    · omega
  have hd_k : ∑ r : Fin (n + 1 - k), d r = k - 1 := by
    have h1 : ∑ r : Fin (n + 1 - k), j r = (∑ r : Fin (n + 1 - k), d r) + 1 := by
      simp_rw [hjd]; rw [Finset.sum_add_distrib]; simp
    rw [hsum_k] at h1; omega
  have hd_n : ∑ r : Fin (n + 1 - k), (r.val + 1) * d r = n - (l.val + 1) := by
    have h2 : ∑ r : Fin (n + 1 - k), (r.val + 1) * j r =
        (∑ r : Fin (n + 1 - k), (r.val + 1) * d r) + (l.val + 1) := by
      have hp : ∀ r : Fin (n + 1 - k),
          (r.val + 1) * j r = (r.val + 1) * d r + if r = l then l.val + 1 else 0 := fun r ↦ by
        rw [hjd r]; split_ifs with hrl <;> subst_vars <;> ring
      simp_rw [hp]; rw [Finset.sum_add_distrib]; simp
    rw [hsum_n] at h2; omega
  refine ⟨hd_k, hd_n, fun s hs ↦ ?_⟩
  change d s = 0
  by_contra hds
  have hsplit : ∑ r : Fin (n + 1 - k), (r.val + 1) * d r =
      (∑ r : Fin (n + 1 - k), d r) + ∑ r : Fin (n + 1 - k), r.val * d r := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs_le : s.val * d s ≤ ∑ r : Fin (n + 1 - k), r.val * d r :=
    Finset.single_le_sum (f := fun r : Fin (n + 1 - k) ↦ r.val * d r)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
  have hs_mul : s.val ≤ s.val * d s := Nat.le_mul_of_pos_right s.val (Nat.pos_of_ne_zero hds)
  omega

private theorem bellSlotDec_mem {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j : Fin (n + 1 - k) → ℕ} (hj : j ∈ bellMultiIndices n k)
    (hjl : 1 ≤ j l) :
    bellSlotDec l j ∈ bellMultiIndices (n - (l.val + 1)) (k - 1) := by
  obtain ⟨hd_k, hd_n, hvan⟩ := bellSlotDec_sums_and_vanish hk l hj hjl
  have hl_lt := l.isLt
  have hM : n - (l.val + 1) + 1 - (k - 1) ≤ n + 1 - k := by omega
  set d : ℕ → ℕ := fun m ↦
    if hm : m < n + 1 - k then j ⟨m, hm⟩ - if (⟨m, hm⟩ : Fin (n + 1 - k)) = l then 1 else 0
    else 0
  have hd0 : ∀ m, n - (l.val + 1) + 1 - (k - 1) ≤ m → m < n + 1 - k → d m = 0 := fun m h1 h2 ↦ by
    simp only [d, h2, ↓reduceDIte]; exact hvan ⟨m, h2⟩ h1
  have hdec : ∀ r : Fin (n - (l.val + 1) + 1 - (k - 1)), bellSlotDec l j r = d r.val := fun r ↦ by
    have hrM : r.val < n + 1 - k := Nat.lt_of_lt_of_le r.isLt hM
    simp only [bellSlotDec, d, hrM, ↓reduceDIte, Fin.ext_iff]
  have hdfin : ∀ s : Fin (n + 1 - k), d s.val = j s - if s = l then 1 else 0 := fun s ↦ by
    simp only [d, s.isLt, ↓reduceDIte, Fin.eta]
  rw [mem_bellMultiIndices]
  refine ⟨?_, ?_⟩
  · simp_rw [hdec]; rw [sum_fin_eq_of_le hM d hd0]; simpa only [hdfin] using hd_k
  · simp_rw [hdec]
    rw [sum_fin_eq_of_le hM (fun m ↦ (m + 1) * d m) (fun m h1 h2 ↦ by rw [hd0 m h1 h2, mul_zero])]
    simpa only [hdfin] using hd_n

private theorem bellSlotInc_mem {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j' : Fin (n - (l.val + 1) + 1 - (k - 1)) → ℕ}
    (hj' : j' ∈ bellMultiIndices (n - (l.val + 1)) (k - 1)) :
    bellSlotInc l j' ∈ bellMultiIndices n k ∧ 1 ≤ bellSlotInc l j' l := by
  rcases mem_bellMultiIndices.mp hj' with ⟨hsum_k, hsum_n⟩
  have hl_lt := l.isLt
  have hM : n - (l.val + 1) + 1 - (k - 1) ≤ n + 1 - k := by omega
  set e : ℕ → ℕ := fun m ↦ if hm : m < n - (l.val + 1) + 1 - (k - 1) then j' ⟨m, hm⟩ else 0
  have he0 : ∀ m, n - (l.val + 1) + 1 - (k - 1) ≤ m → m < n + 1 - k → e m = 0 := fun m h1 _ ↦ by
    simp [e, Nat.not_lt.mpr h1]
  have he_k : ∑ s : Fin (n + 1 - k), e s.val = k - 1 := by
    rw [← sum_fin_eq_of_le hM e he0]; simpa [e] using hsum_k
  have he_n : ∑ s : Fin (n + 1 - k), (s.val + 1) * e s.val = n - (l.val + 1) := by
    rw [← sum_fin_eq_of_le hM (fun m ↦ (m + 1) * e m)
      (fun m h1 h2 ↦ by rw [he0 m h1 h2, mul_zero])]
    simpa [e] using hsum_n
  have hinc : ∀ s : Fin (n + 1 - k), bellSlotInc l j' s = e s.val + if s = l then 1 else 0 :=
    fun s ↦ by simp [bellSlotInc, e, Fin.ext_iff]
  refine ⟨mem_bellMultiIndices.mpr ⟨?_, ?_⟩, by simp [bellSlotInc]⟩
  · have h1 : ∑ s : Fin (n + 1 - k), bellSlotInc l j' s =
        (∑ s : Fin (n + 1 - k), e s.val) + 1 := by
      simp_rw [hinc]; rw [Finset.sum_add_distrib]; simp
    rw [h1, he_k]; omega
  · have h2 : ∑ s : Fin (n + 1 - k), (s.val + 1) * bellSlotInc l j' s =
        (∑ s : Fin (n + 1 - k), (s.val + 1) * e s.val) + (l.val + 1) := by
      have hp : ∀ s : Fin (n + 1 - k), (s.val + 1) * bellSlotInc l j' s =
          (s.val + 1) * e s.val + if s = l then l.val + 1 else 0 := fun s ↦ by
        rw [hinc s]; split_ifs with hsl <;> subst_vars <;> ring
      simp_rw [hp]; rw [Finset.sum_add_distrib]; simp
    rw [h2, he_n]; omega

private theorem bellSlotInc_bellSlotDec {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) {j : Fin (n + 1 - k) → ℕ} (hj : j ∈ bellMultiIndices n k)
    (hjl : 1 ≤ j l) :
    bellSlotInc l (bellSlotDec l j) = j := by
  ext s
  by_cases hs : s.val < n - (l.val + 1) + 1 - (k - 1)
  · simp only [bellSlotInc, hs, ↓reduceDIte, bellSlotDec, Fin.eta]
    split_ifs with hsl
    · have hsl' : s = l := Fin.ext hsl; subst hsl'; omega
    · omega
  · have hvan := (bellSlotDec_sums_and_vanish hk l hj hjl).2.2 s (Nat.le_of_not_lt hs)
    simp only [bellSlotInc, hs, ↓reduceDIte, zero_add]
    split_ifs with hsl
    · have hsl' : s = l := Fin.ext hsl; subst hsl'; simp at hvan; omega
    · have hsl' : s ≠ l := fun h ↦ hsl (congrArg Fin.val h)
      simpa [hsl'] using hvan.symm

private theorem bellSlotDec_bellSlotInc {n k : ℕ} (l : Fin (n + 1 - k))
    (j' : Fin (n - (l.val + 1) + 1 - (k - 1)) → ℕ) :
    bellSlotDec l (bellSlotInc l j') = j' := by
  ext r; simp [bellSlotDec, bellSlotInc, r.isLt]

private theorem sum_bellAlphaCoeff_mul_slot {n k : ℕ} (hk : 1 ≤ k)
    (l : Fin (n + 1 - k)) (x : ℕ → ℝ) :
    ∑ j ∈ bellMultiIndices n k,
        bellAlphaCoeff n j *
          ((j l : ℝ) * x (l.val + 1) ^ (j l - 1) *
            ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l') =
      (Nat.choose n (l.val + 1) : ℝ) * partialBellPoly (n - (l.val + 1)) (k - 1) x := by
  have hl_lt := l.isLt
  have hi_le : l.val + 1 ≤ n := by omega
  have hM : n - (l.val + 1) + 1 - (k - 1) ≤ n + 1 - k := by omega
  rw [partialBellPoly_eq_sum_bellAlphaCoeff, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.filter_subset (fun j ↦ 1 ≤ j l) (bellMultiIndices n k))
    (fun j hj hnot ↦ by
      rw [Finset.mem_filter, not_and] at hnot
      simp [Nat.eq_zero_of_not_pos (hnot hj)])]
  refine Finset.sum_bij (fun j _ ↦ bellSlotDec l j) ?_ ?_ ?_ ?_
  · intro j hj
    exact bellSlotDec_mem hk l (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_filter] at hj₁ hj₂
    rw [← bellSlotInc_bellSlotDec hk l hj₁.1 hj₁.2, heq,
      bellSlotInc_bellSlotDec hk l hj₂.1 hj₂.2]
  · intro j' hj'
    obtain ⟨hmem, hpos⟩ := bellSlotInc_mem hk l hj'
    exact ⟨bellSlotInc l j', Finset.mem_filter.mpr ⟨hmem, hpos⟩, bellSlotDec_bellSlotInc l j'⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    set j' := bellSlotDec l j
    set e : ℕ → ℕ := fun m ↦ if hm : m < n - (l.val + 1) + 1 - (k - 1) then j' ⟨m, hm⟩ else 0
    have hj_eq : j = bellSlotInc l j' := (bellSlotInc_bellSlotDec hk l hj.1 hj.2).symm
    have hj_val : ∀ s : Fin (n + 1 - k), j s = e s.val + if s = l then 1 else 0 := fun s ↦ by
      rw [hj_eq]; simp [bellSlotInc, e, Fin.ext_iff]
    have he0 : ∀ m, n - (l.val + 1) + 1 - (k - 1) ≤ m → m < n + 1 - k → e m = 0 := fun m h1 _ ↦ by
      simp [e, Nat.not_lt.mpr h1]
    have hmonom :
        x (l.val + 1) ^ (j l - 1) * ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l' =
          ∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), x (r.val + 1) ^ j' r := by
      have herase : ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l' =
          ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ e l'.val :=
        Finset.prod_congr rfl fun l' hl' ↦ by simp [hj_val l', Finset.ne_of_mem_erase hl']
      have hjl_sub : j l - 1 = e l.val := by simp [hj_val l]
      rw [hjl_sub, herase,
        Finset.mul_prod_erase Finset.univ (fun s : Fin (n + 1 - k) ↦ x (s.val + 1) ^ e s.val)
          (Finset.mem_univ l),
        ← prod_fin_eq_of_le hM (fun m ↦ x (m + 1) ^ e m)
          (fun m h1 h2 ↦ by rw [he0 m h1 h2, pow_zero])]
      exact Finset.prod_congr rfl fun r _ ↦ by simp [e, r.isLt]
    have hcoeff :
        bellAlphaCoeff n j * (j l : ℝ) =
          (Nat.choose n (l.val + 1) : ℝ) * bellAlphaCoeff (n - (l.val + 1)) j' := by
      set facTerm : ℕ → ℕ → ℝ := fun m c ↦ (c.factorial : ℝ) * (((m + 1).factorial : ℝ) ^ c)
      have hfac_pos : ∀ m c, 0 < facTerm m c := fun m c ↦
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos c))
          (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))) c)
      have hprod_j' : (∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), facTerm r.val (j' r)) =
          ∏ s : Fin (n + 1 - k), facTerm s.val (e s.val) := by
        rw [← prod_fin_eq_of_le hM (fun m ↦ facTerm m (e m))
          (fun m h1 h2 ↦ by simp [facTerm, he0 m h1 h2])]
        exact Finset.prod_congr rfl fun r _ ↦ by simp [e, r.isLt]
      have hprod_j : (∏ s : Fin (n + 1 - k), facTerm s.val (j s)) =
          (j l : ℝ) * ((l.val + 1).factorial : ℝ) *
            ∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), facTerm r.val (j' r) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun s : Fin (n + 1 - k) ↦ facTerm s.val (j s))
          (Finset.mem_univ l)]
        have herase : (∏ s ∈ Finset.univ.erase l, facTerm s.val (j s)) =
            ∏ s ∈ Finset.univ.erase l, facTerm s.val (e s.val) :=
          Finset.prod_congr rfl fun s hs ↦ by simp [hj_val s, Finset.ne_of_mem_erase hs]
        have hhead : facTerm l.val (j l) =
            (j l : ℝ) * ((l.val + 1).factorial : ℝ) * facTerm l.val (e l.val) := by
          have hjl_eq : j l = e l.val + 1 := by simp [hj_val l]
          dsimp [facTerm]; conv_lhs => rw [hjl_eq, Nat.factorial_succ, pow_succ]
          rw [← hjl_eq]; push_cast; ring
        rw [herase, hhead, mul_assoc,
          Finset.mul_prod_erase Finset.univ (fun s : Fin (n + 1 - k) ↦ facTerm s.val (e s.val))
            (Finset.mem_univ l), ← hprod_j']
      have hchoose : (n.factorial : ℝ) =
          (Nat.choose n (l.val + 1) : ℝ) * ((l.val + 1).factorial : ℝ) *
            ((n - (l.val + 1)).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi_le).symm
      have hjl_ne : (j l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hj.2)
      have hifac_ne : ((l.val + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hP_ne : (∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), facTerm r.val (j' r)) ≠ 0 :=
        ne_of_gt (Finset.prod_pos fun r _ ↦ hfac_pos r.val (j' r))
      rw [bellAlphaCoeff_def, bellAlphaCoeff_def]
      change ((n.factorial : ℝ) / ∏ s : Fin (n + 1 - k), facTerm s.val (j s)) * (j l : ℝ) =
        (Nat.choose n (l.val + 1) : ℝ) * (((n - (l.val + 1)).factorial : ℝ) /
          ∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), facTerm r.val (j' r))
      rw [hprod_j, hchoose]; field_simp
    calc
      bellAlphaCoeff n j * ((j l : ℝ) * x (l.val + 1) ^ (j l - 1) *
          ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l')
        = (bellAlphaCoeff n j * (j l : ℝ)) * (x (l.val + 1) ^ (j l - 1) *
            ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l') := by ring
      _ = (Nat.choose n (l.val + 1) : ℝ) * (bellAlphaCoeff (n - (l.val + 1)) j' *
            ∏ r : Fin (n - (l.val + 1) + 1 - (k - 1)), x (r.val + 1) ^ j' r) := by
            rw [hcoeff, hmonom]; ring

private theorem slot_mul_self_eq_prod {m : ℕ} (j : Fin m → ℕ) (l : Fin m) (x : ℕ → ℝ) :
    ((j l : ℝ) * x (l.val + 1) ^ (j l - 1) *
        ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l') * x (l.val + 1) =
      (j l : ℝ) * ∏ l' : Fin m, x (l'.val + 1) ^ j l' := by
  rcases Nat.eq_zero_or_pos (j l) with h0 | hpos
  · simp [h0]
  · have hpow : x (l.val + 1) ^ (j l - 1) * x (l.val + 1) = x (l.val + 1) ^ j l := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    rw [show ((j l : ℝ) * x (l.val + 1) ^ (j l - 1) *
          ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l') * x (l.val + 1) =
        (j l : ℝ) * ((x (l.val + 1) ^ (j l - 1) * x (l.val + 1)) *
          ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l') by ring,
      hpow, Finset.mul_prod_erase Finset.univ
        (fun l' : Fin m ↦ x (l'.val + 1) ^ j l') (Finset.mem_univ l)]

private theorem sum_fin_shift_Icc {α : Type*} [AddCommMonoid α] {n k : ℕ} (hkn : k ≤ n)
    (F : ℕ → α) :
    (∑ l : Fin (n + 1 - k), F (l.val + 1)) = ∑ i ∈ Finset.Icc 1 (n - k + 1), F i := by
  refine Finset.sum_bij (fun l _ ↦ l.val + 1) ?_ ?_ ?_ ?_
  · intro l _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos l.val, by have := l.isLt; omega⟩
  · intro l₁ _ l₂ _ h; exact Fin.ext (Nat.succ.inj h)
  · intro i hi; rw [Finset.mem_Icc] at hi
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _; rfl

private theorem sum_weighted_slot_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (w : Fin (n + 1 - k) → ℝ) (x : ℕ → ℝ) :
    (∑ j ∈ bellMultiIndices n k,
      (∑ l : Fin (n + 1 - k), w l * (j l : ℝ)) *
        (bellAlphaCoeff n j * ∏ l' : Fin (n + 1 - k), x (l'.val + 1) ^ j l')) =
      ∑ l : Fin (n + 1 - k),
        w l * (Nat.choose n (l.val + 1) : ℝ) * x (l.val + 1) *
          partialBellPoly (n - (l.val + 1)) (k - 1) x := by
  have h1 :
      ∑ l : Fin (n + 1 - k),
        (w l * x (l.val + 1)) *
          (∑ j ∈ bellMultiIndices n k, bellAlphaCoeff n j *
            ((j l : ℝ) * x (l.val + 1) ^ (j l - 1) *
              ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l')) =
        ∑ l : Fin (n + 1 - k),
          w l * (Nat.choose n (l.val + 1) : ℝ) * x (l.val + 1) *
            partialBellPoly (n - (l.val + 1)) (k - 1) x :=
    Finset.sum_congr rfl fun l _ ↦ by rw [sum_bellAlphaCoeff_mul_slot hk l x]; ring
  rw [← h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsl := slot_mul_self_eq_prod j l x
  calc
    w l * (j l : ℝ) * (bellAlphaCoeff n j * ∏ l' : Fin (n + 1 - k), x (l'.val + 1) ^ j l')
      = w l * bellAlphaCoeff n j * ((j l : ℝ) * ∏ l' : Fin (n + 1 - k), x (l'.val + 1) ^ j l') :=
          by ring
    _ = w l * bellAlphaCoeff n j * (((j l : ℝ) * x (l.val + 1) ^ (j l - 1) *
          ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l') * x (l.val + 1)) := by rw [← hsl]
    _ = w l * x (l.val + 1) * (bellAlphaCoeff n j * ((j l : ℝ) * x (l.val + 1) ^ (j l - 1) *
          ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l')) := by ring

/-! ### Bridge to Canonical `ordBellPoly` and Small-Index Evaluations -/

private theorem mul_card_partialBellPoly_eq_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : ℕ → ℝ) :
    (k : ℝ) * partialBellPoly n k x =
      ∑ i ∈ Finset.Icc 1 (n - k + 1),
        (Nat.choose n i : ℝ) * x i * partialBellPoly (n - i) (k - 1) x := by
  have hw := sum_weighted_slot_eq n hk (fun _ ↦ 1) x
  have hlhs :
      (∑ j ∈ bellMultiIndices n k, (∑ l : Fin (n + 1 - k), (1 : ℝ) * (j l : ℝ)) *
        (bellAlphaCoeff n j * ∏ l' : Fin (n + 1 - k), x (l'.val + 1) ^ j l')) =
        (k : ℝ) * partialBellPoly n k x := by
    rw [partialBellPoly_eq_sum_bellAlphaCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : (∑ l : Fin (n + 1 - k), (1 : ℝ) * (j l : ℝ)) = (k : ℝ) := by
      simpa using (show (∑ l : Fin (n + 1 - k), (j l : ℝ)) = (k : ℝ) from
        mod_cast (mem_bellMultiIndices.mp hj).1)
    rw [hjk]
  rw [← hlhs, hw]
  simpa only [one_mul] using sum_fin_shift_Icc hkn fun i ↦
    (Nat.choose n i : ℝ) * x i * partialBellPoly (n - i) (k - 1) x

/-- Factorial-rescaling identity relating the univariate partial Bell polynomial `partialBellPoly`
to the canonical ordinary Bell polynomial `ordBellPoly`. -/
theorem partialBellPoly_eq_ordBellPoly (n k : ℕ) (x : ℕ → ℝ) :
    partialBellPoly n k x =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        ordBellPoly n k (fun m ↦ x m / (m.factorial : ℝ)) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    by_cases hnk : n < k + 1
    · rw [partialBellPoly_of_gt hnk, ordBellPoly_eq_zero_of_lt hnk, mul_zero]
    · push Not at hnk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_pos k) hnk)
      have hrec := mul_card_partialBellPoly_eq_sum (Nat.succ_pos k) hnk x
      rw [Nat.add_one_sub_one] at hrec
      have hrhs :
          ∑ i ∈ Finset.Icc 1 (m + 1 - (k + 1) + 1),
            (Nat.choose (m + 1) i : ℝ) * x i * partialBellPoly (m + 1 - i) k x =
          (((m + 1).factorial : ℝ) / (k.factorial : ℝ)) *
            ordBellPoly (m + 1) (k + 1) (fun r ↦ x r / (r.factorial : ℝ)) := by
        rw [ordBellPoly_succ_succ, Finset.mul_sum]
        have hsub : Finset.Icc 1 (m + 1 - (k + 1) + 1) ⊆ Finset.Icc 1 (m + 1) :=
          Finset.Icc_subset_Icc_right (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have hchoose : ((m + 1).factorial : ℝ) =
              (Nat.choose (m + 1) i : ℝ) * (i.factorial : ℝ) * ((m + 1 - i).factorial : ℝ) := by
            exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ m + 1)).symm
          have hifac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
          have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          rw [ih (m + 1 - i), hchoose]; field_simp
        · intro i hi hnot
          rw [Finset.mem_Icc] at hi hnot
          rw [ordBellPoly_eq_zero_of_lt (by omega), mul_zero, mul_zero]
      rw [hrhs] at hrec
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ hk1
      change ((k + 1 : ℕ) : ℝ) * partialBellPoly (m + 1) (k + 1) x =
        ((k + 1 : ℕ) : ℝ) *
          (((m + 1).factorial : ℝ) / ((k + 1).factorial : ℝ) *
            ordBellPoly (m + 1) (k + 1) (fun r ↦ x r / (r.factorial : ℝ)))
      rw [hrec, Nat.factorial_succ k]; push_cast; field_simp

/-- First-column evaluation `B_{n,1}(x) = x_n` for `1 ≤ n`. -/
theorem partialBellPoly_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → ℝ) :
    partialBellPoly n 1 x = x n := by
  have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [partialBellPoly_eq_ordBellPoly, ordBellPoly_one hn]
  simp only [Nat.factorial_one, Nat.cast_one, div_one]
  exact mul_div_cancel₀ (x n) hnfac

/-- Diagonal evaluation `B_{n,n}(x) = x_1^n`. -/
theorem partialBellPoly_self (n : ℕ) (x : ℕ → ℝ) :
    partialBellPoly n n x = x 1 ^ n := by
  have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [partialBellPoly_eq_ordBellPoly, ordBellPoly_self, div_self hnfac, one_mul]
  simp

/-- Concrete evaluation `B_{1,1}(x) = x_1`. -/
theorem partialBellPoly_one_one (x : ℕ → ℝ) :
    partialBellPoly 1 1 x = x 1 := by
  simpa using partialBellPoly_self 1 x

/-- Concrete evaluation `B^g_{1,1}(x) = g'(x)`. -/
theorem partialBellFunc_one_one (g : ℝ → ℝ) (x : ℝ) :
    partialBellFunc g 1 1 x = deriv g x := by
  rw [partialBellFunc_apply, partialBellPoly_one_one, iteratedDeriv_one]

/-- Concrete evaluation `B_{2,1}(x) = x_2`. -/
theorem partialBellPoly_two_one (x : ℕ → ℝ) :
    partialBellPoly 2 1 x = x 2 :=
  partialBellPoly_one (by decide) x

/-- Concrete evaluation `B_{2,2}(x) = x_1^2`. -/
theorem partialBellPoly_two_two (x : ℕ → ℝ) :
    partialBellPoly 2 2 x = x 1 ^ 2 :=
  partialBellPoly_self 2 x

/-- Concrete evaluation `B_{3,2}(x) = 3 x_1 x_2`. -/
theorem partialBellPoly_three_two (x : ℕ → ℝ) :
    partialBellPoly 3 2 x = 3 * x 1 * x 2 := by
  rw [partialBellPoly_eq_ordBellPoly, ordBellPoly_three_two]
  norm_num; ring

/-! ### Algebraic and Differential Recurrences -/

/-- Algebraic recurrence for univariate partial Bell polynomials:
`B_{n,k}(x) = \sum_{i=1}^{n-k+1} \binom{n-1}{i-1} x_i B_{n-i,k-1}(x)` for `1 ≤ k ≤ n`. -/
theorem partialBellPoly_recursion1 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (x : ℕ → ℝ) :
    partialBellPoly n k x =
      ∑ i ∈ Finset.Icc 1 (n - k + 1),
        (Nat.choose (n - 1) (i - 1) : ℝ) * x i * partialBellPoly (n - i) (k - 1) x := by
  have hn : 1 ≤ n := Nat.le_trans hk hkn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hw := sum_weighted_slot_eq n hk (fun l ↦ ((l.val + 1 : ℕ) : ℝ)) x
  have hlhs :
      (∑ j ∈ bellMultiIndices n k,
        (∑ l : Fin (n + 1 - k), ((l.val + 1 : ℕ) : ℝ) * (j l : ℝ)) *
          (bellAlphaCoeff n j * ∏ l' : Fin (n + 1 - k), x (l'.val + 1) ^ j l')) =
        (n : ℝ) * partialBellPoly n k x := by
    rw [partialBellPoly_eq_sum_bellAlphaCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : (∑ l : Fin (n + 1 - k), ((l.val + 1 : ℕ) : ℝ) * (j l : ℝ)) = (n : ℝ) := by
      exact_mod_cast (mem_bellMultiIndices.mp hj).2
    rw [hjn]
  have hrhs :
      ∑ l : Fin (n + 1 - k),
        ((l.val + 1 : ℕ) : ℝ) * (Nat.choose n (l.val + 1) : ℝ) * x (l.val + 1) *
          partialBellPoly (n - (l.val + 1)) (k - 1) x =
        (n : ℝ) * ∑ i ∈ Finset.Icc 1 (n - k + 1),
          (Nat.choose (n - 1) (i - 1) : ℝ) * x i * partialBellPoly (n - i) (k - 1) x := by
    rw [sum_fin_shift_Icc hkn (fun i ↦
      (i : ℝ) * (Nat.choose n i : ℝ) * x i * partialBellPoly (n - i) (k - 1) x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hbinom_nat : i * Nat.choose n i = n * Nat.choose (n - 1) (i - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi.1
      rw [Nat.add_one_sub_one, Nat.add_one_sub_one, mul_comm (r + 1), Nat.add_one_mul_choose_eq]
    have hbinom :
        (i : ℝ) * (Nat.choose n i : ℝ) = (n : ℝ) * (Nat.choose (n - 1) (i - 1) : ℝ) := by
      exact_mod_cast hbinom_nat
    rw [hbinom]; ring
  apply mul_left_cancel₀ hn_ne
  rw [← hlhs, hw, hrhs]

/-- Algebraic recurrence for `partialBellFunc g n k x` over the iterated derivatives of `g`. -/
theorem partialBellFunc_recursion1 (g : ℝ → ℝ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (x : ℝ) :
    partialBellFunc g n k x =
      ∑ i ∈ Finset.Icc 1 (n - k + 1),
        (Nat.choose (n - 1) (i - 1) : ℝ) * iteratedDeriv i g x *
          partialBellFunc g (n - i) (k - 1) x := by
  simp only [partialBellFunc_apply]
  exact partialBellPoly_recursion1 hk hkn (fun i ↦ iteratedDeriv i g x)

/-- Pure algebraic formal-derivative identity for `partialBellPoly`, equating the sum of
formal monomial derivatives weighted by `bellAlphaCoeff` to the binomial convolution with
`x_{i+1}`. -/
theorem formalDeriv_partialBellPoly (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : ℕ → ℝ) :
    ∑ j ∈ bellMultiIndices n k,
        bellAlphaCoeff n j *
          (∑ l : Fin (n + 1 - k),
            (j l : ℝ) * x (l.val + 1) ^ (j l - 1) * x (l.val + 2) *
              ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l') =
      ∑ i ∈ Finset.Icc 1 (n - k + 1),
        (Nat.choose n i : ℝ) * x (i + 1) * partialBellPoly (n - i) (k - 1) x := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hslot :
      ∑ l : Fin (n + 1 - k),
        ∑ j ∈ bellMultiIndices n k,
          bellAlphaCoeff n j *
            ((j l : ℝ) * x (l.val + 1) ^ (j l - 1) * x (l.val + 2) *
              ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l') =
        ∑ l : Fin (n + 1 - k),
          (Nat.choose n (l.val + 1) : ℝ) * x (l.val + 2) *
            partialBellPoly (n - (l.val + 1)) (k - 1) x := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpull :
        ∑ j ∈ bellMultiIndices n k,
          bellAlphaCoeff n j *
            ((j l : ℝ) * x (l.val + 1) ^ (j l - 1) * x (l.val + 2) *
              ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l') =
          (∑ j ∈ bellMultiIndices n k, bellAlphaCoeff n j *
            ((j l : ℝ) * x (l.val + 1) ^ (j l - 1) *
              ∏ l' ∈ Finset.univ.erase l, x (l'.val + 1) ^ j l')) * x (l.val + 2) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, sum_bellAlphaCoeff_mul_slot hk l x]; ring
  rw [hslot]
  exact sum_fin_shift_Icc hkn fun i ↦
    (Nat.choose n i : ℝ) * x (i + 1) * partialBellPoly (n - i) (k - 1) x

private theorem hasDerivAt_iteratedDeriv_of_lt {g : ℝ → ℝ} {m N : ℕ} {x : ℝ}
    (hm : m < N) (hg : ContDiffAt ℝ (N : ℕ) g x) :
    HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g x) x := by
  have hdiff_fderiv : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) x :=
    hg.differentiableAt_iteratedFDeriv (by exact_mod_cast hm)
  have hdiff : DifferentiableAt ℝ (iteratedDeriv m g) x := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.differentiableAt.comp x
      hdiff_fderiv
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

/-- Pointwise `HasDerivAt` certificate for the univariate partial Bell polynomial
`partialBellFunc g n k` when `g` is `C^{n - k + 2}` at `x`. -/
theorem hasDerivAt_partialBellFunc {g : ℝ → ℝ} {n k : ℕ} {x : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hg : ContDiffAt ℝ (n - k + 2 : ℕ) g x) :
    HasDerivAt (partialBellFunc g n k)
      (∑ i ∈ Finset.Icc 1 (n - k + 1),
        (Nat.choose n i : ℝ) * iteratedDeriv (i + 1) g x *
          partialBellFunc g (n - i) (k - 1) x) x := by
  have hfun : partialBellFunc g n k = fun y ↦
      ∑ j ∈ bellMultiIndices n k,
        bellAlphaCoeff n j * ∏ l : Fin (n + 1 - k), iteratedDeriv (l.val + 1) g y ^ j l := by
    ext y; rw [partialBellFunc_apply, partialBellPoly_eq_sum_bellAlphaCoeff]
  simp only [partialBellFunc_apply]
  rw [hfun, ← formalDeriv_partialBellPoly n k hk hkn (fun m ↦ iteratedDeriv m g x)]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hprod :
      HasDerivAt (fun y ↦ ∏ l : Fin (n + 1 - k), iteratedDeriv (l.val + 1) g y ^ j l)
        (∑ l : Fin (n + 1 - k),
          (∏ l' ∈ Finset.univ.erase l, iteratedDeriv (l'.val + 1) g x ^ j l') •
            ((j l : ℝ) * iteratedDeriv (l.val + 1) g x ^ (j l - 1) *
              iteratedDeriv (l.val + 2) g x)) x := by
    refine HasDerivAt.fun_finsetProd fun l _ ↦ ?_
    exact (hasDerivAt_iteratedDeriv_of_lt (by have := l.isLt; omega) hg).fun_pow (j l)
  convert hprod.fun_const_smul (bellAlphaCoeff n j) using 2
  simp only [smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Derivative recurrence for `partialBellFunc g n k` at `x`:
`\frac{d}{dx} B^g_{n,k}(x) = \sum_{i=1}^{n-k+1} \binom{n}{i} g^{(i+1)}(x) B^g_{n-i,k-1}(x)`. -/
theorem deriv_partialBellFunc {g : ℝ → ℝ} {n k : ℕ} {x : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hg : ContDiffAt ℝ (n - k + 2 : ℕ) g x) :
    deriv (partialBellFunc g n k) x =
      ∑ i ∈ Finset.Icc 1 (n - k + 1),
        (Nat.choose n i : ℝ) * iteratedDeriv (i + 1) g x *
          partialBellFunc g (n - i) (k - 1) x :=
  (hasDerivAt_partialBellFunc hk hkn hg).deriv

/-- Differentiation recurrence for univariate partial Bell polynomials:
`B^g_{n+1,k}(x) = g'(x) B^g_{n,k-1}(x) + \frac{d}{dx} B^g_{n,k}(x)` for all `1 ≤ k`. -/
theorem partialBellFunc_succ_eq {g : ℝ → ℝ} {n k : ℕ} {x : ℝ}
    (hk : 1 ≤ k) (hg : ContDiffAt ℝ (n + 2 - k : ℕ) g x) :
    partialBellFunc g (n + 1) k x =
      deriv g x * partialBellFunc g n (k - 1) x + deriv (partialBellFunc g n k) x := by
  rcases lt_trichotomy k (n + 1) with hlt | rfl | hgt
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
    have hg' : ContDiffAt ℝ (n - k + 2 : ℕ) g x := (show n - k + 2 = n + 2 - k by omega) ▸ hg
    rw [deriv_partialBellFunc hk hkn hg']
    set term : ℕ → ℝ := fun j ↦
      (Nat.choose n (j - 1) : ℝ) * iteratedDeriv j g x * partialBellFunc g (n + 1 - j) (k - 1) x
    have hshift :
        ∑ i ∈ Finset.Icc 1 (n - k + 1),
          (Nat.choose n i : ℝ) * iteratedDeriv (i + 1) g x *
            partialBellFunc g (n - i) (k - 1) x =
        ∑ j ∈ Finset.Icc 2 (n - k + 2), term j := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ _ i₂ _ h; exact Nat.succ.inj h
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [Finset.mem_Icc] at hi
        dsimp [term]; rw [show n + 1 - (i + 1) = n - i by omega]
    have hhead : deriv g x * partialBellFunc g n (k - 1) x = term 1 := by
      simp [term, iteratedDeriv_one]
    have hmem1 : 1 ∉ Finset.Icc 2 (n - k + 2) := by simp
    have hins : insert 1 (Finset.Icc 2 (n - k + 2)) = Finset.Icc 1 (n - k + 2) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hshift, hhead, ← Finset.sum_insert hmem1, hins,
      partialBellFunc_recursion1 g hk (Nat.le_succ_of_le hkn) x]
    simp only [term, show n + 1 - 1 = n by omega, show n + 1 - k + 1 = n - k + 2 by omega]
  · have hzero : partialBellFunc g n (n + 1) = fun _ ↦ 0 := by
      ext y; exact partialBellPoly_of_gt (Nat.lt_succ_self n) _
    rw [hzero, deriv_const, add_zero, Nat.add_one_sub_one, partialBellFunc_apply,
      partialBellFunc_apply, partialBellPoly_self, partialBellPoly_self, iteratedDeriv_one,
      pow_succ']
  · have hzero1 : partialBellFunc g (n + 1) k x = 0 := partialBellPoly_of_gt hgt _
    have hzero2 : partialBellFunc g n (k - 1) x = 0 := partialBellPoly_of_gt (by omega) _
    have hzero3 : partialBellFunc g n k = fun _ ↦ 0 := by
      ext y; exact partialBellPoly_of_gt (Nat.lt_of_succ_lt hgt) _
    rw [hzero1, hzero2, hzero3, deriv_const, mul_zero, add_zero]

/-! ### Univariate Faà di Bruno's Formula -/

/-- Univariate Faà di Bruno's formula at a point `x`: for `1 ≤ n`, if `g` is `C^n` at `x` and `f`
is `C^n` at `g x`, then the `n`-th derivative of `f ∘ g` at `x` equals
`\sum_{k=1}^n f^{(k)}(g(x)) B^g_{n,k}(x)`. -/
theorem faaDiBruno_univariate {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ (n : ℕ) g x) (hf : ContDiffAt ℝ (n : ℕ) f (g x)) :
    iteratedDeriv n (f ∘ g) x =
      ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f (g x) * partialBellFunc g n k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing x with
  | zero =>
    have hg' : DifferentiableAt ℝ g x := hg.differentiableAt (by simp)
    have hf' : DifferentiableAt ℝ f (g x) := hf.differentiableAt (by simp)
    rw [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, iteratedDeriv_one, iteratedDeriv_one,
      partialBellFunc_one_one, deriv_comp x hf' hg']
  | succ m ih =>
    set N := m + 1
    have hg_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (N : ℕ) g y :=
      (hg.of_le (by exact_mod_cast Nat.le_succ N)).eventually (by simp)
    have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (N : ℕ) f (g y) :=
      hg.continuousAt.eventually
        ((hf.of_le (by exact_mod_cast Nat.le_succ N)).eventually (by simp))
    have hev_eq :
        iteratedDeriv N (f ∘ g) =ᶠ[𝓝 x]
          fun y ↦ ∑ k ∈ Finset.Icc 1 N, iteratedDeriv k f (g y) * partialBellFunc g N k y := by
      filter_upwards [hg_ev, hf_ev] with y hgy hfy
      exact ih hgy hfy
    have hderiv_sum :
        HasDerivAt
          (fun y ↦ ∑ k ∈ Finset.Icc 1 N, iteratedDeriv k f (g y) * partialBellFunc g N k y)
          (∑ k ∈ Finset.Icc 1 N,
            ((iteratedDeriv (k + 1) f (g x) * deriv g x) * partialBellFunc g N k x +
              iteratedDeriv k f (g x) * deriv (partialBellFunc g N k) x)) x := by
      refine HasDerivAt.fun_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hfk : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (g x)) (g x) :=
        hasDerivAt_iteratedDeriv_of_lt (by omega : k < N + 1) hf
      have hgx : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by simp)).hasDerivAt
      have hgB : ContDiffAt ℝ (N - k + 2 : ℕ) g x :=
        hg.of_le (by exact_mod_cast (show N - k + 2 ≤ N + 1 by omega))
      have hBk : HasDerivAt (partialBellFunc g N k) (deriv (partialBellFunc g N k) x) x :=
        (hasDerivAt_partialBellFunc hk.1 hk.2 hgB).differentiableAt.hasDerivAt
      exact (hfk.comp x hgx).fun_mul hBk
    rw [show m + 1 + 1 = N + 1 from rfl, iteratedDeriv_succ, hev_eq.deriv_eq, hderiv_sum.deriv,
      Finset.sum_add_distrib]
    have hsum1 :
        ∑ k ∈ Finset.Icc 1 N,
          (iteratedDeriv (k + 1) f (g x) * deriv g x) * partialBellFunc g N k x =
        ∑ k ∈ Finset.Icc 1 (N + 1),
          iteratedDeriv k f (g x) * (deriv g x * partialBellFunc g N (k - 1) x) := by
      have hbij :
          ∑ k ∈ Finset.Icc 1 N,
            (iteratedDeriv (k + 1) f (g x) * deriv g x) * partialBellFunc g N k x =
          ∑ k ∈ Finset.Icc 2 (N + 1),
            iteratedDeriv k f (g x) * (deriv g x * partialBellFunc g N (k - 1) x) := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ h; exact Nat.succ.inj h
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rw [Nat.add_one_sub_one]; ring
      rw [hbij]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by decide)) fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [Nat.sub_self, partialBellFunc_apply,
        show N = m + 1 from rfl, partialBellPoly_succ_zero, mul_zero]
    have hsum2 :
        ∑ k ∈ Finset.Icc 1 N,
          iteratedDeriv k f (g x) * deriv (partialBellFunc g N k) x =
        ∑ k ∈ Finset.Icc 1 (N + 1),
          iteratedDeriv k f (g x) * deriv (partialBellFunc g N k) x := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ N)) fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk hnot
      have hkN : k = N + 1 := by omega
      subst hkN
      have hzero : partialBellFunc g N (N + 1) = fun _ ↦ 0 := by
        ext y; exact partialBellPoly_of_gt (Nat.lt_succ_self N) _
      rw [hzero, deriv_const, mul_zero]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hg_rec : ContDiffAt ℝ (N + 2 - k : ℕ) g x :=
      hg.of_le (by exact_mod_cast (show N + 2 - k ≤ N + 1 by omega))
    rw [← mul_add, ← partialBellFunc_succ_eq hk.1 hg_rec]

/-- Univariate Faà di Bruno's formula on open subsets `D_g, D_f ⊆ ℝ`. -/
theorem faaDiBruno_univariate_on {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    {D_g D_f : Set ℝ} {x : ℝ} (hDg : IsOpen D_g) (hDf : IsOpen D_f)
    (hg : ContDiffOn ℝ (n : ℕ) g D_g) (hf : ContDiffOn ℝ (n : ℕ) f D_f)
    (hx : x ∈ D_g) (hgx : g x ∈ D_f) :
    iteratedDeriv n (f ∘ g) x =
      ∑ k ∈ Finset.Icc 1 n, iteratedDeriv k f (g x) * partialBellFunc g n k x :=
  faaDiBruno_univariate hn (hg.contDiffAt (hDg.mem_nhds hx))
    (hf.contDiffAt (hDf.mem_nhds hgx))

/-! ### Compiled-Source Discrepancy Counterexamples -/

/-- Counterexample on the smooth identity map `id : ℝ → ℝ` showing that setting `B^g_{0,0} = 0`
invalidates the algebraic Bell recurrence at `(n, k) = (1, 1)` and `x = 0`. -/
theorem not_recursion1_if_zero_zero_eq_zero {B00 : ℝ} (hB00 : B00 = 0) :
    partialBellFunc id 1 1 0 ≠
      ∑ i ∈ Finset.Icc 1 (1 - 1 + 1),
        (Nat.choose 0 (i - 1) : ℝ) * iteratedDeriv i (id : ℝ → ℝ) 0 *
          (if 1 - i = 0 ∧ 1 - 1 = 0 then B00 else partialBellFunc id (1 - i) (1 - 1) 0) := by
  rw [partialBellFunc_one_one, deriv_id, Finset.Icc_self, Finset.sum_singleton]
  simp [hB00]

/-- The un-factorialized prefactor `n! / \prod_l (j_l! * (l + 1)^{j_l})` omitting the factorial in
`((l + 1)!)^{j_l}`, used to witness the compiled-source denominator discrepancy at `(3, 1)`. -/
noncomputable def bellAlphaCoeffNoFact {m : ℕ} (n : ℕ) (j : Fin m → ℕ) : ℝ :=
  (n.factorial : ℝ) /
    ∏ l : Fin m, ((j l).factorial : ℝ) * ((l.val + 1 : ℝ) ^ j l)

theorem bellAlphaCoeffNoFact_def {m : ℕ} (n : ℕ) (j : Fin m → ℕ) :
    bellAlphaCoeffNoFact n j =
      (n.factorial : ℝ) /
        ∏ l : Fin m, ((j l).factorial : ℝ) * ((l.val + 1 : ℝ) ^ j l) :=
  rfl

private theorem bellMultiIndices_three_one :
    bellMultiIndices 3 1 = {![0, 0, 1]} := by
  ext j
  rw [mem_bellMultiIndices, Finset.mem_singleton]
  constructor
  · intro ⟨hk, hn⟩
    rw [Fin.sum_univ_three] at hk hn
    change j 0 + j 1 + j 2 = 1 at hk
    change (0 + 1) * j 0 + (1 + 1) * j 1 + (2 + 1) * j 2 = 3 at hn
    ext i; fin_cases i <;> simp <;> omega
  · intro hj; subst hj; simp [Fin.sum_univ_three]

/-- Counterexample on the smooth cubic `x ↦ x ^ 3` at `x = 0` and `(n, k) = (3, 1)`: replacing
`((l + 1)!)^{j_l}` by `(l + 1)^{j_l}` in `\alpha_j` yields `12`, whereas `B^g_{3,1}(0) = 6`. -/
theorem bellAlphaCoeff_no_factorial_ne_partialBellFunc_three_one :
    ContDiff ℝ ∞ (fun x : ℝ ↦ x ^ 3) ∧
      (∑ j ∈ bellMultiIndices 3 1,
        bellAlphaCoeffNoFact 3 j *
          ∏ l : Fin 3, iteratedDeriv (l.val + 1) (fun x : ℝ ↦ x ^ 3) 0 ^ j l) = 12 ∧
      partialBellFunc (fun x : ℝ ↦ x ^ 3) 3 1 0 = 6 ∧
      (∑ j ∈ bellMultiIndices 3 1,
        bellAlphaCoeffNoFact 3 j *
          ∏ l : Fin 3, iteratedDeriv (l.val + 1) (fun x : ℝ ↦ x ^ 3) 0 ^ j l) ≠
        partialBellFunc (fun x : ℝ ↦ x ^ 3) 3 1 0 := by
  have hsmooth : ContDiff ℝ ∞ (fun x : ℝ ↦ x ^ 3) := contDiff_id.pow 3
  have hd3 : iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3) 0 = 6 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  have hsum :
      (∑ j ∈ bellMultiIndices 3 1,
        bellAlphaCoeffNoFact 3 j *
          ∏ l : Fin 3, iteratedDeriv (l.val + 1) (fun x : ℝ ↦ x ^ 3) 0 ^ j l) = 12 := by
    rw [bellMultiIndices_three_one, Finset.sum_singleton, bellAlphaCoeffNoFact_def,
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [hd3]; norm_num
  have hbell : partialBellFunc (fun x : ℝ ↦ x ^ 3) 3 1 0 = 6 := by
    rw [partialBellFunc_apply, partialBellPoly_one (by decide), hd3]
  exact ⟨hsmooth, hsum, hbell, by rw [hsum, hbell]; norm_num⟩

end Papers.arxiv_2312_10491
