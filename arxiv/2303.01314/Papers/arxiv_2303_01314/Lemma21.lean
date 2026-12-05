module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Z. Kiss, Csaba Sándor, Quan-Hui
   Yang, "On monotone increasing representation functions", arXiv:2303.01314,
   https://arxiv.org/abs/2303.01314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.OrderedRep

/-!
# Complement Representation Difference Formula and Counting Bounds

This module formalizes the generating-series identity for the first difference of the `k`-fold
ordered representation function of the complement `Aᶜ` of a set `A ⊆ ℕ` (for `k ≥ 3` and `n ≥ 1`),
together with basic partial-sum counting bounds used in the proofs of the main theorems.

## Main declarations

- `Papers.arxiv_2303_01314.lemma_2_1`: exact first-difference formula for `Set.orderedRep Aᶜ k`
  obtained from the formal power series expansion of `(1 - X) * (Aᶜ.genSeries ℤ) ^ k`.
- `Papers.arxiv_2303_01314.sum_orderedRep_le_natCount_pow`: upper bound
  `∑ s ∈ Finset.range (n + 1), Set.orderedRep A i s ≤ A.natCount n ^ i`.
- `Papers.arxiv_2303_01314.sum_orderedRep_one_eq_natCount`: reversed partial-sum evaluation
  `∑ m ∈ Finset.range (n + 1), Set.orderedRep A 1 (n - m) = A.natCount n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_01314

private lemma coeff_one_sub_X_mul (f : PowerSeries ℤ) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff n f - PowerSeries.coeff (n - 1) f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, Nat.add_sub_cancel]

private lemma one_sub_X_mul_genSeries_univ_pow (m : ℕ) :
    (1 - PowerSeries.X) * ((Set.univ : Set ℕ).genSeries ℤ) ^ (m + 1) =
      ((Set.univ : Set ℕ).genSeries ℤ) ^ m := by
  rw [pow_succ', ← mul_assoc, Set.one_sub_X_mul_genSeries_univ, one_mul]

private lemma one_sub_X_mul_genSeries_compl_pow (A : Set ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (1 - PowerSeries.X) * (Aᶜ : Set ℕ).genSeries ℤ ^ k =
      ((Set.univ : Set ℕ).genSeries ℤ) ^ (k - 1) +
        (∑ i ∈ Finset.Icc 1 (k - 2),
          PowerSeries.C ((k.choose i : ℤ) * (-1 : ℤ) ^ i) *
            (((Set.univ : Set ℕ).genSeries ℤ) ^ (k - i - 1) * (A.genSeries ℤ) ^ i)) +
        PowerSeries.C ((-1 : ℤ) ^ (k - 1) * (k : ℤ)) * (A.genSeries ℤ) ^ (k - 1) +
        PowerSeries.C ((-1 : ℤ) ^ k) * ((1 - PowerSeries.X) * (A.genSeries ℤ) ^ k) := by
  set U : PowerSeries ℤ := (Set.univ : Set ℕ).genSeries ℤ
  set G : PowerSeries ℤ := A.genSeries ℤ
  have hbinom : (U - G) ^ k =
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.C ((k.choose i : ℤ) * (-1 : ℤ) ^ i) * (U ^ (k - i) * G ^ i) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow, map_mul, map_natCast, map_pow, map_neg, map_one]
    ring
  rw [Set.genSeries_compl_eq, hbinom, Finset.mul_sum]
  have hmul : ∀ i ∈ Finset.range (k + 1),
      (1 - PowerSeries.X) *
          (PowerSeries.C ((k.choose i : ℤ) * (-1 : ℤ) ^ i) * (U ^ (k - i) * G ^ i)) =
        PowerSeries.C ((k.choose i : ℤ) * (-1 : ℤ) ^ i) *
          (((1 - PowerSeries.X) * U ^ (k - i)) * G ^ i) := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hmul]
  have hsplit : ∀ f : ℕ → PowerSeries ℤ,
      ∑ i ∈ Finset.range (k + 1), f i =
        f 0 + (∑ i ∈ Finset.Icc 1 (k - 2), f i) + f (k - 1) + f k := by
    intro f
    rw [Finset.sum_range_succ]
    have h1 : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
    rw [h1, Finset.sum_range_succ]
    have h2 : Finset.range (k - 1) = insert 0 (Finset.Icc 1 (k - 2)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [h2, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (k - 2))]
  rw [hsplit]
  have hterm0 :
      PowerSeries.C ((k.choose 0 : ℤ) * (-1 : ℤ) ^ 0) *
          (((1 - PowerSeries.X) * U ^ (k - 0)) * G ^ 0) =
        U ^ (k - 1) := by
    have hU0 : (1 - PowerSeries.X) * U ^ k = U ^ (k - 1) := by
      calc (1 - PowerSeries.X) * U ^ k
          = (1 - PowerSeries.X) * U ^ ((k - 1) + 1) := by congr 2; omega
        _ = U ^ (k - 1) := one_sub_X_mul_genSeries_univ_pow (k - 1)
    rw [Nat.choose_zero_right, pow_zero, Nat.sub_zero, pow_zero, mul_one, Nat.cast_one,
      mul_one, map_one, one_mul, hU0]
  have hterm_mid :
      ∑ i ∈ Finset.Icc 1 (k - 2),
          PowerSeries.C ((k.choose i : ℤ) * (-1 : ℤ) ^ i) *
            (((1 - PowerSeries.X) * U ^ (k - i)) * G ^ i) =
        ∑ i ∈ Finset.Icc 1 (k - 2),
          PowerSeries.C ((k.choose i : ℤ) * (-1 : ℤ) ^ i) * (U ^ (k - i - 1) * G ^ i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hUi : (1 - PowerSeries.X) * U ^ (k - i) = U ^ (k - i - 1) := by
      calc (1 - PowerSeries.X) * U ^ (k - i)
          = (1 - PowerSeries.X) * U ^ ((k - i - 1) + 1) := by congr 2; omega
        _ = U ^ (k - i - 1) := one_sub_X_mul_genSeries_univ_pow (k - i - 1)
    rw [hUi]
  have hterm_km1 :
      PowerSeries.C ((k.choose (k - 1) : ℤ) * (-1 : ℤ) ^ (k - 1)) *
          (((1 - PowerSeries.X) * U ^ (k - (k - 1))) * G ^ (k - 1)) =
        PowerSeries.C ((-1 : ℤ) ^ (k - 1) * (k : ℤ)) * G ^ (k - 1) := by
    have hchoose : k.choose (k - 1) = k := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      simp [Nat.choose_succ_self_right]
    have hsub1 : k - (k - 1) = 1 := by omega
    rw [hchoose, mul_comm (k : ℤ), hsub1, pow_one, Set.one_sub_X_mul_genSeries_univ, one_mul]
  have hterm_k :
      PowerSeries.C ((k.choose k : ℤ) * (-1 : ℤ) ^ k) *
          (((1 - PowerSeries.X) * U ^ (k - k)) * G ^ k) =
        PowerSeries.C ((-1 : ℤ) ^ k) * ((1 - PowerSeries.X) * G ^ k) := by
    rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  rw [hterm0, hterm_mid, hterm_km1, hterm_k]

/-- Exact first-difference formula for the `k`-fold ordered representation function of `Aᶜ`
for `k ≥ 3` and `n ≥ 1`, proved via formal power series coefficient extraction from
`(1 - X) * (Aᶜ.genSeries ℤ) ^ k`. -/
theorem lemma_2_1 (A : Set ℕ) {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    (Set.orderedRep Aᶜ k n : ℤ) - Set.orderedRep Aᶜ k (n - 1) =
      ((n + k - 2).choose (k - 2) : ℤ) +
      (∑ i ∈ Finset.Icc 1 (k - 2),
        (k.choose i : ℤ) * (-1 : ℤ) ^ i *
          ∑ m ∈ Finset.range (n + 1),
            (((m + k - i - 2).choose (k - i - 2) : ℤ) *
              (Set.orderedRep A i (n - m) : ℤ))) +
      (-1 : ℤ) ^ (k - 1) * (k : ℤ) * (Set.orderedRep A (k - 1) n : ℤ) +
      (-1 : ℤ) ^ k * ((Set.orderedRep A k n : ℤ) - Set.orderedRep A k (n - 1)) := by
  have hc := congrArg (PowerSeries.coeff n) (one_sub_X_mul_genSeries_compl_pow A hk)
  rw [coeff_one_sub_X_mul _ hn, Set.coeff_genSeries_pow, Set.coeff_genSeries_pow] at hc
  rw [hc, map_add, map_add, map_add, map_sum]
  have h0 : PowerSeries.coeff n (((Set.univ : Set ℕ).genSeries ℤ) ^ (k - 1)) =
      ((n + k - 2).choose (k - 2) : ℤ) := by
    rw [Set.coeff_genSeries_pow, Set.orderedRep_univ (k - 1) (by omega) n]
    rw [show n + (k - 1) - 1 = n + k - 2 by omega, show k - 1 - 1 = k - 2 by omega]
  have hmid :
      (∑ i ∈ Finset.Icc 1 (k - 2),
        PowerSeries.coeff n
          (PowerSeries.C ((k.choose i : ℤ) * (-1 : ℤ) ^ i) *
            (((Set.univ : Set ℕ).genSeries ℤ) ^ (k - i - 1) * (A.genSeries ℤ) ^ i))) =
      ∑ i ∈ Finset.Icc 1 (k - 2),
        (k.choose i : ℤ) * (-1 : ℤ) ^ i *
          ∑ m ∈ Finset.range (n + 1),
            (((m + k - i - 2).choose (k - i - 2) : ℤ) *
              (Set.orderedRep A i (n - m) : ℤ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_eq_cauchyConv, TauCeti.cauchyConv_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Set.coeff_genSeries_pow, Set.coeff_genSeries_pow,
      Set.orderedRep_univ (k - i - 1) (by omega) m]
    rw [show m + (k - i - 1) - 1 = m + k - i - 2 by omega,
      show k - i - 1 - 1 = k - i - 2 by omega]
  have hkm1 :
      PowerSeries.coeff n
          (PowerSeries.C ((-1 : ℤ) ^ (k - 1) * (k : ℤ)) * (A.genSeries ℤ) ^ (k - 1)) =
        (-1 : ℤ) ^ (k - 1) * (k : ℤ) * (Set.orderedRep A (k - 1) n : ℤ) := by
    rw [PowerSeries.coeff_C_mul, Set.coeff_genSeries_pow]
  have hk_term :
      PowerSeries.coeff n
          (PowerSeries.C ((-1 : ℤ) ^ k) * ((1 - PowerSeries.X) * (A.genSeries ℤ) ^ k)) =
        (-1 : ℤ) ^ k * ((Set.orderedRep A k n : ℤ) - Set.orderedRep A k (n - 1)) := by
    rw [PowerSeries.coeff_C_mul, coeff_one_sub_X_mul _ hn, Set.coeff_genSeries_pow,
      Set.coeff_genSeries_pow]
  rw [h0, hmid, hkm1, hk_term]

/-- Upper bound on the partial sum of `i`-fold ordered representations of `A` up to `n` by
`A.natCount n ^ i`. -/
theorem sum_orderedRep_le_natCount_pow (A : Set ℕ) (i n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), Set.orderedRep A i s ≤ A.natCount n ^ i := by
  classical
  let F : Finset ℕ := (Finset.Iic n).filter (· ∈ A)
  let P : Finset (Fin i → ℕ) := Fintype.piFinset fun _ : Fin i ↦ F
  let S : Finset (Fin i → ℕ) := P.filter fun f ↦ ∑ j, f j ≤ n
  have hP : P.card = A.natCount n ^ i := by
    rw [Fintype.card_piFinset_const, Set.natCount_eq_card_filter]
  have hS_le : S.card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hmaps : ∀ f ∈ S, (∑ j, f j) ∈ Finset.range (n + 1) := by
    intro f hf
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.mem_filter.mp hf).2
  have hfib : S.card = ∑ s ∈ Finset.range (n + 1), Set.orderedRep A i s := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hs
    rw [Set.orderedRep_eq_card_filter]
    congr 1
    ext f
    simp only [S, P, F, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    refine ⟨fun ⟨⟨hfA, _⟩, hsum⟩ ↦ ⟨fun j ↦ ⟨?_, (hfA j).2⟩, hsum⟩,
      fun ⟨hfA, hsum⟩ ↦ ⟨⟨fun j ↦ ⟨(hfA j).1.trans hs, (hfA j).2⟩, hsum.le.trans hs⟩, hsum⟩⟩
    exact hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Reversed partial sum of the `1`-fold ordered representation function equals `A.natCount n`. -/
theorem sum_orderedRep_one_eq_natCount (A : Set ℕ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), Set.orderedRep A 1 (n - m) = A.natCount n := by
  classical
  have hrefl := Finset.sum_range_reflect (fun m ↦ Set.orderedRep A 1 m) (n + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [hrefl]
  simp only [Set.orderedRep_one, Set.natCount_eq_sum_indicator]

end Papers.arxiv_2303_01314
