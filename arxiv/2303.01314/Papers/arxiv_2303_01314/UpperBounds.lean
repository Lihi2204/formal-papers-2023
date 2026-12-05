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

public import Papers.arxiv_2303_01314.Lemma21
public import Papers.arxiv_2303_01314.Lemma22
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for Eventually Strictly Increasing Complement Representation Functions

This module formalizes the sufficient counting-function upper bounds ensuring that the `k`-fold
ordered representation function `Set.orderedRep Aᶜ k` of the complement of `A ⊆ ℕ` is eventually
strictly increasing:

- `Papers.arxiv_2303_01314.theorem_1_1`: general threshold
  `A(n) ≤ n^((k-2)/(k-1)) / (k-2)!^(1/(k-1)) - 2` for all `k ≥ 3`.
- `Papers.arxiv_2303_01314.corollary_1_2`: specialization to `k = 3`, `A(n) ≤ √n - 2`.
- `Papers.arxiv_2303_01314.theorem_1_3`: sharpened `k = 3` threshold `A(n) ≤ (2 / √3) √n - 2`
  via the L-shaped upper bound on `Set.orderedRep A 3`.
- `Papers.arxiv_2303_01314.theorem_1_3_witness_infinite`: non-vacuity witness exhibiting an
  infinite set `A = {m ^ 2 | m ≥ 3}` whose complement has eventually strictly increasing 3-fold
  ordered representation function.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_01314

private lemma strictMonoOn_Ici_of_forall_lt {f : ℕ → ℕ} {N : ℕ}
    (h : ∀ n ≥ N, f n < f (n + 1)) : StrictMonoOn f (Set.Ici N) := by
  intro a ha b hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact h a ha
  | succ d ih =>
    have hprev : f a < f (a + d + 1) :=
      ih (by simp only [Set.mem_Ici] at ha ⊢; omega) (by omega)
    exact hprev.trans (h (a + d + 1) (by simp only [Set.mem_Ici] at ha; omega))

private lemma strictMonoOn_Ici_of_eventually_diff_pos {f : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (f n : ℝ) - (f (n - 1) : ℝ)) :
    ∃ N : ℕ, StrictMonoOn f (Set.Ici N) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨N, strictMonoOn_Ici_of_forall_lt fun n hn ↦ ?_⟩
  have hpos := hN (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hpos
  exact Nat.cast_lt (α := ℝ).mp (by linarith)

private lemma pow_le_descFactorial_add (n r : ℕ) : n ^ r ≤ (n + r).descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show n + (r + 1) = (n + r) + 1 by omega, Nat.succ_descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

private lemma pow_div_factorial_le_choose (n r : ℕ) :
    (n : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ ((n + r).choose r : ℝ) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [div_le_iff₀ hfac_pos]
  have hnat : n ^ r ≤ (n + r).choose r * Nat.factorial r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_le_descFactorial_add n r
  exact_mod_cast hnat

private lemma choose_le_pow_self (a b : ℕ) : a.choose b ≤ a ^ b := by
  have h1 : b.factorial * a.choose b = a.descFactorial b :=
    (Nat.descFactorial_eq_factorial_mul_choose a b).symm
  have h2 : a.choose b ≤ b.factorial * a.choose b :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
  exact h2.trans (h1 ▸ Nat.descFactorial_le_pow a b)

private lemma theorem_1_1_three {A : Set ℕ}
    (hA : ∀ᶠ n : ℕ in Filter.atTop, (A.natCount n : ℝ) ≤ Real.sqrt (n : ℝ) - 2) :
    ∃ N : ℕ, StrictMonoOn (Set.orderedRep Aᶜ 3) (Set.Ici N) := by
  apply strictMonoOn_Ici_of_eventually_diff_pos
  filter_upwards [hA, Filter.eventually_ge_atTop 1] with n hAn hn
  have hge_int := Set.orderedRep_compl_three_succ_sub_ge A (n - 1)
  have hsub : n - 1 + 1 = n := by omega
  have hsub2 : n - 1 + 2 = n + 1 := by omega
  rw [hsub] at hge_int
  have hge : ((n : ℝ) + 1) - 3 * (A.natCount n : ℝ) - (A.natCount n : ℝ) ^ 2 ≤
      (Set.orderedRep Aᶜ 3 n : ℝ) - (Set.orderedRep Aᶜ 3 (n - 1) : ℝ) := by
    have hcast : (((n - 1 : ℕ) : ℝ) + 2) - 3 * (A.natCount n : ℝ) - (A.natCount n : ℝ) ^ 2 ≤
        (Set.orderedRep Aᶜ 3 n : ℝ) - (Set.orderedRep Aᶜ 3 (n - 1) : ℝ) := by
      exact_mod_cast hge_int
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by
      rw [Nat.cast_sub hn]
      ring
    linarith
  set B : ℝ := Real.sqrt (n : ℝ) - 2
  have ha0 : (0 : ℝ) ≤ (A.natCount n : ℝ) := Nat.cast_nonneg _
  have hsq : (A.natCount n : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ ha0 hAn 2
  have hBsq : B ^ 2 = (n : ℝ) - 4 * Real.sqrt (n : ℝ) + 4 := by
    dsimp only [B]
    have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  linarith

private lemma theorem_1_1_ge_four {k : ℕ} (hk : 4 ≤ k) {A : Set ℕ}
    (hA : ∀ᶠ n : ℕ in Filter.atTop,
      (A.natCount n : ℝ) ≤
        (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) /
          ((Nat.factorial (k - 2) : ℝ) ^ (1 / ((k : ℝ) - 1))) - 2) :
    ∃ N : ℕ, StrictMonoOn (Set.orderedRep Aᶜ k) (Set.Ici N) := by
  apply strictMonoOn_Ici_of_eventually_diff_pos
  set α : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  set F : ℝ := (Nat.factorial (k - 2) : ℝ)
  set C : ℝ := (F ^ (1 / ((k : ℝ) - 1)))⁻¹
  set β : ℝ := ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hF_pos : (0 : ℝ) < F := Nat.cast_pos.mpr (Nat.factorial_pos (k - 2))
  have hC_pos : (0 : ℝ) < C := by
    dsimp only [C]
    positivity
  have hC_pow : C ^ (k - 1) = F⁻¹ := by
    dsimp only [C]
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hF_pos.le]
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hkm1_cast, one_div_mul_cancel hkm1_pos.ne', Real.rpow_one]
  set M : ℝ :=
    (∑ i ∈ Finset.Icc 1 (k - 2), (k.choose i : ℝ) * (2 : ℝ) ^ (k - i - 2) * C ^ i) +
      (k : ℝ) * C ^ (k - 2) + (1 / 4 : ℝ) * C ^ (k - 3)
  have hM_nonneg : (0 : ℝ) ≤ M := by
    dsimp only [M]
    have hsum_nn :
        (0 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 (k - 2),
          (k.choose i : ℝ) * (2 : ℝ) ^ (k - i - 2) * C ^ i :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    positivity
  set R : ℝ := 4 * F * M + 1
  have hR_pos : (0 : ℝ) < R := by
    dsimp only [R]
    positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (R ^ (k - 1))
  filter_upwards [hA, Filter.eventually_ge_atTop k, Filter.eventually_ge_atTop N₁]
    with n hAn hnk hnN₁
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hAn_le : (A.natCount n : ℝ) ≤ C * (n : ℝ) ^ α := by
    have hdiv : (n : ℝ) ^ α / F ^ (1 / ((k : ℝ) - 1)) = C * (n : ℝ) ^ α := by
      rw [div_eq_inv_mul]
    linarith
  have hA0 : (0 : ℝ) ≤ (A.natCount n : ℝ) := Nat.cast_nonneg _
  have hdiff_eq :
      (Set.orderedRep Aᶜ k n : ℝ) - (Set.orderedRep Aᶜ k (n - 1) : ℝ) =
        ((n + k - 2).choose (k - 2) : ℝ) +
        (∑ i ∈ Finset.Icc 1 (k - 2),
          (k.choose i : ℝ) * (-1 : ℝ) ^ i *
            ∑ m ∈ Finset.range (n + 1),
              (((m + k - i - 2).choose (k - i - 2) : ℝ) *
                (Set.orderedRep A i (n - m) : ℝ))) +
        (-1 : ℝ) ^ (k - 1) * (k : ℝ) * (Set.orderedRep A (k - 1) n : ℝ) +
        (-1 : ℝ) ^ k * ((Set.orderedRep A k n : ℝ) - (Set.orderedRep A k (n - 1) : ℝ)) := by
    have h21 := lemma_2_1 A (by omega : 3 ≤ k) hn1
    exact_mod_cast h21
  have hmain : (n : ℝ) ^ (k - 2) / F ≤ ((n + k - 2).choose (k - 2) : ℝ) := by
    have h := pow_div_factorial_le_choose n (k - 2)
    rwa [show n + (k - 2) = n + k - 2 by omega] at h
  have hrpow_km1 : ((n : ℝ) ^ α) ^ (k - 1) = (n : ℝ) ^ (k - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hkm2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    have hexp : α * ((k - 1 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) := by
      dsimp only [α]
      rw [hkm1_cast, hkm2_cast, div_mul_cancel₀ _ hkm1_pos.ne']
    rw [hexp, Real.rpow_natCast]
  have hlast :
      -((3 / 4 : ℝ) * ((n : ℝ) ^ (k - 2) / F) + (1 / 4 : ℝ) * C ^ (k - 3) * (n : ℝ) ^ β) ≤
        (-1 : ℝ) ^ k * ((Set.orderedRep A k n : ℝ) - (Set.orderedRep A k (n - 1) : ℝ)) := by
    have hbound_n := orderedRep_le_three_fourths_natCount_pow A (by omega : 3 ≤ k) n
    have hbound_nm1 :
        (Set.orderedRep A k (n - 1) : ℝ) ≤
          (3 / 4 : ℝ) * (A.natCount n : ℝ) ^ (k - 1) +
            (1 / 4 : ℝ) * (A.natCount n : ℝ) ^ (k - 3) := by
      have h0 := orderedRep_le_three_fourths_natCount_pow A (by omega : 3 ≤ k) (n - 1)
      have hmono : (A.natCount (n - 1) : ℝ) ≤ (A.natCount n : ℝ) := by
        exact_mod_cast Set.natCount_mono A (Nat.sub_le n 1)
      have hp1 : (A.natCount (n - 1) : ℝ) ^ (k - 1) ≤ (A.natCount n : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hmono (k - 1)
      have hp3 : (A.natCount (n - 1) : ℝ) ^ (k - 3) ≤ (A.natCount n : ℝ) ^ (k - 3) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hmono (k - 3)
      linarith
    have hneg_ge :
        -((3 / 4 : ℝ) * (A.natCount n : ℝ) ^ (k - 1) +
            (1 / 4 : ℝ) * (A.natCount n : ℝ) ^ (k - 3)) ≤
          (-1 : ℝ) ^ k * ((Set.orderedRep A k n : ℝ) - (Set.orderedRep A k (n - 1) : ℝ)) := by
      rcases Nat.even_or_odd k with hk_even | hk_odd
      · rw [Even.neg_one_pow hk_even, one_mul]
        have hnn : (0 : ℝ) ≤ (Set.orderedRep A k n : ℝ) := Nat.cast_nonneg _
        linarith
      · rw [Odd.neg_one_pow hk_odd]
        have hnn : (0 : ℝ) ≤ (Set.orderedRep A k (n - 1) : ℝ) := Nat.cast_nonneg _
        linarith
    have hp1 : (A.natCount n : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (k - 2) / F := by
      calc (A.natCount n : ℝ) ^ (k - 1)
          ≤ (C * (n : ℝ) ^ α) ^ (k - 1) := pow_le_pow_left₀ hA0 hAn_le (k - 1)
        _ = C ^ (k - 1) * ((n : ℝ) ^ α) ^ (k - 1) := mul_pow _ _ _
        _ = F⁻¹ * (n : ℝ) ^ (k - 2) := by rw [hC_pow, hrpow_km1]
        _ = (n : ℝ) ^ (k - 2) / F := by rw [div_eq_inv_mul]
    have hp3 : (A.natCount n : ℝ) ^ (k - 3) ≤ C ^ (k - 3) * (n : ℝ) ^ β := by
      have hexp : ((k - 3 : ℕ) : ℝ) * α ≤ β := by
        have hkm3_cast : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_ofNat]
        dsimp only [α, β]
        rw [hkm3_cast, mul_div_assoc']
        have hdiff :
            ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) - ((k : ℝ) - 3) * ((k : ℝ) - 2) / ((k : ℝ) - 1) =
              (2 * (k : ℝ) - 5) / ((k : ℝ) - 1) := by
          field_simp [hkm1_pos.ne']
          ring
        have hpos : (0 : ℝ) ≤ (2 * (k : ℝ) - 5) / ((k : ℝ) - 1) := by
          apply div_nonneg <;> linarith
        linarith
      calc (A.natCount n : ℝ) ^ (k - 3)
          ≤ (C * (n : ℝ) ^ α) ^ (k - 3) := pow_le_pow_left₀ hA0 hAn_le (k - 3)
        _ = C ^ (k - 3) * ((n : ℝ) ^ α) ^ (k - 3) := mul_pow _ _ _
        _ = C ^ (k - 3) * (n : ℝ) ^ (α * ((k - 3 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ α), ← Real.rpow_mul hn_pos.le]
        _ = C ^ (k - 3) * (n : ℝ) ^ (((k - 3 : ℕ) : ℝ) * α) := by rw [mul_comm α]
        _ ≤ C ^ (k - 3) * (n : ℝ) ^ β := by
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn_ge_one hexp) (by positivity)
    linarith
  have hpen :
      -((k : ℝ) * C ^ (k - 2) * (n : ℝ) ^ β) ≤
        (-1 : ℝ) ^ (k - 1) * (k : ℝ) * (Set.orderedRep A (k - 1) n : ℝ) := by
    have hrep : (Set.orderedRep A (k - 1) n : ℝ) ≤ (A.natCount n : ℝ) ^ (k - 2) := by
      have h := Set.orderedRep_succ_le_natCount_pow A (k - 2) n
      rw [show k - 2 + 1 = k - 1 by omega] at h
      exact_mod_cast h
    have hexp : ((k - 2 : ℕ) : ℝ) * α ≤ β := by
      have hkm2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
      dsimp only [α, β]
      rw [hkm2_cast]
      have hdiff :
          ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) - ((k : ℝ) - 2) * (((k : ℝ) - 2) / ((k : ℝ) - 1)) =
            ((k : ℝ) - 3) / ((k : ℝ) - 1) := by
        field_simp [hkm1_pos.ne']
        ring
      have hpos : (0 : ℝ) ≤ ((k : ℝ) - 3) / ((k : ℝ) - 1) := by
        apply div_nonneg <;> linarith
      linarith
    have hpow : (A.natCount n : ℝ) ^ (k - 2) ≤ C ^ (k - 2) * (n : ℝ) ^ β := by
      calc (A.natCount n : ℝ) ^ (k - 2)
          ≤ (C * (n : ℝ) ^ α) ^ (k - 2) := pow_le_pow_left₀ hA0 hAn_le (k - 2)
        _ = C ^ (k - 2) * ((n : ℝ) ^ α) ^ (k - 2) := mul_pow _ _ _
        _ = C ^ (k - 2) * (n : ℝ) ^ (α * ((k - 2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ α), ← Real.rpow_mul hn_pos.le]
        _ = C ^ (k - 2) * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) * α) := by rw [mul_comm α]
        _ ≤ C ^ (k - 2) * (n : ℝ) ^ β :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn_ge_one hexp) (by positivity)
    have hsign : (-1 : ℝ) ≤ (-1 : ℝ) ^ (k - 1) := by
      rcases Nat.even_or_odd (k - 1) with he | ho
      · rw [Even.neg_one_pow he]; norm_num
      · rw [Odd.neg_one_pow ho]
    have hnn : (0 : ℝ) ≤ (k : ℝ) * (Set.orderedRep A (k - 1) n : ℝ) := by positivity
    calc -((k : ℝ) * C ^ (k - 2) * (n : ℝ) ^ β)
        ≤ -((k : ℝ) * (Set.orderedRep A (k - 1) n : ℝ)) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith [hrep, hpow]
      _ = (-1 : ℝ) * ((k : ℝ) * (Set.orderedRep A (k - 1) n : ℝ)) := by ring
      _ ≤ (-1 : ℝ) ^ (k - 1) * ((k : ℝ) * (Set.orderedRep A (k - 1) n : ℝ)) :=
          mul_le_mul_of_nonneg_right hsign hnn
      _ = (-1 : ℝ) ^ (k - 1) * (k : ℝ) * (Set.orderedRep A (k - 1) n : ℝ) := by ring
  have hmid :
      -(∑ i ∈ Finset.Icc 1 (k - 2),
          (k.choose i : ℝ) * (2 : ℝ) ^ (k - i - 2) * C ^ i) * (n : ℝ) ^ β ≤
        ∑ i ∈ Finset.Icc 1 (k - 2),
          (k.choose i : ℝ) * (-1 : ℝ) ^ i *
            ∑ m ∈ Finset.range (n + 1),
              (((m + k - i - 2).choose (k - i - 2) : ℝ) *
                (Set.orderedRep A i (n - m) : ℝ)) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hinner_nat :
        ∑ m ∈ Finset.range (n + 1),
          (m + k - i - 2).choose (k - i - 2) * Set.orderedRep A i (n - m) ≤
            (n + k - i - 2).choose (k - i - 2) * A.natCount n ^ i := by
      calc ∑ m ∈ Finset.range (n + 1),
              (m + k - i - 2).choose (k - i - 2) * Set.orderedRep A i (n - m)
          ≤ ∑ m ∈ Finset.range (n + 1),
              (n + k - i - 2).choose (k - i - 2) * Set.orderedRep A i (n - m) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Finset.mem_range] at hm
            exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))
        _ = (n + k - i - 2).choose (k - i - 2) *
              ∑ m ∈ Finset.range (n + 1), Set.orderedRep A i (n - m) := by
            rw [← Finset.mul_sum]
        _ = (n + k - i - 2).choose (k - i - 2) *
              ∑ s ∈ Finset.range (n + 1), Set.orderedRep A i s := by
            have hrefl := Finset.sum_range_reflect (fun m ↦ Set.orderedRep A i m) (n + 1)
            simp only [Nat.add_sub_cancel] at hrefl
            rw [hrefl]
        _ ≤ (n + k - i - 2).choose (k - i - 2) * A.natCount n ^ i :=
            Nat.mul_le_mul_left _ (sum_orderedRep_le_natCount_pow A i n)
    have hchoose_nat : (n + k - i - 2).choose (k - i - 2) ≤ (2 * n) ^ (k - i - 2) :=
      (choose_le_pow_self _ _).trans (Nat.pow_le_pow_left (by omega) _)
    have hinner :
        ∑ m ∈ Finset.range (n + 1),
          (((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (n - m) : ℝ)) ≤
            (2 : ℝ) ^ (k - i - 2) * C ^ i * (n : ℝ) ^ β := by
      have h1 :
          ∑ m ∈ Finset.range (n + 1),
            (((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (n - m) : ℝ)) ≤
              ((2 * n) ^ (k - i - 2) : ℕ) * (A.natCount n : ℝ) ^ i := by
        have hnat := hinner_nat.trans (Nat.mul_le_mul_right _ hchoose_nat)
        exact_mod_cast hnat
      have hexp : ((k - i - 2 : ℕ) : ℝ) + (i : ℝ) * α ≤ β := by
        have hkmi_cast : ((k - i - 2 : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ k - i), Nat.cast_sub (by omega : i ≤ k),
            Nat.cast_ofNat]
        have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
        dsimp only [α, β]
        rw [hkmi_cast]
        have hdiff :
            ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) -
              (((k : ℝ) - (i : ℝ) - 2) + (i : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1))) =
              ((i : ℝ) - 1) / ((k : ℝ) - 1) := by
          field_simp [hkm1_pos.ne']
          ring
        have hpos : (0 : ℝ) ≤ ((i : ℝ) - 1) / ((k : ℝ) - 1) := by
          apply div_nonneg <;> linarith
        linarith
      calc ∑ m ∈ Finset.range (n + 1),
              (((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (n - m) : ℝ))
          ≤ ((2 * n) ^ (k - i - 2) : ℕ) * (A.natCount n : ℝ) ^ i := h1
        _ ≤ (2 : ℝ) ^ (k - i - 2) * (n : ℝ) ^ (k - i - 2) * (C * (n : ℝ) ^ α) ^ i := by
            push_cast
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hAn_le i) (by positivity)
        _ = (2 : ℝ) ^ (k - i - 2) * C ^ i *
              ((n : ℝ) ^ ((k - i - 2 : ℕ) : ℝ) * ((n : ℝ) ^ α) ^ i) := by
            rw [mul_pow, Real.rpow_natCast]
            ring
        _ = (2 : ℝ) ^ (k - i - 2) * C ^ i *
              (n : ℝ) ^ (((k - i - 2 : ℕ) : ℝ) + (i : ℝ) * α) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ α) i, ← Real.rpow_mul hn_pos.le,
              mul_comm α (i : ℝ), ← Real.rpow_add hn_pos]
        _ ≤ (2 : ℝ) ^ (k - i - 2) * C ^ i * (n : ℝ) ^ β :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn_ge_one hexp) (by positivity)
    have hsign : (-1 : ℝ) ≤ (-1 : ℝ) ^ i := by
      rcases Nat.even_or_odd i with he | ho
      · rw [Even.neg_one_pow he]; norm_num
      · rw [Odd.neg_one_pow ho]
    have hnn :
        (0 : ℝ) ≤ (k.choose i : ℝ) *
          ∑ m ∈ Finset.range (n + 1),
            (((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (n - m) : ℝ)) := by
      have hs :
          (0 : ℝ) ≤ ∑ m ∈ Finset.range (n + 1),
            (((m + k - i - 2).choose (k - i - 2) : ℝ) * (Set.orderedRep A i (n - m) : ℝ)) :=
        Finset.sum_nonneg fun m _ ↦ by positivity
      positivity
    calc -((k.choose i : ℝ) * (2 : ℝ) ^ (k - i - 2) * C ^ i * (n : ℝ) ^ β)
        ≤ -((k.choose i : ℝ) *
            ∑ m ∈ Finset.range (n + 1),
              (((m + k - i - 2).choose (k - i - 2) : ℝ) *
                (Set.orderedRep A i (n - m) : ℝ))) := by
          have hch : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
          nlinarith [hinner]
      _ = (-1 : ℝ) * ((k.choose i : ℝ) *
            ∑ m ∈ Finset.range (n + 1),
              (((m + k - i - 2).choose (k - i - 2) : ℝ) *
                (Set.orderedRep A i (n - m) : ℝ))) := by ring
      _ ≤ (-1 : ℝ) ^ i * ((k.choose i : ℝ) *
            ∑ m ∈ Finset.range (n + 1),
              (((m + k - i - 2).choose (k - i - 2) : ℝ) *
                (Set.orderedRep A i (n - m) : ℝ))) :=
          mul_le_mul_of_nonneg_right hsign hnn
      _ = (k.choose i : ℝ) * (-1 : ℝ) ^ i *
            ∑ m ∈ Finset.range (n + 1),
              (((m + k - i - 2).choose (k - i - 2) : ℝ) *
                (Set.orderedRep A i (n - m) : ℝ)) := by ring
  have hcombined :
      (1 / (4 * F)) * (n : ℝ) ^ (k - 2) - M * (n : ℝ) ^ β ≤
        (Set.orderedRep Aᶜ k n : ℝ) - (Set.orderedRep Aᶜ k (n - 1) : ℝ) := by
    have hcoeff :
        (n : ℝ) ^ (k - 2) / F - (3 / 4 : ℝ) * ((n : ℝ) ^ (k - 2) / F) =
          (1 / (4 * F)) * (n : ℝ) ^ (k - 2) := by
      field_simp [hF_pos.ne']
      ring
    have hM_eq :
        M * (n : ℝ) ^ β =
          (∑ i ∈ Finset.Icc 1 (k - 2),
              (k.choose i : ℝ) * (2 : ℝ) ^ (k - i - 2) * C ^ i) * (n : ℝ) ^ β +
            (k : ℝ) * C ^ (k - 2) * (n : ℝ) ^ β +
            (1 / 4 : ℝ) * C ^ (k - 3) * (n : ℝ) ^ β := by
      dsimp only [M]
      ring
    linarith [hdiff_eq, hmain, hlast, hpen, hmid, hcoeff, hM_eq]
  have hfactor :
      (1 / (4 * F)) * (n : ℝ) ^ (k - 2) - M * (n : ℝ) ^ β =
        (n : ℝ) ^ β * ((1 / (4 * F)) * (n : ℝ) ^ (1 / ((k : ℝ) - 1)) - M) := by
    have hpow_split : (n : ℝ) ^ (k - 2) = (n : ℝ) ^ β * (n : ℝ) ^ (1 / ((k : ℝ) - 1)) := by
      rw [← Real.rpow_add hn_pos]
      have hkm2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
      have hexp : β + 1 / ((k : ℝ) - 1) = ((k - 2 : ℕ) : ℝ) := by
        dsimp only [β]
        rw [hkm2_cast]
        ring
      rw [hexp, Real.rpow_natCast]
    rw [hpow_split]
    ring
  have hRn : R < (n : ℝ) ^ (1 / ((k : ℝ) - 1)) := by
    have hlt : R ^ (k - 1) < (n : ℝ) := hN₁.trans_le (by exact_mod_cast hnN₁)
    have hrpow_lt := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ R ^ (k - 1)) hlt
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) - 1))
    have hR_eq : (R ^ (k - 1)) ^ (1 / ((k : ℝ) - 1)) = R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hkm1_cast, mul_one_div_cancel hkm1_pos.ne', Real.rpow_one]
    rwa [hR_eq] at hrpow_lt
  have hpos_inner : (0 : ℝ) < (1 / (4 * F)) * (n : ℝ) ^ (1 / ((k : ℝ) - 1)) - M := by
    have h4F : (0 : ℝ) < 4 * F := by positivity
    have h1 : 4 * F * M < (n : ℝ) ^ (1 / ((k : ℝ) - 1)) := by
      dsimp only [R] at hRn
      linarith
    have h2 : M < (1 / (4 * F)) * (n : ℝ) ^ (1 / ((k : ℝ) - 1)) := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ h4F]
      linarith
    linarith
  have hpos_outer : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hprod_pos :
      (0 : ℝ) < (n : ℝ) ^ β * ((1 / (4 * F)) * (n : ℝ) ^ (1 / ((k : ℝ) - 1)) - M) :=
    mul_pos hpos_outer hpos_inner
  linarith

/-- If `k ≥ 3` and the counting function of `A ⊆ ℕ` eventually satisfies
`A(n) ≤ n^((k-2)/(k-1)) / (k-2)!^(1/(k-1)) - 2`, then the `k`-fold ordered representation function
of `Aᶜ` is eventually strictly increasing. -/
theorem theorem_1_1 {k : ℕ} (hk : 3 ≤ k) {A : Set ℕ}
    (hA : ∀ᶠ n : ℕ in Filter.atTop,
      (A.natCount n : ℝ) ≤
        (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) /
          ((Nat.factorial (k - 2) : ℝ) ^ (1 / ((k : ℝ) - 1))) - 2) :
    ∃ N : ℕ, StrictMonoOn (Set.orderedRep Aᶜ k) (Set.Ici N) := by
  by_cases hk3 : k = 3
  · subst hk3
    apply theorem_1_1_three
    filter_upwards [hA] with n hAn
    have hfac : (Nat.factorial (3 - 2) : ℝ) = 1 := by norm_num
    have hexp : (((3 : ℕ) : ℝ) - 2) / (((3 : ℕ) : ℝ) - 1) = (1 / 2 : ℝ) := by norm_num
    rw [hfac, Real.one_rpow, div_one, hexp, ← Real.sqrt_eq_rpow] at hAn
    exact hAn
  · exact theorem_1_1_ge_four (by omega) hA

/-- Specialization to `k = 3`: if `A(n) ≤ √n - 2` eventually, then the 3-fold ordered
representation function of `Aᶜ` is eventually strictly increasing. -/
theorem corollary_1_2 {A : Set ℕ}
    (hA : ∀ᶠ n : ℕ in Filter.atTop, (A.natCount n : ℝ) ≤ Real.sqrt (n : ℝ) - 2) :
    ∃ N : ℕ, StrictMonoOn (Set.orderedRep Aᶜ 3) (Set.Ici N) := by
  apply theorem_1_1 (k := 3) (by decide)
  filter_upwards [hA] with n hAn
  have hfac : (Nat.factorial (3 - 2) : ℝ) = 1 := by norm_num
  have hexp : (((3 : ℕ) : ℝ) - 2) / (((3 : ℕ) : ℝ) - 1) = (1 / 2 : ℝ) := by norm_num
  rw [hfac, Real.one_rpow, div_one, hexp, ← Real.sqrt_eq_rpow]
  exact hAn

/-- Improved `k = 3` threshold: if `A(n) ≤ (2 / √3) √n - 2` eventually, then the 3-fold ordered
representation function of `Aᶜ` is eventually strictly increasing. -/
theorem theorem_1_3 {A : Set ℕ}
    (hA : ∀ᶠ n : ℕ in Filter.atTop,
      (A.natCount n : ℝ) ≤ 2 / Real.sqrt 3 * Real.sqrt (n : ℝ) - 2) :
    ∃ N : ℕ, StrictMonoOn (Set.orderedRep Aᶜ 3) (Set.Ici N) := by
  apply strictMonoOn_Ici_of_eventually_diff_pos
  filter_upwards [hA, Filter.eventually_ge_atTop 1] with n hAn hn
  have hdiff_int := Set.orderedRep_compl_three_succ_sub A (n - 1)
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at hdiff_int
  have hdiff :
      (Set.orderedRep Aᶜ 3 n : ℝ) - (Set.orderedRep Aᶜ 3 (n - 1) : ℝ) =
        ((n : ℝ) + 1) - 3 * (A.natCount n : ℝ) + 3 * (Set.orderedRep A 2 n : ℝ) -
          (Set.orderedRep A 3 n : ℝ) + (Set.orderedRep A 3 (n - 1) : ℝ) := by
    have hcast :
        (Set.orderedRep Aᶜ 3 n : ℝ) - (Set.orderedRep Aᶜ 3 (n - 1) : ℝ) =
          (((n - 1 : ℕ) : ℝ) + 2) - 3 * (A.natCount n : ℝ) + 3 * (Set.orderedRep A 2 n : ℝ) -
            (Set.orderedRep A 3 n : ℝ) + (Set.orderedRep A 3 (n - 1) : ℝ) := by
      exact_mod_cast hdiff_int
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      ring
    linarith
  have h3 := orderedRep_three_le_three_fourths_add_quarter A n
  have hnn2 : (0 : ℝ) ≤ (Set.orderedRep A 2 n : ℝ) := Nat.cast_nonneg _
  have hnn3 : (0 : ℝ) ≤ (Set.orderedRep A 3 (n - 1) : ℝ) := Nat.cast_nonneg _
  set B : ℝ := 2 / Real.sqrt 3 * Real.sqrt (n : ℝ) - 2
  have ha0 : (0 : ℝ) ≤ (A.natCount n : ℝ) := Nat.cast_nonneg _
  have hsq : (A.natCount n : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ ha0 hAn 2
  have hB_comb : 3 * B + (3 / 4 : ℝ) * B ^ 2 = (n : ℝ) - 3 := by
    dsimp only [B]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne3]
    nlinarith [hsq3, hsqn]
  linarith

/-- Non-vacuity witness showing that the counting-function hypotheses of `corollary_1_2` and
`theorem_1_3` hold on the infinite set `A = {m ^ 2 | m ≥ 3}`, yielding an infinite set whose
complement has an eventually strictly increasing 3-fold ordered representation function. -/
theorem theorem_1_3_witness_infinite :
    let A : Set ℕ := {x : ℕ | ∃ m : ℕ, 3 ≤ m ∧ x = m ^ 2}
    A.Infinite ∧ ∃ N : ℕ, StrictMonoOn (Set.orderedRep Aᶜ 3) (Set.Ici N) := by
  dsimp only
  set A : Set ℕ := {x : ℕ | ∃ m : ℕ, 3 ≤ m ∧ x = m ^ 2}
  refine ⟨?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (m + 3) ^ 2) ?_ ?_
    · intro m₁ m₂ heq
      nlinarith
    · intro m
      exact ⟨m + 3, by omega, rfl⟩
  · apply corollary_1_2
    filter_upwards [Filter.eventually_ge_atTop 9] with n hn
    classical
    have hcount_le : A.natCount n ≤ Nat.sqrt n - 2 := by
      rw [Set.natCount_eq_card_filter]
      have hsub :
          (Finset.Iic n).filter (· ∈ A) ⊆ (Finset.Icc 3 (Nat.sqrt n)).image (· ^ 2) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_image, Finset.mem_Icc] at hx ⊢
        rcases hx.2 with ⟨m, hm3, rfl⟩
        refine ⟨m, ⟨hm3, Nat.le_sqrt.mpr ?_⟩, rfl⟩
        simpa [sq] using hx.1
      calc ((Finset.Iic n).filter (· ∈ A)).card
          ≤ ((Finset.Icc 3 (Nat.sqrt n)).image (· ^ 2)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 3 (Nat.sqrt n)).card := Finset.card_image_le
        _ = Nat.sqrt n - 2 := by
            rw [Nat.card_Icc]
            omega
    have hsqrt3 : 3 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : Nat.sqrt n ^ 2 ≤ n := by
        simpa [sq] using Nat.sqrt_le n
      exact_mod_cast hsq
    have hcast : (A.natCount n : ℝ) ≤ (Nat.sqrt n : ℝ) - 2 := by
      have h1 : (A.natCount n : ℝ) ≤ ((Nat.sqrt n - 2 : ℕ) : ℝ) := by exact_mod_cast hcount_le
      rw [Nat.cast_sub (by omega : 2 ≤ Nat.sqrt n), Nat.cast_ofNat] at h1
      exact h1
    linarith

end Papers.arxiv_2303_01314
