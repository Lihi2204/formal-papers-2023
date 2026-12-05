module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.TruncatedStatistics

import PaperLib.NumberTheory.ArithmeticFunction.TotientRatioMoment
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Log

/-!
# Typical Lower Bound for the Truncated Singular Series

Section 3.2 (second part, `main.tex`, lines 1719--1787) of Victor Y. Wang, *Prime Hasse
principles via Diophantine second moments* (`arXiv:2304.08674v1`), proved under standard Lean
axioms:

1. **Complement bound for $\mathcal{S}(D)$**:
   `Papers.arxiv_2304_08674.exists_pos_card_nonzero_sdiff_nearlySquarefreeSet_le` and
   `Papers.arxiv_2304_08674.exists_pos_card_sdiff_nearlySquarefreeSet_le`.
2. **Typical lower bound for $|s_a(K)|$ (`Theorem 3.9`)**:
   `Papers.arxiv_2304_08674.exists_pos_card_smallSingularSeriesSet_le`.

## Main declarations

- `Papers.arxiv_2304_08674.exists_pos_card_nonzero_sdiff_nearlySquarefreeSet_le`:
  upper bound $O(D^{-1/2} A)$ on the number of nonzero integers $a \in [-A, A]$ outside
  $\mathcal{S}(D)$.
- `Papers.arxiv_2304_08674.exists_pos_card_sdiff_nearlySquarefreeSet_le`:
  upper bound $O(D^{-1/2} A)$ on $|[-A, A] \setminus \mathcal{S}(D)|$ for $D \le A^2$.
- `Papers.arxiv_2304_08674.exists_pos_card_smallSingularSeriesSet_le`:
  bound on $A^{-1} |\mathscr{E}(K; \eta) \cap [-A, A]|$ for $A \ge K^{6j}$.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, lines 1719--1787):
  - `main.tex:1781`: `exists_pos_card_nonzero_sdiff_nearlySquarefreeSet_le`,
    `exists_pos_card_sdiff_nearlySquarefreeSet_le`.
  - `\label{THM:s_a(K)-is-typically-sizable}` (`main.tex:1728--1787`):
    `exists_pos_card_smallSingularSeriesSet_le`.

## Formalization Notes

None.
-/

public section

open Finset PaperLib

namespace Papers.arxiv_2304_08674

attribute [local instance] Classical.propDecidable

/-! ### 1. Elementary Series and Minkowski Helpers -/

private lemma sum_Icc_inv_sq_tail_le {M : ℕ} (hM : 1 ≤ M) :
    ∀ N : ℕ, M ≤ N → ∑ u ∈ Icc (M + 1) N, ((u : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
  intro N hMN
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    have hIcc : Icc (M + 1) (N + 1) = insert (N + 1) (Icc (M + 1) N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hMN)
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hstep : (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ - ((N + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      have hdiff : (N : ℝ)⁻¹ - ((N : ℝ) + 1)⁻¹ = ((N : ℝ) * ((N : ℝ) + 1))⁻¹ := by
        field_simp; ring
      rw [hdiff]; gcongr; nlinarith
    linarith

private lemma sum_Icc_inv_sq_le {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ u ∈ Icc M N, ((u : ℝ) ^ 2)⁻¹ ≤ 2 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rcases lt_or_ge N M with hNM | hMN
  · have hEmpty : Icc M N = ∅ := by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hEmpty, sum_empty]; positivity
  · have hIcc : Icc M N = insert M (Icc (M + 1) N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have htail := sum_Icc_inv_sq_tail_le hM N hMN
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsq : ((M : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by gcongr; nlinarith
    have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    linarith [show (2 : ℝ) / (M : ℝ) = (M : ℝ)⁻¹ + (M : ℝ)⁻¹ by ring]

private lemma sum_Icc_rpow_neg_three_halves_le :
    ∀ N : ℕ, 1 ≤ N →
      ∑ v ∈ Icc 1 N, (v : ℝ) ^ (-(3 : ℝ) / 2) ≤ 3 - 2 / Real.sqrt (N : ℝ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp; norm_num
  | succ N hN ih =>
    have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hsN1_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN1_pos
    have hstep : ((N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤
        2 / Real.sqrt (N : ℝ) - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      have hrpow : ((N + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) =
          (((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ := by
        rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hN1_pos.le,
          show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hN1_pos,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hsq_diff : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (N : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hN1_pos.le, Real.sq_sqrt hN_pos.le]; push_cast; ring
      have hnum : 2 / Real.sqrt (N : ℝ) - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) =
          2 / (Real.sqrt (N : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) *
            (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ))) := by
        have : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) := by positivity
        field_simp; nlinarith [hsq_diff]
      rw [hrpow, hnum, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hle_sqrt : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have h1 : Real.sqrt (N : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_right hle_sqrt hsN1_pos.le).trans_eq (Real.mul_self_sqrt hN1_pos.le)
      nlinarith
    linarith

private lemma sum_abs_sum_pow_le {ι α : Type*} (T : Finset ι) (S : Finset α)
    (f : ι → α → ℝ) {p : ℕ} (hp : 1 ≤ p) {B : ι → ℝ} (hB_nonneg : ∀ t ∈ T, 0 ≤ B t)
    (hB : ∀ t ∈ T, ∑ a ∈ S, |f t a| ^ p ≤ (B t) ^ p) :
    ∑ a ∈ S, |∑ t ∈ T, f t a| ^ p ≤ (∑ t ∈ T, B t) ^ p := by
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hmink : ∀ (U : Finset ι), (∀ t ∈ U, 0 ≤ B t) → (∀ t ∈ U, ∑ a ∈ S, |f t a| ^ p ≤ (B t) ^ p) →
      (∑ a ∈ S, (∑ t ∈ U, |f t a|) ^ (p : ℝ)) ^ (1 / (p : ℝ)) ≤ ∑ t ∈ U, B t := by
    intro U; classical
    induction U using Finset.induction_on with
    | empty => intro _ _; simp [show p ≠ 0 by omega, hp_pos.ne']
    | insert t V htV ih =>
      intro hV_nn hV_bound; simp_rw [sum_insert htV]
      have hadd := Real.Lp_add_le_of_nonneg (s := S) (f := fun a ↦ |f t a|)
        (g := fun a ↦ ∑ u ∈ V, |f u a|) hp_real (fun _ _ ↦ abs_nonneg _)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
      have ht_rpow : (∑ a ∈ S, |f t a| ^ (p : ℝ)) ^ (1 / (p : ℝ)) ≤ B t := by
        have h1 : ∑ a ∈ S, |f t a| ^ (p : ℝ) ≤ (B t) ^ (p : ℝ) := by
          simpa only [Real.rpow_natCast] using hV_bound t (mem_insert_self t V)
        calc (∑ a ∈ S, |f t a| ^ (p : ℝ)) ^ (1 / (p : ℝ))
            ≤ ((B t) ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
              Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) h1 (by positivity)
          _ = B t := by
              rw [← Real.rpow_mul (hV_nn t (mem_insert_self t V)),
                mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      exact hadd.trans (add_le_add ht_rpow (ih (fun u hu ↦ hV_nn u (mem_insert_of_mem hu))
        (fun u hu ↦ hV_bound u (mem_insert_of_mem hu))))
  have h2 : ∑ a ∈ S, (∑ t ∈ T, |f t a|) ^ (p : ℝ) ≤ (∑ t ∈ T, B t) ^ (p : ℝ) := calc
    ∑ a ∈ S, (∑ t ∈ T, |f t a|) ^ (p : ℝ)
        = ((∑ a ∈ S, (∑ t ∈ T, |f t a|) ^ (p : ℝ)) ^ (1 / (p : ℝ))) ^ (p : ℝ) := by
          rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (∑ t ∈ T, B t) ^ (p : ℝ) := Real.rpow_le_rpow
          (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ by positivity) _) (hmink T hB_nonneg hB) hp_pos.le
  simp_rw [Real.rpow_natCast] at h2
  exact (sum_le_sum fun a _ ↦ pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) p).trans h2

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ v ∈ range N, r ^ v ≤ (1 - r)⁻¹ := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : (∑ v ∈ range N, r ^ v) * (1 - r) = 1 - r ^ N := by linarith [geom_sum_mul r N]
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [inv_eq_one_div, le_div_iff₀ h1]; linarith

private lemma natLog_add_one_le_const_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K → ((Nat.log 2 K + 1 : ℕ) : ℝ) ≤ C * (K : ℝ) ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(δ * Real.log 2)⁻¹ + 1, by positivity, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  have hpow_le : ((2 : ℕ) ^ Nat.log 2 K : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_le
  have hexp : 1 + δ * Real.log (K : ℝ) ≤ (K : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos hK_pos, mul_comm (Real.log (K : ℝ)) δ]
    linarith [Real.add_one_le_exp (δ * Real.log (K : ℝ))]
  have hlog_div : (Nat.log 2 K : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (K : ℝ) := by
    rwa [inv_mul_eq_div, le_div_iff₀ hlog2]
  push_cast
  calc (Nat.log 2 K : ℝ) + 1
      ≤ (Real.log 2)⁻¹ * Real.log (K : ℝ) + 1 := by linarith
    _ = (δ * Real.log 2)⁻¹ * (δ * Real.log (K : ℝ)) + 1 := by field_simp [hδ.ne', hlog2.ne']
    _ ≤ ((δ * Real.log 2)⁻¹ + 1) * (1 + δ * Real.log (K : ℝ)) := by
        have : 0 ≤ (δ * Real.log 2)⁻¹ := by positivity
        have : 0 ≤ δ * Real.log (K : ℝ) := by positivity
        nlinarith
    _ ≤ ((δ * Real.log 2)⁻¹ + 1) * (K : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma rpow_add_le_two_rpow {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (x + y) ^ s ≤ (2 : ℝ) ^ s * (x ^ s + y ^ s) := by
  have hle : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  calc (x + y) ^ s
      ≤ (2 * max x y) ^ s := Real.rpow_le_rpow (by positivity) hle hs
    _ = (2 : ℝ) ^ s * (max x y) ^ s := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ ≤ (2 : ℝ) ^ s * (x ^ s + y ^ s) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg hx s]
        · rw [max_eq_left hyx]; linarith [Real.rpow_nonneg hy s]

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (f i) ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat,
      Real.mul_rpow (hf a (mem_insert_self a t))
        (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (mem_insert_of_mem hi))]

/-! ### 2. Complement Bound for the Nearly Square-Free Set $\mathcal{S}(D)$ -/

private lemma exists_sq_mul_cube_eq_squarefullPart (n : ℕ) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u ^ 2 * v ^ 3 = squarefullPart n := by
  classical
  set S : Finset ℕ := n.primeFactors.filter fun p ↦ 2 ≤ n.factorization p
  set u : ℕ := ∏ p ∈ S, p ^ (if Odd (n.factorization p) then (n.factorization p - 3) / 2
    else n.factorization p / 2)
  set v : ℕ := ∏ p ∈ S.filter (fun p ↦ Odd (n.factorization p)), p
  have hu_pos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _))
  have hv_pos : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun p hp ↦
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1).pos))
  refine ⟨u, v, hu_pos, hv_pos, ?_⟩
  have hv3 : v ^ 3 = ∏ p ∈ S, p ^ (if Odd (n.factorization p) then 3 else 0) := by
    dsimp only [v]
    rw [← Finset.prod_pow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  have hu2 : u ^ 2 = ∏ p ∈ S, p ^ (2 * (if Odd (n.factorization p) then (n.factorization p - 3) / 2
      else n.factorization p / 2)) := by
    dsimp only [u]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← pow_mul, mul_comm]
  rw [hu2, hv3, ← Finset.prod_mul_distrib, squarefullPart_def]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have h2 : 2 ≤ n.factorization p := (mem_filter.mp hp).2
  rw [← pow_add]; congr 1
  by_cases hodd : Odd (n.factorization p)
  · simp only [hodd, ↓reduceIte]; rcases hodd with ⟨k, hk⟩; omega
  · simp only [hodd, ↓reduceIte]; rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; omega

private lemma card_filter_nonzero_dvd_le (A m : ℕ) (hm : 1 ≤ m) :
    (((Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ m ∣ a.natAbs)).card : ℝ) ≤
      2 * (A : ℝ) / (m : ℝ) := by
  have hsub : ((Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ m ∣ a.natAbs)) ⊆
      (Icc 1 (A / m)).image (fun k ↦ ((m * k : ℕ) : ℤ)) ∪
        (Icc 1 (A / m)).image (fun k ↦ -((m * k : ℕ) : ℤ)) := by
    intro a ha
    rcases mem_filter.mp ha with ⟨haIcc, ha0, k, hk⟩
    have ha_le : a.natAbs ≤ A := by rcases mem_Icc.mp haIcc with ⟨hl, hr⟩; omega
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      rw [hk_zero, mul_zero] at hk
      exact ha0 (Int.natAbs_eq_zero.mp hk)
    have hk_mem : k ∈ Icc 1 (A / m) :=
      mem_Icc.mpr ⟨hk_pos, (Nat.le_div_iff_mul_le hm).mpr (by linarith)⟩
    rw [mem_union, mem_image, mem_image]
    rcases Int.natAbs_eq a with hpos | hneg
    · exact Or.inl ⟨k, hk_mem, by omega⟩
    · exact Or.inr ⟨k, hk_mem, by omega⟩
  have hcard_nat : ((Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ m ∣ a.natAbs)).card ≤
      2 * (A / m) := by
    calc ((Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ m ∣ a.natAbs)).card
        ≤ ((Icc 1 (A / m)).image (fun k ↦ ((m * k : ℕ) : ℤ)) ∪
            (Icc 1 (A / m)).image (fun k ↦ -((m * k : ℕ) : ℤ))).card := card_le_card hsub
      _ ≤ ((Icc 1 (A / m)).image (fun k ↦ ((m * k : ℕ) : ℤ))).card +
            ((Icc 1 (A / m)).image (fun k ↦ -((m * k : ℕ) : ℤ))).card := card_union_le _ _
      _ ≤ (Icc 1 (A / m)).card + (Icc 1 (A / m)).card := add_le_add card_image_le card_image_le
      _ = 2 * (A / m) := by simp; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdiv_le : ((A / m : ℕ) : ℝ) ≤ (A : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self A m
  calc (((Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ m ∣ a.natAbs)).card : ℝ)
      ≤ ((2 * (A / m) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = 2 * ((A / m : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 2 * (A : ℝ) / (m : ℝ) := by
        linarith [show 2 * ((A : ℝ) / (m : ℝ)) = 2 * (A : ℝ) / (m : ℝ) by ring]

/-- The number of nonzero integers $a \in [-A, A]$ outside $\mathcal{S}(D)$ is at most
$O(D^{-1/2} A)$. -/
theorem exists_pos_card_nonzero_sdiff_nearlySquarefreeSet_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A D : ℕ}, 1 ≤ A → 1 ≤ D →
      (((Finset.Icc (-(A : ℤ)) A).filter
          (fun a ↦ a ≠ 0 ∧ a ∉ nearlySquarefreeSet (D : ℝ))).card : ℝ) ≤
        C * (D : ℝ) ^ (-(1 : ℝ) / 2) * (A : ℝ) := by
  refine ⟨32, by norm_num, fun {A D} hA hD ↦ ?_⟩
  set F := (Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ a ∉ nearlySquarefreeSet (D : ℝ))
  set P := (Icc 1 A ×ˢ Icc 1 A).filter (fun p ↦ D < p.1 ^ 2 * p.2 ^ 3)
  have hsub : F ⊆ P.biUnion (fun p ↦
      (Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ p.1 ^ 2 * p.2 ^ 3 ∣ a.natAbs)) := by
    intro a ha
    rcases mem_filter.mp ha with ⟨haIcc, ha0, haNot⟩
    have hgt : D < squarefullPart a.natAbs := by
      have hlt : (D : ℝ) < (squarefullPart a.natAbs : ℝ) :=
        lt_of_not_ge fun hle ↦ haNot (mem_nearlySquarefreeSet_iff.mpr ⟨ha0, hle⟩)
      exact_mod_cast hlt
    obtain ⟨u, v, hu1, hv1, huv⟩ := exists_sq_mul_cube_eq_squarefullPart a.natAbs
    have ha_le : a.natAbs ≤ A := by rcases mem_Icc.mp haIcc with ⟨hl, hr⟩; omega
    have huv_dvd : u ^ 2 * v ^ 3 ∣ a.natAbs := huv ▸ squarefullPart_dvd a.natAbs
    have huv_le : u ^ 2 * v ^ 3 ≤ A :=
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) huv_dvd).trans ha_le
    have hu_le : u ≤ A := by
      have : u ≤ u ^ 2 := by nlinarith
      have : u ^ 2 ≤ u ^ 2 * v ^ 3 := Nat.le_mul_of_pos_right _ (pow_pos hv1 3)
      omega
    have hv_le : v ≤ A := by
      have : v ≤ v ^ 3 := by nlinarith [pow_two v, pow_succ v 2]
      have : v ^ 3 ≤ u ^ 2 * v ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos hu1 2)
      omega
    rw [mem_biUnion]
    exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu1, hu_le⟩,
        mem_Icc.mpr ⟨hv1, hv_le⟩⟩, by dsimp; omega⟩,
      mem_filter.mpr ⟨haIcc, ha0, huv_dvd⟩⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hF_le : (F.card : ℝ) ≤
      2 * (A : ℝ) * ∑ v ∈ Icc 1 A, ((v : ℝ) ^ 3)⁻¹ *
        ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹ := by
    have h1 : (F.card : ℝ) ≤ ∑ p ∈ P,
        (((Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ p.1 ^ 2 * p.2 ^ 3 ∣ a.natAbs)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ p ∈ P,
        (((Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ p.1 ^ 2 * p.2 ^ 3 ∣ a.natAbs)).card : ℝ) ≤
        ∑ p ∈ P, 2 * (A : ℝ) / ((p.1 ^ 2 * p.2 ^ 3 : ℕ) : ℝ) := by
      refine sum_le_sum fun p hp ↦ ?_
      have hp_mem := mem_product.mp (mem_filter.mp hp).1
      exact card_filter_nonzero_dvd_le A (p.1 ^ 2 * p.2 ^ 3)
        (Nat.mul_pos (pow_pos (mem_Icc.mp hp_mem.1).1 2) (pow_pos (mem_Icc.mp hp_mem.2).1 3))
    have h3 : ∑ p ∈ P, 2 * (A : ℝ) / ((p.1 ^ 2 * p.2 ^ 3 : ℕ) : ℝ) =
        2 * (A : ℝ) * ∑ v ∈ Icc 1 A, ((v : ℝ) ^ 3)⁻¹ *
          ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹ := by
      rw [sum_filter, sum_product_right, mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [mul_sum, mul_sum, sum_filter]
      refine sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> [push_cast; skip] <;> ring
    linarith
  have hsplit : ∑ v ∈ Icc 1 A, ((v : ℝ) ^ 3)⁻¹ *
        ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹ =
      (∑ v ∈ (Icc 1 A).filter (fun v ↦ v ^ 3 ≤ D), ((v : ℝ) ^ 3)⁻¹ *
        ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹) +
      (∑ v ∈ (Icc 1 A).filter (fun v ↦ D < v ^ 3), ((v : ℝ) ^ 3)⁻¹ *
        ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 A) (fun v ↦ v ^ 3 ≤ D)]
    congr 2; ext v; simp [not_le]
  have hpartA : ∑ v ∈ (Icc 1 A).filter (fun v ↦ v ^ 3 ≤ D), ((v : ℝ) ^ 3)⁻¹ *
        ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹ ≤
      12 * (D : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hterm : ∀ v ∈ (Icc 1 A).filter (fun v ↦ v ^ 3 ≤ D),
        ((v : ℝ) ^ 3)⁻¹ *
          ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹ ≤
        4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * (v : ℝ) ^ (-(3 : ℝ) / 2) := by
      intro v hv
      rcases mem_filter.mp hv with ⟨hvIcc, hv3D⟩
      have hv1 : 1 ≤ v := (mem_Icc.mp hvIcc).1
      have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
      set M : ℕ := Nat.sqrt (D / v ^ 3) + 1
      have hM1 : 1 ≤ M := by omega
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hsub_u : (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3) ⊆ Icc M A := by
        intro u hu
        rcases mem_filter.mp hu with ⟨huIcc, huD⟩
        refine mem_Icc.mpr ⟨?_, (mem_Icc.mp huIcc).2⟩
        by_contra hlt
        have hsq : u ^ 2 ≤ D / v ^ 3 :=
          (Nat.pow_le_pow_left (by omega) 2).trans (Nat.sqrt_le' (D / v ^ 3))
        have hmul : u ^ 2 * v ^ 3 ≤ D :=
          (Nat.mul_le_mul_right _ hsq).trans (Nat.div_mul_le_self D (v ^ 3))
        omega
      have hsum_u : ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹ ≤
          2 / (M : ℝ) :=
        (sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ ↦ by positivity).trans
          (sum_Icc_inv_sq_le hM1 A)
      have hDM_nat : D ≤ 2 * M ^ 2 * v ^ 3 := by
        have hq_pos : 1 ≤ D / v ^ 3 :=
          (Nat.le_div_iff_mul_le (pow_pos hv1 3)).mpr (by simpa using hv3D)
        have hlt_sq : D / v ^ 3 < M ^ 2 := by
          simpa [M, pow_two] using Nat.lt_succ_sqrt (D / v ^ 3)
        have hD_lt : D < (D / v ^ 3 + 1) * v ^ 3 := by
          nlinarith [Nat.mod_lt D (pow_pos hv1 3), Nat.div_add_mod D (v ^ 3)]
        nlinarith [show D / v ^ 3 + 1 ≤ 2 * (D / v ^ 3) by omega]
      have hDM_real : (D : ℝ) / (v : ℝ) ^ 3 ≤ 2 * (M : ℝ) ^ 2 := by
        rw [div_le_iff₀ (pow_pos hv_pos 3)]; exact_mod_cast hDM_nat
      have hM_lower : ((D : ℝ) / (v : ℝ) ^ 3) ^ ((1 : ℝ) / 2) ≤ 2 * (M : ℝ) := by
        calc ((D : ℝ) / (v : ℝ) ^ 3) ^ ((1 : ℝ) / 2)
            ≤ (2 * (M : ℝ) ^ 2) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hDM_real (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * ((M : ℝ) ^ 2) ^ ((1 : ℝ) / 2) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
          _ ≤ 2 * (M : ℝ) := by
              have h2le : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              rw [Real.rpow_one] at h2le; nlinarith
      have hinv_M : 2 / (M : ℝ) ≤ 4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * (v : ℝ) ^ ((3 : ℝ) / 2) := by
        have h1 : 2 / (M : ℝ) ≤ 4 / ((D : ℝ) / (v : ℝ) ^ 3) ^ ((1 : ℝ) / 2) := by
          rw [div_le_div_iff₀ hM_pos (by positivity)]; linarith
        have h2 : 4 / ((D : ℝ) / (v : ℝ) ^ 3) ^ ((1 : ℝ) / 2) =
            4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * (v : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [Real.div_rpow hD_pos.le (by positivity),
            ← Real.rpow_natCast (v : ℝ) 3, ← Real.rpow_mul hv_pos.le,
            show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 2) = (3 : ℝ) / 2 by norm_num,
            div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hD_pos.le,
            show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring]
          ring
        linarith
      have hv_eq : ((v : ℝ) ^ 3)⁻¹ * (v : ℝ) ^ ((3 : ℝ) / 2) = (v : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (v : ℝ) 3, ← Real.rpow_neg hv_pos.le, ← Real.rpow_add hv_pos]
        congr 1; norm_num
      calc ((v : ℝ) ^ 3)⁻¹ *
            ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹
          ≤ ((v : ℝ) ^ 3)⁻¹ * (4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * (v : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (hsum_u.trans hinv_M) (by positivity)
        _ = 4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * (((v : ℝ) ^ 3)⁻¹ * (v : ℝ) ^ ((3 : ℝ) / 2)) := by ring
        _ = 4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * (v : ℝ) ^ (-(3 : ℝ) / 2) := by rw [hv_eq]
    calc ∑ v ∈ (Icc 1 A).filter (fun v ↦ v ^ 3 ≤ D), ((v : ℝ) ^ 3)⁻¹ *
          ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹
        ≤ ∑ v ∈ (Icc 1 A).filter (fun v ↦ v ^ 3 ≤ D),
            4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * (v : ℝ) ^ (-(3 : ℝ) / 2) := sum_le_sum hterm
      _ ≤ ∑ v ∈ Icc 1 A, 4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * (v : ℝ) ^ (-(3 : ℝ) / 2) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = 4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * ∑ v ∈ Icc 1 A, (v : ℝ) ^ (-(3 : ℝ) / 2) := by
          rw [mul_sum]
      _ ≤ 4 * (D : ℝ) ^ (-(1 : ℝ) / 2) * 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h3 := sum_Icc_rpow_neg_three_halves_le A hA
          have : 0 ≤ 2 / Real.sqrt (A : ℝ) := by positivity
          linarith
      _ = 12 * (D : ℝ) ^ (-(1 : ℝ) / 2) := by ring
  have hpartB : ∑ v ∈ (Icc 1 A).filter (fun v ↦ D < v ^ 3), ((v : ℝ) ^ 3)⁻¹ *
        ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹ ≤
      4 * (D : ℝ) ^ (-(1 : ℝ) / 2) := by
    set V : ℕ := Nat.floor ((D : ℝ) ^ ((1 : ℝ) / 3)) + 1
    have hV1 : 1 ≤ V := by omega
    have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV1
    have hV_gt : (D : ℝ) ^ ((1 : ℝ) / 3) < (V : ℝ) := by
      simpa [V] using Nat.lt_floor_add_one ((D : ℝ) ^ ((1 : ℝ) / 3))
    have hsub_v : (Icc 1 A).filter (fun v ↦ D < v ^ 3) ⊆ Icc V A := by
      intro v hv
      rcases mem_filter.mp hv with ⟨hvIcc, hvD⟩
      refine mem_Icc.mpr ⟨?_, (mem_Icc.mp hvIcc).2⟩
      by_contra hlt
      have hle : v ≤ Nat.floor ((D : ℝ) ^ ((1 : ℝ) / 3)) := by omega
      have hreal : (v : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 3) :=
        (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      have hcube : (v : ℝ) ^ 3 ≤ (D : ℝ) := by
        calc (v : ℝ) ^ 3 ≤ ((D : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg v) hreal 3
          _ = (D : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
      have : v ^ 3 ≤ D := by exact_mod_cast hcube
      omega
    have hV_sq : ((V : ℝ) ^ 2)⁻¹ ≤ (D : ℝ) ^ (-(1 : ℝ) / 2) := by
      have h1 : (D : ℝ) ^ ((2 : ℝ) / 3) ≤ (V : ℝ) ^ 2 := by
        calc (D : ℝ) ^ ((2 : ℝ) / 3)
            = ((D : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; congr 1; norm_num
          _ ≤ (V : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hV_gt.le 2
      have h2 : ((V : ℝ) ^ 2)⁻¹ ≤ (D : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hD_pos.le]
        exact inv_anti₀ (by positivity) h1
      exact h2.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num))
    have hsum1 : ∑ u ∈ Icc 1 A, ((u : ℝ) ^ 2)⁻¹ ≤ 2 := by
      have h := sum_Icc_inv_sq_le (le_refl 1) A; norm_num at h; exact h
    calc ∑ v ∈ (Icc 1 A).filter (fun v ↦ D < v ^ 3), ((v : ℝ) ^ 3)⁻¹ *
          ∑ u ∈ (Icc 1 A).filter (fun u ↦ D < u ^ 2 * v ^ 3), ((u : ℝ) ^ 2)⁻¹
        ≤ ∑ v ∈ (Icc 1 A).filter (fun v ↦ D < v ^ 3), ((v : ℝ) ^ 3)⁻¹ * 2 := by
          refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ ↦ by positivity).trans hsum1
      _ ≤ ∑ v ∈ Icc V A, ((v : ℝ) ^ 3)⁻¹ * 2 :=
          sum_le_sum_of_subset_of_nonneg hsub_v fun _ _ _ ↦ by positivity
      _ ≤ ∑ v ∈ Icc V A, (2 * (V : ℝ)⁻¹) * ((v : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum fun v hv ↦ ?_
          have hvV : (V : ℝ) ≤ (v : ℝ) := by exact_mod_cast (mem_Icc.mp hv).1
          have hv_pos : (0 : ℝ) < (v : ℝ) := lt_of_lt_of_le hV_pos hvV
          have hinv : (v : ℝ)⁻¹ ≤ (V : ℝ)⁻¹ := inv_anti₀ hV_pos hvV
          have hcube : ((v : ℝ) ^ 3)⁻¹ = (v : ℝ)⁻¹ * ((v : ℝ) ^ 2)⁻¹ := by field_simp
          rw [hcube]
          nlinarith [show (0 : ℝ) ≤ ((v : ℝ) ^ 2)⁻¹ by positivity]
      _ = (2 * (V : ℝ)⁻¹) * ∑ v ∈ Icc V A, ((v : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ (2 * (V : ℝ)⁻¹) * (2 / (V : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le hV1 A) (by positivity)
      _ = 4 * ((V : ℝ) ^ 2)⁻¹ := by field_simp; ring
      _ ≤ 4 * (D : ℝ) ^ (-(1 : ℝ) / 2) := by linarith
  calc (F.card : ℝ)
      ≤ 2 * (A : ℝ) * (12 * (D : ℝ) ^ (-(1 : ℝ) / 2) + 4 * (D : ℝ) ^ (-(1 : ℝ) / 2)) := by
        rw [hsplit] at hF_le
        exact hF_le.trans (mul_le_mul_of_nonneg_left (add_le_add hpartA hpartB) (by positivity))
    _ = 32 * (D : ℝ) ^ (-(1 : ℝ) / 2) * (A : ℝ) := by ring

/-- The complement $[-A, A] \setminus \mathcal{S}(D)$ has cardinality $O(D^{-1/2} A)$ whenever
$D \le A^2$. -/
theorem exists_pos_card_sdiff_nearlySquarefreeSet_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A D : ℕ}, 1 ≤ A → 1 ≤ D → D ≤ A ^ 2 →
      (((Finset.Icc (-(A : ℤ)) A).filter (· ∉ nearlySquarefreeSet (D : ℝ))).card : ℝ) ≤
        C * (D : ℝ) ^ (-(1 : ℝ) / 2) * (A : ℝ) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_pos_card_nonzero_sdiff_nearlySquarefreeSet_le
  refine ⟨C₀ + 1, by positivity, fun {A D} hA hD hDA ↦ ?_⟩
  have hsub : (Icc (-(A : ℤ)) A).filter (· ∉ nearlySquarefreeSet (D : ℝ)) ⊆
      insert (0 : ℤ) ((Icc (-(A : ℤ)) A).filter
        (fun a ↦ a ≠ 0 ∧ a ∉ nearlySquarefreeSet (D : ℝ))) := by
    intro a ha
    rcases mem_filter.mp ha with ⟨haIcc, haNot⟩
    rw [mem_insert, mem_filter]
    by_cases h0 : a = 0
    · exact Or.inl h0
    · exact Or.inr ⟨haIcc, h0, haNot⟩
  have hcard : (((Icc (-(A : ℤ)) A).filter (· ∉ nearlySquarefreeSet (D : ℝ))).card : ℝ) ≤
      1 + (((Icc (-(A : ℤ)) A).filter
        (fun a ↦ a ≠ 0 ∧ a ∉ nearlySquarefreeSet (D : ℝ))).card : ℝ) := by
    have hnat := (card_le_card hsub).trans (card_insert_le _ _)
    exact_mod_cast (by omega :
      ((Icc (-(A : ℤ)) A).filter (· ∉ nearlySquarefreeSet (D : ℝ))).card ≤
        1 + ((Icc (-(A : ℤ)) A).filter
          (fun a ↦ a ≠ 0 ∧ a ∉ nearlySquarefreeSet (D : ℝ))).card)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hone : (1 : ℝ) ≤ (D : ℝ) ^ (-(1 : ℝ) / 2) * (A : ℝ) := by
    have h1 : (D : ℝ) ^ ((1 : ℝ) / 2) ≤ (A : ℝ) := by
      calc (D : ℝ) ^ ((1 : ℝ) / 2)
          ≤ ((A : ℝ) ^ 2) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hD_pos.le (by exact_mod_cast hDA) (by norm_num)
        _ = (A : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; norm_num
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hD_pos.le,
      inv_mul_eq_div, one_le_div (by positivity)]
    exact h1
  linarith [hbound hA hD]

/-! ### 3. Dyadic Moment Bounds for $M_a(K)$ and the Hyperbolic Tail -/

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

private lemma sum_Icc_dyadic_decomp (K : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 K, f n =
      ∑ v ∈ range (Nat.log 2 K + 1),
        ∑ n ∈ Ico (2 ^ v) (2 * 2 ^ v), if n ≤ K then f n else 0 := by
  have hdisj : Set.PairwiseDisjoint (↑(range (Nat.log 2 K + 1)) : Set ℕ)
      (fun v ↦ Ico (2 ^ v) (2 * 2 ^ v)) := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases mem_Ico.mp hn₁ with ⟨h1l, h1r⟩
    rcases mem_Ico.mp hn₂ with ⟨h2l, h2r⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ v₁ ≤ 2 ^ v₂ :=
        (show 2 * 2 ^ v₁ = 2 ^ (v₁ + 1) by ring) ▸ Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 * 2 ^ v₂ ≤ 2 ^ v₁ :=
        (show 2 * 2 ^ v₂ = 2 ^ (v₂ + 1) by ring) ▸ Nat.pow_le_pow_right (by decide) hgt
      omega
  rw [← sum_biUnion hdisj, ← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [mem_Icc, mem_filter, mem_biUnion, mem_range, mem_Ico]
  refine ⟨fun ⟨hn1, hnK⟩ ↦ ⟨⟨Nat.log 2 n, Nat.lt_succ_of_le (Nat.log_mono_right hnK),
      Nat.pow_log_le_self 2 (by omega), ?_⟩, hnK⟩,
    fun ⟨⟨v, _, hv1, _⟩, hnK⟩ ↦ ⟨(Nat.one_le_pow v 2 (by decide)).trans hv1, hnK⟩⟩
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rwa [pow_succ'] at hlt

private lemma exists_pos_mollifierSum_moment_le (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K D : ℕ}, 1 ≤ A → 1 ≤ K → 1 ≤ D → K ^ (3 * j) ≤ A →
      ∑ a ∈ (Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ squarefullPart a.natAbs ≤ D),
        |mollifierSum a K| ^ (2 * j) ≤ C * (A : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hconv⟩ :=
    restricted_moment_general_convolution j hj (by norm_num : (0 : ℝ) < 1 / 2)
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (4 * (j : ℝ)))
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have h1r_pos : 0 < 1 - r := by linarith
  refine ⟨C₀ * ((1 - r)⁻¹) ^ (2 * j), by positivity, fun {A K D} hA hK hD hAK ↦ ?_⟩
  set S_D := (Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ squarefullPart a.natAbs ≤ D)
  set L : ℕ := Nat.log 2 K + 1
  set block : ℕ → ℤ → ℝ := fun v a ↦
    ∑ n ∈ (Ico (2 ^ v) (2 * 2 ^ v)).filter Squarefree,
      (if n ≤ K ∧ Nat.Coprime n 30 then
        (ArithmeticFunction.moebius n : ℝ) * (n : ℝ)⁻¹ * normedLocalExpSum a n else 0)
  have hmoll_eq : ∀ a : ℤ, mollifierSum a K = ∑ v ∈ range L, block v a := by
    intro a
    rw [mollifierSum_def, sum_filter, sum_Icc_dyadic_decomp K]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [block]; rw [sum_filter]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn_pos : 1 ≤ n := (Nat.one_le_pow v 2 (by decide)).trans (mem_Ico.mp hn).1
    have hnorm : ((n : ℝ) ^ 3)⁻¹ * localExpSum a n = (n : ℝ)⁻¹ * normedLocalExpSum a n := by
      rw [normedLocalExpSum_def]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    by_cases hsq : Squarefree n
    · simp only [hsq, ↓reduceIte]
      split_ifs
      · rw [mul_assoc, hnorm, mul_assoc]
      all_goals first | rfl | (exfalso; tauto)
    · simp [hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  set B : ℕ → ℝ := fun v ↦ (C₀ * (A : ℝ)) ^ (1 / (2 * (j : ℝ))) * r ^ v
  have hB_bound : ∀ v ∈ range L, ∑ a ∈ S_D, |block v a| ^ (2 * j) ≤ (B v) ^ (2 * j) := by
    intro v hv
    set K₂ : ℕ := 2 ^ v
    have hK₂_pos : 1 ≤ K₂ := Nat.one_le_pow v 2 (by decide)
    have hK₂_le : K₂ ≤ K :=
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hv))).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hAK₂ : (1 * K₂) ^ (3 * j) ≤ A := by
      rw [one_mul]; exact (Nat.pow_le_pow_left hK₂_le _).trans hAK
    set β : ℕ → ℕ → ℝ := fun m n ↦
      if m = 1 ∧ n ∈ Ico K₂ (2 * K₂) ∧ n ≤ K ∧ Nat.Coprime n 30 then
        (ArithmeticFunction.moebius n : ℝ) * (n : ℝ)⁻¹ else 0
    have hβ_supp : ∀ m n, (m ∉ Ico 1 (2 * 1) ∨ n ∉ Ico K₂ (2 * K₂)) → β m n = 0 := by
      intro m n hmn; simp only [β]; rw [ite_eq_right_iff]; rintro ⟨rfl, hn, _, _⟩
      exact hmn.elim (fun hm ↦ absurd (by simp) hm) (fun hn' ↦ absurd hn hn')
    have hβ_bd : ∀ m n, |β m n| ≤ (K₂ : ℝ)⁻¹ := by
      intro m n; simp only [β]
      split_ifs with h
      · rcases h with ⟨_, hn, _, _⟩
        have hKn : (K₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Ico.mp hn).1
        rw [abs_mul, abs_of_nonneg (a := (n : ℝ)⁻¹) (by positivity)]
        calc |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ)⁻¹
            ≤ 1 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (abs_moebius_le_one n) (by positivity)
          _ = (n : ℝ)⁻¹ := one_mul _
          _ ≤ (K₂ : ℝ)⁻¹ := inv_anti₀ (by positivity) hKn
      · rw [abs_zero]; positivity
    have hblock_eq : ∀ a : ℤ, block v a =
        ∑ m ∈ Ico 1 (2 * 1), ∑ n ∈ (Ico K₂ (2 * K₂)).filter Squarefree,
          β m n * normedLocalExpSum a m * normedLocalExpSum a n := by
      intro a
      rw [show Ico 1 (2 * 1) = {1} by decide, sum_singleton]
      refine sum_congr rfl fun n hn ↦ ?_
      have hnIco : n ∈ Ico K₂ (2 * K₂) := (mem_filter.mp hn).1
      simp only [β, hnIco, true_and, normedLocalExpSum_one, mul_one]
      split_ifs <;> simp
    have hmom := hconv hA (le_refl 1) hK₂_pos hD hAK₂ β ((K₂ : ℝ)⁻¹) hβ_supp hβ_bd
    simp_rw [← hblock_eq, Nat.cast_one] at hmom
    have hmin_le : min (1 : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2)) ≤ 1 := min_le_left _ _
    have hmin_nn : 0 ≤ min (1 : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2)) := le_min zero_le_one (by positivity)
    have hK₂_rpos : (0 : ℝ) < (K₂ : ℝ) := by exact_mod_cast hK₂_pos
    have hexp_simp : ((1 * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + 1 / 2) * ((K₂ : ℝ)⁻¹) ^ (2 * j) ≤
        ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ v := by
      rw [one_mul, inv_pow, ← Real.rpow_natCast (K₂ : ℝ) (2 * j),
        ← Real.rpow_neg hK₂_rpos.le, ← Real.rpow_add hK₂_rpos]
      have h1 : (K₂ : ℝ) ^ ((j : ℝ) + 1 / 2 + -((2 * j : ℕ) : ℝ)) ≤
          (K₂ : ℝ) ^ (-(1 : ℝ) / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK₂_pos) ?_
        push_cast; linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj]
      refine h1.trans (le_of_eq ?_)
      simp only [K₂, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 2)) v, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hB_pow : (B v) ^ (2 * j) = C₀ * (A : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ v := by
      simp only [B, mul_pow]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        push_cast; rw [one_div_mul_cancel (by positivity), Real.rpow_one]
      · simp only [r]
        rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ _) (v * (2 * j)),
          ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ _) v, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; field_simp [hj_pos.ne']; ring
    calc ∑ a ∈ S_D, |block v a| ^ (2 * j)
        ≤ C₀ * (A : ℝ) * (min (1 : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
            ((1 * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + 1 / 2) * ((K₂ : ℝ)⁻¹) ^ (2 * j) := hmom
      _ ≤ C₀ * (A : ℝ) * 1 ^ j *
            (((1 * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + 1 / 2) * ((K₂ : ℝ)⁻¹) ^ (2 * j)) := by
          rw [mul_assoc (C₀ * (A : ℝ) * _)]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_nn hmin_le j) (by positivity))
            (by positivity)
      _ ≤ C₀ * (A : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ v := by
          rw [one_pow, mul_one]; exact mul_le_mul_of_nonneg_left hexp_simp (by positivity)
      _ = (B v) ^ (2 * j) := hB_pow.symm
  simp_rw [hmoll_eq]
  calc ∑ a ∈ S_D, |∑ v ∈ range L, block v a| ^ (2 * j)
      ≤ (∑ v ∈ range L, B v) ^ (2 * j) :=
        sum_abs_sum_pow_le (range L) S_D block (by omega) (fun _ _ ↦ by positivity) hB_bound
    _ = ((C₀ * (A : ℝ)) ^ (1 / (2 * (j : ℝ))) * ∑ v ∈ range L, r ^ v) ^ (2 * j) := by
        simp only [B, ← mul_sum]
    _ = C₀ * (A : ℝ) * (∑ v ∈ range L, r ^ v) ^ (2 * j) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        push_cast; rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    _ ≤ C₀ * (A : ℝ) * ((1 - r)⁻¹) ^ (2 * j) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
            (geom_sum_le_inv_one_sub hr_pos.le hr_lt1 L) _) (by positivity)
    _ = C₀ * ((1 - r)⁻¹) ^ (2 * j) * (A : ℝ) := by ring

private lemma exists_pos_hyperbolic_tail_moment_le (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K D : ℕ}, 1 ≤ A → 1 ≤ K → 1 ≤ D →
      K ^ (6 * j) ≤ A → (D : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 12) →
      ∑ a ∈ (Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ squarefullPart a.natAbs ≤ D),
        |truncatedSingularSeries a K * mollifierSum a K -
          ∑ n ∈ Icc 1 K, mollifiedCoeff a n| ^ (2 * j) ≤
        C * (A : ℝ) * (K : ℝ) ^ (-(0.8 : ℝ) * (j : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hconv⟩ :=
    restricted_moment_general_convolution j hj (by norm_num : (0 : ℝ) < 1 / 40)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  obtain ⟨C_log, hC_log, hlog_bd⟩ :=
    natLog_add_one_le_const_mul_rpow (show (0 : ℝ) < 1 / (160 * (j : ℝ)) by positivity)
  refine ⟨C_log ^ (4 * j) * C₀ * (4 : ℝ) ^ j, by positivity,
    fun {A K D} hA hK hD hAK hDK ↦ ?_⟩
  set S_D := (Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ squarefullPart a.natAbs ≤ D)
  set L : ℕ := Nat.log 2 K + 1
  set T : Finset (ℕ × ℕ) :=
    (range L ×ˢ range L).filter (fun p ↦ K < 4 * 2 ^ p.1 * 2 ^ p.2)
  set block : ℕ × ℕ → ℤ → ℝ := fun uv a ↦
    ∑ m ∈ Ico (2 ^ uv.1) (2 * 2 ^ uv.1),
      ∑ n ∈ (Ico (2 ^ uv.2) (2 * 2 ^ uv.2)).filter Squarefree,
        (if m ≤ K ∧ n ≤ K ∧ Nat.Coprime n 30 ∧ K < m * n then
          (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ else 0) *
          normedLocalExpSum a m * normedLocalExpSum a n
  have htail_eq : ∀ a : ℤ,
      truncatedSingularSeries a K * mollifierSum a K - ∑ n ∈ Icc 1 K, mollifiedCoeff a n =
        ∑ uv ∈ T, block uv a := by
    intro a
    rw [truncatedSingularSeries_mul_mollifierSum a K, add_sub_cancel_left]
    have hprod_eq :
        ∑ p ∈ ((Icc 1 K) ×ˢ ((Icc 1 K).filter (Nat.Coprime · 30))).filter
            (fun p ↦ K < p.1 * p.2),
          (((p.1 : ℝ) ^ 3)⁻¹ * localExpSum a p.1) *
            ((ArithmeticFunction.moebius p.2 : ℝ) * ((p.2 : ℝ) ^ 3)⁻¹ * localExpSum a p.2) =
        ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K,
          if Nat.Coprime n 30 ∧ K < m * n then
            (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ *
              normedLocalExpSum a m * normedLocalExpSum a n else 0 := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [sum_filter]
      refine sum_congr rfl fun n hn ↦ ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      split_ifs
      · rw [normedLocalExpSum_def, normedLocalExpSum_def]
        field_simp [hm_pos.ne', hn_pos.ne']
      all_goals first | rfl | (exfalso; tauto)
    rw [hprod_eq, sum_Icc_dyadic_decomp K]
    have hstep2 :
        ∑ u ∈ range L, ∑ m ∈ Ico (2 ^ u) (2 * 2 ^ u),
          (if m ≤ K then ∑ n ∈ Icc 1 K,
            if Nat.Coprime n 30 ∧ K < m * n then
              (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ *
                normedLocalExpSum a m * normedLocalExpSum a n else 0 else 0) =
        ∑ uv ∈ range L ×ˢ range L, block uv a := by
      rw [sum_product]
      refine sum_congr rfl fun u _ ↦ ?_
      have hinner : ∀ m ∈ Ico (2 ^ u) (2 * 2 ^ u),
          (if m ≤ K then ∑ n ∈ Icc 1 K,
            if Nat.Coprime n 30 ∧ K < m * n then
              (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ *
                normedLocalExpSum a m * normedLocalExpSum a n else 0 else 0) =
          ∑ v ∈ range L, ∑ n ∈ (Ico (2 ^ v) (2 * 2 ^ v)).filter Squarefree,
            (if m ≤ K ∧ n ≤ K ∧ Nat.Coprime n 30 ∧ K < m * n then
              (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ else 0) *
              normedLocalExpSum a m * normedLocalExpSum a n := by
        intro m _
        by_cases hmK : m ≤ K
        · simp only [hmK, ↓reduceIte, true_and]
          rw [sum_Icc_dyadic_decomp K]
          refine sum_congr rfl fun v _ ↦ ?_
          rw [sum_filter]
          refine sum_congr rfl fun n _ ↦ ?_
          by_cases hsq : Squarefree n
          · by_cases hnK : n ≤ K
            · by_cases hcond : Nat.Coprime n 30 ∧ K < m * n <;> simp [hsq, hnK, hcond]
            · simp [hsq, hnK]
          · simp [hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        · simp [hmK]
      rw [sum_congr rfl hinner, sum_comm]
    rw [hstep2]
    refine (sum_subset (filter_subset _ _) fun uv huv huvNot ↦ ?_).symm
    have hle4 : 4 * 2 ^ uv.1 * 2 ^ uv.2 ≤ K := by
      simp only [mem_filter, huv, true_and, not_lt] at huvNot; exact huvNot
    refine sum_eq_zero fun m hm ↦ sum_eq_zero fun n hn ↦ ?_
    have h1 : m * n < (2 * 2 ^ uv.1) * (2 * 2 ^ uv.2) :=
      Nat.mul_lt_mul'' (mem_Ico.mp hm).2 (mem_Ico.mp (mem_filter.mp hn).1).2
    have h2 : (2 * 2 ^ uv.1) * (2 * 2 ^ uv.2) = 4 * 2 ^ uv.1 * 2 ^ uv.2 := by ring
    have hnot : ¬ (K < m * n) := by omega
    simp [hnot]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  set M₀ : ℝ := C₀ * (A : ℝ) * (4 : ℝ) ^ j * (K : ℝ) ^ (-(7 : ℝ) * (j : ℝ) / 8 + 1 / 40)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  set B_const : ℝ := M₀ ^ (1 / (2 * (j : ℝ)))
  have hB_pow : B_const ^ (2 * j) = M₀ := by
    simp only [B_const]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM₀_nn]
    push_cast; rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hB_bound : ∀ uv ∈ T, ∑ a ∈ S_D, |block uv a| ^ (2 * j) ≤ B_const ^ (2 * j) := by
    intro uv huv
    rcases mem_filter.mp huv with ⟨huv_mem, huv_gt⟩
    rcases mem_product.mp huv_mem with ⟨hu_mem, hv_mem⟩
    set K₁ : ℕ := 2 ^ uv.1
    set K₂ : ℕ := 2 ^ uv.2
    have hK₁_pos : 1 ≤ K₁ := Nat.one_le_pow _ 2 (by decide)
    have hK₂_pos : 1 ≤ K₂ := Nat.one_le_pow _ 2 (by decide)
    have hK₁_le : K₁ ≤ K :=
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hu_mem))).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hK₂_le : K₂ ≤ K :=
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hv_mem))).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hAK₁₂ : (K₁ * K₂) ^ (3 * j) ≤ A := by
      have h1 : K₁ * K₂ ≤ K ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hK₁_le hK₂_le
      calc (K₁ * K₂) ^ (3 * j) ≤ (K ^ 2) ^ (3 * j) := Nat.pow_le_pow_left h1 _
        _ = K ^ (6 * j) := by rw [← pow_mul]; congr 1; ring
        _ ≤ A := hAK
    set β : ℕ → ℕ → ℝ := fun m n ↦
      if m ∈ Ico K₁ (2 * K₁) ∧ n ∈ Ico K₂ (2 * K₂) ∧
          m ≤ K ∧ n ≤ K ∧ Nat.Coprime n 30 ∧ K < m * n then
        (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ else 0
    have hβ_supp : ∀ m n, (m ∉ Ico K₁ (2 * K₁) ∨ n ∉ Ico K₂ (2 * K₂)) → β m n = 0 := by
      intro m n hmn; simp only [β]; rw [ite_eq_right_iff]; rintro ⟨hm, hn, _⟩
      exact hmn.elim (fun h ↦ absurd hm h) (fun h ↦ absurd hn h)
    have hβ_bd : ∀ m n, |β m n| ≤ ((K₁ * K₂ : ℕ) : ℝ)⁻¹ := by
      intro m n; simp only [β]
      split_ifs with h
      · rcases h with ⟨hm, hn, _⟩
        have hmul_ge : ((K₁ * K₂ : ℕ) : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
          push_cast
          exact mul_le_mul (by exact_mod_cast (mem_Ico.mp hm).1)
            (by exact_mod_cast (mem_Ico.mp hn).1) (by positivity) (by positivity)
        rw [abs_mul, abs_of_nonneg (a := ((m : ℝ) * (n : ℝ))⁻¹) (by positivity)]
        calc |(ArithmeticFunction.moebius n : ℝ)| * ((m : ℝ) * (n : ℝ))⁻¹
            ≤ 1 * ((m : ℝ) * (n : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right (abs_moebius_le_one n) (by positivity)
          _ = ((m : ℝ) * (n : ℝ))⁻¹ := one_mul _
          _ ≤ ((K₁ * K₂ : ℕ) : ℝ)⁻¹ := inv_anti₀ (by positivity) hmul_ge
      · rw [abs_zero]; positivity
    have hblock_eq : ∀ a : ℤ, block uv a =
        ∑ m ∈ Ico K₁ (2 * K₁), ∑ n ∈ (Ico K₂ (2 * K₂)).filter Squarefree,
          β m n * normedLocalExpSum a m * normedLocalExpSum a n := by
      intro a
      refine sum_congr rfl fun m hm ↦ sum_congr rfl fun n hn ↦ ?_
      have hnIco : n ∈ Ico K₂ (2 * K₂) := (mem_filter.mp hn).1
      simp only [β, hm, hnIco, true_and]
    have hmom := hconv hA hK₁_pos hK₂_pos hD hAK₁₂ β (((K₁ * K₂ : ℕ) : ℝ)⁻¹) hβ_supp hβ_bd
    simp_rw [← hblock_eq] at hmom
    have hD_pow : (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j ≤ (K : ℝ) ^ ((j : ℝ) / 8) := by
      have hmin_nn : 0 ≤ min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2)) :=
        le_min (by positivity) (by positivity)
      calc (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j
          ≤ ((D : ℝ) ^ ((3 : ℝ) / 2)) ^ j := pow_le_pow_left₀ hmin_nn (min_le_right _ _) j
        _ = (D : ℝ) ^ ((3 : ℝ) * (j : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; congr 1; ring
        _ ≤ ((K : ℝ) ^ ((1 : ℝ) / 12)) ^ ((3 : ℝ) * (j : ℝ) / 2) :=
            Real.rpow_le_rpow hD_pos.le hDK (by positivity)
        _ = (K : ℝ) ^ ((j : ℝ) / 8) := by rw [← Real.rpow_mul hK_pos.le]; congr 1; ring
    have hK₁₂_rpos : (0 : ℝ) < ((K₁ * K₂ : ℕ) : ℝ) := by positivity
    have hK₁₂_gt : (K : ℝ) / 4 ≤ ((K₁ * K₂ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have : K < 4 * K₁ * K₂ := huv_gt
      exact_mod_cast (by linarith : K ≤ (K₁ * K₂) * 4)
    have hK₁₂_pow : ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + 1 / 40) *
        (((K₁ * K₂ : ℕ) : ℝ)⁻¹) ^ (2 * j) ≤
        (4 : ℝ) ^ j * (K : ℝ) ^ (-(j : ℝ) + 1 / 40) := by
      rw [inv_pow, ← Real.rpow_natCast ((K₁ * K₂ : ℕ) : ℝ) (2 * j),
        ← Real.rpow_neg hK₁₂_rpos.le, ← Real.rpow_add hK₁₂_rpos,
        show (j : ℝ) + 1 / 40 + -((2 * j : ℕ) : ℝ) = -(j : ℝ) + 1 / 40 by push_cast; ring]
      have hexp_neg : -(j : ℝ) + 1 / 40 ≤ 0 := by
        linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj]
      calc ((K₁ * K₂ : ℕ) : ℝ) ^ (-(j : ℝ) + 1 / 40)
          ≤ ((K : ℝ) / 4) ^ (-(j : ℝ) + 1 / 40) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hK₁₂_gt hexp_neg
        _ = (K : ℝ) ^ (-(j : ℝ) + 1 / 40) / (4 : ℝ) ^ (-(j : ℝ) + 1 / 40) :=
            Real.div_rpow hK_pos.le (by norm_num) _
        _ = (4 : ℝ) ^ ((j : ℝ) - 1 / 40) * (K : ℝ) ^ (-(j : ℝ) + 1 / 40) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
              show -(-(j : ℝ) + 1 / 40) = (j : ℝ) - 1 / 40 by ring, mul_comm]
        _ ≤ (4 : ℝ) ^ j * (K : ℝ) ^ (-(j : ℝ) + 1 / 40) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← Real.rpow_natCast (4 : ℝ) j]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [hB_pow]
    calc ∑ a ∈ S_D, |block uv a| ^ (2 * j)
        ≤ C₀ * (A : ℝ) * (min (K₁ : ℝ) ((D : ℝ) ^ ((3 : ℝ) / 2))) ^ j *
            (((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + 1 / 40) *
              (((K₁ * K₂ : ℕ) : ℝ)⁻¹) ^ (2 * j)) := by linarith [hmom]
      _ ≤ C₀ * (A : ℝ) * (K : ℝ) ^ ((j : ℝ) / 8) *
            ((4 : ℝ) ^ j * (K : ℝ) ^ (-(j : ℝ) + 1 / 40)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_pow (by positivity))
            hK₁₂_pow (by positivity) (by positivity)
      _ = C₀ * (A : ℝ) * (4 : ℝ) ^ j *
            ((K : ℝ) ^ ((j : ℝ) / 8) * (K : ℝ) ^ (-(j : ℝ) + 1 / 40)) := by ring
      _ = M₀ := by rw [← Real.rpow_add hK_pos]; simp only [M₀]; congr 2; ring
  have hT_card : (T.card : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h1 : T.card ≤ L * L := (card_filter_le _ _).trans (by simp)
    calc (T.card : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (L : ℝ) ^ 2 := by push_cast; ring
  have hT_pow : (T.card : ℝ) ^ (2 * j) ≤ C_log ^ (4 * j) * (K : ℝ) ^ ((1 : ℝ) / 40) := by
    calc (T.card : ℝ) ^ (2 * j)
        ≤ ((L : ℝ) ^ 2) ^ (2 * j) := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_card _
      _ = (L : ℝ) ^ (4 * j) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (C_log * (K : ℝ) ^ (1 / (160 * (j : ℝ)))) ^ (4 * j) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hlog_bd K hK) _
      _ = C_log ^ (4 * j) * ((K : ℝ) ^ (1 / (160 * (j : ℝ)))) ^ (4 * j) := mul_pow _ _ _
      _ = C_log ^ (4 * j) * (K : ℝ) ^ ((1 : ℝ) / 40) := by
          rw [← Real.rpow_natCast ((K : ℝ) ^ _) (4 * j), ← Real.rpow_mul hK_pos.le]
          congr 2; push_cast; field_simp [hj_pos.ne']; norm_num
  simp_rw [htail_eq]
  calc ∑ a ∈ S_D, |∑ uv ∈ T, block uv a| ^ (2 * j)
      ≤ (∑ _uv ∈ T, B_const) ^ (2 * j) :=
        sum_abs_sum_pow_le T S_D block (by omega) (fun _ _ ↦ by positivity) hB_bound
    _ = (T.card : ℝ) ^ (2 * j) * M₀ := by rw [sum_const, nsmul_eq_mul, mul_pow, hB_pow]
    _ ≤ (C_log ^ (4 * j) * (K : ℝ) ^ ((1 : ℝ) / 40)) * M₀ :=
        mul_le_mul_of_nonneg_right hT_pow hM₀_nn
    _ = C_log ^ (4 * j) * C₀ * (4 : ℝ) ^ j * (A : ℝ) *
          ((K : ℝ) ^ ((1 : ℝ) / 40) * (K : ℝ) ^ (-(7 : ℝ) * (j : ℝ) / 8 + 1 / 40)) := by
        simp only [M₀]; ring
    _ ≤ C_log ^ (4 * j) * C₀ * (4 : ℝ) ^ j * (A : ℝ) * (K : ℝ) ^ (-(0.8 : ℝ) * (j : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_add hK_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK)
          (by linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj])

/-! ### 4. Bound for the Small-Euler-Product Set $\mathscr{E}_2$ -/

private lemma exists_pos_card_small_mollified_sum_le (j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K D : ℕ}, 1 ≤ A → 1 ≤ K → 1 ≤ D →
      K ^ (6 * j) ≤ A → (D : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 12) → ∀ {η : ℝ}, 0 < η →
      ((((Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ squarefullPart a.natAbs ≤ D)).filter
        (fun a ↦ ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
          |∑ n ∈ Icc 1 K, mollifiedCoeff a n| ≤ 2 * η ^ ((1 : ℝ) / 10))).card : ℝ) ≤
        C * (A : ℝ) * (η ^ ((1.8 : ℝ) * (j : ℝ)) +
          (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  set ε' : ℝ := ε / (18 * (j : ℝ) + 3)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨_, _, ⟨c₀, C₀, hc₀, hC₀, hprod⟩, htail_all⟩ := mollifiedCoeff_series_to_eulerProduct
  obtain ⟨C₄, hC₄, htail⟩ := htail_all hε'
  set k : ℕ := Nat.ceil (18 * (j : ℝ) * C₀)
  obtain ⟨C_tot, hC_tot, htot⟩ := Nat.exists_const_sum_Icc_int_div_totient_pow_le k
  set C_const : ℝ := C_tot * c₀ ^ (-(18 * (j : ℝ))) * (2 : ℝ) ^ (18 * (j : ℝ)) *
    max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ)))
  refine ⟨C_const, by positivity, fun {A K D} hA hK hD hAK hDK {η} hη ↦ ?_⟩
  set S_D := (Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ squarefullPart a.natAbs ≤ D)
  set E₂ := S_D.filter (fun a ↦ ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
    |∑ n ∈ Icc 1 K, mollifiedCoeff a n| ≤ 2 * η ^ ((1 : ℝ) / 10))
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  set X : ℝ := 2 * η ^ ((1 : ℝ) / 10)
  set Y : ℝ := C₄ * (A : ℝ) ^ ε' * (K : ℝ) ^ (ε' - (1 : ℝ) / 12)
  set R : ℝ := X + Y
  have hX_pos : 0 < X := by positivity
  have hY_pos : 0 < Y := by positivity
  have hR_pos : 0 < R := by positivity
  have hpt : ∀ a ∈ E₂,
      (c₀ / R) ^ (18 * (j : ℝ)) ≤ ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ k := by
    intro a ha
    rcases mem_filter.mp ha with ⟨haSD, hmod, hsum_le⟩
    rcases mem_filter.mp haSD with ⟨haIcc, ha0, hsqD⟩
    have ha_abs_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
    have ha_abs_le : a.natAbs ≤ A := by rcases mem_Icc.mp haIcc with ⟨hl, hr⟩; omega
    have haS : a ∈ nearlySquarefreeSet (D : ℝ) :=
      mem_nearlySquarefreeSet_iff.mpr ⟨ha0, by exact_mod_cast hsqD⟩
    have hγ_ge : c₀ * (∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ)⁻¹) ^ C₀) ≤
        eulerProductGamma a := (hprod ha0 hmod).2.2
    have hγ_diff := (htail hD hK hmod haS).2
    have hprod_eq : ∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ)⁻¹) ^ C₀ =
        ((a.natAbs.totient : ℝ) / (a.natAbs : ℝ)) ^ C₀ := by
      rw [prod_rpow_eq_rpow_prod _ _ (fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : (p : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; linarith
        linarith)]
      rw [Nat.prod_primeFactors_one_sub_inv_eq_totient_div ha_abs_ne]
    have hγ_le_R : eulerProductGamma a ≤ R := by
      have h1 : eulerProductGamma a ≤ |∑ n ∈ Icc 1 K, mollifiedCoeff a n| +
          |(∑ n ∈ Icc 1 K, mollifiedCoeff a n) - eulerProductGamma a| := by
        linarith [neg_abs_le ((∑ n ∈ Icc 1 K, mollifiedCoeff a n) - eulerProductGamma a),
          le_abs_self (∑ n ∈ Icc 1 K, mollifiedCoeff a n)]
      have h2 : C₄ * (a.natAbs : ℝ) ^ ε' * (K : ℝ) ^ (ε' - (1 : ℝ) / 6) * (D : ℝ) ≤ Y := by
        calc C₄ * (a.natAbs : ℝ) ^ ε' * (K : ℝ) ^ (ε' - (1 : ℝ) / 6) * (D : ℝ)
            ≤ C₄ * (A : ℝ) ^ ε' * (K : ℝ) ^ (ε' - (1 : ℝ) / 6) * (K : ℝ) ^ ((1 : ℝ) / 12) := by
              refine mul_le_mul ?_ hDK hD_pos.le (by positivity)
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ha_abs_le) hε'.le)
                hC₄.le) (by positivity)
          _ = Y := by
              simp only [Y]; rw [mul_assoc (C₄ * (A : ℝ) ^ ε'), ← Real.rpow_add hK_pos]
              congr 2; ring
      linarith
    have htot_pos : 0 < (a.natAbs.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha_abs_ne)
    have ha_rpos : 0 < (a.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha_abs_ne
    have hratio_pos : 0 < (a.natAbs : ℝ) / (a.natAbs.totient : ℝ) := div_pos ha_rpos htot_pos
    have hcR_le : c₀ / R ≤ ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ C₀ := by
      have hinv : ((a.natAbs.totient : ℝ) / (a.natAbs : ℝ)) ^ C₀ =
          (((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ C₀)⁻¹ := by
        rw [← Real.inv_rpow hratio_pos.le, inv_div]
      rw [hprod_eq, hinv] at hγ_ge
      have hmul_le : c₀ ≤ R * ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ C₀ := by
        have h2 := mul_le_mul_of_nonneg_right (hγ_ge.trans hγ_le_R)
          (Real.rpow_nonneg hratio_pos.le C₀)
        rwa [mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hratio_pos C₀).ne', mul_one] at h2
      rwa [div_le_iff₀ hR_pos, mul_comm]
    calc (c₀ / R) ^ (18 * (j : ℝ))
        ≤ (((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ C₀) ^ (18 * (j : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hcR_le (by positivity)
      _ = ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ (18 * (j : ℝ) * C₀) := by
          rw [← Real.rpow_mul hratio_pos.le, mul_comm C₀]
      _ ≤ ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_div_totient ha_abs_ne) (Nat.le_ceil _)
      _ = ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ k := Real.rpow_natCast _ k
  have hE₂_sub : E₂ ⊆ (Icc (-(A : ℤ)) A).filter (· ≠ 0) := fun a ha ↦
    let haSD := (mem_filter.mp ha).1
    mem_filter.mpr ⟨(mem_filter.mp haSD).1, (mem_filter.mp haSD).2.1⟩
  have hsum_le : (E₂.card : ℝ) * (c₀ / R) ^ (18 * (j : ℝ)) ≤ C_tot * (A : ℝ) := by
    calc (E₂.card : ℝ) * (c₀ / R) ^ (18 * (j : ℝ))
        = ∑ _a ∈ E₂, (c₀ / R) ^ (18 * (j : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ E₂, ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ k := sum_le_sum hpt
      _ ≤ ∑ a ∈ (Icc (-(A : ℤ)) A).filter (· ≠ 0),
            ((a.natAbs : ℝ) / (a.natAbs.totient : ℝ)) ^ k :=
          sum_le_sum_of_subset_of_nonneg hE₂_sub fun _ _ _ ↦ by positivity
      _ ≤ C_tot * (A : ℝ) := htot A
  have hE₂_le : (E₂.card : ℝ) ≤ C_tot * (A : ℝ) * c₀ ^ (-(18 * (j : ℝ))) * R ^ (18 * (j : ℝ)) := by
    have hinv : ((c₀ / R) ^ (18 * (j : ℝ)))⁻¹ = c₀ ^ (-(18 * (j : ℝ))) * R ^ (18 * (j : ℝ)) := by
      rw [Real.div_rpow hc₀.le hR_pos.le, inv_div, div_eq_mul_inv,
        ← Real.rpow_neg hc₀.le, mul_comm]
    have hpow_pos : 0 < (c₀ / R) ^ (18 * (j : ℝ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hsum_le (inv_nonneg.mpr hpow_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hpow_pos.ne', mul_one, hinv] at h1
    linarith
  have hX_pow : X ^ (18 * (j : ℝ)) = (2 : ℝ) ^ (18 * (j : ℝ)) * η ^ ((1.8 : ℝ) * (j : ℝ)) := by
    simp only [X]
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hη.le]
    congr 2; ring
  have hY_pow : Y ^ (18 * (j : ℝ)) ≤
      C₄ ^ (18 * (j : ℝ)) * ((A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
    simp only [Y]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₄.le (by positivity),
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hK_pos.le]
    have hK_split : (K : ℝ) ^ ((ε' - 1 / 12) * (18 * (j : ℝ))) =
        (K : ℝ) ^ (18 * (j : ℝ) * ε') * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)) := by
      rw [← Real.rpow_add hK_pos]; congr 1; ring
    rw [hK_split]
    have hK_to_A : (K : ℝ) ^ (18 * (j : ℝ) * ε') ≤ (A : ℝ) ^ (3 * ε') := by
      calc (K : ℝ) ^ (18 * (j : ℝ) * ε')
          = ((K : ℝ) ^ (6 * j)) ^ (3 * ε') := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; congr 1; push_cast; ring
        _ ≤ (A : ℝ) ^ (3 * ε') :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hAK) (by positivity)
    calc C₄ ^ (18 * (j : ℝ)) * (A : ℝ) ^ (ε' * (18 * (j : ℝ))) *
          ((K : ℝ) ^ (18 * (j : ℝ) * ε') * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)))
        ≤ C₄ ^ (18 * (j : ℝ)) * (A : ℝ) ^ (ε' * (18 * (j : ℝ))) *
            ((A : ℝ) ^ (3 * ε') * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_to_A (by positivity))
            (by positivity)
      _ = C₄ ^ (18 * (j : ℝ)) * (((A : ℝ) ^ (ε' * (18 * (j : ℝ))) * (A : ℝ) ^ (3 * ε')) *
            (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by ring
      _ = C₄ ^ (18 * (j : ℝ)) * ((A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
          rw [← Real.rpow_add hA_pos]; congr 3; simp only [ε']
          have hne : (18 * (j : ℝ) + 3) ≠ 0 := by positivity
          field_simp [hne]
  have hR_pow : R ^ (18 * (j : ℝ)) ≤
      (2 : ℝ) ^ (18 * (j : ℝ)) * max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))) *
        (η ^ ((1.8 : ℝ) * (j : ℝ)) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
    calc R ^ (18 * (j : ℝ))
        ≤ (2 : ℝ) ^ (18 * (j : ℝ)) * (X ^ (18 * (j : ℝ)) + Y ^ (18 * (j : ℝ))) :=
          rpow_add_le_two_rpow hX_pos.le hY_pos.le (by positivity)
      _ ≤ (2 : ℝ) ^ (18 * (j : ℝ)) *
            ((2 : ℝ) ^ (18 * (j : ℝ)) * η ^ ((1.8 : ℝ) * (j : ℝ)) +
              C₄ ^ (18 * (j : ℝ)) * ((A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith [hX_pow, hY_pow]) (by positivity)
      _ ≤ (2 : ℝ) ^ (18 * (j : ℝ)) *
            (max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))) *
              (η ^ ((1.8 : ℝ) * (j : ℝ)) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_right
            (le_max_left ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))))
            (Real.rpow_nonneg hη.le ((1.8 : ℝ) * (j : ℝ)))
          have h2 := mul_le_mul_of_nonneg_right
            (le_max_right ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))))
            (show 0 ≤ (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)) by positivity)
          linarith
      _ = (2 : ℝ) ^ (18 * (j : ℝ)) * max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))) *
            (η ^ ((1.8 : ℝ) * (j : ℝ)) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
          ring
  calc (E₂.card : ℝ)
      ≤ C_tot * (A : ℝ) * c₀ ^ (-(18 * (j : ℝ))) *
          ((2 : ℝ) ^ (18 * (j : ℝ)) * max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))) *
            (η ^ ((1.8 : ℝ) * (j : ℝ)) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)))) :=
        hE₂_le.trans (mul_le_mul_of_nonneg_left hR_pow (by positivity))
    _ = C_const * (A : ℝ) *
          (η ^ ((1.8 : ℝ) * (j : ℝ)) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
        simp only [C_const]; ring

/-! ### 5. Typical Lower Bound for the Truncated Singular Series -/

/-- Upper bound on the density of integers $a \in [-A, A]$ in the small-singular-series set
$\mathscr{E}(K; \eta)$ whenever $A \ge K^{6j}$. -/
theorem exists_pos_card_smallSingularSeriesSet_le (j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K : ℕ}, 1 ≤ A → 1 ≤ K → K ^ (6 * j) ≤ A → ∀ {η : ℝ}, 0 < η →
      (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ) /
          (A : ℝ) ≤
        C * (η ^ ((1.8 : ℝ) * j) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
          η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) + (K : ℝ) ^ (-(1 : ℝ) / 24)) := by
  obtain ⟨C_sf, hC_sf, hsf⟩ := exists_pos_card_sdiff_nearlySquarefreeSet_le
  obtain ⟨C₁, hC₁, hmoll⟩ := exists_pos_mollifierSum_moment_le j hj
  obtain ⟨C₂, hC₂, hE₂_bd⟩ := exists_pos_card_small_mollified_sum_le j hj hε
  obtain ⟨C₃, hC₃, htail⟩ := exists_pos_hyperbolic_tail_moment_le j hj
  set C_small : ℝ := 3 * (4096 : ℝ) ^ ((1 : ℝ) / 24)
  set C_big : ℝ := C₁ + C₂ + C₃ + C_sf * (2 : ℝ) ^ ((1 : ℝ) / 2)
  refine ⟨max C_small C_big, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {A K} hA hK hAK {η} hη ↦ ?_⟩
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set t1 : ℝ := η ^ ((1.8 : ℝ) * j)
  set t2 : ℝ := (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * j)
  set t3 : ℝ := η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j)
  set t4 : ℝ := (K : ℝ) ^ (-(1 : ℝ) / 24)
  set RHS : ℝ := t1 + t2 + t3 + t4
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  have ht4 : 0 ≤ t4 := by positivity
  have hRHS_nn : 0 ≤ RHS := by positivity
  by_cases hK_small : K < 4096
  · have hcard_le : (((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ) ≤
        3 * (A : ℝ) := by
      have h1 : ((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card ≤
          (Icc (-(A : ℤ)) A).card := card_filter_le _ _
      have h2 : ((Icc (-(A : ℤ)) A).card : ℝ) = 2 * (A : ℝ) + 1 := by
        rw [Int.card_Icc, show (A : ℤ) + 1 - -(A : ℤ) = ((2 * A + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
        push_cast; ring
      have h3 : (((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ) ≤
          2 * (A : ℝ) + 1 := by rw [← h2]; exact_mod_cast h1
      linarith [show (1 : ℝ) ≤ (A : ℝ) by exact_mod_cast hA]
    have hdiv_le : (((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ) /
        (A : ℝ) ≤ 3 := (div_le_iff₀ hA_pos).mpr hcard_le
    have hK_inv : (4096 : ℝ) ^ (-(1 : ℝ) / 24) ≤ t4 :=
      Real.rpow_le_rpow_of_nonpos hK_pos (by exact_mod_cast hK_small.le) (by norm_num)
    have h3_le : (3 : ℝ) ≤ C_small * t4 := by
      calc (3 : ℝ) = C_small * (4096 : ℝ) ^ (-(1 : ℝ) / 24) := by
            simp only [C_small]; rw [mul_assoc, ← Real.rpow_add (by norm_num)]; norm_num
        _ ≤ C_small * t4 := mul_le_mul_of_nonneg_left hK_inv (by positivity)
    calc (((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ) / (A : ℝ)
        ≤ 3 := hdiv_le
      _ ≤ C_small * t4 := h3_le
      _ ≤ max C_small C_big * t4 := mul_le_mul_of_nonneg_right (le_max_left _ _) ht4
      _ ≤ max C_small C_big * RHS :=
          mul_le_mul_of_nonneg_left (by dsimp only [RHS]; linarith)
            (le_trans (by positivity) (le_max_left _ _))
  · push Not at hK_small
    set D : ℕ := Nat.floor ((K : ℝ) ^ ((1 : ℝ) / 12))
    have hK12_ge2 : (2 : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 12) := by
      calc (2 : ℝ) = (4096 : ℝ) ^ ((1 : ℝ) / 12) := by
            rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (K : ℝ) ^ ((1 : ℝ) / 12) :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hK_small) (by norm_num)
    have hD2 : 2 ≤ D := Nat.le_floor hK12_ge2
    have hD1 : 1 ≤ D := by omega
    have hDK : (D : ℝ) ≤ (K : ℝ) ^ ((1 : ℝ) / 12) := Nat.floor_le (by positivity)
    have hDK_lower : (K : ℝ) ^ ((1 : ℝ) / 12) / 2 ≤ (D : ℝ) := by
      have hlt : (K : ℝ) ^ ((1 : ℝ) / 12) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
      have hD2r : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      linarith
    have hD_le_K : D ≤ K := by
      have h1 : (D : ℝ) ≤ (K : ℝ) :=
        hDK.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK)
          (by norm_num : (1 : ℝ) / 12 ≤ 1)).trans (by rw [Real.rpow_one]))
      exact_mod_cast h1
    have hK_le_A : K ≤ A := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ (6 * j) := Nat.pow_le_pow_right hK (by omega)
        _ ≤ A := hAK
    have hDA2 : D ≤ A ^ 2 := (hD_le_K.trans hK_le_A).trans (by nlinarith)
    have hAK3 : K ^ (3 * j) ≤ A :=
      (Nat.pow_le_pow_right hK (by omega : 3 * j ≤ 6 * j)).trans hAK
    set S_D := (Icc (-(A : ℤ)) A).filter (fun a ↦ a ≠ 0 ∧ squarefullPart a.natAbs ≤ D)
    set E_bad := (Icc (-(A : ℤ)) A).filter (· ∉ nearlySquarefreeSet (D : ℝ))
    set E₁ := S_D.filter (fun a ↦ η ^ (-(9 : ℝ) / 10) ≤ |mollifierSum a K|)
    set E₂ := S_D.filter (fun a ↦ ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
      |∑ n ∈ Icc 1 K, mollifiedCoeff a n| ≤ 2 * η ^ ((1 : ℝ) / 10))
    set E₃ := S_D.filter (fun a ↦ η ^ ((1 : ℝ) / 10) ≤
      |truncatedSingularSeries a K * mollifierSum a K - ∑ n ∈ Icc 1 K, mollifiedCoeff a n|)
    have hcover : (Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η) ⊆
        E_bad ∪ E₁ ∪ E₂ ∪ E₃ := by
      intro a ha
      rcases mem_filter.mp ha with ⟨haIcc, haSmall⟩
      by_cases haS : a ∈ nearlySquarefreeSet (D : ℝ)
      · rcases mem_nearlySquarefreeSet_iff.mp haS with ⟨ha0, hsqD⟩
        have haSD : a ∈ S_D := mem_filter.mpr ⟨haIcc, ha0, by exact_mod_cast hsqD⟩
        by_cases h1 : a ∈ E₁
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1))
        · by_cases h3 : a ∈ E₃
          · exact mem_union_right _ h3
          · refine mem_union_left _ (mem_union_right _ ?_)
            rcases mem_smallSingularSeriesSet_iff.mp haSmall with ⟨hmod, hs_le⟩
            have hM_lt : |mollifierSum a K| < η ^ (-(9 : ℝ) / 10) := by
              simp only [E₁, mem_filter, haSD, true_and, not_le] at h1; exact h1
            have hT_lt : |truncatedSingularSeries a K * mollifierSum a K -
                ∑ n ∈ Icc 1 K, mollifiedCoeff a n| < η ^ ((1 : ℝ) / 10) := by
              simp only [E₃, mem_filter, haSD, true_and, not_le] at h3; exact h3
            have hprod_le : |truncatedSingularSeries a K * mollifierSum a K| ≤
                η ^ ((1 : ℝ) / 10) := by
              rw [abs_mul]
              calc |truncatedSingularSeries a K| * |mollifierSum a K|
                  ≤ η * η ^ (-(9 : ℝ) / 10) := mul_le_mul hs_le hM_lt.le (abs_nonneg _) hη.le
                _ = η ^ (1 : ℝ) * η ^ (-(9 : ℝ) / 10) := by rw [Real.rpow_one]
                _ = η ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hη]; congr 1; norm_num
            have hsum_le : |∑ n ∈ Icc 1 K, mollifiedCoeff a n| ≤ 2 * η ^ ((1 : ℝ) / 10) := by
              have htri := abs_sub_abs_le_abs_sub
                (∑ n ∈ Icc 1 K, mollifiedCoeff a n)
                (truncatedSingularSeries a K * mollifierSum a K)
              rw [abs_sub_comm] at htri; linarith
            exact mem_filter.mpr ⟨haSD, hmod, hsum_le⟩
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨haIcc, haS⟩)))
    have hcard_union :
        (((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ) ≤
          (E_bad.card : ℝ) + (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) := by
      have hnat : ((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card ≤
          E_bad.card + E₁.card + E₂.card + E₃.card := by
        calc ((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card
            ≤ (E_bad ∪ E₁ ∪ E₂ ∪ E₃).card := card_le_card hcover
          _ ≤ (E_bad ∪ E₁ ∪ E₂).card + E₃.card := card_union_le _ _
          _ ≤ (E_bad ∪ E₁).card + E₂.card + E₃.card := by linarith [card_union_le (E_bad ∪ E₁) E₂]
          _ ≤ E_bad.card + E₁.card + E₂.card + E₃.card := by linarith [card_union_le E_bad E₁]
      exact_mod_cast hnat
    have hE_bad_le : (E_bad.card : ℝ) ≤ C_sf * (2 : ℝ) ^ ((1 : ℝ) / 2) * (A : ℝ) * t4 := by
      have hD_inv : (D : ℝ) ^ (-(1 : ℝ) / 2) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * t4 := by
        calc (D : ℝ) ^ (-(1 : ℝ) / 2)
            ≤ ((K : ℝ) ^ ((1 : ℝ) / 12) / 2) ^ (-(1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hDK_lower (by norm_num)
          _ = ((K : ℝ) ^ ((1 : ℝ) / 12)) ^ (-(1 : ℝ) / 2) / (2 : ℝ) ^ (-(1 : ℝ) / 2) :=
              Real.div_rpow (by positivity) (by norm_num) _
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * t4 := by
              rw [← Real.rpow_mul hK_pos.le, div_eq_mul_inv,
                show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
                inv_inv, mul_comm]
              dsimp only [t4]; congr 2; norm_num
      calc (E_bad.card : ℝ)
          ≤ C_sf * (D : ℝ) ^ (-(1 : ℝ) / 2) * (A : ℝ) := hsf hA hD1 hDA2
        _ ≤ C_sf * ((2 : ℝ) ^ ((1 : ℝ) / 2) * t4) * (A : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_inv hC_sf.le) hA_pos.le
        _ = C_sf * (2 : ℝ) ^ ((1 : ℝ) / 2) * (A : ℝ) * t4 := by ring
    have hE₁_le : (E₁.card : ℝ) ≤ C₁ * (A : ℝ) * t1 := by
      have hmark : (E₁.card : ℝ) * η ^ (-(1.8 : ℝ) * j) ≤ C₁ * (A : ℝ) := by
        have hpow_eq : (η ^ (-(9 : ℝ) / 10)) ^ (2 * j) = η ^ (-(1.8 : ℝ) * j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; congr 1; push_cast; ring
        calc (E₁.card : ℝ) * η ^ (-(1.8 : ℝ) * j)
            = ∑ _a ∈ E₁, (η ^ (-(9 : ℝ) / 10)) ^ (2 * j) := by
              rw [sum_const, nsmul_eq_mul, hpow_eq]
          _ ≤ ∑ a ∈ E₁, |mollifierSum a K| ^ (2 * j) :=
              sum_le_sum fun a ha ↦ pow_le_pow_left₀ (by positivity) (mem_filter.mp ha).2 _
          _ ≤ ∑ a ∈ S_D, |mollifierSum a K| ^ (2 * j) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
          _ ≤ C₁ * (A : ℝ) := hmoll hA hK hD1 hAK3
      have hmul := mul_le_mul_of_nonneg_right hmark (Real.rpow_nonneg hη.le ((1.8 : ℝ) * j))
      rw [mul_assoc, ← Real.rpow_add hη,
        show -(1.8 : ℝ) * (j : ℝ) + (1.8 : ℝ) * (j : ℝ) = 0 by ring,
        Real.rpow_zero, mul_one] at hmul
      exact hmul
    have hE₂_le : (E₂.card : ℝ) ≤ C₂ * (A : ℝ) * (t1 + t2) := hE₂_bd hA hK hD1 hAK hDK hη
    have hE₃_le : (E₃.card : ℝ) ≤ C₃ * (A : ℝ) * t3 := by
      have hmark : (E₃.card : ℝ) * η ^ ((0.2 : ℝ) * j) ≤
          C₃ * (A : ℝ) * (K : ℝ) ^ (-(0.8 : ℝ) * j) := by
        have hpow_eq : (η ^ ((1 : ℝ) / 10)) ^ (2 * j) = η ^ ((0.2 : ℝ) * j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; congr 1; push_cast; ring
        calc (E₃.card : ℝ) * η ^ ((0.2 : ℝ) * j)
            = ∑ _a ∈ E₃, (η ^ ((1 : ℝ) / 10)) ^ (2 * j) := by
              rw [sum_const, nsmul_eq_mul, hpow_eq]
          _ ≤ ∑ a ∈ E₃, |truncatedSingularSeries a K * mollifierSum a K -
                ∑ n ∈ Icc 1 K, mollifiedCoeff a n| ^ (2 * j) :=
              sum_le_sum fun a ha ↦ pow_le_pow_left₀ (by positivity) (mem_filter.mp ha).2 _
          _ ≤ ∑ a ∈ S_D, |truncatedSingularSeries a K * mollifierSum a K -
                ∑ n ∈ Icc 1 K, mollifiedCoeff a n| ^ (2 * j) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
          _ ≤ C₃ * (A : ℝ) * (K : ℝ) ^ (-(0.8 : ℝ) * j) := htail hA hK hD1 hAK hDK
      have hmul := mul_le_mul_of_nonneg_right hmark (Real.rpow_nonneg hη.le (-(0.2 : ℝ) * j))
      rw [mul_assoc, ← Real.rpow_add hη,
        show (0.2 : ℝ) * (j : ℝ) + -(0.2 : ℝ) * (j : ℝ) = 0 by ring,
        Real.rpow_zero, mul_one] at hmul
      dsimp only [t3]; linarith
    have htotal : (((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ) ≤
        C_big * (A : ℝ) * RHS := by
      have hC_sf2 : 0 ≤ C_sf * (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      have hb1 : (C₁ + C₂) * ((A : ℝ) * t1) ≤ C_big * ((A : ℝ) * t1) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_big]; linarith) (by positivity)
      have hb2 : C₂ * ((A : ℝ) * t2) ≤ C_big * ((A : ℝ) * t2) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_big]; linarith) (by positivity)
      have hb3 : C₃ * ((A : ℝ) * t3) ≤ C_big * ((A : ℝ) * t3) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_big]; linarith) (by positivity)
      have hb4 : (C_sf * (2 : ℝ) ^ ((1 : ℝ) / 2)) * ((A : ℝ) * t4) ≤ C_big * ((A : ℝ) * t4) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_big]; linarith) (by positivity)
      dsimp only [RHS]
      linarith [hcard_union, hE_bad_le, hE₁_le, hE₂_le, hE₃_le]
    rw [div_le_iff₀ hA_pos]
    calc (((Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ)
        ≤ C_big * (A : ℝ) * RHS := htotal
      _ ≤ max C_small C_big * (A : ℝ) * RHS :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hA_pos.le) hRHS_nn
      _ = max C_small C_big * RHS * (A : ℝ) := by ring

end Papers.arxiv_2304_08674
