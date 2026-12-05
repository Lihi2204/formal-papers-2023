module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Z. Kiss and Csaba Sándor,
   "Unique representations of integers by linear forms", arXiv:2303.09878,
   https://arxiv.org/abs/2303.09878, Journal of Combinatorial Theory, Series A (2025),
   doi:10.1016/j.jcta.2025.106007. Original paper copyright (c) 2023-2025 Sándor Z. Kiss and
   Csaba Sándor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09878.RepresentationLemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inductive Digit-Set Extension Step for Unique Linear-Form Representations

Inductive extension of the base-$b$ digit set $A_b$ across a block of length $U_{h+1} V_h$ for
Sándor Z. Kiss and Csaba Sándor, *"Unique representations of integers by linear forms"*
([arXiv:2303.09878](https://arxiv.org/abs/2303.09878)):

1. General single-step extension `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.claim_two_step`
   valid for all stages $h \ge 0$ (covering both the initial $h = 0$ digit-block induction and
   Claim 2 for $h \ge 1$): if $(\Lambda, A)$ satisfies `IsUniqueFinsuppRep`, agrees below
   $M_0 = b^{w U_{h+1} V_h}$ with $\Lambda_b(u_1, v_1, \dots, u_{h+1})$ and
   $A_b(u_1, v_1, \dots, u_{h+1}, w)$, and satisfies $M_0 \in A$, then agreement extends to
   $M_1 = b^{(w + 1) U_{h+1} V_h}$ with $\Lambda_b(u_1, v_1, \dots, u_{h+1})$ and
   $A_b(u_1, v_1, \dots, u_{h+1}, w + 1)$, while $M_1 \in A \cup \Lambda$ and
   $M_1 \notin A \cap \Lambda$.
2. Finite and unbounded iterations `IsUniqueFinsuppRep.claim_two_iter` and
   `IsUniqueFinsuppRep.claim_two_inf`, yielding $\Lambda = \Lambda_b(u_1, \dots, u_{h+1})$ and
   $A = A_b(u_1, \dots, u_{h+1}, \infty)$ when $b^{w U_{h+1} V_h} \in A$ for all $w \ge 1$.
3. Finite-tuple formulation `claim_two` on `Set.range lam` and closed intervals
   `Set.Iic (b ^ ... - 1)`, together with an explicit counterexample documenting the interval
   endpoint discrepancy in the statement of Claim 2 (`main.tex`, lines 411 and 414).

## Main declarations

* `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.claim_two_step`: single-step digit-set extension
  and next-threshold dichotomy under `IsUniqueFinsuppRep`.
* `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.claim_two_iter`: iterated multi-step digit-set
  extension across $1 \le q \le w$.
* `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.claim_two_inf`: unbounded limit yielding
  `digitSetInfLast b u v (h + 1)`.
* `Papers.arxiv_2303_09878.claim_two`: finite linear-form formulation of Claim 2 on
  `Set.Iic (b ^ ... - 1)`.
* `Papers.arxiv_2303_09878.errata_claim_two_counterexample`: compiling counterexample for the
  missing $v$ factor in the interval endpoint of Claim 2.

## Source correspondence

Corresponds to Section 2 (`main.tex`, lines 336–388, 409–425, and 530–611) of `arXiv:2303.09878`:
* Base stage $h = 0$ digit step (`main.tex`, lines 336–388) and general stage $h \ge 1$ Claim 2
  statement and proof (`main.tex`, lines 409–425 and 530–611): `IsUniqueFinsuppRep.claim_two_step`,
  `IsUniqueFinsuppRep.claim_two_iter`, `IsUniqueFinsuppRep.claim_two_inf`, `claim_two`.

## Formalization Notes

* In Claim 2 (`main.tex`, lines 411 and 414), the interval upper bound is written
  $\lambda^{U_{h+1} V_h} - 1$ instead of $\lambda^{v U_{h+1} V_h} - 1$ (which disagrees with the
  $h = 0$ formulation at line 336, the application at line 429, and the proof at lines 531–536);
  `errata_claim_two_counterexample` exhibits the failure for $v = 2$.
-/

public section

namespace Papers.arxiv_2303_09878

/-! ### 1. Arithmetic and mixed-radix helper lemmas -/

private lemma one_le_update_v_of_lt_succ {v : ℕ → ℕ} {h w' : ℕ} (hw' : 1 ≤ w')
    (hv : ∀ r < h, 1 ≤ v r) : ∀ r < h + 1, 1 ≤ Function.update v h w' r := by
  intro r hr
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · simpa only [Function.update_of_ne (Nat.ne_of_lt hlt)] using hv r hlt
  · simpa only [Function.update_self] using hw'

private lemma partialProd_update_v_succ_mul (u v : ℕ → ℕ) (h w' : ℕ) :
    partialProd u (h + 1) * partialProd (Function.update v h w') (h + 1) =
      w' * (partialProd u (h + 1) * partialProd v h) := by
  rw [partialProd_update_succ]; ring

private lemma one_lt_pow_of_pos_two {b k : ℕ} (hb : 2 ≤ b) (hk : 0 < k) : 1 < b ^ k :=
  pow_zero b ▸ Nat.pow_lt_pow_right hb hk

private lemma digitSetFin_update_succ_inter_Iio {b h w : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hw : 1 ≤ w) (hu : ∀ r < h + 1, 1 ≤ u r) (hv : ∀ r < h, 1 ≤ v r) :
    digitSetFin b u (Function.update v h (w + 1)) (h + 1) ∩
        Set.Iio (b ^ (w * (partialProd u (h + 1) * partialProd v h))) =
      digitSetFin b u (Function.update v h w) (h + 1) := by
  apply Set.Subset.antisymm
  · rintro a ⟨ha, ha_lt⟩
    rw [Set.mem_Iio] at ha_lt
    obtain ⟨δ, hsupp, hδ_lt, rfl⟩ := mem_digitSetFin_iff.mp ha
    rw [mem_digitSetFin_iff, mem_digitSums_iff]
    refine ⟨δ, fun t ht ↦ ?_, hδ_lt, rfl⟩
    have ht_lt : t < w * (partialProd u (h + 1) * partialProd v h) := by
      by_contra hge
      have hpow : b ^ (w * (partialProd u (h + 1) * partialProd v h)) ≤ b ^ t :=
        Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)
      have hne : δ t ≠ 0 := Finsupp.mem_support_iff.mp ht
      have hterm : b ^ t ≤ δ.sum (fun s d ↦ d * b ^ s) := le_trans
        (Nat.le_mul_of_pos_left (b ^ t) (Nat.pos_of_ne_zero hne))
        (Finset.single_le_sum (f := fun s ↦ δ s * b ^ s) (fun _ _ ↦ Nat.zero_le _) ht)
      omega
    obtain ⟨j, hj, rfl⟩ := mem_exponentTFin_iff.mp (hsupp ht)
    have hjlast_le : j (Fin.last h) * (partialProd u (h + 1) * partialProd v h) ≤
        ∑ r : Fin (h + 1),
          j r * (partialProd u ((r : ℕ) + 1) * partialProd (Function.update v h (w + 1)) r) := by
      simpa only [Fin.val_last, partialProd_update_self] using Finset.single_le_sum
        (f := fun r : Fin (h + 1) ↦
          j r * (partialProd u ((r : ℕ) + 1) * partialProd (Function.update v h (w + 1)) r))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last h))
    have hjlast_lt : j (Fin.last h) < w := by
      by_contra hge
      have := Nat.mul_le_mul_right (partialProd u (h + 1) * partialProd v h) (Nat.not_lt.mp hge)
      omega
    refine mem_exponentTFin_iff.mpr ⟨j, fun r ↦ ?_, ?_⟩
    · by_cases hr : (r : ℕ) = h
      · have r_eq : r = Fin.last h := Fin.ext hr
        subst r_eq
        simpa only [Fin.val_last, Function.update_self] using hjlast_lt
      · have hlt := hj r
        rw [Function.update_of_ne hr] at hlt ⊢; exact hlt
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hle : (r : ℕ) ≤ h := Nat.le_of_lt_succ r.isLt
      rw [partialProd_update_of_le hle, partialProd_update_of_le hle]
  · intro a ha
    refine ⟨digitSetFin_update_mono (Nat.le_succ w) ha, ?_⟩
    rw [Set.mem_Iio, ← partialProd_update_v_succ_mul]
    exact lt_of_mem_digitSetFin hb hu (one_le_update_v_of_lt_succ hw hv) ha

private lemma pow_mul_mem_digitSetFin_update_succ {b h w : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hv : ∀ r < h, 1 ≤ v r) :
    b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∈
      digitSetFin b u (Function.update v h (w + 1)) (h + 1) := by
  refine mem_digitSetFin_iff.mpr (pow_mem_digitSums hb (mem_exponentTFin_iff.mpr
    ⟨Fin.snoc (fun _ : Fin h ↦ 0) w, fun r ↦ ?_, ?_⟩))
  · refine Fin.lastCases
      (by simp only [Fin.snoc_last, Fin.val_last, Function.update_self, Nat.lt_succ_self])
      (fun r' ↦ ?_) r
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r'.isLt)]
    exact hv r' r'.isLt
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, zero_mul, Finset.sum_const_zero, zero_add, Fin.snoc_last,
      Fin.val_last, partialProd_update_self]

/-! ### 2. Case 4 collision analysis for the inductive digit-set step -/

private lemma claim_two_case_four_eq_pow {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h w t₀ : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b) (hw : 1 ≤ w)
    (hu : ∀ r < h + 1, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hM₀_lt : b ^ (w * (partialProd u (h + 1) * partialProd v h)) < b ^ t₀)
    (h_lt : ∀ m < b ^ t₀,
      (m ∈ Λ ↔ m ∈ coeffSetFin b u v (h + 1)) ∧
      (m ∈ A ↔ m ∈ digitSetFin b u (Function.update v h (w + 1)) (h + 1)))
    (hpow_A : b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∈ A)
    (ht₀_mem : t₀ ∈ exponentTFin u (Function.update v h (w + 1)) (h + 1))
    (hnΛ : b ^ t₀ ∈ Λ) : False := by
  let v' := Function.update v h (w + 1)
  let P := partialProd u (h + 1) * partialProd v h
  have hu1 : ∀ r < h + 1, 1 ≤ u r := fun r hr ↦ le_trans (by decide) (hu r hr)
  have hv1 : ∀ r < h, 1 ≤ v r := fun r hr ↦ le_trans (by decide) (hv r hr)
  have hP_ge : partialProd u h * partialProd v h ≤ P := by
    dsimp only [P]
    rw [partialProd_succ u h]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (hu1 h (Nat.lt_succ_self h)))
  have hwP_lt_t₀ : w * P < t₀ := by
    by_contra hge
    exact absurd hM₀_lt (not_lt.mpr (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
  obtain ⟨j, hj, ht₀_eq⟩ := mem_exponentTFin_iff.mp ht₀_mem
  let tLow := ∑ r : Fin h, j r.castSucc * (partialProd u ((r : ℕ) + 1) * partialProd v r)
  have htLow_mem : tLow ∈ exponentTFin u v h :=
    mem_exponentTFin_iff.mpr ⟨fun r ↦ j r.castSucc, fun r ↦ by
      simpa only [Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r.isLt)] using
        hj r.castSucc, rfl⟩
  have htLow_lt_P : tLow < P := lt_of_lt_of_le
    (lt_of_mem_exponentTFin (fun r hr ↦ hu1 r (Nat.lt_succ_of_lt hr)) hv1 htLow_mem) hP_ge
  have ht₀_decomp : t₀ = tLow + j (Fin.last h) * P := by
    rw [ht₀_eq, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, partialProd_update_self]
    refine congrArg (· + j (Fin.last h) * P) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [partialProd_update_of_le (le_of_lt r.isLt)]
  have hjlast_eq_w : j (Fin.last h) = w := by
    have hj_lt : j (Fin.last h) < w + 1 := by
      simpa only [v', Fin.val_last, Function.update_self] using hj (Fin.last h)
    have hj_ge : w ≤ j (Fin.last h) := by
      by_contra hlt
      have hmul : j (Fin.last h) * P + P ≤ w * P := by
        have := Nat.mul_le_mul_right P (show j (Fin.last h) + 1 ≤ w by omega)
        linarith
      omega
    omega
  have ht₀_eq_add : t₀ = tLow + w * P := hjlast_eq_w ▸ ht₀_decomp
  have htLow_pos : 0 < tLow := by omega
  let j' : Fin h → ℕ := fun r ↦ if j r.castSucc = 0 then 0 else v r - j r.castSucc
  let tLow' : ℕ := ∑ r : Fin h, j' r * (partialProd u ((r : ℕ) + 1) * partialProd v r)
  have htLow'_mem : tLow' ∈ exponentTFin u v h :=
    mem_exponentTFin_iff.mpr ⟨j', fun r ↦ by
      have hvr : 2 ≤ v r := hv r r.isLt
      by_cases hzr : j r.castSucc = 0
      · simp only [j', hzr, ↓reduceIte]; omega
      · simp only [j', hzr, ↓reduceIte]; omega, rfl⟩
  have htLow'_lt_P : tLow' < P := lt_of_lt_of_le
    (lt_of_mem_exponentTFin (fun r hr ↦ hu1 r (Nat.lt_succ_of_lt hr)) hv1 htLow'_mem) hP_ge
  let iS : Fin (h + 1) → ℕ := Fin.cons 0 (fun r : Fin h ↦ if j r.castSucc = 0 then 0 else 1)
  let s₂ : ℕ := ∑ r : Fin (h + 1), iS r * (partialProd u r * partialProd v r)
  have hs₂_mem : s₂ ∈ exponentSFin u v (h + 1) :=
    mem_exponentSFin_iff.mpr ⟨iS, fun r ↦ by
      refine Fin.cases ?_ ?_ r
      · simp only [iS, Fin.cons_zero]; exact hu1 0 (Nat.succ_pos h)
      · intro r'
        have hur : 2 ≤ u ((r' : ℕ) + 1) := hu ((r' : ℕ) + 1) (Nat.succ_lt_succ r'.isLt)
        by_cases hzr : j r'.castSucc = 0
        · simp only [iS, Fin.cons_succ, Fin.val_succ, hzr, ↓reduceIte]; omega
        · simp only [iS, Fin.cons_succ, Fin.val_succ, hzr, ↓reduceIte]; omega, rfl⟩
  have hs₂_lt_P : s₂ < P := by
    have hlt := lt_of_mem_exponentSFin (Nat.le_add_left 1 h) hu1
      (by simpa only [Nat.add_sub_cancel] using hv1) hs₂_mem
    simpa only [Nat.add_sub_cancel] using hlt
  have htLow_add_eq : tLow + tLow' = s₂ := by
    dsimp only [tLow, tLow', s₂]
    rw [Fin.sum_univ_succ]
    simp only [iS, Fin.cons_zero, zero_mul, zero_add, Fin.val_zero, Fin.cons_succ, Fin.val_succ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hzr : j r.castSucc = 0
    · simp [j', hzr]
    · have hj_le : j r.castSucc ≤ v r := by
        have hlt := hj r.castSucc
        simp only [Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r.isLt)] at hlt
        omega
      have hterm : (j r.castSucc + (v r - j r.castSucc)) *
          (partialProd u ((r : ℕ) + 1) * partialProd v r) =
          partialProd u ((r : ℕ) + 1) * partialProd v ((r : ℕ) + 1) := by
        rw [Nat.add_sub_cancel' hj_le, partialProd_succ v r]; ring
      simpa only [j', hzr, ↓reduceIte, ← add_mul, one_mul] using hterm
  have ha₁_At : b ^ tLow' ∈ digitSetFin b u v' (h + 1) := by
    have hmem : b ^ tLow' ∈ digitSetFin b u (Function.update v h 1) (h + 1) := by
      rw [digitSetFin_update_one]
      exact mem_digitSetFin_iff.mpr (pow_mem_digitSums hb htLow'_mem)
    exact digitSetFin_update_mono (Nat.le_add_left 1 w) hmem
  have ha₁_lt_M₀ : b ^ tLow' < b ^ (w * P) :=
    Nat.pow_lt_pow_right hb (lt_of_lt_of_le htLow'_lt_P (Nat.le_mul_of_pos_left P hw))
  have ha₁_lt : b ^ tLow' < b ^ t₀ := lt_trans ha₁_lt_M₀ hM₀_lt
  have ha₁_A : b ^ tLow' ∈ A := (h_lt (b ^ tLow') ha₁_lt).2.mpr ha₁_At
  have hμ₂_Λt : b ^ s₂ ∈ coeffSetFin b u v (h + 1) :=
    mem_coeffSetFin_iff.mpr ⟨s₂, hs₂_mem, rfl⟩
  have hμ₂_lt : b ^ s₂ < b ^ t₀ :=
    Nat.pow_lt_pow_right hb (lt_of_lt_of_le hs₂_lt_P
      (le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left P hw) hwP_lt_t₀)))
  have hμ₂_Λ : b ^ s₂ ∈ Λ := (h_lt (b ^ s₂) hμ₂_lt).1.mpr hμ₂_Λt
  have hmul : b ^ t₀ * b ^ tLow' = b ^ s₂ * b ^ (w * P) := by
    rw [← pow_add, ← pow_add]
    refine congrArg (b ^ ·) ?_
    omega
  have heq_a : b ^ tLow' = b ^ (w * P) := (hRep.eq_of_mul_eq_mul hnΛ hμ₂_Λ ha₁_A hpow_A
    (Nat.ne_of_gt (Nat.pow_pos (by omega))) (Nat.ne_of_gt (Nat.pow_pos (by omega))) hmul).2
  exact absurd heq_a (ne_of_lt ha₁_lt_M₀)

private lemma claim_two_case_four {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h w n : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b) (hw : 1 ≤ w)
    (hu : ∀ r < h + 1, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hM₀_lt : b ^ (w * (partialProd u (h + 1) * partialProd v h)) < n)
    (h_lt : ∀ m < n,
      (m ∈ Λ ↔ m ∈ coeffSetFin b u v (h + 1)) ∧
      (m ∈ A ↔ m ∈ digitSetFin b u (Function.update v h (w + 1)) (h + 1)))
    (hpow_A : b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∈ A)
    (hnAt : n ∈ digitSetFin b u (Function.update v h (w + 1)) (h + 1))
    (hnΛ : n ∈ Λ) : False := by
  let v' := Function.update v h (w + 1)
  let P := partialProd u (h + 1) * partialProd v h
  have hu1 : ∀ r < h + 1, 1 ≤ u r := fun r hr ↦ le_trans (by decide) (hu r hr)
  have hv1 : ∀ r < h, 1 ≤ v r := fun r hr ↦ le_trans (by decide) (hv r hr)
  have hn_pos : 0 < n := lt_trans (Nat.pow_pos (by omega)) hM₀_lt
  let t₀ := Nat.log b n
  have ht₀_le : b ^ t₀ ≤ n := Nat.pow_log_le_self b (Nat.ne_of_gt hn_pos)
  have ht₀_lt : n < b ^ (t₀ + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hdigit_pos : 0 < (n / b ^ t₀) % b := by
    have hdiv_ge : 1 ≤ n / b ^ t₀ := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr
      (by simpa only [one_mul] using ht₀_le)
    have hdiv_lt : n / b ^ t₀ < b := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr
      (by simpa only [pow_succ'] using ht₀_lt)
    rw [Nat.mod_eq_of_lt hdiv_lt]
    omega
  have ht₀_mem : t₀ ∈ exponentTFin u v' (h + 1) := by
    by_contra hnot
    have hzero := ((mem_digitSums_iff_forall_mod_eq_zero hb).mp (mem_digitSetFin_iff.mp hnAt))
      t₀ hnot
    omega
  rcases eq_or_lt_of_le ht₀_le with hpow_eq | hpow_lt
  · rw [← hpow_eq] at hM₀_lt h_lt hnΛ
    exact claim_two_case_four_eq_pow hRep hb hw hu hv hM₀_lt h_lt hpow_A ht₀_mem hnΛ
  · have hP_pos : 0 < P := Nat.mul_pos (partialProd_pos hu1) (partialProd_pos hv1)
    have hb_lt_M₀ : b < b ^ (w * P) := by
      have hwP_gt1 : 1 < w * P := by
        have hP_ge2 : 2 ≤ P := le_trans (by decide : 2 ≤ 2 ^ 1)
          (le_trans (Nat.pow_le_pow_right (by decide) (Nat.succ_pos h))
            (le_mul_of_le_of_one_le (two_pow_le_partialProd hu) (partialProd_pos hv1)))
        nlinarith
      simpa only [pow_one] using Nat.pow_lt_pow_right hb hwP_gt1
    have hb_lt_n : b < n := lt_trans hb_lt_M₀ hM₀_lt
    have hb_mem_Λ : b ∈ Λ := by
      refine (h_lt b hb_lt_n).1.mpr (mem_coeffSetFin_iff.mpr ⟨1, ?_, pow_one b⟩)
      refine mem_exponentSFin_iff.mpr ⟨Fin.cons 1 (fun _ : Fin h ↦ 0), fun r ↦ ?_, ?_⟩
      · refine Fin.cases ?_ ?_ r
        · have hu0 : 2 ≤ u 0 := hu 0 (Nat.succ_pos h)
          simp only [Fin.cons_zero, Fin.val_zero]; omega
        · intro r'; simp only [Fin.cons_succ]; exact hu1 _ (Nat.succ_lt_succ r'.isLt)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.val_zero, partialProd_zero, mul_one, Fin.cons_succ,
          zero_mul, Finset.sum_const_zero, add_zero]
    have hbt₀_At : b ^ t₀ ∈ digitSetFin b u v' (h + 1) :=
      mem_digitSetFin_iff.mpr (pow_mem_digitSums hb ht₀_mem)
    have hbt₀_A : b ^ t₀ ∈ A := (h_lt (b ^ t₀) hpow_lt).2.mpr hbt₀_At
    let q := b ^ (t₀ + 1) / n
    let r := b ^ (t₀ + 1) % n
    have hq_ge : 1 ≤ q :=
      (Nat.le_div_iff_mul_le hn_pos).mpr (by simpa only [one_mul] using le_of_lt ht₀_lt)
    have hq_lt : q < b := (Nat.div_lt_iff_lt_mul hn_pos).mpr (by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hpow_lt (by omega))
    have hr_lt : r < n := Nat.mod_lt _ hn_pos
    have hq_At : q ∈ digitSetFin b u v' (h + 1) := by
      have hq_zero : q ∈ digitSetFin b u v' 0 := by
        rw [digitSetFin_zero (by omega)]
        exact hq_lt
      exact digitSetFin_mono (Nat.zero_le (h + 1)) (one_le_update_v_of_lt_succ (by omega) hv1)
        hq_zero
    have hq_A : q ∈ A := (h_lt q (lt_trans hq_lt hb_lt_n)).2.mpr hq_At
    obtain ⟨g, ⟨hg_supp, hg_val, hg_sum⟩, -⟩ := (isUniqueFinsuppRep_iff.mp hRep).2.2 r
    have hn_not_supp : n ∉ g.support := by
      intro hmem
      have hle : n ≤ r := le_trans (Nat.le_mul_of_pos_right n
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)))
        (hg_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * g ν) (fun _ _ ↦ Nat.zero_le _) hmem)
      omega
    let g' : ℕ →₀ ℕ := g + Finsupp.single n q
    have hg'_supp : (↑g'.support : Set ℕ) ⊆ Λ := fun μ hμ ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add (Finset.mem_coe.mp hμ)) with hm | hm
      · exact hg_supp hm
      · have hsub := Finsupp.support_single_subset hm
        rw [Finset.mem_singleton] at hsub
        exact hsub ▸ hnΛ
    have hg'_val : ∀ μ ∈ g'.support, g' μ ∈ A := fun μ hμ ↦ by
      dsimp only [g']
      rw [Finsupp.add_apply]
      by_cases hμn : μ = n
      · subst hμn
        rw [Finsupp.notMem_support_iff.mp hn_not_supp, zero_add, Finsupp.single_eq_same]
        exact hq_A
      · rw [Finsupp.single_eq_of_ne hμn, add_zero]
        have hm : μ ∈ g.support := by
          rcases Finset.mem_union.mp (Finsupp.support_add (Finset.mem_coe.mp hμ)) with hm | hm
          · exact hm
          · have hsub := Finsupp.support_single_subset hm
            rw [Finset.mem_singleton] at hsub
            exact absurd hsub hμn
        exact hg_val μ hm
    have hg'_sum : g'.sum (fun μ c ↦ μ * c) = b ^ (t₀ + 1) := by
      dsimp only [g']
      rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
        hg_sum, Finsupp.sum_single_index (mul_zero n)]
      exact Nat.mod_add_div (b ^ (t₀ + 1)) n
    have hsingle_supp : (↑(Finsupp.single b (b ^ t₀)).support : Set ℕ) ⊆ Λ := by
      refine Set.Subset.trans (Finset.coe_subset.mpr Finsupp.support_single_subset) ?_
      simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hb_mem_Λ
    have hsingle_val : ∀ μ ∈ (Finsupp.single b (b ^ t₀)).support,
        Finsupp.single b (b ^ t₀) μ ∈ A := fun μ hμ ↦ by
      have hsub := Finsupp.support_single_subset hμ
      rw [Finset.mem_singleton] at hsub
      subst hsub
      simpa only [Finsupp.single_eq_same] using hbt₀_A
    have hsingle_sum : (Finsupp.single b (b ^ t₀)).sum (fun μ c ↦ μ * c) = b ^ (t₀ + 1) := by
      rw [Finsupp.sum_single_index (mul_zero b), pow_succ']
    have heq_f := hRep.eq_of_sum_eq hg'_supp hg'_val hsingle_supp hsingle_val
      (hg'_sum.trans hsingle_sum.symm)
    have hn_in_single : n ∈ (Finsupp.single b (b ^ t₀)).support := by
      rw [← heq_f, Finsupp.mem_support_iff]
      dsimp only [g']
      rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hn_not_supp, zero_add,
        Finsupp.single_eq_same]
      omega
    have hn_eq_b : n = b := Finset.mem_singleton.mp (Finsupp.support_single_subset hn_in_single)
    omega

/-! ### 3. Core induction for Claim 2 -/

private lemma claim_two_core {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h w : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b) (hw : 1 ≤ w)
    (hu : ∀ r < h + 1, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hΛ_init : Λ ∩ Set.Iio (b ^ (w * (partialProd u (h + 1) * partialProd v h))) =
      coeffSetFin b u v (h + 1))
    (hA_init : A ∩ Set.Iio (b ^ (w * (partialProd u (h + 1) * partialProd v h))) =
      digitSetFin b u (Function.update v h w) (h + 1))
    (hpow_A : b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∈ A)
    (hpow_Λ : b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∉ Λ) :
    Λ ∩ Set.Iio (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h))) =
      coeffSetFin b u v (h + 1) ∧
    A ∩ Set.Iio (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h))) =
      digitSetFin b u (Function.update v h (w + 1)) (h + 1) ∧
    b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) ∈ A ∪ Λ ∧
    b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) ∉ A ∩ Λ := by
  let v' := Function.update v h (w + 1)
  let P := partialProd u (h + 1) * partialProd v h
  let M₀ := b ^ (w * P)
  let M₁ := b ^ ((w + 1) * P)
  let Λt := coeffSetFin b u v (h + 1)
  let At := digitSetFin b u v' (h + 1)
  have hu1 : ∀ r < h + 1, 1 ≤ u r := fun r hr ↦ le_trans (by decide) (hu r hr)
  have hv1 : ∀ r < h, 1 ≤ v r := fun r hr ↦ le_trans (by decide) (hv r hr)
  have hv'1 : ∀ r < h + 1, 1 ≤ v' r := one_le_update_v_of_lt_succ (by omega) hv1
  have hP_pos : 0 < P := Nat.mul_pos (partialProd_pos hu1) (partialProd_pos hv1)
  have hM₁_gt1 : 1 < M₁ := one_lt_pow_of_pos_two hb (Nat.mul_pos (Nat.succ_pos w) hP_pos)
  have hΛt_eq : coeffSetFin b u v' (h + 1) = Λt :=
    coeffSetFin_congr (fun _ _ ↦ rfl) fun r hr ↦
      Function.update_of_ne (by omega) (w + 1) v
  have hΛt_lt_M₀ : ∀ μ ∈ Λt, μ < M₀ := fun μ hμ ↦ by
    have hlt := lt_of_mem_coeffSetFin hb (Nat.le_add_left 1 h) hu1
      (by simpa only [Nat.add_sub_cancel] using hv1) hμ
    rw [Nat.add_sub_cancel] at hlt
    exact lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by omega) (by simpa only [one_mul] using Nat.mul_le_mul_right P hw))
  have hΛt_sub_Λ : Λt ⊆ Λ := fun μ hμ ↦ (hΛ_init ▸ hμ : μ ∈ Λ ∩ Set.Iio M₀).1
  have hM₁_eq : b ^ (partialProd u (h + 1) * partialProd v' (h + 1)) = M₁ :=
    congrArg (b ^ ·) (partialProd_update_v_succ_mul u v h (w + 1))
  have hle_M₀ : ∀ n ≤ M₀, (n ∈ Λ ↔ n ∈ Λt) ∧ (n ∈ A ↔ n ∈ At) := by
    intro n hn
    rcases lt_or_eq_of_le hn with hlt | rfl
    · have hA_low : At ∩ Set.Iio M₀ = digitSetFin b u (Function.update v h w) (h + 1) :=
        digitSetFin_update_succ_inter_Iio hb hw hu1 hv1
      refine ⟨⟨fun hnΛ ↦ ?_, fun hnΛt ↦ hΛt_sub_Λ hnΛt⟩, ⟨fun hnA ↦ ?_, fun hnAt ↦ ?_⟩⟩
      · have hmem : n ∈ Λ ∩ Set.Iio M₀ := ⟨hnΛ, hlt⟩
        rwa [hΛ_init] at hmem
      · have hmem : n ∈ A ∩ Set.Iio M₀ := ⟨hnA, hlt⟩
        rw [hA_init, ← hA_low] at hmem; exact hmem.1
      · have hmem : n ∈ At ∩ Set.Iio M₀ := ⟨hnAt, hlt⟩
        rw [hA_low, ← hA_init] at hmem; exact hmem.1
    · exact ⟨⟨fun hΛ ↦ (hpow_Λ hΛ).elim, fun hΛt ↦ (lt_irrefl M₀ (hΛt_lt_M₀ M₀ hΛt)).elim⟩,
        ⟨fun _ ↦ pow_mul_mem_digitSetFin_update_succ hb hv1, fun _ ↦ hpow_A⟩⟩
  have hall : ∀ n, n < M₁ → (n ∈ Λ ↔ n ∈ Λt) ∧ (n ∈ A ↔ n ∈ At) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn_M₁
      rcases le_or_gt n M₀ with hn_le | hM₀_lt
      · exact hle_M₀ n hn_le
      · have h_lt : ∀ m < n, (m ∈ Λ ↔ m ∈ Λt) ∧ (m ∈ A ↔ m ∈ At) :=
          fun m hm ↦ ih m hm (lt_trans hm hn_M₁)
        have hn_not_Λt : n ∉ Λt :=
          fun hΛt ↦ absurd (hΛt_lt_M₀ n hΛt) (not_lt.mpr (le_of_lt hM₀_lt))
        have hn_lt_pow : n < b ^ (partialProd u (h + 1) * partialProd v' (h + 1)) :=
          hM₁_eq.symm ▸ hn_M₁
        obtain ⟨f, ⟨hf_supp, hf_val, hf_sum⟩, hf_uniq⟩ :=
          existsUnique_finsupp_coeffSetFin_digitSetFin hb hu1 hv'1 hn_lt_pow
        have hf_supp_Λt : (↑f.support : Set ℕ) ⊆ Λt := fun μ hμ ↦ by
          have hmem := hf_supp hμ; rwa [hΛt_eq] at hmem
        have hf_supp_Λ : (↑f.support : Set ℕ) ⊆ Λ := fun μ hμ ↦ hΛt_sub_Λ (hf_supp_Λt hμ)
        have hn_not_Λ : n ∉ Λ := fun hnΛ ↦ by
          by_cases hnAt : n ∈ At
          · exact claim_two_case_four hRep hb hw hu hv hM₀_lt h_lt hpow_A hnAt hnΛ
          · have hf_A : ∀ μ ∈ f.support, f μ ∈ A := fun μ hμ ↦ by
              have hμ_pos : 1 ≤ μ := hRep.one_le_of_mem_left (hf_supp_Λ hμ)
              have ha_le : f μ ≤ n := le_trans (Nat.le_mul_of_pos_left (f μ) hμ_pos)
                (hf_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * f ν) (fun _ _ ↦ Nat.zero_le _) hμ)
              have ha_ne : f μ ≠ n := fun heq ↦ hnAt (heq ▸ hf_val μ hμ)
              exact (h_lt (f μ) (lt_of_le_of_ne ha_le ha_ne)).2.mpr (hf_val μ hμ)
            have heq := hRep.eq_single_of_sum_eq_mul hf_supp_Λ hf_A hnΛ hRep.one_mem_right
              one_ne_zero (hf_sum.trans (mul_one n).symm)
            have hn_supp : n ∈ f.support := by
              rw [heq, Finsupp.support_single n one_ne_zero]; exact Finset.mem_singleton_self n
            exact hn_not_Λt (hf_supp_Λt hn_supp)
        refine ⟨⟨fun hΛ ↦ (hn_not_Λ hΛ).elim, fun hΛt ↦ (hn_not_Λt hΛt).elim⟩,
          ⟨fun hnA ↦ ?_, fun hnAt ↦ ?_⟩⟩
        · by_contra hnAt
          have hf_A : ∀ μ ∈ f.support, f μ ∈ A := fun μ hμ ↦ by
            have hμ_pos : 1 ≤ μ := hRep.one_le_of_mem_left (hf_supp_Λ hμ)
            have ha_le : f μ ≤ n := le_trans (Nat.le_mul_of_pos_left (f μ) hμ_pos)
              (hf_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * f ν) (fun _ _ ↦ Nat.zero_le _) hμ)
            have ha_ne : f μ ≠ n := fun heq ↦ hnAt (heq ▸ hf_val μ hμ)
            exact (h_lt (f μ) (lt_of_le_of_ne ha_le ha_ne)).2.mpr (hf_val μ hμ)
          have hn_ne : n ≠ 0 := by omega
          have heq := hRep.eq_single_of_sum_eq_mul hf_supp_Λ hf_A hRep.one_mem_left hnA hn_ne
            (hf_sum.trans (one_mul n).symm)
          have h1_supp : 1 ∈ f.support := by
            rw [heq, Finsupp.support_single 1 hn_ne]; exact Finset.mem_singleton_self 1
          have hf1 : f 1 = n := by
            simpa only [Finsupp.single_eq_same] using DFunLike.congr_fun heq 1
          exact hnAt (hf1 ▸ hf_val 1 h1_supp)
        · by_contra hnA
          obtain ⟨g, ⟨hg_supp, hg_val, hg_sum⟩, -⟩ := (isUniqueFinsuppRep_iff.mp hRep).2.2 n
          have hg_Λt : (↑g.support : Set ℕ) ⊆ coeffSetFin b u v' (h + 1) := fun μ hμ ↦ by
            have ha_pos : 1 ≤ g μ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hμ)
            have hμ_le : μ ≤ n := le_trans (Nat.le_mul_of_pos_right μ ha_pos)
              (hg_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * g ν) (fun _ _ ↦ Nat.zero_le _) hμ)
            have hμ_ne : μ ≠ n := fun heq ↦ hn_not_Λ (heq ▸ hg_supp hμ)
            exact hΛt_eq.symm ▸ (h_lt μ (lt_of_le_of_ne hμ_le hμ_ne)).1.mp (hg_supp hμ)
          have hg_At : ∀ μ ∈ g.support, g μ ∈ digitSetFin b u v' (h + 1) := fun μ hμ ↦ by
            have hμ_pos : 1 ≤ μ := hRep.one_le_of_mem_left (hg_supp hμ)
            have ha_le : g μ ≤ n := le_trans (Nat.le_mul_of_pos_left (g μ) hμ_pos)
              (hg_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * g ν) (fun _ _ ↦ Nat.zero_le _) hμ)
            have ha_ne : g μ ≠ n := fun heq ↦ hnA (heq ▸ hg_val μ hμ)
            exact (h_lt (g μ) (lt_of_le_of_ne ha_le ha_ne)).2.mp (hg_val μ hμ)
          have h1_Λt : 1 ∈ coeffSetFin b u v' (h + 1) := one_mem_coeffSetFin hu1
          have hg₁_supp : (Finsupp.single 1 n).support = {1} :=
            Finsupp.support_single 1 (by omega)
          have hg_eq_f := hf_uniq g ⟨hg_Λt, hg_At, hg_sum⟩
          have hg₁_eq_f := hf_uniq (Finsupp.single 1 n) ⟨by
            rw [hg₁_supp, Finset.coe_singleton, Set.singleton_subset_iff]; exact h1_Λt,
            fun μ hμ ↦ by
              rw [hg₁_supp, Finset.mem_singleton] at hμ; subst hμ
              simpa only [Finsupp.single_eq_same] using hnAt,
            by rw [Finsupp.sum, hg₁_supp, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]⟩
          have hg1_eq_n : g 1 = n := by
            simpa only [Finsupp.single_eq_same] using
              DFunLike.congr_fun (hg_eq_f.trans hg₁_eq_f.symm) 1
          have h1_supp_g : 1 ∈ g.support := Finsupp.mem_support_iff.mpr (by omega)
          exact hnA (hg1_eq_n ▸ hg_val 1 h1_supp_g)
  have hΛ_M₁ : Λ ∩ Set.Iio M₁ = Λt := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_Iio]
    refine ⟨fun ⟨hnΛ, hn_lt⟩ ↦ (hall n hn_lt).1.mp hnΛ, fun hnΛt ↦ ?_⟩
    have hn_lt : n < M₁ := lt_of_lt_of_le (hΛt_lt_M₀ n hnΛt)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right P (Nat.le_succ w)))
    exact ⟨(hall n hn_lt).1.mpr hnΛt, hn_lt⟩
  have hA_M₁ : A ∩ Set.Iio M₁ = At := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_Iio]
    refine ⟨fun ⟨hnA, hn_lt⟩ ↦ (hall n hn_lt).2.mp hnA, fun hnAt ↦ ?_⟩
    have hn_lt : n < M₁ := hM₁_eq ▸ lt_of_mem_digitSetFin hb hu1 hv'1 hnAt
    exact ⟨(hall n hn_lt).2.mpr hnAt, hn_lt⟩
  have hthresh := hRep.mem_union_and_not_mem_inter_of_threshold hM₁_gt1 hΛ_M₁ hA_M₁
    fun f hf_supp hf_val ↦ by
      have hlt := finsupp_sum_lt_of_coeffSetFin_digitSetFin hb hu1 hv'1
        (hΛt_eq.symm ▸ hf_supp) hf_val
      simpa only [hM₁_eq] using hlt
  exact ⟨hΛ_M₁, hA_M₁, hthresh.1, hthresh.2⟩

/-! ### 4. Public extension theorems and errata counterexamples -/

/-- Single-step extension of the digit set across a block of length $U_{h+1} V_h$ under
`IsUniqueFinsuppRep`: if `2 ≤ b`, `1 ≤ w`, `2 ≤ u r` for `r < h + 1`, `2 ≤ v r` for `r < h`,
`Λ` and `A` agree below $b^{w U_{h+1} V_h}$ with `coeffSetFin b u v (h + 1)` and
`digitSetFin b u (Function.update v h w) (h + 1)`, and $b^{w U_{h+1} V_h} \in A$, then `Λ` and `A`
agree below $b^{(w + 1) U_{h+1} V_h}$ with `coeffSetFin b u v (h + 1)` and
`digitSetFin b u (Function.update v h (w + 1)) (h + 1)`, while $b^{(w + 1) U_{h+1} V_h}$ belongs
to `A ∪ Λ` and not to `A ∩ Λ`. -/
theorem IsUniqueFinsuppRep.claim_two_step {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h w : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b) (hw : 1 ≤ w)
    (hu : ∀ r < h + 1, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hΛ_init : Λ ∩ Set.Iio (b ^ (w * (partialProd u (h + 1) * partialProd v h))) =
      coeffSetFin b u v (h + 1))
    (hA_init : A ∩ Set.Iio (b ^ (w * (partialProd u (h + 1) * partialProd v h))) =
      digitSetFin b u (Function.update v h w) (h + 1))
    (hpow_A : b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∈ A) :
    Λ ∩ Set.Iio (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h))) =
      coeffSetFin b u v (h + 1) ∧
    A ∩ Set.Iio (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h))) =
      digitSetFin b u (Function.update v h (w + 1)) (h + 1) ∧
    b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) ∈ A ∪ Λ ∧
    b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) ∉ A ∩ Λ := by
  have hu1 : ∀ r < h + 1, 1 ≤ u r := fun r hr ↦ le_trans (by decide) (hu r hr)
  have hv1 : ∀ r < h, 1 ≤ v r := fun r hr ↦ le_trans (by decide) (hv r hr)
  have hM₀_gt1 : 1 < b ^ (w * (partialProd u (h + 1) * partialProd v h)) :=
    one_lt_pow_of_pos_two hb
      (Nat.mul_pos hw (Nat.mul_pos (partialProd_pos hu1) (partialProd_pos hv1)))
  have hpow_Λ : b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∉ Λ :=
    fun hΛ ↦ hRep.not_mem_inter_of_one_lt hM₀_gt1 ⟨hΛ, hpow_A⟩
  exact claim_two_core hRep hb hw hu hv hΛ_init hA_init hpow_A hpow_Λ

/-- Iterated multi-step extension of the digit set under `IsUniqueFinsuppRep`: if `Λ` and `A`
agree below $b^{U_{h+1} V_h}$ with `coeffSetFin b u v (h + 1)` and `digitSetFin b u v h`, and
$b^{q U_{h+1} V_h} \in A$ for every `1 ≤ q ≤ w` (with `1 ≤ w`), then `Λ` and `A` agree below
$b^{(w + 1) U_{h+1} V_h}$ with `coeffSetFin b u v (h + 1)` and
`digitSetFin b u (Function.update v h (w + 1)) (h + 1)`, while $b^{(w + 1) U_{h+1} V_h}$ belongs
to `A ∪ Λ` and not to `A ∩ Λ`. -/
theorem IsUniqueFinsuppRep.claim_two_iter {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b)
    (hu : ∀ r < h + 1, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hΛ₁ : Λ ∩ Set.Iio (b ^ (partialProd u (h + 1) * partialProd v h)) =
      coeffSetFin b u v (h + 1))
    (hA₁ : A ∩ Set.Iio (b ^ (partialProd u (h + 1) * partialProd v h)) =
      digitSetFin b u v h)
    {w : ℕ} (hw : 1 ≤ w)
    (hpow_A : ∀ q, 1 ≤ q → q ≤ w → b ^ (q * (partialProd u (h + 1) * partialProd v h)) ∈ A) :
    Λ ∩ Set.Iio (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h))) =
      coeffSetFin b u v (h + 1) ∧
    A ∩ Set.Iio (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h))) =
      digitSetFin b u (Function.update v h (w + 1)) (h + 1) ∧
    b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) ∈ A ∪ Λ ∧
    b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) ∉ A ∩ Λ := by
  induction hw with
  | refl =>
    have hΛ₁' : Λ ∩ Set.Iio (b ^ (1 * (partialProd u (h + 1) * partialProd v h))) =
        coeffSetFin b u v (h + 1) := by rwa [one_mul]
    have hA₁' : A ∩ Set.Iio (b ^ (1 * (partialProd u (h + 1) * partialProd v h))) =
        digitSetFin b u (Function.update v h 1) (h + 1) := by
      rw [one_mul, digitSetFin_update_one]; exact hA₁
    exact hRep.claim_two_step hb le_rfl hu hv hΛ₁' hA₁' (hpow_A 1 le_rfl le_rfl)
  | @step k hk ih =>
    obtain ⟨hΛ_k, hA_k, -, -⟩ :=
      ih fun q hq1 hqk ↦ hpow_A q hq1 (Nat.le_succ_of_le hqk)
    exact hRep.claim_two_step hb (Nat.le_succ_of_le hk) hu hv hΛ_k hA_k
      (hpow_A (k + 1) (Nat.le_succ_of_le hk) le_rfl)

/-- Unbounded limit of Claim 2: if $b^{w U_{h+1} V_h} \in A$ for every `1 ≤ w`, then `Λ` and `A`
equal `coeffSetFin b u v (h + 1)` and `digitSetInfLast b u v (h + 1)` globally. -/
theorem IsUniqueFinsuppRep.claim_two_inf {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b)
    (hu : ∀ r < h + 1, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hΛ₁ : Λ ∩ Set.Iio (b ^ (partialProd u (h + 1) * partialProd v h)) =
      coeffSetFin b u v (h + 1))
    (hA₁ : A ∩ Set.Iio (b ^ (partialProd u (h + 1) * partialProd v h)) =
      digitSetFin b u v h)
    (hpow_all : ∀ w, 1 ≤ w → b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∈ A) :
    Λ = coeffSetFin b u v (h + 1) ∧ A = digitSetInfLast b u v (h + 1) := by
  have hu1 : ∀ r < h + 1, 1 ≤ u r := fun r hr ↦ le_trans (by decide) (hu r hr)
  have hv1 : ∀ r < h, 1 ≤ v r := fun r hr ↦ le_trans (by decide) (hv r hr)
  have hP_pos : 0 < partialProd u (h + 1) * partialProd v h :=
    Nat.mul_pos (partialProd_pos hu1) (partialProd_pos hv1)
  have hbound : ∀ n : ℕ, ∃ w : ℕ, 1 ≤ w ∧
      n < b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) := fun n ↦ by
    refine ⟨n + 1, Nat.le_add_left 1 n, lt_of_lt_of_le (n.lt_pow_self hb) ?_⟩
    refine Nat.pow_le_pow_right (by omega) ?_
    nlinarith
  refine ⟨?_, ?_⟩
  · ext n
    obtain ⟨w, hw, hn⟩ := hbound n
    obtain ⟨hΛ_w, -, -, -⟩ := hRep.claim_two_iter hb hu hv hΛ₁ hA₁ hw (fun q hq _ ↦ hpow_all q hq)
    have hmem :
        n ∈ Λ ↔ n ∈ Λ ∩ Set.Iio (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h))) :=
      ⟨fun h1 ↦ ⟨h1, hn⟩, fun h1 ↦ h1.1⟩
    rw [hmem, hΛ_w]
  · ext n
    rw [digitSetInfLast_eq_iUnion (Nat.le_add_left 1 h), Set.mem_iUnion₂]
    simp only [Nat.add_sub_cancel, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hnA
      obtain ⟨w, hw, hn⟩ := hbound n
      obtain ⟨-, hA_w, -, -⟩ := hRep.claim_two_iter hb hu hv hΛ₁ hA₁ hw (fun q hq _ ↦ hpow_all q hq)
      have hn' : n ∈ digitSetFin b u (Function.update v h (w + 1)) (h + 1) :=
        hA_w ▸ ⟨hnA, hn⟩
      exact ⟨w + 1, Nat.le_add_left 1 w, hn'⟩
    · rintro ⟨w', hw', hn'⟩
      obtain ⟨-, hA_w, -, -⟩ :=
        hRep.claim_two_iter hb hu hv hΛ₁ hA₁ hw' (fun q hq _ ↦ hpow_all q hq)
      have hn_lt : n < b ^ ((w' + 1) * (partialProd u (h + 1) * partialProd v h)) := by
        have hlt := lt_of_mem_digitSetFin hb hu1
          (one_le_update_v_of_lt_succ hw' hv1) hn'
        rw [partialProd_update_v_succ_mul] at hlt
        exact lt_of_lt_of_le hlt
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (Nat.le_succ w')))
      have hn_sub : n ∈ digitSetFin b u (Function.update v h (w' + 1)) (h + 1) :=
        digitSetFin_update_mono (Nat.le_succ w') hn'
      exact (hA_w ▸ hn_sub : n ∈ A ∩ Set.Iio _).1

private lemma one_lt_partialProd_of_one_le_two {u : ℕ → ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hu : ∀ r < h, 2 ≤ u r) : 1 < partialProd u h :=
  lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
    (le_trans (Nat.pow_le_pow_right (by decide) hh) (two_pow_le_partialProd hu))

private lemma Iic_pred_eq_Iio_of_one_lt_two {M : ℕ} (hM : 1 < M) :
    Set.Iic (M - 1) = Set.Iio M := by
  ext x; simp only [Set.mem_Iic, Set.mem_Iio]; omega

/-- Finite linear-form digit-set extension step (Claim 2): for strictly increasing positive
coefficients `lam : Fin m → ℕ` with `∀ n, linearRepCount A lam n = 1`, base `2 ≤ b`, stage `h`,
step index `1 ≤ w`, and bounds `2 ≤ u r` (`r < h + 1`), `2 ≤ v r` (`r < h`), if `Set.range lam`
and `A` agree on `Set.Iic (b ^ (w * (partialProd u (h + 1) * partialProd v h)) - 1)` with
`coeffSetFin b u v (h + 1)` and `digitSetFin b u (Function.update v h w) (h + 1)`, and
`b ^ (w * (partialProd u (h + 1) * partialProd v h))` lies in `A` and not in `Set.range lam`, then
agreement extends to `Set.Iic (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) - 1)`
with `coeffSetFin b u v (h + 1)` and `digitSetFin b u (Function.update v h (w + 1)) (h + 1)`,
while `b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h))` belongs to `A ∪ Set.range lam`
and not to `A ∩ Set.range lam`. -/
theorem claim_two {m b h w : ℕ} {lam : Fin m → ℕ} {A : Set ℕ} {u v : ℕ → ℕ}
    (hlam_pos : ∀ i, 1 ≤ lam i) (hlam_mono : StrictMono lam)
    (hR : ∀ n : ℕ, linearRepCount A lam n = 1)
    (hb : 2 ≤ b) (hw : 1 ≤ w)
    (hu : ∀ r < h + 1, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hΛ_init : Set.range lam ∩ Set.Iic (b ^ (w * (partialProd u (h + 1) * partialProd v h)) - 1) =
      coeffSetFin b u v (h + 1))
    (hA_init : A ∩ Set.Iic (b ^ (w * (partialProd u (h + 1) * partialProd v h)) - 1) =
      digitSetFin b u (Function.update v h w) (h + 1))
    (hpow_A : b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∈ A)
    (hpow_Λ : b ^ (w * (partialProd u (h + 1) * partialProd v h)) ∉ Set.range lam) :
    Set.range lam ∩ Set.Iic (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) - 1) =
      coeffSetFin b u v (h + 1) ∧
    A ∩ Set.Iic (b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) - 1) =
      digitSetFin b u (Function.update v h (w + 1)) (h + 1) ∧
    b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) ∈ A ∪ Set.range lam ∧
    b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) ∉ A ∩ Set.range lam := by
  have hRep : IsUniqueFinsuppRep (Set.range lam) A :=
    (forall_linearRepCount_eq_one_iff_isUniqueFinsuppRep hlam_pos hlam_mono).mp hR
  have hv1 : ∀ r < h, 1 ≤ v r := fun r hr ↦ le_trans (by decide) (hv r hr)
  have hP_pos : 0 < partialProd u (h + 1) * partialProd v h :=
    Nat.mul_pos (zero_lt_one.trans (one_lt_partialProd_of_one_le_two (Nat.succ_pos h) hu))
      (partialProd_pos hv1)
  have hM₀_gt1 : 1 < b ^ (w * (partialProd u (h + 1) * partialProd v h)) :=
    one_lt_pow_of_pos_two hb (Nat.mul_pos hw hP_pos)
  have hM₁_gt1 : 1 < b ^ ((w + 1) * (partialProd u (h + 1) * partialProd v h)) :=
    one_lt_pow_of_pos_two hb (Nat.mul_pos (Nat.succ_pos w) hP_pos)
  rw [Iic_pred_eq_Iio_of_one_lt_two hM₀_gt1] at hΛ_init hA_init
  rw [Iic_pred_eq_Iio_of_one_lt_two hM₁_gt1]
  exact claim_two_core hRep hb hw hu hv hΛ_init hA_init hpow_A hpow_Λ

/-! ### 5. Compiling source discrepancy counterexample -/

/-- Counterexample for the interval endpoint in Claim 2 (`main.tex`, lines 411 and 414): for any
base `2 ≤ b`, stage `h : ℕ`, step `2 ≤ w`, and sequences `u, v : ℕ → ℕ` with `1 ≤ v r` for
`r < h`, the digit set `digitSetFin b u (Function.update v h w) (h + 1)` contains
`b ^ (partialProd u (h + 1) * partialProd v h)`, which strictly exceeds
`b ^ (partialProd u (h + 1) * partialProd v h) - 1`. Hence no set `A : Set ℕ` can satisfy the
printed hypothesis `A ∩ Set.Iic (b ^ (partialProd u (h + 1) * partialProd v h) - 1) =
digitSetFin b u (Function.update v h w) (h + 1)`. -/
theorem errata_claim_two_counterexample {b h w : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hw : 2 ≤ w) (hv : ∀ r < h, 1 ≤ v r) (A : Set ℕ) :
    A ∩ Set.Iic (b ^ (partialProd u (h + 1) * partialProd v h) - 1) ≠
      digitSetFin b u (Function.update v h w) (h + 1) := by
  intro heq
  set t := partialProd u (h + 1) * partialProd v h
  have ht_mem : t ∈ exponentTFin u (Function.update v h w) (h + 1) := by
    refine mem_exponentTFin_iff.mpr ⟨Fin.snoc (fun _ : Fin h ↦ 0) 1, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simp only [Fin.snoc_last, Fin.val_last, Function.update_self]
        omega
      · intro r'
        simp only [Fin.snoc_castSucc, Fin.val_castSucc,
          Function.update_of_ne (Nat.ne_of_lt r'.isLt)]
        exact hv r' r'.isLt
    · rw [Fin.sum_univ_castSucc]
      simp [t, partialProd_update_self]
  have hpow_mem : b ^ t ∈ digitSetFin b u (Function.update v h w) (h + 1) :=
    pow_mem_digitSums hb ht_mem
  rw [← heq] at hpow_mem
  have hpow_le : b ^ t ≤ b ^ t - 1 := hpow_mem.2
  have hpow_pos : 1 ≤ b ^ t := Nat.one_le_pow t b (by omega)
  omega

end Papers.arxiv_2303_09878

end
