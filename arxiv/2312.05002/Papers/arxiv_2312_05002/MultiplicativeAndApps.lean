module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rounak Biswas, Falguni Roy, "Additive and
   multiplicative properties of Drazin inverse under new weakly commutativity condition",
   arXiv:2312.05002, https://arxiv.org/abs/2312.05002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05002.OperatorSplitting
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Tactic.FinCases

/-!
# Multiplicative Drazin Properties and Applications under Weak Commutativity

This module formalizes the remaining multiplicative results of Section 3 (`\label{product}`,
Example 3.4, and Corollary 3.6) and all applications in Section 4 of
Biswas and Roy (2023), working in arbitrary unital rings whenever the proof is purely algebraic
and instantiating concrete matrix and $\ell^2(\mathbb{C})$ operator witnesses.

Note that the spectral idempotent commutation theorems of Section 3 (`\label{idemp}` and
`\label{block_coro}`) are formalized in `OperatorSplitting`, and the commuting-operator
specialization (Remark 3.5) is covered in `PaperLib.RingTheory.GeneralizedInverse.Drazin`
(`IsDrazinInvertible.mul_of_commute` and `IsDrazinInvertible.drazinInverse_mul_of_commute`).

## Main declarations

* Multiplicative Drazin theorems (`isDrazinInvertible_mul_of_isWeaklyCommutativePair`,
  `drazinInverse_mul_of_isWeaklyCommutativePair`,
  `isDrazinInvertible_mul_of_proj_isRightWeaklyCommutative`,
  `drazinInverse_mul_of_proj_isRightWeaklyCommutative`).
* Concrete $3 \times 3$ multiplicative witness (`example34A`, `example34B`, `example34OpA`,
  `example34OpB`, `example34_isWeaklyCommutativePair`, `example34_properties`,
  `example34Op_properties`).
* Applications (`isDrazinInvertible_add_iff_of_eq_mul_of_isUnit`,
  `isDrazinInvertible_add_of_sq_eq_one`, `drazinInverse_add_of_sq_eq_one`,
  `isDrazinInvertible_add_of_leftWeakly_of_isUnit`,
  `isDrazinInvertible_sq_mul_and_mul_left_of_commute`).
* Infinite-dimensional $\ell^2(\mathbb{C})$ involutive operator pair (`block3CLM`,
  `example43MatT`, `example43MatS`, `example43MatD`, `example43T`, `example43S`,
  `example43T_sq`, `example43S_sq`, `example43_involution_rel`, `example43_mul_ne`,
  `example43_isDrazinInvertible_one_add_mul`, `example43_drazinIndex_one_add_mul`,
  `example43_isDrazinInvertible_add`, `example43_drazinInverse_add`).

## Source correspondence

* `FIL-template.tex`:
  - Section 3 (`\label{product}`, Example 3.4, Corollary 3.6):
    `isDrazinInvertible_mul_of_isWeaklyCommutativePair`,
    `drazinInverse_mul_of_isWeaklyCommutativePair`, `example34A`, `example34B`,
    `example34_properties`, `example34OpA`, `example34OpB`, `example34Op_properties`,
    `isDrazinInvertible_mul_of_proj_isRightWeaklyCommutative`,
    `drazinInverse_mul_of_proj_isRightWeaklyCommutative`.
  - Section 4 (Lemma 4.1, Example 4.3, Theorem 4.4, Proposition 4.5):
    `isDrazinInvertible_add_iff_of_eq_mul_of_isUnit`, `isDrazinInvertible_add_of_sq_eq_one`,
    `drazinInverse_add_of_sq_eq_one`, `block3CLM`, `example43T`, `example43S`,
    `example43_isDrazinInvertible_add`, `example43_drazinInverse_add`,
    `isDrazinInvertible_add_of_leftWeakly_of_isUnit`,
    `isDrazinInvertible_sq_mul_and_mul_left_of_commute`.

## Formalization Notes

None for the results formalized in this file.
-/

@[expose] public section

namespace Papers.arxiv_2312_05002

/-! ### 1. Multiplicative Drazin Theorems and $3 \times 3$ Witness -/

section MultiplicativeTheorems

variable {R : Type*} [Ring R]

private lemma isNilpotent_mul_comm {a b : R} (hab : IsNilpotent (a * b)) :
    IsNilpotent (b * a) := by
  have hpow : ∀ k : ℕ, (b * a) ^ (k + 1) = b * (a * b) ^ k * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (b * a) ^ (k + 2) = (b * a) ^ (k + 1) * (b * a) := pow_succ _ _
        _ = (b * (a * b) ^ k * a) * (b * a) := by rw [ih]
        _ = b * ((a * b) ^ k * (a * b)) * a := by simp only [mul_assoc]
        _ = b * (a * b) ^ (k + 1) * a := by rw [← pow_succ]
  rcases hab with ⟨k, hk⟩
  exact ⟨k + 1, by rw [hpow k, hk, mul_zero, zero_mul]⟩

private lemma mul_one_sub_mul_eq_sub_sq_mul (a x : R) : a * (1 - a * x) = a - a ^ 2 * x := by
  rw [mul_sub, mul_one, sq, mul_assoc]

private lemma isDrazinInvertible_mul_with_formula {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    IsDrazinInvertible (a * b) ∧ drazinInverse (a * b) = drazinInverse b * drazinInverse a := by
  rcases isWeaklyCommutativePair_iff.mp hwc with ⟨hc₁, hc₂⟩
  rcases isLeftWeaklyCommutative_iff.mp hc₁ with ⟨c₁, h₁₁, h₁₂⟩
  rcases isRightWeaklyCommutative_iff.mp hc₂ with ⟨c₂, h₂₂, h₂₁⟩
  set da := drazinInverse a
  set db := drazinInverse b
  have hda := ha.isDrazinInverseOf_drazinInverse
  have hdb := hb.isDrazinInverseOf_drazinInverse
  obtain ⟨hpa_b, hpa_c₁⟩ := commute_mul_drazinInverse_of_eq_mul_of_mul_eq ha h₁₁ h₁₂
  obtain ⟨hqb_a, hqb_c₂⟩ := commute_mul_drazinInverse_of_eq_mul_of_mul_eq hb h₂₁ h₂₂
  have hda_c : a * da = da * a := hda.commute.eq
  have hda_s : da * a * da = da := hda.mul_self
  have hdb_c : b * db = db * b := hdb.commute.eq
  have hdb_s : db * b * db = db := hdb.mul_self
  have hpa_db : Commute (a * da) db :=
    (hb.commute_drazinInverse_of_commute hpa_b.symm).symm
  have hab_x : (a * b) * (db * da) = (b * db) * (a * da) := by
    calc (a * b) * (db * da) = (a * (b * db)) * da := by simp only [mul_assoc]
      _ = (b * db * a) * da := by rw [← hqb_a.eq]
      _ = (b * db) * (a * da) := by rw [mul_assoc]
  have hx_ab : (db * da) * (a * b) = (a * da) * (b * db) := by
    calc (db * da) * (a * b) = db * (da * a) * b := by simp only [mul_assoc]
      _ = (db * (a * da)) * b := by rw [← hda_c]
      _ = ((a * da) * db) * b := by rw [← hpa_db.eq]
      _ = (a * da) * (db * b) := by rw [mul_assoc]
      _ = (a * da) * (b * db) := by rw [← hdb_c]
  have hcomm : Commute (a * b) (db * da) :=
    hab_x.trans ((hpa_b.mul_right hpa_db).symm.eq.trans hx_ab.symm)
  have hmul : (db * da) * (a * b) * (db * da) = db * da := by
    calc (db * da) * (a * b) * (db * da) = (a * da) * ((b * db) * db) * da := by
          rw [hx_ab]; simp only [mul_assoc]
      _ = (a * da) * db * da := by rw [hdb_c, hdb_s]
      _ = db * da := by rw [hpa_db.eq, mul_assoc, hda_c, hda_s]
  set p := 1 - a * da
  set q := 1 - b * db
  have hid_a : IsIdempotentElem (a * da) := isIdempotentElem_mul_of_mul_self hda_s
  have hid_b : IsIdempotentElem (b * db) := isIdempotentElem_mul_of_mul_self hdb_s
  have hid_p : IsIdempotentElem p := hid_a.one_sub
  have hid_q : IsIdempotentElem q := hid_b.one_sub
  have hpa_a : Commute (a * da) a := ((Commute.refl a).mul_right hda.commute).symm
  have hqb_b : Commute (b * db) b := ((Commute.refl b).mul_right hdb.commute).symm
  have hp_a : Commute p a := (Commute.one_left a).sub_left hpa_a
  have hq_b : Commute q b := (Commute.one_left b).sub_left hqb_b
  have hp_b : Commute p b := (Commute.one_left b).sub_left hpa_b
  have hp_c₁ : Commute p c₁ := (Commute.one_left c₁).sub_left hpa_c₁
  have hq_a : Commute q a := (Commute.one_left a).sub_left hqb_a
  have hq_c₂ : Commute q c₂ := (Commute.one_left c₂).sub_left hqb_c₂
  have hpa_bq : Commute (a * da) (b * q) :=
    hpa_b.mul_right ((Commute.one_right _).sub_right (hpa_b.mul_right hpa_db))
  have hsq : (a * b) ^ 2 * (db * da) = (a ^ 2 * da) * (b ^ 2 * db) := calc
    (a * b) ^ 2 * (db * da) = a * (b * b * db) * (a * da) := by
      rw [sq, mul_assoc, hab_x]; simp only [mul_assoc]
    _ = (a * (a * da)) * (b ^ 2 * db) := by
      rw [← sq b, mul_assoc a (b ^ 2 * db),
        ((hpa_b.pow_right 2).mul_right hpa_db).symm.eq, ← mul_assoc]
    _ = (a ^ 2 * da) * (b ^ 2 * db) := by rw [← mul_assoc a a da, ← sq]
  have hsplit : a * b - (a * b) ^ 2 * (db * da) = (a * p) * b + (a * da) * (a * (b * q)) := by
    rw [hsq]
    calc a * b - (a ^ 2 * da) * (b ^ 2 * db)
        = (a - a ^ 2 * da) * b + (a ^ 2 * da) * (b - b ^ 2 * db) := by noncomm_ring
      _ = (a * p) * b + (a * da) * (a * (b * q)) := by
          rw [← mul_one_sub_mul_eq_sub_sq_mul, ← mul_one_sub_mul_eq_sub_sq_mul]
          congr 1
          calc a ^ 2 * da * (b * q)
              = (a * (a * da)) * (b * q) := by rw [sq]; simp only [mul_assoc]
            _ = (a * da) * (a * (b * q)) := by rw [← hpa_a.eq, mul_assoc]
  have hnil1 : IsNilpotent ((a * p) * b) := by
    refine IsLeftWeaklyCommutative.isNilpotent_mul_of_left
      (isLeftWeaklyCommutative_iff.mpr ⟨c₁ * p, ?_, ?_⟩)
      (by rw [mul_one_sub_mul_eq_sub_sq_mul]; exact hda.isNilpotent_sub_sq_mul)
    · calc (a * p) * b = c₁ * (a * p) := by rw [mul_assoc, hp_b.eq, ← mul_assoc, h₁₁, mul_assoc]
        _ = c₁ * (p * a * p) := by rw [hp_a.eq, mul_assoc a p, hid_p.eq]
        _ = (c₁ * p) * (a * p) := by simp only [mul_assoc]
    · calc b * (a * p) = a * (c₁ * p) := by rw [← mul_assoc, h₁₂, mul_assoc]
        _ = a * (p * (p * c₁)) := by rw [← hp_c₁.eq, ← mul_assoc p p c₁, hid_p.eq]
        _ = (a * p) * (c₁ * p) := by rw [hp_c₁.eq]; simp only [mul_assoc]
  have hnil2 : IsNilpotent ((a * da) * (a * (b * q))) := by
    have hbq_a : IsNilpotent ((b * q) * a) := by
      refine IsLeftWeaklyCommutative.isNilpotent_mul_of_left
        (isLeftWeaklyCommutative_iff.mpr ⟨c₂ * q, ?_, ?_⟩)
        (by rw [mul_one_sub_mul_eq_sub_sq_mul]; exact hdb.isNilpotent_sub_sq_mul)
      · calc (b * q) * a = c₂ * (b * q) := by rw [mul_assoc, hq_a.eq, ← mul_assoc, h₂₁, mul_assoc]
          _ = c₂ * (q * b * q) := by rw [hq_b.eq, mul_assoc b q, hid_q.eq]
          _ = (c₂ * q) * (b * q) := by simp only [mul_assoc]
      · calc a * (b * q) = b * (c₂ * q) := by rw [← mul_assoc, h₂₂, mul_assoc]
          _ = b * (q * (q * c₂)) := by rw [← hq_c₂.eq, ← mul_assoc q q c₂, hid_q.eq]
          _ = (b * q) * (c₂ * q) := by rw [hq_c₂.eq]; simp only [mul_assoc]
    rcases isNilpotent_mul_comm hbq_a with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [(hpa_a.mul_right hpa_bq).mul_pow, hk, mul_zero]
  have hmul0 : ((a * p) * b) * ((a * da) * (a * (b * q))) = 0 := by
    calc ((a * p) * b) * ((a * da) * (a * (b * q)))
        = a * b * (p * (a * da)) * (a * (b * q)) := by
          simp only [mul_assoc]; rw [← mul_assoc p b, hp_b.eq, mul_assoc]
      _ = 0 := by dsimp [p]; rw [hid_a.one_sub_mul_self]; simp
  obtain ⟨k, hk⟩ := isNilpotent_add_of_mul_eq_zero hnil1 hnil2 hmul0
  have hdx : IsDrazinInverseOf (a * b) (db * da) (k + 1) :=
    (isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero (Nat.succ_pos k)).mpr
      ⟨hcomm, hmul, by rw [hsplit, pow_succ, hk, zero_mul]⟩
  exact ⟨⟨db * da, k + 1, hdx⟩, hdx.eq_drazinInverse.symm⟩

/-- If $a, b$ are Drazin invertible in a ring $R$ and $\{a, b\}$-weakly commutative, then
$a b$ is Drazin invertible. -/
theorem isDrazinInvertible_mul_of_isWeaklyCommutativePair {a b : R}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    IsDrazinInvertible (a * b) :=
  (isDrazinInvertible_mul_with_formula ha hb hwc).1

/-- If $a, b$ are Drazin invertible in a ring $R$ and $\{a, b\}$-weakly commutative, then
$(a b)^D = b^D a^D$. -/
theorem drazinInverse_mul_of_isWeaklyCommutativePair {a b : R}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    drazinInverse (a * b) = drazinInverse b * drazinInverse a :=
  (isDrazinInvertible_mul_with_formula ha hb hwc).2

private lemma isDrazinInvertible_mul_proj_aux {a b : R} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hL : IsLeftWeaklyCommutative a b)
    (hR : IsRightWeaklyCommutative (a * drazinInverse a * a) (a * drazinInverse a * b)) :
    IsDrazinInvertible (a * b) ∧ drazinInverse (a * b) = drazinInverse b * drazinInverse a := by
  set p := a * drazinInverse a
  have hp : IsIdempotentElem p := isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self a)
  have hpa : Commute p a := ((Commute.refl a).mul_right (commute_drazinInverse a)).symm
  obtain ⟨c₁, h₁₁, h₁₂⟩ := hL
  obtain ⟨hpb, hpc₁⟩ := commute_mul_drazinInverse_of_eq_mul_of_mul_eq ha h₁₁ h₁₂
  change Commute p b at hpb
  change Commute p c₁ at hpc₁
  have hpab : Commute p (a * b) := hpa.mul_right hpb
  have hpa_dr : IsDrazinInvertible (p * a) :=
    ((isDrazinInvertible_iff_mul_idempotent hp hpa).mp ha).1
  have hpb_dr : IsDrazinInvertible (p * b) :=
    ((isDrazinInvertible_iff_mul_idempotent hp hpb).mp hb).1
  have hpL : IsLeftWeaklyCommutative (p * a) (p * b) := by
    refine ⟨p * c₁, ?_, ?_⟩
    · calc (p * a) * (p * b) = p * (a * p) * b := by simp only [mul_assoc]
        _ = p * (p * a) * b := by rw [← hpa.eq]
        _ = (p * p) * (a * b) := by simp only [mul_assoc]
        _ = (p * p) * (c₁ * a) := by rw [h₁₁]
        _ = p * (p * c₁) * a := by simp only [mul_assoc]
        _ = p * (c₁ * p) * a := by rw [hpc₁.eq]
        _ = (p * c₁) * (p * a) := by simp only [mul_assoc]
    · calc (p * b) * (p * a) = p * (b * p) * a := by simp only [mul_assoc]
        _ = p * (p * b) * a := by rw [← hpb.eq]
        _ = (p * p) * (b * a) := by simp only [mul_assoc]
        _ = (p * p) * (a * c₁) := by rw [h₁₂]
        _ = p * (p * a) * c₁ := by simp only [mul_assoc]
        _ = p * (a * p) * c₁ := by rw [hpa.eq]
        _ = (p * a) * (p * c₁) := by simp only [mul_assoc]
  have hp_mul_eq : p * (a * b) = (p * a) * (p * b) := by
    calc p * (a * b) = (p * p) * (a * b) := by rw [hp.eq]
      _ = p * (p * a) * b := by simp only [mul_assoc]
      _ = p * (a * p) * b := by rw [hpa.eq]
      _ = (p * a) * (p * b) := by simp only [mul_assoc]
  have hp_dr : IsDrazinInvertible (p * (a * b)) := by
    rw [hp_mul_eq]
    exact isDrazinInvertible_mul_of_isWeaklyCommutativePair hpa_dr hpb_dr ⟨hpL, hR⟩
  have h1p := hp.one_sub
  have h1pa : Commute (1 - p) a := (Commute.one_left a).sub_left hpa
  have h1pb : Commute (1 - p) b := (Commute.one_left b).sub_left hpb
  have h1pc₁ : Commute (1 - p) c₁ := (Commute.one_left c₁).sub_left hpc₁
  have h1pa_nil : IsNilpotent ((1 - p) * a) := by
    rw [h1pa.eq, mul_one_sub_mul_eq_sub_sq_mul]
    exact ha.isDrazinInverseOf_drazinInverse.isNilpotent_sub_sq_mul
  have h1pL : IsLeftWeaklyCommutative ((1 - p) * a) b := by
    refine ⟨(1 - p) * c₁, ?_, ?_⟩
    · calc ((1 - p) * a) * b = (1 - p) * (c₁ * a) := by rw [mul_assoc, h₁₁]
        _ = ((1 - p) * (1 - p)) * (c₁ * a) := by rw [h1p.eq]
        _ = (1 - p) * ((1 - p) * c₁) * a := by simp only [mul_assoc]
        _ = (1 - p) * (c₁ * (1 - p)) * a := by rw [h1pc₁.eq]
        _ = ((1 - p) * c₁) * ((1 - p) * a) := by simp only [mul_assoc]
    · calc b * ((1 - p) * a) = (b * (1 - p)) * a := by rw [mul_assoc]
        _ = ((1 - p) * b) * a := by rw [← h1pb.eq]
        _ = (1 - p) * (a * c₁) := by rw [mul_assoc, h₁₂]
        _ = ((1 - p) * (1 - p)) * (a * c₁) := by rw [h1p.eq]
        _ = (1 - p) * ((1 - p) * a) * c₁ := by simp only [mul_assoc]
        _ = (1 - p) * (a * (1 - p)) * c₁ := by rw [h1pa.eq]
        _ = ((1 - p) * a) * ((1 - p) * c₁) := by simp only [mul_assoc]
  have h1p_nil : IsNilpotent ((1 - p) * (a * b)) := by
    rw [← mul_assoc]
    exact h1pL.isNilpotent_mul_of_left h1pa_nil
  have h1p_dr : IsDrazinInvertible ((1 - p) * (a * b)) := h1p_nil.isDrazinInvertible
  have hp_db : Commute p (drazinInverse b) :=
    (hb.commute_drazinInverse_of_commute hpb.symm).symm
  have hp_da : p * drazinInverse a = drazinInverse a := by
    dsimp only [p]; rw [(commute_drazinInverse a).eq, drazinInverse_mul_self]
  refine ⟨(isDrazinInvertible_iff_mul_idempotent hp hpab).mpr ⟨hp_dr, h1p_dr⟩, ?_⟩
  rw [drazinInverse_eq_add_of_mul_idempotent hp hpab hp_dr h1p_dr,
    drazinInverse_of_isNilpotent h1p_nil, add_zero, hp_mul_eq,
    drazinInverse_mul_of_isWeaklyCommutativePair hpa_dr hpb_dr ⟨hpL, hR⟩,
    drazinInverse_mul_idempotent hp hpb hb, drazinInverse_mul_idempotent hp hpa ha,
    hp_da, hp_db.eq, mul_assoc, hp_da]

/-- If $a, b$ are Drazin invertible in a ring $R$, $a, b$ are $a$-weakly commutative, and
$a a^D a, a a^D b$ are $a a^D b$-weakly commutative, then $a b$ is Drazin invertible. -/
theorem isDrazinInvertible_mul_of_proj_isRightWeaklyCommutative {a b : R}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) (hL : IsLeftWeaklyCommutative a b)
    (hR : IsRightWeaklyCommutative (a * drazinInverse a * a) (a * drazinInverse a * b)) :
    IsDrazinInvertible (a * b) :=
  (isDrazinInvertible_mul_proj_aux ha hb hL hR).1

/-- If $a, b$ are Drazin invertible in a ring $R$, $a, b$ are $a$-weakly commutative, and
$a a^D a, a a^D b$ are $a a^D b$-weakly commutative, then $(a b)^D = b^D a^D$. -/
theorem drazinInverse_mul_of_proj_isRightWeaklyCommutative {a b : R}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b) (hL : IsLeftWeaklyCommutative a b)
    (hR : IsRightWeaklyCommutative (a * drazinInverse a * a) (a * drazinInverse a * b)) :
    drazinInverse (a * b) = drazinInverse b * drazinInverse a :=
  (isDrazinInvertible_mul_proj_aux ha hb hL hR).2

end MultiplicativeTheorems

section Example34

/-- First $3 \times 3$ matrix of the non-commuting multiplicative witness:
$A(x) = \begin{bmatrix} 0 & x & 0 \\ x & 0 & x \\ 0 & x & 0 \end{bmatrix}$. -/
def example34A (x : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, x, 0], ![x, 0, x], ![0, x, 0]]

/-- Second $3 \times 3$ matrix of the non-commuting multiplicative witness:
$B(y) = \begin{bmatrix} y & 0 & 0 \\ 0 & -y & 0 \\ 0 & 0 & y \end{bmatrix}$. -/
def example34B (y : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![y, 0, 0], ![0, -y, 0], ![0, 0, y]]

/-- Definitional unfolding of `example34A`. -/
theorem example34A_def (x : ℂ) :
    example34A x = Matrix.of ![![0, x, 0], ![x, 0, x], ![0, x, 0]] := rfl

/-- Definitional unfolding of `example34B`. -/
theorem example34B_def (y : ℂ) :
    example34B y = Matrix.of ![![y, 0, 0], ![0, -y, 0], ![0, 0, y]] := rfl

private lemma example34A_mul_B (x y : ℂ) :
    example34A x * example34B y = -(example34B y * example34A x) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example34A, example34B, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `example34A x` and `example34B y` are $\{A, B\}$-weakly commutative for all
$x, y \in \mathbb{C}$. -/
theorem example34_isWeaklyCommutativePair (x y : ℂ) :
    IsWeaklyCommutativePair (example34A x) (example34B y) := by
  have h := example34A_mul_B x y
  exact isWeaklyCommutativePair_iff.mpr
    ⟨⟨-example34B y, by rw [neg_mul, h], by rw [mul_neg, h, neg_neg]⟩,
      ⟨-example34A x, by rw [mul_neg, ← h], by rw [neg_mul, h, neg_neg]⟩⟩

private lemma isDrazinInverseOf_example34A {x : ℂ} (hx : x ≠ 0) :
    IsDrazinInverseOf (example34A x) (example34A (1 / (2 * x))) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34A, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34A, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hx] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34A, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hx] <;> ring

private lemma isDrazinInverseOf_example34B {y : ℂ} (hy : y ≠ 0) :
    IsDrazinInverseOf (example34B y) (example34B (1 / y)) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34B, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34B, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hy]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34B, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hy]

/-- Non-degeneracy, weak commutativity, explicit Drazin inverses, and $(A B)^D = B^D A^D$ on the
$3 \times 3$ matrices `example34A x` and `example34B y` for $x, y \ne 0$. -/
theorem example34_properties {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ IsUnit (example34A x) ∧
      example34A x * example34B y ≠ example34B y * example34A x ∧
      IsDrazinInvertible (example34A x) ∧
      IsDrazinInvertible (example34B y) ∧
      IsDrazinInvertible (example34A x * example34B y) ∧
      drazinInverse (example34A x) = example34A (1 / (2 * x)) ∧
      drazinInverse (example34B y) = example34B (1 / y) ∧
      drazinInverse (example34A x * example34B y) =
        drazinInverse (example34B y) * drazinInverse (example34A x) ∧
      drazinInverse (example34A x * example34B y) =
        Matrix.of ![![0, 1 / (2 * x * y), 0],
          ![-(1 / (2 * x * y)), 0, -(1 / (2 * x * y))],
          ![0, 1 / (2 * x * y), 0]] := by
  have hAdr := isDrazinInverseOf_example34A hx
  have hBdr := isDrazinInverseOf_example34B hy
  have hA : IsDrazinInvertible (example34A x) := ⟨_, 1, hAdr⟩
  have hB : IsDrazinInvertible (example34B y) := ⟨_, 0, hBdr⟩
  have hwc := example34_isWeaklyCommutativePair x y
  have hAB : IsDrazinInvertible (example34A x * example34B y) :=
    isDrazinInvertible_mul_of_isWeaklyCommutativePair hA hB hwc
  have hDAB : drazinInverse (example34A x * example34B y) =
      drazinInverse (example34B y) * drazinInverse (example34A x) :=
    drazinInverse_mul_of_isWeaklyCommutativePair hA hB hwc
  refine ⟨?_, ?_, hA, hB, hAB, hAdr.eq_drazinInverse.symm, hBdr.eq_drazinInverse.symm,
    hDAB, ?_⟩
  · rintro ⟨u, hu⟩
    let v : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![1], ![0], ![-1]]
    have hv0 : example34A x * v = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [example34A, v, Matrix.mul_apply, Fin.sum_univ_three]
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 1) ℂ ↦ M 0 0)
      (congrArg (fun M : Matrix (Fin 3) (Fin 1) ℂ ↦ (↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) * M) hv0)
    rw [← Matrix.mul_assoc, ← hu, u.inv_mul, Matrix.one_mul, Matrix.mul_zero] at h0
    simp [v] at h0
  · intro h
    have h01 : x * (-y) = y * x := by
      simpa [example34A, example34B, Matrix.mul_apply, Fin.sum_univ_three] using
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) h
    exact mul_ne_zero hx hy (by linear_combination -h01 / 2)
  · rw [hDAB, ← hAdr.eq_drazinInverse, ← hBdr.eq_drazinInverse]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example34A, example34B, Matrix.mul_apply, Fin.sum_univ_three]

/-- Bounded operator on `EuclideanSpace ℂ (Fin 3)` corresponding to `example34A x`. -/
noncomputable def example34OpA (x : ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (example34A x)

/-- Bounded operator on `EuclideanSpace ℂ (Fin 3)` corresponding to `example34B y`. -/
noncomputable def example34OpB (y : ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (example34B y)

/-- Definitional unfolding of `example34OpA`. -/
theorem example34OpA_def (x : ℂ) :
    example34OpA x = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (example34A x) := rfl

/-- Definitional unfolding of `example34OpB`. -/
theorem example34OpB_def (y : ℂ) :
    example34OpB y = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (example34B y) := rfl

/-- Bounded-operator form in $\mathcal{B}(\mathbb{C}^3)$ of the multiplicative witness for
$x, y \ne 0$. -/
theorem example34Op_properties {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ IsUnit (example34OpA x) ∧
      example34OpA x * example34OpB y ≠ example34OpB y * example34OpA x ∧
      IsWeaklyCommutativePair (example34OpA x) (example34OpB y) ∧
      IsDrazinInvertible (example34OpA x) ∧
      IsDrazinInvertible (example34OpB y) ∧
      IsDrazinInvertible (example34OpA x * example34OpB y) ∧
      drazinInverse (example34OpA x * example34OpB y) =
        drazinInverse (example34OpB y) * drazinInverse (example34OpA x) := by
  let e := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
  rcases example34_properties hx hy with ⟨hnu, hne, hA, hB, _, _, _, _, _⟩
  have hwc : IsWeaklyCommutativePair (example34OpA x) (example34OpB y) := by
    have hmul : example34OpA x * example34OpB y = -(example34OpB y * example34OpA x) := by
      rw [example34OpA, example34OpB, ← map_mul, ← map_mul, ← map_neg, example34A_mul_B]
    exact isWeaklyCommutativePair_iff.mpr
      ⟨⟨-example34OpB y, by rw [neg_mul, hmul], by rw [mul_neg, hmul, neg_neg]⟩,
        ⟨-example34OpA x, by rw [mul_neg, ← hmul], by rw [neg_mul, hmul, neg_neg]⟩⟩
  have hAop : IsDrazinInvertible (example34OpA x) := hA.map e
  have hBop : IsDrazinInvertible (example34OpB y) := hB.map e
  refine ⟨fun hu ↦ hnu (by simpa [example34OpA] using hu.map e.symm), fun h ↦ hne ?_,
    hwc, hAop, hBop,
    isDrazinInvertible_mul_of_isWeaklyCommutativePair hAop hBop hwc,
    drazinInverse_mul_of_isWeaklyCommutativePair hAop hBop hwc⟩
  apply e.injective
  simpa [example34OpA, example34OpB, ← map_mul] using h

end Example34

/-! ### 2. Applications and Infinite-Dimensional Involutive Operators -/

section Applications

variable {R : Type*} [Ring R]

/-- If $a \in R^\times$ and $a b = c a$, then $a + b$ is Drazin invertible if and only if
$a + c$ is Drazin invertible (omitting the redundant $b a = a c$ hypothesis). -/
theorem isDrazinInvertible_add_iff_of_eq_mul_of_isUnit {a b c : R} (ha : IsUnit a)
    (hab : a * b = c * a) :
    IsDrazinInvertible (a + b) ↔ IsDrazinInvertible (a + c) := by
  obtain ⟨u, rfl⟩ := ha
  let uinv : R := ↑u⁻¹
  have hua_l : uinv * (u : R) = 1 := Units.inv_mul u
  have hua_r : (u : R) * uinv = 1 := Units.mul_inv u
  have hleft : (u : R) + b = (1 + uinv * c) * u := by
    rw [add_mul, one_mul, mul_assoc, ← hab, ← mul_assoc, hua_l, one_mul]
  have hright : (u : R) * (1 + uinv * c) = u + c := by
    rw [mul_add, mul_one, ← mul_assoc, hua_r, one_mul]
  rw [hleft, isDrazinInvertible_mul_comm_iff, hright]

private lemma weakPair_of_sq_eq_one {a b : R} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hdiff : a - b = b * a * b - a * b * a) :
    IsWeaklyCommutativePair a (1 + a * b) := by
  have ha2 : a * a = 1 := by rwa [← sq]
  have hb2 : b * b = 1 := by rwa [← sq]
  refine isWeaklyCommutativePair_iff.mpr ⟨⟨1 + b * a, ?_, ?_⟩, ⟨b, ?_, ?_⟩⟩
  · calc a * (1 + a * b) = a + (a * a) * b := by rw [mul_add, mul_one, mul_assoc]
      _ = a + b := by rw [ha2, one_mul]
      _ = a + b * (a * a) := by rw [ha2, mul_one]
      _ = (1 + b * a) * a := by rw [add_mul, one_mul, mul_assoc]
  · calc (1 + a * b) * a = a + a * (b * a) := by rw [add_mul, one_mul, mul_assoc]
      _ = a * (1 + b * a) := by rw [mul_add, mul_one]
  · calc a * (1 + a * b) = a + (a * a) * b := by rw [mul_add, mul_one, mul_assoc]
      _ = a + b := by rw [ha2, one_mul]
      _ = b + a * (b * b) := by rw [hb2, mul_one, add_comm]
      _ = (1 + a * b) * b := by rw [add_mul, one_mul, mul_assoc]
  · have hsum : a + a * b * a = b + b * a * b := by
      have h1 := congrArg (fun t : R ↦ t + b + a * b * a) hdiff
      abel_nf at h1 ⊢
      exact h1
    calc (1 + a * b) * a = a + a * b * a := by rw [add_mul, one_mul]
      _ = b + b * a * b := hsum
      _ = b * (1 + a * b) := by rw [mul_add, mul_one, mul_assoc]

/-- For involutions $a^2 = b^2 = 1$ in a ring $R$ satisfying $a - b = b a b - a b a$, if
$1 + a b$ is Drazin invertible, then $a + b$ is Drazin invertible. -/
theorem isDrazinInvertible_add_of_sq_eq_one {a b : R} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hdiff : a - b = b * a * b - a * b * a) (h1ab : IsDrazinInvertible (1 + a * b)) :
    IsDrazinInvertible (a + b) := by
  have ha2 : a * a = 1 := by rwa [← sq]
  have hau : IsUnit a := ⟨⟨a, a, ha2, ha2⟩, rfl⟩
  have hfac : a + b = a * (1 + a * b) := by
    rw [mul_add, mul_one, ← mul_assoc, ha2, one_mul]
  rw [hfac]
  exact isDrazinInvertible_mul_of_isWeaklyCommutativePair hau.isDrazinInvertible h1ab
    (weakPair_of_sq_eq_one ha hb hdiff)

/-- For involutions $a^2 = b^2 = 1$ in a ring $R$ satisfying $a - b = b a b - a b a$, if
$1 + a b$ is Drazin invertible, then $(a + b)^D = (1 + a b)^D a$. -/
theorem drazinInverse_add_of_sq_eq_one {a b : R} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hdiff : a - b = b * a * b - a * b * a) (h1ab : IsDrazinInvertible (1 + a * b)) :
    drazinInverse (a + b) = drazinInverse (1 + a * b) * a := by
  have ha2 : a * a = 1 := by rwa [← sq]
  have hau : IsUnit a := ⟨⟨a, a, ha2, ha2⟩, rfl⟩
  have hda : drazinInverse a = a :=
    (⟨a, a, ha2, ha2⟩ : Rˣ).isDrazinInverseOf_inv.eq_drazinInverse.symm
  have hfac : a + b = a * (1 + a * b) := by
    rw [mul_add, mul_one, ← mul_assoc, ha2, one_mul]
  rw [hfac, drazinInverse_mul_of_isWeaklyCommutativePair hau.isDrazinInvertible h1ab
    (weakPair_of_sq_eq_one ha hb hdiff), hda]

/-- If $a$ is Drazin invertible in a ring $R$, $b, c \in R^\times$, $a b = c a$, $b a = a c$,
and $a a^D (a + b)$ is Drazin invertible, then $a + b$ is Drazin invertible. -/
theorem isDrazinInvertible_add_of_leftWeakly_of_isUnit {a b c : R}
    (ha : IsDrazinInvertible a) (hb : IsUnit b) (hc : IsUnit c)
    (hab : a * b = c * a) (hba : b * a = a * c)
    (hcore : IsDrazinInvertible (a * drazinInverse a * (a + b))) :
    IsDrazinInvertible (a + b) := by
  obtain ⟨ub, rfl⟩ := hb
  obtain ⟨uc, rfl⟩ := hc
  set p := a * drazinInverse a
  set q := 1 - p
  have hp : IsIdempotentElem p := isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self a)
  have hq : IsIdempotentElem q := hp.one_sub
  have hpa : Commute p a := ((Commute.refl a).mul_right (commute_drazinInverse a)).symm
  obtain ⟨hpb, hpc⟩ := commute_mul_drazinInverse_of_eq_mul_of_mul_eq ha hab hba
  change Commute p (ub : R) at hpb
  change Commute p (uc : R) at hpc
  have hpab : Commute p (a + ub) := hpa.add_right hpb
  have hqa : Commute q a := (Commute.one_left a).sub_left hpa
  have hqb : Commute q (ub : R) := (Commute.one_left _).sub_left hpb
  have hqc : Commute q (uc : R) := (Commute.one_left _).sub_left hpc
  let binv : R := ↑ub⁻¹
  let cinv : R := ↑uc⁻¹
  have hb_l : binv * (ub : R) = 1 := Units.inv_mul ub
  have hb_r : (ub : R) * binv = 1 := Units.mul_inv ub
  have hc_l : cinv * (uc : R) = 1 := Units.inv_mul uc
  have hc_r : (uc : R) * cinv = 1 := Units.mul_inv uc
  have hqb_inv : Commute q binv := hqb.units_inv_right
  have hqc_inv : Commute q cinv := hqc.units_inv_right
  have hbinv_ab : a * binv = cinv * a := by
    calc a * binv = (cinv * uc) * (a * binv) := by rw [hc_l, one_mul]
      _ = cinv * ((uc * a) * binv) := by simp only [mul_assoc]
      _ = cinv * (a * (ub * binv)) := by rw [← hab, mul_assoc]
      _ = cinv * a := by rw [hb_r, mul_one]
  have hbinv_ba : binv * a = a * cinv := by
    calc binv * a = (binv * a) * (uc * cinv) := by rw [hc_r, mul_one]
      _ = binv * ((a * uc) * cinv) := by simp only [mul_assoc]
      _ = (binv * ub) * (a * cinv) := by rw [← hba]; simp only [mul_assoc]
      _ = a * cinv := by rw [hb_l, one_mul]
  have hqL : IsLeftWeaklyCommutative (q * a) binv := by
    refine ⟨q * cinv, ?_, ?_⟩
    · calc (q * a) * binv = (q * q) * (a * binv) := by rw [hq.eq, mul_assoc]
        _ = (q * q) * (cinv * a) := by rw [hbinv_ab]
        _ = q * (q * cinv) * a := by simp only [mul_assoc]
        _ = q * (cinv * q) * a := by rw [hqc_inv.eq]
        _ = (q * cinv) * (q * a) := by simp only [mul_assoc]
    · calc binv * (q * a) = (binv * q) * a := by rw [mul_assoc]
        _ = (q * binv) * a := by rw [hqb_inv.symm.eq]
        _ = (q * q) * (binv * a) := by rw [hq.eq, mul_assoc]
        _ = (q * q) * (a * cinv) := by rw [hbinv_ba]
        _ = q * (q * a) * cinv := by simp only [mul_assoc]
        _ = q * (a * q) * cinv := by rw [hqa.eq]
        _ = (q * a) * (q * cinv) := by simp only [mul_assoc]
  have hqa_nil : IsNilpotent (q * a) := by
    rw [hqa.eq, mul_one_sub_mul_eq_sub_sq_mul]
    exact ha.isDrazinInverseOf_drazinInverse.isNilpotent_sub_sq_mul
  have hunit_fac : IsUnit (1 + (q * a) * binv) :=
    (hqL.isNilpotent_mul_of_left hqa_nil).isUnit_one_add
  have hw_eq : (1 + (q * a) * binv) * ub = ub + q * a := by
    rw [add_mul, one_mul, mul_assoc, hb_l, mul_one, add_comm]
  have hw_unit : IsUnit (ub + q * a) := hw_eq ▸ hunit_fac.mul ub.isUnit
  have hqw_comm : Commute q (ub + q * a) := hqb.add_right ((Commute.refl q).mul_right hqa)
  have hqw_eq : q * (ub + q * a) = q * (a + ub) := by
    rw [mul_add, ← mul_assoc, hq.eq, mul_add, add_comm (q * ub)]
  have hqab_dr : IsDrazinInvertible (q * (a + ub)) := by
    rw [← hqw_eq]
    exact ((isDrazinInvertible_iff_mul_idempotent hq hqw_comm).mp
      hw_unit.isDrazinInvertible).1
  exact (isDrazinInvertible_iff_mul_idempotent hp hpab).mpr ⟨hcore, hqab_dr⟩

/-- If $a$ is Drazin invertible in a ring $R$, $b, c \in R^\times$ commute, $a b = c a$, and
$b a = a c$, then $a^2 b = a c a$ and $a b a = a^2 c$ are Drazin invertible. -/
theorem isDrazinInvertible_sq_mul_and_mul_left_of_commute {a b c : R}
    (ha : IsDrazinInvertible a) (hb : IsUnit b) (hc : IsUnit c) (hbc : Commute b c)
    (hab : a * b = c * a) (hba : b * a = a * c) :
    a ^ 2 * b = a * c * a ∧ a * b * a = a ^ 2 * c ∧
      IsDrazinInvertible (a ^ 2 * b) ∧ IsDrazinInvertible (a * b * a) := by
  obtain ⟨ub, rfl⟩ := hb
  obtain ⟨uc, rfl⟩ := hc
  let m : R := a * ub
  have hm_ca : m = uc * a := hab
  have hm_dr : IsDrazinInvertible m :=
    isDrazinInvertible_mul_of_eq_mul_of_isUnit ha ub.isUnit uc.isUnit hab hba
  let binv : R := ↑ub⁻¹
  let cinv : R := ↑uc⁻¹
  have hb_l : binv * (ub : R) = 1 := Units.inv_mul ub
  have hb_r : (ub : R) * binv = 1 := Units.mul_inv ub
  have hc_l : cinv * (uc : R) = 1 := Units.inv_mul uc
  have hc_r : (uc : R) * cinv = 1 := Units.mul_inv uc
  have hbinv_c : Commute binv (uc : R) := by
    rw [Commute, SemiconjBy]
    calc binv * uc = binv * (uc * (ub * binv)) := by rw [hb_r, mul_one]
      _ = binv * ((uc * ub) * binv) := by simp only [mul_assoc]
      _ = binv * ((ub * uc) * binv) := by rw [← hbc.eq]
      _ = (binv * ub) * (uc * binv) := by simp only [mul_assoc]
      _ = uc * binv := by rw [hb_l, one_mul]
  have hbinv_a : binv * a = a * cinv := by
    calc binv * a = (binv * a) * (uc * cinv) := by rw [hc_r, mul_one]
      _ = binv * ((a * uc) * cinv) := by simp only [mul_assoc]
      _ = (binv * ub) * (a * cinv) := by rw [← hba]; simp only [mul_assoc]
      _ = a * cinv := by rw [hb_l, one_mul]
  have hw_eq : binv * m = m * cinv := by
    calc binv * m = binv * (uc * a) := by rw [hm_ca]
      _ = uc * (binv * a) := by rw [← mul_assoc, hbinv_c.eq, mul_assoc]
      _ = uc * (a * cinv) := by rw [hbinv_a]
      _ = m * cinv := by rw [← mul_assoc, ← hm_ca]
  have hwc_am : IsWeaklyCommutativePair a m := by
    refine isWeaklyCommutativePair_iff.mpr ⟨⟨a * uc, ?_, ?_⟩, ⟨binv * m, ?_, ?_⟩⟩
    · calc a * m = a * (uc * a) := by rw [hm_ca]
        _ = (a * uc) * a := (mul_assoc _ _ _).symm
    · calc m * a = a * (ub * a) := by dsimp [m]; rw [mul_assoc]
        _ = a * (a * uc) := by rw [hba]
    · calc a * m = a * (ub * binv) * m := by rw [hb_r, mul_one]
        _ = m * (binv * m) := by dsimp [m]; simp only [mul_assoc]
    · calc m * a = m * (cinv * (uc * a)) := by rw [← mul_assoc cinv (uc : R) a, hc_l, one_mul]
        _ = (binv * m) * m := by rw [← mul_assoc, hw_eq, hm_ca]
  have ham_dr : IsDrazinInvertible (a * m) :=
    isDrazinInvertible_mul_of_isWeaklyCommutativePair ha hm_dr hwc_am
  have hma_dr : IsDrazinInvertible (m * a) := (isDrazinInvertible_mul_comm_iff a m).mp ham_dr
  have heq1 : a ^ 2 * ub = a * uc * a := by
    rw [sq, mul_assoc, hab, mul_assoc]
  have heq2 : a * ub * a = a ^ 2 * uc := by
    rw [mul_assoc, hba, ← mul_assoc, ← sq]
  refine ⟨heq1, heq2, ?_, hma_dr⟩
  simpa [m, sq, mul_assoc] using ham_dr

end Applications

section Example43

private def block3Apply (M : Matrix (Fin 3) (Fin 3) ℂ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j : Fin 3, M ⟨n % 3, Nat.mod_lt n (by decide)⟩ j * x (3 * (n / 3) + j.val)

private lemma block3Apply_block (M : Matrix (Fin 3) (Fin 3) ℂ) (x : ℕ → ℂ) (k : ℕ)
    (i : Fin 3) :
    block3Apply M x (3 * k + i.val) = ∑ j : Fin 3, M i j * x (3 * k + j.val) := by
  have hi : i.val < 3 := i.isLt
  have hdiv : (3 * k + i.val) / 3 = k := by omega
  have hmod : (3 * k + i.val) % 3 = i.val := by omega
  simp only [block3Apply, hdiv, hmod, Fin.eta]

private lemma block3_pair_inj :
    Function.Injective (fun p : ℕ × Fin 3 ↦ 3 * p.1 + p.2.val) := by
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
  dsimp only at h
  have hi₁ : i₁.val < 3 := i₁.isLt
  have hi₂ : i₂.val < 3 := i₂.isLt
  ext
  · change k₁ = k₂; omega
  · change i₁.val = i₂.val; omega

private lemma block3_sum_sq_le (M : Matrix (Fin 3) (Fin 3) ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2)
    (s : Finset ℕ) :
    ∑ n ∈ s, ‖block3Apply M x n‖ ^ (2 : ENNReal).toReal ≤
      (∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  set C2 : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2
  set K : Finset ℕ := s.image (fun n ↦ n / 3)
  let ι : ℕ × Fin 3 → ℕ := fun p ↦ 3 * p.1 + p.2.val
  let T : Finset (ℕ × Fin 3) := K ×ˢ Finset.univ
  have hsub : s ⊆ T.image ι := by
    intro n hn
    refine Finset.mem_image.mpr ⟨(n / 3, ⟨n % 3, Nat.mod_lt n (by decide)⟩),
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hn, Finset.mem_univ _⟩, ?_⟩
    dsimp [ι]; omega
  have hblock : ∀ k : ℕ, ∑ i : Fin 3, ‖block3Apply M x (3 * k + i.val)‖ ^ 2 ≤
      C2 * ∑ j : Fin 3, ‖x (3 * k + j.val)‖ ^ 2 := by
    intro k
    have hrow : ∀ i : Fin 3, ‖block3Apply M x (3 * k + i.val)‖ ^ 2 ≤
        (∑ j : Fin 3, ‖M i j‖ ^ 2) * ∑ j : Fin 3, ‖x (3 * k + j.val)‖ ^ 2 := by
      intro i
      rw [block3Apply_block]
      have h1 : ‖∑ j : Fin 3, M i j * x (3 * k + j.val)‖ ≤
          ∑ j : Fin 3, ‖M i j‖ * ‖x (3 * k + j.val)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ ‖M i j‖) (fun j ↦ ‖x (3 * k + j.val)‖))
    calc ∑ i : Fin 3, ‖block3Apply M x (3 * k + i.val)‖ ^ 2
        ≤ ∑ i : Fin 3, (∑ j : Fin 3, ‖M i j‖ ^ 2) * ∑ j : Fin 3, ‖x (3 * k + j.val)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = C2 * ∑ j : Fin 3, ‖x (3 * k + j.val)‖ ^ 2 := by rw [← Finset.sum_mul]
  calc ∑ n ∈ s, ‖block3Apply M x n‖ ^ 2
      ≤ ∑ n ∈ T.image ι, ‖block3Apply M x n‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ = ∑ k ∈ K, ∑ i : Fin 3, ‖block3Apply M x (3 * k + i.val)‖ ^ 2 := by
        rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ block3_pair_inj h), Finset.sum_product]
    _ ≤ ∑ k ∈ K, C2 * ∑ j : Fin 3, ‖x (3 * k + j.val)‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hblock k
    _ = C2 * ∑ n ∈ T.image ι, ‖x n‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_image (fun p₁ _ p₂ _ h ↦ block3_pair_inj h),
          Finset.sum_product]
    _ ≤ C2 * ‖x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _)
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x (T.image ι)

private lemma block3Apply_memℓp (M : Matrix (Fin 3) (Fin 3) ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (block3Apply M x) 2 :=
  memℓp_gen' (block3_sum_sq_le M x)

private noncomputable def block3Op (M : Matrix (Fin 3) (Fin 3) ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨block3Apply M x, block3Apply_memℓp M x⟩
      map_add' := fun x y ↦ by
        apply lp.ext; funext n
        change block3Apply M (x + y) n = (block3Apply M x + block3Apply M y) n
        simp only [block3Apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        apply lp.ext; funext n
        change block3Apply M (c • x) n = (c • block3Apply M x) n
        simp only [block3Apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
    (Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2))
    (fun x ↦ by
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) fun s ↦ ?_
      have hsq : (Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2) * ‖x‖) ^
          (2 : ENNReal).toReal =
          (∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
        have hnonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [Real.sq_sqrt hnonneg]
      rw [hsq]
      exact block3_sum_sq_le M x s)

end Example43

end Papers.arxiv_2312_05002

end

namespace Papers.arxiv_2312_05002

section Example43Public

/-- Block-diagonal embedding of $M_3(\mathbb{C})$ into $\mathcal{B}(\ell^2(\mathbb{C}))$ acting
on triples of coordinates $(x_{3k}, x_{3k+1}, x_{3k+2})$. -/
public noncomputable def block3CLM :
    Matrix (Fin 3) (Fin 3) ℂ →ₐ[ℂ] (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun := block3Op
  map_one' := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
    change block3Apply (1 : Matrix (Fin 3) (Fin 3) ℂ) x n = x n
    simp only [block3Apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ⟨n % 3, Nat.mod_lt n (by decide)⟩]
    · simp only [↓reduceIte, one_mul]
      rw [Nat.div_add_mod]
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_mul' M N := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
    change block3Apply (M * N) x n = block3Apply M (block3Apply N x) n
    simp only [block3Apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hl : l.val < 3 := l.isLt
    have hdiv : (3 * (n / 3) + l.val) / 3 = n / 3 := by omega
    have hmod : (3 * (n / 3) + l.val) % 3 = l.val := by omega
    simp only [hdiv, hmod, Fin.eta, mul_assoc]
  map_zero' := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
    change block3Apply 0 x n = 0
    simp [block3Apply]
  map_add' M N := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
    change block3Apply (M + N) x n = block3Apply M x n + block3Apply N x n
    simp [block3Apply, add_mul, Finset.sum_add_distrib]
  commutes' c := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
    change block3Apply (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) c) x n = c * x n
    simp only [block3Apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single ⟨n % 3, Nat.mod_lt n (by decide)⟩]
    · simp only [↓reduceIte, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Nat.div_add_mod]
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

end Example43Public

end Papers.arxiv_2312_05002

@[expose] public section

namespace Papers.arxiv_2312_05002

section Example43

/-- Coordinatewise action of `block3CLM M` on $x \in \ell^2(\mathbb{C})$. -/
@[simp] theorem block3CLM_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2)
    (n : ℕ) :
    block3CLM M x n =
      ∑ j : Fin 3, M ⟨n % 3, Nat.mod_lt n (by decide)⟩ j * x (3 * (n / 3) + j.val) := by
  change block3Op M x n = _
  simp only [block3Op, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- The block-diagonal embedding `block3CLM` is injective. -/
theorem block3CLM_injective : Function.Injective block3CLM := by
  intro M N h
  ext i j
  have h1 := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
    T (lp.single 2 j.val (1 : ℂ)) i.val) h
  have hi : i.val < 3 := i.isLt
  have hj : j.val < 3 := j.isLt
  have hdivi : i.val / 3 = 0 := Nat.div_eq_of_lt hi
  have hmodi : i.val % 3 = i.val := Nat.mod_eq_of_lt hi
  have hsum : (∑ x : Fin 3, if x.val = j.val then M i x else 0) =
      ∑ x : Fin 3, if x.val = j.val then N i x else 0 := by
    simpa [block3CLM_apply, hdivi, hmodi, Fin.eta, lp.single_apply, Pi.single_apply] using h1
  fin_cases j <;> simpa [Fin.sum_univ_three] using hsum

/-- $3 \times 3$ block matrix for the involutive operator $T$ on $\ell^2(\mathbb{C})$. -/
def example43MatT : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![-1, 0, 0], ![0, 1, -10], ![0, 0, -1]]

/-- $3 \times 3$ block matrix for the involutive operator $S$ on $\ell^2(\mathbb{C})$. -/
def example43MatS : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![-1, 0, 2], ![0, -1, -10], ![0, 0, 1]]

/-- $3 \times 3$ block matrix for the Drazin inverse $(I + T S)^D$ on $\ell^2(\mathbb{C})$. -/
noncomputable def example43MatD : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(2 : ℂ)⁻¹, 0, -((2 : ℂ)⁻¹)], ![0, 0, 0], ![0, 0, 0]]

/-- Definitional unfolding of `example43MatT`. -/
theorem example43MatT_def :
    example43MatT = Matrix.of ![![-1, 0, 0], ![0, 1, -10], ![0, 0, -1]] := rfl

/-- Definitional unfolding of `example43MatS`. -/
theorem example43MatS_def :
    example43MatS = Matrix.of ![![-1, 0, 2], ![0, -1, -10], ![0, 0, 1]] := rfl

/-- Definitional unfolding of `example43MatD`. -/
theorem example43MatD_def :
    example43MatD = Matrix.of ![![(2 : ℂ)⁻¹, 0, -((2 : ℂ)⁻¹)], ![0, 0, 0], ![0, 0, 0]] := rfl

/-- Bounded operator $T \in \mathcal{B}(\ell^2(\mathbb{C}))$ defined by
$T(x_1, x_2, x_3, \dots) = (-x_1, x_2 - 10 x_3, -x_3, \dots)$. -/
noncomputable def example43T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  block3CLM example43MatT

/-- Bounded operator $S \in \mathcal{B}(\ell^2(\mathbb{C}))$ defined by
$S(x_1, x_2, x_3, \dots) = (-x_1 + 2 x_3, -x_2 - 10 x_3, x_3, \dots)$. -/
noncomputable def example43S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  block3CLM example43MatS

/-- Definitional unfolding of `example43T`. -/
theorem example43T_def : example43T = block3CLM example43MatT := rfl

/-- Definitional unfolding of `example43S`. -/
theorem example43S_def : example43S = block3CLM example43MatS := rfl

/-- Action of `example43T` on index $3 k$: $(T x)_{3k} = - x_{3k}$. -/
@[simp] theorem example43T_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    example43T x (3 * k) = -x (3 * k) := by
  have hdiv : (3 * k) / 3 = k := by omega
  have hmod : (3 * k) % 3 = 0 := by omega
  simp [example43T, block3CLM_apply, hdiv, hmod, Fin.sum_univ_three, example43MatT]

/-- Action of `example43T` on index $3 k + 1$: $(T x)_{3k+1} = x_{3k+1} - 10 x_{3k+2}$. -/
@[simp] theorem example43T_apply_one (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    example43T x (3 * k + 1) = x (3 * k + 1) - 10 * x (3 * k + 2) := by
  have hdiv : (3 * k + 1) / 3 = k := by omega
  have hmod : (3 * k + 1) % 3 = 1 := by omega
  simp [example43T, block3CLM_apply, hdiv, hmod, Fin.sum_univ_three, example43MatT]
  ring

/-- Action of `example43T` on index $3 k + 2$: $(T x)_{3k+2} = - x_{3k+2}$. -/
@[simp] theorem example43T_apply_two (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    example43T x (3 * k + 2) = -x (3 * k + 2) := by
  have hdiv : (3 * k + 2) / 3 = k := by omega
  have hmod : (3 * k + 2) % 3 = 2 := by omega
  simp [example43T, block3CLM_apply, hdiv, hmod, Fin.sum_univ_three, example43MatT]

/-- Action of `example43S` on index $3 k$: $(S x)_{3k} = - x_{3k} + 2 x_{3k+2}$. -/
@[simp] theorem example43S_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    example43S x (3 * k) = -x (3 * k) + 2 * x (3 * k + 2) := by
  have hdiv : (3 * k) / 3 = k := by omega
  have hmod : (3 * k) % 3 = 0 := by omega
  simp [example43S, block3CLM_apply, hdiv, hmod, Fin.sum_univ_three, example43MatS]

/-- Action of `example43S` on index $3 k + 1$: $(S x)_{3k+1} = - x_{3k+1} - 10 x_{3k+2}$. -/
@[simp] theorem example43S_apply_one (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    example43S x (3 * k + 1) = -x (3 * k + 1) - 10 * x (3 * k + 2) := by
  have hdiv : (3 * k + 1) / 3 = k := by omega
  have hmod : (3 * k + 1) % 3 = 1 := by omega
  simp [example43S, block3CLM_apply, hdiv, hmod, Fin.sum_univ_three, example43MatS]
  ring

/-- Action of `example43S` on index $3 k + 2$: $(S x)_{3k+2} = x_{3k+2}$. -/
@[simp] theorem example43S_apply_two (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    example43S x (3 * k + 2) = x (3 * k + 2) := by
  have hdiv : (3 * k + 2) / 3 = k := by omega
  have hmod : (3 * k + 2) % 3 = 2 := by omega
  simp [example43S, block3CLM_apply, hdiv, hmod, Fin.sum_univ_three, example43MatS]

private lemma example43MatT_sq : example43MatT ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example43MatT, sq, Matrix.mul_apply, Fin.sum_univ_three]

private lemma example43MatS_sq : example43MatS ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example43MatS, sq, Matrix.mul_apply, Fin.sum_univ_three]

private lemma example43Mat_rel :
    example43MatT - example43MatS =
      example43MatS * example43MatT * example43MatS -
        example43MatT * example43MatS * example43MatT := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example43MatT, example43MatS]

private lemma example43Mat_drazin :
    IsDrazinInverseOf (1 + example43MatT * example43MatS) example43MatD 2 := by
  have hM : 1 + example43MatT * example43MatS =
      Matrix.of ![![2, 0, -2], ![0, 0, -20], ![0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example43MatT, example43MatS] <;> norm_num
  have hDM : example43MatD * (1 + example43MatT * example43MatS) =
      Matrix.of ![![1, 0, -1], ![0, 0, 0], ![0, 0, 0]] := by
    rw [hM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example43MatD, Matrix.mul_apply, Fin.sum_univ_three]
  have hMD : (1 + example43MatT * example43MatS) * example43MatD =
      Matrix.of ![![1, 0, -1], ![0, 0, 0], ![0, 0, 0]] := by
    rw [hM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example43MatD, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hMD.trans hDM.symm, ?_, ?_⟩
  · rw [hDM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example43MatD, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [sq, mul_assoc, mul_assoc, hDM, hM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- `example43T` is an involution on $\ell^2(\mathbb{C})$. -/
theorem example43T_sq : example43T ^ 2 = 1 := by
  rw [example43T, ← map_pow, example43MatT_sq, map_one]

/-- `example43S` is an involution on $\ell^2(\mathbb{C})$. -/
theorem example43S_sq : example43S ^ 2 = 1 := by
  rw [example43S, ← map_pow, example43MatS_sq, map_one]

/-- The involutive operators `example43T` and `example43S` satisfy $T - S = S T S - T S T$. -/
theorem example43_involution_rel :
    example43T - example43S =
      example43S * example43T * example43S - example43T * example43S * example43T := by
  simp only [example43T, example43S, ← map_mul, ← map_sub]
  exact congrArg block3CLM example43Mat_rel

/-- `example43T` and `example43S` do not commute. -/
theorem example43_mul_ne : example43T * example43S ≠ example43S * example43T := by
  intro h
  have hmat : example43MatT * example43MatS = example43MatS * example43MatT :=
    block3CLM_injective (by simpa [example43T, example43S, ← map_mul] using h)
  have h12 : (-10 : ℂ) + -10 = 10 + 10 := by
    simpa [example43MatT, example43MatS, Matrix.mul_apply, Fin.sum_univ_three] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) hmat
  norm_num at h12

/-- $I + T S$ is Drazin invertible on $\ell^2(\mathbb{C})$ with explicit Drazin inverse
`block3CLM example43MatD`. -/
theorem example43_isDrazinInvertible_one_add_mul :
    IsDrazinInvertible (1 + example43T * example43S) ∧
      drazinInverse (1 + example43T * example43S) = block3CLM example43MatD := by
  have hdr : IsDrazinInverseOf (1 + example43T * example43S) (block3CLM example43MatD) 2 := by
    have h := example43Mat_drazin.map block3CLM
    rw [map_add, map_one, map_mul] at h
    exact h
  exact ⟨⟨_, 2, hdr⟩, hdr.eq_drazinInverse.symm⟩

/-- $I + T S$ has exact Drazin index $2$ on $\ell^2(\mathbb{C})$. -/
theorem example43_drazinIndex_one_add_mul :
    drazinIndex (1 + example43T * example43S) = 2 := by
  have hdr : IsDrazinInverseOf (1 + example43T * example43S) (block3CLM example43MatD) 2 := by
    have h := example43Mat_drazin.map block3CLM
    rw [map_add, map_one, map_mul] at h
    exact h
  have hle : drazinIndex (1 + example43T * example43S) ≤ 2 := hdr.drazinIndex_le
  have hne0 : drazinIndex (1 + example43T * example43S) ≠ 0 := by
    intro h0
    have hD0 := example43_isDrazinInvertible_one_add_mul.1.isDrazinInverseOf_drazinInverse
    have hD0_eq := hD0.2.2
    rw [h0, example43_isDrazinInvertible_one_add_mul.2, pow_zero, one_mul] at hD0_eq
    have hmat : example43MatD * (1 + example43MatT * example43MatS) = 1 := by
      apply block3CLM_injective
      rw [map_mul, map_add, map_one, map_mul]
      exact hD0_eq
    have h11 : (0 : ℂ) = 1 := by
      simpa [example43MatD, example43MatT, example43MatS, Matrix.mul_apply, Fin.sum_univ_three]
        using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) hmat
    norm_num at h11
  have hne1 : drazinIndex (1 + example43T * example43S) ≠ 1 := by
    intro h1
    have hD1 := example43_isDrazinInvertible_one_add_mul.1.isDrazinInverseOf_drazinInverse
    have hD1_eq := hD1.2.2
    rw [h1, example43_isDrazinInvertible_one_add_mul.2, pow_one] at hD1_eq
    have hmat : (1 + example43MatT * example43MatS) * example43MatD *
        (1 + example43MatT * example43MatS) = 1 + example43MatT * example43MatS := by
      apply block3CLM_injective
      rw [map_mul, map_mul, map_add, map_one, map_mul]
      exact hD1_eq
    have h12 : (0 : ℂ) = -10 + -10 := by
      simpa [example43MatD, example43MatT, example43MatS, Matrix.mul_apply, Fin.sum_univ_three]
        using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) hmat
    norm_num at h12
  omega

/-- $T + S$ is unconditionally Drazin invertible on $\ell^2(\mathbb{C})$. -/
theorem example43_isDrazinInvertible_add :
    IsDrazinInvertible (example43T + example43S) :=
  isDrazinInvertible_add_of_sq_eq_one example43T_sq example43S_sq example43_involution_rel
    example43_isDrazinInvertible_one_add_mul.1

/-- Explicit Drazin inverse $(T + S)^D = (I + T S)^D T = \mathrm{block3CLM}(D_0 M_T)$ on
$\ell^2(\mathbb{C})$. -/
theorem example43_drazinInverse_add :
    drazinInverse (example43T + example43S) =
      drazinInverse (1 + example43T * example43S) * example43T :=
  drazinInverse_add_of_sq_eq_one example43T_sq example43S_sq example43_involution_rel
    example43_isDrazinInvertible_one_add_mul.1

end Example43

end Papers.arxiv_2312_05002
