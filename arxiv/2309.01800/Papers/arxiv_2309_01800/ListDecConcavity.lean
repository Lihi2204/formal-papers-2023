module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.ListDecProps
public import Papers.arxiv_2309_01800.ListDecSchur

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Concavity of `f(P_{q,p}, U_L)` and Code-Level Expectation Bound

Completes Section 3.2 (`list-dec-function-props.tex`) of `arXiv:2309.01800v1` (building on
`ListDecSchur.lean` for `bernstein_symm_convexOn`, `isSchurConvexOn_sum_plur`, and
`fLD_le_fLD_Pqp`):

1. `fLD_Pqp_concaveOn`, `fLD_Pqp_antitoneOn`, `fLD_Pqp_lt_pStarLD`: concavity and antitonicity
   on `[1 / q, 1]` and strict drop below `pStarLD q L`.
2. `expect_avgRad_le_fLD_Pqp`: repaired `\label{thm:concave}` bounding expected `avgRad` on codes
   with `radCodeH C ≤ p ≤ 1 - 1 / q` by `fLD (Pqp q (1 - p)) (uniformDist L)`.

## Formalization Notes

- `\label{thm:concave}` (`list-dec-function-props.tex`) writes `f(P_{q,p}, U_L)` under
  `radCodeH C ≤ p`; as used in `list-dec-end.tex`, `radCodeH C ≤ p` yields coordinate concentration
  at least `1 - p`, giving `fLD (Pqp q (1 - p)) (uniformDist L)` when `p ≤ 1 - 1 / q`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_01800

private lemma card_fin_filter_lt (q m : ℕ) (hm : m ≤ q) :
    (Finset.univ.filter fun i : Fin q ↦ i.1 < m).card = m := by
  have h : (Finset.univ.filter fun i : Fin q ↦ i.1 < m).card = (Finset.range m).card :=
    Finset.card_bij (fun i _ ↦ i.1)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦
        ⟨⟨j, (Finset.mem_range.mp hj).trans_le hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
  rwa [Finset.card_range] at h

/-! ### 1. Concavity and Monotonicity of `p ↦ f(P_{q,p}, U_L)` -/

section ConcavityAndMonotonicityOfPqp

private noncomputable def pDerivCoeff (q : ℕ) (a : Fin q) : ℝ :=
  if a.1 + 1 = q then 1 else -((q : ℝ) - 1)⁻¹

private lemma sum_pDerivCoeff {q : ℕ} (hq : 2 ≤ q) : ∑ a : Fin q, pDerivCoeff q a = 0 := by
  let qLast : Fin q := ⟨q - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ (pDerivCoeff q) (Finset.mem_univ qLast)]
  have hlast : pDerivCoeff q qLast = 1 := by
    simp [pDerivCoeff, qLast, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hrest : ∑ a ∈ Finset.univ.erase qLast, pDerivCoeff q a = -1 := by
    have hc : ∑ a ∈ Finset.univ.erase qLast, pDerivCoeff q a =
        ∑ _a ∈ Finset.univ.erase qLast, -((q : ℝ) - 1)⁻¹ :=
      Finset.sum_congr rfl fun a ha ↦ by
        have hif : ¬ (a.1 + 1 = q) := fun h ↦
          (Finset.mem_erase.mp ha).1 (Fin.ext (by dsimp [qLast]; omega))
        simp [pDerivCoeff, hif]
    have hq1 : (q : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
    rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ qLast), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    field_simp [hq1]
  rw [hlast, hrest]; ring

private lemma hasDerivAt_Pqp (q : ℕ) (a : Fin q) (p : ℝ) :
    HasDerivAt (fun t ↦ Pqp q t a) (pDerivCoeff q a) p := by
  simp_rw [Pqp_apply, pDerivCoeff]
  split_ifs
  · exact hasDerivAt_id p
  · rw [show (fun t : ℝ ↦ (1 - t) / ((q : ℝ) - 1)) = fun t ↦ (1 - t) * ((q : ℝ) - 1)⁻¹ from
      funext fun t ↦ div_eq_mul_inv _ _]
    simpa [neg_one_mul] using ((hasDerivAt_id p).const_sub (1 : ℝ)).mul_const ((q : ℝ) - 1)⁻¹

private noncomputable def sumPlurPqp (q L : ℕ) (p : ℝ) : ℝ :=
  ∑ x : Fin L → Fin q, (∏ k : Fin L, Pqp q p (x k)) * (plur x : ℝ)

private noncomputable def sumPlurPqp1 (q L : ℕ) (p : ℝ) : ℝ :=
  ∑ x : Fin L → Fin q, (∑ i : Fin L,
    (∏ k ∈ Finset.univ.erase i, Pqp q p (x k)) * pDerivCoeff q (x i)) * (plur x : ℝ)

private noncomputable def sumPlurPqp2 (q L : ℕ) (p : ℝ) : ℝ :=
  ∑ x : Fin L → Fin q, (∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
    (∏ k ∈ (Finset.univ.erase i).erase j, Pqp q p (x k)) *
      pDerivCoeff q (x j) * pDerivCoeff q (x i)) * (plur x : ℝ)

private lemma hasDerivAt_sumPlurPqp (q L : ℕ) (p : ℝ) :
    HasDerivAt (sumPlurPqp q L) (sumPlurPqp1 q L p) p :=
  HasDerivAt.fun_sum fun x _ ↦
    (HasDerivAt.fun_finsetProd (fun i _ ↦ hasDerivAt_Pqp q (x i) p)).mul_const _

private lemma hasDerivAt_sumPlurPqp1 (q L : ℕ) (p : ℝ) :
    HasDerivAt (sumPlurPqp1 q L) (sumPlurPqp2 q L p) p := by
  refine HasDerivAt.fun_sum fun x _ ↦ (HasDerivAt.fun_sum fun i _ ↦ ?_).mul_const _
  simpa only [Finset.sum_mul, smul_eq_mul, mul_assoc] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ.erase i)
      (fun k _ ↦ hasDerivAt_Pqp q (x k) p)).mul_const (pDerivCoeff q (x i))

private lemma Pqp_inv_card {q : ℕ} (hq : 2 ≤ q) : Pqp q (1 / (q : ℝ)) = uniformDist q := by
  ext a; rw [Pqp_apply, uniformDist_apply]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  split_ifs <;> [exact one_div _; field_simp [hq0, hq1]]

private lemma sumPlurPqp1_inv_card {q L : ℕ} (hq : 2 ≤ q) :
    sumPlurPqp1 q L (1 / (q : ℝ)) = 0 := by
  have : NeZero q := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hunif : ∀ x : Fin L → Fin q, ∀ i : Fin L,
      ∏ k ∈ Finset.univ.erase i, Pqp q (1 / (q : ℝ)) (x k) = (q : ℝ)⁻¹ ^ (L - 1) := fun x i ↦ by
    rw [Finset.prod_congr rfl (fun k _ ↦ by rw [Pqp_inv_card hq, uniformDist_apply]),
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  have hshift : ∀ c : Fin q, sumPlurPqp1 q L (1 / (q : ℝ)) =
      ∑ x : Fin L → Fin q, (∑ i : Fin L,
        (q : ℝ)⁻¹ ^ (L - 1) * pDerivCoeff q (x i + c)) * (plur x : ℝ) := fun c ↦ by
    rw [sumPlurPqp1]
    refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ Equiv.addRight c) _ _ fun x ↦ ?_).symm
    change _ = (∑ i : Fin L, (∏ k ∈ Finset.univ.erase i,
      Pqp q (1 / (q : ℝ)) ((Equiv.addRight c ∘ x) k)) * pDerivCoeff q (x i + c)) *
      (plur (Equiv.addRight c ∘ x) : ℝ)
    rw [plur_comp_equiv]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hunif _ i]
  have hmul : (q : ℝ) * sumPlurPqp1 q L (1 / (q : ℝ)) = 0 :=
    calc (q : ℝ) * sumPlurPqp1 q L (1 / (q : ℝ))
        = ∑ c : Fin q, sumPlurPqp1 q L (1 / (q : ℝ)) := by simp
      _ = ∑ c : Fin q, ∑ x : Fin L → Fin q, (∑ i : Fin L,
            (q : ℝ)⁻¹ ^ (L - 1) * pDerivCoeff q (x i + c)) * (plur x : ℝ) :=
          Finset.sum_congr rfl fun c _ ↦ hshift c
      _ = ∑ x : Fin L → Fin q, (∑ i : Fin L, (q : ℝ)⁻¹ ^ (L - 1) *
            ∑ c : Fin q, pDerivCoeff q (x i + c)) * (plur x : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun x _ ↦ by
          have hz : ∀ i : Fin L, ∑ c : Fin q, pDerivCoeff q (x i + c) = 0 := fun i ↦
            (Fintype.sum_equiv (Equiv.addLeft (x i)) (fun c ↦ pDerivCoeff q (x i + c))
              (pDerivCoeff q) (fun _ ↦ rfl)).trans (sum_pDerivCoeff hq)
          simp [hz]
  exact (mul_eq_zero.mp hmul).resolve_left hq_pos.ne'

private noncomputable def extendPair {q L : ℕ} {i j : Fin L}
    (y : {k : Fin L // k ∈ (Finset.univ.erase i).erase j} → Fin q) (a b : Fin q) :
    Fin L → Fin q :=
  fun k ↦ if hk : k ∈ (Finset.univ.erase i).erase j then y ⟨k, hk⟩ else if k = i then a else b

private noncomputable def cntU {q : ℕ} {U : Type*} [Fintype U] (y : U → Fin q) (c : Fin q) : ℕ :=
  (Finset.univ.filter fun k : U ↦ y k = c).card

private noncomputable def maxCntU {q : ℕ} {U : Type*} [Fintype U] (y : U → Fin q) : ℕ :=
  Finset.univ.sup (cntU y)

private noncomputable def topSetU {q : ℕ} {U : Type*} [Fintype U] (y : U → Fin q) :
    Finset (Fin q) :=
  Finset.univ.filter fun c : Fin q ↦ cntU y c = maxCntU y

private noncomputable def nearTopSetU {q : ℕ} {U : Type*} [Fintype U] (y : U → Fin q) :
    Finset (Fin q) :=
  Finset.univ.filter fun c : Fin q ↦ cntU y c + 1 = maxCntU y

private noncomputable def sTermU {q L : ℕ} {U : Finset (Fin L)}
    (y : {k : Fin L // k ∈ U} → Fin q) : ℝ :=
  ∑ a ∈ topSetU y, pDerivCoeff q a ^ 2 - (∑ a ∈ topSetU y, pDerivCoeff q a) ^ 2

private noncomputable def tTermU {q L : ℕ} {U : Finset (Fin L)}
    (y : {k : Fin L // k ∈ U} → Fin q) : ℝ :=
  ∑ a ∈ nearTopSetU y, pDerivCoeff q a ^ 2

private lemma plur_extendPair {q L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (y : {k : Fin L // k ∈ (Finset.univ.erase i).erase j} → Fin q) (a b : Fin q) :
    (plur (extendPair y a b) : ℝ) = (maxCntU y : ℝ) +
      (if a ∈ topSetU y then 1 else 0) + (if b ∈ topSetU y then 1 else 0) +
      (if a = b ∧ a ∈ nearTopSetU y then 1 else 0) -
      (if a ≠ b ∧ a ∈ topSetU y ∧ b ∈ topSetU y then 1 else 0) := by
  have : Nonempty (Fin q) := ⟨a⟩
  let U := (Finset.univ.erase i).erase j
  have hcount : ∀ c : Fin q, (Finset.univ.filter fun k : Fin L ↦ extendPair y a b k = c).card =
      cntU y c + (if a = c then 1 else 0) + (if b = c then 1 else 0) := fun c ↦ by
    rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hU : ∑ k ∈ U, (if extendPair y a b k = c then 1 else 0) = cntU y c := by
      rw [cntU, Finset.card_filter, ← Finset.sum_coe_sort U]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [extendPair]
    have hxi : extendPair y a b i = a := by simp [extendPair]
    have hxj : extendPair y a b j = b := by simp [extendPair, hij.symm]
    change (if extendPair y a b i = c then 1 else 0) +
      ((if extendPair y a b j = c then 1 else 0) +
        ∑ k ∈ U, if extendPair y a b k = c then 1 else 0) = _
    rw [hxi, hxj, hU]; omega
  have hle_M : ∀ c, cntU y c ≤ maxCntU y := fun c ↦ Finset.le_sup (f := cntU y) (Finset.mem_univ c)
  have hplur_eq : ∀ n : ℕ,
      (∀ c, cntU y c + (if a = c then 1 else 0) + (if b = c then 1 else 0) ≤ n) →
      (∃ c, cntU y c + (if a = c then 1 else 0) + (if b = c then 1 else 0) = n) →
      plur (extendPair y a b) = n := fun n hle ⟨c₀, hc₀⟩ ↦ by
    rw [plur_def]
    refine le_antisymm (Finset.sup_le fun c _ ↦ by rw [hcount]; exact hle c) ?_
    rw [← hc₀, ← hcount c₀]
    exact Finset.le_sup
      (f := fun d ↦ (Finset.univ.filter fun k : Fin L ↦ extendPair y a b k = d).card)
      (Finset.mem_univ c₀)
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin q)).Nonempty) (cntU y)
  have hc₀' : cntU y c₀ = maxCntU y := by
    rw [maxCntU, ← Finset.sup'_eq_sup Finset.univ_nonempty, hc₀]
  have haS_iff : a ∈ topSetU y ↔ cntU y a = maxCntU y := by simp [topSetU]
  have hbS_iff : b ∈ topSetU y ↔ cntU y b = maxCntU y := by simp [topSetU]
  have haT_iff : a ∈ nearTopSetU y ↔ cntU y a + 1 = maxCntU y := by simp [nearTopSetU]
  by_cases hab : a = b
  · subst hab
    by_cases haS : a ∈ topSetU y
    · have haT : a ∉ nearTopSetU y := by rw [haT_iff, haS_iff.mp haS]; omega
      rw [hplur_eq (maxCntU y + 2) (fun c ↦ by have := hle_M c; split_ifs <;> omega)
        ⟨a, by simp [haS_iff.mp haS]⟩]
      simp [haS, haT]; ring
    · by_cases haT : a ∈ nearTopSetU y
      · rw [hplur_eq (maxCntU y + 1) (fun c ↦ by
            have := hle_M c; by_cases h : a = c
            · subst h; simp [haT_iff.mp haT]
            · simp [h]; omega) ⟨a, by simp [haT_iff.mp haT]⟩]
        simp [haS, haT]
      · have hc₀a : a ≠ c₀ := fun h ↦ haS (haS_iff.mpr (h ▸ hc₀'))
        rw [hplur_eq (maxCntU y) (fun c ↦ by
            have := hle_M c; have := haS_iff.not.mp haS; have := haT_iff.not.mp haT
            by_cases h : a = c
            · subst h; simp; omega
            · simp [h]; omega) ⟨c₀, by simp [hc₀a, hc₀']⟩]
        simp [haS, haT]
  · have hne1 : ∀ c, cntU y c + (if a = c then 1 else 0) + (if b = c then 1 else 0) ≤
        maxCntU y + 1 := fun c ↦ by
      have := hle_M c; by_cases hca : a = c <;> by_cases hcb : b = c
      · exact absurd (hca.trans hcb.symm) hab
      · simp [hca, hcb]; omega
      · simp [hca, hcb]; omega
      · simp [hca, hcb]; omega
    by_cases haS : a ∈ topSetU y
    · rw [hplur_eq (maxCntU y + 1) hne1 ⟨a, by simp [haS_iff.mp haS, Ne.symm hab]⟩]
      by_cases hbS : b ∈ topSetU y <;> simp [hab, haS, hbS]
    · by_cases hbS : b ∈ topSetU y
      · rw [hplur_eq (maxCntU y + 1) hne1 ⟨b, by simp [hbS_iff.mp hbS, hab]⟩]
        simp [hab, haS, hbS]
      · rw [hplur_eq (maxCntU y) (fun c ↦ by
            have := hle_M c; have := haS_iff.not.mp haS; have := hbS_iff.not.mp hbS
            by_cases hca : a = c <;> by_cases hcb : b = c
            · exact absurd (hca.trans hcb.symm) hab
            · subst hca; simp [hcb]; omega
            · subst hcb; simp [hca]; omega
            · simp [hca, hcb]; omega)
          ⟨c₀, by simp [show a ≠ c₀ from fun h ↦ haS (haS_iff.mpr (h ▸ hc₀')),
            show b ≠ c₀ from fun h ↦ hbS (hbS_iff.mpr (h ▸ hc₀')), hc₀']⟩]
        simp [hab, haS, hbS]

private lemma sum_extendPair_inner {q L : ℕ} (hq : 2 ≤ q) {i j : Fin L} (hij : i ≠ j)
    (y : {k : Fin L // k ∈ (Finset.univ.erase i).erase j} → Fin q) :
    (∑ a : Fin q, ∑ b : Fin q,
        pDerivCoeff q b * pDerivCoeff q a * (plur (extendPair y a b) : ℝ)) =
      sTermU y + tTermU y := by
  let S := topSetU y; let T := nearTopSetU y; let v := pDerivCoeff q
  have hv0 : ∑ a : Fin q, v a = 0 := sum_pDerivCoeff hq
  simp_rw [plur_extendPair hij y, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have sM : ∑ a : Fin q, ∑ b : Fin q, v b * v a * (maxCntU y : ℝ) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp_rw [mul_assoc, ← Finset.sum_mul, hv0, zero_mul]
  have sA : ∑ a : Fin q, ∑ b : Fin q, v b * v a * (if a ∈ S then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp_rw [mul_assoc, ← Finset.sum_mul, hv0, zero_mul]
  have sB : ∑ a : Fin q, ∑ b : Fin q, v b * v a * (if b ∈ S then 1 else 0) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp_rw [show ∀ a, v b * v a * (if b ∈ S then 1 else 0) =
      (v b * if b ∈ S then 1 else 0) * v a from fun _ ↦ by ring, ← Finset.mul_sum, hv0, mul_zero]
  have sT : ∑ a : Fin q, ∑ b : Fin q, v b * v a * (if a = b ∧ a ∈ T then 1 else 0) =
      ∑ a ∈ T, v a ^ 2 := by
    have hdiag : ∀ a : Fin q,
        ∑ b : Fin q, v b * v a * (if a = b ∧ a ∈ T then 1 else 0) =
          if a ∈ T then v a ^ 2 else 0 := fun a ↦ by by_cases ha : a ∈ T <;> simp [ha, sq]
    simp_rw [hdiag, ← Finset.sum_filter]; congr 1; ext a; simp
  have sS : ∑ a : Fin q, ∑ b : Fin q, v b * v a * (if a ≠ b ∧ a ∈ S ∧ b ∈ S then 1 else 0) =
      (∑ a ∈ S, v a) ^ 2 - ∑ a ∈ S, v a ^ 2 := by
    have h1 : ∀ a : Fin q,
        ∑ b : Fin q, v b * v a * (if a ≠ b ∧ a ∈ S ∧ b ∈ S then 1 else 0) =
          if a ∈ S then v a * (∑ b ∈ S, v b) - v a ^ 2 else 0 := fun a ↦ by
      by_cases ha : a ∈ S
      · simp only [ha, true_and, ↓reduceIte]
        have hflt : ∑ b : Fin q, v b * v a * (if a ≠ b ∧ b ∈ S then 1 else 0) =
            ∑ b ∈ S.erase a, v b * v a := by
          rw [show (∑ b : Fin q, v b * v a * (if a ≠ b ∧ b ∈ S then 1 else 0)) =
              ∑ b : Fin q, if a ≠ b ∧ b ∈ S then v b * v a else 0 from
            Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring, ← Finset.sum_filter]
          congr 1; ext b; simp [ne_comm]
        rw [hflt, ← Finset.sum_mul, ← Finset.add_sum_erase S v ha]; ring
      · simp [ha]
    simp_rw [h1, ← Finset.sum_filter]
    have hf : (Finset.univ.filter fun a : Fin q ↦ a ∈ S) = S := by ext a; simp
    rw [hf, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  rw [sM, sA, sB, sT, sS]; dsimp only [sTermU, tTermU, S, T]; ring

private lemma pairTerm_eq_S_add_T {q L : ℕ} (hq : 2 ≤ q) (p : ℝ) {i j : Fin L} (hij : i ≠ j) :
    let U := (Finset.univ.erase i).erase j
    (∑ x : Fin L → Fin q, (∏ k ∈ U, Pqp q p (x k)) *
        pDerivCoeff q (x j) * pDerivCoeff q (x i) * (plur x : ℝ)) =
      (∑ y : {k : Fin L // k ∈ U} → Fin q, (∏ k, Pqp q p (y k)) * sTermU y) +
      (∑ y : {k : Fin L // k ∈ U} → Fin q, (∏ k, Pqp q p (y k)) * tTermU y) := by
  intro U
  let e : (({k : Fin L // k ∈ U} → Fin q) × Fin q × Fin q) ≃ (Fin L → Fin q) :=
    { toFun := fun z ↦ extendPair z.1 z.2.1 z.2.2
      invFun := fun x ↦ (fun k ↦ x k.1, x i, x j)
      left_inv := fun ⟨y, a, b⟩ ↦ by
        ext k
        · simp [extendPair]
        · simp [extendPair]
        · simp [extendPair, hij.symm]
      right_inv := fun x ↦ funext fun k ↦ by
        by_cases hkU : k ∈ U
        · dsimp only [extendPair]; dsimp only [U] at hkU; split_ifs; rfl
        · by_cases hki : k = i
          · subst hki; simp [extendPair]
          · have hkj : k = j := by
              by_contra h
              exact hkU (Finset.mem_erase.mpr ⟨h, Finset.mem_erase.mpr ⟨hki, mem_univ k⟩⟩)
            subst hkj; simp [extendPair, hki] }
  have he : ∀ y a b, e (y, a, b) = extendPair y a b := fun _ _ _ ↦ rfl
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type, he]
  have hfactor : ∀ y : {k : Fin L // k ∈ U} → Fin q, ∀ a b : Fin q,
      (∏ k ∈ U, Pqp q p (extendPair y a b k)) *
          pDerivCoeff q (extendPair y a b j) * pDerivCoeff q (extendPair y a b i) *
            (plur (extendPair y a b) : ℝ) =
        (∏ k : {k : Fin L // k ∈ U}, Pqp q p (y k)) *
          (pDerivCoeff q b * pDerivCoeff q a * (plur (extendPair y a b) : ℝ)) := fun y a b ↦ by
    have hp_eq : ∏ k ∈ U, Pqp q p (extendPair y a b k) =
        ∏ k : {k : Fin L // k ∈ U}, Pqp q p (y k) :=
      (Finset.prod_subtype U (fun _ ↦ Iff.rfl) (fun k ↦ Pqp q p (extendPair y a b k))).trans
        (Finset.prod_congr rfl fun k _ ↦ by simp [extendPair])
    have hxi : extendPair y a b i = a := by simp [extendPair]
    have hxj : extendPair y a b j = b := by simp [extendPair, hij.symm]
    rw [hp_eq, hxi, hxj]; ring
  simp_rw [hfactor]
  have hrow : ∀ y : {k : Fin L // k ∈ U} → Fin q,
      (∑ a : Fin q, ∑ b : Fin q, (∏ k : {k : Fin L // k ∈ U}, Pqp q p (y k)) *
        (pDerivCoeff q b * pDerivCoeff q a * (plur (extendPair y a b) : ℝ))) =
      (∏ k : {k : Fin L // k ∈ U}, Pqp q p (y k)) * (sTermU y + tTermU y) := fun y ↦ by
    rw [Finset.sum_congr rfl (fun a _ ↦ (Finset.mul_sum _ _ _).symm), ← Finset.mul_sum,
      sum_extendPair_inner hq hij]
  simp_rw [hrow, mul_add, Finset.sum_add_distrib]

private lemma cyclic_S_sum_bound {q m : ℕ} (hq : 2 ≤ q) {U : Type*} [Fintype U]
    (hU : Fintype.card U = m) (y : U → Fin q) {p : ℝ} (hp_lo : 1 / (q : ℝ) ≤ p) (hp_hi : p ≤ 1) :
    (p ^ maxCntU y * ((1 - p) / ((q : ℝ) - 1)) ^ (m - maxCntU y)) *
        (((q : ℝ) - 1)⁻¹ ^ 2 * ((topSetU y).card : ℝ) *
          (((topSetU y).card : ℝ) - 1) * (q : ℝ)) ≤
      ∑ c : Fin q, (∏ u : U, Pqp q p (y u + c)) *
        (∑ a ∈ topSetU (fun u ↦ y u + c), pDerivCoeff q a ^ 2 -
          (∑ a ∈ topSetU (fun u ↦ y u + c), pDerivCoeff q a) ^ 2) := by
  have : NeZero q := ⟨by omega⟩
  let qLast : Fin q := ⟨q - 1, by omega⟩
  let r : ℝ := ((q : ℝ) - 1)⁻¹; let s : ℝ := (1 - p) / ((q : ℝ) - 1)
  let M := maxCntU y; let S := topSetU y; let k := S.card
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hp_lo
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hp_hi) hq1_pos.le
  have hsp : s ≤ p := by
    dsimp only [s]; rw [div_le_iff₀ hq1_pos]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    linarith [(div_le_iff₀' hq_pos).mp hp_lo]
  have hcnt_le : ∀ d : Fin q, cntU y d ≤ M := fun d ↦
    Finset.le_sup (f := cntU y) (Finset.mem_univ d)
  have hM_le : M ≤ m := by
    rw [← hU]
    exact Finset.sup_le fun c _ ↦ by simpa [cntU] using Finset.card_filter_le Finset.univ _
  have hcnt_shift : ∀ c d : Fin q, cntU (fun u ↦ y u + c) d = cntU y (d - c) := fun c d ↦ by
    dsimp only [cntU]; congr 1; ext u; simp [eq_sub_iff_add_eq]
  have hM_shift : ∀ c : Fin q, maxCntU (fun u ↦ y u + c) = M := fun c ↦ by
    have hfun : cntU (fun u ↦ y u + c) = fun d ↦ cntU y (d - c) := funext (hcnt_shift c)
    rw [maxCntU, hfun]
    exact le_antisymm (Finset.sup_le fun d _ ↦ Finset.le_sup (f := cntU y) (Finset.mem_univ _))
      (Finset.sup_le fun d _ ↦ by
        simpa using Finset.le_sup (f := fun d' ↦ cntU y (d' - c)) (Finset.mem_univ (d + c)))
  have hS_shift : ∀ c : Fin q, topSetU (fun u ↦ y u + c) = S.image (fun d ↦ d + c) := fun c ↦ by
    ext d; simp only [topSetU, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      hcnt_shift, hM_shift]
    exact ⟨fun h ↦ ⟨d - c, h, sub_add_cancel d c⟩,
      fun ⟨d₀, h1, h2⟩ ↦ by rwa [← h2, add_sub_cancel_right]⟩
  have hqLast_val : Pqp q p qLast = p := by
    simp [Pqp_apply, qLast, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hprod_eq : ∀ c : Fin q,
      (∏ u : U, Pqp q p (y u + c)) = p ^ cntU y (qLast - c) * s ^ (m - cntU y (qLast - c)) :=
    fun c ↦ by
      have hfilt_eq : (Finset.univ.filter fun u : U ↦ y u + c = qLast) =
          Finset.univ.filter fun u : U ↦ y u = qLast - c := by ext u; simp [eq_sub_iff_add_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset U)
        (fun u ↦ y u + c = qLast)]
      have htot := (Finset.univ : Finset U).card_filter_add_card_filter_not
        (fun u ↦ y u + c = qLast)
      rw [Finset.card_univ, hU, hfilt_eq] at htot; change cntU y (qLast - c) + _ = m at htot
      have h1 : ∏ u ∈ Finset.univ.filter (fun u : U ↦ y u + c = qLast), Pqp q p (y u + c) =
          ∏ _u ∈ Finset.univ.filter (fun u : U ↦ y u + c = qLast), p :=
        Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2, hqLast_val]
      have h2 : ∏ u ∈ Finset.univ.filter (fun u : U ↦ ¬ y u + c = qLast), Pqp q p (y u + c) =
          ∏ _u ∈ Finset.univ.filter (fun u : U ↦ ¬ y u + c = qLast), s :=
        Finset.prod_congr rfl fun u hu ↦ by
          have hif : ¬ ((y u + c).1 + 1 = q) := fun h' ↦
            (Finset.mem_filter.mp hu).2 (Fin.ext (by dsimp [qLast]; omega))
          rw [Pqp_apply]; simp [hif, s]
      rw [h1, h2, Finset.prod_const, Finset.prod_const, hfilt_eq,
        show (Finset.univ.filter fun u : U ↦ ¬ y u + c = qLast).card =
          m - cntU y (qLast - c) by omega]; rfl
  have hv_last : pDerivCoeff q qLast = 1 := by
    simp [pDerivCoeff, qLast, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hv_ne : ∀ a : Fin q, a ≠ qLast → pDerivCoeff q a = -r := fun a ha ↦ by
    have hif : ¬ (a.1 + 1 = q) := fun h ↦ ha (Fin.ext (by dsimp [qLast]; omega))
    simp [pDerivCoeff, hif, r]
  have hv_sq : ∀ a : Fin q, pDerivCoeff q a ^ 2 = r ^ 2 + if a = qLast then 1 - r ^ 2 else 0 :=
    fun a ↦ by
      by_cases ha : a = qLast <;> [(subst ha; simp [hv_last]); simp [hv_ne a ha, ha]]
  have hv_lin : ∀ a : Fin q, pDerivCoeff q a = -r + if a = qLast then 1 + r else 0 := fun a ↦ by
    by_cases ha : a = qLast <;> [(subst ha; simp [hv_last]); simp [hv_ne a ha, ha]]
  have hF_eval : ∀ c : Fin q,
      (∑ a ∈ S.image (fun d ↦ d + c), pDerivCoeff q a ^ 2 -
          (∑ a ∈ S.image (fun d ↦ d + c), pDerivCoeff q a) ^ 2) =
      if qLast - c ∈ S then ((k : ℝ) - 1) * r ^ 2 * (2 * (q : ℝ) - k)
      else -((k : ℝ) * ((k : ℝ) - 1) * r ^ 2) := fun c ↦ by
    let Sc := S.image (fun d ↦ d + c)
    have hSc_card : Sc.card = k := Finset.card_image_of_injective S (fun _ _ h ↦ add_right_cancel h)
    have hqLast_mem : qLast ∈ Sc ↔ qLast - c ∈ S := by
      simp only [Sc, Finset.mem_image]
      exact ⟨fun ⟨d, hd, hdc⟩ ↦ by rwa [← hdc, add_sub_cancel_right],
        fun h ↦ ⟨qLast - c, h, sub_add_cancel qLast c⟩⟩
    have h2 : ∑ a ∈ Sc, pDerivCoeff q a ^ 2 =
        (k : ℝ) * r ^ 2 + if qLast ∈ Sc then 1 - r ^ 2 else 0 := by
      simp_rw [hv_sq, Finset.sum_add_distrib, Finset.sum_const, hSc_card, nsmul_eq_mul,
        Finset.sum_ite_eq']
    have h1 : ∑ a ∈ Sc, pDerivCoeff q a = -((k : ℝ) * r) + if qLast ∈ Sc then 1 + r else 0 := by
      simp_rw [hv_lin, Finset.sum_add_distrib, Finset.sum_const, hSc_card, nsmul_eq_mul,
        Finset.sum_ite_eq']; ring
    change (∑ a ∈ Sc, pDerivCoeff q a ^ 2) - (∑ a ∈ Sc, pDerivCoeff q a) ^ 2 = _
    rw [h2, h1]; simp only [hqLast_mem]; split_ifs
    · have h2r : 2 - ((k : ℝ) - 2) * r = r * (2 * (q : ℝ) - k) := by
        dsimp only [r]; field_simp [hq1_pos.ne']; ring
      have hid : ((k : ℝ) * r ^ 2 + (1 - r ^ 2)) - (-((k : ℝ) * r) + (1 + r)) ^ 2 =
          ((k : ℝ) - 1) * r * (2 - ((k : ℝ) - 2) * r) := by ring
      rw [hid, h2r]; ring
    · ring
  simp_rw [hprod_eq, hS_shift, hF_eval]
  rw [Fintype.sum_equiv (Equiv.subLeft qLast)
      (fun c ↦ p ^ cntU y (qLast - c) * s ^ (m - cntU y (qLast - c)) *
        (if qLast - c ∈ S then ((k : ℝ) - 1) * r ^ 2 * (2 * (q : ℝ) - k)
         else -((k : ℝ) * ((k : ℝ) - 1) * r ^ 2)))
      (fun d ↦ p ^ cntU y d * s ^ (m - cntU y d) *
        (if d ∈ S then ((k : ℝ) - 1) * r ^ 2 * (2 * (q : ℝ) - k)
         else -((k : ℝ) * ((k : ℝ) - 1) * r ^ 2))) (fun _ ↦ rfl)]
  let Amax : ℝ := p ^ M * s ^ (m - M)
  have hk_le_q : k ≤ q := by simpa [k] using Finset.card_le_univ S
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) * r ^ 2 := by
    rcases eq_or_ne k 0 with hk0 | hk0
    · simp [hk0]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      positivity
  have hterm_ge : ∀ d : Fin q,
      (if d ∈ S then Amax * (((k : ℝ) - 1) * r ^ 2 * (2 * (q : ℝ) - k))
       else Amax * (-((k : ℝ) * ((k : ℝ) - 1) * r ^ 2))) ≤
      p ^ cntU y d * s ^ (m - cntU y d) *
        (if d ∈ S then ((k : ℝ) - 1) * r ^ 2 * (2 * (q : ℝ) - k)
         else -((k : ℝ) * ((k : ℝ) - 1) * r ^ 2)) := fun d ↦ by
    split_ifs with hdS
    · rw [(Finset.mem_filter.mp hdS).2]
    · have hle_Amax : p ^ cntU y d * s ^ (m - cntU y d) ≤ Amax := by
        have hcm : cntU y d ≤ M := hcnt_le d
        rw [show m - cntU y d = (M - cntU y d) + (m - M) by omega, pow_add,
          show Amax = p ^ (cntU y d + (M - cntU y d)) * s ^ (m - M) by
            rw [Nat.add_sub_of_le hcm], pow_add]
        have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsp (M - cntU y d))
          (mul_nonneg (pow_nonneg hp0 (cntU y d)) (pow_nonneg hs0 (m - M)))
        exact le_of_eq_of_le (by ring) (hmul.trans_eq (by ring))
      nlinarith
  have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun d _ ↦ hterm_ge d
  have hsplit : (∑ d : Fin q,
      if d ∈ S then Amax * (((k : ℝ) - 1) * r ^ 2 * (2 * (q : ℝ) - k))
      else Amax * (-((k : ℝ) * ((k : ℝ) - 1) * r ^ 2))) =
      Amax * (r ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * (q : ℝ)) := by
    have hS1 : ∀ d ∈ S, (if d ∈ S then Amax * (((k : ℝ) - 1) * r ^ 2 * (2 * (q : ℝ) - k))
        else Amax * (-((k : ℝ) * ((k : ℝ) - 1) * r ^ 2))) =
        Amax * (((k : ℝ) - 1) * r ^ 2 * (2 * (q : ℝ) - k)) := fun d hd ↦ by simp [hd]
    have hS2 : ∀ d ∈ Finset.univ \ S,
        (if d ∈ S then Amax * (((k : ℝ) - 1) * r ^ 2 * (2 * (q : ℝ) - k))
        else Amax * (-((k : ℝ) * ((k : ℝ) - 1) * r ^ 2))) =
        Amax * (-((k : ℝ) * ((k : ℝ) - 1) * r ^ 2)) :=
      fun d hd ↦ by simp [(Finset.mem_sdiff.mp hd).2]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q)) (fun d ↦ d ∈ S),
      show Finset.univ.filter (fun d : Fin q ↦ d ∈ S) = S from by ext d; simp,
      show Finset.univ.filter (fun d : Fin q ↦ d ∉ S) = Finset.univ \ S from by ext d; simp,
      Finset.sum_congr rfl hS1, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_congr rfl hS2, Finset.sum_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hk_le_q]
    dsimp only [k]; ring
  rw [hsplit] at hsum_ge; exact hsum_ge

private lemma sum_sTermU_eq_cyclic {q L : ℕ} (hq : 2 ≤ q) (p : ℝ) (U : Finset (Fin L)) :
    (∑ y : {k : Fin L // k ∈ U} → Fin q, (∏ k, Pqp q p (y k)) * sTermU y) =
      (q : ℝ)⁻¹ * ∑ y : {k : Fin L // k ∈ U} → Fin q, ∑ c : Fin q,
        (∏ u, Pqp q p (y u + c)) * sTermU (fun u ↦ y u + c) := by
  have : NeZero q := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hshift : ∀ c : Fin q,
      (∑ y : {k : Fin L // k ∈ U} → Fin q,
        (∏ u, Pqp q p (y u + c)) * sTermU (fun u ↦ y u + c)) =
      ∑ y : {k : Fin L // k ∈ U} → Fin q, (∏ k, Pqp q p (y k)) * sTermU y := fun c ↦
    Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ Equiv.addRight c) _ _ fun _ ↦ rfl
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ ↦ hshift c, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hq_pos.ne']

private lemma cyclic_sTermU_nonneg {q L : ℕ} (hq : 2 ≤ q) (U : Finset (Fin L))
    (y : {k : Fin L // k ∈ U} → Fin q) {p : ℝ} (hp_lo : 1 / (q : ℝ) ≤ p) (hp_hi : p ≤ 1) :
    0 ≤ ∑ c : Fin q, (∏ u, Pqp q p (y u + c)) * sTermU (fun u ↦ y u + c) := by
  have : NeZero q := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hp_nn : 0 ≤ p := le_trans (by positivity) hp_lo
  have hs_nn : 0 ≤ (1 - p) / ((q : ℝ) - 1) := div_nonneg (sub_nonneg.mpr hp_hi) hq1_pos.le
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin q)).Nonempty) (cntU y)
  have hk_ge1 : (1 : ℝ) ≤ ((topSetU y).card : ℝ) := by
    have hmem : c₀ ∈ topSetU y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [maxCntU, ← Finset.sup'_eq_sup Finset.univ_nonempty, hc₀]⟩
    exact_mod_cast Finset.card_pos.mpr ⟨c₀, hmem⟩
  refine le_trans ?_ (cyclic_S_sum_bound hq (Fintype.card_coe U) y hp_lo hp_hi)
  exact mul_nonneg (mul_nonneg (pow_nonneg hp_nn _) (pow_nonneg hs_nn _))
    (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)) hq_pos.le)

private lemma sumPlurPqp2_swap {q L : ℕ} (p : ℝ) :
    sumPlurPqp2 q L p =
      ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ∑ x : Fin L → Fin q,
        (∏ k ∈ (Finset.univ.erase i).erase j, Pqp q p (x k)) *
          pDerivCoeff q (x j) * pDerivCoeff q (x i) * (plur x : ℝ) := by
  rw [sumPlurPqp2]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma pairTerm_nonneg {q L : ℕ} (hq : 2 ≤ q) {i j : Fin L} (hij : i ≠ j)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / (q : ℝ)) 1) :
    0 ≤ ∑ x : Fin L → Fin q, (∏ k ∈ (Finset.univ.erase i).erase j, Pqp q p (x k)) *
      pDerivCoeff q (x j) * pDerivCoeff q (x i) * (plur x : ℝ) := by
  have hPqp_nn : ∀ a : Fin q, 0 ≤ Pqp q p a :=
    (isProbDist_Pqp hq (le_trans (by positivity) hp.1) hp.2).nonneg
  rw [pairTerm_eq_S_add_T hq p hij]
  refine add_nonneg ?_ (Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hPqp_nn _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [sum_sTermU_eq_cyclic hq p]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦
    cyclic_sTermU_nonneg hq _ y hp.1 hp.2)

private lemma sumPlurPqp2_nonneg {q L : ℕ} (hq : 2 ≤ q)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / (q : ℝ)) 1) :
    0 ≤ sumPlurPqp2 q L p := by
  rw [sumPlurPqp2_swap]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
    pairTerm_nonneg hq (Finset.mem_erase.mp hj).1.symm hp

private lemma sumPlurPqp2_pos {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 / (q : ℝ)) 1) :
    0 < sumPlurPqp2 q L p := by
  have : NeZero q := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hp_pos : 0 < p := lt_trans (by positivity) hp.1
  have hs_pos : 0 < (1 - p) / ((q : ℝ) - 1) := div_pos (sub_pos.mpr hp.2) hq1_pos
  have hPqp_pos : ∀ a : Fin q, 0 < Pqp q p a := fun a ↦ by
    rw [Pqp_apply]; split_ifs <;> [exact hp_pos; exact hs_pos]
  let i₀ : Fin L := ⟨0, by omega⟩; let j₀ : Fin L := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have h01_pos : 0 < ∑ x : Fin L → Fin q,
      (∏ k ∈ (Finset.univ.erase i₀).erase j₀, Pqp q p (x k)) *
        pDerivCoeff q (x j₀) * pDerivCoeff q (x i₀) * (plur x : ℝ) := by
    let U := (Finset.univ.erase i₀).erase j₀
    rw [pairTerm_eq_S_add_T hq p hij]
    let m := U.card
    have hm_eq : Fintype.card {k : Fin L // k ∈ U} = m := Fintype.card_coe U
    let eU : {k : Fin L // k ∈ U} ≃ Fin m := Fintype.equivFinOfCardEq hm_eq
    let q0 : Fin q := ⟨0, by omega⟩; let qLast : Fin q := ⟨q - 1, by omega⟩
    have hq0_last : q0 ≠ qLast := by simp [q0, qLast, Fin.ext_iff]; omega
    let y₁ : {k : Fin L // k ∈ U} → Fin q := fun k ↦
      if (eU k).1 < (m + 1) / 2 then qLast else q0
    have hcntLast : cntU y₁ qLast = (m + 1) / 2 := by
      have hflt : (Finset.univ.filter fun k ↦ y₁ k = qLast).card =
          (Finset.univ.filter fun t : Fin m ↦ t.1 < (m + 1) / 2).card :=
        Finset.card_equiv eU fun k ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, y₁]
          split_ifs with h <;> simp [h, hq0_last]
      rw [cntU, hflt, card_fin_filter_lt m ((m + 1) / 2) (by omega)]
    have hcnt0 : cntU y₁ q0 = m / 2 := by
      have hflt : (Finset.univ.filter fun k ↦ y₁ k = q0) =
          Finset.univ \ Finset.univ.filter fun k ↦ y₁ k = qLast := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, y₁]
        split_ifs with h <;> simp [hq0_last, hq0_last.symm]
      rw [cntU, hflt, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
        hm_eq]
      change m - cntU y₁ qLast = m / 2; rw [hcntLast]; omega
    have hcntOther : ∀ c : Fin q, c ≠ q0 → c ≠ qLast → cntU y₁ c = 0 := fun c hc0 hcL ↦ by
      rw [cntU, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; dsimp only [y₁]; split_ifs <;> [exact hcL.symm; exact hc0.symm]
    have hM_val : maxCntU y₁ = (m + 1) / 2 := by
      refine le_antisymm (Finset.sup_le fun c _ ↦ ?_)
        (hcntLast ▸ Finset.le_sup (f := cntU y₁) (Finset.mem_univ qLast))
      by_cases h1 : c = qLast
      · subst h1; rw [hcntLast]
      · by_cases h2 : c = q0
        · subst h2; rw [hcnt0]; omega
        · rw [hcntOther c h2 h1]; omega
    have hS_nn : 0 ≤ ∑ y : {k : Fin L // k ∈ U} → Fin q, (∏ k, Pqp q p (y k)) * sTermU y := by
      rw [sum_sTermU_eq_cyclic hq p]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦
        cyclic_sTermU_nonneg hq _ y hp.1.le hp.2.le)
    have hT_nn : 0 ≤ ∑ y : {k : Fin L // k ∈ U} → Fin q, (∏ k, Pqp q p (y k)) * tTermU y :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (hPqp_pos _).le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_cases hm_even : Even m
    · obtain ⟨t, ht⟩ := hm_even
      have hk2 : (2 : ℝ) ≤ ((topSetU y₁).card : ℝ) := by
        have hsub : {q0, qLast} ⊆ topSetU y₁ := fun d hd ↦ by
          rw [topSetU, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.mp hd with rfl | hd'
          · rw [hM_val, hcnt0]; omega
          · rw [Finset.mem_singleton.mp hd', hM_val, hcntLast]
        exact_mod_cast (by simpa [Finset.card_pair hq0_last] using Finset.card_le_card hsub)
      have hy₁_pos : 0 < ∑ c : Fin q, (∏ u, Pqp q p (y₁ u + c)) * sTermU (fun u ↦ y₁ u + c) := by
        refine lt_of_lt_of_le ?_ (cyclic_S_sum_bound hq hm_eq y₁ hp.1.le hp.2.le)
        exact mul_pos (mul_pos (pow_pos hp_pos _) (pow_pos hs_pos _))
          (mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero hq1_pos.ne'))
            (by linarith)) (by linarith)) hq_pos)
      have hS_pos : 0 < ∑ y : {k : Fin L // k ∈ U} → Fin q, (∏ k, Pqp q p (y k)) * sTermU y := by
        rw [sum_sTermU_eq_cyclic hq p]
        exact mul_pos (by positivity) (lt_of_lt_of_le hy₁_pos (Finset.single_le_sum
          (fun y _ ↦ cyclic_sTermU_nonneg hq U y hp.1.le hp.2.le) (Finset.mem_univ y₁)))
      exact add_pos_of_pos_of_nonneg hS_pos hT_nn
    · rw [Nat.not_even_iff_odd] at hm_even; obtain ⟨t, ht⟩ := hm_even
      have hq0_T : q0 ∈ nearTopSetU y₁ := by
        rw [nearTopSetU, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hM_val, hcnt0]; omega
      have hv0_sq : 0 < pDerivCoeff q q0 ^ 2 := by
        have hif : ¬ (q0.1 + 1 = q) := by simp [q0]; omega
        simp only [pDerivCoeff, hif, ↓reduceIte]
        exact sq_pos_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hq1_pos.ne'))
      have hterm_pos : 0 < (∏ k : {k : Fin L // k ∈ U}, Pqp q p (y₁ k)) * tTermU y₁ :=
        mul_pos (Finset.prod_pos fun _ _ ↦ hPqp_pos _)
          (lt_of_lt_of_le hv0_sq (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hq0_T))
      have hT_pos : 0 < ∑ y : {k : Fin L // k ∈ U} → Fin q, (∏ k, Pqp q p (y k)) * tTermU y :=
        lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (f := fun y ↦ (∏ k, Pqp q p (y k)) * tTermU y)
          (fun y _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (hPqp_pos _).le)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ y₁))
      exact add_pos_of_nonneg_of_pos hS_nn hT_pos
  rw [sumPlurPqp2_swap]
  have hnn : ∀ i j, j ∈ Finset.univ.erase i → 0 ≤ ∑ x : Fin L → Fin q,
      (∏ k ∈ (Finset.univ.erase i).erase j, Pqp q p (x k)) *
        pDerivCoeff q (x j) * pDerivCoeff q (x i) * (plur x : ℝ) :=
    fun i j hj ↦ pairTerm_nonneg hq (Finset.mem_erase.mp hj).1.symm ⟨hp.1.le, hp.2.le⟩
  exact lt_of_lt_of_le h01_pos ((Finset.single_le_sum (fun j hj ↦ hnn i₀ j hj)
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)).trans (Finset.single_le_sum
      (s := Finset.univ) (fun i _ ↦ Finset.sum_nonneg fun j hj ↦ hnn i j hj)
      (Finset.mem_univ i₀)))

private lemma hasDerivAt_fLD_Pqp {q L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (p : ℝ) :
    HasDerivAt (fun t ↦ fLD (Pqp q t) (uniformDist L))
      (-((L : ℝ)⁻¹ * sumPlurPqp1 q L p)) p := by
  rw [show (fun t ↦ fLD (Pqp q t) (uniformDist L)) = fun t ↦ 1 - (L : ℝ)⁻¹ * sumPlurPqp q L t
    from funext fun t ↦ fLD_uniformDist_eq (by omega) hL (Pqp q t)]
  exact ((hasDerivAt_sumPlurPqp q L p).const_mul (L : ℝ)⁻¹).const_sub (1 : ℝ)

/-- Concavity of `p ↦ fLD (Pqp q p) (uniformDist L)` on `[1 / q, 1]`
(`list-dec-function-props.tex`). -/
theorem fLD_Pqp_concaveOn {q L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) :
    ConcaveOn ℝ (Set.Icc (1 / (q : ℝ)) 1) (fun p ↦ fLD (Pqp q p) (uniformDist L)) := by
  rw [show (fun p ↦ fLD (Pqp q p) (uniformDist L)) = fun p ↦ 1 - (L : ℝ)⁻¹ * sumPlurPqp q L p
    from funext fun p ↦ fLD_uniformDist_eq (by omega) hL (Pqp q p)]
  have hconv : ConvexOn ℝ (Set.Icc (1 / (q : ℝ)) 1) (sumPlurPqp q L) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_sumPlurPqp q L x).continuousAt).continuousOn
      (f' := sumPlurPqp1 q L) (f'' := sumPlurPqp2 q L)
      (fun x _ ↦ (hasDerivAt_sumPlurPqp q L x).hasDerivWithinAt)
      (fun x _ ↦ (hasDerivAt_sumPlurPqp1 q L x).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact sumPlurPqp2_nonneg hq ⟨hx.1.le, hx.2.le⟩)
  have hconc := (concaveOn_const (1 : ℝ) (convex_Icc _ _)).add
    ((hconv.smul (by positivity : (0 : ℝ) ≤ (L : ℝ)⁻¹)).neg)
  convert hconc using 1

private lemma sumPlurPqp1_nonneg {q L : ℕ} (hq : 2 ≤ q)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / (q : ℝ)) 1) : 0 ≤ sumPlurPqp1 q L p := by
  have hmono : MonotoneOn (sumPlurPqp1 q L) (Set.Icc (1 / (q : ℝ)) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_sumPlurPqp1 q L x).continuousAt).continuousOn
      (f' := sumPlurPqp2 q L) (fun x _ ↦ (hasDerivAt_sumPlurPqp1 q L x).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact sumPlurPqp2_nonneg hq ⟨hx.1.le, hx.2.le⟩)
  rw [← sumPlurPqp1_inv_card hq (L := L)]
  have hq1_le : 1 / (q : ℝ) ≤ 1 := by
    have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
    rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)
  exact hmono ⟨le_rfl, hq1_le⟩ hp hp.1

/-- Antitonicity of `p ↦ fLD (Pqp q p) (uniformDist L)` on `[1 / q, 1]`
(`list-dec-function-props.tex`). -/
theorem fLD_Pqp_antitoneOn {q L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) :
    AntitoneOn (fun p ↦ fLD (Pqp q p) (uniformDist L)) (Set.Icc (1 / (q : ℝ)) 1) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_fLD_Pqp hq hL x).continuousAt).continuousOn
    (f' := fun p ↦ -((L : ℝ)⁻¹ * sumPlurPqp1 q L p))
    (fun x _ ↦ (hasDerivAt_fLD_Pqp hq hL x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (sumPlurPqp1_nonneg hq ⟨hx.1.le, hx.2.le⟩)))

/-- Strict decrease of `fLD (Pqp q p) (uniformDist L)` below `pStarLD q L` for `1 / q < p ≤ 1`
when `2 ≤ q` and `2 ≤ L` (`list-dec-function-props.tex`). -/
theorem fLD_Pqp_lt_pStarLD {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {p : ℝ}
    (hp_gt : 1 / (q : ℝ) < p) (hp_le : p ≤ 1) :
    fLD (Pqp q p) (uniformDist L) < pStarLD q L := by
  have hsmono : ∀ x ∈ Set.Ioo (1 / (q : ℝ)) 1, 0 < sumPlurPqp1 q L x := fun x hx ↦ by
    have hsm : StrictMonoOn (sumPlurPqp1 q L) (Set.Icc (1 / (q : ℝ)) x) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (continuous_iff_continuousAt.mpr fun y ↦
          (hasDerivAt_sumPlurPqp1 q L y).continuousAt).continuousOn
        (f' := sumPlurPqp2 q L) (fun y _ ↦ (hasDerivAt_sumPlurPqp1 q L y).hasDerivWithinAt)
        (fun y hy ↦ by rw [interior_Icc] at hy; exact sumPlurPqp2_pos hq hL ⟨hy.1, hy.2.trans hx.2⟩)
    rw [← sumPlurPqp1_inv_card hq (L := L)]; exact hsm ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
  have hsanti : StrictAntiOn (fun t ↦ fLD (Pqp q t) (uniformDist L)) (Set.Icc (1 / (q : ℝ)) 1) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_fLD_Pqp hq (by omega) x).continuousAt).continuousOn
      (f' := fun t ↦ -((L : ℝ)⁻¹ * sumPlurPqp1 q L t))
      (fun x _ ↦ (hasDerivAt_fLD_Pqp hq (by omega) x).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact neg_neg_of_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) (hsmono x hx)))
  have hq1_le : 1 / (q : ℝ) ≤ 1 := by
    have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
    rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)
  have hlt := hsanti ⟨le_rfl, hq1_le⟩ ⟨hp_gt.le, hp_le⟩ hp_gt
  dsimp only at hlt
  rwa [Pqp_inv_card hq, fLD_uniformDist_uniformDist (by omega) (by omega)] at hlt

end ConcavityAndMonotonicityOfPqp

/-! ### 2. Code-Level Expectation Bound -/

section ExpectationBound

private lemma avgRad_le_one_sub_inv_mul_sum_maxOmega {q n L : ℕ} (hq : 0 < q) (hn : 0 < n)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (c : Fin L → Fin n → Fin q) :
    avgRad ω (phiVec ∘ c) ≤ 1 - (n : ℝ)⁻¹ * ∑ j : Fin n, maxOmega ω (fun i ↦ c i j) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hmax_ex : ∀ j : Fin n, ∃ a : Fin q,
      (∑ i : Fin L, if c i j = a then ω i else 0) = maxOmega ω (fun i ↦ c i j) := fun j ↦ by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
      (fun a : Fin q ↦ ∑ i : Fin L, if c i j = a then ω i else 0)
    rw [maxOmega_def]; simp only [hq, dite_true]; exact ⟨a, ha.symm⟩
  choose aStar haStar using hmax_ex
  let yStar : Fin n → Fin q → ℝ := fun j ↦ phi (aStar j)
  have hω_prob := Optimization.mem_piStdSimplex_iff.mp hω
  have hobj : ∑ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) yStar =
      (n : ℝ) - ∑ j : Fin n, maxOmega ω (fun i ↦ c i j) := by
    have hterm : ∀ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) yStar =
        ∑ j : Fin n, (ω i - if c i j = aStar j then ω i else 0) := fun i ↦ by
      dsimp only [Function.comp_apply]; rw [dSimplexVec_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [phiVec_apply]; dsimp only [yStar]; rw [dSimplex_phi_phi]; split_ifs <;> ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_sub_distrib, hω_prob.sum_eq_one, haStar,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hbdd : BddBelow ((fun y : Fin n → Fin q → ℝ ↦
      ∑ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) y) '' simplexBlockSet n (Fin q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω_prob.nonneg i)
      (Finset.sum_nonneg fun j _ ↦ by
        dsimp only [Function.comp_apply]; rw [phiVec_apply]
        exact dSimplex_phi_nonneg _ (mem_simplexBlockSet_iff.mp hy j))
  have hle : avgRad ω (phiVec ∘ c) ≤
      (n : ℝ)⁻¹ * ((n : ℝ) - ∑ j : Fin n, maxOmega ω (fun i ↦ c i j)) := by
    rw [avgRad_def, ← hobj]
    exact mul_le_mul_of_nonneg_left
      (csInf_le hbdd ⟨yStar, mem_simplexBlockSet_iff.mpr fun j ↦ phi_mem_stdSimplex _, rfl⟩)
      (by positivity)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa [mul_sub, inv_mul_cancel₀ hn0] using hle

/-- Repaired code-level expectation bound (`list-dec-function-props.tex`):
for `2 ≤ q`, `1 ≤ L`, `0 < n`, nonempty `C ⊆ [q]^n` with `radCodeH C ≤ p ≤ 1 - 1 / q`, and any
`ω ∈ Δ([L])`, the expected weighted average radius of a uniform `L`-tuple in `C` is at most
`fLD (Pqp q (1 - p)) (uniformDist L)`. -/
theorem expect_avgRad_le_fLD_Pqp {q n L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (hn : 0 < n)
    (C : Finset (Fin n → Fin q)) (hC : C.Nonempty)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    {p : ℝ} (hrad : radCodeH C ≤ p) (hp_le : p ≤ 1 - 1 / (q : ℝ)) :
    (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRad ω (phiVec ∘ (fun i ↦ (c i).1)) ≤
      fLD (Pqp q (1 - p)) (uniformDist L) := by
  have : NeZero q := ⟨by omega⟩
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let P : Fin n → Fin q → ℝ := fun j a ↦
    (C.card : ℝ)⁻¹ * ((C.filter fun w : Fin n → Fin q ↦ w j = a).card : ℝ)
  have hP_mem : ∀ j : Fin n, P j ∈ Optimization.piStdSimplex (Fin q) := fun j ↦ by
    rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨fun a ↦ by positivity, ?_⟩
    have hsum : ∑ a : Fin q, ((C.filter fun w : Fin n → Fin q ↦ w j = a).card : ℝ) =
        (C.card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun w : Fin n → Fin q ↦ w j)
        (s := C) (t := (Finset.univ : Finset (Fin q))) (fun _ _ ↦ Finset.mem_univ _)).symm
    dsimp only [P]; rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hCpos.ne']
  have hcol_expect : ∀ j : Fin n,
      (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, maxOmega ω (fun i ↦ (c i).1 j) =
        ∑ x : Fin L → Fin q, (∏ i : Fin L, P j (x i)) * maxOmega ω x := fun j ↦ by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → C))
      (fun c ↦ (fun i ↦ (c i).1 j)) (fun c ↦ maxOmega ω (fun i ↦ (c i).1 j))]
    have hfib : ∀ x : Fin L → Fin q,
        (∑ c ∈ Finset.univ.filter (fun c : Fin L → C ↦ (fun i ↦ (c i).1 j) = x),
          maxOmega ω (fun i ↦ (c i).1 j)) =
        (∏ i : Fin L, ((C.filter fun w : Fin n → Fin q ↦ w j = x i).card : ℝ)) *
          maxOmega ω x := fun x ↦ by
      rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
        Finset.sum_const, nsmul_eq_mul]
      congr 1
      let e : {c : Fin L → C // (fun i ↦ (c i).1 j) = x} ≃
          ∀ i : Fin L, {w : Fin n → Fin q // w ∈ C.filter fun w' ↦ w' j = x i} :=
        { toFun := fun c i ↦ ⟨(c.1 i).1, Finset.mem_filter.mpr ⟨(c.1 i).2, congrFun c.2 i⟩⟩
          invFun := fun f ↦ ⟨fun i ↦ ⟨(f i).1, (Finset.mem_filter.mp (f i).2).1⟩,
            funext fun i ↦ (Finset.mem_filter.mp (f i).2).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact_mod_cast (by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
        exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_coe (C.filter fun w' ↦ w' j = x i))
    simp_rw [hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, show (C.card : ℝ)⁻¹ ^ L = ∏ _i : Fin L, (C.card : ℝ)⁻¹ by simp,
      ← Finset.prod_mul_distrib]
  have h1 : (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRad ω (phiVec ∘ (fun i ↦ (c i).1)) ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, fLD (P j) ω := by
    have hpt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L → C))) fun c _ ↦
      avgRad_le_one_sub_inv_mul_sum_maxOmega (by omega) hn hω (fun i ↦ (c i).1)
    have hmul := mul_le_mul_of_nonneg_left hpt (by positivity : (0 : ℝ) ≤ (C.card : ℝ)⁻¹ ^ L)
    refine hmul.trans_eq ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe C, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_comm, mul_sub, Nat.cast_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero L hCpos.ne'),
      show ((C.card : ℝ) ^ L)⁻¹ *
          ((n : ℝ)⁻¹ * ∑ j : Fin n, ∑ c : Fin L → C, maxOmega ω (fun i ↦ (c i).1 j)) =
          (n : ℝ)⁻¹ * ∑ j : Fin n,
            ((C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, maxOmega ω (fun i ↦ (c i).1 j)) from by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow]; ring]
    simp_rw [hcol_expect, fLD_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hnpos.ne']
  let pj : Fin n → ℝ := fun j ↦ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (P j)
  let pBar : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, pj j
  have hpj_mem : ∀ j : Fin n, pj j ∈ Set.Icc (1 / (q : ℝ)) 1 := fun j ↦ by
    have hPj := Optimization.mem_piStdSimplex_iff.mp (hP_mem j)
    refine ⟨(div_le_iff₀' hqpos).mpr ?_, Finset.sup'_le _ _ fun a _ ↦ hPj.le_one a⟩
    calc (1 : ℝ) = ∑ a : Fin q, P j a := hPj.sum_eq_one.symm
      _ ≤ ∑ _a : Fin q, pj j :=
          Finset.sum_le_sum fun a _ ↦ Finset.le_sup' (P j) (Finset.mem_univ a)
      _ = (q : ℝ) * pj j := by simp
  have h2 : (n : ℝ)⁻¹ * ∑ j : Fin n, fLD (P j) ω ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, fLD (Pqp q (pj j)) (uniformDist L) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      (fLD_le_fLD_uniformDist (hP_mem j) hω).trans (fLD_le_fLD_Pqp hq hL (hP_mem j)))
      (by positivity)
  have h3 : (n : ℝ)⁻¹ * ∑ j : Fin n, fLD (Pqp q (pj j)) (uniformDist L) ≤
      fLD (Pqp q pBar) (uniformDist L) := by
    have hconc := (fLD_Pqp_concaveOn hq hL).le_map_sum (t := Finset.univ)
      (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := pj)
      (fun _ _ ↦ by positivity) (by simp [hnpos.ne']) (fun j _ ↦ hpj_mem j)
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hconc
  have hpBar_mem : pBar ∈ Set.Icc (1 / (q : ℝ)) 1 := by
    have hlo := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hpj_mem j).1)
      (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    have hhi := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hpj_mem j).2)
      (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hnpos.ne', mul_one, inv_mul_cancel₀ hnpos.ne'] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hp1_mem : 1 - p ∈ Set.Icc (1 / (q : ℝ)) 1 :=
    ⟨by linarith, by linarith [(radCodeH_nonneg C).trans hrad]⟩
  have hle_pBar : 1 - p ≤ pBar := by
    obtain ⟨r, hr⟩ := exists_radCodeH_center C
    have hsum_dist : ∑ w ∈ C, (hammingDist w r : ℝ) ≤ (C.card : ℝ) * ((n : ℝ) * p) :=
      (Finset.sum_le_sum fun w hw ↦ (div_le_iff₀' hnpos).mp ((hr w hw).trans hrad)).trans_eq
        (by simp)
    have hham_sum : ∑ w ∈ C, (hammingDist w r : ℝ) =
        (C.card : ℝ) * ((n : ℝ) - ∑ j : Fin n, P j (r j)) := by
      simp_rw [hammingDist, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin n, (∑ w ∈ C, ((if w j ≠ r j then 1 else 0 : ℕ) : ℝ)) =
          (C.card : ℝ) * (1 - P j (r j)) := fun j ↦ by
        have htot : ((C.filter fun w : Fin n → Fin q ↦ w j = r j).card : ℝ) +
            ((C.filter fun w : Fin n → Fin q ↦ ¬ w j = r j).card : ℝ) = (C.card : ℝ) := by
          exact_mod_cast C.card_filter_add_card_filter_not (fun w : Fin n → Fin q ↦ w j = r j)
        have hf : ∑ w ∈ C, ((if w j ≠ r j then 1 else 0 : ℕ) : ℝ) =
            ((C.filter fun w : Fin n → Fin q ↦ w j ≠ r j).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
        rw [hf]; dsimp only [P]
        rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]; linarith
      simp_rw [hcol, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hham_sum] at hsum_dist
    have hmul := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hsum_dist hCpos)
      (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    rw [mul_sub, inv_mul_cancel₀ hnpos.ne', ← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul] at hmul
    have hP_le_pj : (n : ℝ)⁻¹ * ∑ j : Fin n, P j (r j) ≤ pBar :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ Finset.le_sup' (P j) (Finset.mem_univ _)) (by positivity)
    linarith
  exact h1.trans (h2.trans (h3.trans (fLD_Pqp_antitoneOn hq hL hp1_mem hpBar_mem hle_pBar)))

end ExpectationBound

end Papers.arxiv_2309_01800
