module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyuan Huang, Xueqing Chen, Zhiqi Chen,
   Ming Ding, "On a conjecture of transposed Poisson $n$-Lie algebras", arXiv:2312.04010,
   https://arxiv.org/abs/2312.04010v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04010.FilippovLiftExpand
public import Papers.arxiv_2312_04010.StrongCondition

import Mathlib.Tactic.FinCases

/-!
# Filippov Lifting for Wronskian Brackets (Theorem 3.3 of arXiv:2312.04010v1)

Proof of Theorem 3.3 (`\label{lie3.4}`, equation `\label{(3.3)}`) of Junyuan Huang, Xueqing Chen,
Zhiqi Chen, and Ming Ding, *On a conjecture of transposed Poisson $n$-Lie algebras*
(`arXiv:2312.04010v1`): if `(L, *, μ)` is a strong transposed Poisson `(m + 2)`-Lie algebra over a
characteristic-zero field `K` and `D` is a common derivation of `(L, *)` and `(L, μ)`, then the
Wronskian lift `μ.wronskianLift D` is a Filippov `(m + 3)`-Lie bracket.

## Main declarations

* `Papers.arxiv_2312_04010.thm3_4_wronskian_isNLieBracket`

## Source correspondence

From `main.tex` (`arXiv:2312.04010v1`, lines 655--818):
* `\label{lie3.4}` (Theorem 3.3; `\label{(3.3)}`): `thm3_4_wronskian_isNLieBracket`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04010

section Helpers

private lemma removeNth_zero_cons {L : Type*} {k : ℕ} (a : L) (v : Fin k → L) :
    (0 : Fin (k + 1)).removeNth (Fin.cons a v : Fin (k + 1) → L) = v := by
  ext i; simp [Fin.removeNth_apply]

private lemma removeNth_succ_cons {L : Type*} {k : ℕ} (i : Fin (k + 1)) (a : L)
    (v : Fin (k + 1) → L) :
    i.succ.removeNth (Fin.cons a v : Fin (k + 2) → L) =
      (Fin.cons a (i.removeNth v) : Fin (k + 1) → L) := by
  ext r
  cases r using Fin.cases with
  | zero => rfl
  | succ r' => simp [Fin.removeNth_apply]

private lemma removeNth_update_of_le {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {i j : Fin (n + 1)} (hij : i ≤ j) (z : L) :
    i.castSucc.removeNth (Function.update v j.succ z) =
      j.insertNth z (j.removeNth (i.castSucc.removeNth v)) := by
  rw [Fin.insertNth_removeNth]
  ext k
  simp only [Fin.removeNth_apply, Function.update_apply]
  have hs : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hiff : i.castSucc.succAbove k = j.succ ↔ k = j :=
    ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hs.symm), fun h ↦ h ▸ hs⟩
  simp [hiff]

private lemma removeNth_update_of_lt {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {i j : Fin (n + 1)} (hij : i ≤ j) (z : L) :
    j.succ.removeNth (Function.update v i.castSucc z) =
      i.insertNth z (i.removeNth (j.succ.removeNth v)) := by
  rw [Fin.insertNth_removeNth]
  ext k
  simp only [Fin.removeNth_apply, Function.update_apply]
  have hs : j.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
  have hiff : j.succ.succAbove k = i.castSucc ↔ k = i :=
    ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hs.symm), fun h ↦ h ▸ hs⟩
  simp [hiff]

private lemma removeNth_removeNth_castSucc_succ {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {p q : Fin (n + 1)} (hpq : p ≤ q) :
    p.removeNth (q.succ.removeNth v) = q.removeNth (p.castSucc.removeNth v) := by
  rw [Fin.removeNth_removeNth_eq_swap]
  have hp1 : p.predAbove q.succ = q := by simp [Fin.predAbove, hpq]
  have hp2 : q.succ.succAbove p = p.castSucc :=
    Fin.succAbove_of_castSucc_lt q.succ p (Fin.castSucc_lt_succ_iff.mpr hpq)
  rw [hp1, hp2]

private lemma sum_eq_add_sum_ite_ne {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin n) (f : Fin n → L) :
    ∑ i : Fin n, f i = f j + ∑ i : Fin n, if i = j then 0 else f i := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
  have h2 := (Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then 0 else f i)
    (Finset.mem_univ j)).symm
  rw [ite_eq_left rfl, zero_add] at h2
  rw [h1, h2]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

private lemma sum_ite_ne_eq_sum_succAbove {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin (n + 1)) (f : Fin (n + 1) → L) :
    (∑ i : Fin (n + 1), if i = j then 0 else f i) = ∑ k : Fin n, f (j.succAbove k) := by
  have hsplit : ∑ i : Fin (n + 1), f i = f j + ∑ k : Fin n, f (j.succAbove k) :=
    Fin.sum_univ_succAbove f j
  rw [sum_eq_add_sum_ite_ne j f] at hsplit
  exact add_left_cancel hsplit

private lemma sum_sum_succAbove_eq_triangle {L : Type*} [AddCommGroup L] {n : ℕ}
    (f : Fin (n + 2) → Fin (n + 2) → L) :
    (∑ i : Fin (n + 2), ∑ k : Fin (n + 1), f i (i.succAbove k)) =
      ∑ p : Fin (n + 1), ∑ q ≥ p, (f p.castSucc q.succ + f q.succ p.castSucc) := by
  rw [Fin.sum_sum_eq_sum_triangle_add (f := fun i k ↦ f i (i.succAbove k))]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  have hpq : p ≤ q := Finset.mem_Ici.mp hq
  rw [Fin.succAbove_of_le_castSucc p.castSucc q (Fin.castSucc_le_castSucc_iff.mpr hpq),
    Fin.succAbove_of_castSucc_lt q.succ p (Fin.castSucc_lt_succ_iff.mpr hpq)]

end Helpers

section CombineLemmas

variable {K L : Type*} [Field K] [CharZero K] [NonUnitalCommRing L] [Module K L]

private lemma wronskian_filippov_A2_vanish {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (D : L →ₗ[K] L) (y : Fin (m + 3) → L)
    (x : Fin (m + 2) → L) :
    (∑ k : Fin (m + 3), ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (j : ℕ) + 1) •
      (D (D (x j)) * μ (Fin.cons (y k) (j.removeNth x)) * μ (k.removeNth y))) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnp3 := thm2_4_identity_np3 hμ (j.removeNth x) y
  calc
    (∑ k : Fin (m + 3), (-1 : ℤ) ^ ((k : ℕ) + (j : ℕ) + 1) •
        (D (D (x j)) * μ (Fin.cons (y k) (j.removeNth x)) * μ (k.removeNth y)))
        = (-1 : ℤ) ^ ((j : ℕ) + 1) • (D (D (x j)) * ∑ k : Fin (m + 3), (-1 : ℤ) ^ (k : ℕ) •
            (μ (Fin.cons (y k) (j.removeNth x)) * μ (k.removeNth y))) := by
          rw [Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_assoc (D (D (x j))), mul_smul_comm, smul_smul, ← pow_add,
            add_comm ((j : ℕ) + 1)]
          ring_nf
    _ = 0 := by rw [hnp3, mul_zero, smul_zero]

private lemma wronskian_filippov_A3_vanish {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (D : L →ₗ[K] L) (y : Fin (m + 3) → L)
    (x : Fin (m + 2) → L) :
    (∑ k : Fin (m + 3), ∑ j : Fin (m + 2), ∑ t : Fin (m + 2), if j < t then
      (-1 : ℤ) ^ ((k : ℕ) + 1) •
        (y k * μ (Function.update (Function.update x j (D (x j))) t (D (x t))) *
          μ (k.removeNth y)) else 0) = 0 := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  split_ifs with hjt
  · have hnp1 := thm2_4_identity_np1 hμ y
    let c := μ (Function.update (Function.update x j (D (x j))) t (D (x t)))
    calc
      (∑ k : Fin (m + 3), (-1 : ℤ) ^ ((k : ℕ) + 1) • (y k * c * μ (k.removeNth y)))
          = (-1 : ℤ) • (c * ∑ k : Fin (m + 3),
              (-1 : ℤ) ^ (k : ℕ) • (y k * μ (k.removeNth y))) := by
            rw [Finset.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_right_comm (y k) c, mul_comm (y k * μ (k.removeNth y)) c, mul_smul_comm,
              smul_smul, pow_succ, mul_comm _ (-1 : ℤ)]
      _ = 0 := by rw [hnp1, mul_zero, smul_zero]
  · simp

private lemma wronskian_filippov_A4_vanish {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (D : L →ₗ[K] L) (y : Fin (m + 3) → L)
    (x : Fin (m + 2) → L) :
    (∑ k : Fin (m + 3), ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ∑ t : Fin (m + 2),
      if j < t ∧ j ≠ i ∧ t ≠ i then
        (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (y k) (i.removeNth
          (Function.update (Function.update x j (D (x j))) t (D (x t))))) *
          μ (k.removeNth y)) else 0) = 0 := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  split_ifs with hcond
  · let z := i.removeNth (Function.update (Function.update x j (D (x j))) t (D (x t)))
    have hnp3 := thm2_4_identity_np3 hμ z y
    calc
      (∑ k : Fin (m + 3), (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) •
          (x i * μ (Fin.cons (y k) z) * μ (k.removeNth y)))
          = (-1 : ℤ) ^ (i : ℕ) • (x i * ∑ k : Fin (m + 3), (-1 : ℤ) ^ (k : ℕ) •
              (μ (Fin.cons (y k) z) * μ (k.removeNth y))) := by
            rw [Finset.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_assoc (x i), mul_smul_comm, smul_smul, ← pow_add, add_comm (i : ℕ)]
      _ = 0 := by rw [hnp3, mul_zero, smul_zero]
  · simp

private lemma wronskian_filippov_A5_eq_L2 {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : IsStrongTransposedPoissonNLie μ) (D : L →ₗ[K] L) (y : Fin (m + 3) → L)
    (x : Fin (m + 2) → L) :
    (∑ k : Fin (m + 3), ∑ r : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + 1) •
      (D ((k.removeNth y) r) *
        μ (Fin.cons (D (y k) * μ x) (r.removeNth (k.removeNth y))))) =
    ∑ i : Fin (m + 3), ∑ k : Fin (m + 3), if k = i then 0 else
      (-1 : ℤ) ^ (i : ℕ) • (D (y i) * μ (i.removeNth (Function.update y k (D (y k)))) * μ x) := by
  have hA5 :
      (∑ k : Fin (m + 3), ∑ r : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + 1) •
        (D ((k.removeNth y) r) *
          μ (Fin.cons (D (y k) * μ x) (r.removeNth (k.removeNth y))))) =
      ∑ p : Fin (m + 2), ∑ q ≥ p,
        ((-1 : ℤ) ^ ((p : ℕ) + (q : ℕ) + 1) •
          (D (y q.succ) * μ (Fin.cons (D (y p.castSucc) * μ x)
            (q.removeNth (p.castSucc.removeNth y)))) +
        (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ)) •
          (D (y p.castSucc) * μ (Fin.cons (D (y q.succ) * μ x)
            (q.removeNth (p.castSucc.removeNth y))))) := by
    rw [Fin.sum_sum_eq_sum_triangle_add]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    have hpq : p ≤ q := Finset.mem_Ici.mp hq
    have hs1 : (p.castSucc.removeNth y) q = y q.succ := by
      simp [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc p.castSucc q
        (Fin.castSucc_le_castSucc_iff.mpr hpq)]
    have hs2 : (q.succ.removeNth y) p = y p.castSucc := by
      simp [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt q.succ p
        (Fin.castSucc_lt_succ_iff.mpr hpq)]
    have hrem : p.removeNth (q.succ.removeNth y) = q.removeNth (p.castSucc.removeNth y) :=
      removeNth_removeNth_castSucc_succ y hpq
    rw [hs1, hs2, hrem]
    congr 1
    simp only [Fin.val_succ]
    have hpow : (-1 : ℤ) ^ ((q : ℕ) + 1 + (p : ℕ) + 1) = (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ)) := by
      have : (q : ℕ) + 1 + (p : ℕ) + 1 = (p : ℕ) + (q : ℕ) + 2 := by ring
      rw [this, pow_add]; simp
    rw [hpow]
  have hL2 :
      (∑ i : Fin (m + 3), ∑ k : Fin (m + 3), if k = i then 0 else
        (-1 : ℤ) ^ (i : ℕ) •
          (D (y i) * μ (i.removeNth (Function.update y k (D (y k)))) * μ x)) =
      ∑ p : Fin (m + 2), ∑ q ≥ p,
        ((-1 : ℤ) ^ ((p : ℕ) + (q : ℕ)) •
          (D (y p.castSucc) * μ (Fin.cons (D (y q.succ))
            (q.removeNth (p.castSucc.removeNth y))) * μ x) +
        (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ) + 1) •
          (D (y q.succ) * μ (Fin.cons (D (y p.castSucc))
            (q.removeNth (p.castSucc.removeNth y))) * μ x)) := by
    have h1 : ∀ i : Fin (m + 3), (∑ k : Fin (m + 3), if k = i then 0 else
        (-1 : ℤ) ^ (i : ℕ) •
          (D (y i) * μ (i.removeNth (Function.update y k (D (y k)))) * μ x)) =
        ∑ r : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          (D (y i) * μ (i.removeNth (Function.update y (i.succAbove r)
            (D (y (i.succAbove r))))) * μ x) :=
      fun i ↦ sum_ite_ne_eq_sum_succAbove i _
    simp_rw [h1]
    rw [sum_sum_succAbove_eq_triangle (f := fun i s ↦ (-1 : ℤ) ^ (i : ℕ) •
      (D (y i) * μ (i.removeNth (Function.update y s (D (y s)))) * μ x))]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    have hpq : p ≤ q := Finset.mem_Ici.mp hq
    have hrem : p.removeNth (q.succ.removeNth y) = q.removeNth (p.castSucc.removeNth y) :=
      removeNth_removeNth_castSucc_succ y hpq
    rw [removeNth_update_of_le y hpq, removeNth_update_of_lt y hpq, μ.map_insertNth,
      μ.map_insertNth, ← hrem]
    have hcons₁ : Matrix.vecCons (D (y q.succ)) (p.removeNth (q.succ.removeNth y)) =
        Fin.cons (D (y q.succ)) (p.removeNth (q.succ.removeNth y)) := rfl
    have hcons₂ : Matrix.vecCons (D (y p.castSucc)) (p.removeNth (q.succ.removeNth y)) =
        Fin.cons (D (y p.castSucc)) (p.removeNth (q.succ.removeNth y)) := rfl
    rw [hcons₁, hcons₂]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Fin.val_castSucc, Fin.val_succ, ← pow_add]
    have hpow : (-1 : ℤ) ^ ((q : ℕ) + 1 + (p : ℕ)) = (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ) + 1) := by
      ring_nf
    rw [hpow]
  rw [hA5, hL2]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hsd := prop2_8_strong_diff_eq hμ (μ x) (D (y p.castSucc)) (D (y q.succ))
    (q.removeNth (p.castSucc.removeNth y))
  have hpair :
      -(D (y q.succ) * μ (Fin.cons (D (y p.castSucc) * μ x)
          (q.removeNth (p.castSucc.removeNth y)))) +
        D (y p.castSucc) * μ (Fin.cons (D (y q.succ) * μ x)
          (q.removeNth (p.castSucc.removeNth y))) =
      D (y p.castSucc) * μ (Fin.cons (D (y q.succ)) (q.removeNth (p.castSucc.removeNth y))) * μ x -
        D (y q.succ) * μ (Fin.cons (D (y p.castSucc)) (q.removeNth (p.castSucc.removeNth y))) *
          μ x := by
    rw [mul_comm (D (y p.castSucc)) (μ x), mul_comm (D (y q.succ)) (μ x)]
    have hsd' :
        D (y p.castSucc) *
            μ (Fin.cons (μ x * D (y q.succ)) (q.removeNth (p.castSucc.removeNth y))) -
          D (y q.succ) *
            μ (Fin.cons (μ x * D (y p.castSucc)) (q.removeNth (p.castSucc.removeNth y))) =
        D (y p.castSucc) *
            μ (Fin.cons (D (y q.succ)) (q.removeNth (p.castSucc.removeNth y))) * μ x -
          D (y q.succ) *
            μ (Fin.cons (D (y p.castSucc)) (q.removeNth (p.castSucc.removeNth y))) * μ x := by
      have hsdr :
          D (y p.castSucc) *
              μ (Fin.cons (μ x * D (y q.succ)) (q.removeNth (p.castSucc.removeNth y))) -
            μ x * D (y p.castSucc) *
              μ (Fin.cons (D (y q.succ)) (q.removeNth (p.castSucc.removeNth y))) =
          D (y q.succ) *
              μ (Fin.cons (μ x * D (y p.castSucc)) (q.removeNth (p.castSucc.removeNth y))) -
            μ x * D (y q.succ) *
              μ (Fin.cons (D (y p.castSucc)) (q.removeNth (p.castSucc.removeNth y))) := hsd
      rw [mul_comm (μ x) (D (y p.castSucc)), mul_comm (μ x) (D (y q.succ))] at hsdr
      rw [mul_right_comm (D (y p.castSucc)) (μ x), mul_right_comm (D (y q.succ)) (μ x)] at hsdr
      rw [mul_comm (D (y q.succ)) (μ x), mul_comm (D (y p.castSucc)) (μ x)] at hsdr
      exact sub_eq_sub_iff_sub_eq_sub.mp hsdr
    calc
      -(D (y q.succ) *
            μ (Fin.cons (μ x * D (y p.castSucc)) (q.removeNth (p.castSucc.removeNth y)))) +
          D (y p.castSucc) *
            μ (Fin.cons (μ x * D (y q.succ)) (q.removeNth (p.castSucc.removeNth y)))
          = D (y p.castSucc) * μ (Fin.cons (μ x * D (y q.succ))
              (q.removeNth (p.castSucc.removeNth y))) -
            D (y q.succ) * μ (Fin.cons (μ x * D (y p.castSucc))
              (q.removeNth (p.castSucc.removeNth y))) := by abel
      _ = _ := hsd'
  have hsmul := congrArg (((-1 : ℤ) ^ ((p : ℕ) + (q : ℕ))) • ·) hpair
  simp only [smul_add, smul_neg, sub_eq_add_neg] at hsmul
  simpa only [pow_succ, mul_neg, mul_one, neg_smul] using hsmul

private lemma wronskian_filippov_A6_step {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (D : L →ₗ[K] L) (yk : L) (x : Fin (m + 2) → L)
    (j : Fin (m + 2)) :
    (∑ i : Fin (m + 2), if j = i then 0 else (-1 : ℤ) ^ (i : ℕ) •
      (x i * μ (Fin.cons (D yk) (i.removeNth (Function.update x j (D (x j))))))) =
    (-1 : ℤ) ^ (j : ℕ) • (D yk * μ (Fin.cons (D (x j)) (j.removeNth x))) +
      (-1 : ℤ) ^ ((j : ℕ) + 1) • (D (x j) * μ (Fin.cons (D yk) (j.removeNth x))) := by
  let v : Fin (m + 3) → L := Fin.cons (D yk) (Function.update x j (D (x j)))
  have hnp1 := thm2_4_identity_np1 hμ v
  rw [Fin.sum_univ_succ] at hnp1
  simp only [v, Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, removeNth_zero_cons,
    Fin.val_succ, Fin.cons_succ, removeNth_succ_cons] at hnp1
  have hsplit : (∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
      (Function.update x j (D (x j)) i *
        μ (Fin.cons (D yk) (i.removeNth (Function.update x j (D (x j))))))) =
      (-1 : ℤ) ^ ((j : ℕ) + 1) • (D (x j) * μ (Fin.cons (D yk) (j.removeNth x))) +
      ∑ i : Fin (m + 2), if j = i then 0 else
        (-1 : ℤ) ^ ((i : ℕ) + 1) •
          (x i * μ (Fin.cons (D yk) (i.removeNth (Function.update x j (D (x j)))))) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · have hj_rem : j.removeNth (Function.update x j (D (x j))) = j.removeNth x := by
        ext r; simp [Fin.removeNth_apply, Fin.succAbove_ne]
      rw [Function.update_self, hj_rem]
    · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if j = i then (0 : L) else _)
        (Finset.mem_univ j), ite_eq_left rfl, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      rw [ite_eq_right hij.symm, Function.update_of_ne hij]
  have hnegs : (∑ i : Fin (m + 2), if j = i then 0 else
      (-1 : ℤ) ^ ((i : ℕ) + 1) •
        (x i * μ (Fin.cons (D yk) (i.removeNth (Function.update x j (D (x j))))))) =
      -(∑ i : Fin (m + 2), if j = i then 0 else
        (-1 : ℤ) ^ (i : ℕ) •
          (x i * μ (Fin.cons (D yk) (i.removeNth (Function.update x j (D (x j))))))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [neg_zero]
    · simp only [pow_succ, mul_neg, mul_one, neg_smul]
  rw [hsplit, hnegs] at hnp1
  have hupd_eq : μ (Function.update x j (D (x j))) =
      (-1 : ℤ) ^ (j : ℕ) • μ (Fin.cons (D (x j)) (j.removeNth x)) := by
    have h := μ.neg_one_pow_smul_map_insertNth j (D (x j)) (j.removeNth x)
    have hc :
        Matrix.vecCons (D (x j)) (j.removeNth x) = Fin.cons (D (x j)) (j.removeNth x) := rfl
    rw [hc, Fin.insertNth_removeNth] at h
    calc
      μ (Function.update x j (D (x j)))
          = (-1 : ℤ) ^ (j : ℕ) • ((-1 : ℤ) ^ (j : ℕ) • μ (Function.update x j (D (x j)))) := by
            rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨j, rfl⟩, one_smul]
      _ = (-1 : ℤ) ^ (j : ℕ) • μ (Fin.cons (D (x j)) (j.removeNth x)) := by rw [← h]
  rw [hupd_eq, mul_smul_comm] at hnp1
  calc
    (∑ i : Fin (m + 2), if j = i then 0 else (-1 : ℤ) ^ (i : ℕ) •
        (x i * μ (Fin.cons (D yk) (i.removeNth (Function.update x j (D (x j)))))))
        = (∑ i : Fin (m + 2), if j = i then 0 else (-1 : ℤ) ^ (i : ℕ) •
            (x i * μ (Fin.cons (D yk) (i.removeNth (Function.update x j (D (x j))))))) + 0 :=
          (add_zero _).symm
    _ = (∑ i : Fin (m + 2), if j = i then 0 else (-1 : ℤ) ^ (i : ℕ) •
          (x i * μ (Fin.cons (D yk) (i.removeNth (Function.update x j (D (x j))))))) +
        ((-1 : ℤ) ^ (j : ℕ) • (D yk * μ (Fin.cons (D (x j)) (j.removeNth x))) +
          ((-1 : ℤ) ^ ((j : ℕ) + 1) • (D (x j) * μ (Fin.cons (D yk) (j.removeNth x))) +
            -(∑ i : Fin (m + 2), if j = i then 0 else (-1 : ℤ) ^ (i : ℕ) •
              (x i * μ (Fin.cons (D yk)
                (i.removeNth (Function.update x j (D (x j))))))))) := by
          rw [hnp1]
    _ = (-1 : ℤ) ^ (j : ℕ) • (D yk * μ (Fin.cons (D (x j)) (j.removeNth x))) +
          (-1 : ℤ) ^ ((j : ℕ) + 1) • (D (x j) * μ (Fin.cons (D yk) (j.removeNth x))) := by abel

private lemma wronskian_filippov_A7_simp {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (D : L →ₗ[K] L) (y : Fin (m + 3) → L)
    (x : Fin (m + 2) → L) :
    (∑ k : Fin (m + 3), ∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
      (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + (j : ℕ)) • (D ((k.removeNth y) r) *
        μ (Fin.cons (D (x j) * μ (Fin.cons (y k) (j.removeNth x)))
          (r.removeNth (k.removeNth y))))) =
    ∑ i : Fin (m + 3), ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
      (D (y i) * μ (Fin.cons (D (x j) * μ (i.removeNth y)) (j.removeNth x))) := by
  conv_lhs =>
    arg 2
    ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hreidx :
      (∑ k : Fin (m + 3), ∑ r : Fin (m + 2),
        (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + (j : ℕ)) • (D ((k.removeNth y) r) *
          μ (Fin.cons (D (x j) * μ (Fin.cons (y k) (j.removeNth x)))
            (r.removeNth (k.removeNth y))))) =
      ∑ i : Fin (m + 3), ∑ s : Fin (m + 2),
        (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) • (D (y i) * ((-1 : ℤ) ^ (s : ℕ) •
          μ (Fin.cons (D (x j) * μ (Fin.cons ((i.removeNth y) s) (j.removeNth x)))
            (s.removeNth (i.removeNth y))))) := by
    rw [Fin.sum_sum_eq_sum_triangle_add, Fin.sum_sum_eq_sum_triangle_add]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    have hpq : p ≤ q := Finset.mem_Ici.mp hq
    have hs1 : (p.castSucc.removeNth y) q = y q.succ := by
      simp [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc p.castSucc q
        (Fin.castSucc_le_castSucc_iff.mpr hpq)]
    have hs2 : (q.succ.removeNth y) p = y p.castSucc := by
      simp [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt q.succ p
        (Fin.castSucc_lt_succ_iff.mpr hpq)]
    have hrem : p.removeNth (q.succ.removeNth y) = q.removeNth (p.castSucc.removeNth y) :=
      removeNth_removeNth_castSucc_succ y hpq
    rw [hs1, hs2, hrem]
    simp only [mul_smul_comm, smul_smul, Fin.val_castSucc, Fin.val_succ, ← pow_add]
    have hpa : (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ) + (j : ℕ)) =
        (-1 : ℤ) ^ ((q : ℕ) + 1 + (j : ℕ) + 1 + (p : ℕ)) := by
      have hexp :
          (q : ℕ) + 1 + (j : ℕ) + 1 + (p : ℕ) = (p : ℕ) + (q : ℕ) + (j : ℕ) + 2 := by ring
      have hsq : (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ) + (j : ℕ) + 2) =
          (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ) + (j : ℕ)) := by
        rw [pow_add]; norm_num
      rw [hexp, hsq]
    have hpb : (-1 : ℤ) ^ ((q : ℕ) + 1 + (p : ℕ) + (j : ℕ)) =
        (-1 : ℤ) ^ ((p : ℕ) + (j : ℕ) + 1 + (q : ℕ)) := by ring_nf
    rw [hpa, hpb, add_comm]
  rw [hreidx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.smul_sum, ← Finset.mul_sum,
    thm2_4_identity_np2 hμ (D (x j)) (j.removeNth x) (i.removeNth y)]

private lemma wronskian_filippov_A6_add_A7 {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : IsStrongTransposedPoissonNLie μ) (D : L →ₗ[K] L) (y : Fin (m + 3) → L)
    (x : Fin (m + 2) → L) :
    (∑ k : Fin (m + 3), ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if j = i then 0 else
      (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (D (y k))
        (i.removeNth (Function.update x j (D (x j))))) * μ (k.removeNth y))) +
    (∑ k : Fin (m + 3), ∑ r : Fin (m + 2), ∑ j : Fin (m + 2),
      (-1 : ℤ) ^ ((k : ℕ) + (r : ℕ) + (j : ℕ)) • (D ((k.removeNth y) r) *
        μ (Fin.cons (D (x j) * μ (Fin.cons (y k) (j.removeNth x)))
          (r.removeNth (k.removeNth y))))) =
    ∑ i : Fin (m + 3), ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
      (D (x j) * μ (Fin.cons (D (y i) * μ (i.removeNth y)) (j.removeNth x))) := by
  have hA6 :
      (∑ k : Fin (m + 3), ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if j = i then 0 else
        (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (D (y k))
          (i.removeNth (Function.update x j (D (x j))))) * μ (k.removeNth y))) =
      ∑ i : Fin (m + 3), ∑ j : Fin (m + 2),
        ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
          (D (y i) * μ (Fin.cons (D (x j)) (j.removeNth x)) * μ (i.removeNth y)) +
        (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
          (D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) * μ (i.removeNth y))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep := wronskian_filippov_A6_step hμ.isTransposedPoissonNLie D (y k) x j
    have hscaled := congrArg (fun u ↦ (-1 : ℤ) ^ (k : ℕ) • (u * μ (k.removeNth y))) hstep
    rw [Finset.sum_mul, Finset.smul_sum, add_mul, smul_add] at hscaled
    calc
      (∑ i : Fin (m + 2), if j = i then 0 else
          (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) • (x i * μ (Fin.cons (D (y k))
            (i.removeNth (Function.update x j (D (x j))))) * μ (k.removeNth y)))
          = ∑ i : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) •
              ((if j = i then 0 else (-1 : ℤ) ^ (i : ℕ) • (x i * μ (Fin.cons (D (y k))
                (i.removeNth (Function.update x j (D (x j))))))) * μ (k.removeNth y)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs
            · simp
            · rw [smul_mul_assoc, smul_smul, ← pow_add]
      _ = _ := by
            rw [hscaled]
            simp only [smul_mul_assoc, smul_smul, ← pow_add, add_assoc]
  rw [hA6, wronskian_filippov_A7_simp hμ.isTransposedPoissonNLie D y x, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsd := prop2_8_strong_diff_eq hμ (μ (i.removeNth y)) (D (y i)) (D (x j)) (j.removeNth x)
  have hpair :
      D (y i) * μ (Fin.cons (D (x j)) (j.removeNth x)) * μ (i.removeNth y) -
        D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) * μ (i.removeNth y) -
        D (y i) * μ (Fin.cons (D (x j) * μ (i.removeNth y)) (j.removeNth x)) =
      -(D (x j) * μ (Fin.cons (D (y i) * μ (i.removeNth y)) (j.removeNth x))) := by
    rw [mul_comm (D (x j)) (μ (i.removeNth y)), mul_comm (D (y i)) (μ (i.removeNth y))]
    have hsd1 :
        μ (i.removeNth y) * D (y i) * μ (Fin.cons (D (x j)) (j.removeNth x)) =
          D (y i) * μ (Fin.cons (D (x j)) (j.removeNth x)) * μ (i.removeNth y) := by
      rw [mul_comm (μ (i.removeNth y)) (D (y i)), mul_right_comm]
    have hsd2 :
        μ (i.removeNth y) * D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) =
          D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) * μ (i.removeNth y) := by
      rw [mul_comm (μ (i.removeNth y)) (D (x j)), mul_right_comm]
    rw [hsd1, hsd2] at hsd
    have hz : D (y i) * μ (Fin.cons (μ (i.removeNth y) * D (x j)) (j.removeNth x)) -
        D (y i) * μ (Fin.cons (D (x j)) (j.removeNth x)) * μ (i.removeNth y) =
        D (x j) * μ (Fin.cons (μ (i.removeNth y) * D (y i)) (j.removeNth x)) -
          D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) * μ (i.removeNth y) := hsd
    calc
      D (y i) * μ (Fin.cons (D (x j)) (j.removeNth x)) * μ (i.removeNth y) -
          D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) * μ (i.removeNth y) -
          D (y i) * μ (Fin.cons (μ (i.removeNth y) * D (x j)) (j.removeNth x))
          = -(D (y i) * μ (Fin.cons (μ (i.removeNth y) * D (x j)) (j.removeNth x)) -
              D (y i) * μ (Fin.cons (D (x j)) (j.removeNth x)) * μ (i.removeNth y)) -
              D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) * μ (i.removeNth y) := by abel
      _ = -(D (x j) * μ (Fin.cons (μ (i.removeNth y) * D (y i)) (j.removeNth x)) -
              D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) * μ (i.removeNth y)) -
            D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) * μ (i.removeNth y) := by rw [hz]
      _ = -(D (x j) * μ (Fin.cons (μ (i.removeNth y) * D (y i)) (j.removeNth x))) := by abel
  have hsmul := congrArg (((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) • ·) hpair
  simp only [sub_eq_add_neg, smul_add, smul_neg, add_assoc] at hsmul
  have hneg : ∀ z : L, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) • z =
      -((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) • z) := fun z ↦ by
    simp only [pow_succ, mul_neg, mul_one, neg_smul]
  have h1 := hneg (D (x j) * μ (Fin.cons (D (y i)) (j.removeNth x)) * μ (i.removeNth y))
  have h2 := hneg (D (y i) * μ (Fin.cons (D (x j) * μ (i.removeNth y)) (j.removeNth x)))
  have h3 := hneg (D (x j) * μ (Fin.cons (D (y i) * μ (i.removeNth y)) (j.removeNth x)))
  rw [h1, h2, h3, add_assoc]
  exact hsmul

end CombineLemmas

section MainFilippovLift

variable {K L : Type*} [Field K] [CharZero K] [NonUnitalCommRing L] [Module K L]
  [IsScalarTower K L L] [SMulCommClass K L L]

/-- Filippov lifting for Wronskian brackets: for any strong transposed Poisson `(m + 2)`-Lie
algebra `(L, *, μ)` over a characteristic-zero field `K` and any common derivation `D` of
`(L, *)` and `(L, μ)`, the Wronskian lift `μ.wronskianLift D` is a Filippov `(m + 3)`-Lie
bracket on `L`. -/
theorem thm3_4_wronskian_isNLieBracket {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : IsStrongTransposedPoissonNLie μ) {D : L →ₗ[K] L} (hD_mul : D.IsMulDerivation)
    (hD_lie : μ.IsNLieDerivation D) :
    (μ.wronskianLift D).IsNLieBracket := by
  intro y x
  rw [wronskian_filippov_lhs_expand hD_mul hD_lie y x,
    wronskian_filippov_rhs_expand hμ.isTransposedPoissonNLie hD_mul hD_lie y x,
    wronskian_filippov_A2_vanish hμ.isTransposedPoissonNLie D y x,
    wronskian_filippov_A3_vanish hμ.isTransposedPoissonNLie D y x,
    wronskian_filippov_A4_vanish hμ.isTransposedPoissonNLie D y x,
    add_zero, add_zero, add_zero,
    wronskian_filippov_A5_eq_L2 hμ D y x]
  have hA1 :
      (∑ k : Fin (m + 3), (-1 : ℤ) ^ (k : ℕ) • (D (D (y k)) * μ x * μ (k.removeNth y))) =
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (D (D (y i)) * μ (i.removeNth y) * μ x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_right_comm (D (D (y i))) (μ x) (μ (i.removeNth y))]
  rw [hA1, ← wronskian_filippov_A6_add_A7 hμ D y x]
  abel

end MainFilippovLift

end Papers.arxiv_2312_04010
