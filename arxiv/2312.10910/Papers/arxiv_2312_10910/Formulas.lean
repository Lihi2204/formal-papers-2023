module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin O'Bryant, "Bounds for Greedy
   $B_h$-Sets", arXiv:2312.10910, https://arxiv.org/abs/2312.10910, DOI:
   https://doi.org/10.37236/12977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2312_10910.Defs

/-!
# Explicit Formulas for $\gamma_2, \gamma_3, \gamma_4$ and Conjectural Formula for $\gamma_5$

This module formalizes Section 2, Section 4 (including the conjectural
quasi-polynomial formula for $\gamma_5(h)$), and Appendix A of Kevin
O'Bryant's *Bounds for Greedy $B_h$-Sets* (`arXiv:2312.10910`), following the odometer-mex method:
* $\gamma_2(h) = h + 1$,
* $\gamma_3(h) = h^2 + h + 1$,
* $\gamma_4(h) = h^2 \lfloor (h + 3) / 2 \rfloor + \lfloor (3h + 2) / 2 \rfloor$,
* Section 4 conjectural formula `greedyBhFiveConjecturalFormula` and predicate
  `GreedyBhFiveConjecture`, with integrality, certified values for $h = 1, 2$, and the conditional
  $\frac{1}{3} h^4 + O(h^3)$ corollary.

## Main declarations

* `Papers.arxiv_2312_10910.greedyBhSeq_two`: $\gamma_2(h) = h + 1$ for $h \ge 1$.
* `Papers.arxiv_2312_10910.greedyBhSeq_three`: $\gamma_3(h) = h^2 + h + 1$ for $h \ge 1$.
* `Papers.arxiv_2312_10910.greedyBhSeq_four`:
  $\gamma_4(h) = h^2 \lfloor (h + 3) / 2 \rfloor + \lfloor (3h + 2) / 2 \rfloor$ for $h \ge 1$.
* `Papers.arxiv_2312_10910.greedyBhFiveConjecturalFormula`,
  `Papers.arxiv_2312_10910.GreedyBhFiveConjecture`,
  `Papers.arxiv_2312_10910.exists_nat_eq_greedyBhFiveConjecturalFormula`,
  `Papers.arxiv_2312_10910.greedyBhSeq_five_eq_conjecturalFormula_one`,
  `Papers.arxiv_2312_10910.greedyBhSeq_five_eq_conjecturalFormula_two`,
  `Papers.arxiv_2312_10910.greedyBhSeq_five_asymptotic_of_conjecture`: Section 4 conjecture for
  $\gamma_5(h)$ (OEIS A369818) and its unconditionally proved structural properties.

## Source correspondence

* Section 1 (`main.tex` line 122): certified $h = 2$ row values (`greedyBhSeq_two_five` through
  `greedyBhSeq_two_nine`).
* Section 2 (`\label{lem:formulas}`, `main.tex` lines 207–210) and Section 4 (`main.tex` lines
  260–289): `greedyBhSeq_two`, `greedyBhSeq_three`, `greedyBhSeq_four`,
  `greedyBhFiveConjecturalFormula`, `GreedyBhFiveConjecture`.
* Appendix A.1 (`\label{sec:appendix}`, `main.tex` lines 745–751): `greedyBhSeq_two`.
* Appendix A.2 (`main.tex` lines 753–778): `greedyBhSeq_three`.
* Appendix A.3 (`main.tex` lines 779–881): `greedyBhSeq_four`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2312_10910

section SmallFormulas

/-- Signed-coefficient criterion for `greedyBhForbidden h k`: a natural number `x` lies in
$F^{(k)}(h)$ if there exist `r ∈ [1, h]` and signed integer coefficients `d : Fin k → ℤ` whose
positive parts sum to at most `h` and whose negative-part magnitudes sum to at most `h - r`
satisfying `(r : ℤ) * x = ∑ i, d i * greedyBhSeq h (i.1 + 1)`. -/
lemma mem_greedyBhForbidden_of_signed {h k x : ℕ} {r : ℕ} (hr1 : 1 ≤ r)
    (hrh : r ≤ h) (d : Fin k → ℤ)
    (hpos : ∑ i : Fin k, (if 0 < d i then d i else 0) ≤ (h : ℤ))
    (hneg : ∑ i : Fin k, (if d i < 0 then -d i else 0) ≤ ((h - r : ℕ) : ℤ))
    (heq : (r : ℤ) * (x : ℤ) = ∑ i : Fin k, d i * (greedyBhSeq h (i.1 + 1) : ℤ)) :
    x ∈ greedyBhForbidden h k := by
  let m : Fin k → ℕ := fun i ↦ if 0 < d i then (d i).toNat else 0
  let m' : Fin k → ℕ := fun i ↦ if d i < 0 then (-d i).toNat else 0
  have hm_sum : ∑ i, m i ≤ h := by
    have hcast : ((∑ i : Fin k, m i : ℕ) : ℤ) = ∑ i : Fin k, (if 0 < d i then d i else 0) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [m]
      split_ifs with hdi
      · exact Int.toNat_of_nonneg (le_of_lt hdi)
      · simp
    omega
  have hm'_sum : ∑ i, m' i ≤ h - r := by
    have hcast : ((∑ i : Fin k, m' i : ℕ) : ℤ) =
        ∑ i : Fin k, (if d i < 0 then -d i else 0) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [m']
      split_ifs with hdi
      · exact Int.toNat_of_nonneg (by omega)
      · simp
    omega
  refine ⟨r, ⟨hr1, hrh⟩, m, m', hm_sum, hm'_sum, ?_⟩
  have hdiff (i : Fin k) : ((m i : ℚ) - (m' i : ℚ)) = (d i : ℚ) := by
    have hZ : ((m i : ℤ) - (m' i : ℤ)) = d i := by
      dsimp [m, m']
      split_ifs with h1 h2
      · omega
      · rw [Int.toNat_of_nonneg (le_of_lt h1)]; omega
      · rw [Int.toNat_of_nonneg (by omega)]; omega
      · omega
    exact_mod_cast hZ
  have hq : (r : ℚ) * (x : ℚ) =
      ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) := by
    have hqZ : (r : ℚ) * (x : ℚ) = ∑ i : Fin k, (d i : ℚ) * (greedyBhSeq h (i.1 + 1) : ℚ) := by
      exact_mod_cast heq
    rw [hqZ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdiff i, mul_comm]
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr1
  field_simp [hr_pos.ne']
  rw [mul_comm (x : ℚ) (r : ℚ)]
  exact hq

/-- For every integer $h \ge 1$, the second positive element of the greedy $B_h$-set is
$\gamma_2(h) = h + 1$. -/
theorem greedyBhSeq_two {h : ℕ} (hh : 1 ≤ h) : greedyBhSeq h 2 = h + 1 := by
  rw [greedyBhSeq_succ_eq_mex hh 1]
  refine setMex_eq_of_notMem_of_min ?_ ?_
  · rintro ⟨r, hr, m, m', hm, hm', hq⟩
    have hr1 : 1 ≤ r := hr.1
    have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr1
    have hsum : (r : ℚ) * ((h + 1 : ℕ) : ℚ) =
        (greedyBhSeq h 1 : ℚ) * ((m 0 : ℚ) - (m' 0 : ℚ)) := by
      rw [hq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, zero_add, Finset.sum_singleton]
      field_simp [hr_pos.ne']
    rw [greedyBhSeq_one hh] at hsum
    have hsum_z : (r : ℤ) * ((h : ℤ) + 1) = (m 0 : ℤ) - (m' 0 : ℤ) := by
      have hq' : ((r : ℤ) * ((h : ℤ) + 1) : ℚ) = (((m 0 : ℤ) - (m' 0 : ℤ)) : ℚ) := by
        push_cast at hsum ⊢
        linarith
      exact_mod_cast hq'
    have hm0 : m 0 ≤ h := by simpa using hm
    have hm'0 : m' 0 ≤ h - r := by simpa using hm'
    have hbound : (m 0 : ℤ) - (m' 0 : ℤ) ≤ h := by omega
    have hleft : (h : ℤ) + 1 ≤ (r : ℤ) * ((h : ℤ) + 1) := by nlinarith
    omega
  · intro x hx
    refine mem_greedyBhForbidden_of_signed (le_refl 1) hh (fun _ ↦ (x : ℤ)) ?_ ?_ ?_
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      split_ifs <;> omega
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      split_ifs <;> omega
    · simp [greedyBhSeq_one hh]

/-- For every integer $h \ge 1$, the third positive element of the greedy $B_h$-set is
$\gamma_3(h) = h^2 + h + 1$. -/
theorem greedyBhSeq_three {h : ℕ} (hh : 1 ≤ h) : greedyBhSeq h 3 = h ^ 2 + h + 1 := by
  rw [greedyBhSeq_succ_eq_mex hh 2]
  refine setMex_eq_of_notMem_of_min ?_ ?_
  · rintro ⟨r, hr, m, m', hm, hm', hq⟩
    have hr1 : 1 ≤ r := hr.1
    have hrh : r ≤ h := hr.2
    have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr1
    have hq_z : (r : ℤ) * ((h ^ 2 + h + 1 : ℕ) : ℤ) =
        ((m 0 : ℤ) - (m' 0 : ℤ)) + (h + 1 : ℤ) * ((m 1 : ℤ) - (m' 1 : ℤ)) := by
      have h1 : (r : ℚ) * ((h ^ 2 + h + 1 : ℕ) : ℚ) =
          ∑ i : Fin 2, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) := by
        rw [hq]; field_simp [hr_pos.ne']
      rw [Fin.sum_univ_two] at h1
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, Nat.one_mod,
        greedyBhSeq_one hh, greedyBhSeq_two hh] at h1
      have h2 : ((r : ℤ) * ((h ^ 2 + h + 1 : ℕ) : ℤ) : ℚ) =
          (((m 0 : ℤ) - (m' 0 : ℤ)) + ((h : ℤ) + 1) * ((m 1 : ℤ) - (m' 1 : ℤ)) : ℚ) := by
        push_cast at h1 ⊢
        linarith
      exact_mod_cast h2
    have hm_le : m 0 + m 1 ≤ h := by simpa [Fin.sum_univ_two] using hm
    have hm'_le : m' 0 + m' 1 ≤ h - r := by simpa [Fin.sum_univ_two] using hm'
    have hupper : ((m 0 : ℤ) - (m' 0 : ℤ)) + ((h : ℤ) + 1) * ((m 1 : ℤ) - (m' 1 : ℤ)) ≤
        (h : ℤ) * ((h : ℤ) + 1) := by
      have h1 : (m 0 : ℤ) - (m' 0 : ℤ) ≤ (m 0 : ℤ) := by omega
      have h2 : ((h : ℤ) + 1) * ((m 1 : ℤ) - (m' 1 : ℤ)) ≤ ((h : ℤ) + 1) * (m 1 : ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h3 : (m 0 : ℤ) + ((h : ℤ) + 1) * (m 1 : ℤ) ≤ (h : ℤ) * ((h : ℤ) + 1) := by
        have : (m 0 : ℤ) ≤ (h : ℤ) - (m 1 : ℤ) := by omega
        nlinarith
      linarith
    have htarget : ((h ^ 2 + h + 1 : ℕ) : ℤ) = (h : ℤ) * ((h : ℤ) + 1) + 1 := by
      push_cast; ring
    rw [htarget] at hq_z
    have hge1 : (h : ℤ) * ((h : ℤ) + 1) + 1 ≤ (r : ℤ) * ((h : ℤ) * ((h : ℤ) + 1) + 1) := by
      nlinarith
    omega
  · intro x hx
    let q : ℕ := (x + h - 1) / (h + 1)
    have hq_le : q ≤ h := by
      have h1 : x + h - 1 < (h + 1) * (h + 1) := by
        have hlt : x ≤ h ^ 2 + h := by omega
        have hsub : x + h - 1 ≤ x + h := Nat.sub_le _ _
        nlinarith
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h1)
    let rem : ℤ := (x : ℤ) - (q : ℤ) * ((h : ℤ) + 1)
    have hrem_lo : 1 - (h : ℤ) ≤ rem := by
      have hdiv : q * (h + 1) ≤ x + h - 1 := Nat.div_mul_le_self (x + h - 1) (h + 1)
      have hxh : 1 ≤ x + h := by omega
      have hdiv_z : (q : ℤ) * ((h : ℤ) + 1) ≤ (x : ℤ) + (h : ℤ) - 1 := by
        zify [hxh] at hdiv
        linarith
      dsimp [rem]
      linarith
    have hrem_hi : rem ≤ (h : ℤ) - (q : ℤ) := by
      by_cases hqh : q = h
      · have hq_z : (q : ℤ) = (h : ℤ) := by exact_mod_cast hqh
        have hx_le : (x : ℤ) ≤ (h : ℤ) * ((h : ℤ) + 1) := by
          have : x ≤ h ^ 2 + h := by omega
          exact_mod_cast (by nlinarith : x ≤ h * (h + 1))
        dsimp [rem]
        rw [hq_z]
        linarith
      · have hq_lt : q + 1 ≤ h := by omega
        have hlt_mul : x + h - 1 < (h + 1) * (q + 1) :=
          Nat.lt_mul_div_succ (x + h - 1) (Nat.succ_pos h)
        have hxh : 1 ≤ x + h := by omega
        have h1 : (x : ℤ) + (h : ℤ) - 1 < ((h : ℤ) + 1) * ((q : ℤ) + 1) := by
          zify [hxh] at hlt_mul
          linarith
        have h2 : ((q : ℤ) + 1) ≤ (h : ℤ) := by exact_mod_cast hq_lt
        dsimp [rem]
        linarith
    let d : Fin 2 → ℤ := ![rem, (q : ℤ)]
    refine mem_greedyBhForbidden_of_signed (le_refl 1) hh d ?_ ?_ ?_
    · rw [Fin.sum_univ_two]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hq_le_z : (q : ℤ) ≤ (h : ℤ) := by exact_mod_cast hq_le
      have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
      split_ifs <;> omega
    · rw [Fin.sum_univ_two]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
      have hh_pos : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
      have hsub_z : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := Int.ofNat_sub hh
      rw [hsub_z]
      split_ifs <;> omega
    · rw [Fin.sum_univ_two]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, zero_add, Nat.one_mod, greedyBhSeq_one hh, greedyBhSeq_two hh]
      dsimp [rem]
      ring

private def odoImg (h : ℕ) (v : ℤ × ℤ × ℤ) : ℤ :=
  v.1 + v.2.1 * ((h : ℤ) + 1) + v.2.2 * ((h : ℤ) ^ 2 + (h : ℤ) + 1)

private def odoLt (v w : ℤ × ℤ × ℤ) : Prop :=
  v.2.2 < w.2.2 ∨ (v.2.2 = w.2.2 ∧ (v.2.1 < w.2.1 ∨ (v.2.1 = w.2.1 ∧ v.1 < w.1)))

private def odoLe (v w : ℤ × ℤ × ℤ) : Prop :=
  odoLt v w ∨ v = w

private instance (v w : ℤ × ℤ × ℤ) : Decidable (odoLt v w) :=
  inferInstanceAs (Decidable
    (v.2.2 < w.2.2 ∨ (v.2.2 = w.2.2 ∧ (v.2.1 < w.2.1 ∨ (v.2.1 = w.2.1 ∧ v.1 < w.1)))))

private instance (v w : ℤ × ℤ × ℤ) : Decidable (odoLe v w) :=
  inferInstanceAs (Decidable (odoLt v w ∨ v = w))

private lemma odoLt_irrefl {v : ℤ × ℤ × ℤ} : ¬ odoLt v v := by
  dsimp [odoLt]; omega

private lemma odoLt_of_lt_of_le {u v w : ℤ × ℤ × ℤ} (h1 : odoLt u v) (h2 : odoLe v w) :
    odoLt u w := by
  rcases h2 with h2 | rfl
  · dsimp [odoLt] at h1 h2 ⊢; omega
  · exact h1

private lemma odoLe_of_lt {v w : ℤ × ℤ × ℤ} (h : odoLt v w) : odoLe v w :=
  Or.inl h

private lemma mem_greedyBhForbidden_three_of_bounds {h x : ℕ} (hh : 1 ≤ h)
    (d₁ d₂ d₃ : ℤ)
    (hpos : max d₁ 0 + max d₂ 0 + max d₃ 0 ≤ (h : ℤ))
    (hneg : max (-d₁) 0 + max (-d₂) 0 + max (-d₃) 0 ≤ (h : ℤ) - 1)
    (heq : (x : ℤ) = odoImg h (d₁, d₂, d₃)) :
    x ∈ greedyBhForbidden h 3 := by
  let d : Fin 3 → ℤ := ![d₁, d₂, d₃]
  have hd0 : d 0 = d₁ := rfl
  have hd1 : d 1 = d₂ := rfl
  have hd2 : d 2 = d₃ := rfl
  refine mem_greedyBhForbidden_of_signed (le_refl 1) hh d ?_ ?_ ?_
  · rw [Fin.sum_univ_three, hd0, hd1, hd2]
    omega
  · rw [Fin.sum_univ_three, hd0, hd1, hd2, Int.ofNat_sub hh]
    omega
  · rw [Fin.sum_univ_three, hd0, hd1, hd2]
    simp only [Fin.val_zero, zero_add, Fin.val_one, Fin.val_two,
      greedyBhSeq_one hh, greedyBhSeq_two hh, greedyBhSeq_three hh]
    dsimp [odoImg] at heq
    push_cast
    linarith

private def inDelta (h : ℕ) (v : ℤ × ℤ × ℤ) : Prop :=
  0 ≤ v.2.2 ∧ v.2.2 ≤ ((h : ℤ) + 1) / 2 ∧
    -((h : ℤ) - v.2.2) ≤ v.2.1 ∧ -((h : ℤ) - 1) ≤ v.2.1 ∧ v.2.1 ≤ (h : ℤ) - v.2.2 ∧
    -((h : ℤ) - 1 - max (-v.2.1) 0) ≤ v.1 ∧ v.1 ≤ (h : ℤ) - v.2.2 - max v.2.1 0

private instance (h : ℕ) (v : ℤ × ℤ × ℤ) : Decidable (inDelta h v) :=
  inferInstanceAs (Decidable
    (0 ≤ v.2.2 ∧ v.2.2 ≤ ((h : ℤ) + 1) / 2 ∧
      -((h : ℤ) - v.2.2) ≤ v.2.1 ∧ -((h : ℤ) - 1) ≤ v.2.1 ∧ v.2.1 ≤ (h : ℤ) - v.2.2 ∧
      -((h : ℤ) - 1 - max (-v.2.1) 0) ≤ v.1 ∧ v.1 ≤ (h : ℤ) - v.2.2 - max v.2.1 0))

private def odoEnd (h : ℕ) : ℤ × ℤ × ℤ :=
  (0, (h : ℤ) / 2, ((h : ℤ) + 1) / 2)

private lemma inDelta_zero {h : ℕ} (hh : 1 ≤ h) : inDelta h (0, 0, 0) := by
  dsimp [inDelta]; omega

private lemma odoLe_odoEnd {h : ℕ} {v : ℤ × ℤ × ℤ} (hv : inDelta h v) :
    odoLe v (odoEnd h) := by
  dsimp [inDelta] at hv
  dsimp [odoLe, odoLt, odoEnd]
  rcases v with ⟨d₁, d₂, d₃⟩
  simp only [Prod.mk.injEq]
  dsimp at hv ⊢
  omega

private def deltaBox (h : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(h : ℤ)) h ×ˢ Finset.Icc (-(h : ℤ)) h ×ˢ Finset.Icc 0 ((h : ℤ) + 1)

private lemma inDelta_mem_deltaBox {h : ℕ} {v : ℤ × ℤ × ℤ} (hv : inDelta h v) :
    v ∈ deltaBox h := by
  dsimp [inDelta] at hv
  simp only [deltaBox, Finset.mem_product, Finset.mem_Icc]
  omega

private def next3 (h : ℕ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let d₁ := v.1
  let d₂ := v.2.1
  let d₃ := v.2.2
  if d₁ < (h : ℤ) - d₃ - max d₂ 0 then
    (d₁ + 1, d₂, d₃)
  else if d₂ < (h : ℤ) - d₃ then
    (-((h : ℤ) - 1 - max (-(d₂ + 1)) 0), d₂ + 1, d₃)
  else
    (-d₃, -((h : ℤ) - d₃ - 1), d₃ + 1)

private lemma inDelta_next3 {h : ℕ} (hh : 2 ≤ h) {v : ℤ × ℤ × ℤ}
    (hv : inDelta h v) (hlt : odoLt v (odoEnd h)) :
    inDelta h (next3 h v) := by
  dsimp [inDelta] at hv ⊢
  dsimp [odoLt, odoEnd] at hlt
  rcases v with ⟨d₁, d₂, d₃⟩
  dsimp [next3] at hv hlt ⊢
  split_ifs <;> dsimp <;> omega

private lemma odoLt_next3 {h : ℕ} (v : ℤ × ℤ × ℤ) : odoLt v (next3 h v) := by
  rcases v with ⟨d₁, d₂, d₃⟩
  dsimp [odoLt, next3]
  split_ifs <;> dsimp <;> omega

private lemma odoImg_next3_le {h : ℕ} (hh : 2 ≤ h) {v : ℤ × ℤ × ℤ}
    (hv : inDelta h v) (hlt : odoLt v (odoEnd h)) :
    odoImg h (next3 h v) ≤ odoImg h v + 1 := by
  dsimp [inDelta] at hv
  dsimp [odoLt, odoEnd] at hlt
  rcases v with ⟨d₁, d₂, d₃⟩
  dsimp [next3, odoImg] at hv hlt ⊢
  split_ifs with h1 h2
  · linarith
  · have hd1 : d₁ = (h : ℤ) - d₃ - max d₂ 0 := by omega
    rw [hd1]
    by_cases hd2 : d₂ < 0
    · have hmax1 : max d₂ 0 = 0 := max_eq_right (le_of_lt hd2)
      have hmax2 : max (-(d₂ + 1)) 0 = -(d₂ + 1) := max_eq_left (by omega)
      rw [hmax1, hmax2]
      linarith
    · have hmax1 : max d₂ 0 = d₂ := max_eq_left (not_lt.mp hd2)
      have hmax2 : max (-(d₂ + 1)) 0 = 0 := max_eq_right (by omega)
      rw [hmax1, hmax2]
      linarith
  · have hd2 : d₂ = (h : ℤ) - d₃ := by omega
    have hd1 : d₁ = 0 := by omega
    have hd3 : 2 * d₃ ≤ (h : ℤ) - 1 := by omega
    rw [hd1, hd2]
    have hh2 : (2 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
    nlinarith

private lemma odo_interval_cover {h : ℕ} (hh : 2 ≤ h) :
    ∀ (n : ℕ) (v : ℤ × ℤ × ℤ),
      inDelta h v →
      ((deltaBox h).filter fun w ↦ inDelta h w ∧ odoLe v w).card = n →
      ∀ z : ℤ, odoImg h v ≤ z → z ≤ odoImg h (odoEnd h) →
        ∃ w, inDelta h w ∧ odoImg h w = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv hcard z hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact ⟨v, hv, rfl⟩
    · have hv_lt : odoLt v (odoEnd h) := by
        rcases odoLe_odoEnd hv with hlt' | rfl
        · exact hlt'
        · omega
      let v' := next3 h v
      have hv' : inDelta h v' := inDelta_next3 hh hv hv_lt
      have hstep_lt : odoLt v v' := odoLt_next3 v
      have hstep_img : odoImg h v' ≤ odoImg h v + 1 := odoImg_next3_le hh hv hv_lt
      have hlt_card : ((deltaBox h).filter fun w ↦ inDelta h w ∧ odoLe v' w).card < n := by
        rw [← hcard]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨v, Finset.mem_filter.mpr ⟨inDelta_mem_deltaBox hv, hv, Or.inr rfl⟩, ?_⟩
          rw [Finset.mem_filter]
          intro ⟨_, _, hle⟩
          exact odoLt_irrefl (odoLt_of_lt_of_le hstep_lt hle)
        · intro w hw
          rw [Finset.mem_filter] at hw ⊢
          exact ⟨hw.1, hw.2.1, odoLe_of_lt (odoLt_of_lt_of_le hstep_lt hw.2.2)⟩
      exact ih _ hlt_card v' hv' rfl z (by omega) hhi

private lemma interval2_mem_forbidden {h x : ℕ} (hh : 2 ≤ h)
    (hlo : odoImg h (odoEnd h) < (x : ℤ))
    (hhi : x < h ^ 2 * ((h + 3) / 2) + (3 * h + 2) / 2) :
    x ∈ greedyBhForbidden h 3 := by
  let d₃ : ℤ := ((h : ℤ) + 3) / 2
  let d₂ : ℤ := -(((h : ℤ) + 1) / 2)
  let d₁ : ℤ := (x : ℤ) - d₂ * ((h : ℤ) + 1) - d₃ * ((h : ℤ) ^ 2 + (h : ℤ) + 1)
  have heq : (x : ℤ) = odoImg h (d₁, d₂, d₃) := by
    dsimp [odoImg, d₁]
    ring
  have hdiv_sum : (h : ℤ) / 2 + ((h : ℤ) + 1) / 2 = (h : ℤ) := by omega
  have hdiv3_sum : (3 * (h : ℤ)) / 2 + ((h : ℤ) + 1) / 2 = 2 * (h : ℤ) := by omega
  have hd3_step : d₃ = ((h : ℤ) + 1) / 2 + 1 := by dsimp [d₃]; omega
  have hd1_lo : 1 - (h : ℤ) + ((h : ℤ) + 1) / 2 ≤ d₁ := by
    dsimp [odoImg, odoEnd] at hlo
    have hq_ge : (1 : ℤ) ≤ (h : ℤ) / 2 := by omega
    have hdiff : ((h : ℤ) / 2) * ((h : ℤ) + 1) +
        (((h : ℤ) + 1) / 2) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) + 1 -
        d₂ * ((h : ℤ) + 1) - d₃ * ((h : ℤ) ^ 2 + (h : ℤ) + 1) =
        1 - (h : ℤ) + ((h : ℤ) + 1) / 2 + ((h : ℤ) / 2 - 1) := by
      dsimp [d₂]
      rw [hd3_step]
      calc ((h : ℤ) / 2) * ((h : ℤ) + 1) +
            (((h : ℤ) + 1) / 2) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) + 1 -
            -(((h : ℤ) + 1) / 2) * ((h : ℤ) + 1) -
            (((h : ℤ) + 1) / 2 + 1) * ((h : ℤ) ^ 2 + (h : ℤ) + 1)
          = ((h : ℤ) / 2 + ((h : ℤ) + 1) / 2) * ((h : ℤ) + 1) - (h : ℤ) ^ 2 - (h : ℤ) := by
            ring
        _ = (h : ℤ) * ((h : ℤ) + 1) - (h : ℤ) ^ 2 - (h : ℤ) := by rw [hdiv_sum]
        _ = 1 - (h : ℤ) + ((h : ℤ) + 1) / 2 + ((h : ℤ) / 2 - 1) := by
            linarith only [hdiv_sum]
    dsimp [d₁]
    linarith only [hlo, hq_ge, hdiff]
  have hd1_hi : d₁ ≤ (h : ℤ) - d₃ := by
    have hx_le : (x : ℤ) ≤ (h : ℤ) ^ 2 * d₃ + (3 * (h : ℤ)) / 2 := by
      have hx' : x ≤ h ^ 2 * ((h + 3) / 2) + (3 * h) / 2 := by omega
      have hxz : (x : ℤ) ≤ ((h ^ 2 * ((h + 3) / 2) + (3 * h) / 2 : ℕ) : ℤ) := by
        exact_mod_cast hx'
      push_cast at hxz
      exact hxz
    have hid : (h : ℤ) ^ 2 * d₃ + (3 * (h : ℤ)) / 2 - d₂ * ((h : ℤ) + 1) -
        d₃ * ((h : ℤ) ^ 2 + (h : ℤ) + 1) = (h : ℤ) - d₃ := by
      dsimp [d₂]
      rw [hd3_step]
      calc (h : ℤ) ^ 2 * (((h : ℤ) + 1) / 2 + 1) + (3 * (h : ℤ)) / 2 -
            -(((h : ℤ) + 1) / 2) * ((h : ℤ) + 1) -
            (((h : ℤ) + 1) / 2 + 1) * ((h : ℤ) ^ 2 + (h : ℤ) + 1)
          = (3 * (h : ℤ)) / 2 - (h : ℤ) - 1 := by ring
        _ = (h : ℤ) - (((h : ℤ) + 1) / 2 + 1) := by linarith only [hdiv3_sum]
    dsimp [d₁]
    linarith only [hx_le, hid]
  refine mem_greedyBhForbidden_three_of_bounds (le_trans (by decide) hh) d₁ d₂ d₃ ?_ ?_ heq
  · dsimp [d₂, d₃]; omega
  · dsimp [d₂, d₃]; omega

private lemma greedyBhForbidden_three_int_eq {h x : ℕ} (hh : 1 ≤ h)
    (hx : x ∈ greedyBhForbidden h 3) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ h ∧ ∃ m m' : Fin 3 → ℕ,
      (m 0 + m 1 + m 2 ≤ h) ∧ (m' 0 + m' 1 + m' 2 ≤ h - r) ∧
      (r : ℤ) * (x : ℤ) =
        ((m 0 : ℤ) - (m' 0 : ℤ)) +
        ((m 1 : ℤ) - (m' 1 : ℤ)) * ((h : ℤ) + 1) +
        ((m 2 : ℤ) - (m' 2 : ℤ)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) := by
  rcases hx with ⟨r, hr, m, m', hm, hm', hq⟩
  have hr1 : 1 ≤ r := hr.1
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr1
  have hm_le : m 0 + m 1 + m 2 ≤ h := by
    simpa [Fin.sum_univ_three, add_assoc] using hm
  have hm'_le : m' 0 + m' 1 + m' 2 ≤ h - r := by
    simpa [Fin.sum_univ_three, add_assoc] using hm'
  have hq_z : (r : ℤ) * (x : ℤ) =
      ((m 0 : ℤ) - (m' 0 : ℤ)) +
      ((m 1 : ℤ) - (m' 1 : ℤ)) * ((h : ℤ) + 1) +
      ((m 2 : ℤ) - (m' 2 : ℤ)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) := by
    have h1 : (r : ℚ) * (x : ℚ) =
        ∑ i : Fin 3, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) := by
      rw [hq]; field_simp [hr_pos.ne']
    rw [Fin.sum_univ_three] at h1
    simp only [Fin.val_zero, zero_add, Fin.val_one, Fin.val_two,
      greedyBhSeq_one hh, greedyBhSeq_two hh, greedyBhSeq_three hh] at h1
    have h2 : ((r : ℤ) * (x : ℤ) : ℚ) =
        ((((m 0 : ℤ) - (m' 0 : ℤ)) +
          ((m 1 : ℤ) - (m' 1 : ℤ)) * ((h : ℤ) + 1) +
          ((m 2 : ℤ) - (m' 2 : ℤ)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1)) : ℚ) := by
      push_cast at h1 ⊢
      linarith
    exact_mod_cast h2
  exact ⟨r, hr1, hr.2, m, m', hm_le, hm'_le, hq_z⟩

private lemma xStar_notMem_r1 {h : ℕ} (hh : 2 ≤ h) {m m' : Fin 3 → ℕ}
    (hm : m 0 + m 1 + m 2 ≤ h) (hm' : m' 0 + m' 1 + m' 2 ≤ h - 1)
    (hq_z : (1 : ℤ) * ((h ^ 2 * ((h + 3) / 2) + (3 * h + 2) / 2 : ℕ) : ℤ) =
      ((m 0 : ℤ) - (m' 0 : ℤ)) +
      ((m 1 : ℤ) - (m' 1 : ℤ)) * ((h : ℤ) + 1) +
      ((m 2 : ℤ) - (m' 2 : ℤ)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1)) :
    False := by
  let xStar : ℕ := h ^ 2 * ((h + 3) / 2) + (3 * h + 2) / 2
  have hh_z : (2 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  have hh1_nn : (0 : ℤ) ≤ (h : ℤ) + 1 := by omega
  have hq3_nn : (0 : ℤ) ≤ (h : ℤ) ^ 2 + (h : ℤ) + 1 := by nlinarith only [hh_z]
  have hxStar_z : (xStar : ℤ) =
      (h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2 := by
    dsimp [xStar]
  let d₁ : ℤ := (m 0 : ℤ) - (m' 0 : ℤ)
  let d₂ : ℤ := (m 1 : ℤ) - (m' 1 : ℤ)
  let d₃ : ℤ := (m 2 : ℤ) - (m' 2 : ℤ)
  have hsum : d₁ + d₂ * ((h : ℤ) + 1) + d₃ * ((h : ℤ) ^ 2 + (h : ℤ) + 1) = (xStar : ℤ) := by
    simpa [d₁, d₂, d₃, xStar] using hq_z.symm
  have hd12_hi : d₁ + d₂ * ((h : ℤ) + 1) ≤ ((h : ℤ) - d₃) * ((h : ℤ) + 1) := by
    have hm_z : (m 0 : ℤ) + (m 1 : ℤ) + (m 2 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hm
    have hm0_nn : (0 : ℤ) ≤ (m 0 : ℤ) := Int.natCast_nonneg _
    have hd1_le : d₁ ≤ (m 0 : ℤ) * ((h : ℤ) + 1) := by
      have h1 : d₁ ≤ (m 0 : ℤ) := by dsimp [d₁]; omega
      have h2 : (m 0 : ℤ) * 1 ≤ (m 0 : ℤ) * ((h : ℤ) + 1) :=
        mul_le_mul_of_nonneg_left (by omega) hm0_nn
      linarith only [h1, h2]
    have hd2_le : d₂ * ((h : ℤ) + 1) ≤ (m 1 : ℤ) * ((h : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right (by dsimp [d₂]; omega) hh1_nn
    have hd3_le : d₃ ≤ (m 2 : ℤ) := by dsimp [d₃]; omega
    have hsum_m : ((m 0 : ℤ) + (m 1 : ℤ)) * ((h : ℤ) + 1) ≤ ((h : ℤ) - d₃) * ((h : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right (by omega) hh1_nn
    linarith only [hd1_le, hd2_le, hsum_m,
      (by ring : (m 0 : ℤ) * ((h : ℤ) + 1) + (m 1 : ℤ) * ((h : ℤ) + 1) =
        ((m 0 : ℤ) + (m 1 : ℤ)) * ((h : ℤ) + 1))]
  have hd12_lo : -((h : ℤ) - 1) * ((h : ℤ) + 1) ≤ d₁ + d₂ * ((h : ℤ) + 1) := by
    have hm'_z : (m' 0 : ℤ) + (m' 1 : ℤ) + (m' 2 : ℤ) ≤ (h : ℤ) - 1 := by omega
    have hm'0_nn : (0 : ℤ) ≤ (m' 0 : ℤ) := Int.natCast_nonneg _
    have hd1_ge : -(m' 0 : ℤ) * ((h : ℤ) + 1) ≤ d₁ := by
      have h1 : -(m' 0 : ℤ) ≤ d₁ := by dsimp [d₁]; omega
      have h2 : (m' 0 : ℤ) * 1 ≤ (m' 0 : ℤ) * ((h : ℤ) + 1) :=
        mul_le_mul_of_nonneg_left (by omega) hm'0_nn
      linarith only [h1, h2]
    have hd2_ge : -(m' 1 : ℤ) * ((h : ℤ) + 1) ≤ d₂ * ((h : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right (by dsimp [d₂]; omega) hh1_nn
    have hm'_sum : -((h : ℤ) - 1) * ((h : ℤ) + 1) ≤
        -((m' 0 : ℤ) + (m' 1 : ℤ)) * ((h : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right (by omega) hh1_nn
    linarith only [hd1_ge, hd2_ge, hm'_sum,
      (by ring : -(m' 0 : ℤ) * ((h : ℤ) + 1) + -(m' 1 : ℤ) * ((h : ℤ) + 1) =
        -((m' 0 : ℤ) + (m' 1 : ℤ)) * ((h : ℤ) + 1))]
  by_cases hd3_le : d₃ ≤ ((h : ℤ) + 1) / 2
  · have h1 : (xStar : ℤ) ≤ (h : ℤ) ^ 2 + (h : ℤ) + d₃ * (h : ℤ) ^ 2 := by
      linarith only [hsum, hd12_hi,
        (by ring : ((h : ℤ) - d₃) * ((h : ℤ) + 1) + d₃ * ((h : ℤ) ^ 2 + (h : ℤ) + 1) =
          (h : ℤ) ^ 2 + (h : ℤ) + d₃ * (h : ℤ) ^ 2)]
    have h2 : d₃ * (h : ℤ) ^ 2 ≤ (((h : ℤ) + 1) / 2) * (h : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_right hd3_le (sq_nonneg _)
    have h3 : ((h : ℤ) + 3) / 2 = ((h : ℤ) + 1) / 2 + 1 := by omega
    have h4 : (h : ℤ) < (3 * (h : ℤ) + 2) / 2 := by omega
    have hid : (h : ℤ) ^ 2 * (((h : ℤ) + 1) / 2 + 1) =
        (h : ℤ) ^ 2 + (((h : ℤ) + 1) / 2) * (h : ℤ) ^ 2 := by ring
    rw [h3] at hxStar_z
    linarith only [h1, h2, h4, hxStar_z, hid]
  · by_cases hd3_ge : ((h : ℤ) + 3) / 2 + 1 ≤ d₃
    · have h1 : -((h : ℤ) - 1) * ((h : ℤ) + 1) +
          d₃ * ((h : ℤ) ^ 2 + (h : ℤ) + 1) ≤ (xStar : ℤ) := by linarith only [hsum, hd12_lo]
      have h2 : (((h : ℤ) + 3) / 2 + 1) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) ≤
          d₃ * ((h : ℤ) ^ 2 + (h : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right hd3_ge hq3_nn
      have h3 : (2 : ℤ) ≤ ((h : ℤ) + 3) / 2 := by omega
      have h4 : (3 * (h : ℤ) + 2) / 2 < 3 * (h : ℤ) + 4 := by omega
      have h5 : 2 * ((h : ℤ) + 1) ≤ (((h : ℤ) + 3) / 2) * ((h : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right h3 hh1_nn
      have hid : -((h : ℤ) - 1) * ((h : ℤ) + 1) +
          (((h : ℤ) + 3) / 2 + 1) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) -
          (h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) =
          (((h : ℤ) + 3) / 2) * ((h : ℤ) + 1) + (h : ℤ) + 2 := by ring
      linarith only [h1, h2, h4, h5, hxStar_z, hid]
    · have hd3_eq : d₃ = ((h : ℤ) + 3) / 2 := by omega
      let k : ℤ := d₂ + ((h : ℤ) + 1) / 2
      have hrem : d₁ + k * ((h : ℤ) + 1) = (h : ℤ) / 2 := by
        have hdiv1 : ((h : ℤ) + 3) / 2 = ((h : ℤ) + 1) / 2 + 1 := by omega
        have hdiv2 : (3 * (h : ℤ) + 2) / 2 = (h : ℤ) + 1 + (h : ℤ) / 2 := by omega
        calc d₁ + k * ((h : ℤ) + 1)
            = (d₁ + d₂ * ((h : ℤ) + 1) + d₃ * ((h : ℤ) ^ 2 + (h : ℤ) + 1)) -
                d₃ * ((h : ℤ) ^ 2 + (h : ℤ) + 1) + (((h : ℤ) + 1) / 2) * ((h : ℤ) + 1) := by
              dsimp [k]; ring
          _ = (xStar : ℤ) - (((h : ℤ) + 3) / 2) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
                (((h : ℤ) + 1) / 2) * ((h : ℤ) + 1) := by rw [hsum, hd3_eq]
          _ = (h : ℤ) / 2 := by rw [hxStar_z, hdiv1, hdiv2]; ring
      have hd1_hi : d₁ ≤ (h : ℤ) - d₃ := by dsimp [d₁, d₃]; omega
      have hd1_lo : -((h : ℤ) - 1) ≤ d₁ := by dsimp [d₁]; omega
      by_cases hk0 : k ≤ 0
      · have hk_mul : k * ((h : ℤ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 hh1_nn
        omega
      · by_cases hk2 : 2 ≤ k
        · have hk_mul : 2 * ((h : ℤ) + 1) ≤ k * ((h : ℤ) + 1) :=
            mul_le_mul_of_nonneg_right hk2 hh1_nn
          omega
        · have hk1 : k = 1 := by omega
          have hd2_eq : d₂ = 1 - ((h : ℤ) + 1) / 2 := by dsimp [k] at hk1; omega
          have hd1_eq : d₁ = (h : ℤ) / 2 - ((h : ℤ) + 1) := by
            rw [hk1, one_mul] at hrem; omega
          have hneg_sum : -d₁ + (-d₂) ≤ (h : ℤ) - 1 := by dsimp [d₁, d₂]; omega
          rw [hd1_eq, hd2_eq] at hneg_sum
          omega

private lemma xStar_notMem_forbidden {h : ℕ} (hh : 2 ≤ h) :
    h ^ 2 * ((h + 3) / 2) + (3 * h + 2) / 2 ∉ greedyBhForbidden h 3 := by
  intro hx
  obtain ⟨r, hr1, hrh, m, m', hm, hm', hq_z⟩ :=
    greedyBhForbidden_three_int_eq (le_trans (by decide) hh) hx
  rcases Nat.eq_or_lt_of_le hr1 with rfl | hr2
  · exact xStar_notMem_r1 hh hm hm' hq_z
  · let xStar : ℕ := h ^ 2 * ((h + 3) / 2) + (3 * h + 2) / 2
    have hh_z : (2 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
    have hh1_nn : (0 : ℤ) ≤ (h : ℤ) + 1 := by omega
    have hq3_nn : (0 : ℤ) ≤ (h : ℤ) ^ 2 + (h : ℤ) + 1 := by nlinarith only [hh_z]
    have hxStar_z : (xStar : ℤ) =
        (h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2) + (3 * (h : ℤ) + 2) / 2 := by dsimp [xStar]
    have hm_z : (m 0 : ℤ) + (m 1 : ℤ) + (m 2 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hm
    have hr2' : (2 : ℤ) ≤ (r : ℤ) := by omega
    have hupper : (r : ℤ) * (xStar : ℤ) ≤ (h : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) := by
      have h1 : (m 0 : ℤ) - (m' 0 : ℤ) ≤ (m 0 : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) := by
        have ha : (m 0 : ℤ) - (m' 0 : ℤ) ≤ (m 0 : ℤ) := by omega
        have hb : (m 0 : ℤ) * 1 ≤ (m 0 : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hh_z]) (Int.natCast_nonneg _)
        linarith only [ha, hb]
      have h2 : ((m 1 : ℤ) - (m' 1 : ℤ)) * ((h : ℤ) + 1) ≤
          (m 1 : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) := by
        have ha : ((m 1 : ℤ) - (m' 1 : ℤ)) * ((h : ℤ) + 1) ≤ (m 1 : ℤ) * ((h : ℤ) + 1) :=
          mul_le_mul_of_nonneg_right (by omega) hh1_nn
        have hb : (m 1 : ℤ) * ((h : ℤ) + 1) ≤ (m 1 : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hh_z]) (Int.natCast_nonneg _)
        linarith only [ha, hb]
      have h3 : ((m 2 : ℤ) - (m' 2 : ℤ)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) ≤
          (m 2 : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right (by omega) hq3_nn
      have h4 : ((m 0 : ℤ) + (m 1 : ℤ) + (m 2 : ℤ)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) ≤
          (h : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right hm_z hq3_nn
      change (r : ℤ) * (xStar : ℤ) = _ at hq_z
      linarith only [hq_z, h1, h2, h3, h4,
        (by ring : (m 0 : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
            (m 1 : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
            (m 2 : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) =
          ((m 0 : ℤ) + (m 1 : ℤ) + (m 2 : ℤ)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1))]
    have hxStar_lb : (h : ℤ) ^ 2 * ((h : ℤ) + 2) + (3 * (h : ℤ) + 1) ≤ 2 * (xStar : ℤ) := by
      have h1 : (h : ℤ) + 2 ≤ 2 * (((h : ℤ) + 3) / 2) := by omega
      have h2 : 3 * (h : ℤ) + 1 ≤ 2 * ((3 * (h : ℤ) + 2) / 2) := by omega
      have h3 : (h : ℤ) ^ 2 * ((h : ℤ) + 2) ≤ (h : ℤ) ^ 2 * (2 * (((h : ℤ) + 3) / 2)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      rw [hxStar_z]
      linarith only [h2, h3, (by ring : (h : ℤ) ^ 2 * (2 * (((h : ℤ) + 3) / 2)) =
        2 * ((h : ℤ) ^ 2 * (((h : ℤ) + 3) / 2)))]
    have h2x : 2 * (xStar : ℤ) ≤ (r : ℤ) * (xStar : ℤ) :=
      mul_le_mul_of_nonneg_right hr2' (Int.natCast_nonneg _)
    have hgap : (h : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) <
        (h : ℤ) ^ 2 * ((h : ℤ) + 2) + (3 * (h : ℤ) + 1) := by
      have hid : (h : ℤ) ^ 2 * ((h : ℤ) + 2) + (3 * (h : ℤ) + 1) -
          (h : ℤ) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) = (h : ℤ) ^ 2 + 2 * (h : ℤ) + 1 := by ring
      nlinarith only [hh_z, hid]
    linarith only [hupper, hxStar_lb, h2x, hgap]

/-- For every integer $h \ge 1$, the fourth positive element of the greedy $B_h$-set is
$\gamma_4(h) = h^2 \lfloor (h + 3) / 2 \rfloor + \lfloor (3h + 2) / 2 \rfloor$. -/
theorem greedyBhSeq_four {h : ℕ} (hh : 1 ≤ h) :
    greedyBhSeq h 4 = h ^ 2 * ((h + 3) / 2) + (3 * h + 2) / 2 := by
  rw [greedyBhSeq_succ_eq_mex hh 3]
  rcases Nat.eq_or_lt_of_le hh with rfl | hh2
  · norm_num
    refine setMex_eq_of_notMem_of_min ?_ ?_
    · intro hx
      obtain ⟨r, hr1, hrh, m, m', hm, hm', hq_z⟩ := greedyBhForbidden_three_int_eq hh hx
      have hr_eq : r = 1 := by omega
      have hm'_eq : m' 0 = 0 ∧ m' 1 = 0 ∧ m' 2 = 0 := by omega
      rw [hr_eq, hm'_eq.1, hm'_eq.2.1, hm'_eq.2.2] at hq_z
      omega
    · intro x hx
      have hd : ∃ d₁ d₂ d₃ : ℤ,
          max d₁ 0 + max d₂ 0 + max d₃ 0 ≤ 1 ∧
          max (-d₁) 0 + max (-d₂) 0 + max (-d₃) 0 ≤ 0 ∧
          (x : ℤ) = odoImg 1 (d₁, d₂, d₃) := by
        rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
        · exact ⟨0, 0, 0, by decide, by decide, by simp [odoImg]⟩
        · exact ⟨1, 0, 0, by decide, by decide, by simp [odoImg]⟩
        · exact ⟨0, 1, 0, by decide, by decide, by simp [odoImg]⟩
        · exact ⟨0, 0, 1, by decide, by decide, by simp [odoImg]⟩
      obtain ⟨d₁, d₂, d₃, hp, hn, heq⟩ := hd
      exact mem_greedyBhForbidden_three_of_bounds hh d₁ d₂ d₃ hp hn heq
  · refine setMex_eq_of_notMem_of_min (xStar_notMem_forbidden hh2) fun x hx ↦ ?_
    by_cases hx_int1 : (x : ℤ) ≤ odoImg h (odoEnd h)
    · obtain ⟨w, hw, hw_img⟩ := odo_interval_cover hh2 _ (0, 0, 0) (inDelta_zero hh) rfl (x : ℤ)
        (by dsimp [odoImg]; omega) hx_int1
      dsimp [inDelta] at hw
      have hh1 : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
      refine mem_greedyBhForbidden_three_of_bounds hh w.1 w.2.1 w.2.2 (by omega) (by omega)
        hw_img.symm
    · exact interval2_mem_forbidden hh2 (lt_of_not_ge hx_int1) hx

end SmallFormulas

section CertifiedTableAndConjecture5

/-- Certified value $\gamma_5(2) = 20$ (`main.tex` line 122). -/
@[simp]
theorem greedyBhSeq_two_five : greedyBhSeq 2 5 = 20 := by
  have h := greedyBhSeq_two_add_one_eq_mianChowlaSeq 5
  rw [Nat.mianChowlaSeq_five] at h
  omega

/-- Certified value $\gamma_6(2) = 30$ (`main.tex` line 122). -/
@[simp]
theorem greedyBhSeq_two_six : greedyBhSeq 2 6 = 30 := by
  have h := greedyBhSeq_two_add_one_eq_mianChowlaSeq 6
  rw [Nat.mianChowlaSeq_six] at h
  omega

/-- Certified value $\gamma_7(2) = 44$ (`main.tex` line 122). -/
@[simp]
theorem greedyBhSeq_two_seven : greedyBhSeq 2 7 = 44 := by
  have h := greedyBhSeq_two_add_one_eq_mianChowlaSeq 7
  rw [Nat.mianChowlaSeq_seven] at h
  omega

/-- Certified value $\gamma_8(2) = 65$ (`main.tex` line 122). -/
@[simp]
theorem greedyBhSeq_two_eight : greedyBhSeq 2 8 = 65 := by
  have h := greedyBhSeq_two_add_one_eq_mianChowlaSeq 8
  rw [Nat.mianChowlaSeq_eight] at h
  omega

/-- Certified value $\gamma_9(2) = 80$ (`main.tex` line 122). -/
@[simp]
theorem greedyBhSeq_two_nine : greedyBhSeq 2 9 = 80 := by
  have h := greedyBhSeq_two_add_one_eq_mianChowlaSeq 9
  rw [Nat.mianChowlaSeq_nine] at h
  omega

/-- The cubic correction polynomial modulo $6$ (with sporadic value $406$ at $h = 4$) in O'Bryant's
Section 4 conjecture for $\gamma_5(h)$ (`main.tex` lines 272–287). -/
def greedyBhFiveConjecturalAux (h : ℕ) : ℕ :=
  if h = 4 then 406
  else match h % 6 with
    | 1 => 5 * h ^ 3 + 7 * h ^ 2 + 7 * h + 9
    | 2 => 4 * h ^ 3 + 10 * h ^ 2 + 6 * h + 4
    | 3 => 7 * h ^ 3 + 5 * h ^ 2 + 9 * h + 3
    | 4 => 6 * h ^ 3 + 6 * h ^ 2 + 8 * h + 8
    | 5 => 6 * h ^ 3 + 6 * h ^ 2 + 8 * h + 6
    | _ => 5 * h ^ 3 + 8 * h ^ 2 + 7 * h + 6

/-- Definitional equality for `greedyBhFiveConjecturalAux`. -/
theorem greedyBhFiveConjecturalAux_def (h : ℕ) :
    greedyBhFiveConjecturalAux h =
      if h = 4 then 406
      else match h % 6 with
        | 1 => 5 * h ^ 3 + 7 * h ^ 2 + 7 * h + 9
        | 2 => 4 * h ^ 3 + 10 * h ^ 2 + 6 * h + 4
        | 3 => 7 * h ^ 3 + 5 * h ^ 2 + 9 * h + 3
        | 4 => 6 * h ^ 3 + 6 * h ^ 2 + 8 * h + 8
        | 5 => 6 * h ^ 3 + 6 * h ^ 2 + 8 * h + 6
        | _ => 5 * h ^ 3 + 8 * h ^ 2 + 7 * h + 6 :=
  rfl

/-- O'Bryant's conjectural quasi-polynomial formula for $\gamma_5(h)$ (`main.tex` lines 270–289,
OEIS A369818): $\frac{1}{3} h^4 + \frac{1}{6} \cdot \mathrm{greedyBhFiveConjecturalAux}(h)$. -/
def greedyBhFiveConjecturalFormula (h : ℕ) : ℚ :=
  (h : ℚ) ^ 4 / 3 + (1 / 6 : ℚ) * (greedyBhFiveConjecturalAux h : ℚ)

/-- Definitional equality for `greedyBhFiveConjecturalFormula`. -/
theorem greedyBhFiveConjecturalFormula_def (h : ℕ) :
    greedyBhFiveConjecturalFormula h =
      (h : ℚ) ^ 4 / 3 + (1 / 6 : ℚ) * (greedyBhFiveConjecturalAux h : ℚ) :=
  rfl

/-- Every value of `greedyBhFiveConjecturalFormula h` is a natural number, namely
`(2 * h ^ 4 + greedyBhFiveConjecturalAux h) / 6`. -/
theorem exists_nat_eq_greedyBhFiveConjecturalFormula (h : ℕ) :
    ((2 * h ^ 4 + greedyBhFiveConjecturalAux h) / 6 : ℕ) = greedyBhFiveConjecturalFormula h := by
  have hdvd : 6 ∣ 2 * h ^ 4 + greedyBhFiveConjecturalAux h := by
    by_cases h4 : h = 4
    · subst h4; decide
    · have hdiv : h = 6 * (h / 6) + h % 6 := (Nat.div_add_mod h 6).symm
      let q := h / 6
      have hmod : h % 6 < 6 := Nat.mod_lt h (by decide)
      rcases (by omega : h % 6 = 0 ∨ h % 6 = 1 ∨ h % 6 = 2 ∨ h % 6 = 3 ∨ h % 6 = 4 ∨ h % 6 = 5)
        with hm | hm | hm | hm | hm | hm
      · simp only [greedyBhFiveConjecturalAux, h4, ↓reduceIte, hm]
        rw [show h = 6 * q by omega]
        refine ⟨432 * q ^ 4 + 180 * q ^ 3 + 48 * q ^ 2 + 7 * q + 1, by ring⟩
      · simp only [greedyBhFiveConjecturalAux, h4, ↓reduceIte, hm]
        rw [show h = 6 * q + 1 by omega]
        refine ⟨432 * q ^ 4 + 468 * q ^ 3 + 204 * q ^ 2 + 44 * q + 5, by ring⟩
      · simp only [greedyBhFiveConjecturalAux, h4, ↓reduceIte, hm]
        rw [show h = 6 * q + 2 by omega]
        refine ⟨432 * q ^ 4 + 720 * q ^ 3 + 492 * q ^ 2 + 158 * q + 20, by ring⟩
      · simp only [greedyBhFiveConjecturalAux, h4, ↓reduceIte, hm]
        rw [show h = 6 * q + 3 by omega]
        refine ⟨432 * q ^ 4 + 1116 * q ^ 3 + 1056 * q ^ 2 + 444 * q + 71, by ring⟩
      · simp only [greedyBhFiveConjecturalAux, h4, ↓reduceIte, hm]
        rw [show h = 6 * q + 4 by omega]
        refine ⟨432 * q ^ 4 + 1368 * q ^ 3 + 1620 * q ^ 2 + 856 * q + 172, by ring⟩
      · simp only [greedyBhFiveConjecturalAux, h4, ↓reduceIte, hm]
        rw [show h = 6 * q + 5 by omega]
        refine ⟨432 * q ^ 4 + 1656 * q ^ 3 + 2376 * q ^ 2 + 1518 * q + 366, by ring⟩
  obtain ⟨m, hm⟩ := hdvd
  have hdiv_eq : (2 * h ^ 4 + greedyBhFiveConjecturalAux h) / 6 = m := by
    rw [hm, Nat.mul_div_right _ (by decide)]
  rw [hdiv_eq, greedyBhFiveConjecturalFormula_def]
  have hq : (2 : ℚ) * (h : ℚ) ^ 4 + (greedyBhFiveConjecturalAux h : ℚ) = 6 * (m : ℚ) := by
    exact_mod_cast hm
  linarith

/-- O'Bryant's Conjecture (`main.tex` lines 270–289; Kevin O'Bryant, *Bounds for Greedy
$B_h$-Sets*, Electron. J. Combin. 2025, `arXiv:2312.10910`, Section 4): for every positive integer
$h \ge 1$, the fifth positive element $\gamma_5(h)$ of the greedy $B_h$-set equals
`greedyBhFiveConjecturalFormula h`. -/
def GreedyBhFiveConjecture : Prop :=
  ∀ h : ℕ, 1 ≤ h → (greedyBhSeq h 5 : ℚ) = greedyBhFiveConjecturalFormula h

/-- Definitional equality for `GreedyBhFiveConjecture`. -/
theorem greedyBhFiveConjecture_def :
    GreedyBhFiveConjecture =
      (∀ h : ℕ, 1 ≤ h → (greedyBhSeq h 5 : ℚ) = greedyBhFiveConjecturalFormula h) :=
  rfl

/-- Logical characterization of `GreedyBhFiveConjecture`. -/
@[simp]
theorem greedyBhFiveConjecture_iff :
    GreedyBhFiveConjecture ↔
      ∀ h : ℕ, 1 ≤ h → (greedyBhSeq h 5 : ℚ) = greedyBhFiveConjecturalFormula h :=
  Iff.rfl

/-- Unconditional verification of O'Bryant's $\gamma_5$ formula at $h = 1$ ($\gamma_5(1) = 5$). -/
theorem greedyBhSeq_five_eq_conjecturalFormula_one :
    (greedyBhSeq 1 5 : ℚ) = greedyBhFiveConjecturalFormula 1 := by
  norm_num [greedyBhFiveConjecturalFormula, greedyBhFiveConjecturalAux]

/-- Unconditional verification of O'Bryant's $\gamma_5$ formula at $h = 2$ ($\gamma_5(2) = 20$). -/
theorem greedyBhSeq_five_eq_conjecturalFormula_two :
    (greedyBhSeq 2 5 : ℚ) = greedyBhFiveConjecturalFormula 2 := by
  rw [greedyBhSeq_two_five]
  norm_num [greedyBhFiveConjecturalFormula, greedyBhFiveConjecturalAux]

/-- Conditional consequence recorded in the Abstract (`main.tex` line 90): under
`GreedyBhFiveConjecture`, $\gamma_5(h) = \frac{1}{3} h^4 + O(h^3)$ for all $h \ge 1$. -/
theorem greedyBhSeq_five_asymptotic_of_conjecture (hConj : GreedyBhFiveConjecture) :
    ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      |(greedyBhSeq h 5 : ℝ) - (1 / 3 : ℝ) * (h : ℝ) ^ 4| ≤ C * (h : ℝ) ^ 3 := by
  refine ⟨7, fun h hh ↦ ?_⟩
  have hq : (greedyBhSeq h 5 : ℝ) =
      (1 / 3 : ℝ) * (h : ℝ) ^ 4 + (1 / 6 : ℝ) * (greedyBhFiveConjecturalAux h : ℝ) := by
    have h1 := congrArg (Rat.cast (K := ℝ)) (hConj h hh)
    rw [greedyBhFiveConjecturalFormula_def] at h1
    push_cast at h1
    linarith
  have haux_le : (greedyBhFiveConjecturalAux h : ℝ) ≤ 42 * (h : ℝ) ^ 3 := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hh2 : (h : ℝ) ^ 2 ≤ (h : ℝ) ^ 3 := pow_le_pow_right₀ hh1 (by decide)
    have hh3 : (h : ℝ) ≤ (h : ℝ) ^ 3 := by
      simpa using pow_le_pow_right₀ hh1 (by decide : 1 ≤ 3)
    have h1_le : (1 : ℝ) ≤ (h : ℝ) ^ 3 := one_le_pow₀ hh1
    by_cases h4 : h = 4
    · subst h4
      norm_num [greedyBhFiveConjecturalAux]
    · simp only [greedyBhFiveConjecturalAux, h4, ↓reduceIte]
      have hmod : h % 6 < 6 := Nat.mod_lt h (by decide)
      rcases (by omega : h % 6 = 0 ∨ h % 6 = 1 ∨ h % 6 = 2 ∨ h % 6 = 3 ∨ h % 6 = 4 ∨ h % 6 = 5)
        with hm | hm | hm | hm | hm | hm <;>
        · simp only [hm]; push_cast; linarith
  have haux_nn : (0 : ℝ) ≤ (1 / 6 : ℝ) * (greedyBhFiveConjecturalAux h : ℝ) := by positivity
  rw [hq, show (1 / 3 : ℝ) * (h : ℝ) ^ 4 + (1 / 6 : ℝ) * (greedyBhFiveConjecturalAux h : ℝ) -
      (1 / 3 : ℝ) * (h : ℝ) ^ 4 = (1 / 6 : ℝ) * (greedyBhFiveConjecturalAux h : ℝ) by ring,
    abs_of_nonneg haux_nn]
  linarith

end CertifiedTableAndConjecture5

end Papers.arxiv_2312_10910
