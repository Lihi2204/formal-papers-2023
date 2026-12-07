module

/- Source paper attribution (adapted work):
   Adapted from: Yuchen Ding, Wenguang Zhai, and Lilu Zhao,
   "On a conjecture of Ramírez Alfonsín and Skałba II",
   arXiv:2309.09796 (v2), https://arxiv.org/abs/2309.09796v2.
   Copyright (c) 2023 Yuchen Ding, Wenguang Zhai, and Lilu Zhao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2309_09796.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact Decomposition, Disproofs of `+ O(1)`, and Repaired Bounds for
(`arXiv:2309.09796v2`)

Exact algebraic identities for the three intermediate steps in Equation
(`main.tex`, lines 481–487) of Yuchen Ding, Wenguang Zhai, and
Lilu Zhao, *On a conjecture of Ramírez Alfonsín and Skałba II* (`arXiv:2309.09796v2`),
counterexamples disproving the `+ O(1)` claims under all standing assumptions and
$c \le (\log g_{c,d})^{43}$, and sharp repaired $O((\log g_{c,d})^2)$ bounds.

## Main declarations

- **Intermediate expressions**: `Papers.arxiv_2309_09796.sumEq52Step1`,
  `Papers.arxiv_2309_09796.sumEq52Step2`, `Papers.arxiv_2309_09796.sumEq52Step3`,
  with `*_def` lemmas.
- **Exact algebraic differences**:
  `Papers.arxiv_2309_09796.vonMangoldtRepSum_sub_sumEq52Step1`,
  `Papers.arxiv_2309_09796.sumEq52Step1_sub_sumEq52Step2`,
  `Papers.arxiv_2309_09796.sumEq52Step3_sub_vonMangoldtRepSum`.
- **Disproofs of `+ O(1)`**: `Papers.arxiv_2309_09796.erratum_eq5_2_line484_not_O1`,
  `Papers.arxiv_2309_09796.erratum_eq5_2_line485_not_O1`,
  `Papers.arxiv_2309_09796.erratum_eq5_2_line486_not_O1`.
- **Repaired $O((\log g_{c,d})^2)$ bounds**:
  `Papers.arxiv_2309_09796.sum_Icc_vonMangoldt_not_coprime_le`,
  `Papers.arxiv_2309_09796.sum_coprime_vonMangoldt_mul_le`,
  `Papers.arxiv_2309_09796.abs_vonMangoldtRepSum_sub_sumEq52Step1_le`,
  `Papers.arxiv_2309_09796.abs_sumEq52Step1_sub_sumEq52Step2_le`,
  `Papers.arxiv_2309_09796.abs_sumEq52Step3_sub_vonMangoldtRepSum_le`.

## Source correspondence

- `main.tex`, Section 5 (, lines 480–488):
  - Line 484: `sumEq52Step1`, `vonMangoldtRepSum_sub_sumEq52Step1`,
    `erratum_eq5_2_line484_not_O1`, `abs_vonMangoldtRepSum_sub_sumEq52Step1_le`.
  - Line 485: `sumEq52Step2`, `sumEq52Step1_sub_sumEq52Step2`,
    `erratum_eq5_2_line485_not_O1`, `abs_sumEq52Step1_sub_sumEq52Step2_le`.
  - Line 486: `sumEq52Step3`, `sumEq52Step3_sub_vonMangoldtRepSum`,
    `erratum_eq5_2_line486_not_O1`, `abs_sumEq52Step3_sub_vonMangoldtRepSum_le`.

## Formalization Notes

In `arXiv:2309.09796v2`, `main.tex` lines 484–486,
all three transitions carry an `+ O(1)` error term under $c \le (\log g)^{43}$:
1. Line 484 omits representable prime powers $n = p^\alpha \le g$ with $\gcd(n, c) > 1$.
2. Line 485 equates $\sum_{dy \le n \le g} \Lambda(n)$ with $\psi(g; c, dy) - \psi(dy; c, dy)$,
   dropping $\Lambda(dy)$ for every $1 \le y \le c$ with $\gcd(y, c) = 1$ (including $y = 1$ and
   $y = c - 1$, where $d(c-1) = g + c > g$ yields $-\Lambda(d(c-1))$).
3. Line 486 replaces $\sum_{(y, c)=1} \psi(g; c, dy)$ by $\psi(g)$, omitting non-coprime prime
   powers while retaining $-\Lambda(dy)$; for $c = 2p$ and $d = 2^{3(p-1)s} + 1$, the discrepancy
   is unbounded.
All three discrepancies are bounded in magnitude by $5(\log g_{c,d})^2$ for $1 < c < d$,
$\gcd(c, d) = 1$, and $(c, d) \neq (2, 3)$, leaving  and Corollary 1 intact.
-/

@[expose] public section

namespace Papers.arxiv_2309_09796

open Finset

/-! ### 1. Intermediate Expressions in  -/

/-- First intermediate sum in  (`main.tex` line 484):
$\sum_{1 \le y \le c,\, (y, c) = 1} \sum_{dy \le n \le g,\, n \equiv dy \pmod c} \Lambda(n)$. -/
noncomputable def sumEq52Step1 (c d : ℕ) : ℝ :=
  ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
    ∑ n ∈ (Finset.Icc (d * y) (frobeniusBound c d)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ ((d * y : ℕ) : ℤ) [ZMOD c]),
      ArithmeticFunction.vonMangoldt n

/-- Definitional equality for `Papers.arxiv_2309_09796.sumEq52Step1`. -/
theorem sumEq52Step1_def (c d : ℕ) :
    sumEq52Step1 c d =
      ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
        ∑ n ∈ (Finset.Icc (d * y) (frobeniusBound c d)).filter
          (fun n : ℕ ↦ (n : ℤ) ≡ ((d * y : ℕ) : ℤ) [ZMOD c]),
          ArithmeticFunction.vonMangoldt n :=
  rfl

/-- Second intermediate sum in  (`main.tex` line 485):
$\sum_{1 \le y \le c,\, (y, c) = 1} (\psi(g; c, dy) - \psi(dy; c, dy))$. -/
noncomputable def sumEq52Step2 (c d : ℕ) : ℝ :=
  ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
    (apVonMangoldtSum (frobeniusBound c d) c (d * y : ℕ) -
      apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ))

/-- Definitional equality for `Papers.arxiv_2309_09796.sumEq52Step2`. -/
theorem sumEq52Step2_def (c d : ℕ) :
    sumEq52Step2 c d =
      ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
        (apVonMangoldtSum (frobeniusBound c d) c (d * y : ℕ) -
          apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)) :=
  rfl

/-- Third intermediate expression in  (`main.tex` line 486):
$\psi(g) - \sum_{1 \le y \le c,\, (y, c) = 1} \psi(dy; c, dy)$. -/
noncomputable def sumEq52Step3 (c d : ℕ) : ℝ :=
  Chebyshev.psi (frobeniusBound c d) -
    ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
      apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ)

/-- Definitional equality for `Papers.arxiv_2309_09796.sumEq52Step3`. -/
theorem sumEq52Step3_def (c d : ℕ) :
    sumEq52Step3 c d =
      Chebyshev.psi (frobeniusBound c d) -
        ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
          apVonMangoldtSum (d * y : ℕ) c (d * y : ℕ) :=
  rfl

/-! ### 2. Exact Algebraic Difference Identities -/

private lemma mem_Icc_coprime_lt {c y : ℕ} (hc : 1 < c)
    (hy : y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c)) : y < c := by
  rw [Finset.mem_filter, Finset.mem_Icc] at hy
  have hne : y ≠ c := by rintro rfl; rw [Nat.coprime_self] at hy; omega
  omega

private lemma mul_sub_one_eq_frobeniusBound_add {c d : ℕ} (hc : 1 < c) (hd : 1 < d) :
    d * (c - 1) = frobeniusBound c d + c := by
  have h1 : c ≤ c * d := Nat.le_mul_of_pos_right c (by omega)
  have h2 : d ≤ c * d - c := by
    have : 1 ≤ (c - 1) * (d - 1) := Nat.mul_pos (by omega) (by omega)
    have hmul : c + d ≤ c * d := by nlinarith
    omega
  rw [frobeniusBound_def]
  zify [show 1 ≤ c by omega, h1, h2]
  ring

private lemma coprime_of_modEq_mul {c d y n : ℕ} (hcop_cd : Nat.Coprime c d)
    (hcop_yc : Nat.Coprime y c) (hmod : (n : ℤ) ≡ ((d * y : ℕ) : ℤ) [ZMOD c]) :
    Nat.Coprime n c := by
  let k := Nat.gcd n c
  have hk_c : k ∣ c := Nat.gcd_dvd_right n c
  have hk_dyZ : (k : ℤ) ∣ ((d * y : ℕ) : ℤ) := by
    have hsub := (Int.natCast_dvd_natCast.mpr hk_c).trans (Int.modEq_iff_dvd.mp hmod)
    simpa using dvd_add hsub (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left n c))
  have hk_y : k ∣ y :=
    (hcop_cd.symm.coprime_dvd_right hk_c).symm.dvd_of_dvd_mul_left
      (Int.natCast_dvd_natCast.mp hk_dyZ)
  exact Nat.eq_one_of_dvd_one (hcop_yc.gcd_eq_one ▸ Nat.dvd_gcd hk_y hk_c)

private lemma coprime_of_rep_coprime {c d x y n : ℕ} (hcop_nc : Nat.Coprime n c)
    (hxy : c * x + d * y = n) : Nat.Coprime y c := by
  let k := Nat.gcd y c
  have hk_n : k ∣ n := hxy ▸ dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right y c) x)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left y c) d)
  exact Nat.eq_one_of_dvd_one (hcop_nc.gcd_eq_one ▸ Nat.dvd_gcd hk_n (Nat.gcd_dvd_right y c))

private lemma eq_of_modEq_mul_mem {c d y₁ y₂ : ℕ} (hc : 1 < c) (hcop_cd : Nat.Coprime c d)
    (hy₁ : y₁ ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c))
    (hy₂ : y₂ ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c))
    (hmod : ((d * y₁ : ℕ) : ℤ) ≡ ((d * y₂ : ℕ) : ℤ) [ZMOD c]) : y₁ = y₂ := by
  have h1_lt := mem_Icc_coprime_lt hc hy₁
  have h2_lt := mem_Icc_coprime_lt hc hy₂
  have h1_pos : 1 ≤ y₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₁).1).1
  have h2_pos : 1 ≤ y₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₂).1).1
  have hdvd : (c : ℤ) ∣ (d : ℤ) * ((y₂ : ℤ) - y₁) := by
    have h := Int.modEq_iff_dvd.mp hmod; push_cast at h; simpa [mul_sub] using h
  obtain ⟨k, hk⟩ := (Nat.isCoprime_iff_coprime.mpr hcop_cd).dvd_of_dvd_mul_left hdvd
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk; omega

private lemma vonMangoldtRepSum_eq_sum_Icc_filter {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    vonMangoldtRepSum c d =
      ∑ n ∈ @Finset.filter ℕ (isRep c d) (Classical.decPred _)
        (Finset.Icc 1 (frobeniusBound c d)), ArithmeticFunction.vonMangoldt n := by
  classical
  rw [vonMangoldtRepSum_def]
  have hrep : repFinset c d =
      insert 0 ((Finset.Icc 1 (frobeniusBound c d)).filter (isRep c d)) := by
    ext n
    rw [mem_repFinset_iff hc hd, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨Nat.zero_le _, isRep_zero c d⟩⟩
    · exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨⟨hn_pos, h1⟩, h2⟩,
        fun h ↦ h.elim (fun h0 ↦ absurd h0 hn_pos.ne') fun ⟨h1, h2⟩ ↦ ⟨h1.2, h2⟩⟩
  rw [hrep, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

/-- Exact algebraic difference for line 484 of `main.tex`:
$\psi_{c,d}$ minus `sumEq52Step1` equals the sum of $\Lambda(n)$ over representable $n \le g_{c,d}$
not coprime to $c$. -/
theorem vonMangoldtRepSum_sub_sumEq52Step1 {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    vonMangoldtRepSum c d - sumEq52Step1 c d =
      ∑ n ∈ @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ isRep c d n)
        (Classical.decPred _) (Finset.Icc 1 (frobeniusBound c d)),
        ArithmeticFunction.vonMangoldt n := by
  classical
  let S := (Finset.Icc 1 c).filter (Nat.Coprime · c)
  let T : ℕ → Finset ℕ := fun y ↦
    (Finset.Icc (d * y) (frobeniusBound c d)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ ((d * y : ℕ) : ℤ) [ZMOD c])
  have hdisj : (S : Set ℕ).PairwiseDisjoint T := by
    intro y₁ hy₁ y₂ hy₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro n hn₁ hn₂; rw [Finset.mem_coe] at hy₁ hy₂
    exact hne (eq_of_modEq_mul_mem hc hcop hy₁ hy₂
      ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2))
  have hbiUnion : S.biUnion T =
      (Finset.Icc 1 (frobeniusBound c d)).filter
        (fun n ↦ isRep c d n ∧ Nat.Coprime n c) := by
    ext n; rw [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨y, hy, hn⟩
      have hcop_yc : Nat.Coprime y c := (Finset.mem_filter.mp hy).2
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hcast : ((n - d * y : ℕ) : ℤ) = (n : ℤ) - ((d * y : ℕ) : ℤ) := by zify [hn.1.1]
      obtain ⟨x, hx⟩ := Int.natCast_dvd_natCast.mp (hcast ▸ Int.modEq_iff_dvd.mp hn.2.symm)
      exact ⟨⟨by nlinarith, hn.1.2⟩, (isRep_def c d n).mpr ⟨x, y, by omega⟩,
        coprime_of_modEq_mul hcop hcop_yc hn.2⟩
    · rintro ⟨⟨_, hng⟩, hrep, hcop_nc⟩
      rw [isRep_def] at hrep; obtain ⟨x, y, hxy⟩ := hrep
      have hbd := rep_bounds_of_le_frobeniusBound (by omega) (by omega) hng hxy
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [mul_zero, add_zero] at hxy
        have hc1 := Nat.le_of_dvd Nat.one_pos
          (hcop_nc.gcd_eq_one ▸ Nat.dvd_gcd ⟨x, hxy.symm⟩ (dvd_refl c))
        omega
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        coprime_of_rep_coprime hcop_nc hxy⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by omega, hng⟩, Int.modEq_iff_dvd.mpr ⟨-x, ?_⟩⟩⟩
      zify; linarith
  have hstep1 : sumEq52Step1 c d =
      ∑ n ∈ (Finset.Icc 1 (frobeniusBound c d)).filter
        (fun n ↦ isRep c d n ∧ Nat.Coprime n c), ArithmeticFunction.vonMangoldt n := by
    rw [sumEq52Step1_def]
    change ∑ y ∈ S, ∑ n ∈ T y, ArithmeticFunction.vonMangoldt n = _
    rw [← Finset.sum_biUnion hdisj, hbiUnion]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (@Finset.filter ℕ (isRep c d) (Classical.decPred _) (Finset.Icc 1 (frobeniusBound c d)))
    (fun n ↦ Nat.Coprime n c) ArithmeticFunction.vonMangoldt
  rw [← vonMangoldtRepSum_eq_sum_Icc_filter (by omega) (by omega)] at hsplit
  have hf1 : (@Finset.filter ℕ (isRep c d) (Classical.decPred _)
      (Finset.Icc 1 (frobeniusBound c d))).filter (fun n ↦ Nat.Coprime n c) =
      (Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ isRep c d n ∧ Nat.Coprime n c) := by
    ext n; simp only [Finset.mem_filter]; tauto
  have hf2 : (@Finset.filter ℕ (isRep c d) (Classical.decPred _)
      (Finset.Icc 1 (frobeniusBound c d))).filter (fun n ↦ ¬ Nat.Coprime n c) =
      @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ isRep c d n) (Classical.decPred _)
        (Finset.Icc 1 (frobeniusBound c d)) := by
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hf1, hf2, ← hstep1] at hsplit
  linarith

private lemma sum_Icc_zero_eq_sum_Icc_one {N : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Finset.Icc 0 N).filter P, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ (Finset.Icc 1 N).filter P, ArithmeticFunction.vonMangoldt n := by
  have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [Finset.sum_filter, Finset.sum_filter, hsplit, Finset.sum_insert (by simp)]
  simp

private lemma eq_mul_of_mem_Ioc_modEq {c d y n : ℕ} (hc : 1 < c) (hcd : c < d)
    (hy : y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c))
    (hn : n ∈ (Finset.Ioc (frobeniusBound c d) (d * y)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ ((d * y : ℕ) : ℤ) [ZMOD c])) : n = d * y := by
  have hy_lt : y < c := mem_Icc_coprime_lt hc hy
  have hdy_le : d * y ≤ frobeniusBound c d + c :=
    (Nat.mul_le_mul_left d (by omega)).trans (mul_sub_one_eq_frobeniusBound_add hc (by omega)).le
  rw [Finset.mem_filter, Finset.mem_Ioc] at hn
  have hcast : ((d * y - n : ℕ) : ℤ) = ((d * y : ℕ) : ℤ) - (n : ℤ) := by zify [hn.1.2]
  have hdvd : c ∣ d * y - n := Int.natCast_dvd_natCast.mp (hcast ▸ Int.modEq_iff_dvd.mp hn.2)
  have hzero : d * y - n = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- Exact algebraic difference for line 485 of `main.tex`:
`sumEq52Step1 c d - sumEq52Step2 c d` equals $\sum_{1 \le y \le c,\, (y, c) = 1} \Lambda(dy)$. -/
theorem sumEq52Step1_sub_sumEq52Step2 {c d : ℕ} (hc : 1 < c) (hcd : c < d) :
    sumEq52Step1 c d - sumEq52Step2 c d =
      ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
        ArithmeticFunction.vonMangoldt (d * y) := by
  rw [sumEq52Step1_def, sumEq52Step2_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  let P : ℕ → Prop := fun n ↦ (n : ℤ) ≡ ((d * y : ℕ) : ℤ) [ZMOD c]
  rw [apVonMangoldtSum_def, apVonMangoldtSum_def, Nat.floor_natCast, Nat.floor_natCast]
  by_cases hle : d * y ≤ frobeniusBound c d
  · have hpart : (Finset.Icc 0 (frobeniusBound c d)).filter P =
        (Finset.Icc 0 (d * y)).filter P ∪
          (Finset.Ioc (d * y) (frobeniusBound c d)).filter P := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      by_cases hP : P n <;> simp [hP]; omega
    have hdisj : Disjoint ((Finset.Icc 0 (d * y)).filter P)
        ((Finset.Ioc (d * y) (frobeniusBound c d)).filter P) := by
      rw [Finset.disjoint_left]; intro n hn₁ hn₂
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn₁ hn₂; omega
    have htop : (Finset.Icc (d * y) (frobeniusBound c d)).filter P =
        insert (d * y) ((Finset.Ioc (d * y) (frobeniusBound c d)).filter P) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hP⟩
        exact (eq_or_lt_of_le hlo).elim (fun h ↦ Or.inl h.symm) fun hlt ↦ Or.inr ⟨⟨hlt, hhi⟩, hP⟩
      · rintro (rfl | ⟨⟨hlt, hhi⟩, hP⟩)
        · exact ⟨⟨le_rfl, hle⟩, Int.ModEq.refl _⟩
        · exact ⟨⟨hlt.le, hhi⟩, hP⟩
    rw [hpart, Finset.sum_union hdisj, htop, Finset.sum_insert (by simp [Finset.mem_Ioc])]
    ring
  · have hlt : frobeniusBound c d < d * y := Nat.lt_of_not_le hle
    have hempty : (Finset.Icc (d * y) (frobeniusBound c d)).filter P = ∅ := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have hpart : (Finset.Icc 0 (d * y)).filter P =
        (Finset.Icc 0 (frobeniusBound c d)).filter P ∪
          (Finset.Ioc (frobeniusBound c d) (d * y)).filter P := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      by_cases hP : P n <;> simp [hP]; omega
    have hdisj : Disjoint ((Finset.Icc 0 (frobeniusBound c d)).filter P)
        ((Finset.Ioc (frobeniusBound c d) (d * y)).filter P) := by
      rw [Finset.disjoint_left]; intro n hn₁ hn₂
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn₁ hn₂; omega
    have hsing : (Finset.Ioc (frobeniusBound c d) (d * y)).filter P = {d * y} := by
      ext n; rw [Finset.mem_singleton]
      refine ⟨eq_mul_of_mem_Ioc_modEq hc hcd hy, ?_⟩
      rintro rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩, Int.ModEq.refl _⟩
    rw [hempty, Finset.sum_empty, hpart, Finset.sum_union hdisj, hsing, Finset.sum_singleton]
    ring

private lemma exists_coprime_modEq_mul {c d n : ℕ} (hc : 1 < c) (hcop_cd : Nat.Coprime c d)
    (hcop_nc : Nat.Coprime n c) :
    ∃ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
      (n : ℤ) ≡ ((d * y : ℕ) : ℤ) [ZMOD c] := by
  have : NeZero c := ⟨by omega⟩
  have : Fact (1 < c) := ⟨hc⟩
  have hntriv : Nontrivial (ZMod c) := ZMod.nontrivial c
  let u : ZMod c := ((ZMod.unitOfCoprime d hcop_cd.symm : (ZMod c)ˣ)⁻¹ : (ZMod c)ˣ) *
    (n : ZMod c)
  have hu_unit : IsUnit u :=
    IsUnit.mul (Units.isUnit _) ((ZMod.isUnit_iff_coprime n c).mpr hcop_nc)
  let y : ℕ := u.val
  have hy_lt : y < c := ZMod.val_lt u
  have hy_cast : (y : ZMod c) = u := ZMod.natCast_zmod_val u
  have hy_ne0 : y ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by rw [← hy_cast, h0, Nat.cast_zero]
    exact not_isUnit_zero (hu0 ▸ hu_unit)
  have hcop_yc : Nat.Coprime y c := (ZMod.isUnit_iff_coprime y c).mp (hy_cast ▸ hu_unit)
  have hmodZ : ((n : ℤ) : ZMod c) = (((d * y : ℕ) : ℤ) : ZMod c) := by
    push_cast; rw [hy_cast]; dsimp [u]; rw [← mul_assoc]
    have hmul : (d : ZMod c) * ((ZMod.unitOfCoprime d hcop_cd.symm : (ZMod c)ˣ)⁻¹ : (ZMod c)ˣ) =
        1 := by
      change ((ZMod.unitOfCoprime d hcop_cd.symm : (ZMod c)ˣ) : ZMod c) *
        ((ZMod.unitOfCoprime d hcop_cd.symm : (ZMod c)ˣ)⁻¹ : (ZMod c)ˣ) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hmul, one_mul]
  exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop_yc⟩,
    (ZMod.intCast_eq_intCast_iff (n : ℤ) ((d * y : ℕ) : ℤ) c).mp hmodZ⟩

private lemma sumEq52Step3_sub_sumEq52Step2 {c d : ℕ} (hc : 1 < c) (hcop : Nat.Coprime c d) :
    sumEq52Step3 c d - sumEq52Step2 c d =
      ∑ n ∈ (Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ ¬ Nat.Coprime n c),
        ArithmeticFunction.vonMangoldt n := by
  let S := (Finset.Icc 1 c).filter (Nat.Coprime · c)
  let U : ℕ → Finset ℕ := fun y ↦
    (Finset.Icc 1 (frobeniusBound c d)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ ((d * y : ℕ) : ℤ) [ZMOD c])
  have hdisj : (S : Set ℕ).PairwiseDisjoint U := by
    intro y₁ hy₁ y₂ hy₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro n hn₁ hn₂; rw [Finset.mem_coe] at hy₁ hy₂
    exact hne (eq_of_modEq_mul_mem hc hcop hy₁ hy₂
      ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2))
  have hbiUnion : S.biUnion U =
      (Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ Nat.Coprime n c) := by
    ext n; rw [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨y, hy, hn⟩; rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact ⟨hn.1, coprime_of_modEq_mul hcop (Finset.mem_filter.mp hy).2 hn.2⟩
    · rintro ⟨hn, hcop_nc⟩
      obtain ⟨y, hy, hmod⟩ := exists_coprime_modEq_mul hc hcop hcop_nc
      exact ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn, hmod⟩⟩
  have hsum_ap : (∑ y ∈ S, apVonMangoldtSum (frobeniusBound c d) c (d * y : ℕ)) =
      ∑ n ∈ (Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ Nat.Coprime n c),
        ArithmeticFunction.vonMangoldt n := by
    calc (∑ y ∈ S, apVonMangoldtSum (frobeniusBound c d) c (d * y : ℕ))
        = ∑ y ∈ S, ∑ n ∈ U y, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp only [U]
          rw [apVonMangoldtSum_def, Nat.floor_natCast, sum_Icc_zero_eq_sum_Icc_one]
      _ = ∑ n ∈ S.biUnion U, ArithmeticFunction.vonMangoldt n := (Finset.sum_biUnion hdisj).symm
      _ = ∑ n ∈ (Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ Nat.Coprime n c),
          ArithmeticFunction.vonMangoldt n := by rw [hbiUnion]
  have hpsi : Chebyshev.psi (frobeniusBound c d) =
      ∑ n ∈ Finset.Icc 1 (frobeniusBound c d), ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hsplit : Finset.Icc 0 (frobeniusBound c d) =
        insert 0 (Finset.Icc 1 (frobeniusBound c d)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have hstep : sumEq52Step3 c d - sumEq52Step2 c d =
      Chebyshev.psi (frobeniusBound c d) -
        ∑ y ∈ S, apVonMangoldtSum (frobeniusBound c d) c (d * y : ℕ) := by
    rw [sumEq52Step3_def, sumEq52Step2_def, Finset.sum_sub_distrib]
    change _ - ((∑ y ∈ S, _) - (∑ y ∈ S, _)) = _; ring
  rw [hstep, hpsi, hsum_ap]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.Icc 1 (frobeniusBound c d)) (fun n ↦ Nat.Coprime n c) ArithmeticFunction.vonMangoldt
  linarith

/-- Exact algebraic difference between line 486 of `main.tex` and $\psi_{c,d}$:
`sumEq52Step3 c d - vonMangoldtRepSum c d` equals the sum of $\Lambda(n)$ over non-representable
$1 \le n \le g_{c,d}$ not coprime to $c$, minus $\sum_{1 \le y \le c,\, (y, c) = 1} \Lambda(dy)$. -/
theorem sumEq52Step3_sub_vonMangoldtRepSum {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    sumEq52Step3 c d - vonMangoldtRepSum c d =
      (∑ n ∈ @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ ¬ isRep c d n)
        (Classical.decPred _) (Finset.Icc 1 (frobeniusBound c d)),
        ArithmeticFunction.vonMangoldt n) -
      ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
        ArithmeticFunction.vonMangoldt (d * y) := by
  classical
  have h32 := sumEq52Step3_sub_sumEq52Step2 hc hcop
  have h12 := sumEq52Step1_sub_sumEq52Step2 hc hcd
  have h01 := vonMangoldtRepSum_sub_sumEq52Step1 hc hcd hcop
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ ¬ Nat.Coprime n c))
    (isRep c d) ArithmeticFunction.vonMangoldt
  have hf1 : ((Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ ¬ Nat.Coprime n c)).filter
      (isRep c d) =
      @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ isRep c d n) (Classical.decPred _)
        (Finset.Icc 1 (frobeniusBound c d)) := by
    ext n; simp only [Finset.mem_filter]; tauto
  have hf2 : ((Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ ¬ Nat.Coprime n c)).filter
      (fun n ↦ ¬ isRep c d n) =
      @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ ¬ isRep c d n) (Classical.decPred _)
        (Finset.Icc 1 (frobeniusBound c d)) := by
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hf1, hf2] at hsplit
  linarith

/-! ### 3. Disproofs of `+ O(1)` on All Three Lines of  -/

private lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private lemma pow_le_frobeniusBound {c b E : ℕ} (hc : 3 ≤ c) (hb : 2 ≤ b) :
    b ^ E ≤ frobeniusBound c (b ^ E + 1) := by
  have hbE1 : 1 ≤ b ^ E := Nat.one_le_pow E b (by omega)
  have h1 := frobeniusBound_add_one (by omega : 1 < c) (by omega : 1 < b ^ E + 1)
  have hsub : b ^ E + 1 - 1 = b ^ E := by omega
  have h2 : 2 * b ^ E ≤ (c - 1) * b ^ E := Nat.mul_le_mul_right (b ^ E) (by omega)
  rw [hsub] at h1; omega

private lemma sum_image_prime_pow_vonMangoldt {p : ℕ} (hp : p.Prime) (E : ℕ) :
    (∑ n ∈ (Finset.Icc 1 E).image (fun α ↦ p ^ α),
      ArithmeticFunction.vonMangoldt n) = (E : ℝ) * Real.log p := by
  rw [Finset.sum_image (fun α₁ _ α₂ _ hα ↦ Nat.pow_right_injective hp.one_lt hα)]
  calc (∑ α ∈ Finset.Icc 1 E, ArithmeticFunction.vonMangoldt (p ^ α))
      = ∑ _α ∈ Finset.Icc 1 E, Real.log p := Finset.sum_congr rfl fun α hα ↦ by
        have hα1 : 1 ≤ α := (Finset.mem_Icc.mp hα).1
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ = (E : ℝ) * Real.log p := by simp [Nat.card_Icc]

/-- Counterexample disproving the `+ O(1)` error bound on line 484 of `main.tex`
(`arXiv:2309.09796v2`) under all standing assumptions and $c \le (\log g_{c,d})^{43}$. -/
theorem erratum_eq5_2_line484_not_O1 (M : ℝ) (C₀ : ℕ) :
    ∃ c d : ℕ, C₀ ≤ c ∧ 1 < c ∧ c < d ∧ Nat.Coprime c d ∧
      (c : ℝ) ≤ (Real.log (frobeniusBound c d)) ^ 43 ∧
      M < |vonMangoldtRepSum c d - sumEq52Step1 c d| := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max C₀ 3)
  have hp3 : 3 ≤ p := (le_max_right C₀ 3).trans hp_ge
  let k : ℕ := max (2 * p) (Nat.ceil (max M 0) + 1)
  have hk_ge : 2 * p ≤ k := le_max_left _ _
  have hk_M : Nat.ceil (max M 0) + 1 ≤ k := le_max_right _ _
  let d : ℕ := p ^ k + 1
  have hpd_lt : p < d := by have : p ≤ p ^ k := Nat.le_self_pow (by omega) p; omega
  have hcop : Nat.Coprime p d := by
    rw [hp.coprime_iff_not_dvd]; intro hdvd
    have hle := Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right (dvd_pow_self p (by omega))).mp hdvd)
    omega
  have hpow_le_g : p ^ k ≤ frobeniusBound p d := pow_le_frobeniusBound hp3 (by omega)
  have hlogp_gt : 1 < Real.log p :=
    log_three_gt_one.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hp3))
  have hlogg_ge_p : (p : ℝ) ≤ Real.log (frobeniusBound p d) := by
    have hcast : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log p := by
      push_cast; rw [Real.log_pow]
    have hlogg_ge := Real.log_le_log (by positivity : (0 : ℝ) < (p ^ k : ℕ))
      (Nat.cast_le.mpr hpow_le_g)
    rw [hcast] at hlogg_ge
    have hkR : (p : ℝ) ≤ k := by exact_mod_cast (by omega : p ≤ k)
    nlinarith
  have hregime : (p : ℝ) ≤ (Real.log (frobeniusBound p d)) ^ 43 :=
    hlogg_ge_p.trans (le_self_pow₀
      ((by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p).trans hlogg_ge_p) (by norm_num))
  have hsub : (Finset.Icc 1 k).image (fun j ↦ p ^ j) ⊆
      @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n p ∧ isRep p d n) (Classical.decPred _)
        (Finset.Icc 1 (frobeniusBound p d)) := by
    intro n hn; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn; rw [Finset.mem_Icc] at hj
    rw [@Finset.mem_filter ℕ _ (Classical.decPred _), Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_pow j p (by omega),
      (Nat.pow_le_pow_right (by omega) hj.2).trans hpow_le_g⟩, ?_, ?_⟩
    · intro hcop_j
      have hle := Nat.le_of_dvd Nat.one_pos
        (hcop_j.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (by omega)) (dvd_refl p))
      omega
    · exact (isRep_def p d (p ^ j)).mpr
        ⟨p ^ (j - 1), 0, by rw [mul_zero, add_zero, ← pow_succ', Nat.sub_add_cancel hj.1]⟩
  have hdiff_ge : (k : ℝ) * Real.log p ≤ vonMangoldtRepSum p d - sumEq52Step1 p d := by
    rw [vonMangoldtRepSum_sub_sumEq52Step1 (by omega) hpd_lt hcop,
      ← sum_image_prime_pow_vonMangoldt hp k]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hM_lt : M < |vonMangoldtRepSum p d - sumEq52Step1 p d| := by
    have hk_gt_M : M < (k : ℝ) := by
      have hceil : max M 0 ≤ Nat.ceil (max M 0) := Nat.le_ceil _
      have hk_R : (Nat.ceil (max M 0) : ℝ) + 1 ≤ k := by exact_mod_cast hk_M
      linarith [le_max_left M 0]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact ((hk_gt_M.trans (lt_mul_of_one_lt_right hk_pos hlogp_gt)).trans_le hdiff_ge).trans_le
      (le_abs_self _)
  exact ⟨p, d, (le_max_left C₀ 3).trans hp_ge, by omega, hpd_lt, hcop, hregime, hM_lt⟩

/-- Counterexample disproving the `+ O(1)` error bound on line 485 of `main.tex`
(`arXiv:2309.09796v2`) under all standing assumptions and $c \le (\log g_{c,d})^{43}$. -/
theorem erratum_eq5_2_line485_not_O1 (M : ℝ) (C₀ : ℕ) :
    ∃ c d : ℕ, C₀ ≤ c ∧ 1 < c ∧ c < d ∧ Nat.Coprime c d ∧
      (c : ℝ) ≤ (Real.log (frobeniusBound c d)) ^ 43 ∧
      M < |sumEq52Step1 c d - sumEq52Step2 c d| := by
  let c : ℕ := max C₀ 2
  have hc2 : 2 ≤ c := le_max_right C₀ 2
  let R : ℝ := max M (c : ℝ) + 1
  let N : ℕ := max (c + 2) (Nat.ceil (Real.exp R) + 2)
  obtain ⟨d, hd_ge, hd⟩ := Nat.exists_infinite_primes N
  have hcd : c < d := by have : c + 2 ≤ N := le_max_left _ _; omega
  have hcop : Nat.Coprime c d := by
    rw [Nat.coprime_comm, hd.coprime_iff_not_dvd]; intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hexp_le_g : Real.exp R ≤ frobeniusBound c d := by
    have h1 := frobeniusBound_add_one (by omega : 1 < c) (by omega : 1 < d)
    have h2 : d - 1 ≤ (c - 1) * (d - 1) := Nat.le_mul_of_pos_left (d - 1) (by omega)
    have h3 : Nat.ceil (Real.exp R) + 2 ≤ d := (le_max_right _ _).trans hd_ge
    exact (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (Real.exp R) ≤ frobeniusBound c d))
  have hlogg_ge : R ≤ Real.log (frobeniusBound c d) :=
    Real.log_exp R ▸ Real.log_le_log (Real.exp_pos R) hexp_le_g
  have hregime : (c : ℝ) ≤ (Real.log (frobeniusBound c d)) ^ 43 := by
    have hc_le_log : (c : ℝ) ≤ Real.log (frobeniusBound c d) :=
      (by linarith [le_max_right M (c : ℝ)] : (c : ℝ) ≤ R).trans hlogg_ge
    exact hc_le_log.trans (le_self_pow₀
      ((by exact_mod_cast (by omega : 1 ≤ c) : (1 : ℝ) ≤ c).trans hc_le_log) (by norm_num))
  have hdiff_ge : Real.log d ≤ sumEq52Step1 c d - sumEq52Step2 c d := by
    rw [sumEq52Step1_sub_sumEq52Step2 (by omega) hcd]
    have h1_mem : 1 ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.coprime_one_left c⟩
    have hle := Finset.single_le_sum
      (fun y _ ↦ ArithmeticFunction.vonMangoldt_nonneg (n := d * y)) h1_mem
    rwa [mul_one, ArithmeticFunction.vonMangoldt_apply_prime hd] at hle
  have hM_lt : M < |sumEq52Step1 c d - sumEq52Step2 c d| := by
    have hR_lt_d : Real.exp R < d := by
      have hceil : Real.exp R ≤ Nat.ceil (Real.exp R) := Nat.le_ceil _
      have h3 : (Nat.ceil (Real.exp R) : ℝ) + 2 ≤ d :=
        by exact_mod_cast (le_max_right _ _).trans hd_ge
      linarith
    have hlogd : R < Real.log d := Real.log_exp R ▸ Real.log_lt_log (Real.exp_pos R) hR_lt_d
    exact ((by linarith [le_max_left M (c : ℝ)] : M < R).trans hlogd).trans_le
      (hdiff_ge.trans (le_abs_self _))
  exact ⟨c, d, le_max_left C₀ 2, by omega, hcd, hcop, hregime, hM_lt⟩

private lemma not_isPrimePow_cube_add_one {a : ℕ} (ha : 16 ≤ a) :
    ¬ IsPrimePow (a ^ 3 + 1) := by
  intro hpp; rw [isPrimePow_nat_iff] at hpp
  obtain ⟨q, k, hq, _, hpow⟩ := hpp
  have ha_sq : a ≤ a ^ 2 := by nlinarith
  have hfac : a ^ 3 + 1 = (a + 1) * (a ^ 2 - a + 1) := by zify [ha_sq]; ring
  have hdvd1 : a + 1 ∣ q ^ k := ⟨a ^ 2 - a + 1, by linarith⟩
  have hdvd2 : a ^ 2 - a + 1 ∣ q ^ k := ⟨a + 1, by linarith⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hq).mp hdvd1
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp hdvd2
  have hi_pos : 1 ≤ i := by
    by_contra hi0; have : i = 0 := by omega
    rw [this, pow_zero] at hi; omega
  have hj_pos : 1 ≤ j := by
    by_contra hj0; have : j = 0 := by omega
    rw [this, pow_zero] at hj; have : 2 * a ≤ a ^ 2 := by nlinarith
    omega
  have hq_dvd1 : q ∣ a + 1 := hi ▸ dvd_pow_self q (by omega)
  have hq_dvd2 : q ∣ a ^ 2 - a + 1 := hj ▸ dvd_pow_self q (by omega)
  have hq_dvd3 : q ∣ 3 := by
    have heq : a ^ 2 - a + 1 = (a + 1) * (a - 2) + 3 := by
      zify [ha_sq, show 2 ≤ a by omega]; ring
    rw [heq] at hq_dvd2
    exact (Nat.dvd_add_right (hq_dvd1.mul_right (a - 2))).mp hq_dvd2
  have hq3 : q = 3 := ((Nat.Prime.dvd_iff_eq (by decide) hq.ne_one).mp hq_dvd3).symm
  subst hq3
  obtain ⟨t, ht⟩ := hq_dvd1
  have hnot9 : ¬ 9 ∣ a ^ 2 - a + 1 := by
    intro h9
    have h9Z : (9 : ℤ) ∣ ((a ^ 2 - a + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h9
    have hcast : ((a ^ 2 - a + 1 : ℕ) : ℤ) = 9 * ((t : ℤ) ^ 2 - t) + 3 := by
      zify [ha_sq]
      have haZ : (a : ℤ) = 3 * t - 1 := by linarith [show (a : ℤ) + 1 = 3 * t by exact_mod_cast ht]
      rw [haZ]; ring
    rw [hcast] at h9Z
    have h3Z : (9 : ℤ) ∣ 3 := (Int.dvd_add_right ⟨(t : ℤ) ^ 2 - t, by ring⟩).mp h9Z
    omega
  have hj_lt2 : j < 2 := by
    by_contra hj2
    have h9_dvd : 9 ∣ 3 ^ j := by
      rw [show 9 = 3 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 3 (by omega)
    rw [← hj] at h9_dvd; exact hnot9 h9_dvd
  have hj1 : j = 1 := by omega
  rw [hj1, pow_one] at hj
  have : 4 ≤ a ^ 2 - a + 1 := by nlinarith
  omega

private lemma vonMangoldt_mul_eq_zero_of_not_isPrimePow {d y : ℕ} (hd2 : 2 ≤ d)
    (hd_not : ¬ IsPrimePow d) : ArithmeticFunction.vonMangoldt (d * y) = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]; intro hpp
  rw [isPrimePow_nat_iff] at hpp; obtain ⟨q, k, hq, _, hpow⟩ := hpp
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hq).mp ⟨y, hpow⟩
  have hi_pos : 0 < i := by
    by_contra hi0; have : i = 0 := by omega
    rw [this, pow_zero] at hi; omega
  exact hd_not (hi ▸ hq.isPrimePow.pow hi_pos.ne')

/-- Counterexample disproving the `+ O(1)` error bound on line 486 of `main.tex`
(`arXiv:2309.09796v2`) under all standing assumptions and $c \le (\log g_{c,d})^{43}$. -/
theorem erratum_eq5_2_line486_not_O1 (M : ℝ) (C₀ : ℕ) :
    ∃ c d : ℕ, C₀ ≤ c ∧ 1 < c ∧ c < d ∧ Nat.Coprime c d ∧
      (c : ℝ) ≤ (Real.log (frobeniusBound c d)) ^ 43 ∧
      M < |vonMangoldtRepSum c d - sumEq52Step3 c d| := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max C₀ 5)
  have hp5 : 5 ≤ p := (le_max_right C₀ 5).trans hp_ge
  let s : ℕ := 2 * max p (Nat.ceil (max M 0) + 1) + 1
  have hs_ge : 2 * p ≤ s := by have : p ≤ max p (Nat.ceil (max M 0) + 1) := le_max_left _ _; omega
  have hs_M : Nat.ceil (max M 0) + 1 ≤ s := by
    have : Nat.ceil (max M 0) + 1 ≤ max p (Nat.ceil (max M 0) + 1) := le_max_right _ _; omega
  let c : ℕ := 2 * p
  let E : ℕ := 3 * (p - 1) * s
  let d : ℕ := 2 ^ E + 1
  have hE_ge : 2 * c ≤ E := by
    have h1 : 12 ≤ 3 * (p - 1) := by omega
    calc 2 * c = 4 * p := by dsimp [c]; ring
      _ ≤ 12 * s := by omega
      _ ≤ 3 * (p - 1) * s := Nat.mul_le_mul_right s h1
  have hcd : c < d := by
    have hlt1 : c < 2 ^ c := Nat.lt_two_pow_self
    have hle2 : 2 ^ c ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcop : Nat.Coprime c d := by
    rw [show c = 2 * p from rfl, Nat.coprime_mul_iff_left]
    constructor
    · rw [Nat.prime_two.coprime_iff_not_dvd]; intro h2
      have h2_one : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp h2; omega
    · rw [hp.coprime_iff_not_dvd]; intro hp_dvd
      have hcop2p : Nat.Coprime 2 p := by
        rw [Nat.prime_two.coprime_iff_not_dvd]; intro h2p
        rcases (Nat.dvd_prime hp).mp h2p with h21 | rfl <;> omega
      have htot : 2 ^ (p - 1) ≡ 1 [MOD p] := Nat.totient_prime hp ▸ Nat.ModEq.pow_totient hcop2p
      have hpow_mod : 2 ^ E ≡ 1 [MOD p] := by
        have heq : E = (p - 1) * (3 * s) := by dsimp [E]; ring
        rw [heq, pow_mul]; simpa using htot.pow (3 * s)
      have hp_le : p ≤ 2 :=
        Nat.le_of_dvd (by norm_num) (Nat.modEq_zero_iff_dvd.mp
          ((by simpa [d] using hpow_mod.add_right 1 : d ≡ 2 [MOD p]).symm.trans
            (Nat.modEq_zero_iff_dvd.mpr hp_dvd)))
      omega
  have hpow_le_g : 2 ^ E ≤ frobeniusBound c d :=
    pow_le_frobeniusBound (by omega) (by norm_num)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hregime : (c : ℝ) ≤ (Real.log (frobeniusBound c d)) ^ 43 := by
    have hcast : Real.log ((2 ^ E : ℕ) : ℝ) = (E : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    have hlogg_ge := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ E : ℕ))
      (Nat.cast_le.mpr hpow_le_g)
    rw [hcast] at hlogg_ge
    have hc_le_E2 : (c : ℝ) ≤ (E : ℝ) / 2 := by
      have hR : (2 * c : ℝ) ≤ E := by exact_mod_cast hE_ge
      linarith
    have hc_le_log : (c : ℝ) ≤ Real.log (frobeniusBound c d) :=
      hc_le_E2.trans ((mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg E)).trans_eq'
        (by ring) |>.trans hlogg_ge)
    exact hc_le_log.trans (le_self_pow₀
      ((by exact_mod_cast (by omega : 1 ≤ c) : (1 : ℝ) ≤ c).trans hc_le_log) (by norm_num))
  have hd_not_pp : ¬ IsPrimePow d := by
    let a : ℕ := 2 ^ ((p - 1) * s)
    have ha16 : 16 ≤ a := by
      have hexp : 4 ≤ (p - 1) * s := Nat.mul_le_mul (show 4 ≤ p - 1 by omega) (show 1 ≤ s by omega)
      exact (by norm_num : 16 = 2 ^ 4).le.trans (Nat.pow_le_pow_right (by norm_num) hexp)
    have hd_eq : d = a ^ 3 + 1 := by dsimp [d, a, E]; rw [← pow_mul]; congr 1; ring
    exact hd_eq ▸ not_isPrimePow_cube_add_one ha16
  have hsub : (Finset.Icc 1 E).image (fun α ↦ 2 ^ α) ⊆
      @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ ¬ isRep c d n) (Classical.decPred _)
        (Finset.Icc 1 (frobeniusBound c d)) := by
    intro n hn; obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hn; rw [Finset.mem_Icc] at hα
    rw [@Finset.mem_filter ℕ _ (Classical.decPred _), Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_pow α 2 (by norm_num),
      (Nat.pow_le_pow_right (by norm_num) hα.2).trans hpow_le_g⟩, ?_, ?_⟩
    · intro hcop_α
      have h2_one : 2 ∣ 1 := hcop_α.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self 2 (by omega)) ⟨p, rfl⟩
      omega
    · rw [isRep_def]; rintro ⟨x, y, hxy⟩
      have h2_lt_d : 2 ^ α < d :=
        (Nat.pow_le_pow_right (by norm_num) hα.2).trans_lt (by dsimp [d]; omega)
      have hy0 : y = 0 := by
        by_contra hy_ne
        have hdy : d ≤ d * y := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hy_ne)
        omega
      rw [hy0, mul_zero, add_zero] at hxy
      have hp_dvd : p ∣ 2 ^ α := ⟨2 * x, by dsimp [c] at hxy; linarith⟩
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hp_dvd)
      omega
  have hdiff_ge : (E : ℝ) * Real.log 2 ≤ sumEq52Step3 c d - vonMangoldtRepSum c d := by
    rw [sumEq52Step3_sub_vonMangoldtRepSum (by omega) hcd hcop]
    have hsum_dy_zero : (∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
        ArithmeticFunction.vonMangoldt (d * y)) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ vonMangoldt_mul_eq_zero_of_not_isPrimePow (by omega) hd_not_pp
    have hsum_img : (∑ n ∈ (Finset.Icc 1 E).image (fun α ↦ 2 ^ α),
        ArithmeticFunction.vonMangoldt n) = (E : ℝ) * Real.log 2 := by
      simpa using sum_image_prime_pow_vonMangoldt Nat.prime_two E
    rw [hsum_dy_zero, sub_zero, ← hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hM_lt : M < |vonMangoldtRepSum c d - sumEq52Step3 c d| := by
    have hE_gt_M : M < (E : ℝ) * Real.log 2 := by
      have hceil : max M 0 ≤ Nat.ceil (max M 0) := Nat.le_ceil _
      have hs_R : (Nat.ceil (max M 0) : ℝ) + 1 ≤ s := by exact_mod_cast hs_M
      have hM_lt_s : M < s := by linarith [le_max_left M 0]
      have hE_cast : (E : ℝ) = 3 * ((p : ℝ) - 1) * s := by
        dsimp [E]; push_cast [show 1 ≤ p by omega]; ring
      have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      have h6s : 6 * (s : ℝ) ≤ (E : ℝ) * (1 / 2 : ℝ) := by rw [hE_cast]; nlinarith
      have hE_mul : (E : ℝ) * (1 / 2 : ℝ) < (E : ℝ) * Real.log 2 :=
        mul_lt_mul_of_pos_left hlog2_gt (by exact_mod_cast (by omega : 0 < E))
      linarith
    rw [abs_sub_comm]
    exact (hE_gt_M.trans_le hdiff_ge).trans_le (le_abs_self _)
  exact ⟨c, d, (le_max_left C₀ 5).trans (by omega), by omega, hcd, hcop, hregime, hM_lt⟩

/-! ### 4. Sharp Repaired $O((\log g_{c,d})^2)$ Bounds -/

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) :
    (∑ b ∈ s.biUnion f, g b) ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
    have hnn : 0 ≤ ∑ b ∈ f a ∩ s.biUnion f, g b := Finset.sum_nonneg fun b _ ↦ hg b
    linarith

/-- Sum of $\Lambda(n)$ over $1 \le n \le N$ not coprime to $q \ge 1$ is at most
$2 \log q \cdot \log N$. -/
theorem sum_Icc_vonMangoldt_not_coprime_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) ≤ 2 * Real.log q * Real.log N := by
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q) ⊆
      q.primeFactors.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)) := by
    intro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (hn.2 : Nat.gcd n q ≠ 1)
    rw [Finset.mem_biUnion]
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_right n q), by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, hpdvd.trans (Nat.gcd_dvd_left n q)⟩⟩
  have hsum_le : (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) ≤ (q.primeFactors.card : ℝ) * Real.log N := by
    calc (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n)
        ≤ ∑ n ∈ q.primeFactors.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ p ∈ q.primeFactors, ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n),
            ArithmeticFunction.vonMangoldt n :=
          sum_biUnion_le_sum q.primeFactors _ (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ ∑ _p ∈ q.primeFactors, Real.log N := Finset.sum_le_sum fun p hp ↦
          Chebyshev.sum_Icc_vonMangoldt_dvd_prime_le_log (Nat.prime_of_mem_primeFactors hp) N
      _ = (q.primeFactors.card : ℝ) * Real.log N := by simp
  have hpow_le : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hcard_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
    have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ q.primeFactors.card : ℕ))
      (Nat.cast_le.mpr hpow_le)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_pow
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnn : (0 : ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
    nlinarith
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (Real.log_natCast_nonneg N))

/-- Sum of $\Lambda(dy)$ over $1 \le y \le c$ with $\gcd(y, c) = 1$ is at most $\log(cd)$. -/
theorem sum_coprime_vonMangoldt_mul_le {c d : ℕ} (hc : 1 < c) (hcd : c < d) :
    (∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
      ArithmeticFunction.vonMangoldt (d * y)) ≤ Real.log (c * d) := by
  by_cases hpp : IsPrimePow d
  · rw [isPrimePow_nat_iff] at hpp; obtain ⟨p, a, hp, ha_pos, rfl⟩ := hpp
    let K : ℕ := Nat.log p c
    have hsub : (Finset.Icc 1 c).filter (fun y ↦
        Nat.Coprime y c ∧ ArithmeticFunction.vonMangoldt (p ^ a * y) ≠ 0) ⊆
        (Finset.Icc 0 K).image (fun b ↦ p ^ b) := by
      intro y hy; rw [Finset.mem_filter, Finset.mem_Icc] at hy
      have hΛ := hy.2.2; rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
      obtain ⟨q, k, hq, _, hpow⟩ := hΛ
      have hpa_dvd : p ^ a ∣ q ^ k := ⟨y, hpow⟩
      have hp_dvd : p ∣ q ^ k := (dvd_pow_self p ha_pos.ne').trans hpa_dvd
      have hpq : q = p := (Nat.Prime.dvd_iff_eq hq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_dvd)
      rw [hpq] at hpow
      have hle_ak : a ≤ k :=
        (Nat.pow_le_pow_iff_right hp.one_lt).mp
          ((Nat.le_mul_of_pos_right _ (by omega)).trans_eq hpow.symm)
      have hy_eq : y = p ^ (k - a) := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a)
        (by rw [← hpow, ← pow_add, Nat.add_sub_of_le hle_ak])
      exact Finset.mem_image.mpr ⟨k - a, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        Nat.le_log_of_pow_le hp.one_lt (hy_eq ▸ hy.1.2)⟩, hy_eq.symm⟩
    have hsum_nz : (∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
        ArithmeticFunction.vonMangoldt (p ^ a * y)) =
        ∑ y ∈ (Finset.Icc 1 c).filter (fun y ↦
          Nat.Coprime y c ∧ ArithmeticFunction.vonMangoldt (p ^ a * y) ≠ 0),
          ArithmeticFunction.vonMangoldt (p ^ a * y) := by
      rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hΛ : ArithmeticFunction.vonMangoldt (p ^ a * y) = 0 <;> simp [hΛ]
    have hsum_img : (∑ y ∈ (Finset.Icc 0 K).image (fun b ↦ p ^ b),
        ArithmeticFunction.vonMangoldt (p ^ a * y)) = ((K + 1 : ℕ) : ℝ) * Real.log p := by
      rw [Finset.sum_image (fun b₁ _ b₂ _ hb ↦ Nat.pow_right_injective hp.one_lt hb)]
      calc (∑ b ∈ Finset.Icc 0 K, ArithmeticFunction.vonMangoldt (p ^ a * p ^ b))
          = ∑ _b ∈ Finset.Icc 0 K, Real.log p := Finset.sum_congr rfl fun b _ ↦ by
            rw [← pow_add, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
              ArithmeticFunction.vonMangoldt_apply_prime hp]
        _ = ((K + 1 : ℕ) : ℝ) * Real.log p := by simp [Nat.card_Icc]
    have hK_log : (K : ℝ) * Real.log p ≤ Real.log c := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp.pos K))
        (Nat.cast_le.mpr (Nat.pow_log_le_self p (by omega)))
      simpa [Nat.cast_pow, Real.log_pow] using hlog
    have hp_log : Real.log p ≤ Real.log (p ^ a : ℕ) :=
      Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (Nat.le_self_pow (by omega) p))
    have hlog_mul : Real.log c + Real.log (p ^ a : ℕ) = Real.log (c * (p ^ a : ℕ)) := by
      rw [← Real.log_mul (by exact_mod_cast (by omega : c ≠ 0))
        (by exact_mod_cast (pow_pos hp.pos a).ne')]
    rw [hsum_nz]
    calc (∑ y ∈ (Finset.Icc 1 c).filter (fun y ↦
            Nat.Coprime y c ∧ ArithmeticFunction.vonMangoldt (p ^ a * y) ≠ 0),
            ArithmeticFunction.vonMangoldt (p ^ a * y))
        ≤ ∑ y ∈ (Finset.Icc 0 K).image (fun b ↦ p ^ b),
            ArithmeticFunction.vonMangoldt (p ^ a * y) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      _ = (K : ℝ) * Real.log p + Real.log p := by rw [hsum_img]; push_cast; ring
      _ ≤ Real.log c + Real.log (p ^ a : ℕ) := add_le_add hK_log hp_log
      _ = Real.log (c * (p ^ a : ℕ)) := hlog_mul
  · have hzero : (∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
        ArithmeticFunction.vonMangoldt (d * y)) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ vonMangoldt_mul_eq_zero_of_not_isPrimePow (by omega) hpp
    rw [hzero]; exact Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ c * d))

private lemma le_frobeniusBound_of_ne {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) : c ≤ frobeniusBound c d := by
  rcases eq_or_lt_of_le (show 2 ≤ c by omega) with rfl | hc3
  · exact (by omega : 2 ≤ 3).trans (three_le_frobeniusBound (by omega) hcd hcop hne)
  · have hsq := sq_sub_sub_one_le_frobeniusBound hc hcd
    have : 2 * c + 1 ≤ c ^ 2 := by nlinarith
    omega

private lemma log_frobeniusBound_gt_one {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    1 < Real.log (frobeniusBound c d) := by
  have hg3 : (3 : ℝ) ≤ frobeniusBound c d :=
    by exact_mod_cast three_le_frobeniusBound (by omega) hcd hcop hne
  exact log_three_gt_one.trans_le (Real.log_le_log (by norm_num) hg3)

private lemma log_mul_le_three_mul_log_sq {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    Real.log (c * d) ≤ 3 * (Real.log (frobeniusBound c d)) ^ 2 := by
  have hlogg : 1 < Real.log (frobeniusBound c d) := log_frobeniusBound_gt_one hc hcd hcop hne
  have hmul : (c : ℝ) * d ≤ (10 / 3 : ℝ) * frobeniusBound c d := by
    have h3 : (3 : ℝ) * (c * d) ≤ 10 * (frobeniusBound c d : ℝ) :=
      by exact_mod_cast three_mul_le_ten_mul_frobeniusBound hc hcd hcop hne
    linarith
  have hcd_pos : (0 : ℝ) < (c : ℝ) * d :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hg_pos : (0 : ℝ) < frobeniusBound c d := Nat.cast_pos.mpr (frobeniusBound_pos hc hcd)
  have hlog_cd : Real.log ((c : ℝ) * d) ≤
      Real.log (10 / 3 : ℝ) + Real.log (frobeniusBound c d) :=
    (Real.log_le_log hcd_pos hmul).trans_eq (Real.log_mul (by norm_num) hg_pos.ne')
  have hlog103 : Real.log (10 / 3 : ℝ) < 2 := by
    have hexp2 : (10 / 3 : ℝ) < Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      have hexp : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) hexp2
  have hsq : Real.log (frobeniusBound c d) ≤ (Real.log (frobeniusBound c d)) ^ 2 :=
    le_self_pow₀ hlogg.le (by norm_num)
  have h1sq : 1 ≤ (Real.log (frobeniusBound c d)) ^ 2 := by nlinarith
  linarith

private lemma abs_sum_not_coprime_le_two_sq {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    (∑ n ∈ (Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ ¬ Nat.Coprime n c),
      ArithmeticFunction.vonMangoldt n) ≤ 2 * (Real.log (frobeniusBound c d)) ^ 2 := by
  have h1 := sum_Icc_vonMangoldt_not_coprime_le (by omega : 1 ≤ c) (frobeniusBound c d)
  have hlogc : Real.log c ≤ Real.log (frobeniusBound c d) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < c))
      (by exact_mod_cast le_frobeniusBound_of_ne hc hcd hcop hne)
  have hlogg_nn : 0 ≤ Real.log (frobeniusBound c d) :=
    zero_le_one.trans (log_frobeniusBound_gt_one hc hcd hcop hne).le
  calc (∑ n ∈ (Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ ¬ Nat.Coprime n c),
          ArithmeticFunction.vonMangoldt n)
      ≤ 2 * Real.log c * Real.log (frobeniusBound c d) := h1
    _ ≤ 2 * Real.log (frobeniusBound c d) * Real.log (frobeniusBound c d) := by nlinarith
    _ = 2 * (Real.log (frobeniusBound c d)) ^ 2 := by ring

/-- Repaired bound for line 484 of :
$|\psi_{c,d} - \mathrm{sumEq52Step1}(c, d)| \le 5(\log g_{c,d})^2$. -/
theorem abs_vonMangoldtRepSum_sub_sumEq52Step1_le {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    |vonMangoldtRepSum c d - sumEq52Step1 c d| ≤ 5 * (Real.log (frobeniusBound c d)) ^ 2 := by
  rw [vonMangoldtRepSum_sub_sumEq52Step1 hc hcd hcop]
  have hnn : 0 ≤ ∑ n ∈ @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ isRep c d n)
      (Classical.decPred _) (Finset.Icc 1 (frobeniusBound c d)),
      ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonneg hnn]
  have hsub : @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ isRep c d n)
      (Classical.decPred _) (Finset.Icc 1 (frobeniusBound c d)) ⊆
      (Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ ¬ Nat.Coprime n c) := by
    intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg).trans
    (abs_sum_not_coprime_le_two_sq hc hcd hcop hne)
  linarith [sq_nonneg (Real.log (frobeniusBound c d))]

/-- Repaired bound for line 485 of :
$|\mathrm{sumEq52Step1}(c, d) - \mathrm{sumEq52Step2}(c, d)| \le 5(\log g_{c,d})^2$. -/
theorem abs_sumEq52Step1_sub_sumEq52Step2_le {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    |sumEq52Step1 c d - sumEq52Step2 c d| ≤ 5 * (Real.log (frobeniusBound c d)) ^ 2 := by
  rw [sumEq52Step1_sub_sumEq52Step2 hc hcd]
  have hnn : 0 ≤ ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
      ArithmeticFunction.vonMangoldt (d * y) :=
    Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonneg hnn]
  have h1 := (sum_coprime_vonMangoldt_mul_le hc hcd).trans
    (log_mul_le_three_mul_log_sq hc hcd hcop hne)
  linarith [sq_nonneg (Real.log (frobeniusBound c d))]

/-- Repaired bound for line 486 of :
$|\mathrm{sumEq52Step3}(c, d) - \psi_{c,d}| \le 5(\log g_{c,d})^2$. -/
theorem abs_sumEq52Step3_sub_vonMangoldtRepSum_le {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    |sumEq52Step3 c d - vonMangoldtRepSum c d| ≤ 5 * (Real.log (frobeniusBound c d)) ^ 2 := by
  rw [sumEq52Step3_sub_vonMangoldtRepSum hc hcd hcop]
  let A := ∑ n ∈ @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ ¬ isRep c d n)
      (Classical.decPred _) (Finset.Icc 1 (frobeniusBound c d)),
      ArithmeticFunction.vonMangoldt n
  let B := ∑ y ∈ (Finset.Icc 1 c).filter (Nat.Coprime · c),
      ArithmeticFunction.vonMangoldt (d * y)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have htri : |A - B| ≤ A + B := by
    simpa [abs_of_nonneg hA_nn, abs_of_nonneg hB_nn] using abs_sub A B
  have hsub : @Finset.filter ℕ (fun n ↦ ¬ Nat.Coprime n c ∧ ¬ isRep c d n)
      (Classical.decPred _) (Finset.Icc 1 (frobeniusBound c d)) ⊆
      (Finset.Icc 1 (frobeniusBound c d)).filter (fun n ↦ ¬ Nat.Coprime n c) := by
    intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
  have hA_le : A ≤ 2 * (Real.log (frobeniusBound c d)) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg).trans
      (abs_sum_not_coprime_le_two_sq hc hcd hcop hne)
  have hB_le : B ≤ 3 * (Real.log (frobeniusBound c d)) ^ 2 :=
    (sum_coprime_vonMangoldt_mul_le hc hcd).trans
      (log_mul_le_three_mul_log_sq hc hcd hcop hne)
  linarith

end Papers.arxiv_2309_09796
