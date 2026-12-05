module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Kwan, Lele Wang, "Constructions
   for Nonadaptive Tropical Group Testing", arXiv:2305.05112 (v1),
   https://arxiv.org/abs/2305.05112v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05112.Defs
import Mathlib.Tactic

/-!
# Combinatorial Tropical Codes from Doubly Disjunct Block Designs (Theorem 1)

This module formalizes Section II, Theorem 1 (`\label{thm:code from doubly disjunct}`, Wang–Gabrys–
Vardy Theorem 31) of "Constructions for Nonadaptive Tropical Group Testing" by Nicholas Kwan and
Lele Wang (`arXiv:2305.05112v1`) under standard Lean axioms.

Given any $(d - 1)$-doubly disjunct block design $\mathcal{F}$ with $n$ blocks on $t$ vertices (or
its $t \times n$ binary incidence matrix $M$), the exponential schedule matrix
`expScheduleMatrix M` with entries $S_{i, j} = 2^{i + j t}$ for $M_{i, j} = 1$ and $\infty$
otherwise is a combinatorial $(t, n, d)$-tropical code with maximum delay at most $2^{n(t + 1)}$.
The proof follows the bipartite alternating even-cycle power-of-two sum argument described in
Section II of the paper.

## Main declarations

* `Papers.arxiv_2305_05112.isTropicalCode_expScheduleMatrix`,
  `Papers.arxiv_2305_05112.isTropicalCode_expScheduleMatrix_of_exact`:
  `expScheduleMatrix M` is a $(t, n, d)$-tropical code whenever $M$ is $(d - 1)$-doubly disjunct
  (in the at-most-$(d - 1)$ or exact-$(d - 1)$ sense).
* `Papers.arxiv_2305_05112.exists_tropicalCode_of_isDoublyDisjunctMatrix`,
  `Papers.arxiv_2305_05112.exists_tropicalCode_of_isExactDoublyDisjunctMatrix`:
  Matrix formulations of Theorem 1 yielding $S$ with `scheduleIncidenceMatrix S = M` and
  `maxDelay S ≤ 2 ^ (n * (t + 1))`.
* `Papers.arxiv_2305_05112.exists_tropicalCode_of_isDoublyDisjunctDesign`,
  `Papers.arxiv_2305_05112.exists_tropicalCode_of_isExactDoublyDisjunctDesign`:
  Block-design formulations of Theorem 1 directly taking a $(d - 1)$-doubly disjunct block design
  $\mathcal{F} \subseteq 2^{[t]}$ with $n$ blocks and an enumeration $B : \mathrm{Fin}\ n \to
  \mathrm{Finset}\ (\mathrm{Fin}\ t)$ of its columns.

## Source correspondence

* Section II, Theorem 1 (`\label{thm:code from doubly disjunct}`, lines 261–274):
  `isTropicalCode_expScheduleMatrix`, `isTropicalCode_expScheduleMatrix_of_exact`,
  `exists_tropicalCode_of_isDoublyDisjunctMatrix`,
  `exists_tropicalCode_of_isExactDoublyDisjunctMatrix`,
  `exists_tropicalCode_of_isDoublyDisjunctDesign`,
  `exists_tropicalCode_of_isExactDoublyDisjunctDesign`.
-/

@[expose] public section

namespace Papers.arxiv_2305_05112

open Finset Matrix

/-! ### Section II, Theorem 1: Tropical Codes from Doubly Disjunct Block Designs -/

private def untopNat (a : WithTop ℕ) : ℕ :=
  a.untopD 0

private theorem coe_untopNat_of_ne_top {a : WithTop ℕ} (ha : a ≠ ⊤) :
    ((untopNat a : ℕ) : WithTop ℕ) = a := by
  rcases a with _ | n
  · exact (ha rfl).elim
  · rfl

private theorem sum_range_two_pow (m : ℕ) :
    (∑ e ∈ Finset.range m, (2 : ℤ) ^ e) = (2 : ℤ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem sum_sign_two_pow_ne_zero {E : Finset ℕ} (hE : E.Nonempty)
    {σ : ℕ → ℤ} (hσ : ∀ e ∈ E, σ e = 1 ∨ σ e = -1) :
    ∑ e ∈ E, σ e * (2 : ℤ) ^ e ≠ 0 := by
  let eMax : ℕ := E.max' hE
  have heMax : eMax ∈ E := Finset.max'_mem E hE
  have hsplit :
      (∑ e ∈ E, σ e * (2 : ℤ) ^ e) =
        σ eMax * (2 : ℤ) ^ eMax + ∑ e ∈ E.erase eMax, σ e * (2 : ℤ) ^ e := by
    rw [← Finset.add_sum_erase E _ heMax]
  have habs_term : ∀ e ∈ E, |σ e * (2 : ℤ) ^ e| = (2 : ℤ) ^ e := by
    intro e he
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ e)]
    rcases hσ e he with h | h <;> simp [h]
  have herase_sub : E.erase eMax ⊆ Finset.range eMax := by
    intro e he
    rw [Finset.mem_erase] at he
    rw [Finset.mem_range]
    have hle : e ≤ eMax := Finset.le_max' E e he.2
    omega
  have hrem_bound :
      |∑ e ∈ E.erase eMax, σ e * (2 : ℤ) ^ e| < (2 : ℤ) ^ eMax := by
    calc
      |∑ e ∈ E.erase eMax, σ e * (2 : ℤ) ^ e|
          ≤ ∑ e ∈ E.erase eMax, |σ e * (2 : ℤ) ^ e| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e ∈ E.erase eMax, (2 : ℤ) ^ e :=
          Finset.sum_congr rfl fun e he ↦ habs_term e (Finset.mem_of_mem_erase he)
      _ ≤ ∑ e ∈ Finset.range eMax, (2 : ℤ) ^ e :=
          Finset.sum_le_sum_of_subset_of_nonneg herase_sub fun _ _ _ ↦ by positivity
      _ = (2 : ℤ) ^ eMax - 1 := sum_range_two_pow eMax
      _ < (2 : ℤ) ^ eMax := sub_one_lt _
  intro hzero
  rw [hsplit] at hzero
  have hneg : σ eMax * (2 : ℤ) ^ eMax = -(∑ e ∈ E.erase eMax, σ e * (2 : ℤ) ^ e) :=
    eq_neg_of_add_eq_zero_left hzero
  have habs_eq : (2 : ℤ) ^ eMax = |∑ e ∈ E.erase eMax, σ e * (2 : ℤ) ^ e| := by
    rw [← habs_term eMax heMax, hneg, abs_neg]
  exact lt_irrefl ((2 : ℤ) ^ eMax) (habs_eq.symm ▸ hrem_bound)

private theorem sum_two_pow_sub_two_pow_ne_zero {I : Finset ℕ} (hI : I.Nonempty)
    {ePos eNeg : ℕ → ℕ}
    (hPosInj : Set.InjOn ePos I)
    (hNegInj : Set.InjOn eNeg I)
    (hDisj : ∀ r₁ ∈ I, ∀ r₂ ∈ I, ePos r₁ ≠ eNeg r₂) :
    ∑ r ∈ I, ((2 : ℤ) ^ (ePos r) - (2 : ℤ) ^ (eNeg r)) ≠ 0 := by
  classical
  let EPos : Finset ℕ := I.image ePos
  let ENeg : Finset ℕ := I.image eNeg
  have hEDisj : Disjoint EPos ENeg := by
    rw [Finset.disjoint_left]
    intro e hePos heNeg
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hePos
    obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp heNeg
    exact hDisj r₁ hr₁ r₂ hr₂ heq.symm
  let E : Finset ℕ := EPos ∪ ENeg
  let σ : ℕ → ℤ := fun e ↦ if e ∈ EPos then 1 else -1
  have hENonempty : E.Nonempty := by
    obtain ⟨r, hr⟩ := hI
    exact ⟨ePos r, Finset.mem_union_left ENeg (Finset.mem_image_of_mem ePos hr)⟩
  have hσ : ∀ e ∈ E, σ e = 1 ∨ σ e = -1 := by
    intro e _
    dsimp only [σ]
    split_ifs <;> simp
  have hsum_eq :
      (∑ e ∈ E, σ e * (2 : ℤ) ^ e) =
        ∑ r ∈ I, ((2 : ℤ) ^ (ePos r) - (2 : ℤ) ^ (eNeg r)) := by
    rw [Finset.sum_union hEDisj]
    have h1 : (∑ e ∈ EPos, σ e * (2 : ℤ) ^ e) = ∑ r ∈ I, (2 : ℤ) ^ (ePos r) := by
      have hcongr : (∑ e ∈ EPos, σ e * (2 : ℤ) ^ e) = ∑ e ∈ EPos, (2 : ℤ) ^ e :=
        Finset.sum_congr rfl fun e he ↦ by simp [σ, he]
      rw [hcongr, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h ↦ hPosInj hr₁ hr₂ h)]
    have h2 : (∑ e ∈ ENeg, σ e * (2 : ℤ) ^ e) = ∑ r ∈ I, -((2 : ℤ) ^ (eNeg r)) := by
      have hcongr : (∑ e ∈ ENeg, σ e * (2 : ℤ) ^ e) = ∑ e ∈ ENeg, -((2 : ℤ) ^ e) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hnot : e ∉ EPos := Finset.disjoint_right.mp hEDisj he
          simp [σ, hnot]
      rw [hcongr, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h ↦ hNegInj hr₁ hr₂ h)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hsum_eq]
  exact sum_sign_two_pow_ne_zero hENonempty hσ

private theorem sum_Ico_sub_succ (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    (∑ r ∈ Finset.Ico a b, (f r - f (r + 1))) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

/-- Injectivity of the base-`t` mixed-radix encoding `(i, j) ↦ i + j * t` on `Fin t × ℕ`. -/
theorem add_mul_inj {t : ℕ} {i₁ i₂ : Fin t} {j₁ j₂ : ℕ}
    (h : i₁.1 + j₁ * t = i₂.1 + j₂ * t) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hmul : (j₁ + 1) * t ≤ j₂ * t := Nat.mul_le_mul_right t hlt
      have hi₁ : i₁.1 < t := i₁.2
      nlinarith
    · rfl
    · have hmul : (j₂ + 1) * t ≤ j₁ * t := Nat.mul_le_mul_right t hgt
      have hi₂ : i₂.1 < t := i₂.2
      nlinarith
  subst hj
  exact ⟨Fin.ext (Nat.add_right_cancel h), rfl⟩

private theorem eq_of_mem_isolated_of_mem_block {t n : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} {x : Fin n → WithTop ℕ}
    {j₁ j₂ : Fin n} {i : Fin t}
    (hi : i ∈ matrixBlocks M j₁ \ ((finiteSupport x).erase j₁).biUnion (matrixBlocks M))
    (hj₂ : j₂ ∈ finiteSupport x) (hi₂ : i ∈ matrixBlocks M j₂) :
    j₁ = j₂ := by
  by_contra hne
  have hmem : i ∈ ((finiteSupport x).erase j₁).biUnion (matrixBlocks M) :=
    Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_erase.mpr ⟨Ne.symm hne, hj₂⟩, hi₂⟩
  exact (Finset.mem_sdiff.mp hi).2 hmem

private theorem tropicalMulVec_expScheduleMatrix_of_mem_isolated {t n : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} {x : Fin n → WithTop ℕ}
    {j : Fin n} {i : Fin t}
    (hi : i ∈ matrixBlocks M j \ ((finiteSupport x).erase j).biUnion (matrixBlocks M)) :
    tropicalMulVec (expScheduleMatrix M) x i = expScheduleMatrix M i j + x j := by
  apply le_antisymm (tropicalMulVec_le (expScheduleMatrix M) x i j)
  rw [le_tropicalMulVec_iff]
  intro j'
  by_cases hjj' : j' = j
  · subst hjj'
    exact le_rfl
  · by_cases hj' : j' ∈ finiteSupport x
    · have hi_not_j' : i ∉ matrixBlocks M j' := fun hij' ↦
        hjj' (eq_of_mem_isolated_of_mem_block hi hj' hij').symm
      rw [mem_matrixBlocks_iff] at hi_not_j'
      simp [expScheduleMatrix_apply, hi_not_j']
    · rw [mem_finiteSupport_iff, not_not] at hj'
      simp [hj']

private theorem exists_witness_of_mem_isolated {t n : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} {x y : Fin n → WithTop ℕ}
    (hxy : tropicalMulVec (expScheduleMatrix M) x = tropicalMulVec (expScheduleMatrix M) y)
    {j : Fin n} (hj : j ∈ finiteSupport x) (hne : x j ≠ y j)
    {i : Fin t}
    (hi : i ∈ matrixBlocks M j \ ((finiteSupport x).erase j).biUnion (matrixBlocks M)) :
    ∃ k ∈ finiteSupport y \ finiteSupport x,
      i ∈ matrixBlocks M k ∧
        ((untopNat (x j) : ℤ) - (untopNat (y k) : ℤ) =
          (2 : ℤ) ^ (i.1 + k.1 * t) - (2 : ℤ) ^ (i.1 + j.1 * t)) := by
  have hi_Bj : i ∈ matrixBlocks M j := (Finset.mem_sdiff.mp hi).1
  have hMij : M i j = 1 := mem_matrixBlocks_iff.mp hi_Bj
  have hSj : expScheduleMatrix M i j = ((2 ^ (i.1 + j.1 * t) : ℕ) : WithTop ℕ) := by
    simp [expScheduleMatrix_apply, hMij]
  have hxj_ne_top : x j ≠ ⊤ := mem_finiteSupport_iff.mp hj
  have hxj_coe : ((untopNat (x j) : ℕ) : WithTop ℕ) = x j := coe_untopNat_of_ne_top hxj_ne_top
  have hval_x : tropicalMulVec (expScheduleMatrix M) x i = expScheduleMatrix M i j + x j :=
    tropicalMulVec_expScheduleMatrix_of_mem_isolated hi
  have hval_y : tropicalMulVec (expScheduleMatrix M) y i = expScheduleMatrix M i j + x j := by
    rw [← hxy, hval_x]
  have hne_top : tropicalMulVec (expScheduleMatrix M) y i ≠ ⊤ := by
    rw [hval_y, hSj, ← hxj_coe]
    exact WithTop.coe_ne_top
  obtain ⟨k, hk_eq⟩ := exists_eq_tropicalMulVec_of_ne_top hne_top
  rw [hval_y] at hk_eq
  have hSk_ne_top : expScheduleMatrix M i k ≠ ⊤ := fun htop ↦ by
    rw [htop, WithTop.top_add] at hk_eq
    exact hne_top (hval_y.trans hk_eq.symm)
  have hyk_ne_top : y k ≠ ⊤ := fun htop ↦ by
    rw [htop, WithTop.add_top] at hk_eq
    exact hne_top (hval_y.trans hk_eq.symm)
  have hMik : M i k = 1 := (expScheduleMatrix_ne_top_iff M i k).mp hSk_ne_top
  have hi_Bk : i ∈ matrixBlocks M k := mem_matrixBlocks_iff.mpr hMik
  have hk_Y : k ∈ finiteSupport y := mem_finiteSupport_iff.mpr hyk_ne_top
  have hyk_coe : ((untopNat (y k) : ℕ) : WithTop ℕ) = y k := coe_untopNat_of_ne_top hyk_ne_top
  have hSk : expScheduleMatrix M i k = ((2 ^ (i.1 + k.1 * t) : ℕ) : WithTop ℕ) := by
    simp [expScheduleMatrix_apply, hMik]
  rw [hSj, hSk, ← hxj_coe, ← hyk_coe] at hk_eq
  have hk_nat :
      2 ^ (i.1 + k.1 * t) + untopNat (y k) = 2 ^ (i.1 + j.1 * t) + untopNat (x j) :=
    WithTop.coe_inj.mp hk_eq
  have hk_not_X : k ∉ finiteSupport x := by
    intro hk_X
    have hjk : j = k := eq_of_mem_isolated_of_mem_block hi hk_X hi_Bk
    subst hjk
    have huntop_eq : untopNat (y j) = untopNat (x j) := Nat.add_left_cancel hk_nat
    apply hne
    rw [← hxj_coe, ← hyk_coe, huntop_eq]
  have hZ :
      (2 : ℤ) ^ (i.1 + k.1 * t) + (untopNat (y k) : ℤ) =
        (2 : ℤ) ^ (i.1 + j.1 * t) + (untopNat (x j) : ℤ) := by
    exact_mod_cast hk_nat
  refine ⟨k, Finset.mem_sdiff.mpr ⟨hk_Y, hk_not_X⟩, hi_Bk, ?_⟩
  linarith

private theorem exists_step_of_mem_sdiff {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hM : IsDoublyDisjunctMatrix M (d - 1))
    {x y : Fin n → WithTop ℕ} (hx : x ∈ atMostFinite n d)
    (hxy : tropicalMulVec (expScheduleMatrix M) x = tropicalMulVec (expScheduleMatrix M) y)
    {j : Fin n} (hj : j ∈ finiteSupport x \ finiteSupport y) (prev : Fin n) :
    ∃ k ∈ finiteSupport y \ finiteSupport x,
      ∃ i ∈ matrixBlocks M j \ ((finiteSupport x).erase j).biUnion (matrixBlocks M),
        k ≠ prev ∧
          i ∈ matrixBlocks M k ∧
            ((untopNat (x j) : ℤ) - (untopNat (y k) : ℤ) =
              (2 : ℤ) ^ (i.1 + k.1 * t) - (2 : ℤ) ^ (i.1 + j.1 * t)) := by
  obtain ⟨hjX, hjY⟩ := Finset.mem_sdiff.mp hj
  have hne : x j ≠ y j := by
    have hxj : x j ≠ ⊤ := mem_finiteSupport_iff.mp hjX
    have hyj : y j = ⊤ := by simpa [mem_finiteSupport_iff] using hjY
    simpa [hyj] using hxj
  have herase_card : ((finiteSupport x).erase j).card ≤ d - 1 := by
    have hcard : (finiteSupport x).card ≤ d := hx
    rw [Finset.card_erase_of_mem hjX]
    omega
  have hUcard :
      2 ≤ (matrixBlocks M j \ ((finiteSupport x).erase j).biUnion (matrixBlocks M)).card :=
    hM j ((finiteSupport x).erase j) (Finset.notMem_erase j (finiteSupport x)) herase_card
  obtain ⟨i₁, i₂, hi₁, hi₂, hi₁₂⟩ :=
    Finset.one_lt_card_iff.mp (by omega :
      1 < (matrixBlocks M j \ ((finiteSupport x).erase j).biUnion (matrixBlocks M)).card)
  obtain ⟨k₁, hk₁, hi₁k₁, heq₁⟩ := exists_witness_of_mem_isolated hxy hjX hne hi₁
  obtain ⟨k₂, hk₂, hi₂k₂, heq₂⟩ := exists_witness_of_mem_isolated hxy hjX hne hi₂
  have hk₁₂ : k₁ ≠ k₂ := by
    intro hkk
    subst hkk
    have hsub :
        ((2 : ℤ) ^ (i₁.1 + k₁.1 * t) - (2 : ℤ) ^ (i₁.1 + j.1 * t)) -
          ((2 : ℤ) ^ (i₂.1 + k₁.1 * t) - (2 : ℤ) ^ (i₂.1 + j.1 * t)) = 0 := by linarith
    have hfactor :
        ((2 : ℤ) ^ i₁.1 - (2 : ℤ) ^ i₂.1) *
          ((2 : ℤ) ^ (k₁.1 * t) - (2 : ℤ) ^ (j.1 * t)) = 0 := by
      calc
        ((2 : ℤ) ^ i₁.1 - (2 : ℤ) ^ i₂.1) * ((2 : ℤ) ^ (k₁.1 * t) - (2 : ℤ) ^ (j.1 * t))
            = ((2 : ℤ) ^ i₁.1 * (2 : ℤ) ^ (k₁.1 * t) - (2 : ℤ) ^ i₁.1 * (2 : ℤ) ^ (j.1 * t)) -
              ((2 : ℤ) ^ i₂.1 * (2 : ℤ) ^ (k₁.1 * t) - (2 : ℤ) ^ i₂.1 * (2 : ℤ) ^ (j.1 * t)) := by
            ring
        _ = ((2 : ℤ) ^ (i₁.1 + k₁.1 * t) - (2 : ℤ) ^ (i₁.1 + j.1 * t)) -
              ((2 : ℤ) ^ (i₂.1 + k₁.1 * t) - (2 : ℤ) ^ (i₂.1 + j.1 * t)) := by
            simp only [pow_add]
        _ = 0 := hsub
    rcases mul_eq_zero.mp hfactor with hi_pow | hk_pow
    · have hpow_eq : (2 : ℕ) ^ i₁.1 = (2 : ℕ) ^ i₂.1 := by
        exact_mod_cast sub_eq_zero.mp hi_pow
      exact hi₁₂ (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq))
    · have hpow_eq : (2 : ℕ) ^ (k₁.1 * t) = (2 : ℕ) ^ (j.1 * t) := by
        exact_mod_cast sub_eq_zero.mp hk_pow
      have hmul_eq : k₁.1 * t = j.1 * t :=
        Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq
      have ht_pos : 0 < t := Nat.zero_lt_of_lt i₁.2
      have hkj : k₁ = j := Fin.ext (Nat.eq_of_mul_eq_mul_right ht_pos hmul_eq)
      exact (Finset.mem_sdiff.mp hk₁).2 (hkj ▸ hjX)
  by_cases hprev : k₁ ≠ prev
  · exact ⟨k₁, hk₁, i₁, hi₁, hprev, hi₁k₁, heq₁⟩
  · push Not at hprev
    exact ⟨k₂, hk₂, i₂, hi₂, fun h2 ↦ hk₁₂ (hprev.trans h2.symm), hi₂k₂, heq₂⟩

private theorem sdiff_finiteSupport_eq_empty {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hM : IsDoublyDisjunctMatrix M (d - 1))
    {x y : Fin n → WithTop ℕ} (hx : x ∈ atMostFinite n d) (hy : y ∈ atMostFinite n d)
    (hxy : tropicalMulVec (expScheduleMatrix M) x = tropicalMulVec (expScheduleMatrix M) y) :
    finiteSupport x \ finiteSupport y = ∅ := by
  classical
  let A : Finset (Fin n) := finiteSupport x \ finiteSupport y
  let C : Finset (Fin n) := finiteSupport y \ finiteSupport x
  let U : (Fin n → WithTop ℕ) → Fin n → Finset (Fin t) := fun w u ↦
    matrixBlocks M u \ ((finiteSupport w).erase u).biUnion (matrixBlocks M)
  have hDisjAC : Disjoint A C :=
    Finset.disjoint_left.mpr fun _ huA huC ↦
      (Finset.mem_sdiff.mp huC).2 (Finset.mem_sdiff.mp huA).1
  by_contra hA_ne
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_ne
  obtain ⟨k₀, _, i₀, _, _, _, _⟩ := exists_step_of_mem_sdiff hM hx hxy hj₀ j₀
  let stepA : Fin n → Fin n → Fin n × Fin t := fun j prev ↦
    if hj : j ∈ A then
      let h := exists_step_of_mem_sdiff hM hx hxy hj prev
      (Classical.choose h, Classical.choose (Classical.choose_spec h).2)
    else (j₀, i₀)
  let stepC : Fin n → Fin n → Fin n × Fin t := fun k prev ↦
    if hk : k ∈ C then
      let h := exists_step_of_mem_sdiff hM hy hxy.symm hk prev
      (Classical.choose h, Classical.choose (Classical.choose_spec h).2)
    else (j₀, i₀)
  have hstepA_spec : ∀ {j : Fin n} (hj : j ∈ A) (prev : Fin n),
      (stepA j prev).1 ∈ C ∧
        (stepA j prev).2 ∈ U x j ∧
        (stepA j prev).1 ≠ prev ∧
        (stepA j prev).2 ∈ matrixBlocks M (stepA j prev).1 ∧
        ((untopNat (x j) : ℤ) - (untopNat (y (stepA j prev).1) : ℤ) =
          (2 : ℤ) ^ ((stepA j prev).2.1 + (stepA j prev).1.1 * t) -
            (2 : ℤ) ^ ((stepA j prev).2.1 + j.1 * t)) := by
    intro j hj prev
    dsimp only [stepA]
    simp only [hj, ↓reduceDIte]
    have h := exists_step_of_mem_sdiff hM hx hxy hj prev
    have hk := (Classical.choose_spec h).1
    have hi := Classical.choose_spec (Classical.choose_spec h).2
    exact ⟨hk, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩
  have hstepC_spec : ∀ {k : Fin n} (hk : k ∈ C) (prev : Fin n),
      (stepC k prev).1 ∈ A ∧
        (stepC k prev).2 ∈ U y k ∧
        (stepC k prev).1 ≠ prev ∧
        (stepC k prev).2 ∈ matrixBlocks M (stepC k prev).1 ∧
        ((untopNat (y k) : ℤ) - (untopNat (x (stepC k prev).1) : ℤ) =
          (2 : ℤ) ^ ((stepC k prev).2.1 + (stepC k prev).1.1 * t) -
            (2 : ℤ) ^ ((stepC k prev).2.1 + k.1 * t)) := by
    intro k hk prev
    dsimp only [stepC]
    simp only [hk, ↓reduceDIte]
    have h := exists_step_of_mem_sdiff hM hy hxy.symm hk prev
    have hj := (Classical.choose_spec h).1
    have hi := Classical.choose_spec (Classical.choose_spec h).2
    exact ⟨hj, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩
  let state : ℕ → Fin n × Fin n × Fin t :=
    Nat.rec (j₀, (stepA j₀ j₀).1, (stepA j₀ j₀).2) fun r st ↦
      let p := if Even (r + 1) then stepA st.2.1 st.1 else stepC st.2.1 st.1
      (st.2.1, p.1, p.2)
  let v : ℕ → Fin n := fun r ↦ (state r).1
  let iTest : ℕ → Fin t := fun r ↦ (state r).2.2
  have hv_mem : ∀ r : ℕ,
      (Even r → v r ∈ A ∧ v (r + 1) ∈ C) ∧
        (¬ Even r → v r ∈ C ∧ v (r + 1) ∈ A) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun _ ↦ ⟨hj₀, (hstepA_spec hj₀ j₀).1⟩, fun h ↦ (h Even.zero).elim⟩
    | succ r ih =>
      by_cases hr : Even r
      · have hnot : ¬ Even (r + 1) := by
          rw [Nat.even_add_one, not_not]
          exact hr
        have hC : v (r + 1) ∈ C := (ih.1 hr).2
        refine ⟨fun h ↦ (hnot h).elim, fun _ ↦ ⟨hC, ?_⟩⟩
        change (if Even (r + 1) then stepA (v (r + 1)) (v r) else stepC (v (r + 1)) (v r)).1 ∈ A
        simp only [hnot, ↓reduceIte]
        exact (hstepC_spec hC (v r)).1
      · have hev : Even (r + 1) := Nat.even_add_one.mpr hr
        have hA : v (r + 1) ∈ A := (ih.2 hr).2
        refine ⟨fun _ ↦ ⟨hA, ?_⟩, fun h ↦ (h hev).elim⟩
        change (if Even (r + 1) then stepA (v (r + 1)) (v r) else stepC (v (r + 1)) (v r)).1 ∈ C
        simp only [hev, ↓reduceIte]
        exact (hstepA_spec hA (v r)).1
  have hstep_eq : ∀ r : ℕ,
      (v (r + 1), iTest r) =
        if Even r then stepA (v r) (if r = 0 then j₀ else v (r - 1))
        else stepC (v r) (v (r - 1)) := by
    intro r
    cases r with
    | zero => rfl
    | succ r =>
      change
        ((if Even (r + 1) then stepA (v (r + 1)) (v r) else stepC (v (r + 1)) (v r)).1,
          (if Even (r + 1) then stepA (v (r + 1)) (v r) else stepC (v (r + 1)) (v r)).2) = _
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hv_no_backtrack : ∀ r : ℕ, v (r + 2) ≠ v r := by
    intro r
    have h := hstep_eq (r + 1)
    by_cases hev : Even (r + 1)
    · simp only [hev, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel] at h
      have hfst : v (r + 2) = (stepA (v (r + 1)) (v r)).1 := congrArg Prod.fst h
      rw [hfst]
      exact (hstepA_spec ((hv_mem (r + 1)).1 hev).1 (v r)).2.2.1
    · simp only [hev, ↓reduceIte, Nat.add_sub_cancel] at h
      have hfst : v (r + 2) = (stepC (v (r + 1)) (v r)).1 := congrArg Prod.fst h
      rw [hfst]
      exact (hstepC_spec ((hv_mem (r + 1)).2 hev).1 (v r)).2.2.1
  have hiTest_even : ∀ {r : ℕ} (hr : Even r),
      iTest r ∈ U x (v r) ∧
        iTest r ∈ matrixBlocks M (v (r + 1)) ∧
        ((untopNat (x (v r)) : ℤ) - (untopNat (y (v (r + 1))) : ℤ) =
          (2 : ℤ) ^ ((iTest r).1 + (v (r + 1)).1 * t) -
            (2 : ℤ) ^ ((iTest r).1 + (v r).1 * t)) := by
    intro r hr
    have h := hstep_eq r
    simp only [hr, ↓reduceIte] at h
    have hfst : v (r + 1) = (stepA (v r) (if r = 0 then j₀ else v (r - 1))).1 :=
      congrArg Prod.fst h
    have hsnd : iTest r = (stepA (v r) (if r = 0 then j₀ else v (r - 1))).2 :=
      congrArg Prod.snd h
    have hspec := hstepA_spec ((hv_mem r).1 hr).1 (if r = 0 then j₀ else v (r - 1))
    rw [hfst, hsnd]
    exact ⟨hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  have hiTest_odd : ∀ {r : ℕ} (hr : ¬ Even r),
      iTest r ∈ U y (v r) ∧
        iTest r ∈ matrixBlocks M (v (r + 1)) ∧
        ((untopNat (y (v r)) : ℤ) - (untopNat (x (v (r + 1))) : ℤ) =
          (2 : ℤ) ^ ((iTest r).1 + (v (r + 1)).1 * t) -
            (2 : ℤ) ^ ((iTest r).1 + (v r).1 * t)) := by
    intro r hr
    have h := hstep_eq r
    simp only [hr, ↓reduceIte] at h
    have hfst : v (r + 1) = (stepC (v r) (v (r - 1))).1 := congrArg Prod.fst h
    have hsnd : iTest r = (stepC (v r) (v (r - 1))).2 := congrArg Prod.snd h
    have hspec := hstepC_spec ((hv_mem r).2 hr).1 (v (r - 1))
    rw [hfst, hsnd]
    exact ⟨hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  let z : Fin n → ℤ := fun u ↦ if u ∈ A then (untopNat (x u) : ℤ) else (untopNat (y u) : ℤ)
  have hz_step : ∀ r : ℕ,
      z (v r) - z (v (r + 1)) =
        (2 : ℤ) ^ ((iTest r).1 + (v (r + 1)).1 * t) - (2 : ℤ) ^ ((iTest r).1 + (v r).1 * t) := by
    intro r
    by_cases hr : Even r
    · obtain ⟨hvrA, hvr1C⟩ := (hv_mem r).1 hr
      have hvr1_notA : v (r + 1) ∉ A := Finset.disjoint_right.mp hDisjAC hvr1C
      dsimp only [z]
      simp only [hvrA, ↓reduceIte, hvr1_notA]
      exact (hiTest_even hr).2.2
    · obtain ⟨hvrC, hvr1A⟩ := (hv_mem r).2 hr
      have hvr_notA : v r ∉ A := Finset.disjoint_right.mp hDisjAC hvrC
      dsimp only [z]
      simp only [hvr_notA, ↓reduceIte, hvr1A]
      exact (hiTest_odd hr).2.2
  have hex_dup : ∃ b : ℕ, ∃ a < b, v a = v b := by
    have hnot_inj : ¬ Function.Injective v := not_injective_infinite_finite v
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨r₁, r₂, heq, hne⟩ := hnot_inj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨r₂, r₁, hlt, heq⟩
    · exact ⟨r₁, r₂, hgt, heq.symm⟩
  let b : ℕ := Nat.find hex_dup
  obtain ⟨a, hab, hvab⟩ := Nat.find_spec hex_dup
  have hv_inj_lt : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ < b → v r₁ ≠ v r₂ :=
    fun hr₁₂ hr₂ heq ↦ Nat.find_min hex_dup hr₂ ⟨_, hr₁₂, heq⟩
  have hv_injOn : Set.InjOn v (Finset.Ico a b) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact (hv_inj_lt hlt hr₂.2 heq).elim
    · rfl
    · exact (hv_inj_lt hgt hr₁.2 heq.symm).elim
  have hparity_eq : Even a ↔ Even b := by
    constructor
    · intro ha
      by_contra hb
      exact Finset.disjoint_left.mp hDisjAC ((hv_mem a).1 ha).1 (hvab.symm ▸ ((hv_mem b).2 hb).1)
    · intro hb
      by_contra ha
      exact Finset.disjoint_left.mp hDisjAC (hvab.symm ▸ ((hv_mem b).1 hb).1) ((hv_mem a).2 ha).1
  have hab4 : a + 4 ≤ b := by
    have hne1 : b ≠ a + 1 := fun h1 ↦ by
      rw [h1, Nat.even_add_one] at hparity_eq
      exact iff_not_self hparity_eq
    have hne2 : b ≠ a + 2 := fun h2 ↦
      hv_no_backtrack a ((congrArg v h2).symm.trans hvab.symm)
    have hne3 : b ≠ a + 3 := fun h3 ↦ by
      have h3ev : Even (a + 3) ↔ ¬ Even a := by
        rw [show a + 3 = (a + 2) + 1 by ring, Nat.even_add_one,
          show a + 2 = a + 1 + 1 by ring, Nat.even_add_one, not_not, Nat.even_add_one]
      rw [h3] at hparity_eq
      exact iff_not_self (hparity_eq.trans h3ev)
    omega
  let next : ℕ → ℕ := fun r ↦ if r + 1 = b then a else r + 1
  have hnext_mem : ∀ {r : ℕ}, r ∈ Finset.Ico a b → next r ∈ Finset.Ico a b := by
    intro r hr
    rw [Finset.mem_Ico] at hr ⊢
    dsimp only [next]
    split_ifs <;> omega
  have hv_next : ∀ r : ℕ, v (next r) = v (r + 1) := by
    intro r
    dsimp only [next]
    split_ifs with h
    · rw [h, hvab]
    · rfl
  have hiTest_injOn : Set.InjOn iTest (Finset.Ico a b) := by
    intro r₁ hr₁ r₂ hr₂ hi_eq
    rw [Finset.mem_coe] at hr₁ hr₂
    by_cases hev₁ : Even r₁ <;> by_cases hev₂ : Even r₂
    · have hi₁ : iTest r₁ ∈ U x (v r₁) := (hiTest_even hev₁).1
      have hi₂ : iTest r₂ ∈ matrixBlocks M (v r₂) := (Finset.mem_sdiff.mp (hiTest_even hev₂).1).1
      have hvr₂ : v r₂ ∈ finiteSupport x := (Finset.mem_sdiff.mp ((hv_mem r₂).1 hev₂).1).1
      exact hv_injOn hr₁ hr₂ (eq_of_mem_isolated_of_mem_block hi₁ hvr₂ (hi_eq ▸ hi₂))
    · have hv_eq₁ : v r₁ = v (next r₂) := by
        rw [hv_next]
        exact eq_of_mem_isolated_of_mem_block (hiTest_even hev₁).1
          (Finset.mem_sdiff.mp ((hv_mem r₂).2 hev₂).2).1 (hi_eq ▸ (hiTest_odd hev₂).2.1)
      have hr₁_eq : r₁ = next r₂ := hv_injOn hr₁ (hnext_mem hr₂) hv_eq₁
      have hv_eq₂ : v r₂ = v (next r₁) := by
        rw [hv_next]
        exact eq_of_mem_isolated_of_mem_block (hiTest_odd hev₂).1
          (Finset.mem_sdiff.mp ((hv_mem r₁).1 hev₁).2).1 (hi_eq.symm ▸ (hiTest_even hev₁).2.1)
      have hr₂_eq : r₂ = next r₁ := hv_injOn hr₂ (hnext_mem hr₁) hv_eq₂
      rw [Finset.mem_Ico] at hr₁ hr₂
      dsimp only [next] at hr₁_eq hr₂_eq
      split_ifs at hr₁_eq hr₂_eq <;> omega
    · have hv_eq₂ : v r₂ = v (next r₁) := by
        rw [hv_next]
        exact eq_of_mem_isolated_of_mem_block (hiTest_even hev₂).1
          (Finset.mem_sdiff.mp ((hv_mem r₁).2 hev₁).2).1 (hi_eq.symm ▸ (hiTest_odd hev₁).2.1)
      have hr₂_eq : r₂ = next r₁ := hv_injOn hr₂ (hnext_mem hr₁) hv_eq₂
      have hv_eq₁ : v r₁ = v (next r₂) := by
        rw [hv_next]
        exact eq_of_mem_isolated_of_mem_block (hiTest_odd hev₁).1
          (Finset.mem_sdiff.mp ((hv_mem r₂).1 hev₂).2).1 (hi_eq ▸ (hiTest_even hev₂).2.1)
      have hr₁_eq : r₁ = next r₂ := hv_injOn hr₁ (hnext_mem hr₂) hv_eq₁
      rw [Finset.mem_Ico] at hr₁ hr₂
      dsimp only [next] at hr₁_eq hr₂_eq
      split_ifs at hr₁_eq hr₂_eq <;> omega
    · have hi₁ : iTest r₁ ∈ U y (v r₁) := (hiTest_odd hev₁).1
      have hi₂ : iTest r₂ ∈ matrixBlocks M (v r₂) := (Finset.mem_sdiff.mp (hiTest_odd hev₂).1).1
      have hvr₂ : v r₂ ∈ finiteSupport y := (Finset.mem_sdiff.mp ((hv_mem r₂).2 hev₂).1).1
      exact hv_injOn hr₁ hr₂ (eq_of_mem_isolated_of_mem_block hi₁ hvr₂ (hi_eq ▸ hi₂))
  let ePos : ℕ → ℕ := fun r ↦ (iTest r).1 + (v (r + 1)).1 * t
  let eNeg : ℕ → ℕ := fun r ↦ (iTest r).1 + (v r).1 * t
  have hPosInj : Set.InjOn ePos (Finset.Ico a b) :=
    fun _ hr₁ _ hr₂ heq ↦ hiTest_injOn hr₁ hr₂ (add_mul_inj heq).1
  have hNegInj : Set.InjOn eNeg (Finset.Ico a b) :=
    fun _ hr₁ _ hr₂ heq ↦ hiTest_injOn hr₁ hr₂ (add_mul_inj heq).1
  have hDisjExp : ∀ r₁ ∈ Finset.Ico a b, ∀ r₂ ∈ Finset.Ico a b, ePos r₁ ≠ eNeg r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨hi_eq, hv_val_eq⟩ := add_mul_inj heq
    have hr_eq : r₁ = r₂ := hiTest_injOn hr₁ hr₂ hi_eq
    subst hr_eq
    have hv_eq : v (r₁ + 1) = v r₁ := Fin.ext hv_val_eq
    by_cases hev : Even r₁
    · obtain ⟨hvrA, hvr1C⟩ := (hv_mem r₁).1 hev
      exact Finset.disjoint_left.mp hDisjAC hvrA (hv_eq ▸ hvr1C)
    · obtain ⟨hvrC, hvr1A⟩ := (hv_mem r₁).2 hev
      exact Finset.disjoint_left.mp hDisjAC hvr1A (hv_eq ▸ hvrC)
  have hIco_nonempty : (Finset.Ico a b).Nonempty := Finset.nonempty_Ico.mpr hab
  have hsum_ne :
      (∑ r ∈ Finset.Ico a b, ((2 : ℤ) ^ (ePos r) - (2 : ℤ) ^ (eNeg r))) ≠ 0 :=
    sum_two_pow_sub_two_pow_ne_zero hIco_nonempty hPosInj hNegInj hDisjExp
  have hsum_zero :
      (∑ r ∈ Finset.Ico a b, ((2 : ℤ) ^ (ePos r) - (2 : ℤ) ^ (eNeg r))) = 0 := by
    have hcongr :
        (∑ r ∈ Finset.Ico a b, ((2 : ℤ) ^ (ePos r) - (2 : ℤ) ^ (eNeg r))) =
          ∑ r ∈ Finset.Ico a b, (z (v r) - z (v (r + 1))) :=
      Finset.sum_congr rfl fun r _ ↦ (hz_step r).symm
    rw [hcongr, sum_Ico_sub_succ (fun r ↦ z (v r)) (le_of_lt hab), hvab, sub_self]
  exact hsum_ne hsum_zero

/-- For any $(d - 1)$-doubly disjunct binary incidence matrix $M \in \{0, 1\}^{t \times n}$ (in the
at-most-$(d - 1)$ sense), the exponential schedule matrix `expScheduleMatrix M` with entries
$S_{i, j} = 2^{i + j t}$ for $M_{i, j} = 1$ and $\infty$ otherwise is a combinatorial
$(t, n, d)$-tropical code. -/
theorem isTropicalCode_expScheduleMatrix {t n d : ℕ} {M : Matrix (Fin t) (Fin n) (Fin 2)}
    (hM : IsDoublyDisjunctMatrix M (d - 1)) :
    IsTropicalCode (expScheduleMatrix M) d := by
  intro x hx y hy hxy
  have hC : finiteSupport y \ finiteSupport x = ∅ :=
    sdiff_finiteSupport_eq_empty hM hy hx hxy.symm
  funext j
  by_cases hj : j ∈ finiteSupport x
  · by_contra hne
    have herase_card : ((finiteSupport x).erase j).card ≤ d - 1 := by
      have hcard : (finiteSupport x).card ≤ d := hx
      rw [Finset.card_erase_of_mem hj]
      omega
    have hUcard :
        2 ≤ (matrixBlocks M j \ ((finiteSupport x).erase j).biUnion (matrixBlocks M)).card :=
      hM j ((finiteSupport x).erase j) (Finset.notMem_erase j (finiteSupport x)) herase_card
    obtain ⟨i, hi⟩ :=
      Finset.card_pos.mp (by omega :
        0 < (matrixBlocks M j \ ((finiteSupport x).erase j).biUnion (matrixBlocks M)).card)
    obtain ⟨k, hk, _, _⟩ := exists_witness_of_mem_isolated hxy hj hne hi
    rw [hC] at hk
    exact Finset.notMem_empty k hk
  · have hjY : j ∉ finiteSupport y := fun hjY ↦ by
      have hmem : j ∈ finiteSupport y \ finiteSupport x := Finset.mem_sdiff.mpr ⟨hjY, hj⟩
      rw [hC] at hmem
      exact Finset.notMem_empty j hmem
    have hxj : x j = ⊤ := by simpa [mem_finiteSupport_iff] using hj
    have hyj : y j = ⊤ := by simpa [mem_finiteSupport_iff] using hjY
    rw [hxj, hyj]

/-- For $1 \le d \le n$ and any $(d - 1)$-doubly disjunct binary incidence matrix
$M \in \{0, 1\}^{t \times n}$ in the exact-$(d - 1)$ distinct-columns sense,
`expScheduleMatrix M` is a combinatorial $(t, n, d)$-tropical code. -/
theorem isTropicalCode_expScheduleMatrix_of_exact {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hdn : d ≤ n) (hd : 1 ≤ d)
    (hM : IsExactDoublyDisjunctMatrix M (d - 1)) :
    IsTropicalCode (expScheduleMatrix M) d :=
  isTropicalCode_expScheduleMatrix
    ((isExactDoublyDisjunctMatrix_iff_isDoublyDisjunctMatrix (by omega : d - 1 < n)).mp hM)

/-- Given a $(d - 1)$-doubly disjunct $t \times n$ binary incidence matrix $M$, there exists a
$(t, n, d)$-tropical code $S$ whose associated binary incidence matrix is $M$ and whose maximum
delay is at most $2^{n(t + 1)}$. -/
theorem exists_tropicalCode_of_isDoublyDisjunctMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hM : IsDoublyDisjunctMatrix M (d - 1)) :
    ∃ S : Matrix (Fin t) (Fin n) (WithTop ℕ),
      IsTropicalCode S d ∧
        scheduleIncidenceMatrix S = M ∧
        maxDelay S ≤ 2 ^ (n * (t + 1)) :=
  ⟨expScheduleMatrix M,
    isTropicalCode_expScheduleMatrix hM,
    scheduleIncidenceMatrix_expScheduleMatrix M,
    maxDelay_expScheduleMatrix_le M⟩

/-- Exact-$(d - 1)$ version of `exists_tropicalCode_of_isDoublyDisjunctMatrix` for
$1 \le d \le n$. -/
theorem exists_tropicalCode_of_isExactDoublyDisjunctMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hdn : d ≤ n) (hd : 1 ≤ d)
    (hM : IsExactDoublyDisjunctMatrix M (d - 1)) :
    ∃ S : Matrix (Fin t) (Fin n) (WithTop ℕ),
      IsTropicalCode S d ∧
        scheduleIncidenceMatrix S = M ∧
        maxDelay S ≤ 2 ^ (n * (t + 1)) :=
  exists_tropicalCode_of_isDoublyDisjunctMatrix
    ((isExactDoublyDisjunctMatrix_iff_isDoublyDisjunctMatrix (by omega : d - 1 < n)).mp hM)

/-- **Block-design formulation of Theorem 1.**
Given a $(d - 1)$-doubly disjunct block design $\mathcal{F} \subseteq 2^{[t]}$ with $n$ blocks
enumerated injectively by $B : \mathrm{Fin}\ n \to \mathrm{Finset}\ (\mathrm{Fin}\ t)$ (so that
$M = \mathrm{incidenceMatrix}\ B$ is an incidence matrix of $\mathcal{F}$), there exists a
$(t, n, d)$-tropical code $S$ whose incidence matrix is $M$, whose associated block design is
$\mathcal{F}$, and whose maximum delay is at most $2^{n(t + 1)}$. -/
theorem exists_tropicalCode_of_isDoublyDisjunctDesign {t n d : ℕ}
    {F : Finset (Finset (Fin t))} (hF : IsDoublyDisjunctDesign F (d - 1))
    {B : Fin n → Finset (Fin t)} (hBinj : Function.Injective B)
    (hBim : Finset.univ.image B = F) :
    ∃ S : Matrix (Fin t) (Fin n) (WithTop ℕ),
      IsTropicalCode S d ∧
        scheduleIncidenceMatrix S = incidenceMatrix B ∧
        Finset.univ.image (scheduleBlocks S) = F ∧
        maxDelay S ≤ 2 ^ (n * (t + 1)) := by
  have hM : IsDoublyDisjunctMatrix (incidenceMatrix B) (d - 1) := by
    change IsFoldDisjunctBlocks (matrixBlocks (incidenceMatrix B)) (d - 1) 2
    rw [matrixBlocks_incidenceMatrix, ← isFoldDisjunctDesign_image_iff hBinj, hBim]
    exact hF
  refine ⟨expScheduleMatrix (incidenceMatrix B),
    isTropicalCode_expScheduleMatrix hM,
    scheduleIncidenceMatrix_expScheduleMatrix (incidenceMatrix B),
    ?_,
    maxDelay_expScheduleMatrix_le (incidenceMatrix B)⟩
  rw [scheduleBlocks_expScheduleMatrix, matrixBlocks_incidenceMatrix, hBim]

/-- Exact-$(d - 1)$ block-design formulation of Theorem 1
for $1 \le d \le n$. -/
theorem exists_tropicalCode_of_isExactDoublyDisjunctDesign {t n d : ℕ}
    {F : Finset (Finset (Fin t))} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hF : IsExactDoublyDisjunctDesign F (d - 1))
    {B : Fin n → Finset (Fin t)} (hBinj : Function.Injective B)
    (hBim : Finset.univ.image B = F) :
    ∃ S : Matrix (Fin t) (Fin n) (WithTop ℕ),
      IsTropicalCode S d ∧
        scheduleIncidenceMatrix S = incidenceMatrix B ∧
        Finset.univ.image (scheduleBlocks S) = F ∧
        maxDelay S ≤ 2 ^ (n * (t + 1)) := by
  have hcard : F.card = n := by
    rw [← hBim, Finset.card_image_of_injective _ hBinj, Finset.card_fin]
  have hF' : IsDoublyDisjunctDesign F (d - 1) :=
    (isExactDoublyDisjunctDesign_iff_isDoublyDisjunctDesign (by omega : d - 1 < F.card)).mp hF
  exact exists_tropicalCode_of_isDoublyDisjunctDesign hF' hBinj hBim

end Papers.arxiv_2305_05112
