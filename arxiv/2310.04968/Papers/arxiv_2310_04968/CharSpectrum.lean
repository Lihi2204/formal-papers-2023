module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2310_04968.CharMatrix

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Interlacing Spectrum and Iliev Parameters for Multivariate Meixner Polynomials

This module formalizes the real root-interlacing theorem for the Meixner characteristic
polynomial $\mathcal{F}(\lambda)$, the system parameter matrix $u_{ij}$, purely algebraic Iliev
parameter constraints, explicit $n = 2$ formulas, and a concrete rational benchmark witness from
Sections 5.3 and 5.6 of Ryu Sasaki, *Multivariate Meixner polynomials as Birth and Death
polynomials* (`arXiv:2310.04968v1`).

## Main declarations

- `Papers.arxiv_2310_04968.meixnerEigenvalue`,
  `Papers.arxiv_2310_04968.strictMono_meixnerEigenvalue`,
  `Papers.arxiv_2310_04968.roots_meixnerCharPoly`: complete real root-interlacing theorem for
  positive distinct parameters with $\sum_i c_i < 1$.
- `Papers.arxiv_2310_04968.meixnerSystemParam`,
  `Papers.arxiv_2310_04968.canonicalMeixnerParam`,
  `Papers.arxiv_2310_04968.sum_mul_meixnerSystemParam_eq`,
  `Papers.arxiv_2310_04968.sum_mul_meixnerSystemParam_mul_eq`,
  `Papers.arxiv_2310_04968.one_sub_sum_add_sum_mul_meixnerSystemParam_sq`: the system parameters
  $u_{ij} = \lambda_j / (\lambda_j - c_i^{-1})$ and their purely algebraic Iliev identities.
- `Papers.arxiv_2310_04968.eval_meixnerCharPoly_two`,
  `Papers.arxiv_2310_04968.meixnerEigenvalue_two_zero`,
  `Papers.arxiv_2310_04968.meixnerEigenvalue_two_one`,
  `Papers.arxiv_2310_04968.roots_meixnerCharPoly_two_eq_of_eq`,
  `Papers.arxiv_2310_04968.canonicalMeixnerParam_benchmark`: explicit $n = 2$ formulas and
  rational benchmark witness at $\mathbf{c} = (1/4, 2/5)$.

## Source correspondence

- `main.tex`, Section 5.3 and Section 5.6:
  - `\label{udef}`: `meixnerSystemParam`, `canonicalMeixnerParam`.
  - `\label{ocond1}`, `\label{barcdef}`: `sum_mul_meixnerSystemParam_eq`,
    `sum_mul_meixnerSystemParam_mul_eq`,
    `one_sub_sum_add_sum_mul_meixnerSystemParam_sq` and their `canonicalMeixnerParam`
    specializations.
  - `\label{sec:n2exc}`: `eval_meixnerCharPoly_two`, `meixnerEigenvalue_two_zero`,
    `meixnerEigenvalue_two_one`, `roots_meixnerCharPoly_two_eq_of_eq`.

## Formalization Notes

None for the root-interlacing and system-parameter results formalized here; generic distinctness
(`Function.Injective c`), positivity (`0 < c i`), and summability (`∑ i, c i < 1`) hypotheses are
stated explicitly where required.
-/

public section

namespace Papers.arxiv_2310_04968

open Polynomial

/-! ### Complete Real Root-Interlacing Theorem -/

section Interlacing

/-- The `j`-th eigenvalue of `meixnerCharMatrix c` (for `j : Fin n`), defined as the `j`-th
entry of the nondecreasingly sorted multiset of real roots of `meixnerCharPoly c`. -/
@[expose] noncomputable def meixnerEigenvalue {n : ℕ} (c : Fin n → ℝ) (j : Fin n) : ℝ :=
  ((meixnerCharPoly c).roots.sort (· ≤ ·)).getD j.1 0

/-- Defining formula for `meixnerEigenvalue`. -/
theorem meixnerEigenvalue_def {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    meixnerEigenvalue c j = ((meixnerCharPoly c).roots.sort (· ≤ ·)).getD j.1 0 :=
  rfl

/-- Permuting the parameter vector `c` leaves `meixnerEigenvalue` invariant. -/
theorem meixnerEigenvalue_comp_equiv {n : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    meixnerEigenvalue (c ∘ σ) = meixnerEigenvalue c := by
  ext j
  simp [meixnerEigenvalue_def, meixnerCharPoly_comp_equiv]

private noncomputable def secularFun {n : ℕ} (c : Fin n → ℝ) (x : ℝ) : ℝ :=
  1 + ∑ i : Fin n, 1 / (x - (c i)⁻¹)

private lemma secularFun_comp_perm {n : ℕ} (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (x : ℝ) :
    secularFun c x = 1 + ∑ k : Fin n, 1 / (x - (c (σ k))⁻¹) := by
  unfold secularFun
  congr 1
  exact (Equiv.sum_comp σ (fun i ↦ 1 / (x - (c i)⁻¹))).symm

private lemma continuousOn_secularFun {n : ℕ} (c : Fin n → ℝ) {a b : ℝ}
    (hne : ∀ x ∈ Set.Icc a b, ∀ i : Fin n, x ≠ (c i)⁻¹) :
    ContinuousOn (secularFun c) (Set.Icc a b) := by
  unfold secularFun
  refine continuousOn_const.add (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_)
  exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    fun x hx ↦ sub_ne_zero.mpr (hne x hx i)

private lemma exists_interlaced_root_zero {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ)
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1) :
    let σ := Tuple.sort (fun i : Fin n ↦ (c i)⁻¹)
    let d := (fun i : Fin n ↦ (c i)⁻¹) ∘ σ
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < d ⟨0, hn⟩ ∧ secularFun c r₀ = 0 := by
  intro σ d
  have hd_mono : Monotone d := Tuple.monotone_sort (fun i : Fin n ↦ (c i)⁻¹)
  have hd_pos : ∀ k : Fin n, 0 < d k := fun k ↦ inv_pos.mpr (hc_pos (σ k))
  let d₀ : ℝ := d ⟨0, hn⟩
  let b₀ : ℝ := max (d₀ / 2) (d₀ - 1 / 2)
  have hb₀_pos : 0 < b₀ := lt_of_lt_of_le (half_pos (hd_pos ⟨0, hn⟩)) (le_max_left _ _)
  have hb₀_lt : b₀ < d₀ := max_lt (half_lt_self (hd_pos ⟨0, hn⟩)) (by linarith)
  have hne : ∀ x ∈ Set.Icc 0 b₀, ∀ i : Fin n, x ≠ (c i)⁻¹ := by
    intro x hx i
    obtain ⟨k, rfl⟩ := σ.surjective i
    exact ne_of_lt (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hb₀_lt (hd_mono (Nat.zero_le k.1))))
  have hcont : ContinuousOn (secularFun c) (Set.Icc 0 b₀) := continuousOn_secularFun c hne
  have hg0 : 0 < secularFun c 0 := by
    have hterm : ∀ i : Fin n, 1 / (0 - (c i)⁻¹) = -c i := fun i ↦ by
      rw [zero_sub, div_neg, one_div, inv_inv]
    have hval : secularFun c 0 = 1 - ∑ i : Fin n, c i := by
      rw [secularFun]
      simp_rw [hterm, Finset.sum_neg_distrib, sub_eq_add_neg]
    linarith
  have hgb₀ : secularFun c b₀ < 0 := by
    rw [secularFun_comp_perm c σ b₀]
    change 1 + ∑ k : Fin n, 1 / (b₀ - d k) < 0
    have hterm0 : 1 / (b₀ - d ⟨0, hn⟩) ≤ -2 := by
      have hdiff_pos : 0 < d₀ - b₀ := sub_pos.mpr hb₀_lt
      have hdiff_le : d₀ - b₀ ≤ 1 / 2 := by
        have hle : d₀ - 1 / 2 ≤ b₀ := le_max_right _ _
        linarith
      have hinv : (2 : ℝ) ≤ 1 / (d₀ - b₀) := by rw [le_div_iff₀ hdiff_pos]; linarith
      have heq : 1 / (b₀ - d ⟨0, hn⟩) = -(1 / (d₀ - b₀)) := by
        change 1 / (b₀ - d₀) = -(1 / (d₀ - b₀))
        rw [← neg_sub d₀ b₀, div_neg]
      linarith
    have hrest : ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), 1 / (b₀ - d k) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      have hdk : b₀ - d k < 0 := sub_neg.mpr (lt_of_lt_of_le hb₀_lt (hd_mono (Nat.zero_le k.1)))
      exact div_nonpos_of_nonneg_of_nonpos zero_le_one (le_of_lt hdk)
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ 1 / (b₀ - d k)) (Finset.mem_univ ⟨0, hn⟩)]
    linarith
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hb₀_pos) hcont ⟨le_of_lt hgb₀, le_of_lt hg0⟩
  have hr₀_ne0 : r₀ ≠ 0 := fun h ↦ by rw [h] at hr₀_eq; linarith
  exact ⟨r₀, lt_of_le_of_ne hr₀_mem.1 hr₀_ne0.symm, lt_of_le_of_lt hr₀_mem.2 hb₀_lt, hr₀_eq⟩

private lemma exists_interlaced_root_between {n : ℕ} (c : Fin n → ℝ)
    (hc_inj : Function.Injective c) (k : Fin n) (hk : k.1 + 1 < n) :
    let σ := Tuple.sort (fun i : Fin n ↦ (c i)⁻¹)
    let d := (fun i : Fin n ↦ (c i)⁻¹) ∘ σ
    ∃ r : ℝ, d k < r ∧ r < d ⟨k.1 + 1, hk⟩ ∧ secularFun c r = 0 := by
  intro σ d
  have hinv_inj : Function.Injective (fun i : Fin n ↦ (c i)⁻¹) := fun i j hij ↦
    hc_inj (_root_.inv_inj.mp hij)
  have hd_mono : Monotone d := Tuple.monotone_sort (fun i : Fin n ↦ (c i)⁻¹)
  have hd_strict : StrictMono d := hd_mono.strictMono_of_injective (hinv_inj.comp σ.injective)
  let k' : Fin n := ⟨k.1 + 1, hk⟩
  have hgap : 0 < d k' - d k := sub_pos.mpr (hd_strict (Nat.lt_succ_self k.1))
  let gap : ℝ := d k' - d k
  let m : ℝ := (d k + d k') / 2
  let M : ℝ := (n : ℝ) * (2 / gap)
  have hM_nonneg : 0 ≤ M := by positivity
  let δ : ℝ := min (gap / 3) (1 / (M + 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos one_pos (by linarith))
  have hδ_gap : δ ≤ gap / 3 := min_le_left _ _
  have hδ_inv : M + 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ_pos]
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (gap / 3) (1 / (M + 2)))
      (by linarith : 0 ≤ M + 2)
    rwa [mul_one_div_cancel (by linarith : M + 2 ≠ 0)] at h1
  let a : ℝ := d k + δ
  let b : ℝ := d k' - δ
  have ham : a < m := by change d k + δ < (d k + d k') / 2; linarith
  have hmb : m < b := by change (d k + d k') / 2 < d k' - δ; linarith
  have hab : a < b := lt_trans ham hmb
  have hdk_lt_a : d k < a := by linarith
  have hb_lt_dk' : b < d k' := by linarith
  have hne : ∀ x ∈ Set.Icc a b, ∀ i : Fin n, x ≠ (c i)⁻¹ := by
    intro x hx i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rcases le_or_gt j k with hjk | hjk
    · exact ne_of_gt (lt_of_le_of_lt (hd_mono hjk) (lt_of_lt_of_le hdk_lt_a hx.1))
    · exact ne_of_lt (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hb_lt_dk' (hd_mono hjk)))
  have hcont : ContinuousOn (secularFun c) (Set.Icc a b) := continuousOn_secularFun c hne
  have hcard_le : ∀ s : Finset (Fin n), (s.card : ℝ) ≤ (n : ℝ) := fun s ↦ by
    exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin n))
  have hga : 0 < secularFun c a := by
    rw [secularFun_comp_perm c σ a]
    change 0 < 1 + ∑ j : Fin n, 1 / (a - d j)
    have hterm_k : M + 2 ≤ 1 / (a - d k) := by
      have ha_sub : a - d k = δ := by ring
      rwa [ha_sub]
    have hterm_other : ∀ j ∈ Finset.univ.erase k, -(2 / gap) ≤ 1 / (a - d j) := by
      intro j hj
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
      · have hpos : 0 ≤ 1 / (a - d j) :=
          div_nonneg zero_le_one
            (sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt (hd_mono hlt.le) hdk_lt_a)))
        exact le_trans (neg_nonpos.mpr (by positivity)) hpos
      · have hgap_half : gap / 2 ≤ d j - a := by
          have hd_le : d k' ≤ d j := hd_mono hgt
          have ham' : a ≤ m := le_of_lt ham
          change (d k' - d k) / 2 ≤ d j - a
          change a ≤ (d k + d k') / 2 at ham'
          linarith
        have hsub_pos : 0 < d j - a := lt_of_lt_of_le (by positivity) hgap_half
        have hle_pos : 1 / (d j - a) ≤ 2 / gap := by rw [div_le_div_iff₀ hsub_pos hgap]; linarith
        have heq : 1 / (a - d j) = -(1 / (d j - a)) := by rw [← neg_sub (d j) a, div_neg]
        linarith
    have hsum_lower : -M ≤ ∑ j ∈ Finset.univ.erase k, 1 / (a - d j) := by
      refine le_trans ?_ (Finset.sum_le_sum hterm_other)
      rw [Finset.sum_const, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (hcard_le _) (by positivity)
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ 1 / (a - d j)) (Finset.mem_univ k)]
    linarith
  have hgb : secularFun c b < 0 := by
    rw [secularFun_comp_perm c σ b]
    change 1 + ∑ j : Fin n, 1 / (b - d j) < 0
    have hterm_k' : 1 / (b - d k') ≤ -(M + 2) := by
      have hb_sub : b - d k' = -δ := by ring
      rw [hb_sub, div_neg, neg_le_neg_iff]
      exact hδ_inv
    have hterm_other : ∀ j ∈ Finset.univ.erase k', 1 / (b - d j) ≤ 2 / gap := by
      intro j hj
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
      · have hgap_half : gap / 2 ≤ b - d j := by
          have hd_le : d j ≤ d k := hd_mono (Nat.lt_succ_iff.mp hlt)
          have hmb' : m ≤ b := le_of_lt hmb
          change (d k' - d k) / 2 ≤ b - d j
          change (d k + d k') / 2 ≤ b at hmb'
          linarith
        have hsub_pos : 0 < b - d j := lt_of_lt_of_le (by positivity) hgap_half
        rw [div_le_div_iff₀ hsub_pos hgap]
        linarith
      · have hneg : 1 / (b - d j) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos zero_le_one
            (sub_nonpos.mpr (le_of_lt (lt_trans hb_lt_dk' (hd_strict hgt))))
        exact le_trans hneg (by positivity)
    have hsum_upper : ∑ j ∈ Finset.univ.erase k', 1 / (b - d j) ≤ M := by
      refine le_trans (Finset.sum_le_sum hterm_other) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard_le _) (by positivity)
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ 1 / (b - d j)) (Finset.mem_univ k')]
    linarith
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hab) hcont ⟨le_of_lt hgb, le_of_lt hga⟩
  exact ⟨r, lt_of_lt_of_le hdk_lt_a hr_mem.1, lt_of_le_of_lt hr_mem.2 hb_lt_dk', hr_eq⟩

private lemma exists_interlaced_roots {n : ℕ} (c : Fin n → ℝ)
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) :
    ∃ r : Fin n → ℝ,
      StrictMono r ∧
      (∀ j : Fin n, 0 < r j) ∧
      (∀ i j : Fin n, r j ≠ (c i)⁻¹) ∧
      (∀ j : Fin n, (meixnerCharPoly c).eval (r j) = 0) := by
  let σ := Tuple.sort (fun i : Fin n ↦ (c i)⁻¹)
  let d := (fun i : Fin n ↦ (c i)⁻¹) ∘ σ
  have hd_mono : Monotone d := Tuple.monotone_sort (fun i : Fin n ↦ (c i)⁻¹)
  have hd_pos : ∀ k : Fin n, 0 < d k := fun k ↦ inv_pos.mpr (hc_pos (σ k))
  have hchoice : ∀ j : Fin n, ∃ r : ℝ,
      (0 < r) ∧
      (r < d j) ∧
      (∀ hpos : 0 < j.1, d ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hpos zero_lt_one) j.2⟩ < r) ∧
      secularFun c r = 0 := by
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
      obtain ⟨r₀, hr₀_pos, hr₀_lt, hr₀_sec⟩ := exists_interlaced_root_zero hn c hc_pos hc_sum
      have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      refine ⟨r₀, hr₀_pos, hj_eq ▸ hr₀_lt, fun hpos ↦ absurd hj0 (ne_of_gt hpos), hr₀_sec⟩
    · have hk : j.1 - 1 + 1 < n := by omega
      have hj_eq : j = ⟨j.1 - 1 + 1, hk⟩ := Fin.ext (by dsimp; omega)
      let prev : Fin n := ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hjpos zero_lt_one) j.2⟩
      obtain ⟨r, hr_gt, hr_lt, hr_sec⟩ := exists_interlaced_root_between c hc_inj prev hk
      exact ⟨r, lt_trans (hd_pos prev) hr_gt, hj_eq ▸ hr_lt, fun _ ↦ hr_gt, hr_sec⟩
  choose r hr_pos hr_lt_d hr_gt_prev hr_sec using hchoice
  have hr_strict : StrictMono r := by
    intro i j hij
    have hjpos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le i.1) hij
    have hij_prev : i ≤ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hjpos zero_lt_one) j.2⟩ :=
      Nat.le_sub_one_of_lt hij
    exact lt_trans (hr_lt_d i) (lt_of_le_of_lt (hd_mono hij_prev) (hr_gt_prev j hjpos))
  have hr_ne_inv : ∀ i j : Fin n, r j ≠ (c i)⁻¹ := by
    intro i j
    obtain ⟨k, rfl⟩ := σ.surjective i
    change r j ≠ d k
    rcases le_or_gt j k with hjk | hkj
    · exact ne_of_lt (lt_of_lt_of_le (hr_lt_d j) (hd_mono hjk))
    · have hjpos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le k.1) hkj
      have hkj_prev : k ≤ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hjpos zero_lt_one) j.2⟩ :=
        Nat.le_sub_one_of_lt hkj
      exact ne_of_gt (lt_of_le_of_lt (hd_mono hkj_prev) (hr_gt_prev j hjpos))
  have hr_eval : ∀ j : Fin n, (meixnerCharPoly c).eval (r j) = 0 := by
    intro j
    rw [eval_meixnerCharPoly_eq_zero_iff_sum_inv_eq_neg_one c (fun i ↦ hr_ne_inv i j)]
    have hsec := hr_sec j
    unfold secularFun at hsec
    linarith
  exact ⟨r, hr_strict, hr_pos, hr_ne_inv, hr_eval⟩

private lemma roots_meixnerCharPoly_of_strictMono_roots {n : ℕ} (c : Fin n → ℝ)
    {r : Fin n → ℝ} (hr_strict : StrictMono r)
    (hr_eval : ∀ j : Fin n, (meixnerCharPoly c).eval (r j) = 0) :
    (meixnerCharPoly c).roots = Multiset.map r Finset.univ.val ∧ meixnerEigenvalue c = r := by
  let p := meixnerCharPoly c
  have hp_ne : p ≠ 0 := (monic_meixnerCharPoly c).ne_zero
  let s : Multiset ℝ := Finset.univ.val.map r
  have hs_nodup : s.Nodup :=
    Multiset.Nodup.map hr_strict.injective (Finset.univ : Finset (Fin n)).nodup
  have hs_le : s ≤ p.roots := by
    rw [Multiset.le_iff_subset hs_nodup]
    intro x hx
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots hp_ne).mpr (hr_eval j)
  have hcard_roots : p.roots.card ≤ s.card := by
    have hs_card : s.card = n := by simp [s]
    rw [hs_card, ← natDegree_meixnerCharPoly c]
    exact Polynomial.card_roots' p
  have hroots : p.roots = s := (Multiset.eq_of_le_of_card_le hs_le hcard_roots).symm
  have hsort : p.roots.sort (· ≤ ·) = List.ofFn r := by
    rw [hroots, show s = ↑(List.ofFn r) from Fin.univ_val_map r, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedLE_iff_pairwise]
    exact hr_strict.monotone.sortedLE_ofFn
  have heig : meixnerEigenvalue c = r := by
    ext j
    rw [meixnerEigenvalue_def, hsort, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  exact ⟨hroots, heig⟩

section GenericRealSpectrum

variable {n : ℕ} {c : Fin n → ℝ}

private lemma meixnerEigenvalue_spec_of_hyp (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) :
    StrictMono (meixnerEigenvalue c) ∧
      (∀ j : Fin n, 0 < meixnerEigenvalue c j) ∧
      (∀ i j : Fin n, meixnerEigenvalue c j ≠ (c i)⁻¹) ∧
      (∀ j : Fin n, (meixnerCharPoly c).eval (meixnerEigenvalue c j) = 0) ∧
      (meixnerCharPoly c).roots = Multiset.map (meixnerEigenvalue c) Finset.univ.val := by
  obtain ⟨r, hr_strict, hr_pos, hr_ne, hr_eval⟩ :=
    exists_interlaced_roots c hc_pos hc_sum hc_inj
  obtain ⟨hroots, heig⟩ := roots_meixnerCharPoly_of_strictMono_roots c hr_strict hr_eval
  rw [← heig] at hr_strict hr_pos hr_ne hr_eval hroots
  exact ⟨hr_strict, hr_pos, hr_ne, hr_eval, hroots⟩

/-- Under `0 < c i`, `∑ i, c i < 1`, and injectivity of `c`, `meixnerEigenvalue c` is strictly
increasing. -/
theorem strictMono_meixnerEigenvalue (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) :
    StrictMono (meixnerEigenvalue c) :=
  (meixnerEigenvalue_spec_of_hyp hc_pos hc_sum hc_inj).1

/-- Under `0 < c i`, `∑ i, c i < 1`, and injectivity of `c`, `meixnerEigenvalue c` is
injective. -/
theorem injective_meixnerEigenvalue (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) :
    Function.Injective (meixnerEigenvalue c) :=
  (strictMono_meixnerEigenvalue hc_pos hc_sum hc_inj).injective

/-- Under `0 < c i`, `∑ i, c i < 1`, and injectivity of `c`, every eigenvalue
`meixnerEigenvalue c j` is strictly positive. -/
theorem meixnerEigenvalue_pos (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (j : Fin n) :
    0 < meixnerEigenvalue c j :=
  (meixnerEigenvalue_spec_of_hyp hc_pos hc_sum hc_inj).2.1 j

/-- Under `0 < c i`, `∑ i, c i < 1`, and injectivity of `c`, no eigenvalue
`meixnerEigenvalue c j` equals any reciprocal `(c i)⁻¹`. -/
theorem meixnerEigenvalue_ne_inv (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (i j : Fin n) :
    meixnerEigenvalue c j ≠ (c i)⁻¹ :=
  (meixnerEigenvalue_spec_of_hyp hc_pos hc_sum hc_inj).2.2.1 i j

/-- Every `meixnerEigenvalue c j` is a root of `meixnerCharPoly c`. -/
theorem eval_meixnerCharPoly_meixnerEigenvalue (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (j : Fin n) :
    (meixnerCharPoly c).eval (meixnerEigenvalue c j) = 0 :=
  (meixnerEigenvalue_spec_of_hyp hc_pos hc_sum hc_inj).2.2.2.1 j

/-- Each `meixnerEigenvalue c j` satisfies the secular equation
$\sum_i (\lambda_j - c_i^{-1})^{-1} = -1$. -/
theorem sum_inv_sub_meixnerEigenvalue (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (j : Fin n) :
    ∑ i : Fin n, 1 / (meixnerEigenvalue c j - (c i)⁻¹) = -1 := by
  rw [← eval_meixnerCharPoly_eq_zero_iff_sum_inv_eq_neg_one c
    (fun i ↦ meixnerEigenvalue_ne_inv hc_pos hc_sum hc_inj i j)]
  exact eval_meixnerCharPoly_meixnerEigenvalue hc_pos hc_sum hc_inj j

/-- The multiset of real roots of `meixnerCharPoly c` equals the image of `Finset.univ` under
`meixnerEigenvalue c`. -/
theorem roots_meixnerCharPoly (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) :
    (meixnerCharPoly c).roots = Multiset.map (meixnerEigenvalue c) Finset.univ.val :=
  (meixnerEigenvalue_spec_of_hyp hc_pos hc_sum hc_inj).2.2.2.2

/-- A real number `x` is a root of `meixnerCharPoly c` if and only if
`x = meixnerEigenvalue c j` for some `j : Fin n`. -/
theorem eval_meixnerCharPoly_eq_zero_iff_exists_meixnerEigenvalue (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (x : ℝ) :
    (meixnerCharPoly c).eval x = 0 ↔ ∃ j : Fin n, meixnerEigenvalue c j = x := by
  have hp_ne : meixnerCharPoly c ≠ 0 := (monic_meixnerCharPoly c).ne_zero
  change (meixnerCharPoly c).IsRoot x ↔ ∃ j : Fin n, meixnerEigenvalue c j = x
  rw [← Polynomial.mem_roots hp_ne,
    roots_meixnerCharPoly hc_pos hc_sum hc_inj, Multiset.mem_map]
  simp

end GenericRealSpectrum

end Interlacing

/-! ### System Parameter Matrix and Purely Algebraic Iliev Identities -/

section SystemParam

section Defs

variable {n : ℕ}

/-- The $n \times n$ system parameter matrix $u_{ij} = \lambda_j / (\lambda_j - c_i^{-1})$. -/
@[expose] noncomputable def meixnerSystemParam (c lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ lam j / (lam j - (c i)⁻¹)

/-- Defining formula for `meixnerSystemParam`. -/
theorem meixnerSystemParam_def (c lam : Fin n → ℝ) :
    meixnerSystemParam c lam = Matrix.of fun i j ↦ lam j / (lam j - (c i)⁻¹) :=
  rfl

@[simp, grind =]
theorem meixnerSystemParam_apply (c lam : Fin n → ℝ) (i j : Fin n) :
    meixnerSystemParam c lam i j = lam j / (lam j - (c i)⁻¹) :=
  rfl

/-- The canonical system parameter matrix assembled from the sorted eigenvalues
`meixnerEigenvalue c`. -/
@[expose] noncomputable def canonicalMeixnerParam (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  meixnerSystemParam c (meixnerEigenvalue c)

/-- Defining formula for `canonicalMeixnerParam`. -/
theorem canonicalMeixnerParam_def (c : Fin n → ℝ) :
    canonicalMeixnerParam c = meixnerSystemParam c (meixnerEigenvalue c) :=
  rfl

@[simp]
theorem canonicalMeixnerParam_apply (c : Fin n → ℝ) (i j : Fin n) :
    canonicalMeixnerParam c i j = meixnerEigenvalue c j / (meixnerEigenvalue c j - (c i)⁻¹) :=
  rfl

end Defs

section AlgebraicIdentities

variable {n : ℕ} {c lam : Fin n → ℝ}

/-- Column sum of `meixnerSystemParam` under the secular equation:
$\sum_i u_{ij} = -\lambda_j$. -/
theorem sum_meixnerSystemParam_col
    (hsec : ∀ j : Fin n, ∑ i : Fin n, 1 / (lam j - (c i)⁻¹) = -1) (j : Fin n) :
    ∑ i : Fin n, meixnerSystemParam c lam i j = -lam j := by
  have hterm : ∀ i : Fin n, meixnerSystemParam c lam i j = lam j * (1 / (lam j - (c i)⁻¹)) :=
    fun i ↦ by rw [meixnerSystemParam_apply, mul_one_div]
  simp_rw [hterm, ← Finset.mul_sum, hsec j]
  ring

/-- Difference relation $\lambda_j (1 - u_{ij}) = -c_i^{-1} u_{ij}$ whenever
`lam j ≠ (c i)⁻¹`. -/
theorem mul_one_sub_meixnerSystemParam
    (hne : ∀ i j : Fin n, lam j ≠ (c i)⁻¹) (i j : Fin n) :
    lam j * (1 - meixnerSystemParam c lam i j) = -(c i)⁻¹ * meixnerSystemParam c lam i j := by
  have hdi : lam j - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i j)
  rw [meixnerSystemParam_apply, one_sub_div hdi,
    show lam j - (c i)⁻¹ - lam j = -(c i)⁻¹ by ring]
  ring

/-- First Iliev orthogonality constraint: when `c i ≠ 0`, `lam j ≠ (c i)⁻¹`, and `lam` satisfies
the secular equation, $\sum_i c_i u_{ij} = \bigl(\sum_i c_i\bigr) - 1$. -/
theorem sum_mul_meixnerSystemParam_eq (hc0 : ∀ i : Fin n, c i ≠ 0)
    (hne : ∀ i j : Fin n, lam j ≠ (c i)⁻¹)
    (hsec : ∀ j : Fin n, ∑ i : Fin n, 1 / (lam j - (c i)⁻¹) = -1) (j : Fin n) :
    ∑ i : Fin n, c i * meixnerSystemParam c lam i j = (∑ i : Fin n, c i) - 1 := by
  have hterm : ∀ i : Fin n, c i * meixnerSystemParam c lam i j = c i + 1 / (lam j - (c i)⁻¹) := by
    intro i
    have hdi : lam j - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i j)
    have hnum : c i * lam j = c i * (lam j - (c i)⁻¹) + 1 := by
      rw [mul_sub, mul_inv_cancel₀ (hc0 i)]; ring
    rw [meixnerSystemParam_apply, ← mul_div_assoc, hnum, add_div, mul_div_cancel_right₀ _ hdi]
  simp_rw [hterm, Finset.sum_add_distrib, hsec j]
  ring

/-- Second Iliev orthogonality constraint: when `c i ≠ 0`, `lam j ≠ (c i)⁻¹`, `lam` satisfies
the secular equation, and `lam j ≠ lam k`,
$\sum_i c_i u_{ij} u_{ik} = \bigl(\sum_i c_i\bigr) - 1$. -/
theorem sum_mul_meixnerSystemParam_mul_eq (hc0 : ∀ i : Fin n, c i ≠ 0)
    (hne : ∀ i j : Fin n, lam j ≠ (c i)⁻¹)
    (hsec : ∀ j : Fin n, ∑ i : Fin n, 1 / (lam j - (c i)⁻¹) = -1)
    {j k : Fin n} (hjk : lam j ≠ lam k) :
    ∑ i : Fin n, c i * meixnerSystemParam c lam i j * meixnerSystemParam c lam i k =
      (∑ i : Fin n, c i) - 1 := by
  have hdiff_ne : lam j - lam k ≠ 0 := sub_ne_zero.mpr hjk
  have hprod_sum : ∑ i : Fin n, 1 / ((lam j - (c i)⁻¹) * (lam k - (c i)⁻¹)) = 0 := by
    have hpt : ∀ i : Fin n,
        (lam j - lam k) * (1 / ((lam j - (c i)⁻¹) * (lam k - (c i)⁻¹))) =
          1 / (lam k - (c i)⁻¹) - 1 / (lam j - (c i)⁻¹) := by
      intro i
      have hdj : lam j - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i j)
      have hdk : lam k - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i k)
      rw [div_sub_div 1 1 hdk hdj, one_mul, mul_one, mul_one_div,
        show lam j - lam k = (lam j - (c i)⁻¹) - (lam k - (c i)⁻¹) by ring,
        mul_comm (lam k - (c i)⁻¹)]
    have hmul : (lam j - lam k) * ∑ i : Fin n, 1 / ((lam j - (c i)⁻¹) * (lam k - (c i)⁻¹)) = 0 := by
      rw [Finset.mul_sum]; simp_rw [hpt, Finset.sum_sub_distrib, hsec k, hsec j]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hdiff_ne
  have hdual_sum : ∑ i : Fin n, c i * (1 - meixnerSystemParam c lam i j) *
      (1 - meixnerSystemParam c lam i k) = 1 := by
    have hpt : ∀ i : Fin n,
        c i * (1 - meixnerSystemParam c lam i j) * (1 - meixnerSystemParam c lam i k) =
          lam j * (1 / ((lam j - (c i)⁻¹) * (lam k - (c i)⁻¹))) - 1 / (lam k - (c i)⁻¹) := by
      intro i
      have hdj : lam j - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i j)
      have hdk : lam k - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i k)
      rw [meixnerSystemParam_apply, meixnerSystemParam_apply, one_sub_div hdj, one_sub_div hdk,
        show lam j - (c i)⁻¹ - lam j = -(c i)⁻¹ by ring,
        show lam k - (c i)⁻¹ - lam k = -(c i)⁻¹ by ring]
      calc
        c i * (-(c i)⁻¹ / (lam j - (c i)⁻¹)) * (-(c i)⁻¹ / (lam k - (c i)⁻¹))
            = (c i * (c i)⁻¹ * (c i)⁻¹) / ((lam j - (c i)⁻¹) * (lam k - (c i)⁻¹)) := by
              rw [mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, div_div]; congr 1; ring
        _ = (lam j - (lam j - (c i)⁻¹)) / ((lam j - (c i)⁻¹) * (lam k - (c i)⁻¹)) := by
              rw [mul_inv_cancel₀ (hc0 i), one_mul, sub_sub_cancel]
        _ = lam j * (1 / ((lam j - (c i)⁻¹) * (lam k - (c i)⁻¹))) -
              1 / (lam k - (c i)⁻¹) := by
              rw [sub_div, mul_one_div, div_mul_cancel_left₀ hdj, one_div]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hprod_sum, hsec k]
    ring
  have hexpand : ∑ i : Fin n, c i * (1 - meixnerSystemParam c lam i j) *
      (1 - meixnerSystemParam c lam i k) =
      (∑ i : Fin n, c i) - (∑ i : Fin n, c i * meixnerSystemParam c lam i j) -
        (∑ i : Fin n, c i * meixnerSystemParam c lam i k) +
        ∑ i : Fin n, c i * meixnerSystemParam c lam i j * meixnerSystemParam c lam i k := by
    have hpt : ∀ i : Fin n,
        c i * (1 - meixnerSystemParam c lam i j) * (1 - meixnerSystemParam c lam i k) =
          c i - c i * meixnerSystemParam c lam i j - c i * meixnerSystemParam c lam i k +
            c i * meixnerSystemParam c lam i j * meixnerSystemParam c lam i k := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hdual_sum, sum_mul_meixnerSystemParam_eq hc0 hne hsec j,
    sum_mul_meixnerSystemParam_eq hc0 hne hsec k] at hexpand
  linarith

/-- Norm identity for the dual parameter weight $\bar{c}_j$:
$1 - \sum_i c_i + \sum_i c_i u_{ij}^2 = \lambda_j \sum_i (\lambda_j - c_i^{-1})^{-2}$. -/
theorem one_sub_sum_add_sum_mul_meixnerSystemParam_sq (hc0 : ∀ i : Fin n, c i ≠ 0)
    (hne : ∀ i j : Fin n, lam j ≠ (c i)⁻¹)
    (hsec : ∀ j : Fin n, ∑ i : Fin n, 1 / (lam j - (c i)⁻¹) = -1) (j : Fin n) :
    1 - (∑ i : Fin n, c i) + ∑ i : Fin n, c i * (meixnerSystemParam c lam i j) ^ 2 =
      lam j * ∑ i : Fin n, 1 / (lam j - (c i)⁻¹) ^ 2 := by
  have hpt : ∀ i : Fin n,
      c i * (meixnerSystemParam c lam i j) ^ 2 - c i =
        lam j * (1 / (lam j - (c i)⁻¹) ^ 2) + 1 / (lam j - (c i)⁻¹) := by
    intro i
    have hdi : lam j - (c i)⁻¹ ≠ 0 := sub_ne_zero.mpr (hne i j)
    have hdi_sq : (lam j - (c i)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hdi
    have hnum : c i * lam j ^ 2 - c i * (lam j - (c i)⁻¹) ^ 2 = lam j + (lam j - (c i)⁻¹) := by
      calc
        c i * lam j ^ 2 - c i * (lam j - (c i)⁻¹) ^ 2
            = 2 * lam j * (c i * (c i)⁻¹) - (c i * (c i)⁻¹) * (c i)⁻¹ := by ring
        _ = lam j + (lam j - (c i)⁻¹) := by rw [mul_inv_cancel₀ (hc0 i)]; ring
    calc
      c i * (meixnerSystemParam c lam i j) ^ 2 - c i
          = (c i * lam j ^ 2 - c i * (lam j - (c i)⁻¹) ^ 2) / (lam j - (c i)⁻¹) ^ 2 := by
            rw [meixnerSystemParam_apply, div_pow, mul_div_assoc', div_sub' hdi_sq,
              mul_comm ((lam j - (c i)⁻¹) ^ 2) (c i)]
      _ = lam j * (1 / (lam j - (c i)⁻¹) ^ 2) + 1 / (lam j - (c i)⁻¹) := by
            rw [hnum, add_div, mul_one_div, sq (lam j - (c i)⁻¹), div_mul_cancel_left₀ hdi, one_div]
  have hsum : ∑ i : Fin n, (c i * (meixnerSystemParam c lam i j) ^ 2 - c i) =
      lam j * (∑ i : Fin n, 1 / (lam j - (c i)⁻¹) ^ 2) - 1 := by
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsec j]; ring
  rw [Finset.sum_sub_distrib] at hsum
  linarith

end AlgebraicIdentities

section CanonicalCorollaries

variable {n : ℕ} {c : Fin n → ℝ}

/-- Column sum of `canonicalMeixnerParam c`. -/
theorem sum_canonicalMeixnerParam_col (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (j : Fin n) :
    ∑ i : Fin n, canonicalMeixnerParam c i j = -meixnerEigenvalue c j :=
  sum_meixnerSystemParam_col (sum_inv_sub_meixnerEigenvalue hc_pos hc_sum hc_inj) j

/-- Difference identity for `canonicalMeixnerParam c`. -/
theorem mul_one_sub_canonicalMeixnerParam (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (i j : Fin n) :
    meixnerEigenvalue c j * (1 - canonicalMeixnerParam c i j) =
      -(c i)⁻¹ * canonicalMeixnerParam c i j :=
  mul_one_sub_meixnerSystemParam (meixnerEigenvalue_ne_inv hc_pos hc_sum hc_inj) i j

/-- First Iliev orthogonality constraint for `canonicalMeixnerParam c`. -/
theorem sum_mul_canonicalMeixnerParam_eq (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (j : Fin n) :
    ∑ i : Fin n, c i * canonicalMeixnerParam c i j = (∑ i : Fin n, c i) - 1 :=
  sum_mul_meixnerSystemParam_eq (fun i ↦ ne_of_gt (hc_pos i))
    (meixnerEigenvalue_ne_inv hc_pos hc_sum hc_inj)
    (sum_inv_sub_meixnerEigenvalue hc_pos hc_sum hc_inj) j

/-- Second Iliev orthogonality constraint for `canonicalMeixnerParam c` at distinct column
indices `j ≠ k`. -/
theorem sum_mul_canonicalMeixnerParam_mul_eq (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) {j k : Fin n} (hjk : j ≠ k) :
    ∑ i : Fin n, c i * canonicalMeixnerParam c i j * canonicalMeixnerParam c i k =
      (∑ i : Fin n, c i) - 1 :=
  sum_mul_meixnerSystemParam_mul_eq (fun i ↦ ne_of_gt (hc_pos i))
    (meixnerEigenvalue_ne_inv hc_pos hc_sum hc_inj)
    (sum_inv_sub_meixnerEigenvalue hc_pos hc_sum hc_inj)
    ((injective_meixnerEigenvalue hc_pos hc_sum hc_inj).ne hjk)

/-- Norm identity for `canonicalMeixnerParam c`. -/
theorem one_sub_sum_add_sum_mul_canonicalMeixnerParam_sq (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (j : Fin n) :
    1 - (∑ i : Fin n, c i) + ∑ i : Fin n, c i * (canonicalMeixnerParam c i j) ^ 2 =
      meixnerEigenvalue c j * ∑ i : Fin n, 1 / (meixnerEigenvalue c j - (c i)⁻¹) ^ 2 :=
  one_sub_sum_add_sum_mul_meixnerSystemParam_sq (fun i ↦ ne_of_gt (hc_pos i))
    (meixnerEigenvalue_ne_inv hc_pos hc_sum hc_inj)
    (sum_inv_sub_meixnerEigenvalue hc_pos hc_sum hc_inj) j

/-- Positivity of the dual parameter denominator $1 - \sum_i c_i + \sum_i c_i u_{ij}^2$ for
`canonicalMeixnerParam c`. -/
theorem one_sub_sum_add_sum_mul_canonicalMeixnerParam_sq_pos (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (j : Fin n) :
    0 < 1 - (∑ i : Fin n, c i) + ∑ i : Fin n, c i * (canonicalMeixnerParam c i j) ^ 2 := by
  rw [one_sub_sum_add_sum_mul_canonicalMeixnerParam_sq hc_pos hc_sum hc_inj j]
  have hsum : 0 < ∑ i : Fin n, 1 / (meixnerEigenvalue c j - (c i)⁻¹) ^ 2 :=
    Finset.sum_pos (fun i _ ↦ div_pos one_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr
      (meixnerEigenvalue_ne_inv hc_pos hc_sum hc_inj i j)))) ⟨j, Finset.mem_univ j⟩
  exact mul_pos (meixnerEigenvalue_pos hc_pos hc_sum hc_inj j) hsum

end CanonicalCorollaries

end SystemParam

/-! ### Explicit $n = 2$ Formulas and Concrete Rational Witness -/

section TwoDimensional

/-- Explicit evaluation of `meixnerCharPoly c` in dimension `n = 2`:
$\mathcal{F}(\lambda) =
\lambda^2 + (2 - c_0^{-1} - c_1^{-1})\lambda + (1 - c_0^{-1})(1 - c_1^{-1}) - 1$. -/
theorem eval_meixnerCharPoly_two (c : Fin 2 → ℝ) (x : ℝ) :
    (meixnerCharPoly c).eval x =
      x ^ 2 + (2 - (c 0)⁻¹ - (c 1)⁻¹) * x + (1 - (c 0)⁻¹) * (1 - (c 1)⁻¹) - 1 := by
  rw [eval_meixnerCharPoly, Fin.prod_univ_two, Fin.sum_univ_two]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
  ring

private lemma two_roots_eval_eq_zero (c : Fin 2 → ℝ) :
    let Δ := Real.sqrt (4 + ((c 0)⁻¹ - (c 1)⁻¹) ^ 2)
    let r₀ := (-2 + (c 0)⁻¹ + (c 1)⁻¹ - Δ) / 2
    let r₁ := (-2 + (c 0)⁻¹ + (c 1)⁻¹ + Δ) / 2
    (meixnerCharPoly c).eval r₀ = 0 ∧ (meixnerCharPoly c).eval r₁ = 0 ∧ r₀ < r₁ := by
  intro Δ r₀ r₁
  have hΔ_sq : Δ ^ 2 = 4 + ((c 0)⁻¹ - (c 1)⁻¹) ^ 2 := Real.sq_sqrt (by positivity)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have heval_pm : ∀ s : ℝ, s ^ 2 = 1 →
      (meixnerCharPoly c).eval ((-2 + (c 0)⁻¹ + (c 1)⁻¹ + s * Δ) / 2) = 0 := by
    intro s hs
    rw [eval_meixnerCharPoly_two]
    calc
      ((-2 + (c 0)⁻¹ + (c 1)⁻¹ + s * Δ) / 2) ^ 2 +
          (2 - (c 0)⁻¹ - (c 1)⁻¹) * ((-2 + (c 0)⁻¹ + (c 1)⁻¹ + s * Δ) / 2) +
          (1 - (c 0)⁻¹) * (1 - (c 1)⁻¹) - 1
          = (s ^ 2 * Δ ^ 2 - (4 + ((c 0)⁻¹ - (c 1)⁻¹) ^ 2)) / 4 := by ring
      _ = 0 := by rw [hs, one_mul, hΔ_sq, sub_self, zero_div]
  have hr₀ : (meixnerCharPoly c).eval r₀ = 0 := by
    simpa [r₀, sub_eq_add_neg] using heval_pm (-1) (by norm_num)
  have hr₁ : (meixnerCharPoly c).eval r₁ = 0 := by
    simpa [r₁] using heval_pm 1 (by norm_num)
  have hlt : r₀ < r₁ := by
    change (-2 + (c 0)⁻¹ + (c 1)⁻¹ - Δ) / 2 < (-2 + (c 0)⁻¹ + (c 1)⁻¹ + Δ) / 2
    linarith
  exact ⟨hr₀, hr₁, hlt⟩

private lemma meixnerEigenvalue_two_pair {c : Fin 2 → ℝ} (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hsum : c 0 + c 1 < 1) (hne : c 0 ≠ c 1) :
    meixnerEigenvalue c 0 =
        (-2 + (c 0)⁻¹ + (c 1)⁻¹ - Real.sqrt (4 + ((c 0)⁻¹ - (c 1)⁻¹) ^ 2)) / 2 ∧
      meixnerEigenvalue c 1 =
        (-2 + (c 0)⁻¹ + (c 1)⁻¹ + Real.sqrt (4 + ((c 0)⁻¹ - (c 1)⁻¹) ^ 2)) / 2 := by
  have hpos : ∀ i : Fin 2, 0 < c i := fun i ↦ by fin_cases i <;> assumption
  have hsum' : ∑ i : Fin 2, c i < 1 := by simpa [Fin.sum_univ_two] using hsum
  have hinj : Function.Injective c := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨hr₀, hr₁, hlt⟩ := two_roots_eval_eq_zero c
  obtain ⟨j₀, hj₀⟩ :=
    (eval_meixnerCharPoly_eq_zero_iff_exists_meixnerEigenvalue hpos hsum' hinj _).mp hr₀
  obtain ⟨j₁, hj₁⟩ :=
    (eval_meixnerCharPoly_eq_zero_iff_exists_meixnerEigenvalue hpos hsum' hinj _).mp hr₁
  have hmono : meixnerEigenvalue c 0 < meixnerEigenvalue c 1 :=
    strictMono_meixnerEigenvalue hpos hsum' hinj (by decide : (0 : Fin 2) < 1)
  fin_cases j₀ <;> fin_cases j₁ <;> simp_all; linarith

/-- Explicit quadratic-formula expression for the smaller eigenvalue `meixnerEigenvalue c 0`
in dimension `n = 2`. -/
theorem meixnerEigenvalue_two_zero {c : Fin 2 → ℝ} (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hsum : c 0 + c 1 < 1) (hne : c 0 ≠ c 1) :
    meixnerEigenvalue c 0 =
      (-2 + (c 0)⁻¹ + (c 1)⁻¹ - Real.sqrt (4 + ((c 0)⁻¹ - (c 1)⁻¹) ^ 2)) / 2 :=
  (meixnerEigenvalue_two_pair hc0 hc1 hsum hne).1

/-- Explicit quadratic-formula expression for the larger eigenvalue `meixnerEigenvalue c 1`
in dimension `n = 2`. -/
theorem meixnerEigenvalue_two_one {c : Fin 2 → ℝ} (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hsum : c 0 + c 1 < 1) (hne : c 0 ≠ c 1) :
    meixnerEigenvalue c 1 =
      (-2 + (c 0)⁻¹ + (c 1)⁻¹ + Real.sqrt (4 + ((c 0)⁻¹ - (c 1)⁻¹) ^ 2)) / 2 :=
  (meixnerEigenvalue_two_pair hc0 hc1 hsum hne).2

/-- Exceptional coincident case in dimension `n = 2`: when `c = ![v, v]` with `0 < v` and
`2 * v < 1`, the two eigenvalues are rational (`-2 + v⁻¹ > 0` and `v⁻¹`), and the characteristic
polynomial vanishes at the parameter reciprocal `v⁻¹`. -/
theorem roots_meixnerCharPoly_two_eq_of_eq {v : ℝ} (hv : 0 < v) (hv2 : 2 * v < 1) :
    (meixnerCharPoly ![v, v]).eval (-2 + v⁻¹) = 0 ∧
      0 < -2 + v⁻¹ ∧
      (meixnerCharPoly ![v, v]).eval v⁻¹ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_meixnerCharPoly_two]; simp; ring
  · have hinv : 2 < v⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hv]; linarith
    linarith
  · rw [eval_meixnerCharPoly_two]; simp; ring

/-- Concrete rational $n = 2$ benchmark: at $\mathbf{c} = (1/4, 2/5)$, the smaller eigenvalue is
$\lambda_0 = 1$. -/
theorem meixnerEigenvalue_benchmark_zero :
    meixnerEigenvalue ![(1 / 4 : ℝ), 2 / 5] 0 = 1 := by
  have h0 := meixnerEigenvalue_two_zero (c := ![(1 / 4 : ℝ), 2 / 5])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  rw [h0, show (4 : ℝ) + ((1 / 4 : ℝ)⁻¹ - (2 / 5 : ℝ)⁻¹) ^ 2 = (5 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete rational $n = 2$ benchmark: at $\mathbf{c} = (1/4, 2/5)$, the larger eigenvalue is
$\lambda_1 = 7/2$. -/
theorem meixnerEigenvalue_benchmark_one :
    meixnerEigenvalue ![(1 / 4 : ℝ), 2 / 5] 1 = 7 / 2 := by
  have h1 := meixnerEigenvalue_two_one (c := ![(1 / 4 : ℝ), 2 / 5])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [h1, show (4 : ℝ) + ((1 / 4 : ℝ)⁻¹ - (2 / 5 : ℝ)⁻¹) ^ 2 = (5 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete rational $n = 2$ benchmark: at $\mathbf{c} = (1/4, 2/5)$, the canonical system
parameter matrix `canonicalMeixnerParam ![(1 / 4 : ℝ), 2 / 5]` has exact rational entries
$\begin{pmatrix} -1/3 & -7 \\ -2/3 & 7/2 \end{pmatrix}$. -/
theorem canonicalMeixnerParam_benchmark :
    canonicalMeixnerParam ![(1 / 4 : ℝ), 2 / 5] =
      Matrix.of ![![(-1 / 3 : ℝ), -7], ![-2 / 3, 7 / 2]] := by
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [canonicalMeixnerParam_apply, meixnerEigenvalue_benchmark_zero]; norm_num
    · rw [canonicalMeixnerParam_apply, meixnerEigenvalue_benchmark_one]; norm_num
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [canonicalMeixnerParam_apply, meixnerEigenvalue_benchmark_zero]; norm_num
    · rw [canonicalMeixnerParam_apply, meixnerEigenvalue_benchmark_one]; norm_num

end TwoDimensional

end Papers.arxiv_2310_04968
