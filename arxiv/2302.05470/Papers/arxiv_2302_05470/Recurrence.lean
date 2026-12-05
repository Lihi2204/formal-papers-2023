module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agniv Sarkar, Eric Severson, "Properties of
   k-Descending Trees", arXiv:2302.05470 (v1), https://arxiv.org/abs/2302.05470v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05470.Asymptotics
public import Papers.arxiv_2302_05470.Grandparent
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear Recurrence and Exact Asymptotic Constants for Quadratic Trees

This module formalizes the row-length linear recurrence (`thm:recurrence`), closed-form row
lengths, exact formulas for $\rho(k)$ (`cor:exact-rho`), errata counterexamples to the proof of
`cor:exact-rho`, golden ratio / Fibonacci specializations, and $k$-ascending parent checks for
Sarkar and Severson (`arXiv:2302.05470v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_05470.treeRecurrence`: the order-$2$ linear recurrence
  $u_{d+2} = a u_{d+1} + b u_d$.
- `Papers.arxiv_2302_05470.rowLength_recurrence` and `rowLength_isSolution_treeRecurrence`:
  the row-length recurrence (`thm:recurrence`) for $k = \frac{a + \sqrt{a^2 + 4b}}{2}$ with
  $a \ge 1$ and $1 - a < b < 1 + a$.
- `Papers.arxiv_2302_05470.rowLength_quadRoot_pos`, `rowLength_quadRoot_neg`,
  `rowLength_quadRoot_zero`: closed-form formulas for $r_d$ in the three regimes $b > 0$, $b < 0$,
  and $b = 0$.
- `Papers.arxiv_2302_05470.rho_quadRoot`: exact formula for $\rho(k)$ (`cor:exact-rho`).
- `Papers.arxiv_2302_05470.errata_exact_rho_proof_neg_formula`,
  `errata_exact_rho_proof_b_zero`: compiling counterexamples to the proof of `cor:exact-rho`.
- `Papers.arxiv_2302_05470.rowLength_goldenRatio_eq_fib`, `rho_goldenRatio`,
  `rho_three_neg_one`, `rho_two_zero`, `ascParent_two_goldenRatio`,
  `ascParent_three_goldenRatio`: concrete specializations and consistency checks.
-/

public section

namespace Papers.arxiv_2302_05470

open Filter Topology

/-! ### Row-Length Linear Recurrence (`thm:recurrence`) -/

/-- The order-2 linear recurrence $u_{d+2} = a u_{d+1} + b u_d$ over $\mathbb{R}$. -/
noncomputable def treeRecurrence (a b : ℤ) : LinearRecurrence ℝ where
  order := 2
  coeffs := ![(b : ℝ), (a : ℝ)]

theorem treeRecurrence_def (a b : ℤ) :
    treeRecurrence a b = { order := 2, coeffs := ![(b : ℝ), (a : ℝ)] } := by
  rw [treeRecurrence]

@[simp]
theorem treeRecurrence_order (a b : ℤ) : (treeRecurrence a b).order = 2 := by
  rw [treeRecurrence]

theorem treeRecurrence_isSolution_iff (a b : ℤ) (u : ℕ → ℝ) :
    (treeRecurrence a b).IsSolution u ↔
      ∀ d : ℕ, u (d + 2) = (a : ℝ) * u (d + 1) + (b : ℝ) * u d := by
  rw [treeRecurrence_def, LinearRecurrence.IsSolution]
  constructor
  · intro h d
    have hd := h d
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero, Nat.one_mod] at hd
    linarith
  · intro h d
    have hd := h d
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero, Nat.one_mod]
    linarith

/-- Base case $r_1 = \lceil k \rceil - 1$ for `thm:recurrence`. -/
theorem rowLength_quadRoot_one {a b : ℤ} (hb_lo : 1 - a < b) :
    rowLength (quadRoot a b) 1 = ⌈quadRoot a b⌉₊ - 1 :=
  rowLength_one (quadRoot_gt_one hb_lo)

/-- Base case $r_1 = a$ when $0 < b < 1 + a$. -/
theorem rowLength_quadRoot_one_pos {a b : ℤ} (ha : 1 ≤ a) (hb_pos : 0 < b)
    (hb_hi : b < 1 + a) :
    rowLength (quadRoot a b) 1 = a.toNat := by
  have hb_lo : 1 - a < b := by omega
  rw [rowLength_one (quadRoot_gt_one hb_lo), ceil_quadRoot_pos hb_pos hb_hi]
  omega

/-- Base case $r_1 = a - 1$ when $1 - a < b \le 0$. -/
theorem rowLength_quadRoot_one_nonpos {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b)
    (hb_le : b ≤ 0) :
    rowLength (quadRoot a b) 1 = a.toNat - 1 := by
  rw [rowLength_one (quadRoot_gt_one hb_lo)]
  rcases lt_or_eq_of_le hb_le with hb_neg | rfl
  · rw [ceil_quadRoot_neg ha hb_lo hb_neg]
  · have ha_real : (a.toNat : ℝ) = (a : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [quadRoot_zero (by omega) rfl, ← ha_real, Nat.ceil_natCast]

/-- Base step $d = 0$ of the row-length recurrence: $r_2 = a r_1 + b r_0$. -/
theorem rowLength_quadRoot_two {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b)
    (hb_hi : b < 1 + a) :
    (rowLength (quadRoot a b) 2 : ℤ) =
      a * (rowLength (quadRoot a b) 1 : ℤ) + b * (rowLength (quadRoot a b) 0 : ℤ) := by
  set k := quadRoot a b
  have hk_gt : 1 < k := quadRoot_gt_one hb_lo
  have hle : iterLeftmost k 1 ≤ iterLeftmost k 2 :=
    (iterLeftmost_strictMono hk_gt).monotone (by omega)
  have h1 : iterLeftmost k 1 = ⌈k⌉₊ := by
    rw [iterLeftmost_succ, iterLeftmost_zero, Nat.cast_one, one_mul]
  have h2 : iterLeftmost k 2 = ⌈(⌈k⌉₊ : ℝ) * k⌉₊ := by
    rw [iterLeftmost_succ, h1]
  have hr2 : (rowLength k 2 : ℤ) = (⌈(⌈k⌉₊ : ℝ) * k⌉₊ : ℤ) - (⌈k⌉₊ : ℤ) := by
    rw [rowLength_eq_sub hk_gt (by omega : 0 < 2), Nat.cast_sub hle, h2, h1]
  rw [hr2, rowLength_zero]
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · have ha2 : 2 ≤ a := by omega
    have hceil_k : ⌈k⌉₊ = a.toNat := ceil_quadRoot_neg ha hb_lo hb_neg
    have hceil_k_int : (⌈k⌉₊ : ℤ) = a := by
      rw [hceil_k]
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hr1 : (rowLength k 1 : ℤ) = a - 1 := by
      rw [rowLength_quadRoot_one_nonpos ha hb_lo hb_neg.le]
      have ha_pos : 1 ≤ a.toNat := by omega
      have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      rw [Nat.cast_sub ha_pos, ha_cast, Nat.cast_one]
    set q := 1 - Int.fract k
    have hq_eq : q = -(b : ℝ) / k := one_sub_fract_quadRoot_neg ha hb_lo hb_neg
    have hk_eq : k = (a : ℝ) - q := by
      have h := quadRoot_eq_add_div hb_lo
      change k = (a : ℝ) + (b : ℝ) / k at h
      rw [hq_eq, neg_div]
      linarith
    have hkq : k * q = -(b : ℝ) := by
      rw [hq_eq, mul_div_cancel₀ _ (zero_lt_one.trans hk_gt).ne']
    have hq_pos : 0 < q := by
      rw [hq_eq]
      exact div_pos (by exact_mod_cast (by omega : 0 < -b)) (zero_lt_one.trans hk_gt)
    have hq_lt : q < 1 := by
      have hfr : 0 < Int.fract k := lt_of_le_of_ne (Int.fract_nonneg k) fun h0 ↦
        (quadRoot_irrational ha hb_lo hb_hi hb_neg.ne).ne_int ⌊k⌋
          (by linarith [Int.floor_add_fract k])
      dsimp [q]
      linarith
    have hmul : (⌈k⌉₊ : ℝ) * k = ((a ^ 2 + b : ℤ) : ℝ) - q ^ 2 := by
      have hceil_r : (⌈k⌉₊ : ℝ) = (a : ℝ) := by exact_mod_cast hceil_k_int
      have haq : (a : ℝ) * q - q ^ 2 = -(b : ℝ) := by
        calc (a : ℝ) * q - q ^ 2 = k * q := by rw [hk_eq]; ring
          _ = -(b : ℝ) := hkq
      rw [hceil_r, hk_eq]
      push_cast
      linarith
    have hceil_mul : (⌈(⌈k⌉₊ : ℝ) * k⌉₊ : ℤ) = a ^ 2 + b := by
      have hnn : 0 ≤ (⌈k⌉₊ : ℝ) * k := by positivity
      rw [Int.natCast_ceil_eq_ceil hnn, Int.ceil_eq_iff, hmul]
      push_cast
      constructor <;> nlinarith
    rw [hceil_mul, hceil_k_int, hr1]
    push_cast
    ring
  · have ha2 : 2 ≤ a := by omega
    have hk_eq : k = (a : ℝ) := quadRoot_zero (by omega) rfl
    have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have ha_real : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast ha_cast
    have hceil_k : ⌈k⌉₊ = a.toNat := by
      rw [hk_eq, ← ha_real, Nat.ceil_natCast]
    have hceil_k_int : (⌈k⌉₊ : ℤ) = a := by
      rw [hceil_k, ha_cast]
    have hr1 : (rowLength k 1 : ℤ) = a - 1 := by
      rw [rowLength_quadRoot_one_nonpos ha hb_lo le_rfl]
      have ha_pos : 1 ≤ a.toNat := by omega
      rw [Nat.cast_sub ha_pos, ha_cast, Nat.cast_one]
    have hceil_mul : (⌈(⌈k⌉₊ : ℝ) * k⌉₊ : ℤ) = a ^ 2 := by
      have hprod : (⌈k⌉₊ : ℝ) * k = ((a.toNat * a.toNat : ℕ) : ℝ) := by
        rw [hceil_k, hk_eq, Nat.cast_mul, ha_real]
      rw [hprod, Nat.ceil_natCast, Nat.cast_mul, ha_cast]
      ring
    rw [hceil_mul, hceil_k_int, hr1]
    ring
  · have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have hceil_k : ⌈k⌉₊ = a.toNat + 1 := ceil_quadRoot_pos hb_pos hb_hi
    have hceil_k_int : (⌈k⌉₊ : ℤ) = a + 1 := by
      rw [hceil_k, Nat.cast_add, Nat.cast_one, ha_cast]
    have hr1 : (rowLength k 1 : ℤ) = a := by
      rw [rowLength_quadRoot_one_pos ha hb_pos hb_hi, ha_cast]
    set q := Int.fract k
    have hq_eq : q = (b : ℝ) / k := fract_quadRoot_pos hb_pos hb_hi
    have hk_eq : k = (a : ℝ) + q := by
      linarith [quadRoot_eq_add_div hb_lo, hq_eq]
    have hkq : k * q = (b : ℝ) := by
      rw [hq_eq, mul_div_cancel₀ _ (zero_lt_one.trans hk_gt).ne']
    have hq_pos : 0 < q := by
      rw [hq_eq]
      exact div_pos (by exact_mod_cast hb_pos) (zero_lt_one.trans hk_gt)
    have hq_lt : q < 1 := Int.fract_lt_one k
    have hmul : (⌈k⌉₊ : ℝ) * k = ((a ^ 2 + a + b : ℤ) : ℝ) + q * (1 - q) := by
      have hceil_r : (⌈k⌉₊ : ℝ) = (a : ℝ) + 1 := by exact_mod_cast hceil_k_int
      have haq : (a : ℝ) * q + q ^ 2 = (b : ℝ) := by
        calc (a : ℝ) * q + q ^ 2 = k * q := by rw [hk_eq]; ring
          _ = (b : ℝ) := hkq
      rw [hceil_r, hk_eq]
      push_cast
      linarith
    have hceil_mul : (⌈(⌈k⌉₊ : ℝ) * k⌉₊ : ℤ) = a ^ 2 + a + b + 1 := by
      have hnn : 0 ≤ (⌈k⌉₊ : ℝ) * k := by positivity
      rw [Int.natCast_ceil_eq_ceil hnn, Int.ceil_eq_iff, hmul]
      push_cast
      constructor <;> nlinarith
    rw [hceil_mul, hceil_k_int, hr1]
    push_cast
    ring

private lemma sum_children_childCount_eq {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b)
    (hb_hi : b < 1 + a) {w : ℕ} (hw : 0 < w) :
    ∑ c ∈ children (quadRoot a b) w, (childCount (quadRoot a b) c : ℤ) =
      a * (childCount (quadRoot a b) w : ℤ) + b := by
  classical
  set k := quadRoot a b
  have hk_gt : 1 < k := quadRoot_gt_one hb_lo
  have hsplit := Finset.sum_filter_add_sum_filter_not (children k w)
    (fun c ↦ countIndicator k c ∈ floorRange k) (fun c ↦ (childCount k c : ℤ))
  have hsum_fl : ∑ c ∈ (children k w).filter (fun c ↦ countIndicator k c ∈ floorRange k),
      (childCount k c : ℤ) =
      (((children k w).filter (fun c ↦ countIndicator k c ∈ floorRange k)).card : ℤ) *
        (⌊k⌋₊ : ℤ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_filter] at hc
    rw [(childCount_eq_floor_or_ceil hk_gt c).1 hc.2]
  have hsum_cl : ∑ c ∈ (children k w).filter (fun c ↦ countIndicator k c ∉ floorRange k),
      (childCount k c : ℤ) =
      (((children k w).filter (fun c ↦ countIndicator k c ∉ floorRange k)).card : ℤ) *
        (⌈k⌉₊ : ℤ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_filter] at hc
    rw [(childCount_eq_floor_or_ceil hk_gt c).2 hc.2]
  have hcard_sum :
      (((children k w).filter (fun c ↦ countIndicator k c ∈ floorRange k)).card : ℤ) +
        (((children k w).filter (fun c ↦ countIndicator k c ∉ floorRange k)).card : ℤ) =
        (childCount k w : ℤ) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, childCount_def]
  have htotal : ∑ c ∈ children k w, (childCount k c : ℤ) =
      (((children k w).filter (fun c ↦ countIndicator k c ∈ floorRange k)).card : ℤ) *
        (⌊k⌋₊ : ℤ) +
      (((children k w).filter (fun c ↦ countIndicator k c ∉ floorRange k)).card : ℤ) *
        (⌈k⌉₊ : ℤ) := by
    rw [← hsplit, hsum_fl, hsum_cl]
  rw [htotal]
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have hfl_int : (⌊k⌋₊ : ℤ) = a - 1 := by
      rw [floor_quadRoot_neg ha hb_lo hb_neg]
      have ha_pos : 1 ≤ a.toNat := by omega
      rw [Nat.cast_sub ha_pos, ha_cast, Nat.cast_one]
    have hcl_int : (⌈k⌉₊ : ℤ) = a := by
      rw [ceil_quadRoot_neg ha hb_lo hb_neg, ha_cast]
    have hcard_fl : (((children k w).filter
        (fun c ↦ countIndicator k c ∈ floorRange k)).card : ℤ) = -b := by
      have hg := grandparent_neg_node ha hb_lo hb_neg hw
      have hcast : (((-b).toNat : ℕ) : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      rw [← hcast]
      exact_mod_cast hg
    rw [hfl_int, hcl_int, hcard_fl, ← hcard_sum, hcard_fl]
    ring
  · have ha2 : 2 ≤ a := by omega
    have hk_eq : k = (a : ℝ) := quadRoot_zero (by omega) rfl
    have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have hk_nat : k = ((a.toNat : ℕ) : ℝ) := by
      rw [hk_eq]
      exact_mod_cast ha_cast.symm
    have hfl_int : (⌊k⌋₊ : ℤ) = a := by
      rw [hk_nat, Nat.floor_natCast, ha_cast]
    have hcl_int : (⌈k⌉₊ : ℤ) = a := by
      rw [hk_nat, Nat.ceil_natCast, ha_cast]
    rw [hfl_int, hcl_int, ← hcard_sum]
    ring
  · have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have hfl_int : (⌊k⌋₊ : ℤ) = a := by
      rw [floor_quadRoot_pos hb_pos hb_hi, ha_cast]
    have hcl_int : (⌈k⌉₊ : ℤ) = a + 1 := by
      rw [ceil_quadRoot_pos hb_pos hb_hi, Nat.cast_add, Nat.cast_one, ha_cast]
    have hcard_cl : (((children k w).filter
        (fun c ↦ countIndicator k c ∉ floorRange k)).card : ℤ) = b := by
      have hfilt_eq : (children k w).filter (fun c ↦ countIndicator k c ∉ floorRange k) =
          (children k w).filter (fun c ↦ countIndicator k c ∈ ceilRange k) := by
        ext c
        simp only [Finset.mem_filter, countIndicator_not_mem_floorRange_iff]
      rw [hfilt_eq]
      have hg := grandparent_pos_node ha hb_pos hb_hi hw
      have hcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
      rw [← hcast]
      exact_mod_cast hg
    rw [hfl_int, hcl_int, hcard_cl, ← hcard_sum, hcard_cl]
    ring

/-- **Theorem (`thm:recurrence`)**: For $a, b \in \mathbb{Z}$ with $a \ge 1$ and
$1 - a < b < 1 + a$, the row-length sequence of the $k$-descending tree for
$k = (a + \sqrt{a^2 + 4b}) / 2$ satisfies $r_{d+2} = a r_{d+1} + b r_d$
for all $d \in \mathbb{N}$. -/
theorem rowLength_recurrence {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb_hi : b < 1 + a)
    (d : ℕ) :
    (rowLength (quadRoot a b) (d + 2) : ℤ) =
      a * (rowLength (quadRoot a b) (d + 1) : ℤ) + b * (rowLength (quadRoot a b) d : ℤ) := by
  cases d with
  | zero => exact rowLength_quadRoot_two ha hb_lo hb_hi
  | succ d' =>
    set k := quadRoot a b
    have hk_gt : 1 < k := quadRoot_gt_one hb_lo
    have hr3 : (rowLength k (d' + 3) : ℤ) =
        ∑ w ∈ rowNodes k (d' + 1), ∑ c ∈ children k w, (childCount k c : ℤ) := by
      have h1 := rowLength_succ_eq_sum_childCount hk_gt (by omega : 0 < d' + 2)
      have h2 := rowNodes_succ_eq_biUnion hk_gt (by omega : 0 < d' + 1)
      have hdisj : ∀ u ∈ rowNodes k (d' + 1), ∀ v ∈ rowNodes k (d' + 1), u ≠ v →
          Disjoint (children k u) (children k v) :=
        fun u _ v _ huv ↦ children_disjoint hk_gt huv
      rw [show d' + 1 + 2 = d' + 2 + 1 by omega, h1, h2, Finset.sum_biUnion hdisj]
      push_cast
      rfl
    have hsum_step : ∑ w ∈ rowNodes k (d' + 1), ∑ c ∈ children k w, (childCount k c : ℤ) =
        ∑ w ∈ rowNodes k (d' + 1), (a * (childCount k w : ℤ) + b) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hdep : depth k w = d' + 1 := (mem_rowNodes_iff hk_gt (d' + 1) w).mp hw
      have hw_pos : 0 < w := by
        refine Nat.pos_of_ne_zero fun hw0 ↦ ?_
        rw [hw0, depth_zero] at hdep
        omega
      exact sum_children_childCount_eq ha hb_lo hb_hi hw_pos
    have hsum_eval : ∑ w ∈ rowNodes k (d' + 1), (a * (childCount k w : ℤ) + b) =
        a * (rowLength k (d' + 2) : ℤ) + b * (rowLength k (d' + 1) : ℤ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hc := rowLength_succ_eq_sum_childCount hk_gt (by omega : 0 < d' + 1)
      have hc_int : ∑ w ∈ rowNodes k (d' + 1), (childCount k w : ℤ) =
          (rowLength k (d' + 2) : ℤ) := by
        exact_mod_cast hc.symm
      rw [hc_int]
      simp_rw [rowLength_def]
      ring
    rw [hr3, hsum_step, hsum_eval]

theorem rowLength_isSolution_treeRecurrence {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b)
    (hb_hi : b < 1 + a) :
    (treeRecurrence a b).IsSolution (fun d ↦ (rowLength (quadRoot a b) d : ℝ)) := by
  rw [treeRecurrence_isSolution_iff]
  intro d
  exact_mod_cast rowLength_recurrence ha hb_lo hb_hi d

/-! ### Closed-Form Solutions and Exact Formula for $\rho(k)$ (`cor:exact-rho`) -/

private lemma geom_quadRoot_isSolution {a b : ℤ} (hb_lo : 1 - a ≤ b) :
    (treeRecurrence a b).IsSolution (fun d ↦ (quadRoot a b) ^ d) := by
  rw [treeRecurrence_isSolution_iff]
  intro d
  calc (quadRoot a b) ^ (d + 2)
      = (quadRoot a b) ^ d * (quadRoot a b) ^ 2 := by ring
    _ = (quadRoot a b) ^ d * ((a : ℝ) * quadRoot a b + (b : ℝ)) := by rw [quadRoot_sq hb_lo]
    _ = (a : ℝ) * (quadRoot a b) ^ (d + 1) + (b : ℝ) * (quadRoot a b) ^ d := by ring

private lemma geom_quadConj_isSolution {a b : ℤ} (hb_lo : 1 - a ≤ b) :
    (treeRecurrence a b).IsSolution (fun d ↦ (quadConj a b) ^ d) := by
  rw [treeRecurrence_isSolution_iff]
  intro d
  calc (quadConj a b) ^ (d + 2)
      = (quadConj a b) ^ d * (quadConj a b) ^ 2 := by ring
    _ = (quadConj a b) ^ d * ((a : ℝ) * quadConj a b + (b : ℝ)) := by rw [quadConj_sq hb_lo]
    _ = (a : ℝ) * (quadConj a b) ^ (d + 1) + (b : ℝ) * (quadConj a b) ^ d := by ring

/-- Closed-form row length for $b > 0$:
$r_d = (k_1^{d+1} - k_2^{d+1}) / \sqrt{a^2 + 4b}$. -/
theorem rowLength_quadRoot_pos {a b : ℤ} (ha : 1 ≤ a) (hb_pos : 0 < b) (hb_hi : b < 1 + a)
    (d : ℕ) :
    (rowLength (quadRoot a b) d : ℝ) =
      ((quadRoot a b) ^ (d + 1) - (quadConj a b) ^ (d + 1)) /
        Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
  have hb_lo : 1 - a < b := by omega
  set k₁ := quadRoot a b
  set k₂ := quadConj a b
  set s := Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (quadDisc_pos hb_lo)).ne'
  have hsub : k₁ - k₂ = s := quadRoot_sub_quadConj a b
  have hadd : k₁ + k₂ = (a : ℝ) := quadRoot_add_quadConj a b
  let v : ℕ → ℝ := fun n ↦ (k₁ ^ (n + 1) - k₂ ^ (n + 1)) / s
  have hv_sol : (treeRecurrence a b).IsSolution v := by
    have hsol1 : (treeRecurrence a b).IsSolution (fun n ↦ (k₁ / s) * k₁ ^ n) :=
      ((treeRecurrence a b).solSpace.smul_mem (k₁ / s) (geom_quadRoot_isSolution hb_lo.le))
    have hsol2 : (treeRecurrence a b).IsSolution (fun n ↦ (k₂ / s) * k₂ ^ n) :=
      ((treeRecurrence a b).solSpace.smul_mem (k₂ / s) (geom_quadConj_isSolution hb_lo.le))
    have hsub_sol : (treeRecurrence a b).IsSolution
        ((fun n ↦ (k₁ / s) * k₁ ^ n) - (fun n ↦ (k₂ / s) * k₂ ^ n)) :=
      (treeRecurrence a b).solSpace.sub_mem hsol1 hsol2
    have hv_eq : v = (fun n ↦ (k₁ / s) * k₁ ^ n) - (fun n ↦ (k₂ / s) * k₂ ^ n) := by
      ext n
      simp only [v, Pi.sub_apply]
      ring
    rwa [hv_eq]
  have hu_sol := rowLength_isSolution_treeRecurrence ha hb_lo hb_hi
  have heq : (fun n : ℕ ↦ (rowLength k₁ n : ℝ)) = v := by
    rw [(treeRecurrence a b).eq_iff_eqOn_range_order _ v hu_sol hv_sol]
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range, treeRecurrence_order] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [v, zero_add, pow_one, rowLength_zero, Nat.cast_one]
      rw [hsub, div_self hs_ne]
    · simp only [v]
      rw [rowLength_quadRoot_one_pos ha hb_pos hb_hi]
      have ha_cast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [ha_cast, show (1 : ℕ) + 1 = 2 by rfl]
      have hsq : k₁ ^ 2 - k₂ ^ 2 = s * (a : ℝ) := by
        calc k₁ ^ 2 - k₂ ^ 2 = (k₁ - k₂) * (k₁ + k₂) := by ring
          _ = s * (a : ℝ) := by rw [hsub, hadd]
      rw [hsq, mul_div_cancel_left₀ _ hs_ne]
  exact congrFun heq d

/-- Closed-form row length for $b < 0$:
$r_d = ((k_1 - 1) k_1^d - (k_2 - 1) k_2^d) / \sqrt{a^2 + 4b}$. -/
theorem rowLength_quadRoot_neg {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb_neg : b < 0)
    (d : ℕ) :
    (rowLength (quadRoot a b) d : ℝ) =
      ((quadRoot a b - 1) * (quadRoot a b) ^ d -
        (quadConj a b - 1) * (quadConj a b) ^ d) /
        Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
  have hb_hi : b < 1 + a := by omega
  set k₁ := quadRoot a b
  set k₂ := quadConj a b
  set s := Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (quadDisc_pos hb_lo)).ne'
  have hsub : k₁ - k₂ = s := quadRoot_sub_quadConj a b
  have hadd : k₁ + k₂ = (a : ℝ) := quadRoot_add_quadConj a b
  let v : ℕ → ℝ := fun n ↦ ((k₁ - 1) * k₁ ^ n - (k₂ - 1) * k₂ ^ n) / s
  have hv_sol : (treeRecurrence a b).IsSolution v := by
    have hsol1 : (treeRecurrence a b).IsSolution (fun n ↦ ((k₁ - 1) / s) * k₁ ^ n) :=
      ((treeRecurrence a b).solSpace.smul_mem ((k₁ - 1) / s)
        (geom_quadRoot_isSolution hb_lo.le))
    have hsol2 : (treeRecurrence a b).IsSolution (fun n ↦ ((k₂ - 1) / s) * k₂ ^ n) :=
      ((treeRecurrence a b).solSpace.smul_mem ((k₂ - 1) / s)
        (geom_quadConj_isSolution hb_lo.le))
    have hsub_sol : (treeRecurrence a b).IsSolution
        ((fun n ↦ ((k₁ - 1) / s) * k₁ ^ n) - (fun n ↦ ((k₂ - 1) / s) * k₂ ^ n)) :=
      (treeRecurrence a b).solSpace.sub_mem hsol1 hsol2
    have hv_eq : v = (fun n ↦ ((k₁ - 1) / s) * k₁ ^ n) -
        (fun n ↦ ((k₂ - 1) / s) * k₂ ^ n) := by
      ext n
      simp only [v, Pi.sub_apply]
      ring
    rwa [hv_eq]
  have hu_sol := rowLength_isSolution_treeRecurrence ha hb_lo hb_hi
  have heq : (fun n : ℕ ↦ (rowLength k₁ n : ℝ)) = v := by
    rw [(treeRecurrence a b).eq_iff_eqOn_range_order _ v hu_sol hv_sol]
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range, treeRecurrence_order] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [v, pow_zero, mul_one, rowLength_zero, Nat.cast_one]
      rw [show (k₁ - 1) - (k₂ - 1) = k₁ - k₂ by ring, hsub, div_self hs_ne]
    · simp only [v, pow_one]
      rw [rowLength_quadRoot_one_nonpos ha hb_lo hb_neg.le]
      have ha_pos : 1 ≤ a.toNat := by omega
      have ha_cast : (a.toNat : ℝ) = (a : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [Nat.cast_sub ha_pos, ha_cast, Nat.cast_one]
      have hnum : (k₁ - 1) * k₁ - (k₂ - 1) * k₂ = s * ((a : ℝ) - 1) := by
        calc (k₁ - 1) * k₁ - (k₂ - 1) * k₂ = (k₁ - k₂) * (k₁ + k₂ - 1) := by ring
          _ = s * ((a : ℝ) - 1) := by rw [hsub, hadd]
      rw [hnum, mul_div_cancel_left₀ _ hs_ne]
  exact congrFun heq d

/-- Closed-form row length for $b = 0$: $r_d = (a - 1) a^{d - 1}$ for $d \ge 1$. -/
theorem rowLength_quadRoot_zero {a b : ℤ} (ha : 2 ≤ a) (hb : b = 0) {d : ℕ} (hd : 1 ≤ d) :
    rowLength (quadRoot a b) d = (a.toNat - 1) * a.toNat ^ (d - 1) := by
  have hk_eq : quadRoot a b = (a.toNat : ℝ) := by
    rw [quadRoot_zero (by omega) hb]
    exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  have hk_gt : 1 < quadRoot a b := by
    rw [hk_eq]
    exact_mod_cast (by omega : 1 < a.toNat)
  have hiter : ∀ n : ℕ, iterLeftmost (quadRoot a b) n = a.toNat ^ n := by
    intro n
    induction n with
    | zero => simp [iterLeftmost_zero]
    | succ n ih =>
      rw [iterLeftmost_succ, ih, hk_eq, ← Nat.cast_mul, Nat.ceil_natCast, pow_succ]
  rw [rowLength_eq_sub hk_gt hd, hiter d, hiter (d - 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel, pow_succ', Nat.mul_sub_one, mul_comm]

/-- **Corollary (`cor:exact-rho`, $b > 0$)**: $\rho(k) = k / \sqrt{a^2 + 4b}$ when
$0 < b < 1 + a$. -/
theorem rho_quadRoot_pos {a b : ℤ} (ha : 1 ≤ a) (hb_pos : 0 < b) (hb_hi : b < 1 + a) :
    rho (quadRoot a b) = quadRoot a b / Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
  have hb_lo : 1 - a < b := by omega
  set k₁ := quadRoot a b
  set k₂ := quadConj a b
  set s := Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))
  have hk_gt : 1 < k₁ := quadRoot_gt_one hb_lo
  have hk_pos : 0 < k₁ := zero_lt_one.trans hk_gt
  have hratio_lt : |k₂ / k₁| < 1 := by
    rw [abs_div, abs_of_pos hk_pos, div_lt_one hk_pos]
    exact (abs_quadConj_lt_one ha hb_lo hb_hi).trans hk_gt
  have hpow0 : Tendsto (fun d : ℕ ↦ (k₂ / k₁) ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr hratio_lt
  have hlim : Tendsto (fun d : ℕ ↦ (rowLength k₁ d : ℝ) / k₁ ^ d) atTop (𝓝 (k₁ / s)) := by
    have heq : (fun d : ℕ ↦ (rowLength k₁ d : ℝ) / k₁ ^ d) =
        (fun d : ℕ ↦ (k₁ - k₂ * (k₂ / k₁) ^ d) / s) := by
      ext d
      rw [rowLength_quadRoot_pos ha hb_pos hb_hi d]
      change ((k₁ ^ (d + 1) - k₂ ^ (d + 1)) / s) / k₁ ^ d = (k₁ - k₂ * (k₂ / k₁) ^ d) / s
      rw [pow_succ, pow_succ, div_pow]
      field_simp [hk_pos.ne']
    rw [heq]
    have hnum : Tendsto (fun d : ℕ ↦ k₁ - k₂ * (k₂ / k₁) ^ d) atTop (𝓝 (k₁ - k₂ * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow0)
    simpa only [mul_zero, sub_zero] using hnum.div_const s
  exact tendsto_nhds_unique (tendsto_rowLength_div_pow hk_gt) hlim

/-- **Corollary (`cor:exact-rho`, $b < 0$)**: $\rho(k) = (k - 1) / \sqrt{a^2 + 4b}$ when
$1 - a < b < 0$. -/
theorem rho_quadRoot_neg {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb_neg : b < 0) :
    rho (quadRoot a b) = (quadRoot a b - 1) / Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
  have hb_hi : b < 1 + a := by omega
  set k₁ := quadRoot a b
  set k₂ := quadConj a b
  set s := Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))
  have hk_gt : 1 < k₁ := quadRoot_gt_one hb_lo
  have hk_pos : 0 < k₁ := zero_lt_one.trans hk_gt
  have hratio_lt : |k₂ / k₁| < 1 := by
    rw [abs_div, abs_of_pos hk_pos, div_lt_one hk_pos]
    exact (abs_quadConj_lt_one ha hb_lo hb_hi).trans hk_gt
  have hpow0 : Tendsto (fun d : ℕ ↦ (k₂ / k₁) ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr hratio_lt
  have hlim : Tendsto (fun d : ℕ ↦ (rowLength k₁ d : ℝ) / k₁ ^ d) atTop
      (𝓝 ((k₁ - 1) / s)) := by
    have heq : (fun d : ℕ ↦ (rowLength k₁ d : ℝ) / k₁ ^ d) =
        (fun d : ℕ ↦ ((k₁ - 1) - (k₂ - 1) * (k₂ / k₁) ^ d) / s) := by
      ext d
      rw [rowLength_quadRoot_neg ha hb_lo hb_neg d]
      change (((k₁ - 1) * k₁ ^ d - (k₂ - 1) * k₂ ^ d) / s) / k₁ ^ d =
        ((k₁ - 1) - (k₂ - 1) * (k₂ / k₁) ^ d) / s
      rw [div_pow]
      field_simp [hk_pos.ne']
    rw [heq]
    have hnum : Tendsto (fun d : ℕ ↦ (k₁ - 1) - (k₂ - 1) * (k₂ / k₁) ^ d) atTop
        (𝓝 ((k₁ - 1) - (k₂ - 1) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow0)
    simpa only [mul_zero, sub_zero] using hnum.div_const s
  exact tendsto_nhds_unique (tendsto_rowLength_div_pow hk_gt) hlim

/-- **Corollary (`cor:exact-rho`, $b = 0$)**: $\rho(a) = (a - 1) / a$ for $a \ge 2$. -/
theorem rho_quadRoot_zero {a b : ℤ} (ha : 2 ≤ a) (hb : b = 0) :
    rho (quadRoot a b) = ((a : ℝ) - 1) / (a : ℝ) := by
  have hk_eq : quadRoot a b = (a : ℝ) := quadRoot_zero (by omega) hb
  have hk_gt : 1 < quadRoot a b := by
    rw [hk_eq]
    exact_mod_cast (by omega : 1 < a)
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have ha_cast : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have ham1_cast : ((a.toNat - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a.toNat), ha_cast, Nat.cast_one]
  have hev : (fun d : ℕ ↦ (rowLength (quadRoot a b) d : ℝ) / (quadRoot a b) ^ d) =ᶠ[atTop]
      fun _ ↦ ((a : ℝ) - 1) / (a : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    rw [rowLength_quadRoot_zero ha hb hd, Nat.cast_mul, Nat.cast_pow, ham1_cast, ha_cast, hk_eq]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [Nat.add_sub_cancel, pow_succ']
    field_simp [ha_ne]
  have hlim : Tendsto (fun d : ℕ ↦ (rowLength (quadRoot a b) d : ℝ) / (quadRoot a b) ^ d)
      atTop (𝓝 (((a : ℝ) - 1) / (a : ℝ))) :=
    tendsto_const_nhds.congr' hev.symm
  exact tendsto_nhds_unique (tendsto_rowLength_div_pow hk_gt) hlim

/-- **Corollary (`cor:exact-rho`)**: Exact closed-form expression for $\rho(k)$ when
$k = (a + \sqrt{a^2 + 4b}) / 2$ with $a \ge 1$ and $1 - a < b < 1 + a$. -/
theorem rho_quadRoot {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb_hi : b < 1 + a) :
    rho (quadRoot a b) =
      if 0 < b then quadRoot a b / Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))
      else if b < 0 then (quadRoot a b - 1) / Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))
      else ((a : ℝ) - 1) / (a : ℝ) := by
  split_ifs with hb_pos hb_neg
  · exact rho_quadRoot_pos ha hb_pos hb_hi
  · exact rho_quadRoot_neg ha hb_lo hb_neg
  · exact rho_quadRoot_zero (by omega : 2 ≤ a) (by omega : b = 0)

/-! ### Proof Errata Counterexamples for `cor:exact-rho` -/

/-- Counterexample to the $b < 0$ closed form printed in the proof of `cor:exact-rho`:
for $a = 3, b = -1, d = 1$, the printed formula $((k_1 - 1)^2 - (k_2 - 1)^2) / \sqrt{5}$
evaluates to $1$, whereas $r_1 = 2$. -/
theorem errata_exact_rho_proof_neg_formula :
    ((quadRoot 3 (-1) - 1) ^ 2 - (quadConj 3 (-1) - 1) ^ 2) /
        Real.sqrt ((3 : ℝ) ^ 2 + 4 * (-1 : ℝ)) = 1 ∧
      (rowLength (quadRoot 3 (-1)) 1 : ℝ) = 2 := by
  have hsub : quadRoot 3 (-1) - quadConj 3 (-1) = Real.sqrt ((3 : ℝ) ^ 2 + 4 * (-1 : ℝ)) := by
    exact_mod_cast quadRoot_sub_quadConj 3 (-1)
  have hadd : quadRoot 3 (-1) + quadConj 3 (-1) = (3 : ℝ) := by
    exact_mod_cast quadRoot_add_quadConj 3 (-1)
  have hs_ne : Real.sqrt ((3 : ℝ) ^ 2 + 4 * (-1 : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · have hnum : (quadRoot 3 (-1) - 1) ^ 2 - (quadConj 3 (-1) - 1) ^ 2 =
        (quadRoot 3 (-1) - quadConj 3 (-1)) * (quadRoot 3 (-1) + quadConj 3 (-1) - 2) := by ring
    rw [hnum, hsub, hadd]
    field_simp [hs_ne]
    ring
  · have hr1 := rowLength_quadRoot_one_nonpos (a := 3) (b := -1) (by omega) (by omega) (by omega)
    rw [hr1]
    norm_num

/-- Counterexample to the $b \ge 0$ formula printed in the proof of `cor:exact-rho`:
for $a = 2, b = 0$, $k_1 / \sqrt{a^2 + 4b} = 1$, whereas $\rho(2) = 1 / 2$. -/
theorem errata_exact_rho_proof_b_zero :
    quadRoot 2 0 / Real.sqrt ((2 : ℝ) ^ 2 + 4 * (0 : ℝ)) = 1 ∧
      rho (quadRoot 2 0) = 1 / 2 := by
  constructor
  · rw [quadRoot_zero (by omega) rfl,
      show (2 : ℝ) ^ 2 + 4 * (0 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [rho_quadRoot_zero (a := 2) (b := 0) (by omega) rfl]
    norm_num

/-! ### Concrete Specializations and Non-Vacuity Checks -/

/-- Specialization of `quadRoot` at $(a, b) = (1, 1)$ to `Real.goldenRatio`. -/
theorem quadRoot_one_one_eq_goldenRatio : quadRoot 1 1 = Real.goldenRatio := by
  rw [quadRoot_def, Real.goldenRatio]
  norm_num

/-- Specialization of `quadConj` at $(a, b) = (1, 1)$ to `Real.goldenConj`. -/
theorem quadConj_one_one_eq_goldenConj : quadConj 1 1 = Real.goldenConj := by
  rw [quadConj_def, Real.goldenConj]
  norm_num

/-- For the golden ratio $\varphi$-tree, the row length at depth $d$ is $F_{d+1}$. -/
theorem rowLength_goldenRatio_eq_fib (d : ℕ) :
    rowLength Real.goldenRatio d = Nat.fib (d + 1) := by
  apply Nat.cast_injective (R := ℝ)
  rw [← quadRoot_one_one_eq_goldenRatio,
    rowLength_quadRoot_pos (a := 1) (b := 1) (by omega) (by omega) (by omega) d,
    quadRoot_one_one_eq_goldenRatio, quadConj_one_one_eq_goldenConj, Real.coe_fib_eq]
  norm_num

/-- Exact value $\rho(\varphi) = \varphi / \sqrt{5}$. -/
theorem rho_goldenRatio : rho Real.goldenRatio = Real.goldenRatio / Real.sqrt 5 := by
  rw [← quadRoot_one_one_eq_goldenRatio,
    rho_quadRoot_pos (a := 1) (b := 1) (by omega) (by omega) (by omega),
    quadRoot_one_one_eq_goldenRatio]
  norm_num

/-- Non-degenerate negative-$b$ check: $\rho(\mathrm{quadRoot}\;3\;(-1)) = (k - 1)/\sqrt{5}$. -/
theorem rho_three_neg_one :
    rho (quadRoot 3 (-1)) = (quadRoot 3 (-1) - 1) / Real.sqrt 5 := by
  rw [rho_quadRoot_neg (a := 3) (b := -1) (by omega) (by omega) (by omega)]
  norm_num

/-- Non-degenerate integer check: $\rho(2) = 1 / 2$. -/
theorem rho_two_zero : rho (quadRoot 2 0) = 1 / 2 := by
  rw [rho_quadRoot_zero (a := 2) (b := 0) (by omega) rfl]
  norm_num

/-- Node $2$ is a fixed point of the $\varphi$-ascending parent map. -/
theorem ascParent_two_goldenRatio : ascParent Real.goldenRatio 2 = 2 := by
  rw [ascParent_def, Nat.ceil_eq_iff (by norm_num)]
  have h2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hp : 0 < Real.goldenRatio := Real.goldenRatio_pos
  norm_num
  exact ⟨(one_lt_div hp).mpr h2,
    (div_le_iff₀ hp).mpr (by linarith [Real.one_lt_goldenRatio])⟩

/-- Node $3$ has $\varphi$-ascending parent $2$. -/
theorem ascParent_three_goldenRatio : ascParent Real.goldenRatio 3 = 2 := by
  rw [ascParent_def, Nat.ceil_eq_iff (by norm_num)]
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlo : (3 : ℝ) / 2 < Real.goldenRatio := by
    rw [Real.goldenRatio]
    linarith
  have hhi : Real.goldenRatio < 3 := Real.goldenRatio_lt_two.trans (by norm_num)
  have hp : 0 < Real.goldenRatio := Real.goldenRatio_pos
  norm_num
  exact ⟨(one_lt_div hp).mpr hhi, (div_le_iff₀ hp).mpr (by linarith)⟩

end Papers.arxiv_2302_05470
