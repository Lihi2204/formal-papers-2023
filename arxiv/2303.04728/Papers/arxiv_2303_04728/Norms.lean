module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakhar Kabluchko, Joscha Prochno, Mathias
   Sonnleitner, "A probabilistic approach to Lorentz balls ℓq,1n", arXiv:2303.04728,
   https://arxiv.org/abs/2303.04728, DOI: https://doi.org/10.1016/j.jfa.2024.110682. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reciprocal Exponents, Rearrangements, and Lorentz Norms

This module defines the reciprocal exponent `invExp`, the non-increasing absolute rearrangement
`nonIncreasingAbsRearr`, coordinate permutations and sign flips (`permVec`, `signVecMul`), and
the $\ell_\infty^n$, $\ell_r^n$, and Lorentz $\ell_{q,p}^n$ norms on `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

Corresponds to Section 1 and Section 2 of Zakhar Kabluchko, Joscha Prochno, and Mathias
Sonnleitner, "A probabilistic approach to Lorentz balls $\ell_{q,1}^n$" (`arXiv:2303.04728`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2303_04728

/-! ### 1. Reciprocal Exponents -/

/-- The reciprocal exponent $1/p \in \mathbb{R}$ for $p \in [0, \infty]$, taking $1/\infty = 0$. -/
def invExp (p : ℝ≥0∞) : ℝ := p⁻¹.toReal

theorem invExp_def (p : ℝ≥0∞) : invExp p = p⁻¹.toReal := rfl

@[simp]
theorem invExp_top : invExp ⊤ = 0 := by simp [invExp_def]

@[simp]
theorem invExp_zero : invExp 0 = 0 := by simp [invExp_def]

@[simp]
theorem invExp_one : invExp 1 = 1 := by simp [invExp_def]

@[simp]
theorem invExp_ofReal {p : ℝ} (hp : 0 ≤ p) : invExp (ENNReal.ofReal p) = p⁻¹ := by
  rw [invExp_def, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp]

theorem invExp_coe (p : ℝ≥0) : invExp p = (p : ℝ)⁻¹ := by
  rw [invExp_def, ENNReal.toReal_inv, ENNReal.coe_toReal]

theorem invExp_nonneg (p : ℝ≥0∞) : 0 ≤ invExp p := ENNReal.toReal_nonneg

theorem invExp_pos {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) : 0 < invExp p := by
  rw [invExp_def, ENNReal.toReal_inv]
  exact inv_pos.mpr (ENNReal.toReal_pos hp0 hpt)

theorem invExp_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : invExp p ≤ 1 := by
  rw [invExp_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp)).trans_eq
    ENNReal.toReal_one

theorem invExp_lt_one {p : ℝ≥0∞} (hp : 1 < p) : invExp p < 1 := by
  rw [invExp_def]
  have hlt : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp
  exact (ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt).trans_eq ENNReal.toReal_one

theorem invExp_antitone_of_pos {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p ≤ q) :
    invExp q ≤ invExp p := by
  rw [invExp_def, invExp_def]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_le_inv.mpr hpq)

theorem invExp_strictAnti_of_pos {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p < q) :
    invExp q < invExp p := by
  rw [invExp_def, invExp_def]
  exact ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_lt_inv.mpr hpq)

theorem invExp_eq_inv_toReal (p : ℝ≥0∞) : invExp p = p.toReal⁻¹ := by
  rw [invExp_def, ENNReal.toReal_inv]

/-! ### 2. Non-Increasing Rearrangement and Norms -/

/-- The non-increasing rearrangement $(x_1^*, \dots, x_n^*)$ of $(|x_1|, \dots, |x_n|)$ for
$x \in \mathbb{R}^n$, indexed by $i \in \mathrm{Fin}\ n$ with $x_0^* \ge x_1^* \ge \dots \ge 0$. -/
def nonIncreasingAbsRearr {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  TauCeti.orderStatistic (Fin.rev i) (fun j ↦ |x j|)

theorem nonIncreasingAbsRearr_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nonIncreasingAbsRearr x i = TauCeti.orderStatistic (Fin.rev i) (fun j ↦ |x j|) := rfl

@[simp]
theorem nonIncreasingAbsRearr_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ nonIncreasingAbsRearr x i := by
  rw [nonIncreasingAbsRearr_def, TauCeti.orderStatistic_def]
  exact abs_nonneg _

theorem nonIncreasingAbsRearr_antitone {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Antitone (nonIncreasingAbsRearr x) := by
  intro i j hij
  rw [nonIncreasingAbsRearr_def, nonIncreasingAbsRearr_def, TauCeti.orderStatistic_def,
    TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort (fun k ↦ |x k|) (Fin.rev_le_rev.mpr hij)

theorem nonIncreasingAbsRearr_zero_eq_sup' {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    nonIncreasingAbsRearr x 0 = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j|) := by
  rw [nonIncreasingAbsRearr_def, Fin.rev_zero, TauCeti.orderStatistic_last]

theorem nonIncreasingAbsRearr_last_eq_inf' {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    nonIncreasingAbsRearr x (Fin.last n) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |x j|) := by
  rw [nonIncreasingAbsRearr_def, Fin.rev_last, TauCeti.orderStatistic_zero]

@[simp]
theorem nonIncreasingAbsRearr_zero_vec {n : ℕ} (i : Fin n) :
    nonIncreasingAbsRearr (0 : EuclideanSpace ℝ (Fin n)) i = 0 := by
  rw [nonIncreasingAbsRearr_def, TauCeti.orderStatistic_def]
  simp

@[simp]
theorem nonIncreasingAbsRearr_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nonIncreasingAbsRearr (-x) i = nonIncreasingAbsRearr x i := by
  simp [nonIncreasingAbsRearr_def]

@[simp]
theorem nonIncreasingAbsRearr_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nonIncreasingAbsRearr (c • x) i = |c| * nonIncreasingAbsRearr x i := by
  rw [nonIncreasingAbsRearr_def, nonIncreasingAbsRearr_def]
  have hcomp : (fun j ↦ |(c • x) j|) = (fun t : ℝ ↦ |c| * t) ∘ (fun j ↦ |x j|) := by
    ext j; simp [abs_mul]
  rw [hcomp]
  exact TauCeti.orderStatistic_comp_of_monotone (fun t : ℝ ↦ |c| * t)
    (fun a b hab ↦ mul_le_mul_of_nonneg_left hab (abs_nonneg c)) (Fin.rev i) (fun j ↦ |x j|)

/-- Permuting coordinates of a vector in `EuclideanSpace ℝ (Fin n)`. -/
def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ x (σ i))
  invFun x := WithLp.toLp 2 (fun i ↦ x (σ.symm i))
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp σ (fun i ↦ ‖x i‖ ^ 2)

@[simp]
theorem permVec_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : permVec σ x i = x (σ i) := rfl

@[simp]
theorem permVec_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (permVec σ).symm x i = x (σ.symm i) := rfl

/-- Sign-flipping coordinates by $\varepsilon \in \{-1, 1\}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def signVecMul {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ ε i * x i)
  invFun x := WithLp.toLp 2 (fun i ↦ ε i * x i)
  left_inv x := by
    ext i
    simp only
    rcases hε i with h | h <;> simp [h]
  right_inv x := by
    ext i
    simp only
    rcases hε i with h | h <;> simp [h]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    rcases hε i with h | h <;> simp [h]

@[simp]
theorem signVecMul_apply {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    signVecMul ε hε x i = ε i * x i := rfl

@[simp]
theorem signVecMul_symm {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (signVecMul ε hε).symm = signVecMul ε hε := rfl

@[simp]
theorem nonIncreasingAbsRearr_permVec {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nonIncreasingAbsRearr (permVec σ x) i = nonIncreasingAbsRearr x i := by
  rw [nonIncreasingAbsRearr_def, nonIncreasingAbsRearr_def]
  exact TauCeti.orderStatistic_comp_perm (Fin.rev i) (fun j ↦ |x j|) σ

@[simp]
theorem nonIncreasingAbsRearr_signVecMul {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nonIncreasingAbsRearr (signVecMul ε hε x) i = nonIncreasingAbsRearr x i := by
  rw [nonIncreasingAbsRearr_def, nonIncreasingAbsRearr_def]
  congr 1
  ext j
  rw [signVecMul_apply, abs_mul]
  rcases hε j with h | h <;> simp [h]

@[fun_prop]
theorem measurable_nonIncreasingAbsRearr {n : ℕ} (i : Fin n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ nonIncreasingAbsRearr x i) := by
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ fun j ↦ |x j|) :=
    Measurable.of_eval fun j ↦
      continuous_abs.measurable.comp (EuclideanSpace.proj j).continuous.measurable
  exact (TauCeti.measurable_orderStatistic (Fin.rev i)).comp h1

theorem continuous_nonIncreasingAbsRearr {n : ℕ} (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ nonIncreasingAbsRearr x i) := by
  let p := (Finset.univ : Finset (Fin n)).powersetCard ((Fin.rev i : ℕ) + 1)
  have hp : p.Nonempty := Finset.powersetCard_nonempty.mpr (by
    simpa using Nat.succ_le_of_lt (Fin.rev i).isLt)
  have hpa : p.attach.Nonempty := by simpa using hp
  have hs : ∀ s : p, s.1.Nonempty := fun s ↦ Finset.card_pos.mp (by
    rw [(Finset.mem_powersetCard.mp s.2).2]; omega)
  have hrepr : (fun y : EuclideanSpace ℝ (Fin n) ↦ nonIncreasingAbsRearr y i) =
      p.attach.inf' hpa fun s y ↦ s.1.sup' (hs s) fun j ↦ |y j| := by
    funext y
    simp only [Finset.inf'_apply, nonIncreasingAbsRearr_def]
    refine eq_of_forall_ge_iff fun t ↦ ?_
    rw [TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le]
    simp only [Finset.inf'_le_iff, Finset.sup'_le_iff]
    constructor
    · intro h
      obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq h
      exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩,
        Finset.mem_univ _, fun j hj ↦ (Finset.mem_filter.mp (hsub hj)).2⟩
    · rintro ⟨s, -, hsle⟩
      rw [← (Finset.mem_powersetCard.mp s.2).2]
      exact Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsle j hj⟩
  rw [hrepr]
  exact Finset.inf'_induction hpa
    (fun s (y : EuclideanSpace ℝ (Fin n)) ↦ s.1.sup' (hs s) fun j ↦ |y j|)
    (p := Continuous) (fun _ hf _ hg ↦ hf.inf hg)
    fun s _ ↦ by
      have hsup : (fun y : EuclideanSpace ℝ (Fin n) ↦ s.1.sup' (hs s) fun j ↦ |y j|) =
          s.1.sup' (hs s) fun j (y : EuclideanSpace ℝ (Fin n)) ↦ |y j| := by
        funext y; simp [Finset.sup'_apply]
      rw [hsup]
      exact Finset.sup'_induction (hs s) (fun j (y : EuclideanSpace ℝ (Fin n)) ↦ |y j|)
        (p := Continuous) (fun _ hf _ hg ↦ hf.sup hg)
        fun j _ ↦ continuous_abs.comp (EuclideanSpace.proj j).continuous

theorem sum_nonIncreasingAbsRearr_map {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (nonIncreasingAbsRearr x i) = ∑ i : Fin n, f |x i| := by
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort (fun j ↦ |x j|))
  have hterm : ∀ i : Fin n, f (nonIncreasingAbsRearr x i) = f |x (τ i)| := fun i ↦ by
    simp [nonIncreasingAbsRearr_def, TauCeti.orderStatistic_def, τ]
  simp_rw [hterm]
  exact Equiv.sum_comp τ (fun j ↦ f |x j|)

theorem sum_nonIncreasingAbsRearr_rpow {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∑ i : Fin n, nonIncreasingAbsRearr x i ^ r = ∑ i : Fin n, |x i| ^ r :=
  sum_nonIncreasingAbsRearr_map x (fun t ↦ t ^ r)

theorem sum_nonIncreasingAbsRearr_eq_sum_abs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, nonIncreasingAbsRearr x i = ∑ i : Fin n, |x i| :=
  sum_nonIncreasingAbsRearr_map x id

/-- The $\ell_\infty^n$ norm $\|x\|_\infty = \max_{1 \le i \le n} |x_i|$ on
`EuclideanSpace ℝ (Fin n)`. -/
def lInfNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖x.ofLp‖

theorem lInfNorm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : lInfNorm x = ‖x.ofLp‖ := rfl

@[simp]
theorem lInfNorm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lInfNorm x :=
  norm_nonneg _

@[simp]
theorem lInfNorm_zero {n : ℕ} : lInfNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [lInfNorm_def]

@[simp]
theorem lInfNorm_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : lInfNorm (-x) = lInfNorm x := by
  simp [lInfNorm_def]

@[simp]
theorem lInfNorm_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lInfNorm (c • x) = |c| * lInfNorm x := by
  simp [lInfNorm_def, norm_smul]

theorem lInfNorm_eq_sup' {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lInfNorm x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) := by
  rw [lInfNorm_def, Pi.norm_def]
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) :=
    le_trans (abs_nonneg (x 0)) (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ 0))
  refine le_antisymm ?_ ?_
  · rw [← NNReal.coe_mk _ hnn, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    change ‖x.ofLp i‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j|)
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hi : ‖x.ofLp i‖₊ ≤ Finset.univ.sup fun j : Fin (n + 1) ↦ ‖x.ofLp j‖₊ :=
      Finset.le_sup (f := fun j : Fin (n + 1) ↦ ‖x.ofLp j‖₊) (Finset.mem_univ i)
    have hcoe := NNReal.coe_le_coe.mpr hi
    change ‖x.ofLp i‖ ≤ _ at hcoe
    rwa [Real.norm_eq_abs] at hcoe

theorem lInfNorm_eq_nonIncreasingAbsRearr_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lInfNorm x = nonIncreasingAbsRearr x 0 := by
  rw [lInfNorm_eq_sup', nonIncreasingAbsRearr_zero_eq_sup']

theorem lInfNorm_permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    lInfNorm (permVec σ x) = lInfNorm x := by
  cases n with
  | zero => simp [Subsingleton.elim x 0]
  | succ m =>
    rw [lInfNorm_eq_nonIncreasingAbsRearr_zero, lInfNorm_eq_nonIncreasingAbsRearr_zero,
      nonIncreasingAbsRearr_permVec]

theorem lInfNorm_signVecMul {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (x : EuclideanSpace ℝ (Fin n)) : lInfNorm (signVecMul ε hε x) = lInfNorm x := by
  cases n with
  | zero => simp [Subsingleton.elim x 0]
  | succ m =>
    rw [lInfNorm_eq_nonIncreasingAbsRearr_zero, lInfNorm_eq_nonIncreasingAbsRearr_zero,
      nonIncreasingAbsRearr_signVecMul]

@[fun_prop]
theorem continuous_lInfNorm {n : ℕ} : Continuous (lInfNorm (n := n)) :=
  continuous_norm.comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

@[fun_prop]
theorem measurable_lInfNorm {n : ℕ} : Measurable (lInfNorm (n := n)) :=
  continuous_lInfNorm.measurable

/-- The $\ell_r^n$ norm $\|x\|_r$ on `EuclideanSpace ℝ (Fin n)` for $r \in [0, \infty]$. -/
def lpNorm {n : ℕ} (r : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if r = ⊤ then lInfNorm x else (∑ i : Fin n, |x i| ^ r.toReal) ^ invExp r

theorem lpNorm_def {n : ℕ} (r : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm r x = if r = ⊤ then lInfNorm x else (∑ i : Fin n, |x i| ^ r.toReal) ^ invExp r := rfl

@[simp]
theorem lpNorm_top {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : lpNorm ⊤ x = lInfNorm x := by
  simp [lpNorm_def]

theorem lpNorm_of_ne_top {n : ℕ} {r : ℝ≥0∞} (hr : r ≠ ⊤) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm r x = (∑ i : Fin n, |x i| ^ r.toReal) ^ invExp r := by
  simp only [lpNorm_def, hr, ↓reduceIte]

@[simp]
theorem lpNorm_nonneg {n : ℕ} (r : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lpNorm r x := by
  by_cases hr : r = ⊤
  · simp [hr]
  · rw [lpNorm_of_ne_top hr]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

theorem lpNorm_eq_sum_nonIncreasingAbsRearr {n : ℕ} {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm r x = (∑ i : Fin n, nonIncreasingAbsRearr x i ^ r.toReal) ^ invExp r := by
  rw [lpNorm_of_ne_top hr, sum_nonIncreasingAbsRearr_rpow]

theorem lpNorm_smul {n : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm r (c • x) = |c| * lpNorm r x := by
  by_cases hr : r = ⊤
  · simp [hr]
  · rw [lpNorm_of_ne_top hr, lpNorm_of_ne_top hr]
    have hrt : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
    have hterm : ∀ i : Fin n, |(c • x) i| ^ r.toReal = |c| ^ r.toReal * |x i| ^ r.toReal :=
      fun i ↦ by simp [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg c), invExp_eq_inv_toReal r,
      mul_inv_cancel₀ hrt.ne', Real.rpow_one]

theorem lpNorm_zero {n : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) :
    lpNorm r (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simpa [zero_smul] using lpNorm_smul hr0 0 (0 : EuclideanSpace ℝ (Fin n))

theorem lpNorm_permVec {n : ℕ} (r : ℝ≥0∞) (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : lpNorm r (permVec σ x) = lpNorm r x := by
  by_cases hr : r = ⊤
  · simp [hr, lInfNorm_permVec]
  · simp [lpNorm_eq_sum_nonIncreasingAbsRearr hr]

theorem lpNorm_signVecMul {n : ℕ} (r : ℝ≥0∞) (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (x : EuclideanSpace ℝ (Fin n)) : lpNorm r (signVecMul ε hε x) = lpNorm r x := by
  by_cases hr : r = ⊤
  · simp [hr, lInfNorm_signVecMul]
  · simp [lpNorm_eq_sum_nonIncreasingAbsRearr hr]

@[fun_prop]
theorem continuous_lpNorm {n : ℕ} (r : ℝ≥0∞) : Continuous (lpNorm (n := n) r) := by
  by_cases hr : r = ⊤
  · subst hr
    rw [show lpNorm (n := n) ⊤ = lInfNorm from funext lpNorm_top]
    exact continuous_lInfNorm
  · have hfn : (lpNorm (n := n) r) =
        fun x ↦ (∑ i : Fin n, |x i| ^ r.toReal) ^ invExp r :=
      funext (lpNorm_of_ne_top hr)
    rw [hfn]
    exact Continuous.rpow_const
      (continuous_finsetSum _ fun i _ ↦
        (continuous_abs.comp (EuclideanSpace.proj i).continuous).rpow_const fun _ ↦
          Or.inr ENNReal.toReal_nonneg)
      fun _ ↦ Or.inr (invExp_nonneg r)

@[fun_prop]
theorem measurable_lpNorm {n : ℕ} (r : ℝ≥0∞) : Measurable (lpNorm (n := n) r) :=
  (continuous_lpNorm r).measurable

theorem lInfNorm_le_lpNorm {n : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : lInfNorm x ≤ lpNorm r x := by
  by_cases hr : r = ⊤
  · simp [hr]
  · rw [lpNorm_of_ne_top hr, lInfNorm_eq_sup']
    have hrt : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
    rw [Finset.sup'_le_iff]
    intro i _
    have hle : |x i| ^ r.toReal ≤ ∑ j : Fin (n + 1), |x j| ^ r.toReal :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    calc |x i| = (|x i| ^ r.toReal) ^ invExp r := by
          rw [← Real.rpow_mul (abs_nonneg _), invExp_eq_inv_toReal r,
            mul_inv_cancel₀ hrt.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle (invExp_nonneg r)

/-- The Lorentz norm $\|x\|_{q,p}$ on `EuclideanSpace ℝ (Fin n)` for $1 \le p \le q \le \infty$. -/
def lorentzNorm {n : ℕ} (q p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if p = ⊤ then
    if h : n = 0 then 0
    else (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩
      fun i ↦ ((i : ℕ) + 1 : ℝ) ^ invExp q * nonIncreasingAbsRearr x i
  else
    (∑ i : Fin n,
      (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
        nonIncreasingAbsRearr x i) ^ p.toReal) ^ invExp p

theorem lorentzNorm_def {n : ℕ} (q p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    lorentzNorm q p x =
      if p = ⊤ then
        if h : n = 0 then 0
        else (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩
          fun i ↦ ((i : ℕ) + 1 : ℝ) ^ invExp q * nonIncreasingAbsRearr x i
      else
        (∑ i : Fin n,
          (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
            nonIncreasingAbsRearr x i) ^ p.toReal) ^ invExp p := rfl

theorem lorentzNorm_of_ne_top {n : ℕ} {q p : ℝ≥0∞} (hp : p ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin n)) :
    lorentzNorm q p x =
      (∑ i : Fin n,
        (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
          nonIncreasingAbsRearr x i) ^ p.toReal) ^ invExp p := by
  simp only [lorentzNorm_def, hp, ↓reduceIte]

@[simp]
theorem lorentzNorm_one {n : ℕ} (q : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    lorentzNorm q 1 x =
      ∑ i : Fin n, ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1) * nonIncreasingAbsRearr x i := by
  rw [lorentzNorm_of_ne_top ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, invExp_one]

@[simp]
theorem lorentzNorm_nonneg {n : ℕ} (q p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lorentzNorm q p x := by
  by_cases hp : p = ⊤
  · simp only [lorentzNorm_def, hp, ↓reduceIte]
    split_ifs with hn
    · exact le_rfl
    · exact le_trans (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (nonIncreasingAbsRearr_nonneg x _))
        (Finset.le_sup' (fun i : Fin n ↦
          ((i : ℕ) + 1 : ℝ) ^ invExp q * nonIncreasingAbsRearr x i)
          (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩))
  · rw [lorentzNorm_of_ne_top hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (nonIncreasingAbsRearr_nonneg x _)) _) _

@[simp]
theorem lorentzNorm_neg {n : ℕ} (q p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    lorentzNorm q p (-x) = lorentzNorm q p x := by
  simp [lorentzNorm_def]

theorem lorentzNorm_smul {n : ℕ} {q p : ℝ≥0∞} (hp0 : p ≠ 0) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lorentzNorm q p (c • x) = |c| * lorentzNorm q p x := by
  by_cases hp : p = ⊤
  · simp only [lorentzNorm_def, hp, ↓reduceIte]
    split_ifs with hn
    · simp
    · by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, abs_zero, zero_mul]
        have heq : ∀ i : Fin n, ((i : ℕ) + 1 : ℝ) ^ invExp q *
            nonIncreasingAbsRearr (0 : EuclideanSpace ℝ (Fin n)) i = 0 := by
          intro i; simp
        simp_rw [heq]
        exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
          (Finset.le_sup' (fun _ : Fin n ↦ (0 : ℝ)) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩))
      · have hca : 0 < |c| := abs_pos.mpr hc
        simp only [nonIncreasingAbsRearr_smul]
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin n ↦
            ((j : ℕ) + 1 : ℝ) ^ invExp q * nonIncreasingAbsRearr x j) (Finset.mem_univ i))
            hca.le
        · rw [← le_div_iff₀' hca]
          refine Finset.sup'_le _ _ fun i _ ↦ ?_
          rw [le_div_iff₀' hca, ← mul_left_comm]
          exact Finset.le_sup' (fun j : Fin n ↦
            ((j : ℕ) + 1 : ℝ) ^ invExp q * (|c| * nonIncreasingAbsRearr x j))
            (Finset.mem_univ i)
  · rw [lorentzNorm_of_ne_top hp, lorentzNorm_of_ne_top hp]
    have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hterm : ∀ i : Fin n,
        (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
          nonIncreasingAbsRearr (c • x) i) ^ p.toReal =
        |c| ^ p.toReal *
          (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
            nonIncreasingAbsRearr x i) ^ p.toReal := fun i ↦ by
      rw [nonIncreasingAbsRearr_smul, mul_left_comm, Real.mul_rpow (abs_nonneg c)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (nonIncreasingAbsRearr_nonneg x i))]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (nonIncreasingAbsRearr_nonneg x _)) _),
      ← Real.rpow_mul (abs_nonneg c), invExp_eq_inv_toReal p,
      mul_inv_cancel₀ hpt.ne', Real.rpow_one]

@[simp]
theorem lorentzNorm_zero {n : ℕ} {q p : ℝ≥0∞} (hp0 : p ≠ 0) :
    lorentzNorm q p (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simpa [zero_smul] using lorentzNorm_smul hp0 0 (0 : EuclideanSpace ℝ (Fin n))

@[simp]
theorem lorentzNorm_permVec {n : ℕ} (q p : ℝ≥0∞) (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : lorentzNorm q p (permVec σ x) = lorentzNorm q p x := by
  simp [lorentzNorm_def]

@[simp]
theorem lorentzNorm_signVecMul {n : ℕ} (q p : ℝ≥0∞) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : EuclideanSpace ℝ (Fin n)) :
    lorentzNorm q p (signVecMul ε hε x) = lorentzNorm q p x := by
  simp [lorentzNorm_def]

@[fun_prop]
theorem continuous_lorentzNorm {n : ℕ} (q p : ℝ≥0∞) : Continuous (lorentzNorm (n := n) q p) := by
  by_cases hp : p = ⊤
  · cases n with
    | zero => exact continuous_of_discreteTopology
    | succ m =>
      have hfn : (lorentzNorm (n := m + 1) q p) =
          Finset.univ.sup' Finset.univ_nonempty
            fun (i : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))) ↦
              ((i : ℕ) + 1 : ℝ) ^ invExp q * nonIncreasingAbsRearr x i := by
        funext x
        simp only [lorentzNorm_def, hp, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, Finset.sup'_apply]
      rw [hfn]
      exact Finset.sup'_induction Finset.univ_nonempty
        (fun (i : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))) ↦
          ((i : ℕ) + 1 : ℝ) ^ invExp q * nonIncreasingAbsRearr x i)
        (p := Continuous) (fun _ hf _ hg ↦ hf.sup hg)
        fun i _ ↦ continuous_const.mul (continuous_nonIncreasingAbsRearr i)
  · have hfn : (lorentzNorm (n := n) q p) = fun x ↦
        (∑ i : Fin n, (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
          nonIncreasingAbsRearr x i) ^ p.toReal) ^ invExp p :=
      funext (lorentzNorm_of_ne_top hp)
    rw [hfn]
    exact Continuous.rpow_const
      (continuous_finsetSum _ fun i _ ↦
        (continuous_const.mul (continuous_nonIncreasingAbsRearr i)).rpow_const fun _ ↦
          Or.inr ENNReal.toReal_nonneg)
      fun _ ↦ Or.inr (invExp_nonneg p)

@[fun_prop]
theorem measurable_lorentzNorm {n : ℕ} (q p : ℝ≥0∞) : Measurable (lorentzNorm (n := n) q p) :=
  (continuous_lorentzNorm q p).measurable

theorem lorentzNorm_self_eq_lpNorm {n : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) : lorentzNorm p p x = lpNorm p x := by
  by_cases hpt : p = ⊤
  · subst hpt
    simp only [lorentzNorm_def, ↓reduceIte, lpNorm_top]
    cases n with
    | zero => simp [Subsingleton.elim x 0]
    | succ m =>
      rw [lInfNorm_eq_nonIncreasingAbsRearr_zero]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        invExp_top, Real.rpow_zero, one_mul]
      exact le_antisymm
        (Finset.sup'_le _ _ fun i _ ↦ nonIncreasingAbsRearr_antitone x (Fin.zero_le i))
        (Finset.le_sup' (fun i : Fin (m + 1) ↦ nonIncreasingAbsRearr x i) (Finset.mem_univ 0))
  · rw [lorentzNorm_of_ne_top hpt, lpNorm_eq_sum_nonIncreasingAbsRearr hpt]
    simp [sub_self, Real.rpow_zero, one_mul]

/-- The $\ell_\infty$ bound by the Lorentz $(q,p)$ norm for $p \ne 0$:
$\|x\|_\infty \le \|x\|_{q,p}$. -/
theorem lInfNorm_le_lorentzNorm {n : ℕ} {q p : ℝ≥0∞} (hp0 : p ≠ 0)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : lInfNorm x ≤ lorentzNorm q p x := by
  rw [lInfNorm_eq_nonIncreasingAbsRearr_zero]
  by_cases hpt : p = ⊤
  · simp only [lorentzNorm_def, hpt, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte]
    have h0 := Finset.le_sup' (fun i : Fin (n + 1) ↦
      ((i : ℕ) + 1 : ℝ) ^ invExp q * nonIncreasingAbsRearr x i) (Finset.mem_univ (0 : Fin (n + 1)))
    simpa only [Fin.val_zero, Nat.cast_zero, zero_add, Real.one_rpow, one_mul] using h0
  · rw [lorentzNorm_of_ne_top hpt]
    have hpt_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have h0 : nonIncreasingAbsRearr x 0 ^ p.toReal ≤ ∑ i : Fin (n + 1),
        (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
          nonIncreasingAbsRearr x i) ^ p.toReal := by
      have hterm := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦
          (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
            nonIncreasingAbsRearr x i) ^ p.toReal)
        (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (nonIncreasingAbsRearr_nonneg x i)) _) (Finset.mem_univ (0 : Fin (n + 1)))
      simpa using hterm
    calc nonIncreasingAbsRearr x 0
        = (nonIncreasingAbsRearr x 0 ^ p.toReal) ^ invExp p := by
          rw [← Real.rpow_mul (nonIncreasingAbsRearr_nonneg x 0), invExp_eq_inv_toReal p,
            mul_inv_cancel₀ hpt_pos.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (nonIncreasingAbsRearr_nonneg x 0) _) h0
          (invExp_nonneg p)

/-- Hardy--Littlewood rearrangement upper bound for decreasing positive weights:
for antitone $w : \mathrm{Fin}\ n \to \mathbb{R}_{\ge 0}$, any permutation $\sigma$ and
bounded signs $|\varepsilon_i| \le 1$,
$\sum_i w_i \varepsilon_i x_{\sigma(i)} \le \sum_i w_i x_i^*$. -/
private lemma sum_antitone_mul_le_rearr {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w)
    (hw_nn : ∀ i, 0 ≤ w i) (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ) (hε : ∀ i, |ε i| ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, w i * (ε i * x (σ i)) ≤ ∑ i : Fin n, w i * nonIncreasingAbsRearr x i := by
  have h1 : ∑ i : Fin n, w i * (ε i * x (σ i)) ≤ ∑ i : Fin n, w i * |x (σ i)| := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i)
    calc ε i * x (σ i) ≤ |ε i * x (σ i)| := le_abs_self _
      _ = |ε i| * |x (σ i)| := abs_mul _ _
      _ ≤ 1 * |x (σ i)| := mul_le_mul_of_nonneg_right (hε i) (abs_nonneg _)
      _ = |x (σ i)| := one_mul _
  refine h1.trans ?_
  let a : Fin n → ℝ := fun i ↦ nonIncreasingAbsRearr x i
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort (fun j ↦ |x j|))
  have ha_eq : ∀ i : Fin n, |x (τ i)| = a i := fun i ↦ by
    simp [a, nonIncreasingAbsRearr_def, TauCeti.orderStatistic_def, τ]
  let ρ : Equiv.Perm (Fin n) := σ.trans τ.symm
  have hσ_eq : ∀ i : Fin n, |x (σ i)| = a (ρ i) := fun i ↦ by
    rw [← ha_eq (ρ i)]; simp [ρ]
  simp_rw [hσ_eq]
  cases n with
  | zero => simp
  | succ m =>
    let dw : Fin (m + 1) → ℝ := fun k ↦
      if h : k.1 < m then w k - w ⟨k.1 + 1, by omega⟩ else w k
    have hdw_nn : ∀ k, 0 ≤ dw k := fun k ↦ by
      dsimp only [dw]
      split_ifs with h
      · exact sub_nonneg.mpr (hw (Fin.mk_le_mk.mpr (Nat.le_succ _)))
      · exact hw_nn k
    have hw_sum : ∀ i : Fin (m + 1),
        w i = ∑ k : Fin (m + 1), if i ≤ k then dw k else 0 := fun i ↦ by
      have hdown : ∀ d : ℕ, ∀ j : Fin (m + 1), m - j.1 = d →
          w j = ∑ k : Fin (m + 1), if j ≤ k then dw k else 0 := fun d ↦ by
        induction d with
        | zero =>
          intro j hj
          have hjm : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          subst hjm
          have hsingle : (∑ k : Fin (m + 1), if Fin.last m ≤ k then dw k else 0) =
              dw (Fin.last m) := by
            rw [Finset.sum_eq_single (Fin.last m)]
            · simp
            · intro k _ hk
              rw [ite_eq_right]
              intro hle
              exact False.elim (hk (le_antisymm (Fin.le_last k) hle))
            · simp
          rw [hsingle]
          simp [dw]
        | succ d ih =>
          intro j hj
          have hlt : j.1 < m := by omega
          let j' : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
          have hj' : m - j'.1 = d := by simp [j']; omega
          have hpoint : ∀ k : Fin (m + 1),
              (if j ≤ k then dw k else 0) =
                (if k = j then dw j else 0) + (if j' ≤ k then dw k else 0) := fun k ↦ by
            by_cases hkj : k = j
            · subst hkj
              have hnot : ¬ j' ≤ k := by simp [Fin.le_def, j']
              simp [hnot]
            · by_cases hjk : j ≤ k
              · have hj'k : j' ≤ k := by
                  rw [Fin.le_def] at hjk ⊢
                  have hne : j.1 ≠ k.1 := fun he ↦ hkj (Fin.ext he.symm)
                  simp only [j']; omega
                simp [hkj, hjk, hj'k]
              · have hj'k : ¬ j' ≤ k := fun h ↦ hjk ((Fin.le_def.mpr (by
                  have := Fin.le_def.mp h; simp only [j'] at this; omega)))
                simp [hkj, hjk, hj'k]
          simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [← ih j' hj']
          simp [dw, hlt, j']
      exact hdown (m - i.1) i rfl
    have hswap (f : Fin (m + 1) → ℝ) :
        ∑ i : Fin (m + 1), w i * f i =
          ∑ k : Fin (m + 1), dw k * ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ k),
            f i := by
      simp_rw [hw_sum, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hswap (fun i ↦ a (ρ i)), hswap a]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hdw_nn k)
    let S := Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≤ k)
    have hcard_eq : (S.image ρ).card = S.card := Finset.card_image_of_injective S ρ.injective
    have himg : ∑ i ∈ S, a (ρ i) = ∑ j ∈ S.image ρ, a j :=
      (Finset.sum_image (fun i _ j _ h ↦ ρ.injective h)).symm
    rw [himg]
    have hs1 : ∑ j ∈ S.image ρ, a j =
        ∑ j ∈ S.image ρ ∩ S, a j + ∑ j ∈ S.image ρ \ S, a j := by
      rw [← Finset.sum_union (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right)]
      congr 1; ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hs2 : ∑ i ∈ S, a i = ∑ i ∈ S.image ρ ∩ S, a i + ∑ i ∈ S \ S.image ρ, a i := by
      rw [← Finset.sum_union (disjoint_sdiff_self_right.mono_left Finset.inter_subset_left)]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hs1, hs2]
    refine add_le_add le_rfl ?_
    have hcard_diff : (S.image ρ \ S).card = (S \ S.image ρ).card := by
      have h1 := Finset.card_sdiff_add_card_inter (S.image ρ) S
      have h2 := Finset.card_sdiff_add_card_inter S (S.image ρ)
      rw [hcard_eq] at h1
      rw [Finset.inter_comm S (S.image ρ)] at h2
      omega
    calc ∑ j ∈ S.image ρ \ S, a j
        ≤ ∑ _j ∈ S.image ρ \ S, a k := Finset.sum_le_sum fun j hj ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le, S]
            at hj
          exact nonIncreasingAbsRearr_antitone x hj.2.le
      _ = (S.image ρ \ S).card • a k := Finset.sum_const _
      _ = (S \ S.image ρ).card • a k := by rw [hcard_diff]
      _ = ∑ _i ∈ S \ S.image ρ, a k := (Finset.sum_const _).symm
      _ ≤ ∑ i ∈ S \ S.image ρ, a i := Finset.sum_le_sum fun i hi ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
          exact nonIncreasingAbsRearr_antitone x hi.1

/-- Variational characterization of `lorentzNorm q 1` for $1 \le q \le \infty$:
$\|x\|_{q,1} \le R \iff \forall \sigma, \varepsilon,
\sum_i i^{1/q-1} \varepsilon_i x_{\sigma(i)} \le R$. -/
theorem lorentzNorm_one_le_iff {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    lorentzNorm q 1 x ≤ R ↔
      ∀ (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
        ∑ i : Fin n, ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1) * (ε i * x (σ i)) ≤ R := by
  let w : Fin n → ℝ := fun i ↦ ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1)
  have hw : Antitone w := fun i j hij ↦ by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hij) ?_
    linarith [invExp_le_one hq]
  have hw_nn : ∀ i, 0 ≤ w i := fun _ ↦ Real.rpow_nonneg (by positivity) _
  constructor
  · intro hx σ ε hε
    have hle := sum_antitone_mul_le_rearr hw hw_nn σ ε
      (fun i ↦ by rcases hε i with h | h <;> simp [h]) x
    rw [← lorentzNorm_one q x] at hle
    exact hle.trans hx
  · intro hall
    let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort (fun j ↦ |x j|))
    let ε : Fin n → ℝ := fun i ↦ if 0 ≤ x (τ i) then 1 else -1
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by
      dsimp only [ε]; split_ifs <;> simp
    have hmax := hall τ ε hε
    have heq : ∑ i : Fin n, w i * (ε i * x (τ i)) = lorentzNorm q 1 x := by
      rw [lorentzNorm_one]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm1 : ε i * x (τ i) = |x (τ i)| := by
        dsimp only [ε]; split_ifs with hx
        · rw [one_mul, abs_of_nonneg hx]
        · rw [neg_one_mul, abs_of_neg (not_le.mp hx)]
      have hterm2 : |x (τ i)| = nonIncreasingAbsRearr x i := by
        simp [nonIncreasingAbsRearr_def, TauCeti.orderStatistic_def, τ]
      rw [hterm1, hterm2]
    exact heq ▸ hmax

theorem lorentzNorm_one_add_le {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x y : EuclideanSpace ℝ (Fin n)) :
    lorentzNorm q 1 (x + y) ≤ lorentzNorm q 1 x + lorentzNorm q 1 y := by
  rw [lorentzNorm_one_le_iff hq]
  intro σ ε hε
  have hsplit : ∑ i : Fin n, ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1) * (ε i * (x + y) (σ i)) =
      (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1) * (ε i * x (σ i))) +
      (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1) * (ε i * y (σ i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_add]
  rw [hsplit]
  exact add_le_add ((lorentzNorm_one_le_iff hq x _).mp le_rfl σ ε hε)
    ((lorentzNorm_one_le_iff hq y _).mp le_rfl σ ε hε)

end Papers.arxiv_2303_04728
