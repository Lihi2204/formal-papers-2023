module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, Amir Yehudayoff, "The
   discrepancy of greater-than", arXiv:2309.08703 (v1), https://arxiv.org/abs/2309.08703.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Definitions for the Discrepancy of the Greater-Than Matrix

This module defines the $n \times n$ greater-than matrices (both the Hankel-type and Toeplitz-type
orientations), the discrepancy of a real matrix with respect to a probability distribution on
$[n] \times [n]$ over $\ell_\infty$-unit complex vectors, the unconditional matrix discrepancy, and
the boolean-vector discrepancy comparison.

## Main declarations

- `greaterThanHankel`: the $n \times n$ signed greater-than matrix $G_{j,k} = 2_{j+k \leq n} - 1$.
- `greaterThanToeplitz`: the Toeplitz orientation $G^{\mathrm{toep}}_{j,k} = 2_{j \geq k} - 1$.
- `IsUnitLInf`: predicate asserting $\|x\|_\infty = 1$ for $x \in \mathbb{C}^n$.
- `matrixDiscrepancyWrt`: discrepancy $\mathrm{disc}_\mu(M)$ with respect to a distribution $\mu$.
- `matrixDiscrepancy`: unconditional matrix discrepancy
  $\mathrm{disc}(M) = \inf_\mu \mathrm{disc}_\mu(M)$.
- `booleanMatrixDiscrepancyWrt`, `booleanMatrixDiscrepancy`: boolean $\{-1, 1\}^n$ discrepancy.
- `matrixDiscrepancy_greaterThanToeplitz_eq`: exact equality
  $\mathrm{disc}(G^{\mathrm{toep}}_n) = \mathrm{disc}(G_n)$.

## Source correspondence

- `greaterThanHankel`: Definition of $G_n$ (`greater_than_discrepancy_2.tex`, lines 118--122).
- `greaterThanToeplitz`: Toeplitz form of $G_n$ (`greater_than_discrepancy_2.tex`, line 409).
- `matrixDiscrepancyWrt`, `matrixDiscrepancy`: Definition of $\mathrm{disc}_\mu(M)$ and
  $\mathrm{disc}(M)$ (`greater_than_discrepancy_2.tex`, lines 136--149).
- `booleanMatrixDiscrepancy`: Remark on boolean vs. complex discrepancy
  (`greater_than_discrepancy_2.tex`, lines 152--157).
-/

public section

namespace Papers.arxiv_2309_08703

open scoped BigOperators Matrix

/-- The $n \times n$ Hankel-oriented signed greater-than matrix $G_n$, indexed by `Fin n`
(representing $1$-indexed $j, k \in \{1, \dots, n\}$), with $(j, k)$-entry $2_{j+k \leq n} - 1$. -/
def greaterThanHankel (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ if j.1 + k.1 + 2 ≤ n then 1 else -1

theorem greaterThanHankel_def (n : ℕ) :
    greaterThanHankel n = Matrix.of fun j k ↦ if j.1 + k.1 + 2 ≤ n then 1 else -1 := by
  rfl

@[simp]
theorem greaterThanHankel_apply (n : ℕ) (j k : Fin n) :
    greaterThanHankel n j k = if j.1 + k.1 + 2 ≤ n then 1 else -1 := by
  rfl

theorem greaterThanHankel_symm (n : ℕ) (j k : Fin n) :
    greaterThanHankel n j k = greaterThanHankel n k j := by
  simp only [greaterThanHankel_apply]
  have h : j.1 + k.1 + 2 = k.1 + j.1 + 2 := by omega
  rw [h]

/-- The $n \times n$ Toeplitz-oriented signed greater-than matrix $G^{\mathrm{toep}}_n$, with
$(j, k)$-entry $2_{j \geq k} - 1$. -/
def greaterThanToeplitz (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ if k.1 ≤ j.1 then 1 else -1

theorem greaterThanToeplitz_def (n : ℕ) :
    greaterThanToeplitz n = Matrix.of fun j k ↦ if k.1 ≤ j.1 then 1 else -1 := by
  rfl

@[simp]
theorem greaterThanToeplitz_apply (n : ℕ) (j k : Fin n) :
    greaterThanToeplitz n j k = if k.1 ≤ j.1 then 1 else -1 := by
  rfl

/-- Reversing the first index and transposing negates `greaterThanToeplitz` into
`greaterThanHankel`. -/
theorem greaterThanHankel_rev_eq_neg_greaterThanToeplitz (n : ℕ) (j k : Fin n) :
    greaterThanHankel n (Fin.rev k) j = -greaterThanToeplitz n j k := by
  simp only [greaterThanHankel_apply, greaterThanToeplitz_apply]
  have hk : k.1 < n := k.2
  have hrev : (Fin.rev k).1 = n - (k.1 + 1) := Fin.val_rev k
  rw [hrev]
  split_ifs with h1 h2 h3
  · have h2' : k.1 ≤ j.1 := h2
    omega
  · norm_num
  · rfl
  · have h3' : ¬(k.1 ≤ j.1) := h3
    omega

/-- Predicate asserting that $x \in \mathbb{C}^n$ has $\ell_\infty$-norm equal to $1$. -/
def IsUnitLInf {n : ℕ} (x : Fin n → ℂ) : Prop :=
  (∀ i, ‖x i‖ ≤ 1) ∧ ∃ i, ‖x i‖ = 1

@[simp]
theorem isUnitLInf_iff {n : ℕ} (x : Fin n → ℂ) :
    IsUnitLInf x ↔ (∀ i, ‖x i‖ ≤ 1) ∧ ∃ i, ‖x i‖ = 1 :=
  Iff.rfl

theorem isUnitLInf_one (n : ℕ) [NeZero n] : IsUnitLInf (fun _ : Fin n ↦ (1 : ℂ)) :=
  ⟨fun _ ↦ by simp, ⟨0, by simp⟩⟩

theorem IsUnitLInf.norm_le_one {n : ℕ} {x : Fin n → ℂ} (hx : IsUnitLInf x) (i : Fin n) :
    ‖x i‖ ≤ 1 :=
  hx.1 i

theorem IsUnitLInf.sum_norm_sq_le {n : ℕ} {x : Fin n → ℂ} (hx : IsUnitLInf x) :
    ∑ i : Fin n, ‖x i‖ ^ 2 ≤ (n : ℝ) := by
  calc
    ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hx.1 i
      nlinarith [norm_nonneg (x i)]
    _ = (n : ℝ) := by simp

/-- The weighted bilinear form $\sum_{j,k} M_{j,k} \mu_{j,k} x_j y_k$ for a real matrix $M$ and
probability distribution $\mu$ on `Fin n × Fin n`. -/
def bilinearForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : PMF (Fin n × Fin n))
    (x y : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, (M j k : ℂ) * ((μ (j, k)).toReal : ℂ) * x j * y k

theorem bilinearForm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : PMF (Fin n × Fin n))
    (x y : Fin n → ℂ) :
    bilinearForm M μ x y =
      ∑ j : Fin n, ∑ k : Fin n, (M j k : ℂ) * ((μ (j, k)).toReal : ℂ) * x j * y k := by
  rfl

@[simp]
theorem bilinearForm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : PMF (Fin n × Fin n))
    (x y : Fin n → ℂ) :
    bilinearForm M μ x y =
      ∑ j : Fin n, ∑ k : Fin n, (M j k : ℂ) * ((μ (j, k)).toReal : ℂ) * x j * y k := by
  rfl

/-- The discrepancy $\mathrm{disc}_\mu(M)$ of a real $n \times n$ matrix $M$ with respect to a
probability distribution $\mu$ on $[n] \times [n]$. -/
noncomputable def matrixDiscrepancyWrt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) : ℝ :=
  sSup { r : ℝ | ∃ x y : Fin n → ℂ, IsUnitLInf x ∧ IsUnitLInf y ∧ r = ‖bilinearForm M μ x y‖ }

theorem matrixDiscrepancyWrt_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) :
    matrixDiscrepancyWrt M μ =
      sSup { r : ℝ | ∃ x y : Fin n → ℂ, IsUnitLInf x ∧ IsUnitLInf y ∧
        r = ‖bilinearForm M μ x y‖ } := by
  rfl

theorem norm_bilinearForm_le_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : PMF (Fin n × Fin n))
    {x y : Fin n → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖bilinearForm M μ x y‖ ≤ ∑ j : Fin n, ∑ k : Fin n, |M j k| * (μ (j, k)).toReal := by
  rw [bilinearForm_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hμ : 0 ≤ (μ (j, k)).toReal := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hμ]
  have h1 : ‖x j‖ * ‖y k‖ ≤ 1 := by
    nlinarith [hx j, hy k, norm_nonneg (x j), norm_nonneg (y k)]
  calc
    |M j k| * (μ (j, k)).toReal * ‖x j‖ * ‖y k‖ =
        (|M j k| * (μ (j, k)).toReal) * (‖x j‖ * ‖y k‖) := by ring
    _ ≤ (|M j k| * (μ (j, k)).toReal) * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) hμ)
    _ = |M j k| * (μ (j, k)).toReal := mul_one _

theorem matrixDiscrepancyWrt_bddAbove {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) :
    BddAbove { r : ℝ | ∃ x y : Fin n → ℂ, IsUnitLInf x ∧ IsUnitLInf y ∧
      r = ‖bilinearForm M μ x y‖ } := by
  refine ⟨∑ j : Fin n, ∑ k : Fin n, |M j k| * (μ (j, k)).toReal, ?_⟩
  rintro r ⟨x, y, hx, hy, rfl⟩
  exact norm_bilinearForm_le_sum M μ hx.1 hy.1

theorem norm_bilinearForm_le_matrixDiscrepancyWrt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) {x y : Fin n → ℂ} (hx : IsUnitLInf x) (hy : IsUnitLInf y) :
    ‖bilinearForm M μ x y‖ ≤ matrixDiscrepancyWrt M μ :=
  le_csSup (matrixDiscrepancyWrt_bddAbove M μ) ⟨x, y, hx, hy, rfl⟩

theorem matrixDiscrepancyWrt_nonneg {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) :
    0 ≤ matrixDiscrepancyWrt M μ :=
  (norm_nonneg _).trans
    (norm_bilinearForm_le_matrixDiscrepancyWrt M μ (isUnitLInf_one n) (isUnitLInf_one n))

/-- Any vectors with $\ell_\infty$-norm at most $1$ have bilinear form norm bounded by
$\mathrm{disc}_\mu(M)$ whenever $n \geq 1$. -/
theorem norm_bilinearForm_le_matrixDiscrepancyWrt_of_le_one {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) (μ : PMF (Fin n × Fin n)) {x y : Fin n → ℂ}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖bilinearForm M μ x y‖ ≤ matrixDiscrepancyWrt M μ := by
  have hex_max : ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ∃ z' : Fin n → ℂ, IsUnitLInf z' ∧ ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ i, z i = (c : ℂ) * z' i := by
    intro z hz
    by_cases h0 : ∀ i, ‖z i‖ = 0
    · refine ⟨fun _ ↦ 1, isUnitLInf_one n, 0, le_rfl, zero_le_one, fun i ↦ ?_⟩
      have hzi : z i = 0 := norm_eq_zero.mp (h0 i)
      simp [hzi]
    · push Not at h0
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
      let c := Finset.sup' Finset.univ hne (fun i ↦ ‖z i‖)
      have hc_pos : 0 < c := by
        obtain ⟨i₀, hi₀⟩ := h0
        have hpos : 0 < ‖z i₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi₀)
        exact lt_of_lt_of_le hpos (Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_univ i₀))
      have hc_le : c ≤ 1 := Finset.sup'_le hne _ fun i _ ↦ hz i
      obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ ‖z i‖)
      refine ⟨fun i ↦ ((c⁻¹ : ℝ) : ℂ) * z i, ⟨fun i ↦ ?_, ⟨i_max, ?_⟩⟩, c, hc_pos.le, hc_le,
        fun i ↦ ?_⟩
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
        rw [inv_mul_le_iff₀ hc_pos, mul_one]
        exact Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_univ i)
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
        rw [← hi_max, inv_mul_cancel₀ hc_pos.ne']
      · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one,
          one_mul]
  obtain ⟨x', hx', cx, hcx0, hcx1, hxeq⟩ := hex_max x hx
  obtain ⟨y', hy', cy, hcy0, hcy1, hyeq⟩ := hex_max y hy
  have hbil : bilinearForm M μ x y = ((cx * cy : ℝ) : ℂ) * bilinearForm M μ x' y' := by
    simp only [bilinearForm_apply, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hxeq j, hyeq k]
    ring
  rw [hbil, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcx0 hcy0)]
  have hprod : cx * cy ≤ 1 := by nlinarith
  calc
    cx * cy * ‖bilinearForm M μ x' y'‖ ≤ 1 * ‖bilinearForm M μ x' y'‖ :=
      mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    _ = ‖bilinearForm M μ x' y'‖ := one_mul _
    _ ≤ matrixDiscrepancyWrt M μ := norm_bilinearForm_le_matrixDiscrepancyWrt M μ hx' hy'

@[simp]
theorem matrixDiscrepancyWrt_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) :
    matrixDiscrepancyWrt (-M) μ = matrixDiscrepancyWrt M μ := by
  simp only [matrixDiscrepancyWrt_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, bilinearForm_apply, Matrix.neg_apply, Complex.ofReal_neg]
  refine exists₂_congr fun x y ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsum :
      (∑ j : Fin n, ∑ k : Fin n, -(M j k : ℂ) * ((μ (j, k)).toReal : ℂ) * x j * y k) =
        -(∑ j : Fin n, ∑ k : Fin n, (M j k : ℂ) * ((μ (j, k)).toReal : ℂ) * x j * y k) := by
    simp only [neg_mul, Finset.sum_neg_distrib]
  rw [hsum, norm_neg]

private lemma pmf_map_equiv_apply {α β : Type*} (e : α ≃ β) (μ : PMF α) (a : α) :
    (μ.map e) (e a) = μ a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    have hne : e a ≠ e b := fun h ↦ hb (e.injective h).symm
    simp [hne]

/-- Permuting rows and columns by equivalences $e_1, e_2$ preserves `matrixDiscrepancyWrt`
when $\mu$ is pushed forward accordingly. -/
theorem matrixDiscrepancyWrt_reindex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (e₁ e₂ : Fin n ≃ Fin n) (μ : PMF (Fin n × Fin n)) :
    matrixDiscrepancyWrt (Matrix.of fun j k ↦ M (e₁ j) (e₂ k)) μ =
      matrixDiscrepancyWrt M (μ.map (e₁.prodCongr e₂)) := by
  simp only [matrixDiscrepancyWrt_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨x ∘ e₁.symm, y ∘ e₂.symm, ?_, ?_, ?_⟩
    · exact ⟨fun i ↦ hx.1 (e₁.symm i), let ⟨i, hi⟩ := hx.2; ⟨e₁ i, by simp [hi]⟩⟩
    · exact ⟨fun i ↦ hy.1 (e₂.symm i), let ⟨i, hi⟩ := hy.2; ⟨e₂ i, by simp [hi]⟩⟩
    · congr 1
      simp only [bilinearForm_apply, Matrix.of_apply, Function.comp_apply]
      calc
        (∑ j : Fin n, ∑ k : Fin n,
            (M (e₁ j) (e₂ k) : ℂ) * ((μ (j, k)).toReal : ℂ) * x j * y k) =
            ∑ j : Fin n, ∑ k : Fin n,
              (M (e₁ j) (e₂ k) : ℂ) * (((μ.map (e₁.prodCongr e₂)) (e₁ j, e₂ k)).toReal : ℂ) *
                x (e₁.symm (e₁ j)) * y (e₂.symm (e₂ k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hmap : (μ.map (e₁.prodCongr e₂)) (e₁ j, e₂ k) = μ (j, k) :=
            pmf_map_equiv_apply (e₁.prodCongr e₂) μ (j, k)
          rw [hmap, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        _ = ∑ j : Fin n, ∑ k : Fin n,
              (M j k : ℂ) * (((μ.map (e₁.prodCongr e₂)) (j, k)).toReal : ℂ) *
                x (e₁.symm j) * y (e₂.symm k) := by
          calc
            (∑ j : Fin n, ∑ k : Fin n,
                (M (e₁ j) (e₂ k) : ℂ) * (((μ.map (e₁.prodCongr e₂)) (e₁ j, e₂ k)).toReal : ℂ) *
                  x (e₁.symm (e₁ j)) * y (e₂.symm (e₂ k))) =
                ∑ j : Fin n, ∑ k : Fin n,
                  (M (e₁ j) k : ℂ) * (((μ.map (e₁.prodCongr e₂)) (e₁ j, k)).toReal : ℂ) *
                    x (e₁.symm (e₁ j)) * y (e₂.symm k) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact e₂.sum_comp fun k ↦
                (M (e₁ j) k : ℂ) * (((μ.map (e₁.prodCongr e₂)) (e₁ j, k)).toReal : ℂ) *
                  x (e₁.symm (e₁ j)) * y (e₂.symm k)
            _ = ∑ j : Fin n, ∑ k : Fin n,
                  (M j k : ℂ) * (((μ.map (e₁.prodCongr e₂)) (j, k)).toReal : ℂ) *
                    x (e₁.symm j) * y (e₂.symm k) :=
              e₁.sum_comp fun j ↦ ∑ k : Fin n,
                (M j k : ℂ) * (((μ.map (e₁.prodCongr e₂)) (j, k)).toReal : ℂ) *
                  x (e₁.symm j) * y (e₂.symm k)
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨x ∘ e₁, y ∘ e₂, ?_, ?_, ?_⟩
    · exact ⟨fun i ↦ hx.1 (e₁ i), let ⟨i, hi⟩ := hx.2; ⟨e₁.symm i, by simp [hi]⟩⟩
    · exact ⟨fun i ↦ hy.1 (e₂ i), let ⟨i, hi⟩ := hy.2; ⟨e₂.symm i, by simp [hi]⟩⟩
    · congr 1
      simp only [bilinearForm_apply, Matrix.of_apply, Function.comp_apply]
      calc
        (∑ j : Fin n, ∑ k : Fin n,
            (M j k : ℂ) * (((μ.map (e₁.prodCongr e₂)) (j, k)).toReal : ℂ) * x j * y k) =
            ∑ j : Fin n, ∑ k : Fin n,
              (M (e₁ j) k : ℂ) * (((μ.map (e₁.prodCongr e₂)) (e₁ j, k)).toReal : ℂ) *
                x (e₁ j) * y k :=
          (e₁.sum_comp fun j ↦ ∑ k : Fin n,
            (M j k : ℂ) * (((μ.map (e₁.prodCongr e₂)) (j, k)).toReal : ℂ) * x j * y k).symm
        _ = ∑ j : Fin n, ∑ k : Fin n,
              (M (e₁ j) (e₂ k) : ℂ) * (((μ.map (e₁.prodCongr e₂)) (e₁ j, e₂ k)).toReal : ℂ) *
                x (e₁ j) * y (e₂ k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact (e₂.sum_comp fun k ↦
            (M (e₁ j) k : ℂ) * (((μ.map (e₁.prodCongr e₂)) (e₁ j, k)).toReal : ℂ) *
              x (e₁ j) * y k).symm
        _ = ∑ j : Fin n, ∑ k : Fin n,
              (M (e₁ j) (e₂ k) : ℂ) * ((μ (j, k)).toReal : ℂ) * x (e₁ j) * y (e₂ k) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hmap : (μ.map (e₁.prodCongr e₂)) (e₁ j, e₂ k) = μ (j, k) :=
            pmf_map_equiv_apply (e₁.prodCongr e₂) μ (j, k)
          rw [hmap]

/-- The discrepancy $\mathrm{disc}(M) = \inf_\mu \mathrm{disc}_\mu(M)$ of an $n \times n$
real matrix $M$. -/
noncomputable def matrixDiscrepancy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { d : ℝ | ∃ μ : PMF (Fin n × Fin n), d = matrixDiscrepancyWrt M μ }

theorem matrixDiscrepancy_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixDiscrepancy M =
      sInf { d : ℝ | ∃ μ : PMF (Fin n × Fin n), d = matrixDiscrepancyWrt M μ } := by
  rfl

theorem matrixDiscrepancy_bddBelow {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow { d : ℝ | ∃ μ : PMF (Fin n × Fin n), d = matrixDiscrepancyWrt M μ } := by
  refine ⟨0, ?_⟩
  rintro d ⟨μ, rfl⟩
  exact matrixDiscrepancyWrt_nonneg M μ

theorem matrixDiscrepancy_nonneg {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixDiscrepancy M := by
  refine le_csInf ?_ ?_
  · exact ⟨_, ⟨PMF.pure (0, 0), rfl⟩⟩
  · rintro d ⟨μ, rfl⟩
    exact matrixDiscrepancyWrt_nonneg M μ

theorem matrixDiscrepancy_le_of_pmf {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) :
    matrixDiscrepancy M ≤ matrixDiscrepancyWrt M μ :=
  csInf_le (matrixDiscrepancy_bddBelow M) ⟨μ, rfl⟩

theorem le_matrixDiscrepancy_of_forall_pmf {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (h : ∀ μ : PMF (Fin n × Fin n), c ≤ matrixDiscrepancyWrt M μ) :
    c ≤ matrixDiscrepancy M := by
  refine le_csInf ?_ ?_
  · exact ⟨_, ⟨PMF.pure (0, 0), rfl⟩⟩
  · rintro d ⟨μ, rfl⟩
    exact h μ

/-- Transposing a matrix preserves its discrepancy. -/
theorem matrixDiscrepancyWrt_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) :
    matrixDiscrepancyWrt Mᵀ μ =
      matrixDiscrepancyWrt M (μ.map (Equiv.prodComm (Fin n) (Fin n))) := by
  let swap : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodComm (Fin n) (Fin n)
  simp only [matrixDiscrepancyWrt_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨y, x, hy, hx, ?_⟩
    congr 1
    simp only [bilinearForm_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hmap : (μ.map swap) (j, k) = μ (k, j) := pmf_map_equiv_apply swap μ (k, j)
    rw [hmap]
    ring
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨y, x, hy, hx, ?_⟩
    congr 1
    simp only [bilinearForm_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hmap : (μ.map swap) (k, j) = μ (j, k) := pmf_map_equiv_apply swap μ (j, k)
    rw [hmap]
    ring

/-- The Toeplitz and Hankel orientations of the $n \times n$ greater-than matrix have identical
discrepancy for every $n$. -/
theorem matrixDiscrepancy_greaterThanToeplitz_eq (n : ℕ) :
    matrixDiscrepancy (greaterThanToeplitz n) = matrixDiscrepancy (greaterThanHankel n) := by
  simp only [matrixDiscrepancy_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  have hmat : greaterThanToeplitz n =
      -(Matrix.of fun j k ↦ greaterThanHankel n (Fin.rev k) j) := by
    ext j k
    simp only [Matrix.neg_apply, Matrix.of_apply, greaterThanHankel_rev_eq_neg_greaterThanToeplitz,
      neg_neg]
  let e : Fin n ≃ Fin n :=
    { toFun := Fin.rev
      invFun := Fin.rev
      left_inv := Fin.rev_rev
      right_inv := Fin.rev_rev }
  let swap : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodComm (Fin n) (Fin n)
  have htr : (Matrix.of fun j k ↦ greaterThanHankel n (Fin.rev k) j) =
      (Matrix.of fun j k ↦ greaterThanHankel n (e j) (Equiv.refl (Fin n) k))ᵀ := rfl
  constructor
  · rintro ⟨μ, rfl⟩
    rw [hmat, matrixDiscrepancyWrt_neg, htr, matrixDiscrepancyWrt_transpose,
      matrixDiscrepancyWrt_reindex]
    exact ⟨_, rfl⟩
  · rintro ⟨μ, rfl⟩
    let μ' : PMF (Fin n × Fin n) := (μ.map (e.prodCongr (Equiv.refl (Fin n)))).map swap
    refine ⟨μ', ?_⟩
    rw [hmat, matrixDiscrepancyWrt_neg, htr, matrixDiscrepancyWrt_transpose,
      matrixDiscrepancyWrt_reindex]
    have hμ'' : (μ'.map swap).map (e.prodCongr (Equiv.refl (Fin n))) = μ := by
      dsimp [μ']
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
      have hid : (((⇑(e.prodCongr (Equiv.refl (Fin n))) ∘ ⇑swap) ∘ ⇑swap) ∘
          ⇑(e.prodCongr (Equiv.refl (Fin n)))) = id := by
        ext ⟨j, k⟩ <;> simp [e, swap]
      rw [hid, PMF.map_id]
    rw [hμ'']

/-- Predicate asserting that $x \in \mathbb{R}^n$ is a boolean sign vector in $\{-1, 1\}^n$. -/
def IsBooleanSignVec {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i, x i = 1 ∨ x i = -1

/-- The boolean discrepancy $\mathrm{disc}^{\pm}_\mu(M)$ over sign vectors $x, y \in \{-1, 1\}^n$
(Remark, lines 152--157). -/
noncomputable def booleanMatrixDiscrepancyWrt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : PMF (Fin n × Fin n)) : ℝ :=
  sSup { r : ℝ | ∃ x y : Fin n → ℝ, IsBooleanSignVec x ∧ IsBooleanSignVec y ∧
    r = |∑ j : Fin n, ∑ k : Fin n, M j k * (μ (j, k)).toReal * x j * y k| }

/-- The unconditional boolean discrepancy
$\mathrm{disc}^{\pm}(M) = \inf_\mu \mathrm{disc}^{\pm}_\mu(M)$. -/
noncomputable def booleanMatrixDiscrepancy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { d : ℝ | ∃ μ : PMF (Fin n × Fin n), d = booleanMatrixDiscrepancyWrt M μ }

/-- Boolean discrepancy is bounded above by complex $\ell_\infty$-discrepancy, since $\{-1, 1\}^n$
embeds into $\{z \in \mathbb{C}^n : \|z\|_\infty = 1\}$. -/
theorem booleanMatrixDiscrepancyWrt_le_matrixDiscrepancyWrt {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) (μ : PMF (Fin n × Fin n)) :
    booleanMatrixDiscrepancyWrt M μ ≤ matrixDiscrepancyWrt M μ := by
  refine csSup_le ?_ ?_
  · refine ⟨_, ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, rfl⟩⟩
  · rintro r ⟨x, y, hx, hy, rfl⟩
    let xc : Fin n → ℂ := fun i ↦ (x i : ℂ)
    let yc : Fin n → ℂ := fun i ↦ (y i : ℂ)
    have hxc : IsUnitLInf xc := by
      refine ⟨fun i ↦ ?_, ⟨0, ?_⟩⟩
      · rcases hx i with h | h <;> simp [xc, h]
      · rcases hx 0 with h | h <;> simp [xc, h]
    have hyc : IsUnitLInf yc := by
      refine ⟨fun i ↦ ?_, ⟨0, ?_⟩⟩
      · rcases hy i with h | h <;> simp [yc, h]
      · rcases hy 0 with h | h <;> simp [yc, h]
    have heq :
        |∑ j : Fin n, ∑ k : Fin n, M j k * (μ (j, k)).toReal * x j * y k| =
          ‖bilinearForm M μ xc yc‖ := by
      have hcast :
          bilinearForm M μ xc yc =
            ((∑ j : Fin n, ∑ k : Fin n, M j k * (μ (j, k)).toReal * x j * y k : ℝ) : ℂ) := by
        simp [bilinearForm_apply, xc, yc]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]
    exact norm_bilinearForm_le_matrixDiscrepancyWrt M μ hxc hyc

theorem booleanMatrixDiscrepancy_le_matrixDiscrepancy {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) :
    booleanMatrixDiscrepancy M ≤ matrixDiscrepancy M := by
  have hbdd_wrt : ∀ ν : PMF (Fin n × Fin n),
      BddAbove { r : ℝ | ∃ x y : Fin n → ℝ, IsBooleanSignVec x ∧ IsBooleanSignVec y ∧
        r = |∑ j : Fin n, ∑ k : Fin n, M j k * (ν (j, k)).toReal * x j * y k| } := by
    intro ν
    refine ⟨∑ j, ∑ k, |M j k| * (ν (j, k)).toReal, ?_⟩
    rintro _ ⟨x, y, hx, hy, rfl⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have h1 : |x j| ≤ 1 := by rcases hx j with h | h <;> simp [h]
    have h2 : |y k| ≤ 1 := by rcases hy k with h | h <;> simp [h]
    have hμ : 0 ≤ (ν (j, k)).toReal := ENNReal.toReal_nonneg
    simp only [abs_mul, abs_of_nonneg hμ]
    have h12 : |x j| * |y k| ≤ 1 := by nlinarith [abs_nonneg (x j), abs_nonneg (y k)]
    calc
      |M j k| * (ν (j, k)).toReal * |x j| * |y k| =
          (|M j k| * (ν (j, k)).toReal) * (|x j| * |y k|) := by ring
      _ ≤ (|M j k| * (ν (j, k)).toReal) * 1 :=
          mul_le_mul_of_nonneg_left h12 (mul_nonneg (abs_nonneg _) hμ)
      _ = |M j k| * (ν (j, k)).toReal := mul_one _
  have hbdd : BddBelow { d : ℝ | ∃ ν : PMF (Fin n × Fin n),
      d = booleanMatrixDiscrepancyWrt M ν } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ν, rfl⟩
    calc
      0 ≤ |∑ j : Fin n, ∑ k : Fin n, M j k * (ν (j, k)).toReal * 1 * 1| := abs_nonneg _
      _ ≤ booleanMatrixDiscrepancyWrt M ν :=
        le_csSup (hbdd_wrt ν)
          ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, rfl⟩
  refine le_csInf ⟨_, ⟨PMF.pure (0, 0), rfl⟩⟩ ?_
  rintro d ⟨μ, rfl⟩
  calc
    booleanMatrixDiscrepancy M ≤ booleanMatrixDiscrepancyWrt M μ :=
      csInf_le hbdd ⟨μ, rfl⟩
    _ ≤ matrixDiscrepancyWrt M μ := booleanMatrixDiscrepancyWrt_le_matrixDiscrepancyWrt M μ

end Papers.arxiv_2309_08703
