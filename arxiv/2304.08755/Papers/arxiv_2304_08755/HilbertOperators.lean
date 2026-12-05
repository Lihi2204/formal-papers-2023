module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08755.MultilinearKernel

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Multilinear Hardy–Littlewood–Pólya and Hilbert Operators on $\mathbb{H}^n$

Formalization of Section 4 Definitions 4–5 of `main.tex`
(lines 379–406), together with the shared product and Korányi radial measure utilities used in the
sharp constant computations, proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Multilinear Hardy–Littlewood–Pólya & Hilbert operators on $\mathbb{H}^n$** (Definitions 4–5):
   `heisenbergHardyLittlewoodPolyaOp`, `hlpKernel`, `hlpKernel_isHomogeneousSphericalKernel`,
   `hlpKernel_hasDilationReduction`, `heisenbergHilbertOp`, `hilbertKernel`,
   `hilbertKernel_isHomogeneousSphericalKernel`, `hilbertKernel_hasDilationReduction`,
   `hlpSharpConst`, `multilinearSharpConst_hlpKernel_eq`, `hilbertSharpConst`, and
   `multilinearSharpConst_hilbertKernel_eq`.
2. **Shared measure and Korányi radial integration utilities**: `lintegral_pi_prod`,
   `lintegral_koranyi_radial_set`, `lintegral_koranyi_ball_rpow`,
   `lintegral_koranyi_open_ball_rpow`, and `lintegral_koranyi_exterior_rpow`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Set Filter
open scoped ENNReal NNReal

public section

/-! ### 1. Multilinear Hardy–Littlewood–Pólya & Hilbert Operators (Definitions 4 & 5) -/

/-- The $m$-linear $n$-dimensional Hardy–Littlewood–Pólya operator on `HeisenbergGroupN n`
(`arXiv:2304.08755v1`, Section 4 Definition 4, line 383):
`P^h_m(f_1, ..., f_m)(x) = ∫ y, (∏ i, f_i(y_i)) / (max(|x|_h^Q, |y_1|_h^Q, ..., |y_m|_h^Q))^m`. -/
@[expose] noncomputable def heisenbergHardyLittlewoodPolyaOp {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) : ℝ :=
  ∫ y : Fin m → HeisenbergGroupN n,
    (∏ i : Fin m, f i (y i)) /
      (Finset.fold max (HeisenbergGroupN.koranyiNorm x ^ homDim n)
        (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ) ^ m

/-- Definitional unfolding of `heisenbergHardyLittlewoodPolyaOp`. -/
theorem heisenbergHardyLittlewoodPolyaOp_def {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) :
    heisenbergHardyLittlewoodPolyaOp m f =
      fun x : HeisenbergGroupN n ↦
        ∫ y : Fin m → HeisenbergGroupN n,
          (∏ i : Fin m, f i (y i)) /
            (Finset.fold max (HeisenbergGroupN.koranyiNorm x ^ homDim n)
              (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ) ^ m :=
  rfl

/-- Pointwise evaluation of `heisenbergHardyLittlewoodPolyaOp`. -/
@[simp]
theorem heisenbergHardyLittlewoodPolyaOp_apply {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) :
    heisenbergHardyLittlewoodPolyaOp m f x =
      ∫ y : Fin m → HeisenbergGroupN n,
        (∏ i : Fin m, f i (y i)) /
          (Finset.fold max (HeisenbergGroupN.koranyiNorm x ^ homDim n)
            (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ) ^ m :=
  rfl

/-- Integral kernel of `heisenbergHardyLittlewoodPolyaOp m`:
`K(x, y) = (max(|x|_h^Q, |y_1|_h^Q, ..., |y_m|_h^Q))^{-m}`. -/
@[expose] noncomputable def hlpKernel {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) : ℝ :=
  ((Finset.fold max (HeisenbergGroupN.koranyiNorm x ^ homDim n)
    (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ) ^ m)⁻¹

/-- Definitional unfolding of `hlpKernel`. -/
theorem hlpKernel_def {n : ℕ} (m : ℕ) :
    hlpKernel (n := n) m =
      fun x y ↦
        ((Finset.fold max (HeisenbergGroupN.koranyiNorm x ^ homDim n)
          (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ) ^ m)⁻¹ :=
  rfl

/-- Pointwise evaluation of `hlpKernel`. -/
@[simp]
theorem hlpKernel_apply {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    hlpKernel m x y =
      ((Finset.fold max (HeisenbergGroupN.koranyiNorm x ^ homDim n)
        (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ) ^ m)⁻¹ :=
  rfl

/-- `heisenbergHardyLittlewoodPolyaOp m` equals `multilinearIntegralOp m (hlpKernel m)`. -/
theorem heisenbergHardyLittlewoodPolyaOp_eq_multilinearIntegralOp {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) :
    heisenbergHardyLittlewoodPolyaOp m f x = multilinearIntegralOp m (hlpKernel m) f x := by
  simp only [heisenbergHardyLittlewoodPolyaOp_apply, multilinearIntegralOp_apply, hlpKernel_apply,
    div_eq_inv_mul]

section KernelHelpers

private theorem le_finset_fold_max_init {ι : Type*} (s : Finset ι) (a : ℝ) (b : ι → ℝ) :
    a ≤ Finset.fold max a b s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.fold_insert hi]; exact ih.trans (le_max_right _ _)

private theorem finset_fold_max_mul_nonneg {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (a : ℝ) (b : ι → ℝ) :
    Finset.fold max (c * a) (fun i ↦ c * b i) s = c * Finset.fold max a b s := by
  classical
  have hmax : ∀ x y : ℝ, max (c * x) (c * y) = c * max x y := fun x y ↦ by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right (mul_le_mul_of_nonneg_left hxy hc), max_eq_right hxy]
    · rw [max_eq_left (mul_le_mul_of_nonneg_left hyx hc), max_eq_left hyx]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.fold_insert hi, Finset.fold_insert hi, ih, hmax]

private theorem continuous_koranyiNorm_local {n : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
    ext η; rw [HeisenbergGroupN.dist_one_right]
  rw [heq]; exact continuous_id.dist continuous_const

private instance instSigmaFiniteVolumeHeisenberg (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) where
  out' := ⟨⟨fun k : ℕ ↦ Metric.closedBall (1 : HeisenbergGroupN n) (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) (Nat.cast_nonneg k)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne ENNReal.ofReal_ne_top),
    Metric.iUnion_closedBall_nat (1 : HeisenbergGroupN n)⟩⟩

end KernelHelpers

/-- `hlpKernel m` is a nonnegative Carnot-homogeneous spherically symmetric kernel of degree
`-m * homDim n` around any Korányi unit vector `e₁`. -/
theorem hlpKernel_isHomogeneousSphericalKernel {n : ℕ} (m : ℕ)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1) :
    IsHomogeneousSphericalKernel m (hlpKernel m) e₁ where
  nonneg x y := by
    rw [hlpKernel_apply]
    exact inv_nonneg.mpr (pow_nonneg
      ((Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg x) _).trans
        (le_finset_fold_max_init Finset.univ _ _)) m)
  homog_dilation {r} hr x y := by
    simp only [hlpKernel_apply, HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr]
    have hfold_arg : (fun i : Fin m ↦ (r * HeisenbergGroupN.koranyiNorm (y i)) ^ homDim n) =
        fun i ↦ r ^ homDim n * HeisenbergGroupN.koranyiNorm (y i) ^ homDim n := by
      funext i
      exact Real.mul_rpow hr.le (HeisenbergGroupN.koranyiNorm_nonneg (y i))
    rw [hfold_arg, Real.mul_rpow hr.le (HeisenbergGroupN.koranyiNorm_nonneg x),
      finset_fold_max_mul_nonneg Finset.univ (Real.rpow_nonneg hr.le _), mul_pow, mul_inv,
      ← Real.rpow_natCast (r ^ homDim n) m, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
    congr 2; ring
  spherical {x} hx y := by
    have hrx : 0 < HeisenbergGroupN.koranyiNorm x := lt_of_le_of_ne
      (HeisenbergGroupN.koranyiNorm_nonneg x)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
    simp only [hlpKernel_apply, HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hrx, he₁, mul_one]

/-- Dilation reduction for `hlpKernel m`. -/
theorem hlpKernel_hasDilationReduction {n : ℕ} (m : ℕ)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1)
    (f : Fin m → HeisenbergGroupN n → ℝ) :
    HasDilationReduction m (hlpKernel m) e₁ f :=
  (hlpKernel_isHomogeneousSphericalKernel m he₁).hasDilationReduction f

/-- The $m$-linear $n$-dimensional Hilbert operator on `HeisenbergGroupN n`
(`arXiv:2304.08755v1`, Section 4 Definition 5, line 389):
`P^{h*}_m(f_1, ..., f_m)(x) = ∫ y, (∏ i, f_i(y_i)) / (|x|_h^Q + |y_1|_h^Q + ... + |y_m|_h^Q)^m`. -/
@[expose] noncomputable def heisenbergHilbertOp {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) : ℝ :=
  ∫ y : Fin m → HeisenbergGroupN n,
    (∏ i : Fin m, f i (y i)) /
      (HeisenbergGroupN.koranyiNorm x ^ homDim n +
        ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m

/-- Definitional unfolding of `heisenbergHilbertOp`. -/
theorem heisenbergHilbertOp_def {n : ℕ} (m : ℕ) (f : Fin m → HeisenbergGroupN n → ℝ) :
    heisenbergHilbertOp m f = fun x : HeisenbergGroupN n ↦
      ∫ y : Fin m → HeisenbergGroupN n, (∏ i : Fin m, f i (y i)) /
        (HeisenbergGroupN.koranyiNorm x ^ homDim n +
          ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m := rfl

/-- Pointwise evaluation of `heisenbergHilbertOp`. -/
@[simp]
theorem heisenbergHilbertOp_apply {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) :
    heisenbergHilbertOp m f x =
      ∫ y : Fin m → HeisenbergGroupN n, (∏ i : Fin m, f i (y i)) /
        (HeisenbergGroupN.koranyiNorm x ^ homDim n +
          ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m := rfl

/-- Integral kernel of `heisenbergHilbertOp m`:
`K^*(x, y) = (|x|_h^Q + |y_1|_h^Q + ... + |y_m|_h^Q)^{-m}`. -/
@[expose] noncomputable def hilbertKernel {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) : ℝ :=
  ((HeisenbergGroupN.koranyiNorm x ^ homDim n +
    ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m)⁻¹

/-- Definitional unfolding of `hilbertKernel`. -/
theorem hilbertKernel_def {n : ℕ} (m : ℕ) :
    hilbertKernel (n := n) m = fun x y ↦
      ((HeisenbergGroupN.koranyiNorm x ^ homDim n +
        ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m)⁻¹ := rfl

/-- Pointwise evaluation of `hilbertKernel`. -/
@[simp]
theorem hilbertKernel_apply {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    hilbertKernel m x y =
      ((HeisenbergGroupN.koranyiNorm x ^ homDim n +
        ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m)⁻¹ := rfl

/-- `heisenbergHilbertOp m` equals `multilinearIntegralOp m (hilbertKernel m)`. -/
theorem heisenbergHilbertOp_eq_multilinearIntegralOp {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) :
    heisenbergHilbertOp m f x = multilinearIntegralOp m (hilbertKernel m) f x := by
  simp only [heisenbergHilbertOp_apply, multilinearIntegralOp_apply, hilbertKernel_apply,
    div_eq_inv_mul]

/-- `hilbertKernel m` is a nonnegative Carnot-homogeneous spherically symmetric kernel of degree
`-m * homDim n` around any Korányi unit vector `e₁`. -/
theorem hilbertKernel_isHomogeneousSphericalKernel {n : ℕ} (m : ℕ)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1) :
    IsHomogeneousSphericalKernel m (hilbertKernel m) e₁ where
  nonneg x y := by
    rw [hilbertKernel_apply]
    exact inv_nonneg.mpr (pow_nonneg
      (add_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg x) _)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)) m)
  homog_dilation {r} hr x y := by
    simp only [hilbertKernel_apply, HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr]
    have hsum_arg : (fun i : Fin m ↦ (r * HeisenbergGroupN.koranyiNorm (y i)) ^ homDim n) =
        fun i ↦ r ^ homDim n * HeisenbergGroupN.koranyiNorm (y i) ^ homDim n := by
      funext i
      exact Real.mul_rpow hr.le (HeisenbergGroupN.koranyiNorm_nonneg (y i))
    simp_rw [hsum_arg]
    rw [Real.mul_rpow hr.le (HeisenbergGroupN.koranyiNorm_nonneg x), ← Finset.mul_sum,
      ← mul_add, mul_pow, mul_inv, ← Real.rpow_natCast (r ^ homDim n) m, ← Real.rpow_mul hr.le,
      ← Real.rpow_neg hr.le]
    congr 2; ring
  spherical {x} hx y := by
    have hrx : 0 < HeisenbergGroupN.koranyiNorm x := lt_of_le_of_ne
      (HeisenbergGroupN.koranyiNorm_nonneg x)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
    simp only [hilbertKernel_apply, HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hrx, he₁,
      mul_one]

/-- Dilation reduction for `hilbertKernel m`. -/
theorem hilbertKernel_hasDilationReduction {n : ℕ} (m : ℕ)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1)
    (f : Fin m → HeisenbergGroupN n → ℝ) :
    HasDilationReduction m (hilbertKernel m) e₁ f :=
  (hilbertKernel_isHomogeneousSphericalKernel m he₁).hasDilationReduction f

/-! ### 2. Sharp Constant Definitions for Theorems 4 & 5 -/

/-- The sharp constant `\mathcal{B}^h_m` of the $m$-linear Hardy–Littlewood–Pólya operator on
`HeisenbergGroupN n` (`arXiv:2304.08755v1`, Section 4 Theorem 4, line 396):
`\mathcal{B}^h_m = ∫ y, (∏ i, |y_i|_h^{-α_i}) / (max(1, |y_1|_h^Q, ..., |y_m|_h^Q))^m`. -/
@[expose] noncomputable def hlpSharpConst (n m : ℕ) (α : Fin m → ℝ) : ℝ :=
  ∫ y : Fin m → HeisenbergGroupN n,
    (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) /
      (Finset.fold max (1 : ℝ)
        (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ) ^ m

/-- Definitional unfolding of `hlpSharpConst`. -/
theorem hlpSharpConst_def (n m : ℕ) (α : Fin m → ℝ) :
    hlpSharpConst n m α =
      ∫ y : Fin m → HeisenbergGroupN n,
        (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) /
          (Finset.fold max (1 : ℝ)
            (fun i : Fin m ↦ HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) Finset.univ) ^ m :=
  rfl

/-- Agreement between `multilinearSharpConst m (hlpKernel m) e₁ α` and `hlpSharpConst n m α`
whenever `|e₁|_h = 1`. -/
theorem multilinearSharpConst_hlpKernel_eq {n m : ℕ} {e₁ : HeisenbergGroupN n}
    (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1) (α : Fin m → ℝ) :
    multilinearSharpConst m (hlpKernel m) e₁ α = hlpSharpConst n m α := by
  simp only [multilinearSharpConst_def, hlpKernel_apply, he₁, Real.one_rpow, hlpSharpConst_def,
    div_eq_inv_mul]

/-- The sharp constant `\mathcal{B}^{h*}_m` of the $m$-linear Hilbert operator on
`HeisenbergGroupN n` (`arXiv:2304.08755v1`, Section 4 Theorem 5, line 406):
`\mathcal{B}^{h*}_m = ∫ y, (∏ i, |y_i|_h^{-α_i}) / (1 + |y_1|_h^Q + ... + |y_m|_h^Q)^m`. -/
@[expose] noncomputable def hilbertSharpConst (n m : ℕ) (α : Fin m → ℝ) : ℝ :=
  ∫ y : Fin m → HeisenbergGroupN n,
    (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) /
      (1 + ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m

/-- Definitional unfolding of `hilbertSharpConst`. -/
theorem hilbertSharpConst_def (n m : ℕ) (α : Fin m → ℝ) :
    hilbertSharpConst n m α =
      ∫ y : Fin m → HeisenbergGroupN n,
        (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) /
          (1 + ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m :=
  rfl

/-- Agreement between `multilinearSharpConst m (hilbertKernel m) e₁ α` and `hilbertSharpConst n m α`
whenever `|e₁|_h = 1`. -/
theorem multilinearSharpConst_hilbertKernel_eq {n m : ℕ} {e₁ : HeisenbergGroupN n}
    (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1) (α : Fin m → ℝ) :
    multilinearSharpConst m (hilbertKernel m) e₁ α = hilbertSharpConst n m α := by
  simp only [multilinearSharpConst_def, hilbertKernel_apply, he₁, Real.one_rpow,
    hilbertSharpConst_def, div_eq_inv_mul]

/-! ### 3. Shared Measure, Product, and Korányi Radial Integration Helpers -/

/-- Tonelli factorization of `lintegral` over a finite product box `Set.univ.pi S`. -/
theorem lintegral_pi_prod {α : Type*} [MeasureSpace α]
    [SigmaFinite (volume : Measure α)] :
    ∀ {m : ℕ} (S : Fin m → Set α) (_ : ∀ i : Fin m, MeasurableSet (S i))
      (g : Fin m → α → ℝ≥0∞) (_ : ∀ i : Fin m, Measurable (g i)),
      (∫⁻ y : Fin m → α in Set.univ.pi S, ∏ i : Fin m, g i (y i)) =
        ∏ i : Fin m, ∫⁻ x : α in S i, g i x
  | 0, S, _, _, _ => by
    have huniv : Set.univ.pi S = Set.univ := by ext y; simp
    rw [huniv, setLIntegral_univ, lintegral_unique,
      show (volume : Measure (Fin 0 → α)) = Measure.pi (fun _ ↦ volume) from rfl,
      Measure.pi_univ]
    simp
  | m + 1, S, hS, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
    have hpre : e ⁻¹' ((S 0) ×ˢ Set.univ.pi (fun j : Fin m ↦ S j.succ)) = Set.univ.pi S := by
      ext y
      simp only [mem_preimage, mem_prod, mem_univ_pi, e, MeasurableEquiv.piFinSuccAbove_apply]
      exact ⟨fun h i ↦ Fin.cases h.1 (fun j ↦ h.2 j) i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
    have hset : MeasurableSet ((S 0) ×ˢ Set.univ.pi (fun j : Fin m ↦ S j.succ)) :=
      (hS 0).prod (MeasurableSet.univ_pi fun j ↦ hS j.succ)
    have hprod_meas : Measurable (fun p : α × (Fin m → α) ↦
        g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j)) :=
      (hg 0).comp measurable_fst |>.mul (Finset.measurable_prod Finset.univ fun j _ ↦
        (hg j.succ).comp ((measurable_pi_apply (j : Fin m)).comp measurable_snd))
    let g_prod : α × (Fin m → α) → ℝ≥0∞ := fun p ↦ ∏ i : Fin (m + 1), g i (e.symm p i)
    have hpull_eq :
        (∫⁻ y : Fin (m + 1) → α in e ⁻¹' ((S 0) ×ˢ Set.univ.pi (fun j : Fin m ↦ S j.succ)),
          ∏ i : Fin (m + 1), g i (y i)) =
        ∫⁻ y : Fin (m + 1) → α in e ⁻¹' ((S 0) ×ˢ Set.univ.pi (fun j : Fin m ↦ S j.succ)),
          g_prod (e y) :=
      setLIntegral_congr_fun (e.measurable hset) fun y _ ↦ by
        dsimp only [g_prod]; rw [e.symm_apply_apply]
    have hpull : (∫⁻ y : Fin (m + 1) → α in Set.univ.pi S, ∏ i : Fin (m + 1), g i (y i)) =
        ∫⁻ p : α × (Fin m → α) in (S 0) ×ˢ Set.univ.pi (fun j : Fin m ↦ S j.succ),
          g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
      rw [← hpre, hpull_eq,
        he.setLIntegral_comp_preimage_emb e.measurableEmbedding g_prod _]
      refine setLIntegral_congr_fun hset fun p _ ↦ ?_
      dsimp only [g_prod]; rw [Fin.prod_univ_succ]; simp [e]
    rw [hpull, Measure.volume_eq_prod, setLIntegral_prod _ hprod_meas.aemeasurable]
    have htail_meas : Measurable (fun z : Fin m → α ↦ ∏ j : Fin m, g j.succ (z j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (hg j.succ).comp (measurable_pi_apply (j : Fin m))
    have hinner : ∀ x₀ : α, (∫⁻ z : Fin m → α in Set.univ.pi (fun j : Fin m ↦ S j.succ),
        g 0 x₀ * ∏ j : Fin m, g j.succ (z j)) =
        g 0 x₀ * ∏ j : Fin m, ∫⁻ x : α in S j.succ, g j.succ x := fun x₀ ↦ by
      rw [lintegral_const_mul _ htail_meas,
        lintegral_pi_prod _ (fun j ↦ hS j.succ) _ (fun j ↦ hg j.succ)]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hg 0), Fin.prod_univ_succ]

/-- Korányi radial `lintegral` over a measurable radial subset `S ⊆ (0, ∞)`. -/
theorem lintegral_koranyi_radial_set {n : ℕ} (hn : 1 ≤ n)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Ioi (0 : ℝ)) (p : ℝ) :
    (∫⁻ η : HeisenbergGroupN n in HeisenbergGroupN.koranyiNorm ⁻¹' S,
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ p)) =
      ∫⁻ r : ℝ in S, ENNReal.ofReal (sphereMeasureFormula n * r ^ (p + homDim n - 1)) := by
  let f : ℝ → ℝ≥0∞ := S.indicator fun r ↦ ENNReal.ofReal (r ^ p)
  have hf_meas : Measurable f := (measurable_id.pow_const p).ennreal_ofReal.indicator hS_meas
  have hpre_meas : MeasurableSet
      ((HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) ⁻¹' S) :=
    continuous_koranyiNorm_local.measurable hS_meas
  have hcomp : (HeisenbergGroupN.koranyiNorm ⁻¹' S).indicator
      (fun η : HeisenbergGroupN n ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ p)) =
      fun η ↦ f (HeisenbergGroupN.koranyiNorm η) := by
    ext η; by_cases hmem : HeisenbergGroupN.koranyiNorm η ∈ S <;> simp [f, hmem]
  have hmul_ind : (fun r : ℝ ↦ f r * ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1))) =
      S.indicator (fun r ↦ ENNReal.ofReal (r ^ p) *
        ENNReal.ofReal (sphereMeasureFormula n * r ^ (2 * n + 1))) := by
    ext r; by_cases hr : r ∈ S <;> simp [f, hr]
  rw [← lintegral_indicator hpre_meas, hcomp, lintegral_comp_koranyiNorm hn hf_meas, hmul_ind,
    setLIntegral_indicator hS_meas, Set.inter_eq_left.mpr hS_pos]
  refine setLIntegral_congr_fun hS_meas fun r hr_mem ↦ ?_
  have hr : 0 < r := hS_pos hr_mem
  have hQ : ((2 * n + 1 : ℕ) : ℝ) = homDim n - 1 := by rw [homDim_def]; push_cast; ring
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  congr 1
  calc r ^ p * (sphereMeasureFormula n * r ^ (2 * n + 1))
      = sphereMeasureFormula n * (r ^ p * r ^ ((2 * n + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = sphereMeasureFormula n * r ^ (p + homDim n - 1) := by
        rw [← Real.rpow_add hr, hQ, ← add_sub_assoc]

/-- `lintegral` of `|η|_h^{-a}` over the closed Korányi ball `{|η|_h ≤ R}` for `a < homDim n`. -/
theorem lintegral_koranyi_ball_rpow {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a < homDim n)
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ η : HeisenbergGroupN n in {η | HeisenbergGroupN.koranyiNorm η ≤ R},
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-a))) =
      ENNReal.ofReal (sphereMeasureFormula n * R ^ (homDim n - a) / (homDim n - a)) := by
  have hQ_pos : 0 < homDim n - a := sub_pos.mpr ha
  let S_pos : Set (HeisenbergGroupN n) := HeisenbergGroupN.koranyiNorm ⁻¹' Ioc (0 : ℝ) R
  have hae_set : (S_pos : Set (HeisenbergGroupN n)) =ᵐ[volume]
      {η | HeisenbergGroupN.koranyiNorm η ≤ R} := by
    rw [ae_eq_set]
    have h1 : S_pos \ {η | HeisenbergGroupN.koranyiNorm η ≤ R} = ∅ := by ext η; simp [S_pos]
    have h2 : {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ R} \ S_pos ⊆ {1} := by
      intro η hη; rw [Set.mem_sdiff] at hη; rcases hη with ⟨hle, hnot⟩
      rcases not_and_or.mp hnot with hle0 | hgt
      · exact HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp
          (le_antisymm (not_lt.mp hle0) (HeisenbergGroupN.koranyiNorm_nonneg η))
      · exact absurd hle hgt
    exact ⟨by simp [h1], measure_mono_null h2 (measure_singleton (1 : HeisenbergGroupN n))⟩
  rw [← setLIntegral_congr hae_set,
    lintegral_koranyi_radial_set hn measurableSet_Ioc Set.Ioc_subset_Ioi_self (-a)]
  have hint : IntegrableOn
      (fun r : ℝ ↦ sphereMeasureFormula n * r ^ (-a + homDim n - 1)) (Ioc (0 : ℝ) R) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) R)]
      fun r : ℝ ↦ sphereMeasureFormula n * r ^ (-a + homDim n - 1) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr ↦
      mul_nonneg (sphereMeasureFormula_pos hn).le (Real.rpow_nonneg hr.1.le _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < -a + homDim n - 1)),
    show -a + homDim n - 1 + 1 = homDim n - a by ring, Real.zero_rpow hQ_pos.ne', sub_zero]
  congr 1; ring

/-- `lintegral` of `|η|_h^{-a}` over the open Korányi ball `{|η|_h < R}` for `a < homDim n`. -/
theorem lintegral_koranyi_open_ball_rpow {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a < homDim n)
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ η : HeisenbergGroupN n in {η | HeisenbergGroupN.koranyiNorm η < R},
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-a))) =
      ENNReal.ofReal (sphereMeasureFormula n * R ^ (homDim n - a) / (homDim n - a)) := by
  have hsdiff : {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η ≤ R} \
      {η | HeisenbergGroupN.koranyiNorm η < R} =
      {η | HeisenbergGroupN.koranyiNorm η = R} := by
    ext η; exact ⟨fun h ↦ le_antisymm h.1 (not_lt.mp h.2), fun h ↦ ⟨h.le, not_lt.mpr h.ge⟩⟩
  have hnull : volume {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η = R} = 0 := by
    change volume ((HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) ⁻¹' {R}) = 0
    rw [← Measure.map_apply continuous_koranyiNorm_local.measurable (measurableSet_singleton R),
      map_koranyiNorm_volume hn, withDensity_apply _ (measurableSet_singleton R),
      Measure.restrict_singleton]
    simp
  have hsub : {η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η < R} ⊆
      {η | HeisenbergGroupN.koranyiNorm η ≤ R} := fun _ (h : _ < R) ↦ le_of_lt h
  have hae_set : ({η : HeisenbergGroupN n | HeisenbergGroupN.koranyiNorm η < R} :
      Set (HeisenbergGroupN n)) =ᵐ[volume] {η | HeisenbergGroupN.koranyiNorm η ≤ R} :=
    ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp), hsdiff ▸ hnull⟩
  rw [setLIntegral_congr hae_set, lintegral_koranyi_ball_rpow hn ha hR]

/-- `lintegral` of `|η|_h^{-b - homDim n}` over the exterior `{1 < |η|_h}` for `0 < b`. -/
theorem lintegral_koranyi_exterior_rpow {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) :
    (∫⁻ η : HeisenbergGroupN n in {η | 1 < HeisenbergGroupN.koranyiNorm η},
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-b - homDim n))) =
      ENNReal.ofReal (sphereMeasureFormula n / b) := by
  change (∫⁻ η : HeisenbergGroupN n in HeisenbergGroupN.koranyiNorm ⁻¹' Ioi (1 : ℝ),
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-b - homDim n))) = _
  rw [lintegral_koranyi_radial_set hn measurableSet_Ioi
    (Set.Ioi_subset_Ioi zero_le_one) (-b - homDim n)]
  simp_rw [show -b - homDim n + homDim n - 1 = -b - 1 by ring]
  have hint : IntegrableOn
      (fun r : ℝ ↦ sphereMeasureFormula n * r ^ (-b - 1)) (Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))]
      fun r : ℝ ↦ sphereMeasureFormula n * r ^ (-b - 1) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦
      mul_nonneg (sphereMeasureFormula_pos hn).le (Real.rpow_nonneg (zero_le_one.trans hr.le) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
    show -b - 1 + 1 = -b by ring]
  congr 1; field_simp [hb.ne']

end

end Papers.arxiv_2304_08755
