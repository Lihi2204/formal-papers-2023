module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Probability.Gaussian.WienerSpace.Isonormal
public import Papers.arxiv_2303_07348.Basic

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.Permanence
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Factorial-Weighted Hida Spaces, Gel'fand Triple, and Nuclearity

Formalization of the factorial-weighted Hida test space `(FS)` and distribution space `(FS)'`,
the Gel'fand triple `(FS) ⊂ L²(Ω, μ) ⊂ (FS)'` on the canonical Gaussian sequence space
`ProbabilityTheory.wienerSeqMeasure` via the Hermite Hilbert basis
`ProbabilityTheory.wienerHermiteBasis`, the characterization of the strong dual `(FS)'` as the
inductive union of the weighted Hilbert spaces `(FS)_{-r,-p}`, and nuclearity of `(FS)` and
`(FS)'`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_07348

open Filter MeasureTheory PaperLib Topology
open scoped NNReal

/-! ### 1. Hida test-space weights and Köthe sequence space `(FS)` -/

/-- Squared test-space weight `α! * Γ(r^(|α|^3) + 1) * (2ℕ)^(pα)` for `(FS)_{r, p}`. -/
noncomputable def hidaWeightSq (r p : ℝ) (α : ℕ →₀ ℕ) : ℝ :=
  (miFact α : ℝ) * Real.Gamma (r ^ (miLen α ^ 3) + 1) * (twoN α : ℝ) ^ p

theorem hidaWeightSq_def :
    hidaWeightSq = fun r p α ↦
      (miFact α : ℝ) * Real.Gamma (r ^ (miLen α ^ 3) + 1) * (twoN α : ℝ) ^ p := (rfl)

theorem hidaWeightSq_apply (r p : ℝ) (α : ℕ →₀ ℕ) :
    hidaWeightSq r p α =
      (miFact α : ℝ) * Real.Gamma (r ^ (miLen α ^ 3) + 1) * (twoN α : ℝ) ^ p := (rfl)

@[simp]
theorem hidaWeightSq_zero (r p : ℝ) : hidaWeightSq r p 0 = 1 := by
  simp [hidaWeightSq_apply, show (1 : ℝ) + 1 = 2 by norm_num]

theorem hidaWeightSq_pos {r p : ℝ} (hr : 2 ≤ r) (α : ℕ →₀ ℕ) : 0 < hidaWeightSq r p α := by
  rw [hidaWeightSq_apply]
  have h1 : (0 : ℝ) < (miFact α : ℝ) := Nat.cast_pos.mpr (miFact_pos α)
  have h2 : 0 < Real.Gamma (r ^ (miLen α ^ 3) + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < (twoN α : ℝ) ^ p := twoN_rpow_pos α p
  positivity

theorem hidaWeightSq_nonneg {r p : ℝ} (hr : 2 ≤ r) (α : ℕ →₀ ℕ) : 0 ≤ hidaWeightSq r p α :=
  (hidaWeightSq_pos hr α).le

theorem hidaWeightSq_mono {r₁ r₂ p₁ p₂ : ℝ} (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂)
    (α : ℕ →₀ ℕ) : hidaWeightSq r₁ p₁ α ≤ hidaWeightSq r₂ p₂ α := by
  rw [hidaWeightSq_apply, hidaWeightSq_apply]
  have hΓ := gamma_rpow_cube_mono hr₁ hr (miLen α)
  have hN := twoN_rpow_mono (α := α) hp
  have hΓ0 : 0 ≤ Real.Gamma (r₁ ^ (miLen α ^ 3) + 1) :=
    (Real.Gamma_pos_of_pos (by positivity)).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) hN
    (twoN_rpow_pos α p₁).le (mul_nonneg (Nat.cast_nonneg _)
      (Real.Gamma_pos_of_pos (by linarith [pow_nonneg (by linarith : 0 ≤ r₂) (miLen α ^ 3)])).le)

theorem hidaWeightSq_mul_le {r p : ℝ} (hr : 2 ≤ r) (α β : ℕ →₀ ℕ) :
    hidaWeightSq r p α * hidaWeightSq r p β ≤ hidaWeightSq r p (α + β) := by
  rw [hidaWeightSq_apply, hidaWeightSq_apply, hidaWeightSq_apply, miLen_add, twoN_rpow_add]
  have hf : (miFact α : ℝ) * (miFact β : ℝ) ≤ (miFact (α + β) : ℝ) := by
    exact_mod_cast miFact_mul_miFact_le_add α β
  have hΓ := gamma_rpow_cube_mul_le hr (miLen α) (miLen β)
  have h1 : (miFact α : ℝ) * Real.Gamma (r ^ (miLen α ^ 3) + 1) * (twoN α : ℝ) ^ p *
      ((miFact β : ℝ) * Real.Gamma (r ^ (miLen β ^ 3) + 1) * (twoN β : ℝ) ^ p) =
      ((miFact α : ℝ) * (miFact β : ℝ)) *
        (Real.Gamma (r ^ (miLen α ^ 3) + 1) * Real.Gamma (r ^ (miLen β ^ 3) + 1)) *
        ((twoN α : ℝ) ^ p * (twoN β : ℝ) ^ p) := by ring
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (twoN_rpow_pos α p).le (twoN_rpow_pos β p).le)
  exact mul_le_mul hf hΓ
    (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos (by positivity)).le)
    (Nat.cast_nonneg _)

theorem miFact_le_hidaWeightSq {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p) (α : ℕ →₀ ℕ) :
    (miFact α : ℝ) ≤ hidaWeightSq r p α := by
  rw [hidaWeightSq_apply]
  have hΓ : 1 ≤ Real.Gamma (r ^ (miLen α ^ 3) + 1) :=
    one_le_gamma_add_one (one_le_pow₀ (by linarith))
  have hN : 1 ≤ (twoN α : ℝ) ^ p := one_le_twoN_rpow hp
  have hf : (0 : ℝ) ≤ (miFact α : ℝ) := Nat.cast_nonneg _
  calc (miFact α : ℝ) = (miFact α : ℝ) * 1 * 1 := by ring
    _ ≤ (miFact α : ℝ) * Real.Gamma (r ^ (miLen α ^ 3) + 1) * (twoN α : ℝ) ^ p :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΓ hf) hN zero_le_one (by positivity)

/-- The Köthe weight matrix `A α k = √(hidaWeightSq (k + 2) k α)` defining `(FS)`. -/
noncomputable def hidaMatrix (α : ℕ →₀ ℕ) (k : ℕ) : ℝ :=
  Real.sqrt (hidaWeightSq ((k + 2 : ℕ) : ℝ) (k : ℝ) α)

theorem hidaMatrix_def :
    hidaMatrix = fun α k ↦ Real.sqrt (hidaWeightSq ((k + 2 : ℕ) : ℝ) (k : ℝ) α) := (rfl)

@[simp]
theorem hidaMatrix_apply (α : ℕ →₀ ℕ) (k : ℕ) :
    hidaMatrix α k = Real.sqrt (hidaWeightSq ((k + 2 : ℕ) : ℝ) (k : ℝ) α) := (rfl)

theorem hidaMatrix_pos (α : ℕ →₀ ℕ) (k : ℕ) : 0 < hidaMatrix α k :=
  Real.sqrt_pos.mpr (hidaWeightSq_pos (by exact_mod_cast (by omega : 2 ≤ k + 2)) α)

theorem hidaMatrix_sq (α : ℕ →₀ ℕ) (k : ℕ) :
    (hidaMatrix α k) ^ 2 = hidaWeightSq ((k + 2 : ℕ) : ℝ) (k : ℝ) α :=
  Real.sq_sqrt (hidaWeightSq_nonneg (by exact_mod_cast (by omega : 2 ≤ k + 2)) α)

theorem isKotheMatrix_hidaMatrix : KotheSeqSpace.IsKotheMatrix hidaMatrix := by
  rw [KotheSeqSpace.isKotheMatrix_iff]
  refine ⟨fun α k ↦ (hidaMatrix_pos α k).le, fun α k₁ k₂ hk ↦ ?_, fun α ↦ ⟨0, hidaMatrix_pos α 0⟩⟩
  exact Real.sqrt_le_sqrt (hidaWeightSq_mono (by exact_mod_cast (by omega : 2 ≤ k₁ + 2))
    (by exact_mod_cast Nat.add_le_add_right hk 2) (by exact_mod_cast hk) α)

instance instValidParamsHidaMatrix : KotheSeqSpace.ValidParams hidaMatrix 2 :=
  KotheSeqSpace.validParams_of isKotheMatrix_hidaMatrix (Or.inr (by norm_num))

/-- The factorial-weighted Hida space of stochastic test functions `(FS)`. -/
abbrev HidaTestSpace : Type := KotheSeqSpace ℝ hidaMatrix 2

/-- The `α`-th chaos basis vector in `(FS)`. -/
noncomputable def hidaBasisTest (α : ℕ →₀ ℕ) : HidaTestSpace :=
  KotheSeqSpace.single α 1

theorem hidaBasisTest_def :
    hidaBasisTest = fun α ↦ (KotheSeqSpace.single α 1 : HidaTestSpace) := (rfl)

@[simp]
theorem hidaBasisTest_apply (α β : ℕ →₀ ℕ) :
    hidaBasisTest α β = if β = α then 1 else 0 :=
  KotheSeqSpace.single_apply α β 1

theorem hidaBasisTest_apply_self (α : ℕ →₀ ℕ) : hidaBasisTest α α = 1 :=
  KotheSeqSpace.single_apply_self α 1

theorem hidaBasisTest_apply_ne {α β : ℕ →₀ ℕ} (h : β ≠ α) : hidaBasisTest α β = 0 :=
  KotheSeqSpace.single_apply_ne h 1

theorem seminorm_hidaBasisTest (k : ℕ) (α : ℕ →₀ ℕ) :
    KotheSeqSpace.seminorm ℝ hidaMatrix 2 k (hidaBasisTest α) = hidaMatrix α k := by
  simp [hidaBasisTest_def]

/-- Membership predicate for the weighted test Hilbert space `(FS)_{r, p}`. -/
def InHidaTestHilbert (r p : ℝ) (f : (ℕ →₀ ℕ) → ℝ) : Prop :=
  Summable (fun α : ℕ →₀ ℕ ↦ (f α) ^ 2 * hidaWeightSq r p α)

theorem inHidaTestHilbert_def :
    InHidaTestHilbert = fun r p f ↦
      Summable (fun α : ℕ →₀ ℕ ↦ (f α) ^ 2 * hidaWeightSq r p α) := (rfl)

@[simp]
theorem inHidaTestHilbert_iff {r p : ℝ} {f : (ℕ →₀ ℕ) → ℝ} :
    InHidaTestHilbert r p f ↔ Summable (fun α : ℕ →₀ ℕ ↦ (f α) ^ 2 * hidaWeightSq r p α) :=
  Iff.rfl

/-- Squared Hilbert norm `‖f‖²_{(FS)_{r, p}}`. -/
noncomputable def hidaTestNormSq (r p : ℝ) (f : (ℕ →₀ ℕ) → ℝ) : ℝ :=
  ∑' α : ℕ →₀ ℕ, (f α) ^ 2 * hidaWeightSq r p α

theorem hidaTestNormSq_def :
    hidaTestNormSq = fun r p f ↦ ∑' α : ℕ →₀ ℕ, (f α) ^ 2 * hidaWeightSq r p α := (rfl)

@[simp]
theorem hidaTestNormSq_apply (r p : ℝ) (f : (ℕ →₀ ℕ) → ℝ) :
    hidaTestNormSq r p f = ∑' α : ℕ →₀ ℕ, (f α) ^ 2 * hidaWeightSq r p α := (rfl)

theorem hidaTestNormSq_nonneg {r p : ℝ} (hr : 2 ≤ r) (f : (ℕ →₀ ℕ) → ℝ) :
    0 ≤ hidaTestNormSq r p f :=
  tsum_nonneg fun α ↦ mul_nonneg (sq_nonneg _) (hidaWeightSq_nonneg hr α)

/-- Hilbert norm `‖f‖_{(FS)_{r, p}} = √(hidaTestNormSq r p f)`. -/
noncomputable def hidaTestNorm (r p : ℝ) (f : (ℕ →₀ ℕ) → ℝ) : ℝ :=
  Real.sqrt (hidaTestNormSq r p f)

theorem hidaTestNorm_def :
    hidaTestNorm = fun r p f ↦ Real.sqrt (hidaTestNormSq r p f) := (rfl)

@[simp]
theorem hidaTestNorm_apply (r p : ℝ) (f : (ℕ →₀ ℕ) → ℝ) :
    hidaTestNorm r p f = Real.sqrt (hidaTestNormSq r p f) := (rfl)

theorem hidaTestNorm_nonneg (r p : ℝ) (f : (ℕ →₀ ℕ) → ℝ) : 0 ≤ hidaTestNorm r p f :=
  Real.sqrt_nonneg _

theorem hidaTestNorm_sq {r p : ℝ} (hr : 2 ≤ r) (f : (ℕ →₀ ℕ) → ℝ) :
    (hidaTestNorm r p f) ^ 2 = hidaTestNormSq r p f :=
  Real.sq_sqrt (hidaTestNormSq_nonneg hr f)

private lemma norm_mul_hidaMatrix_rpow_two (f : (ℕ →₀ ℕ) → ℝ) (k : ℕ) (α : ℕ →₀ ℕ) :
    (‖f α‖ * hidaMatrix α k) ^ (2 : ℝ) =
      (f α) ^ 2 * hidaWeightSq ((k + 2 : ℕ) : ℝ) (k : ℝ) α := by
  rw [Real.rpow_two, mul_pow, Real.norm_eq_abs, sq_abs, hidaMatrix_sq]

theorem isKotheSeq_hida_iff {f : (ℕ →₀ ℕ) → ℝ} :
    KotheSeqSpace.IsKotheSeq ℝ hidaMatrix 2 f ↔
      ∀ r p : ℝ, 2 ≤ r → 0 ≤ p → InHidaTestHilbert r p f := by
  rw [KotheSeqSpace.isKotheSeq_of_one_le_iff (by norm_num : (1 : ℝ) ≤ 2)]
  simp_rw [norm_mul_hidaMatrix_rpow_two, inHidaTestHilbert_iff]
  constructor
  · intro hf r p hr hp
    let k : ℕ := max ⌈r⌉₊ ⌈p⌉₊
    have hrk : r ≤ ((k + 2 : ℕ) : ℝ) := by
      have : r ≤ (k : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast le_max_left ⌈r⌉₊ ⌈p⌉₊)
      push_cast; linarith
    have hpk : p ≤ (k : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast le_max_right ⌈r⌉₊ ⌈p⌉₊)
    exact (hf k).of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaWeightSq_nonneg hr α))
      fun α ↦ mul_le_mul_of_nonneg_left (hidaWeightSq_mono hr hrk hpk α) (sq_nonneg _)
  · intro hf k
    exact hf ((k + 2 : ℕ) : ℝ) (k : ℝ) (by exact_mod_cast (by omega : 2 ≤ k + 2))
      (Nat.cast_nonneg k)

theorem inHidaTestHilbert_of_hidaTestSpace (f : HidaTestSpace) {r p : ℝ}
    (hr : 2 ≤ r) (hp : 0 ≤ p) : InHidaTestHilbert r p f :=
  isKotheSeq_hida_iff.mp f.mem r p hr hp

theorem hidaTestNorm_nat_eq_seminorm (k : ℕ) (f : HidaTestSpace) :
    hidaTestNorm ((k + 2 : ℕ) : ℝ) (k : ℝ) f = KotheSeqSpace.seminorm ℝ hidaMatrix 2 k f := by
  rw [KotheSeqSpace.seminorm_eq_tsum (by norm_num : (1 : ℝ) ≤ 2) k f, hidaTestNorm_apply,
    hidaTestNormSq_apply, Real.sqrt_eq_rpow]
  simp_rw [norm_mul_hidaMatrix_rpow_two]

theorem hidaTestNorm_le_of_le {r₁ r₂ p₁ p₂ : ℝ} (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂)
    {f : (ℕ →₀ ℕ) → ℝ} (hf : InHidaTestHilbert r₂ p₂ f) :
    hidaTestNorm r₁ p₁ f ≤ hidaTestNorm r₂ p₂ f := by
  rw [hidaTestNorm_apply, hidaTestNorm_apply]
  refine Real.sqrt_le_sqrt ?_
  have hf₁ : InHidaTestHilbert r₁ p₁ f :=
    hf.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaWeightSq_nonneg hr₁ α))
      fun α ↦ mul_le_mul_of_nonneg_left (hidaWeightSq_mono hr₁ hr hp α) (sq_nonneg _)
  exact hf₁.tsum_le_tsum
    (fun α ↦ mul_le_mul_of_nonneg_left (hidaWeightSq_mono hr₁ hr hp α) (sq_nonneg _)) hf

/-! ### 2. Weighted dual Hilbert spaces `(FS)_{-r, -p}` and strong dual `(FS)'` -/

/-- The factorial-weighted Hida space of generalized random variables `(FS)'`. -/
abbrev HidaDistSpace : Type := StrongDual ℝ HidaTestSpace

/-- Squared dual-space weight `α! * (Γ(r^(|α|^3) + 1))⁻¹ * (2ℕ)^(-pα)` for `(FS)_{-r, -p}`. -/
noncomputable def hidaDualWeight (r p : ℝ) (α : ℕ →₀ ℕ) : ℝ :=
  (miFact α : ℝ) * (Real.Gamma (r ^ (miLen α ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-p)

theorem hidaDualWeight_def :
    hidaDualWeight = fun r p α ↦
      (miFact α : ℝ) * (Real.Gamma (r ^ (miLen α ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-p) := (rfl)

theorem hidaDualWeight_apply (r p : ℝ) (α : ℕ →₀ ℕ) :
    hidaDualWeight r p α =
      (miFact α : ℝ) * (Real.Gamma (r ^ (miLen α ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-p) := (rfl)

theorem hidaDualWeight_pos {r p : ℝ} (hr : 2 ≤ r) (α : ℕ →₀ ℕ) : 0 < hidaDualWeight r p α := by
  rw [hidaDualWeight_apply]
  have h1 : (0 : ℝ) < (miFact α : ℝ) := Nat.cast_pos.mpr (miFact_pos α)
  have h2 : 0 < Real.Gamma (r ^ (miLen α ^ 3) + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < (twoN α : ℝ) ^ (-p) := twoN_rpow_pos α (-p)
  positivity

theorem hidaDualWeight_nonneg {r p : ℝ} (hr : 2 ≤ r) (α : ℕ →₀ ℕ) : 0 ≤ hidaDualWeight r p α :=
  (hidaDualWeight_pos hr α).le

theorem hidaDualWeight_mul_hidaWeightSq {r p : ℝ} (hr : 2 ≤ r) (α : ℕ →₀ ℕ) :
    hidaDualWeight r p α * hidaWeightSq r p α = (miFact α : ℝ) ^ 2 := by
  rw [hidaDualWeight_apply, hidaWeightSq_apply]
  have hΓ : Real.Gamma (r ^ (miLen α ^ 3) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hN : (twoN α : ℝ) ^ (-p) * (twoN α : ℝ) ^ p = 1 := by
    rw [← twoN_rpow_add_exp, neg_add_cancel, Real.rpow_zero]
  calc (miFact α : ℝ) * (Real.Gamma (r ^ (miLen α ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-p) *
      ((miFact α : ℝ) * Real.Gamma (r ^ (miLen α ^ 3) + 1) * (twoN α : ℝ) ^ p)
      = (miFact α : ℝ) ^ 2 *
          ((Real.Gamma (r ^ (miLen α ^ 3) + 1))⁻¹ * Real.Gamma (r ^ (miLen α ^ 3) + 1)) *
          ((twoN α : ℝ) ^ (-p) * (twoN α : ℝ) ^ p) := by ring
    _ = (miFact α : ℝ) ^ 2 := by rw [inv_mul_cancel₀ hΓ, hN, mul_one, mul_one]

theorem hidaDualWeight_anti {r₁ r₂ p₁ p₂ : ℝ} (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂)
    (α : ℕ →₀ ℕ) : hidaDualWeight r₂ p₂ α ≤ hidaDualWeight r₁ p₁ α := by
  rw [hidaDualWeight_apply, hidaDualWeight_apply]
  have hΓ1 : 0 < Real.Gamma (r₁ ^ (miLen α ^ 3) + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hΓ : (Real.Gamma (r₂ ^ (miLen α ^ 3) + 1))⁻¹ ≤
      (Real.Gamma (r₁ ^ (miLen α ^ 3) + 1))⁻¹ :=
    inv_anti₀ hΓ1 (gamma_rpow_cube_mono hr₁ hr (miLen α))
  have hN : (twoN α : ℝ) ^ (-p₂) ≤ (twoN α : ℝ) ^ (-p₁) :=
    twoN_rpow_mono (neg_le_neg hp)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) hN
    (twoN_rpow_pos α (-p₂)).le (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hΓ1.le))

/-- Membership predicate for the weighted dual Hilbert space `(FS)_{-r, -p}`. -/
def InHidaDistHilbert (r p : ℝ) (b : (ℕ →₀ ℕ) → ℝ) : Prop :=
  Summable (fun α : ℕ →₀ ℕ ↦ (b α) ^ 2 * hidaDualWeight r p α)

theorem inHidaDistHilbert_def :
    InHidaDistHilbert = fun r p b ↦
      Summable (fun α : ℕ →₀ ℕ ↦ (b α) ^ 2 * hidaDualWeight r p α) := (rfl)

@[simp]
theorem inHidaDistHilbert_iff {r p : ℝ} {b : (ℕ →₀ ℕ) → ℝ} :
    InHidaDistHilbert r p b ↔ Summable (fun α : ℕ →₀ ℕ ↦ (b α) ^ 2 * hidaDualWeight r p α) :=
  Iff.rfl

/-- Squared dual Hilbert norm `‖b‖²_{(FS)_{-r, -p}}`. -/
noncomputable def hidaDistNormSq (r p : ℝ) (b : (ℕ →₀ ℕ) → ℝ) : ℝ :=
  ∑' α : ℕ →₀ ℕ, (b α) ^ 2 * hidaDualWeight r p α

theorem hidaDistNormSq_def :
    hidaDistNormSq = fun r p b ↦ ∑' α : ℕ →₀ ℕ, (b α) ^ 2 * hidaDualWeight r p α := (rfl)

@[simp]
theorem hidaDistNormSq_apply (r p : ℝ) (b : (ℕ →₀ ℕ) → ℝ) :
    hidaDistNormSq r p b = ∑' α : ℕ →₀ ℕ, (b α) ^ 2 * hidaDualWeight r p α := (rfl)

theorem hidaDistNormSq_nonneg {r p : ℝ} (hr : 2 ≤ r) (b : (ℕ →₀ ℕ) → ℝ) :
    0 ≤ hidaDistNormSq r p b :=
  tsum_nonneg fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)

/-- Dual Hilbert norm `‖b‖_{(FS)_{-r, -p}} = √(hidaDistNormSq r p b)`. -/
noncomputable def hidaDistNorm (r p : ℝ) (b : (ℕ →₀ ℕ) → ℝ) : ℝ :=
  Real.sqrt (hidaDistNormSq r p b)

theorem hidaDistNorm_def :
    hidaDistNorm = fun r p b ↦ Real.sqrt (hidaDistNormSq r p b) := (rfl)

@[simp]
theorem hidaDistNorm_apply (r p : ℝ) (b : (ℕ →₀ ℕ) → ℝ) :
    hidaDistNorm r p b = Real.sqrt (hidaDistNormSq r p b) := (rfl)

theorem hidaDistNorm_nonneg (r p : ℝ) (b : (ℕ →₀ ℕ) → ℝ) : 0 ≤ hidaDistNorm r p b :=
  Real.sqrt_nonneg _

theorem hidaDistNorm_sq {r p : ℝ} (hr : 2 ≤ r) (b : (ℕ →₀ ℕ) → ℝ) :
    (hidaDistNorm r p b) ^ 2 = hidaDistNormSq r p b :=
  Real.sq_sqrt (hidaDistNormSq_nonneg hr b)

theorem InHidaDistHilbert.mono_r {r₁ r₂ p : ℝ} (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂)
    {b : (ℕ →₀ ℕ) → ℝ} (hb : InHidaDistHilbert r₁ p b) : InHidaDistHilbert r₂ p b :=
  hb.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg (hr₁.trans hr) α))
    fun α ↦ mul_le_mul_of_nonneg_left (hidaDualWeight_anti hr₁ hr le_rfl α) (sq_nonneg _)

theorem InHidaDistHilbert.mono_p {r p q : ℝ} (hr : 2 ≤ r) (hpq : p ≤ q)
    {b : (ℕ →₀ ℕ) → ℝ} (hb : InHidaDistHilbert r p b) : InHidaDistHilbert r q b :=
  hb.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α))
    fun α ↦ mul_le_mul_of_nonneg_left (hidaDualWeight_anti hr le_rfl hpq α) (sq_nonneg _)

theorem hidaDistNorm_le_of_le {r₁ r₂ p₁ p₂ : ℝ} (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂)
    {b : (ℕ →₀ ℕ) → ℝ} (hb : InHidaDistHilbert r₁ p₁ b) :
    hidaDistNorm r₂ p₂ b ≤ hidaDistNorm r₁ p₁ b := by
  rw [hidaDistNorm_apply, hidaDistNorm_apply]
  refine Real.sqrt_le_sqrt ?_
  have hb₂ : InHidaDistHilbert r₂ p₂ b := (hb.mono_r hr₁ hr).mono_p (hr₁.trans hr) hp
  exact hb₂.tsum_le_tsum
    (fun α ↦ mul_le_mul_of_nonneg_left (hidaDualWeight_anti hr₁ hr hp α) (sq_nonneg _)) hb

/-- Chaos coefficient `b_α = ⟨F, H_α⟩ / α!` of a stochastic distribution `F ∈ (FS)'`. -/
noncomputable def hidaDistCoeff (F : HidaDistSpace) (α : ℕ →₀ ℕ) : ℝ :=
  F (hidaBasisTest α) / (miFact α : ℝ)

theorem hidaDistCoeff_def :
    hidaDistCoeff = fun F α ↦ F (hidaBasisTest α) / (miFact α : ℝ) := (rfl)

theorem hidaDistCoeff_apply (F : HidaDistSpace) (α : ℕ →₀ ℕ) :
    hidaDistCoeff F α = F (hidaBasisTest α) / (miFact α : ℝ) := (rfl)

theorem hidaDist_apply_hidaBasisTest (F : HidaDistSpace) (α : ℕ →₀ ℕ) :
    F (hidaBasisTest α) = (miFact α : ℝ) * hidaDistCoeff F α := by
  rw [hidaDistCoeff_apply, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (miFact_ne_zero α)

@[simp]
theorem hidaDistCoeff_zero (α : ℕ →₀ ℕ) : hidaDistCoeff 0 α = 0 := by
  simp [hidaDistCoeff_apply]

@[simp]
theorem hidaDistCoeff_add (F G : HidaDistSpace) (α : ℕ →₀ ℕ) :
    hidaDistCoeff (F + G) α = hidaDistCoeff F α + hidaDistCoeff G α := by
  simp [hidaDistCoeff_apply, add_div]

@[simp]
theorem hidaDistCoeff_neg (F : HidaDistSpace) (α : ℕ →₀ ℕ) :
    hidaDistCoeff (-F) α = -hidaDistCoeff F α := by
  simp [hidaDistCoeff_apply, neg_div]

@[simp]
theorem hidaDistCoeff_sub (F G : HidaDistSpace) (α : ℕ →₀ ℕ) :
    hidaDistCoeff (F - G) α = hidaDistCoeff F α - hidaDistCoeff G α := by
  simp [hidaDistCoeff_apply, sub_div]

@[simp]
theorem hidaDistCoeff_smul (c : ℝ) (F : HidaDistSpace) (α : ℕ →₀ ℕ) :
    hidaDistCoeff (c • F) α = c * hidaDistCoeff F α := by
  simp [hidaDistCoeff_apply, mul_div_assoc]

theorem hasSum_strongDual_apply (F : HidaDistSpace) (f : HidaTestSpace) :
    HasSum (fun α : ℕ →₀ ℕ ↦ (miFact α : ℝ) * hidaDistCoeff F α * f α) (F f) := by
  have h := (KotheSeqSpace.hasSum_smul_single_one f).map F.toLinearMap.toAddMonoidHom F.continuous
  refine h.congr_fun fun α ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← congrFun hidaBasisTest_def α]
  change (miFact α : ℝ) * hidaDistCoeff F α * f α = F (f α • hidaBasisTest α)
  rw [map_smul, smul_eq_mul, hidaDist_apply_hidaBasisTest]
  ring

theorem HidaDistSpace.ext_coeff {F G : HidaDistSpace}
    (h : ∀ α : ℕ →₀ ℕ, hidaDistCoeff F α = hidaDistCoeff G α) : F = G := by
  ext f
  have hF := hasSum_strongDual_apply F f
  have hG := hasSum_strongDual_apply G f
  simp_rw [h] at hF
  exact hF.unique hG

theorem exists_inHidaDistHilbert_of_strongDual (F : HidaDistSpace) :
    ∃ k : ℕ, InHidaDistHilbert ((k + 2 : ℕ) : ℝ) (k : ℝ) (hidaDistCoeff F) := by
  obtain ⟨s, C, -, hbd⟩ := Seminorm.bound_of_continuous
    (KotheSeqSpace.withSeminorms ℝ hidaMatrix 2) (Seminorm.comp (normSeminorm ℝ ℝ) F.toLinearMap)
    (continuous_norm.comp F.continuous)
  let k : ℕ := s.sup id
  have hk_le : ∀ f : HidaTestSpace, |F f| ≤
    (C : ℝ) * KotheSeqSpace.seminorm ℝ hidaMatrix 2 k f := by
    intro f
    have h1 := hbd f
    simp only [Seminorm.comp_apply, coe_normSeminorm, Real.norm_eq_abs,
      ContinuousLinearMap.coe_coe, smul_apply, NNReal.smul_def, smul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.2)
    change (s.sup (KotheSeqSpace.seminorm ℝ hidaMatrix 2)) f ≤ _
    rw [Seminorm.finset_sup_apply]
    have hsup : s.sup (fun i ↦
        (⟨KotheSeqSpace.seminorm ℝ hidaMatrix 2 i f, apply_nonneg _ _⟩ : ℝ≥0)) ≤
        ⟨KotheSeqSpace.seminorm ℝ hidaMatrix 2 k f, apply_nonneg _ _⟩ :=
      Finset.sup_le fun m hm ↦ KotheSeqSpace.monotone_seminorm (Finset.le_sup (f := id) hm) f
    exact NNReal.coe_le_coe.mpr hsup
  refine ⟨k, summable_of_sum_le
    (fun α ↦ mul_nonneg (sq_nonneg _)
      (hidaDualWeight_nonneg (by exact_mod_cast (by omega : 2 ≤ k + 2)) α))
    (c := (C : ℝ) ^ 2) fun t ↦ ?_⟩
  let r : ℝ := ((k + 2 : ℕ) : ℝ)
  let p : ℝ := (k : ℝ)
  have hr : 2 ≤ r := by dsimp only [r]; exact_mod_cast (by omega : 2 ≤ k + 2)
  let c : (ℕ →₀ ℕ) → ℝ := fun α ↦ hidaDistCoeff F α * hidaDualWeight r p α / (miFact α : ℝ)
  let g : HidaTestSpace := ∑ α ∈ t, c α • hidaBasisTest α
  let S : ℝ := ∑ α ∈ t, (hidaDistCoeff F α) ^ 2 * hidaDualWeight r p α
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)
  have hFg : F g = S := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_eq_mul, hidaDist_apply_hidaBasisTest]
    dsimp [c]
    have hne : (miFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (miFact_ne_zero α)
    field_simp [hne]
  have hg_apply : ∀ α : ℕ →₀ ℕ, g α = if α ∈ t then c α else 0 := by
    intro α
    change (∑ β ∈ t, c β • hidaBasisTest β) α = _
    rw [KotheSeqSpace.coe_sum]
    by_cases hα : α ∈ t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα h), Finset.sum_eq_single α]
      · simp [KotheSeqSpace.coe_smul]
      · intro β _ hβα; simp [KotheSeqSpace.coe_smul, hβα.symm]
      · intro h; exact absurd hα h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hne : α ≠ β := fun heq ↦ hα (heq ▸ hβ)
      simp [KotheSeqSpace.coe_smul, hne]
  have hnorm_g : KotheSeqSpace.seminorm ℝ hidaMatrix 2 k g = Real.sqrt S := by
    rw [← hidaTestNorm_nat_eq_seminorm, hidaTestNorm_apply, hidaTestNormSq_apply]
    congr 1
    rw [tsum_eq_sum (s := t)]
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [hg_apply α, ite_eq_left_iff.mpr (fun h ↦ absurd hα h)]
      dsimp [c]
      have hne : (miFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (miFact_ne_zero α)
      have hprod := hidaDualWeight_mul_hidaWeightSq (p := p) hr α
      calc (hidaDistCoeff F α * hidaDualWeight r p α / (miFact α : ℝ)) ^ 2 * hidaWeightSq r p α
          = (hidaDistCoeff F α) ^ 2 * hidaDualWeight r p α *
              (hidaDualWeight r p α * hidaWeightSq r p α / (miFact α : ℝ) ^ 2) := by ring
        _ = (hidaDistCoeff F α) ^ 2 * hidaDualWeight r p α := by
            rw [hprod, div_self (pow_ne_zero 2 hne), mul_one]
    · intro α hα; simp [hg_apply α, hα]
  have hle : S ≤ (C : ℝ) * Real.sqrt S := by
    calc S = F g := hFg.symm
      _ ≤ |F g| := le_abs_self _
      _ ≤ (C : ℝ) * KotheSeqSpace.seminorm ℝ hidaMatrix 2 k g := hk_le g
      _ = (C : ℝ) * Real.sqrt S := by rw [hnorm_g]
  change S ≤ (C : ℝ) ^ 2
  rcases hS_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hsq_le : Real.sqrt S ≤ (C : ℝ) := by
      have hspos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
      nlinarith [Real.mul_self_sqrt hS_nonneg]
    calc S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hS_nonneg).symm
      _ ≤ (C : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg S]

private lemma pairing_summable_and_bound {b f : (ℕ →₀ ℕ) → ℝ} {r p : ℝ} (hr : 2 ≤ r)
    (hb : InHidaDistHilbert r p b) (hf : InHidaTestHilbert r p f) :
    Summable (fun α : ℕ →₀ ℕ ↦ (miFact α : ℝ) * b α * f α) ∧
      |∑' α : ℕ →₀ ℕ, (miFact α : ℝ) * b α * f α| ≤
        hidaDistNorm r p b * hidaTestNorm r p f := by
  let u : (ℕ →₀ ℕ) → ℝ := fun α ↦ |b α| * Real.sqrt (hidaDualWeight r p α)
  let v : (ℕ →₀ ℕ) → ℝ := fun α ↦ |f α| * Real.sqrt (hidaWeightSq r p α)
  have huv : ∀ α, |(miFact α : ℝ) * b α * f α| = u α * v α := by
    intro α
    dsimp [u, v]
    have hprod : Real.sqrt (hidaDualWeight r p α) * Real.sqrt (hidaWeightSq r p α) =
        (miFact α : ℝ) := by
      rw [← Real.sqrt_mul (hidaDualWeight_nonneg hr α), hidaDualWeight_mul_hidaWeightSq hr α,
        Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (miFact α : ℝ) * |b α| * |f α|
        = (Real.sqrt (hidaDualWeight r p α) * Real.sqrt (hidaWeightSq r p α)) * |b α| * |f α| := by
          rw [hprod]
      _ = |b α| * Real.sqrt (hidaDualWeight r p α) * (|f α| * Real.sqrt (hidaWeightSq r p α)) := by
          ring
  have hu2 : ∀ α, (u α) ^ 2 = (b α) ^ 2 * hidaDualWeight r p α := fun α ↦ by
    dsimp [u]; rw [mul_pow, sq_abs, Real.sq_sqrt (hidaDualWeight_nonneg hr α)]
  have hv2 : ∀ α, (v α) ^ 2 = (f α) ^ 2 * hidaWeightSq r p α := fun α ↦ by
    dsimp [v]; rw [mul_pow, sq_abs, Real.sq_sqrt (hidaWeightSq_nonneg hr α)]
  have habs_sum : Summable (fun α ↦ |(miFact α : ℝ) * b α * f α|) := by
    refine ((hb.add hf).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun α ↦ ?_
    rw [huv α, ← hu2 α, ← hv2 α]
    nlinarith [sq_nonneg (u α - v α)]
  have hnorm_sum : Summable (fun α ↦ ‖(miFact α : ℝ) * b α * f α‖) := by
    simpa only [Real.norm_eq_abs] using habs_sum
  have hsum : Summable (fun α ↦ (miFact α : ℝ) * b α * f α) := habs_sum.of_abs
  refine ⟨hsum, ?_⟩
  refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  simp_rw [Real.norm_eq_abs, huv] at hnorm_sum ⊢
  refine hnorm_sum.tsum_le_of_sum_le fun s ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have hsu : ∑ α ∈ s, (u α) ^ 2 ≤ hidaDistNormSq r p b := by
    simp_rw [hu2]
    exact hb.sum_le_tsum s fun α _ ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)
  have hsv : ∑ α ∈ s, (v α) ^ 2 ≤ hidaTestNormSq r p f := by
    simp_rw [hv2]
    exact hf.sum_le_tsum s fun α _ ↦ mul_nonneg (sq_nonneg _) (hidaWeightSq_nonneg hr α)
  have hnonneg_sum : 0 ≤ ∑ α ∈ s, u α * v α :=
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hsq : (∑ α ∈ s, u α * v α) ^ 2 ≤ (hidaDistNorm r p b * hidaTestNorm r p f) ^ 2 := by
    rw [mul_pow, hidaDistNorm_sq hr b, hidaTestNorm_sq hr f]
    exact hcs.trans (mul_le_mul hsu hsv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (hidaDistNormSq_nonneg hr b))
  rw [← Real.sqrt_sq hnonneg_sum,
    ← Real.sqrt_sq (mul_nonneg (hidaDistNorm_nonneg r p b) (hidaTestNorm_nonneg r p f))]
  exact Real.sqrt_le_sqrt hsq

/-- Construct a distribution in `(FS)'` from a coefficient sequence in `(FS)_{-r, -p}`. -/
noncomputable def hidaDistOfCoeff (b : (ℕ →₀ ℕ) → ℝ) {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    (hb : InHidaDistHilbert r p b) : HidaDistSpace :=
  let L : HidaTestSpace →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑' α : ℕ →₀ ℕ, (miFact α : ℝ) * b α * f α
      map_add' := fun f g ↦ by
        have hf := (pairing_summable_and_bound hr hb (inHidaTestHilbert_of_hidaTestSpace f hr hp)).1
        have hg := (pairing_summable_and_bound hr hb (inHidaTestHilbert_of_hidaTestSpace g hr hp)).1
        simp_rw [KotheSeqSpace.coe_add, mul_add]
        exact hf.tsum_add hg
      map_smul' := fun c f ↦ by
        simp only [KotheSeqSpace.coe_smul, smul_eq_mul, RingHom.id_apply]
        simp_rw [show ∀ α, (miFact α : ℝ) * b α * (c * f α) = c * ((miFact α : ℝ) * b α * f α)
          by intro α; ring]
        exact tsum_mul_left }
  { toLinearMap := L
    cont := by
      let k : ℕ := max ⌈r⌉₊ ⌈p⌉₊
      have hrk : r ≤ ((k + 2 : ℕ) : ℝ) := by
        have : r ≤ (k : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast le_max_left ⌈r⌉₊ ⌈p⌉₊)
        push_cast; linarith
      have hpk : p ≤ (k : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast le_max_right ⌈r⌉₊ ⌈p⌉₊)
      refine (KotheSeqSpace.withSeminorms ℝ hidaMatrix 2).continuous_of_isBounded
        (norm_withSeminorms ℝ ℝ) L fun _ ↦
          ⟨{k}, ⟨hidaDistNorm r p b, hidaDistNorm_nonneg r p b⟩, ?_⟩
      intro f
      simp only [Seminorm.comp_apply, coe_normSeminorm, Real.norm_eq_abs, Finset.sup_singleton]
      have hbd := (pairing_summable_and_bound hr hb (inHidaTestHilbert_of_hidaTestSpace f hr hp)).2
      refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (hidaDistNorm_nonneg r p b))
      rw [← hidaTestNorm_nat_eq_seminorm k f]
      exact hidaTestNorm_le_of_le hr hrk hpk
        (inHidaTestHilbert_of_hidaTestSpace f (by exact_mod_cast (by omega : 2 ≤ k + 2))
          (Nat.cast_nonneg k)) }

theorem hidaDistOfCoeff_apply (b : (ℕ →₀ ℕ) → ℝ) {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    (hb : InHidaDistHilbert r p b) (f : HidaTestSpace) :
    hidaDistOfCoeff b hr hp hb f = ∑' α : ℕ →₀ ℕ, (miFact α : ℝ) * b α * f α := (rfl)

theorem abs_hidaDistOfCoeff_apply_le (b : (ℕ →₀ ℕ) → ℝ) {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    (hb : InHidaDistHilbert r p b) (f : HidaTestSpace) :
    |hidaDistOfCoeff b hr hp hb f| ≤ hidaDistNorm r p b * hidaTestNorm r p f :=
  (pairing_summable_and_bound hr hb (inHidaTestHilbert_of_hidaTestSpace f hr hp)).2

@[simp]
theorem hidaDistCoeff_hidaDistOfCoeff (b : (ℕ →₀ ℕ) → ℝ) {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    (hb : InHidaDistHilbert r p b) :
    hidaDistCoeff (hidaDistOfCoeff b hr hp hb) = b := by
  funext α
  rw [hidaDistCoeff_apply, hidaDistOfCoeff_apply]
  rw [tsum_eq_single α]
  · rw [hidaBasisTest_apply_self, mul_one, mul_div_cancel_left₀]
    exact Nat.cast_ne_zero.mpr (miFact_ne_zero α)
  · intro β hβ; rw [hidaBasisTest_apply_ne hβ, mul_zero]

/-- The `α`-th chaos basis distribution `H_α ∈ (FS)'`, acting by `f ↦ α! * f α`. -/
noncomputable def hidaBasisDist (α : ℕ →₀ ℕ) : HidaDistSpace :=
  (miFact α : ℝ) • KotheSeqSpace.coordCLM α

theorem hidaBasisDist_def :
    hidaBasisDist = fun α ↦ ((miFact α : ℝ) • KotheSeqSpace.coordCLM α : HidaDistSpace) := (rfl)

@[simp]
theorem hidaBasisDist_apply (α : ℕ →₀ ℕ) (f : HidaTestSpace) :
    hidaBasisDist α f = (miFact α : ℝ) * f α := by
  simp [hidaBasisDist_def, KotheSeqSpace.coordCLM_apply]

@[simp]
theorem hidaDistCoeff_hidaBasisDist (α : ℕ →₀ ℕ) :
    hidaDistCoeff (hidaBasisDist α) = Pi.single α 1 := by
  funext β
  rw [hidaDistCoeff_apply, hidaBasisDist_apply, hidaBasisTest_apply]
  by_cases h : β = α
  · subst h
    simp [miFact_ne_zero]
  · rw [Pi.single_eq_of_ne h, ite_eq_right_iff.mpr (fun hab ↦ absurd hab.symm h),
      mul_zero, zero_div]

/-! ### 3. Gel'fand triple `(FS) ⊂ L²(Ω, μ) ⊂ (FS)'` -/

/-- Orthogonal chaos basis element `H_α = √(α!) • e_α` in `L²(Ω, μ)`. -/
noncomputable def hidaHermiteLp (α : ℕ →₀ ℕ) : Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure :=
  Real.sqrt (miFact α : ℝ) • ProbabilityTheory.wienerHermiteBasis α

theorem hidaHermiteLp_def :
    hidaHermiteLp = fun α ↦
      Real.sqrt (miFact α : ℝ) • ProbabilityTheory.wienerHermiteBasis α := (rfl)

theorem inner_hidaHermiteLp (α β : ℕ →₀ ℕ) :
    inner ℝ (hidaHermiteLp α) (hidaHermiteLp β) = if α = β then (miFact α : ℝ) else 0 := by
  rw [hidaHermiteLp_def, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp ProbabilityTheory.wienerHermiteBasis.orthonormal α β]
  simp only [conj_trivial]
  split_ifs with h
  · subst h; rw [mul_one, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · simp

theorem norm_hidaHermiteLp (α : ℕ →₀ ℕ) :
    ‖hidaHermiteLp α‖ = Real.sqrt (miFact α : ℝ) := by
  rw [hidaHermiteLp_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ProbabilityTheory.wienerHermiteBasis.orthonormal.1 α, mul_one]

private lemma memℓp_hidaTestToL2 (f : HidaTestSpace) :
    Memℓp (fun α : ℕ →₀ ℕ ↦ f α * Real.sqrt (miFact α : ℝ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hf := inHidaTestHilbert_of_hidaTestSpace f le_rfl le_rfl
  refine hf.of_nonneg_of_le (fun _ ↦ by positivity) fun α ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (miFact_le_hidaWeightSq le_rfl le_rfl α) (sq_nonneg _)

/-- Continuous linear embedding `(FS) ↪ L²(Ω, μ)` sending `f ↦ ∑_α f_α H_α`. -/
noncomputable def hidaTestToL2 :
    HidaTestSpace →L[ℝ] Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure :=
  let toL2Seq : HidaTestSpace →ₗ[ℝ] lp (fun _ : ℕ →₀ ℕ ↦ ℝ) 2 :=
    { toFun := fun f ↦ ⟨fun α ↦ f α * Real.sqrt (miFact α : ℝ), memℓp_hidaTestToL2 f⟩
      map_add' := fun f g ↦ by
        ext α; simp only [lp.coeFn_add, KotheSeqSpace.coe_add]; rw [add_mul]; rfl
      map_smul' := fun c f ↦ by
        ext α; simp only [lp.coeFn_smul, KotheSeqSpace.coe_smul, smul_eq_mul]; rw [mul_assoc]; rfl }
  let L : HidaTestSpace →ₗ[ℝ] Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure :=
    ProbabilityTheory.wienerHermiteBasis.repr.symm.toLinearMap.comp toL2Seq
  { toLinearMap := L
    cont := by
      refine (KotheSeqSpace.withSeminorms ℝ hidaMatrix 2).continuous_of_isBounded
        (norm_withSeminorms ℝ _) L fun _ ↦ ⟨{0}, 1, fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton, one_smul]
      change ‖ProbabilityTheory.wienerHermiteBasis.repr.symm (toL2Seq f)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map,
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        ← hidaTestNorm_nat_eq_seminorm 0 f, hidaTestNorm_apply, hidaTestNormSq_apply,
        Real.sqrt_eq_rpow]
      have hcoe : ∀ α : ℕ →₀ ℕ, (toL2Seq f) α = f α * Real.sqrt (miFact α : ℝ) := fun _ ↦ rfl
      simp_rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hcoe]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ sq_nonneg _) ?_ (by norm_num)
      have hf : Summable (fun α : ℕ →₀ ℕ ↦
          (f α) ^ 2 * hidaWeightSq ((0 + 2 : ℕ) : ℝ) ((0 : ℕ) : ℝ) α) :=
        inHidaTestHilbert_iff.mp
          (inHidaTestHilbert_of_hidaTestSpace f (by norm_num) (Nat.cast_nonneg 0))
      have hsum : Summable (fun α : ℕ →₀ ℕ ↦ (f α * Real.sqrt (miFact α : ℝ)) ^ 2) := by
        refine hf.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun α ↦ ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (miFact_le_hidaWeightSq (r := ((0 + 2 : ℕ) : ℝ)) (p := ((0 : ℕ) : ℝ))
            (by norm_num) (Nat.cast_nonneg 0) α)
          (sq_nonneg _)
      exact hsum.tsum_le_tsum (fun α ↦ by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (miFact_le_hidaWeightSq (r := ((0 + 2 : ℕ) : ℝ)) (p := ((0 : ℕ) : ℝ))
            (by norm_num) (Nat.cast_nonneg 0) α)
          (sq_nonneg _))
        hf }

theorem repr_hidaTestToL2 (f : HidaTestSpace) (α : ℕ →₀ ℕ) :
    ProbabilityTheory.wienerHermiteBasis.repr (hidaTestToL2 f) α =
      f α * Real.sqrt (miFact α : ℝ) := by
  change ProbabilityTheory.wienerHermiteBasis.repr
      (ProbabilityTheory.wienerHermiteBasis.repr.symm
        ⟨fun β ↦ f β * Real.sqrt (miFact β : ℝ), memℓp_hidaTestToL2 f⟩) α = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem hidaTestToL2_hidaBasisTest (α : ℕ →₀ ℕ) :
    hidaTestToL2 (hidaBasisTest α) = hidaHermiteLp α := by
  apply ProbabilityTheory.wienerHermiteBasis.repr.injective
  ext β
  rw [repr_hidaTestToL2, hidaBasisTest_apply, hidaHermiteLp_def, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · simp

theorem inner_hidaTestToL2_hidaHermiteLp (f : HidaTestSpace) (α : ℕ →₀ ℕ) :
    inner ℝ (hidaTestToL2 f) (hidaHermiteLp α) = (miFact α : ℝ) * f α := by
  rw [hidaHermiteLp_def, inner_smul_right, real_inner_comm,
    ← ProbabilityTheory.wienerHermiteBasis.repr_apply_apply, repr_hidaTestToL2]
  calc Real.sqrt (miFact α : ℝ) * (f α * Real.sqrt (miFact α : ℝ))
      = (Real.sqrt (miFact α : ℝ) * Real.sqrt (miFact α : ℝ)) * f α := by ring
    _ = (miFact α : ℝ) * f α := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem norm_hidaTestToL2_le (f : HidaTestSpace) :
    ‖hidaTestToL2 f‖ ≤ KotheSeqSpace.seminorm ℝ hidaMatrix 2 0 f := by
  rw [← ProbabilityTheory.wienerHermiteBasis.repr.norm_map,
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
    ← hidaTestNorm_nat_eq_seminorm 0 f, hidaTestNorm_apply, hidaTestNormSq_apply,
    Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, repr_hidaTestToL2]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ sq_nonneg _) ?_ (by norm_num)
  have hf : Summable (fun α : ℕ →₀ ℕ ↦
      (f α) ^ 2 * hidaWeightSq ((0 + 2 : ℕ) : ℝ) ((0 : ℕ) : ℝ) α) :=
    inHidaTestHilbert_iff.mp
      (inHidaTestHilbert_of_hidaTestSpace f (by norm_num) (Nat.cast_nonneg 0))
  have hsum : Summable (fun α : ℕ →₀ ℕ ↦ (f α * Real.sqrt (miFact α : ℝ)) ^ 2) := by
    refine hf.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun α ↦ ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (miFact_le_hidaWeightSq (r := ((0 + 2 : ℕ) : ℝ)) (p := ((0 : ℕ) : ℝ))
        (by norm_num) (Nat.cast_nonneg 0) α)
      (sq_nonneg _)
  exact hsum.tsum_le_tsum (fun α ↦ by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (miFact_le_hidaWeightSq (r := ((0 + 2 : ℕ) : ℝ)) (p := ((0 : ℕ) : ℝ))
        (by norm_num) (Nat.cast_nonneg 0) α)
      (sq_nonneg _))
    hf

theorem hidaTestToL2_injective : Function.Injective hidaTestToL2 := by
  intro f g hfg
  apply KotheSeqSpace.ext_of_forall
  intro α
  have h := congrArg (fun x ↦ ProbabilityTheory.wienerHermiteBasis.repr x α) hfg
  rw [repr_hidaTestToL2, repr_hidaTestToL2] at h
  have hne : Real.sqrt (miFact α : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (miFact_pos α))).ne'
  exact mul_right_cancel₀ hne h

theorem denseRange_hidaTestToL2 : DenseRange hidaTestToL2 := by
  change Dense (Set.range
    (hidaTestToL2 : HidaTestSpace →ₗ[ℝ] Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure))
  rw [← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff]
  refine le_antisymm ?_ bot_le
  rw [← ProbabilityTheory.orthogonal_span_range_wienerHermiteLp_eq_bot]
  refine Submodule.orthogonal_le ?_
  refine le_trans ?_ (Submodule.le_topologicalClosure _)
  rw [Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  rw [← ProbabilityTheory.coe_wienerHermiteBasis]
  have hne : Real.sqrt (miFact α : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (miFact_pos α))).ne'
  refine ⟨(Real.sqrt (miFact α : ℝ))⁻¹ • hidaBasisTest α, ?_⟩
  change hidaTestToL2 ((Real.sqrt (miFact α : ℝ))⁻¹ • hidaBasisTest α) = _
  rw [map_smul, hidaTestToL2_hidaBasisTest, hidaHermiteLp_def, smul_smul, inv_mul_cancel₀ hne,
    one_smul]

/-- Continuous linear embedding `L²(Ω, μ) ↪ (FS)'` via the `L²` inner product. -/
noncomputable def l2ToHidaDist :
    Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure →L[ℝ] HidaDistSpace :=
  (ContinuousLinearMap.precomp ℝ hidaTestToL2).comp
    { toLinearMap :=
        (InnerProductSpace.toDual ℝ (Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure)).toLinearMap
      cont :=
        (InnerProductSpace.toDual ℝ (Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure)).continuous }

@[simp]
theorem l2ToHidaDist_apply (F : Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure) (f : HidaTestSpace) :
    l2ToHidaDist F f = inner ℝ F (hidaTestToL2 f) := by
  rw [l2ToHidaDist, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply]
  change (InnerProductSpace.toDual ℝ (Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure) F)
      (hidaTestToL2 f) =
    inner ℝ F (hidaTestToL2 f)
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), LinearIsometryEquiv.symm_apply_apply]

theorem l2ToHidaDist_hidaHermiteLp (α : ℕ →₀ ℕ) :
    l2ToHidaDist (hidaHermiteLp α) = hidaBasisDist α := by
  ext f
  rw [l2ToHidaDist_apply, real_inner_comm, inner_hidaTestToL2_hidaHermiteLp, hidaBasisDist_apply]

@[simp]
theorem hidaDistCoeff_l2ToHidaDist_hidaTestToL2 (f : HidaTestSpace) (α : ℕ →₀ ℕ) :
    hidaDistCoeff (l2ToHidaDist (hidaTestToL2 f)) α = f α := by
  rw [hidaDistCoeff_apply, l2ToHidaDist_apply, hidaTestToL2_hidaBasisTest,
    inner_hidaTestToL2_hidaHermiteLp, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (miFact_ne_zero α)

theorem l2ToHidaDist_injective : Function.Injective l2ToHidaDist := by
  intro F G hFG
  have hzero : ∀ f : HidaTestSpace, inner ℝ (F - G) (hidaTestToL2 f) = 0 := fun f ↦ by
    rw [inner_sub_left, ← l2ToHidaDist_apply, ← l2ToHidaDist_apply, hFG, sub_self]
  have hall : ∀ H : Lp ℝ 2 ProbabilityTheory.wienerSeqMeasure, inner ℝ (F - G) H = 0 :=
    fun H ↦ denseRange_hidaTestToL2.induction_on H
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hzero
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (F - G)))

/-! ### 4. Nuclearity of `(FS)` and `(FS)'` -/

private lemma hidaMatrix_ratio_le (k : ℕ) (α : ℕ →₀ ℕ) :
    hidaMatrix α k / hidaMatrix α (k + 4) ≤ (twoN α : ℝ) ^ (-2 : ℝ) := by
  have hpos : 0 < hidaMatrix α (k + 4) := hidaMatrix_pos α (k + 4)
  have hnn : 0 ≤ hidaMatrix α k / hidaMatrix α (k + 4) :=
    div_nonneg (hidaMatrix_pos α k).le hpos.le
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (twoN_rpow_pos α (-2)).le]
  refine Real.sqrt_le_sqrt ?_
  rw [div_pow, hidaMatrix_sq, hidaMatrix_sq, hidaWeightSq_apply, hidaWeightSq_apply]
  have hf : (0 : ℝ) < (miFact α : ℝ) := Nat.cast_pos.mpr (miFact_pos α)
  have hΓk : 0 < Real.Gamma (((k + 2 : ℕ) : ℝ) ^ (miLen α ^ 3) + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hΓ4 : 0 < Real.Gamma (((k + 4 + 2 : ℕ) : ℝ) ^ (miLen α ^ 3) + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hΓle : Real.Gamma (((k + 2 : ℕ) : ℝ) ^ (miLen α ^ 3) + 1) ≤
      Real.Gamma (((k + 4 + 2 : ℕ) : ℝ) ^ (miLen α ^ 3) + 1) :=
    gamma_rpow_cube_mono (by exact_mod_cast (by omega : 2 ≤ k + 2))
      (by exact_mod_cast (by omega : k + 2 ≤ k + 4 + 2)) (miLen α)
  have hN : (twoN α : ℝ) ^ (k : ℝ) / (twoN α : ℝ) ^ ((k + 4 : ℕ) : ℝ) =
      ((twoN α : ℝ) ^ (-2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_sub (Nat.cast_pos.mpr (twoN_pos α)), ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring
  calc (miFact α : ℝ) * Real.Gamma (((k + 2 : ℕ) : ℝ) ^ (miLen α ^ 3) + 1) *
        (twoN α : ℝ) ^ (k : ℝ) /
      ((miFact α : ℝ) * Real.Gamma (((k + 4 + 2 : ℕ) : ℝ) ^ (miLen α ^ 3) + 1) *
        (twoN α : ℝ) ^ ((k + 4 : ℕ) : ℝ))
      = (Real.Gamma (((k + 2 : ℕ) : ℝ) ^ (miLen α ^ 3) + 1) /
          Real.Gamma (((k + 4 + 2 : ℕ) : ℝ) ^ (miLen α ^ 3) + 1)) *
        ((twoN α : ℝ) ^ (k : ℝ) / (twoN α : ℝ) ^ ((k + 4 : ℕ) : ℝ)) := by
        field_simp [hf.ne', hΓ4.ne', (twoN_rpow_pos α ((k + 4 : ℕ) : ℝ)).ne']
    _ ≤ 1 * ((twoN α : ℝ) ^ (-2 : ℝ)) ^ 2 := by
        rw [hN]
        exact mul_le_mul_of_nonneg_right ((div_le_one hΓ4).mpr hΓle) (sq_nonneg _)
    _ = ((twoN α : ℝ) ^ (-2 : ℝ)) ^ 2 := one_mul _

/-- The factorial-weighted Hida test space `(FS)` is nuclear. -/
theorem isNuclearSpace_hidaTestSpace : IsNuclearSpace ℝ HidaTestSpace := by
  refine IsNuclearSpace.of_withSeminorms (KotheSeqSpace.withSeminorms ℝ hidaMatrix 2)
    KotheSeqSpace.monotone_seminorm.directed_le fun k ↦ ?_
  have hij : KotheSeqSpace.seminorm ℝ hidaMatrix 2 k ≤
      (1 : ℝ≥0) • KotheSeqSpace.seminorm ℝ hidaMatrix 2 (k + 4) := by
    rw [one_smul]; exact KotheSeqSpace.monotone_seminorm (by omega)
  refine ⟨k + 4, 1, hij, ?_⟩
  rw [TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum]
  have : Infinite (ℕ →₀ ℕ) := Infinite.of_injective (fun n ↦ Finsupp.single n 1) fun m n h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f m) h
    by_contra hne
    simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
  let e : ℕ ≃ (ℕ →₀ ℕ) := (Denumerable.ofEncodableOfInfinite (ℕ →₀ ℕ)).eqv.symm
  let p := KotheSeqSpace.seminorm ℝ hidaMatrix 2 k
  let q := KotheSeqSpace.seminorm ℝ hidaMatrix 2 (k + 4)
  let a' : (ℕ →₀ ℕ) → ℝ := fun α ↦ hidaMatrix α k / hidaMatrix α (k + 4)
  let u' : (ℕ →₀ ℕ) → StrongDual ℝ q.LocalCompletion := fun α ↦
    q.localCompletionLift (hidaMatrix α (k + 4) • (KotheSeqSpace.coordCLM α).toLinearMap) 1
      fun x ↦ by
        simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          KotheSeqSpace.coordCLM_apply, smul_eq_mul, one_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (hidaMatrix_pos α (k + 4))]
        rw [mul_comm]
        exact KotheSeqSpace.norm_coord_mul_le_seminorm (k + 4) x α
  let y' : (ℕ →₀ ℕ) → p.LocalCompletion := fun α ↦
    (hidaMatrix α k)⁻¹ • p.toLocalCompletion (hidaBasisTest α)
  have ha_sum : Summable (fun n : ℕ ↦ ‖a' (e n)‖) := by
    refine (Equiv.summable_iff e (f := fun α ↦ ‖a' α‖)).mpr ?_
    refine (summable_twoN_rpow_neg (by norm_num : (1 : ℝ) < 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun α ↦ ?_
    rw [Real.norm_of_nonneg (div_nonneg (hidaMatrix_pos α k).le (hidaMatrix_pos α (k + 4)).le)]
    exact hidaMatrix_ratio_le k α
  have hu_le : ∀ n : ℕ, ‖u' (e n)‖ ≤ 1 := fun n ↦
    Seminorm.norm_localCompletionLift_le q _ 1 zero_le_one _
  have hy_le : ∀ n : ℕ, ‖y' (e n)‖ ≤ 1 := fun n ↦ by
    dsimp [y']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hidaMatrix_pos (e n) k).le),
      Seminorm.norm_toLocalCompletion, seminorm_hidaBasisTest,
      inv_mul_cancel₀ (hidaMatrix_pos (e n) k).ne']
  refine ⟨fun n ↦ a' (e n), fun n ↦ u' (e n), fun n ↦ y' (e n), ha_sum, hu_le, hy_le, ?_⟩
  have hterm_norm : ∀ (x : q.LocalCompletion) (n : ℕ),
      ‖a' (e n) • u' (e n) x • y' (e n)‖ ≤ ‖a' (e n)‖ * ‖x‖ := fun x n ↦ by
    rw [norm_smul, norm_smul]
    have h1 : ‖u' (e n) x‖ ≤ ‖x‖ := by
      simpa using (u' (e n)).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right (hu_le n) (norm_nonneg x))
    have h2 : ‖u' (e n) x‖ * ‖y' (e n)‖ ≤ ‖x‖ :=
      (mul_le_mul_of_nonneg_left (hy_le n) (norm_nonneg _)).trans (by simpa using h1)
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have hsumm_norm : ∀ x : q.LocalCompletion,
      Summable (fun n : ℕ ↦ ‖a' (e n) • u' (e n) x • y' (e n)‖) := fun x ↦
    (ha_sum.mul_right ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_norm x)
  have hsumm : ∀ x : q.LocalCompletion,
      Summable (fun n : ℕ ↦ a' (e n) • u' (e n) x • y' (e n)) := fun x ↦
    Summable.of_norm (hsumm_norm x)
  let g : q.LocalCompletion → p.LocalCompletion :=
    fun x ↦ ∑' n : ℕ, a' (e n) • u' (e n) x • y' (e n)
  have hg_cont : Continuous g := by
    let K : ℝ≥0 := ⟨∑' n : ℕ, ‖a' (e n)‖, tsum_nonneg fun _ ↦ norm_nonneg _⟩
    refine LipschitzWith.continuous (K := K)
      (LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : g x₁ - g x₂ = ∑' n : ℕ, a' (e n) • u' (e n) (x₁ - x₂) • y' (e n) := by
      dsimp [g]
      rw [← (hsumm x₁).tsum_sub (hsumm x₂)]
      refine tsum_congr fun n ↦ ?_
      rw [map_sub, sub_smul, smul_sub]
    rw [hsub]
    refine (norm_tsum_le_tsum_norm (hsumm_norm (x₁ - x₂))).trans ?_
    change ∑' n : ℕ, ‖a' (e n) • u' (e n) (x₁ - x₂) • y' (e n)‖ ≤
      (∑' n : ℕ, ‖a' (e n)‖) * ‖x₁ - x₂‖
    rw [← tsum_mul_right]
    exact (hsumm_norm (x₁ - x₂)).tsum_le_tsum (hterm_norm (x₁ - x₂)) (ha_sum.mul_right _)
  intro x
  suffices hgx : g x = Seminorm.localLinking hij x by
    rw [← hgx]; exact (hsumm x).hasSum
  refine Seminorm.localCompletionInduction x
    (isClosed_eq hg_cont (Seminorm.localLinking hij).continuous) fun f ↦ ?_
  rw [Seminorm.localLinking_apply_toLocalCompletion]
  have hhas_f : HasSum (fun α : ℕ →₀ ℕ ↦ p.toLocalCompletion (f α • hidaBasisTest α))
      (p.toLocalCompletion f) :=
    (KotheSeqSpace.hasSum_smul_single_one f).map p.toLocalCompletion.toAddMonoidHom
      (Seminorm.continuous_toLocalCompletion
        ((KotheSeqSpace.withSeminorms ℝ hidaMatrix 2).continuous_seminorm k))
  have hhas_e : HasSum (fun n : ℕ ↦ a' (e n) • u' (e n) (q.toLocalCompletion f) • y' (e n))
      (p.toLocalCompletion f) := by
    have hhas_f' := (Equiv.hasSum_iff e).mpr hhas_f
    refine hhas_f'.congr_fun fun n ↦ ?_
    dsimp only [a', u', y', Function.comp_apply]
    rw [Seminorm.localCompletionLift_apply_toLocalCompletion,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, KotheSeqSpace.coordCLM_apply,
      smul_eq_mul, map_smul, smul_smul, smul_smul]
    congr 1
    have hk1 : hidaMatrix (e n) k ≠ 0 := (hidaMatrix_pos (e n) k).ne'
    have hk4 : hidaMatrix (e n) (k + 4) ≠ 0 := (hidaMatrix_pos (e n) (k + 4)).ne'
    calc (hidaMatrix (e n) k / hidaMatrix (e n) (k + 4)) *
          (hidaMatrix (e n) (k + 4) * f (e n)) * (hidaMatrix (e n) k)⁻¹
        = (hidaMatrix (e n) k * (hidaMatrix (e n) k)⁻¹) *
            ((hidaMatrix (e n) (k + 4))⁻¹ * hidaMatrix (e n) (k + 4)) * f (e n) := by ring
      _ = f (e n) := by rw [mul_inv_cancel₀ hk1, inv_mul_cancel₀ hk4, one_mul, one_mul]
  exact hhas_e.tsum_eq

/-- The strong dual `(FS)'` of the nuclear Fréchet space `(FS)` is nuclear. -/
theorem isNuclearSpace_hidaDistSpace : IsNuclearSpace ℝ HidaDistSpace := by
  have : IsNuclearSpace ℝ HidaTestSpace := isNuclearSpace_hidaTestSpace
  exact IsNuclearSpace.strongDual_of_isFrechetSpace

end Papers.arxiv_2303_07348
