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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entire Functions and Lorch Derivatives on Commutative Banach Algebras

This module formalizes Subsection 0.3 of Levajković, Pilipović, Seleši, and Žigić,
*Stochastic evolution equations with Wick-analytic nonlinearities* (`arXiv:2303.07348`):

1. **Lorch derivative (Definition 1.3)**: `HasAlgebraDerivAt Φ d u₀`, `IsAlgebraAnalyticAt Φ u₀`,
   and `IsEntireAlgebraFn Φ` on a commutative unital real Banach algebra `X`, equivalence with the
   Fréchet derivative along multiplication by `d`, uniqueness, linearity, and the chain rule for
   `C^1` curves `u : ℝ → X`.
2. **Entire power series**: `IsEntireCoeffSeq a`, `entireEval a`, `derivCoeff a k`,
   `divFactDerivCoeff a k`, `entireDeriv a k`, termwise differentiability via a direct quadratic
   Taylor remainder bound (`hasAlgebraDerivAt_entireEval`, `isEntireAlgebraFn_entireEval`), and
   `C^1` composition on `[0, T]`.
3. **Real majorant function `φ` and compact derivative bound**: `majorantCoeff a`, `majorantEval a`,
   `majorantDeriv a k`, norm domination, monotonicity, the factorial-power bound for `k ≥ 1`, and
   sharp counterexamples explaining `k ≥ 1` and the `(n + k)! / n!` factor in `derivCoeff`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_07348

open scoped Topology
open Filter Set

section LorchDerivative

/-- Lorch (algebra) derivative `HasAlgebraDerivAt Φ d u₀` on a normed commutative ring `X`. -/
def HasAlgebraDerivAt {X : Type*} [NormedCommRing X] (Φ : X → X) (d u₀ : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u : X, ‖u - u₀‖ < δ → u ≠ u₀ → ‖Φ u - Φ u₀ - (u - u₀) * d‖ < ε * ‖u - u₀‖

theorem hasAlgebraDerivAt_def {X : Type*} [NormedCommRing X] :
    HasAlgebraDerivAt (X := X) = fun Φ d u₀ ↦ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u : X, ‖u - u₀‖ < δ → u ≠ u₀ → ‖Φ u - Φ u₀ - (u - u₀) * d‖ < ε * ‖u - u₀‖ := (rfl)

/-- Characterization of `HasAlgebraDerivAt` in terms of its `ε`–`δ` definition. -/
theorem hasAlgebraDerivAt_iff {X : Type*} [NormedCommRing X] {Φ : X → X} {d u₀ : X} :
    HasAlgebraDerivAt Φ d u₀ ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u : X, ‖u - u₀‖ < δ → u ≠ u₀ → ‖Φ u - Φ u₀ - (u - u₀) * d‖ < ε * ‖u - u₀‖ := Iff.rfl

section
variable {X : Type*} [NormedCommRing X] [NormedAlgebra ℝ X]

/-- Equivalence between `HasAlgebraDerivAt Φ d u₀` and Fréchet differentiability with
derivative `(ContinuousLinearMap.mul ℝ X).flip d`. -/
theorem hasAlgebraDerivAt_iff_hasFDerivAt {Φ : X → X} {d u₀ : X} :
    HasAlgebraDerivAt Φ d u₀ ↔
      HasFDerivAt Φ ((ContinuousLinearMap.mul ℝ X).flip d) u₀ := by
  rw [hasAlgebraDerivAt_iff, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  refine ⟨fun h c hc ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := h c hc
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun u hu ↦ ?_⟩
    rcases eq_or_ne u u₀ with rfl | hne
    · simp
    · exact (hbound u (dist_eq_norm u u₀ ▸ hu) hne).le
  · obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp (h (half_pos hε))
    refine ⟨δ, hδ, fun u hu hne ↦ ?_⟩
    have hle : ‖Φ u - Φ u₀ - (u - u₀) * d‖ ≤ (ε / 2) * ‖u - u₀‖ := by
      simpa [dist_eq_norm, mul_comm] using hbound (mem_ball_iff_norm.mpr hu)
    exact hle.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

/-- Project `HasAlgebraDerivAt` to `HasFDerivAt`. -/
theorem HasAlgebraDerivAt.hasFDerivAt {Φ : X → X} {d u₀ : X} (h : HasAlgebraDerivAt Φ d u₀) :
    HasFDerivAt Φ ((ContinuousLinearMap.mul ℝ X).flip d) u₀ :=
  hasAlgebraDerivAt_iff_hasFDerivAt.mp h

/-- A map with an algebra derivative at `u₀` is continuous at `u₀`. -/
theorem HasAlgebraDerivAt.continuousAt {Φ : X → X} {d u₀ : X} (h : HasAlgebraDerivAt Φ d u₀) :
    ContinuousAt Φ u₀ := h.hasFDerivAt.continuousAt

/-- Uniqueness of the Lorch derivative on a unital real normed commutative algebra. -/
theorem HasAlgebraDerivAt.unique {Φ : X → X} {d₁ d₂ u₀ : X}
    (h₁ : HasAlgebraDerivAt Φ d₁ u₀) (h₂ : HasAlgebraDerivAt Φ d₂ u₀) : d₁ = d₂ := by
  simpa using DFunLike.congr_fun (h₁.hasFDerivAt.unique h₂.hasFDerivAt) 1

private theorem hasAlgebraDerivAt_of_flip {Φ : X → X} {d u₀ : X} {f : X →L[ℝ] X}
    (hf : HasFDerivAt Φ f u₀) (heq : ∀ x : X, x * d = f x) : HasAlgebraDerivAt Φ d u₀ := by
  rw [hasAlgebraDerivAt_iff_hasFDerivAt,
    show (ContinuousLinearMap.mul ℝ X).flip d = f by ext x; simpa [mul_comm] using heq x]
  exact hf

/-- A constant function has Lorch derivative `0`. -/
theorem hasAlgebraDerivAt_const (c u₀ : X) : HasAlgebraDerivAt (fun _ ↦ c) 0 u₀ :=
  hasAlgebraDerivAt_of_flip (hasFDerivAt_const c u₀) fun _ ↦ mul_zero _

/-- The identity function has Lorch derivative `1`. -/
theorem hasAlgebraDerivAt_id (u₀ : X) : HasAlgebraDerivAt id 1 u₀ :=
  hasAlgebraDerivAt_of_flip (hasFDerivAt_id u₀) fun _ ↦ mul_one _

/-- Sum rule for Lorch derivatives. -/
theorem HasAlgebraDerivAt.add {Φ Ψ : X → X} {d₁ d₂ u₀ : X}
    (h₁ : HasAlgebraDerivAt Φ d₁ u₀) (h₂ : HasAlgebraDerivAt Ψ d₂ u₀) :
    HasAlgebraDerivAt (fun u ↦ Φ u + Ψ u) (d₁ + d₂) u₀ :=
  hasAlgebraDerivAt_of_flip (h₁.hasFDerivAt.add h₂.hasFDerivAt) fun _ ↦ mul_add _ _ _

/-- Difference rule for Lorch derivatives. -/
theorem HasAlgebraDerivAt.sub {Φ Ψ : X → X} {d₁ d₂ u₀ : X}
    (h₁ : HasAlgebraDerivAt Φ d₁ u₀) (h₂ : HasAlgebraDerivAt Ψ d₂ u₀) :
    HasAlgebraDerivAt (fun u ↦ Φ u - Ψ u) (d₁ - d₂) u₀ :=
  hasAlgebraDerivAt_of_flip (h₁.hasFDerivAt.sub h₂.hasFDerivAt) fun _ ↦ mul_sub _ _ _

/-- Real scalar multiplication rule for Lorch derivatives. -/
theorem HasAlgebraDerivAt.const_smul {Φ : X → X} {d u₀ : X} (h : HasAlgebraDerivAt Φ d u₀)
    (c : ℝ) : HasAlgebraDerivAt (fun u ↦ c • Φ u) (c • d) u₀ :=
  hasAlgebraDerivAt_of_flip (h.hasFDerivAt.const_smul c) fun _ ↦ mul_smul_comm _ _ _

/-- Algebra scalar multiplication rule for Lorch derivatives. -/
theorem HasAlgebraDerivAt.const_mul {Φ : X → X} {d u₀ : X} (h : HasAlgebraDerivAt Φ d u₀)
    (c : X) : HasAlgebraDerivAt (fun u ↦ c * Φ u) (c * d) u₀ :=
  hasAlgebraDerivAt_of_flip ((ContinuousLinearMap.mul ℝ X c).hasFDerivAt.comp u₀ h.hasFDerivAt)
    fun _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.flip_apply]; ring

/-- Product rule for Lorch derivatives. -/
theorem HasAlgebraDerivAt.mul {Φ Ψ : X → X} {d₁ d₂ u₀ : X}
    (h₁ : HasAlgebraDerivAt Φ d₁ u₀) (h₂ : HasAlgebraDerivAt Ψ d₂ u₀) :
    HasAlgebraDerivAt (fun u ↦ Φ u * Ψ u) (d₁ * Ψ u₀ + Φ u₀ * d₂) u₀ :=
  hasAlgebraDerivAt_of_flip (h₁.hasFDerivAt.mul h₂.hasFDerivAt) fun _ ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply']; ring

/-- Chain rule for `t ↦ Φ (u t)` along a set `s : Set ℝ`. -/
theorem HasAlgebraDerivAt.comp_hasDerivWithinAt {Φ : X → X} {u : ℝ → X} {d u' : X}
    {s : Set ℝ} {t : ℝ} (hΦ : HasAlgebraDerivAt Φ d (u t))
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ Φ (u τ)) (u' * d) s t := by
  have h := hΦ.hasFDerivAt.comp_hasDerivWithinAt t hu
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h; exact h

/-- Unconditional chain rule for `t ↦ Φ (u t)`. -/
theorem HasAlgebraDerivAt.comp_hasDerivAt {Φ : X → X} {u : ℝ → X} {d u' : X} {t : ℝ}
    (hΦ : HasAlgebraDerivAt Φ d (u t)) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ Φ (u τ)) (u' * d) t := by
  have h := hΦ.hasFDerivAt.comp_hasDerivAt t hu
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h; exact h

/-- Chain rule for two algebra-differentiable maps `Φ ∘ Ψ`. -/
theorem HasAlgebraDerivAt.comp {Φ Ψ : X → X} {d₁ d₂ u₀ : X}
    (hΦ : HasAlgebraDerivAt Φ d₁ (Ψ u₀)) (hΨ : HasAlgebraDerivAt Ψ d₂ u₀) :
    HasAlgebraDerivAt (fun u ↦ Φ (Ψ u)) (d₂ * d₁) u₀ :=
  hasAlgebraDerivAt_of_flip (hΦ.hasFDerivAt.comp u₀ hΨ.hasFDerivAt) fun _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply']; ring

end

/-- A map `Φ : X → X` is Lorch-analytic at `u₀ : X` (Definition 1.3) if it has a Lorch
derivative throughout an open ball `‖u - u₀‖ < r` around `u₀`. -/
def IsAlgebraAnalyticAt {X : Type*} [NormedCommRing X] (Φ : X → X) (u₀ : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ u : X, ‖u - u₀‖ < r → ∃ d : X, HasAlgebraDerivAt Φ d u

theorem isAlgebraAnalyticAt_def {X : Type*} [NormedCommRing X] :
    IsAlgebraAnalyticAt (X := X) = fun Φ u₀ ↦
      ∃ r : ℝ, 0 < r ∧ ∀ u : X, ‖u - u₀‖ < r → ∃ d : X, HasAlgebraDerivAt Φ d u := (rfl)

/-- Characterization of `IsAlgebraAnalyticAt` in terms of Lorch differentiability on a ball. -/
@[simp]
theorem isAlgebraAnalyticAt_iff {X : Type*} [NormedCommRing X] {Φ : X → X} {u₀ : X} :
    IsAlgebraAnalyticAt Φ u₀ ↔
      ∃ r : ℝ, 0 < r ∧ ∀ u : X, ‖u - u₀‖ < r → ∃ d : X, HasAlgebraDerivAt Φ d u := Iff.rfl

/-- A map `Φ : X → X` is entire on `X` (Definition 1.3) if it is Lorch-analytic at every point
of `X`. -/
def IsEntireAlgebraFn {X : Type*} [NormedCommRing X] (Φ : X → X) : Prop :=
  ∀ u : X, IsAlgebraAnalyticAt Φ u

theorem isEntireAlgebraFn_def {X : Type*} [NormedCommRing X] :
    IsEntireAlgebraFn (X := X) = fun Φ ↦ ∀ u : X, IsAlgebraAnalyticAt Φ u := (rfl)

/-- Characterization of `IsEntireAlgebraFn` in terms of pointwise Lorch analyticity. -/
@[simp]
theorem isEntireAlgebraFn_iff {X : Type*} [NormedCommRing X] {Φ : X → X} :
    IsEntireAlgebraFn Φ ↔ ∀ u : X, IsAlgebraAnalyticAt Φ u := Iff.rfl

/-- Equivalence between `IsEntireAlgebraFn Φ` and existence of a Lorch derivative at every point
of `X`. -/
theorem isEntireAlgebraFn_iff_forall_hasAlgebraDerivAt {X : Type*} [NormedCommRing X]
    {Φ : X → X} :
    IsEntireAlgebraFn Φ ↔ ∀ u : X, ∃ d : X, HasAlgebraDerivAt Φ d u := by
  refine ⟨fun h u ↦ ?_, fun h u₀ ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := h u
    exact hball u (by simpa using hr)
  · exact ⟨1, one_pos, fun u _ ↦ h u⟩

end LorchDerivative

section EntirePowerSeries

/-- Coefficient sequence `a : ℕ → X` of an entire power series: `‖a n‖ ^ (n⁻¹ : ℝ) → 0`. -/
def IsEntireCoeffSeq {X : Type*} [NormedCommRing X] (a : ℕ → X) : Prop :=
  Tendsto (fun n : ℕ ↦ ‖a n‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0)

theorem isEntireCoeffSeq_def {X : Type*} [NormedCommRing X] :
    IsEntireCoeffSeq (X := X) = fun a ↦
      Tendsto (fun n : ℕ ↦ ‖a n‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) := (rfl)

/-- `IsEntireCoeffSeq a` iff `∑ n, ‖a n‖ * R ^ n` converges for every `R ≥ 0`. -/
theorem isEntireCoeffSeq_iff_forall_summable {X : Type*} [NormedCommRing X] {a : ℕ → X} :
    IsEntireCoeffSeq a ↔ ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ ↦ ‖a n‖ * R ^ n) := by
  refine ⟨fun ha R hR ↦ ?_, fun hsum ↦ ?_⟩
  · let c : ℝ := (2 * (R + 1))⁻¹
    obtain ⟨N, hN⟩ := ((ha.eventually (gt_mem_nhds (by positivity : 0 < c))).and
      (eventually_ge_atTop 1)).exists_forall_of_atTop
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + N)) :=
      (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine (summable_nat_add_iff N).mp (hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_)
    obtain ⟨hn_lt, hn1⟩ := hN (k + N) (Nat.le_add_left N k)
    have hn_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
    have hpow := pow_lt_pow_left₀ hn_lt (Real.rpow_nonneg (norm_nonneg _) _) (Nat.ne_of_gt hn1)
    have hrpow : (‖a (k + N)‖ ^ (((k + N : ℕ) : ℝ)⁻¹)) ^ (k + N) = ‖a (k + N)‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one]
    have hcR : c * R ≤ 1 / 2 := by
      dsimp [c]; rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc ‖a (k + N)‖ * R ^ (k + N) ≤ c ^ (k + N) * R ^ (k + N) :=
          mul_le_mul_of_nonneg_right (hrpow ▸ hpow).le (pow_nonneg hR _)
      _ = (c * R) ^ (k + N) := (mul_pow c R _).symm
      _ ≤ (1 / 2 : ℝ) ^ (k + N) := pow_le_pow_left₀ (by positivity) hcR _
  · rw [isEntireCoeffSeq_def]; dsimp only; rw [Metric.tendsto_atTop]
    intro ε hε; let R : ℝ := 2 / ε
    obtain ⟨N, hN⟩ := (((hsum R (by positivity)).tendsto_atTop_zero.eventually
      (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn_lt1, hn1⟩ := hN n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnorm_le : ‖a n‖ ≤ (ε / 2) ^ n :=
      ((le_div_iff₀ (pow_pos (by positivity : 0 < R) n)).mpr hn_lt1.le).trans_eq
        (by rw [one_div, ← inv_pow]; simp [R])
    have hrpow_eq : ((ε / 2) ^ n) ^ ((n : ℝ)⁻¹) = ε / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn_pos.ne',
        Real.rpow_one]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact ((Real.rpow_le_rpow (norm_nonneg _) hnorm_le (inv_nonneg.mpr hn_pos.le)).trans_eq
      hrpow_eq).trans_lt (half_lt_self hε)

/-- Summability of `‖a n‖ * R ^ n` for any `R ≥ 0`. -/
theorem IsEntireCoeffSeq.summable_norm_mul_pow {X : Type*} [NormedCommRing X] {a : ℕ → X}
    (ha : IsEntireCoeffSeq a) {R : ℝ} (hR : 0 ≤ R) : Summable (fun n : ℕ ↦ ‖a n‖ * R ^ n) :=
  (isEntireCoeffSeq_iff_forall_summable.mp ha) R hR

/-- Summability of `‖a n * u ^ n‖` on a unital normed commutative ring. -/
theorem IsEntireCoeffSeq.summable_norm_mul_norm_pow {X : Type*} [NormedCommRing X]
    [NormOneClass X] {a : ℕ → X} (ha : IsEntireCoeffSeq a) (u : X) :
    Summable (fun n : ℕ ↦ ‖a n * u ^ n‖) :=
  (ha.summable_norm_mul_pow (norm_nonneg u)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le u n) (norm_nonneg _))

/-- Summability of `a n * u ^ n` in a commutative unital Banach algebra. -/
theorem IsEntireCoeffSeq.summable_mul_pow {X : Type*} [NormedCommRing X] [NormOneClass X]
    [CompleteSpace X] {a : ℕ → X} (ha : IsEntireCoeffSeq a) (u : X) :
    Summable (fun n : ℕ ↦ a n * u ^ n) := (ha.summable_norm_mul_norm_pow u).of_norm

/-- Evaluation of an entire power series `∑' n, a n * u ^ n` at `u : X`. -/
noncomputable def entireEval {X : Type*} [NormedCommRing X] (a : ℕ → X) (u : X) : X :=
  ∑' n : ℕ, a n * u ^ n

theorem entireEval_def {X : Type*} [NormedCommRing X] :
    entireEval (X := X) = fun a u ↦ ∑' n : ℕ, a n * u ^ n := (rfl)

/-- Pointwise formula for `entireEval`. -/
theorem entireEval_apply {X : Type*} [NormedCommRing X] (a : ℕ → X) (u : X) :
    entireEval a u = ∑' n : ℕ, a n * u ^ n := (rfl)

@[simp]
theorem entireEval_zero {X : Type*} [NormedCommRing X] (a : ℕ → X) : entireEval a 0 = a 0 := by
  rw [entireEval_apply]
  exact (tsum_eq_single 0 fun n hn ↦ by rw [zero_pow hn, mul_zero]).trans (by simp)

section Coeffs
variable {X : Type*} [NormedCommRing X] [NormedAlgebra ℝ X]

/-- True `k`-th Taylor derivative coefficient sequence `((n + k)! / n!) • a (n + k)`. -/
def derivCoeff (a : ℕ → X) (k n : ℕ) : X :=
  ((Nat.descFactorial (n + k) k : ℕ) : ℝ) • a (n + k)

theorem derivCoeff_def : derivCoeff (X := X) = fun a k n ↦
    ((Nat.descFactorial (n + k) k : ℕ) : ℝ) • a (n + k) := (rfl)

/-- Pointwise formula for `derivCoeff`. -/
theorem derivCoeff_apply (a : ℕ → X) (k n : ℕ) :
    derivCoeff a k n = ((Nat.descFactorial (n + k) k : ℕ) : ℝ) • a (n + k) := (rfl)

@[simp]
theorem derivCoeff_zero (a : ℕ → X) (n : ℕ) : derivCoeff a 0 n = a n := by
  simp [derivCoeff_apply]

@[simp]
theorem derivCoeff_one (a : ℕ → X) (n : ℕ) : derivCoeff a 1 n = ((n : ℝ) + 1) • a (n + 1) := by
  simp [derivCoeff_apply]

/-- Iterating `derivCoeff` adds the differentiation orders. -/
theorem derivCoeff_add (a : ℕ → X) (k j n : ℕ) :
    derivCoeff (derivCoeff a k) j n = derivCoeff a (k + j) n := by
  simp only [derivCoeff_apply, smul_smul]
  have hmul : (n + j).descFactorial j * (n + j + k).descFactorial k =
      (n + (k + j)).descFactorial (k + j) := by
    have h := Nat.descFactorial_mul_descFactorial (k := k) (m := k + j) (n := n + (k + j))
      (Nat.le_add_right k j)
    rw [show n + (k + j) - k = n + j by omega, show k + j - k = j by omega] at h
    rwa [show n + j + k = n + (k + j) by omega]
  rw [← Nat.cast_mul, hmul, show n + j + k = n + (k + j) by omega]

/-- Scaled `k`-th derivative coefficient `((n + k).choose k) • a (n + k)` for `Φ^(k)(u) / k!`. -/
def divFactDerivCoeff (a : ℕ → X) (k n : ℕ) : X :=
  ((Nat.choose (n + k) k : ℕ) : ℝ) • a (n + k)

theorem divFactDerivCoeff_def : divFactDerivCoeff (X := X) = fun a k n ↦
    ((Nat.choose (n + k) k : ℕ) : ℝ) • a (n + k) := (rfl)

/-- Pointwise formula for `divFactDerivCoeff`. -/
theorem divFactDerivCoeff_apply (a : ℕ → X) (k n : ℕ) :
    divFactDerivCoeff a k n = ((Nat.choose (n + k) k : ℕ) : ℝ) • a (n + k) := (rfl)

@[simp]
theorem divFactDerivCoeff_zero (a : ℕ → X) (n : ℕ) : divFactDerivCoeff a 0 n = a n := by
  simp [divFactDerivCoeff_apply]

/-- Relation between `divFactDerivCoeff` and `derivCoeff`: dividing by `k!`. -/
theorem divFactDerivCoeff_eq_smul_derivCoeff (a : ℕ → X) (k n : ℕ) :
    divFactDerivCoeff a k n = (Nat.factorial k : ℝ)⁻¹ • derivCoeff a k n := by
  rw [divFactDerivCoeff_apply, derivCoeff_apply, smul_smul,
    show ((Nat.descFactorial (n + k) k : ℕ) : ℝ) = (Nat.factorial k : ℝ) *
      ((Nat.choose (n + k) k : ℕ) : ℝ) from by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose ..,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

private theorem choose_le_two_pow (m k : ℕ) : Nat.choose m k ≤ 2 ^ m := by
  by_cases hkm : k ≤ m
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))).trans_eq (Nat.sum_range_choose m)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hkm)]; exact Nat.zero_le _

/-- The `k`-th derivative sequence `derivCoeff a k` of an entire sequence is entire. -/
theorem IsEntireCoeffSeq.derivCoeff {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ) :
    IsEntireCoeffSeq (derivCoeff a k) := by
  rw [isEntireCoeffSeq_iff_forall_summable]; intro R hR
  let R₁ : ℝ := 2 * (R + 1)
  have hsum := ((summable_nat_add_iff k).mpr
    (ha.summable_norm_mul_pow (by positivity : 0 ≤ R₁))).mul_left (Nat.factorial k : ℝ)
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [derivCoeff_apply, norm_smul, Real.norm_natCast]
  have hdesc : ((Nat.descFactorial (n + k) k : ℕ) : ℝ) ≤ (Nat.factorial k : ℝ) * 2 ^ (n + k) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n + k) k).symm ▸
      Nat.mul_le_mul_left _ (choose_le_two_pow (n + k) k)
  have hpow : R ^ n ≤ (R + 1) ^ (n + k) := (pow_le_pow_left₀ hR (by linarith) n).trans
    (pow_le_pow_right₀ (by linarith) (Nat.le_add_right n k))
  calc ((Nat.descFactorial (n + k) k : ℕ) : ℝ) * ‖a (n + k)‖ * R ^ n
      ≤ (Nat.factorial k : ℝ) * 2 ^ (n + k) * ‖a (n + k)‖ * (R + 1) ^ (n + k) := by gcongr
    _ = (Nat.factorial k : ℝ) * (‖a (n + k)‖ * R₁ ^ (n + k)) := by dsimp [R₁]; rw [mul_pow]; ring

/-- The divided factorial derivative sequence `divFactDerivCoeff a k` is entire. -/
theorem IsEntireCoeffSeq.divFactDerivCoeff {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ) :
    IsEntireCoeffSeq (divFactDerivCoeff a k) := by
  rw [isEntireCoeffSeq_iff_forall_summable]; intro R hR
  refine (((ha.derivCoeff k).summable_norm_mul_pow hR).mul_left
    (Nat.factorial k : ℝ)⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [divFactDerivCoeff_eq_smul_derivCoeff, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_assoc]

/-- Evaluation of the `k`-th Lorch derivative of an entire power series `entireEval a`. -/
noncomputable def entireDeriv (a : ℕ → X) (k : ℕ) (u : X) : X :=
  entireEval (derivCoeff a k) u

theorem entireDeriv_def : entireDeriv (X := X) = fun a k u ↦ entireEval (derivCoeff a k) u := (rfl)

/-- Pointwise formula for `entireDeriv`. -/
theorem entireDeriv_apply (a : ℕ → X) (k : ℕ) (u : X) :
    entireDeriv a k u = entireEval (derivCoeff a k) u := (rfl)

@[simp]
theorem entireDeriv_zero (a : ℕ → X) : entireDeriv a 0 = entireEval a := by
  funext u; simp [entireDeriv_apply, entireEval_apply]

/-- Identity `entireEval (divFactDerivCoeff a k) u = (k!)⁻¹ • entireDeriv a k u`. -/
theorem entireEval_divFactDerivCoeff (a : ℕ → X) (k : ℕ) (u : X) :
    entireEval (divFactDerivCoeff a k) u = (Nat.factorial k : ℝ)⁻¹ • entireDeriv a k u := by
  rw [entireEval_apply, entireDeriv_apply, entireEval_apply]
  have hterm : (fun n : ℕ ↦ divFactDerivCoeff a k n * u ^ n) =
      (fun n : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (derivCoeff a k n * u ^ n)) := by
    ext n; rw [divFactDerivCoeff_eq_smul_derivCoeff, smul_mul_assoc]
  rw [hterm]
  by_cases hsum : Summable (fun n : ℕ ↦ derivCoeff a k n * u ^ n)
  · exact (hsum.hasSum.const_smul (Nat.factorial k : ℝ)⁻¹).tsum_eq
  · have hnot : ¬ Summable (fun n : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (derivCoeff a k n * u ^ n)) :=
      fun hs ↦ hsum <| by
        simpa [smul_smul, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)] using
          hs.const_smul (Nat.factorial k : ℝ)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnot, smul_zero]

private def taylorRem (u₀ h : X) (n : ℕ) : X :=
  (u₀ + h) ^ n - u₀ ^ n - ((n : ℕ) : ℝ) • (u₀ ^ (n - 1) * h)

private theorem taylorRem_one (u₀ h : X) : taylorRem u₀ h 1 = 0 := by simp [taylorRem]

private theorem taylorRem_succ_succ (u₀ h : X) (m : ℕ) :
    taylorRem u₀ h (m + 2) =
      taylorRem u₀ h (m + 1) * (u₀ + h) + ((m + 1 : ℕ) : ℝ) • (u₀ ^ m * h ^ 2) := by
  simp only [taylorRem, Nat.add_one_sub_one]
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

private theorem norm_taylorRem_le [NormOneClass X] (u₀ h : X) :
    ∀ k : ℕ, ‖taylorRem u₀ h (k + 2)‖ ≤
      ‖h‖ ^ 2 * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2) * (‖u₀‖ + ‖h‖) ^ k
  | 0 => by
    have ht2 : taylorRem u₀ h 2 = h ^ 2 := by
      rw [taylorRem_succ_succ u₀ h 0, taylorRem_one, zero_mul, zero_add]; simp
    rw [ht2]; simpa [Nat.cast_ofNat] using norm_pow_le h 2
  | k + 1 => by
    rw [taylorRem_succ_succ u₀ h (k + 1)]
    have h1 : ‖taylorRem u₀ h (k + 2) * (u₀ + h)‖ ≤
        ‖h‖ ^ 2 * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2) * (‖u₀‖ + ‖h‖) ^ (k + 1) :=
      (norm_mul_le _ _).trans ((mul_le_mul (norm_taylorRem_le u₀ h k) (norm_add_le _ _)
        (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_succ]; ring))
    have h2 : ‖((k + 2 : ℕ) : ℝ) • (u₀ ^ (k + 1) * h ^ 2)‖ ≤
        ((k + 2 : ℕ) : ℝ) * ((‖u₀‖ + ‖h‖) ^ (k + 1) * ‖h‖ ^ 2) := by
      rw [norm_smul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_pow_le u₀ _).trans (pow_le_pow_left₀ (norm_nonneg _)
          (le_add_of_nonneg_right (norm_nonneg _)) _))
        (norm_pow_le h 2) (norm_nonneg _) (by positivity))) (Nat.cast_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

end Coeffs

section EntireBanach
variable {X : Type*} [NormedCommRing X] [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X]

/-- Termwise Lorch differentiability of an entire power series `entireEval a`. -/
theorem hasAlgebraDerivAt_entireEval {a : ℕ → X} (ha : IsEntireCoeffSeq a) (u₀ : X) :
    HasAlgebraDerivAt (entireEval a) (entireDeriv a 1 u₀) u₀ := by
  rw [hasAlgebraDerivAt_iff]; intro ε hε
  let M : ℝ := (∑' k : ℕ, ‖derivCoeff a 2 k‖ * (‖u₀‖ + 1) ^ k) / 2
  have hM_nonneg : 0 ≤ M := div_nonneg (tsum_nonneg fun _ ↦ by positivity) two_pos.le
  refine ⟨min 1 (ε / (M + 1)), lt_min one_pos (by positivity), fun u hu hne ↦ ?_⟩
  let h : X := u - u₀
  have hh_lt1 : ‖h‖ < 1 := hu.trans_le (min_le_left _ _)
  have hsum_u := ha.summable_mul_pow (u₀ + h)
  have hsum_u0 := ha.summable_mul_pow u₀
  have hsum_d1 := (ha.derivCoeff 1).summable_mul_pow u₀
  have hd1_term : (fun m : ℕ ↦ h * (derivCoeff a 1 m * u₀ ^ m)) =
      fun m : ℕ ↦ a (m + 1) * (((m + 1 : ℕ) : ℝ) • (u₀ ^ m * h)) := by
    ext m; rw [derivCoeff_one]
    simp only [smul_mul_assoc, mul_smul_comm, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have hrem_diff : entireEval a u - entireEval a u₀ - (u - u₀) * entireDeriv a 1 u₀ =
      ∑' k : ℕ, a (k + 2) * taylorRem u₀ h (k + 2) := by
    have hsu := (summable_nat_add_iff 1).mpr hsum_u
    have hsu0 := (summable_nat_add_iff 1).mpr hsum_u0
    have hsum_d1' := hd1_term ▸ hsum_d1.mul_left h
    have hfun : (fun m : ℕ ↦ a (m + 1) * (u₀ + h) ^ (m + 1) - a (m + 1) * u₀ ^ (m + 1) -
        a (m + 1) * (((m + 1 : ℕ) : ℝ) • (u₀ ^ m * h))) =
        fun m : ℕ ↦ a (m + 1) * taylorRem u₀ h (m + 1) := by
      ext m; simp only [taylorRem, Nat.add_one_sub_one]; ring
    have hrem_sum : Summable (fun m : ℕ ↦ a (m + 1) * taylorRem u₀ h (m + 1)) :=
      hfun ▸ (hsu.sub hsu0).sub hsum_d1'
    rw [show u = u₀ + h from (add_sub_cancel u₀ u).symm, add_sub_cancel_left,
      entireEval_apply, hsum_u.tsum_eq_zero_add, entireEval_apply, hsum_u0.tsum_eq_zero_add]
    simp only [pow_zero, mul_one, add_sub_add_left_eq_sub]
    rw [entireDeriv_apply, entireEval_apply, ← hsum_d1.tsum_mul_left, hd1_term,
      ← hsu.tsum_sub hsu0, ← (hsu.sub hsu0).tsum_sub hsum_d1', hfun,
      hrem_sum.tsum_eq_zero_add, taylorRem_one, mul_zero, zero_add]
  have hsum_bound : Summable (fun k : ℕ ↦ (‖h‖ ^ 2 / 2) * (‖derivCoeff a 2 k‖ * (‖u₀‖ + 1) ^ k)) :=
    ((ha.derivCoeff 2).summable_norm_mul_pow (by positivity)).mul_left (‖h‖ ^ 2 / 2)
  have hnorm_le_k : ∀ k : ℕ, ‖a (k + 2) * taylorRem u₀ h (k + 2)‖ ≤
      (‖h‖ ^ 2 / 2) * (‖derivCoeff a 2 k‖ * (‖u₀‖ + 1) ^ k) := fun k ↦ by
    have hpow_le : (‖u₀‖ + ‖h‖) ^ k ≤ (‖u₀‖ + 1) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have hdesc : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((Nat.descFactorial (k + 2) 2 : ℕ) : ℝ) := by
      exact_mod_cast (by simp [Nat.descFactorial_succ, Nat.mul_comm] :
        (k + 2) * (k + 1) = Nat.descFactorial (k + 2) 2)
    have hnd2 : ‖derivCoeff a 2 k‖ = ((Nat.descFactorial (k + 2) 2 : ℕ) : ℝ) * ‖a (k + 2)‖ := by
      rw [derivCoeff_apply, norm_smul, Real.norm_natCast]
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_taylorRem_le u₀ h k).trans
      (mul_le_mul_of_nonneg_left hpow_le (by positivity))) (norm_nonneg _)).trans_eq ?_)
    rw [hnd2, ← hdesc]; ring
  have hsum_norm := hsum_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le_k
  have hbound_norm : ‖entireEval a u - entireEval a u₀ - (u - u₀) * entireDeriv a 1 u₀‖ ≤
      (M * ‖h‖) * ‖h‖ := by
    rw [hrem_diff]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hnorm_le_k hsum_bound).trans_eq <| by
        rw [tsum_mul_left]; dsimp [M]; ring)
  have hM_lt : M * ‖h‖ < ε := by
    calc M * ‖h‖ ≤ M * (ε / (M + 1)) :=
          mul_le_mul_of_nonneg_left (hu.trans_le (min_le_right _ _)).le hM_nonneg
      _ = (M / (M + 1)) * ε := by ring
      _ < ε := mul_lt_of_lt_one_left hε ((div_lt_one (by positivity)).mpr (by linarith))
  exact hbound_norm.trans_lt
    (mul_lt_mul_of_pos_right hM_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

/-- Every entire power series `entireEval a` defines an entire function on `X` in the sense of
Definition 1.3 (`IsEntireAlgebraFn`). -/
theorem isEntireAlgebraFn_entireEval {a : ℕ → X} (ha : IsEntireCoeffSeq a) :
    IsEntireAlgebraFn (entireEval a) :=
  isEntireAlgebraFn_iff_forall_hasAlgebraDerivAt.mpr fun u ↦
    ⟨entireDeriv a 1 u, hasAlgebraDerivAt_entireEval ha u⟩

/-- Every entire power series `entireEval a` is Lorch-analytic at every point `u₀ : X`. -/
theorem isAlgebraAnalyticAt_entireEval {a : ℕ → X} (ha : IsEntireCoeffSeq a) (u₀ : X) :
    IsAlgebraAnalyticAt (entireEval a) u₀ :=
  isEntireAlgebraFn_entireEval ha u₀

/-- Termwise Lorch differentiability of `entireDeriv a k` for every `k : ℕ`. -/
theorem hasAlgebraDerivAt_entireDeriv {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ) (u₀ : X) :
    HasAlgebraDerivAt (entireDeriv a k) (entireDeriv a (k + 1) u₀) u₀ := by
  have h := hasAlgebraDerivAt_entireEval (ha.derivCoeff k) u₀
  have hd : entireDeriv (derivCoeff a k) 1 u₀ = entireDeriv a (k + 1) u₀ := by
    simp only [entireDeriv_apply, entireEval_apply, derivCoeff_add]
  rwa [show entireEval (derivCoeff a k) = entireDeriv a k from rfl, hd] at h

/-- Every `k`-th derivative `entireDeriv a k` defines an entire function on `X`. -/
theorem isEntireAlgebraFn_entireDeriv {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ) :
    IsEntireAlgebraFn (entireDeriv a k) :=
  isEntireAlgebraFn_iff_forall_hasAlgebraDerivAt.mpr fun u ↦
    ⟨entireDeriv a (k + 1) u, hasAlgebraDerivAt_entireDeriv ha k u⟩

/-- Fréchet derivative of `entireDeriv a k`. -/
theorem hasFDerivAt_entireDeriv {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ) (u₀ : X) :
    HasFDerivAt (entireDeriv a k)
      ((ContinuousLinearMap.mul ℝ X).flip (entireDeriv a (k + 1) u₀)) u₀ :=
  (hasAlgebraDerivAt_entireDeriv ha k u₀).hasFDerivAt

/-- Continuity of `entireDeriv a k` on all of `X`. -/
theorem continuous_entireDeriv {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ) :
    Continuous (entireDeriv a k) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasAlgebraDerivAt_entireDeriv ha k u).continuousAt

/-- Continuity of `entireEval a` on all of `X`. -/
theorem continuous_entireEval {a : ℕ → X} (ha : IsEntireCoeffSeq a) : Continuous (entireEval a) :=
  by simpa using continuous_entireDeriv ha 0

/-- Continuous `C^1` regularity of `entireDeriv a k` on all of `X`. -/
theorem contDiff_entireDeriv {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ) :
    ContDiff ℝ 1 (entireDeriv a k) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_entireDeriv ha k u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (entireDeriv a k) =
      fun u ↦ (ContinuousLinearMap.mul ℝ X).flip (entireDeriv a (k + 1) u) from
    funext fun u ↦ (hasFDerivAt_entireDeriv ha k u).fderiv]
  exact ((ContinuousLinearMap.mul ℝ X).flip).continuous.comp (continuous_entireDeriv ha (k + 1))

/-- Derivative of `t ↦ entireDeriv a k (u t)` within a set `s : Set ℝ`. -/
theorem hasDerivWithinAt_entireDeriv_comp {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    (k : ℕ) {u : ℝ → X} {u' : X} {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ entireDeriv a k (u τ)) (u' * entireDeriv a (k + 1) (u t)) s t :=
  (hasAlgebraDerivAt_entireDeriv ha k (u t)).comp_hasDerivWithinAt hu

/-- Derivative of `t ↦ entireEval a (u t)` within a set `s : Set ℝ`. -/
theorem hasDerivWithinAt_entireEval_comp {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    {u : ℝ → X} {u' : X} {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ entireEval a (u τ)) (u' * entireDeriv a 1 (u t)) s t :=
  (hasAlgebraDerivAt_entireEval ha (u t)).comp_hasDerivWithinAt hu

/-- Derivative of `t ↦ ContinuousLinearMap.mul ℝ X (entireDeriv a 1 (u t))` within `s : Set ℝ`. -/
theorem hasDerivWithinAt_mul_entireDeriv_comp {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    {u : ℝ → X} {u' : X} {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ ContinuousLinearMap.mul ℝ X (entireDeriv a 1 (u τ)))
      (ContinuousLinearMap.mul ℝ X (u' * entireDeriv a 2 (u t))) s t :=
  (ContinuousLinearMap.mul ℝ X).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_entireDeriv_comp ha 1 hu)

/-- `C^1` composition on `[0, T]` for `t ↦ entireEval a (u t)`. -/
theorem c1On_entireEval_comp {a : ℕ → X} (ha : IsEntireCoeffSeq a) {u u' : ℝ → X} {T : ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu'_cont : ContinuousOn u' (Icc 0 T))
    (hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) :
    ContinuousOn (fun t ↦ entireEval a (u t)) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ u' t * entireDeriv a 1 (u t)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ entireEval a (u τ))
        (u' t * entireDeriv a 1 (u t)) (Icc 0 T) t :=
  ⟨(continuous_entireEval ha).comp_continuousOn hu_cont,
    hu'_cont.mul ((continuous_entireDeriv ha 1).comp_continuousOn hu_cont),
    fun t ht ↦ hasDerivWithinAt_entireEval_comp ha (hu_deriv t ht)⟩

/-- `C^1` composition on `[0, T]` for `t ↦ ContinuousLinearMap.mul ℝ X (entireDeriv a 1 (u t))`. -/
theorem c1On_mul_entireDeriv_comp {a : ℕ → X} (ha : IsEntireCoeffSeq a) {u u' : ℝ → X} {T : ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu'_cont : ContinuousOn u' (Icc 0 T))
    (hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) :
    ContinuousOn (fun t ↦ ContinuousLinearMap.mul ℝ X (entireDeriv a 1 (u t))) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ ContinuousLinearMap.mul ℝ X (u' t * entireDeriv a 2 (u t)))
        (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ ContinuousLinearMap.mul ℝ X (entireDeriv a 1 (u τ)))
        (ContinuousLinearMap.mul ℝ X (u' t * entireDeriv a 2 (u t))) (Icc 0 T) t :=
  ⟨(ContinuousLinearMap.mul ℝ X).continuous.comp_continuousOn
      ((continuous_entireDeriv ha 1).comp_continuousOn hu_cont),
    (ContinuousLinearMap.mul ℝ X).continuous.comp_continuousOn
      (hu'_cont.mul ((continuous_entireDeriv ha 2).comp_continuousOn hu_cont)),
    fun t ht ↦ hasDerivWithinAt_mul_entireDeriv_comp ha (hu_deriv t ht)⟩

/-- `ContDiffOn ℝ 1` composition on `s : Set ℝ` for `entireDeriv a k`. -/
theorem contDiffOn_entireDeriv_comp {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    (k : ℕ) {u : ℝ → X} {s : Set ℝ} (hu : ContDiffOn ℝ 1 u s) :
    ContDiffOn ℝ 1 (fun t ↦ entireDeriv a k (u t)) s :=
  (contDiff_entireDeriv ha k).comp_contDiffOn hu

/-- `ContDiffOn ℝ 1` composition on `s : Set ℝ` for
`t ↦ ContinuousLinearMap.mul ℝ X (entireDeriv a 1 (u t))`. -/
theorem contDiffOn_mul_entireDeriv_comp {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    {u : ℝ → X} {s : Set ℝ} (hu : ContDiffOn ℝ 1 u s) :
    ContDiffOn ℝ 1 (fun t ↦ ContinuousLinearMap.mul ℝ X (entireDeriv a 1 (u t))) s :=
  (ContinuousLinearMap.mul ℝ X).contDiff.comp_contDiffOn (contDiffOn_entireDeriv_comp ha 1 hu)

end EntireBanach
end EntirePowerSeries

section Majorant
variable {X : Type*} [NormedCommRing X]

/-- Majorant coefficient sequence `n ↦ ‖a n‖` in `ℝ`. -/
def majorantCoeff (a : ℕ → X) (n : ℕ) : ℝ := ‖a n‖

theorem majorantCoeff_def : majorantCoeff (X := X) = fun a n ↦ ‖a n‖ := (rfl)

@[simp]
theorem majorantCoeff_apply (a : ℕ → X) (n : ℕ) : majorantCoeff a n = ‖a n‖ := (rfl)

/-- The majorant coefficient sequence of an entire sequence is entire. -/
theorem IsEntireCoeffSeq.majorant {a : ℕ → X} (ha : IsEntireCoeffSeq a) :
    IsEntireCoeffSeq (majorantCoeff a) := by
  simpa [isEntireCoeffSeq_def, majorantCoeff_apply, Real.norm_of_nonneg (norm_nonneg _)] using ha

/-- Real majorant entire function `φ(ξ) = ∑' n, ‖a n‖ * ξ ^ n`. -/
noncomputable def majorantEval (a : ℕ → X) (ξ : ℝ) : ℝ := ∑' n : ℕ, ‖a n‖ * ξ ^ n

theorem majorantEval_def : majorantEval (X := X) = fun a ξ ↦ ∑' n : ℕ, ‖a n‖ * ξ ^ n := (rfl)

/-- Pointwise formula for `majorantEval`. -/
theorem majorantEval_apply (a : ℕ → X) (ξ : ℝ) : majorantEval a ξ = ∑' n : ℕ, ‖a n‖ * ξ ^ n := (rfl)

/-- `majorantEval a` equals `entireEval (majorantCoeff a)`. -/
theorem majorantEval_eq_entireEval (a : ℕ → X) (ξ : ℝ) :
    majorantEval a ξ = entireEval (majorantCoeff a) ξ := by
  rw [majorantEval_apply, entireEval_apply]; simp only [majorantCoeff_apply]

@[simp]
theorem majorantEval_zero (a : ℕ → X) : majorantEval a 0 = ‖a 0‖ := by
  rw [majorantEval_eq_entireEval, entireEval_zero, majorantCoeff_apply]

/-- `k`-th derivative `φ^(k)(ξ) = ∑' n, ((n + k)! / n!) * ‖a (n + k)‖ * ξ ^ n` of the majorant. -/
noncomputable def majorantDeriv (a : ℕ → X) (k : ℕ) (ξ : ℝ) : ℝ :=
  ∑' n : ℕ, ((Nat.descFactorial (n + k) k : ℕ) : ℝ) * ‖a (n + k)‖ * ξ ^ n

theorem majorantDeriv_def : majorantDeriv (X := X) = fun a k ξ ↦
    ∑' n : ℕ, ((Nat.descFactorial (n + k) k : ℕ) : ℝ) * ‖a (n + k)‖ * ξ ^ n := (rfl)

/-- Pointwise formula for `majorantDeriv`. -/
theorem majorantDeriv_apply (a : ℕ → X) (k : ℕ) (ξ : ℝ) : majorantDeriv a k ξ =
    ∑' n : ℕ, ((Nat.descFactorial (n + k) k : ℕ) : ℝ) * ‖a (n + k)‖ * ξ ^ n := (rfl)

/-- `majorantDeriv a k` equals `entireDeriv (majorantCoeff a) k`. -/
theorem majorantDeriv_eq_entireDeriv (a : ℕ → X) (k : ℕ) (ξ : ℝ) :
    majorantDeriv a k ξ = entireDeriv (majorantCoeff a) k ξ := by
  simp [majorantDeriv_apply, entireDeriv_apply, entireEval_apply, derivCoeff_apply, smul_eq_mul]

@[simp]
theorem majorantDeriv_zero (a : ℕ → X) : majorantDeriv a 0 = majorantEval a := by
  funext ξ; simp [majorantDeriv_apply, majorantEval_apply]

/-- Nonnegativity of `majorantDeriv a k ξ` for `0 ≤ ξ`. -/
theorem majorantDeriv_nonneg (a : ℕ → X) (k : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ majorantDeriv a k ξ :=
  tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (pow_nonneg hξ n)

private theorem summable_majorantDeriv_term {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Summable (fun n : ℕ ↦ ((Nat.descFactorial (n + k) k : ℕ) : ℝ) * ‖a (n + k)‖ * ξ ^ n) := by
  simpa [derivCoeff_apply, norm_smul, Real.norm_natCast, Real.norm_of_nonneg (norm_nonneg _)]
    using (ha.majorant.derivCoeff k).summable_norm_mul_pow hξ

/-- Monotonicity of `majorantDeriv a k` on `[0, ∞)`. -/
theorem majorantDeriv_mono {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ) {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 ≤ ξ₁) (hle : ξ₁ ≤ ξ₂) : majorantDeriv a k ξ₁ ≤ majorantDeriv a k ξ₂ :=
  (summable_majorantDeriv_term ha k hξ₁).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ₁ hle n)
      (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
    (summable_majorantDeriv_term ha k (hξ₁.trans hle))

/-- Norm domination `‖entireDeriv a k u‖ ≤ majorantDeriv a k ‖u‖`. -/
theorem norm_entireDeriv_le_majorantDeriv [NormOneClass X] [NormedAlgebra ℝ X] {a : ℕ → X}
    (ha : IsEntireCoeffSeq a) (k : ℕ) (u : X) :
    ‖entireDeriv a k u‖ ≤ majorantDeriv a k ‖u‖ := by
  have hsum_norm := (ha.derivCoeff k).summable_norm_mul_norm_pow u
  rw [entireDeriv_apply, entireEval_apply, majorantDeriv_apply]
  refine (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum (fun n ↦ ?_)
    (summable_majorantDeriv_term ha k (norm_nonneg u)))
  calc ‖derivCoeff a k n * u ^ n‖ ≤ ‖derivCoeff a k n‖ * ‖u ^ n‖ := norm_mul_le _ _
    _ ≤ ‖derivCoeff a k n‖ * ‖u‖ ^ n :=
        mul_le_mul_of_nonneg_left (norm_pow_le u n) (norm_nonneg _)
    _ = ((Nat.descFactorial (n + k) k : ℕ) : ℝ) * ‖a (n + k)‖ * ‖u‖ ^ n := by
        rw [derivCoeff_apply, norm_smul, Real.norm_natCast]

/-- Norm bound `‖entireEval a u‖ ≤ majorantEval a ‖u‖`. -/
theorem norm_entireEval_le_majorantEval [NormOneClass X] [NormedAlgebra ℝ X] {a : ℕ → X}
    (ha : IsEntireCoeffSeq a) (u : X) : ‖entireEval a u‖ ≤ majorantEval a ‖u‖ := by
  simpa using norm_entireDeriv_le_majorantDeriv ha 0 u

/-- Norm bound `‖entireEval (divFactDerivCoeff a k) u‖ ≤ majorantDeriv a k ‖u‖ / k!`. -/
theorem norm_entireEval_divFactDerivCoeff_le [NormOneClass X] [NormedAlgebra ℝ X] {a : ℕ → X}
    (ha : IsEntireCoeffSeq a) (k : ℕ) (u : X) :
    ‖entireEval (divFactDerivCoeff a k) u‖ ≤ majorantDeriv a k ‖u‖ / (Nat.factorial k : ℝ) := by
  rw [entireEval_divFactDerivCoeff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_entireDeriv_le_majorantDeriv ha k u) (Nat.cast_nonneg _)

/-- Pointwise bound `|majorantDeriv a k ξ| ≤ majorantDeriv a k |ξ|`. -/
theorem abs_majorantDeriv_le {a : ℕ → X} (ha : IsEntireCoeffSeq a) (k : ℕ) (ξ : ℝ) :
    |majorantDeriv a k ξ| ≤ majorantDeriv a k |ξ| := by
  have h := norm_entireDeriv_le_majorantDeriv ha.majorant k ξ
  rw [← majorantDeriv_eq_entireDeriv] at h
  simpa [Real.norm_eq_abs, majorantDeriv_apply, majorantCoeff_apply,
    Real.norm_of_nonneg (norm_nonneg _)] using h

/-- Uniform factorial-scaled bound `|majorantDeriv a k ξ| ≤ M * k!` on a bounded set `K`. -/
theorem exists_bound_majorantDeriv_le_mul_factorial_bounded {a : ℕ → X}
    (ha : IsEntireCoeffSeq a) {K : Set ℝ} (hK : Bornology.IsBounded K) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ∀ ξ ∈ K, |majorantDeriv a k ξ| ≤ M * (Nat.factorial k : ℝ) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  let R₁ : ℝ := max R 1
  let M₀ : ℝ := ∑' m : ℕ, ‖a m‖ * (2 * R₁) ^ m
  have hsum_full := ha.summable_norm_mul_pow (by positivity : 0 ≤ 2 * R₁)
  refine ⟨max M₀ 1, by positivity, fun k ξ hξ ↦ ?_⟩
  have hξ_le : |ξ| ≤ R₁ :=
    (Real.norm_eq_abs ξ ▸ mem_closedBall_zero_iff.mp (hR hξ)).trans (le_max_left R 1)
  have h_term : ∀ n : ℕ, (Nat.choose (n + k) k : ℝ) * ‖a (n + k)‖ * R₁ ^ n ≤
      ‖a (n + k)‖ * (2 * R₁) ^ (n + k) := fun n ↦ by
    have hch : (Nat.choose (n + k) k : ℝ) ≤ 2 ^ (n + k) := by
      exact_mod_cast choose_le_two_pow (n + k) k
    have hpow : R₁ ^ n ≤ R₁ ^ (n + k) := pow_le_pow_right₀ (le_max_right R 1) (Nat.le_add_right n k)
    calc (Nat.choose (n + k) k : ℝ) * ‖a (n + k)‖ * R₁ ^ n
        ≤ 2 ^ (n + k) * ‖a (n + k)‖ * R₁ ^ (n + k) := by gcongr
      _ = ‖a (n + k)‖ * (2 * R₁) ^ (n + k) := by rw [mul_pow]; ring
  have hsum_shift := (summable_nat_add_iff k).mpr hsum_full
  have hsum_ch := hsum_shift.of_nonneg_of_le (fun _ ↦ by positivity) h_term
  have h_eq : majorantDeriv a k R₁ =
      (Nat.factorial k : ℝ) * ∑' n : ℕ, (Nat.choose (n + k) k : ℝ) * ‖a (n + k)‖ * R₁ ^ n := by
    rw [majorantDeriv_apply, ← tsum_mul_left]; congr 1; ext n
    rw [show ((Nat.descFactorial (n + k) k : ℕ) : ℝ) =
      (Nat.factorial k : ℝ) * (Nat.choose (n + k) k : ℝ) from by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose ..]; ring
  calc |majorantDeriv a k ξ| ≤ majorantDeriv a k R₁ :=
        (abs_majorantDeriv_le ha k ξ).trans (majorantDeriv_mono ha k (abs_nonneg ξ) hξ_le)
    _ = (Nat.factorial k : ℝ) * ∑' n, (Nat.choose (n + k) k : ℝ) * ‖a (n + k)‖ * R₁ ^ n := h_eq
    _ ≤ (Nat.factorial k : ℝ) * ∑' n, ‖a (n + k)‖ * (2 * R₁) ^ (n + k) :=
        mul_le_mul_of_nonneg_left (hsum_ch.tsum_le_tsum h_term hsum_shift) (Nat.cast_nonneg _)
    _ ≤ (Nat.factorial k : ℝ) * M₀ := mul_le_mul_of_nonneg_left (by
        dsimp [M₀]; rw [← hsum_full.sum_add_tsum_nat_add k]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)) (Nat.cast_nonneg _)
    _ ≤ max M₀ 1 * (Nat.factorial k : ℝ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)

/-- Uniform derivative bound on any bounded set `K : Set ℝ` for `k ≥ 1`. -/
theorem exists_bound_majorantDeriv_bounded {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    {K : Set ℝ} (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ ξ ∈ K,
      |majorantDeriv a k ξ| ≤ C ^ k * (Nat.factorial k : ℝ) := by
  obtain ⟨M, _, hM⟩ := exists_bound_majorantDeriv_le_mul_factorial_bounded ha hK
  exact ⟨max M 1, by positivity, fun k hk ξ hξ ↦ (hM k ξ hξ).trans <| mul_le_mul_of_nonneg_right
    ((le_max_left M 1).trans (le_self_pow₀ (le_max_right M 1) (Nat.ne_of_gt hk)))
    (Nat.cast_nonneg _)⟩

/-- Uniform derivative bound on any compact set `K : Set ℝ` for `k ≥ 1`. -/
theorem exists_bound_majorantDeriv_compact {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ ξ ∈ K,
      |majorantDeriv a k ξ| ≤ C ^ k * (Nat.factorial k : ℝ) :=
  exists_bound_majorantDeriv_bounded ha hK.isBounded

/-- Divided factorial derivative bound `|majorantDeriv a k ξ| / k! ≤ C ^ k` on compact `K`. -/
theorem exists_bound_majorantDeriv_div_factorial_compact {a : ℕ → X}
    (ha : IsEntireCoeffSeq a) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ ξ ∈ K,
      |majorantDeriv a k ξ| / (Nat.factorial k : ℝ) ≤ C ^ k := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_majorantDeriv_compact ha hK
  exact ⟨C, hC, fun k hk ξ hξ ↦
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr (hbound k hk ξ hξ)⟩

/-- Ball bound for `‖entireDeriv a k u‖ / k! ≤ C ^ k` (`k ≥ 1`, `‖u‖ ≤ R`). -/
theorem exists_bound_entireDeriv_div_factorial_ball [NormOneClass X] [NormedAlgebra ℝ X]
    {a : ℕ → X} (ha : IsEntireCoeffSeq a) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ u : X, ‖u‖ ≤ R →
      ‖entireDeriv a k u‖ / (Nat.factorial k : ℝ) ≤ C ^ k := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_bound_majorantDeriv_compact ha (isCompact_Icc (a := (0 : ℝ)) (b := max R 0))
  refine ⟨C, hC, fun k hk u hu ↦ (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr ?_⟩
  exact ((norm_entireDeriv_le_majorantDeriv ha k u).trans (le_abs_self _)).trans
    (hbound k hk ‖u‖ ⟨norm_nonneg u, hu.trans (le_max_left R 0)⟩)

end Majorant

/-- Counterexample showing why the factorial-power bound requires `k ≥ 1`. -/
theorem exists_majorantDeriv_zero_gt_pow_factorial :
    let a : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 0
    IsEntireCoeffSeq a ∧ ∀ C : ℝ, C ^ 0 * (Nat.factorial 0 : ℝ) < |majorantDeriv a 0 0| := by
  refine ⟨isEntireCoeffSeq_iff_forall_summable.mpr fun _ _ ↦ summable_of_ne_finset_zero (s := {0})
    fun n hn ↦ by simp [Finset.mem_singleton.not.mp hn], fun C ↦ ?_⟩
  rw [show majorantDeriv (fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0) 0 0 = 2 by
    rw [majorantDeriv_zero, majorantEval_zero]; simp]
  norm_num

/-- Counterexample documenting the `(n + k)! / n!` factor in `derivCoeff`. -/
theorem tsum_shifted_ne_entireDeriv_one :
    let a : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
    IsEntireCoeffSeq a ∧ (∀ u : ℝ, entireEval a u = u ^ 2) ∧
      entireDeriv a 1 1 = 2 ∧ ∑' n : ℕ, a (n + 1) * (1 : ℝ) ^ n ≠ entireDeriv a 1 1 := by
  intro a
  have hd : entireDeriv a 1 1 = 2 := by
    rw [entireDeriv_apply, entireEval_apply, tsum_eq_single 1]
    · simp [derivCoeff_one, a]; norm_num
    · intro n hn; simp [derivCoeff_one, a, show n + 1 ≠ 2 by omega]
  refine ⟨isEntireCoeffSeq_iff_forall_summable.mpr fun _ _ ↦ summable_of_ne_finset_zero (s := {2})
      fun n hn ↦ by simp [a, Finset.mem_singleton.not.mp hn],
    fun u ↦ by rw [entireEval_apply, tsum_eq_single 2 (fun n hn ↦ by simp [a, hn])]; simp [a], hd,
    ?_⟩
  rw [show ∑' n : ℕ, a (n + 1) * (1 : ℝ) ^ n = 1 by
    rw [tsum_eq_single 1 (fun n hn ↦ by simp [a, show n + 1 ≠ 2 by omega])]; simp [a], hd]
  norm_num

end Papers.arxiv_2303_07348
