module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vakhtang Tsagareishvili, Giorgi Tutberidze,
   Giorgi Cagareishvili, "Unconditional convergence of general Fourier series",
   arXiv:2310.02194v2, https://arxiv.org/abs/2310.02194v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Holder.Normed

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Preliminaries for Unconditional Convergence of General Fourier Series

This module defines the core mathematical objects and elementary estimates from Section 2 of
Vakhtang Tsagareishvili, Giorgi Tutberidze, and Giorgi Cagareishvili, *Unconditional convergence of
general Fourier series* (`arXiv:2310.02194`), formalized under standard Lean axioms on canonical
`Mathlib` and `TauCeti` carriers (`MeasureTheory.Lp`, `Orthonormal`, `lp`, and
`TauCeti.HolderSpace`).

Sequences are indexed by `ℕ` (`0, 1, 2, ...`), corresponding to `1`-based indexing (`1, 2, 3, ...`)
in the source text.

## Main declarations

* `Papers.«arxiv-2310.02194».unitMeasure`, `Papers.«arxiv-2310.02194».L2Unit`: Lebesgue measure
  restricted to `[0, 1]` and the real Hilbert space `L²([0, 1])`.
* `Papers.«arxiv-2310.02194».LipOneUnit`: the Banach space of bounded `1`-Lipschitz functions on
  `[0, 1]`, instantiated via `TauCeti.HolderSpace 1 (Set.Icc (0 : ℝ) 1) ℝ`.
* `Papers.«arxiv-2310.02194».conjP`, `Papers.«arxiv-2310.02194».conjQ`: the conjugate exponents
  `p(ε) = 2 - ε` and `q(ε) = (2 - ε) / (1 - ε)` for `ε ∈ (0, 1)`.
* `Papers.«arxiv-2310.02194».onsCoeff`, `Papers.«arxiv-2310.02194».partialSystemSum`,
  `Papers.«arxiv-2310.02194».meanAntiderivativeNorm`, `Papers.«arxiv-2310.02194».coeffFunctional`,
  `Papers.«arxiv-2310.02194».coeffFunctionalCLM`: Fourier coefficients `C_n(f)`, finite linear
  combinations `P_n(a, x)`, mean antiderivative norms `M_n(a)`, and continuous linear functionals
  `B_n(f)` on `LipOneUnit`.
* `Papers.«arxiv-2310.02194».abel_integral_identity`,
  `Papers.«arxiv-2310.02194».abel_integral_identity_memLp`: discrete integration-by-parts
  decomposition on uniform partitions of `[0, 1]`.
* `Papers.«arxiv-2310.02194».l2_partial_bound`: `ℓ₂`-to-`ℓ_{q(ε)}` partial-sum norm estimate.

## Source correspondence

* Section 2, equations `\eqref{eq1}`, `\eqref{eq2}`, `\eqref{eq*}`, `\eqref{eq7}`:
  `meanAntiderivativeNorm`, `partialSystemSum`, `onsCoeff`, `coeffFunctional`.
* Section 2, equation `\eqref{eq3}` (Lemma 2.1): `abel_integral_identity`,
  `abel_integral_identity_memLp`.
* Section 2, `\label{lemma2}` (Lemma 2.2): `l2_partial_bound`.
-/

public section

namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal BoundedContinuousFunction

/-- Lebesgue measure restricted to the closed unit interval `[0, 1]`. -/
noncomputable def unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `unitMeasure` is a finite measure on `ℝ`. -/
lemma isFiniteMeasure_unitMeasure : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

/-- The real Hilbert space `L²([0, 1])` with respect to Lebesgue measure on `[0, 1]`. -/
abbrev L2Unit : Type :=
  MeasureTheory.Lp ℝ 2 unitMeasure

/-- The Banach space `Lip₁([0, 1])` of `1`-Lipschitz real functions on `[0, 1]`, equipped with the
supremum-plus-Lipschitz norm `‖f‖_∞ + [f]_1`. -/
abbrev LipOneUnit : Type :=
  TauCeti.HolderSpace 1 (Set.Icc (0 : ℝ) 1) ℝ

/-- The sequence space `ℓ^p(ℕ, ℝ)` for a real exponent `p`. -/
abbrev lpSeq (p : ℝ) : Type :=
  lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)

/-- The primal exponent `p(ε) = 2 - ε` associated to `ε ∈ (0, 1)`. -/
def conjP (ε : ℝ) : ℝ :=
  2 - ε

/-- The conjugate exponent `q(ε) = (2 - ε) / (1 - ε)` associated to `ε ∈ (0, 1)`. -/
noncomputable def conjQ (ε : ℝ) : ℝ :=
  (2 - ε) / (1 - ε)

theorem conjP_def (ε : ℝ) : conjP ε = 2 - ε := by unfold conjP; rfl

theorem conjQ_def (ε : ℝ) : conjQ ε = (2 - ε) / (1 - ε) := by unfold conjQ; rfl

/-- Positivity of `p(ε) = 2 - ε` for `ε < 1`. -/
lemma conjP_pos {ε : ℝ} (hε1 : ε < 1) : 0 < conjP ε := by
  unfold conjP; linarith

/-- Lower bound `1 < p(ε)` for `ε < 1`. -/
lemma one_lt_conjP {ε : ℝ} (hε1 : ε < 1) : 1 < conjP ε := by
  unfold conjP; linarith

/-- Upper bound `p(ε) < 2` for `0 < ε`. -/
lemma conjP_lt_two {ε : ℝ} (hε0 : 0 < ε) : conjP ε < 2 := by
  unfold conjP; linarith

/-- Positivity of `q(ε) = (2 - ε) / (1 - ε)` for `ε < 1`. -/
lemma conjQ_pos {ε : ℝ} (hε1 : ε < 1) : 0 < conjQ ε := by
  unfold conjQ
  exact div_pos (by linarith) (by linarith)

/-- Lower bound `2 < q(ε)` for `ε ∈ (0, 1)`. -/
lemma two_lt_conjQ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 2 < conjQ ε := by
  unfold conjQ
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- Hölder conjugacy of `p(ε) = 2 - ε` and `q(ε) = (2 - ε) / (1 - ε)` for `ε ∈ (0, 1)`. -/
lemma holderConjugate_conjP_conjQ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.HolderConjugate (conjP ε) (conjQ ε) := by
  refine ⟨?_, conjP_pos hε1, conjQ_pos hε1⟩
  unfold conjP conjQ
  have h1 : (2 - ε) ≠ 0 := by linarith
  have h2 : (1 - ε) ≠ 0 := by linarith
  field_simp
  ring

/-- Every element `a ∈ ℓ^p(ℕ, ℝ)` with `0 < p` satisfies `∑' n, |a n|^p < ∞`. -/
lemma summable_rpow_norm_lpSeq {p : ℝ} (hp : 0 < p) (a : lpSeq p) :
    Summable (fun n ↦ |a n| ^ p) := by
  have hp0 : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp.le]; exact hp
  have hsum := (lp.hasSum_norm hp0 a).summable
  rw [ENNReal.toReal_ofReal hp.le] at hsum
  simpa [Real.norm_eq_abs] using hsum

/-- The `n`-th Fourier coefficient `C_n(f) = ∫₀¹ f(x) φ_n(x) dx` of `f : ℝ → ℝ` with respect to an
orthonormal system `φ : ℕ → L2Unit`. -/
noncomputable def onsCoeff (φ : ℕ → L2Unit) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x * (φ n : ℝ → ℝ) x

theorem onsCoeff_def (φ : ℕ → L2Unit) (f : ℝ → ℝ) (n : ℕ) :
    onsCoeff φ f n = ∫ x in (0 : ℝ)..1, f x * (φ n : ℝ → ℝ) x := by unfold onsCoeff; rfl

/-- The finite linear combination `P_n(a, x) = ∑_{k < n} a_k φ_k(x)`. -/
noncomputable def partialSystemSum (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, a k * (φ k : ℝ → ℝ) x

theorem partialSystemSum_def (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    partialSystemSum φ a n x = ∑ k ∈ Finset.range n, a k * (φ k : ℝ → ℝ) x := by
  unfold partialSystemSum; rfl

/-- The finite linear combination `∑_{k < n} a_k • φ_k` inside `L2Unit`. -/
noncomputable def partialSystemSumLp (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) : L2Unit :=
  ∑ k ∈ Finset.range n, a k • φ k

theorem partialSystemSumLp_def (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) :
    partialSystemSumLp φ a n = ∑ k ∈ Finset.range n, a k • φ k := by
  unfold partialSystemSumLp; rfl

/-- The mean antiderivative functional
`M_n(a) = (1 / n) ∑_{i=1}^{n-1} |∫₀^{i/n} P_n(a, x) dx|`. -/
noncomputable def meanAntiderivativeNorm (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1),
    |∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), partialSystemSum φ a n x|

theorem meanAntiderivativeNorm_def (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) :
    meanAntiderivativeNorm φ a n =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1),
        |∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), partialSystemSum φ a n x| := by
  unfold meanAntiderivativeNorm; rfl

lemma meanAntiderivativeNorm_nonneg (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) :
    0 ≤ meanAntiderivativeNorm φ a n := by
  unfold meanAntiderivativeNorm
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `n`-th partial pairing functional `B_n(a)(f) = ∑_{k < n} C_k(f) a_k`. -/
noncomputable def coeffFunctional (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, onsCoeff φ f k * a k

theorem coeffFunctional_def (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    coeffFunctional φ a n f = ∑ k ∈ Finset.range n, onsCoeff φ f k * a k := by
  unfold coeffFunctional; rfl

/-- `unitMeasure` equals Lebesgue measure restricted to `(0, 1]`. -/
lemma unitMeasure_eq_Ioc : unitMeasure = MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  unfold unitMeasure
  exact MeasureTheory.Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- For `f ∈ L²([0, 1])`, the Fourier coefficient `onsCoeff φ f n` equals the Hilbert inner product
`⟪f, φ n⟫_ℝ`. -/
lemma onsCoeff_eq_inner (φ : ℕ → L2Unit) (f : L2Unit) (n : ℕ) :
    onsCoeff φ (f : ℝ → ℝ) n = inner ℝ f (φ n) := by
  rw [onsCoeff_def, intervalIntegral.integral_of_le zero_le_one, ← unitMeasure_eq_Ioc,
    MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with x
  simp [mul_comm]

/-- A.e. agreement on `[0, 1]` between the `L2Unit` sum `partialSystemSumLp` and the pointwise
sum `partialSystemSum`. -/
lemma partialSystemSumLp_ae_eq (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) :
    (partialSystemSumLp φ a n : ℝ → ℝ) =ᵐ[unitMeasure] partialSystemSum φ a n := by
  induction n with
  | zero =>
    simp only [partialSystemSumLp, Finset.range_zero, Finset.sum_empty]
    have hz : ((0 : L2Unit) : ℝ → ℝ) =ᵐ[unitMeasure] (0 : ℝ → ℝ) :=
      MeasureTheory.Lp.coeFn_zero ℝ 2 unitMeasure
    filter_upwards [hz] with x hx
    rw [hx]
    simp [partialSystemSum]
  | succ n ih =>
    rw [partialSystemSumLp_def, Finset.sum_range_succ, ← partialSystemSumLp_def]
    have hadd := MeasureTheory.Lp.coeFn_add (partialSystemSumLp φ a n) (a n • φ n)
    have hsmul := MeasureTheory.Lp.coeFn_smul (a n) (φ n)
    filter_upwards [ih, hadd, hsmul] with x h1 h2 h3
    rw [h2, Pi.add_apply, h1, h3, Pi.smul_apply, smul_eq_mul]
    simp [partialSystemSum, Finset.sum_range_succ]

/-- Every element of `L2Unit` is interval integrable on `[0, 1]`. -/
lemma intervalIntegrable_of_L2Unit (g : L2Unit) :
    IntervalIntegrable (g : ℝ → ℝ) MeasureTheory.volume 0 1 := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hmem : MemLp (g : ℝ → ℝ) 2 unitMeasure := Lp.memLp g
  have hint : Integrable (g : ℝ → ℝ) unitMeasure := hmem.integrable one_le_two
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
    ← unitMeasure_eq_Ioc]
  exact hint

/-- Every `partialSystemSum φ a n` is interval integrable on `[0, 1]`. -/
lemma intervalIntegrable_partialSystemSum (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (partialSystemSum φ a n) MeasureTheory.volume 0 1 := by
  induction n with
  | zero =>
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((integrableOn_const (C := (0 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun x _ ↦ by simp [partialSystemSum]) measurableSet_Ioc)
  | succ n ih =>
    have hstep : IntervalIntegrable (fun x ↦ a n * (φ n : ℝ → ℝ) x) MeasureTheory.volume 0 1 :=
      (intervalIntegrable_of_L2Unit (φ n)).const_mul (a n)
    have hsum : IntegrableOn (fun x ↦ partialSystemSum φ a n x + a n * (φ n : ℝ → ℝ) x)
        (Set.Ioc 0 1) MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (ih.add hstep)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hsum.congr_fun
      (fun x _ ↦ by simp [partialSystemSum, Finset.sum_range_succ]) measurableSet_Ioc

/-- Norm squared of `partialSystemSumLp φ a n` for an orthonormal system `φ`. -/
lemma norm_partialSystemSumLp_sq {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ) (a : ℕ → ℝ) (n : ℕ) :
    ‖partialSystemSumLp φ a n‖ ^ 2 = ∑ k ∈ Finset.range n, (a k) ^ 2 := by
  induction n with
  | zero =>
    simp [partialSystemSumLp]
  | succ n ih =>
    rw [partialSystemSumLp_def, Finset.sum_range_succ, ← partialSystemSumLp_def,
      Finset.sum_range_succ, norm_add_sq_real, ih]
    have horth : inner ℝ (partialSystemSumLp φ a n) (a n • φ n) = 0 := by
      rw [partialSystemSumLp_def, sum_inner]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≠ n := Nat.ne_of_lt (Finset.mem_range.mp hk)
      rw [inner_smul_left, inner_smul_right, hφ.2 hkn]
      simp
    rw [horth, norm_smul, Real.norm_eq_abs, hφ.1 n, mul_one, sq_abs]
    ring

/-- Pythagoras / Parseval identity on `[0, 1]` for finite linear combinations of an orthonormal
system `φ`. -/
lemma integral_partialSystemSum_sq {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ) (a : ℕ → ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (partialSystemSum φ a n x) ^ 2 = ∑ k ∈ Finset.range n, (a k) ^ 2 := by
  have hae := partialSystemSumLp_ae_eq φ a n
  have hsq_ae : (fun x ↦ (partialSystemSum φ a n x) ^ 2) =ᵐ[unitMeasure]
      (fun x ↦ ((partialSystemSumLp φ a n : ℝ → ℝ) x) ^ 2) := by
    filter_upwards [hae] with x hx
    rw [hx]
  rw [intervalIntegral.integral_of_le zero_le_one, ← unitMeasure_eq_Ioc,
    MeasureTheory.integral_congr_ae hsq_ae]
  have hnorm : ∫ x, ((partialSystemSumLp φ a n : ℝ → ℝ) x) ^ 2 ∂unitMeasure =
      ‖partialSystemSumLp φ a n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simp [sq]
  rw [hnorm]
  exact norm_partialSystemSumLp_sq hφ a n

/-- `L¹` bound on `partialSystemSum φ a n` over `[0, 1]` via Cauchy–Schwarz in `L²([0, 1])`. -/
lemma integral_abs_partialSystemSum_le {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ)
    (a : ℕ → ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, |partialSystemSum φ a n x| ≤
      Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hone_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 unitMeasure := memLp_const (1 : ℝ)
  let u1 : L2Unit := hone_mem.toLp (fun _ : ℝ ↦ (1 : ℝ))
  let g : L2Unit := partialSystemSumLp φ a n
  have hg_abs_mem : MemLp (fun x ↦ |(g : ℝ → ℝ) x|) 2 unitMeasure := (Lp.memLp g).norm
  let gabs : L2Unit := hg_abs_mem.toLp (fun x ↦ |(g : ℝ → ℝ) x|)
  have hint_eq : ∫ x in (0 : ℝ)..1, |partialSystemSum φ a n x| = inner ℝ u1 gabs := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← unitMeasure_eq_Ioc,
      MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    have h1 := hone_mem.coeFn_toLp
    have h2 := hg_abs_mem.coeFn_toLp
    have h3 := partialSystemSumLp_ae_eq φ a n
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    simp [mul_comm]
  have hu1_norm : ‖u1‖ ≤ 1 := by
    have hsq : ‖u1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have h1 := hone_mem.coeFn_toLp
      have hint1 : ∫ x, inner ℝ ((u1 : ℝ → ℝ) x) ((u1 : ℝ → ℝ) x) ∂unitMeasure =
          ∫ _ : ℝ, (1 : ℝ) ∂unitMeasure := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [h1] with x hx
        change inner ℝ (((hone_mem.toLp (fun _ : ℝ ↦ (1 : ℝ))) : L2Unit) x)
          (((hone_mem.toLp (fun _ : ℝ ↦ (1 : ℝ))) : L2Unit) x) = 1
        rw [hx]
        simp
      rw [hint1, MeasureTheory.integral_const, unitMeasure]
      simp [Measure.real, Real.volume_Icc]
    nlinarith [norm_nonneg u1]
  have hgabs_norm : ‖gabs‖ = ‖g‖ := by
    have h1 := MeasureTheory.Lp.norm_toLp (fun x ↦ |(g : ℝ → ℝ) x|) hg_abs_mem
    have h2 : eLpNorm (fun x ↦ |(g : ℝ → ℝ) x|) 2 unitMeasure = eLpNorm (g : ℝ → ℝ) 2 unitMeasure :=
      eLpNorm_norm (g : ℝ → ℝ) (Lp.aestronglyMeasurable g)
    rw [h1, h2, MeasureTheory.Lp.norm_def]
  have hg_norm : ‖g‖ = Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) := by
    rw [← norm_partialSystemSumLp_sq hφ a n, Real.sqrt_sq (norm_nonneg _)]
  calc
    ∫ x in (0 : ℝ)..1, |partialSystemSum φ a n x| = inner ℝ u1 gabs := hint_eq
    _ ≤ ‖u1‖ * ‖gabs‖ := real_inner_le_norm u1 gabs
    _ ≤ 1 * ‖g‖ := by
      rw [hgabs_norm]
      exact mul_le_mul_of_nonneg_right hu1_norm (norm_nonneg g)
    _ = Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) := by rw [one_mul, hg_norm]

/-- Subinterval integral bound `|∫_{a'}^{b'} P_n(a, x) dx| ≤ (∑_{k < n} a_k²)^{1/2}` for
`0 ≤ a' ≤ b' ≤ 1`. -/
lemma abs_subintervalIntegral_partialSystemSum_le {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ)
    (a : ℕ → ℝ) (n : ℕ) {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    |∫ x in u..v, partialSystemSum φ a n x| ≤ Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) := by
  have hint : IntervalIntegrable (partialSystemSum φ a n) MeasureTheory.volume 0 1 :=
    intervalIntegrable_partialSystemSum φ a n
  have h1 : |∫ x in u..v, partialSystemSum φ a n x| ≤ ∫ x in u..v, |partialSystemSum φ a n x| :=
    intervalIntegral.abs_integral_le_integral_abs huv
  have h2 :
      ∫ x in u..v, |partialSystemSum φ a n x| ≤ ∫ x in (0 : ℝ)..1, |partialSystemSum φ a n x| :=
    intervalIntegral.integral_mono_interval hu0 huv hv1
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint.abs
  exact h1.trans (h2.trans (integral_abs_partialSystemSum_le hφ a n))

/-- Integral representation `\eqref{eq7}`: `B_n(a)(f) = ∫₀¹ f(x) P_n(a, x) dx` for any
continuous `f` on `[0, 1]`. -/
lemma coeffFunctional_eq_integral (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    coeffFunctional φ a n f = ∫ x in (0 : ℝ)..1, f x * partialSystemSum φ a n x := by
  unfold coeffFunctional onsCoeff partialSystemSum
  have hint : ∀ k ∈ Finset.range n,
      Integrable (fun x ↦ f x * (a k * (φ k : ℝ → ℝ) x)) unitMeasure := by
    intro k _
    have hcont : ContinuousOn (fun x ↦ a k * f x) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul hf
    have hmul := (intervalIntegrable_of_L2Unit (φ k)).continuousOn_mul hcont
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← unitMeasure_eq_Ioc] at hmul
    refine hmul.congr ?_
    filter_upwards with x
    ring
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← unitMeasure_eq_Ioc]
  have hsum_push :
      ∑ k ∈ Finset.range n, (∫ x, f x * (φ k : ℝ → ℝ) x ∂unitMeasure) * a k =
        ∑ k ∈ Finset.range n, ∫ x, f x * (a k * (φ k : ℝ → ℝ) x) ∂unitMeasure := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← MeasureTheory.integral_mul_const]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    ring
  rw [hsum_push]
  have hfin_int : ∀ m ≤ n,
      Integrable (fun x ↦ ∑ k ∈ Finset.range m, f x * (a k * (φ k : ℝ → ℝ) x)) unitMeasure ∧
      ∑ k ∈ Finset.range m, ∫ x, f x * (a k * (φ k : ℝ → ℝ) x) ∂unitMeasure =
        ∫ x, ∑ k ∈ Finset.range m, f x * (a k * (φ k : ℝ → ℝ) x) ∂unitMeasure := by
    intro m hm
    induction m with
    | zero =>
      simp
    | succ m ih =>
      obtain ⟨hsum_int, heq⟩ := ih (Nat.le_of_lt hm)
      have hm_int : Integrable (fun x ↦ f x * (a m * (φ m : ℝ → ℝ) x)) unitMeasure :=
        hint m (Finset.mem_range.mpr hm)
      refine ⟨?_, ?_⟩
      · have hadd := hsum_int.add hm_int
        refine hadd.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [Finset.sum_range_succ]
      · rw [Finset.sum_range_succ, heq, ← MeasureTheory.integral_add hsum_int hm_int]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [Finset.sum_range_succ]
  rw [(hfin_int n le_rfl).2]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with x
  rw [Finset.mul_sum]

/-- Canonical Lipschitz extension of an element `f : LipOneUnit` from `[0, 1]` to `ℝ` via
nearest-point projection `Set.projIcc 0 1 zero_le_one`. -/
noncomputable def lipOneExtend (f : LipOneUnit) (x : ℝ) : ℝ :=
  f (Set.projIcc (0 : ℝ) 1 zero_le_one x)

lemma lipOneExtend_eq_of_mem {f : LipOneUnit} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    lipOneExtend f x = f ⟨x, hx⟩ := by
  unfold lipOneExtend
  rw [Set.projIcc_of_mem zero_le_one hx]

lemma abs_lipOneExtend_le_norm (f : LipOneUnit) (x : ℝ) :
    |lipOneExtend f x| ≤ ‖f‖ := by
  unfold lipOneExtend
  have h1 : ‖f.toBoundedContinuousFunction (Set.projIcc 0 1 zero_le_one x)‖ ≤
      ‖f.toBoundedContinuousFunction‖ :=
    f.toBoundedContinuousFunction.norm_coe_le_norm _
  rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] at h1
  exact h1.trans (TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le f)

lemma lipschitzWith_lipOneExtend (f : LipOneUnit) :
    LipschitzWith ‖f‖₊ (lipOneExtend f) := by
  have hf : HolderWith ‖f‖₊ 1 f := TauCeti.HolderSpace.holderWith_nnnorm f
  rw [holderWith_one] at hf
  have hcomp : LipschitzWith (‖f‖₊ * 1) (lipOneExtend f) :=
    hf.comp (LipschitzWith.projIcc zero_le_one)
  simpa only [mul_one] using hcomp

lemma continuous_lipOneExtend (f : LipOneUnit) : Continuous (lipOneExtend f) :=
  (lipschitzWith_lipOneExtend f).continuous

/-- Promote a `K`-Lipschitz function on `[0, 1]` to an element of `LipOneUnit`. -/
noncomputable def lipOneOfLipschitzOn {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Set.Icc (0 : ℝ) 1)) : LipOneUnit :=
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.1, (lipschitzOnWith_iff_restrict.mp hf).continuous⟩
  have hmem : MemHolder (1 : ℝ≥0) g :=
    (holderWith_one.mpr (lipschitzOnWith_iff_restrict.mp hf)).memHolder
  TauCeti.HolderSpace.ofBoundedContinuousFunction (BoundedContinuousFunction.mkOfCompact g) hmem

lemma lipOneOfLipschitzOn_apply {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Set.Icc (0 : ℝ) 1)) (x : Set.Icc (0 : ℝ) 1) :
    lipOneOfLipschitzOn hf x = f x.1 := by
  dsimp only [lipOneOfLipschitzOn]
  exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- The continuous linear functional `B_n(a) : LipOneUnit →L[ℝ] ℝ` given by
`f ↦ ∑_{k < n} C_k(f) a_k`. -/
noncomputable def coeffFunctionalCLM (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) :
    LipOneUnit →L[ℝ] ℝ :=
  let L : LipOneUnit →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ coeffFunctional φ a n (lipOneExtend f)
      map_add' := fun f g ↦ by
        simp only [coeffFunctional, onsCoeff, lipOneExtend, TauCeti.HolderSpace.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hint1 : IntervalIntegrable
            (fun x ↦ f (Set.projIcc 0 1 zero_le_one x) * (φ k : ℝ → ℝ) x)
            MeasureTheory.volume 0 1 :=
          (intervalIntegrable_of_L2Unit (φ k)).continuousOn_mul
            ((continuous_lipOneExtend f).continuousOn)
        have hint2 : IntervalIntegrable
            (fun x ↦ g (Set.projIcc 0 1 zero_le_one x) * (φ k : ℝ → ℝ) x)
            MeasureTheory.volume 0 1 :=
          (intervalIntegrable_of_L2Unit (φ k)).continuousOn_mul
            ((continuous_lipOneExtend g).continuousOn)
        rw [← add_mul, ← intervalIntegral.integral_add hint1 hint2]
        have hfun : ∀ x,
            (f (Set.projIcc 0 1 zero_le_one x) + g (Set.projIcc 0 1 zero_le_one x)) *
              (φ k : ℝ → ℝ) x =
            f (Set.projIcc 0 1 zero_le_one x) * (φ k : ℝ → ℝ) x +
              g (Set.projIcc 0 1 zero_le_one x) * (φ k : ℝ → ℝ) x := fun _ ↦ add_mul _ _ _
        simp_rw [hfun]
      map_smul' := fun c f ↦ by
        simp only [coeffFunctional, onsCoeff, lipOneExtend, TauCeti.HolderSpace.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmul : ∀ x, c * f (Set.projIcc 0 1 zero_le_one x) * (φ k : ℝ → ℝ) x =
            c * (f (Set.projIcc 0 1 zero_le_one x) * (φ k : ℝ → ℝ) x) := fun _ ↦ by ring
        simp_rw [hmul, intervalIntegral.integral_const_mul]
        ring }
  let C : ℝ := ∑ k ∈ Finset.range n, |a k| * ∫ x in (0 : ℝ)..1, |(φ k : ℝ → ℝ) x|
  LinearMap.mkContinuous L C fun f ↦ by
    rw [Real.norm_eq_abs]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, coeffFunctional, onsCoeff]
    calc
      |∑ k ∈ Finset.range n, (∫ x in (0 : ℝ)..1, lipOneExtend f x * (φ k : ℝ → ℝ) x) * a k|
        ≤ ∑ k ∈ Finset.range n,
            |(∫ x in (0 : ℝ)..1, lipOneExtend f x * (φ k : ℝ → ℝ) x) * a k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range n,
            |a k| * |∫ x in (0 : ℝ)..1, lipOneExtend f x * (φ k : ℝ → ℝ) x| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, mul_comm]
      _ ≤ ∑ k ∈ Finset.range n,
            |a k| * ∫ x in (0 : ℝ)..1, |lipOneExtend f x * (φ k : ℝ → ℝ) x| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (intervalIntegral.abs_integral_le_integral_abs zero_le_one) (abs_nonneg _)
      _ ≤ ∑ k ∈ Finset.range n,
            |a k| * ∫ x in (0 : ℝ)..1, ‖f‖ * |(φ k : ℝ → ℝ) x| := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hint1 : IntervalIntegrable
              (fun x ↦ |lipOneExtend f x * (φ k : ℝ → ℝ) x|) MeasureTheory.volume 0 1 :=
            ((intervalIntegrable_of_L2Unit (φ k)).continuousOn_mul
              (continuous_lipOneExtend f).continuousOn).abs
          have hint2 : IntervalIntegrable
              (fun x ↦ ‖f‖ * |(φ k : ℝ → ℝ) x|) MeasureTheory.volume 0 1 :=
            (intervalIntegrable_of_L2Unit (φ k)).abs.const_mul ‖f‖
          refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun x _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_lipOneExtend_le_norm f x) (abs_nonneg _)
      _ = C * ‖f‖ := by
          simp only [C, intervalIntegral.integral_const_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

lemma coeffFunctionalCLM_apply (φ : ℕ → L2Unit) (a : ℕ → ℝ) (n : ℕ) (f : LipOneUnit) :
    coeffFunctionalCLM φ a n f = coeffFunctional φ a n (lipOneExtend f) := by
  unfold coeffFunctionalCLM
  rw [LinearMap.mkContinuous_apply]
  rfl

/-- **Lemma 2.1** (`\eqref{eq3}`): Discrete integration-by-parts decomposition of `∫₀¹ f(x) F(x) dx`
over the uniform partition `0, 1/n, ..., n/n` for `1 ≤ n`. -/
theorem abel_integral_identity {f F : ℝ → ℝ}
    (hfF : IntervalIntegrable (fun x ↦ f x * F x) MeasureTheory.volume 0 1)
    (hF : IntervalIntegrable F MeasureTheory.volume 0 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, f x * F x =
      (∑ i ∈ Finset.Icc 1 (n - 1),
        (f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)) * ∫ x in (0 : ℝ)..((i : ℝ) / n), F x) +
      (∑ i ∈ Finset.Icc 1 n,
        ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), (f x - f ((i : ℝ) / n)) * F x) +
      f 1 * ∫ x in (0 : ℝ)..1, F x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let pt : ℕ → ℝ := fun i ↦ (i : ℝ) / (n : ℝ)
  have hpt_mem : ∀ i ≤ n, pt i ∈ Set.uIcc (0 : ℝ) 1 := by
    intro i hi
    rw [Set.uIcc_of_le zero_le_one]
    refine ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le, ?_⟩
    rw [div_le_one hn_pos]
    exact Nat.cast_le.mpr hi
  have hint_prod : IntervalIntegrable (fun x ↦ f x * F x) MeasureTheory.volume 0 1 := hfF
  have hpart1 :
      ∫ x in (0 : ℝ)..1, f x * F x =
        ∑ i ∈ Finset.range n, ∫ x in pt i..pt (i + 1), f x * F x := by
    have h0 : pt 0 = 0 := by simp [pt]
    have hn1 : pt n = 1 := by simp [pt, div_self hn_ne]
    rw [← h0, ← hn1]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦ ?_).symm
    have hi1 : i + 1 ≤ n := hi
    exact hint_prod.mono_set (Set.uIcc_subset_uIcc
      (hpt_mem i (Nat.le_of_lt hi1)) (hpt_mem (i + 1) hi1))
  have hpart2 :
      (∑ i ∈ Finset.Icc 1 n,
        ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), (f x - f ((i : ℝ) / n)) * F x) =
      (∑ i ∈ Finset.range n, ∫ x in pt i..pt (i + 1), f x * F x) -
      (∑ i ∈ Finset.range n, f (pt (i + 1)) * ∫ x in pt i..pt (i + 1), F x) := by
    have hshift :
        (∑ i ∈ Finset.Icc 1 n,
          ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), (f x - f ((i : ℝ) / n)) * F x) =
        ∑ i ∈ Finset.range n, ∫ x in pt i..pt (i + 1), (f x - f (pt (i + 1))) * F x := by
      have hbi : Finset.Icc 1 n = Finset.image (fun j ↦ j + 1) (Finset.range n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hk1, hkn⟩
          exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hjn, rfl⟩
          omega
      rw [hbi, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [pt]
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i + 1 ≤ n := Finset.mem_range.mp hi
    have hsub_uIcc := Set.uIcc_subset_uIcc (hpt_mem i (Nat.le_of_lt hi1)) (hpt_mem (i + 1) hi1)
    have h1 : IntervalIntegrable (fun x ↦ f x * F x) MeasureTheory.volume (pt i) (pt (i + 1)) :=
      hint_prod.mono_set hsub_uIcc
    have h2 : IntervalIntegrable (fun x ↦ f (pt (i + 1)) * F x)
        MeasureTheory.volume (pt i) (pt (i + 1)) :=
      (hF.mono_set hsub_uIcc).const_mul _
    have hlin : (fun x ↦ (f x - f (pt (i + 1))) * F x) =
        fun x ↦ f x * F x - f (pt (i + 1)) * F x := funext fun _ ↦ sub_mul _ _ _
    rw [hlin, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  let S : ℕ → ℝ := fun i ↦ ∫ x in (0 : ℝ)..pt i, F x
  have hS0 : S 0 = 0 := by simp [S, pt]
  have hSn : S n = ∫ x in (0 : ℝ)..1, F x := by simp [S, pt, div_self hn_ne]
  have hS_diff : ∀ i < n, ∫ x in pt i..pt (i + 1), F x = S (i + 1) - S i := by
    intro i hi
    have hi1 : i + 1 ≤ n := hi
    have h0_eq : (0 : ℝ) = pt 0 := by simp [pt]
    have hF0 : IntervalIntegrable F MeasureTheory.volume 0 (pt i) := by
      rw [h0_eq]
      exact hF.mono_set (Set.uIcc_subset_uIcc (hpt_mem 0 (Nat.zero_le n))
        (hpt_mem i (Nat.le_of_lt hi1)))
    have hF1 : IntervalIntegrable F MeasureTheory.volume (pt i) (pt (i + 1)) :=
      hF.mono_set (Set.uIcc_subset_uIcc (hpt_mem i (Nat.le_of_lt hi1)) (hpt_mem (i + 1) hi1))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hF0 hF1
    linarith [show S (i + 1) = ∫ x in (0 : ℝ)..pt (i + 1), F x from rfl,
      show S i = ∫ x in (0 : ℝ)..pt i, F x from rfl]
  have habel :
      ∑ i ∈ Finset.range n, f (pt (i + 1)) * (S (i + 1) - S i) =
        (∑ i ∈ Finset.Icc 1 (n - 1), (f (pt i) - f (pt (i + 1))) * S i) + f 1 * S n := by
    have hsplit :
        ∑ i ∈ Finset.range n, f (pt (i + 1)) * (S (i + 1) - S i) =
          (∑ i ∈ Finset.range n, f (pt (i + 1)) * S (i + 1)) -
          (∑ i ∈ Finset.range n, f (pt (i + 1)) * S i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
    rw [hsplit]
    have hbi : Finset.Icc 1 (n - 1) = Finset.image (fun j ↦ j + 1) (Finset.range (n - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hk1, hkn⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hjn, rfl⟩; omega
    have hsum1 :
        ∑ i ∈ Finset.range n, f (pt (i + 1)) * S (i + 1) =
          (∑ i ∈ Finset.Icc 1 (n - 1), f (pt i) * S i) + f 1 * S n := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [hn_eq, Finset.sum_range_succ]
      have hptn : pt ((n - 1) + 1) = 1 := by
        rw [← hn_eq]; simp [pt, div_self hn_ne]
      rw [hptn, ← hn_eq, hbi, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    have hsum2 :
        ∑ i ∈ Finset.range n, f (pt (i + 1)) * S i =
          ∑ i ∈ Finset.Icc 1 (n - 1), f (pt (i + 1)) * S i := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [hn_eq, Finset.sum_range_succ']
      simp only [hS0, mul_zero, add_zero]
      rw [hbi, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    rw [hsum1, hsum2]
    have hdiff_sum :
        ∑ x ∈ Finset.Icc 1 (n - 1), (f (pt x) - f (pt (x + 1))) * S x =
          (∑ x ∈ Finset.Icc 1 (n - 1), f (pt x) * S x) -
          ∑ x ∈ Finset.Icc 1 (n - 1), f (pt (x + 1)) * S x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ sub_mul _ _ _
    rw [hdiff_sum]
    abel
  rw [hpart1, hpart2]
  have hsum_eq :
      ∑ i ∈ Finset.range n, f (pt (i + 1)) * ∫ x in pt i..pt (i + 1), F x =
        ∑ i ∈ Finset.range n, f (pt (i + 1)) * (S (i + 1) - S i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hS_diff i (Finset.mem_range.mp hi)]
  rw [hsum_eq, habel, hSn]
  have hpt_comm : ∀ i, (i : ℝ) * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ * (i : ℝ) := fun _ ↦ mul_comm _ _
  simp only [pt, S, div_eq_mul_inv, hpt_comm]
  abel

/-- **Lemma 2.1 (`L²` hypotheses)** (`\eqref{eq3}`): Discrete integration-by-parts decomposition
for `f, F ∈ L²([0, 1])`. -/
theorem abel_integral_identity_memLp {f F : ℝ → ℝ}
    (hf : MemLp f 2 unitMeasure) (hF : MemLp F 2 unitMeasure) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, f x * F x =
      (∑ i ∈ Finset.Icc 1 (n - 1),
        (f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)) * ∫ x in (0 : ℝ)..((i : ℝ) / n), F x) +
      (∑ i ∈ Finset.Icc 1 n,
        ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), (f x - f ((i : ℝ) / n)) * F x) +
      f 1 * ∫ x in (0 : ℝ)..1, F x := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hfF : IntervalIntegrable (fun x ↦ f x * F x) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← unitMeasure_eq_Ioc]
    exact hf.integrable_mul hF
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← unitMeasure_eq_Ioc]
    exact hF.integrable one_le_two
  exact abel_integral_identity hfF hF_int hn

/-- **Lemma 2.2** (`\label{lemma2}`): For `ε ∈ (0, 1)` and `q(ε) = (2 - ε) / (1 - ε) > 2`,
`(1 / n) (∑_{k < n} a_k²)^{1/2} ≤ n^{-1/2 - 1/q(ε)} (∑_{k < n} |a_k|^{q(ε)})^{1/q(ε)}`. -/
theorem l2_partial_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ) - 1 / conjQ ε) *
        (∑ k ∈ Finset.range n, |a k| ^ conjQ ε) ^ (1 / conjQ ε) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq2 : 2 < conjQ ε := two_lt_conjQ hε0 hε1
  have hq_pos : 0 < conjQ ε := by linarith
  let r : ℝ := conjQ ε / 2
  have hr1 : 1 < r := by
    dsimp [r]; rw [one_lt_div zero_lt_two]; exact hq2
  have hr_conj : Real.HolderConjugate r (r / (r - 1)) :=
    Real.HolderConjugate.conjExponent hr1
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.range n)
    (fun k ↦ (a k) ^ 2) (fun _ ↦ (1 : ℝ)) hr_conj
  simp only [abs_of_nonneg (sq_nonneg (_ : ℝ)), abs_one, Real.one_rpow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hholder
  have hrpow_eq : ∀ k ∈ Finset.range n, ((a k) ^ 2) ^ r = |a k| ^ conjQ ε := by
    intro k _
    rw [← sq_abs (a k), ← Real.rpow_natCast |a k| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp [r]; ring
  have hsum_rpow : ∑ k ∈ Finset.range n, ((a k) ^ 2) ^ r =
      ∑ k ∈ Finset.range n, |a k| ^ conjQ ε :=
    Finset.sum_congr rfl hrpow_eq
  rw [hsum_rpow] at hholder
  have hsqrt_le :
      Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) ≤
        (∑ k ∈ Finset.range n, |a k| ^ conjQ ε) ^ (1 / conjQ ε) *
          (n : ℝ) ^ (1 / 2 - 1 / conjQ ε) := by
    have hsqrt_eq : Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) =
        (∑ k ∈ Finset.range n, (a k) ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [hsqrt_eq]
    have hmono := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hholder
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine hmono.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
      (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      ← Real.rpow_mul hn_pos.le]
    congr 1
    · congr 1; dsimp [r]; field_simp
    · congr 1; dsimp [r]; field_simp
  calc
    (1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2)
      ≤ (1 / (n : ℝ)) * ((∑ k ∈ Finset.range n, |a k| ^ conjQ ε) ^ (1 / conjQ ε) *
          (n : ℝ) ^ (1 / 2 - 1 / conjQ ε)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 / 2 - 1 / conjQ ε)) *
          (∑ k ∈ Finset.range n, |a k| ^ conjQ ε) ^ (1 / conjQ ε) := by
        rw [one_div, Real.rpow_neg_one]; ring
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ) - 1 / conjQ ε) *
          (∑ k ∈ Finset.range n, |a k| ^ conjQ ε) ^ (1 / conjQ ε) := by
        rw [← Real.rpow_add hn_pos]
        congr 2; ring

/-- Uniform bound `(1 / n) (∑_{k < n} a_k²)^{1/2} ≤ ‖a‖` for any `a ∈ ℓ^{q(ε)}(ℕ, ℝ)`. -/
lemma l2_partial_bound_lpSeq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (a : lpSeq (conjQ ε))
    {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) ≤ ‖a‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hq_pos : 0 < conjQ ε := conjQ_pos hε1
  have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ) - 1 / conjQ ε) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos hn_ge_one ?_
    have : 0 < 1 / conjQ ε := one_div_pos.mpr hq_pos
    linarith
  have h2 : (∑ k ∈ Finset.range n, |a k| ^ conjQ ε) ^ (1 / conjQ ε) ≤ ‖a‖ := by
    have hsum : ∑ k ∈ Finset.range n, |a k| ^ conjQ ε ≤ ∑' k, |a k| ^ conjQ ε :=
      (summable_rpow_norm_lpSeq hq_pos a).sum_le_tsum (Finset.range n)
        fun _ _ ↦ by positivity
    have hnorm_eq : ‖a‖ = (∑' k, |a k| ^ conjQ ε) ^ (1 / conjQ ε) := by
      have hp0 : 0 < (ENNReal.ofReal (conjQ ε)).toReal := by
        rw [ENNReal.toReal_ofReal hq_pos.le]; exact hq_pos
      rw [lp.norm_eq_tsum_rpow hp0 a, ENNReal.toReal_ofReal hq_pos.le]
      simp only [Real.norm_eq_abs]
    rw [hnorm_eq]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum (by positivity)
  calc
    (1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2)
      ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - 1 / conjQ ε) *
          (∑ k ∈ Finset.range n, |a k| ^ conjQ ε) ^ (1 / conjQ ε) :=
        l2_partial_bound hε0 hε1 a hn
    _ ≤ 1 * ‖a‖ :=
        mul_le_mul h1 h2
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) zero_le_one
    _ = ‖a‖ := one_mul _

end Papers.arxiv_2310_02194
