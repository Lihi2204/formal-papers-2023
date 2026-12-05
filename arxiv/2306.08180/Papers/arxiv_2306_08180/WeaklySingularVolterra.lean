module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2306_08180.VolterraDomain

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Weakly Singular Volterra Operators and Schur $L^2$ Boundedness

This module sets up the weakly singular Volterra integral operators appearing in Section 3.1 of
`arXiv:2306.08180v1`: for $j \in \{0, 1\}$,
$a \le b$, $\gamma < 1$, and a continuous kernel $K \in C(T_j)$ (optionally with continuous
first-variable partial derivative $\partial_p K$ on $T_j$), we define
`HasContinuousFstDerivOnVolterra`, the kernel `weaklySingularKernel`, the slicewise operator
`weaklySingularVolterra`, and prove Schur $L^2([a, b])$ boundedness (`memLp_weaklySingularVolterra`)
together with the $L^2([a, b])$ output `weaklySingularVolterraLp` and a.e. linearity lemmas.

## Main declarations

* `Papers.arxiv_2306_08180.HasContinuousFstDerivOnVolterra`,
  `Papers.arxiv_2306_08180.volterraFstDeriv`: continuity of $K$ on $T_j$ together with a
  continuous extension $K_p \in C(T_j)$ of the slicewise first-variable derivative on $T_{j,-}$.
* `Papers.arxiv_2306_08180.weaklySingularKernel`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra`,
  `Papers.arxiv_2306_08180.weaklySingularVolterraLp`: weakly singular Volterra kernel,
  slicewise integral operator, and $L^2([a, b])$ element.
* `Papers.arxiv_2306_08180.memLp_weaklySingularVolterra`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra_integrableOn_Icc`: slicewise integrability
  and $L^2$ / $L^1$ membership on `[a, b]` via Schur's test.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`):
  - `\label{weak_volt_thm}`, `\label{weak_volt}` (Theorem 3.1, setup and $L^2$ boundedness):
    `HasContinuousFstDerivOnVolterra`, `weaklySingularKernel`, `weaklySingularVolterra`,
    `memLp_weaklySingularVolterra`, `weaklySingularVolterraLp`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Kernel partial differentiability and weakly singular Volterra operator -/

/-- A kernel `K : ℝ × ℝ → ℝ` has continuous first-variable partial derivative on
`volterraTriangle j a b` if `K` is continuous on `volterraTriangle j a b` and there exists a
continuous function `Kp` on `volterraTriangle j a b` coinciding with the slicewise derivative
`HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice j a b ω) p` at every
off-diagonal point `(p, ω) ∈ volterraOffDiag j a b`. -/
def HasContinuousFstDerivOnVolterra (j : ℕ) (a b : ℝ) (K : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn K (volterraTriangle j a b) ∧
  ∃ Kp : ℝ × ℝ → ℝ, ContinuousOn Kp (volterraTriangle j a b) ∧
    ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice j a b ω) p

theorem hasContinuousFstDerivOnVolterra_def (j : ℕ) (a b : ℝ) (K : ℝ × ℝ → ℝ) :
    HasContinuousFstDerivOnVolterra j a b K ↔
      ContinuousOn K (volterraTriangle j a b) ∧
      ∃ Kp : ℝ × ℝ → ℝ, ContinuousOn Kp (volterraTriangle j a b) ∧
        ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
          HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice j a b ω) p := by
  rfl

@[simp, grind =]
theorem hasContinuousFstDerivOnVolterra_iff {j : ℕ} {a b : ℝ} {K : ℝ × ℝ → ℝ} :
    HasContinuousFstDerivOnVolterra j a b K ↔
      ContinuousOn K (volterraTriangle j a b) ∧
      ∃ Kp : ℝ × ℝ → ℝ, ContinuousOn Kp (volterraTriangle j a b) ∧
        ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
          HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice j a b ω) p := by
  rfl

/-- Construct `HasContinuousFstDerivOnVolterra` from an explicit partial derivative `Kp`. -/
theorem HasContinuousFstDerivOnVolterra.of_hasDerivWithinAt {j : ℕ} {a b : ℝ}
    {K Kp : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    (hKp : ContinuousOn Kp (volterraTriangle j a b))
    (hd : ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice j a b ω) p) :
    HasContinuousFstDerivOnVolterra j a b K :=
  ⟨hK, Kp, hKp, hd⟩

theorem HasContinuousFstDerivOnVolterra.of_hasDerivAt {j : ℕ} {a b : ℝ}
    {K Kp : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    (hKp : ContinuousOn Kp (volterraTriangle j a b))
    (hd : ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      HasDerivAt (fun r ↦ K (r, ω)) (Kp (p, ω)) p) :
    HasContinuousFstDerivOnVolterra j a b K :=
  ⟨hK, Kp, hKp, fun p ω hpω ↦ (hd p ω hpω).hasDerivWithinAt⟩

/-- Continuity of `K` on `volterraTriangle j a b` extracted from
`HasContinuousFstDerivOnVolterra`. -/
theorem HasContinuousFstDerivOnVolterra.continuousOn {j : ℕ} {a b : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) :
    ContinuousOn K (volterraTriangle j a b) :=
  hK.1

/-- Canonical continuous first-variable partial derivative of `K` on `volterraTriangle j a b`. -/
def volterraFstDeriv (j : ℕ) (a b : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : HasContinuousFstDerivOnVolterra j a b K) : ℝ × ℝ → ℝ :=
  hK.2.choose

theorem volterraFstDeriv_continuousOn {j : ℕ} {a b : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) :
    ContinuousOn (volterraFstDeriv j a b K hK) (volterraTriangle j a b) :=
  hK.2.choose_spec.1

theorem volterraFstDeriv_hasDerivWithinAt {j : ℕ} {a b : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) {p ω : ℝ}
    (hpω : (p, ω) ∈ volterraOffDiag j a b) :
    HasDerivWithinAt (fun r ↦ K (r, ω)) (volterraFstDeriv j a b K hK (p, ω))
      (volterraOpenPSlice j a b ω) p :=
  hK.2.choose_spec.2 p ω hpω

/-- The weakly singular Volterra kernel `K (p, ω) / ((-1) ^ j * (p - ω)) ^ β`. -/
def weaklySingularKernel (j : ℕ) (β : ℝ) (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  K q / ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ β

theorem weaklySingularKernel_def (j : ℕ) (β : ℝ) (K : ℝ × ℝ → ℝ) :
    weaklySingularKernel j β K = fun q ↦ K q / ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ β := by rfl

@[simp, grind =]
theorem weaklySingularKernel_apply (j : ℕ) (β : ℝ) (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    weaklySingularKernel j β K q = K q / ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ β := by rfl

@[grind =]
theorem weaklySingularKernel_zero (j : ℕ) (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    weaklySingularKernel j 0 K q = K q := by
  simp [weaklySingularKernel]

/-- Pointwise weakly singular Volterra integral operator
`p ↦ ∫ ω in volterraSlice j a b p, K (p, ω) / ((-1) ^ j * (p - ω)) ^ β * f ω`. -/
def weaklySingularVolterra (j : ℕ) (a b β : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ ω in volterraSlice j a b p, weaklySingularKernel j β K (p, ω) * f ω

theorem weaklySingularVolterra_def (j : ℕ) (a b β : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ) :
    weaklySingularVolterra j a b β K f = fun p ↦
      ∫ ω in volterraSlice j a b p, weaklySingularKernel j β K (p, ω) * f ω := by rfl

@[simp, grind =]
theorem weaklySingularVolterra_apply (j : ℕ) (a b β : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ) :
    weaklySingularVolterra j a b β K f p =
      ∫ ω in volterraSlice j a b p, weaklySingularKernel j β K (p, ω) * f ω := by rfl

@[grind =]
theorem weaklySingularVolterra_zero_beta (j : ℕ) (a b : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ)
    (p : ℝ) :
    weaklySingularVolterra j a b 0 K f p =
      ∫ ω in volterraSlice j a b p, K (p, ω) * f ω := by
  simp [weaklySingularVolterra]

/-- Congruence for `weaklySingularVolterra` under a.e. equality on `Icc a b`. -/
theorem weaklySingularVolterra_congr_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (β : ℝ)
    (K : ℝ × ℝ → ℝ) {f₁ f₂ : ℝ → ℝ} (hf : f₁ =ᵐ[volume.restrict (Icc a b)] f₂)
    {p : ℝ} (hp : p ∈ Icc a b) :
    weaklySingularVolterra j a b β K f₁ p = weaklySingularVolterra j a b β K f₂ p := by
  simp only [weaklySingularVolterra_apply]
  refine setIntegral_congr_ae (measurableSet_volterraSlice j a b p) ?_
  have hsub := volterraSlice_subset_Icc hj hp
  filter_upwards [ae_imp_of_ae_restrict hf] with ω hω hω_slice
  rw [hω (hsub hω_slice)]

/-! ### 2. $L^2$ Schur boundedness of weakly singular Volterra operators -/

private lemma integrableOn_abs_sub_rpow_slice {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    {γ : ℝ} (hγ : γ < 1) {p : ℝ} (hp : p ∈ Icc a b) :
    IntegrableOn (fun ω : ℝ ↦ ((-1 : ℝ) ^ j * (p - ω)) ^ (-γ)) (volterraSlice j a b p) volume ∧
      (∫ ω in volterraSlice j a b p, ((-1 : ℝ) ^ j * (p - ω)) ^ (-γ)) ≤
        (b - a) ^ (1 - γ) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rcases hj with rfl | rfl
  · rw [volterraSlice_zero]
    have hint : IntervalIntegrable (fun ω : ℝ ↦ (p - ω) ^ (-γ)) volume a p := by
      have hsub : IntervalIntegrable _ volume (p - 0) (p - (p - a)) :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := p - a)
          (r := -γ) (by linarith)).comp_sub_left p
      simpa only [sub_zero, sub_sub_cancel] using IntervalIntegrable.symm hsub
    have hintOn :
        IntegrableOn (fun ω : ℝ ↦ ((-1 : ℝ) ^ 0 * (p - ω)) ^ (-γ)) (Icc a p) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hp.1]
      simpa only [pow_zero, one_mul] using hint
    have hval :
        ∫ ω in Icc a p, ((-1 : ℝ) ^ 0 * (p - ω)) ^ (-γ) = (p - a) ^ (1 - γ) / (1 - γ) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.1]
      have hcongr : ∫ ω in a..p, ((-1 : ℝ) ^ 0 * (p - ω)) ^ (-γ) =
          ∫ ω in a..p, (p - ω) ^ (-γ) :=
        intervalIntegral.integral_congr fun ω _ ↦ by simp
      rw [hcongr]
      have hcomp :=
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-γ)) p (a := a) (b := p)
      simp only [sub_self] at hcomp
      rw [hcomp, integral_rpow (Or.inl (by linarith)), show -γ + 1 = 1 - γ by ring,
        Real.zero_rpow h1γ.ne', sub_zero]
    refine ⟨hintOn, hval.le.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr hp.1) (by linarith [hp.2]) h1γ.le) h1γ.le
  · rw [volterraSlice_one]
    have hint : IntervalIntegrable (fun ω : ℝ ↦ (ω - p) ^ (-γ)) volume p b := by
      have hsub : IntervalIntegrable _ volume (0 + p) (b - p + p) :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - p)
          (r := -γ) (by linarith)).comp_sub_right p
      simpa only [zero_add, sub_add_cancel] using hsub
    have hintOn :
        IntegrableOn (fun ω : ℝ ↦ ((-1 : ℝ) ^ 1 * (p - ω)) ^ (-γ)) (Icc p b) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hp.2]
      simpa only [pow_one, neg_one_mul, neg_sub] using hint
    have hval :
        ∫ ω in Icc p b, ((-1 : ℝ) ^ 1 * (p - ω)) ^ (-γ) = (b - p) ^ (1 - γ) / (1 - γ) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.2]
      have hcongr : ∫ ω in p..b, ((-1 : ℝ) ^ 1 * (p - ω)) ^ (-γ) =
          ∫ ω in p..b, (ω - p) ^ (-γ) :=
        intervalIntegral.integral_congr fun ω _ ↦ by simp [neg_sub]
      rw [hcongr]
      have hcomp :=
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-γ)) p (a := p) (b := b)
      simp only [sub_self] at hcomp
      rw [hcomp, integral_rpow (Or.inl (by linarith)), show -γ + 1 = 1 - γ by ring,
        Real.zero_rpow h1γ.ne', sub_zero]
    refine ⟨hintOn, hval.le.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr hp.2) (by linarith [hp.1]) h1γ.le) h1γ.le

private lemma integrableOn_abs_sub_rpow_col {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    {γ : ℝ} (hγ : γ < 1) {ω : ℝ} (hω : ω ∈ Icc a b) :
    IntegrableOn (fun p : ℝ ↦ ((-1 : ℝ) ^ j * (p - ω)) ^ (-γ))
      (volterraSlice (1 - j) a b ω) volume ∧
      (∫ p in volterraSlice (1 - j) a b ω, ((-1 : ℝ) ^ j * (p - ω)) ^ (-γ)) ≤
        (b - a) ^ (1 - γ) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rcases hj with rfl | rfl
  · simp only [Nat.sub_zero, volterraSlice_one, pow_zero, one_mul]
    have hint : IntervalIntegrable (fun p : ℝ ↦ (p - ω) ^ (-γ)) volume ω b := by
      have hsub : IntervalIntegrable _ volume (0 + ω) (b - ω + ω) :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - ω)
          (r := -γ) (by linarith)).comp_sub_right ω
      simpa only [zero_add, sub_add_cancel] using hsub
    have hintOn : IntegrableOn (fun p : ℝ ↦ (p - ω) ^ (-γ)) (Icc ω b) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hω.2]
      exact hint
    have hval : ∫ p in Icc ω b, (p - ω) ^ (-γ) = (b - ω) ^ (1 - γ) / (1 - γ) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hω.2]
      have hcomp :=
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-γ)) ω (a := ω) (b := b)
      simp only [sub_self] at hcomp
      rw [hcomp, integral_rpow (Or.inl (by linarith)), show -γ + 1 = 1 - γ by ring,
        Real.zero_rpow h1γ.ne', sub_zero]
    refine ⟨hintOn, hval.le.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr hω.2) (by linarith [hω.1]) h1γ.le) h1γ.le
  · simp only [Nat.sub_self, volterraSlice_zero, pow_one, neg_one_mul, neg_sub]
    have hint : IntervalIntegrable (fun p : ℝ ↦ (ω - p) ^ (-γ)) volume a ω := by
      have hsub : IntervalIntegrable _ volume (ω - 0) (ω - (ω - a)) :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ω - a)
          (r := -γ) (by linarith)).comp_sub_left ω
      simpa only [sub_zero, sub_sub_cancel] using IntervalIntegrable.symm hsub
    have hintOn : IntegrableOn (fun p : ℝ ↦ (ω - p) ^ (-γ)) (Icc a ω) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hω.1]
      exact hint
    have hval : ∫ p in Icc a ω, (ω - p) ^ (-γ) = (ω - a) ^ (1 - γ) / (1 - γ) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hω.1]
      have hcomp :=
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-γ)) ω (a := a) (b := ω)
      simp only [sub_self] at hcomp
      rw [hcomp, integral_rpow (Or.inl (by linarith)), show -γ + 1 = 1 - γ by ring,
        Real.zero_rpow h1γ.ne', sub_zero]
    refine ⟨hintOn, hval.le.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr hω.1) (by linarith [hω.2]) h1γ.le) h1γ.le

private lemma mem_volterraTriangle_iff_mem_dual_slice {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b p ω : ℝ} :
    (p, ω) ∈ volterraTriangle j a b ↔ ω ∈ Icc a b ∧ p ∈ volterraSlice (1 - j) a b ω := by
  rcases hj with rfl | rfl
  · simp only [mem_volterraTriangle_zero, mem_Icc, Nat.sub_zero, volterraSlice_one]
    exact ⟨fun ⟨hap, hpb, haω, hωp⟩ ↦ ⟨⟨haω, hωp.trans hpb⟩, hωp, hpb⟩,
      fun ⟨⟨haω, _⟩, hωp, hpb⟩ ↦ ⟨haω.trans hωp, hpb, haω, hωp⟩⟩
  · simp only [mem_volterraTriangle_one, mem_Icc, Nat.sub_self, volterraSlice_zero]
    exact ⟨fun ⟨hap, hpb, hpω, hωb⟩ ↦ ⟨⟨hap.trans hpω, hωb⟩, hap, hpω⟩,
      fun ⟨⟨_, hωb⟩, hap, hpω⟩ ↦ ⟨hap, hpω.trans hωb, hpω, hωb⟩⟩

private lemma measurable_weaklySingularKernel_on_triangle {j : ℕ} (hj : j = 0 ∨ j = 1)
    (a b β : ℝ) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b)) :
    AEStronglyMeasurable
      ((volterraTriangle j a b).indicator fun q : ℝ × ℝ ↦ |weaklySingularKernel j β K q|)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  let μ := volume.restrict (Icc a b)
  let rpowPart : ℝ × ℝ → ℝ := fun q ↦
    if 0 < (-1 : ℝ) ^ j * (q.1 - q.2) then ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ (-β) else 0
  let k0 : ℝ × ℝ → ℝ := fun q ↦
    ((volterraTriangle j a b).indicator (fun q ↦ |K q|) q) * rpowPart q
  have hK_ind : AEStronglyMeasurable ((volterraTriangle j a b).indicator fun q ↦ |K q|)
      (μ.prod μ) := by
    have htri : AEStronglyMeasurable (fun q ↦ |K q|) (volume.restrict (volterraTriangle j a b)) :=
      (hK.aestronglyMeasurable (measurableSet_volterraTriangle j a b)).norm
    have hrest : ((μ.prod μ).restrict (volterraTriangle j a b)) =
        volume.restrict (volterraTriangle j a b) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
        Measure.restrict_restrict_of_subset (volterraTriangle_subset_Icc_prod hj a b)]
    exact (aestronglyMeasurable_indicator_iff (measurableSet_volterraTriangle j a b)).mpr
      (hrest ▸ htri)
  have hrpow_meas : AEStronglyMeasurable rpowPart (μ.prod μ) := by
    refine Measurable.aestronglyMeasurable ?_
    exact ((measurable_const.mul (measurable_fst.sub measurable_snd)).pow_const (-β)).indicator
      (measurableSet_lt measurable_const (measurable_const.mul
        (measurable_fst.sub measurable_snd)))
  have hk_meas : AEStronglyMeasurable k0 (μ.prod μ) := hK_ind.mul hrpow_meas
  have hdiag_meas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hdiag_null : (μ.prod μ) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    rw [Measure.prod_apply hdiag_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag_meas)).mpr ?_
    refine ae_of_all _ fun p ↦ ?_
    dsimp only [Pi.zero_apply]
    have hpre : Prod.mk p ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {p} := by
      ext ω; simp [eq_comm]
    rw [hpre]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {p}).trans_eq Real.volume_singleton)
  have hae_ne : ∀ᵐ q ∂(μ.prod μ), q.1 ≠ q.2 := by
    rwa [ae_iff, show {q : ℝ × ℝ | ¬q.1 ≠ q.2} = {q : ℝ × ℝ | q.1 = q.2} by ext q; simp]
  refine hk_meas.congr ?_
  filter_upwards [hae_ne] with q hne
  by_cases hq : q ∈ volterraTriangle j a b
  · have hpos : 0 < (-1 : ℝ) ^ j * (q.1 - q.2) :=
      pos_signed_sub_of_mem_volterraOffDiag hj (mem_volterraOffDiag.mpr ⟨hq, hne⟩)
    simp [k0, rpowPart, hq, hpos, weaklySingularKernel, div_eq_mul_inv, abs_mul, abs_inv,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_neg hpos.le]
  · simp [k0, hq]

/-- **Schur $L^2$-boundedness of weakly singular Volterra kernels**: for $j \in \{0, 1\}$,
$a \le b$, $\gamma < 1$, and $K \in C(T_j)$, if $f \in L^2([a, b])$ then the weakly singular
kernel $p \mapsto \int_{B_j(p)} \frac{K(p, \omega)}{[(-1)^j(p - \omega)]^\gamma}
f(\omega)\,\mathrm{d}\omega$ has slicewise integrable integrand for almost every $p \in [a, b]$
and yields a function in `MemLp ... 2 (volume.restrict (Icc a b))`. -/
theorem memLp_weaklySingularVolterra {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ} (hγ : γ < 1) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    (∀ᵐ p ∂(volume.restrict (Icc a b)),
        IntegrableOn (fun ω ↦ weaklySingularKernel j γ K (p, ω) * f ω)
          (volterraSlice j a b p) volume) ∧
      MemLp (weaklySingularVolterra j a b γ K f) 2 (volume.restrict (Icc a b)) := by
  classical
  let μ := volume.restrict (Icc a b)
  obtain ⟨M₀, hM₀⟩ := (isCompact_volterraTriangle j a b).exists_bound_of_continuousOn hK
  let M : ℝ := max M₀ 0
  let B₀ : ℝ := (b - a) ^ (1 - γ) / (1 - γ)
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hB₀_nonneg : 0 ≤ B₀ :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) (sub_pos.mpr hγ).le
  let A_nn : ℝ≥0 := ⟨M * B₀, mul_nonneg hM_nonneg hB₀_nonneg⟩
  let k_pos : ℝ → ℝ → ℝ≥0∞ := fun p ω ↦
    ENNReal.ofReal (if (p, ω) ∈ volterraTriangle j a b then
      |weaklySingularKernel j γ K (p, ω)| else 0)
  let g_pos : ℝ → ℝ≥0∞ := fun ω ↦ ‖f ω‖ₑ
  have hk_meas : AEMeasurable (Function.uncurry k_pos) (μ.prod μ) := by
    have hk_ind := measurable_weaklySingularKernel_on_triangle hj a b γ hK
    have hk_ite : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
        if q ∈ volterraTriangle j a b then |weaklySingularKernel j γ K q| else 0) (μ.prod μ) :=
      hk_ind.congr (ae_of_all _ fun q ↦ by by_cases hq : q ∈ volterraTriangle j a b <;> simp [hq])
    exact hk_ite.aemeasurable.ennreal_ofReal
  have hg_memLp : MemLp g_pos 2 μ := by
    rw [MemLp, eLpNorm_eNorm f hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top
  have hbound_K : ∀ p ω, (p, ω) ∈ volterraTriangle j a b → |K (p, ω)| ≤ M := fun p ω hmem ↦
    (Real.norm_eq_abs (K (p, ω)) ▸ hM₀ (p, ω) hmem).trans (le_max_left M₀ 0)
  have hrow_slice : ∀ p ∈ Icc a b,
      (∫⁻ ω, k_pos p ω ∂μ) ≤ (A_nn : ℝ≥0∞) := by
    intro p hp
    obtain ⟨hint, hle⟩ := integrableOn_abs_sub_rpow_slice hj hγ hp
    have hdiag_null : (volume.restrict (volterraSlice j a b p)) {p} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {p}).trans_eq Real.volume_singleton)
    have hsub := volterraSlice_subset_Icc hj hp
    have hk_cont : ContinuousOn (fun ω ↦ K (p, ω)) (volterraSlice j a b p) :=
      hK.comp (continuous_const.prodMk continuous_id).continuousOn fun ω hω ↦
        mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩
    have hae_ne : ∀ᵐ ω ∂(volume.restrict (volterraSlice j a b p)), ω ≠ p := by
      rwa [ae_iff, show {ω : ℝ | ¬ω ≠ p} = {p} by ext ω; simp]
    have hpt : IntegrableOn (fun ω ↦ |weaklySingularKernel j γ K (p, ω)|)
        (volterraSlice j a b p) volume := by
      refine (hint.const_mul M).mono' ?_ ?_
      · refine ((hk_cont.aestronglyMeasurable (measurableSet_volterraSlice j a b p)).norm.mul
          hint.aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_volterraSlice j a b p), hae_ne]
          with ω hω_mem hω
        have hpos := pos_signed_sub_of_mem_volterraOffDiag hj
          (mem_volterraOffDiag.mpr ⟨mk_mem_volterraTriangle_iff.mpr ⟨hp, hω_mem⟩, hω.symm⟩)
        simp [weaklySingularKernel, div_eq_mul_inv, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_neg hpos.le, Real.norm_eq_abs]
      · filter_upwards [ae_restrict_mem (measurableSet_volterraSlice j a b p), hae_ne]
          with ω hω_mem hω
        have hpos := pos_signed_sub_of_mem_volterraOffDiag hj
          (mem_volterraOffDiag.mpr ⟨mk_mem_volterraTriangle_iff.mpr ⟨hp, hω_mem⟩, hω.symm⟩)
        have hKM : |K (p, ω)| ≤ M :=
          hbound_K p ω (mk_mem_volterraTriangle_iff.mpr ⟨hp, hω_mem⟩)
        rw [Real.norm_of_nonneg (abs_nonneg _), weaklySingularKernel, div_eq_mul_inv,
          abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos hpos _),
          ← Real.rpow_neg hpos.le]
        exact mul_le_mul_of_nonneg_right hKM (Real.rpow_pos_of_pos hpos _).le
    have hint_le :
        (∫ ω in volterraSlice j a b p, |weaklySingularKernel j γ K (p, ω)|) ≤ M * B₀ := by
      calc ∫ ω in volterraSlice j a b p, |weaklySingularKernel j γ K (p, ω)|
          ≤ ∫ ω in volterraSlice j a b p, M * ((-1 : ℝ) ^ j * (p - ω)) ^ (-γ) := by
            refine setIntegral_mono_ae_restrict hpt (hint.const_mul M) ?_
            filter_upwards [ae_restrict_mem (measurableSet_volterraSlice j a b p), hae_ne]
              with ω hω_mem hω
            have hpos := pos_signed_sub_of_mem_volterraOffDiag hj
              (mem_volterraOffDiag.mpr ⟨mk_mem_volterraTriangle_iff.mpr ⟨hp, hω_mem⟩, hω.symm⟩)
            have hKM : |K (p, ω)| ≤ M :=
              hbound_K p ω (mk_mem_volterraTriangle_iff.mpr ⟨hp, hω_mem⟩)
            rw [weaklySingularKernel, div_eq_mul_inv, abs_mul, abs_inv,
              abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_neg hpos.le]
            exact mul_le_mul_of_nonneg_right hKM (Real.rpow_pos_of_pos hpos _).le
        _ = M * ∫ ω in volterraSlice j a b p, ((-1 : ℝ) ^ j * (p - ω)) ^ (-γ) :=
            integral_const_mul _ _
        _ ≤ M * B₀ := mul_le_mul_of_nonneg_left hle hM_nonneg
    have hk_eq_ind : (fun ω ↦ k_pos p ω) =
        (volterraSlice j a b p).indicator
          (fun ω ↦ ENNReal.ofReal |weaklySingularKernel j γ K (p, ω)|) := by
      ext ω
      by_cases hω : ω ∈ volterraSlice j a b p
      · simp [k_pos, hω, mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩]
      · have hnot : (p, ω) ∉ volterraTriangle j a b :=
          fun h ↦ hω (mk_mem_volterraTriangle_iff.mp h).2
        simp [k_pos, hω, hnot]
    rw [hk_eq_ind, lintegral_indicator (measurableSet_volterraSlice j a b p),
      Measure.restrict_restrict_of_subset hsub,
      ← ofReal_integral_eq_lintegral_ofReal hpt (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal hint_le).trans_eq (ENNReal.ofReal_coe_nnreal (p := A_nn))
  have hcol_slice : ∀ ω ∈ Icc a b,
      (∫⁻ p, k_pos p ω ∂μ) ≤ (A_nn : ℝ≥0∞) := by
    intro ω hω
    obtain ⟨hint, hle⟩ := integrableOn_abs_sub_rpow_col hj hγ hω
    have hsub := volterraSlice_subset_Icc
      (show 1 - j = 0 ∨ 1 - j = 1 by rcases hj with rfl | rfl <;> omega) hω
    have hk_cont : ContinuousOn (fun p ↦ K (p, ω)) (volterraSlice (1 - j) a b ω) :=
      hK.comp (continuous_id.prodMk continuous_const).continuousOn fun p hp ↦
        (mem_volterraTriangle_iff_mem_dual_slice hj).mpr ⟨hω, hp⟩
    have hae_ne : ∀ᵐ p ∂(volume.restrict (volterraSlice (1 - j) a b ω)), p ≠ ω := by
      have hdiag : (volume.restrict (volterraSlice (1 - j) a b ω)) {ω} = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {ω}).trans_eq Real.volume_singleton)
      rwa [ae_iff, show {p : ℝ | ¬p ≠ ω} = {ω} by ext p; simp]
    have hpt : IntegrableOn (fun p ↦ |weaklySingularKernel j γ K (p, ω)|)
        (volterraSlice (1 - j) a b ω) volume := by
      refine (hint.const_mul M).mono' ?_ ?_
      · refine ((hk_cont.aestronglyMeasurable
            (measurableSet_volterraSlice (1 - j) a b ω)).norm.mul
          hint.aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_volterraSlice (1 - j) a b ω), hae_ne]
          with p hp_mem hp_ne
        have hpos := pos_signed_sub_of_mem_volterraOffDiag hj
          (mem_volterraOffDiag.mpr
            ⟨(mem_volterraTriangle_iff_mem_dual_slice hj).mpr ⟨hω, hp_mem⟩, hp_ne⟩)
        simp [weaklySingularKernel, div_eq_mul_inv, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_neg hpos.le, Real.norm_eq_abs]
      · filter_upwards [ae_restrict_mem (measurableSet_volterraSlice (1 - j) a b ω), hae_ne]
          with p hp_mem hp_ne
        have hpos := pos_signed_sub_of_mem_volterraOffDiag hj
          (mem_volterraOffDiag.mpr
            ⟨(mem_volterraTriangle_iff_mem_dual_slice hj).mpr ⟨hω, hp_mem⟩, hp_ne⟩)
        have hKM : |K (p, ω)| ≤ M :=
          hbound_K p ω ((mem_volterraTriangle_iff_mem_dual_slice hj).mpr ⟨hω, hp_mem⟩)
        rw [Real.norm_of_nonneg (abs_nonneg _), weaklySingularKernel, div_eq_mul_inv,
          abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos hpos _),
          ← Real.rpow_neg hpos.le]
        exact mul_le_mul_of_nonneg_right hKM (Real.rpow_pos_of_pos hpos _).le
    have hint_le : (∫ p in volterraSlice (1 - j) a b ω, |weaklySingularKernel j γ K (p, ω)|) ≤
        M * B₀ := by
      calc ∫ p in volterraSlice (1 - j) a b ω, |weaklySingularKernel j γ K (p, ω)|
          ≤ ∫ p in volterraSlice (1 - j) a b ω, M * ((-1 : ℝ) ^ j * (p - ω)) ^ (-γ) := by
            refine setIntegral_mono_ae_restrict hpt (hint.const_mul M) ?_
            filter_upwards [ae_restrict_mem (measurableSet_volterraSlice (1 - j) a b ω), hae_ne]
              with p hp_mem hp_ne
            have hpos := pos_signed_sub_of_mem_volterraOffDiag hj
              (mem_volterraOffDiag.mpr
                ⟨(mem_volterraTriangle_iff_mem_dual_slice hj).mpr ⟨hω, hp_mem⟩, hp_ne⟩)
            have hKM : |K (p, ω)| ≤ M :=
              hbound_K p ω ((mem_volterraTriangle_iff_mem_dual_slice hj).mpr ⟨hω, hp_mem⟩)
            rw [weaklySingularKernel, div_eq_mul_inv, abs_mul, abs_inv,
              abs_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_neg hpos.le]
            exact mul_le_mul_of_nonneg_right hKM (Real.rpow_pos_of_pos hpos _).le
        _ = M * ∫ p in volterraSlice (1 - j) a b ω, ((-1 : ℝ) ^ j * (p - ω)) ^ (-γ) :=
            integral_const_mul _ _
        _ ≤ M * B₀ := mul_le_mul_of_nonneg_left hle hM_nonneg
    have hk_eq_ind : (fun p ↦ k_pos p ω) =
        (volterraSlice (1 - j) a b ω).indicator
          (fun p ↦ ENNReal.ofReal |weaklySingularKernel j γ K (p, ω)|) := by
      ext p
      by_cases hp : p ∈ volterraSlice (1 - j) a b ω
      · simp [k_pos, hp, (mem_volterraTriangle_iff_mem_dual_slice hj).mpr ⟨hω, hp⟩]
      · have hnot : (p, ω) ∉ volterraTriangle j a b :=
          fun h ↦ hp ((mem_volterraTriangle_iff_mem_dual_slice hj).mp h).2
        simp [k_pos, hp, hnot]
    rw [hk_eq_ind, lintegral_indicator (measurableSet_volterraSlice (1 - j) a b ω),
      Measure.restrict_restrict_of_subset hsub,
      ← ofReal_integral_eq_lintegral_ofReal hpt (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal hint_le).trans_eq (ENNReal.ofReal_coe_nnreal (p := A_nn))
  have hschur : MemLp (fun p ↦ ∫⁻ ω, k_pos p ω * g_pos ω ∂μ) 2 μ :=
    TauCeti.memLp_lintegral_mul hk_meas hg_memLp (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((ae_restrict_mem measurableSet_Icc).mono hrow_slice)
      ((ae_restrict_mem measurableSet_Icc).mono hcol_slice)
  have hlt_top : ∀ᵐ p ∂μ, ∫⁻ ω, k_pos p ω * g_pos ω ∂μ < ∞ := by
    have hF_meas : AEMeasurable (fun p ↦ ∫⁻ ω, k_pos p ω * g_pos ω ∂μ) μ :=
      (hk_meas.mul hg_memLp.aemeasurable.comp_snd).lintegral_prod_right'
    have hF_sq : ∫⁻ p, (∫⁻ ω, k_pos p ω * g_pos ω ∂μ) ^ (2 : ℝ) ∂μ < ∞ := by
      simpa [eNorm_eq_self] using
        lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top hschur
    refine (ae_lt_top' (hF_meas.pow_const 2) hF_sq.ne).mono fun p hp ↦ ?_
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp [htop] at hp
  have hmeas_prod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
      if q ∈ volterraTriangle j a b then weaklySingularKernel j γ K q * f q.2 else 0)
      (μ.prod μ) := by
    let rpowPart : ℝ × ℝ → ℝ := fun q ↦
      if 0 < (-1 : ℝ) ^ j * (q.1 - q.2) then ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ (-γ) else 0
    let g0 : ℝ × ℝ → ℝ := fun q ↦
      ((volterraTriangle j a b).indicator K q) * rpowPart q * f q.2
    have hK_ind : AEStronglyMeasurable ((volterraTriangle j a b).indicator K) (μ.prod μ) := by
      have htri : AEStronglyMeasurable K (volume.restrict (volterraTriangle j a b)) :=
        hK.aestronglyMeasurable (measurableSet_volterraTriangle j a b)
      have hrest : ((μ.prod μ).restrict (volterraTriangle j a b)) =
          volume.restrict (volterraTriangle j a b) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
          Measure.restrict_restrict_of_subset (volterraTriangle_subset_Icc_prod hj a b)]
      exact (aestronglyMeasurable_indicator_iff (measurableSet_volterraTriangle j a b)).mpr
        (hrest ▸ htri)
    have hrpow_meas : AEStronglyMeasurable rpowPart (μ.prod μ) :=
      Measurable.aestronglyMeasurable <|
        ((measurable_const.mul (measurable_fst.sub measurable_snd)).pow_const (-γ)).indicator
        (measurableSet_lt measurable_const (measurable_const.mul
          (measurable_fst.sub measurable_snd)))
    have hg0 : AEStronglyMeasurable g0 (μ.prod μ) :=
      (hK_ind.mul hrpow_meas).mul hf.aestronglyMeasurable.comp_snd
    have hdiag_meas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hdiag_null : (μ.prod μ) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      rw [Measure.prod_apply hdiag_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag_meas)).mpr ?_
      refine ae_of_all _ fun p ↦ ?_
      dsimp only [Pi.zero_apply]
      have hpre : Prod.mk p ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {p} := by ext ω; simp [eq_comm]
      rw [hpre]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {p}).trans_eq Real.volume_singleton)
    have hae_ne : ∀ᵐ q ∂(μ.prod μ), q.1 ≠ q.2 := by
      rwa [ae_iff, show {q : ℝ × ℝ | ¬q.1 ≠ q.2} = {q : ℝ × ℝ | q.1 = q.2} by ext q; simp]
    refine hg0.congr ?_
    filter_upwards [hae_ne] with q hne
    by_cases hq : q ∈ volterraTriangle j a b
    · have hpos := pos_signed_sub_of_mem_volterraOffDiag hj (mem_volterraOffDiag.mpr ⟨hq, hne⟩)
      simp [g0, rpowPart, hq, hpos, weaklySingularKernel, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
    · simp [g0, hq]
  have hmeas_slice := hmeas_prod.prodMk_left
  have hint_ae : ∀ᵐ p ∂μ,
      IntegrableOn (fun ω ↦ weaklySingularKernel j γ K (p, ω) * f ω)
        (volterraSlice j a b p) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hlt_top, hmeas_slice]
      with p hp hfin hm_p
    have hsub := volterraSlice_subset_Icc hj hp
    have heq_f : (fun ω ↦ weaklySingularKernel j γ K (p, ω) * f ω) =ᵐ[volume.restrict
        (volterraSlice j a b p)]
        fun ω ↦ if (p, ω) ∈ volterraTriangle j a b then
          weaklySingularKernel j γ K (p, ω) * f ω else 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_volterraSlice j a b p)] with ω hω
      simp [mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩]
    have hmeas_rest : AEStronglyMeasurable
        (fun ω ↦ weaklySingularKernel j γ K (p, ω) * f ω)
        (volume.restrict (volterraSlice j a b p)) :=
      (hm_p.mono_measure (Measure.restrict_mono hsub le_rfl)).congr heq_f.symm
    refine ⟨hmeas_rest, ?_⟩
    rw [HasFiniteIntegral, ← Measure.restrict_restrict_of_subset hsub,
      ← lintegral_indicator (measurableSet_volterraSlice j a b p)]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hfin
    by_cases hω : ω ∈ volterraSlice j a b p
    · have htri : (p, ω) ∈ volterraTriangle j a b := mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩
      dsimp only [k_pos, g_pos]
      rw [indicator_of_mem hω, eNorm_mul, Real.eNorm_eq_ofReal_abs]
      simp only [htri, ↓reduceIte, le_rfl]
    · simp [indicator_of_notMem hω]
  refine ⟨hint_ae, ?_⟩
  have hmeas_int : AEStronglyMeasurable (weaklySingularVolterra j a b γ K f) μ := by
    have hsm : AEStronglyMeasurable (fun p ↦ ∫ ω,
        (if (p, ω) ∈ volterraTriangle j a b then
          weaklySingularKernel j γ K (p, ω) * f ω else 0) ∂μ) μ :=
      hmeas_prod.integral_prod_right'
    refine hsm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    have hsub := volterraSlice_subset_Icc hj hp
    have hind : (fun ω ↦ if (p, ω) ∈ volterraTriangle j a b then
        weaklySingularKernel j γ K (p, ω) * f ω else 0) =
        (volterraSlice j a b p).indicator (fun ω ↦ weaklySingularKernel j γ K (p, ω) * f ω) := by
      ext ω
      by_cases hω : ω ∈ volterraSlice j a b p
      · simp [hω, mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩]
      · have hnot : (p, ω) ∉ volterraTriangle j a b :=
          fun h ↦ hω (mk_mem_volterraTriangle_iff.mp h).2
        simp [hω, hnot]
    rw [hind, integral_indicator (measurableSet_volterraSlice j a b p),
      Measure.restrict_restrict_of_subset hsub]
    rfl
  refine hschur.mono'_eNorm hmeas_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hint_ae] with p hp _
  have hsub := volterraSlice_subset_Icc hj hp
  calc ‖weaklySingularVolterra j a b γ K f p‖ₑ
      = ‖∫ ω in volterraSlice j a b p, weaklySingularKernel j γ K (p, ω) * f ω‖ₑ := rfl
    _ ≤ ∫⁻ ω in volterraSlice j a b p, ‖weaklySingularKernel j γ K (p, ω) * f ω‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ω, (volterraSlice j a b p).indicator
          (fun ω ↦ ‖weaklySingularKernel j γ K (p, ω) * f ω‖ₑ) ω ∂μ := by
        rw [lintegral_indicator (measurableSet_volterraSlice j a b p),
          Measure.restrict_restrict_of_subset hsub]
    _ = ∫⁻ ω, k_pos p ω * g_pos ω ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ volterraSlice j a b p
        · have htri : (p, ω) ∈ volterraTriangle j a b := mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩
          dsimp only [k_pos, g_pos]
          rw [indicator_of_mem hω, eNorm_mul, Real.eNorm_eq_ofReal_abs]
          simp only [htri, ↓reduceIte]
        · have hnot : (p, ω) ∉ volterraTriangle j a b :=
            fun h ↦ hω (mk_mem_volterraTriangle_iff.mp h).2
          simp [indicator_of_notMem hω, k_pos, hnot]

/-- The $L^2([a, b])$ image of `weaklySingularVolterra j a b γ K f`. -/
def weaklySingularVolterraLp {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ} (hγ : γ < 1) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    Lp ℝ 2 (volume.restrict (Icc a b)) :=
  (memLp_weaklySingularVolterra hj hab hγ hK hf).2.toLp (weaklySingularVolterra j a b γ K f)

theorem weaklySingularVolterraLp_def {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ} (hγ : γ < 1) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    weaklySingularVolterraLp hj hab hγ hK hf =
      (memLp_weaklySingularVolterra hj hab hγ hK hf).2.toLp
        (weaklySingularVolterra j a b γ K f) := by rfl

theorem coeFn_weaklySingularVolterraLp {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ} (hγ : γ < 1) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    (weaklySingularVolterraLp hj hab hγ hK hf : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      weaklySingularVolterra j a b γ K f :=
  (memLp_weaklySingularVolterra hj hab hγ hK hf).2.coeFn_toLp

/-- `weaklySingularVolterra j a b γ K f` is integrable on `Icc a b`. -/
theorem weaklySingularVolterra_integrableOn_Icc {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    (hab : a ≤ b) {γ : ℝ} (hγ : γ < 1) {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (volterraTriangle j a b)) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    IntegrableOn (weaklySingularVolterra j a b γ K f) (Icc a b) volume := by
  have : Fact ((volume.restrict (Icc a b)) univ < ⊤) := ⟨by simp⟩
  exact memLp_one_iff_integrable.mp
    ((memLp_weaklySingularVolterra hj hab hγ hK hf).2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- Additivity of `weaklySingularVolterra` almost everywhere on `Icc a b`. -/
theorem weaklySingularVolterra_add_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ} (hγ : γ < 1) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b))) :
    weaklySingularVolterra j a b γ K (f₁ + f₂) =ᵐ[volume.restrict (Icc a b)]
      weaklySingularVolterra j a b γ K f₁ + weaklySingularVolterra j a b γ K f₂ := by
  have h1 := (memLp_weaklySingularVolterra hj hab hγ hK hf₁).1
  have h2 := (memLp_weaklySingularVolterra hj hab hγ hK hf₂).1
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [Pi.add_apply, weaklySingularVolterra_apply, mul_add]
  exact integral_add hp1 hp2

/-- Scalar homogeneity of `weaklySingularVolterra` pointwise on `ℝ`. -/
theorem weaklySingularVolterra_smul {j : ℕ} (a b γ c : ℝ) (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ)
    (p : ℝ) :
    weaklySingularVolterra j a b γ K (fun ω ↦ c * f ω) p =
      c * weaklySingularVolterra j a b γ K f p := by
  simp only [weaklySingularVolterra_apply]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun ω _ ↦ by ring

/-- Subtraction linearity of `weaklySingularVolterra` almost everywhere on `Icc a b`. -/
theorem weaklySingularVolterra_sub_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ} (hγ : γ < 1) {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b))) :
    weaklySingularVolterra j a b γ K (f₁ - f₂) =ᵐ[volume.restrict (Icc a b)]
      weaklySingularVolterra j a b γ K f₁ - weaklySingularVolterra j a b γ K f₂ := by
  have h1 := (memLp_weaklySingularVolterra hj hab hγ hK hf₁).1
  have h2 := (memLp_weaklySingularVolterra hj hab hγ hK hf₂).1
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [Pi.sub_apply, weaklySingularVolterra_apply, mul_sub]
  exact integral_sub hp1 hp2

end Papers.arxiv_2306_08180

end
end
