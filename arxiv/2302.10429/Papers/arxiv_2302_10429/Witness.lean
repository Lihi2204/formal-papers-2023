module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Tiansheng Huang, Liang
   Ding, Dacheng Tao, "FedSpeed: Larger Local Interval, Less Communication Round, and Higher
   Generalization Accuracy", arXiv:2302.10429 (v2), https://arxiv.org/abs/2302.10429v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10429.Convergence
public import Papers.arxiv_2302_10429.Counterexamples

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique

/-!
# Intended-Domain Non-Convex Multi-Client Rademacher Witness and Tape Verification

Jointly inhabited non-convex multi-client witness on `EuclideanSpace ℝ (Fin (d + 1))` equipped
with the uniform finite Rademacher tape `(Fin N → Bool, coinTapeMeasure N, prefixFiltration N)`
for `arXiv:2302.10429v2`, together with filtered `HasBoundedStochasticGrad` verification for the
discrepancy-4 Rademacher tape sequences (`tapeGrad1`, `tapeGrad2`).

## Main declarations

* `witnessBasis`, `witnessClient`, `finiteSumObj_witnessClient`, `not_convexOn_witnessClient_zero`,
  `gradient_witnessClient`, `isSmoothClientFamily_witnessClient`,
  `hasBoundedHeterogeneity_witnessClient`: non-convex `2`-client heterogeneous smooth family in
  arbitrary positive dimension `d + 1`.
* `prefixFiltration`, `witnessNoise`, `witnessGrad1`, `witnessGrad2`,
  `hasBoundedStochasticGrad_witness`: adapted Rademacher stochastic gradients satisfying
  `HasBoundedStochasticGrad` with `σ_l = 1`.
* `fedSpeed_nonconvex_witness`: simultaneous inhabitation of probability space, strict
  non-convexity, `(3 / 2)`-smoothness, `σ_g = 1` heterogeneity, `σ_l = 1` filtered stochastic
  gradients, non-vanishing noise, and both Theorem 4.4 / Corollary 4.5 (`O(1 / T)`) bounds.
* `hasBoundedStochasticGrad_tape`: verifies the full filtered martingale assumption
  `HasBoundedStochasticGrad` on `quadClient` for `tapeGrad1` / `tapeGrad2`.

## Source correspondence

* Intended-domain joint satisfiability for Assumptions 4.1–4.3, Theorem 4.4,
  and Corollary 4.5 (`text/convergence_analysis.tex:4-44`): `fedSpeed_nonconvex_witness`,
  `hasBoundedStochasticGrad_tape`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10429

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Non-convex heterogeneous client family and prefix-adapted Rademacher tape -/

section NonconvexWitness

/-- Standard unit vector `e_0` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
@[expose] noncomputable def witnessBasis (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  EuclideanSpace.single 0 (1 : ℝ)

/-- Defining formula for `witnessBasis`. -/
theorem witnessBasis_def (d : ℕ) : witnessBasis d = EuclideanSpace.single 0 (1 : ℝ) := rfl

@[simp, grind =] theorem witnessBasis_apply (d : ℕ) (j : Fin (d + 1)) :
    witnessBasis d j = if j = 0 then 1 else 0 := by simp [witnessBasis_def, EuclideanSpace.single]

/-- Unit Euclidean norm `‖witnessBasis d‖ = 1`. -/
@[simp, grind =] theorem norm_witnessBasis (d : ℕ) : ‖witnessBasis d‖ = 1 := by
  rw [witnessBasis_def, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one]

private lemma inner_witnessBasis_left (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪witnessBasis d, y⟫ = y 0 := by rw [PiLp.inner_apply]; simp [witnessBasis_apply]

/-- Two-client heterogeneous non-convex objective `F_i(x) = ‖x‖^2 / 4 ± sin(x_0)`. -/
@[expose] noncomputable def witnessClient (d : ℕ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ ^ 2 + (if i = 0 then (1 : ℝ) else -1) * Real.sin (x 0)

/-- Defining formula for `witnessClient`. -/
theorem witnessClient_def (d : ℕ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    witnessClient d i x =
      (1 / 4 : ℝ) * ‖x‖ ^ 2 + (if i = 0 then (1 : ℝ) else -1) * Real.sin (x 0) := rfl

@[simp, grind =] theorem witnessClient_apply (d : ℕ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : witnessClient d i x =
      (1 / 4 : ℝ) * ‖x‖ ^ 2 + (if i = 0 then (1 : ℝ) else -1) * Real.sin (x 0) := rfl

/-- Global objective `TauCeti.finiteSumObj (witnessClient d) x = ‖x‖^2 / 4`. -/
@[simp, grind =] theorem finiteSumObj_witnessClient (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    TauCeti.finiteSumObj (witnessClient d) x = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; simp; ring

/-- Nonnegativity `0 ≤ TauCeti.finiteSumObj (witnessClient d) x` (`F^* = 0`). -/
theorem finiteSumObj_witnessClient_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ TauCeti.finiteSumObj (witnessClient d) x := by rw [finiteSumObj_witnessClient]; positivity

/-- Strict non-convexity of `witnessClient d 0` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem not_convexOn_witnessClient_zero (d : ℕ) : ¬ ConvexOn ℝ Set.univ (witnessClient d 0) := by
  intro hconv; let y : EuclideanSpace ℝ (Fin (d + 1)) := Real.pi • witnessBasis d
  have hmid := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin (d + 1)))) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hy : ‖y‖ = Real.pi := by simp [y, norm_smul, Real.norm_of_nonneg Real.pi_pos.le]
  simp only [witnessClient_def, smul_eq_mul, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    ↓reduceIte, PiLp.zero_apply, Real.sin_zero, hy, smul_zero, zero_add, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), show y 0 = Real.pi by simp [y],
    Real.sin_pi, PiLp.smul_apply, mul_one, show 1 / 2 * Real.pi = Real.pi / 2 by ring,
    Real.sin_pi_div_two] at hmid
  nlinarith [Real.pi_lt_four, Real.pi_pos]

private lemma hasGradientAt_witnessClient (d : ℕ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : HasGradientAt (witnessClient d i) ((1 / 2 : ℝ) • x +
      ((if i = 0 then (1 : ℝ) else -1) * Real.cos (x 0)) • witnessBasis d) x := by
  have hq :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2) _ x :=
    ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_smul
      (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have hl := ((innerSL ℝ (witnessBasis d)).hasFDerivAt (x := x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (inner_witnessBasis_left d y).symm)
  refine hasGradientAt_iff_hasFDerivAt.2 ((hq.add (((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt
    x hl).const_smul (if i = 0 then (1 : ℝ) else -1))).congr_fderiv ?_)
  ext v; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left, id_eq]; ring

/-- Exact gradient `∇F_i(x) = (1 / 2) x ± cos(x_0) e_0` of `witnessClient d i`. -/
@[simp, grind =] theorem gradient_witnessClient (d : ℕ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    gradient (witnessClient d i) x = (1 / 2 : ℝ) • x +
      ((if i = 0 then (1 : ℝ) else -1) * Real.cos (x 0)) • witnessBasis d :=
  (hasGradientAt_witnessClient d i x).gradient

/-- Smoothness `IsSmoothClientFamily (3 / 2) (witnessClient d)` for every dimension `d + 1`. -/
theorem isSmoothClientFamily_witnessClient (d : ℕ) :
    IsSmoothClientFamily (3 / 2) (witnessClient d) := by
  refine isSmoothClientFamily_iff.2 ⟨by norm_num, fun i ↦
    PaperLib.Optimization.hasLipschitzGrad_gradient_iff.2
      ⟨by norm_num, fun x ↦ (hasGradientAt_witnessClient d i x).differentiableAt, fun x y ↦ ?_⟩⟩
  rw [gradient_witnessClient, gradient_witnessClient, add_sub_add_comm, ← smul_sub, ← sub_smul,
    ← mul_sub]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, Real.norm_eq_abs, norm_witnessBasis,
    mul_one, abs_mul, show |(if i = 0 then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num, one_mul]
  linarith [(Real.abs_cos_sub_cos_le (x 0) (y 0)).trans (PiLp.norm_apply_le (x - y) 0)]

/-- Heterogeneity `HasBoundedHeterogeneity 1 (witnessClient d)` (`σ_g = 1`). -/
theorem hasBoundedHeterogeneity_witnessClient (d : ℕ) :
    HasBoundedHeterogeneity 1 (witnessClient d) := by
  refine hasBoundedHeterogeneity_of_pointwise zero_le_one fun i x ↦ ?_
  have havg : ((2 : ℕ) : ℝ)⁻¹ •
      (gradient (witnessClient d 0) x + gradient (witnessClient d 1) x) = (1 / 2 : ℝ) • x := by
    ext j; simp [gradient_witnessClient]; ring
  rw [(isSmoothClientFamily_witnessClient d).gradient_finiteSumObj, Fin.sum_univ_two, havg,
    gradient_witnessClient, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_witnessBasis,
    mul_one, abs_mul, show |(if i = 0 then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num, one_mul]
  exact Real.abs_cos_le_one (x 0)

/-- Prefix filtration `ℱ_n = σ(ω_j : j < n)` on the finite Rademacher tape `Fin N → Bool`. -/
@[expose] def prefixFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → Bool)) where
  seq n := MeasurableSpace.comap
    (fun (ω : Fin N → Bool) (j : Fin N) ↦ if (j : ℕ) < n then ω j else false) inferInstance
  mono' n₁ n₂ h := by
    have hm1 : Measurable
        (fun (ω : Fin N → Bool) (j : Fin N) ↦ if (j : ℕ) < n₁ then ω j else false) :=
      measurable_pi_iff.2 fun j ↦ by
        by_cases hj : (j : ℕ) < n₁ <;> simp [hj, measurable_pi_apply, measurable_const]
    have hcomp : (fun (ω : Fin N → Bool) (j : Fin N) ↦ if (j : ℕ) < n₁ then ω j else false) =
        (fun (ω : Fin N → Bool) (j : Fin N) ↦ if (j : ℕ) < n₁ then ω j else false) ∘
          (fun (ω : Fin N → Bool) (j : Fin N) ↦ if (j : ℕ) < n₂ then ω j else false) :=
      funext fun ω ↦ funext fun j ↦ by
        by_cases h1 : (j : ℕ) < n₁
        · simp [h1, lt_of_lt_of_le h1 h]
        · simp [h1]
    dsimp only; conv_lhs => rw [hcomp]
    exact (hm1.comp (comap_measurable _)).comap_le
  le' n := (measurable_pi_iff.2 fun j ↦ by
    by_cases hj : (j : ℕ) < n <;> simp [hj, measurable_pi_apply, measurable_const]).comap_le

@[simp, grind =] theorem prefixFiltration_apply (N n : ℕ) :
    (prefixFiltration N n : MeasurableSpace (Fin N → Bool)) =
      MeasurableSpace.comap
        (fun (ω : Fin N → Bool) (j : Fin N) ↦ if (j : ℕ) < n then ω j else false)
        inferInstance := rfl

/-- Step-`s` Rademacher noise vector `±e_0` (`0` for `s ≥ N`) on `Fin N → Bool`. -/
@[expose] noncomputable def witnessNoise (N d s : ℕ) (ω : Fin N → Bool) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  if h : s < N then rademacherSign (ω ⟨s, h⟩) • witnessBasis d else 0

/-- Defining formula for `witnessNoise`. -/
theorem witnessNoise_def (N d s : ℕ) (ω : Fin N → Bool) : witnessNoise N d s ω =
    if h : s < N then rademacherSign (ω ⟨s, h⟩) • witnessBasis d else 0 := rfl

@[simp, grind =] theorem witnessNoise_of_lt {N : ℕ} (d : ℕ) {s : ℕ} (hs : s < N)
    (ω : Fin N → Bool) : witnessNoise N d s ω = rademacherSign (ω ⟨s, hs⟩) • witnessBasis d := by
  simp [witnessNoise_def, hs]

@[simp, grind =] theorem witnessNoise_of_ge {N : ℕ} (d : ℕ) {s : ℕ} (hs : N ≤ s)
    (ω : Fin N → Bool) : witnessNoise N d s ω = 0 := by simp [witnessNoise_def, hs]

/-- Closed-loop Rademacher base stochastic gradient sequence for `witnessClient d`. -/
@[expose] noncomputable def witnessGrad1 (N d : ℕ) (η_l lam α ρ : ℝ) (K : ℕ)
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) :
    ℕ → Fin 2 → ℕ → (Fin N → Bool) → EuclideanSpace ℝ (Fin (d + 1)) :=
  fun t i k ω ↦ oracleGrad1 η_l lam α ρ K x0
    (fun s j l x ↦ gradient (witnessClient d j) x + witnessNoise N d (s * K + l) ω)
    (fun s j l x ↦ gradient (witnessClient d j) x + witnessNoise N d (s * K + l) ω) t i k

/-- Defining formula for `witnessGrad1`. -/
theorem witnessGrad1_def (N d : ℕ) (η_l lam α ρ : ℝ) (K : ℕ)
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) : witnessGrad1 N d η_l lam α ρ K x0 =
    fun t i k ω ↦ oracleGrad1 η_l lam α ρ K x0
      (fun s j l x ↦ gradient (witnessClient d j) x + witnessNoise N d (s * K + l) ω)
      (fun s j l x ↦ gradient (witnessClient d j) x + witnessNoise N d (s * K + l) ω) t i k := rfl

/-- Closed-loop Rademacher perturbation stochastic gradient sequence for `witnessClient d`. -/
@[expose] noncomputable def witnessGrad2 (N d : ℕ) (η_l lam α ρ : ℝ) (K : ℕ)
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) :
    ℕ → Fin 2 → ℕ → (Fin N → Bool) → EuclideanSpace ℝ (Fin (d + 1)) :=
  fun t i k ω ↦ oracleGrad2 η_l lam α ρ K x0
    (fun s j l x ↦ gradient (witnessClient d j) x + witnessNoise N d (s * K + l) ω)
    (fun s j l x ↦ gradient (witnessClient d j) x + witnessNoise N d (s * K + l) ω) t i k

/-- Defining formula for `witnessGrad2`. -/
theorem witnessGrad2_def (N d : ℕ) (η_l lam α ρ : ℝ) (K : ℕ)
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) : witnessGrad2 N d η_l lam α ρ K x0 =
    fun t i k ω ↦ oracleGrad2 η_l lam α ρ K x0
      (fun s j l x ↦ gradient (witnessClient d j) x + witnessNoise N d (s * K + l) ω)
      (fun s j l x ↦ gradient (witnessClient d j) x + witnessNoise N d (s * K + l) ω) t i k := rfl

/-- Closed-loop evaluation identity for `witnessGrad1`. -/
theorem witnessGrad1_apply (N d : ℕ) (η_l lam α ρ : ℝ) (K : ℕ)
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) (t : ℕ) (i : Fin 2) (k : ℕ) (ω : Fin N → Bool) :
    witnessGrad1 N d η_l lam α ρ K x0 t i k ω = gradient (witnessClient d i)
      (stochLocal η_l lam α K x0 (witnessGrad1 N d η_l lam α ρ K x0)
        (witnessGrad2 N d η_l lam α ρ K x0) t i k ω) + witnessNoise N d (t * K + k) ω := by
  rw [witnessGrad1_def, stochLocal_apply, fedSpeedLocal_def]; exact oracleGrad1_def ..

/-- Closed-loop evaluation identity for `witnessGrad2`. -/
theorem witnessGrad2_apply (N d : ℕ) (η_l lam α ρ : ℝ) (K : ℕ)
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) (t : ℕ) (i : Fin 2) (k : ℕ) (ω : Fin N → Bool) :
    witnessGrad2 N d η_l lam α ρ K x0 t i k ω = gradient (witnessClient d i)
      (stochExtraPoint η_l lam α ρ K x0 (witnessGrad1 N d η_l lam α ρ K x0)
        (witnessGrad2 N d η_l lam α ρ K x0) t i k ω) + witnessNoise N d (t * K + k) ω := by
  rw [witnessGrad2_def, stochExtraPoint_apply, fedSpeedExtraPoint_def, fedSpeedLocal_def]
  exact oracleGrad2_def ..

private def flipTapeBit {N : ℕ} (s : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun ω j := if j = s then !ω j else ω j
  invFun ω j := if j = s then !ω j else ω j
  left_inv ω := by ext j; by_cases h : j = s <;> simp [h]
  right_inv ω := by ext j; by_cases h : j = s <;> simp [h]

private lemma stronglyMeasurable_witnessNoise (N d s : ℕ) :
    StronglyMeasurable[prefixFiltration N (s + 1)] (witnessNoise N d s) := by
  by_cases hs : s < N
  · have hm : Measurable[prefixFiltration N (s + 1)]
        (fun (ω : Fin N → Bool) (j : Fin N) ↦ if (j : ℕ) < s + 1 then ω j else false) :=
      prefixFiltration_apply N (s + 1) ▸ comap_measurable _
    have hc : Measurable[prefixFiltration N (s + 1)] (fun ω : Fin N → Bool ↦ ω ⟨s, hs⟩) := by
      simpa [Function.comp_def, Nat.lt_succ_self s] using
        (measurable_pi_apply (⟨s, hs⟩ : Fin N)).comp hm
    rw [show witnessNoise N d s = fun ω ↦ (if ω ⟨s, hs⟩ then (1 : ℝ) else -1) • witnessBasis d
      from funext fun ω ↦ by rw [witnessNoise_of_lt d hs, rademacherSign_def]]
    exact (StronglyMeasurable.ite (hc (measurableSet_singleton true))
      stronglyMeasurable_const stronglyMeasurable_const).smul_const _
  · exact (funext fun ω ↦ witnessNoise_of_ge d (not_lt.1 hs) ω) ▸ stronglyMeasurable_zero

private lemma memLp_of_stronglyMeasurable_finite {α E : Type*} {mα : MeasurableSpace α}
    [Finite α] [Nonempty α] [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → E} (hf : StronglyMeasurable f) : MemLp f 2 μ := by
  classical
  let _ := Fintype.ofFinite α
  exact MemLp.of_bound hf.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun ω ↦ ‖f ω‖)
    (ae_of_all _ fun ω ↦ Finset.le_sup' (fun ω' ↦ ‖f ω'‖) (Finset.mem_univ ω))

private lemma condExp_witnessNoise_ae_eq_zero (N d s : ℕ) :
    (coinTapeMeasure N)[witnessNoise N d s | prefixFiltration N s] =ᵐ[coinTapeMeasure N] 0 := by
  classical
  have hprob := isProbabilityMeasure_coinTapeMeasure N
  by_cases hs : s < N
  · refine (ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltration N).le s)
      ((memLp_of_stronglyMeasurable_finite (μ := coinTapeMeasure N)
        ((stronglyMeasurable_witnessNoise N d s).mono ((prefixFiltration N).le _))).integrable
        one_le_two) (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    obtain ⟨B, _, hBA⟩ := MeasurableSpace.measurableSet_comap.1 (prefixFiltration_apply N s ▸ hA)
    have hA_inv : ∀ ω, flipTapeBit ⟨s, hs⟩ ω ∈ A ↔ ω ∈ A := fun ω ↦ by
      rw [← hBA, Set.mem_preimage, Set.mem_preimage]
      exact iff_of_eq (congrArg (· ∈ B) (funext fun j ↦ by
        by_cases hj : (j : ℕ) < s
        · simp [flipTapeBit, hj, show j ≠ ⟨s, hs⟩ from fun h ↦ hj.ne (congrArg Fin.val h)]
        · simp [hj]))
    have hflip : ∀ ω, A.indicator (witnessNoise N d s) (flipTapeBit ⟨s, hs⟩ ω) =
        -A.indicator (witnessNoise N d s) ω := fun ω ↦ by
      rw [Set.indicator_apply, Set.indicator_apply, hA_inv ω]
      split_ifs
      · simp [flipTapeBit, witnessNoise_of_lt d hs, rademacherSign_not, neg_smul]
      · simp
    symm; rw [← integral_indicator (((prefixFiltration N).le s) A hA),
      integral_coinTapeMeasure_eq_avg]
    set S := ∑ ω : Fin N → Bool, A.indicator (witnessNoise N d s) ω
    have hneg : S = -S := by
      dsimp only [S]; conv_lhs => rw [← Equiv.sum_comp (flipTapeBit ⟨s, hs⟩)]
      simp_rw [hflip, Finset.sum_neg_distrib]
    rw [(smul_eq_zero.1 ((two_smul ℝ S).trans (add_eq_zero_iff_eq_neg.2 hneg))).resolve_left
      two_ne_zero, smul_zero]; simp
  · exact (funext fun ω ↦ witnessNoise_of_ge d (not_lt.1 hs) ω) ▸ condExp_zero.eventuallyEq

section WitnessAdapted
variable {N d : ℕ} {η_l lam α ρ : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin (d + 1))}
local notation "g1W" => witnessGrad1 N d η_l lam α ρ K x0
local notation "g2W" => witnessGrad2 N d η_l lam α ρ K x0
local notation "ℱW" => prefixFiltration N
local notation "xLocW" => stochLocal η_l lam α K x0 g1W g2W
local notation "xGlobW" => stochGlobal η_l lam α K x0 g1W g2W
local notation "gHatW" => stochProxControl η_l lam α K x0 g1W g2W

private lemma witness_grad_step_adapted {t k : ℕ} {i : Fin 2}
    (hxm : StronglyMeasurable[ℱW (t * K + k)] (xLocW t i k)) :
    StronglyMeasurable[ℱW (t * K + k + 1)] (g1W t i k) ∧
      StronglyMeasurable[ℱW (t * K + k + 1)] (g2W t i k) := by
  have hm1 := (ℱW).mono (Nat.le_succ (t * K + k))
  have hg1 : StronglyMeasurable[ℱW (t * K + k + 1)] (g1W t i k) :=
    (funext fun ω ↦ witnessGrad1_apply .. : g1W t i k =
      (fun ω ↦ gradient (witnessClient d i) (xLocW t i k ω)) + witnessNoise N d (t * K + k)) ▸
      (((isSmoothClientFamily_witnessClient d).stronglyMeasurable_gradient_comp i hxm).mono
        hm1).add (stronglyMeasurable_witnessNoise N d _)
  have hg2_eq : g2W t i k =
      (fun ω ↦ gradient (witnessClient d i) (xLocW t i k ω + ρ • g1W t i k ω)) +
        witnessNoise N d (t * K + k) := funext fun ω ↦ by
    rw [witnessGrad2_apply, stochExtraPoint_apply, fedSpeedExtraPoint_apply, ← stochLocal_apply]
    rfl
  exact ⟨hg1, hg2_eq ▸ ((isSmoothClientFamily_witnessClient
    d).stronglyMeasurable_gradient_comp i ((hxm.mono hm1).add (hg1.const_smul ρ))).add
    (stronglyMeasurable_witnessNoise N d _)⟩

private lemma witness_round_local_adapted {t : ℕ} (hg : StronglyMeasurable[ℱW (t * K)] (xGlobW t))
    (hp : ∀ i : Fin 2, StronglyMeasurable[ℱW (t * K)] (gHatW t i)) (i : Fin 2) {k : ℕ}
    (hk : k ≤ K) : StronglyMeasurable[ℱW (t * K + k)] (xLocW t i k) := by
  induction k with
  | zero => simpa [stochLocal_zero] using hg
  | succ k ih =>
    have hk' := (Nat.lt_of_succ_le hk).le; obtain ⟨hg1m, hg2m⟩ := witness_grad_step_adapted (ih hk')
    have hqm : StronglyMeasurable[ℱW (t * K + k + 1)] (stochQuasiGrad α g1W g2W t i k) :=
      (funext fun ω ↦ by simp [stochQuasiGrad_apply, quasiGrad_apply] :
        stochQuasiGrad α g1W g2W t i k = fun ω ↦ (1 - α) • g1W t i k ω + α • g2W t i k ω) ▸
        (hg1m.const_smul (1 - α)).add (hg2m.const_smul α)
    have hsub := (ℱW).mono (Nat.le_add_right (t * K) k)
    have hsub1 := (ℱW).mono (Nat.le_succ (t * K + k)); rw [stochLocal_succ]
    exact ((ih hk').mono hsub1).sub (((hqm.sub ((hp i).mono (hsub.trans hsub1))).add
      ((((ih hk').sub (hg.mono hsub)).mono hsub1).const_smul lam⁻¹)).const_smul η_l)

private lemma witness_adapted (t : ℕ) :
    (∀ (i : Fin 2) (k : ℕ), k ≤ K → StronglyMeasurable[ℱW (t * K + k)] (xLocW t i k)) ∧
    (∀ (i : Fin 2) (k : ℕ), k < K → StronglyMeasurable[ℱW (t * K + k + 1)] (g1W t i k) ∧
      StronglyMeasurable[ℱW (t * K + k + 1)] (g2W t i k)) := by
  have hstep : ∀ s : ℕ, StronglyMeasurable[ℱW (s * K)] (xGlobW s) ∧
      ∀ i : Fin 2, StronglyMeasurable[ℱW (s * K)] (gHatW s i) := fun s ↦ by
    induction s with
    | zero => exact ⟨by rw [Nat.zero_mul, stochGlobal_zero]; exact stronglyMeasurable_const,
        fun i ↦ by rw [Nat.zero_mul, stochProxControl_zero]; exact stronglyMeasurable_const⟩
    | succ s ih =>
      have hloc := fun i ↦ witness_round_local_adapted ih.1 ih.2 i le_rfl
      rw [show (s + 1) * K = s * K + K by ring]
      have hsub := (ℱW).mono (Nat.le_add_right (s * K) K)
      have hprox : ∀ i : Fin 2, StronglyMeasurable[ℱW (s * K + K)] (gHatW (s + 1) i) := fun i ↦ by
        rw [stochProxControl_succ_raw]
        exact ((ih.2 i).mono hsub).sub (((hloc i).sub (ih.1.mono hsub)).const_smul lam⁻¹)
      exact ⟨by
        rw [stochGlobal_succ]
        exact (Finset.stronglyMeasurable_fun_sum Finset.univ
          fun i _ ↦ (hloc i).sub ((hprox i).const_smul lam)).const_smul ((2 : ℕ) : ℝ)⁻¹, hprox⟩
  exact ⟨fun i k hk ↦ witness_round_local_adapted (hstep t).1 (hstep t).2 i hk, fun i k hk ↦
    witness_grad_step_adapted (witness_round_local_adapted (hstep t).1 (hstep t).2 i hk.le)⟩

end WitnessAdapted

/-- Stochastic gradient assumption `HasBoundedStochasticGrad` with `σ_l = 1` for the Rademacher
witness on `(Fin N → Bool, coinTapeMeasure N, prefixFiltration N)` across all `t : ℕ`. -/
theorem hasBoundedStochasticGrad_witness (N d : ℕ) (η_l lam α ρ : ℝ) (K : ℕ)
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) :
    HasBoundedStochasticGrad (prefixFiltration N) (coinTapeMeasure N) (witnessClient d)
      η_l lam α ρ K x0 1 (witnessGrad1 N d η_l lam α ρ K x0)
      (witnessGrad2 N d η_l lam α ρ K x0) := by
  let μW := coinTapeMeasure N; let ℱW := prefixFiltration N
  let g1W := witnessGrad1 N d η_l lam α ρ K x0; let g2W := witnessGrad2 N d η_l lam α ρ K x0
  have hprob := isProbabilityMeasure_coinTapeMeasure N
  rw [hasBoundedStochasticGrad_iff]; refine ⟨zero_le_one, fun t i k hk ↦ ?_⟩
  obtain ⟨hloc_t, hgrad_t⟩ := witness_adapted (N := N) (d := d) (η_l := η_l) (lam := lam)
    (α := α) (ρ := ρ) (K := K) (x0 := x0) t
  have hxm := hloc_t i k hk.le; obtain ⟨hg1m, hg2m⟩ := hgrad_t i k hk
  have hgx_int := ((isSmoothClientFamily_witnessClient d).memLp_gradient_comp i (μ := μW)
    (memLp_of_stronglyMeasurable_finite (hxm.mono (ℱW.le _)))).integrable one_le_two
  have hn_l2 := memLp_of_stronglyMeasurable_finite (μ := μW)
    ((stronglyMeasurable_witnessNoise N d (t * K + k)).mono (ℱW.le _))
  have hn_zero := condExp_witnessNoise_ae_eq_zero N d (t * K + k)
  have hg1_n : (fun ω ↦ g1W t i k ω - gradient (witnessClient d i)
      (stochLocal η_l lam α K x0 g1W g2W t i k ω)) = witnessNoise N d (t * K + k) :=
    funext fun ω ↦ by dsimp only [g1W, g2W]; rw [witnessGrad1_apply, add_sub_cancel_left]
  have hg2_n : (fun ω ↦ g2W t i k ω - gradient (witnessClient d i)
      (stochExtraPoint η_l lam α ρ K x0 g1W g2W t i k ω)) = witnessNoise N d (t * K + k) :=
    funext fun ω ↦ by dsimp only [g1W, g2W]; rw [witnessGrad2_apply, add_sub_cancel_left]
  have hce1 : μW[g1W t i k | ℱW (t * K + k)] =ᵐ[μW] fun ω ↦
      gradient (witnessClient d i) (stochLocal η_l lam α K x0 g1W g2W t i k ω) := by
    rw [show g1W t i k = (fun ω ↦ gradient (witnessClient d i) (stochLocal η_l lam α K x0 g1W g2W
      t i k ω)) + witnessNoise N d (t * K + k) from funext fun ω ↦ witnessGrad1_apply ..]
    have hidem := condExp_of_stronglyMeasurable (μ := μW) (ℱW.le (t * K + k))
      ((isSmoothClientFamily_witnessClient d).stronglyMeasurable_gradient_comp i hxm) hgx_int
    filter_upwards [condExp_add hgx_int (hn_l2.integrable one_le_two) (ℱW (t * K + k)),
      hn_zero] with ω ha hz
    simp only [Pi.add_apply, Pi.zero_apply] at ha hz ⊢; rw [ha, hidem, hz, add_zero]
  have hvar : μW[fun ω ↦ ‖witnessNoise N d (t * K + k) ω‖ ^ 2 | ℱW (t * K + k)] ≤ᵐ[μW]
      fun _ ↦ (1 : ℝ) ^ 2 := (condExp_const (μ := μW) (ℱW.le (t * K + k)) ((1 : ℝ) ^ 2)) ▸
    condExp_mono (hn_l2.integrable_norm_pow (by norm_num)) (integrable_const _)
      (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hs : t * K + k < N
        · simp [witnessNoise_of_lt d hs, norm_smul, sq_rademacherSign]
        · simp [witnessNoise_of_ge d (Nat.le_of_not_lt hs)])
  exact ⟨hg1m, hg2m, memLp_of_stronglyMeasurable_finite (μ := μW) (hg1m.mono (ℱW.le _)),
    memLp_of_stronglyMeasurable_finite (μ := μW) (hg2m.mono (ℱW.le _)), hce1,
    (congrArg (fun f ω ↦ ‖f ω‖ ^ 2) hg1_n) ▸ hvar, hg2_n ▸ hn_zero,
    (congrArg (fun f ω ↦ ‖f ω‖ ^ 2) hg2_n) ▸ hvar⟩

/-- Joint intended-domain non-convex multi-client Rademacher witness simultaneously inhabiting
probability space, strict non-convexity (`¬ ConvexOn`), `(3 / 2)`-smoothness, heterogeneity
`σ_g = 1`, unbiased unit-variance (`σ_l = 1`) stochastic gradients adapted to `prefixFiltration N`,
exact unit noise on every `t * T + k < N`, and both finite-horizon and `O(1 / T)` rate bounds. -/
theorem fedSpeed_nonconvex_witness (N d T : ℕ) (hT : 0 < T) {α ρ0 : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hT_rho : 12 * α ^ 2 * (3 / 2 : ℝ) ^ 2 * ρ0 ^ 2 ≤ (T : ℝ))
    (x0 : EuclideanSpace ℝ (Fin (d + 1))) :
    let L : ℝ := 3 / 2
    let lam : ℝ := (64 * max L 1)⁻¹
    let η_l : ℝ := lam / (T : ℝ)
    let ρ : ℝ := ρ0 / Real.sqrt (T : ℝ)
    let μ := coinTapeMeasure N
    let ℱ := prefixFiltration N
    let F_loc := witnessClient d
    let g1 := witnessGrad1 N d η_l lam α ρ T x0
    let g2 := witnessGrad2 N d η_l lam α ρ T x0
    IsProbabilityMeasure μ ∧ ¬ ConvexOn ℝ Set.univ (F_loc 0) ∧
      IsSmoothClientFamily L F_loc ∧ HasBoundedHeterogeneity 1 F_loc ∧
      HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ T x0 1 g1 g2 ∧
      (∀ t i k ω, t * T + k < N →
        ‖g1 t i k ω - gradient (F_loc i) (stochLocal η_l lam α T x0 g1 g2 t i k ω)‖ ^ 2 = 1) ∧
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (TauCeti.finiteSumObj F_loc)
        (stochZSeq η_l lam α T x0 g1 g2 t ω)‖ ^ 2 ∂μ ≤
          (TauCeti.finiteSumObj F_loc x0 - 0) / (lam * repairedKappa α ρ L * (T : ℝ)) +
          128 * lam ^ 2 * L ^ 2 / (repairedKappa α ρ L * (T : ℝ)) *
            ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖gradient (F_loc i) x0‖ ^ 2) +
          (340 * L * η_l * (1 : ℝ) ^ 2 +
            α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2)) /
            repairedKappa α ρ L) ∧
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (TauCeti.finiteSumObj F_loc)
        (stochZSeq η_l lam α T x0 g1 g2 t ω)‖ ^ 2 ∂μ ≤
          fedSpeedFastConstant F_loc x0 0 L α ρ0 1 1 / (T : ℝ)) := by
  have hprob := isProbabilityMeasure_coinTapeMeasure N
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hsmooth := isSmoothClientFamily_witnessClient d
  have hhet := hasBoundedHeterogeneity_witnessClient d
  have hlam : (0 : ℝ) < (64 * max (3 / 2 : ℝ) 1)⁻¹ := by norm_num
  have hbdd := hasBoundedStochasticGrad_witness N d ((64 * max (3 / 2 : ℝ) 1)⁻¹ / (T : ℝ))
    (64 * max (3 / 2 : ℝ) 1)⁻¹ α (ρ0 / Real.sqrt (T : ℝ)) T x0
  have hρ : α ^ 2 * (3 / 2 : ℝ) ^ 2 * (ρ0 / Real.sqrt (T : ℝ)) ^ 2 ≤ 1 / 12 := by
    nth_rw 2 [div_pow]; rw [Real.sq_sqrt hT_pos.le, mul_div_assoc', div_le_iff₀ hT_pos]; linarith
  refine ⟨hprob, not_convexOn_witnessClient_zero d, hsmooth, hhet, hbdd, fun t i k ω ht ↦ ?_,
    fedSpeed_stationarity_rate_range hsmooth hhet hbdd (finiteSumObj_witnessClient_nonneg d)
      (by norm_num) (div_pos hlam hT_pos) hlam (div_le_self hlam.le (Nat.one_le_cast.2 hT))
      (by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hlam.ne']) (by norm_num) hα0 hα1 hρ hT,
    fedSpeed_fast_rate_inv_T hsmooth hhet (finiteSumObj_witnessClient_nonneg d) (by norm_num) hT
      hα0 hα1 hT_rho hbdd⟩
  rw [witnessGrad1_apply, witnessNoise_of_lt d ht, add_sub_cancel_left, norm_smul,
    norm_witnessBasis, mul_one, Real.norm_eq_abs, sq_abs, sq_rademacherSign]

private lemma tapeNoiseVec_eq_witnessNoise (T s : ℕ) (ω : Fin T → Bool) :
    tapeNoiseVec ω s = witnessNoise T 0 s ω := rfl

private lemma tape_adapted {lam : ℝ} {T : ℕ} (s : ℕ) :
    StronglyMeasurable[prefixFiltration T s] (stochGlobal lam lam 1 1 0
      (fun r i k ω ↦ tapeGrad1 lam T ω r i k) (fun r i k ω ↦ tapeGrad2 lam T ω r i k) s) ∧
    ∀ i : Fin 1, StronglyMeasurable[prefixFiltration T s] (stochProxControl lam lam 1 1 0
      (fun r i k ω ↦ tapeGrad1 lam T ω r i k) (fun r i k ω ↦ tapeGrad2 lam T ω r i k) s i) := by
  let ℱT := prefixFiltration T
  let g1T : ℕ → Fin 1 → ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun r i k ω ↦ tapeGrad1 lam T ω r i k
  let g2T : ℕ → Fin 1 → ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun r i k ω ↦ tapeGrad2 lam T ω r i k
  induction s with
  | zero =>
    exact ⟨by rw [stochGlobal_zero]; exact stronglyMeasurable_const,
      fun i ↦ by rw [stochProxControl_zero]; exact stronglyMeasurable_const⟩
  | succ s ih =>
    have hsub := ℱT.mono (Nat.le_succ s)
    have hg1_m : ∀ j : Fin 1, StronglyMeasurable[ℱT (s + 1)] (g1T s j 0) := fun j ↦ by
      have heq : g1T s j 0 = stochGlobal lam lam 1 1 0 g1T g2T s + witnessNoise T 0 s :=
        funext fun ω ↦ by
          dsimp only [g1T]
          rw [Pi.add_apply, tapeGrad1_apply, gradient_quadClient, fedSpeedLocal_zero,
            tapeNoiseVec_eq_witnessNoise, stochGlobal_apply]
      exact heq ▸ (ih.1.mono hsub).add (stronglyMeasurable_witnessNoise T 0 s)
    have hg2_m : ∀ j : Fin 1, StronglyMeasurable[ℱT (s + 1)] (g2T s j 0) := fun j ↦ by
      have heq : g2T s j 0 = stochGlobal lam lam 1 1 0 g1T g2T s + witnessNoise T 0 s :=
        funext fun ω ↦ by
          dsimp only [g2T]
          rw [Pi.add_apply, tapeGrad2_apply, fedSpeedExtraPoint_apply, zero_smul, add_zero,
            gradient_quadClient, fedSpeedLocal_zero, tapeNoiseVec_eq_witnessNoise,
            stochGlobal_apply]
      exact heq ▸ (ih.1.mono hsub).add (stronglyMeasurable_witnessNoise T 0 s)
    have hloc1 : ∀ j : Fin 1,
        StronglyMeasurable[ℱT (s + 1)] (stochLocal lam lam 1 1 0 g1T g2T s j 1) := fun j ↦ by
      have hqm : StronglyMeasurable[ℱT (s + 1)] (stochQuasiGrad 1 g1T g2T s j 0) :=
        (funext fun ω ↦ by simp [stochQuasiGrad_apply, quasiGrad_apply] :
          stochQuasiGrad 1 g1T g2T s j 0 = g2T s j 0) ▸ hg2_m j
      rw [stochLocal_succ, stochLocal_zero]
      exact ((ih.1.mono hsub).sub (((hqm.sub ((ih.2 j).mono hsub)).add
        (((ih.1.sub ih.1).mono hsub).const_smul lam⁻¹)).const_smul lam))
    have hprox : ∀ j : Fin 1,
        StronglyMeasurable[ℱT (s + 1)] (stochProxControl lam lam 1 1 0 g1T g2T (s + 1) j) :=
      fun j ↦ by
        rw [stochProxControl_succ_raw]
        exact ((ih.2 j).mono hsub).sub (((hloc1 j).sub (ih.1.mono hsub)).const_smul lam⁻¹)
    exact ⟨by
      rw [stochGlobal_succ]
      exact (Finset.stronglyMeasurable_fun_sum Finset.univ
        fun j _ ↦ (hloc1 j).sub ((hprox j).const_smul lam)).const_smul ((1 : ℕ) : ℝ)⁻¹, hprox⟩

/-- Filtered martingale-difference verification of `HasBoundedStochasticGrad` with `σ_l = 1` for
the Rademacher tape sequences `tapeGrad1` and `tapeGrad2` on `(Fin T → Bool, coinTapeMeasure T,
prefixFiltration T)`. -/
theorem hasBoundedStochasticGrad_tape (lam : ℝ) (T : ℕ) :
    HasBoundedStochasticGrad (prefixFiltration T) (coinTapeMeasure T) quadClient lam lam 1 0 1 0 1
      (fun r i k ω ↦ tapeGrad1 lam T ω r i k)
      (fun r i k ω ↦ tapeGrad2 lam T ω r i k) := by
  let μT := coinTapeMeasure T; let ℱT := prefixFiltration T
  let g1T : ℕ → Fin 1 → ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun r i k ω ↦ tapeGrad1 lam T ω r i k
  let g2T : ℕ → Fin 1 → ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun r i k ω ↦ tapeGrad2 lam T ω r i k
  have hprob := isProbabilityMeasure_coinTapeMeasure T
  rw [hasBoundedStochasticGrad_iff]; refine ⟨zero_le_one, fun t i k hk ↦ ?_⟩
  obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
  have hm := tape_adapted (lam := lam) (T := T) t
  have hsub := ℱT.mono (Nat.le_succ t)
  have hxm : StronglyMeasurable[ℱT t] (stochLocal lam lam 1 1 0 g1T g2T t i 0) := by
    rw [stochLocal_zero]; exact hm.1
  have hg1_eq : g1T t i 0 =
      (fun ω ↦ gradient (quadClient i) (stochLocal lam lam 1 1 0 g1T g2T t i 0 ω)) +
        witnessNoise T 0 t := funext fun ω ↦ by
    dsimp only [g1T]; rw [Pi.add_apply, tapeGrad1_apply, tapeNoiseVec_eq_witnessNoise]
    rfl
  have hg2_eq : g2T t i 0 =
      (fun ω ↦ gradient (quadClient i)
        (stochExtraPoint lam lam 1 0 1 0 g1T g2T t i 0 ω)) + witnessNoise T 0 t :=
    funext fun ω ↦ by
      dsimp only [g2T]; rw [Pi.add_apply, tapeGrad2_apply, tapeNoiseVec_eq_witnessNoise]
      rfl
  have hg1m : StronglyMeasurable[ℱT (t * 1 + 0 + 1)] (g1T t i 0) := by
    rw [mul_one, add_zero, hg1_eq]
    exact ((isSmoothClientFamily_quadClient.stronglyMeasurable_gradient_comp i hxm).mono hsub).add
      (stronglyMeasurable_witnessNoise T 0 t)
  have hg2m : StronglyMeasurable[ℱT (t * 1 + 0 + 1)] (g2T t i 0) := by
    rw [mul_one, add_zero, hg2_eq]
    have hext_eq : (fun ω ↦ gradient (quadClient i)
        (stochExtraPoint lam lam 1 0 1 0 g1T g2T t i 0 ω)) =
        fun ω ↦ gradient (quadClient i) (stochLocal lam lam 1 1 0 g1T g2T t i 0 ω) :=
      funext fun ω ↦ by simp [stochExtraPoint_apply, fedSpeedExtraPoint_apply]
    rw [hext_eq]
    exact ((isSmoothClientFamily_quadClient.stronglyMeasurable_gradient_comp i hxm).mono hsub).add
      (stronglyMeasurable_witnessNoise T 0 t)
  have hgx_int := (isSmoothClientFamily_quadClient.memLp_gradient_comp i (μ := μT)
    (memLp_of_stronglyMeasurable_finite (hxm.mono (ℱT.le _)))).integrable one_le_two
  have hn_l2 := memLp_of_stronglyMeasurable_finite (μ := μT)
    ((stronglyMeasurable_witnessNoise T 0 t).mono (ℱT.le _))
  have hn_zero := condExp_witnessNoise_ae_eq_zero T 0 t
  have hg1_n : (fun ω ↦ g1T t i 0 ω - gradient (quadClient i)
      (stochLocal lam lam 1 1 0 g1T g2T t i 0 ω)) = witnessNoise T 0 t :=
    funext fun ω ↦ by rw [hg1_eq, Pi.add_apply, add_sub_cancel_left]
  have hg2_n : (fun ω ↦ g2T t i 0 ω - gradient (quadClient i)
      (stochExtraPoint lam lam 1 0 1 0 g1T g2T t i 0 ω)) = witnessNoise T 0 t :=
    funext fun ω ↦ by rw [hg2_eq, Pi.add_apply, add_sub_cancel_left]
  have hce1 : μT[g1T t i 0 | ℱT (t * 1 + 0)] =ᵐ[μT] fun ω ↦
      gradient (quadClient i) (stochLocal lam lam 1 1 0 g1T g2T t i 0 ω) := by
    rw [mul_one, add_zero, hg1_eq]
    have hidem := condExp_of_stronglyMeasurable (μ := μT) (ℱT.le t)
      (isSmoothClientFamily_quadClient.stronglyMeasurable_gradient_comp i hxm) hgx_int
    filter_upwards [condExp_add hgx_int (hn_l2.integrable one_le_two) (ℱT t), hn_zero]
      with ω ha hz
    simp only [Pi.add_apply, Pi.zero_apply] at ha hz ⊢; rw [ha, hidem, hz, add_zero]
  have hvar : μT[fun ω ↦ ‖witnessNoise T 0 t ω‖ ^ 2 | ℱT (t * 1 + 0)] ≤ᵐ[μT]
      fun _ ↦ (1 : ℝ) ^ 2 := by
    rw [mul_one, add_zero]
    refine (condExp_const (μ := μT) (ℱT.le t) ((1 : ℝ) ^ 2)) ▸
      condExp_mono (hn_l2.integrable_norm_pow (by norm_num)) (integrable_const _)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hs : t < T
    · simp [witnessNoise_of_lt 0 hs, norm_smul, sq_rademacherSign]
    · simp [witnessNoise_of_ge 0 (Nat.le_of_not_lt hs)]
  exact ⟨hg1m, hg2m, memLp_of_stronglyMeasurable_finite (μ := μT) (hg1m.mono (ℱT.le _)),
    memLp_of_stronglyMeasurable_finite (μ := μT) (hg2m.mono (ℱT.le _)), hce1,
    (congrArg (fun f ω ↦ ‖f ω‖ ^ 2) hg1_n) ▸ hvar,
    by rw [mul_one, add_zero, hg2_n]; exact hn_zero,
    (congrArg (fun f ω ↦ ‖f ω‖ ^ 2) hg2_n) ▸ hvar⟩

end NonconvexWitness

end Papers.arxiv_2302_10429
