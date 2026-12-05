module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklHeatProcess
public import Papers.arxiv_2312_12895.BesselFeynmanKac
public import Papers.arxiv_2312_12895.ParitySubspaces
public import Papers.arxiv_2312_12895.DunklOperators

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Discrete-Time Dunkl Feynman–Kac Formula and Parity Reduction

Formalization of the discrete-time Dunkl Feynman–Kac kernel and expectation (`\\eqref{FKDunkl}`),
generator parity decomposition (`\\eqref{DunklGen+-0}`, `\\eqref{DunklGen+-}`), and the
Dunkl-to-Bessel Feynman–Kac reduction (`\\eqref{DunklHeatKernel}`, `\\eqref{FKDunkl2}`) of
Georg Junker, *"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"*
(`arXiv:2312.12895v1`), under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2312_12895

/-! ### 1. Discrete-Time Dunkl Feynman–Kac Kernel and Trajectory Expectation (`\eqref{FKDunkl}`) -/

/-- One-step symmetric-midpoint Dunkl Feynman–Kac kernel for step `τ_step` and potential `V`. -/
def dunklFKStepKernel (ν τ_step : ℝ) (V : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-(τ_step / 2) * (V x + V y)) * dunklHeatKernel ν τ_step x y

/-- Definitional unfolding of `dunklFKStepKernel`. -/
theorem dunklFKStepKernel_def (ν τ_step : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    dunklFKStepKernel ν τ_step V x y =
      Real.exp (-(τ_step / 2) * (V x + V y)) * dunklHeatKernel ν τ_step x y := by rfl

/-- Symmetry of `dunklFKStepKernel` in `x` and `y`. -/
theorem dunklFKStepKernel_comm (ν τ_step : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    dunklFKStepKernel ν τ_step V x y = dunklFKStepKernel ν τ_step V y x := by
  rw [dunklFKStepKernel_def, dunklFKStepKernel_def, add_comm (V x), dunklHeatKernel_comm]

/-- Nonnegativity of `dunklFKStepKernel` for `0 ≤ ν`. -/
theorem dunklFKStepKernel_nonneg {ν : ℝ} (hν : 0 ≤ ν) (τ_step : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    0 ≤ dunklFKStepKernel ν τ_step V x y :=
  mul_nonneg (Real.exp_pos _).le (dunklHeatKernel_nonneg hν τ_step x y)

/-- Upper bound for `dunklFKStepKernel` when `0 ≤ ν`, `0 ≤ τ_step`, and `V ≥ C`. -/
theorem dunklFKStepKernel_le {ν τ_step C : ℝ} (hν : 0 ≤ ν) (_hτ : 0 ≤ τ_step) {V : ℝ → ℝ}
    (hV : ∀ z, C ≤ V z) (x y : ℝ) :
    dunklFKStepKernel ν τ_step V x y ≤ Real.exp (-τ_step * C) * dunklHeatKernel ν τ_step x y := by
  rw [dunklFKStepKernel_def]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hV x, hV y]))
    (dunklHeatKernel_nonneg hν τ_step x y)

/-- `n`-step iterated Dunkl Feynman–Kac kernel with step `ε` under `dunklMeasure ν`. -/
def dunklFKIterKernel (ν ε : ℝ) (V : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ _ ↦ 0
  | 1 => dunklFKStepKernel ν ε V
  | n + 2 => fun x y ↦
      ∫ z, dunklFKStepKernel ν ε V x z * dunklFKIterKernel ν ε V (n + 1) z y ∂(dunklMeasure ν)

/-- Zero-step evaluation of `dunklFKIterKernel`. -/
@[simp] theorem dunklFKIterKernel_zero (ν ε : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    dunklFKIterKernel ν ε V 0 x y = 0 := by rfl

/-- One-step evaluation of `dunklFKIterKernel`. -/
@[simp] theorem dunklFKIterKernel_one (ν ε : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    dunklFKIterKernel ν ε V 1 x y = dunklFKStepKernel ν ε V x y := by rfl

/-- Recursive step evaluation of `dunklFKIterKernel` for `1 ≤ n`. -/
theorem dunklFKIterKernel_succ (ν ε : ℝ) (V : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    dunklFKIterKernel ν ε V (n + 1) x y =
      ∫ z, dunklFKStepKernel ν ε V x z * dunklFKIterKernel ν ε V n z y ∂(dunklMeasure ν) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- `N`-step discrete-time Dunkl Feynman–Kac kernel on `[0, τ]` (`\eqref{FKDunkl}`). -/
def dunklFKKernelN (ν τ : ℝ) (V : ℝ → ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  dunklFKIterKernel ν (τ / N) V N x y

/-- Definitional unfolding of `dunklFKKernelN`. -/
theorem dunklFKKernelN_def (ν τ : ℝ) (V : ℝ → ℝ) (N : ℕ) (x y : ℝ) :
    dunklFKKernelN ν τ V N x y = dunklFKIterKernel ν (τ / N) V N x y := by rfl

/-- Prefix step kernel built directly from `dunklTransitionKernel`. -/
def dunklChainStepKernel (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (n : ℕ) :
    ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ :=
  (dunklTransitionKernel ν hν Δ).comap
    (fun x : Π _ : Finset.Iic n, ℝ ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))

/-- Definitional unfolding of `dunklChainStepKernel`. -/
theorem dunklChainStepKernel_def (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (n : ℕ) :
    dunklChainStepKernel ν hν Δ n = (dunklTransitionKernel ν hν Δ).comap
      (fun x : Π _ : Finset.Iic n, ℝ ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n)) := by rfl

instance instIsMarkovKernel_dunklChainStepKernel (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (dunklChainStepKernel ν hν Δ n) := by
  rw [dunklChainStepKernel_def]; infer_instance

/-- Ionescu–Tulcea trajectory probability measure on `ℕ → ℝ` generated by `dunklChainStepKernel`.
-/
def dunklChainMeasure (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (μ₀ : Measure ℝ) : Measure (ℕ → ℝ) :=
  ProbabilityTheory.Kernel.trajMeasure μ₀ (dunklChainStepKernel ν hν Δ)

/-- Definitional unfolding of `dunklChainMeasure`. -/
theorem dunklChainMeasure_def (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (μ₀ : Measure ℝ) :
    dunklChainMeasure ν hν Δ μ₀ =
      ProbabilityTheory.Kernel.trajMeasure μ₀ (dunklChainStepKernel ν hν Δ) := by rfl

instance instIsProbabilityMeasure_dunklChainMeasure (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] : IsProbabilityMeasure (dunklChainMeasure ν hν Δ μ₀) := by
  rw [dunklChainMeasure_def]; infer_instance

/-- Càdlàg path-space law on `SkorokhodSpace ℝ` induced by `dunklChainMeasure` and
`dunklStepPath` (`\eqref{FKDunkl}`). -/
def dunklChainSkorokhodMeasure (ν : ℝ) (hν : 0 ≤ ν) (Δ c : ℝ) (hc : 0 ≤ c) (μ₀ : Measure ℝ) :
    Measure (ProbabilityTheory.SkorokhodSpace ℝ) :=
  (dunklChainMeasure ν hν Δ μ₀).map (dunklStepPath hc)

/-- Definitional unfolding of `dunklChainSkorokhodMeasure`. -/
theorem dunklChainSkorokhodMeasure_def (ν : ℝ) (hν : 0 ≤ ν) (Δ c : ℝ) (hc : 0 ≤ c)
    (μ₀ : Measure ℝ) :
    dunklChainSkorokhodMeasure ν hν Δ c hc μ₀ =
      (dunklChainMeasure ν hν Δ μ₀).map (dunklStepPath hc) := by rfl

/-- `N`-step discrete-time Dunkl Feynman–Kac expectation under `dunklChainMeasure`
(`\eqref{FKDunkl}`). -/
def dunklFKExpectationN (ν : ℝ) (hν : 0 ≤ ν) (τ : ℝ) (V f : ℝ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∫ ω, f (ω N) * Real.exp (-trapezoidSeqSum (τ / N) V N ω)
    ∂(dunklChainMeasure ν hν (τ / N) (Measure.dirac y))

/-- Definitional unfolding of `dunklFKExpectationN`. -/
theorem dunklFKExpectationN_def (ν : ℝ) (hν : 0 ≤ ν) (τ : ℝ) (V f : ℝ → ℝ) (N : ℕ) (y : ℝ) :
    dunklFKExpectationN ν hν τ V f N y =
      ∫ ω, f (ω N) * Real.exp (-trapezoidSeqSum (τ / N) V N ω)
        ∂(dunklChainMeasure ν hν (τ / N) (Measure.dirac y)) := by rfl

private lemma integrable_dunklHeatKernel_mul {ν τ₁ τ₂ : ℝ} (hν : 0 ≤ ν) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (x y : ℝ) :
    Integrable (fun z ↦ dunklHeatKernel ν τ₂ x z * dunklHeatKernel ν τ₁ z y) (dunklMeasure ν) := by
  have hck := dunklHeatKernel_add (by linarith : -1 / 2 < ν) hτ₁ hτ₂ x y
  by_contra hnot; rw [integral_undef hnot] at hck
  exact (dunklHeatKernel_pos hν (add_pos hτ₁ hτ₂) x y).ne' hck.symm

/-- Nonnegativity of `dunklFKIterKernel` for `0 ≤ ν`. -/
theorem dunklFKIterKernel_nonneg {ν : ℝ} (hν : 0 ≤ ν) (ε : ℝ) (V : ℝ → ℝ) :
    ∀ n x y, 0 ≤ dunklFKIterKernel ν ε V n x y
  | 0, _, _ => le_rfl
  | 1, x, y => dunklFKStepKernel_nonneg hν ε V x y
  | n + 2, x, y => integral_nonneg fun z ↦ mul_nonneg
      (dunklFKStepKernel_nonneg hν ε V x z) (dunklFKIterKernel_nonneg hν ε V (n + 1) z y)

/-- Joint measurability of `dunklFKIterKernel` when `V` is measurable (`-1/2 < ν`, `0 < ε`). -/
theorem measurable_dunklFKIterKernel {ν ε : ℝ} (hν : -1 / 2 < ν) (hε : 0 < ε) {V : ℝ → ℝ}
    (hV : Measurable V) : ∀ n : ℕ, Measurable (Function.uncurry (dunklFKIterKernel ν ε V n))
  | 0 => measurable_const
  | 1 => by
      have hs : Function.uncurry (dunklFKIterKernel ν ε V 1) = fun p : ℝ × ℝ ↦
          Real.exp (-(ε / 2) * (V p.1 + V p.2)) * dunklHeatKernel ν ε p.1 p.2 :=
        funext fun p ↦ dunklFKStepKernel_def ν ε V p.1 p.2
      rw [hs]; exact (Real.measurable_exp.comp (measurable_const.mul
        ((hV.comp measurable_fst).add (hV.comp measurable_snd)))).mul
        (continuous_dunklHeatKernel hν hε).measurable
  | n + 2 => by
      have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure hν
      exact (((measurable_dunklFKIterKernel hν hε hV 1).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((measurable_dunklFKIterKernel hν hε hV (n + 1)).comp (measurable_snd.prodMk
          (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right.measurable

/-- Heat-kernel domination for `dunklFKIterKernel` when `0 ≤ ν` and `V ≥ C`. -/
theorem dunklFKIterKernel_le {ν ε C : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV : ∀ z, C ≤ V z) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ x y : ℝ,
      dunklFKIterKernel ν ε V n x y ≤
        Real.exp (-(n : ℝ) * ε * C) * dunklHeatKernel ν ((n : ℝ) * ε) x y
  | 0, hn, _, _ => absurd hn (by decide)
  | 1, _, x, y => by simpa [dunklFKIterKernel_one] using dunklFKStepKernel_le hν hε.le hV x y
  | n + 2, _, x, y => by
      have hν' : -1 / 2 < ν := by linarith
      have ih := dunklFKIterKernel_le hν hε hV_meas hV (n := n + 1) (Nat.succ_le_succ n.zero_le)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ε := mul_pos (Nat.cast_pos.mpr n.succ_pos) hε
      have hdom := (integrable_dunklHeatKernel_mul hν hn1_pos hε x y).const_mul
        (Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C))
      have hpt (z : ℝ) : dunklFKStepKernel ν ε V x z * dunklFKIterKernel ν ε V (n + 1) z y ≤
          Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C) *
            (dunklHeatKernel ν ε x z * dunklHeatKernel ν (((n + 1 : ℕ) : ℝ) * ε) z y) :=
        (mul_le_mul (dunklFKStepKernel_le hν hε.le hV x z) (ih z y)
          (dunklFKIterKernel_nonneg hν ε V (n + 1) z y)
          (mul_nonneg (Real.exp_pos _).le (dunklHeatKernel_nonneg hν ε x z))).trans_eq
          (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; push_cast; ring)
      have hmeas_int : Measurable fun z ↦
          dunklFKStepKernel ν ε V x z * dunklFKIterKernel ν ε V (n + 1) z y :=
        ((measurable_dunklFKIterKernel hν' hε hV_meas 1).comp
          ((measurable_const (a := x)).prodMk measurable_id)).mul
          ((measurable_dunklFKIterKernel hν' hε hV_meas (n + 1)).comp
            (measurable_id.prodMk (measurable_const (a := y))))
      have hint := hdom.mono' hmeas_int.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (dunklFKStepKernel_nonneg hν ε V x z)
          (dunklFKIterKernel_nonneg hν ε V (n + 1) z y))]
        exact hpt z)
      calc dunklFKIterKernel ν ε V (n + 2) x y
          ≤ ∫ z, Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C) *
              (dunklHeatKernel ν ε x z * dunklHeatKernel ν (((n + 1 : ℕ) : ℝ) * ε) z y)
              ∂(dunklMeasure ν) := integral_mono hint hdom hpt
        _ = _ := by rw [integral_const_mul,
          dunklHeatKernel_add hν' hn1_pos hε x y]; congr 2; push_cast; ring

/-- Upper bound for `dunklFKKernelN` when `0 ≤ ν`, `0 < τ`, and `V ≥ C`. -/
theorem dunklFKKernelN_le {ν τ C : ℝ} (hν : 0 ≤ ν) (hτ : 0 < τ) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV : ∀ z, C ≤ V z) {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    dunklFKKernelN ν τ V N x y ≤ Real.exp (-τ * C) * dunklHeatKernel ν τ x y := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have h := dunklFKIterKernel_le hν (div_pos hτ hN_pos) hV_meas hV hN x y
  rwa [show -(N : ℝ) * (τ / (N : ℝ)) * C = -τ * C by field_simp [hN_pos.ne'],
    mul_div_cancel₀ _ hN_pos.ne'] at h

/-- Semigroup composition of `dunklFKIterKernel` under `dunklMeasure ν` (`0 ≤ ν`, `0 < ε`). -/
theorem dunklFKIterKernel_add {ν ε : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) :
    ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ x y : ℝ,
      ∫ z, dunklFKIterKernel ν ε V m x z * dunklFKIterKernel ν ε V n z y ∂(dunklMeasure ν) =
        dunklFKIterKernel ν ε V (m + n) x y
  | 0, _, hm, _, _, _ => absurd hm (by decide)
  | 1, n, _, hn, x, y => by
      simp_rw [dunklFKIterKernel_one]; rw [add_comm 1 n, dunklFKIterKernel_succ ν ε V hn x y]
  | m + 2, n, _, hn, x, y => by
      obtain ⟨C, hC⟩ := hV_lb; have hν' : -1 / 2 < ν := by linarith
      have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure hν'
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ m.zero_le
      have hmn1 : 1 ≤ m + 1 + n := Nat.le_add_right_of_le hm1
      have ih := dunklFKIterKernel_add hν hε hV_meas ⟨C, hC⟩ hm1 hn
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * ε := mul_pos (Nat.cast_pos.mpr m.succ_pos) hε
      have hn_pos : (0 : ℝ) < (n : ℝ) * ε :=
        mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)) hε
      have hmn_pos : (0 : ℝ) < ((m + 1 + n : ℕ) : ℝ) * ε :=
        mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hmn1)) hε
      have hprod_meas : Measurable fun p : ℝ × ℝ ↦
          dunklFKStepKernel ν ε V x p.2 * dunklFKIterKernel ν ε V (m + 1) p.2 p.1 *
            dunklFKIterKernel ν ε V n p.1 y :=
        (((measurable_dunklFKIterKernel hν' hε hV_meas 1).comp
          (measurable_const.prodMk measurable_snd)).mul
          ((measurable_dunklFKIterKernel hν' hε hV_meas (m + 1)).comp
            (measurable_snd.prodMk measurable_fst))).mul
          ((measurable_dunklFKIterKernel hν' hε hV_meas n).comp
            (measurable_fst.prodMk measurable_const))
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦
          dunklFKStepKernel ν ε V x p.2 * dunklFKIterKernel ν ε V (m + 1) p.2 p.1 *
            dunklFKIterKernel ν ε V n p.1 y) ((dunklMeasure ν).prod (dunklMeasure ν)) := by
        rw [integrable_prod_iff' hprod_meas.aestronglyMeasurable]
        refine ⟨ae_of_all _ fun w ↦ ((integrable_dunklHeatKernel_mul hν hn_pos hm_pos w y).const_mul
            (dunklFKStepKernel ν ε V x w * Real.exp (-((m + 1 : ℕ) : ℝ) * ε * C) *
              Real.exp (-(n : ℝ) * ε * C))).mono'
            (hprod_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
            (ae_of_all _ fun z ↦ ?_), ?_⟩
        · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (dunklFKStepKernel_nonneg hν ε V x w)
            (dunklFKIterKernel_nonneg hν ε V (m + 1) w z))
            (dunklFKIterKernel_nonneg hν ε V n z y))]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left
              (dunklFKIterKernel_le hν hε hV_meas hC hm1 w z)
              (dunklFKStepKernel_nonneg hν ε V x w)) (dunklFKIterKernel_le hν hε hV_meas hC hn z y)
            (dunklFKIterKernel_nonneg hν ε V n z y)
            (mul_nonneg (dunklFKStepKernel_nonneg hν ε V x w) (mul_nonneg (Real.exp_pos _).le
              (dunklHeatKernel_nonneg hν _ w z)))).trans_eq (by ring)
        · have heq : (fun w ↦ ∫ z, ‖dunklFKStepKernel ν ε V x w *
              dunklFKIterKernel ν ε V (m + 1) w z * dunklFKIterKernel ν ε V n z y‖
              ∂(dunklMeasure ν)) = fun w ↦
              dunklFKStepKernel ν ε V x w * dunklFKIterKernel ν ε V (m + 1 + n) w y := by
            ext w; have hnn (z : ℝ) : ‖dunklFKStepKernel ν ε V x w *
                dunklFKIterKernel ν ε V (m + 1) w z * dunklFKIterKernel ν ε V n z y‖ =
                dunklFKStepKernel ν ε V x w *
                  (dunklFKIterKernel ν ε V (m + 1) w z * dunklFKIterKernel ν ε V n z y) := by
              rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (dunklFKStepKernel_nonneg hν ε V x w)
                (dunklFKIterKernel_nonneg hν ε V (m + 1) w z))
                (dunklFKIterKernel_nonneg hν ε V n z y)), mul_assoc]
            simp_rw [hnn, integral_const_mul, ih w y]
          rw [heq]
          refine ((integrable_dunklHeatKernel_mul hν hmn_pos hε x y).const_mul
            (Real.exp (-ε * C) * Real.exp (-((m + 1 + n : ℕ) : ℝ) * ε * C))).mono'
            (((measurable_dunklFKIterKernel hν' hε hV_meas 1).comp
              (measurable_const.prodMk measurable_id)).mul
              ((measurable_dunklFKIterKernel hν' hε hV_meas (m + 1 + n)).comp
                (measurable_id.prodMk measurable_const))).aestronglyMeasurable
            (ae_of_all _ fun w ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (dunklFKStepKernel_nonneg hν ε V x w)
            (dunklFKIterKernel_nonneg hν ε V (m + 1 + n) w y))]
          exact (mul_le_mul (dunklFKStepKernel_le hν hε.le hC x w)
            (dunklFKIterKernel_le hν hε hV_meas hC hmn1 w y)
            (dunklFKIterKernel_nonneg hν ε V (m + 1 + n) w y)
            (mul_nonneg (Real.exp_pos _).le (dunklHeatKernel_nonneg hν ε x w))).trans_eq (by ring)
      calc ∫ z, dunklFKIterKernel ν ε V (m + 2) x z * dunklFKIterKernel ν ε V n z y
              ∂(dunklMeasure ν)
          = ∫ z, ∫ w, dunklFKStepKernel ν ε V x w * dunklFKIterKernel ν ε V (m + 1) w z *
              dunklFKIterKernel ν ε V n z y ∂(dunklMeasure ν) ∂(dunklMeasure ν) :=
            integral_congr_ae (ae_of_all _ fun z ↦ by
              dsimp only; rw [dunklFKIterKernel_succ ν ε V hm1 x z, ← integral_mul_const])
        _ = ∫ w, ∫ z, dunklFKStepKernel ν ε V x w * dunklFKIterKernel ν ε V (m + 1) w z *
              dunklFKIterKernel ν ε V n z y ∂(dunklMeasure ν) ∂(dunklMeasure ν) :=
            integral_integral_swap hprod_int
        _ = ∫ w, dunklFKStepKernel ν ε V x w * dunklFKIterKernel ν ε V (m + 1 + n) w y
              ∂(dunklMeasure ν) :=
            integral_congr_ae (ae_of_all _ fun w ↦ by
              dsimp only; simp_rw [mul_assoc, integral_const_mul, ih w y])
        _ = dunklFKIterKernel ν ε V (m + 2 + n) x y := by
            rw [show m + 2 + n = (m + 1 + n) + 1 by omega, dunklFKIterKernel_succ ν ε V hmn1 x y]

/-- Symmetry of `dunklFKIterKernel` in `x` and `y` (`0 ≤ ν`, `0 < ε`). -/
theorem dunklFKIterKernel_comm {ν ε : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) :
    ∀ (n : ℕ) (x y : ℝ), dunklFKIterKernel ν ε V n x y = dunklFKIterKernel ν ε V n y x
  | 0, _, _ => rfl
  | 1, x, y => dunklFKStepKernel_comm ν ε V x y
  | n + 2, x, y => by
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ n.zero_le
      rw [← dunklFKIterKernel_add hν hε hV_meas hV_lb hn1 le_rfl x y,
        dunklFKIterKernel_succ ν ε V hn1 y x]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [dunklFKIterKernel_one, dunklFKStepKernel_comm ν ε V z y,
          dunklFKIterKernel_comm hν hε hV_meas hV_lb (n + 1) x z, mul_comm])

/-- Symmetry of `dunklFKKernelN` in `x` and `y` (`0 ≤ ν`, `0 < τ`, `1 ≤ N`). -/
theorem dunklFKKernelN_comm {ν τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 < τ) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    dunklFKKernelN ν τ V N x y = dunklFKKernelN ν τ V N y x :=
  dunklFKIterKernel_comm hν
    (div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))) hV_meas hV_lb N x y

private lemma integral_dunklTransitionKernel_eq {ν : ℝ} (hν : 0 ≤ ν) {τ : ℝ} (hτ : 0 < τ)
    (x : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ y, f y ∂(dunklTransitionKernel ν hν τ x) =
      ∫ y, dunklHeatKernel ν τ x y • f y ∂(dunklMeasure ν) := by
  have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (dunklHeatKernel ν τ x y) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_dunklHeatKernel (by linarith) hτ).comp (f := fun y ↦ (x, y))
        (by fun_prop)).measurable
  rw [dunklTransitionKernel_apply ν hν hτ x,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (dunklHeatKernel_nonneg hν τ x y)])

private lemma dunklFKStepKernel_integral_bdd {ν ε C : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε)
    {V g : ℝ → ℝ} (hV_meas : Measurable V) (hV : ∀ z, C ≤ V z)
    (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ z, |g z| ≤ M) :
    Measurable (fun z ↦ ∫ x, dunklFKStepKernel ν ε V x z * g x ∂(dunklMeasure ν)) ∧
      ∀ z, |∫ x, dunklFKStepKernel ν ε V x z * g x ∂(dunklMeasure ν)| ≤
        Real.exp (-ε * C) * M := by
  have hν' : -1 / 2 < ν := by linarith
  have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure hν'
  have hm : Measurable fun p : ℝ × ℝ ↦ dunklFKStepKernel ν ε V p.2 p.1 * g p.2 :=
    ((measurable_dunklFKIterKernel hν' hε hV_meas 1).comp
      (measurable_snd.prodMk measurable_fst)).mul (hg_meas.comp measurable_snd)
  refine ⟨hm.stronglyMeasurable.integral_prod_right.measurable, fun z ↦ ?_⟩
  have hpt (x : ℝ) : |dunklFKStepKernel ν ε V x z * g x| ≤
      (Real.exp (-ε * C) * M) * dunklHeatKernel ν ε z x := by
    rw [abs_mul, abs_of_nonneg (dunklFKStepKernel_nonneg hν ε V x z)]
    exact (mul_le_mul (dunklFKStepKernel_le hν hε.le hV x z) (hg_bd x) (abs_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (dunklHeatKernel_nonneg hν ε x z))).trans_eq
      (by rw [dunklHeatKernel_comm]; ring)
  have hdom := (integrable_dunklHeatKernel hν' ε z).const_mul (Real.exp (-ε * C) * M)
  have hint := hdom.mono'
    (hm.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_abs]; exact hpt x)
  calc |∫ x, dunklFKStepKernel ν ε V x z * g x ∂(dunklMeasure ν)|
      ≤ ∫ x, |dunklFKStepKernel ν ε V x z * g x| ∂(dunklMeasure ν) := abs_integral_le_integral_abs
    _ ≤ ∫ x, (Real.exp (-ε * C) * M) * dunklHeatKernel ν ε z x ∂(dunklMeasure ν) :=
        integral_mono hint hdom hpt
    _ = Real.exp (-ε * C) * M := by
        rw [integral_const_mul, integral_dunklHeatKernel_right hν' hε z, mul_one]

private lemma dunklFKIterKernel_swap_mul {ν ε C : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε)
    {V g : ℝ → ℝ} (hV_meas : Measurable V) (hV : ∀ z, C ≤ V z)
    (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ z, |g z| ≤ M) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    ∫ z, dunklFKIterKernel ν ε V n z y *
        (∫ x, dunklFKStepKernel ν ε V x z * g x ∂(dunklMeasure ν)) ∂(dunklMeasure ν) =
      ∫ x, dunklFKIterKernel ν ε V (n + 1) x y * g x ∂(dunklMeasure ν) := by
  have hν' : -1 / 2 < ν := by linarith
  have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure hν'
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bd 0)
  have hprod_meas : Measurable fun p : ℝ × ℝ ↦
      dunklFKIterKernel ν ε V n p.1 y * (dunklFKStepKernel ν ε V p.2 p.1 * g p.2) :=
    ((measurable_dunklFKIterKernel hν' hε hV_meas n).comp
      (measurable_fst.prodMk measurable_const)).mul
      (((measurable_dunklFKIterKernel hν' hε hV_meas 1).comp
        (measurable_snd.prodMk measurable_fst)).mul (hg_meas.comp measurable_snd))
  have hpt_x (z x : ℝ) : ‖dunklFKIterKernel ν ε V n z y * (dunklFKStepKernel ν ε V x z * g x)‖ ≤
      (dunklFKIterKernel ν ε V n z y * (Real.exp (-ε * C) * M)) * dunklHeatKernel ν ε z x := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (dunklFKIterKernel_nonneg hν ε V n z y),
      abs_of_nonneg (dunklFKStepKernel_nonneg hν ε V x z)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (dunklFKStepKernel_le hν hε.le hV x z) (hg_bd x)
      (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (dunklHeatKernel_nonneg hν ε x z)))
      (dunklFKIterKernel_nonneg hν ε V n z y)).trans_eq (by rw [dunklHeatKernel_comm]; ring)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      dunklFKIterKernel ν ε V n p.1 y * (dunklFKStepKernel ν ε V p.2 p.1 * g p.2))
      ((dunklMeasure ν).prod (dunklMeasure ν)) := by
    rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ ((integrable_dunklHeatKernel hν' ε z).const_mul _).mono'
      (hprod_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hpt_x z)), ((integrable_dunklHeatKernel hν' ((n : ℝ) * ε) y).const_mul
        (Real.exp (-(n : ℝ) * ε * C) * (Real.exp (-ε * C) * M))).mono'
      (hprod_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hdom_x := (integrable_dunklHeatKernel hν' ε z).const_mul
      (dunklFKIterKernel ν ε V n z y * (Real.exp (-ε * C) * M))
    have hint_x := hdom_x.mono'
      (hprod_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [norm_norm]; exact hpt_x z x)
    calc ∫ x, ‖dunklFKIterKernel ν ε V n z y * (dunklFKStepKernel ν ε V x z * g x)‖
            ∂(dunklMeasure ν)
        ≤ ∫ x, (dunklFKIterKernel ν ε V n z y * (Real.exp (-ε * C) * M)) *
            dunklHeatKernel ν ε z x ∂(dunklMeasure ν) := integral_mono hint_x hdom_x (hpt_x z)
      _ = dunklFKIterKernel ν ε V n z y * (Real.exp (-ε * C) * M) := by
          rw [integral_const_mul, integral_dunklHeatKernel_right hν' hε z, mul_one]
      _ ≤ _ := by
          rw [dunklHeatKernel_comm ν ((n : ℝ) * ε) y z]
          exact (mul_le_mul_of_nonneg_right (dunklFKIterKernel_le hν hε hV_meas hV hn z y)
            (mul_nonneg (Real.exp_pos _).le hM0)).trans_eq (by ring)
  calc ∫ z, dunklFKIterKernel ν ε V n z y *
          (∫ x, dunklFKStepKernel ν ε V x z * g x ∂(dunklMeasure ν)) ∂(dunklMeasure ν)
      = ∫ z, ∫ x, dunklFKIterKernel ν ε V n z y * (dunklFKStepKernel ν ε V x z * g x)
          ∂(dunklMeasure ν) ∂(dunklMeasure ν) :=
        integral_congr_ae (ae_of_all _ fun z ↦ (integral_const_mul _ _).symm)
    _ = ∫ x, ∫ z, dunklFKIterKernel ν ε V n z y * (dunklFKStepKernel ν ε V x z * g x)
          ∂(dunklMeasure ν) ∂(dunklMeasure ν) := integral_integral_swap hprod_int
    _ = ∫ x, dunklFKIterKernel ν ε V (n + 1) x y * g x ∂(dunklMeasure ν) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [dunklFKIterKernel_succ ν ε V hn x y, ← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring))

private theorem dunklChainMeasure_map_eval_zero (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (y : ℝ) :
    (dunklChainMeasure ν hν Δ (Measure.dirac y)).map (fun ω : ℕ → ℝ ↦ ω 0) = Measure.dirac y := by
  let i0 : Finset.Iic 0 := ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)
  have hi0 : Measurable (fun x : Π _ : Finset.Iic 0, ℝ ↦ x i0) := measurable_pi_apply i0
  rw [dunklChainMeasure_def, Kernel.trajMeasure,
    show (fun ω : ℕ → ℝ ↦ ω 0) = (fun x : Π _ : Finset.Iic 0, ℝ ↦ x i0) ∘ Preorder.frestrictLe 0
      from rfl, ← Measure.map_map hi0 (Preorder.measurable_frestrictLe 0),
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map hi0 e.symm.measurable]
  have hid : ((fun x : Π _ : Finset.Iic 0, ℝ ↦ x i0) ∘ e.symm) = id := by ext x; rfl
  rw [hid, Measure.map_id]

private theorem dunklChainMeasure_fk_iter (ν : ℝ) (hν : 0 ≤ ν) {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (g : ℝ → ℝ), Measurable g → (∃ M, ∀ z, |g z| ≤ M) → ∀ y : ℝ,
      ∫ ω, g (ω n) * Real.exp (-trapezoidSeqSum ε V n ω)
          ∂(dunklChainMeasure ν hν ε (Measure.dirac y)) =
        ∫ x, dunklFKIterKernel ν ε V n x y * g x ∂(dunklMeasure ν)
  | 0, hn, _, _, _, _ => absurd hn (by decide)
  | 1, _, g, hg_meas, _, y => by
      have hae : ∀ᵐ ω ∂(dunklChainMeasure ν hν ε (Measure.dirac y)), ω 0 = y :=
        HasLaw.ae_eq_of_dirac
          ⟨(measurable_pi_apply 0).aemeasurable, dunklChainMeasure_map_eval_zero ν hν ε y⟩
      let φ : ℝ → ℝ := fun x ↦ g x * Real.exp (-(ε / 2) * (V y + V x))
      have hφ_meas : Measurable φ :=
        hg_meas.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add hV_meas)))
      have hcongr : ∫ ω, g (ω 1) * Real.exp (-trapezoidSeqSum ε V 1 ω)
            ∂(dunklChainMeasure ν hν ε (Measure.dirac y)) =
          ∫ ω, φ (ω 1) ∂(dunklChainMeasure ν hν ε (Measure.dirac y)) :=
        integral_congr_ae (hae.mono fun ω hω ↦ by
          dsimp only [φ]; rw [trapezoidSeqSum_def, Finset.range_one, Finset.sum_singleton, hω,
            neg_mul])
      have hmap1 : (dunklChainMeasure ν hν ε (Measure.dirac y)).map (fun ω ↦ ω 1) =
          dunklTransitionKernel ν hν ε y := by
        rw [dunklChainMeasure_def, Kernel.trajMeasure, Measure.map_dirac y,
          Measure.dirac_bind (Kernel.measurable _),
          show (fun ω : ℕ → ℝ ↦ ω 1) = fun ω : ℕ → ℝ ↦ ω (0 + 1) from rfl,
          ← Kernel.map_apply _ (measurable_pi_apply (0 + 1)),
          Kernel.map_traj_succ_self (X := fun _ ↦ ℝ) (κ := dunklChainStepKernel ν hν ε) (a := 0)]
        rfl
      rw [hcongr, ← integral_map (measurable_pi_apply 1).aemeasurable hφ_meas.aestronglyMeasurable,
        hmap1, integral_dunklTransitionKernel_eq hν hε y]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [φ]; rw [smul_eq_mul, dunklFKIterKernel_one, dunklFKStepKernel_def,
          dunklHeatKernel_comm ν ε y x, add_comm (V y) (V x)]; ring)
  | n + 2, _, g, hg_meas, ⟨M, hg_bd⟩, y => by
      obtain ⟨C, hC⟩ := hV_lb
      let μ := dunklChainMeasure ν hν ε (Measure.dirac y)
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ n.zero_le
      let S : (Π _ : Finset.Iic (n + 1), ℝ) → ℝ := fun u ↦ ∑ k : Fin (n + 1), (ε / 2) *
        (V (u ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt k.2)⟩) +
          V (u ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩))
      have hS_meas : Measurable S := Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul
        ((hV_meas.comp (measurable_pi_apply _)).add (hV_meas.comp (measurable_pi_apply _)))
      let F : (Π _ : Finset.Iic (n + 1), ℝ) × ℝ → ℝ := fun p ↦ Real.exp (-S p.1) *
        (g p.2 * Real.exp (-(ε / 2) * (V (p.1 ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) + V p.2)))
      have hF_meas : Measurable F :=
        (Real.measurable_exp.comp (hS_meas.comp measurable_fst).neg).mul
        ((hg_meas.comp measurable_snd).mul (Real.measurable_exp.comp (measurable_const.mul
          ((hV_meas.comp ((measurable_pi_apply _).comp measurable_fst)).add
            (hV_meas.comp measurable_snd)))))
      have hcomp_eq : μ.map (fun ω ↦ (Preorder.frestrictLe (n + 1) ω, ω (n + 2))) =
          (μ.map (Preorder.frestrictLe (n + 1))) ⊗ₘ dunklChainStepKernel ν hν ε (n + 1) := by
        simpa [μ, dunklChainMeasure_def] using
          (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ ↦ ℝ) (μ₀ := Measure.dirac y) (κ := dunklChainStepKernel ν hν ε)
            (a := n + 1)).symm
      have : IsProbabilityMeasure (μ.map (Preorder.frestrictLe (n + 1))) :=
        (Measure.isProbabilityMeasure_map_iff
          (Preorder.measurable_frestrictLe (n + 1)).aemeasurable).mpr inferInstance
      have hF_int : Integrable F
          ((μ.map (Preorder.frestrictLe (n + 1))) ⊗ₘ dunklChainStepKernel ν hν ε (n + 1)) := by
        refine Integrable.of_bound hF_meas.aestronglyMeasurable
          (Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C) * max M 0) (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs]; dsimp only [F]
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
          mul_left_comm, ← Real.exp_add, mul_comm]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) ((hg_bd p.2).trans (le_max_left M 0))
          (abs_nonneg _) (Real.exp_pos _).le
        have hS_ge : ((n + 1 : ℕ) : ℝ) * ε * C ≤ S p.1 := by
          calc ((n + 1 : ℕ) : ℝ) * ε * C = ∑ _k : Fin (n + 1), (ε * C) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
            _ ≤ S p.1 := Finset.sum_le_sum fun k _ ↦ by
                have h1 := hC (p.1 ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt k.2)⟩)
                have h2 := hC (p.1 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩); nlinarith
        have hlast := hC (p.1 ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩); have hp2 := hC p.2
        push_cast at hS_ge ⊢; nlinarith
      let g' : ℝ → ℝ := fun z ↦ ∫ x, dunklFKStepKernel ν ε V x z * g x ∂(dunklMeasure ν)
      obtain ⟨hg'_meas, hg'_bd⟩ := dunklFKStepKernel_integral_bdd hν hε hV_meas hC hg_meas hg_bd
      have hS_eq (ω : ℕ → ℝ) :
          S (Preorder.frestrictLe (n + 1) ω) = trapezoidSeqSum ε V (n + 1) ω := by
        simp only [S, Preorder.frestrictLe_apply]
        rw [trapezoidSeqSum_def, Fin.sum_univ_eq_sum_range
          (fun k ↦ (ε / 2) * (V (ω k) + V (ω (k + 1)))) (n + 1)]
      have hrew : (fun ω : ℕ → ℝ ↦ g (ω (n + 2)) * Real.exp (-trapezoidSeqSum ε V (n + 2) ω)) =
          fun ω ↦ F (Preorder.frestrictLe (n + 1) ω, ω (n + 2)) := by
        ext ω; dsimp only [F]; rw [hS_eq, trapezoidSeqSum_def, trapezoidSeqSum_def,
          Finset.sum_range_succ, neg_add, Real.exp_add, neg_mul]
        simp only [Preorder.frestrictLe_apply]; ring
      have hstep_int (u : Π _ : Finset.Iic (n + 1), ℝ) :
          ∫ x, F (u, x) ∂(dunklChainStepKernel ν hν ε (n + 1) u) =
            Real.exp (-S u) * g' (u ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) := by
        rw [dunklChainStepKernel_def, Kernel.comap_apply, integral_dunklTransitionKernel_eq hν hε]
        dsimp only [F, g']; rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [smul_eq_mul, dunklFKStepKernel_def, dunklHeatKernel_comm ν ε _ x,
            add_comm (V x)]; ring)
      have hm_pair : Measurable fun ω : ℕ → ℝ ↦ (Preorder.frestrictLe (n + 1) ω, ω (n + 2)) :=
        (Preorder.measurable_frestrictLe (n + 1)).prodMk (measurable_pi_apply (n + 2))
      calc ∫ ω, g (ω (n + 2)) * Real.exp (-trapezoidSeqSum ε V (n + 2) ω) ∂μ
          = ∫ p, F p ∂(μ.map (fun ω ↦ (Preorder.frestrictLe (n + 1) ω, ω (n + 2)))) := by
            rw [hrew, integral_map hm_pair.aemeasurable hF_meas.aestronglyMeasurable]
        _ = ∫ u, ∫ x, F (u, x) ∂(dunklChainStepKernel ν hν ε (n + 1) u)
              ∂(μ.map (Preorder.frestrictLe (n + 1))) := by
            rw [hcomp_eq, MeasureTheory.Measure.integral_compProd hF_int]
        _ = ∫ ω, g' (ω (n + 1)) * Real.exp (-trapezoidSeqSum ε V (n + 1) ω) ∂μ := by
            simp_rw [hstep_int]
            rw [integral_map (Preorder.measurable_frestrictLe (n + 1)).aemeasurable
              ((Real.measurable_exp.comp hS_meas.neg).mul
                (hg'_meas.comp (measurable_pi_apply _))).aestronglyMeasurable]
            exact integral_congr_ae (ae_of_all _ fun ω ↦ by
              dsimp only; rw [hS_eq, Preorder.frestrictLe_apply, mul_comm])
        _ = ∫ z, dunklFKIterKernel ν ε V (n + 1) z y * g' z ∂(dunklMeasure ν) :=
            dunklChainMeasure_fk_iter ν hν hε hV_meas ⟨C, hC⟩ hn1 g' hg'_meas ⟨_, hg'_bd⟩ y
        _ = ∫ x, dunklFKIterKernel ν ε V (n + 2) x y * g x ∂(dunklMeasure ν) :=
            dunklFKIterKernel_swap_mul hν hε hV_meas hC hg_meas hg_bd hn1 y

/-- **Discrete-time Dunkl Feynman–Kac expectation identity (`\eqref{FKDunkl}`)**: for `0 ≤ ν`,
`0 < τ`, `1 ≤ N`, measurable bounded-below `V`, and measurable bounded `f`, the `N`-step
expectation under `dunklChainMeasure` equals integration against `dunklFKKernelN`. -/
theorem dunklFKExpectationN_eq_integral (ν : ℝ) (hν : 0 ≤ ν) {τ : ℝ} (hτ : 0 < τ)
    {V f : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ z, |f z| ≤ M) {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    dunklFKExpectationN ν hν τ V f N y =
      ∫ x, dunklFKKernelN ν τ V N x y * f x ∂(dunklMeasure ν) :=
  dunklChainMeasure_fk_iter ν hν
    (div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)))
    hV_meas hV_lb hN f hf_meas hf_bd y

/-- One-step agreement between `DunklHeatProcess.dunklTrajMeasure` and `dunklFKExpectationN` at
`N = 1`. -/
theorem dunklTrajMeasure_fk_one (ν : ℝ) (hν : 0 ≤ ν) {τ : ℝ} (hτ : 0 < τ)
    {V f : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ z, |f z| ≤ M) (y : ℝ) :
    ∫ ω, f (ω 1) * Real.exp (-trapezoidSeqSum (τ / 1) V 1 ω)
        ∂(dunklTrajMeasure ν hν (τ / 1) (Measure.dirac y)) =
      dunklFKExpectationN ν hν τ V f 1 y := by
  have hae : ∀ᵐ ω ∂(dunklTrajMeasure ν hν (τ / 1) (Measure.dirac y)), ω 0 = y :=
    HasLaw.ae_eq_of_dirac
      ⟨(measurable_pi_apply 0).aemeasurable, dunklTrajMeasure_map_eval_zero ν hν _ _⟩
  let φ : ℝ → ℝ := fun x ↦ f x * Real.exp (-((τ / 1) / 2) * (V y + V x))
  have hφ_meas : Measurable φ :=
    hf_meas.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add hV_meas)))
  have hcongr : ∫ ω, f (ω 1) * Real.exp (-trapezoidSeqSum (τ / 1) V 1 ω)
        ∂(dunklTrajMeasure ν hν (τ / 1) (Measure.dirac y)) =
      ∫ ω, φ (ω 1) ∂(dunklTrajMeasure ν hν (τ / 1) (Measure.dirac y)) :=
    integral_congr_ae (hae.mono fun ω hω ↦ by
      dsimp only [φ]; rw [trapezoidSeqSum_def, Finset.range_one, Finset.sum_singleton, hω, neg_mul])
  have hmap1 : (dunklTrajMeasure ν hν (τ / 1) (Measure.dirac y)).map (fun ω ↦ ω 1) =
      dunklTransitionKernel ν hν (τ / 1) y := by
    simpa [Nat.cast_one, one_mul, Measure.dirac_bind (Kernel.measurable _)] using
      dunklTrajMeasure_map_eval ν hν (div_pos hτ one_pos).le (Measure.dirac y) 1
  rw [hcongr, ← integral_map (measurable_pi_apply 1).aemeasurable hφ_meas.aestronglyMeasurable,
    hmap1, integral_dunklTransitionKernel_eq hν (div_pos hτ one_pos) y,
    dunklFKExpectationN_eq_integral ν hν hτ hV_meas hV_lb hf_meas hf_bd le_rfl y]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only [φ]; rw [smul_eq_mul, dunklFKKernelN_def, Nat.cast_one, dunklFKIterKernel_one,
      dunklFKStepKernel_def, dunklHeatKernel_comm ν (τ / 1) y x, add_comm (V y) (V x)]; ring)

/-- **Càdlàg path-space correspondence (`\eqref{FKDunkl}`)**: the `N`-step Dunkl Feynman–Kac
expectation under `dunklChainSkorokhodMeasure` (on `SkorokhodSpace ℝ`) equals
`dunklFKExpectationN` and integration against `dunklFKKernelN`. -/
theorem dunklSkorokhodMeasure_fk_eq_integral (ν : ℝ) (hν : 0 ≤ ν) {τ : ℝ} (hτ : 0 < τ)
    {V f : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ z, |f z| ≤ M) {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    let c : ℝ := (N : ℝ) / τ
    ∫ X : ProbabilityTheory.SkorokhodSpace ℝ, f (X (⟨τ, hτ.le⟩ : ℝ≥0)) *
        Real.exp (-∑ k ∈ Finset.range N, ((τ / N) / 2) *
          (V (X (Real.toNNReal ((k : ℝ) * (τ / N)))) +
            V (X (Real.toNNReal (((k : ℝ) + 1) * (τ / N))))))
        ∂(dunklChainSkorokhodMeasure ν hν (τ / N) c (by positivity) (Measure.dirac y)) =
      ∫ x, dunklFKKernelN ν τ V N x y * f x ∂(dunklMeasure ν) := by
  intro c
  have hc : 0 ≤ c := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hmeas_int : Measurable fun X : ProbabilityTheory.SkorokhodSpace ℝ ↦
      f (X (⟨τ, hτ.le⟩ : ℝ≥0)) * Real.exp (-∑ k ∈ Finset.range N, ((τ / N) / 2) *
        (V (X (Real.toNNReal ((k : ℝ) * (τ / N)))) +
          V (X (Real.toNNReal (((k : ℝ) + 1) * (τ / N)))))) :=
    (hf_meas.comp (ProbabilityTheory.SkorokhodSpace.measurable_eval _)).mul
      (Real.measurable_exp.comp (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul
        ((hV_meas.comp (ProbabilityTheory.SkorokhodSpace.measurable_eval _)).add
          (hV_meas.comp (ProbabilityTheory.SkorokhodSpace.measurable_eval _)))).neg)
  rw [dunklChainSkorokhodMeasure_def,
    integral_map (measurable_dunklStepPath hc).aemeasurable hmeas_int.aestronglyMeasurable]
  have hk_floor (k : ℕ) : ⌊c * ((Real.toNNReal ((k : ℝ) * (τ / N)) : ℝ≥0) : ℝ)⌋₊ = k := by
    rw [Real.coe_toNNReal _ (by positivity)]
    dsimp [c]; rw [show ((N : ℝ) / τ) * ((k : ℝ) * (τ / (N : ℝ))) = (k : ℝ) by
      field_simp [hτ.ne', hN_pos.ne'], Nat.floor_natCast]
  have hτ_fl : ⌊c * ((⟨τ, hτ.le⟩ : ℝ≥0) : ℝ)⌋₊ = N := by
    change ⌊c * τ⌋₊ = N
    dsimp [c]; rw [div_mul_cancel₀ _ hτ.ne', Nat.floor_natCast]
  have hrew : (fun ω : ℕ → ℝ ↦ f (dunklStepPath hc ω (⟨τ, hτ.le⟩ : ℝ≥0)) *
      Real.exp (-∑ k ∈ Finset.range N, ((τ / N) / 2) *
        (V (dunklStepPath hc ω (Real.toNNReal ((k : ℝ) * (τ / N)))) +
          V (dunklStepPath hc ω (Real.toNNReal (((k : ℝ) + 1) * (τ / N))))))) =
      fun ω ↦ f (ω N) * Real.exp (-trapezoidSeqSum (τ / N) V N ω) := by
    ext ω
    have h1 : dunklStepPath hc ω (⟨τ, hτ.le⟩ : ℝ≥0) = ω N :=
      (dunklStepPath_apply hc ω ⟨τ, hτ.le⟩).trans (congrArg ω hτ_fl)
    have h2 : ∑ k ∈ Finset.range N, ((τ / N) / 2) *
        (V (dunklStepPath hc ω (Real.toNNReal ((k : ℝ) * (τ / N)))) +
          V (dunklStepPath hc ω (Real.toNNReal (((k : ℝ) + 1) * (τ / N))))) =
        trapezoidSeqSum (τ / N) V N ω := by
      rw [trapezoidSeqSum_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dunklStepPath_apply, dunklStepPath_apply, hk_floor k]
      have hk1 : ⌊c * ((Real.toNNReal (((k : ℝ) + 1) * (τ / N)) : ℝ≥0) : ℝ)⌋₊ = k + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using hk_floor (k + 1)
      rw [hk1]
    rw [h1, h2]
  rw [hrew]; exact dunklFKExpectationN_eq_integral ν hν hτ hV_meas hV_lb hf_meas hf_bd hN y

/-! ### 2. Parity Decomposition and Dunkl-to-Bessel Reduction
(`\eqref{DunklGen+-0}`, `\eqref{DunklGen+-}`, `\eqref{DunklHeatKernel}`, `\eqref{FKDunkl2}`) -/

/-- An even potential `V` commutes with `evenProj` (`P_+ V = V P_+ = P_+ V P_+`). -/
theorem evenProj_mul_of_isEvenFun {V : ℝ → ℝ} (hV : IsEvenFun V) (f : ℝ → ℂ) :
    evenProj (fun x ↦ (V x : ℂ) * f x) = fun x ↦ (V x : ℂ) * evenProj f x := by
  ext x; simp only [evenProj_apply, (isEvenFun_def _).mp hV x, Complex.real_smul]; ring

/-- An even potential `V` commutes with `oddProj` (`P_- V = V P_- = P_- V P_-`). -/
theorem oddProj_mul_of_isEvenFun {V : ℝ → ℝ} (hV : IsEvenFun V) (f : ℝ → ℂ) :
    oddProj (fun x ↦ (V x : ℂ) * f x) = fun x ↦ (V x : ℂ) * oddProj f x := by
  ext x; simp only [oddProj_apply, (isEvenFun_def _).mp hV x, Complex.real_smul]; ring

private lemma contDiff_evenProj {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (evenProj f) := by
  rw [evenProj_def]; simp_rw [reflectionOp_def]; exact (hf.add (hf.comp contDiff_neg)).const_smul _

private lemma contDiff_oddProj {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (oddProj f) := by
  rw [oddProj_def]; simp_rw [reflectionOp_def]; exact (hf.sub (hf.comp contDiff_neg)).const_smul _

private lemma hasCompactSupport_evenProj {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (evenProj f) := by
  rw [evenProj_def]; simp_rw [reflectionOp_def]
  exact (hf.add (hf.comp_homeomorph (Homeomorph.neg ℝ))).smul_left

private lemma hasCompactSupport_oddProj {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (oddProj f) := by
  rw [oddProj_def]; simp_rw [reflectionOp_def]
  exact (hf.sub (hf.comp_homeomorph (Homeomorph.neg ℝ))).smul_left

private lemma contDiff_one_dunklDeriv (ν : ℝ) {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 1 (dunklDeriv ν v) := by
  let g : ℝ → ℂ := fun x ↦ ∫ t in (-1 : ℝ)..1, deriv v (t * x)
  have hv1 := hv.differentiable (by norm_num)
  have hv' : ContDiff ℝ 1 (deriv v) := hv.deriv' (n := 1)
  have hv2 := hv'.differentiable one_ne_zero
  have hv2c : Continuous (deriv (deriv v)) := hv'.continuous_deriv le_rfl
  have hg_eq (x : ℝ) : dunklDeriv ν v x = deriv v x + (ν : ℂ) * g x := by
    by_cases hx : x = 0
    · subst hx; simp only [dunklDeriv_zero, g, mul_zero, intervalIntegral.integral_const,
        sub_neg_eq_add, one_add_one_eq_two, Complex.real_smul]; push_cast; ring
    · have hd (t : ℝ) (_ : t ∈ Set.uIcc (-1 : ℝ) 1) :
          HasDerivAt (fun s ↦ v (s * x)) ((x : ℂ) * deriv v (t * x)) t :=
        ((hv1 (t * x)).hasDerivAt.scomp t
          (by simpa using (hasDerivAt_id' t).mul_const x)).congr_deriv (by rw [Complex.real_smul])
      have hint : IntervalIntegrable (fun t ↦ (x : ℂ) * deriv v (t * x)) volume (-1) 1 :=
        ((hv'.continuous.comp (continuous_id.mul continuous_const)).const_mul _).intervalIntegrable
          _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      rw [intervalIntegral.integral_const_mul] at hftc
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have hg_val : g x = (v x - v (-x)) / (x : ℂ) := by
        dsimp [g]; rw [eq_div_iff hxC, mul_comm, hftc]; simp
      rw [dunklDeriv_of_ne_zero ν v hx, hg_val]; ring
  have hloc_bd (x₀ : ℝ) : ∃ B : ℝ, ∀ x ∈ Metric.ball x₀ 1, ∀ t ∈ Set.uIoc (-1 : ℝ) 1,
      ‖(t : ℂ) * deriv (deriv v) (t * x)‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hv2c.continuousOn (s := Set.Icc (-(|x₀| + 1)) (|x₀| + 1)))
    refine ⟨B, fun x hx t ht ↦ ?_⟩
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), Set.mem_Ioc] at ht
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hx1 : |x| ≤ |x₀| + 1 := by
      linarith [(abs_sub_abs_le_abs_sub x x₀).trans_lt (mem_ball_iff_norm.mp hx)]
    have htx : t * x ∈ Set.Icc (-(|x₀| + 1)) (|x₀| + 1) :=
      abs_le.mp (by rw [abs_mul]; nlinarith [ht1, abs_nonneg t, abs_nonneg x])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul ht1 (hB _ htx) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hg_diff (x₀ : ℝ) :
      HasDerivAt g (∫ t in (-1 : ℝ)..1, (t : ℂ) * deriv (deriv v) (t * x₀)) x₀ := by
    obtain ⟨B, hB⟩ := hloc_bd x₀
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := -1) (b := 1)
      (Metric.ball_mem_nhds x₀ one_pos)
      (Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
      ((hv'.continuous.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ht x hx ↦ hB x hx t ht) intervalIntegrable_const
      (ae_of_all _ fun t _ x _ ↦ ((hv2 (t * x)).hasDerivAt.scomp x
        (by simpa using (hasDerivAt_id' x).const_mul t)).congr_deriv
        (by rw [Complex.real_smul]))).2
  have hg'_cont : Continuous fun x : ℝ ↦ ∫ t in (-1 : ℝ)..1, (t : ℂ) * deriv (deriv v) (t * x) := by
    rw [continuous_iff_continuousAt]; intro x₀; obtain ⟨B, hB⟩ := hloc_bd x₀
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun x t ↦ (t : ℂ) * deriv (deriv v) (t * x))
      (f := fun t ↦ (t : ℂ) * deriv (deriv v) (t * x₀)) (bound := fun _ ↦ B)
      (Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
      (by filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
          exact ae_of_all _ fun t ht ↦ hB x hx t ht)
      intervalIntegrable_const
      (ae_of_all _ fun t _ ↦ (Continuous.continuousAt (by fun_prop)).tendsto)
  rw [show dunklDeriv ν v = fun x ↦ deriv v x + (ν : ℂ) * g x from funext hg_eq]
  exact hv'.add (contDiff_const.mul (contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hg_diff x).differentiableAt,
      by simpa only [funext fun x ↦ (hg_diff x).deriv] using hg'_cont⟩))

/-- Parity splitting of the Dunkl generator (`\eqref{DunklGen+-0}`):
`L^{(ν)} f = L^{(ν)} (P_+ f) + L^{(ν)} (P_- f)` for `C^2` functions. -/
theorem dunklGenExpr_eq_evenProj_add_oddProj (ν : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    dunklGenExpr ν f x = dunklGenExpr ν (evenProj f) x + dunklGenExpr ν (oddProj f) x := by
  have h1 := contDiff_evenProj hf; have h2 := contDiff_oddProj hf
  have hD : dunklDeriv ν f = dunklDeriv ν (evenProj f) + dunklDeriv ν (oddProj f) := by
    ext y; conv_lhs => rw [← evenProj_add_oddProj f]
    exact dunklDeriv_add ν ((h1.differentiable (by norm_num)) y)
      ((h2.differentiable (by norm_num)) y)
  rw [dunklGenExpr_apply, dunklGenExpr_apply, dunklGenExpr_apply, hD,
    dunklDeriv_add ν ((contDiff_one_dunklDeriv ν h1).differentiable one_ne_zero x)
      ((contDiff_one_dunklDeriv ν h2).differentiable one_ne_zero x)]
  ring

/-- `P_+ L^{(ν)} f = L^{(ν)} (P_+ f)` and `P_- L^{(ν)} f = L^{(ν)} (P_- f)` (`\eqref{DunklGen+-0}`,
`\eqref{DunklGen+-}`). -/
theorem evenProj_oddProj_dunklGenExpr (ν : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    evenProj (dunklGenExpr ν f) x = dunklGenExpr ν (evenProj f) x ∧
      oddProj (dunklGenExpr ν f) x = dunklGenExpr ν (oddProj f) x := by
  have hev : IsEvenFun (dunklGenExpr ν (evenProj f)) := (isEvenFun_def _).mpr fun y ↦ by
    simp only [dunklGenExpr_apply]
    have h := congrFun (dunklDeriv_dunklDeriv_reflectionOp ν (evenProj f)) y
    rw [reflectionOp_evenProj, reflectionOp_apply] at h; rw [h]
  have hod : IsOddFun (dunklGenExpr ν (oddProj f)) := (isOddFun_def _).mpr fun y ↦ by
    simp only [dunklGenExpr_apply]
    have h := congrFun (dunklDeriv_dunklDeriv_reflectionOp ν (oddProj f)) y
    rw [reflectionOp_oddProj,
      show dunklDeriv ν (dunklDeriv ν (-oddProj f)) =
        dunklDeriv ν (-dunklDeriv ν (oddProj f)) by
        simpa using congrArg (dunklDeriv ν) (dunklDeriv_smul ν (-1 : ℂ) (oddProj f)),
      show dunklDeriv ν (-dunklDeriv ν (oddProj f)) = -dunklDeriv ν (dunklDeriv ν (oddProj f)) by
        simpa using dunklDeriv_smul ν (-1 : ℂ) (dunklDeriv ν (oddProj f)),
      reflectionOp_apply, Pi.neg_apply] at h
    rw [← h]; ring
  rw [evenProj_apply, oddProj_apply, dunklGenExpr_eq_evenProj_add_oddProj ν hf x,
    dunklGenExpr_eq_evenProj_add_oddProj ν hf (-x), (isEvenFun_def _).mp hev x,
    (isOddFun_def _).mp hod x, Complex.real_smul, Complex.real_smul]
  push_cast; constructor <;> ring

/-- **Quadratic-form parity decomposition (`\eqref{DunklGen+-0}`, `\eqref{Hpm}`)**: for compactly
supported `C^2` functions `φ, ψ`, `-⟨φ, L^{(ν)} ψ⟩` splits orthogonally into its even and odd
sectors on `L^2(dunklMeasure ν)`. -/
theorem integral_dunklMeasure_conj_mul_neg_dunklGenExpr_eq_parity {ν : ℝ} (hν : -1 / 2 < ν)
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hcφ : HasCompactSupport φ) (hcψ : HasCompactSupport ψ) :
    ∫ x, starRingEnd ℂ (φ x) * (-dunklGenExpr ν ψ x) ∂(dunklMeasure ν) =
      ∫ x, starRingEnd ℂ (evenProj φ x) * (-dunklGenExpr ν (evenProj ψ) x) ∂(dunklMeasure ν) +
        ∫ x, starRingEnd ℂ (oddProj φ x) * (-dunklGenExpr ν (oddProj ψ) x) ∂(dunklMeasure ν) := by
  have h1 {u v : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
      (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) :
      ∫ x, starRingEnd ℂ (u x) * (-dunklGenExpr ν v x) ∂(dunklMeasure ν) =
        (1 / 2 : ℂ) *
          ∫ x, starRingEnd ℂ (dunklDeriv ν u x) * dunklDeriv ν v x ∂(dunklMeasure ν) := by
    have hrew : (fun x ↦ starRingEnd ℂ (u x) * (-dunklGenExpr ν v x)) =
        fun x ↦ (-1 / 2 : ℂ) * (starRingEnd ℂ (u x) * dunklDeriv ν (dunklDeriv ν v) x) :=
      funext fun x ↦ by simp only [dunklGenExpr_apply]; ring
    rw [hrew, integral_const_mul, integral_dunklMeasure_conj_mul_dunklDeriv hν
      (hu.of_le one_le_two) (contDiff_one_dunklDeriv ν hv) hcu (hasCompactSupport_dunklDeriv ν hcv)]
    ring
  have he_φ := contDiff_evenProj hφ; have ho_φ := contDiff_oddProj hφ
  have he_ψ := contDiff_evenProj hψ; have ho_ψ := contDiff_oddProj hψ
  rw [h1 hφ hψ hcφ hcψ,
    h1 he_φ he_ψ (hasCompactSupport_evenProj hcφ) (hasCompactSupport_evenProj hcψ),
    h1 ho_φ ho_ψ (hasCompactSupport_oddProj hcφ) (hasCompactSupport_oddProj hcψ)]
  have hsplit_φ : dunklDeriv ν φ = dunklDeriv ν (evenProj φ) + dunklDeriv ν (oddProj φ) := by
    ext x; conv_lhs => rw [← evenProj_add_oddProj φ]
    exact dunklDeriv_add ν ((he_φ.differentiable (by norm_num)) x)
      ((ho_φ.differentiable (by norm_num)) x)
  have hsplit_ψ : dunklDeriv ν ψ = dunklDeriv ν (evenProj ψ) + dunklDeriv ν (oddProj ψ) := by
    ext x; conv_lhs => rw [← evenProj_add_oddProj ψ]
    exact dunklDeriv_add ν ((he_ψ.differentiable (by norm_num)) x)
      ((ho_ψ.differentiable (by norm_num)) x)
  have := isLocallyFiniteMeasure_dunklMeasure hν
  have hint (a b : ℝ → ℂ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hcb : HasCompactSupport b) :
      Integrable (fun x ↦ starRingEnd ℂ (dunklDeriv ν a x) * dunklDeriv ν b x) (dunklMeasure ν) :=
    ((continuous_star.comp (continuous_dunklDeriv ν (ha.of_le one_le_two))).mul
      (continuous_dunklDeriv ν (hb.of_le one_le_two))).integrable_of_hasCompactSupport
      (hasCompactSupport_dunklDeriv ν hcb).mul_left
  have heo_odd : IsOddFun
      (fun x ↦ starRingEnd ℂ (dunklDeriv ν (evenProj φ) x) * dunklDeriv ν (oddProj ψ) x) :=
    (isOddFun_def _).mpr fun x ↦ by
      rw [(isOddFun_def _).mp (isOddFun_dunklDeriv_of_isEven ν (isEvenFun_evenProj φ)) x,
        (isEvenFun_def _).mp (isEvenFun_dunklDeriv_of_isOdd ν (isOddFun_oddProj ψ)) x, map_neg]
      ring
  have hoe_odd : IsOddFun
      (fun x ↦ starRingEnd ℂ (dunklDeriv ν (oddProj φ) x) * dunklDeriv ν (evenProj ψ) x) :=
    (isOddFun_def _).mpr fun x ↦ by
      rw [(isEvenFun_def _).mp (isEvenFun_dunklDeriv_of_isOdd ν (isOddFun_oddProj φ)) x,
        (isOddFun_def _).mp (isOddFun_dunklDeriv_of_isEven ν (isEvenFun_evenProj ψ)) x]
      ring
  have hee := hint _ _ he_φ he_ψ (hasCompactSupport_evenProj hcψ)
  have heo := hint _ _ he_φ ho_ψ (hasCompactSupport_oddProj hcψ)
  have hoe := hint _ _ ho_φ he_ψ (hasCompactSupport_evenProj hcψ)
  have hoo := hint _ _ ho_φ ho_ψ (hasCompactSupport_oddProj hcψ)
  have hcongr : (fun x ↦ starRingEnd ℂ (dunklDeriv ν φ x) * dunklDeriv ν ψ x) = fun x ↦
      (starRingEnd ℂ (dunklDeriv ν (evenProj φ) x) * dunklDeriv ν (evenProj ψ) x +
        starRingEnd ℂ (dunklDeriv ν (evenProj φ) x) * dunklDeriv ν (oddProj ψ) x) +
      (starRingEnd ℂ (dunklDeriv ν (oddProj φ) x) * dunklDeriv ν (evenProj ψ) x +
        starRingEnd ℂ (dunklDeriv ν (oddProj φ) x) * dunklDeriv ν (oddProj ψ) x) := by
    ext x; simp only [hsplit_φ, hsplit_ψ, Pi.add_apply, map_add]; ring
  have h_add1 : ∫ x, (starRingEnd ℂ (dunklDeriv ν (evenProj φ) x) * dunklDeriv ν (evenProj ψ) x +
        starRingEnd ℂ (dunklDeriv ν (evenProj φ) x) * dunklDeriv ν (oddProj ψ) x) +
      (starRingEnd ℂ (dunklDeriv ν (oddProj φ) x) * dunklDeriv ν (evenProj ψ) x +
        starRingEnd ℂ (dunklDeriv ν (oddProj φ) x) * dunklDeriv ν (oddProj ψ) x)
      ∂(dunklMeasure ν) =
      ∫ x, starRingEnd ℂ (dunklDeriv ν (evenProj φ) x) * dunklDeriv ν (evenProj ψ) x +
        starRingEnd ℂ (dunklDeriv ν (evenProj φ) x) * dunklDeriv ν (oddProj ψ) x
        ∂(dunklMeasure ν) +
      ∫ x, starRingEnd ℂ (dunklDeriv ν (oddProj φ) x) * dunklDeriv ν (evenProj ψ) x +
        starRingEnd ℂ (dunklDeriv ν (oddProj φ) x) * dunklDeriv ν (oddProj ψ) x
        ∂(dunklMeasure ν) := integral_add (hee.add heo) (hoe.add hoo)
  rw [hcongr, h_add1, integral_add hee heo, integral_add hoe hoo,
    integral_dunklMeasure_of_isOddFun ν heo_odd,
    integral_dunklMeasure_of_isOddFun ν hoe_odd, add_zero, zero_add, mul_add]

/-- Step-level parity / Dunkl-to-Bessel Feynman–Kac decomposition (`\eqref{DunklHeatKernel}`,
`\eqref{FKDunkl2}`) for any symmetric potential `V` (`IsEvenFun V`). -/
theorem dunklFKStepKernel_eq_besselFKStepKernel {ν ε : ℝ} (hν : -1 / 2 < ν) (hε : 0 < ε)
    {V : ℝ → ℝ} (hV : IsEvenFun V) (x y : ℝ) :
    dunklFKStepKernel ν ε V x y =
      besselFKStepKernel (ν - 1 / 2) ε V |x| |y| +
        x * y * besselFKStepKernel (ν + 1 / 2) ε V |x| |y| := by
  have hVx : V |x| = V x := (le_or_gt 0 x).elim (fun h ↦ by rw [abs_of_nonneg h])
    (fun h ↦ by rw [abs_of_neg h, (isEvenFun_def _).mp hV x])
  have hVy : V |y| = V y := (le_or_gt 0 y).elim (fun h ↦ by rw [abs_of_nonneg h])
    (fun h ↦ by rw [abs_of_neg h, (isEvenFun_def _).mp hV y])
  rw [dunklFKStepKernel_def, besselFKStepKernel_def, besselFKStepKernel_def, hVx, hVy,
    dunklHeatKernel_eq_besselTransitionDensity hν hε x y]
  ring

private lemma besselTransitionDensity_le_gauss' {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ) (R : ℝ) :
    ∃ K > 0, ∀ z ∈ Set.Icc (-R) R, ∀ y : ℝ,
      besselTransitionDensity α τ z y ≤ K * Real.exp (-y ^ 2 / (4 * τ)) := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := Real.exists_besselI_bounds hα
  let C : ℝ := max (Real.Gamma (α + 1))⁻¹ (2 ^ (α + 1) * c₂)
  have hC : 0 < C := lt_max_of_lt_left (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
  have hF_le (w : ℝ) (hw : 0 ≤ w) :
      (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((w / 2) ^ 2 : ℝ) : ℂ)).re ≤
        C * Real.exp (3 / 2 * w) := by
    rcases hw.eq_or_lt with rfl | hw0
    · rw [show ((0 / 2 : ℝ) ^ 2 : ℝ) = 0 by norm_num, Complex.ofReal_zero,
        Complex.regularizedHGFun_zero_singleton_ofReal_zero_re, mul_zero, Real.exp_zero, mul_one]
      exact le_max_left (Real.Gamma (α + 1))⁻¹ (2 ^ (α + 1) * c₂)
    · have hw2 : 0 < w / 2 := half_pos hw0
      have hF_eq : (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((w / 2) ^ 2 : ℝ) : ℂ)).re =
          (w / 2) ^ (-α) * Real.besselI α w := by
        rw [Real.besselI_eq_rpow_mul, ← mul_assoc, ← Real.rpow_add hw2, neg_add_cancel,
          Real.rpow_zero, one_mul]
      have h1w : (1 + w) ^ (-α - 1 / 2) ≤ 2 * Real.exp (w / 2) := by
        rcases le_or_gt (-α - 1 / 2) 0 with hexp | hexp
        · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hexp).trans
            (by linarith [Real.one_le_exp (by linarith : 0 ≤ w / 2)])
        · have hle1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + w)
            (by linarith : -α - 1 / 2 ≤ 1)
          rw [Real.rpow_one] at hle1; linarith [Real.add_one_le_exp (w / 2)]
      have hpow_c : (w / 2) ^ (-α) * w ^ α = 2 ^ α := by
        rw [Real.div_rpow hw0.le zero_le_two, Real.rpow_neg hw0.le, Real.rpow_neg zero_le_two,
          div_inv_eq_mul, mul_right_comm, inv_mul_cancel₀ (Real.rpow_pos_of_pos hw0 _).ne',
          one_mul]
      rw [hF_eq]
      calc (w / 2) ^ (-α) * Real.besselI α w
          ≤ (w / 2) ^ (-α) * (c₂ * w ^ α * (1 + w) ^ (-α - 1 / 2) * Real.exp w) :=
            mul_le_mul_of_nonneg_left (hbd w hw0).2 (by positivity)
        _ = 2 ^ α * c₂ * (1 + w) ^ (-α - 1 / 2) * Real.exp w := by
            linear_combination c₂ * (1 + w) ^ (-α - 1 / 2) * Real.exp w * hpow_c
        _ ≤ 2 ^ α * c₂ * (2 * Real.exp (w / 2)) * Real.exp w := by gcongr
        _ = (2 ^ (α + 1) * c₂) * Real.exp (3 / 2 * w) := by
            rw [← mul_assoc (2 ^ α * c₂), mul_right_comm (2 ^ α) c₂ 2,
              ← Real.rpow_add_one two_ne_zero, mul_assoc, ← Real.exp_add,
              show w / 2 + w = 3 / 2 * w by ring]
        _ ≤ C * Real.exp (3 / 2 * w) := by gcongr; exact le_max_right _ _
  let K : ℝ := (2 * τ) ^ (-(α + 1)) * C * Real.exp (7 * R ^ 2 / (4 * τ))
  refine ⟨K, by positivity, fun z hz y ↦ ?_⟩
  have hF := hF_le (|z * y| / τ) (by positivity)
  rw [show (|z * y| / τ / 2) ^ 2 = (z * y / (2 * τ)) ^ 2 by rw [div_pow, div_pow, sq_abs]; ring]
    at hF
  have hz_sq : z ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) 2
  have hexp_le : Real.exp (-(z ^ 2 + y ^ 2) / (2 * τ)) * Real.exp (3 / 2 * (|z * y| / τ)) ≤
      Real.exp (7 * R ^ 2 / (4 * τ)) * Real.exp (-y ^ 2 / (4 * τ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (|y| - 3 * |z|) ^ 2 / (4 * τ) := by positivity
    have hz_le : 7 * z ^ 2 / (4 * τ) ≤ 7 * R ^ 2 / (4 * τ) := by gcongr
    have halg : -(z ^ 2 + y ^ 2) / (2 * τ) + 3 / 2 * (|z * y| / τ) =
        7 * z ^ 2 / (4 * τ) + -y ^ 2 / (4 * τ) - (|y| - 3 * |z|) ^ 2 / (4 * τ) := by
      rw [abs_mul]; field_simp [hτ.ne']; nlinarith [sq_abs y, sq_abs z]
    linarith
  rw [besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
  calc _ ≤ (2 * τ) ^ (-(α + 1)) * C *
          (Real.exp (-(z ^ 2 + y ^ 2) / (2 * τ)) * Real.exp (3 / 2 * (|z * y| / τ))) := by
        calc _ ≤ (2 * τ) ^ (-(α + 1)) * Real.exp (-(z ^ 2 + y ^ 2) / (2 * τ)) *
              (C * Real.exp (3 / 2 * (|z * y| / τ))) := by gcongr
          _ = _ := by ring
    _ ≤ (2 * τ) ^ (-(α + 1)) * C *
          (Real.exp (7 * R ^ 2 / (4 * τ)) * Real.exp (-y ^ 2 / (4 * τ))) := by gcongr
    _ = K * Real.exp (-y ^ 2 / (4 * τ)) := by dsimp [K]; ring

private lemma integrable_abs_rpow_mul_exp_dunkl' {ν c : ℝ} (hν : -1 / 2 < ν) (hc : 0 < c)
    (m : ℕ) : Integrable (fun z : ℝ ↦ |z| ^ m * Real.exp (-c * z ^ 2)) (dunklMeasure ν) := by
  rw [integrable_dunklMeasure_iff]
  have hIoi := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := 2 * ν + (m : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hIci : IntegrableOn (fun z : ℝ ↦ |z| ^ (2 * ν + (m : ℝ)) * Real.exp (-c * z ^ 2))
      (Set.Ici 0) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hIoi.congr_fun (fun z (hz : 0 < z) ↦ by rw [abs_of_pos hz]) measurableSet_Ioi
  have hIic : IntegrableOn (fun z : ℝ ↦ |z| ^ (2 * ν + (m : ℝ)) * Real.exp (-c * z ^ 2))
      (Set.Iic 0) volume := by
    have hneg := (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff
      (μ := (volume : Measure ℝ))
      (f := fun z : ℝ ↦ |z| ^ (2 * ν + (m : ℝ)) * Real.exp (-c * z ^ 2)) (s := Set.Iic 0)
    change IntegrableOn _ (Set.Iic 0) (Measure.map Neg.neg volume) ↔ _ at hneg
    rw [Measure.map_neg_eq_self] at hneg
    rw [hneg, show (Homeomorph.neg ℝ : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici 0 by ext z; simp]
    exact hIci.congr_fun (fun z _ ↦ by simp [abs_neg]) measurableSet_Ici
  refine ((by simpa [Set.Iic_union_Ici, integrableOn_univ] using hIic.union hIci :
    Integrable (fun z : ℝ ↦ |z| ^ (2 * ν + (m : ℝ)) * Real.exp (-c * z ^ 2)) volume)).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with z hz0
  rw [smul_eq_mul, ← mul_assoc, Real.rpow_add (abs_pos.mpr hz0), Real.rpow_natCast]

private lemma integrable_dunkl_gauss_mul {ν c₁ c₂ K₁ K₂ : ℝ} (hν : -1 / 2 < ν)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (m₁ m₂ : ℕ) {A B : ℝ → ℝ}
    (hmA : Measurable A) (hmB : Measurable B)
    (hA : ∀ z : ℝ, |A z| ≤ K₁ * |z| ^ m₁ * Real.exp (-c₁ * z ^ 2))
    (hB : ∀ z : ℝ, |B z| ≤ K₂ * |z| ^ m₂ * Real.exp (-c₂ * z ^ 2)) :
    Integrable (fun z ↦ A z * B z) (dunklMeasure ν) := by
  refine ((integrable_abs_rpow_mul_exp_dunkl' hν (add_pos_of_pos_of_nonneg hc₁ hc₂)
    (m₁ + m₂)).const_mul (max K₁ 0 * max K₂ 0)).mono'
    (hmA.mul hmB).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, pow_add]
  have h1 : |A z| ≤ max K₁ 0 * |z| ^ m₁ * Real.exp (-c₁ * z ^ 2) :=
    (hA z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (Real.exp_pos _).le)
  have h2 : |B z| ≤ max K₂ 0 * |z| ^ m₂ * Real.exp (-c₂ * z ^ 2) :=
    (hB z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (Real.exp_pos _).le)
  refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

private lemma integral_dunklMeasure_parity_conv_gauss {ν c₁ c₂ K₁ K₂ K₃ K₄ : ℝ}
    (hν : -1 / 2 < ν) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {A₀ A₁ B₀ B₁ : ℝ → ℝ}
    (hA₀ : IsEvenFun A₀) (hA₁ : IsOddFun A₁) (hB₀ : IsEvenFun B₀) (hB₁ : IsOddFun B₁)
    (hmA₀ : Measurable A₀) (hmA₁ : Measurable A₁) (hmB₀ : Measurable B₀) (hmB₁ : Measurable B₁)
    (hbA₀ : ∀ z, |A₀ z| ≤ K₁ * |z| ^ 0 * Real.exp (-c₁ * z ^ 2))
    (hbA₁ : ∀ z, |A₁ z| ≤ K₂ * |z| ^ 1 * Real.exp (-c₁ * z ^ 2))
    (hbB₀ : ∀ z, |B₀ z| ≤ K₃ * |z| ^ 0 * Real.exp (-c₂ * z ^ 2))
    (hbB₁ : ∀ z, |B₁ z| ≤ K₄ * |z| ^ 1 * Real.exp (-c₂ * z ^ 2)) :
    ∫ z, (A₀ z + A₁ z) * (B₀ z + B₁ z) ∂(dunklMeasure ν) =
      (2 * ∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) * (A₀ z * B₀ z)) +
        (2 * ∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) * (A₁ z * B₁ z)) := by
  have h00 := integrable_dunkl_gauss_mul hν hc₁ hc₂.le 0 0 hmA₀ hmB₀ hbA₀ hbB₀
  have h11 := integrable_dunkl_gauss_mul hν hc₁ hc₂.le 1 1 hmA₁ hmB₁ hbA₁ hbB₁
  have h01 := integrable_dunkl_gauss_mul hν hc₁ hc₂.le 0 1 hmA₀ hmB₁ hbA₀ hbB₁
  have h10 := integrable_dunkl_gauss_mul hν hc₁ hc₂.le 1 0 hmA₁ hmB₀ hbA₁ hbB₀
  have hev00 : IsEvenFun (fun z ↦ A₀ z * B₀ z) :=
    (isEvenFun_def _).mpr fun z ↦ by rw [(isEvenFun_def _).mp hA₀ z, (isEvenFun_def _).mp hB₀ z]
  have hev11 : IsEvenFun (fun z ↦ A₁ z * B₁ z) := (isEvenFun_def _).mpr fun z ↦ by
    rw [(isOddFun_def _).mp hA₁ z, (isOddFun_def _).mp hB₁ z]; ring
  have hodd : IsOddFun (fun z ↦ A₀ z * B₁ z + A₁ z * B₀ z) := (isOddFun_def _).mpr fun z ↦ by
    rw [(isEvenFun_def _).mp hA₀ z, (isOddFun_def _).mp hA₁ z,
      (isEvenFun_def _).mp hB₀ z, (isOddFun_def _).mp hB₁ z]; ring
  have hrew : (fun z ↦ (A₀ z + A₁ z) * (B₀ z + B₁ z)) =
      fun z ↦ (A₀ z * B₀ z + A₁ z * B₁ z) + (A₀ z * B₁ z + A₁ z * B₀ z) :=
    funext fun _ ↦ by ring
  have h_add1 : ∫ z, (A₀ z * B₀ z + A₁ z * B₁ z) + (A₀ z * B₁ z + A₁ z * B₀ z)
      ∂(dunklMeasure ν) =
      ∫ z, A₀ z * B₀ z + A₁ z * B₁ z ∂(dunklMeasure ν) +
        ∫ z, A₀ z * B₁ z + A₁ z * B₀ z ∂(dunklMeasure ν) :=
    integral_add (h00.add h11) (h01.add h10)
  rw [hrew, h_add1, integral_dunklMeasure_of_isOddFun ν hodd, add_zero, integral_add h00 h11,
    integral_dunklMeasure_of_isEvenFun ν hev00, integral_dunklMeasure_of_isEvenFun ν hev11,
    integral_besselMeasure1D_eq_setIntegral, integral_besselMeasure1D_eq_setIntegral]
  simp only [smul_eq_mul]

private lemma integral_dunklMeasure_split_parity {ν : ℝ} (_hν : -1 / 2 < ν)
    {K₀ K₁ g : ℝ → ℝ} (hK₀ : IsEvenFun K₀) (hK₁ : IsOddFun K₁)
    (hi0 : Integrable (fun x ↦ K₀ x * g x) (dunklMeasure ν))
    (hi1 : Integrable (fun x ↦ K₁ x * g x) (dunklMeasure ν)) :
    (IsEvenFun g → ∫ x, (K₀ x + K₁ x) * g x ∂(dunklMeasure ν) =
        2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ν) * (K₀ x * g x)) ∧
      (IsOddFun g → ∫ x, (K₀ x + K₁ x) * g x ∂(dunklMeasure ν) =
        2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ν) * (K₁ x * g x)) := by
  have hrew : (fun x ↦ (K₀ x + K₁ x) * g x) = fun x ↦ K₀ x * g x + K₁ x * g x :=
    funext fun _ ↦ by ring
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hodd_p : IsOddFun (fun x ↦ K₁ x * g x) := (isOddFun_def _).mpr fun x ↦ by
      rw [(isOddFun_def _).mp hK₁ x, (isEvenFun_def _).mp hg x]; ring
    rw [hrew, integral_add hi0 hi1, integral_dunklMeasure_of_isOddFun ν hodd_p, add_zero,
      integral_dunklMeasure_of_isEvenFun ν ((isEvenFun_def _).mpr fun x ↦ by
        rw [(isEvenFun_def _).mp hK₀ x, (isEvenFun_def _).mp hg x]),
      integral_besselMeasure1D_eq_setIntegral]
    simp only [smul_eq_mul]
  · have hodd_p : IsOddFun (fun x ↦ K₀ x * g x) := (isOddFun_def _).mpr fun x ↦ by
      rw [(isEvenFun_def _).mp hK₀ x, (isOddFun_def _).mp hg x]; ring
    rw [hrew, integral_add hi0 hi1, integral_dunklMeasure_of_isOddFun ν hodd_p, zero_add,
      integral_dunklMeasure_of_isEvenFun ν ((isEvenFun_def _).mpr fun x ↦ by
        rw [(isOddFun_def _).mp hK₁ x, (isOddFun_def _).mp hg x]; ring),
      integral_besselMeasure1D_eq_setIntegral]
    simp only [smul_eq_mul]

/-- **Dunkl-to-Bessel `n`-step Feynman–Kac kernel reduction (`\eqref{DunklHeatKernel}`,
`\eqref{FKDunkl2}`)**: for ALL `-1 / 2 < ν`, `0 < ε`, `1 ≤ n`, measurable bounded-below symmetric
potential `V`, and ALL `x, y : ℝ`,
`dunklFKIterKernel ν ε V n x y = besselFKIterKernel (ν - 1/2) ε V n |x| |y| + x * y *
besselFKIterKernel (ν + 1/2) ε V n |x| |y|`. -/
theorem dunklFKIterKernel_eq_besselFKIterKernel {ν ε : ℝ} (hν : -1 / 2 < ν) (hε : 0 < ε)
    {V : ℝ → ℝ} (hV_ev : IsEvenFun V) (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ x y : ℝ,
      dunklFKIterKernel ν ε V n x y =
        besselFKIterKernel (ν - 1 / 2) ε V n |x| |y| +
          x * y * besselFKIterKernel (ν + 1 / 2) ε V n |x| |y|
  | 0, hn, _, _ => absurd hn (by decide)
  | 1, _, x, y => by
      rw [dunklFKIterKernel_one, besselFKIterKernel_one, besselFKIterKernel_one]
      exact dunklFKStepKernel_eq_besselFKStepKernel hν hε hV_ev x y
  | n + 2, _, x, y => by
      obtain ⟨C, hC⟩ := hV_lb
      have hα₁ : -1 < ν - 1 / 2 := by linarith
      have hα₂ : -1 < ν + 1 / 2 := by linarith
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ n.zero_le
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ε := mul_pos (Nat.cast_pos.mpr n.succ_pos) hε
      have ih := dunklFKIterKernel_eq_besselFKIterKernel hν hε hV_ev hV_meas ⟨C, hC⟩ hn1
      rw [dunklFKIterKernel_succ ν ε V hn1 x y]
      let A₀ : ℝ → ℝ := fun z ↦ besselFKStepKernel (ν - 1 / 2) ε V |x| |z|
      let A₁ : ℝ → ℝ := fun z ↦ x * z * besselFKStepKernel (ν + 1 / 2) ε V |x| |z|
      let B₀ : ℝ → ℝ := fun z ↦ besselFKIterKernel (ν - 1 / 2) ε V (n + 1) |z| |y|
      let B₁ : ℝ → ℝ := fun z ↦ z * y * besselFKIterKernel (ν + 1 / 2) ε V (n + 1) |z| |y|
      obtain ⟨K₁, _, hK₁⟩ := besselTransitionDensity_le_gauss' hα₁ hε |x|
      obtain ⟨K₂, _, hK₂⟩ := besselTransitionDensity_le_gauss' hα₂ hε |x|
      obtain ⟨K₃, _, hK₃⟩ := besselTransitionDensity_le_gauss' hα₁ hn1_pos |y|
      obtain ⟨K₄, _, hK₄⟩ := besselTransitionDensity_le_gauss' hα₂ hn1_pos |y|
      have hA₀_bd (z : ℝ) : |A₀ z| ≤ (Real.exp (-ε * C) * K₁) * |z| ^ 0 *
          Real.exp (-(4 * ε)⁻¹ * z ^ 2) := by
        rw [abs_of_nonneg (besselFKStepKernel_nonneg hα₁ ε V |x| |z|), pow_zero, mul_one]
        have hk := hK₁ |x| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |z|; rw [sq_abs] at hk
        exact (besselFKStepKernel_le hα₁ hε.le hC |x| |z|).trans
          ((mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans_eq (by ring_nf))
      have hA₁_bd (z : ℝ) : |A₁ z| ≤ (|x| * Real.exp (-ε * C) * K₂) * |z| ^ 1 *
          Real.exp (-(4 * ε)⁻¹ * z ^ 2) := by
        dsimp only [A₁]; rw [abs_mul, abs_mul,
          abs_of_nonneg (besselFKStepKernel_nonneg hα₂ ε V |x| |z|), pow_one]
        have hk := hK₂ |x| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |z|; rw [sq_abs] at hk
        exact (mul_le_mul_of_nonneg_left ((besselFKStepKernel_le hα₂ hε.le hC |x| |z|).trans
          (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)) (by positivity)).trans_eq
          (by ring_nf)
      have hB₀_bd (z : ℝ) : |B₀ z| ≤ (Real.exp (-((n + 1 : ℕ) : ℝ) * ε * C) * K₃) * |z| ^ 0 *
          Real.exp (-(4 * (((n + 1 : ℕ) : ℝ) * ε))⁻¹ * z ^ 2) := by
        rw [abs_of_nonneg (besselFKIterKernel_nonneg hα₁ ε V (n + 1) |z| |y|), pow_zero, mul_one]
        have hk := hK₃ |y| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |z|
        rw [besselTransitionDensity_comm, sq_abs] at hk
        exact (besselFKIterKernel_le hα₁ hε hV_meas hC hn1 |z| |y|).trans
          ((mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans_eq (by ring_nf))
      have hB₁_bd (z : ℝ) : |B₁ z| ≤ (|y| * Real.exp (-((n + 1 : ℕ) : ℝ) * ε * C) * K₄) * |z| ^ 1 *
          Real.exp (-(4 * (((n + 1 : ℕ) : ℝ) * ε))⁻¹ * z ^ 2) := by
        dsimp only [B₁]; rw [abs_mul, abs_mul,
          abs_of_nonneg (besselFKIterKernel_nonneg hα₂ ε V (n + 1) |z| |y|), pow_one]
        have hk := hK₄ |y| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |z|
        rw [besselTransitionDensity_comm, sq_abs] at hk
        exact (mul_le_mul_of_nonneg_left
          ((besselFKIterKernel_le hα₂ hε hV_meas hC hn1 |z| |y|).trans
          (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)) (by positivity)).trans_eq
          (by ring_nf)
      have hmA₀ : Measurable A₀ := by
        rw [show A₀ = fun z ↦ besselFKIterKernel (ν - 1 / 2) ε V 1 |x| |z| from
          funext fun z ↦ (besselFKIterKernel_one _ _ _ _ _).symm]
        exact (measurable_besselFKIterKernel hα₁ hε hV_meas 1).comp
          (measurable_const.prodMk continuous_abs.measurable)
      have hmA₁ : Measurable A₁ := by
        rw [show A₁ = fun z ↦ x * z * besselFKIterKernel (ν + 1 / 2) ε V 1 |x| |z| from
          funext fun z ↦ by rw [besselFKIterKernel_one]]
        exact (measurable_const.mul measurable_id).mul
          ((measurable_besselFKIterKernel hα₂ hε hV_meas 1).comp
            (measurable_const.prodMk continuous_abs.measurable))
      have hmB₀ : Measurable B₀ := (measurable_besselFKIterKernel hα₁ hε hV_meas (n + 1)).comp
        (continuous_abs.measurable.prodMk measurable_const)
      have hmB₁ : Measurable B₁ := (measurable_id.mul measurable_const).mul
        ((measurable_besselFKIterKernel hα₂ hε hV_meas (n + 1)).comp
          (continuous_abs.measurable.prodMk measurable_const))
      have hcongr : (fun z ↦ dunklFKStepKernel ν ε V x z * dunklFKIterKernel ν ε V (n + 1) z y) =
          fun z ↦ (A₀ z + A₁ z) * (B₀ z + B₁ z) := funext fun z ↦ by
        rw [dunklFKStepKernel_eq_besselFKStepKernel hν hε hV_ev x z, ih z y]
      rw [hcongr, integral_dunklMeasure_parity_conv_gauss hν (by positivity) (by positivity)
        ((isEvenFun_def _).mpr fun z ↦ by simp [A₀])
        ((isOddFun_def _).mpr fun z ↦ by simp [A₁])
        ((isEvenFun_def _).mpr fun z ↦ by simp [B₀])
        ((isOddFun_def _).mpr fun z ↦ by simp [B₁])
        hmA₀ hmA₁ hmB₀ hmB₁ hA₀_bd hA₁_bd hB₀_bd hB₁_bd]
      congr 1
      · rw [besselFKIterKernel_succ (ν - 1 / 2) ε V hn1 |x| |y|,
          integral_besselSpeedMeasure_eq_setIntegral, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          simp only [A₀, B₀, abs_of_pos hz, smul_eq_mul]
          rw [show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]; ring
      · rw [besselFKIterKernel_succ (ν + 1 / 2) ε V hn1 |x| |y|,
          integral_besselSpeedMeasure_eq_setIntegral, ← integral_const_mul, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          have hpow : z ^ (2 * (ν + 1 / 2) + 1) = z ^ (2 * ν) * z ^ 2 := by
            rw [show 2 * (ν + 1 / 2) + 1 = 2 * ν + 2 by ring, Real.rpow_add hz, Real.rpow_two]
          simp only [A₁, B₁, abs_of_pos hz, smul_eq_mul, hpow]; ring

/-- **`N`-slice Dunkl-to-Bessel Feynman–Kac decomposition (`\eqref{FKDunkl2}`)**:
`dunklFKKernelN ν τ V N x y = besselFKKernelN (ν - 1/2) τ V N |x| |y| + x * y *
besselFKKernelN (ν + 1/2) τ V N |x| |y|` for `-1 / 2 < ν`, `0 < τ`, `1 ≤ N`, symmetric `V`. -/
theorem dunklFKKernelN_eq_besselFKKernelN {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ)
    {V : ℝ → ℝ} (hV_ev : IsEvenFun V) (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    dunklFKKernelN ν τ V N x y =
      besselFKKernelN (ν - 1 / 2) τ V N |x| |y| +
        x * y * besselFKKernelN (ν + 1 / 2) τ V N |x| |y| := by
  rw [dunklFKKernelN_def, besselFKKernelN_def, besselFKKernelN_def]
  exact dunklFKIterKernel_eq_besselFKIterKernel hν
    (div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)))
    hV_ev hV_meas hV_lb hN x y

/-- Even/odd parity decomposition of `dunklFKKernelN` (`\eqref{DunklHeatKernel}`). -/
theorem evenProj_oddProj_dunklFKKernelN {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ)
    {V : ℝ → ℝ} (hV_ev : IsEvenFun V) (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    evenProj (fun z ↦ dunklFKKernelN ν τ V N z y) x =
        besselFKKernelN (ν - 1 / 2) τ V N |x| |y| ∧
      oddProj (fun z ↦ dunklFKKernelN ν τ V N z y) x =
        x * y * besselFKKernelN (ν + 1 / 2) τ V N |x| |y| := by
  have hx := dunklFKKernelN_eq_besselFKKernelN hν hτ hV_ev hV_meas hV_lb hN x y
  have hnx := dunklFKKernelN_eq_besselFKKernelN hν hτ hV_ev hV_meas hV_lb hN (-x) y
  rw [abs_neg] at hnx
  simp only [evenProj_apply, oddProj_apply, hx, hnx, smul_eq_mul]; constructor <;> ring

private lemma integrable_dunklFKKernelN_mul_bdd {ν τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 < τ)
    {V f : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    (hf_meas : Measurable f) {M : ℝ} (hf_bd : ∀ z, |f z| ≤ M) {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    Integrable (fun x ↦ dunklFKKernelN ν τ V N x y * f x) (dunklMeasure ν) := by
  obtain ⟨C, hC⟩ := hV_lb; have hν' : -1 / 2 < ν := by linarith
  have hε := div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
  have hm : Measurable (fun x ↦ dunklFKKernelN ν τ V N x y) := by
    rw [show (fun x ↦ dunklFKKernelN ν τ V N x y) = fun x ↦ dunklFKIterKernel ν (τ / N) V N x y
      from funext fun x ↦ dunklFKKernelN_def _ _ _ _ _ _]
    exact (measurable_dunklFKIterKernel hν' hε hV_meas N).comp
      (measurable_id.prodMk measurable_const)
  refine ((integrable_dunklHeatKernel hν' τ y).const_mul (Real.exp (-τ * C) * M)).mono'
    (hm.mul hf_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by rw [dunklFKKernelN_def]; exact dunklFKIterKernel_nonneg hν (τ / N) V N x y)]
  have hle := dunklFKKernelN_le hν hτ hV_meas hC hN x y
  rw [dunklHeatKernel_comm ν τ x y] at hle
  exact (mul_le_mul hle (hf_bd x) (abs_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (dunklHeatKernel_nonneg hν τ y x))).trans_eq (by ring)

private lemma integrable_besselFKKernelN_even_mul {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ)
    {V g : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ z, |g z| ≤ M) {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    Integrable (fun x ↦ besselFKKernelN (ν - 1 / 2) τ V N |x| |y| * g x) (dunklMeasure ν) := by
  obtain ⟨C, hC⟩ := hV_lb; have hα₁ : -1 < ν - 1 / 2 := by linarith
  have hε := div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
  obtain ⟨K, _, hK⟩ := besselTransitionDensity_le_gauss' hα₁ hτ |y|
  have hm : Measurable (fun x ↦ besselFKKernelN (ν - 1 / 2) τ V N |x| |y| * g x) := by
    rw [show (fun x ↦ besselFKKernelN (ν - 1 / 2) τ V N |x| |y| * g x) =
      fun x ↦ besselFKIterKernel (ν - 1 / 2) (τ / N) V N |x| |y| * g x from
      funext fun x ↦ by rw [besselFKKernelN_def]]
    exact ((measurable_besselFKIterKernel hα₁ hε hV_meas N).comp
      (continuous_abs.measurable.prodMk measurable_const)).mul hg_meas
  refine ((integrable_abs_rpow_mul_exp_dunkl' hν (by positivity : 0 < (4 * τ)⁻¹) 0).const_mul
    (Real.exp (-τ * C) * K * M)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by
    rw [besselFKKernelN_def]; exact besselFKIterKernel_nonneg hα₁ (τ / N) V N |x| |y|),
    pow_zero, one_mul]
  have hk := hK |y| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |x|
  rw [besselTransitionDensity_comm, sq_abs] at hk
  refine (mul_le_mul ((besselFKKernelN_le hα₁ hτ hV_meas hC hN |x| |y|).trans
    (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)) (hg_bd x) (abs_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith : 0 ≤
      K) (Real.exp_pos _).le))).trans_eq
    ?_
  ring_nf

/-- **Dunkl-to-Bessel expectation reduction for general observables (`\eqref{FKDunkl2}`)**:
for `0 ≤ ν`, `0 < τ`, `1 ≤ N`, symmetric bounded-below `V`, and bounded measurable `f` with
`|oddProj f z| ≤ M₁ |z|`, the `N`-step Dunkl expectation decomposes into the `(ν - 1/2)` and
`(ν + 1/2)` Bessel Feynman–Kac expectations started at `|y|`. -/
theorem dunklFKExpectationN_eq_besselFKExpectationN_split (ν : ℝ) (hν : 0 ≤ ν) {τ : ℝ}
    (hτ : 0 < τ) {V f : ℝ → ℝ} (hV_ev : IsEvenFun V) (hV_meas : Measurable V)
    (hV_lb : ∃ C, ∀ z, C ≤ V z) (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ z, |f z| ≤ M)
    (hodd_lip : ∃ M₁, ∀ z, |oddProj f z| ≤ M₁ * |z|) {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    dunklFKExpectationN ν hν τ V f N y =
      besselFKExpectationN (ν - 1 / 2) (by linarith) τ V (evenProj f) N |y| +
        y * besselFKExpectationN (ν + 1 / 2) (by linarith) τ V (fun z ↦ oddProj f z / z) N |y| := by
  have hν' : -1 / 2 < ν := by linarith
  have hα₁ : -1 < ν - 1 / 2 := by linarith
  have hα₂ : -1 < ν + 1 / 2 := by linarith
  obtain ⟨M, hM⟩ := hf_bd; obtain ⟨M₁, hM₁⟩ := hodd_lip
  let f₀ := evenProj f; let f₁ : ℝ → ℝ := fun z ↦ oddProj f z / z
  have hf₀_meas : Measurable f₀ := by
    rw [show f₀ = fun x ↦ (1 / 2 : ℝ) * (f x + f (-x)) from funext fun x ↦ by simp [f₀]]
    exact (hf_meas.add (hf_meas.comp measurable_neg)).const_mul _
  have hf_odd_meas : Measurable (oddProj f) := by
    rw [show oddProj f = fun x ↦ (1 / 2 : ℝ) * (f x - f (-x)) from funext fun x ↦ by simp]
    exact (hf_meas.sub (hf_meas.comp measurable_neg)).const_mul _
  have hf₁_meas : Measurable f₁ := hf_odd_meas.div measurable_id
  have hf₀_bd (z : ℝ) : |f₀ z| ≤ M := by
    rw [show f₀ z = (1 / 2 : ℝ) * (f z + f (-z)) by simp [f₀], abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [(abs_add_le _ _).trans (add_le_add (hM z) (hM (-z)))]
  have hf_odd_bd (z : ℝ) : |oddProj f z| ≤ M := by
    rw [oddProj_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [(abs_sub _ _).trans (add_le_add (hM z) (hM (-z)))]
  have hM₁_nn : 0 ≤ M₁ := by
    have h := hM₁ 1; simp only [abs_one, mul_one] at h; linarith [abs_nonneg (oddProj f 1)]
  have hf₁_bd (z : ℝ) : |f₁ z| ≤ M₁ := by
    by_cases hz : z = 0
    · subst hz; simp [f₁, hM₁_nn]
    · dsimp [f₁]; rw [abs_div, div_le_iff₀ (abs_pos.mpr hz)]; exact hM₁ z
  have hsplit (g : ℝ → ℝ) (hg_meas : Measurable g) (hg_bd : ∀ z, |g z| ≤ M) :
      Integrable (fun x ↦ besselFKKernelN (ν - 1 / 2) τ V N |x| |y| * g x) (dunklMeasure ν) ∧
        Integrable (fun x ↦ x * y * besselFKKernelN (ν + 1 / 2) τ V N |x| |y| * g x)
          (dunklMeasure ν) := by
    have hi0 := integrable_besselFKKernelN_even_mul hν' hτ hV_meas hV_lb hg_meas hg_bd hN y
    refine ⟨hi0, ((integrable_dunklFKKernelN_mul_bdd hν hτ hV_meas hV_lb hg_meas hg_bd hN y).sub
      hi0).congr (ae_of_all _ fun x ↦ ?_)⟩
    rw [Pi.sub_apply, dunklFKKernelN_eq_besselFKKernelN hν' hτ hV_ev hV_meas hV_lb hN x y]; ring
  obtain ⟨hi0e, hi1e⟩ := hsplit f₀ hf₀_meas hf₀_bd
  obtain ⟨hi0o, hi1o⟩ := hsplit (oddProj f) hf_odd_meas hf_odd_bd
  have hk_eq (x : ℝ) : dunklFKKernelN ν τ V N x y * f x =
      (besselFKKernelN (ν - 1 / 2) τ V N |x| |y| +
        x * y * besselFKKernelN (ν + 1 / 2) τ V N |x| |y|) * f₀ x +
      (besselFKKernelN (ν - 1 / 2) τ V N |x| |y| +
        x * y * besselFKKernelN (ν + 1 / 2) τ V N |x| |y|) * oddProj f x := by
    have hs := congrFun (evenProj_add_oddProj f) x
    rw [dunklFKKernelN_eq_besselFKKernelN hν' hτ hV_ev hV_meas hV_lb hN x y, ← mul_add]
    congr 1; exact hs.symm
  rw [dunklFKExpectationN_eq_integral ν hν hτ hV_meas hV_lb hf_meas ⟨M, hM⟩ hN y,
    besselFKExpectationN_eq_integral (ν - 1 / 2) hα₁ hτ hV_meas hV_lb hf₀_meas ⟨M, hf₀_bd⟩ hN |y|,
    besselFKExpectationN_eq_integral (ν + 1 / 2) hα₂ hτ hV_meas hV_lb hf₁_meas ⟨M₁, hf₁_bd⟩ hN |y|,
    funext hk_eq, integral_add ((hi0e.add hi1e).congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.add_apply]; ring))
      ((hi0o.add hi1o).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)),
    (integral_dunklMeasure_split_parity hν' ((isEvenFun_def _).mpr fun x ↦ by simp)
      ((isOddFun_def _).mpr fun x ↦ by simp) hi0e hi1e).1 (isEvenFun_evenProj f),
    (integral_dunklMeasure_split_parity hν' ((isEvenFun_def _).mpr fun x ↦ by simp)
      ((isOddFun_def _).mpr fun x ↦ by simp) hi0o hi1o).2 (isOddFun_oddProj f),
    integral_besselSpeedMeasure_eq_setIntegral, integral_besselSpeedMeasure_eq_setIntegral,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [smul_eq_mul, abs_of_pos hx, show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]; ring
  · exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      have hpow : x ^ (2 * (ν + 1 / 2) + 1) = x ^ (2 * ν) * x ^ 2 := by
        rw [show 2 * (ν + 1 / 2) + 1 = 2 * ν + 2 by ring, Real.rpow_add hx, Real.rpow_two]
      rw [smul_eq_mul, abs_of_pos hx, hpow]; dsimp only [f₁]; field_simp [hx.ne']

/-- **Dunkl-to-Bessel expectation reduction for even observables (`\eqref{FKDunkl2}`)**:
for `0 ≤ ν`, `0 < τ`, `1 ≤ N`, symmetric bounded-below `V`, and bounded measurable even `f`,
the `N`-step Dunkl expectation equals the `(ν - 1/2)` Bessel expectation started at `|y|`. -/
theorem dunklFKExpectationN_of_isEvenFun (ν : ℝ) (hν : 0 ≤ ν) {τ : ℝ} (hτ : 0 < τ)
    {V f : ℝ → ℝ} (hV_ev : IsEvenFun V) (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    (hf_ev : IsEvenFun f) (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ z, |f z| ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    dunklFKExpectationN ν hν τ V f N y =
      besselFKExpectationN (ν - 1 / 2) (by linarith) τ V f N |y| := by
  have hev : evenProj f = f := by
    ext x; simp [evenProj_apply, (isEvenFun_def _).mp hf_ev x]; ring
  have hodd : ∀ z, oddProj f z = 0 := fun z ↦ by
    simp only [oddProj_apply, (isEvenFun_def _).mp hf_ev z, sub_self, smul_zero]
  have hf1 : (fun z ↦ oddProj f z / z) = fun _ ↦ 0 := funext fun z ↦ by rw [hodd z, zero_div]
  have hsplit := dunklFKExpectationN_eq_besselFKExpectationN_split ν hν hτ hV_ev hV_meas hV_lb
    hf_meas hf_bd ⟨0, fun z ↦ by rw [hodd z, abs_zero, zero_mul]⟩ hN y
  have hzero : besselFKExpectationN (ν + 1 / 2) (by linarith) τ V (fun z ↦ oddProj f z / z) N |y| =
      0 := by
    rw [hf1, besselFKExpectationN_eq_integral (ν + 1 / 2) (by linarith) hτ hV_meas hV_lb
      measurable_const ⟨0, fun _ ↦ by norm_num⟩ hN |y|]
    simp
  rw [hsplit, hev, hzero, mul_zero, add_zero]


end Papers.arxiv_2312_12895

end
