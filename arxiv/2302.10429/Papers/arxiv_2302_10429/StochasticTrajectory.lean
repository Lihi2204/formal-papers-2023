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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2302_10429.Algorithm

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Sample-Path FedSpeed Trajectories, Round Filtration, and `L^2(μ)` Regularity

Sample-path liftings of FedSpeed iterates, round-shifted filtrations, bounded-variance stochastic
gradient assumptions, and adaptedness and `L^2(μ)`
integrability from `arXiv:2302.10429v2` (`text/convergence_analysis.tex` and `text/appendix.tex`).
Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `stochQuasiGrad`, `stochGlobal`, `stochProxControl`, `stochLocal`, `stochExtraPoint`,
  `stochUSeq`, `stochZSeq`, `stochRoundQuasiAvg`, `stochGlobal_zero`, `stochProxControl_zero`,
  `stochLocal_zero`, `stochUSeq_zero`, `stochUSeq_succ`, `stochZSeq_zero`, `stochZSeq_succ`:
  sample-path liftings of FedSpeed sequences and one-step definitions.
* `roundFiltration`, `HasBoundedStochasticGrad`, `hasBoundedStochasticGrad_def`: round-shifted
  filtration and stochastic gradient unbiasedness / bounded-variance assumption.
* `IsSmoothClientFamily.stronglyMeasurable_gradient_comp`,
  `IsSmoothClientFamily.memLp_gradient_comp`, `IsSmoothClientFamily.integrable_finiteSumObj_comp`,
  `stronglyMeasurable_stochGlobal`, `memLp_stochGlobal`, `stronglyMeasurable_stochLocal`,
  `memLp_stochLocal`, `stronglyMeasurable_stochZSeq`, `memLp_stochZSeq`: adaptedness and `L^2(μ)`
  integrability across rounds and local steps.

## Source correspondence
* Assumption 4.2 (`text/convergence_analysis.tex:8-10`):
  `roundFiltration`, `HasBoundedStochasticGrad`.
-/

public section
namespace Papers.arxiv_2302_10429
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Sample-path liftings of FedSpeed sequences -/
section SamplePaths
variable {Ω : Type*} {d m : ℕ} (η_l lam α ρ : ℝ) (K : ℕ) (x0 : EuclideanSpace ℝ (Fin d))
  (g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d))
local notation "sG1" => fun ω s j l ↦ g1 s j l ω
local notation "sG2" => fun ω s j l ↦ g2 s j l ω
local notation "γWt" => proxWeight η_l lam K
local notation "γSum" => proxWeightSum η_l lam K
/-- Sample-path perturbed local quasi-gradient `g̃_{i,k}^t(ω)`. -/
@[expose] noncomputable def stochQuasiGrad (t : ℕ) (i : Fin m) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) := quasiGrad α (sG1 ω) (sG2 ω) t i k
theorem stochQuasiGrad_def (t : ℕ) (i : Fin m) (k : ℕ) :
    stochQuasiGrad α g1 g2 t i k = fun ω ↦ quasiGrad α (sG1 ω) (sG2 ω) t i k := rfl
@[simp, grind =] theorem stochQuasiGrad_apply (t : ℕ) (i : Fin m) (k : ℕ) (ω : Ω) :
    stochQuasiGrad α g1 g2 t i k ω = quasiGrad α (sG1 ω) (sG2 ω) t i k := rfl
/-- Sample-path global server iterate `x^t(ω)` under full-participation FedSpeed. -/
@[expose] noncomputable def stochGlobal (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  fedSpeedGlobal η_l lam α K x0 (sG1 ω) (sG2 ω) t
theorem stochGlobal_def (t : ℕ) : stochGlobal η_l lam α K x0 g1 g2 t = fun ω ↦
    fedSpeedGlobal η_l lam α K x0 (sG1 ω) (sG2 ω) t := rfl
@[simp, grind =] theorem stochGlobal_apply (t : ℕ) (ω : Ω) :
    stochGlobal η_l lam α K x0 g1 g2 t ω = fedSpeedGlobal η_l lam α K x0 (sG1 ω) (sG2 ω) t := rfl
/-- Sample-path local prox-correction `ĝ_i^{t-1}(ω)` at round `t`. -/
@[expose] noncomputable def stochProxControl (t : ℕ) (i : Fin m) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) := fedSpeedProxControl η_l lam α K x0 (sG1 ω) (sG2 ω) t i
theorem stochProxControl_def (t : ℕ) (i : Fin m) : stochProxControl η_l lam α K x0 g1 g2 t i =
    fun ω ↦ fedSpeedProxControl η_l lam α K x0 (sG1 ω) (sG2 ω) t i := rfl
@[simp, grind =] theorem stochProxControl_apply (t : ℕ) (i : Fin m) (ω : Ω) :
    stochProxControl η_l lam α K x0 g1 g2 t i ω =
      fedSpeedProxControl η_l lam α K x0 (sG1 ω) (sG2 ω) t i := rfl
/-- Sample-path local client iterate `x_{i,k}^t(ω)` at round `t`, client `i`, step `k`. -/
@[expose] noncomputable def stochLocal (t : ℕ) (i : Fin m) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) := fedSpeedLocal η_l lam α K x0 (sG1 ω) (sG2 ω) t i k
theorem stochLocal_def (t : ℕ) (i : Fin m) (k : ℕ) : stochLocal η_l lam α K x0 g1 g2 t i k =
    fun ω ↦ fedSpeedLocal η_l lam α K x0 (sG1 ω) (sG2 ω) t i k := rfl
@[simp, grind =] theorem stochLocal_apply (t : ℕ) (i : Fin m) (k : ℕ) (ω : Ω) :
    stochLocal η_l lam α K x0 g1 g2 t i k ω =
      fedSpeedLocal η_l lam α K x0 (sG1 ω) (sG2 ω) t i k := rfl
/-- Sample-path extra-gradient ascent point `x̆_{i,k}^t(ω) = x_{i,k}^t(ω) + ρ g_{i,k,1}^t(ω)`. -/
@[expose] noncomputable def stochExtraPoint (t : ℕ) (i : Fin m) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) := fedSpeedExtraPoint η_l lam α ρ K x0 (sG1 ω) (sG2 ω) t i k
theorem stochExtraPoint_def (t : ℕ) (i : Fin m) (k : ℕ) :
    stochExtraPoint η_l lam α ρ K x0 g1 g2 t i k = fun ω ↦
      fedSpeedExtraPoint η_l lam α ρ K x0 (sG1 ω) (sG2 ω) t i k := rfl
@[simp, grind =] theorem stochExtraPoint_apply (t : ℕ) (i : Fin m) (k : ℕ) (ω : Ω) :
    stochExtraPoint η_l lam α ρ K x0 g1 g2 t i k ω =
      fedSpeedExtraPoint η_l lam α ρ K x0 (sG1 ω) (sG2 ω) t i k := rfl
/-- Sample-path mean end-of-round local parameter `u^t(ω)`. -/
@[expose] noncomputable def stochUSeq (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  uSeq η_l lam α K x0 (sG1 ω) (sG2 ω) t
theorem stochUSeq_def (t : ℕ) : stochUSeq η_l lam α K x0 g1 g2 t = fun ω ↦
    uSeq η_l lam α K x0 (sG1 ω) (sG2 ω) t := rfl
@[simp, grind =] theorem stochUSeq_apply (t : ℕ) (ω : Ω) :
    stochUSeq η_l lam α K x0 g1 g2 t ω = uSeq η_l lam α K x0 (sG1 ω) (sG2 ω) t := rfl
/-- Sample-path momentum-eliminated auxiliary iterate `z^t(ω)`. -/
@[expose] noncomputable def stochZSeq (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  zSeq η_l lam α K x0 (sG1 ω) (sG2 ω) t
theorem stochZSeq_def (t : ℕ) : stochZSeq η_l lam α K x0 g1 g2 t = fun ω ↦
    zSeq η_l lam α K x0 (sG1 ω) (sG2 ω) t := rfl
@[simp, grind =] theorem stochZSeq_apply (t : ℕ) (ω : Ω) :
    stochZSeq η_l lam α K x0 g1 g2 t ω = zSeq η_l lam α K x0 (sG1 ω) (sG2 ω) t := rfl
/-- Sample-path normalized round quasi-gradient average `m⁻¹ ∑_i ∑_k (γ_k / γ) g̃_{i,k}^t(ω)`. -/
@[expose] noncomputable def stochRoundQuasiAvg (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K, (γWt k / γSum) • stochQuasiGrad α g1 g2 t i k ω
theorem stochRoundQuasiAvg_def (t : ℕ) : stochRoundQuasiAvg η_l lam α K g1 g2 t = fun ω ↦
    (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (γWt k / γSum) • stochQuasiGrad α g1 g2 t i k ω := rfl
@[simp, grind =] theorem stochRoundQuasiAvg_apply (t : ℕ) (ω : Ω) :
    stochRoundQuasiAvg η_l lam α K g1 g2 t ω = (m : ℝ)⁻¹ • ∑ i : Fin m, ∑ k ∈ Finset.range K,
      (γWt k / γSum) • stochQuasiGrad α g1 g2 t i k ω := rfl
local notation "xGlob" => stochGlobal η_l lam α K x0 g1 g2
local notation "gHat" => stochProxControl η_l lam α K x0 g1 g2
local notation "xLoc" => stochLocal η_l lam α K x0 g1 g2
local notation "uIt" => stochUSeq η_l lam α K x0 g1 g2
local notation "zIt" => stochZSeq η_l lam α K x0 g1 g2
theorem stochGlobal_zero : xGlob 0 = fun _ ↦ x0 := rfl
theorem stochGlobal_succ (t : ℕ) : xGlob (t + 1) = fun ω ↦
    (m : ℝ)⁻¹ • ∑ i : Fin m, (xLoc t i K ω - lam • gHat (t + 1) i ω) :=
  funext fun _ ↦ fedSpeedGlobal_succ ..
theorem stochProxControl_zero (i : Fin m) : gHat 0 i = fun _ ↦ 0 := rfl
theorem stochProxControl_succ_raw (t : ℕ) (i : Fin m) : gHat (t + 1) i = fun ω ↦
    gHat t i ω - lam⁻¹ • (xLoc t i K ω - xGlob t ω) :=
  funext fun _ ↦ fedSpeedProxControl_succ_raw ..
/-- Sample-path prox-control recurrence `ĝ_i^t = (1 - γ) ĝ_i^{t-1} + ∑_{k<K} γ_k g̃_{i,k}^t`. -/
theorem stochProxControl_succ_eq (t : ℕ) (i : Fin m) : gHat (t + 1) i = fun ω ↦
    (1 - γSum) • gHat t i ω + ∑ k ∈ Finset.range K, γWt k • stochQuasiGrad α g1 g2 t i k ω :=
  funext fun _ ↦ fedSpeedProxControl_succ_eq ..
theorem stochLocal_zero (t : ℕ) (i : Fin m) : xLoc t i 0 = xGlob t := rfl
theorem stochLocal_succ (t : ℕ) (i : Fin m) (k : ℕ) : xLoc t i (k + 1) = fun ω ↦
    xLoc t i k ω - η_l • (stochQuasiGrad α g1 g2 t i k ω - gHat t i ω +
      lam⁻¹ • (xLoc t i k ω - xGlob t ω)) := rfl
theorem stochUSeq_zero : uIt 0 = fun _ ↦ x0 := rfl
theorem stochUSeq_succ (t : ℕ) : uIt (t + 1) = fun ω ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, xLoc t i K ω := rfl
theorem stochZSeq_zero : zIt 0 = fun _ ↦ x0 := rfl
theorem stochZSeq_succ (t : ℕ) : zIt (t + 1) = fun ω ↦
    uIt (t + 1) ω + ((1 - γSum) / γSum) • (uIt (t + 1) ω - uIt t ω) := rfl
/-- Sample-path `z^t` update identity `z^{t+1}(ω) = z^t(ω) - λ stochRoundQuasiAvg(ω)`. -/
theorem stochZSeq_succ_eq {η_l lam α : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
    {g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hlam : lam ≠ 0)
    (hγ : proxWeightSum η_l lam K ≠ 0) (t : ℕ) (ω : Ω) :
    stochZSeq η_l lam α K x0 g1 g2 (t + 1) ω =
      stochZSeq η_l lam α K x0 g1 g2 t ω - lam • stochRoundQuasiAvg η_l lam α K g1 g2 t ω :=
  zSeq_succ_eq hm hlam hγ t
/-- Sample-path tracking difference `x^t(ω) - z^t(ω)` expressed via `stochProxControl`. -/
theorem stochGlobal_sub_stochZSeq_eq {η_l lam α : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
    {g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hlam : lam ≠ 0)
    (hγ : proxWeightSum η_l lam K ≠ 0) (t : ℕ) (ω : Ω) :
    stochGlobal η_l lam α K x0 g1 g2 t ω - stochZSeq η_l lam α K x0 g1 g2 t ω =
      ((1 - 2 * proxWeightSum η_l lam K) / proxWeightSum η_l lam K * lam) •
        ((m : ℝ)⁻¹ • ∑ i : Fin m, stochProxControl η_l lam α K x0 g1 g2 t i ω) :=
  fedSpeedGlobal_sub_zSeq_eq hm hlam hγ t
end SamplePaths

/-! ### 2. Round-shifted filtration and bounded stochastic gradient assumption -/
section FiltrationAndAssumptions
/-- Round-shifted filtration `n ↦ ℱ (t * K + n)` indexing local steps within round `t`. -/
@[expose] def roundFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (K t : ℕ) : Filtration ℕ mΩ where
  seq n := ℱ (t * K + n); mono' _ _ h := ℱ.mono (Nat.add_le_add_left h _); le' _ := ℱ.le _
@[simp, grind =] theorem roundFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (K t n : ℕ) : roundFiltration ℱ K t n = ℱ (t * K + n) := rfl
section Bounded
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ}
  (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
  (η_l lam α ρ : ℝ) (K : ℕ) (x0 : EuclideanSpace ℝ (Fin d)) (σ_l : ℝ)
  (g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d))
local notation "xLoc" => stochLocal η_l lam α K x0 g1 g2
local notation "xExt" => stochExtraPoint η_l lam α ρ K x0 g1 g2
/-- Conditional unbiasedness and variance bound `σ_l^2`. -/
@[expose] def HasBoundedStochasticGrad : Prop :=
  0 ≤ σ_l ∧ ∀ (t : ℕ) (i : Fin m) (k : ℕ), k < K →
    StronglyMeasurable[ℱ (t * K + k + 1)] (g1 t i k) ∧
    StronglyMeasurable[ℱ (t * K + k + 1)] (g2 t i k) ∧
    MemLp (g1 t i k) 2 μ ∧ MemLp (g2 t i k) 2 μ ∧
    (μ[g1 t i k | ℱ (t * K + k)] =ᵐ[μ] fun ω ↦ gradient (F_loc i) (xLoc t i k ω)) ∧
    (μ[fun ω ↦ ‖g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun _ ↦ σ_l ^ 2) ∧
    (μ[fun ω ↦ g2 t i k ω - gradient (F_loc i) (xExt t i k ω) | ℱ (t * K + k)] =ᵐ[μ] 0) ∧
    (μ[fun ω ↦ ‖g2 t i k ω - gradient (F_loc i) (xExt t i k ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun _ ↦ σ_l ^ 2)
theorem hasBoundedStochasticGrad_def :
    HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2 =
      (0 ≤ σ_l ∧ ∀ (t : ℕ) (i : Fin m) (k : ℕ), k < K →
        StronglyMeasurable[ℱ (t * K + k + 1)] (g1 t i k) ∧
        StronglyMeasurable[ℱ (t * K + k + 1)] (g2 t i k) ∧
        MemLp (g1 t i k) 2 μ ∧ MemLp (g2 t i k) 2 μ ∧
        (μ[g1 t i k | ℱ (t * K + k)] =ᵐ[μ] fun ω ↦ gradient (F_loc i) (xLoc t i k ω)) ∧
        (μ[fun ω ↦ ‖g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
          fun _ ↦ σ_l ^ 2) ∧
        (μ[fun ω ↦ g2 t i k ω - gradient (F_loc i) (xExt t i k ω) | ℱ (t * K + k)] =ᵐ[μ] 0) ∧
        (μ[fun ω ↦ ‖g2 t i k ω - gradient (F_loc i) (xExt t i k ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
          fun _ ↦ σ_l ^ 2)) := rfl
variable {ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2}
local notation "HB" => HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2
@[simp, grind =] theorem hasBoundedStochasticGrad_iff : HB ↔
    0 ≤ σ_l ∧ ∀ (t : ℕ) (i : Fin m) (k : ℕ), k < K →
      StronglyMeasurable[ℱ (t * K + k + 1)] (g1 t i k) ∧
      StronglyMeasurable[ℱ (t * K + k + 1)] (g2 t i k) ∧
      MemLp (g1 t i k) 2 μ ∧ MemLp (g2 t i k) 2 μ ∧
      (μ[g1 t i k | ℱ (t * K + k)] =ᵐ[μ] fun ω ↦ gradient (F_loc i) (xLoc t i k ω)) ∧
      (μ[fun ω ↦ ‖g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
        fun _ ↦ σ_l ^ 2) ∧
      (μ[fun ω ↦ g2 t i k ω - gradient (F_loc i) (xExt t i k ω) | ℱ (t * K + k)] =ᵐ[μ] 0) ∧
      (μ[fun ω ↦ ‖g2 t i k ω - gradient (F_loc i) (xExt t i k ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
        fun _ ↦ σ_l ^ 2) := Iff.rfl
/-- Nonnegativity of `σ_l` under `HasBoundedStochasticGrad`. -/
theorem HasBoundedStochasticGrad.nonneg (h : HB) : 0 ≤ σ_l := h.1
/-- Strong `ℱ (t * K + k + 1)`-measurability of `g1 t i k` for `k < K`. -/
theorem HasBoundedStochasticGrad.stronglyMeasurable_g1 (h : HB) (t : ℕ) (i : Fin m) {k : ℕ}
    (hk : k < K) : StronglyMeasurable[ℱ (t * K + k + 1)] (g1 t i k) := (h.2 t i k hk).1
/-- Strong `ℱ (t * K + k + 1)`-measurability of `g2 t i k` for `k < K`. -/
theorem HasBoundedStochasticGrad.stronglyMeasurable_g2 (h : HB) (t : ℕ) (i : Fin m) {k : ℕ}
    (hk : k < K) : StronglyMeasurable[ℱ (t * K + k + 1)] (g2 t i k) := (h.2 t i k hk).2.1
/-- Square-integrability `MemLp (g1 t i k) 2 μ` for `k < K`. -/
theorem HasBoundedStochasticGrad.memLp_g1 (h : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    MemLp (g1 t i k) 2 μ := (h.2 t i k hk).2.2.1
/-- Square-integrability `MemLp (g2 t i k) 2 μ` for `k < K`. -/
theorem HasBoundedStochasticGrad.memLp_g2 (h : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    MemLp (g2 t i k) 2 μ := (h.2 t i k hk).2.2.2.1
/-- Conditional unbiasedness of `g1 t i k` given `ℱ (t * K + k)` for `k < K`. -/
theorem HasBoundedStochasticGrad.condExp_g1 (h : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    μ[g1 t i k | ℱ (t * K + k)] =ᵐ[μ] fun ω ↦ gradient (F_loc i) (xLoc t i k ω) :=
  (h.2 t i k hk).2.2.2.2.1
/-- Conditional variance bound `σ_l^2` on `g1 t i k` given `ℱ (t * K + k)` for `k < K`. -/
theorem HasBoundedStochasticGrad.condVar_g1 (h : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    μ[fun ω ↦ ‖g1 t i k ω - gradient (F_loc i) (xLoc t i k ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun _ ↦ σ_l ^ 2 := (h.2 t i k hk).2.2.2.2.2.1
/-- Conditional unbiasedness of `g2 t i k` around `∇F_i(x̆_{i,k}^t)` given `ℱ (t * K + k)`. -/
theorem HasBoundedStochasticGrad.condExp_g2_sub (h : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    μ[fun ω ↦ g2 t i k ω - gradient (F_loc i) (xExt t i k ω) | ℱ (t * K + k)] =ᵐ[μ] 0 :=
  (h.2 t i k hk).2.2.2.2.2.2.1
/-- Conditional variance bound `σ_l^2` on `g2 t i k` given `ℱ (t * K + k)` for `k < K`. -/
theorem HasBoundedStochasticGrad.condVar_g2 (h : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    μ[fun ω ↦ ‖g2 t i k ω - gradient (F_loc i) (xExt t i k ω)‖ ^ 2 | ℱ (t * K + k)] ≤ᵐ[μ]
      fun _ ↦ σ_l ^ 2 := (h.2 t i k hk).2.2.2.2.2.2.2
end Bounded
end FiltrationAndAssumptions

/-! ### 3. Smooth composition, adaptedness, and `L^2(μ)` integrability -/
section IntegrabilityAndAdaptedness
section SmoothComposition
variable {Ω : Type*} {mΩ m0 : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ} {L : ℝ}
  {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
local notation "FObj" => TauCeti.finiteSumObj F_loc
private lemma memLp_lipschitzGrad_comp [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ gradient f (X ω)) 2 μ := by
  refine ((hX.norm.const_mul L).add (memLp_const ‖gradient f 0‖)).mono'
    (hf.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlip := hf.lipschitz (X ω) 0; rw [sub_zero] at hlip
  have htri := norm_add_le (gradient f (X ω) - gradient f 0) (gradient f 0)
  rw [sub_add_cancel] at htri; dsimp only [Pi.add_apply]; linarith
/-- Composition of `gradient (F_loc i)` with a strongly `m0`-measurable map. -/
theorem IsSmoothClientFamily.stronglyMeasurable_gradient_comp
    (hsmooth : IsSmoothClientFamily L F_loc) (i : Fin m) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : StronglyMeasurable[m0] X) : StronglyMeasurable[m0] (fun ω ↦ gradient (F_loc i) (X ω)) :=
  (hsmooth.client i).continuous_grad.comp_stronglyMeasurable hX
/-- Composition of `gradient (F_loc i)` with an `L^2(μ)` map lies in `L^2(μ)`. -/
theorem IsSmoothClientFamily.memLp_gradient_comp [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (i : Fin m) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 μ) : MemLp (fun ω ↦ gradient (F_loc i) (X ω)) 2 μ :=
  memLp_lipschitzGrad_comp (hsmooth.client i) hX
/-- Composition of `gradient (TauCeti.finiteSumObj F_loc)` with a strongly `m0`-measurable map. -/
theorem IsSmoothClientFamily.stronglyMeasurable_gradient_finiteSumObj_comp
    (hsmooth : IsSmoothClientFamily L F_loc) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : StronglyMeasurable[m0] X) : StronglyMeasurable[m0] (fun ω ↦ gradient FObj (X ω)) :=
  hsmooth.hasLipschitzGrad_finiteSumObj.continuous_grad.comp_stronglyMeasurable hX
/-- Composition of `gradient (TauCeti.finiteSumObj F_loc)` with an `L^2(μ)` map lies in `L^2(μ)`. -/
theorem IsSmoothClientFamily.memLp_gradient_finiteSumObj_comp [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 μ) : MemLp (fun ω ↦ gradient FObj (X ω)) 2 μ :=
  memLp_lipschitzGrad_comp hsmooth.hasLipschitzGrad_finiteSumObj hX
/-- Composition of `TauCeti.finiteSumObj F_loc` with an `L^2(μ)` map is `μ`-integrable. -/
theorem IsSmoothClientFamily.integrable_finiteSumObj_comp [IsFiniteMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 μ) : Integrable (fun ω ↦ FObj (X ω)) μ := by
  have hF := hsmooth.hasLipschitzGrad_finiteSumObj
  refine (((integrable_const |FObj 0|).add
    ((hX.integrable one_le_two).norm.const_mul ‖gradient FObj 0‖)).add
    ((hX.integrable_norm_pow (by norm_num)).const_mul (L / 2))).mono'
      (hF.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; have hquad := hF.abs_sub_sub_inner_le 0 (X ω); rw [sub_zero] at hquad
  have hcs := abs_real_inner_le_norm (gradient FObj 0) (X ω)
  have habs1 : |FObj (X ω)| ≤ |FObj (X ω) - FObj 0 - ⟪gradient FObj 0, X ω⟫| +
      |FObj 0 + ⟪gradient FObj 0, X ω⟫| := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using abs_add_le
      (FObj (X ω) - FObj 0 - ⟪gradient FObj 0, X ω⟫) (FObj 0 + ⟪gradient FObj 0, X ω⟫)
  have habs2 := abs_add_le (FObj 0) ⟪gradient FObj 0, X ω⟫; dsimp only [Pi.add_apply]; linarith
end SmoothComposition

section TrajectoryRegularity
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}
  {ℱ : Filtration ℕ mΩ} {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {η_l lam α ρ σ_l : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
  {g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
local notation "HB" => HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2
local notation "qGrad" => stochQuasiGrad α g1 g2
local notation "xGlob" => stochGlobal η_l lam α K x0 g1 g2
local notation "gHat" => stochProxControl η_l lam α K x0 g1 g2
local notation "xLoc" => stochLocal η_l lam α K x0 g1 g2
local notation "xExt" => stochExtraPoint η_l lam α ρ K x0 g1 g2
local notation "uIt" => stochUSeq η_l lam α K x0 g1 g2
local notation "zIt" => stochZSeq η_l lam α K x0 g1 g2
local notation "qAvg" => stochRoundQuasiAvg η_l lam α K g1 g2
local notation "γWt" => proxWeight η_l lam K
local notation "γSum" => proxWeightSum η_l lam K
/-- Strong `ℱ (t * K + k + 1)`-measurability of `stochQuasiGrad α g1 g2 t i k` for `k < K`. -/
theorem stronglyMeasurable_stochQuasiGrad (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    StronglyMeasurable[ℱ (t * K + k + 1)] (qGrad t i k) :=
  ((hbdd.stronglyMeasurable_g1 t i hk).const_smul (1 - α)).add
    ((hbdd.stronglyMeasurable_g2 t i hk).const_smul α)
/-- Square-integrability `MemLp (stochQuasiGrad α g1 g2 t i k) 2 μ` for `k < K`. -/
theorem memLp_stochQuasiGrad (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k < K) :
    MemLp (qGrad t i k) 2 μ :=
  ((hbdd.memLp_g1 t i hk).const_smul (1 - α)).add ((hbdd.memLp_g2 t i hk).const_smul α)
private lemma localLoop_adapted_and_memLp (hbdd : HB) {t : ℕ}
    (hg : StronglyMeasurable[ℱ (t * K)] (xGlob t) ∧ MemLp (xGlob t) 2 μ)
    (hp : ∀ i : Fin m, StronglyMeasurable[ℱ (t * K)] (gHat t i) ∧ MemLp (gHat t i) 2 μ)
    (i : Fin m) {k : ℕ} (hk : k ≤ K) :
    StronglyMeasurable[ℱ (t * K + k)] (xLoc t i k) ∧ MemLp (xLoc t i k) 2 μ := by
  induction k with
  | zero => rw [Nat.add_zero, stochLocal_zero]; exact hg
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk; obtain ⟨hx_m, hx_l2⟩ := ih hk_lt.le
    have hsub := ℱ.mono (Nat.le_add_right (t * K) k); have hsub1 := ℱ.mono (Nat.le_succ (t * K + k))
    rw [stochLocal_succ]
    exact ⟨(hx_m.mono hsub1).sub ((((stronglyMeasurable_stochQuasiGrad hbdd t i hk_lt).sub
        ((hp i).1.mono (hsub.trans hsub1))).add (((hx_m.sub (hg.1.mono hsub)).mono hsub1).const_smul
          lam⁻¹)).const_smul η_l),
      hx_l2.sub ((((memLp_stochQuasiGrad hbdd t i hk_lt).sub (hp i).2).add
        ((hx_l2.sub hg.2).const_smul lam⁻¹)).const_smul η_l)⟩
private lemma round_adapted_and_memLp [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) :
    (StronglyMeasurable[ℱ (t * K)] (xGlob t) ∧ MemLp (xGlob t) 2 μ) ∧
    (∀ i : Fin m, StronglyMeasurable[ℱ (t * K)] (gHat t i) ∧ MemLp (gHat t i) 2 μ) ∧
    (∀ (i : Fin m) (k : ℕ), k ≤ K →
      StronglyMeasurable[ℱ (t * K + k)] (xLoc t i k) ∧ MemLp (xLoc t i k) 2 μ) := by
  suffices hstep : ∀ s : ℕ, (StronglyMeasurable[ℱ (s * K)] (xGlob s) ∧ MemLp (xGlob s) 2 μ) ∧
      (∀ i : Fin m, StronglyMeasurable[ℱ (s * K)] (gHat s i) ∧ MemLp (gHat s i) 2 μ) from
    ⟨(hstep t).1, (hstep t).2,
      fun i _ hk ↦ localLoop_adapted_and_memLp hbdd (hstep t).1 (hstep t).2 i hk⟩
  intro s; induction s with
  | zero =>
    rw [Nat.zero_mul, stochGlobal_zero]
    exact ⟨⟨stronglyMeasurable_const, memLp_const x0⟩, fun i ↦ by
      rw [stochProxControl_zero]; exact ⟨stronglyMeasurable_const, memLp_const 0⟩⟩
  | succ s ih =>
    have hloc := fun i ↦ localLoop_adapted_and_memLp hbdd ih.1 ih.2 i le_rfl
    rw [show (s + 1) * K = s * K + K by ring]
    have hprox : ∀ i : Fin m, StronglyMeasurable[ℱ (s * K + K)] (gHat (s + 1) i) ∧
        MemLp (gHat (s + 1) i) 2 μ := fun i ↦ by
      have hsub := ℱ.mono (Nat.le_add_right (s * K) K); rw [stochProxControl_succ_raw]
      exact ⟨((ih.2 i).1.mono hsub).sub (((hloc i).1.sub (ih.1.1.mono hsub)).const_smul lam⁻¹),
        (ih.2 i).2.sub (((hloc i).2.sub ih.1.2).const_smul lam⁻¹)⟩
    refine ⟨?_, hprox⟩; rw [stochGlobal_succ]
    exact ⟨(Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (hloc i).1.sub ((hprox i).1.const_smul lam)).const_smul (m : ℝ)⁻¹,
      (memLp_finsetSum Finset.univ fun i _ ↦
        (hloc i).2.sub ((hprox i).2.const_smul lam)).const_smul (m : ℝ)⁻¹⟩
/-- Strong `ℱ (t * K)`-measurability of `stochGlobal`. -/
theorem stronglyMeasurable_stochGlobal [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) :
    StronglyMeasurable[ℱ (t * K)] (xGlob t) := (round_adapted_and_memLp hbdd t).1.1
/-- Square-integrability `MemLp (stochGlobal ...) 2 μ`. -/
theorem memLp_stochGlobal [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) :
    MemLp (xGlob t) 2 μ := (round_adapted_and_memLp hbdd t).1.2
/-- Strong `ℱ (t * K)`-measurability of `stochProxControl`. -/
theorem stronglyMeasurable_stochProxControl [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) (i : Fin m) :
    StronglyMeasurable[ℱ (t * K)] (gHat t i) := ((round_adapted_and_memLp hbdd t).2.1 i).1
/-- Square-integrability `MemLp (stochProxControl ...) 2 μ`. -/
theorem memLp_stochProxControl [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) (i : Fin m) :
    MemLp (gHat t i) 2 μ := ((round_adapted_and_memLp hbdd t).2.1 i).2
/-- Strong `ℱ (t * K + k)`-measurability of `stochLocal` for `k ≤ K`. -/
theorem stronglyMeasurable_stochLocal [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) (i : Fin m)
    {k : ℕ} (hk : k ≤ K) : StronglyMeasurable[ℱ (t * K + k)] (xLoc t i k) :=
  ((round_adapted_and_memLp hbdd t).2.2 i k hk).1
/-- Square-integrability `MemLp (stochLocal ...) 2 μ` for `k ≤ K`. -/
theorem memLp_stochLocal [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ} (hk : k ≤ K) :
    MemLp (xLoc t i k) 2 μ := ((round_adapted_and_memLp hbdd t).2.2 i k hk).2
/-- Strong `ℱ (t * K + k + 1)`-measurability of `stochExtraPoint` for `k < K`. -/
theorem stronglyMeasurable_stochExtraPoint [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) (i : Fin m)
    {k : ℕ} (hk : k < K) : StronglyMeasurable[ℱ (t * K + k + 1)] (xExt t i k) :=
  ((stronglyMeasurable_stochLocal hbdd t i hk.le).mono (ℱ.mono (Nat.le_succ _))).add
    ((hbdd.stronglyMeasurable_g1 t i hk).const_smul ρ)
/-- Square-integrability `MemLp (stochExtraPoint ...) 2 μ` for `k < K`. -/
theorem memLp_stochExtraPoint [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) (i : Fin m) {k : ℕ}
    (hk : k < K) : MemLp (xExt t i k) 2 μ :=
  (memLp_stochLocal hbdd t i hk.le).add ((hbdd.memLp_g1 t i hk).const_smul ρ)
/-- Strong `ℱ (t * K)`-measurability of `stochUSeq`. -/
theorem stronglyMeasurable_stochUSeq [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) :
    StronglyMeasurable[ℱ (t * K)] (uIt t) := by
  cases t with
  | zero => rw [Nat.zero_mul, stochUSeq_zero]; exact stronglyMeasurable_const
  | succ t =>
    rw [show (t + 1) * K = t * K + K by ring, stochUSeq_succ]
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      stronglyMeasurable_stochLocal hbdd t i le_rfl).const_smul (m : ℝ)⁻¹
/-- Square-integrability `MemLp (stochUSeq ...) 2 μ`. -/
theorem memLp_stochUSeq [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) : MemLp (uIt t) 2 μ := by
  cases t with
  | zero => rw [stochUSeq_zero]; exact memLp_const x0
  | succ t => rw [stochUSeq_succ]; exact (memLp_finsetSum Finset.univ fun i _ ↦
      memLp_stochLocal hbdd t i le_rfl).const_smul (m : ℝ)⁻¹
/-- Strong `ℱ (t * K)`-measurability of `stochZSeq`. -/
theorem stronglyMeasurable_stochZSeq [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) :
    StronglyMeasurable[ℱ (t * K)] (zIt t) := by
  cases t with
  | zero => rw [Nat.zero_mul, stochZSeq_zero]; exact stronglyMeasurable_const
  | succ t =>
    rw [stochZSeq_succ]; exact (stronglyMeasurable_stochUSeq hbdd (t + 1)).add
      (((stronglyMeasurable_stochUSeq hbdd (t + 1)).sub ((stronglyMeasurable_stochUSeq hbdd t).mono
        (ℱ.mono (Nat.mul_le_mul_right K (Nat.le_succ t))))).const_smul ((1 - γSum) / γSum))
/-- Square-integrability `MemLp (stochZSeq ...) 2 μ`. -/
theorem memLp_stochZSeq [IsFiniteMeasure μ] (hbdd : HB) (t : ℕ) : MemLp (zIt t) 2 μ := by
  cases t with
  | zero => rw [stochZSeq_zero]; exact memLp_const x0
  | succ t =>
    rw [stochZSeq_succ]; exact (memLp_stochUSeq hbdd (t + 1)).add
      (((memLp_stochUSeq hbdd (t + 1)).sub (memLp_stochUSeq hbdd t)).const_smul
        ((1 - γSum) / γSum))
/-- Strong `ℱ ((t + 1) * K)`-measurability of `stochRoundQuasiAvg`. -/
theorem stronglyMeasurable_stochRoundQuasiAvg (hbdd : HB) (t : ℕ) :
    StronglyMeasurable[ℱ ((t + 1) * K)] (qAvg t) := by
  rw [show (t + 1) * K = t * K + K by ring, stochRoundQuasiAvg_def]
  exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range K) fun k hk ↦
      ((stronglyMeasurable_stochQuasiGrad hbdd t i (Finset.mem_range.1 hk)).mono
        (ℱ.mono (Nat.add_le_add_left (Nat.succ_le_of_lt (Finset.mem_range.1 hk)) _))).const_smul
        (γWt k / γSum)).const_smul (m : ℝ)⁻¹
/-- Square-integrability `MemLp (stochRoundQuasiAvg ...) 2 μ`. -/
theorem memLp_stochRoundQuasiAvg (hbdd : HB) (t : ℕ) : MemLp (qAvg t) 2 μ := by
  rw [stochRoundQuasiAvg_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum (Finset.range K) fun k hk ↦
    (memLp_stochQuasiGrad hbdd t i (Finset.mem_range.1 hk)).const_smul (γWt k / γSum)).const_smul
      (m : ℝ)⁻¹
end TrajectoryRegularity
end IntegrabilityAndAdaptedness
end Papers.arxiv_2302_10429
