module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu,
   Ming Zheng, Tengfei Liu, Tianyi Zhang, Weiqiang Wang, "Neural Frailty Machine: Beyond
   proportional hazard assumption in neural survival regressions", arXiv:2303.10358 (v1),
   https://arxiv.org/abs/2303.10358. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10358.LikelihoodBounds
public import PaperLib.NumericalAnalysis.NeuralNetwork.RectifiedPowerSobolev
public import PaperLib.Probability.EmpiricalProcess.SieveMLE

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic

/-!
# Neural Sieve Spaces, Approximation Rates, and Bracketing Capacity

Formalizes Conditions `cond: sieve_PF` and `cond: sieve_FN` (repaired via sparse rectified-power
`reluPow p` neural networks with `p ≥ β + 1`), Appendix B.2 Lemmas `lem: pf_approx`,
`lem: fn_approx`, `lem: covering_number`, `lem: bracketing_number`, `lem: pf_capacity`,
`lem: fn_capacity`, and the explicit logarithmic uniform bracketing entropy bounds needed in
Step 3 of Theorems 4.6 and 4.7.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_10358

open Filter MeasureTheory NeuralNetwork ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Repaired Rectified-Power Neural Sieve Spaces (`cond: sieve_PF`, `cond: sieve_FN`) -/

section SieveSpaces

/-- Grid resolution `N = ⌈n ^ (1 / k)⌉₊` for neural spline sieves (`1 ≤ N` for all `n`). -/
def sieveGridSize (n k : ℕ) : ℕ := max 1 ⌈(n : ℝ) ^ ((k : ℝ)⁻¹)⌉₊

theorem sieveGridSize_def (n k : ℕ) :
    sieveGridSize n k = max 1 ⌈(n : ℝ) ^ ((k : ℝ)⁻¹)⌉₊ := by rfl

theorem one_le_sieveGridSize (n k : ℕ) : 1 ≤ sieveGridSize n k := le_max_left _ _

theorem rpow_inv_le_sieveGridSize (n k : ℕ) :
    (n : ℝ) ^ ((k : ℝ)⁻¹) ≤ (sieveGridSize n k : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(n : ℝ) ^ ((k : ℝ)⁻¹)⌉₊)

theorem sieveGridSize_le_add_one (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    sieveGridSize n k ≤ n + 1 := by
  refine max_le (by omega) ?_
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_one]
  have hpow : (n : ℝ) ^ ((k : ℝ)⁻¹) ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [show (k : ℝ)⁻¹ ≠ 0 by positivity]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
      exact (Real.rpow_le_rpow_of_exponent_le hn1 hinv).trans_eq (Real.rpow_one _)
  linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((k : ℝ)⁻¹))]

theorem sieveGridSize_le_two_mul {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    sieveGridSize n k ≤ 2 * n := by
  have := sieveGridSize_le_add_one n hk; omega

theorem sieveGridSize_neg_pow_le_rpow_neg {n β k : ℕ} (hn : 1 ≤ n) (_hk : 1 ≤ k) :
    ((sieveGridSize n k : ℝ) ^ β)⁻¹ ≤ (n : ℝ) ^ (-((β : ℝ) / (k : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgrid : (n : ℝ) ^ ((k : ℝ)⁻¹) ≤ (sieveGridSize n k : ℝ) := rpow_inv_le_sieveGridSize n k
  have hpow : (n : ℝ) ^ ((β : ℝ) / (k : ℝ)) ≤ (sieveGridSize n k : ℝ) ^ β := by
    calc (n : ℝ) ^ ((β : ℝ) / (k : ℝ))
        = (n : ℝ) ^ ((k : ℝ)⁻¹ * (β : ℝ)) := by rw [inv_mul_eq_div]
      _ = ((n : ℝ) ^ ((k : ℝ)⁻¹)) ^ β := by
          rw [Real.rpow_mul hn_pos.le, Real.rpow_natCast]
      _ ≤ (sieveGridSize n k : ℝ) ^ β := pow_le_pow_left₀ (by positivity) hgrid β
  rw [Real.rpow_neg hn_pos.le]
  exact inv_anti₀ (by positivity) hpow

/-- Sparse rectified-power `W^{β,∞}_{M_h}([0, τ])` neural sieve `ℋ_n` on `ℝ → ℝ`
(`cond: sieve_PF`). -/
def pfTimeSieve (p _d β N : ℕ) (τ M_h : ℝ) : Set (ℝ → ℝ) :=
  {h | ∃ g ∈ maskedReluPowEuclidClass p 1 (bsplineTaylorActiveCount p 1 β N)
      (bsplineTaylorTemplate p 1 β N) (bsplineTaylorTemplate_inDim p 1 β N)
      (bsplineTaylorTemplate_outDim p 1 β N) (bsplineTaylorSlot p 1 β N),
    (∀ t ∈ Set.Icc 0 τ, h t = g (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) ∧
    MeasureTheory.MemSobolevBall β M_h (timeInterval τ) (timeLift h)}

/-- Sparse rectified-power `W^{β,∞}_{M_m}([-1, 1]^d)` neural sieve `ℳ_n` (`cond: sieve_PF`). -/
def pfCovSieve (p d β N : ℕ) (M_m : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {m ∈ maskedReluPowEuclidClass p d (bsplineTaylorActiveCount p d β N)
      (bsplineTaylorTemplate p d β N) (bsplineTaylorTemplate_inDim p d β N)
      (bsplineTaylorTemplate_outDim p d β N) (bsplineTaylorSlot p d β N) |
    MeasureTheory.MemSobolevBall β M_m (unitCovariateBox d) m}

/-- Sparse rectified-power `W^{β,∞}_{M_ν}([0, τ] × [-1, 1]^d)` neural sieve `𝒱_n`
(`cond: sieve_FN`, repaired from `[0, τ]` to `[0, τ] × [-1, 1]^d`). -/
def fnSieve (p d β N : ℕ) (τ M_ν : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :=
  {ν | ∃ g ∈ maskedReluPowEuclidClass p (d + 1) (bsplineTaylorActiveCount p (d + 1) β N)
      (bsplineTaylorTemplate p (d + 1) β N) (bsplineTaylorTemplate_inDim p (d + 1) β N)
      (bsplineTaylorTemplate_outDim p (d + 1) β N) (bsplineTaylorSlot p (d + 1) β N),
    (∀ q ∈ jointBox d τ, ν q = g (jointEquiv d q)) ∧
    MeasureTheory.MemSobolevBall β M_ν (jointBoxEuclid d τ) (jointLift ν)}

theorem pfTimeSieve_def (p d β N : ℕ) (τ M_h : ℝ) : pfTimeSieve p d β N τ M_h =
    {h | ∃ g ∈ maskedReluPowEuclidClass p 1 (bsplineTaylorActiveCount p 1 β N)
        (bsplineTaylorTemplate p 1 β N) (bsplineTaylorTemplate_inDim p 1 β N)
        (bsplineTaylorTemplate_outDim p 1 β N) (bsplineTaylorSlot p 1 β N),
      (∀ t ∈ Set.Icc 0 τ, h t = g (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) ∧
      MeasureTheory.MemSobolevBall β M_h (timeInterval τ) (timeLift h)} := by rfl

theorem pfCovSieve_def (p d β N : ℕ) (M_m : ℝ) : pfCovSieve p d β N M_m =
    {m ∈ maskedReluPowEuclidClass p d (bsplineTaylorActiveCount p d β N)
        (bsplineTaylorTemplate p d β N) (bsplineTaylorTemplate_inDim p d β N)
        (bsplineTaylorTemplate_outDim p d β N) (bsplineTaylorSlot p d β N) |
      MeasureTheory.MemSobolevBall β M_m (unitCovariateBox d) m} := by rfl

theorem fnSieve_def (p d β N : ℕ) (τ M_ν : ℝ) : fnSieve p d β N τ M_ν =
    {ν | ∃ g ∈ maskedReluPowEuclidClass p (d + 1) (bsplineTaylorActiveCount p (d + 1) β N)
        (bsplineTaylorTemplate p (d + 1) β N) (bsplineTaylorTemplate_inDim p (d + 1) β N)
        (bsplineTaylorTemplate_outDim p (d + 1) β N) (bsplineTaylorSlot p (d + 1) β N),
      (∀ q ∈ jointBox d τ, ν q = g (jointEquiv d q)) ∧
      MeasureTheory.MemSobolevBall β M_ν (jointBoxEuclid d τ) (jointLift ν)} := by rfl

/-- Condition 4.3 (`cond: sieve_PF`, repaired): sparse rectified-power sieve parameters
`(p, M_h, M_m)` for PF scheme (`p ≥ β + 1`, uniform Sobolev radii `M_h, M_m` above the
`B`-spline–Taylor sieve radii). -/
structure CondSievePF (d : ℕ) (τ : ℝ) (β : ℕ) (M : ℝ) (p : ℕ) (M_h M_m : ℝ) : Prop where
  p_ge : β + 1 ≤ p
  M_h_ge : bsplineTaylorSieveBound 1 β p (fun _ ↦ 0) (fun _ ↦ τ) M ≤ M_h
  M_m_ge : bsplineTaylorSieveBound d β p (fun _ ↦ -1) (fun _ ↦ 1) M ≤ M_m

/-- Condition 4.4 (`cond: sieve_FN`, repaired): sparse rectified-power sieve parameters
`(p, M_ν)` for FN scheme (`p ≥ β + 1`, uniform Sobolev radius `M_ν` above the
`B`-spline–Taylor sieve radius on `[0, τ] × [-1, 1]^d`). -/
structure CondSieveFN (d : ℕ) (τ : ℝ) (β : ℕ) (M : ℝ) (p : ℕ) (M_ν : ℝ) : Prop where
  p_ge : β + 1 ≤ p
  M_nu_ge : bsplineTaylorSieveBound (d + 1) β p
    (Fin.cons 0 (fun _ : Fin d ↦ -1)) (Fin.cons τ (fun _ : Fin d ↦ 1)) M ≤ M_ν

theorem exists_condSievePF (d : ℕ) (τ : ℝ) (β : ℕ) (M : ℝ) :
    ∃ (p : ℕ) (M_h M_m : ℝ), CondSievePF d τ β M p M_h M_m :=
  ⟨β + 1, _, _, le_rfl, le_rfl, le_rfl⟩

theorem exists_condSieveFN (d : ℕ) (τ : ℝ) (β : ℕ) (M : ℝ) :
    ∃ (p : ℕ) (M_ν : ℝ), CondSieveFN d τ β M p M_ν :=
  ⟨β + 1, _, le_rfl, le_rfl⟩

theorem CondSievePF.M_h_nonneg {d : ℕ} {τ : ℝ} {β : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {p : ℕ} {M_h M_m : ℝ} (hs : CondSievePF d τ β M p M_h M_m) : 0 ≤ M_h :=
  (bsplineTaylorSieveBound_nonneg 1 β p _ _ hM).trans hs.M_h_ge

theorem CondSievePF.M_m_nonneg {d : ℕ} {τ : ℝ} {β : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {p : ℕ} {M_h M_m : ℝ} (hs : CondSievePF d τ β M p M_h M_m) : 0 ≤ M_m :=
  (bsplineTaylorSieveBound_nonneg d β p _ _ hM).trans hs.M_m_ge

theorem CondSieveFN.M_nu_nonneg {d : ℕ} {τ : ℝ} {β : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {p : ℕ} {M_ν : ℝ} (hs : CondSieveFN d τ β M p M_ν) : 0 ≤ M_ν :=
  (bsplineTaylorSieveBound_nonneg (d + 1) β p _ _ hM).trans hs.M_nu_ge

/-- Complexity guarantees of Condition `cond: sieve_PF`: network depth is `O(1)` (`≤ β + 5` and
`≤ d + β + 4`) and active parameter counts satisfy `S_h ≤ C_h * N` and `S_m ≤ C_m * N^d`. -/
theorem pfSieve_architecture_bounds {p d β N : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hβ : 1 ≤ β) (hN : 1 ≤ N) :
    (bsplineTaylorTemplate p 1 β N).length ≤ 1 + β + 4 ∧
    bsplineTaylorActiveCount p 1 β N ≤ bsplineTaylorParamConst 1 β p * N ∧
    (bsplineTaylorTemplate p d β N).length ≤ d + β + 4 ∧
    bsplineTaylorActiveCount p d β N ≤ bsplineTaylorParamConst d β p * N ^ d :=
  ⟨bsplineTaylorTemplate_length_le p 1 β N,
   by simpa using bsplineTaylorActiveCount_le hp le_rfl hβ hN,
   bsplineTaylorTemplate_length_le p d β N,
   bsplineTaylorActiveCount_le hp hd hβ hN⟩

/-- Complexity guarantees of Condition `cond: sieve_FN`: network depth is `O(1)` (`≤ d + β + 5`)
and active parameter count satisfies `S_ν ≤ C_ν * N^(d + 1)`. -/
theorem fnSieve_architecture_bounds {p d β N : ℕ} (hp : 2 ≤ p) (hβ : 1 ≤ β) (hN : 1 ≤ N) :
    (bsplineTaylorTemplate p (d + 1) β N).length ≤ d + 1 + β + 4 ∧
    bsplineTaylorActiveCount p (d + 1) β N ≤ bsplineTaylorParamConst (d + 1) β p * N ^ (d + 1) :=
  ⟨bsplineTaylorTemplate_length_le p (d + 1) β N,
   bsplineTaylorActiveCount_le hp (by omega) hβ hN⟩

lemma continuous_of_mem_maskedReluPowEuclidClass {p z S : ℕ} (hp : 2 ≤ p) {Φ₀ : ANN}
    {hin₀ : Φ₀.inDim = z} {hout₀ : Φ₀.outDim = 1} {slot : Fin Φ₀.chain.paramCount → Option (Fin S)}
    {g : EuclideanSpace ℝ (Fin z) → ℝ}
    (hg : g ∈ maskedReluPowEuclidClass p z S Φ₀ hin₀ hout₀ slot) : Continuous g := by
  rw [maskedReluPowEuclidClass_def] at hg
  obtain ⟨_, rfl⟩ := hg
  exact (ANN.contDiff_realizeEuclidScalar_reluPow _ (by omega : 1 + 1 ≤ p) _ _).continuous

lemma pfTimeSieve_continuousOn {p d β N : ℕ} {τ M_h : ℝ} {h : ℝ → ℝ}
    (hp : 2 ≤ p) (hh : h ∈ pfTimeSieve p d β N τ M_h) : ContinuousOn h (Set.Icc 0 τ) := by
  obtain ⟨g, hg_mem, heq, _⟩ := hh
  have hc : Continuous fun t : ℝ ↦ g (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) :=
    (continuous_of_mem_maskedReluPowEuclidClass hp hg_mem).comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id))
  exact hc.continuousOn.congr fun t ht ↦ heq t ht

lemma pfTimeSieve_abs_le {p d β N : ℕ} {τ M_h : ℝ} (hτ : 0 < τ) (hp : 2 ≤ p) {h : ℝ → ℝ}
    (hh : h ∈ pfTimeSieve p d β N τ M_h) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) : |h t| ≤ M_h := by
  have hcont : ContinuousOn (timeLift h) (timeInterval τ) :=
    continuousOn_timeLift_iff.mpr (pfTimeSieve_continuousOn hp hh)
  obtain ⟨_, _, _, hsob⟩ := hh
  have hx : (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1)) ∈ timeInterval τ :=
    mem_timeInterval_iff.mpr ht
  rw [timeInterval_def τ] at hsob hcont hx
  simpa using abs_le_of_memSobolevBall_of_continuousOn (fun _ ↦ hτ) hsob hcont hx

lemma pfCovSieve_continuous {p d β N : ℕ} {M_m : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : 2 ≤ p) (hm : m ∈ pfCovSieve p d β N M_m) : Continuous m :=
  continuous_of_mem_maskedReluPowEuclidClass hp hm.1

lemma pfCovSieve_abs_le {p d β N : ℕ} {M_m : ℝ} (hp : 2 ≤ p)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : m ∈ pfCovSieve p d β N M_m)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ unitCovariateBox d) : |m z| ≤ M_m := by
  have hcont : ContinuousOn m (unitCovariateBox d) := (pfCovSieve_continuous hp hm).continuousOn
  have hsob := hm.2
  rw [unitCovariateBox_def d] at hsob hcont hz
  exact abs_le_of_memSobolevBall_of_continuousOn (fun _ ↦ by norm_num) hsob hcont hz

lemma fnSieve_continuousOn {p d β N : ℕ} {τ M_ν : ℝ}
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hp : 2 ≤ p) (hν : ν ∈ fnSieve p d β N τ M_ν) :
    ContinuousOn ν (jointBox d τ) := by
  obtain ⟨g, hg_mem, heq, _⟩ := hν
  have hc := (continuous_of_mem_maskedReluPowEuclidClass hp hg_mem).comp (continuous_jointEquiv d)
  exact hc.continuousOn.congr fun q hq ↦ heq q hq

lemma fnSieve_abs_le {p d β N : ℕ} {τ M_ν : ℝ} (hτ : 0 < τ) (hp : 2 ≤ p)
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hν : ν ∈ fnSieve p d β N τ M_ν)
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : q ∈ jointBox d τ) : |ν q| ≤ M_ν := by
  have hcont : ContinuousOn (jointLift ν) (jointBoxEuclid d τ) :=
    continuousOn_jointLift_iff.mpr (fnSieve_continuousOn hp hν)
  obtain ⟨_, _, _, hsob⟩ := hν
  have hab : ∀ i : Fin (d + 1), Fin.cons (α := fun _ ↦ ℝ) 0 (fun _ : Fin d ↦ -1) i <
      Fin.cons (α := fun _ ↦ ℝ) τ (fun _ : Fin d ↦ 1) i := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> [simpa using hτ; simp]
  have hx := jointEquiv_mem_jointBoxEuclid_iff.mpr hq
  rw [jointBoxEuclid_def d τ] at hsob hcont hx
  simpa [jointLift_apply] using abs_le_of_memSobolevBall_of_continuousOn hab hsob hcont hx

end SieveSpaces

/-! ### 2. Open-Ball Covering and Bracketing Bridges (`lem: covering_number`,
`lem: bracketing_number`) -/

section CoveringBracketing

/-- Finite internal open-ball `ε`-cover (`IsInternalOpenSupNet`, `Appendix B.2 Lemma B.7`):
every `g ∈ G` lies in `ℱ` and every `f ∈ ℱ` satisfies `‖f - g‖_{∞,Ω} < ε`. -/
def IsInternalOpenSupNet {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (G : Finset (α → ℝ)) : Prop :=
  (∀ g ∈ G, g ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, |f x - g x| < ε

/-- Internal open-ball covering number `Ñ(ε, ℱ, ‖·‖_∞)`. -/
def internalOpenSupCoveringNumber {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  ⨅ (G : Finset (α → ℝ)) (_ : IsInternalOpenSupNet Ω ε ℱ G), (G.card : ℕ∞)

theorem isInternalOpenSupNet_def {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (G : Finset (α → ℝ)) : IsInternalOpenSupNet Ω ε ℱ G =
      ((∀ g ∈ G, g ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ g ∈ G, ∀ x ∈ Ω, |f x - g x| < ε) := by rfl

theorem internalOpenSupCoveringNumber_def {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    internalOpenSupCoveringNumber Ω ε ℱ =
      ⨅ (G : Finset (α → ℝ)) (_ : IsInternalOpenSupNet Ω ε ℱ G), (G.card : ℕ∞) := by rfl

/-- **Appendix B.2 Lemma B.7 (`lem: covering_number`)**, closed-ball form:
`N(ε, ℱ, ‖·‖_∞) ≤ N_int(ε, ℱ, ‖·‖_∞) ≤ N(ε / 2, ℱ, ‖·‖_∞)`. -/
theorem supCoveringNumber_le_internal_le_half {α : Type*} (Ω : Set α) (ε : ℝ)
    (ℱ : Set (α → ℝ)) :
    supCoveringNumber Ω ε ℱ ≤ internalSupCoveringNumber Ω ε ℱ ∧
    internalSupCoveringNumber Ω ε ℱ ≤ supCoveringNumber Ω (ε / 2) ℱ :=
  ⟨supCoveringNumber_le_internalSupCoveringNumber Ω ε ℱ,
   internalSupCoveringNumber_le_supCoveringNumber_half Ω ε ℱ⟩

/-- Finite external open-ball `ε`-net `IsOpenSupNet Ω ε ℱ 𝒩`: every `f ∈ ℱ` lies within
strict sup-norm distance `< ε` on `Ω` of some `g ∈ 𝒩`. -/
def IsOpenSupNet {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (𝒩 : Finset (α → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∃ g ∈ 𝒩, ∀ x ∈ Ω, |f x - g x| < ε

/-- External open-ball covering number `N(ε, ℱ, ‖·‖_∞)`. -/
def openSupCoveringNumber {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  ⨅ (𝒩 : Finset (α → ℝ)) (_ : IsOpenSupNet Ω ε ℱ 𝒩), (𝒩.card : ℕ∞)

theorem isOpenSupNet_def {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ))
    (𝒩 : Finset (α → ℝ)) :
    IsOpenSupNet Ω ε ℱ 𝒩 = (∀ f ∈ ℱ, ∃ g ∈ 𝒩, ∀ x ∈ Ω, |f x - g x| < ε) := by rfl

theorem openSupCoveringNumber_def {α : Type*} (Ω : Set α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    openSupCoveringNumber Ω ε ℱ =
      ⨅ (𝒩 : Finset (α → ℝ)) (_ : IsOpenSupNet Ω ε ℱ 𝒩), (𝒩.card : ℕ∞) := by rfl

/-- **Appendix B.2 Lemma B.7 (`lem: covering_number`)**, exact open-ball form:
`N_open(ε, ℱ, ‖·‖_∞) ≤ Ñ_open(ε, ℱ, ‖·‖_∞) ≤ N_open(ε / 2, ℱ, ‖·‖_∞)`. -/
theorem openSupCoveringNumber_le_internalOpen_le_half {α : Type*} (Ω : Set α) (ε : ℝ)
    (ℱ : Set (α → ℝ)) :
    openSupCoveringNumber Ω ε ℱ ≤ internalOpenSupCoveringNumber Ω ε ℱ ∧
    internalOpenSupCoveringNumber Ω ε ℱ ≤ openSupCoveringNumber Ω (ε / 2) ℱ := by
  classical
  refine ⟨le_iInf₂ fun G hG ↦ iInf₂_le G hG.2, ?_⟩
  rw [openSupCoveringNumber_def]; refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
  let 𝒩' := 𝒩.filter fun g ↦ ∃ f ∈ ℱ, ∀ x ∈ Ω, |f x - g x| < ε / 2
  choose φ hφ_mem hφ_dist using fun g : 𝒩' ↦ (Finset.mem_filter.mp g.2).2
  have hG : IsInternalOpenSupNet Ω ε ℱ (𝒩'.attach.image φ) :=
    ⟨fun h hh ↦ let ⟨g, _, hEq⟩ := Finset.mem_image.mp hh; hEq ▸ hφ_mem g, fun f hf ↦ by
      obtain ⟨g, hg𝒩, hfg⟩ := h𝒩 f hf
      have hg' : g ∈ 𝒩' := Finset.mem_filter.mpr ⟨hg𝒩, f, hf, hfg⟩
      refine ⟨φ ⟨g, hg'⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), fun x hx ↦ ?_⟩
      calc |f x - φ ⟨g, hg'⟩ x|
          ≤ |f x - g x| + |φ ⟨g, hg'⟩ x - g x| := by
              simpa [abs_sub_comm] using abs_sub_le (f x) (g x) (φ ⟨g, hg'⟩ x)
        _ < ε / 2 + ε / 2 := add_lt_add (hfg x hx) (hφ_dist ⟨g, hg'⟩ x hx)
        _ = ε := add_halves ε⟩
  exact (iInf₂_le (𝒩'.attach.image φ) hG).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans (by simpa [𝒩'] using Finset.card_filter_le 𝒩 _)))

/-- **Appendix B.2 Lemma B.7 (`lem: covering_number`)**, mixed closed/open form:
`N(ε, ℱ, ‖·‖_∞) ≤ Ñ_open(ε, ℱ, ‖·‖_∞) ≤ N(ε / 3, ℱ, ‖·‖_∞)` for `ε > 0`. -/
theorem supCoveringNumber_le_internalOpen_le_third {α : Type*} (Ω : Set α) {ε : ℝ}
    (hε : 0 < ε) (ℱ : Set (α → ℝ)) :
    supCoveringNumber Ω ε ℱ ≤ internalOpenSupCoveringNumber Ω ε ℱ ∧
    internalOpenSupCoveringNumber Ω ε ℱ ≤ supCoveringNumber Ω (ε / 3) ℱ := by
  classical
  refine ⟨le_iInf₂ fun G hG ↦ IsSupNet.supCoveringNumber_le_card
    (fun f hf ↦ let ⟨g, hg, hlt⟩ := hG.2 f hf; ⟨g, hg, fun x hx ↦ (hlt x hx).le⟩), ?_⟩
  rw [supCoveringNumber_def]; refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
  let 𝒩' := 𝒩.filter fun g ↦ ∃ f ∈ ℱ, ∀ x ∈ Ω, |f x - g x| ≤ ε / 3
  choose φ hφ_mem hφ_dist using fun g : 𝒩' ↦ (Finset.mem_filter.mp g.2).2
  have hG : IsInternalOpenSupNet Ω ε ℱ (𝒩'.attach.image φ) :=
    ⟨fun h hh ↦ let ⟨g, _, hEq⟩ := Finset.mem_image.mp hh; hEq ▸ hφ_mem g, fun f hf ↦ by
      obtain ⟨g, hg𝒩, hfg⟩ := h𝒩 f hf
      have hg' : g ∈ 𝒩' := Finset.mem_filter.mpr ⟨hg𝒩, f, hf, hfg⟩
      refine ⟨φ ⟨g, hg'⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), fun x hx ↦ ?_⟩
      calc |f x - φ ⟨g, hg'⟩ x|
          ≤ |f x - g x| + |φ ⟨g, hg'⟩ x - g x| := by
              simpa [abs_sub_comm] using abs_sub_le (f x) (g x) (φ ⟨g, hg'⟩ x)
        _ ≤ ε / 3 + ε / 3 := add_le_add (hfg x hx) (hφ_dist ⟨g, hg'⟩ x hx)
        _ < ε := by linarith⟩
  exact (iInf₂_le (𝒩'.attach.image φ) hG).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans (by simpa [𝒩'] using Finset.card_filter_le 𝒩 _)))

/-- **Appendix B.2 Lemma B.8 (`lem: bracketing_number`, repaired to closed brackets `≤ ε`)**:
`N_{[]}(ε, ℱ, ‖·‖_∞) ≤ N_{[],int}(ε, ℱ, ‖·‖_∞) ≤ N_{[]}(ε / 2, ℱ, ‖·‖_∞)` and
`N_{[],int}(ε, ℱ, ‖·‖_∞) = N_int(ε / 2, ℱ, ‖·‖_∞)`. -/
theorem uniformBracketingNumber_le_centered_eq_internal {α : Type*} (Ω : Set α) {ε : ℝ}
    (hε : 0 ≤ ε) (ℱ : Set (α → ℝ)) :
    uniformBracketingNumber Ω ε ℱ ≤ centeredUniformBracketingNumber Ω ε ℱ ∧
    centeredUniformBracketingNumber Ω ε ℱ ≤ uniformBracketingNumber Ω (ε / 2) ℱ ∧
    centeredUniformBracketingNumber Ω ε ℱ = internalSupCoveringNumber Ω (ε / 2) ℱ :=
  ⟨uniformBracketingNumber_le_centeredUniformBracketingNumber Ω hε ℱ,
   centeredUniformBracketingNumber_le_uniformBracketingNumber_half Ω ε ℱ,
   centeredUniformBracketingNumber_eq_internalSupCoveringNumber_half Ω ε ℱ⟩

end CoveringBracketing

/-! ### 3. Sieve Approximation Errors (`lem: pf_approx`, `lem: fn_approx`) -/

section SieveApproximation

private lemma integrable_censoring_weight {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (C : CensoringKernel d τ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun r : ℝ × Bool ↦ if r.2 then C.S_C z r.1 else C.f_C z r.1)
      (censoredRefMeasure τ) ∧
    ∫ r : ℝ × Bool, (if r.2 then C.S_C z r.1 else C.f_C z r.1)
      ∂(censoredRefMeasure τ) ≤ 1 + τ := by
  have ht : IntegrableOn (fun t ↦ C.S_C z t) (Set.Icc 0 τ) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (C.measurable_S_C.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (C.S_C_nonneg z t)]; exact C.S_C_le_one z t)
  have hf : IntegrableOn (fun t ↦ C.f_C z t) (Set.Icc 0 τ) := C.integrableOn_f_C z
  have hint : Integrable (fun r : ℝ × Bool ↦ if r.2 then C.S_C z r.1 else C.f_C z r.1)
      (censoredRefMeasure τ) := by
    have hm : Measurable fun r : ℝ × Bool ↦ if r.2 then C.S_C z r.1 else C.f_C z r.1 :=
      Measurable.ite ((measurableSet_singleton true).preimage measurable_snd)
        (C.measurable_S_C.comp (measurable_const.prodMk measurable_fst))
        (C.measurable_f_C.comp (measurable_const.prodMk measurable_fst))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ r, ((fun y : ℝ ↦ ‖y‖ₑ) ∘
      fun r : ℝ × Bool ↦ if r.2 then C.S_C z r.1 else C.f_C z r.1) r ∂censoredRefMeasure τ) < ∞
    rw [lintegral_censoredRefMeasure τ (continuous_eNorm.measurable.comp hm).aemeasurable]
    exact ENNReal.add_lt_top.mpr ⟨ht.2, hf.2⟩
  refine ⟨hint, ?_⟩
  rw [integral_censoredRefMeasure τ hint]
  have h1 : ∫ t in Set.Icc 0 τ, C.S_C z t ≤ τ := by
    refine (setIntegral_mono_on ht (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc fun t _ ↦ C.S_C_le_one z t).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Icc_of_le hτ, smul_eq_mul, mul_one, sub_zero]
  have h2 : ∫ t in Set.Icc 0 τ, C.f_C z t = 1 := C.integral_f_C_eq_one hτ z
  have htrue : (∫ t in Set.Icc 0 τ,
      if (t, true).2 then C.S_C z (t, true).1 else C.f_C z (t, true).1) =
      ∫ t in Set.Icc 0 τ, C.S_C z t := rfl
  have hfalse : (∫ t in Set.Icc 0 τ,
      if (t, false).2 then C.S_C z (t, false).1 else C.f_C z (t, false).1) =
      ∫ t in Set.Icc 0 τ, C.f_C z t := rfl
  rw [htrue, hfalse]
  linarith

private lemma integrable_censoring_weight_outer {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P_Z] :
    Integrable (fun z ↦ ∫ r : ℝ × Bool,
      (if r.2 then C.S_C z r.1 else C.f_C z r.1) ∂(censoredRefMeasure τ)) P_Z := by
  have hm_outer : Measurable fun z ↦ ∫ r : ℝ × Bool,
      (if r.2 then C.S_C z r.1 else C.f_C z r.1) ∂(censoredRefMeasure τ) := by
    have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) ↦
        if p.2.2 then C.S_C p.1 p.2.1 else C.f_C p.1 p.2.1 :=
      Measurable.ite ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_snd))
        (C.measurable_S_C.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
        (C.measurable_f_C.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    exact hm2.stronglyMeasurable.integral_prod_right.measurable
  refine ⟨hm_outer.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1 + τ)
    (ae_of_all P_Z fun z ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun r ↦ by
    split_ifs; exacts [C.S_C_nonneg z r.1, C.f_C_nonneg z r.1])]
  exact (integrable_censoring_weight hτ C z).2

private lemma integral_censoring_weight_le {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (C : CensoringKernel d τ) (P_Z : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P_Z] :
    ∫ z, ∫ r : ℝ × Bool, (if r.2 then C.S_C z r.1 else C.f_C z r.1)
      ∂(censoredRefMeasure τ) ∂P_Z ≤ 1 + τ := by
  refine (integral_mono (integrable_censoring_weight_outer hτ C P_Z) (integrable_const (1 + τ))
    fun z ↦ (integrable_censoring_weight hτ C z).2).trans_eq ?_
  simp

private lemma pfHellingerDist_le_of_sup_close {d : ℕ} {τ B M_h M_m : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B) (C : CensoringKernel d τ)
    (P_Z : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_Z]
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    {h₁ h₂ : ℝ → ℝ} {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hτ : 0 ≤ τ)
    (hc₁ : ContinuousOn h₁ (Set.Icc 0 τ)) (hc₂ : ContinuousOn h₂ (Set.Icc 0 τ))
    (hm₁_c : ContinuousOn m₁ (unitCovariateBox d))
    (hm₂_c : ContinuousOn m₂ (unitCovariateBox d))
    (hMh₁ : ∀ t ∈ Set.Icc 0 τ, |h₁ t| ≤ M_h) (hMh₂ : ∀ t ∈ Set.Icc 0 τ, |h₂ t| ≤ M_h)
    (hMm₁ : ∀ z ∈ unitCovariateBox d, |m₁ z| ≤ M_m)
    (hMm₂ : ∀ z ∈ unitCovariateBox d, |m₂ z| ≤ M_m) (hB : τ * Real.exp (M_h + M_m) ≤ B)
    {δ_h δ_m : ℝ} (hδh : ∀ t ∈ Set.Icc 0 τ, |h₁ t - h₂ t| ≤ δ_h)
    (hδm : ∀ z ∈ unitCovariateBox d, |m₁ z - m₂ z| ≤ δ_m) :
    pfHellingerDist F C P_Z h₁ m₁ θ₀ h₂ m₂ θ₀ ≤
      Real.sqrt (1 + τ) *
        ((1 / 2 : ℝ) * Real.exp (pfLogLikBound (condGBound hG) M_h M_m / 2) *
          pfLipConst τ M_h M_m (condGBound hG) * (δ_h + δ_m)) := by
  set L : ℝ := (1 / 2 : ℝ) * Real.exp (pfLogLikBound (condGBound hG) M_h M_m / 2) *
    pfLipConst τ M_h M_m (condGBound hG) * (δ_h + δ_m)
  have hL0 : 0 ≤ L := by
    have hδh0 : 0 ≤ δ_h := (abs_nonneg _).trans (hδh 0 ⟨le_rfl, hτ⟩)
    have hδm0 : 0 ≤ δ_m :=
      (abs_nonneg _).trans (hδm 0 (mem_unitCovariateBox_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩))
    have hC0 : 0 ≤ condGBound hG := condGBound_nonneg hG
    have hlip0 : 0 < pfLipConst τ M_h M_m (condGBound hG) := pfLipConst_pos hτ hC0
    positivity
  have hg (h : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ)
      (hMh : ∀ t ∈ Set.Icc 0 τ, |h t| ≤ M_h)
      (hMm : ∀ z ∈ unitCovariateBox d, |m z| ≤ M_m) :
      ∀ z ∈ unitCovariateBox d,
        ContinuousOn (F.g θ₀) (Set.Icc 0 (Real.exp (m z) * pfCumBaseHazard h τ)) :=
    fun z hzm ↦ continuousOn_g_pfCumBaseHazard_of_condG hG hθ₀ hτ
      (fun t ht ↦ (le_abs_self _).trans (hMh t ht))
      (fun y hy ↦ (le_abs_self _).trans (hMm y hy)) hB hzm
  rw [pfHellingerDist_eq_sqrt_integral_sq F C hτ P_Z hθ₀ hθ₀ hz hc₁ hc₂
    (hg h₁ m₁ hMh₁ hMm₁) (hg h₂ m₂ hMh₂ hMm₂)]
  have hpt : ∀ z ∈ unitCovariateBox d, ∀ r ∈ Set.Icc 0 τ ×ˢ (Set.univ : Set Bool),
      (√(pfCondDensity F C h₁ m₁ θ₀ z r) - √(pfCondDensity F C h₂ m₂ θ₀ z r)) ^ 2 ≤
        L ^ 2 * (if r.2 then C.S_C z r.1 else C.f_C z r.1) := fun z hzm r hr ↦ by
    let w : ℝ := if r.2 then C.S_C z r.1 else C.f_C z r.1
    have hw0 : 0 ≤ w := by dsimp [w]; split_ifs; exacts [C.S_C_nonneg z r.1, C.f_C_nonneg z r.1]
    have hobs : (r, z) ∈ obsSupport d τ := mem_obsSupport_iff.mpr ⟨hr.1, hzm⟩
    have hsub := abs_exp_half_pfLogLik_sub_le hG hθ₀ hθ₀ hτ hc₁ hc₂ hMh₁ hMh₂ hMm₁ hMm₂ hB
      hδh hδm hobs
    simp only [sub_self, abs_zero, zero_add] at hsub
    have hrew : √(pfCondDensity F C h₁ m₁ θ₀ z r) - √(pfCondDensity F C h₂ m₂ θ₀ z r) =
        (Real.exp ((1 / 2 : ℝ) * pfLogLik F h₁ m₁ θ₀ (r, z)) -
          Real.exp ((1 / 2 : ℝ) * pfLogLik F h₂ m₂ θ₀ (r, z))) * √w := by
      rw [pfCondDensity_def, pfCondDensity_def, Real.sqrt_mul (Real.exp_pos _).le,
        Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, ← Real.exp_half, sub_mul]
      dsimp [w]; ring
    rw [hrew, mul_pow, Real.sq_sqrt hw0]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp hsub).1 (abs_le.mp hsub).2) hw0
  have hint_w : Integrable (fun z ↦ L ^ 2 * ∫ r : ℝ × Bool,
      (if r.2 then C.S_C z r.1 else C.f_C z r.1) ∂(censoredRefMeasure τ)) P_Z :=
    (integrable_censoring_weight_outer hτ C P_Z).const_mul (L ^ 2)
  have hpt_int : ∀ z ∈ unitCovariateBox d,
      (∫ r, (√(pfCondDensity F C h₁ m₁ θ₀ z r) - √(pfCondDensity F C h₂ m₂ θ₀ z r)) ^ 2
        ∂(censoredRefMeasure τ)) ≤
        L ^ 2 * ∫ r : ℝ × Bool, (if r.2 then C.S_C z r.1 else C.f_C z r.1)
          ∂(censoredRefMeasure τ) := fun z hzm ↦ by
    have hae1 : AEMeasurable (pfCondDensity F C h₁ m₁ θ₀ z) (censoredRefMeasure τ) := by
      rw [show pfCondDensity F C h₁ m₁ θ₀ z = fnCondDensity F C (fun p ↦ h₁ p.1 + m₁ p.2) θ₀ z
        from funext (pfCondDensity_eq_fnCondDensity F C h₁ m₁ θ₀ z)]
      refine aemeasurable_fnCondDensity F C hθ₀ hτ z
        (hc₁.add continuousOn_const : ContinuousOn (fun s ↦ h₁ s + m₁ z) (Set.Icc 0 τ)) ?_
      simpa only [← pfCumBaseHazard_mul_eq_fnCumHazard] using hg h₁ m₁ hMh₁ hMm₁ z hzm
    have hae2 : AEMeasurable (pfCondDensity F C h₂ m₂ θ₀ z) (censoredRefMeasure τ) := by
      rw [show pfCondDensity F C h₂ m₂ θ₀ z = fnCondDensity F C (fun p ↦ h₂ p.1 + m₂ p.2) θ₀ z
        from funext (pfCondDensity_eq_fnCondDensity F C h₂ m₂ θ₀ z)]
      refine aemeasurable_fnCondDensity F C hθ₀ hτ z
        (hc₂.add continuousOn_const : ContinuousOn (fun s ↦ h₂ s + m₂ z) (Set.Icc 0 τ)) ?_
      simpa only [← pfCumBaseHazard_mul_eq_fnCumHazard] using hg h₂ m₂ hMh₂ hMm₂ z hzm
    have hw_int : Integrable (fun r : ℝ × Bool ↦ if r.2 then C.S_C z r.1 else C.f_C z r.1)
        (censoredRefMeasure τ) := (integrable_censoring_weight hτ C z).1
    have hae_supp : ∀ᵐ r ∂(censoredRefMeasure τ), r ∈ Set.Icc 0 τ ×ˢ (Set.univ : Set Bool) := by
      filter_upwards [censoredRefMeasure_def τ ▸
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with r hr
      exact ⟨hr, ⟨⟩⟩
    have hl_int : Integrable (fun r ↦ (√(pfCondDensity F C h₁ m₁ θ₀ z r) -
        √(pfCondDensity F C h₂ m₂ θ₀ z r)) ^ 2) (censoredRefMeasure τ) :=
      (hw_int.const_mul (L ^ 2)).mono'
        (((hae1.sqrt.sub hae2.sqrt).pow_const 2).aestronglyMeasurable)
        (hae_supp.mono fun r hr ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z hzm r hr)
    rw [← integral_const_mul]
    exact integral_mono_ae hl_int (hw_int.const_mul (L ^ 2))
      (hae_supp.mono fun r hr ↦ hpt z hzm r hr)
  have hint_l : Integrable (fun z ↦ ∫ r,
      (√(pfCondDensity F C h₁ m₁ θ₀ z r) - √(pfCondDensity F C h₂ m₂ θ₀ z r)) ^ 2
        ∂(censoredRefMeasure τ)) P_Z := by
    have hm_cd : Measurable fun q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) ↦
        (√(Real.exp ((obsSupport d τ).indicator (pfLogLik F h₁ m₁ θ₀) (q.2, q.1)) *
          if q.2.2 then C.S_C q.1 q.2.1 else C.f_C q.1 q.2.1) -
         √(Real.exp ((obsSupport d τ).indicator (pfLogLik F h₂ m₂ θ₀) (q.2, q.1)) *
          if q.2.2 then C.S_C q.1 q.2.1 else C.f_C q.1 q.2.1)) ^ 2 := by
      have hm1 := measurable_indicator_obsSupport_pfLogLik F hθ₀ hτ hc₁ hm₁_c
        (hg h₁ m₁ hMh₁ hMm₁)
      have hm2 := measurable_indicator_obsSupport_pfLogLik F hθ₀ hτ hc₂ hm₂_c
        (hg h₂ m₂ hMh₂ hMm₂)
      have hbt : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) | q.2.2 = true} :=
        (measurableSet_singleton true).preimage (measurable_snd.comp measurable_snd)
      have hproj : Measurable fun q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) ↦ (q.1, q.2.1) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have hw : Measurable fun q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) ↦
          if q.2.2 then C.S_C q.1 q.2.1 else C.f_C q.1 q.2.1 :=
        Measurable.ite hbt (C.measurable_S_C.comp hproj) (C.measurable_f_C.comp hproj)
      have hswap : Measurable fun q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) ↦ (q.2, q.1) :=
        measurable_snd.prodMk measurable_fst
      exact ((Real.continuous_sqrt.measurable.comp
        ((Real.continuous_exp.measurable.comp (hm1.comp hswap)).mul hw)).sub
        (Real.continuous_sqrt.measurable.comp
        ((Real.continuous_exp.measurable.comp (hm2.comp hswap)).mul hw))).pow_const 2
    have hae_z : (fun z ↦ ∫ r, (√(Real.exp ((obsSupport d τ).indicator
          (pfLogLik F h₁ m₁ θ₀) (r, z)) * if r.2 then C.S_C z r.1 else C.f_C z r.1) -
         √(Real.exp ((obsSupport d τ).indicator
          (pfLogLik F h₂ m₂ θ₀) (r, z)) * if r.2 then C.S_C z r.1 else C.f_C z r.1)) ^ 2
        ∂(censoredRefMeasure τ)) =ᵐ[P_Z] fun z ↦ ∫ r,
        (√(pfCondDensity F C h₁ m₁ θ₀ z r) - √(pfCondDensity F C h₂ m₂ θ₀ z r)) ^ 2
          ∂(censoredRefMeasure τ) := by
      filter_upwards [hz] with z hzm
      refine integral_congr_ae ?_
      filter_upwards [censoredRefMeasure_def τ ▸
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with r hr1
      have hmem : (r, z) ∈ obsSupport d τ := mem_obsSupport_iff.mpr ⟨hr1, hzm⟩
      simp only [Set.indicator_of_mem hmem, pfCondDensity_def]
    exact hint_w.mono' (hm_cd.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.congr
      hae_z) (hz.mono fun z hzm ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hpt_int z hzm)
  have hint_le : (∫ z, ∫ r,
      (√(pfCondDensity F C h₁ m₁ θ₀ z r) - √(pfCondDensity F C h₂ m₂ θ₀ z r)) ^ 2
        ∂(censoredRefMeasure τ) ∂P_Z) ≤ L ^ 2 * (1 + τ) := by
    calc (∫ z, ∫ r,
          (√(pfCondDensity F C h₁ m₁ θ₀ z r) - √(pfCondDensity F C h₂ m₂ θ₀ z r)) ^ 2
            ∂(censoredRefMeasure τ) ∂P_Z)
        ≤ ∫ z, L ^ 2 * ∫ r, (if r.2 then C.S_C z r.1 else C.f_C z r.1)
            ∂(censoredRefMeasure τ) ∂P_Z :=
          integral_mono_ae hint_l hint_w (hz.mono fun z hzm ↦ hpt_int z hzm)
      _ = L ^ 2 * ∫ z, ∫ r, (if r.2 then C.S_C z r.1 else C.f_C z r.1)
            ∂(censoredRefMeasure τ) ∂P_Z := integral_const_mul _ _
      _ ≤ L ^ 2 * (1 + τ) :=
          mul_le_mul_of_nonneg_left (integral_censoring_weight_le hτ C P_Z) (sq_nonneg L)
  calc √(∫ z, ∫ r,
        (√(pfCondDensity F C h₁ m₁ θ₀ z r) - √(pfCondDensity F C h₂ m₂ θ₀ z r)) ^ 2
          ∂(censoredRefMeasure τ) ∂P_Z)
      ≤ √(L ^ 2 * (1 + τ)) := Real.sqrt_le_sqrt hint_le
    _ = √(1 + τ) * L := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0, mul_comm]

private lemma fnHellingerDist_le_of_sup_close {d : ℕ} {τ B M_ν : ℝ} {Θ : Set ℝ}
    {F : FrailtyFamily Θ} (hG : CondG F B) (C : CensoringKernel d τ)
    (P_Z : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_Z]
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d)
    {ν₁ ν₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hτ : 0 ≤ τ)
    (hc₁ : ContinuousOn ν₁ (jointBox d τ)) (hc₂ : ContinuousOn ν₂ (jointBox d τ))
    (hMν₁ : ∀ p ∈ jointBox d τ, |ν₁ p| ≤ M_ν) (hMν₂ : ∀ p ∈ jointBox d τ, |ν₂ p| ≤ M_ν)
    (hB : τ * Real.exp M_ν ≤ B) {δ_ν : ℝ} (hδν : ∀ p ∈ jointBox d τ, |ν₁ p - ν₂ p| ≤ δ_ν) :
    fnHellingerDist F C P_Z ν₁ θ₀ ν₂ θ₀ ≤
      Real.sqrt (1 + τ) *
        ((1 / 2 : ℝ) * Real.exp (fnLogLikBound (condGBound hG) M_ν / 2) *
          fnLipConst τ M_ν (condGBound hG) * δ_ν) := by
  set L : ℝ := (1 / 2 : ℝ) * Real.exp (fnLogLikBound (condGBound hG) M_ν / 2) *
    fnLipConst τ M_ν (condGBound hG) * δ_ν
  have hL0 : 0 ≤ L := by
    have hδν0 : 0 ≤ δ_ν := (abs_nonneg _).trans (hδν (0, 0) (mem_jointBox_iff.mpr
      ⟨⟨le_rfl, hτ⟩, mem_unitCovariateBox_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩))
    have hC0 : 0 ≤ condGBound hG := condGBound_nonneg hG
    have hlip0 : 0 < fnLipConst τ M_ν (condGBound hG) := fnLipConst_pos hτ hC0
    positivity
  have hc_slice (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hc : ContinuousOn ν (jointBox d τ)) :
      ∀ z ∈ unitCovariateBox d, ContinuousOn (fun s ↦ ν (s, z)) (Set.Icc 0 τ) :=
    fun z hz' ↦ hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs ↦ mem_jointBox_iff.mpr ⟨hs, hz'⟩)
  have hg (ν : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (hMν : ∀ p ∈ jointBox d τ, |ν p| ≤ M_ν) :
      ∀ z ∈ unitCovariateBox d,
        ContinuousOn (F.g θ₀) (Set.Icc 0 (fnCumHazard ν τ z)) :=
    fun z hzm ↦ continuousOn_g_fnCumHazard_of_condG hG hθ₀ hτ
      (fun p hp ↦ (le_abs_self _).trans (hMν p hp)) hB hzm
  rw [fnHellingerDist_eq_sqrt_integral_sq F C hτ P_Z hθ₀ hθ₀ hz
    (hc_slice ν₁ hc₁) (hc_slice ν₂ hc₂) (hg ν₁ hMν₁) (hg ν₂ hMν₂)]
  have hpt : ∀ z ∈ unitCovariateBox d, ∀ r ∈ Set.Icc 0 τ ×ˢ (Set.univ : Set Bool),
      (√(fnCondDensity F C ν₁ θ₀ z r) - √(fnCondDensity F C ν₂ θ₀ z r)) ^ 2 ≤
        L ^ 2 * (if r.2 then C.S_C z r.1 else C.f_C z r.1) := fun z hzm r hr ↦ by
    let w : ℝ := if r.2 then C.S_C z r.1 else C.f_C z r.1
    have hw0 : 0 ≤ w := by dsimp [w]; split_ifs; exacts [C.S_C_nonneg z r.1, C.f_C_nonneg z r.1]
    have hobs : (r, z) ∈ obsSupport d τ := mem_obsSupport_iff.mpr ⟨hr.1, hzm⟩
    have hsub := abs_exp_half_fnLogLik_sub_le hG hθ₀ hθ₀ hτ
      (hc_slice ν₁ hc₁) (hc_slice ν₂ hc₂) hMν₁ hMν₂ hB hδν hobs
    simp only [sub_self, abs_zero, zero_add] at hsub
    have hrew : √(fnCondDensity F C ν₁ θ₀ z r) - √(fnCondDensity F C ν₂ θ₀ z r) =
        (Real.exp ((1 / 2 : ℝ) * fnLogLik F ν₁ θ₀ (r, z)) -
          Real.exp ((1 / 2 : ℝ) * fnLogLik F ν₂ θ₀ (r, z))) * √w := by
      rw [fnCondDensity_def, fnCondDensity_def, Real.sqrt_mul (Real.exp_pos _).le,
        Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, ← Real.exp_half, sub_mul]
      dsimp [w]; ring
    rw [hrew, mul_pow, Real.sq_sqrt hw0]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp hsub).1 (abs_le.mp hsub).2) hw0
  have hint_w : Integrable (fun z ↦ L ^ 2 * ∫ r : ℝ × Bool,
      (if r.2 then C.S_C z r.1 else C.f_C z r.1) ∂(censoredRefMeasure τ)) P_Z :=
    (integrable_censoring_weight_outer hτ C P_Z).const_mul (L ^ 2)
  have hpt_int : ∀ z ∈ unitCovariateBox d,
      (∫ r, (√(fnCondDensity F C ν₁ θ₀ z r) - √(fnCondDensity F C ν₂ θ₀ z r)) ^ 2
        ∂(censoredRefMeasure τ)) ≤
        L ^ 2 * ∫ r : ℝ × Bool, (if r.2 then C.S_C z r.1 else C.f_C z r.1)
          ∂(censoredRefMeasure τ) := fun z hzm ↦ by
    have hae1 : AEMeasurable (fnCondDensity F C ν₁ θ₀ z) (censoredRefMeasure τ) :=
      aemeasurable_fnCondDensity F C hθ₀ hτ z (hc_slice ν₁ hc₁ z hzm) (hg ν₁ hMν₁ z hzm)
    have hae2 : AEMeasurable (fnCondDensity F C ν₂ θ₀ z) (censoredRefMeasure τ) :=
      aemeasurable_fnCondDensity F C hθ₀ hτ z (hc_slice ν₂ hc₂ z hzm) (hg ν₂ hMν₂ z hzm)
    have hw_int : Integrable (fun r : ℝ × Bool ↦ if r.2 then C.S_C z r.1 else C.f_C z r.1)
        (censoredRefMeasure τ) := (integrable_censoring_weight hτ C z).1
    have hae_supp : ∀ᵐ r ∂(censoredRefMeasure τ), r ∈ Set.Icc 0 τ ×ˢ (Set.univ : Set Bool) := by
      filter_upwards [censoredRefMeasure_def τ ▸
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with r hr
      exact ⟨hr, ⟨⟩⟩
    have hl_int : Integrable (fun r ↦ (√(fnCondDensity F C ν₁ θ₀ z r) -
        √(fnCondDensity F C ν₂ θ₀ z r)) ^ 2) (censoredRefMeasure τ) :=
      (hw_int.const_mul (L ^ 2)).mono'
        (((hae1.sqrt.sub hae2.sqrt).pow_const 2).aestronglyMeasurable)
        (hae_supp.mono fun r hr ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z hzm r hr)
    rw [← integral_const_mul]
    exact integral_mono_ae hl_int (hw_int.const_mul (L ^ 2))
      (hae_supp.mono fun r hr ↦ hpt z hzm r hr)
  have hint_l : Integrable (fun z ↦ ∫ r,
      (√(fnCondDensity F C ν₁ θ₀ z r) - √(fnCondDensity F C ν₂ θ₀ z r)) ^ 2
        ∂(censoredRefMeasure τ)) P_Z := by
    have hm_cd : Measurable fun q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) ↦
        (√(Real.exp ((obsSupport d τ).indicator (fnLogLik F ν₁ θ₀) (q.2, q.1)) *
          if q.2.2 then C.S_C q.1 q.2.1 else C.f_C q.1 q.2.1) -
         √(Real.exp ((obsSupport d τ).indicator (fnLogLik F ν₂ θ₀) (q.2, q.1)) *
          if q.2.2 then C.S_C q.1 q.2.1 else C.f_C q.1 q.2.1)) ^ 2 := by
      have hm1 := measurable_indicator_obsSupport_fnLogLik F hθ₀ hτ hc₁ (hg ν₁ hMν₁)
      have hm2 := measurable_indicator_obsSupport_fnLogLik F hθ₀ hτ hc₂ (hg ν₂ hMν₂)
      have hbt : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) | q.2.2 = true} :=
        (measurableSet_singleton true).preimage (measurable_snd.comp measurable_snd)
      have hproj : Measurable fun q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) ↦ (q.1, q.2.1) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have hw : Measurable fun q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) ↦
          if q.2.2 then C.S_C q.1 q.2.1 else C.f_C q.1 q.2.1 :=
        Measurable.ite hbt (C.measurable_S_C.comp hproj) (C.measurable_f_C.comp hproj)
      have hswap : Measurable fun q : EuclideanSpace ℝ (Fin d) × (ℝ × Bool) ↦ (q.2, q.1) :=
        measurable_snd.prodMk measurable_fst
      exact ((Real.continuous_sqrt.measurable.comp
        ((Real.continuous_exp.measurable.comp (hm1.comp hswap)).mul hw)).sub
        (Real.continuous_sqrt.measurable.comp
        ((Real.continuous_exp.measurable.comp (hm2.comp hswap)).mul hw))).pow_const 2
    have hae_z : (fun z ↦ ∫ r, (√(Real.exp ((obsSupport d τ).indicator
          (fnLogLik F ν₁ θ₀) (r, z)) * if r.2 then C.S_C z r.1 else C.f_C z r.1) -
         √(Real.exp ((obsSupport d τ).indicator
          (fnLogLik F ν₂ θ₀) (r, z)) * if r.2 then C.S_C z r.1 else C.f_C z r.1)) ^ 2
        ∂(censoredRefMeasure τ)) =ᵐ[P_Z] fun z ↦ ∫ r,
        (√(fnCondDensity F C ν₁ θ₀ z r) - √(fnCondDensity F C ν₂ θ₀ z r)) ^ 2
          ∂(censoredRefMeasure τ) := by
      filter_upwards [hz] with z hzm
      refine integral_congr_ae ?_
      filter_upwards [censoredRefMeasure_def τ ▸
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with r hr1
      have hmem : (r, z) ∈ obsSupport d τ := mem_obsSupport_iff.mpr ⟨hr1, hzm⟩
      simp only [Set.indicator_of_mem hmem, fnCondDensity_def]
    exact hint_w.mono' (hm_cd.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.congr
      hae_z) (hz.mono fun z hzm ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hpt_int z hzm)
  have hint_le : (∫ z, ∫ r,
      (√(fnCondDensity F C ν₁ θ₀ z r) - √(fnCondDensity F C ν₂ θ₀ z r)) ^ 2
        ∂(censoredRefMeasure τ) ∂P_Z) ≤ L ^ 2 * (1 + τ) := by
    calc (∫ z, ∫ r,
          (√(fnCondDensity F C ν₁ θ₀ z r) - √(fnCondDensity F C ν₂ θ₀ z r)) ^ 2
            ∂(censoredRefMeasure τ) ∂P_Z)
        ≤ ∫ z, L ^ 2 * ∫ r, (if r.2 then C.S_C z r.1 else C.f_C z r.1)
            ∂(censoredRefMeasure τ) ∂P_Z :=
          integral_mono_ae hint_l hint_w (hz.mono fun z hzm ↦ hpt_int z hzm)
      _ = L ^ 2 * ∫ z, ∫ r, (if r.2 then C.S_C z r.1 else C.f_C z r.1)
            ∂(censoredRefMeasure τ) ∂P_Z := integral_const_mul _ _
      _ ≤ L ^ 2 * (1 + τ) :=
          mul_le_mul_of_nonneg_left (integral_censoring_weight_le hτ C P_Z) (sq_nonneg L)
  calc √(∫ z, ∫ r,
        (√(fnCondDensity F C ν₁ θ₀ z r) - √(fnCondDensity F C ν₂ θ₀ z r)) ^ 2
          ∂(censoredRefMeasure τ) ∂P_Z)
      ≤ √(L ^ 2 * (1 + τ)) := Real.sqrt_le_sqrt hint_le
    _ = √(1 + τ) * L := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0, mul_comm]

/-- Explicit constant `C_PF_approx` for `d_PF(π_n ϕ₀, ϕ₀) ≤ C_PF_approx * n^(-β / (β + d))`. -/
def pfApproxRateConst (d β p : ℕ) (τ M M_h M_m C_G : ℝ) : ℝ :=
  Real.sqrt (1 + τ) *
    ((1 / 2 : ℝ) * Real.exp (pfLogLikBound C_G M_h M_m / 2) * pfLipConst τ M_h M_m C_G *
      (bsplineTaylorApproxErrorBound 1 β p (fun _ ↦ 0) (fun _ ↦ τ) M +
        bsplineTaylorApproxErrorBound d β p (fun _ ↦ -1) (fun _ ↦ 1) M))

theorem pfApproxRateConst_pos (d β p : ℕ) {τ M : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (M_h M_m C_G : ℝ) (hC : 0 ≤ C_G) :
    0 < pfApproxRateConst d β p τ M M_h M_m C_G := by
  have h1 := bsplineTaylorApproxErrorBound_pos 1 β p (fun _ ↦ 0) (fun _ ↦ τ) hM
  have h2 := bsplineTaylorApproxErrorBound_pos d β p (fun _ ↦ -1) (fun _ ↦ 1) hM
  have h3 := pfLipConst_pos hτ hC (M_h := M_h) (M_m := M_m)
  rw [pfApproxRateConst]; positivity

/-- **Appendix B.2 Lemma B.5 (`lem: pf_approx`)**: existence of neural sieve projections
`π_n h₀ ∈ pfTimeSieve p d β N τ M_h` and `π_n m₀ ∈ pfCovSieve p d β N M_m`
(`N = sieveGridSize n (β + d)`) with `d_PF(π_n h₀, π_n m₀, θ₀; h₀, m₀, θ₀) ≤ C * n^(-β / (β + d))`.
-/
theorem exists_pfSieve_approx_rate {d : ℕ} (hd : 1 ≤ d) {τ B M : ℝ} {Θ : Set ℝ} {β : ℕ}
    {h₀ : ℝ → ℝ} {m₀ : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hp : CondParamPF d τ Θ β M h₀ m₀ θ₀) {p : ℕ} {M_h M_m : ℝ}
    (hs : CondSievePF d τ β M p M_h M_m) {F : FrailtyFamily Θ} (hG : CondG F B)
    (hB : τ * Real.exp (M_h + M_m) ≤ B) (C : CensoringKernel d τ)
    (P_Z : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_Z]
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) {n : ℕ} (hn : 1 ≤ n) :
    let N := sieveGridSize n (β + d)
    ∃ (h_star : ℝ → ℝ) (m_star : EuclideanSpace ℝ (Fin d) → ℝ),
      h_star ∈ pfTimeSieve p d β N τ M_h ∧
      m_star ∈ pfCovSieve p d β N M_m ∧
      pfHellingerDist F C P_Z h_star m_star θ₀ h₀ m₀ θ₀ ≤
        pfApproxRateConst d β p τ M M_h M_m (condGBound hG) *
          (n : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) := by
  intro N
  have hN1 : 1 ≤ N := one_le_sieveGridSize n (β + d)
  have hp2 : 2 ≤ p := by have := hp.beta_pos; have := hs.p_ge; omega
  have hh0_cont : ContinuousOn (timeLift h₀) (euclidBox (fun _ : Fin 1 ↦ 0) (fun _ ↦ τ)) :=
    timeInterval_def τ ▸ continuousOn_timeLift_iff.mpr hp.h_cont
  have hh0_sob : MeasureTheory.MemSobolevBall β M
      (euclidBox (fun _ : Fin 1 ↦ 0) (fun _ ↦ τ)) (timeLift h₀) :=
    timeInterval_def τ ▸ hp.h_sobolev
  obtain ⟨g_h, hg_h_mem, hg_h_sob, hg_h_err⟩ :=
    exists_maskedReluPowEuclid_memSobolevBall_approx_of_continuousOn hs.p_ge le_rfl hp.beta_pos
      hN1 hp.M_nonneg (fun _ ↦ hp.tau_pos) hh0_cont hh0_sob
  obtain ⟨g_m, hg_m_mem, hg_m_sob, hg_m_err⟩ :=
    exists_maskedReluPowEuclid_memSobolevBall_approx_of_continuousOn hs.p_ge hd hp.beta_pos
      hN1 hp.M_nonneg (fun _ ↦ by norm_num) (unitCovariateBox_def d ▸ hp.m_cont)
      (unitCovariateBox_def d ▸ hp.m_sobolev)
  let h_star : ℝ → ℝ := fun t ↦ g_h (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
  have hh_star_lift : timeLift h_star = g_h := by
    ext x; simp only [timeLift_apply, h_star]
    congr 1; apply PiLp.ext; intro i; fin_cases i; rfl
  have hh_mem : h_star ∈ pfTimeSieve p d β N τ M_h :=
    ⟨g_h, hg_h_mem, fun _ _ ↦ rfl,
      hh_star_lift ▸ (timeInterval_def τ ▸ hg_h_sob.mono_radius hs.M_h_ge)⟩
  have hm_mem : g_m ∈ pfCovSieve p d β N M_m :=
    ⟨hg_m_mem, unitCovariateBox_def d ▸ hg_m_sob.mono_radius hs.M_m_ge⟩
  have hM_le_Mh : M ≤ M_h := by
    have hsb := bsplineTaylorSieveBound_apply 1 β p (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ τ) M
    have h1 : (1 : ℝ) ≤ 1 + ((p : ℝ) + 2) ^ 1 * ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ 1 *
        (2 * ((1 : ℕ) : ℝ) * (p : ℝ)) ^ β := le_add_of_nonneg_right (by positivity)
    have h2 : (1 : ℝ) ≤ ((1 + ∑ i : Fin 1, |(fun _ : Fin 1 ↦ τ) i - (0 : ℝ)|⁻¹) *
        (1 + ∑ i : Fin 1, |(fun _ : Fin 1 ↦ τ) i - (0 : ℝ)|)) ^ β :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)))
    have hM_le : M ≤ bsplineTaylorSieveBound 1 β p (fun _ ↦ 0) (fun _ ↦ τ) M := by
      rw [hsb]; exact le_mul_of_one_le_left hp.M_nonneg (one_le_mul_of_one_le_of_one_le h1 h2)
    exact hM_le.trans hs.M_h_ge
  have hM_le_Mm : M ≤ M_m := by
    have hsb := bsplineTaylorSieveBound_apply d β p (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ 1) M
    have h1 : (1 : ℝ) ≤ 1 + ((p : ℝ) + 2) ^ d * ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ d *
        (2 * (d : ℝ) * (p : ℝ)) ^ β := le_add_of_nonneg_right (by positivity)
    have h2 : (1 : ℝ) ≤ ((1 + ∑ i : Fin d, |(1 : ℝ) - (-1 : ℝ)|⁻¹) *
        (1 + ∑ i : Fin d, |(1 : ℝ) - (-1 : ℝ)|)) ^ β :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)))
    have hM_le : M ≤ bsplineTaylorSieveBound d β p (fun _ ↦ -1) (fun _ ↦ 1) M := by
      rw [hsb]; exact le_mul_of_one_le_left hp.M_nonneg (one_le_mul_of_one_le_of_one_le h1 h2)
    exact hM_le.trans hs.M_m_ge
  refine ⟨h_star, g_m, hh_mem, hm_mem, ?_⟩
  set C_err_h := bsplineTaylorApproxErrorBound 1 β p (fun _ ↦ 0) (fun _ ↦ τ) M
  set C_err_m := bsplineTaylorApproxErrorBound d β p (fun _ ↦ -1) (fun _ ↦ 1) M
  have hdist := pfHellingerDist_le_of_sup_close hG C P_Z hz hp.theta_mem hp.tau_pos.le
    (pfTimeSieve_continuousOn hp2 hh_mem) hp.h_cont
    (pfCovSieve_continuous hp2 hm_mem).continuousOn hp.m_cont
    (fun t ht ↦ pfTimeSieve_abs_le hp.tau_pos hp2 hh_mem ht)
    (fun t ht ↦ (hp.abs_h_le ht).trans hM_le_Mh)
    (fun z hzm ↦ pfCovSieve_abs_le hp2 hm_mem hzm)
    (fun z hzm ↦ (hp.abs_m_le hzm).trans hM_le_Mm) hB
    (δ_h := C_err_h * ((N : ℝ) ^ β)⁻¹) (δ_m := C_err_m * ((N : ℝ) ^ β)⁻¹)
    (fun t ht ↦ by
      rw [abs_sub_comm, ← div_eq_mul_inv]
      exact (hg_h_err (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
        (timeInterval_def τ ▸ mem_timeInterval_iff.mpr ht)).trans_eq' (by simp [h_star]))
    (fun z hzm ↦ by
      rw [abs_sub_comm, ← div_eq_mul_inv]
      exact hg_m_err z (unitCovariateBox_def d ▸ hzm))
  refine hdist.trans ?_
  have hnr := sieveGridSize_neg_pow_le_rpow_neg (n := n) (β := β) (k := β + d)
    hn (by have := hp.beta_pos; omega)
  have hpre0 : 0 ≤ Real.sqrt (1 + τ) *
      ((1 / 2 : ℝ) * Real.exp (pfLogLikBound (condGBound hG) M_h M_m / 2) *
        pfLipConst τ M_h M_m (condGBound hG)) := by
    have := condGBound_nonneg hG
    have := pfLipConst_pos hp.tau_pos.le (condGBound_nonneg hG) (M_h := M_h) (M_m := M_m)
    positivity
  have hsum0 : 0 ≤ C_err_h + C_err_m :=
    add_nonneg (bsplineTaylorApproxErrorBound_pos 1 β p _ _ hp.M_nonneg).le
      (bsplineTaylorApproxErrorBound_pos d β p _ _ hp.M_nonneg).le
  calc Real.sqrt (1 + τ) * ((1 / 2 : ℝ) * Real.exp (pfLogLikBound (condGBound hG) M_h M_m / 2) *
        pfLipConst τ M_h M_m (condGBound hG) *
        (C_err_h * ((N : ℝ) ^ β)⁻¹ + C_err_m * ((N : ℝ) ^ β)⁻¹))
      = (Real.sqrt (1 + τ) * ((1 / 2 : ℝ) * Real.exp (pfLogLikBound (condGBound hG) M_h M_m / 2) *
          pfLipConst τ M_h M_m (condGBound hG))) * ((C_err_h + C_err_m) * ((N : ℝ) ^ β)⁻¹) := by
          ring
    _ ≤ (Real.sqrt (1 + τ) * ((1 / 2 : ℝ) * Real.exp (pfLogLikBound (condGBound hG) M_h M_m / 2) *
          pfLipConst τ M_h M_m (condGBound hG))) *
          ((C_err_h + C_err_m) * (n : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnr hsum0) hpre0
    _ = pfApproxRateConst d β p τ M M_h M_m (condGBound hG) *
          (n : ℝ) ^ (-((β : ℝ) / ((β + d : ℕ) : ℝ))) := by
        rw [pfApproxRateConst]; ring

/-- Explicit constant `C_FN_approx` for `d_FN(π_n ψ₀, ψ₀) ≤ C_FN_approx * n^(-β / (β + d + 1))`. -/
def fnApproxRateConst (d β p : ℕ) (τ M M_ν C_G : ℝ) : ℝ :=
  Real.sqrt (1 + τ) *
    ((1 / 2 : ℝ) * Real.exp (fnLogLikBound C_G M_ν / 2) * fnLipConst τ M_ν C_G *
      bsplineTaylorApproxErrorBound (d + 1) β p
        (Fin.cons 0 (fun _ : Fin d ↦ -1)) (Fin.cons τ (fun _ : Fin d ↦ 1)) M)

theorem fnApproxRateConst_pos (d β p : ℕ) {τ M : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (M_ν C_G : ℝ) (hC : 0 ≤ C_G) :
    0 < fnApproxRateConst d β p τ M M_ν C_G := by
  have h1 := bsplineTaylorApproxErrorBound_pos (d + 1) β p
    (Fin.cons 0 (fun _ : Fin d ↦ -1)) (Fin.cons τ (fun _ : Fin d ↦ 1)) hM
  have h2 := fnLipConst_pos hτ hC (M_ν := M_ν)
  rw [fnApproxRateConst]; positivity

/-- **Appendix B.2 Lemma B.6 (`lem: fn_approx`)**: existence of neural sieve projection
`π_n ν₀ ∈ fnSieve p d β N τ M_ν` (`N = sieveGridSize n (β + d + 1)`)
with `d_FN(π_n ν₀, θ₀; ν₀, θ₀) ≤ C * n^(-β / (β + d + 1))`. -/
theorem exists_fnSieve_approx_rate (d : ℕ) {τ B M : ℝ} {Θ : Set ℝ} {β : ℕ}
    {ν₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : ℝ}
    (hp : CondParamFN d τ Θ β M ν₀ θ₀) {p : ℕ} {M_ν : ℝ}
    (hs : CondSieveFN d τ β M p M_ν) {F : FrailtyFamily Θ} (hG : CondG F B)
    (hB : τ * Real.exp M_ν ≤ B) (C : CensoringKernel d τ)
    (P_Z : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P_Z]
    (hz : ∀ᵐ z ∂P_Z, z ∈ unitCovariateBox d) {n : ℕ} (hn : 1 ≤ n) :
    let N := sieveGridSize n (β + d + 1)
    ∃ ν_star : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ν_star ∈ fnSieve p d β N τ M_ν ∧
      fnHellingerDist F C P_Z ν_star θ₀ ν₀ θ₀ ≤
        fnApproxRateConst d β p τ M M_ν (condGBound hG) *
          (n : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))) := by
  intro N
  have hN1 : 1 ≤ N := one_le_sieveGridSize n (β + d + 1)
  have hp2 : 2 ≤ p := by have := hp.beta_pos; have := hs.p_ge; omega
  have hab : ∀ i : Fin (d + 1), Fin.cons (α := fun _ ↦ ℝ) 0 (fun _ : Fin d ↦ -1) i <
      Fin.cons (α := fun _ ↦ ℝ) τ (fun _ : Fin d ↦ 1) i := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> [simpa using hp.tau_pos; simp]
  obtain ⟨g_ν, hg_ν_mem, hg_ν_sob, hg_ν_err⟩ :=
    exists_maskedReluPowEuclid_memSobolevBall_approx_of_continuousOn hs.p_ge (Nat.succ_pos d)
      hp.beta_pos hN1 hp.M_nonneg hab
      (jointBoxEuclid_def d τ ▸ continuousOn_jointLift_iff.mpr hp.nu_cont)
      (jointBoxEuclid_def d τ ▸ hp.nu_sobolev)
  let ν_star : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ g_ν (jointEquiv d q)
  have hν_star_lift : jointLift ν_star = g_ν := by
    ext y; simp [jointLift_apply, ν_star]
  have hν_mem : ν_star ∈ fnSieve p d β N τ M_ν :=
    ⟨g_ν, hg_ν_mem, fun _ _ ↦ rfl,
      hν_star_lift ▸ (jointBoxEuclid_def d τ ▸ hg_ν_sob.mono_radius hs.M_nu_ge)⟩
  have hM_le_Mν : M ≤ M_ν := by
    have hsb := bsplineTaylorSieveBound_apply (d + 1) β p
      (Fin.cons 0 (fun _ : Fin d ↦ -1)) (Fin.cons τ (fun _ : Fin d ↦ 1)) M
    have h1 : (1 : ℝ) ≤ 1 + ((p : ℝ) + 2) ^ (d + 1) *
        ((2 * ((p : ℝ) + 1)) ^ (p + 1)) ^ (d + 1) * (2 * ((d + 1 : ℕ) : ℝ) * (p : ℝ)) ^ β :=
      le_add_of_nonneg_right (by positivity)
    have h2 : (1 : ℝ) ≤ ((1 + ∑ i : Fin (d + 1),
        |(Fin.cons (α := fun _ ↦ ℝ) τ (fun _ : Fin d ↦ 1)) i -
          (Fin.cons (α := fun _ ↦ ℝ) 0 (fun _ : Fin d ↦ -1)) i|⁻¹) *
        (1 + ∑ i : Fin (d + 1),
        |(Fin.cons (α := fun _ ↦ ℝ) τ (fun _ : Fin d ↦ 1)) i -
          (Fin.cons (α := fun _ ↦ ℝ) 0 (fun _ : Fin d ↦ -1)) i|)) ^ β :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)))
    have hM_le : M ≤ bsplineTaylorSieveBound (d + 1) β p
        (Fin.cons 0 (fun _ : Fin d ↦ -1)) (Fin.cons τ (fun _ : Fin d ↦ 1)) M := by
      rw [hsb]; exact le_mul_of_one_le_left hp.M_nonneg (one_le_mul_of_one_le_of_one_le h1 h2)
    exact hM_le.trans hs.M_nu_ge
  refine ⟨ν_star, hν_mem, ?_⟩
  set C_err := bsplineTaylorApproxErrorBound (d + 1) β p
    (Fin.cons 0 (fun _ : Fin d ↦ -1)) (Fin.cons τ (fun _ : Fin d ↦ 1)) M
  have hdist := fnHellingerDist_le_of_sup_close hG C P_Z hz hp.theta_mem hp.tau_pos.le
    (fnSieve_continuousOn hp2 hν_mem) hp.nu_cont
    (fun q hqm ↦ fnSieve_abs_le hp.tau_pos hp2 hν_mem hqm)
    (fun q hqm ↦ (hp.abs_nu_le hqm).trans hM_le_Mν) hB
    (δ_ν := C_err * ((N : ℝ) ^ β)⁻¹) fun q hqm ↦ by
      rw [abs_sub_comm, ← div_eq_mul_inv]
      exact (hg_ν_err (jointEquiv d q)
        (jointBoxEuclid_def d τ ▸ jointEquiv_mem_jointBoxEuclid_iff.mpr hqm)).trans_eq'
        (by simp [ν_star])
  refine hdist.trans ?_
  have hnr := sieveGridSize_neg_pow_le_rpow_neg (n := n) (β := β) (k := β + d + 1)
    hn (by omega)
  have hpre0 : 0 ≤ Real.sqrt (1 + τ) *
      ((1 / 2 : ℝ) * Real.exp (fnLogLikBound (condGBound hG) M_ν / 2) *
        fnLipConst τ M_ν (condGBound hG)) * C_err := by
    have := condGBound_nonneg hG
    have := fnLipConst_pos hp.tau_pos.le (condGBound_nonneg hG) (M_ν := M_ν)
    have := bsplineTaylorApproxErrorBound_pos (d + 1) β p
      (Fin.cons 0 (fun _ : Fin d ↦ -1)) (Fin.cons τ (fun _ : Fin d ↦ 1)) hp.M_nonneg
    positivity
  calc Real.sqrt (1 + τ) * ((1 / 2 : ℝ) * Real.exp (fnLogLikBound (condGBound hG) M_ν / 2) *
        fnLipConst τ M_ν (condGBound hG) * (C_err * ((N : ℝ) ^ β)⁻¹))
      = (Real.sqrt (1 + τ) * ((1 / 2 : ℝ) * Real.exp (fnLogLikBound (condGBound hG) M_ν / 2) *
          fnLipConst τ M_ν (condGBound hG)) * C_err) * ((N : ℝ) ^ β)⁻¹ := by ring
    _ ≤ (Real.sqrt (1 + τ) * ((1 / 2 : ℝ) * Real.exp (fnLogLikBound (condGBound hG) M_ν / 2) *
          fnLipConst τ M_ν (condGBound hG)) * C_err) *
          (n : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hnr hpre0
    _ = fnApproxRateConst d β p τ M M_ν (condGBound hG) *
          (n : ℝ) ^ (-((β : ℝ) / ((β + d + 1 : ℕ) : ℝ))) := by
        rw [fnApproxRateConst]; ring

end SieveApproximation

end Papers.arxiv_2303_10358

end
