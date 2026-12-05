module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2301_04430.Model

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# NAC-FL Planar Geometry, Online Recurrences, and Concrete QSGD / BTD Models

Planar Fluid-Frank-Wolfe (FFW) geometry, online NAC-FL recurrences, and concrete Section IV
models (Alistarh-style QSGD stochastic quantization, vector and scalar AR(1) bit-transmission-delay
processes with asymptotic variance `1 / (1 - a')^2`, max-client round duration, and Fixed-Bit /
Fixed-Error policies) of `arXiv:2301.04430v1` under standard Lean axioms.

## Main declarations

- **Planar FFW geometry**: `pairDot`, `pairNorm`, `prodObj`, `gradProdObj`, `feasibleSet`,
  `convFeasibleSet`, `thickenedConvFeasible`, `fwGap`, `IsFFWFixedPoint`.
- **NAC-FL recurrences**: `nacflRunningAvg`, `nacflRunningUpdate`, `nacflStepObj`, `nacflIter`,
  `nacflIterFixed`, `nacfl_higher_congestion_higher_compression`.
- **Concrete QSGD and BTD models**: `qsgdFileSize`, `qsgdLevels`, `qsgdCoordQuant`, `qsgdMeasure`,
  `qsgdQuantizer`, `isUnbiasedCompressor_qsgdQuantizer`, `ar1Process`, `btdProcess`,
  `scalarAr1Process`, `tendsto_scalarAr1_asymptoticVariance`, `maxClientRoundDuration`,
  `fixedBitPolicy`, `IsFixedErrorChoice`.

## Source correspondence

- `algo:gradient-based`, `eq:nac-fl-1`, `eq:feasible_set`, `eq:offline_opt`, `eq:FW_update`
  (`main.tex` L498–600): `feasibleSet`, `convFeasibleSet`, `thickenedConvFeasible`, `fwGap`,
  `IsFFWFixedPoint`, `nacflRunningAvg`, `nacflRunningUpdate`, `nacflStepObj`, `nacflIter`,
  `nacflIterFixed`, `nacfl_higher_congestion_higher_compression`.
- `ssec:compression_model`, `eq:stochastic_quantization` (`main.tex` L704–718): `qsgdFileSize`,
  `qsgdLevels`, `qsgdCoordQuant`, `qsgdMeasure`, `qsgdQuantizer`,
  `isUnbiasedCompressor_qsgdQuantizer`.
- `eq:autoregressive_evolution`, `eq:scalar_ar` (`main.tex` L719–769, L842–852): `ar1Process`,
  `btdProcess`, `scalarAr1Process`, `tendsto_scalarAr1_asymptoticVariance`,
  `maxClientRoundDuration`, `fixedBitPolicy`, `IsFixedErrorChoice`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Planar Euclidean Geometry, Feasible Set `V_ε`, FFW Gap, and NAC-FL Recurrences -/

/-- Explicit Euclidean dot product `u.1 * v.1 + u.2 * v.2` on `ℝ × ℝ`. -/
def pairDot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2
theorem pairDot_def (u v : ℝ × ℝ) : pairDot u v = u.1 * v.1 + u.2 * v.2 := rfl
@[simp, grind =] theorem pairDot_apply (u v : ℝ × ℝ) : pairDot u v = u.1 * v.1 + u.2 * v.2 := rfl
theorem pairDot_comm (u v : ℝ × ℝ) : pairDot u v = pairDot v u := by simp [pairDot_apply]; ring
theorem pairDot_add_right (u v w : ℝ × ℝ) : pairDot u (v + w) = pairDot u v + pairDot u w := by
  simp only [pairDot_apply, Prod.fst_add, Prod.snd_add]; ring
theorem pairDot_sub_right (u v w : ℝ × ℝ) : pairDot u (v - w) = pairDot u v - pairDot u w := by
  simp only [pairDot_apply, Prod.fst_sub, Prod.snd_sub]; ring
theorem pairDot_smul_right (u : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) :
    pairDot u (c • v) = c * pairDot u v := by
  simp only [pairDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Explicit Euclidean 2-norm `√(u.1^2 + u.2^2)` on `ℝ × ℝ`. -/
def pairNorm (u : ℝ × ℝ) : ℝ := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
theorem pairNorm_def (u : ℝ × ℝ) : pairNorm u = Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := rfl
@[simp, grind =] theorem pairNorm_zero : pairNorm (0 : ℝ × ℝ) = 0 := by simp [pairNorm_def]
theorem pairNorm_nonneg (u : ℝ × ℝ) : 0 ≤ pairNorm u := Real.sqrt_nonneg _
theorem pairNorm_sq (u : ℝ × ℝ) : pairNorm u ^ 2 = u.1 ^ 2 + u.2 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
@[simp, grind =] theorem pairNorm_eq_zero_iff {u : ℝ × ℝ} : pairNorm u = 0 ↔ u = 0 := by
  rw [pairNorm_def, Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact ⟨fun h ↦ Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg u.1, sq_nonneg u.2]))
    (sq_eq_zero_iff.mp (by linarith [sq_nonneg u.1, sq_nonneg u.2])), fun h ↦ by simp [h]⟩
theorem pairNorm_smul (c : ℝ) (u : ℝ × ℝ) : pairNorm (c • u) = |c| * pairNorm u := by
  rw [pairNorm_def, pairNorm_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    show (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
theorem pairNorm_sub_comm (u v : ℝ × ℝ) : pairNorm (u - v) = pairNorm (v - u) := by
  rw [pairNorm_def, pairNorm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub]
  congr 1; ring
theorem abs_pairDot_le (u v : ℝ × ℝ) : |pairDot u v| ≤ pairNorm u * pairNorm v := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (pairNorm_nonneg u) (pairNorm_nonneg v))
  rw [mul_pow, pairNorm_sq, pairNorm_sq, pairDot_apply]
  nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
theorem pairNorm_add_le (u v : ℝ × ℝ) : pairNorm (u + v) ≤ pairNorm u + pairNorm v := by
  refine le_of_sq_le_sq ?_ (add_nonneg (pairNorm_nonneg u) (pairNorm_nonneg v))
  rw [pairNorm_sq, add_sq, pairNorm_sq, pairNorm_sq, Prod.fst_add, Prod.snd_add]
  have hcs := (abs_le.mp (abs_pairDot_le u v)).2; rw [pairDot_apply] at hcs; nlinarith
theorem norm_le_pairNorm (u : ℝ × ℝ) : ‖u‖ ≤ pairNorm u := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_abs u.1, sq_nonneg u.2]),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg u.1, sq_abs u.2])⟩
theorem pairNorm_le_sqrt_two_mul_norm (u : ℝ × ℝ) : pairNorm u ≤ Real.sqrt 2 * ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), pairNorm_def]
  have h1 : u.1 ^ 2 ≤ ‖u‖ ^ 2 := sq_abs u.1 ▸ pow_le_pow_left₀ (abs_nonneg _)
    (Real.norm_eq_abs u.1 ▸ (Prod.norm_def u ▸ le_max_left _ _)) 2
  have h2 : u.2 ^ 2 ≤ ‖u‖ ^ 2 := sq_abs u.2 ▸ pow_le_pow_left₀ (abs_nonneg _)
    (Real.norm_eq_abs u.2 ▸ (Prod.norm_def u ▸ le_max_right _ _)) 2
  exact Real.sqrt_le_sqrt (by linarith)
theorem continuous_pairNorm : Continuous pairNorm :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

/-- Planar product objective `H(r, d) = r * d`. -/
def prodObj (x : ℝ × ℝ) : ℝ := x.1 * x.2
theorem prodObj_def (x : ℝ × ℝ) : prodObj x = x.1 * x.2 := rfl
@[simp, grind =] theorem prodObj_apply (x : ℝ × ℝ) : prodObj x = x.1 * x.2 := rfl

/-- Euclidean gradient `∇H(r, d) = (d, r)` of `prodObj`. -/
def gradProdObj (x : ℝ × ℝ) : ℝ × ℝ := (x.2, x.1)
theorem gradProdObj_def (x : ℝ × ℝ) : gradProdObj x = (x.2, x.1) := rfl
@[simp, grind =] theorem gradProdObj_apply (x : ℝ × ℝ) : gradProdObj x = (x.2, x.1) := rfl
theorem continuous_prodObj : Continuous prodObj := continuous_fst.mul continuous_snd
theorem continuous_gradProdObj : Continuous gradProdObj := continuous_snd.prodMk continuous_fst
theorem prodObj_add (x δ : ℝ × ℝ) :
    prodObj (x + δ) = prodObj x + pairDot (gradProdObj x) δ + δ.1 * δ.2 := by
  simp only [prodObj_apply, gradProdObj_apply, pairDot_apply, Prod.fst_add, Prod.snd_add]; ring
theorem abs_prodObj_sub_pairDot_le (x y : ℝ × ℝ) :
    |prodObj y - prodObj x - pairDot (gradProdObj x) (y - x)| ≤
      (1 / 2 : ℝ) * pairNorm (y - x) ^ 2 := by
  rw [show prodObj y - prodObj x - pairDot (gradProdObj x) (y - x) = (y.1 - x.1) * (y.2 - x.2) by
    simp only [prodObj_apply, gradProdObj_apply, pairDot_apply, Prod.fst_sub, Prod.snd_sub]; ring,
    pairNorm_sq, Prod.fst_sub, Prod.snd_sub]
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg ((y.1 - x.1) + (y.2 - x.2)),
    sq_nonneg ((y.1 - x.1) - (y.2 - x.2))]
theorem HasDerivAt.prodObj {x : ℝ → ℝ × ℝ} {x' : ℝ × ℝ} {s : ℝ} (hx : HasDerivAt x x' s) :
    HasDerivAt (fun t ↦ prodObj (x t)) (pairDot (gradProdObj (x s)) x') s := by
  have hx1 : HasDerivAt (fun t ↦ (x t).1) x'.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hx
  have hx2 : HasDerivAt (fun t ↦ (x t).2) x'.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hx
  have hmul : HasDerivAt (fun t ↦ (x t).1 * (x t).2) (x'.1 * (x s).2 + (x s).1 * x'.2) s :=
    hx1.mul hx2
  exact hmul.congr_deriv (by simp only [gradProdObj_apply, pairDot_apply]; ring)

section FeasibleDefs
variable {C : Type*} [Fintype C] {m : ℕ}

/-- Feasible expectation set `V_ε` achieved by deterministic stationary policies. -/
def feasibleSet (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ π, IsStationaryPolicy q_max π ∧ p = (tildeR N h μ π, tildeD d_dur μ π)}
theorem feasibleSet_def (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) : feasibleSet q_max N h d_dur μ =
      {p : ℝ × ℝ | ∃ π, IsStationaryPolicy q_max π ∧ p = (tildeR N h μ π, tildeD d_dur μ π)} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
    {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ} {p : ℝ × ℝ} : p ∈ feasibleSet q_max N h d_dur μ ↔
      ∃ π : C → Fin m → ℝ, IsStationaryPolicy q_max π ∧ p = (tildeR N h μ π, tildeD d_dur μ π) :=
  Iff.rfl

/-- Convex hull `conv(V_ε)` of the feasible expectation set. -/
def convFeasibleSet (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (feasibleSet q_max N h d_dur μ)
theorem convFeasibleSet_def (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) :
    convFeasibleSet q_max N h d_dur μ = convexHull ℝ (feasibleSet q_max N h d_dur μ) := rfl
theorem subset_convFeasibleSet (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) :
    feasibleSet q_max N h d_dur μ ⊆ convFeasibleSet q_max N h d_dur μ := subset_convexHull ℝ _
theorem convex_convFeasibleSet (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) :
    Convex ℝ (convFeasibleSet q_max N h d_dur μ) := convex_convexHull ℝ _

/-- Euclidean `ζ`-thickening `conv^ζ(V_ε)` of `conv(V_ε)`. -/
def thickenedConvFeasible (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (ζ : ℝ) : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | ∃ x ∈ convFeasibleSet q_max N h d_dur μ, pairNorm (y - x) ≤ ζ}
theorem thickenedConvFeasible_def (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (ζ : ℝ) : thickenedConvFeasible q_max N h d_dur μ ζ =
      {y : ℝ × ℝ | ∃ x ∈ convFeasibleSet q_max N h d_dur μ, pairNorm (y - x) ≤ ζ} := rfl
@[simp, grind =] theorem mem_thickenedConvFeasible_iff {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ} {ζ : ℝ} {y : ℝ × ℝ} :
    y ∈ thickenedConvFeasible q_max N h d_dur μ ζ ↔
      ∃ x ∈ convFeasibleSet q_max N h d_dur μ, pairNorm (y - x) ≤ ζ := Iff.rfl
end FeasibleDefs

/-- Frank-Wolfe directional gap `G(x) = inf_{v ∈ S} ∇H(x)ᵀ (v - x)`. -/
def fwGap (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  sInf ((fun v : ℝ × ℝ ↦ pairDot (gradProdObj x) (v - x)) '' S)
theorem fwGap_def (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    fwGap S x = sInf ((fun v : ℝ × ℝ ↦ pairDot (gradProdObj x) (v - x)) '' S) := rfl

/-- Fixed-point predicate `x ∈ argmin_{v ∈ S} ∇H(x)ᵀ v` for the Fluid-Frank-Wolfe update. -/
def IsFFWFixedPoint (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
  x ∈ S ∧ ∀ v ∈ S, pairDot (gradProdObj x) x ≤ pairDot (gradProdObj x) v
theorem isFFWFixedPoint_def (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    IsFFWFixedPoint S x =
      (x ∈ S ∧ ∀ v ∈ S, pairDot (gradProdObj x) x ≤ pairDot (gradProdObj x) v) :=
  rfl
@[simp, grind =] theorem isFFWFixedPoint_iff {S : Set (ℝ × ℝ)} {x : ℝ × ℝ} :
    IsFFWFixedPoint S x ↔ x ∈ S ∧ ∀ v ∈ S, pairDot (gradProdObj x) x ≤ pairDot (gradProdObj x) v :=
  Iff.rfl
theorem isFFWFixedPoint_iff_fwGap_eq_zero {S : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hS : IsCompact S) (hx : x ∈ S) : IsFFWFixedPoint S x ↔ fwGap S x = 0 := by
  let g : (ℝ × ℝ) → ℝ := fun v ↦ pairDot (gradProdObj x) (v - x)
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_fst.sub continuous_const)).add
      (continuous_const.mul (continuous_snd.sub continuous_const))
  have himg_comp : IsCompact (g '' S) := hS.image hg_cont
  have h0_mem : (0 : ℝ) ∈ g '' S := ⟨x, hx, by simp [g]⟩
  refine ⟨fun ⟨_, hmin⟩ ↦ le_antisymm (csInf_le himg_comp.bddBelow h0_mem)
    (le_csInf ⟨0, h0_mem⟩ fun y hy ↦ ?_), fun h0 ↦ ⟨hx, fun v hv ↦ ?_⟩⟩
  · rcases hy with ⟨v, hv, rfl⟩
    dsimp only [g]; rw [pairDot_sub_right]; linarith [hmin v hv]
  · have hle : fwGap S x ≤ g v := csInf_le himg_comp.bddBelow ⟨v, hv, rfl⟩
    dsimp only [g] at hle; rw [h0, pairDot_sub_right] at hle; linarith

section NACFLDefs
variable {C : Type*} {m : ℕ}

/-- Empirical running averages `(r̂_ε^n, d̂^n)` over the first `n` rounds. -/
def nacflRunningAvg (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) (n : ℕ) : ℝ × ℝ :=
  ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, N (vecMap h (q_seq k)),
   (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d_dur (q_seq k) (c_seq k))
theorem nacflRunningAvg_def (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) (n : ℕ) : nacflRunningAvg N h d_dur q_seq c_seq n =
      ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, N (vecMap h (q_seq k)),
       (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d_dur (q_seq k) (c_seq k)) := rfl

/-- Single-round exponential moving-average update with step size `β`. -/
def nacflRunningUpdate (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (est : ℝ × ℝ) (β : ℝ) (q : Fin m → ℝ) (c : C) : ℝ × ℝ :=
  ((1 - β) * est.1 + β * N (vecMap h q), (1 - β) * est.2 + β * d_dur q c)
theorem nacflRunningUpdate_def (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (est : ℝ × ℝ) (β : ℝ) (q : Fin m → ℝ) (c : C) : nacflRunningUpdate N h d_dur est β q c =
      ((1 - β) * est.1 + β * N (vecMap h q), (1 - β) * est.2 + β * d_dur q c) := rfl
theorem nacflRunningAvg_succ (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (q_seq : ℕ → Fin m → ℝ) (c_seq : ℕ → C) (n : ℕ) :
    nacflRunningAvg N h d_dur q_seq c_seq (n + 1) =
      nacflRunningUpdate N h d_dur (nacflRunningAvg N h d_dur q_seq c_seq n)
        (1 / ((n : ℝ) + 1)) (q_seq n) (c_seq n) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  ext <;> simp only [nacflRunningAvg_def, nacflRunningUpdate_def, Finset.sum_range_succ,
    Nat.cast_add, Nat.cast_one] <;>
    (rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
     · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hn0, hn1]; ring)

/-- Per-round NAC-FL selection objective `α * r_hat * d_dur q c + d_hat * N (vecMap h q)`. -/
def nacflStepObj (α r_hat d_hat : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (q : Fin m → ℝ) (c : C) : ℝ :=
  α * r_hat * d_dur q c + d_hat * N (vecMap h q)
theorem nacflStepObj_def (α r_hat d_hat : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (q : Fin m → ℝ) (c : C) :
    nacflStepObj α r_hat d_hat N h d_dur q c = α * r_hat * d_dur q c + d_hat * N (vecMap h q) := rfl
@[simp, grind =] theorem nacflStepObj_one (est : ℝ × ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (q : Fin m → ℝ) (c : C) :
    nacflStepObj 1 est.1 est.2 N h d_dur q c =
      pairDot (gradProdObj est) (N (vecMap h q), d_dur q c) := by
  simp only [nacflStepObj_def, pairDot_apply, gradProdObj_apply]; ring
theorem nacflStepObj_delay_diff_le {S : Set (Fin m → ℝ)} {α r_hat d_hat : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {c c' : C}
    {q q' : Fin m → ℝ} (hq : q ∈ S) (hq' : q' ∈ S) (hpos : 0 < α * r_hat)
    (hmin : ∀ z ∈ S, nacflStepObj α r_hat d_hat N h d_dur q c ≤
      nacflStepObj α r_hat d_hat N h d_dur z c)
    (hmin' : ∀ z ∈ S, nacflStepObj α r_hat d_hat N h d_dur q' c' ≤
      nacflStepObj α r_hat d_hat N h d_dur z c') :
    d_dur q c - d_dur q' c ≤ d_dur q c' - d_dur q' c' := by
  have h1 := hmin q' hq'; have h2 := hmin' q hq; simp only [nacflStepObj_def] at h1 h2
  exact le_of_mul_le_mul_left (by linarith : (α * r_hat) * (d_dur q c - d_dur q' c) ≤
    (α * r_hat) * (d_dur q c' - d_dur q' c')) hpos

/-- NAC-FL iterative estimate trajectory `(r̂_ε^n, d̂^n)` driven by step-size schedule `β_seq`. -/
def nacflIter (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β_seq : ℕ → ℝ) (est₀ : ℝ × ℝ) (c_seq : ℕ → C) : ℕ → ℝ × ℝ
  | 0 => est₀
  | n + 1 =>
      let est := nacflIter N h d_dur sel β_seq est₀ c_seq n
      nacflRunningUpdate N h d_dur est (β_seq n) (sel est (c_seq n)) (c_seq n)
@[simp, grind =] theorem nacflIter_zero (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ)
    (β_seq : ℕ → ℝ) (est₀ : ℝ × ℝ) (c_seq : ℕ → C) :
    nacflIter N h d_dur sel β_seq est₀ c_seq 0 = est₀ := rfl
@[simp, grind =] theorem nacflIter_succ (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ)
    (β_seq : ℕ → ℝ) (est₀ : ℝ × ℝ) (c_seq : ℕ → C) (n : ℕ) :
    nacflIter N h d_dur sel β_seq est₀ c_seq (n + 1) =
      let est := nacflIter N h d_dur sel β_seq est₀ c_seq n
      nacflRunningUpdate N h d_dur est (β_seq n) (sel est (c_seq n)) (c_seq n) := rfl

/-- Constant-step-size NAC-FL estimate sequence `(R̂_{ε,β}^n, D̂_β^n)`. -/
def nacflIterFixed (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ) (est₀ : ℝ × ℝ) (c_seq : ℕ → C) : ℕ → ℝ × ℝ :=
  nacflIter N h d_dur sel (fun _ ↦ β) est₀ c_seq
theorem nacflIterFixed_def (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ)
    (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ) (est₀ : ℝ × ℝ) (c_seq : ℕ → C) :
    nacflIterFixed N h d_dur sel β est₀ c_seq = nacflIter N h d_dur sel (fun _ ↦ β) est₀ c_seq :=
  rfl
end NACFLDefs

/-- Under higher bit-transmission delay (`btd' < btd`), NAC-FL selects higher compression. -/
theorem nacfl_higher_congestion_higher_compression {S : Set ℝ} {α r_hat d_hat θ_comp btd btd' : ℝ}
    {N : (Fin 1 → ℝ) → ℝ} {h s : ℝ → ℝ} {q q' : ℝ} (hq : q ∈ S) (hq' : q' ∈ S)
    (hpos : 0 < α * r_hat) (hbtd : btd' < btd) (hs : StrictAntiOn s S)
    (hmin : ∀ z ∈ S, nacflStepObj α r_hat d_hat N h (fun v c ↦ θ_comp + c * s (v 0)) (fun _ ↦ q)
      btd ≤ nacflStepObj α r_hat d_hat N h (fun v c ↦ θ_comp + c * s (v 0)) (fun _ ↦ z) btd)
    (hmin' : ∀ z ∈ S, nacflStepObj α r_hat d_hat N h (fun v c ↦ θ_comp + c * s (v 0)) (fun _ ↦ q')
      btd' ≤ nacflStepObj α r_hat d_hat N h (fun v c ↦ θ_comp + c * s (v 0)) (fun _ ↦ z) btd') :
    q' ≤ q := by
  have hd := nacflStepObj_delay_diff_le (S := {v : Fin 1 → ℝ | v 0 ∈ S}) hq hq' hpos
    (fun z hz ↦ (congrArg (fun w ↦ nacflStepObj α r_hat d_hat N h _ w btd)
      (funext fun i ↦ congrArg z (Subsingleton.elim i 0))) ▸ hmin (z 0) hz)
    (fun z hz ↦ (congrArg (fun w ↦ nacflStepObj α r_hat d_hat N h _ w btd')
      (funext fun i ↦ congrArg z (Subsingleton.elim i 0))) ▸ hmin' (z 0) hz)
  by_contra! hlt; exact not_lt_of_ge (by nlinarith : s q ≤ s q') (hs hq hq' hlt)

/-! ### 2. Concrete QSGD Quantizer, AR(1) BTD Processes, and Baseline Policies -/

/-- Encoded QSGD message size `nnz * (b + 1) + 32` bits. -/
def qsgdFileSize (nnz b : ℕ) : ℕ := nnz * (b + 1) + 32
theorem qsgdFileSize_def (nnz b : ℕ) : qsgdFileSize nnz b = nnz * (b + 1) + 32 := rfl
@[simp, grind =] theorem qsgdFileSize_apply (nnz b : ℕ) :
    qsgdFileSize nnz b = nnz * (b + 1) + 32 := rfl

/-- Number of positive quantization levels `2^b - 1` for `b`-bit QSGD. -/
def qsgdLevels (b : ℕ) : ℕ := 2 ^ b - 1
theorem qsgdLevels_def (b : ℕ) : qsgdLevels b = 2 ^ b - 1 := rfl
@[simp, grind =] theorem qsgdLevels_apply (b : ℕ) : qsgdLevels b = 2 ^ b - 1 := rfl
theorem qsgdLevels_pos {b : ℕ} (hb : 1 ≤ b) : 0 < qsgdLevels b := by
  rw [qsgdLevels_def]
  have h2 : 2 ≤ 2 ^ b := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  omega

/-- Single-coordinate `b`-bit QSGD stochastic quantization with norm scale `M`. -/
def qsgdCoordQuant (b : ℕ) (u val M : ℝ) : ℝ :=
  if M ≤ 0 then 0 else
    let s : ℝ := (qsgdLevels b : ℝ); let t : ℝ := (|val| / M) * s; let l : ℕ := ⌊t⌋₊
    let level : ℝ := if u < t - (l : ℝ) then ((l : ℝ) + 1) / s else (l : ℝ) / s
    M * (if 0 ≤ val then level else -level)
theorem qsgdCoordQuant_def (b : ℕ) (u val M : ℝ) :
    qsgdCoordQuant b u val M = if M ≤ 0 then 0 else
      let s : ℝ := (qsgdLevels b : ℝ); let t : ℝ := (|val| / M) * s; let l : ℕ := ⌊t⌋₊
      let level : ℝ := if u < t - (l : ℝ) then ((l : ℝ) + 1) / s else (l : ℝ) / s
      M * (if 0 ≤ val then level else -level) := rfl

/-- Uniform product measure on `[0, 1]^d` driving `d`-dimensional QSGD dithering. -/
def qsgdMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
theorem qsgdMeasure_def (d : ℕ) :
    qsgdMeasure d = Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := rfl
private lemma isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- The `d`-dimensional QSGD dithering law `qsgdMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureQsgdMeasure (d : ℕ) : IsProbabilityMeasure (qsgdMeasure d) := by
  have : ∀ _ : Fin d, IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ isProbabilityMeasure_restrict_Icc_zero_one
  rw [qsgdMeasure_def]; infer_instance

private lemma integral_restrict_Icc_ite_lt {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (A B : ℝ) :
    ∫ u, (if u < p then A else B) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      p * A + (1 - p) * B := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_restrict_Icc_zero_one
  have hfn (u : ℝ) : (if u < p then A else B) =
      (Set.Iio p).indicator (fun _ ↦ A) u + (Set.Ici p).indicator (fun _ ↦ B) u := by
    by_cases h : u < p <;> [simp [Set.indicator, h, not_le.mpr h];
      simp [Set.indicator, h, not_lt.mp h]]
  have h1 : μ.real (Set.Iio p) = p := by
    rw [Measure.real, Measure.restrict_apply measurableSet_Iio, show Set.Iio p ∩ Set.Icc 0 1 =
      Set.Ico 0 p from Set.ext fun u ↦ ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩,
        fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.le.trans hp.2⟩⟩,
      Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp.1]
  have h2 : μ.real (Set.Ici p) = 1 - p := by
    rw [Measure.real, Measure.restrict_apply measurableSet_Ici, show Set.Ici p ∩ Set.Icc 0 1 =
      Set.Icc p 1 from Set.ext fun u ↦ ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, hp.1.trans h1, h2⟩⟩,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  simp_rw [hfn]; rw [integral_add ((integrable_const A).indicator measurableSet_Iio)
    ((integrable_const B).indicator measurableSet_Ici),
    integral_indicator_const _ measurableSet_Iio, integral_indicator_const _ measurableSet_Ici,
    smul_eq_mul, smul_eq_mul, h1, h2]

private lemma integral_qsgdCoordQuant_eq {b : ℕ} (hb : 1 ≤ b) {val M : ℝ} (hM_abs : |val| ≤ M) :
    ∫ u, qsgdCoordQuant b u val M ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = val ∧
    ∫ u, (qsgdCoordQuant b u val M - val) ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      M ^ 2 / (4 * (qsgdLevels b : ℝ) ^ 2) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Icc_zero_one
  by_cases hM0 : M ≤ 0
  · have hval : val = 0 := abs_eq_zero.mp (le_antisymm (hM_abs.trans hM0) (abs_nonneg _))
    have hM_eq : M = 0 := le_antisymm hM0 ((abs_nonneg val).trans hM_abs)
    subst hval hM_eq; simp [qsgdCoordQuant_def]
  · have hM_pos : 0 < M := not_le.mp hM0
    set s : ℝ := (qsgdLevels b : ℝ)
    have hs_pos : 0 < s := Nat.cast_pos.mpr (qsgdLevels_pos hb)
    set t : ℝ := (|val| / M) * s; set l : ℕ := ⌊t⌋₊; set p : ℝ := t - (l : ℝ)
    have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),
      (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)).le⟩
    let sgn : ℝ := if 0 ≤ val then 1 else -1
    have hsgn_val : M * sgn * (|val| / M) = val := by
      have hm : M * (|val| / M) = |val| := mul_div_cancel₀ _ hM_pos.ne'
      dsimp only [sgn]; split_ifs with hv
      · rw [mul_one, hm, abs_of_nonneg hv]
      · push Not at hv; rw [mul_neg_one, neg_mul, hm, abs_of_neg hv, neg_neg]
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hmsgn : (M * sgn) ^ 2 = M ^ 2 := by rw [mul_pow, hsgn_sq, mul_one]
    have hform (u : ℝ) : qsgdCoordQuant b u val M =
        if u < p then M * sgn * (((l : ℝ) + 1) / s) else M * sgn * ((l : ℝ) / s) := by
      simp only [qsgdCoordQuant_def, hM0, ↓reduceIte]; dsimp only [s, t, l, p, sgn]
      split_ifs <;> ring
    have hmean : ∫ u, qsgdCoordQuant b u val M ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = val := by
      simp_rw [hform]; rw [integral_restrict_Icc_ite_lt hp,
        show p * (M * sgn * (((l : ℝ) + 1) / s)) + (1 - p) * (M * sgn * ((l : ℝ) / s)) =
          M * sgn * ((p + (l : ℝ)) / s) by field_simp [hs_pos.ne']; ring,
        show p + (l : ℝ) = (|val| / M) * s by dsimp only [p, t]; ring,
        mul_div_cancel_right₀ _ hs_pos.ne', hsgn_val]
    refine ⟨hmean, ?_⟩
    have hvar_form (u : ℝ) : (qsgdCoordQuant b u val M - val) ^ 2 =
        if u < p then (M / s) ^ 2 * (1 - p) ^ 2 else (M / s) ^ 2 * p ^ 2 := by
      rw [hform, ← hsgn_val, show |val| / M = ((l : ℝ) + p) / s by
        dsimp only [p, t]; field_simp [hs_pos.ne']; ring]
      split_ifs
      · calc (M * sgn * (((l : ℝ) + 1) / s) - M * sgn * (((l : ℝ) + p) / s)) ^ 2
            = (M * sgn) ^ 2 * ((1 - p) / s) ^ 2 := by ring
          _ = (M / s) ^ 2 * (1 - p) ^ 2 := by rw [hmsgn]; ring
      · calc (M * sgn * ((l : ℝ) / s) - M * sgn * (((l : ℝ) + p) / s)) ^ 2
            = (M * sgn) ^ 2 * (p / s) ^ 2 := by ring
          _ = (M / s) ^ 2 * p ^ 2 := by rw [hmsgn]; ring
    simp_rw [hvar_form]; rw [integral_restrict_Icc_ite_lt hp]
    calc p * ((M / s) ^ 2 * (1 - p) ^ 2) + (1 - p) * ((M / s) ^ 2 * p ^ 2)
        = (M / s) ^ 2 * (p * (1 - p)) := by ring
      _ ≤ (M / s) ^ 2 * (1 / 4) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p - 1 / 2)]) (sq_nonneg _)
      _ = M ^ 2 / (4 * s ^ 2) := by field_simp [hs_pos.ne']

/-- Vector-valued `b`-bit QSGD quantizer on `EuclideanSpace ℝ (Fin d)` using `‖x‖_∞` scaling. -/
def qsgdQuantizer {d : ℕ} (b : ℕ) (ξ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ qsgdCoordQuant b (ξ i) (x i) ‖(WithLp.ofLp x : Fin d → ℝ)‖
theorem qsgdQuantizer_def {d : ℕ} (b : ℕ) (ξ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsgdQuantizer b ξ x = WithLp.toLp 2 fun i : Fin d ↦
      qsgdCoordQuant b (ξ i) (x i) ‖(WithLp.ofLp x : Fin d → ℝ)‖ := rfl
@[simp, grind =] theorem qsgdQuantizer_apply {d : ℕ} (b : ℕ) (ξ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    qsgdQuantizer b ξ x i = qsgdCoordQuant b (ξ i) (x i) ‖(WithLp.ofLp x : Fin d → ℝ)‖ := rfl

/-- Unbiasedness and normalized variance bound `(d / (2^b - 1)^2) * ‖x‖_2^2` of `qsgdQuantizer`. -/
theorem isUnbiasedCompressor_qsgdQuantizer {d b : ℕ} (hb : 1 ≤ b) :
    Optimization.IsUnbiasedCompressor (qsgdQuantizer (d := d) b) (qsgdMeasure d)
      ((d : ℝ) / (qsgdLevels b : ℝ) ^ 2) := by
  let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_restrict_Icc_zero_one
  have : ∀ _ : Fin d, IsProbabilityMeasure ν := fun _ ↦ inferInstance
  have hcoord_meas (val M : ℝ) : Measurable fun u : ℝ ↦ qsgdCoordQuant b u val M := by
    unfold qsgdCoordQuant; by_cases hM : M ≤ 0
    · simp [hM, measurable_const]
    · simp only [hM, ↓reduceIte]; refine measurable_const.mul ?_
      by_cases hv : 0 ≤ val <;> simp only [hv, ↓reduceIte] <;>
        [exact Measurable.ite measurableSet_Iio measurable_const measurable_const;
         exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).neg]
  have hcoord_bdd (val M : ℝ) (hM_abs : |val| ≤ M) (u : ℝ) :
      |qsgdCoordQuant b u val M| ≤ max 0 M * 2 := by
    rw [qsgdCoordQuant_def]; by_cases hM0 : M ≤ 0; · simp [hM0]
    · have hM_pos : 0 < M := not_le.mp hM0
      simp only [hM0, ↓reduceIte, abs_mul, abs_of_pos hM_pos, max_eq_right hM_pos.le]
      set s : ℝ := (qsgdLevels b : ℝ)
      have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr (qsgdLevels_pos hb)
      set t : ℝ := (|val| / M) * s
      have ht_le : t ≤ s := (mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr hM_abs)
        (by linarith)).trans_eq (one_mul s)
      have hl_le : (⌊t⌋₊ : ℝ) ≤ s := (Nat.floor_le (by positivity)).trans ht_le
      have hlev0 : |(if u < t - (⌊t⌋₊ : ℝ) then ((⌊t⌋₊ : ℝ) + 1) / s else (⌊t⌋₊ : ℝ) / s)| ≤ 2 := by
        split_ifs <;> { rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]; linarith }
      refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
      by_cases hv : 0 ≤ val <;> simp only [hv, ↓reduceIte, abs_neg] <;> exact hlev0
  have hcoord_lp (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      MemLp (fun ξ : Fin d → ℝ ↦ qsgdQuantizer b ξ x i) 2 (qsgdMeasure d) := by
    set M := ‖(WithLp.ofLp x : Fin d → ℝ)‖
    have hxi : |x i| ≤ M := Real.norm_eq_abs (x i) ▸ norm_le_pi_norm (WithLp.ofLp x) i
    rw [qsgdMeasure_def]; simp_rw [qsgdQuantizer_apply]
    exact (MemLp.of_bound (hcoord_meas (x i) M).aestronglyMeasurable (max 0 M * 2)
      (Eventually.of_forall fun u ↦ (Real.norm_eq_abs _).trans_le
        (hcoord_bdd (x i) M hxi u))).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ ν) i)
  rw [Optimization.isUnbiasedCompressor_iff]
  refine ⟨fun x ↦ MemLp.of_eval_piLp (hcoord_lp x), fun x ↦ ?_, fun x ↦ ?_⟩
  · ext i
    have hxi : |x i| ≤ ‖(WithLp.ofLp x : Fin d → ℝ)‖ :=
      Real.norm_eq_abs (x i) ▸ norm_le_pi_norm (WithLp.ofLp x) i
    rw [eval_integral_piLp (fun j ↦ (hcoord_lp x j).integrable one_le_two) i]
    simp_rw [qsgdQuantizer_apply, qsgdMeasure_def]
    rw [integral_comp_eval (X := fun _ : Fin d ↦ ℝ)
      (hcoord_meas (x i) _).aestronglyMeasurable, (integral_qsgdCoordQuant_eq hb hxi).1]
  · set M := ‖(WithLp.ofLp x : Fin d → ℝ)‖
    simp_rw [show ∀ ξ : Fin d → ℝ, ‖qsgdQuantizer b ξ x - x‖ ^ 2 =
        ∑ i : Fin d, (qsgdCoordQuant b (ξ i) (x i) M - x i) ^ 2 from fun ξ ↦
      (PiLp.norm_sq_eq_of_L2 _ _).trans (Finset.sum_congr rfl fun i _ ↦ by
        simp [M, Real.norm_eq_abs, sq_abs, qsgdQuantizer_apply])]
    have hint (i : Fin d) :
        Integrable (fun ξ : Fin d → ℝ ↦ (qsgdCoordQuant b (ξ i) (x i) M - x i) ^ 2)
          (qsgdMeasure d) := by
      have hsub := ((hcoord_lp x i).sub (memLp_const (x i))).integrable_sq
      exact hsub.congr (Eventually.of_forall fun ξ ↦ by simp [Pi.sub_apply, M])
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    have hM_le : M ≤ ‖x‖ := by
      dsimp only [M]; rw [Pi.norm_def, ← coe_nnNorm x, NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
      have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ x ▸
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
      nlinarith [norm_nonneg (x i), norm_nonneg x]
    have hM_le_l2 : M ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg (WithLp.ofLp x)) hM_le 2
    calc ∑ i : Fin d, ∫ ξ, (qsgdCoordQuant b (ξ i) (x i) M - x i) ^ 2 ∂(qsgdMeasure d)
        ≤ ∑ _i : Fin d, M ^ 2 / (4 * (qsgdLevels b : ℝ) ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          have hxi : |x i| ≤ M := Real.norm_eq_abs (x i) ▸ norm_le_pi_norm (WithLp.ofLp x) i
          rw [qsgdMeasure_def, integral_comp_eval (X := fun _ : Fin d ↦ ℝ)
            (f := fun u ↦ (qsgdCoordQuant b u (x i) M - x i) ^ 2)
            (((hcoord_meas (x i) M).sub measurable_const).pow_const 2).aestronglyMeasurable]
          exact (integral_qsgdCoordQuant_eq hb hxi).2
      _ = (d : ℝ) * (M ^ 2 / (4 * (qsgdLevels b : ℝ) ^ 2)) := by simp
      _ ≤ ((d : ℝ) / (qsgdLevels b : ℝ) ^ 2) * ‖x‖ ^ 2 := by
          have hs2 : 0 < (qsgdLevels b : ℝ) ^ 2 :=
            sq_pos_of_pos (Nat.cast_pos.mpr (qsgdLevels_pos hb))
          rw [div_mul_eq_mul_div, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
          rw [div_le_div_iff₀ (by positivity) hs2]; nlinarith [sq_nonneg M]

/-- First-order vector autoregressive congestion process `Z^0 = 0`, `Z^{n+1} = A Z^n + E^{n+1}`. -/
def ar1Process {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (E_noise : ℕ → Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => 0
  | n + 1 => A *ᵥ ar1Process A E_noise n + E_noise (n + 1)
@[simp, grind =] theorem ar1Process_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (E_noise : ℕ → Fin m → ℝ) : ar1Process A E_noise 0 = 0 := rfl
@[simp, grind =] theorem ar1Process_succ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (E_noise : ℕ → Fin m → ℝ) (n : ℕ) :
    ar1Process A E_noise (n + 1) = A *ᵥ ar1Process A E_noise n + E_noise (n + 1) := rfl

/-- Coordinatewise exponentiated bit-transmission-delay process `C_j^n = exp(Z_j^n)`. -/
def btdProcess {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (E_noise : ℕ → Fin m → ℝ)
    (n : ℕ) (j : Fin m) : ℝ := Real.exp (ar1Process A E_noise n j)
theorem btdProcess_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (E_noise : ℕ → Fin m → ℝ)
    (n : ℕ) (j : Fin m) : btdProcess A E_noise n j = Real.exp (ar1Process A E_noise n j) := rfl
@[simp, grind =] theorem btdProcess_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (E_noise : ℕ → Fin m → ℝ) (j : Fin m) :
    btdProcess A E_noise 0 j = 1 := by simp [btdProcess_def]
theorem btdProcess_pos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (E_noise : ℕ → Fin m → ℝ)
    (n : ℕ) (j : Fin m) : 0 < btdProcess A E_noise n j := Real.exp_pos _

/-- Scalar first-order autoregressive process `Z^0 = 0`, `Z^{n+1} = a' Z^n + E^{n+1}`. -/
def scalarAr1Process (a' : ℝ) (E_noise : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a' * scalarAr1Process a' E_noise n + E_noise (n + 1)
@[simp, grind =] theorem scalarAr1Process_zero (a' : ℝ) (E_noise : ℕ → ℝ) :
    scalarAr1Process a' E_noise 0 = 0 := rfl
@[simp, grind =] theorem scalarAr1Process_succ (a' : ℝ) (E_noise : ℕ → ℝ) (n : ℕ) :
    scalarAr1Process a' E_noise (n + 1) =
      a' * scalarAr1Process a' E_noise n + E_noise (n + 1) := rfl

private lemma scalarAr1Process_eq_sum (a' : ℝ) (E_noise : ℕ → ℝ) (n : ℕ) :
    scalarAr1Process a' E_noise n =
      ∑ j ∈ Finset.range n, a' ^ (n - 1 - j) * E_noise (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scalarAr1Process_succ, ih, Finset.mul_sum, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_mul]
    refine congrArg (· + E_noise (n + 1)) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ', mul_assoc]

private lemma one_sub_mul_sum_scalarAr1Process (a' : ℝ) (E_noise : ℕ → ℝ) (n : ℕ) :
    (1 - a') * ∑ k ∈ Finset.range n, scalarAr1Process a' E_noise (k + 1) =
      ∑ j ∈ Finset.range n, (1 - a' ^ (n - j)) * E_noise (j + 1) := by
  have hrec : ∑ k ∈ Finset.range n, scalarAr1Process a' E_noise (k + 1) =
      a' * (∑ k ∈ Finset.range n, scalarAr1Process a' E_noise k) +
        ∑ k ∈ Finset.range n, E_noise (k + 1) := by
    simp_rw [scalarAr1Process_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : ∑ k ∈ Finset.range n, scalarAr1Process a' E_noise k +
      scalarAr1Process a' E_noise n =
      ∑ k ∈ Finset.range n, scalarAr1Process a' E_noise (k + 1) := by
    have h1 := Finset.sum_range_succ (scalarAr1Process a' E_noise) n
    have h2 := Finset.sum_range_succ' (scalarAr1Process a' E_noise) n
    rw [scalarAr1Process_zero, add_zero] at h2
    linarith
  have htel : (1 - a') * ∑ k ∈ Finset.range n, scalarAr1Process a' E_noise (k + 1) =
      (∑ j ∈ Finset.range n, E_noise (j + 1)) - a' * scalarAr1Process a' E_noise n := by
    have ha_shift := congrArg (a' * ·) hshift
    linarith
  rw [htel, scalarAr1Process_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  rw [show a' * (a' ^ (n - 1 - j) * E_noise (j + 1)) = a' ^ (n - j) * E_noise (j + 1) by
    rw [← mul_assoc, ← pow_succ', show n - 1 - j + 1 = n - j by omega]]
  ring

private lemma integral_sq_sum_orthogonal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Ω → ℝ} (c : ℕ → ℝ) (n : ℕ)
    (hL2 : ∀ k, 1 ≤ k → MemLp (E k) 2 μ)
    (hvar : ∀ k, 1 ≤ k → ∫ ω, (E k ω) ^ 2 ∂μ = 1)
    (horth : ∀ j k, 1 ≤ j → 1 ≤ k → j ≠ k → ∫ ω, E j ω * E k ω ∂μ = 0) :
    ∫ ω, (∑ j ∈ Finset.range n, c j * E (j + 1) ω) ^ 2 ∂μ =
      ∑ j ∈ Finset.range n, (c j) ^ 2 := by
  have hexp (ω : Ω) : (∑ j ∈ Finset.range n, c j * E (j + 1) ω) ^ 2 =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (c j * c k) * (E (j + 1) ω * E (k + 1) ω) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint (j k : ℕ) :
      Integrable (fun ω ↦ (c j * c k) * (E (j + 1) ω * E (k + 1) ω)) μ :=
    ((hL2 (j + 1) (Nat.succ_le_succ (Nat.zero_le _))).integrable_mul
      (hL2 (k + 1) (Nat.succ_le_succ (Nat.zero_le _)))).const_mul (c j * c k)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint j k]
  calc ∑ k ∈ Finset.range n, ∫ ω, (c j * c k) * (E (j + 1) ω * E (k + 1) ω) ∂μ
      = ∑ k ∈ Finset.range n, if k = j then (c j) ^ 2 else 0 := Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul]
        by_cases hkj : k = j
        · subst hkj
          simp_rw [← sq]
          rw [hvar (k + 1) (Nat.succ_le_succ (Nat.zero_le _))]; simp
        · rw [horth (j + 1) (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
            (Nat.succ_le_succ (Nat.zero_le _)) (by omega), mul_zero]
          simp [hkj]
    _ = (c j) ^ 2 := by simp [Finset.mem_range.mp hj]

/-- Asymptotic variance `lim_{n → ∞} E[(Z^1 + ⋯ + Z^n)^2] / n = 1 / (1 - a')^2` of the scalar
AR(1) process with `|a'| < 1` and pairwise orthogonal unit-variance innovations. -/
theorem tendsto_scalarAr1_asymptoticVariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a' : ℝ} (ha : |a'| < 1) {E : ℕ → Ω → ℝ}
    (hL2 : ∀ k, 1 ≤ k → MemLp (E k) 2 μ)
    (hvar : ∀ k, 1 ≤ k → ∫ ω, (E k ω) ^ 2 ∂μ = 1)
    (horth : ∀ j k, 1 ≤ j → 1 ≤ k → j ≠ k → ∫ ω, E j ω * E k ω ∂μ = 0) :
    Tendsto
      (fun n : ℕ ↦
        (∫ ω, (∑ k ∈ Finset.range n, scalarAr1Process a' (fun m ↦ E m ω) (k + 1)) ^ 2 ∂μ) /
          (n : ℝ))
      atTop (𝓝 (1 / (1 - a') ^ 2)) := by
  have ha_lt : a' < 1 := lt_of_le_of_lt (le_abs_self a') ha
  have h1a : 1 - a' ≠ 0 := sub_ne_zero.mpr ha_lt.ne'
  have heq_int (n : ℕ) :
      ∫ ω, (∑ k ∈ Finset.range n, scalarAr1Process a' (fun m ↦ E m ω) (k + 1)) ^ 2 ∂μ =
        (∑ i ∈ Finset.range n, (1 - a' ^ (i + 1)) ^ 2) / (1 - a') ^ 2 := by
    have hpt (ω : Ω) :
        ∑ k ∈ Finset.range n, scalarAr1Process a' (fun m ↦ E m ω) (k + 1) =
          ∑ j ∈ Finset.range n, ((1 - a' ^ (n - j)) / (1 - a')) * E (j + 1) ω := by
      have h := one_sub_mul_sum_scalarAr1Process a' (fun m ↦ E m ω) n
      calc ∑ k ∈ Finset.range n, scalarAr1Process a' (fun m ↦ E m ω) (k + 1)
          = ((1 - a') * ∑ k ∈ Finset.range n, scalarAr1Process a' (fun m ↦ E m ω) (k + 1)) /
              (1 - a') := (mul_div_cancel_left₀ _ h1a).symm
        _ = (∑ j ∈ Finset.range n, (1 - a' ^ (n - j)) * E (j + 1) ω) / (1 - a') := by rw [h]
        _ = ∑ j ∈ Finset.range n, ((1 - a' ^ (n - j)) / (1 - a')) * E (j + 1) ω := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ mul_div_right_comm _ _ _
    simp_rw [hpt, integral_sq_sum_orthogonal _ n hL2 hvar horth, div_pow, ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_range_reflect (fun i ↦ (1 - a' ^ (i + 1)) ^ 2) n]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [show n - 1 - j + 1 = n - j by omega]
  have hgeom_div {r : ℝ} (hr : |r| < 1) :
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, r ^ i) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat.mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have ha2 : |a' ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg a') ha (by decide)
  have hcesaro :
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (1 - a' ^ (i + 1)) ^ 2) / (n : ℝ))
        atTop (𝓝 1) := by
    have hterm :
        ∀ᶠ n : ℕ in atTop,
          (∑ i ∈ Finset.range n, (1 - a' ^ (i + 1)) ^ 2) / (n : ℝ) =
            1 - 2 * a' * ((∑ i ∈ Finset.range n, a' ^ i) / (n : ℝ)) +
              a' ^ 2 * ((∑ i ∈ Finset.range n, (a' ^ 2) ^ i) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : ∑ i ∈ Finset.range n, (1 - a' ^ (i + 1)) ^ 2 =
          (n : ℝ) - 2 * a' * (∑ i ∈ Finset.range n, a' ^ i) +
            a' ^ 2 * (∑ i ∈ Finset.range n, (a' ^ 2) ^ i) := by
        calc ∑ i ∈ Finset.range n, (1 - a' ^ (i + 1)) ^ 2
            = ∑ i ∈ Finset.range n, (1 - 2 * a' * a' ^ i + a' ^ 2 * (a' ^ 2) ^ i) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
          _ = (n : ℝ) - 2 * a' * (∑ i ∈ Finset.range n, a' ^ i) +
                a' ^ 2 * (∑ i ∈ Finset.range n, (a' ^ 2) ^ i) := by
                simp [Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.mul_sum]
      rw [hsum]; field_simp [hn0]
    have hlim :
        Tendsto
          (fun n : ℕ ↦
            1 - 2 * a' * ((∑ i ∈ Finset.range n, a' ^ i) / (n : ℝ)) +
              a' ^ 2 * ((∑ i ∈ Finset.range n, (a' ^ 2) ^ i) / (n : ℝ)))
          atTop (𝓝 (1 - 2 * a' * 0 + a' ^ 2 * 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hgeom_div ha))).add
        (tendsto_const_nhds.mul (hgeom_div ha2))
    rw [mul_zero, sub_zero, mul_zero, add_zero] at hlim
    exact hlim.congr' (hterm.mono fun _ h ↦ h.symm)
  simp_rw [heq_int, div_right_comm _ ((1 - a') ^ 2) _]
  simpa only [one_div] using hcesaro.div_const ((1 - a') ^ 2)

/-- Synchronous max-client round duration `max_j (θ * τ + c_j * s_size(b_j))`. -/
def maxClientRoundDuration {m : ℕ} [NeZero m] (θ : ℝ) (τ : ℕ) (s_size : ℕ → ℝ)
    (b : Fin m → ℕ) (c : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ θ * (τ : ℝ) + c j * s_size (b j))
theorem maxClientRoundDuration_def {m : ℕ} [NeZero m] (θ : ℝ) (τ : ℕ) (s_size : ℕ → ℝ)
    (b : Fin m → ℕ) (c : Fin m → ℝ) :
    maxClientRoundDuration θ τ s_size b c =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ θ * (τ : ℝ) + c j * s_size (b j)) :=
  rfl
theorem le_maxClientRoundDuration {m : ℕ} [NeZero m] (θ : ℝ) (τ : ℕ) (s_size : ℕ → ℝ)
    (b : Fin m → ℕ) (c : Fin m → ℝ) (j : Fin m) :
    θ * (τ : ℝ) + c j * s_size (b j) ≤ maxClientRoundDuration θ τ s_size b c :=
  Finset.le_sup' (fun i : Fin m ↦ θ * (τ : ℝ) + c i * s_size (b i)) (Finset.mem_univ j)
@[simp] theorem maxClientRoundDuration_le_iff {m : ℕ} [NeZero m] {θ : ℝ} {τ : ℕ} {s_size : ℕ → ℝ}
    {b : Fin m → ℕ} {c : Fin m → ℝ} {B : ℝ} :
    maxClientRoundDuration θ τ s_size b c ≤ B ↔
      ∀ j : Fin m, θ * (τ : ℝ) + c j * s_size (b j) ≤ B := by
  rw [maxClientRoundDuration_def, Finset.sup'_le_iff]
  exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- Baseline Fixed-Bit policy assigning the same bit budget `b` to every client and state. -/
def fixedBitPolicy {C : Type*} (m b : ℕ) : C → Fin m → ℕ := fun _ _ ↦ b
theorem fixedBitPolicy_def {C : Type*} (m b : ℕ) : fixedBitPolicy (C := C) m b = fun _ _ ↦ b := rfl
@[simp, grind =] theorem fixedBitPolicy_apply {C : Type*} (m b : ℕ) (c : C) (j : Fin m) :
    fixedBitPolicy m b c j = b := rfl

/-- Baseline Fixed-Error selection rule minimizing round duration subject to average normalized
variance `≤ q_thresh`. -/
def IsFixedErrorChoice {m : ℕ} (S_bits : Set (Fin m → ℕ)) (q_of_b : ℕ → ℝ)
    (d_bits : (Fin m → ℕ) → ℝ) (q_thresh : ℝ) (b : Fin m → ℕ) : Prop :=
  b ∈ S_bits ∧ avgNormVariance (fun j ↦ q_of_b (b j)) ≤ q_thresh ∧
    ∀ b' ∈ S_bits, avgNormVariance (fun j ↦ q_of_b (b' j)) ≤ q_thresh → d_bits b ≤ d_bits b'
theorem isFixedErrorChoice_def {m : ℕ} (S_bits : Set (Fin m → ℕ)) (q_of_b : ℕ → ℝ)
    (d_bits : (Fin m → ℕ) → ℝ) (q_thresh : ℝ) (b : Fin m → ℕ) :
    IsFixedErrorChoice S_bits q_of_b d_bits q_thresh b =
      (b ∈ S_bits ∧ avgNormVariance (fun j ↦ q_of_b (b j)) ≤ q_thresh ∧
        ∀ b' ∈ S_bits, avgNormVariance (fun j ↦ q_of_b (b' j)) ≤ q_thresh →
          d_bits b ≤ d_bits b') := rfl

/-- Existence of an optimal Fixed-Error bit allocation on any finite feasible set. -/
theorem exists_isFixedErrorChoice {m : ℕ} {S_bits : Finset (Fin m → ℕ)} {q_of_b : ℕ → ℝ}
    {d_bits : (Fin m → ℕ) → ℝ} {q_thresh : ℝ}
    (hfeas : ∃ b₀ ∈ S_bits, avgNormVariance (fun j ↦ q_of_b (b₀ j)) ≤ q_thresh) :
    ∃ b, IsFixedErrorChoice (S_bits : Set (Fin m → ℕ)) q_of_b d_bits q_thresh b := by
  classical
  let F := S_bits.filter fun b ↦ avgNormVariance (fun j ↦ q_of_b (b j)) ≤ q_thresh
  have hF : F.Nonempty := by
    obtain ⟨b₀, hb₀, hq₀⟩ := hfeas
    exact ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hq₀⟩⟩
  obtain ⟨b, hb_mem, hb_min⟩ := F.exists_min_image d_bits hF
  obtain ⟨hbS, hbq⟩ := Finset.mem_filter.mp hb_mem
  exact ⟨b, hbS, hbq, fun b' hb'S hb'q ↦ hb_min b' (Finset.mem_filter.mpr ⟨hb'S, hb'q⟩)⟩

end Papers.arxiv_2301_04430
