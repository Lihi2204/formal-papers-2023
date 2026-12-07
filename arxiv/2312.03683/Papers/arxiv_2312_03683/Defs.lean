module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Fotopoulos, Nikos I. Karachalios,
   Vassilis Koukouloyannis, Paris Kyriazopoulos, Kostas Vetas, "The discrete nonlinear
   Schr\"odinger equation with linear gain and nonlinear loss: the infinite lattice with nonzero
   boundary conditions and its finite dimensional approximations", arXiv:2312.03683 (v3),
   https://arxiv.org/abs/2312.03683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Shared Definitions for `arxiv-2312.03683`

Canonical carriers, discrete operators, norms, equations, and plane-wave definitions for
Fotopoulos–Karachalios–Koukouloyannis–Kyriazopoulos–Vetas (`arXiv:2312.03683v3`),
*The discrete nonlinear Schrödinger equation with linear gain and nonlinear loss: the infinite
lattice with nonzero boundary conditions and its finite dimensional approximations*.

## Main declarations

- `Papers.«arxiv-2312.03683».criticalAmp`: critical background amplitude `A_* = √(-γ / δ)`.
- `Papers.«arxiv-2312.03683».InfSeq`: canonical infinite-lattice sequence space `ℓ^p(ℤ, ℂ)`.
- `Papers.«arxiv-2312.03683».infLaplacian`, `IsInfDNLSSolution`, `HasInfNZBC`, `HasGenInfNZBC`:
  infinite-lattice DNLS equation (1.1), nonzero boundary conditions (1.2) and (5.33)–(5.34), and
  gauge-shift transformations (2.5)–(2.8).
- `Papers.«arxiv-2312.03683».PerSpace`: canonical finite-dimensional periodic lattice space
  `EuclideanSpace ℂ (ZMod N)` with `h`-weighted inner product `perInner`, `ℓ^p`-norms `perNorm`,
  `perL2Norm`, and spatially averaged power `avgPower`.
- `Papers.«arxiv-2312.03683».perDNLSVF`, `perALVF`, `alConservedN`: periodic DNLS and
  Ablowitz–Ladik vector fields and the conserved logarithmic functional `𝓝_k`.
- `Papers.«arxiv-2312.03683».planeWave`, `planeWaveDispFreq`, `planeWaveOrbit`: plane-wave
  solutions (3.3)–(3.7) and the limiting periodic orbit `𝒞_*`.
-/

public section

namespace Papers.arxiv_2312_03683

open scoped BigOperators ComplexConjugate ENNReal
open Filter Topology

/-! ### Critical Background Amplitude -/

/-- Critical background amplitude `A_* := √(-γ / δ)` defined by the linear gain `γ > 0`
and nonlinear loss `δ < 0` parameters. -/
noncomputable def criticalAmp (γ δ : ℝ) : ℝ :=
  Real.sqrt (-γ / δ)

lemma criticalAmp_def (γ δ : ℝ) :
    criticalAmp γ δ = Real.sqrt (-γ / δ) := by rfl

lemma criticalAmp_nonneg (γ δ : ℝ) : 0 ≤ criticalAmp γ δ :=
  Real.sqrt_nonneg _

lemma criticalAmp_pos {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ < 0) :
    0 < criticalAmp γ δ := by
  rw [criticalAmp_def]
  exact Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (neg_lt_zero.mpr hγ) hδ)

lemma criticalAmp_sq {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ < 0) :
    criticalAmp γ δ ^ 2 = -γ / δ := by
  rw [criticalAmp_def]
  exact Real.sq_sqrt (div_nonneg_of_nonpos (neg_nonpos.mpr hγ.le) hδ.le)

lemma gain_add_loss_mul_criticalAmp_sq {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ < 0) :
    γ + δ * criticalAmp γ δ ^ 2 = 0 := by
  rw [criticalAmp_sq hγ hδ]
  have hδ0 : δ ≠ 0 := hδ.ne
  field_simp [hδ0]
  ring

lemma gain_add_loss_mul_sq_eq_zero_iff {γ δ A : ℝ} (hγ : 0 < γ) (hδ : δ < 0) (hA : 0 < A) :
    γ + δ * A ^ 2 = 0 ↔ A = criticalAmp γ δ := by
  constructor
  · intro h
    have hsq : A ^ 2 = criticalAmp γ δ ^ 2 := by
      rw [criticalAmp_sq hγ hδ]
      have hδ0 : δ ≠ 0 := hδ.ne
      field_simp [hδ0]
      linarith
    have hpos : 0 ≤ criticalAmp γ δ := criticalAmp_nonneg γ δ
    nlinarith [sq_nonneg (A - criticalAmp γ δ)]
  · rintro rfl
    exact gain_add_loss_mul_criticalAmp_sq hγ hδ

/-! ### Infinite Lattice Carriers, Equations & Boundary Conditions -/

/-- Canonical sequence space `ℓ^p(ℤ, ℂ)` for the infinite lattice. -/
abbrev InfSeq (p : ℝ≥0∞) : Type := lp (fun _ : ℤ ↦ ℂ) p

/-- Discrete one-dimensional Laplacian `Δ_d u_n = k (u_{n+1} - 2 u_n + u_{n-1})` on `ℤ`. -/
def infLaplacian (k : ℝ) (u : ℤ → ℂ) (n : ℤ) : ℂ :=
  (k : ℂ) * (u (n + 1) - 2 * u n + u (n - 1))

lemma infLaplacian_def (k : ℝ) (u : ℤ → ℂ) (n : ℤ) :
    infLaplacian k u n = (k : ℂ) * (u (n + 1) - 2 * u n + u (n - 1)) := by rfl

@[simp]
lemma infLaplacian_zero (k : ℝ) (n : ℤ) :
    infLaplacian k (0 : ℤ → ℂ) n = 0 := by
  simp [infLaplacian_def]

@[simp]
lemma infLaplacian_const (k : ℝ) (c : ℂ) (n : ℤ) :
    infLaplacian k (fun _ ↦ c) n = 0 := by
  simp only [infLaplacian_def]
  ring

lemma infLaplacian_add (k : ℝ) (u v : ℤ → ℂ) (n : ℤ) :
    infLaplacian k (u + v) n = infLaplacian k u n + infLaplacian k v n := by
  simp only [infLaplacian_def, Pi.add_apply]
  ring

lemma infLaplacian_smul (k : ℝ) (c : ℂ) (u : ℤ → ℂ) (n : ℤ) :
    infLaplacian k (fun m ↦ c * u m) n = c * infLaplacian k u n := by
  simp only [infLaplacian_def]
  ring

/-- Pointwise complex cubic nonlinearity `|z|² z` written in terms of `‖z‖ ^ 2`. -/
noncomputable def cubicNL (z : ℂ) : ℂ :=
  ((‖z‖ ^ 2 : ℝ) : ℂ) * z

lemma cubicNL_def (z : ℂ) :
    cubicNL z = ((‖z‖ ^ 2 : ℝ) : ℂ) * z := by rfl

lemma cubicNL_eq_mul_conj (z : ℂ) :
    cubicNL z = z * conj z * z := by
  rw [cubicNL_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

@[simp]
lemma cubicNL_zero : cubicNL 0 = 0 := by
  simp [cubicNL_def]

/-- Pointwise infinite-lattice DNLS equation (1.1):
`i u̇_n + k (u_{n+1} - 2 u_n + u_{n-1}) + |u_n|² u_n = i γ u_n + i δ |u_n|² u_n`
on a time set `I ⊆ ℝ`. -/
def IsInfDNLSSolution (k γ δ : ℝ) (u : ℝ → ℤ → ℂ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ n : ℤ, ∃ du : ℂ,
    HasDerivWithinAt (fun s ↦ u s n) du I t ∧
    Complex.I * du + infLaplacian k (u t) n + cubicNL (u t n) =
      Complex.I * (γ : ℂ) * u t n + Complex.I * (δ : ℂ) * cubicNL (u t n)

lemma isInfDNLSSolution_iff (k γ δ : ℝ) (u : ℝ → ℤ → ℂ) (I : Set ℝ) :
    IsInfDNLSSolution k γ δ u I ↔
      ∀ t ∈ I, ∀ n : ℤ, ∃ du : ℂ,
        HasDerivWithinAt (fun s ↦ u s n) du I t ∧
        Complex.I * du + infLaplacian k (u t) n + cubicNL (u t n) =
          Complex.I * (γ : ℂ) * u t n + Complex.I * (δ : ℂ) * cubicNL (u t n) := by rfl

/-- Constant nonzero boundary condition (1.2):
`lim_{|n| → ∞} u_n(t) = A exp(i A² t)` for every `t ∈ I`. -/
def HasInfNZBC (A : ℝ) (u : ℝ → ℤ → ℂ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    Tendsto (fun n : ℤ ↦ u t n) (cocompact ℤ)
      (𝓝 ((A : ℂ) * Complex.exp (Complex.I * ((A ^ 2 : ℝ) : ℂ) * (t : ℂ))))

lemma hasInfNZBC_iff (A : ℝ) (u : ℝ → ℤ → ℂ) (I : Set ℝ) :
    HasInfNZBC A u I ↔
      ∀ t ∈ I,
        Tendsto (fun n : ℤ ↦ u t n) (cocompact ℤ)
          (𝓝 ((A : ℂ) * Complex.exp (Complex.I * ((A ^ 2 : ℝ) : ℂ) * (t : ℂ)))) := by rfl

/-- Piecewise-constant asymptotic background `ζ_n` from (5.34):
`ζ_n = ζ_-` for `n < 0` and `ζ_n = ζ_+` for `n ≥ 0`. -/
def stepBackground (ζm ζp : ℂ) (n : ℤ) : ℂ :=
  if n < 0 then ζm else ζp

lemma stepBackground_def (ζm ζp : ℂ) (n : ℤ) :
    stepBackground ζm ζp n = if n < 0 then ζm else ζp := by rfl

@[simp]
lemma stepBackground_of_neg (ζm ζp : ℂ) {n : ℤ} (hn : n < 0) :
    stepBackground ζm ζp n = ζm := by
  simp [stepBackground_def, hn]

@[simp]
lemma stepBackground_of_nonneg (ζm ζp : ℂ) {n : ℤ} (hn : 0 ≤ n) :
    stepBackground ζm ζp n = ζp := by
  simp [stepBackground_def, not_lt.mpr hn]

lemma norm_stepBackground {ζm ζp : ℂ} {ζ : ℝ}
    (hm : ‖ζm‖ = ζ) (hp : ‖ζp‖ = ζ) (n : ℤ) :
    ‖stepBackground ζm ζp n‖ = ζ := by
  rw [stepBackground_def]
  split_ifs <;> assumption

/-- Generalized nonzero boundary condition (5.33)–(5.34):
`u_n(t) - exp(i G² t) ζ_n → 0` as `|n| → ∞` for every `t ∈ I`. -/
def HasGenInfNZBC (G : ℝ) (ζm ζp : ℂ) (u : ℝ → ℤ → ℂ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    Tendsto
      (fun n : ℤ ↦
        u t n - Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
          stepBackground ζm ζp n)
      (cocompact ℤ) (𝓝 0)

lemma hasGenInfNZBC_iff (G : ℝ) (ζm ζp : ℂ) (u : ℝ → ℤ → ℂ) (I : Set ℝ) :
    HasGenInfNZBC G ζm ζp u I ↔
      ∀ t ∈ I,
        Tendsto
          (fun n : ℤ ↦
            u t n - Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
              stepBackground ζm ζp n)
          (cocompact ℤ) (𝓝 0) := by rfl

/-- Combined gauge and shift transformation `U_n(t) = u_n(t) exp(-i G² t) - ζ_n` from (2.5)–(2.8)
and Subsection 5.5. -/
noncomputable def gaugeShift (G : ℝ) (ζ : ℤ → ℂ) (u : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  u t n * Complex.exp (-(Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ))) - ζ n

/-- Inverse of `gaugeShift`: `u_n(t) = (U_n(t) + ζ_n) exp(i G² t)` from (2.18). -/
noncomputable def ungaugeShift (G : ℝ) (ζ : ℤ → ℂ) (U : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  (U t n + ζ n) * Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ))

lemma gaugeShift_def (G : ℝ) (ζ : ℤ → ℂ) (u : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    gaugeShift G ζ u t n =
      u t n * Complex.exp (-(Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ))) - ζ n := by rfl

lemma ungaugeShift_def (G : ℝ) (ζ : ℤ → ℂ) (U : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    ungaugeShift G ζ U t n =
      (U t n + ζ n) * Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ)) := by rfl

@[simp]
lemma ungaugeShift_gaugeShift (G : ℝ) (ζ : ℤ → ℂ) (u : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    ungaugeShift G ζ (gaugeShift G ζ u) t n = u t n := by
  simp only [ungaugeShift_def, gaugeShift_def, sub_add_cancel, mul_assoc]
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

@[simp]
lemma gaugeShift_ungaugeShift (G : ℝ) (ζ : ℤ → ℂ) (U : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    gaugeShift G ζ (ungaugeShift G ζ U) t n = U t n := by
  simp only [gaugeShift_def, ungaugeShift_def, mul_assoc]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, add_sub_cancel_right]

/-- Shifted nonlinear operator `ℱ_1(U)_n = -G² (U_n + ζ_n) + |U_n + ζ_n|² (U_n + ζ_n)`
from Section 2 and Subsection 5.5. -/
noncomputable def infF1 (G : ℝ) (ζ : ℤ → ℂ) (U : ℤ → ℂ) (n : ℤ) : ℂ :=
  -((G ^ 2 : ℝ) : ℂ) * (U n + ζ n) + cubicNL (U n + ζ n)

/-- Shifted gain/loss operator `ℱ_2(U)_n = i γ (U_n + ζ_n) + i δ |U_n + ζ_n|² (U_n + ζ_n)`
from Section 2 and Subsection 5.5. -/
noncomputable def infF2 (γ δ : ℝ) (ζ : ℤ → ℂ) (U : ℤ → ℂ) (n : ℤ) : ℂ :=
  Complex.I * (γ : ℂ) * (U n + ζ n) + Complex.I * (δ : ℂ) * cubicNL (U n + ζ n)

/-- Shifted evolution RHS `ℒ(U)_n = i [-Δ_d U_n - Δ_d ζ_n - ℱ_1(U)_n + ℱ_2(U)_n]`
from (2.16) and (5.35). -/
noncomputable def infRHS (k γ δ G : ℝ) (ζ : ℤ → ℂ) (U : ℤ → ℂ) (n : ℤ) : ℂ :=
  Complex.I *
    (-infLaplacian k U n - infLaplacian k ζ n - infF1 G ζ U n + infF2 γ δ ζ U n)

lemma infF1_def (G : ℝ) (ζ : ℤ → ℂ) (U : ℤ → ℂ) (n : ℤ) :
    infF1 G ζ U n = -((G ^ 2 : ℝ) : ℂ) * (U n + ζ n) + cubicNL (U n + ζ n) := by rfl

lemma infF2_def (γ δ : ℝ) (ζ : ℤ → ℂ) (U : ℤ → ℂ) (n : ℤ) :
    infF2 γ δ ζ U n =
      Complex.I * (γ : ℂ) * (U n + ζ n) + Complex.I * (δ : ℂ) * cubicNL (U n + ζ n) := by rfl

lemma infRHS_def (k γ δ G : ℝ) (ζ : ℤ → ℂ) (U : ℤ → ℂ) (n : ℤ) :
    infRHS k γ δ G ζ U n =
      Complex.I *
        (-infLaplacian k U n - infLaplacian k ζ n - infF1 G ζ U n + infF2 γ δ ζ U n) := by rfl

/-! ### Finite Periodic & Dirichlet Lattice Carriers, Norms & Equations -/

/-- Canonical finite-dimensional Hilbert space `ℓ²_per` of `N`-periodic complex sequences,
represented on `ZMod N` so cyclic neighbor indexing `n + 1`, `n - 1` is automatic. -/
abbrev PerSpace (N : ℕ) : Type := EuclideanSpace ℂ (ZMod N)

/-- `h`-weighted real inner product `(φ, ψ)_{ℓ²_per} = h Re ∑_{n=0}^{N-1} φ_n conj(ψ_n)`
from Section 3 (line 248). -/
def perInner {N : ℕ} [NeZero N] (h : ℝ) (u v : PerSpace N) : ℝ :=
  h * ∑ n : ZMod N, (u n * conj (v n)).re

lemma perInner_def {N : ℕ} [NeZero N] (h : ℝ) (u v : PerSpace N) :
    perInner h u v = h * ∑ n : ZMod N, (u n * conj (v n)).re := by rfl

lemma perInner_self {N : ℕ} [NeZero N] (h : ℝ) (u : PerSpace N) :
    perInner h u u = h * ∑ n : ZMod N, ‖u n‖ ^ 2 := by
  rw [perInner_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `h`-weighted `ℓ^p_per` norm `‖u‖_{ℓ^p_per} = (h ∑_{n=0}^{N-1} |u_n|^p)^{1/p}`
from Subsection 2.1 (line 227). -/
noncomputable def perNorm {N : ℕ} [NeZero N] (p h : ℝ) (u : PerSpace N) : ℝ :=
  (h * ∑ n : ZMod N, ‖u n‖ ^ p) ^ (1 / p)

lemma perNorm_def {N : ℕ} [NeZero N] (p h : ℝ) (u : PerSpace N) :
    perNorm p h u = (h * ∑ n : ZMod N, ‖u n‖ ^ p) ^ (1 / p) := by rfl

lemma perNorm_nonneg {N : ℕ} [NeZero N] (p : ℝ) {h : ℝ} (hh : 0 ≤ h) (u : PerSpace N) :
    0 ≤ perNorm p h u := by
  rw [perNorm_def]
  exact Real.rpow_nonneg (mul_nonneg hh (Finset.sum_nonneg fun n _ ↦
    Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `h`-weighted `ℓ²_per` norm `‖u‖_{ℓ²_per} = √(h ∑_{n=0}^{N-1} |u_n|²)`. -/
noncomputable def perL2Norm {N : ℕ} [NeZero N] (h : ℝ) (u : PerSpace N) : ℝ :=
  Real.sqrt (h * ∑ n : ZMod N, ‖u n‖ ^ 2)

lemma perL2Norm_def {N : ℕ} [NeZero N] (h : ℝ) (u : PerSpace N) :
    perL2Norm h u = Real.sqrt (h * ∑ n : ZMod N, ‖u n‖ ^ 2) := by rfl

lemma perL2Norm_nonneg {N : ℕ} [NeZero N] (h : ℝ) (u : PerSpace N) :
    0 ≤ perL2Norm h u :=
  Real.sqrt_nonneg _

lemma perL2Norm_sq {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (u : PerSpace N) :
    perL2Norm h u ^ 2 = h * ∑ n : ZMod N, ‖u n‖ ^ 2 := by
  rw [perL2Norm_def]
  exact Real.sq_sqrt (mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

lemma perL2Norm_eq_sqrt_mul_norm {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (u : PerSpace N) :
    perL2Norm h u = Real.sqrt h * ‖u‖ := by
  rw [perL2Norm_def, EuclideanSpace.norm_eq, Real.sqrt_mul hh]

lemma perL2Norm_eq_perNorm_two {N : ℕ} [NeZero N] (h : ℝ) (u : PerSpace N) :
    perL2Norm h u = perNorm 2 h u := by
  rw [perL2Norm_def, perNorm_def, Real.sqrt_eq_rpow]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Real.rpow_two]

/-- `h`-weighted Dirichlet lattice `ℓ^p_0` norm `(h ∑_{n=1}^{N-1} |u_n|^p)^{1/p}`
on interior nodes `Fin (N - 1)` from Subsection 2.1 (line 232). -/
noncomputable def dirNorm {N : ℕ} (p h : ℝ) (u : Fin (N - 1) → ℂ) : ℝ :=
  (h * ∑ n : Fin (N - 1), ‖u n‖ ^ p) ^ (1 / p)

lemma dirNorm_def {N : ℕ} (p h : ℝ) (u : Fin (N - 1) → ℂ) :
    dirNorm p h u = (h * ∑ n : Fin (N - 1), ‖u n‖ ^ p) ^ (1 / p) := by rfl

/-- Spatially averaged power `P_a[u] = (1/N) ∑_{n=0}^{N-1} |u_n|²` from (3.2). -/
noncomputable def avgPower {N : ℕ} [NeZero N] (u : PerSpace N) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u n‖ ^ 2

lemma avgPower_def {N : ℕ} [NeZero N] (u : PerSpace N) :
    avgPower u = (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u n‖ ^ 2 := by rfl

lemma avgPower_nonneg {N : ℕ} [NeZero N] (u : PerSpace N) : 0 ≤ avgPower u := by
  rw [avgPower_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma perL2Norm_sq_eq_mul_avgPower {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 ≤ h) (u : PerSpace N) :
    perL2Norm h u ^ 2 = (N : ℝ) * h * avgPower u := by
  rw [perL2Norm_sq hh, avgPower_def]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]

lemma avgPower_eq_norm_sq_div {N : ℕ} [NeZero N] (u : PerSpace N) :
    avgPower u = ‖u‖ ^ 2 / (N : ℝ) := by
  rw [avgPower_def, EuclideanSpace.norm_sq_eq]
  ring

/-- Discrete periodic Laplacian `(Δ_d u)_n = k (u_{n+1} - 2 u_n + u_{n-1})` on `PerSpace N`. -/
noncomputable def perLaplacian {N : ℕ} (k : ℝ) (u : PerSpace N) : PerSpace N :=
  WithLp.toLp 2 fun n : ZMod N ↦ (k : ℂ) * (u (n + 1) - 2 * u n + u (n - 1))

@[simp]
lemma perLaplacian_apply {N : ℕ} (k : ℝ) (u : PerSpace N) (n : ZMod N) :
    perLaplacian k u n = (k : ℂ) * (u (n + 1) - 2 * u n + u (n - 1)) := by rfl

/-- Vector field of the periodic DNLS equation (1.1)–(1.3) written as `u̇ = perDNLSVF k γ δ u`:
`u̇_n = i k (u_{n+1} - 2 u_n + u_{n-1}) + i |u_n|² u_n + γ u_n + δ |u_n|² u_n`. -/
noncomputable def perDNLSVF {N : ℕ} (k γ δ : ℝ) (u : PerSpace N) : PerSpace N :=
  WithLp.toLp 2 fun n : ZMod N ↦
    Complex.I * perLaplacian k u n +
      Complex.I * cubicNL (u n) +
      (γ : ℂ) * u n +
      (δ : ℂ) * cubicNL (u n)

@[simp]
lemma perDNLSVF_apply {N : ℕ} (k γ δ : ℝ) (u : PerSpace N) (n : ZMod N) :
    perDNLSVF k γ δ u n =
      Complex.I * perLaplacian k u n +
        Complex.I * cubicNL (u n) +
        (γ : ℂ) * u n +
        (δ : ℂ) * cubicNL (u n) := by rfl

lemma i_mul_perDNLSVF_eq {N : ℕ} (k γ δ : ℝ) (u : PerSpace N) (n : ZMod N) :
    Complex.I * perDNLSVF k γ δ u n + perLaplacian k u n + cubicNL (u n) =
      Complex.I * (γ : ℂ) * u n + Complex.I * (δ : ℂ) * cubicNL (u n) := by
  simp only [perDNLSVF_apply]
  linear_combination (perLaplacian k u n + cubicNL (u n)) * Complex.I_sq

/-- Vector field of the periodic Ablowitz–Ladik lattice (5.6) written as `φ̇ = perALVF k φ`:
`φ̇_n = i k (φ_{n+1} - 2 φ_n + φ_{n-1}) + i |φ_n|² (φ_{n-1} + φ_{n+1})`. -/
noncomputable def perALVF {N : ℕ} (k : ℝ) (φ : PerSpace N) : PerSpace N :=
  WithLp.toLp 2 fun n : ZMod N ↦
    Complex.I * perLaplacian k φ n +
      Complex.I * ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1))

@[simp]
lemma perALVF_apply {N : ℕ} (k : ℝ) (φ : PerSpace N) (n : ZMod N) :
    perALVF k φ n =
      Complex.I * perLaplacian k φ n +
        Complex.I * ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1)) := by rfl

lemma i_mul_perALVF_eq {N : ℕ} (k : ℝ) (φ : PerSpace N) (n : ZMod N) :
    Complex.I * perALVF k φ n + perLaplacian k φ n +
      ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1)) = 0 := by
  simp only [perALVF_apply]
  linear_combination
    (perLaplacian k φ n + ((‖φ n‖ ^ 2 : ℝ) : ℂ) * (φ (n - 1) + φ (n + 1))) * Complex.I_sq

/-- Parameter-generalized Ablowitz–Ladik conserved logarithmic functional
`𝒩_k(φ) = h ∑_{n=0}^{N-1} ln(1 + |φ_n|² / k)`. For `k = 1`, this equals `𝒩` in (5.9). -/
noncomputable def alConservedN {N : ℕ} [NeZero N] (h k : ℝ) (φ : PerSpace N) : ℝ :=
  h * ∑ n : ZMod N, Real.log (1 + ‖φ n‖ ^ 2 / k)

lemma alConservedN_def {N : ℕ} [NeZero N] (h k : ℝ) (φ : PerSpace N) :
    alConservedN h k φ = h * ∑ n : ZMod N, Real.log (1 + ‖φ n‖ ^ 2 / k) := by rfl

lemma alConservedN_one {N : ℕ} [NeZero N] (h : ℝ) (φ : PerSpace N) :
    alConservedN h 1 φ = h * ∑ n : ZMod N, Real.log (1 + ‖φ n‖ ^ 2) := by
  simp [alConservedN_def]

/-! ### Plane Waves & Dispersion Relation -/

/-- Spatial coordinate `x_n = -L + n h` on the periodic lattice `[-L, L]` with spacing
`h = 2 L / N`, where `n` is the canonical representative `ZMod.val n ∈ {0, …, N-1}`. -/
noncomputable def latticeCoord {N : ℕ} (L : ℝ) (n : ZMod N) : ℝ :=
  -L + (n.val : ℝ) * (2 * L / (N : ℝ))

lemma latticeCoord_def {N : ℕ} (L : ℝ) (n : ZMod N) :
    latticeCoord L n = -L + (n.val : ℝ) * (2 * L / (N : ℝ)) := by rfl

/-- Plane wave configuration `w_n(t) = A(t) exp(i (q x_n - Ω(t)))` on `PerSpace N`
with wavenumber `q = K π / L` (eq. 3.3). -/
noncomputable def planeWave {N : ℕ} (L : ℝ) (K : ℕ)
    (A Ω : ℝ → ℝ) (t : ℝ) : PerSpace N :=
  WithLp.toLp 2 fun n : ZMod N ↦
    (A t : ℂ) * Complex.exp
      (Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n - Ω t : ℝ) : ℂ))

@[simp]
lemma planeWave_apply {N : ℕ} (L : ℝ) (K : ℕ)
    (A Ω : ℝ → ℝ) (t : ℝ) (n : ZMod N) :
    planeWave L K A Ω t n =
      (A t : ℂ) * Complex.exp
        (Complex.I * (((K : ℝ) * Real.pi / L * latticeCoord L n - Ω t : ℝ) : ℂ)) := by rfl

/-- Dispersion frequency `ω̃ = 4 k sin²(h q / 2) - A_*²` of the constant-amplitude
plane wave from (3.7). -/
noncomputable def planeWaveDispFreq (k h q Astar : ℝ) : ℝ :=
  4 * k * Real.sin (h * q / 2) ^ 2 - Astar ^ 2

lemma planeWaveDispFreq_def (k h q Astar : ℝ) :
    planeWaveDispFreq k h q Astar = 4 * k * Real.sin (h * q / 2) ^ 2 - Astar ^ 2 := by rfl

/-- Constant-amplitude plane wave `w_{∞,n}(t) = A_* exp(i (q x_n - ω̃ t))` from (3.29). -/
noncomputable def constPlaneWave {N : ℕ} (k L Astar : ℝ) (K : ℕ) (t : ℝ) :
    PerSpace N :=
  planeWave L K (fun _ ↦ Astar)
    (fun s ↦ planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) Astar * s) t

lemma constPlaneWave_def {N : ℕ} (k L Astar : ℝ) (K : ℕ) (t : ℝ) :
    constPlaneWave (N := N) k L Astar K t =
      planeWave L K (fun _ ↦ Astar)
        (fun s ↦ planeWaveDispFreq k (2 * L / (N : ℝ)) ((K : ℝ) * Real.pi / L) Astar * s) t := by
  rfl

/-- Orbit `𝒞_* = { w_∞(t) : t ∈ ℝ }` of the constant-amplitude plane wave from (3.6). -/
noncomputable def planeWaveOrbit {N : ℕ} (k L Astar : ℝ) (K : ℕ) : Set (PerSpace N) :=
  Set.range (constPlaneWave (N := N) k L Astar K)

lemma mem_planeWaveOrbit_iff {N : ℕ} (k L Astar : ℝ) (K : ℕ) (u : PerSpace N) :
    u ∈ planeWaveOrbit k L Astar K ↔ ∃ t : ℝ, constPlaneWave (N := N) k L Astar K t = u := by
  rfl

end Papers.arxiv_2312_03683
