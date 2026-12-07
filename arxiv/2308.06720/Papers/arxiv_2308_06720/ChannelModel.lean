module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v2),
   https://arxiv.org/abs/2308.06720v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Movable-Antenna MIMO Channel Model and Rate Formulation

This module formalizes Section II (System Model and Problem Formulation, eqs. (1)–(11)) of
`arXiv:2308.06720v2`.

## Main declarations

* `Papers.arxiv_2308_06720.IsSeparated`: minimum inter-antenna Euclidean distance constraint
  `‖p i - p j‖ ≥ D` for `i ≠ j`, with squared-norm equivalence `isSeparated_iff_sq`.
* `Papers.arxiv_2308_06720.receivedSignal`: linear MIMO received signal model `y = H x + z`.
* `Papers.arxiv_2308_06720.propagationDistDiff`: far-field signal propagation distance difference
  `x sin θ cos φ + y cos θ`.
* `Papers.arxiv_2308_06720.steeringVector`: far-field transmit/receive movable-antenna array
  steering and response vectors in `k → ℂ`, together with entrywise and unit `L²`-norm theorems
  `norm_steeringVector_apply` and `sum_norm_sq_steeringVector`.
* `Papers.arxiv_2308_06720.losChannelMatrix`, `Papers.arxiv_2308_06720.rayleighChannelMatrix`,
  `Papers.arxiv_2308_06720.channelMatrix`: Rician line-of-sight, Rayleigh spatial-scattering
  integral, and composite MIMO channel matrices, with Dirac-measure link
  `rayleighChannelMatrix_dirac`, exact Frobenius norm identity
  `frobenius_norm_sq_losChannelMatrix`, Rician `K`-factor normalization
  `rician_los_rayleigh_norm_sq_sum`, and limiting regimes (`K = 0` and `K → ∞`, including
  `tendsto_channelMatrix_scaled_los_of_rician_atTop`).
* `Papers.arxiv_2308_06720.signalPlusNoiseMatrix`, `Papers.arxiv_2308_06720.achievableRate`,
  `Papers.arxiv_2308_06720.avgAchievableRate`: instantaneous and expected achievable rates,
  with real-determinant characterization `det_im_signalPlusNoiseMatrix_eq_zero`, lower bound
  `one_le_det_re_signalPlusNoiseMatrix`, non-negativity `achievableRate_nonneg`, strict
  positivity `achievableRate_pos_of_det_re_gt_one`, and single-antenna LOS position invariance
  `achievableRate_losChannelMatrix_finOne_eq`.
* `Papers.arxiv_2308_06720.trace_im_eq_zero_of_posSemidef`,
  `Papers.arxiv_2308_06720.frobenius_norm_le_trace_re_of_posSemidef`: real-trace and Frobenius
  norm bounds for positive semidefinite transmit covariance matrices.
* `Papers.arxiv_2308_06720.IsGeneralFeasible`: feasibility predicate for Problem (11).

## Source correspondence

* Section II, eq. (1) (line 63): `receivedSignal`.
* Section II-A, eqs. (2)–(4) (lines 78–93): `propagationDistDiff`, `steeringVector`,
  `norm_steeringVector_apply`, `sum_norm_sq_steeringVector`.
* Section II-A, eqs. (5)–(8) (lines 96–131, , ):
  `losChannelMatrix`, `rayleighChannelMatrix`, `rayleighChannelMatrix_dirac`, `channelMatrix`,
  `frobenius_norm_sq_losChannelMatrix`, `rician_los_rayleigh_norm_sq_sum`,
  `rician_zero_factor_eq_rayleigh`, `tendsto_rician_rayleigh_power_atTop`,
  `tendsto_rician_los_power_atTop`, `tendsto_channelMatrix_los_of_rician_atTop`,
  `tendsto_channelMatrix_scaled_los_of_rician_atTop`.
* Section II-A, eqs. (9)–(10) (lines 134–146) & Section V-B (line 388): `signalPlusNoiseMatrix`,
  `achievableRate`, `avgAchievableRate`, `det_im_signalPlusNoiseMatrix_eq_zero`,
  `one_le_det_re_signalPlusNoiseMatrix`, `achievableRate_nonneg`,
  `achievableRate_pos_of_det_re_gt_one`, `achievableRate_losChannelMatrix_finOne_eq`,
  `avgAchievableRate_nonneg`.
* Section II-B, eq. (11a)–(11d) (lines 150–158, ): `IsSeparated`,
  `isSeparated_iff_sq`, `trace_im_eq_zero_of_posSemidef`, `IsGeneralFeasible`.

## Formalization notes

No discrepancies in this module (see `Papers/arxiv_2308_06720/CovarianceOptimization.lean` and
`Papers/arxiv_2308_06720/README.md` `## Formalization Notes` for the active vs. inactive
power-constraint multiplier analysis in Proposition 1).
-/

public section

namespace Papers.arxiv_2308_06720

open Matrix Complex MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {k m n : Type*}

/-! ### Section II: Movable-Antenna Coordinates, Separation, and Far-Field Channel Model -/

/-- Minimum pairwise Euclidean distance constraint `‖p i - p j‖ ≥ D` for all `i ≠ j` on an array
of movable-antenna positions `p : k → EuclideanSpace ℝ (Fin 2)` (Section II, line 61). -/
def IsSeparated (D : ℝ) (p : k → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j : k, i ≠ j → D ≤ ‖p i - p j‖

lemma isSeparated_def (D : ℝ) (p : k → EuclideanSpace ℝ (Fin 2)) :
    IsSeparated D p ↔ ∀ i j : k, i ≠ j → D ≤ ‖p i - p j‖ := by
  rfl

/-- Equivalence between the Euclidean distance form `‖p i - p j‖ ≥ D` (Section II, line 61) and
the squared-norm form `‖p i - p j‖ ^ 2 ≥ D ^ 2` (Section II-B, eqs. (11b)–(11c)) for `0 ≤ D`. -/
theorem isSeparated_iff_sq {D : ℝ} (hD : 0 ≤ D) (p : k → EuclideanSpace ℝ (Fin 2)) :
    IsSeparated D p ↔ ∀ i j : k, i ≠ j → D ^ 2 ≤ ‖p i - p j‖ ^ 2 := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · exact pow_le_pow_left₀ hD (h i j hij) 2
  · have hsq := h i j hij
    nlinarith [norm_nonneg (p i - p j), sq_nonneg (‖p i - p j‖ + D)]

/-- Received baseband MIMO signal vector `y = H x + z` (Section II, eq. (1)). -/
def receivedSignal [Fintype n] (H : Matrix m n ℂ) (x : n → ℂ) (z : m → ℂ) : m → ℂ :=
  H *ᵥ x + z

@[simp]
lemma receivedSignal_apply [Fintype n] (H : Matrix m n ℂ) (x : n → ℂ) (z : m → ℂ) (i : m) :
    receivedSignal H x z i = (H *ᵥ x) i + z i := by
  rfl

/-- Far-field signal propagation distance difference `ρ(p, θ, φ) = x sin θ cos φ + y cos θ`
between 2D antenna position `p = (x, y)` and the region origin along elevation angle `θ` and
azimuth angle `φ` (Section II-A, eq. (2) and line 93). -/
def propagationDistDiff (p : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) : ℝ :=
  p 0 * Real.sin θ * Real.cos φ + p 1 * Real.cos θ

lemma propagationDistDiff_def (p : EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    propagationDistDiff p θ φ = p 0 * Real.sin θ * Real.cos φ + p 1 * Real.cos θ := by
  rfl

@[simp]
lemma propagationDistDiff_zero (θ φ : ℝ) :
    propagationDistDiff (0 : EuclideanSpace ℝ (Fin 2)) θ φ = 0 := by
  simp [propagationDistDiff]

/-- Far-field array steering / response vector `a(p, θ, φ) ∈ ℂ^k` with `i`-th entry
`(1 / √|k|) exp(-j (2π / lam) ρ(p_i, θ, φ))` (Section II-A, eqs. (3) and (4)). -/
def steeringVector [Fintype k] (lam : ℝ) (p : k → EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) : k → ℂ :=
  fun i ↦ ((1 / Real.sqrt (Fintype.card k) : ℝ) : ℂ) *
    Complex.exp (-((2 * Real.pi / lam * propagationDistDiff (p i) θ φ : ℝ) : ℂ) * Complex.I)

lemma steeringVector_apply [Fintype k] (lam : ℝ) (p : k → EuclideanSpace ℝ (Fin 2))
    (θ φ : ℝ) (i : k) :
    steeringVector lam p θ φ i =
      ((1 / Real.sqrt (Fintype.card k) : ℝ) : ℂ) *
        Complex.exp (-((2 * Real.pi / lam *
          propagationDistDiff (p i) θ φ : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- Every component of `steeringVector` has constant modulus `1 / √|k|`, independent of the
antenna position `p i`, carrier wavelength `lam`, and angles `(θ, φ)`. -/
@[simp]
theorem norm_steeringVector_apply [Fintype k] (lam : ℝ) (p : k → EuclideanSpace ℝ (Fin 2))
    (θ φ : ℝ) (i : k) :
    ‖steeringVector lam p θ φ i‖ = 1 / Real.sqrt (Fintype.card k) := by
  rw [steeringVector_apply, norm_mul]
  have hexp :
      -(((2 * Real.pi / lam * propagationDistDiff (p i) θ φ : ℝ) : ℂ)) * Complex.I =
        ((-(2 * Real.pi / lam * propagationDistDiff (p i) θ φ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  positivity

/-- The array steering/response vector `steeringVector` has unit Euclidean norm squared
`∑ i, ‖a(p, θ, φ)_i‖^2 = 1` whenever the antenna index set `k` is nonempty. -/
theorem sum_norm_sq_steeringVector [Fintype k] [Nonempty k] (lam : ℝ)
    (p : k → EuclideanSpace ℝ (Fin 2)) (θ φ : ℝ) :
    (∑ i : k, ‖steeringVector lam p θ φ i‖ ^ 2) = 1 := by
  have hcard : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [norm_steeringVector_apply, div_pow, one_pow, Real.sq_sqrt (le_of_lt hcard),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel (ne_of_gt hcard)

/-- Line-of-sight (Rician deterministic) MIMO channel matrix component
`H̄(t, r) = c₀ a_R(r, θ_{R,0}, φ_{R,0}) a_T^H(t, θ_{T,0}, φ_{T,0})`
(Section II-A, eq. (7a), ). -/
def losChannelMatrix [Fintype m] [Fintype n] (lam : ℝ) (c₀ : ℂ) (θR₀ φR₀ θT₀ φT₀ : ℝ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) : Matrix m n ℂ :=
  c₀ • Matrix.vecMulVec (steeringVector lam r θR₀ φR₀) (star (steeringVector lam t θT₀ φT₀))

@[simp]
lemma losChannelMatrix_apply [Fintype m] [Fintype n] (lam : ℝ) (c₀ : ℂ) (θR₀ φR₀ θT₀ φT₀ : ℝ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) (i : m) (j : n) :
    losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ t r i j =
      c₀ * (steeringVector lam r θR₀ φR₀ i * star (steeringVector lam t θT₀ φT₀ j)) := by
  simp [losChannelMatrix, Matrix.vecMulVec_apply]

/-- Rayleigh multipath spatial-scattering MIMO channel matrix component
`H̃(t, r, G) = ∭∫ G̃(θ_T, φ_T, θ_R, φ_R) a_R(r, θ_R, φ_R) a_T^H(t, θ_T, φ_T) dθ_T dφ_T dθ_R dφ_R`
integrated against an angular scattering measure `μ` on `ℝ × ℝ × ℝ × ℝ` with tuples
`(θ_T, φ_T, θ_R, φ_R)` (Section II-A, eq. (7b), ). -/
def rayleighChannelMatrix [Fintype m] [Fintype n] (lam : ℝ)
    (μ : Measure (ℝ × ℝ × ℝ × ℝ)) (Gtilde : ℝ × ℝ × ℝ × ℝ → ℂ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) : Matrix m n ℂ :=
  Matrix.of fun i j ↦
    ∫ ω, Gtilde ω * steeringVector lam r ω.2.2.1 ω.2.2.2 i *
      star (steeringVector lam t ω.1 ω.2.1 j) ∂μ

@[simp]
lemma rayleighChannelMatrix_apply [Fintype m] [Fintype n] (lam : ℝ)
    (μ : Measure (ℝ × ℝ × ℝ × ℝ)) (Gtilde : ℝ × ℝ × ℝ × ℝ → ℂ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) (i : m) (j : n) :
    rayleighChannelMatrix lam μ Gtilde t r i j =
      ∫ ω, Gtilde ω * steeringVector lam r ω.2.2.1 ω.2.2.2 i *
        star (steeringVector lam t ω.1 ω.2.1 j) ∂μ := by
  rfl

/-- Dirac-measure link between eq. (5) and eq. (7a)–(7b): integrating the spatial spreading
kernel against the point mass `Measure.dirac (θT₀, φT₀, θR₀, φR₀)` with path gain `c₀` yields
precisely the line-of-sight Rician channel matrix `losChannelMatrix`. -/
theorem rayleighChannelMatrix_dirac [Fintype m] [Fintype n] (lam : ℝ) (c₀ : ℂ)
    (θR₀ φR₀ θT₀ φT₀ : ℝ) (t : n → EuclideanSpace ℝ (Fin 2))
    (r : m → EuclideanSpace ℝ (Fin 2)) :
    rayleighChannelMatrix lam (Measure.dirac (θT₀, φT₀, θR₀, φR₀)) (fun _ ↦ c₀) t r =
      losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ t r := by
  ext i j
  simp [rayleighChannelMatrix_apply, losChannelMatrix_apply, mul_assoc]

/-- Far-field angular integration domain `[0, π] × [0, π] × [0, π] × [0, π]` for the AoD/AoA
quadruple `(θ_T, φ_T, θ_R, φ_R)` (Section II-A, line 76 and eq. (7b), lines 118–121). -/
def rayleighAngularDomain : Set (ℝ × ℝ × ℝ × ℝ) :=
  (Set.Icc 0 Real.pi) ×ˢ (Set.Icc 0 Real.pi) ×ˢ (Set.Icc 0 Real.pi) ×ˢ (Set.Icc 0 Real.pi)

lemma rayleighAngularDomain_def :
    rayleighAngularDomain =
      (Set.Icc 0 Real.pi) ×ˢ (Set.Icc 0 Real.pi) ×ˢ
        (Set.Icc 0 Real.pi) ×ˢ (Set.Icc 0 Real.pi) := by
  rfl

/-- Rayleigh spatial-scattering MIMO channel matrix specialized to the `[0, π]^4` Lebesgue
angular integration domain of Section II-A (line 76 and eq. (7b), lines 118–121), i.e.,
`μ = volume.restrict ([0, π] × [0, π] × [0, π] × [0, π])`. -/
def rayleighChannelMatrixIcc [Fintype m] [Fintype n] (lam : ℝ)
    (Gtilde : ℝ × ℝ × ℝ × ℝ → ℂ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) : Matrix m n ℂ :=
  rayleighChannelMatrix lam (volume.restrict rayleighAngularDomain) Gtilde t r

lemma rayleighChannelMatrixIcc_def [Fintype m] [Fintype n] (lam : ℝ)
    (Gtilde : ℝ × ℝ × ℝ × ℝ → ℂ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) :
    rayleighChannelMatrixIcc lam Gtilde t r =
      rayleighChannelMatrix lam (volume.restrict rayleighAngularDomain) Gtilde t r := by
  rfl

@[simp]
lemma rayleighChannelMatrixIcc_apply [Fintype m] [Fintype n] (lam : ℝ)
    (Gtilde : ℝ × ℝ × ℝ × ℝ → ℂ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) (i : m) (j : n) :
    rayleighChannelMatrixIcc lam Gtilde t r i j =
      ∫ ω in rayleighAngularDomain, Gtilde ω * steeringVector lam r ω.2.2.1 ω.2.2.2 i *
        star (steeringVector lam t ω.1 ω.2.1 j) := by
  rfl

/-- Composite far-field Rician + Rayleigh MIMO channel matrix `H = H̄ + H̃`
(Section II-A, eq. (6), ). -/
def channelMatrix (Hbar Htilde : Matrix m n ℂ) : Matrix m n ℂ :=
  Hbar + Htilde

@[simp]
lemma channelMatrix_apply (Hbar Htilde : Matrix m n ℂ) (i : m) (j : n) :
    channelMatrix Hbar Htilde i j = Hbar i j + Htilde i j := by
  rfl

/-- The squared Frobenius norm of any complex matrix `A : Matrix m n ℂ` equals the sum of squared
entrywise norms `∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem frobenius_norm_sq [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Complex.sq_norm]

/-- Frobenius norm bound for the Rayleigh multipath spatial-scattering channel matrix:
for any angular measure `μ` and kernel `Gtilde`,
`‖rayleighChannelMatrix lam μ Gtilde t r‖ ≤ ∫ ω, ‖Gtilde ω‖ ∂μ`, independent of antenna
positions `t` and `r`. -/
theorem norm_rayleighChannelMatrix_le [Fintype m] [Fintype n] (lam : ℝ)
    (μ : Measure (ℝ × ℝ × ℝ × ℝ)) (Gtilde : ℝ × ℝ × ℝ × ℝ → ℂ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) :
    ‖rayleighChannelMatrix lam μ Gtilde t r‖ ≤ ∫ ω, ‖Gtilde ω‖ ∂μ := by
  have hint_nonneg : 0 ≤ ∫ ω, ‖Gtilde ω‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  by_cases hm : Nonempty m
  · by_cases hn : Nonempty n
    · have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
      have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
      have hentry : ∀ (i : m) (j : n),
          ‖rayleighChannelMatrix lam μ Gtilde t r i j‖ ≤
            (1 / Real.sqrt (Fintype.card m) * (1 / Real.sqrt (Fintype.card n))) *
              ∫ ω, ‖Gtilde ω‖ ∂μ := by
        intro i j
        rw [rayleighChannelMatrix_apply]
        calc
          ‖∫ ω, Gtilde ω * steeringVector lam r ω.2.2.1 ω.2.2.2 i *
              star (steeringVector lam t ω.1 ω.2.1 j) ∂μ‖
            ≤ ∫ ω, ‖Gtilde ω * steeringVector lam r ω.2.2.1 ω.2.2.2 i *
                star (steeringVector lam t ω.1 ω.2.1 j)‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ = ∫ ω, (1 / Real.sqrt (Fintype.card m) * (1 / Real.sqrt (Fintype.card n))) *
                ‖Gtilde ω‖ ∂μ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
              dsimp only
              rw [norm_mul, norm_mul, norm_star, norm_steeringVector_apply,
                norm_steeringVector_apply]
              ring
          _ = (1 / Real.sqrt (Fintype.card m) * (1 / Real.sqrt (Fintype.card n))) *
                ∫ ω, ‖Gtilde ω‖ ∂μ :=
              integral_const_mul _ _
      have hsq : ‖rayleighChannelMatrix lam μ Gtilde t r‖ ^ 2 ≤ (∫ ω, ‖Gtilde ω‖ ∂μ) ^ 2 := by
        rw [frobenius_norm_sq]
        have hsum_le :
            ∑ i : m, ∑ j : n, ‖rayleighChannelMatrix lam μ Gtilde t r i j‖ ^ 2 ≤
              ∑ _i : m, ∑ _j : n,
                ((1 / Real.sqrt (Fintype.card m) * (1 / Real.sqrt (Fintype.card n))) *
                  ∫ ω, ‖Gtilde ω‖ ∂μ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
        refine hsum_le.trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, div_pow, one_pow,
          Real.sq_sqrt (le_of_lt hm_pos), Real.sq_sqrt (le_of_lt hn_pos)]
        have hm_ne : (Fintype.card m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hn_ne : (Fintype.card n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hm_ne, hn_ne]
      nlinarith [norm_nonneg (rayleighChannelMatrix lam μ Gtilde t r)]
    · have hsq0 : ‖rayleighChannelMatrix lam μ Gtilde t r‖ ^ 2 = 0 := by
        rw [frobenius_norm_sq]
        have : IsEmpty n := not_nonempty_iff.mp hn
        simp
      have hnorm0 : ‖rayleighChannelMatrix lam μ Gtilde t r‖ = 0 := sq_eq_zero_iff.mp hsq0
      rw [hnorm0]
      exact hint_nonneg
  · have hsq0 : ‖rayleighChannelMatrix lam μ Gtilde t r‖ ^ 2 = 0 := by
      rw [frobenius_norm_sq]
      have : IsEmpty m := not_nonempty_iff.mp hm
      simp
    have hnorm0 : ‖rayleighChannelMatrix lam μ Gtilde t r‖ = 0 := sq_eq_zero_iff.mp hsq0
    rw [hnorm0]
    exact hint_nonneg

/-- The squared Frobenius norm of the line-of-sight Rician channel matrix `H̄(t, r)` equals
`‖c₀‖ ^ 2` for any antenna positions `t` and `r`, so the Rician normalization
`‖H̄‖ ^ 2 = K / (K + 1)` of eq. (8) holds if and only if `‖c₀‖ ^ 2 = K / (K + 1)`. -/
theorem frobenius_norm_sq_losChannelMatrix [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (lam : ℝ) (c₀ : ℂ) (θR₀ φR₀ θT₀ φT₀ : ℝ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2)) :
    ‖losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ t r‖ ^ 2 = ‖c₀‖ ^ 2 := by
  rw [frobenius_norm_sq]
  have hentry : ∀ i : m, ∀ j : n,
      ‖losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ t r i j‖ ^ 2 =
        ‖c₀‖ ^ 2 * ‖steeringVector lam r θR₀ φR₀ i‖ ^ 2 *
          ‖steeringVector lam t θT₀ φT₀ j‖ ^ 2 := by
    intro i j
    rw [losChannelMatrix_apply, norm_mul, norm_mul, norm_star]
    ring
  simp_rw [hentry, ← Finset.mul_sum, sum_norm_sq_steeringVector, mul_one, ← Finset.mul_sum,
    sum_norm_sq_steeringVector, mul_one]

/-- Under the Rician factor normalization `‖H̄‖ ^ 2 = K / (K + 1)` and
`‖H̃‖ ^ 2 = 1 / (K + 1)` (Section II-A, eq. (8)), the normalized deterministic and scattered
component powers sum to `1` for any `K > -1`. -/
theorem rician_los_rayleigh_norm_sq_sum [Fintype m] [Fintype n]
    {Hbar Htilde : Matrix m n ℂ} {K : ℝ} (hK : -1 < K)
    (hBar : ‖Hbar‖ ^ 2 = K / (K + 1)) (hTilde : ‖Htilde‖ ^ 2 = 1 / (K + 1)) :
    ‖Hbar‖ ^ 2 + ‖Htilde‖ ^ 2 = 1 := by
  rw [hBar, hTilde, ← add_div]
  exact div_self (by linarith)

/-- Rayleigh-fading degradation at `K = 0` (Section II-A, line 131): when `‖H̄‖^2 = 0 / (0 + 1)`
and `‖H̃‖^2 = 1 / (0 + 1)`, the line-of-sight component vanishes (`H̄ = 0`), the composite channel
reduces to `H̃`, and `‖H̃‖^2 = 1`. -/
theorem rician_zero_factor_eq_rayleigh [Fintype m] [Fintype n]
    {Hbar Htilde : Matrix m n ℂ}
    (hBar : ‖Hbar‖ ^ 2 = (0 : ℝ) / (0 + 1)) (hTilde : ‖Htilde‖ ^ 2 = 1 / ((0 : ℝ) + 1)) :
    Hbar = 0 ∧ channelMatrix Hbar Htilde = Htilde ∧ ‖Htilde‖ ^ 2 = 1 := by
  have hbar0 : Hbar = 0 := by
    have hsq : ‖Hbar‖ ^ 2 = 0 := by simpa using hBar
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have ht1 : ‖Htilde‖ ^ 2 = 1 := by simpa using hTilde
  refine ⟨hbar0, ?_, ht1⟩
  simp [channelMatrix, hbar0]

/-- Deterministic-channel limit as `K → ∞` (Section II-A, line 131): the Rayleigh power weight
`1 / (K + 1)` converges to `0`. -/
theorem tendsto_rician_rayleigh_power_atTop :
    Tendsto (fun K : ℝ ↦ 1 / (K + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun K : ℝ ↦ K + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1

/-- Deterministic-channel limit as `K → ∞` (Section II-A, line 131): the line-of-sight power
weight `K / (K + 1)` converges to `1`. -/
theorem tendsto_rician_los_power_atTop :
    Tendsto (fun K : ℝ ↦ K / (K + 1)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun K : ℝ ↦ 1 - 1 / (K + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_rician_rayleigh_power_atTop
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  have hK1 : K + 1 ≠ 0 := by linarith
  field_simp [hK1]
  ring

/-- Matrix-level deterministic-channel degradation as `K → ∞` (Section II-A, line 131): for any
family of Rayleigh components `Htilde K` normalized by `‖Htilde K‖ ^ 2 = 1 / (K + 1)` and fixed
deterministic component `Hbar`, `Htilde K → 0` and `channelMatrix Hbar (Htilde K) → Hbar`. -/
theorem tendsto_channelMatrix_los_of_rician_atTop [Fintype m] [Fintype n]
    (Hbar : Matrix m n ℂ) (Htilde : ℝ → Matrix m n ℂ)
    (hTilde : ∀ᶠ K : ℝ in atTop, ‖Htilde K‖ ^ 2 = 1 / (K + 1)) :
    Tendsto Htilde atTop (𝓝 0) ∧
      Tendsto (fun K ↦ channelMatrix Hbar (Htilde K)) atTop (𝓝 Hbar) := by
  have hnorm : Tendsto (fun K ↦ ‖Htilde K‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun K : ℝ ↦ Real.sqrt (1 / (K + 1))) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp tendsto_rician_rayleigh_power_atTop
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hTilde] with K hK
    rw [← hK, Real.sqrt_sq (norm_nonneg _)]
  have hzero : Tendsto Htilde atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  refine ⟨hzero, ?_⟩
  simpa [channelMatrix] using tendsto_const_nhds.add hzero

/-- Matrix-level deterministic-channel limit as `K → ∞` with explicit Rician LOS power scaling
`H̄(K) = √(K / (K + 1)) • H̄₀` (Section II-A, eq. (8) and line 131): whenever `‖H̄₀‖ = 1` and
`K ≥ 0`, `‖H̄(K)‖ ^ 2 = K / (K + 1)`, and together with `‖H̃(K)‖ ^ 2 = 1 / (K + 1)` eventually as
`K → ∞`, `channelMatrix (√(K / (K + 1)) • H̄₀) (H̃(K)) → H̄₀`. -/
theorem tendsto_channelMatrix_scaled_los_of_rician_atTop [Fintype m] [Fintype n]
    (Hbar0 : Matrix m n ℂ) (Htilde : ℝ → Matrix m n ℂ)
    (hTilde : ∀ᶠ K : ℝ in atTop, ‖Htilde K‖ ^ 2 = 1 / (K + 1)) :
    Tendsto (fun K : ℝ ↦ channelMatrix ((Real.sqrt (K / (K + 1)) : ℝ) • Hbar0) (Htilde K))
      atTop (𝓝 Hbar0) := by
  have hsqrt : Tendsto (fun K : ℝ ↦ Real.sqrt (K / (K + 1))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp tendsto_rician_los_power_atTop
  have hlos : Tendsto (fun K : ℝ ↦ (Real.sqrt (K / (K + 1)) : ℝ) • Hbar0) atTop (𝓝 Hbar0) := by
    simpa [one_smul] using hsqrt.smul_const Hbar0
  have hzero : Tendsto Htilde atTop (𝓝 0) :=
    (tendsto_channelMatrix_los_of_rician_atTop Hbar0 Htilde hTilde).1
  simpa [channelMatrix] using hlos.add hzero

/-! ### Section II-A & II-B: Achievable Rate and General Movement Mode Problem Formulation -/

/-- Signal-plus-noise normalized covariance matrix `I_M + (1 / σ^2) H Q H^H` inside the
achievable rate formula (Section II-A, eq. (9)). -/
def signalPlusNoiseMatrix [Fintype n] [DecidableEq m] (σ : ℝ) (H : Matrix m n ℂ)
    (Q : Matrix n n ℂ) : Matrix m m ℂ :=
  1 + (1 / σ ^ 2 : ℝ) • (H * Q * Hᴴ)

lemma signalPlusNoiseMatrix_def [Fintype n] [DecidableEq m] (σ : ℝ) (H : Matrix m n ℂ)
    (Q : Matrix n n ℂ) :
    signalPlusNoiseMatrix σ H Q = 1 + (1 / σ ^ 2 : ℝ) • (H * Q * Hᴴ) := by
  rfl

private lemma posSemidef_channel_quad [Fintype n] (H : Matrix m n ℂ)
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    (H * Q * Hᴴ).PosSemidef := by
  simpa only [conjTranspose_conjTranspose] using hQ.conjTranspose_mul_mul_same Hᴴ

/-- If `Q` is positive semidefinite, then the signal-plus-noise matrix
`I_M + (1 / σ^2) H Q H^H` is positive semidefinite. -/
theorem posSemidef_signalPlusNoiseMatrix [Fintype n] [DecidableEq m]
    (σ : ℝ) (H : Matrix m n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    (signalPlusNoiseMatrix σ H Q).PosSemidef := by
  have h1 : (0 : ℝ) ≤ 1 / σ ^ 2 := by positivity
  exact Matrix.PosSemidef.one.add ((posSemidef_channel_quad H hQ).smul h1)

/-- For any positive semidefinite matrix `M : Matrix m m ℂ`, `(1 + M).det` equals the cast of
the product of `1 + λ_i` over the real eigenvalues `λ_i ≥ 0` of `M`. -/
theorem det_one_add_posSemidef_eq_prod [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) :
    (1 + M).det = ((∏ i : m, (1 + hM.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
  let U := hM.isHermitian.eigenvectorUnitary
  have hspec := hM.isHermitian.spectral_theorem
  have h1 : (1 : Matrix m m ℂ) = Unitary.conjStarAlgAut ℂ _ U 1 := by simp
  have hsum : 1 + M =
      Unitary.conjStarAlgAut ℂ _ U
        (diagonal fun i : m ↦ (1 : ℂ) + (hM.isHermitian.eigenvalues i : ℂ)) := by
    conv_lhs => rw [h1, hspec]
    rw [← map_add]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsum, Unitary.conjStarAlgAut_apply, det_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul, det_diagonal]
  push_cast
  rfl

/-- For any positive semidefinite transmit covariance matrix `Q`, the determinant of
`signalPlusNoiseMatrix σ H Q` is purely real (`im = 0`), confirming that taking `.re` in
`achievableRate` drops no imaginary component. -/
theorem det_im_signalPlusNoiseMatrix_eq_zero [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) (H : Matrix m n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    (signalPlusNoiseMatrix σ H Q).det.im = 0 := by
  have hM : ((1 / σ ^ 2 : ℝ) • (H * Q * Hᴴ)).PosSemidef :=
    (posSemidef_channel_quad H hQ).smul (by positivity)
  rw [signalPlusNoiseMatrix_def, det_one_add_posSemidef_eq_prod hM, ofReal_im]

/-- For any positive semidefinite matrix `M : Matrix m m ℂ`, `1 ≤ (1 + M).det.re`. -/
theorem one_le_det_re_one_add_posSemidef [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) :
    1 ≤ (1 + M).det.re := by
  rw [det_one_add_posSemidef_eq_prod hM, ofReal_re]
  suffices ∀ s : Finset m, 1 ≤ ∏ i ∈ s, (1 + hM.isHermitian.eigenvalues i) from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    nlinarith [hM.eigenvalues_nonneg a]

/-- For any positive semidefinite transmit covariance matrix `Q`, the determinant of the
signal-plus-noise matrix `I_M + (1 / σ^2) H Q H^H` has real part at least `1`, ensuring that
the base-2 logarithm in eq. (9) is evaluated strictly on `[1, ∞)`. -/
theorem one_le_det_re_signalPlusNoiseMatrix [Fintype m] [Fintype n] [DecidableEq m]
    (σ : ℝ) (H : Matrix m n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    1 ≤ (signalPlusNoiseMatrix σ H Q).det.re := by
  have hM : ((1 / σ ^ 2 : ℝ) • (H * Q * Hᴴ)).PosSemidef :=
    (posSemidef_channel_quad H hQ).smul (by positivity)
  exact one_le_det_re_one_add_posSemidef hM

/-- Instantaneous achievable rate
`s(t, r, Q, G) = log₂ det(I_M + (1 / σ^2) H(t, r, G) Q H^H(t, r, G))`
given channel matrix `H = H(t, r, G)` and transmit covariance `Q` (Section II-A, eq. (9)). -/
def achievableRate [Fintype m] [Fintype n] [DecidableEq m] (σ : ℝ)
    (H : Matrix m n ℂ) (Q : Matrix n n ℂ) : ℝ :=
  Real.logb 2 (signalPlusNoiseMatrix σ H Q).det.re

lemma achievableRate_def [Fintype m] [Fintype n] [DecidableEq m] (σ : ℝ)
    (H : Matrix m n ℂ) (Q : Matrix n n ℂ) :
    achievableRate σ H Q = Real.logb 2 (signalPlusNoiseMatrix σ H Q).det.re := by
  rfl

@[simp]
lemma achievableRate_zero_cov [Fintype m] [Fintype n] [DecidableEq m] (σ : ℝ)
    (H : Matrix m n ℂ) :
    achievableRate σ H 0 = 0 := by
  simp [achievableRate, signalPlusNoiseMatrix]

/-- For any positive semidefinite transmit covariance matrix `Q`, the instantaneous achievable
rate `s(t, r, Q, G)` is non-negative. -/
theorem achievableRate_nonneg [Fintype m] [Fintype n] [DecidableEq m] (σ : ℝ)
    (H : Matrix m n ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    0 ≤ achievableRate σ H Q :=
  Real.logb_nonneg (by norm_num) (one_le_det_re_signalPlusNoiseMatrix σ H hQ)

/-- Whenever `1 < (signalPlusNoiseMatrix σ H Q).det.re`, the instantaneous achievable rate is
strictly positive. -/
theorem achievableRate_pos_of_det_re_gt_one [Fintype m] [Fintype n] [DecidableEq m] (σ : ℝ)
    (H : Matrix m n ℂ) (Q : Matrix n n ℂ)
    (hdet : 1 < (signalPlusNoiseMatrix σ H Q).det.re) :
    0 < achievableRate σ H Q :=
  Real.logb_pos (by norm_num) hdet

/-- For `M = N = 1` (`Fin 1`), the pure LOS channel achievable rate depends only on `‖c₀‖` and `Q`
and is invariant under changes in the antenna positions `(t, r)` (Section V-B, line 388). -/
theorem achievableRate_losChannelMatrix_finOne_eq (σ lam : ℝ) (c₀ : ℂ) (θR₀ φR₀ θT₀ φT₀ : ℝ)
    (t₁ t₂ r₁ r₂ : Fin 1 → EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 1) (Fin 1) ℂ) :
    achievableRate σ (losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ t₁ r₁) Q =
      achievableRate σ (losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ t₂ r₂) Q := by
  have hgram : ∀ (t r : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      let H := losChannelMatrix lam c₀ θR₀ φR₀ θT₀ φT₀ t r
      H * Q * Hᴴ = Matrix.of (fun (_ _ : Fin 1) ↦ ((‖c₀‖ ^ 2 : ℝ) : ℂ) * Q 0 0) := by
    intro t r H
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
    have hnorm : ‖H 0 0‖ = ‖c₀‖ := by
      dsimp [H]
      rw [losChannelMatrix_apply, norm_mul, norm_mul, norm_star,
        norm_steeringVector_apply, norm_steeringVector_apply]
      simp
    have hmul_star : H 0 0 * star (H 0 0) = ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm, hnorm]
    calc
      H 0 0 * Q 0 0 * star (H 0 0) = (H 0 0 * star (H 0 0)) * Q 0 0 := by ring
      _ = ((‖c₀‖ ^ 2 : ℝ) : ℂ) * Q 0 0 := by rw [hmul_star]
  rw [achievableRate_def, achievableRate_def, signalPlusNoiseMatrix_def,
    signalPlusNoiseMatrix_def, hgram t₁ r₁, hgram t₂ r₂]

/-- Average achievable rate `f(t, r, Q) = 𝔼_G[s(t, r, Q, G)]` integrated over the probability
distribution `μG` of the random spatial spreading state (Section II-A, eq. (10)). -/
def avgAchievableRate [Fintype m] [Fintype n] [DecidableEq m] {Ω : Type*} [MeasurableSpace Ω]
    (μG : Measure Ω) (σ : ℝ)
    (H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → Ω → Matrix m n ℂ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
    (Q : Matrix n n ℂ) : ℝ :=
  ∫ ω, achievableRate σ (H t r ω) Q ∂μG

lemma avgAchievableRate_def [Fintype m] [Fintype n] [DecidableEq m]
    {Ω : Type*} [MeasurableSpace Ω] (μG : Measure Ω) (σ : ℝ)
    (H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → Ω → Matrix m n ℂ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
    (Q : Matrix n n ℂ) :
    avgAchievableRate μG σ H t r Q = ∫ ω, achievableRate σ (H t r ω) Q ∂μG := by
  rfl

/-- For any positive semidefinite transmit covariance matrix `Q`, the average achievable rate
`f(t, r, Q)` is non-negative. -/
theorem avgAchievableRate_nonneg [Fintype m] [Fintype n] [DecidableEq m]
    {Ω : Type*} [MeasurableSpace Ω] (μG : Measure Ω) (σ : ℝ)
    (H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → Ω → Matrix m n ℂ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    0 ≤ avgAchievableRate μG σ H t r Q :=
  integral_nonneg fun ω ↦ achievableRate_nonneg σ (H t r ω) hQ

/-- For any positive semidefinite matrix `Q : Matrix n n ℂ`, its trace is purely real (`im = 0`),
confirming that the power budget `Q.trace.re ≤ P` in eq. (11d) drops no imaginary part. -/
theorem trace_im_eq_zero_of_posSemidef [Fintype n] {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    Q.trace.im = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact (Complex.nonneg_iff.mp hQ.diag_nonneg).2.symm

/-- For any positive semidefinite matrix `Q : Matrix n n ℂ`, the Frobenius norm is bounded above
by the trace: `‖Q‖ ≤ Q.trace.re`. -/
theorem frobenius_norm_le_trace_re_of_posSemidef [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    ‖Q‖ ≤ Q.trace.re := by
  have htr : Q.trace.re = ∑ i : n, hQ.isHermitian.eigenvalues i := by
    have h1 := congrArg Complex.re hQ.isHermitian.trace_eq_sum_eigenvalues
    simpa [Complex.re_sum] using h1
  have hsq : ‖Q‖ ^ 2 = ∑ i : n, hQ.isHermitian.eigenvalues i ^ 2 := by
    let U := hQ.isHermitian.eigenvectorUnitary
    have hspec : Q =
        (U : Matrix n n ℂ) * diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ)) *
          (U : Matrix n n ℂ)ᴴ := by
      have hst := hQ.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hst
      exact hst
    have hQ2 : (Qᴴ * Q).trace.re = ‖Q‖ ^ 2 := by
      rw [frobenius_norm_sq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def]
    have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
      rw [← star_eq_conjTranspose, Unitary.coe_star_mul_self]
    have hmul :
        (Qᴴ * Q).trace =
          (diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ)) *
            diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ))).trace := by
      rw [hQ.isHermitian.eq]
      conv_lhs => rw [hspec]
      calc
        (((U : Matrix n n ℂ) * diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
            ((U : Matrix n n ℂ) * diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ)) *
              (U : Matrix n n ℂ)ᴴ)).trace
          = ((U : Matrix n n ℂ) *
              (diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ)) *
                (((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
                  diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ)))) *
              (U : Matrix n n ℂ)ᴴ).trace := by
            simp only [mul_assoc]
        _ = ((U : Matrix n n ℂ) *
              (diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ)) *
                diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ))) *
              (U : Matrix n n ℂ)ᴴ).trace := by
            rw [hU, one_mul]
        _ = (diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ)) *
              diagonal (fun i ↦ (hQ.isHermitian.eigenvalues i : ℂ))).trace := by
            rw [trace_mul_cycle, hU, one_mul]
    rw [← hQ2, hmul]
    simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum, sq]
  have htr_nonneg : 0 ≤ Q.trace.re := by
    rw [htr]
    exact Finset.sum_nonneg fun i _ ↦ hQ.eigenvalues_nonneg i
  have hle_sq : ‖Q‖ ^ 2 ≤ Q.trace.re ^ 2 := by
    rw [hsq, htr]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hQ.eigenvalues_nonneg i
  nlinarith [norm_nonneg Q]

/-- Feasibility predicate for the original joint antenna-position and transmit-beamforming
optimization problem in the general movement mode (Section II-B, Problem (11),
). -/
def IsGeneralFeasible [Fintype n] (Ct Cr : Set (EuclideanSpace ℝ (Fin 2))) (D P : ℝ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
    (Q : Matrix n n ℂ) : Prop :=
  (∀ i, t i ∈ Ct) ∧ (∀ j, r j ∈ Cr) ∧ Q.PosSemidef ∧
    IsSeparated D t ∧ IsSeparated D r ∧ Q.trace.re ≤ P

lemma isGeneralFeasible_iff [Fintype n] (Ct Cr : Set (EuclideanSpace ℝ (Fin 2))) (D P : ℝ)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
    (Q : Matrix n n ℂ) :
    IsGeneralFeasible Ct Cr D P t r Q ↔
      (∀ i, t i ∈ Ct) ∧ (∀ j, r j ∈ Cr) ∧ Q.PosSemidef ∧
        IsSeparated D t ∧ IsSeparated D r ∧ Q.trace.re ≤ P := by
  rfl

end

end Papers.arxiv_2308_06720
