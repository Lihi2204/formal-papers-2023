module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Polyharmonic.FundamentalSolution
public import PaperLib.Geometry.Riemannian.SphereSobolev.GjmsOperator
public import Papers.arxiv_2307_05401.Pohozaev
public import TauCeti.Geometry.Manifold.Instances.Sphere

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# GJMS Equation on `Sⁿ`, Stereographic Projections, and Euclidean Pullbacks

This module introduces the perturbed GJMS equation on the round unit sphere
`Sⁿ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`, establishes its constant-solution
family, `O(n + 1)`-invariance, and integrated admissibility bound `ε < 1`, constructs the explicit
north-pole and south-pole stereographic projections `π_N, π_S` with their inversion duality and
bridge to `TauCeti.equatorialStereoInv`, and derives the Euclidean GJMS differential equation for
the stereographic pullbacks `uNorth` and `uSouth` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_05401.GjmsEq`, `Papers.arxiv_2307_05401.gjmsEq_iff`,
  `Papers.arxiv_2307_05401.gjmsEq_const_solution`,
  `Papers.arxiv_2307_05401.gjmsEq_comp_unitSphereEquiv`,
  `Papers.arxiv_2307_05401.integral_eq_of_gjmsEq`,
  `Papers.arxiv_2307_05401.eps_lt_one_of_gjmsEq`.
* `Papers.arxiv_2307_05401.northPole`, `Papers.arxiv_2307_05401.southPole`,
  `Papers.arxiv_2307_05401.southPole_eq_neg_northPole`,
  `Papers.arxiv_2307_05401.stereoNorthInv`, `Papers.arxiv_2307_05401.stereoSouthInv`,
  `Papers.arxiv_2307_05401.stereoNorth`, `Papers.arxiv_2307_05401.stereoSouth`,
  `Papers.arxiv_2307_05401.stereoNorthInv_eq_stereoSouthInv_inv`,
  `Papers.arxiv_2307_05401.stereoSouthInv_eq_stereoNorthInv_inv`,
  `Papers.arxiv_2307_05401.exists_linearIsometryEquiv_stereoNorthInv`,
  `Papers.arxiv_2307_05401.exists_linearIsometryEquiv_stereoSouthInv`,
  `Papers.arxiv_2307_05401.contMDiff_stereoNorthInv`,
  `Papers.arxiv_2307_05401.contMDiff_stereoSouthInv`.
* `Papers.arxiv_2307_05401.uNorth`, `Papers.arxiv_2307_05401.uSouth`,
  `Papers.arxiv_2307_05401.gammaConst`, `Papers.arxiv_2307_05401.uTildeNorth`,
  `Papers.arxiv_2307_05401.uTildeSouth`,
  `Papers.arxiv_2307_05401.gjmsOperator_comp_stereoNorthInv`,
  `Papers.arxiv_2307_05401.gjmsOperator_comp_stereoSouthInv`,
  `Papers.arxiv_2307_05401.uSouth_eq_kelvin_uNorth`,
  `Papers.arxiv_2307_05401.uNorth_eq_kelvin_uSouth`,
  `Papers.arxiv_2307_05401.uNorth_solves_pde`,
  `Papers.arxiv_2307_05401.uSouth_solves_pde`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* Equation (1.1)$_\varepsilon$: `Papers.arxiv_2307_05401.GjmsEq`,
  `Papers.arxiv_2307_05401.gjmsEq_const_solution`,
  `Papers.arxiv_2307_05401.integral_eq_of_gjmsEq`,
  `Papers.arxiv_2307_05401.eps_lt_one_of_gjmsEq`.
* Subsection 2.1, Lemma 2.1:
  `Papers.arxiv_2307_05401.stereoNorth`, `Papers.arxiv_2307_05401.stereoNorthInv`,
  `Papers.arxiv_2307_05401.stereoSouth`, `Papers.arxiv_2307_05401.stereoSouthInv`,
  `Papers.arxiv_2307_05401.stereoNorthInv_eq_stereoSouthInv_inv`,
  `Papers.arxiv_2307_05401.stereoSouthInv_eq_stereoNorthInv_inv`.
* Equation (1.6), Equation (1.8)$_\varepsilon$, Lemma 2.3:
  `Papers.arxiv_2307_05401.uNorth`, `Papers.arxiv_2307_05401.uSouth`,
  `Papers.arxiv_2307_05401.gammaConst`, `Papers.arxiv_2307_05401.uTildeNorth`,
  `Papers.arxiv_2307_05401.uTildeSouth`,
  `Papers.arxiv_2307_05401.uSouth_eq_kelvin_uNorth`,
  `Papers.arxiv_2307_05401.uNorth_eq_kelvin_uSouth`,
  `Papers.arxiv_2307_05401.uNorth_solves_pde`,
  `Papers.arxiv_2307_05401.uSouth_solves_pde`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open ConformalGeometry InnerProductSpace MeasureTheory Metric PaperLib Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: The GJMS Equation on the Unit Sphere -/

/-- The perturbed GJMS equation on the unit round sphere `Sⁿ`:
`P_n^{2m}(v) = ((n - 2m) / 2) Q_n^{2m} (ε v + v^{-α})`. -/
def GjmsEq (m n : ℕ) (ε α : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) : Prop :=
  ∀ x, gjmsOperator m n v x =
    (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n * (ε * v x + (v x) ^ (-α))

/-- Pointwise unfolding equivalence for `GjmsEq`. -/
@[simp, grind =]
theorem gjmsEq_iff {m n : ℕ} {ε α : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ} :
    GjmsEq m n ε α v ↔
      ∀ x, gjmsOperator m n v x =
        (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n * (ε * v x + (v x) ^ (-α)) :=
  Iff.rfl

/-- Intended-domain constant-solution witness: for odd `n < 2m`, `ε < 1`, and `α > 0`, the
constant function `v ≡ (1 - ε) ^ (-(1 / (α + 1)))` is positive, smooth, and solves
`GjmsEq m n ε α`. -/
theorem gjmsEq_const_solution {m n : ℕ} {ε α : ℝ} (hodd : Odd n) (hnm : n < 2 * m)
    (hε1 : ε < 1) (hα : 0 < α) :
    let c : ℝ := (1 - ε) ^ (-(1 / (α + 1)))
    0 < c ∧
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ c) ∧
      GjmsEq m n ε α (fun _ ↦ c) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hα1 : α + 1 ≠ 0 := by linarith
  set c : ℝ := (1 - ε) ^ (-(1 / (α + 1)))
  refine ⟨Real.rpow_pos_of_pos h1ε _, contMDiff_const, fun x ↦ ?_⟩
  rw [gjmsOperator_const_odd m hodd c x, half_sub_mul_gjmsQCurvature (by omega : n ≠ 2 * m)]
  congr 1
  have hc_rpow : c ^ (-α) = (1 - ε) ^ (α / (α + 1)) := by
    dsimp only [c]
    rw [← Real.rpow_mul h1ε.le]
    congr 1
    ring
  have hsplit : (1 - ε) ^ (α / (α + 1)) = c * (1 - ε) := by
    dsimp only [c]
    rw [← Real.rpow_add_one h1ε.ne']
    congr 1
    field_simp [hα1]
    ring
  rw [hc_rpow, hsplit]
  ring

/-- `O(n + 1)`-invariance of `GjmsEq` under linear isometries of `ℝ^{n + 1}`. -/
theorem gjmsEq_comp_unitSphereEquiv {m n : ℕ} {ε α : ℝ}
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hsol : GjmsEq m n ε α v) :
    GjmsEq m n ε α (v ∘ e.unitSphereEquiv) := fun x ↦ by
  rw [gjmsOperator_comp_unitSphereEquiv m n e hv x]
  exact hsol (e.unitSphereEquiv x)

private lemma sphere_integral_pos_of_continuous_pos {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂riemannianVolume (𝓡 n)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let μ := riemannianVolume (𝓡 n) S
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume_sphere
  have hne : (Set.univ : Set S).Nonempty :=
    ⟨⟨EuclideanSpace.single (Fin.last n) 1, by simp [S]⟩, trivial⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn hne hf_cont.continuousOn
  have hc_pos : 0 < f x₀ := hf_pos x₀
  have hvol_pos : 0 < μ.real Set.univ := by
    rw [Measure.real, riemannianVolume_sphere_univ,
      ENNReal.toReal_ofReal (roundSphereVolume_pos n).le]
    exact roundSphereVolume_pos n
  have hle : ∫ _ : S, f x₀ ∂μ ≤ ∫ x : S, f x ∂μ :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun x ↦ hx₀ trivial
  rw [integral_const, smul_eq_mul] at hle
  exact lt_of_lt_of_le (mul_pos hvol_pos hc_pos) hle

/-- Integrated identity for any positive smooth solution to `GjmsEq m n ε α` on `Sⁿ`
(for odd `n < 2m`): `(1 - ε) ∫ v dV = ∫ v^{-α} dV`. -/
theorem integral_eq_of_gjmsEq {m n : ℕ} {ε α : ℝ} (hodd : Odd n) (hnm : n < 2 * m)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ x, 0 < v x)
    (hsol : GjmsEq m n ε α v) :
    (1 - ε) * ∫ x, v x ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
      ∫ x, (v x) ^ (-α) ∂riemannianVolume (𝓡 n)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let μ := riemannianVolume (𝓡 n) S
  have : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume_sphere
  set c : ℝ := (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n
  have hp₀ : S := ⟨EuclideanSpace.single (Fin.last n) 1, by simp [S]⟩
  have hprod_eq : (∏ i ∈ Finset.range m,
      (-((i : ℝ) + (n : ℝ) / 2) * ((i : ℝ) - (n : ℝ) / 2 + 1))) = c := by
    have h1 := gjmsOperator_const_prod m n 1 hp₀
    have h2 := gjmsOperator_const_odd m hodd 1 hp₀
    rw [mul_one] at h1 h2
    rw [← h1, h2, ← half_sub_mul_gjmsQCurvature (by omega : n ≠ 2 * m)]
  have hc_ne : c ≠ 0 := by
    rw [← hprod_eq]
    have h0 := gjmsPolyEigenvalue_ne_zero m hodd 0
    rw [gjmsPolyEigenvalue_def] at h0
    convert h0 using 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hv_int : Integrable v μ :=
    hv.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv_rpow_int : Integrable (fun x : S ↦ (v x) ^ (-α)) μ :=
    (hv.continuous.rpow_const fun x ↦ Or.inl (hv_pos x).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlhs : ∫ x, gjmsOperator m n v x ∂μ = c * ∫ x, v x ∂μ := by
    rw [integral_gjmsOperator (hv.of_le (WithTop.coe_le_coe.mpr le_top)), hprod_eq]
  have hrhs : ∫ x, gjmsOperator m n v x ∂μ =
      c * (ε * ∫ x, v x ∂μ + ∫ x, (v x) ^ (-α) ∂μ) := by
    calc ∫ x, gjmsOperator m n v x ∂μ
        = ∫ x, c * (ε * v x + (v x) ^ (-α)) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hsol)
      _ = c * ∫ x, (ε * v x + (v x) ^ (-α)) ∂μ := integral_const_mul _ _
      _ = c * (∫ x, ε * v x ∂μ + ∫ x, (v x) ^ (-α) ∂μ) := by
          rw [integral_add (hv_int.const_mul ε) hv_rpow_int]
      _ = c * (ε * ∫ x, v x ∂μ + ∫ x, (v x) ^ (-α) ∂μ) := by rw [integral_const_mul]
  have heq : ∫ x, v x ∂μ = ε * ∫ x, v x ∂μ + ∫ x, (v x) ^ (-α) ∂μ :=
    mul_left_cancel₀ hc_ne (hlhs.symm.trans hrhs)
  linarith

/-- Admissible upper bound `ε < 1` for any positive smooth solution to `GjmsEq m n ε α` on `Sⁿ`
(for odd `n < 2m`). -/
theorem eps_lt_one_of_gjmsEq {m n : ℕ} {ε α : ℝ} (hodd : Odd n) (hnm : n < 2 * m)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ x, 0 < v x)
    (hsol : GjmsEq m n ε α v) : ε < 1 := by
  have heq := integral_eq_of_gjmsEq hodd hnm hv hv_pos hsol
  have h1 := sphere_integral_pos_of_continuous_pos hv.continuous hv_pos
  have h2 := sphere_integral_pos_of_continuous_pos
    (hv.continuous.rpow_const fun x ↦ Or.inl (hv_pos x).ne')
    fun x ↦ Real.rpow_pos_of_pos (hv_pos x) (-α)
  nlinarith

/-! ### Section 2: Poles and Explicit Stereographic Projections -/

/-- The north pole `N = (0, …, 0, 1)` of the unit sphere `Sⁿ ⊂ ℝ^{n + 1}`. -/
def northPole (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

/-- The south pole `S = (0, …, 0, -1)` of the unit sphere `Sⁿ ⊂ ℝ^{n + 1}`. -/
def southPole (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last n) (-1), by simp⟩

/-- Ambient-space coercion of `northPole`. -/
@[simp, grind =]
theorem coe_northPole (n : ℕ) :
    ((northPole n : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single (Fin.last n) 1 := (rfl)

/-- Ambient-space coercion of `southPole`. -/
@[simp, grind =]
theorem coe_southPole (n : ℕ) :
    ((southPole n : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single (Fin.last n) (-1) := (rfl)

/-- The south pole is the antipode of the north pole. -/
theorem southPole_eq_neg_northPole (n : ℕ) : southPole n = -northPole n := by
  ext i
  simp [northPole, southPole, PiLp.single_apply]
  split_ifs <;> ring

/-- The north and south poles are distinct. -/
theorem northPole_ne_southPole (n : ℕ) : northPole n ≠ southPole n := by
  intro h
  have hlast := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
    (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) h
  simp only [coe_northPole, coe_southPole, PiLp.single_apply, ↓reduceIte] at hlast
  norm_num at hlast

private lemma norm_toLp_snoc_sq {n : ℕ} (f : Fin n → ℝ) (a : ℝ) :
    ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) f a)‖ ^ 2 = (∑ i : Fin n, (f i) ^ 2) + a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]

private lemma stereoLift_mem_sphere {n : ℕ} (s : ℝ) (hs : s ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ (2 / (1 + ‖x‖ ^ 2)) * x i)
      (s * ((‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)))) ∈
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
      (fun i : Fin n ↦ (2 / (1 + ‖x‖ ^ 2)) * x i)
      (s * ((‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2))))‖ ^ 2 = 1 := by
    rw [norm_toLp_snoc_sq]
    have hsum : ∑ i : Fin n, ((2 / (1 + ‖x‖ ^ 2)) * x i) ^ 2 =
        (2 / (1 + ‖x‖ ^ 2)) ^ 2 * ‖x‖ ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hsum, mul_pow, hs, one_mul]
    have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (fun i : Fin n ↦ (2 / (1 + ‖x‖ ^ 2)) * x i)
    (s * ((‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)))))]

/-- Inverse stereographic projection `π_N⁻¹ : ℝⁿ → Sⁿ \ {N}` from the north pole:
`x ↦ (2x / (1 + ‖x‖²), (‖x‖² - 1) / (1 + ‖x‖²))`. -/
def stereoNorthInv (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ (2 / (1 + ‖x‖ ^ 2)) * x i)
    ((‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2))), by
    simpa only [one_mul] using stereoLift_mem_sphere 1 (by norm_num) x⟩

/-- Inverse stereographic projection `π_S⁻¹ : ℝⁿ → Sⁿ \ {S}` from the south pole:
`x ↦ (2x / (1 + ‖x‖²), -(‖x‖² - 1) / (1 + ‖x‖²))`. -/
def stereoSouthInv (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ (2 / (1 + ‖x‖ ^ 2)) * x i)
    (-((‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)))), by
    simpa only [neg_one_mul] using stereoLift_mem_sphere (-1) (by norm_num) x⟩

/-- Stereographic projection `π_N : Sⁿ \ {N} → ℝⁿ` from the north pole:
`(x, x_{n+1}) ↦ x / (1 - x_{n+1})`. -/
def stereoNorth (n : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc /
      (1 - (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))

/-- Stereographic projection `π_S : Sⁿ \ {S} → ℝⁿ` from the south pole:
`(x, x_{n+1}) ↦ x / (1 + x_{n+1})`. -/
def stereoSouth (n : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc /
      (1 + (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))

/-- First `n` coordinates of `stereoNorthInv`. -/
@[simp, grind =]
theorem stereoNorthInv_apply_castSucc (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (stereoNorthInv n x : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc =
      (2 / (1 + ‖x‖ ^ 2)) * x i := by
  simp [stereoNorthInv]

/-- Last coordinate of `stereoNorthInv`. -/
@[simp, grind =]
theorem stereoNorthInv_apply_last (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (stereoNorthInv n x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) =
      (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) := by
  simp [stereoNorthInv]

/-- First `n` coordinates of `stereoSouthInv`. -/
@[simp, grind =]
theorem stereoSouthInv_apply_castSucc (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (stereoSouthInv n x : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc =
      (2 / (1 + ‖x‖ ^ 2)) * x i := by
  simp [stereoSouthInv]

/-- Last coordinate of `stereoSouthInv`. -/
@[simp, grind =]
theorem stereoSouthInv_apply_last (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (stereoSouthInv n x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) =
      -((‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)) := by
  simp [stereoSouthInv]

/-- Coordinate evaluation of `stereoNorth`. -/
@[simp, grind =]
theorem stereoNorth_apply (n : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin n) :
    stereoNorth n p i =
      (p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc /
        (1 - (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) := (rfl)

/-- Coordinate evaluation of `stereoSouth`. -/
@[simp, grind =]
theorem stereoSouth_apply (n : ℕ) (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin n) :
    stereoSouth n p i =
      (p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc /
        (1 + (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) := (rfl)

/-- `stereoNorthInv n 0` equals the south pole. -/
@[simp]
theorem stereoNorthInv_zero (n : ℕ) : stereoNorthInv n 0 = southPole n := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · simp [Fin.castSucc_ne_last]

/-- `stereoSouthInv n 0` equals the north pole. -/
@[simp]
theorem stereoSouthInv_zero (n : ℕ) : stereoSouthInv n 0 = northPole n := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · simp [Fin.castSucc_ne_last]

/-- `stereoNorthInv` never hits the north pole. -/
theorem stereoNorthInv_ne_northPole (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stereoNorthInv n x ≠ northPole n := by
  intro h
  have hlast := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
    (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) h
  simp only [stereoNorthInv_apply_last, coe_northPole, PiLp.single_apply, ↓reduceIte] at hlast
  have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hden] at hlast
  linarith

/-- `stereoSouthInv` never hits the south pole. -/
theorem stereoSouthInv_ne_southPole (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stereoSouthInv n x ≠ southPole n := by
  intro h
  have hlast := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
    (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) h
  simp only [stereoSouthInv_apply_last, coe_southPole, PiLp.single_apply, ↓reduceIte] at hlast
  have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h' : (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) = 1 := by linarith
  rw [div_eq_one_iff_eq hden] at h'
  linarith

/-- Left inverse identity `π_N (π_N⁻¹ x) = x`. -/
@[simp]
theorem stereoNorth_stereoNorthInv (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stereoNorth n (stereoNorthInv n x) = x := by
  ext i
  rw [stereoNorth_apply, stereoNorthInv_apply_castSucc, stereoNorthInv_apply_last]
  have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1 : 1 - (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) = 2 / (1 + ‖x‖ ^ 2) := by
    field_simp [hden]; ring
  rw [h1]
  have h2 : 2 / (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  field_simp [h2]

/-- Left inverse identity `π_S (π_S⁻¹ x) = x`. -/
@[simp]
theorem stereoSouth_stereoSouthInv (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stereoSouth n (stereoSouthInv n x) = x := by
  ext i
  rw [stereoSouth_apply, stereoSouthInv_apply_castSucc, stereoSouthInv_apply_last]
  have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1 : 1 + -((‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)) = 2 / (1 + ‖x‖ ^ 2) := by
    field_simp [hden]; ring
  rw [h1]
  have h2 : 2 / (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  field_simp [h2]

private lemma sphere_last_ne_one_of_ne_northPole {n : ℕ}
    {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hp : p ≠ northPole n) :
    (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≠ 1 := by
  intro h1
  apply hp
  have hnorm : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hnorm
  simp only [Real.norm_eq_abs, sq_abs, h1, one_pow] at hnorm
  have hzero : ∑ i : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc) ^ 2 = 0 := by
    linarith
  have hcoord : ∀ i : Fin n, (p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc = 0 := fun i ↦ by
    have hle : ((p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc) ^ 2 ≤
        ∑ j : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) j.castSucc) ^ 2 :=
      Finset.single_le_sum
        (f := fun j : Fin n ↦ ((p : EuclideanSpace ℝ (Fin (n + 1))) j.castSucc) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc)]
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [h1]
  · simp [hcoord i, Fin.castSucc_ne_last]

private lemma sphere_last_ne_neg_one_of_ne_southPole {n : ℕ}
    {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hp : p ≠ southPole n) :
    (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ≠ -1 := by
  intro h1
  apply hp
  have hnorm : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hnorm
  simp only [Real.norm_eq_abs, sq_abs, h1] at hnorm
  have hzero : ∑ i : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc) ^ 2 = 0 := by
    linarith
  have hcoord : ∀ i : Fin n, (p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc = 0 := fun i ↦ by
    have hle : ((p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc) ^ 2 ≤
        ∑ j : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) j.castSucc) ^ 2 :=
      Finset.single_le_sum
        (f := fun j : Fin n ↦ ((p : EuclideanSpace ℝ (Fin (n + 1))) j.castSucc) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc)]
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [h1]
  · simp [hcoord i, Fin.castSucc_ne_last]

/-- Right inverse identity `π_N⁻¹ (π_N p) = p` for `p ≠ N`. -/
theorem stereoNorthInv_stereoNorth {n : ℕ}
    {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hp : p ≠ northPole n) :
    stereoNorthInv n (stereoNorth n p) = p := by
  set t : ℝ := (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) with ht_def
  have ht : 1 - t ≠ 0 := sub_ne_zero.mpr (sphere_last_ne_one_of_ne_northPole hp).symm
  have hsum : ∑ i : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc) ^ 2 = 1 - t ^ 2 := by
    have hnorm : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    linarith
  have hnorm_sq : ‖stereoNorth n p‖ ^ 2 = (1 + t) / (1 - t) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, stereoNorth_apply, ← ht_def, div_pow, ← Finset.sum_div,
      hsum]
    field_simp [ht]
    ring
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [stereoNorthInv_apply_last, hnorm_sq, ← ht_def]
    field_simp [ht]
    ring
  · rw [stereoNorthInv_apply_castSucc, stereoNorth_apply, ← ht_def, hnorm_sq]
    field_simp [ht]
    ring

/-- Right inverse identity `π_S⁻¹ (π_S p) = p` for `p ≠ S`. -/
theorem stereoSouthInv_stereoSouth {n : ℕ}
    {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hp : p ≠ southPole n) :
    stereoSouthInv n (stereoSouth n p) = p := by
  set t : ℝ := (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) with ht_def
  have ht : 1 + t ≠ 0 := fun h ↦ sphere_last_ne_neg_one_of_ne_southPole hp (by linarith)
  have hsum : ∑ i : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc) ^ 2 = 1 - t ^ 2 := by
    have hnorm : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    linarith
  have hnorm_sq : ‖stereoSouth n p‖ ^ 2 = (1 - t) / (1 + t) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, stereoSouth_apply, ← ht_def, div_pow, ← Finset.sum_div,
      hsum]
    field_simp [ht]
    ring
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [stereoSouthInv_apply_last, hnorm_sq, ← ht_def]
    field_simp [ht]
    ring
  · rw [stereoSouthInv_apply_castSucc, stereoSouth_apply, ← ht_def, hnorm_sq]
    field_simp [ht]
    ring

/-- Surjectivity of `stereoNorthInv n` onto `Sⁿ \ {N}`. -/
theorem stereoNorthInv_surjOn (n : ℕ) :
    Set.SurjOn (stereoNorthInv n) Set.univ {northPole n}ᶜ := fun p hp ↦
  ⟨stereoNorth n p, trivial, stereoNorthInv_stereoNorth hp⟩

/-- Surjectivity of `stereoSouthInv n` onto `Sⁿ \ {S}`. -/
theorem stereoSouthInv_surjOn (n : ℕ) :
    Set.SurjOn (stereoSouthInv n) Set.univ {southPole n}ᶜ := fun p hp ↦
  ⟨stereoSouth n p, trivial, stereoSouthInv_stereoSouth hp⟩

/-- Range of `stereoNorthInv n` is `Sⁿ \ {N}`. -/
@[simp]
theorem range_stereoNorthInv (n : ℕ) : Set.range (stereoNorthInv n) = {northPole n}ᶜ := by
  ext p
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ stereoNorthInv_ne_northPole n x,
    fun hp ↦ ⟨stereoNorth n p, stereoNorthInv_stereoNorth hp⟩⟩

/-- Range of `stereoSouthInv n` is `Sⁿ \ {S}`. -/
@[simp]
theorem range_stereoSouthInv (n : ℕ) : Set.range (stereoSouthInv n) = {southPole n}ᶜ := by
  ext p
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ stereoSouthInv_ne_southPole n x,
    fun hp ↦ ⟨stereoSouth n p, stereoSouthInv_stereoSouth hp⟩⟩

/-- Inversion duality between north-pole and south-pole inverse stereographic projections:
`π_N⁻¹(x) = π_S⁻¹(x / ‖x‖²)` for `x ≠ 0`. -/
theorem stereoNorthInv_eq_stereoSouthInv_inv {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    stereoNorthInv n x = stereoSouthInv n ((‖x‖ ^ 2)⁻¹ • x) := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : ‖(‖x‖ ^ 2)⁻¹ • x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖x‖))]
    field_simp [hx0]
  have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [stereoNorthInv_apply_last, stereoSouthInv_apply_last, hnorm]
    field_simp [hx0, hden]
    ring
  · rw [stereoNorthInv_apply_castSucc, stereoSouthInv_apply_castSucc, hnorm, PiLp.smul_apply,
      smul_eq_mul]
    field_simp [hx0, hden]
    ring

/-- Symmetric inversion duality between south-pole and north-pole inverse stereographic
projections: `π_S⁻¹(x) = π_N⁻¹(x / ‖x‖²)` for `x ≠ 0`. -/
theorem stereoSouthInv_eq_stereoNorthInv_inv {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    stereoSouthInv n x = stereoNorthInv n ((‖x‖ ^ 2)⁻¹ • x) := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hinv : (‖(‖x‖ ^ 2)⁻¹ • x‖ ^ 2)⁻¹ • ((‖x‖ ^ 2)⁻¹ • x) = x := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖x‖)), smul_smul]
    have hcoeff : ((‖x‖ ^ 2)⁻¹ * ‖x‖) ^ 2 = (‖x‖ ^ 2)⁻¹ := by field_simp [hx0]
    rw [hcoeff, inv_inv, mul_inv_cancel₀ (pow_ne_zero 2 hx0), one_smul]
  have hne : (‖x‖ ^ 2)⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hx0)) hx
  rw [stereoNorthInv_eq_stereoSouthInv_inv hne, hinv]

private def equatorialEmbed (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦ x i) 0)
  map_add' x y := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' c x := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  norm_map' x := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_snoc_sq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]

private lemma equatorialEmbed_mem_orth_pole (n : ℕ) (s : ℝ)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hz : (z : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single (Fin.last n) s)
    (x : EuclideanSpace ℝ (Fin n)) :
    equatorialEmbed n x ∈ (ℝ ∙ (z : EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  rw [hz, EuclideanSpace.inner_single_right]
  simp [equatorialEmbed]

private lemma exists_linearIsometryEquiv_of_pole (n : ℕ) (s : ℝ)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hz : (z : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single (Fin.last n) s) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : EuclideanSpace ℝ (Fin n),
        (equatorialStereoInv n z (U x) : EuclideanSpace ℝ (Fin (n + 1))) =
          (1 + ‖x‖ ^ 2)⁻¹ • ((2 : ℝ) • equatorialEmbed n x + (‖x‖ ^ 2 - 1) • (z : _)) := by
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n (ne_zero_of_mem_unit_sphere z)
  let ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] (ℝ ∙ (z : EuclideanSpace ℝ (Fin (n + 1))))ᗮ :=
    { toFun := fun x ↦ ⟨equatorialEmbed n x, equatorialEmbed_mem_orth_pole n s z hz x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (equatorialEmbed n) x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (equatorialEmbed n) c x)
      norm_map' := fun x ↦ (equatorialEmbed n).norm_map x }
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (b.repr.toLinearIsometry.comp ι).toLinearIsometryEquiv rfl
  refine ⟨U, fun x ↦ ?_⟩
  rw [coe_equatorialStereoInv, U.norm_map x]
  have hsymm : (b.repr.symm (U x) : (ℝ ∙ (z : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) = ι x := by
    change b.repr.symm (b.repr (ι x)) = ι x
    exact b.repr.symm_apply_apply (ι x)
  rw [hsymm]
  rfl

/-- Bridge from `stereoNorthInv` to `TauCeti.equatorialStereoInv n (northPole n)` via an
orthogonal reparametrization `U : ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ`. -/
theorem exists_linearIsometryEquiv_stereoNorthInv (n : ℕ) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : EuclideanSpace ℝ (Fin n),
        stereoNorthInv n x = equatorialStereoInv n (northPole n) (U x) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_pole n 1 (northPole n) rfl
  refine ⟨U, fun x ↦ Subtype.ext ?_⟩
  rw [hU x]
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [equatorialEmbed, div_eq_inv_mul]
  · simp only [stereoNorthInv_apply_castSucc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      coe_northPole, PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero]
    simp only [equatorialEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Fin.snoc_castSucc]
    ring

/-- Bridge from `stereoSouthInv` to `TauCeti.equatorialStereoInv n (southPole n)` via an
orthogonal reparametrization `U : ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ`. -/
theorem exists_linearIsometryEquiv_stereoSouthInv (n : ℕ) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x : EuclideanSpace ℝ (Fin n),
        stereoSouthInv n x = equatorialStereoInv n (southPole n) (U x) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_pole n (-1) (southPole n) rfl
  refine ⟨U, fun x ↦ Subtype.ext ?_⟩
  rw [hU x]
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [equatorialEmbed, div_eq_inv_mul]
    ring
  · simp only [stereoSouthInv_apply_castSucc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      coe_southPole, PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero]
    simp only [equatorialEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Fin.snoc_castSucc]
    ring

/-- Analyticity of `stereoNorthInv`. -/
theorem contMDiff_stereoNorthInv (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡 n) ω (stereoNorthInv n) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_stereoNorthInv n
  have heq : stereoNorthInv n = equatorialStereoInv n (northPole n) ∘ U := funext hU
  rw [heq]
  exact (contMDiff_equatorialStereoInv n (northPole n)).comp
    U.toContinuousLinearMap.contDiff.contMDiff

/-- Analyticity of `stereoSouthInv`. -/
theorem contMDiff_stereoSouthInv (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡 n) ω (stereoSouthInv n) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_stereoSouthInv n
  have heq : stereoSouthInv n = equatorialStereoInv n (southPole n) ∘ U := funext hU
  rw [heq]
  exact (contMDiff_equatorialStereoInv n (southPole n)).comp
    U.toContinuousLinearMap.contDiff.contMDiff

/-- Continuity of `stereoNorthInv`. -/
theorem continuous_stereoNorthInv (n : ℕ) : Continuous (stereoNorthInv n) :=
  (contMDiff_stereoNorthInv n).continuous

/-- Continuity of `stereoSouthInv`. -/
theorem continuous_stereoSouthInv (n : ℕ) : Continuous (stereoSouthInv n) :=
  (contMDiff_stereoSouthInv n).continuous

/-! ### Section 3: Stereographic Pullbacks and the Euclidean GJMS PDE -/

/-- North-pole stereographic pullback `u_N(x) = (2 / (1 + ‖x‖²))^{(n - 2m) / 2} v(π_N⁻¹(x))`. -/
def uNorth (m n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoNorthInv n x)

/-- Unapplied definitional unfolding of `uNorth`. -/
theorem uNorth_def (m n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :
    uNorth m n v = fun x ↦
      stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoNorthInv n x) := (rfl)

/-- Pointwise evaluation of `uNorth`. -/
@[simp, grind =]
theorem uNorth_apply (m n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    uNorth m n v x =
      stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoNorthInv n x) := (rfl)

/-- South-pole stereographic pullback `u_S(x) = (2 / (1 + ‖x‖²))^{(n - 2m) / 2} v(π_S⁻¹(x))`. -/
def uSouth (m n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoSouthInv n x)

/-- Unapplied definitional unfolding of `uSouth`. -/
theorem uSouth_def (m n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :
    uSouth m n v = fun x ↦
      stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoSouthInv n x) := (rfl)

/-- Pointwise evaluation of `uSouth`. -/
@[simp, grind =]
theorem uSouth_apply (m n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    uSouth m n v x =
      stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoSouthInv n x) := (rfl)

/-- Integral-equation constant `γ_{2m, n} = c_{2m, n} ((n - 2m) / 2) Q_n^{2m}`. -/
def gammaConst (m n : ℕ) : ℝ :=
  polyharmonicFundConst m n * ((((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n)

/-- Definitional unfolding of `gammaConst`. -/
theorem gammaConst_def (m n : ℕ) :
    gammaConst m n =
      polyharmonicFundConst m n * ((((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n) := (rfl)

/-- Polyharmonic integral potential `ũ_N` associated to the north-pole pullback `uNorth`. -/
def uTildeNorth (m n : ℕ) (ε α : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gammaConst m n * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uNorth m n v) y

/-- Unapplied definitional unfolding of `uTildeNorth`. -/
theorem uTildeNorth_def (m n : ℕ) (ε α : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :
    uTildeNorth m n ε α v = fun x ↦
      gammaConst m n *
        ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uNorth m n v) y := (rfl)

/-- Pointwise evaluation of `uTildeNorth`. -/
@[simp, grind =]
theorem uTildeNorth_apply (m n : ℕ) (ε α : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    uTildeNorth m n ε α v x =
      gammaConst m n *
        ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uNorth m n v) y := (rfl)

/-- Polyharmonic integral potential `ũ_S` associated to the south-pole pullback `uSouth`. -/
def uTildeSouth (m n : ℕ) (ε α : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gammaConst m n * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uSouth m n v) y

/-- Unapplied definitional unfolding of `uTildeSouth`. -/
theorem uTildeSouth_def (m n : ℕ) (ε α : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :
    uTildeSouth m n ε α v = fun x ↦
      gammaConst m n *
        ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uSouth m n v) y := (rfl)

/-- Pointwise evaluation of `uTildeSouth`. -/
@[simp, grind =]
theorem uTildeSouth_apply (m n : ℕ) (ε α : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    uTildeSouth m n ε α v x =
      gammaConst m n *
        ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uSouth m n v) y := (rfl)

/-- Positivity of `uNorth` when `v > 0` on `Sⁿ`. -/
theorem uNorth_pos {m n : ℕ} {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_pos : ∀ p, 0 < v p) (x : EuclideanSpace ℝ (Fin n)) : 0 < uNorth m n v x :=
  mul_pos (Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _) (hv_pos _)

/-- Positivity of `uSouth` when `v > 0` on `Sⁿ`. -/
theorem uSouth_pos {m n : ℕ} {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_pos : ∀ p, 0 < v p) (x : EuclideanSpace ℝ (Fin n)) : 0 < uSouth m n v x :=
  mul_pos (Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _) (hv_pos _)

/-- Continuity of `uNorth` for continuous `v`. -/
theorem continuous_uNorth {m n : ℕ} {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : Continuous v) : Continuous (uNorth m n v) :=
  (continuous_stereoConformalFactor.rpow_const fun x ↦
    Or.inl (stereoConformalFactor_pos x).ne').mul (hv.comp (continuous_stereoNorthInv n))

/-- Continuity of `uSouth` for continuous `v`. -/
theorem continuous_uSouth {m n : ℕ} {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : Continuous v) : Continuous (uSouth m n v) :=
  (continuous_stereoConformalFactor.rpow_const fun x ↦
    Or.inl (stereoConformalFactor_pos x).ne').mul (hv.comp (continuous_stereoSouthInv n))

/-- Smoothness of `uNorth` for smooth `v`. -/
theorem contDiff_uNorth {m n : ℕ} {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) : ContDiff ℝ ∞ (uNorth m n v) :=
  (contDiff_stereoConformalFactor.rpow_const_of_ne fun x ↦
    (stereoConformalFactor_pos x).ne').mul
    (contMDiff_iff_contDiff.mp (hv.comp ((contMDiff_stereoNorthInv n).of_le le_top)))

/-- Smoothness of `uSouth` for smooth `v`. -/
theorem contDiff_uSouth {m n : ℕ} {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) : ContDiff ℝ ∞ (uSouth m n v) :=
  (contDiff_stereoConformalFactor.rpow_const_of_ne fun x ↦
    (stereoConformalFactor_pos x).ne').mul
    (contMDiff_iff_contDiff.mp (hv.comp ((contMDiff_stereoSouthInv n).of_le le_top)))

/-- North-pole stereographic intertwining identity for `gjmsOperator`. -/
theorem gjmsOperator_comp_stereoNorthInv (m n : ℕ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (x : EuclideanSpace ℝ (Fin n)) :
    gjmsOperator m n v (stereoNorthInv n x) =
      stereoConformalFactor x ^ (-(((n : ℝ) + 2 * m) / 2)) *
        ((-1 : ℝ) ^ m * iteratedLaplacian m (uNorth m n v) x) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_stereoNorthInv n
  have hcomp : uNorth m n v =
      (fun y ↦ stereoConformalFactor y ^ (((n : ℝ) - 2 * m) / 2) *
        v (equatorialStereoInv n (northPole n) y)) ∘ U := by
    ext y
    simp only [Function.comp_apply, uNorth_apply, hU y, stereoConformalFactor_def, U.norm_map y]
  have hlap := congrFun (iteratedLaplacian_comp_linearIsometryEquiv_right m U
    (fun y ↦ stereoConformalFactor y ^ (((n : ℝ) - 2 * m) / 2) *
      v (equatorialStereoInv n (northPole n) y))) x
  rw [← hcomp] at hlap
  simp only [Function.comp_apply] at hlap
  rw [hU x, gjmsOperator_comp_equatorialStereoInv m n (northPole n) hv (U x), ← hlap]
  simp only [stereoConformalFactor_def, U.norm_map x]

/-- South-pole stereographic intertwining identity for `gjmsOperator`. -/
theorem gjmsOperator_comp_stereoSouthInv (m n : ℕ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (x : EuclideanSpace ℝ (Fin n)) :
    gjmsOperator m n v (stereoSouthInv n x) =
      stereoConformalFactor x ^ (-(((n : ℝ) + 2 * m) / 2)) *
        ((-1 : ℝ) ^ m * iteratedLaplacian m (uSouth m n v) x) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_stereoSouthInv n
  have hcomp : uSouth m n v =
      (fun y ↦ stereoConformalFactor y ^ (((n : ℝ) - 2 * m) / 2) *
        v (equatorialStereoInv n (southPole n) y)) ∘ U := by
    ext y
    simp only [Function.comp_apply, uSouth_apply, hU y, stereoConformalFactor_def, U.norm_map y]
  have hlap := congrFun (iteratedLaplacian_comp_linearIsometryEquiv_right m U
    (fun y ↦ stereoConformalFactor y ^ (((n : ℝ) - 2 * m) / 2) *
      v (equatorialStereoInv n (southPole n) y))) x
  rw [← hcomp] at hlap
  simp only [Function.comp_apply] at hlap
  rw [hU x, gjmsOperator_comp_equatorialStereoInv m n (southPole n) hv (U x), ← hlap]
  simp only [stereoConformalFactor_def, U.norm_map x]

/-- Kelvin inversion relation between `uSouth` and `uNorth`:
`u_S(x) = ‖x‖^{2m - n} u_N(x / ‖x‖²)` for `n ≤ 2m` and `x ≠ 0`. -/
theorem uSouth_eq_kelvin_uNorth {m n : ℕ} (hnm : n ≤ 2 * m)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    uSouth m n v x = ‖x‖ ^ (2 * m - n : ℕ) * uNorth m n v ((‖x‖ ^ 2)⁻¹ • x) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hf0 : 0 < stereoConformalFactor x := stereoConformalFactor_pos x
  have hcast : ((2 * m - n : ℕ) : ℝ) = (2 * m : ℝ) - n := by
    rw [Nat.cast_sub hnm]; push_cast; ring
  rw [uSouth_apply, uNorth_apply, stereoConformalFactor_inv_smul hx,
    ← stereoSouthInv_eq_stereoNorthInv_inv hx,
    Real.mul_rpow (sq_nonneg ‖x‖) hf0.le, ← Real.rpow_natCast ‖x‖ 2,
    ← Real.rpow_mul hx0.le, ← Real.rpow_natCast ‖x‖ (2 * m - n), hcast]
  have hcancel : ‖x‖ ^ ((2 * m : ℝ) - n) * ‖x‖ ^ (((2 : ℕ) : ℝ) * (((n : ℝ) - 2 * m) / 2)) = 1 := by
    rw [← Real.rpow_add hx0]
    have hexp : ((2 * m : ℝ) - n) + ((2 : ℕ) : ℝ) * (((n : ℝ) - 2 * m) / 2) = 0 := by
      push_cast; ring
    rw [hexp, Real.rpow_zero]
  calc stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoSouthInv n x)
      = (‖x‖ ^ ((2 * m : ℝ) - n) * ‖x‖ ^ (((2 : ℕ) : ℝ) * (((n : ℝ) - 2 * m) / 2))) *
          (stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoSouthInv n x)) := by
        rw [hcancel, one_mul]
    _ = ‖x‖ ^ ((2 * m : ℝ) - n) *
          (‖x‖ ^ (((2 : ℕ) : ℝ) * (((n : ℝ) - 2 * m) / 2)) *
            stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoSouthInv n x)) := by
        ring

/-- Symmetric Kelvin inversion relation between `uNorth` and `uSouth`:
`u_N(x) = ‖x‖^{2m - n} u_S(x / ‖x‖²)` for `n ≤ 2m` and `x ≠ 0`. -/
theorem uNorth_eq_kelvin_uSouth {m n : ℕ} (hnm : n ≤ 2 * m)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    uNorth m n v x = ‖x‖ ^ (2 * m - n : ℕ) * uSouth m n v ((‖x‖ ^ 2)⁻¹ • x) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hf0 : 0 < stereoConformalFactor x := stereoConformalFactor_pos x
  have hcast : ((2 * m - n : ℕ) : ℝ) = (2 * m : ℝ) - n := by
    rw [Nat.cast_sub hnm]; push_cast; ring
  rw [uNorth_apply, uSouth_apply, stereoConformalFactor_inv_smul hx,
    ← stereoNorthInv_eq_stereoSouthInv_inv hx,
    Real.mul_rpow (sq_nonneg ‖x‖) hf0.le, ← Real.rpow_natCast ‖x‖ 2,
    ← Real.rpow_mul hx0.le, ← Real.rpow_natCast ‖x‖ (2 * m - n), hcast]
  have hcancel : ‖x‖ ^ ((2 * m : ℝ) - n) * ‖x‖ ^ (((2 : ℕ) : ℝ) * (((n : ℝ) - 2 * m) / 2)) = 1 := by
    rw [← Real.rpow_add hx0]
    have hexp : ((2 * m : ℝ) - n) + ((2 : ℕ) : ℝ) * (((n : ℝ) - 2 * m) / 2) = 0 := by
      push_cast; ring
    rw [hexp, Real.rpow_zero]
  calc stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoNorthInv n x)
      = (‖x‖ ^ ((2 * m : ℝ) - n) * ‖x‖ ^ (((2 : ℕ) : ℝ) * (((n : ℝ) - 2 * m) / 2))) *
          (stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoNorthInv n x)) := by
        rw [hcancel, one_mul]
    _ = ‖x‖ ^ ((2 * m : ℝ) - n) *
          (‖x‖ ^ (((2 : ℕ) : ℝ) * (((n : ℝ) - 2 * m) / 2)) *
            stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v (stereoNorthInv n x)) := by
        ring

private lemma gjmsNonlinearRHS_conformal_pullback {m n : ℕ} {ε α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {val : ℝ} (hval : 0 < val) :
    gjmsNonlinearRHS m n ε α
      (fun y ↦ stereoConformalFactor y ^ (((n : ℝ) - 2 * m) / 2) * val) x =
      stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) * (ε * val + val ^ (-α)) := by
  set f : ℝ := stereoConformalFactor x
  have hf0 : 0 < f := stereoConformalFactor_pos x
  rw [gjmsNonlinearRHS_def]
  have hterm1 : ε * f ^ (2 * m) * (f ^ (((n : ℝ) - 2 * m) / 2) * val) =
      f ^ (((n : ℝ) + 2 * m) / 2) * (ε * val) := by
    rw [← Real.rpow_natCast f (2 * m)]
    have hexp : ((2 * m : ℕ) : ℝ) + ((n : ℝ) - 2 * m) / 2 = ((n : ℝ) + 2 * m) / 2 := by
      push_cast; ring
    calc ε * f ^ ((2 * m : ℕ) : ℝ) * (f ^ (((n : ℝ) - 2 * m) / 2) * val)
        = (f ^ ((2 * m : ℕ) : ℝ) * f ^ (((n : ℝ) - 2 * m) / 2)) * (ε * val) := by ring
      _ = f ^ (((n : ℝ) + 2 * m) / 2) * (ε * val) := by rw [← Real.rpow_add hf0, hexp]
  have hterm2 : f ^ (-cAlpha m n α) * (f ^ (((n : ℝ) - 2 * m) / 2) * val) ^ (-α) =
      f ^ (((n : ℝ) + 2 * m) / 2) * val ^ (-α) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hf0 _).le hval.le, ← Real.rpow_mul hf0.le,
      ← mul_assoc, ← Real.rpow_add hf0]
    have hexp : -cAlpha m n α + (((n : ℝ) - 2 * m) / 2) * (-α) = ((n : ℝ) + 2 * m) / 2 := by
      rw [neg_cAlpha_eq]; ring
    rw [hexp]
  rw [hterm1, hterm2, ← mul_add]

/-- Conformal-weight simplification of `gjmsNonlinearRHS` evaluated on `uNorth`. -/
theorem gjmsNonlinearRHS_uNorth_eq {m n : ℕ} {ε α : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_pos : ∀ p, 0 < v p) (x : EuclideanSpace ℝ (Fin n)) :
    gjmsNonlinearRHS m n ε α (uNorth m n v) x =
      stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) *
        (ε * v (stereoNorthInv n x) + (v (stereoNorthInv n x)) ^ (-α)) := by
  simpa only [gjmsNonlinearRHS_def, uNorth_apply] using
    gjmsNonlinearRHS_conformal_pullback (m := m) (n := n) (ε := ε) (α := α) (x := x)
      (hv_pos (stereoNorthInv n x))

/-- Conformal-weight simplification of `gjmsNonlinearRHS` evaluated on `uSouth`. -/
theorem gjmsNonlinearRHS_uSouth_eq {m n : ℕ} {ε α : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_pos : ∀ p, 0 < v p) (x : EuclideanSpace ℝ (Fin n)) :
    gjmsNonlinearRHS m n ε α (uSouth m n v) x =
      stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) *
        (ε * v (stereoSouthInv n x) + (v (stereoSouthInv n x)) ^ (-α)) := by
  simpa only [gjmsNonlinearRHS_def, uSouth_apply] using
    gjmsNonlinearRHS_conformal_pullback (m := m) (n := n) (ε := ε) (α := α) (x := x)
      (hv_pos (stereoSouthInv n x))

/-- Euclidean GJMS differential equation for `uNorth`: if `v` is a positive smooth solution of
`GjmsEq m n ε α v`, then `(-Δ)^m u_N = ((n - 2m) / 2) Q_n^{2m} F_{ε, u_N}` on `ℝⁿ`. -/
theorem uNorth_solves_pde {m n : ℕ} {ε α : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v)
    (x : EuclideanSpace ℝ (Fin n)) :
    (-1 : ℝ) ^ m * iteratedLaplacian m (uNorth m n v) x =
      (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n *
        gjmsNonlinearRHS m n ε α (uNorth m n v) x := by
  have hf0 : 0 < stereoConformalFactor x := stereoConformalFactor_pos x
  have h1 := gjmsOperator_comp_stereoNorthInv m n hv x
  rw [hsol (stereoNorthInv n x)] at h1
  have hmul := congrArg (fun t ↦ stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) * t) h1
  conv_rhs at hmul =>
    rw [← mul_assoc, ← Real.rpow_add hf0, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [← hmul, gjmsNonlinearRHS_uNorth_eq hv_pos x]
  ring

/-- Euclidean GJMS differential equation for `uSouth`: if `v` is a positive smooth solution of
`GjmsEq m n ε α v`, then `(-Δ)^m u_S = ((n - 2m) / 2) Q_n^{2m} F_{ε, u_S}` on `ℝⁿ`. -/
theorem uSouth_solves_pde {m n : ℕ} {ε α : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v)
    (x : EuclideanSpace ℝ (Fin n)) :
    (-1 : ℝ) ^ m * iteratedLaplacian m (uSouth m n v) x =
      (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n *
        gjmsNonlinearRHS m n ε α (uSouth m n v) x := by
  have hf0 : 0 < stereoConformalFactor x := stereoConformalFactor_pos x
  have h1 := gjmsOperator_comp_stereoSouthInv m n hv x
  rw [hsol (stereoSouthInv n x)] at h1
  have hmul := congrArg (fun t ↦ stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) * t) h1
  conv_rhs at hmul =>
    rw [← mul_assoc, ← Real.rpow_add hf0, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [← hmul, gjmsNonlinearRHS_uSouth_eq hv_pos x]
  ring

end Papers.arxiv_2307_05401

end
