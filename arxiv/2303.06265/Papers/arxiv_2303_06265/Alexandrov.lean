module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v2 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Papers.arxiv_2303_06265.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Papers.arxiv_2303_06265.BodyApprox
import Papers.arxiv_2303_06265.InnerParallel

/-!
# Alexandrov's Theorem via $C^{1,1}$ Approximation (`arXiv:2303.06265v2`)

This module formalizes Section 4 of Daniel Azagra, Anthony Cappello, and Piotr Hajłasz,
*A geometric approach to second-order differentiability of convex functions* (`arXiv:2303.06265v2`),
proving Alexandrov's second-order differentiability theorem for convex functions on $\mathbb{R}^n$
by combining local $C^{1,1}$ upper approximation (Corollary `\label{T14}`), Rademacher's theorem,
Lebesgue density points, and quadratic touching regularity (Lemma `\label{T19}`).

Note that Lemma `\label{T11}`
(`Papers.arxiv_2303_06265.ae_hasSecondOrderTaylorAt_of_le_isC11On`) does not require `g` to be
convex (as observed in the remark following Lemma `\label{T11}`, lines 622–626); the formal
statement omits the unused convexity hypothesis on `g`.

## Main declarations

- **Classical Hessian matrix**:
  `Papers.arxiv_2303_06265.hessianMatrix`,
  `Papers.arxiv_2303_06265.hessianMatrix_def`,
  `Papers.arxiv_2303_06265.hessianMatrix_apply`,
  `Papers.arxiv_2303_06265.inner_hessianMatrix_toEuclideanLin`,
  `Papers.arxiv_2303_06265.isSymm_hessianMatrix_of_differentiableAt`,
  `Papers.arxiv_2303_06265.hasSecondOrderTaylorAt_of_differentiableAt_fderiv`.
- **Density-point touching and Alexandrov's theorem**:
  `Papers.arxiv_2303_06265.ae_hasSecondOrderTaylorAt_of_le_isC11On`,
  `Papers.arxiv_2303_06265.ae_exists_hasSecondOrderTaylorAt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v2`):
- Lemma `\label{T11}` and equation `\eqref{eq16}` (Section 4, lines 613–655):
  `Papers.arxiv_2303_06265.ae_hasSecondOrderTaylorAt_of_le_isC11On`, with classical Hessian
  matrix `Papers.arxiv_2303_06265.hessianMatrix` and Peano Taylor expansion
  `Papers.arxiv_2303_06265.hasSecondOrderTaylorAt_of_differentiableAt_fderiv`.
- Theorem `\label{T7}` and equation `\eqref{eq3}` (Section 1, lines 189–197; proof in Section 4,
  lines 656–658): `Papers.arxiv_2303_06265.ae_exists_hasSecondOrderTaylorAt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Filter MeasureTheory Metric Set Topology
open scoped Asymptotics ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Classical Hessian Matrix and Second-Order Peano Taylor Expansion -/

section HessianAndPeano

/-- The classical Hessian matrix `D²g(x)` of a function `g : EuclideanSpace ℝ (Fin n) → ℝ` at `x`,
with `(i, j)`-entry `fderiv ℝ (fderiv ℝ g) x e_j e_i`. -/
@[expose] noncomputable def hessianMatrix {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

theorem hessianMatrix_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix g x =
      Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := rfl

@[simp]
theorem hessianMatrix_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix g x i j =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := rfl

/-- The bilinear form `⟪(hessianMatrix g x).toEuclideanLin u, v⟫_ℝ` equals the second Fréchet
derivative `fderiv ℝ (fderiv ℝ g) x u v`. -/
theorem inner_hessianMatrix_toEuclideanLin {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    ⟪(hessianMatrix g x).toEuclideanLin u, v⟫_ℝ = fderiv ℝ (fderiv ℝ g) x u v := by
  have hu : u = ∑ j : Fin n, u j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  rw [inner_toEuclideanLin_eq_dotProduct]
  calc
    v.ofLp ⬝ᵥ (hessianMatrix g x).mulVec u.ofLp
      = ∑ i : Fin n, v.ofLp i * ∑ j : Fin n, hessianMatrix g x i j * u.ofLp j := by
        simp only [dotProduct, Matrix.mulVec]
    _ = ∑ i : Fin n, v.ofLp i *
          ∑ j : Fin n, u.ofLp j * hessianMatrix g x i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = fderiv ℝ (fderiv ℝ g) x (∑ j : Fin n, u j • EuclideanSpace.single j (1 : ℝ))
          (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)) := by
        simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hessianMatrix_apply]
    _ = fderiv ℝ (fderiv ℝ g) x u v := by rw [← hu, ← hv]

/-- Young's symmetry theorem for `hessianMatrix`: if `g` is differentiable on a neighborhood of `x`
and `fderiv ℝ g` is differentiable at `x`, then `hessianMatrix g x` is symmetric. -/
theorem isSymm_hessianMatrix_of_differentiableAt {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hg' : DifferentiableAt ℝ (fderiv ℝ g) x) :
    (hessianMatrix g x).IsSymm := by
  ext i j
  change hessianMatrix g x j i = hessianMatrix g x i j
  simp only [hessianMatrix_apply]
  exact second_derivative_symmetric_of_eventually_of_real
    (hg.mono fun _ hy ↦ hy.hasFDerivAt) hg'.hasFDerivAt
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Second-order Taylor expansion with Peano remainder: if `g` is differentiable on a neighborhood
of `x₀` and `fderiv ℝ g` is differentiable at `x₀`, then `g` has a second-order Taylor expansion at
`x₀` with Hessian `hessianMatrix g x₀`. -/
theorem hasSecondOrderTaylorAt_of_differentiableAt_fderiv {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g y)
    (hg' : DifferentiableAt ℝ (fderiv ℝ g) x₀) :
    HasSecondOrderTaylorAt g x₀ (hessianMatrix g x₀) := by
  have hg_x₀ : DifferentiableAt ℝ g x₀ := hg.self_of_nhds
  have hsymm : (hessianMatrix g x₀).IsSymm :=
    isSymm_hessianMatrix_of_differentiableAt hg hg'
  rw [hasSecondOrderTaylorAt_iff_isLittleO]
  refine ⟨hg_x₀, hsymm, ?_⟩
  set B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ g) x₀
  have hB_inner : ∀ v, ⟪(hessianMatrix g x₀).toEuclideanLin v, v⟫_ℝ = B v v :=
    fun v ↦ inner_hessianMatrix_toEuclideanLin g x₀ v v
  have hlittleO : (fun y ↦ fderiv ℝ g y - fderiv ℝ g x₀ - B (y - x₀)) =o[𝓝 x₀]
      (fun y ↦ y - x₀) :=
    hasFDerivAt_iff_isLittleO.mp hg'.hasFDerivAt
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff.mp hg
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hlittleO hc)
  refine Metric.eventually_nhds_iff.mpr ⟨min r₀ r₁, lt_min hr₀ hr₁, fun y hy ↦ ?_⟩
  let h : EuclideanSpace ℝ (Fin n) := y - x₀
  let φ : ℝ → ℝ := fun t ↦
    g (x₀ + t • h) - g x₀ - t * fderiv ℝ g x₀ h - (1 / 2 : ℝ) * t ^ 2 * B h h
  let φ' : ℝ → ℝ := fun t ↦
    (fderiv ℝ g (x₀ + t • h) - fderiv ℝ g x₀ - t • B h) h
  have hseg_lt : ∀ t ∈ Icc (0 : ℝ) 1, dist (x₀ + t • h) x₀ < min r₀ r₁ := fun t ht ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have hnorm : ‖h‖ < min r₀ r₁ := by simpa only [dist_eq_norm] using hy
    calc
      t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖h‖ := one_mul _
      _ < min r₀ r₁ := hnorm
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hmem₀ : dist (x₀ + t • h) x₀ < r₀ := (hseg_lt t ht).trans_le (min_le_left _ _)
    have h1 : HasDerivAt (fun s : ℝ ↦ g (x₀ + s • h)) (fderiv ℝ g (x₀ + t • h) h) t := by
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x₀
      exact (hball₀ hmem₀).hasFDerivAt.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ g x₀ h) (fderiv ℝ g x₀ h) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ g x₀ h)
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * B h h) (t * B h h) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert ((hp.const_mul (1 / 2 : ℝ)).mul_const (B h h)) using 1
      ring
    have hφ'_eq : φ' t = fderiv ℝ g (x₀ + t • h) h - fderiv ℝ g x₀ h - t * B h h := by
      simp only [φ', sub_apply, smul_apply, smul_eq_mul]
    rw [hφ'_eq]
    exact ((h1.sub_const (g x₀)).sub h2).sub h3
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = g y - g x₀ - fderiv ℝ g x₀ h - (1 / 2 : ℝ) * B h h := by
    simp [φ, h]
  have hrem_eq : φ 1 = φ' θ := by
    simpa [hφ0] using hslope.symm
  have hθ_lt₁ : dist (x₀ + θ • h) x₀ < r₁ :=
    (hseg_lt θ (Ioo_subset_Icc_self hθ)).trans_le (min_le_right _ _)
  have hbound := hball₁ hθ_lt₁
  have hsub_eq : x₀ + θ • h - x₀ = θ • h := add_sub_cancel_left x₀ (θ • h)
  rw [hsub_eq, map_smul] at hbound
  have hnorm_φ' : ‖φ' θ‖ ≤ c * ‖h‖ ^ 2 := by
    calc
      ‖φ' θ‖ ≤ ‖fderiv ℝ g (x₀ + θ • h) - fderiv ℝ g x₀ - θ • B h‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ h
      _ ≤ (c * ‖θ • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg h)
      _ = c * (θ * ‖h‖) * ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
      _ ≤ c * (1 * ‖h‖) * ‖h‖ := by gcongr; exact hθ.2.le
      _ = c * ‖h‖ ^ 2 := by ring
  rw [hB_inner h, ← hφ1, hrem_eq, Real.norm_of_nonneg (sq_nonneg _)]
  exact hnorm_φ'

end HessianAndPeano

/-! ### 2. Convexity Lower Bound and Density-Point Distance Lemma -/

section Helpers

/-- For a convex function `f` on a set `U` that is differentiable at `y ∈ U`, the affine tangent
plane at `y` lies below `f` on `U`: `f y + fderiv ℝ f y (x - y) ≤ f x`. -/
private lemma add_fderiv_le_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} (hf : ConvexOn ℝ U f) {y : E} (hy : y ∈ U)
    (hdiff : DifferentiableAt ℝ f y) {x : E} (hx : x ∈ U) :
    f y + fderiv ℝ f y (x - y) ≤ f x := by
  let g : ℝ → ℝ := fun t ↦ f (y + t • (x - y))
  have hderiv : HasDerivAt g (fderiv ℝ f y (x - y)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
    have hfd : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • (x - y)) := by
      simpa using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  have hsecant : ∀ t ∈ Ioo (0 : ℝ) 1, (g t - g 0) / t ≤ f x - f y := fun t ht ↦ by
    have hcombo : y + t • (x - y) = (1 - t) • y + t • x := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hconv := hf.2 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← hcombo] at hconv
    simp only [smul_eq_mul] at hconv
    have hgt : g t - g 0 ≤ t * (f x - f y) := by
      simp only [g, zero_smul, add_zero]
      linarith
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  have htend : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ f y (x - y))) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) hsub)
    simpa [div_eq_inv_mul, smul_eq_mul] using hslope
  have hle : fderiv ℝ f y (x - y) ≤ f x - f y :=
    le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hsecant)
  linarith

/-- The coincidence set `{x ∈ U | f x = g x}` of two functions continuous on an open set `U` is
measurable. -/
private lemma measurableSet_eq_on_open {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {U : Set E} {f g : E → ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) : MeasurableSet {x ∈ U | f x = g x} := by
  have hdiff : ContinuousOn (fun x ↦ f x - g x) U := hf.sub hg
  have hopen : IsOpen {x ∈ U | f x ≠ g x} := by
    have hset : {x ∈ U | f x ≠ g x} = U ∩ (fun x ↦ f x - g x) ⁻¹' ({0}ᶜ : Set ℝ) := by
      ext x; simp [sub_eq_zero]
    rw [hset]
    exact hdiff.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hcompl : {x ∈ U | f x = g x} = U \ {x ∈ U | f x ≠ g x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩⟩
  rw [hcompl]
  exact hU.measurableSet.diff hopen.measurableSet

/-- At a Lebesgue density point `x₀` of a measurable set `A` in `ℝⁿ`, the distance from `x` to `A`
is `o(‖x - x₀‖)` as `x → x₀`: for every `ε > 0`, eventually near `x₀` there exists `y ∈ A` with
`‖x - y‖ ≤ ε * ‖x - x₀‖`. -/
private lemma eventually_exists_mem_norm_sub_le_of_densityPoint {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ A)
    (hdens : Tendsto (fun r ↦ volume (A ∩ closedBall x₀ r) / volume (closedBall x₀ r))
      (𝓝[>] 0) (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ y ∈ A, ‖x - y‖ ≤ ε * ‖x - x₀‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine Filter.Eventually.of_forall fun x ↦ ⟨x₀, hx₀, ?_⟩
    have hxx₀ : x = x₀ := Subsingleton.elim x x₀
    subst hxx₀
    simp
  · let c : ℝ := (ε / (1 + ε)) ^ n
    have hc_pos : 0 < c := by positivity
    have hc_lt : c < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)) hn
    have h1c_lt : ENNReal.ofReal (1 - c) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    have hev_r : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (1 - c) < volume (A ∩ closedBall x₀ r) / volume (closedBall x₀ r) :=
      hdens.eventually (Ioi_mem_nhds h1c_lt)
    obtain ⟨δ, hδ, hδ_spec⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev_r
    refine Metric.eventually_nhds_iff.mpr ⟨δ / (1 + ε), div_pos hδ (by linarith), fun x hx ↦ ?_⟩
    by_cases hxx₀ : x = x₀
    · refine ⟨x₀, hx₀, ?_⟩
      subst hxx₀
      simp
    · by_contra hno
      push Not at hno
      let r : ℝ := (1 + ε) * ‖x - x₀‖
      have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx₀)
      have hr_pos : 0 < r := mul_pos (by linarith) hnorm_pos
      have hr_lt : r < δ := by
        have hx' : ‖x - x₀‖ < δ / (1 + ε) := by simpa only [dist_eq_norm] using hx
        have h1e : 0 < 1 + ε := by linarith
        calc
          r = (1 + ε) * ‖x - x₀‖ := rfl
          _ < (1 + ε) * (δ / (1 + ε)) := mul_lt_mul_of_pos_left hx' h1e
          _ = δ := mul_div_cancel₀ δ h1e.ne'
      have hgt := hδ_spec ⟨hr_pos, hr_lt⟩
      have hball_sub : closedBall x (ε * ‖x - x₀‖) ⊆ closedBall x₀ r \ A := by
        intro z hz
        refine ⟨?_, fun hzA ↦ ?_⟩
        · rw [mem_closedBall, dist_eq_norm] at hz ⊢
          have htri : ‖z - x₀‖ ≤ ‖z - x‖ + ‖x - x₀‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (z - x) (x - x₀)
          linarith
        · have hdist : ‖x - z‖ ≤ ε * ‖x - x₀‖ := by
            simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
          exact not_le.mpr (hno z hzA) hdist
      have hsplit : volume (A ∩ closedBall x₀ r) + volume (closedBall x₀ r \ A) =
          volume (closedBall x₀ r) := by
        rw [inter_comm]
        exact measure_inter_add_sdiff (closedBall x₀ r) hA
      have hvol_small : volume (closedBall x (ε * ‖x - x₀‖)) =
          ENNReal.ofReal c * volume (closedBall x₀ r) := by
        have h1 := Measure.addHaar_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin n)))
          x (mul_nonneg hε.le (norm_nonneg (x - x₀)))
        have h2 := Measure.addHaar_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin n)))
          x₀ hr_pos.le
        rw [finrank_euclideanSpace_fin] at h1 h2
        rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h1e_ne : (1 + ε) ≠ 0 := by linarith
        dsimp only [c, r]
        rw [← mul_pow]
        congr 1
        field_simp [h1e_ne]
      have hvol_r_lt : volume (closedBall x₀ r) ≠ ⊤ := measure_closedBall_lt_top.ne
      have hdiff_ge : ENNReal.ofReal c * volume (closedBall x₀ r) ≤ volume (closedBall x₀ r \ A) :=
        hvol_small ▸ measure_mono hball_sub
      have hle_sum : volume (A ∩ closedBall x₀ r) + ENNReal.ofReal c * volume (closedBall x₀ r) ≤
          volume (closedBall x₀ r) :=
        (add_le_add le_rfl hdiff_ge).trans_eq hsplit
      have hle_inter : volume (A ∩ closedBall x₀ r) ≤
          ENNReal.ofReal (1 - c) * volume (closedBall x₀ r) := by
        have h1 : ENNReal.ofReal (1 - c) * volume (closedBall x₀ r) +
            ENNReal.ofReal c * volume (closedBall x₀ r) = volume (closedBall x₀ r) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hc_pos.le, sub_add_cancel,
            ENNReal.ofReal_one, one_mul]
        have hfin : ENNReal.ofReal c * volume (closedBall x₀ r) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_r_lt
        exact (ENNReal.add_le_add_iff_right hfin).mp (hle_sum.trans_eq h1.symm)
      have hdiv_le : volume (A ∩ closedBall x₀ r) / volume (closedBall x₀ r) ≤
          ENNReal.ofReal (1 - c) :=
        ENNReal.div_le_of_le_mul hle_inter
      exact not_lt_of_ge hdiv_le hgt

end Helpers

/-! ### 3. Lemma `\label{T11}` and Theorem `\label{T7}` (Alexandrov's Theorem) -/

section AlexandrovTheorem

/-- If `f` is convex on `ball 0 R`, `g` is $C^{1,1}$ on `ball 0 R`, and `f ≤ g` on `ball 0 R`,
then at almost every point `x₀ ∈ {x ∈ ball 0 R | f x = g x}`, `f` admits a second-order Taylor
expansion with symmetric Hessian `hessianMatrix g x₀`. -/
theorem ae_hasSecondOrderTaylorAt_of_le_isC11On {n : ℕ} {R : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ (Metric.ball 0 R) f)
    (hfg : ∀ x ∈ Metric.ball 0 R, f x ≤ g x)
    (hg_c11 : IsC11On (Metric.ball 0 R) g) :
    ∀ᵐ x₀ ∂(volume.restrict {x ∈ Metric.ball 0 R | f x = g x}),
      HasSecondOrderTaylorAt f x₀ (hessianMatrix g x₀) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | f x = g x}
  -- `A` is measurable because `f` and `g` are continuous on the open ball `U`.
  have hf_cont : ContinuousOn f U := by
    simpa only [isOpen_ball.interior_eq] using hf.continuousOn_interior
  have hA_meas : MeasurableSet A :=
    measurableSet_eq_on_open isOpen_ball hf_cont hg_c11.continuousOn
  -- Obtain the global Lipschitz constant `L` of `fderiv ℝ g` on `U`.
  obtain ⟨L, hL⟩ := hg_c11.exists_lipschitzOnWith
  -- By Rademacher's theorem, `fderiv ℝ g` is differentiable at a.e. `x₀ ∈ U` (hence a.e. in `A`).
  have hrad_U : ∀ᵐ x₀ ∂volume, x₀ ∈ U → DifferentiableAt ℝ (fderiv ℝ g) x₀ := by
    filter_upwards [hL.ae_differentiableWithinAt_of_mem] with x₀ hx₀ hx₀U
    exact (hx₀ hx₀U).differentiableAt (isOpen_ball.mem_nhds hx₀U)
  have hrad_A : ∀ᵐ x₀ ∂(volume.restrict A), DifferentiableAt ℝ (fderiv ℝ g) x₀ := by
    rw [ae_restrict_iff' hA_meas]
    filter_upwards [hrad_U] with x₀ hx₀ hx₀A
    exact hx₀ hx₀A.1
  -- By Lebesgue's density theorem, a.e. `x₀ ∈ A` is a density point of `A`.
  have hdens_A : ∀ᵐ x₀ ∂(volume.restrict A),
      Tendsto (fun r ↦ volume (A ∩ closedBall x₀ r) / volume (closedBall x₀ r)) (𝓝[>] 0) (𝓝 1) :=
    Besicovitch.ae_tendsto_measure_inter_div volume A
  have hmem_A : ∀ᵐ x₀ ∂(volume.restrict A), x₀ ∈ A := ae_restrict_mem hA_meas
  filter_upwards [hmem_A, hrad_A, hdens_A] with x₀ hx₀A hdg_diff hdens
  have hx₀U : x₀ ∈ U := hx₀A.1
  have hfx₀ : f x₀ = g x₀ := hx₀A.2
  -- Lemma `T19` at `x₀`: `f` is differentiable at `x₀` with `fderiv ℝ f x₀ = fderiv ℝ g x₀`.
  have hT19_x₀ := differentiableAt_and_isBigO_of_le_isC11On hf hg_c11 hfg hx₀U hfx₀
  have hf_diff_x₀ : DifferentiableAt ℝ f x₀ := hT19_x₀.1
  have hfd_eq_x₀ : fderiv ℝ f x₀ = fderiv ℝ g x₀ := hT19_x₀.2.1
  -- Peano second-order Taylor expansion for `g` at `x₀`.
  have hg_diff_nhds : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g y :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀U) fun y hy ↦ hg_c11.differentiableAt hy
  have hg_taylor : HasSecondOrderTaylorAt g x₀ (hessianMatrix g x₀) :=
    hasSecondOrderTaylorAt_of_differentiableAt_fderiv hg_diff_nhds hdg_diff
  have hg_littleO := (hasSecondOrderTaylorAt_iff_isLittleO.mp hg_taylor).2.2
  -- It suffices to show `g x - f x = o(‖x - x₀‖ ^ 2)` as `x → x₀`.
  have hsub_littleO : (fun x ↦ g x - f x) =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖ ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    -- Choose `ε > 0` with `L * ε ^ 2 ≤ c`.
    let ε : ℝ := Real.sqrt (c / ((L : ℝ) + 1))
    have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hc (by positivity))
    have hLε : (L : ℝ) * ε ^ 2 ≤ c := by
      rw [Real.sq_sqrt (div_nonneg hc.le (by positivity))]
      have hL1 : 0 < (L : ℝ) + 1 := by positivity
      calc
        (L : ℝ) * (c / ((L : ℝ) + 1)) ≤ ((L : ℝ) + 1) * (c / ((L : ℝ) + 1)) := by
          gcongr; linarith
        _ = c := mul_div_cancel₀ c hL1.ne'
    have hclose := eventually_exists_mem_norm_sub_le_of_densityPoint hA_meas hx₀A hdens hε
    filter_upwards [isOpen_ball.mem_nhds hx₀U, hclose] with x hxU ⟨y, hyA, hxy⟩
    have hyU : y ∈ U := hyA.1
    have hfy_eq : f y = g y := hyA.2
    have hT19_y := differentiableAt_and_isBigO_of_le_isC11On hf hg_c11 hfg hyU hfy_eq
    have hconv_low : g y + fderiv ℝ g y (x - y) ≤ f x := by
      rw [← hfy_eq, ← hT19_y.2.1]
      exact add_fderiv_le_of_convexOn hf hyU hT19_y.1 hxU
    have hfg_x : f x ≤ g x := hfg x hxU
    have hg_quad : |g x - g y - fderiv ℝ g y (x - y)| ≤ (L : ℝ) * ‖x - y‖ ^ 2 :=
      abs_sub_sub_fderiv_le_of_isC11On (convex_ball 0 R) isOpen_ball
        hg_c11.differentiableOn hL hyU hxU
    have h0_le : 0 ≤ g x - f x := sub_nonneg.mpr hfg_x
    have hgf_le : g x - f x ≤ (L : ℝ) * ‖x - y‖ ^ 2 := by
      have h1 : g x - f x ≤ g x - g y - fderiv ℝ g y (x - y) := by linarith
      exact h1.trans ((le_abs_self _).trans hg_quad)
    have hxy_sq : ‖x - y‖ ^ 2 ≤ ε ^ 2 * ‖x - x₀‖ ^ 2 := by
      calc
        ‖x - y‖ ^ 2 ≤ (ε * ‖x - x₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
        _ = ε ^ 2 * ‖x - x₀‖ ^ 2 := mul_pow ε ‖x - x₀‖ 2
    rw [Real.norm_of_nonneg h0_le, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      g x - f x ≤ (L : ℝ) * ‖x - y‖ ^ 2 := hgf_le
      _ ≤ (L : ℝ) * (ε ^ 2 * ‖x - x₀‖ ^ 2) := mul_le_mul_of_nonneg_left hxy_sq L.coe_nonneg
      _ = ((L : ℝ) * ε ^ 2) * ‖x - x₀‖ ^ 2 := by ring
      _ ≤ c * ‖x - x₀‖ ^ 2 := mul_le_mul_of_nonneg_right hLε (sq_nonneg _)
  -- Combine `f x - g x = o(‖x - x₀‖ ^ 2)` with the Peano expansion of `g` at `x₀`.
  rw [hasSecondOrderTaylorAt_iff_isLittleO]
  refine ⟨hf_diff_x₀, hg_taylor.isSymm, ?_⟩
  have hcombine : (fun x ↦ f x - f x₀ - fderiv ℝ f x₀ (x - x₀) -
      (1 / 2 : ℝ) * ⟪(hessianMatrix g x₀).toEuclideanLin (x - x₀), x - x₀⟫_ℝ) =
      fun x ↦ (g x - g x₀ - fderiv ℝ g x₀ (x - x₀) -
        (1 / 2 : ℝ) * ⟪(hessianMatrix g x₀).toEuclideanLin (x - x₀), x - x₀⟫_ℝ) -
        (g x - f x) := by
    funext x
    rw [hfx₀, hfd_eq_x₀]
    ring
  rw [hcombine]
  exact hg_littleO.sub hsub_littleO

/-- **Alexandrov's Theorem**: every convex function `f : EuclideanSpace ℝ (Fin n) → ℝ` is
differentiable almost everywhere, and at almost every point admits a symmetric matrix `H` giving
a second-order Taylor expansion `HasSecondOrderTaylorAt f x H`. -/
theorem ae_exists_hasSecondOrderTaylorAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    (∀ᵐ x ∂volume, DifferentiableAt ℝ f x) ∧
    ∀ᵐ x ∂volume, ∃ H : Matrix (Fin n) (Fin n) ℝ, HasSecondOrderTaylorAt f x H := by
  have hsecond : ∀ᵐ x ∂volume, ∃ H : Matrix (Fin n) (Fin n) ℝ, HasSecondOrderTaylorAt f x H := by
    let Bad : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | ¬ ∃ H : Matrix (Fin n) (Fin n) ℝ, HasSecondOrderTaylorAt f x H}
    rw [ae_iff]
    change volume Bad = 0
    have hcover : Bad = ⋃ k : ℕ, Bad ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (k + 1) := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
      exact ⟨fun hx ↦ let ⟨k, hk⟩ := exists_nat_gt ‖x‖; ⟨k, hx, hk.trans (lt_add_one _)⟩,
        fun ⟨_, hx, _⟩ ↦ hx⟩
    rw [hcover]
    refine measure_iUnion_null fun k ↦ ?_
    let R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    -- On `ball 0 R`, `Bad ∩ ball 0 R` has measure `< ENNReal.ofReal ε` for every `ε > 0`.
    have hlt_eps : ∀ ε : ℝ, 0 < ε →
        volume (Bad ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) < ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨g, -, hg_c11, hfg, hvol_ne⟩ :=
        exists_convex_isC11On_ball_ge_and_volume_lt hf hR hε
      have hT11 := ae_hasSecondOrderTaylorAt_of_le_isC11On
        (hf.subset (Set.subset_univ _) (convex_ball 0 R)) hfg hg_c11
      let A : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Metric.ball 0 R | f x = g x}
      have hf_cont : ContinuousOn f (Metric.ball 0 R) := by
        simpa only [isOpen_ball.interior_eq] using
          (hf.subset (Set.subset_univ _) (convex_ball 0 R)).continuousOn_interior
      have hA_meas : MeasurableSet A :=
        measurableSet_eq_on_open isOpen_ball hf_cont hg_c11.continuousOn
      have hbad_A : volume (Bad ∩ A) = 0 := by
        have hzero : volume.restrict A {x | ¬ HasSecondOrderTaylorAt f x (hessianMatrix g x)} = 0 :=
          ae_iff.mp hT11
        rw [Measure.restrict_apply' hA_meas] at hzero
        have hsub_null : Bad ∩ A ⊆
            {x | ¬ HasSecondOrderTaylorAt f x (hessianMatrix g x)} ∩ A :=
          fun x ⟨hxBad, hxA⟩ ↦ ⟨fun h ↦ hxBad ⟨hessianMatrix g x, h⟩, hxA⟩
        exact measure_mono_null hsub_null hzero
      have hsub : Bad ∩ Metric.ball 0 R ⊆
          (Bad ∩ A) ∪ {x ∈ Metric.ball 0 R | f x ≠ g x} := by
        intro x ⟨hxBad, hxR⟩
        by_cases hEq : f x = g x
        · exact Or.inl ⟨hxBad, hxR, hEq⟩
        · exact Or.inr ⟨hxR, hEq⟩
      calc
        volume (Bad ∩ Metric.ball 0 R)
          ≤ volume ((Bad ∩ A) ∪ {x ∈ Metric.ball 0 R | f x ≠ g x}) := measure_mono hsub
        _ ≤ volume (Bad ∩ A) + volume {x ∈ Metric.ball 0 R | f x ≠ g x} := measure_union_le _ _
        _ = volume {x ∈ Metric.ball 0 R | f x ≠ g x} := by rw [hbad_A, zero_add]
        _ < ENNReal.ofReal ε := hvol_ne
    by_contra hne
    have hpos : 0 < volume (Bad ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
      pos_iff_ne_zero.mpr hne
    have hlt_top : volume (Bad ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top
    have hr_pos : 0 < (volume (Bad ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal :=
      ENNReal.toReal_pos hpos.ne' hlt_top.ne
    have hcontra := hlt_eps _ hr_pos
    rw [ENNReal.ofReal_toReal hlt_top.ne] at hcontra
    exact lt_irrefl _ hcontra
  exact ⟨hsecond.mono fun _ ⟨_, hH⟩ ↦ hH.differentiableAt, hsecond⟩

end AlexandrovTheorem

end Papers.arxiv_2303_06265
