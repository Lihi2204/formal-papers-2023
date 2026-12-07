module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v4), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.NeumannSpectrum.DiffeomorphismPullback
public import Papers.arxiv_2305_11799.Perturbation

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Perturbation Pullback Diffeomorphism and Metric Asymptotic Expansion

Constructs the inverse diffeomorphism `perturbInv f η t : Ω_t → Q` of the boundary perturbation
`deformMap (boundaryPerturbField f η) t : Q → Ω_t` for small `|t|`, establishes uniform `C¹` and
Jacobian bounds, and proves the exact pullback weight identity and quadratic matrix expansion
`pullbackMatrix = I + t B + t² R_t` for Section 5 of `arXiv:2305.11799v4`.

## Main declarations

* `Papers.arxiv_2305_11799.perturbInv`: inverse map `(x, y) ↦ (x, g_x⁻¹(y))` of
  `deformMap (boundaryPerturbField f η) t`.
* `Papers.arxiv_2305_11799.perturbBMatrix`, `Papers.arxiv_2305_11799.perturbRMatrix`:
  first-order matrix `B(y)` and second-order remainder `R_t(y)` in the pullback metric expansion.
* `Papers.arxiv_2305_11799.perturb_bijective_properties`: global two-sided inversion,
  `ContDiff ℝ ∞`, uniform derivative/Jacobian bounds, and exact pullback weight and matrix
  formulas under `|t| * Mf * Mη' ≤ 1 / 2`.
* `Papers.arxiv_2305_11799.eventually_perturb_pullback_properties`: specialization to `∀ᶠ t`
  in `𝓝 0` mapping between `perturbedSquareOpen f η t` and `unitSquareOpen`.

## Source correspondence

Rigorizes the boundary-perturbation diffeomorphism pullback in Section 5 (`main.tex:944-1003`) of
`main.tex` (`arXiv:2305.11799v4`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE NeumannSpectrum
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Real Topology

section PerturbMapsAndMatrices

/-- Inverse map of the boundary-normal deformation `deformMap (boundaryPerturbField f η) t`,
sending `(x, y)` to `(x, z)` where `z - t * f(x) * η(z) = y`. -/
@[expose] def perturbInv (f η : ℝ → ℝ) (t : ℝ) (p : E2) : E2 :=
  !₂[p 0, Function.invFun (fun z : ℝ ↦ z - t * f (p 0) * η z) (p 1)]

/-- Definitional unfolding of `perturbInv`. -/
theorem perturbInv_def (f η : ℝ → ℝ) (t : ℝ) (p : E2) :
    perturbInv f η t p = !₂[p 0, Function.invFun (fun z : ℝ ↦ z - t * f (p 0) * η z) (p 1)] :=
  rfl

@[simp] theorem perturbInv_apply (f η : ℝ → ℝ) (t : ℝ) (p : E2) :
    perturbInv f η t p = !₂[p 0, Function.invFun (fun z : ℝ ↦ z - t * f (p 0) * η z) (p 1)] :=
  rfl

/-- First-order symmetric matrix `B(y)` in the pullback metric expansion
`A_t(y) = I + t • B(y) + t² • R_t(y)` on `Q`. -/
@[expose] def perturbBMatrix (f η : ℝ → ℝ) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-f (y 0) * deriv η (y 1), deriv f (y 0) * η (y 1);
     deriv f (y 0) * η (y 1), f (y 0) * deriv η (y 1)]

/-- Definitional unfolding of `perturbBMatrix`. -/
theorem perturbBMatrix_def (f η : ℝ → ℝ) (y : E2) :
    perturbBMatrix f η y =
      !![-f (y 0) * deriv η (y 1), deriv f (y 0) * η (y 1);
         deriv f (y 0) * η (y 1), f (y 0) * deriv η (y 1)] :=
  rfl

@[simp] theorem perturbBMatrix_apply (f η : ℝ → ℝ) (y : E2) :
    perturbBMatrix f η y =
      !![-f (y 0) * deriv η (y 1), deriv f (y 0) * η (y 1);
         deriv f (y 0) * η (y 1), f (y 0) * deriv η (y 1)] :=
  rfl

/-- Second-order positive-semidefinite remainder matrix `R_t(y)` in
`A_t(y) = I + t • B(y) + t² • R_t(y)`, nonzero only in the `(1, 1)` entry. -/
@[expose] def perturbRMatrix (f η : ℝ → ℝ) (t : ℝ) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0;
     0, ((deriv f (y 0) * η (y 1)) ^ 2 + (f (y 0) * deriv η (y 1)) ^ 2) /
          (1 - t * f (y 0) * deriv η (y 1))]

/-- Definitional unfolding of `perturbRMatrix`. -/
theorem perturbRMatrix_def (f η : ℝ → ℝ) (t : ℝ) (y : E2) :
    perturbRMatrix f η t y =
      !![0, 0;
         0, ((deriv f (y 0) * η (y 1)) ^ 2 + (f (y 0) * deriv η (y 1)) ^ 2) /
              (1 - t * f (y 0) * deriv η (y 1))] :=
  rfl

@[simp] theorem perturbRMatrix_apply (f η : ℝ → ℝ) (t : ℝ) (y : E2) :
    perturbRMatrix f η t y =
      !![0, 0;
         0, ((deriv f (y 0) * η (y 1)) ^ 2 + (f (y 0) * deriv η (y 1)) ^ 2) /
              (1 - t * f (y 0) * deriv η (y 1))] :=
  rfl

end PerturbMapsAndMatrices

section LinearTriangularHelpers

private def lowerTri2 (a b c : ℝ) : E2 →L[ℝ] E2 :=
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  ((a • innerSL ℝ e₀).smulRight e₀) + ((b • innerSL ℝ e₀ + c • innerSL ℝ e₁).smulRight e₁)

private theorem lowerTri2_apply (a b c : ℝ) (v : E2) :
    lowerTri2 a b c v = !₂[a * v 0, b * v 0 + c * v 1] := by
  ext i; fin_cases i <;>
    simp [lowerTri2, innerSL_apply_apply (𝕜 := ℝ), EuclideanSpace.inner_single_left]

private theorem norm_lowerTri2_le (a b c : ℝ) : ‖lowerTri2 a b c‖ ≤ |a| + |b| + |c| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
  have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)
  have h1 : |b * v 0 + c * v 1| ≤ |b| * |v 0| + |c| * |v 1| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have h2 : (b * v 0 + c * v 1) ^ 2 ≤ (|b| * |v 0| + |c| * |v 1|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq : ‖lowerTri2 a b c v‖ ^ 2 ≤ ((|a| + |b| + |c|) * ‖v‖) ^ 2 := by
    rw [lowerTri2_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have ha_sq : (a * v 0) ^ 2 = (|a| * |v 0|) ^ 2 := by
      rw [← sq_abs (a * v 0), abs_mul, mul_pow]
    have hm0 : |a| * |v 0| ≤ |a| * ‖v‖ := mul_le_mul_of_nonneg_left hv0 (abs_nonneg a)
    have hm1 : |b| * |v 0| + |c| * |v 1| ≤ (|b| + |c|) * ‖v‖ := by
      nlinarith [abs_nonneg b, abs_nonneg c]
    have hm_sq1 : (|a| * |v 0|) ^ 2 ≤ (|a| * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm0 2
    have hm_sq2 : (|b| * |v 0| + |c| * |v 1|) ^ 2 ≤ ((|b| + |c|) * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm1 2
    have hcross : (|a| * ‖v‖) ^ 2 + ((|b| + |c|) * ‖v‖) ^ 2 ≤ ((|a| + |b| + |c|) * ‖v‖) ^ 2 := by
      have hnn : 0 ≤ 2 * |a| * (|b| + |c|) * ‖v‖ ^ 2 := by positivity
      linarith
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem det_lowerTri2 (a b c : ℝ) : (lowerTri2 a b c).det = a * c := by
  change LinearMap.det (lowerTri2 a b c : E2 →ₗ[ℝ] E2) = a * c
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b₂, Matrix.det_fin_two, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp [b₂, lowerTri2_apply, EuclideanSpace.basisFun_apply]

private def lowerTri2Equiv (b c : ℝ) (hc : c ≠ 0) : E2 ≃L[ℝ] E2 :=
  ContinuousLinearEquiv.equivOfInverse (lowerTri2 1 b c) (lowerTri2 1 (-b / c) (1 / c))
    (fun v ↦ by
      ext i; fin_cases i <;>
        simp only [lowerTri2_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul]
      field_simp [hc]; ring)
    (fun w ↦ by
      ext i; fin_cases i <;>
        simp only [lowerTri2_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul]
      field_simp [hc]; ring)

private theorem lowerTri2_toMatrix_entry (a b c : ℝ) (i j : Fin 2) :
    LinearMap.toMatrix'
        ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj (lowerTri2 a b c).toLinearMap) i j =
      ((lowerTri2 a b c) (EuclideanSpace.single j 1)).ofLp i := by
  have h := congrFun (Matrix.toLin'_apply
    (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
      (lowerTri2 a b c).toLinearMap))
    (Pi.single j (1 : ℝ))) i
  rw [Matrix.toLin'_toMatrix'] at h
  have hmv : (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
      (lowerTri2 a b c).toLinearMap) *ᵥ Pi.single j (1 : ℝ)) i =
    LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
      (lowerTri2 a b c).toLinearMap) i j := by
    fin_cases j <;> simp [Matrix.mulVec, dotProduct]
  exact hmv.symm.trans h.symm

end LinearTriangularHelpers

section PerturbPullbackTheory

private theorem eq_zero_of_notMem_tsupport' {g : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport g) :
    g x = 0 :=
  Function.notMem_support.mp fun h ↦ hx (subset_tsupport g h)

private theorem exists_global_bound_of_tsupport' {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hsupp : tsupport g ⊆ Icc a b) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |g x| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hg.norm.continuousOn
  refine ⟨max 1 M₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀), fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · have h1 := hM₀ ⟨x, hsupp hx, rfl⟩
    dsimp only at h1; rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right 1 M₀)
  · rw [eq_zero_of_notMem_tsupport' hx, abs_zero]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)).le

private theorem tsupport_deriv_subset' {g : ℝ → ℝ} :
    tsupport (deriv g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport (f := g))
  by_contra hnot
  have hev : g =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_of_mem
    ((isOpen_compl_iff.mpr (isClosed_tsupport (f := g))).mem_nhds hnot)
    fun y hy ↦ eq_zero_of_notMem_tsupport' hy
  exact hx (hev.deriv_eq.trans (by simp))

private theorem slice_bijective {f η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2))
    {t Mf Mη' : ℝ} (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (ht : |t| * Mf * Mη' ≤ 1 / 2) (x : ℝ) :
    Function.Bijective (fun z : ℝ ↦ z - t * f x * η z) := by
  let g : ℝ → ℝ := fun z ↦ z - t * f x * η z
  have hg_cont : Continuous g := by
    have := hη.continuous; dsimp only [g]; fun_prop
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf x)
  have hMη'_nn : 0 ≤ Mη' := (abs_nonneg _).trans (hMη' 0)
  have hg_mono : StrictMono g := by
    refine strictMono_of_deriv_pos fun y ↦ ?_
    have hηy : HasDerivAt η (deriv η y) y :=
      ((hη.differentiable (by simp)).differentiableAt).hasDerivAt
    have hd : HasDerivAt g (1 - t * f x * deriv η y) y :=
      ((hasDerivAt_id y).sub (hηy.const_mul (t * f x))).congr_deriv (by ring)
    rw [hd.deriv]
    have habs : |t * f x * deriv η y| ≤ |t| * Mf * Mη' := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMf x) (abs_nonneg _)) (hMη' y)
        (abs_nonneg _) (by positivity)
    linarith [(abs_le.mp habs).2]
  refine ⟨hg_mono.injective, fun w ↦ ?_⟩
  let a : ℝ := min (-1) (w - 1)
  let b : ℝ := max 1 (w + 1)
  have ha_le : a ≤ b := by
    calc a ≤ -1 := min_le_left _ _
      _ ≤ 1 := by norm_num
      _ ≤ b := le_max_left _ _
  have hga : g a = a := by
    have ha_out : a ∉ tsupport η := fun h ↦ by
      linarith [(hηsupp h).1, (min_le_left (-1) (w - 1) : a ≤ -1)]
    simp [g, eq_zero_of_notMem_tsupport' ha_out]
  have hgb : g b = b := by
    have hb_out : b ∉ tsupport η := fun h ↦ by
      linarith [(hηsupp h).2, (le_max_left (1 : ℝ) (w + 1) : 1 ≤ b)]
    simp [g, eq_zero_of_notMem_tsupport' hb_out]
  have hw : w ∈ Icc (g a) (g b) := by
    rw [hga, hgb]
    exact ⟨(min_le_right (-1) (w - 1)).trans (by linarith),
      le_trans (by linarith) (le_max_right 1 (w + 1))⟩
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc ha_le hg_cont.continuousOn hw
  exact ⟨z, hz⟩

private theorem contDiff_perturbFwd {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    (t : ℝ) :
    ContDiff ℝ ∞ (deformMap (boundaryPerturbField f η) t) := by
  have hp0 : ContDiff ℝ ∞ (fun p : E2 ↦ p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : E2 ↦ p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hvec : deformMap (boundaryPerturbField f η) t =
      fun p : E2 ↦ p + (t * (-f (p 0) * η (p 1))) • (EuclideanSpace.single 1 1 : E2) := by
    ext p i; fin_cases i <;>
      simp [deformMap_apply, boundaryPerturbField_apply]
  rw [hvec]
  exact contDiff_id.add
    ((contDiff_const.mul ((hf.comp hp0).neg.mul (hη.comp hp1))).smul contDiff_const)

private theorem hasFDerivAt_perturbFwd {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    (t : ℝ) (q : E2) :
    HasFDerivAt (deformMap (boundaryPerturbField f η) t)
      (lowerTri2 1 (-t * deriv f (q 0) * η (q 1)) (1 - t * f (q 0) * deriv η (q 1))) q := by
  have hfq : HasDerivAt f (deriv f (q 0)) (q 0) :=
    ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
  have hηq : HasDerivAt η (deriv η (q 1)) (q 1) :=
    ((hη.differentiable (by simp)).differentiableAt).hasDerivAt
  have hf_comp : HasFDerivAt (fun z : E2 ↦ f (z 0))
      (deriv f (q 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) q := by
    simpa [Function.comp_def] using hfq.comp_hasFDerivAt q (hasFDerivAt_coord0 q)
  have hη_comp : HasFDerivAt (fun z : E2 ↦ η (z 1))
      (deriv η (q 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q := by
    simpa [Function.comp_def] using hηq.comp_hasFDerivAt q (hasFDerivAt_coord1 q)
  have hprod : HasFDerivAt (fun z : E2 ↦ f (z 0) * η (z 1))
      ((deriv f (q 0) * η (q 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (f (q 0) * deriv η (q 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q := by
    refine (hf_comp.mul hη_comp).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    ring
  have h0 : HasFDerivAt (fun z : E2 ↦ z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) q :=
    hasFDerivAt_coord0 q
  have h1 : HasFDerivAt (fun z : E2 ↦ z 1 - t * f (z 0) * η (z 1))
      ((-t * deriv f (q 0) * η (q 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (1 - t * f (q 0) * deriv η (q 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q := by
    have heq : (fun z : E2 ↦ z 1 - t * f (z 0) * η (z 1)) =
        fun z ↦ z 1 - t * (f (z 0) * η (z 1)) := funext fun z ↦ by ring
    rw [heq]
    refine ((hasFDerivAt_coord1 q).sub (hprod.const_mul t)).congr_fderiv ?_
    ext v; simp only [sub_apply, add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      smul_eq_mul]; ring
  have hvec : deformMap (boundaryPerturbField f η) t =
      fun z : E2 ↦ z 0 • (EuclideanSpace.single 0 1 : E2) +
        (z 1 - t * f (z 0) * η (z 1)) • (EuclideanSpace.single 1 1 : E2) := by
    ext z i; fin_cases i
    · simp [deformMap_apply, boundaryPerturbField_apply]
    · simp [deformMap_apply, boundaryPerturbField_apply]; ring
  rw [hvec]
  refine ((h0.smul_const (EuclideanSpace.single 0 1)).add
    (h1.smul_const (EuclideanSpace.single 1 1))).congr_fderiv ?_
  ext v; simp only [lowerTri2, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply (𝕜 := ℝ), EuclideanSpace.inner_single_left, EuclideanSpace.proj,
    PiLp.proj_apply, starRingEnd_apply, star_one, one_mul, smul_eq_mul]

/-- Under `|t| * Mf * Mη' ≤ 1 / 2`, `deformMap (boundaryPerturbField f η) t` and `perturbInv f η t`
are smooth (`C^∞`) global two-sided inverses with explicit Jacobian bounds, exact inverse weight
`1 - t f(y₀) η'(y₁)`, and exact pullback metric `I + t B + t² R_t`. -/
theorem perturb_bijective_properties {f η : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η)
    (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2))
    {t Mf Mf' Mη Mη' : ℝ}
    (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hMη : ∀ y : ℝ, |η y| ≤ Mη) (hMη' : ∀ y : ℝ, |deriv η y| ≤ Mη')
    (ht : |t| * Mf * Mη' ≤ 1 / 2) :
    (∀ q : E2, perturbInv f η t (deformMap (boundaryPerturbField f η) t q) = q) ∧
    (∀ p : E2, deformMap (boundaryPerturbField f η) t (perturbInv f η t p) = p) ∧
    ContDiff ℝ ∞ (perturbInv f η t) ∧
    ContDiff ℝ ∞ (deformMap (boundaryPerturbField f η) t) ∧
    (∀ p : E2, ‖fderiv ℝ (perturbInv f η t) p‖ ≤ 1 + 2 * (|t| * Mf' * Mη) + 2) ∧
    (∀ q : E2, ‖fderiv ℝ (deformMap (boundaryPerturbField f η) t) q‖ ≤
      1 + |t| * Mf' * Mη + (3 / 2 : ℝ)) ∧
    (∀ p : E2, (1 / 2 : ℝ) ≤ |(fderiv ℝ (perturbInv f η t) p).det|) ∧
    (∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1) ∧
      1 - t * f (y 0) * deriv η (y 1) ≤ 3 / 2) ∧
    (∀ y : E2,
      (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ =
        1 - t * f (y 0) * deriv η (y 1)) ∧
    (∀ y : E2,
      pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y =
        1 + t • perturbBMatrix f η y + t ^ 2 • perturbRMatrix f η t y) := by
  let Ψ := deformMap (boundaryPerturbField f η) t
  let Φ := perturbInv f η t
  have hbij : ∀ x : ℝ, Function.Bijective (fun z : ℝ ↦ z - t * f x * η z) :=
    slice_bijective hη hηsupp hMf hMη' ht
  have hleft : ∀ q : E2, Φ (Ψ q) = q := fun q ↦ by
    have hc0 : (Ψ q) 0 = q 0 := by simp [Ψ]
    have hc1 : (Ψ q) 1 = q 1 - t * f (q 0) * η (q 1) := by simp [Ψ]; ring
    ext i; fin_cases i
    · simp [Φ, hc0]
    · simp only [Φ, perturbInv_apply, Fin.mk_one, Matrix.cons_val_one, hc0, hc1]
      exact (hbij (q 0)).1 (Function.invFun_eq ((hbij (q 0)).2 _))
  have hright : ∀ p : E2, Ψ (Φ p) = p := fun p ↦ by
    have hc0 : (Φ p) 0 = p 0 := by simp [Φ]
    have hinv : (Φ p) 1 - t * f (p 0) * η ((Φ p) 1) = p 1 := by
      simp only [Φ, perturbInv_apply, Matrix.cons_val_one]
      exact Function.invFun_eq ((hbij (p 0)).2 (p 1))
    ext i; fin_cases i
    · simp [Ψ, hc0]
    · simp only [Ψ, deformMap_apply, boundaryPerturbField_apply, PiLp.add_apply, PiLp.smul_apply,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, hc0]
      linarith
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (hMf 0)
  have hMf'_nn : 0 ≤ Mf' := (abs_nonneg _).trans (hMf' 0)
  have hMη_nn : 0 ≤ Mη := (abs_nonneg _).trans (hMη 0)
  have hMη'_nn : 0 ≤ Mη' := (abs_nonneg _).trans (hMη' 0)
  have hd_bounds : ∀ y : E2,
      (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1) ∧
        1 - t * f (y 0) * deriv η (y 1) ≤ 3 / 2 := fun y ↦ by
    have habs : |t * f (y 0) * deriv η (y 1)| ≤ |t| * Mf * Mη' := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMf _) (abs_nonneg _)) (hMη' _)
        (abs_nonneg _) (by positivity)
    obtain ⟨hlo, hhi⟩ := abs_le.mp (habs.trans ht)
    exact ⟨by linarith, by linarith⟩
  have hΨ_cd : ContDiff ℝ ∞ Ψ := contDiff_perturbFwd hf hη t
  let equivAt (q : E2) : E2 ≃L[ℝ] E2 :=
    lowerTri2Equiv (-t * deriv f (q 0) * η (q 1)) (1 - t * f (q 0) * deriv η (q 1))
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (hd_bounds q).1))
  have hfd_equiv (q : E2) : HasFDerivAt Ψ (equivAt q : E2 →L[ℝ] E2) q :=
    hasFDerivAt_perturbFwd hf hη t q
  have hΨ_strict (q : E2) : HasStrictFDerivAt Ψ (equivAt q : E2 →L[ℝ] E2) q :=
    hΨ_cd.contDiffAt.hasStrictFDerivAt (hfd_equiv q) (by simp)
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]; intro p
    have hs := hΨ_strict (Φ p)
    have hloc := hs.localInverse_unique (Eventually.of_forall hleft)
    rw [hright p] at hloc
    have hinv_cd := hΨ_cd.contDiffAt.to_localInverse (hfd_equiv (Φ p)) (by simp)
    rw [hright p] at hinv_cd
    exact hinv_cd.congr_of_eventuallyEq (hloc.mono fun _ h ↦ h)
  have hΦ_fderiv (p : E2) :
      fderiv ℝ Φ p =
        lowerTri2 1 (t * deriv f ((Φ p) 0) * η ((Φ p) 1) /
            (1 - t * f ((Φ p) 0) * deriv η ((Φ p) 1)))
          (1 / (1 - t * f ((Φ p) 0) * deriv η ((Φ p) 1))) := by
    have hs := hΨ_strict (Φ p)
    have hfd := hs.to_local_left_inverse (Eventually.of_forall hleft)
    rw [hright p] at hfd
    have heq : ((equivAt (Φ p)).symm : E2 →L[ℝ] E2) =
        lowerTri2 1 (t * deriv f ((Φ p) 0) * η ((Φ p) 1) /
            (1 - t * f ((Φ p) 0) * deriv η ((Φ p) 1)))
          (1 / (1 - t * f ((Φ p) 0) * deriv η ((Φ p) 1))) := by
      ext v i; simp [equivAt, lowerTri2Equiv]
    exact heq ▸ hfd.hasFDerivAt.fderiv
  refine ⟨hleft, hright, hΦ_cd, hΨ_cd, fun p ↦ ?_, fun q ↦ ?_, fun p ↦ ?_, hd_bounds,
      fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hΦ_fderiv p]
    refine (norm_lowerTri2_le _ _ _).trans ?_
    obtain ⟨hd_lo, _⟩ := hd_bounds (Φ p)
    have hd_pos : 0 < 1 - t * f ((Φ p) 0) * deriv η ((Φ p) 1) := by linarith
    have hb_bd : |t * deriv f ((Φ p) 0) * η ((Φ p) 1) /
        (1 - t * f ((Φ p) 0) * deriv η ((Φ p) 1))| ≤ 2 * (|t| * Mf' * Mη) := by
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hnum : |t * deriv f ((Φ p) 0) * η ((Φ p) 1)| ≤ |t| * Mf' * Mη := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hMf' _) (abs_nonneg _)) (hMη _)
          (abs_nonneg _) (by positivity)
      calc |t * deriv f ((Φ p) 0) * η ((Φ p) 1)| ≤ |t| * Mf' * Mη := hnum
        _ = (2 * (|t| * Mf' * Mη)) * (1 / 2) := by ring
        _ ≤ (2 * (|t| * Mf' * Mη)) * (1 - t * f ((Φ p) 0) * deriv η ((Φ p) 1)) :=
            mul_le_mul_of_nonneg_left hd_lo (by positivity)
    have hc_bd : |1 / (1 - t * f ((Φ p) 0) * deriv η ((Φ p) 1))| ≤ 2 := by
      rw [abs_div, abs_one, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      linarith
    rw [abs_one]; linarith
  · rw [(hasFDerivAt_perturbFwd hf hη t q).fderiv]
    refine (norm_lowerTri2_le _ _ _).trans ?_
    obtain ⟨hd_lo, hd_hi⟩ := hd_bounds q
    have hb_bd : |-t * deriv f (q 0) * η (q 1)| ≤ |t| * Mf' * Mη := by
      rw [abs_mul, abs_mul, abs_neg]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMf' _) (abs_nonneg _)) (hMη _)
        (abs_nonneg _) (by positivity)
    have hc_bd : |1 - t * f (q 0) * deriv η (q 1)| ≤ 3 / 2 :=
      abs_le.mpr ⟨by linarith, hd_hi⟩
    rw [abs_one]; linarith
  · rw [hΦ_fderiv p, det_lowerTri2, one_mul]
    obtain ⟨_, hd_hi⟩ := hd_bounds (Φ p)
    have hd_pos : 0 < 1 - t * f ((Φ p) 0) * deriv η ((Φ p) 1) := by
      linarith [(hd_bounds (Φ p)).1]
    rw [abs_of_pos (one_div_pos.mpr hd_pos), le_div_iff₀ hd_pos]
    linarith
  · rw [pullbackWeight_apply, hΦ_fderiv (Ψ y), hleft y, det_lowerTri2, one_mul]
    obtain ⟨hd_lo, _⟩ := hd_bounds y
    have hd_pos : 0 < 1 - t * f (y 0) * deriv η (y 1) := by linarith
    rw [abs_of_pos (one_div_pos.mpr hd_pos), one_div, inv_inv]
  · rw [pullbackMatrix_apply, hΦ_fderiv (Ψ y), hleft y, det_lowerTri2, one_mul]
    obtain ⟨hd_lo, _⟩ := hd_bounds y
    have hd_pos : 0 < 1 - t * f (y 0) * deriv η (y 1) := by linarith
    have hdet_abs : |1 / (1 - t * f (y 0) * deriv η (y 1))|⁻¹ =
        1 - t * f (y 0) * deriv η (y 1) := by
      rw [abs_of_pos (one_div_pos.mpr hd_pos), one_div, inv_inv]
    rw [hdet_abs]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one,
        one_ne_zero, perturbBMatrix_apply, perturbRMatrix_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
      simp_rw [lowerTri2_toMatrix_entry] <;>
      simp only [lowerTri2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.single_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
        mul_one, mul_zero, zero_mul, add_zero, zero_add]
    · ring
    · field_simp [hd_pos.ne']
    · field_simp [hd_pos.ne']
    · field_simp [hd_pos.ne']; ring

/-- Combined diffeomorphism, bound, and metric-expansion bundle for `∀ᶠ t in 𝓝 (0 : ℝ)` on
`perturbedSquareOpen f η t` and `unitSquareOpen`. -/
theorem eventually_perturb_pullback_properties {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfsupp : tsupport f ⊆ Ioo 0 1)
    (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2)) :
    ∃ Mf Mf' Mη Mη' : ℝ, 0 < Mf ∧ 0 < Mf' ∧ 0 < Mη ∧ 0 < Mη' ∧
      (∀ x : ℝ, |f x| ≤ Mf) ∧ (∀ x : ℝ, |deriv f x| ≤ Mf') ∧
      (∀ y : ℝ, |η y| ≤ Mη) ∧ (∀ y : ℝ, |deriv η y| ≤ Mη') ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        |t| * Mf * Mη' ≤ 1 / 2 ∧
        ContDiffOn ℝ 1 (perturbInv f η t) (perturbedSquareOpen f η t : Set E2) ∧
        ContDiffOn ℝ 1 (deformMap (boundaryPerturbField f η) t) (unitSquareOpen : Set E2) ∧
        MapsTo (perturbInv f η t) (perturbedSquareOpen f η t : Set E2) (unitSquareOpen : Set E2) ∧
        MapsTo (deformMap (boundaryPerturbField f η) t) (unitSquareOpen : Set E2)
          (perturbedSquareOpen f η t : Set E2) ∧
        LeftInvOn (deformMap (boundaryPerturbField f η) t) (perturbInv f η t)
          (perturbedSquareOpen f η t : Set E2) ∧
        RightInvOn (deformMap (boundaryPerturbField f η) t) (perturbInv f η t)
          (unitSquareOpen : Set E2) ∧
        (∀ x ∈ (perturbedSquareOpen f η t : Set E2),
          ‖fderiv ℝ (perturbInv f η t) x‖ ≤ 1 + 2 * (|t| * Mf' * Mη) + 2) ∧
        (∀ y ∈ (unitSquareOpen : Set E2),
          ‖fderiv ℝ (deformMap (boundaryPerturbField f η) t) y‖ ≤
            1 + |t| * Mf' * Mη + (3 / 2 : ℝ)) ∧
        (∀ x ∈ (perturbedSquareOpen f η t : Set E2),
          (1 / 2 : ℝ) ≤ |(fderiv ℝ (perturbInv f η t) x).det|) ∧
        (∀ y : E2, (1 / 2 : ℝ) ≤ 1 - t * f (y 0) * deriv η (y 1) ∧
          1 - t * f (y 0) * deriv η (y 1) ≤ 3 / 2) ∧
        (∀ y : E2,
          (pullbackWeight (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y)⁻¹ =
            1 - t * f (y 0) * deriv η (y 1)) ∧
        (∀ y : E2,
          pullbackMatrix (perturbInv f η t) (deformMap (boundaryPerturbField f η) t) y =
            1 + t • perturbBMatrix f η y + t ^ 2 • perturbRMatrix f η t y) := by
  obtain ⟨Mf, hMf_pos, hMf⟩ := exists_global_bound_of_tsupport' hf.continuous
    (hfsupp.trans Ioo_subset_Icc_self)
  obtain ⟨Mf', hMf'_pos, hMf'⟩ := exists_global_bound_of_tsupport' (hf.continuous_deriv (by simp))
    (tsupport_deriv_subset'.trans (hfsupp.trans Ioo_subset_Icc_self))
  obtain ⟨Mη, hMη_pos, hMη⟩ := exists_global_bound_of_tsupport' hη.continuous
    (hηsupp.trans Ioo_subset_Icc_self)
  obtain ⟨Mη', hMη'_pos, hMη'⟩ := exists_global_bound_of_tsupport'
    (hη.continuous_deriv (by simp))
    (tsupport_deriv_subset'.trans (hηsupp.trans Ioo_subset_Icc_self))
  refine ⟨Mf, Mf', Mη, Mη', hMf_pos, hMf'_pos, hMη_pos, hMη'_pos, hMf, hMf', hMη, hMη', ?_⟩
  have h2M : 0 < 2 * Mf * Mη' := by positivity
  filter_upwards [eventually_coe_perturbedSquareOpen_eq hf hfsupp hη hη0 hηsupp,
    Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr h2M)] with t ⟨hcoe, _⟩ ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht_bd : |t| * Mf * Mη' ≤ 1 / 2 := by
    have hmul : |t| * (2 * Mf * Mη') < 1 := (lt_div_iff₀ h2M).mp (by simpa [one_div] using ht)
    have hmul2 : 2 * (|t| * Mf * Mη') = |t| * (2 * Mf * Mη') := by ring
    linarith
  obtain ⟨hleft, hright, hΦ_cd, hΨ_cd, hL1, hL2, hdet, hd_bd, hwt, hmat⟩ :=
    perturb_bijective_properties hf hη hηsupp hMf hMf' hMη hMη' ht_bd
  refine ⟨ht_bd, (hΦ_cd.of_le (by simp)).contDiffOn, (hΨ_cd.of_le (by simp)).contDiffOn,
    fun x hx ↦ ?_, fun y hy ↦ ?_, fun x _ ↦ hright x, fun y _ ↦ hleft y,
    fun x _ ↦ hL1 x, fun y _ ↦ hL2 y, fun x _ ↦ hdet x, hd_bd, hwt, hmat⟩
  · rw [hcoe] at hx; obtain ⟨y, hy, rfl⟩ := hx; rwa [hleft y]
  · rw [hcoe]; exact ⟨y, hy, rfl⟩

end PerturbPullbackTheory

end Papers.arxiv_2305_11799
