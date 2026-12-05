module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congwen Liu, Heng Xu, "Lipschitz continuity
   of the solutions to the Dirichlet problems for the invariant Laplacians", arXiv:2304.07760 (v1),
   https://arxiv.org/abs/2304.07760v1, DOI: https://doi.org/10.1016/j.jmaa.2024.128447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2304_07760.Basic
public import Papers.arxiv_2304_07760.PoissonKernel
public import Papers.arxiv_2304_07760.DirichletExistence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Solvability Threshold (`ϑ > -1/2`) for the `Δ_ϑ`-Dirichlet Problem

This module completes Lemma 2.1 of Liu and Xu (`arXiv:2304.07760v1`) by proving non-existence of
classical solutions for `ϑ ≤ -1/2` (via spherical averaging and radial ODE comparison) and
combining it with `DirichletExistence` to characterize solvability for all continuous boundary data
`φ ∈ C(𝕊ⁿ⁻¹)` (`2 ≤ n`) by `ϑ > -1/2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_07760.not_exists_isInvHarmonicDirichletSol_one_of_le_neg_half`: for `2 ≤ n`
  and `ϑ ≤ -1/2`, the Dirichlet problem with constant boundary datum `1` admits no classical
  solution.
* `Papers.arxiv_2304_07760.exists_isInvHarmonicDirichletSol_iff`: solvability for all
  `φ ∈ C(𝕊ⁿ⁻¹)` holds if and only if `ϑ > -1/2`.

## Source correspondence

`main.tex` (Section 2, lines 271–285, Lemma 2.1):
* `not_exists_isInvHarmonicDirichletSol_one_of_le_neg_half`,
  `exists_isInvHarmonicDirichletSol_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07760

open Filter Finset InnerProductSpace Laplacian MeasureTheory Metric
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Non-existence of classical solutions for `ϑ ≤ -1/2` -/

private lemma smul_sphere_mem_ball {n : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    t • (ζ : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
  have hζ1 : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  rw [hζ1, mul_one]
  exact abs_lt.mpr ⟨ht.1, ht.2⟩

private lemma one_sub_norm_sq_pos_ball {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) : 0 < 1 - ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ < 1 := by simpa using hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  linarith

private lemma deriv_eq_fderiv_one {f : ℝ → ℝ} {f' : ℝ →L[ℝ] ℝ} {t : ℝ}
    (hf : HasFDerivAt f f' t) : deriv f t = fderiv ℝ f t 1 := by
  have hd : HasDerivAt f (f' 1) t := hasFDerivAt_iff_hasDerivAt.mp hf
  rw [hd.deriv, hf.fderiv]

private lemma integrable_continuous_sphere {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_finset_sum_sphere {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ∑ i ∈ s, F i ζ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const :
      Continuous (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (0 : ℝ)))
  | @insert a s ha ih =>
    have heq : (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ∑ i ∈ insert a s, F i ζ) =
        fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ F a ζ + ∑ i ∈ s, F i ζ := by
      ext ζ; exact Finset.sum_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private noncomputable def radialAvg {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (t • (ζ : EuclideanSpace ℝ (Fin n)))
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

private lemma contDiffOn_radialAvg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) :
    ContDiffOn ℝ 2 (radialAvg u) (Set.Ioo (-1 : ℝ) 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let W : Set (ℝ × E) := {p : ℝ × E | p.1 • p.2 ∈ Metric.ball (0 : E) 1}
  have h := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := TauCeti.Probability.uniformSphereMeasure E)
    (integrable_const (1 : ℝ)) continuous_subtype_val
    (Metric.isOpen_ball.preimage (continuous_fst.smul continuous_snd))
    (hu_cd.comp ((contDiff_fst.smul contDiff_snd).contDiffOn) fun _ hp ↦ hp)
    (U := Set.Ioo (-1 : ℝ) 1) fun _ ht ζ ↦ smul_sphere_mem_ball ht ζ
  exact h.congr fun t _ ↦ by
    dsimp only [radialAvg]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by simp)

private lemma deriv_radialAvg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (radialAvg u) t =
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fderiv ℝ u (t • (ζ : EuclideanSpace ℝ (Fin n))) (ζ : EuclideanSpace ℝ (Fin n))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let W : Set (ℝ × E) := {p : ℝ × E | p.1 • p.2 ∈ Metric.ball (0 : E) 1}
  have hW : IsOpen W := Metric.isOpen_ball.preimage (continuous_fst.smul continuous_snd)
  have hmem : ∀ ζ : Metric.sphere (0 : E) 1, t • (ζ : E) ∈ Metric.ball (0 : E) 1 :=
    smul_sphere_mem_ball ht
  have hF_cd : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ u (p.1 • p.2)) W :=
    (hu_cd.of_le one_le_two).comp ((contDiff_fst.smul contDiff_snd).contDiffOn) fun _ hp ↦ hp
  have hd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μ)
    (integrable_const (1 : ℝ)) continuous_subtype_val hW hF_cd hmem
  have hint := TauCeti.integrable_smul_of_continuousOn (μ := μ) (integrable_const (1 : ℝ))
    continuous_subtype_val (hF_cd.fderiv_partial_of_isOpen (m := 0) hW).continuousOn hmem
  have hrad : radialAvg u =
      fun s : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, (1 : ℝ) • u (s • (ζ : E)) ∂μ :=
    funext fun s ↦ MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by simp)
  rw [hrad, deriv_eq_fderiv_one hd, hd.fderiv, ContinuousLinearMap.integral_apply hint 1]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  have hu_diff : DifferentiableAt ℝ u (t • (ζ : E)) :=
    (hu_cd.differentiableOn two_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds (hmem ζ))
  have hd_ζ := hu_diff.hasFDerivAt.comp_hasDerivAt t
    (by simpa using (hasDerivAt_id t).smul_const (ζ : E))
  have hcomp_eq : (fun s : ℝ ↦ u (s • (ζ : E))) = u ∘ fun s : ℝ ↦ s • (ζ : E) := rfl
  change (1 : ℝ) • fderiv ℝ (fun s : ℝ ↦ u (s • (ζ : E))) t 1 = fderiv ℝ u (t • (ζ : E)) (ζ : E)
  rw [one_smul, hcomp_eq, fderiv_apply_one_eq_deriv, hd_ζ.deriv]

private lemma hasDerivAt_fderiv_radial {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasDerivAt
      (fun s : ℝ ↦ fderiv ℝ u (s • (ζ : EuclideanSpace ℝ (Fin n)))
        (ζ : EuclideanSpace ℝ (Fin n)))
      (iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n)))
        ![(ζ : EuclideanSpace ℝ (Fin n)), (ζ : EuclideanSpace ℝ (Fin n))]) r := by
  have hu_fd : DifferentiableAt ℝ (fderiv ℝ u) (r • (ζ : EuclideanSpace ℝ (Fin n))) :=
    ((hu_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds (smul_sphere_mem_ball hr ζ))
  have hline : HasDerivAt (fun s : ℝ ↦ s • (ζ : EuclideanSpace ℝ (Fin n)))
      (ζ : EuclideanSpace ℝ (Fin n)) r := by
    simpa using (hasDerivAt_id r).smul_const (ζ : EuclideanSpace ℝ (Fin n))
  have hclm := (hu_fd.hasFDerivAt.comp_hasDerivAt r hline).clm_apply
    (hasDerivAt_const r (ζ : EuclideanSpace ℝ (Fin n)))
  simp only [ContinuousLinearMap.map_zero, add_zero] at hclm
  exact hclm.congr_deriv (by rw [iteratedFDeriv_two_apply]; rfl)

private lemma second_deriv_radialAvg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (deriv (radialAvg u)) r =
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n)))
          ![(ζ : EuclideanSpace ℝ (Fin n)), (ζ : EuclideanSpace ℝ (Fin n))]
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let W : Set (ℝ × E) := {p : ℝ × E | p.1 • p.2 ∈ Metric.ball (0 : E) 1}
  have hW : IsOpen W := Metric.isOpen_ball.preimage (continuous_fst.smul continuous_snd)
  have hmem : ∀ ζ : Metric.sphere (0 : E) 1, r • (ζ : E) ∈ Metric.ball (0 : E) 1 :=
    smul_sphere_mem_ball hr
  have hF₁_cd : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ fderiv ℝ u (p.1 • p.2) p.2) W :=
    ((hu_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).comp
      ((contDiff_fst.smul contDiff_snd).contDiffOn) fun _ hp ↦ hp).clm_apply
      contDiff_snd.contDiffOn
  have hd2 := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μ)
    (integrable_const (1 : ℝ)) continuous_subtype_val hW hF₁_cd hmem
  have hint2 := TauCeti.integrable_smul_of_continuousOn (μ := μ) (integrable_const (1 : ℝ))
    continuous_subtype_val (hF₁_cd.fderiv_partial_of_isOpen (m := 0) hW).continuousOn hmem
  have hev : deriv (radialAvg u) =ᶠ[𝓝 r]
      fun s : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, (1 : ℝ) • fderiv ℝ u (s • (ζ : E)) (ζ : E) ∂μ := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    rw [deriv_radialAvg hu_cd hs]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by simp)
  rw [hev.deriv_eq, deriv_eq_fderiv_one hd2, hd2.fderiv, ContinuousLinearMap.integral_apply hint2 1]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  change (1 : ℝ) • fderiv ℝ (fun s : ℝ ↦ fderiv ℝ u (s • (ζ : E)) (ζ : E)) r 1 =
    iteratedFDeriv ℝ 2 u (r • (ζ : E)) ![(ζ : E), (ζ : E)]
  rw [one_smul, fderiv_apply_one_eq_deriv, (hasDerivAt_fderiv_radial hu_cd hr ζ).deriv]

private noncomputable def planeRotLinear {n : ℕ} (j i : Fin n) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun k ↦
    if k = j then Real.cos s * x j - Real.sin s * x i
    else if k = i then Real.sin s * x j + Real.cos s * x i
    else x k)
  map_add' x y := by
    ext k; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext k; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private noncomputable def planeRotEquiv {n : ℕ} {j i : Fin n} (hji : j ≠ i) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  have hinv : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      planeRotLinear j i (-t) (planeRotLinear j i t x) = x := by
    intro t x
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp only [planeRotLinear, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hji.symm,
        Real.cos_neg, Real.sin_neg]
      linear_combination x k * Real.cos_sq_add_sin_sq t
    · by_cases hki : k = i
      · subst hki
        simp only [planeRotLinear, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hkj,
          Real.cos_neg, Real.sin_neg]
        linear_combination x k * Real.cos_sq_add_sin_sq t
      · simp [planeRotLinear, hkj, hki]
  { toLinearEquiv :=
      { toLinearMap := planeRotLinear j i s
        invFun := planeRotLinear j i (-s)
        left_inv := hinv s
        right_inv := fun x ↦ by simpa using hinv (-s) x }
    norm_map' := fun x ↦ by
      change ‖planeRotLinear j i s x‖ = ‖x‖
      suffices hsq : ‖planeRotLinear j i s x‖ ^ 2 = ‖x‖ ^ 2 by
        nlinarith [norm_nonneg (planeRotLinear j i s x), norm_nonneg x]
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hsplit : ∀ f : Fin n → ℝ,
          ∑ k : Fin n, f k = f j + f i + ∑ k ∈ (Finset.univ.erase j).erase i, f k := by
        intro f
        have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j),
          ← Finset.add_sum_erase (Finset.univ.erase j) f hi]
        ring
      rw [hsplit, hsplit (fun k ↦ x k ^ 2)]
      simp only [planeRotLinear, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hji.symm]
      have hrest : ∑ k ∈ (Finset.univ.erase j).erase i,
          (if k = j then Real.cos s * x j - Real.sin s * x i
            else if k = i then Real.sin s * x j + Real.cos s * x i else x k) ^ 2 =
          ∑ k ∈ (Finset.univ.erase j).erase i, x k ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hkj, hki]
      rw [hrest]
      linear_combination (x j ^ 2 + x i ^ 2) * Real.cos_sq_add_sin_sq s }

private lemma hasDerivAt_lp2_of_coord {n : ℕ} {f : ℝ → Fin n → ℝ} {g : Fin n → ℝ} {s : ℝ}
    (hf : ∀ k : Fin n, HasDerivAt (fun t ↦ f t k) (g k) s) :
    HasDerivAt (fun t : ℝ ↦ (WithLp.toLp 2 (f t) : EuclideanSpace ℝ (Fin n)))
      (WithLp.toLp 2 g) s := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s ?_
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_pi'.mpr fun k ↦ ?_
  simpa [ContinuousLinearMap.comp_toSpanSingleton] using (hf k).hasFDerivAt

private lemma hasDerivAt_planeRotEquiv {n : ℕ} {j i : Fin n} (hji : j ≠ i)
    (w : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ planeRotEquiv hji t w)
      (WithLp.toLp 2 (fun k ↦
        if k = j then -Real.sin s * w j - Real.cos s * w i
        else if k = i then Real.cos s * w j - Real.sin s * w i
        else 0)) s := by
  change HasDerivAt (fun t : ℝ ↦ (WithLp.toLp 2 (fun k ↦
      if k = j then Real.cos t * w j - Real.sin t * w i
      else if k = i then Real.sin t * w j + Real.cos t * w i else w k) :
    EuclideanSpace ℝ (Fin n))) _ s
  refine hasDerivAt_lp2_of_coord fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]
    exact (((Real.hasDerivAt_cos s).mul_const (w k)).sub
      ((Real.hasDerivAt_sin s).mul_const (w i))).congr_deriv (by ring)
  · by_cases hki : k = i
    · subst hki; simp only [hkj, ↓reduceIte]
      exact (((Real.hasDerivAt_sin s).mul_const (w j)).add
        ((Real.hasDerivAt_cos s).mul_const (w k))).congr_deriv (by ring)
    · simp only [hkj, hki, ↓reduceIte]; exact hasDerivAt_const s (w k)

private lemma hasDerivAt_deriv_planeRotEquiv {n : ℕ} {j i : Fin n} (hji : j ≠ i)
    (w : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt (deriv (fun t : ℝ ↦ planeRotEquiv hji t w))
      (WithLp.toLp 2 (fun k ↦
        if k = j then -Real.cos s * w j + Real.sin s * w i
        else if k = i then -Real.sin s * w j - Real.cos s * w i
        else 0)) s := by
  have heq : deriv (fun t : ℝ ↦ planeRotEquiv hji t w) =
      fun t : ℝ ↦ (WithLp.toLp 2 (fun k ↦
        if k = j then -Real.sin t * w j - Real.cos t * w i
        else if k = i then Real.cos t * w j - Real.sin t * w i
        else 0) : EuclideanSpace ℝ (Fin n)) :=
    funext fun t ↦ (hasDerivAt_planeRotEquiv hji w t).deriv
  rw [heq]
  refine hasDerivAt_lp2_of_coord fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]
    exact ((((Real.hasDerivAt_sin s).neg).mul_const (w k)).sub
      ((Real.hasDerivAt_cos s).mul_const (w i))).congr_deriv (by ring)
  · by_cases hki : k = i
    · subst hki; simp only [hkj, ↓reduceIte]
      exact (((Real.hasDerivAt_cos s).mul_const (w j)).sub
        ((Real.hasDerivAt_sin s).mul_const (w k))).congr_deriv (by ring)
    · simp only [hkj, hki, ↓reduceIte]; exact hasDerivAt_const s (0 : ℝ)

private lemma single_apply_eq_ite {n : ℕ} (m k : Fin n) :
    (EuclideanSpace.single m (1 : ℝ) : EuclideanSpace ℝ (Fin n)) k = if k = m then 1 else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]

private lemma second_deriv_comp_planeRotEquiv_zero {n : ℕ} {j i : Fin n} (hji : j ≠ i)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {w : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u w) :
    deriv (deriv (fun t : ℝ ↦ u (planeRotEquiv hji t w))) 0 =
      fderiv ℝ (fderiv ℝ u) w
          (w j • EuclideanSpace.single i 1 - w i • EuclideanSpace.single j 1)
          (w j • EuclideanSpace.single i 1 - w i • EuclideanSpace.single j 1) -
        (w j * fderiv ℝ u w (EuclideanSpace.single j 1) +
          w i * fderiv ℝ u w (EuclideanSpace.single i 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : ℝ → E := fun t ↦ planeRotEquiv hji t w
  let v : E := w j • EuclideanSpace.single i 1 - w i • EuclideanSpace.single j 1
  let a : E := -(w j • EuclideanSpace.single j 1 + w i • EuclideanSpace.single i 1)
  have hγ0 : γ 0 = w := by
    ext k
    simp only [γ, planeRotEquiv, planeRotLinear, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Real.cos_zero, Real.sin_zero]
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki]
  have hdγ0 : deriv γ 0 = v := by
    rw [(hasDerivAt_planeRotEquiv hji w 0).deriv]
    ext k
    change (if k = j then -Real.sin 0 * w j - Real.cos 0 * w i
        else if k = i then Real.cos 0 * w j - Real.sin 0 * w i else 0) =
      w j * (EuclideanSpace.single i (1 : ℝ) : E) k -
        w i * (EuclideanSpace.single j (1 : ℝ) : E) k
    rw [single_apply_eq_ite i k, single_apply_eq_ite j k, Real.sin_zero, Real.cos_zero]
    by_cases hkj : k = j
    · subst hkj; simp [hji]
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki]
  have hddγ0 : deriv (deriv γ) 0 = a := by
    rw [(hasDerivAt_deriv_planeRotEquiv hji w 0).deriv]
    ext k
    change (if k = j then -Real.cos 0 * w j + Real.sin 0 * w i
        else if k = i then -Real.sin 0 * w j - Real.cos 0 * w i else 0) =
      -(w j * (EuclideanSpace.single j (1 : ℝ) : E) k +
        w i * (EuclideanSpace.single i (1 : ℝ) : E) k)
    rw [single_apply_eq_ite j k, single_apply_eq_ite i k, Real.sin_zero, Real.cos_zero]
    by_cases hkj : k = j
    · subst hkj; simp [hji]
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki]
  have hγ_cd : ContDiff ℝ 2 γ := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
    refine e.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
    change ContDiff ℝ 2 (fun t : ℝ ↦
      if k = j then Real.cos t * w j - Real.sin t * w i
      else if k = i then Real.sin t * w j + Real.cos t * w i else w k)
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte]
      exact (Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const)
    · by_cases hki : k = i
      · subst hki; simp only [hkj, ↓reduceIte]
        exact (Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const)
      · simp only [hkj, hki, ↓reduceIte]; exact contDiff_const
  have h1 : deriv (u ∘ γ) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ u (γ t) (deriv γ t) := by
    have hu0 : ContDiffAt ℝ 2 u (γ 0) := by rwa [hγ0]
    have hev_u : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (γ t) :=
      hγ_cd.continuous.continuousAt.eventually
        ((hu0.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
    filter_upwards [hev_u] with t ht
    change deriv (u ∘ γ) t = fderiv ℝ u (γ t) (deriv (fun s ↦ planeRotEquiv hji s w) t)
    rw [(hasDerivAt_planeRotEquiv hji w t).deriv]
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_planeRotEquiv hji w t)).deriv
  have hu_fd : DifferentiableAt ℝ (fderiv ℝ u) (γ 0) := by
    rw [hγ0]
    exact (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hγ_d1 : DifferentiableAt ℝ γ 0 := hγ_cd.differentiable (by norm_num) 0
  have hγ_d2 : DifferentiableAt ℝ (deriv γ) 0 :=
    (hasDerivAt_deriv_planeRotEquiv hji w 0).differentiableAt
  have hclm : HasDerivAt (fun t ↦ fderiv ℝ u (γ t) (deriv γ t))
      ((fderiv ℝ (fderiv ℝ u) (γ 0) (deriv γ 0)) (deriv γ 0) +
        fderiv ℝ u (γ 0) (deriv (deriv γ) 0)) 0 :=
    (hu_fd.hasFDerivAt.comp_hasDerivAt 0 hγ_d1.hasDerivAt).clm_apply hγ_d2.hasDerivAt
  change deriv (deriv (u ∘ γ)) 0 = _
  rw [h1.deriv_eq, hclm.deriv, hγ0, hdγ0, hddγ0]
  dsimp only [a]
  rw [map_neg, map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    smul_eq_mul, smul_eq_mul]
  ring

private noncomputable def planeRotTerm {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ)
    (j i : Fin n) (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  if j = i then 0 else
    r ^ 2 * ((ζ : EuclideanSpace ℝ (Fin n)) j ^ 2 *
        iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n)))
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] -
      2 * (ζ : EuclideanSpace ℝ (Fin n)) j * (ζ : EuclideanSpace ℝ (Fin n)) i *
        iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n)))
          ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] +
      (ζ : EuclideanSpace ℝ (Fin n)) i ^ 2 *
        iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n)))
          ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]) -
    r * ((ζ : EuclideanSpace ℝ (Fin n)) j *
        fderiv ℝ u (r • (ζ : EuclideanSpace ℝ (Fin n))) (EuclideanSpace.single j 1) +
      (ζ : EuclideanSpace ℝ (Fin n)) i *
        fderiv ℝ u (r • (ζ : EuclideanSpace ℝ (Fin n))) (EuclideanSpace.single i 1))

private lemma integral_planeRotTerm_eq_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (j i : Fin n) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, planeRotTerm u r j i ζ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hW : IsOpen (Metric.ball (0 : E) 1) := Metric.isOpen_ball
  have hmem : ∀ ζ : Metric.sphere (0 : E) 1, r • (ζ : E) ∈ Metric.ball (0 : E) 1 :=
    smul_sphere_mem_ball ⟨by linarith, hr1⟩
  by_cases hji : j = i
  · simp [planeRotTerm, hji]
  · have hconst : ∀ s : ℝ,
        ∫ ζ : Metric.sphere (0 : E) 1, u (planeRotEquiv hji s (r • (ζ : E))) ∂μ =
          radialAvg u r := by
      intro s
      have hsph : ∀ y ∈ Metric.sphere (0 : E) 1, planeRotEquiv hji s y ∈ Metric.sphere (0 : E) 1 :=
        fun y hy ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hy
      have hsph' : ∀ y ∈ Metric.sphere (0 : E) 1,
          (planeRotEquiv hji s).symm y ∈ Metric.sphere (0 : E) 1 :=
        fun y hy ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hy
      let e_sph : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : E) 1 :=
        { toFun := Subtype.map (planeRotEquiv hji s) hsph
          invFun := Subtype.map (planeRotEquiv hji s).symm hsph'
          left_inv := fun ζ ↦ by ext; simp
          right_inv := fun ζ ↦ by ext; simp
          measurable_toFun := (planeRotEquiv hji s).continuous.measurable.subtype_map hsph
          measurable_invFun :=
            (planeRotEquiv hji s).symm.continuous.measurable.subtype_map hsph' }
      have hmp : MeasurePreserving e_sph μ μ :=
        ⟨e_sph.measurable, (planeRotEquiv hji s).map_uniformSphereMeasure⟩
      dsimp only [radialAvg]
      rw [← hmp.integral_comp' (fun ζ : Metric.sphere (0 : E) 1 ↦ u (r • (ζ : E)))]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by
        simp only [e_sph, MeasurableEquiv.coe_mk, map_smul]; rfl)
    have hrot_cd : ContDiff ℝ 2 (fun p : ℝ × E ↦ planeRotEquiv hji p.1 (r • p.2)) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr fun k ↦ ?_)
      have hc : ∀ m : Fin n, ContDiff ℝ 2 (fun p : ℝ × E ↦ p.2 m) := fun m ↦
        (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.comp contDiff_snd
      change ContDiff ℝ 2 (fun p : ℝ × E ↦
        if k = j then Real.cos p.1 * (r * p.2 j) - Real.sin p.1 * (r * p.2 i)
        else if k = i then Real.sin p.1 * (r * p.2 j) + Real.cos p.1 * (r * p.2 i)
        else r * p.2 k)
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]
        exact ((Real.contDiff_cos.comp contDiff_fst).mul (contDiff_const.mul (hc k))).sub
          ((Real.contDiff_sin.comp contDiff_fst).mul (contDiff_const.mul (hc i)))
      · by_cases hki : k = i
        · subst hki; simp only [hkj, ↓reduceIte]
          exact ((Real.contDiff_sin.comp contDiff_fst).mul (contDiff_const.mul (hc j))).add
            ((Real.contDiff_cos.comp contDiff_fst).mul (contDiff_const.mul (hc k)))
        · simp only [hkj, hki, ↓reduceIte]; exact contDiff_const.mul (hc k)
    let WH : Set (ℝ × E) :=
      {p : ℝ × E | planeRotEquiv hji p.1 (r • p.2) ∈ Metric.ball (0 : E) 1}
    have hWH : IsOpen WH := Metric.isOpen_ball.preimage hrot_cd.continuous
    have hmemH : ∀ ζ : Metric.sphere (0 : E) 1, ∀ s : ℝ, (s, (ζ : E)) ∈ WH := fun ζ s ↦ by
      change planeRotEquiv hji s (r • (ζ : E)) ∈ Metric.ball (0 : E) 1
      rw [Metric.mem_ball, dist_zero_right, (planeRotEquiv hji s).norm_map, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr0]
      have hζ1 : ‖(ζ : E)‖ = 1 := by simp
      rw [hζ1, mul_one]; exact hr1
    let H : ℝ × E → ℝ := fun p ↦ u (planeRotEquiv hji p.1 (r • p.2))
    have hH_cd : ContDiffOn ℝ 2 H WH := hu_cd.comp hrot_cd.contDiffOn fun _ hp ↦ hp
    have hdiff_H : ∀ (ζ : Metric.sphere (0 : E) 1) (s : ℝ),
        DifferentiableAt ℝ (fun t ↦ H (t, (ζ : E))) s := fun ζ s ↦ by
      have h1 : DifferentiableAt ℝ H (s, (ζ : E)) :=
        ((hH_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
          (hWH.mem_nhds (hmemH ζ s))
      have hline : HasDerivAt (fun t : ℝ ↦ (t, (ζ : E))) ((1 : ℝ), (0 : E)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s (ζ : E))
      exact (h1.hasFDerivAt.comp_hasDerivAt s hline).differentiableAt
    have hd1_H : ∀ s : ℝ,
        deriv (fun t : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, H (t, (ζ : E)) ∂μ) s =
          ∫ ζ : Metric.sphere (0 : E) 1, deriv (fun t : ℝ ↦ H (t, (ζ : E))) s ∂μ := by
      intro s
      have hd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μ)
        (integrable_const (1 : ℝ)) continuous_subtype_val hWH (hH_cd.of_le one_le_two)
        (fun ζ ↦ hmemH ζ s)
      have hint := TauCeti.integrable_smul_of_continuousOn (μ := μ) (integrable_const (1 : ℝ))
        continuous_subtype_val
        ((hH_cd.of_le one_le_two).fderiv_partial_of_isOpen (m := 0) hWH).continuousOn
        (fun ζ ↦ hmemH ζ s)
      have hfun : (fun t : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, H (t, (ζ : E)) ∂μ) =
          fun t : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, (1 : ℝ) • H (t, (ζ : E)) ∂μ :=
        funext fun t ↦ MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by simp)
      rw [hfun, deriv_eq_fderiv_one hd, hd.fderiv, ContinuousLinearMap.integral_apply hint 1]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      change (1 : ℝ) • fderiv ℝ (fun t ↦ H (t, (ζ : E))) s 1 =
        deriv (fun t ↦ H (t, (ζ : E))) s
      rw [one_smul, fderiv_apply_one_eq_deriv]
    let H₁ : ℝ × E → ℝ := fun p ↦ fderiv ℝ (fun s : ℝ ↦ H (s, p.2)) p.1 1
    have hH₁_cd : ContDiffOn ℝ 1 H₁ WH :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
        ((hH_cd.of_le le_rfl).fderiv_partial_of_isOpen (m := 1) hWH)
    have hd2_H :
        deriv (deriv (fun t : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, H (t, (ζ : E)) ∂μ)) 0 =
          ∫ ζ : Metric.sphere (0 : E) 1, deriv (deriv (fun t : ℝ ↦ H (t, (ζ : E)))) 0 ∂μ := by
      have hd2 := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μ)
        (integrable_const (1 : ℝ)) continuous_subtype_val hWH hH₁_cd (fun ζ ↦ hmemH ζ 0)
      have hint2 := TauCeti.integrable_smul_of_continuousOn (μ := μ) (integrable_const (1 : ℝ))
        continuous_subtype_val
        (hH₁_cd.fderiv_partial_of_isOpen (m := 0) hWH).continuousOn (fun ζ ↦ hmemH ζ 0)
      have hev : deriv (fun t : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, H (t, (ζ : E)) ∂μ) =
          fun s : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, (1 : ℝ) • H₁ (s, (ζ : E)) ∂μ := by
        ext s; rw [hd1_H s]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
        change deriv (fun t ↦ H (t, (ζ : E))) s = (1 : ℝ) • H₁ (s, (ζ : E))
        rw [one_smul]; exact (hdiff_H ζ s).hasFDerivAt.hasDerivAt.deriv
      rw [hev, deriv_eq_fderiv_one hd2, hd2.fderiv, ContinuousLinearMap.integral_apply hint2 1]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      have hderiv_fn : deriv (fun t ↦ H (t, (ζ : E))) = fun s ↦ H₁ (s, (ζ : E)) :=
        funext fun s ↦ (hdiff_H ζ s).hasFDerivAt.hasDerivAt.deriv
      change (1 : ℝ) • fderiv ℝ (fun t ↦ H₁ (t, (ζ : E))) 0 1 =
        deriv (deriv (fun t ↦ H (t, (ζ : E)))) 0
      rw [one_smul, hderiv_fn, fderiv_apply_one_eq_deriv]
    have hzero_lhs :
        deriv (deriv (fun t : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, H (t, (ζ : E)) ∂μ)) 0 = 0 := by
      have hfn : (fun t : ℝ ↦ ∫ ζ : Metric.sphere (0 : E) 1, H (t, (ζ : E)) ∂μ) =
          fun _ ↦ radialAvg u r := funext hconst
      have hd1c : deriv (fun _ : ℝ ↦ radialAvg u r) = fun _ ↦ 0 :=
        funext fun _ ↦ deriv_const _ _
      rw [hfn, hd1c, deriv_const]
    rw [hzero_lhs] at hd2_H
    rw [hd2_H]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    have hu_at : ContDiffAt ℝ 2 u (r • (ζ : E)) := hu_cd.contDiffAt (hW.mem_nhds (hmem ζ))
    dsimp only [H, planeRotTerm]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hji h).elim), second_deriv_comp_planeRotEquiv_zero hji hu_at]
    let ej : E := EuclideanSpace.single j 1
    let ei : E := EuclideanSpace.single i 1
    have hsym : fderiv ℝ (fderiv ℝ u) (r • (ζ : E)) ei ej =
        fderiv ℝ (fderiv ℝ u) (r • (ζ : E)) ej ei :=
      (ContDiffAt.isSymmSndFDerivAt hu_at (by norm_num)).eq ei ej
    have hcoord_j : (r • (ζ : E)) j = r * (ζ : E) j := rfl
    have hcoord_i : (r • (ζ : E)) i = r * (ζ : E) i := rfl
    simp only [hcoord_j, hcoord_i, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, hsym, ei, ej]
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma continuous_fderiv_sphere {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      fderiv ℝ u (r • (ζ : EuclideanSpace ℝ (Fin n))) v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    ((hu_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).continuousOn.comp_continuous
      ((continuous_const (y := r)).smul continuous_subtype_val) (smul_sphere_mem_ball hr))

private lemma continuous_iteratedFDeriv_two_sphere {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (u₁ u₂ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n))) ![u₁, u₂]) := by
  have heq : (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n))) ![u₁, u₂]) =
      fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fderiv ℝ (fderiv ℝ u) (r • (ζ : EuclideanSpace ℝ (Fin n))) u₁ u₂ :=
    funext fun ζ ↦ iteratedFDeriv_two_apply u (r • (ζ : EuclideanSpace ℝ (Fin n))) ![u₁, u₂]
  rw [heq]
  have hfd2 :=
    ((hu_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen
      Metric.isOpen_ball (m := 0) (by norm_num)).continuousOn
  exact (ContinuousLinearMap.apply ℝ ℝ u₂).continuous.comp
    ((ContinuousLinearMap.apply ℝ _ u₁).continuous.comp
      (hfd2.comp_continuous ((continuous_const (y := r)).smul continuous_subtype_val)
        (smul_sphere_mem_ball hr)))

private lemma integrable_laplacian_sphere {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Δ u (r • (ζ : EuclideanSpace ℝ (Fin n))))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  refine integrable_continuous_sphere ?_
  have heq : (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Δ u (r • (ζ : EuclideanSpace ℝ (Fin n)))) =
      fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ∑ i : Fin n,
        iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n))) ![b i, b i] :=
    funext fun ζ ↦ congrFun
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) _
  rw [heq]
  exact continuous_finset_sum_sphere Finset.univ _ fun i _ ↦
    continuous_iteratedFDeriv_two_sphere hu_cd hr (b i) (b i)

private lemma integrable_fderiv_radial_sphere {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fderiv ℝ u (r • (ζ : EuclideanSpace ℝ (Fin n))) (ζ : EuclideanSpace ℝ (Fin n)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  integrable_continuous_sphere <| isBoundedBilinearMap_apply.continuous.comp
    (((hu_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 1)
      (by norm_num)).continuousOn.comp_continuous
      ((continuous_const (y := r)).smul continuous_subtype_val)
      (smul_sphere_mem_ball hr)).prodMk continuous_subtype_val)

private lemma integrable_iteratedFDeriv_two_radial_sphere {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n)))
          ![(ζ : EuclideanSpace ℝ (Fin n)), (ζ : EuclideanSpace ℝ (Fin n))])
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  refine integrable_continuous_sphere ?_
  have heq : (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      iteratedFDeriv ℝ 2 u (r • (ζ : EuclideanSpace ℝ (Fin n)))
        ![(ζ : EuclideanSpace ℝ (Fin n)), (ζ : EuclideanSpace ℝ (Fin n))]) =
      fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        fderiv ℝ (fderiv ℝ u) (r • (ζ : EuclideanSpace ℝ (Fin n)))
          (ζ : EuclideanSpace ℝ (Fin n)) (ζ : EuclideanSpace ℝ (Fin n)) :=
    funext fun ζ ↦ iteratedFDeriv_two_apply u (r • (ζ : EuclideanSpace ℝ (Fin n))) _
  rw [heq]
  have hfd2 :=
    ((hu_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen
      Metric.isOpen_ball (m := 0) (by norm_num)).continuousOn
  exact isBoundedBilinearMap_apply.continuous.comp
    ((isBoundedBilinearMap_apply.continuous.comp
      ((hfd2.comp_continuous ((continuous_const (y := r)).smul continuous_subtype_val)
        (smul_sphere_mem_ball hr)).prodMk continuous_subtype_val)).prodMk
      continuous_subtype_val)

private lemma radial_laplacian_avg_eq {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Δ u (r • (ζ : EuclideanSpace ℝ (Fin n)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      deriv (deriv (radialAvg u)) r + ((n : ℝ) - 1) / r * deriv (radialAvg u) r := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb_eq : ∀ k : Fin n, b k = EuclideanSpace.single k 1 := fun k ↦ by
    ext m; simp [b, EuclideanSpace.basisFun_apply]
  have hr_ioo : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hsum_all :
      ∑ j : Fin n, ∑ i : Fin n, ∫ ζ : Metric.sphere (0 : E) 1, planeRotTerm u r j i ζ ∂μ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦
      integral_planeRotTerm_eq_zero hu_cd hr0 hr1 j i
  have hc_coord : ∀ k : Fin n, Continuous (fun ζ : Metric.sphere (0 : E) 1 ↦ (ζ : E) k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
  have hint_term : ∀ j i : Fin n, Integrable (planeRotTerm u r j i) μ := fun j i ↦ by
    by_cases hji : j = i
    · have hzero : planeRotTerm u r j i = fun _ ↦ 0 := funext fun ζ ↦ by simp [planeRotTerm, hji]
      rw [hzero]; exact integrable_zero _ _ _
    · have heq : planeRotTerm u r j i = fun ζ : Metric.sphere (0 : E) 1 ↦
          r ^ 2 * ((ζ : E) j ^ 2 *
              iteratedFDeriv ℝ 2 u (r • (ζ : E))
                ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] -
            2 * (ζ : E) j * (ζ : E) i *
              iteratedFDeriv ℝ 2 u (r • (ζ : E))
                ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] +
            (ζ : E) i ^ 2 *
              iteratedFDeriv ℝ 2 u (r • (ζ : E))
                ![EuclideanSpace.single j 1, EuclideanSpace.single j 1]) -
          r * ((ζ : E) j * fderiv ℝ u (r • (ζ : E)) (EuclideanSpace.single j 1) +
            (ζ : E) i * fderiv ℝ u (r • (ζ : E)) (EuclideanSpace.single i 1)) :=
        funext fun ζ ↦ by simp [planeRotTerm, hji]
      rw [heq]
      exact integrable_continuous_sphere <|
        (continuous_const.mul
          ((((hc_coord j).pow 2).mul (continuous_iteratedFDeriv_two_sphere hu_cd hr_ioo _ _)).sub
            (((continuous_const.mul (hc_coord j)).mul (hc_coord i)).mul
              (continuous_iteratedFDeriv_two_sphere hu_cd hr_ioo _ _)) |>.add
            (((hc_coord i).pow 2).mul
              (continuous_iteratedFDeriv_two_sphere hu_cd hr_ioo _ _)))).sub
          (continuous_const.mul (((hc_coord j).mul (continuous_fderiv_sphere hu_cd hr_ioo _)).add
            ((hc_coord i).mul (continuous_fderiv_sphere hu_cd hr_ioo _))))
  have hsum_int :
      ∑ j : Fin n, ∑ i : Fin n, ∫ ζ : Metric.sphere (0 : E) 1, planeRotTerm u r j i ζ ∂μ =
      ∫ ζ : Metric.sphere (0 : E) 1,
        (2 * r ^ 2 *
            (Δ u (r • (ζ : E)) - iteratedFDeriv ℝ 2 u (r • (ζ : E)) ![(ζ : E), (ζ : E)]) -
          2 * ((n : ℝ) - 1) * r * fderiv ℝ u (r • (ζ : E)) (ζ : E)) ∂μ := by
    have hsum_sph : ∀ (s : Finset (Fin n)) (F : Fin n → Metric.sphere (0 : E) 1 → ℝ),
        (∀ a ∈ s, Integrable (F a) μ) →
        (∑ a ∈ s, ∫ ζ : Metric.sphere (0 : E) 1, F a ζ ∂μ =
          ∫ ζ : Metric.sphere (0 : E) 1, ∑ a ∈ s, F a ζ ∂μ) ∧
        Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦ ∑ a ∈ s, F a ζ) μ := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        have hFa := hF a (Finset.mem_insert_self a t)
        have ih' := ih (fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))
        refine ⟨?_, ?_⟩
        · rw [Finset.sum_insert ha, ih'.1, ← MeasureTheory.integral_add hFa ih'.2]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by
            dsimp only; rw [Finset.sum_insert ha])
        · exact (hFa.add ih'.2).congr (Filter.Eventually.of_forall fun ζ ↦ by
            dsimp only [Pi.add_apply]; rw [Finset.sum_insert ha])
    have hinner : ∀ j : Fin n,
        (∑ i : Fin n, ∫ ζ : Metric.sphere (0 : E) 1, planeRotTerm u r j i ζ ∂μ =
          ∫ ζ : Metric.sphere (0 : E) 1, ∑ i : Fin n, planeRotTerm u r j i ζ ∂μ) ∧
        Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦ ∑ i : Fin n, planeRotTerm u r j i ζ) μ :=
      fun j ↦ hsum_sph Finset.univ
        (fun i ζ ↦ planeRotTerm u r j i ζ) fun i _ ↦ hint_term j i
    simp_rw [fun j ↦ (hinner j).1]
    rw [(hsum_sph Finset.univ
      (fun j ζ ↦ ∑ i : Fin n, planeRotTerm u r j i ζ) fun j _ ↦ (hinner j).2).1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    have hζ_norm_sq : ∑ j : Fin n, (ζ : E) j ^ 2 = 1 := by
      have h1 : ‖(ζ : E)‖ ^ 2 = 1 := by
        have hζ1 : ‖(ζ : E)‖ = 1 := by simp
        rw [hζ1, one_pow]
      have h2 := EuclideanSpace.norm_sq_eq (ζ : E)
      simp only [Real.norm_eq_abs, sq_abs] at h2; linarith
    have hζ_decomp : (ζ : E) = ∑ j : Fin n, (ζ : E) j • EuclideanSpace.single j 1 := by
      simpa [b, hb_eq, EuclideanSpace.basisFun_repr] using (b.sum_repr (ζ : E)).symm
    have hlap_ζ : Δ u (r • (ζ : E)) =
        ∑ i : Fin n, iteratedFDeriv ℝ 2 u (r • (ζ : E))
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
      rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) _]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_eq]
    have hD1_ζ : fderiv ℝ u (r • (ζ : E)) (ζ : E) =
        ∑ j : Fin n, (ζ : E) j * fderiv ℝ u (r • (ζ : E)) (EuclideanSpace.single j 1) := by
      conv_lhs => arg 2; rw [hζ_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    have hD2_ζ : iteratedFDeriv ℝ 2 u (r • (ζ : E)) ![(ζ : E), (ζ : E)] =
        ∑ j : Fin n, ∑ i : Fin n,
          (ζ : E) j * (ζ : E) i *
            iteratedFDeriv ℝ 2 u (r • (ζ : E))
              ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] := by
      rw [iteratedFDeriv_two_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hleft : fderiv ℝ (fderiv ℝ u) (r • (ζ : E)) (ζ : E) =
          ∑ j : Fin n, (ζ : E) j •
            fderiv ℝ (fderiv ℝ u) (r • (ζ : E)) (EuclideanSpace.single j 1) := by
        conv_lhs => arg 2; rw [hζ_decomp]
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ ContinuousLinearMap.map_smul _ _ _
      rw [hleft, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, smul_eq_mul]
      conv_lhs => arg 2; arg 2; rw [hζ_decomp]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    let quad : Fin n → Fin n → ℝ := fun j i ↦
      r ^ 2 * ((ζ : E) j ^ 2 *
          iteratedFDeriv ℝ 2 u (r • (ζ : E))
            ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] -
        2 * (ζ : E) j * (ζ : E) i *
          iteratedFDeriv ℝ 2 u (r • (ζ : E))
            ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] +
        (ζ : E) i ^ 2 *
          iteratedFDeriv ℝ 2 u (r • (ζ : E))
            ![EuclideanSpace.single j 1, EuclideanSpace.single j 1])
    let lin : Fin n → Fin n → ℝ := fun j i ↦
      r * ((ζ : E) j * fderiv ℝ u (r • (ζ : E)) (EuclideanSpace.single j 1) +
        (ζ : E) i * fderiv ℝ u (r • (ζ : E)) (EuclideanSpace.single i 1))
    have hrot_eq : ∀ j i : Fin n,
        planeRotTerm u r j i ζ = quad j i - if j = i then 0 else lin j i := by
      intro j i
      by_cases hji : j = i
      · subst hji; simp only [planeRotTerm, ↓reduceIte, sub_zero, quad]; ring
      · simp [planeRotTerm, quad, lin, hji]
    simp_rw [hrot_eq, Finset.sum_sub_distrib]
    have hsum_q : ∑ j : Fin n, ∑ i : Fin n, quad j i =
        2 * r ^ 2 * (Δ u (r • (ζ : E)) -
          iteratedFDeriv ℝ 2 u (r • (ζ : E)) ![(ζ : E), (ζ : E)]) := by
      simp_rw [quad, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hq1 : ∑ j : Fin n, ∑ i : Fin n, (ζ : E) j ^ 2 *
          iteratedFDeriv ℝ 2 u (r • (ζ : E))
            ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = Δ u (r • (ζ : E)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hζ_norm_sq, one_mul, hlap_ζ]
      have hq2 : ∑ j : Fin n, ∑ i : Fin n, 2 * (ζ : E) j * (ζ : E) i *
          iteratedFDeriv ℝ 2 u (r • (ζ : E))
            ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] =
          2 * iteratedFDeriv ℝ 2 u (r • (ζ : E)) ![(ζ : E), (ζ : E)] := by
        rw [hD2_ζ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hq3 : ∑ j : Fin n, ∑ i : Fin n, (ζ : E) i ^ 2 *
          iteratedFDeriv ℝ 2 u (r • (ζ : E))
            ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] = Δ u (r • (ζ : E)) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hζ_norm_sq, one_mul, hlap_ζ]
      rw [hq1, hq2, hq3]; ring
    have hsum_l : ∑ j : Fin n, ∑ i : Fin n, (if j = i then 0 else lin j i) =
        2 * ((n : ℝ) - 1) * r * fderiv ℝ u (r • (ζ : E)) (ζ : E) := by
      have hrewrite : ∀ j : Fin n,
          ∑ i : Fin n, (if j = i then 0 else lin j i) = (∑ i : Fin n, lin j i) - lin j j := by
        intro j
        have hsum_split : (∑ i : Fin n, if j = i then 0 else lin j i) +
            (∑ i : Fin n, if j = i then lin j i else 0) = ∑ i : Fin n, lin j i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        have hkr : ∑ i : Fin n, (if j = i then lin j i else 0) = lin j j := by simp
        linarith
      simp_rw [hrewrite, Finset.sum_sub_distrib]
      have hl1 : ∑ j : Fin n, ∑ i : Fin n, lin j i =
          2 * (n : ℝ) * r * fderiv ℝ u (r • (ζ : E)) (ζ : E) := by
        simp_rw [lin, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        rw [hD1_ζ]; ring
      have hl2 : ∑ j : Fin n, lin j j = 2 * r * fderiv ℝ u (r • (ζ : E)) (ζ : E) := by
        simp_rw [lin, ← Finset.mul_sum]
        have heq : ∑ j : Fin n,
            ((ζ : E) j * fderiv ℝ u (r • (ζ : E)) (EuclideanSpace.single j 1) +
              (ζ : E) j * fderiv ℝ u (r • (ζ : E)) (EuclideanSpace.single j 1)) =
            2 * fderiv ℝ u (r • (ζ : E)) (ζ : E) := by
          rw [hD1_ζ, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq]; ring
      rw [hl1, hl2]; ring
    rw [hsum_q, hsum_l]
  rw [hsum_all] at hsum_int
  have hint_lap := integrable_laplacian_sphere hu_cd hr_ioo
  have hint_d2 := integrable_iteratedFDeriv_two_radial_sphere hu_cd hr_ioo
  have hint_d1 := integrable_fderiv_radial_sphere hu_cd hr_ioo
  have hlin_int := MeasureTheory.integral_sub
    ((hint_lap.sub hint_d2).const_mul (2 * r ^ 2))
    (hint_d1.const_mul (2 * ((n : ℝ) - 1) * r))
  simp only [Pi.sub_apply] at hlin_int
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hlin_int
  have hdiff_int := MeasureTheory.integral_sub hint_lap hint_d2
  rw [hdiff_int] at hlin_int
  have hlin :
      2 * r ^ 2 * ((∫ ζ : Metric.sphere (0 : E) 1, Δ u (r • (ζ : E)) ∂μ) -
          ∫ ζ : Metric.sphere (0 : E) 1,
            iteratedFDeriv ℝ 2 u (r • (ζ : E)) ![(ζ : E), (ζ : E)] ∂μ) -
        2 * ((n : ℝ) - 1) * r * ∫ ζ : Metric.sphere (0 : E) 1,
          fderiv ℝ u (r • (ζ : E)) (ζ : E) ∂μ = 0 :=
    hlin_int.symm.trans hsum_int.symm
  rw [← second_deriv_radialAvg hu_cd hr_ioo, ← deriv_radialAvg hu_cd hr_ioo] at hlin
  apply mul_left_cancel₀ (by positivity : 2 * r ^ 2 ≠ 0)
  have hdiv : 2 * r ^ 2 * (((n : ℝ) - 1) / r * deriv (radialAvg u) r) =
      2 * ((n : ℝ) - 1) * r * deriv (radialAvg u) r := by field_simp [hr0.ne']
  linarith

private lemma second_deriv_nonneg_of_isLocalMin {φ : ℝ → ℝ}
    (hφ_min : IsLocalMin φ 0) (hφ_cd : ContDiffAt ℝ 2 φ 0) :
    0 ≤ deriv (deriv φ) 0 := by
  have hφ_d1 : deriv φ 0 = 0 := hφ_min.deriv_eq_zero
  by_contra hlt; push Not at hlt
  obtain ⟨U₁, hU₁_nhds, hφ_on_U₁⟩ := hφ_cd.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hU₁_nhds
  have hφ_on : ContDiffOn ℝ 2 φ (Metric.ball 0 r₁) := hφ_on_U₁.mono hr₁_ball
  have hd2_cont : ContinuousAt (deriv (deriv φ)) 0 := by
    have hfd1 : ContDiffAt ℝ 1 (deriv φ) 0 := by
      simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
        (ContinuousLinearMap.contDiff (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).comp_contDiffAt
          0 (hφ_cd.fderiv_right (m := 1) (by norm_num))
    have hfd2 : ContDiffAt ℝ 0 (deriv (deriv φ)) 0 := by
      simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
        (ContinuousLinearMap.contDiff (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).comp_contDiffAt
          0 (hfd1.fderiv_right (m := 0) (by norm_num))
    exact hfd2.continuousAt
  obtain ⟨r₂, hr₂, hd2_neg⟩ :=
    Metric.tendsto_nhds_nhds.mp hd2_cont.tendsto (-deriv (deriv φ) 0) (neg_pos.mpr hlt)
  obtain ⟨r₃, hr₃, hmin_ball⟩ := Metric.eventually_nhds_iff.mp hφ_min
  set δ : ℝ := min (min r₁ r₂) r₃
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) hr₃
  have hsub_r1 : ∀ t ∈ Set.Icc (0 : ℝ) (δ / 2), t ∈ Metric.ball (0 : ℝ) r₁ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have : δ / 2 < r₁ :=
      lt_of_lt_of_le (half_lt_self hδ) ((min_le_left _ _).trans (min_le_left _ _))
    linarith [ht.2]
  have hφ_diff : DifferentiableOn ℝ φ (Set.Icc 0 (δ / 2)) := fun t ht ↦
    ((hφ_on.differentiableOn two_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds
      (hsub_r1 t ht))).differentiableWithinAt
  have hd1_diff : DifferentiableOn ℝ (deriv φ) (Set.Icc 0 (δ / 2)) := fun t ht ↦ by
    have h1 := ((hφ_on.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds (hsub_r1 t ht))
    simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t h1).differentiableWithinAt
  have hd1_neg : ∀ t ∈ Set.Ioc (0 : ℝ) (δ / 2), deriv φ t < 0 := by
    intro t ht
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (deriv φ) ht.1
      (hd1_diff.continuousOn.mono (Set.Icc_subset_Icc_right ht.2))
      (hd1_diff.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))
    have hd2c := hd2_neg (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      have : δ / 2 < r₂ :=
        lt_of_lt_of_le (half_lt_self hδ) ((min_le_left _ _).trans (min_le_right _ _))
      linarith [hc_mem.2, ht.2])
    rw [Real.dist_eq, abs_lt] at hd2c
    have hd2c_lt : deriv (deriv φ) c < 0 := by linarith [hd2c.2]
    rw [hc_eq, hφ_d1, sub_zero, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hd2c_lt
    exact hd2c_lt
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_deriv_eq_slope φ (half_pos hδ)
    hφ_diff.continuousOn (hφ_diff.mono Set.Ioo_subset_Icc_self)
  have hdc₁ := hd1_neg c₁ ⟨hc₁_mem.1, hc₁_mem.2.le⟩
  rw [hc₁_eq, sub_zero, div_lt_iff₀ (half_pos hδ), zero_mul] at hdc₁
  have hmin_at := hmin_ball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact lt_of_lt_of_le (half_lt_self hδ) (min_le_right _ _))
  linarith

private lemma nonneg_on_closedBall_of_isInvHarmonicDirichletSol_one {n : ℕ} (hn : 2 ≤ n)
    {ϑ : ℝ} (hϑ : ϑ ≤ -(1 / 2 : ℝ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsInvHarmonicDirichletSol ϑ (fun _ ↦ 1) u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 1) :
    0 ≤ u x := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨x₀, hx₀_cb, hx₀_min⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hu.continuousOn
  suffices hmin_nonneg : 0 ≤ u x₀ from hmin_nonneg.trans (isMinOn_iff.mp hx₀_min x hx)
  have hx₀_norm : ‖x₀‖ ≤ 1 := by simpa using hx₀_cb
  rcases eq_or_lt_of_le hx₀_norm with hx₀_eq | hx₀_lt
  · rw [hu.eq_on_sphere ⟨x₀, by simpa using hx₀_eq⟩]; exact zero_le_one
  · have hx₀_ball : x₀ ∈ Metric.ball (0 : E) 1 := by simpa using hx₀_lt
    have hloc_min : IsLocalMin u x₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx₀_ball) fun y hy ↦
        hx₀_min (Metric.ball_subset_closedBall hy)
    have hfd_zero : fderiv ℝ u x₀ = 0 := hloc_min.fderiv_eq_zero
    have hu_at : ContDiffAt ℝ 2 u x₀ :=
      hu.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds hx₀_ball)
    have hlap_nonneg : 0 ≤ Δ u x₀ := by
      rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x₀]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      let γ : ℝ → E := fun t ↦ x₀ + t • b i
      let φ : ℝ → ℝ := u ∘ γ
      have hγ0 : γ 0 = x₀ := by simp [γ]
      have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
      have hφ_min : IsLocalMin φ 0 :=
        IsLocalMin.comp_continuous (by rwa [hγ0]) hγ_cd.continuous.continuousAt
      have hu_at_γ : ContDiffAt ℝ 2 u (γ 0) := by rwa [hγ0]
      have hφ_cd : ContDiffAt ℝ 2 φ 0 := hu_at_γ.comp 0 hγ_cd.contDiffAt
      have hφ_d2_eq : deriv (deriv φ) 0 = iteratedFDeriv ℝ 2 u x₀ ![b i, b i] := by
        have hline : ∀ t : ℝ, HasDerivAt γ (b i) t := fun t ↦ by
          simpa [γ] using ((hasDerivAt_id t).smul_const (b i)).const_add x₀
        have hd1 : deriv φ =ᶠ[𝓝 0] fun t ↦ fderiv ℝ u (γ t) (b i) := by
          have hev_u : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (γ t) :=
            hγ_cd.continuous.continuousAt.eventually
              ((hu_at_γ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
          filter_upwards [hev_u] with t ht
          exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
        rw [hd1.deriv_eq]
        have hu_fd : DifferentiableAt ℝ (fderiv ℝ u) (γ 0) :=
          (hu_at_γ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have hclm :=
          (hu_fd.hasFDerivAt.comp_hasDerivAt 0 (hline 0)).clm_apply (hasDerivAt_const 0 (b i))
        simp only [ContinuousLinearMap.map_zero, add_zero] at hclm
        have hcomp_eq : (fun t : ℝ ↦ fderiv ℝ u (γ t) (b i)) =
            fun y : ℝ ↦ ((fderiv ℝ u ∘ γ) y) (b i) := rfl
        rw [hcomp_eq, hclm.deriv, hγ0, iteratedFDeriv_two_apply]; rfl
      rw [← hφ_d2_eq]
      exact second_deriv_nonneg_of_isLocalMin hφ_min hφ_cd
    have hpde := hu.invLaplacian_eq_zero hx₀_ball
    rw [invLaplacian_eq_laplacian ϑ u hx₀_ball, hfd_zero, zero_apply,
      mul_zero, add_zero, mul_eq_zero] at hpde
    have hinner := hpde.resolve_left (one_sub_norm_sq_pos_ball hx₀_ball).ne'
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcoef_neg : ϑ * ((n : ℝ) / 2 - 1 - ϑ) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hdiff_nonneg : 0 ≤ ((1 - ‖x₀‖ ^ 2) / 4) * Δ u x₀ :=
      mul_nonneg (div_nonneg (one_sub_norm_sq_pos_ball hx₀_ball).le (by norm_num)) hlap_nonneg
    nlinarith

/-- **Non-existence for `ϑ ≤ -1/2`**: when `2 ≤ n` and `ϑ ≤ -1/2`, there is no classical solution
to the `Δ_ϑ`-Dirichlet problem with constant boundary datum `1`. -/
theorem not_exists_isInvHarmonicDirichletSol_one_of_le_neg_half {n : ℕ} (hn : 2 ≤ n)
    {ϑ : ℝ} (hϑ : ϑ ≤ -(1 / 2 : ℝ)) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsInvHarmonicDirichletSol ϑ (fun _ ↦ 1) u := by
  rintro ⟨u, hu⟩
  let E := EuclideanSpace ℝ (Fin n)
  set μ := TauCeti.Probability.uniformSphereMeasure E
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have : Nontrivial E := inferInstance
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let g : ℝ → ℝ := radialAvg u
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo (-1 : ℝ) 1) := contDiffOn_radialAvg hu.contDiffOn
  have hmem_cb : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ ζ : Metric.sphere (0 : E) 1,
      r • (ζ : E) ∈ Metric.closedBall 0 1 := fun hr0 hr1 ζ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    have hζ1 : ‖(ζ : E)‖ = 1 := by simp
    rw [hζ1, mul_one]; exact hr1
  have hg_cont_Icc : ContinuousOn g (Set.Icc 0 1) := by
    have hcomp : ContinuousOn (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ u (p.1 • (p.2 : E)))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      hu.continuousOn.comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn
        fun p hp ↦ hmem_cb hp.1.1 hp.1.2 p.2
    obtain ⟨Cu, hCu⟩ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).exists_bound_of_continuousOn
        hcomp
    refine continuousOn_of_dominated (bound := fun _ ↦ max Cu 0)
      (fun t ht ↦ (hcomp.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ ↦ ⟨ht, trivial⟩)).aestronglyMeasurable)
      (fun t ht ↦ Filter.Eventually.of_forall fun ζ ↦
        (hCu (t, ζ) ⟨ht, trivial⟩).trans (le_max_left _ _))
      (integrable_const _) (Filter.Eventually.of_forall fun _ ↦
        hcomp.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht ↦ ⟨ht, trivial⟩))
  have hg_one : g 1 = 1 := by
    have h1 : ∀ ζ : Metric.sphere (0 : E) 1, u ((1 : ℝ) • (ζ : E)) = 1 := fun ζ ↦ by
      rw [one_smul]; exact hu.eq_on_sphere ζ
    dsimp only [g, radialAvg]; simp_rw [h1]
    simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hg_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g r := fun r hr ↦
    MeasureTheory.integral_nonneg fun ζ ↦
      nonneg_on_closedBall_of_isInvHarmonicDirichletSol_one hn hϑ hu (hmem_cb hr.1 hr.2 ζ)
  have hg_ode : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - r ^ 2) / 4) * (deriv (deriv g) r + ((n : ℝ) - 1) / r * deriv g r) +
        ϑ * r * deriv g r + ϑ * ((n : ℝ) / 2 - 1 - ϑ) * g r = 0 := by
    intro r hr
    have hr_ioo : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hmem := smul_sphere_mem_ball (n := n) hr_ioo
    have hpt : ∀ ζ : Metric.sphere (0 : E) 1,
        ((1 - r ^ 2) / 4) * Δ u (r • (ζ : E)) +
          ϑ * r * fderiv ℝ u (r • (ζ : E)) (ζ : E) +
          ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u (r • (ζ : E)) = 0 := by
      intro ζ
      have hpde := hu.invLaplacian_eq_zero (hmem ζ)
      rw [invLaplacian_eq_laplacian ϑ u (hmem ζ), mul_eq_zero] at hpde
      have hnorm_r : ‖r • (ζ : E)‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
        have hζ1 : ‖(ζ : E)‖ = 1 := by simp
        rw [hζ1, mul_one]
      have hinner := hpde.resolve_left (one_sub_norm_sq_pos_ball (hmem ζ)).ne'
      rw [hnorm_r, ContinuousLinearMap.map_smul, smul_eq_mul] at hinner
      linarith
    have hint_lap := integrable_laplacian_sphere hu.contDiffOn hr_ioo
    have hint_d1 := integrable_fderiv_radial_sphere hu.contDiffOn hr_ioo
    have hint_u : Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦ u (r • (ζ : E))) μ :=
      integrable_continuous_sphere <| hu.contDiffOn.continuousOn.comp_continuous
        ((continuous_const (y := r)).smul continuous_subtype_val) hmem
    have hint_zero : ∫ ζ : Metric.sphere (0 : E) 1,
        (((1 - r ^ 2) / 4) * Δ u (r • (ζ : E)) +
          ϑ * r * fderiv ℝ u (r • (ζ : E)) (ζ : E) +
          ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u (r • (ζ : E))) ∂μ = 0 := by simp [hpt]
    have h12 := MeasureTheory.integral_add (hint_lap.const_mul ((1 - r ^ 2) / 4))
      (hint_d1.const_mul (ϑ * r))
    have h12_int : Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦
        ((1 - r ^ 2) / 4) * Δ u (r • (ζ : E)) +
          ϑ * r * fderiv ℝ u (r • (ζ : E)) (ζ : E)) μ :=
      (hint_lap.const_mul ((1 - r ^ 2) / 4)).add (hint_d1.const_mul (ϑ * r))
    have h123 := MeasureTheory.integral_add h12_int
      (hint_u.const_mul (ϑ * ((n : ℝ) / 2 - 1 - ϑ)))
    rw [h12] at h123
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      radial_laplacian_avg_eq hu.contDiffOn hr.1 hr.2,
      ← deriv_radialAvg hu.contDiffOn hr_ioo] at h123
    exact h123.symm.trans hint_zero
  set c₀ : ℝ := -4 * ϑ * ((n : ℝ) / 2 - 1 - ϑ)
  have hc₀_pos : 0 < c₀ :=
    mul_pos (by linarith : 0 < -4 * ϑ) (by linarith : 0 < (n : ℝ) / 2 - 1 - ϑ)
  let w : ℝ → ℝ := fun r ↦ r ^ ((n : ℝ) - 1) * (1 - r ^ 2) ^ (-2 * ϑ) * deriv g r
  have hw_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt w (c₀ * r ^ ((n : ℝ) - 1) * (1 - r ^ 2) ^ (-2 * ϑ - 1) * g r) r := by
    intro r hr
    have hr_ioo : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hd_r : HasDerivAt (fun t : ℝ ↦ t ^ ((n : ℝ) - 1))
        (((n : ℝ) - 1) * r ^ ((n : ℝ) - 1 - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')
    have hd_1r : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (-2 * ϑ))
        ((-2 * ϑ * (1 - r ^ 2) ^ (-2 * ϑ - 1)) * (-2 * r)) r := by
      have hbase : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t ^ 2) (-2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact (Real.hasDerivAt_rpow_const (Or.inl h1r.ne')).comp r hbase
    have hd_dg : HasDerivAt (deriv g) (deriv (deriv g) r) r := by
      have hdg_cd : ContDiffOn ℝ 1 (deriv g) (Set.Ioo (-1 : ℝ) 1) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
          (hg_cd.fderiv_of_isOpen isOpen_Ioo (m := 1) (by norm_num))
      exact ((hdg_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds hr_ioo)).hasDerivAt
    refine ((hd_r.mul hd_1r).mul hd_dg).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    have hr_pow : r * r ^ ((n : ℝ) - 1 - 1) = r ^ ((n : ℝ) - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hr.1.ne']; congr 1; ring
    have h1r_pow : (1 - r ^ 2) * (1 - r ^ 2) ^ (-2 * ϑ - 1) = (1 - r ^ 2) ^ (-2 * ϑ) := by
      rw [mul_comm, ← Real.rpow_add_one h1r.ne']; congr 1; ring
    have hode := hg_ode r hr
    dsimp only [c₀]
    have hode' : (1 - r ^ 2) * deriv (deriv g) r +
        ((n : ℝ) - 1) * (1 - r ^ 2) / r * deriv g r + 4 * ϑ * r * deriv g r =
        -4 * ϑ * ((n : ℝ) / 2 - 1 - ϑ) * g r := by
      have hdiv_r : ((n : ℝ) - 1) * (1 - r ^ 2) / r * deriv g r =
          (1 - r ^ 2) * (((n : ℝ) - 1) / r * deriv g r) := by field_simp [hr.1.ne']
      linarith [hode, hdiv_r]
    calc (((n : ℝ) - 1) * r ^ ((n : ℝ) - 1 - 1) * (1 - r ^ 2) ^ (-2 * ϑ) +
            r ^ ((n : ℝ) - 1) * (-2 * ϑ * (1 - r ^ 2) ^ (-2 * ϑ - 1) * (-2 * r))) * deriv g r +
          r ^ ((n : ℝ) - 1) * (1 - r ^ 2) ^ (-2 * ϑ) * deriv (deriv g) r
        = (((n : ℝ) - 1) * r ^ ((n : ℝ) - 1 - 1) * ((1 - r ^ 2) * (1 - r ^ 2) ^ (-2 * ϑ - 1)) +
            r ^ ((n : ℝ) - 1) * (-2 * ϑ * (1 - r ^ 2) ^ (-2 * ϑ - 1) * (-2 * r))) * deriv g r +
          r ^ ((n : ℝ) - 1) * ((1 - r ^ 2) * (1 - r ^ 2) ^ (-2 * ϑ - 1)) * deriv (deriv g) r := by
          rw [h1r_pow]
      _ = (1 - r ^ 2) ^ (-2 * ϑ - 1) * r ^ ((n : ℝ) - 1) *
            ((1 - r ^ 2) * deriv (deriv g) r + ((n : ℝ) - 1) * (1 - r ^ 2) / r * deriv g r +
              4 * ϑ * r * deriv g r) := by
          have : r * r ^ ((n : ℝ) - 1 - 1) = r ^ ((n : ℝ) - 1) := hr_pow
          field_simp [hr.1.ne']; linear_combination ((n : ℝ) - 1) * (1 - r ^ 2) * deriv g r * this
      _ = -4 * ϑ * ((n : ℝ) / 2 - 1 - ϑ) * r ^ ((n : ℝ) - 1) *
            (1 - r ^ 2) ^ (-2 * ϑ - 1) * g r := by rw [hode']; ring
  have hw_mono : MonotoneOn w (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (0 : ℝ) 1)
      (fun r hr ↦ (hw_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hw_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    have hr' := interior_subset hr
    rw [(hw_deriv r hr').deriv]
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr'.1, hr'.2]
    exact mul_nonneg (mul_nonneg (mul_nonneg hc₀_pos.le (Real.rpow_nonneg hr'.1.le _))
      (Real.rpow_nonneg h1r.le _)) (hg_nonneg r ⟨hr'.1.le, hr'.2.le⟩)
  have hw_zero : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ ((n : ℝ) - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hp : 0 < (n : ℝ) - 1 := by linarith
      simpa [Real.zero_rpow hp.ne'] using
        (Real.continuousAt_rpow_const (0 : ℝ) ((n : ℝ) - 1) (Or.inr hp.le)).tendsto.mono_left
          nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) ^ (-2 * ϑ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun r : ℝ ↦ ((1 : ℝ) - r ^ 2) ^ (-2 * ϑ)) 0 :=
        ContinuousAt.comp (g := fun y : ℝ ↦ y ^ (-2 * ϑ)) (f := fun r : ℝ ↦ (1 : ℝ) - r ^ 2)
          (Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num)))
          ((continuous_const (y := (1 : ℝ))).sub (continuous_pow 2)).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (deriv g) (𝓝[>] 0) (𝓝 (deriv g 0)) :=
      (((hg_cd.fderiv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds ⟨by norm_num, zero_lt_one⟩)).clm_apply
        continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    simpa [w] using (h1.mul h2).mul h3
  have hw_nonneg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w r := by
    intro r hr; by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hw_zero (-w r / 2) (by linarith)
    set r' : ℝ := min (r / 2) (δ / 2)
    have hr'_pos : 0 < r' := lt_min (half_pos hr.1) (half_pos hδ)
    have hr'_lt_r : r' < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr.1)
    have hwr' := hδ_spec hr'_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr'_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
    rw [Real.dist_0_eq_abs, abs_lt] at hwr'
    linarith [hw_mono ⟨hr'_pos, hr'_lt_r.trans hr.2⟩ hr hr'_lt_r.le, hwr'.1]
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hg_cont_Icc 1 ⟨zero_le_one, le_rfl⟩) (1 / 2) (by norm_num)
  set r₀ : ℝ := max (1 / 2) (1 - δ₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀_lt1 : r₀ < 1 := max_lt (by norm_num) (by linarith [half_pos hδ₁])
  have hg_ge_half : ∀ r ∈ Set.Ico r₀ 1, 1 / 2 ≤ g r := by
    intro r hr
    have hclose := hδ₁_spec ⟨hr₀_pos.le.trans hr.1, hr.2.le⟩ (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
      have : 1 - δ₁ / 2 ≤ r₀ := le_max_right _ _; linarith [hr.1, half_pos hδ₁])
    rw [hg_one, Real.dist_eq, abs_lt] at hclose; linarith [hclose.1]
  set r₁ : ℝ := (r₀ + 1) / 2
  have hr₁_gt_r₀ : r₀ < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt1 : r₁ < 1 := by dsimp only [r₁]; linarith
  have hwr₁_pos : 0 < w r₁ := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope w hr₁_gt_r₀
      (fun r hr ↦ (hw_deriv r ⟨lt_of_lt_of_le hr₀_pos hr.1,
        lt_of_le_of_lt hr.2 hr₁_lt1⟩).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hw_deriv r ⟨lt_trans hr₀_pos hr.1,
        lt_trans hr.2 hr₁_lt1⟩).differentiableAt.differentiableWithinAt)
    have hc_ioo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hr₀_pos hc_mem.1, lt_trans hc_mem.2 hr₁_lt1⟩
    have hdc_pos : 0 < deriv w c := by
      rw [(hw_deriv c hc_ioo).deriv]
      have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc_ioo.1, hc_ioo.2]
      have hgc : 0 < g c :=
        lt_of_lt_of_le (by norm_num) (hg_ge_half c ⟨hc_mem.1.le, lt_trans hc_mem.2 hr₁_lt1⟩)
      exact mul_pos (mul_pos (mul_pos hc₀_pos (Real.rpow_pos_of_pos hc_ioo.1 _))
        (Real.rpow_pos_of_pos h1c _)) hgc
    rw [hc_eq, div_pos_iff_of_pos_right (sub_pos.mpr hr₁_gt_r₀), sub_pos] at hdc_pos
    exact lt_of_le_of_lt (hw_nonneg r₀ ⟨hr₀_pos, hr₀_lt1⟩) hdc_pos
  set C₁ : ℝ := w r₁ * (2 : ℝ) ^ (2 * ϑ)
  have hC₁_pos : 0 < C₁ := mul_pos hwr₁_pos (Real.rpow_pos_of_pos two_pos _)
  have hdg_ge : ∀ r ∈ Set.Ico r₁ 1, C₁ * (1 - r)⁻¹ ≤ deriv g r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (lt_trans hr₀_pos hr₁_gt_r₀) hr.1
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr.2⟩
    have hwr_ge : w r₁ ≤ w r := hw_mono ⟨lt_trans hr₀_pos hr₁_gt_r₀, hr₁_lt1⟩ hr_ioo hr.1
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hdg_eq : deriv g r = w r * r ^ (-((n : ℝ) - 1)) * (1 - r ^ 2) ^ (2 * ϑ) := by
      have hr_inv : r ^ ((n : ℝ) - 1) * r ^ (-((n : ℝ) - 1)) = 1 := by
        rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
      have h1r_inv : (1 - r ^ 2) ^ (-2 * ϑ) * (1 - r ^ 2) ^ (2 * ϑ) = 1 := by
        rw [← Real.rpow_add h1r2_pos, show -2 * ϑ + 2 * ϑ = 0 by ring, Real.rpow_zero]
      calc deriv g r = deriv g r * 1 * 1 := by ring
        _ = deriv g r * (r ^ ((n : ℝ) - 1) * r ^ (-((n : ℝ) - 1))) *
              ((1 - r ^ 2) ^ (-2 * ϑ) * (1 - r ^ 2) ^ (2 * ϑ)) := by rw [hr_inv, h1r_inv]
        _ = w r * r ^ (-((n : ℝ) - 1)) * (1 - r ^ 2) ^ (2 * ϑ) := by dsimp only [w]; ring
    have hr_pow_ge : 1 ≤ r ^ (-((n : ℝ) - 1)) := by
      rw [Real.rpow_neg hr_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hr_pos _)]
      exact Real.rpow_le_one hr_pos.le hr.2.le (by linarith)
    have h1r2_pow_ge : (2 : ℝ) ^ (2 * ϑ) * (1 - r)⁻¹ ≤ (1 - r ^ 2) ^ (2 * ϑ) := by
      have h1 : (2 * (1 - r)) ^ (2 * ϑ) ≤ (1 - r ^ 2) ^ (2 * ϑ) :=
        Real.rpow_le_rpow_of_nonpos h1r2_pos (by nlinarith [hr.1, hr.2]) (by linarith)
      have h2 : (1 - r)⁻¹ ≤ (1 - r) ^ (2 * ϑ) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge h1r_pos (by linarith) (by linarith)
      rw [Real.mul_rpow two_pos.le h1r_pos.le] at h1
      exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg two_pos.le _)).trans h1
    rw [hdg_eq]
    calc C₁ * (1 - r)⁻¹ = w r₁ * 1 * ((2 : ℝ) ^ (2 * ϑ) * (1 - r)⁻¹) := by dsimp only [C₁]; ring
      _ ≤ w r * r ^ (-((n : ℝ) - 1)) * (1 - r ^ 2) ^ (2 * ϑ) :=
        mul_le_mul (mul_le_mul hwr_ge hr_pow_ge zero_le_one (hw_nonneg r hr_ioo))
          h1r2_pow_ge (by positivity) (mul_nonneg (hw_nonneg r hr_ioo)
            (Real.rpow_nonneg hr_pos.le _))
  let L : ℝ → ℝ := fun r ↦ g r₁ - C₁ * Real.log (1 - r) + C₁ * Real.log (1 - r₁)
  have hL_deriv : ∀ r ∈ Set.Ioo r₁ 1, HasDerivAt L (C₁ * (1 - r)⁻¹) r := by
    intro r hr
    have hlog := (Real.hasDerivAt_log (sub_pos.mpr hr.2).ne').comp r
      (by simpa using (hasDerivAt_id r).const_sub (1 : ℝ))
    exact (((hasDerivAt_const r (g r₁)).sub (hlog.const_mul C₁)).add_const
      (C₁ * Real.log (1 - r₁))).congr_deriv (by ring)
  have hg_diff_Ico : ∀ r ∈ Set.Ico r₁ 1, DifferentiableAt ℝ g r := fun r hr ↦
    (hg_cd.differentiableOn two_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hr₀_pos, hr₁_gt_r₀, hr.1], hr.2⟩)
  have hdiff_mono : MonotoneOn (fun r : ℝ ↦ g r - L r) (Set.Ico r₁ 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico r₁ 1)
      (fun r hr ↦ ((hg_diff_Ico r hr).continuousAt.sub
        ((continuousAt_const.sub (continuousAt_const.mul
          ((Real.continuousAt_log (sub_pos.mpr hr.2).ne').comp
            (continuous_const.sub continuous_id).continuousAt))).add
          continuousAt_const)).continuousWithinAt)
      (fun r hr ↦ by
        rw [interior_Ico] at hr
        exact ((hg_diff_Ico r ⟨hr.1.le, hr.2⟩).sub
          (hL_deriv r hr).differentiableAt).differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ico] at hr
        have hsub_d := (hg_diff_Ico r ⟨hr.1.le, hr.2⟩).hasDerivAt.sub (hL_deriv r hr)
        change 0 ≤ deriv (g - L) r; rw [hsub_d.deriv]; linarith [hdg_ge r ⟨hr.1.le, hr.2⟩])
  have hL_le_g : ∀ r ∈ Set.Ico r₁ 1, L r ≤ g r := fun r hr ↦ by
    have h0 := hdiff_mono ⟨le_rfl, hr₁_lt1⟩ hr hr.1; dsimp only [L] at h0 ⊢; linarith
  have hL_atTop : Tendsto L (𝓝[<] 1) atTop := by
    have h1r_gt : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hc : ContinuousAt (fun r : ℝ ↦ (1 : ℝ) - r) 1 :=
          (continuous_const.sub continuous_id).continuousAt
        simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr⟩
    have hshift_top :=
      ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1r_gt)).const_mul_atTop
        hC₁_pos).atTop_add (tendsto_const_nhds (x := g r₁ + C₁ * Real.log (1 - r₁)))
    refine hshift_top.congr fun r ↦ ?_; dsimp only [L, Function.comp_def]; ring
  have hg_nhds : Tendsto g (𝓝[<] 1) (𝓝 1) := by
    have hsub_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] 1 := nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact ⟨hr.1.le, hr.2.le⟩)
    convert (hg_cont_Icc 1 ⟨zero_le_one, le_rfl⟩).mono_left hsub_nhds using 2; exact hg_one.symm
  obtain ⟨r, _, hr2, _⟩ :=
    (Filter.Eventually.and (hL_atTop.eventually (eventually_gt_atTop (2 : ℝ)))
      (Filter.Eventually.and (Ico_mem_nhdsLT hr₁_lt1)
        (hg_nhds.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))))).exists
  linarith [hL_le_g r hr2]

/-- **Sharp solvability threshold**: for `2 ≤ n`, the Dirichlet problem `Δ_ϑ u = 0` in `𝔹ⁿ`,
`u = φ` on `𝕊ⁿ⁻¹` is solvable for all continuous boundary data `φ : Metric.sphere 0 1 → ℝ` if and
only if `ϑ > -1/2`. -/
theorem exists_isInvHarmonicDirichletSol_iff {n : ℕ} (hn : 2 ≤ n) (ϑ : ℝ) :
    (∀ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ, Continuous φ →
      ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, IsInvHarmonicDirichletSol ϑ φ u) ↔
    -(1 / 2 : ℝ) < ϑ := by
  constructor
  · intro hall
    by_contra hle
    push Not at hle
    exact not_exists_isInvHarmonicDirichletSol_one_of_le_neg_half hn hle (hall _ continuous_const)
  · intro hϑ φ hφ
    exact ⟨invPoissonExtension ϑ φ, isInvHarmonicDirichletSol_invPoissonExtension hn hϑ hφ⟩

end Papers.arxiv_2304_07760
