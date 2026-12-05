module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Dennis Xavier, "Towards a dual
   formulation of quantum gravity via metric-curvature bijections", arXiv:2309.09391 (v1),
   https://arxiv.org/abs/2309.09391v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09391.ConnectionVielbein
public import Papers.arxiv_2309_09391.VielbeinMetricODE
import PaperLib.Dynamics.Flow.IsochronousAveraging.Volterra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bijection Between Radial Vielbeins and Normal-Coordinate Metrics

Formalizes Section 7 (`\label{cl3}`, Theorem 3 `\label{th3}`) of `arXiv:2309.09391v1`,
establishing the bijection between `C^∞` invertible vielbeins satisfying the radial gauge
conditions `\eqref{one}`–`\eqref{three}` and `C^∞` positive-definite Riemannian metrics in
normal coordinates `\eqref{nc}` on any star-convex open neighborhood `U ∋ 0`.

## Main declarations

* `Papers.arxiv_2309_09391.IsNormalCoordMetric`: the normal-coordinate metric gauge condition
  `g(x) ≻ 0` and `x^μ g_{μν}(x) = x^ν` (`\eqref{nc}`).
* `Papers.arxiv_2309_09391.normalCoordMetric_zero_eq_one`: `g(0) = I` from `\eqref{nc}`.
* `Papers.arxiv_2309_09391.smoothMatrixOn_metricFromVielbein` and
  `Papers.arxiv_2309_09391.isNormalCoordMetric_metricFromVielbein`: regularity and `\eqref{nc}`
  for the induced metric `g_{μν} = e^a_μ e^a_ν` (`\eqref{me}`).
* `Papers.arxiv_2309_09391.vielbein_ray_ode_of_isRadialVielbeinThree`: derivation of the
  radial vielbein ODE `\eqref{egc}` from `\eqref{me}` and `\eqref{three}`.
* `Papers.arxiv_2309_09391.isRadialVielbeinOne_vielbeinFromMetric`,
  `Papers.arxiv_2309_09391.isRadialVielbeinTwo_vielbeinFromMetric`, and
  `Papers.arxiv_2309_09391.isRadialVielbeinThree_vielbeinFromMetric`: radial gauge conditions
  `\eqref{one}`–`\eqref{three}` for `vielbeinFromMetric g`.
* `Papers.arxiv_2309_09391.vielbeinFromMetric_metricFromVielbein`: left inverse identity
  `e(g(e)) = e`.
* `Papers.arxiv_2309_09391.vielbeinMetricEquiv`: Theorem 3 bijection on `U`.

## Source correspondence

* `main.tex` (`arXiv:2309.09391v1`), Section 7 (`\label{cl3}`,
  Theorem 3 `\label{th3}`, eqs. `\eqref{me}`, `\eqref{egc}`, `\eqref{nc}`, `\eqref{tx}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_09391

open ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped ContDiff Matrix Topology unitInterval

section NormalCoordMetric

/-- Normal-coordinate gauge condition `\eqref{nc}` (`g(x) ≻ 0` and `x^μ g_{μν}(x) = x^ν`). -/
def IsNormalCoordMetric {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ) (U : Set (E d)) : Prop :=
  (∀ x ∈ U, (g x).PosDef) ∧ (∀ x ∈ U, Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) x = x)

theorem isNormalCoordMetric_def {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ) (U : Set (E d)) :
    IsNormalCoordMetric g U =
      ((∀ x ∈ U, (g x).PosDef) ∧ (∀ x ∈ U, Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) x = x)) :=
  (rfl)

@[simp]
theorem isNormalCoordMetric_iff {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ) (U : Set (E d)) :
    IsNormalCoordMetric g U ↔
      (∀ x ∈ U, (g x).PosDef) ∧ (∀ x ∈ U, Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) x = x) :=
  Iff.rfl

/-- Component form of `\eqref{nc}`: `g(x)` is positive definite and
`∑ μ, x μ * g x μ ν = x ν` on `U`. -/
theorem isNormalCoordMetric_iff_components {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ)
    (U : Set (E d)) :
    IsNormalCoordMetric g U ↔
      (∀ x ∈ U, (g x).PosDef) ∧
        (∀ x ∈ U, ∀ ν : Fin d, ∑ μ : Fin d, x μ * g x μ ν = x ν) := by
  rw [isNormalCoordMetric_iff]
  refine and_congr_right fun hpos ↦ forall₂_congr fun x hx ↦ ?_
  have hsym : ∀ μ ν : Fin d, g x ν μ = g x μ ν := fun μ ν ↦ by
    have hh : (g x)ᵀ = g x := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (hpos x hx).isHermitian.eq
    exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M μ ν) hh
  have hcomp : ∀ ν : Fin d,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) x) ν = ∑ μ : Fin d, x μ * g x μ ν := by
    intro ν
    rw [Matrix.toEuclideanCLM_apply_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hsym μ ν, mul_comm]
  exact ⟨fun h ν ↦ by rw [← hcomp ν, h], fun h ↦ PiLp.ext fun ν ↦ by rw [hcomp ν, h ν]⟩

/-- Normalization at the origin (`g(0) = I`, `main.tex:440`) from `\eqref{nc}` when `g` is
continuous at `0`. -/
theorem normalCoordMetric_zero_eq_one_of_continuousAt {d : ℕ} {U : Set (E d)}
    (hU0 : (0 : E d) ∈ U) (hUo : IsOpen U) {g : E d → Matrix (Fin d) (Fin d) ℝ}
    (hg : ContinuousAt (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)) 0)
    (hnc : IsNormalCoordMetric g U) :
    g 0 = 1 := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) ?_
  rw [map_one]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv_cont : ContinuousAt (fun t : ℝ ↦ t • v) 0 := continuousAt_id.smul continuousAt_const
  have htend_smul : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_smul] using hv_cont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_val : Tendsto (fun t : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g (t • v)) v)
      (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) (g 0) v)) :=
    ((ContinuousLinearMap.apply ℝ (E d) v).continuous.continuousAt.comp hg).tendsto.comp
      htend_smul
  have hgv_eq :
      (fun t : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g (t • v)) v) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ v := by
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t • v ∈ U := htend_smul (hUo.mem_nhds hU0)
    filter_upwards [self_mem_nhdsWithin, hmem] with t htpos htU
    have htv := ((isNormalCoordMetric_iff g U).mp hnc).2 (t • v) htU
    rw [map_smul] at htv
    exact (smul_right_inj htpos.ne').mp htv
  exact tendsto_nhds_unique htend_val (tendsto_const_nhds.congr' hgv_eq.symm)

/-- Normalization at the origin (`g(0) = I`, `main.tex:440`) from `\eqref{nc}` when `g` is
differentiable at `0`. -/
theorem normalCoordMetric_zero_eq_one {d : ℕ} {U : Set (E d)} (hU0 : (0 : E d) ∈ U)
    (hUo : IsOpen U) {g : E d → Matrix (Fin d) (Fin d) ℝ}
    (hg : DifferentiableAt ℝ (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)) 0)
    (hnc : IsNormalCoordMetric g U) :
    g 0 = 1 :=
  normalCoordMetric_zero_eq_one_of_continuousAt hU0 hUo hg.continuousAt hnc

end NormalCoordMetric

section ForwardMap

private lemma toEuclideanCLM_nonsing_inv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ = Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact map_ringInverse (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) A

private lemma toEuclideanCLM_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ = (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.adjoint_toEuclideanCLM]

private lemma isOpen_raySlice {d : ℕ} {U : Set (E d)} (hUo : IsOpen U) (x : E d) :
    IsOpen {s : ℝ | s • x ∈ U} :=
  hUo.preimage (continuous_id.smul continuous_const)

/-- A `C^∞` vielbein `e` on `U` induces a `C^∞` Riemannian metric `metricFromVielbein e` on
`U`. -/
theorem smoothMatrixOn_metricFromVielbein {d : ℕ} {U : Set (E d)}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d}
    (he : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e U) :
    SmoothMatrixOn (metricFromVielbein e) U := by
  rw [smoothMatrixOn_iff_entrywise]
  intro μ ν
  have hentry : ∀ j a : Fin d,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ vielbeinMatrix e x a j) U := by
    intro j a
    let L : (E d [⋀^Fin 1]→L[ℝ] E d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj a).comp
        (ContinuousAlternatingMap.apply ℝ (E d) (E d) ![EuclideanSpace.basisFun (Fin d) ℝ j])
    have heq : (fun x ↦ vielbeinMatrix e x a j) = fun x ↦ L (e x) :=
      funext fun x ↦ vielbeinMatrix_apply e x a j
    rw [heq]
    exact L.contDiff.comp_contDiffOn he
  have hfn : (fun x ↦ metricFromVielbein e x μ ν) =
      fun x ↦ ∑ a : Fin d, vielbeinMatrix e x a μ * vielbeinMatrix e x a ν :=
    funext fun x ↦ metricFromVielbein_apply e x μ ν
  rw [hfn]
  exact ContDiffOn.sum fun a _ ↦ (hentry μ a).mul (hentry ν a)

/-- An invertible vielbein satisfying `\eqref{one}` and `\eqref{two}` induces a metric in
normal coordinates (`\eqref{nc}`, `main.tex:565`). -/
theorem isNormalCoordMetric_metricFromVielbein {d : ℕ} {U : Set (E d)}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} (hinv : IsInvertibleVielbein e U)
    (h1 : IsRadialVielbeinOne e U) (h2 : IsRadialVielbeinTwo e U) :
    IsNormalCoordMetric (metricFromVielbein e) U := by
  rw [isNormalCoordMetric_iff]
  refine ⟨fun x hx ↦ metricFromVielbein_posDef ((isInvertibleVielbein_iff e U).mp hinv x hx),
    fun x hx ↦ ?_⟩
  rw [toEuclideanCLM_metricFromVielbein, ContinuousLinearMap.comp_apply, vielbeinCLM_apply,
    (isRadialVielbeinOne_iff e U).mp h1 x hx, (isRadialVielbeinTwo_iff e U).mp h2 x hx]

/-- Operator form of the radial vielbein ODE `\eqref{egc}` (`main.tex:552-556`) derived from
`\eqref{me}` and the radial gauge condition `\eqref{three}`. -/
theorem vielbein_ray_ode_of_isRadialVielbeinThree {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} (he : ContDiffOn ℝ 1 e U)
    (hinv : IsInvertibleVielbein e U) (h3 : IsRadialVielbeinThree e U)
    {x : E d} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ vielbeinCLM e (s • x))
      ((1 / 2 : ℝ) •
        (Ring.inverse (vielbeinCLM e (t • x)).adjoint *
          deriv (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))) t))
      t := by
  let Y : ℝ → (E d →L[ℝ] E d) := fun s ↦ vielbeinCLM e (s • x)
  let Y' : ℝ → (E d →L[ℝ] E d) := fun s ↦ fderiv ℝ (vielbeinCLM e) (s • x) x
  let G : ℝ → (E d →L[ℝ] E d) := fun s ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))
  have he_diff : DifferentiableOn ℝ e U := he.differentiableOn one_ne_zero
  have hV_C1 : ContDiffOn ℝ 1 (vielbeinCLM e) U := contDiffOn_vielbeinCLM he
  have hV_diff : DifferentiableOn ℝ (vielbeinCLM e) U := hV_C1.differentiableOn one_ne_zero
  have hmaps : MapsTo (fun s : ℝ ↦ s • x) (Icc (0 : ℝ) 1) U := fun s hs_mem ↦
    mem_starConvex_ray hs hx hs_mem
  have hskew := (isRadialVielbeinThree_iff_skew hUo he_diff hinv).mp h3
  have hsym_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, (Y s).adjoint * Y' s = (Y' s).adjoint * Y s := by
    intro s hs_Ioo
    have hs_mem : s • x ∈ U := hmaps (Ioo_subset_Icc_self hs_Ioo)
    have hsk := hskew (s • x) hs_mem
    have hscale : fderiv ℝ (vielbeinCLM e) (s • x) (s • x) = s • Y' s := map_smul _ s x
    change (Y s).adjoint * fderiv ℝ (vielbeinCLM e) (s • x) (s • x) =
        (fderiv ℝ (vielbeinCLM e) (s • x) (s • x)).adjoint * Y s at hsk
    rw [hscale] at hsk
    simp_rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_trivial,
      ContinuousLinearMap.star_eq_adjoint] at hsk
    have hsm : s • ((Y s).adjoint * Y' s) = s • ((Y' s).adjoint * Y s) := by
      simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using hsk
    exact (smul_right_inj hs_Ioo.1.ne').mp hsm
  have hY_cont : ContinuousOn Y (Icc (0 : ℝ) 1) :=
    hV_C1.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hmaps
  have hY'_cont : ContinuousOn Y' (Icc (0 : ℝ) 1) := by
    have hf_cont : ContinuousOn (fderiv ℝ (vielbeinCLM e)) U :=
      hV_C1.continuousOn_fderiv_of_isOpen hUo le_rfl
    exact (hf_cont.comp (continuous_id.smul continuous_const).continuousOn hmaps).clm_apply
      continuousOn_const
  have hadj_cont : Continuous (fun A : E d →L[ℝ] E d ↦ A.adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E d) (F := E d)).continuous
  have hlhs_cont : ContinuousOn (fun s ↦ (Y s).adjoint * Y' s) (Icc (0 : ℝ) 1) :=
    (hadj_cont.comp_continuousOn hY_cont).mul hY'_cont
  have hrhs_cont : ContinuousOn (fun s ↦ (Y' s).adjoint * Y s) (Icc (0 : ℝ) 1) :=
    (hadj_cont.comp_continuousOn hY'_cont).mul hY_cont
  have hsym_t : (Y t).adjoint * Y' t = (Y' t).adjoint * Y t := by
    have ht_clos : t ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ht
    have hne : NeBot (𝓝[Ioo (0 : ℝ) 1] t) := mem_closure_iff_nhdsWithin_neBot.mp ht_clos
    have ht1 : Tendsto (fun s ↦ (Y s).adjoint * Y' s) (𝓝[Ioo (0 : ℝ) 1] t)
        (𝓝 ((Y t).adjoint * Y' t)) :=
      (hlhs_cont t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
    have ht2 : Tendsto (fun s ↦ (Y' s).adjoint * Y s) (𝓝[Ioo (0 : ℝ) 1] t)
        (𝓝 ((Y' t).adjoint * Y t)) :=
      (hrhs_cont t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
    have hev : (fun s ↦ (Y s).adjoint * Y' s) =ᶠ[𝓝[Ioo (0 : ℝ) 1] t]
        fun s ↦ (Y' s).adjoint * Y s :=
      eventually_nhdsWithin_of_forall hsym_Ioo
    exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
  have ht_mem : t • x ∈ U := hmaps ht
  have hsmul_d : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  have hY_deriv : HasDerivAt Y (Y' t) t :=
    (hV_diff.differentiableAt (hUo.mem_nhds ht_mem)).hasFDerivAt.comp_hasDerivAt t hsmul_d
  have hYadj_deriv : HasDerivAt (fun s ↦ (Y s).adjoint) (Y' t).adjoint t := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using hY_deriv.star
  have hG_eq : G = fun s ↦ (Y s).adjoint * Y s := funext fun s ↦
    toEuclideanCLM_metricFromVielbein e (s • x)
  have hG_deriv : HasDerivAt G ((Y' t).adjoint * Y t + (Y t).adjoint * Y' t) t := by
    rw [hG_eq]
    exact hYadj_deriv.mul hY_deriv
  have hderivG : deriv G t = (2 : ℝ) • ((Y t).adjoint * Y' t) := by
    rw [hG_deriv.deriv, ← hsym_t, two_smul]
  have hYt_unit : IsUnit (Y t) := (isInvertibleVielbein_iff e U).mp hinv (t • x) ht_mem
  have hYtadj_unit : IsUnit (Y t).adjoint := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hYt_unit.star
  have hrhs_id :
      (1 / 2 : ℝ) • (Ring.inverse (Y t).adjoint * deriv G t) = Y' t := by
    rw [hderivG, Algebra.mul_smul_comm, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      ← mul_assoc, Ring.inverse_mul_cancel _ hYtadj_unit, one_mul]
  rw [hrhs_id]
  exact hY_deriv

/-- Coordinate-component form of the radial vielbein ODE `\eqref{egc}` derived from `\eqref{me}`
and `\eqref{three}` (`main.tex:555`). -/
theorem vielbeinMatrix_ray_ode_of_isRadialVielbeinThree_apply {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} (he : ContDiffOn ℝ 1 e U)
    (hinv : IsInvertibleVielbein e U) (h3 : IsRadialVielbeinThree e U)
    {x : E d} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a μ : Fin d) :
    HasDerivAt (fun s ↦ vielbeinMatrix e (s • x) a μ)
      ((1 / 2 : ℝ) * ∑ ν : Fin d, ((vielbeinMatrix e (t • x))ᵀ)⁻¹ a ν *
        deriv (fun s ↦ metricFromVielbein e (s • x) ν μ) t) t := by
  let L (i j : Fin d) : (E d →L[ℝ] E d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (E d) (EuclideanSpace.basisFun (Fin d) ℝ j))
  have hL_apply : ∀ (i j : Fin d) (A : Matrix (Fin d) (Fin d) ℝ),
      L i j (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A i j := fun i j A ↦ by
    simp [L, EuclideanSpace.basisFun_apply]
  have hd := (L a μ).hasFDerivAt.comp_hasDerivAt t
    (vielbein_ray_ode_of_isRadialVielbeinThree hs hUo he hinv h3 hx ht)
  have ht_mem : t • x ∈ U := mem_starConvex_ray hs hx ht
  have hV_diff : DifferentiableOn ℝ (vielbeinCLM e) U :=
    (contDiffOn_vielbeinCLM he).differentiableOn one_ne_zero
  have hsmul_d : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  have hY_diff : DifferentiableAt ℝ (fun s : ℝ ↦ vielbeinCLM e (s • x)) t :=
    ((hV_diff.differentiableAt (hUo.mem_nhds ht_mem)).hasFDerivAt.comp_hasDerivAt
      t hsmul_d).differentiableAt
  have hG_diff :
      DifferentiableAt ℝ
        (fun s : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))) t := by
    have heq : (fun s : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))) =
        fun s : ℝ ↦ (vielbeinCLM e (s • x)).adjoint * vielbeinCLM e (s • x) :=
      funext fun s ↦ toEuclideanCLM_metricFromVielbein e (s • x)
    rw [heq]
    have hYadj : DifferentiableAt ℝ (fun s : ℝ ↦ (vielbeinCLM e (s • x)).adjoint) t := by
      simpa only [ContinuousLinearMap.star_eq_adjoint] using
        hY_diff.hasDerivAt.star.differentiableAt
    exact hYadj.mul hY_diff
  have hG_entry (ν : Fin d) :
      L ν μ (deriv (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))) t) =
        deriv (fun s ↦ metricFromVielbein e (s • x) ν μ) t := by
    have hcomp := (L ν μ).hasFDerivAt.comp_hasDerivAt t hG_diff.hasDerivAt
    have hfun :
        L ν μ ∘ (fun s : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))) =
          fun s : ℝ ↦ metricFromVielbein e (s • x) ν μ :=
      funext fun s ↦ hL_apply ν μ (metricFromVielbein e (s • x))
    rw [hfun] at hcomp
    exact hcomp.deriv.symm
  have hinv_eq : Ring.inverse (vielbeinCLM e (t • x)).adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((vielbeinMatrix e (t • x))ᵀ)⁻¹ := by
    rw [← toEuclideanCLM_vielbeinMatrix, ← toEuclideanCLM_transpose, ← toEuclideanCLM_nonsing_inv]
  have hrhs :
      L a μ ((1 / 2 : ℝ) •
        (Ring.inverse (vielbeinCLM e (t • x)).adjoint *
          deriv (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))) t)) =
      (1 / 2 : ℝ) * ∑ ν : Fin d, ((vielbeinMatrix e (t • x))ᵀ)⁻¹ a ν *
        deriv (fun s ↦ metricFromVielbein e (s • x) ν μ) t := by
    rw [hinv_eq, _root_.map_smul, smul_eq_mul]
    congr 1
    let D := deriv (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))) t
    have hL_eq : L a μ (Matrix.toEuclideanCLM (𝕜 := ℝ) ((vielbeinMatrix e (t • x))ᵀ)⁻¹ * D) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((vielbeinMatrix e (t • x))ᵀ)⁻¹)
          (D (EuclideanSpace.basisFun (Fin d) ℝ μ)) a :=
      rfl
    rw [hL_eq, eq_sum_basisFun (D (EuclideanSpace.basisFun (Fin d) ℝ μ)),
      _root_.map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [_root_.map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
      show ((Matrix.toEuclideanCLM (𝕜 := ℝ) ((vielbeinMatrix e (t • x))ᵀ)⁻¹)
          (EuclideanSpace.basisFun (Fin d) ℝ ν)) a =
        L a ν (Matrix.toEuclideanCLM (𝕜 := ℝ) ((vielbeinMatrix e (t • x))ᵀ)⁻¹) from rfl,
      hL_apply a ν _,
      show (D (EuclideanSpace.basisFun (Fin d) ℝ μ)) ν =
        L ν μ (deriv (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))) t)
          from rfl,
      hG_entry ν]
  have hfun_lhs : (L a μ ∘ fun s : ℝ ↦ vielbeinCLM e (s • x)) =
      fun s ↦ vielbeinMatrix e (s • x) a μ := funext fun s ↦ by
    change L a μ (vielbeinCLM e (s • x)) = _
    rw [← toEuclideanCLM_vielbeinMatrix, hL_apply]
  rw [hfun_lhs, hrhs] at hd
  exact hd

end ForwardMap

section BackwardMap

/-- The polar–Dyson vielbein `vielbeinFromMetric g` of a normal-coordinate metric satisfies the
first radial gauge condition `\eqref{one}` (`main.tex:571-579`). -/
theorem isRadialVielbeinOne_vielbeinFromMetric {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {g : E d → Matrix (Fin d) (Fin d) ℝ} (hg_smooth : SmoothMatrixOn g U)
    (hnc : IsNormalCoordMetric g U) :
    IsRadialVielbeinOne (vielbeinFromMetric g) U := by
  rw [isRadialVielbeinOne_iff]
  intro x hx
  have hU0 : (0 : E d) ∈ U := by
    simpa only [zero_smul] using mem_starConvex_ray hs hx (left_mem_Icc.2 zero_le_one)
  have hg_diff0 : DifferentiableAt ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g y)) 0 :=
    ((smoothMatrixOn_def g U ▸ hg_smooth).differentiableOn (by simp)).differentiableAt
      (hUo.mem_nhds hU0)
  have hg0 : g 0 = 1 := normalCoordMetric_zero_eq_one hU0 hUo hg_diff0 hnc
  let G : ℝ → (E d →L[ℝ] E d) := fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g (s • x))
  have hGx_const : ∀ s ∈ {u : ℝ | u • x ∈ U}, G s x = x := by
    intro s hs_mem
    by_cases hs0 : s = 0
    · subst hs0
      simp only [G, zero_smul, hg0, map_one, one_apply_eq_self]
    · have hsx := ((isNormalCoordMetric_iff g U).mp hnc).2 (s • x) hs_mem
      change G s (s • x) = s • x at hsx
      rw [map_smul] at hsx
      exact (smul_right_inj hs0).mp hsx
  have hdG_x : ∀ t ∈ Icc (0 : ℝ) 1, deriv G t x = 0 := by
    intro t ht
    have ht_mem : t • x ∈ U := mem_starConvex_ray hs hx ht
    have hray_smul : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ ↦ s • x) :=
      contDiff_id.smul contDiff_const
    have hG_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G {s : ℝ | s • x ∈ U} :=
      (smoothMatrixOn_def g U ▸ hg_smooth).comp hray_smul.contDiffOn fun _ h ↦ h
    have hG_diff : DifferentiableAt ℝ G t :=
      (hG_smooth.differentiableOn (by simp) t ht_mem).differentiableAt
        ((isOpen_raySlice hUo x).mem_nhds ht_mem)
    have h1 := (ContinuousLinearMap.apply ℝ (E d) x).hasFDerivAt.comp_hasDerivAt t
      hG_diff.hasDerivAt
    have hev : (fun s ↦ G s x) =ᶠ[𝓝 t] fun _ ↦ x := by
      filter_upwards [(isOpen_raySlice hUo x).mem_nhds ht_mem] with s hs_mem
      exact hGx_const s hs_mem
    have h2 : HasDerivAt (fun s ↦ G s x) 0 t := (hasDerivAt_const t x).congr_of_eventuallyEq hev
    exact h1.unique h2
  let u : ℝ → E d := fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (rayVielbeinMat g x s) x
  have hu_deriv_at : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u 0 t := by
    intro t ht
    have hdE := hasDerivAt_toEuclideanCLM_rayVielbeinMat hUo hs hg_smooth hnc.1 hx ht
    have hu_d := (ContinuousLinearMap.apply ℝ (E d) x).hasFDerivAt.comp_hasDerivAt t hdE
    have hzero :
        (ContinuousLinearMap.apply ℝ (E d) x)
          ((1 / 2 : ℝ) •
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((rayVielbeinMat g x t)ᵀ)⁻¹ * deriv G t)) =
        0 := by
      change (1 / 2 : ℝ) • (Matrix.toEuclideanCLM (𝕜 := ℝ) ((rayVielbeinMat g x t)ᵀ)⁻¹
        (deriv G t x)) = 0
      rw [hdG_x t ht, _root_.map_zero, smul_zero]
    rw [hzero] at hu_d
    exact hu_d
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := fun t ht ↦
    (hu_deriv_at t ht).continuousAt.continuousWithinAt
  have hu_deriv_right : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt u 0 (Ici t) t := fun t ht ↦
    (hu_deriv_at t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hu_cont hu_deriv_right 1 (by norm_num)
  have hu0 : u 0 = x := by
    simp only [u, rayVielbeinMat_zero hg0, map_one, one_apply_eq_self]
  have hu1 : u 1 = vielbeinFromMetric g x ![x] := by
    rw [← vielbeinCLM_apply, vielbeinCLM_vielbeinFromMetric]
  rw [← hu1, hconst, hu0]

/-- The polar–Dyson vielbein `vielbeinFromMetric g` of a normal-coordinate metric satisfies the
second radial gauge condition `\eqref{two}` (`main.tex:581-589`). -/
theorem isRadialVielbeinTwo_vielbeinFromMetric {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {g : E d → Matrix (Fin d) (Fin d) ℝ} (hg_smooth : SmoothMatrixOn g U)
    (hnc : IsNormalCoordMetric g U) :
    IsRadialVielbeinTwo (vielbeinFromMetric g) U := by
  have h1 := isRadialVielbeinOne_vielbeinFromMetric hs hUo hg_smooth hnc
  rw [isRadialVielbeinTwo_iff]
  intro x hx
  have hmetric := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) M x)
    (metricFromVielbein_vielbeinFromMetric hUo hs hg_smooth hnc.1 hx)
  rw [toEuclideanCLM_metricFromVielbein, ContinuousLinearMap.comp_apply, vielbeinCLM_apply,
    (isRadialVielbeinOne_iff _ U).mp h1 x hx, ((isNormalCoordMetric_iff g U).mp hnc).2 x hx]
      at hmetric
  exact hmetric

/-- The polar–Dyson vielbein `vielbeinFromMetric g` satisfies the third radial gauge condition
`\eqref{three}` (`main.tex:568`). -/
theorem isRadialVielbeinThree_vielbeinFromMetric {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {g : E d → Matrix (Fin d) (Fin d) ℝ} (hg_smooth : SmoothMatrixOn g U)
    (hg_pos : ∀ x ∈ U, (g x).PosDef) :
    IsRadialVielbeinThree (vielbeinFromMetric g) U := by
  let e := vielbeinFromMetric g
  have he_Cinf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e U :=
    contDiffOn_vielbeinFromMetric hUo hs hg_smooth hg_pos
  have he_diff : DifferentiableOn ℝ e U := he_Cinf.differentiableOn (by simp)
  have hinv : IsInvertibleVielbein e U :=
    isInvertibleVielbein_vielbeinFromMetric hUo hs hg_smooth hg_pos
  rw [isRadialVielbeinThree_iff_skew hUo he_diff hinv]
  intro x hx
  let G : ℝ → (E d →L[ℝ] E d) := fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g (s • x))
  let E_ray : ℝ → (E d →L[ℝ] E d) := fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (rayVielbeinMat g x s)
  have hV_diff : DifferentiableOn ℝ (vielbeinCLM e) U :=
    (contDiffOn_vielbeinCLM he_Cinf).differentiableOn (by simp)
  have hsmul_d : HasDerivAt (fun s : ℝ ↦ s • x) x (1 : ℝ) := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hderiv_V :
      HasDerivAt (fun s : ℝ ↦ vielbeinCLM e (s • x)) (fderiv ℝ (vielbeinCLM e) x x) (1 : ℝ) := by
    have hd : DifferentiableAt ℝ (vielbeinCLM e) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact hV_diff.differentiableAt (hUo.mem_nhds hx)
    have hder := hd.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hsmul_d
    rw [one_smul] at hder
    exact hder
  have hEqOn : EqOn (fun s : ℝ ↦ vielbeinCLM e (s • x)) E_ray (Icc (0 : ℝ) 1) :=
    fun s hs_Icc ↦ vielbeinCLM_vielbeinFromMetric_smul hUo hs hg_smooth hg_pos hx hs_Icc
  have hderiv_ray1 : HasDerivWithinAt E_ray (fderiv ℝ (vielbeinCLM e) x x) (Icc (0 : ℝ) 1) 1 :=
    hderiv_V.hasDerivWithinAt.congr (fun s hs_Icc ↦ (hEqOn hs_Icc).symm)
      (hEqOn (right_mem_Icc.2 zero_le_one)).symm
  have hderiv_ray2 :
      HasDerivWithinAt E_ray
        ((1 / 2 : ℝ) • (Matrix.toEuclideanCLM (𝕜 := ℝ) ((rayVielbeinMat g x 1)ᵀ)⁻¹ * deriv G 1))
        (Icc (0 : ℝ) 1) 1 :=
    hasDerivWithinAt_toEuclideanCLM_rayVielbeinMat hUo hs hg_smooth hg_pos hx
      (right_mem_Icc.2 zero_le_one)
  have huniq :
      fderiv ℝ (vielbeinCLM e) x x =
        (1 / 2 : ℝ) • (Matrix.toEuclideanCLM (𝕜 := ℝ) ((rayVielbeinMat g x 1)ᵀ)⁻¹ * deriv G 1) :=
    (uniqueDiffOn_Icc (zero_lt_one' ℝ) 1 (right_mem_Icc.2 zero_le_one)).eq_deriv (Icc (0 : ℝ) 1)
      hderiv_ray1 hderiv_ray2
  have hE1_adj :
      (vielbeinCLM e x).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) (rayVielbeinMat g x 1)ᵀ := by
    rw [← toEuclideanCLM_vielbeinMatrix, vielbeinMatrix_vielbeinFromMetric,
      toEuclideanCLM_transpose]
  have hdet_unit : IsUnit (rayVielbeinMat g x 1)ᵀ.det := by
    rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_rayVielbeinMat hUo hs hg_smooth hg_pos hx (by simpa only [one_smul] using hx)
  have hprod_eq :
      (vielbeinCLM e x).adjoint * fderiv ℝ (vielbeinCLM e) x x = (1 / 2 : ℝ) • deriv G 1 := by
    rw [huniq, hE1_adj, Algebra.mul_smul_comm, ← mul_assoc, ← map_mul,
      Matrix.mul_nonsing_inv _ hdet_unit, map_one, one_mul]
  have hdG_sa : star (deriv G 1) = deriv G 1 := by
    have hray_smul : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ ↦ s • x) :=
      contDiff_id.smul contDiff_const
    have hG_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G {s : ℝ | s • x ∈ U} :=
      (smoothMatrixOn_def g U ▸ hg_smooth).comp hray_smul.contDiffOn fun _ h ↦ h
    have h1_mem : (1 : ℝ) ∈ {s : ℝ | s • x ∈ U} := by
      change (1 : ℝ) • x ∈ U
      simpa only [one_smul] using hx
    have hG_diff : DifferentiableAt ℝ G 1 :=
      (hG_smooth.differentiableOn (by simp) 1 h1_mem).differentiableAt
        ((isOpen_raySlice hUo x).mem_nhds h1_mem)
    have hstar_ev : (fun s ↦ star (G s)) =ᶠ[𝓝 (1 : ℝ)] G := by
      filter_upwards [(isOpen_raySlice hUo x).mem_nhds h1_mem] with s hs_mem
      have hsym : (g (s • x))ᵀ = g (s • x) := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (hg_pos (s • x) hs_mem).isHermitian.eq
      rw [ContinuousLinearMap.star_eq_adjoint, ← toEuclideanCLM_transpose, hsym]
    have hd_star : HasDerivAt G (star (deriv G 1)) 1 :=
      hG_diff.hasDerivAt.star.congr_of_eventuallyEq hstar_ev.symm
    exact (hG_diff.hasDerivAt.unique hd_star).symm
  have hT_sa :
      star ((vielbeinCLM e x).adjoint * fderiv ℝ (vielbeinCLM e) x x) =
        (vielbeinCLM e x).adjoint * fderiv ℝ (vielbeinCLM e) x x := by
    rw [hprod_eq, star_smul, star_trivial, hdG_sa]
  rw [star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint] at hT_sa
  exact hT_sa.symm

/-- Left inverse identity (`main.tex:591`): `vielbeinFromMetric (metricFromVielbein e) x = e x` on
any star-convex open neighborhood `U ∋ 0`. -/
theorem vielbeinFromMetric_metricFromVielbein {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d}
    (he : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e U)
    (hinv : IsInvertibleVielbein e U) (h1 : IsRadialVielbeinOne e U)
    (h3 : IsRadialVielbeinThree e U) {x : E d} (hx : x ∈ U) :
    vielbeinFromMetric (metricFromVielbein e) x = e x := by
  have hU0 : (0 : E d) ∈ U := by
    simpa only [zero_smul] using mem_starConvex_ray hs hx (left_mem_Icc.2 zero_le_one)
  have he0 : DifferentiableAt ℝ e 0 :=
    ((he.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hU0))
  have hY0_clm : vielbeinCLM e 0 = .id ℝ (E d) := vielbeinCLM_zero_eq_id hU0 hUo he0 h1
  have hg_smooth : SmoothMatrixOn (metricFromVielbein e) U := smoothMatrixOn_metricFromVielbein he
  have hg_pos : ∀ y ∈ U, (metricFromVielbein e y).PosDef := fun y hy ↦
    metricFromVielbein_posDef ((isInvertibleVielbein_iff e U).mp hinv y hy)
  have hg0 : metricFromVielbein e 0 = 1 := by
    refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) ?_
    rw [toEuclideanCLM_metricFromVielbein, hY0_clm, map_one, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_comp]
    rfl
  let Y : ℝ → (E d →L[ℝ] E d) := fun t ↦ vielbeinCLM e (t • x)
  have hY0 : Y 0 = 1 := by
    simp only [Y, zero_smul]
    exact hY0_clm
  have hY_metric : ∀ t ∈ Icc (0 : ℝ) 1,
      (Y t).adjoint * Y t = Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (t • x)) :=
    fun t _ ↦ (toEuclideanCLM_metricFromVielbein e (t • x)).symm
  have hY_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Y
        ((1 / 2 : ℝ) •
          (Ring.inverse (Y t).adjoint *
            deriv (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e (s • x))) t))
        (Icc (0 : ℝ) 1) t := fun t ht ↦
    (vielbein_ray_ode_of_isRadialVielbeinThree hs hUo (he.of_le (by simp)) hinv h3 hx
      ht).hasDerivWithinAt
  have heq := eqOn_toEuclideanCLM_rayVielbeinMat_of_hasDerivWithinAt hUo hs hg_smooth hg_pos hg0
    hx hY0 hY_metric hY_deriv (right_mem_Icc.2 zero_le_one)
  simp only [Y, one_smul, ← vielbeinCLM_vielbeinFromMetric] at heq
  rw [← vielbeinOfCLM_vielbeinCLM (vielbeinFromMetric (metricFromVielbein e)) x,
    ← vielbeinOfCLM_vielbeinCLM e x]
  simp only [vielbeinOfCLM_def, heq]

end BackwardMap

section EquivalenceTheoremThree

private lemma extend_eval_eqOn {α β : Type*} [Zero β] {U : Set α} (f : α → β) :
    EqOn (Function.extend Subtype.val (fun x : U ↦ f x.1) 0) f U := fun x hx ↦
  Subtype.val_injective.extend_apply _ (0 : α → β) ⟨x, hx⟩

private lemma smoothMatrixOn_congr {d : ℕ} {U : Set (E d)}
    {g₁ g₂ : E d → Matrix (Fin d) (Fin d) ℝ} (h : EqOn g₁ g₂ U) :
    SmoothMatrixOn g₁ U ↔ SmoothMatrixOn g₂ U := by
  simp only [smoothMatrixOn_iff]
  exact ⟨fun hg ↦ hg.congr fun x hx ↦ congrArg _ (h hx).symm,
    fun hg ↦ hg.congr fun x hx ↦ congrArg _ (h hx)⟩

private lemma isNormalCoordMetric_congr {d : ℕ} {U : Set (E d)}
    {g₁ g₂ : E d → Matrix (Fin d) (Fin d) ℝ} (h : EqOn g₁ g₂ U) :
    IsNormalCoordMetric g₁ U ↔ IsNormalCoordMetric g₂ U := by
  simp only [isNormalCoordMetric_iff]
  exact ⟨fun h1 ↦ ⟨fun x hx ↦ h hx ▸ h1.1 x hx, fun x hx ↦ h hx ▸ h1.2 x hx⟩,
    fun h2 ↦ ⟨fun x hx ↦ (h hx).symm ▸ h2.1 x hx, fun x hx ↦ (h hx).symm ▸ h2.2 x hx⟩⟩

private lemma isInvertibleVielbein_congr {d : ℕ} {U : Set (E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    IsInvertibleVielbein e₁ U ↔ IsInvertibleVielbein e₂ U := by
  simp only [isInvertibleVielbein_iff, vielbeinCLM_def]
  exact ⟨fun h1 x hx ↦ h hx ▸ h1 x hx, fun h2 x hx ↦ (h hx).symm ▸ h2 x hx⟩

private lemma isRadialVielbeinOne_congr {d : ℕ} {U : Set (E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    IsRadialVielbeinOne e₁ U ↔ IsRadialVielbeinOne e₂ U := by
  simp only [isRadialVielbeinOne_iff]
  exact ⟨fun h1 x hx ↦ h hx ▸ h1 x hx, fun h2 x hx ↦ (h hx).symm ▸ h2 x hx⟩

private lemma isRadialVielbeinTwo_congr {d : ℕ} {U : Set (E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    IsRadialVielbeinTwo e₁ U ↔ IsRadialVielbeinTwo e₂ U := by
  simp only [isRadialVielbeinTwo_iff, vielbeinCLM_def]
  exact ⟨fun h1 x hx ↦ h hx ▸ h1 x hx, fun h2 x hx ↦ (h hx).symm ▸ h2 x hx⟩

private lemma isRadialVielbeinThree_congr {d : ℕ} {U : Set (E d)} (hUo : IsOpen U)
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    IsRadialVielbeinThree e₁ U ↔ IsRadialVielbeinThree e₂ U := by
  simp only [isRadialVielbeinThree_iff]
  have hfwd : ∀ {ea eb : E d → E d [⋀^Fin 1]→L[ℝ] E d}, EqOn ea eb U →
      (∀ x ∈ U, ∀ a b : Fin d,
        (lieDerivForm (id : E d → E d) (vielbeinForm ea b) x).curryLeft (dualVec ea x a) =
          (lieDerivForm (id : E d → E d) (vielbeinForm ea a) x).curryLeft (dualVec ea x b)) →
      (∀ x ∈ U, ∀ a b : Fin d,
        (lieDerivForm (id : E d → E d) (vielbeinForm eb b) x).curryLeft (dualVec eb x a) =
          (lieDerivForm (id : E d → E d) (vielbeinForm eb a) x).curryLeft (dualVec eb x b)) := by
    intro ea eb h' hres x hx a b
    have hev : ea =ᶠ[𝓝 x] eb := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, h'⟩
    have hform : ∀ c : Fin d, vielbeinForm ea c =ᶠ[𝓝 x] vielbeinForm eb c := fun c ↦
      hev.mono fun y hy ↦ by simp only [vielbeinForm_def, hy]
    have hlie : ∀ c : Fin d,
        lieDerivForm (id : E d → E d) (vielbeinForm ea c) x =
          lieDerivForm (id : E d → E d) (vielbeinForm eb c) x := fun c ↦ by
      simp only [lieDerivForm_id_eq, (hform c).fderiv_eq, (hform c).eq_of_nhds]
    have hdual : ∀ c : Fin d, dualVec ea x c = dualVec eb x c := fun c ↦ by
      simp only [dualVec_def, vielbeinCLM_def, h' hx]
    rw [← hlie b, ← hlie a, ← hdual a, ← hdual b]
    exact hres x hx a b
  exact ⟨hfwd h, hfwd h.symm⟩

private lemma eqOn_metricFromVielbein_of_eqOn {d : ℕ} {U : Set (E d)}
    {e₁ e₂ : E d → E d [⋀^Fin 1]→L[ℝ] E d} (h : EqOn e₁ e₂ U) :
    EqOn (metricFromVielbein e₁) (metricFromVielbein e₂) U := fun x hx ↦ by
  simp only [metricFromVielbein_def, vielbeinMatrix_def, h hx]

private lemma eqOn_vielbeinFromMetric_of_eqOn {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    {g₁ g₂ : E d → Matrix (Fin d) (Fin d) ℝ}
    (hg1_smooth : SmoothMatrixOn g₁ U) (hg1_pos : ∀ x ∈ U, (g₁ x).PosDef)
    (hg2_smooth : SmoothMatrixOn g₂ U) (hg2_pos : ∀ x ∈ U, (g₂ x).PosDef)
    (h : EqOn g₁ g₂ U) :
    EqOn (vielbeinFromMetric g₁) (vielbeinFromMetric g₂) U := fun x hx ↦ by
  have hsqrt_eq : ∀ u : ℝ, u • x ∈ U → rayMetricSqrt g₁ x u = rayMetricSqrt g₂ x u := by
    intro u hu
    rw [rayMetricSqrt_def, rayMetricSqrt_def, h hu]
  have hgen_eq : ∀ u ∈ Icc (0 : ℝ) 1, rawRaySkewGenCLM g₁ x u = rawRaySkewGenCLM g₂ x u := by
    intro u hu
    have hu_mem : u • x ∈ U := mem_starConvex_ray hs hx hu
    have hev : (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (rayMetricSqrt g₁ x s)) =ᶠ[𝓝 u]
        fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (rayMetricSqrt g₂ x s) := by
      filter_upwards [(isOpen_raySlice hUo x).mem_nhds hu_mem] with s hs_mem
      rw [hsqrt_eq s hs_mem]
    rw [rawRaySkewGenCLM_def, rawRaySkewGenCLM_def, hev.deriv_eq, hsqrt_eq u hu_mem]
  have hQ_eq : rayOrthog g₁ x 1 = rayOrthog g₂ x 1 := by
    rw [rayOrthog_def, rayOrthog_def]
    congr 1
    rw [rayOrthogCLM_def, rayOrthogCLM_def]
    refine PaperLib.Dynamics.dysonSeries_congr
      (continuous_raySkewGenCLM hUo hs hg1_smooth hg1_pos hx)
      (continuous_raySkewGenCLM hUo hs hg2_smooth hg2_pos hx) fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    rw [raySkewGenCLM_of_mem_Icc g₁ x hr, raySkewGenCLM_of_mem_Icc g₂ x hr, hgen_eq r hr]
  have hmat_eq : rayVielbeinMat g₁ x 1 = rayVielbeinMat g₂ x 1 := by
    rw [rayVielbeinMat_def, rayVielbeinMat_def, hQ_eq,
      hsqrt_eq 1 (by simpa only [one_smul] using hx)]
  rw [vielbeinFromMetric_def, vielbeinFromMetric_def, vielbeinOfCLM_def, vielbeinOfCLM_def,
    hmat_eq]

/-- Theorem 3: on any star-convex open neighborhood `U ∋ 0`, `C^∞` invertible
vielbeins on `U` satisfying `\eqref{one}`–`\eqref{three}` are in bijection via
`metricFromVielbein` (`\eqref{me}`) and `vielbeinFromMetric` (`\eqref{egc}`) with `C^∞`
positive-definite metrics on `U` in normal coordinates (`\eqref{nc}`). -/
def vielbeinMetricEquiv {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U) :
    { e : U → E d [⋀^Fin 1]→L[ℝ] E d //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val e 0) U ∧
          IsInvertibleVielbein (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinOne (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinTwo (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinThree (Function.extend Subtype.val e 0) U } ≃
      { g : U → Matrix (Fin d) (Fin d) ℝ //
          SmoothMatrixOn (Function.extend Subtype.val g 0) U ∧
            IsNormalCoordMetric (Function.extend Subtype.val g 0) U } where
  toFun e :=
    ⟨fun x : U ↦ metricFromVielbein (Function.extend Subtype.val e.1 0) x.1, by
      have heq :=
        extend_eval_eqOn (metricFromVielbein (Function.extend Subtype.val e.1 0)) (U := U)
      have hsm := smoothMatrixOn_metricFromVielbein e.2.1
      have hnc := isNormalCoordMetric_metricFromVielbein e.2.2.1 e.2.2.2.1 e.2.2.2.2.1
      exact ⟨(smoothMatrixOn_congr heq).mpr hsm, (isNormalCoordMetric_congr heq).mpr hnc⟩⟩
  invFun g :=
    ⟨fun x : U ↦ vielbeinFromMetric (Function.extend Subtype.val g.1 0) x.1, by
      have heq :=
        extend_eval_eqOn (vielbeinFromMetric (Function.extend Subtype.val g.1 0)) (U := U)
      have hg_sm := g.2.1
      have hg_nc := g.2.2
      have hC := contDiffOn_vielbeinFromMetric hUo hs hg_sm hg_nc.1
      have hinv := isInvertibleVielbein_vielbeinFromMetric hUo hs hg_sm hg_nc.1
      have h1 := isRadialVielbeinOne_vielbeinFromMetric hs hUo hg_sm hg_nc
      have h2 := isRadialVielbeinTwo_vielbeinFromMetric hs hUo hg_sm hg_nc
      have h3 := isRadialVielbeinThree_vielbeinFromMetric hs hUo hg_sm hg_nc.1
      exact ⟨hC.congr heq, (isInvertibleVielbein_congr heq).mpr hinv,
        (isRadialVielbeinOne_congr heq).mpr h1, (isRadialVielbeinTwo_congr heq).mpr h2,
        (isRadialVielbeinThree_congr hUo heq).mpr h3⟩⟩
  left_inv e := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq :=
      extend_eval_eqOn (metricFromVielbein (Function.extend Subtype.val e.1 0)) (U := U)
    have hg_ext_sm : SmoothMatrixOn
        (Function.extend Subtype.val
          (fun y : U ↦ metricFromVielbein (Function.extend Subtype.val e.1 0) y.1) 0) U :=
      (smoothMatrixOn_congr heq).mpr (smoothMatrixOn_metricFromVielbein e.2.1)
    have hg_ext_pos : ∀ y ∈ U,
        (Function.extend Subtype.val
          (fun z : U ↦ metricFromVielbein (Function.extend Subtype.val e.1 0) z.1) 0 y).PosDef :=
      fun y hy ↦ heq hy ▸
        metricFromVielbein_posDef ((isInvertibleVielbein_iff _ U).mp e.2.2.1 y hy)
    have hg_sm := smoothMatrixOn_metricFromVielbein e.2.1
    have hg_pos : ∀ y ∈ U, (metricFromVielbein (Function.extend Subtype.val e.1 0) y).PosDef :=
      fun y hy ↦ metricFromVielbein_posDef ((isInvertibleVielbein_iff _ U).mp e.2.2.1 y hy)
    rw [eqOn_vielbeinFromMetric_of_eqOn hs hUo hg_ext_sm hg_ext_pos hg_sm hg_pos heq x.2,
      vielbeinFromMetric_metricFromVielbein hs hUo e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.2 x.2,
      Subtype.val_injective.extend_apply e.1 (0 : E d → E d [⋀^Fin 1]→L[ℝ] E d) x]
  right_inv g := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq :=
      extend_eval_eqOn (vielbeinFromMetric (Function.extend Subtype.val g.1 0)) (U := U)
    rw [eqOn_metricFromVielbein_of_eqOn heq x.2,
      metricFromVielbein_vielbeinFromMetric hUo hs g.2.1 g.2.2.1 x.2,
      Subtype.val_injective.extend_apply g.1 (0 : E d → Matrix (Fin d) (Fin d) ℝ) x]

private theorem vielbeinMetricEquiv_apply_aux {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (e : { e : U → E d [⋀^Fin 1]→L[ℝ] E d //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val e 0) U ∧
          IsInvertibleVielbein (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinOne (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinTwo (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinThree (Function.extend Subtype.val e 0) U })
    (x : U) :
    (vielbeinMetricEquiv hs hUo e).1 x =
      metricFromVielbein (Function.extend Subtype.val e.1 0) x.1 :=
  rfl

/-- Pointwise forward evaluation of `vielbeinMetricEquiv`. -/
@[simp]
theorem vielbeinMetricEquiv_apply {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U)
    (e : { e : U → E d [⋀^Fin 1]→L[ℝ] E d //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val e 0) U ∧
          IsInvertibleVielbein (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinOne (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinTwo (Function.extend Subtype.val e 0) U ∧
          IsRadialVielbeinThree (Function.extend Subtype.val e 0) U })
    (x : U) :
    (vielbeinMetricEquiv hs hUo e).1 x =
      metricFromVielbein (Function.extend Subtype.val e.1 0) x.1 :=
  vielbeinMetricEquiv_apply_aux hs hUo e x

private theorem vielbeinMetricEquiv_symm_apply_aux {d : ℕ} {U : Set (E d)}
    (hs : StarConvex ℝ (0 : E d) U) (hUo : IsOpen U)
    (g : { g : U → Matrix (Fin d) (Fin d) ℝ //
        SmoothMatrixOn (Function.extend Subtype.val g 0) U ∧
          IsNormalCoordMetric (Function.extend Subtype.val g 0) U })
    (x : U) :
    ((vielbeinMetricEquiv hs hUo).symm g).1 x =
      vielbeinFromMetric (Function.extend Subtype.val g.1 0) x.1 :=
  rfl

/-- Pointwise inverse evaluation of `vielbeinMetricEquiv`. -/
@[simp]
theorem vielbeinMetricEquiv_symm_apply {d : ℕ} {U : Set (E d)} (hs : StarConvex ℝ (0 : E d) U)
    (hUo : IsOpen U)
    (g : { g : U → Matrix (Fin d) (Fin d) ℝ //
        SmoothMatrixOn (Function.extend Subtype.val g 0) U ∧
          IsNormalCoordMetric (Function.extend Subtype.val g 0) U })
    (x : U) :
    ((vielbeinMetricEquiv hs hUo).symm g).1 x =
      vielbeinFromMetric (Function.extend Subtype.val g.1 0) x.1 :=
  vielbeinMetricEquiv_symm_apply_aux hs hUo g x

end EquivalenceTheoremThree

end Papers.arxiv_2309_09391
