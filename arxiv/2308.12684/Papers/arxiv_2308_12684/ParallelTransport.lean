module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12684.Preliminaries

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Global Parallel Transport and Smooth Orthonormal Frames Along Curves

This module proves global existence and uniqueness for parallel transport in the orthogonal
complement distribution `orthoComplSpan U` along an arbitrary smooth curve `γ : ℝ → M`, together
with global orthonormal frame extensions along `γ`.

## Main declarations

* `existsUnique_parallelSection_orthoComplSpan`: global existence and uniqueness for sections
  parallel in `(span U)^⊥`.
* `orthoComplParallelTransport`: linear isometry equivalence for parallel transport in
  `(span U)^⊥`.
* `curveParallelTransport`: global parallel transport along `γ`.
* `exists_parallel_orthonormalFrame_orthoComplSpan`: extension of an initial orthonormal basis of
  `(span U a)^⊥` to a global parallel orthonormal frame.
* `exists_orthonormalFrame_orthoComplSpan_cons`: extension of a prescribed smooth unit normal
  section `n` to a global smooth orthonormal frame of `(span U)^⊥`.
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_12684

section ParallelTransportAlongCurve

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Gram–Schmidt applied to the local frame of `trivializationAt (γ t₀)` is smooth on `baseSet`. -/
private theorem contMDiffAt_gramSchmidtNormed_localFrame
    (x₀ : M) (i : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (InnerProductSpace.gramSchmidtNormed ℝ
        (fun j ↦ (trivializationAt E (TangentSpace I) x₀).localFrame
          (Module.finBasis ℝ E) j y) i)) x := by
  let e := trivializationAt E (TangentSpace I) x₀
  let c := Module.finBasis ℝ E
  classical
  have hon := (e.contMDiffOn_orthonormalBasis (I := I) (n := ∞) c i).contMDiffAt
    (e.open_baseSet.mem_nhds hx)
  refine hon.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  refine congrArg (fun v : TangentSpace I y ↦ TotalSpace.mk' E y v) ?_
  rw [dite_eq_left hy, e.orthonormalBasis_apply]
  congr 1
  funext j
  rw [e.localFrame_apply_of_mem_baseSet c hy, Bundle.Trivialization.basisAt,
    Module.Basis.map_apply, e.symmL_apply hy, e.linearEquivAt_symm_apply]

/-- Smooth moving orthonormal frame of `T_{γ t} M` on an open interval `J` around `t₀` such that
`γ '' J ⊆ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet`: obtained by Gram–Schmidt on the
canonical chart local frame along `γ`. -/
private theorem exists_local_orthonormal_basis_along
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t₀ : ℝ) :
    ∃ (δ : ℝ) (f : Fin (Module.finrank ℝ E) → ∀ t : ℝ, TangentSpace I (γ t)),
      0 < δ ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Orthonormal ℝ (fun i ↦ f i t)) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (f i t)) (Ioo (t₀ - δ) (t₀ + δ))) := by
  let e := trivializationAt E (TangentSpace I) (γ t₀)
  let c := Module.finBasis ℝ E
  have hbase : γ t₀ ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t₀)
  have hnhds : γ ⁻¹' e.baseSet ∈ 𝓝 t₀ :=
    hγ.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hsub : Ioo (t₀ - δ) (t₀ + δ) ⊆ γ ⁻¹' e.baseSet := fun t ht ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  let v : Fin (Module.finrank ℝ E) → ∀ t : ℝ, TangentSpace I (γ t) := fun i t ↦
    e.localFrame c i (γ t)
  let f : Fin (Module.finrank ℝ E) → ∀ t : ℝ, TangentSpace I (γ t) := fun i t ↦
    InnerProductSpace.gramSchmidtNormed ℝ (fun j ↦ v j t) i
  have hfr := e.isLocalFrameOn_localFrame_baseSet I ∞ c
  have hli : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), LinearIndependent ℝ (fun i ↦ v i t) :=
    fun t ht ↦ hfr.linearIndependent (hsub ht)
  refine ⟨δ, f, hδpos, fun t ht ↦ InnerProductSpace.gramSchmidtNormed_orthonormal (hli t ht),
    fun i t ht ↦ ?_⟩
  exact ((contMDiffAt_gramSchmidtNormed_localFrame (γ t₀) i (hsub ht)).comp t
    hγ.contMDiffAt).contMDiffWithinAt

/-- Local existence on `Ioo (t₀ - δ/2) (t₀ + δ/2)` for the induced-parallel equation in
`orthoComplSpan U`. -/
private theorem exists_local_parallelSection_orthoComplSpan {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (t₀ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (a : ℝ), a ∈ Ioo (t₀ - δ) (t₀ + δ) →
        ∀ (v₀ : TangentSpace I (γ a)), v₀ ∈ orthoComplSpan U a →
          ∃ X : ∀ t : ℝ, TangentSpace I (γ t),
            (ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
              (fun t ↦ TotalSpace.mk' E (γ t) (X t)) (Ioo (t₀ - δ) (t₀ + δ))) ∧
            X a = v₀ ∧
            (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), X t ∈ orthoComplSpan U t) ∧
            (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
              alongCurve (leviCivitaConnection I M) γ X t +
                ∑ i : Fin k,
                  ⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0) := by
  let m := Module.finrank ℝ E
  obtain ⟨δ, f, hδpos, hfo, hfs⟩ := exists_local_orthonormal_basis_along γ hγ t₀
  let J := Ioo (t₀ - δ) (t₀ + δ)
  have h1 : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have h2 : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I)
  have hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ (leviCivitaConnection I M).toFun
      (trivializationAt E (TangentSpace I) x).baseSet := fun x ↦
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp)
  have hU_der : ∀ i, IsSmoothSectionAlong I γ (alongCurve (leviCivitaConnection I M) γ (U i)) :=
    fun i ↦ (hUs i).alongCurve_leviCivita
  have hDf_smooth (j : Fin m) :
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (alongCurve (leviCivitaConnection I M) γ (f j) t)) J := by
    intro t ht
    have hJ : UniqueDiffOn ℝ J := isOpen_Ioo.uniqueDiffOn
    have hft : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (∞ + 1)
        (fun s ↦ TotalSpace.mk' E (γ s) (f j s)) J := by
      simpa using hfs j
    have hwithin := CovariantDerivative.contMDiffOn_alongCurveWithin
      (leviCivitaConnection I M) γ (f j) hcov hJ hft
    refine (hwithin t ht).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)] with s hs
      exact congrArg (TotalSpace.mk' E (γ s))
        (alongCurveWithin_of_mem_nhds (leviCivitaConnection I M) γ (f j)
          (isOpen_Ioo.mem_nhds hs)).symm
    · exact congrArg (TotalSpace.mk' E (γ t))
        (alongCurveWithin_of_mem_nhds (leviCivitaConnection I M) γ (f j)
          (isOpen_Ioo.mem_nhds ht)).symm
  let coeff (t : ℝ) (l j : Fin m) : ℝ :=
    -(⟪alongCurve (leviCivitaConnection I M) γ (f j) t, f l t⟫_ℝ +
      ∑ i : Fin k, ⟪f j t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ * ⟪U i t, f l t⟫_ℝ)
  have hinner_on {A B : ∀ t : ℝ, TangentSpace I (γ t)}
      (hA : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (A t)) J)
      (hB : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (B t)) J) :
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t ↦ ⟪A t, B t⟫_ℝ) J :=
    ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) hA hB
  have hcoeff_smooth (l j : Fin m) : ContDiffOn ℝ ∞ (fun t ↦ coeff t l j) J := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine ContMDiffOn.neg ?_
    refine ContMDiffOn.add (hinner_on (hDf_smooth j) (hfs l)) (contMDiffOn_finsetSum fun i _ ↦ ?_)
    exact (hinner_on (hfs j) (hU_der i).contMDiff.contMDiffOn).mul
      (hinner_on (hUs i).contMDiff.contMDiffOn (hfs l))
  refine ⟨δ / 2, half_pos hδpos, fun a ha v₀ hv₀ ↦ ?_⟩
  let K := Icc (t₀ - δ / 2) (t₀ + δ / 2)
  have hKJ : K ⊆ J := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have haK : a ∈ K := ⟨ha.1.le, ha.2.le⟩
  have hext (l j : Fin m) :
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t ∈ K, g =ᶠ[𝓝 t] fun s ↦ coeff s l j := by
    have hfin := ((hcoeff_smooth l j).of_le
      (by simp : (⊤ : ℕ∞) ≤ ∞)).exists_contDiff_eventuallyEq_on_isCompact
        isCompact_Icc isOpen_Ioo hKJ
    obtain ⟨g, hg, -, -, -, heq⟩ := hfin
    exact ⟨g, ContDiff.of_le (by exact_mod_cast hg) le_rfl, heq⟩
  choose g hg hg_eq using hext
  let piB : IsBoundedLinearMap ℝ (ContinuousLinearMap.pi :
      (Fin m → ((Fin m → ℝ) →L[ℝ] ℝ)) → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ))) :=
    { map_add := fun u v ↦ by ext x l; simp
      map_smul := fun r u ↦ by ext x l; simp
      bound := ⟨1, zero_lt_one, fun u ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun x ↦ ?_
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg x))]
        intro l
        simp only [ContinuousLinearMap.pi_apply]
        calc ‖u l x‖ ≤ ‖u l‖ * ‖x‖ := (u l).le_opNorm x
          _ ≤ ‖u‖ * ‖x‖ := mul_le_mul_of_nonneg_right (norm_le_pi_norm u l) (norm_nonneg x)⟩ }
  let piL := piB.toContinuousLinearMap
  let A : ℝ → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun t ↦
    piL (fun l ↦ ∑ j : Fin m, g l j t • ContinuousLinearMap.proj (R := ℝ) j)
  have hA : ContDiff ℝ ∞ A := by
    have hlin : ContDiff ℝ ∞ (fun t ↦ fun l : Fin m ↦ ∑ j : Fin m, g l j t •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) := by
      refine contDiff_pi.mpr fun l ↦ ContDiff.sum fun j _ ↦ ?_
      exact (hg l j).smul contDiff_const
    exact piL.contDiff.comp hlin
  let A_shift : ℝ → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun s ↦ A (a + s)
  have hA_shift : ContDiff ℝ ∞ A_shift := hA.comp (contDiff_const.add contDiff_id)
  let c₀ : Fin m → ℝ := fun j ↦ ⟪v₀, f j a⟫_ℝ
  let c_shift : ℝ → Fin m → ℝ := fun s ↦ TauCeti.dysonSeriesLeft A_shift s c₀
  let c : ℝ → Fin m → ℝ := fun t ↦ c_shift (t - a)
  have hc_smooth : ContDiff ℝ ∞ c := by
    have hds : ContDiff ℝ ∞ (TauCeti.dysonSeriesLeft A_shift) := by
      rw [contDiff_infty]
      intro n
      exact (TauCeti.contDiff_dysonSeriesLeft (hA_shift.of_le (by simp))).of_le
        (by exact_mod_cast Nat.le_succ n)
    exact (hds.clm_apply contDiff_const).comp (contDiff_id.sub contDiff_const)
  have hc_deriv (t : ℝ) : HasDerivAt c (A t (c t)) t := by
    have h1 := TauCeti.hasDerivAt_dysonSeriesLeft_apply hA_shift.continuous c₀ (t - a)
    have h2 : HasDerivAt (fun r : ℝ ↦ r - a) 1 t := (hasDerivAt_id t).sub_const a
    have hcomp := h1.scomp t h2
    simpa only [Function.comp_def, c, c_shift, A_shift, add_sub_cancel, smul_eq_mul, one_smul]
      using hcomp
  have hc_a : c a = c₀ := by simp [c, c_shift]
  let X : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ ∑ j : Fin m, c t j • f j t
  have hX_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (X t)) (Ioo (t₀ - δ / 2) (t₀ + δ / 2)) := by
    refine ContMDiffOn.sum_sectionAlong Finset.univ (fun j t ↦ c t j • f j t)
      (hγ.contMDiffOn) fun j _ ↦ ?_
    have hc_j : ContDiff ℝ ∞ (fun t ↦ c t j) := contDiff_pi.mp hc_smooth j
    exact hc_j.contMDiff.contMDiffOn.smul_totalSpace
      ((hfs j).mono fun t (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) ↦ hKJ ⟨ht.1.le, ht.2.le⟩)
  have hX_a : X a = v₀ := by
    let b_a : OrthonormalBasis (Fin m) ℝ (TangentSpace I (γ a)) :=
      OrthonormalBasis.mk (hfo a (hKJ haK))
        ((hfo a (hKJ haK)).linearIndependent.span_eq_top_of_card_eq_finrank'
          (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) (γ a)])).ge
    change ∑ j : Fin m, c a j • f j a = v₀
    rw [hc_a]
    have hrepr := b_a.sum_repr' v₀
    have hba (j : Fin m) : b_a j = f j a := by simp [b_a]
    simpa only [c₀, hba, real_inner_comm v₀] using hrepr
  have hX_ode (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) :
      alongCurve (leviCivitaConnection I M) γ X t +
        ∑ i : Fin k, ⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0 := by
    have htJ : t ∈ J := hKJ ⟨ht.1.le, ht.2.le⟩
    have htK : t ∈ K := ⟨ht.1.le, ht.2.le⟩
    let b_t : OrthonormalBasis (Fin m) ℝ (TangentSpace I (γ t)) :=
      OrthonormalBasis.mk (hfo t htJ)
        ((hfo t htJ).linearIndependent.span_eq_top_of_card_eq_finrank'
          (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) (γ t)])).ge
    have hbt_eq (l : Fin m) : b_t l = f l t := by simp [b_t]
    have hf_coord (j : Fin m) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (f j) (γ t)) t :=
      TauCeti.Manifold.differentiableAt_sectionCoord γ (f j)
        (((hfs j).contMDiffAt (isOpen_Ioo.mem_nhds htJ)).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hterm_coord (j : Fin m) :
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun s ↦ c s j • f j s) (γ t)) t := by
      rw [sectionCoord_fun_smul]
      exact ((contDiff_pi.mp hc_smooth j).differentiable (by simp) t).smul (hf_coord j)
    have hDX : alongCurve (leviCivitaConnection I M) γ X t =
        ∑ j : Fin m, (deriv (fun s ↦ c s j) t • f j t +
          c t j • alongCurve (leviCivitaConnection I M) γ (f j) t) := by
      change alongCurve (leviCivitaConnection I M) γ (fun s ↦ ∑ j : Fin m, c s j • f j s) t = _
      rw [alongCurve_sum (leviCivitaConnection I M) γ Finset.univ _ (fun j _ ↦ hterm_coord j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact alongCurve_smul (leviCivitaConnection I M) γ (f j) (fun s ↦ c s j)
        ((contDiff_pi.mp hc_smooth j).differentiable (by simp) t) (hf_coord j)
    have hc_j_deriv (l : Fin m) : deriv (fun s ↦ c s l) t = A t (c t) l := by
      have hd := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m ↦ ℝ) l).hasFDerivAt.comp_hasDerivAt t (hc_deriv t)
      exact hd.deriv
    have hA_val (l : Fin m) : A t (c t) l = ∑ j : Fin m, coeff t l j * c t j := by
      have hpi : piL (fun l ↦ ∑ j : Fin m,
            g l j t • ContinuousLinearMap.proj (R := ℝ) j) (c t) l =
          ∑ j : Fin m, g l j t * c t j := by
        change (ContinuousLinearMap.pi fun l ↦
          ∑ j : Fin m, g l j t • ContinuousLinearMap.proj (R := ℝ) j) (c t) l = _
        simp
      have hAe : A t (c t) l = piL (fun l ↦
          ∑ j : Fin m, g l j t • ContinuousLinearMap.proj (R := ℝ) j) (c t) l := rfl
      rw [hAe, hpi]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hg_eq l j t htK).eq_of_nhds]
    rw [← b_t.sum_repr' (_ + _)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    suffices hzero : ⟪b_t l, alongCurve (leviCivitaConnection I M) γ X t +
        ∑ i : Fin k, ⟪X t,
          alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t⟫_ℝ = 0 by
      rw [hzero, zero_smul]
    rw [hbt_eq l, inner_add_right, hDX, inner_sum, inner_sum]
    have horth := orthonormal_iff_ite.mp (hfo t htJ)
    have hsum1 : ∑ j : Fin m, ⟪f l t, deriv (fun s ↦ c s j) t • f j t +
        c t j • alongCurve (leviCivitaConnection I M) γ (f j) t⟫_ℝ =
        deriv (fun s ↦ c s l) t +
          ∑ j : Fin m, c t j * ⟪alongCurve (leviCivitaConnection I M) γ (f j) t, f l t⟫_ℝ := by
      simp only [inner_add_right, real_inner_smul_right, horth, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        real_inner_comm (f l t)]
    have hsum2 :
        ∑ i : Fin k, ⟪f l t, ⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t⟫_ℝ =
        ∑ j : Fin m, c t j * ∑ i : Fin k,
          ⟪f j t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ * ⟪U i t, f l t⟫_ℝ := by
      simp only [real_inner_smul_right, X, sum_inner, real_inner_smul_left, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (f l t) (U i t)]
      ring
    rw [hsum1, hsum2, hc_j_deriv l, hA_val l]
    simp only [coeff, neg_add_rev, add_mul, neg_mul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    have h1 : ∀ a b c d : ℝ, a + b + c + d = (b + c) + (a + d) := fun _ _ _ _ ↦ by ring
    rw [h1]
    have hbc : -∑ x : Fin m, ⟪alongCurve (leviCivitaConnection I M) γ (f x) t, f l t⟫_ℝ * c t x +
        ∑ j : Fin m, c t j * ⟪alongCurve (leviCivitaConnection I M) γ (f j) t, f l t⟫_ℝ = 0 := by
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have had : -∑ x : Fin m, (∑ i : Fin k,
        ⟪f x t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ * ⟪U i t, f l t⟫_ℝ) * c t x +
        ∑ j : Fin m, c t j * ∑ i : Fin k,
          ⟪f j t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ * ⟪U i t, f l t⟫_ℝ = 0 := by
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hbc, had, zero_add]
  have hX_orth (t : ℝ) (ht : t ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) : X t ∈ orthoComplSpan U t := by
    rw [mem_orthoComplSpan_iff]
    have hderiv (s : ℝ) (hs : s ∈ Ioo (t₀ - δ / 2) (t₀ + δ / 2)) (i : Fin k) :
        HasDerivAt (fun r ↦ ⟪X r, U i r⟫_ℝ) 0 s := by
      have hXs : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ X (γ s)) s :=
        TauCeti.Manifold.differentiableAt_sectionCoord γ X
          ((hX_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s))
      have hd := (isMetricCompatible_leviCivitaConnection (I := I)
        (M := M)).hasDerivAt_inner_alongCurve
          (hγ.mdifferentiable (by simp) s) hXs ((hUs i).differentiableAt_sectionCoord s)
      refine hd.congr_deriv ?_
      have hode_s := hX_ode s hs
      have hinner := congrArg (fun v ↦ ⟪v, U i s⟫_ℝ) hode_s
      rw [inner_add_left, inner_zero_left, sum_inner] at hinner
      have horthU :
          ∑ j : Fin k, ⟪⟪X s, alongCurve (leviCivitaConnection I M) γ (U j) s⟫_ℝ • U j s,
              U i s⟫_ℝ = ⟪X s, alongCurve (leviCivitaConnection I M) γ (U i) s⟫_ℝ := by
        simp only [real_inner_smul_left, orthonormal_iff_ite.mp (hUo s), mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [horthU] at hinner
      exact hinner
    intro i
    have hconv : Convex ℝ (Ioo (t₀ - δ / 2) (t₀ + δ / 2)) := convex_Ioo _ _
    have h0 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hderiv s hs i).hasDerivWithinAt) (C := 0) (fun _ _ ↦ by simp) ha ht
    have heq : ⟪X t, U i t⟫_ℝ = ⟪X a, U i a⟫_ℝ := by
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
      exact h0
    rw [real_inner_comm, heq, hX_a, real_inner_comm]
    exact (mem_orthoComplSpan_iff U).mp hv₀ i
  exact ⟨X, hX_smooth, hX_a, hX_orth, hX_ode⟩

/-- **Unique local parallel sections agree on overlaps**: if `X₁, X₂` are `C^∞` on open
intervals `s₁, s₂` solving the induced-parallel ODE in `orthoComplSpan U` and agree at
`a ∈ s₁ ∩ s₂`, then they agree on `s₁ ∩ s₂`. -/
private theorem eqOn_local_parallelSection_orthoComplSpan {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    {s₁ s₂ : Set ℝ} (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂)
    (hconn : IsPreconnected (s₁ ∩ s₂))
    {X₁ X₂ : ∀ t : ℝ, TangentSpace I (γ t)}
    (hX₁s : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X₁ t)) s₁)
    (hX₂s : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X₂ t)) s₂)
    (hX₁o : ∀ t ∈ s₁, X₁ t ∈ orthoComplSpan U t)
    (hX₂o : ∀ t ∈ s₂, X₂ t ∈ orthoComplSpan U t)
    (hX₁p : ∀ t ∈ s₁, alongCurve (leviCivitaConnection I M) γ X₁ t +
      ∑ i : Fin k, ⟪X₁ t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0)
    (hX₂p : ∀ t ∈ s₂, alongCurve (leviCivitaConnection I M) γ X₂ t +
      ∑ i : Fin k, ⟪X₂ t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0)
    {a b : ℝ} (ha : a ∈ s₁ ∩ s₂) (hb : b ∈ s₁ ∩ s₂) (hab : X₁ a = X₂ a) :
    X₁ b = X₂ b := by
  have hderiv (t : ℝ) (ht : t ∈ s₁ ∩ s₂) :
      HasDerivWithinAt (fun r ↦ ⟪X₁ r - X₂ r, X₁ r - X₂ r⟫_ℝ) 0 (s₁ ∩ s₂) t := by
    have hX₁c : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ X₁ (γ t)) t :=
      TauCeti.Manifold.differentiableAt_sectionCoord γ X₁
        ((hX₁s.contMDiffAt (hs₁.mem_nhds ht.1)).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hX₂c : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ X₂ (γ t)) t :=
      TauCeti.Manifold.differentiableAt_sectionCoord γ X₂
        ((hX₂s.contMDiffAt (hs₂.mem_nhds ht.2)).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hdiffc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ X₁ r - X₂ r) (γ t)) t := by
      rw [sectionCoord_fun_sub]
      exact hX₁c.sub hX₂c
    have hd := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).hasDerivAt_inner_alongCurve
        (hγ.mdifferentiable (by simp) t) hdiffc hdiffc
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    have hDdiff : alongCurve (leviCivitaConnection I M) γ (fun r ↦ X₁ r - X₂ r) t =
        alongCurve (leviCivitaConnection I M) γ X₁ t -
          alongCurve (leviCivitaConnection I M) γ X₂ t :=
      alongCurve_sub (leviCivitaConnection I M) γ X₁ X₂ hX₁c hX₂c
    have hD_eq : alongCurve (leviCivitaConnection I M) γ (fun r ↦ X₁ r - X₂ r) t =
        -∑ i : Fin k, ⟪X₁ t - X₂ t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t := by
      rw [hDdiff, eq_neg_of_add_eq_zero_left (hX₁p t ht.1),
        eq_neg_of_add_eq_zero_left (hX₂p t ht.2), neg_sub_neg, ← neg_sub]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sub_left, sub_smul]
    have horth_diff : X₁ t - X₂ t ∈ orthoComplSpan U t :=
      (orthoComplSpan U t).sub_mem (hX₁o t ht.1) (hX₂o t ht.2)
    have hzero : ⟪alongCurve (leviCivitaConnection I M) γ (fun r ↦ X₁ r - X₂ r) t,
        X₁ t - X₂ t⟫_ℝ = 0 := by
      rw [hD_eq, inner_neg_left, sum_inner]
      simp only [real_inner_smul_left]
      have hUi (i : Fin k) : ⟪U i t, X₁ t - X₂ t⟫_ℝ = 0 :=
        (mem_orthoComplSpan_iff U).mp horth_diff i
      simp [hUi]
    have hzero' : ⟪X₁ t - X₂ t,
        alongCurve (leviCivitaConnection I M) γ (fun r ↦ X₁ r - X₂ r) t⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hzero
    rw [hzero, hzero', add_zero]
  have hconv : Convex ℝ (s₁ ∩ s₂) := Real.convex_iff_isPreconnected.mpr hconn
  have h0 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (C := 0)
    (fun _ _ ↦ by simp) ha hb
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
  rw [hab, sub_self, inner_zero_left, inner_self_eq_zero, sub_eq_zero] at h0
  exact h0

private theorem exists_parallelSection_orthoComplSpan_on_Ioo {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (R : ℝ) (_hR : 0 < R) (v₀ : TangentSpace I (γ 0)) (hv₀ : v₀ ∈ orthoComplSpan U 0) :
    ∃ X : ∀ t : ℝ, TangentSpace I (γ t),
      (ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (X t)) (Ioo (-R) R)) ∧
      X 0 = v₀ ∧
      (∀ t ∈ Ioo (-R) R, X t ∈ orthoComplSpan U t) ∧
      (∀ t ∈ Ioo (-R) R,
        alongCurve (leviCivitaConnection I M) γ X t +
          ∑ i : Fin k, ⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0) := by
  choose δ hδpos hloc using fun t₀ : ℝ ↦
    exists_local_parallelSection_orthoComplSpan hγ hUs hUo t₀
  let Good (r : ℝ) : Prop := 0 < r ∧ ∃ X : ∀ t : ℝ, TangentSpace I (γ t),
    (ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X t)) (Ioo (-r) r)) ∧
    X 0 = v₀ ∧
    (∀ t ∈ Ioo (-r) r, X t ∈ orthoComplSpan U t) ∧
    (∀ t ∈ Ioo (-r) r, alongCurve (leviCivitaConnection I M) γ X t +
      ∑ i : Fin k, ⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0)
  have hpatch : ∀ {s₁ s₂ : Set ℝ}, IsOpen s₁ → IsOpen s₂ →
      IsPreconnected (s₁ ∩ s₂) →
      ∀ {X₁ X₂ : ∀ t : ℝ, TangentSpace I (γ t)},
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X₁ t)) s₁ →
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X₂ t)) s₂ →
      (∀ t ∈ s₁, X₁ t ∈ orthoComplSpan U t) →
      (∀ t ∈ s₂, X₂ t ∈ orthoComplSpan U t) →
      (∀ t ∈ s₁, alongCurve (leviCivitaConnection I M) γ X₁ t +
        ∑ i : Fin k, ⟪X₁ t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0) →
      (∀ t ∈ s₂, alongCurve (leviCivitaConnection I M) γ X₂ t +
        ∑ i : Fin k, ⟪X₂ t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0) →
      (∃ a ∈ s₁ ∩ s₂, X₁ a = X₂ a) →
      ∃ X : ∀ t : ℝ, TangentSpace I (γ t),
        (∀ t ∈ s₁, X t = X₁ t) ∧ (∀ t ∈ s₂, X t = X₂ t) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (X t)) (s₁ ∪ s₂) ∧
        (∀ t ∈ s₁ ∪ s₂, X t ∈ orthoComplSpan U t) ∧
        (∀ t ∈ s₁ ∪ s₂, alongCurve (leviCivitaConnection I M) γ X t +
          ∑ i : Fin k, ⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0) := by
    classical
    intro s₁ s₂ hs₁ hs₂ hconn X₁ X₂ hX₁s hX₂s hX₁o hX₂o hX₁p hX₂p ⟨a, ha, hab⟩
    have heq_on : ∀ t ∈ s₁ ∩ s₂, X₁ t = X₂ t := fun t ht ↦
      eqOn_local_parallelSection_orthoComplSpan hγ hs₁ hs₂ hconn hX₁s hX₂s
        hX₁o hX₂o hX₁p hX₂p ha ht hab
    let X : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ if t ∈ s₁ then X₁ t else X₂ t
    have hXs₁ : ∀ t ∈ s₁, X t = X₁ t := fun t ht ↦ ite_eq_left ht
    have hXs₂ : ∀ t ∈ s₂, X t = X₂ t := fun t ht ↦ by
      by_cases ht₁ : t ∈ s₁
      · exact (ite_eq_left ht₁).trans (heq_on t ⟨ht₁, ht⟩)
      · exact ite_eq_right ht₁
    have hXsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (X t)) (s₁ ∪ s₂) := by
      intro t ht
      rcases ht with ht₁ | ht₂
      · refine ((hX₁s.contMDiffAt (hs₁.mem_nhds ht₁)).congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [hs₁.mem_nhds ht₁] with r hr
        exact congrArg (fun v : TangentSpace I (γ r) ↦ TotalSpace.mk' E (γ r) v) (hXs₁ r hr)
      · refine ((hX₂s.contMDiffAt (hs₂.mem_nhds ht₂)).congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [hs₂.mem_nhds ht₂] with r hr
        exact congrArg (fun v : TangentSpace I (γ r) ↦ TotalSpace.mk' E (γ r) v) (hXs₂ r hr)
    have hXorth : ∀ t ∈ s₁ ∪ s₂, X t ∈ orthoComplSpan U t := fun t ht ↦ by
      rcases ht with ht₁ | ht₂
      · rw [hXs₁ t ht₁]; exact hX₁o t ht₁
      · rw [hXs₂ t ht₂]; exact hX₂o t ht₂
    have hXode : ∀ t ∈ s₁ ∪ s₂, alongCurve (leviCivitaConnection I M) γ X t +
        ∑ i : Fin k, ⟪X t, alongCurve (leviCivitaConnection I M) γ (U i) t⟫_ℝ • U i t = 0 := by
      intro t ht
      have hcongr_D (u : Set ℝ) (hu : IsOpen u) (ht_u : t ∈ u) (Y : ∀ r, TangentSpace I (γ r))
          (hXY : ∀ r ∈ u, X r = Y r) :
          alongCurve (leviCivitaConnection I M) γ X t =
            alongCurve (leviCivitaConnection I M) γ Y t := by
        have hloc_nhds : sectionCoord ℝ (F := E) γ X (γ t) =ᶠ[𝓝 t]
            sectionCoord ℝ (F := E) γ Y (γ t) := by
          filter_upwards [hu.mem_nhds ht_u] with r hr
          simp [sectionCoord_apply, hXY r hr]
        have hloc_eq : sectionCoord ℝ (F := E) γ X (γ t) =ᶠ[𝓝[univ] t]
            sectionCoord ℝ (F := E) γ Y (γ t) := by
          rwa [nhdsWithin_univ]
        have hat : sectionCoord ℝ (F := E) γ X (γ t) t = sectionCoord ℝ (F := E) γ Y (γ t) t :=
          hloc_nhds.eq_of_nhds
        rw [alongCurve_apply, alongCurveInChartWithin_apply, alongCurve_apply,
          alongCurveInChartWithin_apply, hloc_eq.derivWithin_eq hat, hat]
      rcases ht with ht₁ | ht₂
      · rw [hcongr_D s₁ hs₁ ht₁ X₁ hXs₁, hXs₁ t ht₁]
        exact hX₁p t ht₁
      · rw [hcongr_D s₂ hs₂ ht₂ X₂ hXs₂, hXs₂ t ht₂]
        exact hX₂p t ht₂
    exact ⟨X, hXs₁, hXs₂, hXsmooth, hXorth, hXode⟩
  let S : Set ℝ := {r : ℝ | r ≤ R + 1 ∧ Good r}
  have hS0 : min (δ 0 / 2) (R + 1) ∈ S := by
    refine ⟨min_le_right _ _, lt_min (half_pos (hδpos 0)) (by linarith), ?_⟩
    have h0mem : (0 : ℝ) ∈ Ioo (0 - δ 0) (0 + δ 0) := ⟨by linarith [hδpos 0], by linarith [hδpos 0]⟩
    obtain ⟨X, hXs, hX0, hXo, hXp⟩ := hloc 0 0 h0mem v₀ hv₀
    have hsub : Ioo (-min (δ 0 / 2) (R + 1)) (min (δ 0 / 2) (R + 1)) ⊆ Ioo (0 - δ 0) (0 + δ 0) :=
      fun t ht ↦ ⟨by linarith [ht.1, min_le_left (δ 0 / 2) (R + 1), hδpos 0],
        by linarith [ht.2, min_le_left (δ 0 / 2) (R + 1), hδpos 0]⟩
    exact ⟨X, hXs.mono hsub, hX0, fun t ht ↦ hXo t (hsub ht), fun t ht ↦ hXp t (hsub ht)⟩
  have hSbdd : BddAbove S := ⟨R + 1, fun _ hr ↦ hr.1⟩
  let r₀ := sSup S
  have hr₀_pos : 0 < r₀ :=
    lt_of_lt_of_le (lt_min (half_pos (hδpos 0)) (by linarith)) (le_csSup hSbdd hS0)
  have hr₀_le : r₀ ≤ R + 1 := csSup_le ⟨_, hS0⟩ fun _ hr ↦ hr.1
  have hr₀_gt : R < r₀ := by
    by_contra hle
    push Not at hle
    have hr₀_lt : r₀ < R + 1 := by linarith
    let ε := min (δ r₀ / 2) (min (δ (-r₀) / 2) (min (r₀ / 2) ((R + 1 - r₀) / 2)))
    have hε : 0 < ε := lt_min (half_pos (hδpos r₀))
      (lt_min (half_pos (hδpos (-r₀))) (lt_min (half_pos hr₀_pos) (half_pos (sub_pos.mpr hr₀_lt))))
    obtain ⟨r, hrS, hr_gt⟩ := exists_lt_of_lt_csSup ⟨_, hS0⟩ (sub_lt_self r₀ hε)
    have hr_le : r ≤ r₀ := le_csSup hSbdd hrS
    obtain ⟨hrpos, X, hXs, hX0, hXo, hXp⟩ := hrS.2
    have hε1 : ε ≤ δ r₀ / 2 := min_le_left _ _
    have hε2 : ε ≤ δ (-r₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε3 : ε ≤ r₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε4 : ε ≤ (R + 1 - r₀) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let a₁ := max 0 (r - ε / 2)
    have ha₁_in_r : a₁ ∈ Ioo (-r) r := by
      have ha₁_lt : a₁ < r := max_lt hrpos (by linarith)
      have ha₁_gt : -r < a₁ := lt_of_lt_of_le (neg_lt_zero.mpr hrpos) (le_max_left 0 _)
      exact ⟨ha₁_gt, ha₁_lt⟩
    have ha₁_in_pos : a₁ ∈ Ioo (r₀ - δ r₀) (r₀ + δ r₀) := by
      have hlo : r₀ - δ r₀ < a₁ := by
        have : r₀ - δ r₀ < r - ε / 2 := by linarith [hδpos r₀]
        exact lt_of_lt_of_le this (le_max_right 0 _)
      have hhi : a₁ < r₀ + δ r₀ :=
        max_lt (by linarith [hr₀_pos, hδpos r₀]) (by linarith [hr_le, hδpos r₀])
      exact ⟨hlo, hhi⟩
    obtain ⟨X₁, hX₁s, hX₁a, hX₁o, hX₁p⟩ := hloc r₀ a₁ ha₁_in_pos (X a₁) (hXo a₁ ha₁_in_r)
    have hconn₁ : IsPreconnected (Ioo (-r) r ∩ Ioo (r₀ - δ r₀) (r₀ + δ r₀)) := by
      rw [Ioo_inter_Ioo]
      exact isPreconnected_Ioo
    obtain ⟨Y₁, hY₁_r, _, hY₁s, hY₁o, hY₁p⟩ := hpatch isOpen_Ioo isOpen_Ioo hconn₁
      hXs hX₁s hXo hX₁o hXp hX₁p ⟨a₁, ⟨ha₁_in_r, ha₁_in_pos⟩, hX₁a.symm⟩
    let a₂ := min 0 (-r + ε / 2)
    have ha₂_in_r : a₂ ∈ Ioo (-r) r :=
      ⟨lt_min (neg_lt_zero.mpr hrpos) (by linarith),
        lt_of_le_of_lt (min_le_left 0 _) hrpos⟩
    have ha₂_in_neg : a₂ ∈ Ioo (-r₀ - δ (-r₀)) (-r₀ + δ (-r₀)) := by
      have hlo : -r₀ - δ (-r₀) < a₂ :=
        lt_min (by linarith [hr₀_pos, hδpos (-r₀)]) (by linarith [hr_le, hδpos (-r₀)])
      have hhi : a₂ < -r₀ + δ (-r₀) := by
        have : -r + ε / 2 < -r₀ + δ (-r₀) := by linarith [hδpos (-r₀)]
        exact lt_of_le_of_lt (min_le_right 0 _) this
      exact ⟨hlo, hhi⟩
    obtain ⟨X₂, hX₂s, hX₂a, hX₂o, hX₂p⟩ :=
      hloc (-r₀) a₂ ha₂_in_neg (Y₁ a₂) (hY₁o a₂ (Or.inl ha₂_in_r))
    have hconn₂ : IsPreconnected ((Ioo (-r) r ∪ Ioo (r₀ - δ r₀) (r₀ + δ r₀)) ∩
        Ioo (-r₀ - δ (-r₀)) (-r₀ + δ (-r₀))) := by
      have hsub_u : Ioo (-r) r ∪ Ioo (r₀ - δ r₀) (r₀ + δ r₀) =
          Ioo (min (-r) (r₀ - δ r₀)) (r₀ + δ r₀) := by
        ext t
        simp only [mem_union, mem_Ioo, min_lt_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨Or.inl h1, h2.trans_le (by linarith [hδpos r₀])⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · rcases lt_or_ge t r with htr | hrt
            · exact Or.inl ⟨h1, htr⟩
            · exact Or.inr ⟨by linarith [hδpos r₀], h2⟩
          · exact Or.inr ⟨h1, h2⟩
      rw [hsub_u, Ioo_inter_Ioo]
      exact isPreconnected_Ioo
    obtain ⟨Y₂, hY₂_1, _, hY₂s, hY₂o, hY₂p⟩ := hpatch (isOpen_Ioo.union isOpen_Ioo) isOpen_Ioo
      hconn₂ hY₁s hX₂s hY₁o hX₂o hY₁p hX₂p ⟨a₂, ⟨Or.inl ha₂_in_r, ha₂_in_neg⟩, hX₂a.symm⟩
    let r' := r₀ + ε
    have hr'_sub : Ioo (-r') r' ⊆
        (Ioo (-r) r ∪ Ioo (r₀ - δ r₀) (r₀ + δ r₀)) ∪ Ioo (-r₀ - δ (-r₀)) (-r₀ + δ (-r₀)) := by
      intro t ht
      rcases le_or_gt t (-r) with htl | htl
      · exact Or.inr ⟨by linarith [ht.1, hδpos (-r₀)], by linarith [hδpos (-r₀)]⟩
      · rcases lt_or_ge t r with htr | htr
        · exact Or.inl (Or.inl ⟨htl, htr⟩)
        · exact Or.inl (Or.inr ⟨by linarith [hδpos r₀], by linarith [ht.2, hδpos r₀]⟩)
    have hr'S : r' ∈ S := by
      refine ⟨by linarith, by linarith, ?_⟩
      refine ⟨Y₂, hY₂s.mono hr'_sub, ?_, fun t ht ↦ hY₂o t (hr'_sub ht),
        fun t ht ↦ hY₂p t (hr'_sub ht)⟩
      have h0in : (0 : ℝ) ∈ Ioo (-r) r ∪ Ioo (r₀ - δ r₀) (r₀ + δ r₀) :=
        Or.inl ⟨neg_lt_zero.mpr hrpos, hrpos⟩
      have h0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hrpos, hrpos⟩
      rw [hY₂_1 0 h0in, hY₁_r 0 h0r, hX0]
    linarith [le_csSup hSbdd hr'S]
  obtain ⟨r, hrS, hr_gt⟩ := exists_lt_of_lt_csSup ⟨_, hS0⟩ hr₀_gt
  obtain ⟨_, X, hXs, hX0, hXo, hXp⟩ := hrS.2
  have hsub : Ioo (-R) R ⊆ Ioo (-r) r := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨X, hXs.mono hsub, hX0, fun t ht ↦ hXo t (hsub ht), fun t ht ↦ hXp t (hsub ht)⟩

/-- Helper for `alongCurve` compatibility under shifting the curve parameter `t ↦ t - a`. -/
private theorem alongCurve_shift_sub {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : IsSmoothSectionAlong I γ X)
    (a t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ X t =
      tangentSpaceCast I (γ (a + (t - a))) (γ t)
        (alongCurve (leviCivitaConnection I M)
          (fun s ↦ γ (a + s)) (fun s ↦ X (a + s)) (t - a)) := by
  let γ' : ℝ → M := fun s ↦ γ (a + s)
  let X' : ∀ s : ℝ, TangentSpace I (γ' s) := fun s ↦ X (a + s)
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ' :=
    hγ.comp (contDiff_const.add contDiff_id).contMDiff
  have hX' : IsSmoothSectionAlong I γ' X' := by
    rw [isSmoothSectionAlong_def]
    exact hX.contMDiff.comp (contDiff_const.add contDiff_id).contMDiff
  have hφ : DifferentiableAt ℝ (fun r : ℝ ↦ r - a) t := differentiableAt_id.sub_const a
  have hγ'd : DifferentiableAt ℝ (extChartAt I (γ' (t - a)) ∘ γ') (t - a) :=
    ((mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ' (t - a)))).comp (t - a)
      (hγ'.mdifferentiable (by simp) (t - a))).differentiableAt
  have hX'd : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ' X' (γ' (t - a))) (t - a) :=
    hX'.differentiableAt_sectionCoord (t - a)
  have hc := alongCurve_comp (leviCivitaConnection I M) γ' X' (fun r ↦ r - a) hφ hγ'd hX'd
  rw [show deriv (fun r : ℝ ↦ r - a) t = 1 from ((hasDerivAt_id t).sub_const a).deriv,
    one_smul] at hc
  have hsame : ∀ r, TotalSpace.mk' E ((γ' ∘ fun s ↦ s - a) r) (X' (r - a)) =
      TotalSpace.mk' E (γ r) (X r) := fun r ↦ by
    have hadd : a + (r - a) = r := add_sub_cancel a r
    exact TotalSpace.ext (congrArg γ hadd) (by
      have hheq : ∀ (s₁ s₂ : ℝ) (hs : s₁ = s₂), HEq (X s₁) (X s₂) := by
        rintro s₁ s₂ rfl; exact HEq.rfl
      exact hheq (a + (r - a)) r hadd)
  have hγeq : (γ' ∘ fun s ↦ s - a) = γ := funext fun r ↦ by simp [γ']
  have hsc : sectionCoord ℝ (F := E) (γ' ∘ fun s ↦ s - a) (fun r ↦ X' (r - a)) (γ t) =
      sectionCoord ℝ (F := E) γ X (γ t) := funext fun r ↦ by
    rw [sectionCoord_apply, sectionCoord_apply]
    exact congrArg (fun z : TangentBundle I M ↦
      (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ z.proj z.2) (hsame r)
  have hpt : γ' (t - a) = γ t := by simp [γ']
  have htot : TotalSpace.mk' E (γ t) (alongCurve (leviCivitaConnection I M) γ X t) =
      TotalSpace.mk' E (γ' (t - a)) (alongCurve (leviCivitaConnection I M) γ' X' (t - a)) := by
    rw [← hc]
    have hD_eq : ∀ (p q : M) (hpq : p = q) (sc1 sc2 : ℝ → E) (g1 g2 : ℝ → M),
        sc1 = sc2 → g1 = g2 →
        TotalSpace.mk' E p ((trivializationAt E (TangentSpace I) p).symmL ℝ p
          (derivWithin sc1 univ t +
            christoffelMap (Module.finBasis ℝ E)
              ((leviCivitaConnection I M).isCovariantDerivativeOn
                (s := (trivializationAt E (TangentSpace I) p).baseSet)) p
              (sc1 t) (derivWithin (extChartAt I p ∘ g1) univ t))) =
        TotalSpace.mk' E q ((trivializationAt E (TangentSpace I) q).symmL ℝ q
          (derivWithin sc2 univ t +
            christoffelMap (Module.finBasis ℝ E)
              ((leviCivitaConnection I M).isCovariantDerivativeOn
                (s := (trivializationAt E (TangentSpace I) q).baseSet)) q
              (sc2 t) (derivWithin (extChartAt I q ∘ g2) univ t))) := by
      rintro p q rfl sc1 sc2 g1 g2 rfl rfl; rfl
    rw [alongCurve_apply, alongCurveInChartWithin_apply, alongCurve_apply,
      alongCurveInChartWithin_apply]
    have hsc' : sectionCoord ℝ (F := E) γ X (γ t) =
        sectionCoord ℝ (F := E) (γ' ∘ fun s ↦ s - a)
          (fun r ↦ X' (r - a)) ((γ' ∘ fun s ↦ s - a) t) := by
      rw [← hsc]
      exact congrArg (sectionCoord ℝ (F := E) (γ' ∘ fun s ↦ s - a) (fun r ↦ X' (r - a))) hpt.symm
    exact hD_eq (γ t) ((γ' ∘ fun r ↦ r - a) t) hpt.symm _ _ _ _ hsc' hγeq.symm
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast hpt _).trans
    (TotalSpace.ext_iff.mp htot).2)

/-- **Global parallel section in `(span U)^⊥`**: for any smooth curve `γ`, any smooth
pointwise-orthonormal tuple `U` along `γ`, any initial parameter `a : ℝ`, and any vector
`v₀ ∈ (span U a)^⊥`, there exists a unique global smooth section `X` along `γ` with `X a = v₀`
that is globally parallel in `orthoComplSpan U`. -/
theorem existsUnique_parallelSection_orthoComplSpan {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (a : ℝ) (v₀ : TangentSpace I (γ a)) (hv₀ : v₀ ∈ orthoComplSpan U a) :
    ∃ X : ∀ t : ℝ, TangentSpace I (γ t),
      IsSmoothSectionAlong I γ X ∧
      X a = v₀ ∧
      IsParallelInDistribution I (orthoComplSpan U) X ∧
      ∀ Y : ∀ t : ℝ, TangentSpace I (γ t),
        IsSmoothSectionAlong I γ Y → Y a = v₀ →
        IsParallelInDistribution I (orthoComplSpan U) Y → ∀ t, Y t = X t := by
  let γ' : ℝ → M := fun s ↦ γ (a + s)
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ' :=
    hγ.comp (contDiff_const.add contDiff_id).contMDiff
  let U' : Fin k → ∀ s : ℝ, TangentSpace I (γ' s) := fun i s ↦ U i (a + s)
  have hUs' (i : Fin k) : IsSmoothSectionAlong I γ' (U' i) := by
    rw [isSmoothSectionAlong_def]
    exact (hUs i).contMDiff.comp (contDiff_const.add contDiff_id).contMDiff
  have hUo' (s : ℝ) : Orthonormal ℝ (fun i ↦ U' i s) := hUo (a + s)
  have hv₀' : tangentSpaceCast I (γ a) (γ' 0) v₀ ∈ orthoComplSpan U' 0 := by
    have hpt0 : γ a = γ' 0 := by simp [γ']
    rw [mem_orthoComplSpan_iff]
    intro i
    have hsub : ∀ (p q : M) (hpq : p = q) (u₁ : TangentSpace I p) (u₂ : TangentSpace I q)
        (v₁ : TangentSpace I p) (v₂ : TangentSpace I q),
        HEq u₁ u₂ → HEq v₁ v₂ → ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ := by
      rintro p q rfl u₁ u₂ v₁ v₂ hu hv
      cases eq_of_heq hu; cases eq_of_heq hv; rfl
    have hUi0 : HEq (U i a) (U' i 0) := by
      have h0 : a = a + 0 := (add_zero a).symm
      exact h0 ▸ HEq.rfl
    have heq := hsub (γ a) (γ' 0) hpt0 (U i a) (U' i 0) v₀
      (tangentSpaceCast I (γ a) (γ' 0) v₀) hUi0 (TauCeti.heq_tangentSpaceCast hpt0 v₀)
    rw [← heq]
    exact (mem_orthoComplSpan_iff U).mp hv₀ i
  have hN (n : ℕ) : ∃ Xn : ∀ s : ℝ, TangentSpace I (γ' s),
      (ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun s ↦ TotalSpace.mk' E (γ' s) (Xn s)) (Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))) ∧
      Xn 0 = tangentSpaceCast I (γ a) (γ' 0) v₀ ∧
      (∀ s ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ), Xn s ∈ orthoComplSpan U' s) ∧
      (∀ s ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ),
        alongCurve (leviCivitaConnection I M) γ' Xn s +
          ∑ i : Fin k, ⟪Xn s, alongCurve (leviCivitaConnection I M) γ' (U' i) s⟫_ℝ • U' i s = 0) :=
    exists_parallelSection_orthoComplSpan_on_Ioo hγ' hUs' hUo' (n + 1 : ℝ) (by positivity) _ hv₀'
  choose Xn hXns hXn0 hXno hXnp using hN
  let X' : ∀ s : ℝ, TangentSpace I (γ' s) := fun s ↦ Xn (Nat.ceil |s|) s
  have hXn_agree (n m : ℕ) (hnm : n ≤ m) {s : ℝ} (hs : s ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ)) :
      Xn n s = Xn m s := by
    have hs_m : s ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) := by
      have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h0_n : (0 : ℝ) ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := ⟨by linarith, by linarith⟩
    have h0_m : (0 : ℝ) ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) := ⟨by linarith, by linarith⟩
    have hconn : IsPreconnected (Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) ∩
        Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ)) := by
      rw [Ioo_inter_Ioo]
      exact isPreconnected_Ioo
    exact eqOn_local_parallelSection_orthoComplSpan hγ' isOpen_Ioo isOpen_Ioo hconn
      (hXns n) (hXns m) (hXno n) (hXno m) (hXnp n) (hXnp m) ⟨h0_n, h0_m⟩ ⟨hs, hs_m⟩
      ((hXn0 n).trans (hXn0 m).symm)
  have hX'_eq (n : ℕ) {s : ℝ} (hs : s ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ)) : X' s = Xn n s := by
    let m := max n (Nat.ceil |s|)
    have hs_c : s ∈ Ioo (-((Nat.ceil |s| : ℕ) + 1 : ℝ)) ((Nat.ceil |s| : ℕ) + 1 : ℝ) := by
      have hle : |s| ≤ (Nat.ceil |s| : ℝ) := Nat.le_ceil |s|
      rw [mem_Ioo]
      constructor <;> linarith [neg_abs_le s, le_abs_self s]
    exact (hXn_agree (Nat.ceil |s|) m (le_max_right _ _) hs_c).trans
      (hXn_agree n m (le_max_left _ _) hs).symm
  have hX'_smooth : IsSmoothSectionAlong I γ' X' := by
    rw [isSmoothSectionAlong_def]
    intro s
    let n := Nat.ceil |s|
    have hs : s ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
      have hle : |s| ≤ (n : ℝ) := Nat.le_ceil |s|
      exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    refine (((hXns n).contMDiffAt (isOpen_Ioo.mem_nhds hs)).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact congrArg (fun v : TangentSpace I (γ' r) ↦ TotalSpace.mk' E (γ' r) v) (hX'_eq n hr)
  let X : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦
    tangentSpaceCast I (γ' (t - a)) (γ t) (X' (t - a))
  have hX_eq (t : ℝ) :
      TotalSpace.mk' E (γ t) (X t) = TotalSpace.mk' E (γ' (t - a)) (X' (t - a)) := by
    have hpt : γ' (t - a) = γ t := by simp [γ']
    exact TotalSpace.ext hpt.symm (TauCeti.heq_tangentSpaceCast hpt (X' (t - a)))
  have hX_smooth : IsSmoothSectionAlong I γ X := by
    rw [isSmoothSectionAlong_def]
    have hcomp : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ' (t - a)) (X' (t - a))) :=
      hX'_smooth.contMDiff.comp (contDiff_id.sub contDiff_const).contMDiff
    exact hcomp.congr fun t ↦ hX_eq t
  have hX_a : X a = v₀ := by
    have h0 : X' 0 = tangentSpaceCast I (γ a) (γ' 0) v₀ := by
      rw [hX'_eq 0 (by simp), hXn0 0]
    have hpt0 : γ a = γ' 0 := by simp [γ']
    have heq : TotalSpace.mk' E (γ a) (X a) = TotalSpace.mk' E (γ a) v₀ := by
      calc TotalSpace.mk' E (γ a) (X a) = TotalSpace.mk' E (γ' (a - a)) (X' (a - a)) := hX_eq a
        _ = TotalSpace.mk' E (γ' 0) (X' 0) := by
          have : a - a = 0 := sub_self a
          rw [this]
        _ = TotalSpace.mk' E (γ a) v₀ := TotalSpace.ext hpt0.symm
          ((heq_of_eq h0).trans (TauCeti.heq_tangentSpaceCast hpt0 v₀).symm)
    exact eq_of_heq (TotalSpace.ext_iff.mp heq).2
  have hX_orth (t : ℝ) : X t ∈ orthoComplSpan U t := by
    rw [mem_orthoComplSpan_iff]
    intro i
    have hmem_s :
        t - a ∈ Ioo (-((Nat.ceil |t - a| : ℕ) + 1 : ℝ)) ((Nat.ceil |t - a| : ℕ) + 1 : ℝ) := by
      have hle : |t - a| ≤ (Nat.ceil |t - a| : ℝ) := Nat.le_ceil _
      exact ⟨by linarith [neg_abs_le (t - a)], by linarith [le_abs_self (t - a)]⟩
    have ht_n := hX'_eq (Nat.ceil |t - a|) hmem_s
    have hmem := hXno (Nat.ceil |t - a|) (t - a) hmem_s
    rw [← ht_n, mem_orthoComplSpan_iff] at hmem
    have hpt : γ' (t - a) = γ t := by simp [γ']
    have hX_eq' : HEq (X t) (X' (t - a)) := (TotalSpace.ext_iff.mp (hX_eq t)).2
    have hsub : ∀ (p q : M) (hpq : p = q) (u₁ : TangentSpace I p) (u₂ : TangentSpace I q)
        (v₁ : TangentSpace I p) (v₂ : TangentSpace I q),
        HEq u₁ u₂ → HEq v₁ v₂ → ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ := by
      rintro p q rfl u₁ u₂ v₁ v₂ hu hv
      cases eq_of_heq hu
      cases eq_of_heq hv
      rfl
    have hUi_heq : HEq (U i t) (U' i (t - a)) := by
      have hadd : t = a + (t - a) := (add_sub_cancel a t).symm
      have hheq : ∀ (s₁ s₂ : ℝ) (hs : s₁ = s₂), HEq (U i s₁) (U i s₂) := by
        rintro s₁ s₂ rfl; exact HEq.rfl
      exact hheq t (a + (t - a)) hadd
    have heq_inner := hsub (γ t) (γ' (t - a)) hpt.symm (U i t) (U' i (t - a)) (X t) (X' (t - a))
      hUi_heq hX_eq'
    rw [heq_inner]
    exact hmem i
  have hX_par : IsParallelInDistribution I (orthoComplSpan U) X := by
    rw [isParallelInDistribution_def]
    refine ⟨hX_orth, fun t ↦ ?_⟩
    rw [inducedCovDeriv_orthoComplSpan_eq_zero_iff hUs hUo hX_smooth hX_orth t]
    have hcompX : alongCurve (leviCivitaConnection I M) γ X t =
        tangentSpaceCast I (γ' (t - a)) (γ t)
          (alongCurve (leviCivitaConnection I M) γ' X' (t - a)) := by
      have h1 := alongCurve_shift_sub hγ hX_smooth a t
      have h_eq : (fun s ↦ X (a + s)) = X' := funext fun s ↦ by
        have htot : TotalSpace.mk' E (γ (a + s)) (X (a + s)) =
            TotalSpace.mk' E (γ' s) (X' s) := by
          rw [hX_eq (a + s)]
          have : a + s - a = s := add_sub_cancel_left a s
          rw [this]
        exact eq_of_heq (TotalSpace.ext_iff.mp htot).2
      have h_eq_d : alongCurve (leviCivitaConnection I M) (fun s ↦ γ (a + s))
            (fun s ↦ X (a + s)) (t - a) =
          alongCurve (leviCivitaConnection I M) γ' X' (t - a) := by
        rw [h_eq]
      rw [h1, h_eq_d]
    have hcompU (i : Fin k) : alongCurve (leviCivitaConnection I M) γ (U i) t =
        tangentSpaceCast I (γ' (t - a)) (γ t)
          (alongCurve (leviCivitaConnection I M) γ' (U' i) (t - a)) :=
      alongCurve_shift_sub hγ (hUs i) a t
    have hmem_t :
        t - a ∈ Ioo (-((Nat.ceil |t - a| : ℕ) + 1 : ℝ)) ((Nat.ceil |t - a| : ℕ) + 1 : ℝ) := by
      have hle : |t - a| ≤ (Nat.ceil |t - a| : ℝ) := Nat.le_ceil _
      exact ⟨by linarith [neg_abs_le (t - a)], by linarith [le_abs_self (t - a)]⟩
    have hode_t := hXnp (Nat.ceil |t - a|) (t - a) hmem_t
    have hloc_D : alongCurve (leviCivitaConnection I M) γ' (Xn (Nat.ceil |t - a|)) (t - a) =
        alongCurve (leviCivitaConnection I M) γ' X' (t - a) := by
      have hloc_nhds : sectionCoord ℝ (F := E) γ' (Xn (Nat.ceil |t - a|)) (γ' (t - a)) =ᶠ[𝓝 (t - a)]
          sectionCoord ℝ (F := E) γ' X' (γ' (t - a)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem_t] with r hr
        simp [sectionCoord_apply, hX'_eq (Nat.ceil |t - a|) hr]
      have hloc_eq :
          sectionCoord ℝ (F := E) γ' (Xn (Nat.ceil |t - a|)) (γ' (t - a)) =ᶠ[𝓝[univ] (t - a)]
            sectionCoord ℝ (F := E) γ' X' (γ' (t - a)) := by
        rwa [nhdsWithin_univ]
      have hat : sectionCoord ℝ (F := E) γ' (Xn (Nat.ceil |t - a|)) (γ' (t - a)) (t - a) =
          sectionCoord ℝ (F := E) γ' X' (γ' (t - a)) (t - a) := hloc_nhds.eq_of_nhds
      rw [alongCurve_apply, alongCurveInChartWithin_apply, alongCurve_apply,
        alongCurveInChartWithin_apply, hloc_eq.derivWithin_eq hat, hat]
    rw [hloc_D, ← hX'_eq (Nat.ceil |t - a|) hmem_t] at hode_t
    have hpt : γ' (t - a) = γ t := by simp [γ']
    have hcast_ode := congrArg (tangentSpaceCast I (γ' (t - a)) (γ t)) hode_t
    rw [map_zero, map_add, map_sum, ← hcompX] at hcast_ode
    refine (congrArg (fun v ↦ alongCurve (leviCivitaConnection I M) γ X t + v) ?_).trans hcast_ode
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    have hUi_pt : tangentSpaceCast I (γ' (t - a)) (γ t) (U' i (t - a)) = U i t := by
      have hadd : a + (t - a) = t := add_sub_cancel a t
      have hheq : ∀ (s₁ s₂ : ℝ) (hs : s₁ = s₂), HEq (U i s₁) (U i s₂) := by
        rintro s₁ s₂ rfl; exact HEq.rfl
      exact eq_of_heq ((TauCeti.heq_tangentSpaceCast hpt (U' i (t - a))).trans
        (hheq (a + (t - a)) t hadd))
    rw [hUi_pt]
    congr 1
    have hsub : ∀ (p q : M) (hpq : p = q) (u₁ : TangentSpace I p) (u₂ : TangentSpace I q)
        (v₁ : TangentSpace I p) (v₂ : TangentSpace I q),
        HEq u₁ u₂ → HEq v₁ v₂ → ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ := by
      rintro p q rfl u₁ u₂ v₁ v₂ hu hv
      cases eq_of_heq hu
      cases eq_of_heq hv
      rfl
    have heq1 : HEq (X t) (X' (t - a)) := (TotalSpace.ext_iff.mp (hX_eq t)).2
    have heq2 : HEq (alongCurve (leviCivitaConnection I M) γ (U i) t)
        (alongCurve (leviCivitaConnection I M) γ' (U' i) (t - a)) := by
      rw [hcompU i]
      exact TauCeti.heq_tangentSpaceCast hpt _
    exact hsub (γ t) (γ' (t - a)) hpt.symm _ _ _ _ heq1 heq2
  exact ⟨X, hX_smooth, hX_a, hX_par, fun Y hYs hYa hYp t ↦
    eq_of_isParallelInDistribution hYs hX_smooth hYp hX_par (hYa.trans hX_a.symm) t⟩

/-- **Parallel transport in `(span U)^⊥`**: the unique linear isometry equivalence
`(orthoComplSpan U a) ≃ₗᵢ[ℝ] (orthoComplSpan U b)` carrying `v₀` at `a` to the value at `b` of
the unique global smooth `orthoComplSpan U`-parallel section extending `v₀`. -/
def orthoComplParallelTransport {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (a b : ℝ) :
    orthoComplSpan U a ≃ₗᵢ[ℝ] orthoComplSpan U b := by
  let sec (v₀ : orthoComplSpan U a) : ∀ t : ℝ, TangentSpace I (γ t) :=
    (existsUnique_parallelSection_orthoComplSpan hγ hUs hUo a v₀ v₀.2).choose
  have hsec_smooth (v₀ : orthoComplSpan U a) : IsSmoothSectionAlong I γ (sec v₀) :=
    (existsUnique_parallelSection_orthoComplSpan hγ hUs hUo a v₀ v₀.2).choose_spec.1
  have hsec_a (v₀ : orthoComplSpan U a) : sec v₀ a = v₀ :=
    (existsUnique_parallelSection_orthoComplSpan hγ hUs hUo a v₀ v₀.2).choose_spec.2.1
  have hsec_par (v₀ : orthoComplSpan U a) :
      IsParallelInDistribution I (orthoComplSpan U) (sec v₀) :=
    (existsUnique_parallelSection_orthoComplSpan hγ hUs hUo a v₀ v₀.2).choose_spec.2.2.1
  have hsec_uniq (v₀ : orthoComplSpan U a) :=
    (existsUnique_parallelSection_orthoComplSpan hγ hUs hUo a v₀ v₀.2).choose_spec.2.2.2
  let toLM : orthoComplSpan U a →ₗ[ℝ] orthoComplSpan U b :=
    { toFun := fun v₀ ↦ ⟨sec v₀ b,
        ((isParallelInDistribution_def (orthoComplSpan U) (sec v₀)).mp (hsec_par v₀)).1 b⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
        have hsum_s : IsSmoothSectionAlong I γ (fun t ↦ sec v₁ t + sec v₂ t) :=
          (hsec_smooth v₁).add (hsec_smooth v₂)
        have hsum_p : IsParallelInDistribution I (orthoComplSpan U)
            (fun t ↦ sec v₁ t + sec v₂ t) := by
          rw [isParallelInDistribution_def]
          refine ⟨fun t ↦ (orthoComplSpan U t).add_mem
            (((isParallelInDistribution_def (orthoComplSpan U) (sec v₁)).mp (hsec_par v₁)).1 t)
            (((isParallelInDistribution_def (orthoComplSpan U) (sec v₂)).mp (hsec_par v₂)).1 t),
            fun t ↦ ?_⟩
          rw [inducedCovDeriv_def, tangentialProj_def,
            alongCurve_add (leviCivitaConnection I M) γ (sec v₁) (sec v₂)
              ((hsec_smooth v₁).differentiableAt_sectionCoord t)
              ((hsec_smooth v₂).differentiableAt_sectionCoord t), map_add,
            ← tangentialProj_def, ← tangentialProj_def, ← inducedCovDeriv_def,
            ← inducedCovDeriv_def,
            ((isParallelInDistribution_def (orthoComplSpan U) (sec v₁)).mp (hsec_par v₁)).2 t,
            ((isParallelInDistribution_def (orthoComplSpan U) (sec v₂)).mp (hsec_par v₂)).2 t,
            add_zero]
        have hsum_a :
            sec v₁ a + sec v₂ a = ((v₁ + v₂ : orthoComplSpan U a) : TangentSpace I (γ a)) := by
          rw [hsec_a v₁, hsec_a v₂]; rfl
        exact (hsec_uniq (v₁ + v₂) _ hsum_s hsum_a hsum_p b).symm
      map_smul' := fun c v₀ ↦ Subtype.ext <| by
        have hsm_s : IsSmoothSectionAlong I γ (fun t ↦ c • sec v₀ t) :=
          (hsec_smooth v₀).smul contDiff_const
        have hsm_p : IsParallelInDistribution I (orthoComplSpan U)
            (fun t ↦ c • sec v₀ t) := by
          rw [isParallelInDistribution_def]
          refine ⟨fun t ↦ (orthoComplSpan U t).smul_mem c
            (((isParallelInDistribution_def (orthoComplSpan U) (sec v₀)).mp (hsec_par v₀)).1 t),
            fun t ↦ ?_⟩
          rw [inducedCovDeriv_def, tangentialProj_def, alongCurve_const_smul, map_smul,
            ← tangentialProj_def, ← inducedCovDeriv_def,
            ((isParallelInDistribution_def (orthoComplSpan U) (sec v₀)).mp (hsec_par v₀)).2 t,
            smul_zero]
        have hsm_a : c • sec v₀ a = ((c • v₀ : orthoComplSpan U a) : TangentSpace I (γ a)) := by
          rw [hsec_a v₀]; rfl
        exact (hsec_uniq (c • v₀) _ hsm_s hsm_a hsm_p b).symm }
  let toLI : orthoComplSpan U a →ₗᵢ[ℝ] orthoComplSpan U b :=
    { toLinearMap := toLM
      norm_map' := fun v₀ ↦ by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have hpar := (isParallelInDistribution_def (orthoComplSpan U) (sec v₀)).mp (hsec_par v₀)
        have hpar_on : IsParallelInDistributionOn I (orthoComplSpan U) univ (sec v₀) :=
          (isParallelInDistributionOn_def (orthoComplSpan U) univ (sec v₀)).mpr
            ⟨fun s _ ↦ hpar.1 s, fun s _ ↦ hpar.2 s⟩
        have hinner := inner_eq_of_isParallelInDistributionOn isPreconnected_univ
          (hsec_smooth v₀) (hsec_smooth v₀) hpar_on hpar_on (mem_univ b) (mem_univ a)
        change ‖(toLM v₀ : TangentSpace I (γ b))‖ ^ 2 = ‖(v₀ : TangentSpace I (γ a))‖ ^ 2
        simpa [toLM, real_inner_self_eq_norm_sq, hsec_a v₀] using hinner }
  have hdim : Module.finrank ℝ (orthoComplSpan U a) = Module.finrank ℝ (orthoComplSpan U b) := by
    have hDa := (isDistributionAlong_orthoComplSpan hγ hUs hUo).finrank_eq a
    have hDb := (isDistributionAlong_orthoComplSpan hγ hUs hUo).finrank_eq b
    exact hDa.trans hDb.symm
  exact LinearIsometryEquiv.ofSurjective toLI
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp toLI.injective)

/-- **Global parallel transport along `γ`** (the `k = 0` case of `orthoComplParallelTransport`):
the unique linear isometry equivalence `TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ b)` along
an arbitrary smooth curve `γ : ℝ → M`. -/
def curveParallelTransport (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) :
    TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ b) :=
  let U0 : Fin 0 → ∀ t : ℝ, TangentSpace I (γ t) := Fin.elim0
  let hU0s : ∀ i : Fin 0, IsSmoothSectionAlong I γ (U0 i) := fun i ↦ i.elim0
  let hU0o : ∀ t, Orthonormal ℝ (fun i ↦ U0 i t) := fun _ ↦
    orthonormal_iff_ite.mpr fun i ↦ i.elim0
  have htop : ∀ t, orthoComplSpan U0 t = ⊤ := fun t ↦ by
    ext v
    simp [mem_orthoComplSpan_iff]
  let ea : TangentSpace I (γ a) ≃ₗᵢ[ℝ] orthoComplSpan U0 a :=
    (LinearIsometryEquiv.ofTop (E := TangentSpace I (γ a)) (p := orthoComplSpan U0 a)
      (htop a)).symm
  let eb : orthoComplSpan U0 b ≃ₗᵢ[ℝ] TangentSpace I (γ b) :=
    LinearIsometryEquiv.ofTop (E := TangentSpace I (γ b)) (p := orthoComplSpan U0 b) (htop b)
  ea.trans ((orthoComplParallelTransport hγ hU0s hU0o a b).trans eb)

/-- **Existence of a global parallel orthonormal frame of `(span U)^⊥`**: for any smooth
pointwise-orthonormal `k`-tuple `U` along `γ`, any orthonormal basis of `(span U a)^⊥` extends to
a global smooth pointwise-orthonormal tuple `N : Fin (m - k) → ∀ t, TangentSpace I (γ t)` whose
members are globally parallel in `orthoComplSpan U`. -/
theorem exists_parallel_orthonormalFrame_orthoComplSpan {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    (a : ℝ) (b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E - k)) ℝ (orthoComplSpan U a)) :
    ∃ N : Fin (Module.finrank ℝ E - k) → ∀ t : ℝ, TangentSpace I (γ t),
      (∀ j, IsSmoothSectionAlong I γ (N j)) ∧
      (∀ t, Orthonormal ℝ (fun j ↦ N j t)) ∧
      (∀ j, N j a = b₀ j) ∧
      (∀ j, IsParallelInDistribution I (orthoComplSpan U) (N j)) := by
  let r := Module.finrank ℝ E - k
  have hex (j : Fin r) := existsUnique_parallelSection_orthoComplSpan hγ hUs hUo a
    (b₀ j : TangentSpace I (γ a)) (b₀ j).2
  choose N hNs hNa hNp _ using hex
  refine ⟨N, hNs, fun t ↦ ?_, hNa, hNp⟩
  rw [orthonormal_iff_ite]
  intro i j
  have hpi := (isParallelInDistribution_def (orthoComplSpan U) (N i)).mp (hNp i)
  have hpj := (isParallelInDistribution_def (orthoComplSpan U) (N j)).mp (hNp j)
  have hinner := inner_eq_of_isParallelInDistributionOn isPreconnected_univ
    (hNs i) (hNs j)
    ((isParallelInDistributionOn_def (orthoComplSpan U) univ (N i)).mpr
      ⟨fun s _ ↦ hpi.1 s, fun s _ ↦ hpi.2 s⟩)
    ((isParallelInDistributionOn_def (orthoComplSpan U) univ (N j)).mpr
      ⟨fun s _ ↦ hpj.1 s, fun s _ ↦ hpj.2 s⟩)
    (mem_univ t) (mem_univ a)
  rw [hinner, hNa i, hNa j]
  simpa using orthonormal_iff_ite.mp b₀.orthonormal i j

/-- **Extending a prescribed smooth unit normal section to a global orthonormal frame of
`(span U)^⊥`**: given `U` (rank `k`) and a smooth unit section `n` in `(span U)^⊥`, there exists
a global smooth orthonormal frame `N : Fin (m - k) → ∀ t, TangentSpace I (γ t)` of `(span U)^⊥`
whose zeroth vector is `n` whenever `0 < m - k`. -/
theorem exists_orthonormalFrame_orthoComplSpan_cons {k : ℕ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {U : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hUs : ∀ i, IsSmoothSectionAlong I γ (U i))
    (hUo : ∀ t, Orthonormal ℝ (fun i ↦ U i t))
    {n : ∀ t : ℝ, TangentSpace I (γ t)}
    (hns : IsSmoothSectionAlong I γ n)
    (hn1 : ∀ t, ‖n t‖ = 1) (hnU : ∀ t, n t ∈ orthoComplSpan U t) :
    ∃ N : Fin (Module.finrank ℝ E - k) → ∀ t : ℝ, TangentSpace I (γ t),
      (∀ j, IsSmoothSectionAlong I γ (N j)) ∧
      (∀ t, Orthonormal ℝ (fun j ↦ N j t)) ∧
      (∀ t j, N j t ∈ orthoComplSpan U t) ∧
      (∀ (hk : 0 < Module.finrank ℝ E - k), N ⟨0, hk⟩ = n) := by
  have hk_le : k ≤ Module.finrank ℝ E := rank_le_of_orthonormal hUo
  let U' : Fin (k + 1) → ∀ t : ℝ, TangentSpace I (γ t) := Fin.cons n U
  have hU's : ∀ i : Fin (k + 1), IsSmoothSectionAlong I γ (U' i) :=
    Fin.cases hns hUs
  have hU'o (t : ℝ) : Orthonormal ℝ (fun i ↦ U' i t) := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [U', hn1 t]
    · simp [U', real_inner_comm, (mem_orthoComplSpan_iff U).mp (hnU t) j',
        (Fin.succ_ne_zero j').symm]
    · simp [U', (mem_orthoComplSpan_iff U).mp (hnU t) i', Fin.succ_ne_zero i']
    · simpa [U'] using orthonormal_iff_ite.mp (hUo t) i' j'
  have hk1_le : k + 1 ≤ Module.finrank ℝ E := rank_le_of_orthonormal hU'o
  have hdim_U' : Module.finrank ℝ (orthoComplSpan U' 0) = Module.finrank ℝ E - (k + 1) :=
    (isDistributionAlong_orthoComplSpan hγ hU's hU'o).finrank_eq 0
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E - (k + 1))) ℝ (orthoComplSpan U' 0) :=
    stdOrthonormalBasis ℝ (orthoComplSpan U' 0) |>.reindex (finCongr hdim_U')
  obtain ⟨M, hMs, hMo, _, hMp⟩ :=
    exists_parallel_orthonormalFrame_orthoComplSpan hγ hU's hU'o 0 b₀
  have hm_eq : Module.finrank ℝ E - k = (Module.finrank ℝ E - (k + 1)) + 1 := by omega
  let eFin : Fin (Module.finrank ℝ E - k) ≃ Fin ((Module.finrank ℝ E - (k + 1)) + 1) :=
    finCongr hm_eq
  let consNM : Fin ((Module.finrank ℝ E - (k + 1)) + 1) → ∀ t : ℝ, TangentSpace I (γ t) :=
    Fin.cons (α := fun _ ↦ ∀ t : ℝ, TangentSpace I (γ t)) n M
  let N : Fin (Module.finrank ℝ E - k) → ∀ t : ℝ, TangentSpace I (γ t) :=
    fun j ↦ consNM (eFin j)
  have hN0 (hk : 0 < Module.finrank ℝ E - k) : N ⟨0, hk⟩ = n := by
    have h0 : eFin ⟨0, hk⟩ = 0 := Fin.ext rfl
    simp [N, consNM, h0]
  have hMs' : ∀ j : Fin ((Module.finrank ℝ E - (k + 1)) + 1),
      IsSmoothSectionAlong I γ (consNM j) :=
    Fin.cases hns hMs
  have hNo (t : ℝ) : Orthonormal ℝ (fun j ↦ N j t) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hcons : Orthonormal ℝ (fun l : Fin ((Module.finrank ℝ E - (k + 1)) + 1) ↦
        consNM l t) := by
      rw [orthonormal_iff_ite]
      intro a b
      refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
      · simp [consNM, hn1 t]
      · have hm := (mem_orthoComplSpan_iff U').mp
          (((isParallelInDistribution_def (orthoComplSpan U') (M b')).mp (hMp b')).1 t) 0
        simpa [consNM, U', real_inner_comm, (Fin.succ_ne_zero b').symm] using hm
      · have hm := (mem_orthoComplSpan_iff U').mp
          (((isParallelInDistribution_def (orthoComplSpan U') (M a')).mp (hMp a')).1 t) 0
        rw [real_inner_comm] at hm
        simpa [consNM, U', Fin.succ_ne_zero a'] using hm
      · simpa [consNM] using orthonormal_iff_ite.mp (hMo t) a' b'
    simpa [N, eFin.apply_eq_iff_eq] using orthonormal_iff_ite.mp hcons (eFin i) (eFin j)
  have hNU (t : ℝ) (j : Fin (Module.finrank ℝ E - k)) : N j t ∈ orthoComplSpan U t := by
    change consNM (eFin j) t ∈ orthoComplSpan U t
    refine Fin.cases (hnU t) (fun j' ↦ ?_) (eFin j)
    rw [mem_orthoComplSpan_iff]
    intro i
    have hm := (mem_orthoComplSpan_iff U').mp
      (((isParallelInDistribution_def (orthoComplSpan U') (M j')).mp (hMp j')).1 t) i.succ
    simpa [consNM, U'] using hm
  exact ⟨N, fun j ↦ hMs' (eFin j), hNo, hNU, hN0⟩

end ParallelTransportAlongCurve

end Papers.arxiv_2308_12684
