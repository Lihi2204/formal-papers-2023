module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Gereon Koßmann, Timo
   Ziegler, René Schwonnek, "Elementary Proof of QAOA Convergence", arXiv:2302.04968,
   https://arxiv.org/abs/2302.04968, DOI: https://doi.org/10.1088/1367-2630/ad59bb. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
import TauCeti.Analysis.InnerProductSpace.Spectral.Projection

/-!
# Local Real-Analytic Spectral Splitting (Kato's Theorem II.6.1)

This module proves an elementary real-analytic version of Kato's perturbation theorem
(T. Kato, *Perturbation Theory for Linear Operators*, Theorem II.6.1) for real-analytic families
of self-adjoint operators on finite-dimensional real inner product spaces.

The proof proceeds by strong induction on `Module.finrank ℝ E`:
* If `A(t₀)` is not a scalar multiple of the identity, a spectral cut `c` separates the largest
  eigenvalue from the rest. By `TauCeti`'s
  `ContDiffOn.starProjection_pointSpectralSubspace_Ioi_zero`,
  the spectral projection `Q(t)` onto the eigenvalues above `c` is real-analytic near `t₀`.
  Kato's analytic orthogonal intertwiner `U(t) = T(t) (T(t)* T(t))^{-1/2}` conjugates `A(t)` to
  a block-diagonal analytic self-adjoint family preserving `W₀` and `W₀ᗮ`, each of strictly
  smaller dimension.
* If `A(t₀)` is scalar, subtracting the trace average `(tr A(t) / n) • 1` yields a traceless
  analytic self-adjoint family `D(t)`. Either `D ≡ 0` near `t₀` (trivial constant rank-1 basis
  projections), or `AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff` factors out `(t - t₀)^k`,
  leaving a traceless nonzero self-adjoint family `G(t)` with `G(t₀)` non-scalar.

## Main results

* `Papers.arxiv_2302_04968.exists_analytic_eigenprojection_splitting`: Local real-analytic
  decomposition of a real-analytic self-adjoint operator family on a finite-dimensional real
  inner product space into `dim E` rank-1 mutually orthogonal real-analytic eigenprojections
  and real-analytic eigenvalue branches.
-/

public section

noncomputable section

open scoped InnerProductSpace ContDiff NNReal
open Set Filter Topology

namespace Papers.arxiv_2302_04968

/-! ### Elementary operator, adjoint, and trace helpers on real inner product spaces -/

section RealHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isSelfAdjoint_smul_real {X : E →L[ℝ] E} (hX : IsSelfAdjoint X) (r : ℝ) :
    IsSelfAdjoint (r • X) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [isSelfAdjoint_iff, star_smul, star_trivial r, hX.star_eq]

private def starCLM : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r X ↦ by simp [star_smul] }

private theorem contDiffOn_star_real {s : Set ℝ} {f : ℝ → E →L[ℝ] E}
    (hf : ContDiffOn ℝ ω f s) : ContDiffOn ℝ ω (fun t ↦ star (f t)) s :=
  (starCLM (E := E)).contDiff.comp_contDiffOn hf

private theorem isUnit_of_injective_clm {T : E →L[ℝ] E}
    (hinj : Function.Injective T.toLinearMap) : IsUnit T := by
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
    by ext v; exact e.apply_symm_apply v, by ext v; exact e.symm_apply_apply v⟩, rfl⟩

private theorem isUnit_one_sub_of_norm_lt_one {R : E →L[ℝ] E} (hR : ‖R‖ < 1) :
    IsUnit ((1 : E →L[ℝ] E) - R) := by
  apply isUnit_of_injective_clm
  rw [injective_iff_map_eq_zero]
  intro v hv
  have heq : R v = v := (sub_eq_zero.mp hv).symm
  by_contra hv0
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h1 : ‖v‖ ≤ ‖R‖ * ‖v‖ := calc
    ‖v‖ = ‖R v‖ := by rw [heq]
    _ ≤ ‖R‖ * ‖v‖ := R.le_opNorm v
  nlinarith

private theorem mul_eq_one_comm_clm {U V : E →L[ℝ] E} (h : U * V = 1) : V * U = 1 := by
  have hinj : Function.Injective V.toLinearMap := by
    intro x y hxy
    have h1 := congrArg (fun T : E →L[ℝ] E ↦ T x) h
    have h2 := congrArg (fun T : E →L[ℝ] E ↦ T y) h
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h1 h2
    rw [← h1, ← h2, show V x = V y from hxy]
  have hsurj : Function.Surjective V.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  ext x
  obtain ⟨y, rfl⟩ := hsurj x
  have h1 := congrArg (fun T : E →L[ℝ] E ↦ T y) h
  simp only [mul_apply_eq_comp, one_apply_eq_self] at h1 ⊢
  change V (U (V y)) = V y
  rw [h1]

private theorem eventually_isUnit_of_continuousAt {A : ℝ → E →L[ℝ] E} {t₀ : ℝ}
    (hcont : ContinuousAt A t₀) (hunit : IsUnit (A t₀)) :
    ∀ᶠ t in 𝓝 t₀, IsUnit (A t) := by
  obtain ⟨u, hu⟩ := hunit
  set inv0 : E →L[ℝ] E := ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
  have hinv_mul : inv0 * A t₀ = 1 := by
    rw [← hu]; exact u.inv_mul
  have hcont_prod : ContinuousAt (fun t ↦ (1 : E →L[ℝ] E) - inv0 * A t) t₀ :=
    continuousAt_const.sub (continuousAt_const.mul hcont)
  have hval0 : (1 : E →L[ℝ] E) - inv0 * A t₀ = 0 := by rw [hinv_mul, sub_self]
  have hev : ∀ᶠ t in 𝓝 t₀, ‖(1 : E →L[ℝ] E) - inv0 * A t‖ < 1 := by
    have hlt : ‖(1 : E →L[ℝ] E) - inv0 * A t₀‖ < 1 := by rw [hval0, norm_zero]; exact zero_lt_one
    exact hcont_prod.norm.eventually (gt_mem_nhds hlt)
  filter_upwards [hev] with t ht
  have hu1 : IsUnit (inv0 * A t) := by
    have hrew : inv0 * A t = 1 - (1 - inv0 * A t) := by abel
    rw [hrew]
    exact isUnit_one_sub_of_norm_lt_one ht
  have hinj : Function.Injective (A t).toLinearMap := by
    intro x y hxy
    have hbij := (ContinuousLinearMap.isUnit_iff_bijective.mp hu1).injective
    apply hbij
    change inv0 (A t x) = inv0 (A t y)
    rw [show A t x = A t y from hxy]
  exact isUnit_of_injective_clm hinj

private def opTraceR : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (stdOrthonormalBasis ℝ E i)).comp
    (ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i))

private theorem opTraceR_apply (A : E →L[ℝ] E) :
    opTraceR A = ∑ i, ⟪stdOrthonormalBasis ℝ E i, A (stdOrthonormalBasis ℝ E i)⟫_ℝ := by
  simp [opTraceR, ContinuousLinearMap.comp_apply]

private theorem opTraceR_one : opTraceR (1 : E →L[ℝ] E) = (Module.finrank ℝ E : ℝ) := by
  rw [opTraceR_apply]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      ⟪stdOrthonormalBasis ℝ E i, (1 : E →L[ℝ] E) (stdOrthonormalBasis ℝ E i)⟫_ℝ = 1 := fun i ↦ by
    rw [one_apply_eq_self, real_inner_self_eq_norm_sq,
      (stdOrthonormalBasis ℝ E).orthonormal.1 i, one_pow]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp

private theorem commute_starProjection_pointSpectralSubspace_Ioi_zero
    {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) (c : ℝ) :
    A * (Module.End.pointSpectralSubspace (A - c • (1 : E →L[ℝ] E)).toLinearMap
        (Ioi 0)).starProjection =
      (Module.End.pointSpectralSubspace (A - c • (1 : E →L[ℝ] E)).toLinearMap
        (Ioi 0)).starProjection * A := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hAsym : A.toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  set W := Module.End.pointSpectralSubspace (A - c • (1 : E →L[ℝ] E)).toLinearMap (Ioi 0)
  have hshift : W = Module.End.pointSpectralSubspace A.toLinearMap (Ioi c) := by
    have h1 : (A - c • (1 : E →L[ℝ] E)).toLinearMap = A.toLinearMap - c • LinearMap.id := by
      ext x; simp
    have hsub := Module.End.pointSpectralSubspace_sub_smul_id (A := A.toLinearMap) (Ω := Ioi 0) c
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsub
    rw [show W = Module.End.pointSpectralSubspace (A - c • (1 : E →L[ℝ] E)).toLinearMap (Ioi 0)
      from rfl, h1, hsub]
    congr 1; ext μ; simp
  let b := hAsym.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let ev := hAsym.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  ext x
  conv_lhs => rw [← b.sum_repr' x]
  conv_rhs => rw [← b.sum_repr' x]
  simp only [mul_apply_eq_comp, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hbi : A (b i) = ev i • b i := hAsym.apply_eigenvectorBasis rfl i
  by_cases hi : c < ev i
  · have hmem : b i ∈ W := by
      rw [hshift]
      exact Module.End.eigenspace_le_pointSpectralSubspace hi
        (Module.End.mem_eigenspace_iff.mpr hbi)
    have hPbi : W.starProjection (b i) = b i := Submodule.starProjection_eq_self_iff.mpr hmem
    rw [hPbi, hbi, map_smul, hPbi]
  · have hmem : b i ∈ Wᗮ := by
      rw [hshift, hAsym.orthogonal_pointSpectralSubspace]
      exact Module.End.eigenspace_le_pointSpectralSubspace (show ev i ∉ Ioi c from hi)
        (Module.End.mem_eigenspace_iff.mpr hbi)
    have hPbi : W.starProjection (b i) = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem W) (by simpa using hmem)
    rw [hPbi, map_zero, hbi, map_smul, hPbi, smul_zero]

private theorem commute_rpow_neg_one_half_of_commute {S Q : E →L[ℝ] E} (hcomm : Commute S Q) :
    Commute (S ^ (-(1 / 2) : ℝ)) Q := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [CFC.rpow_def]
  exact hcomm.cfc_nnreal _

/-- Over a finite-dimensional real inner product space, `S^(-1/2) * S * S^(-1/2) = 1` for
every strictly positive operator `S = star T * T`. -/
private theorem rpow_neg_one_half_mul_self_mul_rpow_neg_one_half
    {T : E →L[ℝ] E} (hpos : IsStrictlyPositive (star T * T)) :
    (star T * T) ^ (-(1 / 2) : ℝ) * (star T * T) * (star T * T) ^ (-(1 / 2) : ℝ) = 1 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set S : E →L[ℝ] E := star T * T
  have hS_nn : 0 ≤ S := hpos.nonneg
  have hS_sa : IsSelfAdjoint S := hS_nn.isSelfAdjoint
  have hS_sym : S.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS_sa
  let b := hS_sym.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let ev := hS_sym.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  ext x
  conv_lhs => rw [← b.sum_repr' x]
  conv_rhs => rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, one_apply_eq_self]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hbi : S (b i) = ev i • b i := hS_sym.apply_eigenvectorBasis rfl i
  have hbi_ne : b i ≠ 0 := b.orthonormal.ne_zero i
  have hev_pos : 0 < ev i := by
    have hTbi_ne : T (b i) ≠ 0 := by
      intro h0
      have hSbi0 : S (b i) = 0 := by
        change (star T) (T (b i)) = 0
        rw [h0, map_zero]
      exact hbi_ne ((ContinuousLinearMap.isUnit_iff_bijective.mp hpos.isUnit).injective
        (by simpa [map_zero] using hSbi0))
    have hinner : ⟪b i, S (b i)⟫_ℝ = ‖T (b i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
      rfl
    have hinner2 : ⟪b i, S (b i)⟫_ℝ = ev i := by
      rw [hbi, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    rw [← hinner2, hinner]
    exact sq_pos_of_pos (norm_pos_iff.mpr hTbi_ne)
  have hpow : (S ^ (-(1 / 2) : ℝ)) (b i) = (ev i) ^ (-(1 / 2) : ℝ) • b i := by
    rw [CFC.rpow_eq_cfc_real hS_nn]
    have h1 := ContinuousLinearMap.cfc_apply_of_apply_eq_smul
      (fun r : ℝ ↦ r ^ (-(1 / 2) : ℝ)) hbi hS_sa
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using h1
  simp only [mul_apply_eq_comp, hpow, map_smul, hbi, smul_smul]
  have hprod : (ev i) ^ (-(1 / 2) : ℝ) * (ev i * (ev i) ^ (-(1 / 2) : ℝ)) = 1 := by
    have hsq : (ev i) ^ (-(1 / 2) : ℝ) * (ev i) ^ (-(1 / 2) : ℝ) = (ev i)⁻¹ := by
      rw [← Real.rpow_add hev_pos]
      norm_num
      exact Real.rpow_neg_one (ev i)
    calc (ev i) ^ (-(1 / 2) : ℝ) * (ev i * (ev i) ^ (-(1 / 2) : ℝ))
        = ev i * ((ev i) ^ (-(1 / 2) : ℝ) * (ev i) ^ (-(1 / 2) : ℝ)) := by ring
      _ = ev i * (ev i)⁻¹ := by rw [hsq]
      _ = 1 := mul_inv_cancel₀ hev_pos.ne'
  rw [hprod, one_smul]

end RealHelpers

/-! ### Local real-analytic eigenprojection splitting (Kato's Theorem II.6.1) -/

section LocalAnalyticSplitting

/-- Helper for Case 1: construct Kato's local real-analytic orthogonal intertwiner `U(t)`
separating the spectral subspace `W₀` above a spectral cut `c` of `A(t₀)`. -/
private theorem exists_analytic_spectral_intertwiner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {t₀ c : ℝ}
    (hA_ana : AnalyticAt ℝ A t₀)
    (hA_sa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (A t))
    (hA0_sub_unit : IsUnit (A t₀ - c • (1 : E →L[ℝ] E))) :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let W₀ : Submodule ℝ E :=
      Module.End.pointSpectralSubspace (A t₀ - c • (1 : E →L[ℝ] E)).toLinearMap (Ioi 0)
    ∃ (r₂ : ℝ) (_ : 0 < r₂) (U : ℝ → E →L[ℝ] E),
      ContDiffOn ℝ ω A (Metric.ball t₀ r₂) ∧
      (∀ t ∈ Metric.ball t₀ r₂, IsSelfAdjoint (A t)) ∧
      ContDiffOn ℝ ω U (Metric.ball t₀ r₂) ∧
      (∀ t ∈ Metric.ball t₀ r₂, star (U t) * U t = 1) ∧
      (∀ t ∈ Metric.ball t₀ r₂, U t * star (U t) = 1) ∧
      (∀ t ∈ Metric.ball t₀ r₂,
        (star (U t) * A t * U t) * W₀.starProjection =
          W₀.starProjection * (star (U t) * A t * U t)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro W₀
  have hsub_unit_ev : ∀ᶠ t in 𝓝 t₀, IsUnit (A t - c • (1 : E →L[ℝ] E)) :=
    eventually_isUnit_of_continuousAt (hA_ana.continuousAt.sub continuousAt_const) hA0_sub_unit
  have hall1 : ∀ᶠ t in 𝓝 t₀,
      AnalyticAt ℝ A t ∧ IsSelfAdjoint (A t) ∧ IsUnit (A t - c • (1 : E →L[ℝ] E)) :=
    hA_ana.eventually_analyticAt.and (hA_sa.and hsub_unit_ev)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff_ball.mp hall1
  have hA_cd1 : ContDiffOn ℝ ω A (Metric.ball t₀ r₁) :=
    AnalyticOnNhd.contDiffOn_of_completeSpace fun t ht ↦ (hr₁ t ht).1
  let Q : ℝ → E →L[ℝ] E := fun t ↦
    (Module.End.pointSpectralSubspace (A t - c • (1 : E →L[ℝ] E)).toLinearMap
      (Ioi 0)).starProjection
  have hQ_cd1 : ContDiffOn ℝ ω Q (Metric.ball t₀ r₁) :=
    (hA_cd1.sub contDiffOn_const).starProjection_pointSpectralSubspace_Ioi_zero
      (fun t ht ↦ (hr₁ t ht).2.1.sub (isSelfAdjoint_smul_real (IsSelfAdjoint.one _) c))
      (fun t ht ↦ (hr₁ t ht).2.2)
  have hQ_cont0 : ContinuousAt Q t₀ :=
    hQ_cd1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))
  have hQ_close_ev : ∀ᶠ t in 𝓝 t₀, ‖Q t - Q t₀‖ < 1 / 2 := by
    have hlt : ‖Q t₀ - Q t₀‖ < 1 / 2 := by rw [sub_self, norm_zero]; norm_num
    exact (hQ_cont0.sub continuousAt_const).norm.eventually (gt_mem_nhds hlt)
  obtain ⟨r₂', hr₂'_pos, hr₂'⟩ := Metric.eventually_nhds_iff_ball.mp hQ_close_ev
  let r₂ : ℝ := min r₁ r₂'
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos hr₂'_pos
  have hB2_sub1 : Metric.ball t₀ r₂ ⊆ Metric.ball t₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hB2_close : ∀ t ∈ Metric.ball t₀ r₂, ‖Q t - Q t₀‖ < 1 / 2 := fun t ht ↦
    hr₂' t (Metric.ball_subset_ball (min_le_right _ _) ht)
  have hQ_sa : ∀ t, IsSelfAdjoint (Q t) := fun t ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Submodule.starProjection_isSymmetric _)
  have hQ_id : ∀ t, Q t * Q t = Q t := fun t ↦ by
    ext x
    simp [Q, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff]
  let Q₀ : E →L[ℝ] E := Q t₀
  let T : ℝ → E →L[ℝ] E := fun t ↦ Q t * Q₀ + (1 - Q t) * (1 - Q₀)
  let S : ℝ → E →L[ℝ] E := fun t ↦ star (T t) * T t
  have hQ_cd2 : ContDiffOn ℝ ω Q (Metric.ball t₀ r₂) := hQ_cd1.mono hB2_sub1
  have hT_cd : ContDiffOn ℝ ω T (Metric.ball t₀ r₂) :=
    (hQ_cd2.mul contDiffOn_const).add ((contDiffOn_const.sub hQ_cd2).mul contDiffOn_const)
  have hS_cd : ContDiffOn ℝ ω S (Metric.ball t₀ r₂) := (contDiffOn_star_real hT_cd).mul hT_cd
  have hS_eq : ∀ t, S t = 1 - (Q t - Q₀) * (Q t - Q₀) := fun t ↦ by
    have hTstar : star (T t) = Q₀ * Q t + (1 - Q₀) * (1 - Q t) := by
      simp only [T, star_add, star_mul, star_sub, star_one, (hQ_sa t).star_eq, (hQ_sa t₀).star_eq,
        Q₀]
    have hq0 : Q₀ * (1 - Q₀) = 0 := by rw [mul_sub, mul_one, hQ_id t₀, sub_self]
    have h0q : (1 - Q₀) * Q₀ = 0 := by rw [sub_mul, one_mul, hQ_id t₀, sub_self]
    have hqt : Q t * (1 - Q t) = 0 := by rw [mul_sub, mul_one, hQ_id t, sub_self]
    have htq : (1 - Q t) * Q t = 0 := by rw [sub_mul, one_mul, hQ_id t, sub_self]
    have h1 : Q₀ * Q t * (Q t * Q₀) = Q₀ * Q t * Q₀ := by
      rw [mul_assoc Q₀ (Q t) (Q t * Q₀), ← mul_assoc (Q t) (Q t) Q₀, hQ_id t, ← mul_assoc]
    have h2 : Q₀ * Q t * ((1 - Q t) * (1 - Q₀)) = 0 := by
      rw [mul_assoc Q₀ (Q t), ← mul_assoc (Q t) (1 - Q t), hqt, zero_mul, mul_zero]
    have h3 : (1 - Q₀) * (1 - Q t) * (Q t * Q₀) = 0 := by
      rw [mul_assoc (1 - Q₀) (1 - Q t), ← mul_assoc (1 - Q t) (Q t), htq, zero_mul, mul_zero]
    have h4 : (1 - Q₀) * (1 - Q t) * ((1 - Q t) * (1 - Q₀)) =
        (1 - Q₀) * (1 - Q t) * (1 - Q₀) := by
      have h1qt : (1 - Q t) * (1 - Q t) = 1 - Q t := by
        simp [mul_sub, sub_mul, hQ_id t]
      rw [mul_assoc (1 - Q₀) (1 - Q t), ← mul_assoc (1 - Q t) (1 - Q t), h1qt, ← mul_assoc]
    have hS1 : S t = Q₀ * Q t * Q₀ + (1 - Q₀) * (1 - Q t) * (1 - Q₀) := by
      simp only [S, hTstar, T, add_mul, mul_add, h1, h2, h3, h4, add_zero, zero_add]
    rw [hS1]
    simp only [mul_sub, sub_mul, one_mul, mul_one, hQ_id t, hQ_id t₀, Q₀]
    abel
  have hS_pos : ∀ t ∈ Metric.ball t₀ r₂, IsStrictlyPositive (S t) := fun t ht ↦ by
    have hR : ‖(Q t - Q₀) * (Q t - Q₀)‖ < 1 := by
      calc ‖(Q t - Q₀) * (Q t - Q₀)‖
          ≤ ‖Q t - Q₀‖ * ‖Q t - Q₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ < (1 / 2) * (1 / 2) := mul_lt_mul'' (hB2_close t ht) (hB2_close t ht)
            (norm_nonneg _) (norm_nonneg _)
        _ < 1 := by norm_num
    have hunit : IsUnit (S t) := by rw [hS_eq t]; exact isUnit_one_sub_of_norm_lt_one hR
    exact hunit.isStrictlyPositive (star_mul_self_nonneg (T t))
  have hS_comm_Q0 : ∀ t, Commute (S t) Q₀ := fun t ↦ by
    have hq0 : Q₀ * Q₀ = Q₀ := hQ_id t₀
    have hqt : Q t * Q t = Q t := hQ_id t
    have hlhs : S t * Q₀ = Q₀ * Q t * Q₀ := by
      calc S t * Q₀
          = (1 - (Q t - Q₀) * (Q t - Q₀)) * Q₀ := by rw [hS_eq t]
        _ = Q₀ - (Q t - Q₀) * ((Q t - Q₀) * Q₀) := by rw [sub_mul, one_mul, mul_assoc]
        _ = Q₀ - (Q t - Q₀) * (Q t * Q₀ - Q₀) := by rw [sub_mul (Q t) Q₀ Q₀, hq0]
        _ = Q₀ - (Q t * (Q t * Q₀) - Q t * Q₀ - Q₀ * (Q t * Q₀) + Q₀ * Q₀) := by
              simp only [sub_mul, mul_sub]; abel
        _ = Q₀ - (Q t * Q₀ - Q t * Q₀ - Q₀ * Q t * Q₀ + Q₀) := by
              rw [← mul_assoc (Q t) (Q t), hqt, hq0, mul_assoc Q₀ (Q t) Q₀]
        _ = Q₀ * Q t * Q₀ := by abel
    have hrhs : Q₀ * S t = Q₀ * Q t * Q₀ := by
      calc Q₀ * S t
          = Q₀ * (1 - (Q t - Q₀) * (Q t - Q₀)) := by rw [hS_eq t]
        _ = Q₀ - (Q₀ * (Q t - Q₀)) * (Q t - Q₀) := by rw [mul_sub, mul_one, ← mul_assoc]
        _ = Q₀ - (Q₀ * Q t - Q₀) * (Q t - Q₀) := by rw [mul_sub Q₀ (Q t) Q₀, hq0]
        _ = Q₀ - ((Q₀ * Q t) * Q t - (Q₀ * Q t) * Q₀ - Q₀ * Q t + Q₀ * Q₀) := by
              simp only [sub_mul, mul_sub]; abel
        _ = Q₀ - (Q₀ * Q t - Q₀ * Q t * Q₀ - Q₀ * Q t + Q₀) := by
              rw [mul_assoc Q₀ (Q t) (Q t), hqt, hq0]
        _ = Q₀ * Q t * Q₀ := by abel
    exact hlhs.trans hrhs.symm
  have hQT : ∀ t, Q t * T t = T t * Q₀ := fun t ↦ by
    have hq1 : Q t * (1 - Q t) = 0 := by rw [mul_sub, mul_one, hQ_id t, sub_self]
    have h01 : (1 - Q₀) * Q₀ = 0 := by rw [sub_mul, one_mul, hQ_id t₀, sub_self]
    simp only [T, mul_add, add_mul, ← mul_assoc, hQ_id t, hq1, zero_mul, add_zero]
    rw [mul_assoc (Q t) Q₀ Q₀, hQ_id t₀, mul_assoc (1 - Q t) (1 - Q₀) Q₀, h01, mul_zero, add_zero]
  let Wop : ℝ → E →L[ℝ] E := fun t ↦ (S t) ^ (-(1 / 2) : ℝ)
  let U : ℝ → E →L[ℝ] E := fun t ↦ T t * Wop t
  have hWop_cd : ContDiffOn ℝ ω Wop (Metric.ball t₀ r₂) :=
    (ContinuousLinearMap.contDiffOn_rpow (E := E) (-(1 / 2))).comp hS_cd hS_pos
  have hU_cd : ContDiffOn ℝ ω U (Metric.ball t₀ r₂) := hT_cd.mul hWop_cd
  have hWop_sa : ∀ t, IsSelfAdjoint (Wop t) := fun t ↦
    IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hU_orth1 : ∀ t ∈ Metric.ball t₀ r₂, star (U t) * U t = 1 := fun t ht ↦ by
    simp only [U, star_mul, (hWop_sa t).star_eq]
    calc Wop t * star (T t) * (T t * Wop t)
        = Wop t * (star (T t) * T t) * Wop t := by simp only [mul_assoc]
      _ = (star (T t) * T t) ^ (-(1 / 2) : ℝ) * (star (T t) * T t) *
            (star (T t) * T t) ^ (-(1 / 2) : ℝ) := rfl
      _ = 1 := rpow_neg_one_half_mul_self_mul_rpow_neg_one_half (hS_pos t ht)
  have hU_orth2 : ∀ t ∈ Metric.ball t₀ r₂, U t * star (U t) = 1 := fun t ht ↦
    mul_eq_one_comm_clm (hU_orth1 t ht)
  have hQU : ∀ t, Q t * U t = U t * Q₀ := fun t ↦ by
    have hcommW : Wop t * Q₀ = Q₀ * Wop t :=
      commute_rpow_neg_one_half_of_commute (hS_comm_Q0 t)
    calc Q t * (T t * Wop t) = (Q t * T t) * Wop t := (mul_assoc _ _ _).symm
      _ = (T t * Q₀) * Wop t := by rw [hQT t]
      _ = T t * (Q₀ * Wop t) := mul_assoc _ _ _
      _ = T t * (Wop t * Q₀) := by rw [hcommW]
      _ = (T t * Wop t) * Q₀ := (mul_assoc _ _ _).symm
  refine ⟨r₂, hr₂_pos, U, hA_cd1.mono hB2_sub1, fun t ht ↦ (hr₁ t (hB2_sub1 ht)).2.1, hU_cd,
    hU_orth1, hU_orth2, fun t ht ↦ ?_⟩
  have hAQ : A t * Q t = Q t * A t :=
    commute_starProjection_pointSpectralSubspace_Ioi_zero (hr₁ t (hB2_sub1 ht)).2.1 c
  have hQstarU : Q₀ * star (U t) = star (U t) * Q t := by
    have h : star (Q t * U t) = star (U t * Q₀) := congrArg star (hQU t)
    rw [star_mul (Q t) (U t), star_mul (U t) Q₀, (hQ_sa t).star_eq,
      show star Q₀ = Q₀ from (hQ_sa t₀).star_eq] at h
    exact h.symm
  change (star (U t) * A t * U t) * Q₀ = Q₀ * (star (U t) * A t * U t)
  calc (star (U t) * A t * U t) * Q₀
      = star (U t) * A t * (U t * Q₀) := by simp only [mul_assoc]
    _ = star (U t) * A t * (Q t * U t) := by rw [hQU t]
    _ = star (U t) * (A t * Q t) * U t := by simp only [mul_assoc]
    _ = star (U t) * (Q t * A t) * U t := by rw [hAQ]
    _ = (star (U t) * Q t) * A t * U t := by simp only [mul_assoc]
    _ = (Q₀ * star (U t)) * A t * U t := by rw [← hQstarU]
    _ = Q₀ * (star (U t) * A t * U t) := by simp only [mul_assoc]

/-- Helper for Case 1: restricting a `Q₀`-commuting family to `W₀` and `W₀ᗮ` and lifting
their analytic splittings back through `U(t)` produces an analytic splitting of `A(t)`. -/
private theorem combine_subspace_splittings.{u}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n)
    (W₀ : Submodule ℝ E)
    {A U : ℝ → E →L[ℝ] E} {t₀ r₂ : ℝ} (hr₂_pos : 0 < r₂)
    (hA_cd : ContDiffOn ℝ ω A (Metric.ball t₀ r₂))
    (hA_sa : ∀ t ∈ Metric.ball t₀ r₂, IsSelfAdjoint (A t))
    (hU_cd : ContDiffOn ℝ ω U (Metric.ball t₀ r₂))
    (hU_orth1 : ∀ t ∈ Metric.ball t₀ r₂, star (U t) * U t = 1)
    (hU_orth2 : ∀ t ∈ Metric.ball t₀ r₂, U t * star (U t) = 1)
    (hB_comm : ∀ t ∈ Metric.ball t₀ r₂,
      let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
      (star (U t) * A t * U t) * W₀.starProjection =
        W₀.starProjection * (star (U t) * A t * U t))
    {r' r'' : ℝ} (hr'_pos : 0 < r') (hr''_pos : 0 < r'')
    {μ₁ : Fin (Module.finrank ℝ W₀) → ℝ → ℝ}
    {P₁ : Fin (Module.finrank ℝ W₀) → ℝ → W₀ →L[ℝ] W₀}
    {μ₂ : Fin (Module.finrank ℝ W₀ᗮ) → ℝ → ℝ}
    {P₂ : Fin (Module.finrank ℝ W₀ᗮ) → ℝ → W₀ᗮ →L[ℝ] W₀ᗮ}
    (hμ₁_cd : ∀ i, ContDiffOn ℝ ω (μ₁ i) (Metric.ball t₀ r'))
    (hP₁_cd : ∀ i, ContDiffOn ℝ ω (P₁ i) (Metric.ball t₀ r'))
    (hP₁_sa : ∀ t ∈ Metric.ball t₀ r', ∀ i, IsSelfAdjoint (P₁ i t))
    (hP₁_id : ∀ t ∈ Metric.ball t₀ r', ∀ i, P₁ i t * P₁ i t = P₁ i t)
    (hP₁_orth : ∀ t ∈ Metric.ball t₀ r', ∀ i j, i ≠ j → P₁ i t * P₁ j t = 0)
    (hP₁_sum : ∀ t ∈ Metric.ball t₀ r', ∑ i, P₁ i t = 1)
    (hP₁_ne : ∀ t ∈ Metric.ball t₀ r', ∀ i, P₁ i t ≠ 0)
    (hP₁_eig : ∀ t ∈ Metric.ball t₀ r', ∀ i,
      let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
      (W₀.orthogonalProjectionOnto.comp ((star (U t) * A t * U t).comp W₀.subtypeL)) * P₁ i t =
        μ₁ i t • P₁ i t)
    (hμ₂_cd : ∀ i, ContDiffOn ℝ ω (μ₂ i) (Metric.ball t₀ r''))
    (hP₂_cd : ∀ i, ContDiffOn ℝ ω (P₂ i) (Metric.ball t₀ r''))
    (hP₂_sa : ∀ t ∈ Metric.ball t₀ r'', ∀ i, IsSelfAdjoint (P₂ i t))
    (hP₂_id : ∀ t ∈ Metric.ball t₀ r'', ∀ i, P₂ i t * P₂ i t = P₂ i t)
    (hP₂_orth : ∀ t ∈ Metric.ball t₀ r'', ∀ i j, i ≠ j → P₂ i t * P₂ j t = 0)
    (hP₂_sum : ∀ t ∈ Metric.ball t₀ r'', ∑ i, P₂ i t = 1)
    (hP₂_ne : ∀ t ∈ Metric.ball t₀ r'', ∀ i, P₂ i t ≠ 0)
    (hP₂_eig : ∀ t ∈ Metric.ball t₀ r'', ∀ i,
      let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
      (W₀ᗮ.orthogonalProjectionOnto.comp ((star (U t) * A t * U t).comp W₀ᗮ.subtypeL)) * P₂ i t =
        μ₂ i t • P₂ i t) :
    ∃ (r : ℝ) (_ : 0 < r)
      (μ : Fin n → ℝ → ℝ) (P : Fin n → ℝ → E →L[ℝ] E),
      (∀ i, ContDiffOn ℝ ω (μ i) (Metric.ball t₀ r)) ∧
      (∀ i, ContDiffOn ℝ ω (P i) (Metric.ball t₀ r)) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, IsSelfAdjoint (P i t)) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t * P i t = P i t) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i j, i ≠ j → P i t * P j t = 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∑ i, P i t = 1) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t ≠ 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, A t * P i t = μ i t • P i t) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let B : ℝ → E →L[ℝ] E := fun t ↦ star (U t) * A t * U t
  let Q₀ : E →L[ℝ] E := W₀.starProjection
  let ι₁ : W₀ →L[ℝ] E := W₀.subtypeL
  let π₁ : E →L[ℝ] W₀ := W₀.orthogonalProjectionOnto
  let ι₂ : W₀ᗮ →L[ℝ] E := W₀ᗮ.subtypeL
  let π₂ : E →L[ℝ] W₀ᗮ := W₀ᗮ.orthogonalProjectionOnto
  let r : ℝ := min r₂ (min r' r'')
  have hr_pos : 0 < r := lt_min hr₂_pos (lt_min hr'_pos hr''_pos)
  have hsub2 : Metric.ball t₀ r ⊆ Metric.ball t₀ r₂ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub' : Metric.ball t₀ r ⊆ Metric.ball t₀ r' :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub'' : Metric.ball t₀ r ⊆ Metric.ball t₀ r'' :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  let lift₁ : (W₀ →L[ℝ] W₀) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E W₀ E ι₁).comp
      ((ContinuousLinearMap.compL ℝ E W₀ W₀).flip π₁)
  let lift₂ : (W₀ᗮ →L[ℝ] W₀ᗮ) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E W₀ᗮ E ι₂).comp
      ((ContinuousLinearMap.compL ℝ E W₀ᗮ W₀ᗮ).flip π₂)
  have hlift₁_mul : ∀ X Y : W₀ →L[ℝ] W₀, lift₁ X * lift₁ Y = lift₁ (X * Y) := fun X Y ↦ by
    ext v; simp [lift₁, ι₁, π₁, mul_apply_eq_comp]
  have hlift₂_mul : ∀ X Y : W₀ᗮ →L[ℝ] W₀ᗮ, lift₂ X * lift₂ Y = lift₂ (X * Y) := fun X Y ↦ by
    ext v; simp [lift₂, ι₂, π₂, mul_apply_eq_comp]
  have hlift₁₂ : ∀ (X : W₀ →L[ℝ] W₀) (Y : W₀ᗮ →L[ℝ] W₀ᗮ), lift₁ X * lift₂ Y = 0 := fun X Y ↦ by
    ext v
    have h0 : π₁ (ι₂ (Y (π₂ v))) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (Y (π₂ v)).2
    simp [lift₁, lift₂, mul_apply_eq_comp, h0]
  have hlift₂₁ : ∀ (X : W₀ᗮ →L[ℝ] W₀ᗮ) (Y : W₀ →L[ℝ] W₀), lift₂ X * lift₁ Y = 0 := fun X Y ↦ by
    ext v
    have h0 : π₂ (ι₁ (Y (π₁ v))) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (W₀.le_orthogonal_orthogonal (Y (π₁ v)).2)
    simp [lift₁, lift₂, mul_apply_eq_comp, h0]
  have hlift₁_sa : ∀ X : W₀ →L[ℝ] W₀, IsSelfAdjoint X → IsSelfAdjoint (lift₁ X) := fun X hX ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hX
    intro x y
    change ⟪(X (π₁ x) : E), y⟫_ℝ = ⟪x, (X (π₁ y) : E)⟫_ℝ
    have h1 : ⟪(X (π₁ x) : E), y⟫_ℝ = ⟪(X (π₁ x) : E), (π₁ y : E)⟫_ℝ := by
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := W₀) y
      have h0 : ⟪(X (π₁ x) : E), y - (π₁ y : E)⟫_ℝ = 0 := by
        exact horth (X (π₁ x)) (X (π₁ x)).2
      rw [inner_sub_right] at h0
      linarith
    have h2 : ⟪x, (X (π₁ y) : E)⟫_ℝ = ⟪(π₁ x : E), (X (π₁ y) : E)⟫_ℝ := by
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := W₀) x
      have h0 : ⟪x - (π₁ x : E), (X (π₁ y) : E)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact horth (X (π₁ y)) (X (π₁ y)).2
      rw [inner_sub_left] at h0
      linarith
    rw [h1, h2]
    exact hsym (π₁ x) (π₁ y)
  have hlift₂_sa : ∀ X : W₀ᗮ →L[ℝ] W₀ᗮ, IsSelfAdjoint X → IsSelfAdjoint (lift₂ X) := fun X hX ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hX
    intro x y
    change ⟪(X (π₂ x) : E), y⟫_ℝ = ⟪x, (X (π₂ y) : E)⟫_ℝ
    have h1 : ⟪(X (π₂ x) : E), y⟫_ℝ = ⟪(X (π₂ x) : E), (π₂ y : E)⟫_ℝ := by
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := W₀ᗮ) y
      have h0 : ⟪(X (π₂ x) : E), y - (π₂ y : E)⟫_ℝ = 0 :=
        horth (X (π₂ x)) (X (π₂ x)).2
      rw [inner_sub_right] at h0
      linarith
    have h2 : ⟪x, (X (π₂ y) : E)⟫_ℝ = ⟪(π₂ x : E), (X (π₂ y) : E)⟫_ℝ := by
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := W₀ᗮ) x
      have h0 : ⟪x - (π₂ x : E), (X (π₂ y) : E)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact horth (X (π₂ y)) (X (π₂ y)).2
      rw [inner_sub_left] at h0
      linarith
    rw [h1, h2]
    exact hsym (π₂ x) (π₂ y)
  have hB_lift₁ : ∀ t ∈ Metric.ball t₀ r₂, ∀ X : W₀ →L[ℝ] W₀,
      B t * lift₁ X = lift₁ ((π₁.comp ((B t).comp ι₁)) * X) := fun t ht X ↦ by
    ext v
    have hmem : B t (X (π₁ v) : E) ∈ W₀ := by
      rw [← Submodule.starProjection_eq_self_iff]
      change (Q₀ * B t) (X (π₁ v) : E) = B t (X (π₁ v) : E)
      rw [← hB_comm t ht, mul_apply_eq_comp,
        Submodule.starProjection_eq_self_iff.mpr (X (π₁ v)).2]
    change B t (X (π₁ v) : E) = (π₁ (B t (X (π₁ v) : E)) : E)
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr hmem]
  have hB_lift₂ : ∀ t ∈ Metric.ball t₀ r₂, ∀ X : W₀ᗮ →L[ℝ] W₀ᗮ,
      B t * lift₂ X = lift₂ ((π₂.comp ((B t).comp ι₂)) * X) := fun t ht X ↦ by
    ext v
    have hQ0p : W₀ᗮ.starProjection = 1 - Q₀ := Submodule.starProjection_orthogonal' W₀
    have hmem : B t (X (π₂ v) : E) ∈ W₀ᗮ := by
      rw [← Submodule.starProjection_eq_self_iff, hQ0p]
      have hcommp : (1 - Q₀) * B t = B t * (1 - Q₀) := by
        simp [B, Q₀, sub_mul, mul_sub, hB_comm t ht]
      change ((1 - Q₀) * B t) (X (π₂ v) : E) = B t (X (π₂ v) : E)
      rw [hcommp, mul_apply_eq_comp, ← hQ0p, Submodule.starProjection_eq_self_iff.mpr (X (π₂ v)).2]
    change B t (X (π₂ v) : E) = (π₂ (B t (X (π₂ v) : E)) : E)
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr hmem]
  have hdim_sum : Module.finrank ℝ W₀ + Module.finrank ℝ W₀ᗮ = n := by
    rw [Submodule.finrank_add_finrank_orthogonal W₀, hn]
  let eIdx : Fin (Module.finrank ℝ W₀) ⊕ Fin (Module.finrank ℝ W₀ᗮ) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hdim_sum)
  let μ : Fin n → ℝ → ℝ := fun k t ↦
    match eIdx.symm k with
    | Sum.inl i => μ₁ i t
    | Sum.inr j => μ₂ j t
  let Pbase : Fin n → ℝ → E →L[ℝ] E := fun k t ↦
    match eIdx.symm k with
    | Sum.inl i => lift₁ (P₁ i t)
    | Sum.inr j => lift₂ (P₂ j t)
  let P : Fin n → ℝ → E →L[ℝ] E := fun k t ↦ U t * Pbase k t * star (U t)
  have _ := hA_cd
  have _ := hA_sa
  refine ⟨r, hr_pos, μ, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    cases h : eIdx.symm k with
    | inl i => simpa only [μ, h] using (hμ₁_cd i).mono hsub'
    | inr j => simpa only [μ, h] using (hμ₂_cd j).mono hsub''
  · intro k
    have hPb : ContDiffOn ℝ ω (Pbase k) (Metric.ball t₀ r) := by
      cases h : eIdx.symm k with
      | inl i =>
        have hfun : Pbase k = lift₁ ∘ P₁ i := by funext t; simp only [Pbase, h]; rfl
        rw [hfun]
        exact lift₁.contDiff.comp_contDiffOn ((hP₁_cd i).mono hsub')
      | inr j =>
        have hfun : Pbase k = lift₂ ∘ P₂ j := by funext t; simp only [Pbase, h]; rfl
        rw [hfun]
        exact lift₂.contDiff.comp_contDiffOn ((hP₂_cd j).mono hsub'')
    exact ((hU_cd.mono hsub2).mul hPb).mul (contDiffOn_star_real (hU_cd.mono hsub2))
  · intro t ht k
    have hPb_sa : IsSelfAdjoint (Pbase k t) := by
      cases h : eIdx.symm k with
      | inl i => simpa only [Pbase, h] using hlift₁_sa _ (hP₁_sa t (hsub' ht) i)
      | inr j => simpa only [Pbase, h] using hlift₂_sa _ (hP₂_sa t (hsub'' ht) j)
    rw [isSelfAdjoint_iff]
    simp only [P, star_mul, star_star, hPb_sa.star_eq, mul_assoc]
  · intro t ht k
    have hPb_id : Pbase k t * Pbase k t = Pbase k t := by
      cases h : eIdx.symm k with
      | inl i => simp only [Pbase, h, hlift₁_mul, hP₁_id t (hsub' ht) i]
      | inr j => simp only [Pbase, h, hlift₂_mul, hP₂_id t (hsub'' ht) j]
    calc P k t * P k t
        = U t * Pbase k t * (star (U t) * U t) * Pbase k t * star (U t) := by
            simp only [P, mul_assoc]
      _ = U t * (Pbase k t * Pbase k t) * star (U t) := by
            rw [hU_orth1 t (hsub2 ht), mul_one]; simp only [mul_assoc]
      _ = P k t := by rw [hPb_id]
  · intro t ht k₁ k₂ hne
    have hPb_orth : Pbase k₁ t * Pbase k₂ t = 0 := by
      have hne' : eIdx.symm k₁ ≠ eIdx.symm k₂ := fun h ↦ hne (eIdx.symm.injective h)
      cases h1 : eIdx.symm k₁ with
      | inl i₁ =>
        cases h2 : eIdx.symm k₂ with
        | inl i₂ =>
          have hi : i₁ ≠ i₂ := fun h ↦ hne' (by rw [h1, h2, h])
          simp only [Pbase, h1, h2, hlift₁_mul, hP₁_orth t (hsub' ht) i₁ i₂ hi, map_zero]
        | inr j₂ =>
          simp only [Pbase, h1, h2, hlift₁₂]
      | inr j₁ =>
        cases h2 : eIdx.symm k₂ with
        | inl i₂ =>
          simp only [Pbase, h1, h2, hlift₂₁]
        | inr j₂ =>
          have hj : j₁ ≠ j₂ := fun h ↦ hne' (by rw [h1, h2, h])
          simp only [Pbase, h1, h2, hlift₂_mul, hP₂_orth t (hsub'' ht) j₁ j₂ hj, map_zero]
    calc P k₁ t * P k₂ t
        = U t * Pbase k₁ t * (star (U t) * U t) * Pbase k₂ t * star (U t) := by
            simp only [P, mul_assoc]
      _ = U t * (Pbase k₁ t * Pbase k₂ t) * star (U t) := by
            rw [hU_orth1 t (hsub2 ht), mul_one]; simp only [mul_assoc]
      _ = 0 := by rw [hPb_orth, mul_zero, zero_mul]
  · intro t ht
    have hsum_base : ∑ k : Fin n, Pbase k t = 1 := by
      have hre : ∑ k : Fin n, Pbase k t =
          ∑ s : Fin (Module.finrank ℝ W₀) ⊕ Fin (Module.finrank ℝ W₀ᗮ),
            match s with
            | Sum.inl i => lift₁ (P₁ i t)
            | Sum.inr j => lift₂ (P₂ j t) :=
        Fintype.sum_equiv eIdx.symm _ _ fun _ ↦ rfl
      rw [hre, Fintype.sum_sum_type, ← map_sum, ← map_sum, hP₁_sum t (hsub' ht),
        hP₂_sum t (hsub'' ht)]
      ext v
      have h1 : lift₁ 1 v = W₀.starProjection v := rfl
      have h2 : lift₂ 1 v = W₀ᗮ.starProjection v := rfl
      rw [add_apply, h1, h2, Submodule.starProjection_orthogonal_val, add_sub_cancel,
        one_apply_eq_self]
    calc ∑ k : Fin n, P k t
        = U t * (∑ k : Fin n, Pbase k t) * star (U t) := by
            simp only [P, Finset.mul_sum, Finset.sum_mul]
      _ = U t * star (U t) := by rw [hsum_base, mul_one]
      _ = 1 := hU_orth2 t (hsub2 ht)
  · intro t ht k h0
    have hPb0 : Pbase k t = 0 := by
      have h1 := congrArg (fun X ↦ star (U t) * X * U t) h0
      simp only [P, mul_zero, zero_mul] at h1
      rw [← mul_assoc, ← mul_assoc, hU_orth1 t (hsub2 ht), one_mul, mul_assoc,
        hU_orth1 t (hsub2 ht), mul_one] at h1
      exact h1
    cases h : eIdx.symm k with
    | inl i =>
      rw [show Pbase k t = lift₁ (P₁ i t) by simp only [Pbase, h]] at hPb0
      apply hP₁_ne t (hsub' ht) i
      ext x
      have hx := congrArg (fun X : E →L[ℝ] E ↦ X (x : E)) hPb0
      change (P₁ i t (π₁ (x : E)) : E) = 0 at hx
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hx
      exact hx
    | inr j =>
      rw [show Pbase k t = lift₂ (P₂ j t) by simp only [Pbase, h]] at hPb0
      apply hP₂_ne t (hsub'' ht) j
      ext x
      have hx := congrArg (fun X : E →L[ℝ] E ↦ X (x : E)) hPb0
      change (P₂ j t (π₂ (x : E)) : E) = 0 at hx
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hx
      exact hx
  · intro t ht k
    have hBP : B t * Pbase k t = μ k t • Pbase k t := by
      cases h : eIdx.symm k with
      | inl i =>
        rw [show Pbase k t = lift₁ (P₁ i t) by simp only [Pbase, h],
          show μ k t = μ₁ i t by simp only [μ, h], hB_lift₁ t (hsub2 ht),
          hP₁_eig t (hsub' ht) i, map_smul]
      | inr j =>
        rw [show Pbase k t = lift₂ (P₂ j t) by simp only [Pbase, h],
          show μ k t = μ₂ j t by simp only [μ, h], hB_lift₂ t (hsub2 ht),
          hP₂_eig t (hsub'' ht) j, map_smul]
    have hA_eq : A t = U t * B t * star (U t) := calc
      A t = (U t * star (U t)) * A t * (U t * star (U t)) := by
            rw [hU_orth2 t (hsub2 ht), one_mul, mul_one]
        _ = U t * (star (U t) * A t * U t) * star (U t) := by simp only [mul_assoc]
        _ = U t * B t * star (U t) := rfl
    calc A t * P k t
        = (U t * B t * star (U t)) * (U t * Pbase k t * star (U t)) := by rw [hA_eq]
      _ = U t * B t * (star (U t) * U t) * Pbase k t * star (U t) := by simp only [mul_assoc]
      _ = U t * (B t * Pbase k t) * star (U t) := by
            rw [hU_orth1 t (hsub2 ht), mul_one]; simp only [mul_assoc]
      _ = U t * (μ k t • Pbase k t) * star (U t) := by rw [hBP]
      _ = μ k t • P k t := by simp only [P, mul_smul_comm, smul_mul_assoc]

/-- Inductive step Case 1: if `A(t₀)` is not a scalar multiple of the identity, then an
analytic self-adjoint family `A` splits locally via a real-analytic orthogonal conjugation
into two strictly smaller invariant subspaces. -/
private theorem exists_analytic_eigenprojection_splitting_of_not_scalar.{u}
    {n : ℕ}
    (ih : ∀ m < n, ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F], Module.finrank ℝ F = m →
      ∀ {B : ℝ → F →L[ℝ] F} {t₀ : ℝ},
      AnalyticAt ℝ B t₀ → (∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (B t)) →
      ∃ (r : ℝ) (_ : 0 < r)
        (μ : Fin m → ℝ → ℝ) (P : Fin m → ℝ → F →L[ℝ] F),
        (∀ i, ContDiffOn ℝ ω (μ i) (Metric.ball t₀ r)) ∧
        (∀ i, ContDiffOn ℝ ω (P i) (Metric.ball t₀ r)) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i, IsSelfAdjoint (P i t)) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t * P i t = P i t) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i j, i ≠ j → P i t * P j t = 0) ∧
        (∀ t ∈ Metric.ball t₀ r, ∑ i, P i t = 1) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t ≠ 0) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i, B t * P i t = μ i t • P i t))
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = n) (hn2 : 2 ≤ n)
    {A : ℝ → E →L[ℝ] E} {t₀ : ℝ}
    (hA_ana : AnalyticAt ℝ A t₀) (hA_sa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (A t))
    (hnot_scalar : ¬ ∃ c : ℝ, A t₀ = c • (1 : E →L[ℝ] E)) :
    ∃ (r : ℝ) (_ : 0 < r)
      (μ : Fin n → ℝ → ℝ) (P : Fin n → ℝ → E →L[ℝ] E),
      (∀ i, ContDiffOn ℝ ω (μ i) (Metric.ball t₀ r)) ∧
      (∀ i, ContDiffOn ℝ ω (P i) (Metric.ball t₀ r)) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, IsSelfAdjoint (P i t)) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t * P i t = P i t) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i j, i ≠ j → P i t * P j t = 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∑ i, P i t = 1) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t ≠ 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, A t * P i t = μ i t • P i t) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hA0_sa : IsSelfAdjoint (A t₀) := hA_sa.self_of_nhds
  have hA0_sym : (A t₀).toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA0_sa
  let eb := hA0_sym.eigenvectorBasis hn
  let ev := hA0_sym.eigenvalues hn
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m_max : ℝ := Finset.univ.sup' hfin_ne ev
  let m_min : ℝ := Finset.univ.inf' hfin_ne ev
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' hfin_ne ev
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' hfin_ne ev
  have hmin_lt_max : m_min < m_max := by
    have hle : m_min ≤ m_max :=
      (Finset.inf'_le ev (Finset.mem_univ i_max)).trans (Finset.le_sup' ev (Finset.mem_univ i_max))
    refine lt_of_le_of_ne hle fun heq ↦ hnot_scalar ⟨m_max, ?_⟩
    ext x
    conv_lhs => rw [← eb.sum_repr' x]
    conv_rhs => rw [← eb.sum_repr' x]
    simp only [map_sum, map_smul, smul_apply, one_apply_eq_self]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : m_min ≤ ev i := Finset.inf'_le ev (Finset.mem_univ i)
    have h2 : ev i ≤ m_max := Finset.le_sup' ev (Finset.mem_univ i)
    have hevi : ev i = m_max := le_antisymm h2 (heq ▸ h1)
    rw [show A t₀ (eb i) = ev i • eb i from hA0_sym.apply_eigenvectorBasis hn i, hevi, smul_comm]
  let S_lt : Finset ℝ := (Finset.univ.image ev).filter (· < m_max)
  have hS_lt_ne : S_lt.Nonempty :=
    ⟨m_min, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i_min, Finset.mem_univ _, hi_min.symm⟩,
      hmin_lt_max⟩⟩
  let m_prev : ℝ := S_lt.max' hS_lt_ne
  have hm_prev_lt : m_prev < m_max := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_lt_ne)).2
  let c : ℝ := (m_prev + m_max) / 2
  have hc_gt : m_prev < c := by simp only [c]; linarith
  have hc_lt : c < m_max := by simp only [c]; linarith
  have hev_ne_c : ∀ i : Fin n, ev i ≠ c := fun i ↦ by
    by_cases hlt : ev i < m_max
    · have hle : ev i ≤ m_prev := Finset.le_max' S_lt (ev i)
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hlt⟩)
      linarith
    · have hge : m_max ≤ ev i := not_lt.mp hlt
      linarith
  have hA0_sub_unit : IsUnit (A t₀ - c • (1 : E →L[ℝ] E)) := by
    apply isUnit_of_injective_clm
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : A t₀ v = c • v := sub_eq_zero.mp hv
    rw [← eb.sum_repr' v]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hinner : ⟪eb i, A t₀ v⟫_ℝ = ev i * ⟪eb i, v⟫_ℝ := by
      have h1 : ⟪eb i, A t₀ v⟫_ℝ = ⟪A t₀ (eb i), v⟫_ℝ := (hA0_sym (eb i) v).symm
      rw [h1, show A t₀ (eb i) = ev i • eb i from hA0_sym.apply_eigenvectorBasis hn i,
        inner_smul_left, RCLike.conj_to_real]
    have hinner2 : ⟪eb i, A t₀ v⟫_ℝ = c * ⟪eb i, v⟫_ℝ := by rw [hv', inner_smul_right]
    have hcoeff : ⟪eb i, v⟫_ℝ = 0 := by
      have hmul : (ev i - c) * ⟪eb i, v⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hev_ne_c i))
    rw [hcoeff, zero_smul]
  set W₀ : Submodule ℝ E :=
    Module.End.pointSpectralSubspace (A t₀ - c • (1 : E →L[ℝ] E)).toLinearMap (Ioi 0)
  have hW0_pos : 0 < Module.finrank ℝ W₀ := by
    have h1 : (A t₀ - c • (1 : E →L[ℝ] E)).toLinearMap = (A t₀).toLinearMap - c • LinearMap.id := by
      ext x; simp
    have hsub := Module.End.pointSpectralSubspace_sub_smul_id
      (A := (A t₀).toLinearMap) (Ω := Ioi 0) c
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsub
    have hmem : eb i_max ∈ W₀ := by
      rw [show W₀ = Module.End.pointSpectralSubspace
        (A t₀ - c • (1 : E →L[ℝ] E)).toLinearMap (Ioi 0) from rfl, h1, hsub]
      exact Module.End.eigenspace_le_pointSpectralSubspace
        (show 0 < ev i_max - c by rw [← hi_max]; exact sub_pos.mpr hc_lt)
        (Module.End.mem_eigenspace_iff.mpr (hA0_sym.apply_eigenvectorBasis hn i_max))
    have hne : (⟨eb i_max, hmem⟩ : W₀) ≠ 0 := fun h ↦
      eb.orthonormal.ne_zero i_max (congrArg Subtype.val h)
    have _ : Nontrivial W₀ := ⟨⟨⟨eb i_max, hmem⟩, 0, hne⟩⟩
    exact Module.finrank_pos
  have hW0p_pos : 0 < Module.finrank ℝ W₀ᗮ := by
    have h1 : (A t₀ - c • (1 : E →L[ℝ] E)).toLinearMap = (A t₀).toLinearMap - c • LinearMap.id := by
      ext x; simp
    have hsub := Module.End.pointSpectralSubspace_sub_smul_id
      (A := (A t₀).toLinearMap) (Ω := Ioi 0) c
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsub
    have hmem : eb i_min ∈ W₀ᗮ := by
      rw [show W₀ = Module.End.pointSpectralSubspace
        (A t₀ - c • (1 : E →L[ℝ] E)).toLinearMap (Ioi 0) from rfl, h1, hsub,
        hA0_sym.orthogonal_pointSpectralSubspace]
      have hmin_le : m_min ≤ m_prev := Finset.le_max' S_lt m_min
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i_min, Finset.mem_univ _, hi_min.symm⟩,
          hmin_lt_max⟩)
      exact Module.End.eigenspace_le_pointSpectralSubspace
        (show ¬ (0 < ev i_min - c) by rw [← hi_min]; linarith)
        (Module.End.mem_eigenspace_iff.mpr (hA0_sym.apply_eigenvectorBasis hn i_min))
    have hne : (⟨eb i_min, hmem⟩ : W₀ᗮ) ≠ 0 := fun h ↦
      eb.orthonormal.ne_zero i_min (congrArg Subtype.val h)
    have _ : Nontrivial W₀ᗮ := ⟨⟨⟨eb i_min, hmem⟩, 0, hne⟩⟩
    exact Module.finrank_pos
  have hdim_sum : Module.finrank ℝ W₀ + Module.finrank ℝ W₀ᗮ = n := by
    rw [Submodule.finrank_add_finrank_orthogonal W₀, hn]
  have hn1_lt : Module.finrank ℝ W₀ < n := by omega
  have hn2_lt : Module.finrank ℝ W₀ᗮ < n := by omega
  obtain ⟨r₂, hr₂_pos, U, hA_cd2, hA_sa2, hU_cd, hU_orth1, hU_orth2, hB_comm⟩ :=
    exists_analytic_spectral_intertwiner hA_ana hA_sa hA0_sub_unit
  let B : ℝ → E →L[ℝ] E := fun t ↦ star (U t) * A t * U t
  have hB_cd : ContDiffOn ℝ ω B (Metric.ball t₀ r₂) :=
    ((contDiffOn_star_real hU_cd).mul hA_cd2).mul hU_cd
  have hB_sa : ∀ t ∈ Metric.ball t₀ r₂, IsSelfAdjoint (B t) := fun t ht ↦ by
    rw [isSelfAdjoint_iff]
    simp only [B, star_mul, star_star, (hA_sa2 t ht).star_eq, mul_assoc]
  let rest₁ : (E →L[ℝ] E) →L[ℝ] (W₀ →L[ℝ] W₀) :=
    (ContinuousLinearMap.compL ℝ W₀ E W₀ W₀.orthogonalProjectionOnto).comp
      ((ContinuousLinearMap.compL ℝ W₀ E E).flip W₀.subtypeL)
  let rest₂ : (E →L[ℝ] E) →L[ℝ] (W₀ᗮ →L[ℝ] W₀ᗮ) :=
    (ContinuousLinearMap.compL ℝ W₀ᗮ E W₀ᗮ W₀ᗮ.orthogonalProjectionOnto).comp
      ((ContinuousLinearMap.compL ℝ W₀ᗮ E E).flip W₀ᗮ.subtypeL)
  let B₁ : ℝ → W₀ →L[ℝ] W₀ := fun t ↦ rest₁ (B t)
  let B₂ : ℝ → W₀ᗮ →L[ℝ] W₀ᗮ := fun t ↦ rest₂ (B t)
  have hB₁_ana : AnalyticAt ℝ B₁ t₀ :=
    ((rest₁.contDiff.comp_contDiffOn hB_cd).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos))).analyticAt
  have hB₂_ana : AnalyticAt ℝ B₂ t₀ :=
    ((rest₂.contDiff.comp_contDiffOn hB_cd).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos))).analyticAt
  have hB₁_sa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (B₁ t) := by
    filter_upwards [Metric.ball_mem_nhds t₀ hr₂_pos] with t ht
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hB_sa t ht)
    have hmemx : B t (x : E) ∈ W₀ := by
      rw [← Submodule.starProjection_eq_self_iff]
      change (W₀.starProjection * B t) (x : E) = B t (x : E)
      rw [← hB_comm t ht, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr x.2]
    have hmemy : B t (y : E) ∈ W₀ := by
      rw [← Submodule.starProjection_eq_self_iff]
      change (W₀.starProjection * B t) (y : E) = B t (y : E)
      rw [← hB_comm t ht, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr y.2]
    change ⟪(W₀.orthogonalProjectionOnto (B t (x : E)) : E), (y : E)⟫_ℝ =
      ⟪(x : E), (W₀.orthogonalProjectionOnto (B t (y : E)) : E)⟫_ℝ
    simp only [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr hmemx,
      Submodule.starProjection_eq_self_iff.mpr hmemy]
    exact hsym x y
  have hB₂_sa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (B₂ t) := by
    filter_upwards [Metric.ball_mem_nhds t₀ hr₂_pos] with t ht
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hB_sa t ht)
    have hQ0p : W₀ᗮ.starProjection = 1 - W₀.starProjection :=
      Submodule.starProjection_orthogonal' W₀
    have hcommp : (1 - W₀.starProjection) * B t = B t * (1 - W₀.starProjection) := by
      rw [sub_mul, mul_sub, one_mul, mul_one]
      have h := hB_comm t ht
      change B t * W₀.starProjection = W₀.starProjection * B t at h
      rw [h]
    have hmemx : B t (x : E) ∈ W₀ᗮ := by
      rw [← Submodule.starProjection_eq_self_iff, hQ0p]
      change ((1 - W₀.starProjection) * B t) (x : E) = B t (x : E)
      rw [hcommp, mul_apply_eq_comp, ← hQ0p, Submodule.starProjection_eq_self_iff.mpr x.2]
    have hmemy : B t (y : E) ∈ W₀ᗮ := by
      rw [← Submodule.starProjection_eq_self_iff, hQ0p]
      change ((1 - W₀.starProjection) * B t) (y : E) = B t (y : E)
      rw [hcommp, mul_apply_eq_comp, ← hQ0p, Submodule.starProjection_eq_self_iff.mpr y.2]
    change ⟪(W₀ᗮ.orthogonalProjectionOnto (B t (x : E)) : E), (y : E)⟫_ℝ =
      ⟪(x : E), (W₀ᗮ.orthogonalProjectionOnto (B t (y : E)) : E)⟫_ℝ
    simp only [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr hmemx,
      Submodule.starProjection_eq_self_iff.mpr hmemy]
    exact hsym x y
  obtain ⟨r', hr'_pos, μ₁, P₁, hμ₁_cd, hP₁_cd, hP₁_sa, hP₁_id, hP₁_orth, hP₁_sum, hP₁_ne,
      hP₁_eig⟩ :=
    ih (Module.finrank ℝ W₀) hn1_lt W₀ rfl hB₁_ana hB₁_sa
  obtain ⟨r'', hr''_pos, μ₂, P₂, hμ₂_cd, hP₂_cd, hP₂_sa, hP₂_id, hP₂_orth, hP₂_sum, hP₂_ne,
      hP₂_eig⟩ :=
    ih (Module.finrank ℝ W₀ᗮ) hn2_lt W₀ᗮ rfl hB₂_ana hB₂_sa
  exact combine_subspace_splittings hn W₀ hr₂_pos hA_cd2 hA_sa2 hU_cd hU_orth1 hU_orth2 hB_comm
    hr'_pos hr''_pos hμ₁_cd hP₁_cd hP₁_sa hP₁_id hP₁_orth hP₁_sum hP₁_ne hP₁_eig
    hμ₂_cd hP₂_cd hP₂_sa hP₂_id hP₂_orth hP₂_sum hP₂_ne hP₂_eig

/-- **Kato's Local Real-Analytic Spectral Splitting Theorem** (T. Kato, *Perturbation Theory for
Linear Operators*, Theorem II.6.1): any real-analytic family `A : ℝ → E →L[ℝ] E` of self-adjoint
operators on a finite-dimensional real inner product space admits, on an open ball around `t₀`,
`dim E` real-analytic eigenvalue functions `μ_i` and mutually orthogonal nonzero rank-1
real-analytic eigenprojections `P_i` summing to the identity. -/
theorem exists_analytic_eigenprojection_splitting.{u} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {t₀ : ℝ}
    (hA_ana : AnalyticAt ℝ A t₀) (hA_sa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (A t)) :
    ∃ (r : ℝ) (_ : 0 < r)
      (μ : Fin (Module.finrank ℝ E) → ℝ → ℝ)
      (P : Fin (Module.finrank ℝ E) → ℝ → E →L[ℝ] E),
      (∀ i, ContDiffOn ℝ ω (μ i) (Metric.ball t₀ r)) ∧
      (∀ i, ContDiffOn ℝ ω (P i) (Metric.ball t₀ r)) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, IsSelfAdjoint (P i t)) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t * P i t = P i t) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i j, i ≠ j → P i t * P j t = 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∑ i, P i t = 1) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t ≠ 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ i, A t * P i t = μ i t • P i t) := by
  suffices h : ∀ n : ℕ, ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F], Module.finrank ℝ F = n →
      ∀ {B : ℝ → F →L[ℝ] F} {t₀ : ℝ},
      AnalyticAt ℝ B t₀ → (∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (B t)) →
      ∃ (r : ℝ) (_ : 0 < r)
        (μ : Fin n → ℝ → ℝ) (P : Fin n → ℝ → F →L[ℝ] F),
        (∀ i, ContDiffOn ℝ ω (μ i) (Metric.ball t₀ r)) ∧
        (∀ i, ContDiffOn ℝ ω (P i) (Metric.ball t₀ r)) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i, IsSelfAdjoint (P i t)) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t * P i t = P i t) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i j, i ≠ j → P i t * P j t = 0) ∧
        (∀ t ∈ Metric.ball t₀ r, ∑ i, P i t = 1) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i, P i t ≠ 0) ∧
        (∀ t ∈ Metric.ball t₀ r, ∀ i, B t * P i t = μ i t • P i t) by
    exact h (Module.finrank ℝ E) E rfl hA_ana hA_sa
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F _ _ _ hn B t₀ hB_ana hB_sa
    let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
    rcases n with _ | _ | n'
    · -- Dimension 0
      have _ : Subsingleton F := Module.finrank_zero_iff.mp hn
      refine ⟨1, zero_lt_one, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun _ _ i ↦ i.elim0, fun _ _ i ↦ i.elim0, fun _ _ i ↦ i.elim0, ?_,
        fun _ _ i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
      intro _ _; ext _; exact Subsingleton.elim _ _
    · -- Dimension 1
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hB_ana.eventually_analyticAt
      have hB_cd : ContDiffOn ℝ ω B (Metric.ball t₀ r) :=
        AnalyticOnNhd.contDiffOn_of_completeSpace hr
      let b := stdOrthonormalBasis ℝ F
      let e₀ : F := b ⟨0, by omega⟩
      have he₀_norm : ‖e₀‖ = 1 := b.orthonormal.1 _
      have he₀_ne : e₀ ≠ 0 := by intro h0; simp [h0] at he₀_norm
      have hvec : ∀ v : F, v = ⟪e₀, v⟫_ℝ • e₀ := fun v ↦ by
        conv_lhs => rw [← b.sum_repr' v]
        have hcard : ∀ i : Fin (Module.finrank ℝ F), i = ⟨0, by omega⟩ := fun i ↦
          Fin.ext (by omega)
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi ↦ (hi (hcard i)).elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
      let φ : (F →L[ℝ] F) →L[ℝ] ℝ := (innerSL ℝ e₀).comp (ContinuousLinearMap.apply ℝ F e₀)
      let μ : Fin 1 → ℝ → ℝ := fun _ t ↦ φ (B t)
      let P : Fin 1 → ℝ → F →L[ℝ] F := fun _ _ ↦ 1
      refine ⟨r, hr_pos, μ, P, fun _ ↦ φ.contDiff.comp_contDiffOn hB_cd,
        fun _ ↦ contDiffOn_const, fun _ _ _ ↦ IsSelfAdjoint.one _,
        fun _ _ _ ↦ mul_one 1, fun _ _ i j hij ↦ (hij (Fin.ext (by omega))).elim,
        fun _ _ ↦ by simp [P], ?_, ?_⟩
      · intro _ _ _ h10
        have := congrArg (fun X : F →L[ℝ] F ↦ X e₀) h10
        exact he₀_ne (by simpa [P] using this)
      · intro t _ _
        ext v
        simp only [P, μ, φ, mul_one, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply, innerSL_apply_apply]
        conv_lhs => rw [hvec v]
        rw [map_smul, hvec (B t e₀), smul_comm, ← hvec v]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
    · -- Dimension `n' + 2 ≥ 2`
      set m : ℕ := n' + 2
      have hm2 : 2 ≤ m := by omega
      by_cases hnot_sc : ¬ ∃ c : ℝ, B t₀ = c • (1 : F →L[ℝ] F)
      · exact exists_analytic_eigenprojection_splitting_of_not_scalar ih hn hm2 hB_ana hB_sa hnot_sc
      · -- Case 2: `B t₀` is scalar; subtract trace average `α t := tr(B t) / m`.
        let α : ℝ → ℝ := fun t ↦ opTraceR (B t) / (m : ℝ)
        let D : ℝ → F →L[ℝ] F := fun t ↦ B t - α t • (1 : F →L[ℝ] F)
        have hα_ana : AnalyticAt ℝ α t₀ :=
          ((opTraceR (E := F)).analyticAt (B t₀)).comp hB_ana |>.div analyticAt_const
            (Nat.cast_ne_zero.mpr (by omega))
        have hD_ana : AnalyticAt ℝ D t₀ := hB_ana.sub (hα_ana.smul analyticAt_const)
        have htrD : ∀ t, opTraceR (D t) = 0 := fun t ↦ by
          simp only [D, α, map_sub, map_smul, smul_eq_mul, opTraceR_one, hn]
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm0]
          ring
        by_cases hD0 : ∀ᶠ t in 𝓝 t₀, D t = 0
        · -- Subcase 2a: `B t = α t • 1` identically near `t₀`.
          obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp
            (hα_ana.eventually_analyticAt.and hD0)
          have hα_cd : ContDiffOn ℝ ω α (Metric.ball t₀ r) :=
            AnalyticOnNhd.contDiffOn_of_completeSpace fun t ht ↦ (hr t ht).1
          let b := stdOrthonormalBasis ℝ F
          let eFin : Fin m ≃ Fin (Module.finrank ℝ F) := finCongr hn.symm
          let P : Fin m → ℝ → F →L[ℝ] F := fun i _ ↦ (ℝ ∙ b (eFin i)).starProjection
          refine ⟨r, hr_pos, fun _ t ↦ α t, P, fun _ ↦ hα_cd, fun _ ↦ contDiffOn_const,
            fun _ _ _ ↦ ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
              (Submodule.starProjection_isSymmetric _),
            fun _ _ i ↦ by ext x; simp [P, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff],
            ?_, ?_, ?_, ?_⟩
          · intro _ _ i j hij
            ext x
            have hne : eFin i ≠ eFin j := fun h ↦ hij (eFin.injective h)
            have horth : b (eFin j) ∈ (ℝ ∙ b (eFin i))ᗮ := by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
              exact b.orthonormal.2 hne.symm
            have hmem : P j 0 x ∈ (ℝ ∙ b (eFin i))ᗮ := by
              obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
                (Submodule.starProjection_apply_mem (ℝ ∙ b (eFin j)) x)
              rw [show P j 0 x = c • b (eFin j) from hc.symm]
              exact Submodule.smul_mem _ c horth
            simp only [P, mul_apply_eq_comp, zero_apply]
            exact Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _)
              (by simpa using hmem)
          · intro _ _
            ext x
            rw [sum_apply, one_apply_eq_self]
            have hPi : ∀ i : Fin m, P i 0 x = ⟪b (eFin i), x⟫_ℝ • b (eFin i) := fun i ↦ by
              refine Submodule.eq_starProjection_of_mem_orthogonal
                (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))) ?_
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
              rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
                b.orthonormal.1 _, one_pow, mul_one, sub_self]
            conv_rhs => rw [← b.sum_repr' x]
            rw [← Fintype.sum_equiv eFin (fun i ↦ P i 0 x) (fun j ↦ ⟪b j, x⟫_ℝ • b j)
              (fun i ↦ hPi i)]
          · intro _ _ i h0
            have h1 := congrArg (fun X : F →L[ℝ] F ↦ X (b (eFin i))) h0
            have hfix : P i 0 (b (eFin i)) = b (eFin i) :=
              Submodule.starProjection_eq_self_iff.mpr
                (Submodule.subset_span (Set.mem_singleton _))
            rw [hfix, zero_apply] at h1
            exact b.orthonormal.ne_zero (eFin i) h1
          · intro t ht i
            have hBt : B t = α t • (1 : F →L[ℝ] F) := sub_eq_zero.mp (hr t ht).2
            rw [hBt, smul_mul_assoc, one_mul]
        · -- Subcase 2b: factor out `(t - t₀)^k` from `D t` using `IsolatedZeros`.
          obtain ⟨k, G, hG_ana, hG0_ne, hDG⟩ :=
            (hD_ana.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hD0
          have hG_sa_ne : ∀ᶠ t in 𝓝[≠] t₀, IsSelfAdjoint (G t) := by
            filter_upwards [nhdsWithin_le_nhds (hB_sa.and hDG), self_mem_nhdsWithin] with t
              ⟨hsa, hEq⟩ hne
            have hD_sa : IsSelfAdjoint (D t) :=
              hsa.sub (isSelfAdjoint_smul_real (IsSelfAdjoint.one _) (α t))
            have hpow_ne : (t - t₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hne)
            have hG_eq : G t = ((t - t₀) ^ k)⁻¹ • D t := by
              rw [hEq, inv_smul_smul₀ hpow_ne]
            rw [hG_eq]
            exact isSelfAdjoint_smul_real hD_sa _
          have hG0_sa : IsSelfAdjoint (G t₀) := by
            rw [isSelfAdjoint_iff]
            have hcont : ContinuousAt (fun t ↦ star (G t) - G t) t₀ :=
              ((starCLM (E := F)).continuous.continuousAt.comp hG_ana.continuousAt).sub
                hG_ana.continuousAt
            have hzero : ∀ᶠ t in 𝓝[≠] t₀, star (G t) - G t = 0 := by
              filter_upwards [hG_sa_ne] with t ht
              rw [ht.star_eq, sub_self]
            have htend1 : Tendsto (fun t ↦ star (G t) - G t) (𝓝[≠] t₀) (𝓝 (star (G t₀) - G t₀)) :=
              hcont.tendsto.mono_left nhdsWithin_le_nhds
            have htend2 : Tendsto (fun t ↦ star (G t) - G t) (𝓝[≠] t₀) (𝓝 0) :=
              tendsto_const_nhds.congr' (by filter_upwards [hzero] with t ht; exact ht.symm)
            exact sub_eq_zero.mp (tendsto_nhds_unique htend1 htend2)
          have hG_sa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (G t) := by
            rw [Metric.eventually_nhds_iff_ball]
            obtain ⟨r0, hr0_pos, hr0⟩ := Metric.eventually_nhds_iff_ball.mp (hB_sa.and hDG)
            refine ⟨r0, hr0_pos, fun t ht ↦ ?_⟩
            by_cases hteq : t = t₀
            · subst hteq; exact hG0_sa
            · have hD_sa : IsSelfAdjoint (D t) :=
                (hr0 t ht).1.sub (isSelfAdjoint_smul_real (IsSelfAdjoint.one _) (α t))
              have hpow_ne : (t - t₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hteq)
              have hG_eq : G t = ((t - t₀) ^ k)⁻¹ • D t := by
                rw [(hr0 t ht).2, inv_smul_smul₀ hpow_ne]
              rw [hG_eq]
              exact isSelfAdjoint_smul_real hD_sa _
          have htrG0 : opTraceR (G t₀) = 0 := by
            have hcont : ContinuousAt (fun t ↦ opTraceR (G t)) t₀ :=
              (opTraceR (E := F)).continuous.continuousAt.comp hG_ana.continuousAt
            have hzero : ∀ᶠ t in 𝓝[≠] t₀, opTraceR (G t) = 0 := by
              filter_upwards [nhdsWithin_le_nhds hDG, self_mem_nhdsWithin] with t hEq hne
              have hpow_ne : (t - t₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hne)
              have h0 := htrD t
              rw [hEq, map_smul, smul_eq_mul] at h0
              exact (mul_eq_zero.mp h0).resolve_left hpow_ne
            have htend1 : Tendsto (fun t ↦ opTraceR (G t)) (𝓝[≠] t₀) (𝓝 (opTraceR (G t₀))) :=
              hcont.tendsto.mono_left nhdsWithin_le_nhds
            have htend2 : Tendsto (fun t ↦ opTraceR (G t)) (𝓝[≠] t₀) (𝓝 0) :=
              tendsto_const_nhds.congr' (by filter_upwards [hzero] with t ht; exact ht.symm)
            exact tendsto_nhds_unique htend1 htend2
          have hG0_not_sc : ¬ ∃ c : ℝ, G t₀ = c • (1 : F →L[ℝ] F) := by
            rintro ⟨c, hc⟩
            have h0 := htrG0
            rw [hc, map_smul, smul_eq_mul, opTraceR_one, hn] at h0
            have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr (by omega))
            exact hG0_ne (by rw [hc, hc0, zero_smul])
          obtain ⟨r₁, hr₁_pos, ν, P, hν_cd, hP_cd, hP_sa, hP_id, hP_orth, hP_sum, hP_ne,
              hP_eig⟩ :=
            exists_analytic_eigenprojection_splitting_of_not_scalar ih hn hm2 hG_ana hG_sa
              hG0_not_sc
          obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff_ball.mp
            (hα_ana.eventually_analyticAt.and hDG)
          let r : ℝ := min r₁ r₂
          have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
          have hsub1 : Metric.ball t₀ r ⊆ Metric.ball t₀ r₁ :=
            Metric.ball_subset_ball (min_le_left _ _)
          have hsub2 : Metric.ball t₀ r ⊆ Metric.ball t₀ r₂ :=
            Metric.ball_subset_ball (min_le_right _ _)
          have hα_cd : ContDiffOn ℝ ω α (Metric.ball t₀ r) :=
            AnalyticOnNhd.contDiffOn_of_completeSpace fun t ht ↦ (hr₂ t (hsub2 ht)).1
          let μ : Fin m → ℝ → ℝ := fun i t ↦ α t + (t - t₀) ^ k * ν i t
          refine ⟨r, hr_pos, μ, P, ?_, fun i ↦ (hP_cd i).mono hsub1,
            fun t ht ↦ hP_sa t (hsub1 ht), fun t ht ↦ hP_id t (hsub1 ht),
            fun t ht ↦ hP_orth t (hsub1 ht), fun t ht ↦ hP_sum t (hsub1 ht),
            fun t ht ↦ hP_ne t (hsub1 ht), ?_⟩
          · intro i
            exact hα_cd.add (((contDiffOn_id.sub contDiffOn_const).pow k).mul
              ((hν_cd i).mono hsub1))
          · intro t ht i
            have hBt : B t = α t • (1 : F →L[ℝ] F) + (t - t₀) ^ k • G t := by
              have hEq := (hr₂ t (hsub2 ht)).2
              exact eq_add_of_sub_eq' hEq
            calc B t * P i t
                = (α t • (1 : F →L[ℝ] F) + (t - t₀) ^ k • G t) * P i t := by rw [hBt]
              _ = α t • P i t + (t - t₀) ^ k • (G t * P i t) := by
                    simp only [add_mul, smul_mul_assoc, one_mul]
              _ = α t • P i t + (t - t₀) ^ k • (ν i t • P i t) := by
                    rw [hP_eig t (hsub1 ht) i]
              _ = μ i t • P i t := by rw [smul_smul, ← add_smul]

end LocalAnalyticSplitting

end Papers.arxiv_2302_04968
