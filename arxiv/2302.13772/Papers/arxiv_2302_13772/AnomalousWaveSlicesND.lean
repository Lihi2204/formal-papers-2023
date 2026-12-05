module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.AnomalousWavePropagation1D
public import Papers.arxiv_2302_13772.AnomalousWavePropagationND

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Fixed-Time Spatial Slice Regularity for Higher-Dimensional Anomalous Waves

This module establishes the `C(ℝ; H^s_loc(ℝ^n)) ∩ C^1(ℝ; H^{s-1}_loc(ℝ^n))` time-slice regularity
for subluminal higher-dimensional anomalous wave solutions in Section 1 (`lines 196–197`) and
Section 7 (`\label{sec:ndim}`, lines 664–686) of Heiko Gimperlein and Michael Oberguggenberger,
*"Solutions to semilinear wave equations of very low regularity"* (`arXiv:2302.13772`):

* `spatialBoostAutND`, `lorentzBoostND_spatial_eq`: decomposes the spatial coordinate of a rotated
  subluminal Lorentz boost `e = (spatialRotationSpacetimeND n R).trans (lorentzBoostND n hn θ)` at
  fixed time `t` as `(e (x, t))_1 = A x + t • w` for an invertible linear map
  `A : SpaceND n ≃L[ℝ] SpaceND n` and shift velocity `w : SpaceND n`.
* `spatialSliceND`, `memDistributionSobolevLoc_spatialSliceND`,
  `continuous_and_contDiff_one_cutoff_spatialSliceND`: defines the distributional fixed-time slice
  `x ↦ u₀(A x + t • w)` on `SpaceND n` and proves that every smooth compactly supported cutoff
  curve `t ↦ ψ · spatialSliceND A w t u₀` belongs to `C(ℝ; H^s(ℝ^n)) ∩ C^1(ℝ; H^{s-1}(ℝ^n))`
  whenever `u₀ ∈ H^s_loc(ℝ^n)`.
* `anomalousWaveND_subluminal_slices_C0_C1`: for any `n ≥ 3`, `s < n / 2`, and subluminal velocity
  `v : SpaceND n` (`‖v‖ < 1`), constructs `λ < 0`, `p ≥ 2` with `n < (n - 2) p`, `A > 0`, and a
  subluminal Lorentz-plus-rotation transformation `e` such that `U_A = e^*(u_A ⊗ 1)` solves the
  unmodified semilinear wave equation `□ U_A = +e^*(u_A^p ⊗ 1)` in `H^s_loc(ℝ^{n+1})` with
  `sing supp U_A = {(x, t) : x = t • v}` and `C(ℝ; H^s_loc(ℝ^n)) ∩ C^1(ℝ; H^{s-1}_loc(ℝ^n))`
  fixed-time spatial slices.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section AnomalousWaveSlicesND

private lemma euclideanSpace_single_apply_slices {n : ℕ} (i : Fin n) (a : ℝ) (j : Fin n) :
    (EuclideanSpace.single i a).ofLp j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

private lemma globalPullback_smul_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (c : ℂ) (U : 𝓓'((⊤ : Opens E), ℂ)) :
    globalPullback e (c • U) = c • globalPullback e U := by
  ext φ
  simp only [globalPullback_def, Distribution.compCLMOfContinuousLinearEquiv_apply, smul_apply,
    smul_eq_mul, Complex.real_smul]
  ring

private lemma globalPullback_trans_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₁ e₂ : E ≃L[ℝ] E) (U : 𝓓'((⊤ : Opens E), ℂ)) :
    globalPullback (e₁.trans e₂) U = globalPullback e₁ (globalPullback e₂ U) := by
  ext φ
  simp only [globalPullback_def, Distribution.compCLMOfContinuousLinearEquiv_apply]
  have hdet : |LinearMap.det ((e₁.trans e₂ : E ≃L[ℝ] E) : E →ₗ[ℝ] E)|⁻¹ =
      |LinearMap.det (e₁ : E →ₗ[ℝ] E)|⁻¹ * |LinearMap.det (e₂ : E →ₗ[ℝ] E)|⁻¹ := by
    have hcomp : ((e₁.trans e₂ : E ≃L[ℝ] E) : E →ₗ[ℝ] E) =
        (e₂ : E →ₗ[ℝ] E).comp (e₁ : E →ₗ[ℝ] E) := rfl
    rw [hcomp, LinearMap.det_comp, abs_mul, mul_inv, mul_comm]
  let φ₁ : 𝓓((⊤ : Opens E), ℝ) := e₁.transportTestFunction (mapsTo_univ _ _) φ
  have htr : ((e₁.trans e₂).transportTestFunction (mapsTo_univ _ _) φ : 𝓓((⊤ : Opens E), ℝ)) =
      e₂.transportTestFunction (mapsTo_univ _ _) φ₁ := by
    refine TestFunction.ext fun x ↦ ?_
    simp only [ContinuousLinearEquiv.transportTestFunction_apply, φ₁]
    rfl
  rw [hdet, htr, smul_smul]

private lemma exists_rot_align_slices {n : ℕ} (hn : 1 ≤ n) (v : SpaceND n) :
    ∃ R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n,
      R v = ‖v‖ • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  by_cases hv : v = 0
  · subst hv; exact ⟨LinearIsometryEquiv.refl ℝ (SpaceND n), by simp⟩
  · have hfin : Module.finrank ℝ (SpaceND n) = n := finrank_euclideanSpace_fin
    let j₀ : Fin (Module.finrank ℝ (SpaceND n)) := ⟨0, by rw [hfin]; omega⟩
    obtain ⟨f, hf⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval v j₀
    let c : EuclideanSpace ℝ (Fin (Module.finrank ℝ (SpaceND n))) ≃ₗᵢ[ℝ] SpaceND n :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin)
    let R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n := f.trans c
    have hinner : ∀ x : SpaceND n, inner ℝ v x = ‖v‖ * (R x).ofLp i₀ := fun x ↦ by
      have h0 : (c (f x)).ofLp i₀ = (f x).ofLp j₀ := rfl
      change inner ℝ v x = ‖v‖ * (c (f x)).ofLp i₀
      rw [h0]; exact hf x
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hR0 : (R v).ofLp i₀ = ‖v‖ := by
      have h1 := hinner v; rw [real_inner_self_eq_norm_sq] at h1; nlinarith
    have hR_norm : ‖R v‖ ^ 2 = ‖v‖ ^ 2 := by rw [R.norm_map]
    rw [EuclideanSpace.norm_sq_eq] at hR_norm
    simp only [Real.norm_eq_abs, sq_abs] at hR_norm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hR0] at hR_norm
    have hsum0 : ∑ k ∈ Finset.univ.erase i₀, ((R v).ofLp k) ^ 2 = 0 := by linarith
    have hk0 : ∀ k ∈ Finset.univ.erase i₀, ((R v).ofLp k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum0
    refine ⟨R, ?_⟩
    ext k
    by_cases hk : k = i₀
    · subst hk; simp [hR0, i₀]
    · have hsq0 := hk0 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      simp [sq_eq_zero_iff.mp hsq0, hk, i₀]

private lemma exists_rapidity_slices (u : ℝ) :
    ∃ θ : ℝ, Real.sinh θ = u ∧ Real.cosh θ = Real.sqrt (u ^ 2 + 1) := by
  let r : ℝ := Real.sqrt (u ^ 2 + 1)
  have hr2 : r ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hr_gt : |u| < r := by
    have hsq : |u| ^ 2 < r ^ 2 := by rw [sq_abs, hr2]; linarith
    nlinarith [abs_nonneg u, Real.sqrt_nonneg (u ^ 2 + 1)]
  have hpos : 0 < u + r := by linarith [neg_abs_le u]
  have hinv : (u + r)⁻¹ = r - u :=
    inv_eq_of_mul_eq_one_right (by
      calc (u + r) * (r - u) = r ^ 2 - u ^ 2 := by ring
        _ = 1 := by rw [hr2]; ring)
  refine ⟨Real.log (u + r), ?_, ?_⟩
  · rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]; ring
  · rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]; ring

/-- Spatial scaling automorphism `y ↦ y + (y₀ (cosh θ - 1)) e₀` on `SpaceND n`, matching the
fixed-time linear spatial action of `lorentzBoostND n hn θ`. -/
def spatialBoostAutND (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) : SpaceND n ≃L[ℝ] SpaceND n :=
  let i₀ : Fin n := ⟨0, hn⟩
  let a : ℝ := Real.cosh θ
  have ha : a ≠ 0 := (Real.cosh_pos θ).ne'
  let step (c : ℝ) (y : SpaceND n) : SpaceND n :=
    y + (y.ofLp i₀ * (c - 1)) • EuclideanSpace.single i₀ (1 : ℝ)
  have hinv : ∀ (c c' : ℝ), c * c' = 1 → ∀ y : SpaceND n, step c' (step c y) = y :=
      fun c c' hcc' y ↦ by
    dsimp only [step]
    apply WithLp.ofLp_injective (p := 2)
    ext j
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      euclideanSpace_single_apply_slices, smul_eq_mul]
    by_cases hj : j = i₀
    · subst hj; simp only [ite_true, mul_one]; linear_combination y.ofLp i₀ * hcc'
    · simp [hj]
  let e : SpaceND n ≃ₗ[ℝ] SpaceND n :=
    { toFun := step a
      invFun := step a⁻¹
      left_inv := hinv a a⁻¹ (mul_inv_cancel₀ ha)
      right_inv := hinv a⁻¹ a (inv_mul_cancel₀ ha)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective (p := 2); ext j
        simp only [step, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          euclideanSpace_single_apply_slices, smul_eq_mul]
        by_cases hj : j = i₀
        · subst hj; simp; ring
        · simp [hj]
      map_smul' := fun r x ↦ by
        apply WithLp.ofLp_injective (p := 2); ext j
        simp only [step, RingHom.id_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, euclideanSpace_single_apply_slices, smul_eq_mul]
        by_cases hj : j = i₀
        · subst hj; simp; ring
        · simp [hj] }
  e.toContinuousLinearEquiv

@[simp]
theorem spatialBoostAutND_apply (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (y : SpaceND n) :
    spatialBoostAutND n hn θ y =
      y + (y.ofLp ⟨0, hn⟩ * (Real.cosh θ - 1)) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) :=
  rfl

/-- Spatial-coordinate decomposition of a rotated subluminal Lorentz boost at fixed time `t`:
`((spatialRotationSpacetimeND n R).trans (lorentzBoostND n hn θ)) (x, t)` has spatial part
`A x + t • w` with `A = R.toContinuousLinearEquiv.trans (spatialBoostAutND n hn θ)` and
`w = Real.sinh θ • e₀`. -/
theorem lorentzBoostND_spatial_eq (n : ℕ) (hn : 1 ≤ n) (R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n) (θ : ℝ)
    (x : SpaceND n) (t : ℝ) :
    (((spatialRotationSpacetimeND n R).trans (lorentzBoostND n hn θ))
      (WithLp.toLp 2 (x, t))).ofLp.1 =
      (R.toContinuousLinearEquiv.trans (spatialBoostAutND n hn θ)) x +
        t • (Real.sinh θ • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) := by
  apply WithLp.ofLp_injective (p := 2); ext j
  have h1 : (((spatialRotationSpacetimeND n R).trans (lorentzBoostND n hn θ))
      (WithLp.toLp 2 (x, t))).ofLp.1.ofLp j =
      (R x).ofLp j + ((R x).ofLp ⟨0, hn⟩ * (Real.cosh θ - 1) + t * Real.sinh θ) *
        (if j = ⟨0, hn⟩ then 1 else 0) := by
    change (R x).ofLp j + ((R x).ofLp ⟨0, hn⟩ * (Real.cosh θ - 1) + t * Real.sinh θ) *
        (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)).ofLp j = _
    rw [euclideanSpace_single_apply_slices]
  have h2 : ((R.toContinuousLinearEquiv.trans (spatialBoostAutND n hn θ)) x +
      t • (Real.sinh θ • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))).ofLp j =
      (R x).ofLp j + (R x).ofLp ⟨0, hn⟩ * (Real.cosh θ - 1) *
        (if j = ⟨0, hn⟩ then 1 else 0) +
      t * (Real.sinh θ * (if j = ⟨0, hn⟩ then 1 else 0)) := by
    simp only [ContinuousLinearEquiv.trans_apply, spatialBoostAutND_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, euclideanSpace_single_apply_slices, smul_eq_mul]
  rw [h1, h2]; ring

/-- Fixed-time spatial slice `x ↦ u₀(A x + t • w)` of a distribution `u₀` on `SpaceND n`,
defined via linear pullback by `A : SpaceND n ≃L[ℝ] SpaceND n` composed with translation by
`A.symm (t • w)`. -/
def spatialSliceND {n : ℕ} (A : SpaceND n ≃L[ℝ] SpaceND n) (w : SpaceND n) (t : ℝ)
    (u₀ : 𝓓'((⊤ : Opens (SpaceND n)), ℂ)) : 𝓓'((⊤ : Opens (SpaceND n)), ℂ) :=
  let c : SpaceND n := A.symm (t • w)
  let P (K : Compacts (SpaceND n)) :
      𝓓^{⊤}_{K}(SpaceND n, ℝ) →L[ℝ]
        𝓓^{⊤}_{K.map (· + c) (continuous_add_const c)}(SpaceND n, ℝ) :=
    let L : 𝓓^{⊤}_{K}(SpaceND n, ℝ) →ₗ[ℝ]
        𝓓^{⊤}_{K.map (· + c) (continuous_add_const c)}(SpaceND n, ℝ) :=
      { toFun φ := ⟨fun y ↦ φ (y - c), φ.contDiff.comp (contDiff_id.sub contDiff_const),
          fun y hy ↦ Function.notMem_support.1 fun h ↦ hy <| by
            rw [Compacts.coe_map]; exact ⟨y - c, φ.support_subset h, sub_add_cancel y c⟩⟩
        map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
        map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
    { toLinearMap := L
      cont := by
        refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
          (ContDiffMapSupportedIn.withSeminorms ..) _ (.of_real fun i ↦ ?_)
        refine ⟨{i}, 1, fun φ ↦ ((L φ).seminorm_le_iff ℝ (by positivity) i).2 fun hi y _ ↦ ?_⟩
        rw [Finset.sup_singleton, one_mul]
        change ‖iteratedFDeriv ℝ i (fun z : SpaceND n ↦ (φ : SpaceND n → ℝ) (z - c)) y‖ ≤ _
        rw [iteratedFDeriv_comp_sub i c y]
        exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ hi }
  let trCLM : 𝓓((⊤ : Opens (SpaceND n)), ℝ) →L[ℝ] 𝓓((⊤ : Opens (SpaceND n)), ℝ) :=
    TestFunction.limitCLM ℝ
      (fun φ ↦ TauCeti.translateTestFunction (Omega := (⊤ : Opens (SpaceND n))) (h := c)
        (mapsTo_univ _ _) φ)
      (fun K _ ↦ TestFunction.ofSupportedInCLM ℝ (subset_univ _) ∘L P K)
      (fun _ _ f ↦ by ext y; rw [TauCeti.translateTestFunction_apply]; rfl)
  trCLM.precompCompactConvergenceCLM ℂ (globalPullback A u₀)

private lemma spatialSliceND_apply {n : ℕ} (A : SpaceND n ≃L[ℝ] SpaceND n) (w : SpaceND n) (t : ℝ)
    (u₀ : 𝓓'((⊤ : Opens (SpaceND n)), ℂ)) (φ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)) :
    spatialSliceND A w t u₀ φ =
      globalPullback A u₀
        (TauCeti.translateTestFunction (Omega := (⊤ : Opens (SpaceND n)))
          (h := A.symm (t • w)) (mapsTo_univ _ _) φ) :=
  rfl

private lemma spatialSliceND_local_model {n : ℕ} {s : ℝ} (A : SpaceND n ≃L[ℝ] SpaceND n)
    (w : SpaceND n) {u₀ : 𝓓'((⊤ : Opens (SpaceND n)), ℂ)}
    (hsob : MemDistributionSobolevLoc s u₀) (ψ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)) (t₀ : ℝ) :
    ∃ f₀ : ℝ → H^{s}(SpaceND n),
      (∀ t ∈ Metric.ball t₀ 1,
        ((f₀ t : H^{s}(SpaceND n)) : 𝓢'(SpaceND n, ℂ)) =
          realCutoffTempered ψ (spatialSliceND A w t u₀)) ∧
      Continuous f₀ ∧
      ContDiff ℝ 1 (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s) (f₀ t)) := by
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : SpaceND n)
  let R : ℝ := ‖(A : SpaceND n →L[ℝ] SpaceND n)‖ * max R₀ 0 + ‖w‖ * (|t₀| + 1) + 1
  obtain ⟨χ_fun, hχ_cd, _, hχ_eq1, hχ_supp, _⟩ :=
    (isCompact_closedBall (0 : SpaceND n) R).exists_contDiff_cutoff
      (Metric.isOpen_ball (x := (0 : SpaceND n)) (ε := R + 1))
      (Metric.closedBall_subset_ball (by linarith))
  let χ : 𝓓((⊤ : Opens (SpaceND n)), ℝ) := ⟨χ_fun, hχ_cd, hχ_supp, fun _ _ ↦ trivial⟩
  have hχ_one : ∀ y ∈ Metric.closedBall (0 : SpaceND n) R, χ y = 1 := fun y hy ↦
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hχ_eq1 hy)))
  let vχ : H^{s}(SpaceND n) := (hsob χ).toBesselPotentialSpace
  let ψs : 𝓢(SpaceND n, ℂ) := toSchwartzComplex ψ
  let Jc : ℂ := ((|LinearMap.det (A : SpaceND n →ₗ[ℝ] SpaceND n)|⁻¹ : ℝ) : ℂ)
  let f₀ : ℝ → H^{s}(SpaceND n) := fun t ↦
    Jc • BesselPotentialSpace.smulLeftCLM s ψs
      (linearPullbackBessel A s (translateBessel vχ (t • w)))
  have hdistr_eq : ∀ t ∈ Metric.ball t₀ 1,
      ((f₀ t : H^{s}(SpaceND n)) : 𝓢'(SpaceND n, ℂ)) =
        realCutoffTempered ψ (spatialSliceND A w t u₀) := fun t ht ↦ by
    have ht_bound : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
    dsimp only [f₀]
    rw [BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smulLeftCLM,
      linearPullbackBessel_toDistr]
    ext φ
    rw [smul_apply, smul_eq_mul, TemperedDistribution.smulLeftCLM_apply_apply]
    change Jc * (translateBessel vχ (t • w) : 𝓢'(SpaceND n, ℂ))
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm)
          ((SchwartzMap.smulLeftCLM ℂ (ψs : SpaceND n → ℂ)) φ)) =
      realCutoffTempered ψ (spatialSliceND A w t u₀) φ
    rw [translateBessel_apply, (hsob χ).toBesselPotentialSpace_toDistr,
      realCutoffTempered_apply, realCutoffTempered_apply,
      Distribution.complexPairing_apply, Distribution.complexPairing_apply]
    have harg_test : ∀ L : ℂ →L[ℝ] ℝ,
        A.transportTestFunction (mapsTo_univ _ _)
          (TauCeti.translateTestFunction (Omega := (⊤ : Opens (SpaceND n)))
            (h := A.symm (t • w)) (mapsTo_univ _ _)
            (TestFunction.postcompCLM (Ω := (⊤ : Opens (SpaceND n))) (𝕜 := ℝ) L
              (smulCutoffTest ψ φ))) =
          TestFunction.postcompCLM (Ω := (⊤ : Opens (SpaceND n))) (𝕜 := ℝ) L
            (smulCutoffTest χ
              (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm)
                (SchwartzMap.smulLeftCLM ℂ (ψs : SpaceND n → ℂ) φ)).compSubConstCLM ℂ
                  (t • w))) := by
      intro L; ext y
      simp only [ContinuousLinearEquiv.transportTestFunction_apply,
        TauCeti.translateTestFunction_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
        smulCutoffTest_apply, SchwartzMap.compSubConstCLM_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        SchwartzMap.smulLeftCLM_apply_apply ψs.hasTemperateGrowth, smul_eq_mul]
      dsimp only [ψs]
      rw [toSchwartzComplex_apply]
      have hsub : A.symm y - A.symm (t • w) = A.symm (y - t • w) := (map_sub A.symm y (t • w)).symm
      rw [hsub]
      by_cases hx : A.symm (y - t • w) ∈ tsupport (ψ : SpaceND n → ℝ)
      · have hx_bound : ‖A.symm (y - t • w)‖ ≤ max R₀ 0 := by
          have hmem := hR₀ hx
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          exact hmem.trans (le_max_left R₀ 0)
        have hy_mem : y ∈ Metric.closedBall (0 : SpaceND n) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hy_eq : y = A (A.symm (y - t • w)) + t • w := by simp [A.apply_symm_apply]
          calc ‖y‖ = ‖A (A.symm (y - t • w)) + t • w‖ := congrArg norm hy_eq
            _ ≤ ‖A (A.symm (y - t • w))‖ + ‖t • w‖ := norm_add_le _ _
            _ ≤ ‖(A : SpaceND n →L[ℝ] SpaceND n)‖ * ‖A.symm (y - t • w)‖ + |t| * ‖w‖ := by
                rw [norm_smul, Real.norm_eq_abs]
                exact add_le_add ((A : SpaceND n →L[ℝ] SpaceND n).le_opNorm _) le_rfl
            _ ≤ ‖(A : SpaceND n →L[ℝ] SpaceND n)‖ * max R₀ 0 + (|t₀| + 1) * ‖w‖ := by gcongr
            _ ≤ R := by dsimp [R]; linarith
        rw [hχ_one y hy_mem, Complex.ofReal_one, one_mul]
      · have hψ0 : ψ (A.symm y - t • A.symm w) = 0 := by
          rw [← map_smul, ← map_sub]
          exact image_eq_zero_of_notMem_tsupport hx
        simp [hψ0]
    have hslice_apply : ∀ η : 𝓓((⊤ : Opens (SpaceND n)), ℝ),
        spatialSliceND A w t u₀ η =
          |LinearMap.det (A : SpaceND n →ₗ[ℝ] SpaceND n)|⁻¹ •
            u₀ (A.transportTestFunction (mapsTo_univ _ _)
              (TauCeti.translateTestFunction (Omega := (⊤ : Opens (SpaceND n)))
                (h := A.symm (t • w)) (mapsTo_univ _ _) η)) := fun η ↦ by
      rw [spatialSliceND_apply, globalPullback_def,
        Distribution.compCLMOfContinuousLinearEquiv_apply]
    rw [hslice_apply, hslice_apply, harg_test Complex.reCLM, harg_test Complex.imCLM]
    dsimp only [Jc]; rw [Complex.real_smul, Complex.real_smul]; ring
  have hshift := continuous_and_contDiff_one_translate_besselPotentialSpace vχ w
  let T_s : H^{s}(SpaceND n) →L[ℂ] H^{s}(SpaceND n) :=
    Jc • ((BesselPotentialSpace.smulLeftCLM s ψs).comp (linearPullbackBessel A s))
  let T_s1 : H^{s - 1}(SpaceND n) →L[ℂ] H^{s - 1}(SpaceND n) :=
    Jc • ((BesselPotentialSpace.smulLeftCLM (s - 1) ψs).comp (linearPullbackBessel A (s - 1)))
  have hf₀_emb_eq : (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s) (f₀ t)) =
      fun t : ℝ ↦ T_s1 (sobolevEmbed (by linarith : s - 1 ≤ s) (translateBessel vχ (t • w))) := by
    funext t; apply BesselPotentialSpace.ext
    rw [sobolevEmbed_toDistr]
    dsimp only [f₀, T_s1]
    rw [smul_apply, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smul,
      BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smulLeftCLM,
      BesselPotentialSpace.toDistr_smulLeftCLM, linearPullbackBessel_toDistr,
      linearPullbackBessel_toDistr, sobolevEmbed_toDistr]
  exact ⟨f₀, hdistr_eq, T_s.continuous.comp hshift.1,
    by rw [hf₀_emb_eq]; exact (T_s1.restrictScalars ℝ).contDiff.comp hshift.2⟩

/-- Every fixed-time spatial slice `spatialSliceND A w t u₀` preserves local Sobolev regularity
`H^s_loc(ℝ^n)`. -/
theorem memDistributionSobolevLoc_spatialSliceND {n : ℕ} {s : ℝ}
    (A : SpaceND n ≃L[ℝ] SpaceND n) (w : SpaceND n) (t : ℝ)
    {u₀ : 𝓓'((⊤ : Opens (SpaceND n)), ℂ)} (hsob : MemDistributionSobolevLoc s u₀) :
    MemDistributionSobolevLoc s (spatialSliceND A w t u₀) := by
  intro ψ
  obtain ⟨f₀, hdistr, _, _⟩ := spatialSliceND_local_model A w hsob ψ t
  rw [← hdistr t (Metric.mem_ball_self zero_lt_one)]
  exact TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mpr
    ⟨fourierWeightLp (f₀ t), (fourierWeightLp_toTemperedDistribution (f₀ t)).symm⟩

/-- **Local slice regularity `C(ℝ; H^s_loc(ℝ^n)) ∩ C^1(ℝ; H^{s-1}_loc(ℝ^n))` for `n`-dimensional
affine slices**: for any `u₀ ∈ H^s_loc(ℝ^n)`, invertible `A : SpaceND n ≃L[ℝ] SpaceND n`, shift
velocity `w : SpaceND n`, and cutoff `ψ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)`, the slice curve
`t ↦ (memDistributionSobolevLoc_spatialSliceND A w t hsob ψ).toBesselPotentialSpace` is
`Continuous` into `H^s(ℝ^n)` and `ContDiff ℝ 1` after embedding into `H^{s - 1}(ℝ^n)`. -/
theorem continuous_and_contDiff_one_cutoff_spatialSliceND {n : ℕ} {s : ℝ}
    (A : SpaceND n ≃L[ℝ] SpaceND n) (w : SpaceND n) {u₀ : 𝓓'((⊤ : Opens (SpaceND n)), ℂ)}
    (hsob : MemDistributionSobolevLoc s u₀) (ψ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)) :
    Continuous (fun t : ℝ ↦
      (memDistributionSobolevLoc_spatialSliceND A w t hsob ψ).toBesselPotentialSpace) ∧
    ContDiff ℝ 1 (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s)
      (memDistributionSobolevLoc_spatialSliceND A w t hsob ψ).toBesselPotentialSpace) := by
  refine ⟨continuous_iff_continuousAt.mpr fun t₀ ↦ ?_, contDiff_iff_contDiffAt.mpr fun t₀ ↦ ?_⟩
  · obtain ⟨f₀, hdistr, hcont, _⟩ := spatialSliceND_local_model A w hsob ψ t₀
    refine hcont.continuousAt.congr (Filter.eventuallyEq_of_mem
      (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦ ?_)
    apply BesselPotentialSpace.ext
    rw [hdistr t ht,
      (memDistributionSobolevLoc_spatialSliceND A w t hsob ψ).toBesselPotentialSpace_toDistr]
  · obtain ⟨f₀, hdistr, _, hcd⟩ := spatialSliceND_local_model A w hsob ψ t₀
    refine hcd.contDiffAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦ ?_)
    apply BesselPotentialSpace.ext
    rw [sobolevEmbed_toDistr, sobolevEmbed_toDistr,
      (memDistributionSobolevLoc_spatialSliceND A w t hsob ψ).toBesselPotentialSpace_toDistr,
      hdistr t ht]

/-- **Subluminal higher-dimensional anomalous wave solutions with
`C(ℝ; H^s_loc) ∩ C^1(ℝ; H^{s-1}_loc)` fixed-time spatial slices (`Section 1`, lines 196–197;
`Section 7`, lines 664–680)**:
for any `n ≥ 3`, `s < n / 2`, and subluminal velocity `v : SpaceND n` (`‖v‖ < 1`), there exist
`λ < 0`, an integer `p ≥ 2` with `n < (n - 2) p`, amplitude `A > 0`, spacetime transformation `e`,
and spatial slice parameters `(A_slice, w_slice)` decomposing
`(e (x, t))_1 = A_slice x + t • w_slice`
such that `U_A = e^*(u_A ⊗ 1)` (`u_A = A r^λ`) solves the unmodified semilinear wave equation
`□ U_A = +e^*(u_A^p ⊗ 1)` with `sing supp U_A = {(x, t) : x = t • v}`, `U_A ∈ H^s_loc(ℝ^{n+1})`,
and every spatial cutoff of its fixed-time slices lies in
`C(ℝ; H^s(ℝ^n)) ∩ C^1(ℝ; H^{s-1}(ℝ^n))`. -/
theorem anomalousWaveND_subluminal_slices_C0_C1 {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : s < (n : ℝ) / 2)
    (v : SpaceND n) (hv : ‖v‖ < 1) :
    ∃ (lam : ℝ) (p : ℕ) (A_amp : ℝ) (e : SpaceTimeND n ≃L[ℝ] SpaceTimeND n)
      (A_slice : SpaceND n ≃L[ℝ] SpaceND n) (w_slice : SpaceND n),
      lam < 0 ∧ 2 ≤ p ∧ n < (n - 2) * p ∧ 0 < A_amp ∧
      (∀ (x : SpaceND n) (t : ℝ), (e (WithLp.toLp 2 (x, t))).ofLp.1 = A_slice x + t • w_slice) ∧
      let u_A : 𝓢'(SpaceND n, ℂ) := (A_amp : ℂ) • radPowTempered n lam
      let U_A : 𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ) :=
        globalPullback e (stationaryLiftND n u_A)
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u_A) ∧
      MemDistributionSobolevLoc s U_A ∧
      waveOpND n U_A =
        (1 : ℂ) • globalPullback e
          (stationaryLiftND n (((A_amp ^ p : ℝ) : ℂ) • radPowTempered n ((p : ℝ) * lam))) ∧
      U_A.singularSupport = {q : SpaceTimeND n | q.ofLp.1 = q.ofLp.2 • v} ∧
      (∀ t : ℝ, MemDistributionSobolevLoc s
        (spatialSliceND A_slice w_slice t
          (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u_A))) ∧
      (∀ (hsob_uA : MemDistributionSobolevLoc s
          (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u_A))
        (ψ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)),
        Continuous (fun t : ℝ ↦
          (memDistributionSobolevLoc_spatialSliceND A_slice w_slice t hsob_uA
            ψ).toBesselPotentialSpace) ∧
        ContDiff ℝ 1 (fun t : ℝ ↦ sobolevEmbed (by linarith : s - 1 ≤ s)
          (memDistributionSobolevLoc_spatialSliceND A_slice w_slice t hsob_uA
            ψ).toBesselPotentialSpace)) := by
  obtain ⟨lam, p, hlam, hp, hLp, _, _, _, _, _, _, _, hss,
    hA_pos, hsob_uA, hsoblift_uA, _, _, hwave_uA⟩ := prop_NLWnD_repaired hn hs
  have hLp_nat : n < (n - 2) * p := by
    by_contra h
    have hle : (((n - 2) * p : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_not_lt h
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)] at hle
    norm_num at hle
    linarith
  let A_amp : ℝ := (-(lam * (lam + (n : ℝ) - 2))) ^ ((1 : ℝ) / ((p : ℝ) - 1))
  obtain ⟨R, hRv⟩ := exists_rot_align_slices (by omega : 1 ≤ n) v
  let i₀ : Fin n := ⟨0, by omega⟩
  let c : ℝ := ‖v‖
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith [norm_nonneg v]
  let d : ℝ := Real.sqrt (1 - c ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hc2
  have hd2 : d ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc2.le
  obtain ⟨θ, hsinh, hcosh⟩ := exists_rapidity_slices (-c / d)
  have hcosh_eq : Real.cosh θ = 1 / d := by
    rw [hcosh]
    have h1 : (-c / d) ^ 2 + 1 = (1 / d) ^ 2 := by field_simp [hd_pos.ne']; linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  let e : SpaceTimeND n ≃L[ℝ] SpaceTimeND n :=
    (spatialRotationSpacetimeND n R).trans (lorentzBoostND n (by omega) θ)
  let A_slice : SpaceND n ≃L[ℝ] SpaceND n :=
    R.toContinuousLinearEquiv.trans (spatialBoostAutND n (by omega) θ)
  let w_slice : SpaceND n := Real.sinh θ • EuclideanSpace.single i₀ (1 : ℝ)
  have hslice_eq : ∀ (x : SpaceND n) (t : ℝ),
      (e (WithLp.toLp 2 (x, t))).ofLp.1 = A_slice x + t • w_slice :=
    fun x t ↦ lorentzBoostND_spatial_eq n (by omega) R θ x t
  have hss_unscaled :
      Distribution.singularSupport
        (globalPullback e (stationaryLiftND n (radPowTempered n lam))) =
        {q : SpaceTimeND n | q.ofLp.1 = q.ofLp.2 • v} := by
    rw [singularSupport_globalPullback, hss]
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hq_fst : (e q).ofLp.1 = A_slice q.ofLp.1 + q.ofLp.2 • w_slice := by
      have hq : q = WithLp.toLp 2 (q.ofLp.1, q.ofLp.2) := rfl
      conv_lhs => rw [hq]
      exact hslice_eq q.ofLp.1 q.ofLp.2
    rw [hq_fst]
    conv_rhs => rw [← R.injective.eq_iff, map_smul, hRv]
    simp only [WithLp.ext_iff, funext_iff, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, A_slice, w_slice,
      ContinuousLinearEquiv.trans_apply, spatialBoostAutND_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, euclideanSpace_single_apply_slices,
      smul_eq_mul, hcosh_eq, hsinh]
    constructor
    · intro h j
      have hj := h j
      by_cases hji : j = i₀
      · subst hji
        simp only [i₀, ite_true, mul_one] at hj ⊢
        have hmul : d * ((R q.ofLp.1).ofLp ⟨0, by omega⟩ +
            (R q.ofLp.1).ofLp ⟨0, by omega⟩ * (1 / d - 1) +
            q.ofLp.2 * (-c / d)) = (R q.ofLp.1).ofLp ⟨0, by omega⟩ - q.ofLp.2 * c := by
          field_simp [hd_pos.ne']; ring
        have h0 : d * ((R q.ofLp.1).ofLp ⟨0, by omega⟩ +
            (R q.ofLp.1).ofLp ⟨0, by omega⟩ * (1 / d - 1) +
            q.ofLp.2 * (-c / d)) = 0 := by rw [hj]; ring
        exact sub_eq_zero.mp (hmul.symm.trans h0)
      · have hne : j ≠ ⟨0, by omega⟩ := hji
        simpa [i₀, hne] using hj
    · intro h j
      have hj := h j
      by_cases hji : j = i₀
      · subst hji
        simp only [i₀, ite_true, mul_one] at hj ⊢
        rw [hj]; dsimp [c]; field_simp [hd_pos.ne']; ring
      · have hne : j ≠ ⟨0, by omega⟩ := hji
        simpa [i₀, hne] using hj
  refine ⟨lam, p, A_amp, e, A_slice, w_slice, hlam, hp, hLp_nat, hA_pos, hslice_eq, ?_⟩
  intro u_A U_A
  have hUA_eq : U_A = (A_amp : ℂ) •
      globalPullback e (stationaryLiftND n (radPowTempered n lam)) := by
    dsimp only [U_A, u_A]; rw [stationaryLiftND_smul, globalPullback_smul_slices]
  refine ⟨hsob_uA, memDistributionSobolevLoc_globalPullback e hsoblift_uA, ?_, ?_,
    fun t ↦ memDistributionSobolevLoc_spatialSliceND A_slice w_slice t hsob_uA,
    fun hsob' ψ ↦ continuous_and_contDiff_one_cutoff_spatialSliceND A_slice w_slice hsob' ψ⟩
  · dsimp only [U_A, e]
    rw [globalPullback_trans_slices, globalPullback_trans_slices,
      waveOpND_pullback_spatialRotationSpacetimeND, waveOpND_pullback_lorentzBoostND, hwave_uA]
    ext φ
    simp only [smul_apply, globalPullback_def, Distribution.compCLMOfContinuousLinearEquiv_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast; ring
  · rw [hUA_eq, singularSupport_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr hA_pos.ne'),
      hss_unscaled]

end AnomalousWaveSlicesND

end Papers.arxiv_2302_13772
