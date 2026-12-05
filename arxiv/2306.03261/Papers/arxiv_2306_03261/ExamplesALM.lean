module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.PDE.Spectrum.Basic
public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.Analysis.Sobolev.W1p.Zero
import «Papers».arxiv_2306_03261.ALMSubproblem
import «Papers».arxiv_2306_03261.StrongConvexity
import «Papers».arxiv_2306_03261.SurrogateCones
import «Papers».arxiv_2306_03261.SurrogateModel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Dirichlet Rayleigh-Quotient Sphere KKT Eigenvalue System and Classical ALM Multiplier Dynamics

Infinite-dimensional Sobolev sphere-constrained Dirichlet/Rayleigh-quotient KKT eigenvalue example
on `TauCeti.W1p0` and redundant-constraint classical augmented Lagrangian method (ALM) multiplier
dynamics (`det J = 1 / (1 + 5 β) < 1` and multiplier convergence) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_03261.dirichletEnergyObj`, `dirichletL2NormSq`,
  `dirichletEnergyObj_eq_norm_gradient_sq`, `dirichletEnergyObj_eq_energyFormH1`,
  `dirichletL2NormSq_eq_integral`: Dirichlet energy `∫_Ω ‖∇u‖² dμ` and `L²(Ω)` sphere functional.
- `Papers.arxiv_2306_03261.fderiv_dirichletEnergyObj_apply`, `fderiv_dirichletL2NormSq_apply`,
  `surjective_fderiv_dirichletL2NormSq`, `tangentCones_dirichletSphere_eq`: Fréchet derivatives,
  surjectivity `R(G'(u)) = ℝ`, and tangent/linearizing cone coincidences on `{u | ‖u‖_{L²}² = 1}`.
- `Papers.arxiv_2306_03261.dirichlet_rayleigh_sphere_kkt_and_isDirichletEigenvalue`,
  `exists_dirichlet_rayleigh_minimizer_and_kkt`,
  `exists_dirichlet_rayleigh_minimizer_intervalDomain_unit`: weak PDE KKT system, canonical
  `TauCeti.PDE.IsDirichletEigenvalue`, `IsGeneralKKT`, unique surrogate multipliers `-λ*`, and
  attainment on nonempty bounded domains in `ℝ^{n+1}` and on `(0, 1)`.
- `Papers.arxiv_2306_03261.exALMObj`, `exALMS`, `exALMK`, `exALMMatrix`,
  `isModelGlobalMinimizer_exALM`, `isEssentialLagrangeMultiplier_exALM`,
  `properLagrangeMultiplier_set_exALM`, `alm_scalar_residual_recurrence_exALM`,
  `alm_primal_recurrence_exALM`, `alm_vector_recurrence_exALM`, `isSymm_posDef_det_exALMMatrix`,
  `alm_convergence_and_bounded_multipliers_exALM`: classical ALM worked example and dynamics.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), commented-out sphere-constrained Dirichlet eigenvalue KKT
  example in Section 3.2 (formalized extension from commented-out material), and Section 3.3
  Example 3.11 (`Exm:ALM`, where `det J = 1 / (1 + 5 β) < 1` for `β > 0` and `{λ^k}` converges to
  a proper Lagrange multiplier on `λ₁ + 2 λ₂ + 1 = 0`; see `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set
open scoped EuclideanSpace Matrix

public section

noncomputable section

section RayleighSphereKKT

open MeasureTheory TopologicalSpace TauCeti TauCeti.PDE

section PrivateSphereHelpers

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

private lemma fderiv_norm_sq_clm_apply (T : V →L[ℝ] L) (u v : V) :
    fderiv ℝ (fun w : V ↦ ‖T w‖ ^ 2) u v = 2 * ⟪T u, T v⟫_ℝ := by
  rw [((T.hasFDerivAt (x := u)).norm_sq).fderiv]; simp [ContinuousLinearMap.comp_apply]

variable [CompleteSpace V]

private lemma tangentCones_norm_sq_eq {vL : V →L[ℝ] L} {G : V → ℝ} {u : V}
    (hG : G = fun w ↦ ‖vL w‖ ^ 2) (hu : G u = 1) :
    (weakSeqTangentCone (G ⁻¹' {(1 : ℝ)}) u = seqTangentCone (G ⁻¹' {(1 : ℝ)}) u ∧
      seqTangentCone (G ⁻¹' {(1 : ℝ)}) u = closure (linearizingCone G {(1 : ℝ)} u)) ∧
      weakSeqTangentCone (G ⁻¹' {(1 : ℝ)}) u = {v : V | ⟪vL u, vL v⟫_ℝ = 0} := by
  subst hG; dsimp only at hu
  have hlin : linearizingCone (fun w ↦ ‖vL w‖ ^ 2) {(1 : ℝ)} u = {v : V | ⟪vL u, vL v⟫_ℝ = 0} := by
    ext w; rw [mem_linearizingCone_iff, Set.mem_ofPred]
    refine ⟨fun ⟨t, v, _, hv, hw⟩ ↦ ?_, fun hw ↦ ⟨1, w, zero_lt_one, ?_, (one_smul ℝ w).symm⟩⟩
    · rw [Set.mem_singleton_iff, hu, fderiv_norm_sq_clm_apply] at hv
      rw [hw, map_smul, inner_smul_right, show ⟪vL u, vL v⟫_ℝ = 0 by linarith, mul_zero]
    · rw [Set.mem_singleton_iff, hu, fderiv_norm_sq_clm_apply, hw, mul_zero, add_zero]
  have hcl_lin : closure (linearizingCone (fun w ↦ ‖vL w‖ ^ 2) {(1 : ℝ)} u) =
      {v : V | ⟪vL u, vL v⟫_ℝ = 0} := by
    rw [hlin, (isClosed_eq (continuous_const.inner vL.continuous) continuous_const).closure_eq]
  have hrad : {z : ℝ | ∃ (t : ℝ) (ζ : ℝ), 0 < t ∧ ζ ∈ ({(1 : ℝ)} : Set ℝ) ∧
      z = t • (ζ - ‖vL u‖ ^ 2)} = {(0 : ℝ)} := by
    ext z; rw [Set.mem_ofPred, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ζ, _, hζ, hz⟩ ↦ by rw [hz, Set.mem_singleton_iff.mp hζ, hu, sub_self, smul_zero],
      fun hz ↦ ⟨1, 1, zero_lt_one, rfl, by rw [hz, hu, sub_self, smul_zero]⟩⟩
  have hweak_sub : weakSeqTangentCone ((fun w ↦ ‖vL w‖ ^ 2) ⁻¹' {(1 : ℝ)}) u ⊆
      {v : V | ⟪vL u, vL v⟫_ℝ = 0} :=
    (weakSeqTangentCone_subset_closedLinearizingCone
      ((vL.hasFDerivAt (x := u)).norm_sq).differentiableAt (convex_singleton 1)).trans
      (by rw [closedLinearizingCone_eq_linearizingCone_of_isClosed (hrad ▸ isClosed_singleton),
        hlin])
  have horth_sub_seq : {v : V | ⟪vL u, vL v⟫_ℝ = 0} ⊆
      seqTangentCone ((fun w ↦ ‖vL w‖ ^ 2) ⁻¹' {(1 : ℝ)}) u := by
    intro v hv; rw [Set.mem_ofPred] at hv; rw [mem_seqTangentCone_iff]
    let φ : ℝ → ℝ := fun s ↦ (Real.sqrt (1 + s ^ 2 * ‖vL v‖ ^ 2))⁻¹
    let γ : ℝ → V := fun s ↦ φ s • (u + s • v)
    have hγ0 : γ 0 = u := by simp [γ, φ]
    have hGγ : ∀ s : ℝ, ‖vL (γ s)‖ ^ 2 = 1 := fun s ↦ by
      have hpos : 0 < 1 + s ^ 2 * ‖vL v‖ ^ 2 := by positivity
      have hadd : ‖vL (u + s • v)‖ ^ 2 = 1 + s ^ 2 * ‖vL v‖ ^ 2 := by
        rw [map_add, map_smul, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, hv, hu]; ring
      dsimp [γ, φ]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
        inv_pow, Real.sq_sqrt hpos.le, hadd, inv_mul_cancel₀ hpos.ne']
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 * ‖vL v‖ ^ 2) 0 0 :=
      ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖vL v‖ ^ 2)).const_add 1).congr_deriv (by simp)
    have hφ : HasDerivAt φ 0 0 := ((h1.sqrt (by norm_num)).inv (by norm_num)).congr_deriv (by simp)
    have hγ_deriv : HasDerivAt γ v 0 :=
      (hφ.smul (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u)).congr_deriv (by simp [φ])
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
    have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨γ ∘ t, t, fun n ↦ hGγ (t n), ht_pos,
      by simpa [hγ0] using hγ_deriv.continuousAt.tendsto.comp ht_lim, ht_lim, by
      simpa [Function.comp_def, hγ0] using (hasDerivAt_iff_tendsto_slope_zero.mp hγ_deriv).comp
        (tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall fun n ↦ (ht_pos n).ne'⟩)⟩
  have hseq_sub := seqTangentCone_subset_weakSeqTangentCone ((fun w ↦ ‖vL w‖ ^ 2) ⁻¹' {(1 : ℝ)}) u
  have hseq_eq := Subset.antisymm (hseq_sub.trans hweak_sub) horth_sub_seq
  have hweak_eq := Subset.antisymm (hweak_sub.trans horth_sub_seq) hseq_sub
  exact ⟨⟨hweak_eq, hseq_eq.trans hcl_lin.symm⟩, hweak_eq.trans hseq_eq⟩

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]

private lemma kkt_of_rayleigh_norm_sq {gL : V →L[ℝ] M} {vL : V →L[ℝ] L} {f G : V → ℝ} {uStar : V}
    (hf : f = fun w ↦ ‖gL w‖ ^ 2) (hG : G = fun w ↦ ‖vL w‖ ^ 2) (huStar : G uStar = 1)
    (hmin : ∀ u : V, G u = 1 → f uStar ≤ f u) :
    ‖vL uStar‖ = 1 ∧ (∀ v : V, ⟪gL uStar, gL v⟫_ℝ - f uStar * ⟪vL uStar, vL v⟫_ℝ = 0) ∧
      IsGeneralKKT f G {(1 : ℝ)} uStar (-f uStar) ∧
      (∀ c : ℝ,
        (∀ lam : ℝ, IsEssentialLagrangeMultiplier (surrogateObjective f uStar c)
          (fderiv ℝ G uStar) (surrogateSet G {(1 : ℝ)} uStar) uStar lam ↔ lam = -f uStar) ∧
        (∀ lam : ℝ, IsProperLagrangeMultiplier (surrogateObjective f uStar c)
          (fderiv ℝ G uStar) (surrogateSet G {(1 : ℝ)} uStar) uStar lam ↔ lam = -f uStar)) := by
  subst hf; subst hG; dsimp only at huStar hmin
  have hnorm_one : ‖vL uStar‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using huStar)
  have hloc : IsLocalMinOn (fun w ↦ ‖gL w‖ ^ 2) ((fun w ↦ ‖vL w‖ ^ 2) ⁻¹' {(1 : ℝ)}) uStar :=
    IsMinOn.isLocalMinOn fun _ hu ↦ hmin _ hu
  obtain ⟨_, hcone_orth⟩ := tangentCones_norm_sq_eq (vL := vL) rfl huStar
  have hf_diff := ((gL.hasFDerivAt (x := uStar)).norm_sq).differentiableAt
  have horth_zero : ∀ w : V, ⟪vL uStar, vL w⟫_ℝ = 0 → ⟪gL uStar, gL w⟫_ℝ = 0 := fun w hw ↦ by
    have hw1 : w ∈ weakSeqTangentCone ((fun w ↦ ‖vL w‖ ^ 2) ⁻¹' {(1 : ℝ)}) uStar :=
      hcone_orth.symm ▸ hw
    have hw2 : -w ∈ weakSeqTangentCone ((fun w ↦ ‖vL w‖ ^ 2) ⁻¹' {(1 : ℝ)}) uStar :=
      hcone_orth.symm ▸ show ⟪vL uStar, vL (-w)⟫_ℝ = 0 by simp [hw]
    have h1 := gradient_inner_nonneg_of_mem_weakSeqTangentCone hf_diff hloc hw1
    have h2 := gradient_inner_nonneg_of_mem_weakSeqTangentCone hf_diff hloc hw2
    rw [inner_gradient_left, fderiv_norm_sq_clm_apply] at h1 h2
    rw [map_neg, inner_neg_right] at h2; linarith
  have heig : ∀ v : V, ⟪gL uStar, gL v⟫_ℝ - ‖gL uStar‖ ^ 2 * ⟪vL uStar, vL v⟫_ℝ = 0 := fun v ↦ by
    have h0 := horth_zero (v - ⟪vL uStar, vL v⟫_ℝ • uStar) (by
      rw [map_sub, map_smul, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        huStar, mul_one, sub_self])
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h0
    linarith
  have hkkt : IsGeneralKKT (fun w ↦ ‖gL w‖ ^ 2) (fun w ↦ ‖vL w‖ ^ 2) {(1 : ℝ)} uStar
      (-‖gL uStar‖ ^ 2) := by
    rw [isGeneralKKT_iff]; refine ⟨fun v ↦ ?_, fun ζ hζ ↦ ?_⟩
    · rw [inner_gradient_left, fderiv_norm_sq_clm_apply, fderiv_norm_sq_clm_apply]
      simp only [RCLike.inner_apply, RCLike.conj_to_real]; linarith [heig v]
    · rw [Set.mem_singleton_iff.mp hζ, huStar, sub_self, inner_zero_right, neg_zero]
  refine ⟨hnorm_one, heig, hkkt, fun c ↦ ?_⟩
  have hsurj : Function.Surjective (fderiv ℝ (fun w ↦ ‖vL w‖ ^ 2) uStar) := fun r ↦
    ⟨(r / 2) • uStar, by rw [fderiv_norm_sq_clm_apply, map_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, huStar]; ring⟩
  have hplm := (isProperLagrangeMultiplier_surrogate_iff_isGeneralKKT (fun w ↦ ‖gL w‖ ^ 2)
    (fun w ↦ ‖vL w‖ ^ 2) {(1 : ℝ)} uStar c (-‖gL uStar‖ ^ 2)).mpr hkkt
  have helm : IsEssentialLagrangeMultiplier (surrogateObjective (fun w ↦ ‖gL w‖ ^ 2) uStar c)
      (fderiv ℝ (fun w ↦ ‖vL w‖ ^ 2) uStar)
      (surrogateSet (fun w ↦ ‖vL w‖ ^ 2) {(1 : ℝ)} uStar) uStar (-‖gL uStar‖ ^ 2) := by
    obtain ⟨h1, h2⟩ := isProperLagrangeMultiplier_iff.mp hplm
    obtain ⟨v, hv⟩ := hsurj (-‖gL uStar‖ ^ 2)
    have hsurr_eq : surrogateSet (fun w ↦ ‖vL w‖ ^ 2) {(1 : ℝ)} uStar =
        {fderiv ℝ (fun w ↦ ‖vL w‖ ^ 2) uStar uStar} := by
      ext ζ; simp [mem_surrogateSet_iff, huStar, eq_comm]
    refine isEssentialLagrangeMultiplier_iff.mpr
      ⟨Submodule.le_topologicalClosure _ ⟨v, hv⟩, h1, fun ζ hζ ↦ h2 ζ ?_⟩
    rw [hsurr_eq] at hζ ⊢
    exact ((closure_mono Set.inter_subset_left).trans isClosed_singleton.closure_subset) hζ
  have huniq : ∀ lam : ℝ,
      (∀ v : V, ⟪gradient (surrogateObjective (fun w ↦ ‖gL w‖ ^ 2) uStar c) uStar, v⟫_ℝ +
        ⟪lam, fderiv ℝ (fun w ↦ ‖vL w‖ ^ 2) uStar v⟫_ℝ = 0) → lam = -‖gL uStar‖ ^ 2 :=
    fun lam hstat ↦ by
      obtain ⟨v₁, hv₁⟩ := hsurj 1; have h_lam := hstat v₁
      have h_star := (isProperLagrangeMultiplier_iff.mp hplm).1 v₁; rw [hv₁] at h_lam h_star
      simp only [RCLike.inner_apply, RCLike.conj_to_real, one_mul] at h_lam h_star; linarith
  exact ⟨fun lam ↦ ⟨fun h ↦ huniq lam (isEssentialLagrangeMultiplier_iff.mp h).2.1,
      fun h ↦ h ▸ helm⟩,
    fun lam ↦ ⟨fun h ↦ huniq lam (isProperLagrangeMultiplier_iff.mp h).1, fun h ↦ h ▸ hplm⟩⟩

end PrivateSphereHelpers

section SobolevDefinitions

variable {ι : Type*} [Fintype ι] (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
  (Omega : Opens (EuclideanSpace ℝ ι))

/-- Dirichlet gradient energy `f(u) = ∫_Ω ‖∇u(x)‖² dμ` on `TauCeti.W1p0 mu Omega 2`. -/
def dirichletEnergyObj (u : W1p0 mu Omega 2) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ ι)), ‖W1p.gradient (u : W1p mu Omega 2) x‖ ^ 2 ∂mu

theorem dirichletEnergyObj_def :
    dirichletEnergyObj mu Omega = fun u : W1p0 mu Omega 2 ↦
      ∫ x in (Omega : Set (EuclideanSpace ℝ ι)),
        ‖W1p.gradient (u : W1p mu Omega 2) x‖ ^ 2 ∂mu := by rfl

@[simp]
theorem dirichletEnergyObj_apply (u : W1p0 mu Omega 2) :
    dirichletEnergyObj mu Omega u =
      ∫ x in (Omega : Set (EuclideanSpace ℝ ι)),
        ‖W1p.gradient (u : W1p mu Omega 2) x‖ ^ 2 ∂mu := by rfl

/-- Representation of `dirichletEnergyObj mu Omega u` as the squared `L²(Ω)` gradient norm. -/
theorem dirichletEnergyObj_eq_norm_gradient_sq (u : W1p0 mu Omega 2) :
    dirichletEnergyObj mu Omega u = ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 :=
  W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u : W1p mu Omega 2)

/-- Equality `dirichletEnergyObj mu Omega u = energyFormH1 (fun _ ↦ 1) 0 0 u u`. -/
theorem dirichletEnergyObj_eq_energyFormH1 [DecidableEq ι] (u : W1p0 mu Omega 2) :
    dirichletEnergyObj mu Omega u =
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu Omega 2) (u : W1p mu Omega 2) := by
  rw [dirichletEnergyObj_eq_norm_gradient_sq, energyFormH1_one_zero_zero_eq_inner,
    real_inner_self_eq_norm_sq]

/-- Squared `L²(Ω)` norm functional `G(u) = ‖u‖_{L²(Ω)}²` on `TauCeti.W1p0 mu Omega 2`. -/
def dirichletL2NormSq (u : W1p0 mu Omega 2) : ℝ :=
  ‖W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) u‖ ^ 2

theorem dirichletL2NormSq_def :
    dirichletL2NormSq mu Omega = fun u : W1p0 mu Omega 2 ↦
      ‖W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) u‖ ^ 2 := by rfl

@[simp]
theorem dirichletL2NormSq_apply (u : W1p0 mu Omega 2) :
    dirichletL2NormSq mu Omega u =
      ‖W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) u‖ ^ 2 := by rfl

/-- Integral representation `G(u) = ∫_Ω u(x)² dμ` of `dirichletL2NormSq mu Omega u`. -/
theorem dirichletL2NormSq_eq_integral (u : W1p0 mu Omega 2) :
    dirichletL2NormSq mu Omega u =
      ∫ x in (Omega : Set (EuclideanSpace ℝ ι)), (W1p.value (u : W1p mu Omega 2) x) ^ 2 ∂mu := by
  rw [dirichletL2NormSq_apply, W1p0.valueL_apply, W1p.integral_value_sq_eq_norm_value_sq]

private def dirichletGradL :
    W1p0 mu Omega 2 →L[ℝ] Lp (EuclideanSpace ℝ ι) 2 (mu.restrict (Omega : Set _)) :=
  (W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)).comp
    (w1p0Submodule mu Omega 2).toSubmodule.subtypeL

@[simp]
private lemma dirichletGradL_apply (u : W1p0 mu Omega 2) :
    dirichletGradL mu Omega u = W1p.gradient (u : W1p mu Omega 2) := by simp [dirichletGradL]

private lemma dirichletEnergyObj_eq_norm_gradL_sq :
    dirichletEnergyObj mu Omega = fun u ↦ ‖dirichletGradL mu Omega u‖ ^ 2 := by
  ext u; rw [dirichletEnergyObj_eq_norm_gradient_sq mu Omega u, dirichletGradL_apply]

/-- Explicit integral formula `f'(u) v = 2 ∫_Ω ⟪∇u(x), ∇v(x)⟫ dμ`. -/
theorem fderiv_dirichletEnergyObj_apply (u v : W1p0 mu Omega 2) :
    fderiv ℝ (dirichletEnergyObj mu Omega) u v =
      2 * ∫ x in (Omega : Set (EuclideanSpace ℝ ι)),
        ⟪W1p.gradient (u : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  rw [dirichletEnergyObj_eq_norm_gradL_sq mu Omega,
    fderiv_norm_sq_clm_apply (V := W1p0 mu Omega 2) (dirichletGradL mu Omega) u v,
    dirichletGradL_apply, dirichletGradL_apply, MeasureTheory.L2.inner_def]

/-- Explicit integral formula `G'(u) v = 2 ∫_Ω u(x) v(x) dμ`. -/
theorem fderiv_dirichletL2NormSq_apply (u v : W1p0 mu Omega 2) :
    fderiv ℝ (dirichletL2NormSq mu Omega) u v =
      2 * ∫ x in (Omega : Set (EuclideanSpace ℝ ι)),
        W1p.value (u : W1p mu Omega 2) x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  rw [dirichletL2NormSq_def mu Omega, fderiv_norm_sq_clm_apply (V := W1p0 mu Omega 2)
      (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) u v,
    W1p0.valueL_apply u, W1p0.valueL_apply v, W1p.inner_value_eq_setIntegral]

end SobolevDefinitions

section SobolevKKT

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- Fréchet differentiability and surjectivity `R(G'(u)) = ℝ` on `{u | ‖u‖_{L²(Ω)}² = 1}`. -/
theorem surjective_fderiv_dirichletL2NormSq {u : W1p0 mu Omega 2}
    (hu : dirichletL2NormSq mu Omega u = 1) :
    DifferentiableAt ℝ (dirichletL2NormSq mu Omega) u ∧
      Function.Surjective (fderiv ℝ (dirichletL2NormSq mu Omega) u) ∧
      Set.range (fderiv ℝ (dirichletL2NormSq mu Omega) u) = Set.univ := by
  let vL := W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)
  have hdiff : DifferentiableAt ℝ (dirichletL2NormSq mu Omega) u := by
    rw [dirichletL2NormSq_def mu Omega]; exact ((vL.hasFDerivAt (x := u)).norm_sq).differentiableAt
  have hsurj : Function.Surjective (fderiv ℝ (dirichletL2NormSq mu Omega) u) := fun r ↦
    ⟨(r / 2) • u, by
      rw [dirichletL2NormSq_def mu Omega, fderiv_norm_sq_clm_apply (V := W1p0 mu Omega 2) vL u
        ((r / 2) • u), map_smul, inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖vL u‖ ^ 2 = 1 from hu]; ring⟩
  exact ⟨hdiff, hsurj, Set.range_eq_univ.mpr hsurj⟩

/-- Coincidence `T_w(M, u) = T(M, u) = closure(L({1}, u))` on `{u | ‖u‖_{L²(Ω)}² = 1}`. -/
theorem tangentCones_dirichletSphere_eq {u : W1p0 mu Omega 2}
    (hu : dirichletL2NormSq mu Omega u = 1) :
    weakSeqTangentCone (dirichletL2NormSq mu Omega ⁻¹' {(1 : ℝ)}) u =
        seqTangentCone (dirichletL2NormSq mu Omega ⁻¹' {(1 : ℝ)}) u ∧
      seqTangentCone (dirichletL2NormSq mu Omega ⁻¹' {(1 : ℝ)}) u =
        closure (linearizingCone (dirichletL2NormSq mu Omega) {(1 : ℝ)} u) :=
  (tangentCones_norm_sq_eq (V := W1p0 mu Omega 2)
    (vL := W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) (dirichletL2NormSq_def mu Omega) hu).1

/-- Weak PDE KKT system, canonical `TauCeti.PDE.IsDirichletEigenvalue`, `IsGeneralKKT`, and
uniqueness of surrogate essential/proper multiplier `-λ*` at any sphere minimizer `uStar`. -/
theorem dirichlet_rayleigh_sphere_kkt_and_isDirichletEigenvalue [DecidableEq ι]
    {uStar : W1p0 mu Omega 2} (huStar : dirichletL2NormSq mu Omega uStar = 1)
    (hmin : ∀ u : W1p0 mu Omega 2, dirichletL2NormSq mu Omega u = 1 →
      dirichletEnergyObj mu Omega uStar ≤ dirichletEnergyObj mu Omega u) :
    let lamStar := dirichletEnergyObj mu Omega uStar
    ‖W1p0.valueL (mu := mu) (Omega := Omega) (p := 2) uStar‖ = 1 ∧
      (∀ v : W1p0 mu Omega 2,
        (∫ x in (Omega : Set (EuclideanSpace ℝ ι)),
          ⟪W1p.gradient (uStar : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) -
          lamStar * (∫ x in (Omega : Set (EuclideanSpace ℝ ι)),
            W1p.value (uStar : W1p mu Omega 2) x * W1p.value (v : W1p mu Omega 2) x ∂mu) = 0) ∧
      IsDirichletEigenvalue mu Omega (fun _ ↦ 1) 0 0 lamStar ∧
      IsGeneralKKT (dirichletEnergyObj mu Omega) (dirichletL2NormSq mu Omega) {(1 : ℝ)}
        uStar (-lamStar) ∧
      (∀ c : ℝ,
        (∀ lam : ℝ, IsEssentialLagrangeMultiplier
          (surrogateObjective (dirichletEnergyObj mu Omega) uStar c)
          (fderiv ℝ (dirichletL2NormSq mu Omega) uStar)
          (surrogateSet (dirichletL2NormSq mu Omega) {(1 : ℝ)} uStar) uStar lam ↔
          lam = -lamStar) ∧
        (∀ lam : ℝ, IsProperLagrangeMultiplier
          (surrogateObjective (dirichletEnergyObj mu Omega) uStar c)
          (fderiv ℝ (dirichletL2NormSq mu Omega) uStar)
          (surrogateSet (dirichletL2NormSq mu Omega) {(1 : ℝ)} uStar) uStar lam ↔
          lam = -lamStar)) := by
  intro lamStar
  obtain ⟨hnorm_one, heig_inner, hkkt, hsurr⟩ :=
    kkt_of_rayleigh_norm_sq (V := W1p0 mu Omega 2) (gL := dirichletGradL mu Omega)
      (vL := W1p0.valueL (mu := mu) (Omega := Omega) (p := 2))
      (dirichletEnergyObj_eq_norm_gradL_sq mu Omega) (dirichletL2NormSq_def mu Omega) huStar hmin
  have heig_grad (v : W1p0 mu Omega 2) :
      ⟪W1p.gradient (uStar : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ -
        lamStar * ⟪W1p.value (uStar : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ = 0 := by
    simpa only [dirichletGradL_apply, W1p0.valueL_apply] using heig_inner v
  have heig_int (v : W1p0 mu Omega 2) :
      (∫ x in (Omega : Set (EuclideanSpace ℝ ι)),
        ⟪W1p.gradient (uStar : W1p mu Omega 2) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) -
        lamStar * (∫ x in (Omega : Set (EuclideanSpace ℝ ι)),
          W1p.value (uStar : W1p mu Omega 2) x * W1p.value (v : W1p mu Omega 2) x ∂mu) = 0 := by
    rw [← MeasureTheory.L2.inner_def, ← W1p.inner_value_eq_setIntegral]; exact heig_grad v
  have huStar_ne : uStar ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [h0, map_zero, norm_zero] at hnorm_one; exact hnorm_one)
  have hDir : IsDirichletEigenvalue mu Omega (fun _ ↦ 1) 0 0 lamStar :=
    (isDirichletEigenvalue_iff lamStar).mpr ⟨uStar, huStar_ne, fun v ↦ by
      rw [energyFormH1_one_zero_zero_eq_inner]; linarith [heig_grad v]⟩
  exact ⟨hnorm_one, heig_int, hDir, hkkt, hsurr⟩

private lemma exists_unit_of_isDirichletEigenvalue [DecidableEq ι] {kap : ℝ}
    (hDir : IsDirichletEigenvalue mu Omega (fun _ ↦ 1) 0 0 kap) :
    ∃ u : W1p0 mu Omega 2, dirichletL2NormSq mu Omega u = 1 ∧ dirichletEnergyObj mu Omega u = kap :=
  by
  obtain ⟨u₀, hu₀_ne, hu₀_eq⟩ := (isDirichletEigenvalue_iff kap).mp hDir
  let vL := W1p0.valueL (mu := mu) (Omega := Omega) (p := 2); let r : ℝ := ‖vL u₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun hval0 ↦ hu₀_ne (Subtype.ext (W1p.ext_value (by
    rw [← W1p0.valueL_apply u₀, hval0, ← W1p0.valueL_apply (0 : W1p0 mu Omega 2), map_zero])))
  refine ⟨r⁻¹ • u₀, ?_, ?_⟩
  · rw [dirichletL2NormSq_apply mu Omega, map_smul, norm_smul (r⁻¹) (vL u₀),
      Real.norm_of_nonneg (inv_pos.mpr hr_pos).le, inv_mul_cancel₀ hr_pos.ne', one_pow]
  · have hself := hu₀_eq u₀
    rw [← dirichletEnergyObj_eq_energyFormH1 mu Omega u₀, ← W1p0.valueL_apply u₀,
      real_inner_self_eq_norm_sq] at hself
    rw [dirichletEnergyObj_eq_norm_gradient_sq mu Omega, ← dirichletGradL_apply mu Omega (r⁻¹ • u₀),
      map_smul, norm_smul (r⁻¹) (dirichletGradL mu Omega u₀),
      Real.norm_of_nonneg (inv_pos.mpr hr_pos).le, mul_pow, dirichletGradL_apply mu Omega u₀,
      ← dirichletEnergyObj_eq_norm_gradient_sq mu Omega u₀, hself]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    dsimp [r, vL] at hr_ne ⊢; field_simp [hr_ne]

end SobolevKKT

private lemma first_dirichlet_data {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 lamStar ∧
      ∀ u : W1p0 volume Omega 2, lamStar * ‖W1p.value (u : W1p volume Omega 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Omega 2) (u : W1p volume Omega 2) := by
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded hOmega_bdd
  have hsymm : ∀ u v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Omega 2) (u : W1p volume Omega 2) :=
    fun u v ↦ energyFormH1_comm_of_isSymm_ae (Filter.Eventually.of_forall fun _ ↦ Matrix.isSymm_one)
      _ _
  exact ⟨firstDirichletEigenvalue hcoeff hcoercive,
    firstDirichletEigenvalue_pos hcoeff hcoercive hOmega_bdd hsymm hOmega_ne,
    isDirichletEigenvalue_first hcoeff hcoercive hOmega_bdd hsymm hOmega_ne,
    firstDirichletEigenvalue_mul_norm_value_sq_le hcoeff hcoercive hsymm⟩

private lemma rayleigh_poincare_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {lam : ℝ}
    (hle : ∀ u : W1p0 mu Omega 2, lam * ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p mu Omega 2) (u : W1p mu Omega 2))
    {uStar : W1p0 mu Omega 2} (huStar : dirichletEnergyObj mu Omega uStar = lam)
    (u : W1p0 mu Omega 2) (hu : dirichletL2NormSq mu Omega u = 1) :
    dirichletEnergyObj mu Omega uStar ≤ dirichletEnergyObj mu Omega u := by
  have h1 := hle u
  have h2 : ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 = 1 := by
    rw [← W1p0.valueL_apply u, ← dirichletL2NormSq_apply mu Omega u]; exact hu
  rw [h2, mul_one, ← dirichletEnergyObj_eq_energyFormH1 mu Omega u, ← huStar] at h1; exact h1

private lemma kkt_of_rayleigh_minimizer_eq {ι : Type*} [Fintype ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι))
    {uStar : W1p0 mu Omega 2} {lamStar : ℝ} (huStar_norm : dirichletL2NormSq mu Omega uStar = 1)
    (huStar_energy : dirichletEnergyObj mu Omega uStar = lamStar)
    (hmin : ∀ u : W1p0 mu Omega 2, dirichletL2NormSq mu Omega u = 1 →
      dirichletEnergyObj mu Omega uStar ≤ dirichletEnergyObj mu Omega u) :
    IsGeneralKKT (dirichletEnergyObj mu Omega) (dirichletL2NormSq mu Omega) {(1 : ℝ)}
      uStar (-lamStar) := by
  classical
  exact huStar_energy ▸
    (dirichlet_rayleigh_sphere_kkt_and_isDirichletEigenvalue huStar_norm hmin).2.2.2.1

/-- Attainment of a global sphere minimizer `uStar ∈ H₀¹(Ω)` and positive first Dirichlet
eigenvalue `lamStar > 0` satisfying `IsGeneralKKT` on nonempty bounded open `Omega ⊆ ℝ^{n+1}`. -/
theorem exists_dirichlet_rayleigh_minimizer_and_kkt (n : ℕ)
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ (uStar : W1p0 volume Omega 2) (lamStar : ℝ),
      0 < lamStar ∧ dirichletL2NormSq volume Omega uStar = 1 ∧
        (∀ u : W1p0 volume Omega 2, dirichletL2NormSq volume Omega u = 1 →
          dirichletEnergyObj volume Omega uStar ≤ dirichletEnergyObj volume Omega u) ∧
        lamStar = dirichletEnergyObj volume Omega uStar ∧
        IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 lamStar ∧
        IsGeneralKKT (dirichletEnergyObj volume Omega) (dirichletL2NormSq volume Omega)
          {(1 : ℝ)} uStar (-lamStar) := by
  obtain ⟨lamStar, hlam_pos, hDir, hpoinc⟩ := first_dirichlet_data Omega hOmega_ne hOmega_bdd
  have hmin_ex : ∃ uStar : W1p0 volume Omega 2,
      dirichletL2NormSq volume Omega uStar = 1 ∧ dirichletEnergyObj volume Omega uStar = lamStar :=
    exists_unit_of_isDirichletEigenvalue hDir
  rcases hmin_ex with ⟨uStar, huStar_norm, huStar_energy⟩
  have hmin := rayleigh_poincare_general hpoinc huStar_energy
  have hkkt := @kkt_of_rayleigh_minimizer_eq (Fin (n + 1)) _ volume _ Omega uStar lamStar
    huStar_norm huStar_energy hmin
  exact ⟨uStar, lamStar, hlam_pos, huStar_norm, hmin, huStar_energy.symm, hDir, hkkt⟩

/-- Concrete hypothesis-free attainment on `TauCeti.PDE.intervalDomain 0 1` with `lamStar = π²`. -/
theorem exists_dirichlet_rayleigh_minimizer_intervalDomain_unit :
    ∃ (uStar : W1p0 volume (intervalDomain 0 1) 2) (lamStar : ℝ),
      0 < lamStar ∧ lamStar = Real.pi ^ 2 ∧
        dirichletL2NormSq volume (intervalDomain 0 1) uStar = 1 ∧
        (∀ u : W1p0 volume (intervalDomain 0 1) 2,
          dirichletL2NormSq volume (intervalDomain 0 1) u = 1 →
            dirichletEnergyObj volume (intervalDomain 0 1) uStar ≤
              dirichletEnergyObj volume (intervalDomain 0 1) u) ∧
        lamStar = dirichletEnergyObj volume (intervalDomain 0 1) uStar ∧
        IsDirichletEigenvalue volume (intervalDomain 0 1) (fun _ ↦ 1) 0 0 lamStar ∧
        IsGeneralKKT (dirichletEnergyObj volume (intervalDomain 0 1))
          (dirichletL2NormSq volume (intervalDomain 0 1)) {(1 : ℝ)} uStar (-lamStar) := by
  obtain ⟨uStar, lamStar, hpos, hnorm, hmin, hlam_eq, hDir, hkkt⟩ :=
    exists_dirichlet_rayleigh_minimizer_and_kkt 0 (intervalDomain 0 1)
      (nonempty_intervalDomain_iff.mpr zero_lt_one) isBounded_intervalDomain
  have hleast := isLeast_isDirichletEigenvalue_laplacian_intervalDomain zero_lt_one
  have hge_pi : Real.pi ^ 2 ≤ lamStar := by have h := hleast.2 hDir; rwa [sub_zero, div_one] at h
  have hle_pi : lamStar ≤ Real.pi ^ 2 := by
    have h : IsDirichletEigenvalue volume (intervalDomain 0 1) (fun _ ↦ 1) 0 0
        ((Real.pi / (1 - 0)) ^ 2) := hleast.1
    rw [sub_zero, div_one] at h
    obtain ⟨w, hw_norm, hw_energy⟩ := exists_unit_of_isDirichletEigenvalue h
    rw [hlam_eq, ← hw_energy]; exact hmin w hw_norm
  exact ⟨uStar, lamStar, hpos, le_antisymm hle_pi hge_pi, hnorm, hmin, hlam_eq, hDir, hkkt⟩

end RayleighSphereKKT

section ClassicalALMExample

private lemma ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i <;> assumption

/-- Scalar quadratic objective `θ(x) = x² / 2` for the redundant linear-equality ALM example. -/
def exALMObj (x : ℝ) : ℝ := x ^ 2 / 2

theorem exALMObj_def : exALMObj = fun x : ℝ ↦ x ^ 2 / 2 := by rfl

@[simp]
theorem exALMObj_apply (x : ℝ) : exALMObj x = x ^ 2 / 2 := by rfl

/-- Rank-one linear constraint operator `S : ℝ →L[ℝ] ℝ²` mapping `x ↦ (x, 2 x)`. -/
def exALMS : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.toSpanSingleton ℝ !₂[(1 : ℝ), 2]

theorem exALMS_def : exALMS = ContinuousLinearMap.toSpanSingleton ℝ !₂[(1 : ℝ), 2] := by rfl

@[simp]
theorem exALMS_apply (x : ℝ) : exALMS x = !₂[x, 2 * x] := by
  apply ext_fin2 <;> simp [exALMS, mul_comm]

/-- Singleton constraint right-hand side `K = {(1, 2)}` encoding `x = 1` and `2 x = 2`. -/
def exALMK : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[(1 : ℝ), 2]}

theorem exALMK_def : exALMK = {!₂[(1 : ℝ), 2]} := by rfl

@[simp]
theorem mem_exALMK_iff {ζ : EuclideanSpace ℝ (Fin 2)} : ζ ∈ exALMK ↔ ζ = !₂[(1 : ℝ), 2] := by rfl

/-- Transition matrix `J = (1 / (1 + 5 β)) [[1 + 4 β, -2 β], [-2 β, 1 + β]]` governing the shifted
multiplier iterates `λ^k + (1 / 5) (1, 2)` of the classical ALM. -/
def exALMMatrix (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (1 + 5 * β)) • Matrix.of ![![1 + 4 * β, -2 * β], ![-2 * β, 1 + β]]

theorem exALMMatrix_def (β : ℝ) :
    exALMMatrix β =
      (1 / (1 + 5 * β)) • Matrix.of ![![1 + 4 * β, -2 * β], ![-2 * β, 1 + β]] := by rfl

private lemma hasGradientAt_exALMObj (x : ℝ) : HasGradientAt exALMObj x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt exALMObj ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x)) x := by
    have heq_fn : exALMObj = fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      ext y; rw [exALMObj_apply, Real.norm_eq_abs, sq_abs]; ring
    rw [heq_fn]; exact (hasFDerivAt_id x).norm_sq.const_mul (1 / 2 : ℝ)
  have heq : (toDual ℝ ℝ) x = (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) :=
    ContinuousLinearMap.ext fun v ↦ by simp [toDual_apply_apply]
  rwa [heq]

private lemma differentiable_exALMObj : Differentiable ℝ exALMObj :=
  fun x ↦ (hasGradientAt_exALMObj x).differentiableAt

/-- Gradient identity `∇ exALMObj(x) = x` on `ℝ`. -/
theorem gradient_exALMObj (x : ℝ) : gradient exALMObj x = x := (hasGradientAt_exALMObj x).gradient

private lemma isStronglyConvexGrad_exALMObj : IsStronglyConvexGrad 1 exALMObj := by
  rw [isStronglyConvexGrad_iff]; intro u v
  rw [gradient_exALMObj, gradient_exALMObj, Real.norm_eq_abs, sq_abs]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]; linarith

/-- Global optimality of `xStar = 1` for `min (x² / 2)` subject to `exALMS x ∈ exALMK`. -/
theorem isModelGlobalMinimizer_exALM : IsModelGlobalMinimizer exALMObj exALMS exALMK 1 := by
  rw [isModelGlobalMinimizer_iff]; refine ⟨by simp, fun u hu ↦ ?_⟩
  rw [mem_exALMK_iff, exALMS_apply] at hu
  rw [show u = 1 from congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hu]

/-- Verification that `λStar = -(1 / 5) • (1, 2)` is the essential Lagrange multiplier of the
redundant equality-constrained problem at `xStar = 1`. -/
theorem isEssentialLagrangeMultiplier_exALM :
    IsEssentialLagrangeMultiplier exALMObj exALMS exALMK 1 (-(1 / 5 : ℝ) • !₂[(1 : ℝ), 2]) := by
  rw [isEssentialLagrangeMultiplier_iff]; refine ⟨?_, fun v ↦ ?_, fun ζ hζ ↦ ?_⟩
  · apply Submodule.le_topologicalClosure; refine ⟨-(1 / 5 : ℝ), ?_⟩
    apply ext_fin2 <;> [simp; (simp; ring)]
  · rw [gradient_exALMObj, exALMS_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · have hmem : ζ ∈ closure {!₂[(1 : ℝ), 2]} :=
      closure_mono (fun _ hz ↦ hz.1 : exALMK ∩ (exALMS.range : Set _) ⊆ {!₂[(1 : ℝ), 2]}) hζ
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hmem
    have hs1 : exALMS 1 = !₂[(1 : ℝ), 2] := by apply ext_fin2 <;> simp
    rw [hmem, hs1, sub_self, inner_zero_right, neg_zero]

/-- Characterization `{lam | IsProperLagrangeMultiplier exALMObj exALMS exALMK 1 lam} =
{lam | lam 0 + 2 * lam 1 + 1 = 0}` of all proper Lagrange multipliers at `xStar = 1`. -/
theorem properLagrangeMultiplier_set_exALM :
    {lam : EuclideanSpace ℝ (Fin 2) | IsProperLagrangeMultiplier exALMObj exALMS exALMK 1 lam} =
      {lam : EuclideanSpace ℝ (Fin 2) | lam 0 + 2 * lam 1 + 1 = 0} := by
  ext lam
  simp only [Set.mem_ofPred, isProperLagrangeMultiplier_iff, gradient_exALMObj, mem_exALMK_iff]
  have hs1 : exALMS 1 = !₂[(1 : ℝ), 2] := by apply ext_fin2 <;> simp
  refine ⟨fun ⟨hstat, _⟩ ↦ ?_, fun hline ↦ ⟨fun v ↦ ?_, fun ζ hζ ↦ ?_⟩⟩
  · have h1 := hstat 1; rw [hs1, PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1; linarith
  · rw [exALMS_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linear_combination v * hline
  · rw [hζ, hs1, sub_self, inner_zero_right, neg_zero]

/-- Existence of a classical ALM iterate sequence `(xSeq, ζSeq, lamSeq)` for `(exALMObj, exALMS,
exALMK)` starting from any initial multiplier `lam₀` whenever `0 < β`. -/
theorem exists_isALMIterateSeq_exALM {β : ℝ} (hβ : 0 < β)
    (lam₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (xSeq : ℕ → ℝ) (ζSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)),
      lamSeq 0 = lam₀ ∧ IsALMIterateSeq exALMObj exALMS exALMK β xSeq ζSeq lamSeq :=
  exists_isALMIterateSeq zero_lt_one hβ ⟨!₂[(1 : ℝ), 2], rfl⟩ isClosed_singleton
    (convex_singleton _) differentiable_exALMObj isStronglyConvexGrad_exALMObj lam₀

private lemma alm_step_identities_exALM {β : ℝ} {xSeq : ℕ → ℝ}
    {ζSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hALM : IsALMIterateSeq exALMObj exALMS exALMK β xSeq ζSeq lamSeq) (k : ℕ) :
    ζSeq (k + 1) = !₂[(1 : ℝ), 2] ∧
      (lamSeq (k + 1)) 0 = (lamSeq k) 0 + β * (xSeq (k + 1) - 1) ∧
      (lamSeq (k + 1)) 1 = (lamSeq k) 1 + 2 * β * (xSeq (k + 1) - 1) ∧
      xSeq (k + 1) + (lamSeq (k + 1)) 0 + 2 * (lamSeq (k + 1)) 1 = 0 := by
  have hζ : ζSeq (k + 1) = !₂[(1 : ℝ), 2] := alm_mem_K hALM k
  have hupd := (isALMIterateSeq_iff.mp hALM k).2
  have h0 : (lamSeq (k + 1)) 0 = (lamSeq k) 0 + β * (xSeq (k + 1) - 1) := by
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hupd
    rw [hζ] at hc; simpa [exALMS_apply] using hc
  have h1 : (lamSeq (k + 1)) 1 = (lamSeq k) 1 + 2 * β * (xSeq (k + 1) - 1) := by
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hupd; rw [hζ] at hc
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, exALMS_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc; linarith
  have hstat := alm_stationary_inner differentiable_exALMObj hALM k 1
  rw [gradient_exALMObj, exALMS_apply, PiLp.inner_apply, Fin.sum_univ_two] at hstat
  simp only [RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hstat
  exact ⟨hζ, h0, h1, by linarith⟩

/-- Exact scalar contraction recurrence `(λ^{k+1}_1 + 2 λ^{k+1}_2 + 1) =
(1 / (1 + 5 β)) (λ^k_1 + 2 λ^k_2 + 1)` along any classical ALM iterate sequence for `β > 0`. -/
theorem alm_scalar_residual_recurrence_exALM {β : ℝ} {xSeq : ℕ → ℝ}
    {ζSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)} (hβ : 0 < β)
    (hALM : IsALMIterateSeq exALMObj exALMS exALMK β xSeq ζSeq lamSeq) (k : ℕ) :
    (lamSeq (k + 1)) 0 + 2 * (lamSeq (k + 1)) 1 + 1 =
      (1 / (1 + 5 * β)) * ((lamSeq k) 0 + 2 * (lamSeq k) 1 + 1) := by
  obtain ⟨_, h0, h1, _⟩ := alm_step_identities_exALM hALM k
  have hden : 1 + 5 * β ≠ 0 := by positivity
  have hrel : (1 + 5 * β) * ((lamSeq (k + 1)) 0 + 2 * (lamSeq (k + 1)) 1 + 1) =
      (lamSeq k) 0 + 2 * (lamSeq k) 1 + 1 := by nlinarith
  field_simp [hden]; linarith

/-- Exact primal residual formula `xSeq 1 - 1 = -(1 / (1 + 5 β)) (λ^0_1 + 2 λ^0_2 + 1)` at the
first subproblem step and geometric contraction `xSeq (k + 2) - 1 = (1 / (1 + 5 β)) (xSeq (k + 1)
- 1)` for all subsequent iterates `k : ℕ`. -/
theorem alm_primal_recurrence_exALM {β : ℝ} {xSeq : ℕ → ℝ}
    {ζSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)} (hβ : 0 < β)
    (hALM : IsALMIterateSeq exALMObj exALMS exALMK β xSeq ζSeq lamSeq) :
    xSeq 1 - 1 = -(1 / (1 + 5 * β)) * ((lamSeq 0) 0 + 2 * (lamSeq 0) 1 + 1) ∧
      ∀ k : ℕ, xSeq (k + 2) - 1 = (1 / (1 + 5 * β)) * (xSeq (k + 1) - 1) := by
  have hx_eq : ∀ k : ℕ, xSeq (k + 1) - 1 = -((lamSeq (k + 1)) 0 + 2 * (lamSeq (k + 1)) 1 + 1) :=
    fun k ↦ by obtain ⟨_, _, _, hstat⟩ := alm_step_identities_exALM hALM k; linarith
  exact ⟨by rw [hx_eq 0, alm_scalar_residual_recurrence_exALM hβ hALM 0]; ring, fun k ↦ by
    rw [hx_eq (k + 1), alm_scalar_residual_recurrence_exALM hβ hALM (k + 1), hx_eq k]; ring⟩

/-- Vector linear recurrence `λ^{k+1} + (1 / 5) (1, 2) = J (λ^k + (1 / 5) (1, 2))` governed by
`exALMMatrix β` along any classical ALM iterate sequence for `β > 0`. -/
theorem alm_vector_recurrence_exALM {β : ℝ} {xSeq : ℕ → ℝ}
    {ζSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)} (hβ : 0 < β)
    (hALM : IsALMIterateSeq exALMObj exALMS exALMK β xSeq ζSeq lamSeq) (k : ℕ) :
    lamSeq (k + 1) + (1 / 5 : ℝ) • !₂[(1 : ℝ), 2] =
      (exALMMatrix β).toEuclideanLin (lamSeq k + (1 / 5 : ℝ) • !₂[(1 : ℝ), 2]) := by
  obtain ⟨_, h0, h1, _⟩ := alm_step_identities_exALM hALM k
  have hscal := alm_scalar_residual_recurrence_exALM hβ hALM k
  have hx : xSeq (k + 1) - 1 = -(1 / (1 + 5 * β)) * ((lamSeq k) 0 + 2 * (lamSeq k) 1 + 1) := by
    linarith
  have hden : 1 + 5 * β ≠ 0 := by positivity
  apply ext_fin2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, exALMMatrix_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
    rw [h0, hx]; field_simp [hden]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, exALMMatrix_def, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply]
    rw [h1, hx]; field_simp [hden]; ring

/-- Symmetry, positive definiteness, and exact determinant `det (exALMMatrix β) = 1 / (1 + 5 β) < 1`
(in particular `det (exALMMatrix β) ≠ 1`) for every penalty parameter `β > 0`. -/
theorem isSymm_posDef_det_exALMMatrix {β : ℝ} (hβ : 0 < β) :
    (exALMMatrix β).IsSymm ∧ (exALMMatrix β).PosDef ∧
      (exALMMatrix β).det = 1 / (1 + 5 * β) ∧ (exALMMatrix β).det < 1 ∧
      (exALMMatrix β).det ≠ 1 := by
  have hden_pos : 0 < 1 + 5 * β := by positivity
  have hden_ne : 1 + 5 * β ≠ 0 := hden_pos.ne'
  have hsymm : (exALMMatrix β).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exALMMatrix_def]
  have hpos : (exALMMatrix β).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ ((exALMMatrix β) *ᵥ x) =
        (1 / (1 + 5 * β)) * ((x 0) ^ 2 + (x 1) ^ 2 + β * (2 * x 0 - x 1) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, star_trivial,
        exALMMatrix_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hsum_pos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
      by_contra hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (by ext i; fin_cases i <;> assumption)
    rw [hquad]; exact mul_pos (div_pos zero_lt_one hden_pos) (by positivity)
  have hdet : (exALMMatrix β).det = 1 / (1 + 5 * β) := by
    rw [Matrix.det_fin_two]
    simp only [Fin.isValue, exALMMatrix_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hden_ne]; ring
  have hlt1 : (exALMMatrix β).det < 1 := by rw [hdet]; exact (div_lt_one hden_pos).mpr (by linarith)
  exact ⟨hsymm, hpos, hdet, hlt1, hlt1.ne⟩

/-- Convergence of primal iterates `xSeq → 1`, convergence of range projections `λ^k_1 + 2 λ^k_2 →
-1`, convergence of `Metric.infDist (lamSeq k) Λ → 0`, and full norm convergence of `lamSeq` to an
explicit proper Lagrange multiplier `lamLim ∈ Λ` (hence boundedness of `Set.range lamSeq`,
refuting unboundedness) for every classical ALM iterate sequence with `β > 0`. -/
theorem alm_convergence_and_bounded_multipliers_exALM {β : ℝ} {xSeq : ℕ → ℝ}
    {ζSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)} (hβ : 0 < β)
    (hALM : IsALMIterateSeq exALMObj exALMS exALMK β xSeq ζSeq lamSeq) :
    Tendsto xSeq atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (lamSeq k) 0 + 2 * (lamSeq k) 1) atTop (𝓝 (-1)) ∧
      Tendsto (fun k ↦ Metric.infDist (lamSeq k)
        {lam : EuclideanSpace ℝ (Fin 2) | lam 0 + 2 * lam 1 + 1 = 0}) atTop (𝓝 0) ∧
      (∃ lamLim : EuclideanSpace ℝ (Fin 2),
        IsProperLagrangeMultiplier exALMObj exALMS exALMK 1 lamLim ∧
          Tendsto lamSeq atTop (𝓝 lamLim)) ∧
      Bornology.IsBounded (Set.range lamSeq) := by
  let q : ℝ := 1 / (1 + 5 * β); let s₀ : ℝ := (lamSeq 0) 0 + 2 * (lamSeq 0) 1 + 1
  have hden_pos : 0 < 1 + 5 * β := by positivity
  have hq_lim : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg zero_le_one hden_pos.le)
      ((div_lt_one hden_pos).mpr (by linarith))
  have hs_pow : ∀ k : ℕ, (lamSeq k) 0 + 2 * (lamSeq k) 1 + 1 = q ^ k * s₀ := fun k ↦ by
    induction k with
    | zero => simp [s₀]
    | succ k ih => rw [alm_scalar_residual_recurrence_exALM hβ hALM k, ih]; dsimp [q]; ring
  have horth_const : ∀ k : ℕ, 2 * (lamSeq k) 0 - (lamSeq k) 1 =
      2 * (lamSeq 0) 0 - (lamSeq 0) 1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => obtain ⟨_, h0, h1, _⟩ := alm_step_identities_exALM hALM k; linarith
  let lamLim : EuclideanSpace ℝ (Fin 2) := lamSeq 0 - (s₀ / 5) • !₂[(1 : ℝ), 2]
  have hlam_closed : ∀ k : ℕ, lamSeq k = lamLim + ((q ^ k * s₀) / 5) • !₂[(1 : ℝ), 2] :=
    fun k ↦ by
      have hs_k := hs_pow k; have ho_k := horth_const k; apply ext_fin2
      · simp only [lamLim, s₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]; linarith
      · simp only [lamLim, s₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  have hlamLim_line : lamLim 0 + 2 * lamLim 1 + 1 = 0 := by
    simp only [lamLim, s₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hlamLim_plm : IsProperLagrangeMultiplier exALMObj exALMS exALMK 1 lamLim := by
    change lamLim ∈ {lam | IsProperLagrangeMultiplier exALMObj exALMS exALMK 1 lam}
    rwa [properLagrangeMultiplier_set_exALM]
  have hlam_tendsto : Tendsto lamSeq atTop (𝓝 lamLim) := by
    have hterm : Tendsto (fun k : ℕ ↦ ((q ^ k * s₀) / 5) • !₂[(1 : ℝ), 2]) atTop (𝓝 0) := by
      simpa using ((hq_lim.mul_const s₀).div_const 5).smul_const (!₂[(1 : ℝ), 2])
    simpa [← hlam_closed] using (tendsto_const_nhds (x := lamLim)).add hterm
  have hx_tendsto : Tendsto xSeq atTop (𝓝 1) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    have hx_form : (fun k : ℕ ↦ xSeq (k + 1)) = fun k : ℕ ↦ 1 - (q * s₀) * q ^ k := by
      ext k; obtain ⟨_, _, _, _⟩ := alm_step_identities_exALM hALM k
      have hs1 := hs_pow (k + 1); rw [pow_succ'] at hs1; linarith
    rw [hx_form]
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hq_lim.const_mul (q * s₀))
  have hproj_tendsto : Tendsto (fun k ↦ (lamSeq k) 0 + 2 * (lamSeq k) 1) atTop (𝓝 (-1)) := by
    rw [show (fun k ↦ (lamSeq k) 0 + 2 * (lamSeq k) 1) = fun k ↦ -1 + q ^ k * s₀ from
      funext fun k ↦ by linarith [hs_pow k]]
    simpa [add_zero] using (tendsto_const_nhds (x := (-1 : ℝ))).add (hq_lim.mul_const s₀)
  have hdist_tendsto : Tendsto (fun k ↦ Metric.infDist (lamSeq k)
      {lam : EuclideanSpace ℝ (Fin 2) | lam 0 + 2 * lam 1 + 1 = 0}) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun _ ↦ Metric.infDist_le_dist_of_mem hlamLim_line)
      (tendsto_iff_dist_tendsto_zero.mp hlam_tendsto)
  exact ⟨hx_tendsto, hproj_tendsto, hdist_tendsto, ⟨lamLim, hlamLim_plm, hlam_tendsto⟩,
    Metric.isBounded_range_of_tendsto lamSeq hlam_tendsto⟩

end ClassicalALMExample

end

end

end Papers.arxiv_2306_03261
