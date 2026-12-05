module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C. Berselli, Stefanos Georgiadis,
   "Three results on the Energy conservation for the 3D Euler equations", arXiv:2307.04410,
   https://arxiv.org/abs/2307.04410, DOI: https://doi.org/10.1007/s00030-024-00924-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04410.MollifierLp

import PaperLib.Analysis.Sobolev.BanachAubinLions
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Constantin–E–Titi Commutator and Mollified Energy Identities

Formalizes the Constantin–E–Titi quadratic commutator decomposition (`eq:commutator-Euler`),
smooth test-field construction in $\mathcal{D}_T$, spatial integration by parts for the matrix
divergence operator, and continuous-in-time mollified trajectories and energy identities for weak
PDEs and Euler solutions (`energy-eq`).

## Source correspondence

* Section 2.1 (`main.tex`, lines 453–462):
  * Constantin–E–Titi commutator: `cetRemainder`,
    `cetRemainder_eq_torusIntegral`, `cet_commutator_eq`.
* Section 3 (`main.tex`, lines 489–506):
  * Mollified Euler energy identity: `isTestFieldT_smul`,
    `torusMatDiv`, `integral_inner_torusSpatialGrad_eq_neg_torusMatDiv`,
    `exists_continuous_mollified_pde_rep`, `exists_continuous_mollified_euler_rep`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Constantin–E–Titi Commutator -/

/-- Constantin–E–Titi remainder integral
$r_\varepsilon(u, u)(z) = \int_{\mathbb{R}^3} \rho_\varepsilon(y)\,
(u(z - y) - u(z)) \otimes (u(z - y) - u(z))\,\mathrm{d}y$. -/
def cetRemainder (ρ : Vec3 → ℝ) (ε : ℝ) (u : Torus3 → Vec3) (z : Torus3) : Mat3 :=
  ∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y •
    outerVec3 (u (z - toTorus3 y) - u z) (u (z - toTorus3 y) - u z)

/-- Pointwise evaluation of `cetRemainder`. -/
theorem cetRemainder_apply (ρ : Vec3 → ℝ) (ε : ℝ) (u : Torus3 → Vec3) (z : Torus3) :
    cetRemainder ρ ε u z =
      ∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y •
        outerVec3 (u (z - toTorus3 y) - u z) (u (z - toTorus3 y) - u z) := by rfl

/-- Torus-integral form of `cetRemainder` for $\varepsilon \in (0, 1]$. -/
theorem cetRemainder_eq_torusIntegral {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (u : Torus3 → Vec3) (z : Torus3) :
    cetRemainder ρ ε u z =
      ∫ w : Torus3, periodizedKernel ρ ε w •
        outerVec3 (u (z - w) - u z) (u (z - w) - u z) ∂μT := by
  rw [cetRemainder_apply, ← periodicMollify_apply (u := fun w ↦ outerVec3 (u w - u z) (u w - u z))]
  exact periodicMollify_eq_torusIntegral hρ hε0 hε1 _ z

/-- Any $L^2(\mu_T)$ vector field has $u \otimes u \in L^1(\mu_T)$. -/
theorem memLp_outerVec3_self {u : Torus3 → Vec3} (hu : MemLp u 2 μT) :
    MemLp (fun w ↦ outerVec3 (u w) (u w)) 1 μT := by
  have haesm : AEStronglyMeasurable (fun w ↦ outerVec3 (u w) (u w)) μT :=
    continuous_outerVec3.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  refine memLp_one_iff_integrable.2 ((hu.integrable_norm_pow two_ne_zero).congr' haesm ?_)
  filter_upwards with w
  rw [norm_outerVec3, ← sq, Real.norm_of_nonneg (sq_nonneg _)]

private def outerLeftCLM (v : Vec3) : Vec3 →L[ℝ] Mat3 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ outerVec3 u v
      map_add' := fun u₁ u₂ ↦ outerVec3_add_left u₁ u₂ v
      map_smul' := fun c u ↦ outerVec3_smul_left c u v }
    ‖v‖ fun u ↦ by change ‖outerVec3 u v‖ ≤ ‖v‖ * ‖u‖; rw [norm_outerVec3, mul_comm]

private def outerRightCLM (u : Vec3) : Vec3 →L[ℝ] Mat3 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ outerVec3 u v
      map_add' := fun v₁ v₂ ↦ outerVec3_add_right u v₁ v₂
      map_smul' := fun c v ↦ outerVec3_smul_right c u v }
    ‖u‖ fun v ↦ by change ‖outerVec3 u v‖ ≤ ‖u‖ * ‖v‖; rw [norm_outerVec3]

/-- **Constantin–E–Titi commutator identity (`eq:commutator-Euler`)**:
$(u \otimes u)_\varepsilon = u_\varepsilon \otimes u_\varepsilon + r_\varepsilon(u, u)
- (u - u_\varepsilon) \otimes (u - u_\varepsilon)$. -/
theorem cet_commutator_eq {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) {u : Torus3 → Vec3} (hu : MemLp u 2 μT) (z : Torus3) :
    periodicMollify ρ ε (fun w ↦ outerVec3 (u w) (u w)) z =
      outerVec3 (periodicMollify ρ ε u z) (periodicMollify ρ ε u z) +
        cetRemainder ρ ε u z -
        outerVec3 (u z - periodicMollify ρ ε u z) (u z - periodicMollify ρ ε u z) := by
  have hu1 := hu.mono_exponent one_le_two
  have huu1 := memLp_outerVec3_self hu
  have hul1 : MemLp (fun w ↦ outerVec3 (u w) (u z)) 1 μT :=
    (outerLeftCLM (u z)).comp_memLp' hu1
  have hur1 : MemLp (fun w ↦ outerVec3 (u z) (u w)) 1 μT :=
    (outerRightCLM (u z)).comp_memLp' hu1
  have hcc1 : MemLp (fun _ : Torus3 ↦ outerVec3 (u z) (u z)) 1 μT := memLp_const _
  have hdecomp : (fun w ↦ outerVec3 (u w - u z) (u w - u z)) =
      fun w ↦ (outerVec3 (u w) (u w) - outerVec3 (u w) (u z)) -
        (outerVec3 (u z) (u w) - outerVec3 (u z) (u z)) := by
    funext w; ext ⟨i, j⟩; simp only [outerVec3_sub_left, outerVec3_sub_right, PiLp.sub_apply]; ring
  have hsub12 : MemLp (fun w ↦ outerVec3 (u w) (u w) - outerVec3 (u w) (u z)) 1 μT :=
    huu1.sub hul1
  have hsub34 : MemLp (fun w ↦ outerVec3 (u z) (u w) - outerVec3 (u z) (u z)) 1 μT :=
    hur1.sub hcc1
  have hrem : cetRemainder ρ ε u z =
      periodicMollify ρ ε (fun w ↦ outerVec3 (u w) (u w)) z -
        outerVec3 (periodicMollify ρ ε u z) (u z) -
        (outerVec3 (u z) (periodicMollify ρ ε u z) - outerVec3 (u z) (u z)) := by
    have hl : periodicMollify ρ ε (fun w ↦ outerVec3 (u w) (u z)) z =
        outerVec3 (periodicMollify ρ ε u z) (u z) :=
      (periodicMollify_comp_clm (outerLeftCLM (u z)) hρ hε0 hu1 z).symm
    have hr : periodicMollify ρ ε (fun w ↦ outerVec3 (u z) (u w)) z =
        outerVec3 (u z) (periodicMollify ρ ε u z) :=
      (periodicMollify_comp_clm (outerRightCLM (u z)) hρ hε0 hu1 z).symm
    rw [cetRemainder_apply,
      ← periodicMollify_apply (u := fun w ↦ outerVec3 (u w - u z) (u w - u z)),
      hdecomp, periodicMollify_sub hρ hε0 hsub12 hsub34,
      periodicMollify_sub hρ hε0 huu1 hul1, periodicMollify_sub hρ hε0 hur1 hcc1,
      hl, hr, periodicMollify_const hρ hε0]
  rw [hrem, outerVec3_sub_left, outerVec3_sub_right, outerVec3_sub_right]
  ext ⟨i, j⟩
  simp only [PiLp.sub_apply, PiLp.add_apply]
  ring

/-! ### 2. Smooth Test Fields, Matrix Divergence, and Commutator Pairing -/

/-- Smoothness of the spatial Jacobian matrix `torusSpatialGrad u` for smooth `u`. -/
theorem IsSmoothTorus.spatialGrad {u : Torus3 → Vec3} (hu : IsSmoothTorus u) :
    IsSmoothTorus (torusSpatialGrad u) := by
  have hlift : periodicLift (torusSpatialGrad u) = fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
      periodicLift (torusPartialDeriv p.2 fun w ↦ u w p.1) x := by
    ext x ⟨i, j⟩; simp [periodicLift_apply]
  rw [isSmoothTorus_iff, hlift]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.2 fun p ↦ isSmoothTorus_iff.1 ((hu.coord p.1).partialDeriv p.2))

private lemma torusPartialDeriv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : Torus3 → F} (hf : IsSmoothTorus f) (j : Fin 3) (z : Torus3) :
    torusPartialDeriv j (fun w ↦ c • f w) z = c • torusPartialDeriv j f z := by
  have hd : DifferentiableAt ℝ (fun h : Vec3 ↦ f (z + toTorus3 h)) 0 := by
    have hfn : (fun h : Vec3 ↦ f (z + toTorus3 h)) =
        fun h : Vec3 ↦ periodicLift f (principalLift z + h) := by
      ext h; simp [periodicLift_apply, map_add, toTorus3_principalLift]
    rw [hfn]
    exact ((isSmoothTorus_iff.1 hf).differentiable (by simp)).differentiableAt.comp 0
      ((differentiableAt_const _).add differentiableAt_id)
  rw [torusPartialDeriv_def, torusPartialDeriv_def]
  change (fderiv ℝ (c • fun h : Vec3 ↦ f (z + toTorus3 h)) 0) (EuclideanSpace.single j 1) = _
  rw [(hd.hasFDerivAt.const_smul c).fderiv, smul_apply]

private lemma torusSpatialGrad_smul (c : ℝ) {f : Torus3 → Vec3} (hf : IsSmoothTorus f)
    (z : Torus3) : torusSpatialGrad (fun w ↦ c • f w) z = c • torusSpatialGrad f z := by
  ext ⟨i, j⟩
  have hfn : (fun w ↦ (c • f w) i) = fun w ↦ c • f w i := by ext w; simp [smul_eq_mul]
  rw [torusSpatialGrad_apply, hfn, torusPartialDeriv_smul c (hf.coord i) j z,
    PiLp.smul_apply, torusSpatialGrad_apply]

/-- A smooth compactly-supported scalar time cutoff multiplied by a smooth divergence-free spatial
field defines a valid test field in $\mathcal{D}_T$. -/
theorem isTestFieldT_smul {T : ℝ} {χ : ℝ → ℝ} {ψ : Torus3 → Vec3}
    (hχ : ContDiff ℝ ∞ χ) (hχ_supp : ∃ T' : ℝ, T' < T ∧ ∀ t : ℝ, T' ≤ t → χ t = 0)
    (hψ : IsSmoothDivFree ψ) : IsTestFieldT T (fun t z ↦ χ t • ψ z) := by
  obtain ⟨hψ_sm, hψ_div⟩ := isSmoothDivFree_iff.1 hψ
  rw [isTestFieldT_iff]
  have hsm : ContDiff ℝ ∞ (fun p : ℝ × Vec3 ↦ χ p.1 • ψ (toTorus3 p.2)) := by
    simp_rw [← periodicLift_apply]
    exact (hχ.comp contDiff_fst).smul ((isSmoothTorus_iff.1 hψ_sm).comp contDiff_snd)
  refine ⟨hsm, hχ_supp.imp fun T' h ↦ ⟨h.1, fun t ht z ↦ by rw [h.2 t ht, zero_smul]⟩,
    fun t z ↦ ?_⟩
  rw [torusDiv_def]
  have hcomp (i : Fin 3) : torusPartialDeriv i (fun w ↦ (χ t • ψ w) i) z =
      χ t * torusPartialDeriv i (fun w ↦ ψ w i) z := by
    have hfn : (fun w ↦ (χ t • ψ w) i) = fun w ↦ χ t • ψ w i := by ext w; simp [smul_eq_mul]
    rw [hfn, torusPartialDeriv_smul (χ t) (hψ_sm.coord i) i z, smul_eq_mul]
  simp_rw [hcomp, ← Finset.mul_sum, ← torusDiv_def, hψ_div z, mul_zero]

/-- Row-wise spatial divergence of a matrix field on $\mathbb{T}^3$:
$(\mathrm{div}\,M)_i = \sum_{j=0}^2 \partial_{x_j} M_{i,j}$. -/
def torusMatDiv (M : Torus3 → Mat3) (z : Torus3) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦ ∑ j : Fin 3, torusPartialDeriv j (fun w ↦ M w (i, j)) z

/-- Component evaluation of `torusMatDiv`. -/
@[simp]
theorem torusMatDiv_apply (M : Torus3 → Mat3) (z : Torus3) (i : Fin 3) :
    torusMatDiv M z i = ∑ j : Fin 3, torusPartialDeriv j (fun w ↦ M w (i, j)) z := by rfl

/-- Integration by parts on $\mathbb{T}^3$ for matrix fields:
$\int M : \nabla\psi = -\int (\mathrm{div}\,M) \cdot \psi$. -/
theorem integral_inner_torusSpatialGrad_eq_neg_torusMatDiv {M : Torus3 → Mat3}
    {ψ : Torus3 → Vec3} (hM : IsSmoothTorus M) (hψ : IsSmoothTorus ψ) :
    ∫ z, ⟪M z, torusSpatialGrad ψ z⟫_ℝ ∂μT = - ∫ z, ⟪torusMatDiv M z, ψ z⟫_ℝ ∂μT := by
  have hM_c (i j : Fin 3) := hM.comp_clm (EuclideanSpace.proj (𝕜 := ℝ) (i, j))
  have hL : ∫ z, ⟪M z, torusSpatialGrad ψ z⟫_ℝ ∂μT =
      ∑ p : Fin 3 × Fin 3, ∫ z, M z (p.1, p.2) * torusPartialDeriv p.2 (fun w ↦ ψ w p.1) z ∂μT := by
    have hpt (z : Torus3) : ⟪M z, torusSpatialGrad ψ z⟫_ℝ =
        ∑ p : Fin 3 × Fin 3, M z (p.1, p.2) * torusPartialDeriv p.2 (fun w ↦ ψ w p.1) z := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [torusSpatialGrad_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [hpt]
    exact integral_finsetSum Finset.univ fun p _ ↦ ((hM_c p.1 p.2).continuous.mul
      ((hψ.coord p.1).partialDeriv p.2).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hR : ∫ z, ⟪torusMatDiv M z, ψ z⟫_ℝ ∂μT =
      ∑ p : Fin 3 × Fin 3, ∫ z, torusPartialDeriv p.2 (fun w ↦ M w (p.1, p.2)) z * ψ z p.1 ∂μT := by
    have hpt (z : Torus3) : ⟪torusMatDiv M z, ψ z⟫_ℝ = ∑ p : Fin 3 × Fin 3,
        torusPartialDeriv p.2 (fun w ↦ M w (p.1, p.2)) z * ψ z p.1 := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, torusMatDiv_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp_rw [hpt]
    exact integral_finsetSum Finset.univ fun p _ ↦ (((hM_c p.1 p.2).partialDeriv
      p.2).continuous.mul (hψ.coord p.1).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hL, hR, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦
    integral_mul_torusPartialDeriv (hM_c p.1 p.2) (hψ.coord p.1) p.2

/-- Canonical embedding of the periodic mollification $u_\varepsilon$ into `divFreeHSubmodule`. -/
def mollifiedDivFreeH {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {u : Torus3 → Vec3} (hu : MemDivFreeH u) : divFreeHSubmodule :=
  ⟨((isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 hu)).1.memLp 2).toLp
      (periodicMollify ρ ε u), by
    rw [divFreeHSubmodule_def]
    refine smoothDivFreeL2Submodule.le_topologicalClosure ?_
    rw [smoothDivFreeL2Submodule_def]
    exact Submodule.subset_span ⟨periodicMollify ρ ε u,
      isSmoothDivFree_periodicMollify hρ hε0 hε1 hu,
      ((isSmoothDivFree_iff.1
        (isSmoothDivFree_periodicMollify hρ hε0 hε1 hu)).1.memLp 2).coeFn_toLp⟩⟩

/-- Almost-everywhere pointwise identification of `mollifiedDivFreeH`. -/
theorem coeFn_mollifiedDivFreeH {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {u : Torus3 → Vec3} (hu : MemDivFreeH u) :
    ((mollifiedDivFreeH hρ hε0 hε1 hu : Lp Vec3 2 μT) : Torus3 → Vec3) =ᵐ[μT]
      periodicMollify ρ ε u :=
  ((isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 hu)).1.memLp 2).coeFn_toLp

/-- Squared $H$-norm of `mollifiedDivFreeH`. -/
theorem norm_sq_mollifiedDivFreeH {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {u : Torus3 → Vec3} (hu : MemDivFreeH u) :
    ‖mollifiedDivFreeH hρ hε0 hε1 hu‖ ^ 2 = ∫ z, ‖periodicMollify ρ ε u z‖ ^ 2 ∂μT := by
  change ‖((mollifiedDivFreeH hρ hε0 hε1 hu : divFreeHSubmodule) : Lp Vec3 2 μT)‖ ^ 2 = _
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((coeFn_mollifiedDivFreeH hρ hε0 hε1 hu).mono fun z hz ↦ by
    dsimp only; rw [hz])

/-- Commutator identity paired against $\nabla u_\varepsilon$ using $\int (u_\varepsilon \otimes
u_\varepsilon) : \nabla u_\varepsilon = 0$. -/
theorem integral_inner_periodicMollify_outerVec3_eq_commutator {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {u : Torus3 → Vec3} (hu : MemDivFreeH u) :
    ∫ z, ⟪periodicMollify ρ ε (fun w ↦ outerVec3 (u w) (u w)) z,
        torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT =
      ∫ z, ⟪cetRemainder ρ ε u z,
          torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT -
        ∫ z, ⟪outerVec3 (u z - periodicMollify ρ ε u z) (u z - periodicMollify ρ ε u z),
            torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT := by
  have hu_div := isSmoothDivFree_periodicMollify hρ hε0 hε1 hu
  obtain ⟨hu_sm, -⟩ := isSmoothDivFree_iff.1 hu_div
  have hgrad_sm := hu_sm.spatialGrad
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    hgrad_sm.continuous.continuousOn
  have hmoll_sm := isSmoothTorus_periodicMollify hρ hε0 (memLp_outerVec3_self hu.memLp)
  have hself_sm : IsSmoothTorus (fun z ↦ outerVec3 (periodicMollify ρ ε u z)
      (periodicMollify ρ ε u z)) := by
    have hlift : periodicLift (fun z ↦ outerVec3 (periodicMollify ρ ε u z)
        (periodicMollify ρ ε u z)) = fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        periodicLift (fun z ↦ periodicMollify ρ ε u z p.1) x *
          periodicLift (fun z ↦ periodicMollify ρ ε u z p.2) x := by
      ext x ⟨i, j⟩; simp [periodicLift_apply]
    rw [isSmoothTorus_iff, hlift]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun p ↦
        (isSmoothTorus_iff.1 (hu_sm.coord p.1)).mul (isSmoothTorus_iff.1 (hu_sm.coord p.2)))
  let F₁ z := ⟪periodicMollify ρ ε (fun w ↦ outerVec3 (u w) (u w)) z,
    torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ
  let F₂ z := ⟪outerVec3 (periodicMollify ρ ε u z) (periodicMollify ρ ε u z),
    torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ
  let F₃ z := ⟪outerVec3 (u z - periodicMollify ρ ε u z) (u z - periodicMollify ρ ε u z),
    torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ
  have hint1 : Integrable F₁ μT :=
    (hmoll_sm.continuous.inner hgrad_sm.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint2 : Integrable F₂ μT :=
    (hself_sm.continuous.inner hgrad_sm.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint3 : Integrable F₃ μT := by
    have hou1 := memLp_outerVec3_self (hu.memLp.sub (hu_sm.memLp 2))
    refine ((hou1.integrable le_rfl).norm.const_mul M).mono'
      (hou1.aestronglyMeasurable.inner hgrad_sm.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hM z (Set.mem_univ _)) (norm_nonneg _))
  have hpw (z : Torus3) : ⟪cetRemainder ρ ε u z, torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ =
      (F₁ z - F₂ z) + F₃ z := by
    have hrem : cetRemainder ρ ε u z =
        (periodicMollify ρ ε (fun w ↦ outerVec3 (u w) (u w)) z -
          outerVec3 (periodicMollify ρ ε u z) (periodicMollify ρ ε u z)) +
          outerVec3 (u z - periodicMollify ρ ε u z) (u z - periodicMollify ρ ε u z) := by
      rw [cet_commutator_eq hρ hε0 hu.memLp z]; abel
    simp only [F₁, F₂, F₃, hrem, inner_add_left, inner_sub_left]
  have hint12 : Integrable (fun z ↦ F₁ z - F₂ z) μT := hint1.sub hint2
  have heq : ∫ z, ⟪cetRemainder ρ ε u z, torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT =
      ∫ z, F₁ z ∂μT - ∫ z, F₂ z ∂μT + ∫ z, F₃ z ∂μT := by
    simp_rw [hpw]; rw [integral_add hint12 hint3, integral_sub hint1 hint2]
  linarith [integral_inner_outerVec3_torusSpatialGrad_eq_zero hu_div]

/-! ### 3. Space-Time `Lp` Measurability and Abstract $H$-Evolution Energy Identity -/

private lemma torusMatDiv_periodicMollify_eq_torusIntegral {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {A : Torus3 → Mat3} (hA : MemLp A 1 μT)
    (z : Torus3) (i : Fin 3) :
    torusMatDiv (periodicMollify ρ ε A) z i = ∑ j : Fin 3,
      ∫ w : Torus3, torusPartialDeriv j (periodizedKernel ρ ε) (z - w) * A w (i, j) ∂μT := by
  rw [torusMatDiv_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let proj : Mat3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (i, j)
  have hcoord : (fun w ↦ periodicMollify ρ ε A w (i, j)) =
      periodicMollify ρ ε (fun w ↦ proj (A w)) :=
    funext fun w ↦ periodicMollify_comp_clm proj hρ hε0 hA w
  have hprojA : MemLp (fun w ↦ proj (A w)) 1 μT := proj.comp_memLp' hA
  rw [hcoord, torusPartialDeriv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hprojA j z]
  simpa [proj, smul_eq_mul] using (integral_sub_left_eq_self
    (fun w : Torus3 ↦ torusPartialDeriv j (periodizedKernel ρ ε) w * A (z - w) (i, j)) μT z).symm

private lemma aestronglyMeasurable_torusConvolution_time {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ℝ} {H : ℝ → Torus3 → F}
    (hH : AEStronglyMeasurable (Function.uncurry H) ((volume.restrict (Set.Ioo 0 T)).prod μT))
    {K : Torus3 → ℝ} (hK : Continuous K) (z : Torus3) :
    AEStronglyMeasurable
      (fun s ↦ ∫ w : Torus3, K (z - w) • H s w ∂μT) (volume.restrict (Set.Ioo 0 T)) :=
  ((hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.comp_snd.smul
    hH).integral_prod_right'

private lemma aestronglyMeasurable_toLp_of_continuous_ae {μS : Measure ℝ}
    {F : ℝ → Torus3 → Vec3}
    (hF_meas : ∀ z : Torus3, AEStronglyMeasurable (fun s ↦ F s z) μS)
    (hF_cont : ∀ᵐ s ∂μS, Continuous (F s)) :
    AEStronglyMeasurable (fun s ↦
      @dite (Lp Vec3 2 μT) (MemLp (F s) 2 μT) (Classical.propDecidable _)
        (fun h ↦ h.toLp (F s)) (fun _ ↦ 0)) μS := by
  classical
  let indCLM (A : Set Torus3) (hA : MeasurableSet A) : Vec3 →L[ℝ] Lp Vec3 2 μT :=
    LinearMap.mkContinuous
      { toFun := indicatorConstLp 2 hA (measure_ne_top μT _)
        map_add' := fun x y ↦ (indicatorConstLp_add (p := 2) (hs := hA)
          (hμs := measure_ne_top μT _) (c := x) (c' := y)).symm
        map_smul' := fun r x ↦ by
          simpa using TauCeti.indicatorConstLp_smul hA (measure_ne_top μT _) r x }
      (μT.real A ^ (1 / (2 : ℝ≥0∞).toReal)) fun x ↦
        (norm_indicatorConstLp_le (p := 2) (hs := hA) (hμs := measure_ne_top μT A)
          (c := x)).trans_eq (mul_comm _ _)
  let cov (n : ℕ) := Metric.totallyBounded_iff.1 (isCompact_univ (X := Torus3)).totallyBounded
    (1 / ((n : ℝ) + 1)) (by positivity)
  let eFin (n : ℕ) := (cov n).choose_spec.1.toFinset.equivFin
  let ctr (n : ℕ) (m : Fin (cov n).choose_spec.1.toFinset.card) : Torus3 := ((eFin n).symm m).1
  let cell (n : ℕ) (m : Fin (cov n).choose_spec.1.toFinset.card) : Set Torus3 :=
    Metric.ball (ctr n m) (1 / ((n : ℝ) + 1)) \
      ⋃ j ∈ Finset.univ.filter (· < m), Metric.ball (ctr n j) (1 / ((n : ℝ) + 1))
  have hcell_meas (n : ℕ) (m : Fin (cov n).choose_spec.1.toFinset.card) :
      MeasurableSet (cell n m) :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_ball)
  let g (n : ℕ) (s : ℝ) : Lp Vec3 2 μT :=
    ∑ m, indCLM (cell n m) (hcell_meas n m) (F s (ctr n m))
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := g) (fun n ↦ by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
      (indCLM (cell n m) (hcell_meas n m)).continuous.comp_aestronglyMeasurable
        (hF_meas (ctr n m))) ?_
  filter_upwards [hF_cont] with s hs_cont
  have hs_mem : MemLp (F s) 2 μT := hs_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  change Tendsto (fun n ↦ g n s) atTop
    (𝓝 (@dite (Lp Vec3 2 μT) (MemLp (F s) 2 μT) (Classical.propDecidable _)
      (fun h ↦ h.toLp (F s)) (fun _ ↦ 0)))
  rw [dite_eq_left hs_mem, Metric.tendsto_atTop]
  intro η hη
  let Cμ : ℝ := μT.real Set.univ ^ (1 / (2 : ℝ≥0∞).toReal)
  let η' : ℝ := η / (2 * (Cμ + 1))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hs_cont) η' (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ0
  refine ⟨N, fun n hn ↦ ?_⟩
  have hr_lt : 1 / ((n : ℝ) + 1) < δ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hN
  have hdisj : Pairwise fun i j ↦ Disjoint (cell n i) (cell n j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]; intro w hwi hwj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hwj.2 (mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩) hwi.1)
    · exact hwi.2 (mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩) hwj.1)
  have hcov (w : Torus3) : ∃ m, w ∈ cell n m := by
    have hex : (Finset.univ.filter fun m ↦
        w ∈ Metric.ball (ctr n m) (1 / ((n : ℝ) + 1))).Nonempty := by
      rcases mem_iUnion₂.1 ((cov n).choose_spec.2 (Set.mem_univ w)) with ⟨y, hy, hyw⟩
      exact ⟨eFin n ⟨y, (cov n).choose_spec.1.mem_toFinset.2 hy⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [ctr] using hyw⟩⟩
    let m₀ := (Finset.univ.filter fun m ↦
      w ∈ Metric.ball (ctr n m) (1 / ((n : ℝ) + 1))).min' hex
    refine ⟨m₀, (Finset.mem_filter.1 (Finset.min'_mem _ hex)).2, fun hmem ↦ ?_⟩
    rcases mem_iUnion₂.1 hmem with ⟨j, hj, hjw⟩
    exact (lt_of_lt_of_le (Finset.mem_filter.1 hj).2
      (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjw⟩))).false
  have hbd_ae : ∀ᵐ w ∂μT, ‖(g n s - hs_mem.toLp (F s)) w‖ ≤ η' := by
    filter_upwards [Lp.coeFn_sub (g n s) (hs_mem.toLp (F s)),
      Lp.coeFn_fun_finsetSum Finset.univ
        (fun m ↦ indCLM (cell n m) (hcell_meas n m) (F s (ctr n m))),
      ae_all_iff.2 fun m ↦ indicatorConstLp_coeFn (p := 2) (hs := hcell_meas n m)
        (hμs := measure_ne_top μT _) (c := F s (ctr n m)), hs_mem.coeFn_toLp]
      with w hw_sub hw_sum hw_ind hw_fs
    obtain ⟨m₀, hm₀⟩ := hcov w
    have hw_ind' (m : Fin (cov n).choose_spec.1.toFinset.card) :
        ((indCLM (cell n m) (hcell_meas n m) (F s (ctr n m)) : Lp Vec3 2 μT) : Torus3 → Vec3) w =
          (cell n m).indicator (fun _ ↦ F s (ctr n m)) w := hw_ind m
    rw [hw_sub, Pi.sub_apply, hw_sum, hw_fs, Finset.sum_congr rfl fun m _ ↦ hw_ind' m,
      Finset.sum_eq_single m₀ (fun m _ hmm ↦ indicator_of_notMem
        (Set.disjoint_left.1 (hdisj hmm.symm) hm₀) _) (fun h ↦ (h (Finset.mem_univ m₀)).elim),
      indicator_of_mem hm₀, ← dist_eq_norm, dist_comm]
    exact (hδ ((Metric.mem_ball.1 hm₀.1).trans hr_lt)).le
  have hCμ : ((MeasureTheory.measureUnivNNReal μT : ℝ) ^ (ENNReal.toReal 2)⁻¹) = Cμ := by
    dsimp only [Cμ]
    rw [MeasureTheory.measureReal_def, ← MeasureTheory.coe_measureUnivNNReal μT,
      ENNReal.coe_toReal, one_div]
  have hnorm_le := (Lp.norm_le_of_ae_bound (by positivity : 0 ≤ η') hbd_ae).trans_eq (by
    rw [mul_comm, hCμ])
  have hCμ_div : Cμ / (2 * (Cμ + 1)) ≤ 1 / 2 := by
    have : 0 ≤ Cμ := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [dist_eq_norm]
  calc ‖g n s - hs_mem.toLp (F s)‖ ≤ η' * Cμ := hnorm_le
    _ = η * (Cμ / (2 * (Cμ + 1))) := by dsimp only [η']; ring
    _ ≤ η * (1 / 2) := mul_le_mul_of_nonneg_left hCμ_div hη.le
    _ < η := by linarith

/-- Uniqueness in `H` (`divFreeHSubmodule`) from inner products against all smooth
divergence-free test fields. -/
theorem divFreeHSubmodule_eq_of_inner_smooth {u v : divFreeHSubmodule}
    (h : ∀ (ψ : Torus3 → Vec3) (hψ : IsSmoothDivFree ψ),
      ⟪(u : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ =
        ⟪(v : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ) :
    u = v := by
  have hdiff : ∀ φ ∈ smoothDivFreeL2Submodule, ⟪(u - v : Lp Vec3 2 μT), φ⟫_ℝ = 0 := by
    intro φ hφ; rw [smoothDivFreeL2Submodule_def] at hφ
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [inner_add_right, ha, hb, add_zero]) (fun r a _ ha ↦ by
      rw [inner_smul_right, ha, mul_zero]) hφ
    rintro f ⟨ψ, hψ, hfψ⟩
    have hψ_sm := (isSmoothDivFree_iff.1 hψ).1
    rw [Lp.ext (hfψ.trans (hψ_sm.memLp 2).coeFn_toLp.symm), inner_sub_left, h ψ hψ, sub_self]
  let K : Submodule ℝ (Lp Vec3 2 μT) :=
    { carrier := {φ | ⟪(u - v : Lp Vec3 2 μT), φ⟫_ℝ = 0}
      zero_mem' := inner_zero_right _
      add_mem' := fun ha hb ↦ by
        change ⟪(u - v : Lp Vec3 2 μT), _⟫_ℝ = 0; rw [inner_add_right, ha, hb, add_zero]
      smul_mem' := fun r _ ha ↦ by
        change ⟪(u - v : Lp Vec3 2 μT), _⟫_ℝ = 0; rw [inner_smul_right, ha, mul_zero] }
  have hK : divFreeHSubmodule ≤ K := by
    rw [divFreeHSubmodule_def]
    exact smoothDivFreeL2Submodule.topologicalClosure_minimal (fun φ hφ ↦ hdiff φ hφ)
      (isClosed_singleton.preimage (continuous_const.inner continuous_id))
  have hself := hK (u - v).2
  change ⟪(u - v : Lp Vec3 2 μT), (u - v : Lp Vec3 2 μT)⟫_ℝ = 0 at hself
  rw [inner_self_eq_zero, sub_eq_zero] at hself
  exact Subtype.ext hself

private lemma setIntegral_Ioo_eq_of_zero_gt {T δ : ℝ} (hδT : δ < T) {f : ℝ → ℝ}
    (hf : ∀ t, δ < t → f t = 0) :
    ∫ t in Set.Ioo 0 T, f t = ∫ t in Set.Ioo 0 δ, f t := by
  have hae : (Set.Ioo 0 T).indicator f =ᵐ[volume] (Set.Ioo 0 δ).indicator f := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton δ)] with t ht
    rcases lt_trichotomy t δ with hlt | rfl | hgt
    · by_cases h0 : 0 < t <;> simp [h0, hlt, hlt.trans hδT]
    · exact (ht rfl).elim
    · simp [hgt.not_gt, hf t hgt]
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    integral_congr_ae hae]

private lemma cutoff_ident_init_of_weak {T : ℝ} (hT : 0 < T)
    {W₀ B : ℝ → divFreeHSubmodule} {c W_init : divFreeHSubmodule}
    (hB_int : IntegrableOn B (Set.Ioo 0 T) volume)
    (hc : W₀ =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ c + ∫ s in (0 : ℝ)..t, B s)
    (hweak : ∀ (χ : ℝ → ℝ) (ψ : Torus3 → Vec3),
      ContDiff ℝ ∞ χ → (∃ T' : ℝ, T' < T ∧ ∀ t : ℝ, T' ≤ t → χ t = 0) →
      ∀ hψ : IsSmoothDivFree ψ,
        ∫ t in Set.Ioo 0 T,
          (deriv χ t *
            ⟪(W₀ t : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ +
            χ t *
            ⟪(B t : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ) =
          - χ 0 *
            ⟪(W_init : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ) :
    c = W_init := by
  refine divFreeHSubmodule_eq_of_inner_smooth fun ψ hψ ↦ ?_
  let ψL : Lp Vec3 2 μT := ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ
  let L : divFreeHSubmodule →L[ℝ] ℝ := ((innerSL ℝ).flip ψL).comp divFreeHSubmodule.subtypeL
  have hL (u : divFreeHSubmodule) : L u = ⟪(u : Lp Vec3 2 μT), ψL⟫_ℝ := rfl
  let W_c : ℝ → divFreeHSubmodule := fun t ↦ c + ∫ s in (0 : ℝ)..t, B s
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, B s) (Set.Icc 0 T) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hB_int (Set.left_mem_Icc.2 hT.le)
  have hWc_cont : ContinuousOn W_c (Set.Icc 0 T) := continuousOn_const.add hprim_cont
  let χ : ℝ → ℝ → ℝ := fun δ t ↦ Real.smoothTransition (1 - t / δ)
  have h_diff (δ : ℝ) (hδ0 : 0 < δ) (hδT : δ < T) :
      |⟪(c : Lp Vec3 2 μT), ψL⟫_ℝ - ⟪(W_init : Lp Vec3 2 μT), ψL⟫_ℝ| ≤
        2 * (∫ s in Set.Ioo 0 δ, ‖B s‖) * ‖ψL‖ := by
    have hχ_cd : ContDiff ℝ ∞ (χ δ) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const δ))
    have hχ0 : χ δ 0 = 1 := by simp [χ]
    have hχ_zero (t : ℝ) (ht : δ ≤ t) : χ δ t = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [(one_le_div hδ0).2 ht])
    have hχ_abs (t : ℝ) : |χ δ t| ≤ 1 :=
      abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (1 - t / δ)],
        Real.smoothTransition.le_one _⟩
    have hχ_dnp (t : ℝ) : deriv (χ δ) t ≤ 0 := by
      refine le_of_tendsto (hχ_cd.differentiable (by simp) t).hasDerivAt.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Set.mem_Ioi.1 hh).le)
        (sub_nonpos.2 (Real.smoothTransition.monotone (by gcongr; linarith [Set.mem_Ioi.1 hh])))
    have hχ_dzero {t : ℝ} (ht : δ < t) : deriv (χ δ) t = 0 :=
      (Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (isOpen_Ioi (a := δ) |>.mem_nhds ht)
        fun s hs ↦ hχ_zero s hs.le)).trans (deriv_const t 0)
    have hB_int_δ := hB_int.mono_set (Set.Ioo_subset_Ioo_right hδT.le)
    have h_ftc : ∫ t in (0 : ℝ)..δ, deriv (χ δ) t = -1 := by
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hχ_cd.differentiable (by simp) x)
        ((hχ_cd.continuous_deriv (by simp)).intervalIntegrable 0 δ),
        hχ_zero δ le_rfl, hχ0, zero_sub]
    have hint_χB : IntegrableOn (fun t ↦ χ δ t * ⟪(B t : Lp Vec3 2 μT), ψL⟫_ℝ)
        (Set.Ioo 0 T) volume := by
      refine (hB_int.norm.const_mul ‖ψL‖).mono' (hχ_cd.continuous.aestronglyMeasurable.mul
        ((L.integrable_comp hB_int).aestronglyMeasurable.congr
          (Eventually.of_forall fun t ↦ hL (B t)))) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm ‖ψL‖ ‖B t‖]
      exact (mul_le_mul (hχ_abs t) (abs_real_inner_le_norm _ _) (abs_nonneg _)
        zero_le_one).trans_eq (by rw [one_mul]; rfl)
    have hint_dW : IntegrableOn (fun t ↦ deriv (χ δ) t * ⟪(W₀ t : Lp Vec3 2 μT), ψL⟫_ℝ)
        (Set.Ioo 0 T) volume := by
      have h1 : IntegrableOn (fun t ↦ deriv (χ δ) t * ⟪(W_c t : Lp Vec3 2 μT), ψL⟫_ℝ)
          (Set.Ioo 0 T) volume :=
        ((hχ_cd.continuous_deriv (by simp)).continuousOn.mul
          ((divFreeHSubmodule.subtypeL.continuous.comp_continuousOn hWc_cont).inner
            continuousOn_const)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      exact h1.congr (hc.mono fun t ht ↦ by dsimp only; rw [ht])
    have h_lhs : ∫ t in Set.Ioo 0 T, deriv (χ δ) t * ⟪(W₀ t : Lp Vec3 2 μT), ψL⟫_ℝ =
        - ⟪(c : Lp Vec3 2 μT), ψL⟫_ℝ + ∫ t in (0 : ℝ)..δ, deriv (χ δ) t *
          ⟪((∫ s in (0 : ℝ)..t, B s : divFreeHSubmodule) : Lp Vec3 2 μT), ψL⟫_ℝ := by
      have hcongr : (fun t ↦ deriv (χ δ) t * ⟪(W₀ t : Lp Vec3 2 μT), ψL⟫_ℝ)
          =ᵐ[volume.restrict (Set.Ioo 0 T)]
          fun t ↦ deriv (χ δ) t * ⟪(W_c t : Lp Vec3 2 μT), ψL⟫_ℝ :=
        hc.mono fun t ht ↦ by dsimp only [W_c]; rw [ht]
      rw [integral_congr_ae hcongr,
        setIntegral_Ioo_eq_of_zero_gt hδT (fun t ht ↦ by rw [hχ_dzero ht, zero_mul]),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ0.le]
      have hsplit2 (t : ℝ) : deriv (χ δ) t * ⟪(W_c t : Lp Vec3 2 μT), ψL⟫_ℝ =
          deriv (χ δ) t * ⟪(c : Lp Vec3 2 μT), ψL⟫_ℝ + deriv (χ δ) t *
            ⟪((∫ s in (0 : ℝ)..t, B s : divFreeHSubmodule) : Lp Vec3 2 μT), ψL⟫_ℝ := by
        dsimp only [W_c]
        change deriv (χ δ) t * ⟪(c : Lp Vec3 2 μT) + _, ψL⟫_ℝ = _
        rw [inner_add_left, mul_add]
      have hsplit2_fn : (fun t ↦ deriv (χ δ) t * ⟪(W_c t : Lp Vec3 2 μT), ψL⟫_ℝ) =
          fun t ↦ deriv (χ δ) t * ⟪(c : Lp Vec3 2 μT), ψL⟫_ℝ + deriv (χ δ) t *
            ⟪((∫ s in (0 : ℝ)..t, B s : divFreeHSubmodule) : Lp Vec3 2 μT), ψL⟫_ℝ :=
        funext hsplit2
      have h1_int : IntervalIntegrable (fun t ↦ deriv (χ δ) t * ⟪(c : Lp Vec3 2 μT), ψL⟫_ℝ)
          volume 0 δ :=
        ((hχ_cd.continuous_deriv (by simp)).mul_const _).intervalIntegrable 0 δ
      have h2_int : IntervalIntegrable (fun t ↦ deriv (χ δ) t *
            ⟪((∫ s in (0 : ℝ)..t, B s : divFreeHSubmodule) : Lp Vec3 2 μT), ψL⟫_ℝ)
          volume 0 δ :=
        (((hχ_cd.continuous_deriv (by simp)).continuousOn.mono
          (Set.Icc_subset_Icc_right hδT.le)).mul
          ((divFreeHSubmodule.subtypeL.continuous.comp_continuousOn
            (hprim_cont.mono (Set.Icc_subset_Icc_right hδT.le))).inner
            continuousOn_const)).intervalIntegrable_of_Icc hδ0.le
      rw [hsplit2_fn, intervalIntegral.integral_add h1_int h2_int,
        intervalIntegral.integral_mul_const, h_ftc, neg_one_mul]
    have h_err1 : |∫ t in (0 : ℝ)..δ, deriv (χ δ) t *
        ⟪((∫ s in (0 : ℝ)..t, B s : divFreeHSubmodule) : Lp Vec3 2 μT), ψL⟫_ℝ| ≤
        (∫ s in Set.Ioo 0 δ, ‖B s‖) * ‖ψL‖ := by
      have hfn_cont : ContinuousOn (fun t ↦ ‖deriv (χ δ) t *
          ⟪((∫ s in (0 : ℝ)..t, B s : divFreeHSubmodule) : Lp Vec3 2 μT), ψL⟫_ℝ‖) (Set.Icc 0 δ) :=
        (((hχ_cd.continuous_deriv (by simp)).continuousOn.mono
          (Set.Icc_subset_Icc_right hδT.le)).mul
          ((divFreeHSubmodule.subtypeL.continuous.comp_continuousOn
            (hprim_cont.mono (Set.Icc_subset_Icc_right hδT.le))).inner continuousOn_const)).norm
      calc |∫ t in (0 : ℝ)..δ, deriv (χ δ) t *
            ⟪((∫ s in (0 : ℝ)..t, B s : divFreeHSubmodule) : Lp Vec3 2 μT), ψL⟫_ℝ|
          ≤ ∫ t in (0 : ℝ)..δ, ‖deriv (χ δ) t *
              ⟪((∫ s in (0 : ℝ)..t, B s : divFreeHSubmodule) : Lp Vec3 2 μT), ψL⟫_ℝ‖ := by
            rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hδ0.le
        _ ≤ ∫ t in (0 : ℝ)..δ, (- deriv (χ δ) t) * ((∫ s in Set.Ioo 0 δ, ‖B s‖) * ‖ψL‖) := by
            refine intervalIntegral.integral_mono_on hδ0.le (hfn_cont.intervalIntegrable_of_Icc
              hδ0.le) (((hχ_cd.continuous_deriv (by simp)).neg.mul_const _).intervalIntegrable 0 δ)
              fun t ht ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (hχ_dnp t)]
            refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (neg_nonneg.2 (hχ_dnp t))
            rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
            change ‖∫ s in Set.Ioo 0 t, B s‖ ≤ _
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
            exact setIntegral_mono_set hB_int_δ.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Set.Ioo_subset_Ioo_right ht.2).eventuallySubset
        _ = (∫ s in Set.Ioo 0 δ, ‖B s‖) * ‖ψL‖ := by
            rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, h_ftc,
              neg_neg, one_mul]
    have h_err2 : |∫ t in Set.Ioo 0 T, χ δ t * ⟪(B t : Lp Vec3 2 μT), ψL⟫_ℝ| ≤
        (∫ s in Set.Ioo 0 δ, ‖B s‖) * ‖ψL‖ := by
      rw [setIntegral_Ioo_eq_of_zero_gt hδT (fun t ht ↦ by rw [hχ_zero t ht.le, zero_mul]),
        ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      calc ∫ t in Set.Ioo 0 δ, ‖χ δ t * ⟪(B t : Lp Vec3 2 μT), ψL⟫_ℝ‖
          ≤ ∫ t in Set.Ioo 0 δ, ‖B t‖ * ‖ψL‖ := by
            refine setIntegral_mono_on (hint_χB.mono_set (Set.Ioo_subset_Ioo_right hδT.le)).norm
              (hB_int_δ.norm.mul_const _) measurableSet_Ioo fun t _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hχ_abs t) (abs_real_inner_le_norm _ _) (abs_nonneg _)
              zero_le_one).trans_eq (by rw [one_mul]; rfl)
        _ = (∫ s in Set.Ioo 0 δ, ‖B s‖) * ‖ψL‖ := integral_mul_const _ _
    have hχ_pair := hweak (χ δ) ψ hχ_cd ⟨δ, hδT, hχ_zero⟩ hψ
    rw [hχ0, neg_one_mul, integral_add hint_dW hint_χB, h_lhs] at hχ_pair
    have h_id : ⟪(c : Lp Vec3 2 μT), ψL⟫_ℝ - ⟪(W_init : Lp Vec3 2 μT), ψL⟫_ℝ =
        (∫ t in (0 : ℝ)..δ, deriv (χ δ) t *
          ⟪((∫ s in (0 : ℝ)..t, B s : divFreeHSubmodule) : Lp Vec3 2 μT), ψL⟫_ℝ) +
        ∫ t in Set.Ioo 0 T, χ δ t * ⟪(B t : Lp Vec3 2 μT), ψL⟫_ℝ := by linarith
    rw [h_id]; exact (abs_add_le _ _).trans (by linarith [h_err1, h_err2])
  have hIoo : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Set.Ioo 0 T := Ioo_mem_nhdsGT hT
  have htend : Tendsto (fun δ : ℝ ↦ 2 * (∫ s in Set.Ioo 0 δ, ‖B s‖) * ‖ψL‖) (𝓝[>] 0) (𝓝 0) := by
    have hcont_int := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hB_int.norm (Set.left_mem_Icc.2 hT.le)
    have ht0 : Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..δ, ‖B s‖) (𝓝[>] 0) (𝓝 0) := by
      have ht_cc := (hcont_int 0 (Set.left_mem_Icc.2 hT.le)).tendsto
      rw [intervalIntegral.integral_same] at ht_cc
      exact ht_cc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2
        (hIoo.mono fun _ h ↦ Set.Ioo_subset_Icc_self h)))
    have heq : (fun δ : ℝ ↦ 2 * (∫ s in (0 : ℝ)..δ, ‖B s‖) * ‖ψL‖) =ᶠ[𝓝[>] 0]
        fun δ : ℝ ↦ 2 * (∫ s in Set.Ioo 0 δ, ‖B s‖) * ‖ψL‖ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [intervalIntegral.integral_of_le (Set.mem_Ioi.1 hδ).le, integral_Ioc_eq_integral_Ioo]
    simpa only [mul_zero, zero_mul] using
      (((tendsto_const_nhds (x := (2 : ℝ))).mul ht0).mul_const ‖ψL‖).congr' heq
  have hle0 : |⟪(c : Lp Vec3 2 μT), ψL⟫_ℝ - ⟪(W_init : Lp Vec3 2 μT), ψL⟫_ℝ| ≤ 0 :=
    ge_of_tendsto htend (hIoo.mono fun δ hδ ↦ h_diff δ hδ.1 hδ.2)
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle0 (abs_nonneg _)))

private lemma fubini_energy_identity_of_integral {T : ℝ} (hT : 0 < T)
    {W_init : divFreeHSubmodule} {B : ℝ → divFreeHSubmodule}
    (hB_int : IntegrableOn B (Set.Ioo 0 T) volume) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let W : ℝ → divFreeHSubmodule := fun s ↦ W_init + ∫ r in (0 : ℝ)..s, B r
    (1 / 2 : ℝ) * ‖W t‖ ^ 2 - (1 / 2 : ℝ) * ‖W_init‖ ^ 2 = ∫ s in Set.Ioo 0 t, ⟪B s, W s⟫_ℝ := by
  intro W
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hB_int (Set.left_mem_Icc.2 hT.le))
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [W]
  let μt : Measure ℝ := volume.restrict (Set.Ioo 0 t)
  have : IsFiniteMeasure μt := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hBt_int : Integrable B μt := hB_int.mono_set (Set.Ioo_subset_Ioo_right ht.2)
  let I : divFreeHSubmodule := ∫ s, B s ∂μt
  have hI_eq : ∫ s in (0 : ℝ)..t, B s = I := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have hnorm_sq : ‖W t‖ ^ 2 - ‖W_init‖ ^ 2 = 2 * ⟪W_init, I⟫_ℝ + ‖I‖ ^ 2 := by
    change ‖W_init + ∫ r in (0 : ℝ)..t, B r‖ ^ 2 - ‖W_init‖ ^ 2 = _
    rw [hI_eq, norm_add_sq_real]; ring
  have h_init_inner : ⟪W_init, I⟫_ℝ = ∫ s, ⟪B s, W_init⟫_ℝ ∂μt := by
    let L₀ : divFreeHSubmodule →L[ℝ] ℝ := (innerSL ℝ).flip W_init
    have hL₀ (u : divFreeHSubmodule) : L₀ u = ⟪u, W_init⟫_ℝ := rfl
    rw [real_inner_comm, ← hL₀ I, ← L₀.integral_comp_comm hBt_int]; rfl
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ ⟪B p.1, B p.2⟫_ℝ) (μt.prod μt) :=
    (hBt_int.norm.mul_prod hBt_int.norm).mono'
      ((hBt_int.aestronglyMeasurable.comp_fst).inner (hBt_int.aestronglyMeasurable.comp_snd))
      (Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _)
  have h_II_eq : ‖I‖ ^ 2 = ∫ p : ℝ × ℝ, ⟪B p.1, B p.2⟫_ℝ ∂(μt.prod μt) := by
    rw [← real_inner_self_eq_norm_sq I]
    let LI : divFreeHSubmodule →L[ℝ] ℝ := (innerSL ℝ).flip I
    have hLI (u : divFreeHSubmodule) : LI u = ⟪u, I⟫_ℝ := rfl
    rw [← hLI I, ← LI.integral_comp_comm hBt_int]
    have h_slice (s₁ : ℝ) : LI (B s₁) = ∫ s₂, ⟪B s₁, B s₂⟫_ℝ ∂μt := by
      let Ls : divFreeHSubmodule →L[ℝ] ℝ := innerSL ℝ (B s₁)
      change Ls (∫ s₂, B s₂ ∂μt) = _
      rw [← Ls.integral_comp_comm hBt_int]; rfl
    simp_rw [h_slice]
    exact (integral_prod _ h_prod_int).symm
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS₁ : MeasurableSet S₁ := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hS₂ : MeasurableSet S₂ := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hS_ae : (S₁ ∪ S₂ : Set (ℝ × ℝ)) =ᵐ[μt.prod μt] Set.univ := by
    have hdiag : (μt.prod μt) (Set.diagonal ℝ) = 0 := by
      rw [Measure.prod_apply isClosed_diagonal.measurableSet]
      have hrow (x : ℝ) : μt (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := by
        rw [show Prod.mk x ⁻¹' Set.diagonal ℝ = {x} by ext y; simp [eq_comm]]
        exact measure_singleton x
      simp_rw [hrow, lintegral_zero]
    filter_upwards [compl_mem_ae_iff.2 hdiag] with p hp
    simp only [Set.mem_compl_iff, Set.mem_diagonal_iff] at hp
    simpa [S₁, S₂] using (lt_or_gt_of_ne hp).symm
  have hswap : ∫ p in S₂, ⟪B p.1, B p.2⟫_ℝ ∂(μt.prod μt) =
      ∫ p in S₁, ⟪B p.1, B p.2⟫_ℝ ∂(μt.prod μt) := by
    have hpre : Prod.swap ⁻¹' S₁ = S₂ := by ext p; simp [S₁, S₂]
    have he : ∫ p in S₂, ⟪B p.1, B p.2⟫_ℝ ∂(μt.prod μt) =
        ∫ p in Prod.swap ⁻¹' S₁, ⟪B (Prod.swap p).1, B (Prod.swap p).2⟫_ℝ ∂(μt.prod μt) := by
      rw [hpre]; exact setIntegral_congr_fun hS₂ fun p _ ↦ real_inner_comm _ _
    rw [he]
    exact (Measure.measurePreserving_swap (μ := μt) (ν := μt)).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding (fun p : ℝ × ℝ ↦ ⟪B p.1, B p.2⟫_ℝ) S₁
  have hS₁_int : ∫ p in S₁, ⟪B p.1, B p.2⟫_ℝ ∂(μt.prod μt) =
      ∫ s₁, ⟪B s₁, W s₁ - W_init⟫_ℝ ∂μt := by
    rw [← integral_indicator hS₁, integral_prod _ (h_prod_int.indicator hS₁)]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with s₁ hs₁
    have hs₁_sub : Set.Iio s₁ ∩ Set.Ioo 0 t = Set.Ioo 0 s₁ := by
      ext s₂; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs₁.2⟩⟩
    have hind_eq : (fun s₂ ↦ S₁.indicator (fun p : ℝ × ℝ ↦ ⟪B p.1, B p.2⟫_ℝ) (s₁, s₂)) =
        (Set.Iio s₁).indicator (fun s₂ ↦ ⟪B s₁, B s₂⟫_ℝ) := by
      ext s₂; by_cases h : s₂ < s₁ <;> simp [S₁, h]
    change ∫ s₂, S₁.indicator (fun p : ℝ × ℝ ↦ ⟪B p.1, B p.2⟫_ℝ) (s₁, s₂) ∂μt = _
    rw [hind_eq, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hs₁_sub]
    let Ls : divFreeHSubmodule →L[ℝ] ℝ := innerSL ℝ (B s₁)
    change ∫ s₂ in Set.Ioo 0 s₁, Ls (B s₂) = _
    rw [Ls.integral_comp_comm (hB_int.mono_set (Set.Ioo_subset_Ioo_right (hs₁.2.le.trans ht.2)))]
    have hWdiff : W s₁ - W_init = ∫ s₂ in Set.Ioo 0 s₁, B s₂ := by
      simp only [W, add_sub_cancel_left, intervalIntegral.integral_of_le hs₁.1.le,
        integral_Ioc_eq_integral_Ioo]
    rw [← hWdiff]; rfl
  have hII_two : ‖I‖ ^ 2 = 2 * ∫ s, ⟪B s, W s - W_init⟫_ℝ ∂μt := by
    rw [h_II_eq, ← setIntegral_univ, ← setIntegral_congr_set hS_ae,
      setIntegral_union (Set.disjoint_left.2 fun p (h1 : p.2 < p.1) (h2 : p.1 < p.2) ↦
        lt_asymm h1 h2) hS₂ h_prod_int.integrableOn h_prod_int.integrableOn, hswap, hS₁_int]
    ring
  have hsplit_in : ∫ s, ⟪B s, W s⟫_ℝ ∂μt =
      (∫ s, ⟪B s, W_init⟫_ℝ ∂μt) + ∫ s, ⟪B s, W s - W_init⟫_ℝ ∂μt := by
    have hint1 : Integrable (fun s ↦ ⟪B s, W_init⟫_ℝ) μt :=
      ((innerSL ℝ).flip W_init).integrable_comp hBt_int
    have hint2 : Integrable (fun s ↦ ⟪B s, W s - W_init⟫_ℝ) μt := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuous_norm.comp_continuousOn hW_cont)
      refine (hBt_int.norm.const_mul (M + ‖W_init‖)).mono' (hBt_int.aestronglyMeasurable.inner
        (((hW_cont.mono (Set.Icc_subset_Icc_right ht.2)).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
          |>.sub aestronglyMeasurable_const)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add
          (by simpa using hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩) le_rfl))
        (norm_nonneg _))
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      dsimp only; rw [← inner_add_right, add_sub_cancel])
  linarith [hnorm_sq, h_init_inner, hII_two, hsplit_in]

private lemma exists_continuous_evol_of_weak {T : ℝ} (hT : 0 < T)
    (W₀ B : ℝ → divFreeHSubmodule) (W_init : divFreeHSubmodule)
    (hW₀_int : IntegrableOn W₀ (Set.Ioo 0 T) volume)
    (hB_int : IntegrableOn B (Set.Ioo 0 T) volume)
    (hweak : ∀ (χ : ℝ → ℝ) (ψ : Torus3 → Vec3),
      ContDiff ℝ ∞ χ → (∃ T' : ℝ, T' < T ∧ ∀ t : ℝ, T' ≤ t → χ t = 0) →
      ∀ hψ : IsSmoothDivFree ψ,
        ∫ t in Set.Ioo 0 T,
          (deriv χ t *
            ⟪(W₀ t : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ +
            χ t *
            ⟪(B t : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ) =
          - χ 0 *
            ⟪(W_init : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ) :
    ∃ W : ℝ → divFreeHSubmodule,
      ContinuousOn W (Set.Icc 0 T) ∧
      W 0 = W_init ∧
      W =ᵐ[volume.restrict (Set.Ioo 0 T)] W₀ ∧
      (∀ t ∈ Set.Icc 0 T, W t = W_init + ∫ s in (0 : ℝ)..t, B s) ∧
      (∀ t ∈ Set.Icc 0 T,
        (1 / 2 : ℝ) * ‖W t‖ ^ 2 - (1 / 2 : ℝ) * ‖W_init‖ ^ 2 =
          ∫ s in Set.Ioo 0 t, ⟪B s, W s⟫_ℝ) := by
  have hdist : ∀ φ : 𝓓(⟨Set.Ioo 0 T, isOpen_Ioo⟩, ℝ),
      ∫ t in Set.Ioo 0 T, deriv (φ : ℝ → ℝ) t • W₀ t =
        - ∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t • B t := by
    intro φ
    have hφ_cd : ContDiff ℝ ∞ (φ : ℝ → ℝ) := φ.contDiff
    have hφ_supp : ∃ T' : ℝ, T' < T ∧ ∀ t : ℝ, T' ≤ t → (φ : ℝ → ℝ) t = 0 := by
      by_cases hne : (tsupport (φ : ℝ → ℝ)).Nonempty
      · have hsup := φ.tsupport_subset (φ.hasCompactSupport.sSup_mem hne)
        refine ⟨(sSup (tsupport (φ : ℝ → ℝ)) + T) / 2, by linarith [hsup.2], fun t ht ↦ ?_⟩
        by_contra hnz
        linarith [le_csSup φ.hasCompactSupport.bddAbove (subset_tsupport (φ : ℝ → ℝ) hnz), hsup.2]
      · refine ⟨T / 2, by linarith, fun t _ ↦ ?_⟩
        by_contra hnz
        have hmem : t ∈ tsupport (φ : ℝ → ℝ) := subset_tsupport (φ : ℝ → ℝ) hnz
        rw [Set.not_nonempty_iff_eq_empty.1 hne] at hmem; exact hmem
    have hφ0 : (φ : ℝ → ℝ) 0 = 0 := by
      by_contra hnz; linarith [(φ.tsupport_subset (subset_tsupport (φ : ℝ → ℝ) hnz)).1]
    have hφ_int1 : IntegrableOn (fun t ↦ deriv (φ : ℝ → ℝ) t • W₀ t) (Set.Ioo 0 T) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hφ_cd.continuous_deriv (by simp)).continuousOn
      refine (hW₀_int.norm.const_mul M).mono'
        ((hφ_cd.continuous_deriv (by simp)).aestronglyMeasurable.smul hW₀_int.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right
            (hM t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _)))
    have hφ_int2 : IntegrableOn (fun t ↦ (φ : ℝ → ℝ) t • B t) (Set.Ioo 0 T) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
      refine (hB_int.norm.const_mul M).mono'
        (hφ_cd.continuous.aestronglyMeasurable.smul hB_int.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right
            (hM t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _)))
    rw [← sub_eq_zero, sub_neg_eq_add]
    refine divFreeHSubmodule_eq_of_inner_smooth fun ψ hψ ↦ ?_
    let ψL : Lp Vec3 2 μT := ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ
    let L : divFreeHSubmodule →L[ℝ] ℝ := ((innerSL ℝ).flip ψL).comp divFreeHSubmodule.subtypeL
    have hL (u : divFreeHSubmodule) : L u = ⟪(u : Lp Vec3 2 μT), ψL⟫_ℝ := rfl
    have hL_sm (a : ℝ) (u : divFreeHSubmodule) : L (a • u) = a * ⟪(u : Lp Vec3 2 μT), ψL⟫_ℝ := by
      rw [map_smul, smul_eq_mul, hL]
    have hsum : L ((∫ t in Set.Ioo 0 T, deriv (φ : ℝ → ℝ) t • W₀ t) +
        ∫ t in Set.Ioo 0 T, (φ : ℝ → ℝ) t • B t) = 0 := by
      rw [map_add, ← L.integral_comp_comm hφ_int1, ← L.integral_comp_comm hφ_int2]
      simp_rw [hL_sm]
      rw [← integral_add
        ((L.integrable_comp hφ_int1).congr (Eventually.of_forall fun t ↦ hL_sm _ _))
        ((L.integrable_comp hφ_int2).congr (Eventually.of_forall fun t ↦ hL_sm _ _))]
      simpa [ψL, hφ0] using hweak (φ : ℝ → ℝ) ψ hφ_cd hφ_supp hψ
    simpa [hL] using hsum
  obtain ⟨c, hc⟩ := TauCeti.exists_ae_eq_add_intervalIntegral_of_integral_deriv_smul
    hW₀_int.locallyIntegrableOn hB_int hdist
  rw [cutoff_ident_init_of_weak hT hB_int hc hweak] at hc
  let W : ℝ → divFreeHSubmodule := fun t ↦ W_init + ∫ s in (0 : ℝ)..t, B s
  exact ⟨W, continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hB_int (Set.left_mem_Icc.2 hT.le)),
    by simp [W], hc.symm, fun _ _ ↦ rfl, fun t ht ↦ fubini_energy_identity_of_integral hT hB_int ht⟩

/-- Measurable and integrable $H$-valued mollified field selector matching $u_\varepsilon(t)$
a.e. -/
theorem mollifiedFieldLp_spec {T : ℝ} {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {v : ℝ → Torus3 → Vec3}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hv_bd : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (v t) ∧ ∫ z, ‖v t z‖ ^ 2 ∂μT ≤ C) :
    ∃ W₀ : ℝ → divFreeHSubmodule,
      IntegrableOn W₀ (Set.Ioo 0 T) volume ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∃ ht : MemDivFreeH (v t), W₀ t = mollifiedDivFreeH hρ hε0 hε1 ht := by
  classical
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨C, hvC⟩ := hv_bd
  let K := periodizedKernel ρ ε
  have hK := (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous
  let F : ℝ → Torus3 → Vec3 := fun s z ↦ ∫ w : Torus3, K (z - w) • v s w ∂μT
  let FLp : ℝ → Lp Vec3 2 μT := fun s ↦
    @dite (Lp Vec3 2 μT) (MemLp (F s) 2 μT) (Classical.propDecidable _)
      (fun h ↦ h.toLp (F s)) (fun _ ↦ 0)
  let W₀ : ℝ → divFreeHSubmodule := fun s ↦ divFreeHSubmodule.orthogonalProjectionOnto (FLp s)
  have hF_meas : ∀ z : Torus3, AEStronglyMeasurable (fun s ↦ F s z)
      (volume.restrict (Set.Ioo 0 T)) := fun z ↦
    aestronglyMeasurable_torusConvolution_time hv_meas hK z
  have hF_ae : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      ∃ hs : MemDivFreeH (v s), F s = periodicMollify ρ ε (v s) := by
    filter_upwards [hvC] with s ⟨hs, _⟩
    exact ⟨hs, funext fun z ↦ (periodicMollify_eq_torusIntegral_sub hρ hε0 hε1 (v s) z).symm⟩
  have hF_cont : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), Continuous (F s) :=
    hF_ae.mono fun s ⟨hs, hseq⟩ ↦
      hseq ▸ (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 hs)).1.continuous
  have hW₀_eq : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      ∃ hs : MemDivFreeH (v s), W₀ s = mollifiedDivFreeH hρ hε0 hε1 hs := by
    filter_upwards [hF_ae, hF_cont] with s ⟨hs, hseq⟩ hs_cont
    have hs2 : MemLp (F s) 2 μT := hs_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
    have hFLp_eq : FLp s = (mollifiedDivFreeH hρ hε0 hε1 hs : Lp Vec3 2 μT) := by
      dsimp only [FLp]; rw [dite_eq_left hs2]
      exact Lp.ext (hs2.coeFn_toLp.trans
        (by rw [hseq]; exact (coeFn_mollifiedDivFreeH hρ hε0 hε1 hs).symm))
    refine ⟨hs, Subtype.ext ?_⟩
    change (divFreeHSubmodule.starProjection (FLp s) : Lp Vec3 2 μT) = _
    rw [hFLp_eq, Submodule.starProjection_eq_self_iff.2 (mollifiedDivFreeH hρ hε0 hε1 hs).2]
  have hW₀_int : IntegrableOn W₀ (Set.Ioo 0 T) volume := by
    have hmeas := divFreeHSubmodule.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_toLp_of_continuous_ae hF_meas hF_cont)
    refine (integrable_const (Real.sqrt (max C 0))).mono' hmeas ?_
    filter_upwards [hvC, hW₀_eq] with s ⟨_, hbd⟩ ⟨hs, hweq⟩
    have hsq : ‖W₀ s‖ ^ 2 ≤ max C 0 := by
      rw [hweq, norm_sq_mollifiedDivFreeH]
      have h1 : ∫ z, ‖periodicMollify ρ ε (v s) z‖ ^ 2 ∂μT ≤ ∫ z, ‖v s z‖ ^ 2 ∂μT := by
        have hv2 := hs.memLp
        have hm2 := (isSmoothDivFree_iff.1
          (isSmoothDivFree_periodicMollify hρ hε0 hε1 hs)).1.memLp 2
        rw [← hv2.norm_toLp_sq, ← hm2.norm_toLp_sq]
        have he := eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hv2.aestronglyMeasurable
        have hnr : ‖hm2.toLp (periodicMollify ρ ε (v s))‖ ≤ ‖hv2.toLp (v s)‖ := by
          rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hm2.coeFn_toLp,
            eLpNorm_congr_ae hv2.coeFn_toLp]
          exact ENNReal.toReal_mono hv2.eLpNorm_lt_top.ne he
        exact pow_le_pow_left₀ (norm_nonneg _) hnr 2
      exact h1.trans (hbd.trans (le_max_left _ _))
    exact Real.le_sqrt_of_sq_le hsq
  exact ⟨W₀, hW₀_int, hW₀_eq⟩

/-! ### 4. Mollified Euler Evolution, Energy Identity, and Weakly Continuous Representative -/

/-- Measurable and integrable $H$-valued Leray-projected mollified matrix divergence selector. -/
theorem mollifiedMatDivProj_spec {T : ℝ} (_hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {A : ℝ → Torus3 → Mat3}
    (hA_meas : AEStronglyMeasurable (Function.uncurry A) ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hA_mem : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (A t) 1 μT)
    (hA_int : IntegrableOn (fun t ↦ ∫ z, ‖A t z‖ ∂μT) (Set.Ioo 0 T) volume) :
    ∃ D : ℝ → divFreeHSubmodule,
      IntegrableOn D (Set.Ioo 0 T) volume ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∀ (ψ : Torus3 → Vec3) (hψ : IsSmoothDivFree ψ),
        ⟪(D s : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ =
          ∫ z, ⟪A s z, torusSpatialGrad (periodicMollify ρ ε ψ) z⟫_ℝ ∂μT) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∀ {u : Torus3 → Vec3} (hu : MemDivFreeH u),
        ⟪D s, mollifiedDivFreeH hρ hε0 hε1 hu⟫_ℝ =
          ∫ z, ⟪periodicMollify ρ ε (A s) z,
            torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT) := by
  classical
  let K_sm (j : Fin 3) := (isSmoothTorus_periodizedKernel hρ hε0 hε1).partialDeriv j
  have hK_bd : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ (j : Fin 3) (z : Torus3),
      |torusPartialDeriv j (periodizedKernel ρ ε) z| ≤ CK := by
    have hbd (j : Fin 3) := IsCompact.exists_bound_of_continuousOn isCompact_univ
      (K_sm j).continuous.continuousOn
    let b (j : Fin 3) : ℝ := (hbd j).choose
    refine ⟨∑ j : Fin 3, max 0 (b j),
      Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _, fun j z ↦ ?_⟩
    exact ((hbd j).choose_spec z (Set.mem_univ _)).trans
      ((le_max_right 0 (b j)).trans
        (Finset.single_le_sum (fun i _ ↦ le_max_left 0 (b i)) (Finset.mem_univ j)))
  obtain ⟨CK, hCK0, hCK⟩ := hK_bd
  let F : ℝ → Torus3 → Vec3 := fun s z ↦
    if MemLp (A s) 1 μT then - torusMatDiv (periodicMollify ρ ε (A s)) z else 0
  let FLp : ℝ → Lp Vec3 2 μT := fun s ↦
    @dite (Lp Vec3 2 μT) (MemLp (F s) 2 μT) (Classical.propDecidable _)
      (fun h ↦ h.toLp (F s)) (fun _ ↦ 0)
  let D : ℝ → divFreeHSubmodule := fun s ↦ divFreeHSubmodule.orthogonalProjectionOnto (FLp s)
  have hF_meas : ∀ z : Torus3, AEStronglyMeasurable (fun s ↦ F s z)
      (volume.restrict (Set.Ioo 0 T)) := fun z ↦ by
    let term (i : Fin 3) (s : ℝ) : ℝ := - ∑ j : Fin 3,
      ∫ w : Torus3, torusPartialDeriv j (periodizedKernel ρ ε) (z - w) * A s w (i, j) ∂μT
    let G_aux (s : ℝ) : Vec3 := ∑ i : Fin 3, term i s • EuclideanSpace.single i (1 : ℝ)
    have hG_meas : AEStronglyMeasurable G_aux (volume.restrict (Set.Ioo 0 T)) := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hterm : AEStronglyMeasurable (term i) (volume.restrict (Set.Ioo 0 T)) := by
        refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_).neg
        have hAij : AEStronglyMeasurable (Function.uncurry fun s w ↦ A s w (i, j))
            ((volume.restrict (Set.Ioo 0 T)).prod μT) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous.comp_aestronglyMeasurable hA_meas
        exact aestronglyMeasurable_torusConvolution_time hAij (K_sm j).continuous z
      exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).continuous
        ).comp_aestronglyMeasurable hterm
    refine hG_meas.congr ?_
    filter_upwards [hA_mem] with s hs
    ext i
    simp only [F, hs, ↓reduceIte, PiLp.neg_apply, G_aux, Fin.sum_univ_three]
    rw [torusMatDiv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hs z i]
    fin_cases i <;> simp [term]
  have hF_cont : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), Continuous (F s) := by
    filter_upwards [hA_mem] with s hs
    have hsm := isSmoothTorus_periodicMollify hρ hε0 hs
    have hdiv_sm : IsSmoothTorus (torusMatDiv (periodicMollify ρ ε (A s))) := by
      have hlift : periodicLift (torusMatDiv (periodicMollify ρ ε (A s))) = fun x ↦
          WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, periodicLift
            (torusPartialDeriv j fun w ↦ periodicMollify ρ ε (A s) w (i, j)) x := by
        ext x i; simp [periodicLift_apply, torusMatDiv_apply]
      rw [isSmoothTorus_iff, hlift]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi.2 fun i ↦ ContDiff.sum fun j _ ↦ isSmoothTorus_iff.1
          ((hsm.comp_clm (EuclideanSpace.proj (𝕜 := ℝ) (i, j))).partialDeriv j))
    have hfn : F s = fun z ↦ - torusMatDiv (periodicMollify ρ ε (A s)) z := by
      ext z; simp [F, hs]
    rw [hfn]; exact hdiv_sm.continuous.neg
  have hD_meas := divFreeHSubmodule.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_toLp_of_continuous_ae hF_meas hF_cont)
  have hF_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      ‖D s‖ ≤ μT.real Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) * (9 * CK * ∫ z, ‖A s z‖ ∂μT) := by
    filter_upwards [hA_mem, hF_cont] with s hs_mem hs_cont
    have hs2 : MemLp (F s) 2 μT := hs_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
    have hnn : 0 ≤ 9 * CK * ∫ w, ‖A s w‖ ∂μT :=
      mul_nonneg (mul_nonneg (by norm_num) hCK0) (integral_nonneg fun _ ↦ norm_nonneg _)
    have hpt (z : Torus3) : ‖F s z‖ ≤ 9 * CK * ∫ w, ‖A s w‖ ∂μT := by
      have hcoord (i : Fin 3) : |F s z i| ≤ 3 * CK * ∫ w, ‖A s w‖ ∂μT := by
        simp only [F, hs_mem, ↓reduceIte, PiLp.neg_apply, abs_neg]
        rw [torusMatDiv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hs_mem z i]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm (j : Fin 3) :
            |∫ w, torusPartialDeriv j (periodizedKernel ρ ε) (z - w) * A s w (i, j) ∂μT| ≤
              CK * ∫ w, ‖A s w‖ ∂μT := by
          rw [← Real.norm_eq_abs]
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← integral_const_mul]
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hs_mem.integrable le_rfl).norm.const_mul CK) (Eventually.of_forall fun w ↦ ?_)
          dsimp only; rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hCK j (z - w))
            ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (A s w) (i, j)))
            (abs_nonneg _) hCK0
        exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp; ring)
      have hsq : ‖F s z‖ ^ 2 ≤ (9 * CK * ∫ w, ‖A s w‖ ∂μT) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin 3, ‖F s z i‖ ^ 2
            ≤ ∑ _i : Fin 3, (3 * CK * ∫ w, ‖A s w‖ ∂μT) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = 3 * (3 * CK * ∫ w, ‖A s w‖ ∂μT) ^ 2 := by simp
          _ ≤ 9 * (3 * CK * ∫ w, ‖A s w‖ ∂μT) ^ 2 := by gcongr; norm_num
          _ = (9 * CK * ∫ w, ‖A s w‖ ∂μT) ^ 2 := by ring
      nlinarith [norm_nonneg (F s z), hnn]
    have hFLp_le : ‖FLp s‖ ≤ μT.real Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) *
        (9 * CK * ∫ w, ‖A s w‖ ∂μT) := by
      dsimp only [FLp]; rw [dite_eq_left hs2]
      have hb := Lp.norm_le_of_ae_bound hnn (hs2.coeFn_toLp.mono fun w hw ↦ hw ▸ hpt w)
      have hcov : ((MeasureTheory.measureUnivNNReal μT : ℝ)) = μT.real Set.univ := by
        rw [MeasureTheory.measureReal_def, ← MeasureTheory.coe_measureUnivNNReal μT,
          ENNReal.coe_toReal]
      simpa only [hcov, one_div, mul_comm (9 * CK * _)] using hb
    exact (Submodule.norm_starProjection_apply_le _ _).trans hFLp_le
  have hD_int : IntegrableOn D (Set.Ioo 0 T) volume := by
    refine ((hA_int.const_mul (9 * CK)).const_mul
      (μT.real Set.univ ^ (1 / (2 : ℝ≥0∞).toReal))).mono' hD_meas ?_
    filter_upwards [hF_bd] with s hs
    have hnn : 0 ≤ μT.real Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) * (9 * CK * ∫ z, ‖A s z‖ ∂μT) :=
      mul_nonneg (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hCK0) (integral_nonneg fun _ ↦ norm_nonneg _))
    simpa [Real.norm_of_nonneg hnn, mul_assoc] using hs
  refine ⟨D, hD_int, ?_, ?_⟩
  · filter_upwards [hA_mem, hF_cont] with s hs_mem hs_cont ψ hψ
    have hs2 : MemLp (F s) 2 μT := hs_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
    let ψL : Lp Vec3 2 μT := ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ
    have hψL_mem : ψL ∈ divFreeHSubmodule := by
      rw [divFreeHSubmodule_def]
      refine smoothDivFreeL2Submodule.le_topologicalClosure ?_
      rw [smoothDivFreeL2Submodule_def]
      exact Submodule.subset_span
        ⟨ψ, hψ, ((isSmoothDivFree_iff.1 hψ).1.memLp 2).coeFn_toLp⟩
    have hFLp_in : ⟪(D s : Lp Vec3 2 μT), ψL⟫_ℝ = ⟪FLp s, ψL⟫_ℝ := by
      have horth := Submodule.starProjection_inner_eq_zero (FLp s) ψL hψL_mem
      rw [inner_sub_left] at horth
      exact (sub_eq_zero.1 horth).symm
    have hsm_A := isSmoothTorus_periodicMollify hρ hε0 hs_mem
    have hψ_sm := (isSmoothDivFree_iff.1 hψ).1
    have hFLp_eq : ⟪FLp s, ψL⟫_ℝ = ∫ z, ⟪F s z, ψ z⟫_ℝ ∂μT := by
      rw [L2.inner_def]
      have hc1 : (FLp s : Torus3 → Vec3) =ᵐ[μT] F s := by
        dsimp only [FLp]; rw [dite_eq_left hs2]; exact hs2.coeFn_toLp
      exact integral_congr_ae (hc1.mp ((hψ_sm.memLp 2).coeFn_toLp.mono fun z hz2 hz1 ↦ by
        dsimp only; rw [hz1, hz2]))
    have hF_eq : ∫ z, ⟪F s z, ψ z⟫_ℝ ∂μT =
        ∫ z, ⟪periodicMollify ρ ε (A s) z, torusSpatialGrad ψ z⟫_ℝ ∂μT := by
      have h1 (z : Torus3) : ⟪F s z, ψ z⟫_ℝ =
          - ⟪torusMatDiv (periodicMollify ρ ε (A s)) z, ψ z⟫_ℝ := by
        simp [F, hs_mem, inner_neg_left]
      simp_rw [h1, integral_neg]
      rw [← integral_inner_torusSpatialGrad_eq_neg_torusMatDiv hsm_A hψ_sm]
    have hgrad_sm := hψ_sm.spatialGrad
    have hadj : ∫ z, ⟪periodicMollify ρ ε (A s) z, torusSpatialGrad ψ z⟫_ℝ ∂μT =
        ∫ z, ⟪A s z, torusSpatialGrad (periodicMollify ρ ε ψ) z⟫_ℝ ∂μT := by
      rw [integral_inner_periodicMollify hρ hε0 hε1 hs_mem (hgrad_sm.memLp ⊤)]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only
        rw [← torusSpatialGrad_periodicMollify_eq_periodicMollify hρ hε0 hε1
          hψ_sm.hasTorusWeakGrad])
    rw [hFLp_in, hFLp_eq, hF_eq, hadj]
  · filter_upwards [hA_mem, hF_cont] with s hs_mem hs_cont u hu
    have hs2 : MemLp (F s) 2 μT := hs_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
    let uε := mollifiedDivFreeH hρ hε0 hε1 hu
    have hFLp_in : ⟪D s, uε⟫_ℝ = ⟪FLp s, (uε : Lp Vec3 2 μT)⟫_ℝ := by
      have horth : ⟪FLp s - (D s : Lp Vec3 2 μT), (uε : Lp Vec3 2 μT)⟫_ℝ = 0 :=
        Submodule.starProjection_inner_eq_zero (FLp s) uε uε.2
      rw [inner_sub_left] at horth
      exact (sub_eq_zero.1 horth).symm
    have hu_sm := (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 hu)).1
    have hsm_A := isSmoothTorus_periodicMollify hρ hε0 hs_mem
    have hc1 : (FLp s : Torus3 → Vec3) =ᵐ[μT] F s := by
      dsimp only [FLp]; rw [dite_eq_left hs2]; exact hs2.coeFn_toLp
    have h_in_ae :
        (fun z ↦ ⟪(FLp s : Torus3 → Vec3) z, ((uε : Lp Vec3 2 μT) : Torus3 → Vec3) z⟫_ℝ) =ᵐ[μT]
          fun z ↦ ⟪F s z, periodicMollify ρ ε u z⟫_ℝ :=
      hc1.mp ((coeFn_mollifiedDivFreeH hρ hε0 hε1 hu).mono fun z hz2 hz1 ↦ by
        dsimp only [uε]; rw [hz1, hz2])
    rw [hFLp_in, L2.inner_def, integral_congr_ae h_in_ae]
    have h1 (z : Torus3) : ⟪F s z, periodicMollify ρ ε u z⟫_ℝ =
        - ⟪torusMatDiv (periodicMollify ρ ε (A s)) z, periodicMollify ρ ε u z⟫_ℝ := by
      simp [F, hs_mem, inner_neg_left]
    simp_rw [h1, integral_neg]
    rw [← integral_inner_torusSpatialGrad_eq_neg_torusMatDiv hsm_A hu_sm]

/-- Continuity on `[0, T]` transfers an a.e. norm bound on `(0, T)` to every `t ∈ [0, T]`. -/
theorem continuousOn_norm_le_of_ae_Ioo {T M : ℝ} (hT : 0 < T)
    {W : ℝ → divFreeHSubmodule} (hW : ContinuousOn W (Set.Icc 0 T))
    (hbd : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ‖W t‖ ≤ M) :
    ∀ t ∈ Set.Icc 0 T, ‖W t‖ ≤ M := by
  let S : Set ℝ := {t ∈ Set.Ioo 0 T | ‖W t‖ ≤ M}
  have hcl : Set.Icc 0 T ⊆ closure S := by
    intro t ht; rw [Metric.mem_closure_iff]; intro r hr
    let a := max 0 (t - r / 2); let b := min T (t + r / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      refine ⟨⟨hT, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T := fun s hs ↦
      ⟨(le_max_left 0 _).trans_lt hs.1, hs.2.trans_le (min_le_left T _)⟩
    have hpos : 0 < (volume.restrict (Set.Ioo 0 T)) (Set.Ioo a b) := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
    have hne : (Set.Ioo a b ∩ S).Nonempty := by
      by_contra hemp
      have hle0 : (volume.restrict (Set.Ioo 0 T)) (Set.Ioo a b) ≤ 0 := by
        calc (volume.restrict (Set.Ioo 0 T)) (Set.Ioo a b)
            ≤ (volume.restrict (Set.Ioo 0 T)) {s | ¬ ‖W s‖ ≤ M} := by
              refine measure_mono fun s hs ↦ ?_
              change ¬ ‖W s‖ ≤ M; intro hle; exact hemp ⟨s, hs, hsub hs, hle⟩
          _ = 0 := ae_iff.1 hbd
      exact hpos.not_ge hle0
    obtain ⟨s, hs_ab, hs_S⟩ := hne
    refine ⟨s, hs_S, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs_ab.2.trans_le (min_le_right T (t + r / 2))],
      by linarith [(le_max_right 0 (t - r / 2)).trans_lt hs_ab.1]⟩
  have hclosed : IsClosed {t ∈ Set.Icc 0 T | ‖W t‖ ≤ M} :=
    (continuous_norm.comp_continuousOn hW).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSsub : S ⊆ {t ∈ Set.Icc 0 T | ‖W t‖ ≤ M} := fun _ hs ↦
    ⟨Set.Ioo_subset_Icc_self hs.1, hs.2⟩
  intro t ht
  exact (hclosed.closure_subset_iff.2 hSsub (hcl ht)).2

/-- Abstract continuous-in-time mollified PDE trajectory in $H$ for weak equations of the form
$\partial_t v + \mathrm{div}\,A = 0$. -/
theorem exists_continuous_mollified_pde_rep {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {v₀ : Torus3 → Vec3}
    (hv₀ : MemDivFreeH v₀) {v : ℝ → Torus3 → Vec3}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hv_bd : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (v t) ∧ ∫ z, ‖v t z‖ ^ 2 ∂μT ≤ C)
    {A : ℝ → Torus3 → Mat3}
    (hA_meas : AEStronglyMeasurable (Function.uncurry A) ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hA_mem : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (A t) 1 μT)
    (hA_int : IntegrableOn (fun t ↦ ∫ z, ‖A t z‖ ∂μT) (Set.Ioo 0 T) volume)
    (hweak : ∀ φ : ℝ → Torus3 → Vec3, IsTestFieldT T φ →
      ∫ t in Set.Ioo 0 T, ∫ z,
        (⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ +
          ⟪A t z, torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
        - ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT) :
    ∃ W D : ℝ → divFreeHSubmodule,
      IntegrableOn D (Set.Ioo 0 T) volume ∧
      ContinuousOn W (Set.Icc 0 T) ∧
      W 0 = mollifiedDivFreeH hρ hε0 hε1 hv₀ ∧
      (∀ t ∈ Set.Icc 0 T, W t = mollifiedDivFreeH hρ hε0 hε1 hv₀ + ∫ s in (0 : ℝ)..t, D s) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∃ ht : MemDivFreeH (v t), W t = mollifiedDivFreeH hρ hε0 hε1 ht) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∀ (ψ : Torus3 → Vec3) (hψ : IsSmoothDivFree ψ),
        ⟪(D s : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ =
          ∫ z, ⟪A s z, torusSpatialGrad (periodicMollify ρ ε ψ) z⟫_ℝ ∂μT) ∧
      (∀ t ∈ Set.Icc 0 T,
        (1 / 2 : ℝ) * ‖W t‖ ^ 2 - (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT =
          ∫ s in Set.Ioo 0 t, ∫ z, ⟪periodicMollify ρ ε (A s) z,
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT) := by
  obtain ⟨W₀, hW₀_int, hW₀_eq⟩ := mollifiedFieldLp_spec hρ hε0 hε1 hv_meas hv_bd
  obtain ⟨D, hD_int, hD_weak, hD_moll⟩ :=
    mollifiedMatDivProj_spec hT hρ hε0 hε1 hA_meas hA_mem hA_int
  have hweak_H : ∀ (χ : ℝ → ℝ) (ψ : Torus3 → Vec3),
      ContDiff ℝ ∞ χ → (∃ T' : ℝ, T' < T ∧ ∀ t : ℝ, T' ≤ t → χ t = 0) →
      ∀ hψ : IsSmoothDivFree ψ,
        ∫ t in Set.Ioo 0 T,
          (deriv χ t *
            ⟪(W₀ t : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ +
            χ t *
            ⟪(D t : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ) =
          - χ 0 *
            ⟪(mollifiedDivFreeH hρ hε0 hε1 hv₀ : Lp Vec3 2 μT),
              ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ := by
    intro χ ψ hχ hχ_supp hψ
    let ψL : Lp Vec3 2 μT := ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ
    let ψε := periodicMollify ρ ε ψ
    have hψε : IsSmoothDivFree ψε := isSmoothDivFree_periodicMollify hρ hε0 hε1 hψ.memDivFreeH
    have hψε_sm := (isSmoothDivFree_iff.1 hψε).1
    have hψ_sm := (isSmoothDivFree_iff.1 hψ).1
    let φ : ℝ → Torus3 → Vec3 := fun t z ↦ χ t • ψε z
    have hwk := hweak φ (isTestFieldT_smul hχ hχ_supp hψε)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hχ.continuous.continuousOn
    obtain ⟨M₁, hM₁⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hχ.continuous_deriv (by simp)).continuousOn
    have hint1 : IntegrableOn (fun t ↦ deriv χ t * ⟪(W₀ t : Lp Vec3 2 μT), ψL⟫_ℝ)
        (Set.Ioo 0 T) volume := by
      refine (hW₀_int.norm.const_mul (M₁ * ‖ψL‖)).mono'
        ((hχ.continuous_deriv (by simp)).aestronglyMeasurable.mul
          (((innerSL ℝ).flip ψL).comp divFreeHSubmodule.subtypeL |>.integrable_comp
            hW₀_int).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |deriv χ t| * |⟪(W₀ t : Lp Vec3 2 μT), ψL⟫_ℝ|
          ≤ M₁ * (‖W₀ t‖ * ‖ψL‖) :=
            mul_le_mul (hM₁ t (Set.Ioo_subset_Icc_self ht)) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (le_trans (abs_nonneg _) (hM₁ t (Set.Ioo_subset_Icc_self ht)))
        _ = M₁ * ‖ψL‖ * ‖W₀ t‖ := by ring
    have hint2 : IntegrableOn (fun t ↦ χ t * ⟪(D t : Lp Vec3 2 μT), ψL⟫_ℝ)
        (Set.Ioo 0 T) volume := by
      refine (hD_int.norm.const_mul (M₀ * ‖ψL‖)).mono'
        (hχ.continuous.aestronglyMeasurable.mul
          (((innerSL ℝ).flip ψL).comp divFreeHSubmodule.subtypeL |>.integrable_comp
            hD_int).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |χ t| * |⟪(D t : Lp Vec3 2 μT), ψL⟫_ℝ|
          ≤ M₀ * (‖D t‖ * ‖ψL‖) :=
            mul_le_mul (hM₀ t (Set.Ioo_subset_Icc_self ht)) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (le_trans (abs_nonneg _) (hM₀ t (Set.Ioo_subset_Icc_self ht)))
        _ = M₀ * ‖ψL‖ * ‖D t‖ := by ring
    have htime_ae : (fun t ↦ ∫ z, (⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ +
          ⟪A t z, torusSpatialGrad (φ t) z⟫_ℝ) ∂μT) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ deriv χ t * ⟪(W₀ t : Lp Vec3 2 μT), ψL⟫_ℝ +
          χ t * ⟪(D t : Lp Vec3 2 μT), ψL⟫_ℝ := by
      filter_upwards [hW₀_eq, hD_weak, hA_mem] with t ⟨ht_df, hW_eq⟩ hDw hAm
      have hderiv (z : Torus3) : deriv (fun s ↦ φ s z) t = deriv χ t • ψε z := by
        have hd : HasDerivAt (fun s ↦ χ s • ψε z) (deriv χ t • ψε z) t :=
          (hχ.differentiable (by simp) t).hasDerivAt.smul_const (ψε z)
        exact hd.deriv
      have hgrad (z : Torus3) : torusSpatialGrad (φ t) z = χ t • torusSpatialGrad ψε z :=
        torusSpatialGrad_smul (χ t) hψε_sm z
      have hin1 : Integrable (fun z ↦ ⟪v t z, ψε z⟫_ℝ) μT := by
        obtain ⟨Mp, hMp⟩ :=
          IsCompact.exists_bound_of_continuousOn isCompact_univ hψε_sm.continuous.continuousOn
        refine ((ht_df.memLp.integrable one_le_two).norm.const_mul Mp).mono'
          (ht_df.memLp.aestronglyMeasurable.inner hψε_sm.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (hMp z (Set.mem_univ _)) (norm_nonneg _))
      have hin2 : Integrable (fun z ↦ ⟪A t z, torusSpatialGrad ψε z⟫_ℝ) μT := by
        obtain ⟨Mg, hMg⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
          hψε_sm.spatialGrad.continuous.continuousOn
        refine ((hAm.integrable le_rfl).norm.const_mul Mg).mono'
          (hAm.aestronglyMeasurable.inner hψε_sm.spatialGrad.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (hMg z (Set.mem_univ _)) (norm_nonneg _))
      have hW_in : ∫ z, ⟪v t z, ψε z⟫_ℝ ∂μT = ⟪(W₀ t : Lp Vec3 2 μT), ψL⟫_ℝ := by
        rw [← integral_inner_periodicMollify hρ hε0 hε1 (ht_df.memLp.mono_exponent one_le_two)
            (hψ_sm.memLp ⊤),
          hW_eq, L2.inner_def]
        refine integral_congr_ae ((coeFn_mollifiedDivFreeH hρ hε0 hε1 ht_df).mp
          ((hψ_sm.memLp 2).coeFn_toLp.mono fun z hz2 hz1 ↦ by dsimp only; rw [hz1, hz2]))
      have hpw_int : (fun z ↦ ⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ +
          ⟪A t z, torusSpatialGrad (φ t) z⟫_ℝ) =
          fun z ↦ deriv χ t * ⟪v t z, ψε z⟫_ℝ + χ t * ⟪A t z, torusSpatialGrad ψε z⟫_ℝ := by
        ext z; rw [hderiv, hgrad, inner_smul_right, inner_smul_right]
      rw [hpw_int, integral_add (hin1.const_mul _) (hin2.const_mul _),
        integral_const_mul, integral_const_mul, hW_in, hDw ψ hψ]
    have hrhs : - ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT =
        - χ 0 * ⟪(mollifiedDivFreeH hρ hε0 hε1 hv₀ : Lp Vec3 2 μT), ψL⟫_ℝ := by
      have h0_in : ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT =
          χ 0 * ∫ z, ⟪v₀ z, ψε z⟫_ℝ ∂μT := by
        simp_rw [φ, inner_smul_right, integral_const_mul]
      have h0_moll : ∫ z, ⟪v₀ z, ψε z⟫_ℝ ∂μT =
          ⟪(mollifiedDivFreeH hρ hε0 hε1 hv₀ : Lp Vec3 2 μT), ψL⟫_ℝ := by
        rw [← integral_inner_periodicMollify hρ hε0 hε1 (hv₀.memLp.mono_exponent one_le_two)
            (hψ_sm.memLp ⊤), L2.inner_def]
        exact integral_congr_ae ((coeFn_mollifiedDivFreeH hρ hε0 hε1 hv₀).mp
          ((hψ_sm.memLp 2).coeFn_toLp.mono fun z hz2 hz1 ↦ by dsimp only; rw [hz1, hz2]))
      rw [h0_in, h0_moll, neg_mul]
    rw [← hwk, integral_congr_ae htime_ae] at hrhs
    change ∫ t in Set.Ioo 0 T, (deriv χ t * ⟪(W₀ t : Lp Vec3 2 μT), ψL⟫_ℝ +
      χ t * ⟪(D t : Lp Vec3 2 μT), ψL⟫_ℝ) =
      - χ 0 * ⟪(mollifiedDivFreeH hρ hε0 hε1 hv₀ : Lp Vec3 2 μT), ψL⟫_ℝ
    exact hrhs
  obtain ⟨W, hW_cont, hW0, hW_ae, hW_int, hW_en⟩ :=
    exists_continuous_evol_of_weak hT W₀ D (mollifiedDivFreeH hρ hε0 hε1 hv₀) hW₀_int hD_int
      hweak_H
  refine ⟨W, D, hD_int, hW_cont, hW0, hW_int, ?_, hD_weak, fun t ht ↦ ?_⟩
  · filter_upwards [hW_ae, hW₀_eq] with t hwt ⟨ht_df, hw₀⟩
    exact ⟨ht_df, hwt.trans hw₀⟩
  · have h_en := hW_en t ht
    rw [norm_sq_mollifiedDivFreeH] at h_en
    rw [h_en]
    refine integral_congr_ae ?_
    have hsub := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2)
      (hW_ae.and (hW₀_eq.and hD_moll))
    filter_upwards [hsub] with s ⟨hws, ⟨hs_df, hw₀⟩, hdm⟩
    rw [hws, hw₀, hdm hs_df]

/-- Continuous-in-time mollified Euler trajectory satisfying the Constantin–E–Titi commutator
energy identity (`energy-eq`). -/
theorem exists_continuous_mollified_euler_rep {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3} (hv : IsWeakEulerSolution T v₀ v) :
    ∃ W : ℝ → divFreeHSubmodule,
      ContinuousOn W (Set.Icc 0 T) ∧
      W 0 = mollifiedDivFreeH hρ hε0 hε1 (isWeakEulerSolution_iff.1 hv).1 ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∃ ht : MemDivFreeH (v t), W t = mollifiedDivFreeH hρ hε0 hε1 ht) ∧
      (∀ t ∈ Set.Icc 0 T,
        (1 / 2 : ℝ) * ‖W t‖ ^ 2 - (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT =
          ∫ s in Set.Ioo 0 t,
            (∫ z, ⟪cetRemainder ρ ε (v s) z,
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
              ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                  (v s z - periodicMollify ρ ε (v s) z),
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)) := by
  obtain ⟨hv₀, hv_meas, ⟨C, hv_bd⟩, hv_weak⟩ := isWeakEulerSolution_iff.1 hv
  let A : ℝ → Torus3 → Mat3 := fun t z ↦ outerVec3 (v t z) (v t z)
  have hA_meas : AEStronglyMeasurable (Function.uncurry A)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) :=
    continuous_outerVec3.comp_aestronglyMeasurable (hv_meas.prodMk hv_meas)
  have hA_mem : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (A t) 1 μT :=
    hv_bd.mono fun t ⟨ht_df, _⟩ ↦ memLp_outerVec3_self ht_df.memLp
  have hA_int : IntegrableOn (fun t ↦ ∫ z, ‖A t z‖ ∂μT) (Set.Ioo 0 T) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    refine (integrable_const (max C 0)).mono' hA_meas.norm.integral_prod_right' ?_
    filter_upwards [hv_bd] with t ⟨_, hbd⟩
    have hnn : 0 ≤ ∫ z, ‖A t z‖ ∂μT := integral_nonneg fun _ ↦ norm_nonneg _
    have h_eq : ∫ z, ‖A t z‖ ∂μT = ∫ z, ‖v t z‖ ^ 2 ∂μT := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [A]; rw [norm_outerVec3, sq]
    rw [Real.norm_of_nonneg hnn, h_eq]
    exact hbd.trans (le_max_left _ _)
  obtain ⟨W, _, _, hW_cont, hW0, _, hW_ae, _, hW_en⟩ :=
    exists_continuous_mollified_pde_rep hT hρ hε0 hε1 hv₀ hv_meas ⟨C, hv_bd⟩
      hA_meas hA_mem hA_int hv_weak
  refine ⟨W, hW_cont, hW0, hW_ae, fun t ht ↦ ?_⟩
  rw [hW_en t ht]
  refine integral_congr_ae ?_
  have hsub := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) hv_bd
  filter_upwards [hsub] with s ⟨hs_df, _⟩
  exact integral_inner_periodicMollify_outerVec3_eq_commutator hρ hε0 hε1 hs_df

end Papers.arxiv_2307_04410

end
