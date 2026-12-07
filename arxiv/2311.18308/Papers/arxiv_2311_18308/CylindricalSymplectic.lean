module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Papers.arxiv_2311_18308.AnnulusDirichletSpectrum
public import Papers.arxiv_2311_18308.CylindricalHeat2R
public import Papers.arxiv_2311_18308.DiscBesselSpectrum
public import Papers.arxiv_2311_18308.RadialSymplectic

import PaperLib.Analysis.PDE.LinearizedConvection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Cylindrical Symplectic Beltrami Flows and Classes $\mathbb{Y}$, $\mathbb{Z}$

Formalization of the $x_3$-dependent cylindrical symplectic reduction and the cylindrical disc and
annulus eigenmode solution classes $\mathbb{Y}_E$, $\mathbb{Y}_{NS}$, $\mathbb{Z}_E$, and
$\mathbb{Z}_{NS}$ from Section 3 of Yongqian Han, *Symplectic Representation and Turbulent Global
Solutions of Incompressible Navier-Stokes Equations in $\mathbb{R}^3$* (`arXiv:2311.18308v2`),
under standard Lean axioms, complementing `RadialSymplectic` (`symplecticBeltramiField`,
`symplecticBeltramiFlow`), `CylindricalHeat2R` ($\mathbb{X}_E^{2R}$, $\mathbb{X}_{NS}^{2R}$),
`DiscBesselSpectrum`, `AnnulusSturmLiouvilleSpectrum`, and `AnnulusDirichletSpectrum`.

## Main declarations

* Cylindrical split Laplacian: `cylProfileLift`, `laplacian_cylProfileLift` (combining with
  `symplecticBeltramiField`, `symplecticBeltramiFlow`,
  `isSteadyEulerFlowOn_symplecticBeltramiField`, and
  `isClassicalNavierStokesOn_symplecticBeltramiFlow` from `RadialSymplectic` along `cylAxis a`).
* Disc cylinder modes and classes $\mathbb{Y}_E$, $\mathbb{Y}_{NS}$:
  `cylinderOverDisc`, `IsRadialDiscDirichletMode`, `exists_groundState_radialDiscDirichletMode`,
  `discCylMode`, `laplacian_discCylMode`, `discEulerModeSin`, `discEulerModeCos`,
  `discEulerSubspace`, `discNSModeSin`, `discNSModeCos`, `discNSSubspace`,
  `mem_discEulerSubspace_iff`, `mem_discNSSubspace_iff`, `discEulerClass`, `discNSClass`,
  `isSteadyEulerFlowOn_of_mem_discEulerClass`, `isClassicalNavierStokesOn_of_mem_discNSClass`,
  `exists_nontrivial_mem_discEulerClass`.
* Annulus cylinder modes and classes $\mathbb{Z}_E$, $\mathbb{Z}_{NS}$:
  `cylinderOverAnnulus`, `IsAnnulusSLMode`, `exists_dirichlet_annulusSLMode`,
  `exists_eventually_pos_annulusSLMode_separated`, `exists_eventually_pos_annulusSLMode_coupled`,
  `annulusCylMode`, `laplacian_annulusCylMode`, `annulusEulerModeSin`, `annulusEulerModeCos`,
  `annulusEulerSubspace`, `annulusNSModeSin`, `annulusNSModeCos`, `annulusNSSubspace`,
  `mem_annulusEulerSubspace_iff`, `mem_annulusNSSubspace_iff`, `annulusEulerClass`,
  `annulusNSClass`, `isSteadyEulerFlowOn_of_mem_annulusEulerClass`,
  `isClassicalNavierStokesOn_of_mem_annulusNSClass`, `exists_nontrivial_mem_annulusEulerClass`.

## Source correspondence

* Section 3 (`main.tex`, `arXiv:2311.18308v2`, lines 362–528):
  * Equations (3.3)–(3.7) and cylindrical Laplacian $\Delta = \partial_r^2 + \frac{1}{r}\partial_r
    + \partial_3^2$: `cylProfileLift`, `laplacian_cylProfileLift` (instantiating
    `RadialSymplectic.isSteadyEulerFlowOn_symplecticBeltramiField` and
    `RadialSymplectic.isClassicalNavierStokesOn_symplecticBeltramiFlow` at $A = (0, 0, a)$).
  * Equations (3.10)–(3.12), disc cylinder classes $\mathbb{Y}_E$ and $\mathbb{Y}_{NS}$:
    `IsRadialDiscDirichletMode`, `discCylMode`, `laplacian_discCylMode`, `discEulerSubspace`,
    `discNSSubspace`, `discEulerClass`, `discNSClass`, `isSteadyEulerFlowOn_of_mem_discEulerClass`,
    `isClassicalNavierStokesOn_of_mem_discNSClass`, `exists_nontrivial_mem_discEulerClass`.
  * Equations (3.16)–(3.18), annulus cylinder classes $\mathbb{Z}_E$ and $\mathbb{Z}_{NS}$:
    `IsAnnulusSLMode`, `annulusCylMode`, `laplacian_annulusCylMode`, `annulusEulerSubspace`,
    `annulusNSSubspace`, `annulusEulerClass`, `annulusNSClass`,
    `isSteadyEulerFlowOn_of_mem_annulusEulerClass`,
    `isClassicalNavierStokesOn_of_mem_annulusNSClass`, `exists_nontrivial_mem_annulusEulerClass`.

## Formalization Notes

None (positivity of annular Sturm–Liouville frequencies $\zeta_j$ for general boundary conditions
is documented in `AnnulusDirichletSpectrum` and `README.md#formalization-notes` §3b; here
`IsAnnulusSLMode` includes `0 ≤ ζ`, inhabited unconditionally for Dirichlet boundary conditions and
for all sufficiently high modes under arbitrary separated or coupled boundary conditions).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_18308

open ContinuousLinearMap EuclideanSpace Filter InnerProductSpace Laplacian MeasureTheory Metric
  PaperLib.Analysis.PDE Set TauCeti TauCeti.PDE TopologicalSpace
open IncompressibleNavierStokes (Vec3)
open scoped ContDiff Gradient Matrix Real RealInnerProductSpace Topology

private lemma vec2_ext' {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma vec3_ext' {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

/-! ### 1. Cylindrical Split-Laplacian and Planar-Fourier Separation -/

private def cylSplitCLM : Vec3 →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])).prod
    (EuclideanSpace.proj 2)

private lemma cylSplitCLM_apply (z : Vec3) : cylSplitCLM z = (planarProj z, z 2) :=
  Prod.ext (vec2_ext' (by simp [cylSplitCLM]) (by simp [cylSplitCLM])) rfl

private lemma partialDeriv_cylPair_fin2 (i : Fin 2) {K : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {z : Vec3} (hK : DifferentiableAt ℝ K (planarProj z, z 2)) :
    partialDeriv (Fin.castSucc i) (fun w : Vec3 ↦ K (planarProj w, w 2)) z =
      partialDeriv i (fun y ↦ K (y, z 2)) (planarProj z) := by
  have hK' : DifferentiableAt ℝ K (cylSplitCLM z) := cylSplitCLM_apply z ▸ hK
  have hfd3 : HasFDerivAt (K ∘ cylSplitCLM) ((fderiv ℝ K (cylSplitCLM z)).comp cylSplitCLM) z :=
    hK'.hasFDerivAt.comp z cylSplitCLM.hasFDerivAt
  have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y, z 2))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) (planarProj z) := by
    simpa using (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.add_const
      ((0 : EuclideanSpace ℝ (Fin 2)), z 2)
  have hfd2 := hK.hasFDerivAt.comp (planarProj z) hinl
  rw [show (fun w : Vec3 ↦ K (planarProj w, w 2)) = K ∘ cylSplitCLM from
      funext fun w ↦ by simp [cylSplitCLM_apply],
    show (fun y ↦ K (y, z 2)) = K ∘ fun y ↦ (y, z 2) from rfl,
    partialDeriv_apply, partialDeriv_apply, hfd3.fderiv, hfd2.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cylSplitCLM_apply]
  refine congrArg (fderiv ℝ K (planarProj z, z 2)) (Prod.ext ?_ ?_)
  · fin_cases i <;> exact vec2_ext' (by simp [cylSplitCLM_apply]) (by simp [cylSplitCLM_apply])
  · fin_cases i <;> simp [cylSplitCLM_apply]

private lemma partialDeriv_cylPair_two {K : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {z : Vec3}
    (hK : DifferentiableAt ℝ K (planarProj z, z 2)) :
    partialDeriv 2 (fun w : Vec3 ↦ K (planarProj w, w 2)) z =
      deriv (fun s ↦ K (planarProj z, s)) (z 2) := by
  have hK' : DifferentiableAt ℝ K (cylSplitCLM z) := cylSplitCLM_apply z ▸ hK
  have hfd3 : HasFDerivAt (K ∘ cylSplitCLM) ((fderiv ℝ K (cylSplitCLM z)).comp cylSplitCLM) z :=
    hK'.hasFDerivAt.comp z cylSplitCLM.hasFDerivAt
  have hinr : HasDerivAt (fun s : ℝ ↦ (planarProj z, s)) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
      (z 2) := by
    simpa using ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.hasDerivAt
      (x := z 2)).const_add (planarProj z, (0 : ℝ))
  have hd1 := hK.hasFDerivAt.comp_hasDerivAt (z 2) hinr
  rw [show (fun w : Vec3 ↦ K (planarProj w, w 2)) = K ∘ cylSplitCLM from
      funext fun w ↦ by simp [cylSplitCLM_apply],
    show (fun s ↦ K (planarProj z, s)) = K ∘ fun s ↦ (planarProj z, s) from rfl,
    partialDeriv_apply, hfd3.fderiv, ContinuousLinearMap.comp_apply, cylSplitCLM_apply, hd1.deriv]
  exact congrArg (fderiv ℝ K (planarProj z, z 2)) (Prod.ext
    (vec2_ext' (by simp [cylSplitCLM_apply]) (by simp [cylSplitCLM_apply]))
    (by simp [cylSplitCLM_apply]))

private lemma laplacian_cylPair {H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {x : Vec3}
    (hH : ContDiffAt ℝ 2 H (planarProj x, x 2)) :
    Δ (fun z : Vec3 ↦ H (planarProj z, z 2)) x =
      Δ (fun y ↦ H (y, x 2)) (planarProj x) + deriv (deriv fun s ↦ H (planarProj x, s)) (x 2) := by
  let G : Vec3 → ℝ := fun z ↦ H (planarProj z, z 2)
  have hG_eq : G = H ∘ cylSplitCLM := funext fun w ↦ by simp [G, cylSplitCLM_apply]
  have hG : ContDiffAt ℝ 2 G x :=
    hG_eq ▸ (cylSplitCLM_apply x ▸ hH).comp x cylSplitCLM.contDiff.contDiffAt
  have hinl_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y, x 2)) (planarProj x) :=
    contDiffAt_id.prodMk contDiffAt_const
  have hHy : ContDiffAt ℝ 2 (fun y ↦ H (y, x 2)) (planarProj x) := hH.comp (planarProj x) hinl_cd
  let K : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun i p ↦ fderiv ℝ H p (EuclideanSpace.single i 1, 0)
  let K₂ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ fderiv ℝ H p (0, 1)
  have hK_diff : ∀ i : Fin 2, DifferentiableAt ℝ (K i) (planarProj x, x 2) := fun i ↦
    ((hH.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hK₂_diff : DifferentiableAt ℝ K₂ (planarProj x, x 2) :=
    ((hH.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hevH : ∀ᶠ p in 𝓝 (planarProj x, x 2), DifferentiableAt ℝ H p :=
    (hH.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have hev3 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ H (planarProj z, z 2) :=
    (show ContinuousAt (fun z : Vec3 ↦ (planarProj z, z 2)) x by
      simpa only [← cylSplitCLM_apply] using cylSplitCLM.continuous.continuousAt).eventually hevH
  have hev2 : ∀ᶠ y in 𝓝 (planarProj x), DifferentiableAt ℝ H (y, x 2) :=
    hinl_cd.continuousAt.eventually hevH
  have hev1 : ∀ᶠ s in 𝓝 (x 2), DifferentiableAt ℝ H (planarProj x, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hevH
  have hfd_slice : ∀ {y : EuclideanSpace ℝ (Fin 2)} {s : ℝ}, DifferentiableAt ℝ H (y, s) →
      ∀ i : Fin 2, partialDeriv i (fun y' ↦ H (y', s)) y = K i (y, s) := fun {y} {s} h i ↦ by
    have hinl : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (y', s))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) y := by
      simpa using (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.add_const
        ((0 : EuclideanSpace ℝ (Fin 2)), s)
    rw [show (fun y' ↦ H (y', s)) = H ∘ fun y' ↦ (y', s) from rfl, partialDeriv_apply,
      (h.hasFDerivAt.comp y hinl).fderiv, ContinuousLinearMap.comp_apply]; rfl
  have hp_G : ∀ i : Fin 2,
      partialDeriv (Fin.castSucc i) G =ᶠ[𝓝 x] fun z ↦ K i (planarProj z, z 2) :=
    fun i ↦ hev3.mono fun z hz ↦ (partialDeriv_cylPair_fin2 i hz).trans (hfd_slice hz i)
  have hp_y : ∀ i : Fin 2,
      partialDeriv i (fun y ↦ H (y, x 2)) =ᶠ[𝓝 (planarProj x)] fun y ↦ K i (y, x 2) :=
    fun i ↦ hev2.mono fun _ hy ↦ hfd_slice hy i
  have hp2_slice : ∀ {y : EuclideanSpace ℝ (Fin 2)} {s : ℝ}, DifferentiableAt ℝ H (y, s) →
      deriv (fun s' ↦ H (y, s')) s = K₂ (y, s) := fun {y} {s} h ↦ by
    have hinr : HasDerivAt (fun s' : ℝ ↦ (y, s')) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) s := by
      simpa using ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.hasDerivAt
        (x := s)).const_add (y, (0 : ℝ))
    rw [show (fun s' ↦ H (y, s')) = H ∘ fun s' ↦ (y, s') from rfl,
      (h.hasFDerivAt.comp_hasDerivAt s hinr).deriv]
  have hp2_G : partialDeriv 2 G =ᶠ[𝓝 x] fun z ↦ K₂ (planarProj z, z 2) :=
    hev3.mono fun z hz ↦ (partialDeriv_cylPair_two hz).trans (hp2_slice hz)
  have hp2_s : (deriv fun s ↦ H (planarProj x, s)) =ᶠ[𝓝 (x 2)] fun s ↦ K₂ (planarProj x, s) :=
    hev1.mono fun _ hs ↦ hp2_slice hs
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hG,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hHy, Fin.sum_univ_three, Fin.sum_univ_two,
    show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl,
    show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl,
    partialDeriv_congr_nhds _ (hp_G 0), partialDeriv_cylPair_fin2 0 (hK_diff 0),
    ← partialDeriv_congr_nhds 0 (hp_y 0),
    partialDeriv_congr_nhds _ (hp_G 1), partialDeriv_cylPair_fin2 1 (hK_diff 1),
    ← partialDeriv_congr_nhds 1 (hp_y 1),
    partialDeriv_congr_nhds 2 hp2_G, partialDeriv_cylPair_two hK₂_diff, ← hp2_s.deriv_eq]

/-- Cylindrical scalar lift `x ↦ Ψ(‖planarProj x‖, x₃)` of an axisymmetric profile `Ψ(r, x₃)`. -/
def cylProfileLift (Ψ : ℝ × ℝ → ℝ) (x : Vec3) : ℝ := Ψ (‖planarProj x‖, x 2)

/-- Unapplied definitional unfolding of `cylProfileLift`. -/
theorem cylProfileLift_def (Ψ : ℝ × ℝ → ℝ) :
    cylProfileLift Ψ = fun x : Vec3 ↦ Ψ (‖planarProj x‖, x 2) := by rfl

/-- Pointwise evaluation of `cylProfileLift`. -/
@[simp, grind =]
theorem cylProfileLift_apply (Ψ : ℝ × ℝ → ℝ) (x : Vec3) :
    cylProfileLift Ψ x = Ψ (‖planarProj x‖, x 2) := by rfl

/-- Axisymmetric cylindrical Laplacian identity `Δ(Ψ(r, x₃)) = ∂_r² Ψ + r⁻¹ ∂_r Ψ + ∂_3² Ψ` away
from the vertical axis `planarProj x = 0`. -/
theorem laplacian_cylProfileLift {Ψ : ℝ × ℝ → ℝ} {x : Vec3} (hx : planarProj x ≠ 0)
    (hΨ : ContDiffAt ℝ 2 Ψ (‖planarProj x‖, x 2)) :
    Δ (cylProfileLift Ψ) x =
      deriv (deriv fun r ↦ Ψ (r, x 2)) ‖planarProj x‖ +
        (1 / ‖planarProj x‖) * deriv (fun r ↦ Ψ (r, x 2)) ‖planarProj x‖ +
        deriv (deriv fun s ↦ Ψ (‖planarProj x‖, s)) (x 2) := by
  let H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ Ψ (‖p.1‖, p.2)
  have hnorm_cd : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖p.1‖)
      (planarProj x, x 2) :=
    ((contDiffAt_norm_of_ne_zero hx).of_le (by simp)).comp (planarProj x, x 2) contDiffAt_fst
  have hH : ContDiffAt ℝ 2 H (planarProj x, x 2) :=
    hΨ.comp (planarProj x, x 2) (hnorm_cd.prodMk contDiffAt_snd)
  have hsplit := laplacian_cylPair hH
  let f : ℝ → ℝ := fun r ↦ Ψ (r, x 2)
  have hf : ContDiffAt ℝ 2 f ‖planarProj x‖ :=
    hΨ.comp ‖planarProj x‖ (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  let δ := min (ε / 2) (‖planarProj x‖ / 2)
  have hδpos : 0 < δ := lt_min (half_pos hεpos) (half_pos (norm_pos_iff.mpr hx))
  let R₁ := ‖planarProj x‖ - δ
  let R₂ := ‖planarProj x‖ + δ
  have hR₁ : 0 < R₁ := by have := min_le_right (ε / 2) (‖planarProj x‖ / 2); dsimp [R₁, δ]; linarith
  have hf_on : ContDiffOn ℝ 2 f (Set.Ioo R₁ R₂) := fun r hr ↦ by
    have := min_le_left (ε / 2) (‖planarProj x‖ / 2)
    exact (hε (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩))
      |>.contDiffWithinAt
  have hx_mem : planarProj x ∈ annulusSet R₁ R₂ :=
    ⟨by dsimp [R₁]; linarith, by dsimp [R₂]; linarith⟩
  rw [cylProfileLift_def]
  change Δ (fun z : Vec3 ↦ H (planarProj z, z 2)) x = _
  rw [hsplit]; dsimp only [H]
  rw [(laplacian_radial2D hR₁ hf_on hx_mem).1, one_div]

private def planarFourierMode (W : EuclideanSpace ℝ (Fin 2) → ℝ) (η α β : ℝ) (x : Vec3) : ℝ :=
  α * W (planarProj x) * Real.sin (η * x 2) + β * W (planarProj x) * Real.cos (η * x 2)

private lemma contDiffOn_planarFourierMode {k : WithTop ℕ∞} {U : Set (EuclideanSpace ℝ (Fin 2))}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hW : ContDiffOn ℝ k W U) (η α β : ℝ) :
    ContDiffOn ℝ k (planarFourierMode W η α β) (cylLift U) := by
  have hWp : ContDiffOn ℝ k (fun x : Vec3 ↦ W (planarProj x)) (cylLift U) :=
    hW.comp contDiff_planarProj.contDiffOn fun _ hx ↦ mem_cylLift.mp hx
  have hlin : ContDiff ℝ k (fun x : Vec3 ↦ η * x 2) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact ((contDiffOn_const.mul hWp).mul (Real.contDiff_sin.comp hlin).contDiffOn).add
    ((contDiffOn_const.mul hWp).mul (Real.contDiff_cos.comp hlin).contDiffOn)

private lemma laplacian_planarFourierMode {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} {κ : ℝ} (hW : ContDiffOn ℝ 2 W U)
    (heig : ∀ y ∈ U, -Δ W y = κ * W y) (η α β : ℝ) {x : Vec3} (hx : x ∈ cylLift U) :
    -Δ (planarFourierMode W η α β) x = (κ + η ^ 2) * planarFourierMode W η α β x := by
  have hxp : planarProj x ∈ U := mem_cylLift.mp hx
  have hWat : ContDiffAt ℝ 2 W (planarProj x) := hW.contDiffAt (hU.mem_nhds hxp)
  let trig : ℝ → ℝ := fun s ↦ α * Real.sin (η * s) + β * Real.cos (η * s)
  have htrig_cd : ContDiff ℝ ∞ trig :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  let H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ trig p.2 * W p.1
  have hH_cd : ContDiffAt ℝ 2 H (planarProj x, x 2) :=
    ((htrig_cd.of_le (by simp)).contDiffAt.comp (planarProj x, x 2) contDiffAt_snd).mul
      (hWat.comp (planarProj x, x 2) contDiffAt_fst)
  have hmode_eq : planarFourierMode W η α β = fun z : Vec3 ↦ H (planarProj z, z 2) := by
    ext z; dsimp [planarFourierMode, H, trig]; ring
  have hd1 : ∀ s : ℝ,
      HasDerivAt trig (α * (Real.cos (η * s) * η) + β * (-Real.sin (η * s) * η)) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ η * t) η s := by
      simpa using (hasDerivAt_id' s).const_mul η
    exact ((hlin.sin).const_mul α).fun_add ((hlin.cos).const_mul β)
  have hd2 : HasDerivAt (deriv trig)
      (α * ((-Real.sin (η * x 2) * η) * η) + β * (-(Real.cos (η * x 2) * η) * η)) (x 2) := by
    rw [show deriv trig = fun s ↦ α * (Real.cos (η * s) * η) + β * (-Real.sin (η * s) * η) from
      funext fun s ↦ (hd1 s).deriv]
    have hlin : HasDerivAt (fun t : ℝ ↦ η * t) η (x 2) := by
      simpa using (hasDerivAt_id' (x 2)).const_mul η
    exact (((hlin.cos).mul_const η).const_mul α).fun_add
      ((((hlin.sin).neg).mul_const η).const_mul β)
  have htrig_d2 : deriv (deriv fun s ↦ trig s * W (planarProj x)) (x 2) =
      -η ^ 2 * (trig (x 2) * W (planarProj x)) := by
    have h1 : ∀ s, HasDerivAt (fun t ↦ trig t * W (planarProj x))
        (deriv trig s * W (planarProj x)) s := fun s ↦
      ((hd1 s).deriv ▸ hd1 s).mul_const (W (planarProj x))
    rw [show (deriv fun t ↦ trig t * W (planarProj x)) =
        fun s ↦ deriv trig s * W (planarProj x) from funext fun s ↦ (h1 s).deriv,
      (hd2.mul_const (W (planarProj x))).deriv]
    dsimp [trig]; ring
  have hΔy : Δ (fun y ↦ trig (x 2) * W y) (planarProj x) =
      -κ * (trig (x 2) * W (planarProj x)) := by
    rw [show (fun y ↦ trig (x 2) * W y) = trig (x 2) • W from rfl,
      laplacian_smul (trig (x 2)) hWat, smul_eq_mul,
      show Δ W (planarProj x) = -(κ * W (planarProj x)) by linarith [heig (planarProj x) hxp]]
    ring
  rw [hmode_eq, laplacian_cylPair hH_cd]; dsimp only [H]; rw [hΔy, htrig_d2]; ring

/-! ### 2. Open-Domain Congruence and Linearity for Symplectic Beltrami Flows -/

private lemma isSteadyEulerFlowOn_congr_of_isOpen {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {u' u : Vec3 → Vec3} {P' P : Vec3 → ℝ} (heuler : IsSteadyEulerFlowOn Ω u' P')
    (hu : EqOn u u' Ω) (hP : EqOn P P' Ω) :
    IsSteadyEulerFlowOn Ω u P := by
  refine ⟨heuler.differentiableOn_vel.congr hu, heuler.differentiableOn_pressure.congr hP,
    ⟨heuler.differentiableOn_vel.congr hu, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hev : u =ᶠ[𝓝 x] u' := Filter.eventually_of_mem (hΩ.mem_nhds hx) hu
    have hdu' : DifferentiableAt ℝ u' x :=
      heuler.differentiableOn_vel.differentiableAt (hΩ.mem_nhds hx)
    have hdu : DifferentiableAt ℝ u x := hev.symm.differentiableAt_iff.mp hdu'
    rw [← spatialDiv_eq_pointwiseDiv hdu,
      show spatialDiv u x = spatialDiv u' x from Finset.sum_congr rfl fun i _ ↦
        partialDeriv_congr_nhds i (hev.mono fun y hy ↦ congrArg (· i) hy),
      spatialDiv_eq_pointwiseDiv hdu', heuler.isClassicalDivergenceFreeOn.2 x hx]
  · have hev : u =ᶠ[𝓝 x] u' := Filter.eventually_of_mem (hΩ.mem_nhds hx) hu
    have hevP : P =ᶠ[𝓝 x] P' := Filter.eventually_of_mem (hΩ.mem_nhds hx) hP
    rw [directionalConvection_apply, hev.fderiv_eq, hu hx, ← directionalConvection_apply,
      heuler.momentum hx]
    simp only [gradient, hevP.fderiv_eq]

private lemma isClassicalNavierStokesOn_congr_of_isOpen {Ω : Set Vec3} (hΩ : IsOpen Ω) {ν : ℝ}
    {u' u : ℝ × Vec3 → Vec3} {P' P : ℝ × Vec3 → ℝ}
    (hns : IsClassicalNavierStokesOn ν 0 Set.univ Ω u' P')
    (hu : ∀ t, EqOn (fun x ↦ u (t, x)) (fun x ↦ u' (t, x)) Ω)
    (hP : ∀ t, EqOn (fun x ↦ P (t, x)) (fun x ↦ P' (t, x)) Ω) :
    IsClassicalNavierStokesOn ν 0 Set.univ Ω u P := by
  intro t ht
  obtain ⟨hu2', hdiv', hP', hmom'⟩ := hns t ht
  refine ⟨hu2'.congr (hu t), ⟨hdiv'.1.congr (hu t), fun x hx ↦ ?_⟩, hP'.congr (hP t),
    fun x hx ↦ ?_⟩
  · have hev : (fun y ↦ u (t, y)) =ᶠ[𝓝 x] fun y ↦ u' (t, y) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) (hu t)
    have hdu' : DifferentiableAt ℝ (fun y ↦ u' (t, y)) x :=
      hdiv'.1.differentiableAt (hΩ.mem_nhds hx)
    have hdu : DifferentiableAt ℝ (fun y ↦ u (t, y)) x := hev.symm.differentiableAt_iff.mp hdu'
    rw [← spatialDiv_eq_pointwiseDiv hdu,
      show spatialDiv (fun y ↦ u (t, y)) x = spatialDiv (fun y ↦ u' (t, y)) x from
        Finset.sum_congr rfl fun i _ ↦
          partialDeriv_congr_nhds i (hev.mono fun y hy ↦ congrArg (· i) hy),
      spatialDiv_eq_pointwiseDiv hdu', hdiv'.2 x hx]
  · obtain ⟨hdt', heq'⟩ := hmom' x hx
    have hts : (fun s ↦ u (s, x)) = fun s ↦ u' (s, x) := funext fun s ↦ hu s hx
    have hev : (fun y ↦ u (t, y)) =ᶠ[𝓝 x] fun y ↦ u' (t, y) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) (hu t)
    have hev_fd : fderiv ℝ (fun y ↦ u (t, y)) =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ u' (t, y)) :=
      hev.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq
    have hevP : (fun y ↦ P (t, y)) =ᶠ[𝓝 x] fun y ↦ P' (t, y) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) (hP t)
    have hconv : directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x =
        directionalConvection (fun y ↦ u' (t, y)) (fun y ↦ u' (t, y)) x := by
      rw [directionalConvection_apply, directionalConvection_apply, hev.fderiv_eq]
      exact congrArg _ (hu t hx)
    have hlap : Δ (fun y ↦ u (t, y)) x = Δ (fun y ↦ u' (t, y)) x := by
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hev_fd.fderiv_eq]
    refine ⟨hts ▸ hdt', ?_⟩
    rw [hts, hconv, hlap,
      show ∇ (fun y ↦ P (t, y)) x = ∇ (fun y ↦ P' (t, y)) x by
        simp only [gradient, hevP.fderiv_eq], heq']

private lemma symplecticBeltramiField_linear_on {Ω : Set Vec3} (hΩ : IsOpen Ω) (A : Vec3)
    (lam α β : ℝ) {Ψ₁ Ψ₂ : Vec3 → ℝ} (hΨ₁ : ContDiffOn ℝ 2 Ψ₁ Ω) (hΨ₂ : ContDiffOn ℝ 2 Ψ₂ Ω) :
    EqOn (α • symplecticBeltramiField A lam Ψ₁ + β • symplecticBeltramiField A lam Ψ₂)
      (symplecticBeltramiField A lam (fun x ↦ α * Ψ₁ x + β * Ψ₂ x)) Ω := fun x hx ↦ by
  have h1 : ContDiffAt ℝ 2 Ψ₁ x := hΨ₁.contDiffAt (hΩ.mem_nhds hx)
  have h2 : ContDiffAt ℝ 2 Ψ₂ x := hΨ₂.contDiffAt (hΩ.mem_nhds hx)
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    symplecticBeltramiField_add_of_contDiffAt A lam (contDiffAt_const.mul h1)
      (contDiffAt_const.mul h2),
    symplecticBeltramiField_const_mul, symplecticBeltramiField_const_mul]

/-! ### 3. Disc Cylinder Modes and Solution Classes $\mathbb{Y}_E$, $\mathbb{Y}_{NS}$ -/

/-- Infinite open cylinder `D₀ × ℝ = {x ∈ ℝ³ | ‖planarProj x‖ < R₀}` over the disc `D₀`. -/
def cylinderOverDisc (R₀ : ℝ) : Set Vec3 := cylLift (discOpens R₀)

/-- Definitional unfolding of `cylinderOverDisc`. -/
theorem cylinderOverDisc_def (R₀ : ℝ) : cylinderOverDisc R₀ = cylLift (discOpens R₀) := by rfl

/-- Membership in `cylinderOverDisc R₀`. -/
@[simp, grind =]
theorem mem_cylinderOverDisc {R₀ : ℝ} {x : Vec3} :
    x ∈ cylinderOverDisc R₀ ↔ ‖planarProj x‖ < R₀ := by simp [cylinderOverDisc]

/-- Openness of `cylinderOverDisc R₀`. -/
theorem isOpen_cylinderOverDisc (R₀ : ℝ) : IsOpen (cylinderOverDisc R₀) :=
  isOpen_cylLift (discOpens R₀).isOpen

/-- Radial Dirichlet eigenmode `W ∈ H¹₀(D₀) ∩ C^∞(D₀)` on the 2D disc `D₀ = {r < R₀}` associated
with frequency `xi > 0`: `W` is nontrivial, smooth, weakly in `H¹₀(D₀)`, solves `-Δ W = xi² W` on
`D₀`, and is `O(2)`-invariant on `D₀`. -/
def IsRadialDiscDirichletMode (R₀ xi : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < xi ∧ ContDiffOn ℝ ∞ W (discOpens R₀) ∧ (∃ y ∈ discOpens R₀, W y ≠ 0) ∧
    (∃ u : W1p0 volume (discOpens R₀) 2,
      W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W ∧
      ∀ v : W1p0 volume (discOpens R₀) 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (discOpens R₀) 2)
          (v : W1p volume (discOpens R₀) 2) =
          xi ^ 2 * ⟪W1p.value (u : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) ∧
    (∀ y ∈ discOpens R₀, -Δ W y = xi ^ 2 * W y) ∧
    ∀ ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ y ∈ discOpens R₀, W (ρ y) = W y

/-- Equivalence characterization of `IsRadialDiscDirichletMode`. -/
@[grind =]
theorem isRadialDiscDirichletMode_iff {R₀ xi : ℝ} {W : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsRadialDiscDirichletMode R₀ xi W ↔
      0 < xi ∧ ContDiffOn ℝ ∞ W (discOpens R₀) ∧ (∃ y ∈ discOpens R₀, W y ≠ 0) ∧
        (∃ u : W1p0 volume (discOpens R₀) 2,
          W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W ∧
          ∀ v : W1p0 volume (discOpens R₀) 2,
            energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (discOpens R₀) 2)
              (v : W1p volume (discOpens R₀) 2) =
              xi ^ 2 * ⟪W1p.value (u : W1p volume (discOpens R₀) 2),
                W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) ∧
        (∀ y ∈ discOpens R₀, -Δ W y = xi ^ 2 * W y) ∧
        ∀ ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
          ∀ y ∈ discOpens R₀, W (ρ y) = W y := by rfl

/-- Existence of the nonvanishing radial Bessel ground state `W₀` on `discOpens R₀` at frequency
`xi₀ = j₀,₁ / R₀` for every `R₀ > 0`. -/
theorem exists_groundState_radialDiscDirichletMode {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ W : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsRadialDiscDirichletMode R₀ (Real.besselJZero 1 / R₀) W ∧
      ∀ y ∈ discOpens R₀, W y ≠ 0 := by
  obtain ⟨_b, xi, u, W, hxi0, _hj0, hxi_pos, _hmono, _htop, _hub, hweak, hW_cd, hW_ae,
      hW_pde, _hW_wkp, hrad, hW_ne, _heig⟩ :=
    exists_discDirichletSpectrum_groundState_radial hR₀
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ discOpens R₀ := by simp [hR₀]
  exact ⟨W 0, ⟨hxi0 ▸ hxi_pos, hW_cd 0, ⟨0, h0_mem, hW_ne 0 h0_mem⟩,
    ⟨u 0, hW_ae 0, fun v ↦ hxi0 ▸ hweak 0 v⟩,
    fun y hy ↦ hxi0 ▸ hW_pde 0 y hy, fun ρ _ hy ↦ hrad ρ hy⟩, hW_ne⟩

/-- Separated cylindrical disc potential
`Ψ(x) = α W(planarProj x) sin(η x₃) + β W(planarProj x) cos(η x₃)`. -/
def discCylMode (W : EuclideanSpace ℝ (Fin 2) → ℝ) (η α β : ℝ) (x : Vec3) : ℝ :=
  α * W (planarProj x) * Real.sin (η * x 2) + β * W (planarProj x) * Real.cos (η * x 2)

/-- Unapplied definitional unfolding of `discCylMode`. -/
theorem discCylMode_def (W : EuclideanSpace ℝ (Fin 2) → ℝ) (η α β : ℝ) :
    discCylMode W η α β = fun x : Vec3 ↦
      α * W (planarProj x) * Real.sin (η * x 2) + β * W (planarProj x) * Real.cos (η * x 2) := by
  rfl

/-- Pointwise evaluation of `discCylMode`. -/
@[simp, grind =]
theorem discCylMode_apply (W : EuclideanSpace ℝ (Fin 2) → ℝ) (η α β : ℝ) (x : Vec3) :
    discCylMode W η α β x =
      α * W (planarProj x) * Real.sin (η * x 2) + β * W (planarProj x) * Real.cos (η * x 2) := by
  rfl

/-- Smoothness of `discCylMode W η α β` on `cylinderOverDisc R₀`. -/
theorem contDiffOn_discCylMode {R₀ : ℝ} {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ContDiffOn ℝ ∞ W (discOpens R₀)) (η α β : ℝ) :
    ContDiffOn ℝ ∞ (discCylMode W η α β) (cylinderOverDisc R₀) :=
  contDiffOn_planarFourierMode hW η α β

/-- Helmholtz eigenvalue equation `-Δ(discCylMode W η α β) = (xi² + η²) discCylMode W η α β` on
`cylinderOverDisc R₀`. -/
theorem laplacian_discCylMode {R₀ xi : ℝ} {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ContDiffOn ℝ 2 W (discOpens R₀))
    (heig : ∀ y ∈ discOpens R₀, -Δ W y = xi ^ 2 * W y) (η α β : ℝ)
    {x : Vec3} (hx : x ∈ cylinderOverDisc R₀) :
    -Δ (discCylMode W η α β) x = (xi ^ 2 + η ^ 2) * discCylMode W η α β x :=
  laplacian_planarFourierMode (discOpens R₀).isOpen hW heig η α β hx

/-- Stationary Euler sine generator on the disc cylinder. -/
def discEulerModeSin (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) : Vec3 → Vec3 :=
  symplecticBeltramiField (cylAxis a) lam (fun x ↦ W (planarProj x) * Real.sin (η * x 2))

/-- Definitional unfolding of `discEulerModeSin`. -/
theorem discEulerModeSin_def (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) :
    discEulerModeSin a W lam η =
      symplecticBeltramiField (cylAxis a) lam
        (fun x ↦ W (planarProj x) * Real.sin (η * x 2)) := by rfl

/-- Pointwise evaluation of `discEulerModeSin`. -/
@[simp, grind =]
theorem discEulerModeSin_apply (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) (x : Vec3) :
    discEulerModeSin a W lam η x =
      symplecticBeltramiField (cylAxis a) lam
        (fun z ↦ W (planarProj z) * Real.sin (η * z 2)) x := by rfl

/-- Stationary Euler cosine generator on the disc cylinder. -/
def discEulerModeCos (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) : Vec3 → Vec3 :=
  symplecticBeltramiField (cylAxis a) lam (fun x ↦ W (planarProj x) * Real.cos (η * x 2))

/-- Definitional unfolding of `discEulerModeCos`. -/
theorem discEulerModeCos_def (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) :
    discEulerModeCos a W lam η =
      symplecticBeltramiField (cylAxis a) lam
        (fun x ↦ W (planarProj x) * Real.cos (η * x 2)) := by rfl

/-- Pointwise evaluation of `discEulerModeCos`. -/
@[simp, grind =]
theorem discEulerModeCos_apply (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) (x : Vec3) :
    discEulerModeCos a W lam η x =
      symplecticBeltramiField (cylAxis a) lam
        (fun z ↦ W (planarProj z) * Real.cos (η * z 2)) x := by rfl

/-- Linear subspace `Y^e_{jη}` of stationary Euler flows on the disc cylinder spanned by the sine
and cosine symplectic Beltrami modes. -/
def discEulerSubspace (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) :
    Submodule ℝ (Vec3 → Vec3) :=
  Submodule.span ℝ {discEulerModeSin a W lam η, discEulerModeCos a W lam η}

/-- Definitional unfolding of `discEulerSubspace`. -/
theorem discEulerSubspace_def (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) :
    discEulerSubspace a W lam η =
      Submodule.span ℝ {discEulerModeSin a W lam η, discEulerModeCos a W lam η} := by rfl

/-- Explicit two-parameter expansion of elements of `discEulerSubspace`. -/
theorem mem_discEulerSubspace_iff {a : ℝ} {W : EuclideanSpace ℝ (Fin 2) → ℝ} {lam η : ℝ}
    {u : Vec3 → Vec3} :
    u ∈ discEulerSubspace a W lam η ↔
      ∃ α β : ℝ, u = α • discEulerModeSin a W lam η + β • discEulerModeCos a W lam η := by
  rw [discEulerSubspace_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩, fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩⟩

/-- Time-dependent Navier–Stokes sine generator `u^s_{jη}` on the disc cylinder. -/
def discNSModeSin (ν a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) : ℝ × Vec3 → Vec3 :=
  symplecticBeltramiFlow ν lam (cylAxis a) (fun x ↦ W (planarProj x) * Real.sin (η * x 2))

/-- Definitional unfolding of `discNSModeSin`. -/
theorem discNSModeSin_def (ν a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) :
    discNSModeSin ν a W lam η =
      symplecticBeltramiFlow ν lam (cylAxis a)
        (fun x ↦ W (planarProj x) * Real.sin (η * x 2)) := by rfl

/-- Pointwise evaluation of `discNSModeSin`. -/
@[simp, grind =]
theorem discNSModeSin_apply (ν a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ)
    (p : ℝ × Vec3) :
    discNSModeSin ν a W lam η p =
      Real.exp (-ν * lam ^ 2 * p.1) • discEulerModeSin a W lam η p.2 := by
  rw [discNSModeSin_def, symplecticBeltramiFlow_apply, discEulerModeSin_def]

/-- Time-dependent Navier–Stokes cosine generator `u^c_{jη}` on the disc cylinder. -/
def discNSModeCos (ν a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) : ℝ × Vec3 → Vec3 :=
  symplecticBeltramiFlow ν lam (cylAxis a) (fun x ↦ W (planarProj x) * Real.cos (η * x 2))

/-- Definitional unfolding of `discNSModeCos`. -/
theorem discNSModeCos_def (ν a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) :
    discNSModeCos ν a W lam η =
      symplecticBeltramiFlow ν lam (cylAxis a)
        (fun x ↦ W (planarProj x) * Real.cos (η * x 2)) := by rfl

/-- Pointwise evaluation of `discNSModeCos`. -/
@[simp, grind =]
theorem discNSModeCos_apply (ν a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ)
    (p : ℝ × Vec3) :
    discNSModeCos ν a W lam η p =
      Real.exp (-ν * lam ^ 2 * p.1) • discEulerModeCos a W lam η p.2 := by
  rw [discNSModeCos_def, symplecticBeltramiFlow_apply, discEulerModeCos_def]

/-- Linear subspace `Y^{ns}_{jη}` of Navier–Stokes flows on the disc cylinder spanned by
`u^s_{jη}` and `u^c_{jη}`. -/
def discNSSubspace (ν a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) :
    Submodule ℝ (ℝ × Vec3 → Vec3) :=
  Submodule.span ℝ {discNSModeSin ν a W lam η, discNSModeCos ν a W lam η}

/-- Definitional unfolding of `discNSSubspace`. -/
theorem discNSSubspace_def (ν a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η : ℝ) :
    discNSSubspace ν a W lam η =
      Submodule.span ℝ {discNSModeSin ν a W lam η, discNSModeCos ν a W lam η} := by rfl

/-- Every flow in `discNSSubspace ν a W lam η` has the exact exponential decay form
`(t, x) ↦ e^{-ν λ² t} • u₀(x)` for a stationary flow `u₀ ∈ discEulerSubspace a W lam η`. -/
theorem mem_discNSSubspace_iff {ν a : ℝ} {W : EuclideanSpace ℝ (Fin 2) → ℝ} {lam η : ℝ}
    {u : ℝ × Vec3 → Vec3} :
    u ∈ discNSSubspace ν a W lam η ↔
      ∃ u₀ ∈ discEulerSubspace a W lam η,
        u = fun p ↦ Real.exp (-ν * lam ^ 2 * p.1) • u₀ p.2 := by
  rw [discNSSubspace_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨α, β, rfl⟩
    refine ⟨α • discEulerModeSin a W lam η + β • discEulerModeCos a W lam η,
      mem_discEulerSubspace_iff.mpr ⟨α, β, rfl⟩, ?_⟩
    ext p i; simp; ring
  · rintro ⟨u₀, hu₀, rfl⟩
    obtain ⟨α, β, rfl⟩ := mem_discEulerSubspace_iff.mp hu₀
    refine ⟨α, β, ?_⟩; ext p i; simp; ring

/-- Solution class `𝕐_E` of stationary Euler flows on `cylinderOverDisc R₀`. -/
def discEulerClass (a R₀ : ℝ) : Set (Vec3 → Vec3) :=
  {u | ∃ (xi η lam : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ),
    IsRadialDiscDirichletMode R₀ xi W ∧ lam ^ 2 = xi ^ 2 + η ^ 2 ∧
    u ∈ discEulerSubspace a W lam η}

/-- Definitional unfolding of `discEulerClass`. -/
theorem discEulerClass_def (a R₀ : ℝ) :
    discEulerClass a R₀ = {u | ∃ (xi η lam : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsRadialDiscDirichletMode R₀ xi W ∧ lam ^ 2 = xi ^ 2 + η ^ 2 ∧
      u ∈ discEulerSubspace a W lam η} := by rfl

/-- Membership in `discEulerClass`. -/
@[simp, grind =]
theorem mem_discEulerClass {a R₀ : ℝ} {u : Vec3 → Vec3} :
    u ∈ discEulerClass a R₀ ↔ ∃ (xi η lam : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsRadialDiscDirichletMode R₀ xi W ∧ lam ^ 2 = xi ^ 2 + η ^ 2 ∧
      u ∈ discEulerSubspace a W lam η := by rfl

/-- Solution class `𝕐_NS` of time-dependent Navier–Stokes flows on `ℝ × cylinderOverDisc R₀`. -/
def discNSClass (ν a R₀ : ℝ) : Set (ℝ × Vec3 → Vec3) :=
  {u | ∃ (xi η lam : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ),
    IsRadialDiscDirichletMode R₀ xi W ∧ lam ^ 2 = xi ^ 2 + η ^ 2 ∧
    u ∈ discNSSubspace ν a W lam η}

/-- Definitional unfolding of `discNSClass`. -/
theorem discNSClass_def (ν a R₀ : ℝ) :
    discNSClass ν a R₀ = {u | ∃ (xi η lam : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsRadialDiscDirichletMode R₀ xi W ∧ lam ^ 2 = xi ^ 2 + η ^ 2 ∧
      u ∈ discNSSubspace ν a W lam η} := by rfl

/-- Membership in `discNSClass`. -/
@[simp, grind =]
theorem mem_discNSClass {ν a R₀ : ℝ} {u : ℝ × Vec3 → Vec3} :
    u ∈ discNSClass ν a R₀ ↔ ∃ (xi η lam : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsRadialDiscDirichletMode R₀ xi W ∧ lam ^ 2 = xi ^ 2 + η ^ 2 ∧
      u ∈ discNSSubspace ν a W lam η := by rfl

/-- Every vector field in `discEulerSubspace a W lam η` solves the classical steady Euler
equations on `cylinderOverDisc R₀`. -/
theorem isSteadyEulerFlowOn_of_mem_discEulerSubspace {a R₀ xi η lam : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hW : ContDiffOn ℝ ∞ W (discOpens R₀))
    (heig : ∀ y ∈ discOpens R₀, -Δ W y = xi ^ 2 * W y) (hlam : lam ^ 2 = xi ^ 2 + η ^ 2)
    {u : Vec3 → Vec3} (hu : u ∈ discEulerSubspace a W lam η) :
    ∃ P : Vec3 → ℝ, IsSteadyEulerFlowOn (cylinderOverDisc R₀) u P := by
  obtain ⟨α, β, rfl⟩ := mem_discEulerSubspace_iff.mp hu
  have hsin_cd : ContDiffOn ℝ 2 (fun x : Vec3 ↦ W (planarProj x) * Real.sin (η * x 2))
      (cylinderOverDisc R₀) := by
    simpa [discCylMode_def] using (contDiffOn_discCylMode hW η 1 0).of_le (by simp)
  have hcos_cd : ContDiffOn ℝ 2 (fun x : Vec3 ↦ W (planarProj x) * Real.cos (η * x 2))
      (cylinderOverDisc R₀) := by
    simpa [discCylMode_def] using (contDiffOn_discCylMode hW η 0 1).of_le (by simp)
  have heq : EqOn (α • discEulerModeSin a W lam η + β • discEulerModeCos a W lam η)
      (symplecticBeltramiField (cylAxis a) lam (discCylMode W η α β)) (cylinderOverDisc R₀) :=
    (symplecticBeltramiField_linear_on (isOpen_cylinderOverDisc R₀) (cylAxis a) lam α β hsin_cd
      hcos_cd).trans fun _ _ ↦ by
        rw [show (fun z : Vec3 ↦ α * (W (planarProj z) * Real.sin (η * z 2)) +
            β * (W (planarProj z) * Real.cos (η * z 2))) = discCylMode W η α β from
          funext fun z ↦ by dsimp [discCylMode]; ring]
  have heuler := isSteadyEulerFlowOn_symplecticBeltramiField (isOpen_cylinderOverDisc R₀)
    (cylAxis a) lam ((contDiffOn_discCylMode hW η α β).of_le (by simp)) fun z hz ↦
      hlam ▸ laplacian_discCylMode (hW.of_le (by simp)) heig η α β hz
  exact ⟨symplecticBeltramiPressure
      (symplecticBeltramiField (cylAxis a) lam (discCylMode W η α β)),
    isSteadyEulerFlowOn_congr_of_isOpen (isOpen_cylinderOverDisc R₀) heuler heq (fun _ _ ↦ rfl)⟩

/-- Every velocity field `u ∈ discEulerClass a R₀` (`𝕐_E`) is a classical steady incompressible
Euler solution on `cylinderOverDisc R₀`. -/
theorem isSteadyEulerFlowOn_of_mem_discEulerClass {a R₀ : ℝ} {u : Vec3 → Vec3}
    (hu : u ∈ discEulerClass a R₀) :
    ∃ P : Vec3 → ℝ, IsSteadyEulerFlowOn (cylinderOverDisc R₀) u P := by
  obtain ⟨xi, η, lam, W, hmode, hlam, hmem⟩ := hu
  exact isSteadyEulerFlowOn_of_mem_discEulerSubspace hmode.2.1 hmode.2.2.2.2.1 hlam hmem

/-- Every spacetime field in `discNSSubspace ν a W lam η` solves the unforced classical
incompressible Navier–Stokes equations on `ℝ × cylinderOverDisc R₀`. -/
theorem isClassicalNavierStokesOn_of_mem_discNSSubspace {ν a R₀ xi η lam : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hW : ContDiffOn ℝ ∞ W (discOpens R₀))
    (heig : ∀ y ∈ discOpens R₀, -Δ W y = xi ^ 2 * W y) (hlam : lam ^ 2 = xi ^ 2 + η ^ 2)
    {u : ℝ × Vec3 → Vec3} (hu : u ∈ discNSSubspace ν a W lam η) :
    ∃ P : ℝ × Vec3 → ℝ,
      IsClassicalNavierStokesOn ν 0 Set.univ (cylinderOverDisc R₀) u P := by
  obtain ⟨u₀, hu₀, rfl⟩ := mem_discNSSubspace_iff.mp hu
  obtain ⟨α, β, rfl⟩ := mem_discEulerSubspace_iff.mp hu₀
  have hsin_cd : ContDiffOn ℝ 2 (fun x : Vec3 ↦ W (planarProj x) * Real.sin (η * x 2))
      (cylinderOverDisc R₀) := by
    simpa [discCylMode_def] using (contDiffOn_discCylMode hW η 1 0).of_le (by simp)
  have hcos_cd : ContDiffOn ℝ 2 (fun x : Vec3 ↦ W (planarProj x) * Real.cos (η * x 2))
      (cylinderOverDisc R₀) := by
    simpa [discCylMode_def] using (contDiffOn_discCylMode hW η 0 1).of_le (by simp)
  have heq₀ : EqOn (α • discEulerModeSin a W lam η + β • discEulerModeCos a W lam η)
      (symplecticBeltramiField (cylAxis a) lam (discCylMode W η α β)) (cylinderOverDisc R₀) :=
    (symplecticBeltramiField_linear_on (isOpen_cylinderOverDisc R₀) (cylAxis a) lam α β hsin_cd
      hcos_cd).trans fun _ _ ↦ by
        rw [show (fun z : Vec3 ↦ α * (W (planarProj z) * Real.sin (η * z 2)) +
            β * (W (planarProj z) * Real.cos (η * z 2))) = discCylMode W η α β from
          funext fun z ↦ by dsimp [discCylMode]; ring]
  have hns := isClassicalNavierStokesOn_symplecticBeltramiFlow (isOpen_cylinderOverDisc R₀) ν lam
    (cylAxis a) ((contDiffOn_discCylMode hW η α β).of_le (by simp)) fun z hz ↦
      hlam ▸ laplacian_discCylMode (hW.of_le (by simp)) heig η α β hz
  exact ⟨symplecticBeltramiFlowPressure ν lam (cylAxis a) (discCylMode W η α β),
    isClassicalNavierStokesOn_congr_of_isOpen (isOpen_cylinderOverDisc R₀) hns
      (fun _ _ hx ↦ by simp only [symplecticBeltramiFlow_apply, heq₀ hx]) (fun _ _ _ ↦ rfl)⟩

/-- Every spacetime field `u ∈ discNSClass ν a R₀` (`𝕐_NS`) is a classical solution of the
unforced incompressible Navier–Stokes equations on `ℝ × cylinderOverDisc R₀`. -/
theorem isClassicalNavierStokesOn_of_mem_discNSClass {ν a R₀ : ℝ} {u : ℝ × Vec3 → Vec3}
    (hu : u ∈ discNSClass ν a R₀) :
    ∃ P : ℝ × Vec3 → ℝ,
      IsClassicalNavierStokesOn ν 0 Set.univ (cylinderOverDisc R₀) u P := by
  obtain ⟨xi, η, lam, W, hmode, hlam, hmem⟩ := hu
  exact isClassicalNavierStokesOn_of_mem_discNSSubspace hmode.2.1 hmode.2.2.2.2.1 hlam hmem

/-- Non-vacuity and nontriviality of `discEulerClass` and `discNSClass`: for every `R₀ > 0` and
`a ≠ 0`, the radial Bessel ground state produces a nonzero stationary Euler flow `u₀ ∈ 𝕐_E` at
positive eigenvalue `xi₀ = j₀,₁ / R₀ > 0` whose viscous decay lies in `𝕐_NS`. -/
theorem exists_nontrivial_mem_discEulerClass {R₀ a : ℝ} (hR₀ : 0 < R₀) (ha : a ≠ 0) (ν : ℝ) :
    ∃ (xi : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (u₀ : Vec3 → Vec3),
      IsRadialDiscDirichletMode R₀ xi W ∧ 0 < xi ∧ u₀ ∈ discEulerSubspace a W xi 0 ∧
      u₀ ∈ discEulerClass a R₀ ∧
      (fun p : ℝ × Vec3 ↦ Real.exp (-ν * xi ^ 2 * p.1) • u₀ p.2) ∈ discNSClass ν a R₀ ∧
      ∃ x ∈ cylinderOverDisc R₀, u₀ x ≠ 0 := by
  obtain ⟨W, hmode, hW_ne⟩ := exists_groundState_radialDiscDirichletMode hR₀
  let xi := Real.besselJZero 1 / R₀
  let u₀ := discEulerModeCos a W xi 0
  have hu₀_sub : u₀ ∈ discEulerSubspace a W xi 0 :=
    mem_discEulerSubspace_iff.mpr ⟨0, 1, by simp [u₀]⟩
  have hlam : xi ^ 2 = xi ^ 2 + (0 : ℝ) ^ 2 := by ring
  let x₀ : Vec3 := planarLift 0
  have hx₀_mem : x₀ ∈ cylinderOverDisc R₀ := by simp [x₀, hR₀]
  have h0_disc : (0 : EuclideanSpace ℝ (Fin 2)) ∈ discOpens R₀ := by simp [hR₀]
  have hW_cd2 : ContDiffAt ℝ 2 W (planarProj x₀) := by
    rw [planarProj_planarLift]
    exact (hmode.2.1.contDiffAt ((discOpens R₀).isOpen.mem_nhds h0_disc)).of_le (by simp)
  have hu₀_two : u₀ x₀ 2 = a * xi ^ 2 * W 0 := by
    dsimp [u₀]
    rw [discEulerModeCos_apply, symplecticBeltramiField_apply,
      show (fun z : Vec3 ↦ W (planarProj z) * Real.cos (0 * z 2)) = W ∘ planarProj from
        funext fun _ ↦ by simp,
      show (fun z : Vec3 ↦ xi * (W (planarProj z) * Real.cos (0 * z 2))) =
        (fun y ↦ xi * W y) ∘ planarProj from funext fun _ ↦ by simp,
      symplecticOp1_cylAxis_comp_planarProj a ((hW_cd2.differentiableAt two_ne_zero).const_mul xi),
      symplecticOp2_cylAxis_comp_planarProj a hW_cd2, PiLp.add_apply]
    change (0 : ℝ) + (-a * Δ W (planarProj x₀)) = a * xi ^ 2 * W 0
    rw [show planarProj x₀ = 0 from planarProj_planarLift 0]
    linear_combination a * hmode.2.2.2.2.1 0 h0_disc
  refine ⟨xi, W, u₀, hmode, hmode.1, hu₀_sub, ⟨xi, 0, xi, W, hmode, hlam, hu₀_sub⟩,
    ⟨xi, 0, xi, W, hmode, hlam, mem_discNSSubspace_iff.mpr ⟨u₀, hu₀_sub, rfl⟩⟩, x₀, hx₀_mem,
    fun h0 ↦ ?_⟩
  have h20 : u₀ x₀ 2 = 0 := by rw [h0]; simp
  exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hmode.1.ne')) (hW_ne 0 h0_disc)
    (hu₀_two.symm.trans h20)

/-! ### 4. Annulus Cylinder Modes and Solution Classes $\mathbb{Z}_E$, $\mathbb{Z}_{NS}$ -/

/-- Infinite open annular cylinder `R × ℝ = {x ∈ ℝ³ | R₁ < ‖planarProj x‖ < R₂}`. -/
def cylinderOverAnnulus (R₁ R₂ : ℝ) : Set Vec3 := cylLift (annulusOpens R₁ R₂)

/-- Definitional unfolding of `cylinderOverAnnulus`. -/
theorem cylinderOverAnnulus_def (R₁ R₂ : ℝ) :
    cylinderOverAnnulus R₁ R₂ = cylLift (annulusOpens R₁ R₂) := by rfl

/-- Membership in `cylinderOverAnnulus R₁ R₂`. -/
@[simp, grind =]
theorem mem_cylinderOverAnnulus {R₁ R₂ : ℝ} {x : Vec3} :
    x ∈ cylinderOverAnnulus R₁ R₂ ↔ R₁ < ‖planarProj x‖ ∧ ‖planarProj x‖ < R₂ := by
  simp [cylinderOverAnnulus]

/-- Openness of `cylinderOverAnnulus R₁ R₂`. -/
theorem isOpen_cylinderOverAnnulus (R₁ R₂ : ℝ) : IsOpen (cylinderOverAnnulus R₁ R₂) :=
  isOpen_cylLift (annulusOpens R₁ R₂).isOpen

/-- Smooth radial Sturm–Liouville eigenmode `V` on `[R₁, R₂]` at nonnegative frequency `ζ ≥ 0`,
satisfying `-(r V')' = ζ² r V` on `(R₁, R₂)` together with either a separated Sturm–Liouville
boundary condition or a coupled `SL(2, ℝ)` Sturm–Liouville boundary condition. -/
def IsAnnulusSLMode (R₁ R₂ ζ : ℝ) (V : ℝ → ℝ) : Prop :=
  0 ≤ ζ ∧ ContDiffOn ℝ ∞ V (Set.Icc R₁ R₂) ∧ IsRadialSLEigenpair R₁ R₂ (ζ ^ 2) V ∧
    ((∃ bc : SeparatedSLBC, SatisfiesSeparatedSLBC bc R₁ R₂ V) ∨
      ∃ K : CoupledSLBC, SatisfiesCoupledSLBC K R₁ R₂ V)

/-- Equivalence characterization of `IsAnnulusSLMode`. -/
@[grind =]
theorem isAnnulusSLMode_iff {R₁ R₂ ζ : ℝ} {V : ℝ → ℝ} :
    IsAnnulusSLMode R₁ R₂ ζ V ↔
      0 ≤ ζ ∧ ContDiffOn ℝ ∞ V (Set.Icc R₁ R₂) ∧ IsRadialSLEigenpair R₁ R₂ (ζ ^ 2) V ∧
        ((∃ bc : SeparatedSLBC, SatisfiesSeparatedSLBC bc R₁ R₂ V) ∨
          ∃ K : CoupledSLBC, SatisfiesCoupledSLBC K R₁ R₂ V) := by rfl

/-- Countable Dirichlet Sturm–Liouville modes on `[R₁, R₂]` with strictly positive frequencies
`0 < ζ 0 ≤ ζ 1 ≤ ⋯ → ∞` for any `0 < R₁ < R₂`. -/
theorem exists_dirichlet_annulusSLMode {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ (ζ : ℕ → ℝ) (V : ℕ → ℝ → ℝ),
      0 < ζ 0 ∧ Monotone ζ ∧ Tendsto ζ atTop atTop ∧
      ∀ j, 0 < ζ j ∧ IsAnnulusSLMode R₁ R₂ (ζ j) (V j) ∧
        SatisfiesSeparatedSLBC dirichletSeparatedSLBC R₁ R₂ (V j) := by
  obtain ⟨ζ, V, _u, hζ0, hmono, htop, hV_cd, hV_eig, hV_bc, _hV_ann, _hval, _hwkp, _hdir,
      _horth, _hnorm, _hcomp⟩ := exists_dirichlet_sturmLiouville_spectrum hR₁ hR₁₂
  refine ⟨ζ, V, hζ0, hmono, htop, fun j ↦ ?_⟩
  have hζj : 0 < ζ j := hζ0.trans_le (hmono (Nat.zero_le j))
  exact ⟨hζj, ⟨hζj.le, hV_cd j, hV_eig j, Or.inl ⟨dirichletSeparatedSLBC, hV_bc j⟩⟩, hV_bc j⟩

/-- For any separated Sturm–Liouville boundary condition `bc` on `[R₁, R₂]` (`0 < R₁ < R₂`), all
sufficiently high eigenvalues are strictly positive and yield `IsAnnulusSLMode` modes. -/
theorem exists_eventually_pos_annulusSLMode_separated {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (bc : SeparatedSLBC) :
    ∃ (μ : ℕ → ℝ) (V : ℕ → ℝ → ℝ) (N : ℕ),
      Monotone μ ∧ Tendsto μ atTop atTop ∧
      ∀ j ≥ N, 0 < Real.sqrt (μ j) ∧
        IsAnnulusSLMode R₁ R₂ (Real.sqrt (μ j)) (V j) ∧ SatisfiesSeparatedSLBC bc R₁ R₂ (V j) := by
  obtain ⟨μ, V, hmono, htop, hV_cd, hV_eig, hV_bc, _hV_ann, _horth, _hnorm, _hcomp⟩ :=
    exists_sturmLiouville_spectrum_separated hR₁ hR₁₂ bc
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htop 1
  refine ⟨μ, V, N, hmono, htop, fun j hj ↦ ?_⟩
  have hμj : 0 < μ j := zero_lt_one.trans_le (hN j hj)
  exact ⟨Real.sqrt_pos.mpr hμj,
    ⟨Real.sqrt_nonneg _, hV_cd j, (Real.sq_sqrt hμj.le).symm ▸ hV_eig j, Or.inl ⟨bc, hV_bc j⟩⟩,
    hV_bc j⟩

/-- For any coupled `SL(2, ℝ)` Sturm–Liouville boundary condition `K` on `[R₁, R₂]`
(`0 < R₁ < R₂`), all sufficiently high eigenvalues are strictly positive and yield
`IsAnnulusSLMode` modes. -/
theorem exists_eventually_pos_annulusSLMode_coupled {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (K : CoupledSLBC) :
    ∃ (μ : ℕ → ℝ) (V : ℕ → ℝ → ℝ) (N : ℕ),
      Monotone μ ∧ Tendsto μ atTop atTop ∧
      ∀ j ≥ N, 0 < Real.sqrt (μ j) ∧
        IsAnnulusSLMode R₁ R₂ (Real.sqrt (μ j)) (V j) ∧ SatisfiesCoupledSLBC K R₁ R₂ (V j) := by
  obtain ⟨μ, V, hmono, htop, hV_cd, hV_eig, hV_bc, _hV_ann, _horth, _hnorm, _hcomp⟩ :=
    exists_sturmLiouville_spectrum_coupled hR₁ hR₁₂ K
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htop 1
  refine ⟨μ, V, N, hmono, htop, fun j hj ↦ ?_⟩
  have hμj : 0 < μ j := zero_lt_one.trans_le (hN j hj)
  exact ⟨Real.sqrt_pos.mpr hμj,
    ⟨Real.sqrt_nonneg _, hV_cd j, (Real.sq_sqrt hμj.le).symm ▸ hV_eig j, Or.inr ⟨K, hV_bc j⟩⟩,
    hV_bc j⟩

private lemma contDiffOn_radial_annulus {k : WithTop ℕ∞} (hk : k ≤ ∞) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ k V (Set.Icc R₁ R₂)) :
    ContDiffOn ℝ k (fun y : EuclideanSpace ℝ (Fin 2) ↦ V ‖y‖) (annulusOpens R₁ R₂) := by
  intro y hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hR₁.trans hy.1)
  have hVat : ContDiffAt ℝ k V ‖y‖ :=
    (hV.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hy)
  exact (hVat.comp y ((contDiffAt_norm_of_ne_zero hy0).of_le hk)).contDiffWithinAt

/-- Separated cylindrical annulus potential
`Ψ(x) = α V(‖planarProj x‖) sin(η x₃) + β V(‖planarProj x‖) cos(η x₃)`. -/
def annulusCylMode (V : ℝ → ℝ) (η α β : ℝ) (x : Vec3) : ℝ :=
  α * V ‖planarProj x‖ * Real.sin (η * x 2) + β * V ‖planarProj x‖ * Real.cos (η * x 2)

/-- Unapplied definitional unfolding of `annulusCylMode`. -/
theorem annulusCylMode_def (V : ℝ → ℝ) (η α β : ℝ) :
    annulusCylMode V η α β = fun x : Vec3 ↦
      α * V ‖planarProj x‖ * Real.sin (η * x 2) + β * V ‖planarProj x‖ * Real.cos (η * x 2) := by
  rfl

/-- Pointwise evaluation of `annulusCylMode`. -/
@[simp, grind =]
theorem annulusCylMode_apply (V : ℝ → ℝ) (η α β : ℝ) (x : Vec3) :
    annulusCylMode V η α β x =
      α * V ‖planarProj x‖ * Real.sin (η * x 2) + β * V ‖planarProj x‖ * Real.cos (η * x 2) := by
  rfl

/-- Smoothness of `annulusCylMode V η α β` on `cylinderOverAnnulus R₁ R₂` for `0 < R₁`. -/
theorem contDiffOn_annulusCylMode {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ ∞ V (Set.Icc R₁ R₂)) (η α β : ℝ) :
    ContDiffOn ℝ ∞ (annulusCylMode V η α β) (cylinderOverAnnulus R₁ R₂) :=
  contDiffOn_planarFourierMode (contDiffOn_radial_annulus le_rfl hR₁ hV) η α β

/-- Helmholtz eigenvalue equation `-Δ(annulusCylMode V η α β) = (ζ² + η²) annulusCylMode V η α β`
on `cylinderOverAnnulus R₁ R₂` when `-(r V')' = ζ² r V` on `(R₁, R₂)`. -/
theorem laplacian_annulusCylMode {R₁ R₂ ζ : ℝ} (hR₁ : 0 < R₁) {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V (Set.Icc R₁ R₂))
    (hode : ∀ r ∈ Set.Ioo R₁ R₂, -deriv (fun s ↦ s * deriv V s) r = ζ ^ 2 * r * V r)
    (η α β : ℝ) {x : Vec3} (hx : x ∈ cylinderOverAnnulus R₁ R₂) :
    -Δ (annulusCylMode V η α β) x = (ζ ^ 2 + η ^ 2) * annulusCylMode V η α β x := by
  have heig2D : ∀ y ∈ annulusOpens R₁ R₂,
      -Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ V ‖z‖) y = ζ ^ 2 * V ‖y‖ :=
    (isRadialEigenmode2D_iff_sturmLiouville hR₁ (hV.mono Ioo_subset_Icc_self) (ζ ^ 2)).mpr hode
  exact laplacian_planarFourierMode (annulusOpens R₁ R₂).isOpen
    (contDiffOn_radial_annulus (by simp) hR₁ hV) heig2D η α β hx

/-- Stationary Euler sine generator on the annulus cylinder. -/
def annulusEulerModeSin (a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) : Vec3 → Vec3 :=
  symplecticBeltramiField (cylAxis a) lam (fun x ↦ V ‖planarProj x‖ * Real.sin (η * x 2))

/-- Definitional unfolding of `annulusEulerModeSin`. -/
theorem annulusEulerModeSin_def (a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) :
    annulusEulerModeSin a V lam η =
      symplecticBeltramiField (cylAxis a) lam
        (fun x ↦ V ‖planarProj x‖ * Real.sin (η * x 2)) := by rfl

/-- Pointwise evaluation of `annulusEulerModeSin`. -/
@[simp, grind =]
theorem annulusEulerModeSin_apply (a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) (x : Vec3) :
    annulusEulerModeSin a V lam η x =
      symplecticBeltramiField (cylAxis a) lam
        (fun z ↦ V ‖planarProj z‖ * Real.sin (η * z 2)) x := by rfl

/-- Stationary Euler cosine generator on the annulus cylinder. -/
def annulusEulerModeCos (a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) : Vec3 → Vec3 :=
  symplecticBeltramiField (cylAxis a) lam (fun x ↦ V ‖planarProj x‖ * Real.cos (η * x 2))

/-- Definitional unfolding of `annulusEulerModeCos`. -/
theorem annulusEulerModeCos_def (a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) :
    annulusEulerModeCos a V lam η =
      symplecticBeltramiField (cylAxis a) lam
        (fun x ↦ V ‖planarProj x‖ * Real.cos (η * x 2)) := by rfl

/-- Pointwise evaluation of `annulusEulerModeCos`. -/
@[simp, grind =]
theorem annulusEulerModeCos_apply (a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) (x : Vec3) :
    annulusEulerModeCos a V lam η x =
      symplecticBeltramiField (cylAxis a) lam
        (fun z ↦ V ‖planarProj z‖ * Real.cos (η * z 2)) x := by rfl

/-- Linear subspace `Z^e_{jη}` of stationary Euler flows on the annulus cylinder spanned by the
sine and cosine symplectic Beltrami modes. -/
def annulusEulerSubspace (a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) : Submodule ℝ (Vec3 → Vec3) :=
  Submodule.span ℝ {annulusEulerModeSin a V lam η, annulusEulerModeCos a V lam η}

/-- Definitional unfolding of `annulusEulerSubspace`. -/
theorem annulusEulerSubspace_def (a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) :
    annulusEulerSubspace a V lam η =
      Submodule.span ℝ {annulusEulerModeSin a V lam η, annulusEulerModeCos a V lam η} := by rfl

/-- Explicit two-parameter expansion of elements of `annulusEulerSubspace`. -/
theorem mem_annulusEulerSubspace_iff {a : ℝ} {V : ℝ → ℝ} {lam η : ℝ} {u : Vec3 → Vec3} :
    u ∈ annulusEulerSubspace a V lam η ↔
      ∃ α β : ℝ, u = α • annulusEulerModeSin a V lam η + β • annulusEulerModeCos a V lam η := by
  rw [annulusEulerSubspace_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩, fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩⟩

/-- Time-dependent Navier–Stokes sine generator `u^s_{jη}` on the annulus cylinder. -/
def annulusNSModeSin (ν a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) : ℝ × Vec3 → Vec3 :=
  symplecticBeltramiFlow ν lam (cylAxis a) (fun x ↦ V ‖planarProj x‖ * Real.sin (η * x 2))

/-- Definitional unfolding of `annulusNSModeSin`. -/
theorem annulusNSModeSin_def (ν a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) :
    annulusNSModeSin ν a V lam η =
      symplecticBeltramiFlow ν lam (cylAxis a)
        (fun x ↦ V ‖planarProj x‖ * Real.sin (η * x 2)) := by rfl

/-- Pointwise evaluation of `annulusNSModeSin`. -/
@[simp, grind =]
theorem annulusNSModeSin_apply (ν a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) (p : ℝ × Vec3) :
    annulusNSModeSin ν a V lam η p =
      Real.exp (-ν * lam ^ 2 * p.1) • annulusEulerModeSin a V lam η p.2 := by
  rw [annulusNSModeSin_def, symplecticBeltramiFlow_apply, annulusEulerModeSin_def]

/-- Time-dependent Navier–Stokes cosine generator `u^c_{jη}` on the annulus cylinder. -/
def annulusNSModeCos (ν a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) : ℝ × Vec3 → Vec3 :=
  symplecticBeltramiFlow ν lam (cylAxis a) (fun x ↦ V ‖planarProj x‖ * Real.cos (η * x 2))

/-- Definitional unfolding of `annulusNSModeCos`. -/
theorem annulusNSModeCos_def (ν a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) :
    annulusNSModeCos ν a V lam η =
      symplecticBeltramiFlow ν lam (cylAxis a)
        (fun x ↦ V ‖planarProj x‖ * Real.cos (η * x 2)) := by rfl

/-- Pointwise evaluation of `annulusNSModeCos`. -/
@[simp, grind =]
theorem annulusNSModeCos_apply (ν a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) (p : ℝ × Vec3) :
    annulusNSModeCos ν a V lam η p =
      Real.exp (-ν * lam ^ 2 * p.1) • annulusEulerModeCos a V lam η p.2 := by
  rw [annulusNSModeCos_def, symplecticBeltramiFlow_apply, annulusEulerModeCos_def]

/-- Linear subspace `Z^{ns}_{jη}` of Navier–Stokes flows on the annulus cylinder spanned by
`u^s_{jη}` and `u^c_{jη}`. -/
def annulusNSSubspace (ν a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) : Submodule ℝ (ℝ × Vec3 → Vec3) :=
  Submodule.span ℝ {annulusNSModeSin ν a V lam η, annulusNSModeCos ν a V lam η}

/-- Definitional unfolding of `annulusNSSubspace`. -/
theorem annulusNSSubspace_def (ν a : ℝ) (V : ℝ → ℝ) (lam η : ℝ) :
    annulusNSSubspace ν a V lam η =
      Submodule.span ℝ {annulusNSModeSin ν a V lam η, annulusNSModeCos ν a V lam η} := by rfl

/-- Every flow in `annulusNSSubspace ν a V lam η` has the exact exponential decay form
`(t, x) ↦ e^{-ν λ² t} • u₀(x)` for a stationary flow `u₀ ∈ annulusEulerSubspace a V lam η`. -/
theorem mem_annulusNSSubspace_iff {ν a : ℝ} {V : ℝ → ℝ} {lam η : ℝ} {u : ℝ × Vec3 → Vec3} :
    u ∈ annulusNSSubspace ν a V lam η ↔
      ∃ u₀ ∈ annulusEulerSubspace a V lam η,
        u = fun p ↦ Real.exp (-ν * lam ^ 2 * p.1) • u₀ p.2 := by
  rw [annulusNSSubspace_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨α, β, rfl⟩
    refine ⟨α • annulusEulerModeSin a V lam η + β • annulusEulerModeCos a V lam η,
      mem_annulusEulerSubspace_iff.mpr ⟨α, β, rfl⟩, ?_⟩
    ext p i; simp; ring
  · rintro ⟨u₀, hu₀, rfl⟩
    obtain ⟨α, β, rfl⟩ := mem_annulusEulerSubspace_iff.mp hu₀
    refine ⟨α, β, ?_⟩; ext p i; simp; ring

/-- Solution class `ℤ_E` of stationary Euler flows on `cylinderOverAnnulus R₁ R₂`. -/
def annulusEulerClass (a R₁ R₂ : ℝ) : Set (Vec3 → Vec3) :=
  {u | ∃ (ζ η lam : ℝ) (V : ℝ → ℝ),
    IsAnnulusSLMode R₁ R₂ ζ V ∧ lam ^ 2 = ζ ^ 2 + η ^ 2 ∧ u ∈ annulusEulerSubspace a V lam η}

/-- Definitional unfolding of `annulusEulerClass`. -/
theorem annulusEulerClass_def (a R₁ R₂ : ℝ) :
    annulusEulerClass a R₁ R₂ = {u | ∃ (ζ η lam : ℝ) (V : ℝ → ℝ),
      IsAnnulusSLMode R₁ R₂ ζ V ∧ lam ^ 2 = ζ ^ 2 + η ^ 2 ∧
      u ∈ annulusEulerSubspace a V lam η} := by rfl

/-- Membership in `annulusEulerClass`. -/
@[simp, grind =]
theorem mem_annulusEulerClass {a R₁ R₂ : ℝ} {u : Vec3 → Vec3} :
    u ∈ annulusEulerClass a R₁ R₂ ↔ ∃ (ζ η lam : ℝ) (V : ℝ → ℝ),
      IsAnnulusSLMode R₁ R₂ ζ V ∧ lam ^ 2 = ζ ^ 2 + η ^ 2 ∧
      u ∈ annulusEulerSubspace a V lam η := by rfl

/-- Solution class `ℤ_NS` of time-dependent Navier–Stokes flows on
`ℝ × cylinderOverAnnulus R₁ R₂`. -/
def annulusNSClass (ν a R₁ R₂ : ℝ) : Set (ℝ × Vec3 → Vec3) :=
  {u | ∃ (ζ η lam : ℝ) (V : ℝ → ℝ),
    IsAnnulusSLMode R₁ R₂ ζ V ∧ lam ^ 2 = ζ ^ 2 + η ^ 2 ∧ u ∈ annulusNSSubspace ν a V lam η}

/-- Definitional unfolding of `annulusNSClass`. -/
theorem annulusNSClass_def (ν a R₁ R₂ : ℝ) :
    annulusNSClass ν a R₁ R₂ = {u | ∃ (ζ η lam : ℝ) (V : ℝ → ℝ),
      IsAnnulusSLMode R₁ R₂ ζ V ∧ lam ^ 2 = ζ ^ 2 + η ^ 2 ∧
      u ∈ annulusNSSubspace ν a V lam η} := by rfl

/-- Membership in `annulusNSClass`. -/
@[simp, grind =]
theorem mem_annulusNSClass {ν a R₁ R₂ : ℝ} {u : ℝ × Vec3 → Vec3} :
    u ∈ annulusNSClass ν a R₁ R₂ ↔ ∃ (ζ η lam : ℝ) (V : ℝ → ℝ),
      IsAnnulusSLMode R₁ R₂ ζ V ∧ lam ^ 2 = ζ ^ 2 + η ^ 2 ∧
      u ∈ annulusNSSubspace ν a V lam η := by rfl

/-- Every vector field in `annulusEulerSubspace a V lam η` solves the classical steady Euler
equations on `cylinderOverAnnulus R₁ R₂` when `0 < R₁`. -/
theorem isSteadyEulerFlowOn_of_mem_annulusEulerSubspace {a R₁ R₂ ζ η lam : ℝ} (hR₁ : 0 < R₁)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Set.Icc R₁ R₂))
    (hode : ∀ r ∈ Set.Ioo R₁ R₂, -deriv (fun s ↦ s * deriv V s) r = ζ ^ 2 * r * V r)
    (hlam : lam ^ 2 = ζ ^ 2 + η ^ 2) {u : Vec3 → Vec3}
    (hu : u ∈ annulusEulerSubspace a V lam η) :
    ∃ P : Vec3 → ℝ, IsSteadyEulerFlowOn (cylinderOverAnnulus R₁ R₂) u P := by
  obtain ⟨α, β, rfl⟩ := mem_annulusEulerSubspace_iff.mp hu
  have hsin_cd : ContDiffOn ℝ 2 (fun x : Vec3 ↦ V ‖planarProj x‖ * Real.sin (η * x 2))
      (cylinderOverAnnulus R₁ R₂) := by
    simpa [annulusCylMode_def] using (contDiffOn_annulusCylMode hR₁ hV η 1 0).of_le (by simp)
  have hcos_cd : ContDiffOn ℝ 2 (fun x : Vec3 ↦ V ‖planarProj x‖ * Real.cos (η * x 2))
      (cylinderOverAnnulus R₁ R₂) := by
    simpa [annulusCylMode_def] using (contDiffOn_annulusCylMode hR₁ hV η 0 1).of_le (by simp)
  have heq : EqOn (α • annulusEulerModeSin a V lam η + β • annulusEulerModeCos a V lam η)
      (symplecticBeltramiField (cylAxis a) lam (annulusCylMode V η α β))
      (cylinderOverAnnulus R₁ R₂) :=
    (symplecticBeltramiField_linear_on (isOpen_cylinderOverAnnulus R₁ R₂) (cylAxis a) lam α β
      hsin_cd hcos_cd).trans fun _ _ ↦ by
        rw [show (fun z : Vec3 ↦ α * (V ‖planarProj z‖ * Real.sin (η * z 2)) +
            β * (V ‖planarProj z‖ * Real.cos (η * z 2))) = annulusCylMode V η α β from
          funext fun z ↦ by dsimp [annulusCylMode]; ring]
  have heuler := isSteadyEulerFlowOn_symplecticBeltramiField (isOpen_cylinderOverAnnulus R₁ R₂)
    (cylAxis a) lam ((contDiffOn_annulusCylMode hR₁ hV η α β).of_le (by simp)) fun z hz ↦
      hlam ▸ laplacian_annulusCylMode hR₁ (hV.of_le (by simp)) hode η α β hz
  exact ⟨symplecticBeltramiPressure
      (symplecticBeltramiField (cylAxis a) lam (annulusCylMode V η α β)),
    isSteadyEulerFlowOn_congr_of_isOpen (isOpen_cylinderOverAnnulus R₁ R₂) heuler heq
      (fun _ _ ↦ rfl)⟩

/-- Every velocity field `u ∈ annulusEulerClass a R₁ R₂` (`ℤ_E`) is a classical steady
incompressible Euler solution on `cylinderOverAnnulus R₁ R₂` when `0 < R₁`. -/
theorem isSteadyEulerFlowOn_of_mem_annulusEulerClass {a R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    {u : Vec3 → Vec3} (hu : u ∈ annulusEulerClass a R₁ R₂) :
    ∃ P : Vec3 → ℝ, IsSteadyEulerFlowOn (cylinderOverAnnulus R₁ R₂) u P := by
  obtain ⟨ζ, η, lam, V, hmode, hlam, hmem⟩ := hu
  exact isSteadyEulerFlowOn_of_mem_annulusEulerSubspace hR₁ hmode.2.1 hmode.2.2.1.2.2.2.2 hlam
    hmem

/-- Every spacetime field in `annulusNSSubspace ν a V lam η` solves the unforced classical
incompressible Navier–Stokes equations on `ℝ × cylinderOverAnnulus R₁ R₂` when `0 < R₁`. -/
theorem isClassicalNavierStokesOn_of_mem_annulusNSSubspace {ν a R₁ R₂ ζ η lam : ℝ} (hR₁ : 0 < R₁)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Set.Icc R₁ R₂))
    (hode : ∀ r ∈ Set.Ioo R₁ R₂, -deriv (fun s ↦ s * deriv V s) r = ζ ^ 2 * r * V r)
    (hlam : lam ^ 2 = ζ ^ 2 + η ^ 2) {u : ℝ × Vec3 → Vec3}
    (hu : u ∈ annulusNSSubspace ν a V lam η) :
    ∃ P : ℝ × Vec3 → ℝ,
      IsClassicalNavierStokesOn ν 0 Set.univ (cylinderOverAnnulus R₁ R₂) u P := by
  obtain ⟨u₀, hu₀, rfl⟩ := mem_annulusNSSubspace_iff.mp hu
  obtain ⟨α, β, rfl⟩ := mem_annulusEulerSubspace_iff.mp hu₀
  have hsin_cd : ContDiffOn ℝ 2 (fun x : Vec3 ↦ V ‖planarProj x‖ * Real.sin (η * x 2))
      (cylinderOverAnnulus R₁ R₂) := by
    simpa [annulusCylMode_def] using (contDiffOn_annulusCylMode hR₁ hV η 1 0).of_le (by simp)
  have hcos_cd : ContDiffOn ℝ 2 (fun x : Vec3 ↦ V ‖planarProj x‖ * Real.cos (η * x 2))
      (cylinderOverAnnulus R₁ R₂) := by
    simpa [annulusCylMode_def] using (contDiffOn_annulusCylMode hR₁ hV η 0 1).of_le (by simp)
  have heq₀ : EqOn (α • annulusEulerModeSin a V lam η + β • annulusEulerModeCos a V lam η)
      (symplecticBeltramiField (cylAxis a) lam (annulusCylMode V η α β))
      (cylinderOverAnnulus R₁ R₂) :=
    (symplecticBeltramiField_linear_on (isOpen_cylinderOverAnnulus R₁ R₂) (cylAxis a) lam α β
      hsin_cd hcos_cd).trans fun _ _ ↦ by
        rw [show (fun z : Vec3 ↦ α * (V ‖planarProj z‖ * Real.sin (η * z 2)) +
            β * (V ‖planarProj z‖ * Real.cos (η * z 2))) = annulusCylMode V η α β from
          funext fun z ↦ by dsimp [annulusCylMode]; ring]
  have hns := isClassicalNavierStokesOn_symplecticBeltramiFlow (isOpen_cylinderOverAnnulus R₁ R₂)
    ν lam (cylAxis a) ((contDiffOn_annulusCylMode hR₁ hV η α β).of_le (by simp)) fun z hz ↦
      hlam ▸ laplacian_annulusCylMode hR₁ (hV.of_le (by simp)) hode η α β hz
  exact ⟨symplecticBeltramiFlowPressure ν lam (cylAxis a) (annulusCylMode V η α β),
    isClassicalNavierStokesOn_congr_of_isOpen (isOpen_cylinderOverAnnulus R₁ R₂) hns
      (fun _ _ hx ↦ by simp only [symplecticBeltramiFlow_apply, heq₀ hx]) (fun _ _ _ ↦ rfl)⟩

/-- Every spacetime field `u ∈ annulusNSClass ν a R₁ R₂` (`ℤ_NS`) is a classical solution of the
unforced incompressible Navier–Stokes equations on `ℝ × cylinderOverAnnulus R₁ R₂` when
`0 < R₁`. -/
theorem isClassicalNavierStokesOn_of_mem_annulusNSClass {ν a R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    {u : ℝ × Vec3 → Vec3} (hu : u ∈ annulusNSClass ν a R₁ R₂) :
    ∃ P : ℝ × Vec3 → ℝ,
      IsClassicalNavierStokesOn ν 0 Set.univ (cylinderOverAnnulus R₁ R₂) u P := by
  obtain ⟨ζ, η, lam, V, hmode, hlam, hmem⟩ := hu
  exact isClassicalNavierStokesOn_of_mem_annulusNSSubspace hR₁ hmode.2.1 hmode.2.2.1.2.2.2.2 hlam
    hmem

/-- Non-vacuity and nontriviality of `annulusEulerClass` and `annulusNSClass`: for every
`0 < R₁ < R₂` and `a ≠ 0`, the Dirichlet annular Sturm–Liouville ground state produces a nonzero
stationary Euler flow `u₀ ∈ ℤ_E` at positive eigenvalue `ζ₀ > 0` whose viscous decay lies in
`ℤ_NS`. -/
theorem exists_nontrivial_mem_annulusEulerClass {R₁ R₂ a : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (ha : a ≠ 0) (ν : ℝ) :
    ∃ (ζ : ℝ) (V : ℝ → ℝ) (u₀ : Vec3 → Vec3),
      IsAnnulusSLMode R₁ R₂ ζ V ∧ 0 < ζ ∧ u₀ ∈ annulusEulerSubspace a V ζ 0 ∧
      u₀ ∈ annulusEulerClass a R₁ R₂ ∧
      (fun p : ℝ × Vec3 ↦ Real.exp (-ν * ζ ^ 2 * p.1) • u₀ p.2) ∈ annulusNSClass ν a R₁ R₂ ∧
      ∃ x ∈ cylinderOverAnnulus R₁ R₂, u₀ x ≠ 0 := by
  obtain ⟨ζ, V, _hζ0, _hmono, _htop, hmodes⟩ := exists_dirichlet_annulusSLMode hR₁ hR₁₂
  obtain ⟨hζ_pos, hmode, _hbc⟩ := hmodes 0
  let u₀ := annulusEulerModeCos a (V 0) (ζ 0) 0
  have hu₀_sub : u₀ ∈ annulusEulerSubspace a (V 0) (ζ 0) 0 :=
    mem_annulusEulerSubspace_iff.mpr ⟨0, 1, by simp [u₀]⟩
  have hlam : ζ 0 ^ 2 = ζ 0 ^ 2 + (0 : ℝ) ^ 2 := by ring
  obtain ⟨r₀, hr₀, hr₀_ne⟩ := hmode.2.2.1.2.2.2.1
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r₀, 0]
  have hy₀_norm : ‖y₀‖ = r₀ := by
    rw [EuclideanSpace.norm_eq]; simp [y₀, Real.sqrt_sq (hR₁.trans hr₀.1).le]
  have hy₀_ann : y₀ ∈ annulusOpens R₁ R₂ := by simpa [mem_annulusOpens, hy₀_norm] using hr₀
  let x₀ : Vec3 := planarLift y₀
  have hx₀_mem : x₀ ∈ cylinderOverAnnulus R₁ R₂ := by simpa [x₀, hy₀_norm] using hr₀
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ V 0 ‖y‖
  have hF_cd2 : ContDiffAt ℝ 2 F (planarProj x₀) := by
    rw [planarProj_planarLift]
    exact ((contDiffOn_radial_annulus le_rfl hR₁ hmode.2.1).contDiffAt
      ((annulusOpens R₁ R₂).isOpen.mem_nhds hy₀_ann)).of_le (by simp)
  have hF_pde : -Δ F y₀ = ζ 0 ^ 2 * V 0 r₀ := by
    simpa [F, hy₀_norm] using (isRadialEigenmode2D_iff_sturmLiouville hR₁
      ((hmode.2.1.mono Ioo_subset_Icc_self).of_le (by simp)) (ζ 0 ^ 2)).mpr
      hmode.2.2.1.2.2.2.2 y₀ hy₀_ann
  have hu₀_two : u₀ x₀ 2 = a * ζ 0 ^ 2 * V 0 r₀ := by
    dsimp [u₀]
    rw [annulusEulerModeCos_apply, symplecticBeltramiField_apply,
      show (fun z : Vec3 ↦ V 0 ‖planarProj z‖ * Real.cos (0 * z 2)) = F ∘ planarProj from
        funext fun _ ↦ by simp [F],
      show (fun z : Vec3 ↦ ζ 0 * (V 0 ‖planarProj z‖ * Real.cos (0 * z 2))) =
        (fun y ↦ ζ 0 * F y) ∘ planarProj from funext fun _ ↦ by simp [F],
      symplecticOp1_cylAxis_comp_planarProj a
        ((hF_cd2.differentiableAt two_ne_zero).const_mul (ζ 0)),
      symplecticOp2_cylAxis_comp_planarProj a hF_cd2, PiLp.add_apply]
    change (0 : ℝ) + (-a * Δ F (planarProj x₀)) = a * ζ 0 ^ 2 * V 0 r₀
    rw [show planarProj x₀ = y₀ from planarProj_planarLift y₀]
    linear_combination a * hF_pde
  refine ⟨ζ 0, V 0, u₀, hmode, hζ_pos, hu₀_sub, ⟨ζ 0, 0, ζ 0, V 0, hmode, hlam, hu₀_sub⟩,
    ⟨ζ 0, 0, ζ 0, V 0, hmode, hlam, mem_annulusNSSubspace_iff.mpr ⟨u₀, hu₀_sub, rfl⟩⟩,
    x₀, hx₀_mem, fun h0 ↦ ?_⟩
  have h20 : u₀ x₀ 2 = 0 := by rw [h0]; simp
  exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hζ_pos.ne')) hr₀_ne (hu₀_two.symm.trans h20)

end Papers.arxiv_2311_18308
end
