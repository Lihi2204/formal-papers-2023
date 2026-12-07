module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v2), https://arxiv.org/abs/2304.04975v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04975.CarrierGreenspan

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Carrier-Greenspan Converse Synthesis and Transformed Initial Curve

This module formalizes the local inverse-function synthesis of physical shallow water solutions
from solutions of the linear Carrier-Greenspan system, continuity extension of the hodograph
correspondence up to the shoreline $\sigma = 0$, the transformed initial curve $\Gamma$, its
zero-initial-velocity specialization, and an exact quadratic CG witness from Section 2 of
Rybkin, Pelinovsky, and Palmer (`arXiv:2304.04975v2`).

## Main declarations

* `swe_of_cg_linear_system`: local synthesis of a physical shallow water solution from a $C^2$
  solution of the linear CG system with nonvanishing Jacobian.
* `isCarrierGreenspanTransform_mono`, `isCarrierGreenspanTransform_of_subset_closure`,
  `isCarrierGreenspanTransform_closure`, `cg_shoreline_at_sigma_zero_of_closure`: continuity
  extension of `IsCarrierGreenspanTransform` from an open wet domain $V$ to $W \subseteq
  \overline{V}$ and to $\overline{V}$ up to the moving shoreline $\sigma = 0$.
* `IsInitialProfileMap`, `cgInitialCurve`, `cgInitialPhi`, `cgInitialPsi`, `HasCGInitialData`,
  `cgToPhysical_on_initialCurve`, `physicalToCG_on_initialLine`, `physicalToCG_image_initialLine`,
  `hasCGInitialData_of_standardInitialData`, `hasCGInitialData_of_physicalCGTransform`,
  `hasCGInitialData_of_cgToPhysical`, `cgInitialCurve_of_zero_velocity`,
  `cgInitialPhi_of_zero_velocity`, `cgInitialPsi_of_zero_velocity`,
  `hasCGInitialData_of_zero_velocity`: transformed initial curve $\Gamma$, transfer of standard
  initial data without extraneous mapping assumptions, and vertical-line specialization for
  $u_0 \equiv 0$.
* `quadCGPhi`, `quadCGPsi`, `isLinearCGSystem_quadCG`, `isCylindricalWaveSolution_quadCG`:
  exact quadratic analytical solution witness for the linear CG and cylindrical wave systems.

## Source correspondence

* `RybkinetalAML2023.tex` (`arXiv:2304.04975v2`, Section 2):
  * Converse synthesis and shoreline continuity up to $\sigma = 0$: `swe_of_cg_linear_system`,
    `isCarrierGreenspanTransform_of_subset_closure`, `isCarrierGreenspanTransform_closure`,
    `cg_shoreline_at_sigma_zero_of_closure`.
  * `\label{IC}` and `\label{LIC}`: `IsInitialProfileMap`, `cgInitialCurve`, `cgInitialPhi`,
    `cgInitialPsi`, `HasCGInitialData`, `cgToPhysical_on_initialCurve`,
    `physicalToCG_on_initialLine`, `physicalToCG_image_initialLine`,
    `hasCGInitialData_of_standardInitialData`, `hasCGInitialData_of_physicalCGTransform`,
    `hasCGInitialData_of_cgToPhysical`, `cgInitialCurve_of_zero_velocity`,
    `cgInitialPhi_of_zero_velocity`, `cgInitialPsi_of_zero_velocity`,
    `hasCGInitialData_of_zero_velocity`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2304_04975

open Filter Set
open scoped ContDiff Topology

/-! ### Converse Carrier-Greenspan Synthesis Theorem -/

section ConverseSynthesis

private def planeLinearEquiv (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun v ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
    map_add' := fun v w ↦ by ext <;> dsimp <;> ring
    map_smul' := fun r v ↦ by ext <;> dsimp <;> ring
    invFun := fun w ↦
      ((d * w.1 - b * w.2) / (a * d - b * c), (-c * w.1 + a * w.2) / (a * d - b * c))
    left_inv := fun v ↦ by
      ext <;> dsimp
      · calc (d * (a * v.1 + b * v.2) - b * (c * v.1 + d * v.2)) / (a * d - b * c)
            = ((a * d - b * c) * v.1) / (a * d - b * c) := by ring
          _ = v.1 := mul_div_cancel_left₀ _ hdet
      · calc (-c * (a * v.1 + b * v.2) + a * (c * v.1 + d * v.2)) / (a * d - b * c)
            = ((a * d - b * c) * v.2) / (a * d - b * c) := by ring
          _ = v.2 := mul_div_cancel_left₀ _ hdet
    right_inv := fun w ↦ by
      ext <;> dsimp
      · calc a * ((d * w.1 - b * w.2) / (a * d - b * c)) +
              b * ((-c * w.1 + a * w.2) / (a * d - b * c))
            = ((a * d - b * c) * w.1) / (a * d - b * c) := by ring
          _ = w.1 := mul_div_cancel_left₀ _ hdet
      · calc c * ((d * w.1 - b * w.2) / (a * d - b * c)) +
              d * ((-c * w.1 + a * w.2) / (a * d - b * c))
            = ((a * d - b * c) * w.2) / (a * d - b * c) := by ring
          _ = w.2 := mul_div_cancel_left₀ _ hdet
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma fderiv_cgToPhysical_apply {φ ψ : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) p)
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) p) (v : ℝ × ℝ) :
    fderiv ℝ (cgToPhysical φ ψ) p v =
      (curriedPartialX (cgPhysicalX φ ψ) p.1 p.2 * v.1 +
        curriedPartialY (cgPhysicalX φ ψ) p.1 p.2 * v.2,
      curriedPartialX (cgPhysicalT φ) p.1 p.2 * v.1 +
        curriedPartialY (cgPhysicalT φ) p.1 p.2 * v.2) := by
  have hX : DifferentiableAt ℝ (Function.uncurry (cgPhysicalX φ ψ)) p := by
    have h1 : (Function.uncurry (cgPhysicalX φ ψ)) =
        fun z : ℝ × ℝ ↦ z.1 ^ 2 - Function.uncurry ψ z + Function.uncurry φ z ^ 2 / 2 := rfl
    rw [h1]; fun_prop
  have hT : DifferentiableAt ℝ (Function.uncurry (cgPhysicalT φ)) p := by
    have h1 : (Function.uncurry (cgPhysicalT φ)) =
        fun z : ℝ × ℝ ↦ 2 * z.2 + Function.uncurry φ z := rfl
    rw [h1]; fun_prop
  ext
  · have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p (hX.prodMk hT).hasFDerivAt
    have h2 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (cgToPhysical φ ψ) p)) v =
        fderiv ℝ (Function.uncurry (cgPhysicalX φ ψ)) p v :=
      congr_arg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L v) (h1.fderiv.symm.trans hX.hasFDerivAt.fderiv)
    simpa [WaterWave.fderiv_uncurry_apply hX] using h2
  · have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p (hX.prodMk hT).hasFDerivAt
    have h2 : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (cgToPhysical φ ψ) p)) v =
        fderiv ℝ (Function.uncurry (cgPhysicalT φ)) p v :=
      congr_arg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L v) (h1.fderiv.symm.trans hT.hasFDerivAt.fderiv)
    simpa [WaterWave.fderiv_uncurry_apply hT] using h2

private lemma exists_hasFDerivAt_cgToPhysical {φ ψ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hJ : cgJacobian φ ψ σ τ ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt (cgToPhysical φ ψ) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (σ, τ) := by
  have hX : DifferentiableAt ℝ (Function.uncurry (cgPhysicalX φ ψ)) (σ, τ) := by
    have h1 : (Function.uncurry (cgPhysicalX φ ψ)) =
        fun q : ℝ × ℝ ↦ q.1 ^ 2 - Function.uncurry ψ q + Function.uncurry φ q ^ 2 / 2 := rfl
    rw [h1]; fun_prop
  have hT : DifferentiableAt ℝ (Function.uncurry (cgPhysicalT φ)) (σ, τ) := by
    have h1 : (Function.uncurry (cgPhysicalT φ)) =
        fun q : ℝ × ℝ ↦ 2 * q.2 + Function.uncurry φ q := rfl
    rw [h1]; fun_prop
  refine ⟨planeLinearEquiv _ _ _ _ hJ, ?_⟩
  have h1 : (planeLinearEquiv
      (curriedPartialX (cgPhysicalX φ ψ) σ τ) (curriedPartialY (cgPhysicalX φ ψ) σ τ)
      (curriedPartialX (cgPhysicalT φ) σ τ) (curriedPartialY (cgPhysicalT φ) σ τ) hJ :
      (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ (cgToPhysical φ ψ) (σ, τ) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    dsimp [planeLinearEquiv]
    exact (fderiv_cgToPhysical_apply hφ hψ v).symm
  rw [h1]
  exact (hX.prodMk hT).hasFDerivAt

private lemma jacobian_ne_zero_of_left_inv {φ ψ : ℝ → ℝ → ℝ} {p q : ℝ × ℝ}
    {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (he_coe : (e : ℝ × ℝ → ℝ × ℝ) = cgToPhysical φ ψ)
    (hp : p ∈ e.source) (hq : q ∈ e.target) (heq : e p = q)
    (hdiff_symm : DifferentiableAt ℝ e.symm q)
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) p)
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) p) :
    cgJacobian φ ψ p.1 p.2 ≠ 0 := by
  have hX : DifferentiableAt ℝ (Function.uncurry (cgPhysicalX φ ψ)) p := by
    have h1 : (Function.uncurry (cgPhysicalX φ ψ)) =
        fun z : ℝ × ℝ ↦ z.1 ^ 2 - Function.uncurry ψ z + Function.uncurry φ z ^ 2 / 2 := rfl
    rw [h1]; fun_prop
  have hT : DifferentiableAt ℝ (Function.uncurry (cgPhysicalT φ)) p := by
    have h1 : (Function.uncurry (cgPhysicalT φ)) =
        fun z : ℝ × ℝ ↦ 2 * z.2 + Function.uncurry φ z := rfl
    rw [h1]; fun_prop
  have hev : ((e : ℝ × ℝ → ℝ × ℝ) ∘ e.symm) =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_target.mem_nhds hq] with z hz; exact e.right_inv hz
  have hsymm_eq : e.symm q = p := by rw [← heq]; exact e.left_inv hp
  have hd : DifferentiableAt ℝ (e : ℝ × ℝ → ℝ × ℝ) (e.symm q) := by
    rw [hsymm_eq, he_coe]; exact hX.prodMk hT
  have hcomp : HasFDerivAt ((e : ℝ × ℝ → ℝ × ℝ) ∘ e.symm)
      ((fderiv ℝ (e : ℝ × ℝ → ℝ × ℝ) p).comp (fderiv ℝ e.symm q)) q := by
    have h1 := hd.hasFDerivAt.comp q hdiff_symm.hasFDerivAt; rwa [hsymm_eq] at h1
  have hcomp_id : (fderiv ℝ (e : ℝ × ℝ → ℝ × ℝ) p).comp (fderiv ℝ e.symm q) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    hcomp.fderiv.symm.trans (by rw [hev.fderiv_eq, fderiv_id])
  set R := fderiv ℝ e.symm q
  set r₁ := (R (1, 0)).1; set r₂ := (R (1, 0)).2
  set s₁ := (R (0, 1)).1; set s₂ := (R (0, 1)).2
  have hR1 : fderiv ℝ (cgToPhysical φ ψ) p (R (1, 0)) = (1, 0) := by
    have := congr_arg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ ↦ L (1, 0)) hcomp_id
    simpa [he_coe] using this
  have hR2 : fderiv ℝ (cgToPhysical φ ψ) p (R (0, 1)) = (0, 1) := by
    have := congr_arg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ ↦ L (0, 1)) hcomp_id
    simpa [he_coe] using this
  rw [fderiv_cgToPhysical_apply hφ hψ] at hR1 hR2
  have e11 : curriedPartialX (cgPhysicalX φ ψ) p.1 p.2 * r₁ +
      curriedPartialY (cgPhysicalX φ ψ) p.1 p.2 * r₂ = 1 := congr_arg Prod.fst hR1
  have e21 : curriedPartialX (cgPhysicalT φ) p.1 p.2 * r₁ +
      curriedPartialY (cgPhysicalT φ) p.1 p.2 * r₂ = 0 := congr_arg Prod.snd hR1
  have e12 : curriedPartialX (cgPhysicalX φ ψ) p.1 p.2 * s₁ +
      curriedPartialY (cgPhysicalX φ ψ) p.1 p.2 * s₂ = 0 := congr_arg Prod.fst hR2
  have e22 : curriedPartialX (cgPhysicalT φ) p.1 p.2 * s₁ +
      curriedPartialY (cgPhysicalT φ) p.1 p.2 * s₂ = 1 := congr_arg Prod.snd hR2
  have hdet1 : cgJacobian φ ψ p.1 p.2 * (r₁ * s₂ - r₂ * s₁) = 1 := by
    have h1 := congr_arg₂ (· * ·) e11 e22
    have h2 := congr_arg₂ (· * ·) e12 e21
    rw [cgJacobian_apply]
    linear_combination h1 - h2
  exact left_ne_zero_of_mul_eq_one hdet1

/-- Converse Carrier-Greenspan synthesis theorem: if $(\varphi, \psi)$ is a $C^2$ solution of
`IsLinearCGSystem` on an open set $U$ with $\sigma_0 > 0$ and nonvanishing Jacobian at
$(\sigma_0, \tau_0) \in U$, then locally inverting the hodograph map produces physical fields
$(\eta, u)$ solving `IsShallowWaterSolution` on an open neighborhood $\Omega$ of
$(x(\sigma_0, \tau_0), t(\sigma_0, \tau_0))$, and $J(\sigma_0, \tau_0) =
\sigma_0((2 + \partial_\tau \varphi(\sigma_0, \tau_0))^2 -
(\partial_\sigma \varphi(\sigma_0, \tau_0))^2)$. -/
theorem swe_of_cg_linear_system {φ ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {σ₀ τ₀ : ℝ}
    (hU : IsOpen U) (hp₀ : (σ₀, τ₀) ∈ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U)
    (hσ₀ : 0 < σ₀)
    (hJ₀ : cgJacobian φ ψ σ₀ τ₀ ≠ 0) :
    ∃ (Ω V : Set (ℝ × ℝ)) (η u : ℝ → ℝ → ℝ),
      IsOpen Ω ∧ IsOpen V ∧
      (cgPhysicalX φ ψ σ₀ τ₀, cgPhysicalT φ σ₀ τ₀) ∈ Ω ∧
      (σ₀, τ₀) ∈ V ∧ V ⊆ U ∧
      IsCarrierGreenspanTransform η u φ ψ V ∧
      Ω ⊆ wetDomain η ∧
      IsShallowWaterSolution η u Ω ∧
      cgJacobian φ ψ σ₀ τ₀ =
        σ₀ * ((2 + curriedPartialY φ σ₀ τ₀) ^ 2 - (curriedPartialX φ σ₀ τ₀) ^ 2) := by
  let p₀ : ℝ × ℝ := (σ₀, τ₀)
  have hcont₀ : ContDiffAt ℝ 2 (cgToPhysical φ ψ) p₀ :=
    (((contDiffAt_fst.pow 2).sub (hψ p₀ hp₀)).add
      (((hφ p₀ hp₀).pow 2).div_const 2)).prodMk
      ((contDiffAt_const.mul contDiffAt_snd).add (hφ p₀ hp₀))
  obtain ⟨L, hf'⟩ := exists_hasFDerivAt_cgToPhysical
    ((hφ p₀ hp₀).differentiableAt two_ne_zero) ((hψ p₀ hp₀).differentiableAt two_ne_zero) hJ₀
  generalize he_def : hcont₀.toOpenPartialHomeomorph (cgToPhysical φ ψ) hf' (by decide) = e
  have he_coe : (e : ℝ × ℝ → ℝ × ℝ) = cgToPhysical φ ψ := by
    rw [← he_def]; exact hcont₀.toOpenPartialHomeomorph_coe hf' (by decide)
  have hp₀_src : p₀ ∈ e.source := by
    rw [← he_def]; exact hcont₀.mem_toOpenPartialHomeomorph_source hf' (by decide)
  have hq₀_tgt : cgToPhysical φ ψ p₀ ∈ e.target := by
    rw [← he_def]; exact hcont₀.image_mem_toOpenPartialHomeomorph_target hf' (by decide)
  have hsymm_c2 : ContDiffAt ℝ 2 e.symm (cgToPhysical φ ψ p₀) := by
    rw [← he_def]; exact hcont₀.to_localInverse hf' (by decide)
  obtain ⟨W₀, hW₀_nhds, hW₀_c1⟩ := hsymm_c2.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hW₀_nhds with ⟨W, hW_sub, hW_open, hq₀_W⟩
  let Upos : Set (ℝ × ℝ) := U ∩ {p | 0 < p.1}
  let Ω : Set (ℝ × ℝ) := (e.target ∩ e.symm ⁻¹' Upos) ∩ W
  have hΩ_open : IsOpen Ω :=
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target
      (hU.inter (isOpen_lt continuous_const continuous_fst))).inter hW_open
  have hq₀_Ω : cgToPhysical φ ψ p₀ ∈ Ω :=
    ⟨⟨hq₀_tgt, by rw [mem_preimage, ← he_coe, e.left_inv hp₀_src]; exact ⟨hp₀, hσ₀⟩⟩, hq₀_W⟩
  let V : Set (ℝ × ℝ) := e.source ∩ e ⁻¹' Ω
  have hV_open : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source hΩ_open
  have hp₀_V : p₀ ∈ V := ⟨hp₀_src, by rw [mem_preimage, he_coe]; exact hq₀_Ω⟩
  have hVU : V ⊆ U := by
    intro p ⟨hp_src, hp_pre⟩
    have hmem : e.symm (e p) ∈ Upos := hp_pre.1.2
    rw [e.left_inv hp_src] at hmem; exact hmem.1
  let η : ℝ → ℝ → ℝ := fun x t ↦ cgPhysicalEta φ ψ (e.symm (x, t)).1 (e.symm (x, t)).2
  let u : ℝ → ℝ → ℝ := fun x t ↦ cgPhysicalU φ (e.symm (x, t)).1 (e.symm (x, t)).2
  have hcg : IsCarrierGreenspanTransform η u φ ψ V := by
    intro p ⟨hp_src, _⟩
    have hsymm_inv : e.symm (cgToPhysical φ ψ p) = p := by
      rw [← congr_fun he_coe p]; exact e.left_inv hp_src
    have hu_eq : u (cgPhysicalX φ ψ p.1 p.2) (cgPhysicalT φ p.1 p.2) = φ p.1 p.2 :=
      congr_arg (fun z : ℝ × ℝ ↦ φ z.1 z.2) hsymm_inv
    have hη_eq : η (cgPhysicalX φ ψ p.1 p.2) (cgPhysicalT φ p.1 p.2) =
        ψ p.1 p.2 - φ p.1 p.2 ^ 2 / 2 :=
      congr_arg (fun z : ℝ × ℝ ↦ ψ z.1 z.2 - φ z.1 z.2 ^ 2 / 2) hsymm_inv
    refine ⟨hu_eq.symm, ?_, ?_, ?_⟩
    · rw [hu_eq, hη_eq]; ring
    · rw [hη_eq]; simp only [cgPhysicalX_apply]; ring
    · rw [hu_eq]; simp only [cgPhysicalT_apply]; ring
  have hΩ_wet : Ω ⊆ wetDomain η := by
    intro q ⟨⟨hq_tgt, hq_upos⟩, hq_W⟩
    have hp_V : e.symm q ∈ V :=
      ⟨e.map_target hq_tgt, by
        rw [mem_preimage, e.right_inv hq_tgt]; exact ⟨⟨hq_tgt, hq_upos⟩, hq_W⟩⟩
    have hq_cg : cgToPhysical φ ψ (e.symm q) = q := by rw [← he_coe]; exact e.right_inv hq_tgt
    obtain ⟨_, _, hdepth, _⟩ := hcg (e.symm q) hp_V
    have hx := congr_arg Prod.fst hq_cg
    have ht := congr_arg Prod.snd hq_cg
    simp only [cgToPhysical_apply] at hx ht
    rw [mem_wetDomain_iff, ← hx, ← ht, ← hdepth]
    exact sq_pos_of_pos hq_upos.2
  have hswe : IsShallowWaterSolution η u Ω := by
    intro q ⟨⟨hq_tgt, hq_upos⟩, hq_W⟩
    set p := e.symm q
    have hp_src : p ∈ e.source := e.map_target hq_tgt
    have hep_q : e p = q := e.right_inv hq_tgt
    have hp_V : p ∈ V :=
      ⟨hp_src, by rw [mem_preimage, hep_q]; exact ⟨⟨hq_tgt, hq_upos⟩, hq_W⟩⟩
    have hq_cg : cgToPhysical φ ψ p = q := by rw [← he_coe]; exact hep_q
    have hx : q.1 = cgPhysicalX φ ψ p.1 p.2 := (congr_arg Prod.fst hq_cg).symm
    have ht : q.2 = cgPhysicalT φ p.1 p.2 := (congr_arg Prod.snd hq_cg).symm
    have hdiff_symm : DifferentiableAt ℝ e.symm q :=
      ((hW₀_c1.mono hW_sub) q hq_W).contDiffAt (hW_open.mem_nhds hq_W) |>.differentiableAt
        one_ne_zero
    have hφ_p := (hφ p hq_upos.1).differentiableAt two_ne_zero
    have hψ_p := (hψ p hq_upos.1).differentiableAt two_ne_zero
    have hη_hod : DifferentiableAt ℝ (Function.uncurry (cgPhysicalEta φ ψ)) p := by
      have h1 : (Function.uncurry (cgPhysicalEta φ ψ)) =
          fun z : ℝ × ℝ ↦ Function.uncurry ψ z - Function.uncurry φ z ^ 2 / 2 := rfl
      rw [h1]; fun_prop
    have hη_diff : DifferentiableAt ℝ (Function.uncurry η) q := hη_hod.comp q hdiff_symm
    have hu_diff : DifferentiableAt ℝ (Function.uncurry u) q := hφ_p.comp q hdiff_symm
    have hJ_p : cgJacobian φ ψ p.1 p.2 ≠ 0 :=
      jacobian_ne_zero_of_left_inv he_coe hp_src hq_tgt hep_q hdiff_symm hφ_p hψ_p
    have hη_pt : DifferentiableAt ℝ (Function.uncurry η)
        (cgPhysicalX φ ψ p.1 p.2, cgPhysicalT φ p.1 p.2) := by rwa [← hx, ← ht]
    have hu_pt : DifferentiableAt ℝ (Function.uncurry u)
        (cgPhysicalX φ ψ p.1 p.2, cgPhysicalT φ p.1 p.2) := by rwa [← hx, ← ht]
    obtain ⟨hc1, hc2, hc3, hc4⟩ :=
      cg_cramer_identities (hV_open.mem_nhds hp_V) hcg hφ_p hψ_p hη_pt hu_pt
    obtain ⟨hψσ, hψτ⟩ := hsys p hq_upos.1
    obtain ⟨hφ_eq_u, _, hdepth_eq, _⟩ := hcg p hp_V
    set x := cgPhysicalX φ ψ p.1 p.2; set t := cgPhysicalT φ p.1 p.2
    set J := cgJacobian φ ψ p.1 p.2
    have hc1' : J * curriedPartialX u x t = 2 * curriedPartialX φ p.1 p.2 := hc1
    have hc2' : J * curriedPartialY u x t =
        (2 * p.1 - curriedPartialX ψ p.1 p.2) * curriedPartialY φ p.1 p.2 +
          curriedPartialY ψ p.1 p.2 * curriedPartialX φ p.1 p.2 := hc2
    have hc3' : J * (1 + curriedPartialX η x t) = 2 * p.1 * (2 + curriedPartialY φ p.1 p.2) := hc3
    have hc4' : J * curriedPartialY η x t =
        2 * p.1 * (curriedPartialY ψ p.1 p.2 - u x t * curriedPartialY φ p.1 p.2) := hc4
    have hJ_eq' : J = (2 * p.1 - curriedPartialX ψ p.1 p.2) * (2 + curriedPartialY φ p.1 p.2) +
        (2 * φ p.1 p.2 + curriedPartialY ψ p.1 p.2) * curriedPartialX φ p.1 p.2 :=
      cgJacobian_eq hφ_p hψ_p
    refine ⟨WaterWave.differentiableAt_slice_left hη_diff,
      WaterWave.differentiableAt_slice_right hη_diff,
      WaterWave.differentiableAt_slice_left hu_diff,
      WaterWave.differentiableAt_slice_right hu_diff, ?_, ?_⟩
    · rw [hx, ht]
      have hmul : J * (curriedPartialY η x t + (x + η x t) * curriedPartialX u x t +
          (1 + curriedPartialX η x t) * u x t) = 0 := by
        have halg : J * (curriedPartialY η x t + (x + η x t) * curriedPartialX u x t +
            (1 + curriedPartialX η x t) * u x t) =
            J * curriedPartialY η x t + (x + η x t) * (J * curriedPartialX u x t) +
              u x t * (J * (1 + curriedPartialX η x t)) := by ring
        rw [halg, hc4', hc1', hc3', ← hdepth_eq, ← hφ_eq_u, hψτ]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hJ_p
    · rw [hx, ht]
      have hmul : J * (curriedPartialY u x t + u x t * curriedPartialX u x t +
          curriedPartialX η x t) = 0 := by
        have halg : J * (curriedPartialY u x t + u x t * curriedPartialX u x t +
            curriedPartialX η x t) =
            J * curriedPartialY u x t + u x t * (J * curriedPartialX u x t) +
              J * (1 + curriedPartialX η x t) - J := by ring
        rw [halg, hc2', hc1', hc3', hJ_eq', ← hφ_eq_u, hψσ]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hJ_p
  exact ⟨Ω, V, η, u, hΩ_open, hV_open, hq₀_Ω, hp₀_V, hVU, hcg, hΩ_wet, hswe,
    cgJacobian_eq_of_isLinearCGSystem
      ((hφ p₀ hp₀).differentiableAt two_ne_zero) ((hψ p₀ hp₀).differentiableAt two_ne_zero)
      (hsys p₀ hp₀).1 (hsys p₀ hp₀).2⟩

end ConverseSynthesis

/-! ### Continuity Extension of the Hodograph Correspondence up to the Shoreline -/

section ClosureExtension

/-- Monotonicity of `IsCarrierGreenspanTransform` under subset inclusion. -/
theorem isCarrierGreenspanTransform_mono {η u φ ψ : ℝ → ℝ → ℝ} {V W : Set (ℝ × ℝ)}
    (hWV : W ⊆ V) (hcg : IsCarrierGreenspanTransform η u φ ψ V) :
    IsCarrierGreenspanTransform η u φ ψ W :=
  fun p hp ↦ hcg p (hWV hp)

/-- Continuity extension of `IsCarrierGreenspanTransform` from $V$ to any intermediate set $W$
with $V \subseteq W \subseteq \overline{V}$, provided $\varphi, \psi$ are continuous on $W$ and
$\eta, u$ are continuous on the image $(x, t)(W)$. This extends the hodograph relations from the
wet interior $\sigma > 0$ up to boundary points on the moving shoreline $\sigma = 0$. -/
theorem isCarrierGreenspanTransform_of_subset_closure {η u φ ψ : ℝ → ℝ → ℝ}
    {V W : Set (ℝ × ℝ)}
    (hcg : IsCarrierGreenspanTransform η u φ ψ V)
    (hVW : V ⊆ W) (hW : W ⊆ closure V)
    (hφ : ContinuousOn (Function.uncurry φ) W)
    (hψ : ContinuousOn (Function.uncurry ψ) W)
    (hη : ContinuousOn (Function.uncurry η) (cgToPhysical φ ψ '' W))
    (hu : ContinuousOn (Function.uncurry u) (cgToPhysical φ ψ '' W)) :
    IsCarrierGreenspanTransform η u φ ψ W := by
  intro p hp
  have _ : (𝓝[V] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hW hp)
  have hmap : ContinuousWithinAt (cgToPhysical φ ψ) W p :=
    (((continuousWithinAt_fst.pow 2).sub (hψ p hp)).add
      (((hφ p hp).pow 2).div_const 2)).prodMk
      ((continuousWithinAt_const.mul continuousWithinAt_snd).add (hφ p hp))
  have hφV : Tendsto (Function.uncurry φ) (𝓝[V] p) (𝓝 (φ p.1 p.2)) := (hφ p hp).mono hVW
  have hψV : Tendsto (Function.uncurry ψ) (𝓝[V] p) (𝓝 (ψ p.1 p.2)) := (hψ p hp).mono hVW
  have huV : Tendsto (fun q ↦ u (cgPhysicalX φ ψ q.1 q.2) (cgPhysicalT φ q.1 q.2))
      (𝓝[V] p) (𝓝 (u (cgPhysicalX φ ψ p.1 p.2) (cgPhysicalT φ p.1 p.2))) :=
    ((hu (cgToPhysical φ ψ p) ⟨p, hp, rfl⟩).comp hmap (mapsTo_image _ _)).mono hVW
  have hηV : Tendsto (fun q ↦ η (cgPhysicalX φ ψ q.1 q.2) (cgPhysicalT φ q.1 q.2))
      (𝓝[V] p) (𝓝 (η (cgPhysicalX φ ψ p.1 p.2) (cgPhysicalT φ p.1 p.2))) :=
    ((hη (cgToPhysical φ ψ p) ⟨p, hp, rfl⟩).comp hmap (mapsTo_image _ _)).mono hVW
  have hφ_eq : φ p.1 p.2 = u (cgPhysicalX φ ψ p.1 p.2) (cgPhysicalT φ p.1 p.2) :=
    tendsto_nhds_unique
      (hφV.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ↦ (hcg q hq).1)) huV
  have hψ_eq : ψ p.1 p.2 = η (cgPhysicalX φ ψ p.1 p.2) (cgPhysicalT φ p.1 p.2) +
      u (cgPhysicalX φ ψ p.1 p.2) (cgPhysicalT φ p.1 p.2) ^ 2 / 2 :=
    tendsto_nhds_unique
      (hψV.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ↦ (hcg q hq).2.1))
      (hηV.add ((huV.pow 2).div_const 2))
  refine ⟨hφ_eq, hψ_eq, ?_, ?_⟩
  · have hη_eq : η (cgPhysicalX φ ψ p.1 p.2) (cgPhysicalT φ p.1 p.2) =
        ψ p.1 p.2 - φ p.1 p.2 ^ 2 / 2 := by rw [← hφ_eq] at hψ_eq; linarith
    rw [hη_eq]; simp only [cgPhysicalX_apply]; ring
  · rw [← hφ_eq]; simp only [cgPhysicalT_apply]; ring

/-- Continuity extension of `IsCarrierGreenspanTransform` from a domain $V$ to its closure
$\overline{V}$, extending the Carrier-Greenspan hodograph identities from the wet region
$\sigma > 0$ up to the moving shoreline $\sigma = 0$. -/
theorem isCarrierGreenspanTransform_closure {η u φ ψ : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hcg : IsCarrierGreenspanTransform η u φ ψ V)
    (hφ : ContinuousOn (Function.uncurry φ) (closure V))
    (hψ : ContinuousOn (Function.uncurry ψ) (closure V))
    (hη : ContinuousOn (Function.uncurry η) (cgToPhysical φ ψ '' closure V))
    (hu : ContinuousOn (Function.uncurry u) (cgToPhysical φ ψ '' closure V)) :
    IsCarrierGreenspanTransform η u φ ψ (closure V) :=
  isCarrierGreenspanTransform_of_subset_closure hcg subset_closure Subset.rfl hφ hψ hη hu

/-- Under continuous extension of `IsCarrierGreenspanTransform` to $\overline{V}$, any shoreline
point $(0, \tau) \in \overline{V}$ maps to a physical point of zero total water depth. -/
theorem cg_shoreline_at_sigma_zero_of_closure {η u φ ψ : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)} {τ : ℝ}
    (hcg : IsCarrierGreenspanTransform η u φ ψ V)
    (hφ : ContinuousOn (Function.uncurry φ) (closure V))
    (hψ : ContinuousOn (Function.uncurry ψ) (closure V))
    (hη : ContinuousOn (Function.uncurry η) (cgToPhysical φ ψ '' closure V))
    (hu : ContinuousOn (Function.uncurry u) (cgToPhysical φ ψ '' closure V))
    (h0 : (0, τ) ∈ closure V) :
    totalDepth η (cgPhysicalX φ ψ 0 τ) (cgPhysicalT φ 0 τ) = 0 :=
  cg_shoreline_at_sigma_zero (isCarrierGreenspanTransform_closure hcg hφ hψ hη hu) h0

end ClosureExtension

/-! ### Transformed Initial Curve and Zero-Initial-Velocity Specialization -/

section InitialCurve

/-- Implicit initial profile relation $\gamma(\sigma) + \eta_0(\gamma(\sigma)) = \sigma^2$ for
$\sigma \in S$ relating physical offshore coordinate $x = \gamma(\sigma)$ to the hodograph
coordinate $\sigma$. -/
def IsInitialProfileMap (η₀ γ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ σ ∈ S, γ σ + η₀ (γ σ) = σ ^ 2

/-- Transformed initial curve $\Gamma = \{(\sigma, -u_0(\gamma(\sigma))/2) : \sigma \in S\}$ in
the Carrier-Greenspan $(\sigma, \tau)$ hodograph plane. -/
def cgInitialCurve (u₀ γ : ℝ → ℝ) (S : Set ℝ) : Set (ℝ × ℝ) :=
  (fun σ ↦ (σ, -u₀ (γ σ) / 2)) '' S

/-- Initial hodograph velocity potential $\varphi_0(\sigma) = u_0(\gamma(\sigma))$ along
$\Gamma$. -/
def cgInitialPhi (u₀ γ : ℝ → ℝ) (σ : ℝ) : ℝ := u₀ (γ σ)

/-- Initial hodograph wave-energy potential
$\psi_0(\sigma) = \eta_0(\gamma(\sigma)) + \frac{1}{2}u_0(\gamma(\sigma))^2$ along $\Gamma$. -/
def cgInitialPsi (η₀ u₀ γ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  η₀ (γ σ) + u₀ (γ σ) ^ 2 / 2

/-- Transformed initial data predicate on $\Gamma$: $\varphi|_{\Gamma} = \varphi_0(\sigma)$ and
$\psi|_{\Gamma} = \psi_0(\sigma)$ for all $\sigma \in S$. -/
def HasCGInitialData (φ ψ : ℝ → ℝ → ℝ) (η₀ u₀ γ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ σ ∈ S,
    φ σ (-u₀ (γ σ) / 2) = cgInitialPhi u₀ γ σ ∧
    ψ σ (-u₀ (γ σ) / 2) = cgInitialPsi η₀ u₀ γ σ

/-- Evaluating $(x(\sigma, \tau), t(\sigma, \tau))$ along $\Gamma$ under `HasCGInitialData` and
`IsInitialProfileMap` recovers $(\gamma(\sigma), 0)$. -/
theorem cgToPhysical_on_initialCurve {φ ψ : ℝ → ℝ → ℝ} {η₀ u₀ γ : ℝ → ℝ} {S : Set ℝ}
    (hγ : IsInitialProfileMap η₀ γ S) (hic : HasCGInitialData φ ψ η₀ u₀ γ S)
    {σ : ℝ} (hσ : σ ∈ S) :
    cgPhysicalX φ ψ σ (-u₀ (γ σ) / 2) = γ σ ∧
      cgPhysicalT φ σ (-u₀ (γ σ) / 2) = 0 := by
  obtain ⟨hφ0, hψ0⟩ := hic σ hσ
  have hprof := hγ σ hσ
  simp only [cgPhysicalX_apply, cgPhysicalT_apply, hφ0, hψ0, cgInitialPhi, cgInitialPsi]
  constructor <;> linarith

/-- Under `HasStandardInitialData` and `IsInitialProfileMap`, the physical-to-hodograph map
`physicalToCG` maps the physical initial point $(\gamma(\sigma), 0)$ to
$(\sigma, -u_0(\gamma(\sigma))/2) \in \Gamma$ whenever $\sigma \ge 0$. -/
theorem physicalToCG_on_initialLine {η u : ℝ → ℝ → ℝ} {η₀ u₀ γ : ℝ → ℝ} {I S : Set ℝ}
    (hγ : IsInitialProfileMap η₀ γ S)
    (hic : HasStandardInitialData η u η₀ u₀ I)
    (hγI : ∀ σ ∈ S, γ σ ∈ I)
    {σ : ℝ} (hσ : σ ∈ S) (hσ_nn : 0 ≤ σ) :
    physicalToCG η u (γ σ, 0) = (σ, -u₀ (γ σ) / 2) := by
  obtain ⟨hη0, hu0⟩ := hic (γ σ) (hγI σ hσ)
  have hprof : γ σ + η₀ (γ σ) = σ ^ 2 := hγ σ hσ
  simp only [physicalToCG_apply, hη0, hu0, hprof, Real.sqrt_sq hσ_nn, zero_sub]

/-- Under `HasStandardInitialData` and `IsInitialProfileMap` with $\sigma \ge 0$ on $S$, the
image of $\{(\gamma(\sigma), 0) : \sigma \in S\}$ under `physicalToCG` is precisely the
transformed initial curve $\Gamma$. -/
theorem physicalToCG_image_initialLine {η u : ℝ → ℝ → ℝ} {η₀ u₀ γ : ℝ → ℝ} {I S : Set ℝ}
    (hσ_nn : ∀ σ ∈ S, 0 ≤ σ)
    (hγ : IsInitialProfileMap η₀ γ S)
    (hic : HasStandardInitialData η u η₀ u₀ I)
    (hγI : ∀ σ ∈ S, γ σ ∈ I) :
    physicalToCG η u '' ((fun σ ↦ (γ σ, 0)) '' S) = cgInitialCurve u₀ γ S := by
  ext p
  simp only [mem_image, cgInitialCurve]
  constructor
  · rintro ⟨q, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ, hσ, (physicalToCG_on_initialLine hγ hic hγI hσ (hσ_nn σ hσ)).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨(γ σ, 0), ⟨σ, hσ, rfl⟩, physicalToCG_on_initialLine hγ hic hγI hσ (hσ_nn σ hσ)⟩

/-- Forward transfer of standard initial conditions at $t = 0$ (`HasStandardInitialData`) to
hodograph initial conditions along $\Gamma$ (`HasCGInitialData`) directly from the initial
profile relation `IsInitialProfileMap` and physical-to-hodograph Carrier-Greenspan evaluation
at $t = 0$. -/
theorem hasCGInitialData_of_standardInitialData {η u φ ψ : ℝ → ℝ → ℝ} {η₀ u₀ γ : ℝ → ℝ}
    {I S : Set ℝ}
    (hσ_nn : ∀ σ ∈ S, 0 ≤ σ)
    (hγ : IsInitialProfileMap η₀ γ S)
    (hic : HasStandardInitialData η u η₀ u₀ I)
    (hγI : ∀ σ ∈ S, γ σ ∈ I)
    (hphys_cg : ∀ σ ∈ S,
      0 ≤ γ σ + η (γ σ) 0 ∧
      let s := Real.sqrt (γ σ + η (γ σ) 0)
      let τ := (0 - u (γ σ) 0) / 2
      φ s τ = u (γ σ) 0 ∧ ψ s τ = η (γ σ) 0 + u (γ σ) 0 ^ 2 / 2) :
    HasCGInitialData φ ψ η₀ u₀ γ S := by
  intro σ hσ
  obtain ⟨hη0, hu0⟩ := hic (γ σ) (hγI σ hσ)
  obtain ⟨_, hφ_eq, hψ_eq⟩ := hphys_cg σ hσ
  have hs : Real.sqrt (γ σ + η (γ σ) 0) = σ := by
    rw [hη0, hγ σ hσ, Real.sqrt_sq (hσ_nn σ hσ)]
  have hτ : (0 - u (γ σ) 0) / 2 = -u₀ (γ σ) / 2 := by rw [hu0, zero_sub]
  rw [hs, hτ, hu0] at hφ_eq
  rw [hs, hτ, hη0, hu0] at hψ_eq
  exact ⟨hφ_eq, hψ_eq⟩

/-- Forward transfer of standard initial conditions at $t = 0$ to `HasCGInitialData` along
$\Gamma$ under `IsPhysicalCGTransform` on the parameterized physical initial line
$\{(\gamma(\sigma), 0) : \sigma \in S\}$. -/
theorem hasCGInitialData_of_physicalCGTransform {η u φ ψ : ℝ → ℝ → ℝ} {η₀ u₀ γ : ℝ → ℝ}
    {I S : Set ℝ}
    (hσ_nn : ∀ σ ∈ S, 0 ≤ σ)
    (hγ : IsInitialProfileMap η₀ γ S)
    (hic : HasStandardInitialData η u η₀ u₀ I)
    (hγI : ∀ σ ∈ S, γ σ ∈ I)
    (hphys : IsPhysicalCGTransform η u φ ψ ((fun σ ↦ (γ σ, 0)) '' S)) :
    HasCGInitialData φ ψ η₀ u₀ γ S :=
  hasCGInitialData_of_standardInitialData hσ_nn hγ hic hγI fun σ hσ ↦
    hphys (γ σ, 0) ⟨σ, hσ, rfl⟩

/-- Forward transfer of standard initial conditions at $t = 0$ to `HasCGInitialData` along
$\Gamma$ when `IsCarrierGreenspanTransform` holds on a domain containing $\Gamma$ and
`cgToPhysical` maps $\Gamma$ onto $\{(\gamma(\sigma), 0) : \sigma \in S\}$. -/
theorem hasCGInitialData_of_cgToPhysical {η u φ ψ : ℝ → ℝ → ℝ} {η₀ u₀ γ : ℝ → ℝ}
    {I S : Set ℝ} {U : Set (ℝ × ℝ)}
    (hic : HasStandardInitialData η u η₀ u₀ I)
    (hcg : IsCarrierGreenspanTransform η u φ ψ U)
    (hγI : ∀ σ ∈ S, γ σ ∈ I)
    (hΓU : cgInitialCurve u₀ γ S ⊆ U)
    (hmap : ∀ σ ∈ S,
      cgPhysicalX φ ψ σ (-u₀ (γ σ) / 2) = γ σ ∧
      cgPhysicalT φ σ (-u₀ (γ σ) / 2) = 0) :
    HasCGInitialData φ ψ η₀ u₀ γ S := by
  intro σ hσ
  obtain ⟨hφ, hψ, _, _⟩ := hcg (σ, -u₀ (γ σ) / 2) (hΓU ⟨σ, hσ, rfl⟩)
  obtain ⟨hx, ht⟩ := hmap σ hσ
  obtain ⟨hη0, hu0⟩ := hic (γ σ) (hγI σ hσ)
  rw [hx, ht] at hφ hψ
  simp only [cgInitialPhi, cgInitialPsi]
  exact ⟨hφ.trans hu0, hψ.trans (by rw [hη0, hu0])⟩

/-- When the initial velocity vanishes identically ($u_0 \equiv 0$), the initial curve $\Gamma$
reduces to the vertical segment $\{(\sigma, 0) : \sigma \in S\}$. -/
theorem cgInitialCurve_of_zero_velocity {u₀ γ : ℝ → ℝ} (hu₀ : ∀ x, u₀ x = 0) (S : Set ℝ) :
    cgInitialCurve u₀ γ S = (fun σ ↦ (σ, 0)) '' S := by
  ext ⟨σ, τ⟩; simp [cgInitialCurve, hu₀]

/-- When $u_0 \equiv 0$, the initial hodograph potential $\varphi_0(\sigma)$ vanishes
identically. -/
theorem cgInitialPhi_of_zero_velocity {u₀ γ : ℝ → ℝ} (hu₀ : ∀ x, u₀ x = 0) (σ : ℝ) :
    cgInitialPhi u₀ γ σ = 0 := by
  simp [cgInitialPhi, hu₀]

/-- When $u_0 \equiv 0$, the initial wave-energy potential $\psi_0(\sigma)$ simplifies to
$\eta_0(\gamma(\sigma))$. -/
theorem cgInitialPsi_of_zero_velocity {η₀ u₀ γ : ℝ → ℝ} (hu₀ : ∀ x, u₀ x = 0) (σ : ℝ) :
    cgInitialPsi η₀ u₀ γ σ = η₀ (γ σ) := by
  simp [cgInitialPsi, hu₀]

/-- Zero-initial-velocity specialization of the hodograph initial conditions: when $u_0 \equiv 0$,
`HasCGInitialData` reduces to $\varphi(\sigma, 0) = 0$ and
$\psi(\sigma, 0) = \eta_0(\gamma(\sigma))$ for all $\sigma \in S$. -/
theorem hasCGInitialData_of_zero_velocity {φ ψ : ℝ → ℝ → ℝ} {η₀ u₀ γ : ℝ → ℝ} {S : Set ℝ}
    (hu₀ : ∀ x, u₀ x = 0) :
    HasCGInitialData φ ψ η₀ u₀ γ S ↔
      ∀ σ ∈ S, φ σ 0 = 0 ∧ ψ σ 0 = η₀ (γ σ) := by
  simp [HasCGInitialData, cgInitialPhi, cgInitialPsi, hu₀]

/-- Exact quadratic velocity potential $\varphi(\sigma, \tau) = a\tau$ solving the linear
Carrier-Greenspan system together with `quadCGPsi`. -/
def quadCGPhi (a _ τ : ℝ) : ℝ := a * τ

/-- Exact quadratic wave-energy potential $\psi(\sigma, \tau) = -\frac{a}{2}\sigma^2 - a\tau^2 + e$
solving the linear Carrier-Greenspan system and cylindrical wave equation. -/
def quadCGPsi (a e σ τ : ℝ) : ℝ := -(a / 2) * σ ^ 2 - a * τ ^ 2 + e

/-- `(quadCGPhi a, quadCGPsi a e)` is a global solution of `IsLinearCGSystem` on $\mathbb{R}^2$. -/
theorem isLinearCGSystem_quadCG (a e : ℝ) :
    IsLinearCGSystem (quadCGPhi a) (quadCGPsi a e) Set.univ := by
  intro ⟨σ, τ⟩ _
  have hψσ : HasDerivAt (fun σ' ↦ quadCGPsi a e σ' τ) (-a * σ) σ := by
    convert ((hasDerivAt_pow 2 σ).const_mul (-(a / 2))).add_const (-a * τ ^ 2 + e) using 1
    · funext σ'; dsimp [quadCGPsi]; ring
    · simp; ring
  have hψτ : HasDerivAt (fun τ' ↦ quadCGPsi a e σ τ') (-2 * a * τ) τ := by
    convert ((hasDerivAt_const τ (-(a / 2) * σ ^ 2)).sub
      ((hasDerivAt_pow 2 τ).const_mul a)).add_const e using 1
    · funext τ'; dsimp [quadCGPsi]
    · simp; ring
  have hφσ : HasDerivAt (fun σ' ↦ quadCGPhi a σ' τ) 0 σ := hasDerivAt_const σ (a * τ)
  have hφτ : HasDerivAt (fun τ' ↦ quadCGPhi a σ τ') a τ := by
    convert (hasDerivAt_id τ).const_mul a using 1
    · funext τ'; dsimp [quadCGPhi]
    · ring
  simp only [curriedPartialX_apply, curriedPartialY_apply, hψσ.deriv, hψτ.deriv, hφσ.deriv,
    hφτ.deriv]
  dsimp [quadCGPhi]
  constructor <;> ring

/-- `quadCGPsi a e` satisfies `IsCylindricalWaveSolution` on $\{\sigma > 0\}$. -/
theorem isCylindricalWaveSolution_quadCG (a e : ℝ) :
    IsCylindricalWaveSolution (quadCGPsi a e) {p : ℝ × ℝ | 0 < p.1} := by
  refine cg_wave_equation (isOpen_lt continuous_const continuous_fst) (fun _ hp ↦ hp) ?_
    (fun p _ ↦ isLinearCGSystem_quadCG a e p trivial)
  intro p _
  have h1 : (Function.uncurry (quadCGPhi a)) = fun q : ℝ × ℝ ↦ a * q.2 := rfl
  rw [h1]
  exact contDiffAt_const.mul contDiffAt_snd

end InitialCurve

end Papers.arxiv_2304_04975
