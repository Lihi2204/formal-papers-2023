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

public import Papers.arxiv_2305_11799.ConstantWidthEquality

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Neumann Eigenvalue Estimates for Domains of Constant Width

Formalizes Section 4 (*Domains of constant width*) of Corentin Léna and Jonathan Rohleder,
*"Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant width"*
(`arXiv:2305.11799v4`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.theorem_constant_width_bounds`,
  `theorem_constant_width_eq_lambdaMinus_iff`, `theorem_constant_width_eq_min_iff`: Theorem 4.2
  (`thm:constantWidth`) giving `μ₂(D) ≤ λ₋(D)`, `μ₃(D) ≤ λ₊(D)`, the minimum bound, and the
  arithmetic-mean bound, with equality characterizing rectangles.
* `Papers.arxiv_2305_11799.exampleDomain`, `example_domain_estimates`: Example 4.3 showing that
  `π² / ℓ²` can exceed the equal-area square eigenvalue `π² / (ℓ d)`.
* `Papers.arxiv_2305_11799.corollary_long`: Corollary 4.4 (`cor:Long`), `μ₂(D) ≤ π² / ℓ²` for
  `d ≤ ℓ`, with equality iff `D` is a rectangle.
* `Papers.arxiv_2305_11799.proposition_non_convex_class`: Proposition 4.5 (`prop:NonConvexClass`),
  strict Laugesen–Siudeja inequality `L(D)² μ₂(D) < 16 π²` on the class `A_ρ` (`ρ ∈ (0, 1)`).
* `Papers.arxiv_2305_11799.constantWidth_convex_iff_affine`, `remark18_counterexample`:
  characterization of convexity for constant-width domains (iff `g` is affine on `[0, ℓ]`) and
  counterexample to Remark 4.6's claim that rectangles are the only convex domains in `A_ρ`.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2305.11799v4`):
Theorem 4.2 (`\label{thm:constantWidth}`, `main.tex:798-817`), Example 4.3 (`main.tex:886-905`),
Corollary 4.4 (`\label{cor:Long}`, `main.tex:910-916`), and Proposition 4.5
(`\label{prop:NonConvexClass}`, `main.tex:920-927`).

## Formalization notes

Refutes the convexity claim at `main.tex:796` and Remark 4.6 (`main.tex:929-930`) via
`remark18_counterexample` (`D ∈ classA_rho (1 / 2)` convex and non-rectangular), and establishes
the sharp repair `constantWidth_convex_iff_affine` (see `Papers/arxiv_2305_11799/README.md`,
`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE NeumannSpectrum
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

/-! ### Theorem 4.2: Eigenvalue Bounds and Equality Characterization -/

section Theorem4_2

private theorem cw_rectangle_values {D : ConstantWidthDomain} (hrect : D.IsRectangle) :
    mu2 D.toOpens = min (Real.pi ^ 2 / D.ℓ ^ 2) (Real.pi ^ 2 / D.d ^ 2) ∧
      (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) = D.ℓ ∧
      (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) = 0 := by
  rw [ConstantWidthDomain.isRectangle_iff] at hrect
  have hder0 : ∀ x ∈ Ioo 0 D.ℓ, deriv D.g x = 0 := fun x hx ↦ by
    have heq : EqOn D.g (fun _ ↦ D.g 0) (Ioo 0 D.ℓ) := fun z hz ↦ hrect z (Ioo_subset_Icc_self hz)
    have hconst : derivWithin (fun _ : ℝ ↦ D.g 0) (Ioo 0 D.ℓ) x = 0 :=
      (hasDerivWithinAt_const x (Ioo 0 D.ℓ) (D.g 0)).derivWithin
        (isOpen_Ioo.uniqueDiffWithinAt hx)
    have hd_within : derivWithin D.g (Ioo 0 D.ℓ) x = 0 := by
      rw [derivWithin_congr heq (heq hx), hconst]
    rwa [derivWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)] at hd_within
  have hint1 : (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) = D.ℓ := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc 0 D.ℓ → 1 + deriv D.g x ^ 2 = 1 := by
      rw [uIoc_of_le D.ℓ_pos.le]; filter_upwards [volume.ae_ne D.ℓ] with x hxl hx
      rw [hder0 x ⟨hx.1, lt_of_le_of_ne hx.2 hxl⟩]; ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one]
  have hint2 : (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) = 0 := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc 0 D.ℓ →
        deriv D.g x * Real.sin (Real.pi * x / D.ℓ) = 0 := by
      rw [uIoc_of_le D.ℓ_pos.le]; filter_upwards [volume.ae_ne D.ℓ] with x hxl hx
      rw [hder0 x ⟨hx.1, lt_of_le_of_ne hx.2 hxl⟩, zero_mul]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  refine ⟨?_, hint1, hint2⟩
  let e : E2 ≃ᵃⁱ[ℝ] E2 := AffineIsometryEquiv.constVAdd ℝ E2 !₂[0, D.g 0]
  have hmap : TauCeti.PDE.mapOpen e (NeumannSpectrum.rectangleOpen 0 D.ℓ 0 D.d) = D.toOpens := by
    ext z
    rw [TauCeti.PDE.coe_mapOpen, GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff,
      NeumannSpectrum.coe_rectangleOpen]
    simp only [e, AffineIsometryEquiv.coe_constVAdd, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hw0, hw0', hw1, hw1'⟩, rfl⟩
      have hw_0 : (!₂[0, D.g 0] +ᵥ w) 0 = w 0 := by simp
      have hw_1 : (!₂[0, D.g 0] +ᵥ w) 1 = D.g 0 + w 1 := by simp
      rw [hw_0, hw_1]; have hg_eq := hrect (w 0) ⟨hw0.le, hw0'.le⟩
      have hh_eq := D.h_eq (w 0) ⟨hw0.le, hw0'.le⟩; exact ⟨hw0, hw0', by linarith, by linarith⟩
    · rintro ⟨hz0, hz0', hgz, hhz⟩
      have hg_eq := hrect (z 0) ⟨hz0.le, hz0'.le⟩; have hh_eq := D.h_eq (z 0) ⟨hz0.le, hz0'.le⟩
      refine ⟨!₂[z 0, z 1 - D.g 0], ⟨hz0, hz0', by simp; linarith, by simp; linarith⟩, ?_⟩
      ext i; fin_cases i <;> simp
  rw [mu2_apply, ← hmap, TauCeti.PDE.neumannEigenvalue_mapOpen]
  rcases le_total D.ℓ D.d with hle | hle
  · rw [NeumannSpectrum.neumannEigenvalue_rectangleOpen_one D.ℓ_pos D.d_pos (by linarith),
      sub_zero, min_eq_right]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos D.ℓ_pos)
      (pow_le_pow_left₀ D.ℓ_pos.le hle 2)
  · have hswap : TauCeti.PDE.neumannEigenvalue (NeumannSpectrum.rectangleOpen 0 D.ℓ 0 D.d) 1 =
        TauCeti.PDE.neumannEigenvalue (NeumannSpectrum.rectangleOpen 0 D.d 0 D.ℓ) 1 := by
      let sw : E2 ≃ₗᵢ[ℝ] E2 :=
        { toFun := fun x ↦ !₂[x 1, x 0]
          invFun := fun x ↦ !₂[x 1, x 0]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
          left_inv := fun _ ↦ by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
          right_inv := fun _ ↦ by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
          norm_map' := fun x ↦ by
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two,
              add_comm]; rfl }
      have hr : NeumannSpectrum.rectangleOpen 0 D.ℓ 0 D.d =
          TauCeti.PDE.mapOpen sw.toAffineIsometryEquiv
            (NeumannSpectrum.rectangleOpen 0 D.d 0 D.ℓ) := by
        ext z; simp only [TauCeti.PDE.coe_mapOpen, NeumannSpectrum.mem_rectangleOpen_iff, mem_image,
          SetLike.mem_coe, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
        exact ⟨fun ⟨hz0, hz0', hz1, hz1'⟩ ↦ ⟨!₂[z 1, z 0], ⟨hz1, hz1', hz0, hz0'⟩, by
            apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl⟩,
          fun ⟨_, ⟨hy0, hy0', hy1, hy1'⟩, hz_eq⟩ ↦ by
            rw [← hz_eq]; exact ⟨hy1, hy1', hy0, hy0'⟩⟩
      rw [hr, TauCeti.PDE.neumannEigenvalue_mapOpen]
    rw [hswap, NeumannSpectrum.neumannEigenvalue_rectangleOpen_one D.d_pos D.ℓ_pos (by linarith),
      sub_zero, min_eq_left]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos D.d_pos)
      (pow_le_pow_left₀ D.d_pos.le hle 2)

private theorem cw_rayleigh_eq_of_abc (D : ConstantWidthDomain)
    (hA : IsUniformlyEllipticMatrix unitSquareOpen (pullbackMatrix (cwPhi D) (cwPsi D)))
    (hf : IsUniformlyBoundedPosWeight unitSquareOpen (pullbackWeight (cwPhi D) (cwPsi D)))
    {α β μ : ℝ}
    (hr : (Real.pi ^ 2 / 2) *
        ((D.d / D.ℓ) * α ^ 2 +
          2 * (-(4 / (Real.pi * D.ℓ)) *
            ∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) * α * β +
          ((1 / D.d) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) * β ^ 2) /
        ((D.ℓ * D.d / 2) * (α ^ 2 + β ^ 2)) = μ) :
    weightedDirichletBilin unitSquareOpen (pullbackMatrix (cwPhi D) (cwPsi D)) hA
        (cosTrial α β) (cosTrial α β) /
      weightedL2Bilin unitSquareOpen (pullbackWeight (cwPhi D) (cwPsi D)) hf
        (cosTrial α β) (cosTrial α β) = μ := by
  rw [cwCosTrial_weightedDirichlet, cwCosTrial_weightedL2, ← hr]
  ring

private theorem cw_elliptic (D : ConstantWidthDomain) :
    IsUniformlyEllipticMatrix unitSquareOpen (pullbackMatrix (cwPhi D) (cwPsi D)) := by
  obtain ⟨L₁, L₂, c₀, hc₀, hL₁, hL₂, hdet⟩ := cwPhi_bounds D
  exact isUniformlyEllipticMatrix_pullbackMatrix (cwPhi_contDiffOn D) (cwPsi_contDiffOn D)
    (cwPsi_mapsTo D) (cwPhi_rightInvOn D) hL₁ hL₂ hc₀ hdet

private theorem cw_posWeight (D : ConstantWidthDomain) :
    IsUniformlyBoundedPosWeight unitSquareOpen (pullbackWeight (cwPhi D) (cwPsi D)) := by
  obtain ⟨L₁, L₂, c₀, hc₀, hL₁, hL₂, hdet⟩ := cwPhi_bounds D
  exact isUniformlyBoundedPosWeight_pullbackWeight (cwPhi_contDiffOn D) (cwPsi_contDiffOn D)
    (cwPsi_mapsTo D) hL₁ hc₀ hdet

private theorem cw_unitSquare_vol_bounds :
    0 < volume (unitSquareOpen : Set E2) ∧ volume (unitSquareOpen : Set E2) < ⊤ := by
  rw [volume_unitSquareOpen_eq_one]
  exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

private theorem cw_mu2_eq_weighted (D : ConstantWidthDomain) :
    mu2 D.toOpens = weightedEigenvalue unitSquareOpen (pullbackMatrix (cwPhi D) (cwPsi D))
      (pullbackWeight (cwPhi D) (cwPsi D)) (cw_elliptic D) (cw_posWeight D) 1 := by
  obtain ⟨L₁, L₂, c₀, hc₀, hL₁, hL₂, hdet⟩ := cwPhi_bounds D
  rw [mu2_apply]
  exact neumannEigenvalue_eq_weightedEigenvalue (cwPhi_contDiffOn D) (cwPsi_contDiffOn D)
    (cwPhi_mapsTo D) (cwPsi_mapsTo D) (cwPhi_leftInvOn D) (cwPhi_rightInvOn D)
    hL₁ hL₂ hc₀ hdet 1

private theorem cw_eigenvalues_le (D : ConstantWidthDomain) :
    mu2 D.toOpens ≤ cwLambdaMinus D ∧ mu3 D.toOpens ≤ cwLambdaPlus D := by
  obtain ⟨L₁, L₂, c₀, hc₀, hL₁, hL₂, hdet⟩ := cwPhi_bounds D
  have hA := cw_elliptic D
  have hf := cw_posWeight D
  obtain ⟨hne, hfin⟩ := cw_unitSquare_vol_bounds
  obtain ⟨α₁, β₁, α₂, β₂, hne1, hne2, horth12, hM12, hr1, hr2⟩ := exists_cwEigenvectors D
  have hray1 := cw_rayleigh_eq_of_abc D hA hf hr1
  have hray2 := cw_rayleigh_eq_of_abc D hA hf hr2
  have ha12 :
      weightedDirichletBilin unitSquareOpen (pullbackMatrix (cwPhi D) (cwPsi D)) hA
        (cosTrial α₁ β₁) (cosTrial α₂ β₂) = 0 := by
    rw [cwCosTrial_weightedDirichlet, hM12, mul_zero]
  have hb12 :
      weightedL2Bilin unitSquareOpen (pullbackWeight (cwPhi D) (cwPsi D)) hf
        (cosTrial α₁ β₁) (cosTrial α₂ β₂) = 0 := by
    rw [cwCosTrial_weightedL2, horth12, mul_zero]
  have h12 := neumannEigenvalue_one_two_le_of_pullback_ortho_pair
    (cwPhi_contDiffOn D) (cwPsi_contDiffOn D) (cwPhi_mapsTo D) (cwPsi_mapsTo D)
    (cwPhi_leftInvOn D) (cwPhi_rightInvOn D) hL₁ hL₂ hc₀ hdet hne hfin
    (cwCosTrial_ne_zero hne1) (cwCosTrial_ne_zero hne2)
    (cwCosTrial_ortho_const D α₁ β₁) (cwCosTrial_ortho_const D α₂ β₂) ha12 hb12
    (by rw [hray1, hray2]; exact cwLambdaMinus_le_cwLambdaPlus D)
  rw [hray1, hray2] at h12
  exact ⟨by simpa [mu2_apply] using h12.1, by simpa [mu3_apply] using h12.2⟩

private theorem cw_mu2_le_pi_sq_div_ell_sq (D : ConstantWidthDomain) :
    mu2 D.toOpens ≤ Real.pi ^ 2 / D.ℓ ^ 2 := by
  have hA := cw_elliptic D
  have hf := cw_posWeight D
  obtain ⟨hne, hfin⟩ := cw_unitSquare_vol_bounds
  have h := weightedEigenvalue_one_le_rayleigh hA hf hne hfin
    (cwCosTrial_ne_zero (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 ≠ 0))
    (cwCosTrial_ortho_const D 1 0)
  have hd10 := cwCosTrial_weightedDirichlet D hA 1 0 1 0
  have hl10 := cwCosTrial_weightedL2 D hf 1 0 1 0
  rw [← cw_mu2_eq_weighted D, hd10, hl10] at h
  refine h.trans_eq ?_
  simp only [mul_one, mul_zero, add_zero]
  field_simp [D.ℓ_pos.ne', D.d_pos.ne']

private theorem cw_mu2_le_pi_sq_div_d_sq_ell (D : ConstantWidthDomain) :
    mu2 D.toOpens ≤
      (Real.pi ^ 2 / (D.d ^ 2 * D.ℓ)) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2) := by
  have hA := cw_elliptic D
  have hf := cw_posWeight D
  obtain ⟨hne, hfin⟩ := cw_unitSquare_vol_bounds
  have h := weightedEigenvalue_one_le_rayleigh hA hf hne hfin
    (cwCosTrial_ne_zero (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 ≠ 0))
    (cwCosTrial_ortho_const D 0 1)
  have hd01 := cwCosTrial_weightedDirichlet D hA 0 1 0 1
  have hl01 := cwCosTrial_weightedL2 D hf 0 1 0 1
  rw [← cw_mu2_eq_weighted D, hd01, hl01] at h
  refine h.trans_eq ?_
  simp only [mul_one, mul_zero, add_zero, zero_add]
  generalize (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) = I
  field_simp [D.ℓ_pos.ne', D.d_pos.ne']

/-- **Theorem 4.2 (`thm:constantWidth`, inequalities)** of `arXiv:2305.11799`: for every domain `D`
of constant width `d > 0` and length `ℓ > 0`,
* `μ₂(D) ≤ λ₋(D)` and `μ₃(D) ≤ λ₊(D)`,
* `μ₂(D) ≤ min { π² / ℓ², (π² / (d² ℓ)) ∫₀^ℓ (1 + g'(x)²) dx }`,
* `(μ₂(D) + μ₃(D)) / 2 ≤ (π² / 2) (1 / ℓ² + (1 / (ℓ d²)) ∫₀^ℓ (1 + g'(x)²) dx)`. -/
theorem theorem_constant_width_bounds (D : ConstantWidthDomain) :
    (mu2 D.toOpens ≤ cwLambdaMinus D ∧ mu3 D.toOpens ≤ cwLambdaPlus D) ∧
      mu2 D.toOpens ≤ min (Real.pi ^ 2 / D.ℓ ^ 2)
        ((Real.pi ^ 2 / (D.d ^ 2 * D.ℓ)) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) ∧
      (mu2 D.toOpens + mu3 D.toOpens) / 2 ≤
        (Real.pi ^ 2 / 2) *
          (1 / D.ℓ ^ 2 + (1 / (D.ℓ * D.d ^ 2)) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) := by
  have h12 := cw_eigenvalues_le D
  refine ⟨h12, le_min (cw_mu2_le_pi_sq_div_ell_sq D) (cw_mu2_le_pi_sq_div_d_sq_ell D), ?_⟩
  linarith [h12.1, h12.2, cwLambda_mean D]

/-- **Theorem 4.2 (`thm:constantWidth`, equality in `μ₂(D) ≤ λ₋(D)`)** of `arXiv:2305.11799`:
`μ₂(D) = λ₋(D)` if and only if `D` is a rectangle. -/
theorem theorem_constant_width_eq_lambdaMinus_iff (D : ConstantWidthDomain) :
    mu2 D.toOpens = cwLambdaMinus D ↔ D.IsRectangle := by
  have hℓ : D.ℓ ≠ 0 := D.ℓ_pos.ne'
  have hd : D.d ≠ 0 := D.d_pos.ne'
  constructor
  · intro heq
    have hA := cw_elliptic D
    have hf := cw_posWeight D
    obtain ⟨hne, hfin⟩ := cw_unitSquare_vol_bounds
    obtain ⟨α₁, β₁, _, _, hne1, _, _, _, hr1, _⟩ := exists_cwEigenvectors D
    have hray1 := cw_rayleigh_eq_of_abc D hA hf hr1
    have heig := mem_weightedGenEigenspace_of_rayleigh_eq_one hA hf
      hne hfin (cwCosTrial_ne_zero hne1) (cwCosTrial_ortho_const D α₁ β₁)
      (by rw [hray1, ← heq, cw_mu2_eq_weighted D])
    exact isRectangle_of_cosTrial_mem_genEigenspace D hA hf hne1 heig
  · intro hrect
    obtain ⟨hmu2, hint1, hint2⟩ := cw_rectangle_values hrect
    rw [hmu2, cwLambdaMinus_apply, hint1, hint2]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      Real.sqrt_sq_eq_abs]
    rcases le_total D.d D.ℓ with hle | hle
    · have hsub : D.d / D.ℓ - (1 / D.d) * D.ℓ ≤ 0 := by
        rw [sub_nonpos, one_div_mul_eq_div, div_le_div_iff₀ D.ℓ_pos D.d_pos]
        nlinarith [D.ℓ_pos, D.d_pos]
      rw [abs_of_nonpos hsub, min_eq_left
        (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos D.d_pos)
          (pow_le_pow_left₀ D.d_pos.le hle 2))]
      field_simp [hℓ, hd]; ring
    · have hsub : 0 ≤ D.d / D.ℓ - (1 / D.d) * D.ℓ := by
        rw [sub_nonneg, one_div_mul_eq_div, div_le_div_iff₀ D.d_pos D.ℓ_pos]
        nlinarith [D.ℓ_pos, D.d_pos]
      rw [abs_of_nonneg hsub, min_eq_right
        (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos D.ℓ_pos)
          (pow_le_pow_left₀ D.ℓ_pos.le hle 2))]
      field_simp [hℓ, hd]; ring

/-- **Theorem 4.2 (`thm:constantWidth`, equality in the minimum estimate)** of `arXiv:2305.11799`:
`μ₂(D) = min { π² / ℓ², (π² / (d² ℓ)) ∫₀^ℓ (1 + g'(x)²) dx }` if and only if `D` is a
rectangle. -/
theorem theorem_constant_width_eq_min_iff (D : ConstantWidthDomain) :
    mu2 D.toOpens = min (Real.pi ^ 2 / D.ℓ ^ 2)
        ((Real.pi ^ 2 / (D.d ^ 2 * D.ℓ)) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) ↔
      D.IsRectangle := by
  have hℓ : D.ℓ ≠ 0 := D.ℓ_pos.ne'
  have hd : D.d ≠ 0 := D.d_pos.ne'
  constructor
  · intro heq
    have hA := cw_elliptic D
    have hf := cw_posWeight D
    obtain ⟨hne, hfin⟩ := cw_unitSquare_vol_bounds
    have hweq := (cw_mu2_eq_weighted D).symm
    rcases le_total (Real.pi ^ 2 / D.ℓ ^ 2)
        ((Real.pi ^ 2 / (D.d ^ 2 * D.ℓ)) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) with
      hle | hle
    · rw [min_eq_left hle] at heq
      have hd10 := cwCosTrial_weightedDirichlet D hA 1 0 1 0
      have hl10 := cwCosTrial_weightedL2 D hf 1 0 1 0
      have heig := mem_weightedGenEigenspace_of_rayleigh_eq_one hA hf
        hne hfin (cwCosTrial_ne_zero (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 ≠ 0))
        (cwCosTrial_ortho_const D 1 0) (by
          rw [hd10, hl10, hweq, heq]
          simp only [mul_one, mul_zero, add_zero]
          field_simp [hℓ, hd])
      exact isRectangle_of_cosTrial_mem_genEigenspace D hA hf
        (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 ≠ 0) heig
    · rw [min_eq_right hle] at heq
      have hd01 := cwCosTrial_weightedDirichlet D hA 0 1 0 1
      have hl01 := cwCosTrial_weightedL2 D hf 0 1 0 1
      have heig := mem_weightedGenEigenspace_of_rayleigh_eq_one hA hf
        hne hfin (cwCosTrial_ne_zero (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 ≠ 0))
        (cwCosTrial_ortho_const D 0 1) (by
          rw [hd01, hl01, hweq, heq]
          simp only [mul_one, mul_zero, add_zero, zero_add]
          generalize (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) = I
          field_simp [hℓ, hd])
      exact isRectangle_of_cosTrial_mem_genEigenspace D hA hf
        (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 ≠ 0) heig
  · intro hrect
    obtain ⟨hmu2, hint1, _⟩ := cw_rectangle_values hrect
    rw [hmu2, hint1]; congr 1; field_simp [hℓ, hd]

end Theorem4_2

/-! ### Example 4.3, Corollary 4.4, Proposition 4.5, and Remark 4.6 -/

section ExamplesCorollariesAndRemark4_6

/-- **Example 4.3** of `arXiv:2305.11799`: the constant-width domain
`Ω_ε = { (x, y) : 0 < x < π, sin(x) - (π / 2 + ε) < y < sin(x) + (π / 2 + ε) }` of length
`ℓ = π` and vertical width `d = π + 2 ε` for `ε > 0`. -/
def exampleDomain (ε : ℝ) (hε : 0 < ε) : ConstantWidthDomain where
  ℓ := Real.pi
  ℓ_pos := Real.pi_pos
  g := fun x ↦ Real.sin x - (Real.pi / 2 + ε)
  h := fun x ↦ Real.sin x + (Real.pi / 2 + ε)
  g_contDiff := by fun_prop
  h_contDiff := by fun_prop
  width_pos := fun _ _ ↦ by linarith [Real.pi_pos, hε]
  d := Real.pi + 2 * ε
  d_pos := by linarith [Real.pi_pos, hε]
  h_eq := fun _ _ ↦ by ring

/-- **Example 4.3 (estimates)** of `arXiv:2305.11799`: for `ε > 0` small enough that
`(π + 2 ε)² < (3 / 2) π²`, the domain `Ω_ε = exampleDomain ε hε` has
* `∫₀^π g'(x) sin(x) dx = 0`,
* `∫₀^π (1 + g'(x)²) dx = 3 π / 2`,
* `λ₋(Ω_ε) = π² / π²` and `μ₂(Ω_ε) ≤ π² / π²`,
* while the equal-area square eigenvalue `π² / (π (π + 2 ε))` is strictly smaller than `π² / π²`. -/
theorem example_domain_estimates (ε : ℝ) (hε : 0 < ε)
    (hsmall : (Real.pi + 2 * ε) ^ 2 < (3 / 2) * Real.pi ^ 2) :
    (∫ x in (0 : ℝ)..Real.pi, deriv (exampleDomain ε hε).g x * Real.sin x = 0) ∧
      (∫ x in (0 : ℝ)..Real.pi, (1 + deriv (exampleDomain ε hε).g x ^ 2) = 3 * Real.pi / 2) ∧
      cwLambdaMinus (exampleDomain ε hε) = Real.pi ^ 2 / Real.pi ^ 2 ∧
      mu2 (exampleDomain ε hε).toOpens ≤ Real.pi ^ 2 / Real.pi ^ 2 ∧
      Real.pi ^ 2 / (Real.pi * (Real.pi + 2 * ε)) < Real.pi ^ 2 / Real.pi ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd_pos : 0 < Real.pi + 2 * ε := by linarith [Real.pi_pos, hε]
  have hg_der : ∀ x : ℝ, deriv (exampleDomain ε hε).g x = Real.cos x := fun x ↦
    HasDerivAt.deriv (by
      simpa [exampleDomain] using (Real.hasDerivAt_sin x).sub_const (Real.pi / 2 + ε))
  have hint1 : ∫ x in (0 : ℝ)..Real.pi, deriv (exampleDomain ε hε).g x * Real.sin x = 0 := by
    simp_rw [hg_der]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (((Real.hasDerivAt_sin x).pow 2).div_const (2 : ℝ)).congr_deriv
        (by simp only [Nat.add_one_sub_one, pow_one]; ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
    simp
  have hint2 : ∫ x in (0 : ℝ)..Real.pi, (1 + deriv (exampleDomain ε hε).g x ^ 2) =
      3 * Real.pi / 2 := by
    simp_rw [hg_der]
    have hrew : (fun x : ℝ ↦ 1 + Real.cos x ^ 2) =
        fun x ↦ (3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * x) := by
      ext x; linarith [Real.cos_two_mul x]
    have hint_cos2 : ∫ x in (0 : ℝ)..Real.pi, Real.cos (2 * x) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left Real.cos (by norm_num : (2 : ℝ) ≠ 0),
        integral_cos, mul_zero, Real.sin_zero, Real.sin_two_pi, sub_self, smul_zero]
    rw [hrew, intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 Real.pi)
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_cos2]
    simp only [smul_eq_mul, sub_zero, mul_zero, add_zero]; ring
  have hlm : cwLambdaMinus (exampleDomain ε hε) = Real.pi ^ 2 / Real.pi ^ 2 := by
    rw [cwLambdaMinus_apply]
    have hint1' : (∫ x in (0 : ℝ)..Real.pi,
        deriv (exampleDomain ε hε).g x * Real.sin (Real.pi * x / Real.pi)) = 0 := by
      simpa [mul_div_cancel_left₀ _ hpi] using hint1
    dsimp only [exampleDomain] at hint1' hint2 ⊢
    change (Real.pi ^ 2 / (2 * Real.pi * (Real.pi + 2 * ε))) *
      ((Real.pi + 2 * ε) / Real.pi + (1 / (Real.pi + 2 * ε)) * _ -
        Real.sqrt (((Real.pi + 2 * ε) / Real.pi - (1 / (Real.pi + 2 * ε)) * _) ^ 2 +
          (64 / (Real.pi ^ 2 * Real.pi ^ 2)) * _ ^ 2)) = _
    rw [hint1', hint2]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      Real.sqrt_sq_eq_abs]
    have hneg : (Real.pi + 2 * ε) / Real.pi - 1 / (Real.pi + 2 * ε) * (3 * Real.pi / 2) ≤ 0 := by
      rw [sub_nonpos, one_div, inv_mul_eq_div, div_le_div_iff₀ Real.pi_pos hd_pos]; nlinarith
    rw [abs_of_nonpos hneg]; field_simp [hpi, hd_pos.ne']; ring
  exact ⟨hint1, hint2, hlm,
    (theorem_constant_width_bounds (exampleDomain ε hε)).1.1.trans_eq hlm,
    div_lt_div_of_pos_left (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos Real.pi_pos)
      (by nlinarith [Real.pi_pos, hε])⟩

/-- **Corollary 4.4 (`cor:Long`)** of `arXiv:2305.11799`: if `D` is a domain of constant width
`d > 0` and length `ℓ ≥ d`, then `μ₂(D) ≤ π² / ℓ²`, with equality if and only if `D` is a
rectangle. -/
theorem corollary_long {D : ConstantWidthDomain} (hd : D.d ≤ D.ℓ) :
    mu2 D.toOpens ≤ Real.pi ^ 2 / D.ℓ ^ 2 ∧
      (mu2 D.toOpens = Real.pi ^ 2 / D.ℓ ^ 2 ↔ D.IsRectangle) := by
  have hℓ : D.ℓ ≠ 0 := D.ℓ_pos.ne'
  have hd_ne : D.d ≠ 0 := D.d_pos.ne'
  have hint_ge : D.ℓ ≤ ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 + derivWithin D.g (Icc 0 D.ℓ) x ^ 2) (Icc 0 D.ℓ) :=
      continuousOn_const.add
        ((D.g_contDiff.continuousOn_derivWithin (uniqueDiffOn_Icc D.ℓ_pos) le_rfl).pow 2)
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc 0 D.ℓ →
        1 + derivWithin D.g (Icc 0 D.ℓ) x ^ 2 = 1 + deriv D.g x ^ 2 := by
      rw [uIoc_of_le D.ℓ_pos.le]; filter_upwards [volume.ae_ne D.ℓ] with x hxl hx
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hxl))]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) D.ℓ_pos.le
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 D.ℓ)
      (hcont.intervalIntegrable_of_Icc D.ℓ_pos.le)
      fun x _ ↦ by linarith [sq_nonneg (derivWithin D.g (Icc 0 D.ℓ) x)]
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_congr_ae hae] at h1
  have hmin : min (Real.pi ^ 2 / D.ℓ ^ 2)
      ((Real.pi ^ 2 / (D.d ^ 2 * D.ℓ)) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) =
      Real.pi ^ 2 / D.ℓ ^ 2 := by
    refine min_eq_left ?_
    calc Real.pi ^ 2 / D.ℓ ^ 2
        ≤ Real.pi ^ 2 / D.d ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _)
            (sq_pos_of_pos D.d_pos) (pow_le_pow_left₀ D.d_pos.le hd 2)
      _ = (Real.pi ^ 2 / (D.d ^ 2 * D.ℓ)) * D.ℓ := by field_simp [hℓ, hd_ne]
      _ ≤ (Real.pi ^ 2 / (D.d ^ 2 * D.ℓ)) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2) :=
          mul_le_mul_of_nonneg_left hint_ge (by have := D.d_pos; have := D.ℓ_pos; positivity)
  have hb := (theorem_constant_width_bounds D).2.1
  have heq := theorem_constant_width_eq_min_iff D
  rw [hmin] at hb heq; exact ⟨hb, heq⟩

/-- **Proposition 4.5 (`prop:NonConvexClass`)** of `arXiv:2305.11799`: for every `ρ ∈ (0, 1)` and
every constant-width domain `D ∈ A_ρ`, `L(D)² μ₂(D) < 16 π²`. -/
theorem proposition_non_convex_class {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {D : ConstantWidthDomain} (hD : D ∈ classA_rho ρ) :
    planarPerimeter D.toOpens ^ 2 * mu2 D.toOpens < 16 * Real.pi ^ 2 := by
  rw [mem_classA_rho_iff] at hD
  have hℓ : D.ℓ ≠ 0 := D.ℓ_pos.ne'
  have hd_lt_ℓ : D.d < D.ℓ := (div_lt_one D.ℓ_pos).mp (hD.1.trans_lt hρ.2)
  have hmu2 := (corollary_long hd_lt_ℓ.le).1
  have hM_sq : 1 + (M_rho ρ) ^ 2 = (2 - ρ) ^ 2 := by
    rw [M_rho_apply, Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]; ring
  have h2ρ_nn : 0 ≤ 2 - ρ := by linarith [hρ.2]
  have hint_sqrt : (∫ x in (0 : ℝ)..D.ℓ, Real.sqrt (1 + deriv D.g x ^ 2)) ≤ D.ℓ * (2 - ρ) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.sqrt (1 + derivWithin D.g (Icc 0 D.ℓ) x ^ 2))
        (Icc 0 D.ℓ) :=
      (continuousOn_const.add
        ((D.g_contDiff.continuousOn_derivWithin (uniqueDiffOn_Icc D.ℓ_pos) le_rfl).pow 2)).sqrt
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc 0 D.ℓ →
        Real.sqrt (1 + deriv D.g x ^ 2) =
          Real.sqrt (1 + derivWithin D.g (Icc 0 D.ℓ) x ^ 2) := by
      rw [uIoc_of_le D.ℓ_pos.le]; filter_upwards [volume.ae_ne D.ℓ] with x hxl hx
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hxl))]
    have h1 : (∫ x in (0 : ℝ)..D.ℓ, Real.sqrt (1 + derivWithin D.g (Icc 0 D.ℓ) x ^ 2)) ≤
        ∫ _ in (0 : ℝ)..D.ℓ, (2 - ρ) := by
      refine intervalIntegral.integral_mono_on D.ℓ_pos.le
        (hcont.intervalIntegrable_of_Icc D.ℓ_pos.le)
        ((continuousOn_const (c := 2 - ρ)).intervalIntegrable_of_Icc D.ℓ_pos.le)
        fun x hx ↦ ?_
      rw [← Real.sqrt_sq h2ρ_nn]; refine Real.sqrt_le_sqrt ?_
      have hbd : |derivWithin D.g (Icc 0 D.ℓ) x| ≤ M_rho ρ := by
        have hcont_n :=
          (D.g_contDiff.continuousOn_derivWithin (uniqueDiffOn_Icc D.ℓ_pos) le_rfl).norm
        rcases eq_or_lt_of_le hx.1 with rfl | h0
        · have hne_bot : (𝓝[Ioo 0 D.ℓ] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo D.ℓ_pos.ne]; exact left_mem_Icc.mpr D.ℓ_pos.le)
          refine le_of_tendsto ((hcont_n 0 (left_mem_Icc.mpr D.ℓ_pos.le)).mono_left
            (nhdsWithin_mono 0 Ioo_subset_Icc_self)) ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
          exact hD.2 t (Ioo_subset_Icc_self ht)
        · rcases eq_or_lt_of_le hx.2 with rfl | h1
          · have hne_bot : (𝓝[Ioo 0 D.ℓ] D.ℓ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ioo D.ℓ_pos.ne]; exact right_mem_Icc.mpr D.ℓ_pos.le)
            refine le_of_tendsto ((hcont_n D.ℓ (right_mem_Icc.mpr D.ℓ_pos.le)).mono_left
              (nhdsWithin_mono D.ℓ Ioo_subset_Icc_self)) ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
            exact hD.2 t (Ioo_subset_Icc_self ht)
          · rw [derivWithin_of_mem_nhds (Icc_mem_nhds h0 h1)]; exact hD.2 x hx
      have hsq : derivWithin D.g (Icc 0 D.ℓ) x ^ 2 ≤ (M_rho ρ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      linarith
    rw [intervalIntegral.integral_congr_ae hae]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1; exact h1
  have hper_nn : 0 ≤ planarPerimeter D.toOpens := by
    rw [planarPerimeter_apply]; exact ENNReal.toReal_nonneg
  have hper_le : planarPerimeter D.toOpens ≤ 4 * D.ℓ := by
    rw [D.planarPerimeter_toOpens, ConstantWidthDomain.perimeterFormula_apply]
    have hd_le : D.d ≤ ρ * D.ℓ := (div_le_iff₀ D.ℓ_pos).mp hD.1
    linarith [D.ℓ_pos]
  have hle : planarPerimeter D.toOpens ^ 2 * mu2 D.toOpens ≤ 16 * Real.pi ^ 2 := by
    calc planarPerimeter D.toOpens ^ 2 * mu2 D.toOpens
        ≤ (4 * D.ℓ) ^ 2 * (Real.pi ^ 2 / D.ℓ ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ hper_nn hper_le 2) hmu2
            (by rw [mu2_apply]; exact TauCeti.PDE.neumannEigenvalue_nonneg _ _) (by positivity)
      _ = 16 * Real.pi ^ 2 := by field_simp [hℓ]; ring
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmu2_eq : mu2 D.toOpens = Real.pi ^ 2 / D.ℓ ^ 2 := by
    by_contra hne
    have hlt : mu2 D.toOpens < Real.pi ^ 2 / D.ℓ ^ 2 := lt_of_le_of_ne hmu2 hne
    have hstrict : planarPerimeter D.toOpens ^ 2 * mu2 D.toOpens < 16 * Real.pi ^ 2 := by
      calc planarPerimeter D.toOpens ^ 2 * mu2 D.toOpens
          ≤ (4 * D.ℓ) ^ 2 * mu2 D.toOpens :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hper_nn hper_le 2)
              (by rw [mu2_apply]; exact TauCeti.PDE.neumannEigenvalue_nonneg _ _)
        _ < (4 * D.ℓ) ^ 2 * (Real.pi ^ 2 / D.ℓ ^ 2) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = 16 * Real.pi ^ 2 := by field_simp [hℓ]; ring
    linarith
  have hrect : D.IsRectangle := (corollary_long hd_lt_ℓ.le).2.mp hmu2_eq
  rw [ConstantWidthDomain.isRectangle_iff] at hrect
  have hper_rect : planarPerimeter D.toOpens = 2 * D.d + 2 * D.ℓ := by
    rw [D.planarPerimeter_toOpens, ConstantWidthDomain.perimeterFormula_apply]
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc 0 D.ℓ → Real.sqrt (1 + deriv D.g x ^ 2) = 1 := by
      rw [uIoc_of_le D.ℓ_pos.le]; filter_upwards [volume.ae_ne D.ℓ] with x hxl hx
      have hx_oo : x ∈ Ioo 0 D.ℓ := ⟨hx.1, lt_of_le_of_ne hx.2 hxl⟩
      have hconst : derivWithin (fun _ : ℝ ↦ D.g 0) (Ioo 0 D.ℓ) x = 0 :=
        (hasDerivWithinAt_const x (Ioo 0 D.ℓ) (D.g 0)).derivWithin
          (isOpen_Ioo.uniqueDiffWithinAt hx_oo)
      have hd_within : derivWithin D.g (Ioo 0 D.ℓ) x = 0 := by
        have heqOn : EqOn D.g (fun _ ↦ D.g 0) (Ioo 0 D.ℓ) :=
          fun z hz ↦ hrect z (Ioo_subset_Icc_self hz)
        rw [derivWithin_congr heqOn (heqOn hx_oo), hconst]
      rw [derivWithin_of_mem_nhds (Ioo_mem_nhds hx_oo.1 hx_oo.2)] at hd_within; simp [hd_within]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one]
  rw [hper_rect, hmu2_eq] at heq
  have hstrict : (2 * D.d + 2 * D.ℓ) ^ 2 * (Real.pi ^ 2 / D.ℓ ^ 2) <
      (4 * D.ℓ) ^ 2 * (Real.pi ^ 2 / D.ℓ ^ 2) :=
    mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (by linarith [D.d_pos, D.ℓ_pos]) (by linarith) (by norm_num))
      (div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos D.ℓ_pos))
  have h16 : (4 * D.ℓ) ^ 2 * (Real.pi ^ 2 / D.ℓ ^ 2) = 16 * Real.pi ^ 2 := by field_simp [hℓ]; ring
  linarith

/-- **Convexity characterization for constant-width domains (Remark 4.6 repair)**: a domain `D` of
constant width is convex if and only if its lower profile `g` is affine on `[0, ℓ]` (in which
case `D` is a parallelogram, not necessarily a rectangle). -/
theorem constantWidth_convex_iff_affine (D : ConstantWidthDomain) :
    Convex ℝ (D.toOpens : Set E2) ↔ ∃ a b : ℝ, ∀ x ∈ Icc 0 D.ℓ, D.g x = a + b * x := by
  constructor
  · intro hconv
    let m : ℝ := (D.g D.ℓ - D.g 0) / D.ℓ
    refine ⟨D.g 0, m, fun x hx ↦ ?_⟩
    have hIoo : ∀ z ∈ Ioo 0 D.ℓ, D.g z = D.g 0 + m * z := by
      intro z hz
      let s : ℝ := z / D.ℓ
      have haff_eq : D.g 0 + m * z = (1 - s) * D.g 0 + s * D.g D.ℓ := by
        dsimp only [m, s]; field_simp [D.ℓ_pos.ne']; ring
      let δ₀ : ℝ := min (min z (D.ℓ - z)) (D.d / 2)
      have hδ₀ : 0 < δ₀ := lt_min (lt_min hz.1 (sub_pos.mpr hz.2)) (by linarith [D.d_pos])
      let δ : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 2)
      have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ div_pos hδ₀ (by positivity)
      have hδ_lt : ∀ n : ℕ, δ n < δ₀ :=
        fun n ↦ div_lt_self hδ₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hδ_le_z : ∀ n : ℕ, δ n < z :=
        fun n ↦ (hδ_lt n).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hδ_le_lz : ∀ n : ℕ, δ n < D.ℓ - z :=
        fun n ↦ (hδ_lt n).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hδ_le_d : ∀ n : ℕ, δ n < D.d / 2 :=
        fun n ↦ (hδ_lt n).trans_le (min_le_right _ _)
      have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let t : ℕ → ℝ := fun n ↦ (z - δ n) / (D.ℓ - 2 * δ n)
      have ht_tendsto : Tendsto t atTop (𝓝 s) :=
        Tendsto.div (by simpa using tendsto_const_nhds.sub hδ_tendsto)
          (by simpa using tendsto_const_nhds.sub (hδ_tendsto.const_mul 2)) D.ℓ_pos.ne'
      have hg_low : Tendsto (fun n : ℕ ↦ D.g (δ n)) atTop (𝓝 (D.g 0)) :=
        (D.g_contDiff.continuousOn.continuousWithinAt (left_mem_Icc.mpr D.ℓ_pos.le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto
            (Eventually.of_forall fun n ↦
              ⟨(hδ_pos n).le, by linarith [hδ_le_z n, hz.2]⟩))
      have hg_high : Tendsto (fun n : ℕ ↦ D.g (D.ℓ - δ n)) atTop (𝓝 (D.g D.ℓ)) :=
        (D.g_contDiff.continuousOn.continuousWithinAt (right_mem_Icc.mpr D.ℓ_pos.le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using tendsto_const_nhds.sub hδ_tendsto)
            (Eventually.of_forall fun n ↦
              ⟨by linarith [hδ_le_lz n, hz.1], by linarith [hδ_pos n]⟩))
      have hseg : ∀ (c : ℝ), 0 < c → c < D.d →
          ∀ n, !₂[z, (1 - t n) * D.g (δ n) + t n * D.g (D.ℓ - δ n) + c] ∈ (D.toOpens : Set E2) := by
        intro c hc0 hc1 n
        have hδn := hδ_pos n; have hδz := hδ_le_z n; have hδlz := hδ_le_lz n
        have hden_pos : 0 < D.ℓ - 2 * δ n := by linarith [hz.1, hz.2]
        have ht0 : 0 ≤ t n := div_nonneg (by linarith) hden_pos.le
        have ht1 : 0 ≤ 1 - t n := by rw [sub_nonneg, div_le_one hden_pos]; linarith
        have hp₀ : !₂[δ n, D.g (δ n) + c] ∈ (D.toOpens : Set E2) := by
          rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff]
          have hh := D.h_eq (δ n) ⟨hδn.le, by linarith [hz.2]⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨hδn, by linarith [hz.2], by linarith [hc0], by rw [hh]; linarith [hc1]⟩
        have hp₁ : !₂[D.ℓ - δ n, D.g (D.ℓ - δ n) + c] ∈ (D.toOpens : Set E2) := by
          rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff]
          have hh := D.h_eq (D.ℓ - δ n) ⟨by linarith [hz.1], by linarith⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linarith [hz.1], by linarith, by linarith [hc0],
            by rw [hh]; linarith [hc1]⟩
        have hmem := hconv hp₀ hp₁ ht1 ht0 (sub_add_cancel 1 (t n))
        have heq_pt : (1 - t n) • !₂[δ n, D.g (δ n) + c] +
            t n • !₂[D.ℓ - δ n, D.g (D.ℓ - δ n) + c] =
            !₂[z, (1 - t n) * D.g (δ n) + t n * D.g (D.ℓ - δ n) + c] := by
          apply WithLp.ofLp_injective; ext i; fin_cases i
          · change (1 - t n) * δ n + t n * (D.ℓ - δ n) = z
            rw [show (1 - t n) * δ n + t n * (D.ℓ - δ n) = δ n + t n * (D.ℓ - 2 * δ n) by ring]
            dsimp only [t]; rw [div_mul_cancel₀ _ hden_pos.ne']; ring
          · change (1 - t n) * (D.g (δ n) + c) + t n * (D.g (D.ℓ - δ n) + c) =
              (1 - t n) * D.g (δ n) + t n * D.g (D.ℓ - δ n) + c
            have h1t : (1 - t n) + t n = 1 := sub_add_cancel 1 (t n); nlinarith
        rwa [heq_pt] at hmem
      have hle1 : D.g z ≤ (1 - s) * D.g 0 + s * D.g D.ℓ := by
        have ht1 : Tendsto (fun n ↦ (1 - t n) * D.g (δ n) + t n * D.g (D.ℓ - δ n) + δ n)
            atTop (𝓝 ((1 - s) * D.g 0 + s * D.g D.ℓ)) := by
          simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tendsto).mul hg_low).add
            (ht_tendsto.mul hg_high) |>.add hδ_tendsto
        refine le_of_tendsto_of_tendsto tendsto_const_nhds ht1 (Eventually.of_forall fun n ↦ ?_)
        have hm := hseg (δ n) (hδ_pos n) (by linarith [hδ_le_d n, D.d_pos]) n
        rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hm
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
        exact hm.2.2.1.le
      have hle2 : (1 - s) * D.g 0 + s * D.g D.ℓ ≤ D.g z := by
        have ht2 : Tendsto (fun n ↦ (1 - t n) * D.g (δ n) + t n * D.g (D.ℓ - δ n) - δ n)
            atTop (𝓝 ((1 - s) * D.g 0 + s * D.g D.ℓ)) := by
          simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tendsto).mul hg_low).add
            (ht_tendsto.mul hg_high)).sub hδ_tendsto
        refine le_of_tendsto_of_tendsto ht2 tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
        have hm := hseg (D.d - δ n) (by linarith [hδ_le_d n, D.d_pos]) (by linarith [hδ_pos n]) n
        rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hm
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, D.h_eq z ⟨hz.1.le, hz.2.le⟩] at hm
        linarith [hm.2.2.2]
      linarith [haff_eq]
    have hEqOn : EqOn D.g (fun z ↦ D.g 0 + m * z) (Ioo 0 D.ℓ) := hIoo
    exact hEqOn.of_subset_closure
      D.g_contDiff.continuousOn (by fun_prop) Ioo_subset_Icc_self
      (by rw [closure_Ioo D.ℓ_pos.ne]) hx
  · rintro ⟨a, b, haff⟩
    let P : Parallelogram :=
      { origin := !₂[0, a]
        v₁ := !₂[D.ℓ, b * D.ℓ]
        v₂ := !₂[0, D.d]
        det_ne_zero := by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
          exact mul_ne_zero D.ℓ_pos.ne' D.d_pos.ne' }
    have hset_eq : (D.toOpens : Set E2) = P.set := by
      ext z
      rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff, Parallelogram.mem_set_iff]
      constructor
      · rintro ⟨hz0, hz0', hgz, hhz⟩
        have hgz_eq := haff (z 0) ⟨hz0.le, hz0'.le⟩
        have hhz_eq := D.h_eq (z 0) ⟨hz0.le, hz0'.le⟩
        refine ⟨z 0 / D.ℓ, (z 1 - (a + b * z 0)) / D.d,
          div_pos hz0 D.ℓ_pos, (div_lt_one D.ℓ_pos).mpr hz0',
          div_pos (by linarith) D.d_pos, (div_lt_one D.d_pos).mpr (by linarith), ?_⟩
        ext i; fin_cases i
        · simp [P, div_mul_cancel₀ _ D.ℓ_pos.ne']
        · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero, P]
          rw [div_mul_cancel₀ _ D.d_pos.ne']; field_simp [D.ℓ_pos.ne']; ring
      · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
        have hc0 : (P.origin + s • P.v₁ + t • P.v₂) 0 = s * D.ℓ := by simp [P]
        have hc1 : (P.origin + s • P.v₁ + t • P.v₂) 1 = a + b * (s * D.ℓ) + t * D.d := by
          simp [P]; ring
        rw [hc0, hc1]
        have hsℓ : s * D.ℓ ∈ Icc 0 D.ℓ := ⟨mul_nonneg hs0.le D.ℓ_pos.le, by nlinarith [D.ℓ_pos]⟩
        rw [haff (s * D.ℓ) hsℓ, D.h_eq (s * D.ℓ) hsℓ, haff (s * D.ℓ) hsℓ]
        exact ⟨mul_pos hs0 D.ℓ_pos, by nlinarith [D.ℓ_pos],
          by nlinarith [D.d_pos], by nlinarith [D.d_pos]⟩
    rw [hset_eq]; exact P.convex_set

/-- **Counterexample to Remark 4.6** (`main.tex:929-930`) of `arXiv:2305.11799`: the slanted
parallelogram with `ℓ = 2`, `d = 1`, and `g(x) = x` belongs to `A_{1/2}` and is convex, yet is
not a rectangle. -/
theorem remark18_counterexample :
    ∃ D : ConstantWidthDomain,
      D ∈ classA_rho (1 / 2) ∧ Convex ℝ (D.toOpens : Set E2) ∧ ¬ D.IsRectangle := by
  let D : ConstantWidthDomain :=
    { ℓ := 2
      ℓ_pos := by norm_num
      g := fun x ↦ x
      h := fun x ↦ x + 1
      g_contDiff := by fun_prop
      h_contDiff := by fun_prop
      width_pos := fun _ _ ↦ by norm_num
      d := 1
      d_pos := by norm_num
      h_eq := fun _ _ ↦ rfl }
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [mem_classA_rho_iff]
    refine ⟨by dsimp only [D]; norm_num, fun x _ ↦ ?_⟩
    have hd : deriv D.g x = 1 := by simp [D]
    rw [hd, abs_one, M_rho_apply]
    exact (Real.sqrt_sq zero_le_one).symm.trans_le
      (Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ^ 2 ≤ (2 - (1 / 2 : ℝ)) ^ 2 - 1))
  · exact (constantWidth_convex_iff_affine D).mpr ⟨0, 1, fun x _ ↦ by simp [D]⟩
  · rw [ConstantWidthDomain.isRectangle_iff]; intro hrect
    have h1 := hrect 1 (by dsimp only [D]; norm_num); simp [D] at h1

end ExamplesCorollariesAndRemark4_6

end Papers.arxiv_2305_11799
