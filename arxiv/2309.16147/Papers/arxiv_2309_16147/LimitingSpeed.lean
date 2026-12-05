module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilian Bulgariu, Ionel-Dumitrel Ghiba,
   Hassam Khan, Patrizio Neff, "Rayleigh waves in isotropic elastic materials with micro-voids",
   arXiv:2309.16147 (v1), https://arxiv.org/abs/2309.16147. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SurfaceImpedanceVelocity
public import Papers.arxiv_2309_16147.Defs
public import Papers.arxiv_2309_16147.PlaneWaves

import Mathlib.Algebra.Order.Star.Real

/-!
# Stress-Divergence Laws, Elastic Moduli, and Subsonic Limiting Speed

This module formalizes Sections 2 and 6.2 of `arXiv:2309.16147v1` (`waves-voids.tex`) under
standard Lean axioms:

1. **Stress-divergence equivalence and Footnote 2 `(E, ν)` characterization**:
   For `C²` fields `(u, ζ)`, `divMatrix (voidForceStress u ζ)` and
   `spatialDiv (voidMicroStress ζ) - ξ ζ - β div u` equal the spatial differential operators of
   `IsVoidPDESolution`; when `λ_e + μ_e ≠ 0` and `3 λ_e + 2 μ_e ≠ 0`,
   `μ_e > 0 ∧ λ_e + 2 μ_e > 0` holds iff
   `(E < 0 ∧ ν < -1) ∨ (E > 0 ∧ ((-1 < ν ∧ ν < 1/2) ∨ 1 < ν))`, with explicit boundary
   counterexample at `μ_e = 3, λ_e = -2`.
2. **Lemma 6.1, acoustic tensors, and limiting speed (`\label{lpd}`–`\label{propQp}`)**:
   Establishes symmetry and positive definiteness of `rawT`, `voidT`, `rawQ`, `voidQ`,
   `inPlaneQ2`, `inPlaneQ2Tilde`, `directionalAcousticQ`, `subsonicAcousticQ`, and `strohFamilyT`
   below `M.limitingSpeed k`, with `M.limitingSpeed k = sInf ...` (for `v_θ / cos θ`).
3. **Characteristic factorization, repaired Proposition 6.5, and
   counterexamples**:
   Factors `det (r² 𝒯 + r (ℛ + ℛᵀ) + 𝒬 - k² v² 1)`, proves absence of real roots iff
   `v < M.limitingSpeed k`, verifies Chiriţă–Ghiba's `T_{\mp}`, and formalizes compiling
   counterexamples to `\eqref{condspeed3}` (`μ_e = λ_e = 1, α = ξ = 4, β = 0`) and `\eqref{lims}`
   (`μ_e = 4, λ_e = 1, α = 1, ξ = 5, β = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16147

open Elasticity Laplacian Matrix PaperLib.Analysis.PDE
open scoped InnerProductSpace Matrix RealInnerProductSpace

private lemma partialDeriv_mul_const_left {d : ℕ} (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  by_cases hc : c = 0
  · subst hc; simp [partialDeriv_apply]
  · by_cases hf : DifferentiableAt ℝ f x
    · rw [partialDeriv_apply, partialDeriv_apply, fderiv_const_mul hf c, smul_apply, smul_eq_mul]
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦
        hf ((by ext y; field_simp [hc] : f = fun y ↦ c⁻¹ * (c * f y)) ▸ h.const_mul c⁻¹)
      simp [partialDeriv_apply, fderiv_zero_of_not_differentiableAt hf,
        fderiv_zero_of_not_differentiableAt hcf]

private lemma partialDeriv_mul_const_right {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ f y * c) x = partialDeriv i f x * c := by
  simpa only [mul_comm _ c] using partialDeriv_mul_const_left c f i x

/-! ### Section 2: Stress-Divergence = PDE & Footnote 2 `(E, ν)` Equivalence -/

section Section2StressAndElasticity

/-- For any `C²` fields `(u, ζ)` at `(x, t)`, the row-wise divergence of `voidForceStress` and the
divergence of `voidMicroStress` minus `ξ ζ + β div u` equal the spatial LHS of
`IsVoidPDESolution`. -/
theorem voidForceStress_div_eq_and_voidMicroStress_div_eq (M : MicroVoidsMedium)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ζ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hu : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (hζ : ContDiffAt ℝ 2 (fun y ↦ ζ y t) x) :
    (∀ r : Fin 3,
      divMatrix (fun y ↦ M.voidForceStress (fun z ↦ u z t) (fun z ↦ ζ z t) y) x r =
        M.μe * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t r)) x) +
          (M.lamE + M.μe) *
            (∑ l : Fin 3, partialDeriv l (partialDeriv r (fun y ↦ u y t l)) x) +
          M.β * partialDeriv r (fun y ↦ ζ y t) x) ∧
    (spatialDiv (fun y ↦ M.voidMicroStress (fun z ↦ ζ z t) y) x - M.ξ * ζ x t -
        M.β * spatialDiv (fun z ↦ u z t) x =
      M.α * (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ ζ y t)) x) -
        M.ξ * ζ x t - M.β * (∑ l : Fin 3, partialDeriv l (fun y ↦ u y t l) x)) := by
  have hu_comp : ∀ l : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y t l) x := fun l ↦
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contDiffAt.comp x hu
  have hdu_diff : ∀ l k : Fin 3,
      DifferentiableAt ℝ (partialDeriv k (fun y ↦ u y t l)) x := fun l k ↦
    ((hu_comp l).partialDeriv (m := 1) (by norm_num) k).differentiableAt (by norm_num)
  have hdiv_diff : DifferentiableAt ℝ (spatialDiv fun z ↦ u z t) x := by
    have hsum : (spatialDiv fun z ↦ u z t) =
        fun y ↦ ∑ l : Fin 3, partialDeriv l (fun z ↦ u z t l) y := rfl
    rw [hsum]
    exact DifferentiableAt.fun_sum fun l _ ↦ hdu_diff l l
  have hζ_diff : DifferentiableAt ℝ (fun y ↦ ζ y t) x := hζ.differentiableAt (by norm_num)
  constructor
  · intro r
    have h2 : (2 : ℝ) • divMatrix (symmGrad (fun z ↦ u z t)) x =
        Δ (fun z ↦ u z t) x + spatialGrad (spatialDiv (fun z ↦ u z t)) x :=
      two_smul_divMatrix_symmGrad hu
    have h2r := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v r) h2
    rw [PiLp.smul_apply, smul_eq_mul, divMatrix_apply, PiLp.add_apply,
      laplacian_vec_apply hu r, laplacian_eq_sum_partialDeriv_of_contDiffAt (hu_comp r),
      spatialGrad_apply] at h2r
    have hσ_row : ∀ j : Fin 3,
        partialDeriv j (fun y ↦ M.voidForceStress (fun z ↦ u z t) (fun z ↦ ζ z t) y r j) x =
          (2 * M.μe) * partialDeriv j (fun y ↦ symmGrad (fun z ↦ u z t) y r j) x +
            (M.lamE * partialDeriv j (spatialDiv fun z ↦ u z t) x +
              M.β * partialDeriv j (fun y ↦ ζ y t) x) *
              (1 : Matrix (Fin 3) (Fin 3) ℝ) r j := by
      intro j
      have hfn : (fun y ↦ M.voidForceStress (fun z ↦ u z t) (fun z ↦ ζ z t) y r j) =
          fun y ↦ (2 * M.μe) * symmGrad (fun z ↦ u z t) y r j +
            (M.lamE * spatialDiv (fun z ↦ u z t) y + M.β * ζ y t) *
              (1 : Matrix (Fin 3) (Fin 3) ℝ) r j := by
        ext y; simp [MicroVoidsMedium.voidForceStress_apply]
      have hsym_diff : DifferentiableAt ℝ (fun y ↦ symmGrad (fun z ↦ u z t) y r j) x := by
        have hs : (fun y ↦ symmGrad (fun z ↦ u z t) y r j) =
            fun y ↦ (1 / 2 : ℝ) * (partialDeriv j (fun z ↦ u z t r) y +
              partialDeriv r (fun z ↦ u z t j) y) := by
          ext y; simp [symmGrad_apply]
        rw [hs]
        exact ((hdu_diff r j).add (hdu_diff j r)).const_mul _
      have hlin_diff : DifferentiableAt ℝ
          (fun y ↦ M.lamE * spatialDiv (fun z ↦ u z t) y + M.β * ζ y t) x :=
        (hdiv_diff.const_mul M.lamE).add (hζ_diff.const_mul M.β)
      have hscal_diff : DifferentiableAt ℝ
          (fun y ↦ (M.lamE * spatialDiv (fun z ↦ u z t) y + M.β * ζ y t) *
            (1 : Matrix (Fin 3) (Fin 3) ℝ) r j) x :=
        hlin_diff.mul_const _
      rw [hfn, partialDeriv_add j (hsym_diff.const_mul _) hscal_diff,
        partialDeriv_mul_const_left, partialDeriv_mul_const_right,
        partialDeriv_add j (hdiv_diff.const_mul M.lamE) (hζ_diff.const_mul M.β),
        partialDeriv_mul_const_left, partialDeriv_mul_const_left]
    rw [divMatrix_apply]
    simp_rw [hσ_row, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiag_sum :
        ∑ j : Fin 3, (M.lamE * partialDeriv j (spatialDiv fun z ↦ u z t) x +
            M.β * partialDeriv j (fun y ↦ ζ y t) x) *
            (1 : Matrix (Fin 3) (Fin 3) ℝ) r j =
          M.lamE * partialDeriv r (spatialDiv fun z ↦ u z t) x +
            M.β * partialDeriv r (fun y ↦ ζ y t) x := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hjr; simp [hjr.symm]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    have hdiv_r : partialDeriv r (spatialDiv fun z ↦ u z t) x =
        ∑ l : Fin 3, partialDeriv l (partialDeriv r (fun y ↦ u y t l)) x := by
      have hsum : (spatialDiv fun z ↦ u z t) =
          fun y ↦ ∑ l : Fin 3, partialDeriv l (fun z ↦ u z t l) y := rfl
      rw [hsum, partialDeriv_sum Finset.univ r fun l _ ↦ hdu_diff l l]
      refine Finset.sum_congr rfl fun l _ ↦ partialDeriv_comm (hu_comp l) r l
    rw [hdiag_sum]
    have hsym_sum :
        2 * ∑ j : Fin 3, partialDeriv j (fun y ↦ symmGrad (fun z ↦ u z t) y r j) x =
          (∑ l : Fin 3, partialDeriv l (partialDeriv l (fun y ↦ u y t r)) x) +
            partialDeriv r (spatialDiv fun z ↦ u z t) x := by
      simpa only [Finset.mul_sum] using h2r
    rw [show 2 * M.μe * ∑ j : Fin 3, partialDeriv j (fun y ↦ symmGrad (fun z ↦ u z t) y r j) x =
        M.μe * (2 * ∑ j : Fin 3, partialDeriv j (fun y ↦ symmGrad (fun z ↦ u z t) y r j) x)
        by ring, hsym_sum, hdiv_r]
    ring
  · rw [spatialDiv_apply]
    have hmicro : ∀ l : Fin 3,
        partialDeriv l (fun y ↦ M.voidMicroStress (fun z ↦ ζ z t) y l) x =
          M.α * partialDeriv l (partialDeriv l (fun y ↦ ζ y t)) x := by
      intro l
      have hfn : (fun y ↦ M.voidMicroStress (fun z ↦ ζ z t) y l) =
          fun y ↦ M.α * partialDeriv l (fun z ↦ ζ z t) y := by
        ext y; simp [MicroVoidsMedium.voidMicroStress_apply]
      rw [hfn, partialDeriv_mul_const_left]
    simp_rw [hmicro, ← Finset.mul_sum, spatialDiv_apply]

/-- Footnote 2 (`waves-voids.tex:195–201`) sharp `(E, ν)` characterization: when
`λ_e + μ_e ≠ 0` and `3 λ_e + 2 μ_e ≠ 0` (i.e. `E ≠ 0`), strict wave-admissibility of the elastic
constants `(μ_e > 0 ∧ λ_e + 2 μ_e > 0)` holds iff `(E < 0 ∧ ν < -1) ∨ (E > 0 ∧ ((-1 < ν ∧
ν < 1/2) ∨ 1 < ν))`. -/
theorem isWaveAdmissible_elastic_iff_young_poisson (M : MicroVoidsMedium)
    (hne : M.lamE + M.μe ≠ 0) (hneK : 3 * M.lamE + 2 * M.μe ≠ 0) :
    (0 < M.μe ∧ 0 < M.lamE + 2 * M.μe) ↔
      (M.youngModulus < 0 ∧ M.poissonRatio < -1) ∨
        (0 < M.youngModulus ∧
          ((-1 < M.poissonRatio ∧ M.poissonRatio < 1 / 2) ∨ 1 < M.poissonRatio)) := by
  rw [M.youngModulus_def, M.poissonRatio_def]
  have h1 : 1 + M.lamE / (2 * (M.lamE + M.μe)) =
      (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) := by field_simp [hne]; ring
  have h2 : 1 / 2 - M.lamE / (2 * (M.lamE + M.μe)) =
      M.μe / (2 * (M.lamE + M.μe)) := by field_simp [hne]; ring
  have h3 : 1 - M.lamE / (2 * (M.lamE + M.μe)) =
      (M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) := by field_simp [hne]; ring
  constructor
  · rintro ⟨hμ, hlam2⟩
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hKneg : 3 * M.lamE + 2 * M.μe < 0 := by linarith
      have hνgt1 : 1 < M.lamE / (2 * (M.lamE + M.μe)) := by
        rw [lt_div_iff_of_neg (by linarith)]; linarith
      have hEpos : 0 < M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) :=
        div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hμ hKneg) hneg
      exact Or.inr ⟨hEpos, Or.inr hνgt1⟩
    · have hνlt : M.lamE / (2 * (M.lamE + M.μe)) < 1 / 2 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      rcases lt_or_gt_of_ne hneK with hKneg | hKpos
      · have hEneg : M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hμ hKneg) hpos
        have hνltm1 : M.lamE / (2 * (M.lamE + M.μe)) < -1 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        exact Or.inl ⟨hEneg, hνltm1⟩
      · have hEpos : 0 < M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) :=
          div_pos (mul_pos hμ hKpos) hpos
        have hνgtm1 : -1 < M.lamE / (2 * (M.lamE + M.μe)) := by
          rw [lt_div_iff₀ (by linarith)]; linarith
        exact Or.inr ⟨hEpos, Or.inl ⟨hνgtm1, hνlt⟩⟩
  · intro h
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rcases h with ⟨hEneg, hν⟩ | ⟨hEpos, ⟨hm1, h12⟩ | hgt1⟩
      · have hKpos : 0 < 3 * M.lamE + 2 * M.μe := by
          have hs : (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) < 0 := by linarith
          by_contra hle; push Not at hle
          have hnn : 0 ≤ (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) :=
            div_nonneg_of_nonpos hle (by linarith)
          linarith
        have hnum : 0 < M.μe * (3 * M.lamE + 2 * M.μe) := by
          by_contra hle; push Not at hle
          have hnn : 0 ≤ M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) :=
            div_nonneg_of_nonpos hle hneg.le
          linarith
        have hμpos : 0 < M.μe := (mul_pos_iff_of_pos_right hKpos).mp hnum
        exact ⟨hμpos, by linarith⟩
      · have hμneg : M.μe < 0 := by
          have hs : 0 < M.μe / (2 * (M.lamE + M.μe)) := by linarith
          by_contra hle; push Not at hle
          have hnp : M.μe / (2 * (M.lamE + M.μe)) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hle (by linarith)
          linarith
        have hKneg : 3 * M.lamE + 2 * M.μe < 0 := by
          have hs : 0 < (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) := by linarith
          by_contra hle; push Not at hle
          have hnp : (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hle (by linarith)
          linarith
        have hEneg : M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) < 0 :=
          div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hμneg hKneg) hneg
        linarith
      · have hKneg : 3 * M.lamE + 2 * M.μe < 0 := by
          have hs : 0 < (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) := by linarith
          by_contra hle; push Not at hle
          have hnp : (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hle (by linarith)
          linarith
        have hnum : M.μe * (3 * M.lamE + 2 * M.μe) < 0 := by
          by_contra hle; push Not at hle
          have hnp : M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hle hneg.le
          linarith
        have hμpos : 0 < M.μe := by nlinarith
        have hlam2pos : 0 < M.lamE + 2 * M.μe := by
          have hs : (M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) < 0 := by linarith
          by_contra hle; push Not at hle
          have hnn : 0 ≤ (M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) :=
            div_nonneg_of_nonpos hle (by linarith)
          linarith
        exact ⟨hμpos, hlam2pos⟩
    · rcases h with ⟨hEneg, hν⟩ | ⟨hEpos, ⟨hm1, h12⟩ | hgt1⟩
      · have hKneg : 3 * M.lamE + 2 * M.μe < 0 := by
          have hs : (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) < 0 := by linarith
          by_contra hle; push Not at hle
          have hnn : 0 ≤ (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) :=
            div_nonneg hle (by linarith)
          linarith
        have hnum : M.μe * (3 * M.lamE + 2 * M.μe) < 0 := by
          by_contra hle; push Not at hle
          have hnn : 0 ≤ M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) :=
            div_nonneg hle hpos.le
          linarith
        have hμpos : 0 < M.μe := by nlinarith
        have hlam2pos : 0 < M.lamE + 2 * M.μe := by
          have hs : 0 < (M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) := by linarith
          by_contra hle; push Not at hle
          have hnp : (M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hle (by linarith)
          linarith
        exact ⟨hμpos, hlam2pos⟩
      · have hKpos : 0 < 3 * M.lamE + 2 * M.μe := by
          have hs : 0 < (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) := by linarith
          by_contra hle; push Not at hle
          have hnp : (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hle (by linarith)
          linarith
        have hnum : 0 < M.μe * (3 * M.lamE + 2 * M.μe) := by
          by_contra hle; push Not at hle
          have hnp : M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hle hpos.le
          linarith
        have hμpos : 0 < M.μe := (mul_pos_iff_of_pos_right hKpos).mp hnum
        exact ⟨hμpos, by linarith⟩
      · have hKpos : 0 < 3 * M.lamE + 2 * M.μe := by
          have hs : 0 < (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) := by linarith
          by_contra hle; push Not at hle
          have hnp : (3 * M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hle (by linarith)
          linarith
        have hlam2neg : M.lamE + 2 * M.μe < 0 := by
          have hs : (M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) < 0 := by linarith
          by_contra hle; push Not at hle
          have hnn : 0 ≤ (M.lamE + 2 * M.μe) / (2 * (M.lamE + M.μe)) :=
            div_nonneg hle (by linarith)
          linarith
        have hnum : 0 < M.μe * (3 * M.lamE + 2 * M.μe) := by
          by_contra hle; push Not at hle
          have hnp : M.μe * (3 * M.lamE + 2 * M.μe) / (M.lamE + M.μe) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hle hpos.le
          linarith
        have hμpos : 0 < M.μe := (mul_pos_iff_of_pos_right hKpos).mp hnum
        linarith

/-- Boundary counterexample to Footnote 2 (`waves-voids.tex:195–197`) omitting
`3 λ_e + 2 μ_e ≠ 0`: for `μ_e = 3, λ_e = -2`, `IsWaveAdmissible` and `λ_e + μ_e ≠ 0` hold, yet
`E = 0` and `ν = -1`. -/
theorem footnote2_zero_bulk_counterexample :
    ∃ M : MicroVoidsMedium, M.IsWaveAdmissible ∧ M.lamE + M.μe ≠ 0 ∧
      M.youngModulus = 0 ∧ M.poissonRatio = -1 := by
  let M : MicroVoidsMedium :=
    { ρ₀ := 1, ϰ := 1, μe := 3, lamE := -2, α := 1, ξ := 1, β := 0,
      hρ₀ := by norm_num, hϰ := by norm_num }
  refine ⟨M, ?_, by norm_num [M], ?_, ?_⟩ <;>
    simp [M, MicroVoidsMedium.isWaveAdmissible_iff, MicroVoidsMedium.youngModulus_def,
      MicroVoidsMedium.poissonRatio_def] <;> norm_num

end Section2StressAndElasticity

/-! ### Section 6.2: Lemma 6.1, Limiting Speed, Characteristic Factorization & Prop 6.5 -/

section Section6LimitingSpeed

namespace MicroVoidsMedium

variable (M : MicroVoidsMedium)

private lemma posDef_conj_rawInertiaInvSqrt
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    (M.rawInertiaInvSqrt * A * M.rawInertiaInvSqrt).PosDef := by
  have hρpos : 0 < (√M.ρ₀)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr M.hρ₀)
  have hρϰpos : 0 < (√(M.ρ₀ * M.ϰ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos M.hρ₀ M.hϰ))
  have hDsymm : M.rawInertiaInvSqrt.IsSymm := by
    rw [rawInertiaInvSqrt_def]; exact Matrix.isSymm_diagonal _
  have hsymm : (M.rawInertiaInvSqrt * A * M.rawInertiaInvSqrt).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp only [Matrix.transpose_mul, hDsymm.eq,
      (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hDx : M.rawInertiaInvSqrt *ᵥ x ≠ 0 := by
    intro h0; apply hx; ext i
    have hi := congrFun h0 i
    rw [rawInertiaInvSqrt_def, Matrix.mulVec_diagonal] at hi
    fin_cases i
    · exact (mul_eq_zero.mp hi).resolve_left hρpos.ne'
    · exact (mul_eq_zero.mp hi).resolve_left hρpos.ne'
    · exact (mul_eq_zero.mp hi).resolve_left hρϰpos.ne'
  have hquad : star x ⬝ᵥ ((M.rawInertiaInvSqrt * A * M.rawInertiaInvSqrt) *ᵥ x) =
      star (M.rawInertiaInvSqrt *ᵥ x) ⬝ᵥ (A *ᵥ (M.rawInertiaInvSqrt *ᵥ x)) := by
    rw [star_trivial, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDsymm.eq]
  rw [hquad]
  exact hA.dotProduct_mulVec_pos hDx

/-- Symmetry of the unrescaled Rayleigh principal matrix `T`. -/
theorem rawT_isSymm (k : ℝ) : (M.rawT k).IsSymm := by
  rw [rawT_def]; exact (Matrix.isSymm_diagonal _).smul _

/-- Symmetry of the unrescaled Rayleigh tangential stiffness matrix `Q`. -/
theorem rawQ_isSymm (k : ℝ) : (M.rawQ k).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Symmetry of the mass-normalized Rayleigh principal matrix `𝒯`. -/
theorem voidT_isSymm (k : ℝ) : (M.voidT k).IsSymm := by
  rw [voidT_def]; exact (Matrix.isSymm_diagonal _).smul _

/-- Symmetry of the mass-normalized Rayleigh tangential stiffness matrix `𝒬`. -/
theorem voidQ_isSymm (k : ℝ) : (M.voidQ k).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Lemma 6.1: positive definiteness of unrescaled `T(k)`. -/
theorem rawT_posDef {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k : ℝ} (hk : k ≠ 0) :
    (M.rawT k).PosDef := by
  obtain ⟨hμ, hlam, hα, _⟩ := M.isWaveAdmissible_iff.mp h
  have hlam' : 0 < 2 * M.μe + M.lamE := by linarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (M.rawT_isSymm k)) fun x hx ↦ ?_
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hq : star x ⬝ᵥ (M.rawT k *ᵥ x) =
      k ^ 2 * (M.μe * x 0 ^ 2 + (2 * M.μe + M.lamE) * x 1 ^ 2 + M.α * x 2 ^ 2) := by
    simp [dotProduct, mulVec, Fin.sum_univ_three, rawT_apply]; ring
  rw [hq]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by
      fin_cases i
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2)
  have hsum : 0 < M.μe * x 0 ^ 2 + (2 * M.μe + M.lamE) * x 1 ^ 2 + M.α * x 2 ^ 2 := by
    rcases hne with h0 | h1 | h2
    · have : 0 < M.μe * x 0 ^ 2 := by positivity
      nlinarith [mul_nonneg hlam'.le (sq_nonneg (x 1)), mul_nonneg hα.le (sq_nonneg (x 2))]
    · have : 0 < (2 * M.μe + M.lamE) * x 1 ^ 2 := by positivity
      nlinarith [mul_nonneg hμ.le (sq_nonneg (x 0)), mul_nonneg hα.le (sq_nonneg (x 2))]
    · have : 0 < M.α * x 2 ^ 2 := by positivity
      nlinarith [mul_nonneg hμ.le (sq_nonneg (x 0)), mul_nonneg hlam'.le (sq_nonneg (x 1))]
  exact mul_pos hk2 hsum

/-- Lemma 6.1: positive definiteness of unrescaled `Q(k)`. -/
theorem rawQ_posDef {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k : ℝ} (hk : k ≠ 0) :
    (M.rawQ k).PosDef := by
  obtain ⟨hμ, hlam, hα, hdet⟩ := M.isWaveAdmissible_iff.mp h
  set a : ℝ := M.lamE + 2 * M.μe
  have ha : 0 < a := hlam
  have hξ : 0 < M.ξ - M.β ^ 2 / a := sub_pos.mpr ((div_lt_iff₀ ha).mpr (by linarith))
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (M.rawQ_isSymm k)) fun x hx ↦ ?_
  have hq : star x ⬝ᵥ (M.rawQ k *ᵥ x) =
      k ^ 2 * M.μe * x 1 ^ 2 + a * (k * x 0 + M.β / a * x 2) ^ 2 +
        (k ^ 2 * M.α + (M.ξ - M.β ^ 2 / a)) * x 2 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three, rawQ_apply]
    field_simp [ha.ne']; simp only [a]; ring
  rw [hq]
  by_cases hx1 : x 1 ≠ 0
  · have : 0 < k ^ 2 * M.μe * x 1 ^ 2 := by positivity
    nlinarith [mul_nonneg ha.le (sq_nonneg (k * x 0 + M.β / a * x 2)),
      mul_nonneg (add_pos (mul_pos hk2 hα) hξ).le (sq_nonneg (x 2))]
  · by_cases hx2 : x 2 ≠ 0
    · have : 0 < (k ^ 2 * M.α + (M.ξ - M.β ^ 2 / a)) * x 2 ^ 2 := by positivity
      nlinarith [mul_nonneg (mul_pos hk2 hμ).le (sq_nonneg (x 1)),
        mul_nonneg ha.le (sq_nonneg (k * x 0 + M.β / a * x 2))]
    · push Not at hx1 hx2
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hx1, hx2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_add]
      positivity

/-- Lemma 6.1: positive definiteness of mass-normalized `𝒯(k)`. -/
theorem voidT_posDef {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k : ℝ} (hk : k ≠ 0) :
    (M.voidT k).PosDef := by
  rw [(M.voidMatrices_eq_conj k).2.1]
  exact M.posDef_conj_rawInertiaInvSqrt (M.rawT_posDef h hk)

/-- Lemma 6.1: positive definiteness of mass-normalized `𝒬(k)`. -/
theorem voidQ_posDef {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k : ℝ} (hk : k ≠ 0) :
    (M.voidQ k).PosDef := by
  rw [(M.voidMatrices_eq_conj k).2.2.2]
  exact M.posDef_conj_rawInertiaInvSqrt (M.rawQ_posDef h hk)

/-- Symmetry of the unrescaled in-plane bulk-wave acoustic tensor `Q₂(k)`. -/
theorem inPlaneQ2_isSymm (k m₁ m₂ : ℝ) : (M.inPlaneQ2 k m₁ m₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Symmetry of the mass-normalized in-plane bulk-wave acoustic tensor `Q̃₂(k)`. -/
theorem inPlaneQ2Tilde_isSymm (k m₁ m₂ : ℝ) : (M.inPlaneQ2Tilde k m₁ m₂).IsSymm := by
  have hDsymm : M.rawInertiaInvSqrt.IsSymm := by
    rw [rawInertiaInvSqrt_def]; exact Matrix.isSymm_diagonal _
  rw [inPlaneQ2Tilde_def, Matrix.IsSymm]
  simp only [Matrix.transpose_mul, hDsymm.eq, (M.inPlaneQ2_isSymm k m₁ m₂).eq, Matrix.mul_assoc]

/-- Positive definiteness of `Q₂(k)` for every unit in-plane direction `(m₁, m₂)` and `k ≠ 0`. -/
theorem inPlaneQ2_posDef {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k m₁ m₂ : ℝ}
    (hk : k ≠ 0) (hm : m₁ ^ 2 + m₂ ^ 2 = 1) : (M.inPlaneQ2 k m₁ m₂).PosDef := by
  obtain ⟨hμ, hlam, hα, hdet⟩ := M.isWaveAdmissible_iff.mp h
  set a : ℝ := M.lamE + 2 * M.μe
  have ha : 0 < a := hlam
  have hξ : 0 < M.ξ - M.β ^ 2 / a := sub_pos.mpr ((div_lt_iff₀ ha).mpr (by linarith))
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (M.inPlaneQ2_isSymm k m₁ m₂)) fun x hx ↦ ?_
  have hq : star x ⬝ᵥ (M.inPlaneQ2 k m₁ m₂ *ᵥ x) =
      M.μe * k ^ 2 * (-m₂ * x 0 + m₁ * x 1) ^ 2 +
        a * (k * (m₁ * x 0 + m₂ * x 1) + M.β / a * x 2) ^ 2 +
        (k ^ 2 * M.α + (M.ξ - M.β ^ 2 / a)) * x 2 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three, inPlaneQ2_apply]
    field_simp [ha.ne']; simp only [a]; ring
  rw [hq]
  by_cases hx2 : x 2 ≠ 0
  · have : 0 ≤ M.μe * k ^ 2 * (-m₂ * x 0 + m₁ * x 1) ^ 2 := by positivity
    have : 0 ≤ a * (k * (m₁ * x 0 + m₂ * x 1) + M.β / a * x 2) ^ 2 := by positivity
    have : 0 < (k ^ 2 * M.α + (M.ξ - M.β ^ 2 / a)) * x 2 ^ 2 := by positivity
    linarith
  · push Not at hx2
    have hx01 : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle; push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    have hnorm : (-m₂ * x 0 + m₁ * x 1) ^ 2 + (m₁ * x 0 + m₂ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      calc (-m₂ * x 0 + m₁ * x 1) ^ 2 + (m₁ * x 0 + m₂ * x 1) ^ 2
          = (m₁ ^ 2 + m₂ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 := by rw [hm, one_mul]
    rw [hx2, mul_zero, add_zero, sq (0 : ℝ), zero_mul, mul_zero, add_zero]
    by_cases hq1 : -m₂ * x 0 + m₁ * x 1 = 0
    · have hp : 0 < (m₁ * x 0 + m₂ * x 1) ^ 2 := by nlinarith
      have : 0 ≤ M.μe * k ^ 2 * (-m₂ * x 0 + m₁ * x 1) ^ 2 := by positivity
      have : 0 < a * (k * (m₁ * x 0 + m₂ * x 1)) ^ 2 := by
        rw [mul_pow]; positivity
      linarith
    · have : 0 < M.μe * k ^ 2 * (-m₂ * x 0 + m₁ * x 1) ^ 2 := by positivity
      have : 0 ≤ a * (k * (m₁ * x 0 + m₂ * x 1)) ^ 2 := by positivity
      linarith

/-- Positive definiteness of `Q̃₂(k)` for every unit in-plane direction `(m₁, m₂)` and `k ≠ 0`. -/
theorem inPlaneQ2Tilde_posDef {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k m₁ m₂ : ℝ}
    (hk : k ≠ 0) (hm : m₁ ^ 2 + m₂ ^ 2 = 1) : (M.inPlaneQ2Tilde k m₁ m₂).PosDef := by
  rw [inPlaneQ2Tilde_def]
  exact M.posDef_conj_rawInertiaInvSqrt (M.inPlaneQ2_posDef h hk hm)

/-- Equivalence (`\eqref{x093}`/`\eqref{xx1}`) between `directionalAcousticQ` and `inPlaneQ2Tilde`
at rescaled wave number `k / cos θ` when `cos θ ≠ 0`. -/
theorem directionalAcousticQ_eq_inPlaneQ2Tilde (k θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    M.directionalAcousticQ k θ =
      (Real.cos θ ^ 2) • M.inPlaneQ2Tilde (k / Real.cos θ) (Real.cos θ) (Real.sin θ) := by
  have hconj := M.voidMatrices_eq_conj k
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hraw : (Real.sin θ ^ 2) • M.rawT k +
      (Real.sin θ * Real.cos θ) • (M.rawR k + (M.rawR k)ᵀ) + (Real.cos θ ^ 2) • M.rawQ k =
      (Real.cos θ ^ 2) • M.inPlaneQ2 (k / Real.cos θ) (Real.cos θ) (Real.sin θ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, rawT_apply, rawR_apply, rawQ_apply,
        inPlaneQ2_apply] <;>
      field_simp [hcos] <;>
      (try simp only [hsin2]) <;>
      ring
  rw [directionalAcousticQ_def, hconj.2.1, hconj.2.2.1, hconj.2.2.2, inPlaneQ2Tilde_def]
  have hDsymm : M.rawInertiaInvSqrt.IsSymm := by
    rw [rawInertiaInvSqrt_def]; exact Matrix.isSymm_diagonal _
  have hRtrans : M.rawInertiaInvSqrt * (M.rawR k)ᵀ * M.rawInertiaInvSqrt =
      (M.rawInertiaInvSqrt * M.rawR k * M.rawInertiaInvSqrt)ᵀ := by
    simp only [Matrix.transpose_mul, hDsymm.eq, Matrix.mul_assoc]
  have hsmul : ∀ (c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ),
      c • (M.rawInertiaInvSqrt * X * M.rawInertiaInvSqrt) =
        M.rawInertiaInvSqrt * (c • X) * M.rawInertiaInvSqrt := fun c X ↦ by
    rw [Matrix.mul_smul, smul_mul_assoc]
  rw [← hRtrans]
  simp only [hsmul, ← Matrix.mul_add, ← Matrix.add_mul, hraw]

/-- Shifted velocity form of `directionalAcousticQ_eq_inPlaneQ2Tilde` for `subsonicAcousticQ`. -/
theorem subsonicAcousticQ_eq_inPlaneQ2Tilde_sub (k θ v : ℝ) (hcos : Real.cos θ ≠ 0) :
    M.subsonicAcousticQ k θ v =
      (Real.cos θ ^ 2) •
        (M.inPlaneQ2Tilde (k / Real.cos θ) (Real.cos θ) (Real.sin θ) -
          ((k / Real.cos θ) ^ 2 * (v * Real.cos θ) ^ 2) • 1) := by
  have hci2 : Real.cos θ ^ 2 * (Real.cos θ)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hcos, one_pow]
  rw [subsonicAcousticQ_def, M.directionalAcousticQ_eq_inPlaneQ2Tilde k θ hcos]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, div_eq_mul_inv]
  split_ifs
  · linear_combination (k ^ 2 * v ^ 2 * Real.cos θ ^ 2) * hci2
  · ring

/-- Identification of `subsonicAcousticQ` with `Matrix.strohFamilyT` shifted by `π / 2`. -/
theorem subsonicAcousticQ_eq_strohFamilyT (k θ v : ℝ) :
    M.subsonicAcousticQ k θ v =
      Matrix.strohFamilyT (M.voidT k) (M.voidQ k - (k ^ 2 * v ^ 2) • 1) (M.voidR k)
        (θ + Real.pi / 2) := by
  rw [subsonicAcousticQ_def, directionalAcousticQ_def, Matrix.strohFamilyT_add_pi_div_two,
    Matrix.strohFamilyQ_def]
  ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring

/-- Proposition 6.3 (`waves-voids.tex:1067`): `directionalAcousticQ k θ` is positive definite for
every `θ : ℝ` and `k ≠ 0` under `IsWaveAdmissible`. -/
theorem directionalAcousticQ_posDef {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) (θ : ℝ) : (M.directionalAcousticQ k θ).PosDef := by
  by_cases hcos : Real.cos θ = 0
  · have hsin : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hEq : M.directionalAcousticQ k θ = M.voidT k := by
      ext i j; simp [directionalAcousticQ_def, hcos, hsin]
    rw [hEq]; exact M.voidT_posDef h hk
  · rw [M.directionalAcousticQ_eq_inPlaneQ2Tilde k θ hcos]
    exact (M.inPlaneQ2Tilde_posDef h (div_ne_zero hk hcos) (Real.cos_sq_add_sin_sq θ)).smul
      (sq_pos_of_ne_zero hcos)

/-- Chiriţă–Ghiba lower coupled characteristic root `T_-(ω²)` (`waves-voids.tex:1107–1114`). -/
def chiritaGhibaTM (ωSq : ℝ) : ℝ :=
  (M.β ^ 2 - (M.ξ - M.ρ₀ * M.ϰ * ωSq) * (M.lamE + 2 * M.μe) + M.α * ωSq * M.ρ₀ -
      √(4 * M.α * ωSq * M.β ^ 2 * M.ρ₀ +
        (-M.β ^ 2 + M.α * ωSq * M.ρ₀ + (M.ξ - M.ρ₀ * M.ϰ * ωSq) * (M.lamE + 2 * M.μe)) ^ 2)) /
    (2 * M.α * (M.lamE + 2 * M.μe))

theorem chiritaGhibaTM_def (ωSq : ℝ) : M.chiritaGhibaTM ωSq =
    (M.β ^ 2 - (M.ξ - M.ρ₀ * M.ϰ * ωSq) * (M.lamE + 2 * M.μe) + M.α * ωSq * M.ρ₀ -
        √(4 * M.α * ωSq * M.β ^ 2 * M.ρ₀ +
          (-M.β ^ 2 + M.α * ωSq * M.ρ₀ + (M.ξ - M.ρ₀ * M.ϰ * ωSq) * (M.lamE + 2 * M.μe)) ^ 2)) /
      (2 * M.α * (M.lamE + 2 * M.μe)) := by rfl

/-- Chiriţă–Ghiba upper coupled characteristic root `T_+(ω²)` (`waves-voids.tex:1107–1114`). -/
def chiritaGhibaTP (ωSq : ℝ) : ℝ :=
  (M.β ^ 2 - (M.ξ - M.ρ₀ * M.ϰ * ωSq) * (M.lamE + 2 * M.μe) + M.α * ωSq * M.ρ₀ +
      √(4 * M.α * ωSq * M.β ^ 2 * M.ρ₀ +
        (-M.β ^ 2 + M.α * ωSq * M.ρ₀ + (M.ξ - M.ρ₀ * M.ϰ * ωSq) * (M.lamE + 2 * M.μe)) ^ 2)) /
    (2 * M.α * (M.lamE + 2 * M.μe))

theorem chiritaGhibaTP_def (ωSq : ℝ) : M.chiritaGhibaTP ωSq =
    (M.β ^ 2 - (M.ξ - M.ρ₀ * M.ϰ * ωSq) * (M.lamE + 2 * M.μe) + M.α * ωSq * M.ρ₀ +
        √(4 * M.α * ωSq * M.β ^ 2 * M.ρ₀ +
          (-M.β ^ 2 + M.α * ωSq * M.ρ₀ + (M.ξ - M.ρ₀ * M.ϰ * ωSq) * (M.lamE + 2 * M.μe)) ^ 2)) /
      (2 * M.α * (M.lamE + 2 * M.μe)) := by rfl

/-- Exact determinant factorization of the sextic Stroh pencil `\eqref{x9}` into shear and
coupled longitudinal-void factors. -/
theorem det_void_pencil_eq (k v r : ℝ) :
    ((r ^ 2) • M.voidT k + r • (M.voidR k + (M.voidR k)ᵀ) +
        (M.voidQ k - (k ^ 2 * v ^ 2) • 1)).det =
      (1 / (M.ρ₀ ^ 3 * M.ϰ)) * (k ^ 2 * M.μe * (r ^ 2 + 1) - M.ρ₀ * k ^ 2 * v ^ 2) *
        ((k ^ 2 * (M.lamE + 2 * M.μe) * (r ^ 2 + 1) - M.ρ₀ * k ^ 2 * v ^ 2) *
          (k ^ 2 * M.α * (r ^ 2 + 1) + M.ξ - M.ρ₀ * M.ϰ * k ^ 2 * v ^ 2) -
          (r ^ 2 + 1) * M.β ^ 2 * k ^ 2) := by
  have hϰsq : √M.ϰ ^ 2 = M.ϰ := Real.sq_sqrt M.hϰ.le
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.one_apply, smul_eq_mul, voidT_apply, voidR_apply, voidQ_apply,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num [Fin.forall_fin_succ]
  field_simp [M.hρ₀.ne', M.hϰ.ne', Real.sqrt_ne_zero'.mpr M.hϰ]
  rw [hϰsq]; ring

private lemma chiritaGhiba_quad_eq {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {ωSq : ℝ}
    (hω : 0 ≤ ωSq) (K : ℝ) :
    (K * (M.lamE + 2 * M.μe) - M.ρ₀ * ωSq) * (M.α * K + M.ξ - M.ρ₀ * M.ϰ * ωSq) -
        K * M.β ^ 2 =
      M.α * (M.lamE + 2 * M.μe) * (K - M.chiritaGhibaTM ωSq) * (K - M.chiritaGhibaTP ωSq) := by
  obtain ⟨_, hlam, hα, _⟩ := M.isWaveAdmissible_iff.mp h
  have ha : 0 < M.lamE + 2 * M.μe := hlam
  let a : ℝ := M.lamE + 2 * M.μe
  have hane : a ≠ 0 := ha.ne'
  set B : ℝ := M.β ^ 2 - (M.ξ - M.ρ₀ * M.ϰ * ωSq) * a + M.α * ωSq * M.ρ₀
  set D : ℝ := 4 * M.α * ωSq * M.β ^ 2 * M.ρ₀ +
    (-M.β ^ 2 + M.α * ωSq * M.ρ₀ + (M.ξ - M.ρ₀ * M.ϰ * ωSq) * a) ^ 2
  have hD_nn : 0 ≤ D := by have := M.hρ₀; dsimp only [D]; positivity
  have hsq : √D ^ 2 = D := Real.sq_sqrt hD_nn
  have hfac : ∀ x y A α : ℝ, α ≠ 0 → A ≠ 0 →
      α * A * (x - (B - y) / (2 * α * A)) * (x - (B + y) / (2 * α * A)) =
        ((2 * α * A * x - B) ^ 2 - y ^ 2) / (4 * α * A) := fun x y A α hα' hA' ↦ by
    field_simp [hα', hA']; ring
  rw [chiritaGhibaTM_def, chiritaGhibaTP_def]
  change (K * a - M.ρ₀ * ωSq) * (M.α * K + M.ξ - M.ρ₀ * M.ϰ * ωSq) - K * M.β ^ 2 =
    M.α * a * (K - (B - √D) / (2 * M.α * a)) * (K - (B + √D) / (2 * M.α * a))
  rw [hfac K (√D) a M.α hα.ne' hane, hsq, eq_div_iff (by positivity : 4 * M.α * a ≠ 0)]
  dsimp only [D, B]; ring

/-- Chiriţă–Ghiba root factorization of the sextic pencil `\eqref{x9}` via `T_-` and `T_+`. -/
theorem det_void_pencil_eq_chiritaGhiba {M : MicroVoidsMedium} (h : M.IsWaveAdmissible)
    (k v r : ℝ) :
    ((r ^ 2) • M.voidT k + r • (M.voidR k + (M.voidR k)ᵀ) +
        (M.voidQ k - (k ^ 2 * v ^ 2) • 1)).det =
      (M.α * (M.lamE + 2 * M.μe) / (M.ρ₀ ^ 3 * M.ϰ)) *
        (k ^ 2 * M.μe * (r ^ 2 + 1) - M.ρ₀ * k ^ 2 * v ^ 2) *
        (k ^ 2 * (r ^ 2 + 1) - M.chiritaGhibaTM (k ^ 2 * v ^ 2)) *
        (k ^ 2 * (r ^ 2 + 1) - M.chiritaGhibaTP (k ^ 2 * v ^ 2)) := by
  have hq := chiritaGhiba_quad_eq h (by positivity : 0 ≤ k ^ 2 * v ^ 2) (k ^ 2 * (r ^ 2 + 1))
  rw [M.det_void_pencil_eq k v r]
  have hid : (k ^ 2 * (M.lamE + 2 * M.μe) * (r ^ 2 + 1) - M.ρ₀ * k ^ 2 * v ^ 2) *
      (k ^ 2 * M.α * (r ^ 2 + 1) + M.ξ - M.ρ₀ * M.ϰ * k ^ 2 * v ^ 2) -
      (r ^ 2 + 1) * M.β ^ 2 * k ^ 2 =
      M.α * (M.lamE + 2 * M.μe) * (k ^ 2 * (r ^ 2 + 1) - M.chiritaGhibaTM (k ^ 2 * v ^ 2)) *
        (k ^ 2 * (r ^ 2 + 1) - M.chiritaGhibaTP (k ^ 2 * v ^ 2)) := by
    rw [← hq]; ring
  rw [hid]
  ring

private lemma coupledVoidSpeedSq_le_voidDiag {M : MicroVoidsMedium} (h : M.IsWaveAdmissible)
    {k : ℝ} (hk : k ≠ 0) :
    M.coupledVoidSpeedSq k ≤ (M.α * k ^ 2 + M.ξ) / (k ^ 2 * M.ρ₀ * M.ϰ) := by
  obtain ⟨_, hlam, hα, hdet⟩ := M.isWaveAdmissible_iff.mp h
  set a : ℝ := M.lamE + 2 * M.μe
  set S : ℝ := M.ξ + k ^ 2 * a * M.ϰ + k ^ 2 * M.α
  set P : ℝ := M.ξ * a - M.β ^ 2 + k ^ 2 * M.α * a
  set D : ℝ := S ^ 2 - 4 * k ^ 2 * M.ϰ * P
  have hD_id : D = (M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ) ^ 2 + 4 * k ^ 2 * M.ϰ * M.β ^ 2 := by
    dsimp only [D, S, P]; ring
  have hsq_le : (M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ) ^ 2 ≤ D := by
    rw [hD_id]; have := M.hϰ; nlinarith [sq_nonneg (k * M.β)]
  have hle_sqrt : -(M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ) ≤ √D :=
    le_trans (neg_le_abs _) (Real.abs_le_sqrt hsq_le)
  rw [coupledVoidSpeedSq_def]
  have hden : 0 < 2 * k ^ 2 * M.ρ₀ * M.ϰ := by
    have := M.hρ₀; have := M.hϰ; positivity
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  rw [div_le_div_iff₀ hden (by have := M.hρ₀; have := M.hϰ; positivity)]
  change (S - √D) * (k ^ 2 * M.ρ₀ * M.ϰ) ≤ (M.α * k ^ 2 + M.ξ) * (2 * k ^ 2 * M.ρ₀ * M.ϰ)
  nlinarith [show 0 < k ^ 2 * M.ρ₀ * M.ϰ by have := M.hρ₀; have := M.hϰ; positivity]

/-- Positivity and diagonal interlacing bounds for the coupled longitudinal-void speeds under
`IsWaveAdmissible` and `k ≠ 0`. -/
theorem coupledVoidSpeedSq_pos_and_le_fast {M : MicroVoidsMedium} (h : M.IsWaveAdmissible)
    {k : ℝ} (hk : k ≠ 0) :
    0 < M.coupledVoidSpeedSq k ∧
      M.coupledVoidSpeedSq k ≤ M.coupledFastSpeedSq k ∧
      M.coupledVoidSpeedSq k ≤ (M.lamE + 2 * M.μe) / M.ρ₀ ∧
      (M.lamE + 2 * M.μe) / M.ρ₀ ≤ M.coupledFastSpeedSq k := by
  obtain ⟨_, hlam, hα, hdet⟩ := M.isWaveAdmissible_iff.mp h
  set a : ℝ := M.lamE + 2 * M.μe
  set S : ℝ := M.ξ + k ^ 2 * a * M.ϰ + k ^ 2 * M.α
  set P : ℝ := M.ξ * a - M.β ^ 2 + k ^ 2 * M.α * a
  set D : ℝ := S ^ 2 - 4 * k ^ 2 * M.ϰ * P
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hξ_pos : 0 < M.ξ := (mul_pos_iff_of_pos_right hlam).mp (by nlinarith [sq_nonneg M.β])
  have hS_pos : 0 < S := by dsimp only [S]; have := M.hϰ; positivity
  have hP_pos : 0 < P := by
    have h1 : 0 < M.ξ * a - M.β ^ 2 := sub_pos.mpr (by linarith)
    have h2 : 0 < k ^ 2 * M.α * a := by positivity
    dsimp only [P]; linarith
  have hD_lt : D < S ^ 2 := by
    have h1 : 0 < 4 * k ^ 2 * M.ϰ * P := by have := M.hϰ; positivity
    dsimp only [D]; linarith
  have hsqrt_lt : √D < S := (Real.sqrt_lt' hS_pos).mpr hD_lt
  have hsqrt_nn : 0 ≤ √D := Real.sqrt_nonneg D
  have hD_id : D = (M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ) ^ 2 + 4 * k ^ 2 * M.ϰ * M.β ^ 2 := by
    dsimp only [D, S, P]; ring
  have hsq_le : (M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ) ^ 2 ≤ D := by
    rw [hD_id]; have := M.hϰ; nlinarith [sq_nonneg (k * M.β)]
  have hle_sqrt : M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ ≤ √D :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hsq_le)
  have hneg_le_sqrt : -(M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ) ≤ √D :=
    le_trans (neg_le_abs _) (Real.abs_le_sqrt hsq_le)
  have hden : 0 < 2 * k ^ 2 * M.ρ₀ * M.ϰ := by
    have := M.hρ₀; have := M.hϰ; positivity
  rw [coupledVoidSpeedSq_def, coupledFastSpeedSq_def]
  change 0 < (S - √D) / (2 * k ^ 2 * M.ρ₀ * M.ϰ) ∧
      (S - √D) / (2 * k ^ 2 * M.ρ₀ * M.ϰ) ≤ (S + √D) / (2 * k ^ 2 * M.ρ₀ * M.ϰ) ∧
      (S - √D) / (2 * k ^ 2 * M.ρ₀ * M.ϰ) ≤ a / M.ρ₀ ∧
      a / M.ρ₀ ≤ (S + √D) / (2 * k ^ 2 * M.ρ₀ * M.ϰ)
  refine ⟨div_pos (sub_pos.mpr hsqrt_lt) hden,
    div_le_div_of_nonneg_right (by linarith) hden.le, ?_, ?_⟩
  · rw [div_le_div_iff₀ hden M.hρ₀]
    nlinarith [M.hρ₀, show S - (M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ) = 2 * k ^ 2 * a * M.ϰ
      by dsimp only [S]; ring]
  · rw [div_le_div_iff₀ M.hρ₀ hden]
    have hnn : 0 ≤ M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ + √D := by linarith
    nlinarith [M.hρ₀, show S + √D - 2 * k ^ 2 * a * M.ϰ =
      (M.ξ + k ^ 2 * M.α - k ^ 2 * a * M.ϰ) + √D by dsimp only [S]; ring]

/-- Strict positivity of the limiting subsonic speed `v̂(k) = min(v_t, v_m(k))`. -/
theorem limitingSpeed_pos {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k : ℝ} (hk : k ≠ 0) :
    0 < M.limitingSpeed k := by
  obtain ⟨hμ, _, _, _⟩ := M.isWaveAdmissible_iff.mp h
  rw [limitingSpeed_def, shearSpeed_def, shearSpeedSq_def, coupledVoidSpeed_def]
  exact lt_min (Real.sqrt_pos.mpr (div_pos hμ M.hρ₀))
    (Real.sqrt_pos.mpr (M.coupledVoidSpeedSq_pos_and_le_fast h hk).1)

private lemma longVoid_det_eq_planeWaveQ1Tilde (M : MicroVoidsMedium) (k ωSq : ℝ) :
    (k ^ 2 * (M.lamE + 2 * M.μe) - M.ρ₀ * ωSq) * (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq) -
        k ^ 2 * M.β ^ 2 =
      M.ρ₀ ^ 2 * M.ϰ * (M.planeWaveQ1Tilde k - ωSq • 1).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    planeWaveQ1Tilde_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero]
  rw [show (M.β * k / (M.ρ₀ * √M.ϰ)) * (M.β * k / (M.ρ₀ * √M.ϰ)) =
      (M.β * k) ^ 2 / (M.ρ₀ ^ 2 * M.ϰ) by
    rw [← sq, div_pow, mul_pow, mul_pow, Real.sq_sqrt M.hϰ.le]]
  field_simp [M.hρ₀.ne', M.hϰ.ne']

/-- Repaired Proposition 6.5: for `0 ≤ v` and `k ≠ 0` under
`IsWaveAdmissible`, the sextic Stroh pencil `\eqref{x9}` has no real roots iff
`v < M.limitingSpeed k = min(v_t, v_m(k))`. -/
theorem det_void_pencil_ne_zero_iff {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) {v : ℝ} (hv0 : 0 ≤ v) :
    (∀ r : ℝ, ((r ^ 2) • M.voidT k + r • (M.voidR k + (M.voidR k)ᵀ) +
        (M.voidQ k - (k ^ 2 * v ^ 2) • 1)).det ≠ 0) ↔
      v < M.limitingSpeed k := by
  obtain ⟨hμ, hlam, hα, _⟩ := M.isWaveAdmissible_iff.mp h
  obtain ⟨hvm_pos, hvm_le_fast, hvm_le_long, hlong_le_fast⟩ :=
    M.coupledVoidSpeedSq_pos_and_le_fast h hk
  have hvm_le_diag := M.coupledVoidSpeedSq_le_voidDiag h hk
  have hvt_nn : 0 ≤ M.shearSpeedSq := by rw [shearSpeedSq_def]; exact (div_pos hμ M.hρ₀).le
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  constructor
  · intro hne
    by_contra hv_ge; push Not at hv_ge
    rw [limitingSpeed_def, min_le_iff] at hv_ge
    rcases hv_ge with hvt_le | hvm_le
    · have hvt_nn' : 0 ≤ M.shearSpeed := by rw [shearSpeed_def]; exact Real.sqrt_nonneg _
      have hsq_le : M.shearSpeedSq ≤ v ^ 2 := by
        rw [← Real.sq_sqrt hvt_nn, ← shearSpeed_def]; nlinarith
      have harg_nn : 0 ≤ M.ρ₀ * v ^ 2 / M.μe - 1 := by
        rw [shearSpeedSq_def, div_le_iff₀ M.hρ₀] at hsq_le
        rw [sub_nonneg, le_div_iff₀ hμ]; linarith
      set r : ℝ := √(M.ρ₀ * v ^ 2 / M.μe - 1)
      have hr : r ^ 2 + 1 = M.ρ₀ * v ^ 2 / M.μe := by
        dsimp only [r]; rw [Real.sq_sqrt harg_nn]; ring
      refine hne r ?_
      rw [M.det_void_pencil_eq k v r, hr]
      have hz : k ^ 2 * M.μe * (M.ρ₀ * v ^ 2 / M.μe) - M.ρ₀ * k ^ 2 * v ^ 2 = 0 := by
        field_simp [hμ.ne']; ring
      rw [hz, mul_zero, zero_mul]
    · have hvmsq : M.coupledVoidSpeed k ^ 2 = M.coupledVoidSpeedSq k := by
        rw [coupledVoidSpeed_def, Real.sq_sqrt hvm_pos.le]
      have hvm_nn : 0 ≤ M.coupledVoidSpeed k := by
        rw [coupledVoidSpeed_def]; exact Real.sqrt_nonneg _
      have hsq_le : M.coupledVoidSpeedSq k ≤ v ^ 2 := by nlinarith
      set a : ℝ := M.lamE + 2 * M.μe
      set ωSq : ℝ := k ^ 2 * v ^ 2
      set f : ℝ → ℝ := fun K ↦ (K * a - M.ρ₀ * ωSq) * (M.α * K + M.ξ - M.ρ₀ * M.ϰ * ωSq) -
        K * M.β ^ 2
      have hf_eq : ∀ K, f K = a * M.α * (K - M.chiritaGhibaTM ωSq) * (K - M.chiritaGhibaTP ωSq) :=
        fun K ↦ by
          have hq := chiritaGhiba_quad_eq h (by positivity : 0 ≤ ωSq) K
          dsimp only [f, a] at *; linarith
      have hTM_le_TP : M.chiritaGhibaTM ωSq ≤ M.chiritaGhibaTP ωSq := by
        rw [chiritaGhibaTM_def, chiritaGhibaTP_def]
        have hrt_nn : 0 ≤ √(4 * M.α * ωSq * M.β ^ 2 * M.ρ₀ + (-M.β ^ 2 + M.α * ωSq * M.ρ₀ +
            (M.ξ - M.ρ₀ * M.ϰ * ωSq) * (M.lamE + 2 * M.μe)) ^ 2) := Real.sqrt_nonneg _
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hK_le_TP : k ^ 2 ≤ M.chiritaGhibaTP ωSq := by
        by_cases hv_fast : v ^ 2 ≤ M.coupledFastSpeedSq k
        · have hdet_nonpos : f (k ^ 2) ≤ 0 := by
            have hid : f (k ^ 2) = M.ρ₀ ^ 2 * M.ϰ * (M.planeWaveQ1Tilde k - ωSq • 1).det := by
              rw [← M.longVoid_det_eq_planeWaveQ1Tilde k ωSq]; dsimp only [f, a]; ring
            rw [hid, M.det_planeWaveQ1Tilde_sub_sq hk ωSq]
            have h1 : ωSq - k ^ 2 * M.coupledFastSpeedSq k ≤ 0 := by dsimp only [ωSq]; nlinarith
            have h2 : 0 ≤ ωSq - k ^ 2 * M.coupledVoidSpeedSq k := by dsimp only [ωSq]; nlinarith
            have := M.hϰ
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (mul_nonpos_of_nonpos_of_nonneg h1 h2)
          rw [hf_eq] at hdet_nonpos
          have haα : 0 < a * M.α := mul_pos hlam hα
          have hprod_le : (k ^ 2 - M.chiritaGhibaTM ωSq) * (k ^ 2 - M.chiritaGhibaTP ωSq) ≤ 0 :=
            nonpos_of_mul_nonpos_right (by linarith) haα
          nlinarith
        · push Not at hv_fast
          set K₀ : ℝ := M.ρ₀ * ωSq / a
          have hK_lt : k ^ 2 < K₀ := by
            rw [lt_div_iff₀ hlam]
            have h1 : a / M.ρ₀ < v ^ 2 := lt_of_le_of_lt hlong_le_fast hv_fast
            rw [div_lt_iff₀ M.hρ₀] at h1
            dsimp only [ωSq]; nlinarith
          have hfK₀ : f K₀ ≤ 0 := by
            have hz : K₀ * a - M.ρ₀ * ωSq = 0 := by
              dsimp only [K₀]; rw [div_mul_cancel₀ _ hlam.ne', sub_self]
            dsimp only [f]; rw [hz, zero_mul, zero_sub]
            have hK₀_pos : 0 < K₀ := lt_trans hk2 hK_lt
            have : 0 ≤ M.β ^ 2 := sq_nonneg _
            nlinarith
          rw [hf_eq] at hfK₀
          have haα : 0 < a * M.α := mul_pos hlam hα
          have hprod_le : (K₀ - M.chiritaGhibaTM ωSq) * (K₀ - M.chiritaGhibaTP ωSq) ≤ 0 :=
            nonpos_of_mul_nonpos_right (by linarith) haα
          have hK₀_le : K₀ ≤ M.chiritaGhibaTP ωSq := by nlinarith
          exact le_trans hK_lt.le hK₀_le
      have harg_nn : 0 ≤ M.chiritaGhibaTP ωSq / k ^ 2 - 1 := by
        rw [sub_nonneg, le_div_iff₀ hk2]; linarith
      set r : ℝ := √(M.chiritaGhibaTP ωSq / k ^ 2 - 1)
      have hr : k ^ 2 * (r ^ 2 + 1) = M.chiritaGhibaTP ωSq := by
        dsimp only [r]; rw [Real.sq_sqrt harg_nn]; field_simp [hk]; ring
      refine hne r ?_
      rw [M.det_void_pencil_eq_chiritaGhiba h k v r, hr, sub_self, mul_zero]
  · intro hv r
    rw [limitingSpeed_def] at hv
    have hvt_lt : v ^ 2 < M.shearSpeedSq := by
      have hv1 : v < M.shearSpeed := lt_of_lt_of_le hv (min_le_left _ _)
      have hsq : v ^ 2 < M.shearSpeed ^ 2 := by nlinarith
      rwa [shearSpeed_def, Real.sq_sqrt hvt_nn] at hsq
    have hvm_lt : v ^ 2 < M.coupledVoidSpeedSq k := by
      have hv2 : v < M.coupledVoidSpeed k := lt_of_lt_of_le hv (min_le_right _ _)
      have hsq : v ^ 2 < M.coupledVoidSpeed k ^ 2 := by nlinarith
      rwa [coupledVoidSpeed_def, Real.sq_sqrt hvm_pos.le] at hsq
    have hshear_pos : 0 < k ^ 2 * M.μe * (r ^ 2 + 1) - M.ρ₀ * k ^ 2 * v ^ 2 := by
      rw [shearSpeedSq_def, lt_div_iff₀ M.hρ₀] at hvt_lt
      have hlin : 0 < M.μe * (r ^ 2 + 1) - M.ρ₀ * v ^ 2 := by nlinarith [sq_nonneg r]
      rw [show k ^ 2 * M.μe * (r ^ 2 + 1) - M.ρ₀ * k ^ 2 * v ^ 2 =
        k ^ 2 * (M.μe * (r ^ 2 + 1) - M.ρ₀ * v ^ 2) by ring]
      exact mul_pos hk2 hlin
    set a : ℝ := M.lamE + 2 * M.μe
    set ωSq : ℝ := k ^ 2 * v ^ 2
    set δ : ℝ := k ^ 2 * r ^ 2
    have hδ_nn : 0 ≤ δ := by positivity
    have hlong_pos : 0 < k ^ 2 * a - M.ρ₀ * ωSq := by
      have h1 : v ^ 2 < a / M.ρ₀ := lt_of_lt_of_le hvm_lt hvm_le_long
      rw [lt_div_iff₀ M.hρ₀] at h1
      dsimp only [ωSq]; nlinarith
    have hdiag_pos : 0 < k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq := by
      have h1 : v ^ 2 < (M.α * k ^ 2 + M.ξ) / (k ^ 2 * M.ρ₀ * M.ϰ) :=
        lt_of_lt_of_le hvm_lt hvm_le_diag
      rw [lt_div_iff₀ (by have := M.hρ₀; have := M.hϰ; positivity)] at h1
      dsimp only [ωSq]; nlinarith
    have hf0_pos : 0 < (k ^ 2 * a - M.ρ₀ * ωSq) *
        (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq) - k ^ 2 * M.β ^ 2 := by
      have hid := M.longVoid_det_eq_planeWaveQ1Tilde k ωSq
      dsimp only [a] at *
      rw [hid, M.det_planeWaveQ1Tilde_sub_sq hk ωSq]
      have hf1 : ωSq - k ^ 2 * M.coupledFastSpeedSq k < 0 := by
        dsimp only [ωSq]; nlinarith [hvm_lt, hvm_le_fast]
      have hf2 : ωSq - k ^ 2 * M.coupledVoidSpeedSq k < 0 := by
        dsimp only [ωSq]; nlinarith [hvm_lt]
      have hdet_pos : 0 < (ωSq - k ^ 2 * M.coupledFastSpeedSq k) *
          (ωSq - k ^ 2 * M.coupledVoidSpeedSq k) := mul_pos_of_neg_of_neg hf1 hf2
      have : 0 < M.ρ₀ ^ 2 * M.ϰ := by have := M.hρ₀; have := M.hϰ; positivity
      exact mul_pos this hdet_pos
    have hcoeff_pos : 0 < a * (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq) - M.β ^ 2 := by
      have hle : (k ^ 2 * a - M.ρ₀ * ωSq) * (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq) ≤
          (k ^ 2 * a) * (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq) := by
        have hρω : 0 ≤ M.ρ₀ * ωSq := by have := M.hρ₀; dsimp only [ωSq]; positivity
        nlinarith
      have hk_mul : 0 < k ^ 2 * (a * (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq) - M.β ^ 2) := by
        linarith
      exact (mul_pos_iff_of_pos_left hk2).mp hk_mul
    have hquad_pos : 0 < (k ^ 2 * (M.lamE + 2 * M.μe) * (r ^ 2 + 1) - M.ρ₀ * k ^ 2 * v ^ 2) *
        (k ^ 2 * M.α * (r ^ 2 + 1) + M.ξ - M.ρ₀ * M.ϰ * k ^ 2 * v ^ 2) -
        (r ^ 2 + 1) * M.β ^ 2 * k ^ 2 := by
      have hexp : (k ^ 2 * (M.lamE + 2 * M.μe) * (r ^ 2 + 1) - M.ρ₀ * k ^ 2 * v ^ 2) *
          (k ^ 2 * M.α * (r ^ 2 + 1) + M.ξ - M.ρ₀ * M.ϰ * k ^ 2 * v ^ 2) -
          (r ^ 2 + 1) * M.β ^ 2 * k ^ 2 =
          ((k ^ 2 * a - M.ρ₀ * ωSq) * (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq) - k ^ 2 * M.β ^ 2) +
            δ * ((a * (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq) - M.β ^ 2) +
              M.α * (k ^ 2 * a - M.ρ₀ * ωSq)) + a * M.α * δ ^ 2 := by
        dsimp only [a, ωSq, δ]; ring
      rw [hexp]
      have h1 : 0 ≤ δ * ((a * (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * ωSq) - M.β ^ 2) +
          M.α * (k ^ 2 * a - M.ρ₀ * ωSq)) := by positivity
      have h2 : 0 ≤ a * M.α * δ ^ 2 := by positivity
      linarith
    rw [M.det_void_pencil_eq k v r]
    have hinv : 0 < 1 / (M.ρ₀ ^ 3 * M.ϰ) := by have := M.hρ₀; have := M.hϰ; positivity
    exact mul_ne_zero (mul_ne_zero hinv.ne' hshear_pos.ne') hquad_pos.ne'

/-- Proposition 6.2: uniform positive definiteness of the rotated Stroh
acoustic matrix `T_v(θ)` for all `θ : ℝ` and subsonic `0 ≤ v < M.limitingSpeed k`. -/
theorem subsonic_strohFamilyT_posDef {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) {v : ℝ} (hv0 : 0 ≤ v) (hv : v < M.limitingSpeed k) (θ : ℝ) :
    (Matrix.strohFamilyT (M.voidT k) (M.voidQ k - (k ^ 2 * v ^ 2) • 1)
      (M.voidR k) θ).PosDef := by
  have hY : (M.voidQ k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm :=
    (M.voidQ_isSymm k).sub (Matrix.isSymm_one.smul _)
  exact (Matrix.strohFamilyT_posDef_iff_det_pencil_ne_zero (M.voidT_posDef h hk) hY).mpr
    ((M.det_void_pencil_ne_zero_iff h hk hv0).mpr hv) θ

/-- Proposition 6.4: positive definiteness of `subsonicAcousticQ k θ v`
for all `θ : ℝ` and subsonic `0 ≤ v < M.limitingSpeed k`. -/
theorem subsonicAcousticQ_posDef {M : MicroVoidsMedium} (h : M.IsWaveAdmissible) {k : ℝ}
    (hk : k ≠ 0) {v : ℝ} (hv0 : 0 ≤ v) (hv : v < M.limitingSpeed k) (θ : ℝ) :
    (M.subsonicAcousticQ k θ v).PosDef := by
  rw [M.subsonicAcousticQ_eq_strohFamilyT k θ v]
  exact M.subsonic_strohFamilyT_posDef h hk hv0 hv (θ + Real.pi / 2)

/-- Variational characterization of the limiting speed (`\eqref{lims}` corrected to
`v_θ / cos θ`): `M.limitingSpeed k` equals the infimum of all positive roots `v > 0` of
`det (subsonicAcousticQ k θ v) = 0` over `θ ∈ (-π / 2, π / 2)`. -/
theorem limitingSpeed_eq_sInf_subsonic_roots {M : MicroVoidsMedium} (h : M.IsWaveAdmissible)
    {k : ℝ} (hk : k ≠ 0) :
    M.limitingSpeed k = sInf {v : ℝ | 0 < v ∧
      ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), (M.subsonicAcousticQ k θ v).det = 0} := by
  set S : Set ℝ := {v : ℝ | 0 < v ∧
    ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), (M.subsonicAcousticQ k θ v).det = 0}
  have hmem : M.limitingSpeed k ∈ S := by
    refine ⟨M.limitingSpeed_pos h hk, 0,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have h0 : M.subsonicAcousticQ k 0 (M.limitingSpeed k) =
        M.voidQ k - (k ^ 2 * M.limitingSpeed k ^ 2) • 1 := by
      simp [subsonicAcousticQ_def, directionalAcousticQ_def]
    have hdet := M.det_void_pencil_eq k (M.limitingSpeed k) 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, zero_add]
      at hdet
    rw [h0, hdet]
    rcases le_total M.shearSpeed (M.coupledVoidSpeed k) with hle | hle
    · have hlim : M.limitingSpeed k = M.shearSpeed := by
        rw [limitingSpeed_def, min_eq_left hle]
      obtain ⟨hμ, _, _, _⟩ := M.isWaveAdmissible_iff.mp h
      have hsq : M.limitingSpeed k ^ 2 = M.μe / M.ρ₀ := by
        rw [hlim, shearSpeed_def, shearSpeedSq_def, Real.sq_sqrt (div_pos hμ M.hρ₀).le]
      rw [hsq]
      have hz : k ^ 2 * M.μe * 1 - M.ρ₀ * k ^ 2 * (M.μe / M.ρ₀) = 0 := by
        field_simp [M.hρ₀.ne']; ring
      rw [hz, mul_zero, zero_mul]
    · have hlim : M.limitingSpeed k = M.coupledVoidSpeed k := by
        rw [limitingSpeed_def, min_eq_right hle]
      have hvm_pos := (M.coupledVoidSpeedSq_pos_and_le_fast h hk).1
      have hsq : M.limitingSpeed k ^ 2 = M.coupledVoidSpeedSq k := by
        rw [hlim, coupledVoidSpeed_def, Real.sq_sqrt hvm_pos.le]
      have hdet0 : (M.planeWaveQ1Tilde k - (k ^ 2 * M.coupledVoidSpeedSq k) • 1).det = 0 := by
        rw [M.det_planeWaveQ1Tilde_sub_sq hk (k ^ 2 * M.coupledVoidSpeedSq k), sub_self, mul_zero]
      have hid : (k ^ 2 * (M.lamE + 2 * M.μe) * 1 - M.ρ₀ * k ^ 2 *
            M.limitingSpeed k ^ 2) * (k ^ 2 * M.α * 1 + M.ξ - M.ρ₀ * M.ϰ * k ^ 2 *
            M.limitingSpeed k ^ 2) - 1 * M.β ^ 2 * k ^ 2 =
          M.ρ₀ ^ 2 * M.ϰ * (M.planeWaveQ1Tilde k - (k ^ 2 * M.coupledVoidSpeedSq k) • 1).det := by
        rw [hsq, show (k ^ 2 * (M.lamE + 2 * M.μe) * 1 - M.ρ₀ * k ^ 2 * M.coupledVoidSpeedSq k) *
            (k ^ 2 * M.α * 1 + M.ξ - M.ρ₀ * M.ϰ * k ^ 2 * M.coupledVoidSpeedSq k) -
            1 * M.β ^ 2 * k ^ 2 =
          (k ^ 2 * (M.lamE + 2 * M.μe) - M.ρ₀ * (k ^ 2 * M.coupledVoidSpeedSq k)) *
            (k ^ 2 * M.α + M.ξ - M.ρ₀ * M.ϰ * (k ^ 2 * M.coupledVoidSpeedSq k)) -
            k ^ 2 * M.β ^ 2 by ring]
        exact M.longVoid_det_eq_planeWaveQ1Tilde k (k ^ 2 * M.coupledVoidSpeedSq k)
      rw [hid, hdet0, mul_zero, mul_zero]
  have hlb : ∀ v ∈ S, M.limitingSpeed k ≤ v := by
    rintro v ⟨hv0, θ, _, hdet⟩
    by_contra hlt; push Not at hlt
    exact (M.subsonicAcousticQ_posDef h hk hv0.le hlt θ).det_pos.ne' hdet
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨0, fun _ hv ↦ hv.1.le⟩ hmem)

end MicroVoidsMedium

/-- Counterexample to `\eqref{condspeed3}` (Proposition 6.5, `waves-voids.tex:1119`):
for `μ_e = λ_e = 1, α = ξ = 4, β = 0, ρ₀ = ϰ = 1` (`HasPositiveEnergy`), `k = 1`, and
`v = 3 / 2`, we have `v² = 9 / 4 < 3 = min{v_s², v_m²}`, yet the real root `r = √5 / 2` makes the
characteristic determinant `\eqref{x9}` vanish. -/
theorem prop65_shear_counterexample :
    ∃ (M : MicroVoidsMedium) (v r : ℝ),
      M.HasPositiveEnergy ∧ M.IsWaveAdmissible ∧ 0 < v ∧
        v ^ 2 < min M.longitudinalSpeedSq (M.coupledVoidSpeedSq 1) ∧
        ((r ^ 2) • M.voidT 1 + r • (M.voidR 1 + (M.voidR 1)ᵀ) +
          (M.voidQ 1 - (1 ^ 2 * v ^ 2) • 1)).det = 0 := by
  let M : MicroVoidsMedium :=
    { ρ₀ := 1, ϰ := 1, μe := 1, lamE := 1, α := 4, ξ := 4, β := 0,
      hρ₀ := by norm_num, hϰ := by norm_num }
  have hpe : M.HasPositiveEnergy := by norm_num [M, MicroVoidsMedium.hasPositiveEnergy_iff]
  have hsqrt25 : √(25 : ℝ) = 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hvm : M.coupledVoidSpeedSq 1 = 3 := by
    simp only [M, MicroVoidsMedium.coupledVoidSpeedSq_def]
    norm_num [hsqrt25]
  have hvs : M.longitudinalSpeedSq = 3 := by
    norm_num [M, MicroVoidsMedium.longitudinalSpeedSq_def]
  refine ⟨M, 3 / 2, √5 / 2, hpe, hpe.isWaveAdmissible, by norm_num, ?_, ?_⟩
  · rw [hvs, hvm]; norm_num
  · rw [M.det_void_pencil_eq 1 (3 / 2) (√5 / 2)]
    have hsq5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hlin : (√(5 : ℝ) / 2) ^ 2 + 1 = 9 / 4 := by
      rw [div_pow, hsq5]; norm_num
    simp only [M]
    norm_num [hlin]

/-- Counterexample to `\eqref{lims}` (`waves-voids.tex:1056`): omitting `1 / cos θ` in `v_θ`
gives `sInf {v_θ > 0 | ∃ θ ∈ (-π / 2, π / 2), det(𝒬_θ - k² v_θ² 1) = 0} ≤ 3 / 2 < 2 =
M.limitingSpeed 1` for `μ_e = 4, λ_e = 1, α = 1, ξ = 5, β = 0, ρ₀ = ϰ = 1, k = 1`
(`HasPositiveEnergy`). -/
theorem lims_unscaled_counterexample :
    ∃ (M : MicroVoidsMedium) (k : ℝ),
      M.HasPositiveEnergy ∧ M.IsWaveAdmissible ∧ 0 < k ∧
        sInf {vθ : ℝ | 0 < vθ ∧
          ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
            (M.directionalAcousticQ k θ - (k ^ 2 * vθ ^ 2) • 1).det = 0} <
          M.limitingSpeed k := by
  let M : MicroVoidsMedium :=
    { ρ₀ := 1, ϰ := 1, μe := 4, lamE := 1, α := 1, ξ := 5, β := 0,
      hρ₀ := by norm_num, hϰ := by norm_num }
  have hpe : M.HasPositiveEnergy := by norm_num [M, MicroVoidsMedium.hasPositiveEnergy_iff]
  have hdet0 : (M.directionalAcousticQ 1 (Real.pi / 3) -
      (1 ^ 2 * (3 / 2 : ℝ) ^ 2) • 1).det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [M, MicroVoidsMedium.directionalAcousticQ_def, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul,
      MicroVoidsMedium.voidT_apply, MicroVoidsMedium.voidR_apply, MicroVoidsMedium.voidQ_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    norm_num
    have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_4 : √(3 : ℝ) ^ 4 = 9 := by
      calc √(3 : ℝ) ^ 4 = (√(3 : ℝ) ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hsq3]; norm_num
    have hsq3_6 : √(3 : ℝ) ^ 6 = 27 := by
      calc √(3 : ℝ) ^ 6 = (√(3 : ℝ) ^ 2) ^ 3 := by ring
        _ = 27 := by rw [hsq3]; norm_num
    ring_nf
    rw [hsq3, hsq3_4, hsq3_6]
    norm_num
  have hmem : (3 / 2 : ℝ) ∈ {vθ : ℝ | 0 < vθ ∧
      ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        (M.directionalAcousticQ 1 θ - (1 ^ 2 * vθ ^ 2) • 1).det = 0} :=
    ⟨by norm_num, Real.pi / 3, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hdet0⟩
  have hinf_le : sInf {vθ : ℝ | 0 < vθ ∧
      ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        (M.directionalAcousticQ 1 θ - (1 ^ 2 * vθ ^ 2) • 1).det = 0} ≤ 3 / 2 :=
    csInf_le ⟨0, fun _ hv ↦ hv.1.le⟩ hmem
  have hsqrt9 : √(9 : ℝ) = 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  have hvm_sq : M.coupledVoidSpeedSq 1 = 6 := by
    simp only [M, MicroVoidsMedium.coupledVoidSpeedSq_def]
    norm_num [hsqrt9]
  have hvt : M.shearSpeed = 2 := by
    rw [MicroVoidsMedium.shearSpeed_def, MicroVoidsMedium.shearSpeedSq_def]
    simp only [M]
    norm_num [show √(4 : ℝ) = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
  have hvm_gt : 2 < M.coupledVoidSpeed 1 := by
    rw [MicroVoidsMedium.coupledVoidSpeed_def, hvm_sq]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlim : M.limitingSpeed 1 = 2 := by
    rw [MicroVoidsMedium.limitingSpeed_def, hvt]
    exact min_eq_left hvm_gt.le
  refine ⟨M, 1, hpe, hpe.isWaveAdmissible, by norm_num, ?_⟩
  linarith

end Section6LimitingSpeed

end Papers.arxiv_2309_16147
end
