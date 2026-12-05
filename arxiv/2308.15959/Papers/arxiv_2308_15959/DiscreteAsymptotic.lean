module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v1),
   https://arxiv.org/abs/2308.15959v1, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2308_15959.MoutardTransform

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete Asymptotic Nets and the Discrete Moutard Equation

Formalization of Section 2.3 of Adam Doliwa,
*Bäcklund transformations as integrable discretization. The geometric approach*
(`arXiv:2308.15959v1`, `OCNMP_Special_1_Doliwa.tex`, lines 443–484, and Figure 1 / `d-as.pdf`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_15959.IsDiscreteAsymptoticNet`: Sauer's five-point coplanarity condition
  for discrete asymptotic nets $\boldsymbol{r} : \mathbb{Z}^2 \to \mathbb{R}^3$.
* `Papers.arxiv_2308_15959.discreteLelieuvre_edge_orthogonal_fst`,
  `Papers.arxiv_2308_15959.discreteLelieuvre_edge_orthogonal_snd`,
  `Papers.arxiv_2308_15959.discreteLelieuvre_coplanar`, and
  `Papers.arxiv_2308_15959.discreteLelieuvre_osculatingPlanes_eq`: discrete Lelieuvre surfaces
  are discrete asymptotic nets whose discrete coordinate-curve osculating planes coincide with the
  common five-point tangent plane orthogonal to $\boldsymbol{\nu}^{m,n}$.
* `Papers.arxiv_2308_15959.discreteLelieuvre_cross_compat`,
  `Papers.arxiv_2308_15959.discreteMoutard_of_discreteLelieuvre`,
  `Papers.arxiv_2308_15959.moutardPermutability_formula_of_isMoutardTransformOn`, and
  `Papers.arxiv_2308_15959.discreteMoutard_of_moutardPermutability`: derivation of the Moutard
  algebraic superposition formula from first-order Moutard transforms and of the discrete Moutard
  equation $\boldsymbol{\nu}^{m+1,n+1} - \boldsymbol{\nu}^{m,n} = f^{m,n}
  (\boldsymbol{\nu}^{m+1,n} - \boldsymbol{\nu}^{m,n+1})$ from quadrilateral closure and from
  an iterated lattice of Moutard transformations.
* `Papers.arxiv_2308_15959.discreteLelieuvre_orientationFlip` and
  `Papers.arxiv_2308_15959.discreteMoutard_orientationFlip`: behavior of the discrete Lelieuvre
  and discrete Moutard equations under the alternating normal orientation flip
  $\boldsymbol{\nu}^{m,n} \mapsto (-1)^n \boldsymbol{\nu}^{m,n}$.
* `Papers.arxiv_2308_15959.discreteSaddleNormal`,
  `Papers.arxiv_2308_15959.discreteSaddleNet`,
  `Papers.arxiv_2308_15959.discreteLelieuvre_discreteSaddle`,
  `Papers.arxiv_2308_15959.isDiscreteAsymptoticNet_discreteSaddle`,
  `Papers.arxiv_2308_15959.discreteMoutard_discreteSaddle`, and
  `Papers.arxiv_2308_15959.discreteSaddleNet_not_collinear_origin`: explicit three-dimensional
  discrete Lelieuvre and discrete asymptotic net witnesses with noncollinear coordinate curves.
* `Papers.arxiv_2308_15959.expMoutardLatticeNu`,
  `Papers.arxiv_2308_15959.expMoutardLatticeTheta₁`,
  `Papers.arxiv_2308_15959.expMoutardLatticeTheta₂`,
  `Papers.arxiv_2308_15959.expMoutardLatticeTheta₂₁`,
  `Papers.arxiv_2308_15959.expMoutardLatticeTheta₁₂`,
  `Papers.arxiv_2308_15959.expMoutardLatticePot₁₂`, and
  `Papers.arxiv_2308_15959.expMoutardLattice_valid`: global $\mathbb{Z}^2 \times \mathbb{R}^2$
  exponential lattice instantiating `discreteMoutard_of_moutardPermutability` on `Set.univ` with
  non-degenerate discrete Moutard potential $f = 2$.

## Source correspondence

* Section 2.2 (`OCNMP_Special_1_Doliwa.tex`, lines 418–431):
  * Theorem 2.4, Eq. `(2.16)`: `moutardPermutability_formula_of_isMoutardTransformOn`.
* Section 2.3 (`OCNMP_Special_1_Doliwa.tex`, lines 443–484, and `d-as.pdf`):
  * Proposition 2.6, Corollary 2.7, and Remark (lines 455–457):
    `discreteLelieuvre_edge_orthogonal_fst`, `discreteLelieuvre_edge_orthogonal_snd`,
    `discreteLelieuvre_coplanar`, `discreteLelieuvre_osculatingPlanes_eq`.
  * Definition 2.1: `IsDiscreteAsymptoticNet`.
  * Corollary 2.8, Eq. `(2.18)`: `discreteLelieuvre_cross_compat`,
    `discreteMoutard_of_discreteLelieuvre`, `discreteMoutard_of_moutardPermutability`.
  * Remark (line 477): `discreteLelieuvre_orientationFlip`, `discreteMoutard_orientationFlip`.
-/

public section

open Matrix Set WithLp
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2308_15959

/-! ### 1. Local Cross-Product Helpers -/

section Helpers

private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

@[local simp] private lemma cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i; simp [cross3_def]

private lemma cross3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) : cross3 u v = -cross3 v u := by
  rw [cross3_def, cross3_def, ← WithLp.toLp_neg, cross_anticomm]

@[local simp] private lemma cross3_zero_left (u : EuclideanSpace ℝ (Fin 3)) : cross3 0 u = 0 := by
  ext i; simp [cross3_def]

@[local simp] private lemma cross3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3 u 0 = 0 := by
  ext i; simp [cross3_def]

@[local simp] private lemma cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by ext i; simp [cross3_def]

@[local simp] private lemma cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by ext i; simp [cross3_def, map_smul]

private lemma cross3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (-v) = -cross3 u v := by
  rw [← neg_one_smul ℝ v, cross3_smul_right, neg_one_smul]

private lemma cross3_sub_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u - v) w = cross3 u w - cross3 v w := by ext i; simp [cross3_def]

private lemma cross3_sub_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v - w) = cross3 u v - cross3 u w := by ext i; simp [cross3_def, map_sub]

@[local simp] private lemma inner_self_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫ = 0 := by rw [inner_eq_dotProduct, ofLp_cross3, dot_self_cross]

@[local simp] private lemma inner_cross3_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫ = 0 := by rw [inner_eq_dotProduct, ofLp_cross3, dot_cross_self]

@[local simp] private lemma inner_cross3_left_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, u⟫ = 0 := by rw [real_inner_comm, inner_self_cross3]

@[local simp] private lemma inner_cross3_right_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, v⟫ = 0 := by rw [real_inner_comm, inner_cross3_self]

private lemma cross3_cross3_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  ext i
  simpa [inner_eq_dotProduct, dotProduct_comm v.ofLp u.ofLp] using
    congrFun (cross_cross_eq_smul_sub_smul' u.ofLp v.ofLp w.ofLp) i

private lemma ext_fin3 {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[local simp] private lemma vec3_val_two {α : Type*} (a b c : α) :
    ![a, b, c] (2 : Fin 3) = c := rfl

private lemma contDiffOn_partialFst_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E}
    (hc : ContDiffOn ℝ 1 c Ω) (hF : ContDiffOn ℝ 1 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun q ↦ c q • F q) p = partialFst c p • F p + c p • partialFst F p :=
  partialFst_smul (hc.differentiableAt_fst hΩ le_rfl hp) (hF.differentiableAt_fst hΩ le_rfl hp)

private lemma contDiffOn_partialSnd_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E}
    (hc : ContDiffOn ℝ 1 c Ω) (hF : ContDiffOn ℝ 1 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun q ↦ c q • F q) p = partialSnd c p • F p + c p • partialSnd F p :=
  partialSnd_smul (hc.differentiableAt_snd hΩ le_rfl hp) (hF.differentiableAt_snd hΩ le_rfl hp)

private lemma contDiffOn_partialFst_mul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F G : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun q ↦ F q * G q) p = partialFst F p * G p + F p * partialFst G p :=
  partialFst_mul (hF.differentiableAt_fst hΩ le_rfl hp) (hG.differentiableAt_fst hΩ le_rfl hp)

private lemma contDiffOn_partialSnd_mul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F G : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun q ↦ F q * G q) p = partialSnd F p * G p + F p * partialSnd G p :=
  partialSnd_mul (hF.differentiableAt_snd hΩ le_rfl hp) (hG.differentiableAt_snd hΩ le_rfl hp)

private lemma permutability_formula_elim
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (hs : s * s = 1)
    {θ₁ θ₂ θ₂₁ θ₁₂ P θ₁d θ₂d θ₂₁d θ₁₂d : ℝ}
    {ν ν₁ ν₂ ν₁₂ νd ν₁d ν₂d ν₁₂d : E}
    (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) (hP : P ≠ 0)
    (hp1 : P = -θ₁ * θ₂₁) (hp2 : P = θ₂ * θ₁₂)
    (h1 : θ₁d • ν₁ + θ₁ • ν₁d = s • (θ₁d • ν - θ₁ • νd))
    (h2 : θ₂d • ν₂ + θ₂ • ν₂d = s • (θ₂d • ν - θ₂ • νd))
    (h21 : θ₁d * θ₂₁ + θ₁ * θ₂₁d = s * (θ₁d * θ₂ - θ₁ * θ₂d))
    (h12 : θ₂d * θ₁₂ + θ₂ * θ₁₂d = s * (θ₂d * θ₁ - θ₂ * θ₁d))
    (h1_2 : θ₂₁d • ν₁₂ + θ₂₁ • ν₁₂d = s • (θ₂₁d • ν₁ - θ₂₁ • ν₁d))
    (h2_1 : θ₁₂d • ν₁₂ + θ₁₂ • ν₁₂d = s • (θ₁₂d • ν₂ - θ₁₂ • ν₂d))
    (hW : θ₁d * θ₂ ≠ θ₁ * θ₂d) :
    ν₁₂ - ν = (θ₁ * θ₂ / P) • (ν₁ - ν₂) := by
  let W : ℝ := θ₁d * θ₂ - θ₁ * θ₂d
  have hW_ne : W ≠ 0 := sub_ne_zero.mpr hW
  have hθ₂₁_val : θ₂₁ = -P / θ₁ := by rw [hp1]; field_simp
  have hθ₁₂_val : θ₁₂ = P / θ₂ := by rw [hp2]; field_simp
  have hθ₂₁d_val : θ₂₁d = (s * W - θ₁d * θ₂₁) / θ₁ := by
    have : θ₁ * θ₂₁d = s * W - θ₁d * θ₂₁ := by simp only [W]; linarith [h21]
    rw [← this]; field_simp
  have hθ₁₂d_val : θ₁₂d = (-s * W - θ₂d * θ₁₂) / θ₂ := by
    have : θ₂ * θ₁₂d = -s * W - θ₂d * θ₁₂ := by simp only [W]; linarith [h12]
    rw [← this]; field_simp
  have hν₁d : ν₁d = (s * θ₁d / θ₁) • ν - (θ₁d / θ₁) • ν₁ - s • νd := by
    refine smul_right_injective E hθ₁ ?_
    calc θ₁ • ν₁d = (θ₁d • ν₁ + θ₁ • ν₁d) - θ₁d • ν₁ := by module
      _ = s • (θ₁d • ν - θ₁ • νd) - θ₁d • ν₁ := by rw [h1]
      _ = θ₁ • ((s * θ₁d / θ₁) • ν - (θ₁d / θ₁) • ν₁ - s • νd) := by
        simp only [smul_sub, smul_smul, mul_div_cancel₀ _ hθ₁]; module
  have hν₂d : ν₂d = (s * θ₂d / θ₂) • ν - (θ₂d / θ₂) • ν₂ - s • νd := by
    refine smul_right_injective E hθ₂ ?_
    calc θ₂ • ν₂d = (θ₂d • ν₂ + θ₂ • ν₂d) - θ₂d • ν₂ := by module
      _ = s • (θ₂d • ν - θ₂ • νd) - θ₂d • ν₂ := by rw [h2]
      _ = θ₂ • ((s * θ₂d / θ₂) • ν - (θ₂d / θ₂) • ν₂ - s • νd) := by
        simp only [smul_sub, smul_smul, mul_div_cancel₀ _ hθ₂]; module
  have hcomb : θ₁ • (θ₂₁d • ν₁₂ + θ₂₁ • ν₁₂d) + θ₂ • (θ₁₂d • ν₁₂ + θ₁₂ • ν₁₂d) =
      θ₁ • (s • (θ₂₁d • ν₁ - θ₂₁ • ν₁d)) + θ₂ • (s • (θ₁₂d • ν₂ - θ₁₂ • ν₂d)) := by
    rw [h1_2, h2_1]
  have hcL : θ₁ * θ₂₁d + θ₂ * θ₁₂d = P * W / (θ₁ * θ₂) := by
    rw [hθ₂₁d_val, hθ₁₂d_val, hθ₂₁_val, hθ₁₂_val]; field_simp; ring
  have hc0 : θ₁ * θ₂₁ + θ₂ * θ₁₂ = 0 := by rw [hθ₂₁_val, hθ₁₂_val]; field_simp; ring
  have hcR_nu : -(θ₁ * s * θ₂₁ * (s * θ₁d / θ₁)) - θ₂ * s * θ₁₂ * (s * θ₂d / θ₂) =
      P * W / (θ₁ * θ₂) := by
    rw [hθ₂₁_val, hθ₁₂_val]
    calc -(θ₁ * s * (-P / θ₁) * (s * θ₁d / θ₁)) -
          θ₂ * s * (P / θ₂) * (s * θ₂d / θ₂)
        = (s * s) * (P * (θ₁d * θ₂ - θ₁ * θ₂d) / (θ₁ * θ₂)) := by field_simp
      _ = P * W / (θ₁ * θ₂) := by rw [hs, one_mul]
  have hcR_nu1 : θ₁ * s * θ₂₁d + θ₁ * s * θ₂₁ * (θ₁d / θ₁) = W := by
    rw [hθ₂₁d_val]
    calc θ₁ * s * ((s * W - θ₁d * θ₂₁) / θ₁) + θ₁ * s * θ₂₁ * (θ₁d / θ₁)
        = (s * s) * W := by field_simp; ring
      _ = W := by rw [hs, one_mul]
  have hcR_nu2 : θ₂ * s * θ₁₂d + θ₂ * s * θ₁₂ * (θ₂d / θ₂) = -W := by
    rw [hθ₁₂d_val]
    calc θ₂ * s * ((-s * W - θ₂d * θ₁₂) / θ₂) + θ₂ * s * θ₁₂ * (θ₂d / θ₂)
        = -((s * s) * W) := by field_simp; ring
      _ = -W := by rw [hs, one_mul]
  have hcd : θ₁ * s * θ₂₁ * s + θ₂ * s * θ₁₂ * s = 0 := by
    calc θ₁ * s * θ₂₁ * s + θ₂ * s * θ₁₂ * s
        = (s * s) * (θ₁ * θ₂₁ + θ₂ * θ₁₂) := by ring
      _ = 0 := by rw [hc0, mul_zero]
  have hL : θ₁ • (θ₂₁d • ν₁₂ + θ₂₁ • ν₁₂d) + θ₂ • (θ₁₂d • ν₁₂ + θ₁₂ • ν₁₂d) =
      (P * W / (θ₁ * θ₂)) • ν₁₂ := by
    calc θ₁ • (θ₂₁d • ν₁₂ + θ₂₁ • ν₁₂d) + θ₂ • (θ₁₂d • ν₁₂ + θ₁₂ • ν₁₂d)
        = (θ₁ * θ₂₁d + θ₂ * θ₁₂d) • ν₁₂ + (θ₁ * θ₂₁ + θ₂ * θ₁₂) • ν₁₂d := by module
      _ = (P * W / (θ₁ * θ₂)) • ν₁₂ := by rw [hcL, hc0, zero_smul, add_zero]
  have hR : θ₁ • (s • (θ₂₁d • ν₁ - θ₂₁ • ν₁d)) + θ₂ • (s • (θ₁₂d • ν₂ - θ₁₂ • ν₂d)) =
      (P * W / (θ₁ * θ₂)) • ν + W • (ν₁ - ν₂) := by
    rw [hν₁d, hν₂d]
    calc θ₁ • (s • (θ₂₁d • ν₁ - θ₂₁ • ((s * θ₁d / θ₁) • ν - (θ₁d / θ₁) • ν₁ - s • νd))) +
          θ₂ • (s • (θ₁₂d • ν₂ - θ₁₂ • ((s * θ₂d / θ₂) • ν - (θ₂d / θ₂) • ν₂ - s • νd)))
        = (-(θ₁ * s * θ₂₁ * (s * θ₁d / θ₁)) - θ₂ * s * θ₁₂ * (s * θ₂d / θ₂)) • ν +
          (θ₁ * s * θ₂₁d + θ₁ * s * θ₂₁ * (θ₁d / θ₁)) • ν₁ +
          (θ₂ * s * θ₁₂d + θ₂ * s * θ₁₂ * (θ₂d / θ₂)) • ν₂ +
          (θ₁ * s * θ₂₁ * s + θ₂ * s * θ₁₂ * s) • νd := by module
      _ = (P * W / (θ₁ * θ₂)) • ν + W • (ν₁ - ν₂) := by
          rw [hcR_nu, hcR_nu1, hcR_nu2, hcd, zero_smul, add_zero]; module
  have hmain : (P * W / (θ₁ * θ₂)) • (ν₁₂ - ν) = W • (ν₁ - ν₂) := by
    have heq : (P * W / (θ₁ * θ₂)) • ν₁₂ = (P * W / (θ₁ * θ₂)) • ν + W • (ν₁ - ν₂) :=
      hL.symm.trans (hcomb.trans hR)
    calc (P * W / (θ₁ * θ₂)) • (ν₁₂ - ν)
        = (P * W / (θ₁ * θ₂)) • ν₁₂ - (P * W / (θ₁ * θ₂)) • ν := smul_sub _ _ _
      _ = W • (ν₁ - ν₂) := by rw [heq]; module
  have hfac_ne : P * W / (θ₁ * θ₂) ≠ 0 :=
    div_ne_zero (mul_ne_zero hP hW_ne) (mul_ne_zero hθ₁ hθ₂)
  refine smul_right_injective E hfac_ne ?_
  calc (P * W / (θ₁ * θ₂)) • (ν₁₂ - ν)
      = W • (ν₁ - ν₂) := hmain
    _ = (P * W / (θ₁ * θ₂)) • ((θ₁ * θ₂ / P) • (ν₁ - ν₂)) := by
      rw [smul_smul]; congr 1; field_simp

end Helpers

/-! ### 2. Discrete Asymptotic Nets and the Discrete Moutard Equation -/

section DiscreteAsymptotic

/-- A lattice map `r : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)` is a discrete asymptotic net if at
every lattice vertex `(m, n)`, the five-point star `r (m, n)`, `r (m ± 1, n)`, `r (m, n ± 1)`
is coplanar. -/
def IsDiscreteAsymptoticNet (r : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ m n : ℤ, Coplanar ℝ
    ({r (m, n), r (m + 1, n), r (m - 1, n), r (m, n + 1), r (m, n - 1)} :
      Set (EuclideanSpace ℝ (Fin 3)))

/-- Definitional unfolding of `IsDiscreteAsymptoticNet`. -/
theorem isDiscreteAsymptoticNet_def (r : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) :
    IsDiscreteAsymptoticNet r ↔
      ∀ m n : ℤ, Coplanar ℝ
        ({r (m, n), r (m + 1, n), r (m - 1, n), r (m, n + 1), r (m, n - 1)} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

/-- Characterization of `IsDiscreteAsymptoticNet`. -/
@[simp, grind =]
theorem isDiscreteAsymptoticNet_iff (r : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) :
    IsDiscreteAsymptoticNet r ↔
      ∀ m n : ℤ, Coplanar ℝ
        ({r (m, n), r (m + 1, n), r (m - 1, n), r (m, n + 1), r (m, n - 1)} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

/-- Edge orthogonality in the first lattice direction for discrete Lelieuvre nets:
`r (m + 1, n) - r (m, n)` is orthogonal to both `ν (m, n)` and `ν (m + 1, n)`. -/
theorem discreteLelieuvre_edge_orthogonal_fst
    (r ν : ℤ × ℤ → EuclideanSpace ℝ (Fin 3))
    (hr₁ : ∀ m n : ℤ, r (m + 1, n) - r (m, n) = cross3 (ν (m + 1, n)) (ν (m, n)))
    (m n : ℤ) :
    ⟪r (m + 1, n) - r (m, n), ν (m, n)⟫ = 0 ∧
    ⟪r (m + 1, n) - r (m, n), ν (m + 1, n)⟫ = 0 := by
  rw [hr₁ m n]; exact ⟨inner_cross3_right_self _ _, inner_cross3_left_self _ _⟩

/-- Edge orthogonality in the second lattice direction for discrete Lelieuvre nets:
`r (m, n + 1) - r (m, n)` is orthogonal to both `ν (m, n)` and `ν (m, n + 1)`. -/
theorem discreteLelieuvre_edge_orthogonal_snd
    (r ν : ℤ × ℤ → EuclideanSpace ℝ (Fin 3))
    (hr₂ : ∀ m n : ℤ, r (m, n + 1) - r (m, n) = cross3 (ν (m, n + 1)) (ν (m, n)))
    (m n : ℤ) :
    ⟪r (m, n + 1) - r (m, n), ν (m, n)⟫ = 0 ∧
    ⟪r (m, n + 1) - r (m, n), ν (m, n + 1)⟫ = 0 := by
  rw [hr₂ m n]; exact ⟨inner_cross3_right_self _ _, inner_cross3_left_self _ _⟩

private lemma discreteLelieuvre_vectorSpan_le_orth
    (r ν : ℤ × ℤ → EuclideanSpace ℝ (Fin 3))
    (hr₁ : ∀ m n : ℤ, r (m + 1, n) - r (m, n) = cross3 (ν (m + 1, n)) (ν (m, n)))
    (hr₂ : ∀ m n : ℤ, r (m, n + 1) - r (m, n) = cross3 (ν (m, n + 1)) (ν (m, n)))
    (m n : ℤ) :
    vectorSpan ℝ ({r (m, n), r (m + 1, n), r (m - 1, n), r (m, n + 1), r (m, n - 1)} :
      Set (EuclideanSpace ℝ (Fin 3))) ≤ (ℝ ∙ ν (m, n))ᗮ := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {r (m, n), r (m + 1, n), r (m - 1, n), r (m, n + 1), r (m, n - 1)}
  have hm : (m - 1) + 1 = m := sub_add_cancel m 1
  have hn : (n - 1) + 1 = n := sub_add_cancel n 1
  have horth : ∀ q ∈ S, ⟪q - r (m, n), ν (m, n)⟫ = 0 := by
    intro q hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact (discreteLelieuvre_edge_orthogonal_fst r ν hr₁ m n).1
    · have h1 := (discreteLelieuvre_edge_orthogonal_fst r ν hr₁ (m - 1) n).2
      rw [hm] at h1
      have hback : r (m - 1, n) - r (m, n) = -(r (m, n) - r (m - 1, n)) := by abel
      rw [hback, inner_neg_left, h1, neg_zero]
    · exact (discreteLelieuvre_edge_orthogonal_snd r ν hr₂ m n).1
    · have h1 := (discreteLelieuvre_edge_orthogonal_snd r ν hr₂ m (n - 1)).2
      rw [hn] at h1
      have hback : r (m, n - 1) - r (m, n) = -(r (m, n) - r (m, n - 1)) := by abel
      rw [hback, inner_neg_left, h1, neg_zero]
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
  change ⟪x - y, ν (m, n)⟫ = 0
  have hxy : x - y = (x - r (m, n)) - (y - r (m, n)) := by abel
  rw [hxy, inner_sub_left, horth x hx, horth y hy, sub_zero]

private lemma finrank_orth_singleton_two {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ = 2 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at hsum
  exact Nat.add_left_cancel (hsum.trans (by decide))

/-- Every discrete Lelieuvre net (`r(m+1, n) - r(m, n) = ν(m+1, n) × ν(m, n)` and
`r(m, n+1) - r(m, n) = ν(m, n+1) × ν(m, n)`) is a discrete asymptotic net, with the five-point
star at `(m, n)` lying in the plane orthogonal to `ν (m, n)`. -/
theorem discreteLelieuvre_coplanar
    (r ν : ℤ × ℤ → EuclideanSpace ℝ (Fin 3))
    (hr₁ : ∀ m n : ℤ, r (m + 1, n) - r (m, n) = cross3 (ν (m + 1, n)) (ν (m, n)))
    (hr₂ : ∀ m n : ℤ, r (m, n + 1) - r (m, n) = cross3 (ν (m, n + 1)) (ν (m, n))) :
    IsDiscreteAsymptoticNet r := by
  intro m n
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {r (m, n), r (m + 1, n), r (m - 1, n), r (m, n + 1), r (m, n - 1)}
  have hm : (m - 1) + 1 = m := sub_add_cancel m 1
  have hn : (n - 1) + 1 = n := sub_add_cancel n 1
  by_cases hν : ν (m, n) = 0
  · have hS_eq : S = {r (m, n)} := by
      ext q
      simp only [S, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · rfl
        · rw [← sub_eq_zero, hr₁ m n, hν, cross3_zero_right]
        · have hsub : r (m, n) - r (m - 1, n) = cross3 (ν (m, n)) (ν (m - 1, n)) := by
            simpa [hm] using hr₁ (m - 1) n
          rw [hν, cross3_zero_left, sub_eq_zero] at hsub; exact hsub.symm
        · rw [← sub_eq_zero, hr₂ m n, hν, cross3_zero_right]
        · have hsub : r (m, n) - r (m, n - 1) = cross3 (ν (m, n)) (ν (m, n - 1)) := by
            simpa [hn] using hr₂ m (n - 1)
          rw [hν, cross3_zero_left, sub_eq_zero] at hsub; exact hsub.symm
      · rintro rfl; exact Or.inl rfl
    change Coplanar ℝ S; rw [hS_eq]; exact coplanar_singleton ℝ (r (m, n))
  · change Coplanar ℝ S
    rw [coplanar_iff_finrank_le_two]
    exact (Submodule.finrank_mono
      (discreteLelieuvre_vectorSpan_le_orth r ν hr₁ hr₂ m n)).trans_eq
      (finrank_orth_singleton_two hν)

/-- Coincidence of discrete coordinate-curve osculating planes with the five-point tangent plane:
at any vertex `(m, n)` of a discrete Lelieuvre net where `{r (m, n), r (m + 1, n), r (m - 1, n)}`
and `{r (m, n), r (m, n + 1), r (m, n - 1)}` are noncollinear, both three-point affine spans
coincide with the five-point plane `affineSpan ℝ {r (m, n), r (m + 1, n), r (m - 1, n),
r (m, n + 1), r (m, n - 1)}`, whose direction is `(ℝ ∙ ν (m, n))ᗮ`. -/
theorem discreteLelieuvre_osculatingPlanes_eq
    (r ν : ℤ × ℤ → EuclideanSpace ℝ (Fin 3))
    (hr₁ : ∀ m n : ℤ, r (m + 1, n) - r (m, n) = cross3 (ν (m + 1, n)) (ν (m, n)))
    (hr₂ : ∀ m n : ℤ, r (m, n + 1) - r (m, n) = cross3 (ν (m, n + 1)) (ν (m, n)))
    {m n : ℤ}
    (hnc₁ : ¬ Collinear ℝ ({r (m, n), r (m + 1, n), r (m - 1, n)} :
      Set (EuclideanSpace ℝ (Fin 3))))
    (hnc₂ : ¬ Collinear ℝ ({r (m, n), r (m, n + 1), r (m, n - 1)} :
      Set (EuclideanSpace ℝ (Fin 3)))) :
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {r (m, n), r (m + 1, n), r (m - 1, n), r (m, n + 1), r (m, n - 1)}
    affineSpan ℝ ({r (m, n), r (m + 1, n), r (m - 1, n)} : Set (EuclideanSpace ℝ (Fin 3))) =
      affineSpan ℝ S ∧
    affineSpan ℝ ({r (m, n), r (m, n + 1), r (m, n - 1)} : Set (EuclideanSpace ℝ (Fin 3))) =
      affineSpan ℝ S ∧
    (affineSpan ℝ S).direction = (ℝ ∙ ν (m, n))ᗮ := by
  let S₁ : Set (EuclideanSpace ℝ (Fin 3)) := {r (m, n), r (m + 1, n), r (m - 1, n)}
  let S₂ : Set (EuclideanSpace ℝ (Fin 3)) := {r (m, n), r (m, n + 1), r (m, n - 1)}
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {r (m, n), r (m + 1, n), r (m - 1, n), r (m, n + 1), r (m, n - 1)}
  have hS_orth : vectorSpan ℝ S ≤ (ℝ ∙ ν (m, n))ᗮ :=
    discreteLelieuvre_vectorSpan_le_orth r ν hr₁ hr₂ m n
  have hν : ν (m, n) ≠ 0 := by
    intro h0
    apply hnc₁
    have hm : (m - 1) + 1 = m := sub_add_cancel m 1
    have h1 : r (m + 1, n) = r (m, n) := by rw [← sub_eq_zero, hr₁ m n, h0, cross3_zero_right]
    have h2 : r (m - 1, n) = r (m, n) := by
      have hsub : r (m, n) - r (m - 1, n) = cross3 (ν (m, n)) (ν (m - 1, n)) := by
        simpa [hm] using hr₁ (m - 1) n
      rw [h0, cross3_zero_left, sub_eq_zero] at hsub; exact hsub.symm
    have hS₁ : S₁ = {r (m, n)} := by
      ext q; simp only [S₁, h1, h2, mem_insert_iff, mem_singleton_iff, or_self]
    change Collinear ℝ S₁; rw [hS₁]; exact collinear_singleton ℝ (r (m, n))
  have hdim_orth : Module.finrank ℝ (ℝ ∙ ν (m, n))ᗮ = 2 := finrank_orth_singleton_two hν
  have hspan_eq : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))},
      T ⊆ S → ¬ Collinear ℝ T → vectorSpan ℝ T = (ℝ ∙ ν (m, n))ᗮ := by
    intro T hTS hnc
    have hle : vectorSpan ℝ T ≤ (ℝ ∙ ν (m, n))ᗮ := (vectorSpan_mono ℝ hTS).trans hS_orth
    have hge2 : 2 ≤ Module.finrank ℝ (vectorSpan ℝ T) := by
      rw [collinear_iff_finrank_le_one] at hnc; omega
    have hle2 : Module.finrank ℝ (vectorSpan ℝ T) ≤ 2 :=
      (Submodule.finrank_mono hle).trans_eq hdim_orth
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hsub₁ : S₁ ⊆ S := by
    rintro x (rfl | rfl | rfl) <;> simp [S]
  have hsub₂ : S₂ ⊆ S := by
    rintro x (rfl | rfl | rfl) <;> simp [S]
  have hv₁ : vectorSpan ℝ S₁ = (ℝ ∙ ν (m, n))ᗮ := hspan_eq hsub₁ hnc₁
  have hv₂ : vectorSpan ℝ S₂ = (ℝ ∙ ν (m, n))ᗮ := hspan_eq hsub₂ hnc₂
  have hvS : vectorSpan ℝ S = (ℝ ∙ ν (m, n))ᗮ :=
    le_antisymm hS_orth (hv₁ ▸ vectorSpan_mono ℝ hsub₁)
  have hmemS : r (m, n) ∈ affineSpan ℝ S := subset_affineSpan ℝ S (by simp [S])
  refine ⟨?_, ?_, ?_⟩
  · refine (AffineSubspace.eq_iff_direction_eq_of_mem
      (subset_affineSpan ℝ S₁ (by simp [S₁])) hmemS).mpr ?_
    rw [direction_affineSpan, direction_affineSpan, hv₁, hvS]
  · refine (AffineSubspace.eq_iff_direction_eq_of_mem
      (subset_affineSpan ℝ S₂ (by simp [S₂])) hmemS).mpr ?_
    rw [direction_affineSpan, direction_affineSpan, hv₂, hvS]
  · rw [direction_affineSpan, hvS]

/-- Unconditional cross-product compatibility of the discrete Lelieuvre equations around an
elementary lattice quadrilateral:
`(ν (m + 1, n + 1) - ν (m, n)) × (ν (m + 1, n) - ν (m, n + 1)) = 0`. -/
theorem discreteLelieuvre_cross_compat
    (r ν : ℤ × ℤ → EuclideanSpace ℝ (Fin 3))
    (hr₁ : ∀ m n : ℤ, r (m + 1, n) - r (m, n) = cross3 (ν (m + 1, n)) (ν (m, n)))
    (hr₂ : ∀ m n : ℤ, r (m, n + 1) - r (m, n) = cross3 (ν (m, n + 1)) (ν (m, n)))
    (m n : ℤ) :
    cross3 (ν (m + 1, n + 1) - ν (m, n)) (ν (m + 1, n) - ν (m, n + 1)) = 0 := by
  have hloop : (r (m + 1, n + 1) - r (m + 1, n)) + (r (m + 1, n) - r (m, n)) =
      (r (m + 1, n + 1) - r (m, n + 1)) + (r (m, n + 1) - r (m, n)) := by abel
  rw [hr₂ (m + 1) n, hr₁ m n, hr₁ m (n + 1), hr₂ m n] at hloop
  have hfac : cross3 (ν (m + 1, n + 1) - ν (m, n)) (ν (m + 1, n) - ν (m, n + 1)) =
      cross3 (ν (m + 1, n + 1)) (ν (m + 1, n)) + cross3 (ν (m + 1, n)) (ν (m, n)) -
        (cross3 (ν (m + 1, n + 1)) (ν (m, n + 1)) + cross3 (ν (m, n + 1)) (ν (m, n))) := by
    simp only [cross3_sub_left, cross3_sub_right]
    rw [cross3_anticomm (ν (m, n)) (ν (m + 1, n)), cross3_anticomm (ν (m, n)) (ν (m, n + 1))]
    module
  rw [hfac, sub_eq_zero.mpr hloop]

/-- **Discrete Moutard equation from discrete Lelieuvre equations**: around any elementary
quadrilateral with `ν (m + 1, n) ≠ ν (m, n + 1)`, there exists a scalar potential `f` such that
`ν (m + 1, n + 1) - ν (m, n) = f • (ν (m + 1, n) - ν (m, n + 1))`. -/
theorem discreteMoutard_of_discreteLelieuvre
    (r ν : ℤ × ℤ → EuclideanSpace ℝ (Fin 3))
    (hr₁ : ∀ m n : ℤ, r (m + 1, n) - r (m, n) = cross3 (ν (m + 1, n)) (ν (m, n)))
    (hr₂ : ∀ m n : ℤ, r (m, n + 1) - r (m, n) = cross3 (ν (m, n + 1)) (ν (m, n)))
    {m n : ℤ} (hne : ν (m + 1, n) ≠ ν (m, n + 1)) :
    ∃ f : ℝ, ν (m + 1, n + 1) - ν (m, n) = f • (ν (m + 1, n) - ν (m, n + 1)) := by
  let u := ν (m + 1, n + 1) - ν (m, n)
  let v := ν (m + 1, n) - ν (m, n + 1)
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hbac : cross3 v (cross3 u v) = 0 := by
    rw [discreteLelieuvre_cross_compat r ν hr₁ hr₂ m n, cross3_zero_right]
  rw [cross3_cross3_right, real_inner_self_eq_norm_sq, sub_eq_zero] at hbac
  refine ⟨⟪v, u⟫ / ‖v‖ ^ 2, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← hbac, inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]

/-- **Algebraic permutability formula (Eq. `(2.16)`) from first-order Moutard transforms**:
given `C¹` Moutard transforms `ν₁` (wrt `θ₁`) and `ν₂` (wrt `θ₂`) of `ν`, scalar transforms
`θ₂₁` of `θ₂` (wrt `θ₁`) and `θ₁₂` of `θ₁` (wrt `θ₂`) normalized by
`θ₂ * θ₁₂ = θ₁₂_pot = -θ₁ * θ₂₁`, and a common transform `ν₁₂` of `ν₁` (wrt `θ₂₁`) and `ν₂`
(wrt `θ₁₂`), non-proportionality of `θ₁` and `θ₂` at `p ∈ Ω` forces
`ν₁₂ p - ν p = (θ₁ p * θ₂ p / θ₁₂_pot p) • (ν₁ p - ν₂ p)`. -/
theorem moutardPermutability_formula_of_isMoutardTransformOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ν ν₁ ν₂ ν₁₂ : ℝ × ℝ → E} {θ₁ θ₂ θ₂₁ θ₁₂ θ₁₂_pot : ℝ × ℝ → ℝ}
    (hν₁ : ContDiffOn ℝ 1 ν₁ Ω)
    (hν₂ : ContDiffOn ℝ 1 ν₂ Ω) (hν₁₂ : ContDiffOn ℝ 1 ν₁₂ Ω)
    (hθ₁ : ContDiffOn ℝ 1 θ₁ Ω) (hθ₂ : ContDiffOn ℝ 1 θ₂ Ω)
    (hθ₂₁ : ContDiffOn ℝ 1 θ₂₁ Ω) (hθ₁₂ : ContDiffOn ℝ 1 θ₁₂ Ω)
    (hθ₁_ne : ∀ q ∈ Ω, θ₁ q ≠ 0) (hθ₂_ne : ∀ q ∈ Ω, θ₂ q ≠ 0)
    (hθ₁₂_ne : ∀ q ∈ Ω, θ₁₂_pot q ≠ 0)
    (hMT₁ : IsMoutardTransformOn Ω ν θ₁ ν₁)
    (hMT₂ : IsMoutardTransformOn Ω ν θ₂ ν₂)
    (hMT₂₁ : IsMoutardTransformOn Ω θ₂ θ₁ θ₂₁)
    (hMT₁₂ : IsMoutardTransformOn Ω θ₁ θ₂ θ₁₂)
    (hMT₁_₂ : IsMoutardTransformOn Ω ν₁ θ₂₁ ν₁₂)
    (hMT₂_₁ : IsMoutardTransformOn Ω ν₂ θ₁₂ ν₁₂)
    (hpot₁ : ∀ q ∈ Ω, θ₁₂_pot q = -θ₁ q * θ₂₁ q)
    (hpot₂ : ∀ q ∈ Ω, θ₁₂_pot q = θ₂ q * θ₁₂ q)
    {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hwronskian : partialFst θ₁ p * θ₂ p ≠ θ₁ p * partialFst θ₂ p ∨
      partialSnd θ₁ p * θ₂ p ≠ θ₁ p * partialSnd θ₂ p) :
    ν₁₂ p - ν p = (θ₁ p * θ₂ p / θ₁₂_pot p) • (ν₁ p - ν₂ p) := by
  rw [isMoutardTransformOn_iff] at hMT₁ hMT₂ hMT₂₁ hMT₁₂ hMT₁_₂ hMT₂_₁
  rcases hwronskian with hWu | hWv
  · have h1 := hMT₁.1 p hp
    rw [contDiffOn_partialFst_smul hΩ hθ₁ hν₁ hp] at h1
    have h2 := hMT₂.1 p hp
    rw [contDiffOn_partialFst_smul hΩ hθ₂ hν₂ hp] at h2
    have h21 : partialFst θ₁ p * θ₂₁ p + θ₁ p * partialFst θ₂₁ p =
        (1 : ℝ) * (partialFst θ₁ p * θ₂ p - θ₁ p * partialFst θ₂ p) := by
      rw [← contDiffOn_partialFst_mul hΩ hθ₁ hθ₂₁ hp, one_mul]
      simpa only [smul_eq_mul] using hMT₂₁.1 p hp
    have h12 : partialFst θ₂ p * θ₁₂ p + θ₂ p * partialFst θ₁₂ p =
        (1 : ℝ) * (partialFst θ₂ p * θ₁ p - θ₂ p * partialFst θ₁ p) := by
      rw [← contDiffOn_partialFst_mul hΩ hθ₂ hθ₁₂ hp, one_mul]
      simpa only [smul_eq_mul] using hMT₁₂.1 p hp
    have h1_2 := hMT₁_₂.1 p hp
    rw [contDiffOn_partialFst_smul hΩ hθ₂₁ hν₁₂ hp] at h1_2
    have h2_1 := hMT₂_₁.1 p hp
    rw [contDiffOn_partialFst_smul hΩ hθ₁₂ hν₁₂ hp] at h2_1
    exact permutability_formula_elim 1 (by norm_num)
      (hθ₁_ne p hp) (hθ₂_ne p hp) (hθ₁₂_ne p hp) (hpot₁ p hp) (hpot₂ p hp)
      (h1.trans (one_smul ℝ _).symm) (h2.trans (one_smul ℝ _).symm) h21 h12
      (h1_2.trans (one_smul ℝ _).symm) (h2_1.trans (one_smul ℝ _).symm) hWu
  · have h1 : partialSnd θ₁ p • ν₁ p + θ₁ p • partialSnd ν₁ p =
        (-1 : ℝ) • (partialSnd θ₁ p • ν p - θ₁ p • partialSnd ν p) := by
      have h := hMT₁.2 p hp
      rw [contDiffOn_partialSnd_smul hΩ hθ₁ hν₁ hp] at h
      rw [h]; module
    have h2 : partialSnd θ₂ p • ν₂ p + θ₂ p • partialSnd ν₂ p =
        (-1 : ℝ) • (partialSnd θ₂ p • ν p - θ₂ p • partialSnd ν p) := by
      have h := hMT₂.2 p hp
      rw [contDiffOn_partialSnd_smul hΩ hθ₂ hν₂ hp] at h
      rw [h]; module
    have h21 : partialSnd θ₁ p * θ₂₁ p + θ₁ p * partialSnd θ₂₁ p =
        (-1 : ℝ) * (partialSnd θ₁ p * θ₂ p - θ₁ p * partialSnd θ₂ p) := by
      have h := hMT₂₁.2 p hp
      rw [← contDiffOn_partialSnd_mul hΩ hθ₁ hθ₂₁ hp]
      simp only [smul_eq_mul] at h; rw [h]; ring
    have h12 : partialSnd θ₂ p * θ₁₂ p + θ₂ p * partialSnd θ₁₂ p =
        (-1 : ℝ) * (partialSnd θ₂ p * θ₁ p - θ₂ p * partialSnd θ₁ p) := by
      have h := hMT₁₂.2 p hp
      rw [← contDiffOn_partialSnd_mul hΩ hθ₂ hθ₁₂ hp]
      simp only [smul_eq_mul] at h; rw [h]; ring
    have h1_2 : partialSnd θ₂₁ p • ν₁₂ p + θ₂₁ p • partialSnd ν₁₂ p =
        (-1 : ℝ) • (partialSnd θ₂₁ p • ν₁ p - θ₂₁ p • partialSnd ν₁ p) := by
      have h := hMT₁_₂.2 p hp
      rw [contDiffOn_partialSnd_smul hΩ hθ₂₁ hν₁₂ hp] at h
      rw [h]; module
    have h2_1 : partialSnd θ₁₂ p • ν₁₂ p + θ₁₂ p • partialSnd ν₁₂ p =
        (-1 : ℝ) • (partialSnd θ₁₂ p • ν₂ p - θ₁₂ p • partialSnd ν₂ p) := by
      have h := hMT₂_₁.2 p hp
      rw [contDiffOn_partialSnd_smul hΩ hθ₁₂ hν₁₂ hp] at h
      rw [h]; module
    exact permutability_formula_elim (-1) (by norm_num)
      (hθ₁_ne p hp) (hθ₂_ne p hp) (hθ₁₂_ne p hp) (hpot₁ p hp) (hpot₂ p hp)
      h1 h2 h21 h12 h1_2 h2_1 hWv

/-- **Discrete Moutard equation from Moutard permutability** (Corollary 2.8, Eq. `(2.18)`):
an iterated `ℤ × ℤ` lattice of `C¹` Moutard transforms on an open domain `Ω` satisfying the
potential normalization `θ₂ (m, n) * θ₁₂ (m, n) = θ₁₂_pot (m, n) = -θ₁ (m, n) * θ₂₁ (m, n)`,
nonvanishing `θ₁, θ₂, θ₁₂_pot ≠ 0` on `Ω`, and the non-proportionality condition at `p ∈ Ω`
satisfies the discrete Moutard equation at `p` with potential
`f q = θ₁ q p * θ₂ q p / θ₁₂_pot q p`. -/
theorem discreteMoutard_of_moutardPermutability
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (ν : ℤ × ℤ → ℝ × ℝ → E) (θ₁ θ₂ θ₂₁ θ₁₂ θ₁₂_pot : ℤ × ℤ → ℝ × ℝ → ℝ)
    (hν_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (ν (m, n)) Ω)
    (hθ₁_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (θ₁ (m, n)) Ω)
    (hθ₂_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (θ₂ (m, n)) Ω)
    (hθ₂₁_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (θ₂₁ (m, n)) Ω)
    (hθ₁₂_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (θ₁₂ (m, n)) Ω)
    (hθ₁_ne : ∀ m n : ℤ, ∀ q ∈ Ω, θ₁ (m, n) q ≠ 0)
    (hθ₂_ne : ∀ m n : ℤ, ∀ q ∈ Ω, θ₂ (m, n) q ≠ 0)
    (hθ₁₂_ne : ∀ m n : ℤ, ∀ q ∈ Ω, θ₁₂_pot (m, n) q ≠ 0)
    (hMT₁ : ∀ m n : ℤ, IsMoutardTransformOn Ω (ν (m, n)) (θ₁ (m, n)) (ν (m + 1, n)))
    (hMT₂ : ∀ m n : ℤ, IsMoutardTransformOn Ω (ν (m, n)) (θ₂ (m, n)) (ν (m, n + 1)))
    (hMT₂₁ : ∀ m n : ℤ, IsMoutardTransformOn Ω (θ₂ (m, n)) (θ₁ (m, n)) (θ₂₁ (m, n)))
    (hMT₁₂ : ∀ m n : ℤ, IsMoutardTransformOn Ω (θ₁ (m, n)) (θ₂ (m, n)) (θ₁₂ (m, n)))
    (hMT₁_₂ : ∀ m n : ℤ,
      IsMoutardTransformOn Ω (ν (m + 1, n)) (θ₂₁ (m, n)) (ν (m + 1, n + 1)))
    (hMT₂_₁ : ∀ m n : ℤ,
      IsMoutardTransformOn Ω (ν (m, n + 1)) (θ₁₂ (m, n)) (ν (m + 1, n + 1)))
    (hpot₁ : ∀ m n : ℤ, ∀ q ∈ Ω, θ₁₂_pot (m, n) q = -θ₁ (m, n) q * θ₂₁ (m, n) q)
    (hpot₂ : ∀ m n : ℤ, ∀ q ∈ Ω, θ₁₂_pot (m, n) q = θ₂ (m, n) q * θ₁₂ (m, n) q)
    {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hwronskian : ∀ m n : ℤ,
      partialFst (θ₁ (m, n)) p * θ₂ (m, n) p ≠ θ₁ (m, n) p * partialFst (θ₂ (m, n)) p ∨
      partialSnd (θ₁ (m, n)) p * θ₂ (m, n) p ≠ θ₁ (m, n) p * partialSnd (θ₂ (m, n)) p) :
    let f : ℤ × ℤ → ℝ := fun q ↦ θ₁ q p * θ₂ q p / θ₁₂_pot q p
    ∀ m n : ℤ,
      ν (m + 1, n + 1) p - ν (m, n) p = f (m, n) • (ν (m + 1, n) p - ν (m, n + 1) p) := by
  intro f m n
  exact moutardPermutability_formula_of_isMoutardTransformOn hΩ
    (hν_cd (m + 1) n) (hν_cd m (n + 1)) (hν_cd (m + 1) (n + 1))
    (hθ₁_cd m n) (hθ₂_cd m n) (hθ₂₁_cd m n) (hθ₁₂_cd m n)
    (hθ₁_ne m n) (hθ₂_ne m n) (hθ₁₂_ne m n)
    (hMT₁ m n) (hMT₂ m n) (hMT₂₁ m n) (hMT₁₂ m n) (hMT₁_₂ m n) (hMT₂_₁ m n)
    (hpot₁ m n) (hpot₂ m n) hp (hwronskian m n)

/-- Behavior of the discrete Lelieuvre equations under the alternating normal orientation flip
`νtilde (m, n) = ((-1 : ℝ) ^ n) • ν (m, n)`: the first difference becomes
`(νtilde (m + 1, n) - νtilde (m, n)) × νtilde (m, n)` and the second difference flips sign to
`νtilde (m, n) × (νtilde (m, n + 1) - νtilde (m, n))`, matching the continuous Lelieuvre
formulas. -/
theorem discreteLelieuvre_orientationFlip
    (r ν : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) (m n : ℤ) :
    let νtilde : ℤ × ℤ → EuclideanSpace ℝ (Fin 3) := fun q ↦ ((-1 : ℝ) ^ q.2) • ν q
    (r (m + 1, n) - r (m, n) = cross3 (ν (m + 1, n)) (ν (m, n)) ↔
      r (m + 1, n) - r (m, n) = cross3 (νtilde (m + 1, n) - νtilde (m, n)) (νtilde (m, n))) ∧
    (r (m, n + 1) - r (m, n) = cross3 (ν (m, n + 1)) (ν (m, n)) ↔
      r (m, n + 1) - r (m, n) = cross3 (νtilde (m, n)) (νtilde (m, n + 1) - νtilde (m, n))) := by
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_zpow]; norm_num
  have hsucc : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  refine ⟨?_, ?_⟩
  · have hcross : cross3 (((-1 : ℝ) ^ n) • ν (m + 1, n) - ((-1 : ℝ) ^ n) • ν (m, n))
        (((-1 : ℝ) ^ n) • ν (m, n)) = cross3 (ν (m + 1, n)) (ν (m, n)) := by
      rw [cross3_sub_left, cross3_self, sub_zero, cross3_smul_left, cross3_smul_right,
        smul_smul, hsq, one_smul]
    rw [hcross]
  · have hcross : cross3 (((-1 : ℝ) ^ n) • ν (m, n))
        (((-1 : ℝ) ^ (n + 1)) • ν (m, n + 1) - ((-1 : ℝ) ^ n) • ν (m, n)) =
        cross3 (ν (m, n + 1)) (ν (m, n)) := by
      rw [cross3_sub_right, cross3_self, sub_zero, hsucc, neg_smul, cross3_neg_right,
        cross3_smul_left, cross3_smul_right, smul_smul, hsq, one_smul,
        ← cross3_anticomm (ν (m, n + 1)) (ν (m, n))]
    rw [hcross]

private lemma orientationFlip_diff_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ) (a b c d : E) :
    (a + b = (-f) • (c + d)) ↔ (a - c - d + b = (-1 - f) • (c + d)) := by
  constructor <;> intro h
  · calc a - c - d + b = (a + b) - (c + d) := by abel
      _ = (-f) • (c + d) - (c + d) := by rw [h]
      _ = (-1 - f) • (c + d) := by module
  · calc a + b = (a - c - d + b) + (c + d) := by abel
      _ = (-1 - f) • (c + d) + (c + d) := by rw [h]
      _ = (-f) • (c + d) := by module

/-- **Orientation flip on the discrete Moutard equation**: under `νtilde (m, n) = ((-1 : ℝ) ^ n) •
ν (m, n)`, the discrete Moutard equation `ν (m + 1, n + 1) - ν (m, n) = f (m, n) •
(ν (m + 1, n) - ν (m, n + 1))` is equivalent to `νtilde (m + 1, n + 1) + νtilde (m, n) =
(-f (m, n)) • (νtilde (m + 1, n) + νtilde (m, n + 1))` (and equivalently the second-difference
form `νtilde (m + 1, n + 1) - νtilde (m + 1, n) - νtilde (m, n + 1) + νtilde (m, n) =
(-1 - f (m, n)) • (νtilde (m + 1, n) + νtilde (m, n + 1))`). -/
theorem discreteMoutard_orientationFlip
    (ν : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) (f : ℤ × ℤ → ℝ) (m n : ℤ) :
    let νtilde : ℤ × ℤ → EuclideanSpace ℝ (Fin 3) := fun q ↦ ((-1 : ℝ) ^ q.2) • ν q
    (ν (m + 1, n + 1) - ν (m, n) = f (m, n) • (ν (m + 1, n) - ν (m, n + 1)) ↔
      νtilde (m + 1, n + 1) + νtilde (m, n) =
        (-f (m, n)) • (νtilde (m + 1, n) + νtilde (m, n + 1))) ∧
    (ν (m + 1, n + 1) - ν (m, n) = f (m, n) • (ν (m + 1, n) - ν (m, n + 1)) ↔
      νtilde (m + 1, n + 1) - νtilde (m + 1, n) - νtilde (m, n + 1) + νtilde (m, n) =
        (-1 - f (m, n)) • (νtilde (m + 1, n) + νtilde (m, n + 1))) := by
  have hne : (-1 : ℝ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
  have hsucc : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  have h1 : ν (m + 1, n + 1) - ν (m, n) = f (m, n) • (ν (m + 1, n) - ν (m, n + 1)) ↔
      ((-1 : ℝ) ^ (n + 1)) • ν (m + 1, n + 1) + ((-1 : ℝ) ^ n) • ν (m, n) =
        (-f (m, n)) • (((-1 : ℝ) ^ n) • ν (m + 1, n) +
          ((-1 : ℝ) ^ (n + 1)) • ν (m, n + 1)) := by
    rw [hsucc]
    constructor
    · intro h
      calc (-((-1 : ℝ) ^ n)) • ν (m + 1, n + 1) + ((-1 : ℝ) ^ n) • ν (m, n)
          = -(((-1 : ℝ) ^ n) • (ν (m + 1, n + 1) - ν (m, n))) := by module
        _ = -(((-1 : ℝ) ^ n) • (f (m, n) • (ν (m + 1, n) - ν (m, n + 1)))) := by rw [h]
        _ = (-f (m, n)) • (((-1 : ℝ) ^ n) • ν (m + 1, n) +
              (-((-1 : ℝ) ^ n)) • ν (m, n + 1)) := by module
    · intro h
      refine smul_right_injective _ hne ?_
      calc ((-1 : ℝ) ^ n) • (ν (m + 1, n + 1) - ν (m, n))
          = -((-((-1 : ℝ) ^ n)) • ν (m + 1, n + 1) + ((-1 : ℝ) ^ n) • ν (m, n)) := by module
        _ = -((-f (m, n)) • (((-1 : ℝ) ^ n) • ν (m + 1, n) +
              (-((-1 : ℝ) ^ n)) • ν (m, n + 1))) := by rw [h]
        _ = ((-1 : ℝ) ^ n) • (f (m, n) • (ν (m + 1, n) - ν (m, n + 1))) := by module
  exact ⟨h1, h1.trans (orientationFlip_diff_iff _ _ _ _ _)⟩

end DiscreteAsymptotic

/-! ### 3. Discrete Lelieuvre and Discrete Asymptotic Net Witnesses -/

section Witnesses

/-- Explicit 3D discrete Lelieuvre normal lattice with constant discrete Moutard potential
`f = 2`. -/
noncomputable def discreteSaddleNormal (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 : ℝ) ^ p.1 * (5 / 4 : ℝ) ^ p.2,
    (4 : ℝ) ^ p.1 * (3 / 2 : ℝ) ^ p.2,
    (6 : ℝ) ^ p.1 * (13 / 8 : ℝ) ^ p.2]

/-- Pointwise evaluation formula for `discreteSaddleNormal`. -/
@[simp, grind =]
theorem discreteSaddleNormal_apply (p : ℤ × ℤ) :
    discreteSaddleNormal p =
      !₂[(2 : ℝ) ^ p.1 * (5 / 4 : ℝ) ^ p.2,
        (4 : ℝ) ^ p.1 * (3 / 2 : ℝ) ^ p.2,
        (6 : ℝ) ^ p.1 * (13 / 8 : ℝ) ^ p.2] := by
  rfl

/-- Explicit 3D discrete Lelieuvre position lattice associated with `discreteSaddleNormal`. -/
noncomputable def discreteSaddleNet (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(2 / 23 : ℝ) * (24 : ℝ) ^ p.1 * (39 / 16 : ℝ) ^ p.2,
    (4 / 11 : ℝ) * (12 : ℝ) ^ p.1 * (65 / 32 : ℝ) ^ p.2,
    -(2 / 7 : ℝ) * (8 : ℝ) ^ p.1 * (15 / 8 : ℝ) ^ p.2]

/-- Pointwise evaluation formula for `discreteSaddleNet`. -/
@[simp, grind =]
theorem discreteSaddleNet_apply (p : ℤ × ℤ) :
    discreteSaddleNet p =
      !₂[-(2 / 23 : ℝ) * (24 : ℝ) ^ p.1 * (39 / 16 : ℝ) ^ p.2,
        (4 / 11 : ℝ) * (12 : ℝ) ^ p.1 * (65 / 32 : ℝ) ^ p.2,
        -(2 / 7 : ℝ) * (8 : ℝ) ^ p.1 * (15 / 8 : ℝ) ^ p.2] := by
  rfl

private lemma zpow_split (a₁ a₂ a : ℝ) (ha : a₁ * a₂ = a) (k : ℤ) :
    a ^ k = a₁ ^ k * a₂ ^ k := by rw [← mul_zpow, ha]

/-- `discreteSaddleNet` and `discreteSaddleNormal` satisfy both discrete Lelieuvre equations
everywhere on `ℤ × ℤ`. -/
theorem discreteLelieuvre_discreteSaddle :
    (∀ m n : ℤ, discreteSaddleNet (m + 1, n) - discreteSaddleNet (m, n) =
      cross3 (discreteSaddleNormal (m + 1, n)) (discreteSaddleNormal (m, n))) ∧
    (∀ m n : ℤ, discreteSaddleNet (m, n + 1) - discreteSaddleNet (m, n) =
      cross3 (discreteSaddleNormal (m, n + 1)) (discreteSaddleNormal (m, n))) := by
  have hm24 := zpow_split 4 6 24 (by norm_num)
  have hm12 := zpow_split 6 2 12 (by norm_num)
  have hm8 := zpow_split 2 4 8 (by norm_num)
  have hn39 := zpow_split (3 / 2) (13 / 8) (39 / 16) (by norm_num)
  have hn65 := zpow_split (13 / 8) (5 / 4) (65 / 32) (by norm_num)
  have hn15 := zpow_split (5 / 4) (3 / 2) (15 / 8) (by norm_num)
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩
  · refine ext_fin3 ?_ ?_ ?_ <;>
      simp only [discreteSaddleNet, discreteSaddleNormal, PiLp.sub_apply, ofLp_cross3, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two]
    · rw [zpow_add_one₀ (by norm_num : (24 : ℝ) ≠ 0), zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0),
        zpow_add_one₀ (by norm_num : (6 : ℝ) ≠ 0), hm24 m, hn39 n]; ring
    · rw [zpow_add_one₀ (by norm_num : (12 : ℝ) ≠ 0), zpow_add_one₀ (by norm_num : (6 : ℝ) ≠ 0),
        zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), hm12 m, hn65 n]; ring
    · rw [zpow_add_one₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0), hm8 m, hn15 n]; ring
  · refine ext_fin3 ?_ ?_ ?_ <;>
      simp only [discreteSaddleNet, discreteSaddleNormal, PiLp.sub_apply, ofLp_cross3, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two]
    · rw [zpow_add_one₀ (by norm_num : (39 / 16 : ℝ) ≠ 0),
        zpow_add_one₀ (by norm_num : (3 / 2 : ℝ) ≠ 0),
        zpow_add_one₀ (by norm_num : (13 / 8 : ℝ) ≠ 0), hm24 m, hn39 n]; ring
    · rw [zpow_add_one₀ (by norm_num : (65 / 32 : ℝ) ≠ 0),
        zpow_add_one₀ (by norm_num : (13 / 8 : ℝ) ≠ 0),
        zpow_add_one₀ (by norm_num : (5 / 4 : ℝ) ≠ 0), hm12 m, hn65 n]; ring
    · rw [zpow_add_one₀ (by norm_num : (15 / 8 : ℝ) ≠ 0),
        zpow_add_one₀ (by norm_num : (5 / 4 : ℝ) ≠ 0),
        zpow_add_one₀ (by norm_num : (3 / 2 : ℝ) ≠ 0), hm8 m, hn15 n]; ring

/-- `discreteSaddleNet` is a genuine 3D discrete asymptotic net. -/
theorem isDiscreteAsymptoticNet_discreteSaddle :
    IsDiscreteAsymptoticNet discreteSaddleNet :=
  discreteLelieuvre_coplanar discreteSaddleNet discreteSaddleNormal
    discreteLelieuvre_discreteSaddle.1 discreteLelieuvre_discreteSaddle.2

/-- `discreteSaddleNormal` solves the discrete Moutard equation with nonzero potential `f = 2`. -/
theorem discreteMoutard_discreteSaddle (m n : ℤ) :
    discreteSaddleNormal (m + 1, n + 1) - discreteSaddleNormal (m, n) =
      (2 : ℝ) • (discreteSaddleNormal (m + 1, n) - discreteSaddleNormal (m, n + 1)) := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    dsimp only [discreteSaddleNormal, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two]
  · rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_add_one₀ (by norm_num : (5 / 4 : ℝ) ≠ 0)]; ring
  · rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0),
      zpow_add_one₀ (by norm_num : (3 / 2 : ℝ) ≠ 0)]; ring
  · rw [zpow_add_one₀ (by norm_num : (6 : ℝ) ≠ 0),
      zpow_add_one₀ (by norm_num : (13 / 8 : ℝ) ≠ 0)]; ring

private lemma not_collinear_of_cross3_ne_zero {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hc : cross3 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    ¬ Collinear ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert p₀ _)] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨t₁, ht₁⟩ := hv p₁ (by simp)
  obtain ⟨t₂, ht₂⟩ := hv p₂ (by simp)
  change p₁ = t₁ • v + p₀ at ht₁
  change p₂ = t₂ • v + p₀ at ht₂
  have h1 : p₁ - p₀ = t₁ • v := by rw [ht₁, add_sub_cancel_right]
  have h2 : p₂ - p₀ = t₂ • v := by rw [ht₂, add_sub_cancel_right]
  apply hc
  rw [h1, h2, cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero]

/-- Both discrete coordinate curves of `discreteSaddleNet` are noncollinear at `(0, 0)`,
witnessing the hypotheses of `discreteLelieuvre_osculatingPlanes_eq`. -/
theorem discreteSaddleNet_not_collinear_origin :
    ¬ Collinear ℝ
      ({discreteSaddleNet (0, 0), discreteSaddleNet (1, 0), discreteSaddleNet (-1, 0)} :
        Set (EuclideanSpace ℝ (Fin 3))) ∧
    ¬ Collinear ℝ
      ({discreteSaddleNet (0, 0), discreteSaddleNet (0, 1), discreteSaddleNet (0, -1)} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨not_collinear_of_cross3_ne_zero fun h ↦ ?_,
    not_collinear_of_cross3_ne_zero fun h ↦ ?_⟩
  · have h0 : cross3 (discreteSaddleNet (1, 0) - discreteSaddleNet (0, 0))
        (discreteSaddleNet (-1, 0) - discreteSaddleNet (0, 0)) 0 = 0 := by rw [h]; rfl
    revert h0
    simp [discreteSaddleNet, ofLp_cross3, cross_apply]
    norm_num
  · have h0 : cross3 (discreteSaddleNet (0, 1) - discreteSaddleNet (0, 0))
        (discreteSaddleNet (0, -1) - discreteSaddleNet (0, 0)) 0 = 0 := by rw [h]; rfl
    revert h0
    simp [discreteSaddleNet, ofLp_cross3, cross_apply]
    norm_num

/-- Exponential Moutard-permutability normal lattice `ν (m, n) (u, v)` in `ℝ³`. -/
noncomputable def expMoutardLatticeNu (q : ℤ × ℤ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(-1 / 3 : ℝ) ^ q.1 * (1 / 5 : ℝ) ^ q.2 * Real.exp (2 * p.1 + (1 / 2) * p.2),
    (-3 / 5 : ℝ) ^ q.1 * (-1 / 7 : ℝ) ^ q.2 * Real.exp (4 * p.1 + (1 / 4) * p.2),
    (-2 / 3 : ℝ) ^ q.1 * (-1 / 4 : ℝ) ^ q.2 * Real.exp (5 * p.1 + (1 / 5) * p.2)]

/-- First scalar Moutard transformation lattice `θ₁ (m, n) (u, v) = (1 / 2) ^ n * exp (u + v)`. -/
noncomputable def expMoutardLatticeTheta₁ (q : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ q.2 * Real.exp (p.1 + p.2)

/-- Second scalar Moutard transformation lattice
`θ₂ (m, n) (u, v) = (-1 / 2) ^ m * exp (3 * u + (1 / 3) * v)`. -/
noncomputable def expMoutardLatticeTheta₂ (q : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  (-1 / 2 : ℝ) ^ q.1 * Real.exp (3 * p.1 + (1 / 3) * p.2)

/-- Transformed scalar lattice
`θ₂₁ (m, n) (u, v) = (-1 / 2) ^ (m + 1) * exp (3 * u + (1 / 3) * v)`. -/
noncomputable def expMoutardLatticeTheta₂₁ (q : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  (-1 / 2 : ℝ) ^ (q.1 + 1) * Real.exp (3 * p.1 + (1 / 3) * p.2)

/-- Transformed scalar lattice
`θ₁₂ (m, n) (u, v) = (1 / 2) ^ (n + 1) * exp (u + v)`. -/
noncomputable def expMoutardLatticeTheta₁₂ (q : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (q.2 + 1) * Real.exp (p.1 + p.2)

/-- Superposition potential lattice
`θ₁₂_pot (m, n) (u, v) = (1 / 2) ^ (n + 1) * (-1 / 2) ^ m * exp (4 * u + (4 / 3) * v)`. -/
noncomputable def expMoutardLatticePot₁₂ (q : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ (q.2 + 1) * (-1 / 2 : ℝ) ^ q.1 * Real.exp (4 * p.1 + (4 / 3) * p.2)

private noncomputable def coordProj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i

private lemma partialFst_proj {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (i : Fin 3) :
    partialFst (fun q ↦ F q i) p = partialFst F p i :=
  ((coordProj3 i).hasFDerivAt.comp_hasDerivAt p.1
    (hF.differentiableAt_fst hΩ le_rfl hp).hasDerivAt).deriv

private lemma partialSnd_proj {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (i : Fin 3) :
    partialSnd (fun q ↦ F q i) p = partialSnd F p i :=
  ((coordProj3 i).hasFDerivAt.comp_hasDerivAt p.2
    (hF.differentiableAt_snd hΩ le_rfl hp).hasDerivAt).deriv

private lemma contDiffOn_exp_linear (c a b : ℝ) (Ω : Set (ℝ × ℝ)) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ c * Real.exp (a * q.1 + b * q.2)) Ω :=
  contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_fst).add
    (contDiffOn_const.mul contDiffOn_snd)).exp

private lemma contDiffOn_exp_vec3 (c₀ c₁ c₂ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (Ω : Set (ℝ × ℝ)) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
      !₂[c₀ * Real.exp (a₀ * q.1 + b₀ * q.2),
        c₁ * Real.exp (a₁ * q.1 + b₁ * q.2),
        c₂ * Real.exp (a₂ * q.1 + b₂ * q.2)]) Ω := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiffOn_exp_linear c₀ a₀ b₀ Ω
  · exact contDiffOn_exp_linear c₁ a₁ b₁ Ω
  · exact contDiffOn_exp_linear c₂ a₂ b₂ Ω

private lemma hasDerivAt_fst_exp_linear (c a b : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * Real.exp (a * x + b * p.2))
      (c * a * Real.exp (a * p.1 + b * p.2)) p.1 :=
  ((((hasDerivAt_id' p.1).const_mul a).add_const (b * p.2)).exp.const_mul c).congr_deriv
    (by ring)

private lemma hasDerivAt_snd_exp_linear (c a b : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * Real.exp (a * p.1 + b * y))
      (c * b * Real.exp (a * p.1 + b * p.2)) p.2 :=
  ((((hasDerivAt_id' p.2).const_mul b).const_add (a * p.1)).exp.const_mul c).congr_deriv
    (by ring)

private lemma partialFst_exp_linear (c a b : ℝ) (p : ℝ × ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ c * Real.exp (a * q.1 + b * q.2)) p =
      c * a * Real.exp (a * p.1 + b * p.2) := by
  rw [partialFst_def]; exact (hasDerivAt_fst_exp_linear c a b p).deriv

private lemma partialSnd_exp_linear (c a b : ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ c * Real.exp (a * q.1 + b * q.2)) p =
      c * b * Real.exp (a * p.1 + b * p.2) := by
  rw [partialSnd_def]; exact (hasDerivAt_snd_exp_linear c a b p).deriv

private lemma isMoutardTransformOn_exp_scalar (Ω : Set (ℝ × ℝ))
    (Cν Cθ Cνhat a b c d : ℝ)
    (hu : (a + c) * Cνhat = (c - a) * Cν)
    (hv : (b + d) * Cνhat = (b - d) * Cν) :
    IsMoutardTransformOn Ω
      (fun q : ℝ × ℝ ↦ Cν * Real.exp (a * q.1 + b * q.2))
      (fun q : ℝ × ℝ ↦ Cθ * Real.exp (c * q.1 + d * q.2))
      (fun q : ℝ × ℝ ↦ Cνhat * Real.exp (a * q.1 + b * q.2)) := by
  have hprod : (fun q : ℝ × ℝ ↦
      (Cθ * Real.exp (c * q.1 + d * q.2)) • (Cνhat * Real.exp (a * q.1 + b * q.2))) =
      fun q : ℝ × ℝ ↦ (Cθ * Cνhat) * Real.exp ((a + c) * q.1 + (b + d) * q.2) := by
    funext q
    simp only [smul_eq_mul]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2; ring
  have hexp_split : ∀ p : ℝ × ℝ,
      Real.exp ((a + c) * p.1 + (b + d) * p.2) =
        Real.exp (c * p.1 + d * p.2) * Real.exp (a * p.1 + b * p.2) := fun p ↦ by
    rw [← Real.exp_add]; congr 1; ring
  rw [isMoutardTransformOn_iff]
  refine ⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · rw [hprod, partialFst_exp_linear, partialFst_exp_linear, partialFst_exp_linear, hexp_split]
    simp only [smul_eq_mul]
    calc Cθ * Cνhat * (a + c) *
          (Real.exp (c * p.1 + d * p.2) * Real.exp (a * p.1 + b * p.2))
        = Cθ * ((a + c) * Cνhat) *
            (Real.exp (c * p.1 + d * p.2) * Real.exp (a * p.1 + b * p.2)) := by ring
      _ = Cθ * ((c - a) * Cν) *
            (Real.exp (c * p.1 + d * p.2) * Real.exp (a * p.1 + b * p.2)) := by rw [hu]
      _ = _ := by ring
  · rw [hprod, partialSnd_exp_linear, partialSnd_exp_linear, partialSnd_exp_linear, hexp_split]
    simp only [smul_eq_mul]
    calc Cθ * Cνhat * (b + d) *
          (Real.exp (c * p.1 + d * p.2) * Real.exp (a * p.1 + b * p.2))
        = Cθ * ((b + d) * Cνhat) *
            (Real.exp (c * p.1 + d * p.2) * Real.exp (a * p.1 + b * p.2)) := by ring
      _ = Cθ * ((b - d) * Cν) *
            (Real.exp (c * p.1 + d * p.2) * Real.exp (a * p.1 + b * p.2)) := by rw [hv]
      _ = _ := by ring

private lemma isMoutardTransformOn_euclidean3 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ν νhat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {θ : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ 1 ν Ω) (hθ : ContDiffOn ℝ 1 θ Ω) (hνhat : ContDiffOn ℝ 1 νhat Ω)
    (hcoord : ∀ i : Fin 3, IsMoutardTransformOn Ω (fun q ↦ ν q i) θ (fun q ↦ νhat q i)) :
    IsMoutardTransformOn Ω ν θ νhat := by
  have hprod : ContDiffOn ℝ 1 (fun q ↦ θ q • νhat q) Ω := hθ.smul hνhat
  rw [isMoutardTransformOn_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · ext i
    have hi := hcoord i
    rw [isMoutardTransformOn_iff] at hi
    rw [← partialFst_proj hΩ hprod hp i]
    simpa only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      ← partialFst_proj hΩ hν hp i] using hi.1 p hp
  · ext i
    have hi := hcoord i
    rw [isMoutardTransformOn_iff] at hi
    rw [← partialSnd_proj hΩ hprod hp i]
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      ← partialSnd_proj hΩ hν hp i] using hi.2 p hp

private lemma isMoutardTransformOn_exp_vec3 (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (C₀ C₁ C₂ H₀ H₁ H₂ Cθ a₀ b₀ a₁ b₁ a₂ b₂ c d : ℝ)
    (hu₀ : (a₀ + c) * H₀ = (c - a₀) * C₀) (hv₀ : (b₀ + d) * H₀ = (b₀ - d) * C₀)
    (hu₁ : (a₁ + c) * H₁ = (c - a₁) * C₁) (hv₁ : (b₁ + d) * H₁ = (b₁ - d) * C₁)
    (hu₂ : (a₂ + c) * H₂ = (c - a₂) * C₂) (hv₂ : (b₂ + d) * H₂ = (b₂ - d) * C₂) :
    IsMoutardTransformOn Ω
      (fun q : ℝ × ℝ ↦
        !₂[C₀ * Real.exp (a₀ * q.1 + b₀ * q.2),
          C₁ * Real.exp (a₁ * q.1 + b₁ * q.2),
          C₂ * Real.exp (a₂ * q.1 + b₂ * q.2)])
      (fun q : ℝ × ℝ ↦ Cθ * Real.exp (c * q.1 + d * q.2))
      (fun q : ℝ × ℝ ↦
        !₂[H₀ * Real.exp (a₀ * q.1 + b₀ * q.2),
          H₁ * Real.exp (a₁ * q.1 + b₁ * q.2),
          H₂ * Real.exp (a₂ * q.1 + b₂ * q.2)]) := by
  refine isMoutardTransformOn_euclidean3 hΩ
    (contDiffOn_exp_vec3 C₀ C₁ C₂ a₀ b₀ a₁ b₁ a₂ b₂ Ω)
    (contDiffOn_exp_linear Cθ c d Ω)
    (contDiffOn_exp_vec3 H₀ H₁ H₂ a₀ b₀ a₁ b₁ a₂ b₂ Ω) fun i ↦ ?_
  fin_cases i
  · exact isMoutardTransformOn_exp_scalar Ω C₀ Cθ H₀ a₀ b₀ c d hu₀ hv₀
  · exact isMoutardTransformOn_exp_scalar Ω C₁ Cθ H₁ a₁ b₁ c d hu₁ hv₁
  · exact isMoutardTransformOn_exp_scalar Ω C₂ Cθ H₂ a₂ b₂ c d hu₂ hv₂

private lemma expMoutardLatticeNu_fun (m n : ℤ) :
    expMoutardLatticeNu (m, n) = fun q : ℝ × ℝ ↦
      !₂[(-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ n * Real.exp (2 * q.1 + (1 / 2) * q.2),
        (-3 / 5 : ℝ) ^ m * (-1 / 7 : ℝ) ^ n * Real.exp (4 * q.1 + (1 / 4) * q.2),
        (-2 / 3 : ℝ) ^ m * (-1 / 4 : ℝ) ^ n * Real.exp (5 * q.1 + (1 / 5) * q.2)] :=
  rfl

private lemma expMoutardLatticeTheta₁_fun (m n : ℤ) :
    expMoutardLatticeTheta₁ (m, n) = fun q : ℝ × ℝ ↦
      (1 / 2 : ℝ) ^ n * Real.exp (1 * q.1 + 1 * q.2) :=
  funext fun q ↦ by simp only [expMoutardLatticeTheta₁, one_mul]

private lemma expMoutardLatticeTheta₂_fun (m n : ℤ) :
    expMoutardLatticeTheta₂ (m, n) = fun q : ℝ × ℝ ↦
      (-1 / 2 : ℝ) ^ m * Real.exp (3 * q.1 + (1 / 3) * q.2) :=
  rfl

private lemma expMoutardLatticeTheta₂₁_fun (m n : ℤ) :
    expMoutardLatticeTheta₂₁ (m, n) = fun q : ℝ × ℝ ↦
      (-1 / 2 : ℝ) ^ (m + 1) * Real.exp (3 * q.1 + (1 / 3) * q.2) :=
  rfl

private lemma expMoutardLatticeTheta₁₂_fun (m n : ℤ) :
    expMoutardLatticeTheta₁₂ (m, n) = fun q : ℝ × ℝ ↦
      (1 / 2 : ℝ) ^ (n + 1) * Real.exp (1 * q.1 + 1 * q.2) :=
  funext fun q ↦ by simp only [expMoutardLatticeTheta₁₂, one_mul]

private lemma expMoutardLattice_hMT₁ (m n : ℤ) :
    IsMoutardTransformOn Set.univ (expMoutardLatticeNu (m, n))
      (expMoutardLatticeTheta₁ (m, n)) (expMoutardLatticeNu (m + 1, n)) := by
  rw [expMoutardLatticeNu_fun, expMoutardLatticeTheta₁_fun, expMoutardLatticeNu_fun]
  exact isMoutardTransformOn_exp_vec3 Set.univ isOpen_univ
    ((-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ n) ((-3 / 5 : ℝ) ^ m * (-1 / 7 : ℝ) ^ n)
    ((-2 / 3 : ℝ) ^ m * (-1 / 4 : ℝ) ^ n) ((-1 / 3 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ n)
    ((-3 / 5 : ℝ) ^ (m + 1) * (-1 / 7 : ℝ) ^ n) ((-2 / 3 : ℝ) ^ (m + 1) * (-1 / 4 : ℝ) ^ n)
    ((1 / 2 : ℝ) ^ n) 2 (1 / 2) 4 (1 / 4) 5 (1 / 5) 1 1
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 3 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 3 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-3 / 5 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-3 / 5 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-2 / 3 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-2 / 3 : ℝ) ≠ 0)]; ring)

private lemma expMoutardLattice_hMT₂ (m n : ℤ) :
    IsMoutardTransformOn Set.univ (expMoutardLatticeNu (m, n))
      (expMoutardLatticeTheta₂ (m, n)) (expMoutardLatticeNu (m, n + 1)) := by
  rw [expMoutardLatticeNu_fun, expMoutardLatticeTheta₂_fun, expMoutardLatticeNu_fun]
  exact isMoutardTransformOn_exp_vec3 Set.univ isOpen_univ
    ((-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ n) ((-3 / 5 : ℝ) ^ m * (-1 / 7 : ℝ) ^ n)
    ((-2 / 3 : ℝ) ^ m * (-1 / 4 : ℝ) ^ n) ((-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ (n + 1))
    ((-3 / 5 : ℝ) ^ m * (-1 / 7 : ℝ) ^ (n + 1)) ((-2 / 3 : ℝ) ^ m * (-1 / 4 : ℝ) ^ (n + 1))
    ((-1 / 2 : ℝ) ^ m) 2 (1 / 2) 4 (1 / 4) 5 (1 / 5) 3 (1 / 3)
    (by rw [zpow_add_one₀ (by norm_num : (1 / 5 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (1 / 5 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 7 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 7 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 4 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 4 : ℝ) ≠ 0)]; ring)

private lemma expMoutardLattice_hMT₂₁ (m n : ℤ) :
    IsMoutardTransformOn Set.univ (expMoutardLatticeTheta₂ (m, n))
      (expMoutardLatticeTheta₁ (m, n)) (expMoutardLatticeTheta₂₁ (m, n)) := by
  rw [expMoutardLatticeTheta₂_fun, expMoutardLatticeTheta₁_fun, expMoutardLatticeTheta₂₁_fun]
  exact isMoutardTransformOn_exp_scalar Set.univ
    ((-1 / 2 : ℝ) ^ m) ((1 / 2 : ℝ) ^ n) ((-1 / 2 : ℝ) ^ (m + 1)) 3 (1 / 3) 1 1
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 2 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 2 : ℝ) ≠ 0)]; ring)

private lemma expMoutardLattice_hMT₁₂ (m n : ℤ) :
    IsMoutardTransformOn Set.univ (expMoutardLatticeTheta₁ (m, n))
      (expMoutardLatticeTheta₂ (m, n)) (expMoutardLatticeTheta₁₂ (m, n)) := by
  rw [expMoutardLatticeTheta₁_fun, expMoutardLatticeTheta₂_fun, expMoutardLatticeTheta₁₂_fun]
  exact isMoutardTransformOn_exp_scalar Set.univ
    ((1 / 2 : ℝ) ^ n) ((-1 / 2 : ℝ) ^ m) ((1 / 2 : ℝ) ^ (n + 1)) 1 1 3 (1 / 3)
    (by rw [zpow_add_one₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]; ring)

private lemma expMoutardLattice_hMT₁_₂ (m n : ℤ) :
    IsMoutardTransformOn Set.univ (expMoutardLatticeNu (m + 1, n))
      (expMoutardLatticeTheta₂₁ (m, n)) (expMoutardLatticeNu (m + 1, n + 1)) := by
  rw [expMoutardLatticeNu_fun, expMoutardLatticeTheta₂₁_fun, expMoutardLatticeNu_fun]
  exact isMoutardTransformOn_exp_vec3 Set.univ isOpen_univ
    ((-1 / 3 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ n) ((-3 / 5 : ℝ) ^ (m + 1) * (-1 / 7 : ℝ) ^ n)
    ((-2 / 3 : ℝ) ^ (m + 1) * (-1 / 4 : ℝ) ^ n)
    ((-1 / 3 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ (n + 1))
    ((-3 / 5 : ℝ) ^ (m + 1) * (-1 / 7 : ℝ) ^ (n + 1))
    ((-2 / 3 : ℝ) ^ (m + 1) * (-1 / 4 : ℝ) ^ (n + 1))
    ((-1 / 2 : ℝ) ^ (m + 1)) 2 (1 / 2) 4 (1 / 4) 5 (1 / 5) 3 (1 / 3)
    (by rw [zpow_add_one₀ (by norm_num : (1 / 5 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (1 / 5 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 7 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 7 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 4 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 4 : ℝ) ≠ 0)]; ring)

private lemma expMoutardLattice_hMT₂_₁ (m n : ℤ) :
    IsMoutardTransformOn Set.univ (expMoutardLatticeNu (m, n + 1))
      (expMoutardLatticeTheta₁₂ (m, n)) (expMoutardLatticeNu (m + 1, n + 1)) := by
  rw [expMoutardLatticeNu_fun, expMoutardLatticeTheta₁₂_fun, expMoutardLatticeNu_fun]
  exact isMoutardTransformOn_exp_vec3 Set.univ isOpen_univ
    ((-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ (n + 1)) ((-3 / 5 : ℝ) ^ m * (-1 / 7 : ℝ) ^ (n + 1))
    ((-2 / 3 : ℝ) ^ m * (-1 / 4 : ℝ) ^ (n + 1))
    ((-1 / 3 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ (n + 1))
    ((-3 / 5 : ℝ) ^ (m + 1) * (-1 / 7 : ℝ) ^ (n + 1))
    ((-2 / 3 : ℝ) ^ (m + 1) * (-1 / 4 : ℝ) ^ (n + 1))
    ((1 / 2 : ℝ) ^ (n + 1)) 2 (1 / 2) 4 (1 / 4) 5 (1 / 5) 1 1
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 3 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-1 / 3 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-3 / 5 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-3 / 5 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-2 / 3 : ℝ) ≠ 0)]; ring)
    (by rw [zpow_add_one₀ (by norm_num : (-2 / 3 : ℝ) ≠ 0)]; ring)

private lemma expMoutardLattice_hpot₁ (m n : ℤ) (q : ℝ × ℝ) :
    expMoutardLatticePot₁₂ (m, n) q =
      -expMoutardLatticeTheta₁ (m, n) q * expMoutardLatticeTheta₂₁ (m, n) q := by
  simp only [expMoutardLatticePot₁₂, expMoutardLatticeTheta₁, expMoutardLatticeTheta₂₁]
  rw [zpow_add_one₀ (by norm_num : (1 / 2 : ℝ) ≠ 0),
    zpow_add_one₀ (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hexp : Real.exp (4 * q.1 + (4 / 3) * q.2) =
      Real.exp (q.1 + q.2) * Real.exp (3 * q.1 + (1 / 3) * q.2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma expMoutardLattice_hpot₂ (m n : ℤ) (q : ℝ × ℝ) :
    expMoutardLatticePot₁₂ (m, n) q =
      expMoutardLatticeTheta₂ (m, n) q * expMoutardLatticeTheta₁₂ (m, n) q := by
  simp only [expMoutardLatticePot₁₂, expMoutardLatticeTheta₂, expMoutardLatticeTheta₁₂]
  have hexp : Real.exp (4 * q.1 + (4 / 3) * q.2) =
      Real.exp (3 * q.1 + (1 / 3) * q.2) * Real.exp (q.1 + q.2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma expMoutardLattice_hwronskian (p : ℝ × ℝ) (m n : ℤ) :
    partialFst (expMoutardLatticeTheta₁ (m, n)) p * expMoutardLatticeTheta₂ (m, n) p ≠
      expMoutardLatticeTheta₁ (m, n) p * partialFst (expMoutardLatticeTheta₂ (m, n)) p ∨
    partialSnd (expMoutardLatticeTheta₁ (m, n)) p * expMoutardLatticeTheta₂ (m, n) p ≠
      expMoutardLatticeTheta₁ (m, n) p * partialSnd (expMoutardLatticeTheta₂ (m, n)) p := by
  refine Or.inl ?_
  have h1u : partialFst (expMoutardLatticeTheta₁ (m, n)) p =
      (1 / 2 : ℝ) ^ n * 1 * Real.exp (1 * p.1 + 1 * p.2) := by
    rw [expMoutardLatticeTheta₁_fun]
    exact partialFst_exp_linear ((1 / 2 : ℝ) ^ n) 1 1 p
  have h2u : partialFst (expMoutardLatticeTheta₂ (m, n)) p =
      (-1 / 2 : ℝ) ^ m * 3 * Real.exp (3 * p.1 + (1 / 3) * p.2) :=
    partialFst_exp_linear ((-1 / 2 : ℝ) ^ m) 3 (1 / 3) p
  rw [h1u, h2u]
  simp only [expMoutardLatticeTheta₁, expMoutardLatticeTheta₂, one_mul]
  intro heq
  have hdiff : (-2 : ℝ) * ((1 / 2 : ℝ) ^ n * (-1 / 2 : ℝ) ^ m *
      (Real.exp (p.1 + p.2) * Real.exp (3 * p.1 + (1 / 3) * p.2))) = 0 := by
    linear_combination heq
  have hne : (-2 : ℝ) * ((1 / 2 : ℝ) ^ n * (-1 / 2 : ℝ) ^ m *
      (Real.exp (p.1 + p.2) * Real.exp (3 * p.1 + (1 / 3) * p.2))) ≠ 0 := by
    refine mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero
      (zpow_ne_zero n (by norm_num)) (zpow_ne_zero m (by norm_num)))
      (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne'))
  exact hne hdiff

/-- Global `ℤ × ℤ × ℝ²` witness instantiating `discreteMoutard_of_moutardPermutability` on
`Set.univ`: all six first-order Moutard transform relations hold everywhere on `ℝ²`, the
permutability potential equals `f = 2`, the discrete Moutard equation holds, and both differences
`ν (m + 1, n + 1) p - ν (m, n) p` and `ν (m + 1, n) p - ν (m, n + 1) p` are everywhere
nonzero. -/
theorem expMoutardLattice_valid (p : ℝ × ℝ) :
    let f : ℤ × ℤ → ℝ := fun q ↦
      expMoutardLatticeTheta₁ q p * expMoutardLatticeTheta₂ q p /
        expMoutardLatticePot₁₂ q p
    (∀ m n : ℤ,
      IsMoutardTransformOn Set.univ (expMoutardLatticeNu (m, n))
        (expMoutardLatticeTheta₁ (m, n)) (expMoutardLatticeNu (m + 1, n)) ∧
      IsMoutardTransformOn Set.univ (expMoutardLatticeNu (m, n))
        (expMoutardLatticeTheta₂ (m, n)) (expMoutardLatticeNu (m, n + 1)) ∧
      IsMoutardTransformOn Set.univ (expMoutardLatticeTheta₂ (m, n))
        (expMoutardLatticeTheta₁ (m, n)) (expMoutardLatticeTheta₂₁ (m, n)) ∧
      IsMoutardTransformOn Set.univ (expMoutardLatticeTheta₁ (m, n))
        (expMoutardLatticeTheta₂ (m, n)) (expMoutardLatticeTheta₁₂ (m, n)) ∧
      IsMoutardTransformOn Set.univ (expMoutardLatticeNu (m + 1, n))
        (expMoutardLatticeTheta₂₁ (m, n)) (expMoutardLatticeNu (m + 1, n + 1)) ∧
      IsMoutardTransformOn Set.univ (expMoutardLatticeNu (m, n + 1))
        (expMoutardLatticeTheta₁₂ (m, n)) (expMoutardLatticeNu (m + 1, n + 1))) ∧
    (∀ m n : ℤ, f (m, n) = 2) ∧
    (∀ m n : ℤ,
      expMoutardLatticeNu (m + 1, n + 1) p - expMoutardLatticeNu (m, n) p =
        f (m, n) •
          (expMoutardLatticeNu (m + 1, n) p - expMoutardLatticeNu (m, n + 1) p)) ∧
    (∀ m n : ℤ,
      expMoutardLatticeNu (m + 1, n + 1) p - expMoutardLatticeNu (m, n) p ≠ 0) ∧
    (∀ m n : ℤ,
      expMoutardLatticeNu (m + 1, n) p - expMoutardLatticeNu (m, n + 1) p ≠ 0) := by
  have hν_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (expMoutardLatticeNu (m, n)) Set.univ := fun m n ↦ by
    rw [expMoutardLatticeNu_fun]
    exact contDiffOn_exp_vec3 ((-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ n)
      ((-3 / 5 : ℝ) ^ m * (-1 / 7 : ℝ) ^ n) ((-2 / 3 : ℝ) ^ m * (-1 / 4 : ℝ) ^ n)
      2 (1 / 2) 4 (1 / 4) 5 (1 / 5) Set.univ
  have hθ₁_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (expMoutardLatticeTheta₁ (m, n)) Set.univ :=
    fun m n ↦ by
      rw [expMoutardLatticeTheta₁_fun]
      exact contDiffOn_exp_linear ((1 / 2 : ℝ) ^ n) 1 1 Set.univ
  have hθ₂_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (expMoutardLatticeTheta₂ (m, n)) Set.univ := fun m n ↦
    contDiffOn_exp_linear ((-1 / 2 : ℝ) ^ m) 3 (1 / 3) Set.univ
  have hθ₂₁_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (expMoutardLatticeTheta₂₁ (m, n)) Set.univ :=
    fun m n ↦ contDiffOn_exp_linear ((-1 / 2 : ℝ) ^ (m + 1)) 3 (1 / 3) Set.univ
  have hθ₁₂_cd : ∀ m n : ℤ, ContDiffOn ℝ 1 (expMoutardLatticeTheta₁₂ (m, n)) Set.univ :=
    fun m n ↦ by
      rw [expMoutardLatticeTheta₁₂_fun]
      exact contDiffOn_exp_linear ((1 / 2 : ℝ) ^ (n + 1)) 1 1 Set.univ
  have hθ₁_ne : ∀ m n : ℤ, ∀ q ∈ Set.univ, expMoutardLatticeTheta₁ (m, n) q ≠ 0 :=
    fun _ n q _ ↦ mul_ne_zero (zpow_ne_zero n (by norm_num)) (Real.exp_pos _).ne'
  have hθ₂_ne : ∀ m n : ℤ, ∀ q ∈ Set.univ, expMoutardLatticeTheta₂ (m, n) q ≠ 0 :=
    fun m _ q _ ↦ mul_ne_zero (zpow_ne_zero m (by norm_num)) (Real.exp_pos _).ne'
  have hθ₁₂_ne : ∀ m n : ℤ, ∀ q ∈ Set.univ, expMoutardLatticePot₁₂ (m, n) q ≠ 0 :=
    fun m n q _ ↦ mul_ne_zero
      (mul_ne_zero (zpow_ne_zero (n + 1) (by norm_num)) (zpow_ne_zero m (by norm_num)))
      (Real.exp_pos _).ne'
  have hmout := discreteMoutard_of_moutardPermutability isOpen_univ
    expMoutardLatticeNu expMoutardLatticeTheta₁ expMoutardLatticeTheta₂
    expMoutardLatticeTheta₂₁ expMoutardLatticeTheta₁₂ expMoutardLatticePot₁₂
    hν_cd hθ₁_cd hθ₂_cd hθ₂₁_cd hθ₁₂_cd hθ₁_ne hθ₂_ne hθ₁₂_ne
    expMoutardLattice_hMT₁ expMoutardLattice_hMT₂ expMoutardLattice_hMT₂₁
    expMoutardLattice_hMT₁₂ expMoutardLattice_hMT₁_₂ expMoutardLattice_hMT₂_₁
    (fun m n q _ ↦ expMoutardLattice_hpot₁ m n q)
    (fun m n q _ ↦ expMoutardLattice_hpot₂ m n q)
    (Set.mem_univ p) (expMoutardLattice_hwronskian p)
  have hf_eq : ∀ m n : ℤ,
      expMoutardLatticeTheta₁ (m, n) p * expMoutardLatticeTheta₂ (m, n) p /
        expMoutardLatticePot₁₂ (m, n) p = 2 := by
    intro m n
    simp only [expMoutardLatticeTheta₁, expMoutardLatticeTheta₂, expMoutardLatticePot₁₂]
    have hn0 : (1 / 2 : ℝ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
    have hm0 : (-1 / 2 : ℝ) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)
    have hexp_mul : Real.exp (4 * p.1 + (4 / 3) * p.2) =
        Real.exp (p.1 + p.2) * Real.exp (3 * p.1 + (1 / 3) * p.2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp1 : Real.exp (p.1 + p.2) ≠ 0 := (Real.exp_pos _).ne'
    have hexp2 : Real.exp (3 * p.1 + (1 / 3) * p.2) ≠ 0 := (Real.exp_pos _).ne'
    rw [zpow_add_one₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), hexp_mul]
    field_simp
  refine ⟨fun m n ↦ ⟨expMoutardLattice_hMT₁ m n, expMoutardLattice_hMT₂ m n,
      expMoutardLattice_hMT₂₁ m n, expMoutardLattice_hMT₁₂ m n,
      expMoutardLattice_hMT₁_₂ m n, expMoutardLattice_hMT₂_₁ m n⟩,
    hf_eq, hmout, fun m n h0 ↦ ?_, fun m n h0 ↦ ?_⟩
  · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp only [expMoutardLatticeNu, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_zero] at hc0
    rw [zpow_add_one₀ (by norm_num : (-1 / 3 : ℝ) ≠ 0),
      zpow_add_one₀ (by norm_num : (1 / 5 : ℝ) ≠ 0)] at hc0
    have hfac : (-16 / 15 : ℝ) * ((-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ n *
        Real.exp (2 * p.1 + (1 / 2) * p.2)) = 0 := by
      linear_combination hc0
    have hne : (-16 / 15 : ℝ) * ((-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ n *
        Real.exp (2 * p.1 + (1 / 2) * p.2)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero
        (zpow_ne_zero m (by norm_num)) (zpow_ne_zero n (by norm_num)))
        (Real.exp_pos _).ne')
    exact hne hfac
  · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp only [expMoutardLatticeNu, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_zero] at hc0
    rw [zpow_add_one₀ (by norm_num : (-1 / 3 : ℝ) ≠ 0),
      zpow_add_one₀ (by norm_num : (1 / 5 : ℝ) ≠ 0)] at hc0
    have hfac : (-8 / 15 : ℝ) * ((-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ n *
        Real.exp (2 * p.1 + (1 / 2) * p.2)) = 0 := by
      linear_combination hc0
    have hne : (-8 / 15 : ℝ) * ((-1 / 3 : ℝ) ^ m * (1 / 5 : ℝ) ^ n *
        Real.exp (2 * p.1 + (1 / 2) * p.2)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero
        (zpow_ne_zero m (by norm_num)) (zpow_ne_zero n (by norm_num)))
        (Real.exp_pos _).ne')
    exact hne hfac

end Witnesses

end Papers.arxiv_2308_15959
