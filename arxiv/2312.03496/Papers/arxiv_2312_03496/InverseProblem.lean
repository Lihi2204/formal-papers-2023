module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kent-Andre Mardal, Jarle Sogn, Marius
   Zeinhofer, "Variational Formulations of the Strong Formulation -- Forward and Inverse
   Modeling using Isogeometric Analysis and Physics-Informed Networks", arXiv:2312.03496,
   https://arxiv.org/abs/2312.03496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03496.Spaces
public import PaperLib.NumericalAnalysis.SaddlePoint.PenalizedSaddlePoint

/-!
# Well-Posedness of the Strong-Form Inverse Problem (`arXiv:2312.03496`, Section 3)

This module formalizes Section 3 (through Theorem 2) of Mardal–Sogn–Zeinhofer (`arXiv:2312.03496`),
establishing equivalence between the strong-form least-squares inverse problem, its reduced
variational system, and its penalized Lagrangian saddle-point formulation on
`V_β = L²(Γ) ∩ β H₀²(Ω)` where `H₀²(Ω) = H²(Ω) ∩ H₀¹(Ω)`, followed by Braess well-posedness and
parameter-uniform stability for `0 < β ≤ γ` (see `Papers.arxiv_2312_03496.InverseRobust` for
Remark 1 on parameter-robust spaces covering all `0 < β, 0 < γ`):

1. **Least-squares objective, reduced variational equations, and penalized Lagrangian system**:
   `inverseFunctional`, `IsInverseReducedSolution` (Eqs. (10)–(11)), and
   `IsInverseSaddleSolution` (Eqs. (12)–(14)).
2. **Variational and saddle-point equivalences**:
   `isMinOn_inverseFunctional_iff_reduced` (exact quadratic expansion characterizing global
   minimizers) and `isInverseReduced_iff_exists_saddle` (equivalence with the penalized Lagrangian
   system via elimination of `λ = γ² (-Δ_w u - f)`).
3. **Well-posedness and parameter-uniform stability (Theorem 2)**:
   `inversePrimalForm`, `inverseConstraintForm`, kernel coercivity
   `inversePrimalForm_coercive_on_ker` under elliptic `H²`-regularity on `H²(Ω) ∩ H₀¹(Ω)`, the
   LBB inf–sup condition `inverseConstraintForm_flip_satisfiesInfSupWith`, and unique solvability
   with stability uniform across all `0 < β ≤ γ` (`existsUnique_inverseSaddle`,
   `existsUnique_inverseSaddle_of_inv_gamma_lt_beta`, `norm_inverseSaddle_le_of_le`,
   `braess_penalty_bound_fails_of_gamma_lt_beta`, `not_uniformStability_of_inv_gamma_lt_beta`,
   `existsUnique_inverseReduced`, `existsUnique_minOn_inverseFunctional`).

## Main declarations

- `inverseFunctional`, `IsInverseReducedSolution`, `IsInverseSaddleSolution`.
- `isMinOn_inverseFunctional_iff_reduced`, `isInverseReduced_iff_exists_saddle`.
- `InversePrimalSpace`, `inversePrimalForm`, `inverseConstraintForm`,
  `inversePrimalForm_coercive_on_ker`, `inverseConstraintForm_flip_satisfiesInfSupWith`.
- `existsUnique_inverseSaddle`, `existsUnique_inverseSaddle_of_inv_gamma_lt_beta`,
  `norm_inverseSaddle_le_of_le`, `braess_penalty_bound_fails_of_gamma_lt_beta`,
  `not_uniformStability_of_inv_gamma_lt_beta`, `existsUnique_inverseReduced`,
  `existsUnique_minOn_inverseFunctional`.

## Source correspondence

- `main.tex` (Section 1, lines 81–86; Section 3, lines 206–264):
  - Inverse least-squares functional: `inverseFunctional`.
  - Reduced variational problem (Eqs. (10)–(11)): `IsInverseReducedSolution`,
    `isMinOn_inverseFunctional_iff_reduced`.
  - Penalized Lagrangian saddle-point system (Eqs. (12)–(14)):
    `IsInverseSaddleSolution`, `isInverseReduced_iff_exists_saddle`.
  - Theorem 2: `inversePrimalForm_coercive_on_ker`,
    `inverseConstraintForm_flip_satisfiesInfSupWith`, `existsUnique_inverseSaddle`,
    `existsUnique_inverseSaddle_of_inv_gamma_lt_beta`, `norm_inverseSaddle_le_of_le`,
    `braess_penalty_bound_fails_of_gamma_lt_beta`, `not_uniformStability_of_inv_gamma_lt_beta`,
    `existsUnique_inverseReduced`, `existsUnique_minOn_inverseFunctional`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2312_03496

/-! ### 1. Least-Squares Functional, Reduced System, and Penalized Lagrangian System -/

section Formulations

variable {d : ℕ}

/-- Strong-form inverse least-squares functional (Eq. (3), `main.tex`, line 84):
`L₂(v, g; u_d, f_p) = γ² ‖-Δ_w v - g‖_{L²(Ω)}² + ‖v|_Γ - u_d‖_{L²(Γ)}² + β² ‖g - f_p‖_{L²(Ω)}²`.
-/
@[expose]
def inverseFunctional (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : WeightedH20Space Ω Γ hΓΩ hreg β) (g : ControlSpace Ω β) : ℝ :=
  γ ^ 2 * ‖-WeightedH20Space.weakLaplacianL v - g.toLp‖ ^ 2 +
    ‖WeightedH20Space.restrGammaL v - ud‖ ^ 2 +
    β ^ 2 * ‖g.toLp - fp‖ ^ 2

/-- Definitional unfolding of `inverseFunctional`. -/
theorem inverseFunctional_def (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : WeightedH20Space Ω Γ hΓΩ hreg β) (g : ControlSpace Ω β) :
    inverseFunctional Ω Γ β γ ud fp v g =
      γ ^ 2 * ‖-WeightedH20Space.weakLaplacianL v - g.toLp‖ ^ 2 +
        ‖WeightedH20Space.restrGammaL v - ud‖ ^ 2 +
        β ^ 2 * ‖g.toLp - fp‖ ^ 2 :=
  rfl

/-- Reduced variational formulation (Eqs. (10)–(11), `main.tex`, lines 217–219) for
`(u, f) ∈ V_β × G_β`. -/
def IsInverseReducedSolution (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β) : Prop :=
  (∀ v : WeightedH20Space Ω Γ hΓΩ hreg β,
    ⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL v⟫_ℝ +
      γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u - f.toLp,
        -WeightedH20Space.weakLaplacianL v⟫_ℝ =
      ⟪ud, WeightedH20Space.restrGammaL v⟫_ℝ) ∧
  (∀ g : ControlSpace Ω β,
    γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u, -g.toLp⟫_ℝ +
      (β ^ 2 + γ ^ 2) * ⟪f.toLp, g.toLp⟫_ℝ =
      β ^ 2 * ⟪fp, g.toLp⟫_ℝ)

/-- Equivalence characterization of `IsInverseReducedSolution`. -/
@[simp]
theorem isInverseReducedSolution_iff (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β) :
    IsInverseReducedSolution Ω Γ β γ ud fp u f ↔
      (∀ v : WeightedH20Space Ω Γ hΓΩ hreg β,
        ⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL v⟫_ℝ +
          γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u - f.toLp,
            -WeightedH20Space.weakLaplacianL v⟫_ℝ =
          ⟪ud, WeightedH20Space.restrGammaL v⟫_ℝ) ∧
      (∀ g : ControlSpace Ω β,
        γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u, -g.toLp⟫_ℝ +
          (β ^ 2 + γ ^ 2) * ⟪f.toLp, g.toLp⟫_ℝ =
          β ^ 2 * ⟪fp, g.toLp⟫_ℝ) :=
  Iff.rfl

/-- Penalized Lagrangian saddle-point formulation (Eqs. (12)–(14), `main.tex`, lines 228–232) for
`(u, f, λ) ∈ V_β × G_β × M_β`. -/
def IsInverseSaddleSolution (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β)
    (lam : MultiplierSpace Ω β) : Prop :=
  (∀ v : WeightedH20Space Ω Γ hΓΩ hreg β,
    ⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL v⟫_ℝ +
      ⟪lam.toLp, -WeightedH20Space.weakLaplacianL v⟫_ℝ =
      ⟪ud, WeightedH20Space.restrGammaL v⟫_ℝ) ∧
  (∀ g : ControlSpace Ω β,
    β ^ 2 * ⟪f.toLp, g.toLp⟫_ℝ + ⟪lam.toLp, -g.toLp⟫_ℝ = β ^ 2 * ⟪fp, g.toLp⟫_ℝ) ∧
  (∀ mu : MultiplierSpace Ω β,
    ⟪-WeightedH20Space.weakLaplacianL u - f.toLp, mu.toLp⟫_ℝ -
      (1 / γ ^ 2) * ⟪lam.toLp, mu.toLp⟫_ℝ = 0)

/-- Equivalence characterization of `IsInverseSaddleSolution`. -/
@[simp]
theorem isInverseSaddleSolution_iff (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β) (lam : MultiplierSpace Ω β) :
    IsInverseSaddleSolution Ω Γ β γ ud fp u f lam ↔
      (∀ v : WeightedH20Space Ω Γ hΓΩ hreg β,
        ⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL v⟫_ℝ +
          ⟪lam.toLp, -WeightedH20Space.weakLaplacianL v⟫_ℝ =
          ⟪ud, WeightedH20Space.restrGammaL v⟫_ℝ) ∧
      (∀ g : ControlSpace Ω β,
        β ^ 2 * ⟪f.toLp, g.toLp⟫_ℝ + ⟪lam.toLp, -g.toLp⟫_ℝ = β ^ 2 * ⟪fp, g.toLp⟫_ℝ) ∧
      (∀ mu : MultiplierSpace Ω β,
        ⟪-WeightedH20Space.weakLaplacianL u - f.toLp, mu.toLp⟫_ℝ -
          (1 / γ ^ 2) * ⟪lam.toLp, mu.toLp⟫_ℝ = 0) :=
  Iff.rfl

end Formulations

/-! ### 2. Variational and Saddle-Point Equivalence Theorems -/

section Equivalences

variable {d : ℕ}

/-- Exact quadratic expansion of `inverseFunctional` around `(u, f)` along `(v, g)`. -/
theorem inverseFunctional_expansion (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : WeightedH20Space Ω Γ hΓΩ hreg β) (f g : ControlSpace Ω β) :
    inverseFunctional Ω Γ β γ ud fp (u + v) (f + g) =
      inverseFunctional Ω Γ β γ ud fp u f +
        2 * ((⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL v⟫_ℝ +
              γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u - f.toLp,
                -WeightedH20Space.weakLaplacianL v⟫_ℝ -
              ⟪ud, WeightedH20Space.restrGammaL v⟫_ℝ) +
            (γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u, -g.toLp⟫_ℝ +
              (β ^ 2 + γ ^ 2) * ⟪f.toLp, g.toLp⟫_ℝ -
              β ^ 2 * ⟪fp, g.toLp⟫_ℝ)) +
        (γ ^ 2 * ‖-WeightedH20Space.weakLaplacianL v - g.toLp‖ ^ 2 +
          ‖WeightedH20Space.restrGammaL v‖ ^ 2 +
          β ^ 2 * ‖g.toLp‖ ^ 2) := by
  simp only [inverseFunctional_def, map_add, WeightedLpSpace.add_toLp]
  have h1 : -(WeightedH20Space.weakLaplacianL u + WeightedH20Space.weakLaplacianL v) -
      (f.toLp + g.toLp) =
      (-WeightedH20Space.weakLaplacianL u - f.toLp) +
        (-WeightedH20Space.weakLaplacianL v - g.toLp) := by abel
  have h2 : WeightedH20Space.restrGammaL u + WeightedH20Space.restrGammaL v - ud =
      (WeightedH20Space.restrGammaL u - ud) + WeightedH20Space.restrGammaL v := by abel
  have h3 : f.toLp + g.toLp - fp = (f.toLp - fp) + g.toLp := by abel
  rw [h1, h2, h3, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
  simp only [inner_sub_left, inner_sub_right, inner_neg_right, inner_neg_left]
  ring

/-- Global minimizers `(u, f)` of `inverseFunctional` over `V_β × G_β` are characterized by the
reduced variational system `IsInverseReducedSolution` (`main.tex`, line 213). -/
theorem isMinOn_inverseFunctional_iff_reduced
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β) :
    IsMinOn (Function.uncurry (inverseFunctional Ω Γ β γ ud fp)) Set.univ (u, f) ↔
      IsInverseReducedSolution Ω Γ β γ ud fp u f := by
  constructor
  · intro hmin
    have hlin : ∀ (v : WeightedH20Space Ω Γ hΓΩ hreg β) (g : ControlSpace Ω β),
        (⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL v⟫_ℝ +
            γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u - f.toLp,
              -WeightedH20Space.weakLaplacianL v⟫_ℝ -
            ⟪ud, WeightedH20Space.restrGammaL v⟫_ℝ) +
          (γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u, -g.toLp⟫_ℝ +
            (β ^ 2 + γ ^ 2) * ⟪f.toLp, g.toLp⟫_ℝ -
            β ^ 2 * ⟪fp, g.toLp⟫_ℝ) = 0 := by
      intro v g
      set L1 : ℝ :=
        ⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL v⟫_ℝ +
          γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u - f.toLp,
            -WeightedH20Space.weakLaplacianL v⟫_ℝ -
          ⟪ud, WeightedH20Space.restrGammaL v⟫_ℝ
      set L2 : ℝ :=
        γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u, -g.toLp⟫_ℝ +
          (β ^ 2 + γ ^ 2) * ⟪f.toLp, g.toLp⟫_ℝ -
          β ^ 2 * ⟪fp, g.toLp⟫_ℝ
      set Q : ℝ :=
        γ ^ 2 * ‖-WeightedH20Space.weakLaplacianL v - g.toLp‖ ^ 2 +
          ‖WeightedH20Space.restrGammaL v‖ ^ 2 +
          β ^ 2 * ‖g.toLp‖ ^ 2
      have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
      have hquad (t : ℝ) : 0 ≤ 2 * t * (L1 + L2) + t ^ 2 * Q := by
        have hle : Function.uncurry (inverseFunctional Ω Γ β γ ud fp) (u, f) ≤
            Function.uncurry (inverseFunctional Ω Γ β γ ud fp) (u + t • v, f + t • g) :=
          hmin (mem_univ _)
        dsimp only [Function.uncurry] at hle
        rw [inverseFunctional_expansion] at hle
        simp only [map_smul, WeightedLpSpace.smul_toLp, inner_smul_right,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
        have hsmul1 : -(t • WeightedH20Space.weakLaplacianL v) =
            t • (-WeightedH20Space.weakLaplacianL v) := by module
        have hsmul2 : -(t • g.toLp) = t • (-g.toLp) := by module
        have hsmul3 : t • (-WeightedH20Space.weakLaplacianL v) - t • g.toLp =
            t • (-WeightedH20Space.weakLaplacianL v - g.toLp) := by module
        rw [hsmul1, hsmul2, hsmul3, inner_smul_right, inner_smul_right,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
        exact (sub_nonneg.mpr hle).trans_eq (by dsimp only [L1, L2, Q]; ring)
      let L : ℝ := L1 + L2
      let t : ℝ := -L / (Q + 1)
      have ht := hquad t
      have hpos1 : 0 < Q + 1 := by linarith
      have hid : 2 * t * L + t ^ 2 * Q = -L ^ 2 * (Q + 2) / (Q + 1) ^ 2 := by
        dsimp only [t]; field_simp; ring
      rw [hid] at ht
      have hnum : 0 ≤ -L ^ 2 * (Q + 2) := by
        have h := mul_nonneg ht (sq_nonneg (Q + 1))
        rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hpos1.ne')] at h
      have hLsq : L ^ 2 ≤ 0 := by nlinarith [sq_nonneg L]
      exact sq_eq_zero_iff.mp (le_antisymm hLsq (sq_nonneg L))
    refine ⟨fun v ↦ ?_, fun g ↦ ?_⟩
    · have h := hlin v 0
      simp only [WeightedLpSpace.zero_toLp, neg_zero, inner_zero_right, mul_zero,
        add_zero, sub_self] at h
      exact sub_eq_zero.mp h
    · have h := hlin 0 g
      simp only [map_zero, inner_zero_right, neg_zero, mul_zero, sub_self, zero_add] at h
      exact sub_eq_zero.mp h
  · rintro ⟨h1, h2⟩ ⟨v', g'⟩ -
    change inverseFunctional Ω Γ β γ ud fp u f ≤ inverseFunctional Ω Γ β γ ud fp v' g'
    rw [(add_sub_cancel u v').symm, (add_sub_cancel f g').symm, inverseFunctional_expansion]
    have hL1 : ⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL (v' - u)⟫_ℝ +
        γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u - f.toLp,
          -WeightedH20Space.weakLaplacianL (v' - u)⟫_ℝ -
        ⟪ud, WeightedH20Space.restrGammaL (v' - u)⟫_ℝ = 0 := sub_eq_zero.mpr (h1 (v' - u))
    have hL2 : γ ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u, -(g' - f).toLp⟫_ℝ +
        (β ^ 2 + γ ^ 2) * ⟪f.toLp, (g' - f).toLp⟫_ℝ -
        β ^ 2 * ⟪fp, (g' - f).toLp⟫_ℝ = 0 := sub_eq_zero.mpr (h2 (g' - f))
    have hQ : 0 ≤ γ ^ 2 * ‖-WeightedH20Space.weakLaplacianL (v' - u) - (g' - f).toLp‖ ^ 2 +
        ‖WeightedH20Space.restrGammaL (v' - u)‖ ^ 2 +
        β ^ 2 * ‖(g' - f).toLp‖ ^ 2 := by positivity
    rw [hL1, hL2, add_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right hQ

/-- Explicit multiplier elimination identity for `IsInverseSaddleSolution` (`main.tex`,
lines 232–235): whenever `γ ≠ 0`, `λ = γ² (-Δ_w u - f)`. -/
theorem isInverseSaddleSolution_multiplier_eq
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β γ : ℝ} [Fact (0 < β)]
    (hγ : γ ≠ 0)
    {ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d))))}
    {fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : WeightedH20Space Ω Γ hΓΩ hreg β} {f : ControlSpace Ω β} {lam : MultiplierSpace Ω β}
    (hsad : IsInverseSaddleSolution Ω Γ β γ ud fp u f lam) :
    lam = ⟨γ ^ 2 • (-WeightedH20Space.weakLaplacianL u - f.toLp)⟩ := by
  let w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    γ ^ 2 • (-WeightedH20Space.weakLaplacianL u - f.toLp) - lam.toLp
  have htest := hsad.2.2 ⟨w⟩
  have hmul : ⟪w, w⟫_ℝ = 0 := by
    have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
    have h1 : γ ^ 2 * (⟪-WeightedH20Space.weakLaplacianL u - f.toLp, w⟫_ℝ -
        (1 / γ ^ 2) * ⟪lam.toLp, w⟫_ℝ) = 0 := by rw [htest, mul_zero]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    have hcancel : γ ^ 2 * ((1 / γ ^ 2) * ⟪lam.toLp, w⟫_ℝ) = ⟪lam.toLp, w⟫_ℝ := by field_simp
    linarith
  ext1
  exact (sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hmul)).symm

/-- Equivalence between the reduced variational system `IsInverseReducedSolution` and the
penalized Lagrangian saddle-point system `IsInverseSaddleSolution` (`main.tex`,
lines 224, 234–235). -/
theorem isInverseReduced_iff_exists_saddle
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < β)]
    (hγ : γ ≠ 0)
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β) :
    IsInverseReducedSolution Ω Γ β γ ud fp u f ↔
      ∃ lam : MultiplierSpace Ω β, IsInverseSaddleSolution Ω Γ β γ ud fp u f lam := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨γ ^ 2 • (-WeightedH20Space.weakLaplacianL u - f.toLp)⟩, fun v ↦ ?_, fun g ↦ ?_,
      fun mu ↦ ?_⟩
    · simpa [inner_smul_left] using h1 v
    · have hg := h2 g
      simp only [inner_smul_left, inner_sub_left, inner_neg_right, RCLike.conj_to_real] at hg ⊢
      linarith
    · simp only [inner_smul_left, RCLike.conj_to_real]; field_simp; ring
  · rintro ⟨lam, hsad⟩
    have hlam := isInverseSaddleSolution_multiplier_eq hγ hsad
    refine ⟨fun v ↦ ?_, fun g ↦ ?_⟩
    · have hv := hsad.1 v; rw [hlam] at hv; simpa [inner_smul_left] using hv
    · have hg := hsad.2.1 g; rw [hlam] at hg
      simp only [inner_smul_left, inner_sub_left, inner_neg_right, RCLike.conj_to_real] at hg ⊢
      linarith

end Equivalences

/-! ### 3. Well-Posedness of the Inverse Problem (`Theorem 2`) -/

section WellPosedness

variable {d : ℕ}

/-- Primal product Hilbert space `V_β × G_β` equipped with the `L²`-product norm. -/
abbrev InversePrimalSpace (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) :=
  WithLp 2 (WeightedH20Space Ω Γ hΓΩ hreg β × ControlSpace Ω β)

/-- Continuous first coordinate projection `InversePrimalSpace Ω Γ hΓΩ hreg β →L[ℝ] V_β`. -/
@[expose]
def inversePrimalFst (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)] :
    InversePrimalSpace Ω Γ hΓΩ hreg β →L[ℝ] WeightedH20Space Ω Γ hΓΩ hreg β :=
  (ContinuousLinearMap.fst ℝ (WeightedH20Space Ω Γ hΓΩ hreg β) (ControlSpace Ω β)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)
      (ControlSpace Ω β)).toContinuousLinearMap

/-- Continuous second coordinate projection `InversePrimalSpace Ω Γ hΓΩ hreg β →L[ℝ] G_β`. -/
@[expose]
def inversePrimalSnd (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)] :
    InversePrimalSpace Ω Γ hΓΩ hreg β →L[ℝ] ControlSpace Ω β :=
  (ContinuousLinearMap.snd ℝ (WeightedH20Space Ω Γ hΓΩ hreg β) (ControlSpace Ω β)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WeightedH20Space Ω Γ hΓΩ hreg β)
      (ControlSpace Ω β)).toContinuousLinearMap

/-- Continuous symmetric bilinear form `a((u, f), (v, g)) = ⟪u|_Γ, v|_Γ⟫ + β² ⟪f, g⟫` on
`InversePrimalSpace Ω Γ hΓΩ hreg β`. -/
@[expose]
def inversePrimalForm (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)] :
    InversePrimalSpace Ω Γ hΓΩ hreg β →L[ℝ] InversePrimalSpace Ω Γ hΓΩ hreg β →L[ℝ] ℝ :=
  let rΓ := WeightedH20Space.restrGammaL.comp (inversePrimalFst Ω Γ hΓΩ hreg β)
  let innΓ := (innerSL ℝ : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ)
  let innG := (innerSL ℝ : ControlSpace Ω β →L[ℝ] ControlSpace Ω β →L[ℝ] ℝ)
  innΓ.bilinearComp rΓ rΓ +
    innG.bilinearComp (inversePrimalSnd Ω Γ hΓΩ hreg β) (inversePrimalSnd Ω Γ hΓΩ hreg β)

/-- Pointwise evaluation of `inversePrimalForm`. -/
@[simp]
theorem inversePrimalForm_apply (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)]
    (p q : InversePrimalSpace Ω Γ hΓΩ hreg β) :
    inversePrimalForm Ω Γ hΓΩ hreg β p q =
      ⟪WeightedH20Space.restrGammaL p.ofLp.1, WeightedH20Space.restrGammaL q.ofLp.1⟫_ℝ +
        β ^ 2 * ⟪p.ofLp.2.toLp, q.ofLp.2.toLp⟫_ℝ :=
  rfl

/-- Symmetry of `inversePrimalForm`. -/
theorem inversePrimalForm_symm (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)]
    (p q : InversePrimalSpace Ω Γ hΓΩ hreg β) :
    inversePrimalForm Ω Γ hΓΩ hreg β p q = inversePrimalForm Ω Γ hΓΩ hreg β q p := by
  simp only [inversePrimalForm_apply, real_inner_comm]

/-- Positive semidefiniteness of `inversePrimalForm`. -/
theorem inversePrimalForm_nonneg (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)]
    (p : InversePrimalSpace Ω Γ hΓΩ hreg β) :
    0 ≤ inversePrimalForm Ω Γ hΓΩ hreg β p p := by
  simp only [inversePrimalForm_apply]
  exact add_nonneg real_inner_self_nonneg (mul_nonneg (sq_nonneg β) real_inner_self_nonneg)

/-- Cauchy–Schwarz bound for the primal bilinear pairing on
`WithLp 2 (WeightedH20Space Ω Γ hΓΩ hreg w × ControlSpace Ω β)`. -/
theorem abs_primalForm_le_aux {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {w β : ℝ} [Fact (0 < w)] [Fact (0 < β)]
    (p q : WithLp 2 (WeightedH20Space Ω Γ hΓΩ hreg w × ControlSpace Ω β)) :
    |⟪WeightedH20Space.restrGammaL p.ofLp.1, WeightedH20Space.restrGammaL q.ofLp.1⟫_ℝ +
        β ^ 2 * ⟪p.ofLp.2.toLp, q.ofLp.2.toLp⟫_ℝ| ≤ ‖p‖ * ‖q‖ := by
  have hrestr (u : WeightedH20Space Ω Γ hΓΩ hreg w) :
      ‖WeightedH20Space.restrGammaL u‖ ≤ ‖u‖ := by
    have hsq := WeightedH20Space.norm_sq_eq u
    have hnn : 0 ≤ w ^ 2 * ‖WeightedH20Space.weakLaplacianL u‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (WeightedH20Space.restrGammaL u), norm_nonneg u]
  have h1 : |⟪WeightedH20Space.restrGammaL p.ofLp.1,
      WeightedH20Space.restrGammaL q.ofLp.1⟫_ℝ| ≤ ‖p.ofLp.1‖ * ‖q.ofLp.1‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hrestr _) (hrestr _) (norm_nonneg _) (norm_nonneg _))
  have h2 : |β ^ 2 * ⟪p.ofLp.2.toLp, q.ofLp.2.toLp⟫_ℝ| ≤ ‖p.ofLp.2‖ * ‖q.ofLp.2‖ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β), WeightedLpSpace.norm_eq, WeightedLpSpace.norm_eq]
    calc β ^ 2 * |⟪p.ofLp.2.toLp, q.ofLp.2.toLp⟫_ℝ|
        ≤ β ^ 2 * (‖p.ofLp.2.toLp‖ * ‖q.ofLp.2.toLp‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg β)
      _ = (β * ‖p.ofLp.2.toLp‖) * (β * ‖q.ofLp.2.toLp‖) := by ring
  have hcs2 : (‖p.ofLp.1‖ * ‖q.ofLp.1‖ + ‖p.ofLp.2‖ * ‖q.ofLp.2‖) ^ 2 ≤ (‖p‖ * ‖q‖) ^ 2 := by
    have hp_sq : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p
    have hq_sq : ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + ‖q.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 q
    have hdiff : 0 ≤ (‖p.ofLp.1‖ * ‖q.ofLp.2‖ - ‖p.ofLp.2‖ * ‖q.ofLp.1‖) ^ 2 := sq_nonneg _
    calc (‖p.ofLp.1‖ * ‖q.ofLp.1‖ + ‖p.ofLp.2‖ * ‖q.ofLp.2‖) ^ 2
        ≤ (‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2) * (‖q.ofLp.1‖ ^ 2 + ‖q.ofLp.2‖ ^ 2) := by linarith
      _ = ‖p‖ ^ 2 * ‖q‖ ^ 2 := by rw [hp_sq, hq_sq]
      _ = (‖p‖ * ‖q‖) ^ 2 := by ring
  have hprod : ‖p.ofLp.1‖ * ‖q.ofLp.1‖ + ‖p.ofLp.2‖ * ‖q.ofLp.2‖ ≤ ‖p‖ * ‖q‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hcs2
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans hprod)

/-- Parameter-uniform bilinear Cauchy–Schwarz bound
`|inversePrimalForm Ω Γ hΓΩ hreg β p q| ≤ ‖p‖ * ‖q‖`. -/
theorem abs_inversePrimalForm_le {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β : ℝ} [Fact (0 < β)]
    (p q : InversePrimalSpace Ω Γ hΓΩ hreg β) :
    |inversePrimalForm Ω Γ hΓΩ hreg β p q| ≤ ‖p‖ * ‖q‖ :=
  abs_primalForm_le_aux p q

/-- Continuous constraint bilinear form `b((u, f), μ) = ⟪-Δ_w u - f, μ⟫_{L²(Ω)}` between
`InversePrimalSpace Ω Γ hΓΩ hreg β` and `MultiplierSpace Ω β`. -/
@[expose]
def inverseConstraintForm (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)] [Fact (0 < β⁻¹)] :
    InversePrimalSpace Ω Γ hΓΩ hreg β →L[ℝ] MultiplierSpace Ω β →L[ℝ] ℝ :=
  let lhsL := (-WeightedH20Space.weakLaplacianL).comp (inversePrimalFst Ω Γ hΓΩ hreg β) -
    WeightedLpSpace.toLpL.comp (inversePrimalSnd Ω Γ hΓΩ hreg β)
  let innΩ := (innerSL ℝ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ)
  innΩ.bilinearComp lhsL WeightedLpSpace.toLpL

/-- Pointwise evaluation of `inverseConstraintForm`. -/
@[simp]
theorem inverseConstraintForm_apply (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)] [Fact (0 < β⁻¹)]
    (p : InversePrimalSpace Ω Γ hΓΩ hreg β) (mu : MultiplierSpace Ω β) :
    inverseConstraintForm Ω Γ hΓΩ hreg β p mu =
      ⟪-WeightedH20Space.weakLaplacianL p.ofLp.1 - p.ofLp.2.toLp, mu.toLp⟫_ℝ :=
  rfl

/-- Kernel coercivity of `inversePrimalForm` on `(inverseConstraintForm Ω Γ hΓΩ hreg β).ker` with
parameter-independent coercivity constant `1 / 2` (`main.tex`, line 255). -/
theorem inversePrimalForm_coercive_on_ker {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β : ℝ) [Fact (0 < β)] [Fact (0 < β⁻¹)]
    (p : InversePrimalSpace Ω Γ hΓΩ hreg β)
    (hp : p ∈ (inverseConstraintForm Ω Γ hΓΩ hreg β).ker) :
    (1 / 2) * ‖p‖ ^ 2 ≤ inversePrimalForm Ω Γ hΓΩ hreg β p p := by
  have hker_eq : -WeightedH20Space.weakLaplacianL p.ofLp.1 - p.ofLp.2.toLp = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hk := congrArg (fun φ : MultiplierSpace Ω β →L[ℝ] ℝ ↦
      φ ⟨-WeightedH20Space.weakLaplacianL p.ofLp.1 - p.ofLp.2.toLp⟩) hp
    simpa [inverseConstraintForm_apply] using hk
  have hf_norm : ‖p.ofLp.2.toLp‖ ^ 2 = ‖WeightedH20Space.weakLaplacianL p.ofLp.1‖ ^ 2 := by
    rw [(sub_eq_zero.mp hker_eq).symm, norm_neg]
  have hp_sq : ‖p‖ ^ 2 =
      ‖WeightedH20Space.restrGammaL p.ofLp.1‖ ^ 2 +
        β ^ 2 * ‖WeightedH20Space.weakLaplacianL p.ofLp.1‖ ^ 2 +
        β ^ 2 * ‖p.ofLp.2.toLp‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 = _
    rw [WeightedH20Space.norm_sq_eq, WeightedLpSpace.norm_sq_eq]
  have ha_eq : inversePrimalForm Ω Γ hΓΩ hreg β p p =
      ‖WeightedH20Space.restrGammaL p.ofLp.1‖ ^ 2 + β ^ 2 * ‖p.ofLp.2.toLp‖ ^ 2 := by
    rw [inversePrimalForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [hp_sq, ← hf_norm, ha_eq]
  linarith [sq_nonneg ‖WeightedH20Space.restrGammaL p.ofLp.1‖]

/-- LBB inf–sup condition `(inverseConstraintForm Ω Γ hΓΩ hreg β).flip.SatisfiesInfSupWith 1`,
proved by testing `(\hat{u}, \hat{f}) = (0, -\mu)` (`main.tex`, lines 257–261). -/
theorem inverseConstraintForm_flip_satisfiesInfSupWith
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [hβ : Fact (0 < β)] [Fact (0 < β⁻¹)] :
    (inverseConstraintForm Ω Γ hΓΩ hreg β).flip.SatisfiesInfSupWith 1 := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨zero_lt_one, fun mu ↦ ?_⟩
  rw [one_mul]
  let phat : InversePrimalSpace Ω Γ hΓΩ hreg β := WithLp.toLp 2 (0, ⟨-mu.toLp⟩)
  have hphat_norm : ‖phat‖ = β * ‖mu.toLp‖ := by
    have hsq : ‖phat‖ ^ 2 = (β * ‖mu.toLp‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : WeightedH20Space Ω Γ hΓΩ hreg β)‖ ^ 2 +
        ‖(⟨-mu.toLp⟩ : ControlSpace Ω β)‖ ^ 2 = _
      rw [norm_zero, WeightedLpSpace.norm_sq_eq]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_neg, zero_add]
      ring
    exact (sq_eq_sq₀ (norm_nonneg phat) (mul_nonneg hβ.out.le (norm_nonneg _))).mp hsq
  have hb_val : (inverseConstraintForm Ω Γ hΓΩ hreg β).flip mu phat = ‖mu.toLp‖ ^ 2 := by
    change inverseConstraintForm Ω Γ hΓΩ hreg β phat mu = ‖mu.toLp‖ ^ 2
    simp [phat, inverseConstraintForm_apply]
  by_cases hmu0 : mu.toLp = 0
  · rw [WeightedLpSpace.norm_eq, hmu0, norm_zero, mul_zero]; exact norm_nonneg _
  · have hphat_pos : 0 < ‖phat‖ := by
      rw [hphat_norm]; exact mul_pos hβ.out (norm_pos_iff.mpr hmu0)
    refine le_of_mul_le_mul_right ?_ hphat_pos
    calc ‖mu‖ * ‖phat‖ = (β⁻¹ * ‖mu.toLp‖) * (β * ‖mu.toLp‖) := by
          rw [WeightedLpSpace.norm_eq, hphat_norm]
      _ = ‖mu.toLp‖ ^ 2 := by have hβne : β ≠ 0 := hβ.out.ne'; field_simp
      _ = (inverseConstraintForm Ω Γ hΓΩ hreg β).flip mu phat := hb_val.symm
      _ ≤ ‖(inverseConstraintForm Ω Γ hΓΩ hreg β).flip mu phat‖ := Real.le_norm_self _
      _ ≤ ‖(inverseConstraintForm Ω Γ hΓΩ hreg β).flip mu‖ * ‖phat‖ :=
          ((inverseConstraintForm Ω Γ hΓΩ hreg β).flip mu).le_opNorm phat

/-- Continuous linear right-hand side functional `y = (v, g) ↦ ⟪u_d, v|_Γ⟫ + β² ⟪f_p, g⟫` on
`InversePrimalSpace Ω Γ hΓΩ hreg β`. -/
@[expose]
def inversePrimalRhs (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ (InversePrimalSpace Ω Γ hΓΩ hreg β) :=
  let innΓ := (innerSL ℝ : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ)
  let innΩ := (innerSL ℝ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ)
  (innΓ ud).comp (WeightedH20Space.restrGammaL.comp (inversePrimalFst Ω Γ hΓΩ hreg β)) +
    (β ^ 2) • ((innΩ fp).comp (WeightedLpSpace.toLpL.comp (inversePrimalSnd Ω Γ hΓΩ hreg β)))

/-- Pointwise evaluation of `inversePrimalRhs`. -/
@[simp]
theorem inversePrimalRhs_apply (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : InversePrimalSpace Ω Γ hΓΩ hreg β) :
    inversePrimalRhs Ω Γ hΓΩ hreg β ud fp y =
      ⟪ud, WeightedH20Space.restrGammaL y.ofLp.1⟫_ℝ + β ^ 2 * ⟪fp, y.ofLp.2.toLp⟫_ℝ :=
  rfl

/-- Cauchy–Schwarz bound for the primal right-hand side pairing on
`WithLp 2 (WeightedH20Space Ω Γ hΓΩ hreg w × ControlSpace Ω β)`. -/
theorem abs_primalRhs_le_aux {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {w β : ℝ} [Fact (0 < w)] [hβ : Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : WithLp 2 (WeightedH20Space Ω Γ hΓΩ hreg w × ControlSpace Ω β)) :
    |⟪ud, WeightedH20Space.restrGammaL y.ofLp.1⟫_ℝ + β ^ 2 * ⟪fp, y.ofLp.2.toLp⟫_ℝ| ≤
      (‖ud‖ + β * ‖fp‖) * ‖y‖ := by
  have hβpos : 0 < β := hβ.out
  have hy_sq : ‖y‖ ^ 2 = ‖y.ofLp.1‖ ^ 2 + ‖y.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 y
  have hy1 : ‖y.ofLp.1‖ ≤ ‖y‖ := by
    nlinarith [hy_sq, sq_nonneg ‖y.ofLp.2‖, norm_nonneg y.ofLp.1, norm_nonneg y]
  have hy2 : ‖y.ofLp.2‖ ≤ ‖y‖ := by
    nlinarith [hy_sq, sq_nonneg ‖y.ofLp.1‖, norm_nonneg y.ofLp.2, norm_nonneg y]
  have h1 : |⟪ud, WeightedH20Space.restrGammaL y.ofLp.1⟫_ℝ| ≤ ‖ud‖ * ‖y‖ := by
    have hr : ‖WeightedH20Space.restrGammaL y.ofLp.1‖ ≤ ‖y.ofLp.1‖ := by
      have hsq := WeightedH20Space.norm_sq_eq y.ofLp.1
      have hnn : 0 ≤ w ^ 2 * ‖WeightedH20Space.weakLaplacianL y.ofLp.1‖ ^ 2 := by positivity
      nlinarith [norm_nonneg (WeightedH20Space.restrGammaL y.ofLp.1), norm_nonneg y.ofLp.1]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hr.trans hy1) (norm_nonneg _))
  have h2 : |β ^ 2 * ⟪fp, y.ofLp.2.toLp⟫_ℝ| ≤ β * ‖fp‖ * ‖y‖ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    calc β ^ 2 * |⟪fp, y.ofLp.2.toLp⟫_ℝ|
        ≤ β ^ 2 * (‖fp‖ * ‖y.ofLp.2.toLp‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg β)
      _ = β * ‖fp‖ * (β * ‖y.ofLp.2.toLp‖) := by ring
      _ = β * ‖fp‖ * ‖y.ofLp.2‖ := by rw [WeightedLpSpace.norm_eq]
      _ ≤ β * ‖fp‖ * ‖y‖ := mul_le_mul_of_nonneg_left hy2 (by positivity)
  calc |⟪ud, WeightedH20Space.restrGammaL y.ofLp.1⟫_ℝ + β ^ 2 * ⟪fp, y.ofLp.2.toLp⟫_ℝ|
      ≤ |⟪ud, WeightedH20Space.restrGammaL y.ofLp.1⟫_ℝ| + |β ^ 2 * ⟪fp, y.ofLp.2.toLp⟫_ℝ| :=
        abs_add_le _ _
    _ ≤ ‖ud‖ * ‖y‖ + β * ‖fp‖ * ‖y‖ := add_le_add h1 h2
    _ = (‖ud‖ + β * ‖fp‖) * ‖y‖ := by ring

/-- Operator norm bound `‖inversePrimalRhs Ω Γ hΓΩ hreg β ud fp‖ ≤ ‖ud‖ + β * ‖fp‖`. -/
theorem norm_inversePrimalRhs_le (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β : ℝ) [hβ : Fact (0 < β)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖inversePrimalRhs Ω Γ hΓΩ hreg β ud fp‖ ≤ ‖ud‖ + β * ‖fp‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _)
    (mul_nonneg hβ.out.le (norm_nonneg _))) fun y ↦ by
      rw [inversePrimalRhs_apply, Real.norm_eq_abs]; exact abs_primalRhs_le_aux ud fp y

private lemma isInverseSaddleSolution_iff_penalizedSaddle
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β γ : ℝ}
    [hβ : Fact (0 < β)] [Fact (0 < β⁻¹)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β) (lam : MultiplierSpace Ω β) :
    IsInverseSaddleSolution Ω Γ β γ ud fp u f lam ↔
      (∀ y : InversePrimalSpace Ω Γ hΓΩ hreg β,
        inversePrimalForm Ω Γ hΓΩ hreg β (WithLp.toLp 2 (u, f)) y +
          inverseConstraintForm Ω Γ hΓΩ hreg β y lam =
          inversePrimalRhs Ω Γ hΓΩ hreg β ud fp y) ∧
      (∀ mu : MultiplierSpace Ω β,
        inverseConstraintForm Ω Γ hΓΩ hreg β (WithLp.toLp 2 (u, f)) mu -
          (β / γ) ^ 2 * ⟪lam, mu⟫_ℝ =
          (0 : StrongDual ℝ (MultiplierSpace Ω β)) mu) := by
  have hβne : β ≠ 0 := hβ.out.ne'
  have hpen (mu : MultiplierSpace Ω β) :
      (β / γ) ^ 2 * ⟪lam, mu⟫_ℝ = (1 / γ ^ 2) * ⟪lam.toLp, mu.toLp⟫_ℝ := by
    rw [WeightedLpSpace.inner_eq]; field_simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun y ↦ ?_, fun mu ↦ ?_⟩
    · simp only [inversePrimalForm_apply, inverseConstraintForm_apply, inversePrimalRhs_apply]
      have hv := h1 y.ofLp.1
      have hg := h2 y.ofLp.2
      simp only [inner_neg_right] at hg
      have hcomm : ⟪-WeightedH20Space.weakLaplacianL y.ofLp.1 - y.ofLp.2.toLp, lam.toLp⟫_ℝ =
          ⟪lam.toLp, -WeightedH20Space.weakLaplacianL y.ofLp.1 - y.ofLp.2.toLp⟫_ℝ :=
        real_inner_comm _ _
      rw [hcomm, inner_sub_right]
      linarith
    · simp only [inverseConstraintForm_apply, zero_apply]; rw [hpen mu]; exact h3 mu
  · rintro ⟨hA, hB⟩
    refine ⟨fun v ↦ ?_, fun g ↦ ?_, fun mu ↦ ?_⟩
    · have hy := hA (WithLp.toLp 2 (v, 0))
      simp only [inversePrimalForm_apply, inverseConstraintForm_apply, inversePrimalRhs_apply,
        WeightedLpSpace.zero_toLp, inner_zero_right, mul_zero, add_zero, sub_zero] at hy
      have hcomm : ⟪-WeightedH20Space.weakLaplacianL v, lam.toLp⟫_ℝ =
          ⟪lam.toLp, -WeightedH20Space.weakLaplacianL v⟫_ℝ := real_inner_comm _ _
      rwa [hcomm] at hy
    · have hy := hA (WithLp.toLp 2 (0, g))
      simp only [inversePrimalForm_apply, inverseConstraintForm_apply, inversePrimalRhs_apply,
        map_zero, inner_zero_right, zero_add] at hy
      have h0 : (-0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) - g.toLp =
          -g.toLp := by simp
      have hcomm : ⟪-g.toLp, lam.toLp⟫_ℝ = ⟪lam.toLp, -g.toLp⟫_ℝ := real_inner_comm _ _
      rw [h0, hcomm] at hy
      exact hy
    · have hmu := hB mu; simp only [inverseConstraintForm_apply, zero_apply] at hmu
      rwa [← hpen mu]

/-- Universal parameter-independent stability constant `c₀` valid across all `0 < β ≤ γ`
(`|β / γ| ≤ 1`). -/
@[expose]
def inverseUniformStabilityConst : ℝ :=
  ContinuousLinearMap.penalizedSaddleInfSupConst (1 / 2) 1 1 1

/-- Definitional unfolding of `inverseUniformStabilityConst`. -/
theorem inverseUniformStabilityConst_def :
    inverseUniformStabilityConst =
      ContinuousLinearMap.penalizedSaddleInfSupConst (1 / 2) 1 1 1 :=
  rfl

/-- Positivity of `inverseUniformStabilityConst`. -/
theorem inverseUniformStabilityConst_pos : 0 < inverseUniformStabilityConst :=
  ContinuousLinearMap.penalizedSaddleInfSupConst_pos (by norm_num) zero_lt_one zero_le_one

private lemma penalizedSaddleInfSupConst_antitone_normA {α β n₁ n₂ εMax : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hn₁ : 0 ≤ n₁) (hn₁₂ : n₁ ≤ n₂) :
    ContinuousLinearMap.penalizedSaddleInfSupConst α β n₂ εMax ≤
      ContinuousLinearMap.penalizedSaddleInfSupConst α β n₁ εMax := by
  have hn₂ : 0 ≤ n₂ := hn₁.trans hn₁₂
  rw [ContinuousLinearMap.penalizedSaddleInfSupConst_def,
    ContinuousLinearMap.penalizedSaddleInfSupConst_def]
  dsimp only
  set δ₁ := min 1 (β ^ 2 / (n₁ + 1))
  set δ₂ := min 1 (β ^ 2 / (n₂ + 1))
  set K₁ := (n₁ / α + 1) ^ (1 / 2 : ℝ)
  set K₂ := (n₂ / α + 1) ^ (1 / 2 : ℝ)
  set θ₁ := min (1 / 2) (β / (8 * K₁ * (εMax ^ 2 + 1) + 1))
  set θ₂ := min (1 / 2) (β / (8 * K₂ * (εMax ^ 2 + 1) + 1))
  have hδ_le : δ₂ ≤ δ₁ :=
    min_le_min_left 1 (div_le_div_of_nonneg_left (sq_nonneg β) (by linarith) (by linarith))
  have hK_le : K₁ ≤ K₂ := Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  have hc₁_le : min (α / 16) (β / (8 * K₂ + 1)) ≤ min (α / 16) (β / (8 * K₁ + 1)) :=
    min_le_min_left _ (div_le_div_of_nonneg_left hβ.le (by positivity) (by gcongr))
  have hθ_le : θ₂ ≤ θ₁ :=
    min_le_min_left _ (div_le_div_of_nonneg_left hβ.le (by positivity) (by gcongr))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (by positivity)
  have hθ₁_nn : 0 ≤ θ₁ := le_min (by norm_num) (by positivity)
  have hθ₂_nn : 0 ≤ θ₂ := le_min (by norm_num) (by positivity)
  have hfrac : (δ₂ / 2) * θ₂ ^ 2 / (1 + δ₂ / β) ≤ (δ₁ / 2) * θ₁ ^ 2 / (1 + δ₁ / β) := by
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    have hθsq : θ₂ ^ 2 ≤ θ₁ ^ 2 := (sq_le_sq₀ hθ₂_nn hθ₁_nn).mpr hθ_le
    have hδprod : δ₂ * (1 + δ₁ / β) ≤ δ₁ * (1 + δ₂ / β) := by
      have : δ₂ * (δ₁ / β) = δ₁ * (δ₂ / β) := by ring
      linarith
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hθsq (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hδprod (by positivity) (by positivity)
    linarith
  exact min_le_min hc₁_le hfrac

/-- **Well-Posedness of the Penalized Saddle-Point Inverse Problem (Theorem 2, `main.tex`, lines
241–264)**: for all `0 < β`, `0 < γ`, and elliptic `H²`-regularity, there exists a unique triple
`(u, f, λ) ∈ V_β × G_β × M_β` solving `IsInverseSaddleSolution Ω Γ β γ ud fp u f lam`. -/
theorem existsUnique_inverseSaddle {d : ℕ}
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ) [hβ : Fact (0 < β)]
    (_hγ : 0 < γ)
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! uflam : WeightedH20Space Ω Γ hΓΩ hreg β × ControlSpace Ω β × MultiplierSpace Ω β,
      IsInverseSaddleSolution Ω Γ β γ ud fp uflam.1 uflam.2.1 uflam.2.2 := by
  have : Fact (0 < β⁻¹) := ⟨inv_pos.mpr hβ.out⟩
  obtain ⟨⟨p, lam⟩, hsol, huniq⟩ :=
    ContinuousLinearMap.existsUnique_penalizedSaddlePoint (by norm_num : (0 : ℝ) < 1 / 2)
      (inversePrimalForm_symm Ω Γ hΓΩ hreg β) (inversePrimalForm_nonneg Ω Γ hΓΩ hreg β)
      (inversePrimalForm_coercive_on_ker β)
      (inverseConstraintForm_flip_satisfiesInfSupWith Ω Γ hΓΩ hreg β) (le_refl |β / γ|)
      (inversePrimalRhs Ω Γ hΓΩ hreg β ud fp) (0 : StrongDual ℝ (MultiplierSpace Ω β))
  dsimp only at hsol huniq
  have hp_eta : (WithLp.toLp 2 (p.ofLp.1, p.ofLp.2) : InversePrimalSpace Ω Γ hΓΩ hreg β) = p :=
    WithLp.toLp_ofLp 2 p
  refine ⟨(p.ofLp.1, p.ofLp.2, lam), ?_, ?_⟩
  · refine (isInverseSaddleSolution_iff_penalizedSaddle ud fp p.ofLp.1 p.ofLp.2 lam).mpr ?_
    rw [hp_eta]; exact hsol
  · rintro ⟨u', f', lam'⟩ h'
    have heq := huniq (WithLp.toLp 2 (u', f'), lam')
      ((isInverseSaddleSolution_iff_penalizedSaddle ud fp u' f' lam').mp h')
    have hp_eq : (WithLp.toLp 2 (u', f') : InversePrimalSpace Ω Γ hΓΩ hreg β) = p :=
      congrArg Prod.fst heq
    have hlam_eq : lam' = lam := congrArg Prod.snd heq
    have hpair : (u', f') = p.ofLp := congrArg WithLp.ofLp hp_eq
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    subst hlam_eq; rfl

/-- Fixed-parameter well-posedness holds in particular whenever `1 / γ < β` (`main.tex`,
Theorem 2, line 243), though parameter-uniform Braess stability (`norm_inverseSaddle_le_of_le`)
requires the reversed inequality `β ≤ γ` (`1 / γ ≤ 1 / β`). -/
theorem existsUnique_inverseSaddle_of_inv_gamma_lt_beta {d : ℕ}
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ) [hβ : Fact (0 < β)]
    (hγ : 0 < γ) (_hinv : 1 / γ < β)
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! uflam : WeightedH20Space Ω Γ hΓΩ hreg β × ControlSpace Ω β × MultiplierSpace Ω β,
      IsInverseSaddleSolution Ω Γ β γ ud fp uflam.1 uflam.2.1 uflam.2.2 :=
  existsUnique_inverseSaddle Ω Γ hΓΩ hreg β γ hγ ud fp

private theorem norm_penalizedSaddle_le_of_abs_le_one
    {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    {a : X →L[ℝ] X →L[ℝ] ℝ} {b : X →L[ℝ] M →L[ℝ] ℝ}
    {α cB ε : ℝ} (hα : 0 < α) (hcB : 0 < cB)
    (ha_symm : ∀ x y : X, a x y = a y x) (ha_nonneg : ∀ x : X, 0 ≤ a x x)
    (ha_ker : ∀ x ∈ b.ker, α * ‖x‖ ^ 2 ≤ a x x) (ha_bound : ∀ x y : X, |a x y| ≤ ‖x‖ * ‖y‖)
    (hb : b.flip.SatisfiesInfSupWith cB) (hε : |ε| ≤ 1)
    {F : StrongDual ℝ X} {x : X} {lam : M}
    (h1 : ∀ y : X, a x y + b y lam = F y)
    (h2 : ∀ mu : M, b x mu - ε ^ 2 * ⟪lam, mu⟫_ℝ = (0 : StrongDual ℝ M) mu) :
    ‖WithLp.toLp 2 (x, lam)‖ ≤
      ‖F‖ / ContinuousLinearMap.penalizedSaddleInfSupConst α cB 1 1 := by
  let G : StrongDual ℝ M := 0
  have heq : (x, lam) = ContinuousLinearMap.penalizedSaddleSolution
      a b hα ha_symm ha_nonneg ha_ker hb hε F G :=
    ContinuousLinearMap.eq_penalizedSaddleSolution
      hα ha_symm ha_nonneg ha_ker hb hε (xlam := (x, lam)) h1 h2
  have hnorm := ContinuousLinearMap.norm_penalizedSaddleSolution_le
    a b hα ha_symm ha_nonneg ha_ker hb hε F G
  have h1' : ‖WithLp.toLp 2 (x, lam)‖ ≤
      ‖F‖ / ContinuousLinearMap.penalizedSaddleInfSupConst α cB ‖a‖ 1 := by
    rw [heq]; simpa [G] using hnorm
  have ha_norm : ‖a‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound a zero_le_one fun p ↦
      ContinuousLinearMap.opNorm_le_bound (a p) (mul_nonneg zero_le_one (norm_nonneg p)) fun q ↦ by
        rw [Real.norm_eq_abs, one_mul]; exact ha_bound p q
  exact h1'.trans (div_le_div_of_nonneg_left (norm_nonneg F)
    (ContinuousLinearMap.penalizedSaddleInfSupConst_pos hα hcB zero_le_one)
    (penalizedSaddleInfSupConst_antitone_normA hα hcB (norm_nonneg a) ha_norm))

/-- **Parameter-Uniform Stability Across All `β ≤ γ` (`|β / γ| ≤ 1`,
Theorem 2, `main.tex`, line 263)**: whenever `0 < β ≤ γ` (`1 / γ ≤ 1 / β`) and elliptic
`H²`-regularity holds, the unique saddle-point solution `(u, f, λ)` satisfies the uniform
a priori estimate `‖((u, f), λ)‖ ≤ (‖u_d‖ + β ‖f_p‖) / inverseUniformStabilityConst` with
constant independent of `β` and `γ`. -/
theorem norm_inverseSaddle_le_of_le {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [hβ : Fact (0 < β)] [Fact (0 < β⁻¹)]
    (hγ : 0 < γ) (hβγ : β ≤ γ)
    {ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d))))}
    {fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : WeightedH20Space Ω Γ hΓΩ hreg β} {f : ControlSpace Ω β} {lam : MultiplierSpace Ω β}
    (hsol : IsInverseSaddleSolution Ω Γ β γ ud fp u f lam) :
    ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) : InversePrimalSpace Ω Γ hΓΩ hreg β), lam)‖ ≤
      (‖ud‖ + β * ‖fp‖) / inverseUniformStabilityConst := by
  have hε : |β / γ| ≤ 1 := by
    rw [abs_of_pos (div_pos hβ.out hγ), div_le_one hγ]; exact hβγ
  have hpen := (isInverseSaddleSolution_iff_penalizedSaddle ud fp u f lam).mp hsol
  have h1 := norm_penalizedSaddle_le_of_abs_le_one (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
    (inversePrimalForm_symm Ω Γ hΓΩ hreg β) (inversePrimalForm_nonneg Ω Γ hΓΩ hreg β)
    (inversePrimalForm_coercive_on_ker β) abs_inversePrimalForm_le
    (inverseConstraintForm_flip_satisfiesInfSupWith Ω Γ hΓΩ hreg β) hε hpen.1 hpen.2
  exact h1.trans (div_le_div_of_nonneg_right
    (norm_inversePrimalRhs_le Ω Γ hΓΩ hreg β ud fp) inverseUniformStabilityConst_pos.le)

/-- Failure of Braess's penalty-vs-multiplier bound (`main.tex`, line 263) when `γ < β`:
for any nonzero `lam ∈ M_β = β⁻¹ L²(Ω)`, the penalty weight `γ⁻² ‖lam‖_{L²(Ω)}²` strictly
exceeds `‖lam‖_{M_β}² = β⁻² ‖lam‖_{L²(Ω)}²`. In particular, the manuscript's printed condition
`1 / γ < β` overlaps with `γ < β` (e.g., `β = 2, γ = 1`) and does not yield the Braess
stability bound. -/
theorem braess_penalty_bound_fails_of_gamma_lt_beta {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {β γ : ℝ} [Fact (0 < β⁻¹)]
    (hγ : 0 < γ) (hγβ : γ < β)
    {lam : MultiplierSpace Ω β} (hlam : lam ≠ 0) :
    ‖lam‖ ^ 2 < (1 / γ ^ 2) * ‖lam.toLp‖ ^ 2 := by
  have hlp_ne : lam.toLp ≠ 0 := fun h0 ↦ hlam (by ext1; exact h0)
  have hlp_pos : 0 < ‖lam.toLp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlp_ne)
  have hinv_lt : (β⁻¹) ^ 2 < 1 / γ ^ 2 := by
    rw [inv_pow, ← one_div]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos hγ) (pow_lt_pow_left₀ hγβ hγ.le two_ne_zero)
  rw [WeightedLpSpace.norm_sq_eq]
  exact mul_lt_mul_of_pos_right hinv_lt hlp_pos

private lemma inv_stab_test_algebra {R L : ℝ} (hR : 0 < R) :
    let den := R ^ 2 + L ^ 2
    (R ^ 2 / den) ^ 2 * L ^ 2 + (R ^ 2 / den - 1) ^ 2 * R ^ 2 =
      (Real.sqrt (L ^ 2 / den) * R) ^ 2 := by
  intro den
  have hden : 0 < den := add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg L)
  rw [mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg L) hden.le)]
  have hden_ne : den ≠ 0 := hden.ne'
  field_simp
  dsimp only [den]
  ring

private lemma norm_le_withLp_prod_prod {A B C : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C]
    (a : A) (b : B) (c : C) :
    ‖a‖ ≤ ‖WithLp.toLp 2 ((WithLp.toLp 2 (a, b) : WithLp 2 (A × B)), c)‖ := by
  have h1 : ‖a‖ ^ 2 ≤ ‖(WithLp.toLp 2 (a, b) : WithLp 2 (A × B))‖ ^ 2 := by
    have hp := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, b))
    change ‖(WithLp.toLp 2 (a, b) : WithLp 2 (A × B))‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 at hp
    rw [hp]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ‖(WithLp.toLp 2 (a, b) : WithLp 2 (A × B))‖ ^ 2 ≤
      ‖WithLp.toLp 2 ((WithLp.toLp 2 (a, b) : WithLp 2 (A × B)), c)‖ ^ 2 := by
    have hp := WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 ((WithLp.toLp 2 (a, b) : WithLp 2 (A × B)), c))
    change ‖WithLp.toLp 2 ((WithLp.toLp 2 (a, b) : WithLp 2 (A × B)), c)‖ ^ 2 =
      ‖(WithLp.toLp 2 (a, b) : WithLp 2 (A × B))‖ ^ 2 + ‖c‖ ^ 2 at hp
    rw [hp]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2)

private lemma inverseFunctional_test_val {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    (hreg : ∃ C, EllipticH2Regularity Ω C)
    (u₀ : H2ZeroTraceSpace Ω) (hrestr : wkp2RestrGammaL hΓΩ u₀.1 ≠ 0)
    (β : ℝ) [Fact (0 < β)] :
    ∃ v₀ : WeightedH20Space Ω Γ hΓΩ hreg β,
      inverseFunctional Ω Γ β 1 (wkp2RestrGammaL hΓΩ u₀.1) 0 v₀ 0 =
        (Real.sqrt (‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2 /
            (‖wkp2RestrGammaL hΓΩ u₀.1‖ ^ 2 +
              ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2)) *
          ‖wkp2RestrGammaL hΓΩ u₀.1‖) ^ 2 := by
  let ud := wkp2RestrGammaL hΓΩ u₀.1
  let R₀ : ℝ := ‖ud‖
  let L₀ : ℝ := ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖
  let t : ℝ := R₀ ^ 2 / (R₀ ^ 2 + L₀ ^ 2)
  let θ : ℝ := Real.sqrt (L₀ ^ 2 / (R₀ ^ 2 + L₀ ^ 2))
  let v₀ : WeightedH20Space Ω Γ hΓΩ hreg β := t • ⟨u₀⟩
  refine ⟨v₀, ?_⟩
  have hR0 : 0 < R₀ := norm_pos_iff.mpr hrestr
  have hden : 0 < R₀ ^ 2 + L₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hR0) (sq_nonneg L₀)
  have hlap_v0 :
      WeightedH20Space.weakLaplacianL v₀ = t • TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1 := by
    change WeightedH20Space.weakLaplacianL (t • (⟨u₀⟩ : WeightedH20Space Ω Γ hΓΩ hreg β)) = _
    rw [map_smul]; rfl
  have hres_v0 : WeightedH20Space.restrGammaL v₀ = t • ud := by
    change WeightedH20Space.restrGammaL (t • (⟨u₀⟩ : WeightedH20Space Ω Γ hΓΩ hreg β)) = _
    rw [map_smul]; rfl
  change 1 ^ 2 * ‖-WeightedH20Space.weakLaplacianL v₀ - (0 : ControlSpace Ω β).toLp‖ ^ 2 +
      ‖WeightedH20Space.restrGammaL v₀ - ud‖ ^ 2 +
      β ^ 2 * ‖(0 : ControlSpace Ω β).toLp - 0‖ ^ 2 = (θ * R₀) ^ 2
  rw [hlap_v0, hres_v0, WeightedLpSpace.zero_toLp, sub_zero, sub_self, norm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero, one_pow, one_mul,
    norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg (sq_nonneg R₀) hden.le)]
  have hsub : t • ud - ud = (t - 1) • ud := by rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  exact inv_stab_test_algebra hR0

private lemma inverseSaddle_restr_sub_le {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    (hreg : ∃ C, EllipticH2Regularity Ω C)
    (u₀ : H2ZeroTraceSpace Ω) (hrestr : wkp2RestrGammaL hΓΩ u₀.1 ≠ 0)
    (β : ℝ) [Fact (0 < β)]
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β)
    (lam : MultiplierSpace Ω β)
    (hsol : IsInverseSaddleSolution Ω Γ β 1 (wkp2RestrGammaL hΓΩ u₀.1) 0 u f lam) :
    ‖WeightedH20Space.restrGammaL u - wkp2RestrGammaL hΓΩ u₀.1‖ ≤
      Real.sqrt (‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2 /
        (‖wkp2RestrGammaL hΓΩ u₀.1‖ ^ 2 +
          ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2)) *
        ‖wkp2RestrGammaL hΓΩ u₀.1‖ := by
  have hred : IsInverseReducedSolution Ω Γ β 1 (wkp2RestrGammaL hΓΩ u₀.1) 0 u f :=
    (isInverseReduced_iff_exists_saddle Ω Γ β 1 one_ne_zero
      (wkp2RestrGammaL hΓΩ u₀.1) 0 u f).mpr ⟨lam, hsol⟩
  obtain ⟨v₀, hval_v0⟩ := inverseFunctional_test_val hreg u₀ hrestr β
  have hle : inverseFunctional Ω Γ β 1 (wkp2RestrGammaL hΓΩ u₀.1) 0 u f ≤
      inverseFunctional Ω Γ β 1 (wkp2RestrGammaL hΓΩ u₀.1) 0 v₀ 0 := by
    rw [(add_sub_cancel u v₀).symm, (add_sub_cancel f 0).symm, inverseFunctional_expansion]
    have hL1 : ⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL (v₀ - u)⟫_ℝ +
        (1 : ℝ) ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u - f.toLp,
          -WeightedH20Space.weakLaplacianL (v₀ - u)⟫_ℝ -
        ⟪wkp2RestrGammaL hΓΩ u₀.1, WeightedH20Space.restrGammaL (v₀ - u)⟫_ℝ = 0 :=
      sub_eq_zero.mpr (hred.1 (v₀ - u))
    have hL2 : (1 : ℝ) ^ 2 * ⟪-WeightedH20Space.weakLaplacianL u, -(0 - f).toLp⟫_ℝ +
        (β ^ 2 + (1 : ℝ) ^ 2) * ⟪f.toLp, (0 - f).toLp⟫_ℝ -
        β ^ 2 * ⟪(0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
          (0 - f).toLp⟫_ℝ = 0 :=
      sub_eq_zero.mpr (hred.2 (0 - f))
    have hQ : 0 ≤ (1 : ℝ) ^ 2 * ‖-WeightedH20Space.weakLaplacianL (v₀ - u) - (0 - f).toLp‖ ^ 2 +
        ‖WeightedH20Space.restrGammaL (v₀ - u)‖ ^ 2 + β ^ 2 * ‖(0 - f).toLp‖ ^ 2 := by
      positivity
    rw [hL1, hL2, add_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right hQ
  have h1 : ‖WeightedH20Space.restrGammaL u - wkp2RestrGammaL hΓΩ u₀.1‖ ^ 2 ≤
      inverseFunctional Ω Γ β 1 (wkp2RestrGammaL hΓΩ u₀.1) 0 u f := by
    rw [inverseFunctional_def]
    have hn1 : 0 ≤ (1 : ℝ) ^ 2 * ‖-WeightedH20Space.weakLaplacianL u - f.toLp‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hn2 : 0 ≤ β ^ 2 *
        ‖f.toLp - (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (le_add_of_nonneg_left hn1).trans (le_add_of_nonneg_right hn2)
  have hres_sq : ‖WeightedH20Space.restrGammaL u - wkp2RestrGammaL hΓΩ u₀.1‖ ^ 2 ≤
      (Real.sqrt (‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2 /
          (‖wkp2RestrGammaL hΓΩ u₀.1‖ ^ 2 +
            ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2)) *
        ‖wkp2RestrGammaL hΓΩ u₀.1‖) ^ 2 :=
    h1.trans (hle.trans_eq hval_v0)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hres_sq

private lemma inverseSaddle_lower_of_sol {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    (hreg : ∃ C, EllipticH2Regularity Ω C)
    (u₀ : H2ZeroTraceSpace Ω) (hrestr : wkp2RestrGammaL hΓΩ u₀.1 ≠ 0)
    (β : ℝ) [hβ : Fact (0 < β)]
    (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β)
    (lam : MultiplierSpace Ω β)
    (hsol : IsInverseSaddleSolution Ω Γ β 1 (wkp2RestrGammaL hΓΩ u₀.1) 0 u f lam) :
    β * ((1 - Real.sqrt (‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2 /
        (‖wkp2RestrGammaL hΓΩ u₀.1‖ ^ 2 +
          ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2))) *
        ‖wkp2RestrGammaL hΓΩ u₀.1‖ /
        max (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) 1) ≤ ‖u‖ := by
  let ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) :=
    wkp2RestrGammaL hΓΩ u₀.1
  let R₀ : ℝ := ‖ud‖
  let L₀ : ℝ := ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖
  let θ : ℝ := Real.sqrt (L₀ ^ 2 / (R₀ ^ 2 + L₀ ^ 2))
  let K : ℝ := max (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) 1
  have hC_reg : EllipticH2Regularity Ω hreg.choose := hreg.choose_spec
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hres_le : ‖WeightedH20Space.restrGammaL u - ud‖ ≤ θ * R₀ :=
    inverseSaddle_restr_sub_le hreg u₀ hrestr β u f lam hsol
  have htri : R₀ ≤ ‖WeightedH20Space.restrGammaL u‖ + ‖WeightedH20Space.restrGammaL u - ud‖ := by
    have heq : ud = WeightedH20Space.restrGammaL u + (ud - WeightedH20Space.restrGammaL u) :=
      (add_sub_cancel _ _).symm
    have hadd :
        ‖ud‖ ≤ ‖WeightedH20Space.restrGammaL u‖ + ‖ud - WeightedH20Space.restrGammaL u‖ := by
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    rwa [norm_sub_rev] at hadd
  have hδ_le : (1 - θ) * R₀ ≤ ‖WeightedH20Space.restrGammaL u‖ := by
    rw [sub_mul, one_mul, sub_le_iff_le_add]
    exact htri.trans (add_le_add le_rfl hres_le)
  have hrestr_bound :
      ‖WeightedH20Space.restrGammaL u‖ ≤ K * ‖WeightedH20Space.weakLaplacianL u‖ := by
    have hb1 : ‖WeightedH20Space.restrGammaL u‖ ≤
        ‖wkp2RestrGammaL hΓΩ‖ * ‖(u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ :=
      (wkp2RestrGammaL hΓΩ).le_opNorm _
    have hb2 : ‖(u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ ≤
        hreg.choose *
          ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ :=
      hC_reg.2 u.toH2ZeroTrace
    have hlap_eq :
        TauCeti.PDE.wkpWeakLaplacianL Ω 2 (u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2) =
          WeightedH20Space.weakLaplacianL u := rfl
    rw [hlap_eq] at hb2
    have hb3 : ‖wkp2RestrGammaL hΓΩ‖ * ‖(u.toH2ZeroTrace : TauCeti.Wkp volume Ω 2 2)‖ ≤
        (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) * ‖WeightedH20Space.weakLaplacianL u‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
    have hb4 : (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) * ‖WeightedH20Space.weakLaplacianL u‖ ≤
        K * ‖WeightedH20Space.weakLaplacianL u‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact hb1.trans (hb3.trans hb4)
  have hlap_low : (1 - θ) * R₀ / K ≤ ‖WeightedH20Space.weakLaplacianL u‖ :=
    (div_le_iff₀' hK).mpr (hδ_le.trans hrestr_bound)
  have hsq : (β * ‖WeightedH20Space.weakLaplacianL u‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WeightedH20Space.norm_sq_eq, mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hu1 : β * ‖WeightedH20Space.weakLaplacianL u‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (mul_nonneg hβ.out.le (norm_nonneg _)) (norm_nonneg _)).mp hsq
  exact (mul_le_mul_of_nonneg_left hlap_low hβ.out.le).trans hu1

private lemma inverseSaddle_lower_of_trace_nonzero {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    (hreg : ∃ C, EllipticH2Regularity Ω C)
    (u₀ : H2ZeroTraceSpace Ω) (hrestr : wkp2RestrGammaL hΓΩ u₀.1 ≠ 0)
    (β : ℝ) [Fact (0 < β)] [Fact (0 < β⁻¹)] :
    ∃ (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β)
      (lam : MultiplierSpace Ω β),
      IsInverseSaddleSolution Ω Γ β 1 (wkp2RestrGammaL hΓΩ u₀.1) 0 u f lam ∧
      β * ((1 - Real.sqrt (‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2 /
          (‖wkp2RestrGammaL hΓΩ u₀.1‖ ^ 2 +
            ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖ ^ 2))) *
          ‖wkp2RestrGammaL hΓΩ u₀.1‖ /
          max (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) 1) ≤
        ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) : InversePrimalSpace Ω Γ hΓΩ hreg β), lam)‖ := by
  obtain ⟨⟨u, f, lam⟩, hsol, _⟩ :=
    existsUnique_inverseSaddle Ω Γ hΓΩ hreg β 1 one_pos (wkp2RestrGammaL hΓΩ u₀.1) 0
  exact ⟨u, f, lam, hsol,
    (inverseSaddle_lower_of_sol hreg u₀ hrestr β u f lam hsol).trans
      (norm_le_withLp_prod_prod u f lam)⟩

/-- **Failure of parameter-uniform stability under the printed condition `1 / γ < β`**
(`main.tex`, lines 243, 263): whenever `Ω` admits a function `u₀ ∈ H₀²(Ω)` with nonzero trace on
`Γ`, no uniform stability constant `C` can bound `‖((u, f), λ)‖` by `C * (‖u_d‖ + β * ‖f_p‖)`
across all `β, γ > 0` satisfying `1 / γ < β` (taking `γ = 1`, `f_p = 0`, `u_d = u₀|_Γ`, and
`β → ∞`). -/
theorem not_uniformStability_of_inv_gamma_lt_beta {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    (hreg : ∃ C, EllipticH2Regularity Ω C)
    (u₀ : H2ZeroTraceSpace Ω) (hrestr : wkp2RestrGammaL hΓΩ u₀.1 ≠ 0) (M : ℝ) :
    let ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) :=
      wkp2RestrGammaL hΓΩ u₀.1
    let fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := 0
    ∃ (β : ℝ) (_hβ : Fact (0 < β)) (_hβinv : Fact (0 < β⁻¹)), (1 : ℝ) / 1 < β ∧
      ∃ (u : WeightedH20Space Ω Γ hΓΩ hreg β) (f : ControlSpace Ω β)
        (lam : MultiplierSpace Ω β),
        IsInverseSaddleSolution Ω Γ β 1 ud fp u f lam ∧
        M * (‖ud‖ + β * ‖fp‖) <
          ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) : InversePrimalSpace Ω Γ hΓΩ hreg β), lam)‖ := by
  intro ud fp
  let R₀ : ℝ := ‖ud‖
  have hR0 : 0 < R₀ := norm_pos_iff.mpr hrestr
  let L₀ : ℝ := ‖TauCeti.PDE.wkpWeakLaplacianL Ω 2 u₀.1‖
  let den : ℝ := R₀ ^ 2 + L₀ ^ 2
  have hden : 0 < den := add_pos_of_pos_of_nonneg (sq_pos_of_pos hR0) (sq_nonneg L₀)
  let θ : ℝ := Real.sqrt (L₀ ^ 2 / den)
  have hθ_lt : θ < 1 := by
    have hratio : L₀ ^ 2 / den < 1 :=
      (div_lt_one hden).mpr (lt_add_of_pos_left _ (sq_pos_of_pos hR0))
    exact (Real.sqrt_lt' one_pos).mpr (by simpa using hratio)
  let δ : ℝ := (1 - θ) * R₀
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hθ_lt) hR0
  let K : ℝ := max (‖wkp2RestrGammaL hΓΩ‖ * hreg.choose) 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  let β : ℝ := max 2 ((max M 0 + 1) * R₀ * K / δ)
  have hβ2 : 2 ≤ β := le_max_left _ _
  have hβ : 0 < β := by linarith
  have hinv : (1 : ℝ) / 1 < β := by linarith
  have : Fact (0 < β) := ⟨hβ⟩
  have : Fact (0 < β⁻¹) := ⟨inv_pos.mpr hβ⟩
  obtain ⟨u, f, lam, hsol, hlow⟩ :=
    inverseSaddle_lower_of_trace_nonzero hreg u₀ hrestr β
  have hβ_bound : (max M 0 + 1) * R₀ * K / δ ≤ β := le_max_right _ _
  have hmain : (max M 0 + 1) * R₀ ≤ β * (δ / K) := by
    have h1 := (div_le_iff₀ hδ).mp hβ_bound
    calc (max M 0 + 1) * R₀
        = ((max M 0 + 1) * R₀ * K) / K := by field_simp
      _ ≤ (β * δ) / K := div_le_div_of_nonneg_right h1 hK.le
      _ = β * (δ / K) := by ring
  have hfp_zero : ‖fp‖ = 0 := norm_zero
  refine ⟨β, ‹Fact (0 < β)›, ‹Fact (0 < β⁻¹)›, hinv, u, f, lam, hsol, ?_⟩
  rw [hfp_zero, mul_zero, add_zero]
  have hMR : M * R₀ ≤ max M 0 * R₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le
  have hMR_lt : max M 0 * R₀ < (max M 0 + 1) * R₀ := by nlinarith [hR0]
  exact (hMR.trans_lt hMR_lt).trans_le (hmain.trans hlow)

/-- **Well-Posedness of the Reduced Variational Inverse Problem (Theorem 2, `main.tex`, line
243)**: unique solvability of `IsInverseReducedSolution`. -/
theorem existsUnique_inverseReduced {d : ℕ}
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ) [Fact (0 < β)]
    (hγ : 0 < γ)
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! uf : WeightedH20Space Ω Γ hΓΩ hreg β × ControlSpace Ω β,
      IsInverseReducedSolution Ω Γ β γ ud fp uf.1 uf.2 := by
  obtain ⟨⟨u, f, lam⟩, hsad, huniq⟩ :=
    existsUnique_inverseSaddle Ω Γ hΓΩ hreg β γ hγ ud fp
  refine ⟨(u, f), ?_, ?_⟩
  · exact (isInverseReduced_iff_exists_saddle Ω Γ β γ hγ.ne' ud fp u f).mpr ⟨lam, hsad⟩
  · rintro ⟨u', f'⟩ hred'
    obtain ⟨lam', hsad'⟩ :=
      (isInverseReduced_iff_exists_saddle Ω Γ β γ hγ.ne' ud fp u' f').mp hred'
    have heq := huniq (u', f', lam') hsad'
    exact Prod.ext (congrArg (fun z ↦ z.1) heq) (congrArg (fun z ↦ z.2.1) heq)

/-- **Existence and Uniqueness of the Least-Squares Minimizer (Theorem 2, `main.tex`, line 243)**:
unique global minimizer of `inverseFunctional` on `V_β × G_β`. -/
theorem existsUnique_minOn_inverseFunctional {d : ℕ}
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ) [Fact (0 < β)]
    (hγ : 0 < γ)
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! uf : WeightedH20Space Ω Γ hΓΩ hreg β × ControlSpace Ω β,
      IsMinOn (Function.uncurry (inverseFunctional Ω Γ β γ ud fp)) Set.univ uf := by
  obtain ⟨uf, hred, huniq⟩ :=
    existsUnique_inverseReduced Ω Γ hΓΩ hreg β γ hγ ud fp
  refine ⟨uf, ?_, ?_⟩
  · exact (isMinOn_inverseFunctional_iff_reduced Ω Γ β γ ud fp uf.1 uf.2).mpr hred
  · rintro uf' hmin'
    exact huniq uf'
      ((isMinOn_inverseFunctional_iff_reduced Ω Γ β γ ud fp uf'.1 uf'.2).mp hmin')

end WellPosedness

end Papers.arxiv_2312_03496

end
