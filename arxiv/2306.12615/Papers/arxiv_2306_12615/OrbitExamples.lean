module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ming Chan, "Wedge product matrices and
   orbits of principal congruence subgroups", arXiv:2306.12615,
   https://arxiv.org/abs/2306.12615, DOI: https://doi.org/10.1016/j.laa.2024.05.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12615.OrbitRepresentatives

/-!
# Counterexamples, Worked Non-Real Example, and Intended-Domain Witnesses

This module formalizes the counterexamples for the displayed equation discrepancies in Subsection
3.2, the worked non-real example of Subsection 3.2, and non-degenerate non-real Eisenstein
witnesses across all five invariant loci for Yao Ming Chan, *Wedge product matrices and orbits of
principal congruence subgroups* (`arXiv:2306.12615`, `main.tex`).

## Main declarations

* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.erratum_case_one_to_four_forces_C₁_eq_one`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.erratum_case_one_no_literal_y2_params`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.erratum_case_two_no_literal_y2_params`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.erratum_case_three_no_literal_y2_params`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.erratum_case_four_no_literal_y2_params`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.erratum_case_four_literal_conclusion_false`:
  algebraic obstruction and counterexamples to $p_2 s_2 - q_2 s_2 = 1$ in Cases 1–4.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.example32Invariants`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.example32Matrix`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.example32Matrix_mem_gammaThree`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.orbitInvariants_example32Matrix`,
  `Matrix.SpecialLinearGroup.example32Matrix_eq_factorization`,
  `Matrix.SpecialLinearGroup.erratum_example32_printed_V_ne`,
  `Matrix.SpecialLinearGroup.gammaInftyLeftCoset_example32Matrix_eq_orbitRepresentative`:
  worked non-real example verification and exact orbit comparison.
* `Matrix.SpecialLinearGroup.exists_nonreal_joint_witness_case_one_params`,
  `Matrix.SpecialLinearGroup.exists_nonreal_witness_case_one`..`five`:
  non-real Eisenstein witnesses across all five cases and end-to-end joint instantiation of
  `existsUnique_case_one_params` and `orbit_representative_case_one` on `example32Invariants`.

## Source correspondence

* Subsection 3.2 (Theorem 3.3, Eqs. (3.4)–(3.7),
  lines 1442–1494) and Example 3.2 (Eq. (3.21), lines
  1756–1810):
  `example32Invariants`, `isOrbitInvariant_example32Invariants`, `example32Matrix`,
  `orbitInvariants_example32Matrix`, `example32Matrix_eq_factorization`,
  `example32Y3_not_isCanonicalResidue`, `not_isSectorRep_two_add_three_omega`,
  `isSectorRep_three_add_omega`, `exists_nonreal_joint_witness_case_one_params`,
  `exists_nonreal_witness_case_one`..`five`.

## Formalization Notes

* Statement discrepancy in Theorem 3.3 Cases 1–4, Eqs. (3.4)–(3.7) (lines 1446, 1460, 1474,
  1488): all four blocks print $p_2 s_2 - q_2 s_2 = 1$ instead of $p_2 s_2 - q_2 r_2 = 1$ (line
  1584), forcing $C_1 = 1$ (`erratum_case_one_to_four_forces_C₁_eq_one`, refuted for $C_1 \ne 1$
  by `erratum_case_one_no_literal_y2_params`..`erratum_case_four_no_literal_y2_params`) and
  failing $\det(X) = 1 \wedge \mathrm{Inv}(X) = S$ even at $C_1 = 1$
  (`erratum_case_four_literal_conclusion_false`).
* Displayed-entry discrepancy in Example 3.2, Eq. (3.21) (lines 1777–1809): line 1781 prints
  $2 + \omega$ for $(V)_{1,2}$ whereas $((W^{-1})_3)_{1,2} = 1 + 2\omega$
  (`example32Matrix_eq_factorization` vs `erratum_example32_printed_V_ne`), and $y_1$ uses
  $2 + 3\omega$ of complex argument $> \pi / 3$ outside `IsSectorRep`
  (`not_isSectorRep_two_add_three_omega` vs `isSectorRep_three_add_omega`).
-/

public section

namespace Papers.arxiv_2306_12615

namespace Matrix.SpecialLinearGroup
open _root_.Matrix _root_.Matrix.SpecialLinearGroup

/-! ### Algebraic obstruction and disproofs of $p_2 s_2 - q_2 s_2 = 1$ in Cases 1–4 -/

/-- **General algebraic obstruction to $p_2 s_2 - q_2 s_2 = 1$.** If $3 \mid C_1 - 1$,
$s_2 = u C_1$ ($u \in \mathbb{Z}[\omega]^\times$), and $p_2 s_2 - q_2 s_2 = 1$, then $C_1 = 1$. -/
theorem erratum_case_one_to_four_forces_C₁_eq_one
    {C₁ p₂ q₂ s₂ : EisensteinInt} {u : EisensteinIntˣ}
    (h3C₁ : (3 : EisensteinInt) ∣ C₁ - 1) (hs₂ : s₂ = (u : EisensteinInt) * C₁)
    (hlit : p₂ * s₂ - q₂ * s₂ = 1) : C₁ = 1 := by
  have hprod : (p₂ - q₂) * (u : EisensteinInt) * C₁ = 1 := by
    rw [hs₂] at hlit; linear_combination hlit
  exact EisensteinInt.eq_one_of_isUnit_of_three_dvd_sub_one
    (IsUnit.of_mul_eq_one ((p₂ - q₂) * (u : EisensteinInt)) (by linear_combination hprod)) h3C₁

private lemma isOrbitInvariant_mk_helper
    {A₁ B₁ C₁ A₂ B₂ C₂ q₁ q₂ q₃ q₄ r₁ r₂ x₁ y₁ z₁ x₂ y₂ z₂ : EisensteinInt}
    (h1 : A₁ = 3 * q₁) (h2 : A₂ = 3 * q₂) (h3 : B₁ = 3 * q₃) (h4 : B₂ = 3 * q₄)
    (h5 : C₁ - 1 = 3 * r₁) (h6 : C₂ - 1 = 3 * r₂)
    (hb1 : x₁ * A₁ + y₁ * B₁ + z₁ * C₁ = 1) (hb2 : x₂ * A₂ + y₂ * B₂ + z₂ * C₂ = 1)
    (hI4 : A₁ * C₂ - B₁ * B₂ + C₁ * A₂ = 0) :
    EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) :=
  (EisensteinInt.isOrbitInvariant_mk_iff A₁ B₁ C₁ A₂ B₂ C₂).mpr
    ⟨⟨⟨q₁, h1⟩, ⟨q₂, h2⟩, ⟨q₃, h3⟩, ⟨q₄, h4⟩⟩, ⟨⟨r₁, h5⟩, ⟨r₂, h6⟩⟩,
      ⟨EisensteinInt.gcdThree_eq_one_of_bezout hb1,
        EisensteinInt.gcdThree_eq_one_of_bezout hb2⟩, hI4⟩

/-- The 6-tuple of invariants $(-3 + 6\omega, -3, -2 - 3\omega, -6 + 3\omega, 3 - 6\omega,
4 + 3\omega)$ from Example 3.2. -/
@[expose, nolint defsWithUnderscore] def example32Invariants :
    EisensteinInt × EisensteinInt × EisensteinInt ×
      EisensteinInt × EisensteinInt × EisensteinInt :=
  (-3 + 6 * QuadraticAlgebra.omega, -3, -2 - 3 * QuadraticAlgebra.omega,
    -6 + 3 * QuadraticAlgebra.omega, 3 - 6 * QuadraticAlgebra.omega, 4 + 3 * QuadraticAlgebra.omega)

/-- Definitional formula for `Matrix.SpecialLinearGroup.example32Invariants`. -/
theorem example32Invariants_def :
    example32Invariants =
      (-3 + 6 * QuadraticAlgebra.omega, -3, -2 - 3 * QuadraticAlgebra.omega,
        -6 + 3 * QuadraticAlgebra.omega, 3 - 6 * QuadraticAlgebra.omega,
        4 + 3 * QuadraticAlgebra.omega) := rfl

/-- `example32Invariants` satisfies `(I1)`–`(I4)` (`EisensteinInt.IsOrbitInvariant`). -/
theorem isOrbitInvariant_example32Invariants :
    EisensteinInt.IsOrbitInvariant example32Invariants :=
  isOrbitInvariant_mk_helper (q₁ := -1 + 2 * QuadraticAlgebra.omega)
    (q₂ := -2 + QuadraticAlgebra.omega) (q₃ := -1) (q₄ := 1 - 2 * QuadraticAlgebra.omega)
    (r₁ := -1 - QuadraticAlgebra.omega) (r₂ := 1 + QuadraticAlgebra.omega)
    (x₁ := 0) (y₁ := -1 - QuadraticAlgebra.omega) (z₁ := 1)
    (x₂ := -3 * QuadraticAlgebra.omega) (y₂ := 3 + 3 * QuadraticAlgebra.omega)
    (z₂ := -11 - 3 * QuadraticAlgebra.omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- **First-case existence refutation of $p_2 s_2 - q_2 s_2 = 1$.** -/
theorem erratum_case_one_no_literal_y2_params :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt,
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧ A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
        ¬ ∃ (p₂ q₂ s₂ : EisensteinInt) (α : EisensteinIntˣ),
          s₂ = (↑α⁻¹ : EisensteinInt) * C₁ ∧ p₂ * s₂ - q₂ * s₂ = 1 := by
  refine ⟨example32Invariants.1, example32Invariants.2.1, example32Invariants.2.2.1,
    example32Invariants.2.2.2.1, example32Invariants.2.2.2.2.1, example32Invariants.2.2.2.2.2,
    isOrbitInvariant_example32Invariants, by decide, by decide, ?_⟩
  rintro ⟨p₂, q₂, s₂, α, hs₂, hlit⟩
  have hC₁ : (3 : EisensteinInt) ∣ example32Invariants.2.2.1 - 1 :=
    ((EisensteinInt.isOrbitInvariant_mk_iff _ _ _ _ _ _).mp
      isOrbitInvariant_example32Invariants).2.1.1
  exact (by decide : example32Invariants.2.2.1 ≠ 1)
    (erratum_case_one_to_four_forces_C₁_eq_one hC₁ hs₂ hlit)

/-- **Second-case existence refutation of $p_2 s_2 - q_2 s_2 = 1$.** -/
theorem erratum_case_two_no_literal_y2_params :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt,
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧ A₁ ≠ 0 ∧ A₂ = 0 ∧
        ¬ ∃ (p₂ q₂ s₂ : EisensteinInt) (α : EisensteinIntˣ),
          s₂ = (↑α⁻¹ : EisensteinInt) * C₁ ∧ p₂ * s₂ - q₂ * s₂ = 1 := by
  have hInv : EisensteinInt.IsOrbitInvariant (9, 3, 4, 0, 3, 1) :=
    isOrbitInvariant_mk_helper (q₁ := 3) (q₂ := 0) (q₃ := 1) (q₄ := 1) (r₁ := 1) (r₂ := 0)
      (x₁ := 0) (y₁ := -1) (z₁ := 1) (x₂ := 0) (y₂ := 0) (z₂ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨9, 3, 4, 0, 3, 1, hInv, by decide, rfl, ?_⟩
  rintro ⟨p₂, q₂, s₂, α, hs₂, hlit⟩
  have hC₁ : (3 : EisensteinInt) ∣ (4 : EisensteinInt) - 1 :=
    ((EisensteinInt.isOrbitInvariant_mk_iff _ _ _ _ _ _).mp hInv).2.1.1
  exact (by decide : (4 : EisensteinInt) ≠ 1)
    (erratum_case_one_to_four_forces_C₁_eq_one hC₁ hs₂ hlit)

/-- **Third-case existence refutation of $p_2 s_2 - q_2 s_2 = 1$.** -/
theorem erratum_case_three_no_literal_y2_params :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt,
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧ A₁ = 0 ∧ B₁ ≠ 0 ∧ A₂ ≠ 0 ∧
        ¬ ∃ (p₂ q₂ s₂ : EisensteinInt) (α : EisensteinIntˣ),
          s₂ = (↑α⁻¹ : EisensteinInt) * C₁ ∧ p₂ * s₂ - q₂ * s₂ = 1 := by
  have hInv : EisensteinInt.IsOrbitInvariant (0, 3, 4, 9, 12, 1) :=
    isOrbitInvariant_mk_helper (q₁ := 0) (q₂ := 3) (q₃ := 1) (q₄ := 4) (r₁ := 1) (r₂ := 0)
      (x₁ := 0) (y₁ := -1) (z₁ := 1) (x₂ := 0) (y₂ := 0) (z₂ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨0, 3, 4, 9, 12, 1, hInv, rfl, by decide, by decide, ?_⟩
  rintro ⟨p₂, q₂, s₂, α, hs₂, hlit⟩
  have hC₁ : (3 : EisensteinInt) ∣ (4 : EisensteinInt) - 1 :=
    ((EisensteinInt.isOrbitInvariant_mk_iff _ _ _ _ _ _).mp hInv).2.1.1
  exact (by decide : (4 : EisensteinInt) ≠ 1)
    (erratum_case_one_to_four_forces_C₁_eq_one hC₁ hs₂ hlit)

/-- **Fourth-case existence refutation of $p_2 s_2 - q_2 s_2 = 1$.** -/
theorem erratum_case_four_no_literal_y2_params :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt,
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧ A₁ = 0 ∧ A₂ = 0 ∧ B₁ ≠ 0 ∧
        ¬ ∃ (p₂ q₂ s₂ : EisensteinInt) (β : EisensteinIntˣ),
          s₂ = (β : EisensteinInt) * C₁ ∧ p₂ * s₂ - q₂ * s₂ = 1 := by
  have hInv : EisensteinInt.IsOrbitInvariant (0, 3, 4, 0, 0, 1) :=
    isOrbitInvariant_mk_helper (q₁ := 0) (q₂ := 0) (q₃ := 1) (q₄ := 0) (r₁ := 1) (r₂ := 0)
      (x₁ := 0) (y₁ := -1) (z₁ := 1) (x₂ := 0) (y₂ := 0) (z₂ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨0, 3, 4, 0, 0, 1, hInv, rfl, rfl, by decide, ?_⟩
  rintro ⟨p₂, q₂, s₂, β, hs₂, hlit⟩
  have hC₁ : (3 : EisensteinInt) ∣ (4 : EisensteinInt) - 1 :=
    ((EisensteinInt.isOrbitInvariant_mk_iff _ _ _ _ _ _).mp hInv).2.1.1
  exact (by decide : (4 : EisensteinInt) ≠ 1)
    (erratum_case_one_to_four_forces_C₁_eq_one hC₁ hs₂ hlit)

private def erratumCase4WM : Matrix (Fin 3) (Fin 3) EisensteinInt :=
  Matrix.diagonal ![1, 1, 1] * Matrix.phiOne 1 *
    Matrix.phiTwo (Matrix.of ![![2, 1], ![3, 1]]) * Matrix.phiOne 1

private def erratumCase4WinvM : Matrix (Fin 3) (Fin 3) EisensteinInt :=
  Matrix.of ![![1, 0, 0], ![0, -1, 1], ![0, 3, -2]]

private theorem erratumCase4_mul_inv : erratumCase4WM * erratumCase4WinvM = 1 := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> decide

private theorem erratumCase4_inv_mul : erratumCase4WinvM * erratumCase4WM = 1 := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> decide

/-- **Conclusion refutation even when $C_1 = 1$.** At $(0, 3, 1, 0, 0, 1)$, satisfying every
literal fourth-case condition with $y_2 = \begin{pmatrix} 2 & 1 \\ 3 & 1 \end{pmatrix}$ gives
$W \in \mathrm{GL}_3(\mathbb{Z}[\omega])$ ($\det W = -1$) whose mod-$3\mathfrak{o}$ product
$X = ((W^{-1})_3)\,W$ has $\det X \ne 1$ and $\mathrm{Inv}(X) \ne (0, 3, 1, 0, 0, 1)$. -/
theorem erratum_case_four_literal_conclusion_false :
    ∃ (A₁ B₁ C₁ A₂ B₂ C₂ p₂ q₂ r₂ s₂ : EisensteinInt) (α β γ : EisensteinIntˣ)
      (W : GL (Fin 3) EisensteinInt),
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        A₁ = 0 ∧ A₂ = 0 ∧ B₁ ≠ 0 ∧
        EisensteinInt.IsSectorRep r₂ ∧ EisensteinInt.IsCanonicalResidue r₂ p₂ ∧
        B₁ = (α : EisensteinInt) * r₂ ∧ s₂ = (β : EisensteinInt) * C₁ ∧
        p₂ * s₂ - q₂ * s₂ = 1 ∧ α * β = 1 ∧ γ = 1 ∧
        (W : Matrix (Fin 3) (Fin 3) EisensteinInt) =
          Matrix.diagonal ![(γ : EisensteinInt), (β : EisensteinInt), (α : EisensteinInt)] *
            Matrix.phiOne 1 * Matrix.phiTwo (Matrix.of ![![p₂, q₂], ![r₂, s₂]]) * Matrix.phiOne 1 ∧
        let V := Matrix.modThreeMatrix ((↑W⁻¹ : Matrix (Fin 3) (Fin 3) EisensteinInt))
        let X := V * (W : Matrix (Fin 3) (Fin 3) EisensteinInt)
        X.det ≠ 1 ∧ Matrix.wedgeInvariants X ≠ (A₁, B₁, C₁, A₂, B₂, C₂) := by
  let W : GL (Fin 3) EisensteinInt :=
    ⟨erratumCase4WM, erratumCase4WinvM, erratumCase4_mul_inv, erratumCase4_inv_mul⟩
  have hInv : EisensteinInt.IsOrbitInvariant (0, 3, 1, 0, 0, 1) :=
    isOrbitInvariant_mk_helper (q₁ := 0) (q₂ := 0) (q₃ := 1) (q₄ := 0) (r₁ := 0) (r₂ := 0)
      (x₁ := 0) (y₁ := 0) (z₁ := 1) (x₂ := 0) (y₂ := 0) (z₂ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hr₂ : EisensteinInt.IsSectorRep (3 : EisensteinInt) :=
    EisensteinInt.isSectorRep_intCast (n := (3 : ℤ)) (by omega)
  have hp₂ : EisensteinInt.IsCanonicalResidue (3 : EisensteinInt) 2 :=
    (EisensteinInt.isCanonicalResidue_intCast_iff (k := (3 : ℤ)) (by omega) 2).mpr
      ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨0, 3, 1, 0, 0, 1, 2, 1, 3, 1, 1, 1, 1, W, hInv, rfl, rfl, by decide, hr₂, hp₂,
    by decide, by decide, by decide, mul_one 1, rfl, rfl, ?_, ?_⟩
  · change (Matrix.modThreeMatrix erratumCase4WinvM * erratumCase4WM).det ≠ 1; decide
  · change Matrix.wedgeInvariants (Matrix.modThreeMatrix erratumCase4WinvM * erratumCase4WM) ≠
      (0, 3, 1, 0, 0, 1); decide

/-! ### Example 3.2 and non-degenerate non-real witnesses across all five cases -/

/-- The concrete representative matrix $X \in \mathrm{SL}_3(\mathbb{Z}[\omega])$ of Example 3.2. -/
@[expose,
  nolint defsWithUnderscore] def example32Matrix : SpecialLinearGroup (Fin 3) EisensteinInt :=
  ⟨Matrix.of
    ![![-11 - 3 * QuadraticAlgebra.omega, -3 - 3 * QuadraticAlgebra.omega,
        -3 * QuadraticAlgebra.omega],
      ![-24 - 33 * QuadraticAlgebra.omega, -2 - 12 * QuadraticAlgebra.omega,
        12 + 3 * QuadraticAlgebra.omega],
      ![-3 + 6 * QuadraticAlgebra.omega, -3, -2 - 3 * QuadraticAlgebra.omega]], by decide⟩

/-- Definitional formula for `Matrix.SpecialLinearGroup.example32Matrix`. -/
theorem example32Matrix_def :
    (example32Matrix : Matrix (Fin 3) (Fin 3) EisensteinInt) =
      Matrix.of
        ![![-11 - 3 * QuadraticAlgebra.omega, -3 - 3 * QuadraticAlgebra.omega,
            -3 * QuadraticAlgebra.omega],
          ![-24 - 33 * QuadraticAlgebra.omega, -2 - 12 * QuadraticAlgebra.omega,
            12 + 3 * QuadraticAlgebra.omega],
          ![-3 + 6 * QuadraticAlgebra.omega, -3, -2 - 3 * QuadraticAlgebra.omega]] := rfl

/-- `example32Matrix` belongs to $\Gamma(3)$. -/
theorem example32Matrix_mem_gammaThree : example32Matrix ∈ gammaThree := by
  rw [mem_gammaThree_iff_modThree]; intro i j; fin_cases i <;> fin_cases j <;> decide

/-- `orbitInvariants example32Matrix` equals `example32Invariants`. -/
theorem orbitInvariants_example32Matrix :
    orbitInvariants example32Matrix = example32Invariants := by
  rw [orbitInvariants_def, Matrix.wedgeInvariants_def, example32Matrix_def,
    example32Invariants_def]
  decide

/-- Actual mod-$3\mathfrak{o}$ upper-triangular unipotent factor $V = ((W^{-1})_3) =
u(0, 2\omega, 1 + 2\omega)$ for Example 3.2. -/
@[expose, nolint defsWithUnderscore] def example32V : SpecialLinearGroup (Fin 3) EisensteinInt :=
  mkUpperUnipotent 0 (2 * QuadraticAlgebra.omega) (1 + 2 * QuadraticAlgebra.omega)

/-- `example32V` belongs to `unipotentModThree`. -/
theorem example32V_mem_unipotentModThree : example32V ∈ unipotentModThree := by
  change mkUpperUnipotent 0 (2 * QuadraticAlgebra.omega) (1 + 2 * QuadraticAlgebra.omega) ∈
    unipotentModThree
  rw [mkUpperUnipotent_mem_unipotentModThree_iff]
  refine ⟨EisensteinInt.isModThreeRep_zero, ?_, ?_⟩ <;>
    rw [EisensteinInt.isModThreeRep_iff] <;> decide

/-- Diagonal torus factor $d = \mathrm{diag}(-1 - \omega, 1 + \omega, 1 + \omega) \in D(3)$. -/
@[expose, nolint defsWithUnderscore] def example32D : SpecialLinearGroup (Fin 3) EisensteinInt :=
  mkDiagonalThree (-1 - QuadraticAlgebra.omega) (1 + QuadraticAlgebra.omega)
    (1 + QuadraticAlgebra.omega) (by decide)

/-- `example32D` belongs to `diagonalThree`. -/
theorem example32D_mem_diagonalThree : example32D ∈ diagonalThree :=
  mkDiagonalThree_mem_diagonalThree _ _ _ _

/-- Factor $y_1 = \begin{pmatrix} 1 + 2\omega & \omega \\ 2 + 3\omega & \omega \end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore] def example32Y1 : SpecialLinearGroup (Fin 2) EisensteinInt :=
  mkSL2 (1 + 2 * QuadraticAlgebra.omega) QuadraticAlgebra.omega
    (2 + 3 * QuadraticAlgebra.omega) QuadraticAlgebra.omega (by decide)

/-- Factor $y_2 = \begin{pmatrix} 1 + \omega & -1 - \omega \\ 3 & -3 - \omega \end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore] def example32Y2 : SpecialLinearGroup (Fin 2) EisensteinInt :=
  mkSL2 (1 + QuadraticAlgebra.omega) (-1 - QuadraticAlgebra.omega)
    3 (-3 - QuadraticAlgebra.omega) (by decide)

/-- Factor $y_3 = \begin{pmatrix} 2 + 2\omega & 1 + 6\omega \\ 3 + 2\omega & 4 + 8\omega
\end{pmatrix}$. -/
@[expose, nolint defsWithUnderscore] def example32Y3 : SpecialLinearGroup (Fin 2) EisensteinInt :=
  mkSL2 (2 + 2 * QuadraticAlgebra.omega) (1 + 6 * QuadraticAlgebra.omega)
    (3 + 2 * QuadraticAlgebra.omega) (4 + 8 * QuadraticAlgebra.omega) (by decide)

/-- `example32Y2` belongs to `steinbergY` and `example32Y2 ≠ 1`. -/
theorem example32Y2_mem_steinbergY : example32Y2 ∈ steinbergY ∧ example32Y2 ≠ 1 := by
  rw [mem_steinbergY_and_ne_one_iff]
  refine ⟨EisensteinInt.isSectorRep_intCast (n := (3 : ℤ)) (by omega), ?_⟩
  exact (EisensteinInt.isCanonicalResidue_intCast_iff (k := (3 : ℤ)) (by omega)
    (1 + QuadraticAlgebra.omega)).mpr ⟨by decide, by decide, by decide, by decide⟩

/-- **Transversal-convention comparison on `example32Y3`.** Its $(1, 0)$ entry $3 + 2\omega$
satisfies `IsSectorRep`, whereas its $(0, 0)$ entry $2 + 2\omega$ represents its
$\mathfrak{o}/(3 + 2\omega)\mathfrak{o}$ coset in the fundamental parallelogram rather than via the
Hermite Normal Form transversal `IsCanonicalResidue`. -/
theorem example32Y3_not_isCanonicalResidue :
    EisensteinInt.IsSectorRep ((example32Y3 : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0) ∧
      ¬ EisensteinInt.IsCanonicalResidue
          ((example32Y3 : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0)
          ((example32Y3 : Matrix (Fin 2) (Fin 2) EisensteinInt) 0 0) := by
  have h10 : (example32Y3 : Matrix (Fin 2) (Fin 2) EisensteinInt) 1 0 =
      3 + 2 * QuadraticAlgebra.omega := rfl
  have h00 : (example32Y3 : Matrix (Fin 2) (Fin 2) EisensteinInt) 0 0 =
      2 + 2 * QuadraticAlgebra.omega := rfl
  rw [h10, h00, EisensteinInt.isSectorRep_iff, EisensteinInt.isCanonicalResidue_iff,
    EisensteinInt.hnfImStep_def]
  exact ⟨by decide, by decide⟩

/-- Exact matrix factorization `example32Matrix = example32V * example32D * phiOne example32Y3 *
phiTwo example32Y2 * phiOne example32Y1`. -/
theorem example32Matrix_eq_factorization :
    example32Matrix =
      example32V * example32D * phiOne example32Y3 * phiTwo example32Y2 * phiOne example32Y1 := by
  apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> decide

/-- The source's printed $(1, 2)$ entry $2 + \omega$ in $V$ produces a strictly different matrix
product from `example32Matrix`. -/
theorem erratum_example32_printed_V_ne :
    example32Matrix ≠
      mkUpperUnipotent 0 (2 * QuadraticAlgebra.omega) (2 + QuadraticAlgebra.omega) *
        example32D * phiOne example32Y3 * phiTwo example32Y2 * phiOne example32Y1 := by
  intro h
  have h12 := congrArg (fun M : SpecialLinearGroup (Fin 3) EisensteinInt ↦
    (M : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 2) h
  exact (by decide :
    (example32Matrix : Matrix (Fin 3) (Fin 3) EisensteinInt) 1 2 ≠
      ((mkUpperUnipotent 0 (2 * QuadraticAlgebra.omega) (2 + QuadraticAlgebra.omega) *
        example32D * phiOne example32Y3 * phiTwo example32Y2 * phiOne example32Y1 :
        SpecialLinearGroup (Fin 3) EisensteinInt) :
        Matrix (Fin 3) (Fin 3) EisensteinInt) 1 2) h12

/-- The $(1, 0)$ entry $2 + 3\omega$ of `example32Y1` lies outside `IsSectorRep`. -/
theorem not_isSectorRep_two_add_three_omega :
    ¬ EisensteinInt.IsSectorRep (2 + 3 * QuadraticAlgebra.omega) := by
  rw [EisensteinInt.isSectorRep_iff]; decide

/-- Its unit-orbit canonical sector representative $3 + \omega$ satisfies `IsSectorRep`. -/
theorem isSectorRep_three_add_omega :
    EisensteinInt.IsSectorRep (3 + QuadraticAlgebra.omega) := by
  rw [EisensteinInt.isSectorRep_iff]; decide

/-- `example32Matrix` shares the exact same left $\Gamma_\infty(3)$-orbit as
`orbitRepresentative ⟨example32Invariants, ...⟩`. -/
theorem gammaInftyLeftCoset_example32Matrix_eq_orbitRepresentative :
    gammaInftyLeftCoset example32Matrix =
      gammaInftyLeftCoset
        (orbitRepresentative ⟨example32Invariants, isOrbitInvariant_example32Invariants⟩ :
          SpecialLinearGroup (Fin 3) EisensteinInt) := by
  rw [gammaInftyLeftCoset_eq_iff_orbitInvariants_eq example32Matrix_mem_gammaThree
      (orbitRepresentative ⟨example32Invariants, isOrbitInvariant_example32Invariants⟩).2,
    orbitInvariants_example32Matrix, orbitInvariants_orbitRepresentative]

/-- **End-to-end joint non-real witness for `orbit_representative_case_one` and
`existsUnique_case_one_params`.** On `example32Invariants`, all 20 hypotheses of
`orbit_representative_case_one` are jointly satisfied by a unique non-real parameter tuple
whose resulting representative lies in `gammaThree`, `leftCellDeltaOneOne`, and the
$\Gamma_\infty(3)$-orbit of `example32Matrix`. -/
theorem exists_nonreal_joint_witness_case_one_params :
    let A₁ := example32Invariants.1
    let B₁ := example32Invariants.2.1
    let C₁ := example32Invariants.2.2.1
    let A₂ := example32Invariants.2.2.2.1
    let B₂ := example32Invariants.2.2.2.2.1
    let C₂ := example32Invariants.2.2.2.2.2
    A₁.im ≠ 0 ∧ A₂.im ≠ 0 ∧
      ∃! P : (EisensteinInt × EisensteinIntˣ × EisensteinIntˣ × EisensteinIntˣ) ×
          (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt) ×
          (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt) ×
          (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt),
        let (g, α, β, γ) := P.1
        let (p₁, q₁, r₁, s₁) := P.2.1
        let (p₂, q₂, r₂, s₂) := P.2.2.1
        let (p₃, q₃, r₃, s₃) := P.2.2.2
        Associated g (EisensteinInt.gcdTwo A₁ B₁) ∧
          EisensteinInt.IsSectorRep r₁ ∧ EisensteinInt.IsSectorRep r₂ ∧
          EisensteinInt.IsSectorRep r₃ ∧
          EisensteinInt.IsCanonicalResidue r₁ p₁ ∧
          EisensteinInt.IsCanonicalResidue r₂ p₂ ∧
          EisensteinInt.IsCanonicalResidue r₃ p₃ ∧
          A₁ = g * r₁ ∧ g * s₁ = B₁ ∧ p₁ * s₁ - q₁ * r₁ = 1 ∧
          g = (α : EisensteinInt) * r₂ ∧ s₂ = (↑α⁻¹ : EisensteinInt) * C₁ ∧
          p₂ * s₂ - q₂ * r₂ = 1 ∧
          A₂ = g * (β : EisensteinInt) * r₃ ∧
          s₃ = (γ : EisensteinInt) * (p₁ * C₂ - q₁ * B₂) ∧
          p₃ * s₃ - q₃ * r₃ = 1 ∧ α * β * γ = 1 ∧
          (∀ (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1) (hpq₂ : p₂ * s₂ - q₂ * r₂ = 1)
             (hpq₃ : p₃ * s₃ - q₃ * r₃ = 1) (hαβγ : α * β * γ = 1),
            let d := mkDiagUnits α β γ hαβγ
            let y₁ := mkSL2 p₁ q₁ r₁ s₁ hpq₁
            let y₂ := mkSL2 p₂ q₂ r₂ s₂ hpq₂
            let y₃ := mkSL2 p₃ q₃ r₃ s₃ hpq₃
            y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₃ ∈ steinbergY ∧
              y₁ ≠ 1 ∧ y₂ ≠ 1 ∧ y₃ ≠ 1 ∧ d ∈ diagonalThree ∧
              (∃ V : SpecialLinearGroup (Fin 3) EisensteinInt,
                (V : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.modThreeMatrix
                  (((mkOrbitWord d y₁ y₂ y₃)⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) :
                    Matrix (Fin 3) (Fin 3) EisensteinInt) ∧
                V ∈ unipotentModThree ∧ V * mkOrbitWord d y₁ y₂ y₃ ∈ gammaThree ∧
                orbitInvariants (V * mkOrbitWord d y₁ y₂ y₃) = (A₁, B₁, C₁, A₂, B₂, C₂) ∧
                V * mkOrbitWord d y₁ y₂ y₃ = 1 * V * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ ∧
                V * mkOrbitWord d y₁ y₂ y₃ ∈ leftCellDeltaOneOne y₁ y₂ y₃ d V)) := by
  have hA₁_ne : example32Invariants.1 ≠ 0 := by decide
  have hA₂_ne : example32Invariants.2.2.2.1 ≠ 0 := by decide
  obtain ⟨P₀, hP₀, huniq⟩ := existsUnique_case_one_params
    isOrbitInvariant_example32Invariants hA₁_ne hA₂_ne
  refine ⟨by decide, by decide, P₀, ?_, ?_⟩
  · rcases hP₀ with ⟨hg_assoc, hr₁, hr₂, hr₃, hp₁, hp₂, hp₃, hA₁, hB₁, hpq₁, hg, hs₂, hpq₂,
      hA₂, hs₃, hpq₃, hαβγ⟩
    refine ⟨hg_assoc, hr₁, hr₂, hr₃, hp₁, hp₂, hp₃, hA₁, hB₁, hpq₁, hg, hs₂, hpq₂,
      hA₂, hs₃, hpq₃, hαβγ, fun hpq₁' hpq₂' hpq₃' hαβγ' ↦ ?_⟩
    obtain ⟨_, _, hy₁, hy₂, hy₃, hy₁_ne, hy₂_ne, hy₃_ne, hd, hspec⟩ :=
      orbit_representative_case_one isOrbitInvariant_example32Invariants hA₁_ne hA₂_ne
        hr₁.isUnitOrbitRep hr₂.isUnitOrbitRep hr₃.isUnitOrbitRep hp₁ hp₂ hp₃
        hA₁ hB₁ hpq₁' hg hs₂ hpq₂' hA₂ hs₃ hpq₃' hαβγ'
    exact ⟨hy₁, hy₂, hy₃, hy₁_ne, hy₂_ne, hy₃_ne, hd, hspec⟩
  · rintro P ⟨hg_assoc, hr₁, hr₂, hr₃, hp₁, hp₂, hp₃, hA₁, hB₁, hpq₁, hg, hs₂, hpq₂,
      hA₂, hs₃, hpq₃, hαβγ, _⟩
    exact huniq P ⟨hg_assoc, hr₁, hr₂, hr₃, hp₁, hp₂, hp₃, hA₁, hB₁, hpq₁, hg, hs₂, hpq₂,
      hA₂, hs₃, hpq₃, hαβγ⟩

/-- **Non-degenerate non-real witness for the first invariant locus ($A_1 \ne 0$, $A_2 \ne 0$).** -/
theorem exists_nonreal_witness_case_one :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt,
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧ A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₁.im ≠ 0 :=
  ⟨example32Invariants.1, example32Invariants.2.1, example32Invariants.2.2.1,
    example32Invariants.2.2.2.1, example32Invariants.2.2.2.2.1, example32Invariants.2.2.2.2.2,
    isOrbitInvariant_example32Invariants, by decide, by decide, by decide⟩

/-- **Non-degenerate non-real witness for the second invariant locus
($A_1 \ne 0$, $A_2 = 0$).** -/
theorem exists_nonreal_witness_case_two :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt,
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧ A₁ ≠ 0 ∧ A₂ = 0 ∧ A₁.im ≠ 0 :=
  ⟨9 * QuadraticAlgebra.omega, 3, 1 + 3 * QuadraticAlgebra.omega, 0, 3 * QuadraticAlgebra.omega, 1,
    isOrbitInvariant_mk_helper (q₁ := 3 * QuadraticAlgebra.omega) (q₂ := 0) (q₃ := 1)
      (q₄ := QuadraticAlgebra.omega) (r₁ := QuadraticAlgebra.omega) (r₂ := 0) (x₁ := 0)
      (y₁ := -QuadraticAlgebra.omega) (z₁ := 1) (x₂ := 0) (y₂ := 0) (z₂ := 1)
      (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by decide) (by ring) (by decide),
    by decide, rfl, by decide⟩

/-- **Non-degenerate non-real witness for the third invariant locus
($A_1 = 0$, $B_1 \ne 0$, $A_2 \ne 0$).** -/
theorem exists_nonreal_witness_case_three :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt,
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        A₁ = 0 ∧ B₁ ≠ 0 ∧ A₂ ≠ 0 ∧ B₁.im ≠ 0 :=
  ⟨0, 3 * QuadraticAlgebra.omega, 1 + 3 * QuadraticAlgebra.omega,
    9 * QuadraticAlgebra.omega, 3 * (1 + 3 * QuadraticAlgebra.omega), 1,
    isOrbitInvariant_mk_helper (q₁ := 0) (q₂ := 3 * QuadraticAlgebra.omega)
      (q₃ := QuadraticAlgebra.omega) (q₄ := 1 + 3 * QuadraticAlgebra.omega)
      (r₁ := QuadraticAlgebra.omega) (r₂ := 0) (x₁ := 0) (y₁ := -1) (z₁ := 1)
      (x₂ := 0) (y₂ := 0) (z₂ := 1)
      (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by decide) (by ring) (by decide),
    rfl, by decide, by decide, by decide⟩

/-- **Non-degenerate non-real witness for the fourth invariant locus
($A_1 = 0$, $A_2 = 0$, $B_1 \ne 0$).** -/
theorem exists_nonreal_witness_case_four :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt,
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        A₁ = 0 ∧ A₂ = 0 ∧ B₁ ≠ 0 ∧ B₁.im ≠ 0 ∧ C₁.im ≠ 0 :=
  ⟨0, 3 * QuadraticAlgebra.omega, 1 + 3 * QuadraticAlgebra.omega, 0, 0, 1,
    isOrbitInvariant_mk_helper (q₁ := 0) (q₂ := 0) (q₃ := QuadraticAlgebra.omega) (q₄ := 0)
      (r₁ := QuadraticAlgebra.omega) (r₂ := 0) (x₁ := 0) (y₁ := -1) (z₁ := 1) (x₂ := 0) (y₂ := 0)
      (z₂ := 1) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by decide) (by ring)
      (by ring), rfl, rfl, by decide, by decide, by decide⟩

/-- **Non-degenerate non-real witness for the fifth invariant locus
($A_1 = B_1 = A_2 = 0$).** -/
theorem exists_nonreal_witness_case_five :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt,
      EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        A₁ = 0 ∧ B₁ = 0 ∧ A₂ = 0 ∧ B₂.im ≠ 0 ∧ C₂.im ≠ 0 :=
  ⟨0, 0, 1, 0, 3 * QuadraticAlgebra.omega, 1 + 3 * QuadraticAlgebra.omega,
    isOrbitInvariant_mk_helper (q₁ := 0) (q₂ := 0) (q₃ := 0) (q₄ := QuadraticAlgebra.omega)
      (r₁ := 0) (r₂ := QuadraticAlgebra.omega) (x₁ := 0) (y₁ := 0) (z₁ := 1) (x₂ := 0) (y₂ := -1)
      (z₂ := 1) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by decide)
      (by ring), rfl, rfl, rfl, by decide, by decide⟩

end Matrix.SpecialLinearGroup

end Papers.arxiv_2306_12615

end
