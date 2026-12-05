module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_16546.Defs

/-!
# Circle Condition Necessity for the Second Assembly Mode

This module formalizes the closed-form formulas, third-axis reversal geometry, and parameter-circle
existence necessity (`b^2 + c^2 - 4(q₁^2 + q₂^2) = 0`) from Section 4.2 of Johannes Siegele and
Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.secondModeTau`, `Papers.arxiv_2307_16546.secondModeS`,
  `Papers.arxiv_2307_16546.secondModeDisc`, `Papers.arxiv_2307_16546.secondMode3Quad`
* `Papers.arxiv_2307_16546.secondClosureCondition_reverses_third_axis`,
  `Papers.arxiv_2307_16546.secondClosure_unit_primal_necessity`,
  `Papers.arxiv_2307_16546.secondClosure_forces_circle_condition`,
  `Papers.arxiv_2307_16546.secondClosure_existence_necessity_generic`

## Source correspondence

* `4rc.tex` (`arXiv:2307.16546v1`), Section 4.2, lines 434–479.
-/

public section

namespace Papers.arxiv_2307_16546

open Quaternion TrivSqZeroExt DualNumber

/-! ### 1. Closed-form formulas for the second assembly mode -/

/-- Cylindrical rotation parameter `(v₃ - v₄) / (v₃ * v₄ + 1)` in the second assembly mode. -/
noncomputable def secondModeTau (v₃ v₄ : ℝ) : ℝ :=
  (v₃ - v₄) / (v₃ * v₄ + 1)

/-- Explicit definition of `secondModeTau`. -/
theorem secondModeTau_def (v₃ v₄ : ℝ) :
    secondModeTau v₃ v₄ = (v₃ - v₄) / (v₃ * v₄ + 1) := by
  simp only [secondModeTau]

/-- Cylindrical translation parameter
`(z * (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) + 2 * b * v₁ - 2 * c) / (2 * (v₁ ^ 2 + 1))`
in the second assembly mode. -/
noncomputable def secondModeS (b c z v₁ : ℝ) : ℝ :=
  (z * (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) + 2 * b * v₁ - 2 * c) / (2 * (v₁ ^ 2 + 1))

/-- Explicit definition of `secondModeS`. -/
theorem secondModeS_def (b c z v₁ : ℝ) :
    secondModeS b c z v₁ =
      (z * (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) + 2 * b * v₁ - 2 * c) / (2 * (v₁ ^ 2 + 1)) := by
  simp only [secondModeS]

/-- Reduced discriminant `-3 * b ^ 2 + 8 * b * z₃ + c ^ 2 - 4 * z₃ ^ 2` for the first two
operation modes in the second assembly mode. -/
def secondModeDisc (b c z₃ : ℝ) : ℝ :=
  -3 * b ^ 2 + 8 * b * z₃ + c ^ 2 - 4 * z₃ ^ 2

/-- Explicit definition of `secondModeDisc`. -/
theorem secondModeDisc_def (b c z₃ : ℝ) :
    secondModeDisc b c z₃ = -3 * b ^ 2 + 8 * b * z₃ + c ^ 2 - 4 * z₃ ^ 2 := by
  simp only [secondModeDisc]

/-- Biquadratic closure polynomial in `(v₁, v₃)` governing the third operation mode of the
second assembly mode. -/
def secondMode3Quad (b c z₃ v₁ v₃ : ℝ) : ℝ :=
  -v₁ ^ 2 * v₃ ^ 2 * z₃ + c * v₁ ^ 2 * v₃ + c * v₁ * v₃ ^ 2 + b * v₁ ^ 2 + b * v₃ ^ 2 -
    v₁ ^ 2 * z₃ - v₃ ^ 2 * z₃ + c * v₁ + c * v₃ + 2 * b - z₃

/-- Explicit definition of `secondMode3Quad`. -/
theorem secondMode3Quad_def (b c z₃ v₁ v₃ : ℝ) :
    secondMode3Quad b c z₃ v₁ v₃ =
      -v₁ ^ 2 * v₃ ^ 2 * z₃ + c * v₁ ^ 2 * v₃ + c * v₁ * v₃ ^ 2 + b * v₁ ^ 2 + b * v₃ ^ 2 -
        v₁ ^ 2 * z₃ - v₃ ^ 2 * z₃ + c * v₁ + c * v₃ + 2 * b - z₃ := by
  simp only [secondMode3Quad]

/-! ### 2. Geometric meaning of the second closure condition -/

/-- Any dual quaternion `C` with nonzero primal norm satisfying `SecondClosureCondition` reverses
the third Euclidean coordinate of every point and maps the third coordinate axis onto itself in
the opposite direction. -/
theorem secondClosureCondition_reverses_third_axis (b c q₁ q₂ : ℝ) (C : ℍ[ℝ[ε]])
    (hC : SecondClosureCondition b c q₁ q₂ C)
    (hp : normSq (Quaternion.dualNumberEquiv C).fst ≠ 0) :
    (∀ x : EuclideanSpace ℝ (Fin 3), (studyActAffine C x) 2 = -x 2) ∧
      (∀ z₀ : ℝ, studyActAffine C !₂[0, 0, z₀] = !₂[0, 0, -z₀]) := by
  rw [secondClosureCondition_iff] at hC
  rcases hC with ⟨hpre, _, hpk, hdre, hdi, hdj, hdk⟩
  set p := (Quaternion.dualNumberEquiv C).fst
  set d := (Quaternion.dualNumberEquiv C).snd
  have hnorm : normSq p = p.imI ^ 2 + p.imJ ^ 2 := by
    rw [normSq_def', hpre, hpk]; ring
  have hpi2 : p.imI ^ 2 + p.imJ ^ 2 ≠ 0 := by rwa [← hnorm]
  constructor
  · intro x
    rw [studyActAffine_def]
    change ((normSq p)⁻¹ • (rotateVec p x + (p * star d - d * star p).vecPart)) 2 = -x 2
    rw [hnorm]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, rotateVec_def, vecPart_def,
      ofVec_def, mkVec_def]
    simp [hpre, hpk, hdre, hdi, hdj, hdk]
    field_simp [hpi2]
    ring
  · intro z₀
    ext i
    rw [studyActAffine_def]
    change ((normSq p)⁻¹ •
      (rotateVec p !₂[0, 0, z₀] + (p * star d - d * star p).vecPart)) i = !₂[0, 0, -z₀] i
    rw [hnorm]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, rotateVec_def, vecPart_def]
    fin_cases i <;>
      simp [ofVec_def, mkVec_def, hpre, hpk, hdre, hdi, hdj, hdk]
    field_simp [hpi2]
    ring

/-! ### 3. Necessity of the parameter circle condition `b^2 + c^2 - 4(q₁^2 + q₂^2) = 0` -/

private lemma primal_chainEval_unit (q₁ q₂ v₁ v₂ v₃ v₄ τ s u₁ u₂ u₃ : ℝ)
    (P₁ P₂ P₃ : Polynomial ℍ[ℝ[ε]])
    (hu : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1)
    (hP₁ : (Quaternion.dualNumberEquiv (evalPoly P₁ v₁)).fst = ⟨v₁, -u₁, -u₂, -u₃⟩)
    (hP₂ : (Quaternion.dualNumberEquiv (evalPoly P₂ v₂)).fst = ⟨v₂, u₁, u₂, u₃⟩)
    (hP₃ : (Quaternion.dualNumberEquiv (evalPoly P₃ v₃)).fst = ⟨v₃, 0, 0, 1⟩) :
    let R₀ := τ * (v₃ * v₄ + 1) - (v₃ - v₄)
    let Rk := -(v₃ * v₄ + 1) - τ * (v₃ - v₄)
    (Quaternion.dualNumberEquiv
      (chainEval P₁ P₂ P₃ (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)).fst =
      ⟨(v₁ * v₂ + 1) * R₀ - (v₁ - v₂) * u₃ * Rk,
       (v₁ - v₂) * (u₁ * R₀ + u₂ * Rk),
       (v₁ - v₂) * (u₂ * R₀ - u₁ * Rk),
       (v₁ * v₂ + 1) * Rk + (v₁ - v₂) * u₃ * R₀⟩ := by
  simp only [chainEval_def, couplerEval_def, map_mul, TrivSqZeroExt.fst_mul, hP₁, hP₂,
    hP₃, evalPoly_P4Poly, cJointElem_eq_dqMk, fst_dualNumberEquiv_dqMk]
  apply QuaternionAlgebra.ext <;> simp
  · linear_combination (τ * v₃ * v₄ - v₃ + v₄ + τ) * hu
  · ring
  · ring
  · linear_combination (-v₃ * v₄ - τ * v₃ + τ * v₄ - 1) * hu

/-- Unified necessity theorem for any revolute factors `(P₁, P₂, P₃)` with opposite unit primal
direction `(u₁, u₂, u₃)` on `(P₁, P₂)` and vertical primal direction `(0, 0, 1)` on `P₃`:
`SecondClosureCondition` forces `v₁ * v₂ + 1 = 0`, `v₁ ≠ 0`, `v₂ = -1 / v₁`, and `u₃ = 0`. -/
theorem secondClosure_unit_primal_necessity (b c q₁ q₂ v₁ v₂ v₃ v₄ τ s u₁ u₂ u₃ : ℝ)
    (P₁ P₂ P₃ : Polynomial ℍ[ℝ[ε]])
    (hu : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1)
    (hP₁ : (Quaternion.dualNumberEquiv (evalPoly P₁ v₁)).fst = ⟨v₁, -u₁, -u₂, -u₃⟩)
    (hP₂ : (Quaternion.dualNumberEquiv (evalPoly P₂ v₂)).fst = ⟨v₂, u₁, u₂, u₃⟩)
    (hP₃ : (Quaternion.dualNumberEquiv (evalPoly P₃ v₃)).fst = ⟨v₃, 0, 0, 1⟩)
    (hC : SecondClosureCondition b c q₁ q₂
      (chainEval P₁ P₂ P₃ (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)) :
    v₁ * v₂ + 1 = 0 ∧ v₁ ≠ 0 ∧ v₂ = -1 / v₁ ∧ u₃ = 0 := by
  rw [secondClosureCondition_iff] at hC
  have hp := primal_chainEval_unit q₁ q₂ v₁ v₂ v₃ v₄ τ s u₁ u₂ u₃ P₁ P₂ P₃ hu hP₁ hP₂ hP₃
  dsimp only at hp
  rw [hp] at hC
  rcases hC with ⟨hre, _, himK, _⟩
  simp only at hre himK
  set R₀ := τ * (v₃ * v₄ + 1) - (v₃ - v₄)
  set Rk := -(v₃ * v₄ + 1) - τ * (v₃ - v₄)
  have hR_pos : 0 < R₀ ^ 2 + Rk ^ 2 := by
    have hR_eq : R₀ ^ 2 + Rk ^ 2 = (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) * (τ ^ 2 + 1) := by
      simp only [R₀, Rk]; ring
    rw [hR_eq]
    positivity
  have hA0 : v₁ * v₂ + 1 = 0 := by
    have hcomb : (v₁ * v₂ + 1) * (R₀ ^ 2 + Rk ^ 2) = 0 := by
      linear_combination R₀ * hre + Rk * himK
    exact (mul_eq_zero.mp hcomb).resolve_right (ne_of_gt hR_pos)
  have hv₁ : v₁ ≠ 0 := by
    intro hv0
    rw [hv0, zero_mul, zero_add] at hA0
    exact one_ne_zero hA0
  have hv₂ : v₂ = -1 / v₁ := by
    field_simp [hv₁]
    linarith
  have hAu3 : (v₁ - v₂) * u₃ = 0 := by
    have hcomb : ((v₁ - v₂) * u₃) * (R₀ ^ 2 + Rk ^ 2) = 0 := by
      linear_combination -Rk * hre + R₀ * himK
    exact (mul_eq_zero.mp hcomb).resolve_right (ne_of_gt hR_pos)
  have hdiff_v : v₁ - v₂ ≠ 0 := by
    intro hsub
    have hv_eq : v₂ = v₁ := by linarith
    rw [hv_eq] at hA0
    nlinarith
  exact ⟨hA0, hv₁, hv₂, (mul_eq_zero.mp hAu3).resolve_left hdiff_v⟩

private lemma mul_X_sub_C_right_cancel {A : Type*} [Ring A] {P₁ P₂ : Polynomial A} (a : A)
    (h : P₁ * (Polynomial.X - Polynomial.C a) = P₂ * (Polynomial.X - Polynomial.C a)) :
    P₁ = P₂ := by
  suffices h0 : ∀ D : Polynomial A, D * (Polynomial.X - Polynomial.C a) = 0 → D = 0 by
    exact sub_eq_zero.mp (h0 (P₁ - P₂) (by rw [sub_mul, h, sub_self]))
  intro D hD
  by_contra hne
  have hlc : D.coeff D.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hgt : D.coeff (D.natDegree + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self D.natDegree)
  have hc := congrArg (fun f : Polynomial A ↦ f.coeff (D.natDegree + 1)) hD
  simp only [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
    hgt, zero_mul, sub_zero, Polynomial.coeff_zero] at hc
  exact hlc hc

private lemma primalPoly_pow (P : Polynomial ℍ[ℝ[ε]]) (n : ℕ) :
    primalPoly (P ^ n) = primalPoly P ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, primalPoly_mul, ih]

private lemma fst_dualNumberEquiv_evalPoly (P : Polynomial ℍ[ℝ[ε]]) (t : ℝ) :
    (Quaternion.dualNumberEquiv (evalPoly P t)).fst =
      (primalPoly P).eval₂ (RingHom.id ℍ[ℝ]) (algebraMap ℝ ℍ[ℝ] t) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB =>
      rw [evalPoly_add, map_add, TrivSqZeroExt.fst_add, primalPoly_add, Polynomial.eval₂_add,
        hA, hB]
  | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, evalPoly_mul, evalPoly_C, evalPoly_pow,
        evalPoly_X, map_mul, TrivSqZeroExt.fst_mul, map_pow, TrivSqZeroExt.fst_pow,
        fst_dualNumberEquiv_algebraMap_real, primalPoly_mul, primalPoly_C, primalPoly_pow,
        primalPoly_X, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_monomial,
        RingHom.id_apply]
      rfl

private lemma dqMk_mul (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ) :
    dqMk a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ * dqMk c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ =
      dqMk (a₀ * c₀ - a₁ * c₁ - a₂ * c₂ - a₃ * c₃) (a₀ * c₁ + a₁ * c₀ + a₂ * c₃ - a₃ * c₂)
        (a₀ * c₂ - a₁ * c₃ + a₂ * c₀ + a₃ * c₁) (a₀ * c₃ + a₁ * c₂ - a₂ * c₁ + a₃ * c₀)
        ((a₀ * d₀ - a₁ * d₁ - a₂ * d₂ - a₃ * d₃) + (b₀ * c₀ - b₁ * c₁ - b₂ * c₂ - b₃ * c₃))
        ((a₀ * d₁ + a₁ * d₀ + a₂ * d₃ - a₃ * d₂) + (b₀ * c₁ + b₁ * c₀ + b₂ * c₃ - b₃ * c₂))
        ((a₀ * d₂ - a₁ * d₃ + a₂ * d₀ + a₃ * d₁) + (b₀ * c₂ - b₁ * c₃ + b₂ * c₀ + b₃ * c₁))
        ((a₀ * d₃ + a₁ * d₂ - a₂ * d₁ + a₃ * d₀) + (b₀ * c₃ + b₁ * c₂ - b₂ * c₁ + b₃ * c₀)) := by
  apply dq_ext <;> apply QuaternionAlgebra.ext <;> simp <;> ring

private lemma X_add_C_mul_X_add_C {A : Type*} [Ring A] (a₁ a₂ : A) :
    (Polynomial.X + Polynomial.C a₁) * (Polynomial.X + Polynomial.C a₂) =
      (Polynomial.X ^ 2 + 1) + Polynomial.C (a₁ * a₂ - 1) +
        Polynomial.C (a₁ + a₂) * Polynomial.X := by
  rw [add_mul, mul_add, mul_add, ← sq Polynomial.X, Polynomial.X_mul_C,
    ← Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_1, Polynomial.C_add, add_mul]
  abel

private lemma generic_circle_unit {b c q₁ q₂ : ℝ} (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    let den := b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2
    den ≠ 0 ∧
      (4 * (b * q₁ - c * q₂) / den) ^ 2 + (4 * (b * q₂ + c * q₁) / den) ^ 2 +
        (-(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / den) ^ 2 = 1 := by
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := by
    rcases hq with h | h <;> positivity
  have hden_ne : b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2 ≠ 0 := by
    linarith [sq_nonneg b, sq_nonneg c]
  refine ⟨hden_ne, ?_⟩
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hden_ne)]
  ring

/-- For any splitting `P₁ * P₂ = TPoly b c q₁ q₂` with `(q₁, q₂) ≠ (0, 0)` where `primalPoly P₂`
has the normalized circle-axis direction, satisfying `SecondClosureCondition` forces both
`v₁ * v₂ + 1 = 0` and `b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0`. -/
theorem secondClosure_forces_circle_condition
    (b c q₁ q₂ v₁ v₂ v₃ v₄ τ s : ℝ)
    (P₁ P₂ : Polynomial ℍ[ℝ[ε]])
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hP₁₂ : P₁ * P₂ = TPoly b c q₁ q₂)
    (hP₂ : primalPoly P₂ = Polynomial.X + Polynomial.C
      ⟨0,
        4 * (b * q₁ - c * q₂) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2),
        4 * (b * q₂ + c * q₁) / (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2),
        -(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) /
          (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)⟩)
    (hC : SecondClosureCondition b c q₁ q₂
      (chainEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)) :
    v₁ * v₂ + 1 = 0 ∧ b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0 := by
  rcases generic_circle_unit (b := b) (c := c) hq with ⟨hden_ne, hu⟩
  set den := b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2
  set u₁ := 4 * (b * q₁ - c * q₂) / den
  set u₂ := 4 * (b * q₂ + c * q₁) / den
  set u₃ := -(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / den
  set u : ℍ[ℝ] := ⟨0, u₁, u₂, u₃⟩
  have hu_sq : u ^ 2 = -1 := by
    rw [sq]; dsimp only [u]; apply QuaternionAlgebra.ext <;> simp
    · linear_combination -hu
    all_goals ring
  have hP₁ : primalPoly P₁ = Polynomial.X - Polynomial.C u := by
    have hp := congrArg primalPoly hP₁₂
    rw [primalPoly_mul, hP₂, primalPoly_TPoly] at hp
    have hfac : (Polynomial.X - Polynomial.C u) * (Polynomial.X + Polynomial.C u) =
        Polynomial.X ^ 2 + 1 := by
      rw [sub_mul, mul_add, mul_add, ← sq Polynomial.X, Polynomial.X_mul_C,
        ← Polynomial.C_mul, ← sq u, hu_sq, Polynomial.C_neg, Polynomial.C_1]
      abel
    exact mul_X_sub_C_right_cancel (-u) <| by
      simpa only [Polynomial.C_neg, sub_neg_eq_add] using hp.trans hfac.symm
  have hP₁_eval : (Quaternion.dualNumberEquiv (evalPoly P₁ v₁)).fst = ⟨v₁, -u₁, -u₂, -u₃⟩ := by
    rw [fst_dualNumberEquiv_evalPoly, hP₁, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, RingHom.id_apply, QuaternionAlgebra.algebraMap_eq]
    dsimp only [u]; apply QuaternionAlgebra.ext <;> simp
  have hP₂_eval : (Quaternion.dualNumberEquiv (evalPoly P₂ v₂)).fst = ⟨v₂, u₁, u₂, u₃⟩ := by
    rw [fst_dualNumberEquiv_evalPoly, hP₂, Polynomial.eval₂_add, Polynomial.eval₂_X,
      Polynomial.eval₂_C, RingHom.id_apply, QuaternionAlgebra.algebraMap_eq]
    dsimp only [u]; apply QuaternionAlgebra.ext <;> simp
  have hP₃_eval :
      (Quaternion.dualNumberEquiv (evalPoly (P3Poly b c q₁ q₂) v₃)).fst = ⟨v₃, 0, 0, 1⟩ := by
    rw [evalPoly_P3Poly, fst_dualNumberEquiv_dqMk]
  rcases secondClosure_unit_primal_necessity b c q₁ q₂ v₁ v₂ v₃ v₄ τ s u₁ u₂ u₃
    P₁ P₂ (P3Poly b c q₁ q₂) hu hP₁_eval hP₂_eval hP₃_eval hC with ⟨hA0, _, _, hu3⟩
  refine ⟨hA0, ?_⟩
  simp only [u₃, div_eq_zero_iff, neg_eq_zero] at hu3
  exact hu3.resolve_right hden_ne

/-- Existence necessity for the second assembly mode: when
`b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0` and `(q₁, q₂) ≠ (0, 0)`, the generic 4RC
mechanism with `z₃ = z3Generic b c q₁ q₂ z₁ z₂` admits no real solution to
`SecondClosureCondition`. -/
theorem secondClosure_existence_necessity_generic
    (b c q₁ q₂ z₁ z₂ v₁ v₂ v₃ v₄ τ s : ℝ)
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hdiff : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) :
    ¬ SecondClosureCondition b c q₁ q₂
      (chainEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
        (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s) := by
  intro hC
  rcases generic_circle_unit (b := b) (c := c) hq with ⟨hden_ne, hu⟩
  set den := b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2
  set u₁ := 4 * (b * q₁ - c * q₂) / den
  set u₂ := 4 * (b * q₂ + c * q₁) / den
  set u₃ := -(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / den
  have hP₁ : (Quaternion.dualNumberEquiv (evalPoly (P1GenericPoly b c q₁ q₂ z₁ z₂) v₁)).fst =
      ⟨v₁, -u₁, -u₂, -u₃⟩ := by
    rw [evalPoly_P1GenericPoly, fst_dualNumberEquiv_dqMk]
    apply QuaternionAlgebra.ext <;> simp only [u₁, u₂, u₃, den]
    ring
  have hP₂ : (Quaternion.dualNumberEquiv
      (evalPoly (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂)) v₂)).fst =
      ⟨v₂, u₁, u₂, u₃⟩ := by
    rw [evalPoly_P2GenericPoly, fst_dualNumberEquiv_dqMk]
  have hP₃ :
      (Quaternion.dualNumberEquiv (evalPoly (P3Poly b c q₁ q₂) v₃)).fst = ⟨v₃, 0, 0, 1⟩ := by
    rw [evalPoly_P3Poly, fst_dualNumberEquiv_dqMk]
  rcases secondClosure_unit_primal_necessity b c q₁ q₂ v₁ v₂ v₃ v₄ τ s u₁ u₂ u₃
    _ _ (P3Poly b c q₁ q₂) hu hP₁ hP₂ hP₃ hC with ⟨_, _, _, hu3⟩
  simp only [u₃, div_eq_zero_iff, neg_eq_zero] at hu3
  exact hdiff (hu3.resolve_right hden_ne)

end Papers.arxiv_2307_16546
