module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl Leake, "The Theory of Functional
   Connections on Vector Spaces", arXiv:2302.10223 (2023-02-20),
   https://arxiv.org/abs/2302.10223. Original paper copyright (c) 2023 Carl Leake, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2302_10223.Examples.StringComplex

/-!
# Univariate Lowercase String to `ℂ²` Example

This module formalizes the explicit domain restriction of the Section 4.2 example from Carl Leake,
*The Theory of Functional Connections on Vector Spaces* (`arXiv:2302.10223`, line 134) to the
subtype `Papers.«arxiv-2302.10223».StringComplex.LowercaseString` of strings whose characters are
strictly lowercase ASCII letters `'a'` through `'z'`.

Using the underlying cipher support functions and target values from
`Papers.«arxiv-2302.10223».Examples.StringComplex`, we construct the restricted support functions,
point-evaluation operators, and univariate TFC constrained expression on `LowercaseString`, show
that its support matrix coincides identically with `supportMat`, prove that restriction commutes
with the unconstrained `String` formulation, establish the closed-form formulas, verify both
constraints, and characterize the exact constrained affine subspace on `LowercaseString`.

## Main declarations

- Lowercase alphabetic domain and concrete constraint words:
  `Papers.«arxiv-2302.10223».StringComplex.LowercaseString`,
  `Papers.«arxiv-2302.10223».StringComplex.letterValue_mem_lowercaseString`,
  `Papers.«arxiv-2302.10223».StringComplex.tfcLowercase`,
  `Papers.«arxiv-2302.10223».StringComplex.dontLowercase`,
  `Papers.«arxiv-2302.10223».StringComplex.panicLowercase`.
- Restricted support functions, constraint operators, and support matrix:
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseSupportFun`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseConstraintWeights`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseConstraintOp`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseConstraintScalarOp`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseSupportMat_eq_supportMat`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseSupportMat_det_ne_zero`.
- Constrained expression on `LowercaseString`, closed-form formulas, and verification:
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseConstrainedExpr`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseConstrainedExpr_restrict`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseConstrainedExpr_eq_formula`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseConstrainedExpr_eq_simplified`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseConstrainedExpr_at_tfc`,
  `Papers.«arxiv-2302.10223».StringComplex.lowercaseConstrainedExpr_at_dont_eq_panic`,
  `Papers.«arxiv-2302.10223».StringComplex.range_lowercaseConstrainedExpr_eq`,
  `Papers.«arxiv-2302.10223».StringComplex.exists_distinct_lowercaseConstrainedExpr`.

## Source correspondence

From `main.tex`, Section 4.2 (`arXiv:2302.10223`, lines 134–183):

- Line 134 (domain of strings whose characters are lowercase letters `a` through `z`):
  `LowercaseString`, `letterValue_mem_lowercaseString`, `tfcLowercase`, `dontLowercase`,
  `panicLowercase`.
- Lines 150–183 (support matrix, closed-form expressions, constraint verification, and range
  characterization restricted to `LowercaseString`):
  `lowercaseSupportMat_eq_supportMat`, `lowercaseSupportMat_det_ne_zero`,
  `lowercaseConstrainedExpr`, `lowercaseConstrainedExpr_restrict`,
  `lowercaseConstrainedExpr_eq_formula`, `lowercaseConstrainedExpr_eq_simplified`,
  `lowercaseConstrainedExpr_at_tfc`, `lowercaseConstrainedExpr_at_dont_eq_panic`,
  `range_lowercaseConstrainedExpr_eq`, `exists_distinct_lowercaseConstrainedExpr`.

-/

@[expose] public section

namespace Papers.arxiv_2302_10223.StringComplex

/-- The subtype `{x : String // ∀ c ∈ x.toList, 'a' ≤ c ∧ c ≤ 'z'}` of strings whose characters
are strictly lowercase ASCII letters `'a'` through `'z'`. -/
abbrev LowercaseString : Type :=
  {x : String // ∀ c ∈ x.toList, 'a' ≤ c ∧ c ≤ 'z'}

/-- Every character occurring in a `LowercaseString` maps to an alphabet index in `1..26`. -/
theorem letterValue_mem_lowercaseString (x : LowercaseString) {c : Char} (hc : c ∈ x.1.toList) :
    1 ≤ letterValue c ∧ letterValue c ≤ 26 :=
  letterValue_bounds (x.2 c hc)

/-- Concrete inhabitant `"tfc"` of `LowercaseString`. -/
def tfcLowercase : LowercaseString :=
  ⟨"tfc", by
    intro c hc
    have h : "tfc".toList = ['t', 'f', 'c'] := rfl
    rw [h] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩

/-- Definitional unfolding of the underlying string of `tfcLowercase`. -/
@[simp, grind =]
theorem tfcLowercase_val : tfcLowercase.1 = "tfc" :=
  rfl

/-- Concrete inhabitant `"dont"` of `LowercaseString`. -/
def dontLowercase : LowercaseString :=
  ⟨"dont", by
    intro c hc
    have h : "dont".toList = ['d', 'o', 'n', 't'] := rfl
    rw [h] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩

/-- Definitional unfolding of the underlying string of `dontLowercase`. -/
@[simp, grind =]
theorem dontLowercase_val : dontLowercase.1 = "dont" :=
  rfl

/-- Concrete inhabitant `"panic"` of `LowercaseString`. -/
def panicLowercase : LowercaseString :=
  ⟨"panic", by
    intro c hc
    have h : "panic".toList = ['p', 'a', 'n', 'i', 'c'] := rfl
    rw [h] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩

/-- Definitional unfolding of the underlying string of `panicLowercase`. -/
@[simp, grind =]
theorem panicLowercase_val : panicLowercase.1 = "panic" :=
  rfl

/-- Restriction of the scalar support functions `supportFun` to `LowercaseString`. -/
def lowercaseSupportFun (j : Fin 2) (x : LowercaseString) : ℂ :=
  supportFun j x.1

/-- Definitional unfolding of `lowercaseSupportFun`. -/
theorem lowercaseSupportFun_def : lowercaseSupportFun = fun j x ↦ supportFun j x.1 :=
  rfl

@[simp, grind =]
theorem lowercaseSupportFun_apply (j : Fin 2) (x : LowercaseString) :
    lowercaseSupportFun j x = supportFun j x.1 :=
  rfl

/-- Point-evaluation weights on `LowercaseString` supported at `tfcLowercase`, `dontLowercase`, and
`panicLowercase`. -/
noncomputable def lowercaseConstraintWeights : Fin 2 → LowercaseString →₀ ℂ :=
  ![Finsupp.single tfcLowercase 1,
    Finsupp.single dontLowercase 1 - Finsupp.single panicLowercase 1]

/-- Definitional unfolding of `lowercaseConstraintWeights`. -/
theorem lowercaseConstraintWeights_def :
    lowercaseConstraintWeights =
      ![Finsupp.single tfcLowercase 1,
        Finsupp.single dontLowercase 1 - Finsupp.single panicLowercase 1] :=
  rfl

@[simp, grind =]
theorem lowercaseConstraintWeights_zero :
    lowercaseConstraintWeights 0 = Finsupp.single tfcLowercase 1 :=
  rfl

@[simp, grind =]
theorem lowercaseConstraintWeights_one :
    lowercaseConstraintWeights 1 =
      Finsupp.single dontLowercase 1 - Finsupp.single panicLowercase 1 :=
  rfl

/-- Vector-valued `ℂ`-linear constraint functionals on `LowercaseString → Fin 2 → ℂ`. -/
noncomputable def lowercaseConstraintOp (i : Fin 2) :
    (LowercaseString → Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  FunctionalConnections.pointConstraint (lowercaseConstraintWeights i)

/-- Definitional unfolding of `lowercaseConstraintOp`. -/
theorem lowercaseConstraintOp_def :
    lowercaseConstraintOp =
      fun i ↦ FunctionalConnections.pointConstraint (lowercaseConstraintWeights i) :=
  rfl

/-- Pointwise definitional unfolding of `lowercaseConstraintOp`. -/
theorem lowercaseConstraintOp_apply (i : Fin 2) (u : LowercaseString → Fin 2 → ℂ) :
    lowercaseConstraintOp i u =
      FunctionalConnections.pointConstraint (lowercaseConstraintWeights i) u :=
  rfl

@[simp, grind =]
theorem lowercaseConstraintOp_zero_apply (u : LowercaseString → Fin 2 → ℂ) :
    lowercaseConstraintOp 0 u = u tfcLowercase := by
  rw [lowercaseConstraintOp_apply, lowercaseConstraintWeights_zero,
    FunctionalConnections.pointConstraint_single, one_smul]

@[simp, grind =]
theorem lowercaseConstraintOp_one_apply (u : LowercaseString → Fin 2 → ℂ) :
    lowercaseConstraintOp 1 u = u dontLowercase - u panicLowercase := by
  rw [lowercaseConstraintOp_apply, lowercaseConstraintWeights_one,
    FunctionalConnections.pointConstraint_sub_single, one_smul, one_smul]

/-- Scalar `ℂ`-linear constraint functionals on `LowercaseString → ℂ`. -/
noncomputable def lowercaseConstraintScalarOp (i : Fin 2) :
    (LowercaseString → ℂ) →ₗ[ℂ] ℂ :=
  FunctionalConnections.pointConstraint (lowercaseConstraintWeights i)

/-- Definitional unfolding of `lowercaseConstraintScalarOp`. -/
theorem lowercaseConstraintScalarOp_def :
    lowercaseConstraintScalarOp =
      fun i ↦ FunctionalConnections.pointConstraint (lowercaseConstraintWeights i) :=
  rfl

/-- Pointwise definitional unfolding of `lowercaseConstraintScalarOp`. -/
theorem lowercaseConstraintScalarOp_apply (i : Fin 2) (f : LowercaseString → ℂ) :
    lowercaseConstraintScalarOp i f =
      FunctionalConnections.pointConstraint (lowercaseConstraintWeights i) f :=
  rfl

@[simp, grind =]
theorem lowercaseConstraintScalarOp_zero_apply (f : LowercaseString → ℂ) :
    lowercaseConstraintScalarOp 0 f = f tfcLowercase := by
  rw [lowercaseConstraintScalarOp_apply, lowercaseConstraintWeights_zero,
    FunctionalConnections.pointConstraint_single, one_smul]

@[simp, grind =]
theorem lowercaseConstraintScalarOp_one_apply (f : LowercaseString → ℂ) :
    lowercaseConstraintScalarOp 1 f = f dontLowercase - f panicLowercase := by
  rw [lowercaseConstraintScalarOp_apply, lowercaseConstraintWeights_one,
    FunctionalConnections.pointConstraint_sub_single, one_smul, one_smul]

/-- The support matrix on `LowercaseString` coincides identically with `supportMat`. -/
@[simp, grind =]
theorem lowercaseSupportMat_eq_supportMat :
    FunctionalConnections.supportMatrix lowercaseConstraintScalarOp lowercaseSupportFun =
      supportMat := by
  ext i j
  rw [FunctionalConnections.supportMatrix_apply, supportMat_def,
    FunctionalConnections.supportMatrix_apply]
  fin_cases i <;> simp

/-- The point-evaluation support matrix on `LowercaseString` has nonzero determinant. -/
theorem lowercaseSupportMat_det_ne_zero :
    (FunctionalConnections.supportMatrix
      (fun i ↦ FunctionalConnections.pointConstraint (lowercaseConstraintWeights i))
      lowercaseSupportFun).det ≠ 0 := by
  rw [← lowercaseConstraintScalarOp_def, lowercaseSupportMat_eq_supportMat]
  exact supportMat_det_ne_zero

/-- The univariate TFC constrained expression restricted to the domain `LowercaseString` of
lowercase `'a'..'z'` strings. -/
noncomputable def lowercaseConstrainedExpr (x : LowercaseString)
    (g : LowercaseString → Fin 2 → ℂ) : Fin 2 → ℂ :=
  FunctionalConnections.univariate lowercaseConstraintOp lowercaseConstraintScalarOp kappa
    lowercaseSupportFun g x

/-- Definitional unfolding of `lowercaseConstrainedExpr`. -/
theorem lowercaseConstrainedExpr_def (x : LowercaseString) (g : LowercaseString → Fin 2 → ℂ) :
    lowercaseConstrainedExpr x g =
      FunctionalConnections.univariate lowercaseConstraintOp lowercaseConstraintScalarOp kappa
        lowercaseSupportFun g x :=
  rfl

/-- Restricting a free function `g : String → Fin 2 → ℂ` to `LowercaseString` commutes with the
univariate TFC constrained expression. -/
theorem lowercaseConstrainedExpr_restrict (x : LowercaseString) (g : String → Fin 2 → ℂ) :
    lowercaseConstrainedExpr x (fun y ↦ g y.1) = constrainedExpr x.1 g := by
  rw [lowercaseConstrainedExpr_def, constrainedExpr_def, FunctionalConnections.univariate_apply,
    FunctionalConnections.univariate_apply, lowercaseSupportMat_eq_supportMat, ← supportMat_def,
    FunctionalConnections.univariateWith_apply, FunctionalConnections.univariateWith_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsw : FunctionalConnections.switchingFun lowercaseSupportFun supportMat⁻¹ i x =
      FunctionalConnections.switchingFun supportFun supportMat⁻¹ i x.1 := by
    simp only [FunctionalConnections.switchingFun_apply, lowercaseSupportFun_apply]
  have hpr : FunctionalConnections.projection lowercaseConstraintOp kappa (fun y ↦ g y.1) i =
      FunctionalConnections.projection constraintOp kappa g i := by
    fin_cases i <;> simp [FunctionalConnections.projection_apply]
  rw [hsw, hpr]

/-- Unsimplified formula for `lowercaseConstrainedExpr` on `LowercaseString`. -/
theorem lowercaseConstrainedExpr_eq_formula (x : LowercaseString)
    (g : LowercaseString → Fin 2 → ℂ) :
    lowercaseConstrainedExpr x g =
      g x + ((0.2 - 0.1 * Complex.I) * (4 + 2 * Complex.I)) •
          (![42 * Complex.I, 19 + 79 * Complex.I] - g tfcLowercase) +
        ((-0.5512 + 0.1816 * Complex.I) * (4 + 2 * Complex.I) +
          (0.088 + 0.016 * Complex.I) * supportTwo x.1) •
          (g panicLowercase - g dontLowercase) := by
  rw [lowercaseConstrainedExpr_def, FunctionalConnections.univariate_apply,
    FunctionalConnections.univariateWith_apply, lowercaseSupportMat_eq_supportMat, supportMat_inv,
    Fin.sum_univ_two]
  simp only [FunctionalConnections.switchingFun_apply, Fin.sum_univ_two,
    lowercaseSupportFun_apply, supportFun_zero, supportFun_one, supportOne_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, FunctionalConnections.projection_apply, kappa_zero,
    kappa_one, lowercaseConstraintOp_zero_apply, lowercaseConstraintOp_one_apply, mul_zero,
    add_zero, zero_sub, neg_sub]
  rw [mul_comm (4 + 2 * Complex.I) ((0.2 : ℂ) - 0.1 * Complex.I),
    mul_comm (4 + 2 * Complex.I) ((-0.5512 : ℂ) + 0.1816 * Complex.I),
    mul_comm (supportTwo x.1) ((0.088 : ℂ) + 0.016 * Complex.I), add_assoc]

/-- Simplified closed-form formula for `lowercaseConstrainedExpr` on `LowercaseString`. -/
theorem lowercaseConstrainedExpr_eq_simplified (x : LowercaseString)
    (g : LowercaseString → Fin 2 → ℂ) :
    lowercaseConstrainedExpr x g =
      g x + ![42 * Complex.I, 19 + 79 * Complex.I] - g tfcLowercase +
        (-2.568 - 0.376 * Complex.I + (0.088 + 0.016 * Complex.I) * supportTwo x.1) •
          (g panicLowercase - g dontLowercase) := by
  have hc1 : ((0.2 : ℂ) - 0.1 * Complex.I) * (4 + 2 * Complex.I) = 1 := by
    apply Complex.ext <;> norm_num
  have hc2 : ((-0.5512 : ℂ) + 0.1816 * Complex.I) * (4 + 2 * Complex.I) =
      -2.568 - 0.376 * Complex.I := by
    apply Complex.ext <;> norm_num
  rw [lowercaseConstrainedExpr_eq_formula, hc1, hc2, one_smul, add_sub_assoc]

/-- **First constraint verification on `LowercaseString`**: for every free function
`g : LowercaseString → Fin 2 → ℂ`, `lowercaseConstrainedExpr tfcLowercase g` equals
`![42 * Complex.I, 19 + 79 * Complex.I]`. -/
@[simp, grind =]
theorem lowercaseConstrainedExpr_at_tfc (g : LowercaseString → Fin 2 → ℂ) :
    lowercaseConstrainedExpr tfcLowercase g = ![42 * Complex.I, 19 + 79 * Complex.I] := by
  have h := FunctionalConnections.apply_univariate_pointConstraint
    (w := lowercaseConstraintWeights) (κ := kappa) (s := lowercaseSupportFun)
    lowercaseSupportMat_det_ne_zero g 0
  simpa only [lowercaseConstraintWeights_zero, FunctionalConnections.pointConstraint_single,
    one_smul, kappa_zero, ← lowercaseConstraintOp_def, ← lowercaseConstraintScalarOp_def,
    ← lowercaseConstrainedExpr_def] using h

/-- **Second constraint verification on `LowercaseString`**: for every free function
`g : LowercaseString → Fin 2 → ℂ`,
`lowercaseConstrainedExpr dontLowercase g = lowercaseConstrainedExpr panicLowercase g`. -/
theorem lowercaseConstrainedExpr_at_dont_eq_panic (g : LowercaseString → Fin 2 → ℂ) :
    lowercaseConstrainedExpr dontLowercase g = lowercaseConstrainedExpr panicLowercase g := by
  have h := FunctionalConnections.apply_univariate_pointConstraint
    (w := lowercaseConstraintWeights) (κ := kappa) (s := lowercaseSupportFun)
    lowercaseSupportMat_det_ne_zero g 1
  simp only [lowercaseConstraintWeights_one, FunctionalConnections.pointConstraint_sub_single,
    one_smul, kappa_one, ← lowercaseConstraintOp_def, ← lowercaseConstraintScalarOp_def,
    ← lowercaseConstrainedExpr_def] at h
  exact sub_eq_zero.mp h

/-- **Surjectivity onto the constrained function space on `LowercaseString`**: the range of
`fun g x ↦ lowercaseConstrainedExpr x g` equals the set of all lowercase-string maps satisfying
both constraints. -/
theorem range_lowercaseConstrainedExpr_eq :
    Set.range (fun (g : LowercaseString → Fin 2 → ℂ) x ↦ lowercaseConstrainedExpr x g) =
      {u : LowercaseString → Fin 2 → ℂ |
        u tfcLowercase = ![42 * Complex.I, 19 + 79 * Complex.I] ∧
          u dontLowercase = u panicLowercase} := by
  have hrange := FunctionalConnections.range_univariate_pointConstraint_eq
    (w := lowercaseConstraintWeights) (κ := kappa) (s := lowercaseSupportFun)
    lowercaseSupportMat_det_ne_zero
  have hfun : (fun (g : LowercaseString → Fin 2 → ℂ) x ↦ lowercaseConstrainedExpr x g) =
      FunctionalConnections.univariate lowercaseConstraintOp lowercaseConstraintScalarOp kappa
        lowercaseSupportFun := rfl
  rw [hfun, lowercaseConstraintOp_def, lowercaseConstraintScalarOp_def, hrange]
  ext u
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, lowercaseConstraintWeights_zero,
    FunctionalConnections.pointConstraint_single, one_smul, kappa_zero,
    lowercaseConstraintWeights_one, FunctionalConnections.pointConstraint_sub_single, kappa_one,
    sub_eq_zero]

/-- **Non-triviality of the free parameter space on `LowercaseString`**: there exist free
functions `g₁, g₂ : LowercaseString → Fin 2 → ℂ` producing distinct constrained expressions while
both satisfying both constraints. -/
theorem exists_distinct_lowercaseConstrainedExpr :
    ∃ g₁ g₂ : LowercaseString → Fin 2 → ℂ,
      lowercaseConstrainedExpr tfcLowercase g₁ = ![42 * Complex.I, 19 + 79 * Complex.I] ∧
      lowercaseConstrainedExpr dontLowercase g₁ = lowercaseConstrainedExpr panicLowercase g₁ ∧
      lowercaseConstrainedExpr tfcLowercase g₂ = ![42 * Complex.I, 19 + 79 * Complex.I] ∧
      lowercaseConstrainedExpr dontLowercase g₂ = lowercaseConstrainedExpr panicLowercase g₂ ∧
      (fun x ↦ lowercaseConstrainedExpr x g₁) ≠ (fun x ↦ lowercaseConstrainedExpr x g₂) := by
  let aLower : LowercaseString :=
    ⟨"a", by
      intro c hc
      have h : "a".toList = ['a'] := rfl
      rw [h, List.mem_singleton] at hc
      subst hc
      exact ⟨by decide, by decide⟩⟩
  let g₁ : LowercaseString → Fin 2 → ℂ := fun _ _ ↦ 0
  let g₂ : LowercaseString → Fin 2 → ℂ := fun s _ ↦ if s.1 = "a" then 1 else 0
  refine ⟨g₁, g₂, lowercaseConstrainedExpr_at_tfc g₁,
    lowercaseConstrainedExpr_at_dont_eq_panic g₁, lowercaseConstrainedExpr_at_tfc g₂,
    lowercaseConstrainedExpr_at_dont_eq_panic g₂, fun heq ↦ ?_⟩
  have ha : lowercaseConstrainedExpr aLower g₁ 0 = lowercaseConstrainedExpr aLower g₂ 0 :=
    congrFun (congrFun heq aLower) 0
  rw [lowercaseConstrainedExpr_eq_simplified, lowercaseConstrainedExpr_eq_simplified] at ha
  have ha_val : aLower.1 = "a" := rfl
  have htfc : (("tfc" : String) = "a") = False := eq_false (by decide)
  have hdont : (("dont" : String) = "a") = False := eq_false (by decide)
  have hpanic : (("panic" : String) = "a") = False := eq_false (by decide)
  dsimp only [g₁, g₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero] at ha
  rw [ha_val, tfcLowercase_val, dontLowercase_val, panicLowercase_val] at ha
  simp only [htfc, hdont, hpanic, ↓reduceIte, zero_add, sub_zero, smul_zero, add_zero] at ha
  have hre := congrArg Complex.re ha
  norm_num at hre

end Papers.arxiv_2302_10223.StringComplex

end
