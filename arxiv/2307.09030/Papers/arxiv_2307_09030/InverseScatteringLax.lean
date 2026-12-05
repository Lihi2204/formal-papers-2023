module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldad Bettelheim, "Whitham Approach to
   Certain Large Fluctuation Problems in Statistical Mechanics", arXiv:2307.09030 (v1),
   https://arxiv.org/abs/2307.09030. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ZeroCurvature
public import «Papers».arxiv_2307_09030.MadelungWhitham

/-!
# Inverse Scattering Lax Pair, Scattering Evolution, and Riemann–Hilbert Propagator

This module formalizes Section 3 (*The Inverse Scattering Method for Large Fluctuation Problems*,
Eqs. `(3.1)`–`(3.4)`) and Section 4 (*The Riemann–Hilbert Approach to Inverse Scattering*,
Eqs. `(4.1)`–`(4.8)`) of Eldad Bettelheim, *Whitham Approach to Certain Large Fluctuation Problems
in Statistical Mechanics* (`arXiv:2307.09030v1`), building on `MadelungWhitham` and the matrix
zero-curvature and Lax-pair infrastructure in `PaperLib`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `WhithamArxiv2.tex` (`arXiv:2307.09030v1`, lines 145–216):
  * Eqs. `(3.1)`–`(\ref{Peqs})` (`150–164`): `pauliZ`, `diagExpSigmaZ`, `laxU`, `laxV`,
    `IsComplexNLSSolutionOn`, `IsRealNLSSolutionOn.toComplex`, `zeroCurvature_residual_formula`,
    `isZeroCurvatureAt_laxUV_iff_complexNLS`, `laxV_entry21_uniqueness`,
    `lax_ode_pair_implies_isZeroCurvatureAt`, `freeLaxSolution`,
    `printed_laxV_entry21_counterexample`.
  * Eq. `(3.4)` & lines `168–177`: `evolveScatteringMatrix`, `evolveScatteringMatrix_entries`,
    `det_evolveScatteringMatrix`, `decayingPotential_scattering_evolution`,
    `printed_line176_scattering_exp_counterexample`, `printed_detT_sign_counterexample_unimodular`.
  * Eqs. `(4.1)`–`(4.8)` (`181–215`): `inv2x2`, `liouville_det_const`, `laxPropagator`,
    `laxPropagator_self`, `laxPropagator_hasEntryDerivAt`, `laxSolution_eq_laxPropagator_mul`,
    `laxPropagator_group`, `laxPropagator_tendsto_jostPlus`, `laxPropagator_tendsto_jostMinus`,
    `laxPropagator_tendsto_scatteringT`, `jostMinus_eq_jostPlus_mul_scatteringT_of_group`,
    `compactSupport_scattering_nontrivial_witness`, `rhJumpG`, `rhFactorGPlus`, `rhFactorGMinus`,
    `rhFactorization_identity`, `printed_eq4_1_group_counterexample`,
    `printed_eq4_3_limit_counterexample`, `printed_eq4_8_jumpG_sign_counterexample`.

## Formalization Notes

* Eq. `(3.1)` (`WhithamArxiv2.tex:153`): `V_{21}(k)` printed as `p' + i k p` vs. `q' + i k q`.
* Line 176 (`WhithamArxiv2.tex:176`): forward-time matrix printed as `e^{\sigma_z k^2 / t}` vs.
  `e^{\sigma_z k^2 t / 2}`.
* Line 177 (`WhithamArxiv2.tex:177`): `\det T(k) = a_+ a_- + b \tilde{b} = 1` sign typo for
  `a_+ a_- - b \tilde{b} = 1`.
* Eq. `(4.1)` (`WhithamArxiv2.tex:181–183`): `P(x, x; k) = \mathrm{diag}(e^{ikx/2}, e^{-ikx/2})`
  violates `P(x, y) P(y, z) = P(x, z)`, forcing `P(x, x; k) = 1`.
* Eq. `(4.3)` (`WhithamArxiv2.tex:188–192`): swapped `x, y`, reversed left sign, and `e^{ikx/2}`
  for `e^{iky/2}` cause oscillatory non-convergence even when `q = p = 0`.
* Eqs. `(4.6)` & `(4.8)` (`WhithamArxiv2.tex:201, 210`): `P^+ = P^- T` vs. `P^- = P^+ T`, and
  `G_{21}` printed as `+b/a_+` vs. `-b/a_+`.
-/

public section

namespace Papers.arxiv_2307_09030

open scoped Topology

/-! ### Pauli Matrices, `2×2` Matrix Inversion, and Abel–Liouville Identity -/

section PauliAndInv2x2

/-- Diagonal Pauli matrix `σ_z = diag(1, -1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.matrixTwo (1 : ℂ) 0 0 (-1)

theorem pauliZ_def : pauliZ = Matrix.matrixTwo (1 : ℂ) 0 0 (-1) := (rfl)

@[simp, grind =] theorem pauliZ_zero_zero : pauliZ 0 0 = 1 :=
  pauliZ_def ▸ Matrix.matrixTwo_zero_zero _ _ _ _

@[simp, grind =] theorem pauliZ_zero_one : pauliZ 0 1 = 0 :=
  pauliZ_def ▸ Matrix.matrixTwo_zero_one _ _ _ _

@[simp, grind =] theorem pauliZ_one_zero : pauliZ 1 0 = 0 :=
  pauliZ_def ▸ Matrix.matrixTwo_one_zero _ _ _ _

@[simp, grind =] theorem pauliZ_one_one : pauliZ 1 1 = -1 :=
  pauliZ_def ▸ Matrix.matrixTwo_one_one _ _ _ _

@[simp] theorem det_pauliZ : pauliZ.det = -1 := by rw [pauliZ_def, Matrix.det_matrixTwo]; norm_num

@[simp] theorem trace_pauliZ : pauliZ.trace = 0 := by
  rw [pauliZ_def, Matrix.trace_matrixTwo]; norm_num

@[simp] theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  rw [pauliZ_def, Matrix.matrixTwo_mul, ← Matrix.matrixTwo_one, Matrix.matrixTwo_inj]; norm_num

/-- Diagonal matrix exponential `exp(α σ_z) = diag(exp α, exp (-α))`. -/
noncomputable def diagExpSigmaZ (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo (Complex.exp α) 0 0 (Complex.exp (-α))

theorem diagExpSigmaZ_def (α : ℂ) :
    diagExpSigmaZ α = Matrix.matrixTwo (Complex.exp α) 0 0 (Complex.exp (-α)) := (rfl)

@[simp, grind =] theorem diagExpSigmaZ_zero_zero (α : ℂ) :
    diagExpSigmaZ α 0 0 = Complex.exp α :=
  diagExpSigmaZ_def α ▸ Matrix.matrixTwo_zero_zero _ _ _ _

@[simp, grind =] theorem diagExpSigmaZ_zero_one (α : ℂ) : diagExpSigmaZ α 0 1 = 0 :=
  diagExpSigmaZ_def α ▸ Matrix.matrixTwo_zero_one _ _ _ _

@[simp, grind =] theorem diagExpSigmaZ_one_zero (α : ℂ) : diagExpSigmaZ α 1 0 = 0 :=
  diagExpSigmaZ_def α ▸ Matrix.matrixTwo_one_zero _ _ _ _

@[simp, grind =] theorem diagExpSigmaZ_one_one (α : ℂ) :
    diagExpSigmaZ α 1 1 = Complex.exp (-α) :=
  diagExpSigmaZ_def α ▸ Matrix.matrixTwo_one_one _ _ _ _

@[simp] theorem diagExpSigmaZ_zero : diagExpSigmaZ 0 = 1 := by
  rw [diagExpSigmaZ_def, neg_zero, Complex.exp_zero, Matrix.matrixTwo_one]

/-- Multiplicative homomorphism law `exp((α + β) σ_z) = exp(α σ_z) * exp(β σ_z)`. -/
@[simp] theorem diagExpSigmaZ_add (α β : ℂ) :
    diagExpSigmaZ (α + β) = diagExpSigmaZ α * diagExpSigmaZ β := by
  rw [diagExpSigmaZ_def, diagExpSigmaZ_def, diagExpSigmaZ_def, Matrix.matrixTwo_mul,
    Matrix.matrixTwo_inj]
  refine ⟨by rw [Complex.exp_add]; ring, by ring, by ring, ?_⟩
  rw [show -(α + β) = -α + -β by ring, Complex.exp_add]; ring

@[simp] theorem diagExpSigmaZ_mul_neg (α : ℂ) : diagExpSigmaZ α * diagExpSigmaZ (-α) = 1 := by
  rw [← diagExpSigmaZ_add, add_neg_cancel, diagExpSigmaZ_zero]

@[simp] theorem diagExpSigmaZ_neg_mul (α : ℂ) : diagExpSigmaZ (-α) * diagExpSigmaZ α = 1 := by
  rw [← diagExpSigmaZ_add, neg_add_cancel, diagExpSigmaZ_zero]

@[simp] theorem det_diagExpSigmaZ (α : ℂ) : (diagExpSigmaZ α).det = 1 := by
  rw [diagExpSigmaZ_def, Matrix.det_matrixTwo, mul_zero, sub_zero, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero]

/-- `diagExpSigmaZ α` commutes with `pauliZ`. -/
theorem diagExpSigmaZ_comm_pauliZ (α : ℂ) :
    diagExpSigmaZ α * pauliZ = pauliZ * diagExpSigmaZ α := by
  rw [diagExpSigmaZ_def, pauliZ_def, Matrix.matrixTwo_mul, Matrix.matrixTwo_mul,
    Matrix.matrixTwo_inj]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

private lemma hasDerivAt_cexp_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (f y)) (f' * Complex.exp (f x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Complex.hasStrictFDerivAt_exp_real (f x)).hasFDerivAt.comp_hasDerivAt x hf

/-- Entrywise derivative of `y ↦ diagExpSigmaZ (f y)` when `HasDerivAt f f' x`. -/
theorem diagExpSigmaZ_hasEntryDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    Matrix.HasEntryDerivAt (fun y ↦ diagExpSigmaZ (f y))
      ((f' • pauliZ) * diagExpSigmaZ (f x)) x := by
  simp_rw [diagExpSigmaZ_def]
  rw [pauliZ_def, Matrix.matrixTwo_smul, Matrix.matrixTwo_mul, Matrix.hasEntryDerivAt_matrixTwo_iff]
  simp only [smul_eq_mul, mul_one, mul_zero, mul_neg, zero_mul, add_zero]
  exact ⟨hasDerivAt_cexp_real hf, hasDerivAt_const x 0, hasDerivAt_const x 0,
    by simpa [neg_mul] using hasDerivAt_cexp_real hf.neg⟩

/-- Explicit adjugate-divided inverse of a `2×2` complex matrix. -/
noncomputable def inv2x2 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo (A 1 1 / A.det) (-A 0 1 / A.det) (-A 1 0 / A.det) (A 0 0 / A.det)

theorem inv2x2_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    inv2x2 A =
      Matrix.matrixTwo (A 1 1 / A.det) (-A 0 1 / A.det) (-A 1 0 / A.det) (A 0 0 / A.det) :=
  (rfl)

@[simp, grind =] theorem inv2x2_zero_zero (A : Matrix (Fin 2) (Fin 2) ℂ) :
    inv2x2 A 0 0 = A 1 1 / A.det :=
  inv2x2_def A ▸ Matrix.matrixTwo_zero_zero _ _ _ _

@[simp, grind =] theorem inv2x2_zero_one (A : Matrix (Fin 2) (Fin 2) ℂ) :
    inv2x2 A 0 1 = -A 0 1 / A.det :=
  inv2x2_def A ▸ Matrix.matrixTwo_zero_one _ _ _ _

@[simp, grind =] theorem inv2x2_one_zero (A : Matrix (Fin 2) (Fin 2) ℂ) :
    inv2x2 A 1 0 = -A 1 0 / A.det :=
  inv2x2_def A ▸ Matrix.matrixTwo_one_zero _ _ _ _

@[simp, grind =] theorem inv2x2_one_one (A : Matrix (Fin 2) (Fin 2) ℂ) :
    inv2x2 A 1 1 = A 0 0 / A.det :=
  inv2x2_def A ▸ Matrix.matrixTwo_one_one _ _ _ _

@[simp] theorem det_inv2x2 (A : Matrix (Fin 2) (Fin 2) ℂ) : (inv2x2 A).det = (A.det)⁻¹ := by
  by_cases hdet : A.det = 0
  · simp [inv2x2_def, hdet]
  · rw [inv2x2_def, Matrix.det_matrixTwo]
    have hd := Matrix.det_fin_two A
    field_simp [hdet]; linear_combination -hd

/-- Right inverse identity `A * inv2x2 A = 1` when `A.det ≠ 0`. -/
theorem mul_inv2x2 {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det ≠ 0) : A * inv2x2 A = 1 := by
  have hd := Matrix.det_fin_two A
  conv_lhs => arg 1; rw [← Matrix.eta_matrixTwo A]
  rw [inv2x2_def, Matrix.matrixTwo_mul, ← Matrix.matrixTwo_one, Matrix.matrixTwo_inj]
  exact ⟨by field_simp [hdet]; linear_combination -hd, by field_simp [hdet]; ring,
    by field_simp [hdet]; ring, by field_simp [hdet]; linear_combination -hd⟩

/-- Left inverse identity `inv2x2 A * A = 1` when `A.det ≠ 0`. -/
theorem inv2x2_mul {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det ≠ 0) : inv2x2 A * A = 1 := by
  have hd := Matrix.det_fin_two A
  conv_lhs => arg 2; rw [← Matrix.eta_matrixTwo A]
  rw [inv2x2_def, Matrix.matrixTwo_mul, ← Matrix.matrixTwo_one, Matrix.matrixTwo_inj]
  exact ⟨by field_simp [hdet]; linear_combination -hd, by field_simp [hdet]; ring,
    by field_simp [hdet]; ring, by field_simp [hdet]; linear_combination -hd⟩

/-- `inv2x2 A` coincides with Mathlib's nonsingular matrix inverse `A⁻¹`. -/
theorem inv2x2_eq_inv (A : Matrix (Fin 2) (Fin 2) ℂ) : inv2x2 A = A⁻¹ := by
  by_cases hdet : A.det = 0
  · rw [Matrix.nonsing_inv_apply_not_isUnit A (by simp [hdet]), inv2x2_def]
    simp [hdet, Matrix.matrixTwo_zero]
  · calc inv2x2 A = (A⁻¹ * A) * inv2x2 A := by
          rw [Matrix.nonsing_inv_mul A (Ne.isUnit hdet), Matrix.one_mul]
      _ = A⁻¹ := by rw [Matrix.mul_assoc, mul_inv2x2 hdet, Matrix.mul_one]

@[simp] theorem inv2x2_diagExpSigmaZ (α : ℂ) :
    inv2x2 (diagExpSigmaZ α) = diagExpSigmaZ (-α) := by
  rw [inv2x2_def, det_diagExpSigmaZ]; simp [diagExpSigmaZ_def]

private lemma hasDerivAt_det_of_hasEntryDerivAt {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {Φ' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ} (hΦ : Matrix.HasEntryDerivAt Φ Φ' x) :
    HasDerivAt (fun y ↦ (Φ y).det)
      ((Φ' 0 0 * Φ x 1 1 + Φ x 0 0 * Φ' 1 1) -
        (Φ' 0 1 * Φ x 1 0 + Φ x 0 1 * Φ' 1 0)) x := by
  rw [show (fun y ↦ (Φ y).det) = fun y ↦ Φ y 0 0 * Φ y 1 1 - Φ y 0 1 * Φ y 1 0 from
    funext fun y ↦ Matrix.det_fin_two (Φ y)]
  exact ((hΦ.apply 0 0).mul (hΦ.apply 1 1)).sub ((hΦ.apply 0 1).mul (hΦ.apply 1 0))

/-- Abel–Liouville identity: if `∂_x Φ = A(x) Φ` entrywise at `x` and `tr(A(x)) = 0`, then
`y ↦ det (Φ y)` has derivative `0` at `x`. -/
theorem liouville_det_const {A Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hΦ : Matrix.HasEntryDerivAt Φ (A x * Φ x) x) (htr : (A x).trace = 0) :
    HasDerivAt (fun y ↦ (Φ y).det) 0 x := by
  refine (hasDerivAt_det_of_hasEntryDerivAt hΦ).congr_deriv ?_
  have htr_exp : A x 0 0 + A x 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (Φ x 0 0 * Φ x 1 1 - Φ x 0 1 * Φ x 1 0) * htr_exp

private lemma const_of_hasDerivAt_zero_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ y ∈ s, HasDerivAt f 0 y) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have h0 : ContinuousLinearMap.toSpanSingleton ℝ (0 : E) = 0 := by ext; simp
  have hle := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    (fun z hz ↦ h0 ▸ (hf z hz).hasFDerivAt.hasFDerivWithinAt) (fun _ _ ↦ by simp) hx hy
  rw [zero_mul] at hle; exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

private lemma matrix_const_of_hasEntryDerivAt_zero_convex {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {s : Set ℝ} (hs : Convex ℝ s) (hΦ : ∀ y ∈ s, Matrix.HasEntryDerivAt Φ 0 y)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : Φ x = Φ y := by
  ext i j; exact const_of_hasDerivAt_zero_convex hs (fun z hz ↦ (hΦ z hz).apply i j) hx hy

/-- Determinant conservation along any convex interval for solutions of a traceless linear ODE
`∂_x Φ = A(x) Φ`. -/
theorem det_eq_of_hasEntryDerivAt_trace_zero {A Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (hΦ : ∀ y ∈ s, Matrix.HasEntryDerivAt Φ (A y * Φ y) y)
    (htr : ∀ y ∈ s, (A y).trace = 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    (Φ x).det = (Φ y).det :=
  const_of_hasDerivAt_zero_convex hs (fun z hz ↦ liouville_det_const (hΦ z hz) (htr z hz)) hx hy

/-- Entrywise derivative of the inverse matrix curve `y ↦ inv2x2 (Φ y)` when `(Φ x).det ≠ 0`. -/
theorem hasEntryDerivAt_inv2x2 {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {Φ' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hΦ : Matrix.HasEntryDerivAt Φ Φ' x) (hdet : (Φ x).det ≠ 0) :
    Matrix.HasEntryDerivAt (fun y ↦ inv2x2 (Φ y)) (-inv2x2 (Φ x) * Φ' * inv2x2 (Φ x)) x := by
  have hdet_drv := hasDerivAt_det_of_hasEntryDerivAt hΦ
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.entrywiseDeriv (fun y ↦ inv2x2 (Φ y)) x
  have hD : Matrix.HasEntryDerivAt (fun y ↦ inv2x2 (Φ y)) D x := by
    refine Matrix.hasEntryDerivAt_entrywiseDeriv fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact ((hΦ.apply 1 1).div hdet_drv hdet).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ inv2x2_zero_zero (Φ y))
    · exact ((hΦ.apply 0 1).neg.div hdet_drv hdet).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ inv2x2_zero_one (Φ y))
    · exact ((hΦ.apply 1 0).neg.div hdet_drv hdet).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ inv2x2_one_zero (Φ y))
    · exact ((hΦ.apply 0 0).div hdet_drv hdet).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ inv2x2_one_one (Φ y))
  have hprod_drv : Matrix.HasEntryDerivAt (fun y ↦ Φ y * inv2x2 (Φ y)) 0 x :=
    Matrix.hasEntryDerivAt_iff.mpr fun i j ↦
      (hasDerivAt_const x ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).congr_of_eventuallyEq
        (((hdet_drv.continuousAt.eventually_ne hdet).mono fun y hy ↦ mul_inv2x2 hy).mono
          fun y hy ↦ congrFun (congrFun hy i) j)
  have hzero : Φ' * inv2x2 (Φ x) + Φ x * D = 0 := by
    rw [← (hΦ.mul hD).entrywiseDeriv_eq, hprod_drv.entrywiseDeriv_eq]
  have hDeq : D = -inv2x2 (Φ x) * Φ' * inv2x2 (Φ x) := by
    calc D = (inv2x2 (Φ x) * Φ x) * D := by rw [inv2x2_mul hdet, Matrix.one_mul]
      _ = inv2x2 (Φ x) * (-(Φ' * inv2x2 (Φ x))) := by
          rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right hzero]
      _ = -inv2x2 (Φ x) * Φ' * inv2x2 (Φ x) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  exact hDeq ▸ hD

end PauliAndInv2x2

/-! ### Lax Pair, Zero-Curvature Equivalence, and Free Plane-Wave Solution -/

section LaxPairZeroCurvature

/-- Spatial Lax matrix `U(k)` from Eq. `(3.1)` for complex fields `q, p` and spectral `k ∈ ℂ`. -/
noncomputable def laxU (q p k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo (-Complex.I * k / 2) (-p / 8) q (Complex.I * k / 2)

theorem laxU_def (q p k : ℂ) :
    laxU q p k = Matrix.matrixTwo (-Complex.I * k / 2) (-p / 8) q (Complex.I * k / 2) := (rfl)

@[simp, grind =] theorem laxU_zero_zero (q p k : ℂ) : laxU q p k 0 0 = -Complex.I * k / 2 :=
  laxU_def q p k ▸ Matrix.matrixTwo_zero_zero _ _ _ _

@[simp, grind =] theorem laxU_zero_one (q p k : ℂ) : laxU q p k 0 1 = -p / 8 :=
  laxU_def q p k ▸ Matrix.matrixTwo_zero_one _ _ _ _

@[simp, grind =] theorem laxU_one_zero (q p k : ℂ) : laxU q p k 1 0 = q :=
  laxU_def q p k ▸ Matrix.matrixTwo_one_zero _ _ _ _

@[simp, grind =] theorem laxU_one_one (q p k : ℂ) : laxU q p k 1 1 = Complex.I * k / 2 :=
  laxU_def q p k ▸ Matrix.matrixTwo_one_one _ _ _ _

@[simp] theorem trace_laxU (q p k : ℂ) : (laxU q p k).trace = 0 := by
  rw [laxU_def, Matrix.trace_matrixTwo]; ring

theorem laxU_zero_zero_eq_smul_pauliZ (k : ℂ) :
    laxU 0 0 k = (-Complex.I * k / 2) • pauliZ := by
  rw [laxU_def, pauliZ_def, Matrix.matrixTwo_smul, Matrix.matrixTwo_inj]
  exact ⟨by ring, by simp, by simp, by ring⟩

/-- Repaired temporal Lax matrix `V(k)` from Eq. `(3.1)` with `(2,1)` entry `qx + i k q`. -/
noncomputable def laxV (q p qx px k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo (k ^ 2 / 2 - p * q / 8) ((px - Complex.I * k * p) / 8)
    (qx + Complex.I * k * q) (-k ^ 2 / 2 + p * q / 8)

theorem laxV_def (q p qx px k : ℂ) :
    laxV q p qx px k =
      Matrix.matrixTwo (k ^ 2 / 2 - p * q / 8) ((px - Complex.I * k * p) / 8)
        (qx + Complex.I * k * q) (-k ^ 2 / 2 + p * q / 8) := (rfl)

@[simp, grind =] theorem laxV_zero_zero (q p qx px k : ℂ) :
    laxV q p qx px k 0 0 = k ^ 2 / 2 - p * q / 8 :=
  laxV_def q p qx px k ▸ Matrix.matrixTwo_zero_zero _ _ _ _

@[simp, grind =] theorem laxV_zero_one (q p qx px k : ℂ) :
    laxV q p qx px k 0 1 = (px - Complex.I * k * p) / 8 :=
  laxV_def q p qx px k ▸ Matrix.matrixTwo_zero_one _ _ _ _

@[simp, grind =] theorem laxV_one_zero (q p qx px k : ℂ) :
    laxV q p qx px k 1 0 = qx + Complex.I * k * q :=
  laxV_def q p qx px k ▸ Matrix.matrixTwo_one_zero _ _ _ _

@[simp, grind =] theorem laxV_one_one (q p qx px k : ℂ) :
    laxV q p qx px k 1 1 = -k ^ 2 / 2 + p * q / 8 :=
  laxV_def q p qx px k ▸ Matrix.matrixTwo_one_one _ _ _ _

@[simp] theorem trace_laxV (q p qx px k : ℂ) : (laxV q p qx px k).trace = 0 := by
  rw [laxV_def, Matrix.trace_matrixTwo]; ring

theorem laxV_zero_zero_eq_smul_pauliZ (k : ℂ) :
    laxV 0 0 0 0 k = (k ^ 2 / 2) • pauliZ := by
  rw [laxV_def, pauliZ_def, Matrix.matrixTwo_smul, Matrix.matrixTwo_inj]
  exact ⟨by ring, by simp, by simp, by ring⟩

/-- General temporal Lax matrix with arbitrary `(2,1)` entry `v21`. -/
noncomputable def laxVWithEntry21 (q p px v21 k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo (k ^ 2 / 2 - p * q / 8) ((px - Complex.I * k * p) / 8)
    v21 (-k ^ 2 / 2 + p * q / 8)

theorem laxVWithEntry21_def (q p px v21 k : ℂ) :
    laxVWithEntry21 q p px v21 k =
      Matrix.matrixTwo (k ^ 2 / 2 - p * q / 8) ((px - Complex.I * k * p) / 8)
        v21 (-k ^ 2 / 2 + p * q / 8) := (rfl)

@[simp, grind =] theorem laxVWithEntry21_zero_zero (q p px v21 k : ℂ) :
    laxVWithEntry21 q p px v21 k 0 0 = k ^ 2 / 2 - p * q / 8 :=
  laxVWithEntry21_def q p px v21 k ▸ Matrix.matrixTwo_zero_zero _ _ _ _

@[simp, grind =] theorem laxVWithEntry21_zero_one (q p px v21 k : ℂ) :
    laxVWithEntry21 q p px v21 k 0 1 = (px - Complex.I * k * p) / 8 :=
  laxVWithEntry21_def q p px v21 k ▸ Matrix.matrixTwo_zero_one _ _ _ _

@[simp, grind =] theorem laxVWithEntry21_one_zero (q p px v21 k : ℂ) :
    laxVWithEntry21 q p px v21 k 1 0 = v21 :=
  laxVWithEntry21_def q p px v21 k ▸ Matrix.matrixTwo_one_zero _ _ _ _

@[simp, grind =] theorem laxVWithEntry21_one_one (q p px v21 k : ℂ) :
    laxVWithEntry21 q p px v21 k 1 1 = -k ^ 2 / 2 + p * q / 8 :=
  laxVWithEntry21_def q p px v21 k ▸ Matrix.matrixTwo_one_one _ _ _ _

/-- Pointwise classical solution predicate on `Ω × I` for the complexified NLS system
`∂_t q = ∂_x^2 q + (1/4) q^2 p` and `∂_t p = -∂_x^2 p - (1/4) q p^2`. -/
def IsComplexNLSSolutionOn (q p : ℝ → ℝ → ℂ) (Ω I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℝ (fun y ↦ q y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ q y t)) x ∧
    DifferentiableAt ℝ (fun s ↦ q x s) t ∧ DifferentiableAt ℝ (fun y ↦ p y t) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ p y t)) x ∧ DifferentiableAt ℝ (fun s ↦ p x s) t ∧
    deriv (fun s ↦ q x s) t =
      deriv (deriv (fun y ↦ q y t)) x + (1 / 4 : ℂ) * (q x t) ^ 2 * p x t ∧
    deriv (fun s ↦ p x s) t =
      -deriv (deriv (fun y ↦ p y t)) x - (1 / 4 : ℂ) * q x t * (p x t) ^ 2

theorem isComplexNLSSolutionOn_def (q p : ℝ → ℝ → ℂ) (Ω I : Set ℝ) :
    IsComplexNLSSolutionOn q p Ω I =
      (∀ x ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (fun y ↦ q y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ q y t)) x ∧
        DifferentiableAt ℝ (fun s ↦ q x s) t ∧ DifferentiableAt ℝ (fun y ↦ p y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ p y t)) x ∧ DifferentiableAt ℝ (fun s ↦ p x s) t ∧
        deriv (fun s ↦ q x s) t =
          deriv (deriv (fun y ↦ q y t)) x + (1 / 4 : ℂ) * (q x t) ^ 2 * p x t ∧
        deriv (fun s ↦ p x s) t =
          -deriv (deriv (fun y ↦ p y t)) x - (1 / 4 : ℂ) * q x t * (p x t) ^ 2) := (rfl)

private lemma differentiableAt_ofReal_comp_iff {f : ℝ → ℝ} {x : ℝ} :
    DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x ↔ DifferentiableAt ℝ f x :=
  ⟨fun h ↦ Complex.reCLM.differentiableAt.comp x h,
   fun h ↦ Complex.ofRealCLM.differentiableAt.comp x h⟩

private lemma deriv_ofReal_comp {f : ℝ → ℝ} (x : ℝ) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases h : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h.hasDerivAt).deriv
  · have h' : ¬ DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x := by
      rwa [differentiableAt_ofReal_comp_iff]
    rw [deriv_zero_of_not_differentiableAt h', deriv_zero_of_not_differentiableAt h,
      Complex.ofReal_zero]

/-- Real-to-complex embedding bridge: every solution of the real-field NLS system
`IsRealNLSSolutionOn` solves `IsComplexNLSSolutionOn` after coercing `ℝ → ℂ`. -/
theorem IsRealNLSSolutionOn.toComplex {q p : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (h : IsRealNLSSolutionOn q p Ω I) :
    IsComplexNLSSolutionOn (fun x t ↦ (q x t : ℂ)) (fun x t ↦ (p x t : ℂ)) Ω I := by
  intro x hx t ht
  rcases (isRealNLSSolutionOn_def q p Ω I).mp h x hx t ht with
    ⟨hqx, hqxx, hqt, hpx, hpxx, hpt, hq_eq, hp_eq⟩
  have hqd : deriv (fun y ↦ (q y t : ℂ)) = fun y ↦ ((deriv (fun z ↦ q z t) y : ℝ) : ℂ) :=
    funext fun y ↦ deriv_ofReal_comp y
  have hpd : deriv (fun y ↦ (p y t : ℂ)) = fun y ↦ ((deriv (fun z ↦ p z t) y : ℝ) : ℂ) :=
    funext fun y ↦ deriv_ofReal_comp y
  refine ⟨differentiableAt_ofReal_comp_iff.mpr hqx,
    hqd ▸ differentiableAt_ofReal_comp_iff.mpr hqxx,
    differentiableAt_ofReal_comp_iff.mpr hqt, differentiableAt_ofReal_comp_iff.mpr hpx,
    hpd ▸ differentiableAt_ofReal_comp_iff.mpr hpxx,
    differentiableAt_ofReal_comp_iff.mpr hpt, ?_, ?_⟩
  · rw [deriv_ofReal_comp t, hqd, deriv_ofReal_comp x]
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div] using
      congrArg (fun r : ℝ ↦ (r : ℂ)) hq_eq
  · rw [deriv_ofReal_comp t, hpd, deriv_ofReal_comp x]
    simpa [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div] using congrArg (fun r : ℝ ↦ (r : ℂ)) hp_eq

/-- Algebraic zero-curvature identity for `laxU` and `laxV` (Eq. `(3.2)`):
`∂_t U + [U, V] - ∂_x V` depends solely on the NLS residuals and vanishes for all `k`. -/
theorem zeroCurvature_residual_formula (q p qx px qxx pxx qt pt k : ℂ) :
    Matrix.matrixTwo 0 (-pt / 8) qt 0 +
        Matrix.adCommutator (laxU q p k) (laxV q p qx px k) -
        Matrix.matrixTwo (-(px * q + p * qx) / 8) ((pxx - Complex.I * k * px) / 8)
          (qxx + Complex.I * k * qx) ((px * q + p * qx) / 8) =
      Matrix.matrixTwo 0 (-(pt + pxx + (1 / 4 : ℂ) * q * p ^ 2) / 8)
        (qt - qxx - (1 / 4 : ℂ) * q ^ 2 * p) 0 := by
  have hI : Complex.I ^ 2 + 1 = 0 := by simp [Complex.I_sq]
  rw [laxU_def, laxV_def, Matrix.adCommutator_matrixTwo, Matrix.matrixTwo_add,
    Matrix.matrixTwo_sub, Matrix.matrixTwo_inj]
  exact ⟨by ring, by linear_combination (k ^ 2 * p / 8) * hI,
    by linear_combination (k ^ 2 * q) * hI, by ring⟩

/-- Entrywise time derivative of `laxU (q x ·) (p x ·) k`. -/
theorem hasEntryDerivAt_laxU_time {q p : ℝ → ℝ → ℂ} {x t : ℝ} (k : ℂ)
    (hqt : DifferentiableAt ℝ (fun s ↦ q x s) t) (hpt : DifferentiableAt ℝ (fun s ↦ p x s) t) :
    Matrix.HasEntryDerivAt (fun s ↦ laxU (q x s) (p x s) k)
      (Matrix.matrixTwo 0 (-deriv (fun s ↦ p x s) t / 8) (deriv (fun s ↦ q x s) t) 0) t := by
  simp only [laxU_def]; rw [Matrix.hasEntryDerivAt_matrixTwo_iff]
  exact ⟨hasDerivAt_const t _, by simpa [neg_div] using hpt.hasDerivAt.neg.div_const (8 : ℂ),
    hqt.hasDerivAt, hasDerivAt_const t _⟩

/-- Entrywise spatial derivative of `laxV` along `(q · t, p · t)`. -/
theorem hasEntryDerivAt_laxV_space {q p : ℝ → ℝ → ℂ} {x t : ℝ} (k : ℂ)
    (hqx : DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hqxx : DifferentiableAt ℝ (deriv (fun y ↦ q y t)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hpxx : DifferentiableAt ℝ (deriv (fun y ↦ p y t)) x) :
    Matrix.HasEntryDerivAt
      (fun y ↦ laxV (q y t) (p y t) (deriv (fun z ↦ q z t) y) (deriv (fun z ↦ p z t) y) k)
      (Matrix.matrixTwo
        (-(deriv (fun y ↦ p y t) x * q x t + p x t * deriv (fun y ↦ q y t) x) / 8)
        ((deriv (deriv (fun y ↦ p y t)) x - Complex.I * k * deriv (fun y ↦ p y t) x) / 8)
        (deriv (deriv (fun y ↦ q y t)) x + Complex.I * k * deriv (fun y ↦ q y t) x)
        ((deriv (fun y ↦ p y t) x * q x t + p x t * deriv (fun y ↦ q y t) x) / 8)) x := by
  simp only [laxV_def]; rw [Matrix.hasEntryDerivAt_matrixTwo_iff]
  have hpq := hpx.hasDerivAt.mul hqx.hasDerivAt
  exact ⟨((hasDerivAt_const x (k ^ 2 / 2)).sub (hpq.div_const (8 : ℂ))).congr_deriv (by ring),
    by simpa using (hpxx.hasDerivAt.sub (hpx.hasDerivAt.const_mul (Complex.I * k))).div_const 8,
    hqxx.hasDerivAt.add (hqx.hasDerivAt.const_mul (Complex.I * k)),
    ((hasDerivAt_const x (-k ^ 2 / 2)).add (hpq.div_const (8 : ℂ))).congr_deriv (by ring)⟩

/-- Zero-curvature equivalence (Eq. `(3.2)`): `Matrix.IsZeroCurvatureAt` for `(laxU, laxV)` holds
for all `(x, t) ∈ Ω × I` and all `k ∈ ℂ` if and only if `(q, p)` solves `IsComplexNLSSolutionOn`.
-/
theorem isZeroCurvatureAt_laxUV_iff_complexNLS {q p : ℝ → ℝ → ℂ} {Ω I : Set ℝ}
    (hqx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hqxx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (fun y ↦ q y t)) x)
    (hqt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ q x s) t)
    (hpx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hpxx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (fun y ↦ p y t)) x)
    (hpt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ p x s) t) :
    (∀ x ∈ Ω, ∀ t ∈ I, ∀ k : ℂ,
      Matrix.IsZeroCurvatureAt (fun y s ↦ laxU (q y s) (p y s) k)
        (fun y s ↦ laxV (q y s) (p y s)
          (deriv (fun z ↦ q z s) y) (deriv (fun z ↦ p z s) y) k) x t) ↔
      IsComplexNLSSolutionOn q p Ω I := by
  have heq : ∀ x ∈ Ω, ∀ t ∈ I, ∀ k : ℂ,
      (Matrix.IsZeroCurvatureAt (fun y s ↦ laxU (q y s) (p y s) k)
        (fun y s ↦ laxV (q y s) (p y s)
          (deriv (fun z ↦ q z s) y) (deriv (fun z ↦ p z s) y) k) x t ↔
        deriv (fun s ↦ q x s) t =
          deriv (deriv (fun y ↦ q y t)) x + (1 / 4 : ℂ) * (q x t) ^ 2 * p x t ∧
        deriv (fun s ↦ p x s) t =
          -deriv (deriv (fun y ↦ p y t)) x - (1 / 4 : ℂ) * q x t * (p x t) ^ 2) := by
    intro x hx t ht k
    have hU := hasEntryDerivAt_laxU_time (q := q) (p := p) k (hqt x hx t ht) (hpt x hx t ht)
    have hV := hasEntryDerivAt_laxV_space (q := q) (p := p) k (hqx x hx t ht) (hqxx x hx t ht)
      (hpx x hx t ht) (hpxx x hx t ht)
    have hres := zeroCurvature_residual_formula (q x t) (p x t)
      (deriv (fun y ↦ q y t) x) (deriv (fun y ↦ p y t) x)
      (deriv (deriv (fun y ↦ q y t)) x) (deriv (deriv (fun y ↦ p y t)) x)
      (deriv (fun s ↦ q x s) t) (deriv (fun s ↦ p x s) t) k
    refine ⟨fun hzc ↦ ?_, fun ⟨hq_eq, hp_eq⟩ ↦ ?_⟩
    · have hsub := sub_eq_zero.mpr hzc.eq
      rw [hU.entrywiseDeriv_eq, hV.entrywiseDeriv_eq, hres,
        ← Matrix.matrixTwo_zero, Matrix.matrixTwo_inj] at hsub
      exact ⟨by linear_combination hsub.2.2.1, by linear_combination -8 * hsub.2.1⟩
    · refine Matrix.isZeroCurvatureAt_of_hasEntryDerivAt hU hV (sub_eq_zero.mp ?_)
      rw [hres, ← Matrix.matrixTwo_zero, Matrix.matrixTwo_inj]
      exact ⟨rfl, by linear_combination -(1 / 8 : ℂ) * hp_eq, by linear_combination hq_eq, rfl⟩
  exact ⟨fun hzc x hx t ht ↦ ⟨hqx x hx t ht, hqxx x hx t ht, hqt x hx t ht, hpx x hx t ht,
    hpxx x hx t ht, hpt x hx t ht, (heq x hx t ht 0).mp (hzc x hx t ht 0)⟩,
    fun hnls x hx t ht k ↦ (heq x hx t ht k).mpr
      ⟨(hnls x hx t ht).2.2.2.2.2.2.1, (hnls x hx t ht).2.2.2.2.2.2.2⟩⟩

/-- Uniqueness of the `(2,1)` entry of `V(k)`: whenever `p x t ≠ 0` and
`Matrix.IsZeroCurvatureAt` holds for `(laxU, laxVWithEntry21)`, the `(2,1)` entry `v21 x t`
must equal `∂_x q(x, t) + i k q(x, t)`. -/
theorem laxV_entry21_uniqueness {q p v21 : ℝ → ℝ → ℂ} {x t : ℝ} {k : ℂ}
    (hp_ne : p x t ≠ 0)
    (hqx : DifferentiableAt ℝ (fun y ↦ q y t) x) (hpx : DifferentiableAt ℝ (fun y ↦ p y t) x)
    (hzc : Matrix.IsZeroCurvatureAt (fun y s ↦ laxU (q y s) (p y s) k)
      (fun y s ↦ laxVWithEntry21 (q y s) (p y s) (deriv (fun z ↦ p z s) y) (v21 y s) k) x t) :
    v21 x t = deriv (fun y ↦ q y t) x + Complex.I * k * q x t := by
  simp only [laxU_def, laxVWithEntry21_def] at hzc
  rcases Matrix.isZeroCurvatureAt_matrixTwo_iff.mp hzc with ⟨_, _, ⟨h00, _, _, _⟩⟩
  rw [deriv_const] at h00
  have hpq : HasDerivAt (fun y ↦ k ^ 2 / 2 - p y t * q y t / 8)
      (-(deriv (fun y ↦ p y t) x * q x t + p x t * deriv (fun y ↦ q y t) x) / 8) x := by
    convert (hasDerivAt_const x (k ^ 2 / 2)).sub
      ((hpx.hasDerivAt.mul hqx.hasDerivAt).div_const (8 : ℂ)) using 1; ring
  rw [hpq.deriv] at h00
  have hprod : p x t * (deriv (fun y ↦ q y t) x + Complex.I * k * q x t - v21 x t) = 0 := by
    linear_combination 8 * h00
  linear_combination -(mul_eq_zero.mp hprod).resolve_left hp_ne

/-- Concrete global complex-NLS witness `(q, p) = (exp(-t/2), -2 exp(t/2))` showing that the
printed `(2,1)` entry `p' + i k p` of `V(k)` in Eq. `(3.1)` violates `Matrix.IsZeroCurvatureAt`
at `(k, x, t) = (1, 0, 0)`. -/
theorem printed_laxV_entry21_counterexample :
    let q : ℝ → ℝ → ℂ := fun _ t ↦ Complex.exp (-(t : ℂ) / 2)
    let p : ℝ → ℝ → ℂ := fun _ t ↦ -2 * Complex.exp ((t : ℂ) / 2)
    IsComplexNLSSolutionOn q p Set.univ Set.univ ∧
      ¬ Matrix.IsZeroCurvatureAt (fun y s ↦ laxU (q y s) (p y s) 1)
        (fun y s ↦ laxVWithEntry21 (q y s) (p y s) (deriv (fun z ↦ p z s) y)
          (deriv (fun z ↦ p z s) y + Complex.I * 1 * p y s) 1) 0 0 := by
  intro q p
  have hqt : ∀ x t : ℝ, HasDerivAt (fun s : ℝ ↦ q x s)
      (-(1 / 2 : ℂ) * Complex.exp (-(t : ℂ) / 2)) t := fun _ t ↦
    (hasDerivAt_cexp_real (((hasDerivAt_ofReal t).const_mul (-1 / 2 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring))).congr_deriv (by ring)
  have hpt : ∀ x t : ℝ, HasDerivAt (fun s : ℝ ↦ p x s) (-Complex.exp ((t : ℂ) / 2)) t :=
    fun _ t ↦ ((hasDerivAt_cexp_real ((hasDerivAt_ofReal t).div_const 2)).const_mul
      (-2 : ℂ)).congr_deriv (by ring)
  have hnls : IsComplexNLSSolutionOn q p Set.univ Set.univ := fun x _ t _ ↦ by
    have hexp : Complex.exp (-(t : ℂ) / 2) * Complex.exp ((t : ℂ) / 2) = 1 := by
      rw [← Complex.exp_add, show -(t : ℂ) / 2 + (t : ℂ) / 2 = 0 by ring, Complex.exp_zero]
    have hqd : deriv (fun y ↦ q y t) = fun _ ↦ (0 : ℂ) := funext fun _ ↦ deriv_const _ _
    have hpd : deriv (fun y ↦ p y t) = fun _ ↦ (0 : ℂ) := funext fun _ ↦ deriv_const _ _
    refine ⟨differentiableAt_const _, hqd ▸ differentiableAt_const _,
      (hqt x t).differentiableAt, differentiableAt_const _, hpd ▸ differentiableAt_const _,
      (hpt x t).differentiableAt, ?_, ?_⟩
    · rw [(hqt x t).deriv, hqd, deriv_const, zero_add]; dsimp [q, p]
      linear_combination (1 / 2 : ℂ) * Complex.exp (-(t : ℂ) / 2) * hexp
    · rw [(hpt x t).deriv, hpd, deriv_const, neg_zero, zero_sub]; dsimp [q, p]
      linear_combination Complex.exp ((t : ℂ) / 2) * hexp
  refine ⟨hnls, fun hzc ↦ ?_⟩
  have huniq := laxV_entry21_uniqueness (q := q) (p := p)
    (v21 := fun y s ↦ deriv (fun z ↦ p z s) y + Complex.I * 1 * p y s)
    (by simp [p]) (differentiableAt_const _) (differentiableAt_const _) hzc
  simp only [q, p, deriv_const, Complex.ofReal_zero, neg_zero, zero_div, Complex.exp_zero,
    mul_one, zero_add] at huniq
  exact (mul_ne_zero (by norm_num : (-3 : ℂ) ≠ 0) Complex.I_ne_zero) (by linear_combination huniq)

/-- Lax pair compatibility (Eqs. `(3.2)`–`(3.3)`): any $C^2$ fundamental matrix `P` with
`det (P x t) ≠ 0` solving `∂_x P = U P` and `∂_t P = V P` near `(x, t)` forces
`Matrix.IsZeroCurvatureAt U V x t`. -/
theorem lax_ode_pair_implies_isZeroCurvatureAt
    {U V P : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} {x t : ℝ}
    (hP : open scoped Matrix.Norms.Elementwise in ContDiffAt ℝ 2 (Function.uncurry P) (x, t))
    (hdet : (P x t).det ≠ 0)
    (hP_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      Matrix.HasEntryDerivAt (fun y ↦ P y p.2) (U p.1 p.2 * P p.1 p.2) p.1 ∧
        Matrix.HasEntryDerivAt (fun s ↦ P p.1 s) (V p.1 p.2 * P p.1 p.2) p.2)
    (hUt : ∀ i j, DifferentiableAt ℝ (fun s ↦ U x s i j) t)
    (hVx : ∀ i j, DifferentiableAt ℝ (fun y ↦ V y t i j) x) :
    Matrix.IsZeroCurvatureAt U V x t :=
  Matrix.isZeroCurvatureAt_of_fundamentalMatrix_det_ne_zero hP hdet hP_deriv hUt hVx

/-- Asymptotic free plane-wave solution `P_free(x, t) = exp(σ_z (k^2 t / 2 - i k x / 2)) T₀`
for `q = p = 0` (Section 3, lines 168–176). -/
noncomputable def freeLaxSolution (k : ℂ) (x t : ℝ) (T₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  diagExpSigmaZ (k ^ 2 * (t : ℂ) / 2 - Complex.I * k * (x : ℂ) / 2) * T₀

theorem freeLaxSolution_def (k : ℂ) (x t : ℝ) (T₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    freeLaxSolution k x t T₀ =
      diagExpSigmaZ (k ^ 2 * (t : ℂ) / 2 - Complex.I * k * (x : ℂ) / 2) * T₀ := (rfl)

@[simp] theorem det_freeLaxSolution (k : ℂ) (x t : ℝ) (T₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    (freeLaxSolution k x t T₀).det = T₀.det := by
  rw [freeLaxSolution_def, Matrix.det_mul, det_diagExpSigmaZ, one_mul]

/-- `freeLaxSolution` is $C^2$ in `(x, t)` under `Matrix.Norms.Elementwise`. -/
theorem freeLaxSolution_contDiffAt (k : ℂ) (T₀ : Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    open scoped Matrix.Norms.Elementwise in
    ContDiffAt ℝ 2 (Function.uncurry fun y s ↦ freeLaxSolution k y s T₀) (x, t) := by
  open scoped Matrix.Norms.Elementwise in
  have harg : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      k ^ 2 * (p.2 : ℂ) / 2 - Complex.I * k * (p.1 : ℂ) / 2) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).div_const 2).sub
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).div_const 2)
  refine contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦ ?_
  fin_cases i
  · change ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ freeLaxSolution k p.1 p.2 T₀ 0 j) (x, t)
    simp_rw [freeLaxSolution_def, Matrix.mul_apply, Fin.sum_univ_two, diagExpSigmaZ_zero_zero,
      diagExpSigmaZ_zero_one, zero_mul, add_zero]
    exact (harg.cexp.mul contDiff_const).contDiffAt
  · change ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ freeLaxSolution k p.1 p.2 T₀ 1 j) (x, t)
    simp_rw [freeLaxSolution_def, Matrix.mul_apply, Fin.sum_univ_two, diagExpSigmaZ_one_zero,
      diagExpSigmaZ_one_one, zero_mul, zero_add]
    exact (harg.neg.cexp.mul contDiff_const).contDiffAt

/-- `freeLaxSolution` solves `∂_x P = laxU 0 0 k * P` and `∂_t P = laxV 0 0 0 0 k * P`
entrywise at every `(x, t) : ℝ × ℝ`. -/
theorem freeLaxSolution_hasEntryDerivAt (k : ℂ) (x t : ℝ) (T₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.HasEntryDerivAt (fun y ↦ freeLaxSolution k y t T₀)
      (laxU 0 0 k * freeLaxSolution k x t T₀) x ∧
      Matrix.HasEntryDerivAt (fun s ↦ freeLaxSolution k x s T₀)
        (laxV 0 0 0 0 k * freeLaxSolution k x t T₀) t := by
  have hx : HasDerivAt (fun y : ℝ ↦ k ^ 2 * (t : ℂ) / 2 - Complex.I * k * (y : ℂ) / 2)
      (-Complex.I * k / 2) x :=
    (((hasDerivAt_ofReal x).const_mul (Complex.I * k)).div_const 2).const_sub
      (k ^ 2 * (t : ℂ) / 2) |>.congr_deriv (by ring)
  have ht : HasDerivAt (fun s : ℝ ↦ k ^ 2 * (s : ℂ) / 2 - Complex.I * k * (x : ℂ) / 2)
      (k ^ 2 / 2) t :=
    (((hasDerivAt_ofReal t).const_mul (k ^ 2)).div_const 2).sub_const
      (Complex.I * k * (x : ℂ) / 2) |>.congr_deriv (by ring)
  exact ⟨by simpa only [freeLaxSolution_def, laxU_zero_zero_eq_smul_pauliZ, Matrix.mul_zero,
      add_zero, Matrix.mul_assoc] using
    (diagExpSigmaZ_hasEntryDerivAt hx).mul (Matrix.HasEntryDerivAt.const T₀ x),
    by simpa only [freeLaxSolution_def, laxV_zero_zero_eq_smul_pauliZ, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc] using
    (diagExpSigmaZ_hasEntryDerivAt ht).mul (Matrix.HasEntryDerivAt.const T₀ t)⟩

/-- `freeLaxSolution` witnesses `Matrix.IsZeroCurvatureAt` for the free Lax pair
`(laxU 0 0 k, laxV 0 0 0 0 k)` via `lax_ode_pair_implies_isZeroCurvatureAt`. -/
theorem freeLaxSolution_isZeroCurvatureAt (k : ℂ) (x t : ℝ) :
    Matrix.IsZeroCurvatureAt (fun _ _ ↦ laxU 0 0 k) (fun _ _ ↦ laxV 0 0 0 0 k) x t :=
  lax_ode_pair_implies_isZeroCurvatureAt (freeLaxSolution_contDiffAt k 1 x t) (by simp)
    (Filter.Eventually.of_forall fun p ↦ freeLaxSolution_hasEntryDerivAt k p.1 p.2 1)
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)

end LaxPairZeroCurvature

/-! ### Scattering Matrix Time Evolution and Decaying-Potential Bridge -/

section ScatteringMatrix

/-- Time evolution `T(k, t) = exp(σ_z k^2 t / 2) T(k, 0) exp(-σ_z k^2 t / 2)` from Eq. `(3.4)`.
-/
noncomputable def evolveScatteringMatrix (k t : ℂ)
    (T₀ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagExpSigmaZ (k ^ 2 * t / 2) * T₀ * diagExpSigmaZ (-k ^ 2 * t / 2)

theorem evolveScatteringMatrix_def (k t : ℂ) (T₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    evolveScatteringMatrix k t T₀ =
      diagExpSigmaZ (k ^ 2 * t / 2) * T₀ * diagExpSigmaZ (-k ^ 2 * t / 2) := (rfl)

@[simp] theorem evolveScatteringMatrix_zero (k : ℂ) (T₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    evolveScatteringMatrix k 0 T₀ = T₀ := by simp [evolveScatteringMatrix_def]

theorem evolveScatteringMatrix_add (k t₁ t₂ : ℂ) (T₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    evolveScatteringMatrix k (t₁ + t₂) T₀ =
      evolveScatteringMatrix k t₁ (evolveScatteringMatrix k t₂ T₀) := by
  simp only [evolveScatteringMatrix_def]
  rw [show k ^ 2 * (t₁ + t₂) / 2 = k ^ 2 * t₁ / 2 + k ^ 2 * t₂ / 2 by ring,
    show -k ^ 2 * (t₁ + t₂) / 2 = -k ^ 2 * t₂ / 2 + -k ^ 2 * t₁ / 2 by ring,
    diagExpSigmaZ_add, diagExpSigmaZ_add]
  simp only [Matrix.mul_assoc]

/-- Entrywise time evolution of the scattering matrix (Section 3, line 176):
`a_±(k, t) = a_±(k, 0)`, `b(k, t) = exp(-k^2 t) b(k, 0)`, `b̃(k, t) = exp(k^2 t) b̃(k, 0)`. -/
theorem evolveScatteringMatrix_entries (k t a_plus b_tilde b a_minus : ℂ) :
    evolveScatteringMatrix k t (Matrix.matrixTwo a_plus b_tilde b a_minus) =
      Matrix.matrixTwo a_plus (Complex.exp (k ^ 2 * t) * b_tilde)
        (Complex.exp (-k ^ 2 * t) * b) a_minus := by
  rw [evolveScatteringMatrix_def, diagExpSigmaZ_def, diagExpSigmaZ_def, Matrix.matrixTwo_mul,
    Matrix.matrixTwo_mul, Matrix.matrixTwo_inj]
  have h0 : Complex.exp (k ^ 2 * t / 2) * Complex.exp (-k ^ 2 * t / 2) = 1 := by
    rw [← Complex.exp_add, show k ^ 2 * t / 2 + -k ^ 2 * t / 2 = 0 by ring, Complex.exp_zero]
  have hp : Complex.exp (k ^ 2 * t / 2) * Complex.exp (-(-k ^ 2 * t / 2)) =
      Complex.exp (k ^ 2 * t) := by rw [← Complex.exp_add]; congr 1; ring
  have hn : Complex.exp (-(k ^ 2 * t / 2)) * Complex.exp (-k ^ 2 * t / 2) =
      Complex.exp (-k ^ 2 * t) := by rw [← Complex.exp_add]; congr 1; ring
  exact ⟨by linear_combination a_plus * h0, by linear_combination b_tilde * hp,
    by linear_combination b * hn, by rw [show -(-k ^ 2 * t / 2) = k ^ 2 * t / 2 by ring,
      show -(k ^ 2 * t / 2) = -k ^ 2 * t / 2 by ring]; linear_combination a_minus * h0⟩

/-- Unimodularity preservation (line 177): `det T(k, t) = det T(k, 0) = a_+ a_- - b b̃`. -/
theorem det_evolveScatteringMatrix (k t a_plus b_tilde b a_minus : ℂ) :
    (evolveScatteringMatrix k t (Matrix.matrixTwo a_plus b_tilde b a_minus)).det =
      a_plus * a_minus - b * b_tilde := by
  rw [evolveScatteringMatrix_entries, Matrix.det_matrixTwo]
  have hexp : Complex.exp (k ^ 2 * t) * Complex.exp (-k ^ 2 * t) = 1 := by
    rw [← Complex.exp_add, show k ^ 2 * t + -k ^ 2 * t = 0 by ring, Complex.exp_zero]
  linear_combination -(b * b_tilde) * hexp

private lemma hasEntryDerivAt_diagExpSigmaZ_mul_smul_pauliZ
    {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ} {x : ℝ}
    (hΦ : Matrix.HasEntryDerivAt Φ ((-c • pauliZ) * Φ x) x) :
    Matrix.HasEntryDerivAt (fun y : ℝ ↦ diagExpSigmaZ (c * (y : ℂ)) * Φ y) 0 x := by
  refine ((diagExpSigmaZ_hasEntryDerivAt
    (((hasDerivAt_ofReal x).const_mul c).congr_deriv (mul_one c))).mul hΦ).congr_deriv ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, diagExpSigmaZ_comm_pauliZ,
    ← add_smul, add_neg_cancel, zero_smul]

/-- Gauge-stripping derivative identity in space: if `∂_x Φ = laxU 0 0 k * Φ` at `x`, then
`y ↦ diagExpSigmaZ (i k y / 2) * Φ y` has zero entrywise derivative at `x`. -/
theorem hasEntryDerivAt_diagExpSigmaZ_mul_eq_zero_of_laxU
    {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {k : ℂ} {x : ℝ}
    (hΦ : Matrix.HasEntryDerivAt Φ (laxU 0 0 k * Φ x) x) :
    Matrix.HasEntryDerivAt
      (fun y : ℝ ↦ diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * Φ y) 0 x := by
  rw [show (fun y : ℝ ↦ diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * Φ y) =
    fun y : ℝ ↦ diagExpSigmaZ ((Complex.I * k / 2) * (y : ℂ)) * Φ y from
      funext fun y ↦ by congr 2; ring]
  refine hasEntryDerivAt_diagExpSigmaZ_mul_smul_pauliZ ?_
  rwa [← show -Complex.I * k / 2 = -(Complex.I * k / 2) by ring, ← laxU_zero_zero_eq_smul_pauliZ]

/-- Gauge-stripping derivative identity in time: if `∂_t Φ = laxV 0 0 0 0 k * Φ` at `t`, then
`s ↦ diagExpSigmaZ (-k^2 s / 2) * Φ s` has zero entrywise derivative at `t`. -/
theorem hasEntryDerivAt_diagExpSigmaZ_mul_eq_zero_of_laxV
    {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {k : ℂ} {t : ℝ}
    (hΦ : Matrix.HasEntryDerivAt Φ (laxV 0 0 0 0 k * Φ t) t) :
    Matrix.HasEntryDerivAt
      (fun s : ℝ ↦ diagExpSigmaZ (-k ^ 2 * (s : ℂ) / 2) * Φ s) 0 t := by
  rw [show (fun s : ℝ ↦ diagExpSigmaZ (-k ^ 2 * (s : ℂ) / 2) * Φ s) =
    fun s : ℝ ↦ diagExpSigmaZ ((-k ^ 2 / 2) * (s : ℂ)) * Φ s from
      funext fun s ↦ by congr 2; ring]
  refine hasEntryDerivAt_diagExpSigmaZ_mul_smul_pauliZ ?_
  rwa [← show k ^ 2 / 2 = -(-k ^ 2 / 2) by ring, ← laxV_zero_zero_eq_smul_pauliZ]

/-- On any convex interval `s ⊆ ℝ` where `∂_x Φ = laxU 0 0 k * Φ`, the stripped curve
`y ↦ diagExpSigmaZ (i k y / 2) * Φ y` is constant. -/
theorem diagExpSigmaZ_mul_const_of_laxU_on {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (k : ℂ)
    (hΦ : ∀ y ∈ s, Matrix.HasEntryDerivAt Φ (laxU 0 0 k * Φ y) y)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) :
    diagExpSigmaZ (Complex.I * k * (y₁ : ℂ) / 2) * Φ y₁ =
      diagExpSigmaZ (Complex.I * k * (y₂ : ℂ) / 2) * Φ y₂ :=
  matrix_const_of_hasEntryDerivAt_zero_convex (Φ := fun y : ℝ ↦
    diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * Φ y)
    hs (fun y hy ↦ hasEntryDerivAt_diagExpSigmaZ_mul_eq_zero_of_laxU (hΦ y hy)) hy₁ hy₂

/-- On any convex interval `s ⊆ ℝ` where `∂_t Φ = laxV 0 0 0 0 k * Φ`, the stripped curve
`t ↦ diagExpSigmaZ (-k^2 t / 2) * Φ t` is constant. -/
theorem diagExpSigmaZ_mul_const_of_laxV_on {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (k : ℂ)
    (hΦ : ∀ t ∈ s, Matrix.HasEntryDerivAt Φ (laxV 0 0 0 0 k * Φ t) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    diagExpSigmaZ (-k ^ 2 * (t₁ : ℂ) / 2) * Φ t₁ =
      diagExpSigmaZ (-k ^ 2 * (t₂ : ℂ) / 2) * Φ t₂ :=
  matrix_const_of_hasEntryDerivAt_zero_convex (Φ := fun t : ℝ ↦
    diagExpSigmaZ (-k ^ 2 * (t : ℂ) / 2) * Φ t)
    hs (fun t ht ↦ hasEntryDerivAt_diagExpSigmaZ_mul_eq_zero_of_laxV (hΦ t ht)) ht₁ ht₂

private lemma freeLax_region_formula {Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} {Ω : Set ℝ}
    (hΩ : Convex ℝ Ω) (k : ℂ) {x₀ : ℝ} (hx₀ : x₀ ∈ Ω)
    (hΦx : ∀ x ∈ Ω, ∀ t : ℝ, Matrix.HasEntryDerivAt (fun y ↦ Φ y t) (laxU 0 0 k * Φ x t) x)
    (hΦt : ∀ x ∈ Ω, ∀ t : ℝ, Matrix.HasEntryDerivAt (fun s ↦ Φ x s) (laxV 0 0 0 0 k * Φ x t) t)
    {x : ℝ} (t : ℝ) (hx : x ∈ Ω) :
    Φ x t = diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) *
      diagExpSigmaZ (k ^ 2 * (t : ℂ) / 2) *
      (diagExpSigmaZ (Complex.I * k * (x₀ : ℂ) / 2) * Φ x₀ 0) := by
  have hx_eq := diagExpSigmaZ_mul_const_of_laxU_on hΩ k (fun y hy ↦ hΦx y hy t) hx hx₀
  have ht_eq := diagExpSigmaZ_mul_const_of_laxV_on convex_univ k (fun s _ ↦ hΦt x₀ hx₀ s)
    (Set.mem_univ t) (Set.mem_univ 0)
  simp only [Complex.ofReal_zero, mul_zero, zero_div, diagExpSigmaZ_zero, Matrix.one_mul] at ht_eq
  calc Φ x t = diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) *
          (diagExpSigmaZ (Complex.I * k * (x : ℂ) / 2) * Φ x t) := by
        rw [← Matrix.mul_assoc, show -Complex.I * k * (x : ℂ) / 2 =
          -(Complex.I * k * (x : ℂ) / 2) by ring, diagExpSigmaZ_neg_mul, Matrix.one_mul]
    _ = diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) *
          (diagExpSigmaZ (Complex.I * k * (x₀ : ℂ) / 2) *
            (diagExpSigmaZ (k ^ 2 * (t : ℂ) / 2) *
              (diagExpSigmaZ (-k ^ 2 * (t : ℂ) / 2) * Φ x₀ t))) := by
        rw [hx_eq, ← Matrix.mul_assoc (diagExpSigmaZ (k ^ 2 * (t : ℂ) / 2)),
          show -k ^ 2 * (t : ℂ) / 2 = -(k ^ 2 * (t : ℂ) / 2) by ring,
          diagExpSigmaZ_mul_neg, Matrix.one_mul]
    _ = _ := by
        rw [ht_eq, ← Matrix.mul_assoc (diagExpSigmaZ (Complex.I * k * (x₀ : ℂ) / 2)),
          ← diagExpSigmaZ_add, add_comm (Complex.I * k * (x₀ : ℂ) / 2), diagExpSigmaZ_add,
          Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Decaying-potential scattering bridge (`WhithamArxiv2.tex:168–176`, Eq. `(3.4)`):
deriving `T(k, t) = exp(σ_z k^2 t / 2) (C_+ C_-⁻¹) exp(-σ_z k^2 t / 2)` from free-region ODEs on
`(-∞, -R] × ℝ` and `[R, ∞) × ℝ`. -/
theorem decayingPotential_scattering_evolution {R : ℝ} (k : ℂ)
    {Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦx_left : ∀ x ≤ -R, ∀ t : ℝ,
      Matrix.HasEntryDerivAt (fun y ↦ Φ y t) (laxU 0 0 k * Φ x t) x)
    (hΦt_left : ∀ x ≤ -R, ∀ t : ℝ,
      Matrix.HasEntryDerivAt (fun s ↦ Φ x s) (laxV 0 0 0 0 k * Φ x t) t)
    (hΦx_right : ∀ x ≥ R, ∀ t : ℝ,
      Matrix.HasEntryDerivAt (fun y ↦ Φ y t) (laxU 0 0 k * Φ x t) x)
    (hΦt_right : ∀ x ≥ R, ∀ t : ℝ,
      Matrix.HasEntryDerivAt (fun s ↦ Φ x s) (laxV 0 0 0 0 k * Φ x t) t)
    (hdet : (Φ (-R) 0).det ≠ 0) :
    let C_minus := diagExpSigmaZ (Complex.I * k * ((-R : ℝ) : ℂ) / 2) * Φ (-R) 0
    let C_plus := diagExpSigmaZ (Complex.I * k * (R : ℂ) / 2) * Φ R 0
    let Ψ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun x t ↦ Φ x t * inv2x2 C_minus * diagExpSigmaZ (-k ^ 2 * (t : ℂ) / 2)
    C_minus.det ≠ 0 ∧
      (∀ x ≤ -R, ∀ t : ℝ, Ψ x t = diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2)) ∧
      (∀ x ≥ R, ∀ t : ℝ, Ψ x t = diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) *
        evolveScatteringMatrix k (t : ℂ) (C_plus * inv2x2 C_minus)) := by
  intro C_minus C_plus Ψ
  have hC_det : C_minus.det ≠ 0 := by
    dsimp [C_minus]; rwa [Matrix.det_mul, det_diagExpSigmaZ, one_mul]
  refine ⟨hC_det, fun x hx t ↦ ?_, fun x hx t ↦ ?_⟩
  · have hΦ_eq := freeLax_region_formula (convex_Iic (-R)) k (Set.mem_Iic.mpr le_rfl)
      hΦx_left hΦt_left t (Set.mem_Iic.mpr hx)
    dsimp [Ψ]; rw [hΦ_eq]
    rw [Matrix.mul_assoc (diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) *
        diagExpSigmaZ (k ^ 2 * (t : ℂ) / 2)), mul_inv2x2 hC_det, Matrix.mul_one,
      Matrix.mul_assoc, show -k ^ 2 * (t : ℂ) / 2 = -(k ^ 2 * (t : ℂ) / 2) by ring,
      diagExpSigmaZ_mul_neg, Matrix.mul_one]
  · have hΦ_eq := freeLax_region_formula (convex_Ici R) k (Set.mem_Ici.mpr le_rfl)
      hΦx_right hΦt_right t (Set.mem_Ici.mpr hx)
    dsimp [Ψ, evolveScatteringMatrix, C_plus]; rw [hΦ_eq]; simp only [Matrix.mul_assoc]

/-- Counterexample showing `WhithamArxiv2.tex:176`'s printed forward-time matrix
`exp(σ_z k^2 / t)` disagrees with `exp(σ_z k^2 t / 2)` at `k = 2, t = 2`. -/
theorem printed_line176_scattering_exp_counterexample :
    diagExpSigmaZ ((2 : ℂ) ^ 2 / 2) ≠ diagExpSigmaZ ((2 : ℂ) ^ 2 * 2 / 2) ∧
      diagExpSigmaZ ((2 : ℂ) ^ 2 / 2) * (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          diagExpSigmaZ (-(2 : ℂ) ^ 2 * 2 / 2) ≠
        evolveScatteringMatrix 2 2 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
    simp only [diagExpSigmaZ_zero_zero, show (2 : ℂ) ^ 2 / 2 = (2 : ℝ) by norm_num,
      show (2 : ℂ) ^ 2 * 2 / 2 = (4 : ℝ) by norm_num, Complex.exp_ofReal_re] at h00
    exact (Real.exp_lt_exp.mpr (by norm_num : (2 : ℝ) < 4)).ne h00
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
    simp only [evolveScatteringMatrix_def, Matrix.mul_one, ← diagExpSigmaZ_add,
      show (2 : ℂ) ^ 2 / 2 + -(2 : ℂ) ^ 2 * 2 / 2 = (-2 : ℝ) by norm_num,
      show (2 : ℂ) ^ 2 * 2 / 2 + -(2 : ℂ) ^ 2 * 2 / 2 = 0 by norm_num,
      diagExpSigmaZ_zero_zero, Complex.exp_zero, Complex.exp_ofReal_re, Complex.one_re] at h00
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)).ne h00

/-- Counterexample to line 177's printed `det T(k) = a_+ a_- + b b̃ = 1`: on the unimodular
matrix `T = matrixTwo 2 1 3 2`, `a_+ a_- + b b̃ = 7 ≠ 1`. -/
theorem printed_detT_sign_counterexample_unimodular (k t : ℂ) :
    let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.matrixTwo 2 1 3 2
    T.det = 1 ∧ (evolveScatteringMatrix k t T).det = 1 ∧
      T 0 0 * T 1 1 + T 1 0 * T 0 1 ≠ 1 := by
  intro T
  refine ⟨by dsimp [T]; rw [Matrix.det_matrixTwo]; norm_num,
    by dsimp [T]; rw [det_evolveScatteringMatrix]; norm_num, by simp [T]; norm_num⟩

end ScatteringMatrix

/-! ### Riemann–Hilbert Propagator, Jost Limits, and Jump Factorization -/

section RiemannHilbertPropagator

/-- Fundamental propagator `P(x, y) = Φ(x) Φ(y)⁻¹` built from a fundamental solution `Φ`
(Section 4, Eq. `(4.1)`). -/
noncomputable def laxPropagator (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x y : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Φ x * inv2x2 (Φ y)

theorem laxPropagator_def (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x y : ℝ) :
    laxPropagator Φ x y = Φ x * inv2x2 (Φ y) := (rfl)

@[simp] theorem det_laxPropagator (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x y : ℝ) :
    (laxPropagator Φ x y).det = (Φ x).det * ((Φ y).det)⁻¹ := by
  rw [laxPropagator_def, Matrix.det_mul, det_inv2x2]

/-- Repaired Eq. `(4.1)` diagonal boundary condition: `P(x, x) = 1` when `(Φ x).det ≠ 0`. -/
theorem laxPropagator_self {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ} (hdet : (Φ x).det ≠ 0) :
    laxPropagator Φ x x = 1 := by
  rw [laxPropagator_def, mul_inv2x2 hdet]

/-- Eq. `(4.1)` spatial ODE: if `∂_x Φ = A(x) Φ` at `x`, then `∂_x P(x, y) = A(x) P(x, y)`. -/
theorem laxPropagator_hasEntryDerivAt {A Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ} (y : ℝ)
    (hΦ : Matrix.HasEntryDerivAt Φ (A x * Φ x) x) :
    Matrix.HasEntryDerivAt (fun z ↦ laxPropagator Φ z y) (A x * laxPropagator Φ x y) x := by
  simp_rw [laxPropagator_def]
  simpa only [Matrix.mul_zero, add_zero, Matrix.mul_assoc] using
    hΦ.mul (Matrix.HasEntryDerivAt.const (inv2x2 (Φ y)) x)

/-- Uniqueness for `∂_x Ψ = A(x) Ψ` on any convex interval `s`: if `(Φ z).det ≠ 0` on `s`, then
every solution `Ψ` satisfies `Ψ x = laxPropagator Φ x y * Ψ y`. -/
theorem laxSolution_eq_laxPropagator_mul {A Φ Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ}
    (hs : Convex ℝ s)
    (hΦ : ∀ z ∈ s, Matrix.HasEntryDerivAt Φ (A z * Φ z) z)
    (hΨ : ∀ z ∈ s, Matrix.HasEntryDerivAt Ψ (A z * Ψ z) z)
    (hdet : ∀ z ∈ s, (Φ z).det ≠ 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    Ψ x = laxPropagator Φ x y * Ψ y := by
  have hconst := matrix_const_of_hasEntryDerivAt_zero_convex hs (fun z hz ↦
    ((hasEntryDerivAt_inv2x2 (hΦ z hz) (hdet z hz)).mul (hΨ z hz)).congr_deriv (by
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Φ z), mul_inv2x2 (hdet z hz), Matrix.one_mul, neg_add_cancel]))
    hx hy
  rw [← Matrix.one_mul (Ψ x), ← mul_inv2x2 (hdet x hx), Matrix.mul_assoc, hconst,
    ← Matrix.mul_assoc, laxPropagator_def]

/-- Traceless uniqueness corollary: `tr(A z) = 0` on `s` and `(Φ y).det ≠ 0` imply
`Ψ x = laxPropagator Φ x y * Ψ y`. -/
theorem laxSolution_eq_laxPropagator_mul_of_trace_zero {A Φ Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hΦ : ∀ z ∈ s, Matrix.HasEntryDerivAt Φ (A z * Φ z) z)
    (hΨ : ∀ z ∈ s, Matrix.HasEntryDerivAt Ψ (A z * Ψ z) z)
    (htr : ∀ z ∈ s, (A z).trace = 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hdet_y : (Φ y).det ≠ 0) :
    Ψ x = laxPropagator Φ x y * Ψ y :=
  laxSolution_eq_laxPropagator_mul hs hΦ hΨ
    (fun _ hz ↦ (det_eq_of_hasEntryDerivAt_trace_zero hs hΦ htr hz hy).symm ▸ hdet_y) hx hy

/-- Eq. `(4.2)` propagator group law: `P(x, y) P(y, z) = P(x, z)` whenever `(Φ y).det ≠ 0`. -/
theorem laxPropagator_group (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {x y z : ℝ}
    (hdet : (Φ y).det ≠ 0) :
    laxPropagator Φ x y * laxPropagator Φ y z = laxPropagator Φ x z := by
  rw [laxPropagator_def, laxPropagator_def, laxPropagator_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (inv2x2 (Φ y)), inv2x2_mul hdet, Matrix.one_mul]

private lemma inv2x2_mul_diagExp_of_const {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (k : ℂ)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.det ≠ 0) (hdet : ∀ y, (Φ y).det ≠ 0) {y : ℝ}
    (hconst : diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * Φ y = C) :
    inv2x2 (Φ y) * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2) = inv2x2 C := by
  have hneg : -Complex.I * k * (y : ℂ) / 2 = -(Complex.I * k * (y : ℂ) / 2) := by ring
  have hΦy : Φ y = diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2) * C := by
    rw [← hconst, ← Matrix.mul_assoc, hneg, diagExpSigmaZ_neg_mul, Matrix.one_mul]
  have hprod : (inv2x2 C * diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2)) * Φ y = 1 := by
    rw [hΦy, Matrix.mul_assoc, ← Matrix.mul_assoc (diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2)),
      hneg, diagExpSigmaZ_mul_neg, Matrix.one_mul, inv2x2_mul hC]
  have hinv : inv2x2 (Φ y) = inv2x2 C * diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) := by
    rw [← Matrix.one_mul (inv2x2 (Φ y)), ← hprod, Matrix.mul_assoc, mul_inv2x2 (hdet y),
      Matrix.mul_one]
  rw [hinv, Matrix.mul_assoc, hneg, diagExpSigmaZ_mul_neg, Matrix.mul_one]

private lemma jost_tendsto_on_ray {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (k : ℂ) {s : Set ℝ}
    (hs : Convex ℝ s) (hΦ_free : ∀ y ∈ s, Matrix.HasEntryDerivAt Φ (laxU 0 0 k * Φ y) y)
    (hdet : ∀ y, (Φ y).det ≠ 0) {r₀ : ℝ} (hr₀ : r₀ ∈ s) (x : ℝ) :
    let C := diagExpSigmaZ (Complex.I * k * (r₀ : ℂ) / 2) * Φ r₀
    (∀ y ∈ s, diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * Φ y = C) ∧
      (∀ y ∈ s, laxPropagator Φ x y * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2) =
        Φ x * inv2x2 C) := by
  intro C
  have hconst : ∀ y ∈ s, diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * Φ y = C := fun y hy ↦
    diagExpSigmaZ_mul_const_of_laxU_on hs k hΦ_free hy hr₀
  have hC_det : C.det ≠ 0 := by
    dsimp [C]; rw [Matrix.det_mul, det_diagExpSigmaZ, one_mul]; exact hdet r₀
  exact ⟨hconst, fun y hy ↦ by
    rw [laxPropagator_def, Matrix.mul_assoc,
      inv2x2_mul_diagExp_of_const k hC_det hdet (hconst y hy)]⟩

/-- Right Jost limit (Eq. `(4.4)`): for compactly supported potentials (`U y = laxU 0 0 k` for
`|y| ≥ R`), `diagExpSigmaZ (i k y / 2) * Φ y` is constant on `[max R 0, ∞)`, and
`P(x, y) diagExpSigmaZ (-i k y / 2)` is eventually constant and converges as `y → +∞`. -/
theorem laxPropagator_tendsto_jostPlus (R : ℝ) (k : ℂ)
    {U Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : ∀ y, Matrix.HasEntryDerivAt Φ (U y * Φ y) y)
    (hU_free : ∀ y, R ≤ |y| → U y = laxU 0 0 k)
    (hdet : ∀ y, (Φ y).det ≠ 0) (x : ℝ) :
    let R₀ := max R 0
    let C_plus := diagExpSigmaZ (Complex.I * k * (R₀ : ℂ) / 2) * Φ R₀
    (∀ y ≥ R₀, diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * Φ y = C_plus) ∧
      (∀ y ≥ R₀, laxPropagator Φ x y * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2) =
        Φ x * inv2x2 C_plus) ∧
      Filter.Tendsto
        (fun y ↦ laxPropagator Φ x y * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2))
        Filter.atTop (𝓝 (Φ x * inv2x2 C_plus)) := by
  intro R₀ C_plus
  rcases jost_tendsto_on_ray k (convex_Ici R₀) (fun y (hy : R₀ ≤ y) ↦ hU_free y (by
      rw [abs_of_nonneg (le_trans (le_max_right R 0) hy)]; exact le_trans (le_max_left R 0) hy) ▸
      hΦ y) hdet (Set.mem_Ici.mpr le_rfl) x with ⟨hconst, hev⟩
  exact ⟨hconst, hev, tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨R₀, fun y hy ↦ (hev y hy).symm⟩)⟩

/-- Left Jost limit (Eq. `(4.5)`): for compactly supported potentials (`U y = laxU 0 0 k` for
`|y| ≥ R`), `diagExpSigmaZ (i k y / 2) * Φ y` is constant on `(-∞, -max R 0]`, and
`P(x, y) diagExpSigmaZ (-i k y / 2)` is eventually constant and converges as `y → -∞`. -/
theorem laxPropagator_tendsto_jostMinus (R : ℝ) (k : ℂ)
    {U Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : ∀ y, Matrix.HasEntryDerivAt Φ (U y * Φ y) y)
    (hU_free : ∀ y, R ≤ |y| → U y = laxU 0 0 k)
    (hdet : ∀ y, (Φ y).det ≠ 0) (x : ℝ) :
    let R₀ := max R 0
    let C_minus := diagExpSigmaZ (Complex.I * k * ((-R₀ : ℝ) : ℂ) / 2) * Φ (-R₀)
    (∀ y ≤ -R₀, diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * Φ y = C_minus) ∧
      (∀ y ≤ -R₀, laxPropagator Φ x y * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2) =
        Φ x * inv2x2 C_minus) ∧
      Filter.Tendsto
        (fun y ↦ laxPropagator Φ x y * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2))
        Filter.atBot (𝓝 (Φ x * inv2x2 C_minus)) := by
  intro R₀ C_minus
  rcases jost_tendsto_on_ray k (convex_Iic (-R₀)) (fun y (hy : y ≤ -R₀) ↦ hU_free y (by
      rw [abs_of_nonpos (le_trans hy (neg_nonpos.mpr (le_max_right R 0)))]
      exact le_trans (le_max_left R 0) (le_neg.mp hy)) ▸ hΦ y)
    hdet (Set.mem_Iic.mpr le_rfl) x with ⟨hconst, hev⟩
  exact ⟨hconst, hev, tendsto_const_nhds.congr'
    (Filter.eventually_atBot.mpr ⟨-R₀, fun y hy ↦ (hev y hy).symm⟩)⟩

/-- Repaired scattering-matrix limit (Eq. `(4.3)`): for compactly supported potentials,
`diagExpSigmaZ (i k y / 2) * P(y, x) * diagExpSigmaZ (-i k x / 2)` is eventually constant and
converges to `T(k) = C_plus * inv2x2 C_minus` along `Filter.atTop ×ˢ Filter.atBot`. -/
theorem laxPropagator_tendsto_scatteringT (R : ℝ) (k : ℂ)
    {U Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : ∀ y, Matrix.HasEntryDerivAt Φ (U y * Φ y) y)
    (hU_free : ∀ y, R ≤ |y| → U y = laxU 0 0 k)
    (hdet : ∀ y, (Φ y).det ≠ 0) :
    let R₀ := max R 0
    let C_plus := diagExpSigmaZ (Complex.I * k * (R₀ : ℂ) / 2) * Φ R₀
    let C_minus := diagExpSigmaZ (Complex.I * k * ((-R₀ : ℝ) : ℂ) / 2) * Φ (-R₀)
    (∀ y ≥ R₀, ∀ x ≤ -R₀,
      diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * laxPropagator Φ y x *
          diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) =
        C_plus * inv2x2 C_minus) ∧
      Filter.Tendsto
        (fun p : ℝ × ℝ ↦ diagExpSigmaZ (Complex.I * k * (p.1 : ℂ) / 2) *
          laxPropagator Φ p.1 p.2 * diagExpSigmaZ (-Complex.I * k * (p.2 : ℂ) / 2))
        (Filter.atTop ×ˢ Filter.atBot) (𝓝 (C_plus * inv2x2 C_minus)) := by
  intro R₀ C_plus C_minus
  have hplus := (laxPropagator_tendsto_jostPlus R k hΦ hU_free hdet 0).1
  have hminus := (laxPropagator_tendsto_jostMinus R k hΦ hU_free hdet 0).1
  have hC_det : C_minus.det ≠ 0 := by
    dsimp [C_minus]; rw [Matrix.det_mul, det_diagExpSigmaZ, one_mul]; exact hdet (-R₀)
  have hconst_prod : ∀ y ≥ R₀, ∀ x ≤ -R₀,
      diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2) * laxPropagator Φ y x *
          diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) =
        C_plus * inv2x2 C_minus := fun y hy x hx ↦ by
    rw [laxPropagator_def, Matrix.mul_assoc, Matrix.mul_assoc,
      inv2x2_mul_diagExp_of_const k hC_det hdet (hminus x hx), ← Matrix.mul_assoc, hplus y hy]
  refine ⟨hconst_prod, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.tendsto_fst.eventually (Filter.eventually_atTop.mpr ⟨R₀, fun _ h ↦ h⟩),
    Filter.tendsto_snd.eventually (Filter.eventually_atBot.mpr ⟨-R₀, fun _ h ↦ h⟩)]
    with p hp1 hp2; exact (hconst_prod p.1 hp1 p.2 hp2).symm

/-- Eq. `(4.6)` Jost relation `P^-(x; k) = P^+(x; k) T(k)` derived directly from the Eq. `(4.2)`
group law `laxPropagator_group` by passing to the limit along `Filter.atTop ×ˢ Filter.atBot`. -/
theorem jostMinus_eq_jostPlus_mul_scatteringT_of_group
    {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (k : ℂ) (x : ℝ)
    {P_plus P_minus T : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ y, (Φ y).det ≠ 0)
    (h_plus : Filter.Tendsto
      (fun y ↦ laxPropagator Φ x y * diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2))
      Filter.atTop (𝓝 P_plus))
    (h_minus : Filter.Tendsto
      (fun z ↦ laxPropagator Φ x z * diagExpSigmaZ (-Complex.I * k * (z : ℂ) / 2))
      Filter.atBot (𝓝 P_minus))
    (h_T : Filter.Tendsto
      (fun p : ℝ × ℝ ↦ diagExpSigmaZ (Complex.I * k * (p.1 : ℂ) / 2) *
        laxPropagator Φ p.1 p.2 * diagExpSigmaZ (-Complex.I * k * (p.2 : ℂ) / 2))
      (Filter.atTop ×ˢ Filter.atBot) (𝓝 T)) :
    P_minus = P_plus * T := by
  refine tendsto_nhds_unique (h_minus.comp Filter.tendsto_snd)
    (((h_plus.comp Filter.tendsto_fst).mul h_T).congr fun p ↦ ?_)
  have hneg : -Complex.I * k * (p.1 : ℂ) / 2 = -(Complex.I * k * (p.1 : ℂ) / 2) := by ring
  simp only [Function.comp_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagExpSigmaZ (-Complex.I * k * (p.1 : ℂ) / 2)), hneg,
    diagExpSigmaZ_neg_mul, Matrix.one_mul, ← Matrix.mul_assoc (laxPropagator Φ x p.1),
    laxPropagator_group Φ (hdet p.1)]

private lemma hermiteStep_hasDerivAt (x : ℝ) :
    let φ : ℝ → ℝ := fun y ↦
      if y ≤ -1 then 0 else if 1 ≤ y then 1 else 3 * ((y + 1) / 2) ^ 2 - 2 * ((y + 1) / 2) ^ 3
    let φ' : ℝ → ℝ := fun y ↦
      if y ≤ -1 then 0 else if 1 ≤ y then 0 else (3 / 4) * (1 - y ^ 2)
    HasDerivAt φ (φ' x) x := by
  intro φ φ'
  let P : ℝ → ℝ := fun z ↦ 3 * ((z + 1) / 2) ^ 2 - 2 * ((z + 1) / 2) ^ 3
  have hpoly : ∀ y : ℝ, HasDerivAt P ((3 / 4) * (1 - y ^ 2)) y := fun y ↦
    let hu : HasDerivAt (fun z : ℝ ↦ (z + 1) / 2) (1 / 2) y := by
      simpa using ((hasDerivAt_id y).add_const (1 : ℝ)).div_const (2 : ℝ)
    (((hu.pow 2).const_mul 3).sub ((hu.pow 3).const_mul 2)).congr_deriv (by ring)
  have h0 : ∀ y ≤ -1, φ y = 0 := fun y hy ↦ by simp [φ, hy]
  have h1 : ∀ y, 1 ≤ y → φ y = 1 := fun y hy ↦ by
    simp [φ, not_le.mpr (by linarith : (-1 : ℝ) < y), hy]
  have hP : ∀ y, -1 < y → y < 1 → φ y = P y := fun y h1' h2' ↦ by
    simp [φ, not_le.mpr h1', not_le.mpr h2', P]
  rcases lt_trichotomy x (-1 : ℝ) with hx_lt | rfl | hx_gt
  · rw [show φ' x = 0 by simp [φ', hx_lt.le]]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hx_lt] with y hy; exact h0 y (Set.mem_Iio.mp hy).le)
  · rw [show φ' (-1) = 0 by simp [φ'], hasDerivAt_iff_tendsto_slope_left_right]
    refine ⟨tendsto_const_nhds.congr' ?_, ((by simpa using hpoly (-1) :
        HasDerivAt P 0 (-1)).tendsto_slope.mono_left (nhdsGT_le_nhdsNE (-1))).congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp [slope, h0 y (Set.mem_Iio.mp hy).le, h0 (-1) le_rfl]
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with y hy1 hy2
      simp [slope, show P (-1) = 0 by norm_num [P], h0 (-1) le_rfl, hP y hy1 hy2]
  · rcases lt_trichotomy x (1 : ℝ) with hx_lt1 | rfl | hx_gt1
    · rw [show φ' x = (3 / 4) * (1 - x ^ 2) by simp [φ', not_le.mpr hx_gt, not_le.mpr hx_lt1]]
      exact (hpoly x).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hx_gt hx_lt1] with y hy; exact hP y hy.1 hy.2)
    · rw [show φ' 1 = 0 by simp [φ'], hasDerivAt_iff_tendsto_slope_left_right]
      refine ⟨((by simpa using hpoly 1 : HasDerivAt P 0 1).tendsto_slope.mono_left
          (nhdsLT_le_nhdsNE 1)).congr' ?_, tendsto_const_nhds.congr' ?_⟩
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with y hy1 hy2
        simp [slope, show P 1 = 1 by norm_num [P], h1 1 le_rfl, hP y hy2 hy1]
      · filter_upwards [self_mem_nhdsWithin] with y hy
        simp [slope, h1 1 le_rfl, h1 y (Set.mem_Ioi.mp hy).le]
    · rw [show φ' x = 0 by simp [φ', not_le.mpr (by linarith : (-1 : ℝ) < x), hx_gt1.le]]
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hx_gt1] with y hy; exact h1 y (Set.mem_Ioi.mp hy).le)

/-- Non-trivial compactly supported potential witness for Eqs. `(4.1)`–`(4.6)`: using the smooth
Hermite transition `φ` supported in `[-1, 1]`, the potential `U y = laxU 0 p(y) k` is nonzero on
`(-1, 1)`, vanishes for `|y| ≥ 1`, and yields `T(k) = [[1, 1], [0, 1]] ≠ 1` with `det T(k) = 1`
and `P^-(x) = P^+(x) T(k)`. -/
theorem compactSupport_scattering_nontrivial_witness (k : ℂ) :
    let φ : ℝ → ℝ := fun y ↦
      if y ≤ -1 then 0 else if 1 ≤ y then 1 else 3 * ((y + 1) / 2) ^ 2 - 2 * ((y + 1) / 2) ^ 3
    let φ' : ℝ → ℝ := fun y ↦
      if y ≤ -1 then 0 else if 1 ≤ y then 0 else (3 / 4) * (1 - y ^ 2)
    let p : ℝ → ℂ := fun y ↦ -8 * Complex.exp (-Complex.I * k * (y : ℂ)) * (φ' y : ℂ)
    let U : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ laxU 0 (p y) k
    let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun y ↦ diagExpSigmaZ (-Complex.I * k * (y : ℂ) / 2) * Matrix.matrixTwo 1 (φ y : ℂ) 0 1
    let T := Matrix.matrixTwo (1 : ℂ) 1 0 1
    (∀ y, Matrix.HasEntryDerivAt Φ (U y * Φ y) y) ∧
      (∀ y, 1 ≤ |y| → U y = laxU 0 0 k) ∧
      (U 0 ≠ laxU 0 0 k) ∧
      (∀ y, (Φ y).det = 1) ∧
      T.det = 1 ∧ T ≠ 1 ∧
      Filter.Tendsto
        (fun q : ℝ × ℝ ↦ diagExpSigmaZ (Complex.I * k * (q.1 : ℂ) / 2) *
          laxPropagator Φ q.1 q.2 * diagExpSigmaZ (-Complex.I * k * (q.2 : ℂ) / 2))
        (Filter.atTop ×ˢ Filter.atBot) (𝓝 T) ∧
      (∀ x, Φ x = (Φ x * inv2x2 T) * T) := by
  intro φ φ' p U Φ T
  have hode : ∀ y, Matrix.HasEntryDerivAt Φ (U y * Φ y) y := fun y ↦ by
    have harg : HasDerivAt (fun z : ℝ ↦ -Complex.I * k * (z : ℂ) / 2) (-Complex.I * k / 2) y :=
      (((hasDerivAt_ofReal y).const_mul (-Complex.I * k)).div_const 2).congr_deriv (by ring)
    have hM : Matrix.HasEntryDerivAt (fun z ↦ Matrix.matrixTwo (1 : ℂ) (φ z : ℂ) 0 1)
        (Matrix.matrixTwo 0 (φ' y : ℂ) 0 0) y := by
      rw [Matrix.hasEntryDerivAt_matrixTwo_iff]
      exact ⟨hasDerivAt_const y 1, (hermiteStep_hasDerivAt y).ofReal_comp,
        hasDerivAt_const y 0, hasDerivAt_const y 1⟩
    refine ((diagExpSigmaZ_hasEntryDerivAt harg).mul hM).congr_deriv ?_
    have hUsplit : U y = laxU 0 0 k + Matrix.matrixTwo 0 (-p y / 8) 0 0 := by
      dsimp [U]; rw [laxU_def, laxU_def, Matrix.matrixTwo_add, Matrix.matrixTwo_inj]
      exact ⟨by ring, by ring, by ring, by ring⟩
    rw [hUsplit, Matrix.add_mul, ← laxU_zero_zero_eq_smul_pauliZ, Matrix.mul_assoc]
    congr 1; dsimp [Φ, p]
    rw [← Matrix.mul_assoc, diagExpSigmaZ_def, Matrix.matrixTwo_mul, Matrix.matrixTwo_mul,
      Matrix.matrixTwo_mul, Matrix.matrixTwo_inj]
    have hexp : Complex.exp (-Complex.I * k * (y : ℂ)) *
        Complex.exp (-(-Complex.I * k * (y : ℂ) / 2)) =
        Complex.exp (-Complex.I * k * (y : ℂ) / 2) := by rw [← Complex.exp_add]; congr 1; ring
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one, true_and, and_true]
    rw [← hexp]; ring
  have hsupp : ∀ y, 1 ≤ |y| → U y = laxU 0 0 k := fun y hy ↦ by
    have hφ' : φ' y = 0 := by
      rcases le_abs.mp hy with h | h
      · simp [φ', h, not_le.mpr (by linarith : (-1 : ℝ) < y)]
      · simp [φ', show y ≤ -1 by linarith]
    simp [U, p, hφ']
  have hU0 : U 0 ≠ laxU 0 0 k := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp only [U, p, φ', laxU_zero_one, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      mul_one, zero_div] at h01
    norm_num at h01
  have hdet : ∀ y, (Φ y).det = 1 := fun y ↦ by
    dsimp [Φ]; rw [Matrix.det_mul, det_diagExpSigmaZ, Matrix.det_matrixTwo]; norm_num
  have hT_det : T.det = 1 := by dsimp [T]; rw [Matrix.det_matrixTwo]; norm_num
  have hT_ne : T ≠ 1 := fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [T] at h01
  have hm : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have hCplus :
      diagExpSigmaZ (Complex.I * k * ((max (1 : ℝ) 0 : ℝ) : ℂ) / 2) * Φ (max 1 0) = T := by
    simp only [hm, Φ, T, show φ 1 = 1 by norm_num [φ], Complex.ofReal_one, ← Matrix.mul_assoc,
      ← diagExpSigmaZ_add]
    rw [show Complex.I * k * 1 / 2 + -Complex.I * k * 1 / 2 = 0 by ring,
      diagExpSigmaZ_zero, Matrix.one_mul]
  have hCminus : diagExpSigmaZ (Complex.I * k * ((-max (1 : ℝ) 0 : ℝ) : ℂ) / 2) *
      Φ (-max 1 0) = 1 := by
    simp only [hm, Φ, show φ (-1) = 0 by norm_num [φ], Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_zero, ← Matrix.mul_assoc, ← diagExpSigmaZ_add]
    rw [show Complex.I * k * (-1) / 2 + -Complex.I * k * (-1) / 2 = 0 by ring,
      diagExpSigmaZ_zero, Matrix.one_mul, Matrix.matrixTwo_one]
  have hTend := (laxPropagator_tendsto_scatteringT 1 k hode hsupp
    (fun y ↦ by rw [hdet y]; norm_num)).2
  rw [hCplus, hCminus, ← diagExpSigmaZ_zero, inv2x2_diagExpSigmaZ, neg_zero,
    diagExpSigmaZ_zero, Matrix.mul_one] at hTend
  exact ⟨hode, hsupp, hU0, hdet, hT_det, hT_ne, hTend, fun x ↦ by
    rw [Matrix.mul_assoc, inv2x2_mul (by rw [hT_det]; norm_num), Matrix.mul_one]⟩

/-- Riemann–Hilbert jump matrix `G` from Eq. `(4.8)` (consistent with `P^- = P^+ T`):
`[[1, b̃ / a_-], [-b / a_+, 1 / (a_+ a_-)]]`. -/
noncomputable def rhJumpG (a_plus a_minus b b_tilde : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo 1 (b_tilde / a_minus) (-b / a_plus) (1 / (a_plus * a_minus))

theorem rhJumpG_def (a_plus a_minus b b_tilde : ℂ) :
    rhJumpG a_plus a_minus b b_tilde =
      Matrix.matrixTwo 1 (b_tilde / a_minus) (-b / a_plus) (1 / (a_plus * a_minus)) := (rfl)

/-- Determinant of `rhJumpG` is `1` when `a_+ ≠ 0`, `a_- ≠ 0`, and `a_+ a_- - b b̃ = 1`. -/
theorem det_rhJumpG {a_plus a_minus b b_tilde : ℂ}
    (ha_plus : a_plus ≠ 0) (ha_minus : a_minus ≠ 0) (hdet : a_plus * a_minus - b * b_tilde = 1) :
    (rhJumpG a_plus a_minus b b_tilde).det = 1 := by
  rw [rhJumpG_def, Matrix.det_matrixTwo]; field_simp [ha_plus, ha_minus]; linear_combination -hdet

/-- Upper-half-plane analytic Riemann–Hilbert factor `G_+` from Eq. `(4.8)`. -/
noncomputable def rhFactorGPlus (P_plus P_minus : Matrix (Fin 2) (Fin 2) ℂ)
    (a_plus : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo (P_minus 0 0 / a_plus) (P_plus 0 1) (P_minus 1 0 / a_plus) (P_plus 1 1)

theorem rhFactorGPlus_def (P_plus P_minus : Matrix (Fin 2) (Fin 2) ℂ) (a_plus : ℂ) :
    rhFactorGPlus P_plus P_minus a_plus =
      Matrix.matrixTwo (P_minus 0 0 / a_plus) (P_plus 0 1)
        (P_minus 1 0 / a_plus) (P_plus 1 1) := (rfl)

/-- Lower-half-plane analytic Riemann–Hilbert factor `G_-` from Eq. `(4.8)`. -/
noncomputable def rhFactorGMinus (P_plus P_minus : Matrix (Fin 2) (Fin 2) ℂ)
    (a_minus : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo (P_plus 0 0) (P_minus 0 1 / a_minus) (P_plus 1 0) (P_minus 1 1 / a_minus)

theorem rhFactorGMinus_def (P_plus P_minus : Matrix (Fin 2) (Fin 2) ℂ) (a_minus : ℂ) :
    rhFactorGMinus P_plus P_minus a_minus =
      Matrix.matrixTwo (P_plus 0 0) (P_minus 0 1 / a_minus)
        (P_plus 1 0) (P_minus 1 1 / a_minus) := (rfl)

private lemma mul_matrixTwo_entries {A B : Matrix (Fin 2) (Fin 2) ℂ} {a b c d : ℂ}
    (h : B = A * Matrix.matrixTwo a b c d) :
    B 0 0 = A 0 0 * a + A 0 1 * c ∧ B 0 1 = A 0 0 * b + A 0 1 * d ∧
      B 1 0 = A 1 0 * a + A 1 1 * c ∧ B 1 1 = A 1 0 * b + A 1 1 * d := by
  have he (i j) : B i j = (A * Matrix.matrixTwo a b c d) i j := congrFun (congrFun h i) j
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [he, Matrix.mul_apply, Fin.sum_univ_two]

/-- Determinant of `rhFactorGPlus` equals `P_plus.det` when `P^- = P^+ T` and `a_+ ≠ 0`. -/
theorem det_rhFactorGPlus {P_plus P_minus : Matrix (Fin 2) (Fin 2) ℂ}
    {a_plus a_minus b b_tilde : ℂ} (ha_plus : a_plus ≠ 0)
    (hjost : P_minus = P_plus * Matrix.matrixTwo a_plus b_tilde b a_minus) :
    (rhFactorGPlus P_plus P_minus a_plus).det = P_plus.det := by
  rcases mul_matrixTwo_entries hjost with ⟨h00, _, h10, _⟩
  rw [rhFactorGPlus_def, Matrix.det_matrixTwo, h00, h10, Matrix.det_fin_two]
  field_simp [ha_plus]; ring

/-- Determinant of `rhFactorGMinus` equals `P_plus.det` when `P^- = P^+ T` and `a_- ≠ 0`. -/
theorem det_rhFactorGMinus {P_plus P_minus : Matrix (Fin 2) (Fin 2) ℂ}
    {a_plus a_minus b b_tilde : ℂ} (ha_minus : a_minus ≠ 0)
    (hjost : P_minus = P_plus * Matrix.matrixTwo a_plus b_tilde b a_minus) :
    (rhFactorGMinus P_plus P_minus a_minus).det = P_plus.det := by
  rcases mul_matrixTwo_entries hjost with ⟨_, h01, _, h11⟩
  rw [rhFactorGMinus_def, Matrix.det_matrixTwo, h01, h11, Matrix.det_fin_two]
  field_simp [ha_minus]; ring

/-- Riemann–Hilbert jump factorization (Eq. `(4.7)`): given `P^- = P^+ T` with `det T = 1`, we
have `G_- = G_+ G`. -/
theorem rhFactorization_identity {P_plus P_minus : Matrix (Fin 2) (Fin 2) ℂ}
    {a_plus a_minus b b_tilde : ℂ}
    (ha_plus : a_plus ≠ 0) (ha_minus : a_minus ≠ 0)
    (hdet : a_plus * a_minus - b * b_tilde = 1)
    (hjost : P_minus = P_plus * Matrix.matrixTwo a_plus b_tilde b a_minus) :
    rhFactorGMinus P_plus P_minus a_minus =
      rhFactorGPlus P_plus P_minus a_plus * rhJumpG a_plus a_minus b b_tilde := by
  rcases mul_matrixTwo_entries hjost with ⟨h00, h01, h10, h11⟩
  rw [rhFactorGMinus_def, rhFactorGPlus_def, rhJumpG_def, Matrix.matrixTwo_mul,
    Matrix.matrixTwo_inj]
  exact ⟨by rw [h00]; field_simp [ha_plus]; ring,
    by rw [h01, h00]; field_simp [ha_plus, ha_minus]; linear_combination P_plus 0 1 * hdet,
    by rw [h10]; field_simp [ha_plus]; ring,
    by rw [h11, h10]; field_simp [ha_plus, ha_minus]; linear_combination P_plus 1 1 * hdet⟩

/-- Any invertible matrix satisfying Eq. `(4.2)`'s group law `P * P = P` must equal `1`,
refuting Eq. `(4.1)`'s printed `diag(e^{ikx/2}, e^{-ikx/2})` at `k = 2, x = π`. -/
theorem printed_eq4_1_group_counterexample :
    (∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 → P * P = P → P = 1) ∧
      (diagExpSigmaZ (Complex.I * 2 * (Real.pi : ℂ) / 2)).det ≠ 0 ∧
      diagExpSigmaZ (Complex.I * 2 * (Real.pi : ℂ) / 2) ≠ 1 ∧
      diagExpSigmaZ (Complex.I * 2 * (Real.pi : ℂ) / 2) *
          diagExpSigmaZ (Complex.I * 2 * (Real.pi : ℂ) / 2) ≠
        diagExpSigmaZ (Complex.I * 2 * (Real.pi : ℂ) / 2) := by
  have hexp : Complex.I * 2 * (Real.pi : ℂ) / 2 = (Real.pi : ℂ) * Complex.I := by ring
  have hval : diagExpSigmaZ ((Real.pi : ℂ) * Complex.I) = -1 := by
    rw [diagExpSigmaZ_def, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
      ← Matrix.matrixTwo_one, Matrix.matrixTwo_neg, Matrix.matrixTwo_inj]; norm_num
  refine ⟨fun P hdet hidem ↦ ?_, by rw [det_diagExpSigmaZ]; norm_num, ?_, ?_⟩
  · nth_rw 1 [← Matrix.one_mul P, ← inv2x2_mul hdet]
    rw [Matrix.mul_assoc, hidem, inv2x2_mul hdet]
  · rw [hexp, hval]; intro h; have h00 := congrFun (congrFun h 0) 0; norm_num at h00
  · rw [hexp, hval]; intro h; have h00 := congrFun (congrFun h 0) 0; norm_num at h00

private lemma exp_real_mul_I_no_limit_atBot {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun x : ℝ ↦ Complex.exp ((c : ℂ) * Complex.I * (x : ℂ)))
      Filter.atBot (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hpos : 0 < |c| := abs_pos.mpr hc
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hseq : ∀ θ : ℝ, 0 ≤ θ → Filter.Tendsto
      (fun n : ℕ ↦ -((2 * (n : ℝ) * Real.pi + θ) / |c|)) Filter.atTop Filter.atBot :=
    fun θ hθ ↦ Filter.tendsto_atBot.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (-B * |c| / (2 * Real.pi))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h1 : -B * |c| < 2 * (n : ℝ) * Real.pi + θ := by
        linarith [(div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))]
      linarith [(lt_div_iff₀ hpos).mpr h1]
  have heval : ∀ (θ : ℝ) (hθ : 0 ≤ θ) (v : ℂ),
      Complex.exp ((θ : ℂ) * Complex.I) = v → Complex.exp (-((θ : ℂ) * Complex.I)) = v →
      Filter.Tendsto (fun _ : ℕ ↦ v) Filter.atTop (𝓝 L) := fun θ hθ v hv1 hv2 ↦
    (hL.comp (hseq θ hθ)).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rcases abs_choice c with hc_abs | hc_abs
      · rw [show (c : ℂ) * Complex.I * ((-((2 * (n : ℝ) * Real.pi + θ) / |c|) : ℝ) : ℂ) =
            -((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (θ : ℂ) * Complex.I) by
          rw [hc_abs]; push_cast; field_simp [hc0]]
        rw [Complex.exp_neg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
          one_pow, one_mul, ← Complex.exp_neg, hv2]
      · rw [show (c : ℂ) * Complex.I * ((-((2 * (n : ℝ) * Real.pi + θ) / |c|) : ℝ) : ℂ) =
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (θ : ℂ) * Complex.I by
          rw [hc_abs]; push_cast; field_simp [hc0]]
        rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul, hv1]
  have h1 := heval 0 le_rfl 1 (by simp) (by simp)
  have hneg1 := heval Real.pi Real.pi_pos.le (-1) Complex.exp_pi_mul_I
    (by rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one])
  exact absurd ((tendsto_nhds_unique tendsto_const_nhds h1).trans
    (tendsto_nhds_unique hneg1 tendsto_const_nhds)) (by norm_num)

/-- Counterexample to Eq. `(4.3)` (`WhithamArxiv2.tex:188–192`): on the genuine zero-potential
solution `q = p = 0` at `k = 1` (`Φ(x) = diagExpSigmaZ (-i x / 2)`), the printed left-sign error
`diag(e^{-ikx/2}, e^{ikx/2})` and the `L191` `e^{ikx/2}` typo fail to converge both along `x → -∞`
(at `y = 0`) and jointly along `(x, y) → (-∞, +∞)`, whereas the repaired expression equals `1`. -/
theorem printed_eq4_3_limit_counterexample :
    let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦ diagExpSigmaZ (-Complex.I * (x : ℂ) / 2)
    (∀ y, Matrix.HasEntryDerivAt Φ (laxU 0 0 1 * Φ y) y) ∧
      (∀ y, (Φ y).det = 1) ∧
      (¬ ∃ L : Matrix (Fin 2) (Fin 2) ℂ, Filter.Tendsto
        (fun x : ℝ ↦ diagExpSigmaZ (-Complex.I * (x : ℂ) / 2) * laxPropagator Φ x 0 *
          Matrix.matrixTwo (Complex.exp (-Complex.I * (0 : ℂ) / 2)) 0 0
            (Complex.exp (Complex.I * (x : ℂ) / 2)))
        Filter.atBot (𝓝 L)) ∧
      (¬ ∃ L : Matrix (Fin 2) (Fin 2) ℂ, Filter.Tendsto
        (fun x : ℝ ↦ diagExpSigmaZ (-Complex.I * (x : ℂ) / 2) * laxPropagator Φ x 0 *
          diagExpSigmaZ (-Complex.I * (0 : ℂ) / 2))
        Filter.atBot (𝓝 L)) ∧
      (¬ ∃ L : Matrix (Fin 2) (Fin 2) ℂ, Filter.Tendsto
        (fun x : ℝ ↦ diagExpSigmaZ (Complex.I * (x : ℂ) / 2) * laxPropagator Φ x 0 *
          Matrix.matrixTwo (Complex.exp (-Complex.I * (0 : ℂ) / 2)) 0 0
            (Complex.exp (Complex.I * (x : ℂ) / 2)))
        Filter.atBot (𝓝 L)) ∧
      (¬ ∃ L : Matrix (Fin 2) (Fin 2) ℂ, Filter.Tendsto
        (fun p : ℝ × ℝ ↦ diagExpSigmaZ (-Complex.I * (p.1 : ℂ) / 2) *
          laxPropagator Φ p.1 p.2 *
          Matrix.matrixTwo (Complex.exp (-Complex.I * (p.2 : ℂ) / 2)) 0 0
            (Complex.exp (Complex.I * (p.1 : ℂ) / 2)))
        (Filter.atBot ×ˢ Filter.atTop) (𝓝 L)) ∧
      (∀ y x : ℝ, diagExpSigmaZ (Complex.I * (y : ℂ) / 2) * laxPropagator Φ y x *
        diagExpSigmaZ (-Complex.I * (x : ℂ) / 2) = 1) := by
  intro Φ
  have hode : ∀ y, Matrix.HasEntryDerivAt Φ (laxU 0 0 1 * Φ y) y := fun y ↦ by
    have harg : HasDerivAt (fun z : ℝ ↦ -Complex.I * (z : ℂ) / 2) (-Complex.I / 2) y :=
      (((hasDerivAt_ofReal y).const_mul (-Complex.I)).div_const 2).congr_deriv (by ring)
    refine (diagExpSigmaZ_hasEntryDerivAt harg).congr_deriv ?_
    rw [laxU_zero_zero_eq_smul_pauliZ]; simp [Φ]
  have hP : ∀ x y : ℝ, laxPropagator Φ x y =
      diagExpSigmaZ (-Complex.I * (x : ℂ) / 2 + Complex.I * (y : ℂ) / 2) := fun x y ↦ by
    dsimp [Φ, laxPropagator]; rw [inv2x2_diagExpSigmaZ, ← diagExpSigmaZ_add]; congr 1; ring
  have hproj (i j : Fin 2) : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j :=
    (continuous_apply j).comp (continuous_apply i)
  have hno_neg1 := exp_real_mul_I_no_limit_atBot (c := -1) (by norm_num)
  have hno_half := exp_real_mul_I_no_limit_atBot (c := 1 / 2) (by norm_num)
  refine ⟨hode, fun y ↦ det_diagExpSigmaZ _, fun ⟨L, hL⟩ ↦ ?_, fun ⟨L, hL⟩ ↦ ?_,
    fun ⟨L, hL⟩ ↦ ?_, fun ⟨L, hL⟩ ↦ ?_, fun y x ↦ ?_⟩
  · refine hno_neg1 ⟨L 0 0, ((hproj 0 0).continuousAt.tendsto.comp hL).congr fun x ↦ by
      simp only [Function.comp_apply, hP x 0, diagExpSigmaZ_def, Matrix.matrixTwo_mul,
        Matrix.matrixTwo_zero_zero, mul_zero, zero_mul, add_zero, ← Complex.exp_add]
      congr 1; push_cast; ring⟩
  · refine hno_neg1 ⟨L 0 0, ((hproj 0 0).continuousAt.tendsto.comp hL).congr fun x ↦ by
      simp only [Function.comp_apply, hP x 0, ← diagExpSigmaZ_add, diagExpSigmaZ_zero_zero]
      congr 1; push_cast; ring⟩
  · refine hno_half ⟨L 1 1, ((hproj 1 1).continuousAt.tendsto.comp hL).congr fun x ↦ by
      simp only [Function.comp_apply, hP x 0, diagExpSigmaZ_def, Matrix.matrixTwo_mul,
        Matrix.matrixTwo_one_one, mul_zero, zero_mul, zero_add, ← Complex.exp_add]
      congr 1; push_cast; ring⟩
  · refine hno_neg1 ⟨L 0 0, (((hproj 0 0).continuousAt.tendsto.comp hL).comp
      (Filter.tendsto_id.prodMk Filter.tendsto_neg_atBot_atTop)).congr fun x ↦ by
        simp only [Function.comp_apply, id_eq, hP x (-x), diagExpSigmaZ_def, Matrix.matrixTwo_mul,
          Matrix.matrixTwo_zero_zero, mul_zero, zero_mul, add_zero, ← Complex.exp_add]
        congr 1; push_cast; ring⟩
  · rw [hP y x, ← diagExpSigmaZ_add, ← diagExpSigmaZ_add,
      show Complex.I * (y : ℂ) / 2 + (-Complex.I * (y : ℂ) / 2 + Complex.I * (x : ℂ) / 2) +
        -Complex.I * (x : ℂ) / 2 = 0 by ring, diagExpSigmaZ_zero]

/-- Counterexample showing Eq. `(4.8)`'s printed `+b / a_+` entry and Eq. `(4.6)`'s reversed
`P^+ = P^- T` fail `G_- = G_+ G` on the unimodular matrix `T = matrixTwo 2 1 3 2` (whereas
`rhFactorization_identity` holds with `-b / a_+` and `P^- = P^+ T`). -/
theorem printed_eq4_8_jumpG_sign_counterexample :
    let T := Matrix.matrixTwo (2 : ℂ) 1 3 2
    T.det = 1 ∧
      rhFactorGMinus 1 T 2 ≠ rhFactorGPlus 1 T 2 * Matrix.matrixTwo 1 (1 / 2) (3 / 2) (1 / 4) ∧
      rhFactorGMinus T 1 2 ≠ rhFactorGPlus T 1 2 * rhJumpG 2 2 3 1 ∧
      rhFactorGMinus 1 T 2 = rhFactorGPlus 1 T 2 * rhJumpG 2 2 3 1 := by
  intro T
  refine ⟨by dsimp [T]; rw [Matrix.det_matrixTwo]; norm_num, fun h ↦ ?_, fun h ↦ ?_,
    rhFactorization_identity (by norm_num) (by norm_num) (by norm_num) (Matrix.one_mul T).symm⟩
  · have h10 := congrFun (congrFun h 1) 0
    simp [T, rhFactorGMinus_def, rhFactorGPlus_def, Matrix.matrixTwo_mul] at h10
  · have h00 := congrFun (congrFun h 0) 0
    simp [T, rhFactorGMinus_def, rhFactorGPlus_def, rhJumpG_def, Matrix.matrixTwo_mul] at h00
    norm_num at h00

end RiemannHilbertPropagator

end Papers.arxiv_2307_09030
