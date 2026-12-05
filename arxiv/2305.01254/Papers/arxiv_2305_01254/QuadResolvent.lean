module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cheng, Tudor C. Ionescu,
   "Time-Domain Moment Matching for Second-Order Systems [Extended Version]", arXiv:2305.01254
   (v3), https://arxiv.org/abs/2305.01254. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2305_01254.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Quadratic Resolvent Derivatives and Second-Order Sylvester Solvability

Formalizes the quadratic resolvent calculus (Eq. (59)), unique solvability via triangularization
(Eqs. (62)–(63)), and companion linearization (Remark 1) for second-order Sylvester equations in
Section III-A/III-B and Appendices B–C of `arXiv:2305.01254v3`.

## Main declarations

- `Papers.«arxiv-2305.01254».deriv_quadPencil_apply`,
  `Papers.«arxiv-2305.01254».deriv_quadPencil`,
  `Papers.«arxiv-2305.01254».iteratedDeriv_two_quadPencil_apply`,
  `Papers.«arxiv-2305.01254».iteratedDeriv_two_quadPencil`,
  `Papers.«arxiv-2305.01254».contDiffAt_quadPencil_inv_apply`,
  `Papers.«arxiv-2305.01254».contDiffAt_linear_mul_quadResolvent_apply`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.contDiffAt_transferFun_of_notMem_poleSet`.
- `Papers.«arxiv-2305.01254».quadResolventDeriv`,
  `Papers.«arxiv-2305.01254».quadResolventDeriv_one`,
  `Papers.«arxiv-2305.01254».quadResolventDeriv_left_rec`,
  `Papers.«arxiv-2305.01254».quadResolventDeriv_right_rec`,
  `Papers.«arxiv-2305.01254».iteratedDeriv_linear_mul_quadResolvent`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.deriv_transferFun_apply`.
- `Papers.«arxiv-2305.01254».existsUnique_rightSecondOrderSylvester`,
  `Papers.«arxiv-2305.01254».dualRightSystem`,
  `Papers.«arxiv-2305.01254».existsUnique_leftSecondOrderSylvester`,
  `Papers.«arxiv-2305.01254».existsUnique_rightSecondOrderSylvester_real`,
  `Papers.«arxiv-2305.01254».existsUnique_leftSecondOrderSylvester_real`.
- `Papers.«arxiv-2305.01254».SecondOrderSystem.companionMatrix_sylvester_fromRows_iff`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.companionMatrix_sylvester_right_iff`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.companionMatrix_sylvester_fromCols_iff`,
  `Papers.«arxiv-2305.01254».SecondOrderSystem.companionMatrix_sylvester_left_iff`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section III-A/III-B and Appendices B–C (`lines 1683–2139`):
- Quadratic pencil and resolvent derivative recursions (`quadResolventDeriv`,
  `quadResolventDeriv_one`, `quadResolventDeriv_left_rec`, `quadResolventDeriv_right_rec`,
  `iteratedDeriv_linear_mul_quadResolvent`).
- Unique solvability of right and left second-order Sylvester equations without `IsUnit M`
  (`existsUnique_rightSecondOrderSylvester`, `existsUnique_leftSecondOrderSylvester`, and real
  variants), plus companion equivalence (`companionMatrix_sylvester_right_iff`,
  `companionMatrix_sylvester_left_iff`).

## Formalization notes

In `main_V05arXiv_ExtendedVersion.tex:420–421, 445–446`, Lemma 2 and Theorem 1 type `S, L, Q, R`
over `ℝ` alongside complex interpolation points `s_*, z_* ∈ ℂ \ Ω`. Both complex
(`existsUnique_rightSecondOrderSylvester`, `existsUnique_leftSecondOrderSylvester`) and real
(`existsUnique_rightSecondOrderSylvester_real`, `existsUnique_leftSecondOrderSylvester_real`)
Sylvester solvers are formalized here.
-/

public section

namespace Papers.arxiv_2305_01254

open scoped Matrix ContDiff Topology
/-! ### 1. Quadratic Pencil and Resolvent Higher-Derivative Identities -/

section QuadResolventDerivatives

/-- Entrywise first derivative of `Matrix.quadPencilEval M D K` (`\eqref{eq:dinvF}`). -/
theorem deriv_quadPencil_apply {n : Type*} (M D K : Matrix n n ℂ) (s : ℂ) (i j : n) :
    deriv (fun z : ℂ ↦ Matrix.quadPencilEval M D K z i j) s = (((2 : ℂ) • s • M + D) i j) := by
  rw [show (fun z : ℂ ↦ Matrix.quadPencilEval M D K z i j) =
      fun z : ℂ ↦ z ^ 2 * M i j + z * D i j + K i j
    from funext fun z ↦ Matrix.quadPencilEval_apply M D K z i j]
  have hd1 : HasDerivAt (fun z : ℂ ↦ z ^ 2 * M i j) (2 * s * M i j) s := by
    simpa [pow_one] using ((hasDerivAt_pow 2 s).mul_const (M i j))
  refine (((hd1.add ((hasDerivAt_id s).mul_const (D i j))).add_const (K i j)).congr_deriv ?_).deriv
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Matrix-level first derivative of `Matrix.quadPencilEval M D K` (`\eqref{eq:dinvF}`). -/
theorem deriv_quadPencil {n : Type*} (M D K : Matrix n n ℂ) (s : ℂ) :
    (Matrix.of fun i j ↦ deriv (fun z : ℂ ↦ Matrix.quadPencilEval M D K z i j) s) =
      (2 : ℂ) • s • M + D :=
  Matrix.ext fun i j ↦ deriv_quadPencil_apply M D K s i j

/-- Entrywise second derivative of `Matrix.quadPencilEval M D K` (`\eqref{eq:dinvF}`). -/
theorem iteratedDeriv_two_quadPencil_apply {n : Type*} (M D K : Matrix n n ℂ) (s : ℂ) (i j : n) :
    iteratedDeriv 2 (fun z : ℂ ↦ Matrix.quadPencilEval M D K z i j) s = (((2 : ℂ) • M) i j) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show (deriv fun w : ℂ ↦ Matrix.quadPencilEval M D K w i j) = fun z : ℂ ↦ 2 * M i j * z + D i j
      by ext z; rw [deriv_quadPencil_apply]; simp [Matrix.add_apply, Matrix.smul_apply]; ring]
  rw [(((hasDerivAt_id' s).const_mul (2 * M i j)).add_const (D i j)).deriv]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_one]

/-- Matrix-level second derivative of `Matrix.quadPencilEval M D K` (`\eqref{eq:dinvF}`). -/
theorem iteratedDeriv_two_quadPencil {n : Type*} (M D K : Matrix n n ℂ) (s : ℂ) :
    (Matrix.of fun i j ↦ iteratedDeriv 2 (fun z : ℂ ↦ Matrix.quadPencilEval M D K z i j) s) =
      (2 : ℂ) • M :=
  Matrix.ext fun i j ↦ iteratedDeriv_two_quadPencil_apply M D K s i j

private lemma iteratedDeriv_ge_three_quadPencil_apply {n : Type*} (M D K : Matrix n n ℂ) {m : ℕ}
    (hm : 3 ≤ m) (s : ℂ) (i j : n) :
    iteratedDeriv m (fun z : ℂ ↦ Matrix.quadPencilEval M D K z i j) s = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
  have h2 : (iteratedDeriv 2 fun z : ℂ ↦ Matrix.quadPencilEval M D K z i j) =
      fun _ ↦ ((2 : ℂ) • M) i j :=
    funext fun z ↦ iteratedDeriv_two_quadPencil_apply M D K z i j
  have h3 : (iteratedDeriv 3 fun z : ℂ ↦ Matrix.quadPencilEval M D K z i j) = 0 := by
    ext z; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2, deriv_const]; rfl
  induction d generalizing s with
  | zero => exact congrFun h3 s
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by omega, iteratedDeriv_succ,
      show (iteratedDeriv (d + 3) fun z : ℂ ↦ Matrix.quadPencilEval M D K z i j) = fun _ ↦ 0 from
        funext fun z ↦ ih z (by omega), deriv_const]

open scoped Matrix.Norms.Frobenius in
private noncomputable def matrixEntryCLM {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A : Matrix n n ℂ ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm _ _ _

section ResolventWithFintype

variable {n p q : Type*} [Fintype n] [DecidableEq n]

private lemma isOpen_isUnit_quadPencil (M D K : Matrix n n ℂ) :
    IsOpen {z : ℂ | IsUnit (Matrix.quadPencilEval M D K z)} := by
  have hcont : Continuous (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z).det) := by
    rw [show (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z).det) =
        fun z : ℂ ↦ (z ^ 2 • M + z • D + K).det by
      ext z; rw [Matrix.quadPencilEval_def]]
    fun_prop
  rw [show {z : ℂ | IsUnit (Matrix.quadPencilEval M D K z)} =
      (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z).det) ⁻¹' {0}ᶜ by
    ext z; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]]
  exact isOpen_compl_singleton.preimage hcont

/-- Entrywise smoothness of `(Matrix.quadPencilEval M D K z)⁻¹` at any regular point `s`. -/
theorem contDiffAt_quadPencil_inv_apply (M D K : Matrix n n ℂ) {s : ℂ}
    (hs : IsUnit (Matrix.quadPencilEval M D K s)) (i j : n) :
    ContDiffAt ℂ ⊤ (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z)⁻¹ i j) s := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨u, hu⟩ := hs
  have hquad : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ Matrix.quadPencilEval M D K z) s := by
    rw [show (fun z : ℂ ↦ Matrix.quadPencilEval M D K z) = fun z : ℂ ↦ z ^ 2 • M + z • D + K by
      ext z r c; simp [Matrix.quadPencilEval_apply]]
    exact (((contDiffAt_id.pow 2).smul contDiffAt_const).add
      (contDiffAt_id.smul contDiffAt_const)).add contDiffAt_const
  have hinv : ContDiffAt ℂ ⊤ Ring.inverse (Matrix.quadPencilEval M D K s) :=
    hu ▸ contDiffAt_ringInverse ℂ u
  refine ((matrixEntryCLM i j).contDiff.contDiffAt.comp s
    (hinv.comp s hquad)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  change (Matrix.quadPencilEval M D K z)⁻¹ i j = Ring.inverse (Matrix.quadPencilEval M D K z) i j
  rw [← Matrix.nonsing_inv_eq_ringInverse]

/-- Entrywise smoothness of `(Cp + z • Cv) * (Matrix.quadPencilEval M D K z)⁻¹` at a regular
point `s`. -/
lemma contDiffAt_linear_mul_quadResolvent_apply (M D K : Matrix n n ℂ)
    (Cp Cv : Matrix q n ℂ) {s : ℂ} (hs : IsUnit (Matrix.quadPencilEval M D K s)) (i : q) (c : n) :
    ContDiffAt ℂ ⊤ (fun z : ℂ ↦ ((Cp + z • Cv) * (Matrix.quadPencilEval M D K z)⁻¹) i c) s := by
  rw [show (fun z : ℂ ↦ ((Cp + z • Cv) * (Matrix.quadPencilEval M D K z)⁻¹) i c) =
      fun z : ℂ ↦ ∑ l : n, (Cp i l + z * Cv i l) * (Matrix.quadPencilEval M D K z)⁻¹ l c by
    ext z; simp [Matrix.mul_apply]]
  exact ContDiffAt.sum fun l _ ↦ (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).mul
    (contDiffAt_quadPencil_inv_apply M D K hs l c)

/-- Entrywise smoothness of `sys.transferFun` away from `sys.poleSet` (without `IsUnit sys.M`). -/
theorem SecondOrderSystem.contDiffAt_transferFun_of_notMem_poleSet
    (sys : SecondOrderSystem n p q ℂ) {s : ℂ} (hs : s ∉ sys.poleSet) (i : q) (j : p) :
    ContDiffAt ℂ ⊤ (fun z : ℂ ↦ sys.transferFun z i j) s := by
  have hQ := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs
  rw [show (fun z : ℂ ↦ sys.transferFun z i j) = fun z : ℂ ↦ ∑ c : n,
      ((sys.Cp + z • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹) i c * sys.B c j by
    ext z; simp [SecondOrderSystem.transferFun_apply, Matrix.mul_apply]]
  exact ContDiffAt.sum fun c _ ↦
    (contDiffAt_linear_mul_quadResolvent_apply sys.M sys.D sys.K sys.Cp sys.Cv hQ i c).mul
      contDiffAt_const

/-- Entrywise `k`-th iterated derivative matrix of `z ↦ (Matrix.quadPencilEval M D K z)⁻¹` at
`s : ℂ`. -/
noncomputable def quadResolventDeriv (M D K : Matrix n n ℂ) (k : ℕ) (s : ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ iteratedDeriv k (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z)⁻¹ i j) s

theorem quadResolventDeriv_def (M D K : Matrix n n ℂ) (k : ℕ) (s : ℂ) :
    quadResolventDeriv M D K k s =
      Matrix.of fun i j ↦
        iteratedDeriv k (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z)⁻¹ i j) s := by rfl

@[simp, grind =]
theorem quadResolventDeriv_apply (M D K : Matrix n n ℂ) (k : ℕ) (s : ℂ) (i j : n) :
    quadResolventDeriv M D K k s i j =
      iteratedDeriv k (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z)⁻¹ i j) s := by rfl

@[simp, grind =]
theorem quadResolventDeriv_zero (M D K : Matrix n n ℂ) (s : ℂ) :
    quadResolventDeriv M D K 0 s = (Matrix.quadPencilEval M D K s)⁻¹ := by ext i j; simp

/-- First derivative of `F(s) = (Matrix.quadPencilEval M D K s)⁻¹` (`\eqref{eq:dF(s)}`). -/
theorem quadResolventDeriv_one (M D K : Matrix n n ℂ) {s : ℂ}
    (hs : IsUnit (Matrix.quadPencilEval M D K s)) :
    quadResolventDeriv M D K 1 s =
      -(Matrix.quadPencilEval M D K s)⁻¹ * ((2 : ℂ) • s • M + D) *
        (Matrix.quadPencilEval M D K s)⁻¹ := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨u, hu⟩ := hs
  have hquad : HasDerivAt (fun z : ℂ ↦ Matrix.quadPencilEval M D K z) ((2 : ℂ) • s • M + D) s := by
    rw [show (fun z : ℂ ↦ Matrix.quadPencilEval M D K z) = fun z : ℂ ↦ z ^ 2 • M + z • D + K by
      ext z r c; simp [Matrix.quadPencilEval_apply]]
    exact ((((hasDerivAt_pow 2 s).smul_const M).add ((hasDerivAt_id s).smul_const D)).add_const
      K).congr_deriv (by ext r c; simp [Matrix.add_apply, Matrix.smul_apply, pow_one, mul_assoc])
  have hcomp := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq s hquad hu
  rw [show (Ring.inverse ∘ fun z : ℂ ↦ Matrix.quadPencilEval M D K z) =
      fun z : ℂ ↦ (Matrix.quadPencilEval M D K z)⁻¹ by
    ext z r c; change Ring.inverse (Matrix.quadPencilEval M D K z) r c = _
    rw [← Matrix.nonsing_inv_eq_ringInverse]] at hcomp
  have huinv : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = (Matrix.quadPencilEval M D K s)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hder : (-(ContinuousLinearMap.mulLeftRight ℂ (Matrix n n ℂ) (↑u⁻¹) (↑u⁻¹)))
      ((2 : ℂ) • s • M + D) =
      -(Matrix.quadPencilEval M D K s)⁻¹ * ((2 : ℂ) • s • M + D) *
        (Matrix.quadPencilEval M D K s)⁻¹ := by
    rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, huinv, Matrix.neg_mul, Matrix.neg_mul]
  ext i j; rw [quadResolventDeriv_apply, iteratedDeriv_one]
  exact ((matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt s (hcomp.congr_deriv hder)).deriv

private lemma choose_two_cast_complex (k : ℕ) : (k.choose 2 : ℂ) = ((k * (k - 1) : ℕ) : ℂ) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div (Even.two_dvd (Nat.even_mul_pred_self k)) (by norm_num)]
  simp

private lemma iteratedDeriv_quadPencil_mul_resolvent_apply (M D K : Matrix n n ℂ) {k : ℕ}
    (hk : 2 ≤ k) {s : ℂ} (hs : IsUnit (Matrix.quadPencilEval M D K s)) (i j : n) :
    (Matrix.quadPencilEval M D K s * quadResolventDeriv M D K k s +
      (k : ℂ) • (((2 : ℂ) • s • M + D) * quadResolventDeriv M D K (k - 1) s) +
      (((k * (k - 1) : ℕ) : ℂ) / 2) •
        (((2 : ℂ) • M) * quadResolventDeriv M D K (k - 2) s)) i j = 0 := by
  let c₀ : ℂ := (1 : Matrix n n ℂ) i j
  have hev : (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z *
      (Matrix.quadPencilEval M D K z)⁻¹) i j) =ᶠ[𝓝 s] fun _ ↦ c₀ :=
    Filter.eventually_of_mem ((isOpen_isUnit_quadPencil M D K).mem_nhds hs) fun z hz ↦ by
      change (Matrix.quadPencilEval M D K z * (Matrix.quadPencilEval M D K z)⁻¹) i j = c₀
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hz)]
  have hzero :
      iteratedDeriv k (fun z : ℂ ↦
        (Matrix.quadPencilEval M D K z * (Matrix.quadPencilEval M D K z)⁻¹) i j) s = 0 := by
    rw [hev.iteratedDeriv_eq]; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [iteratedDeriv_succ', deriv_const']; simp
  rw [show (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z * (Matrix.quadPencilEval M D K z)⁻¹) i j) =
      fun z : ℂ ↦ ∑ l : n, Matrix.quadPencilEval M D K z i l *
        (Matrix.quadPencilEval M D K z)⁻¹ l j from rfl] at hzero
  have hcdQ : ∀ l : n, ContDiffAt ℂ k (fun z : ℂ ↦ Matrix.quadPencilEval M D K z i l) s :=
    fun l ↦ by
      rw [show (fun z : ℂ ↦ Matrix.quadPencilEval M D K z i l) =
          fun z : ℂ ↦ z ^ 2 * M i l + z * D i l + K i l
        from funext fun z ↦ Matrix.quadPencilEval_apply M D K z i l]
      exact (((contDiffAt_id.pow 2).mul contDiffAt_const).add
        (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const
  have hcdF : ∀ l : n, ContDiffAt ℂ k (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z)⁻¹ l j) s :=
    fun l ↦ (contDiffAt_quadPencil_inv_apply M D K hs l j).of_le le_top
  rw [iteratedDeriv_fun_sum fun l _ ↦ (hcdQ l).mul (hcdF l)] at hzero
  have hterm : ∀ l : n,
      iteratedDeriv k (fun z : ℂ ↦
          Matrix.quadPencilEval M D K z i l * (Matrix.quadPencilEval M D K z)⁻¹ l j) s =
        Matrix.quadPencilEval M D K s i l * quadResolventDeriv M D K k s l j +
        (k : ℂ) * (((2 : ℂ) • s • M + D) i l * quadResolventDeriv M D K (k - 1) s l j) +
        (((k * (k - 1) : ℕ) : ℂ) / 2) *
          (((2 : ℂ) • M) i l * quadResolventDeriv M D K (k - 2) s l j) := fun l ↦ by
    have hmul := iteratedDeriv_mul (hcdQ l) (hcdF l)
    change iteratedDeriv k (fun z : ℂ ↦
        Matrix.quadPencilEval M D K z i l * (Matrix.quadPencilEval M D K z)⁻¹ l j) s = _
      at hmul
    rw [hmul]; obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero fun x (_ : x ∈ Finset.range m) ↦ by
        rw [iteratedDeriv_ge_three_quadPencil_apply M D K (by omega) s i l, mul_zero, zero_mul],
      zero_add, Nat.choose_zero_right, Nat.choose_one_right, choose_two_cast_complex,
      iteratedDeriv_zero, iteratedDeriv_one, deriv_quadPencil_apply,
      iteratedDeriv_two_quadPencil_apply]
    simp only [Nat.cast_one, one_mul, Nat.sub_zero, Nat.add_sub_cancel_right,
      show m + 2 - 1 = m + 1 by omega, quadResolventDeriv_apply, mul_assoc]; ring
  simp_rw [hterm] at hzero
  rw [← hzero, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]

/-- Higher-order left recursion (`k ≥ 2`) for `F(s) = (Matrix.quadPencilEval M D K s)⁻¹`
(`\eqref{eq:dkF(s)}`). -/
theorem quadResolventDeriv_left_rec (M D K : Matrix n n ℂ) {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : IsUnit (Matrix.quadPencilEval M D K s)) :
    quadResolventDeriv M D K k s =
      -(k : ℂ) • ((Matrix.quadPencilEval M D K s)⁻¹ * ((2 : ℂ) • s • M + D) *
          quadResolventDeriv M D K (k - 1) s) -
      (((k * (k - 1) : ℕ) / 2 : ℂ)) •
        ((Matrix.quadPencilEval M D K s)⁻¹ * ((2 : ℂ) • M) *
          quadResolventDeriv M D K (k - 2) s) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hs
  have hmul := congrArg ((Matrix.quadPencilEval M D K s)⁻¹ * ·)
    (show _ = (0 : Matrix n n ℂ) from
      Matrix.ext (iteratedDeriv_quadPencil_mul_resolvent_apply M D K hk hs))
  rw [Matrix.mul_zero, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc] at hmul
  rw [neg_smul, sub_eq_add_neg]
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; convert hmul using 1; abel)

/-- Transposition commutes with `quadResolventDeriv`. -/
lemma quadResolventDeriv_transpose (M D K : Matrix n n ℂ) (k : ℕ) (s : ℂ) :
    quadResolventDeriv Mᵀ Dᵀ Kᵀ k s = (quadResolventDeriv M D K k s)ᵀ := by
  ext i j; simp only [quadResolventDeriv_apply, Matrix.transpose_apply]; congr 1; ext z
  rw [show Matrix.quadPencilEval Mᵀ Dᵀ Kᵀ z = (Matrix.quadPencilEval M D K z)ᵀ by
      ext r c; simp [Matrix.quadPencilEval_apply],
    ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]

/-- Higher-order right recursion (`k ≥ 2`) for `F(s) = (Matrix.quadPencilEval M D K s)⁻¹`
(`\eqref{eq:dkF(s)2}`). -/
theorem quadResolventDeriv_right_rec (M D K : Matrix n n ℂ) {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : IsUnit (Matrix.quadPencilEval M D K s)) :
    quadResolventDeriv M D K k s =
      -(k : ℂ) • (quadResolventDeriv M D K (k - 1) s * ((2 : ℂ) • s • M + D) *
          (Matrix.quadPencilEval M D K s)⁻¹) -
      (((k * (k - 1) : ℕ) / 2 : ℂ)) •
        (quadResolventDeriv M D K (k - 2) s * ((2 : ℂ) • M) *
          (Matrix.quadPencilEval M D K s)⁻¹) := by
  have hpen_s : Matrix.quadPencilEval Mᵀ Dᵀ Kᵀ s = (Matrix.quadPencilEval M D K s)ᵀ := by
    ext i j; simp [Matrix.quadPencilEval_apply]
  have hsT : IsUnit (Matrix.quadPencilEval Mᵀ Dᵀ Kᵀ s) := by
    rwa [hpen_s, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  have hrecT := congrArg Matrix.transpose (quadResolventDeriv_left_rec Mᵀ Dᵀ Kᵀ hk hsT)
  rw [quadResolventDeriv_transpose, Matrix.transpose_transpose, quadResolventDeriv_transpose,
    quadResolventDeriv_transpose, hpen_s, ← Matrix.transpose_nonsing_inv] at hrecT
  have hlinT : ((2 : ℂ) • s • Mᵀ + Dᵀ)ᵀ = (2 : ℂ) • s • M + D := by ext i j; simp
  have h2MT : ((2 : ℂ) • Mᵀ)ᵀ = (2 : ℂ) • M := by ext i j; simp
  rw [hrecT]; simp only [Matrix.transpose_sub, Matrix.transpose_smul, neg_smul,
    Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, hlinT, h2MT,
    Matrix.mul_assoc]

/-- Leibniz formula for the `k`-th derivative (`k ≥ 1`) of
`(Cp + z • Cv) * (Matrix.quadPencilEval M D K z)⁻¹` (`\eqref{eq:dkCF(s)}`). -/
theorem iteratedDeriv_linear_mul_quadResolvent (M D K : Matrix n n ℂ) (Cp Cv : Matrix q n ℂ)
    {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : IsUnit (Matrix.quadPencilEval M D K s)) :
    (Matrix.of fun i j ↦
      iteratedDeriv k
        (fun z : ℂ ↦ ((Cp + z • Cv) * (Matrix.quadPencilEval M D K z)⁻¹) i j) s) =
      (k : ℂ) • (Cv * quadResolventDeriv M D K (k - 1) s) +
        (Cp + s • Cv) * quadResolventDeriv M D K k s := by
  ext i j; simp only [Matrix.of_apply]
  rw [show (fun z : ℂ ↦ ((Cp + z • Cv) * (Matrix.quadPencilEval M D K z)⁻¹) i j) =
      fun z : ℂ ↦ ∑ l : n, (Cp i l + z * Cv i l) * (Matrix.quadPencilEval M D K z)⁻¹ l j by
    ext z; simp [Matrix.mul_apply]]
  have hcdL : ∀ l : n, ContDiffAt ℂ k (fun z : ℂ ↦ Cp i l + z * Cv i l) s := fun _ ↦
    contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  have hcdF : ∀ l : n, ContDiffAt ℂ k (fun z : ℂ ↦ (Matrix.quadPencilEval M D K z)⁻¹ l j) s :=
    fun l ↦ (contDiffAt_quadPencil_inv_apply M D K hs l j).of_le le_top
  rw [iteratedDeriv_fun_sum fun l _ ↦ (hcdL l).mul (hcdF l)]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hterm : ∀ l : n,
      iteratedDeriv (m + 1)
          (fun z : ℂ ↦ (Cp i l + z * Cv i l) * (Matrix.quadPencilEval M D K z)⁻¹ l j) s =
        ((m + 1 : ℕ) : ℂ) * (Cv i l * quadResolventDeriv M D K m s l j) +
          (Cp i l + s * Cv i l) * quadResolventDeriv M D K (m + 1) s l j := fun l ↦ by
    have hmul := iteratedDeriv_mul (hcdL l) (hcdF l)
    change iteratedDeriv (m + 1)
      (fun z : ℂ ↦ (Cp i l + z * Cv i l) * (Matrix.quadPencilEval M D K z)⁻¹ l j) s = _ at hmul
    have hd1_fn : (deriv fun z : ℂ ↦ Cp i l + z * Cv i l) = fun _ ↦ Cv i l := funext fun z ↦
      ((hasDerivAt_const z (Cp i l)).add ((hasDerivAt_id z).mul_const (Cv i l))).deriv.trans
        (by ring)
    rw [hmul, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero fun x (_ : x ∈ Finset.range m) ↦ by
        rw [show x + 2 = (x + 1) + 1 by omega, iteratedDeriv_succ', hd1_fn, iteratedDeriv_const]
        simp,
      zero_add, Nat.choose_zero_right, Nat.choose_one_right, iteratedDeriv_zero,
      iteratedDeriv_one, hd1_fn]
    simp only [Nat.cast_one, one_mul, Nat.sub_zero, Nat.add_sub_cancel_right,
      quadResolventDeriv_apply]; ring
  simp_rw [hterm]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]

/-- Entrywise first derivative of `sys.transferFun` away from `sys.poleSet`. -/
theorem SecondOrderSystem.deriv_transferFun_apply (sys : SecondOrderSystem n p q ℂ) {s : ℂ}
    (hs : s ∉ sys.poleSet) (i : q) (j : p) :
    deriv (fun z : ℂ ↦ sys.transferFun z i j) s =
      ((sys.Cv * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ -
        (sys.Cp + s • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ *
          ((2 : ℂ) • s • sys.M + sys.D) *
          (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹) * sys.B) i j := by
  have hQ := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs
  rw [← iteratedDeriv_one, show (fun z : ℂ ↦ sys.transferFun z i j) = fun z : ℂ ↦ ∑ c : n,
      ((sys.Cp + z • sys.Cv) * (Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹) i c * sys.B c j by
    ext z; simp [SecondOrderSystem.transferFun_apply, Matrix.mul_apply],
    iteratedDeriv_fun_sum fun c _ ↦
      ((contDiffAt_linear_mul_quadResolvent_apply sys.M sys.D sys.K sys.Cp sys.Cv hQ i c).of_le
        le_top).mul contDiffAt_const]
  have hlin := iteratedDeriv_linear_mul_quadResolvent sys.M sys.D sys.K sys.Cp sys.Cv le_rfl hQ
  rw [Nat.sub_self, quadResolventDeriv_zero, quadResolventDeriv_one _ _ _ hQ, Nat.cast_one,
    one_smul] at hlin
  simp only [Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc] at hlin
  rw [← hlin, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun c _ ↦ iteratedDeriv_mul_const_field _ _

end ResolventWithFintype

end QuadResolventDerivatives

/-! ### 2. Unique Solvability and Companion Equivalence for Second-Order Sylvester Equations -/

section SecondOrderSylvesterSolvability

/-- **Unique solvability of the right second-order Sylvester equation (`\eqref{eq:Sylv1}`)**
without requiring `IsUnit sys.M`. -/
theorem existsUnique_rightSecondOrderSylvester {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν] (sys : SecondOrderSystem n p q ℂ) (S : Matrix ν ν ℂ)
    (L : Matrix p ν ℂ) (hdisj : Disjoint (matrixSpectrum S) sys.poleSet) :
    ∃! PiMat : Matrix n ν ℂ, sys.IsRightSecondOrderSylvester S L PiMat := by
  let φ : Matrix n ν ℂ →ₗ[ℂ] Matrix n ν ℂ :=
    { toFun := fun X ↦ sys.M * X * S ^ 2 + sys.D * X * S + sys.K * X
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro X hX; by_contra hX_ne
    have hφX : sys.M * X * S ^ 2 + sys.D * X * S + sys.K * X = 0 := hX
    let U : Submodule ℂ (ν → ℂ) :=
      { carrier := {v : ν → ℂ | ∀ m : ℕ, X *ᵥ ((S ^ m) *ᵥ v) = 0}, zero_mem' := fun _ ↦ by simp
        add_mem' := fun hu hw m ↦ by rw [Matrix.mulVec_add, Matrix.mulVec_add, hu m, hw m, add_zero]
        smul_mem' := fun c u hu m ↦ by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hu m, smul_zero] }
    have hU_inv : ∀ u ∈ U, S *ᵥ u ∈ U := fun u hu m ↦ by
      rw [Matrix.mulVec_mulVec u (S ^ m) S, ← pow_succ]; exact hu (m + 1)
    obtain ⟨i₀, j₀, hXij⟩ : ∃ (i : n) (j : ν), X i j ≠ 0 := by
      by_contra hall; push Not at hall; exact hX_ne (Matrix.ext hall)
    have hnot_mem : Pi.single j₀ (1 : ℂ) ∉ U := fun hmem ↦ hXij <| by
      have h0 := congrFun (hmem 0) i₀; rw [pow_zero, Matrix.one_mulVec] at h0
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h0
    have : Nontrivial ((ν → ℂ) ⧸ U) := ⟨0, Submodule.Quotient.mk (Pi.single j₀ 1),
      fun h ↦ hnot_mem ((Submodule.Quotient.mk_eq_zero U).mp h.symm)⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (U.mapQ U S.toLin' fun u hu ↦ hU_inv u hu)
    obtain ⟨q, hq_eig, hq_ne⟩ := hlam.exists_hasEigenvector
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U q
    have hv_not : v ∉ U := fun hvU ↦ hq_ne ((Submodule.Quotient.mk_eq_zero U).mpr hvU)
    have hv_rel : S *ᵥ v - lam • v ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hq_eig)
    have hlam_spec : lam ∈ matrixSpectrum S := by
      by_contra hlam_not
      have hu_det := (Matrix.isUnit_iff_isUnit_det _).mp
        (notMem_matrixSpectrum_iff_isUnit.mp hlam_not)
      have hmul_inj : Function.Injective (lam • (1 : Matrix ν ν ℂ) - S).mulVec := fun a b hab ↦ by
        have h := congrArg ((lam • (1 : Matrix ν ν ℂ) - S)⁻¹ *ᵥ ·) hab
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu_det,
          Matrix.one_mulVec, Matrix.one_mulVec] at h
      let gU : U →ₗ[ℂ] U :=
        { toFun := fun u ↦ ⟨(lam • (1 : Matrix ν ν ℂ) - S) *ᵥ u.1, by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
            exact U.sub_mem (U.smul_mem lam u.2) (hU_inv u.1 u.2)⟩
          map_add' := fun a b ↦ Subtype.ext (Matrix.mulVec_add _ a.1 b.1)
          map_smul' := fun c a ↦ Subtype.ext (Matrix.mulVec_smul _ c a.1) }
      have hgU_inj : Function.Injective gU := fun a b hab ↦
        Subtype.ext (hmul_inj (congrArg Subtype.val hab))
      have hw_mem : (lam • (1 : Matrix ν ν ℂ) - S) *ᵥ v ∈ U := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          show lam • v - S *ᵥ v = -(S *ᵥ v - lam • v) by abel]; exact U.neg_mem hv_rel
      obtain ⟨u, hu_eq⟩ := LinearMap.injective_iff_surjective.mp hgU_inj ⟨_, hw_mem⟩
      exact hv_not (hmul_inj (congrArg Subtype.val hu_eq) ▸ u.2)
    have hXpow : ∀ m : ℕ, X *ᵥ ((S ^ m) *ᵥ v) = lam ^ m • (X *ᵥ v) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, show S *ᵥ v = (S *ᵥ v - lam • v) + lam • v by abel,
          Matrix.mulVec_add, Matrix.mulVec_add, hv_rel m, zero_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, ih, smul_smul, pow_succ']
    have hpencil_zero : Matrix.quadPencilEval sys.M sys.D sys.K lam *ᵥ (X *ᵥ v) = 0 := by
      have h0 := congrArg (· *ᵥ v) hφX
      simp only [Matrix.zero_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at h0
      rw [hXpow 2, show S *ᵥ v = (S ^ 1) *ᵥ v by rw [pow_one], hXpow 1, pow_one,
        Matrix.mulVec_smul, Matrix.mulVec_smul] at h0
      rwa [Matrix.quadPencilEval_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec]
    have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp (Set.disjoint_left.mp hdisj hlam_spec))
    have hXv_zero : X *ᵥ v = 0 := by
      have h := congrArg ((Matrix.quadPencilEval sys.M sys.D sys.K lam)⁻¹ *ᵥ ·) hpencil_zero
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
    exact hv_not fun m ↦ by rw [hXpow m, hXv_zero, smul_zero]
  have hbij : Function.Bijective φ := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  simpa only [SecondOrderSystem.isRightSecondOrderSylvester_iff, φ, LinearMap.coe_mk,
    AddHom.coe_mk] using hbij.existsUnique (sys.B * L)

/-- Dual second-order system turning left Sylvester equations into right Sylvester equations. -/
def dualRightSystem {n p q 𝕜 : Type*} [Zero 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    SecondOrderSystem n (q ⊕ q) p 𝕜 :=
  { M := sys.Mᵀ, D := sys.Dᵀ, K := sys.Kᵀ
    B := Matrix.fromCols sys.Cpᵀ sys.Cvᵀ, Cp := sys.Bᵀ, Cv := 0 }

theorem dualRightSystem_def {n p q 𝕜 : Type*} [Zero 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    dualRightSystem sys =
      { M := sys.Mᵀ, D := sys.Dᵀ, K := sys.Kᵀ
        B := Matrix.fromCols sys.Cpᵀ sys.Cvᵀ, Cp := sys.Bᵀ, Cv := 0 } := by rfl

@[simp, grind =]
theorem dualRightSystem_M {n p q 𝕜 : Type*} [Zero 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    (dualRightSystem sys).M = sys.Mᵀ := by rfl

@[simp, grind =]
theorem dualRightSystem_D {n p q 𝕜 : Type*} [Zero 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    (dualRightSystem sys).D = sys.Dᵀ := by rfl

@[simp, grind =]
theorem dualRightSystem_K {n p q 𝕜 : Type*} [Zero 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    (dualRightSystem sys).K = sys.Kᵀ := by rfl

@[simp, grind =]
theorem dualRightSystem_B {n p q 𝕜 : Type*} [Zero 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    (dualRightSystem sys).B = Matrix.fromCols sys.Cpᵀ sys.Cvᵀ := by rfl

@[simp, grind =]
theorem dualRightSystem_Cp {n p q 𝕜 : Type*} [Zero 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    (dualRightSystem sys).Cp = sys.Bᵀ := by rfl

@[simp, grind =]
theorem dualRightSystem_Cv {n p q 𝕜 : Type*} [Zero 𝕜] (sys : SecondOrderSystem n p q 𝕜) :
    (dualRightSystem sys).Cv = 0 := by rfl

/-- Equivalence between left second-order Sylvester equations for `sys` and right second-order
Sylvester equations for `dualRightSystem sys`. -/
lemma isLeftSylvester_iff_dual {n p q ν 𝕜 : Type*} [Fintype n] [Fintype q] [Fintype ν]
    [DecidableEq ν] [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜)
    (R : Matrix ν q 𝕜) (UpsMat : Matrix ν n 𝕜) :
    sys.IsLeftSecondOrderSylvester Q R UpsMat ↔
      (dualRightSystem sys).IsRightSecondOrderSylvester Qᵀ (Matrix.fromRows Rᵀ (Rᵀ * Qᵀ))
        UpsMatᵀ := by
  rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff,
    SecondOrderSystem.isRightSecondOrderSylvester_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hT := congrArg Matrix.transpose h
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_pow,
      Matrix.mul_assoc] at hT
    change sys.Mᵀ * UpsMatᵀ * Qᵀ ^ 2 + sys.Dᵀ * UpsMatᵀ * Qᵀ + sys.Kᵀ * UpsMatᵀ =
      Matrix.fromCols sys.Cpᵀ sys.Cvᵀ * Matrix.fromRows Rᵀ (Rᵀ * Qᵀ)
    rw [Matrix.fromCols_mul_fromRows]; simp only [Matrix.mul_assoc]; exact hT
  · change sys.Mᵀ * UpsMatᵀ * Qᵀ ^ 2 + sys.Dᵀ * UpsMatᵀ * Qᵀ + sys.Kᵀ * UpsMatᵀ =
      Matrix.fromCols sys.Cpᵀ sys.Cvᵀ * Matrix.fromRows Rᵀ (Rᵀ * Qᵀ) at h
    rw [Matrix.fromCols_mul_fromRows] at h; have hT := congrArg Matrix.transpose h
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_pow,
      Matrix.transpose_transpose, Matrix.mul_assoc] at hT
    simp only [Matrix.mul_assoc]; exact hT

/-- The dual system `dualRightSystem sys` has the same pole set as `sys`. -/
lemma poleSet_dualRightSystem {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℂ) : (dualRightSystem sys).poleSet = sys.poleSet := by
  ext s; rw [SecondOrderSystem.mem_poleSet_iff, SecondOrderSystem.mem_poleSet_iff,
    show Matrix.quadPencilEval (dualRightSystem sys).M (dualRightSystem sys).D
        (dualRightSystem sys).K s =
      (Matrix.quadPencilEval sys.M sys.D sys.K s)ᵀ by
      ext i j; simp [Matrix.quadPencilEval_apply],
    Matrix.det_transpose]

/-- **Unique solvability of the left second-order Sylvester equation (`\eqref{eq:Sylv2}`)**
without requiring `IsUnit sys.M`. -/
theorem existsUnique_leftSecondOrderSylvester {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype ν] [DecidableEq ν] (sys : SecondOrderSystem n p q ℂ) (Q : Matrix ν ν ℂ)
    (R : Matrix ν q ℂ) (hdisj : Disjoint (matrixSpectrum Q) sys.poleSet) :
    ∃! UpsMat : Matrix ν n ℂ, sys.IsLeftSecondOrderSylvester Q R UpsMat := by
  have hdisjT : Disjoint (matrixSpectrum Qᵀ) (dualRightSystem sys).poleSet := by
    rwa [matrixSpectrum_transpose, poleSet_dualRightSystem]
  obtain ⟨PiT, hPiT, huniq⟩ := existsUnique_rightSecondOrderSylvester (dualRightSystem sys) Qᵀ
    (Matrix.fromRows Rᵀ (Rᵀ * Qᵀ)) hdisjT
  exact ⟨PiTᵀ, (isLeftSylvester_iff_dual sys Q R PiTᵀ).mpr (by rwa [Matrix.transpose_transpose]),
    fun UpsMat hU ↦ Matrix.transpose_inj.mp
      ((huniq UpsMatᵀ ((isLeftSylvester_iff_dual sys Q R UpsMat).mp hU)).trans
        (Matrix.transpose_transpose PiT).symm)⟩

private lemma map_re_ofReal_mul {a b c : Type*} [Fintype b] (A : Matrix a b ℝ) (X : Matrix b c ℂ) :
    (A.map Complex.ofReal * X).map Complex.re = A * X.map Complex.re := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [show (∑ l : b, Complex.ofReal (A i l) * X l j).re =
    ∑ l : b, (Complex.ofReal (A i l) * X l j).re from map_sum Complex.reAddGroupHom _ _]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [Complex.mul_re]

private lemma map_re_mul_ofReal {a b c : Type*} [Fintype b] (X : Matrix a b ℂ) (B : Matrix b c ℝ) :
    (X * B.map Complex.ofReal).map Complex.re = X.map Complex.re * B := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [show (∑ l : b, X i l * Complex.ofReal (B l j)).re =
    ∑ l : b, (X i l * Complex.ofReal (B l j)).re from map_sum Complex.reAddGroupHom _ _]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [Complex.mul_re]

private lemma map_ofReal_mul_matrix {a b c : Type*} [Fintype b] (A : Matrix a b ℝ)
    (B : Matrix b c ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_rightSylvester {n p q ν : Type*} [Fintype n] [Fintype p] [Fintype ν]
    [DecidableEq ν] {sys : SecondOrderSystem n p q ℝ} {S : Matrix ν ν ℝ} {L : Matrix p ν ℝ}
    {PiMat : Matrix n ν ℝ} (h : sys.IsRightSecondOrderSylvester S L PiMat) :
    sys.toComplex.IsRightSecondOrderSylvester (S.map Complex.ofReal) (L.map Complex.ofReal)
      (PiMat.map Complex.ofReal) := by
  have hc : (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
  rw [SecondOrderSystem.isRightSecondOrderSylvester_iff] at h ⊢
  simp only [SecondOrderSystem.map_M, SecondOrderSystem.map_D, SecondOrderSystem.map_K,
    SecondOrderSystem.map_B, hc]
  rw [show (S.map Complex.ofReal) ^ 2 = (S ^ 2).map Complex.ofReal by
    rw [sq, sq, map_ofReal_mul_matrix]]
  simp only [← map_ofReal_mul_matrix]; rw [← h]; ext i j; simp

/-- **Unique solvability of the real right second-order Sylvester equation** (without `IsUnit M`).
-/
theorem existsUnique_rightSecondOrderSylvester_real {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν] (sys : SecondOrderSystem n p q ℝ) (S : Matrix ν ν ℝ)
    (L : Matrix p ν ℝ) (hdisj : Disjoint (realMatrixSpectrum S) sys.toComplex.poleSet) :
    ∃! PiMat : Matrix n ν ℝ, sys.IsRightSecondOrderSylvester S L PiMat := by
  obtain ⟨PiC, hPiC, huniqC⟩ := existsUnique_rightSecondOrderSylvester sys.toComplex
    (S.map Complex.ofReal) (L.map Complex.ofReal) (by rwa [← realMatrixSpectrum_def])
  let PiR : Matrix n ν ℝ := PiC.map Complex.re
  have hPiR : sys.IsRightSecondOrderSylvester S L PiR := by
    have hc : (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff] at hPiC ⊢
    simp only [SecondOrderSystem.map_M, SecondOrderSystem.map_D, SecondOrderSystem.map_K,
      SecondOrderSystem.map_B, hc] at hPiC
    rw [show (S.map Complex.ofReal) ^ 2 = (S ^ 2).map Complex.ofReal by
      rw [sq, sq, map_ofReal_mul_matrix]] at hPiC
    have hre := congrArg (fun X : Matrix n ν ℂ ↦ X.map Complex.re) hPiC
    have hadd_re : ∀ X Y : Matrix n ν ℂ,
        (X + Y).map Complex.re = X.map Complex.re + Y.map Complex.re := fun _ _ ↦ by ext i j; simp
    have hBL_re : (sys.B.map Complex.ofReal * L.map Complex.ofReal).map Complex.re = sys.B * L := by
      rw [← map_ofReal_mul_matrix]; ext i j; simp
    rwa [hadd_re, hadd_re, map_re_mul_ofReal, map_re_ofReal_mul, map_re_mul_ofReal,
      map_re_ofReal_mul, map_re_ofReal_mul, hBL_re] at hre
  refine ⟨PiR, hPiR, fun Pi' hPi' ↦ ?_⟩
  have hmap := (huniqC (Pi'.map Complex.ofReal) (map_ofReal_rightSylvester hPi')).trans
    (huniqC (PiR.map Complex.ofReal) (map_ofReal_rightSylvester hPiR)).symm
  ext i j; exact Complex.ofReal_injective (congrFun (congrFun hmap i) j)

/-- **Unique solvability of the real left second-order Sylvester equation** (without `IsUnit M`). -/
theorem existsUnique_leftSecondOrderSylvester_real {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype ν] [DecidableEq ν] (sys : SecondOrderSystem n p q ℝ) (Q : Matrix ν ν ℝ)
    (R : Matrix ν q ℝ) (hdisj : Disjoint (realMatrixSpectrum Q) sys.toComplex.poleSet) :
    ∃! UpsMat : Matrix ν n ℝ, sys.IsLeftSecondOrderSylvester Q R UpsMat := by
  have hpole : (dualRightSystem sys).toComplex.poleSet = sys.toComplex.poleSet := by
    ext s; rw [SecondOrderSystem.mem_poleSet_iff, SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval (dualRightSystem sys).toComplex.M
          (dualRightSystem sys).toComplex.D (dualRightSystem sys).toComplex.K s =
          (Matrix.quadPencilEval sys.toComplex.M sys.toComplex.D sys.toComplex.K s)ᵀ by
        ext i j; simp [Matrix.quadPencilEval_apply], Matrix.det_transpose]
  have hdisjT : Disjoint (realMatrixSpectrum Qᵀ) (dualRightSystem sys).toComplex.poleSet := by
    rwa [realMatrixSpectrum_def, show Qᵀ.map Complex.ofReal = (Q.map Complex.ofReal)ᵀ from rfl,
      matrixSpectrum_transpose, ← realMatrixSpectrum_def, hpole]
  obtain ⟨PiT, hPiT, huniq⟩ := existsUnique_rightSecondOrderSylvester_real (dualRightSystem sys)
    Qᵀ (Matrix.fromRows Rᵀ (Rᵀ * Qᵀ)) hdisjT
  exact ⟨PiTᵀ, (isLeftSylvester_iff_dual sys Q R PiTᵀ).mpr (by rwa [Matrix.transpose_transpose]),
    fun UpsMat hU ↦ Matrix.transpose_inj.mp
      ((huniq UpsMatᵀ ((isLeftSylvester_iff_dual sys Q R UpsMat).mp hU)).trans
        (Matrix.transpose_transpose PiT).symm)⟩

namespace SecondOrderSystem

private lemma fromRows_add {a₁ a₂ b α : Type*} [Add α] (X₁ Y₁ : Matrix a₁ b α)
    (X₂ Y₂ : Matrix a₂ b α) :
    Matrix.fromRows X₁ X₂ + Matrix.fromRows Y₁ Y₂ = Matrix.fromRows (X₁ + Y₁) (X₂ + Y₂) := by
  ext r c; rcases r with i | i <;> rfl

private lemma fromCols_add {a b₁ b₂ α : Type*} [Add α] (X₁ Y₁ : Matrix a b₁ α)
    (X₂ Y₂ : Matrix a b₂ α) :
    Matrix.fromCols X₁ X₂ + Matrix.fromCols Y₁ Y₂ = Matrix.fromCols (X₁ + Y₁) (X₂ + Y₂) := by
  ext r c; rcases c with j | j <;> rfl

private lemma fromRows_eq_iff {a₁ a₂ b α : Type*} {X₁ Y₁ : Matrix a₁ b α} {X₂ Y₂ : Matrix a₂ b α} :
    Matrix.fromRows X₁ X₂ = Matrix.fromRows Y₁ Y₂ ↔ X₁ = Y₁ ∧ X₂ = Y₂ :=
  ⟨fun h ↦ Matrix.fromRows_inj h, fun ⟨h₁, h₂⟩ ↦ congrArg₂ Matrix.fromRows h₁ h₂⟩

private lemma fromCols_eq_iff {a b₁ b₂ α : Type*} {X₁ Y₁ : Matrix a b₁ α} {X₂ Y₂ : Matrix a b₂ α} :
    Matrix.fromCols X₁ X₂ = Matrix.fromCols Y₁ Y₂ ↔ X₁ = Y₁ ∧ X₂ = Y₂ :=
  ⟨fun h ↦ Matrix.fromCols_inj h, fun ⟨h₁, h₂⟩ ↦ congrArg₂ Matrix.fromCols h₁ h₂⟩

/-- Companion output multiplication identity. -/
theorem companionC_mul_fromRows {n p q ν 𝕜 : Type*} [Fintype n] [Fintype ν] [CommRing 𝕜]
    (sys : SecondOrderSystem n p q 𝕜) (PiMat : Matrix n ν 𝕜) (S : Matrix ν ν 𝕜) :
    sys.companionC * Matrix.fromRows PiMat (PiMat * S) = sys.Cp * PiMat + sys.Cv * PiMat * S := by
  rw [companionC_def, Matrix.fromCols_mul_fromRows, Matrix.mul_assoc]

/-- **Right companion Sylvester equivalence (`\eqref{eq:Sylv1o1}`, `\eqref{eq:tildePi}`)**. -/
theorem companionMatrix_sylvester_fromRows_iff {n p q ν 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν] [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜)
    (hM : IsUnit sys.M) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜) (PiMat : Matrix n ν 𝕜) :
    sys.companionMatrix * Matrix.fromRows PiMat (PiMat * S) + sys.companionB * L =
        Matrix.fromRows PiMat (PiMat * S) * S ↔ sys.IsRightSecondOrderSylvester S L PiMat := by
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [companionMatrix_def, companionB_def, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
    Matrix.fromRows_mul, fromRows_add, fromRows_eq_iff, isRightSecondOrderSylvester_iff]
  simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.neg_mul, true_and]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (sys.M * ·) h
    simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hMdet, Matrix.one_mul] at hmul
    rw [sq]; simp only [Matrix.mul_assoc] at hmul ⊢
    calc sys.M * (PiMat * (S * S)) + sys.D * (PiMat * S) + sys.K * PiMat
        = (-(sys.K * PiMat) + -(sys.D * (PiMat * S)) + sys.B * L) +
            (sys.D * (PiMat * S) + sys.K * PiMat) := by rw [hmul]; abel
      _ = sys.B * L := by abel
  · have hBL : sys.B * L - sys.K * PiMat - sys.D * (PiMat * S) = sys.M * (PiMat * (S * S)) := by
      rw [sq] at h; simp only [Matrix.mul_assoc] at h ⊢; rw [← h]; abel
    calc -(sys.M⁻¹ * sys.K * PiMat) + -(sys.M⁻¹ * sys.D * (PiMat * S)) + sys.M⁻¹ * sys.B * L
        = sys.M⁻¹ * (sys.B * L - sys.K * PiMat - sys.D * (PiMat * S)) := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = PiMat * S * S := by
          rw [hBL, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mul,
            Matrix.mul_assoc]

/-- **Full block-partition equivalence for the right companion Sylvester equation (Remark 1)**. -/
theorem companionMatrix_sylvester_right_iff {n p q ν 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν] [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜)
    (hM : IsUnit sys.M) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜) (PiTilde : Matrix (n ⊕ n) ν 𝕜) :
    sys.companionMatrix * PiTilde + sys.companionB * L = PiTilde * S ↔
      PiTilde = Matrix.fromRows (PiTilde.submatrix Sum.inl id)
        (PiTilde.submatrix Sum.inl id * S) ∧
        sys.IsRightSecondOrderSylvester S L (PiTilde.submatrix Sum.inl id) := by
  let PiA : Matrix n ν 𝕜 := PiTilde.submatrix Sum.inl id
  have hpart : PiTilde = Matrix.fromRows PiA (PiTilde.submatrix Sum.inr id) := by
    ext r c; rcases r with i | i <;> rfl
  refine ⟨fun h ↦ ?_, fun ⟨hform, hsylv⟩ ↦
    hform ▸ (sys.companionMatrix_sylvester_fromRows_iff hM S L PiA).mpr hsylv⟩
  have hblk := h
  rw [hpart, companionMatrix_def, companionB_def, Matrix.fromBlocks_mul_fromRows,
    Matrix.fromRows_mul, Matrix.fromRows_mul, fromRows_add, fromRows_eq_iff] at hblk
  have hform : PiTilde = Matrix.fromRows PiA (PiA * S) := by
    rw [hpart, show PiTilde.submatrix Sum.inr id = PiA * S by simpa using hblk.1]
  exact ⟨hform, (sys.companionMatrix_sylvester_fromRows_iff hM S L PiA).mp (hform ▸ h)⟩

/-- Companion input multiplication identity (`IsUnit sys.M`). -/
theorem fromCols_mul_companionB {n p q ν 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype ν] [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜) (hM : IsUnit sys.M)
    (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜) (UpsMat : Matrix ν n 𝕜) :
    Matrix.fromCols (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) (UpsMat * sys.M) *
        sys.companionB = UpsMat * sys.B := by
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
  rw [companionB_def, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, zero_add,
    ← Matrix.mul_assoc (UpsMat * sys.M), Matrix.mul_assoc UpsMat,
    Matrix.mul_nonsing_inv _ hMdet, Matrix.mul_one]

/-- **Left companion Sylvester equivalence (`\eqref{eq:Sylv2o1}`, `\eqref{eq:tildeUpsilon}`)**. -/
theorem companionMatrix_sylvester_fromCols_iff {n p q ν 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype ν] [DecidableEq ν] [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜)
    (hM : IsUnit sys.M) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜) (UpsMat : Matrix ν n 𝕜) :
    let UpsTilde :=
      Matrix.fromCols (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) (UpsMat * sys.M)
    UpsTilde * sys.companionMatrix + R * sys.companionC = Q * UpsTilde ↔
      sys.IsLeftSecondOrderSylvester Q R UpsMat := by
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
  dsimp only; rw [companionMatrix_def, companionC_def, Matrix.fromCols_mul_fromBlocks,
    Matrix.mul_fromCols, Matrix.mul_fromCols, fromCols_add, fromCols_eq_iff,
    isLeftSecondOrderSylvester_iff]
  have hright : (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) * (1 : Matrix n n 𝕜) +
      UpsMat * sys.M * -(sys.M⁻¹ * sys.D) + R * sys.Cv = Q * (UpsMat * sys.M) := by
    rw [Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc (UpsMat * sys.M),
      Matrix.mul_assoc UpsMat sys.M sys.M⁻¹, Matrix.mul_nonsing_inv _ hMdet, Matrix.mul_one,
      Matrix.mul_assoc]; abel
  rw [and_iff_left hright, Matrix.mul_zero, zero_add, Matrix.mul_neg,
    ← Matrix.mul_assoc (UpsMat * sys.M), Matrix.mul_assoc UpsMat sys.M sys.M⁻¹,
    Matrix.mul_nonsing_inv _ hMdet, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_add, sq]
  simp only [Matrix.mul_assoc]
  exact ⟨fun h ↦ by calc Q * (Q * (UpsMat * sys.M)) + Q * (UpsMat * sys.D) + UpsMat * sys.K
      = (Q * (Q * (UpsMat * sys.M)) + Q * (UpsMat * sys.D) - Q * (R * sys.Cv)) +
          UpsMat * sys.K + Q * (R * sys.Cv) := by abel
    _ = (-(UpsMat * sys.K) + R * sys.Cp) + UpsMat * sys.K + Q * (R * sys.Cv) := by rw [← h]
    _ = R * sys.Cp + Q * (R * sys.Cv) := by abel,
    fun h ↦ by calc -(UpsMat * sys.K) + R * sys.Cp
      = R * sys.Cp + Q * (R * sys.Cv) - UpsMat * sys.K - Q * (R * sys.Cv) := by abel
    _ = (Q * (Q * (UpsMat * sys.M)) + Q * (UpsMat * sys.D) + UpsMat * sys.K) -
          UpsMat * sys.K - Q * (R * sys.Cv) := by rw [← h]
    _ = Q * (Q * (UpsMat * sys.M)) + Q * (UpsMat * sys.D) - Q * (R * sys.Cv) := by abel⟩

/-- **Full block-partition equivalence for the left companion Sylvester equation (Remark 1)**. -/
theorem companionMatrix_sylvester_left_iff {n p q ν 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype ν] [DecidableEq ν] [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜)
    (hM : IsUnit sys.M) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜) (UpsTilde : Matrix ν (n ⊕ n) 𝕜) :
    let UpsMat := UpsTilde.submatrix id Sum.inr * sys.M⁻¹
    UpsTilde * sys.companionMatrix + R * sys.companionC = Q * UpsTilde ↔
      UpsTilde =
          Matrix.fromCols (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) (UpsMat * sys.M) ∧
        sys.IsLeftSecondOrderSylvester Q R UpsMat := by
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
  dsimp only
  let UpsA : Matrix ν n 𝕜 := UpsTilde.submatrix id Sum.inl
  let UpsB : Matrix ν n 𝕜 := UpsTilde.submatrix id Sum.inr
  let UpsMat : Matrix ν n 𝕜 := UpsB * sys.M⁻¹
  have hpart : UpsTilde = Matrix.fromCols UpsA UpsB := by ext r c; rcases c with j | j <;> rfl
  have hUpsB : UpsMat * sys.M = UpsB := by
    dsimp [UpsMat]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMdet, Matrix.mul_one]
  refine ⟨fun h ↦ ?_, fun ⟨hform, hsylv⟩ ↦
    hform ▸ (sys.companionMatrix_sylvester_fromCols_iff hM Q R UpsMat).mpr hsylv⟩
  have hblk := h
  rw [hpart, companionMatrix_def, companionC_def, Matrix.fromCols_mul_fromBlocks,
    Matrix.mul_fromCols, Matrix.mul_fromCols, fromCols_add, fromCols_eq_iff] at hblk
  have hA : UpsA = Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv := by
    have h2 := hblk.2; rw [Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc UpsB] at h2
    change UpsA + -(UpsMat * sys.D) + R * sys.Cv = Q * UpsB at h2
    rw [← hUpsB, ← Matrix.mul_assoc Q UpsMat sys.M] at h2
    calc UpsA = (UpsA + -(UpsMat * sys.D) + R * sys.Cv) + UpsMat * sys.D - R * sys.Cv := by abel
      _ = Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv := by rw [h2]
  have hform : UpsTilde =
      Matrix.fromCols (Q * UpsMat * sys.M + UpsMat * sys.D - R * sys.Cv) (UpsMat * sys.M) := by
    rw [hpart, hA, hUpsB]
  exact ⟨hform, (sys.companionMatrix_sylvester_fromCols_iff hM Q R UpsMat).mp (hform ▸ h)⟩

end SecondOrderSystem

end SecondOrderSylvesterSolvability


end Papers.arxiv_2305_01254
