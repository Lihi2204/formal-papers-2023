module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import Papers.arxiv_2301_00787.TensorCalculus

/-!
# Stage-II Bracket Operator, Green Numerator, and Fourier Injectivity

Formalizes the Stage-II non-involutive differential operator `M_op` (`stage2BracketOp`, repaired
eq. `(H4,H8)`), the fourth-order denominator `Ξ_op` (`xiOp`), and the Green numerator `G_num`
(`greenNumerator`, `Ξ * eq. (GB3)`) on symmetric 3D spatial Schwartz tensors
`Fin 3 → Fin 3 → 𝓢(Space3, ℝ)`, proving both exact operator inversion identities
`M_op ∘ G_num = Ξ_op` and `G_num ∘ M_op = Ξ_op`, self-adjointness of `M_op`, and injectivity
of `Ξ_op` and `M_op` via the 3D Schwartz Fourier transform under standard Lean axioms.

## Main declarations

- `symTensorTrace3`, `eta3`, `tensorTracePart`, `tensorCurlSym`: 3D spatial trace, Kronecker
  metric `η_{ij}`, and symmetric Levi-Civita curl operator `C`.
- `stage2BracketOp`, `stage2BracketOp_eq_explicit`, `stage2BracketOp_selfAdjoint`: Stage-II
  bracket operator `M_op`, equivalence to the 4-term `ε` formula, and `L²` self-adjointness.
- `xiOp`, `greenNumerator`: fourth-order operator `Ξ = -μ²(∇² + μ²)(∇² + μ²/4)` and the
  explicit numerator bracket from `Ξ * {h_{ij}, K_{kl}}^{**}`.
- `tensorCurlSym_tensorCurlSym`, `stage2BracketOp_greenNumerator`,
  `greenNumerator_stage2BracketOp`: `C ∘ C` contraction identity and exact two-sided Green
  inversion identities for `μ ≠ 0`.
- `xiOp_injective`, `stage2BracketOp_eq_zero`, `stage2BracketOp_injective`: Fourier injectivity
  of `Ξ_op` and `M_op` on symmetric Schwartz tensors for `μ ≠ 0`.

## Source correspondence

- `arXiv:2301.00787v1`, Section II, lines 241-268, eqs. `(32)`/`\eqref{(H4,H8)}` and
  `(35)`/`\eqref{GB3}`: Stage-II generalized bracket matrix and inverted `{h_{ij}, K_{kl}}^{**}`
  bracket with `Ξ ≡ -μ²(∇² + μ²)(∇² + μ²/4)`.

## Formalization Notes

In `arXiv:2301.00787v1`, eq. `(32)` (`\eqref{(H4,H8)}`) prints `\epsilon^{ilm}\eta^{ik}` for its
fourth Levi-Civita term instead of `\epsilon^{jlm}\eta^{ik}` required for `(i, j)` symmetry and
invertibility; `stage2BracketOp_eq_explicit` uses the symmetric repaired index `\epsilon^{jlm}`.
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff FourierTransform Laplacian LineDeriv Matrix
open scoped RealInnerProductSpace SchwartzMap Topology

section StageTwoOperators

/-- Spatial 3D Kronecker metric `η_{ij} = δ_{ij}`. -/
def eta3 (i j : Fin 3) : ℝ := if i = j then 1 else 0

theorem eta3_def (i j : Fin 3) : eta3 i j = if i = j then 1 else 0 := by rw [eta3]

@[simp] theorem eta3_self (i : Fin 3) : eta3 i i = 1 := by simp [eta3_def]

@[simp] theorem eta3_of_ne {i j : Fin 3} (h : i ≠ j) : eta3 i j = 0 := by simp [eta3_def, h]

theorem eta3_symm (i j : Fin 3) : eta3 i j = eta3 j i := by simp only [eta3_def, eq_comm]

private lemma sum_eta3_smul_left {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (i : Fin 3) (g : Fin 3 → M) : (∑ k : Fin 3, eta3 i k • g k) = g i := by
  simp only [eta3_def, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private lemma sum_eta3_smul_right {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (i : Fin 3) (g : Fin 3 → M) : (∑ k : Fin 3, eta3 k i • g k) = g i := by
  simp_rw [eta3_symm _ i]; exact sum_eta3_smul_left i g

/-- Spatial trace `∑ i, f i i` of a `3 × 3` Schwartz tensor. -/
def symTensorTrace3 (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : 𝓢(Space3, ℝ) := ∑ i : Fin 3, f i i

theorem symTensorTrace3_def (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    symTensorTrace3 f = ∑ i : Fin 3, f i i := by rw [symTensorTrace3]

@[simp] theorem symTensorTrace3_apply (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (x : Space3) :
    symTensorTrace3 f x = ∑ i : Fin 3, f i i x := by
  rw [symTensorTrace3_def]; simp

/-- Trace part `η_{ij} ∑ k, f_{kk}` of a `3 × 3` Schwartz tensor. -/
def tensorTracePart (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  eta3 i j • symTensorTrace3 f

theorem tensorTracePart_def (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorTracePart f i j = eta3 i j • symTensorTrace3 f := by rw [tensorTracePart]

@[simp] theorem tensorTracePart_apply (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3)
    (x : Space3) : tensorTracePart f i j x = eta3 i j * symTensorTrace3 f x := by
  rw [tensorTracePart_def]; simp

theorem tensorTracePart_symm (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorTracePart f i j = tensorTracePart f j i := by
  simp only [tensorTracePart_def, eta3_symm i j]

/-- Symmetric spatial curl operator
`(C f)_{ij} = ∑ k m, (ε_{ikm} ∂_m f_{kj} + ε_{jkm} ∂_m f_{ki})`. -/
def tensorCurlSym (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  ∑ k : Fin 3, ∑ m : Fin 3, (eps3 i k m • sd3 m (f k j) + eps3 j k m • sd3 m (f k i))

theorem tensorCurlSym_def (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym f i j =
      ∑ k : Fin 3, ∑ m : Fin 3, (eps3 i k m • sd3 m (f k j) + eps3 j k m • sd3 m (f k i)) := by
  rw [tensorCurlSym]

@[simp] theorem tensorCurlSym_apply (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3)
    (x : Space3) : tensorCurlSym f i j x =
      ∑ k : Fin 3, ∑ m : Fin 3,
        (eps3 i k m * sd3 m (f k j) x + eps3 j k m * sd3 m (f k i) x) := by
  rw [tensorCurlSym_def]; simp

theorem tensorCurlSym_symm (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym f i j = tensorCurlSym f j i := by
  simp only [tensorCurlSym_def, add_comm]

/-- For symmetric `f`, the 4-term `ε-η` contraction in `\eqref{(H4,H8)}` equals
`2 • tensorCurlSym f`. -/
theorem sum_eps3_eta3_sd3_eq_two_smul_tensorCurlSym {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      (eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
        eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sd3 m (f k l)) =
      (2 : ℝ) • tensorCurlSym f i j := by
  have hterm : ∀ k l m : Fin 3,
      (eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
        eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sd3 m (f k l) =
      eta3 j l • (eps3 i k m • sd3 m (f k l)) + eta3 i l • (eps3 j k m • sd3 m (f k l)) +
        eta3 j k • (eps3 i l m • sd3 m (f k l)) + eta3 i k • (eps3 j l m • sd3 m (f k l)) := by
    intro k l m; simp only [add_smul, mul_comm _ (eta3 _ _), mul_smul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, eta3 j l • (eps3 i k m • sd3 m (f k l))) =
      ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (f k j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ sum_eta3_smul_left j fun l ↦ eps3 i k m • sd3 m (f k l)
  have h2 : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, eta3 i l • (eps3 j k m • sd3 m (f k l))) =
      ∑ k : Fin 3, ∑ m : Fin 3, eps3 j k m • sd3 m (f k i) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ sum_eta3_smul_left i fun l ↦ eps3 j k m • sd3 m (f k l)
  have h3 : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, eta3 j k • (eps3 i l m • sd3 m (f k l))) =
      ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (f k j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sum_eta3_smul_left j fun k ↦ eps3 i l m • sd3 m (f k l), hf j l]
  have h4 : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, eta3 i k • (eps3 j l m • sd3 m (f k l))) =
      ∑ k : Fin 3, ∑ m : Fin 3, eps3 j k m • sd3 m (f k i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sum_eta3_smul_left i fun k ↦ eps3 j l m • sd3 m (f k l), hf i l]
  rw [h1, h2, h3, h4, tensorCurlSym_def, two_smul]
  simp only [Finset.sum_add_distrib]; abel

/-- Stage-II bracket differential operator `M_op` corresponding to repaired `\eqref{(H4,H8)}`:
`M_op(μ)(f)_{ij} = 2 f_{ij} - 2 η_{ij} f^k{}_k + (2/μ) (C f)_{ij}`. -/
def stage2BracketOp (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  (2 : ℝ) • f i j - (2 : ℝ) • tensorTracePart f i j + (1 / μ) • (2 : ℝ) • tensorCurlSym f i j

theorem stage2BracketOp_def (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ f i j =
      (2 : ℝ) • f i j - (2 : ℝ) • tensorTracePart f i j +
        (1 / μ) • (2 : ℝ) • tensorCurlSym f i j := by rw [stage2BracketOp]

@[simp] theorem stage2BracketOp_apply (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3)
    (x : Space3) : stage2BracketOp μ f i j x =
      2 * f i j x - 2 * tensorTracePart f i j x + (1 / μ) * (2 * tensorCurlSym f i j x) := by
  rw [stage2BracketOp_def]; simp

theorem stage2BracketOp_symm (μ : ℝ) {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    stage2BracketOp μ f i j = stage2BracketOp μ f j i := by
  simp only [stage2BracketOp_def, hf i j, tensorTracePart_symm f i j, tensorCurlSym_symm f i j]

/-- Equivalence of `stage2BracketOp` with the repaired 4-term `ε` differential operator
`\eqref{(H4,H8)}` on symmetric tensors. -/
theorem stage2BracketOp_eq_explicit (μ : ℝ) {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    stage2BracketOp μ f i j =
      ∑ k : Fin 3, ∑ l : Fin 3,
        ((2 : ℝ) • ((1 / (2 * μ)) • ∑ m : Fin 3,
            (eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
              eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sd3 m (f k l)) +
          (2 : ℝ) • (((1 / 2 : ℝ) * (eta3 i k * eta3 j l + eta3 j k * eta3 i l) -
            eta3 i j * eta3 k l) • f k l)) := by
  have h1 : (∑ k : Fin 3, ∑ l : Fin 3, (2 : ℝ) • ((1 / (2 * μ)) • ∑ m : Fin 3,
      (eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
        eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sd3 m (f k l))) =
      (1 / μ) • (2 : ℝ) • tensorCurlSym f i j := by
    simp_rw [← Finset.smul_sum, smul_smul]
    rw [sum_eps3_eta3_sd3_eq_two_smul_tensorCurlSym hf i j, smul_smul]
    have hcoeff : 2 * (1 / (2 * μ)) * 2 = (1 / μ) * 2 := by
      by_cases hμ : μ = 0
      · subst hμ; simp
      · field_simp [hμ]
    rw [hcoeff]
  have h2 : (∑ k : Fin 3, ∑ l : Fin 3, (2 : ℝ) •
      (((1 / 2 : ℝ) * (eta3 i k * eta3 j l + eta3 j k * eta3 i l) -
        eta3 i j * eta3 k l) • f k l)) =
      (2 : ℝ) • f i j - (2 : ℝ) • tensorTracePart f i j := by
    have hterm : ∀ k l : Fin 3,
        (2 : ℝ) • (((1 / 2 : ℝ) * (eta3 i k * eta3 j l + eta3 j k * eta3 i l) -
          eta3 i j * eta3 k l) • f k l) =
        eta3 i k • (eta3 j l • f k l) + eta3 j k • (eta3 i l • f k l) -
          (2 : ℝ) • (eta3 i j • (eta3 k l • f k l)) := by
      intro k l
      have hsc : 2 * ((1 / 2 : ℝ) * (eta3 i k * eta3 j l + eta3 j k * eta3 i l) -
          eta3 i j * eta3 k l) =
          eta3 i k * eta3 j l + eta3 j k * eta3 i l - 2 * (eta3 i j * eta3 k l) := by ring
      rw [smul_smul, hsc, sub_smul, add_smul, mul_smul, mul_smul, mul_smul, mul_smul]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : (∑ k : Fin 3, ∑ l : Fin 3, eta3 i k • (eta3 j l • f k l)) = f i j := by
      have hi : ∀ k : Fin 3, (∑ l : Fin 3, eta3 i k • (eta3 j l • f k l)) =
          eta3 i k • f k j := fun k ↦ by
        rw [← Finset.smul_sum, sum_eta3_smul_left j]
      simp_rw [hi, sum_eta3_smul_left i]
    have hb : (∑ k : Fin 3, ∑ l : Fin 3, eta3 j k • (eta3 i l • f k l)) = f i j := by
      have hi : ∀ k : Fin 3, (∑ l : Fin 3, eta3 j k • (eta3 i l • f k l)) =
          eta3 j k • f k i := fun k ↦ by
        rw [← Finset.smul_sum, sum_eta3_smul_left i]
      simp_rw [hi, sum_eta3_smul_left j, hf j i]
    have hc : (∑ k : Fin 3, ∑ l : Fin 3, (2 : ℝ) • (eta3 i j • (eta3 k l • f k l))) =
        (2 : ℝ) • tensorTracePart f i j := by
      have hi : ∀ k : Fin 3, (∑ l : Fin 3, (2 : ℝ) • (eta3 i j • (eta3 k l • f k l))) =
          (2 : ℝ) • (eta3 i j • f k k) := fun k ↦ by
        simp_rw [← Finset.smul_sum, sum_eta3_smul_left k]
      simp_rw [hi, ← Finset.smul_sum, tensorTracePart_def, symTensorTrace3_def]
    rw [ha, hb, hc, ← two_smul ℝ]
  simp_rw [Finset.sum_add_distrib]
  rw [h1, h2, stage2BracketOp_def]
  abel

/-- `stage2BracketOp μ` is formally self-adjoint with respect to the `L²` inner product on
symmetric spatial Schwartz tensors. -/
theorem stage2BracketOp_selfAdjoint (μ : ℝ) {f g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (hg : ∀ i j, g i j = g j i) :
    (∫ x : Space3, ∑ i : Fin 3, ∑ j : Fin 3, f i j x * stage2BracketOp μ g i j x) =
      ∫ x : Space3, ∑ i : Fin 3, ∑ j : Fin 3, stage2BracketOp μ f i j x * g i j x := by
  have hint : ∀ (A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)),
      (∫ x : Space3, ∑ i : Fin 3, ∑ j : Fin 3, A i j x * B i j x) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, A i j x * B i j x := fun A B ↦ by
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ integrable_schwartz3_mul _ _]
    exact Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_finsetSum _ fun j _ ↦
      integrable_schwartz3_mul _ _
  have hcurl : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, f i j x * tensorCurlSym g i j x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, tensorCurlSym f i j x * g i j x := by
    have hsplit : ∀ (A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)),
        (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, A i j x * tensorCurlSym B i j x) =
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
            eps3 i k m * ∫ x : Space3, A i j x * sd3 m (B k j) x) +
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
            eps3 j k m * ∫ x : Space3, A i j x * sd3 m (B k i) x) := by
      intro A B
      have hterm : ∀ i j : Fin 3, (∫ x : Space3, A i j x * tensorCurlSym B i j x) =
          (∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m * ∫ x : Space3, A i j x * sd3 m (B k j) x) +
          (∑ k : Fin 3, ∑ m : Fin 3, eps3 j k m * ∫ x : Space3, A i j x * sd3 m (B k i) x) := by
        intro i j
        have hintm : ∀ k m : Fin 3, MeasureTheory.Integrable
            (fun x : Space3 ↦ eps3 i k m * (A i j x * sd3 m (B k j) x) +
              eps3 j k m * (A i j x * sd3 m (B k i) x)) := fun k m ↦
          ((integrable_schwartz3_mul _ _).const_mul _).add
            ((integrable_schwartz3_mul _ _).const_mul _)
        have heq : (fun x : Space3 ↦ A i j x * tensorCurlSym B i j x) =
            fun x ↦ ∑ k : Fin 3, ∑ m : Fin 3,
              (eps3 i k m * (A i j x * sd3 m (B k j) x) +
                eps3 j k m * (A i j x * sd3 m (B k i) x)) := by
          ext x; simp only [tensorCurlSym_apply, Finset.mul_sum, mul_add, mul_left_comm]
        rw [heq, MeasureTheory.integral_finsetSum _ fun k _ ↦
          MeasureTheory.integrable_finsetSum _ fun m _ ↦ hintm k m]
        have hin : ∀ k : Fin 3, (∫ x : Space3, ∑ m : Fin 3,
            (eps3 i k m * (A i j x * sd3 m (B k j) x) +
              eps3 j k m * (A i j x * sd3 m (B k i) x))) =
            (∑ m : Fin 3, eps3 i k m * ∫ x : Space3, A i j x * sd3 m (B k j) x) +
            (∑ m : Fin 3, eps3 j k m * ∫ x : Space3, A i j x * sd3 m (B k i) x) := fun k ↦ by
          rw [MeasureTheory.integral_finsetSum _ fun m _ ↦ hintm k m]
          simp_rw [MeasureTheory.integral_add ((integrable_schwartz3_mul _ _).const_mul _)
            ((integrable_schwartz3_mul _ _).const_mul _),
            MeasureTheory.integral_const_mul, Finset.sum_add_distrib]
        simp_rw [hin, Finset.sum_add_distrib]
      simp_rw [hterm, Finset.sum_add_distrib]
    have hc1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        eps3 i k m * ∫ x : Space3, f i j x * sd3 m (g k j) x) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          eps3 i k m * ∫ x : Space3, sd3 m (f k j) x * g i j x := by
      simp_rw [integral_mul_sd3_eq_neg]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eps3_swap_fst_snd i k m]; ring
    have hc2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        eps3 j k m * ∫ x : Space3, f i j x * sd3 m (g k i) x) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          eps3 j k m * ∫ x : Space3, sd3 m (f k i) x * g i j x := by
      simp_rw [integral_mul_sd3_eq_neg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eps3_swap_fst_snd k j m, hf i j, hg k i]; ring
    have hm : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, tensorCurlSym f i j x * g i j x) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, g i j x * tensorCurlSym f i j x := by
      simp_rw [mul_comm]
    rw [hsplit f g, hm, hsplit g f, hc1, hc2]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_ <;>
      simp_rw [mul_comm (g _ _ _)]
  have htr : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, f i j x * tensorTracePart g i j x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, tensorTracePart f i j x * g i j x := by
    have hsplit : ∀ (A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)),
        (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, A i j x * tensorTracePart B i j x) =
          ∑ i : Fin 3, ∑ k : Fin 3, ∫ x : Space3, A i i x * B k k x := by
      intro A B
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hj : ∀ j : Fin 3, (∫ x : Space3, A i j x * tensorTracePart B i j x) =
          eta3 i j • ∫ x : Space3, A i j x * symTensorTrace3 B x := fun j ↦ by
        have heq : (fun x : Space3 ↦ A i j x * tensorTracePart B i j x) =
            fun x ↦ eta3 i j * (A i j x * symTensorTrace3 B x) := by
          ext x; simp only [tensorTracePart_apply]; ring
        rw [heq, MeasureTheory.integral_const_mul, smul_eq_mul]
      simp_rw [hj, sum_eta3_smul_left i]
      have hsum : (fun x : Space3 ↦ A i i x * symTensorTrace3 B x) =
          fun x ↦ ∑ k : Fin 3, A i i x * B k k x := by
        ext x; simp only [symTensorTrace3_apply, Finset.mul_sum]
      rw [hsum, MeasureTheory.integral_finsetSum _ fun k _ ↦ integrable_schwartz3_mul _ _]
    have hm : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, tensorTracePart f i j x * g i j x) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, g i j x * tensorTracePart f i j x := by
      simp_rw [mul_comm]
    rw [hsplit f g, hm, hsplit g f, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_comm (f i i _)]
  have hsplitSide : ∀ (A B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)),
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, A i j x * stage2BracketOp μ B i j x) =
        2 * (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, A i j x * B i j x) -
          2 * (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, A i j x * tensorTracePart B i j x) +
          (1 / μ) * 2 *
            (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, A i j x * tensorCurlSym B i j x) := by
    intro A B
    have hterm : ∀ i j : Fin 3, (∫ x : Space3, A i j x * stage2BracketOp μ B i j x) =
        2 * (∫ x : Space3, A i j x * B i j x) -
          2 * (∫ x : Space3, A i j x * tensorTracePart B i j x) +
          (1 / μ) * 2 * (∫ x : Space3, A i j x * tensorCurlSym B i j x) := by
      intro i j
      have hintL : MeasureTheory.Integrable
          (fun x : Space3 ↦ 2 * (A i j x * B i j x) - 2 * (A i j x * tensorTracePart B i j x)) :=
        ((integrable_schwartz3_mul _ _).const_mul _).sub
          ((integrable_schwartz3_mul _ _).const_mul _)
      have hintR : MeasureTheory.Integrable
          (fun x : Space3 ↦ (1 / μ) * 2 * (A i j x * tensorCurlSym B i j x)) :=
        (integrable_schwartz3_mul _ _).const_mul _
      have heq : (fun x : Space3 ↦ A i j x * stage2BracketOp μ B i j x) =
          fun x ↦ (2 * (A i j x * B i j x) - 2 * (A i j x * tensorTracePart B i j x)) +
            (1 / μ) * 2 * (A i j x * tensorCurlSym B i j x) := by
        ext x; simp only [stage2BracketOp_apply]; ring
      rw [heq, MeasureTheory.integral_add hintL hintR,
        MeasureTheory.integral_sub ((integrable_schwartz3_mul _ _).const_mul _)
          ((integrable_schwartz3_mul _ _).const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hR' : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, stage2BracketOp μ f i j x * g i j x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, g i j x * stage2BracketOp μ f i j x := by
    simp_rw [mul_comm]
  have hfg : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, f i j x * g i j x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Space3, g i j x * f i j x := by
    simp_rw [mul_comm]
  rw [hint, hint, hR', hsplitSide f g, hsplitSide g f, htr, hcurl, hfg]
  simp_rw [mul_comm (g _ _ _)]

end StageTwoOperators

section GreenNumeratorAndInversion

/-- Fourth-order scalar denominator operator `Ξ_op = -μ² (∇² + μ²)(∇² + μ²/4)`. -/
def xiOp (μ : ℝ) : 𝓢(Space3, ℝ) →L[ℝ] 𝓢(Space3, ℝ) :=
  (-μ ^ 2) •
    ((slap3 + (μ ^ 2) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ)) ∘L
      (slap3 + (μ ^ 2 / 4) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ)))

theorem xiOp_def (μ : ℝ) :
    xiOp μ = (-μ ^ 2) •
      ((slap3 + (μ ^ 2) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ)) ∘L
        (slap3 + (μ ^ 2 / 4) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ))) := by rw [xiOp]

theorem xiOp_apply (μ : ℝ) (f : 𝓢(Space3, ℝ)) :
    xiOp μ f =
      (-μ ^ 2) • (slap3 (slap3 f) + (5 * μ ^ 2 / 4) • slap3 f + (μ ^ 4 / 4) • f) := by
  rw [xiOp_def]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
  ext x
  simp only [smul_apply, smul_eq_mul, add_apply]
  ring

private def slapMu (μ : ℝ) : 𝓢(Space3, ℝ) →L[ℝ] 𝓢(Space3, ℝ) :=
  slap3 + (μ ^ 2) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ)

/-- Green numerator `G_num` matching `Ξ * \eqref{GB3}` in `arXiv:2301.00787v1`, lines 257-268. -/
def greenNumerator (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  let sMu : 𝓢(Space3, ℝ) →L[ℝ] 𝓢(Space3, ℝ) :=
    slap3 + (μ ^ 2) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ)
  xiOp μ ((1 / 4 : ℝ) • (f i j + f j i - tensorTracePart f i j)) +
    (μ ^ 2 / 4) • ∑ k : Fin 3, ∑ l : Fin 3,
      ((eta3 i k * eta3 j l + eta3 i l * eta3 j k - eta3 i j * eta3 k l) •
          slap3 (sMu (f k l)) +
        eta3 i j • sd3 k (sd3 l (sMu (f k l))) +
        eta3 k l • sd3 i (sd3 j (sMu (f k l))) -
        (3 : ℝ) • sd3 i (sd3 j (sd3 k (sd3 l (f k l)))) -
        (3 * μ ^ 2 / 4) •
          (eta3 i k • sd3 j (sd3 l (f k l)) + eta3 i l • sd3 j (sd3 k (f k l)) +
            eta3 j k • sd3 i (sd3 l (f k l)) + eta3 j l • sd3 i (sd3 k (f k l))) +
        (μ / 4) • ∑ m : Fin 3,
          ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
            eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sMu (sd3 m (f k l)) +
           (3 : ℝ) •
             (eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
              eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
              eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))) +
              eps3 j l m • sd3 i (sd3 k (sd3 m (f k l))))))

theorem greenNumerator_def (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    greenNumerator μ f i j =
      let sMu : 𝓢(Space3, ℝ) →L[ℝ] 𝓢(Space3, ℝ) :=
        slap3 + (μ ^ 2) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ)
      xiOp μ ((1 / 4 : ℝ) • (f i j + f j i - tensorTracePart f i j)) +
        (μ ^ 2 / 4) • ∑ k : Fin 3, ∑ l : Fin 3,
          ((eta3 i k * eta3 j l + eta3 i l * eta3 j k - eta3 i j * eta3 k l) •
              slap3 (sMu (f k l)) +
            eta3 i j • sd3 k (sd3 l (sMu (f k l))) +
            eta3 k l • sd3 i (sd3 j (sMu (f k l))) -
            (3 : ℝ) • sd3 i (sd3 j (sd3 k (sd3 l (f k l)))) -
            (3 * μ ^ 2 / 4) •
              (eta3 i k • sd3 j (sd3 l (f k l)) + eta3 i l • sd3 j (sd3 k (f k l)) +
                eta3 j k • sd3 i (sd3 l (f k l)) + eta3 j l • sd3 i (sd3 k (f k l))) +
            (μ / 4) • ∑ m : Fin 3,
              ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
                eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • sMu (sd3 m (f k l)) +
               (3 : ℝ) •
                 (eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
                  eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
                  eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))) +
                  eps3 j l m • sd3 i (sd3 k (sd3 m (f k l)))))) := by
  rw [greenNumerator]

theorem greenNumerator_symm (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    greenNumerator μ f i j = greenNumerator μ f j i := by
  simp only [greenNumerator_def]
  change xiOp μ ((1 / 4 : ℝ) • (f i j + f j i - tensorTracePart f i j)) +
      (μ ^ 2 / 4) • ∑ k : Fin 3, ∑ l : Fin 3,
        ((eta3 i k * eta3 j l + eta3 i l * eta3 j k - eta3 i j * eta3 k l) •
            slap3 (slapMu μ (f k l)) +
          eta3 i j • sd3 k (sd3 l (slapMu μ (f k l))) +
          eta3 k l • sd3 i (sd3 j (slapMu μ (f k l))) -
          (3 : ℝ) • sd3 i (sd3 j (sd3 k (sd3 l (f k l)))) -
          (3 * μ ^ 2 / 4) •
            (eta3 i k • sd3 j (sd3 l (f k l)) + eta3 i l • sd3 j (sd3 k (f k l)) +
              eta3 j k • sd3 i (sd3 l (f k l)) + eta3 j l • sd3 i (sd3 k (f k l))) +
          (μ / 4) • ∑ m : Fin 3,
            ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
              eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • slapMu μ (sd3 m (f k l)) +
             (3 : ℝ) •
               (eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
                eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
                eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))) +
                eps3 j l m • sd3 i (sd3 k (sd3 m (f k l)))))) = _
  congr 1
  · congr 2; rw [add_comm (f i j), tensorTracePart_symm f i j]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 : eta3 i k * eta3 j l + eta3 i l * eta3 j k - eta3 i j * eta3 k l =
        eta3 j k * eta3 i l + eta3 j l * eta3 i k - eta3 j i * eta3 k l := by
      rw [eta3_symm j i]; ring
    have h6 : ∀ m : Fin 3,
        ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
            eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • slapMu μ (sd3 m (f k l)) +
         (3 : ℝ) • (eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
           eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
           eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))) +
           eps3 j l m • sd3 i (sd3 k (sd3 m (f k l))))) =
        ((eps3 j k m * eta3 i l + eps3 i k m * eta3 j l +
            eps3 j l m * eta3 i k + eps3 i l m * eta3 j k) • slapMu μ (sd3 m (f k l)) +
         (3 : ℝ) • (eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
           eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
           eps3 j l m • sd3 i (sd3 k (sd3 m (f k l))) +
           eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))))) := by
      intro m
      have hsc : eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
            eps3 i l m * eta3 j k + eps3 j l m * eta3 i k =
          eps3 j k m * eta3 i l + eps3 i k m * eta3 j l +
            eps3 j l m * eta3 i k + eps3 i l m * eta3 j k := by ring
      rw [hsc]; congr 2; abel
    simp_rw [h1, eta3_symm i j, sd3_comm i j (slapMu μ (f k l)),
      sd3_comm i j (sd3 k (sd3 l (f k l))), h6]
    congr 3; abel

private def tDiv (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i : Fin 3) : 𝓢(Space3, ℝ) :=
  ∑ k : Fin 3, sd3 k (f i k)

private def tDivDiv (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : 𝓢(Space3, ℝ) :=
  ∑ k : Fin 3, ∑ l : Fin 3, sd3 k (sd3 l (f k l))

private def tDivSym (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  sd3 i (tDiv f j) + sd3 j (tDiv f i)

private def tTraceDD (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  eta3 i j • tDivDiv f

private def tHessTr (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  sd3 i (sd3 j (symTensorTrace3 f))

private def tHessDD (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  sd3 i (sd3 j (tDivDiv f))

private def tCurlDiv (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i : Fin 3) : 𝓢(Space3, ℝ) :=
  ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (tDiv f k)

private def tDivCurlSym (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  sd3 i (tCurlDiv f j) + sd3 j (tCurlDiv f i)

private lemma sum_eps3_symm_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    {s : Fin 3 → Fin 3 → M} (hs : ∀ a b, s a b = s b a) (i : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • s a b = 0 := by
  have hneg : (∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • s a b) =
      -(∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • s a b) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [eps3_swap_snd_trd i b a, hs b a, neg_smul]
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at hneg
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp hneg

private lemma tensorCurlSym_half_tensorCurlSym {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • sd3 b (tensorCurlSym f a j)) =
      (-2 : ℝ) • slap3 (f i j) + (2 : ℝ) • sd3 i (tDiv f j) + sd3 j (tDiv f i) +
        slap3 (tensorTracePart f i j) - tTraceDD f i j - tHessTr f i j := by
  have hterm : ∀ a b : Fin 3,
      eps3 i a b • sd3 b (tensorCurlSym f a j) =
        (∑ k : Fin 3, ∑ m : Fin 3, (eps3 i a b * eps3 a k m) • sd3 b (sd3 m (f k j))) +
          ∑ k : Fin 3, ∑ m : Fin 3, (eps3 i a b * eps3 j k m) • sd3 b (sd3 m (f k a)) := by
    intro a b
    simp only [tensorCurlSym_def, map_sum, map_smul, map_add, Finset.smul_sum, smul_add,
      smul_smul, Finset.sum_add_distrib]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hP1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
      (eps3 i a b * eps3 a k m) • sd3 b (sd3 m (f k j))) =
      sd3 i (tDiv f j) - slap3 (f i j) := by
    rw [Finset.sum_comm]
    have hreord : (∑ b : Fin 3, ∑ a : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        (eps3 i a b * eps3 a k m) • sd3 b (sd3 m (f k j))) =
        ∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          (∑ a : Fin 3, eps3 i a b * eps3 a k m) • sd3 b (sd3 m (f k j)) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_smul ..).symm
    have hcontr : ∀ b k m : Fin 3,
        (∑ a : Fin 3, eps3 i a b * eps3 a k m) = eta3 i m * eta3 b k - eta3 i k * eta3 b m := by
      intro b k m
      have hs : (∑ a : Fin 3, eps3 i a b * eps3 a k m) =
          -(∑ a : Fin 3, eps3 a i b * eps3 a k m) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [eps3_swap_fst_snd i a b, neg_mul]
      rw [hs, sum_eps3_mul_eps3_fst i b k m]
      simp only [eta3_def]; ring
    simp_rw [hreord, hcontr, sub_smul, Finset.sum_sub_distrib]
    have ha : (∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        (eta3 i m * eta3 b k) • sd3 b (sd3 m (f k j))) = sd3 i (tDiv f j) := by
      have hi : ∀ b k : Fin 3, (∑ m : Fin 3, (eta3 i m * eta3 b k) • sd3 b (sd3 m (f k j))) =
          eta3 b k • sd3 i (sd3 b (f k j)) := fun b k ↦ by
        have hm : ∀ m : Fin 3, (eta3 i m * eta3 b k) • sd3 b (sd3 m (f k j)) =
            eta3 b k • (eta3 i m • sd3 m (sd3 b (f k j))) := fun m ↦ by
          rw [sd3_comm b m, mul_comm, mul_smul]
        simp_rw [hm, ← Finset.smul_sum, sum_eta3_smul_left i]
      simp_rw [hi]
      rw [Finset.sum_comm]
      simp_rw [sum_eta3_smul_right _ fun b ↦ sd3 i (sd3 b (f _ j)), tDiv, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hf j k]
    have hb : (∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        (eta3 i k * eta3 b m) • sd3 b (sd3 m (f k j))) = slap3 (f i j) := by
      have hi : ∀ b k : Fin 3, (∑ m : Fin 3, (eta3 i k * eta3 b m) • sd3 b (sd3 m (f k j))) =
          eta3 i k • sd3 b (sd3 b (f k j)) := fun b k ↦ by
        simp_rw [mul_smul, ← Finset.smul_sum, sum_eta3_smul_left b]
      simp_rw [hi]
      rw [Finset.sum_comm]
      simp_rw [← Finset.smul_sum, sum_eta3_smul_left i, slap3_eq_sum_sd3]
    rw [ha, hb]
  have hP2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
      (eps3 i a b * eps3 j k m) • sd3 b (sd3 m (f k a))) =
      slap3 (tensorTracePart f i j) - tTraceDD f i j - slap3 (f i j) + sd3 j (tDiv f i) +
        sd3 i (tDiv f j) - tHessTr f i j := by
    have hdet : ∀ a b k m : Fin 3,
        (eps3 i a b * eps3 j k m) • sd3 b (sd3 m (f k a)) =
          eta3 i j • (eta3 a k • (eta3 b m • sd3 b (sd3 m (f k a)))) -
          eta3 i j • (eta3 a m • (eta3 b k • sd3 b (sd3 m (f k a)))) -
          eta3 i k • (eta3 a j • (eta3 b m • sd3 b (sd3 m (f k a)))) +
          eta3 i k • (eta3 a m • (eta3 b j • sd3 b (sd3 m (f k a)))) +
          eta3 i m • (eta3 a j • (eta3 b k • sd3 b (sd3 m (f k a)))) -
          eta3 i m • (eta3 a k • (eta3 b j • sd3 b (sd3 m (f k a)))) := by
      intro a b k m
      rw [eps3_mul_eps3_eq_sum]
      simp only [eta3_def, ← mul_smul, ← sub_smul, ← add_smul]
      congr 1; ring
    simp only [hdet, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have t1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        eta3 i j • (eta3 a k • (eta3 b m • sd3 b (sd3 m (f k a))))) =
        slap3 (tensorTracePart f i j) := by
      have hm : ∀ a b k : Fin 3,
          (∑ m : Fin 3, eta3 i j • (eta3 a k • (eta3 b m • sd3 b (sd3 m (f k a))))) =
            eta3 i j • (eta3 a k • sd3 b (sd3 b (f k a))) := fun a b k ↦ by
        simp_rw [← Finset.smul_sum, sum_eta3_smul_left b]
      have hk : ∀ a b : Fin 3, (∑ k : Fin 3, eta3 i j • (eta3 a k • sd3 b (sd3 b (f k a)))) =
          eta3 i j • sd3 b (sd3 b (f a a)) := fun a b ↦ by
        simp_rw [← Finset.smul_sum, sum_eta3_smul_left a]
      simp_rw [hm, hk, ← Finset.smul_sum, ← slap3_eq_sum_sd3]
      rw [tensorTracePart_def, symTensorTrace3_def, map_smul, map_sum]
    have t2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        eta3 i j • (eta3 a m • (eta3 b k • sd3 b (sd3 m (f k a))))) = tTraceDD f i j := by
      have hm : ∀ a b k : Fin 3,
          (∑ m : Fin 3, eta3 i j • (eta3 a m • (eta3 b k • sd3 b (sd3 m (f k a))))) =
            eta3 i j • (eta3 b k • sd3 b (sd3 a (f k a))) := fun a b k ↦ by
        simp_rw [← Finset.smul_sum, sum_eta3_smul_left a]
      simp_rw [hm, ← Finset.smul_sum]
      rw [Finset.sum_comm]
      have hk : ∀ b a : Fin 3, (∑ k : Fin 3, eta3 b k • sd3 b (sd3 a (f k a))) =
          sd3 b (sd3 a (f b a)) := fun b a ↦ sum_eta3_smul_left b fun k ↦ sd3 b (sd3 a (f k a))
      simp_rw [hk, tTraceDD, tDivDiv]
    have t3 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        eta3 i k • (eta3 a j • (eta3 b m • sd3 b (sd3 m (f k a))))) = slap3 (f i j) := by
      have hm : ∀ a b k : Fin 3,
          (∑ m : Fin 3, eta3 i k • (eta3 a j • (eta3 b m • sd3 b (sd3 m (f k a))))) =
            eta3 i k • (eta3 a j • sd3 b (sd3 b (f k a))) := fun a b k ↦ by
        simp_rw [← Finset.smul_sum, sum_eta3_smul_left b]
      have hk : ∀ a b : Fin 3, (∑ k : Fin 3, eta3 i k • (eta3 a j • sd3 b (sd3 b (f k a)))) =
          eta3 a j • sd3 b (sd3 b (f i a)) := fun a b ↦ by
        simp_rw [smul_comm (eta3 i _) (eta3 a j), ← Finset.smul_sum, sum_eta3_smul_left i]
      simp_rw [hm, hk]
      rw [Finset.sum_comm]
      simp_rw [sum_eta3_smul_right j, slap3_eq_sum_sd3]
    have t4 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        eta3 i k • (eta3 a m • (eta3 b j • sd3 b (sd3 m (f k a))))) = sd3 j (tDiv f i) := by
      have hm : ∀ a b k : Fin 3,
          (∑ m : Fin 3, eta3 i k • (eta3 a m • (eta3 b j • sd3 b (sd3 m (f k a))))) =
            eta3 i k • (eta3 b j • sd3 b (sd3 a (f k a))) := fun a b k ↦ by
        simp_rw [← Finset.smul_sum, sum_eta3_smul_left a]
      have hk : ∀ a b : Fin 3, (∑ k : Fin 3, eta3 i k • (eta3 b j • sd3 b (sd3 a (f k a)))) =
          eta3 b j • sd3 b (sd3 a (f i a)) := fun a b ↦ by
        simp_rw [smul_comm (eta3 i _) (eta3 b j), ← Finset.smul_sum, sum_eta3_smul_left i]
      simp_rw [hm, hk, sum_eta3_smul_right j, tDiv, map_sum]
    have t5 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        eta3 i m • (eta3 a j • (eta3 b k • sd3 b (sd3 m (f k a))))) = sd3 i (tDiv f j) := by
      have hm : ∀ a b k : Fin 3,
          (∑ m : Fin 3, eta3 i m • (eta3 a j • (eta3 b k • sd3 b (sd3 m (f k a))))) =
            eta3 a j • (eta3 b k • sd3 i (sd3 b (f k a))) := fun a b k ↦ by
        have hs : ∀ m : Fin 3,
            eta3 i m • (eta3 a j • (eta3 b k • sd3 b (sd3 m (f k a)))) =
              eta3 a j • (eta3 b k • (eta3 i m • sd3 m (sd3 b (f k a)))) := fun m ↦ by
          rw [sd3_comm b m, smul_comm (eta3 i m), smul_comm (eta3 i m)]
        simp_rw [hs, ← Finset.smul_sum, sum_eta3_smul_left i]
      have hk : ∀ a b : Fin 3, (∑ k : Fin 3, eta3 a j • (eta3 b k • sd3 i (sd3 b (f k a)))) =
          eta3 a j • sd3 i (sd3 b (f b a)) := fun a b ↦ by
        simp_rw [← Finset.smul_sum]
        rw [sum_eta3_smul_left b]
      simp_rw [hm, hk]
      rw [Finset.sum_comm]
      simp_rw [sum_eta3_smul_right j, tDiv, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hf j k]
    have t6 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        eta3 i m • (eta3 a k • (eta3 b j • sd3 b (sd3 m (f k a))))) = tHessTr f i j := by
      have hm : ∀ a b k : Fin 3,
          (∑ m : Fin 3, eta3 i m • (eta3 a k • (eta3 b j • sd3 b (sd3 m (f k a))))) =
            eta3 a k • (eta3 b j • sd3 i (sd3 b (f k a))) := fun a b k ↦ by
        have hs : ∀ m : Fin 3,
            eta3 i m • (eta3 a k • (eta3 b j • sd3 b (sd3 m (f k a)))) =
              eta3 a k • (eta3 b j • (eta3 i m • sd3 m (sd3 b (f k a)))) := fun m ↦ by
          rw [sd3_comm b m, smul_comm (eta3 i m), smul_comm (eta3 i m)]
        simp_rw [hs, ← Finset.smul_sum, sum_eta3_smul_left i]
      have hk : ∀ a b : Fin 3, (∑ k : Fin 3, eta3 a k • (eta3 b j • sd3 i (sd3 b (f k a)))) =
          eta3 b j • sd3 i (sd3 b (f a a)) := fun a b ↦ by
        simp_rw [smul_comm (eta3 a _) (eta3 b j), ← Finset.smul_sum, sum_eta3_smul_left a]
      simp_rw [hm, hk, sum_eta3_smul_right j, tHessTr, symTensorTrace3_def, map_sum]
    rw [t1, t2, t3, t4, t5, t6]
  rw [hP1, hP2]
  ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring

/-- Double symmetric curl contraction identity `C(C f)_{ij}` on symmetric 3D spatial Schwartz
tensors. -/
theorem tensorCurlSym_tensorCurlSym {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    tensorCurlSym (tensorCurlSym f) i j =
      (-4 : ℝ) • slap3 (f i j) +
        (3 : ℝ) • (sd3 i (∑ k : Fin 3, sd3 k (f j k)) +
          sd3 j (∑ k : Fin 3, sd3 k (f i k))) +
        (2 : ℝ) • slap3 (tensorTracePart f i j) -
        (2 : ℝ) • (eta3 i j • ∑ k : Fin 3, ∑ l : Fin 3, sd3 k (sd3 l (f k l))) -
        (2 : ℝ) • sd3 i (sd3 j (symTensorTrace3 f)) := by
  have hsplit : tensorCurlSym (tensorCurlSym f) i j =
      (∑ a : Fin 3, ∑ b : Fin 3, eps3 i a b • sd3 b (tensorCurlSym f a j)) +
        (∑ a : Fin 3, ∑ b : Fin 3, eps3 j a b • sd3 b (tensorCurlSym f a i)) := by
    rw [tensorCurlSym_def]; simp_rw [Finset.sum_add_distrib]
  rw [hsplit, tensorCurlSym_half_tensorCurlSym hf i j, tensorCurlSym_half_tensorCurlSym hf j i,
    hf j i, tensorTracePart_symm f j i]
  have hth : tHessTr f j i = tHessTr f i j := by simp only [tHessTr, sd3_comm j i]
  have htd : tTraceDD f j i = tTraceDD f i j := by simp only [tTraceDD, eta3_symm j i]
  rw [hth, htd, tHessTr, tTraceDD, tDivDiv]
  ext x
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  have hd1 : tDiv f i x = ∑ k : Fin 3, sd3 k (f i k) x := by simp [tDiv]
  have hd2 : tDiv f j x = ∑ k : Fin 3, sd3 k (f j k) x := by simp [tDiv]
  simp only [tDiv]
  ring

private lemma tensorCurlSym_tensorCurlSym_nf {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    tensorCurlSym (tensorCurlSym f) i j =
      (-4 : ℝ) • slap3 (f i j) + (3 : ℝ) • tDivSym f i j +
        (2 : ℝ) • slap3 (tensorTracePart f i j) - (2 : ℝ) • tTraceDD f i j -
        (2 : ℝ) • tHessTr f i j :=
  tensorCurlSym_tensorCurlSym hf i j

private lemma tensorCurlSym_comp {L : 𝓢(Space3, ℝ) →L[ℝ] 𝓢(Space3, ℝ)}
    (hL : ∀ m g, sd3 m (L g) = L (sd3 m g))
    (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (fun a b ↦ L (f a b)) i j = L (tensorCurlSym f i j) := by
  simp only [tensorCurlSym_def, hL, map_sum, map_add, map_smul]

private lemma tensorTracePart_comp (L : 𝓢(Space3, ℝ) →L[ℝ] 𝓢(Space3, ℝ))
    (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorTracePart (fun a b ↦ L (f a b)) i j = L (tensorTracePart f i j) := by
  simp only [tensorTracePart_def, symTensorTrace3_def, map_smul, map_sum]

private lemma sd3_slapMu (μ : ℝ) (m : Fin 3) (g : 𝓢(Space3, ℝ)) :
    sd3 m (slapMu μ g) = slapMu μ (sd3 m g) := by
  simp only [slapMu, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    sd3_slap3]

private lemma sd3_xiOp (μ : ℝ) (m : Fin 3) (g : 𝓢(Space3, ℝ)) :
    sd3 m (xiOp μ g) = xiOp μ (sd3 m g) := by
  simp only [xiOp_apply, map_smul, map_add, sd3_slap3]

private lemma greenNumerator_eq_normalForm (μ : ℝ) {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    greenNumerator μ f i j =
      xiOp μ ((1 / 2 : ℝ) • f i j - (1 / 4 : ℝ) • tensorTracePart f i j) +
        (μ ^ 2 / 4) •
          ((2 : ℝ) • slap3 (slapMu μ (f i j)) - slap3 (slapMu μ (tensorTracePart f i j)) +
            slapMu μ (tTraceDD f i j) + slapMu μ (tHessTr f i j) - (3 : ℝ) • tHessDD f i j -
            (3 * μ ^ 2 / 2) • tDivSym f i j + (μ / 2) • slapMu μ (tensorCurlSym f i j) +
            (3 * μ / 2) • tDivCurlSym f i j) := by
  rw [greenNumerator_def]
  change xiOp μ ((1 / 4 : ℝ) • (f i j + f j i - tensorTracePart f i j)) +
      (μ ^ 2 / 4) • ∑ k : Fin 3, ∑ l : Fin 3, _ = _
  have h0 : (1 / 4 : ℝ) • (f i j + f j i - tensorTracePart f i j) =
      (1 / 2 : ℝ) • f i j - (1 / 4 : ℝ) • tensorTracePart f i j := by
    rw [hf j i, ← two_smul ℝ, smul_sub, smul_smul]; norm_num
  have hs_sym : ∀ k l, slapMu μ (f k l) = slapMu μ (f l k) := fun k l ↦ by rw [hf k l]
  have h1a : (∑ k : Fin 3, ∑ l : Fin 3,
      (eta3 i k * eta3 j l + eta3 i l * eta3 j k - eta3 i j * eta3 k l) •
        slap3 (slapMu μ (f k l))) =
      (2 : ℝ) • slap3 (slapMu μ (f i j)) - slap3 (slapMu μ (tensorTracePart f i j)) := by
    have ht : ∀ k l : Fin 3,
        (eta3 i k * eta3 j l + eta3 i l * eta3 j k - eta3 i j * eta3 k l) •
          slap3 (slapMu μ (f k l)) =
        eta3 i k • (eta3 j l • slap3 (slapMu μ (f k l))) +
          eta3 i l • (eta3 j k • slap3 (slapMu μ (f k l))) -
          eta3 i j • (eta3 k l • slap3 (slapMu μ (f k l))) := fun k l ↦ by
      simp only [sub_smul, add_smul, mul_smul]
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : (∑ k : Fin 3, ∑ l : Fin 3, eta3 i k • (eta3 j l • slap3 (slapMu μ (f k l)))) =
        slap3 (slapMu μ (f i j)) := by
      have hk : ∀ k : Fin 3, (∑ l : Fin 3, eta3 i k • (eta3 j l • slap3 (slapMu μ (f k l)))) =
          eta3 i k • slap3 (slapMu μ (f k j)) := fun k ↦ by
        rw [← Finset.smul_sum, sum_eta3_smul_left j]
      simp_rw [hk, sum_eta3_smul_left i]
    have hb : (∑ k : Fin 3, ∑ l : Fin 3, eta3 i l • (eta3 j k • slap3 (slapMu μ (f k l)))) =
        slap3 (slapMu μ (f i j)) := by
      rw [Finset.sum_comm]
      have hl : ∀ l : Fin 3, (∑ k : Fin 3, eta3 i l • (eta3 j k • slap3 (slapMu μ (f k l)))) =
          eta3 i l • slap3 (slapMu μ (f j l)) := fun l ↦ by
        rw [← Finset.smul_sum, sum_eta3_smul_left j]
      simp_rw [hl, sum_eta3_smul_left i, hs_sym j i]
    have hc : (∑ k : Fin 3, ∑ l : Fin 3, eta3 i j • (eta3 k l • slap3 (slapMu μ (f k l)))) =
        slap3 (slapMu μ (tensorTracePart f i j)) := by
      have hk : ∀ k : Fin 3, (∑ l : Fin 3, eta3 i j • (eta3 k l • slap3 (slapMu μ (f k l)))) =
          eta3 i j • slap3 (slapMu μ (f k k)) := fun k ↦ by
        rw [← Finset.smul_sum, sum_eta3_smul_left k]
      simp_rw [hk, ← Finset.smul_sum, tensorTracePart_def, symTensorTrace3_def, map_smul, map_sum]
    rw [ha, hb, hc, ← two_smul ℝ]
  have h1b : (∑ k : Fin 3, ∑ l : Fin 3, eta3 i j • sd3 k (sd3 l (slapMu μ (f k l)))) =
      slapMu μ (tTraceDD f i j) := by
    simp_rw [← Finset.smul_sum, sd3_slapMu μ, tTraceDD, tDivDiv, map_smul, map_sum]
  have h1c : (∑ k : Fin 3, ∑ l : Fin 3, eta3 k l • sd3 i (sd3 j (slapMu μ (f k l)))) =
      slapMu μ (tHessTr f i j) := by
    have hk : ∀ k : Fin 3, (∑ l : Fin 3, eta3 k l • sd3 i (sd3 j (slapMu μ (f k l)))) =
        sd3 i (sd3 j (slapMu μ (f k k))) := fun k ↦ sum_eta3_smul_left k _
    simp_rw [hk, sd3_slapMu μ, tHessTr, symTensorTrace3_def, map_sum]
  have h2a : (∑ k : Fin 3, ∑ l : Fin 3, (3 : ℝ) • sd3 i (sd3 j (sd3 k (sd3 l (f k l))))) =
      (3 : ℝ) • tHessDD f i j := by
    simp_rw [← Finset.smul_sum, tHessDD, tDivDiv, map_sum]
  have h2b : (∑ k : Fin 3, ∑ l : Fin 3, (3 * μ ^ 2 / 4) •
      (eta3 i k • sd3 j (sd3 l (f k l)) + eta3 i l • sd3 j (sd3 k (f k l)) +
        eta3 j k • sd3 i (sd3 l (f k l)) + eta3 j l • sd3 i (sd3 k (f k l)))) =
      (3 * μ ^ 2 / 2) • tDivSym f i j := by
    simp_rw [← Finset.smul_sum, Finset.sum_add_distrib]
    have s1 : (∑ k : Fin 3, ∑ l : Fin 3, eta3 i k • sd3 j (sd3 l (f k l))) =
        sd3 j (tDiv f i) := by
      simp_rw [← Finset.smul_sum, sum_eta3_smul_left i, tDiv, map_sum]
    have s2 : (∑ k : Fin 3, ∑ l : Fin 3, eta3 i l • sd3 j (sd3 k (f k l))) =
        sd3 j (tDiv f i) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.smul_sum, sum_eta3_smul_left i, tDiv, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k i]
    have s3 : (∑ k : Fin 3, ∑ l : Fin 3, eta3 j k • sd3 i (sd3 l (f k l))) =
        sd3 i (tDiv f j) := by
      simp_rw [← Finset.smul_sum, sum_eta3_smul_left j, tDiv, map_sum]
    have s4 : (∑ k : Fin 3, ∑ l : Fin 3, eta3 j l • sd3 i (sd3 k (f k l))) =
        sd3 i (tDiv f j) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.smul_sum, sum_eta3_smul_left j, tDiv, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k j]
    rw [s1, s2, s3, s4]
    have hsum : sd3 j (tDiv f i) + sd3 j (tDiv f i) + sd3 i (tDiv f j) + sd3 i (tDiv f j) =
        (2 : ℝ) • tDivSym f i j := by rw [tDivSym, two_smul]; abel
    rw [hsum, smul_smul]; ring_nf
  have h3a : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      (eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
        eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • slapMu μ (sd3 m (f k l))) =
      (2 : ℝ) • slapMu μ (tensorCurlSym f i j) := by
    simp_rw [← sd3_slapMu μ, sum_eps3_eta3_sd3_eq_two_smul_tensorCurlSym hs_sym i j,
      tensorCurlSym_comp (sd3_slapMu μ) f i j]
  have h3b : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      (3 : ℝ) • (eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
        eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
        eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))) +
        eps3 j l m • sd3 i (sd3 k (sd3 m (f k l))))) =
      (6 : ℝ) • tDivCurlSym f i j := by
    have c1 : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        eps3 i k m • sd3 j (sd3 l (sd3 m (f k l)))) = sd3 j (tCurlDiv f i) := by
      simp_rw [tCurlDiv, tDiv, map_sum, map_smul, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [Finset.smul_sum, sd3_comm _ m]
    have c2 : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        eps3 j k m • sd3 i (sd3 l (sd3 m (f k l)))) = sd3 i (tCurlDiv f j) := by
      simp_rw [tCurlDiv, tDiv, map_sum, map_smul, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [Finset.smul_sum, sd3_comm _ m]
    have c3 : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        eps3 i l m • sd3 j (sd3 k (sd3 m (f k l)))) = sd3 j (tCurlDiv f i) := by
      rw [Finset.sum_comm]; simp_rw [hf _ _]; exact c1
    have c4 : (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        eps3 j l m • sd3 i (sd3 k (sd3 m (f k l)))) = sd3 i (tCurlDiv f j) := by
      rw [Finset.sum_comm]; simp_rw [hf _ _]; exact c2
    simp only [← Finset.smul_sum, Finset.sum_add_distrib]
    rw [c1, c2, c3, c4]
    ext x; simp only [smul_apply, smul_eq_mul, add_apply, tDivCurlSym]; ring
  have h3s : (∑ k : Fin 3, ∑ l : Fin 3, (μ / 4) • ∑ m : Fin 3,
      ((eps3 i k m * eta3 j l + eps3 j k m * eta3 i l +
        eps3 i l m * eta3 j k + eps3 j l m * eta3 i k) • slapMu μ (sd3 m (f k l)) +
       (3 : ℝ) • (eps3 i k m • sd3 j (sd3 l (sd3 m (f k l))) +
         eps3 j k m • sd3 i (sd3 l (sd3 m (f k l))) +
         eps3 i l m • sd3 j (sd3 k (sd3 m (f k l))) +
         eps3 j l m • sd3 i (sd3 k (sd3 m (f k l)))))) =
      (μ / 2) • slapMu μ (tensorCurlSym f i j) + (3 * μ / 2) • tDivCurlSym f i j := by
    simp_rw [← Finset.smul_sum, Finset.sum_add_distrib]
    rw [h3a, h3b, smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hsmu : slap3 + (μ ^ 2) • ContinuousLinearMap.id ℝ 𝓢(Space3, ℝ) = slapMu μ := rfl
  simp only [hsmu, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib] at h3s
  rw [h0, h1a, h1b, h1c, h2a, h2b, h3s]
  simp only [add_assoc]

private lemma symTensorTrace3_tensorTracePart (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    symTensorTrace3 (tensorTracePart f) = (3 : ℝ) • symTensorTrace3 f := by
  simp only [symTensorTrace3_def, tensorTracePart_def, ← Finset.sum_smul]
  have h : (∑ i : Fin 3, eta3 i i) = 3 := by simp
  rw [h]

private lemma symTensorTrace3_tensorCurlSym {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) : symTensorTrace3 (tensorCurlSym f) = 0 := by
  simp only [symTensorTrace3_def, tensorCurlSym_def, Finset.sum_add_distrib]
  have hz : ∀ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, eps3 i k m • sd3 m (f k i) = 0 := fun m ↦ by
    have hcyc : ∀ i k : Fin 3, eps3 i k m = eps3 m i k := fun i k ↦ by
      rw [eps3_cyclic i k m, eps3_cyclic k m i]
    simp_rw [hcyc]
    exact sum_eps3_symm_eq_zero (fun a b ↦ by rw [hf a b]) m
  have hsum : (∑ i : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (f k i)) = 0 := by
    have hs : ∀ i : Fin 3, (∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (f k i)) =
        ∑ m : Fin 3, ∑ k : Fin 3, eps3 i k m • sd3 m (f k i) := fun _ ↦ Finset.sum_comm
    simp_rw [hs]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun m _ ↦ hz m
  rw [hsum, add_zero]

private lemma tDiv_tensorTracePart (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i : Fin 3) :
    tDiv (tensorTracePart f) i = sd3 i (symTensorTrace3 f) := by
  simp only [tDiv, tensorTracePart_def, map_smul, sum_eta3_smul_left]

private lemma curl_curl_vec (v : Fin 3 → 𝓢(Space3, ℝ)) (i : Fin 3) :
    (∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 m (∑ a : Fin 3, ∑ b : Fin 3,
      eps3 k a b • sd3 b (v a))) =
      sd3 i (∑ a : Fin 3, sd3 a (v a)) - slap3 (v i) := by
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hreord : (∑ m : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      (eps3 i k m * eps3 k a b) • sd3 m (sd3 b (v a))) =
      ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (∑ k : Fin 3, eps3 i k m * eps3 k a b) • sd3 m (sd3 b (v a)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_smul ..).symm
  have hcontr : ∀ m a b : Fin 3,
      (∑ k : Fin 3, eps3 i k m * eps3 k a b) = eta3 i b * eta3 m a - eta3 i a * eta3 m b := by
    intro m a b
    have hs : (∑ k : Fin 3, eps3 i k m * eps3 k a b) =
        -(∑ k : Fin 3, eps3 k i m * eps3 k a b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eps3_swap_fst_snd i k m, neg_mul]
    rw [hs, sum_eps3_mul_eps3_fst i m a b]
    simp only [eta3_def]; ring
  simp_rw [hreord, hcontr, sub_smul, Finset.sum_sub_distrib]
  have h1 : (∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      (eta3 i b * eta3 m a) • sd3 m (sd3 b (v a))) = sd3 i (∑ a : Fin 3, sd3 a (v a)) := by
    have ha : ∀ m a : Fin 3, (∑ b : Fin 3, (eta3 i b * eta3 m a) • sd3 m (sd3 b (v a))) =
        eta3 m a • sd3 i (sd3 m (v a)) := fun m a ↦ by
      simp_rw [mul_comm _ (eta3 m a), mul_smul, sd3_comm m, ← Finset.smul_sum,
        sum_eta3_smul_left i]
    simp_rw [ha]
    rw [Finset.sum_comm]
    simp_rw [sum_eta3_smul_right _ fun m ↦ sd3 i (sd3 m (v _)), map_sum]
  have h2 : (∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      (eta3 i a * eta3 m b) • sd3 m (sd3 b (v a))) = slap3 (v i) := by
    have ha : ∀ m a : Fin 3, (∑ b : Fin 3, (eta3 i a * eta3 m b) • sd3 m (sd3 b (v a))) =
        eta3 i a • sd3 m (sd3 m (v a)) := fun m a ↦ by
      simp_rw [mul_smul, ← Finset.smul_sum, sum_eta3_smul_left m]
    simp_rw [ha]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, sum_eta3_smul_left i, slap3_eq_sum_sd3]
  rw [h1, h2, map_sum]

private lemma tDiv_tensorCurlSym (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i : Fin 3) :
    tDiv (tensorCurlSym f) i = tCurlDiv f i := by
  simp only [tDiv, tensorCurlSym_def, map_sum, map_smul, map_add, Finset.sum_add_distrib]
  have h1 : (∑ x : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, eps3 i k m • sd3 x (sd3 m (f k x))) =
      tCurlDiv f i := by
    simp_rw [tCurlDiv, tDiv, map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sd3_comm x m]
  have h2 : (∑ x : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, eps3 x k m • sd3 x (sd3 m (f k i))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hcyc : ∀ x m : Fin 3, eps3 x k m = -eps3 k x m := fun x m ↦ eps3_swap_fst_snd x k m
    simp_rw [hcyc, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
    exact sum_eps3_symm_eq_zero (fun a b ↦ sd3_comm a b (f k i)) k
  rw [h1, h2, add_zero]

private lemma tDivDiv_tensorTracePart (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    tDivDiv (tensorTracePart f) = slap3 (symTensorTrace3 f) := by
  simp only [tDivDiv, tensorTracePart_def, map_smul, sum_eta3_smul_left, slap3_eq_sum_sd3]

private lemma tDivDiv_tensorCurlSym (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    tDivDiv (tensorCurlSym f) = 0 := by
  have h : tDivDiv (tensorCurlSym f) = ∑ i : Fin 3, sd3 i (tDiv (tensorCurlSym f) i) := by
    simp only [tDivDiv, tDiv, map_sum]
  rw [h]
  simp_rw [tDiv_tensorCurlSym, tCurlDiv, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hcyc : ∀ i m : Fin 3, eps3 i k m = -eps3 k i m := fun i m ↦ eps3_swap_fst_snd i k m
  simp_rw [hcyc, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
  exact sum_eps3_symm_eq_zero (fun a b ↦ sd3_comm a b (tDiv f k)) k

private lemma tensorTracePart_tDivSym (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorTracePart (tDivSym f) i j = (2 : ℝ) • tTraceDD f i j := by
  simp only [tensorTracePart_def, symTensorTrace3_def, tDivSym, tDiv, Finset.sum_add_distrib,
    map_sum, tTraceDD, tDivDiv]
  ext x; simp only [smul_apply, smul_eq_mul, add_apply, sum_apply]; ring

private lemma tensorTracePart_tTraceDD (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorTracePart (tTraceDD f) i j = (3 : ℝ) • tTraceDD f i j := by
  simp only [tensorTracePart_def, symTensorTrace3_def, tTraceDD, ← Finset.sum_smul]
  have h : (∑ k : Fin 3, eta3 k k) = 3 := by simp
  rw [h, smul_smul, mul_comm, ← smul_smul]

private lemma tensorTracePart_tHessTr (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorTracePart (tHessTr f) i j = slap3 (tensorTracePart f i j) := by
  simp only [tensorTracePart_def, symTensorTrace3_def, tHessTr, slap3_eq_sum_sd3, map_smul,
    map_sum]
  congr 1; exact Finset.sum_comm

private lemma tensorTracePart_tHessDD (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorTracePart (tHessDD f) i j = slap3 (tTraceDD f i j) := by
  simp only [tensorTracePart_def, symTensorTrace3_def, tHessDD, tTraceDD, slap3_eq_sum_sd3,
    map_smul]

private lemma tensorTracePart_tensorCurlSym {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    tensorTracePart (tensorCurlSym f) i j = 0 := by
  rw [tensorTracePart_def, symTensorTrace3_tensorCurlSym hf, smul_zero]

private lemma tensorTracePart_tDivCurlSym (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorTracePart (tDivCurlSym f) i j = 0 := by
  rw [tensorTracePart_def, symTensorTrace3_def]
  simp only [tDivCurlSym, tCurlDiv, Finset.sum_add_distrib, map_sum, map_smul]
  have hz : (∑ a : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
      eps3 a k m • sd3 a (sd3 m (tDiv f k))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hcyc : ∀ a b : Fin 3, eps3 a k b = -eps3 k a b := fun a b ↦ eps3_swap_fst_snd a k b
    simp_rw [hcyc, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
    exact sum_eps3_symm_eq_zero (fun a b ↦ sd3_comm a b (tDiv f k)) k
  rw [hz, add_zero, smul_zero]

private lemma tensorCurlSym_tensorTracePart (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (tensorTracePart f) i j = 0 := by
  simp only [tensorCurlSym_def, tensorTracePart_def, map_smul, smul_smul, Finset.sum_add_distrib]
  have h1 : ∀ x y : Fin 3, (∑ k : Fin 3, ∑ m : Fin 3,
      (eps3 x k m * eta3 k y) • sd3 m (symTensorTrace3 f)) =
      ∑ m : Fin 3, eps3 x y m • sd3 m (symTensorTrace3 f) := fun x y ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [mul_comm (eps3 x _ m), mul_smul, sum_eta3_smul_right y]
  rw [h1 i j, h1 j i, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [eps3_swap_fst_snd j i m, neg_smul, add_neg_cancel]

private lemma tensorCurlSym_tTraceDD (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (tTraceDD f) i j = 0 := by
  simp only [tensorCurlSym_def, tTraceDD, map_smul, smul_smul, Finset.sum_add_distrib]
  have h1 : ∀ x y : Fin 3, (∑ k : Fin 3, ∑ m : Fin 3,
      (eps3 x k m * eta3 k y) • sd3 m (tDivDiv f)) =
      ∑ m : Fin 3, eps3 x y m • sd3 m (tDivDiv f) := fun x y ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [mul_comm (eps3 x _ m), mul_smul, sum_eta3_smul_right y]
  rw [h1 i j, h1 j i, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [eps3_swap_fst_snd j i m, neg_smul, add_neg_cancel]

private lemma tensorCurlSym_sd3_sd3 (g : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (fun a b ↦ sd3 a (sd3 b g)) i j = 0 := by
  simp only [tensorCurlSym_def, Finset.sum_add_distrib]
  have hz : ∀ x y : Fin 3,
      (∑ k : Fin 3, ∑ m : Fin 3, eps3 x k m • sd3 m (sd3 k (sd3 y g))) = 0 := fun x y ↦
    sum_eps3_symm_eq_zero (fun a b ↦ by rw [sd3_comm b a (sd3 y g)]) x
  rw [hz i j, hz j i, add_zero]

private lemma tensorCurlSym_tDivSym (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (tDivSym f) i j = tDivCurlSym f i j := by
  simp only [tensorCurlSym_def, tDivSym, map_add, smul_add, Finset.sum_add_distrib]
  have hz : ∀ x y : Fin 3,
      (∑ k : Fin 3, ∑ m : Fin 3, eps3 x k m • sd3 m (sd3 k (tDiv f y))) = 0 := fun x y ↦
    sum_eps3_symm_eq_zero (fun a b ↦ by rw [sd3_comm b a (tDiv f y)]) x
  have hcd : ∀ x y : Fin 3,
      (∑ k : Fin 3, ∑ m : Fin 3, eps3 x k m • sd3 m (sd3 y (tDiv f k))) =
        sd3 y (tCurlDiv f x) := fun x y ↦ by
    rw [tCurlDiv, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, sd3_comm m y]
  rw [hz i j, hz j i, hcd i j, hcd j i, zero_add, zero_add, add_comm, tDivCurlSym]

private lemma tensorCurlSym_tDivCurlSym (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (tDivCurlSym f) i j = (2 : ℝ) • tHessDD f i j - slap3 (tDivSym f i j) := by
  simp only [tensorCurlSym_def, tDivCurlSym, map_add, smul_add, Finset.sum_add_distrib]
  have hz : ∀ x y : Fin 3,
      (∑ k : Fin 3, ∑ m : Fin 3, eps3 x k m • sd3 m (sd3 k (tCurlDiv f y))) = 0 := fun x y ↦
    sum_eps3_symm_eq_zero (fun a b ↦ by rw [sd3_comm b a (tCurlDiv f y)]) x
  have hcc : ∀ x y : Fin 3,
      (∑ k : Fin 3, ∑ m : Fin 3, eps3 x k m • sd3 m (sd3 y (tCurlDiv f k))) =
        sd3 y (sd3 x (tDivDiv f) - slap3 (tDiv f x)) := fun x y ↦ by
    have hpull : (∑ k : Fin 3, ∑ m : Fin 3, eps3 x k m • sd3 m (sd3 y (tCurlDiv f k))) =
        sd3 y (∑ k : Fin 3, ∑ m : Fin 3, eps3 x k m • sd3 m (tCurlDiv f k)) := by
      simp_rw [map_sum, map_smul, sd3_comm y]
    rw [hpull]
    congr 1
    simpa only [tCurlDiv, tDivDiv, tDiv, map_sum] using curl_curl_vec (tDiv f) x
  rw [hz i j, hz j i, hcc i j, hcc j i, zero_add, zero_add]
  simp only [map_sub, map_add, sd3_slap3, sd3_comm j i, tHessDD, tDivSym]
  ext x; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma add_tensorCurlSym (f g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (fun a b ↦ f a b + g a b) i j =
      tensorCurlSym f i j + tensorCurlSym g i j := by
  simp only [tensorCurlSym_def, map_add, smul_add, Finset.sum_add_distrib]; abel

private lemma sub_tensorCurlSym (f g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (fun a b ↦ f a b - g a b) i j =
      tensorCurlSym f i j - tensorCurlSym g i j := by
  simp only [tensorCurlSym_def, map_sub, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]; abel

private lemma smul_tensorCurlSym (c : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorCurlSym (fun a b ↦ c • f a b) i j = c • tensorCurlSym f i j := by
  simp only [tensorCurlSym_def, map_smul, smul_comm _ c, ← smul_add, ← Finset.smul_sum]

private lemma add_stage2BracketOp (μ : ℝ) (f g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (fun a b ↦ f a b + g a b) i j =
      stage2BracketOp μ f i j + stage2BracketOp μ g i j := by
  simp only [stage2BracketOp_def, tensorTracePart_def, symTensorTrace3_def,
    Finset.sum_add_distrib, smul_add, add_tensorCurlSym]
  abel

private lemma sub_stage2BracketOp (μ : ℝ) (f g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (fun a b ↦ f a b - g a b) i j =
      stage2BracketOp μ f i j - stage2BracketOp μ g i j := by
  simp only [stage2BracketOp_def, tensorTracePart_def, symTensorTrace3_def,
    Finset.sum_sub_distrib, smul_sub, sub_tensorCurlSym]
  abel

private lemma smul_stage2BracketOp (μ c : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (fun a b ↦ c • f a b) i j = c • stage2BracketOp μ f i j := by
  simp only [stage2BracketOp_def, tensorTracePart_def, symTensorTrace3_def, ← Finset.smul_sum,
    smul_tensorCurlSym, smul_comm (2 : ℝ) c, smul_comm (eta3 i j) c, smul_comm (1 / μ) c,
    ← smul_sub, ← smul_add]

private lemma xiOp_stage2BracketOp (μ : ℝ) (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    stage2BracketOp μ (fun a b ↦ xiOp μ (f a b)) i j = xiOp μ (stage2BracketOp μ f i j) := by
  simp only [stage2BracketOp_def, tensorTracePart_comp,
    tensorCurlSym_comp (sd3_xiOp μ), map_add, map_sub, map_smul]

private lemma slap3_slapMu (μ : ℝ) (g : 𝓢(Space3, ℝ)) :
    slap3 (slapMu μ g) = slapMu μ (slap3 g) := by
  simp only [slap3_eq_sum_sd3, map_sum, sd3_slapMu μ]

private lemma tensorTracePart_tensorTracePart (f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    tensorTracePart (tensorTracePart f) i j = (3 : ℝ) • tensorTracePart f i j := by
  simp only [tensorTracePart_def, symTensorTrace3_tensorTracePart, smul_comm (eta3 i j) (3 : ℝ)]

/-- Exact left-inverse identity `stage2BracketOp μ (greenNumerator μ f) = xiOp μ f` for `μ ≠ 0`
and symmetric `f`. -/
theorem stage2BracketOp_greenNumerator {μ : ℝ} (hμ : μ ≠ 0)
    {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    stage2BracketOp μ (greenNumerator μ f) i j = xiOp μ (f i j) := by
  let B : Fin 3 → Fin 3 → 𝓢(Space3, ℝ) := fun a b ↦
    (2 : ℝ) • slap3 (slapMu μ (f a b)) - slap3 (slapMu μ (tensorTracePart f a b)) +
      slapMu μ (tTraceDD f a b) + slapMu μ (tHessTr f a b) - (3 : ℝ) • tHessDD f a b -
      (3 * μ ^ 2 / 2) • tDivSym f a b + (μ / 2) • slapMu μ (tensorCurlSym f a b) +
      (3 * μ / 2) • tDivCurlSym f a b
  have hgn : greenNumerator μ f = fun a b ↦
      xiOp μ ((1 / 2 : ℝ) • f a b - (1 / 4 : ℝ) • tensorTracePart f a b) + (μ ^ 2 / 4) • B a b :=
    funext fun a ↦ funext fun b ↦ greenNumerator_eq_normalForm μ hf a b
  have h0 : stage2BracketOp μ
      (fun a b ↦ (1 / 2 : ℝ) • f a b - (1 / 4 : ℝ) • tensorTracePart f a b) i j =
      f i j + (1 / μ) • tensorCurlSym f i j := by
    rw [sub_stage2BracketOp, smul_stage2BracketOp, smul_stage2BracketOp]
    have hT : stage2BracketOp μ (tensorTracePart f) i j = (-4 : ℝ) • tensorTracePart f i j := by
      rw [stage2BracketOp_def, tensorTracePart_tensorTracePart, tensorCurlSym_tensorTracePart]
      ext x; simp only [smul_apply, smul_eq_mul, sub_apply, add_apply, zero_apply]; ring
    rw [hT, stage2BracketOp_def]
    ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hsm : ∀ g : 𝓢(Space3, ℝ), slapMu μ g = slap3 g + (μ ^ 2) • g := fun _ ↦ rfl
  have htrB : tensorTracePart B i j = 0 := by
    simp only [tensorTracePart_def, symTensorTrace3_def]
    have h1 : (∑ k : Fin 3, slap3 (slapMu μ (f k k))) = slap3 (slapMu μ (symTensorTrace3 f)) := by
      simp only [symTensorTrace3_def, map_sum]
    have h2 : (∑ k : Fin 3, slap3 (slapMu μ (tensorTracePart f k k))) =
        (3 : ℝ) • slap3 (slapMu μ (symTensorTrace3 f)) := by
      simp_rw [← map_sum slap3, ← map_sum (slapMu μ)]
      rw [← symTensorTrace3_def, symTensorTrace3_tensorTracePart, map_smul, map_smul]
    have h3 : (∑ k : Fin 3, slapMu μ (tTraceDD f k k)) = (3 : ℝ) • slapMu μ (tDivDiv f) := by
      simp_rw [tTraceDD, map_smul, ← Finset.sum_smul]
      have he : (∑ k : Fin 3, eta3 k k) = 3 := by simp
      rw [he]
    have h4 : (∑ k : Fin 3, slapMu μ (tHessTr f k k)) = slap3 (slapMu μ (symTensorTrace3 f)) := by
      simp_rw [← map_sum (slapMu μ), tHessTr, ← slap3_eq_sum_sd3, ← slap3_slapMu μ]
    have h5 : (∑ k : Fin 3, tHessDD f k k) = slap3 (tDivDiv f) := by
      simp_rw [tHessDD, ← slap3_eq_sum_sd3]
    have h6 : (∑ k : Fin 3, tDivSym f k k) = (2 : ℝ) • tDivDiv f := by
      simp_rw [tDivSym, tDiv, Finset.sum_add_distrib, map_sum, tDivDiv, two_smul]
    have h7 : (∑ k : Fin 3, slapMu μ (tensorCurlSym f k k)) = 0 := by
      rw [← map_sum (slapMu μ), ← symTensorTrace3_def, symTensorTrace3_tensorCurlSym hf, map_zero]
    have h8 : (∑ k : Fin 3, tDivCurlSym f k k) = 0 := by
      have ht := tensorTracePart_tDivCurlSym f 0 0
      rwa [tensorTracePart_def, eta3_self, one_smul, symTensorTrace3_def] at ht
    have hsum : (∑ k : Fin 3, B k k) = 0 := by
      simp only [B, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
        h1, h2, h3, h4, h5, h6, h7, h8, smul_zero, add_zero]
      simp only [hsm]
      ext x; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, zero_apply]; ring
    rw [hsum, smul_zero]
  have hcurlB : tensorCurlSym B i j =
      (2 : ℝ) • slap3 (slapMu μ (tensorCurlSym f i j)) -
        (3 * μ ^ 2 / 2) • tDivCurlSym f i j +
        (μ / 2) • slapMu μ (tensorCurlSym (tensorCurlSym f) i j) +
        (3 * μ / 2) • ((2 : ℝ) • tHessDD f i j - slap3 (tDivSym f i j)) := by
    have hL : ∀ g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ),
        tensorCurlSym (fun a b ↦ slap3 (slapMu μ (g a b))) i j =
          slap3 (slapMu μ (tensorCurlSym g i j)) := fun g ↦ by
      rw [tensorCurlSym_comp (fun m x ↦ sd3_slap3 m x), tensorCurlSym_comp (sd3_slapMu μ)]
    dsimp only [B]
    simp only [add_tensorCurlSym, sub_tensorCurlSym, smul_tensorCurlSym]
    rw [hL f, hL (tensorTracePart f), tensorCurlSym_comp (sd3_slapMu μ) (tTraceDD f),
      tensorCurlSym_comp (sd3_slapMu μ) (tHessTr f),
      tensorCurlSym_comp (sd3_slapMu μ) (tensorCurlSym f),
      tensorCurlSym_tensorTracePart, tensorCurlSym_tTraceDD,
      tensorCurlSym_tDivSym, tensorCurlSym_tDivCurlSym]
    have hth : tensorCurlSym (tHessTr f) i j = 0 := tensorCurlSym_sd3_sd3 _ i j
    have htd : tensorCurlSym (tHessDD f) i j = 0 := tensorCurlSym_sd3_sd3 _ i j
    rw [hth, htd]
    simp only [map_zero, smul_zero, sub_zero, add_zero]
  rw [hgn, add_stage2BracketOp, xiOp_stage2BracketOp, h0, smul_stage2BracketOp,
    stage2BracketOp_def μ B i j, htrB, hcurlB, tensorCurlSym_tensorCurlSym_nf hf i j]
  simp only [B, map_add, map_sub, map_smul, hsm, xiOp_apply, smul_zero, sub_zero]
  ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; field_simp [hμ]; ring

/-- Exact right-inverse identity `greenNumerator μ (stage2BracketOp μ f) = xiOp μ f` for `μ ≠ 0`
and symmetric `f`. -/
theorem greenNumerator_stage2BracketOp {μ : ℝ} (hμ : μ ≠ 0)
    {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (hf : ∀ i j, f i j = f j i) (i j : Fin 3) :
    greenNumerator μ (stage2BracketOp μ f) i j = xiOp μ (f i j) := by
  let g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ) := stage2BracketOp μ f
  have hgsymm : ∀ a b, g a b = g b a := fun a b ↦ stage2BracketOp_symm μ hf a b
  rw [greenNumerator_eq_normalForm μ hgsymm i j]
  have htr_g : symTensorTrace3 g = (-4 : ℝ) • symTensorTrace3 f := by
    simp only [symTensorTrace3_def, g, stage2BracketOp_def, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.smul_sum]
    simp_rw [← symTensorTrace3_def]
    rw [symTensorTrace3_tensorTracePart, symTensorTrace3_tensorCurlSym hf]
    ext x; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, zero_apply]; ring
  have hT_g : ∀ a b, tensorTracePart g a b = (-4 : ℝ) • tensorTracePart f a b := fun a b ↦ by
    simp only [tensorTracePart_def, htr_g, smul_comm _ (-4 : ℝ)]
  have hHtr_g : tHessTr g i j = (-4 : ℝ) • tHessTr f i j := by
    simp only [tHessTr, htr_g, map_smul]
  have hdiv_g : ∀ a : Fin 3,
      tDiv g a = (2 : ℝ) • tDiv f a - (2 : ℝ) • sd3 a (symTensorTrace3 f) +
        (2 / μ) • tCurlDiv f a := fun a ↦ by
    simp only [tDiv, g, stage2BracketOp_def, map_add, map_sub, map_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have h1 : (∑ k : Fin 3, sd3 k (tensorTracePart f a k)) = sd3 a (symTensorTrace3 f) := by
      simpa only [tDiv] using tDiv_tensorTracePart f a
    have h2 : (∑ k : Fin 3, sd3 k (tensorCurlSym f a k)) = tCurlDiv f a := by
      simpa only [tDiv] using tDiv_tensorCurlSym f a
    rw [h1, h2]
    ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hD_g : tDivSym g i j =
      (2 : ℝ) • tDivSym f i j - (4 : ℝ) • tHessTr f i j + (2 / μ) • tDivCurlSym f i j := by
    simp only [tDivSym, hdiv_g, map_add, map_sub, map_smul, tHessTr, tDivCurlSym]
    ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, sd3_comm j i]; ring
  have hdd_g : tDivDiv g = (2 : ℝ) • tDivDiv f - (2 : ℝ) • slap3 (symTensorTrace3 f) := by
    have ht : tDivDiv g = ∑ a : Fin 3, sd3 a (tDiv g a) := by simp only [tDivDiv, tDiv, map_sum]
    rw [ht]
    simp_rw [hdiv_g, map_add, map_sub, map_smul]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have h1 : (∑ a : Fin 3, sd3 a (tDiv f a)) = tDivDiv f := by simp only [tDivDiv, tDiv, map_sum]
    have h2 : (∑ a : Fin 3, sd3 a (sd3 a (symTensorTrace3 f))) = slap3 (symTensorTrace3 f) :=
      (slap3_eq_sum_sd3 _).symm
    have h3 : (∑ a : Fin 3, sd3 a (tCurlDiv f a)) = 0 := by
      have h' : (∑ a : Fin 3, sd3 a (tCurlDiv f a)) = tDivDiv (tensorCurlSym f) := by
        simp only [tDivDiv, ← tDiv_tensorCurlSym, tDiv, map_sum]
      rw [h', tDivDiv_tensorCurlSym]
    rw [h1, h2, h3, smul_zero, add_zero]
  have hTdd_g : tTraceDD g i j =
      (2 : ℝ) • tTraceDD f i j - (2 : ℝ) • slap3 (tensorTracePart f i j) := by
    simp only [tTraceDD, hdd_g, smul_sub, tensorTracePart_def, map_smul]
    ext x; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
  have hHdd_g : tHessDD g i j = (2 : ℝ) • tHessDD f i j - (2 : ℝ) • slap3 (tHessTr f i j) := by
    simp only [tHessDD, hdd_g, map_sub, map_smul, tHessTr, sd3_slap3]
  have hC_g : tensorCurlSym g i j =
      (2 : ℝ) • tensorCurlSym f i j + (2 / μ) • tensorCurlSym (tensorCurlSym f) i j := by
    have hg_eq : g = fun a b ↦ (2 : ℝ) • f a b - (2 : ℝ) • tensorTracePart f a b +
        (1 / μ) • (2 : ℝ) • tensorCurlSym f a b :=
      funext fun a ↦ funext fun b ↦ stage2BracketOp_def μ f a b
    rw [hg_eq, add_tensorCurlSym, sub_tensorCurlSym, smul_tensorCurlSym, smul_tensorCurlSym,
      smul_tensorCurlSym, smul_tensorCurlSym, tensorCurlSym_tensorTracePart, smul_zero, sub_zero]
    ext x; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hcd_g : ∀ a : Fin 3, tCurlDiv g a =
      (2 : ℝ) • tCurlDiv f a + (2 / μ) • (sd3 a (tDivDiv f) - slap3 (tDiv f a)) := fun a ↦ by
    conv_lhs => rw [tCurlDiv]
    simp only [hdiv_g, map_add, map_sub, map_smul, smul_add, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [smul_comm (eps3 a _ _) (2 : ℝ), smul_comm (eps3 a _ _) (2 / μ), ← Finset.smul_sum]
    have h1 : (∑ k : Fin 3, ∑ m : Fin 3, eps3 a k m • sd3 m (sd3 k (symTensorTrace3 f))) = 0 :=
      sum_eps3_symm_eq_zero (fun x y ↦ sd3_comm y x _) a
    have h2 : (∑ k : Fin 3, ∑ m : Fin 3, eps3 a k m • sd3 m (tCurlDiv f k)) =
        sd3 a (tDivDiv f) - slap3 (tDiv f a) := by
      simpa only [tCurlDiv, tDivDiv, tDiv, map_sum] using curl_curl_vec (tDiv f) a
    rw [← tCurlDiv, h1, h2, smul_zero, sub_zero, smul_sub]
  have hCD_g : tDivCurlSym g i j = (2 : ℝ) • tDivCurlSym f i j +
      (2 / μ) • ((2 : ℝ) • tHessDD f i j - slap3 (tDivSym f i j)) := by
    simp only [tDivCurlSym, hcd_g, map_add, map_sub, map_smul, tHessDD, tDivSym, sd3_slap3]
    ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, sd3_comm j i]; ring
  have hsm : ∀ h : 𝓢(Space3, ℝ), slapMu μ h = slap3 h + (μ ^ 2) • h := fun _ ↦ rfl
  have hg_ij : g i j = (2 : ℝ) • f i j - (2 : ℝ) • tensorTracePart f i j +
      (1 / μ) • (2 : ℝ) • tensorCurlSym f i j := stage2BracketOp_def μ f i j
  rw [hT_g i j, hHtr_g, hTdd_g, hHdd_g, hD_g, hC_g, hCD_g, tensorCurlSym_tensorCurlSym_nf hf i j,
    hg_ij]
  simp only [map_add, map_sub, map_smul, hsm, xiOp_apply]
  ext x; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; field_simp [hμ]; ring

end GreenNumeratorAndInversion

section FourierInjectivity

private lemma d3_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (h : Space3 → F) (x : Space3) :
    d3 i h x = fderiv ℝ h x (EuclideanSpace.single i (1 : ℝ)) :=
  PaperLib.Analysis.PDE.partialDeriv_apply i h x

private lemma sd3_eq_lineDerivOp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (g : 𝓢(Space3, F)) :
    sd3 i g = ∂_{EuclideanSpace.single i (1 : ℝ)} g := by
  ext x; rw [coe_sd3_apply, d3_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma sd3_postcomp_ofReal (i : Fin 3) (f : 𝓢(Space3, ℝ)) :
    (sd3 i f).postcompCLM Complex.ofRealCLM = sd3 i (f.postcompCLM Complex.ofRealCLM) := by
  ext x; simp only [SchwartzMap.postcompCLM_apply, coe_sd3_apply, d3_eq_fderiv]
  have hfd : fderiv ℝ (fun y : Space3 ↦ (f.postcompCLM Complex.ofRealCLM) y) x =
      Complex.ofRealCLM ∘L fderiv ℝ (f : Space3 → ℝ) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]

private lemma slap3_postcomp_ofReal (f : 𝓢(Space3, ℝ)) :
    (slap3 f).postcompCLM Complex.ofRealCLM = slap3 (f.postcompCLM Complex.ofRealCLM) := by
  rw [slap3_eq_sum_sd3, slap3_eq_sum_sd3, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sd3_postcomp_ofReal, sd3_postcomp_ofReal]

private lemma fourier_sd3_apply (i : Fin 3) (g : 𝓢(Space3, ℂ)) (ξ : Space3) :
    (𝓕 (sd3 i g)) ξ = (2 * Real.pi * Complex.I * (ξ i : ℂ)) * (𝓕 g) ξ := by
  have htg : Function.HasTemperateGrowth
      (fun x : Space3 ↦ inner ℝ x (EuclideanSpace.single i (1 : ℝ))) :=
    ((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth
  rw [sd3_eq_lineDerivOp, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply htg, EuclideanSpace.inner_single_right, one_mul,
    RCLike.conj_to_real, smul_eq_mul, Complex.real_smul]
  ring

private lemma fourier_slap3_apply (g : 𝓢(Space3, ℂ)) (ξ : Space3) :
    (𝓕 (slap3 g)) ξ = ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 g) ξ := by
  rw [slap3_eq_sum_sd3, ← SchwartzMap.fourierTransformCLM_apply ℝ, map_sum]
  simp only [sum_apply, SchwartzMap.fourierTransformCLM_apply, fourier_sd3_apply]
  have hnorm : (∑ i : Fin 3, (ξ i : ℂ) ^ 2) = (‖ξ‖ ^ 2 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by norm_cast; rw [Real.norm_eq_abs, sq_abs]
  calc
    (∑ i : Fin 3, 2 * ↑Real.pi * Complex.I * ↑(ξ i) *
        (2 * ↑Real.pi * Complex.I * ↑(ξ i) * (𝓕 g) ξ)) =
      (-(2 * ↑Real.pi) ^ 2 * ∑ i : Fin 3, (ξ i : ℂ) ^ 2) * (𝓕 g) ξ := by
        simp_rw [← mul_assoc]; rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ξ i : ℂ) ^ 2) * hI
    _ = ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 g) ξ := by rw [hnorm]; push_cast; ring

private lemma fourier_xiOp_postcomp (μ : ℝ) (f : 𝓢(Space3, ℝ)) (ξ : Space3) :
    (𝓕 ((xiOp μ f).postcompCLM Complex.ofRealCLM)) ξ =
      (((-μ ^ 2) * (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + μ ^ 2) *
        (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + μ ^ 2 / 4) : ℝ) : ℂ) *
        (𝓕 (f.postcompCLM Complex.ofRealCLM)) ξ := by
  rw [xiOp_apply, map_smul, map_add, map_add, map_smul, map_smul,
    slap3_postcomp_ofReal, slap3_postcomp_ofReal,
    ← SchwartzMap.fourierTransformCLM_apply ℝ, map_smul, map_add, map_add, map_smul, map_smul]
  simp only [SchwartzMap.fourierTransformCLM_apply, smul_apply, add_apply,
    fourier_slap3_apply, Complex.real_smul]
  push_cast; ring

private lemma eventually_ne_nhdsWithin_Ioi (c : ℝ) :
    ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Ioi 1), t ≠ c := by
  by_cases hc : (1 : ℝ) = c
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact ne_of_gt (hc ▸ ht)
  · exact eventually_ne_nhdsWithin hc

/-- For `μ ≠ 0`, `xiOp μ` is injective on `𝓢(Space3, ℝ)`. -/
theorem xiOp_injective {μ : ℝ} (hμ : μ ≠ 0) : Function.Injective (xiOp μ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  let fc : 𝓢(Space3, ℂ) := f.postcompCLM Complex.ofRealCLM
  have hzero : ∀ ξ : Space3,
      (((-μ ^ 2) * (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + μ ^ 2) *
        (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + μ ^ 2 / 4) : ℝ) : ℂ) * (𝓕 fc) ξ = 0 := fun ξ ↦ by
    rw [← fourier_xiOp_postcomp, hf, map_zero,
      ← SchwartzMap.fourierTransformCLM_apply ℝ, map_zero, zero_apply]
  have hF0 : 𝓕 fc = 0 := by
    ext ξ; change (𝓕 fc) ξ = 0
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 := hzero 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add] at h0
      have hnz : (-μ ^ 2 * μ ^ 2 * (μ ^ 2 / 4) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hμ)) (pow_ne_zero 2 hμ))
          (div_ne_zero (pow_ne_zero 2 hμ) (by norm_num))
      exact mul_eq_zero.mp h0 |>.resolve_left (by exact_mod_cast hnz)
    · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      let t1 : ℝ := |μ| / (2 * Real.pi * ‖ξ‖)
      let t2 : ℝ := |μ| / (4 * Real.pi * ‖ξ‖)
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), (𝓕 fc) (t • ξ) = 0 := by
        filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin_Ioi t1,
          eventually_ne_nhdsWithin_Ioi t2] with t ht ht1 ht2
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have hnz : (-μ ^ 2) * (-(2 * Real.pi) ^ 2 * ‖t • ξ‖ ^ 2 + μ ^ 2) *
            (-(2 * Real.pi) ^ 2 * ‖t • ξ‖ ^ 2 + μ ^ 2 / 4) ≠ 0 := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hμ)) ?_) ?_
          · intro h; apply ht1
            have hsq : (2 * Real.pi * t * ‖ξ‖) ^ 2 = |μ| ^ 2 := by
              rw [sq_abs]; linear_combination -h
            rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hl | hl
            · exact eq_div_of_mul_eq (by positivity) (by linarith [hl])
            · have : 0 < 2 * Real.pi * t * ‖ξ‖ := by positivity
              have : 0 ≤ |μ| := abs_nonneg μ; linarith
          · intro h; apply ht2
            have hsq : (4 * Real.pi * t * ‖ξ‖) ^ 2 = |μ| ^ 2 := by
              rw [sq_abs]; linear_combination -4 * h
            rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hl | hl
            · exact eq_div_of_mul_eq (by positivity) (by linarith [hl])
            · have : 0 < 4 * Real.pi * t * ‖ξ‖ := by positivity
              have : 0 ≤ |μ| := abs_nonneg μ; linarith
        exact mul_eq_zero.mp (hzero (t • ξ)) |>.resolve_left (by exact_mod_cast hnz)
      have htend : Filter.Tendsto (fun t : ℝ ↦ (𝓕 fc) (t • ξ)) (𝓝[>] (1 : ℝ))
          (𝓝 ((𝓕 fc) ((1 : ℝ) • ξ))) :=
        ((𝓕 fc).continuous.comp
          (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      rw [one_smul] at htend
      exact tendsto_nhds_unique htend
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hfc0 : fc = 0 := by
    have hF0' : 𝓕 fc = 𝓕 (0 : 𝓢(Space3, ℂ)) := by
      rw [hF0, ← SchwartzMap.fourierTransformCLM_apply ℝ, map_zero]
    exact (FourierPair.fourierInv_fourier_eq fc).symm.trans
      ((congr_arg 𝓕⁻ hF0').trans (FourierPair.fourierInv_fourier_eq 0))
  ext x
  exact Complex.ofReal_eq_zero.mp
    (by simpa [fc] using congr_arg (fun g : 𝓢(Space3, ℂ) ↦ g x) hfc0)

private lemma greenNumerator_zero (μ : ℝ) (i j : Fin 3) : greenNumerator μ 0 i j = 0 := by
  simp only [greenNumerator_def, Pi.zero_apply, add_zero, tensorTracePart_def,
    symTensorTrace3_def, Finset.sum_const_zero, smul_zero, sub_zero, map_zero]

/-- Kernel triviality of `stage2BracketOp μ` on symmetric tensors for `μ ≠ 0`. -/
theorem stage2BracketOp_eq_zero {μ : ℝ} (hμ : μ ≠ 0) {f : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (h : ∀ i j, stage2BracketOp μ f i j = 0) (i j : Fin 3) :
    f i j = 0 := by
  have hxi : xiOp μ (f i j) = 0 := by
    rw [← greenNumerator_stage2BracketOp hμ hf i j]
    have hz : stage2BracketOp μ f = 0 := funext fun a ↦ funext fun b ↦ h a b
    rw [hz, greenNumerator_zero]
  exact xiOp_injective hμ (hxi.trans (map_zero (xiOp μ)).symm)

/-- Injectivity of `stage2BracketOp μ` on symmetric `Fin 3 → Fin 3 → 𝓢(Space3, ℝ)` for
`μ ≠ 0`. -/
theorem stage2BracketOp_injective {μ : ℝ} (hμ : μ ≠ 0) {f g : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)}
    (hf : ∀ i j, f i j = f j i) (hg : ∀ i j, g i j = g j i)
    (h : stage2BracketOp μ f = stage2BracketOp μ g) : f = g := by
  have hdiff_symm : ∀ i j, f i j - g i j = f j i - g j i := fun i j ↦ by rw [hf i j, hg i j]
  have hdiff_zero : ∀ i j, stage2BracketOp μ (fun a b ↦ f a b - g a b) i j = 0 := fun i j ↦ by
    rw [sub_stage2BracketOp, congr_fun (congr_fun h i) j, sub_self]
  ext1 i; ext1 j
  exact sub_eq_zero.mp (stage2BracketOp_eq_zero hμ hdiff_symm hdiff_zero i j)

end FourierInjectivity

end

end Papers.arxiv_2301_00787

end
