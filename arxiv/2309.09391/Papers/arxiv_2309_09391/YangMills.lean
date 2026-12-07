module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Dennis Xavier, "Towards a dual
   formulation of quantum gravity via metric-curvature bijections", arXiv:2309.09391 (v2),
   https://arxiv.org/abs/2309.09391v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09391.CartanRadial
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Commutator
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.Alternating.Wedge

/-!
# The Durand–Mendel Result in Yang–Mills Theory

Formalizes Section 3 (`\label{YM}`, eqs. `\eqref{gc}`–`\eqref{LeqF}` and the complete
gauge-fixing footnote) of `arXiv:2309.09391v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_09391.algBracketWedge`: graded algebra commutator wedge
  `[\omega \wedge \eta]` with graded commutator formula
  (`algBracketWedge_eq_graded_commutator`), entrywise matrix expansion, Leibniz rule
  (`extDeriv_algBracketWedge`), interior product rule (`curryLeft_algBracketWedge`), Lie
  derivative rule (`lieDerivForm_algBracketWedge`), and associativity cancellation
  (`algBracketWedge_self_algBracketWedge_self`).
* `Papers.arxiv_2309_09391.IsFockSchwinger`, `Papers.arxiv_2309_09391.ymGaugeVariation`,
  `Papers.arxiv_2309_09391.fockSchwinger_gauge_fixed`, and
  `Papers.arxiv_2309_09391.eq_zero_of_fockSchwinger_gauge_variation_tendsto`: Fock–Schwinger
  gauge `\eqref{gc}` and complete gauge fixing under decay at infinity.
* `Papers.arxiv_2309_09391.ymFieldStrength`, `Papers.arxiv_2309_09391.ymRadialConn`,
  `Papers.arxiv_2309_09391.ymBianchiHolds`, `Papers.arxiv_2309_09391.durandMendelEquiv`,
  and `Papers.arxiv_2309_09391.durandMendelGlobalEquiv`: the general Banach-algebra
  Durand–Mendel bijection between Fock–Schwinger connections and Bianchi field strengths.
* `Papers.arxiv_2309_09391.ymFieldStrength_complex`,
  `Papers.arxiv_2309_09391.ymBianchiHolds_complex`,
  `Papers.arxiv_2309_09391.durandMendelEuclidEndoEquiv`, and
  `Papers.arxiv_2309_09391.ymRadialConn_apply_basisFun`: complex matrix/endomorphism
  Yang–Mills specialization (`\eqref{FS}`, `\eqref{BI}`) and component radial formula
  (`\eqref{RS}`).

## Source correspondence

* `main.tex` (`arXiv:2309.09391v2`), Section 3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_09391

open ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped Topology

section AlgBracketWedge

section AlgebraOps

variable {E A : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- The graded algebra commutator wedge `[ω ∧ η]` of two algebra-valued alternating forms. -/
def algBracketWedge {p q : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A) (η : E [⋀^Fin q]→L[ℝ] A) :
    E [⋀^Fin (p + q)]→L[ℝ] A :=
  bracketWedge (ContinuousLinearMap.mul ℝ A - (ContinuousLinearMap.mul ℝ A).flip) ω η

private theorem algBracketWedge_def_aux {p q : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A)
    (η : E [⋀^Fin q]→L[ℝ] A) :
    algBracketWedge ω η =
      bracketWedge (ContinuousLinearMap.mul ℝ A - (ContinuousLinearMap.mul ℝ A).flip) ω η :=
  rfl

/-- Definitional formula for `algBracketWedge`. -/
theorem algBracketWedge_def {p q : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A) (η : E [⋀^Fin q]→L[ℝ] A) :
    algBracketWedge ω η =
      bracketWedge (ContinuousLinearMap.mul ℝ A - (ContinuousLinearMap.mul ℝ A).flip) ω η :=
  algBracketWedge_def_aux ω η

private theorem algBracketWedge_apply_aux {p q : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A)
    (η : E [⋀^Fin q]→L[ℝ] A) (v : Fin (p + q) → E) :
    algBracketWedge ω η v =
      bracketWedge (ContinuousLinearMap.mul ℝ A - (ContinuousLinearMap.mul ℝ A).flip) ω η v :=
  rfl

/-- Pointwise evaluation of `algBracketWedge`. -/
@[simp]
theorem algBracketWedge_apply {p q : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A) (η : E [⋀^Fin q]→L[ℝ] A)
    (v : Fin (p + q) → E) :
    algBracketWedge ω η v =
      bracketWedge (ContinuousLinearMap.mul ℝ A - (ContinuousLinearMap.mul ℝ A).flip) ω η v :=
  algBracketWedge_apply_aux ω η v

/-- Graded commutator formula for `algBracketWedge` (`main.tex:274`):
`[ω ∧ η] = ω ∧ η + (-1) ^ (p * q + 1) • η ∧ ω`. -/
theorem algBracketWedge_eq_graded_commutator {p q : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A)
    (η : E [⋀^Fin q]→L[ℝ] A) (v : Fin (p + q) → E) :
    algBracketWedge ω η v =
      wedgeMul ω η v +
        (-1 : ℝ) ^ (p * q + 1) • wedgeMul η ω (v ∘ Fin.cast (Nat.add_comm q p)) := by
  rw [algBracketWedge_apply, bracketWedge_commutator_apply, pow_succ, mul_neg_one, neg_smul,
    sub_eq_add_neg]

@[simp]
theorem algBracketWedge_add_left {p q : ℕ} (ω₁ ω₂ : E [⋀^Fin p]→L[ℝ] A)
    (η : E [⋀^Fin q]→L[ℝ] A) :
    algBracketWedge (ω₁ + ω₂) η = algBracketWedge ω₁ η + algBracketWedge ω₂ η := by
  simp only [algBracketWedge_def, bracketWedge_add_left]

@[simp]
theorem algBracketWedge_add_right {p q : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A)
    (η₁ η₂ : E [⋀^Fin q]→L[ℝ] A) :
    algBracketWedge ω (η₁ + η₂) = algBracketWedge ω η₁ + algBracketWedge ω η₂ := by
  simp only [algBracketWedge_def, bracketWedge_add_right]

@[simp]
theorem algBracketWedge_smul_left {p q : ℕ} (c : ℝ) (ω : E [⋀^Fin p]→L[ℝ] A)
    (η : E [⋀^Fin q]→L[ℝ] A) :
    algBracketWedge (c • ω) η = c • algBracketWedge ω η := by
  simp only [algBracketWedge_def, bracketWedge_smul_left]

@[simp]
theorem algBracketWedge_smul_right {p q : ℕ} (c : ℝ) (ω : E [⋀^Fin p]→L[ℝ] A)
    (η : E [⋀^Fin q]→L[ℝ] A) :
    algBracketWedge ω (c • η) = c • algBracketWedge ω η := by
  simp only [algBracketWedge_def, bracketWedge_smul_right]

@[simp]
theorem algBracketWedge_zero_left {p q : ℕ} (η : E [⋀^Fin q]→L[ℝ] A) :
    algBracketWedge (0 : E [⋀^Fin p]→L[ℝ] A) η = 0 := by
  rw [algBracketWedge_def, bracketWedge_zero_left]

@[simp]
theorem algBracketWedge_zero_right {p q : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A) :
    algBracketWedge ω (0 : E [⋀^Fin q]→L[ℝ] A) = 0 := by
  rw [algBracketWedge_def, bracketWedge_zero_right]

@[simp]
theorem algBracketWedge_compContinuousLinearMap {E' : Type*} [SeminormedAddCommGroup E']
    [NormedSpace ℝ E'] {p q : ℕ} (f : E' →L[ℝ] E) (ω : E [⋀^Fin p]→L[ℝ] A)
    (η : E [⋀^Fin q]→L[ℝ] A) :
    algBracketWedge (ω.compContinuousLinearMap f) (η.compContinuousLinearMap f) =
      (algBracketWedge ω η).compContinuousLinearMap f := by
  simp only [algBracketWedge_def, bracketWedge_def, pairedWedge_compContinuousLinearMap]

/-- Graded skew-symmetry of `algBracketWedge`: `[ω ∧ η] = -((-1)^(p*q) • [η ∧ ω])`. -/
theorem algBracketWedge_skew {p q : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A) (η : E [⋀^Fin q]→L[ℝ] A)
    (v : Fin (p + q) → E) :
    algBracketWedge ω η v =
      -((-1 : ℝ) ^ (p * q) • algBracketWedge η ω (v ∘ Fin.cast (Nat.add_comm q p))) := by
  rw [algBracketWedge_apply, algBracketWedge_apply]
  refine bracketWedge_skew (fun a b ↦ ?_) ω η v
  simp [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, sub_eq_add_neg]

/-- For odd-degree forms, `[ω ∧ ω] = 2 • (ω ∧ ω)`. -/
theorem algBracketWedge_self_of_odd {p : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A) (hp : Odd p) :
    algBracketWedge ω ω = (2 : ℝ) • wedgeMul ω ω := by
  rw [algBracketWedge_def, bracketWedge_commutator_self_of_odd ω hp]

/-- For even-degree forms, `[ω ∧ ω] = 0`. -/
@[simp]
theorem algBracketWedge_self_of_even {p : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A) (hp : Even p) :
    algBracketWedge ω ω = 0 := by
  rw [algBracketWedge_def, bracketWedge_commutator_self_of_even ω hp]

/-- Half the bracket square of a one-form is its multiplication wedge square. -/
@[simp]
theorem half_algBracketWedge_self (ω : E [⋀^Fin 1]→L[ℝ] A) :
    (2 : ℝ)⁻¹ • algBracketWedge ω ω = wedgeMul ω ω := by
  rw [algBracketWedge_def, half_bracketWedge_commutator_self ω]

/-- Bracket wedge with a `0`-form on the right is the pointwise commutator. -/
@[simp]
theorem algBracketWedge_apply_zero_right {p : ℕ} (ω : E [⋀^Fin p]→L[ℝ] A)
    (η : E [⋀^Fin 0]→L[ℝ] A) (v : Fin p → E) :
    algBracketWedge ω η v = ω v * η 0 - η 0 * ω v := by
  rw [algBracketWedge_apply, bracketWedge_def, pairedWedge_apply_zero_right]
  simp [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply]

/-- For any `1`-form `α`, `[α ∧ (α ∧ α)] = 0` by associativity of `wedgeMul`. -/
@[simp]
theorem algBracketWedge_self_wedgeMul_self (α : E [⋀^Fin 1]→L[ℝ] A) :
    algBracketWedge α (wedgeMul α α) = 0 := by
  ext v
  rw [algBracketWedge_eq_graded_commutator, wedgeMul_assoc α α α]
  have hcast :
      (v ∘ Fin.cast (Nat.add_comm 2 1)) ∘ Fin.cast (Nat.add_assoc 1 1 1).symm = v := by
    ext i
    rfl
  rw [hcast]
  simp [show (-1 : ℝ) ^ (1 * (1 + 1) + 1) = -1 by norm_num]

/-- Triple Jacobi cancellation for any `1`-form `α`: `[α ∧ [α ∧ α]] = 0`. -/
@[simp]
theorem algBracketWedge_self_algBracketWedge_self (α : E [⋀^Fin 1]→L[ℝ] A) :
    algBracketWedge α (algBracketWedge α α) = 0 := by
  rw [algBracketWedge_self_of_odd α (by decide), algBracketWedge_smul_right,
    algBracketWedge_self_wedgeMul_self, smul_zero]

/-- Postcomposing `algBracketWedge` with left multiplication by a central element `κ` acts on the
second factor. -/
theorem comp_mul_left_algBracketWedge {p q : ℕ} {κ : A} (hκ : ∀ a : A, κ * a = a * κ)
    (ω : E [⋀^Fin p]→L[ℝ] A) (η : E [⋀^Fin q]→L[ℝ] A) :
    (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap (algBracketWedge ω η) =
      algBracketWedge ω ((ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap η) := by
  let Lκ := ContinuousLinearMap.mul ℝ A κ
  let μ := ContinuousLinearMap.mul ℝ A - (ContinuousLinearMap.mul ℝ A).flip
  have hL : ∀ a b : A, Lκ (μ a b) = μ a (Lκ b) := fun a b ↦ by
    simp only [Lκ, μ, _root_.sub_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply]
    calc
      κ * (a * b - b * a) = κ * (a * b) - κ * (b * a) := mul_sub κ (a * b) (b * a)
      _ = a * (κ * b) - (κ * b) * a := by rw [← mul_assoc, hκ a, mul_assoc, mul_assoc]
  rw [algBracketWedge_def, algBracketWedge_def, bracketWedge_def, bracketWedge_def]
  have h := compContinuousAlternatingMap_pairedWedge μ μ.continuous₂ μ μ.continuous₂
    (ContinuousLinearMap.id ℝ A) Lκ Lκ hL ω η
  simpa only [ContinuousLinearMap.id_compContinuousAlternatingMap] using h

section MatrixEntries

/-- Entry extraction from endomorphisms of `EuclideanSpace ℂ (Fin n)` via
`Matrix.toEuclideanCLM`. -/
def euclidEndoEntryCLM (n : ℕ) (a b : Fin n) :
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ] ℂ :=
  { toFun := fun T ↦ ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T) a b
    map_add' := fun _ _ ↦ by simp
    map_smul' := fun r T ↦ by
      have h : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (r • T) =
          r • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
          ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp [h]
    cont := (continuous_apply_apply a b).comp
      (Matrix.continuous_toEuclideanCLM_symm (ι := Fin n) (𝕜 := ℂ)) }

private theorem euclidEndoEntryCLM_apply_aux (n : ℕ) (a b : Fin n)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    euclidEndoEntryCLM n a b T =
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T) a b :=
  rfl

/-- Definitional formula for `euclidEndoEntryCLM`. -/
theorem euclidEndoEntryCLM_def (n : ℕ) (a b : Fin n) :
    ⇑(euclidEndoEntryCLM n a b) =
      fun T ↦ ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T) a b :=
  funext (euclidEndoEntryCLM_apply_aux n a b)

/-- Pointwise evaluation of `euclidEndoEntryCLM`. -/
@[simp]
theorem euclidEndoEntryCLM_apply (n : ℕ) (a b : Fin n)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    euclidEndoEntryCLM n a b T =
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T) a b :=
  euclidEndoEntryCLM_apply_aux n a b T

/-- Entrywise index formula for the graded commutator wedge of `EuclideanSpace ℂ (Fin n)`
endomorphism-valued forms (`main.tex:274`). -/
theorem euclidEndo_algBracketWedge_apply {n p q : ℕ}
    (ω : E [⋀^Fin p]→L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (η : E [⋀^Fin q]→L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (v : Fin (p + q) → E) (a b : Fin n) :
    euclidEndoEntryCLM n a b (algBracketWedge ω η v) =
      ∑ c : Fin n,
        (wedgeMul ((euclidEndoEntryCLM n a c).compContinuousAlternatingMap ω)
            ((euclidEndoEntryCLM n c b).compContinuousAlternatingMap η) v +
          (-1 : ℝ) ^ (p * q + 1) •
            wedgeMul ((euclidEndoEntryCLM n a c).compContinuousAlternatingMap η)
              ((euclidEndoEntryCLM n c b).compContinuousAlternatingMap ω)
              (v ∘ Fin.cast (Nat.add_comm q p))) := by
  have hmul : ∀ {r s : ℕ}
      (φ : E [⋀^Fin r]→L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
      (ψ : E [⋀^Fin s]→L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
      (w : Fin (r + s) → E),
      euclidEndoEntryCLM n a b (wedgeMul φ ψ w) =
        ∑ c : Fin n, wedgeMul ((euclidEndoEntryCLM n a c).compContinuousAlternatingMap φ)
          ((euclidEndoEntryCLM n c b).compContinuousAlternatingMap ψ) w := by
    intro r s φ ψ w
    have hmul_entry (T S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
        euclidEndoEntryCLM n a b (T * S) =
          ∑ c : Fin n, euclidEndoEntryCLM n a c T * euclidEndoEntryCLM n c b S := by
      rw [euclidEndoEntryCLM_apply, map_mul, Matrix.mul_apply]
      rfl
    simp only [wedgeMul_def, pairedWedge_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
    rw [map_smul, _root_.map_sum]
    simp only [Units.smul_def, map_zsmul, hmul_entry, Finset.smul_sum]
    exact Finset.sum_comm
  rw [algBracketWedge_eq_graded_commutator, map_add, map_smul, hmul ω η v,
    hmul η ω (v ∘ Fin.cast (Nat.add_comm q p)), Finset.smul_sum, ← Finset.sum_add_distrib]

/-- Entry extraction as a real-linear continuous map on complex matrices. -/
def matrixEntryCLM (ι : Type*) (a b : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  { toFun := fun M ↦ M a b
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_apply_apply a b }

private theorem matrixEntryCLM_apply_aux (ι : Type*) (a b : ι)
    (M : Matrix ι ι ℂ) : matrixEntryCLM ι a b M = M a b := rfl

/-- Definitional formula for `matrixEntryCLM`. -/
theorem matrixEntryCLM_def (ι : Type*) (a b : ι) :
    ⇑(matrixEntryCLM ι a b) = fun M ↦ M a b :=
  funext (matrixEntryCLM_apply_aux ι a b)

/-- Pointwise evaluation of `matrixEntryCLM`. -/
@[simp]
theorem matrixEntryCLM_apply (ι : Type*) (a b : ι) (M : Matrix ι ι ℂ) :
    matrixEntryCLM ι a b M = M a b :=
  matrixEntryCLM_apply_aux ι a b M

open scoped Matrix.Norms.Operator in
/-- Entrywise index formula for the graded commutator wedge of matrix-valued forms (`main.tex:274`):
`[ω ∧ η]^a_b = ∑ c, (ω^a_c ∧ η^c_b + (-1)^(pq+1) • η^a_c ∧ ω^c_b)`. -/
theorem matrix_algBracketWedge_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ}
    (ω : E [⋀^Fin p]→L[ℝ] Matrix ι ι ℂ) (η : E [⋀^Fin q]→L[ℝ] Matrix ι ι ℂ)
    (v : Fin (p + q) → E) (a b : ι) :
    (algBracketWedge ω η v) a b =
      ∑ c : ι,
        (wedgeMul ((matrixEntryCLM ι a c).compContinuousAlternatingMap ω)
            ((matrixEntryCLM ι c b).compContinuousAlternatingMap η) v +
          (-1 : ℝ) ^ (p * q + 1) •
            wedgeMul ((matrixEntryCLM ι a c).compContinuousAlternatingMap η)
              ((matrixEntryCLM ι c b).compContinuousAlternatingMap ω)
              (v ∘ Fin.cast (Nat.add_comm q p))) := by
  have hwedge : ∀ {r s : ℕ} (φ : E [⋀^Fin r]→L[ℝ] Matrix ι ι ℂ)
      (ψ : E [⋀^Fin s]→L[ℝ] Matrix ι ι ℂ) (w : Fin (r + s) → E),
      wedgeMul φ ψ w =
        ((r.factorial : ℝ) * s.factorial)⁻¹ • ∑ σ : Equiv.Perm (Fin (r + s)),
          Equiv.Perm.sign σ •
            (φ (fun i ↦ w (σ (Fin.castAdd s i))) * ψ (fun j ↦ w (σ (Fin.natAdd r j)))) := by
    intro r s φ ψ w
    erw [wedgeMul_def, pairedWedge_apply]
    rfl
  have hmul : ∀ {r s : ℕ} (φ : E [⋀^Fin r]→L[ℝ] Matrix ι ι ℂ)
      (ψ : E [⋀^Fin s]→L[ℝ] Matrix ι ι ℂ) (w : Fin (r + s) → E),
      (wedgeMul φ ψ w) a b =
        ∑ c : ι, wedgeMul ((matrixEntryCLM ι a c).compContinuousAlternatingMap φ)
          ((matrixEntryCLM ι c b).compContinuousAlternatingMap ψ) w := by
    intro r s φ ψ w
    rw [hwedge]
    simp only [wedgeMul_def, pairedWedge_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      matrixEntryCLM_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Finset.smul_sum]
    rw [Finset.sum_comm]
  have hbr : algBracketWedge ω η v =
      wedgeMul ω η v + (-1 : ℝ) ^ (p * q + 1) • wedgeMul η ω (v ∘ Fin.cast (Nat.add_comm q p)) :=
    algBracketWedge_eq_graded_commutator ω η v
  rw [hbr, Matrix.add_apply, Matrix.smul_apply, hmul ω η v,
    hmul η ω (v ∘ Fin.cast (Nat.add_comm q p)), Finset.smul_sum, ← Finset.sum_add_distrib]

end MatrixEntries

end AlgebraOps

section CalculusOps

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- Regularity preservation for `algBracketWedge` within a set. -/
theorem contDiffWithinAt_algBracketWedge {p q : ℕ} {m : WithTop ℕ∞} {s : Set E} {x : E}
    {ω : E → E [⋀^Fin p]→L[ℝ] A} {η : E → E [⋀^Fin q]→L[ℝ] A}
    (hω : ContDiffWithinAt ℝ m ω s x) (hη : ContDiffWithinAt ℝ m η s x) :
    ContDiffWithinAt ℝ m (fun y ↦ algBracketWedge (ω y) (η y)) s x := by
  simpa only [algBracketWedge_def, bracketWedge_def] using
    (contDiffWithinAt_const (c := ContinuousLinearMap.mul ℝ A -
      (ContinuousLinearMap.mul ℝ A).flip)).pairedWedge hω hη

/-- Regularity preservation for `algBracketWedge` on a set. -/
theorem contDiffOn_algBracketWedge {p q : ℕ} {m : WithTop ℕ∞} {s : Set E}
    {ω : E → E [⋀^Fin p]→L[ℝ] A} {η : E → E [⋀^Fin q]→L[ℝ] A}
    (hω : ContDiffOn ℝ m ω s) (hη : ContDiffOn ℝ m η s) :
    ContDiffOn ℝ m (fun y ↦ algBracketWedge (ω y) (η y)) s :=
  fun x hx ↦ contDiffWithinAt_algBracketWedge (hω x hx) (hη x hx)

/-- Differentiability preservation for `algBracketWedge` at a point. -/
theorem differentiableAt_algBracketWedge {p q : ℕ} {x : E}
    {ω : E → E [⋀^Fin p]→L[ℝ] A} {η : E → E [⋀^Fin q]→L[ℝ] A}
    (hω : DifferentiableAt ℝ ω x) (hη : DifferentiableAt ℝ η x) :
    DifferentiableAt ℝ (fun y ↦ algBracketWedge (ω y) (η y)) x := by
  simpa only [algBracketWedge_def, bracketWedge_def] using
    (differentiableAt_const (ContinuousLinearMap.mul ℝ A -
      (ContinuousLinearMap.mul ℝ A).flip)).pairedWedge hω hη

/-- Graded Leibniz rule for `extDeriv` on `algBracketWedge`:
`d[ω ∧ η] = [dω ∧ η] + (-1)^p • [ω ∧ dη]`. -/
theorem extDeriv_algBracketWedge {p q : ℕ} {ω : E → E [⋀^Fin p]→L[ℝ] A}
    {η : E → E [⋀^Fin q]→L[ℝ] A} {x : E}
    (hω : DifferentiableAt ℝ ω x) (hη : DifferentiableAt ℝ η x)
    (v : Fin (p + q + 1) → E) :
    extDeriv (fun y ↦ algBracketWedge (ω y) (η y)) x v =
      algBracketWedge (extDeriv ω x) (η x)
          (v ∘ Fin.cast (show p + 1 + q = p + q + 1 by omega)) +
        (-1 : ℝ) ^ p • algBracketWedge (ω x) (extDeriv η x)
          (v ∘ Fin.cast (show p + (q + 1) = p + q + 1 by omega)) := by
  simp only [algBracketWedge_def, bracketWedge_def]
  exact extDeriv_pairedWedge _ hω hη v

/-- Exterior derivative of the multiplication wedge square of a `1`-form:
`d(α ∧ α) = [dα ∧ α]`. -/
theorem extDeriv_wedgeMul_self {α : E → E [⋀^Fin 1]→L[ℝ] A} {x : E}
    (hα : DifferentiableAt ℝ α x) (v : Fin 3 → E) :
    extDeriv (fun y ↦ wedgeMul (α y) (α y)) x v =
      algBracketWedge (extDeriv α x) (α x) (v ∘ Fin.cast (show 2 + 1 = 1 + 1 + 1 by omega)) := by
  have h : extDeriv (fun y ↦ wedgeMul (α y) (α y)) x v =
      wedgeMul (extDeriv α x) (α x) (v ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by omega)) +
        (-1 : ℝ) ^ 1 • wedgeMul (α x) (extDeriv α x)
          (v ∘ Fin.cast (show 1 + (1 + 1) = 1 + 1 + 1 by omega)) := by
    simp only [wedgeMul_def]
    exact extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ A) hα hα v
  rw [h, algBracketWedge_eq_graded_commutator]
  simp [show (-1 : ℝ) ^ 3 = -1 by norm_num]

/-- Exterior derivative of `[α ∧ α]` for a `1`-form `α`:
`d[α ∧ α] = (-2) • [α ∧ dα]`. -/
theorem extDeriv_algBracketWedge_self {α : E → E [⋀^Fin 1]→L[ℝ] A} {x : E}
    (hα : DifferentiableAt ℝ α x) (v : Fin 3 → E) :
    extDeriv (fun y ↦ algBracketWedge (α y) (α y)) x v =
      (-2 : ℝ) • algBracketWedge (α x) (extDeriv α x)
        (v ∘ Fin.cast (show 1 + (1 + 1) = 1 + 1 + 1 by omega)) := by
  have hfun : (fun y ↦ algBracketWedge (α y) (α y)) = (2 : ℝ) • fun y ↦ wedgeMul (α y) (α y) := by
    ext y w
    rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      algBracketWedge_self_of_odd (α y) (by decide)]
    rfl
  rw [hfun, extDeriv_smul, ContinuousAlternatingMap.smul_apply, extDeriv_wedgeMul_self hα,
    algBracketWedge_skew]
  simp only [Function.comp_def, pow_mul, smul_neg, smul_smul]
  norm_num

/-- Interior-product antiderivation rule for `algBracketWedge` in positive degrees. -/
theorem curryLeft_algBracketWedge {p q : ℕ} (ω : E [⋀^Fin (p + 1)]→L[ℝ] A)
    (η : E [⋀^Fin (q + 1)]→L[ℝ] A) (u : E) (w : Fin (p + 1 + q) → E) :
    (algBracketWedge ω η).curryLeft u w =
      algBracketWedge (ω.curryLeft u) η
          (w ∘ Fin.cast (show p + (q + 1) = p + 1 + q by omega)) +
        (-1 : ℝ) ^ (p + 1) • algBracketWedge ω (η.curryLeft u) w := by
  simp only [algBracketWedge_def, bracketWedge_def]
  exact curryLeft_pairedWedge _ ω η u w

/-- Interior-product rule for `algBracketWedge` when the second form has degree `0`. -/
theorem curryLeft_algBracketWedge_zero_right {p : ℕ} (ω : E [⋀^Fin (p + 1)]→L[ℝ] A)
    (η : E [⋀^Fin 0]→L[ℝ] A) (u : E) :
    (algBracketWedge ω η).curryLeft u = algBracketWedge (ω.curryLeft u) η := by
  ext w
  simp only [curryLeft_apply_apply, algBracketWedge_apply_zero_right]

/-- Interior-product rule for `algBracketWedge` when the first form has degree `0`. -/
theorem curryLeft_algBracketWedge_zero_left {q : ℕ} (ω : E [⋀^Fin 0]→L[ℝ] A)
    (η : E [⋀^Fin (q + 1)]→L[ℝ] A) (u : E) :
    (algBracketWedge ω η).curryLeft u = algBracketWedge ω (η.curryLeft u) := by
  ext w
  have harg : (Matrix.vecCons u w) ∘ Fin.cast (Nat.zero_add (q + 1)).symm =
      Matrix.vecCons u (w ∘ Fin.cast (Nat.zero_add q).symm) := by
    ext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    rfl
  rw [curryLeft_apply_apply, algBracketWedge_apply, bracketWedge_def, pairedWedge_apply_zero_left,
    harg, algBracketWedge_apply, bracketWedge_def, pairedWedge_apply_zero_left]
  rfl

/-- If a `1`-form `ω` satisfies `i_u ω = 0`, then `i_u [ω ∧ η] = -[ω ∧ i_u η]`. -/
theorem curryLeft_algBracketWedge_of_curryLeft_eq_zero {q : ℕ}
    {ω : E [⋀^Fin 1]→L[ℝ] A} (η : E [⋀^Fin (q + 1)]→L[ℝ] A) {u : E}
    (hω : ω.curryLeft u = 0) :
    (algBracketWedge ω η).curryLeft u = -algBracketWedge ω (η.curryLeft u) := by
  ext w
  change (algBracketWedge ω η).curryLeft u w = (-algBracketWedge ω (η.curryLeft u)) w
  rw [curryLeft_algBracketWedge, hω, algBracketWedge_zero_left]
  simp

/-- If a `1`-form `ω` satisfies `i_u ω = 0`, then `i_u [ω ∧ ω] = 0`. -/
theorem curryLeft_algBracketWedge_self_of_curryLeft_eq_zero {ω : E [⋀^Fin 1]→L[ℝ] A} {u : E}
    (hω : ω.curryLeft u = 0) :
    (algBracketWedge ω ω).curryLeft u = 0 := by
  rw [curryLeft_algBracketWedge_of_curryLeft_eq_zero ω hω, hω, algBracketWedge_zero_right, neg_zero]

/-- Degree-`0` Lie derivative derivation rule for `algBracketWedge`:
`L_V [ω ∧ η] = [L_V ω ∧ η] + [ω ∧ L_V η]`. -/
theorem lieDerivForm_algBracketWedge {p q : ℕ} {V : E → E}
    {ω : E → E [⋀^Fin p]→L[ℝ] A} {η : E → E [⋀^Fin q]→L[ℝ] A} {x : E}
    (hω : DifferentiableAt ℝ ω x) (hη : DifferentiableAt ℝ η x) :
    lieDerivForm V (fun y ↦ algBracketWedge (ω y) (η y)) x =
      algBracketWedge (lieDerivForm V ω x) (η x) +
        algBracketWedge (ω x) (lieDerivForm V η x) := by
  simp only [algBracketWedge_def, bracketWedge_def]
  exact lieDerivForm_pairedWedge _ hω hη

private lemma lieDerivForm_compContinuousAlternatingMap {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {k : ℕ} (L : A →L[ℝ] B) {V : E → E} {ω : E → E [⋀^Fin k]→L[ℝ] A}
    {x : E} (hω : DifferentiableAt ℝ ω x) :
    lieDerivForm V (fun y ↦ L.compContinuousAlternatingMap (ω y)) x =
      L.compContinuousAlternatingMap (lieDerivForm V ω x) := by
  let T : (E [⋀^Fin k]→L[ℝ] A) →L[ℝ] (E [⋀^Fin k]→L[ℝ] B) :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E A B (Fin k) L
  have hT : HasFDerivAt (fun y ↦ L.compContinuousAlternatingMap (ω y))
      (T.comp (fderiv ℝ ω x)) x :=
    T.hasFDerivAt.comp x hω.hasFDerivAt
  ext v
  rw [lieDerivForm_apply, hT.fderiv, ContinuousLinearMap.comp_apply]
  change L ((fderiv ℝ ω x (V x)) v) +
      ∑ i, L ((ω x) (Function.update v i (fderiv ℝ V x (v i)))) =
    L ((lieDerivForm V ω x) v)
  rw [lieDerivForm_apply, ← _root_.map_sum, ← ContinuousLinearMap.map_add]

end CalculusOps

end AlgBracketWedge

section FockSchwingerGauge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Fock–Schwinger radial gauge condition (`\eqref{gc}`): `i_{\mathfrak r} α = 0` on `U`. -/
def IsFockSchwinger {k : ℕ} (α : E → E [⋀^Fin (k + 1)]→L[ℝ] F) (U : Set E) : Prop :=
  ∀ x ∈ U, (α x).curryLeft x = 0

private theorem isFockSchwinger_def_aux {k : ℕ} (α : E → E [⋀^Fin (k + 1)]→L[ℝ] F)
    (U : Set E) : IsFockSchwinger α U = (∀ x ∈ U, (α x).curryLeft x = 0) := rfl

/-- Definitional formula for `IsFockSchwinger`. -/
theorem isFockSchwinger_def {k : ℕ} (α : E → E [⋀^Fin (k + 1)]→L[ℝ] F) (U : Set E) :
    IsFockSchwinger α U = (∀ x ∈ U, (α x).curryLeft x = 0) :=
  isFockSchwinger_def_aux α U

/-- Characterization of `IsFockSchwinger`. -/
@[simp]
theorem isFockSchwinger_iff {k : ℕ} (α : E → E [⋀^Fin (k + 1)]→L[ℝ] F) (U : Set E) :
    IsFockSchwinger α U ↔ ∀ x ∈ U, (α x).curryLeft x = 0 := by
  rw [isFockSchwinger_def]

/-- For `1`-forms, `IsFockSchwinger α U` is equivalent to `α x ![x] = 0` on `U`. -/
theorem isFockSchwinger_one_iff (α : E → E [⋀^Fin 1]→L[ℝ] F) (U : Set E) :
    IsFockSchwinger α U ↔ ∀ x ∈ U, α x ![x] = 0 := by
  rw [isFockSchwinger_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa using congrArg (fun β ↦ β ![]) (h x hx)
  · ext w
    have hw : Matrix.vecCons x w = ![x] := by ext i; fin_cases i; rfl
    simpa [curryLeft_apply_apply, hw] using h x hx

section GaugeVariation

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [Algebra ℂ B]
  [ContinuousConstSMul ℂ B] [SMulCommClass ℝ ℂ B]

/-- Infinitesimal Yang–Mills gauge variation (`main.tex:285` footnote):
`A ↦ A + i [A, χ] - g⁻¹ dχ`. -/
def ymGaugeVariation (g : ℝ) (α : E → E [⋀^Fin 1]→L[ℝ] B) (χ : E → B) (x : E) :
    E [⋀^Fin 1]→L[ℝ] B :=
  α x + Complex.I • algBracketWedge (α x) (constOfIsEmpty ℝ E (Fin 0) (χ x)) -
    (g : ℂ)⁻¹ • extDeriv (fun y ↦ constOfIsEmpty ℝ E (Fin 0) (χ y)) x

private theorem ymGaugeVariation_apply_aux (g : ℝ) (α : E → E [⋀^Fin 1]→L[ℝ] B) (χ : E → B)
    (x : E) :
    ymGaugeVariation g α χ x =
      α x + Complex.I • algBracketWedge (α x) (constOfIsEmpty ℝ E (Fin 0) (χ x)) -
        (g : ℂ)⁻¹ • extDeriv (fun y ↦ constOfIsEmpty ℝ E (Fin 0) (χ y)) x :=
  rfl

/-- Definitional formula for `ymGaugeVariation`. -/
theorem ymGaugeVariation_def (g : ℝ) (α : E → E [⋀^Fin 1]→L[ℝ] B) (χ : E → B) :
    ymGaugeVariation g α χ = fun x ↦
      α x + Complex.I • algBracketWedge (α x) (constOfIsEmpty ℝ E (Fin 0) (χ x)) -
        (g : ℂ)⁻¹ • extDeriv (fun y ↦ constOfIsEmpty ℝ E (Fin 0) (χ y)) x :=
  funext (ymGaugeVariation_apply_aux g α χ)

/-- Pointwise evaluation of `ymGaugeVariation`. -/
@[simp]
theorem ymGaugeVariation_apply (g : ℝ) (α : E → E [⋀^Fin 1]→L[ℝ] B) (χ : E → B) (x : E) :
    ymGaugeVariation g α χ x =
      α x + Complex.I • algBracketWedge (α x) (constOfIsEmpty ℝ E (Fin 0) (χ x)) -
        (g : ℂ)⁻¹ • extDeriv (fun y ↦ constOfIsEmpty ℝ E (Fin 0) (χ y)) x :=
  ymGaugeVariation_apply_aux g α χ x

private lemma curryLeft_smul_complex {k : ℕ} (c : ℂ) (ω : E [⋀^Fin (k + 1)]→L[ℝ] B) (x : E) :
    (c • ω).curryLeft x = c • ω.curryLeft x := by
  ext v
  rfl

/-- If `α` satisfies the Fock–Schwinger gauge on `U` and `g ≠ 0`, then `ymGaugeVariation g α χ`
preserves Fock–Schwinger gauge on `U` iff `fderiv ℝ χ x x = 0` for all `x ∈ U`. -/
theorem isFockSchwinger_ymGaugeVariation_iff {U : Set E} {g : ℝ} (hg : g ≠ 0)
    {α : E → E [⋀^Fin 1]→L[ℝ] B} (hα : IsFockSchwinger α U) (χ : E → B) :
    IsFockSchwinger (ymGaugeVariation g α χ) U ↔ ∀ x ∈ U, fderiv ℝ χ x x = 0 := by
  rw [isFockSchwinger_iff]
  rw [isFockSchwinger_iff] at hα
  have hsub (f g : E [⋀^Fin 1]→L[ℝ] B) (y : E) :
      (f - g).curryLeft y = f.curryLeft y - g.curryLeft y := by
    ext w
    rfl
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hcur := h x hx
    rw [ymGaugeVariation_apply, hsub, curryLeft_add, _root_.add_apply, hα x hx,
      zero_add, curryLeft_smul_complex, curryLeft_algBracketWedge_zero_right, hα x hx,
      algBracketWedge_zero_left, smul_zero, zero_sub, curryLeft_smul_complex, neg_eq_zero] at hcur
    have hv := congrArg (fun β : E [⋀^Fin 0]→L[ℝ] B ↦ β ![]) hcur
    simp only [ContinuousAlternatingMap.smul_apply, curryLeft_apply_apply,
      extDeriv_constOfIsEmpty, ofSubsingleton_apply_apply, coe_zero, Pi.zero_apply,
      Matrix.cons_val_zero, smul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero, hg, false_or] at hv
    exact hv
  · rw [ymGaugeVariation_apply, hsub, curryLeft_add, _root_.add_apply, hα x hx,
      zero_add, curryLeft_smul_complex, curryLeft_algBracketWedge_zero_right, hα x hx,
      algBracketWedge_zero_left, smul_zero, zero_sub, curryLeft_smul_complex, neg_eq_zero]
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, curryLeft_apply_apply,
      extDeriv_constOfIsEmpty, ofSubsingleton_apply_apply, coe_zero, Pi.zero_apply,
      Matrix.cons_val_zero, h x hx, smul_zero]

/-- Complete gauge fixing (`main.tex:285` footnote): when `α` is in Fock–Schwinger gauge on a
star-convex open neighborhood `U` of `0` and `g ≠ 0`, a differentiable infinitesimal gauge
parameter `χ` preserves Fock–Schwinger gauge iff `fderiv ℝ χ x x = 0` on `U`, iff `χ` is constant
on `U`. -/
theorem fockSchwinger_gauge_fixed {U : Set E} (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    {g : ℝ} (hg : g ≠ 0) {α : E → E [⋀^Fin 1]→L[ℝ] B} (hα : IsFockSchwinger α U)
    {χ : E → B} (hχ : DifferentiableOn ℝ χ U) :
    (IsFockSchwinger (ymGaugeVariation g α χ) U ↔ ∀ x ∈ U, fderiv ℝ χ x x = 0) ∧
      ((∀ x ∈ U, fderiv ℝ χ x x = 0) ↔ ∀ x ∈ U, χ x = χ 0) := by
  refine ⟨isFockSchwinger_ymGaugeVariation_iff hg hα χ, ⟨fun hd x hx ↦ ?_, fun hc x hx ↦ ?_⟩⟩
  · have hsub : DifferentiableOn ℝ (fun y ↦ χ y - χ 0) U := hχ.sub (differentiableOn_const (χ 0))
    have hder : ∀ y ∈ U, fderiv ℝ (fun z ↦ χ z - χ 0) y y = 0 := fun y hy ↦ by
      have hdf := (hχ.differentiableAt (hUo.mem_nhds hy)).hasFDerivAt.sub_const (χ 0)
      rw [hdf.fderiv]
      exact hd y hy
    exact sub_eq_zero.mp (eq_zero_of_fderiv_id_eq_zero hs hUo hsub (sub_self _) hder hx)
  · have hev : χ =ᶠ[𝓝 x] fun _ ↦ χ 0 := eventually_of_mem (hUo.mem_nhds hx) hc
    simp [hev.fderiv_eq]

/-- Ray-derivative characterization (`main.tex:285` footnote): preserving Fock–Schwinger gauge on
a star-convex open neighborhood `U` of `0` is equivalent to `d/dt (χ (t • x)) = 0` along rays. -/
theorem isFockSchwinger_ymGaugeVariation_iff_ray_deriv {U : Set E}
    (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U) {g : ℝ} (hg : g ≠ 0)
    {α : E → E [⋀^Fin 1]→L[ℝ] B} (hα : IsFockSchwinger α U)
    {χ : E → B} (hχ : DifferentiableOn ℝ χ U) :
    IsFockSchwinger (ymGaugeVariation g α χ) U ↔
      ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ χ (s • x)) 0 t := by
  have hfix := fockSchwinger_gauge_fixed hs hUo hg hα hχ
  refine ⟨fun h x hx t ht ↦ ?_, fun h ↦ hfix.1.mpr fun x hx ↦ ?_⟩
  · have hconst := hfix.2.mp (hfix.1.mp h)
    have hmem : t • x ∈ U := by
      simpa only [AffineMap.lineMap_apply_module', sub_zero, smul_zero, add_zero] using
        hs.segment_subset hx (lineMap_mem_segment ℝ (0 : E) x ht)
    have hcont : Continuous (fun s : ℝ ↦ s • x) := continuous_id.smul continuous_const
    have hev : (fun s : ℝ ↦ χ (s • x)) =ᶠ[𝓝 t] fun _ ↦ χ 0 := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hUo.mem_nhds hmem)] with s hs_mem
      exact hconst (s • x) hs_mem
    exact (hasDerivAt_const t (χ 0)).congr_of_eventuallyEq hev
  · have h1 := h x hx 1 (by norm_num)
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x (1 : ℝ) := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hda : HasFDerivAt χ (fderiv ℝ χ x) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact (hχ.differentiableAt (hUo.mem_nhds hx)).hasFDerivAt
    exact (hda.comp_hasDerivAt 1 hsmul).unique h1

/-- Global gauge uniqueness (`main.tex:285` footnote): on a nontrivial normed space `E`, any
differentiable gauge parameter `χ` preserving Fock–Schwinger gauge on all of `E` and decaying
to `0` at infinity vanishes identically. -/
theorem eq_zero_of_fockSchwinger_gauge_variation_tendsto [Nontrivial E] {g : ℝ} (hg : g ≠ 0)
    {α : E → E [⋀^Fin 1]→L[ℝ] B} (hα : IsFockSchwinger α Set.univ)
    {χ : E → B} (hχ : Differentiable ℝ χ)
    (hpres : IsFockSchwinger (ymGaugeVariation g α χ) Set.univ)
    (htend : Tendsto χ (cocompact E) (𝓝 0)) :
    χ = 0 := by
  have hfix := fockSchwinger_gauge_fixed (convex_univ.starConvex (mem_univ (0 : E))) isOpen_univ hg
    hα hχ.differentiableOn
  have hconst : ∀ x : E, χ x = χ 0 := fun x ↦ hfix.2.mp (hfix.1.mp hpres) x (mem_univ x)
  have hnoncomp : NoncompactSpace E := ⟨fun h ↦ by
    obtain ⟨r, hr⟩ := h.isBounded.subset_ball (0 : E)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨n, hn⟩ := exists_nat_gt (r / ‖v‖)
    have hmem := hr (mem_univ ((n : ℝ) • v))
    rw [mem_ball_zero_iff, norm_smul, Real.norm_natCast] at hmem
    exact absurd hmem (not_lt.mpr ((div_lt_iff₀ hnv).mp hn).le)⟩
  have hne : NeBot (cocompact E) := Filter.cocompact_neBot_iff.mpr hnoncomp
  have htend_const : Tendsto (fun _ : E ↦ χ 0) (cocompact E) (𝓝 0) := by
    simpa only [← funext hconst] using htend
  have h0 : χ 0 = 0 := tendsto_nhds_unique tendsto_const_nhds htend_const
  ext x
  exact (hconst x).trans h0

end GaugeVariation

end FockSchwingerGauge

section DurandMendelGeneral

section CoreDefs

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- Yang–Mills field strength map `F = dα + (1/2) κ [α ∧ α]` (`\eqref{FS}`). -/
def ymFieldStrength (κ : A) (α : E → E [⋀^Fin 1]→L[ℝ] A) (x : E) : E [⋀^Fin 2]→L[ℝ] A :=
  extDeriv α x +
    (2 : ℝ)⁻¹ •
      (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
        (algBracketWedge (α x) (α x))

private theorem ymFieldStrength_apply_aux (κ : A) (α : E → E [⋀^Fin 1]→L[ℝ] A) (x : E) :
    ymFieldStrength κ α x =
      extDeriv α x +
        (2 : ℝ)⁻¹ •
          (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
            (algBracketWedge (α x) (α x)) :=
  rfl

/-- Definitional formula for `ymFieldStrength`. -/
theorem ymFieldStrength_def (κ : A) (α : E → E [⋀^Fin 1]→L[ℝ] A) :
    ymFieldStrength κ α = fun x ↦
      extDeriv α x +
        (2 : ℝ)⁻¹ •
          (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
            (algBracketWedge (α x) (α x)) :=
  funext (ymFieldStrength_apply_aux κ α)

/-- Pointwise evaluation of `ymFieldStrength`. -/
@[simp]
theorem ymFieldStrength_apply (κ : A) (α : E → E [⋀^Fin 1]→L[ℝ] A) (x : E) :
    ymFieldStrength κ α x =
      extDeriv α x +
        (2 : ℝ)⁻¹ •
          (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
            (algBracketWedge (α x) (α x)) :=
  ymFieldStrength_apply_aux κ α x

/-- Radial connection reconstructed from a `2`-form via the Poincaré homotopy (`\eqref{RS}`). -/
def ymRadialConn (F : E → E [⋀^Fin 2]→L[ℝ] A) (x : E) : E [⋀^Fin 1]→L[ℝ] A :=
  poincareHomotopy (0 : E) F x

private theorem ymRadialConn_apply_aux (F : E → E [⋀^Fin 2]→L[ℝ] A) (x : E) :
    ymRadialConn F x = poincareHomotopy (0 : E) F x := rfl

/-- Definitional formula for `ymRadialConn`. -/
theorem ymRadialConn_def (F : E → E [⋀^Fin 2]→L[ℝ] A) :
    ymRadialConn F = poincareHomotopy (0 : E) F :=
  funext (ymRadialConn_apply_aux F)

/-- Pointwise evaluation of `ymRadialConn`. -/
@[simp]
theorem ymRadialConn_apply (F : E → E [⋀^Fin 2]→L[ℝ] A) (x : E) :
    ymRadialConn F x = poincareHomotopy (0 : E) F x :=
  ymRadialConn_apply_aux F x

/-- The Yang–Mills Bianchi identity (`\eqref{BI}`) on `U` with `A = ymRadialConn F`:
`dF + κ [A ∧ F] = 0` on `U`. -/
def ymBianchiHolds (κ : A) (U : Set E) (F : E → E [⋀^Fin 2]→L[ℝ] A) : Prop :=
  ∀ x ∈ U,
    extDeriv F x +
      (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
        (algBracketWedge (ymRadialConn F x) (F x)) = 0

private theorem ymBianchiHolds_def_aux (κ : A) (U : Set E) (F : E → E [⋀^Fin 2]→L[ℝ] A) :
    ymBianchiHolds κ U F =
      (∀ x ∈ U, extDeriv F x +
        (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
          (algBracketWedge (ymRadialConn F x) (F x)) = 0) :=
  rfl

/-- Definitional formula for `ymBianchiHolds`. -/
theorem ymBianchiHolds_def (κ : A) (U : Set E) (F : E → E [⋀^Fin 2]→L[ℝ] A) :
    ymBianchiHolds κ U F =
      (∀ x ∈ U, extDeriv F x +
        (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
          (algBracketWedge (ymRadialConn F x) (F x)) = 0) :=
  ymBianchiHolds_def_aux κ U F

/-- Characterization of `ymBianchiHolds`. -/
@[simp]
theorem ymBianchiHolds_iff (κ : A) (U : Set E) (F : E → E [⋀^Fin 2]→L[ℝ] A) :
    ymBianchiHolds κ U F ↔
      ∀ x ∈ U, extDeriv F x +
        (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
          (algBracketWedge (ymRadialConn F x) (F x)) = 0 := by
  rw [ymBianchiHolds_def]

private lemma contDiffWithinAt_compCLM {k : ℕ} {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (L : A →L[ℝ] B) {m : WithTop ℕ∞} {s : Set E} {x : E}
    {ω : E → E [⋀^Fin k]→L[ℝ] A} (hω : ContDiffWithinAt ℝ m ω s x) :
    ContDiffWithinAt ℝ m (fun y ↦ L.compContinuousAlternatingMap (ω y)) s x :=
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E A B
    (Fin k) L).contDiff.comp_contDiffWithinAt hω

private lemma contDiffOn_compCLM {k : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {m : WithTop ℕ∞} {s : Set E} {ω : E → E [⋀^Fin k]→L[ℝ] A}
    (hω : ContDiffOn ℝ m ω s) :
    ContDiffOn ℝ m (fun y ↦ L.compContinuousAlternatingMap (ω y)) s :=
  fun x hx ↦ contDiffWithinAt_compCLM L (hω x hx)

private lemma differentiableAt_compCLM {k : ℕ} {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (L : A →L[ℝ] B) {x : E} {ω : E → E [⋀^Fin k]→L[ℝ] A}
    (hω : DifferentiableAt ℝ ω x) :
    DifferentiableAt ℝ (fun y ↦ L.compContinuousAlternatingMap (ω y)) x :=
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E A B
    (Fin k) L).differentiableAt.comp x hω

end CoreDefs

section Theorems

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- Smoothness preservation for `ymFieldStrength` on open sets. -/
theorem contDiffOn_ymFieldStrength (κ : A) {U : Set E} (hUo : IsOpen U)
    {α : E → E [⋀^Fin 1]→L[ℝ] A} (hα : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ymFieldStrength κ α) U := by
  have hdα := contDiffOn_extDeriv hUo hα
  have hbr := contDiffOn_algBracketWedge hα hα
  have hmul := (contDiffOn_compCLM (ContinuousLinearMap.mul ℝ A κ) hbr).const_smul (2 : ℝ)⁻¹
  simpa only [ymFieldStrength_def] using hdα.add hmul

/-- Smoothness and Fock–Schwinger gauge preservation for `ymRadialConn`. -/
theorem ymRadialConn_mapsTo (κ : A) {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {F : E → E [⋀^Fin 2]→L[ℝ] A}
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ymRadialConn F) U ∧
      IsFockSchwinger (ymRadialConn F) U := by
  let _ := κ
  exact ⟨hs.contDiffOn_poincareHomotopy hUo hF, fun x _ ↦ curryLeft_poincareHomotopy_zero F x⟩

omit [CompleteSpace A] in
/-- Fundamental contraction identity (`\eqref{int}`): for a differentiable `1`-form `α` in
Fock–Schwinger gauge on an open set `U`, `i_{\mathfrak r} F = L_{\mathfrak r} α` on `U`. -/
theorem curryLeft_ymFieldStrength (κ : A) {U : Set E} (hUo : IsOpen U)
    {α : E → E [⋀^Fin 1]→L[ℝ] A} (hαd : DifferentiableOn ℝ α U)
    (hα : IsFockSchwinger α U) {x : E} (hx : x ∈ U) :
    (ymFieldStrength κ α x).curryLeft x = lieDerivForm id α x := by
  rw [isFockSchwinger_iff] at hα
  have hcur : (α x).curryLeft x = 0 := hα x hx
  have hda : DifferentiableAt ℝ α x := hαd.differentiableAt (hUo.mem_nhds hx)
  have hev : (fun y ↦ (α y).curryLeft y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    eventually_of_mem (hUo.mem_nhds hx) fun y hy ↦ hα y hy
  have hdcur : extDeriv (fun y ↦ (α y).curryLeft y) x = 0 := by
    rw [hev.extDeriv_eq, extDeriv_const, Pi.zero_apply]
  have hcomp0 : (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
      (0 : E [⋀^Fin 1]→L[ℝ] A) = 0 := by ext w; simp
  rw [ymFieldStrength_apply, curryLeft_add, curryLeft_smul, _root_.add_apply, _root_.smul_apply,
    curryLeft_compContinuousAlternatingMap,
    curryLeft_algBracketWedge_self_of_curryLeft_eq_zero hcur, hcomp0, smul_zero, add_zero,
    lieDerivForm_eq_curryLeft_extDeriv_add hda differentiableAt_id]
  simp_rw [id_eq]
  rw [hdcur, add_zero]

/-- Radial recovery (`\eqref{RS}`): a `C²` Fock–Schwinger connection on an open star-convex
neighborhood of `0` is recovered from its field strength via `ymRadialConn`. -/
theorem ymRadialConn_ymFieldStrength (κ : A) {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {α : E → E [⋀^Fin 1]→L[ℝ] A} (hα : ContDiffOn ℝ 2 α U)
    (hfs : IsFockSchwinger α U) {x : E} (hx : x ∈ U) :
    ymRadialConn (ymFieldStrength κ α) x = α x := by
  rw [isFockSchwinger_iff] at hfs
  let quad : E → E [⋀^Fin 2]→L[ℝ] A := fun y ↦
    (2 : ℝ)⁻¹ •
      (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
        (algBracketWedge (α y) (α y))
  have hseg : segment ℝ (0 : E) x ⊆ U := hs.segment_subset hx
  have hdα_c : ContinuousOn (extDeriv α) (segment ℝ (0 : E) x) := by
    have hd1 : ContDiffOn ℝ (1 : ℕ∞) (extDeriv α) U :=
      contDiffOn_extDeriv_of_succ hUo
        (by simpa only [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 from by norm_cast] using hα)
    exact hd1.continuousOn.mono hseg
  have hquad_c : ContinuousOn quad (segment ℝ (0 : E) x) := by
    have hq2 : ContDiffOn ℝ 2 quad U :=
      (contDiffOn_compCLM (ContinuousLinearMap.mul ℝ A κ)
        (contDiffOn_algBracketWedge hα hα)).const_smul (2 : ℝ)⁻¹
    exact hq2.continuousOn.mono hseg
  have hpoinc_quad : poincareHomotopy (0 : E) quad x = 0 := by
    rw [poincareHomotopy_apply]
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp
    · have hmem : t • x ∈ U := by
        simpa only [AffineMap.lineMap_apply_module', sub_zero, smul_zero, add_zero] using
          hseg (lineMap_mem_segment ℝ (0 : E) x ht)
      have hcur_tx : (α (t • x)).curryLeft (t • x) = 0 := hfs (t • x) hmem
      have hcur_x : (α (t • x)).curryLeft x = 0 := by
        ext v
        have hsmul : t • (α (t • x)).curryLeft x v = (α (t • x)).curryLeft (t • x) v := by
          simpa only [curryLeft_apply_apply] using ((α (t • x)).vecCons_smul v t x).symm
        rw [hcur_tx, coe_zero, Pi.zero_apply, smul_eq_zero] at hsmul
        exact hsmul.resolve_left htpos.ne'
      simp only [quad, AffineMap.lineMap_apply_module', sub_zero, add_zero,
        curryLeft_smul, _root_.smul_apply, curryLeft_compContinuousAlternatingMap,
        curryLeft_algBracketWedge_self_of_curryLeft_eq_zero hcur_x]
      have hzero : (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
          (0 : E [⋀^Fin 1]→L[ℝ] A) = 0 := by ext w; simp
      rw [hzero, smul_zero, smul_zero]
  have hsum : ymRadialConn (ymFieldStrength κ α) x =
      poincareHomotopy (0 : E) (extDeriv α) x + poincareHomotopy (0 : E) quad x := by
    rw [ymRadialConn_apply, ymFieldStrength_def]
    exact poincareHomotopy_add_apply hdα_c hquad_c
  rw [hsum, hpoinc_quad, add_zero]
  exact poincareHomotopy_extDeriv_eq_self hs hUo hα hfs hx

omit [CompleteSpace A] in
/-- Bianchi identity for `ymFieldStrength κ α` expressed directly in terms of `α`. -/
theorem ymFieldStrength_bianchi_of_conn {κ : A} (hκ : ∀ a : A, κ * a = a * κ)
    {U : Set E} (hUo : IsOpen U) {α : E → E [⋀^Fin 1]→L[ℝ] A}
    (hα : ContDiffOn ℝ 2 α U) {x : E} (hx : x ∈ U) :
    extDeriv (ymFieldStrength κ α) x +
      (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
        (algBracketWedge (α x) (ymFieldStrength κ α x)) = 0 := by
  let Lκ := ContinuousLinearMap.mul ℝ A κ
  have hα2 : ContDiffAt ℝ 2 α x := hα.contDiffAt (hUo.mem_nhds hx)
  have hαd : DifferentiableAt ℝ α x := hα2.differentiableAt (by norm_num)
  have hdαd : DifferentiableAt ℝ (extDeriv α) x := differentiableAt_extDeriv_of_contDiffAt hα2
  have hbr_d : DifferentiableAt ℝ (fun y ↦ algBracketWedge (α y) (α y)) x :=
    differentiableAt_algBracketWedge hαd hαd
  have hquad_d : DifferentiableAt ℝ
      (fun y ↦ (2 : ℝ)⁻¹ • Lκ.compContinuousAlternatingMap (algBracketWedge (α y) (α y))) x :=
    (differentiableAt_compCLM Lκ hbr_d).const_smul (2 : ℝ)⁻¹
  have hdF : extDeriv (ymFieldStrength κ α) x =
      (2 : ℝ)⁻¹ • Lκ.compContinuousAlternatingMap
        (extDeriv (fun y ↦ algBracketWedge (α y) (α y)) x) := by
    have hsm :
        (fun y ↦ (2 : ℝ)⁻¹ • Lκ.compContinuousAlternatingMap (algBracketWedge (α y) (α y))) =
        (2 : ℝ)⁻¹ • fun y ↦ Lκ.compContinuousAlternatingMap (algBracketWedge (α y) (α y)) := rfl
    rw [ymFieldStrength_def, extDeriv_fun_add hdαd hquad_d,
      extDeriv_extDeriv_apply hα2 (by simp [minSmoothness_of_isRCLikeNormedField]), zero_add,
      hsm, extDeriv_smul_field (2 : ℝ)⁻¹, Lκ.extDeriv_compContinuousAlternatingMap hbr_d]
  have hcubic : algBracketWedge (α x)
      (Lκ.compContinuousAlternatingMap (algBracketWedge (α x) (α x))) = 0 := by
    rw [← comp_mul_left_algBracketWedge hκ, algBracketWedge_self_algBracketWedge_self]
    ext w; simp
  have hbrF : Lκ.compContinuousAlternatingMap
      (algBracketWedge (α x) (ymFieldStrength κ α x)) =
      Lκ.compContinuousAlternatingMap (algBracketWedge (α x) (extDeriv α x)) := by
    rw [ymFieldStrength_apply, algBracketWedge_add_right, algBracketWedge_smul_right, hcubic,
      smul_zero, add_zero]
  ext v
  rw [ContinuousAlternatingMap.add_apply, hdF, hbrF, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Function.comp_apply, extDeriv_algBracketWedge_self hαd v]
  simp only [map_smul, smul_smul, Function.comp_def]
  have hfin : (fun i : Fin (1 + (1 + 1)) ↦
      v (Fin.cast (show 1 + (1 + 1) = 1 + 1 + 1 by omega) i)) = v := by ext i; rfl
  have hid : (2 : ℝ)⁻¹ * (-2 : ℝ) = -1 := by norm_num
  rw [hfin, coe_zero, Pi.zero_apply, hid, neg_one_smul, neg_add_cancel]

/-- Forward Bianchi identity (`\eqref{BI}`): the field strength of any `C²` Fock–Schwinger
connection on a star-convex open neighborhood of `0` satisfies `ymBianchiHolds`. -/
theorem ymFieldStrength_bianchi {κ : A} (hκ : ∀ a : A, κ * a = a * κ)
    {U : Set E} (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    {α : E → E [⋀^Fin 1]→L[ℝ] A} (hα : ContDiffOn ℝ 2 α U)
    (hfs : IsFockSchwinger α U) :
    ymBianchiHolds κ U (ymFieldStrength κ α) := by
  rw [ymBianchiHolds_iff]
  intro x hx
  rw [ymRadialConn_ymFieldStrength κ hs hUo hα hfs hx]
  exact ymFieldStrength_bianchi_of_conn hκ hUo hα hx

/-- Bianchi residual identity (`\eqref{LeqF}`): for a `C²` `2`-form `F` on a star-convex open
neighborhood `U` of `0` with `A = ymRadialConn F`,
`L_{\mathfrak r} (F - ymFieldStrength κ A) = i_{\mathfrak r} (dF + κ [A ∧ F])`. -/
theorem lieDerivForm_ymBianchi_residual (κ : A) {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {F : E → E [⋀^Fin 2]→L[ℝ] A}
    (hF : ContDiffOn ℝ (2 : ℕ∞) F U) {x : E} (hx : x ∈ U) :
    lieDerivForm id (F - ymFieldStrength κ (ymRadialConn F)) x =
      (extDeriv F x +
        (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
          (algBracketWedge (ymRadialConn F x) (F x))).curryLeft x := by
  let Aconn := ymRadialConn F
  let Lκ := ContinuousLinearMap.mul ℝ A κ
  have hA2 : ContDiffOn ℝ (2 : ℕ∞) Aconn U := hs.contDiffOn_poincareHomotopy hUo hF
  have hA_at : ContDiffAt ℝ 2 Aconn x := by
    simpa using hA2.contDiffAt (hUo.mem_nhds hx)
  have hF_at : ContDiffAt ℝ 2 F x := by
    simpa using hF.contDiffAt (hUo.mem_nhds hx)
  have hA_diff : DifferentiableAt ℝ Aconn x := hA_at.differentiableAt (by norm_num)
  have hF_diff : DifferentiableAt ℝ F x := hF_at.differentiableAt (by norm_num)
  have hdA_diff : DifferentiableAt ℝ (extDeriv Aconn) x :=
    differentiableAt_extDeriv_of_contDiffAt hA_at
  have hbr_diff : DifferentiableAt ℝ (fun y ↦ algBracketWedge (Aconn y) (Aconn y)) x :=
    differentiableAt_algBracketWedge hA_diff hA_diff
  have hquad_diff : DifferentiableAt ℝ
      (fun y ↦ (2 : ℝ)⁻¹ • Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn y) (Aconn y)))
      x :=
    (differentiableAt_compCLM Lκ hbr_diff).const_smul (2 : ℝ)⁻¹
  have hym_diff : DifferentiableAt ℝ (ymFieldStrength κ Aconn) x := hdA_diff.add hquad_diff
  have hsub : F - ymFieldStrength κ Aconn = F + (-1 : ℝ) • ymFieldStrength κ Aconn := by
    ext y v
    simp [sub_eq_add_neg]
  have hlie_sub : lieDerivForm id (F - ymFieldStrength κ Aconn) x =
      lieDerivForm id F x - lieDerivForm id (ymFieldStrength κ Aconn) x := by
    rw [hsub, lieDerivForm_add hF_diff (hym_diff.const_smul (-1 : ℝ)), lieDerivForm_smul,
      Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
  have hlie_F : lieDerivForm id F x =
      (extDeriv F x).curryLeft x + extDeriv (fun y ↦ (F y).curryLeft y) x :=
    lieDerivForm_eq_curryLeft_extDeriv_add hF_diff differentiableAt_id
  have hlie_A : ∀ y ∈ U, lieDerivForm id Aconn y = (F y).curryLeft y := fun y hy ↦
    lieDerivForm_id_poincareHomotopy hs hUo (hF.of_le (by norm_num)) hy
  have hlie_dA : lieDerivForm id (extDeriv Aconn) x =
      extDeriv (fun y ↦ (F y).curryLeft y) x := by
    rw [lieDerivForm_extDeriv hA_at contDiffAt_id]
    have hev : lieDerivForm id Aconn =ᶠ[𝓝 x] fun y ↦ (F y).curryLeft y :=
      eventually_of_mem (hUo.mem_nhds hx) hlie_A
    exact hev.extDeriv_eq
  have hlie_quad : lieDerivForm id
      (fun y ↦ (2 : ℝ)⁻¹ • Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn y) (Aconn y)))
      x = Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn x) ((F x).curryLeft x)) := by
    have hsm : (fun y ↦ (2 : ℝ)⁻¹ • Lκ.compContinuousAlternatingMap
        (algBracketWedge (Aconn y) (Aconn y))) =
        (2 : ℝ)⁻¹ • (fun y ↦ Lκ.compContinuousAlternatingMap
          (algBracketWedge (Aconn y) (Aconn y))) := rfl
    rw [hsm, lieDerivForm_smul, Pi.smul_apply,
      lieDerivForm_compContinuousAlternatingMap Lκ hbr_diff,
      lieDerivForm_algBracketWedge hA_diff hA_diff, hlie_A x hx]
    have hsymm : algBracketWedge ((F x).curryLeft x) (Aconn x) =
        algBracketWedge (Aconn x) ((F x).curryLeft x) := by
      ext w
      rw [algBracketWedge_skew]
      simp
    have h2 : algBracketWedge (Aconn x) ((F x).curryLeft x) +
        algBracketWedge (Aconn x) ((F x).curryLeft x) =
        (2 : ℝ) • algBracketWedge (Aconn x) ((F x).curryLeft x) := by
      rw [← one_smul ℝ (algBracketWedge (Aconn x) ((F x).curryLeft x)), ← add_smul]
      norm_num
    have hsmul2 : Lκ.compContinuousAlternatingMap
        ((2 : ℝ) • algBracketWedge (Aconn x) ((F x).curryLeft x)) =
        (2 : ℝ) • Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn x) ((F x).curryLeft x)) :=
      by ext w; simp
    rw [hsymm, h2, hsmul2, smul_smul]
    norm_num
  have hlie_ym : lieDerivForm id (ymFieldStrength κ Aconn) x =
      extDeriv (fun y ↦ (F y).curryLeft y) x +
        Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn x) ((F x).curryLeft x)) := by
    have hfun : ymFieldStrength κ Aconn = extDeriv Aconn +
        fun y ↦ (2 : ℝ)⁻¹ • Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn y) (Aconn y)) :=
      rfl
    rw [hfun, lieDerivForm_add hdA_diff hquad_diff, hlie_dA, hlie_quad]
  have hcur_br : (Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn x) (F x))).curryLeft x =
      -Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn x) ((F x).curryLeft x)) := by
    have hcurA : (Aconn x).curryLeft x = 0 := by
      change (ymRadialConn F x).curryLeft x = 0
      rw [ymRadialConn_apply]
      exact curryLeft_poincareHomotopy_zero F x
    rw [curryLeft_compContinuousAlternatingMap,
      curryLeft_algBracketWedge_of_curryLeft_eq_zero (F x) hcurA]
    ext w
    simp
  rw [hlie_sub, hlie_F, hlie_ym, curryLeft_add, _root_.add_apply]
  change (extDeriv F x).curryLeft x + extDeriv (fun y ↦ (F y).curryLeft y) x -
      (extDeriv (fun y ↦ (F y).curryLeft y) x +
        Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn x) ((F x).curryLeft x))) =
    (extDeriv F x).curryLeft x +
      (Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn x) (F x))).curryLeft x
  rw [hcur_br]
  abel

/-- Backward recovery: any `C²` `2`-form `F` on a star-convex open neighborhood `U` of `0`
satisfying the Bianchi identity `ymBianchiHolds κ U F` equals `ymFieldStrength κ (ymRadialConn F)`
on `U`. -/
theorem ymFieldStrength_ymRadialConn (κ : A) {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {F : E → E [⋀^Fin 2]→L[ℝ] A} (hF : ContDiffOn ℝ (2 : ℕ∞) F U)
    (hB : ymBianchiHolds κ U F) {x : E} (hx : x ∈ U) :
    ymFieldStrength κ (ymRadialConn F) x = F x := by
  rw [ymBianchiHolds_iff] at hB
  let Aconn := ymRadialConn F
  let Lκ := ContinuousLinearMap.mul ℝ A κ
  have hA2 : ContDiffOn ℝ (2 : ℕ∞) Aconn U := hs.contDiffOn_poincareHomotopy hUo hF
  have h12 : ((1 : ℕ∞) : WithTop ℕ∞) + 1 = (2 : ℕ∞) := by norm_cast
  have hdA1 : ContDiffOn ℝ (1 : ℕ∞) (extDeriv Aconn) U :=
    contDiffOn_extDeriv_of_succ hUo (by simpa only [h12] using hA2)
  have hquad2 : ContDiffOn ℝ (2 : ℕ∞)
      (fun y ↦ (2 : ℝ)⁻¹ • Lκ.compContinuousAlternatingMap (algBracketWedge (Aconn y) (Aconn y)))
      U :=
    (contDiffOn_compCLM Lκ (contDiffOn_algBracketWedge hA2 hA2)).const_smul (2 : ℝ)⁻¹
  have hym_diff : DifferentiableOn ℝ (ymFieldStrength κ Aconn) U :=
    (hdA1.differentiableOn one_ne_zero).add (hquad2.differentiableOn (by norm_num))
  have hF_diff : DifferentiableOn ℝ F U := hF.differentiableOn (by norm_num)
  have hres_diff : DifferentiableOn ℝ (F - ymFieldStrength κ Aconn) U := hF_diff.sub hym_diff
  have hzero : ∀ y ∈ U, lieDerivForm id (F - ymFieldStrength κ Aconn) y = 0 := fun y hy ↦ by
    rw [lieDerivForm_ymBianchi_residual κ hs hUo hF hy, hB y hy, curryLeft_zero]
    rfl
  exact (sub_eq_zero.mp (eq_zero_of_lieDerivForm_id_eq_zero hs hUo hres_diff hzero hx)).symm

/-- Forward mapping condition for the Durand–Mendel bijection on any star-convex open `U ∋ 0`. -/
theorem ymFieldStrength_mapsTo {κ : A} (hκ : ∀ a : A, κ * a = a * κ)
    {U : Set E} (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    {α : E → E [⋀^Fin 1]→L[ℝ] A} (hα : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α U)
    (hfs : IsFockSchwinger α U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ymFieldStrength κ α) U ∧
      ymBianchiHolds κ U (ymFieldStrength κ α) :=
  ⟨contDiffOn_ymFieldStrength κ hUo hα,
    ymFieldStrength_bianchi hκ hs hUo (hα.of_le (by norm_num)) hfs⟩

omit [CompleteSpace A] in
private lemma eqOn_ymFieldStrength_of_eqOn (κ : A) {U : Set E} (hUo : IsOpen U)
    {α₁ α₂ : E → E [⋀^Fin 1]→L[ℝ] A} (h : EqOn α₁ α₂ U) :
    EqOn (ymFieldStrength κ α₁) (ymFieldStrength κ α₂) U := fun x hx ↦ by
  have hev : α₁ =ᶠ[𝓝 x] α₂ := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, h⟩
  rw [ymFieldStrength_apply, ymFieldStrength_apply, hev.extDeriv_eq, h hx]

omit [CompleteSpace A] in
private lemma eqOn_ymRadialConn_of_eqOn {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    {F₁ F₂ : E → E [⋀^Fin 2]→L[ℝ] A} (h : EqOn F₁ F₂ U) :
    EqOn (ymRadialConn F₁) (ymRadialConn F₂) U := fun _ hx ↦
  poincareHomotopy_congr (h.mono (hs.segment_subset hx))

omit [CompleteSpace A] in
private lemma isFockSchwinger_congr {U : Set E} {α₁ α₂ : E → E [⋀^Fin 1]→L[ℝ] A}
    (h : EqOn α₁ α₂ U) : IsFockSchwinger α₁ U ↔ IsFockSchwinger α₂ U := by
  simp only [isFockSchwinger_iff]
  exact ⟨fun h1 x hx ↦ by rw [← h hx]; exact h1 x hx, fun h2 x hx ↦ by rw [h hx]; exact h2 x hx⟩

omit [CompleteSpace A] in
private lemma ymBianchiHolds_congr (κ : A) {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {F₁ F₂ : E → E [⋀^Fin 2]→L[ℝ] A} (h : EqOn F₁ F₂ U) :
    ymBianchiHolds κ U F₁ ↔ ymBianchiHolds κ U F₂ := by
  simp only [ymBianchiHolds_iff]
  have hkey : ∀ {G₁ G₂ : E → E [⋀^Fin 2]→L[ℝ] A}, EqOn G₁ G₂ U →
      (∀ x ∈ U, extDeriv G₁ x + (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
        (algBracketWedge (ymRadialConn G₁ x) (G₁ x)) = 0) →
      (∀ x ∈ U, extDeriv G₂ x + (ContinuousLinearMap.mul ℝ A κ).compContinuousAlternatingMap
        (algBracketWedge (ymRadialConn G₂ x) (G₂ x)) = 0) := fun {G₁ G₂} hG hB x hx ↦ by
    have hev : G₁ =ᶠ[𝓝 x] G₂ := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hx, hG⟩
    rw [← hev.extDeriv_eq, ← eqOn_ymRadialConn_of_eqOn hs hG hx, ← hG hx]
    exact hB x hx
  exact ⟨hkey h, hkey h.symm⟩

/-- Durand–Mendel bijection (`main.tex:333`) on an arbitrary star-convex open neighborhood
`U ∋ 0`, between `C^∞` Fock–Schwinger `1`-forms on `U` and `C^∞` Bianchi `2`-forms on `U`. -/
def durandMendelEquiv (κ : A) (hκ : ∀ a : A, κ * a = a * κ)
    {U : Set E} (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U) :
    { α : U → E [⋀^Fin 1]→L[ℝ] A //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val α 0) U ∧
          IsFockSchwinger (Function.extend Subtype.val α 0) U } ≃
      { F : U → E [⋀^Fin 2]→L[ℝ] A //
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val F 0) U ∧
            ymBianchiHolds κ U (Function.extend Subtype.val F 0) } where
  toFun α :=
    ⟨fun x : U ↦ ymFieldStrength κ (Function.extend Subtype.val α.1 0) x.1, by
      have heq : EqOn (Function.extend Subtype.val
          (fun x : U ↦ ymFieldStrength κ (Function.extend Subtype.val α.1 0) x.1) 0)
          (ymFieldStrength κ (Function.extend Subtype.val α.1 0)) U := by
        intro x hx
        exact Subtype.val_injective.extend_apply _ (0 : E → E [⋀^Fin 2]→L[ℝ] A) ⟨x, hx⟩
      have hmap := ymFieldStrength_mapsTo hκ hs hUo α.2.1 α.2.2
      exact ⟨hmap.1.congr heq, (ymBianchiHolds_congr κ hs hUo heq).mpr hmap.2⟩⟩
  invFun F :=
    ⟨fun x : U ↦ ymRadialConn (Function.extend Subtype.val F.1 0) x.1, by
      have heq : EqOn (Function.extend Subtype.val
          (fun x : U ↦ ymRadialConn (Function.extend Subtype.val F.1 0) x.1) 0)
          (ymRadialConn (Function.extend Subtype.val F.1 0)) U := by
        intro x hx
        exact Subtype.val_injective.extend_apply _ (0 : E → E [⋀^Fin 1]→L[ℝ] A) ⟨x, hx⟩
      have hmap := ymRadialConn_mapsTo κ hs hUo F.2.1
      exact ⟨hmap.1.congr heq, (isFockSchwinger_congr heq).mpr hmap.2⟩⟩
  left_inv α := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq : EqOn (Function.extend Subtype.val
        (fun y : U ↦ ymFieldStrength κ (Function.extend Subtype.val α.1 0) y.1) 0)
        (ymFieldStrength κ (Function.extend Subtype.val α.1 0)) U := by
      intro y hy
      exact Subtype.val_injective.extend_apply _ (0 : E → E [⋀^Fin 2]→L[ℝ] A) ⟨y, hy⟩
    rw [eqOn_ymRadialConn_of_eqOn hs heq x.2,
      ymRadialConn_ymFieldStrength κ hs hUo (α.2.1.of_le (by norm_num)) α.2.2 x.2,
      Subtype.val_injective.extend_apply α.1 (0 : E → E [⋀^Fin 1]→L[ℝ] A) x]
  right_inv F := Subtype.ext <| funext fun x ↦ by
    dsimp only
    have heq : EqOn (Function.extend Subtype.val
        (fun y : U ↦ ymRadialConn (Function.extend Subtype.val F.1 0) y.1) 0)
        (ymRadialConn (Function.extend Subtype.val F.1 0)) U := by
      intro y hy
      exact Subtype.val_injective.extend_apply _ (0 : E → E [⋀^Fin 1]→L[ℝ] A) ⟨y, hy⟩
    rw [eqOn_ymFieldStrength_of_eqOn κ hUo heq x.2,
      ymFieldStrength_ymRadialConn κ hs hUo (F.2.1.of_le (by norm_num)) F.2.2 x.2,
      Subtype.val_injective.extend_apply F.1 (0 : E → E [⋀^Fin 2]→L[ℝ] A) x]

private theorem durandMendelEquiv_apply_aux (κ : A) (hκ : ∀ a : A, κ * a = a * κ)
    {U : Set E} (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    (α : { α : U → E [⋀^Fin 1]→L[ℝ] A //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val α 0) U ∧
        IsFockSchwinger (Function.extend Subtype.val α 0) U }) (x : U) :
    (durandMendelEquiv κ hκ hs hUo α).1 x =
      ymFieldStrength κ (Function.extend Subtype.val α.1 0) x.1 :=
  rfl

/-- Pointwise forward evaluation of `durandMendelEquiv`. -/
@[simp]
theorem durandMendelEquiv_apply (κ : A) (hκ : ∀ a : A, κ * a = a * κ)
    {U : Set E} (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    (α : { α : U → E [⋀^Fin 1]→L[ℝ] A //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val α 0) U ∧
        IsFockSchwinger (Function.extend Subtype.val α 0) U }) (x : U) :
    (durandMendelEquiv κ hκ hs hUo α).1 x =
      ymFieldStrength κ (Function.extend Subtype.val α.1 0) x.1 :=
  durandMendelEquiv_apply_aux κ hκ hs hUo α x

private theorem durandMendelEquiv_symm_apply_aux (κ : A) (hκ : ∀ a : A, κ * a = a * κ)
    {U : Set E} (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    (F : { F : U → E [⋀^Fin 2]→L[ℝ] A //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val F 0) U ∧
        ymBianchiHolds κ U (Function.extend Subtype.val F 0) }) (x : U) :
    ((durandMendelEquiv κ hκ hs hUo).symm F).1 x =
      ymRadialConn (Function.extend Subtype.val F.1 0) x.1 :=
  rfl

/-- Pointwise inverse evaluation of `durandMendelEquiv`. -/
@[simp]
theorem durandMendelEquiv_symm_apply (κ : A) (hκ : ∀ a : A, κ * a = a * κ)
    {U : Set E} (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    (F : { F : U → E [⋀^Fin 2]→L[ℝ] A //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val F 0) U ∧
        ymBianchiHolds κ U (Function.extend Subtype.val F 0) }) (x : U) :
    ((durandMendelEquiv κ hκ hs hUo).symm F).1 x =
      ymRadialConn (Function.extend Subtype.val F.1 0) x.1 :=
  durandMendelEquiv_symm_apply_aux κ hκ hs hUo F x

/-- Global Durand–Mendel bijection on all of `E` (`U = Set.univ`), requiring no extension map. -/
def durandMendelGlobalEquiv (κ : A) (hκ : ∀ a : A, κ * a = a * κ) :
    { α : E → E [⋀^Fin 1]→L[ℝ] A //
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α ∧ IsFockSchwinger α Set.univ } ≃
      { F : E → E [⋀^Fin 2]→L[ℝ] A //
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ ymBianchiHolds κ Set.univ F } where
  toFun α :=
    ⟨ymFieldStrength κ α.1,
      have hmap := ymFieldStrength_mapsTo hκ (convex_univ.starConvex (mem_univ (0 : E)))
        isOpen_univ α.2.1.contDiffOn α.2.2
      ⟨contDiffOn_univ.mp hmap.1, hmap.2⟩⟩
  invFun F :=
    ⟨ymRadialConn F.1,
      have hmap := ymRadialConn_mapsTo κ (convex_univ.starConvex (mem_univ (0 : E)))
        isOpen_univ F.2.1.contDiffOn
      ⟨contDiffOn_univ.mp hmap.1, hmap.2⟩⟩
  left_inv α := Subtype.ext <| funext fun x ↦
    ymRadialConn_ymFieldStrength κ (convex_univ.starConvex (mem_univ (0 : E))) isOpen_univ
      (α.2.1.contDiffOn.of_le (by norm_num)) α.2.2 (mem_univ x)
  right_inv F := Subtype.ext <| funext fun x ↦
    ymFieldStrength_ymRadialConn κ (convex_univ.starConvex (mem_univ (0 : E))) isOpen_univ
      (F.2.1.contDiffOn.of_le (by norm_num)) F.2.2 (mem_univ x)

private theorem durandMendelGlobalEquiv_apply_aux (κ : A) (hκ : ∀ a : A, κ * a = a * κ)
    (α : { α : E → E [⋀^Fin 1]→L[ℝ] A //
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α ∧ IsFockSchwinger α Set.univ }) :
    (durandMendelGlobalEquiv κ hκ α).1 = ymFieldStrength κ α.1 :=
  rfl

/-- Forward evaluation of `durandMendelGlobalEquiv`. -/
@[simp]
theorem durandMendelGlobalEquiv_apply (κ : A) (hκ : ∀ a : A, κ * a = a * κ)
    (α : { α : E → E [⋀^Fin 1]→L[ℝ] A //
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α ∧ IsFockSchwinger α Set.univ }) :
    (durandMendelGlobalEquiv κ hκ α).1 = ymFieldStrength κ α.1 :=
  durandMendelGlobalEquiv_apply_aux κ hκ α

private theorem durandMendelGlobalEquiv_symm_apply_aux (κ : A) (hκ : ∀ a : A, κ * a = a * κ)
    (F : { F : E → E [⋀^Fin 2]→L[ℝ] A //
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ ymBianchiHolds κ Set.univ F }) :
    ((durandMendelGlobalEquiv κ hκ).symm F).1 = ymRadialConn F.1 :=
  rfl

/-- Inverse evaluation of `durandMendelGlobalEquiv`. -/
@[simp]
theorem durandMendelGlobalEquiv_symm_apply (κ : A) (hκ : ∀ a : A, κ * a = a * κ)
    (F : { F : E → E [⋀^Fin 2]→L[ℝ] A //
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ ymBianchiHolds κ Set.univ F }) :
    ((durandMendelGlobalEquiv κ hκ).symm F).1 = ymRadialConn F.1 :=
  durandMendelGlobalEquiv_symm_apply_aux κ hκ F

end Theorems

end DurandMendelGeneral

section ComplexYangMills

section ComplexAlgebra

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing B] [NormedAlgebra ℝ B] [Algebra ℂ B]
  [ContinuousConstSMul ℂ B] [IsScalarTower ℝ ℂ B] [SMulCommClass ℝ ℂ B]

omit [NormedAlgebra ℝ B] [ContinuousConstSMul ℂ B] [IsScalarTower ℝ ℂ B] [SMulCommClass ℝ ℂ B] in
private lemma mul_comm_coupling_smul_one (g : ℝ) (a : B) :
    ((Complex.I * (g : ℂ)) • (1 : B)) * a = a * ((Complex.I * (g : ℂ)) • (1 : B)) := by
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Complex Yang–Mills field strength (`\eqref{FS}`):
`ymFieldStrength ((i g) • 1) A x = dA x + ((i g) / 2) • [A x ∧ A x]`. -/
theorem ymFieldStrength_complex (g : ℝ) (α : E → E [⋀^Fin 1]→L[ℝ] B) (x : E) :
    ymFieldStrength ((Complex.I * (g : ℂ)) • (1 : B)) α x =
      extDeriv α x + ((Complex.I * (g : ℂ)) / 2) • algBracketWedge (α x) (α x) := by
  have hmul :
      (ContinuousLinearMap.mul ℝ B ((Complex.I * (g : ℂ)) • (1 : B))).compContinuousAlternatingMap
        (algBracketWedge (α x) (α x)) =
      (Complex.I * (g : ℂ)) • algBracketWedge (α x) (α x) := by
    ext v
    simp
  have hdiv : (2 : ℝ)⁻¹ • ((Complex.I * (g : ℂ)) • algBracketWedge (α x) (α x)) =
      ((Complex.I * (g : ℂ)) / 2) • algBracketWedge (α x) (α x) := by
    ext v
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, ← smul_assoc]
    congr 1
    rw [Algebra.smul_def, Complex.coe_algebraMap]
    push_cast
    ring
  rw [ymFieldStrength_apply, hmul, hdiv]

omit [IsScalarTower ℝ ℂ B] in
/-- Complex Yang–Mills Bianchi identity (`\eqref{BI}`):
`ymBianchiHolds ((i g) • 1) U F ↔ ∀ x ∈ U, dF x + (i g) • [A x ∧ F x] = 0`. -/
theorem ymBianchiHolds_complex (g : ℝ) (U : Set E) (F : E → E [⋀^Fin 2]→L[ℝ] B) :
    ymBianchiHolds ((Complex.I * (g : ℂ)) • (1 : B)) U F ↔
      ∀ x ∈ U,
        extDeriv F x + (Complex.I * (g : ℂ)) • algBracketWedge (ymRadialConn F x) (F x) = 0 := by
  have hmul : ∀ x : E,
      (ContinuousLinearMap.mul ℝ B ((Complex.I * (g : ℂ)) • (1 : B))).compContinuousAlternatingMap
        (algBracketWedge (ymRadialConn F x) (F x)) =
      (Complex.I * (g : ℂ)) • algBracketWedge (ymRadialConn F x) (F x) := fun x ↦ by
    ext v
    simp
  simp only [ymBianchiHolds_iff, hmul]

/-- Complex endomorphism specialization of the Durand–Mendel bijection on
`EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)`. -/
def durandMendelEuclidEndoEquiv (n : ℕ) (g : ℝ) {U : Set E}
    (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U) :
    { α : U → E [⋀^Fin 1]→L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) //
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val α 0) U ∧
          IsFockSchwinger (Function.extend Subtype.val α 0) U } ≃
      { F : U → E [⋀^Fin 2]→L[ℝ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) //
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val F 0) U ∧
            ymBianchiHolds ((Complex.I * (g : ℂ)) •
              (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
              U (Function.extend Subtype.val F 0) } :=
  durandMendelEquiv ((Complex.I * (g : ℂ)) • 1) (mul_comm_coupling_smul_one g) hs hUo

private theorem durandMendelEuclidEndoEquiv_apply_aux (n : ℕ) (g : ℝ) {U : Set E}
    (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    (α : { α : U → E [⋀^Fin 1]→L[ℝ]
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val α 0) U ∧
        IsFockSchwinger (Function.extend Subtype.val α 0) U }) (x : U) :
    (durandMendelEuclidEndoEquiv n g hs hUo α).1 x =
      ymFieldStrength ((Complex.I * (g : ℂ)) • 1)
        (Function.extend Subtype.val α.1 0) x.1 :=
  rfl

/-- Forward evaluation of `durandMendelEuclidEndoEquiv`. -/
@[simp]
theorem durandMendelEuclidEndoEquiv_apply (n : ℕ) (g : ℝ) {U : Set E}
    (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    (α : { α : U → E [⋀^Fin 1]→L[ℝ]
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val α 0) U ∧
        IsFockSchwinger (Function.extend Subtype.val α 0) U }) (x : U) :
    (durandMendelEuclidEndoEquiv n g hs hUo α).1 x =
      ymFieldStrength ((Complex.I * (g : ℂ)) • 1)
        (Function.extend Subtype.val α.1 0) x.1 :=
  durandMendelEuclidEndoEquiv_apply_aux n g hs hUo α x

private theorem durandMendelEuclidEndoEquiv_symm_apply_aux (n : ℕ) (g : ℝ) {U : Set E}
    (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    (F : { F : U → E [⋀^Fin 2]→L[ℝ]
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val F 0) U ∧
        ymBianchiHolds ((Complex.I * (g : ℂ)) •
          (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
          U (Function.extend Subtype.val F 0) }) (x : U) :
    ((durandMendelEuclidEndoEquiv n g hs hUo).symm F).1 x =
      ymRadialConn (Function.extend Subtype.val F.1 0) x.1 :=
  rfl

/-- Inverse evaluation of `durandMendelEuclidEndoEquiv`. -/
@[simp]
theorem durandMendelEuclidEndoEquiv_symm_apply (n : ℕ) (g : ℝ) {U : Set E}
    (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    (F : { F : U → E [⋀^Fin 2]→L[ℝ]
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) //
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.extend Subtype.val F 0) U ∧
        ymBianchiHolds ((Complex.I * (g : ℂ)) •
          (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
          U (Function.extend Subtype.val F 0) }) (x : U) :
    ((durandMendelEuclidEndoEquiv n g hs hUo).symm F).1 x =
      ymRadialConn (Function.extend Subtype.val F.1 0) x.1 :=
  durandMendelEuclidEndoEquiv_symm_apply_aux n g hs hUo F x

end ComplexAlgebra

section ComponentFormula

/-- Component radial reconstruction formula (`\eqref{RS}`, `main.tex:305`) in any finite basis
`b` of `E`: `A_μ(x) = ∫_0^1 t ∑_ν x^ν F_{νμ}(t x) dt`. -/
theorem ymRadialConn_apply_basis {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [Fintype ι]
    (b : Module.Basis ι ℝ E) {F : E → E [⋀^Fin 2]→L[ℝ] B} {x : E}
    (hF : ContinuousOn F (segment ℝ (0 : E) x)) (μ : ι) :
    (poincareHomotopy (0 : E) F x) ![b μ] =
      ∫ t in (0 : ℝ)..1, t • ∑ ν : ι, b.repr x ν • F (t • x) ![b ν, b μ] := by
  let ev : (E [⋀^Fin 1]→L[ℝ] B) →L[ℝ] B :=
    { toFun := fun ω ↦ ω ![b μ]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const ![b μ] }
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ t ^ 1 • (F (AffineMap.lineMap (0 : E) x t)).curryLeft (x - 0))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hlin : ∀ t : ℝ, AffineMap.lineMap (0 : E) x t = t • x := fun t ↦ by
      simp [AffineMap.lineMap_apply_module']
    have hcontF : ContinuousOn (fun t : ℝ ↦ F (AffineMap.lineMap (0 : E) x t)) (Icc 0 1) := by
      simp only [hlin]
      refine hF.comp (continuous_id.smul continuous_const).continuousOn fun t ht ↦ ?_
      simpa only [AffineMap.lineMap_apply_module', sub_zero, smul_zero, add_zero] using
        lineMap_mem_segment ℝ (0 : E) x ht
    have hcur : ContinuousOn
        (fun t : ℝ ↦ (F (AffineMap.lineMap (0 : E) x t)).curryLeft (x - 0)) (Icc 0 1) :=
      (((curryLeftLI (𝕜 := ℝ) (E := E) (F := B) (n := 1)).toContinuousLinearMap.flip
        (x - 0)).continuous.comp_continuousOn hcontF)
    exact (continuous_pow 1).continuousOn.smul hcur
  rw [poincareHomotopy_apply]
  change ev (∫ t in (0 : ℝ)..1,
      t ^ 1 • (F (AffineMap.lineMap (0 : E) x t)).curryLeft (x - 0)) = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm ev hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [ev, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, pow_one,
    AffineMap.lineMap_apply_module', sub_zero, add_zero, ContinuousAlternatingMap.smul_apply,
    curryLeft_apply_apply]
  have hvec : Matrix.vecCons x ![b μ] = ![x, b μ] := by ext i; fin_cases i <;> rfl
  rw [hvec]
  have hcons (u : E) : ![u, b μ] = Matrix.vecCons u ![b μ] := by ext i; fin_cases i <;> rfl
  let L : E →ₗ[ℝ] B :=
    { toFun := fun u ↦ F (t • x) ![u, b μ]
      map_add' := fun u₁ u₂ ↦ by rw [hcons (u₁ + u₂), hcons u₁, hcons u₂, vecCons_add]
      map_smul' := fun c u ↦ by rw [hcons (c • u), hcons u, vecCons_smul, RingHom.id_apply] }
  have hsum : L x = ∑ ν : ι, b.repr x ν • L (b ν) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [_root_.map_sum]
    simp
  simpa [L] using congrArg (t • ·) hsum

/-- Component radial reconstruction formula (`\eqref{RS}`, `main.tex:305`) in
`EuclideanSpace ℝ (Fin d)` with `EuclideanSpace.basisFun`. -/
theorem ymRadialConn_apply_basisFun {d : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {F : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] A}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn F (segment ℝ (0 : EuclideanSpace ℝ (Fin d)) x)) (μ : Fin d) :
    (ymRadialConn F x) ![EuclideanSpace.basisFun (Fin d) ℝ μ] =
      ∫ t in (0 : ℝ)..1, t • ∑ ν : Fin d,
        x ν • F (t • x)
          ![EuclideanSpace.basisFun (Fin d) ℝ ν, EuclideanSpace.basisFun (Fin d) ℝ μ] := by
  rw [ymRadialConn_apply]
  simpa using ymRadialConn_apply_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis hF μ

end ComponentFormula

end ComplexYangMills

end Papers.arxiv_2309_09391
