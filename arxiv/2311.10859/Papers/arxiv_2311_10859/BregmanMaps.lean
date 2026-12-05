module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisca Vasconcelos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Panayotis Mertikopoulos, Georgios Piliouras, Michael I. Jordan, "A
   Quadratic Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games", arXiv:2311.10859
   (v1), https://arxiv.org/abs/2311.10859, DOI: https://doi.org/10.22331/q-2025-05-06-1737.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Quantum.Pinsker
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2311_10859.ConvexDuality
public import TauCeti.Analysis.Matrix.Entropy

/-!
# Bregman Divergences, Mirror & Proximal Maps, and Concrete Regularizers

This module formalizes Section 2.4 and Appendix B of Vasconcelos–Vlatakis-Gkaragkounis–
Mertikopoulos–Piliouras–Jordan (*A Quadratic Speedup in Finding Nash Equilibria of Quantum
Zero-Sum Games*, `arXiv:2311.10859v1`):

- Bregman divergence `bregDiv`, three-point identity (`eq:3point`), abstract strongly convex
  regularizer carrier `BregmanRegularizer`, mirror maps (`prop:mirproj`), proximal maps
  (`prop:proximalproj`, `prop:mirstep`, `prop:proximalprojapplied`), and first-order optimality;
- Concrete instantiations for the squared Frobenius norm regularizer (`thm:breg_frob`, orthogonal
  projection `orthProj`) and the negative von Neumann entropy regularizer (`thm:breg_vn`, logit
  map `logitMap`, 1-strong convexity via quantum Pinsker's inequality).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_10859

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### Section 1: Bregman Divergence, Regularizers, Mirror Maps, and Proximal Maps -/

section BregmanBasic

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]

/-- The Bregman divergence `D_h(X ‖ Y) = h(X) - h(Y) - ⟨∇h(Y), X - Y⟩` on the joint matrix space
(`eqn:breg_div`, `prelims.tex:316`). -/
noncomputable def bregDiv
    (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (gradH : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
    (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  h X - h Y - jointInner (gradH Y) (X - Y)

theorem bregDiv_def (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (gradH : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
    (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    bregDiv h gradH X Y = h X - h Y - jointInner (gradH Y) (X - Y) := by rfl

@[simp]
theorem bregDiv_self (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (gradH : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
    (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : bregDiv h gradH X X = 0 := by
  simp [bregDiv_def]

/-- **Three-point identity (`eq:3point`, `prelims.tex:332`)**:
`⟨∇h(X) - ∇h(Y), Z - X⟩ = D_h(Z ‖ Y) - D_h(X ‖ Y) - D_h(Z ‖ X)`. -/
theorem bregDiv_three_point (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (gradH : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
    (X Y Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner (gradH X - gradH Y) (Z - X) =
      bregDiv h gradH Z Y - bregDiv h gradH X Y - bregDiv h gradH Z X := by
  rw [bregDiv_def, bregDiv_def, bregDiv_def, jointInner_sub_left]
  have hlin : jointInner (gradH Y) (Z - X) =
      jointInner (gradH Y) (Z - Y) - jointInner (gradH Y) (X - Y) := by
    rw [show Z - X = (Z - Y) - (X - Y) by abel, jointInner_sub_right]
  linarith

end BregmanBasic

/-- A strongly convex Bregman regularizer on `jointSpectraplex ιA ιB` equipped with its gradient
domain `domGrad`, gradient `gradH`, primal/dual norms, and strong convexity modulus `μ > 0`. -/
structure BregmanRegularizer (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] where
  /-- Domain of subdifferentiability `dom ∂h ⊆ C`. -/
  domGrad : Set (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
  /-- `domGrad` is contained in `jointSpectraplex ιA ιB`. -/
  domGrad_subset : domGrad ⊆ jointSpectraplex ιA ιB
  /-- Distance-generating function `h`. -/
  h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ
  /-- Gradient `∇h` on `domGrad`. -/
  gradH : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ
  /-- The gradient `∇h(Y)` is componentwise Hermitian on `domGrad`. -/
  gradH_herm : ∀ Y ∈ domGrad, IsJointHermitian (gradH Y)
  /-- Primal norm `‖·‖`. -/
  primalNorm : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ
  /-- Dual norm `‖·‖_*`. -/
  dualNorm : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ
  /-- Nonnegativity of `primalNorm`. -/
  primalNorm_nonneg : ∀ X, 0 ≤ primalNorm X
  /-- Nonnegativity of `dualNorm`. -/
  dualNorm_nonneg : ∀ X, 0 ≤ dualNorm X
  /-- Triangle inequality for `primalNorm`. -/
  primalNorm_add_le : ∀ X Y, primalNorm (X + Y) ≤ primalNorm X + primalNorm Y
  /-- Symmetry of `primalNorm`. -/
  primalNorm_neg : ∀ X, primalNorm (-X) = primalNorm X
  /-- Definiteness of `primalNorm`. -/
  primalNorm_eq_zero : ∀ X, primalNorm X = 0 → X = 0
  /-- Hölder pairing bound between `dualNorm` and `primalNorm` on Hermitian pairs. -/
  holder : ∀ X Y, IsJointHermitian X → IsJointHermitian Y →
    jointInner X Y ≤ dualNorm Y * primalNorm X
  /-- Strong convexity modulus `μ`. -/
  μ : ℝ
  /-- Positivity of `μ`. -/
  hμ : 0 < μ
  /-- `μ`-strong convexity in Bregman divergence form (`def:strong_convex`). -/
  strongConvex : ∀ X ∈ jointSpectraplex ιA ιB, ∀ Y ∈ domGrad,
    (μ / 2) * primalNorm (X - Y) ^ 2 ≤ bregDiv h gradH X Y

section BregmanMirrorProx

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Nonnegativity of the Bregman divergence of a `BregmanRegularizer`. -/
theorem BregmanRegularizer.bregDiv_nonneg (R : BregmanRegularizer ιA ιB)
    {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hX : X ∈ jointSpectraplex ιA ιB)
    (hY : Y ∈ R.domGrad) : 0 ≤ bregDiv R.h R.gradH X Y := by
  have hsc := R.strongConvex X hX Y hY
  have hnn : 0 ≤ (R.μ / 2) * R.primalNorm (X - Y) ^ 2 := by have := R.hμ; positivity
  linarith

end BregmanMirrorProx

section BregmanMapDefs

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]

/-- **Mirror map (`prop:mirproj`, `prelims.tex:362`)**:
`P ∈ C` maximizes `⟨D, Z⟩ - h(Z)` over `Z ∈ C`. -/
def IsMirrorMapPoint (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (D P : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Prop :=
  P ∈ jointSpectraplex ιA ιB ∧
    ∀ Z ∈ jointSpectraplex ιA ιB, jointInner D Z - h Z ≤ jointInner D P - h P

theorem isMirrorMapPoint_def (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (D P : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsMirrorMapPoint h D P =
      (P ∈ jointSpectraplex ιA ιB ∧
        ∀ Z ∈ jointSpectraplex ιA ιB, jointInner D Z - h Z ≤ jointInner D P - h P) := by rfl

/-- **Proximal map (`prop:proximalproj`, `prop:proximalprojapplied`)**:
`P* ∈ C` minimizes `-⟨D, Z - P⟩ + η⁻¹ D_h(Z ‖ P)` over `Z ∈ C`. -/
def IsProxMapPoint (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (gradH : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
    (η : ℝ) (P D PStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Prop :=
  PStar ∈ jointSpectraplex ιA ιB ∧
    ∀ Z ∈ jointSpectraplex ιA ιB,
      -jointInner D (PStar - P) + η⁻¹ * bregDiv h gradH PStar P ≤
        -jointInner D (Z - P) + η⁻¹ * bregDiv h gradH Z P

theorem isProxMapPoint_def (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (gradH : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
    (η : ℝ) (P D PStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsProxMapPoint h gradH η P D PStar =
      (PStar ∈ jointSpectraplex ιA ιB ∧
        ∀ Z ∈ jointSpectraplex ιA ιB,
          -jointInner D (PStar - P) + η⁻¹ * bregDiv h gradH PStar P ≤
            -jointInner D (Z - P) + η⁻¹ * bregDiv h gradH Z P) := by rfl

/-- Equivalence of the two proximal map formulations in `prelims.tex:422-424` and
`prelims.tex:433-435`. -/
theorem isProxMapPoint_iff_drop_const (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (gradH : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
    (η : ℝ) (P D PStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsProxMapPoint h gradH η P D PStar ↔
      PStar ∈ jointSpectraplex ιA ιB ∧
        ∀ Z ∈ jointSpectraplex ιA ιB,
          -jointInner D PStar + η⁻¹ * bregDiv h gradH PStar P ≤
            -jointInner D Z + η⁻¹ * bregDiv h gradH Z P := by
  simp only [isProxMapPoint_def, jointInner_sub_right]
  constructor <;> rintro ⟨hmem, hmin⟩ <;> refine ⟨hmem, fun Z hZ ↦ ?_⟩ <;> linarith [hmin Z hZ]

/-- **Equivalence of mirror and proximal maps (`prop:mirstep`, `prop:proximalprojapplied`)**:
for `η > 0`, `IsProxMapPoint h gradH η P D PStar ↔ IsMirrorMapPoint h (gradH P + η • D) PStar`. -/
theorem isProxMapPoint_iff_isMirrorMapPoint (h : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ)
    (gradH : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ)
    {η : ℝ} (hη : 0 < η) (P D PStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsProxMapPoint h gradH η P D PStar ↔ IsMirrorMapPoint h (gradH P + η • D) PStar := by
  rw [isProxMapPoint_def, isMirrorMapPoint_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun Z _ ↦ ?_
  have hexp : ∀ W : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ,
      η * (-jointInner D (W - P) + η⁻¹ * bregDiv h gradH W P) =
        -(jointInner (gradH P + η • D) W - h W) +
          (η * jointInner D P + jointInner (gradH P) P - h P) := fun W ↦ by
    rw [bregDiv_def, jointInner_add_left, jointInner_smul_left, jointInner_sub_right,
      jointInner_sub_right]
    have hηne : η ≠ 0 := hη.ne'
    field_simp [hηne]; ring
  constructor
  · intro hle
    have hmul := mul_le_mul_of_nonneg_left hle hη.le
    rw [hexp PStar, hexp Z] at hmul; linarith
  · intro hle
    have hmul : η * (-jointInner D (PStar - P) + η⁻¹ * bregDiv h gradH PStar P) ≤
        η * (-jointInner D (Z - P) + η⁻¹ * bregDiv h gradH Z P) := by
      rw [hexp PStar, hexp Z]; linarith
    exact (mul_le_mul_iff_of_pos_left hη).mp hmul

end BregmanMapDefs

section BregmanMirrorProx2

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- **Three-point descent inequality for a proximal first-order stationary point**:
`η ⟨D, Z - P*⟩ ≤ D_h(Z ‖ P) - D_h(Z ‖ P*) - D_h(P* ‖ P)`. -/
theorem BregmanRegularizer.prox_three_point_le (R : BregmanRegularizer ιA ιB)
    {η : ℝ} (hη : 0 < η) {P D PStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hopt : ∀ Z ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner (-D + η⁻¹ • (R.gradH PStar - R.gradH P)) (Z - PStar))
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    η * jointInner D (Z - PStar) ≤
      bregDiv R.h R.gradH Z P - bregDiv R.h R.gradH Z PStar - bregDiv R.h R.gradH PStar P := by
  have h1 := hopt Z hZ
  rw [jointInner_add_left, jointInner_neg_left, jointInner_smul_left,
    bregDiv_three_point R.h R.gradH PStar P Z] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hη.le
  have hηne : η ≠ 0 := hη.ne'
  have hmul : η * (-jointInner D (Z - PStar) +
      η⁻¹ * (bregDiv R.h R.gradH Z P - bregDiv R.h R.gradH PStar P - bregDiv R.h R.gradH Z PStar)) =
      -η * jointInner D (Z - PStar) +
        (bregDiv R.h R.gradH Z P - bregDiv R.h R.gradH PStar P - bregDiv R.h R.gradH Z PStar) := by
    field_simp [hηne]
  linarith

/-- **First-order sufficiency and uniqueness for the proximal map**:
if `P* ∈ R.domGrad` satisfies `∀ Z ∈ C, 0 ≤ ⟨-D + η⁻¹(∇h(P*) - ∇h(P)), Z - P*⟩` with `η > 0`,
then `P*` is the unique proximal map point (`IsProxMapPoint`). -/
theorem BregmanRegularizer.proxMap_firstOrder_opt (R : BregmanRegularizer ιA ιB)
    {η : ℝ} (hη : 0 < η) {P D PStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hPStar : PStar ∈ R.domGrad)
    (hopt : ∀ Z ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner (-D + η⁻¹ • (R.gradH PStar - R.gradH P)) (Z - PStar)) :
    IsProxMapPoint R.h R.gradH η P D PStar ∧
      ∀ Z, IsProxMapPoint R.h R.gradH η P D Z → Z = PStar := by
  have hdiff : ∀ Z ∈ jointSpectraplex ιA ιB,
      (-jointInner D (Z - P) + η⁻¹ * bregDiv R.h R.gradH Z P) -
        (-jointInner D (PStar - P) + η⁻¹ * bregDiv R.h R.gradH PStar P) =
      jointInner (-D + η⁻¹ • (R.gradH PStar - R.gradH P)) (Z - PStar) +
        η⁻¹ * bregDiv R.h R.gradH Z PStar := fun Z _ ↦ by
    rw [jointInner_add_left, jointInner_neg_left, jointInner_smul_left,
      bregDiv_three_point R.h R.gradH PStar P Z]
    simp only [jointInner_sub_right]
    ring
  have hprox : IsProxMapPoint R.h R.gradH η P D PStar := by
    refine ⟨R.domGrad_subset hPStar, fun Z hZ ↦ ?_⟩
    have h1 := hopt Z hZ
    have h2 : 0 ≤ η⁻¹ * bregDiv R.h R.gradH Z PStar :=
      mul_nonneg (inv_nonneg.mpr hη.le) (R.bregDiv_nonneg hZ hPStar)
    linarith [hdiff Z hZ]
  refine ⟨hprox, fun Z hZprox ↦ ?_⟩
  have hZ : Z ∈ jointSpectraplex ιA ιB := hZprox.1
  have hle1 := hZprox.2 PStar (R.domGrad_subset hPStar)
  have h1 := hopt Z hZ
  have hsc := R.strongConvex Z hZ PStar hPStar
  have hinv_pos : 0 < η⁻¹ := inv_pos.mpr hη
  have hdiv_le : η⁻¹ * bregDiv R.h R.gradH Z PStar ≤ 0 := by linarith [hdiff Z hZ]
  have hb_le : bregDiv R.h R.gradH Z PStar ≤ 0 := by nlinarith
  have hμ := R.hμ
  have hp0 : R.primalNorm (Z - PStar) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
  exact sub_eq_zero.mp (R.primalNorm_eq_zero (Z - PStar) hp0)

end BregmanMirrorProx2

/-! ### Section 2: Squared Frobenius Norm Regularizer (`thm:breg_frob`) -/

section FrobeniusRegularizer

/-- Gradient of `frobReg`: `∇h(Y) = Y`. -/
def frobGradH {ιA ιB : Type*} (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ := Y

theorem frobGradH_def {ιA ιB : Type*} (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    frobGradH Y = Y := by rfl

@[simp]
theorem frobGradH_apply {ιA ιB : Type*} (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    frobGradH Y = Y := by rfl

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Squared Frobenius norm regularizer `h(X) = (1 / 2) ‖X‖_F²` (`thm:breg_frob`). -/
noncomputable def frobReg (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  (1 / 2 : ℝ) * jointFrobNormSq X

theorem frobReg_def (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    frobReg X = (1 / 2 : ℝ) * jointFrobNormSq X := by rfl

/-- **Bregman divergence of squared Frobenius norm (`eqn:frob_dist`)**:
`D_h(X ‖ Y) = (1 / 2) ‖X - Y‖_F²`. -/
theorem bregDiv_frobReg (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    bregDiv frobReg frobGradH X Y = (1 / 2 : ℝ) * jointFrobNorm (X - Y) ^ 2 := by
  rw [bregDiv_def, frobReg_def, frobReg_def, frobGradH_apply, ← jointInner_self_eq_sq,
    ← jointInner_self_eq_jointFrobNormSq X, ← jointInner_self_eq_jointFrobNormSq Y]
  simp only [jointInner_sub_left, jointInner_sub_right, jointInner_comm Y X]; ring

/-- The Frobenius mirror map maximizes `⟨Y, C⟩ - (1/2)‖C‖_F²` iff `C` minimizes `‖Y - C‖_F²`
over `jointSpectraplex ιA ιB` (`eqn:orth-project`). -/
theorem frobReg_mirrorMap_iff_min_dist (Y C : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsMirrorMapPoint frobReg Y C ↔
      C ∈ jointSpectraplex ιA ιB ∧
        ∀ Z ∈ jointSpectraplex ιA ιB, jointFrobNorm (Y - C) ^ 2 ≤ jointFrobNorm (Y - Z) ^ 2 := by
  rw [isMirrorMapPoint_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun Z _ ↦ ?_
  have hexp : ∀ W : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ,
      jointFrobNorm (Y - W) ^ 2 =
        jointFrobNorm Y ^ 2 - 2 * (jointInner Y W - frobReg W) := fun W ↦ by
    rw [frobReg_def, ← jointInner_self_eq_sq, ← jointInner_self_eq_sq,
      ← jointInner_self_eq_jointFrobNormSq W]
    simp only [jointInner_sub_left, jointInner_sub_right, jointInner_comm W Y]; ring
  rw [hexp C, hexp Z]; constructor <;> intro h <;> linarith

private lemma continuous_re_trace_conjTranspose_mul_self {ι : Type*} [Fintype ι] :
    Continuous fun A : Matrix ι ι ℂ ↦ Complex.re (Aᴴ * A).trace := by
  have hconj : Continuous fun A : Matrix ι ι ℂ ↦ Aᴴ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
  have hmul : Continuous fun A : Matrix ι ι ℂ ↦ Aᴴ * A :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.mul_apply]; fun_prop
  have htr : Continuous fun M : Matrix ι ι ℂ ↦ M.trace := by
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  exact Complex.continuous_re.comp (htr.comp hmul)

private lemma continuous_jointFrobNormSq :
    Continuous (jointFrobNormSq : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → ℝ) := by
  have hsq : jointFrobNormSq =
      fun X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ ↦
        Complex.re (X.1ᴴ * X.1).trace + Complex.re (X.2ᴴ * X.2).trace := by
    funext X
    rw [← jointInner_self_eq_jointFrobNormSq X, jointInner_def]
  rw [hsq]
  exact (continuous_re_trace_conjTranspose_mul_self.comp continuous_fst).add
    (continuous_re_trace_conjTranspose_mul_self.comp continuous_snd)

/-- Existence and uniqueness of the Frobenius orthogonal projection onto `jointSpectraplex`. -/
theorem existsUnique_orthProj [Nonempty ιA] [Nonempty ιB]
    (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    ∃! C, C ∈ jointSpectraplex ιA ιB ∧
      ∀ Z ∈ jointSpectraplex ιA ιB, jointFrobNorm (Y - C) ^ 2 ≤ jointFrobNorm (Y - Z) ^ 2 := by
  have hcont : Continuous fun C : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ ↦ jointFrobNorm (Y - C) ^ 2 := by
    simp_rw [jointFrobNorm_sq]
    exact continuous_jointFrobNormSq.comp (continuous_const.sub continuous_id)
  obtain ⟨C₁, hC₁, hmin₁⟩ := (isCompact_jointSpectraplex ιA ιB).exists_isMinOn
    (jointSpectraplex_nonempty ιA ιB) hcont.continuousOn
  refine ⟨C₁, ⟨hC₁, fun Z hZ ↦ hmin₁ hZ⟩, fun C₂ ⟨hC₂, hmin₂⟩ ↦ ?_⟩
  let M := (1 / 2 : ℝ) • C₁ + (1 / 2 : ℝ) • C₂
  have hM : M ∈ jointSpectraplex ιA ιB :=
    convex_jointSpectraplex ιA ιB hC₁ hC₂ (by norm_num) (by norm_num) (by norm_num)
  have hpara : jointFrobNorm (Y - M) ^ 2 + (1 / 4 : ℝ) * jointFrobNorm (C₁ - C₂) ^ 2 =
      (1 / 2 : ℝ) * jointFrobNorm (Y - C₁) ^ 2 + (1 / 2 : ℝ) * jointFrobNorm (Y - C₂) ^ 2 := by
    have hYM : Y - M = (1 / 2 : ℝ) • (Y - C₁) + (1 / 2 : ℝ) • (Y - C₂) := by
      simp only [M, smul_sub, sub_add_sub_comm]; rw [← add_smul]; norm_num
    rw [hYM, show C₁ - C₂ = (Y - C₂) - (Y - C₁) by abel, ← jointInner_self_eq_sq,
      ← jointInner_self_eq_sq, ← jointInner_self_eq_sq, ← jointInner_self_eq_sq]
    simp only [jointInner_add_left, jointInner_add_right, jointInner_sub_left,
      jointInner_sub_right, jointInner_smul_left, jointInner_smul_right]; ring
  have hle1 : jointFrobNorm (Y - C₁) ^ 2 ≤ jointFrobNorm (Y - M) ^ 2 := hmin₁ hM
  have hle2 : jointFrobNorm (Y - C₂) ^ 2 ≤ jointFrobNorm (Y - M) ^ 2 := hmin₂ M hM
  have h0 : jointFrobNorm (C₁ - C₂) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact (sub_eq_zero.mp (jointFrobNorm_eq_zero_iff.mp h0)).symm

/-- Orthogonal (Frobenius) projection `Π_C(Y) = argmin_{C ∈ jointSpectraplex} ‖Y - C‖_F²`
(`eqn:orth-project`). -/
noncomputable def orthProj [Nonempty ιA] [Nonempty ιB]
    (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  Classical.choose (existsUnique_orthProj Y).exists

theorem orthProj_def [Nonempty ιA] [Nonempty ιB] (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    orthProj Y = Classical.choose (existsUnique_orthProj Y).exists := by rfl

theorem orthProj_mem [Nonempty ιA] [Nonempty ιB] (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    orthProj Y ∈ jointSpectraplex ιA ιB :=
  (Classical.choose_spec (existsUnique_orthProj Y).exists).1

theorem orthProj_isMin [Nonempty ιA] [Nonempty ιB] (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    ∀ Z ∈ jointSpectraplex ιA ιB,
      jointFrobNorm (Y - orthProj Y) ^ 2 ≤ jointFrobNorm (Y - Z) ^ 2 :=
  (Classical.choose_spec (existsUnique_orthProj Y).exists).2

theorem orthProj_eq_of_isMin [Nonempty ιA] [Nonempty ιB] {Y C : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hC : C ∈ jointSpectraplex ιA ιB)
    (hmin : ∀ Z ∈ jointSpectraplex ιA ιB, jointFrobNorm (Y - C) ^ 2 ≤ jointFrobNorm (Y - Z) ^ 2) :
    C = orthProj Y :=
  (existsUnique_orthProj Y).unique ⟨hC, hmin⟩ ⟨orthProj_mem Y, orthProj_isMin Y⟩

/-- **Variational characterization of the orthogonal projection**:
`∀ Z ∈ jointSpectraplex, ⟨Y - orthProj Y, Z - orthProj Y⟩ ≤ 0`. -/
theorem orthProj_variational [Nonempty ιA] [Nonempty ιB] (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    ∀ Z ∈ jointSpectraplex ιA ιB, jointInner (Y - orthProj Y) (Z - orthProj Y) ≤ 0 := by
  intro Z hZ
  set C := orthProj Y
  have hC : C ∈ jointSpectraplex ιA ιB := orthProj_mem Y
  have hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
      2 * jointInner (Y - C) (Z - C) ≤ t * jointFrobNorm (Z - C) ^ 2 := by
    intro t ht
    let Ct := (1 - t) • C + t • Z
    have hCt : Ct ∈ jointSpectraplex ιA ιB :=
      convex_jointSpectraplex ιA ιB hC hZ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hle : jointFrobNorm (Y - C) ^ 2 ≤ jointFrobNorm (Y - Ct) ^ 2 := orthProj_isMin Y Ct hCt
    have hsub : Y - Ct = (Y - C) - t • (Z - C) := by
      simp only [Ct, sub_smul, one_smul, smul_sub]; abel
    set A := Y - C
    set B := Z - C
    rw [hsub, ← jointInner_self_eq_sq A, ← jointInner_self_eq_sq] at hle
    simp only [jointInner_sub_left, jointInner_sub_right, jointInner_smul_left,
      jointInner_smul_right, jointInner_comm B A] at hle
    rw [jointInner_self_eq_sq B] at hle
    exact (mul_le_mul_iff_of_pos_left ht.1).mp (by nlinarith)
  have hlim : Tendsto (fun t : ℝ ↦ t * jointFrobNorm (Z - C) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ t * jointFrobNorm (Z - C) ^ 2 := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2le : 2 * jointInner (Y - C) (Z - C) ≤ 0 :=
    ge_of_tendsto hlim <| eventually_nhdsWithin_iff.mpr <|
      (eventually_lt_nhds zero_lt_one).mono fun t ht1 ht0 ↦ hstep t ⟨ht0, ht1⟩
  linarith

/-- **Frobenius mirror map equals orthogonal projection (`eqn:orth-project`)**:
`IsMirrorMapPoint frobReg Y C ↔ C = orthProj Y`. -/
theorem frobReg_mirrorMap_iff_eq_orthProj [Nonempty ιA] [Nonempty ιB]
    (Y C : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsMirrorMapPoint frobReg Y C ↔ C = orthProj Y := by
  rw [frobReg_mirrorMap_iff_min_dist]
  exact ⟨fun ⟨hC, hmin⟩ ↦ orthProj_eq_of_isMin hC hmin,
    fun h ↦ h ▸ ⟨orthProj_mem Y, orthProj_isMin Y⟩⟩

/-- **Frobenius proximal map equals orthogonal projection (`eqn:orth-proxy`)**:
for `η > 0`, `IsProxMapPoint frobReg frobGradH η X Y C ↔ C = orthProj (X + η • Y)`. -/
theorem frobReg_proxMap_iff_eq_orthProj [Nonempty ιA] [Nonempty ιB]
    {η : ℝ} (hη : 0 < η) (X Y C : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsProxMapPoint frobReg frobGradH η X Y C ↔ C = orthProj (X + η • Y) := by
  rw [isProxMapPoint_iff_isMirrorMapPoint frobReg frobGradH hη, frobGradH_apply,
    frobReg_mirrorMap_iff_eq_orthProj]

/-- First-order optimality inequality for the Frobenius proximal step `orthProj (X + η • Y)`. -/
theorem frobReg_proxMap_firstOrder [Nonempty ιA] [Nonempty ιB]
    {η : ℝ} (hη : 0 < η) (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    ∀ Z ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner (-Y + η⁻¹ • (frobGradH (orthProj (X + η • Y)) - frobGradH X))
        (Z - orthProj (X + η • Y)) := by
  intro Z hZ
  have hv := orthProj_variational (X + η • Y) Z hZ
  have heq : -Y + η⁻¹ • (frobGradH (orthProj (X + η • Y)) - frobGradH X) =
      -(η⁻¹ • (X + η • Y - orthProj (X + η • Y))) := by
    simp only [frobGradH_apply, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
    abel
  rw [heq, jointInner_neg_left, jointInner_smul_left]
  have hnn : 0 ≤ η⁻¹ * (-jointInner (X + η • Y - orthProj (X + η • Y))
      (Z - orthProj (X + η • Y))) :=
    mul_nonneg (inv_nonneg.mpr hη.le) (by linarith)
  linarith

end FrobeniusRegularizer

/-- Packaged `BregmanRegularizer` for the squared Frobenius norm (`thm:breg_frob`, `μ = 1`). -/
noncomputable def frobRegularizer (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : BregmanRegularizer ιA ιB where
  domGrad := jointSpectraplex ιA ιB
  domGrad_subset := Subset.rfl
  h := frobReg
  gradH := frobGradH
  gradH_herm := fun _ hY ↦ isJointHermitian_of_mem_jointSpectraplex hY
  primalNorm := jointFrobNorm
  dualNorm := jointFrobNorm
  primalNorm_nonneg := jointFrobNorm_nonneg
  dualNorm_nonneg := jointFrobNorm_nonneg
  primalNorm_add_le := jointFrobNorm_add_le
  primalNorm_neg := jointFrobNorm_neg
  primalNorm_eq_zero := fun _ h ↦ jointFrobNorm_eq_zero_iff.mp h
  holder := fun X Y _ _ ↦ jointInner_le_jointFrobNorm_mul X Y
  μ := 1
  hμ := zero_lt_one
  strongConvex := fun X _ Y _ ↦ by rw [bregDiv_frobReg]

/-- Gradient domain of `frobRegularizer`. -/
@[simp]
theorem frobRegularizer_domGrad (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] :
    (frobRegularizer ιA ιB).domGrad = jointSpectraplex ιA ιB := by rfl

/-- Distance-generating function of `frobRegularizer`. -/
@[simp]
theorem frobRegularizer_h (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : (frobRegularizer ιA ιB).h = frobReg := by rfl

/-- Gradient map of `frobRegularizer`. -/
@[simp]
theorem frobRegularizer_gradH (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : (frobRegularizer ιA ιB).gradH = frobGradH := by rfl

/-- Primal norm of `frobRegularizer`. -/
@[simp]
theorem frobRegularizer_primalNorm (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : (frobRegularizer ιA ιB).primalNorm = jointFrobNorm := by rfl

/-- Dual norm of `frobRegularizer`. -/
@[simp]
theorem frobRegularizer_dualNorm (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : (frobRegularizer ιA ιB).dualNorm = jointFrobNorm := by rfl

/-- Strong convexity modulus of `frobRegularizer`. -/
@[simp]
theorem frobRegularizer_μ (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : (frobRegularizer ιA ιB).μ = 1 := by rfl

/-! ### Section 3: Negative von Neumann Entropy Regularizer (`thm:breg_vn`) -/

section VonNeumannRegularizer

private lemma isHermitian_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (cfc Real.log A).IsHermitian := by
  rw [Matrix.IsHermitian, ← star_eq_conjTranspose, ← cfc_star]; rfl

private lemma isHermitian_one_add_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : (1 + cfc Real.log A).IsHermitian :=
  Matrix.isHermitian_one.add (isHermitian_cfc_log A)

private lemma vn_bregman_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    -ρ.vonNeumannEntropy - (-σ.vonNeumannEntropy) -
        Complex.re ((1 + cfc Real.log σ)ᴴ * (ρ - σ)).trace =
      Complex.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  rw [(isHermitian_one_add_cfc_log σ).eq,
    hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hσ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
  have htr1 : Complex.re ((1 + cfc Real.log σ) * (ρ - σ)).trace =
      Complex.re (ρ * cfc Real.log σ).trace - Complex.re (σ * cfc Real.log σ).trace := by
    have hmul : (1 + cfc Real.log σ) * (ρ - σ) =
        (ρ - σ) + cfc Real.log σ * ρ - cfc Real.log σ * σ := by
      rw [add_mul, one_mul, mul_sub, add_sub_assoc]
    rw [hmul, trace_sub, trace_add, trace_sub, Complex.sub_re, Complex.add_re, Complex.sub_re,
      hρ.trace, hσ.trace, trace_mul_comm (cfc Real.log σ) ρ, trace_mul_comm (cfc Real.log σ) σ]
    ring
  rw [htr1, mul_sub, trace_sub, Complex.sub_re]
  simp only [RCLike.re_to_complex]; ring

private lemma gibbs_dual_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A ρ : Matrix ι ι ℂ} (hA : A.IsHermitian) (hρ : ρ.IsDensityMatrix) :
    Complex.re (Aᴴ * ρ).trace + ρ.vonNeumannEntropy ≤ -Matrix.gibbsFreeEnergy (-A) 1 := by
  have hle := hA.neg.gibbsFreeEnergy_le zero_lt_one hρ
  simp only [RCLike.re_to_complex, neg_mul, trace_neg, Complex.neg_re, one_mul] at hle
  rw [hA.eq]; linarith

private lemma gibbs_dual_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A ρ : Matrix ι ι ℂ} (hA : A.IsHermitian) (hρ : ρ.IsDensityMatrix) :
    Complex.re (Aᴴ * ρ).trace + ρ.vonNeumannEntropy = -Matrix.gibbsFreeEnergy (-A) 1 ↔
      ρ = Matrix.gibbsDensity (-A) 1 := by
  have hiff := hA.neg.gibbsFreeEnergy_eq_iff zero_lt_one hρ
  simp only [RCLike.re_to_complex, neg_mul, trace_neg, Complex.neg_re, one_mul] at hiff
  rw [hA.eq]
  exact ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ by linarith [hiff.mpr h]⟩

private lemma logit_firstOrder_coord {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A ρ : Matrix ι ι ℂ} (hA : A.IsHermitian) (hρ : ρ.IsDensityMatrix) :
    Complex.re ((A - (1 + cfc Real.log (Matrix.gibbsDensity (-A) 1)))ᴴ *
      (ρ - Matrix.gibbsDensity (-A) 1)).trace = 0 := by
  have hlog := hA.neg.cfc_log_gibbsDensity 1
  simp only [inv_one, one_smul, neg_neg] at hlog
  set c : ℝ := Real.log (Complex.re (NormedSpace.exp A).trace) - 1
  have hdiff : A - (1 + cfc Real.log (Matrix.gibbsDensity (-A) 1)) = c • (1 : Matrix ι ι ℂ) := by
    rw [hlog]; simp only [c, sub_smul, one_smul, RCLike.re_to_complex]; abel
  have hdm := hA.neg.isDensityMatrix_gibbsDensity 1
  rw [hdiff, conjTranspose_smul, star_trivial, conjTranspose_one, smul_mul_assoc, one_mul,
    trace_smul, trace_sub, hρ.trace, hdm.trace, sub_self, smul_zero, Complex.zero_re]

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Negative von Neumann entropy regularizer `h(α, β) = -S(α) - S(β)` (`thm:breg_vn`). -/
noncomputable def vnReg (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  -X.1.vonNeumannEntropy - X.2.vonNeumannEntropy

theorem vnReg_def (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    vnReg X = -X.1.vonNeumannEntropy - X.2.vonNeumannEntropy := by rfl

/-- Gradient of `vnReg` on positive definite states: `∇h(α, β) = (I + log α, I + log β)`. -/
noncomputable def vnGradH (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (1 + cfc Real.log Y.1, 1 + cfc Real.log Y.2)

theorem vnGradH_def (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    vnGradH Y = (1 + cfc Real.log Y.1, 1 + cfc Real.log Y.2) := by rfl

@[simp]
theorem vnGradH_apply (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    vnGradH Y = (1 + cfc Real.log Y.1, 1 + cfc Real.log Y.2) := by rfl

/-- **Bregman divergence of negative von Neumann entropy (`thm:breg_vn`)**:
for density matrix pairs `X, Y ∈ jointSpectraplex`, `D_h(X ‖ Y)` equals the sum of the two
coordinate quantum relative entropies. -/
theorem bregDiv_vnReg {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : X ∈ jointSpectraplex ιA ιB) (hY : Y ∈ jointSpectraplex ιA ιB) :
    bregDiv vnReg vnGradH X Y =
      Complex.re (X.1 * (cfc Real.log X.1 - cfc Real.log Y.1)).trace +
        Complex.re (X.2 * (cfc Real.log X.2 - cfc Real.log Y.2)).trace := by
  rw [mem_jointSpectraplex_iff] at hX hY
  rw [bregDiv_def, vnReg_def, vnReg_def, vnGradH_apply, jointInner_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  linarith [vn_bregman_coord hX.1 hY.1, vn_bregman_coord hX.2 hY.2]

/-- The logit (Gibbs exponential weights) map on the product matrix space
`Λ(Y₁, Y₂) = (exp(Y₁)/Tr(exp(Y₁)), exp(Y₂)/Tr(exp(Y₂)))` (`eqn:logit-project`). -/
noncomputable def logitMap (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (Matrix.gibbsDensity (-Y.1) 1, Matrix.gibbsDensity (-Y.2) 1)

theorem logitMap_def (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    logitMap Y = (Matrix.gibbsDensity (-Y.1) 1, Matrix.gibbsDensity (-Y.2) 1) := by rfl

@[simp]
theorem logitMap_fst (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    (logitMap Y).1 = Matrix.gibbsDensity (-Y.1) 1 := by rfl

@[simp]
theorem logitMap_snd (Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    (logitMap Y).2 = Matrix.gibbsDensity (-Y.2) 1 := by rfl

/-- For Hermitian `Y`, `logitMap Y` is componentwise positive definite. -/
theorem posDef_logitMap [Nonempty ιA] [Nonempty ιB] {Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hY : IsJointHermitian Y) :
    (logitMap Y).1.PosDef ∧ (logitMap Y).2.PosDef := by
  rw [isJointHermitian_iff] at hY
  exact ⟨hY.1.neg.posDef_gibbsDensity 1, hY.2.neg.posDef_gibbsDensity 1⟩

/-- For Hermitian `Y`, `logitMap Y` lies in the joint spectraplex. -/
theorem logitMap_mem_jointSpectraplex [Nonempty ιA] [Nonempty ιB]
    {Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hY : IsJointHermitian Y) :
    logitMap Y ∈ jointSpectraplex ιA ιB := by
  rw [isJointHermitian_iff] at hY; rw [mem_jointSpectraplex_iff]
  exact ⟨hY.1.neg.isDensityMatrix_gibbsDensity 1, hY.2.neg.isDensityMatrix_gibbsDensity 1⟩

/-- **von Neumann mirror map equals logit map (`eqn:logit-project`)**:
for Hermitian `Y`, `logitMap Y` is the unique maximizer of `⟨Y, C⟩ - vnReg C` over `C ∈ C`. -/
theorem vnReg_mirrorMap_iff_eq_logitMap [Nonempty ιA] [Nonempty ιB]
    {Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hY : IsJointHermitian Y)
    (C : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsMirrorMapPoint vnReg Y C ↔ C = logitMap Y := by
  have hY' := isJointHermitian_iff.mp hY
  have hval_logit : jointInner Y (logitMap Y) - vnReg (logitMap Y) =
      -Matrix.gibbsFreeEnergy (-Y.1) 1 + -Matrix.gibbsFreeEnergy (-Y.2) 1 := by
    rw [jointInner_def, vnReg_def, logitMap_fst, logitMap_snd]
    have h1 := (gibbs_dual_eq_iff hY'.1 (hY'.1.neg.isDensityMatrix_gibbsDensity 1)).mpr rfl
    have h2 := (gibbs_dual_eq_iff hY'.2 (hY'.2.neg.isDensityMatrix_gibbsDensity 1)).mpr rfl
    linarith
  constructor
  · rintro ⟨hC, hmax⟩
    have hge := hmax (logitMap Y) (logitMap_mem_jointSpectraplex hY)
    rw [hval_logit, jointInner_def, vnReg_def] at hge
    rw [mem_jointSpectraplex_iff] at hC
    have hb1 := gibbs_dual_bound hY'.1 hC.1
    have hb2 := gibbs_dual_bound hY'.2 hC.2
    exact Prod.ext ((gibbs_dual_eq_iff hY'.1 hC.1).mp (by linarith))
      ((gibbs_dual_eq_iff hY'.2 hC.2).mp (by linarith))
  · rintro rfl
    refine ⟨logitMap_mem_jointSpectraplex hY, fun Z hZ ↦ ?_⟩
    rw [mem_jointSpectraplex_iff] at hZ
    rw [hval_logit, jointInner_def, vnReg_def]
    linarith [gibbs_dual_bound hY'.1 hZ.1, gibbs_dual_bound hY'.2 hZ.2]

/-- **Exact first-order optimality for the von Neumann mirror map**:
for Hermitian `Y` and `Z ∈ jointSpectraplex`, `⟨Y - ∇h(Λ(Y)), Z - Λ(Y)⟩ = 0`. -/
theorem vnReg_mirrorMap_firstOrder [Nonempty ιA] [Nonempty ιB]
    {Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hY : IsJointHermitian Y)
    {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hZ : Z ∈ jointSpectraplex ιA ιB) :
    jointInner (Y - vnGradH (logitMap Y)) (Z - logitMap Y) = 0 := by
  rw [isJointHermitian_iff] at hY; rw [mem_jointSpectraplex_iff] at hZ
  rw [jointInner_def, vnGradH_apply, logitMap_fst, logitMap_snd]
  simp only [Prod.fst_sub, Prod.snd_sub, logitMap_fst, logitMap_snd]
  rw [logit_firstOrder_coord hY.1 hZ.1, logit_firstOrder_coord hY.2 hZ.2, add_zero]

/-- **von Neumann proximal map equals logit map (`eqn:logit-proxy`)**:
for Hermitian `Y` and `η > 0`,
`IsProxMapPoint vnReg vnGradH η X Y C ↔ C = logitMap (log X₁ + η • Y₁, log X₂ + η • Y₂)`. -/
theorem vnReg_proxMap_iff_eq_logitMap [Nonempty ιA] [Nonempty ιB]
    {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} {η : ℝ} (hη : 0 < η)
    (hY : IsJointHermitian Y) (C : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsProxMapPoint vnReg vnGradH η X Y C ↔
      C = logitMap (cfc Real.log X.1 + η • Y.1, cfc Real.log X.2 + η • Y.2) := by
  let W : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
    (cfc Real.log X.1 + η • Y.1, cfc Real.log X.2 + η • Y.2)
  have hW_herm : IsJointHermitian W := by
    rw [isJointHermitian_iff] at hY ⊢
    exact ⟨(isHermitian_cfc_log X.1).add (hY.1.smul (IsSelfAdjoint.all η)),
      (isHermitian_cfc_log X.2).add (hY.2.smul (IsSelfAdjoint.all η))⟩
  have hshift : IsMirrorMapPoint vnReg (vnGradH X + η • Y) C ↔ IsMirrorMapPoint vnReg W C := by
    have hsplit : vnGradH X + η • Y = (1, 1) + W := by
      ext1 <;> simp [vnGradH_apply, W, add_assoc]
    have hone : ∀ Z ∈ jointSpectraplex ιA ιB,
        jointInner ((1 : Matrix ιA ιA ℂ), (1 : Matrix ιB ιB ℂ)) Z = 2 := by
      intro Z hZ
      rw [mem_jointSpectraplex_iff] at hZ
      rw [jointInner_apply, conjTranspose_one, conjTranspose_one, one_mul, one_mul,
        hZ.1.trace, hZ.2.trace, Complex.one_re]; norm_num
    rw [hsplit, isMirrorMapPoint_def, isMirrorMapPoint_def]
    refine and_congr_right fun hC ↦ forall₂_congr fun Z hZ ↦ ?_
    rw [jointInner_add_left, jointInner_add_left, hone Z hZ, hone C hC]
    constructor <;> intro h <;> linarith
  rw [isProxMapPoint_iff_isMirrorMapPoint vnReg vnGradH hη, hshift,
    vnReg_mirrorMap_iff_eq_logitMap hW_herm]

/-- Exact first-order optimality for the von Neumann proximal step
`P* = logitMap (log X₁ + η • Y₁, log X₂ + η • Y₂)`. -/
theorem vnReg_proxMap_firstOrder [Nonempty ιA] [Nonempty ιB]
    {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} {η : ℝ} (hη : 0 < η)
    (hY : IsJointHermitian Y) {Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hZ : Z ∈ jointSpectraplex ιA ιB) :
    let PStar := logitMap (cfc Real.log X.1 + η • Y.1, cfc Real.log X.2 + η • Y.2)
    jointInner (-Y + η⁻¹ • (vnGradH PStar - vnGradH X)) (Z - PStar) = 0 := by
  intro PStar
  let W : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
    (cfc Real.log X.1 + η • Y.1, cfc Real.log X.2 + η • Y.2)
  have hW_herm : IsJointHermitian W := by
    rw [isJointHermitian_iff] at hY ⊢
    exact ⟨(isHermitian_cfc_log X.1).add (hY.1.smul (IsSelfAdjoint.all η)),
      (isHermitian_cfc_log X.2).add (hY.2.smul (IsSelfAdjoint.all η))⟩
  have hfo := vnReg_mirrorMap_firstOrder hW_herm hZ
  have hPStar_dm := mem_jointSpectraplex_iff.mp (logitMap_mem_jointSpectraplex hW_herm)
  have hZ_dm := mem_jointSpectraplex_iff.mp hZ
  have h1tr : jointInner ((1 : Matrix ιA ιA ℂ), (1 : Matrix ιB ιB ℂ)) (Z - PStar) = 0 := by
    rw [jointInner_sub_right, jointInner_apply, jointInner_apply, conjTranspose_one,
      conjTranspose_one, one_mul, one_mul, one_mul, one_mul, hZ_dm.1.trace, hZ_dm.2.trace,
      hPStar_dm.1.trace, hPStar_dm.2.trace]; ring
  have hrew : -Y + η⁻¹ • (vnGradH PStar - vnGradH X) =
      -(η⁻¹ • (W - vnGradH PStar)) - η⁻¹ • ((1 : Matrix ιA ιA ℂ), (1 : Matrix ιB ιB ℂ)) := by
    ext1 <;>
      · simp only [W, vnGradH_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_sub, smul_add,
          smul_smul, inv_mul_cancel₀ hη.ne', one_smul]; abel
  rw [hrew, jointInner_sub_left, jointInner_neg_left, jointInner_smul_left, jointInner_smul_left,
    hfo, h1tr]; ring

end VonNeumannRegularizer

/-- Packaged `BregmanRegularizer` for the negative von Neumann entropy (`thm:breg_vn`, `μ = 1`,
primal Schatten 1-norm, dual L2 operator norm, `domGrad = {Y ∈ C | Y.1.PosDef ∧ Y.2.PosDef}`),
using quantum Pinsker's inequality. -/
noncomputable def vnRegularizer (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : BregmanRegularizer ιA ιB where
  domGrad := {Y ∈ jointSpectraplex ιA ιB | Y.1.PosDef ∧ Y.2.PosDef}
  domGrad_subset := fun _ hY ↦ hY.1
  h := vnReg
  gradH := vnGradH
  gradH_herm := fun Y _ ↦ isJointHermitian_iff.mpr
    ⟨isHermitian_one_add_cfc_log Y.1, isHermitian_one_add_cfc_log Y.2⟩
  primalNorm := jointSchattenOneNorm
  dualNorm := jointOpNorm
  primalNorm_nonneg := jointSchattenOneNorm_nonneg
  dualNorm_nonneg := jointOpNorm_nonneg
  primalNorm_add_le := jointSchattenOneNorm_add_le
  primalNorm_neg := jointSchattenOneNorm_neg
  primalNorm_eq_zero := fun _ h ↦ jointSchattenOneNorm_eq_zero_iff.mp h
  holder := fun X Y _ _ ↦ jointInner_le_jointOpNorm_mul_jointSchattenOneNorm X Y
  μ := 1
  hμ := zero_lt_one
  strongConvex := fun X hX Y hY ↦ by
    rw [bregDiv_vnReg hX hY.1, jointSchattenOneNorm_sq]
    have hX' := mem_jointSpectraplex_iff.mp hX
    have hY' := mem_jointSpectraplex_iff.mp hY.1
    have hp1 := hX'.1.half_sq_schattenNorm_one_le_re_relativeEntropy hY'.1 hY.2.1
    have hp2 := hX'.2.half_sq_schattenNorm_one_le_re_relativeEntropy hY'.2 hY.2.2
    simp only [RCLike.re_to_complex, Prod.fst_sub, Prod.snd_sub] at hp1 hp2 ⊢
    linarith

/-- Gradient domain of `vnRegularizer`. -/
@[simp]
theorem vnRegularizer_domGrad (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] :
    (vnRegularizer ιA ιB).domGrad =
      {Y ∈ jointSpectraplex ιA ιB | Y.1.PosDef ∧ Y.2.PosDef} := by rfl

/-- Distance-generating function of `vnRegularizer`. -/
@[simp]
theorem vnRegularizer_h (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : (vnRegularizer ιA ιB).h = vnReg := by rfl

/-- Gradient map of `vnRegularizer`. -/
@[simp]
theorem vnRegularizer_gradH (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : (vnRegularizer ιA ιB).gradH = vnGradH := by rfl

/-- Primal norm of `vnRegularizer`. -/
@[simp]
theorem vnRegularizer_primalNorm (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] :
    (vnRegularizer ιA ιB).primalNorm = jointSchattenOneNorm := by rfl

/-- Dual norm of `vnRegularizer`. -/
@[simp]
theorem vnRegularizer_dualNorm (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : (vnRegularizer ιA ιB).dualNorm = jointOpNorm := by rfl

/-- Strong convexity modulus of `vnRegularizer`. -/
@[simp]
theorem vnRegularizer_μ (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : (vnRegularizer ιA ιB).μ = 1 := by rfl

/-! ### Section 4: Counterexample to Positive-Sign Proximal Objective Displays -/

/-- **Counterexample to the positive-sign proximal objectives (`prelims.tex:421`, `alg:OMMWU`,
`alg:SCMMP`)**: on `jointSpectraplex (Fin 2) (Fin 2)` with `η = 1`, `X = (E₀₀, E₀₀)`, and
`Y = (E₁₁ - E₀₀, 0)`, the Frobenius closed-form update `P* = orthProj (X + Y) = (E₁₁, E₀₀)`
(`thm:breg_frob`) minimizes neither `C ↦ ⟨Y, C - X⟩ + D_h(C ‖ X)` (`prelims.tex:421`, value `3 > 0`)
nor `C ↦ ⟨Y, C - X⟩ - D_h(C ‖ X)` (`alg:OMMWU`/`alg:SCMMP`, value `1 > 0`), both of which vanish
at `C = X`. -/
theorem not_orthProj_minimizes_pos_prox_obj :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)
      (Y : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ),
      X ∈ jointSpectraplex (Fin 2) (Fin 2) ∧ IsJointHermitian Y ∧
      let PStar := orthProj (X + (1 : ℝ) • Y)
      ¬ IsMinOn (fun C ↦ jointInner Y (C - X) + (1 : ℝ)⁻¹ * bregDiv frobReg frobGradH C X)
          (jointSpectraplex (Fin 2) (Fin 2)) PStar ∧
      ¬ IsMinOn (fun C ↦ jointInner Y (C - X) - (1 : ℝ)⁻¹ * bregDiv frobReg frobGradH C X)
          (jointSpectraplex (Fin 2) (Fin 2)) PStar := by
  let E0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (![(1 : ℂ), 0])
  let E1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (![(0 : ℂ), 1])
  have hE0 : E0.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num,
      by simp [E0, Matrix.trace_diagonal, Fin.sum_univ_two]⟩
  have hE1 : E1.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num,
      by simp [E1, Matrix.trace_diagonal, Fin.sum_univ_two]⟩
  let X : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ := (E0, E0)
  let Y : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ := (E1 - E0, 0)
  have hX : X ∈ jointSpectraplex (Fin 2) (Fin 2) := mem_jointSpectraplex_iff.mpr ⟨hE0, hE0⟩
  have hY : IsJointHermitian Y := isJointHermitian_iff.mpr
    ⟨hE1.isHermitian.sub hE0.isHermitian, Matrix.isHermitian_zero⟩
  have hXY : X + (1 : ℝ) • Y = (E1, E0) := by
    ext i j <;> simp [X, Y]
  have hXY_mem : (E1, E0) ∈ jointSpectraplex (Fin 2) (Fin 2) :=
    mem_jointSpectraplex_iff.mpr ⟨hE1, hE0⟩
  have hP : orthProj (X + (1 : ℝ) • Y) = (E1, E0) := by
    rw [hXY]
    exact (orthProj_eq_of_isMin hXY_mem fun Z _ ↦ by
      have h0 : jointFrobNorm
          (0 : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
        jointFrobNorm_eq_zero_iff.mpr rfl
      rw [sub_self, h0, zero_pow two_ne_zero]; exact sq_nonneg _).symm
  have hdiff : (E1, E0) - X = Y := by ext i j <;> simp [X, Y]
  have hinner : jointInner Y Y = 2 := by
    rw [jointInner_def]
    simp only [Y, Matrix.conjTranspose_zero, zero_mul, Matrix.trace_zero, Complex.zero_re, add_zero]
    have htr : ((E1 - E0)ᴴ * (E1 - E0)).trace = 2 := by
      simp [E0, E1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two]
      norm_num
    rw [htr]; norm_num
  have hbreg : bregDiv frobReg frobGradH (E1, E0) X = 1 := by
    rw [bregDiv_frobReg, hdiff, ← jointInner_self_eq_sq, hinner]; norm_num
  refine ⟨X, Y, hX, hY, ?_, ?_⟩
  · intro hmin
    have hle : jointInner Y (orthProj (X + (1 : ℝ) • Y) - X) +
        (1 : ℝ)⁻¹ * bregDiv frobReg frobGradH (orthProj (X + (1 : ℝ) • Y)) X ≤
        jointInner Y (X - X) + (1 : ℝ)⁻¹ * bregDiv frobReg frobGradH X X := hmin hX
    rw [hP, hdiff, sub_self, jointInner_zero_right, bregDiv_self, inv_one, one_mul, one_mul,
      hinner, hbreg] at hle
    linarith
  · intro hmin
    have hle : jointInner Y (orthProj (X + (1 : ℝ) • Y) - X) -
        (1 : ℝ)⁻¹ * bregDiv frobReg frobGradH (orthProj (X + (1 : ℝ) • Y)) X ≤
        jointInner Y (X - X) - (1 : ℝ)⁻¹ * bregDiv frobReg frobGradH X X := hmin hX
    rw [hP, hdiff, sub_self, jointInner_zero_right, bregDiv_self, inv_one, one_mul, one_mul,
      hinner, hbreg] at hle
    linarith

end Papers.arxiv_2311_10859

end
