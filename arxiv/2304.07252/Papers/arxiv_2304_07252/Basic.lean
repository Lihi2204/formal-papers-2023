module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, André Guimarães,
   Jonathan R. Partington, "Paired operators and paired kernels", arXiv:2304.07252v2,
   https://arxiv.org/abs/2304.07252v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Fourier.Hardy.Multiplier

import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Paired Operators and Paired Kernels: Basic Properties

Formalizes the foundational definitions and basic operator-theoretic properties of paired
operators $S_{a,b} = M_a P^+ + M_b P^-$ and transposed paired operators
$\Sigma_{a,b} = P^+ M_a + P^- M_b$ on $L^2(\mathbb{T})$ in Lean with standard axioms, following
M. C. Câmara, A. Guimarães, and J. R. Partington, *Paired operators and paired kernels*
(`arXiv:2304.07252`).

## Main declarations

- `Papers.«arxiv-2304.07252».generalPairedOp`, `Papers.«arxiv-2304.07252».generalTransposedPairedOp`
- `Papers.«arxiv-2304.07252».hardyProj`, `Papers.«arxiv-2304.07252».cohardyProj`,
  `Papers.«arxiv-2304.07252».hardySubmodule_inf_orthogonal_eq_bot`,
  `Papers.«arxiv-2304.07252».coanalyticMultiplierAlgebra`,
  `Papers.«arxiv-2304.07252».strictCoanalyticMultiplierSubmodule`,
  `Papers.«arxiv-2304.07252».linftyToL2`, `Papers.«arxiv-2304.07252».circleZ`,
  `Papers.«arxiv-2304.07252».circleZBar`
- `Papers.«arxiv-2304.07252».pairedOp`, `Papers.«arxiv-2304.07252».transposedPairedOp`,
  `Papers.«arxiv-2304.07252».pairedKernel`, `Papers.«arxiv-2304.07252».pairedKernelPlus`,
  `Papers.«arxiv-2304.07252».pairedKernelMinus`, `Papers.«arxiv-2304.07252».pairedAdjointKernel`,
  `Papers.«arxiv-2304.07252».ambientHankel`, `Papers.«arxiv-2304.07252».ambientDualHankel`,
  `Papers.«arxiv-2304.07252».restrictedDualHankel`, `Papers.«arxiv-2304.07252».coToeplitz`,
  `Papers.«arxiv-2304.07252».hankelKerSum`, `Papers.«arxiv-2304.07252».IsNondegeneratePair`
- `Papers.«arxiv-2304.07252».pairedOp_block11`, `Papers.«arxiv-2304.07252».pairedOp_block12`,
  `Papers.«arxiv-2304.07252».pairedOp_block21`, `Papers.«arxiv-2304.07252».pairedOp_block22`,
  `Papers.«arxiv-2304.07252».pairedOp_eq_block_sum`, `Papers.«arxiv-2304.07252».adjoint_pairedOp`,
  `Papers.«arxiv-2304.07252».star_pairedOp_apply`,
  `Papers.«arxiv-2304.07252».max_norm_le_norm_pairedOp`,
  `Papers.«arxiv-2304.07252».norm_pairedOp_le_sqrt_two_mul_max`,
  `Papers.«arxiv-2304.07252».norm_pairedOp_le_min`,
  `Papers.«arxiv-2304.07252».pairedOp_eq_zero_iff`,
  `Papers.«arxiv-2304.07252».norm_pairedOp_one_one`,
  `Papers.«arxiv-2304.07252».norm_pairedOp_one_circleZ`,
  `Papers.«arxiv-2304.07252».norm_pairedOp_eq_add_iff`

## Source correspondence

- Section 1 (`main.tex` lines 110–122): `generalPairedOp`, `generalTransposedPairedOp`.
- Section 2 (`main.tex` lines 150–186): `pairedOp`, `transposedPairedOp`, `IsNondegeneratePair`
  (`\label{def:ndg}`), `pairedOp_block11`–`pairedOp_block22`, `pairedOp_eq_block_sum`.
- Proposition 2.2 (lines 192–201) & Lemma 6.1 (`\label{lem:3.5}`): `star_hardyProj`,
  `star_cohardyProj`, `hardyProj_circleZBar_star`, `cohardyProj_circleZBar_star`,
  `adjoint_pairedOp`, `adjoint_transposedPairedOp`, `star_pairedOp_apply`,
  `star_pairedOp_apply_eq_adjoint_transposedPairedOp`.
- Proposition 2.3 (`\label{prop:2.2}`, `\label{eq:2.2}`, `\label{eq:2.5}`), Corollary 2.4,
  Remark 2.5, Proposition 2.6 (lines 203–285): `max_norm_le_norm_pairedOp`,
  `norm_pairedOp_le_sqrt_two_mul_max`, `norm_pairedOp_le_min`, `pairedOp_eq_zero_iff`,
  `norm_pairedOp_one_one`, `norm_pairedOp_one_circleZ`, `norm_pairedOp_eq_add_iff`.
- Shared kernel and Hankel definitions for Sections 3–6: `pairedKernel`, `pairedKernelPlus`,
  `pairedKernelMinus`, `pairedAdjointKernel`, `ambientHankel`, `ambientDualHankel`,
  `restrictedDualHankel`, `hankelKerSum`, `mem_hankelKerSum_iff`.
-/

public section
noncomputable section

open MeasureTheory Submodule
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2304_07252

/-- Reducible shorthand for circle $L^2(\mathbb{T})$ with normalized Haar measure. -/
abbrev CircleL2 : Type := Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))
/-- Reducible shorthand for circle $L^\infty(\mathbb{T})$ with normalized Haar measure. -/
abbrev CircleLinf : Type := Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))
private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private lemma fourierCoeff_l2_add (f g : CircleL2) (n : ℤ) :
    fourierCoeff (f + g : CircleL2) n = fourierCoeff f n + fourierCoeff g n := by
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_add_right]

private lemma fourierCoeff_l2_smul (c : ℂ) (f : CircleL2) (n : ℤ) :
    fourierCoeff (c • f : CircleL2) n = c * fourierCoeff f n := by
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_smul_right]

private lemma multiplicationOperator_sub (a b : CircleLinf) :
    Lp.multiplicationOperator (E := ℂ) (a - b) =
      Lp.multiplicationOperator a - Lp.multiplicationOperator b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b, Lp.multiplicationOperator_add,
    Lp.multiplicationOperator_smul, neg_one_smul, ← sub_eq_add_neg]

/-! ### Abstract paired operators on complex normed and Hilbert spaces -/

section GeneralPairedOp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Abstract paired operator $S_{A,B} = A P + B Q$ on a complex normed space $X$. -/
def generalPairedOp (P Q A B : X →L[ℂ] X) : X →L[ℂ] X := A ∘L P + B ∘L Q
/-- Explicit operator-composition definition of `generalPairedOp`. -/
theorem generalPairedOp_def (P Q A B : X →L[ℂ] X) :
    generalPairedOp P Q A B = A ∘L P + B ∘L Q := by rfl
/-- Pointwise evaluation of `generalPairedOp`. -/
@[simp, grind =] theorem generalPairedOp_apply (P Q A B : X →L[ℂ] X) (x : X) :
    generalPairedOp P Q A B x = A (P x) + B (Q x) := by rfl
/-- Abstract transposed paired operator $\Sigma_{A,B} = P A + Q B$ on $X$. -/
def generalTransposedPairedOp (P Q A B : X →L[ℂ] X) : X →L[ℂ] X := P ∘L A + Q ∘L B
/-- Explicit operator-composition definition of `generalTransposedPairedOp`. -/
theorem generalTransposedPairedOp_def (P Q A B : X →L[ℂ] X) :
    generalTransposedPairedOp P Q A B = P ∘L A + Q ∘L B := by rfl
/-- Pointwise evaluation of `generalTransposedPairedOp`. -/
@[simp, grind =] theorem generalTransposedPairedOp_apply (P Q A B : X →L[ℂ] X) (x : X) :
    generalTransposedPairedOp P Q A B x = P (A x) + Q (B x) := by rfl

/-- When $P + Q = I$, the diagonal paired operator $S_{A,A}$ reduces to $A$. -/
theorem generalPairedOp_self {P Q : X →L[ℂ] X} (hPQ : P + Q = ContinuousLinearMap.id ℂ X)
    (A : X →L[ℂ] X) : generalPairedOp P Q A A = A := by
  rw [generalPairedOp_def, ← ContinuousLinearMap.comp_add, hPQ, ContinuousLinearMap.comp_id]

/-- When $P + Q = I$, the diagonal transposed paired operator $\Sigma_{A,A}$ reduces to $A$. -/
theorem generalTransposedPairedOp_self {P Q : X →L[ℂ] X}
    (hPQ : P + Q = ContinuousLinearMap.id ℂ X) (A : X →L[ℂ] X) :
    generalTransposedPairedOp P Q A A = A := by
  rw [generalTransposedPairedOp_def, ← ContinuousLinearMap.add_comp, hPQ,
    ContinuousLinearMap.id_comp]

/-- On a Hilbert space, the adjoint of $A P + B Q$ for self-adjoint $P, Q$ is $P A^* + Q B^*$. -/
theorem adjoint_generalPairedOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : H →L[ℂ] H} (hP : ContinuousLinearMap.adjoint P = P)
    (hQ : ContinuousLinearMap.adjoint Q = Q) (A B : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (generalPairedOp P Q A B) =
      generalTransposedPairedOp P Q (ContinuousLinearMap.adjoint A)
        (ContinuousLinearMap.adjoint B) := by
  rw [generalPairedOp_def, generalTransposedPairedOp_def, map_add,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hP, hQ]

/-- On a Hilbert space, the adjoint of $P A + Q B$ for self-adjoint $P, Q$ is $A^* P + B^* Q$. -/
theorem adjoint_generalTransposedPairedOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P Q : H →L[ℂ] H}
    (hP : ContinuousLinearMap.adjoint P = P) (hQ : ContinuousLinearMap.adjoint Q = Q)
    (A B : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (generalTransposedPairedOp P Q A B) =
      generalPairedOp P Q (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint B) := by
  rw [generalTransposedPairedOp_def, generalPairedOp_def, map_add,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hP, hQ]

end GeneralPairedOp

/-! ### Hardy and co-Hardy projections on $L^2(\mathbb{T})$ -/

/-- Orthogonal projection $P^+$ from $L^2(\mathbb{T})$ onto $H^2(\mathbb{T})$. -/
def hardyProj : CircleL2 →L[ℂ] CircleL2 := TauCeti.hardySubmodule.starProjection
/-- Explicit definition of `hardyProj`. -/
theorem hardyProj_def : hardyProj = TauCeti.hardySubmodule.starProjection := by rfl
/-- Orthogonal projection $P^-$ from $L^2(\mathbb{T})$ onto $\overline{H^2_0(\mathbb{T})}$. -/
def cohardyProj : CircleL2 →L[ℂ] CircleL2 := TauCeti.hardySubmoduleᗮ.starProjection
/-- Explicit definition of `cohardyProj`. -/
theorem cohardyProj_def : cohardyProj = TauCeti.hardySubmoduleᗮ.starProjection := by rfl
/-- `hardyProj` factors through `TauCeti.HardySpace`. -/
theorem hardyProj_eq_subtypeL_comp : hardyProj =
    TauCeti.hardySubmodule.subtypeL ∘L TauCeti.hardySubmodule.orthogonalProjectionOnto := by rfl
/-- `cohardyProj` factors through `↥TauCeti.hardySubmoduleᗮ`. -/
theorem cohardyProj_eq_subtypeL_comp : cohardyProj =
    TauCeti.hardySubmoduleᗮ.subtypeL ∘L TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto := by rfl
/-- Every value of `hardyProj` lies in `TauCeti.hardySubmodule`. -/
theorem hardyProj_mem (f : CircleL2) : hardyProj f ∈ TauCeti.hardySubmodule :=
  Submodule.starProjection_apply_mem _ f
/-- Every value of `cohardyProj` lies in `TauCeti.hardySubmoduleᗮ`. -/
theorem cohardyProj_mem (f : CircleL2) : cohardyProj f ∈ TauCeti.hardySubmoduleᗮ :=
  Submodule.starProjection_apply_mem _ f
/-- `hardyProj` fixes $f$ iff $f \in H^2(\mathbb{T})$. -/
theorem hardyProj_eq_self_iff {f : CircleL2} : hardyProj f = f ↔ f ∈ TauCeti.hardySubmodule :=
  Submodule.starProjection_eq_self_iff
/-- `cohardyProj` fixes $f$ iff $f \in \overline{H^2_0(\mathbb{T})}$. -/
theorem cohardyProj_eq_self_iff {f : CircleL2} :
    cohardyProj f = f ↔ f ∈ TauCeti.hardySubmoduleᗮ := Submodule.starProjection_eq_self_iff
/-- Expressing $P^- f$ as $f - P^+ f$. -/
theorem cohardyProj_apply_eq_sub (f : CircleL2) : cohardyProj f = f - hardyProj f :=
  Submodule.starProjection_orthogonal_val f
/-- Expressing $P^+ f$ as $f - P^- f$. -/
theorem hardyProj_apply_eq_sub (f : CircleL2) : hardyProj f = f - cohardyProj f := by
  rw [cohardyProj_apply_eq_sub, sub_sub_cancel]

/-- The projections $P^+$ and $P^-$ sum to the identity operator on $L^2(\mathbb{T})$. -/
theorem hardyProj_add_cohardyProj :
    hardyProj + cohardyProj = ContinuousLinearMap.id ℂ CircleL2 := by
  ext f : 1; rw [add_apply, ContinuousLinearMap.id_apply, cohardyProj_apply_eq_sub, add_sub_cancel]

/-- Pointwise decomposition $P^+ f + P^- f = f$ in $L^2(\mathbb{T})$. -/
@[simp] theorem hardyProj_apply_add_cohardyProj_apply (f : CircleL2) :
    hardyProj f + cohardyProj f = f := DFunLike.congr_fun hardyProj_add_cohardyProj f
/-- The Hardy space and its orthogonal complement have trivial intersection. -/
theorem hardySubmodule_inf_orthogonal_eq_bot :
    TauCeti.hardySubmodule ⊓ TauCeti.hardySubmoduleᗮ = ⊥ := Submodule.inf_orthogonal_eq_bot _

/-- Any function lying in both $H^2(\mathbb{T})$ and $\overline{H^2_0(\mathbb{T})}$ vanishes. -/
theorem eq_zero_of_mem_hardySubmodule_of_mem_orthogonal {f : CircleL2}
    (hf₁ : f ∈ TauCeti.hardySubmodule) (hf₂ : f ∈ TauCeti.hardySubmoduleᗮ) : f = 0 := by
  have hmem : f ∈ TauCeti.hardySubmodule ⊓ TauCeti.hardySubmoduleᗮ := ⟨hf₁, hf₂⟩
  rwa [hardySubmodule_inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem

/-- A function $f \in L^2(\mathbb{T})$ belongs to $H^2(\mathbb{T})$ iff $P^- f = 0$. -/
theorem mem_hardySubmodule_iff_cohardyProj_eq_zero (f : CircleL2) :
    f ∈ TauCeti.hardySubmodule ↔ cohardyProj f = 0 := by
  rw [cohardyProj_apply_eq_sub, sub_eq_zero, eq_comm, hardyProj_eq_self_iff]

/-- A function $f \in L^2(\mathbb{T})$ belongs to $\overline{H^2_0(\mathbb{T})}$ iff $P^+ f = 0$. -/
theorem mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero (f : CircleL2) :
    f ∈ TauCeti.hardySubmoduleᗮ ↔ hardyProj f = 0 := by
  rw [hardyProj_apply_eq_sub, sub_eq_zero, eq_comm, cohardyProj_eq_self_iff]

/-- Idempotence of $P^+$ as a bounded operator. -/
theorem hardyProj_idem : hardyProj ∘L hardyProj = hardyProj := by
  ext f : 1; exact hardyProj_eq_self_iff.mpr (hardyProj_mem f)
/-- Pointwise idempotence of $P^+$. -/
@[simp] theorem hardyProj_hardyProj (f : CircleL2) : hardyProj (hardyProj f) = hardyProj f :=
  DFunLike.congr_fun hardyProj_idem f
/-- Idempotence of $P^-$ as a bounded operator. -/
theorem cohardyProj_idem : cohardyProj ∘L cohardyProj = cohardyProj := by
  ext f : 1; exact cohardyProj_eq_self_iff.mpr (cohardyProj_mem f)
/-- Pointwise idempotence of $P^-$. -/
@[simp] theorem cohardyProj_cohardyProj (f : CircleL2) :
    cohardyProj (cohardyProj f) = cohardyProj f := DFunLike.congr_fun cohardyProj_idem f
/-- Mutual annihilation $P^+ P^- = 0$. -/
theorem hardyProj_comp_cohardyProj : hardyProj ∘L cohardyProj = 0 := by
  ext f : 1; exact (mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero _).mp (cohardyProj_mem f)
/-- Pointwise annihilation $P^+(P^- f) = 0$. -/
@[simp] theorem hardyProj_cohardyProj (f : CircleL2) : hardyProj (cohardyProj f) = 0 :=
  DFunLike.congr_fun hardyProj_comp_cohardyProj f
/-- Mutual annihilation $P^- P^+ = 0$. -/
theorem cohardyProj_comp_hardyProj : cohardyProj ∘L hardyProj = 0 := by
  ext f : 1; exact (mem_hardySubmodule_iff_cohardyProj_eq_zero _).mp (hardyProj_mem f)
/-- Pointwise annihilation $P^-(P^+ f) = 0$. -/
@[simp] theorem cohardyProj_hardyProj (f : CircleL2) : cohardyProj (hardyProj f) = 0 :=
  DFunLike.congr_fun cohardyProj_comp_hardyProj f

/-- Uniqueness of the $H^2$ component in an orthogonal sum $f_+ + f_-$. -/
theorem hardyProj_add_eq_left {f_pos f_neg : CircleL2}
    (hpos : f_pos ∈ TauCeti.hardySubmodule) (hneg : f_neg ∈ TauCeti.hardySubmoduleᗮ) :
    hardyProj (f_pos + f_neg) = f_pos := by
  rw [map_add, hardyProj_eq_self_iff.mpr hpos,
    (mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero _).mp hneg, add_zero]

/-- Uniqueness of the $\overline{H^2_0}$ component in an orthogonal sum $f_+ + f_-$. -/
theorem cohardyProj_add_eq_right {f_pos f_neg : CircleL2}
    (hpos : f_pos ∈ TauCeti.hardySubmodule) (hneg : f_neg ∈ TauCeti.hardySubmoduleᗮ) :
    cohardyProj (f_pos + f_neg) = f_neg := by
  rw [map_add, (mem_hardySubmodule_iff_cohardyProj_eq_zero _).mp hpos,
    cohardyProj_eq_self_iff.mpr hneg, zero_add]

/-- The orthogonal projection $P^+$ is self-adjoint. -/
@[simp] theorem isSelfAdjoint_hardyProj : ContinuousLinearMap.adjoint hardyProj = hardyProj := by
  rw [hardyProj_eq_subtypeL_comp, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_orthogonalProjectionOnto, Submodule.adjoint_subtypeL]
/-- The orthogonal projection $P^-$ is self-adjoint. -/
@[simp] theorem isSelfAdjoint_cohardyProj :
    ContinuousLinearMap.adjoint cohardyProj = cohardyProj := by
  rw [cohardyProj_eq_subtypeL_comp, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_orthogonalProjectionOnto, Submodule.adjoint_subtypeL]
/-- Images of $P^+$ and $P^-$ are orthogonal in $L^2(\mathbb{T})$. -/
theorem inner_hardyProj_cohardyProj (f g : CircleL2) : ⟪hardyProj f, cohardyProj g⟫_ℂ = 0 :=
  TauCeti.hardySubmodule.inner_right_of_mem_orthogonal (hardyProj_mem f) (cohardyProj_mem g)

/-- Pythagorean identity $\|\phi\|_2^2 = \|P^+ \phi\|_2^2 + \|P^- \phi\|_2^2$ on
$L^2(\mathbb{T})$. -/
theorem norm_sq_eq_norm_hardyProj_sq_add_norm_cohardyProj_sq (φ : CircleL2) :
    ‖φ‖ ^ 2 = ‖hardyProj φ‖ ^ 2 + ‖cohardyProj φ‖ ^ 2 := by
  conv_lhs => rw [← hardyProj_apply_add_cohardyProj_apply φ]
  rw [sq, sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_hardyProj_cohardyProj φ φ)]

/-- Fourier coefficients of $P^+ f$. -/
@[simp] theorem fourierCoeff_hardyProj (f : CircleL2) (n : ℤ) :
    fourierCoeff (hardyProj f) n = if 0 ≤ n then fourierCoeff f n else 0 :=
  TauCeti.fourierCoeff_hardySubmodule_starProjection f n

/-- Fourier coefficients of $P^- f$. -/
@[simp] theorem fourierCoeff_cohardyProj (f : CircleL2) (n : ℤ) :
    fourierCoeff (cohardyProj f) n = if n < 0 then fourierCoeff f n else 0 := by
  have hlin : fourierCoeff (cohardyProj f) n = fourierCoeff f n - fourierCoeff (hardyProj f) n := by
    rw [cohardyProj_apply_eq_sub]
    simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_sub_right]
  rw [hlin, fourierCoeff_hardyProj]
  split_ifs with h₁ h₂ <;> first | omega | exact sub_self _ | exact sub_zero _

/-! ### Harmonics $z, \bar z$, inclusion $L^\infty \hookrightarrow L^2$, and coanalytic algebras -/

/-- The fundamental harmonic $z = e_1 \in L^\infty(\mathbb{T})$. -/
def circleZ : CircleLinf := fourierLp (T := 1) ∞ 1
/-- Explicit definition of `circleZ`. -/
theorem circleZ_def : circleZ = fourierLp (T := 1) ∞ 1 := by rfl
/-- The conjugate harmonic $\bar z = e_{-1} \in L^\infty(\mathbb{T})$. -/
def circleZBar : CircleLinf := fourierLp (T := 1) ∞ (-1)
/-- Explicit definition of `circleZBar`. -/
theorem circleZBar_def : circleZBar = fourierLp (T := 1) ∞ (-1) := by rfl
/-- Complex conjugation sends $z$ to $\bar z$ in $L^\infty(\mathbb{T})$. -/
@[simp] theorem star_circleZ : star circleZ = circleZBar := TauCeti.star_fourierLp ∞ 1
/-- Complex conjugation sends $\bar z$ to $z$ in $L^\infty(\mathbb{T})$. -/
@[simp] theorem star_circleZBar : star circleZBar = circleZ := by
  rw [circleZBar_def, TauCeti.star_fourierLp, neg_neg, ← circleZ_def]

/-- Pointwise inverse relation $z \bar z = 1$ in $L^\infty(\mathbb{T})$. -/
@[simp] theorem circleZ_mul_circleZBar : circleZ * circleZBar = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul circleZ circleZBar, coeFn_fourierLp (T := 1) ∞ 1,
    coeFn_fourierLp (T := 1) ∞ (-1), Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul h1 hm1 hone
  rw [hmul, Pi.mul_apply, circleZ_def, h1, circleZBar_def, hm1, hone, Pi.one_apply,
    mul_comm, TauCeti.fourier_neg_mul_fourier]

/-- Pointwise inverse relation $\bar z z = 1$ in $L^\infty(\mathbb{T})$. -/
@[simp] theorem circleZBar_mul_circleZ : circleZBar * circleZ = 1 := by
  rw [mul_comm, circleZ_mul_circleZBar]
/-- $z$ is invertible in $L^\infty(\mathbb{T})$. -/
theorem isUnit_circleZ : IsUnit circleZ :=
  ⟨⟨circleZ, circleZBar, circleZ_mul_circleZBar, circleZBar_mul_circleZ⟩, rfl⟩
/-- $\bar z$ is invertible in $L^\infty(\mathbb{T})$. -/
theorem isUnit_circleZBar : IsUnit circleZBar :=
  ⟨⟨circleZBar, circleZ, circleZBar_mul_circleZ, circleZ_mul_circleZBar⟩, rfl⟩
/-- Almost everywhere on $\mathbb{T}$, $|z(t)| = 1$. -/
theorem ae_norm_circleZ : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖circleZ t‖ = 1 :=
  TauCeti.ae_norm_fourierLp_eq_one ∞ 1
/-- Almost everywhere on $\mathbb{T}$, $|\bar z(t)| = 1$. -/
theorem ae_norm_circleZBar : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖circleZBar t‖ = 1 :=
  TauCeti.ae_norm_fourierLp_eq_one ∞ (-1)
/-- Multiplication by $z$ preserves the $L^2(\mathbb{T})$ norm. -/
@[simp] theorem norm_multiplicationOperator_circleZ (f : CircleL2) :
    ‖Lp.multiplicationOperator circleZ f‖ = ‖f‖ :=
  Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one ae_norm_circleZ f
/-- Multiplication by $\bar z$ preserves the $L^2(\mathbb{T})$ norm. -/
@[simp] theorem norm_multiplicationOperator_circleZBar (f : CircleL2) :
    ‖Lp.multiplicationOperator circleZBar f‖ = ‖f‖ :=
  Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one ae_norm_circleZBar f

/-- Multiplication by $z$ followed by $\bar z$ on $L^2(\mathbb{T})$ is the identity. -/
@[simp] theorem multiplicationOperator_circleZBar_circleZ (f : CircleL2) :
    Lp.multiplicationOperator circleZBar (Lp.multiplicationOperator circleZ f) = f := by
  rw [← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator,
    circleZBar_mul_circleZ, ← map_one (algebraMap ℂ CircleLinf),
    Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]

/-- Multiplication by $\bar z$ followed by $z$ on $L^2(\mathbb{T})$ is the identity. -/
@[simp] theorem multiplicationOperator_circleZ_circleZBar (f : CircleL2) :
    Lp.multiplicationOperator circleZ (Lp.multiplicationOperator circleZBar f) = f := by
  rw [← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator,
    circleZ_mul_circleZBar, ← map_one (algebraMap ℂ CircleLinf),
    Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]

/-- The $L^\infty$ norm of $z$ is $1$. -/
@[simp] theorem norm_circleZ : ‖circleZ‖ = 1 := by
  rw [← Lp.norm_multiplicationOperator (E := ℂ) circleZ]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [norm_multiplicationOperator_circleZ, one_mul]) ?_
  have h := ContinuousLinearMap.le_opNorm (Lp.multiplicationOperator circleZ)
    (fourierBasis (T := 1) 0)
  have hb : ‖fourierBasis (T := 1) 0‖ = 1 := (fourierBasis (T := 1)).orthonormal.1 0
  rwa [norm_multiplicationOperator_circleZ, hb, mul_one] at h

/-- The $L^\infty$ norm of $\bar z$ is $1$. -/
@[simp] theorem norm_circleZBar : ‖circleZBar‖ = 1 := by
  rw [← star_circleZ, norm_star, norm_circleZ]
/-- $z$ belongs to the analytic multiplier algebra $H^\infty(\mathbb{T})$. -/
theorem circleZ_mem_hardyMultiplierAlgebra : circleZ ∈ TauCeti.hardyMultiplierAlgebra :=
  (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one

/-- Complex conjugation commutes with bounded multiplication on $L^2(\mathbb{T})$. -/
theorem star_multiplicationOperator (a : CircleLinf) (g : CircleL2) :
    star (Lp.multiplicationOperator a g) = Lp.multiplicationOperator (star a) (star g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (Lp.multiplicationOperator a g), Lp.multiplicationOperator_ae a g,
    Lp.multiplicationOperator_ae (star a) (star g), Lp.coeFn_star a, Lp.coeFn_star g]
    with t h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.star_apply, h₂, h₃, h₄, h₅, Pi.star_apply, Pi.star_apply, smul_eq_mul, smul_eq_mul,
    star_mul', mul_comm]

/-- Canonical continuous linear inclusion $L^\infty(\mathbb{T}) \hookrightarrow L^2(\mathbb{T})$. -/
def linftyToL2 : CircleLinf →L[ℂ] CircleL2 :=
  LinearMap.mkContinuous
    { toFun a := Lp.multiplicationOperator a (fourierBasis (T := 1) 0)
      map_add' a b := by rw [Lp.multiplicationOperator_add, add_apply]
      map_smul' c a := by rw [Lp.multiplicationOperator_smul, smul_apply, RingHom.id_apply] }
    1 fun a ↦ by
      have hb : ‖fourierBasis (T := 1) 0‖ = 1 := (fourierBasis (T := 1)).orthonormal.1 0
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, hb, mul_one, one_mul] using
        Lp.norm_multiplicationOperator_apply_le a (fourierBasis (T := 1) 0)

/-- Explicit action of `linftyToL2` via `Lp.multiplicationOperator` on `fourierBasis 0`. -/
theorem linftyToL2_apply (a : CircleLinf) :
    linftyToL2 a = Lp.multiplicationOperator a (fourierBasis (T := 1) 0) := by rfl
/-- `linftyToL2 a` agrees almost everywhere with $a$. -/
theorem coeFn_linftyToL2 (a : CircleLinf) :
    ⇑(linftyToL2 a) =ᵐ[AddCircle.haarAddCircle (T := 1)] ⇑a := by
  filter_upwards [Lp.multiplicationOperator_ae a (fourierBasis (T := 1) 0),
    coeFn_fourierLp (T := 1) 2 0] with t ha h0
  rw [linftyToL2_apply, ha, coe_fourierBasis, h0, fourier_zero, smul_eq_mul, mul_one]
/-- `linftyToL2 a` coincides with the `MemLp.toLp` representative of $a$ at exponent $2$. -/
theorem linftyToL2_eq_toLp (a : CircleLinf) :
    linftyToL2 a = ((Lp.memLp a).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).toLp a :=
  Lp.ext ((coeFn_linftyToL2 a).trans (MemLp.coeFn_toLp _).symm)
/-- The canonical inclusion $L^\infty(\mathbb{T}) \hookrightarrow L^2(\mathbb{T})$ is injective. -/
theorem linftyToL2_injective : Function.Injective linftyToL2 := fun a b hab ↦ by
  rw [← sub_eq_zero] at hab ⊢; rw [← map_sub, Lp.eq_zero_iff_ae_eq_zero] at hab
  exact Lp.eq_zero_iff_ae_eq_zero.mpr ((coeFn_linftyToL2 (a - b)).symm.trans hab)
/-- `linftyToL2 a = 0` iff $a = 0$. -/
@[simp] theorem linftyToL2_eq_zero_iff (a : CircleLinf) : linftyToL2 a = 0 ↔ a = 0 :=
  ⟨fun h ↦ linftyToL2_injective (h.trans (map_zero linftyToL2).symm),
    by rintro rfl; exact map_zero _⟩
/-- `linftyToL2` preserves all Fourier coefficients. -/
@[simp] theorem fourierCoeff_linftyToL2 (a : CircleLinf) (n : ℤ) :
    fourierCoeff (linftyToL2 a) n = fourierCoeff a n :=
  congrFun (fourierCoeff_congr_ae (coeFn_linftyToL2 a)) n
/-- Multiplying `linftyToL2 b` by $a \in L^\infty$ gives `linftyToL2 (a * b)`. -/
@[simp] theorem multiplicationOperator_linftyToL2 (a b : CircleLinf) :
    Lp.multiplicationOperator a (linftyToL2 b) = linftyToL2 (a * b) := by
  rw [linftyToL2_apply, linftyToL2_apply, ← ContinuousLinearMap.comp_apply,
    Lp.multiplicationOperator_comp_multiplicationOperator]
/-- `linftyToL2` maps $1 \in L^\infty(\mathbb{T})$ to $e_0 \in L^2(\mathbb{T})$. -/
@[simp] theorem linftyToL2_one : linftyToL2 1 = fourierBasis (T := 1) 0 := by
  rw [linftyToL2_apply, ← map_one (algebraMap ℂ CircleLinf),
    Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]
/-- `linftyToL2` maps the $n$-th bounded Fourier mode to the $n$-th $L^2$ Fourier basis vector. -/
@[simp] theorem linftyToL2_fourierLp (n : ℤ) :
    linftyToL2 (fourierLp (T := 1) ∞ n) = fourierBasis (T := 1) n := by
  rw [linftyToL2_apply, Lp.multiplicationOperator_apply, TauCeti.fourierLp_smul_fourierBasis,
    add_zero]

/-- `linftyToL2` commutes with complex conjugation. -/
@[simp] theorem star_linftyToL2 (a : CircleLinf) : star (linftyToL2 a) = linftyToL2 (star a) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (linftyToL2 a), coeFn_linftyToL2 a, coeFn_linftyToL2 (star a),
    Lp.coeFn_star a] with t h₁ h₂ h₃ h₄
  rw [h₁, Pi.star_apply, h₂, h₃, h₄, Pi.star_apply]

/-- Characterization $H^\infty(\mathbb{T}) = L^\infty(\mathbb{T}) \cap H^2(\mathbb{T})$. -/
theorem linftyToL2_mem_hardySubmodule_iff (a : CircleLinf) :
    linftyToL2 a ∈ TauCeti.hardySubmodule ↔ a ∈ TauCeti.hardyMultiplierAlgebra := by
  simp only [TauCeti.mem_hardySubmodule_iff, TauCeti.mem_hardyMultiplierAlgebra_iff,
    fourierCoeff_linftyToL2]

/-- Multiplication by $a \in H^\infty(\mathbb{T})$ preserves $H^2(\mathbb{T})$. -/
theorem multiplicationOperator_mem_hardySubmodule {a : CircleLinf}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) {f : CircleL2} (hf : f ∈ TauCeti.hardySubmodule) :
    Lp.multiplicationOperator a f ∈ TauCeti.hardySubmodule :=
  ((TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff a).mpr
    ((TauCeti.mem_hardyMultiplierAlgebra_iff a).mp ha)) hf

/-- Coanalytic multiplier subalgebra $\overline{H^\infty(\mathbb{T})} \subseteq L^\infty$. -/
def coanalyticMultiplierAlgebra : Subalgebra ℂ CircleLinf where
  carrier := {a | star a ∈ TauCeti.hardyMultiplierAlgebra}
  add_mem' {a b} ha hb := by
    change star (a + b) ∈ TauCeti.hardyMultiplierAlgebra
    exact star_add a b ▸ TauCeti.hardyMultiplierAlgebra.add_mem ha hb
  mul_mem' {a b} ha hb := by
    change star (a * b) ∈ TauCeti.hardyMultiplierAlgebra
    exact star_mul a b ▸ TauCeti.hardyMultiplierAlgebra.mul_mem hb ha
  algebraMap_mem' c := by
    change star (algebraMap ℂ CircleLinf c) ∈ TauCeti.hardyMultiplierAlgebra
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
    exact TauCeti.hardyMultiplierAlgebra.algebraMap_mem (star c)

/-- Membership in $\overline{H^\infty(\mathbb{T})}$ means $\bar a \in H^\infty(\mathbb{T})$. -/
theorem mem_coanalyticMultiplierAlgebra_iff (a : CircleLinf) :
    a ∈ coanalyticMultiplierAlgebra ↔ star a ∈ TauCeti.hardyMultiplierAlgebra := by rfl
/-- $\bar a \in H^\infty(\mathbb{T})$ iff $a \in \overline{H^\infty(\mathbb{T})}$. -/
theorem star_mem_hardyMultiplierAlgebra_iff (a : CircleLinf) :
    star a ∈ TauCeti.hardyMultiplierAlgebra ↔ a ∈ coanalyticMultiplierAlgebra := by rfl
/-- $\bar a \in \overline{H^\infty(\mathbb{T})}$ iff $a \in H^\infty(\mathbb{T})$. -/
@[simp] theorem star_mem_coanalyticMultiplierAlgebra_iff (a : CircleLinf) :
    star a ∈ coanalyticMultiplierAlgebra ↔ a ∈ TauCeti.hardyMultiplierAlgebra := by
  rw [mem_coanalyticMultiplierAlgebra_iff, star_star]

/-- Fourier characterization of $\overline{H^\infty(\mathbb{T})}$. -/
theorem mem_coanalyticMultiplierAlgebra_iff_fourierCoeff (a : CircleLinf) :
    a ∈ coanalyticMultiplierAlgebra ↔ ∀ n : ℤ, 0 < n → fourierCoeff a n = 0 := by
  rw [mem_coanalyticMultiplierAlgebra_iff, TauCeti.mem_hardyMultiplierAlgebra_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have hneg := h (-n) (by omega)
    rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_star a)) (-n)] at hneg
    erw [TauCeti.fourierCoeff_star] at hneg
    rwa [neg_neg, star_eq_zero] at hneg
  · rw [congrFun (fourierCoeff_congr_ae (Lp.coeFn_star a)) n]
    erw [TauCeti.fourierCoeff_star]
    rw [star_eq_zero]
    exact h (-n) (by omega)

/-- $\bar z$ belongs to $\overline{H^\infty(\mathbb{T})}$. -/
theorem circleZBar_mem_coanalyticMultiplierAlgebra : circleZBar ∈ coanalyticMultiplierAlgebra := by
  rw [mem_coanalyticMultiplierAlgebra_iff, star_circleZBar]
  exact circleZ_mem_hardyMultiplierAlgebra

/-- Multiplication by $b \in \overline{H^\infty(\mathbb{T})}$ preserves
$\overline{H^2_0(\mathbb{T})}$. -/
theorem multiplicationOperator_mem_hardySubmodule_orthogonal {b : CircleLinf}
    (hb : b ∈ coanalyticMultiplierAlgebra) {f : CircleL2} (hf : f ∈ TauCeti.hardySubmoduleᗮ) :
    Lp.multiplicationOperator b f ∈ TauCeti.hardySubmoduleᗮ := by
  rw [Submodule.mem_orthogonal]; intro g hg
  rw [← ContinuousLinearMap.adjoint_inner_left, Lp.adjoint_multiplicationOperator]
  exact TauCeti.hardySubmodule.inner_right_of_mem_orthogonal
    (multiplicationOperator_mem_hardySubmodule ((mem_coanalyticMultiplierAlgebra_iff b).mp hb) hg)
    hf

/-- $b \in L^\infty(\mathbb{T})$ preserves $\overline{H^2_0(\mathbb{T})}$ under multiplication iff
$b \in \overline{H^\infty(\mathbb{T})}$. -/
theorem mapsTo_multiplicationOperator_hardySubmodule_orthogonal_iff (b : CircleLinf) :
    Set.MapsTo (Lp.multiplicationOperator (E := ℂ) b)
      (TauCeti.hardySubmoduleᗮ : Set CircleL2) (TauCeti.hardySubmoduleᗮ : Set CircleL2) ↔
      b ∈ coanalyticMultiplierAlgebra := by
  refine ⟨fun h ↦ ?_, fun hb _ hf ↦ multiplicationOperator_mem_hardySubmodule_orthogonal hb hf⟩
  rw [mem_coanalyticMultiplierAlgebra_iff, TauCeti.mem_hardyMultiplierAlgebra_iff,
    ← TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff]
  intro g hg
  have horth : Lp.multiplicationOperator (star b) g ∈ TauCeti.hardySubmoduleᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro f hf
    rw [← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_right]
    exact TauCeti.hardySubmodule.inner_left_of_mem_orthogonal hg (h hf)
  rwa [Submodule.orthogonal_orthogonal] at horth

/-- Constant-symbol intersection
$H^\infty(\mathbb{T}) \cap \overline{H^\infty(\mathbb{T})} = \mathbb{C}$. -/
theorem mem_hardyMultiplierAlgebra_and_coanalyticMultiplierAlgebra_iff (η : CircleLinf) :
    η ∈ TauCeti.hardyMultiplierAlgebra ∧ η ∈ coanalyticMultiplierAlgebra ↔
      ∃ c : ℂ, η = algebraMap ℂ CircleLinf c := by
  constructor
  · rintro ⟨ha, hc⟩
    have hneg := (TauCeti.mem_hardyMultiplierAlgebra_iff η).mp ha
    have hpos := (mem_coanalyticMultiplierAlgebra_iff_fourierCoeff η).mp hc
    refine ⟨fourierCoeff η 0, linftyToL2_injective ((fourierBasis (T := 1)).repr.injective ?_)⟩
    apply lp.ext; funext n
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_linftyToL2,
      Algebra.algebraMap_eq_smul_one, map_smul, linftyToL2_one, fourierCoeff_l2_smul,
      coe_fourierBasis, TauCeti.fourierCoeff_fourierLp]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp [hneg n hn, hn.ne]
    · simp
    · simp [hpos n hn, hn.ne']
  · rintro ⟨c, rfl⟩
    exact ⟨TauCeti.hardyMultiplierAlgebra.algebraMap_mem c,
      coanalyticMultiplierAlgebra.algebraMap_mem c⟩

/-- Strict coanalytic multiplier space
$\overline{H^\infty_0(\mathbb{T})} = L^\infty(\mathbb{T}) \cap \overline{H^2_0(\mathbb{T})}$. -/
def strictCoanalyticMultiplierSubmodule : Submodule ℂ CircleLinf where
  carrier := {a | ∀ n : ℤ, 0 ≤ n → fourierCoeff a n = 0}
  zero_mem' n _ := by simp [fourierCoeff]
  add_mem' {a b} ha hb n hn := by
    rw [← fourierCoeff_linftyToL2, map_add, fourierCoeff_l2_add, fourierCoeff_linftyToL2,
      fourierCoeff_linftyToL2, ha n hn, hb n hn, add_zero]
  smul_mem' c {a} ha n hn := by
    rw [← fourierCoeff_linftyToL2, map_smul, fourierCoeff_l2_smul, fourierCoeff_linftyToL2,
      ha n hn, mul_zero]

/-- Fourier characterization of $\overline{H^\infty_0(\mathbb{T})}$. -/
theorem mem_strictCoanalyticMultiplierSubmodule_iff (a : CircleLinf) :
    a ∈ strictCoanalyticMultiplierSubmodule ↔ ∀ n : ℤ, 0 ≤ n → fourierCoeff a n = 0 := by rfl

/-- Equivalence $\overline{H^\infty_0} = L^\infty \cap \overline{H^2_0}$ via `linftyToL2`. -/
theorem linftyToL2_mem_hardySubmodule_orthogonal_iff (a : CircleLinf) :
    linftyToL2 a ∈ TauCeti.hardySubmoduleᗮ ↔ a ∈ strictCoanalyticMultiplierSubmodule := by
  rw [TauCeti.mem_hardySubmodule_orthogonal_iff, mem_strictCoanalyticMultiplierSubmodule_iff]
  refine ⟨fun h n hn ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; simpa only [fourierCoeff_linftyToL2] using h k
  · simpa only [fourierCoeff_linftyToL2] using h (k : ℤ) (Nat.cast_nonneg k)

/-- Equivalence $\overline{H^\infty_0} = L^\infty \cap \overline{H^2_0}$ via `MemLp.toLp`. -/
theorem toLp_mem_hardySubmodule_orthogonal_iff (a : CircleLinf) :
    ((Lp.memLp a).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).toLp a ∈ TauCeti.hardySubmoduleᗮ ↔
      a ∈ strictCoanalyticMultiplierSubmodule := by
  rw [← linftyToL2_eq_toLp, linftyToL2_mem_hardySubmodule_orthogonal_iff]

/-- Inclusion $\overline{H^\infty_0(\mathbb{T})} \subseteq \overline{H^\infty(\mathbb{T})}$. -/
theorem strictCoanalyticMultiplierSubmodule_le_coanalyticMultiplierAlgebra :
    strictCoanalyticMultiplierSubmodule ≤ coanalyticMultiplierAlgebra.toSubmodule := fun a ha ↦ by
  rw [Subalgebra.mem_toSubmodule, mem_coanalyticMultiplierAlgebra_iff_fourierCoeff]
  exact fun n hn ↦ ha n hn.le
/-- Every element of $\overline{H^\infty_0}$ lies in $\overline{H^\infty}$. -/
theorem mem_coanalyticMultiplierAlgebra_of_mem_strictCoanalytic {a : CircleLinf}
    (ha : a ∈ strictCoanalyticMultiplierSubmodule) : a ∈ coanalyticMultiplierAlgebra :=
  strictCoanalyticMultiplierSubmodule_le_coanalyticMultiplierAlgebra ha

/-- Invariance of $\overline{H^\infty_0(\mathbb{T})}$ under multiplication by
$\overline{H^\infty(\mathbb{T})}$. -/
theorem mul_mem_strictCoanalyticMultiplierSubmodule {a b : CircleLinf}
    (ha : a ∈ coanalyticMultiplierAlgebra) (hb : b ∈ strictCoanalyticMultiplierSubmodule) :
    a * b ∈ strictCoanalyticMultiplierSubmodule := by
  rw [← linftyToL2_mem_hardySubmodule_orthogonal_iff, ← multiplicationOperator_linftyToL2]
  exact multiplicationOperator_mem_hardySubmodule_orthogonal ha
    ((linftyToL2_mem_hardySubmodule_orthogonal_iff b).mpr hb)

/-- $\bar z$ belongs to $\overline{H^\infty_0(\mathbb{T})}$. -/
theorem circleZBar_mem_strictCoanalyticMultiplierSubmodule :
    circleZBar ∈ strictCoanalyticMultiplierSubmodule := by
  rw [← linftyToL2_mem_hardySubmodule_orthogonal_iff, circleZBar_def, linftyToL2_fourierLp]
  simpa using TauCeti.fourierBasis_mem_hardySubmodule_orthogonal 0

/-- $\bar z b \in \overline{H^\infty_0(\mathbb{T})}$ iff $b \in \overline{H^\infty(\mathbb{T})}$. -/
theorem circleZBar_mul_mem_strictCoanalytic_iff (b : CircleLinf) :
    circleZBar * b ∈ strictCoanalyticMultiplierSubmodule ↔ b ∈ coanalyticMultiplierAlgebra := by
  rw [mem_strictCoanalyticMultiplierSubmodule_iff, mem_coanalyticMultiplierAlgebra_iff_fourierCoeff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have h0 := h (n - 1) (by omega)
    rwa [circleZBar_def, ← Lp.smul_eq_mul, TauCeti.fourierCoeff_fourierLp_smul,
      sub_neg_eq_add, sub_add_cancel] at h0
  · rw [circleZBar_def, ← Lp.smul_eq_mul, TauCeti.fourierCoeff_fourierLp_smul]
    exact h (n - -1) (by omega)

/-- $z a \in \overline{H^\infty(\mathbb{T})}$ iff $a \in \overline{H^\infty_0(\mathbb{T})}$. -/
theorem circleZ_mul_mem_coanalyticMultiplierAlgebra_iff (a : CircleLinf) :
    circleZ * a ∈ coanalyticMultiplierAlgebra ↔ a ∈ strictCoanalyticMultiplierSubmodule := by
  rw [← circleZBar_mul_mem_strictCoanalytic_iff, ← mul_assoc, circleZBar_mul_circleZ, one_mul]

/-! ### Paired operators, kernels, Hankel operators, and nondegenerate pairs -/

/-- The paired operator $S_{a,b} = M_a P^+ + M_b P^-$ on $L^2(\mathbb{T})$. -/
def pairedOp (a b : CircleLinf) : CircleL2 →L[ℂ] CircleL2 :=
  Lp.multiplicationOperator a ∘L hardyProj + Lp.multiplicationOperator b ∘L cohardyProj
/-- Explicit operator-composition definition of `pairedOp`. -/
theorem pairedOp_def (a b : CircleLinf) : pairedOp a b =
    Lp.multiplicationOperator a ∘L hardyProj + Lp.multiplicationOperator b ∘L cohardyProj := by rfl
/-- Pointwise evaluation of `pairedOp`: $S_{a,b} f = a P^+ f + b P^- f$. -/
@[simp, grind =] theorem pairedOp_apply (a b : CircleLinf) (f : CircleL2) : pairedOp a b f =
    Lp.multiplicationOperator a (hardyProj f) + Lp.multiplicationOperator b (cohardyProj f) := by
  rfl
/-- The transposed paired operator $\Sigma_{a,b} = P^+ M_a + P^- M_b$ on $L^2(\mathbb{T})$. -/
def transposedPairedOp (a b : CircleLinf) : CircleL2 →L[ℂ] CircleL2 :=
  hardyProj ∘L Lp.multiplicationOperator a + cohardyProj ∘L Lp.multiplicationOperator b
/-- Explicit operator-composition definition of `transposedPairedOp`. -/
theorem transposedPairedOp_def (a b : CircleLinf) : transposedPairedOp a b =
    hardyProj ∘L Lp.multiplicationOperator a + cohardyProj ∘L Lp.multiplicationOperator b := by rfl
/-- Pointwise evaluation of `transposedPairedOp`: $\Sigma_{a,b} f = P^+(a f) + P^-(b f)$. -/
@[simp, grind =] theorem transposedPairedOp_apply (a b : CircleLinf) (f : CircleL2) :
    transposedPairedOp a b f =
      hardyProj (Lp.multiplicationOperator a f) + cohardyProj (Lp.multiplicationOperator b f) := by
  rfl
/-- `pairedOp` is the circle specialization of `generalPairedOp`. -/
theorem pairedOp_eq_generalPairedOp (a b : CircleLinf) : pairedOp a b =
    generalPairedOp hardyProj cohardyProj
      (Lp.multiplicationOperator a) (Lp.multiplicationOperator b) := by rfl
/-- `transposedPairedOp` is the circle specialization of `generalTransposedPairedOp`. -/
theorem transposedPairedOp_eq_generalTransposedPairedOp (a b : CircleLinf) :
    transposedPairedOp a b = generalTransposedPairedOp hardyProj cohardyProj
      (Lp.multiplicationOperator a) (Lp.multiplicationOperator b) := by rfl

/-- On $h_+ \in H^2(\mathbb{T})$, $S_{a,b} h_+ = a h_+$. -/
theorem pairedOp_eq_of_mem_hardySubmodule (a b : CircleLinf) {h : CircleL2}
    (hh : h ∈ TauCeti.hardySubmodule) : pairedOp a b h = Lp.multiplicationOperator a h := by
  rw [pairedOp_apply, hardyProj_eq_self_iff.mpr hh,
    (mem_hardySubmodule_iff_cohardyProj_eq_zero h).mp hh, map_zero, add_zero]

/-- On $h_- \in \overline{H^2_0(\mathbb{T})}$, $S_{a,b} h_- = b h_-$. -/
theorem pairedOp_eq_of_mem_orthogonal (a b : CircleLinf) {h : CircleL2}
    (hh : h ∈ TauCeti.hardySubmoduleᗮ) : pairedOp a b h = Lp.multiplicationOperator b h := by
  rw [pairedOp_apply, (mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero h).mp hh,
    cohardyProj_eq_self_iff.mpr hh, map_zero, zero_add]

/-- Diagonal paired operator $S_{\eta,\eta} = M_\eta$. -/
@[simp] theorem pairedOp_self (η : CircleLinf) : pairedOp η η = Lp.multiplicationOperator η :=
  generalPairedOp_self hardyProj_add_cohardyProj (Lp.multiplicationOperator η)
/-- Diagonal transposed paired operator $\Sigma_{\eta,\eta} = M_\eta$. -/
@[simp] theorem transposedPairedOp_self (η : CircleLinf) :
    transposedPairedOp η η = Lp.multiplicationOperator η :=
  generalTransposedPairedOp_self hardyProj_add_cohardyProj (Lp.multiplicationOperator η)
/-- $S_{1,1}$ is the identity operator on $L^2(\mathbb{T})$. -/
theorem pairedOp_one_one : pairedOp 1 1 = ContinuousLinearMap.id ℂ CircleL2 := by
  rw [pairedOp_self, ← map_one (algebraMap ℂ CircleLinf), Lp.multiplicationOperator_algebraMap,
    one_smul]
/-- $S_{0,0} = 0$. -/
theorem pairedOp_zero_zero : pairedOp 0 0 = 0 := by
  rw [pairedOp_self, Lp.multiplicationOperator_zero]

/-- The paired kernel $\ker_{a,b} = \ker S_{a,b} \subseteq L^2(\mathbb{T})$. -/
def pairedKernel (a b : CircleLinf) : Submodule ℂ CircleL2 :=
  LinearMap.ker (pairedOp a b : CircleL2 →ₗ[ℂ] CircleL2)
/-- Explicit definition of `pairedKernel`. -/
theorem pairedKernel_def (a b : CircleLinf) :
    pairedKernel a b = LinearMap.ker (pairedOp a b : CircleL2 →ₗ[ℂ] CircleL2) := by rfl
/-- Membership in `pairedKernel` written via `pairedOp`. -/
theorem mem_pairedKernel_iff_pairedOp (a b : CircleLinf) (f : CircleL2) :
    f ∈ pairedKernel a b ↔ pairedOp a b f = 0 := by rfl
/-- Membership in `pairedKernel`: $f \in \ker_{a,b} \iff a P^+ f + b P^- f = 0$. -/
@[simp, grind =] theorem mem_pairedKernel_iff (a b : CircleLinf) (f : CircleL2) :
    f ∈ pairedKernel a b ↔
      Lp.multiplicationOperator a (hardyProj f) + Lp.multiplicationOperator b (cohardyProj f) =
        0 := by rfl

/-- Positive projected paired kernel $\ker^+_{a,b} = P^+(\ker_{a,b}) \subseteq L^2(\mathbb{T})$. -/
def pairedKernelPlus (a b : CircleLinf) : Submodule ℂ CircleL2 :=
  (pairedKernel a b).map hardyProj.toLinearMap
/-- Explicit definition of `pairedKernelPlus`. -/
theorem pairedKernelPlus_def (a b : CircleLinf) :
    pairedKernelPlus a b = (pairedKernel a b).map hardyProj.toLinearMap := by rfl
/-- Membership characterization for $\ker^+_{a,b}$. -/
@[simp, grind =] theorem mem_pairedKernelPlus_iff (a b : CircleLinf) (g : CircleL2) :
    g ∈ pairedKernelPlus a b ↔ ∃ f : CircleL2,
      Lp.multiplicationOperator a (hardyProj f) + Lp.multiplicationOperator b (cohardyProj f) = 0 ∧
        hardyProj f = g := by
  simp only [pairedKernelPlus_def, Submodule.mem_map, mem_pairedKernel_iff,
    ContinuousLinearMap.coe_coe]

/-- Negative projected paired kernel $\ker^-_{a,b} = P^-(\ker_{a,b}) \subseteq L^2(\mathbb{T})$. -/
def pairedKernelMinus (a b : CircleLinf) : Submodule ℂ CircleL2 :=
  (pairedKernel a b).map cohardyProj.toLinearMap
/-- Explicit definition of `pairedKernelMinus`. -/
theorem pairedKernelMinus_def (a b : CircleLinf) :
    pairedKernelMinus a b = (pairedKernel a b).map cohardyProj.toLinearMap := by rfl
/-- Membership characterization for $\ker^-_{a,b}$. -/
@[simp, grind =] theorem mem_pairedKernelMinus_iff (a b : CircleLinf) (g : CircleL2) :
    g ∈ pairedKernelMinus a b ↔ ∃ f : CircleL2,
      Lp.multiplicationOperator a (hardyProj f) + Lp.multiplicationOperator b (cohardyProj f) = 0 ∧
        cohardyProj f = g := by
  simp only [pairedKernelMinus_def, Submodule.mem_map, mem_pairedKernel_iff,
    ContinuousLinearMap.coe_coe]

/-- The adjoint paired kernel $\ker^*_{a,b} = \ker(S_{a,b}^*) \subseteq L^2(\mathbb{T})$. -/
def pairedAdjointKernel (a b : CircleLinf) : Submodule ℂ CircleL2 :=
  LinearMap.ker (ContinuousLinearMap.adjoint (pairedOp a b) : CircleL2 →ₗ[ℂ] CircleL2)
/-- Explicit definition of `pairedAdjointKernel`. -/
theorem pairedAdjointKernel_def (a b : CircleLinf) : pairedAdjointKernel a b =
    LinearMap.ker (ContinuousLinearMap.adjoint (pairedOp a b) : CircleL2 →ₗ[ℂ] CircleL2) := by rfl

/-- Ambient Hankel operator $H_\eta = P^- M_\eta P^+$ on $L^2(\mathbb{T})$. -/
def ambientHankel (η : CircleLinf) : CircleL2 →L[ℂ] CircleL2 :=
  cohardyProj ∘L Lp.multiplicationOperator η ∘L hardyProj
/-- Explicit definition of `ambientHankel`. -/
theorem ambientHankel_def (η : CircleLinf) :
    ambientHankel η = cohardyProj ∘L Lp.multiplicationOperator η ∘L hardyProj := by rfl
/-- Pointwise evaluation of `ambientHankel`. -/
theorem ambientHankel_apply (η : CircleLinf) (f : CircleL2) :
    ambientHankel η f = cohardyProj (Lp.multiplicationOperator η (hardyProj f)) := by rfl

/-- Ambient dual Hankel operator $\tilde H_\eta = P^+ M_\eta P^-$ on $L^2(\mathbb{T})$. -/
def ambientDualHankel (η : CircleLinf) : CircleL2 →L[ℂ] CircleL2 :=
  hardyProj ∘L Lp.multiplicationOperator η ∘L cohardyProj
/-- Explicit definition of `ambientDualHankel`. -/
theorem ambientDualHankel_def (η : CircleLinf) :
    ambientDualHankel η = hardyProj ∘L Lp.multiplicationOperator η ∘L cohardyProj := by rfl
/-- Pointwise evaluation of `ambientDualHankel`. -/
theorem ambientDualHankel_apply (η : CircleLinf) (f : CircleL2) :
    ambientDualHankel η f = hardyProj (Lp.multiplicationOperator η (cohardyProj f)) := by rfl

/-- Restricted dual Hankel operator
$\tilde H_\eta = P^+ M_\eta|_{\overline{H^2_0}} : \overline{H^2_0} \to H^2$. -/
def restrictedDualHankel (η : CircleLinf) : ↥TauCeti.hardySubmoduleᗮ →L[ℂ] TauCeti.HardySpace :=
  TauCeti.hardySubmodule.orthogonalProjectionOnto ∘L
    Lp.multiplicationOperator η ∘L TauCeti.hardySubmoduleᗮ.subtypeL
/-- Explicit definition of `restrictedDualHankel`. -/
theorem restrictedDualHankel_def (η : CircleLinf) : restrictedDualHankel η =
    TauCeti.hardySubmodule.orthogonalProjectionOnto ∘L
      Lp.multiplicationOperator η ∘L TauCeti.hardySubmoduleᗮ.subtypeL := by rfl
/-- Ambient embedding of `restrictedDualHankel` into $L^2(\mathbb{T})$. -/
theorem coe_restrictedDualHankel_apply (η : CircleLinf) (h : ↥TauCeti.hardySubmoduleᗮ) :
    (restrictedDualHankel η h : CircleL2) = hardyProj (Lp.multiplicationOperator η h) := by rfl

/-- Coanalytic Toeplitz compression $P^- M_b|_{\overline{H^2_0}}$ on $\overline{H^2_0}$. -/
def coToeplitz (b : CircleLinf) : ↥TauCeti.hardySubmoduleᗮ →L[ℂ] ↥TauCeti.hardySubmoduleᗮ :=
  TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ∘L
    Lp.multiplicationOperator b ∘L TauCeti.hardySubmoduleᗮ.subtypeL
/-- Explicit definition of `coToeplitz`. -/
theorem coToeplitz_def (b : CircleLinf) : coToeplitz b =
    TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ∘L
      Lp.multiplicationOperator b ∘L TauCeti.hardySubmoduleᗮ.subtypeL := by rfl
/-- Ambient embedding of `coToeplitz` into $L^2(\mathbb{T})$. -/
theorem coe_coToeplitz_apply (b : CircleLinf) (h : ↥TauCeti.hardySubmoduleᗮ) :
    (coToeplitz b h : CircleL2) = cohardyProj (Lp.multiplicationOperator b h) := by rfl

/-- `ambientHankel` factors through `TauCeti.hankel`. -/
theorem ambientHankel_eq_subtypeL_comp (η : CircleLinf) : ambientHankel η =
    TauCeti.hardySubmoduleᗮ.subtypeL ∘L TauCeti.hankel η ∘L
      TauCeti.hardySubmodule.orthogonalProjectionOnto := by
  ext f : 1; rw [ambientHankel_def, TauCeti.hankel_apply]; rfl
/-- `ambientDualHankel` factors through `restrictedDualHankel`. -/
theorem ambientDualHankel_eq_subtypeL_comp (η : CircleLinf) : ambientDualHankel η =
    TauCeti.hardySubmodule.subtypeL ∘L restrictedDualHankel η ∘L
      TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto := by ext f : 1; rfl

/-- `ambientHankel η f = 0` iff `TauCeti.hankel η` vanishes on $P^+ f$. -/
theorem ambientHankel_apply_eq_zero_iff (η : CircleLinf) (f : CircleL2) : ambientHankel η f = 0 ↔
    TauCeti.hankel η (TauCeti.hardySubmodule.orthogonalProjectionOnto f) = 0 := by
  rw [ambientHankel_eq_subtypeL_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.coe_eq_zero]
/-- `ambientDualHankel η f = 0` iff `restrictedDualHankel η` vanishes on $P^- f$. -/
theorem ambientDualHankel_apply_eq_zero_iff (η : CircleLinf) (f : CircleL2) :
    ambientDualHankel η f = 0 ↔
      restrictedDualHankel η (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f) = 0 := by
  rw [ambientDualHankel_eq_subtypeL_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.coe_eq_zero]

/-- `ambientHankel η` vanishes iff $\eta \in H^\infty(\mathbb{T})$. -/
theorem ambientHankel_eq_zero_iff (η : CircleLinf) :
    ambientHankel η = 0 ↔ η ∈ TauCeti.hardyMultiplierAlgebra := by
  rw [TauCeti.mem_hardyMultiplierAlgebra_iff, ← TauCeti.hankel_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [ambientHankel_eq_subtypeL_comp, h, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]⟩
  ext g : 1; have hf := DFunLike.congr_fun h (g : CircleL2)
  rwa [ambientHankel_eq_subtypeL_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    zero_apply, Submodule.subtypeL_apply, Submodule.coe_eq_zero] at hf

/-- `restrictedDualHankel η` vanishes iff $\eta \in \overline{H^\infty(\mathbb{T})}$. -/
theorem restrictedDualHankel_eq_zero_iff (η : CircleLinf) :
    restrictedDualHankel η = 0 ↔ η ∈ coanalyticMultiplierAlgebra := by
  rw [← mapsTo_multiplicationOperator_hardySubmodule_orthogonal_iff]
  refine ⟨fun h f hf ↦ ?_, fun h ↦ ?_⟩
  · have hf0 := DFunLike.congr_fun h ⟨f, hf⟩
    rwa [restrictedDualHankel_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, zero_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff] at hf0
  · ext f : 1
    rw [restrictedDualHankel_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, zero_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact h f.property

/-- `ambientDualHankel η` vanishes iff $\eta \in \overline{H^\infty(\mathbb{T})}$. -/
theorem ambientDualHankel_eq_zero_iff (η : CircleLinf) :
    ambientDualHankel η = 0 ↔ η ∈ coanalyticMultiplierAlgebra := by
  rw [← restrictedDualHankel_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [ambientDualHankel_eq_subtypeL_comp, h, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]⟩
  ext g : 1; have hf := DFunLike.congr_fun h (g : CircleL2)
  rwa [ambientDualHankel_eq_subtypeL_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    zero_apply, Submodule.subtypeL_apply, Submodule.coe_eq_zero] at hf

/-- Internal orthogonal direct sum
$\ker H_\eta|_{H^2} \oplus \ker \tilde H_\eta|_{\overline{H^2_0}} \subseteq L^2(\mathbb{T})$. -/
def hankelKerSum (η : CircleLinf) : Submodule ℂ CircleL2 :=
  (LinearMap.ker (TauCeti.hankel η : TauCeti.HardySpace →ₗ[ℂ] ↥TauCeti.hardySubmoduleᗮ)).map
      TauCeti.hardySubmodule.subtypeL.toLinearMap ⊔
    (LinearMap.ker
        (restrictedDualHankel η : ↥TauCeti.hardySubmoduleᗮ →ₗ[ℂ] TauCeti.HardySpace)).map
      TauCeti.hardySubmoduleᗮ.subtypeL.toLinearMap

/-- Explicit definition of `hankelKerSum`. -/
theorem hankelKerSum_def (η : CircleLinf) : hankelKerSum η =
    (LinearMap.ker (TauCeti.hankel η : TauCeti.HardySpace →ₗ[ℂ] ↥TauCeti.hardySubmoduleᗮ)).map
        TauCeti.hardySubmodule.subtypeL.toLinearMap ⊔
      (LinearMap.ker
          (restrictedDualHankel η : ↥TauCeti.hardySubmoduleᗮ →ₗ[ℂ] TauCeti.HardySpace)).map
        TauCeti.hardySubmoduleᗮ.subtypeL.toLinearMap := by rfl

/-- The two restricted-kernel summands of `hankelKerSum` are disjoint. -/
theorem disjoint_hankelKerSum_summands (η : CircleLinf) :
    Disjoint
      ((LinearMap.ker (TauCeti.hankel η : TauCeti.HardySpace →ₗ[ℂ] ↥TauCeti.hardySubmoduleᗮ)).map
        TauCeti.hardySubmodule.subtypeL.toLinearMap)
      ((LinearMap.ker
          (restrictedDualHankel η : ↥TauCeti.hardySubmoduleᗮ →ₗ[ℂ] TauCeti.HardySpace)).map
        TauCeti.hardySubmoduleᗮ.subtypeL.toLinearMap) := by
  rw [Submodule.disjoint_def]; rintro x ⟨u, -, rfl⟩ ⟨v, -, hv⟩
  exact eq_zero_of_mem_hardySubmodule_of_mem_orthogonal u.property (hv ▸ v.property)

/-- Membership in `hankelKerSum` via the restricted Hankel operators on $H^2$ and
$\overline{H^2_0}$. -/
theorem mem_hankelKerSum_iff_restricted (η : CircleLinf) (f : CircleL2) :
    f ∈ hankelKerSum η ↔
      TauCeti.hankel η (TauCeti.hardySubmodule.orthogonalProjectionOnto f) = 0 ∧
        restrictedDualHankel η (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f) = 0 := by
  rw [hankelKerSum_def, Submodule.mem_sup]
  refine ⟨?_, fun ⟨hu, hv⟩ ↦
    ⟨hardyProj f, ⟨TauCeti.hardySubmodule.orthogonalProjectionOnto f, hu, rfl⟩,
      cohardyProj f, ⟨TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f, hv, rfl⟩,
      hardyProj_apply_add_cohardyProj_apply f⟩⟩
  rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  simp only [ContinuousLinearMap.coe_coe, Submodule.subtypeL_apply]
  rw [show TauCeti.hardySubmodule.orthogonalProjectionOnto ((u : CircleL2) + (v : CircleL2)) = u
      from Subtype.ext (hardyProj_add_eq_left u.property v.property),
    show TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ((u : CircleL2) + (v : CircleL2)) = v
      from Subtype.ext (cohardyProj_add_eq_right u.property v.property)]
  exact ⟨hu, hv⟩

/-- Membership in `hankelKerSum` iff both ambient Hankel operators vanish at $f$. -/
@[simp, grind =] theorem mem_hankelKerSum_iff (η : CircleLinf) (f : CircleL2) :
    f ∈ hankelKerSum η ↔ ambientHankel η f = 0 ∧ ambientDualHankel η f = 0 := by
  rw [mem_hankelKerSum_iff_restricted, ambientHankel_apply_eq_zero_iff,
    ambientDualHankel_apply_eq_zero_iff]

/-- Membership in `hankelKerSum` iff $P^+ f \in \ker H_\eta$ and $P^- f \in \ker \tilde H_\eta$. -/
theorem mem_hankelKerSum_iff_proj_mem_ker (η : CircleLinf) (f : CircleL2) :
    f ∈ hankelKerSum η ↔
      hardyProj f ∈ LinearMap.ker (ambientHankel η : CircleL2 →ₗ[ℂ] CircleL2) ∧
        cohardyProj f ∈ LinearMap.ker (ambientDualHankel η : CircleL2 →ₗ[ℂ] CircleL2) := by
  rw [mem_hankelKerSum_iff, LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, ambientHankel_apply, ambientHankel_apply, hardyProj_hardyProj,
    ambientDualHankel_apply, ambientDualHankel_apply, cohardyProj_cohardyProj]

/-- Membership in `hankelKerSum` iff $\eta P^+ f \in H^2$ and $\eta P^- f \in \overline{H^2_0}$. -/
theorem mem_hankelKerSum_iff_mem_submodules (η : CircleLinf) (f : CircleL2) :
    f ∈ hankelKerSum η ↔
      Lp.multiplicationOperator η (hardyProj f) ∈ TauCeti.hardySubmodule ∧
        Lp.multiplicationOperator η (cohardyProj f) ∈ TauCeti.hardySubmoduleᗮ := by
  rw [mem_hankelKerSum_iff, ambientHankel_apply, ambientDualHankel_apply,
    ← mem_hardySubmodule_iff_cohardyProj_eq_zero,
    ← mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero]

/-- $H_\eta f = \tilde H_\eta f$ holds iff $f \in \ker H_\eta \oplus \ker \tilde H_\eta$. -/
theorem ambientHankel_apply_eq_ambientDualHankel_apply_iff (η : CircleLinf) (f : CircleL2) :
    ambientHankel η f = ambientDualHankel η f ↔ f ∈ hankelKerSum η := by
  rw [mem_hankelKerSum_iff]; refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hz := eq_zero_of_mem_hardySubmodule_of_mem_orthogonal
    (h.symm ▸ hardyProj_mem _) (cohardyProj_mem _)
  exact ⟨hz, h.symm.trans hz⟩

/-- Composition formula for $S_{a,b} S_{\tilde a,\tilde b}$ with Hankel defect term. -/
theorem pairedOp_comp_pairedOp (a b a' b' : CircleLinf) :
    pairedOp a b ∘L pairedOp a' b' = pairedOp (a * a') (b * b') +
      Lp.multiplicationOperator (a - b) ∘L (ambientDualHankel b' - ambientHankel a') := by
  ext f : 1
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, pairedOp_apply,
    ambientDualHankel_apply, ambientHankel_apply, map_add, multiplicationOperator_sub, map_sub]
  rw [hardyProj_apply_eq_sub (Lp.multiplicationOperator a' (hardyProj f)),
    cohardyProj_apply_eq_sub (Lp.multiplicationOperator b' (cohardyProj f))]
  simp only [map_sub, ← ContinuousLinearMap.comp_apply (Lp.multiplicationOperator _)
    (Lp.multiplicationOperator _), Lp.multiplicationOperator_comp_multiplicationOperator]; abel

/-- Composition formula for $\Sigma_{a,b} \Sigma_{\tilde a,\tilde b}$ with Hankel defect term. -/
theorem transposedPairedOp_comp_transposedPairedOp (a b a' b' : CircleLinf) :
    transposedPairedOp a b ∘L transposedPairedOp a' b' = transposedPairedOp (a * a') (b * b') +
      (ambientHankel b - ambientDualHankel a) ∘L Lp.multiplicationOperator (a' - b') := by
  ext f : 1
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, transposedPairedOp_apply,
    ambientHankel_apply, ambientDualHankel_apply, multiplicationOperator_sub, map_add, map_sub]
  have h1 : hardyProj (Lp.multiplicationOperator a (hardyProj (Lp.multiplicationOperator a' f))) =
      hardyProj (Lp.multiplicationOperator (a * a') f) -
        hardyProj (Lp.multiplicationOperator a (cohardyProj (Lp.multiplicationOperator a' f))) := by
    rw [hardyProj_apply_eq_sub (Lp.multiplicationOperator a' f), map_sub, map_sub,
      ← ContinuousLinearMap.comp_apply (Lp.multiplicationOperator a)
        (Lp.multiplicationOperator a'), Lp.multiplicationOperator_comp_multiplicationOperator]
  have h2 :
      cohardyProj (Lp.multiplicationOperator b (cohardyProj (Lp.multiplicationOperator b' f))) =
        cohardyProj (Lp.multiplicationOperator (b * b') f) -
          cohardyProj
            (Lp.multiplicationOperator b (hardyProj (Lp.multiplicationOperator b' f))) := by
    rw [cohardyProj_apply_eq_sub (Lp.multiplicationOperator b' f), map_sub, map_sub,
      ← ContinuousLinearMap.comp_apply (Lp.multiplicationOperator b)
        (Lp.multiplicationOperator b'), Lp.multiplicationOperator_comp_multiplicationOperator]
  rw [h1, h2]; abel

/-- A pair $\{a, b\} \subseteq L^\infty(\mathbb{T})$ is *nondegenerate* if $a$, $b$, and $a - b$
are all nonzero almost everywhere on $\mathbb{T}$. -/
def IsNondegeneratePair (a b : CircleLinf) : Prop :=
  (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (a - b) t ≠ 0)
/-- Explicit definition of `IsNondegeneratePair`. -/
theorem isNondegeneratePair_def (a b : CircleLinf) : IsNondegeneratePair a b ↔
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (a - b) t ≠ 0) := by rfl
/-- Unfolding characterization of `IsNondegeneratePair`. -/
@[simp, grind =] theorem isNondegeneratePair_iff (a b : CircleLinf) : IsNondegeneratePair a b ↔
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (a - b) t ≠ 0) := by rfl

/-- Equivalent characterization of `IsNondegeneratePair` with $a(t) \ne b(t)$ a.e. -/
theorem isNondegeneratePair_iff_ae_ne (a b : CircleLinf) : IsNondegeneratePair a b ↔
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, Lp.coeFn_sub a b] with t ht hsub; rwa [hsub, Pi.sub_apply, sub_ne_zero] at ht
  · filter_upwards [h, Lp.coeFn_sub a b] with t ht hsub; rwa [hsub, Pi.sub_apply, sub_ne_zero]

/-- First a.e.-nonzero projection of `IsNondegeneratePair`. -/
theorem IsNondegeneratePair.ae_left_ne_zero {a b : CircleLinf} (h : IsNondegeneratePair a b) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0 := h.1
/-- Second a.e.-nonzero projection of `IsNondegeneratePair`. -/
theorem IsNondegeneratePair.ae_right_ne_zero {a b : CircleLinf} (h : IsNondegeneratePair a b) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0 := h.2.1
/-- Difference a.e.-nonzero projection of `IsNondegeneratePair`. -/
theorem IsNondegeneratePair.ae_sub_ne_zero {a b : CircleLinf} (h : IsNondegeneratePair a b) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (a - b) t ≠ 0 := h.2.2
/-- Symmetry of `IsNondegeneratePair`. -/
theorem IsNondegeneratePair.symm {a b : CircleLinf} (h : IsNondegeneratePair a b) :
    IsNondegeneratePair b a := by
  rw [isNondegeneratePair_iff_ae_ne] at h ⊢; exact ⟨h.2.1, h.1, h.2.2.mono fun _ ht ↦ ht.symm⟩

/-- Complex conjugation preserves `IsNondegeneratePair`. -/
theorem IsNondegeneratePair.star {a b : CircleLinf} (h : IsNondegeneratePair a b) :
    IsNondegeneratePair (star a) (star b) := by
  rw [isNondegeneratePair_iff_ae_ne] at h ⊢; refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.1, Lp.coeFn_star a] with t ht hs; rwa [hs, Pi.star_apply, star_ne_zero]
  · filter_upwards [h.2.1, Lp.coeFn_star b] with t ht hs; rwa [hs, Pi.star_apply, star_ne_zero]
  · filter_upwards [h.2.2, Lp.coeFn_star a, Lp.coeFn_star b] with t ht ha hb
    rwa [ha, hb, Pi.star_apply, Pi.star_apply, ne_eq, star_inj]

/-- An almost-everywhere nonzero $L^\infty(\mathbb{T})$ symbol is nonzero in $L^\infty$. -/
theorem ne_zero_of_ae_ne_zero {c : CircleLinf}
    (hc : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), c t ≠ 0) : c ≠ 0 := by
  rintro rfl; obtain ⟨t, hne, heq⟩ := (hc.and (Lp.coeFn_zero ℂ ∞ μT)).exists; exact hne heq

/-- For a nondegenerate pair $\{a, b\}$, $a \ne 0$. -/
theorem IsNondegeneratePair.left_ne_zero {a b : CircleLinf} (h : IsNondegeneratePair a b) :
    a ≠ 0 := ne_zero_of_ae_ne_zero h.1
/-- For a nondegenerate pair $\{a, b\}$, $b \ne 0$. -/
theorem IsNondegeneratePair.right_ne_zero {a b : CircleLinf} (h : IsNondegeneratePair a b) :
    b ≠ 0 := ne_zero_of_ae_ne_zero h.2.1
/-- For a nondegenerate pair $\{a, b\}$, $a - b \ne 0$. -/
theorem IsNondegeneratePair.sub_ne_zero {a b : CircleLinf} (h : IsNondegeneratePair a b) :
    a - b ≠ 0 := ne_zero_of_ae_ne_zero h.2.2

/-- Every invertible symbol in $L^\infty(\mathbb{T})$ is nonzero almost everywhere. -/
theorem ae_ne_zero_of_isUnit {c : CircleLinf} (hc : IsUnit c) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), c t ≠ 0 := by
  obtain ⟨u, rfl⟩ := hc; have hmul : (u : CircleLinf) * ↑u⁻¹ = 1 := Units.mul_inv u
  filter_upwards [Lp.coeFn_mul (u : CircleLinf) ↑u⁻¹, Lp.coeFn_one (E := ℂ) (μ := μT)]
    with t hm h1 h0
  rw [hmul, h1, Pi.one_apply, Pi.mul_apply, h0, zero_mul] at hm; exact one_ne_zero hm

/-- Multiplication on $L^2(\mathbb{T})$ by an a.e.-nonzero symbol $c \in L^\infty$ has trivial
kernel. -/
theorem multiplicationOperator_eq_zero_iff_of_ae_ne_zero {c : CircleLinf}
    (hc : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), c t ≠ 0) (f : CircleL2) :
    Lp.multiplicationOperator c f = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, by rintro rfl; exact map_zero _⟩
  rw [Lp.eq_zero_iff_ae_eq_zero] at hf ⊢
  filter_upwards [hc, Lp.multiplicationOperator_ae c f, hf] with t hct hmul h0
  rw [hmul, smul_eq_mul] at h0; exact (mul_eq_zero.mp h0).resolve_left hct

/-- Multiplication on $L^2(\mathbb{T})$ by an a.e.-nonzero symbol $c \in L^\infty$ is injective. -/
theorem multiplicationOperator_injective_of_ae_ne_zero {c : CircleLinf}
    (hc : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), c t ≠ 0) :
    Function.Injective (Lp.multiplicationOperator (E := ℂ) c) := fun f g hfg ↦
  sub_eq_zero.mp <| (multiplicationOperator_eq_zero_iff_of_ae_ne_zero hc (f - g)).mp <| by
    rw [map_sub, sub_eq_zero.mpr hfg]

/-- Non-vacuity witness: $\{1, z\}$ is a nondegenerate pair in $L^\infty(\mathbb{T})$. -/
theorem isNondegeneratePair_one_circleZ : IsNondegeneratePair 1 circleZ := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht
    rw [ht, Pi.one_apply]; exact one_ne_zero
  · filter_upwards [ae_norm_circleZ] with t ht; exact norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero)
  · set h : TauCeti.HardySpace := TauCeti.hardyBasis 0 - TauCeti.hardyBasis 1
    have hh_ne : h ≠ 0 := fun h0 ↦ by
      have hi : ⟪TauCeti.hardyBasis 0, h⟫_ℂ = 0 := by rw [h0, inner_zero_right]
      rw [inner_sub_right, orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal 0 0,
        orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal 0 1, ite_eq_left rfl,
        ite_eq_right Nat.zero_ne_one, sub_zero] at hi
      exact one_ne_zero hi
    have hcoe : (h : CircleL2) = linftyToL2 (1 - circleZ) := by
      rw [map_sub, linftyToL2_one, circleZ_def, linftyToL2_fourierLp, Submodule.coe_sub,
        TauCeti.coe_hardyBasis, TauCeti.coe_hardyBasis, Nat.cast_zero, Nat.cast_one]
    filter_upwards [TauCeti.HardySpace.ae_ne_zero hh_ne, coeFn_linftyToL2 (1 - circleZ)]
      with t ht hlinf
    rwa [hcoe, hlinf] at ht

/-- Negative witness: no equal pair $\{a, a\}$ is nondegenerate. -/
theorem not_isNondegeneratePair_self (a : CircleLinf) : ¬ IsNondegeneratePair a a :=
  fun h ↦ h.sub_ne_zero (sub_self a)

/-! ### $2 \times 2$ block matrix representation of $S_{a,b}$ on $H^2 \oplus \overline{H^2_0}$ -/

/-- The $(1, 1)$ block of $S_{a,b}$ on $H^2(\mathbb{T})$ is the Toeplitz operator $T_a$. -/
theorem pairedOp_block11 (a b : CircleLinf) :
    TauCeti.hardySubmodule.orthogonalProjectionOnto ∘L pairedOp a b ∘L
      TauCeti.hardySubmodule.subtypeL = TauCeti.toeplitz a := by
  ext h : 2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    pairedOp_eq_of_mem_hardySubmodule a b h.property, Submodule.coe_orthogonalProjectionOnto_apply,
    TauCeti.coe_toeplitz_apply, Lp.multiplicationOperator_apply]

/-- The $(1, 2)$ block of $S_{a,b}$ from $\overline{H^2_0}$ to $H^2$ is `restrictedDualHankel b`. -/
theorem pairedOp_block12 (a b : CircleLinf) :
    TauCeti.hardySubmodule.orthogonalProjectionOnto ∘L pairedOp a b ∘L
      TauCeti.hardySubmoduleᗮ.subtypeL = restrictedDualHankel b := by
  ext h : 2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    pairedOp_eq_of_mem_orthogonal a b h.property, Submodule.coe_orthogonalProjectionOnto_apply,
    coe_restrictedDualHankel_apply, hardyProj_def]

/-- The $(2, 1)$ block of $S_{a,b}$ from $H^2$ to $\overline{H^2_0}$ is `TauCeti.hankel a`. -/
theorem pairedOp_block21 (a b : CircleLinf) :
    TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ∘L pairedOp a b ∘L
      TauCeti.hardySubmodule.subtypeL = TauCeti.hankel a := by
  ext h : 2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    pairedOp_eq_of_mem_hardySubmodule a b h.property, Submodule.coe_orthogonalProjectionOnto_apply,
    TauCeti.hankel_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply]

/-- The $(2, 2)$ block of $S_{a,b}$ on $\overline{H^2_0}$ compresses multiplication by $b$. -/
theorem pairedOp_block22 (a b : CircleLinf) :
    TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ∘L pairedOp a b ∘L
      TauCeti.hardySubmoduleᗮ.subtypeL =
      TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator b ∘L TauCeti.hardySubmoduleᗮ.subtypeL := by
  ext h : 2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    pairedOp_eq_of_mem_orthogonal a b h.property, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

/-- Equivalent form of `pairedOp_block22` written via `coToeplitz b`. -/
theorem pairedOp_block22_eq_coToeplitz (a b : CircleLinf) :
    TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto ∘L pairedOp a b ∘L
      TauCeti.hardySubmoduleᗮ.subtypeL = coToeplitz b := by rw [pairedOp_block22, coToeplitz_def]

/-- Reconstruction of $S_{a,b} f$ from its $2 \times 2$ Toeplitz–Hankel block action. -/
theorem pairedOp_eq_block_sum (a b : CircleLinf) (f : CircleL2) :
    pairedOp a b f =
      ((TauCeti.toeplitz a (TauCeti.hardySubmodule.orthogonalProjectionOnto f) +
          restrictedDualHankel b (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f) :
          TauCeti.HardySpace) : CircleL2) +
      ((TauCeti.hankel a (TauCeti.hardySubmodule.orthogonalProjectionOnto f) +
          coToeplitz b (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f) :
          ↥TauCeti.hardySubmoduleᗮ) : CircleL2) := by
  have hpos : TauCeti.hardySubmodule.orthogonalProjectionOnto (pairedOp a b f) =
      TauCeti.toeplitz a (TauCeti.hardySubmodule.orthogonalProjectionOnto f) +
        restrictedDualHankel b (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f) := by
    conv_lhs => rw [← hardyProj_apply_add_cohardyProj_apply f, map_add, map_add]
    rw [← pairedOp_block11 a b, ← pairedOp_block12 a b]; rfl
  have hneg : TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto (pairedOp a b f) =
      TauCeti.hankel a (TauCeti.hardySubmodule.orthogonalProjectionOnto f) +
        coToeplitz b (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f) := by
    conv_lhs => rw [← hardyProj_apply_add_cohardyProj_apply f, map_add, map_add]
    rw [← pairedOp_block21 a b, ← pairedOp_block22_eq_coToeplitz a b]; rfl
  rw [← hpos, ← hneg]; exact (hardyProj_apply_add_cohardyProj_apply (pairedOp a b f)).symm

/-- On bounded analytic vectors $g \in H^\infty(\mathbb{T})$, the $(1, 1)$ compression splits into
$a_+ g + P^+(a_- g)$. -/
theorem toeplitz_linftyToL2_eq_add_hardyProj_cohardyProj (a : CircleLinf) {g : CircleLinf}
    (hg : g ∈ TauCeti.hardyMultiplierAlgebra) :
    (TauCeti.toeplitz a ⟨linftyToL2 g, (linftyToL2_mem_hardySubmodule_iff g).mpr hg⟩ : CircleL2) =
      Lp.multiplicationOperator g (hardyProj (linftyToL2 a)) +
        hardyProj (Lp.multiplicationOperator g (cohardyProj (linftyToL2 a))) := by
  rw [TauCeti.coe_toeplitz_apply, Submodule.coe_mk, ← Lp.multiplicationOperator_apply,
    multiplicationOperator_linftyToL2, mul_comm a g, ← multiplicationOperator_linftyToL2,
    ← hardyProj_def]
  conv_lhs => rw [← hardyProj_apply_add_cohardyProj_apply (linftyToL2 a)]
  rw [map_add, map_add, hardyProj_eq_self_iff.mpr
    (multiplicationOperator_mem_hardySubmodule hg (hardyProj_mem (linftyToL2 a)))]

/-! ### Circle conjugation of projections, adjoints, and symmetry of paired operators -/

/-- For $g \in H^2(\mathbb{T})$, $\bar z \bar g \in \overline{H^2_0(\mathbb{T})}$. -/
theorem multiplicationOperator_circleZBar_star_mem_orthogonal {g : CircleL2}
    (hg : g ∈ TauCeti.hardySubmodule) :
    Lp.multiplicationOperator circleZBar (star g) ∈ TauCeti.hardySubmoduleᗮ := by
  rw [TauCeti.mem_hardySubmodule_orthogonal_iff]; intro n
  rw [circleZBar_def, Lp.multiplicationOperator_apply, TauCeti.fourierCoeff_fourierLp_smul,
    congrFun (fourierCoeff_congr_ae (Lp.coeFn_star g)) _]
  erw [TauCeti.fourierCoeff_star]
  rw [(TauCeti.mem_hardySubmodule_iff g).mp hg _ (by omega), star_zero]

/-- For $g \in \overline{H^2_0(\mathbb{T})}$, $\bar z \bar g \in H^2(\mathbb{T})$. -/
theorem multiplicationOperator_circleZBar_star_mem_hardy {g : CircleL2}
    (hg : g ∈ TauCeti.hardySubmoduleᗮ) :
    Lp.multiplicationOperator circleZBar (star g) ∈ TauCeti.hardySubmodule := by
  rw [TauCeti.mem_hardySubmodule_iff]; intro n hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(n - -1))
  rw [circleZBar_def, Lp.multiplicationOperator_apply, TauCeti.fourierCoeff_fourierLp_smul,
    congrFun (fourierCoeff_congr_ae (Lp.coeFn_star g)) _]
  erw [TauCeti.fourierCoeff_star]
  rw [hk, (TauCeti.mem_hardySubmodule_orthogonal_iff g).mp hg k, star_zero]

/-- Intertwining formula $P^+(\bar z \bar f) = \bar z \overline{P^- f}$ on $L^2(\mathbb{T})$. -/
theorem hardyProj_circleZBar_star (f : CircleL2) :
    hardyProj (Lp.multiplicationOperator circleZBar (star f)) =
      Lp.multiplicationOperator circleZBar (star (cohardyProj f)) := by
  conv_lhs => rw [← hardyProj_apply_add_cohardyProj_apply f, star_add, map_add, add_comm]
  exact hardyProj_add_eq_left
    (multiplicationOperator_circleZBar_star_mem_hardy (cohardyProj_mem f))
    (multiplicationOperator_circleZBar_star_mem_orthogonal (hardyProj_mem f))

/-- Intertwining formula $P^-(\bar z \bar f) = \bar z \overline{P^+ f}$ on $L^2(\mathbb{T})$. -/
theorem cohardyProj_circleZBar_star (f : CircleL2) :
    cohardyProj (Lp.multiplicationOperator circleZBar (star f)) =
      Lp.multiplicationOperator circleZBar (star (hardyProj f)) := by
  conv_lhs => rw [← hardyProj_apply_add_cohardyProj_apply f, star_add, map_add, add_comm]
  exact cohardyProj_add_eq_right
    (multiplicationOperator_circleZBar_star_mem_hardy (cohardyProj_mem f))
    (multiplicationOperator_circleZBar_star_mem_orthogonal (hardyProj_mem f))

/-- Conjugation formula $\overline{P^+ f} = z P^-(\bar z \bar f)$ on $L^2(\mathbb{T})$. -/
theorem star_hardyProj (f : CircleL2) : star (hardyProj f) = Lp.multiplicationOperator circleZ
    (cohardyProj (Lp.multiplicationOperator circleZBar (star f))) := by
  rw [cohardyProj_circleZBar_star, multiplicationOperator_circleZ_circleZBar]

/-- Conjugation formula $\overline{P^- f} = z P^+(\bar z \bar f)$ on $L^2(\mathbb{T})$. -/
theorem star_cohardyProj (f : CircleL2) : star (cohardyProj f) = Lp.multiplicationOperator circleZ
    (hardyProj (Lp.multiplicationOperator circleZBar (star f))) := by
  rw [hardyProj_circleZBar_star, multiplicationOperator_circleZ_circleZBar]

/-- The Hilbert-space adjoint of $S_{a,b}$ is $\Sigma_{\bar a, \bar b}$. -/
@[simp] theorem adjoint_pairedOp (a b : CircleLinf) :
    ContinuousLinearMap.adjoint (pairedOp a b) = transposedPairedOp (star a) (star b) := by
  rw [pairedOp_eq_generalPairedOp, transposedPairedOp_eq_generalTransposedPairedOp,
    adjoint_generalPairedOp isSelfAdjoint_hardyProj isSelfAdjoint_cohardyProj,
    Lp.adjoint_multiplicationOperator, Lp.adjoint_multiplicationOperator]

/-- The Hilbert-space adjoint of $\Sigma_{a,b}$ is $S_{\bar a, \bar b}$. -/
@[simp] theorem adjoint_transposedPairedOp (a b : CircleLinf) :
    ContinuousLinearMap.adjoint (transposedPairedOp a b) = pairedOp (star a) (star b) := by
  rw [transposedPairedOp_eq_generalTransposedPairedOp, pairedOp_eq_generalPairedOp,
    adjoint_generalTransposedPairedOp isSelfAdjoint_hardyProj isSelfAdjoint_cohardyProj,
    Lp.adjoint_multiplicationOperator, Lp.adjoint_multiplicationOperator]

/-- Membership in `pairedAdjointKernel`:
$\psi \in \ker^*_{a,b} \iff P^+(\bar a \psi) + P^-(\bar b \psi) = 0$. -/
@[simp, grind =] theorem mem_pairedAdjointKernel_iff (a b : CircleLinf) (ψ : CircleL2) :
    ψ ∈ pairedAdjointKernel a b ↔
      hardyProj (Lp.multiplicationOperator (star a) ψ) +
        cohardyProj (Lp.multiplicationOperator (star b) ψ) = 0 := by
  rw [pairedAdjointKernel_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, adjoint_pairedOp,
    transposedPairedOp_apply]

/-- Membership in `pairedAdjointKernel` iff $P^+(\bar a \psi) = 0$ and $P^-(\bar b \psi) = 0$. -/
theorem mem_pairedAdjointKernel_iff_proj_eq_zero (a b : CircleLinf) (ψ : CircleL2) :
    ψ ∈ pairedAdjointKernel a b ↔
      hardyProj (Lp.multiplicationOperator (star a) ψ) = 0 ∧
        cohardyProj (Lp.multiplicationOperator (star b) ψ) = 0 := by
  rw [mem_pairedAdjointKernel_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩
  have heq := eq_neg_of_add_eq_zero_left h
  have hz := eq_zero_of_mem_hardySubmodule_of_mem_orthogonal (hardyProj_mem _)
    (heq ▸ Submodule.neg_mem _ (cohardyProj_mem _))
  rw [hz, zero_add] at h; exact ⟨hz, h⟩

/-- Conjugation symmetry $\overline{S_{a,b} f} = z S_{\bar b, \bar a}(\bar z \bar f)$. -/
theorem star_pairedOp_apply (a b : CircleLinf) (f : CircleL2) :
    star (pairedOp a b f) = Lp.multiplicationOperator circleZ
      (pairedOp (star b) (star a) (Lp.multiplicationOperator circleZBar (star f))) := by
  rw [pairedOp_apply, star_add, star_multiplicationOperator, star_multiplicationOperator,
    star_hardyProj, star_cohardyProj, pairedOp_apply, map_add]
  have hcomm_a := DFunLike.congr_fun (Lp.commute_multiplicationOperator (E := ℂ) (star a) circleZ)
    (cohardyProj (Lp.multiplicationOperator circleZBar (star f)))
  have hcomm_b := DFunLike.congr_fun (Lp.commute_multiplicationOperator (E := ℂ) (star b) circleZ)
    (hardyProj (Lp.multiplicationOperator circleZBar (star f)))
  simp only [mul_apply_eq_comp] at hcomm_a hcomm_b; rw [hcomm_a, hcomm_b, add_comm]

/-- Adjoint-transposed form $\overline{S_{a,b} f} = z \Sigma_{b,a}^*(\bar z \bar f)$. -/
theorem star_pairedOp_apply_eq_adjoint_transposedPairedOp (a b : CircleLinf) (f : CircleL2) :
    star (pairedOp a b f) = Lp.multiplicationOperator circleZ
      (ContinuousLinearMap.adjoint (transposedPairedOp b a)
        (Lp.multiplicationOperator circleZBar (star f))) := by
  rw [adjoint_transposedPairedOp, star_pairedOp_apply]

/-! ### Operator norm bounds, zero characterization, optimality, and equality characterization -/

/-- Swapping and conjugating symbols preserves the operator norm:
$\|S_{\bar b, \bar a}\| = \|S_{a,b}\|$. -/
@[simp] theorem norm_pairedOp_star_swap (a b : CircleLinf) :
    ‖pairedOp (star b) (star a)‖ = ‖pairedOp a b‖ := by
  have hle (u v : CircleLinf) : ‖pairedOp (star v) (star u)‖ ≤ ‖pairedOp u v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    set f : CircleL2 := Lp.multiplicationOperator circleZBar (star g)
    have hf_norm : ‖f‖ = ‖g‖ := by rw [norm_multiplicationOperator_circleZBar, norm_star]
    have hgf : Lp.multiplicationOperator circleZBar (star f) = g := by
      rw [star_multiplicationOperator, star_circleZBar, star_star,
        multiplicationOperator_circleZBar_circleZ]
    have hstar := star_pairedOp_apply u v f; rw [hgf] at hstar
    calc ‖pairedOp (star v) (star u) g‖
        = ‖Lp.multiplicationOperator circleZ (pairedOp (star v) (star u) g)‖ :=
          (norm_multiplicationOperator_circleZ _).symm
      _ = ‖star (pairedOp u v f)‖ := by rw [← hstar]
      _ = ‖pairedOp u v f‖ := norm_star _
      _ ≤ ‖pairedOp u v‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖pairedOp u v‖ * ‖g‖ := by rw [hf_norm]
  exact le_antisymm (hle a b) (by simpa only [star_star] using hle (star b) (star a))

/-- Lower bound $\|a\|_\infty \le \|S_{a,b}\|$ via Toeplitz compression to $H^2(\mathbb{T})$. -/
theorem norm_left_le_norm_pairedOp (a b : CircleLinf) : ‖a‖ ≤ ‖pairedOp a b‖ := by
  calc ‖a‖ = ‖TauCeti.toeplitz a‖ := (TauCeti.norm_toeplitz a).symm
    _ = ‖TauCeti.hardySubmodule.orthogonalProjectionOnto ∘L pairedOp a b ∘L
          TauCeti.hardySubmodule.subtypeL‖ := by rw [pairedOp_block11 a b]
    _ ≤ ‖TauCeti.hardySubmodule.orthogonalProjectionOnto‖ *
          (‖pairedOp a b‖ * ‖TauCeti.hardySubmodule.subtypeL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖pairedOp a b‖ * 1) := by
        gcongr
        · exact TauCeti.hardySubmodule.orthogonalProjectionOnto_norm_le
        · exact Submodule.norm_subtypeL_le _
    _ = ‖pairedOp a b‖ := by ring

/-- Lower bound $\|b\|_\infty \le \|S_{a,b}\|$. -/
theorem norm_right_le_norm_pairedOp (a b : CircleLinf) : ‖b‖ ≤ ‖pairedOp a b‖ := by
  calc ‖b‖ = ‖star b‖ := (norm_star b).symm
    _ ≤ ‖pairedOp (star b) (star a)‖ := norm_left_le_norm_pairedOp (star b) (star a)
    _ = ‖pairedOp a b‖ := norm_pairedOp_star_swap a b

/-- Lower bound $\max(\|a\|_\infty, \|b\|_\infty) \le \|S_{a,b}\|$. -/
theorem max_norm_le_norm_pairedOp (a b : CircleLinf) : max ‖a‖ ‖b‖ ≤ ‖pairedOp a b‖ :=
  max_le (norm_left_le_norm_pairedOp a b) (norm_right_le_norm_pairedOp a b)

/-- Cauchy–Schwarz upper bound $\|S_{a,b}\| \le \sqrt{\|a\|_\infty^2 + \|b\|_\infty^2}$. -/
theorem norm_pairedOp_le_sqrt_add_sq (a b : CircleLinf) :
    ‖pairedOp a b‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun φ ↦ ?_
  have htri : ‖pairedOp a b φ‖ ≤ ‖a‖ * ‖hardyProj φ‖ + ‖b‖ * ‖cohardyProj φ‖ :=
    (norm_add_le _ _).trans (add_le_add (Lp.norm_multiplicationOperator_apply_le a _)
      (Lp.norm_multiplicationOperator_apply_le b _))
  have hcs : (‖a‖ * ‖hardyProj φ‖ + ‖b‖ * ‖cohardyProj φ‖) ^ 2 ≤
      (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖φ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_eq_norm_hardyProj_sq_add_norm_cohardyProj_sq]
    nlinarith [sq_nonneg (‖a‖ * ‖cohardyProj φ‖ - ‖b‖ * ‖hardyProj φ‖)]
  have hnonneg : 0 ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖φ‖ := by positivity
  exact htri.trans (by nlinarith)

/-- Triangle-inequality upper bound $\|S_{a,b}\| \le \|a\|_\infty + \|b\|_\infty$. -/
theorem norm_pairedOp_le_add (a b : CircleLinf) : ‖pairedOp a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine (norm_pairedOp_le_sqrt_add_sq a b).trans ?_
  rw [← Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg a, norm_nonneg b])

/-- Sharp upper bound $\|S_{a,b}\| \le \sqrt{2} \max(\|a\|_\infty, \|b\|_\infty)$. -/
theorem norm_pairedOp_le_sqrt_two_mul_max (a b : CircleLinf) :
    ‖pairedOp a b‖ ≤ Real.sqrt 2 * max ‖a‖ ‖b‖ := by
  set M := max ‖a‖ ‖b‖
  have hM : 0 ≤ M := le_trans (norm_nonneg a) (le_max_left _ _)
  have ha : ‖a‖ ≤ M := le_max_left _ _
  have hb : ‖b‖ ≤ M := le_max_right _ _
  calc ‖pairedOp a b‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := norm_pairedOp_le_sqrt_add_sq a b
    _ ≤ Real.sqrt (2 * M ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg a, norm_nonneg b])
    _ = Real.sqrt 2 * M := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hM]

/-- Combined upper bound
$\|S_{a,b}\| \le \min(\sqrt{2} \max(\|a\|_\infty, \|b\|_\infty), \|a\|_\infty + \|b\|_\infty)$. -/
theorem norm_pairedOp_le_min (a b : CircleLinf) :
    ‖pairedOp a b‖ ≤ min (Real.sqrt 2 * max ‖a‖ ‖b‖) (‖a‖ + ‖b‖) :=
  le_min (norm_pairedOp_le_sqrt_two_mul_max a b) (norm_pairedOp_le_add a b)

/-- Two-sided operator norm bounds for $S_{a,b}$. -/
theorem norm_pairedOp_bounds (a b : CircleLinf) :
    max ‖a‖ ‖b‖ ≤ ‖pairedOp a b‖ ∧
      ‖pairedOp a b‖ ≤ min (Real.sqrt 2 * max ‖a‖ ‖b‖) (‖a‖ + ‖b‖) :=
  ⟨max_norm_le_norm_pairedOp a b, norm_pairedOp_le_min a b⟩

/-- Zero characterization: $S_{a,b} = 0$ iff $a = 0$ and $b = 0$ in $L^\infty(\mathbb{T})$. -/
@[simp] theorem pairedOp_eq_zero_iff (a b : CircleLinf) : pairedOp a b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, pairedOp_zero_zero]⟩
  have hmax := max_norm_le_norm_pairedOp a b; rw [h, norm_zero] at hmax
  exact ⟨norm_le_zero_iff.mp ((le_max_left _ _).trans hmax),
    norm_le_zero_iff.mp ((le_max_right _ _).trans hmax)⟩

/-- Zero characterization: $\Sigma_{a,b} = 0$ iff $a = 0$ and $b = 0$ in $L^\infty(\mathbb{T})$. -/
@[simp] theorem transposedPairedOp_eq_zero_iff (a b : CircleLinf) :
    transposedPairedOp a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← ContinuousLinearMap.adjoint.map_eq_zero_iff, adjoint_transposedPairedOp,
    pairedOp_eq_zero_iff, star_eq_zero, star_eq_zero]

/-- Optimality of $\max(\|a\|_\infty, \|b\|_\infty)$: $\|S_{1,1}\| = 1$. -/
theorem norm_pairedOp_one_one : ‖pairedOp 1 1‖ = 1 := by
  rw [pairedOp_self, Lp.norm_multiplicationOperator, norm_one]

/-- Optimality of $\sqrt{2} \max(\|a\|_\infty, \|b\|_\infty)$: $\|S_{1,z}\| = \sqrt{2}$,
witnessed on $\phi(z) = 1 + \bar z$. -/
theorem norm_pairedOp_one_circleZ : ‖pairedOp 1 circleZ‖ = Real.sqrt 2 := by
  refine le_antisymm (by simpa only [norm_one, norm_circleZ, max_self, mul_one] using
    norm_pairedOp_le_sqrt_two_mul_max 1 circleZ) ?_
  set φ : CircleL2 := fourierBasis (T := 1) 0 + fourierBasis (T := 1) (-1)
  have he0 : fourierBasis (T := 1) 0 ∈ TauCeti.hardySubmodule :=
    TauCeti.fourierBasis_mem_hardySubmodule 0
  have hem1 : fourierBasis (T := 1) (-1) ∈ TauCeti.hardySubmoduleᗮ := by
    simpa using TauCeti.fourierBasis_mem_hardySubmodule_orthogonal 0
  have hn0 : ‖fourierBasis (T := 1) 0‖ = 1 := (fourierBasis (T := 1)).orthonormal.1 0
  have hnm1 : ‖fourierBasis (T := 1) (-1)‖ = 1 := (fourierBasis (T := 1)).orthonormal.1 (-1)
  have hPpos : hardyProj φ = fourierBasis (T := 1) 0 := hardyProj_add_eq_left he0 hem1
  have hPneg : cohardyProj φ = fourierBasis (T := 1) (-1) := cohardyProj_add_eq_right he0 hem1
  have hφ_norm : ‖φ‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg φ), norm_sq_eq_norm_hardyProj_sq_add_norm_cohardyProj_sq,
      hPpos, hPneg, hn0, hnm1]; norm_num
  have hSφ : pairedOp 1 circleZ φ = (2 : ℂ) • fourierBasis (T := 1) 0 := by
    rw [pairedOp_apply, hPpos, hPneg, ← map_one (algebraMap ℂ CircleLinf),
      Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply,
      circleZ_def, Lp.multiplicationOperator_apply, TauCeti.fourierLp_smul_fourierBasis,
      add_neg_cancel, ← two_smul ℂ (fourierBasis (T := 1) 0)]
  have hSφ_norm : ‖pairedOp 1 circleZ φ‖ = 2 := by rw [hSφ, norm_smul, hn0, mul_one]; norm_num
  have hop := ContinuousLinearMap.le_opNorm (pairedOp 1 circleZ) φ
  rw [hSφ_norm, hφ_norm] at hop
  nlinarith [Real.mul_self_sqrt zero_le_two, Real.sqrt_pos.mpr zero_lt_two]

/-- Norm of $S_{0,b}$ equals $\|b\|_\infty$. -/
@[simp] theorem norm_pairedOp_zero_left (b : CircleLinf) : ‖pairedOp 0 b‖ = ‖b‖ :=
  le_antisymm (by simpa only [norm_zero, zero_add] using norm_pairedOp_le_add 0 b)
    (norm_right_le_norm_pairedOp 0 b)
/-- Norm of $S_{a,0}$ equals $\|a\|_\infty$. -/
@[simp] theorem norm_pairedOp_zero_right (a : CircleLinf) : ‖pairedOp a 0‖ = ‖a‖ :=
  le_antisymm (by simpa only [norm_zero, add_zero] using norm_pairedOp_le_add a 0)
    (norm_left_le_norm_pairedOp a 0)

/-- Equality $\|S_{a,b}\| = \|a\|_\infty + \|b\|_\infty$ holds iff $a = 0$ or $b = 0$. -/
theorem norm_pairedOp_eq_add_iff (a b : CircleLinf) :
    ‖pairedOp a b‖ = ‖a‖ + ‖b‖ ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h; have hle := norm_pairedOp_le_sqrt_add_sq a b; rw [h] at hle
    have hsq : (‖a‖ + ‖b‖) ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
      (pow_le_pow_left₀ (add_nonneg (norm_nonneg a) (norm_nonneg b)) hle 2).trans_eq
        (Real.sq_sqrt (by positivity))
    have hmul : ‖a‖ * ‖b‖ = 0 := by nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
    exact (mul_eq_zero.mp hmul).imp norm_eq_zero.mp norm_eq_zero.mp
  · rintro (rfl | rfl)
    · rw [norm_pairedOp_zero_left, norm_zero, zero_add]
    · rw [norm_pairedOp_zero_right, norm_zero, add_zero]

/-- Almost-everywhere formulation of `norm_pairedOp_eq_add_iff`. -/
theorem norm_pairedOp_eq_add_iff_ae_zero (a b : CircleLinf) :
    ‖pairedOp a b‖ = ‖a‖ + ‖b‖ ↔
      (a =ᵐ[AddCircle.haarAddCircle (T := 1)] 0) ∨
        (b =ᵐ[AddCircle.haarAddCircle (T := 1)] 0) := by
  rw [norm_pairedOp_eq_add_iff, ← Lp.eq_zero_iff_ae_eq_zero, ← Lp.eq_zero_iff_ae_eq_zero]

end Papers.arxiv_2304_07252
