module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Neishtadt, "On change of slow
   variables at crossing the separatrices", arXiv:2306.05765, https://arxiv.org/abs/2306.05765.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_05765.AdiabaticInvariant
public import Papers.arxiv_2306_05765.DuffingWitness
public import Papers.arxiv_2306_05765.PerturbedSystem
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Canonical Symplectic Geometry Bridges for `TauCeti.stdSymplecticForm`

Bridges the perturbed one-DOF and slow-fast two-DOF Hamiltonian systems of Anatoly Neishtadt,
"On change of slow variables at crossing the separatrices" (`arXiv:2306.05765`), to the
canonical symplectic form `TauCeti.stdSymplecticForm` in Lean with standard Lean axioms:

1. **Fast one-DOF Hamiltonian vector field equivalence**:
   shows `(S.perturbedField 0 x).2.1` and `(S.perturbedField 0 x).1` agree with
   `(TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField` of `(q, p) ↦ S.H (p, q, z)`.
2. **Slow two-DOF Poisson bracket and skew-gradients**:
   identifies `slowFastPoisson` with `(TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket` and
   identifies `fzC2D` and `slowFastAVec` with reordered `hamiltonianVectorField` components.
3. **Full two-DOF conjugate symplectic representation**:
   defines `slowFastCanonicalH` and `slowFastToSymp` sending `(p, q, y, x)` to
   `((q, ε⁻¹ x), (p, y))` in `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`, proving
   exact vector-field and `IsPerturbedTrajectory` equivalences with
   `TauCeti.stdSymplecticForm.hamiltonianVectorField (slowFastCanonicalH H₀ ε)`.

## Main declarations

- `Papers.arxiv_2306_05765.perturbedField_zero_fast_eq_stdSymplecticForm`,
  `Papers.arxiv_2306_05765.perturbedField_zero_eq_stdSymplecticForm`: fast Hamiltonian bridges.
- `Papers.arxiv_2306_05765.slowFastPoisson_eq_stdSymplecticForm`,
  `Papers.arxiv_2306_05765.fzC2D_eq_stdSymplecticForm`,
  `Papers.arxiv_2306_05765.slowFastAVec_eq_stdSymplecticForm`: slow `(x, y)` symplectic bridges.
- `Papers.arxiv_2306_05765.slowFastCanonicalH`, `Papers.arxiv_2306_05765.slowFastToSymp`,
  `Papers.arxiv_2306_05765.slowFastHamSystem_perturbedField_eq_stdSymplectic`,
  `Papers.arxiv_2306_05765.slowFastHamSystem_isPerturbedTrajectory_iff_stdSymplectic`: full
  two-DOF slow-fast symplectic equivalence.

## Source correspondence

From `slow_jump.tex`:
- Section 1 (`\label{ss2.1}`, `\eqref{perturbed}`): `perturbedField_zero_fast_eq_stdSymplecticForm`,
  `perturbedField_zero_eq_stdSymplecticForm`.
- Section 4.2 (`\eqref{slow-fast}`, `f_{z,C}`, `A_j`, Poisson bracket):
  `slowFastPoisson_eq_stdSymplecticForm`, `fzC2D_eq_stdSymplecticForm`,
  `slowFastAVec_eq_stdSymplecticForm`, `slowFastCanonicalH`, `slowFastToSymp`,
  `slowFastHamSystem_perturbedField_eq_stdSymplectic`,
  `slowFastHamSystem_isPerturbedTrajectory_iff_stdSymplectic`.

## Formalization Notes

None (uses the repaired $f_{z,C} = (-\partial_x h_C, \partial_y h_C)$ convention documented in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2306_05765

open Filter Topology
open scoped InnerProductSpace

section SymplecticBridges

private lemma hasFDerivAt_fastSlice {d : ℕ} {S : PerturbedHamSystem d}
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)} (hH : DifferentiableAt ℝ S.H x) :
    HasFDerivAt (fun qp : ℝ × ℝ ↦ S.H (qp.2, qp.1, x.2.2))
      ((innerSL ℝ (partialQ S.H x)).coprod (innerSL ℝ (partialP S.H x))) (x.2.1, x.1) := by
  let emb : ℝ × ℝ →L[ℝ] ℝ × ℝ × EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)))
  have hemb : HasFDerivAt (fun qp : ℝ × ℝ ↦ (qp.2, qp.1, x.2.2)) emb (x.2.1, x.1) :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _))
  refine (hH.hasFDerivAt.comp (x.2.1, x.1) hemb).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  have hemb_apply : emb δ = (δ.2, δ.1, (0 : EuclideanSpace ℝ (Fin d))) := rfl
  rw [ContinuousLinearMap.comp_apply, hemb_apply, fderiv_apply_eq_partials, map_zero, add_zero,
    ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply,
    RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  ring

/-- For a differentiable Hamiltonian, the fast `(q, p)` coordinates of the unperturbed field
`S.perturbedField 0 x` coincide with `TauCeti.stdSymplecticForm.hamiltonianVectorField` of the
phase slice `(q, p) ↦ S.H (p, q, z)`. -/
theorem perturbedField_zero_fast_eq_stdSymplecticForm {d : ℕ} (S : PerturbedHamSystem d)
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)} (hH : DifferentiableAt ℝ S.H x) :
    ((S.perturbedField 0 x).2.1, (S.perturbedField 0 x).1) =
      (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun qp : ℝ × ℝ ↦ S.H (qp.2, qp.1, x.2.2)) (x.2.1, x.1) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_fastSlice hH),
    PerturbedHamSystem.perturbedField_zero]

/-- Full phase-space reconstruction of `S.perturbedField 0 x` from
`TauCeti.stdSymplecticForm.hamiltonianVectorField`. -/
theorem perturbedField_zero_eq_stdSymplecticForm {d : ℕ} (S : PerturbedHamSystem d)
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)} (hH : DifferentiableAt ℝ S.H x) :
    let X := (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun qp : ℝ × ℝ ↦ S.H (qp.2, qp.1, x.2.2)) (x.2.1, x.1)
    S.perturbedField 0 x = (X.2, X.1, 0) := by
  intro X
  have hfast := perturbedField_zero_fast_eq_stdSymplecticForm S hH
  rw [PerturbedHamSystem.perturbedField_zero] at hfast ⊢
  have hp : partialP S.H x = X.1 := congrArg Prod.fst hfast
  have hq : -partialQ S.H x = X.2 := congrArg Prod.snd hfast
  exact Prod.ext hq (Prod.ext hp rfl)

private lemma hasFDerivAt_slowSlice {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (fun xy : ℝ × ℝ ↦ f (WithLp.toLp 2 ![xy.2, xy.1]))
      ((innerSL ℝ (fderiv ℝ f z (WithLp.toLp 2 ![0, 1]))).coprod
        (innerSL ℝ (fderiv ℝ f z (WithLp.toLp 2 ![1, 0])))) (z.ofLp 1, z.ofLp 0) := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (WithLp.toLp 2 ![(1 : ℝ), 0]) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (WithLp.toLp 2 ![(0 : ℝ), 1])
  have hL_eq : ∀ xy : ℝ × ℝ, L xy = WithLp.toLp 2 ![xy.2, xy.1] := fun xy ↦ by
    ext i
    fin_cases i <;> simp [L]
  have hz_eq : WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1] = z := by
    ext i
    fin_cases i <;> simp
  have hL_deriv : HasFDerivAt (fun xy : ℝ × ℝ ↦ WithLp.toLp 2 ![xy.2, xy.1]) L
      (z.ofLp 1, z.ofLp 0) :=
    L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun xy ↦ (hL_eq xy).symm)
  refine ((hz_eq ▸ hf.hasFDerivAt).comp (z.ofLp 1, z.ofLp 0) hL_deriv).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  have hLδ : L δ = δ.2 • WithLp.toLp 2 ![(1 : ℝ), 0] + δ.1 • WithLp.toLp 2 ![(0 : ℝ), 1] := rfl
  rw [ContinuousLinearMap.comp_apply, hz_eq, hLδ, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply,
    RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  ring

/-- The two-DOF slow Poisson bracket `slowFastPoisson f g z` coincides with
`(TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket` in coordinates `(x, y)`. -/
theorem slowFastPoisson_eq_stdSymplecticForm {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    slowFastPoisson f g z =
      (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun xy : ℝ × ℝ ↦ f (WithLp.toLp 2 ![xy.2, xy.1]))
        (fun xy : ℝ × ℝ ↦ g (WithLp.toLp 2 ![xy.2, xy.1])) (z.ofLp 1, z.ofLp 0) := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_slowSlice hf)
    (hasFDerivAt_slowSlice hg), slowFastPoisson_apply, RCLike.inner_apply, RCLike.inner_apply,
    conj_trivial, conj_trivial]
  ring

/-- The saddle slow velocity `fzC2D hC z` coincides with the `(y, x)`-reordered
`TauCeti.stdSymplecticForm.hamiltonianVectorField` of `hC` in coordinates `(x, y)`. -/
theorem fzC2D_eq_stdSymplecticForm {hC : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hhC : DifferentiableAt ℝ hC z) :
    let X := (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun xy : ℝ × ℝ ↦ hC (WithLp.toLp 2 ![xy.2, xy.1])) (z.ofLp 1, z.ofLp 0)
    fzC2D hC z = WithLp.toLp 2 ![X.2, X.1] := by
  intro X
  have hX : X = (fderiv ℝ hC z (WithLp.toLp 2 ![1, 0]),
      -fderiv ℝ hC z (WithLp.toLp 2 ![0, 1])) :=
    TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_slowSlice hhC)
  rw [fzC2D_apply, hX]

/-- The slow skew-gradient `slowFastAVec S z` equals the negated `(y, x)`-reordered
`TauCeti.stdSymplecticForm.hamiltonianVectorField` of `S` in coordinates `(x, y)`. -/
theorem slowFastAVec_eq_stdSymplecticForm {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hS : DifferentiableAt ℝ S z) :
    let Y := (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun xy : ℝ × ℝ ↦ S (WithLp.toLp 2 ![xy.2, xy.1])) (z.ofLp 1, z.ofLp 0)
    slowFastAVec S z = WithLp.toLp 2 ![-Y.2, -Y.1] := by
  intro Y
  have hY : Y = (fderiv ℝ S z (WithLp.toLp 2 ![1, 0]),
      -fderiv ℝ S z (WithLp.toLp 2 ![0, 1])) :=
    TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_slowSlice hS)
  rw [slowFastAVec_apply, hY]
  ext i
  fin_cases i <;> simp

/-- Canonical two-DOF Hamiltonian `slowFastCanonicalH H₀ ε` on `(Q, P) = ((q, ε⁻¹ x), (p, y))`
representing $H_0(p, q, y, x)$ in conjugate variables `(p, q)` and `(y, ε⁻¹ x)`. -/
noncomputable def slowFastCanonicalH (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ)
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  H₀ (qp.2.ofLp 0, qp.1.ofLp 0, WithLp.toLp 2 ![qp.2.ofLp 1, ε * qp.1.ofLp 1])

/-- Definitional equality for `slowFastCanonicalH`. -/
lemma slowFastCanonicalH_def (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) :
    slowFastCanonicalH H₀ ε = fun qp ↦
      H₀ (qp.2.ofLp 0, qp.1.ofLp 0, WithLp.toLp 2 ![qp.2.ofLp 1, ε * qp.1.ofLp 1]) := by rfl

/-- Pointwise evaluation of `slowFastCanonicalH`. -/
@[simp, grind =]
lemma slowFastCanonicalH_apply (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ)
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    slowFastCanonicalH H₀ ε qp =
      H₀ (qp.2.ofLp 0, qp.1.ofLp 0, WithLp.toLp 2 ![qp.2.ofLp 1, ε * qp.1.ofLp 1]) := by rfl

/-- Canonical coordinate map sending `(p, q, (y, x))` to conjugate pairs `((q, ε⁻¹ x), (p, y))`
in `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def slowFastToSymp (ε : ℝ) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![x.2.1, ε⁻¹ * x.2.2.ofLp 1], WithLp.toLp 2 ![x.1, x.2.2.ofLp 0])

/-- Definitional equality for `slowFastToSymp`. -/
lemma slowFastToSymp_def (ε : ℝ) :
    slowFastToSymp ε = fun x ↦
      (WithLp.toLp 2 ![x.2.1, ε⁻¹ * x.2.2.ofLp 1], WithLp.toLp 2 ![x.1, x.2.2.ofLp 0]) := by rfl

/-- Pointwise evaluation of `slowFastToSymp`. -/
@[simp, grind =]
lemma slowFastToSymp_apply (ε : ℝ) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    slowFastToSymp ε x =
      (WithLp.toLp 2 ![x.2.1, ε⁻¹ * x.2.2.ofLp 1], WithLp.toLp 2 ![x.1, x.2.2.ofLp 0]) := by rfl

private noncomputable def sympToPhaseCLM (ε : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      ℝ × ℝ × EuclideanSpace ℝ (Fin 2) :=
  let prQ (i : Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
  let prP (i : Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
  (prP 0).prod
    ((prQ 0).prod ((prP 1).smulRight (WithLp.toLp 2 ![(1 : ℝ), 0]) +
      (ε • prQ 1).smulRight (WithLp.toLp 2 ![(0 : ℝ), 1])))

private lemma sympToPhaseCLM_apply (ε : ℝ)
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    sympToPhaseCLM ε qp =
      (qp.2.ofLp 0, qp.1.ofLp 0, WithLp.toLp 2 ![qp.2.ofLp 1, ε * qp.1.ofLp 1]) := by
  ext i
  · rfl
  · rfl
  · fin_cases i <;> simp [sympToPhaseCLM, smul_eq_mul]

private noncomputable def phaseToSympCLM (ε : ℝ) :
    ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  let prP := ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2))
  let prQ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2)))
  let prZ (i : Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 2))))
  ((prQ.smulRight (WithLp.toLp 2 ![(1 : ℝ), 0]) +
      (ε⁻¹ • prZ 1).smulRight (WithLp.toLp 2 ![(0 : ℝ), 1])).prod
    (prP.smulRight (WithLp.toLp 2 ![(1 : ℝ), 0]) + (prZ 0).smulRight (WithLp.toLp 2 ![(0 : ℝ), 1])))

private lemma phaseToSympCLM_apply (ε : ℝ) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    phaseToSympCLM ε x = slowFastToSymp ε x := by
  ext i
  · fin_cases i <;> simp [phaseToSympCLM, slowFastToSymp_apply, smul_eq_mul]
  · fin_cases i <;> simp [phaseToSympCLM, slowFastToSymp_apply, smul_eq_mul]

private lemma sympToPhaseCLM_phaseToSympCLM {ε : ℝ} (hε : ε ≠ 0)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    sympToPhaseCLM ε (phaseToSympCLM ε x) = x := by
  rw [sympToPhaseCLM_apply, phaseToSympCLM_apply, slowFastToSymp_apply]
  ext i
  · rfl
  · rfl
  · fin_cases i
    · simp
    · simp [mul_inv_cancel_left₀ hε]

private lemma phaseToSympCLM_sympToPhaseCLM {ε : ℝ} (hε : ε ≠ 0)
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    phaseToSympCLM ε (sympToPhaseCLM ε qp) = qp := by
  rw [phaseToSympCLM_apply, sympToPhaseCLM_apply, slowFastToSymp_apply]
  ext i <;> fin_cases i <;> simp [hε]

private lemma hasFDerivAt_slowFastCanonicalH {H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε : ℝ} (hε : ε ≠ 0) {x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)}
    (hH : DifferentiableAt ℝ H₀ x) :
    let a : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![partialQ H₀ x, ε * partialZ H₀ x (WithLp.toLp 2 ![0, 1])]
    let b : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![partialP H₀ x, partialZ H₀ x (WithLp.toLp 2 ![1, 0])]
    HasFDerivAt (slowFastCanonicalH H₀ ε) ((innerSL ℝ a).coprod (innerSL ℝ b))
      (slowFastToSymp ε x) := by
  intro a b
  have hinv : sympToPhaseCLM ε (slowFastToSymp ε x) = x := by
    simpa [phaseToSympCLM_apply] using sympToPhaseCLM_phaseToSympCLM hε x
  have hcomp := (hinv ▸ hH.hasFDerivAt).comp (slowFastToSymp ε x) (sympToPhaseCLM ε).hasFDerivAt
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun qp ↦ ?_)).congr_fderiv ?_
  · simp [slowFastCanonicalH_apply, sympToPhaseCLM_apply]
  · refine ContinuousLinearMap.ext fun δ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hinv, fderiv_apply_eq_partials]
    simp only [sympToPhaseCLM_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, a, b]
    have hzvec : (WithLp.toLp 2 ![δ.2.ofLp 1, ε * δ.1.ofLp 1]) =
        δ.2.ofLp 1 • WithLp.toLp 2 ![1, 0] + (ε * δ.1.ofLp 1) • WithLp.toLp 2 ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [hzvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

/-- The two-DOF slow-fast vector field `(slowFastHamSystem H₀ pC qC).perturbedField ε x`
for $\varepsilon \neq 0$ coincides with the `(sympToPhaseCLM ε)` image of
`TauCeti.stdSymplecticForm.hamiltonianVectorField (slowFastCanonicalH H₀ ε)` at
`slowFastToSymp ε x`. -/
theorem slowFastHamSystem_perturbedField_eq_stdSymplectic
    {H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)}
    (hH : DifferentiableAt ℝ H₀ x) :
    let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (slowFastCanonicalH H₀ ε) (slowFastToSymp ε x)
    (slowFastHamSystem H₀ pC qC).perturbedField ε x =
      (X.2.ofLp 0, X.1.ofLp 0, WithLp.toLp 2 ![X.2.ofLp 1, ε * X.1.ofLp 1]) := by
  intro X
  have hX : X =
      (WithLp.toLp 2 ![partialP H₀ x, partialZ H₀ x (WithLp.toLp 2 ![1, 0])],
        -WithLp.toLp 2 ![partialQ H₀ x, ε * partialZ H₀ x (WithLp.toLp 2 ![0, 1])]) :=
    TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_slowFastCanonicalH hε hH)
  rw [slowFastHamSystem_perturbedField_eq, hX]
  ext i
  · rfl
  · rfl
  · fin_cases i <;> simp

/-- **Canonical trajectory equivalence**: for $\varepsilon \neq 0$ and differentiable $H_0$,
$\gamma$ is a perturbed trajectory of `slowFastHamSystem H₀ pC qC` on `I` if and only if
$t \mapsto \mathrm{slowFastToSymp}\;\varepsilon\;(\gamma t)$ is an integral curve of
`TauCeti.stdSymplecticForm.hamiltonianVectorField (slowFastCanonicalH H₀ ε)` on `I`. -/
theorem slowFastHamSystem_isPerturbedTrajectory_iff_stdSymplectic
    {H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ t ∈ I, DifferentiableAt ℝ H₀ (γ t)) :
    (slowFastHamSystem H₀ pC qC).IsPerturbedTrajectory ε I γ ↔
      (∀ t ∈ I, HasDerivWithinAt (fun s ↦ slowFastToSymp ε (γ s))
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (slowFastCanonicalH H₀ ε) (slowFastToSymp ε (γ t))) I t) ∧
      (∀ t ∈ interior I, HasDerivAt (fun s ↦ slowFastToSymp ε (γ s))
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (slowFastCanonicalH H₀ ε) (slowFastToSymp ε (γ t))) t) := by
  have hval : ∀ t ∈ I,
      phaseToSympCLM ε ((slowFastHamSystem H₀ pC qC).perturbedField ε (γ t)) =
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (slowFastCanonicalH H₀ ε) (slowFastToSymp ε (γ t)) := by
    intro t ht
    rw [slowFastHamSystem_perturbedField_eq_stdSymplectic pC qC hε (hH t ht)]
    set X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (slowFastCanonicalH H₀ ε) (slowFastToSymp ε (γ t))
    rw [← sympToPhaseCLM_apply ε X]
    exact phaseToSympCLM_sympToPhaseCLM hε X
  have hval_back : ∀ t ∈ I,
      sympToPhaseCLM ε
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
            (slowFastCanonicalH H₀ ε) (slowFastToSymp ε (γ t))) =
        (slowFastHamSystem H₀ pC qC).perturbedField ε (γ t) := by
    intro t ht
    rw [← hval t ht]
    exact sympToPhaseCLM_phaseToSympCLM hε _
  rw [PerturbedHamSystem.isPerturbedTrajectory_iff]
  constructor
  · rintro ⟨hwin, hint⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hc := (phaseToSympCLM ε).hasFDerivAt.comp_hasDerivWithinAt t (hwin t ht)
      rw [hval t ht] at hc
      exact hc.congr (fun s _ ↦ (phaseToSympCLM_apply ε (γ s)).symm)
        (phaseToSympCLM_apply ε (γ t)).symm
    · have hc := (phaseToSympCLM ε).hasFDerivAt.comp_hasDerivAt t (hint t ht)
      rw [hval t (interior_subset ht)] at hc
      exact hc.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (phaseToSympCLM_apply ε (γ s)).symm)
  · rintro ⟨hwin, hint⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hc := (sympToPhaseCLM ε).hasFDerivAt.comp_hasDerivWithinAt t (hwin t ht)
      rw [hval_back t ht] at hc
      refine hc.congr (fun s _ ↦ ?_) ?_
      · change γ s = sympToPhaseCLM ε (slowFastToSymp ε (γ s))
        rw [← phaseToSympCLM_apply ε]
        exact (sympToPhaseCLM_phaseToSympCLM hε _).symm
      · change γ t = sympToPhaseCLM ε (slowFastToSymp ε (γ t))
        rw [← phaseToSympCLM_apply ε]
        exact (sympToPhaseCLM_phaseToSympCLM hε _).symm
    · have hc := (sympToPhaseCLM ε).hasFDerivAt.comp_hasDerivAt t (hint t ht)
      rw [hval_back t (interior_subset ht)] at hc
      refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      change γ s = sympToPhaseCLM ε (slowFastToSymp ε (γ s))
      rw [← phaseToSympCLM_apply ε]
      exact (sympToPhaseCLM_phaseToSympCLM hε _).symm

end SymplecticBridges

end Papers.arxiv_2306_05765
