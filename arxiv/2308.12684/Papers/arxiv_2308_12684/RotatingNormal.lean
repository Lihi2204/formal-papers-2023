module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12684.DarbouxCurvatures

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Normal Rotations and Transformation of Darboux Curvature Vectors

This module formalizes Section 4, Definition 1.6, Remark 1.7, Lemma 4.1, and Remark 1.9 of
Matteo Raffaelli, *Total torsion of three-dimensional
lines of curvature* (`arXiv:2308.12684`):

1. **Rotations of a unit normal field**: `rotatedNormal`
   ($N(\theta) = -\sin\theta\,H + \cos\theta\,N$),
   `rotatedAxis` ($H_1(\theta) = \cos\theta\,H + \sin\theta\,N$), `rotatedFrame`, `IsRotationOf`,
   and smooth angle extraction (`exists_smooth_angle_of_isRotationOf`).
2. **Parallel and closed rotations (Definition 1.6 & Remark 1.7)**: `IsParallelRotationWith`,
   `IsClosedRotationAngle`, Remark 1.7(1) (every unit normal in dimension $3$ is a parallel
   rotation), and Remark 1.7(2) (closedness of the rotation angle when $N, Z, H$ are $\ell$-periodic
   along a closed curve $\gamma$).
3. **Transformation formulas under normal rotation (Lemma 4.1 `\label{FrameRotationLM}`)**:
   exact formulas for $K_g(\theta)$, $K_n(\theta)$, and $T_g(\theta)$ in the rotated orthonormal
   frame $(H_1(\theta), \dots, H_{m-2}(\theta))$ of $\mathcal{H}(N(\theta))$.
4. **Remark 1.9**: if $\gamma$ is a line of curvature of $S$ and $P = N_S(\theta)$ is a parallel
   rotation of $N_S$, then $W(P) = H_1(\theta)$ is parallel in $\mathcal{H}(P)$.

## Main declarations

* `rotatedNormal`, `rotatedAxis`, `rotatedFrame`: rotated normal field $N(\theta)$, rotated axis
  $H_1(\theta)$, and adapted orthonormal frame of $\mathcal{H}(N(\theta))$.
* `IsRotationOf`, `exists_smooth_angle_of_isRotationOf`, `IsParallelRotationWith`,
  `IsClosedRotationAngle`: rotations of a normal field, parallel rotations, and closed rotations.
* `isParallelRotation_of_finrank_eq_three`, `isClosedRotationAngle_of_periodic`: Remark 1.7(1)–(2).
* `frameRotation_curvatureVecs`: Lemma 4.1.
* `isParallelInDistribution_rotatedAxis_of_lineOfCurvature`: Remark 1.9.

## Source correspondence

* `\label{RotatingNormal}` (`arXiv:2308.12684`, Section 4, Definition 1.6, Remark 1.7,
  Remark 1.9): `rotatedNormal`, `rotatedAxis`, `rotatedFrame`, `IsRotationOf`,
  `exists_smooth_angle_of_isRotationOf`, `IsParallelRotationWith`, `IsClosedRotationAngle`,
  `isParallelRotation_of_finrank_eq_three`, `isClosedRotationAngle_of_periodic`,
  `isParallelInDistribution_rotatedAxis_of_lineOfCurvature`.
* `\label{FrameRotationLM}` (`arXiv:2308.12684`, Lemma 4.1): `frameRotation_curvatureVecs`.

## Formalization notes

* **Periodicity of the axis field $H(N, Z)$ in Remark 1.7(2) (`arXiv:2308.12684`, Section 1,
  p. 2)**: Remark 1.7(2) states that if $\gamma$ is closed, then any rotation $Z = N(\theta)$ of
  $N$ is closed ($\theta(\ell) - \theta(0) = 2n\pi$). When the axis field
  $H(N, Z) \in \Gamma(\mathcal{H})$ is also $\ell$-periodic along $\gamma$ (in particular, when
  $\dim M = 3$ and $\mathcal{H}$ is trivial along $\gamma$, or in Theorem 1.3 where $H_1 = W(P)$
  is globally defined along $\gamma$), this holds (`isClosedRotationAngle_of_periodic`). In
  dimension $m \ge 4$, however, a smooth unit axis field $H \in \Gamma(\mathcal{H})$ need not be
  $\ell$-periodic along $\gamma$ ($H(\ell) = -H(0)$ is possible even in flat $\mathbb{R}^4$), in
  which case $Z(t) = -\sin(\theta(t))H(t) + \cos(\theta(t))N(t)$ with
  $\theta(t) = (\pi/2)\cos(t/2)$ (for $\ell = 2\pi$ and $H(t + 2\pi) = -H(t)$) defines a smooth
  $2\pi$-periodic rotation of $N$ with $\theta(2\pi) - \theta(0) = -\pi \notin 2\pi\mathbb{Z}$.
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_12684

section RotatingNormalSection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Rotated normal, rotated axis, and rotated frame -/

variable (I) in
/-- The rotated normal vector field $N(\theta) = -\sin(\theta) H + \cos(\theta) N$
(Section 1, line 147; Section 4, line 270). -/
def rotatedNormal {γ : ℝ → M}
    (N H : ∀ t : ℝ, TangentSpace I (γ t)) (θ : ℝ → ℝ) (t : ℝ) :
    TangentSpace I (γ t) :=
  -(Real.sin (θ t)) • H t + (Real.cos (θ t)) • N t

variable (I) in
/-- The rotated axis field $H_1(\theta) = \cos(\theta) H + \sin(\theta) N$ in
$\mathcal{H}(N(\theta))$ (Section 4, line 279). -/
def rotatedAxis {γ : ℝ → M}
    (H N : ∀ t : ℝ, TangentSpace I (γ t)) (θ : ℝ → ℝ) (t : ℝ) :
    TangentSpace I (γ t) :=
  (Real.cos (θ t)) • H t + (Real.sin (θ t)) • N t

variable (I) in
/-- The rotated orthonormal frame $(H_1(\theta), H_2, \dots, H_{m-2})$ of $\mathcal{H}(N(\theta))$
(Section 4, lines 278–284). -/
def rotatedFrame {γ : ℝ → M}
    (H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t))
    (N : ∀ t : ℝ, TangentSpace I (γ t)) (θ : ℝ → ℝ)
    (hm : 3 ≤ Module.finrank ℝ E)
    (j : Fin (Module.finrank ℝ E - 2)) (t : ℝ) :
    TangentSpace I (γ t) :=
  if j = ⟨0, by omega⟩ then rotatedAxis I (H_fr ⟨0, by omega⟩) N θ t else H_fr j t

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem rotatedNormal_def {γ : ℝ → M}
    (N H : ∀ t : ℝ, TangentSpace I (γ t)) (θ : ℝ → ℝ) (t : ℝ) :
    rotatedNormal I N H θ t = -(Real.sin (θ t)) • H t + (Real.cos (θ t)) • N t := by
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem rotatedAxis_def {γ : ℝ → M}
    (H N : ∀ t : ℝ, TangentSpace I (γ t)) (θ : ℝ → ℝ) (t : ℝ) :
    rotatedAxis I H N θ t = (Real.cos (θ t)) • H t + (Real.sin (θ t)) • N t := by
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem rotatedFrame_zero {γ : ℝ → M}
    (H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t))
    (N : ∀ t : ℝ, TangentSpace I (γ t)) (θ : ℝ → ℝ)
    (hm : 3 ≤ Module.finrank ℝ E) (t : ℝ) :
    rotatedFrame I H_fr N θ hm ⟨0, by omega⟩ t =
      rotatedAxis I (H_fr ⟨0, by omega⟩) N θ t := by
  simp [rotatedFrame]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem rotatedFrame_of_ne {γ : ℝ → M}
    (H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t))
    (N : ∀ t : ℝ, TangentSpace I (γ t)) (θ : ℝ → ℝ)
    (hm : 3 ≤ Module.finrank ℝ E) {j : Fin (Module.finrank ℝ E - 2)}
    (hj : j ≠ ⟨0, by omega⟩) (t : ℝ) :
    rotatedFrame I H_fr N θ hm j t = H_fr j t := by
  simp [rotatedFrame, hj]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- $N(\theta)$ is a smooth unit normal vector field along $\gamma$ whenever $N$ is a unit normal,
$H \in \Gamma(\mathcal{H}(N))$ is a smooth unit section, and $\theta$ is $C^\infty$. -/
theorem isUnitNormalAlong_rotatedNormal {γ : ℝ → M}
    {N H : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hHs : IsSmoothSectionAlong I γ H) (hH1 : ∀ t, ‖H t‖ = 1)
    (hHH : ∀ t, H t ∈ horDistribution I γ N t)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    IsUnitNormalAlong I γ (rotatedNormal I N H θ) := by
  have hsin : ContDiff ℝ ∞ (fun t ↦ Real.sin (θ t)) := Real.contDiff_sin.comp hθ
  have hcos : ContDiff ℝ ∞ (fun t ↦ Real.cos (θ t)) := Real.contDiff_cos.comp hθ
  have hNH : ∀ t, ⟪N t, H t⟫_ℝ = 0 := fun t ↦ ((mem_horDistribution_iff).mp (hHH t)).2
  have hHN : ∀ t, ⟪H t, N t⟫_ℝ = 0 := fun t ↦ by rw [real_inner_comm, hNH t]
  rw [isUnitNormalAlong_def]
  refine ⟨(IsSmoothSectionAlong.smul hsin.neg hHs).add
      (IsSmoothSectionAlong.smul hcos hN.smooth), fun t ↦ ?_, fun t ↦ ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, ← real_inner_self_eq_norm_sq, rotatedNormal_def, inner_add_left,
      inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hH1 t, hN.norm_eq_one t, hHN t, hNH t]
    nlinarith [Real.sin_sq_add_cos_sq (θ t)]
  · rw [rotatedNormal_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (curveVelocity I γ t) (H t), ((mem_horDistribution_iff).mp (hHH t)).1,
      hN.inner_curveVelocity t]
    ring

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The rotated frame `(H_1(θ), H_2, ..., H_{m-2})` is smooth, pointwise orthonormal, and lies in
$\mathcal{H}(N(\theta))$ at every parameter. -/
theorem rotatedFrame_properties {γ : ℝ → M}
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hHs : ∀ j, IsSmoothSectionAlong I γ (H_fr j))
    (hHo : ∀ t, Orthonormal ℝ (fun j ↦ H_fr j t))
    (hHH : ∀ t j, H_fr j t ∈ horDistribution I γ N t)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hm : 3 ≤ Module.finrank ℝ E) :
    (∀ j, IsSmoothSectionAlong I γ (rotatedFrame I H_fr N θ hm j)) ∧
    (∀ t, Orthonormal ℝ (fun j ↦ rotatedFrame I H_fr N θ hm j t)) ∧
    (∀ t j, rotatedFrame I H_fr N θ hm j t ∈
      horDistribution I γ (rotatedNormal I N (H_fr ⟨0, by omega⟩) θ) t) := by
  let j₀ : Fin (Module.finrank ℝ E - 2) := ⟨0, by omega⟩
  have hsin : ContDiff ℝ ∞ (fun t ↦ Real.sin (θ t)) := Real.contDiff_sin.comp hθ
  have hcos : ContDiff ℝ ∞ (fun t ↦ Real.cos (θ t)) := Real.contDiff_cos.comp hθ
  have hH1_sm : IsSmoothSectionAlong I γ (rotatedAxis I (H_fr j₀) N θ) :=
    (IsSmoothSectionAlong.smul hcos (hHs j₀)).add (IsSmoothSectionAlong.smul hsin hN.smooth)
  have hNH (j : Fin (Module.finrank ℝ E - 2)) (t : ℝ) : ⟪N t, H_fr j t⟫_ℝ = 0 :=
    ((mem_horDistribution_iff).mp (hHH t j)).2
  have hHN (j : Fin (Module.finrank ℝ E - 2)) (t : ℝ) : ⟪H_fr j t, N t⟫_ℝ = 0 := by
    rw [real_inner_comm, hNH j t]
  refine ⟨fun j ↦ ?_, fun t ↦ ?_, fun t j ↦ ?_⟩
  · by_cases hj : j = j₀
    · subst hj
      have heq : rotatedFrame I H_fr N θ hm j₀ = rotatedAxis I (H_fr j₀) N θ :=
        funext fun t ↦ rotatedFrame_zero H_fr N θ hm t
      rw [heq]
      exact hH1_sm
    · have heq : rotatedFrame I H_fr N θ hm j = H_fr j :=
        funext fun t ↦ rotatedFrame_of_ne H_fr N θ hm hj t
      rw [heq]
      exact hHs j
  · rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i = j₀ <;> by_cases hj : j = j₀
    · subst hi; subst hj
      rw [rotatedFrame_zero, rotatedAxis_def, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (hHo t).1 j₀, hN.norm_eq_one t,
        hHN j₀ t, hNH j₀ t, ite_eq_left rfl]
      nlinarith [Real.sin_sq_add_cos_sq (θ t)]
    · subst hi
      rw [rotatedFrame_zero, rotatedFrame_of_ne H_fr N θ hm hj, rotatedAxis_def, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, (hHo t).2 (Ne.symm hj), hNH j t,
        ite_eq_right (Ne.symm hj)]
      ring
    · subst hj
      rw [rotatedFrame_of_ne H_fr N θ hm hi, rotatedFrame_zero, rotatedAxis_def, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, (hHo t).2 hi, hHN i t, ite_eq_right hi]
      ring
    · rw [rotatedFrame_of_ne H_fr N θ hm hi, rotatedFrame_of_ne H_fr N θ hm hj]
      exact orthonormal_iff_ite.mp (hHo t) i j
  · rw [mem_horDistribution_iff]
    by_cases hj : j = j₀
    · subst hj
      rw [rotatedFrame_zero, rotatedAxis_def, rotatedNormal_def]
      refine ⟨?_, ?_⟩
      · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          ((mem_horDistribution_iff).mp (hHH t j₀)).1,
          real_inner_comm (N t) (curveVelocity I γ t), hN.inner_curveVelocity t]
        ring
      · rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          (hHo t).1 j₀, hN.norm_eq_one t, hHN j₀ t, hNH j₀ t]
        ring
    · rw [rotatedFrame_of_ne H_fr N θ hm hj, rotatedNormal_def]
      refine ⟨((mem_horDistribution_iff).mp (hHH t j)).1, ?_⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, (hHo t).2 (Ne.symm hj),
        hNH j t]
      ring

/-! ### 2. Rotations of a normal field, Definition 1.6, and Remark 1.7 -/

variable (I) in
/-- $Z$ is a *rotation of $N$* along $\gamma$ if there exists a smooth unit section
$H \in \Gamma(\mathcal{H}(N))$ such that $H, N, Z$ are everywhere linearly dependent
(Section 1, lines 138–142). -/
def IsRotationOf (γ : ℝ → M)
    (N Z : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  ∃ H : ∀ t : ℝ, TangentSpace I (γ t),
    IsSmoothSectionAlong I γ H ∧ (∀ t, ‖H t‖ = 1) ∧
    (∀ t, H t ∈ horDistribution I γ N t) ∧
    ∀ t : ℝ, ¬ LinearIndependent ℝ ![H t, N t, Z t]

omit [FiniteDimensional ℝ E] in
/-- **Smooth angle extraction**: if $Z$ is a smooth unit normal rotation of $N$ with axis $H$,
then $Z = -\sin(\theta) H + \cos(\theta) N$ for a $C^\infty$ angle function
$\theta : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_smooth_angle_of_isRotationOf {γ : ℝ → M}
    {N Z H : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) (hZ : IsUnitNormalAlong I γ Z)
    (hHs : IsSmoothSectionAlong I γ H) (hH1 : ∀ t, ‖H t‖ = 1)
    (hHH : ∀ t, H t ∈ horDistribution I γ N t)
    (hdep : ∀ t : ℝ, ¬ LinearIndependent ℝ ![H t, N t, Z t]) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ t : ℝ, Z t = rotatedNormal I N H θ t := by
  have hNH : ∀ t, ⟪N t, H t⟫_ℝ = 0 := fun t ↦ ((mem_horDistribution_iff).mp (hHH t)).2
  have hHN : ∀ t, ⟪H t, N t⟫_ℝ = 0 := fun t ↦ by rw [real_inner_comm, hNH t]
  have hon (t : ℝ) : Orthonormal ℝ ![H t, N t] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [hH1 t]
    · simp [hHN t]
    · simp [hNH t]
    · simp [hN.norm_eq_one t]
  have hZ_decomp (t : ℝ) : Z t = ⟪Z t, H t⟫_ℝ • H t + ⟪Z t, N t⟫_ℝ • N t := by
    have hspan : ∃ a b : ℝ, a • H t + b • N t = Z t := by
      by_contra hnot
      apply hdep t
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hg
      have hg2 : g 2 = 0 := by
        by_contra h2
        apply hnot
        refine ⟨-(g 2)⁻¹ * g 0, -(g 2)⁻¹ * g 1, ?_⟩
        have h1 : g 2 • Z t = -(g 0 • H t + g 1 • N t) := eq_neg_of_add_eq_zero_right hg
        symm
        calc Z t = (g 2)⁻¹ • (g 2 • Z t) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
          _ = (g 2)⁻¹ • (-(g 0 • H t + g 1 • N t)) := by rw [h1]
          _ = (-(g 2)⁻¹ * g 0) • H t + (-(g 2)⁻¹ * g 1) • N t := by module
      rw [hg2, zero_smul, add_zero] at hg
      have h01 := Fintype.linearIndependent_iff.mp (hon t).linearIndependent ![g 0, g 1]
        (by rw [Fin.sum_univ_two]; exact hg)
      intro i
      fin_cases i
      · exact h01 0
      · exact h01 1
      · exact hg2
    obtain ⟨a, b, ha⟩ := hspan
    have ha0 : a = ⟪Z t, H t⟫_ℝ := by
      rw [← ha, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hH1 t, hNH t]
      ring
    have ha1 : b = ⟪Z t, N t⟫_ℝ := by
      rw [← ha, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hN.norm_eq_one t, hHN t]
      ring
    rw [ha0, ha1] at ha
    exact ha.symm
  let c : ℝ → ℝ := fun t ↦ ⟪Z t, N t⟫_ℝ
  let s : ℝ → ℝ := fun t ↦ -⟪Z t, H t⟫_ℝ
  have hc : ContDiff ℝ ∞ c := hZ.smooth.contDiff_inner hN.smooth
  have hs : ContDiff ℝ ∞ s := (hZ.smooth.contDiff_inner hHs).neg
  have hunit (t : ℝ) : c t ^ 2 + s t ^ 2 = 1 := by
    have hnorm := congrArg (fun v ↦ ⟪v, v⟫_ℝ) (hZ_decomp t)
    rw [real_inner_self_eq_norm_sq, hZ.norm_eq_one t, one_pow] at hnorm
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hH1 t, hN.norm_eq_one t,
      hHN t, hNH t] at hnorm
    dsimp only [c, s]
    nlinarith
  obtain ⟨θ, hθ_sm, hθ_cs⟩ := exists_smooth_angle_lift_of_sq_add_sq_eq_one hc hs hunit
  refine ⟨θ, hθ_sm, fun t ↦ ?_⟩
  rw [rotatedNormal_def, (hθ_cs t).1, (hθ_cs t).2]
  dsimp only [c, s]
  rw [neg_neg, ← hZ_decomp t]

variable (I) in
/-- **Definition 1.6 (parallel rotation)**: $H$ is parallel with respect to the induced
connection on $\mathcal{H}(N)$. -/
def IsParallelRotationWith (γ : ℝ → M)
    (N H : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  IsParallelInDistribution I (horDistribution I γ N) H

theorem isParallelRotationWith_def (γ : ℝ → M)
    (N H : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsParallelRotationWith I γ N H ↔
      IsParallelInDistribution I (horDistribution I γ N) H :=
  Iff.rfl

/-- **Definition 1.6 (closed rotation)**: $\theta(\ell) - \theta(0) = 2n\pi$ for some
$n \in \mathbb{Z}$. -/
def IsClosedRotationAngle (ℓ : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∃ n : ℤ, θ ℓ - θ 0 = 2 * (n : ℝ) * Real.pi

theorem isClosedRotationAngle_def (ℓ : ℝ) (θ : ℝ → ℝ) :
    IsClosedRotationAngle ℓ θ ↔ ∃ n : ℤ, θ ℓ - θ 0 = 2 * (n : ℝ) * Real.pi :=
  Iff.rfl

/-- **Remark 1.7(1)**: If $\dim M = 3$, then every smooth unit normal vector field $Z$ along
$\gamma$ is a parallel rotation of $N$. -/
theorem isParallelRotation_of_finrank_eq_three (hm : Module.finrank ℝ E = 3)
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N Z : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) (hZ : IsUnitNormalAlong I γ Z) :
    ∃ (H : ∀ t : ℝ, TangentSpace I (γ t)) (θ : ℝ → ℝ),
      IsSmoothSectionAlong I γ H ∧ (∀ t, ‖H t‖ = 1) ∧
      (∀ t, H t ∈ horDistribution I γ N t) ∧
      IsParallelRotationWith I γ N H ∧
      ContDiff ℝ ∞ θ ∧ ∀ t : ℝ, Z t = rotatedNormal I N H θ t := by
  let U : Fin 2 → ∀ t : ℝ, TangentSpace I (γ t) := ![curveVelocity I γ, N]
  have hhor : horDistribution I γ N = orthoComplSpan U := horDistribution_def γ N
  have hdim : Module.finrank ℝ (orthoComplSpan U 0) = 1 := by
    rw [← congrFun hhor 0, finrank_horDistribution hγ hN 0, hm]
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E - 2)) ℝ (orthoComplSpan U 0) :=
    (stdOrthonormalBasis ℝ (orthoComplSpan U 0)).reindex (finCongr (by rw [hdim, hm]))
  have hUs : ∀ i : Fin 2, IsSmoothSectionAlong I γ (U i) := fun i ↦ by
    fin_cases i
    · exact isSmoothSectionAlong_curveVelocity hγ.contMDiff
    · exact hN.smooth
  have hUo : ∀ t, Orthonormal ℝ (fun i : Fin 2 ↦ U i t) := fun t ↦ by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [U, hγ.norm_curveVelocity t]
    · simp [U, real_inner_comm, hN.inner_curveVelocity t]
    · simp [U, hN.inner_curveVelocity t]
    · simp [U, hN.norm_eq_one t]
  obtain ⟨H_fr, hHs, hHo, _, hHp⟩ :=
    exists_parallel_orthonormalFrame_orthoComplSpan hγ.contMDiff hUs hUo 0 b₀
  let j₀ : Fin (Module.finrank ℝ E - 2) := ⟨0, by omega⟩
  let H : ∀ t : ℝ, TangentSpace I (γ t) := H_fr j₀
  have hH_par : IsParallelRotationWith I γ N H := by
    change IsParallelInDistribution I (horDistribution I γ N) H
    rw [hhor]
    exact hHp j₀
  have hH_mem : ∀ t, H t ∈ horDistribution I γ N t := fun t ↦
    ((isParallelInDistribution_def (horDistribution I γ N) H).mp hH_par).1 t
  have hH1 : ∀ t, ‖H t‖ = 1 := fun t ↦ (hHo t).1 j₀
  have hdep (t : ℝ) : ¬ LinearIndependent ℝ ![H t, N t, Z t] := by
    intro hli
    have hEH : ⟪curveVelocity I γ t, H t⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hH_mem t)).1
    have hNH : ⟪N t, H t⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hH_mem t)).2
    have hHE : ⟪H t, curveVelocity I γ t⟫_ℝ = 0 := by rw [real_inner_comm, hEH]
    have hHN : ⟪H t, N t⟫_ℝ = 0 := by rw [real_inner_comm, hNH]
    have hEN : ⟪curveVelocity I γ t, N t⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact hN.inner_curveVelocity t
    have hon3 : Orthonormal ℝ ![curveVelocity I γ t, H t, N t] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j
      · simp [hγ.norm_curveVelocity t]
      · simp [hEH]
      · simp [hEN]
      · simp [hHE]
      · simp [hH1 t]
      · simp [hHN]
      · simp [hN.inner_curveVelocity t]
      · simp [hNH]
      · simp [hN.norm_eq_one t]
    have htop : Submodule.span ℝ (Set.range ![curveVelocity I γ t, H t, N t]) = ⊤ :=
      hon3.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) (γ t), hm])
    have hZ_eq : Z t = ⟪Z t, H t⟫_ℝ • H t + ⟪Z t, N t⟫_ℝ • N t := by
      let b : Module.Basis (Fin 3) ℝ (TangentSpace I (γ t)) :=
        Module.Basis.mk hon3.linearIndependent htop.ge
      have hr : b.repr (Z t) 0 • curveVelocity I γ t + b.repr (Z t) 1 • H t +
          b.repr (Z t) 2 • N t = Z t := by
        have hsr := b.sum_repr (Z t)
        rw [Fin.sum_univ_three] at hsr
        have hb0 : b 0 = curveVelocity I γ t := by simp [b]
        have hb1 : b 1 = H t := by simp [b]
        have hb2 : b 2 = N t := by simp [b]
        rw [hb0, hb1, hb2] at hsr
        exact hsr
      have hc0 : b.repr (Z t) 0 = 0 := by
        have hi := congrArg (fun v ↦ ⟪v, curveVelocity I γ t⟫_ℝ) hr
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hγ.norm_curveVelocity t, hHE,
          hN.inner_curveVelocity t, hZ.inner_curveVelocity t] at hi
        linarith
      have hc1 : b.repr (Z t) 1 = ⟪Z t, H t⟫_ℝ := by
        have hi := congrArg (fun v ↦ ⟪v, H t⟫_ℝ) hr
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hEH, real_inner_self_eq_norm_sq, hH1 t, hNH] at hi
        linarith
      have hc2 : b.repr (Z t) 2 = ⟪Z t, N t⟫_ℝ := by
        have hi := congrArg (fun v ↦ ⟪v, N t⟫_ℝ) hr
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hEN, hHN, real_inner_self_eq_norm_sq, hN.norm_eq_one t] at hi
        linarith
      rw [hc0, hc1, hc2, zero_smul, zero_add] at hr
      exact hr.symm
    have h0 := Fintype.linearIndependent_iff.mp hli ![⟪Z t, H t⟫_ℝ, ⟪Z t, N t⟫_ℝ, -1]
      (by
        rw [Fin.sum_univ_three]
        change ⟪Z t, H t⟫_ℝ • H t + ⟪Z t, N t⟫_ℝ • N t + (-1 : ℝ) • Z t = 0
        rw [show ⟪Z t, H t⟫_ℝ • H t + ⟪Z t, N t⟫_ℝ • N t + (-1 : ℝ) • Z t =
            (⟪Z t, H t⟫_ℝ • H t + ⟪Z t, N t⟫_ℝ • N t) - Z t by module, ← hZ_eq, sub_self]) 2
    norm_num at h0
  obtain ⟨θ, hθ_sm, hθ_eq⟩ :=
    exists_smooth_angle_of_isRotationOf hN hZ (hHs j₀) hH1 hH_mem hdep
  exact ⟨H, θ, hHs j₀, hH1, hH_mem, hH_par, hθ_sm, hθ_eq⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Remark 1.7(2)**: If $\gamma$ is closed and $N, Z, H$ are $\ell$-periodic along $\gamma$,
then any continuous rotation angle $\theta$ satisfies $\theta(\ell) - \theta(0) = 2n\pi$ for some
$n \in \mathbb{Z}$. -/
theorem isClosedRotationAngle_of_periodic {γ : ℝ → M} {ℓ : ℝ}
    {N Z H : ∀ t : ℝ, TangentSpace I (γ t)}
    (hNp : IsPeriodicAlong I γ ℓ N) (hZp : IsPeriodicAlong I γ ℓ Z)
    (hHp : IsPeriodicAlong I γ ℓ H)
    (hN1 : ∀ t, ‖N t‖ = 1) (hH1 : ∀ t, ‖H t‖ = 1)
    (hHH : ∀ t, H t ∈ horDistribution I γ N t)
    {θ : ℝ → ℝ} (hθ_eq : ∀ t : ℝ, Z t = rotatedNormal I N H θ t) :
    IsClosedRotationAngle ℓ θ := by
  have hNH : ⟪N 0, H 0⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hHH 0)).2
  have hHN : ⟪H 0, N 0⟫_ℝ = 0 := by rw [real_inner_comm, hNH]
  have hZ0 : Z (0 + ℓ) = rotatedNormal I N H θ (0 + ℓ) := hθ_eq (0 + ℓ)
  have hcast := congrArg (tangentSpaceCast I (γ (0 + ℓ)) (γ 0)) hZ0
  rw [hZp.tangentSpaceCast_eq 0, rotatedNormal_def, map_add, map_smul, map_smul,
    hHp.tangentSpaceCast_eq 0, hNp.tangentSpaceCast_eq 0, zero_add] at hcast
  have hZ0_eq : Z 0 = -(Real.sin (θ 0)) • H 0 + (Real.cos (θ 0)) • N 0 := hθ_eq 0
  have heq : -(Real.sin (θ ℓ)) • H 0 + (Real.cos (θ ℓ)) • N 0 =
      -(Real.sin (θ 0)) • H 0 + (Real.cos (θ 0)) • N 0 := hcast.symm.trans hZ0_eq
  have hcos : Real.cos (θ ℓ) = Real.cos (θ 0) := by
    have hi := congrArg (fun v ↦ ⟪v, N 0⟫_ℝ) heq
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hHN, real_inner_self_eq_norm_sq, hN1 0] at hi
    linarith
  have hsin : Real.sin (θ ℓ) = Real.sin (θ 0) := by
    have hi := congrArg (fun v ↦ ⟪v, H 0⟫_ℝ) heq
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hH1 0, hNH] at hi
    linarith
  exact cos_eq_and_sin_eq_iff.mp ⟨hcos, hsin⟩

/-! ### 3. Lemma 4.1 and Remark 1.9 -/

/-- **Lemma 4.1**: Transformation of the curvature vectors
$K_g(\theta)$, $K_n(\theta)$, and $T_g(\theta)$ under a normal rotation
$N(\theta) = -\sin(\theta) H_1 + \cos(\theta) N$. -/
theorem frameRotation_curvatureVecs {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hHs : ∀ j, IsSmoothSectionAlong I γ (H_fr j))
    (hHo : ∀ t, Orthonormal ℝ (fun j ↦ H_fr j t))
    (hHH : ∀ t j, H_fr j t ∈ horDistribution I γ N t)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hm : 3 ≤ Module.finrank ℝ E) (t : ℝ) :
    let j₀ : Fin (Module.finrank ℝ E - 2) := ⟨0, by omega⟩
    let Nθ := rotatedNormal I N (H_fr j₀) θ
    let Hθ := rotatedFrame I H_fr N θ hm
    let κg := fun j ↦ ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H_fr j t⟫_ℝ
    let κn := normalCurvature I γ N t
    let τg := fun j ↦ ⟪geodesicTorsionVec I γ N t, H_fr j t⟫_ℝ
    let μ := fun j ↦ ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j) t, H_fr j₀ t⟫_ℝ
    (geodesicCurvatureVec I γ Nθ t =
      (κg j₀ * Real.cos (θ t) + κn * Real.sin (θ t)) • Hθ j₀ t +
        ∑ j ∈ Finset.univ.erase j₀, κg j • Hθ j t) ∧
    (normalCurvatureVec I γ Nθ t =
      (-(κg j₀ * Real.sin (θ t)) + κn * Real.cos (θ t)) • Nθ t) ∧
    (geodesicTorsionVec I γ Nθ t =
      (deriv θ t + τg j₀) • Hθ j₀ t +
        ∑ j ∈ Finset.univ.erase j₀,
          (τg j * Real.cos (θ t) - μ j * Real.sin (θ t)) • Hθ j t) := by
  intro j₀ Nθ Hθ κg κn τg μ
  have hNθ : IsUnitNormalAlong I γ Nθ :=
    isUnitNormalAlong_rotatedNormal hN (hHs j₀) (fun s ↦ (hHo s).1 j₀) (fun s ↦ hHH s j₀) hθ
  obtain ⟨_, hHθo, hHθH⟩ := rotatedFrame_properties hN hHs hHo hHH hθ hm
  have hH1_eq : Hθ j₀ t = Real.cos (θ t) • H_fr j₀ t + Real.sin (θ t) • N t := by
    change rotatedFrame I H_fr N θ hm ⟨0, by omega⟩ t = _
    rw [rotatedFrame_zero, rotatedAxis_def]
  have hHj_eq {j : Fin (Module.finrank ℝ E - 2)} (hj : j ≠ j₀) : Hθ j t = H_fr j t :=
    rotatedFrame_of_ne H_fr N θ hm hj t
  have hDE_H1 : ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, Hθ j₀ t⟫_ℝ =
      κg j₀ * Real.cos (θ t) + κn * Real.sin (θ t) := by
    rw [hH1_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    dsimp only [κg, κn]
    rw [normalCurvature_def]
    ring
  have hDE_Hj {j : Fin (Module.finrank ℝ E - 2)} (hj : j ≠ j₀) :
      ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, Hθ j t⟫_ℝ = κg j := by
    rw [hHj_eq hj]
  have hDE_Nθ : normalCurvature I γ Nθ t = -(κg j₀ * Real.sin (θ t)) + κn * Real.cos (θ t) := by
    rw [normalCurvature_def]
    have hNθ_eq : Nθ t = -(Real.sin (θ t)) • H_fr j₀ t + (Real.cos (θ t)) • N t :=
      rotatedNormal_def N (H_fr j₀) θ t
    rw [hNθ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    dsimp only [κg, κn]
    rw [normalCurvature_def]
    ring
  have hγd := hγ.contMDiff.mdifferentiable (by simp) t
  have hsin_d : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ t) * deriv θ t) t := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (θ t)).comp t (hθ.differentiable (by simp) t).hasDerivAt
  have hcos_d : HasDerivAt (fun s ↦ Real.cos (θ s)) (-(Real.sin (θ t) * deriv θ t)) t := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (θ t)).comp t (hθ.differentiable (by simp) t).hasDerivAt
  have hDNθ : alongCurve (leviCivitaConnection I M) γ Nθ t =
      -(deriv θ t • Hθ j₀ t) - Real.sin (θ t) •
        alongCurve (leviCivitaConnection I M) γ (H_fr j₀) t +
        Real.cos (θ t) • alongCurve (leviCivitaConnection I M) γ N t := by
    have hsin_neg_d : HasDerivAt (fun s ↦ -Real.sin (θ s)) (-(Real.cos (θ t) * deriv θ t)) t :=
      hsin_d.neg
    have h1 := alongCurve_smul (leviCivitaConnection I M) γ (H_fr j₀) (fun s ↦ -Real.sin (θ s))
      hsin_neg_d.differentiableAt ((hHs j₀).differentiableAt_sectionCoord t)
    have h2 := alongCurve_smul (leviCivitaConnection I M) γ N (fun s ↦ Real.cos (θ s))
      hcos_d.differentiableAt (hN.smooth.differentiableAt_sectionCoord t)
    have h3 := alongCurve_add (leviCivitaConnection I M) γ
      (fun s ↦ -Real.sin (θ s) • H_fr j₀ s) (fun s ↦ Real.cos (θ s) • N s)
      ((IsSmoothSectionAlong.smul (Real.contDiff_sin.comp hθ).neg
        (hHs j₀)).differentiableAt_sectionCoord t)
      ((IsSmoothSectionAlong.smul (Real.contDiff_cos.comp hθ)
        hN.smooth).differentiableAt_sectionCoord t)
    rw [hsin_neg_d.deriv] at h1
    rw [hcos_d.deriv] at h2
    calc alongCurve (leviCivitaConnection I M) γ Nθ t
        = alongCurve (leviCivitaConnection I M) γ
            (fun s ↦ -Real.sin (θ s) • H_fr j₀ s + Real.cos (θ s) • N s) t := rfl
      _ = _ := by
          rw [h3, h1, h2, hH1_eq]
          module
  have hDH1_H1 : ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j₀) t, H_fr j₀ t⟫_ℝ = 0 := by
    have hunit : IsUnitNormalAlong I γ (H_fr j₀) :=
      (isUnitNormalAlong_def γ (H_fr j₀)).mpr
        ⟨hHs j₀, fun s ↦ (hHo s).1 j₀, fun s ↦ by
          rw [real_inner_comm]; exact ((mem_horDistribution_iff).mp (hHH s j₀)).1⟩
    exact hunit.inner_alongCurve_self t
  have hDN_H1 : ⟪alongCurve (leviCivitaConnection I M) γ N t, H_fr j₀ t⟫_ℝ = -τg j₀ := by
    rw [alongCurve_unitNormal_eq_sub hγ hN t, inner_sub_left, inner_neg_left,
      real_inner_smul_left, ((mem_horDistribution_iff).mp (hHH t j₀)).1, mul_zero, neg_zero,
      zero_sub]
  have hDH1_N : ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j₀) t, N t⟫_ℝ = τg j₀ := by
    rw [alongCurve_frame_eq hγ hN hHs hHH j₀ t, inner_add_left, inner_add_left,
      inner_neg_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (N t) (curveVelocity I γ t), hN.inner_curveVelocity t, mul_zero, neg_zero,
      zero_add, real_inner_self_eq_norm_sq, hN.norm_eq_one t, one_pow, mul_one,
      real_inner_comm (N t), ((mem_horDistribution_iff).mp (tangentialProj_mem _ _ t)).2, add_zero]
  have hTg_H1 : ⟪geodesicTorsionVec I γ Nθ t, Hθ j₀ t⟫_ℝ = deriv θ t + τg j₀ := by
    rw [geodesicTorsionVec_def, inner_neg_left, inner_tangentialProj_eq_self_of_mem (hHθH t j₀),
      hDNθ]
    change -⟪-(deriv θ t • Hθ j₀ t) -
        Real.sin (θ t) • alongCurve (leviCivitaConnection I M) γ (H_fr j₀) t +
        Real.cos (θ t) • alongCurve (leviCivitaConnection I M) γ N t, Hθ j₀ t⟫_ℝ = _
    have hH1_norm : ⟪Hθ j₀ t, Hθ j₀ t⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (hHθo t).1 j₀, one_pow]
    rw [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left, hH1_norm, mul_one]
    rw [hH1_eq, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left,
      hDH1_H1, hDH1_N, hDN_H1, hN.inner_alongCurve_self t]
    have hsc := Real.sin_sq_add_cos_sq (θ t)
    calc -(-deriv θ t -
          (Real.sin (θ t) * (Real.cos (θ t) * 0) + Real.sin (θ t) * (Real.sin (θ t) * τg j₀)) +
          (Real.cos (θ t) * (Real.cos (θ t) * -τg j₀) + Real.sin (θ t) * (Real.cos (θ t) * 0)))
        = deriv θ t + (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) * τg j₀ := by ring
      _ = deriv θ t + τg j₀ := by rw [hsc, one_mul]
  have hTg_Hj {j : Fin (Module.finrank ℝ E - 2)} (hj : j ≠ j₀) :
      ⟪geodesicTorsionVec I γ Nθ t, Hθ j t⟫_ℝ = τg j * Real.cos (θ t) - μ j * Real.sin (θ t) := by
    rw [geodesicTorsionVec_def, inner_neg_left, inner_tangentialProj_eq_self_of_mem (hHθH t j),
      hDNθ]
    change -⟪-(deriv θ t • Hθ j₀ t) -
        Real.sin (θ t) • alongCurve (leviCivitaConnection I M) γ (H_fr j₀) t +
        Real.cos (θ t) • alongCurve (leviCivitaConnection I M) γ N t, Hθ j t⟫_ℝ = _
    have hH1_Hj : ⟪Hθ j₀ t, Hθ j t⟫_ℝ = 0 := (hHθo t).2 (Ne.symm hj)
    have hDH1_Hj : ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j₀) t, H_fr j t⟫_ℝ = -μ j := by
      have h0 : (fun s ↦ ⟪H_fr j₀ s, H_fr j s⟫_ℝ) = fun _ ↦ 0 :=
        funext fun s ↦ (hHo s).2 (Ne.symm hj)
      have hd := (isMetricCompatible_leviCivitaConnection (I := I)
        (M := M)).hasDerivAt_inner_alongCurve hγd
          ((hHs j₀).differentiableAt_sectionCoord t) ((hHs j).differentiableAt_sectionCoord t)
      have hconst : HasDerivAt (fun s ↦ ⟪H_fr j₀ s, H_fr j s⟫_ℝ) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h0))
      have hsum := hd.unique hconst
      dsimp only [μ]
      rw [real_inner_comm (alongCurve (leviCivitaConnection I M) γ (H_fr j) t) (H_fr j₀ t)] at hsum
      linarith
    have hDN_Hj : ⟪alongCurve (leviCivitaConnection I M) γ N t, H_fr j t⟫_ℝ = -τg j := by
      rw [alongCurve_unitNormal_eq_sub hγ hN t, inner_sub_left, inner_neg_left,
        real_inner_smul_left, ((mem_horDistribution_iff).mp (hHH t j)).1, mul_zero, neg_zero,
        zero_sub]
    rw [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left, hH1_Hj, mul_zero,
      neg_zero, zero_sub, hHj_eq hj, real_inner_smul_left, real_inner_smul_left, hDH1_Hj, hDN_Hj]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [geodesicCurvatureVec_eq_sum hγ hNθ hHθo hHθH t,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hDE_H1]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hDE_Hj (Finset.ne_of_mem_erase hj)]
  · rw [normalCurvatureVec_eq_smul hNθ t, hDE_Nθ]
  · rw [geodesicTorsionVec_eq_sum hγ hNθ hHθo hHθH t,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hTg_H1]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hTg_Hj (Finset.ne_of_mem_erase hj)]

/-- **Remark 1.9**: If $\gamma$ is a line of curvature of $S$ ($T_g(N_S) = 0$) and
$P = N_S(\theta)$ is a parallel rotation of $N_S$ along $H_1$, then $H_1(\theta)$ is parallel in
$\mathcal{H}(P)$. -/
theorem isParallelInDistribution_rotatedAxis_of_lineOfCurvature
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N_S H₁ : ∀ t : ℝ, TangentSpace I (γ t)} (hN_S : IsUnitNormalAlong I γ N_S)
    (hH₁s : IsSmoothSectionAlong I γ H₁) (hH₁1 : ∀ t, ‖H₁ t‖ = 1)
    (hH₁H : ∀ t, H₁ t ∈ horDistribution I γ N_S t)
    (hH₁par : IsParallelRotationWith I γ N_S H₁)
    (hTg0 : ∀ t, geodesicTorsionVec I γ N_S t = 0)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    IsParallelInDistribution I (horDistribution I γ (rotatedNormal I N_S H₁ θ))
      (rotatedAxis I H₁ N_S θ) := by
  have hP : IsUnitNormalAlong I γ (rotatedNormal I N_S H₁ θ) :=
    isUnitNormalAlong_rotatedNormal hN_S hH₁s hH₁1 hH₁H hθ
  have hmem (t : ℝ) : rotatedAxis I H₁ N_S θ t ∈
      horDistribution I γ (rotatedNormal I N_S H₁ θ) t := by
    rw [mem_horDistribution_iff, rotatedAxis_def, rotatedNormal_def]
    have hNH : ⟪N_S t, H₁ t⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hH₁H t)).2
    have hHN : ⟪H₁ t, N_S t⟫_ℝ = 0 := by rw [real_inner_comm, hNH]
    refine ⟨?_, ?_⟩
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        ((mem_horDistribution_iff).mp (hH₁H t)).1, real_inner_comm (N_S t) (curveVelocity I γ t),
        hN_S.inner_curveVelocity t]
      ring
    · rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hH₁1 t, hN_S.norm_eq_one t, hHN, hNH]
      ring
  rw [isParallelInDistribution_def]
  refine ⟨hmem, fun t ↦ ?_⟩
  rw [inducedCovDeriv_def, tangentialProj_horDistribution hγ hP]
  have hγd := hγ.contMDiff.mdifferentiable (by simp) t
  have hcos_d : HasDerivAt (fun s ↦ Real.cos (θ s)) (-(Real.sin (θ t) * deriv θ t)) t := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (θ t)).comp t (hθ.differentiable (by simp) t).hasDerivAt
  have hsin_d : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ t) * deriv θ t) t := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (θ t)).comp t (hθ.differentiable (by simp) t).hasDerivAt
  have hDH1 : alongCurve (leviCivitaConnection I M) γ H₁ t =
      -(⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H₁ t⟫_ℝ •
        curveVelocity I γ t) := by
    have hpar0 : tangentialProj (horDistribution I γ N_S)
        (alongCurve (leviCivitaConnection I M) γ H₁) t = 0 := by
      have hp := ((isParallelInDistribution_def (horDistribution I γ N_S) H₁).mp hH₁par).2 t
      rwa [inducedCovDeriv_def] at hp
    rw [tangentialProj_horDistribution hγ hN_S] at hpar0
    have hE : ⟪alongCurve (leviCivitaConnection I M) γ H₁ t, curveVelocity I γ t⟫_ℝ =
        -⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H₁ t⟫_ℝ := by
      have h0 : (fun s ↦ ⟪H₁ s, curveVelocity I γ s⟫_ℝ) = fun _ ↦ 0 := funext fun s ↦ by
        rw [real_inner_comm]; exact ((mem_horDistribution_iff).mp (hH₁H s)).1
      have hd := (isMetricCompatible_leviCivitaConnection (I := I)
        (M := M)).hasDerivAt_inner_alongCurve hγd
          (hH₁s.differentiableAt_sectionCoord t)
          ((isSmoothSectionAlong_curveVelocity hγ.contMDiff).differentiableAt_sectionCoord t)
      have hconst : HasDerivAt (fun s ↦ ⟪H₁ s, curveVelocity I γ s⟫_ℝ) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h0))
      have hsum := hd.unique hconst
      rw [real_inner_comm (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t)
        (H₁ t)] at hsum
      linarith
    have hN0 : ⟪alongCurve (leviCivitaConnection I M) γ H₁ t, N_S t⟫_ℝ = 0 := by
      have h0 : (fun s ↦ ⟪H₁ s, N_S s⟫_ℝ) = fun _ ↦ 0 := funext fun s ↦ by
        rw [real_inner_comm]; exact ((mem_horDistribution_iff).mp (hH₁H s)).2
      have hd := (isMetricCompatible_leviCivitaConnection (I := I)
        (M := M)).hasDerivAt_inner_alongCurve hγd
          (hH₁s.differentiableAt_sectionCoord t) (hN_S.smooth.differentiableAt_sectionCoord t)
      have hconst : HasDerivAt (fun s ↦ ⟪H₁ s, N_S s⟫_ℝ) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h0))
      have hsum := hd.unique hconst
      have hDN_H : ⟪H₁ t, alongCurve (leviCivitaConnection I M) γ N_S t⟫_ℝ = 0 := by
        rw [alongCurve_unitNormal_eq_sub hγ hN_S t, hTg0 t, sub_zero, inner_neg_right,
          real_inner_smul_right, real_inner_comm (curveVelocity I γ t) (H₁ t),
          ((mem_horDistribution_iff).mp (hH₁H t)).1, mul_zero, neg_zero]
      linarith
    rw [hE, hN0, zero_smul, sub_zero, neg_smul, sub_neg_eq_add] at hpar0
    exact eq_neg_of_add_eq_zero_left hpar0
  have hDN : alongCurve (leviCivitaConnection I M) γ N_S t =
      -(normalCurvature I γ N_S t • curveVelocity I γ t) := by
    rw [alongCurve_unitNormal_eq_sub hγ hN_S t, hTg0 t, sub_zero]
  have h1 := alongCurve_smul (leviCivitaConnection I M) γ H₁ (fun s ↦ Real.cos (θ s))
    hcos_d.differentiableAt (hH₁s.differentiableAt_sectionCoord t)
  have h2 := alongCurve_smul (leviCivitaConnection I M) γ N_S (fun s ↦ Real.sin (θ s))
    hsin_d.differentiableAt (hN_S.smooth.differentiableAt_sectionCoord t)
  rw [hcos_d.deriv] at h1
  rw [hsin_d.deriv] at h2
  have h3 := alongCurve_add (leviCivitaConnection I M) γ
    (fun s ↦ Real.cos (θ s) • H₁ s) (fun s ↦ Real.sin (θ s) • N_S s)
    ((IsSmoothSectionAlong.smul (Real.contDiff_cos.comp hθ) hH₁s).differentiableAt_sectionCoord t)
    ((IsSmoothSectionAlong.smul (Real.contDiff_sin.comp hθ)
      hN_S.smooth).differentiableAt_sectionCoord t)
  have hD_axis : alongCurve (leviCivitaConnection I M) γ (rotatedAxis I H₁ N_S θ) t =
      (-(Real.cos (θ t) *
          ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H₁ t⟫_ℝ +
          Real.sin (θ t) * normalCurvature I γ N_S t)) • curveVelocity I γ t +
        deriv θ t • rotatedNormal I N_S H₁ θ t := by
    calc alongCurve (leviCivitaConnection I M) γ (rotatedAxis I H₁ N_S θ) t
        = alongCurve (leviCivitaConnection I M) γ
            (fun s ↦ Real.cos (θ s) • H₁ s + Real.sin (θ s) • N_S s) t := rfl
      _ = _ := by
          rw [h3, h1, h2, hDH1, hDN, rotatedNormal_def]
          simp only [smul_add, smul_neg, neg_smul, add_smul, smul_smul]
          module
  rw [hD_axis]
  have hPN : ⟪rotatedNormal I N_S H₁ θ t, curveVelocity I γ t⟫_ℝ = 0 := hP.inner_curveVelocity t
  have hγP : ⟪curveVelocity I γ t, rotatedNormal I N_S H₁ θ t⟫_ℝ = 0 := by
    rw [real_inner_comm, hPN]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hγ.norm_curveVelocity t, one_pow, mul_one, hγP, mul_zero, zero_add, hPN, mul_zero,
    add_zero, real_inner_self_eq_norm_sq, hP.norm_eq_one t, one_pow, mul_one]
  abel

end RotatingNormalSection

end Papers.arxiv_2308_12684
