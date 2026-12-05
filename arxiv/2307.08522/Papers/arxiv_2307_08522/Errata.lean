module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yongli Song, Yonghui Xia,
   "Constant vorticity two-layer water flows in the \beta-plane approximation with centripetal
   forces", arXiv:2307.08522 (v2), https://arxiv.org/abs/2307.08522. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08522.VorticityPDE

/-!
# Source Discrepancy Counterexamples (`arXiv:2307.08522v2`)

Compiling counterexamples on genuine $\beta$-plane fluid domains disproving each literal
mathematical discrepancy in `3D_wave_8_Aug-2023.tex`
(`arXiv:2307.08522v2`) while satisfying all standing assumptions of the paper.

## Main declarations

* `Papers.«arxiv-2307.08522».exists_counterexample_modifiedPressurePaperLiteral`
* `Papers.«arxiv-2307.08522».exists_counterexample_theorem1_pressure_sign`
* `Papers.«arxiv-2307.08522».exists_counterexample_theorem2_pressure_formula`
* `Papers.«arxiv-2307.08522».exists_counterexample_remark33_and_remark35_density_factor`
* `Papers.«arxiv-2307.08522».exists_counterexample_remark34_unmonotone_divergence`

## Source correspondence

* Unnumbered modified-pressure display preceding Eq. (2.3) (`arXiv:2307.08522v2`,
  Section 2): `Papers.«arxiv-2307.08522».exists_counterexample_modifiedPressurePaperLiteral`.
* Theorem 3.1 and Eq. (3.5) (`arXiv:2307.08522v2`, Section 3):
  `Papers.«arxiv-2307.08522».exists_counterexample_theorem1_pressure_sign`.
* Theorem 3.3 (`arXiv:2307.08522v2`, Section 3):
  `Papers.«arxiv-2307.08522».exists_counterexample_theorem2_pressure_formula`.
* Remarks 3.4 and 3.6 (`arXiv:2307.08522v2`, Section 3):
  `Papers.«arxiv-2307.08522».exists_counterexample_remark33_and_remark35_density_factor`.
* Remark 3.5 (`arXiv:2307.08522v2`, Section 3):
  `Papers.«arxiv-2307.08522».exists_counterexample_remark34_unmonotone_divergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_08522

open EuclideanSpace IncompressibleNavierStokes Metric Set TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Private steady zonal flow and calculus helpers -/

private def zonalSteadyVel : Vec3 → ℝ → Vec3 := fun _ _ ↦ spatialPos (-1) 0 0

private def linearVerticalPressure (α c : ℝ) : Vec3 → ℝ → ℝ := fun p _ ↦ α * p 2 + c

private lemma zonalSteadyVel_contDiff :
    ContDiff ℝ 2 (Function.uncurry zonalSteadyVel) := by
  have hfn : Function.uncurry zonalSteadyVel = fun _ : Vec3 × ℝ ↦ spatialPos (-1) 0 0 := rfl
  rw [hfn]; exact contDiff_const

private lemma zonalSteadyVel_spatialDiv (p : Vec3) (t : ℝ) :
    spatialDiv (fun q ↦ zonalSteadyVel q t) p = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three]
  have h0 : (fun q ↦ zonalSteadyVel q t 0) = fun _ ↦ (-1 : ℝ) := rfl
  have h1 : (fun q ↦ zonalSteadyVel q t 1) = fun _ ↦ (0 : ℝ) := rfl
  have h2 : (fun q ↦ zonalSteadyVel q t 2) = fun _ ↦ (0 : ℝ) := rfl
  rw [h0, h1, h2]
  simp

private lemma zonalSteadyVel_vecCurl (p : Vec3) (t : ℝ) :
    vecCurl (fun q ↦ zonalSteadyVel q t) p = 0 := by
  ext m
  rw [vecCurl_apply, PiLp.zero_apply]
  have h1 : (fun q ↦ zonalSteadyVel q t (curlIndexPair m).2) =
      fun _ ↦ spatialPos (-1) 0 0 (curlIndexPair m).2 := rfl
  have h2 : (fun q ↦ zonalSteadyVel q t (curlIndexPair m).1) =
      fun _ ↦ spatialPos (-1) 0 0 (curlIndexPair m).1 := rfl
  rw [h1, h2]
  simp

private lemma linearVerticalPressure_contDiff (α c : ℝ) :
    ContDiff ℝ 2 (fun p : Vec3 ↦ linearVerticalPressure α c p 0) := by
  have hp2 : ContDiff ℝ 2 (fun p : Vec3 ↦ p 2) :=
    (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff (n := 2)
  exact (contDiff_const.mul hp2).add contDiff_const

private lemma linearVerticalPressure_fderiv_single (α c : ℝ) (p : Vec3) (t : ℝ) (i : Fin 3) :
    fderiv ℝ (fun q ↦ linearVerticalPressure α c q t) p (single i 1) =
      if i = 2 then α else 0 := by
  have hp2 : HasFDerivAt (fun q : Vec3 ↦ q 2) (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ) p :=
    (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (fun q : Vec3 ↦ linearVerticalPressure α c q t)
      (α • (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ)) p :=
    (hp2.const_mul α).add_const c
  rw [hd.fderiv]
  fin_cases i <;> simp

private lemma isBetaPlaneEulerOn_zonalSteady {ρ c : ℝ} (hρ : 0 < ρ) {I : Set ℝ}
    {D : ℝ → Set Vec3} (hopen_st : IsOpen (layerSpacetime I D))
    (hopen : ∀ t ∈ I, IsOpen (D t)) :
    IsBetaPlaneEulerOn 1 1 1 10 ρ I D zonalSteadyVel
      (linearVerticalPressure (-(11 * ρ)) c) := by
  rw [isBetaPlaneEulerOn_iff_coords]
  refine ⟨hρ, hopen_st, zonalSteadyVel_contDiff.contDiffOn, fun t ht ↦ ?_, fun t ht p hp ↦ ?_⟩
  · refine ⟨hopen t ht, fun p _ ↦ ?_, (linearVerticalPressure_contDiff (-(11 * ρ)) c).contDiffOn⟩
    have hdiv := zonalSteadyVel_spatialDiv p t
    simpa only [spatialDiv_apply, Fin.sum_univ_three] using hdiv
  · have hdt : DifferentiableAt ℝ (fun s ↦ zonalSteadyVel p s) t := differentiableAt_const _
    have hderiv_t : deriv (fun s ↦ zonalSteadyVel p s) t = 0 := deriv_const t _
    have h0 : (fun q ↦ zonalSteadyVel q t 0) = fun _ ↦ (-1 : ℝ) := rfl
    have h1 : (fun q ↦ zonalSteadyVel q t 1) = fun _ ↦ (0 : ℝ) := rfl
    have h2 : (fun q ↦ zonalSteadyVel q t 2) = fun _ ↦ (0 : ℝ) := rfl
    refine ⟨hdt, ?_, ?_, ?_⟩
    · rw [hderiv_t, h0, linearVerticalPressure_fderiv_single]
      simp [zonalSteadyVel]
    · rw [hderiv_t, h1, linearVerticalPressure_fderiv_single]
      simp [zonalSteadyVel]
    · rw [hderiv_t, h2, linearVerticalPressure_fderiv_single]
      simp [zonalSteadyVel]
      have hρ_ne : ρ ≠ 0 := hρ.ne'
      field_simp [hρ_ne]
      ring

private lemma hasConstantVorticityOn_zonalSteady (I : Set ℝ) (D : ℝ → Set Vec3) :
    HasConstantVorticityOn 0 I D zonalSteadyVel := fun t _ p _ ↦ zonalSteadyVel_vecCurl p t

private lemma hasFlatBedKinematicBC_zonalSteady (d : ℝ) (I : Set ℝ) :
    HasFlatBedKinematicBC d I zonalSteadyVel := fun _ _ _ _ ↦ rfl

private lemma hasInterfaceKinematicBC_const_zonalSteady (z₀ : ℝ) (I : Set ℝ) :
    HasInterfaceKinematicBC (fun _ _ _ ↦ z₀) I zonalSteadyVel := fun t _ x y ↦ by
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, ?_⟩
  simp [zonalSteadyVel]

private lemma hasBoundedYDeriv_const (z₀ : ℝ) (I : Set ℝ) :
    HasBoundedYDeriv (fun _ _ _ ↦ z₀) I := fun t _ ↦ by
  refine ⟨fun _ _ ↦ differentiableAt_const _, 1, zero_lt_one, fun _ _ ↦ ?_⟩
  simp

private lemma hasBoundedSurfacePressureYDeriv_vertical (α c z₀ : ℝ) (I : Set ℝ) :
    HasBoundedSurfacePressureYDeriv (linearVerticalPressure α c) (fun _ _ _ ↦ z₀) I := by
  rw [hasBoundedSurfacePressureYDeriv_iff]
  exact hasBoundedYDeriv_const (α * z₀ + c) I

private lemma hasBoundedInteriorPressureYDeriv_vertical (α c : ℝ) (I : Set ℝ)
    (D : ℝ → Set Vec3) :
    HasBoundedInteriorPressureYDeriv (linearVerticalPressure α c) I D := fun t _ ↦ by
  refine ⟨1, zero_lt_one, fun p _ ↦ ?_⟩
  rw [linearVerticalPressure_fderiv_single]
  simp

private lemma pressureCoeffK_std : pressureCoeffK 1 1 1 10 = 11 := by
  rw [pressureCoeffK_def]; norm_num

private lemma isOpen_layerDomain_const (a b : ℝ) (t : ℝ) :
    IsOpen (layerDomain (fun _ _ _ ↦ a) (fun _ _ _ ↦ b) t) :=
  isOpen_layerDomain continuous_const continuous_const

private lemma isOpen_layerSpacetime_const (I : Set ℝ) (hI : IsOpen I) (a b : ℝ) :
    IsOpen (layerSpacetime I (layerDomain (fun _ _ _ ↦ a) (fun _ _ _ ↦ b))) :=
  isOpen_layerSpacetime hI continuous_const continuous_const

private lemma continuousOn_zonalSteady (s : Set Vec3) (t : ℝ) :
    ContinuousOn (fun p ↦ zonalSteadyVel p t) s := continuous_const.continuousOn

private lemma continuousOn_linearVerticalPressure (α c : ℝ) (s : Set Vec3) (t : ℝ) :
    ContinuousOn (fun p ↦ linearVerticalPressure α c p t) s :=
  (linearVerticalPressure_contDiff α c).continuous.continuousOn

/-! ### 1. Modified pressure sign before Eq. (2.3) -/

/-- Counterexample to the literal modified-pressure display preceding Eq. (2.3) in
`arXiv:2307.08522v2` (Section 2): there exist $\rho > 0$ and a steady zonal $\beta$-plane Euler
solution $(u, P)$ on $\mathbb{R}^3 \times \mathbb{R}$ for which `modifiedPressurePaperLiteral`
fails to satisfy the transformed Euler system Eq. (2.3). -/
theorem exists_counterexample_modifiedPressurePaperLiteral :
    ∃ (Ω β R g ρ : ℝ) (I : Set ℝ) (D : ℝ → Set Vec3)
      (vel : Vec3 → ℝ → Vec3) (P : Vec3 → ℝ → ℝ),
      IsBetaPlaneEulerOn Ω β R g ρ I D vel P ∧
      ¬ IsTransformedBetaPlaneEulerOn Ω β ρ I D vel
        (modifiedPressurePaperLiteral Ω R g ρ P) := by
  refine ⟨1, 1, 1, 10, 1, Set.univ, fun _ ↦ Set.univ, zonalSteadyVel,
    linearVerticalPressure (-11) 0, ?_, ?_⟩
  · have hst : IsOpen (layerSpacetime Set.univ (fun _ : ℝ ↦ (Set.univ : Set Vec3))) := by
      have heq : layerSpacetime Set.univ (fun _ : ℝ ↦ (Set.univ : Set Vec3)) = Set.univ := by
        ext ⟨p, t⟩; simp
      rw [heq]; exact isOpen_univ
    simpa using isBetaPlaneEulerOn_zonalSteady (ρ := 1) (c := 0) zero_lt_one
      hst fun _ _ ↦ isOpen_univ
  · intro htr
    rw [isTransformedBetaPlaneEulerOn_iff_coords] at htr
    obtain ⟨_, _, _, _, hmom⟩ := htr
    obtain ⟨_, _, _, hm2⟩ := hmom 0 (mem_univ 0) 0 (mem_univ 0)
    have hfn : (fun q ↦ modifiedPressurePaperLiteral 1 1 10 1
        (linearVerticalPressure (-11) 0) q 0) =
        fun q : Vec3 ↦ -(1 / 2 : ℝ) * (q 1 * q 1) - 20 * q 2 := by
      ext q
      simp only [modifiedPressurePaperLiteral_def, linearVerticalPressure]
      ring
    have hp1 : HasFDerivAt (fun q : Vec3 ↦ q 1) (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) 0 :=
      (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
    have hp2 : HasFDerivAt (fun q : Vec3 ↦ q 2) (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ) 0 :=
      (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
    have hd : HasFDerivAt
        (fun q : Vec3 ↦ -(1 / 2 : ℝ) * (q 1 * q 1) - 20 * q 2)
        ((-(1 / 2 : ℝ)) • ((0 : Vec3) 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) +
          (0 : Vec3) 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) -
          (20 : ℝ) • (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ)) 0 :=
      ((hp1.mul hp1).const_mul (-(1 / 2 : ℝ))).sub (hp2.const_mul 20)
    rw [hfn, hd.fderiv] at hm2
    simp [zonalSteadyVel] at hm2

/-! ### 2. Theorem 3.1 and Eq. (3.5) pressure gradient sign -/

/-- Counterexample to the pressure gradient sign in Theorem 3.1 and
Eq. (3.5) of `arXiv:2307.08522v2` (Section 3): on a genuine lower-layer flow with bounded
$y$-derivatives of $\eta_1$ and $P_1$, no time-dependent function $c_1(t)$ represents $P_1$
as $\rho_1 (k z + c_1(t))$ with $k = \frac{2\Omega^3}{\beta} - \Omega^2 R + g$. -/
theorem exists_counterexample_theorem1_pressure_sign :
    ∃ (Ω β R g ρ₁ d : ℝ) (Λ₁ : Vec3) (I : Set ℝ)
      (η₁ : ℝ → ℝ → ℝ → ℝ) (vel₁ : Vec3 → ℝ → Vec3) (P₁ : Vec3 → ℝ → ℝ),
      IsLowerLayerBetaPlaneFlow Ω β R g ρ₁ d Λ₁ I η₁ vel₁ P₁ ∧
      HasBoundedYDeriv η₁ I ∧
      HasBoundedSurfacePressureYDeriv P₁ η₁ I ∧
      HasBoundedInteriorPressureYDeriv P₁ I (layerDomain (fun _ _ _ ↦ -d) η₁) ∧
      ¬ ∃ c₁ : ℝ → ℝ, ∀ t ∈ I, ∀ p ∈ layerDomain (fun _ _ _ ↦ -d) η₁ t,
        P₁ p t = ρ₁ * (pressureCoeffK Ω β R g * p 2 + c₁ t) := by
  let η₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let P₁ : Vec3 → ℝ → ℝ := linearVerticalPressure (-11) 0
  refine ⟨1, 1, 1, 10, 1, 1, 0, Set.univ, η₁, zonalSteadyVel, P₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLowerLayerBetaPlaneFlow_iff]
    refine ⟨isOpen_univ, univ_nonempty, one_ne_zero, by norm_num, continuous_const,
      fun _ _ _ _ ↦ by norm_num, ?_, ?_, ?_, ?_, hasFlatBedKinematicBC_zonalSteady 1 Set.univ⟩
    · simpa [η₁, P₁] using isBetaPlaneEulerOn_zonalSteady (ρ := 1) (c := 0) zero_lt_one
        (isOpen_layerSpacetime_const Set.univ isOpen_univ (-1) 0)
        fun t _ ↦ isOpen_layerDomain_const (-1) 0 t
    · exact hasConstantVorticityOn_zonalSteady Set.univ _
    · intro t _; exact continuousOn_zonalSteady _ t
    · intro t _; exact continuousOn_linearVerticalPressure (-11) 0 _ t
  · exact hasBoundedYDeriv_const 0 Set.univ
  · exact hasBoundedSurfacePressureYDeriv_vertical (-11) 0 0 Set.univ
  · exact hasBoundedInteriorPressureYDeriv_vertical (-11) 0 Set.univ _
  · rintro ⟨c₁, hc₁⟩
    let pa : Vec3 := spatialPos 0 0 (-1 / 2)
    let pb : Vec3 := spatialPos 0 0 (-1 / 4)
    have hpa : pa ∈ layerDomain (fun _ _ _ ↦ -(1 : ℝ)) η₁ 0 := by
      rw [mem_layerDomain_iff]; simp [pa, η₁]; norm_num
    have hpb : pb ∈ layerDomain (fun _ _ _ ↦ -(1 : ℝ)) η₁ 0 := by
      rw [mem_layerDomain_iff]; simp [pb, η₁]; norm_num
    have ha := hc₁ 0 (mem_univ 0) pa hpa
    have hb := hc₁ 0 (mem_univ 0) pb hpb
    rw [pressureCoeffK_std] at ha hb
    simp only [P₁, linearVerticalPressure, pa, pb, spatialPos_apply_two, one_mul] at ha hb
    linarith

/-! ### 3. Theorem 3.3 two-layer pressure formulas -/

/-- Counterexample to the pressure formulas in Theorem 3.3 of `arXiv:2307.08522v2` (Section 3):
on a genuine two-layer flow with bounded $y$-derivatives and $P_{\mathrm{atm}} = 5$, both the
upper-layer formula $P_2 = k \rho_2 (z - \eta_2) + P_{\mathrm{atm}}$ and the lower-layer
formula $P_1 = \rho_1 k z + (\rho_2 - \rho_1) k \eta_1 - \rho_2 k \eta_2$ (which omits
$P_{\mathrm{atm}}$ and uses $+k$ instead of $-k$) fail throughout the fluid layers. -/
theorem exists_counterexample_theorem2_pressure_formula :
    ∃ (Ω β R g ρ₁ ρ₂ d P_atm : ℝ) (Λ₁ Λ₂ : Vec3) (I : Set ℝ)
      (η₁ η₂ : ℝ → ℝ → ℝ → ℝ) (vel₁ vel₂ : Vec3 → ℝ → Vec3)
      (P₁ P₂ : Vec3 → ℝ → ℝ),
      IsTwoLayerBetaPlaneFlow Ω β R g ρ₁ ρ₂ d P_atm Λ₁ Λ₂ I η₁ η₂ vel₁ vel₂ P₁ P₂ ∧
      HasBoundedYDeriv η₁ I ∧
      HasBoundedYDeriv η₂ I ∧
      HasBoundedSurfacePressureYDeriv P₁ η₁ I ∧
      HasBoundedSurfacePressureYDeriv P₂ η₂ I ∧
      HasBoundedInteriorPressureYDeriv P₁ I (layerDomain (fun _ _ _ ↦ -d) η₁) ∧
      HasBoundedInteriorPressureYDeriv P₂ I (layerDomain η₁ η₂) ∧
      (¬ ∀ t ∈ I, ∀ p ∈ layerDomain η₁ η₂ t,
        P₂ p t = pressureCoeffK Ω β R g * ρ₂ * (p 2 - η₂ (p 0) (p 1) t) + P_atm) ∧
      (¬ ∀ t ∈ I, ∀ p ∈ layerDomain (fun _ _ _ ↦ -d) η₁ t,
        P₁ p t = ρ₁ * pressureCoeffK Ω β R g * p 2 +
          (ρ₂ - ρ₁) * pressureCoeffK Ω β R g * η₁ (p 0) (p 1) t -
          ρ₂ * pressureCoeffK Ω β R g * η₂ (p 0) (p 1) t) := by
  let η₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ -1
  let η₂ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let P₁ : Vec3 → ℝ → ℝ := linearVerticalPressure (-11) 16
  let P₂ : Vec3 → ℝ → ℝ := linearVerticalPressure (-22) 5
  have h22 : -(11 * (2 : ℝ)) = -22 := by norm_num
  refine ⟨1, 1, 1, 10, 1, 2, 2, 5, 0, 0, Set.univ, η₁, η₂,
    zonalSteadyVel, zonalSteadyVel, P₁, P₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTwoLayerBetaPlaneFlow_iff]
    refine ⟨?_, by norm_num, continuous_const, fun _ _ _ _ ↦ by norm_num, ?_, ?_, ?_, ?_,
      hasInterfaceKinematicBC_const_zonalSteady (-1) Set.univ,
      hasInterfaceKinematicBC_const_zonalSteady (-1) Set.univ, ?_, ?_⟩
    · rw [isLowerLayerBetaPlaneFlow_iff]
      refine ⟨isOpen_univ, univ_nonempty, one_ne_zero, by norm_num, continuous_const,
        fun _ _ _ _ ↦ by norm_num, ?_, ?_, ?_, ?_, hasFlatBedKinematicBC_zonalSteady 2 Set.univ⟩
      · simpa [η₁, P₁] using isBetaPlaneEulerOn_zonalSteady (ρ := 1) (c := 16) zero_lt_one
          (isOpen_layerSpacetime_const Set.univ isOpen_univ (-2) (-1))
          fun t _ ↦ isOpen_layerDomain_const (-2) (-1) t
      · exact hasConstantVorticityOn_zonalSteady Set.univ _
      · intro t _; exact continuousOn_zonalSteady _ t
      · intro t _; exact continuousOn_linearVerticalPressure (-11) 16 _ t
    · have he := isBetaPlaneEulerOn_zonalSteady (ρ := 2) (c := 5) (by norm_num)
        (isOpen_layerSpacetime_const Set.univ isOpen_univ (-1) 0)
        fun t _ ↦ isOpen_layerDomain_const (-1) 0 t
      rwa [h22] at he
    · exact hasConstantVorticityOn_zonalSteady Set.univ _
    · intro t _; exact continuousOn_zonalSteady _ t
    · intro t _; exact continuousOn_linearVerticalPressure (-22) 5 _ t
    · intro t _ x y
      simp only [P₁, P₂, linearVerticalPressure, η₁, spatialPos_apply_two]
      norm_num
    · intro t _ x y
      simp only [P₂, linearVerticalPressure, η₂, spatialPos_apply_two]
      norm_num
  · exact hasBoundedYDeriv_const (-1) Set.univ
  · exact hasBoundedYDeriv_const 0 Set.univ
  · exact hasBoundedSurfacePressureYDeriv_vertical (-11) 16 (-1) Set.univ
  · exact hasBoundedSurfacePressureYDeriv_vertical (-22) 5 0 Set.univ
  · exact hasBoundedInteriorPressureYDeriv_vertical (-11) 16 Set.univ _
  · exact hasBoundedInteriorPressureYDeriv_vertical (-22) 5 Set.univ _
  · intro hP2
    let p2 : Vec3 := spatialPos 0 0 (-1 / 2)
    have hp2 : p2 ∈ layerDomain η₁ η₂ 0 := by
      rw [mem_layerDomain_iff]; simp [p2, η₁, η₂]; norm_num
    have h := hP2 0 (mem_univ 0) p2 hp2
    rw [pressureCoeffK_std] at h
    simp only [P₂, linearVerticalPressure, p2, η₂, spatialPos_apply_two] at h
    linarith
  · intro hP1
    let p1 : Vec3 := spatialPos 0 0 (-3 / 2)
    have hp1 : p1 ∈ layerDomain (fun _ _ _ ↦ -(2 : ℝ)) η₁ 0 := by
      rw [mem_layerDomain_iff]; simp [p1, η₁]; norm_num
    have h := hP1 0 (mem_univ 0) p1 hp1
    rw [pressureCoeffK_std] at h
    simp only [P₁, linearVerticalPressure, p1, η₁, η₂, spatialPos_apply_two] at h
    linarith

/-! ### 4. Remarks 3.4 and 3.6 equal-density missing $\rho_1$ factor -/

/-- Counterexample to Remarks 3.4 and 3.6 of `arXiv:2307.08522v2` (Section 3): on a genuine
equal-density ($\rho_1 = \rho_2 = 2$) two-layer flow with flat top $\eta_2 = 0$ and bounded
$y$-derivatives, the lower-layer pressure $P_1$ differs from
$(\frac{2\Omega^3}{\beta} - \Omega^2 R + g)(z - \eta_2) + P_{\mathrm{atm}}$ because Remarks 3.4
and 3.6 omit the density factor $\rho_1$ and use $+k$ instead of $-k$. -/
theorem exists_counterexample_remark33_and_remark35_density_factor :
    ∃ (Ω β R g ρ₁ ρ₂ d P_atm : ℝ) (Λ₁ Λ₂ : Vec3) (I : Set ℝ)
      (η₁ η₂ : ℝ → ℝ → ℝ → ℝ) (vel₁ vel₂ : Vec3 → ℝ → Vec3)
      (P₁ P₂ : Vec3 → ℝ → ℝ),
      ρ₁ = ρ₂ ∧
      (∀ x y t : ℝ, η₂ x y t = 0) ∧
      IsTwoLayerBetaPlaneFlow Ω β R g ρ₁ ρ₂ d P_atm Λ₁ Λ₂ I η₁ η₂ vel₁ vel₂ P₁ P₂ ∧
      HasBoundedYDeriv η₁ I ∧
      HasBoundedYDeriv η₂ I ∧
      HasBoundedSurfacePressureYDeriv P₁ η₁ I ∧
      HasBoundedSurfacePressureYDeriv P₂ η₂ I ∧
      HasBoundedInteriorPressureYDeriv P₁ I (layerDomain (fun _ _ _ ↦ -d) η₁) ∧
      HasBoundedInteriorPressureYDeriv P₂ I (layerDomain η₁ η₂) ∧
      P₁ (spatialPos 0 0 (-3 / 2)) 0 ≠
        pressureCoeffK Ω β R g * (-3 / 2 - η₂ 0 0 0) + P_atm := by
  let η₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ -1
  let η₂ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let P : Vec3 → ℝ → ℝ := linearVerticalPressure (-22) 5
  have h22 : -(11 * (2 : ℝ)) = -22 := by norm_num
  refine ⟨1, 1, 1, 10, 2, 2, 2, 5, 0, 0, Set.univ, η₁, η₂,
    zonalSteadyVel, zonalSteadyVel, P, P, rfl, fun _ _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTwoLayerBetaPlaneFlow_iff]
    refine ⟨?_, by norm_num, continuous_const, fun _ _ _ _ ↦ by norm_num, ?_, ?_, ?_, ?_,
      hasInterfaceKinematicBC_const_zonalSteady (-1) Set.univ,
      hasInterfaceKinematicBC_const_zonalSteady (-1) Set.univ, fun _ _ _ _ ↦ rfl, ?_⟩
    · rw [isLowerLayerBetaPlaneFlow_iff]
      refine ⟨isOpen_univ, univ_nonempty, one_ne_zero, by norm_num, continuous_const,
        fun _ _ _ _ ↦ by norm_num, ?_, ?_, ?_, ?_, hasFlatBedKinematicBC_zonalSteady 2 Set.univ⟩
      · have he := isBetaPlaneEulerOn_zonalSteady (ρ := 2) (c := 5) (by norm_num)
          (isOpen_layerSpacetime_const Set.univ isOpen_univ (-2) (-1))
          fun t _ ↦ isOpen_layerDomain_const (-2) (-1) t
        rwa [h22] at he
      · exact hasConstantVorticityOn_zonalSteady Set.univ _
      · intro t _; exact continuousOn_zonalSteady _ t
      · intro t _; exact continuousOn_linearVerticalPressure (-22) 5 _ t
    · have he := isBetaPlaneEulerOn_zonalSteady (ρ := 2) (c := 5) (by norm_num)
        (isOpen_layerSpacetime_const Set.univ isOpen_univ (-1) 0)
        fun t _ ↦ isOpen_layerDomain_const (-1) 0 t
      rwa [h22] at he
    · exact hasConstantVorticityOn_zonalSteady Set.univ _
    · intro t _; exact continuousOn_zonalSteady _ t
    · intro t _; exact continuousOn_linearVerticalPressure (-22) 5 _ t
    · intro t _ x y
      simp only [P, linearVerticalPressure, η₂, spatialPos_apply_two]
      norm_num
  · exact hasBoundedYDeriv_const (-1) Set.univ
  · exact hasBoundedYDeriv_const 0 Set.univ
  · exact hasBoundedSurfacePressureYDeriv_vertical (-22) 5 (-1) Set.univ
  · exact hasBoundedSurfacePressureYDeriv_vertical (-22) 5 0 Set.univ
  · exact hasBoundedInteriorPressureYDeriv_vertical (-22) 5 Set.univ _
  · exact hasBoundedInteriorPressureYDeriv_vertical (-22) 5 Set.univ _
  · rw [pressureCoeffK_std]
    simp only [P, linearVerticalPressure, η₂, spatialPos_apply_two]
    norm_num

/-! ### 5. Remark 3.5 unmonotone surface sequence divergence -/

private def rhoEx (j : ℕ) : ℝ := if Even j then 1 else 3

private def etaEx (j : ℕ) : ℝ := (-1 : ℝ) ^ j / ((j : ℝ) + 1)

private def weightedIncrementSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, rhoEx (j + 1) * (etaEx j - etaEx (j + 1))

private lemma rhoEx_bounds (j : ℕ) : 1 ≤ rhoEx j ∧ rhoEx j ≤ 3 := by
  unfold rhoEx
  split_ifs <;> norm_num

private lemma rhoEx_even (m : ℕ) : rhoEx (2 * m) = 1 := by
  simp [rhoEx]

private lemma rhoEx_odd (m : ℕ) : rhoEx (2 * m + 1) = 3 := by
  have h : ¬ Even (2 * m + 1) := by simp
  simp [rhoEx, h]

private lemma etaEx_even (m : ℕ) : etaEx (2 * m) = 1 / ((2 * m : ℝ) + 1) := by
  simp [etaEx, pow_mul]

private lemma etaEx_odd (m : ℕ) : etaEx (2 * m + 1) = -1 / ((2 * m : ℝ) + 2) := by
  rw [etaEx, pow_succ, pow_mul]
  push_cast
  ring

private lemma etaEx_abs (j : ℕ) : |etaEx j| = 1 / ((j : ℝ) + 1) := by
  rw [etaEx, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

private lemma weightedIncrementSum_pair_step (m : ℕ) :
    1 / ((2 * m : ℝ) + 3) ≤ weightedIncrementSum (2 * (m + 1)) - weightedIncrementSum (2 * m) := by
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  unfold weightedIncrementSum
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, h2, rhoEx_odd, rhoEx_even,
    etaEx_even, etaEx_odd, etaEx_even]
  push_cast
  have h3 : 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 := by ring
  rw [h3]
  have hpos1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have ha : 1 / (2 * (m : ℝ) + 3) ≤ 1 / (2 * (m : ℝ) + 1) :=
    one_div_le_one_div_of_le hpos1 (by linarith)
  have hb : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) + 1) + 2 / (2 * (m : ℝ) + 2) := by positivity
  have hring : (∑ j ∈ Finset.range (2 * m), rhoEx (j + 1) * (etaEx j - etaEx (j + 1))) +
      3 * (1 / (2 * (m : ℝ) + 1) - -1 / (2 * (m : ℝ) + 2)) +
      1 * (-1 / (2 * (m : ℝ) + 2) - 1 / (2 * (m : ℝ) + 3)) -
      ∑ j ∈ Finset.range (2 * m), rhoEx (j + 1) * (etaEx j - etaEx (j + 1)) =
      2 * (1 / (2 * (m : ℝ) + 1)) + (1 / (2 * (m : ℝ) + 1) + 2 / (2 * (m : ℝ) + 2)) -
      1 / (2 * (m : ℝ) + 3) := by ring
  linarith

private lemma weightedIncrementSum_block_step (m K : ℕ) :
    (K : ℝ) / ((2 * (m + K) : ℝ) + 3) ≤
      weightedIncrementSum (2 * (m + K)) - weightedIncrementSum (2 * m) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : weightedIncrementSum (2 * (m + (K + 1))) - weightedIncrementSum (2 * m) =
        (weightedIncrementSum (2 * (m + K)) - weightedIncrementSum (2 * m)) +
          (weightedIncrementSum (2 * (m + K + 1)) - weightedIncrementSum (2 * (m + K))) := by
      have hidx : m + (K + 1) = m + K + 1 := by omega
      rw [hidx]; ring
    rw [hsplit]
    have hpos_big : (0 : ℝ) < 2 * ((m + (K + 1) : ℕ) : ℝ) + 3 := by positivity
    have hpos_mid : (0 : ℝ) < 2 * ((m + K : ℕ) : ℝ) + 3 := by positivity
    have hpos_step : (0 : ℝ) < 2 * ((m + K : ℕ) : ℝ) + 3 := hpos_mid
    have h1 : (K : ℝ) / (2 * ((m + (K + 1) : ℕ) : ℝ) + 3) ≤
        (K : ℝ) / (2 * ((m + K : ℕ) : ℝ) + 3) := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg K) hpos_mid ?_
      push_cast; linarith
    have h2 : (1 : ℝ) / (2 * ((m + (K + 1) : ℕ) : ℝ) + 3) ≤
        1 / (2 * ((m + K : ℕ) : ℝ) + 3) := by
      refine one_div_le_one_div_of_le hpos_step ?_
      push_cast; linarith
    have hstep := weightedIncrementSum_pair_step (m + K)
    push_cast at h1 h2 hstep ⊢
    have hsum : ((K : ℝ) + 1) / (2 * ((m : ℝ) + ((K : ℝ) + 1)) + 3) =
        (K : ℝ) / (2 * ((m : ℝ) + ((K : ℝ) + 1)) + 3) +
          1 / (2 * ((m : ℝ) + ((K : ℝ) + 1)) + 3) := add_div _ _ _
    linarith

/-- Counterexample to Remark 3.5 of `arXiv:2307.08522v2` (Section 3): bounded layer densities
$1 \le \rho_j \le 3$ and uniformly convergent surfaces $\eta_j(x, y, t) = (-1)^j / (j + 1) \to 0$
without vertical monotonicity $\eta_j \le \eta_{j+1}$ produce an alternating weighted sum
$\sum_{j=0}^{n-1} \rho_{j+1} (\eta_j - \eta_{j+1})$ that is not Cauchy, so the lowest-layer
pressure sequence $\{P_1^n\}_{n \ge 1}$ fails to converge even pointwise. -/
theorem exists_counterexample_remark34_unmonotone_divergence :
    ∃ (ρ : ℕ → ℝ) (η : ℕ → ℝ → ℝ → ℝ → ℝ) (P₁ : ℕ → Vec3 → ℝ → ℝ),
      (∀ j : ℕ, 1 ≤ ρ j ∧ ρ j ≤ 3) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x y t : ℝ, |η n x y t| < ε) ∧
      (∀ n : ℕ, ∀ p : Vec3, ∀ t : ℝ,
        P₁ n p t = -ρ 0 * pressureCoeffK 1 1 1 10 * p 2 +
          ρ 0 * pressureCoeffK 1 1 1 10 * η 0 (p 0) (p 1) t + 5 -
          pressureCoeffK 1 1 1 10 *
            ∑ j ∈ Finset.range n, ρ (j + 1) * (η j (p 0) (p 1) t - η (j + 1) (p 0) (p 1) t)) ∧
      (¬ CauchySeq fun n : ℕ ↦
        ∑ j ∈ Finset.range n, ρ (j + 1) * (η j 0 0 0 - η (j + 1) 0 0 0)) ∧
      (¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ P₁ n (spatialPos 0 0 0) 0)
        Filter.atTop (nhds L)) := by
  let η : ℕ → ℝ → ℝ → ℝ → ℝ := fun j _ _ _ ↦ etaEx j
  let P₁ : ℕ → Vec3 → ℝ → ℝ := fun n p t ↦
    -rhoEx 0 * pressureCoeffK 1 1 1 10 * p 2 +
      rhoEx 0 * pressureCoeffK 1 1 1 10 * η 0 (p 0) (p 1) t + 5 -
      pressureCoeffK 1 1 1 10 *
        ∑ j ∈ Finset.range n, rhoEx (j + 1) * (η j (p 0) (p 1) t - η (j + 1) (p 0) (p 1) t)
  have hnot_cauchy : ¬ CauchySeq weightedIncrementSum := by
    intro hc
    rw [Metric.cauchySeq_iff] at hc
    obtain ⟨N, hN⟩ := hc (1 / 3) (by norm_num)
    let K : ℕ := 2 * N + 3
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hblock := weightedIncrementSum_block_step N K
    have hratio : (K : ℝ) / ((2 * (N + K) : ℝ) + 3) = 1 / 3 := by
      have hdenom : (2 * (N + K) : ℝ) + 3 = 3 * (K : ℝ) := by
        simp only [K]; push_cast; ring
      rw [hdenom]
      have hKne : (K : ℝ) ≠ 0 := hK_pos.ne'
      field_simp [hKne]
    rw [hratio] at hblock
    have hdist := hN (2 * (N + K)) (by omega) (2 * N) (by omega)
    rw [Real.dist_eq] at hdist
    have habs : 1 / 3 ≤ |weightedIncrementSum (2 * (N + K)) - weightedIncrementSum (2 * N)| :=
      le_trans hblock (le_abs_self _)
    linarith
  refine ⟨rhoEx, η, P₁, rhoEx_bounds, ?_, fun _ _ _ ↦ rfl, hnot_cauchy, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn x y t ↦ ?_⟩
    simp only [η, etaEx_abs]
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hgt : 1 / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hpos_n]
    have h1 : 1 < ε * ((n : ℝ) + 1) := by
      have hmul := (div_lt_iff₀ hε).mp hgt
      linarith
    linarith
  · rintro ⟨L, hL⟩
    have hP_eval : (fun n : ℕ ↦ P₁ n (spatialPos 0 0 0) 0) =
        fun n : ℕ ↦ 16 - 11 * weightedIncrementSum n := by
      ext n
      simp only [P₁, η, weightedIncrementSum, pressureCoeffK_std, spatialPos_apply_two,
        rhoEx_even 0, etaEx_even 0]
      norm_num
    rw [hP_eval] at hL
    have hS_tendsto : Filter.Tendsto weightedIncrementSum Filter.atTop (nhds ((16 - L) / 11)) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (16 - (16 - 11 * weightedIncrementSum n)) / 11)
          Filter.atTop (nhds ((16 - L) / 11)) :=
        (tendsto_const_nhds.sub hL).div_const 11
      have hfn : (fun n : ℕ ↦ (16 - (16 - 11 * weightedIncrementSum n)) / 11) =
          weightedIncrementSum := by
        ext n; ring
      rwa [hfn] at h1
    exact hnot_cauchy hS_tendsto.cauchySeq

end Papers.arxiv_2307_08522
end
