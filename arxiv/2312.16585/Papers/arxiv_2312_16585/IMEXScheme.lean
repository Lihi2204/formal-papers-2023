module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import Papers.arxiv_2312_16585.ConvectionSpectrum
public import Papers.arxiv_2312_16585.NonlinearSystem

import Papers.arxiv_2312_16585.BoseCondensation

/-!
# Asymptotic-Preserving IMEX Schemes and Collisional Equilibrium Invariance

Formalization of the temporal discretization in Section 3.2 of
Li, Lu, and Wang (`arXiv:2312.16585v1`): the first-order IMEX scheme (`\eqref{eq:AP_time}`), its
convection–collision operator splitting (`\eqref{eq:con_step}`, `\eqref{eq:col_step}`), exact
explicit solution of the stiff collision step, Pauli-bound and positivity preservation,
asymptotic-preserving equilibrium relaxation as $\varepsilon \to 0^+$, identification with
`ars111Tableau`, macroscopic invariance
$\boldsymbol{\mathcal{M}}_q^{n+1} = \boldsymbol{\mathcal{M}}_q^{n+1,\ast}$ in both velocity and
Hermite spaces, and the second-order IMEX2 scheme (`\eqref{eq:second}`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* IMEX1, splitting & `ARS(1,1,1)`: `hermiteConvectionRHS`, `SatisfiesIMEX1Unsplit`,
  `SatisfiesIMEX1ConvectionStep`, `imex1ConvectionStep`, `SatisfiesBGKCollisionStep`,
  `imex1CollisionExplicit`, `satisfiesIMEX1Unsplit_iff_collisionStep_of_convection`,
  `imex1CollisionExplicit_self`, `imex1CollisionExplicit_nonneg`,
  `isPauliBounded_imex1CollisionExplicit`, `tendsto_imex1CollisionExplicit_at_zero`,
  `ars111Tableau_isDAEStageSolution_iff_imex1Unsplit`,
  `ars111Tableau_odeStageOut_eq_imex1CollisionExplicit`.
* Collisional moment & equilibrium invariance:
  `hermite_conservedMoments_eq_of_bgkCollisionStep`,
  `matchesMacroMoments_of_bgkCollisionStep`,
  `quantumMaxwellian_next_eq_star_of_bgkCollisionStep`,
  `hermiteCoeff_quantumMaxwellian_next_eq_star_of_bgkCollisionStep`.
* Second-order IMEX2: `SatisfiesIMEX2`, `imex2Stage2Explicit`,
  `satisfiesIMEX2_stage1_iff_imex1`, `satisfiesIMEX2_stage2_iff_eq_explicit`,
  `hermite_conservedMoments_eq_of_imex2Stage2`, `tendsto_imex2Stage2Explicit_at_zero`,
  `tendsto_imex2Stage2Explicit_at_zero_of_eq`.

## Source correspondence

* `article_model.tex`, Section 3.2 (`\label{sec:discretize}`, lines 106–149): `\eqref{eq:AP_time}`,
  `\eqref{eq:con_step}`, `\eqref{eq:col_step}`, equilibrium invariance, and `\eqref{eq:second}`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2312_16585

/-! ### Section 1: First-Order IMEX Scheme, Splitting, `ARS(1,1,1)`, and Equilibrium Invariance -/

section IMEX1AndSplitting

/-- Truncated Hermite moment convection vector $\sum_{d=1}^D \mathbf{A}_d \partial_{x_d}
\mathbf{f}$ in `\eqref{eq:moment1}` and `\eqref{eq:AP_time}`. -/
noncomputable def hermiteConvectionRHS (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) : MultiIndexBound D M → ℝ :=
  ∑ d : Fin D, convectionMatrix D M uBar TBar d *ᵥ fxDeriv d

/-- Definitional unfolding of `hermiteConvectionRHS`. -/
theorem hermiteConvectionRHS_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) :
    hermiteConvectionRHS D M uBar TBar fxDeriv =
      ∑ d : Fin D, convectionMatrix D M uBar TBar d *ᵥ fxDeriv d := by rfl

/-- Entrywise evaluation of `hermiteConvectionRHS`. -/
@[simp, grind =]
lemma hermiteConvectionRHS_apply (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) (α : MultiIndexBound D M) :
    hermiteConvectionRHS D M uBar TBar fxDeriv α =
      ∑ d : Fin D, (convectionMatrix D M uBar TBar d *ᵥ fxDeriv d) α := by
  simp [hermiteConvectionRHS_def]

/-- Unsplit first-order IMEX temporal discretization `\eqref{eq:AP_time}`:
$\frac{\mathbf{f}^{n+1} - \mathbf{f}^n}{\Delta t} +
\sum_{d=1}^D \mathbf{A}_d \partial_{x_d} \mathbf{f}^n =
\frac{1}{\varepsilon} (\boldsymbol{\mathcal{M}}_q^{n+1} - \mathbf{f}^{n+1})$. -/
def SatisfiesIMEX1Unsplit (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt ε : ℝ)
    (fCurr fNext MqNext : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) : Prop :=
  dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS D M uBar TBar fxDeriv =
    ε⁻¹ • hermiteBGKCollisionCoeff MqNext fNext

/-- Definitional unfolding of `SatisfiesIMEX1Unsplit`. -/
theorem satisfiesIMEX1Unsplit_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt ε : ℝ)
    (fCurr fNext MqNext : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) :
    SatisfiesIMEX1Unsplit D M uBar TBar dt ε fCurr fNext MqNext fxDeriv ↔
      dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS D M uBar TBar fxDeriv =
        ε⁻¹ • hermiteBGKCollisionCoeff MqNext fNext := by rfl

@[simp, grind =]
lemma satisfiesIMEX1Unsplit_iff (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt ε : ℝ)
    (fCurr fNext MqNext : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) :
    SatisfiesIMEX1Unsplit D M uBar TBar dt ε fCurr fNext MqNext fxDeriv ↔
      dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS D M uBar TBar fxDeriv =
        ε⁻¹ • (MqNext - fNext) := by
  simp [satisfiesIMEX1Unsplit_def, hermiteBGKCollisionCoeff_eq_sub]

/-- Split convection step relation `\eqref{eq:con_step}`:
$\frac{\mathbf{f}^{n+1,\ast} - \mathbf{f}^n}{\Delta t} +
\sum_{d=1}^D \mathbf{A}_d \partial_{x_d} \mathbf{f}^n = 0$. -/
def SatisfiesIMEX1ConvectionStep (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt : ℝ)
    (fCurr fStar : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) : Prop :=
  dt⁻¹ • (fStar - fCurr) + hermiteConvectionRHS D M uBar TBar fxDeriv = 0

/-- Definitional unfolding of `SatisfiesIMEX1ConvectionStep`. -/
theorem satisfiesIMEX1ConvectionStep_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt : ℝ)
    (fCurr fStar : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) :
    SatisfiesIMEX1ConvectionStep D M uBar TBar dt fCurr fStar fxDeriv ↔
      dt⁻¹ • (fStar - fCurr) + hermiteConvectionRHS D M uBar TBar fxDeriv = 0 := by rfl

@[simp, grind =]
lemma satisfiesIMEX1ConvectionStep_iff (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt : ℝ)
    (fCurr fStar : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) :
    SatisfiesIMEX1ConvectionStep D M uBar TBar dt fCurr fStar fxDeriv ↔
      dt⁻¹ • (fStar - fCurr) + hermiteConvectionRHS D M uBar TBar fxDeriv = 0 := by rfl

/-- Explicit solution of the split convection step `\eqref{eq:con_step}`:
$\mathbf{f}^{n+1,\ast} = \mathbf{f}^n - \Delta t
\sum_{d=1}^D \mathbf{A}_d \partial_{x_d} \mathbf{f}^n$. -/
noncomputable def imex1ConvectionStep (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt : ℝ)
    (fCurr : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) : MultiIndexBound D M → ℝ :=
  fCurr - dt • hermiteConvectionRHS D M uBar TBar fxDeriv

/-- Definitional unfolding of `imex1ConvectionStep`. -/
theorem imex1ConvectionStep_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt : ℝ)
    (fCurr : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) :
    imex1ConvectionStep D M uBar TBar dt fCurr fxDeriv =
      fCurr - dt • hermiteConvectionRHS D M uBar TBar fxDeriv := by rfl

@[simp, grind =]
lemma imex1ConvectionStep_apply (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt : ℝ)
    (fCurr : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) (α : MultiIndexBound D M) :
    imex1ConvectionStep D M uBar TBar dt fCurr fxDeriv α =
      fCurr α - dt * hermiteConvectionRHS D M uBar TBar fxDeriv α := by
  simp [imex1ConvectionStep_def]

/-- Exact equivalence between `SatisfiesIMEX1ConvectionStep` and `imex1ConvectionStep` whenever
`dt ≠ 0`. -/
theorem satisfiesIMEX1ConvectionStep_iff_eq {D M : ℕ} (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (fCurr fStar : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) :
    SatisfiesIMEX1ConvectionStep D M uBar TBar dt fCurr fStar fxDeriv ↔
      fStar = imex1ConvectionStep D M uBar TBar dt fCurr fxDeriv := by
  rw [satisfiesIMEX1ConvectionStep_iff, imex1ConvectionStep_def]
  constructor <;> intro h
  · have hmul := congrArg (dt • ·) h
    rw [smul_zero, smul_add, smul_smul, mul_inv_cancel₀ hdt, one_smul] at hmul
    ext α
    have hα := congrFun hmul α
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hα ⊢
    linarith
  · subst h
    ext α
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp [hdt]
    ring

/-- Implicit BGK collision relaxation step (`\eqref{eq:col_step}` and `\eqref{eq:col_fin}`) in any
real vector space: $\frac{f^{n+1} - f^{n+1,\ast}}{\Delta t} = \frac{1}{\varepsilon}
(\mathcal{M}_q^{n+1} - f^{n+1})$. -/
def SatisfiesBGKCollisionStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt ε : ℝ) (fStar fNext MqNext : E) : Prop :=
  dt⁻¹ • (fNext - fStar) = ε⁻¹ • (MqNext - fNext)

/-- Definitional unfolding of `SatisfiesBGKCollisionStep`. -/
theorem satisfiesBGKCollisionStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt ε : ℝ) (fStar fNext MqNext : E) :
    SatisfiesBGKCollisionStep dt ε fStar fNext MqNext ↔
      dt⁻¹ • (fNext - fStar) = ε⁻¹ • (MqNext - fNext) := by rfl

@[simp, grind =]
lemma satisfiesBGKCollisionStep_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt ε : ℝ) (fStar fNext MqNext : E) :
    SatisfiesBGKCollisionStep dt ε fStar fNext MqNext ↔
      dt⁻¹ • (fNext - fStar) = ε⁻¹ • (MqNext - fNext) := by rfl

/-- Explicit closed-form solution of the implicit BGK collision step `\eqref{eq:col_step}`:
$f^{n+1} = \frac{\varepsilon}{\varepsilon + \Delta t} f^{n+1,\ast} +
\frac{\Delta t}{\varepsilon + \Delta t} \mathcal{M}_q^{n+1}$. -/
noncomputable def imex1CollisionExplicit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt ε : ℝ) (fStar MqNext : E) : E :=
  (ε / (ε + dt)) • fStar + (dt / (ε + dt)) • MqNext

/-- Definitional unfolding of `imex1CollisionExplicit`. -/
theorem imex1CollisionExplicit_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt ε : ℝ) (fStar MqNext : E) :
    imex1CollisionExplicit dt ε fStar MqNext =
      (ε / (ε + dt)) • fStar + (dt / (ε + dt)) • MqNext := by rfl

@[simp]
lemma imex1CollisionExplicit_fn_apply (dt ε : ℝ) {ι : Type*} (fStar MqNext : ι → ℝ) (i : ι) :
    imex1CollisionExplicit dt ε fStar MqNext i =
      (ε / (ε + dt)) * fStar i + (dt / (ε + dt)) * MqNext i := by
  simp [imex1CollisionExplicit_def]

/-- Exact equivalence between the implicit collision equation `SatisfiesBGKCollisionStep` and the
explicit convex-combination update `imex1CollisionExplicit` when `dt ≠ 0`, `ε ≠ 0`, and
`ε + dt ≠ 0`. -/
theorem satisfiesBGKCollisionStep_iff_eq_explicit {E : Type*} [AddCommGroup E] [Module ℝ E]
    {dt ε : ℝ} (hdt : dt ≠ 0) (hε : ε ≠ 0) (hsum : ε + dt ≠ 0) (fStar fNext MqNext : E) :
    SatisfiesBGKCollisionStep dt ε fStar fNext MqNext ↔
      fNext = imex1CollisionExplicit dt ε fStar MqNext := by
  rw [satisfiesBGKCollisionStep_iff, imex1CollisionExplicit_def]
  constructor <;> intro h
  · have hmul := congrArg ((ε * dt) • ·) h
    rw [smul_smul, smul_smul, show ε * dt * dt⁻¹ = ε by field_simp [hdt],
      show ε * dt * ε⁻¹ = dt by field_simp [hε]] at hmul
    have hcomb : (ε + dt) • fNext = ε • fStar + dt • MqNext := by
      calc (ε + dt) • fNext = ε • fNext + dt • fNext := add_smul ε dt fNext
        _ = ε • (fNext - fStar) + ε • fStar + dt • fNext := by
            rw [smul_sub, sub_add_cancel]
        _ = dt • (MqNext - fNext) + ε • fStar + dt • fNext := by rw [hmul]
        _ = ε • fStar + dt • MqNext := by rw [smul_sub]; abel
    have hinv := congrArg ((ε + dt)⁻¹ • ·) hcomb
    rw [smul_smul, inv_mul_cancel₀ hsum, one_smul, smul_add, smul_smul, smul_smul,
      inv_mul_eq_div, inv_mul_eq_div] at hinv
    exact hinv
  · subst h
    apply smul_right_injective E (mul_ne_zero hε hdt)
    dsimp only
    rw [smul_smul, smul_smul, show ε * dt * dt⁻¹ = ε by field_simp [hdt],
      show ε * dt * ε⁻¹ = dt by field_simp [hε], smul_sub, smul_sub]
    have h1 : ε * (ε / (ε + dt)) - ε = -(dt * (ε / (ε + dt))) := by field_simp [hsum]; ring
    have h2 : ε * (dt / (ε + dt)) = dt - dt * (dt / (ε + dt)) := by field_simp [hsum]; ring
    have hLHS : ε • ((ε / (ε + dt)) • fStar + (dt / (ε + dt)) • MqNext) - ε • fStar =
        (ε * (ε / (ε + dt)) - ε) • fStar + (ε * (dt / (ε + dt))) • MqNext := by
      rw [smul_add, smul_smul, smul_smul, sub_smul]; abel
    have hRHS : dt • MqNext - dt • ((ε / (ε + dt)) • fStar + (dt / (ε + dt)) • MqNext) =
        (-(dt * (ε / (ε + dt)))) • fStar + (dt - dt * (dt / (ε + dt))) • MqNext := by
      rw [smul_add, smul_smul, smul_smul, sub_smul, neg_smul]; abel
    rw [hLHS, hRHS, h1, h2]

/-- Equivalence between the unsplit first-order IMEX scheme `\eqref{eq:AP_time}` and the
convection–collision splitting `\eqref{eq:con_step}`–`\eqref{eq:col_step}` for `dt ≠ 0`. -/
theorem satisfiesIMEX1Unsplit_iff_collisionStep_of_convection {D M : ℕ}
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (fCurr fNext MqNext : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ) :
    SatisfiesIMEX1Unsplit D M uBar TBar dt ε fCurr fNext MqNext fxDeriv ↔
      SatisfiesBGKCollisionStep dt ε
        (imex1ConvectionStep D M uBar TBar dt fCurr fxDeriv) fNext MqNext := by
  rw [satisfiesIMEX1Unsplit_iff, satisfiesBGKCollisionStep_iff, imex1ConvectionStep_def]
  have hL : dt⁻¹ • (fNext - (fCurr - dt • hermiteConvectionRHS D M uBar TBar fxDeriv)) =
      dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS D M uBar TBar fxDeriv := by
    ext α
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    field_simp [hdt]; ring
  rw [hL]

/-- At exact equilibrium (`fStar = Mq`), `imex1CollisionExplicit` returns `Mq` whenever
`ε + dt ≠ 0`. -/
theorem imex1CollisionExplicit_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {dt ε : ℝ} (hsum : ε + dt ≠ 0) (Mq : E) :
    imex1CollisionExplicit dt ε Mq Mq = Mq := by
  rw [imex1CollisionExplicit_def, ← add_smul, ← add_div, div_self hsum, one_smul]

/-- Pointwise nonnegativity preservation under `imex1CollisionExplicit` for `0 ≤ dt`, `0 < ε`. -/
theorem imex1CollisionExplicit_nonneg {ι : Type*} {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 < ε)
    {fStar MqNext : ι → ℝ} (hf : ∀ i, 0 ≤ fStar i) (hMq : ∀ i, 0 ≤ MqNext i) (i : ι) :
    0 ≤ imex1CollisionExplicit dt ε fStar MqNext i := by
  rw [imex1CollisionExplicit_fn_apply]
  exact add_nonneg (mul_nonneg (div_nonneg hε.le (by linarith)) (hf i))
    (mul_nonneg (div_nonneg hdt (by linarith)) (hMq i))

/-- Pauli-exclusion bound preservation (`0 ≤ f ≤ 1 / θ₀`) under the implicit BGK collision
step for `0 ≤ dt`, `0 < ε`. -/
theorem isPauliBounded_imex1CollisionExplicit {D : ℕ} {θ₀ dt ε : ℝ} (hdt : 0 ≤ dt)
    (hε : 0 < ε) {fStar MqNext : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsPauliBounded θ₀ fStar) (hMq : IsPauliBounded θ₀ MqNext) :
    IsPauliBounded θ₀ (imex1CollisionExplicit dt ε fStar MqNext) := by
  rw [isPauliBounded_iff]
  intro v
  have hsum_pos : 0 < ε + dt := by linarith
  have hw1 : 0 ≤ ε / (ε + dt) := div_nonneg hε.le hsum_pos.le
  have hw2 : 0 ≤ dt / (ε + dt) := div_nonneg hdt hsum_pos.le
  have hw_sum : ε / (ε + dt) + dt / (ε + dt) = 1 := by
    rw [← add_div, div_self hsum_pos.ne']
  refine ⟨imex1CollisionExplicit_nonneg hdt hε (fun w ↦ (hf w).1) (fun w ↦ (hMq w).1) v, ?_⟩
  rw [imex1CollisionExplicit_fn_apply]
  calc (ε / (ε + dt)) * fStar v + (dt / (ε + dt)) * MqNext v
      ≤ (ε / (ε + dt)) * (1 / θ₀) + (dt / (ε + dt)) * (1 / θ₀) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf v).2 hw1)
          (mul_le_mul_of_nonneg_left (hMq v).2 hw2)
    _ = (ε / (ε + dt) + dt / (ε + dt)) * (1 / θ₀) := by ring
    _ = 1 / θ₀ := by rw [hw_sum, one_mul]

/-- Asymptotic-preserving relaxation of the first-order collision step (`\eqref{eq:col_step}`):
for fixed `0 < dt`, `imex1CollisionExplicit dt ε fStar MqNext → MqNext` as `ε → 0⁺`. -/
theorem tendsto_imex1CollisionExplicit_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {dt : ℝ} (hdt : 0 < dt) (fStar MqNext : E) :
    Tendsto (fun ε : ℝ ↦ imex1CollisionExplicit dt ε fStar MqNext) (𝓝[>] 0) (𝓝 MqNext) := by
  have h1 : Tendsto (fun ε : ℝ ↦ ε / (ε + dt)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ ε / (ε + dt)) 0 :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) (by simp [hdt.ne'])
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ dt / (ε + dt)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ dt / (ε + dt)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by simp [hdt.ne'])
    simpa [div_self hdt.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [imex1CollisionExplicit_def] using (h1.smul_const fStar).add (h2.smul_const MqNext)

/-- Canonical `ars111Tableau` (`ARS(1,1,1)`) identification for the first-order IMEX scheme
`\eqref{eq:AP_time}`: with implicit damping `L = (-ε⁻¹) • id` and explicit convection-equilibrium
operator `N fCurr = -hermiteConvectionRHS ... + ε⁻¹ • MqNext`, stage solutions with `X 0 = fCurr`
are in exact bijection with `SatisfiesIMEX1Unsplit`. -/
theorem ars111Tableau_isDAEStageSolution_iff_imex1Unsplit {D M : ℕ}
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (fCurr MqNext : MultiIndexBound D M → ℝ) (fxDeriv : Fin D → MultiIndexBound D M → ℝ)
    (N : (MultiIndexBound D M → ℝ) → (MultiIndexBound D M → ℝ))
    (hN : N fCurr = -hermiteConvectionRHS D M uBar TBar fxDeriv + ε⁻¹ • MqNext)
    {X : Fin 2 → MultiIndexBound D M → ℝ} (h0 : X 0 = fCurr) :
    ars111Tableau.IsDAEStageSolution LinearMap.id
        ((-ε⁻¹) • (LinearMap.id :
          (MultiIndexBound D M → ℝ) →ₗ[ℝ] (MultiIndexBound D M → ℝ)))
        N dt fCurr X ↔
      SatisfiesIMEX1Unsplit D M uBar TBar dt ε fCurr (X 1) MqNext fxDeriv := by
  rw [ars111Tableau_isDAEStageSolution_iff_of_stage_zero h0, satisfiesIMEX1Unsplit_iff, hN]
  constructor <;> intro h
  · have hmul := congrArg (dt⁻¹ • ·) h
    ext α
    have hα := congrFun hmul α
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      neg_smul, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.sub_apply]
      at hα ⊢
    have hdt1 : dt⁻¹ * (dt * (ε⁻¹ * X 1 α)) = ε⁻¹ * X 1 α := by
      rw [← mul_assoc, inv_mul_cancel₀ hdt, one_mul]
    have hdt2 : dt⁻¹ * (dt * (-hermiteConvectionRHS D M uBar TBar fxDeriv α +
        ε⁻¹ * MqNext α)) =
        -hermiteConvectionRHS D M uBar TBar fxDeriv α + ε⁻¹ * MqNext α := by
      rw [← mul_assoc, inv_mul_cancel₀ hdt, one_mul]
    have hlin : dt⁻¹ * (X 1 α + dt * (ε⁻¹ * X 1 α)) =
        dt⁻¹ * (fCurr α + dt * (-hermiteConvectionRHS D M uBar TBar fxDeriv α +
          ε⁻¹ * MqNext α)) := by simpa [sub_neg_eq_add] using hα
    rw [mul_add, mul_add, hdt1, hdt2] at hlin
    linarith
  · have hmul := congrArg (dt • ·) h
    ext α
    have hα := congrFun hmul α
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      neg_smul, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.sub_apply]
      at hα ⊢
    have hdt1 : dt * (dt⁻¹ * (X 1 α - fCurr α)) = X 1 α - fCurr α := by
      rw [← mul_assoc, mul_inv_cancel₀ hdt, one_mul]
    rw [mul_add, hdt1] at hα
    linarith

/-- Under `ars111Tableau` (`ars111Tableau_isStifflyAccurate`), the step output `odeStageOut` equals
the final stage `X 1`, which in turn equals the explicit collision update of `imex1ConvectionStep`.
-/
theorem ars111Tableau_odeStageOut_eq_imex1CollisionExplicit {D M : ℕ}
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) {dt ε : ℝ} (hdt : dt ≠ 0) (hε : ε ≠ 0)
    (hsum : ε + dt ≠ 0) (fCurr MqNext : MultiIndexBound D M → ℝ)
    (fxDeriv : Fin D → MultiIndexBound D M → ℝ)
    (N : (MultiIndexBound D M → ℝ) → (MultiIndexBound D M → ℝ))
    (hN : N fCurr = -hermiteConvectionRHS D M uBar TBar fxDeriv + ε⁻¹ • MqNext)
    {X : Fin 2 → MultiIndexBound D M → ℝ} (h0 : X 0 = fCurr)
    (hX : ars111Tableau.IsDAEStageSolution LinearMap.id
      ((-ε⁻¹) • (LinearMap.id :
        (MultiIndexBound D M → ℝ) →ₗ[ℝ] (MultiIndexBound D M → ℝ)))
      N dt fCurr X) :
    ars111Tableau.odeStageOut
        ((-ε⁻¹) • (LinearMap.id :
          (MultiIndexBound D M → ℝ) →ₗ[ℝ] (MultiIndexBound D M → ℝ)))
        N dt fCurr X = X 1 ∧
      X 1 = imex1CollisionExplicit dt ε
        (imex1ConvectionStep D M uBar TBar dt fCurr fxDeriv) MqNext := by
  have hout :
      ars111Tableau.odeStageOut
        ((-ε⁻¹) • (LinearMap.id :
          (MultiIndexBound D M → ℝ) →ₗ[ℝ] (MultiIndexBound D M → ℝ)))
        N dt fCurr X = X 1 :=
    IMEXButcherTableau.odeStageOut_eq_last_of_isDAEStageSolution ars111Tableau_isStifflyAccurate hX
  have hunsplit :=
    (ars111Tableau_isDAEStageSolution_iff_imex1Unsplit uBar TBar hdt ε fCurr MqNext fxDeriv N
      hN h0).mp hX
  have hcol :=
    (satisfiesIMEX1Unsplit_iff_collisionStep_of_convection uBar TBar hdt ε fCurr (X 1) MqNext
      fxDeriv).mp hunsplit
  exact ⟨hout, (satisfiesBGKCollisionStep_iff_eq_explicit hdt hε hsum _ _ _).mp hcol⟩

end IMEX1AndSplitting

/-! ### Section 2: Collisional Conservation and Equilibrium Invariance (`Mq^{n+1} = Mq^{n+1,*}`) -/

section CollisionalInvariance

/-- Conservation of Hermite mass (`α = 0`), momentum (`α = e_k`), and energy (`∑_k α_{2 e_k}`)
across the implicit BGK collision step whenever the BGK collision vector
`Q^{n+1} = M_q^{n+1} - f^{n+1}` annihilates those moments (`\eqref{eq:conserv}`). -/
theorem hermite_conservedMoments_eq_of_bgkCollisionStep {D M : ℕ} {dt ε : ℝ}
    (hdt : dt ≠ 0)
    {fStar fNext MqNext : MultiIndexBound D M → ℝ}
    (hcol : SatisfiesBGKCollisionStep dt ε fStar fNext MqNext)
    (hQ0 : hermiteBGKCollisionCoeff MqNext fNext ⟨0, by simp⟩ = 0)
    (hQ1 : ∀ (h1 : 1 ≤ M) (k : Fin D),
      hermiteBGKCollisionCoeff MqNext fNext
        ⟨Pi.single k 1, by
          have hs : (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) = 1 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩ = 0)
    (hQ2 : ∀ (h2 : 2 ≤ M),
      (∑ k : Fin D, hermiteBGKCollisionCoeff MqNext fNext
        ⟨Pi.single k 2, by
          have hs : (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) = 2 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 2)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩) = 0) :
    fNext ⟨0, by simp⟩ = fStar ⟨0, by simp⟩ ∧
      (∀ (h1 : 1 ≤ M) (k : Fin D),
        fNext ⟨Pi.single k 1, by
          have hs : (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) = 1 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩ =
        fStar ⟨Pi.single k 1, by
          have hs : (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) = 1 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩) ∧
      (∀ (h2 : 2 ≤ M),
        (∑ k : Fin D, fNext ⟨Pi.single k 2, by
          have hs : (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) = 2 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 2)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩) =
        ∑ k : Fin D, fStar ⟨Pi.single k 2, by
          have hs : (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) = 2 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 2)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩) := by
  have hdiff : ∀ α : MultiIndexBound D M,
      fNext α - fStar α = (dt / ε) * hermiteBGKCollisionCoeff MqNext fNext α := fun α ↦ by
    have hα := congrArg (dt * ·) (congrFun hcol α)
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hα
    rw [← mul_assoc, mul_inv_cancel₀ hdt, one_mul] at hα
    simpa [div_eq_mul_inv, mul_assoc, hermiteBGKCollisionCoeff_apply] using hα
  refine ⟨?_, ?_, ?_⟩
  · have h := hdiff ⟨0, by simp⟩; rw [hQ0, mul_zero] at h; linarith
  · intro h1 k
    have hs1 : ∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j ≤ M := by
      have hs : (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) = 1 := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
          (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
      linarith
    have h := hdiff ⟨Pi.single k 1, hs1⟩
    rw [hQ1 h1 k, mul_zero] at h; linarith
  · intro h2
    have hs2 : ∀ k : Fin D, ∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j ≤ M := fun k ↦ by
      have hs : (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) = 2 := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 2)
          (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
      linarith
    have hsum_diff :
        (∑ k : Fin D, (fNext ⟨Pi.single k 2, hs2 k⟩ - fStar ⟨Pi.single k 2, hs2 k⟩)) = 0 := by
      have heq :
          (∑ k : Fin D, (fNext ⟨Pi.single k 2, hs2 k⟩ - fStar ⟨Pi.single k 2, hs2 k⟩)) =
            (dt / ε) * ∑ k : Fin D, hermiteBGKCollisionCoeff MqNext fNext
              ⟨Pi.single k 2, hs2 k⟩ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hdiff ⟨Pi.single k 2, hs2 k⟩
      rw [heq, hQ2 h2, mul_zero]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum_diff
    exact hsum_diff

/-- Macroscopic-moment invariance across the implicit velocity-space BGK collision step: if `fNext`
and `fStar` satisfy `(fNext v - fStar v) / dt = ε⁻¹ (MqNext v - fNext v)` and `MqNext` matches
the moments of `fNext`, then `fNext` and `fStar` share identical `macroDensity`, `macroVelocity`,
and `macroInternalEnergy`, and `MqNext` also satisfies `MatchesMacroMoments MqNext fStar`. -/
theorem matchesMacroMoments_of_bgkCollisionStep {D : ℕ} {dt ε : ℝ} (hdt : dt ≠ 0) (hε : ε ≠ 0)
    (hsum : ε + dt ≠ 0) {fStar fNext MqNext : EuclideanSpace ℝ (Fin D) → ℝ}
    (hcol : ∀ v, SatisfiesBGKCollisionStep dt ε (fStar v) (fNext v) (MqNext v))
    (hmom : MatchesMacroMoments MqNext fNext)
    (hNi : Integrable fNext) (hMi : Integrable MqNext)
    (hNvi : Integrable (fun v ↦ fNext v • v)) (hMvi : Integrable (fun v ↦ MqNext v • v))
    (hN2i : Integrable (fun v ↦ ‖v - macroVelocity fNext‖ ^ 2 * fNext v))
    (hM2i : Integrable (fun v ↦ ‖v - macroVelocity fNext‖ ^ 2 * MqNext v)) :
    macroDensity fNext = macroDensity fStar ∧
      macroVelocity fNext = macroVelocity fStar ∧
      macroInternalEnergy fNext = macroInternalEnergy fStar ∧
      MatchesMacroMoments MqNext fStar := by
  have hrel : ∀ v, ε * (fNext v - fStar v) = dt * (MqNext v - fNext v) := fun v ↦ by
    have hv := (satisfiesBGKCollisionStep_iff_eq_explicit hdt hε hsum _ _ _).mp (hcol v)
    rw [imex1CollisionExplicit_def] at hv
    simp only [smul_eq_mul] at hv
    have hmul := congrArg ((ε + dt) * ·) hv
    have h1 : (ε + dt) * (ε / (ε + dt) * fStar v + dt / (ε + dt) * MqNext v) =
        ε * fStar v + dt * MqNext v := by field_simp [hsum]
    rw [h1] at hmul
    linarith
  have hfStar_pt : ∀ v, fStar v = fNext v - (dt / ε) * (MqNext v - fNext v) := fun v ↦ by
    have h := hrel v
    have hc : ε * fStar v = ε * fNext v - dt * (MqNext v - fNext v) := by linarith
    have hc2 := congrArg (ε⁻¹ * ·) hc
    have hl : ε⁻¹ * (ε * fStar v) = fStar v := by field_simp [hε]
    have hr : ε⁻¹ * (ε * fNext v - dt * (MqNext v - fNext v)) =
        fNext v - (dt / ε) * (MqNext v - fNext v) := by field_simp [hε]
    rw [hl, hr] at hc2
    exact hc2
  have hmass : (∫ v, fStar v) = ∫ v, fNext v := by
    have hdiff_i : Integrable (fun v ↦ (dt / ε) * (MqNext v - fNext v)) :=
      (hMi.sub hNi).const_mul (dt / ε)
    calc (∫ v, fStar v) = ∫ v, (fNext v - (dt / ε) * (MqNext v - fNext v)) :=
          integral_congr_ae (Filter.Eventually.of_forall hfStar_pt)
      _ = (∫ v, fNext v) - ∫ v, (dt / ε) * (MqNext v - fNext v) := integral_sub hNi hdiff_i
      _ = (∫ v, fNext v) - (dt / ε) * ((∫ v, MqNext v) - ∫ v, fNext v) := by
          rw [integral_const_mul, integral_sub hMi hNi]
      _ = ∫ v, fNext v := by rw [hmom.1, sub_self, mul_zero, sub_zero]
  have hmom_v : (∫ v, fStar v • v) = ∫ v, fNext v • v := by
    have hdiff_vi : Integrable (fun v ↦ (dt / ε) • (MqNext v • v - fNext v • v)) :=
      (hMvi.sub hNvi).smul (dt / ε)
    have hpt : (fun v ↦ fStar v • v) =
        fun v ↦ fNext v • v - (dt / ε) • (MqNext v • v - fNext v • v) := by
      ext v i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hfStar_pt v]
      ring
    calc (∫ v, fStar v • v) =
          ∫ v, (fNext v • v - (dt / ε) • (MqNext v • v - fNext v • v)) := by rw [hpt]
      _ = (∫ v, fNext v • v) - ∫ v, (dt / ε) • (MqNext v • v - fNext v • v) :=
          integral_sub hNvi hdiff_vi
      _ = (∫ v, fNext v • v) - (dt / ε) • ((∫ v, MqNext v • v) - ∫ v, fNext v • v) := by
          rw [integral_smul, integral_sub hMvi hNvi]
      _ = ∫ v, fNext v • v := by rw [hmom.2.1, sub_self, smul_zero, sub_zero]
  have hρ : macroDensity fNext = macroDensity fStar := by
    rw [macroDensity_def, macroDensity_def, hmass]
  have hu : macroVelocity fNext = macroVelocity fStar := by
    rw [macroVelocity_def, macroVelocity_def, hρ, hmom_v]
  have hcent : (∫ v, ‖v - macroVelocity fNext‖ ^ 2 * fStar v) =
      ∫ v, ‖v - macroVelocity fNext‖ ^ 2 * fNext v := by
    have hdiff_2i : Integrable (fun v ↦ (dt / ε) *
        (‖v - macroVelocity fNext‖ ^ 2 * MqNext v - ‖v - macroVelocity fNext‖ ^ 2 * fNext v)) :=
      (hM2i.sub hN2i).const_mul (dt / ε)
    have hpt : (fun v ↦ ‖v - macroVelocity fNext‖ ^ 2 * fStar v) =
        fun v ↦ ‖v - macroVelocity fNext‖ ^ 2 * fNext v -
          (dt / ε) * (‖v - macroVelocity fNext‖ ^ 2 * MqNext v -
            ‖v - macroVelocity fNext‖ ^ 2 * fNext v) := by
      ext v; rw [hfStar_pt v]; ring
    calc (∫ v, ‖v - macroVelocity fNext‖ ^ 2 * fStar v) =
          ∫ v, (‖v - macroVelocity fNext‖ ^ 2 * fNext v -
            (dt / ε) * (‖v - macroVelocity fNext‖ ^ 2 * MqNext v -
              ‖v - macroVelocity fNext‖ ^ 2 * fNext v)) := by rw [hpt]
      _ = (∫ v, ‖v - macroVelocity fNext‖ ^ 2 * fNext v) -
            ∫ v, (dt / ε) * (‖v - macroVelocity fNext‖ ^ 2 * MqNext v -
              ‖v - macroVelocity fNext‖ ^ 2 * fNext v) := integral_sub hN2i hdiff_2i
      _ = (∫ v, ‖v - macroVelocity fNext‖ ^ 2 * fNext v) -
            (dt / ε) * ((∫ v, ‖v - macroVelocity fNext‖ ^ 2 * MqNext v) -
              ∫ v, ‖v - macroVelocity fNext‖ ^ 2 * fNext v) := by
          rw [integral_const_mul, integral_sub hM2i hN2i]
      _ = ∫ v, ‖v - macroVelocity fNext‖ ^ 2 * fNext v := by
          rw [hmom.2.2, sub_self, mul_zero, sub_zero]
  have he₀ : macroInternalEnergy fNext = macroInternalEnergy fStar := by
    rw [macroInternalEnergy_def, macroInternalEnergy_def, hρ, ← hu, hcent]
  refine ⟨hρ, hu, he₀, ?_⟩
  rw [matchesMacroMoments_iff, ← hu]
  exact ⟨hmom.1.trans hmass.symm, hmom.2.1.trans hmom_v.symm, hmom.2.2.trans hcent.symm⟩

private lemma integrable_smul_quantumMaxwellian_local {D : ℕ} {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun v ↦ quantumMaxwellian z u T θ₀ v • v) := by
  have hdom : Integrable (fun v ↦ ‖v - u‖ ^ 1 * quantumMaxwellian z u T θ₀ v +
      ‖u‖ * quantumMaxwellian z u T θ₀ v) :=
    (integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u 1).add
      ((integrable_quantumMaxwellian hz hT hθz u).const_mul ‖u‖)
  refine hdom.mono'
    (((continuous_quantumMaxwellian hz hT hθz u).smul continuous_id).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  have hMq := (quantumMaxwellian_pos hz hT hθz u v).le
  rw [norm_smul, Real.norm_of_nonneg hMq]
  nlinarith [norm_le_norm_sub_add v u, pow_one ‖v - u‖]

private lemma quantumMaxwellian_three_moment_integrable {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hdom : -1 ≤ z * θ₀) (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (quantumMaxwellian z u T θ₀) ∧
      Integrable (fun v ↦ quantumMaxwellian z u T θ₀ v • v) ∧
      Integrable (fun v ↦ ‖v - u‖ ^ 2 * quantumMaxwellian z u T θ₀ v) := by
  rcases lt_or_eq_of_le hdom with hsub | hcrit
  · have hθz : 0 < z⁻¹ + θ₀ := by
      have : z * (z⁻¹ + θ₀) = 1 + z * θ₀ := by rw [mul_add, mul_inv_cancel₀ hz.ne']
      nlinarith
    exact ⟨integrable_quantumMaxwellian hz hT hθz u,
      integrable_smul_quantumMaxwellian_local hz hT hθz u,
      integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u 2⟩
  · have hθn : θ₀ < 0 := by nlinarith
    have hz_eq : z = -θ₀⁻¹ := by field_simp [hθn.ne]; linarith
    subst hz_eq
    have heq := (criticalBoseMaxwellian_def u T θ₀).symm
    simp_rw [heq]
    exact ⟨integrable_criticalBoseMaxwellian (by decide : 3 ≤ 3) hT hθn u,
      integrable_smul_criticalBoseMaxwellian (by decide : 3 ≤ 3) hT hθn u,
      integrable_norm_sub_sq_mul_criticalBoseMaxwellian (by decide : 3 ≤ 3) hT hθn u⟩

/-- Proof of `\boldsymbol{\mathcal{M}}_q^{n+1} = \boldsymbol{\mathcal{M}}_q^{n+1,\ast}`
(`article_model.tex:128`) in `D = 3`: if `fNext` and `fStar` satisfy the collision step
`\eqref{eq:col_step}` (`0 < dt`, `0 < ε`),
`MqNext = quantumMaxwellian z1 (macroVelocity fNext) T1 θ₀` matches `fNext`, and
`MqStar = quantumMaxwellian z2 (macroVelocity fStar) T2 θ₀` matches `fStar`,
then `(z1, T1) = (z2, T2)` and `MqNext = MqStar`. -/
theorem quantumMaxwellian_next_eq_star_of_bgkCollisionStep {dt ε θ₀ z1 T1 z2 T2 : ℝ}
    (hdt : 0 < dt) (hε : 0 < ε) (hθ : θ₀ ≠ 0)
    (hz1 : 0 < z1) (hT1 : 0 < T1) (hdom1 : -1 ≤ z1 * θ₀)
    (hz2 : 0 < z2) (hT2 : 0 < T2) (hdom2 : -1 ≤ z2 * θ₀)
    {fStar fNext : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcol : ∀ v, SatisfiesBGKCollisionStep dt ε (fStar v) (fNext v)
      (quantumMaxwellian z1 (macroVelocity fNext) T1 θ₀ v))
    (hmom1 : MatchesMacroMoments (quantumMaxwellian z1 (macroVelocity fNext) T1 θ₀) fNext)
    (hmom2 : MatchesMacroMoments (quantumMaxwellian z2 (macroVelocity fStar) T2 θ₀) fStar)
    (hNi : Integrable fNext) (hNvi : Integrable (fun v ↦ fNext v • v))
    (hN2i : Integrable (fun v ↦ ‖v - macroVelocity fNext‖ ^ 2 * fNext v))
    (he₀ : 0 < macroInternalEnergy fNext) :
    z1 = z2 ∧ T1 = T2 ∧
      quantumMaxwellian z1 (macroVelocity fNext) T1 θ₀ =
        quantumMaxwellian z2 (macroVelocity fStar) T2 θ₀ := by
  obtain ⟨hMi, hMvi, hM2i⟩ :=
    quantumMaxwellian_three_moment_integrable hz1 hT1 hdom1 (macroVelocity fNext)
  obtain ⟨_, hu_eq, he₀_eq, hmom_star⟩ :=
    matchesMacroMoments_of_bgkCollisionStep hdt.ne' hε.ne' (by linarith) hcol hmom1
      hNi hMi hNvi hMvi hN2i hM2i
  rw [hu_eq] at hmom_star
  have hdom1' : (-1 < z1 * θ₀ ∧ 0 < 3) ∨ (z1 * θ₀ = -1 ∧ 3 ≤ 3) :=
    (lt_or_eq_of_le hdom1).elim (fun h ↦ Or.inl ⟨h, by decide⟩) (fun h ↦ Or.inr ⟨h.symm, by decide⟩)
  have hdom2' : (-1 < z2 * θ₀ ∧ 0 < 3) ∨ (z2 * θ₀ = -1 ∧ 3 ≤ 3) :=
    (lt_or_eq_of_le hdom2).elim (fun h ↦ Or.inl ⟨h, by decide⟩) (fun h ↦ Or.inr ⟨h.symm, by decide⟩)
  have hsys1 :=
    (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hz1 hT1 hθ hdom1').mp
      hmom_star
  have hsys2 :=
    (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hz2 hT2 hθ hdom2').mp
      hmom2
  have heS : 0 < macroInternalEnergy fStar := he₀_eq ▸ he₀
  rw [satisfiesNonlinearSystem_three_iff heS hz1 hT1 hθ hdom1] at hsys1
  rw [satisfiesNonlinearSystem_three_iff heS hz2 hT2 hθ hdom2] at hsys2
  have hy_eq : -z1 * θ₀ = -z2 * θ₀ := by
    rcases lt_or_gt_of_ne hθ with hθn | hθp
    · have hy1 : -z1 * θ₀ ∈ Set.Ioc (0 : ℝ) 1 := by
        refine ⟨?_, by linarith⟩
        nlinarith [mul_neg_of_pos_of_neg hz1 hθn]
      have hy2 : -z2 * θ₀ ∈ Set.Ioc (0 : ℝ) 1 := by
        refine ⟨?_, by linarith⟩
        nlinarith [mul_neg_of_pos_of_neg hz2 hθn]
      have hL31 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 3 / 2) (by norm_num) hy1
      have hL51 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 5 / 2) (by norm_num) hy1
      have hL32 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 3 / 2) (by norm_num) hy2
      have hL52 := Real.boseEinsteinIntegral_pos_of_mem_Ioc (s := 5 / 2) (by norm_num) hy2
      have hb_eq : boseRatio (-z1 * θ₀) = boseRatio (-z2 * θ₀) := by
        rw [boseRatio_def, boseRatio_def, ← abs_of_pos hL31, ← abs_of_pos hL51,
          ← abs_of_pos hL32, ← abs_of_pos hL52, hsys1.1, hsys2.1]
      exact strictMonoOn_boseRatio.injOn hy1 hy2 hb_eq
    · have hy1 : -z1 * θ₀ ∈ Set.Iio (0 : ℝ) := by
        change -z1 * θ₀ < 0; nlinarith [mul_pos hz1 hθp]
      have hy2 : -z2 * θ₀ ∈ Set.Iio (0 : ℝ) := by
        change -z2 * θ₀ < 0; nlinarith [mul_pos hz2 hθp]
      have hL31 := Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) hy1
      have hL51 := Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy1
      have hL32 := Real.boseEinsteinIntegral_neg_of_neg (α := 3 / 2) (by norm_num) hy2
      have hL52 := Real.boseEinsteinIntegral_neg_of_neg (α := 5 / 2) (by norm_num) hy2
      have hf_eq : fermiRatio (-z1 * θ₀) = fermiRatio (-z2 * θ₀) := by
        rw [fermiRatio_def, fermiRatio_def, ← abs_of_neg hL31, ← abs_of_neg hL51,
          ← abs_of_neg hL32, ← abs_of_neg hL52, hsys1.1, hsys2.1]
      exact strictAntiOn_fermiRatio.injOn hy1 hy2 hf_eq
  have hz_eq : z1 = z2 := mul_right_cancel₀ hθ (by linarith)
  have hT_eq : T1 = T2 := by rw [hsys1.2, hsys2.2, hy_eq]
  refine ⟨hz_eq, hT_eq, ?_⟩
  rw [hu_eq, hz_eq, hT_eq]

/-- Hermite-space consequence of `quantumMaxwellian_next_eq_star_of_bgkCollisionStep`: every Hermite
coefficient `\mathcal{M}_{q,\alpha}^{n+1}` equals `\mathcal{M}_{q,\alpha}^{n+1,\ast}`. -/
theorem hermiteCoeff_quantumMaxwellian_next_eq_star_of_bgkCollisionStep
    (uBar : EuclideanSpace ℝ (Fin 3)) (TBar : ℝ) {dt ε θ₀ z1 T1 z2 T2 : ℝ}
    (hdt : 0 < dt) (hε : 0 < ε) (hθ : θ₀ ≠ 0)
    (hz1 : 0 < z1) (hT1 : 0 < T1) (hdom1 : -1 ≤ z1 * θ₀)
    (hz2 : 0 < z2) (hT2 : 0 < T2) (hdom2 : -1 ≤ z2 * θ₀)
    {fStar fNext : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcol : ∀ v, SatisfiesBGKCollisionStep dt ε (fStar v) (fNext v)
      (quantumMaxwellian z1 (macroVelocity fNext) T1 θ₀ v))
    (hmom1 : MatchesMacroMoments (quantumMaxwellian z1 (macroVelocity fNext) T1 θ₀) fNext)
    (hmom2 : MatchesMacroMoments (quantumMaxwellian z2 (macroVelocity fStar) T2 θ₀) fStar)
    (hNi : Integrable fNext) (hNvi : Integrable (fun v ↦ fNext v • v))
    (hN2i : Integrable (fun v ↦ ‖v - macroVelocity fNext‖ ^ 2 * fNext v))
    (he₀ : 0 < macroInternalEnergy fNext) (α : Fin 3 → ℕ) :
    hermiteCoeff uBar TBar (quantumMaxwellian z1 (macroVelocity fNext) T1 θ₀) α =
      hermiteCoeff uBar TBar (quantumMaxwellian z2 (macroVelocity fStar) T2 θ₀) α := by
  have heq := (quantumMaxwellian_next_eq_star_of_bgkCollisionStep hdt hε hθ hz1 hT1 hdom1
    hz2 hT2 hdom2 hcol hmom1 hmom2 hNi hNvi hN2i he₀).2.2
  rw [heq]

end CollisionalInvariance

/-! ### Section 3: Second-Order IMEX Scheme (`\eqref{eq:second}`) -/

section SecondOrderIMEX

/-- Two-stage second-order Crank–Nicolson IMEX scheme `\eqref{eq:second}`:
1. `(dt / 2)⁻¹ • (fHalf - fCurr) + hermiteConvectionRHS ... fxDerivCurr = ε⁻¹ • Q^{n+1/2}`,
2. `dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS ... fxDerivHalf = (2 ε)⁻¹ • (Q^{n+1} + Q^n)`. -/
def SatisfiesIMEX2 (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt ε : ℝ)
    (fCurr fHalf fNext MqCurr MqHalf MqNext : MultiIndexBound D M → ℝ)
    (fxDerivCurr fxDerivHalf : Fin D → MultiIndexBound D M → ℝ) : Prop :=
  (dt / 2)⁻¹ • (fHalf - fCurr) + hermiteConvectionRHS D M uBar TBar fxDerivCurr =
      ε⁻¹ • hermiteBGKCollisionCoeff MqHalf fHalf ∧
    dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS D M uBar TBar fxDerivHalf =
      (2 * ε)⁻¹ • (hermiteBGKCollisionCoeff MqNext fNext + hermiteBGKCollisionCoeff MqCurr fCurr)

/-- Definitional unfolding of `SatisfiesIMEX2`. -/
theorem satisfiesIMEX2_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt ε : ℝ)
    (fCurr fHalf fNext MqCurr MqHalf MqNext : MultiIndexBound D M → ℝ)
    (fxDerivCurr fxDerivHalf : Fin D → MultiIndexBound D M → ℝ) :
    SatisfiesIMEX2 D M uBar TBar dt ε fCurr fHalf fNext MqCurr MqHalf MqNext
        fxDerivCurr fxDerivHalf ↔
      (dt / 2)⁻¹ • (fHalf - fCurr) + hermiteConvectionRHS D M uBar TBar fxDerivCurr =
          ε⁻¹ • hermiteBGKCollisionCoeff MqHalf fHalf ∧
        dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS D M uBar TBar fxDerivHalf =
          (2 * ε)⁻¹ •
            (hermiteBGKCollisionCoeff MqNext fNext + hermiteBGKCollisionCoeff MqCurr fCurr) := by
  rfl

@[simp, grind =]
lemma satisfiesIMEX2_iff (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar dt ε : ℝ)
    (fCurr fHalf fNext MqCurr MqHalf MqNext : MultiIndexBound D M → ℝ)
    (fxDerivCurr fxDerivHalf : Fin D → MultiIndexBound D M → ℝ) :
    SatisfiesIMEX2 D M uBar TBar dt ε fCurr fHalf fNext MqCurr MqHalf MqNext
        fxDerivCurr fxDerivHalf ↔
      (dt / 2)⁻¹ • (fHalf - fCurr) + hermiteConvectionRHS D M uBar TBar fxDerivCurr =
          ε⁻¹ • (MqHalf - fHalf) ∧
        dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS D M uBar TBar fxDerivHalf =
          (2 * ε)⁻¹ • ((MqNext - fNext) + (MqCurr - fCurr)) := by
  simp [satisfiesIMEX2_def, hermiteBGKCollisionCoeff_eq_sub]

/-- Explicit closed-form solution for the second stage `\mathbf{f}^{n+1}` of `\eqref{eq:second}`:
$\frac{2\varepsilon}{2\varepsilon + \Delta t}(\mathbf{f}^n - \Delta t \sum_d \mathbf{A}_d
\partial_{x_d} \mathbf{f}^{n+1/2}) + \frac{\Delta t}{2\varepsilon + \Delta t}
(\boldsymbol{\mathcal{M}}_q^{n+1} + \mathbf{Q}^n)$. -/
noncomputable def imex2Stage2Explicit (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar dt ε : ℝ) (fCurr MqCurr MqNext : MultiIndexBound D M → ℝ)
    (fxDerivHalf : Fin D → MultiIndexBound D M → ℝ) : MultiIndexBound D M → ℝ :=
  ((2 * ε) / (2 * ε + dt)) • imex1ConvectionStep D M uBar TBar dt fCurr fxDerivHalf +
    (dt / (2 * ε + dt)) • (MqNext + hermiteBGKCollisionCoeff MqCurr fCurr)

/-- Definitional unfolding of `imex2Stage2Explicit`. -/
theorem imex2Stage2Explicit_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar dt ε : ℝ) (fCurr MqCurr MqNext : MultiIndexBound D M → ℝ)
    (fxDerivHalf : Fin D → MultiIndexBound D M → ℝ) :
    imex2Stage2Explicit D M uBar TBar dt ε fCurr MqCurr MqNext fxDerivHalf =
      ((2 * ε) / (2 * ε + dt)) • imex1ConvectionStep D M uBar TBar dt fCurr fxDerivHalf +
        (dt / (2 * ε + dt)) • (MqNext + hermiteBGKCollisionCoeff MqCurr fCurr) := by rfl

@[simp, grind =]
lemma imex2Stage2Explicit_apply (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar dt ε : ℝ) (fCurr MqCurr MqNext : MultiIndexBound D M → ℝ)
    (fxDerivHalf : Fin D → MultiIndexBound D M → ℝ) (α : MultiIndexBound D M) :
    imex2Stage2Explicit D M uBar TBar dt ε fCurr MqCurr MqNext fxDerivHalf α =
      ((2 * ε) / (2 * ε + dt)) * (fCurr α - dt * hermiteConvectionRHS D M uBar TBar fxDerivHalf α) +
        (dt / (2 * ε + dt)) * (MqNext α + (MqCurr α - fCurr α)) := by
  simp [imex2Stage2Explicit_def]; ring

/-- Stage 1 of `SatisfiesIMEX2` coincides identically with a half time-step `dt / 2` of the
first-order IMEX scheme `SatisfiesIMEX1Unsplit` (and its split convection-collision form when
`dt ≠ 0`, `ε ≠ 0`, `ε + dt / 2 ≠ 0`). -/
theorem satisfiesIMEX2_stage1_iff_imex1 {D M : ℕ} (uBar : EuclideanSpace ℝ (Fin D))
    (TBar dt ε : ℝ) (fCurr fHalf MqHalf : MultiIndexBound D M → ℝ)
    (fxDerivCurr : Fin D → MultiIndexBound D M → ℝ) :
    ((dt / 2)⁻¹ • (fHalf - fCurr) + hermiteConvectionRHS D M uBar TBar fxDerivCurr =
        ε⁻¹ • hermiteBGKCollisionCoeff MqHalf fHalf) ↔
      SatisfiesIMEX1Unsplit D M uBar TBar (dt / 2) ε fCurr fHalf MqHalf fxDerivCurr := by rfl

/-- Exact equivalence between Stage 2 of `SatisfiesIMEX2` and `imex2Stage2Explicit` whenever
`dt ≠ 0`, `ε ≠ 0`, and `2 * ε + dt ≠ 0`. -/
theorem satisfiesIMEX2_stage2_iff_eq_explicit {D M : ℕ} (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) {dt ε : ℝ} (hdt : dt ≠ 0) (hε : ε ≠ 0) (hsum : 2 * ε + dt ≠ 0)
    (fCurr fNext MqCurr MqNext : MultiIndexBound D M → ℝ)
    (fxDerivHalf : Fin D → MultiIndexBound D M → ℝ) :
    (dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS D M uBar TBar fxDerivHalf =
        (2 * ε)⁻¹ •
          (hermiteBGKCollisionCoeff MqNext fNext + hermiteBGKCollisionCoeff MqCurr fCurr)) ↔
      fNext = imex2Stage2Explicit D M uBar TBar dt ε fCurr MqCurr MqNext fxDerivHalf := by
  have h2ε : 2 * ε ≠ 0 := mul_ne_zero two_ne_zero hε
  constructor <;> intro h
  · have hmul := congrArg ((2 * ε * dt) • ·) h
    ext α
    have hα := congrFun hmul α
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      hermiteBGKCollisionCoeff_apply, imex2Stage2Explicit_apply] at hα ⊢
    have hL : 2 * ε * dt * (dt⁻¹ * (fNext α - fCurr α) +
          hermiteConvectionRHS D M uBar TBar fxDerivHalf α) =
        2 * ε * (fNext α - fCurr α) +
          2 * ε * dt * hermiteConvectionRHS D M uBar TBar fxDerivHalf α := by
      field_simp [hdt]
    have hR : 2 * ε * dt * ((2 * ε)⁻¹ * (MqNext α - fNext α + (MqCurr α - fCurr α))) =
        dt * (MqNext α - fNext α + (MqCurr α - fCurr α)) := by
      field_simp [h2ε]
    rw [hL, hR] at hα
    have hsol : (2 * ε + dt) * fNext α =
        2 * ε * (fCurr α - dt * hermiteConvectionRHS D M uBar TBar fxDerivHalf α) +
          dt * (MqNext α + (MqCurr α - fCurr α)) := by linarith
    calc fNext α = ((2 * ε + dt) * fNext α) / (2 * ε + dt) := by field_simp [hsum]
      _ = _ := by rw [hsol]; ring
  · subst h
    ext α
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      hermiteBGKCollisionCoeff_apply, imex2Stage2Explicit_apply]
    field_simp [hdt, h2ε, hsum]
    ring

/-- Conservation of Hermite mass, momentum, and energy evolution across Stage 2 of `IMEX2`:
whenever both `Q^{n+1} = M_q^{n+1} - f^{n+1}` and `Q^n = M_q^n - f^n` annihilate `α = 0`,
`α = e_k`, and `∑_k α_{2 e_k}`, the conserved moments satisfy
`f^{n+1} α = f^n α - Δt (∑_d A_d ∂_{x_d} f^{n+1/2}) α`. -/
theorem hermite_conservedMoments_eq_of_imex2Stage2 {D M : ℕ}
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) {dt ε : ℝ} (hdt : dt ≠ 0)
    {fCurr fNext MqCurr MqNext : MultiIndexBound D M → ℝ}
    {fxDerivHalf : Fin D → MultiIndexBound D M → ℝ}
    (hstage2 : dt⁻¹ • (fNext - fCurr) + hermiteConvectionRHS D M uBar TBar fxDerivHalf =
      (2 * ε)⁻¹ • (hermiteBGKCollisionCoeff MqNext fNext + hermiteBGKCollisionCoeff MqCurr fCurr))
    (hQnext0 : hermiteBGKCollisionCoeff MqNext fNext ⟨0, by simp⟩ = 0)
    (hQcurr0 : hermiteBGKCollisionCoeff MqCurr fCurr ⟨0, by simp⟩ = 0)
    (hQnext1 : ∀ (h1 : 1 ≤ M) (k : Fin D),
      hermiteBGKCollisionCoeff MqNext fNext
        ⟨Pi.single k 1, by
          have hs : (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) = 1 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩ = 0)
    (hQcurr1 : ∀ (h1 : 1 ≤ M) (k : Fin D),
      hermiteBGKCollisionCoeff MqCurr fCurr
        ⟨Pi.single k 1, by
          have hs : (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) = 1 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩ = 0)
    (hQnext2 : ∀ (h2 : 2 ≤ M),
      (∑ k : Fin D, hermiteBGKCollisionCoeff MqNext fNext
        ⟨Pi.single k 2, by
          have hs : (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) = 2 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 2)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩) = 0)
    (hQcurr2 : ∀ (h2 : 2 ≤ M),
      (∑ k : Fin D, hermiteBGKCollisionCoeff MqCurr fCurr
        ⟨Pi.single k 2, by
          have hs : (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) = 2 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 2)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩) = 0) :
    fNext ⟨0, by simp⟩ =
        imex1ConvectionStep D M uBar TBar dt fCurr fxDerivHalf ⟨0, by simp⟩ ∧
      (∀ (h1 : 1 ≤ M) (k : Fin D),
        fNext ⟨Pi.single k 1, by
          have hs : (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) = 1 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩ =
        imex1ConvectionStep D M uBar TBar dt fCurr fxDerivHalf
          ⟨Pi.single k 1, by
            have hs : (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) = 1 := by
              rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
                (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
            linarith⟩) ∧
      (∀ (h2 : 2 ≤ M),
        (∑ k : Fin D, fNext ⟨Pi.single k 2, by
          have hs : (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) = 2 := by
            rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 2)
              (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
          linarith⟩) =
        ∑ k : Fin D, imex1ConvectionStep D M uBar TBar dt fCurr fxDerivHalf
          ⟨Pi.single k 2, by
            have hs : (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) = 2 := by
              rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 2)
                (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
            linarith⟩) := by
  have hrel : ∀ α : MultiIndexBound D M,
      fNext α - imex1ConvectionStep D M uBar TBar dt fCurr fxDerivHalf α =
        (dt / (2 * ε)) *
          (hermiteBGKCollisionCoeff MqNext fNext α + hermiteBGKCollisionCoeff MqCurr fCurr α) :=
    fun α ↦ by
      have hα := congrFun hstage2 α
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        imex1ConvectionStep_apply] at hα ⊢
      have hmul := congrArg (dt * ·) hα
      have hL : dt * (dt⁻¹ * (fNext α - fCurr α) +
            hermiteConvectionRHS D M uBar TBar fxDerivHalf α) =
          fNext α - (fCurr α - dt * hermiteConvectionRHS D M uBar TBar fxDerivHalf α) := by
        field_simp [hdt]; ring
      rw [hL, ← mul_assoc, ← div_eq_mul_inv] at hmul
      exact hmul
  refine ⟨?_, ?_, ?_⟩
  · have h := hrel ⟨0, by simp⟩; rw [hQnext0, hQcurr0, add_zero, mul_zero] at h; linarith
  · intro h1 k
    have hs1 : ∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j ≤ M := by
      have hs : (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) = 1 := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
          (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
      linarith
    have h := hrel ⟨Pi.single k 1, hs1⟩
    rw [hQnext1 h1 k, hQcurr1 h1 k, add_zero, mul_zero] at h
    linarith
  · intro h2
    have hs2 : ∀ k : Fin D, ∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j ≤ M := fun k ↦ by
      have hs : (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) = 2 := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 2)
          (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
      linarith
    have hsum : (∑ k : Fin D, (fNext ⟨Pi.single k 2, hs2 k⟩ -
          imex1ConvectionStep D M uBar TBar dt fCurr fxDerivHalf ⟨Pi.single k 2, hs2 k⟩)) = 0 :=
      by
        have heq : (∑ k : Fin D, (fNext ⟨Pi.single k 2, hs2 k⟩ -
              imex1ConvectionStep D M uBar TBar dt fCurr fxDerivHalf
                ⟨Pi.single k 2, hs2 k⟩)) =
            (dt / (2 * ε)) * (∑ k : Fin D,
                hermiteBGKCollisionCoeff MqNext fNext ⟨Pi.single k 2, hs2 k⟩ +
              ∑ k : Fin D, hermiteBGKCollisionCoeff MqCurr fCurr ⟨Pi.single k 2, hs2 k⟩) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ hrel ⟨Pi.single k 2, hs2 k⟩
        rw [heq, hQnext2 h2, hQcurr2 h2, add_zero, mul_zero]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum
    exact hsum

/-- Asymptotic-preserving relaxation of Stage 2 of `IMEX2` as `ε → 0⁺` for fixed `0 < dt`:
`imex2Stage2Explicit → MqNext + Q^n`, reducing to `MqNext` on well-prepared equilibrium data. -/
theorem tendsto_imex2Stage2Explicit_at_zero {D M : ℕ}
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (fCurr MqCurr MqNext : MultiIndexBound D M → ℝ)
    (fxDerivHalf : Fin D → MultiIndexBound D M → ℝ) :
    Tendsto
      (fun ε : ℝ ↦ imex2Stage2Explicit D M uBar TBar dt ε fCurr MqCurr MqNext fxDerivHalf)
      (𝓝[>] 0) (𝓝 (MqNext + hermiteBGKCollisionCoeff MqCurr fCurr)) := by
  have h1 : Tendsto (fun ε : ℝ ↦ (2 * ε) / (2 * ε + dt)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (2 * ε) / (2 * ε + dt)) 0 :=
      (continuousAt_const.mul continuousAt_id).div
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const) (by simp [hdt.ne'])
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ dt / (2 * ε + dt)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ dt / (2 * ε + dt)) 0 :=
      continuousAt_const.div ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
        (by simp [hdt.ne'])
    simpa [div_self hdt.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [imex2Stage2Explicit_def] using
    (h1.smul_const (imex1ConvectionStep D M uBar TBar dt fCurr fxDerivHalf)).add
      (h2.smul_const (MqNext + hermiteBGKCollisionCoeff MqCurr fCurr))

/-- Asymptotic-preserving relaxation of `imex2Stage2Explicit` to `MqNext` as `ε → 0⁺` when the
initial state is in local equilibrium (`fCurr = MqCurr`, so `Q^n = 0`). -/
theorem tendsto_imex2Stage2Explicit_at_zero_of_eq {D M : ℕ}
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (MqCurr MqNext : MultiIndexBound D M → ℝ)
    (fxDerivHalf : Fin D → MultiIndexBound D M → ℝ) :
    Tendsto
      (fun ε : ℝ ↦ imex2Stage2Explicit D M uBar TBar dt ε MqCurr MqCurr MqNext fxDerivHalf)
      (𝓝[>] 0) (𝓝 MqNext) := by
  have hQ : hermiteBGKCollisionCoeff MqCurr MqCurr = 0 := by
    ext α; simp [hermiteBGKCollisionCoeff_apply]
  simpa [hQ] using
    tendsto_imex2Stage2Explicit_at_zero uBar TBar hdt MqCurr MqCurr MqNext fxDerivHalf

end SecondOrderIMEX

end Papers.arxiv_2312_16585
