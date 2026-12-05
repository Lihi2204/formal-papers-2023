module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp L. Kinon, Peter Betsch,
   "Energy-consistent integration of mechanical systems based on Livens principle",
   arXiv:2312.02825 (v1), https://arxiv.org/abs/2312.02825v1, DOI:
   https://doi.org/10.1007/s11044-024-10001-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02825.LivensPrinciple
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Holonomically Constrained Systems and Constrained Livens Principle

Formalizes Section 4 of Philipp L. Kinon and Peter Betsch,
*Energy-consistent integration of mechanical systems based on Livens principle*
(`arXiv:2312.02825v1`):

1. Holonomic constraint configuration set `constrainedConfigSet`, finite scalar constraint
vector map `finConstraintMap`,
   and constraint independence `IsIndependentConstraints` (surjectivity of `fderiv ℝ g q`,
   characterized for `m` scalar constraints by linear independence of the Riesz gradients
   `rieszGrad (g k) q`).
2. Augmented constrained Livens action `constrainedLivensAction` and its finite-sum scalar form
   `constrainedLivensActionFin`, together with the
   first variation `constrainedLivensFirstVariation`.
3. Constrained Livens Euler–Lagrange equations `IsConstrainedLivensSolution` and
   `IsConstrainedLivensSolutionFin`, the adjoint Jacobian gradient
   formula `adjoint_fderiv_finConstraintMap`, and stationarity equivalences
   `constrainedLivensFirstVariation_eq_zero_of_solution` and
   `isConstrainedLivensSolution_of_firstVariation_eq_zero`.
4. Hidden velocity constraints `\label{secondary_constraints}`: `Dg(q) v = 0` along constrained
   trajectories (`hiddenVelocityConstraint_of_eventuallyEq` and
   `inner_rieszGrad_hiddenVelocityConstraint`).
5. Proposition (`main.tex:277-292`): conservation of generalized energy
   `generalizedEnergy L (q t) (v t) (p t)` along solutions of `\label{HP_EL_cons}`
   (`hasDerivAt_generalizedEnergy_of_isConstrainedLivensSolution` and
   `generalizedEnergy_eq_of_isConstrainedLivensSolution`).

## Main declarations

- `Papers.arxiv_2312_02825.constrainedConfigSet`,
  `Papers.arxiv_2312_02825.finConstraintMap`,
  `Papers.arxiv_2312_02825.IsIndependentConstraints`,
  `Papers.arxiv_2312_02825.isIndependentConstraints_finConstraintMap_iff`.
- `Papers.arxiv_2312_02825.constrainedLivensAction`,
  `Papers.arxiv_2312_02825.constrainedLivensActionFin`,
  `Papers.arxiv_2312_02825.constrainedLivensAction_finConstraintMap`,
  `Papers.arxiv_2312_02825.constrainedLivensFirstVariation`.
- `Papers.arxiv_2312_02825.IsConstrainedLivensSolution`,
  `Papers.arxiv_2312_02825.IsConstrainedLivensSolutionFin`,
  `Papers.arxiv_2312_02825.adjoint_fderiv_finConstraintMap`,
  `Papers.arxiv_2312_02825.isConstrainedLivensSolutionFin_iff`,
  `Papers.arxiv_2312_02825.constrainedLivensFirstVariation_eq_zero_of_solution`,
  `Papers.arxiv_2312_02825.isConstrainedLivensSolution_of_firstVariation_eq_zero`.
- `Papers.arxiv_2312_02825.hiddenVelocityConstraint_of_eventuallyEq`,
  `Papers.arxiv_2312_02825.inner_rieszGrad_hiddenVelocityConstraint`.
- `Papers.arxiv_2312_02825.hasDerivAt_generalizedEnergy_of_isConstrainedLivensSolution`,
  `Papers.arxiv_2312_02825.generalizedEnergy_eq_of_isConstrainedLivensSolution`,
  `Papers.arxiv_2312_02825.generalizedEnergy_eq_of_isConstrainedLivensSolutionFin`.

## Source correspondence

- `main.tex` (`arXiv:2312.02825v1`, Section 4):
  - `\label{eq:constraints-holonomic}` (`main.tex:240-248`): `constrainedConfigSet`,
    `finConstraintMap`, `IsIndependentConstraints`,
    `isIndependentConstraints_finConstraintMap_iff`.
  - `\label{eq:functional_Livens_holonom}` (`main.tex:250-254`): `constrainedLivensAction`,
    `constrainedLivensActionFin`, `constrainedLivensAction_finConstraintMap`.
  - `\label{HP_EL_cons}` (`main.tex:255-264`): `IsConstrainedLivensSolution`,
    `IsConstrainedLivensSolutionFin`, `adjoint_fderiv_finConstraintMap`,
    `isConstrainedLivensSolutionFin_iff`, `constrainedLivensFirstVariation`,
    `constrainedLivensFirstVariation_eq_zero_of_solution`,
    `isConstrainedLivensSolution_of_firstVariation_eq_zero`.
  - `\label{secondary_constraints}` (`main.tex:269-272`):
    `hiddenVelocityConstraint_of_eventuallyEq`, `inner_rieszGrad_hiddenVelocityConstraint`.
  - Proposition (`main.tex:277-292`):
    `hasDerivAt_generalizedEnergy_of_isConstrainedLivensSolution`,
    `generalizedEnergy_eq_of_isConstrainedLivensSolution`,
    `generalizedEnergy_eq_of_isConstrainedLivensSolutionFin`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2312_02825

local notation "rieszGrad" => gradient

private lemma inner_rieszGrad_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x y : E) :
    ⟪gradient f x, y⟫_ℝ = fderiv ℝ f x y := by
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x), y⟫_ℝ = fderiv ℝ f x y
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

section HolonomicConstraints

/-- Configuration constraint set `Q = {q | g q = 0}` defined by a holonomic constraint map
`g : E → F`. -/
def constrainedConfigSet {E F : Type*} [Zero F] (g : E → F) : Set E :=
  {q | g q = 0}

lemma constrainedConfigSet_def {E F : Type*} [Zero F] (g : E → F) :
    constrainedConfigSet g = {q | g q = 0} :=
  rfl

@[simp]
lemma mem_constrainedConfigSet {E F : Type*} [Zero F] (g : E → F) (q : E) :
    q ∈ constrainedConfigSet g ↔ g q = 0 :=
  Iff.rfl

/-- Vector-valued constraint map `q ↦ (g 0 q, ..., g (m - 1) q) ∈ EuclideanSpace ℝ (Fin m)`
assembled from `m` scalar constraint functions `g : Fin m → E → ℝ`. -/
noncomputable def finConstraintMap {E : Type*} {m : ℕ} (g : Fin m → E → ℝ) (q : E) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k ↦ g k q)

lemma finConstraintMap_def {E : Type*} {m : ℕ} (g : Fin m → E → ℝ) (q : E) :
    finConstraintMap g q = WithLp.toLp 2 (fun k ↦ g k q) :=
  rfl

@[simp]
lemma finConstraintMap_apply {E : Type*} {m : ℕ} (g : Fin m → E → ℝ) (q : E) (k : Fin m) :
    finConstraintMap g q k = g k q :=
  rfl

lemma inner_toLp_fin {m : ℕ} (x y : Fin m → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = ∑ k : Fin m, x k * y k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

theorem constrainedConfigSet_finConstraintMap {E : Type*} {m : ℕ} (g : Fin m → E → ℝ) :
    constrainedConfigSet (finConstraintMap g) = {q | ∀ k : Fin m, g k q = 0} := by
  ext q
  simp [constrainedConfigSet, PiLp.ext_iff]

/-- Regularity / constraint independence condition at `q`: the Fréchet derivative `fderiv ℝ g q`
is surjective (corresponding to full row rank `m` of `Dg(q)` in `main.tex:245`). -/
def IsIndependentConstraints {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (q : E) : Prop :=
  Function.Surjective (fderiv ℝ g q)

lemma isIndependentConstraints_def {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (q : E) :
    IsIndependentConstraints g q ↔ Function.Surjective (fderiv ℝ g q) :=
  Iff.rfl

section FinConstraintDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Fréchet derivative of `finConstraintMap g` at `q` when every scalar constraint `g k` is
differentiable at `q`. -/
theorem hasFDerivAt_finConstraintMap {m : ℕ} {g : Fin m → E → ℝ} {q : E}
    (hg : ∀ k : Fin m, DifferentiableAt ℝ (g k) q) :
    HasFDerivAt (finConstraintMap g)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (g k) q)) q := by
  have hpi : HasFDerivAt (fun u (k : Fin m) ↦ g k u)
      (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (g k) q) q :=
    hasFDerivAt_pi.mpr fun k ↦ (hg k).hasFDerivAt
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp q hpi

omit [CompleteSpace E] in
@[simp]
theorem fderiv_finConstraintMap_apply {m : ℕ} {g : Fin m → E → ℝ} {q : E}
    (hg : ∀ k : Fin m, DifferentiableAt ℝ (g k) q) (v : E) (k : Fin m) :
    fderiv ℝ (finConstraintMap g) q v k = fderiv ℝ (g k) q v := by
  rw [(hasFDerivAt_finConstraintMap hg).fderiv]
  rfl

/-- Adjoint of the constraint Jacobian `fderiv ℝ (finConstraintMap g) q` applied to a multiplier
vector `WithLp.toLp 2 lam` equals the linear combination `∑ k, lam k • rieszGrad (g k) q`. -/
theorem adjoint_fderiv_finConstraintMap {m : ℕ} {g : Fin m → E → ℝ} {q : E}
    (hg : ∀ k : Fin m, DifferentiableAt ℝ (g k) q) (lam : Fin m → ℝ) :
    (fderiv ℝ (finConstraintMap g) q).adjoint (WithLp.toLp 2 lam) =
      ∑ k : Fin m, lam k • rieszGrad (g k) q := by
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [ContinuousLinearMap.adjoint_inner_left, inner_toLp_fin, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_finConstraintMap_apply hg, inner_smul_left, inner_rieszGrad_left]
  simp

/-- Surjectivity of the constraint Jacobian `fderiv ℝ (finConstraintMap g) q` (full rank `m`) is
equivalent to linear independence of the constraint Riesz gradients `rieszGrad (g k) q`. -/
theorem isIndependentConstraints_finConstraintMap_iff {m : ℕ} {g : Fin m → E → ℝ} {q : E}
    (hg : ∀ k : Fin m, DifferentiableAt ℝ (g k) q) :
    IsIndependentConstraints (finConstraintMap g) q ↔
      LinearIndependent ℝ (fun k : Fin m ↦ rieszGrad (g k) q) := by
  set T : E →L[ℝ] EuclideanSpace ℝ (Fin m) := fderiv ℝ (finConstraintMap g) q
  have hker_iff : (∀ y : EuclideanSpace ℝ (Fin m), T.adjoint y = 0 → y = 0) ↔
      LinearIndependent ℝ (fun k : Fin m ↦ rieszGrad (g k) q) := by
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro hinj lam hsum
      have hy : T.adjoint (WithLp.toLp 2 lam) = 0 := by
        rw [adjoint_fderiv_finConstraintMap hg, hsum]
      have h0 := hinj (WithLp.toLp 2 lam) hy
      intro k
      exact congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z k) h0
    · intro hli y hy
      have hy' : T.adjoint (WithLp.toLp 2 (WithLp.ofLp y)) = 0 := hy
      rw [adjoint_fderiv_finConstraintMap hg] at hy'
      have hlam := hli (WithLp.ofLp y) hy'
      ext k
      exact hlam k
  rw [isIndependentConstraints_def, ← hker_iff]
  constructor
  · intro hsurj y hy
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v, rfl⟩ := hsurj w
    rw [← ContinuousLinearMap.adjoint_inner_left, hy, inner_zero_left, inner_zero_left]
  · intro hinj
    have htop : LinearMap.range T.toLinearMap = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro y hy
      apply hinj y
      apply (InnerProductSpace.toDual ℝ E).injective
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, inner_zero_left]
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      exact hy (T v) ⟨v, rfl⟩
    intro w
    have hw : w ∈ LinearMap.range T.toLinearMap := htop ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ := hw
    exact ⟨v, hv⟩

end FinConstraintDerivatives

end HolonomicConstraints

section ConstrainedLivensActionAndEL

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Augmented constrained Livens action integral:
`\hat{S}(q, v, p, lam) = S(q, v, p) + ∫ t in 0..T, ⟪lam t, g (q t)⟫`. -/
noncomputable def constrainedLivensAction (L : E → E → ℝ) (g : E → F)
    (q v p : ℝ → E) (lam : ℝ → F) (T : ℝ) : ℝ :=
  livensAction L q v p T + ∫ t in (0 : ℝ)..T, ⟪lam t, g (q t)⟫_ℝ

omit [CompleteSpace E] [CompleteSpace F] in
lemma constrainedLivensAction_def (L : E → E → ℝ) (g : E → F)
    (q v p : ℝ → E) (lam : ℝ → F) (T : ℝ) :
    constrainedLivensAction L g q v p lam T =
      livensAction L q v p T + ∫ t in (0 : ℝ)..T, ⟪lam t, g (q t)⟫_ℝ :=
  rfl

omit [CompleteSpace E] [CompleteSpace F] in
/-- Finite-sum scalar constraint form of the augmented constrained Livens action. -/
noncomputable def constrainedLivensActionFin {m : ℕ} (L : E → E → ℝ) (g : Fin m → E → ℝ)
    (q v p : ℝ → E) (lam : ℝ → Fin m → ℝ) (T : ℝ) : ℝ :=
  livensAction L q v p T + ∫ t in (0 : ℝ)..T, ∑ k : Fin m, lam t k * g k (q t)

omit [CompleteSpace E] [CompleteSpace F] in
lemma constrainedLivensActionFin_def {m : ℕ} (L : E → E → ℝ) (g : Fin m → E → ℝ)
    (q v p : ℝ → E) (lam : ℝ → Fin m → ℝ) (T : ℝ) :
    constrainedLivensActionFin L g q v p lam T =
      livensAction L q v p T + ∫ t in (0 : ℝ)..T, ∑ k : Fin m, lam t k * g k (q t) :=
  rfl

omit [CompleteSpace E] [CompleteSpace F] in
/-- Exact agreement between `constrainedLivensAction` on `finConstraintMap g` and
`constrainedLivensActionFin`. -/
theorem constrainedLivensAction_finConstraintMap {m : ℕ} (L : E → E → ℝ) (g : Fin m → E → ℝ)
    (q v p : ℝ → E) (lam : ℝ → Fin m → ℝ) (T : ℝ) :
    constrainedLivensAction L (finConstraintMap g) q v p
      (fun t ↦ WithLp.toLp 2 (lam t)) T =
      constrainedLivensActionFin L g q v p lam T := by
  rw [constrainedLivensAction_def, constrainedLivensActionFin_def]
  congr 2 with t
  exact inner_toLp_fin (lam t) (fun k ↦ g k (q t))

omit [CompleteSpace F] in
/-- First variation of the augmented constrained Livens action `\hat{S}(q, v, p, lam)` in the
direction `(δq, δv, δp, δlam)`. -/
noncomputable def constrainedLivensFirstVariation (L : E → E → ℝ) (g : E → F)
    (q v p δq δv δp : ℝ → E) (lam δlam : ℝ → F) (T : ℝ) : ℝ :=
  livensFirstVariation L q v p δq δv δp T +
    ∫ t in (0 : ℝ)..T, (⟪δlam t, g (q t)⟫_ℝ + ⟪lam t, fderiv ℝ g (q t) (δq t)⟫_ℝ)

omit [CompleteSpace F] in
lemma constrainedLivensFirstVariation_def (L : E → E → ℝ) (g : E → F)
    (q v p δq δv δp : ℝ → E) (lam δlam : ℝ → F) (T : ℝ) :
    constrainedLivensFirstVariation L g q v p δq δv δp lam δlam T =
      livensFirstVariation L q v p δq δv δp T +
        ∫ t in (0 : ℝ)..T, (⟪δlam t, g (q t)⟫_ℝ + ⟪lam t, fderiv ℝ g (q t) (δq t)⟫_ℝ) :=
  rfl

/-- Constrained Livens Euler–Lagrange equations:
`\dot{q} = v`, `\dot{p} = D₁ L(q, v) - Dg(q)* lam`, `p = D₂ L(q, v)`, and `g(q) = 0`. -/
def IsConstrainedLivensSolution (L : E → E → ℝ) (g : E → F)
    (q v p : ℝ → E) (lam : ℝ → F) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt q (v t) t ∧
    HasDerivAt p
      (rieszGrad (fun u ↦ L u (v t)) (q t) - (fderiv ℝ g (q t)).adjoint (lam t)) t ∧
    p t = rieszGrad (L (q t)) (v t) ∧
    g (q t) = 0

/-- Component-wise scalar constraint form of `\label{HP_EL_cons}` for `m` scalar constraints
`g : Fin m → E → ℝ`. -/
def IsConstrainedLivensSolutionFin {m : ℕ} (L : E → E → ℝ) (g : Fin m → E → ℝ)
    (q v p : ℝ → E) (lam : ℝ → Fin m → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt q (v t) t ∧
    HasDerivAt p
      (rieszGrad (fun u ↦ L u (v t)) (q t) - ∑ k : Fin m, lam t k • rieszGrad (g k) (q t)) t ∧
    p t = rieszGrad (L (q t)) (v t) ∧
    ∀ k : Fin m, g k (q t) = 0

/-- Equivalence between `IsConstrainedLivensSolution` on `finConstraintMap g` and
`IsConstrainedLivensSolutionFin`. -/
theorem isConstrainedLivensSolutionFin_iff {m : ℕ} (L : E → E → ℝ) (g : Fin m → E → ℝ)
    (q v p : ℝ → E) (lam : ℝ → Fin m → ℝ) (s : Set ℝ)
    (hg : ∀ t ∈ s, ∀ k : Fin m, DifferentiableAt ℝ (g k) (q t)) :
    IsConstrainedLivensSolution L (finConstraintMap g) q v p
      (fun t ↦ WithLp.toLp 2 (lam t)) s ↔
      IsConstrainedLivensSolutionFin L g q v p lam s := by
  refine forall₂_congr fun t ht ↦ ?_
  rw [adjoint_fderiv_finConstraintMap (hg t ht)]
  simp [PiLp.ext_iff]

/-- Along any solution `(q, v, p, lam)` of `\label{HP_EL_cons}` on `[0, T]`, the constrained
first variation `constrainedLivensFirstVariation` at multiplier `-lam` (matching the sign
convention between `\label{eq:functional_Livens_holonom}` and `\label{HP_EL_cons2}`) vanishes
for all admissible variations `(δq, δv, δp, δlam)` with `δq 0 = 0` and `δq T = 0`. -/
theorem constrainedLivensFirstVariation_eq_zero_of_solution {L : E → E → ℝ} {g : E → F}
    {q v p δq δv δp : ℝ → E} {lam δlam : ℝ → F} {T : ℝ}
    (hsol : IsConstrainedLivensSolution L g q v p lam (Set.uIcc (0 : ℝ) T))
    (hδq0 : δq 0 = 0) (hδqT : δq T = 0)
    (hδq_diff : ∀ t ∈ Set.uIcc (0 : ℝ) T, DifferentiableAt ℝ δq t)
    (hint₁ : IntervalIntegrable
      (fun t ↦ ⟪rieszGrad (fun u ↦ L u (v t)) (q t), δq t⟫_ℝ +
        ⟪rieszGrad (L (q t)) (v t), δv t⟫_ℝ +
        ⟪δp t, deriv q t - v t⟫_ℝ +
        ⟪p t, deriv δq t - δv t⟫_ℝ)
      MeasureTheory.volume 0 T)
    (hint₂ : IntervalIntegrable
      (fun t ↦ ⟪δlam t, g (q t)⟫_ℝ + ⟪-lam t, fderiv ℝ g (q t) (δq t)⟫_ℝ)
      MeasureTheory.volume 0 T)
    (hint₃ : IntervalIntegrable
      (fun t ↦ ⟪rieszGrad (fun u ↦ L u (v t)) (q t) -
          (fderiv ℝ g (q t)).adjoint (lam t), δq t⟫_ℝ +
        ⟪p t, deriv δq t⟫_ℝ)
      MeasureTheory.volume 0 T) :
    constrainedLivensFirstVariation L g q v p δq δv δp (fun t ↦ -lam t) δlam T = 0 := by
  rw [constrainedLivensFirstVariation_def, livensFirstVariation_def,
    ← intervalIntegral.integral_add hint₁ hint₂]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ((⟪rieszGrad (fun u ↦ L u (v t)) (q t), δq t⟫_ℝ +
          ⟪rieszGrad (L (q t)) (v t), δv t⟫_ℝ +
          ⟪δp t, deriv q t - v t⟫_ℝ +
          ⟪p t, deriv δq t - δv t⟫_ℝ) +
        (⟪δlam t, g (q t)⟫_ℝ + ⟪-lam t, fderiv ℝ g (q t) (δq t)⟫_ℝ)) =
      (⟪rieszGrad (fun u ↦ L u (v t)) (q t) -
          (fderiv ℝ g (q t)).adjoint (lam t), δq t⟫_ℝ +
        ⟪p t, deriv δq t⟫_ℝ) := by
    intro t ht
    obtain ⟨hq, _, hp3, hg0⟩ := hsol t ht
    rw [hq.deriv, sub_self, inner_zero_right, add_zero, hg0, inner_zero_right, zero_add,
      ← hp3, inner_sub_right, inner_sub_left, inner_neg_left,
      ← ContinuousLinearMap.adjoint_inner_left]
    ring
  rw [intervalIntegral.integral_congr hcongr,
    integral_inner_deriv_add_deriv_inner (fun t ht ↦ (hsol t ht).2.1)
      (fun t ht ↦ (hδq_diff t ht).hasDerivAt) hint₃,
    hδqT, hδq0]
  simp

/-- Conversely, if the reduced constrained first-variation integrand vanishes for all variations
`(δq, δv, δp, δlam)` with `δq 0 = 0` and `δq T = 0`, then `\label{HP_EL_cons}` holds on
`(0, T)`. -/
theorem isConstrainedLivensSolution_of_firstVariation_eq_zero {L : E → E → ℝ} {g : E → F}
    {q v p pDot : ℝ → E} {lam : ℝ → F} {T : ℝ}
    (hq_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ q t)
    (hp_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt p (pDot t) t)
    (hstat : ∀ (δq δv δp : ℝ → E) (δlam : ℝ → F), δq 0 = 0 → δq T = 0 →
      ∀ t ∈ Set.Ioo (0 : ℝ) T,
        ⟪rieszGrad (fun u ↦ L u (v t)) (q t) -
            (fderiv ℝ g (q t)).adjoint (lam t) - pDot t, δq t⟫_ℝ +
          ⟪rieszGrad (L (q t)) (v t) - p t, δv t⟫_ℝ +
          ⟪δp t, deriv q t - v t⟫_ℝ +
          ⟪δlam t, g (q t)⟫_ℝ = 0) :
    IsConstrainedLivensSolution L g q v p lam (Set.Ioo (0 : ℝ) T) := by
  intro t ht
  have h1 : deriv q t - v t = 0 := by
    have h0 := hstat (fun _ ↦ 0) (fun _ ↦ 0) (fun τ ↦ deriv q τ - v τ) (fun _ ↦ 0) rfl rfl t ht
    simp only [inner_zero_right, inner_zero_left, zero_add, add_zero,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0
  have h3 : rieszGrad (L (q t)) (v t) - p t = 0 := by
    have h0 := hstat (fun _ ↦ 0) (fun τ ↦ rieszGrad (L (q τ)) (v τ) - p τ)
      (fun _ ↦ 0) (fun _ ↦ 0) rfl rfl t ht
    simp only [inner_zero_right, inner_zero_left, zero_add, add_zero,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0
  have h4 : g (q t) = 0 := by
    have h0 := hstat (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun τ ↦ g (q τ)) rfl rfl t ht
    simp only [inner_zero_right, inner_zero_left, zero_add,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0
  have h2 : rieszGrad (fun u ↦ L u (v t)) (q t) -
      (fderiv ℝ g (q t)).adjoint (lam t) - pDot t = 0 := by
    let w : ℝ → E := fun τ ↦
      (τ * (T - τ)) • (rieszGrad (fun u ↦ L u (v τ)) (q τ) -
        (fderiv ℝ g (q τ)).adjoint (lam τ) - pDot τ)
    have hw0 : w 0 = 0 := by simp [w]
    have hwT : w T = 0 := by simp [w]
    have h0 := hstat w (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) hw0 hwT t ht
    simp only [w, inner_zero_right, inner_zero_left, add_zero, inner_smul_right,
      real_inner_self_eq_norm_sq] at h0
    have hpos : 0 < t * (T - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have hsq : ‖rieszGrad (fun u ↦ L u (v t)) (q t) -
        (fderiv ℝ g (q t)).adjoint (lam t) - pDot t‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  refine ⟨?_, ?_, ?_, h4⟩
  · rw [← sub_eq_zero.mp h1]
    exact (hq_diff t ht).hasDerivAt
  · rw [sub_eq_zero.mp h2]
    exact hp_deriv t ht
  · exact (sub_eq_zero.mp h3).symm

end ConstrainedLivensActionAndEL

section HiddenVelocityConstraintsAndEnergy

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Hidden velocity constraints (`\label{secondary_constraints}`, `main.tex:269-272`)**: if
`g (q τ) = 0` holds near `t`, `HasDerivAt q (v t) t`, and `HasFDerivAt g dg (q t)`, then
`dg (v t) = 0`. -/
theorem hiddenVelocityConstraint_of_eventuallyEq {g : E → F} {q v : ℝ → E}
    {dg : E →L[ℝ] F} {t : ℝ}
    (hg_ev : ∀ᶠ τ in nhds t, g (q τ) = 0)
    (hq : HasDerivAt q (v t) t)
    (hg : HasFDerivAt g dg (q t)) :
    dg (v t) = 0 := by
  have hcomp : HasDerivAt (fun τ ↦ g (q τ)) (dg (v t)) t :=
    HasFDerivAt.comp_hasDerivAt t hg hq
  have hzero : HasDerivAt (fun τ ↦ g (q τ)) (0 : F) t :=
    (hasDerivAt_const t (0 : F)).congr_of_eventuallyEq hg_ev
  exact hcomp.unique hzero

/-- Component-wise hidden velocity constraint: for each
scalar constraint `g k`, `⟪rieszGrad (g k) (q t), v t⟫ = 0`. -/
theorem inner_rieszGrad_hiddenVelocityConstraint {g : E → ℝ} {q v : ℝ → E} {t : ℝ}
    (hg_ev : ∀ᶠ τ in nhds t, g (q τ) = 0)
    (hq : HasDerivAt q (v t) t)
    (hg : DifferentiableAt ℝ g (q t)) :
    ⟪rieszGrad g (q t), v t⟫_ℝ = 0 := by
  rw [inner_rieszGrad_left]
  exact hiddenVelocityConstraint_of_eventuallyEq hg_ev hq hg.hasFDerivAt

/-- Intermediate derivative identity along solutions of `\label{HP_EL_cons}` (`main.tex:289`):
`(d/dt) E(q, v, p) = -⟪lam t, Dg(q t) (v t)⟫`. -/
theorem hasDerivAt_generalizedEnergy_sub_constraint {L : E → E → ℝ} {g : E → F}
    {q v p : ℝ → E} {lam : ℝ → F} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hsol : IsConstrainedLivensSolution L g q v p lam s)
    {vDot : E} (hv : HasDerivAt v vDot t)
    {dL : E × E →L[ℝ] ℝ} (hL : HasFDerivAt (Function.uncurry L) dL (q t, v t)) :
    HasDerivAt (fun τ ↦ generalizedEnergy L (q τ) (v τ) (p τ))
      (-⟪lam t, fderiv ℝ g (q t) (v t)⟫_ℝ) t := by
  obtain ⟨hq, hp, hp3, _⟩ := hsol t ht
  have hL1 : HasFDerivAt (fun u ↦ L u (v t)) (dL.comp (ContinuousLinearMap.inl ℝ E E)) (q t) :=
    HasFDerivAt.comp (q t) (f := fun u ↦ (u, v t)) (g := Function.uncurry L) hL
      (HasFDerivAt.prodMk (hasFDerivAt_id (q t)) (hasFDerivAt_const (v t) (q t)))
  have hL2 : HasFDerivAt (L (q t)) (dL.comp (ContinuousLinearMap.inr ℝ E E)) (v t) :=
    HasFDerivAt.comp (v t) (f := fun w ↦ (q t, w)) (g := Function.uncurry L) hL
      (HasFDerivAt.prodMk (hasFDerivAt_const (q t) (v t)) (hasFDerivAt_id (v t)))
  have hLcomp : HasDerivAt (fun τ ↦ L (q τ) (v τ)) (dL (v t, vDot)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := fun τ ↦ (q τ, v τ)) hL (hq.prodMk hv)
  have hinner : HasDerivAt (fun τ ↦ ⟪p τ, v τ⟫_ℝ)
      (⟪rieszGrad (fun u ↦ L u (v t)) (q t) -
          (fderiv ℝ g (q t)).adjoint (lam t), v t⟫_ℝ + ⟪p t, vDot⟫_ℝ) t := by
    refine (hp.inner ℝ hv).congr_deriv ?_
    exact add_comm _ _
  have hd1 : ⟪rieszGrad (fun u ↦ L u (v t)) (q t), v t⟫_ℝ = dL (v t, 0) := by
    rw [inner_rieszGrad_left, hL1.fderiv]
    simp
  have hd2 : ⟪p t, vDot⟫_ℝ = dL (0, vDot) := by
    rw [hp3, inner_rieszGrad_left, hL2.fderiv]
    simp
  have hdL_split : dL (v t, vDot) = dL (v t, 0) + dL (0, vDot) := by
    have hpair : (v t, vDot) = (v t, (0 : E)) + ((0 : E), vDot) := by ext <;> simp
    rw [hpair, map_add]
  refine (hinner.sub hLcomp).congr_deriv ?_
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left, hd1, hd2, hdL_split]
  ring

/-- **Conservation of generalized energy in the constrained setting
(Proposition `main.tex:277-292`)**: along any trajectory `(q, v, p, lam)` satisfying
`\label{HP_EL_cons}` on a neighborhood `s` of `t`, the time derivative of
`generalizedEnergy L (q t) (v t) (p t)` vanishes identically. -/
theorem hasDerivAt_generalizedEnergy_of_isConstrainedLivensSolution {L : E → E → ℝ} {g : E → F}
    {q v p : ℝ → E} {lam : ℝ → F} {s : Set ℝ} {t : ℝ} (hs : s ∈ nhds t)
    (hsol : IsConstrainedLivensSolution L g q v p lam s)
    {vDot : E} (hv : HasDerivAt v vDot t)
    {dL : E × E →L[ℝ] ℝ} (hL : HasFDerivAt (Function.uncurry L) dL (q t, v t))
    (hg : DifferentiableAt ℝ g (q t)) :
    HasDerivAt (fun τ ↦ generalizedEnergy L (q τ) (v τ) (p τ)) 0 t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hg_ev : ∀ᶠ τ in nhds t, g (q τ) = 0 := by
    filter_upwards [hs] with τ hτ
    exact (hsol τ hτ).2.2.2
  have hhid : fderiv ℝ g (q t) (v t) = 0 :=
    hiddenVelocityConstraint_of_eventuallyEq hg_ev (hsol t ht).1 hg.hasFDerivAt
  refine (hasDerivAt_generalizedEnergy_sub_constraint ht hsol hv hL).congr_deriv ?_
  rw [hhid, inner_zero_right, neg_zero]

/-- Along any solution `(q, v, p, lam)` of `\label{HP_EL_cons}` on an open convex time interval
`s`, the generalized energy `generalizedEnergy L (q t) (v t) (p t)` is constant in time. -/
theorem generalizedEnergy_eq_of_isConstrainedLivensSolution {L : E → E → ℝ} {g : E → F}
    {q v p : ℝ → E} {lam : ℝ → F} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hsol : IsConstrainedLivensSolution L g q v p lam s)
    (hv : ∀ t ∈ s, DifferentiableAt ℝ v t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (Function.uncurry L) (q t, v t))
    (hg : ∀ t ∈ s, DifferentiableAt ℝ g (q t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    generalizedEnergy L (q t₁) (v t₁) (p t₁) = generalizedEnergy L (q t₀) (v t₀) (p t₀) := by
  have hsub : Set.uIcc t₀ t₁ ⊆ s := by
    rw [← segment_eq_uIcc]
    exact hs_conv.segment_subset ht₀ ht₁
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_generalizedEnergy_of_isConstrainedLivensSolution
      (hs_open.mem_nhds (hsub ht)) hsol
      (hv t (hsub ht)).hasDerivAt (hL t (hsub ht)).hasFDerivAt (hg t (hsub ht)))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h0
  exact sub_eq_zero.mp h0.symm

/-- Along any solution `(q, v, p, lam)` of the component-wise constrained Livens equations
`IsConstrainedLivensSolutionFin` on an open convex time interval `s`, the
generalized energy `generalizedEnergy L (q t) (v t) (p t)` is constant in time. -/
theorem generalizedEnergy_eq_of_isConstrainedLivensSolutionFin {m : ℕ} {L : E → E → ℝ}
    {g : Fin m → E → ℝ} {q v p : ℝ → E} {lam : ℝ → Fin m → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hsol : IsConstrainedLivensSolutionFin L g q v p lam s)
    (hv : ∀ t ∈ s, DifferentiableAt ℝ v t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (Function.uncurry L) (q t, v t))
    (hg : ∀ t ∈ s, ∀ k : Fin m, DifferentiableAt ℝ (g k) (q t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    generalizedEnergy L (q t₁) (v t₁) (p t₁) = generalizedEnergy L (q t₀) (v t₀) (p t₀) :=
  generalizedEnergy_eq_of_isConstrainedLivensSolution hs_open hs_conv
    ((isConstrainedLivensSolutionFin_iff L g q v p lam s hg).mpr hsol)
    hv hL (fun t ht ↦ (hasFDerivAt_finConstraintMap (hg t ht)).differentiableAt) ht₀ ht₁

end HiddenVelocityConstraintsAndEnergy

end Papers.arxiv_2312_02825
