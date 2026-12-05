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

public import Papers.arxiv_2312_02825.MechanicalSystems
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Livens Principle, Generalized Energy Conservation, and Equivalence Theorems

Formalizes Section 3 of Philipp L. Kinon and Peter Betsch,
*Energy-consistent integration of mechanical systems based on Livens principle*
(`arXiv:2312.02825v1`):

1. Augmented action functional `livensAction`, integration-by-parts
   first variation `livensFirstVariation` with vanishing endpoint variations `δq(0) = δq(T) = 0`,
   and the Livens Euler–Lagrange equations `IsLivensSolution`.
2. Generalized energy function `generalizedEnergy` and the
   equivalent generalized-energy formulation `IsLivensAlternativeSolution`.
3. Proposition (`main.tex:212-223`): conservation of `generalizedEnergy` along solutions of
   `\label{HP_EL}` (`hasDerivAt_generalizedEnergy_of_isLivensSolution` and
   `generalizedEnergy_eq_of_isLivensSolution`).
4. Remarks (`main.tex:225-234`): recovery of the Euler–Lagrange equations of the second kind
   `eulerLagrangeSecondKind_of_isLivensSolution` and equivalence with canonical Hamiltonian
   dynamics `isLivensSolution_mechanical_iff_hamiltonian` when the mass operator is invertible.

## Main declarations

- `Papers.arxiv_2312_02825.livensAction`, `Papers.arxiv_2312_02825.livensFirstVariation`,
  `Papers.arxiv_2312_02825.livensFirstVariation_eq_zero_of_isLivensSolution`,
  `Papers.arxiv_2312_02825.isLivensSolution_of_firstVariation_eq_zero`.
- `Papers.arxiv_2312_02825.IsLivensSolution`, `Papers.arxiv_2312_02825.generalizedEnergy`,
  `Papers.arxiv_2312_02825.IsLivensAlternativeSolution`,
  `Papers.arxiv_2312_02825.isLivensSolution_iff_alternative`.
- `Papers.arxiv_2312_02825.hasDerivAt_generalizedEnergy_of_isLivensSolution`,
  `Papers.arxiv_2312_02825.generalizedEnergy_eq_of_isLivensSolution`.
- `Papers.arxiv_2312_02825.eulerLagrangeSecondKind_of_isLivensSolution`,
  `Papers.arxiv_2312_02825.generalizedEnergy_eq_totalEnergy_of_fiber`,
  `Papers.arxiv_2312_02825.generalizedEnergy_eq_mechanicalHamiltonian`,
  `Papers.arxiv_2312_02825.isLivensSolution_mechanical_iff_hamiltonian`.

## Source correspondence

- `main.tex` (`arXiv:2312.02825v1`, Section 3):
  - `\label{livens_principle}` (`main.tex:165-171`): `livensAction`.
  - `\label{HP_EL}` (`main.tex:177-185`): `IsLivensSolution`,
    `livensFirstVariation_eq_zero_of_isLivensSolution`,
    `isLivensSolution_of_firstVariation_eq_zero`.
  - `\label{generalized_energy}` (`main.tex:188-194`): `generalizedEnergy`.
  - `\label{HP_EL_new}` (`main.tex:196-210`): `livensAction_eq_generalizedEnergy`,
    `IsLivensAlternativeSolution`, `isLivensSolution_iff_alternative`.
  - Proposition (`main.tex:212-223`): `hasDerivAt_generalizedEnergy_of_isLivensSolution`,
    `generalizedEnergy_eq_of_isLivensSolution`.
  - Remark (`main.tex:225-230`): `eulerLagrangeSecondKind_of_isLivensSolution`.
  - Remark (`main.tex:232-234`): `generalizedEnergy_eq_totalEnergy_of_fiber`,
    `generalizedEnergy_eq_mechanicalHamiltonian`,
    `isLivensSolution_mechanical_iff_hamiltonian`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open NumericalAnalysis
open PaperLib.NumericalAnalysis

namespace Papers.arxiv_2312_02825

local notation "rieszGrad" => gradient

private lemma inner_rieszGrad_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x y : E) :
    ⟪gradient f x, y⟫_ℝ = fderiv ℝ f x y := by
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x), y⟫_ℝ = fderiv ℝ f x y
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma rieszGrad_neg' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    gradient (fun u ↦ -f u) x = -gradient f x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun u ↦ -f u) x) =
    -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
  have h : fderiv ℝ (fun u ↦ -f u) x = -fderiv ℝ f x := fderiv_neg
  rw [h, map_neg]

private lemma rieszGrad_sub' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun u ↦ f u - g u) x = gradient f x - gradient g x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun u ↦ f u - g u) x) =
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) -
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x)
  have h : fderiv ℝ (fun u ↦ f u - g u) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [h, map_sub]

private lemma rieszGrad_inner_left' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a x : E) :
    gradient (fun u ↦ ⟪a, u⟫_ℝ) x = a := by
  change (InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun u ↦ (InnerProductSpace.toDual ℝ E a) u) x) = a
  rw [ContinuousLinearMap.fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply a

section LivensActionAndEulerLagrange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Augmented action integral for Livens principle on `[0, T]`:
`S(q, v, p) = ∫ t in 0..T, (L (q t) (v t) + ⟪p t, deriv q t - v t⟫)`. -/
noncomputable def livensAction (L : E → E → ℝ) (q v p : ℝ → E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (L (q t) (v t) + ⟪p t, deriv q t - v t⟫_ℝ)

omit [CompleteSpace E] in
lemma livensAction_def (L : E → E → ℝ) (q v p : ℝ → E) (T : ℝ) :
    livensAction L q v p T =
      ∫ t in (0 : ℝ)..T, (L (q t) (v t) + ⟪p t, deriv q t - v t⟫_ℝ) :=
  rfl

/-- First variation of the Livens action `S(q, v, p)` in the direction `(δq, δv, δp)`. -/
noncomputable def livensFirstVariation (L : E → E → ℝ)
    (q v p δq δv δp : ℝ → E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (⟪rieszGrad (fun u ↦ L u (v t)) (q t), δq t⟫_ℝ +
      ⟪rieszGrad (L (q t)) (v t), δv t⟫_ℝ +
      ⟪δp t, deriv q t - v t⟫_ℝ +
      ⟪p t, deriv δq t - δv t⟫_ℝ)

lemma livensFirstVariation_def (L : E → E → ℝ)
    (q v p δq δv δp : ℝ → E) (T : ℝ) :
    livensFirstVariation L q v p δq δv δp T =
      ∫ t in (0 : ℝ)..T,
        (⟪rieszGrad (fun u ↦ L u (v t)) (q t), δq t⟫_ℝ +
          ⟪rieszGrad (L (q t)) (v t), δv t⟫_ℝ +
          ⟪δp t, deriv q t - v t⟫_ℝ +
          ⟪p t, deriv δq t - δv t⟫_ℝ) :=
  rfl

/-- Livens Euler–Lagrange equations: `\dot{q} = v`, `\dot{p} = D₁ L(q, v)`, and
`p = D₂ L(q, v)` along a time set `s`. -/
def IsLivensSolution (L : E → E → ℝ) (q v p : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt q (v t) t ∧
    HasDerivAt p (rieszGrad (fun u ↦ L u (v t)) (q t)) t ∧
    p t = rieszGrad (L (q t)) (v t)

omit [CompleteSpace E] in
/-- Integration-by-parts identity on `[0, T]` for `⟪p, δq⟫`. -/
lemma integral_inner_deriv_add_deriv_inner {p pDot δq δqDot : ℝ → E} {T : ℝ}
    (hp : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt p (pDot t) t)
    (hδq : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt δq (δqDot t) t)
    (hint : IntervalIntegrable (fun t ↦ ⟪pDot t, δq t⟫_ℝ + ⟪p t, δqDot t⟫_ℝ)
      MeasureTheory.volume 0 T) :
    ∫ t in (0 : ℝ)..T, (⟪pDot t, δq t⟫_ℝ + ⟪p t, δqDot t⟫_ℝ) =
      ⟪p T, δq T⟫_ℝ - ⟪p 0, δq 0⟫_ℝ := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun τ ↦ ⟪p τ, δq τ⟫_ℝ) (⟪pDot t, δq t⟫_ℝ + ⟪p t, δqDot t⟫_ℝ) t := by
    intro t ht
    refine ((hp t ht).inner ℝ (hδq t ht)).congr_deriv ?_
    exact add_comm _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

/-- Along any solution `(q, v, p)` of the Livens Euler–Lagrange equations `\label{HP_EL}` on
`[0, T]`, the first variation `livensFirstVariation L q v p δq δv δp T` vanishes for all
admissible variations `(δq, δv, δp)` with `δq 0 = 0` and `δq T = 0`. -/
theorem livensFirstVariation_eq_zero_of_isLivensSolution {L : E → E → ℝ}
    {q v p δq δv δp : ℝ → E} {T : ℝ}
    (hsol : IsLivensSolution L q v p (Set.uIcc (0 : ℝ) T))
    (hδq0 : δq 0 = 0) (hδqT : δq T = 0)
    (hδq_diff : ∀ t ∈ Set.uIcc (0 : ℝ) T, DifferentiableAt ℝ δq t)
    (hint : IntervalIntegrable
      (fun t ↦ ⟪rieszGrad (fun u ↦ L u (v t)) (q t), δq t⟫_ℝ + ⟪p t, deriv δq t⟫_ℝ)
      MeasureTheory.volume 0 T) :
    livensFirstVariation L q v p δq δv δp T = 0 := by
  rw [livensFirstVariation_def]
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      (⟪rieszGrad (fun u ↦ L u (v t)) (q t), δq t⟫_ℝ +
        ⟪rieszGrad (L (q t)) (v t), δv t⟫_ℝ +
        ⟪δp t, deriv q t - v t⟫_ℝ +
        ⟪p t, deriv δq t - δv t⟫_ℝ) =
      (⟪rieszGrad (fun u ↦ L u (v t)) (q t), δq t⟫_ℝ + ⟪p t, deriv δq t⟫_ℝ) := by
    intro t ht
    obtain ⟨hq, _, hp3⟩ := hsol t ht
    rw [hq.deriv, sub_self, inner_zero_right, add_zero, ← hp3, inner_sub_right]
    ring
  rw [intervalIntegral.integral_congr hcongr,
    integral_inner_deriv_add_deriv_inner (fun t ht ↦ (hsol t ht).2.1)
      (fun t ht ↦ (hδq_diff t ht).hasDerivAt) hint,
    hδqT, hδq0]
  simp

/-- Conversely, if the reduced first-variation integrand
`⟪D₁ L(q, v) - \dot{p}, δq⟫ + ⟪D₂ L(q, v) - p, δv⟫ + ⟪δp, \dot{q} - v⟫` vanishes for all
variations `(δq, δv, δp)` with `δq 0 = 0` and `δq T = 0`, then `\label{HP_EL}` holds on
`(0, T)`. -/
theorem isLivensSolution_of_firstVariation_eq_zero {L : E → E → ℝ}
    {q v p pDot : ℝ → E} {T : ℝ}
    (hq_diff : ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ q t)
    (hp_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt p (pDot t) t)
    (hstat : ∀ (δq δv δp : ℝ → E), δq 0 = 0 → δq T = 0 → ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ⟪rieszGrad (fun u ↦ L u (v t)) (q t) - pDot t, δq t⟫_ℝ +
        ⟪rieszGrad (L (q t)) (v t) - p t, δv t⟫_ℝ +
        ⟪δp t, deriv q t - v t⟫_ℝ = 0) :
    IsLivensSolution L q v p (Set.Ioo (0 : ℝ) T) := by
  intro t ht
  have h1 : deriv q t - v t = 0 := by
    have h0 := hstat (fun _ ↦ 0) (fun _ ↦ 0) (fun τ ↦ deriv q τ - v τ) rfl rfl t ht
    simp only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at h0
    exact h0
  have h3 : rieszGrad (L (q t)) (v t) - p t = 0 := by
    have h0 := hstat (fun _ ↦ 0) (fun τ ↦ rieszGrad (L (q τ)) (v τ) - p τ) (fun _ ↦ 0)
      rfl rfl t ht
    simp only [inner_zero_right, inner_zero_left, zero_add, add_zero,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    exact h0
  have h2 : rieszGrad (fun u ↦ L u (v t)) (q t) - pDot t = 0 := by
    let w : ℝ → E := fun τ ↦ (τ * (T - τ)) • (rieszGrad (fun u ↦ L u (v τ)) (q τ) - pDot τ)
    have hw0 : w 0 = 0 := by simp [w]
    have hwT : w T = 0 := by simp [w]
    have h0 := hstat w (fun _ ↦ 0) (fun _ ↦ 0) hw0 hwT t ht
    simp only [w, inner_zero_right, inner_zero_left, add_zero, inner_smul_right,
      real_inner_self_eq_norm_sq] at h0
    have hpos : 0 < t * (T - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have hsq : ‖rieszGrad (fun u ↦ L u (v t)) (q t) - pDot t‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero.mp h1]
    exact (hq_diff t ht).hasDerivAt
  · rw [sub_eq_zero.mp h2]
    exact hp_deriv t ht
  · exact (sub_eq_zero.mp h3).symm

end LivensActionAndEulerLagrange

section GeneralizedEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Generalized energy function `E(q, v, p) = ⟪p, v⟫ - L(q, v)`. -/
noncomputable def generalizedEnergy (L : E → E → ℝ) (q v p : E) : ℝ :=
  ⟪p, v⟫_ℝ - L q v

omit [CompleteSpace E] in
lemma generalizedEnergy_def (L : E → E → ℝ) (q v p : E) :
    generalizedEnergy L q v p = ⟪p, v⟫_ℝ - L q v :=
  rfl

omit [CompleteSpace E] in
/-- Alternative form of the Livens action in terms of the generalized energy function: `S(q, v,
p) = ∫ t in 0..T, (⟪p t, deriv q t⟫ - E(q t, v t, p t))`. -/
theorem livensAction_eq_generalizedEnergy (L : E → E → ℝ) (q v p : ℝ → E) (T : ℝ) :
    livensAction L q v p T =
      ∫ t in (0 : ℝ)..T, (⟪p t, deriv q t⟫_ℝ - generalizedEnergy L (q t) (v t) (p t)) := by
  rw [livensAction_def]
  congr 1 with t
  rw [generalizedEnergy_def, inner_sub_right]
  ring

/-- Alternative Euler–Lagrange equations for Livens principle in terms of the generalized energy
function `E(q, v, p)`: `\dot{q} = D₃ E`, `\dot{p} = -D₁ E`, `0 = D₂ E`. -/
def IsLivensAlternativeSolution (E_fn : E → E → E → ℝ) (q v p : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt q (rieszGrad (fun w ↦ E_fn (q t) (v t) w) (p t)) t ∧
    HasDerivAt p (-rieszGrad (fun u ↦ E_fn u (v t) (p t)) (q t)) t ∧
    (0 : E) = rieszGrad (fun w ↦ E_fn (q t) w (p t)) (v t)

/-- Equivalence of `\label{HP_EL}` and `\label{HP_EL_new}` (`main.tex:196-210`). -/
theorem isLivensSolution_iff_alternative (L : E → E → ℝ)
    (hLv : ∀ q v, DifferentiableAt ℝ (L q) v)
    (q v p : ℝ → E) (s : Set ℝ) :
    IsLivensSolution L q v p s ↔
      IsLivensAlternativeSolution (generalizedEnergy L) q v p s := by
  refine forall₂_congr fun t _ ↦ ?_
  have hE3 : rieszGrad (fun w ↦ generalizedEnergy L (q t) (v t) w) (p t) = v t := by
    have hfn : (fun w ↦ generalizedEnergy L (q t) (v t) w) =
        fun w ↦ ⟪w, v t⟫_ℝ + (-L (q t) (v t)) :=
      funext fun w ↦ by rw [generalizedEnergy_def, sub_eq_add_neg]
    have hconst : ∀ z, fderiv ℝ (fun w ↦ ⟪w, v t⟫_ℝ + (-L (q t) (v t))) z =
        fderiv ℝ (fun w ↦ ⟪w, v t⟫_ℝ) z := fun _ ↦ fderiv_add_const _
    rw [hfn]
    change (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun w ↦ ⟪w, v t⟫_ℝ + (-L (q t) (v t))) (p t)) = v t
    rw [hconst (p t)]
    exact gradient_inner_right (v t) (p t)
  have hE1 : -rieszGrad (fun u ↦ generalizedEnergy L u (v t) (p t)) (q t) =
      rieszGrad (fun u ↦ L u (v t)) (q t) := by
    have hfn : (fun u ↦ generalizedEnergy L u (v t) (p t)) =
        fun u ↦ -L u (v t) + ⟪p t, v t⟫_ℝ :=
      funext fun u ↦ by rw [generalizedEnergy_def]; ring
    have hconst : ∀ z, fderiv ℝ (fun u ↦ -L u (v t) + ⟪p t, v t⟫_ℝ) z =
        fderiv ℝ (fun u ↦ -L u (v t)) z := fun _ ↦ fderiv_add_const _
    have hgrad : rieszGrad (fun u ↦ generalizedEnergy L u (v t) (p t)) (q t) =
        -rieszGrad (fun u ↦ L u (v t)) (q t) := by
      rw [hfn]
      change (InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ (fun u ↦ -L u (v t) + ⟪p t, v t⟫_ℝ) (q t)) =
        -gradient (fun u ↦ L u (v t)) (q t)
      rw [hconst (q t)]
      exact rieszGrad_neg' (fun u ↦ L u (v t)) (q t)
    rw [hgrad, neg_neg]
  have hE2 : rieszGrad (fun w ↦ generalizedEnergy L (q t) w (p t)) (v t) =
      p t - rieszGrad (L (q t)) (v t) := by
    have hfn : (fun w ↦ generalizedEnergy L (q t) w (p t)) =
        fun w ↦ ⟪p t, w⟫_ℝ - L (q t) w :=
      funext fun w ↦ generalizedEnergy_def L (q t) w (p t)
    have hlin : DifferentiableAt ℝ (fun w ↦ ⟪p t, w⟫_ℝ) (v t) :=
      ((InnerProductSpace.toDual ℝ E (p t)).hasFDerivAt).differentiableAt
    rw [hfn, rieszGrad_sub' hlin (hLv (q t) (v t)), rieszGrad_inner_left']
  rw [hE3, hE1, hE2]
  simp only [eq_comm, sub_eq_zero]

/-- **Conservation of generalized energy (continuous case, Proposition `main.tex:212-223`)**:
along any trajectory `(q, v, p)` satisfying `\label{HP_EL}` with `HasDerivAt v vDot t` and joint
Fréchet derivative `dL : E × E →L[ℝ] ℝ` of `L` at `(q t, v t)`, the time derivative of
`generalizedEnergy L (q t) (v t) (p t)` vanishes identically. -/
theorem hasDerivAt_generalizedEnergy_of_isLivensSolution {L : E → E → ℝ}
    {q v p : ℝ → E} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hsol : IsLivensSolution L q v p s)
    {vDot : E} (hv : HasDerivAt v vDot t)
    {dL : E × E →L[ℝ] ℝ} (hL : HasFDerivAt (Function.uncurry L) dL (q t, v t)) :
    HasDerivAt (fun τ ↦ generalizedEnergy L (q τ) (v τ) (p τ)) 0 t := by
  obtain ⟨hq, hp, hp3⟩ := hsol t ht
  have hL1 : HasFDerivAt (fun u ↦ L u (v t)) (dL.comp (ContinuousLinearMap.inl ℝ E E)) (q t) :=
    HasFDerivAt.comp (q t) (f := fun u ↦ (u, v t)) (g := Function.uncurry L) hL
      (HasFDerivAt.prodMk (hasFDerivAt_id (q t)) (hasFDerivAt_const (v t) (q t)))
  have hL2 : HasFDerivAt (L (q t)) (dL.comp (ContinuousLinearMap.inr ℝ E E)) (v t) :=
    HasFDerivAt.comp (v t) (f := fun w ↦ (q t, w)) (g := Function.uncurry L) hL
      (HasFDerivAt.prodMk (hasFDerivAt_const (q t) (v t)) (hasFDerivAt_id (v t)))
  have hLcomp : HasDerivAt (fun τ ↦ L (q τ) (v τ)) (dL (v t, vDot)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := fun τ ↦ (q τ, v τ)) hL (hq.prodMk hv)
  have hinner : HasDerivAt (fun τ ↦ ⟪p τ, v τ⟫_ℝ)
      (⟪rieszGrad (fun u ↦ L u (v t)) (q t), v t⟫_ℝ + ⟪p t, vDot⟫_ℝ) t := by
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
  rw [hd1, hd2, hdL_split]
  ring

/-- Along any solution `(q, v, p)` of `\label{HP_EL}` on a convex time interval `s`, the
generalized energy `generalizedEnergy L (q t) (v t) (p t)` is constant in time. -/
theorem generalizedEnergy_eq_of_isLivensSolution {L : E → E → ℝ}
    {q v p : ℝ → E} {s : Set ℝ} (hs : Convex ℝ s)
    (hsol : IsLivensSolution L q v p s)
    (hv : ∀ t ∈ s, DifferentiableAt ℝ v t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (Function.uncurry L) (q t, v t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    generalizedEnergy L (q t₁) (v t₁) (p t₁) = generalizedEnergy L (q t₀) (v t₀) (p t₀) := by
  have hsub : Set.uIcc t₀ t₁ ⊆ s := by
    rw [← segment_eq_uIcc]
    exact hs.segment_subset ht₀ ht₁
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_generalizedEnergy_of_isLivensSolution (hsub ht) hsol
      (hv t (hsub ht)).hasDerivAt (hL t (hsub ht)).hasFDerivAt)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h0
  exact sub_eq_zero.mp h0.symm

end GeneralizedEnergy

section EquivalenceWithLagrangianAndHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Equivalence with Lagrangian dynamics (Remark `main.tex:225-230`)**: along any solution
`(q, v, p)` of `\label{HP_EL}` on an open set `s`, substituting `p = D₂ L(q, v)` and
`v = \dot{q}` yields the Euler–Lagrange equations of the second kind
`(d/dt)(D₂ L(q, \dot{q})) - D₁ L(q, \dot{q}) = 0`. -/
theorem eulerLagrangeSecondKind_of_isLivensSolution {L : E → E → ℝ}
    {q v p : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hsol : IsLivensSolution L q v p s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ rieszGrad (L (q τ)) (deriv q τ))
      (rieszGrad (fun u ↦ L u (deriv q t)) (q t)) t ∧
    deriv (fun τ ↦ rieszGrad (L (q τ)) (deriv q τ)) t -
      rieszGrad (fun u ↦ L u (deriv q t)) (q t) = 0 := by
  have hev : (fun τ ↦ rieszGrad (L (q τ)) (deriv q τ)) =ᶠ[nhds t] p := by
    filter_upwards [hs.mem_nhds ht] with τ hτ
    obtain ⟨hqτ, _, hp3τ⟩ := hsol τ hτ
    rw [hqτ.deriv, ← hp3τ]
  obtain ⟨hqt, hpt, _⟩ := hsol t ht
  have hvt : v t = deriv q t := hqt.deriv.symm
  rw [hvt] at hpt
  have hd : HasDerivAt (fun τ ↦ rieszGrad (L (q τ)) (deriv q τ))
      (rieszGrad (fun u ↦ L u (deriv q t)) (q t)) t :=
    hpt.congr_of_eventuallyEq hev
  exact ⟨hd, sub_eq_zero.mpr hd.deriv⟩

omit [CompleteSpace E] in
/-- **Generalized energy coincides with total energy along the fiber relation `p = M(q) v`**
(`main.tex:232-234`, valid even when `M(q)` is singular). -/
theorem generalizedEnergy_eq_totalEnergy_of_fiber (M : E → E →L[ℝ] E) (V : E → ℝ)
    {q v p : E} (hp : p = M q v) :
    generalizedEnergy (mechanicalLagrangian M V) q v p = totalEnergy M V q v := by
  rw [generalizedEnergy_def, mechanicalLagrangian_def, totalEnergy_def, kineticEnergy_def,
    hp, real_inner_comm (M q v) v]
  ring

omit [CompleteSpace E] in
/-- **Generalized energy coincides with the Hamiltonian when `M(q)` is invertible**
(`main.tex:232-234`): `E(q, M(q)⁻¹ p, p) = H(q, p)`. -/
theorem generalizedEnergy_eq_mechanicalHamiltonian (M MInv : E → E →L[ℝ] E) (V : E → ℝ)
    (hInv : ∀ q p, M q (MInv q p) = p) (q p : E) :
    generalizedEnergy (mechanicalLagrangian M V) q (MInv q p) p =
      mechanicalHamiltonian MInv V q p := by
  rw [generalizedEnergy_def, mechanicalLagrangian_def, kineticEnergy_def,
    mechanicalHamiltonian_def, hInv q p, real_inner_comm (MInv q p) p]
  ring

/-- **Equivalence with canonical Hamiltonian dynamics (Remark `main.tex:232-234`)**: when the
mechanical mass operator `M : E → E →L[ℝ] E` is differentiable, self-adjoint, and invertible at
every configuration, solutions `(q, v, p)` of Livens principle `\label{HP_EL}` are in exact
equivalence with `v(t) = M(q(t))⁻¹ p(t)` and the mechanical Hamiltonian equations
`\label{canonical_Ham_EL_2}`. -/
theorem isLivensSolution_mechanical_iff_hamiltonian (M : E → E →L[ℝ] E) (V : E → ℝ)
    (hM_diff : Differentiable ℝ M)
    (hM_symm : ∀ q, IsSelfAdjoint (M q))
    (hM_inv : ∀ q, (M q).IsInvertible)
    (hV_diff : ∀ q, DifferentiableAt ℝ V q)
    (q v p : ℝ → E) (s : Set ℝ) :
    IsLivensSolution (mechanicalLagrangian M V) q v p s ↔
      (∀ t ∈ s, v t = (M (q t)).inverse (p t)) ∧
      IsMechanicalHamiltonianSolution (fun u ↦ (M u).inverse) V q p s := by
  constructor
  · intro hsol
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨_, _, hp3⟩ := hsol t ht
      change p t = fiberDerivative (mechanicalLagrangian M V) (q t) (v t) at hp3
      rw [fiberDerivative_mechanicalLagrangian M V hM_symm] at hp3
      obtain ⟨e, he⟩ := hM_inv (q t)
      have hinv_eq : (M (q t)).inverse = (e.symm : E →L[ℝ] E) := by
        rw [← he]
        simp
      rw [hp3, hinv_eq, ← he]
      exact (e.symm_apply_apply (v t)).symm
    · obtain ⟨hqt, hpt, hp3⟩ := hsol t ht
      change p t = fiberDerivative (mechanicalLagrangian M V) (q t) (v t) at hp3
      rw [fiberDerivative_mechanicalLagrangian M V hM_symm] at hp3
      have hvt : v t = (M (q t)).inverse (p t) := by
        obtain ⟨e, he⟩ := hM_inv (q t)
        have hinv_eq : (M (q t)).inverse = (e.symm : E →L[ℝ] E) := by
          rw [← he]
          simp
        rw [hp3, hinv_eq, ← he]
        exact (e.symm_apply_apply (v t)).symm
      refine ⟨hvt ▸ hqt, ?_⟩
      have hgradL :
          rieszGrad (fun u ↦ mechanicalLagrangian M V u (v t)) (q t) =
            rieszGrad (fun u ↦ kineticEnergy M u (v t)) (q t) - rieszGrad V (q t) := by
        have hfn : (fun u ↦ mechanicalLagrangian M V u (v t)) =
            fun u ↦ kineticEnergy M u (v t) - V u :=
          funext fun u ↦ mechanicalLagrangian_def M V u (v t)
        have hkin_diff : DifferentiableAt ℝ (fun u ↦ kineticEnergy M u (v t)) (q t) := by
          have hMv : DifferentiableAt ℝ (fun u ↦ M u (v t)) (q t) :=
            (ContinuousLinearMap.apply ℝ E (v t)).differentiableAt.comp (q t)
              (hM_diff (q t))
          exact ((hasFDerivAt_const (v t) (q t)).inner ℝ
            hMv.hasFDerivAt).differentiableAt.const_mul (1 / 2 : ℝ)
        rw [hfn]
        exact rieszGrad_sub' hkin_diff (hV_diff (q t))
      have hgrad_eq :
          rieszGrad (fun u ↦ kineticEnergy M u (v t)) (q t) =
            -rieszGrad (fun u ↦ (1 / 2 : ℝ) * ⟪p t, (M u).inverse (p t)⟫_ℝ) (q t) := by
        apply (InnerProductSpace.toDual ℝ E).injective
        ext δq
        simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left]
        rw [hvt,
          inner_rieszGrad_inv_kinetic_fst_eq_neg (hM_diff (q t)).hasFDerivAt (hM_inv (q t))
            (hM_symm (q t)) (p t) δq,
          neg_neg]
      rw [hgradL, hgrad_eq] at hpt
      exact hpt
  · rintro ⟨hv_eq, hham⟩ t ht
    obtain ⟨hqt, hpt⟩ := hham t ht
    have hvt := hv_eq t ht
    refine ⟨hvt.symm ▸ hqt, ?_, ?_⟩
    · have hgradL :
          rieszGrad (fun u ↦ mechanicalLagrangian M V u (v t)) (q t) =
            rieszGrad (fun u ↦ kineticEnergy M u (v t)) (q t) - rieszGrad V (q t) := by
        have hfn : (fun u ↦ mechanicalLagrangian M V u (v t)) =
            fun u ↦ kineticEnergy M u (v t) - V u :=
          funext fun u ↦ mechanicalLagrangian_def M V u (v t)
        have hkin_diff : DifferentiableAt ℝ (fun u ↦ kineticEnergy M u (v t)) (q t) := by
          have hMv : DifferentiableAt ℝ (fun u ↦ M u (v t)) (q t) :=
            (ContinuousLinearMap.apply ℝ E (v t)).differentiableAt.comp (q t)
              (hM_diff (q t))
          exact ((hasFDerivAt_const (v t) (q t)).inner ℝ
            hMv.hasFDerivAt).differentiableAt.const_mul (1 / 2 : ℝ)
        rw [hfn]
        exact rieszGrad_sub' hkin_diff (hV_diff (q t))
      have hgrad_eq :
          -rieszGrad (fun u ↦ (1 / 2 : ℝ) * ⟪p t, (M u).inverse (p t)⟫_ℝ) (q t) =
            rieszGrad (fun u ↦ kineticEnergy M u (v t)) (q t) := by
        apply (InnerProductSpace.toDual ℝ E).injective
        ext δq
        simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left]
        rw [inner_rieszGrad_inv_kinetic_fst_eq_neg (hM_diff (q t)).hasFDerivAt (hM_inv (q t))
            (hM_symm (q t)) (p t) δq,
          neg_neg, ← hvt]
      rw [hgradL, ← hgrad_eq]
      exact hpt
    · change p t = fiberDerivative (mechanicalLagrangian M V) (q t) (v t)
      rw [fiberDerivative_mechanicalLagrangian M V hM_symm, hvt]
      obtain ⟨e, he⟩ := hM_inv (q t)
      have hinv_eq : (M (q t)).inverse = (e.symm : E →L[ℝ] E) := by
        rw [← he]
        simp
      rw [hinv_eq, ← he]
      exact (e.apply_symm_apply (p t)).symm

end EquivalenceWithLagrangianAndHamiltonian

end Papers.arxiv_2312_02825
