module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González, Margot Salas-Brown, "Two
   classes of operators related to the perturbation classes problem", arXiv:2302.04506,
   https://arxiv.org/abs/2302.04506v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.StrictlyCosingular
public import TauCeti.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Normed.Algebra.Unitization
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Operator.ClosedRange

/-!
# Perturbation Classes, Pair/Copair Operators, and Φ-Singular / Φ-Cosingular Classes

Formalizes Section 2 (Preliminaries, perturbation classes `pPhiPos`, `pPhiNeg`, `pPhi`, and
Proposition 2.2 `prod-PF+`) together with the core definitions and dual identifications for
Sections 3 and 4 of Manuel González and Margot Salas-Brown, *"Two classes of operators related to
the perturbation classes problem"* (`arXiv:2302.04506v1`).

## Main declarations

* Perturbation classes: `perturbationClass`, `phiPosSet`, `phiNegSet`, `phiSet`, `pPhiPos`,
  `pPhiNeg`, `pPhi`, additive closure lemmas, invertible decomposition `exists_isUnit_add_isUnit`,
  and `proposition_2_2` (left/right endomorphism absorption in $P\Phi_+$ and $P\Phi_-$).
* Pair and copair operators: `pairOp` $(S, K) \colon X \to \ell^1(Y \times Y)$ and `copairOp`
  $[S, K] \colon \ell^\infty(X \times X) \to Y$, operator norm bounds, and dual continuous linear
  equivalences `dualWithLpInftyEquivWithLpOneDual` and `dualWithLpOneEquivWithLpInftyDual`.
* Operator classes: `phiSingular` ($\Phi\mathcal{S}(X, Y)$) and `phiCosingular`
  ($\Phi\mathcal{C}(X, Y)$) with `_def` and `@[simp, grind =] mem_*_iff` APIs.
-/

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_04506

@[expose] public noncomputable section

section PerturbationClasses

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- General perturbation class $P\mathcal{S}(X, Y)$ of a subset $\mathcal{S} \subseteq
\mathcal{L}(X, Y)$: all operators $K$ such that $T + K \in \mathcal{S}$ whenever $T \in
\mathcal{S}$. -/
def perturbationClass (S : Set (X →L[𝕜] Y)) : Set (X →L[𝕜] Y) :=
  {K : X →L[𝕜] Y | ∀ T ∈ S, T + K ∈ S}

/-- Definitional unfolding of `perturbationClass`. -/
theorem perturbationClass_def (S : Set (X →L[𝕜] Y)) :
    perturbationClass S = {K : X →L[𝕜] Y | ∀ T ∈ S, T + K ∈ S} :=
  rfl

/-- Membership characterization for `perturbationClass`. -/
@[simp, grind =]
theorem mem_perturbationClass_iff (S : Set (X →L[𝕜] Y)) (K : X →L[𝕜] Y) :
    K ∈ perturbationClass S ↔ ∀ T ∈ S, T + K ∈ S :=
  Iff.rfl

variable (𝕜 X Y)

/-- The set $\Phi_+(X, Y)$ of upper semi-Fredholm operators from `X` to `Y`. -/
def phiPosSet : Set (X →L[𝕜] Y) :=
  {T : X →L[𝕜] Y | T.IsUpperSemiFredholm}

/-- Definitional unfolding of `phiPosSet`. -/
theorem phiPosSet_def :
    phiPosSet 𝕜 X Y = {T : X →L[𝕜] Y | T.IsUpperSemiFredholm} :=
  rfl

/-- Membership characterization for `phiPosSet`. -/
@[simp, grind =]
theorem mem_phiPosSet_iff (T : X →L[𝕜] Y) :
    T ∈ phiPosSet 𝕜 X Y ↔ T.IsUpperSemiFredholm :=
  Iff.rfl

/-- The set $\Phi_-(X, Y)$ of lower semi-Fredholm operators from `X` to `Y` (operators with closed
finite-codimension range, modeled by `ContinuousLinearMap.HasClosedFiniteCoker`). -/
def phiNegSet : Set (X →L[𝕜] Y) :=
  {T : X →L[𝕜] Y | T.HasClosedFiniteCoker}

/-- Definitional unfolding of `phiNegSet`. -/
theorem phiNegSet_def :
    phiNegSet 𝕜 X Y = {T : X →L[𝕜] Y | T.HasClosedFiniteCoker} :=
  rfl

/-- Membership characterization for `phiNegSet`. -/
@[simp, grind =]
theorem mem_phiNegSet_iff (T : X →L[𝕜] Y) :
    T ∈ phiNegSet 𝕜 X Y ↔ T.HasClosedFiniteCoker :=
  Iff.rfl

/-- The set $\Phi(X, Y)$ of Fredholm operators from `X` to `Y`. -/
def phiSet : Set (X →L[𝕜] Y) :=
  {T : X →L[𝕜] Y | T.IsFredholm}

/-- Definitional unfolding of `phiSet`. -/
theorem phiSet_def :
    phiSet 𝕜 X Y = {T : X →L[𝕜] Y | T.IsFredholm} :=
  rfl

/-- Membership characterization for `phiSet`. -/
@[simp, grind =]
theorem mem_phiSet_iff (T : X →L[𝕜] Y) :
    T ∈ phiSet 𝕜 X Y ↔ T.IsFredholm :=
  Iff.rfl

/-- The perturbation class $P\Phi_+(X, Y)$ of upper semi-Fredholm operators. -/
def pPhiPos : Set (X →L[𝕜] Y) :=
  perturbationClass (phiPosSet 𝕜 X Y)

/-- Definitional unfolding of `pPhiPos`. -/
theorem pPhiPos_def :
    pPhiPos 𝕜 X Y = {K : X →L[𝕜] Y | ∀ T : X →L[𝕜] Y, T.IsUpperSemiFredholm →
      (T + K).IsUpperSemiFredholm} :=
  rfl

/-- Membership characterization for `pPhiPos`. -/
@[simp, grind =]
theorem mem_pPhiPos_iff (K : X →L[𝕜] Y) :
    K ∈ pPhiPos 𝕜 X Y ↔ ∀ T : X →L[𝕜] Y, T.IsUpperSemiFredholm →
      (T + K).IsUpperSemiFredholm :=
  Iff.rfl

/-- Compatibility between `pPhiPos` and `perturbationClass (phiPosSet 𝕜 X Y)`. -/
theorem pPhiPos_eq_perturbationClass :
    pPhiPos 𝕜 X Y = perturbationClass (phiPosSet 𝕜 X Y) :=
  rfl

/-- The perturbation class $P\Phi_-(X, Y)$ of lower semi-Fredholm operators. -/
def pPhiNeg : Set (X →L[𝕜] Y) :=
  perturbationClass (phiNegSet 𝕜 X Y)

/-- Definitional unfolding of `pPhiNeg`. -/
theorem pPhiNeg_def :
    pPhiNeg 𝕜 X Y = {K : X →L[𝕜] Y | ∀ T : X →L[𝕜] Y, T.HasClosedFiniteCoker →
      (T + K).HasClosedFiniteCoker} :=
  rfl

/-- Membership characterization for `pPhiNeg`. -/
@[simp, grind =]
theorem mem_pPhiNeg_iff (K : X →L[𝕜] Y) :
    K ∈ pPhiNeg 𝕜 X Y ↔ ∀ T : X →L[𝕜] Y, T.HasClosedFiniteCoker →
      (T + K).HasClosedFiniteCoker :=
  Iff.rfl

/-- Compatibility between `pPhiNeg` and `perturbationClass (phiNegSet 𝕜 X Y)`. -/
theorem pPhiNeg_eq_perturbationClass :
    pPhiNeg 𝕜 X Y = perturbationClass (phiNegSet 𝕜 X Y) :=
  rfl

/-- The perturbation class $P\Phi(X, Y)$ of Fredholm operators. -/
def pPhi : Set (X →L[𝕜] Y) :=
  perturbationClass (phiSet 𝕜 X Y)

/-- Definitional unfolding of `pPhi`. -/
theorem pPhi_def :
    pPhi 𝕜 X Y = {K : X →L[𝕜] Y | ∀ T : X →L[𝕜] Y, T.IsFredholm → (T + K).IsFredholm} :=
  rfl

/-- Membership characterization for `pPhi`. -/
@[simp, grind =]
theorem mem_pPhi_iff (K : X →L[𝕜] Y) :
    K ∈ pPhi 𝕜 X Y ↔ ∀ T : X →L[𝕜] Y, T.IsFredholm → (T + K).IsFredholm :=
  Iff.rfl

variable {𝕜 X Y}

/-- `pPhiPos 𝕜 X Y` is closed under addition. -/
theorem mem_pPhiPos_add {K₁ K₂ : X →L[𝕜] Y}
    (h₁ : K₁ ∈ pPhiPos 𝕜 X Y) (h₂ : K₂ ∈ pPhiPos 𝕜 X Y) :
    K₁ + K₂ ∈ pPhiPos 𝕜 X Y := by
  intro T hT
  rw [← add_assoc]
  exact h₂ (T + K₁) (h₁ T hT)

/-- `pPhiNeg 𝕜 X Y` is closed under addition. -/
theorem mem_pPhiNeg_add {K₁ K₂ : X →L[𝕜] Y}
    (h₁ : K₁ ∈ pPhiNeg 𝕜 X Y) (h₂ : K₂ ∈ pPhiNeg 𝕜 X Y) :
    K₁ + K₂ ∈ pPhiNeg 𝕜 X Y := by
  intro T hT
  rw [← add_assoc]
  exact h₂ (T + K₁) (h₁ T hT)

/-- Bijective bounded operators between Banach spaces are upper semi-Fredholm. -/
theorem isUpperSemiFredholm_of_bijective [CompleteSpace X] [CompleteSpace Y]
    {U : X →L[𝕜] Y} (hU : Function.Bijective U) :
    U.IsUpperSemiFredholm := by
  have hclosed : IsClosed (U.range : Set Y) := by
    rw [LinearMap.range_eq_top.mpr hU.2]
    exact isClosed_univ
  have hker : FiniteDimensional 𝕜 U.ker := by
    rw [LinearMap.ker_eq_bot.mpr hU.1]
    infer_instance
  exact ContinuousLinearMap.IsUpperSemiFredholm.of_isClosed_range_of_finite_ker U hclosed hker

/-- Surjective bounded operators between Banach spaces have closed finite-codimension range. -/
theorem hasClosedFiniteCoker_of_surjective [CompleteSpace X] [CompleteSpace Y]
    {U : X →L[𝕜] Y} (hU : Function.Surjective U) :
    U.HasClosedFiniteCoker := by
  apply ContinuousLinearMap.HasClosedFiniteCoker.of_cofg_range
  rw [LinearMap.range_eq_top.mpr hU]
  exact Submodule.CoFG.top

private lemma unit_comp_inv {Z : Type*} [AddCommGroup Z] [Module 𝕜 Z]
    [TopologicalSpace Z] (u : (Z →L[𝕜] Z)ˣ) :
    ((u : Z →L[𝕜] Z).comp ((u⁻¹ : (Z →L[𝕜] Z)ˣ) : Z →L[𝕜] Z)) = 1 :=
  u.val_inv

private lemma inv_comp_unit {Z : Type*} [AddCommGroup Z] [Module 𝕜 Z]
    [TopologicalSpace Z] (u : (Z →L[𝕜] Z)ˣ) :
    (((u⁻¹ : (Z →L[𝕜] Z)ˣ) : Z →L[𝕜] Z).comp (u : Z →L[𝕜] Z)) = 1 :=
  u.inv_val

private lemma unit_bijective {Z : Type*} [AddCommGroup Z] [Module 𝕜 Z]
    [TopologicalSpace Z] (u : (Z →L[𝕜] Z)ˣ) :
    Function.Bijective (u : Z →L[𝕜] Z) :=
  ⟨fun x y hxy ↦ by
    have h := congrArg ((u⁻¹ : (Z →L[𝕜] Z)ˣ) : Z →L[𝕜] Z) hxy
    have h1 : ((u⁻¹ : (Z →L[𝕜] Z)ˣ) : Z →L[𝕜] Z) ((u : Z →L[𝕜] Z) x) = x :=
      DFunLike.congr_fun (inv_comp_unit u) x
    have h2 : ((u⁻¹ : (Z →L[𝕜] Z)ˣ) : Z →L[𝕜] Z) ((u : Z →L[𝕜] Z) y) = y :=
      DFunLike.congr_fun (inv_comp_unit u) y
    exact h1.symm.trans (h.trans h2),
   fun y ↦ ⟨((u⁻¹ : (Z →L[𝕜] Z)ˣ) : Z →L[𝕜] Z) y,
    DFunLike.congr_fun (unit_comp_inv u) y⟩⟩

/-- Every bounded endomorphism on a Banach space over `ℝ` or `ℂ` is a sum of two invertible
endomorphisms. -/
theorem exists_isUnit_add_isUnit {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [CompleteSpace Z] (S : Z →L[𝕜] Z) :
    ∃ S₁ S₂ : Z →L[𝕜] Z, IsUnit S₁ ∧ IsUnit S₂ ∧ S = S₁ + S₂ := by
  let r : ℝ := 2 * (‖S‖ + 1)
  have hr_pos : 0 < r := by positivity
  have hr_ne : (r : 𝕜) ≠ 0 := by exact_mod_cast hr_pos.ne'
  let u₁ : (Z →L[𝕜] Z)ˣ :=
    { val := (r : 𝕜) • (1 : Z →L[𝕜] Z)
      inv := (r⁻¹ : 𝕜) • (1 : Z →L[𝕜] Z)
      val_inv := by
        ext z
        simp only [mul_apply_eq_comp, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
          smul_smul]
        rw [mul_inv_cancel₀ hr_ne, one_smul]
      inv_val := by
        ext z
        simp only [mul_apply_eq_comp, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
          smul_smul]
        rw [inv_mul_cancel₀ hr_ne, one_smul] }
  let B : Z →L[𝕜] Z := (r⁻¹ : 𝕜) • S
  have hB_norm : ‖B‖ < 1 := by
    have hr_norm : ‖(r⁻¹ : 𝕜)‖ = r⁻¹ := by
      have hr_cast : (r⁻¹ : 𝕜) = ((r⁻¹ : ℝ) : 𝕜) := by push_cast; rfl
      rw [hr_cast, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    rw [norm_smul, hr_norm]
    have hlt : ‖S‖ < r := by linarith [norm_nonneg S]
    calc r⁻¹ * ‖S‖ = ‖S‖ / r := by ring
      _ < 1 := (div_lt_one hr_pos).mpr hlt
  obtain ⟨uB, huB⟩ := isUnit_one_sub_of_norm_lt_one hB_norm
  have hS₂_eq : S - u₁.1 = -(u₁.1 * uB.1) := by
    rw [huB]
    ext z
    simp only [u₁, B, sub_apply, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
      neg_apply, mul_apply_eq_comp, smul_sub, smul_smul]
    rw [mul_inv_cancel₀ hr_ne, one_smul]
    abel
  refine ⟨u₁.1, S - u₁.1, u₁.isUnit, hS₂_eq ▸ (u₁.isUnit.mul uB.isUnit).neg, ?_⟩
  abel

/-- Left multiplication by an invertible endomorphism preserves `pPhiPos 𝕜 X Y`. -/
theorem mem_pPhiPos_comp_of_isUnit_left [CompleteSpace X] [CompleteSpace Y]
    {K : X →L[𝕜] Y} (hK : K ∈ pPhiPos 𝕜 X Y) {S : Y →L[𝕜] Y} (hS : IsUnit S) :
    S.comp K ∈ pPhiPos 𝕜 X Y := by
  obtain ⟨u, rfl⟩ := hS
  intro U hU
  have hu_bij := unit_bijective u
  have huinv_bij := unit_bijective u⁻¹
  have h1 : (((u⁻¹ : (Y →L[𝕜] Y)ˣ) : Y →L[𝕜] Y).comp U).IsUpperSemiFredholm :=
    (isUpperSemiFredholm_of_bijective huinv_bij).comp hU
  have h2 : (((u⁻¹ : (Y →L[𝕜] Y)ˣ) : Y →L[𝕜] Y).comp U + K).IsUpperSemiFredholm := hK _ h1
  have heq : U + (u : Y →L[𝕜] Y).comp K =
      (u : Y →L[𝕜] Y).comp (((u⁻¹ : (Y →L[𝕜] Y)ˣ) : Y →L[𝕜] Y).comp U + K) := by
    ext x
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
    have hcomp : (u : Y →L[𝕜] Y) (((u⁻¹ : (Y →L[𝕜] Y)ˣ) : Y →L[𝕜] Y) (U x)) = U x :=
      DFunLike.congr_fun (unit_comp_inv u) (U x)
    rw [hcomp]
  rw [heq]
  exact (isUpperSemiFredholm_of_bijective hu_bij).comp h2

/-- Right multiplication by an invertible endomorphism preserves `pPhiPos 𝕜 X Y`. -/
theorem mem_pPhiPos_comp_of_isUnit_right [CompleteSpace X] [CompleteSpace Y]
    {K : X →L[𝕜] Y} (hK : K ∈ pPhiPos 𝕜 X Y) {T : X →L[𝕜] X} (hT : IsUnit T) :
    K.comp T ∈ pPhiPos 𝕜 X Y := by
  obtain ⟨u, rfl⟩ := hT
  intro U hU
  have hu_bij := unit_bijective u
  have huinv_bij := unit_bijective u⁻¹
  have h1 : (U.comp ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)).IsUpperSemiFredholm :=
    hU.comp (isUpperSemiFredholm_of_bijective huinv_bij)
  have h2 : (U.comp ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) + K).IsUpperSemiFredholm := hK _ h1
  have heq : U + K.comp (u : X →L[𝕜] X) =
      (U.comp ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) + K).comp (u : X →L[𝕜] X) := by
    ext x
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    have hcomp : ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) ((u : X →L[𝕜] X) x) = x :=
      DFunLike.congr_fun (inv_comp_unit u) x
    rw [hcomp]
  rw [heq]
  exact h2.comp (isUpperSemiFredholm_of_bijective hu_bij)

/-- Left multiplication by an invertible endomorphism preserves `pPhiNeg 𝕜 X Y`. -/
theorem mem_pPhiNeg_comp_of_isUnit_left [CompleteSpace X] [CompleteSpace Y]
    {L : X →L[𝕜] Y} (hL : L ∈ pPhiNeg 𝕜 X Y) {S : Y →L[𝕜] Y} (hS : IsUnit S) :
    S.comp L ∈ pPhiNeg 𝕜 X Y := by
  obtain ⟨u, rfl⟩ := hS
  intro U hU
  have hu_bij := unit_bijective u
  have huinv_bij := unit_bijective u⁻¹
  have h1 : (((u⁻¹ : (Y →L[𝕜] Y)ˣ) : Y →L[𝕜] Y).comp U).HasClosedFiniteCoker :=
    (hasClosedFiniteCoker_of_surjective huinv_bij.2).comp hU
  have h2 : (((u⁻¹ : (Y →L[𝕜] Y)ˣ) : Y →L[𝕜] Y).comp U + L).HasClosedFiniteCoker := hL _ h1
  have heq : U + (u : Y →L[𝕜] Y).comp L =
      (u : Y →L[𝕜] Y).comp (((u⁻¹ : (Y →L[𝕜] Y)ˣ) : Y →L[𝕜] Y).comp U + L) := by
    ext x
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
    have hcomp : (u : Y →L[𝕜] Y) (((u⁻¹ : (Y →L[𝕜] Y)ˣ) : Y →L[𝕜] Y) (U x)) = U x :=
      DFunLike.congr_fun (unit_comp_inv u) (U x)
    rw [hcomp]
  rw [heq]
  exact (hasClosedFiniteCoker_of_surjective hu_bij.2).comp h2

/-- Right multiplication by an invertible endomorphism preserves `pPhiNeg 𝕜 X Y`. -/
theorem mem_pPhiNeg_comp_of_isUnit_right [CompleteSpace X] [CompleteSpace Y]
    {L : X →L[𝕜] Y} (hL : L ∈ pPhiNeg 𝕜 X Y) {T : X →L[𝕜] X} (hT : IsUnit T) :
    L.comp T ∈ pPhiNeg 𝕜 X Y := by
  obtain ⟨u, rfl⟩ := hT
  intro U hU
  have hu_bij := unit_bijective u
  have huinv_bij := unit_bijective u⁻¹
  have h1 : (U.comp ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)).HasClosedFiniteCoker :=
    hU.comp (hasClosedFiniteCoker_of_surjective huinv_bij.2)
  have h2 : (U.comp ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) + L).HasClosedFiniteCoker := hL _ h1
  have heq : U + L.comp (u : X →L[𝕜] X) =
      (U.comp ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) + L).comp (u : X →L[𝕜] X) := by
    ext x
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    have hcomp : ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) ((u : X →L[𝕜] X) x) = x :=
      DFunLike.congr_fun (inv_comp_unit u) x
    rw [hcomp]
  rw [heq]
  exact h2.comp (hasClosedFiniteCoker_of_surjective hu_bij.2)

/-- **Proposition 2.2 (`prod-PF+`)**: If $K \in P\Phi_+(X, Y)$, $L \in P\Phi_-(X, Y)$,
$S \in \mathcal{L}(Y)$, and $T \in \mathcal{L}(X)$, then $SK, KT \in P\Phi_+(X, Y)$ and
$SL, LT \in P\Phi_-(X, Y)$. -/
theorem proposition_2_2 [CompleteSpace X] [CompleteSpace Y]
    {K L : X →L[𝕜] Y} (hK : K ∈ pPhiPos 𝕜 X Y) (hL : L ∈ pPhiNeg 𝕜 X Y)
    (S : Y →L[𝕜] Y) (T : X →L[𝕜] X) :
    S.comp K ∈ pPhiPos 𝕜 X Y ∧ K.comp T ∈ pPhiPos 𝕜 X Y ∧
      S.comp L ∈ pPhiNeg 𝕜 X Y ∧ L.comp T ∈ pPhiNeg 𝕜 X Y := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := exists_isUnit_add_isUnit S
  obtain ⟨T₁, T₂, hT₁, hT₂, rfl⟩ := exists_isUnit_add_isUnit T
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.add_comp]
    exact mem_pPhiPos_add (mem_pPhiPos_comp_of_isUnit_left hK hS₁)
      (mem_pPhiPos_comp_of_isUnit_left hK hS₂)
  · rw [ContinuousLinearMap.comp_add]
    exact mem_pPhiPos_add (mem_pPhiPos_comp_of_isUnit_right hK hT₁)
      (mem_pPhiPos_comp_of_isUnit_right hK hT₂)
  · rw [ContinuousLinearMap.add_comp]
    exact mem_pPhiNeg_add (mem_pPhiNeg_comp_of_isUnit_left hL hS₁)
      (mem_pPhiNeg_comp_of_isUnit_left hL hS₂)
  · rw [ContinuousLinearMap.comp_add]
    exact mem_pPhiNeg_add (mem_pPhiNeg_comp_of_isUnit_right hL hT₁)
      (mem_pPhiNeg_comp_of_isUnit_right hL hT₂)

end PerturbationClasses

section WithLpHelpers

/-- Coordinate extensionality for `WithLp p (A × B)`. -/
theorem withLp_prod_ext {p : ℝ≥0∞} {A B : Type*} {x y : WithLp p (A × B)}
    (hfst : x.fst = y.fst) (hsnd : x.snd = y.snd) : x = y :=
  (WithLp.equiv p (A × B)).injective (Prod.ext hfst hsnd)

/-- Left coordinate injection `A →L[𝕜] WithLp p (A × B)`. -/
def inlLpL (p : ℝ≥0∞) (𝕜 A B : Type*) [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] :
    A →L[𝕜] WithLp p (A × B) :=
  (WithLp.prodContinuousLinearEquiv p 𝕜 A B).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl 𝕜 A B)

/-- Right coordinate injection `B →L[𝕜] WithLp p (A × B)`. -/
def inrLpL (p : ℝ≥0∞) (𝕜 A B : Type*) [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] :
    B →L[𝕜] WithLp p (A × B) :=
  (WithLp.prodContinuousLinearEquiv p 𝕜 A B).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr 𝕜 A B)

/-- Left coordinate projection `WithLp p (A × B) →L[𝕜] A`. -/
def fstLpL (p : ℝ≥0∞) (𝕜 A B : Type*) [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] :
    WithLp p (A × B) →L[𝕜] A :=
  (ContinuousLinearMap.fst 𝕜 A B).comp
    (WithLp.prodContinuousLinearEquiv p 𝕜 A B).toContinuousLinearMap

/-- Right coordinate projection `WithLp p (A × B) →L[𝕜] B`. -/
def sndLpL (p : ℝ≥0∞) (𝕜 A B : Type*) [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] :
    WithLp p (A × B) →L[𝕜] B :=
  (ContinuousLinearMap.snd 𝕜 A B).comp
    (WithLp.prodContinuousLinearEquiv p 𝕜 A B).toContinuousLinearMap

/-- Evaluation of `inlLpL` at a point. -/
@[simp]
theorem inlLpL_apply (p : ℝ≥0∞) (𝕜 A B : Type*) [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] (a : A) :
    inlLpL p 𝕜 A B a = WithLp.toLp p (a, (0 : B)) :=
  rfl

/-- Evaluation of `inrLpL` at a point. -/
@[simp]
theorem inrLpL_apply (p : ℝ≥0∞) (𝕜 A B : Type*) [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] (b : B) :
    inrLpL p 𝕜 A B b = WithLp.toLp p ((0 : A), b) :=
  rfl

/-- Evaluation of `fstLpL` at a point. -/
@[simp]
theorem fstLpL_apply (p : ℝ≥0∞) (𝕜 A B : Type*) [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] (x : WithLp p (A × B)) :
    fstLpL p 𝕜 A B x = x.fst :=
  rfl

/-- Evaluation of `sndLpL` at a point. -/
@[simp]
theorem sndLpL_apply (p : ℝ≥0∞) (𝕜 A B : Type*) [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] (x : WithLp p (A × B)) :
    sndLpL p 𝕜 A B x = x.snd :=
  rfl

end WithLpHelpers

section PairAndCopair

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The pair operator $(S, K) \colon X \to (Y \times Y, \|\cdot\|_1)$ defined by
$(S, K)x = (Sx, Kx)$. -/
def pairOp (S K : X →L[𝕜] Y) : X →L[𝕜] WithLp 1 (Y × Y) :=
  (WithLp.prodContinuousLinearEquiv 1 𝕜 Y Y).symm.toContinuousLinearMap.comp (S.prod K)

/-- First coordinate of `pairOp S K x`. -/
@[simp, grind =]
theorem pairOp_apply_fst (S K : X →L[𝕜] Y) (x : X) :
    (pairOp S K x).fst = S x :=
  rfl

/-- Second coordinate of `pairOp S K x`. -/
@[simp, grind =]
theorem pairOp_apply_snd (S K : X →L[𝕜] Y) (x : X) :
    (pairOp S K x).snd = K x :=
  rfl

/-- Norm formula $\|(S, K)x\|_1 = \|Sx\| + \|Kx\|$. -/
@[simp, grind =]
theorem norm_pairOp_apply (S K : X →L[𝕜] Y) (x : X) :
    ‖pairOp S K x‖ = ‖S x‖ + ‖K x‖ := by
  rw [WithLp.prod_norm_eq_add (by norm_num)]
  simp

/-- Difference of two pair operators with the same first component. -/
theorem pairOp_sub_pairOp (S K₁ K₂ : X →L[𝕜] Y) :
    pairOp S K₁ - pairOp S K₂ = pairOp 0 (K₁ - K₂) := by
  ext x
  exact withLp_prod_ext (by simp) (by simp)

/-- Operator norm bound $\|(0, K)\| \le \|K\|$. -/
theorem norm_pairOp_zero_right_le (K : X →L[𝕜] Y) :
    ‖pairOp (0 : X →L[𝕜] Y) K‖ ≤ ‖K‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun x ↦ by
    simpa using K.le_opNorm x

/-- Operator norm perturbation bound $\|(S, K_1) - (S, K_2)\| \le \|K_1 - K_2\|$. -/
theorem norm_pairOp_sub_pairOp_le (S K₁ K₂ : X →L[𝕜] Y) :
    ‖pairOp S K₁ - pairOp S K₂‖ ≤ ‖K₁ - K₂‖ := by
  rw [pairOp_sub_pairOp]
  exact norm_pairOp_zero_right_le (K₁ - K₂)

/-- Compatibility of `pairOp` with diagonal postcomposition $L \times L$. -/
theorem withLpProdMap_comp_pairOp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (L : Y →L[𝕜] Z) (S K : X →L[𝕜] Y) :
    (L.withLpProdMap 1 L).comp (pairOp S K) = pairOp (L.comp S) (L.comp K) := by
  ext x
  exact withLp_prod_ext (by simp [ContinuousLinearMap.withLpProdMap_apply])
    (by simp [ContinuousLinearMap.withLpProdMap_apply])

/-- If $T \in \Phi_+(X, Y)$, then $(T, K) \in \Phi_+(X, \ell^1(Y \times Y))$ for any bounded
operator $K \colon X \to Y$. -/
theorem pairOp_isUpperSemiFredholm_of_left [CompleteSpace X] [CompleteSpace Y]
    {T K : X →L[𝕜] Y} (hT : T.IsUpperSemiFredholm) :
    (pairOp T K).IsUpperSemiFredholm := by
  have : CompleteSpace (WithLp 1 (Y × Y)) := inferInstance
  have : FiniteDimensional 𝕜 T.ker := hT.finite_ker
  have hker_sub : (pairOp T K).ker ≤ T.ker := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    simpa using congrArg WithLp.fst hx
  have hker : FiniteDimensional 𝕜 (pairOp T K).ker := Submodule.finiteDimensional_of_le hker_sub
  obtain ⟨W, hW⟩ := hT.closedComplemented_ker.exists_isTopCompl
  obtain ⟨c, hc, hbound⟩ := T.exists_norm_le_mul_norm_of_mem hT.isClosed_range hW
  have hW_closed : IsClosed (W : Set X) := hW.isClosed'
  have : CompleteSpace W := hW_closed.completeSpace_coe
  let A : W →L[𝕜] WithLp 1 (Y × Y) := (pairOp T K).comp W.subtypeL
  have hanti : AntilipschitzWith (Real.toNNReal c) A :=
    AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (x₁ : X) - (x₂ : X) ∈ W := W.sub_mem x₁.2 x₂.2
      have h1 : ‖x₁ - x₂‖ ≤ c * ‖T ((x₁ : X) - (x₂ : X))‖ := hbound ((x₁ : X) - (x₂ : X)) hsub
      have h2 : ‖T ((x₁ : X) - (x₂ : X))‖ ≤ ‖A x₁ - A x₂‖ := by
        rw [← map_sub]
        have hcoe : ((x₁ - x₂ : W) : X) = (x₁ : X) - (x₂ : X) := rfl
        simp only [A, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
          norm_pairOp_apply, hcoe]
        linarith [norm_nonneg (K ((x₁ : X) - (x₂ : X)))]
      simpa [Real.coe_toNNReal c hc.le] using h1.trans (mul_le_mul_of_nonneg_left h2 hc.le)
  have hAW_closed : IsClosed ((Submodule.map (pairOp T K : X →ₗ[𝕜] WithLp 1 (Y × Y)) W) :
      Set (WithLp 1 (Y × Y))) := by
    convert hanti.isClosed_range A.uniformContinuous using 1
    ext z
    simp [A]
  have hrange_eq : (pairOp T K).range =
      Submodule.map (pairOp T K : X →ₗ[𝕜] WithLp 1 (Y × Y)) W ⊔
        Submodule.map (pairOp T K : X →ₗ[𝕜] WithLp 1 (Y × Y)) T.ker := by
    rw [sup_comm, ← Submodule.map_sup, hW.isCompl.sup_eq_top, Submodule.map_top]
  have hclosed : IsClosed ((pairOp T K).range : Set (WithLp 1 (Y × Y))) := by
    rw [hrange_eq]
    exact Submodule.isClosed_sup_finiteDimensional _ _ hAW_closed
  exact ContinuousLinearMap.IsUpperSemiFredholm.of_isClosed_range_of_finite_ker
    (pairOp T K) hclosed hker

/-- The copair operator $[S, K] \colon (X \times X, \|\cdot\|_\infty) \to Y$ defined by
$[S, K](x_1, x_2) = Sx_1 + Kx_2$. -/
def copairOp (S K : X →L[𝕜] Y) : WithLp ∞ (X × X) →L[𝕜] Y :=
  S.comp (fstLpL ∞ 𝕜 X X) + K.comp (sndLpL ∞ 𝕜 X X)

/-- Evaluation of `copairOp S K`. -/
@[simp, grind =]
theorem copairOp_apply (S K : X →L[𝕜] Y) (p : WithLp ∞ (X × X)) :
    copairOp S K p = S p.fst + K p.snd :=
  rfl

/-- Range of `[S, K]` equals $\mathrm{ran}\, S + \mathrm{ran}\, K$. -/
theorem range_copairOp (S K : X →L[𝕜] Y) :
    (copairOp S K).range = S.range ⊔ K.range := by
  ext y
  rw [Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact ⟨S p.fst, ⟨p.fst, rfl⟩, K p.snd, ⟨p.snd, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
    exact ⟨WithLp.toLp ∞ (x₁, x₂), rfl⟩

/-- Difference of two copair operators with the same first component. -/
theorem copairOp_sub_copairOp (S K₁ K₂ : X →L[𝕜] Y) :
    copairOp S K₁ - copairOp S K₂ = copairOp 0 (K₁ - K₂) := by
  ext p
  simp

/-- Operator norm bound $\|[0, K]\| \le \|K\|$. -/
theorem norm_copairOp_zero_right_le (K : X →L[𝕜] Y) :
    ‖copairOp (0 : X →L[𝕜] Y) K‖ ≤ ‖K‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun p ↦ by
    have hsnd : ‖p.snd‖ ≤ ‖p‖ := by
      rw [WithLp.prod_norm_eq_sup]
      exact le_max_right _ _
    simpa using (K.le_opNorm p.snd).trans (mul_le_mul_of_nonneg_left hsnd (norm_nonneg K))

/-- Operator norm perturbation bound $\|[S, K_1] - [S, K_2]\| \le \|K_1 - K_2\|$. -/
theorem norm_copairOp_sub_copairOp_le (S K₁ K₂ : X →L[𝕜] Y) :
    ‖copairOp S K₁ - copairOp S K₂‖ ≤ ‖K₁ - K₂‖ := by
  rw [copairOp_sub_copairOp]
  exact norm_copairOp_zero_right_le (K₁ - K₂)

/-- Compatibility of `copairOp` with diagonal precomposition $Q \times Q$. -/
theorem copairOp_comp_withLpProdMap {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (S K : X →L[𝕜] Y) (Q : Z →L[𝕜] X) :
    (copairOp S K).comp (Q.withLpProdMap ∞ Q) = copairOp (S.comp Q) (K.comp Q) := by
  ext p
  simp [ContinuousLinearMap.withLpProdMap_apply]

/-- If $T \in \Phi_-(X, Y)$ between Banach spaces, then
$[T, K] \in \Phi_-(\ell^\infty(X \times X), Y)$ for any bounded operator $K \colon X \to Y$. -/
theorem copairOp_hasClosedFiniteCoker_of_left [CompleteSpace X] [CompleteSpace Y]
    {T K : X →L[𝕜] Y} (hT : T.HasClosedFiniteCoker) :
    (copairOp T K).HasClosedFiniteCoker := by
  have : CompleteSpace (WithLp ∞ (X × X)) := inferInstance
  apply ContinuousLinearMap.HasClosedFiniteCoker.of_cofg_range
  rw [range_copairOp]
  have : FiniteDimensional 𝕜 (Y ⧸ T.range) := hT.finite_coker
  exact FiniteDimensional.of_surjective
    (Submodule.factor (le_sup_left : T.range ≤ T.range ⊔ K.range))
    (Submodule.factor_surjective (le_sup_left : T.range ≤ T.range ⊔ K.range))

end PairAndCopair

section DualIdentifications

/-- Continuous linear equivalence $(Z \times Z)^* \simeq_L Z^* \times Z^*$. -/
def dualProdEquivDualCrossDual (𝕜 Z : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    StrongDual 𝕜 (Z × Z) ≃L[𝕜] StrongDual 𝕜 Z × StrongDual 𝕜 Z where
  toLinearMap :=
    { toFun := fun Φ ↦
        (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.inl 𝕜 Z Z) Φ,
         ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.inr 𝕜 Z Z) Φ)
      map_add' := fun Φ₁ Φ₂ ↦ rfl
      map_smul' := fun c Φ ↦ rfl }
  invFun := fun q ↦ q.1.comp (ContinuousLinearMap.fst 𝕜 Z Z) +
    q.2.comp (ContinuousLinearMap.snd 𝕜 Z Z)
  left_inv := fun Φ ↦ by
    have h0 : ((0 : Z), (0 : Z)) = (0 : Z × Z) := rfl
    ext x <;> simp [h0]
  right_inv := fun ⟨g₁, g₂⟩ ↦ by ext z <;> simp
  continuous_toFun :=
    (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.inl 𝕜 Z Z)).continuous.prodMk
      (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.inr 𝕜 Z Z)).continuous
  continuous_invFun :=
    ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.fst 𝕜 Z Z)).continuous.comp
        continuous_fst).add
      ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.snd 𝕜 Z Z)).continuous.comp
        continuous_snd)

/-- Precomposition continuous linear equivalence induced by a domain equivalence. -/
def precompEquivOfEquiv (𝕜 E F : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) :
    StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E where
  toLinearMap := (ContinuousLinearMap.precomp 𝕜 (e : E →L[𝕜] F)).toLinearMap
  invFun := ContinuousLinearMap.precomp 𝕜 (e.symm : F →L[𝕜] E)
  left_inv := fun Φ ↦ by ext x; simp
  right_inv := fun Ψ ↦ by ext y; simp
  continuous_toFun := (ContinuousLinearMap.precomp 𝕜 (e : E →L[𝕜] F)).continuous
  continuous_invFun := (ContinuousLinearMap.precomp 𝕜 (e.symm : F →L[𝕜] E)).continuous

/-- Dual identification
$(X \times X, \|\cdot\|_\infty)^* \simeq_L (X^* \times X^*, \|\cdot\|_1)$. -/
def dualWithLpInftyEquivWithLpOneDual (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    StrongDual 𝕜 (WithLp ∞ (X × X)) ≃L[𝕜] WithLp 1 (StrongDual 𝕜 X × StrongDual 𝕜 X) :=
  ((precompEquivOfEquiv 𝕜 (X × X) (WithLp ∞ (X × X))
      (WithLp.prodContinuousLinearEquiv ∞ 𝕜 X X).symm).trans
    (dualProdEquivDualCrossDual 𝕜 X)).trans
    (WithLp.prodContinuousLinearEquiv 1 𝕜 (StrongDual 𝕜 X) (StrongDual 𝕜 X)).symm

/-- Conjugate identity $[S, K]^* \equiv (S^*, K^*)$ under `dualWithLpInftyEquivWithLpOneDual`. -/
theorem dualWithLpInftyEquivWithLpOneDual_comp_precomp_copairOp
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (S K : X →L[𝕜] Y) :
    (dualWithLpInftyEquivWithLpOneDual 𝕜 X : StrongDual 𝕜 (WithLp ∞ (X × X)) →L[𝕜]
        WithLp 1 (StrongDual 𝕜 X × StrongDual 𝕜 X)).comp
      (ContinuousLinearMap.precomp 𝕜 (copairOp S K)) =
        pairOp (ContinuousLinearMap.precomp 𝕜 S) (ContinuousLinearMap.precomp 𝕜 K) := by
  ext g
  exact withLp_prod_ext
    (by ext x; simp [dualWithLpInftyEquivWithLpOneDual, precompEquivOfEquiv,
      dualProdEquivDualCrossDual])
    (by ext x; simp [dualWithLpInftyEquivWithLpOneDual, precompEquivOfEquiv,
      dualProdEquivDualCrossDual])

/-- Dual identification
$(Y \times Y, \|\cdot\|_1)^* \simeq_L (Y^* \times Y^*, \|\cdot\|_\infty)$. -/
def dualWithLpOneEquivWithLpInftyDual (𝕜 Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    StrongDual 𝕜 (WithLp 1 (Y × Y)) ≃L[𝕜] WithLp ∞ (StrongDual 𝕜 Y × StrongDual 𝕜 Y) :=
  ((precompEquivOfEquiv 𝕜 (Y × Y) (WithLp 1 (Y × Y))
      (WithLp.prodContinuousLinearEquiv 1 𝕜 Y Y).symm).trans
    (dualProdEquivDualCrossDual 𝕜 Y)).trans
    (WithLp.prodContinuousLinearEquiv ∞ 𝕜 (StrongDual 𝕜 Y) (StrongDual 𝕜 Y)).symm

/-- Conjugate identity $(S, K)^* \equiv [S^*, K^*]$ under `dualWithLpOneEquivWithLpInftyDual`. -/
theorem precomp_pairOp_comp_dualWithLpOneEquivWithLpInftyDual_symm
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (S K : X →L[𝕜] Y) :
    (ContinuousLinearMap.precomp 𝕜 (pairOp S K)).comp
      ((dualWithLpOneEquivWithLpInftyDual 𝕜 Y).symm :
        WithLp ∞ (StrongDual 𝕜 Y × StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (WithLp 1 (Y × Y))) =
        copairOp (ContinuousLinearMap.precomp 𝕜 S) (ContinuousLinearMap.precomp 𝕜 K) := by
  ext q x
  rfl

end DualIdentifications

section PhiClasses

variable (𝕜 X Y : Type*) [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The class $\Phi\mathcal{S}(X, Y)$ of $\Phi$-singular operators: bounded operators
$K \colon X \to Y$ such that $(S, K) \in \Phi_+$ implies $S \in \Phi_+$ for every
$S \in \mathcal{L}(X, Y)$. -/
def phiSingular : Set (X →L[𝕜] Y) :=
  {K : X →L[𝕜] Y | ∀ S : X →L[𝕜] Y, (pairOp S K).IsUpperSemiFredholm → S.IsUpperSemiFredholm}

/-- Definitional unfolding of `phiSingular`. -/
theorem phiSingular_def :
    phiSingular 𝕜 X Y =
      {K : X →L[𝕜] Y | ∀ S : X →L[𝕜] Y, (pairOp S K).IsUpperSemiFredholm → S.IsUpperSemiFredholm} :=
  rfl

/-- Membership characterization for `phiSingular`. -/
@[simp, grind =]
theorem mem_phiSingular_iff (K : X →L[𝕜] Y) :
    K ∈ phiSingular 𝕜 X Y ↔
      ∀ S : X →L[𝕜] Y, (pairOp S K).IsUpperSemiFredholm → S.IsUpperSemiFredholm :=
  Iff.rfl

/-- The class $\Phi\mathcal{C}(X, Y)$ of $\Phi$-cosingular operators: bounded operators
$K \colon X \to Y$ such that $[S, K] \in \Phi_-$ implies $S \in \Phi_-$ for every
$S \in \mathcal{L}(X, Y)$. -/
def phiCosingular : Set (X →L[𝕜] Y) :=
  {K : X →L[𝕜] Y | ∀ S : X →L[𝕜] Y, (copairOp S K).HasClosedFiniteCoker → S.HasClosedFiniteCoker}

/-- Definitional unfolding of `phiCosingular`. -/
theorem phiCosingular_def :
    phiCosingular 𝕜 X Y =
      {K : X →L[𝕜] Y | ∀ S : X →L[𝕜] Y,
        (copairOp S K).HasClosedFiniteCoker → S.HasClosedFiniteCoker} :=
  rfl

/-- Membership characterization for `phiCosingular`. -/
@[simp, grind =]
theorem mem_phiCosingular_iff (K : X →L[𝕜] Y) :
    K ∈ phiCosingular 𝕜 X Y ↔
      ∀ S : X →L[𝕜] Y, (copairOp S K).HasClosedFiniteCoker → S.HasClosedFiniteCoker :=
  Iff.rfl

end PhiClasses

end

end Papers.arxiv_2302_04506
