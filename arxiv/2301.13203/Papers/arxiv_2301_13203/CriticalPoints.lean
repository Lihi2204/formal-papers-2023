module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13203.MomentMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Critical Points of the Squared Norm of the Moment Map

Formalization of the first variation formula, Theorem 3.6, and Remark 3.7 from Section 3 of
Zhiqi Chen, Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v1`), proved in Lean with standard axioms.

## Main declarations

- `pos_of_algSpace_ne_zero`, `pos_of_projectivization`:
  nonemptiness of $\mathbb{P}V_n$ implies $0 < n$.
- `rawMomentNormSq`, `rawMomentNormSq_def`, `rawMomentNormSq_eq_momentNormSq`,
  `rawMomentNormSq_smul`, `momentOpHerm_ne_zero`, `momentNormSq_pos`:
  homogeneous lift $\|M_\mu\|^2 / \|\mu\|^4$ of $F_n = \|m\|^2$ and strict positivity.
- `IsCriticalPoint`, `IsCriticalPointOnOrbit`, `isCriticalPoint_mk_iff`,
  `isCriticalPointOnOrbit_mk_iff`, `isCriticalPoint_smul_of_mem_unitarySubgroup`:
  critical points of $F_n$ on $\mathbb{P}V_n$ and along $\mathrm{GL}(n)$-orbits.
- `critScalar`, `critScalar_neg`, `hasDerivAt_norm_sq_momentOpHerm_add`,
  `hasDerivAt_expGL_smul`, `hasDerivAt_rawMomentNormSq_add`,
  `hasDerivAt_rawMomentNormSq_expGL`:
  first variation formula for $F_n$.
- `criticalPoint_decomposition_eq`, `isCriticalPoint_tfae`,
  `isCriticalPoint_iff_isCriticalPointOnOrbit`, `isCriticalPoint_mk_iff_exists_derivation`,
  `isCriticalPoint_mk_iff_sub_mem_derivation`:
  Theorem 3.6.
- `trace_momentMap_mk`, `norm_sq_momentMap_sub_trace_id`, `four_div_le_momentNormSq`:
  Remark 3.7 and the lower bound $F_n([\mu]) \ge 4/n$.

## Source correspondence

- `main.tex` (`\label{section3}`, lines 328--353):
  - `\label{MID}` (Theorem 3.6): `isCriticalPoint_tfae`, `criticalPoint_decomposition_eq`.
  - `\label{measures}` (Remark 3.7): `trace_momentMap_mk`, `norm_sq_momentMap_sub_trace_id`,
    `four_div_le_momentNormSq`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

section CriticalPointsSection

variable {n : ℕ}

/-! ### 1. Ambient Positivity, Smooth Objective, and Critical Point Predicates -/

/-- A nonzero algebra structure in `AlgSpace n` forces `0 < n`. -/
theorem pos_of_algSpace_ne_zero {μ : AlgSpace n} (hμ : μ ≠ 0) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  exact hμ <| AlgSpace.ext fun x y ↦ by
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0, AlgSpace.map_zero_left, AlgSpace.zero_apply]

/-- Existence of a projective class in `ℙ ℂ (AlgSpace n)` forces `0 < n`. -/
theorem pos_of_projectivization (p : ℙ ℂ (AlgSpace n)) : 0 < n := by
  induction p using Projectivization.ind with
  | _ μ hμ => exact pos_of_algSpace_ne_zero hμ

/-- Homogeneous lift $\mu \mapsto \|\mathrm{M}_\mu\|^2 / \|\mu\|^4$ of the squared-norm
functional $F_n = \|m\|^2$ from $\mathbb{P}V_n$ to $V_n$. -/
def rawMomentNormSq (μ : AlgSpace n) : ℝ :=
  ‖momentOpHerm μ‖ ^ 2 / ‖μ‖ ^ 4

theorem rawMomentNormSq_def (μ : AlgSpace n) :
    rawMomentNormSq μ = ‖momentOpHerm μ‖ ^ 2 / ‖μ‖ ^ 4 :=
  (rfl)

@[simp, grind =]
theorem rawMomentNormSq_zero : rawMomentNormSq (0 : AlgSpace n) = 0 := by
  rw [rawMomentNormSq_def, norm_zero, zero_pow (by decide : 4 ≠ 0), div_zero]

/-- On nonzero $\mu \in V_n$, `rawMomentNormSq μ` agrees with `momentNormSq n [μ]`. -/
theorem rawMomentNormSq_eq_momentNormSq {μ : AlgSpace n} (hμ : μ ≠ 0) :
    rawMomentNormSq μ = momentNormSq n (Projectivization.mk ℂ μ hμ) := by
  rw [rawMomentNormSq_def, momentNormSq_def, momentMap_mk hμ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), mul_pow, inv_pow, ← pow_mul,
    show 2 * 2 = 4 by norm_num, inv_mul_eq_div]

/-- Scale invariance of `rawMomentNormSq` under $\mathbb{C}^\times$. -/
theorem rawMomentNormSq_smul {c : ℂ} (hc : c ≠ 0) (μ : AlgSpace n) :
    rawMomentNormSq (c • μ) = rawMomentNormSq μ := by
  have hherm : momentOpHerm (c • μ) = (‖c‖ ^ 2 : ℝ) • momentOpHerm μ :=
    HermitianEnd.ext <| by rw [momentOpHerm_val, momentOp_smul, HermitianEnd.smul_val,
      momentOpHerm_val]
  have hc4 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [rawMomentNormSq_def, rawMomentNormSq_def, hherm, norm_smul, norm_smul,
    Real.norm_of_nonneg (sq_nonneg ‖c‖), mul_pow, mul_pow, ← pow_mul,
    show 2 * 2 = 4 by norm_num]
  field_simp [hc4]

/-- Unitary invariance of `rawMomentNormSq`. -/
theorem rawMomentNormSq_gl_smul_of_mem_unitarySubgroup
    {k : LinearMap.GeneralLinearGroup ℂ (Cn n)} (hk : k ∈ UnitarySubgroup n) (μ : AlgSpace n) :
    rawMomentNormSq (k • μ) = rawMomentNormSq μ := by
  by_cases hμ : μ = 0
  · subst hμ; rw [smul_zero]
  · have hkμ : k • μ ≠ 0 := (smul_ne_zero_iff_ne k).mpr hμ
    rw [rawMomentNormSq_eq_momentNormSq hμ, rawMomentNormSq_eq_momentNormSq hkμ]
    let kU : UnitarySubgroup n := ⟨k, hk⟩
    have hsmul : kU.1 • Projectivization.mk ℂ μ hμ = Projectivization.mk ℂ (k • μ) hkμ := rfl
    rw [← hsmul, momentNormSq_smul_of_mem_unitarySubgroup kU]

/-- For every $\mu \neq 0$, $\mathrm{M}_\mu \neq 0$ since
$\mathrm{tr}(\mathrm{M}_\mu) = -2\|\mu\|^2 \neq 0$. -/
theorem momentOpHerm_ne_zero {μ : AlgSpace n} (hμ : μ ≠ 0) : momentOpHerm μ ≠ 0 := by
  intro h0
  have htr : LinearMap.trace ℂ (Cn n) (momentOp μ) = 0 := by
    rw [← momentOpHerm_val, h0, HermitianEnd.zero_val, map_zero]
  rw [trace_momentOp μ] at htr
  have hre := congrArg Complex.re htr
  rw [Complex.ofReal_re, Complex.zero_re] at hre
  exact hμ (norm_eq_zero.mp (by nlinarith))

/-- Strict positivity of `rawMomentNormSq μ` for $\mu \neq 0$. -/
theorem rawMomentNormSq_pos {μ : AlgSpace n} (hμ : μ ≠ 0) : 0 < rawMomentNormSq μ := by
  rw [rawMomentNormSq_def]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (momentOpHerm_ne_zero hμ)))
    (pow_pos (norm_pos_iff.mpr hμ) 4)

/-- Strict positivity of $F_n([\mu]) = \|m([\mu])\|^2$ on $\mathbb{P}V_n$. -/
theorem momentNormSq_pos (p : ℙ ℂ (AlgSpace n)) : 0 < momentNormSq n p := by
  induction p using Projectivization.ind with
  | _ μ hμ => rw [← rawMomentNormSq_eq_momentNormSq hμ]; exact rawMomentNormSq_pos hμ

/-- Critical-point predicate for $F_n : \mathbb{P}V_n \to \mathbb{R}$: all directional
derivatives of `rawMomentNormSq` vanish at every representative $\mu$ of $p$. -/
def IsCriticalPoint (p : ℙ ℂ (AlgSpace n)) : Prop :=
  ∀ (μ : AlgSpace n) (hμ : μ ≠ 0), Projectivization.mk ℂ μ hμ = p →
    ∀ ν : AlgSpace n, deriv (fun t : ℝ ↦ rawMomentNormSq (μ + t • ν)) 0 = 0

theorem isCriticalPoint_def (p : ℙ ℂ (AlgSpace n)) :
    IsCriticalPoint p ↔
      ∀ (μ : AlgSpace n) (hμ : μ ≠ 0), Projectivization.mk ℂ μ hμ = p →
        ∀ ν : AlgSpace n, deriv (fun t : ℝ ↦ rawMomentNormSq (μ + t • ν)) 0 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isCriticalPoint_mk_iff {μ : AlgSpace n} (hμ : μ ≠ 0) :
    IsCriticalPoint (Projectivization.mk ℂ μ hμ) ↔
      ∀ ν : AlgSpace n, deriv (fun t : ℝ ↦ rawMomentNormSq (μ + t • ν)) 0 = 0 := by
  refine ⟨fun hp ν ↦ hp μ hμ rfl ν, fun h μ' hμ' hmk ν' ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ μ' μ hμ' hμ).mp hmk
  have hc0 : c ≠ 0 := by rintro rfl; exact hμ' (by rw [← hc, zero_smul])
  have hfun : (fun t : ℝ ↦ rawMomentNormSq (μ' + t • ν')) =
      fun t : ℝ ↦ rawMomentNormSq (μ + t • (c⁻¹ • ν')) := funext fun t ↦ by
    have heq : μ' + t • ν' = c • (μ + t • (c⁻¹ • ν')) := by
      rw [smul_add, hc, smul_comm c t (c⁻¹ • ν'), smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [heq, rawMomentNormSq_smul hc0]
  rw [hfun]; exact h (c⁻¹ • ν')

/-- Critical-point predicate for $F_n|_{\mathrm{GL}(n)\cdot p}$: all infinitesimal
$\mathfrak{gl}(n, \mathbb{C})$ orbit derivatives vanish at every representative $\mu$ of $p$. -/
def IsCriticalPointOnOrbit (p : ℙ ℂ (AlgSpace n)) : Prop :=
  ∀ (μ : AlgSpace n) (hμ : μ ≠ 0), Projectivization.mk ℂ μ hμ = p →
    ∀ A : Module.End ℂ (Cn n), deriv (fun t : ℝ ↦ rawMomentNormSq (expGL (t • A) • μ)) 0 = 0

theorem isCriticalPointOnOrbit_def (p : ℙ ℂ (AlgSpace n)) :
    IsCriticalPointOnOrbit p ↔
      ∀ (μ : AlgSpace n) (hμ : μ ≠ 0), Projectivization.mk ℂ μ hμ = p →
        ∀ A : Module.End ℂ (Cn n),
          deriv (fun t : ℝ ↦ rawMomentNormSq (expGL (t • A) • μ)) 0 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isCriticalPointOnOrbit_mk_iff {μ : AlgSpace n} (hμ : μ ≠ 0) :
    IsCriticalPointOnOrbit (Projectivization.mk ℂ μ hμ) ↔
      ∀ A : Module.End ℂ (Cn n),
        deriv (fun t : ℝ ↦ rawMomentNormSq (expGL (t • A) • μ)) 0 = 0 := by
  refine ⟨fun hp A ↦ hp μ hμ rfl A, fun h μ' hμ' hmk A ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ μ' μ hμ' hμ).mp hmk
  have hc0 : c ≠ 0 := by rintro rfl; exact hμ' (by rw [← hc, zero_smul])
  have hfun : (fun t : ℝ ↦ rawMomentNormSq (expGL (t • A) • μ')) =
      fun t : ℝ ↦ rawMomentNormSq (expGL (t • A) • μ) :=
    funext fun t ↦ by rw [← hc, smul_comm (expGL (t • A)) c μ, rawMomentNormSq_smul hc0]
  rw [hfun]; exact h A

/-- $\mathrm{U}(n)$-invariance of the critical-point property on $\mathbb{P}V_n$. -/
@[simp, grind =]
theorem isCriticalPoint_smul_of_mem_unitarySubgroup {k : UnitarySubgroup n}
    {p : ℙ ℂ (AlgSpace n)} :
    IsCriticalPoint (k.1 • p) ↔ IsCriticalPoint p := by
  induction p using Projectivization.ind with
  | _ μ hμ =>
    have hkμ : k.1 • μ ≠ 0 := (smul_ne_zero_iff_ne k.1).mpr hμ
    have hsmul : k.1 • Projectivization.mk ℂ μ hμ = Projectivization.mk ℂ (k.1 • μ) hkμ := rfl
    rw [hsmul, isCriticalPoint_mk_iff hkμ, isCriticalPoint_mk_iff hμ]
    refine ⟨fun h ν ↦ ?_, fun h ν ↦ ?_⟩
    · have hfun : (fun t : ℝ ↦ rawMomentNormSq (μ + t • ν)) =
          fun t : ℝ ↦ rawMomentNormSq (k.1 • μ + t • (k.1 • ν)) := funext fun t ↦ by
        rw [← rawMomentNormSq_gl_smul_of_mem_unitarySubgroup k.2 (μ + t • ν), smul_add,
          smul_comm k.1 t ν]
      rw [hfun]; exact h (k.1 • ν)
    · have hfun : (fun t : ℝ ↦ rawMomentNormSq (k.1 • μ + t • ν)) =
          fun t : ℝ ↦ rawMomentNormSq (μ + t • (k.1⁻¹ • ν)) := funext fun t ↦ by
        have heq : k.1 • μ + t • ν = k.1 • (μ + t • (k.1⁻¹ • ν)) := by
          rw [smul_add, smul_comm k.1 t (k.1⁻¹ • ν), smul_inv_smul]
        rw [heq, rawMomentNormSq_gl_smul_of_mem_unitarySubgroup k.2]
      rw [hfun]; exact h (k.1⁻¹ • ν)

/-! ### 2. First Variation Formula -/

/-- Critical scalar $c_\mu = -\|\mathrm{M}_\mu\|^2 / (2\|\mu\|^2)$ associated to $\mu \in V_n$. -/
def critScalar (μ : AlgSpace n) : ℝ :=
  -(‖momentOpHerm μ‖ ^ 2 / (2 * ‖μ‖ ^ 2))

theorem critScalar_def (μ : AlgSpace n) :
    critScalar μ = -(‖momentOpHerm μ‖ ^ 2 / (2 * ‖μ‖ ^ 2)) :=
  (rfl)

@[simp, grind =]
theorem critScalar_zero : critScalar (0 : AlgSpace n) = 0 := by
  rw [critScalar_def, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, div_zero, neg_zero]

/-- For every nonzero $\mu \in V_n$, $c_\mu < 0$. -/
theorem critScalar_neg {μ : AlgSpace n} (hμ : μ ≠ 0) : critScalar μ < 0 := by
  rw [critScalar_def]
  exact neg_neg_of_pos (div_pos (sq_pos_of_pos (norm_pos_iff.mpr (momentOpHerm_ne_zero hμ)))
    (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hμ))))

private def momentOpSymBilinVal (μ ν : AlgSpace n) : Module.End ℂ (Cn n) :=
  ∑ i : Fin n,
      (leftMulOp μ (stdBasis n i) * LinearMap.adjoint (leftMulOp ν (stdBasis n i)) +
        leftMulOp ν (stdBasis n i) * LinearMap.adjoint (leftMulOp μ (stdBasis n i))) -
    ∑ i : Fin n,
      (LinearMap.adjoint (leftMulOp μ (stdBasis n i)) * leftMulOp ν (stdBasis n i) +
        LinearMap.adjoint (leftMulOp ν (stdBasis n i)) * leftMulOp μ (stdBasis n i)) -
    ∑ i : Fin n,
      (LinearMap.adjoint (rightMulOp μ (stdBasis n i)) * rightMulOp ν (stdBasis n i) +
        LinearMap.adjoint (rightMulOp ν (stdBasis n i)) * rightMulOp μ (stdBasis n i))

private def momentOpSymBilin (μ ν : AlgSpace n) : HermitianEnd n where
  val := momentOpSymBilinVal μ ν
  adjoint_eq := by
    rw [momentOpSymBilinVal]
    simp only [map_sub, map_sum, map_add]
    simp_rw [Module.End.mul_eq_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, add_comm]

private theorem momentOpSymBilin_self (μ : AlgSpace n) :
    momentOpSymBilin μ μ = momentOpHerm μ := by
  apply HermitianEnd.ext
  rw [momentOpHerm_val]
  change momentOpSymBilinVal μ μ = momentOp μ
  rw [momentOpSymBilinVal, momentOp_def]
  simp_rw [← two_smul ℂ, ← Finset.smul_sum]

private theorem momentOpSymBilin_comm (μ ν : AlgSpace n) :
    momentOpSymBilin μ ν = momentOpSymBilin ν μ := by
  apply HermitianEnd.ext
  change momentOpSymBilinVal μ ν = momentOpSymBilinVal ν μ
  simp only [momentOpSymBilinVal]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_ <;>
    exact Finset.sum_congr rfl fun i _ ↦ add_comm _ _

private theorem momentOpSymBilin_add_left (μ₁ μ₂ ν : AlgSpace n) :
    momentOpSymBilin (μ₁ + μ₂) ν = momentOpSymBilin μ₁ ν + momentOpSymBilin μ₂ ν := by
  apply HermitianEnd.ext
  change momentOpSymBilinVal (μ₁ + μ₂) ν = momentOpSymBilinVal μ₁ ν + momentOpSymBilinVal μ₂ ν
  have hL (x : Cn n) : leftMulOp (μ₁ + μ₂) x = leftMulOp μ₁ x + leftMulOp μ₂ x := rfl
  have hR (x : Cn n) : rightMulOp (μ₁ + μ₂) x = rightMulOp μ₁ x + rightMulOp μ₂ x := rfl
  simp only [momentOpSymBilinVal, hL, hR, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  abel

private theorem momentOpSymBilin_add_right (μ ν₁ ν₂ : AlgSpace n) :
    momentOpSymBilin μ (ν₁ + ν₂) = momentOpSymBilin μ ν₁ + momentOpSymBilin μ ν₂ := by
  rw [momentOpSymBilin_comm, momentOpSymBilin_add_left, momentOpSymBilin_comm ν₁ μ,
    momentOpSymBilin_comm ν₂ μ]

private theorem momentOpSymBilin_smul_left (r : ℝ) (μ ν : AlgSpace n) :
    momentOpSymBilin (r • μ) ν = r • momentOpSymBilin μ ν := by
  apply HermitianEnd.ext
  change momentOpSymBilinVal (r • μ) ν = (r : ℂ) • momentOpSymBilinVal μ ν
  have hL (x : Cn n) : leftMulOp (r • μ) x = (r : ℂ) • leftMulOp μ x := rfl
  have hR (x : Cn n) : rightMulOp (r • μ) x = (r : ℂ) • rightMulOp μ x := rfl
  have hadj (T : Module.End ℂ (Cn n)) :
      LinearMap.adjoint ((r : ℂ) • T) = (r : ℂ) • LinearMap.adjoint T := by
    rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  simp only [momentOpSymBilinVal, hL, hR, hadj, smul_mul_assoc, mul_smul_comm, ← smul_add,
    ← Finset.smul_sum, ← smul_sub]

private def momentOpBilinCLM : AlgSpace n →L[ℝ] (AlgSpace n →L[ℝ] HermitianEnd n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ ↦ LinearMap.toContinuousLinearMap
        ({ toFun := fun ν ↦ momentOpSymBilin μ ν
           map_add' := momentOpSymBilin_add_right μ
           map_smul' := fun r ν ↦ by
             rw [momentOpSymBilin_comm, momentOpSymBilin_smul_left, momentOpSymBilin_comm ν μ]
             rfl } : AlgSpace n →ₗ[ℝ] HermitianEnd n)
      map_add' := fun μ₁ μ₂ ↦ ContinuousLinearMap.ext fun ν ↦ momentOpSymBilin_add_left μ₁ μ₂ ν
      map_smul' := fun r μ ↦ ContinuousLinearMap.ext fun ν ↦ momentOpSymBilin_smul_left r μ ν }

private theorem inner_momentOpHerm_momentOpSymBilin (μ ν : AlgSpace n) :
    4 * ⟪momentOpHerm μ, momentOpSymBilin μ ν⟫_ℝ = 8 * (⟪lieAct (momentOp μ) μ, ν⟫_ℂ).re := by
  let A : HermitianEnd n := momentOpHerm μ
  have hexp (σ : AlgSpace n) :
      momentOpHerm (μ + σ) = momentOpHerm μ + (2 : ℝ) • momentOpSymBilin μ σ + momentOpHerm σ := by
    rw [← momentOpSymBilin_self (μ + σ), momentOpSymBilin_add_left,
      momentOpSymBilin_add_right, momentOpSymBilin_add_right, momentOpSymBilin_self μ,
      momentOpSymBilin_self σ, momentOpSymBilin_comm σ μ]
    module
  have hneg : momentOpSymBilin μ (-ν) = -momentOpSymBilin μ ν := by
    rw [← neg_one_smul ℝ ν, momentOpSymBilin_comm, momentOpSymBilin_smul_left,
      neg_one_smul, momentOpSymBilin_comm]
  have hmom_neg : momentOpHerm (-ν) = momentOpHerm ν :=
    HermitianEnd.ext <| by simpa using momentOp_smul (-1 : ℂ) ν
  have hsub : ⟪momentOpHerm (μ + ν), A⟫_ℝ - ⟪momentOpHerm (μ - ν), A⟫_ℝ =
      4 * ⟪momentOpSymBilin μ ν, A⟫_ℝ := by
    rw [sub_eq_add_neg, congrArg (⟪·, A⟫_ℝ) (hexp ν), sub_eq_add_neg μ ν,
      congrArg (⟪·, A⟫_ℝ) (hexp (-ν)), hneg, hmom_neg]
    simp only [inner_add_left, inner_smul_left, inner_neg_left, starRingEnd_apply, star_trivial]
    ring
  have hlie1 : ⟪momentOpHerm (μ + ν), A⟫_ℝ =
      2 * ((⟪lieAct A.1 μ, μ⟫_ℂ).re + (⟪lieAct A.1 μ, ν⟫_ℂ).re +
        (⟪lieAct A.1 ν, μ⟫_ℂ).re + (⟪lieAct A.1 ν, ν⟫_ℂ).re) := by
    rw [inner_momentOpHerm, lieAct_add_right, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]; ring
  have hlie2 : ⟪momentOpHerm (μ - ν), A⟫_ℝ =
      2 * ((⟪lieAct A.1 μ, μ⟫_ℂ).re - (⟪lieAct A.1 μ, ν⟫_ℂ).re -
        (⟪lieAct A.1 ν, μ⟫_ℂ).re + (⟪lieAct A.1 ν, ν⟫_ℂ).re) := by
    rw [inner_momentOpHerm, sub_eq_add_neg, lieAct_add_right, show lieAct A.1 (-ν) = -lieAct A.1 ν
      by rw [← neg_one_smul ℂ ν, lieAct_smul_right, neg_one_smul]]
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, Complex.add_re,
      Complex.neg_re]
    ring
  have hconj : (⟪lieAct (momentOp μ) ν, μ⟫_ℂ).re = (⟪lieAct (momentOp μ) μ, ν⟫_ℂ).re := by
    rw [inner_lieAct_left, adjoint_momentOp, ← Complex.conj_re, inner_conj_symm]
  rw [real_inner_comm, show 4 * ⟪momentOpSymBilin μ ν, momentOpHerm μ⟫_ℝ =
    ⟪momentOpHerm (μ + ν), A⟫_ℝ - ⟪momentOpHerm (μ - ν), A⟫_ℝ from hsub.symm, hlie1, hlie2]
  simp only [A, momentOpHerm_val, hconj]; ring

private def realInnerCLM (σ : AlgSpace n) (c : ℝ) : AlgSpace n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun ν ↦ c * (⟪σ, ν⟫_ℂ).re
       map_add' := fun ν₁ ν₂ ↦ by rw [inner_add_right, Complex.add_re, mul_add]
       map_smul' := fun r ν ↦ by
         change c * (⟪σ, (r : ℂ) • ν⟫_ℂ).re = r * (c * (⟪σ, ν⟫_ℂ).re)
         rw [inner_smul_right, Complex.re_ofReal_mul]; ring } : AlgSpace n →ₗ[ℝ] ℝ)

private theorem realInnerCLM_apply (σ : AlgSpace n) (c : ℝ) (ν : AlgSpace n) :
    realInnerCLM σ c ν = c * (⟪σ, ν⟫_ℂ).re := rfl

private theorem hasFDerivAt_norm_sq_momentOpHerm (μ : AlgSpace n) :
    HasFDerivAt (fun ν : AlgSpace n ↦ ‖momentOpHerm ν‖ ^ 2)
      (realInnerCLM (lieAct (momentOp μ) μ) 8) μ := by
  have hMom :
      HasFDerivAt momentOpHerm
        (momentOpBilinCLM (n := n) μ ∘SL ContinuousLinearMap.id ℝ (AlgSpace n) +
          (momentOpBilinCLM (n := n)).flip μ) μ :=
    ((momentOpBilinCLM.hasFDerivAt (x := μ)).clm_apply (hasFDerivAt_id μ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ν ↦ (momentOpSymBilin_self ν).symm)
  have hderiv :
      2 • (innerSL ℝ (momentOpHerm μ)).comp
          (momentOpBilinCLM (n := n) μ ∘SL ContinuousLinearMap.id ℝ (AlgSpace n) +
            (momentOpBilinCLM (n := n)).flip μ) =
        realInnerCLM (lieAct (momentOp μ) μ) 8 := by
    ext ν
    simp only [smul_apply, ContinuousLinearMap.coe_comp, add_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, Function.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, realInnerCLM_apply]
    change 2 * ⟪momentOpHerm μ, momentOpSymBilin μ ν + momentOpSymBilin ν μ⟫_ℝ =
      8 * (⟪lieAct (momentOp μ) μ, ν⟫_ℂ).re
    rw [momentOpSymBilin_comm ν μ, inner_add_right, ← two_mul,
      ← inner_momentOpHerm_momentOpSymBilin μ ν]
    ring
  exact hderiv ▸ hMom.norm_sq

/-- First variation of $\|\mathrm{M}_\mu\|^2$ along $\mu + t\nu$:
$\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0}\|\mathrm{M}_{\mu + t\nu}\|^2
= 8\,\mathrm{Re}\,\langle \mathrm{M}_\mu \cdot \mu, \nu \rangle$. -/
theorem hasDerivAt_norm_sq_momentOpHerm_add (μ ν : AlgSpace n) :
    HasDerivAt (fun t : ℝ ↦ ‖momentOpHerm (μ + t • ν)‖ ^ 2)
      (8 * (⟪lieAct (momentOp μ) μ, ν⟫_ℂ).re) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ μ + t • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add μ
  have hF :
      HasFDerivAt (fun σ : AlgSpace n ↦ ‖momentOpHerm σ‖ ^ 2)
        (realInnerCLM (lieAct (momentOp μ) μ) 8) (μ + (0 : ℝ) • ν) := by
    rw [zero_smul, add_zero]; exact hasFDerivAt_norm_sq_momentOpHerm μ
  convert hF.comp_hasDerivAt 0 hline <;> rfl

private theorem hasFDerivAt_norm_sq_algSpace (μ : AlgSpace n) :
    HasFDerivAt (fun ν : AlgSpace n ↦ ‖ν‖ ^ 2) (realInnerCLM μ 2) μ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : AlgSpace n) hc] with h hh
  rw [mem_ball_zero_iff] at hh
  have hdiff : ‖μ + h‖ ^ 2 - ‖μ‖ ^ 2 - 2 * (⟪μ, h⟫_ℂ).re = ‖h‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (μ + h), ← inner_self_eq_norm_sq (𝕜 := ℂ) μ,
      ← inner_self_eq_norm_sq (𝕜 := ℂ) h, inner_add_left, inner_add_right, inner_add_right]
    simp only [map_add]
    rw [show (⟪μ, h⟫_ℂ).re = RCLike.re ⟪μ, h⟫_ℂ from rfl,
      ← RCLike.conj_re ⟪h, μ⟫_ℂ, inner_conj_symm]
    ring
  rw [realInnerCLM_apply, hdiff, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private theorem hasFDerivAt_rawMomentNormSq {μ : AlgSpace n} (hμ : μ ≠ 0) :
    HasFDerivAt rawMomentNormSq
      (realInnerCLM (lieAct (momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))) μ)
        (8 / ‖μ‖ ^ 4))
      μ := by
  have hDen4 := ((hasFDerivAt_norm_sq_algSpace μ).pow 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ν : AlgSpace n ↦ show ‖ν‖ ^ 4 = (‖ν‖ ^ 2) ^ 2 by ring)
  have hμ4 : ‖μ‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hμ)
  have hDiv :
      HasFDerivAt (fun ν : AlgSpace n ↦ ‖momentOpHerm ν‖ ^ 2 * (‖ν‖ ^ 4)⁻¹)
        (‖momentOpHerm μ‖ ^ 2 •
            ((ContinuousLinearMap.toSpanSingleton ℝ (-((‖μ‖ ^ 4) ^ 2)⁻¹)).comp
              ((2 • (‖μ‖ ^ 2) ^ (2 - 1)) • realInnerCLM μ 2)) +
            (‖μ‖ ^ 4)⁻¹ • realInnerCLM (lieAct (momentOp μ) μ) 8)
        μ :=
    (hasFDerivAt_norm_sq_momentOpHerm μ).fun_mul ((hasFDerivAt_inv hμ4).comp μ hDen4)
  have hderiv :
      ‖momentOpHerm μ‖ ^ 2 •
          ((ContinuousLinearMap.toSpanSingleton ℝ (-((‖μ‖ ^ 4) ^ 2)⁻¹)).comp
            ((2 • (‖μ‖ ^ 2) ^ (2 - 1)) • realInnerCLM μ 2)) +
          (‖μ‖ ^ 4)⁻¹ • realInnerCLM (lieAct (momentOp μ) μ) 8 =
        realInnerCLM (lieAct (momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))) μ)
          (8 / ‖μ‖ ^ 4) := by
    ext ν
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, realInnerCLM_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hact :
        lieAct (momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))) μ =
          lieAct (momentOp μ) μ + (critScalar μ : ℂ) • μ := by
      rw [sub_eq_add_neg, lieAct_add_left, ← neg_smul, lieAct_smul_complex_left, lieAct_one,
        smul_neg, neg_smul, neg_neg]
    rw [hact, inner_add_left, Complex.add_re, inner_smul_left, starRingEnd_apply,
      Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul, critScalar_def]
    field_simp [hμ4]; ring
  rw [show rawMomentNormSq (n := n) = fun ν : AlgSpace n ↦ ‖momentOpHerm ν‖ ^ 2 * (‖ν‖ ^ 4)⁻¹ from
    funext fun ν ↦ by rw [rawMomentNormSq_def, div_eq_mul_inv]]
  exact hderiv ▸ hDiv

/-- Infinitesimal $\mathfrak{gl}(n, \mathbb{C})$ action as the derivative at $t = 0$ of
$t \mapsto \exp(t A) \cdot \mu$ in `AlgSpace n`. -/
theorem hasDerivAt_expGL_smul (μ : AlgSpace n) (A : Module.End ℂ (Cn n)) :
    HasDerivAt (fun t : ℝ ↦ expGL (t • A) • μ) (lieAct A μ) 0 := by
  let A_c : Cn n →L[ℂ] Cn n := LinearMap.toContinuousLinearMap A
  let res : (Cn n →L[ℂ] Cn n) →L[ℝ] (Cn n →L[ℝ] Cn n) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (Cn n) (Cn n) ℝ ℝ).toContinuousLinearMap
  have hres (T : Cn n →L[ℂ] Cn n) (v : Cn n) : res T v = T v := rfl
  let E : ℝ → (Cn n →L[ℂ] Cn n) := fun t ↦ NormedSpace.exp (t • A_c)
  let Einv : ℝ → (Cn n →L[ℂ] Cn n) := fun t ↦ NormedSpace.exp (t • (-A_c))
  have hE : HasDerivAt E A_c 0 := by
    simpa [E] using hasDerivAt_exp_smul_const (𝕂 := ℝ) A_c 0
  have hEinv : HasDerivAt Einv (-A_c) 0 := by
    simpa [Einv] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A_c) 0
  have hE_r : HasDerivAt (fun t : ℝ ↦ res (E t)) (res A_c) 0 :=
    res.hasFDerivAt.comp_hasDerivAt 0 hE
  have hEinv_r : HasDerivAt (fun t : ℝ ↦ res (Einv t)) (res (-A_c)) 0 :=
    res.hasFDerivAt.comp_hasDerivAt 0 hEinv
  let μ_op : Cn n →ₗ[ℝ] (Cn n →L[ℝ] Cn n) :=
    { toFun := fun u ↦ (LinearMap.toContinuousLinearMap (μ.toBilin u)).restrictScalars ℝ
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by simp
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun v ↦ by
        change μ ((r : ℂ) • u) v = r • μ u v
        rw [AlgSpace.map_smul_left]; rfl }
  let μ_clm : Cn n →L[ℝ] (Cn n →L[ℝ] Cn n) := LinearMap.toContinuousLinearMap μ_op
  have hμ_clm (u v : Cn n) : μ_clm u v = μ u v := rfl
  have hpt (x y : Cn n) :
      HasDerivAt (fun t : ℝ ↦ (expGL (t • A) • μ) x y) (lieAct A μ x y) 0 := by
    have heq : (fun t : ℝ ↦ (expGL (t • A) • μ) x y) =
        fun t : ℝ ↦ res (E t) (μ_clm (res (Einv t) x) (res (Einv t) y)) := by
      funext t
      have ht1 : LinearMap.toContinuousLinearMap (t • A) = t • A_c :=
        ContinuousLinearMap.ext fun _ ↦ rfl
      have ht2 : -LinearMap.toContinuousLinearMap (t • A) = t • (-A_c) := by rw [ht1, smul_neg]
      change (expGL (t • A) : Module.End ℂ (Cn n))
          (μ ((expGL (t • A)).inv x) ((expGL (t • A)).inv y)) =
        res (E t) (μ_clm (res (Einv t) x) (res (Einv t) y))
      rw [expGL_coe, expGL_inv_coe, ht2, ht1]; rfl
    rw [heq]
    have hx' : HasDerivAt (fun t : ℝ ↦ res (Einv t) x) (-A x) 0 := by
      simpa [hres, A_c] using hEinv_r.clm_apply (hasDerivAt_const 0 x)
    have hy' : HasDerivAt (fun t : ℝ ↦ res (Einv t) y) (-A y) 0 := by
      simpa [hres, A_c] using hEinv_r.clm_apply (hasDerivAt_const 0 y)
    have hμx : HasDerivAt (fun t : ℝ ↦ μ_clm (res (Einv t) x)) (μ_clm (-A x)) 0 :=
      μ_clm.hasFDerivAt.comp_hasDerivAt 0 hx'
    have hμxy :
        HasDerivAt (fun t : ℝ ↦ μ_clm (res (Einv t) x) (res (Einv t) y))
          (μ (-A x) y + μ x (-A y)) 0 := by
      simpa [Einv, hres, hμ_clm] using hμx.clm_apply hy'
    refine (hE_r.clm_apply hμxy).congr_deriv ?_
    simp only [E, Einv, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hres, hμ_clm,
      A_c, LinearMap.coe_toContinuousLinearMap', lieAct_apply, AlgSpace.coe_apply, map_neg,
      LinearMap.neg_apply]
    abel
  let b := stdBasis n
  let basisMap (i j : Fin n) : Cn n →ₗ[ℝ] AlgSpace n :=
    { toFun := fun v ↦ ⟨LinearMap.mk₂ ℂ
        (fun x y ↦ (⟪b i, x⟫_ℂ * ⟪b j, y⟫_ℂ) • v)
        (fun x₁ x₂ y ↦ by simp [inner_add_right, add_mul, add_smul])
        (fun c x y ↦ by simp [inner_smul_right, mul_assoc, mul_smul])
        (fun x y₁ y₂ ↦ by simp [inner_add_right, mul_add, add_smul])
        (fun c x y ↦ by simp [inner_smul_right, mul_left_comm, mul_smul])⟩
      map_add' := fun v₁ v₂ ↦ AlgSpace.ext fun x y ↦ by
        simp [AlgSpace.add_apply, smul_add]
      map_smul' := fun r v ↦ AlgSpace.ext fun x y ↦ by
        change (⟪b i, x⟫_ℂ * ⟪b j, y⟫_ℂ) • (r • v) =
          r • ((⟪b i, x⟫_ℂ * ⟪b j, y⟫_ℂ) • v)
        rw [smul_comm] }
  have hrecon (ν : AlgSpace n) :
      ∑ i : Fin n, ∑ j : Fin n,
        (LinearMap.toContinuousLinearMap (basisMap i j)) (ν (b i) (b j)) = ν := by
    refine AlgSpace.ext fun x y ↦ ?_
    simp only [AlgSpace.sum_apply]
    change (∑ i : Fin n, ∑ j : Fin n, (⟪b i, x⟫_ℂ * ⟪b j, y⟫_ℂ) • ν (b i) (b j)) =
      ν.toBilin x y
    conv_rhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
    simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
          (LinearMap.toContinuousLinearMap (basisMap i j))
            ((expGL (t • A) • μ) (b i) (b j)))
        (∑ i : Fin n, ∑ j : Fin n,
          (LinearMap.toContinuousLinearMap (basisMap i j)) (lieAct A μ (b i) (b j)))
        0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (LinearMap.toContinuousLinearMap (basisMap i j)).hasFDerivAt.comp_hasDerivAt 0
      (hpt (b i) (b j))
  have hfun_eq :
      (fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
        (LinearMap.toContinuousLinearMap (basisMap i j))
          ((expGL (t • A) • μ) (b i) (b j))) =
      fun t : ℝ ↦ expGL (t • A) • μ := funext fun t ↦ hrecon (expGL (t • A) • μ)
  rw [hfun_eq] at hsum
  exact hsum.congr_deriv (hrecon (lieAct A μ))

/-- First variation formula for `rawMomentNormSq` along linear perturbations $\mu + t\nu$:
$\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0} \frac{\|\mathrm{M}_{\mu + t\nu}\|^2}{\|\mu + t\nu\|^4}
= \frac{8}{\|\mu\|^4} \mathrm{Re}\,\langle (\mathrm{M}_\mu - c_\mu I)\cdot\mu, \nu \rangle$. -/
theorem hasDerivAt_rawMomentNormSq_add {μ : AlgSpace n} (hμ : μ ≠ 0) (ν : AlgSpace n) :
    HasDerivAt (fun t : ℝ ↦ rawMomentNormSq (μ + t • ν))
      ((8 / ‖μ‖ ^ 4) *
        (⟪lieAct (momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))) μ, ν⟫_ℂ).re)
      0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ μ + t • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add μ
  have hF :
      HasFDerivAt rawMomentNormSq
        (realInnerCLM (lieAct (momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))) μ)
          (8 / ‖μ‖ ^ 4))
        (μ + (0 : ℝ) • ν) := by
    rw [zero_smul, add_zero]; exact hasFDerivAt_rawMomentNormSq hμ
  convert hF.comp_hasDerivAt 0 hline <;> rfl

/-- First variation formula for `rawMomentNormSq` along $\mathrm{GL}(n)$-orbit perturbations
$\exp(tA)\cdot\mu$:
$\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0} \frac{\|\mathrm{M}_{\exp(tA)\cdot\mu}\|^2}
{\|\exp(tA)\cdot\mu\|^4} = \frac{8}{\|\mu\|^4} \mathrm{Re}\,\langle (\mathrm{M}_\mu -
c_\mu I)\cdot\mu, A \cdot \mu \rangle$. -/
theorem hasDerivAt_rawMomentNormSq_expGL {μ : AlgSpace n} (hμ : μ ≠ 0)
    (A : Module.End ℂ (Cn n)) :
    HasDerivAt (fun t : ℝ ↦ rawMomentNormSq (expGL (t • A) • μ))
      ((8 / ‖μ‖ ^ 4) *
        (⟪lieAct (momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))) μ,
          lieAct A μ⟫_ℂ).re)
      0 := by
  have hF :
      HasFDerivAt rawMomentNormSq
        (realInnerCLM (lieAct (momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))) μ)
          (8 / ‖μ‖ ^ 4))
        (expGL ((0 : ℝ) • A) • μ) := by
    rw [zero_smul, expGL_zero, one_smul]; exact hasFDerivAt_rawMomentNormSq hμ
  convert hF.comp_hasDerivAt 0 (hasDerivAt_expGL_smul μ A) <;> rfl

/-! ### 3. Theorem 3.6 -/

/-- Uniqueness and trace identities in Theorem 3.6: if
$\mathrm{M}_\mu = c I + D$ with $c \in \mathbb{R}$ and $D \in \mathrm{Der}(\mu)$ ($\mu \neq 0$),
then $D$ is Hermitian, $c = c_\mu < 0$, $D = \mathrm{M}_\mu - c_\mu I$, and if
$\mathrm{tr}(D) \neq 0$ then $c = -\mathrm{tr}(D^2)/\mathrm{tr}(D)$ with $\mathrm{tr}(D) > 0$. -/
theorem criticalPoint_decomposition_eq {μ : AlgSpace n} (hμ : μ ≠ 0) {c : ℝ}
    {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (c : ℂ) • (1 : Module.End ℂ (Cn n)) + D) :
    LinearMap.adjoint D = D ∧
      c = critScalar μ ∧
      c < 0 ∧
      (c : ℂ) = LinearMap.trace ℂ (Cn n) (momentOp μ * momentOp μ) /
        LinearMap.trace ℂ (Cn n) (momentOp μ) ∧
      D = momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) ∧
      (LinearMap.trace ℂ (Cn n) D ≠ 0 →
        (c : ℂ) = -(LinearMap.trace ℂ (Cn n) (D * D) / LinearMap.trace ℂ (Cn n) D) ∧
          0 < (LinearMap.trace ℂ (Cn n) D).re ∧
          (LinearMap.trace ℂ (Cn n) D).im = 0) := by
  have hD_eq : D = momentOp μ - (c : ℂ) • (1 : Module.End ℂ (Cn n)) :=
    eq_sub_of_add_eq' hmom.symm
  have hD_herm : LinearMap.adjoint D = D := by
    rw [hD_eq, map_sub, adjoint_momentOp, map_smulₛₗ, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, LinearMap.adjoint_one]
  have htr_MD : LinearMap.trace ℂ (Cn n) (momentOp μ * D) = 0 :=
    trace_momentOp_mul_eq_zero_of_derivation hD hD_herm
  have htr_M2 :
      LinearMap.trace ℂ (Cn n) (momentOp μ * momentOp μ) = ((‖momentOpHerm μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← momentOpHerm_val μ, trace_hermitianEnd_mul_eq_inner (momentOpHerm μ) (momentOpHerm μ),
      real_inner_self_eq_norm_sq]
  have htr_M : LinearMap.trace ℂ (Cn n) (momentOp μ) = ((-2 * ‖μ‖ ^ 2 : ℝ) : ℂ) :=
    trace_momentOp μ
  have htr_M_ne : LinearMap.trace ℂ (Cn n) (momentOp μ) ≠ 0 := by
    rw [htr_M, Complex.ofReal_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hμ))
  have hc_mul :
      LinearMap.trace ℂ (Cn n) (momentOp μ * momentOp μ) =
        (c : ℂ) * LinearMap.trace ℂ (Cn n) (momentOp μ) := by
    calc
      LinearMap.trace ℂ (Cn n) (momentOp μ * momentOp μ)
          = LinearMap.trace ℂ (Cn n) (momentOp μ * ((c : ℂ) • (1 : Module.End ℂ (Cn n)) + D)) := by
            nth_rw 2 [hmom]
      _ = (c : ℂ) * LinearMap.trace ℂ (Cn n) (momentOp μ) +
            LinearMap.trace ℂ (Cn n) (momentOp μ * D) := by
            rw [mul_add, map_add, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
      _ = (c : ℂ) * LinearMap.trace ℂ (Cn n) (momentOp μ) := by rw [htr_MD, add_zero]
  have hc_div :
      (c : ℂ) = LinearMap.trace ℂ (Cn n) (momentOp μ * momentOp μ) /
        LinearMap.trace ℂ (Cn n) (momentOp μ) := by
    rw [hc_mul, mul_div_cancel_right₀ _ htr_M_ne]
  have hc_eq : c = critScalar μ := by
    apply Complex.ofReal_inj.mp
    rw [hc_div, htr_M2, htr_M, critScalar_def]
    push_cast; ring
  refine ⟨hD_herm, hc_eq, hc_eq ▸ critScalar_neg hμ, hc_div, by rw [hD_eq, hc_eq], ?_⟩
  intro htr_D_ne
  let Dherm : HermitianEnd n := ⟨D, hD_herm⟩
  let Iherm : HermitianEnd n := ⟨1, LinearMap.adjoint_one⟩
  have htr_D_im : (LinearMap.trace ℂ (Cn n) D).im = 0 := by
    simpa [Iherm, Dherm] using trace_hermitianEnd_mul_im Iherm Dherm
  have htr_D2 : LinearMap.trace ℂ (Cn n) (D * D) = ((‖Dherm‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Dherm, real_inner_self_eq_norm_sq] using trace_hermitianEnd_mul_eq_inner Dherm Dherm
  have hDherm_ne : Dherm ≠ 0 := fun h0 ↦
    htr_D_ne (by have hD0 : D = 0 := congrArg HermitianEnd.val h0; rw [hD0, map_zero])
  have hDherm_pos : 0 < ‖Dherm‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hDherm_ne)
  have hsum_tr :
      (c : ℂ) * LinearMap.trace ℂ (Cn n) D + LinearMap.trace ℂ (Cn n) (D * D) = 0 := by
    calc
      (c : ℂ) * LinearMap.trace ℂ (Cn n) D + LinearMap.trace ℂ (Cn n) (D * D)
          = LinearMap.trace ℂ (Cn n) (((c : ℂ) • (1 : Module.End ℂ (Cn n)) + D) * D) := by
            rw [add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul]
      _ = LinearMap.trace ℂ (Cn n) (momentOp μ * D) := by rw [← hmom]
      _ = 0 := htr_MD
  have hc_D : (c : ℂ) = -(LinearMap.trace ℂ (Cn n) (D * D) / LinearMap.trace ℂ (Cn n) D) := by
    rw [← neg_div, eq_div_iff htr_D_ne]
    exact eq_neg_of_add_eq_zero_left hsum_tr
  have hre_mul : c * (LinearMap.trace ℂ (Cn n) D).re = -(‖Dherm‖ ^ 2) := by
    have htr_D_real : LinearMap.trace ℂ (Cn n) D = ((LinearMap.trace ℂ (Cn n) D).re : ℂ) :=
      Complex.ext rfl htr_D_im
    have h := congrArg Complex.re hsum_tr
    rw [htr_D_real, htr_D2, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
      Complex.zero_re] at h
    linarith
  exact ⟨hc_D, by have hc_neg := hc_eq ▸ critScalar_neg hμ; nlinarith, htr_D_im⟩

/-- Theorem 3.6: equivalence between criticality of $[\mu] \in \mathbb{P}V_n$
for $F_n$, criticality along $\mathrm{GL}(n)\cdot[\mu]$, and the decomposition
$\mathrm{M}_\mu = c_\mu I + D_\mu$ with $c_\mu \in \mathbb{R}$ and
$D_\mu \in \mathrm{Der}(\mu)$. -/
theorem isCriticalPoint_tfae {μ : AlgSpace n} (hμ : μ ≠ 0) :
    List.TFAE
      [IsCriticalPoint (Projectivization.mk ℂ μ hμ),
       IsCriticalPointOnOrbit (Projectivization.mk ℂ μ hμ),
       ∃ (c : ℝ) (D : Module.End ℂ (Cn n)),
         D ∈ derivationSubalgebra μ ∧
           momentOp μ = (c : ℂ) • (1 : Module.End ℂ (Cn n)) + D] := by
  have h8pos : 0 < 8 / ‖μ‖ ^ 4 := div_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hμ) 4)
  tfae_have 1 → 2 := by
    intro h1
    rw [isCriticalPoint_mk_iff hμ] at h1
    rw [isCriticalPointOnOrbit_mk_iff hμ]
    intro A
    have hderiv := h1 (lieAct A μ)
    rw [(hasDerivAt_rawMomentNormSq_add hμ (lieAct A μ)).deriv] at hderiv
    rw [(hasDerivAt_rawMomentNormSq_expGL hμ A).deriv]
    exact hderiv
  tfae_have 2 → 3 := by
    intro h2
    rw [isCriticalPointOnOrbit_mk_iff hμ] at h2
    let D : Module.End ℂ (Cn n) :=
      momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))
    have hderiv := h2 D
    rw [(hasDerivAt_rawMomentNormSq_expGL hμ D).deriv, mul_eq_zero,
      or_iff_right h8pos.ne'] at hderiv
    have hnorm : ‖lieAct D μ‖ ^ 2 = 0 := by rwa [← inner_self_eq_norm_sq (𝕜 := ℂ) (lieAct D μ)]
    exact ⟨critScalar μ, D, (lieAct_eq_zero_iff D μ).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)),
      by simp [D]⟩
  tfae_have 3 → 1 := by
    rintro ⟨c, D, hD, hmom⟩
    have hdeq := (criticalPoint_decomposition_eq hμ hD hmom).2.2.2.2.1
    have hlie :
        lieAct (momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))) μ = 0 := by
      rw [← hdeq]; exact (lieAct_eq_zero_iff D μ).mpr hD
    rw [isCriticalPoint_mk_iff hμ]
    intro ν
    rw [(hasDerivAt_rawMomentNormSq_add hμ ν).deriv, hlie, inner_zero_left, Complex.zero_re,
      mul_zero]
  tfae_finish

/-- Criticality of $p \in \mathbb{P}V_n$ for $F_n$ is equivalent to criticality along the
$\mathrm{GL}(n)$-orbit of $p$. -/
theorem isCriticalPoint_iff_isCriticalPointOnOrbit (p : ℙ ℂ (AlgSpace n)) :
    IsCriticalPoint p ↔ IsCriticalPointOnOrbit p := by
  induction p using Projectivization.ind with
  | _ μ hμ => exact (isCriticalPoint_tfae hμ).out 1 2

/-- Criticality of $[\mu] \in \mathbb{P}V_n$ is equivalent to the existence of
$c \in \mathbb{R}$ and $D \in \mathrm{Der}(\mu)$ with $\mathrm{M}_\mu = c I + D$. -/
theorem isCriticalPoint_mk_iff_exists_derivation {μ : AlgSpace n} (hμ : μ ≠ 0) :
    IsCriticalPoint (Projectivization.mk ℂ μ hμ) ↔
      ∃ (c : ℝ) (D : Module.End ℂ (Cn n)),
        D ∈ derivationSubalgebra μ ∧
          momentOp μ = (c : ℂ) • (1 : Module.End ℂ (Cn n)) + D :=
  (isCriticalPoint_tfae hμ).out 1 3

/-- Criticality of $[\mu] \in \mathbb{P}V_n$ on its $\mathrm{GL}(n)$-orbit is equivalent to the
existence of $c \in \mathbb{R}$ and $D \in \mathrm{Der}(\mu)$ with
$\mathrm{M}_\mu = c I + D$. -/
theorem isCriticalPointOnOrbit_mk_iff_exists_derivation {μ : AlgSpace n} (hμ : μ ≠ 0) :
    IsCriticalPointOnOrbit (Projectivization.mk ℂ μ hμ) ↔
      ∃ (c : ℝ) (D : Module.End ℂ (Cn n)),
        D ∈ derivationSubalgebra μ ∧
          momentOp μ = (c : ℂ) • (1 : Module.End ℂ (Cn n)) + D :=
  (isCriticalPoint_tfae hμ).out 2 3

/-- Criticality of $[\mu] \in \mathbb{P}V_n$ holds if and only if
$\mathrm{M}_\mu - c_\mu I \in \mathrm{Der}(\mu)$. -/
theorem isCriticalPoint_mk_iff_sub_mem_derivation {μ : AlgSpace n} (hμ : μ ≠ 0) :
    IsCriticalPoint (Projectivization.mk ℂ μ hμ) ↔
      momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) ∈
        derivationSubalgebra μ := by
  rw [isCriticalPoint_mk_iff_exists_derivation hμ]
  refine ⟨fun ⟨c, D, hD, hmom⟩ ↦ ?_, fun hD ↦ ⟨critScalar μ, _, hD, by simp⟩⟩
  rw [← (criticalPoint_decomposition_eq hμ hD hmom).2.2.2.2.1]; exact hD

/-! ### 4. Remark 3.7 -/

/-- Trace normalization of the moment map (Remark 3.7 `\label{measures}`):
$\mathrm{tr}(m([\mu])) = -2$ for all $0 \neq \mu \in V_n$. -/
theorem trace_momentMap_mk {μ : AlgSpace n} (hμ : μ ≠ 0) :
    LinearMap.trace ℂ (Cn n) (momentMap n (Projectivization.mk ℂ μ hμ)).1 = -2 := by
  rw [momentMap_mk hμ, HermitianEnd.smul_val, momentOpHerm_val, map_smul, smul_eq_mul,
    trace_momentOp μ]
  have hnorm : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hμ)
  push_cast
  field_simp [hnorm]

/-- Distance-to-scalar-identity formula in Remark 3.7:
$\|m([\mu]) - \frac{\mathrm{tr}(m([\mu]))}{n} I\|^2 = F_n([\mu]) - \frac{4}{n}$. -/
theorem norm_sq_momentMap_sub_trace_id {μ : AlgSpace n} (hμ : μ ≠ 0) :
    ‖momentMap n (Projectivization.mk ℂ μ hμ) -
        (((LinearMap.trace ℂ (Cn n)
            (momentMap n (Projectivization.mk ℂ μ hμ)).1).re / (n : ℝ)) •
          (⟨1, LinearMap.adjoint_one⟩ : HermitianEnd n))‖ ^ 2 =
      momentNormSq n (Projectivization.mk ℂ μ hμ) - 4 / (n : ℝ) := by
  let m : HermitianEnd n := momentMap n (Projectivization.mk ℂ μ hμ)
  let I : HermitianEnd n := ⟨1, LinearMap.adjoint_one⟩
  have hre : (LinearMap.trace ℂ (Cn n) m.1).re = -2 := by rw [trace_momentMap_mk hμ]; simp
  have hmI : ⟪m, I⟫_ℝ = -2 := by
    rw [hermitianEnd_inner_def, show I.1 = 1 from rfl, mul_one, hre]
  have hI2 : ‖I‖ ^ 2 = (n : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, hermitianEnd_inner_def, show I.1 = 1 from rfl, one_mul,
      show (1 : Module.End ℂ (Cn n)) = LinearMap.id from rfl, LinearMap.trace_id,
      finrank_euclideanSpace_fin]
    simp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_algSpace_ne_zero hμ).ne'
  rw [hre, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
  rw [show ⟪I, m⟫_ℝ = ⟪m, I⟫_ℝ from real_inner_comm I m, hmI, hI2, ← momentNormSq_def]
  field_simp [hn_ne]; ring

/-- Universal lower bound $4/n \le F_n([\mu])$ on $\mathbb{P}V_n$ (Remark 3.7 `\label{measures}`).
-/
theorem four_div_le_momentNormSq (p : ℙ ℂ (AlgSpace n)) : 4 / (n : ℝ) ≤ momentNormSq n p := by
  induction p using Projectivization.ind with
  | _ μ hμ =>
    have hnonneg :
        0 ≤ ‖momentMap n (Projectivization.mk ℂ μ hμ) -
          (((LinearMap.trace ℂ (Cn n)
              (momentMap n (Projectivization.mk ℂ μ hμ)).1).re / (n : ℝ)) •
            (⟨1, LinearMap.adjoint_one⟩ : HermitianEnd n))‖ ^ 2 :=
      sq_nonneg _
    rw [norm_sq_momentMap_sub_trace_id hμ, sub_nonneg] at hnonneg
    exact hnonneg

end CriticalPointsSection

end

end Papers.arxiv_2301_13203
