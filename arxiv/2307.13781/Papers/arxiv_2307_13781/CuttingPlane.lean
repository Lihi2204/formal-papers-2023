module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Das, Ankur Sinha, Sachin Jayaswal, "An
   Exact Algorithm for Optimization Problems with Inverse S-shaped Function", arXiv:2307.13781,
   https://arxiv.org/abs/2307.13781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.CuttingPlane.Kelley
public import Papers.arxiv_2307_13781.IOAAlgorithm

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kelley Cutting-Plane Outer Approximation for `Mod-S^c`

Formalizes the cutting-plane outer-approximation method from Appendix C (`sec:cuttingPlane`,
`eq:origObjMILP`–`eq:origConst26`, and `CuttingPlaneAlgo`) of Arka Das, Ankur Sinha, and Sachin
Jayaswal, *An Exact Algorithm for Optimization Problems with Inverse S-shaped Function*
(`arXiv:2307.13781`), under standard Lean axioms:

1. **Convex subgradients for `φ_j^∪`**: `IsConvexSubgrad`, `isConvexSubgrad_of_hasDerivAt`,
   `InverseSProblem.isConvexSubgrad_phiCup_of_hasDerivAt`, and
   `InverseSProblem.isConvexSubgrad_phiCup_left` (unconditional slope `dPlus` on `v ≤ z_j^0`).
2. **Outer-approximation MILP `Mod-S^c-Linear` (`eq:origObjMILP`–`eq:origConst26`)**:
   `ModSCLinearPoint`, `modSCLinearBaseSet`, `modSCLinearFeasible`, `modSCLinearObj`,
   `IsModSCLinearOptimal`, `IsModSCLinOptimal`, and `isModSCLinearOptimal_w_eq_mul`.
3. **Canonical bridge to `PaperLib.Optimization.CuttingPlane.Kelley`**: `cpExactCon`,
   domain-clamped `cpCut`, `isKelleyCutFamily_cpCut`, `kelleyRelaxedSet_eq_modSCLinearFeasible`,
   and `kelleyExactSet_equiv_modSCLinFeasible`.
4. **Cutting-plane algorithm (`CuttingPlaneAlgo`)**: `cpLowerBound` (`LB_C`), `cpUpperBound`
   (`UB_C`), `cpBounds_eq_zeta_form`, `modSCLinear_relaxation_lower_bound`,
   `modSCLinear_upper_bound_feasible`, `cpLowerBound_le_cpUpperBound`,
   `cpLowerBound_le_cpUpperBound_of_isKelleySeq`, `cuttingPlane_monotone_lb`,
   `cuttingPlane_exact_of_z_mem`, and `cuttingPlane_exact_of_repeat`.
-/

public section

namespace Papers.arxiv_2307_13781

open PaperLib

variable {ιI ιJ ιM ιN : Type*}

private lemma phiCup_convexOn (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    ConvexOn ℝ (Set.Icc (P.e j) (P.K j)) (P.phiCup j) := by
  have heq : P.phiCup j = convexExt (P.φ j) (P.z₀ j) (P.dPlus j) := funext (P.phiCup_def j)
  rw [heq]; exact hφ.convexOn_convexExt

private lemma modSC_z_mem_Icc {P : InverseSProblem ιI ιJ ιM ιN} {q : ModSCPoint ιI ιJ ιN}
    (hq : q.toBinary ∈ P.binaryFeasible) (j : ιJ) :
    q.z j ∈ Set.Icc (P.e j) (P.K j) := by
  have h := (P.mem_origFeasible_iff.mp (P.mem_binaryFeasible_iff.mp hq).1).2 j
  simpa only [BinaryPoint.toOrig_snd_snd, ModSCPoint.toBinary_z] using h

private lemma clamp_mem_Icc {e K v : ℝ} (heK : e ≤ K) : max e (min v K) ∈ Set.Icc e K :=
  ⟨le_max_left e _, max_le heK (min_le_right v K)⟩

private lemma clamp_eq_self {e K v : ℝ} (hv : v ∈ Set.Icc e K) : max e (min v K) = v := by
  rw [min_eq_left hv.2, max_eq_right hv.1]

/-- Nonnegativity of the tight Big-$M$ constant `M_j^1 = φ_j^∪(K_j)`. -/
theorem InverseSProblem.bigM1_nonneg (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    0 ≤ P.bigM1 j := by
  rw [P.bigM1_def, P.phiCup_def]
  exact hφ.convexExt_nonneg_of_ge ⟨hφ.z₀_le_K, le_rfl⟩

/-! ### 1. Supporting subgradient inequalities for convex `φ_j^∪` -/

section Subgradients

/-- Supporting subgradient predicate: `d` is a subgradient of `ψ` at `v` on `D` if the affine
tangent `ψ v + d * (z - v)` underestimates `ψ z` for all `z ∈ D`. -/
def IsConvexSubgrad (ψ : ℝ → ℝ) (D : Set ℝ) (v d : ℝ) : Prop :=
  ∀ z ∈ D, ψ v + d * (z - v) ≤ ψ z

lemma isConvexSubgrad_def (ψ : ℝ → ℝ) (D : Set ℝ) (v d : ℝ) :
    IsConvexSubgrad ψ D v d = ∀ z ∈ D, ψ v + d * (z - v) ≤ ψ z := by rfl

@[simp] lemma isConvexSubgrad_iff (ψ : ℝ → ℝ) (D : Set ℝ) (v d : ℝ) :
    IsConvexSubgrad ψ D v d ↔ ∀ z ∈ D, ψ v + d * (z - v) ≤ ψ z := by rfl

/-- Any derivative of a convex function at a point of its domain is a supporting subgradient over
the entire domain. -/
theorem isConvexSubgrad_of_hasDerivAt {ψ : ℝ → ℝ} {D : Set ℝ} {v d : ℝ}
    (hconv : ConvexOn ℝ D ψ) (hv : v ∈ D) (hderiv : HasDerivAt ψ d v) :
    IsConvexSubgrad ψ D v d := by
  intro z hz
  rcases lt_trichotomy z v with hlt | rfl | hgt
  · have hsl := hconv.slope_le_of_hasDerivAt hz hv hlt hderiv
    rw [slope_def_field] at hsl
    linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hsl]
  · simp
  · have hsl := hconv.le_slope_of_hasDerivAt hv hz hgt hderiv
    rw [slope_def_field] at hsl
    linarith [(le_div_iff₀ (sub_pos.mpr hgt)).mp hsl]

/-- Any derivative of the convex tangent extension `φ_j^∪` at `v ∈ [e_j, K_j]` yields a valid
supporting subgradient on `[e_j, K_j]`. -/
theorem InverseSProblem.isConvexSubgrad_phiCup_of_hasDerivAt (P : InverseSProblem ιI ιJ ιM ιN)
    (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {v d : ℝ} (hv : v ∈ Set.Icc (P.e j) (P.K j)) (hderiv : HasDerivAt (P.phiCup j) d v) :
    IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) v d :=
  isConvexSubgrad_of_hasDerivAt (phiCup_convexOn P j hφ) hv hderiv

/-- At any point `v ≤ z_j^0`, the right-hand derivative `dPlus` at `z_j^0` is unconditionally a
supporting subgradient of `φ_j^∪` on `[e_j, K_j]`. -/
theorem InverseSProblem.isConvexSubgrad_phiCup_left (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {v : ℝ} (hv : v ≤ P.z₀ j) :
    IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) v (P.dPlus j) := by
  intro z hz
  rw [P.phiCup_def, P.phiCup_def, convexExt_of_le (P.φ j) (P.z₀ j) (P.dPlus j) hv]
  have htan := tangent_le_convexExt hφ.strictConvexOn_right.convexOn hφ.hasDerivWithinAt_right hz
  linarith

end Subgradients

/-! ### 2. Outer-approximation linearized MILP `Mod-S^c-Linear` -/

section ModSCLinear

/-- Decision point of the outer-approximation MILP `Mod-S^c-Linear`, pairing an underlying
`Mod-S^c` point with binary complementary-slackness variables `u` and nonnegative outer-epigraph
variables `s` approximating `φ^∪(z)`. -/
@[ext]
structure ModSCLinearPoint (ιI ιJ ιN : Type*) where
  /-- Underlying `Mod-S^c` decision point `(x, y, z, l₀, l₁, w, p, ζ, α, β, γ, μ)`. -/
  toModSC : ModSCPoint ιI ιJ ιN
  /-- Binary variables `u` linearizing complementary slackness `μ · γ = 0`. -/
  u : ιJ → ℝ → ℝ
  /-- Nonnegative epigraph variables `s` outer-approximating `φ^∪(z)`. -/
  s : ιJ → ℝ

/-- Projection onto the complementary-slackness linearized CMIP variables `(toModSC, u)`. -/
def ModSCLinearPoint.toModSCLin (q : ModSCLinearPoint ιI ιJ ιN) : ModSCLinPoint ιI ιJ ιN :=
  ⟨q.toModSC, q.u⟩

/-- Projection onto the binary-indicator decision variables `(x, y, z, l₀, l₁)`. -/
def ModSCLinearPoint.toBinary (q : ModSCLinearPoint ιI ιJ ιN) : BinaryPoint ιI ιJ ιN :=
  q.toModSC.toBinary

/-- Projection onto the original decision variables `(x, y, z)`. -/
def ModSCLinearPoint.toOrig (q : ModSCLinearPoint ιI ιJ ιN) :
    Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) :=
  q.toModSC.toOrig

lemma ModSCLinearPoint.toModSCLin_def (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toModSCLin = ⟨q.toModSC, q.u⟩ := by rfl
lemma ModSCLinearPoint.toBinary_def (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toBinary = q.toModSC.toBinary := by rfl
lemma ModSCLinearPoint.toOrig_def (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toOrig = q.toModSC.toOrig := by rfl

@[simp] lemma ModSCLinearPoint.toModSCLin_toModSC (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toModSCLin.toModSC = q.toModSC := by rfl
@[simp] lemma ModSCLinearPoint.toModSCLin_u (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toModSCLin.u = q.u := by rfl
@[simp] lemma ModSCLinearPoint.toBinary_x (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toBinary.x = q.toModSC.x := by rw [toBinary_def, ModSCPoint.toBinary_x]
@[simp] lemma ModSCLinearPoint.toBinary_y (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toBinary.y = q.toModSC.y := by rw [toBinary_def, ModSCPoint.toBinary_y]
@[simp] lemma ModSCLinearPoint.toBinary_z (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toBinary.z = q.toModSC.z := by rw [toBinary_def, ModSCPoint.toBinary_z]
@[simp] lemma ModSCLinearPoint.toBinary_l₀ (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toBinary.l₀ = q.toModSC.l₀ := by rw [toBinary_def, ModSCPoint.toBinary_l₀]
@[simp] lemma ModSCLinearPoint.toBinary_l₁ (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toBinary.l₁ = q.toModSC.l₁ := by rw [toBinary_def, ModSCPoint.toBinary_l₁]
@[simp] lemma ModSCLinearPoint.toBinary_toOrig (q : ModSCLinearPoint ιI ιJ ιN) :
    q.toBinary.toOrig = q.toOrig := by
  rw [ModSCLinearPoint.toBinary_def, ModSCLinearPoint.toOrig_def, ModSCPoint.toBinary_toOrig]

/-- Base feasible domain of `Mod-S^c-Linear` prior to adding tangent cuts: combines binary region
feasibility, Big-$M$ linking for `(w, ζ)` and `(p, s)`, nonnegativity `0 ≤ s_j`, concave
inner-approximation epigraph and KKT stationarity, and linearized complementary slackness. -/
def InverseSProblem.modSCLinearBaseSet (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) : Set (ModSCLinearPoint ιI ιJ ιN) :=
  {q | q.toBinary ∈ P.binaryFeasible ∧
    (∀ j, BigMProdFeasible (M0 j) (q.toModSC.l₀ j) (q.toModSC.ζ j) (q.toModSC.w j) ∧
      BigMProdFeasible (M1 j) (q.toModSC.l₁ j) (q.s j) (q.toModSC.p j) ∧ 0 ≤ q.s j) ∧
    (∀ j, innerApproxObj (P.phiCap j) (S j) (q.toModSC.μ j) ≤ q.toModSC.ζ j) ∧
    ∀ j, innerApproxFeasible (S j) (q.toModSC.z j) (q.toModSC.μ j) ∧
      (∀ r ∈ S j, P.phiCap j r - q.toModSC.α j - q.toModSC.β j * r + q.toModSC.γ j r = 0) ∧
      IsCompSlackLinearized (S j) (M2 j) (M3 j) (q.toModSC.μ j) (q.toModSC.γ j) (q.u j)}

lemma InverseSProblem.modSCLinearBaseSet_def (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) :
    P.modSCLinearBaseSet S M0 M1 M2 M3 =
      {q | q.toBinary ∈ P.binaryFeasible ∧
        (∀ j, BigMProdFeasible (M0 j) (q.toModSC.l₀ j) (q.toModSC.ζ j) (q.toModSC.w j) ∧
          BigMProdFeasible (M1 j) (q.toModSC.l₁ j) (q.s j) (q.toModSC.p j) ∧ 0 ≤ q.s j) ∧
        (∀ j, innerApproxObj (P.phiCap j) (S j) (q.toModSC.μ j) ≤ q.toModSC.ζ j) ∧
        ∀ j, innerApproxFeasible (S j) (q.toModSC.z j) (q.toModSC.μ j) ∧
          (∀ r ∈ S j, P.phiCap j r - q.toModSC.α j - q.toModSC.β j * r + q.toModSC.γ j r = 0) ∧
          IsCompSlackLinearized (S j) (M2 j) (M3 j) (q.toModSC.μ j) (q.toModSC.γ j) (q.u j)} := by
  rfl

@[simp] lemma InverseSProblem.mem_modSCLinearBaseSet_iff (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) {q : ModSCLinearPoint ιI ιJ ιN} :
    q ∈ P.modSCLinearBaseSet S M0 M1 M2 M3 ↔
      q.toBinary ∈ P.binaryFeasible ∧
      (∀ j, BigMProdFeasible (M0 j) (q.toModSC.l₀ j) (q.toModSC.ζ j) (q.toModSC.w j) ∧
        BigMProdFeasible (M1 j) (q.toModSC.l₁ j) (q.s j) (q.toModSC.p j) ∧ 0 ≤ q.s j) ∧
      (∀ j, innerApproxObj (P.phiCap j) (S j) (q.toModSC.μ j) ≤ q.toModSC.ζ j) ∧
      ∀ j, innerApproxFeasible (S j) (q.toModSC.z j) (q.toModSC.μ j) ∧
        (∀ r ∈ S j, P.phiCap j r - q.toModSC.α j - q.toModSC.β j * r + q.toModSC.γ j r = 0) ∧
        IsCompSlackLinearized (S j) (M2 j) (M3 j) (q.toModSC.μ j) (q.toModSC.γ j) (q.u j) := by
  rfl

/-- Feasible set of `Mod-S^c-Linear` with tangent cuts at `H j` and slopes `slope j`. -/
def InverseSProblem.modSCLinearFeasible (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (H : ιJ → Set ℝ) (slope : ιJ → ℝ → ℝ) :
    Set (ModSCLinearPoint ιI ιJ ιN) :=
  {q ∈ P.modSCLinearBaseSet S M0 M1 M2 M3 |
    ∀ j, ∀ h ∈ H j, P.phiCup j h + slope j h * (q.toModSC.z j - h) ≤ q.s j}

lemma InverseSProblem.modSCLinearFeasible_def (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (H : ιJ → Set ℝ) (slope : ιJ → ℝ → ℝ) :
    P.modSCLinearFeasible S M0 M1 M2 M3 H slope =
      {q ∈ P.modSCLinearBaseSet S M0 M1 M2 M3 |
        ∀ j, ∀ h ∈ H j, P.phiCup j h + slope j h * (q.toModSC.z j - h) ≤ q.s j} := by rfl

@[simp] lemma InverseSProblem.mem_modSCLinearFeasible_iff (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (H : ιJ → Set ℝ) (slope : ιJ → ℝ → ℝ)
    {q : ModSCLinearPoint ιI ιJ ιN} :
    q ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope ↔
      q ∈ P.modSCLinearBaseSet S M0 M1 M2 M3 ∧
      ∀ j, ∀ h ∈ H j, P.phiCup j h + slope j h * (q.toModSC.z j - h) ≤ q.s j := by rfl

/-- Objective function `f(x, y) + ∑_j w_j + ∑_j p_j` of `Mod-S^c-Linear`. -/
def InverseSProblem.modSCLinearObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCLinearPoint ιI ιJ ιN) : ℝ :=
  P.f (q.toModSC.x, intVecCast q.toModSC.y) + ∑ j : ιJ, q.toModSC.w j + ∑ j : ιJ, q.toModSC.p j

lemma InverseSProblem.modSCLinearObj_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCLinearPoint ιI ιJ ιN) :
    P.modSCLinearObj q = P.f (q.toModSC.x, intVecCast q.toModSC.y) +
      ∑ j : ιJ, q.toModSC.w j + ∑ j : ιJ, q.toModSC.p j := by rfl

lemma InverseSProblem.modSCLinearObj_eq_modSCLinObj [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCLinearPoint ιI ιJ ιN) :
    P.modSCLinearObj q = P.modSCLinObj q.toModSCLin := by
  rw [P.modSCLinearObj_def, P.modSCLinObj_def, P.modSCObj_def,
    ModSCLinearPoint.toModSCLin_toModSC]

/-- Global optimality for the outer-approximation MILP `Mod-S^c-Linear`. -/
def InverseSProblem.IsModSCLinearOptimal [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (H : ιJ → Set ℝ) (slope : ιJ → ℝ → ℝ)
    (q : ModSCLinearPoint ιI ιJ ιN) : Prop :=
  q ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope ∧
    IsMinOn P.modSCLinearObj (P.modSCLinearFeasible S M0 M1 M2 M3 H slope) q

lemma InverseSProblem.isModSCLinearOptimal_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (H : ιJ → Set ℝ) (slope : ιJ → ℝ → ℝ)
    (q : ModSCLinearPoint ιI ιJ ιN) :
    P.IsModSCLinearOptimal S M0 M1 M2 M3 H slope q =
      (q ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope ∧
        IsMinOn P.modSCLinearObj (P.modSCLinearFeasible S M0 M1 M2 M3 H slope) q) := by rfl

@[simp] lemma InverseSProblem.isModSCLinearOptimal_iff [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN) (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ)
    (H : ιJ → Set ℝ) (slope : ιJ → ℝ → ℝ) (q : ModSCLinearPoint ιI ιJ ιN) :
    P.IsModSCLinearOptimal S M0 M1 M2 M3 H slope q ↔
      q ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope ∧
      ∀ q' ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope,
        P.modSCLinearObj q ≤ P.modSCLinearObj q' := by rfl

/-- Global optimality for the complementary-slackness linearized CMIP `Mod-S^c`. -/
def InverseSProblem.IsModSCLinOptimal [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (q : ModSCLinPoint ιI ιJ ιN) : Prop :=
  q ∈ P.modSCLinFeasible S M0 M1 M2 M3 ∧
    IsMinOn P.modSCLinObj (P.modSCLinFeasible S M0 M1 M2 M3) q

lemma InverseSProblem.isModSCLinOptimal_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (q : ModSCLinPoint ιI ιJ ιN) :
    P.IsModSCLinOptimal S M0 M1 M2 M3 q =
      (q ∈ P.modSCLinFeasible S M0 M1 M2 M3 ∧
        IsMinOn P.modSCLinObj (P.modSCLinFeasible S M0 M1 M2 M3) q) := by rfl

@[simp] lemma InverseSProblem.isModSCLinOptimal_iff [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (q : ModSCLinPoint ιI ιJ ιN) :
    P.IsModSCLinOptimal S M0 M1 M2 M3 q ↔
      q ∈ P.modSCLinFeasible S M0 M1 M2 M3 ∧
      ∀ q' ∈ P.modSCLinFeasible S M0 M1 M2 M3, P.modSCLinObj q ≤ P.modSCLinObj q' := by rfl

/-- At any optimal solution of `Mod-S^c-Linear` over grids `S j ⊆ [e_j, K_j]`, each concave
epigraph variable satisfies `w_j = l_{j0} · ζ_j`. -/
theorem InverseSProblem.isModSCLinearOptimal_w_eq_mul [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : ∀ j, (S j : Set ℝ) ⊆ Set.Icc (P.e j) (P.K j))
    {M0 M1 M2 M3 : ιJ → ℝ} {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    {q : ModSCLinearPoint ιI ιJ ιN}
    (hq : P.IsModSCLinearOptimal S M0 M1 M2 M3 H slope q) (j : ιJ) :
    q.toModSC.w j = q.toModSC.l₀ j * q.toModSC.ζ j := by
  have hmem := (P.mem_modSCLinearFeasible_iff S M0 M1 M2 M3 H slope).mp hq.1
  have hbase := (P.mem_modSCLinearBaseSet_iff S M0 M1 M2 M3).mp hmem.1
  have hbin := P.mem_binaryFeasible_iff.mp hbase.1
  simp only [ModSCLinearPoint.toBinary_l₀] at hbin
  have hζ_nn : ∀ k, 0 ≤ q.toModSC.ζ k := fun k ↦ by
    have hinner := hbase.2.2.1 k
    rw [innerApproxObj_def] at hinner
    exact (Finset.sum_nonneg fun r hr ↦
      mul_nonneg (((innerApproxFeasible_iff _ _ _).mp (hbase.2.2.2 k).1).1 r hr)
        (by rw [P.phiCap_def]; exact (hφ k).concaveExt_nonneg (hS k hr))).trans hinner
  let q' : ModSCLinearPoint ιI ιJ ιN :=
    ⟨⟨q.toModSC.x, q.toModSC.y, q.toModSC.z, q.toModSC.l₀, q.toModSC.l₁,
      fun k ↦ q.toModSC.l₀ k * q.toModSC.ζ k, q.toModSC.p, q.toModSC.ζ, q.toModSC.α,
      q.toModSC.β, q.toModSC.γ, q.toModSC.μ⟩, q.u, q.s⟩
  have hbin_eq : q'.toBinary = q.toBinary := by
    rw [ModSCLinearPoint.toBinary_def, ModSCLinearPoint.toBinary_def,
      ModSCPoint.toBinary_def, ModSCPoint.toBinary_def]
  have hq' : q' ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope := by
    refine ⟨?_, hmem.2⟩
    rw [P.mem_modSCLinearBaseSet_iff]
    refine ⟨hbin_eq ▸ hbase.1, fun k ↦ ⟨?_, (hbase.2.1 k).2⟩, hbase.2.2.1, hbase.2.2.2⟩
    have hw := (bigMProdFeasible_iff _ _ _ _).mp (hbase.2.1 k).1
    rcases (Optimization.isBinary_iff (q.toModSC.l₀ k)).mp (hbin.2.1 k).1 with hl0 | hl0
    · rw [bigMProdFeasible_iff]; simp only [q', hl0, zero_mul, mul_zero]
      exact ⟨le_rfl, le_rfl, by linarith [hw.1, hw.2.1, hw.2.2]⟩
    · rw [bigMProdFeasible_iff]; simp only [q', hl0, one_mul, mul_one]
      exact ⟨hζ_nn k, by linarith [hw.2.1, hw.2.2], by linarith⟩
  have hle : ∀ k : ιJ, q.toModSC.l₀ k * q.toModSC.ζ k ≤ q.toModSC.w k := fun k ↦
    bigMProdFeasible_ge_mul (hbin.2.1 k).1 (hbase.2.1 k).1
  have hopt : P.modSCLinearObj q ≤ P.modSCLinearObj q' := hq.2 hq'
  rw [P.modSCLinearObj_def, P.modSCLinearObj_def] at hopt
  have hsum_eq : ∑ k : ιJ, q.toModSC.l₀ k * q.toModSC.ζ k = ∑ k : ιJ, q.toModSC.w k :=
    le_antisymm (Finset.sum_le_sum fun k _ ↦ hle k) (by dsimp [q'] at hopt; linarith)
  exact ((Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hle k)).mp hsum_eq j (Finset.mem_univ j)).symm

end ModSCLinear

/-! ### 3. Canonical bridge to `PaperLib.Optimization.CuttingPlane.Kelley` -/

section KelleyBridge

/-- Exact convex epigraph constraint `φ_j^∪(z_j) - s_j ≤ 0` for the Kelley formulation. -/
noncomputable def InverseSProblem.cpExactCon (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (q : ModSCLinearPoint ιI ιJ ιN) : ℝ :=
  P.phiCup j (q.toModSC.z j) - q.s j

lemma InverseSProblem.cpExactCon_def (P : InverseSProblem ιI ιJ ιM ιN) :
    P.cpExactCon = fun j q ↦ P.phiCup j (q.toModSC.z j) - q.s j := by rfl

@[simp] lemma InverseSProblem.cpExactCon_apply (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (q : ModSCLinearPoint ιI ιJ ιN) :
    P.cpExactCon j q = P.phiCup j (q.toModSC.z j) - q.s j := by rfl

/-- Domain-clamped Kelley supporting-tangent cut generated at `q_h` for component `j`: agrees with
`φ_j^∪(z_j^h) + slope_j(z_j^h) · (z_j - z_j^h) - s_j` whenever `z_j^h ∈ [e_j, K_j]` and clamps
out-of-domain cut centers into `[e_j, K_j]`. -/
noncomputable def InverseSProblem.cpCut (P : InverseSProblem ιI ιJ ιM ιN) (slope : ιJ → ℝ → ℝ)
    (q_h : ModSCLinearPoint ιI ιJ ιN) (j : ιJ) (q : ModSCLinearPoint ιI ιJ ιN) : ℝ :=
  let v := max (P.e j) (min (q_h.toModSC.z j) (P.K j))
  P.phiCup j v + slope j v * (q.toModSC.z j - v) - q.s j

lemma InverseSProblem.cpCut_def (P : InverseSProblem ιI ιJ ιM ιN) (slope : ιJ → ℝ → ℝ) :
    P.cpCut slope = fun q_h j q ↦
      let v := max (P.e j) (min (q_h.toModSC.z j) (P.K j))
      P.phiCup j v + slope j v * (q.toModSC.z j - v) - q.s j := by rfl

/-- On any cut center with `q_h.toModSC.z j ∈ [e_j, K_j]`, `cpCut` evaluates to the exact affine
supporting tangent `φ_j^∪(z_j^h) + slope_j(z_j^h) · (z_j - z_j^h) - s_j`. -/
lemma InverseSProblem.cpCut_eq_of_mem_Icc (P : InverseSProblem ιI ιJ ιM ιN) (slope : ιJ → ℝ → ℝ)
    {q_h : ModSCLinearPoint ιI ιJ ιN} {j : ιJ} (hv : q_h.toModSC.z j ∈ Set.Icc (P.e j) (P.K j))
    (q : ModSCLinearPoint ιI ιJ ιN) :
    P.cpCut slope q_h j q =
      P.phiCup j (q_h.toModSC.z j) +
        slope j (q_h.toModSC.z j) * (q.toModSC.z j - q_h.toModSC.z j) - q.s j := by
  rw [P.cpCut_def]; dsimp only; rw [clamp_eq_self hv]

/-- Validity of `cpCut` as a canonical `Optimization.IsKelleyCutFamily` for `cpExactCon` over
`modSCLinearBaseSet` whenever `slope j` supplies supporting subgradients of `φ_j^∪` on
`[e_j, K_j]`. -/
theorem InverseSProblem.isKelleyCutFamily_cpCut (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M1 M2 M3 : ιJ → ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ v ∈ Set.Icc (P.e j) (P.K j),
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) v (slope j v)) :
    Optimization.IsKelleyCutFamily (P.modSCLinearBaseSet S M0 M1 M2 M3)
      P.cpExactCon (P.cpCut slope) := by
  refine ⟨fun q_h q hq j ↦ ?_, fun q_h hq_h j ↦ ?_⟩
  · have hqz := modSC_z_mem_Icc ((P.mem_modSCLinearBaseSet_iff S M0 M1 M2 M3).mp hq).1 j
    have hv := clamp_mem_Icc (v := q_h.toModSC.z j) (hφ j).e_le_K
    have hineq := hSub j _ hv (q.toModSC.z j) hqz
    rw [P.cpCut_def, P.cpExactCon_apply]; dsimp only; linarith
  · have hqz := modSC_z_mem_Icc ((P.mem_modSCLinearBaseSet_iff S M0 M1 M2 M3).mp hq_h).1 j
    rw [P.cpCut_eq_of_mem_Icc slope hqz, P.cpExactCon_apply]; ring

/-- For any set `F` of cut centers whose `z`-coordinates lie in `[e_j, K_j]`, the canonical
`Optimization.kelleyRelaxedSet` equals `P.modSCLinearFeasible` with tangent-point sets
`H j = (fun r ↦ r.toModSC.z j) '' F`. -/
theorem InverseSProblem.kelleyRelaxedSet_eq_modSCLinearFeasible (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (slope : ιJ → ℝ → ℝ)
    {F : Set (ModSCLinearPoint ιI ιJ ιN)}
    (hF : ∀ r ∈ F, ∀ j, r.toModSC.z j ∈ Set.Icc (P.e j) (P.K j)) :
    Optimization.kelleyRelaxedSet (P.modSCLinearBaseSet S M0 M1 M2 M3) (P.cpCut slope) F =
      P.modSCLinearFeasible S M0 M1 M2 M3 (fun j ↦ (fun r ↦ r.toModSC.z j) '' F) slope := by
  ext q
  simp only [Optimization.mem_kelleyRelaxedSet_iff, P.mem_modSCLinearFeasible_iff]
  refine ⟨fun ⟨hq, hcuts⟩ ↦ ⟨hq, fun j h hh ↦ ?_⟩, fun ⟨hq, hcuts⟩ ↦ ⟨hq, fun r hrF j ↦ ?_⟩⟩
  · rcases hh with ⟨r, hrF, rfl⟩
    have hle := hcuts r hrF j
    rw [P.cpCut_eq_of_mem_Icc slope (hF r hrF j)] at hle; linarith
  · rw [P.cpCut_eq_of_mem_Icc slope (hF r hrF j)]
    linarith [hcuts j (r.toModSC.z j) ⟨r, hrF, rfl⟩]

/-- Every point of `Optimization.kelleyExactSet` projects to `modSCLinFeasible`. -/
theorem InverseSProblem.toModSCLin_mem_modSCLinFeasible_of_mem_kelleyExactSet
    (P : InverseSProblem ιI ιJ ιM ιN) {S : ιJ → Finset ℝ} {M0 M1 M2 M3 : ιJ → ℝ}
    {q : ModSCLinearPoint ιI ιJ ιN}
    (hq : q ∈ Optimization.kelleyExactSet (P.modSCLinearBaseSet S M0 M1 M2 M3) P.cpExactCon) :
    q.toModSCLin ∈ P.modSCLinFeasible S M0 M1 M2 M3 := by
  have hbase := (P.mem_modSCLinearBaseSet_iff S M0 M1 M2 M3).mp hq.1
  rw [P.mem_modSCLinFeasible_iff]
  refine ⟨hbase.1, fun j ↦ ⟨(hbase.2.1 j).1, ?_⟩, hbase.2.2.1, hbase.2.2.2⟩
  have hcon : P.phiCup j (q.toModSC.z j) - q.s j ≤ 0 := hq.2 j
  have hp := (bigMProdFeasible_iff _ _ _ _).mp (hbase.2.1 j).2.1
  rw [bigMProdFeasible_iff]
  simp only [ModSCLinearPoint.toModSCLin_toModSC]
  exact ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩

/-- Every feasible point of `modSCLinFeasible` lifts via `s_j = max 0 (φ_j^∪(z_j))` into
`Optimization.kelleyExactSet` with identical projection whenever `0 ≤ M1 j`. -/
theorem InverseSProblem.exists_kelleyExactSet_lift_of_modSCLin (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M1 M2 M3 : ιJ → ℝ} (hM1 : ∀ j, 0 ≤ M1 j)
    {q : ModSCLinPoint ιI ιJ ιN} (hq : q ∈ P.modSCLinFeasible S M0 M1 M2 M3) :
    ∃ q' ∈ Optimization.kelleyExactSet (P.modSCLinearBaseSet S M0 M1 M2 M3) P.cpExactCon,
      q'.toModSCLin = q ∧ ∀ j, q'.s j = max 0 (P.phiCup j (q.toModSC.z j)) := by
  have hmem := (P.mem_modSCLinFeasible_iff S M0 M1 M2 M3).mp hq
  have hbin := P.mem_binaryFeasible_iff.mp hmem.1
  simp only [ModSCPoint.toBinary_l₁, ModSCPoint.toBinary_z] at hbin
  let q' : ModSCLinearPoint ιI ιJ ιN :=
    ⟨q.toModSC, q.u, fun j ↦ max 0 (P.phiCup j (q.toModSC.z j))⟩
  refine ⟨q', ⟨?_, fun j ↦ ?_⟩, rfl, fun _ ↦ rfl⟩
  · rw [P.mem_modSCLinearBaseSet_iff]
    refine ⟨hmem.1, fun j ↦ ⟨(hmem.2.1 j).1, ?_, le_max_left 0 _⟩, hmem.2.2.1, hmem.2.2.2⟩
    have hp := (bigMProdFeasible_iff _ _ _ _).mp (hmem.2.1 j).2
    rw [bigMProdFeasible_iff]
    refine ⟨hp.1, hp.2.1, ?_⟩
    dsimp only [q']
    rcases (Optimization.isBinary_iff (q.toModSC.l₁ j)).mp (hbin.2.1 j).2 with hl1 | hl1
    · rw [hl1, mul_zero] at hp ⊢
      rcases le_total 0 (P.phiCup j (q.toModSC.z j)) with hnn | hnp
      · rw [max_eq_right hnn]; linarith [hp.2.2]
      · rw [max_eq_left hnp]; linarith [hp.1, hM1 j]
    · have hz_Icc := modSC_z_mem_Icc hmem.1 j
      have hz_ge : P.z₀ j ≤ q.toModSC.z j := by simpa [hl1] using (hbin.2.2.2 j).1
      have hcup_nn : 0 ≤ P.phiCup j (q.toModSC.z j) := by
        rw [P.phiCup_def]; exact (hφ j).convexExt_nonneg_of_ge ⟨hz_ge, hz_Icc.2⟩
      rw [max_eq_right hcup_nn]; exact hp.2.2
  · rw [P.cpExactCon_apply]; dsimp only [q']
    linarith [le_max_right (0 : ℝ) (P.phiCup j (q.toModSC.z j))]

/-- Exact equivalence between `Optimization.kelleyExactSet` and `P.modSCLinFeasible`: projecting
via `toModSCLin` recovers `P.modSCLinFeasible` identically and preserves the feasible objective
image whenever `0 ≤ M1 j`. -/
theorem InverseSProblem.kelleyExactSet_equiv_modSCLinFeasible [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (hM1 : ∀ j, 0 ≤ M1 j) :
    ModSCLinearPoint.toModSCLin ''
        Optimization.kelleyExactSet (P.modSCLinearBaseSet S M0 M1 M2 M3) P.cpExactCon =
      P.modSCLinFeasible S M0 M1 M2 M3 ∧
    P.modSCLinearObj ''
        Optimization.kelleyExactSet (P.modSCLinearBaseSet S M0 M1 M2 M3) P.cpExactCon =
      P.modSCLinObj '' P.modSCLinFeasible S M0 M1 M2 M3 := by
  refine ⟨?_, ?_⟩
  · ext q
    exact ⟨fun ⟨q', hq', h⟩ ↦ h ▸ P.toModSCLin_mem_modSCLinFeasible_of_mem_kelleyExactSet hq',
      fun hq ↦ let ⟨q', hq', hproj, _⟩ := P.exists_kelleyExactSet_lift_of_modSCLin hφ hM1 hq
        ⟨q', hq', hproj⟩⟩
  · ext v
    refine ⟨fun ⟨q', hq', h⟩ ↦ ⟨q'.toModSCLin,
        P.toModSCLin_mem_modSCLinFeasible_of_mem_kelleyExactSet hq',
        (P.modSCLinearObj_eq_modSCLinObj q').symm.trans h⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    obtain ⟨q', hq', hproj, _⟩ := P.exists_kelleyExactSet_lift_of_modSCLin hφ hM1 hq
    exact ⟨q', hq', by rw [P.modSCLinearObj_eq_modSCLinObj, hproj]⟩

end KelleyBridge

/-! ### 4. Cutting-plane algorithm: bounds, monotonicity, and exact termination -/

section CuttingPlaneAlgorithm

/-- Cutting-plane lower bound `LB_C = f(x, y) + ∑_j w_j + ∑_j p_j` for `Mod-S^c-Linear`. -/
def InverseSProblem.cpLowerBound [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCLinearPoint ιI ιJ ιN) : ℝ :=
  P.modSCLinearObj q

/-- Cutting-plane upper bound `UB_C = f(x, y) + ∑_j w_j + ∑_j l_{j1} · φ_j^∪(z_j)`. -/
noncomputable def InverseSProblem.cpUpperBound [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCLinearPoint ιI ιJ ιN) : ℝ :=
  P.f (q.toModSC.x, intVecCast q.toModSC.y) +
    ∑ j : ιJ, q.toModSC.w j + ∑ j : ιJ, q.toModSC.l₁ j * P.phiCup j (q.toModSC.z j)

lemma InverseSProblem.cpLowerBound_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCLinearPoint ιI ιJ ιN) : P.cpLowerBound q = P.modSCLinearObj q := by rfl

lemma InverseSProblem.cpUpperBound_def [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (q : ModSCLinearPoint ιI ιJ ιN) :
    P.cpUpperBound q = P.f (q.toModSC.x, intVecCast q.toModSC.y) +
      ∑ j : ιJ, q.toModSC.w j + ∑ j : ιJ, q.toModSC.l₁ j * P.phiCup j (q.toModSC.z j) := by rfl

/-- At an optimal solution of `Mod-S^c-Linear`, `cpLowerBound` and `cpUpperBound` agree with the
forms written in terms of `∑_j l_{j0} · ζ_j`. -/
theorem InverseSProblem.cpBounds_eq_zeta_form [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : ∀ j, (S j : Set ℝ) ⊆ Set.Icc (P.e j) (P.K j))
    {M0 M1 M2 M3 : ιJ → ℝ} {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    {q : ModSCLinearPoint ιI ιJ ιN}
    (hq : P.IsModSCLinearOptimal S M0 M1 M2 M3 H slope q) :
    P.cpLowerBound q = P.f (q.toModSC.x, intVecCast q.toModSC.y) +
        ∑ j : ιJ, q.toModSC.l₀ j * q.toModSC.ζ j + ∑ j : ιJ, q.toModSC.p j ∧
    P.cpUpperBound q = P.f (q.toModSC.x, intVecCast q.toModSC.y) +
        ∑ j : ιJ, q.toModSC.l₀ j * q.toModSC.ζ j +
        ∑ j : ιJ, q.toModSC.l₁ j * P.phiCup j (q.toModSC.z j) := by
  have hw : ∑ j : ιJ, q.toModSC.w j = ∑ j : ιJ, q.toModSC.l₀ j * q.toModSC.ζ j :=
    Finset.sum_congr rfl fun j _ ↦ P.isModSCLinearOptimal_w_eq_mul hφ hS hq j
  exact ⟨by rw [P.cpLowerBound_def, P.modSCLinearObj_def, hw], by rw [P.cpUpperBound_def, hw]⟩

/-- Every feasible point of `modSCLinFeasible` lifts to a feasible point of `Mod-S^c-Linear` with
identical projection and objective value under valid supporting subgradient cuts. -/
theorem InverseSProblem.exists_modSCLinear_lift_of_modSCLin [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ h ∈ H j,
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) h (slope j h))
    {q : ModSCLinPoint ιI ιJ ιN} (hq : q ∈ P.modSCLinFeasible S M0 P.bigM1 M2 M3) :
    ∃ q' ∈ P.modSCLinearFeasible S M0 P.bigM1 M2 M3 H slope,
      q'.toModSCLin = q ∧ P.modSCLinearObj q' = P.modSCLinObj q := by
  obtain ⟨q', hq', hproj, _⟩ :=
    P.exists_kelleyExactSet_lift_of_modSCLin hφ (fun j ↦ P.bigM1_nonneg j (hφ j)) hq
  refine ⟨q', ⟨hq'.1, fun j h hh ↦ ?_⟩, hproj, by rw [P.modSCLinearObj_eq_modSCLinObj, hproj]⟩
  have hqz := modSC_z_mem_Icc ((P.mem_modSCLinearBaseSet_iff S M0 P.bigM1 M2 M3).mp hq'.1).1 j
  have hcon : P.phiCup j (q'.toModSC.z j) - q'.s j ≤ 0 := hq'.2 j
  linarith [hSub j h hh (q'.toModSC.z j) hqz]

/-- Relaxation lower-bound property of `Mod-S^c-Linear`: any optimal solution `qStar` of
`Mod-S^c-Linear` lower-bounds the objective of every feasible point of `Mod-S^c`. -/
theorem InverseSProblem.modSCLinear_relaxation_lower_bound [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ h ∈ H j,
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) h (slope j h))
    {qStar : ModSCLinearPoint ιI ιJ ιN}
    (hqStar : P.IsModSCLinearOptimal S M0 P.bigM1 M2 M3 H slope qStar)
    {q : ModSCLinPoint ιI ιJ ιN} (hq : q ∈ P.modSCLinFeasible S M0 P.bigM1 M2 M3) :
    P.cpLowerBound qStar ≤ P.modSCLinObj q := by
  obtain ⟨q', hq', _, hobj⟩ := P.exists_modSCLinear_lift_of_modSCLin hφ hSub hq
  rw [P.cpLowerBound_def, ← hobj]; exact hqStar.2 hq'

/-- Upper-bound feasibility from any base-feasible point of `Mod-S^c-Linear`: replacing `p_j` by
`l_{j1} · φ_j^∪(z_j)` yields a feasible point of `Mod-S^c` with objective `cpUpperBound P q`. -/
theorem InverseSProblem.modSCLinear_upper_bound_feasible [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {q : ModSCLinearPoint ιI ιJ ιN}
    (hq : q ∈ P.modSCLinearBaseSet S M0 P.bigM1 M2 M3) :
    ∃ qUB ∈ P.modSCLinFeasible S M0 P.bigM1 M2 M3,
      qUB.toModSC.toBinary = q.toBinary ∧
      (∀ j, qUB.toModSC.p j = q.toModSC.l₁ j * P.phiCup j (q.toModSC.z j)) ∧
      P.modSCLinObj qUB = P.cpUpperBound q := by
  have hbase := (P.mem_modSCLinearBaseSet_iff S M0 P.bigM1 M2 M3).mp hq
  have hbin := P.mem_binaryFeasible_iff.mp hbase.1
  simp only [ModSCLinearPoint.toBinary_l₁, ModSCLinearPoint.toBinary_z] at hbin
  let qUB : ModSCLinPoint ιI ιJ ιN :=
    ⟨⟨q.toModSC.x, q.toModSC.y, q.toModSC.z, q.toModSC.l₀, q.toModSC.l₁, q.toModSC.w,
      fun j ↦ q.toModSC.l₁ j * P.phiCup j (q.toModSC.z j), q.toModSC.ζ, q.toModSC.α,
      q.toModSC.β, q.toModSC.γ, q.toModSC.μ⟩, q.u⟩
  have hbin_eq : qUB.toModSC.toBinary = q.toBinary := by
    rw [ModSCLinearPoint.toBinary_def, ModSCPoint.toBinary_def, ModSCPoint.toBinary_def]
  have hobj : P.modSCLinObj qUB = P.cpUpperBound q := by
    rw [P.modSCLinObj_def, P.modSCObj_def, P.cpUpperBound_def]
  refine ⟨qUB, ?_, hbin_eq, fun _ ↦ rfl, hobj⟩
  rw [P.mem_modSCLinFeasible_iff]
  refine ⟨hbin_eq ▸ hbase.1, fun j ↦ ⟨(hbase.2.1 j).1, ?_⟩, hbase.2.2.1, hbase.2.2.2⟩
  exact (P.theorem_1_bigM1_acceptable j (hφ j)).2.2.1 (q.toModSC.l₁ j) (q.toModSC.z j)
    (hbin.2.1 j).2 (modSC_z_mem_Icc hbase.1 j)
    (fun h1 ↦ by simpa [h1] using (hbin.2.2.2 j).1)

/-- At any optimal solution of `Mod-S^c-Linear`, `LB_C ≤ UB_C`. -/
theorem InverseSProblem.cpLowerBound_le_cpUpperBound [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ h ∈ H j,
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) h (slope j h))
    {q : ModSCLinearPoint ιI ιJ ιN}
    (hq : P.IsModSCLinearOptimal S M0 P.bigM1 M2 M3 H slope q) :
    P.cpLowerBound q ≤ P.cpUpperBound q := by
  obtain ⟨qUB, hqUB, _, _, hobj⟩ := P.modSCLinear_upper_bound_feasible hφ hq.1.1
  rw [← hobj]; exact P.modSCLinear_relaxation_lower_bound hφ hSub hq hqUB

/-- Along any Kelley cutting-plane sequence for `Mod-S^c-Linear`, `LB_C ≤ UB_C` at every step. -/
theorem InverseSProblem.cpLowerBound_le_cpUpperBound_of_isKelleySeq [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ v ∈ Set.Icc (P.e j) (P.K j),
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) v (slope j v))
    {F : ℕ → Set (ModSCLinearPoint ιI ιJ ιN)} {seq : ℕ → ModSCLinearPoint ιI ιJ ιN}
    (hSeq : Optimization.IsKelleySeq (P.modSCLinearBaseSet S M0 P.bigM1 M2 M3)
      P.modSCLinearObj (P.cpCut slope) F seq) (t : ℕ) :
    P.cpLowerBound (seq t) ≤ P.cpUpperBound (seq t) := by
  have hCut := P.isKelleyCutFamily_cpCut hφ (S := S) (M0 := M0) (M1 := P.bigM1)
    (M2 := M2) (M3 := M3) hSub
  obtain ⟨qUB, hqUB, _, _, hobj⟩ := P.modSCLinear_upper_bound_feasible hφ (hSeq.mem_domain t)
  obtain ⟨q', hq', hproj, _⟩ :=
    P.exists_kelleyExactSet_lift_of_modSCLin hφ (fun j ↦ P.bigM1_nonneg j (hφ j)) hqUB
  calc P.cpLowerBound (seq t) = P.modSCLinearObj (seq t) := rfl
    _ ≤ P.modSCLinearObj q' := hSeq.obj_le_of_mem_exact hCut t hq'
    _ = P.modSCLinObj qUB := by rw [P.modSCLinearObj_eq_modSCLinObj, hproj]
    _ = P.cpUpperBound (seq t) := hobj

/-- Monotonicity of cutting-plane lower bounds along any Kelley trajectory of `Mod-S^c-Linear`. -/
theorem InverseSProblem.cuttingPlane_monotone_lb [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN) {S : ιJ → Finset ℝ} {M0 M1 M2 M3 : ιJ → ℝ}
    {slope : ιJ → ℝ → ℝ} {F : ℕ → Set (ModSCLinearPoint ιI ιJ ιN)}
    {seq : ℕ → ModSCLinearPoint ιI ιJ ιN}
    (hSeq : Optimization.IsKelleySeq (P.modSCLinearBaseSet S M0 M1 M2 M3)
      P.modSCLinearObj (P.cpCut slope) F seq) :
    Monotone (fun t ↦ P.cpLowerBound (seq t)) :=
  hSeq.monotone_obj

/-- Exact termination when every `(seq k).toModSC.z j` appears among the `z`-projections of `F k`:
`LB_C = UB_C` and `(seq k).toModSCLin` is globally optimal for `Mod-S^c`. -/
theorem InverseSProblem.cuttingPlane_exact_of_z_mem [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ v ∈ Set.Icc (P.e j) (P.K j),
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) v (slope j v))
    {F : ℕ → Set (ModSCLinearPoint ιI ιJ ιN)} {seq : ℕ → ModSCLinearPoint ιI ιJ ιN}
    (hSeq : Optimization.IsKelleySeq (P.modSCLinearBaseSet S M0 P.bigM1 M2 M3)
      P.modSCLinearObj (P.cpCut slope) F seq)
    {k : ℕ} (hz : ∀ j, (seq k).toModSC.z j ∈ (fun r ↦ r.toModSC.z j) '' F k) :
    P.cpLowerBound (seq k) = P.cpUpperBound (seq k) ∧
      P.IsModSCLinOptimal S M0 P.bigM1 M2 M3 (seq k).toModSCLin := by
  have hCut := P.isKelleyCutFamily_cpCut hφ (S := S) (M0 := M0) (M1 := P.bigM1)
    (M2 := M2) (M3 := M3) hSub
  have hBase := hSeq.mem_domain k
  have hExact : seq k ∈ Optimization.kelleyExactSet
      (P.modSCLinearBaseSet S M0 P.bigM1 M2 M3) P.cpExactCon := by
    refine ⟨hBase, fun j ↦ ?_⟩
    rcases hz j with ⟨r, hrF, hrz⟩
    dsimp only at hrz
    have hqz := modSC_z_mem_Icc ((P.mem_modSCLinearBaseSet_iff S M0 P.bigM1 M2 M3).mp hBase).1 j
    have hle := (hSeq.mem_relaxed k).2 r hrF j
    rw [P.cpCut_eq_of_mem_Icc slope (hrz.symm ▸ hqz), hrz] at hle
    rw [P.cpExactCon_apply]; linarith
  have hLinOpt : P.IsModSCLinOptimal S M0 P.bigM1 M2 M3 (seq k).toModSCLin := by
    refine ⟨P.toModSCLin_mem_modSCLinFeasible_of_mem_kelleyExactSet hExact, fun r hr ↦ ?_⟩
    obtain ⟨r', hr', hproj, _⟩ :=
      P.exists_kelleyExactSet_lift_of_modSCLin hφ (fun j ↦ P.bigM1_nonneg j (hφ j)) hr
    calc P.modSCLinObj (seq k).toModSCLin = P.modSCLinearObj (seq k) :=
          (P.modSCLinearObj_eq_modSCLinObj (seq k)).symm
      _ ≤ P.modSCLinearObj r' := hSeq.obj_le_of_mem_exact hCut k hr'
      _ = P.modSCLinObj r := by rw [P.modSCLinearObj_eq_modSCLinObj, hproj]
  refine ⟨le_antisymm (P.cpLowerBound_le_cpUpperBound_of_isKelleySeq hφ hSub hSeq k) ?_, hLinOpt⟩
  have hbm := (P.mem_modSCLinearBaseSet_iff S M0 P.bigM1 M2 M3).mp hBase
  have hbin := P.mem_binaryFeasible_iff.mp hbm.1
  simp only [ModSCLinearPoint.toBinary_l₁] at hbin
  rw [P.cpUpperBound_def, P.cpLowerBound_def, P.modSCLinearObj_def]
  have hsum : ∑ j : ιJ, (seq k).toModSC.l₁ j * P.phiCup j ((seq k).toModSC.z j) ≤
      ∑ j : ιJ, (seq k).toModSC.p j :=
    Finset.sum_le_sum fun j _ ↦ by
      have hcon : P.phiCup j ((seq k).toModSC.z j) ≤ (seq k).s j := by
        have h := hExact.2 j; rw [P.cpExactCon_apply] at h; linarith
      exact (mul_le_mul_of_nonneg_left hcon (hbin.2.1 j).2.nonneg).trans
        (bigMProdFeasible_ge_mul (hbin.2.1 j).2 (hbm.2.1 j).2.1)
  linarith

/-- Exact termination on the accumulated cut sequence `Optimization.kelleyCutSeq F₀ seq`: if two
consecutive iterates share the same `z`-vector (in particular if `seq (t + 1) = seq t`), then
`LB_C = UB_C` at iteration `t + 1` and `(seq (t + 1)).toModSCLin` is globally optimal for
`Mod-S^c`. -/
theorem InverseSProblem.cuttingPlane_exact_of_repeat [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ v ∈ Set.Icc (P.e j) (P.K j),
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) v (slope j v))
    {F₀ : Set (ModSCLinearPoint ιI ιJ ιN)} {seq : ℕ → ModSCLinearPoint ιI ιJ ιN}
    (hSeq : Optimization.IsKelleySeq (P.modSCLinearBaseSet S M0 P.bigM1 M2 M3)
      P.modSCLinearObj (P.cpCut slope) (Optimization.kelleyCutSeq F₀ seq) seq)
    {t : ℕ} (hz : (seq (t + 1)).toModSC.z = (seq t).toModSC.z) :
    P.cpLowerBound (seq (t + 1)) = P.cpUpperBound (seq (t + 1)) ∧
      P.IsModSCLinOptimal S M0 P.bigM1 M2 M3 (seq (t + 1)).toModSCLin :=
  P.cuttingPlane_exact_of_z_mem hφ hSub hSeq fun j ↦
    ⟨seq t, hSeq.mem_cuts_succ t, congrFun hz.symm j⟩

end CuttingPlaneAlgorithm

end Papers.arxiv_2307_13781

end
