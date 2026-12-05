module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Mehmet
   Güner, "Hyperbolic Spinor Representations of Non-Null Framed Curves", arXiv:2311.17418 (v1),
   https://arxiv.org/abs/2311.17418. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.ParallelFrame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Minkowski 3-Space Geometry and Hyperbolic Spinor Algebra

Minkowski 3-space ($\mathbb{R}_1^3$) geometry, hyperbolic numbers (`SplitComplex ℝ`), Euler formula,
coordinatewise calculus, spinors, $\mathrm{SU}(2, \mathbb{H})$, Pauli triads, two-to-one
correspondence, and spinor reconstruction on $\Delta_1$ for `arXiv:2311.17418v1` (§2 & §2.1,
Eqs. (1)–(9)), formalized under standard Lean axioms.

## Source correspondence & errata

- Source: `sn-article.tex` (`arXiv:2311.17418v1`), Section 2 & §2.1
  (lines 175–302, Eqs. (1)–(9)).
- Erratum: for Eq. (3)'s `printedPauli`, $\eta^t \sigma \eta$ is isotropic for $(+, -, +)$ rather
  than $(-, +, +)$ (`printedPauli_minkowski3_counterexample`); `minkowski3Pauli := (σ₂, σ₁, -σ₃)`
  gives genuine $\mathbb{R}_1^3$ triads with $a \times b = c$.
-/

@[expose] public section

open scoped BigOperators Matrix
open TauCeti.Manifold

namespace Papers.arxiv_2311_17418

/-! ### 1. Minkowski 3-Space `ℝ₁³` -/

section Minkowski3

/-- Causal sign vector `![-1, 1, 1]` on `Fin 3` representing signature `(-, +, +)`. -/
def minkowski3Sign : Fin 3 → ℝ := PseudoEuclidean.singleTimelikeSign 0
lemma minkowski3Sign_def : minkowski3Sign = PseudoEuclidean.singleTimelikeSign 0 := rfl
@[simp, grind =] lemma minkowski3Sign_zero : minkowski3Sign 0 = -1 := rfl
@[simp, grind =] lemma minkowski3Sign_one : minkowski3Sign 1 = 1 := rfl
@[simp, grind =] lemma minkowski3Sign_two : minkowski3Sign 2 = 1 := rfl
lemma minkowski3Sign_eq_vec : minkowski3Sign = ![-1, 1, 1] := by ext i; fin_cases i <;> rfl
lemma isCausalSignVec_minkowski3Sign : PseudoEuclidean.IsCausalSignVec minkowski3Sign :=
  PseudoEuclidean.isCausalSignVec_singleTimelikeSign 0
lemma prod_minkowski3Sign : ∏ i : Fin 3, minkowski3Sign i = -1 :=
  PseudoEuclidean.prod_singleTimelikeSign 0
lemma mul_minkowski3Sign : minkowski3Sign 0 * minkowski3Sign 1 * minkowski3Sign 2 = -1 := by
  norm_num

/-- Lorentzian bilinear form on `Fin 3 → ℝ` of signature `(-, +, +)`. -/
def minkowski3Bilin : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  PseudoEuclidean.signedBilinForm minkowski3Sign
lemma minkowski3Bilin_def : minkowski3Bilin = PseudoEuclidean.signedBilinForm minkowski3Sign := rfl
lemma isSymm_minkowski3Bilin : minkowski3Bilin.IsSymm :=
  PseudoEuclidean.isSymm_signedBilinForm minkowski3Sign
lemma nondegenerate_minkowski3Bilin : minkowski3Bilin.Nondegenerate :=
  PseudoEuclidean.nondegenerate_signedBilinForm isCausalSignVec_minkowski3Sign
lemma bijective_minkowski3Bilin : Function.Bijective minkowski3Bilin :=
  PseudoEuclidean.bijective_signedBilinForm isCausalSignVec_minkowski3Sign

/-- Lorentzian inner product `-u 0 * v 0 + u 1 * v 1 + u 2 * v 2` in `ℝ₁³`. -/
def minkowski3Inner (u v : Fin 3 → ℝ) : ℝ := PseudoEuclidean.signedInner minkowski3Sign u v
lemma minkowski3Inner_def (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = PseudoEuclidean.signedInner minkowski3Sign u v := rfl
@[simp, grind =] lemma minkowski3Inner_apply (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [minkowski3Inner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  simp only [minkowski3Sign_zero, minkowski3Sign_one, minkowski3Sign_two]; ring
lemma minkowski3Inner_comm (u v : Fin 3 → ℝ) : minkowski3Inner u v = minkowski3Inner v u :=
  PseudoEuclidean.signedInner_comm minkowski3Sign u v
lemma minkowski3Inner_zero_left (v : Fin 3 → ℝ) : minkowski3Inner 0 v = 0 :=
  PseudoEuclidean.signedInner_zero_left minkowski3Sign v
lemma minkowski3Inner_zero_right (u : Fin 3 → ℝ) : minkowski3Inner u 0 = 0 :=
  PseudoEuclidean.signedInner_zero_right minkowski3Sign u
lemma minkowski3Inner_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    minkowski3Inner (u₁ + u₂) v = minkowski3Inner u₁ v + minkowski3Inner u₂ v :=
  PseudoEuclidean.signedInner_add_left minkowski3Sign u₁ u₂ v
lemma minkowski3Inner_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    minkowski3Inner u (v₁ + v₂) = minkowski3Inner u v₁ + minkowski3Inner u v₂ :=
  PseudoEuclidean.signedInner_add_right minkowski3Sign u v₁ v₂
lemma minkowski3Inner_sub_left (u₁ u₂ v : Fin 3 → ℝ) :
    minkowski3Inner (u₁ - u₂) v = minkowski3Inner u₁ v - minkowski3Inner u₂ v :=
  PseudoEuclidean.signedInner_sub_left minkowski3Sign u₁ u₂ v
lemma minkowski3Inner_sub_right (u v₁ v₂ : Fin 3 → ℝ) :
    minkowski3Inner u (v₁ - v₂) = minkowski3Inner u v₁ - minkowski3Inner u v₂ :=
  PseudoEuclidean.signedInner_sub_right minkowski3Sign u v₁ v₂
lemma minkowski3Inner_neg_left (u v : Fin 3 → ℝ) : minkowski3Inner (-u) v = -minkowski3Inner u v :=
  PseudoEuclidean.signedInner_neg_left minkowski3Sign u v
lemma minkowski3Inner_neg_right (u v : Fin 3 → ℝ) : minkowski3Inner u (-v) = -minkowski3Inner u v :=
  PseudoEuclidean.signedInner_neg_right minkowski3Sign u v
lemma minkowski3Inner_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Inner (c • u) v = c * minkowski3Inner u v :=
  PseudoEuclidean.signedInner_smul_left minkowski3Sign c u v
lemma minkowski3Inner_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Inner u (c • v) = c * minkowski3Inner u v :=
  PseudoEuclidean.signedInner_smul_right minkowski3Sign c u v
lemma eq_zero_of_forall_minkowski3Inner {u : Fin 3 → ℝ}
    (hu : ∀ v : Fin 3 → ℝ, minkowski3Inner u v = 0) : u = 0 :=
  PseudoEuclidean.eq_zero_of_forall_signedInner isCausalSignVec_minkowski3Sign hu
lemma hasDerivAt_minkowski3Inner {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ minkowski3Inner (u s) (v s))
      (minkowski3Inner u' (v t) + minkowski3Inner (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner minkowski3Sign hu hv

/-- Lorentzian pseudo-Euclidean norm `‖u‖ = √|minkowski3Inner u u|` in `ℝ₁³`. -/
noncomputable def minkowski3Norm (u : Fin 3 → ℝ) : ℝ :=
  PseudoEuclidean.signedNorm minkowski3Sign u
lemma minkowski3Norm_def (u : Fin 3 → ℝ) :
    minkowski3Norm u = PseudoEuclidean.signedNorm minkowski3Sign u := rfl
@[simp, grind =] lemma minkowski3Norm_apply (u : Fin 3 → ℝ) :
    minkowski3Norm u = Real.sqrt |-u 0 * u 0 + u 1 * u 1 + u 2 * u 2| := by
  rw [minkowski3Norm_def, PseudoEuclidean.signedNorm_def, ← minkowski3Inner_def,
    minkowski3Inner_apply]
lemma minkowski3Norm_nonneg (u : Fin 3 → ℝ) : 0 ≤ minkowski3Norm u :=
  PseudoEuclidean.signedNorm_nonneg minkowski3Sign u
lemma sq_minkowski3Norm (u : Fin 3 → ℝ) : minkowski3Norm u ^ 2 = |minkowski3Inner u u| :=
  PseudoEuclidean.sq_signedNorm minkowski3Sign u
lemma minkowski3Norm_smul (c : ℝ) (u : Fin 3 → ℝ) :
    minkowski3Norm (c • u) = |c| * minkowski3Norm u :=
  PseudoEuclidean.signedNorm_smul minkowski3Sign u c
lemma minkowski3Norm_neg (u : Fin 3 → ℝ) : minkowski3Norm (-u) = minkowski3Norm u :=
  PseudoEuclidean.signedNorm_neg minkowski3Sign u
lemma minkowski3Norm_zero : minkowski3Norm 0 = 0 := PseudoEuclidean.signedNorm_zero minkowski3Sign
lemma minkowski3Norm_pos_iff (u : Fin 3 → ℝ) : 0 < minkowski3Norm u ↔ minkowski3Inner u u ≠ 0 :=
  PseudoEuclidean.signedNorm_pos_iff minkowski3Sign u

/-- Spacelike vector predicate in `ℝ₁³`. -/
def IsSpacelike3 (u : Fin 3 → ℝ) : Prop := 0 < minkowski3Inner u u
/-- Timelike vector predicate in `ℝ₁³`. -/
def IsTimelike3 (u : Fin 3 → ℝ) : Prop := minkowski3Inner u u < 0
/-- Nonzero null (lightlike) vector predicate in `ℝ₁³`. -/
def IsNull3 (u : Fin 3 → ℝ) : Prop := u ≠ 0 ∧ minkowski3Inner u u = 0
/-- Non-null vector predicate in `ℝ₁³`. -/
def IsNonNull3 (u : Fin 3 → ℝ) : Prop := minkowski3Inner u u ≠ 0
lemma isSpacelike3_def (u : Fin 3 → ℝ) : IsSpacelike3 u = (0 < minkowski3Inner u u) := rfl
lemma isTimelike3_def (u : Fin 3 → ℝ) : IsTimelike3 u = (minkowski3Inner u u < 0) := rfl
lemma isNull3_def (u : Fin 3 → ℝ) : IsNull3 u = (u ≠ 0 ∧ minkowski3Inner u u = 0) := rfl
lemma isNonNull3_def (u : Fin 3 → ℝ) : IsNonNull3 u = (minkowski3Inner u u ≠ 0) := rfl
@[simp, grind =] lemma isSpacelike3_iff (u : Fin 3 → ℝ) :
    IsSpacelike3 u ↔ 0 < minkowski3Inner u u := Iff.rfl
@[simp, grind =] lemma isTimelike3_iff (u : Fin 3 → ℝ) :
    IsTimelike3 u ↔ minkowski3Inner u u < 0 := Iff.rfl
@[simp, grind =] lemma isNull3_iff (u : Fin 3 → ℝ) :
    IsNull3 u ↔ u ≠ 0 ∧ minkowski3Inner u u = 0 := Iff.rfl
@[simp, grind =] lemma isNonNull3_iff (u : Fin 3 → ℝ) :
    IsNonNull3 u ↔ minkowski3Inner u u ≠ 0 := Iff.rfl
lemma isSpacelike3_iff_isSpacelikeVec (u : Fin 3 → ℝ) :
    IsSpacelike3 u ↔ IsSpacelikeVec minkowski3Bilin u := by
  rw [isSpacelike3_iff, isSpacelikeVec_iff]; rfl
lemma isTimelike3_iff_isTimelikeVec (u : Fin 3 → ℝ) :
    IsTimelike3 u ↔ IsTimelikeVec minkowski3Bilin u := by
  rw [isTimelike3_iff, isTimelikeVec_iff]; rfl
lemma isNonNull3_iff_isNonNullVec (u : Fin 3 → ℝ) :
    IsNonNull3 u ↔ IsNonNullVec minkowski3Bilin u := by
  rw [isNonNull3_iff, isNonNullVec_iff]; rfl
lemma IsSpacelike3.ne_zero {u : Fin 3 → ℝ} (hu : IsSpacelike3 u) : u ≠ 0 := by
  rintro rfl; simp [isSpacelike3_iff] at hu
lemma IsTimelike3.ne_zero {u : Fin 3 → ℝ} (hu : IsTimelike3 u) : u ≠ 0 := by
  rintro rfl; simp [isTimelike3_iff] at hu
lemma isNonNull3_iff_isSpacelike3_or_isTimelike3 (u : Fin 3 → ℝ) :
    IsNonNull3 u ↔ IsSpacelike3 u ∨ IsTimelike3 u := by
  simp only [isNonNull3_iff, isSpacelike3_iff, isTimelike3_iff, ne_iff_lt_or_gt, or_comm]
/-- Every nonzero vector in `ℝ₁³` is spacelike, timelike, or null. -/
theorem causal_trichotomy3 {u : Fin 3 → ℝ} (hu : u ≠ 0) :
    IsSpacelike3 u ∨ IsTimelike3 u ∨ IsNull3 u := by
  rcases lt_trichotomy (minkowski3Inner u u) 0 with h | h | h <;>
    [exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨hu, h⟩); exact Or.inl h]

/-- De Sitter unit sphere `S₁²` in `ℝ₁³`. -/
def deSitter2 : Set (Fin 3 → ℝ) := {u | minkowski3Inner u u = 1}
/-- Hyperbolic space `H₀²` in `ℝ₁³`. -/
def hyperbolic2 : Set (Fin 3 → ℝ) := {u | minkowski3Inner u u = -1}
/-- Normal frame bundle `Δ₁` of orthogonal `(S₁², H₀²)` or `(H₀², S₁²)` pairs. -/
def delta1 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | ((p.1 ∈ deSitter2 ∧ p.2 ∈ hyperbolic2) ∨ (p.1 ∈ hyperbolic2 ∧ p.2 ∈ deSitter2)) ∧
    minkowski3Inner p.1 p.2 = 0}
/-- Normal frame bundle `Δ₂` of orthogonal `(S₁², S₁²)` pairs. -/
def delta2 : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | p.1 ∈ deSitter2 ∧ p.2 ∈ deSitter2 ∧ minkowski3Inner p.1 p.2 = 0}
lemma deSitter2_def : deSitter2 = {u | minkowski3Inner u u = 1} := rfl
lemma hyperbolic2_def : hyperbolic2 = {u | minkowski3Inner u u = -1} := rfl
lemma delta1_def : delta1 = {p | ((p.1 ∈ deSitter2 ∧ p.2 ∈ hyperbolic2) ∨
    (p.1 ∈ hyperbolic2 ∧ p.2 ∈ deSitter2)) ∧ minkowski3Inner p.1 p.2 = 0} := rfl
lemma delta2_def : delta2 = {p | p.1 ∈ deSitter2 ∧ p.2 ∈ deSitter2 ∧ minkowski3Inner p.1 p.2 = 0} :=
  rfl
@[simp, grind =] lemma mem_deSitter2_iff {u : Fin 3 → ℝ} :
    u ∈ deSitter2 ↔ minkowski3Inner u u = 1 := Iff.rfl
@[simp, grind =] lemma mem_hyperbolic2_iff {u : Fin 3 → ℝ} :
    u ∈ hyperbolic2 ↔ minkowski3Inner u u = -1 := Iff.rfl
@[simp, grind =] lemma mem_delta1_iff {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    p ∈ delta1 ↔ ((p.1 ∈ deSitter2 ∧ p.2 ∈ hyperbolic2) ∨
      (p.1 ∈ hyperbolic2 ∧ p.2 ∈ deSitter2)) ∧ minkowski3Inner p.1 p.2 = 0 := Iff.rfl
@[simp, grind =] lemma mem_delta2_iff {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    p ∈ delta2 ↔ p.1 ∈ deSitter2 ∧ p.2 ∈ deSitter2 ∧ minkowski3Inner p.1 p.2 = 0 := Iff.rfl
lemma isSpacelike3_of_mem_deSitter2 {u : Fin 3 → ℝ} (hu : u ∈ deSitter2) : IsSpacelike3 u := by
  rw [isSpacelike3_iff, mem_deSitter2_iff.mp hu]; norm_num
lemma isTimelike3_of_mem_hyperbolic2 {u : Fin 3 → ℝ} (hu : u ∈ hyperbolic2) : IsTimelike3 u := by
  rw [isTimelike3_iff, mem_hyperbolic2_iff.mp hu]; norm_num
/-- Concrete positive and negative membership witnesses for `S₁²`, `H₀²`, `Δ₁`, and `Δ₂`. -/
theorem quadric_and_frame_bundle_witnesses :
    (![0, 1, 0] : Fin 3 → ℝ) ∈ deSitter2 ∧ (![1, 0, 0] : Fin 3 → ℝ) ∉ deSitter2 ∧
      (![1, 0, 0] : Fin 3 → ℝ) ∈ hyperbolic2 ∧ (![0, 1, 0] : Fin 3 → ℝ) ∉ hyperbolic2 ∧
      ((![0, 1, 0] : Fin 3 → ℝ), (![1, 0, 0] : Fin 3 → ℝ)) ∈ delta1 ∧
      ((![1, 0, 0] : Fin 3 → ℝ), (![0, 1, 0] : Fin 3 → ℝ)) ∈ delta1 ∧
      ((![0, 1, 0] : Fin 3 → ℝ), (![0, 0, 1] : Fin 3 → ℝ)) ∉ delta1 ∧
      ((![0, 1, 0] : Fin 3 → ℝ), (![0, 0, 1] : Fin 3 → ℝ)) ∈ delta2 ∧
      ((![0, 1, 0] : Fin 3 → ℝ), (![1, 0, 0] : Fin 3 → ℝ)) ∉ delta2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mem_deSitter2_iff, mem_hyperbolic2_iff, mem_delta1_iff, mem_delta2_iff] <;> norm_num

/-- Lorentzian vector cross product in `ℝ₁³` matching `det [[-e₁, e₂, e₃], u, v]`. -/
def minkowski3Cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -PseudoEuclidean.signedCross3 minkowski3Sign u v
lemma minkowski3Cross_def (u v : Fin 3 → ℝ) :
    minkowski3Cross u v = -PseudoEuclidean.signedCross3 minkowski3Sign u v := rfl
@[simp, grind =] lemma minkowski3Cross_apply_zero (u v : Fin 3 → ℝ) :
    minkowski3Cross u v 0 = -(u 1 * v 2 - u 2 * v 1) := by
  rw [minkowski3Cross_def, Pi.neg_apply, PseudoEuclidean.signedCross3_apply_zero,
    minkowski3Sign_zero]; ring
@[simp, grind =] lemma minkowski3Cross_apply_one (u v : Fin 3 → ℝ) :
    minkowski3Cross u v 1 = -(u 0 * v 2 - u 2 * v 0) := by
  rw [minkowski3Cross_def, Pi.neg_apply, PseudoEuclidean.signedCross3_apply_one,
    minkowski3Sign_one]; ring
@[simp, grind =] lemma minkowski3Cross_apply_two (u v : Fin 3 → ℝ) :
    minkowski3Cross u v 2 = u 0 * v 1 - u 1 * v 0 := by
  rw [minkowski3Cross_def, Pi.neg_apply, PseudoEuclidean.signedCross3_apply_two,
    minkowski3Sign_two]; ring
lemma minkowski3Cross_antisymm (u v : Fin 3 → ℝ) : minkowski3Cross u v = -minkowski3Cross v u := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
@[simp, grind =] lemma minkowski3Cross_self (u : Fin 3 → ℝ) : minkowski3Cross u u = 0 := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
@[simp, grind =] lemma minkowski3Cross_zero_left (v : Fin 3 → ℝ) : minkowski3Cross 0 v = 0 := by
  ext i; fin_cases i <;> dsimp <;> simp
@[simp, grind =] lemma minkowski3Cross_zero_right (u : Fin 3 → ℝ) : minkowski3Cross u 0 = 0 := by
  ext i; fin_cases i <;> dsimp <;> simp
lemma minkowski3Cross_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    minkowski3Cross (u₁ + u₂) v = minkowski3Cross u₁ v + minkowski3Cross u₂ v := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Cross_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    minkowski3Cross u (v₁ + v₂) = minkowski3Cross u v₁ + minkowski3Cross u v₂ := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Cross_sub_left (u₁ u₂ v : Fin 3 → ℝ) :
    minkowski3Cross (u₁ - u₂) v = minkowski3Cross u₁ v - minkowski3Cross u₂ v := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Cross_sub_right (u v₁ v₂ : Fin 3 → ℝ) :
    minkowski3Cross u (v₁ - v₂) = minkowski3Cross u v₁ - minkowski3Cross u v₂ := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Cross_neg_left (u v : Fin 3 → ℝ) : minkowski3Cross (-u) v = -minkowski3Cross u v :=
  by ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Cross_neg_right (u v : Fin 3 → ℝ) : minkowski3Cross u (-v) = -minkowski3Cross u v :=
  by ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Cross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Cross (c • u) v = c • minkowski3Cross u v := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Cross_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Cross u (c • v) = c • minkowski3Cross u v := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Inner_minkowski3Cross_eq_det (u v w : Fin 3 → ℝ) :
    minkowski3Inner (minkowski3Cross u v) w = Matrix.det ![u, v, w] := by
  rw [minkowski3Inner_def, minkowski3Cross_def, PseudoEuclidean.signedInner_neg_left,
    ← PseudoEuclidean.signedMixed3_def,
    PseudoEuclidean.signedMixed3_eq_neg_det isCausalSignVec_minkowski3Sign, neg_neg]
lemma minkowski3Inner_minkowski3Cross_left (u v : Fin 3 → ℝ) :
    minkowski3Inner (minkowski3Cross u v) u = 0 := by
  rw [minkowski3Inner_def, minkowski3Cross_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_left isCausalSignVec_minkowski3Sign, neg_zero]
lemma minkowski3Inner_minkowski3Cross_right (u v : Fin 3 → ℝ) :
    minkowski3Inner (minkowski3Cross u v) v = 0 := by
  rw [minkowski3Inner_def, minkowski3Cross_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_right isCausalSignVec_minkowski3Sign, neg_zero]
lemma minkowski3Inner_minkowski3Cross_minkowski3Cross (u v w z : Fin 3 → ℝ) :
    minkowski3Inner (minkowski3Cross u v) (minkowski3Cross w z) =
      -(minkowski3Inner u w * minkowski3Inner v z - minkowski3Inner u z * minkowski3Inner v w) := by
  rw [minkowski3Inner_def, minkowski3Cross_def, minkowski3Cross_def,
    PseudoEuclidean.signedInner_neg_left, PseudoEuclidean.signedInner_neg_right, neg_neg,
    PseudoEuclidean.signedInner_signedCross3_signedCross3 isCausalSignVec_minkowski3Sign,
    mul_minkowski3Sign, neg_one_mul]; rfl
lemma minkowski3Inner_minkowski3Cross_self (u v : Fin 3 → ℝ) :
    minkowski3Inner (minkowski3Cross u v) (minkowski3Cross u v) =
      -(minkowski3Inner u u * minkowski3Inner v v - minkowski3Inner u v ^ 2) := by
  rw [minkowski3Inner_minkowski3Cross_minkowski3Cross, minkowski3Inner_comm v u, sq]
lemma minkowski3Cross_minkowski3Cross_left (u v w : Fin 3 → ℝ) :
    minkowski3Cross (minkowski3Cross u v) w =
      minkowski3Inner v w • u - minkowski3Inner u w • v := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Cross_minkowski3Cross_right (u v w : Fin 3 → ℝ) :
    minkowski3Cross u (minkowski3Cross v w) =
      minkowski3Inner u v • w - minkowski3Inner u w • v := by
  ext i; fin_cases i <;> dsimp <;> simp <;> ring
lemma minkowski3Cross_jacobi (u v w : Fin 3 → ℝ) :
    minkowski3Cross (minkowski3Cross u v) w + minkowski3Cross (minkowski3Cross v w) u +
      minkowski3Cross (minkowski3Cross w u) v = 0 := by
  simp only [minkowski3Cross_minkowski3Cross_left, minkowski3Inner_comm]; module

private lemma hasDerivAt_det2 {f g h k : ℝ → ℝ} {f' g' h' k' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hh : HasDerivAt h h' t) (hk : HasDerivAt k k' t) :
    HasDerivAt (fun s ↦ f s * k s - g s * h s)
      ((f' * k t - g' * h t) + (f t * k' - g t * h')) t :=
  ((hf.mul hk).sub (hg.mul hh)).congr_deriv (by ring)

lemma hasDerivAt_minkowski3Cross {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ minkowski3Cross (u s) (v s))
      (minkowski3Cross u' (v t) + minkowski3Cross (u t) v') t := by
  have huc := hasDerivAt_pi.mp hu; have hvc := hasDerivAt_pi.mp hv
  refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i <;> dsimp
  · simpa [minkowski3Cross_apply_zero, add_comm] using
      hasDerivAt_det2 (huc 2) (huc 1) (hvc 2) (hvc 1)
  · simpa [minkowski3Cross_apply_one, add_comm] using
      hasDerivAt_det2 (huc 2) (huc 0) (hvc 2) (hvc 0)
  · simpa [minkowski3Cross_apply_two, add_comm] using
      hasDerivAt_det2 (huc 0) (huc 1) (hvc 0) (hvc 1)

lemma minkowski3Cross_mem_deSitter2_of_mem_delta1 {ν₁ ν₂ : Fin 3 → ℝ}
    (h : (ν₁, ν₂) ∈ delta1) : minkowski3Cross ν₁ ν₂ ∈ deSitter2 := by
  rw [mem_delta1_iff] at h; rw [mem_deSitter2_iff, minkowski3Inner_minkowski3Cross_self, h.2]
  rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [rw [mem_deSitter2_iff.mp h1, mem_hyperbolic2_iff.mp h2];
     rw [mem_hyperbolic2_iff.mp h1, mem_deSitter2_iff.mp h2]] <;> norm_num
lemma minkowski3Cross_mem_hyperbolic2_of_mem_delta2 {ν₁ ν₂ : Fin 3 → ℝ}
    (h : (ν₁, ν₂) ∈ delta2) : minkowski3Cross ν₁ ν₂ ∈ hyperbolic2 := by
  rw [mem_delta2_iff] at h; rw [mem_hyperbolic2_iff, minkowski3Inner_minkowski3Cross_self,
    mem_deSitter2_iff.mp h.1, mem_deSitter2_iff.mp h.2.1, h.2.2]; norm_num
lemma minkowski3Cross_snd_cross {ν₁ ν₂ : Fin 3 → ℝ} (h : minkowski3Inner ν₁ ν₂ = 0) :
    minkowski3Cross ν₂ (minkowski3Cross ν₁ ν₂) = -(minkowski3Inner ν₂ ν₂ • ν₁) := by
  rw [minkowski3Cross_minkowski3Cross_right, minkowski3Inner_comm ν₂ ν₁, h, zero_smul, zero_sub]
lemma minkowski3Cross_cross_fst {ν₁ ν₂ : Fin 3 → ℝ} (h : minkowski3Inner ν₁ ν₂ = 0) :
    minkowski3Cross (minkowski3Cross ν₁ ν₂) ν₁ = -(minkowski3Inner ν₁ ν₁ • ν₂) := by
  rw [minkowski3Cross_minkowski3Cross_left, minkowski3Inner_comm ν₂ ν₁, h, zero_smul, zero_sub]

end Minkowski3

/-! ### 2. Hyperbolic Numbers, Euler Formula, and Coordinatewise Calculus -/

section HyperbolicNumbers

/-- Hyperbolic (split-complex) numbers `ℝ[j] / (j² - 1)`. -/
abbrev HypNum : Type := SplitComplex ℝ
/-- Hyperbolic imaginary unit `j` satisfying `j² = 1`. -/
def hypJ : HypNum := QuadraticAlgebra.omega
lemma hypJ_def : hypJ = (QuadraticAlgebra.omega : HypNum) := rfl
@[simp, grind =] lemma re_hypJ : hypJ.re = 0 := rfl
@[simp, grind =] lemma im_hypJ : hypJ.im = 1 := rfl
@[simp, grind =] lemma hypJ_mul_hypJ : hypJ * hypJ = 1 := SplitComplex.omega_mul_omega
@[simp, grind =] lemma hypJ_sq : hypJ ^ 2 = 1 := SplitComplex.omega_sq
@[simp, grind =] lemma star_hypJ : star hypJ = -hypJ := by ext <;> simp [hypJ_def]
@[simp, grind =] lemma norm_hypJ : QuadraticAlgebra.norm hypJ = -1 := SplitComplex.norm_omega
private lemma star_algebraMap_real (c : ℝ) :
    star (algebraMap ℝ HypNum c) = algebraMap ℝ HypNum c := by ext <;> simp
lemma hypNum_eq_re_add_im_mul_hypJ (z : HypNum) :
    z = algebraMap ℝ HypNum z.re + algebraMap ℝ HypNum z.im * hypJ := by ext <;> simp [hypJ_def]
lemma algebraMap_re_eq_half_add_star (z : HypNum) :
    algebraMap ℝ HypNum z.re = (2⁻¹ : ℝ) • (z + star z) := by ext <;> simp; ring
lemma algebraMap_im_eq_half_hypJ_mul_sub_star (z : HypNum) :
    algebraMap ℝ HypNum z.im = (2⁻¹ : ℝ) • (hypJ * (z - star z)) := by ext <;> simp [hypJ_def]; ring
lemma hypNum_sq_eq_zero_iff (z : HypNum) : z ^ 2 = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : SplitComplex.toNullCoordsAlgEquiv (z ^ 2) = 0 := by rw [hz, map_zero]
  rw [map_pow, SplitComplex.toNullCoordsAlgEquiv_apply, Prod.pow_mk, Prod.mk_eq_zero] at h0
  have h1 := sq_eq_zero_iff.mp h0.1; have h2 := sq_eq_zero_iff.mp h0.2
  ext <;> simp <;> linarith

/-- Real-to-hyperbolic embedding of 3-vectors. -/
def ofRealVec3 (u : Fin 3 → ℝ) : Fin 3 → HypNum := fun i ↦ algebraMap ℝ HypNum (u i)
/-- Coordinatewise real part of a hyperbolic 3-vector. -/
def reVec3 (w : Fin 3 → HypNum) : Fin 3 → ℝ := fun i ↦ (w i).re
/-- Coordinatewise hyperbolic imaginary part of a hyperbolic 3-vector. -/
def imVec3 (w : Fin 3 → HypNum) : Fin 3 → ℝ := fun i ↦ (w i).im
lemma ofRealVec3_def (u : Fin 3 → ℝ) : ofRealVec3 u = fun i ↦ algebraMap ℝ HypNum (u i) := rfl
lemma reVec3_def (w : Fin 3 → HypNum) : reVec3 w = fun i ↦ (w i).re := rfl
lemma imVec3_def (w : Fin 3 → HypNum) : imVec3 w = fun i ↦ (w i).im := rfl
@[simp, grind =] lemma ofRealVec3_apply (u : Fin 3 → ℝ) (i : Fin 3) :
    ofRealVec3 u i = algebraMap ℝ HypNum (u i) := rfl
@[simp, grind =] lemma reVec3_apply (w : Fin 3 → HypNum) (i : Fin 3) : reVec3 w i = (w i).re := rfl
@[simp, grind =] lemma imVec3_apply (w : Fin 3 → HypNum) (i : Fin 3) : imVec3 w i = (w i).im := rfl
@[simp, grind =] lemma reVec3_ofRealVec3 (u : Fin 3 → ℝ) :
    reVec3 (ofRealVec3 u) = u := by ext i; simp
@[simp, grind =] lemma imVec3_ofRealVec3 (u : Fin 3 → ℝ) :
    imVec3 (ofRealVec3 u) = 0 := by ext i; simp
@[simp, grind =] lemma reVec3_hypJ_smul_ofRealVec3 (u : Fin 3 → ℝ) :
    reVec3 (hypJ • ofRealVec3 u) = 0 := by ext i; simp [hypJ_def]
@[simp, grind =] lemma imVec3_hypJ_smul_ofRealVec3 (u : Fin 3 → ℝ) :
    imVec3 (hypJ • ofRealVec3 u) = u := by ext i; simp [hypJ_def]
lemma ofRealVec3_injective : Function.Injective ofRealVec3 := fun _ _ huv ↦
  funext fun i ↦ by simpa using congrArg (fun f ↦ (f i).re) huv
@[simp, grind =] lemma ofRealVec3_inj (u v : Fin 3 → ℝ) :
    ofRealVec3 u = ofRealVec3 v ↔ u = v := ofRealVec3_injective.eq_iff
lemma ofRealVec3_zero : ofRealVec3 0 = 0 := by funext i; simp
lemma ofRealVec3_add (u v : Fin 3 → ℝ) : ofRealVec3 (u + v) = ofRealVec3 u + ofRealVec3 v := by
  funext i; simp
lemma ofRealVec3_sub (u v : Fin 3 → ℝ) : ofRealVec3 (u - v) = ofRealVec3 u - ofRealVec3 v := by
  funext i; simp
lemma ofRealVec3_neg (u : Fin 3 → ℝ) : ofRealVec3 (-u) = -ofRealVec3 u := by funext i; simp
lemma ofRealVec3_smul (c : ℝ) (u : Fin 3 → ℝ) : ofRealVec3 (c • u) = c • ofRealVec3 u := by
  funext i; simp [Algebra.smul_def]
lemma reVec3_add (w₁ w₂ : Fin 3 → HypNum) : reVec3 (w₁ + w₂) = reVec3 w₁ + reVec3 w₂ := rfl
lemma imVec3_add (w₁ w₂ : Fin 3 → HypNum) : imVec3 (w₁ + w₂) = imVec3 w₁ + imVec3 w₂ := rfl
lemma reVec3_sub (w₁ w₂ : Fin 3 → HypNum) : reVec3 (w₁ - w₂) = reVec3 w₁ - reVec3 w₂ := rfl
lemma imVec3_sub (w₁ w₂ : Fin 3 → HypNum) : imVec3 (w₁ - w₂) = imVec3 w₁ - imVec3 w₂ := rfl
lemma reVec3_neg (w : Fin 3 → HypNum) : reVec3 (-w) = -reVec3 w := rfl
lemma imVec3_neg (w : Fin 3 → HypNum) : imVec3 (-w) = -imVec3 w := rfl
lemma reVec3_smul_real (c : ℝ) (w : Fin 3 → HypNum) : reVec3 (c • w) = c • reVec3 w := rfl
lemma imVec3_smul_real (c : ℝ) (w : Fin 3 → HypNum) : imVec3 (c • w) = c • imVec3 w := rfl
lemma vec3_eq_ofRealVec3_add_hypJ_smul (w : Fin 3 → HypNum) :
    w = ofRealVec3 (reVec3 w) + hypJ • ofRealVec3 (imVec3 w) := by ext i <;> simp [hypJ_def]
lemma vec3_eq_iff_reVec3_imVec3 (w₁ w₂ : Fin 3 → HypNum) :
    w₁ = w₂ ↔ reVec3 w₁ = reVec3 w₂ ∧ imVec3 w₁ = imVec3 w₂ :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hre, him⟩ ↦ by
    rw [vec3_eq_ofRealVec3_add_hypJ_smul w₁, vec3_eq_ofRealVec3_add_hypJ_smul w₂, hre, him]⟩

/-- Hyperbolic Euler exponential `e^{j θ} = cosh θ + j sinh θ` in `HypNum`. -/
noncomputable def hypExp (θ : ℝ) : HypNum := ⟨Real.cosh θ, Real.sinh θ⟩
lemma hypExp_def (θ : ℝ) : hypExp θ = (⟨Real.cosh θ, Real.sinh θ⟩ : HypNum) := rfl
@[simp, grind =] lemma re_hypExp (θ : ℝ) : (hypExp θ).re = Real.cosh θ := rfl
@[simp, grind =] lemma im_hypExp (θ : ℝ) : (hypExp θ).im = Real.sinh θ := rfl
/-- Hyperbolic Euler formula `e^{j θ} = cosh θ + sinh θ · j`. -/
theorem hypExp_eq_add (θ : ℝ) :
    hypExp θ = algebraMap ℝ HypNum (Real.cosh θ) + algebraMap ℝ HypNum (Real.sinh θ) * hypJ := by
  ext <;> simp [hypJ_def]
@[simp, grind =] lemma hypExp_zero : hypExp 0 = 1 := by ext <;> simp [hypExp_def]
/-- Addition law `e^{j(θ₁ + θ₂)} = e^{j θ₁} e^{j θ₂}` for the hyperbolic exponential. -/
theorem hypExp_add (θ₁ θ₂ : ℝ) : hypExp (θ₁ + θ₂) = hypExp θ₁ * hypExp θ₂ := by
  ext <;> [simp [Real.cosh_add]; (simp [Real.sinh_add]; ring)]
lemma hypExp_sub (θ₁ θ₂ : ℝ) : hypExp (θ₁ - θ₂) = hypExp θ₁ * hypExp (-θ₂) := by
  rw [sub_eq_add_neg, hypExp_add]
/-- Conjugation of the hyperbolic exponential satisfies `e^{-j θ} = star (e^{j θ})`. -/
theorem hypExp_neg_eq_star (θ : ℝ) : hypExp (-θ) = star (hypExp θ) := by ext <;> simp [hypExp_def]
@[simp, grind =] lemma norm_hypExp (θ : ℝ) : QuadraticAlgebra.norm (hypExp θ) = 1 := by
  rw [SplitComplex.norm_eq_re_sq_sub_im_sq, re_hypExp, im_hypExp, Real.cosh_sq_sub_sinh_sq]
@[simp, grind =] lemma hypExp_mul_neg (θ : ℝ) : hypExp θ * hypExp (-θ) = 1 := by
  rw [← hypExp_add, add_neg_cancel, hypExp_zero]
@[simp, grind =] lemma hypExp_neg_mul (θ : ℝ) : hypExp (-θ) * hypExp θ = 1 := by
  rw [← hypExp_add, neg_add_cancel, hypExp_zero]
lemma isUnit_hypExp (θ : ℝ) : IsUnit (hypExp θ) :=
  ⟨⟨hypExp θ, hypExp (-θ), hypExp_mul_neg θ, hypExp_neg_mul θ⟩, rfl⟩
lemma hypExp_mem_unitary (θ : ℝ) : hypExp θ ∈ unitary HypNum :=
  QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp (norm_hypExp θ)
lemma hypExp_eq_hyperbolicParam (θ : ℝ) :
    hypExp θ = SplitComplex.hyperbolicParam (Units.mk0 (Real.exp θ) (Real.exp_ne_zero θ)) := by
  ext <;> simp [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, div_eq_inv_mul]

/-- Coordinatewise real-variable derivative `HasHypDerivAt f f' t` for `f : ℝ → HypNum`. -/
def HasHypDerivAt (f : ℝ → HypNum) (f' : HypNum) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ (f s).re) f'.re t ∧ HasDerivAt (fun s ↦ (f s).im) f'.im t
lemma hasHypDerivAt_def (f : ℝ → HypNum) (f' : HypNum) (t : ℝ) :
    HasHypDerivAt f f' t =
      (HasDerivAt (fun s ↦ (f s).re) f'.re t ∧ HasDerivAt (fun s ↦ (f s).im) f'.im t) := rfl
@[simp, grind =] lemma hasHypDerivAt_iff (f : ℝ → HypNum) (f' : HypNum) (t : ℝ) :
    HasHypDerivAt f f' t ↔
      HasDerivAt (fun s ↦ (f s).re) f'.re t ∧ HasDerivAt (fun s ↦ (f s).im) f'.im t := Iff.rfl
lemma HasHypDerivAt.unique {f : ℝ → HypNum} {f₁' f₂' : HypNum} {t : ℝ}
    (h₁ : HasHypDerivAt f f₁' t) (h₂ : HasHypDerivAt f f₂' t) : f₁' = f₂' :=
  QuadraticAlgebra.ext (h₁.1.unique h₂.1) (h₁.2.unique h₂.2)
lemma HasHypDerivAt.congr_deriv {f : ℝ → HypNum} {f₁' f₂' : HypNum} {t : ℝ}
    (h : HasHypDerivAt f f₁' t) (heq : f₁' = f₂') : HasHypDerivAt f f₂' t := heq ▸ h
lemma HasHypDerivAt.congr_of_eventuallyEq {f g : ℝ → HypNum} {f' : HypNum} {t : ℝ}
    (hf : HasHypDerivAt f f' t) (heq : f =ᶠ[nhds t] g) : HasHypDerivAt g f' t :=
  ⟨hf.1.congr_of_eventuallyEq (heq.symm.mono fun _ hx ↦ congrArg QuadraticAlgebra.re hx),
    hf.2.congr_of_eventuallyEq (heq.symm.mono fun _ hx ↦ congrArg QuadraticAlgebra.im hx)⟩
lemma HasHypDerivAt.const (c : HypNum) (t : ℝ) : HasHypDerivAt (fun _ ↦ c) 0 t :=
  ⟨hasDerivAt_const t c.re, hasDerivAt_const t c.im⟩
lemma HasHypDerivAt.ofReal {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasHypDerivAt (fun s ↦ algebraMap ℝ HypNum (g s)) (algebraMap ℝ HypNum g') t :=
  ⟨by simpa using hg, by simpa using hasDerivAt_const t (0 : ℝ)⟩
lemma HasHypDerivAt.add {f g : ℝ → HypNum} {f' g' : HypNum} {t : ℝ}
    (hf : HasHypDerivAt f f' t) (hg : HasHypDerivAt g g' t) :
    HasHypDerivAt (fun s ↦ f s + g s) (f' + g') t := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
lemma HasHypDerivAt.sub {f g : ℝ → HypNum} {f' g' : HypNum} {t : ℝ}
    (hf : HasHypDerivAt f f' t) (hg : HasHypDerivAt g g' t) :
    HasHypDerivAt (fun s ↦ f s - g s) (f' - g') t := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩
lemma HasHypDerivAt.neg {f : ℝ → HypNum} {f' : HypNum} {t : ℝ} (hf : HasHypDerivAt f f' t) :
    HasHypDerivAt (fun s ↦ -f s) (-f') t := ⟨hf.1.fun_neg, hf.2.fun_neg⟩
lemma HasHypDerivAt.star {f : ℝ → HypNum} {f' : HypNum} {t : ℝ} (hf : HasHypDerivAt f f' t) :
    HasHypDerivAt (fun s ↦ Star.star (f s)) (Star.star f') t :=
  ⟨by simpa using hf.1, by simpa using hf.2.fun_neg⟩
lemma HasHypDerivAt.mul {f g : ℝ → HypNum} {f' g' : HypNum} {t : ℝ}
    (hf : HasHypDerivAt f f' t) (hg : HasHypDerivAt g g' t) :
    HasHypDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  ⟨by rw [show (fun s ↦ (f s * g s).re) = fun s ↦ (f s).re * (g s).re + (f s).im * (g s).im by
        funext s; simp]
      exact ((hf.1.mul hg.1).add (hf.2.mul hg.2)).congr_deriv (by simp; ring),
    by rw [show (fun s ↦ (f s * g s).im) = fun s ↦ (f s).re * (g s).im + (f s).im * (g s).re by
        funext s; simp]
       exact ((hf.1.mul hg.2).add (hf.2.mul hg.1)).congr_deriv (by simp; ring)⟩
lemma HasHypDerivAt.smul_real {c : ℝ → ℝ} {c' t : ℝ} {f : ℝ → HypNum} {f' : HypNum}
    (hc : HasDerivAt c c' t) (hf : HasHypDerivAt f f' t) :
    HasHypDerivAt (fun s ↦ c s • f s) (c' • f t + c t • f') t :=
  ⟨(hc.mul hf.1).congr_deriv (by simp), (hc.mul hf.2).congr_deriv (by simp)⟩
lemma hasHypDerivAt_hypExp {Θ : ℝ → ℝ} {Θ' t : ℝ} (hΘ : HasDerivAt Θ Θ' t) :
    HasHypDerivAt (fun s ↦ hypExp (Θ s)) (algebraMap ℝ HypNum Θ' * hypJ * hypExp (Θ t)) t := by
  refine ⟨(hΘ.cosh).congr_deriv ?_, (hΘ.sinh).congr_deriv ?_⟩ <;> (simp [hypJ_def]; ring)

end HyperbolicNumbers

/-! ### 3. Hyperbolic Spinors and `SU(2, ℍ)` -/

section SpinorAlgebra

/-- Two-component hyperbolic spinors `HypNum²`. -/
abbrev HypSpinor : Type := Fin 2 → HypNum
/-- Hyperbolic spinor mate `η̂ = (-η₁*, η₀*)`. -/
def spinorMate (η : HypSpinor) : HypSpinor := ![-star (η 1), star (η 0)]
/-- Split-Hermitian inner product `⟨η, φ⟩ = η₀* φ₀ + η₁* φ₁` on `HypSpinor`. -/
def spinorHermInner (η φ : HypSpinor) : HypNum := star (η 0) * φ 0 + star (η 1) * φ 1
/-- Split-quadratic spinor norm squared `|η₀|² + |η₁|²`. -/
def spinorNormSq (η : HypSpinor) : ℝ := QuadraticAlgebra.norm (η 0) + QuadraticAlgebra.norm (η 1)
lemma spinorMate_def (η : HypSpinor) : spinorMate η = ![-star (η 1), star (η 0)] := rfl
lemma spinorHermInner_def (η φ : HypSpinor) :
    spinorHermInner η φ = star (η 0) * φ 0 + star (η 1) * φ 1 := rfl
lemma spinorNormSq_def (η : HypSpinor) :
    spinorNormSq η = QuadraticAlgebra.norm (η 0) + QuadraticAlgebra.norm (η 1) := rfl
@[simp, grind =] lemma spinorMate_zero (η : HypSpinor) : spinorMate η 0 = -star (η 1) := rfl
@[simp, grind =] lemma spinorMate_one (η : HypSpinor) : spinorMate η 1 = star (η 0) := rfl
@[simp, grind =] lemma spinorHermInner_apply (η φ : HypSpinor) :
    spinorHermInner η φ = star (η 0) * φ 0 + star (η 1) * φ 1 := rfl
@[simp, grind =] lemma spinorNormSq_apply (η : HypSpinor) :
    spinorNormSq η = QuadraticAlgebra.norm (η 0) + QuadraticAlgebra.norm (η 1) := rfl
lemma spinorNormSq_eq_re_im (η : HypSpinor) :
    spinorNormSq η = ((η 0).re ^ 2 - (η 0).im ^ 2) + ((η 1).re ^ 2 - (η 1).im ^ 2) := by
  simp only [spinorNormSq_apply, SplitComplex.norm_eq_re_sq_sub_im_sq]
lemma spinorHermInner_self (η : HypSpinor) :
    spinorHermInner η η = algebraMap ℝ HypNum (spinorNormSq η) := by
  rw [spinorHermInner_apply, spinorNormSq_apply, map_add,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    mul_comm (η 0), mul_comm (η 1)]
@[simp, grind =] lemma spinorMate_spinorMate (η : HypSpinor) :
    spinorMate (spinorMate η) = -η := by funext k; fin_cases k <;> simp
lemma spinorMate_add (η φ : HypSpinor) : spinorMate (η + φ) = spinorMate η + spinorMate φ := by
  funext k; fin_cases k <;> [simp [add_comm]; simp]
lemma spinorMate_sub (η φ : HypSpinor) : spinorMate (η - φ) = spinorMate η - spinorMate φ := by
  funext k; fin_cases k <;> [simp [sub_eq_add_neg, add_comm]; simp]
lemma spinorMate_neg (η : HypSpinor) : spinorMate (-η) = -spinorMate η := by
  funext k; fin_cases k <;> simp
lemma spinorMate_smul (ϱ : HypNum) (η : HypSpinor) :
    spinorMate (ϱ • η) = star ϱ • spinorMate η := by funext k; fin_cases k <;> simp
lemma spinorMate_smul_real (c : ℝ) (η : HypSpinor) : spinorMate (c • η) = c • spinorMate η := by
  funext k; fin_cases k <;> dsimp <;> simp [Algebra.smul_def, star_algebraMap_real]
/-- Conjugation-antilinear combination law `spinorMate (ϱ₁ • η + ϱ₂ • φ) = ϱ₁* • η̂ + ϱ₂* • φ̂`. -/
theorem spinorMate_linear (ϱ₁ ϱ₂ : HypNum) (η φ : HypSpinor) :
    spinorMate (ϱ₁ • η + ϱ₂ • φ) = star ϱ₁ • spinorMate η + star ϱ₂ • spinorMate φ := by
  rw [spinorMate_add, spinorMate_smul, spinorMate_smul]
lemma spinorNormSq_spinorMate (η : HypSpinor) : spinorNormSq (spinorMate η) = spinorNormSq η := by
  simp [spinorNormSq_apply, add_comm]
lemma spinorNormSq_neg (η : HypSpinor) : spinorNormSq (-η) = spinorNormSq η := by
  simp [spinorNormSq_apply]
lemma spinorNormSq_smul (ϱ : HypNum) (η : HypSpinor) :
    spinorNormSq (ϱ • η) = QuadraticAlgebra.norm ϱ * spinorNormSq η := by
  simp only [spinorNormSq_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_add]
lemma spinorNormSq_smul_real (c : ℝ) (η : HypSpinor) :
    spinorNormSq (c • η) = c ^ 2 * spinorNormSq η := by simp [spinorNormSq_apply, mul_add]
lemma spinorHermInner_zero_left (φ : HypSpinor) : spinorHermInner 0 φ = 0 := by simp
lemma spinorHermInner_zero_right (η : HypSpinor) : spinorHermInner η 0 = 0 := by simp
lemma spinorHermInner_spinorMate_self (η : HypSpinor) : spinorHermInner (spinorMate η) η = 0 := by
  simp only [spinorHermInner_apply, spinorMate_zero, spinorMate_one, star_neg, star_star]; ring
lemma spinorHermInner_self_spinorMate (η : HypSpinor) : spinorHermInner η (spinorMate η) = 0 := by
  simp only [spinorHermInner_apply, spinorMate_zero, spinorMate_one]; ring
lemma star_spinorHermInner (η φ : HypSpinor) : star (spinorHermInner η φ) = spinorHermInner φ η :=
  by simp [mul_comm]
lemma spinorHermInner_spinorMate_spinorMate (η φ : HypSpinor) :
    spinorHermInner (spinorMate η) (spinorMate φ) = spinorHermInner φ η := by
  simp only [spinorHermInner_apply, spinorMate_zero, spinorMate_one, star_neg, star_star]; ring
lemma spinorHermInner_add_left (η₁ η₂ φ : HypSpinor) :
    spinorHermInner (η₁ + η₂) φ = spinorHermInner η₁ φ + spinorHermInner η₂ φ := by
  simp only [spinorHermInner_apply, Pi.add_apply, star_add]; ring
lemma spinorHermInner_add_right (η φ₁ φ₂ : HypSpinor) :
    spinorHermInner η (φ₁ + φ₂) = spinorHermInner η φ₁ + spinorHermInner η φ₂ := by
  simp only [spinorHermInner_apply, Pi.add_apply]; ring
lemma spinorHermInner_smul_left (ϱ : HypNum) (η φ : HypSpinor) :
    spinorHermInner (ϱ • η) φ = star ϱ * spinorHermInner η φ := by
  simp only [spinorHermInner_apply, Pi.smul_apply, smul_eq_mul, star_mul]; ring
lemma spinorHermInner_smul_right (ϱ : HypNum) (η φ : HypSpinor) :
    spinorHermInner η (ϱ • φ) = ϱ * spinorHermInner η φ := by
  simp only [spinorHermInner_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma spinorHermInner_smul_real_left (c : ℝ) (η φ : HypSpinor) :
    spinorHermInner (c • η) φ = c • spinorHermInner η φ := by
  rw [spinorHermInner_apply, Pi.smul_apply, Pi.smul_apply]
  simp only [Algebra.smul_def, star_mul, star_algebraMap_real, spinorHermInner_apply]; ring
lemma spinorHermInner_smul_real_right (c : ℝ) (η φ : HypSpinor) :
    spinorHermInner η (c • φ) = c • spinorHermInner η φ := by
  rw [spinorHermInner_apply, Pi.smul_apply, Pi.smul_apply]
  simp only [Algebra.smul_def, spinorHermInner_apply]; ring

/-- Coordinatewise real-variable derivative `HasSpinorDerivAt φ φ' t` for `φ : ℝ → HypSpinor`. -/
def HasSpinorDerivAt (φ : ℝ → HypSpinor) (φ' : HypSpinor) (t : ℝ) : Prop :=
  ∀ k : Fin 2, HasHypDerivAt (fun s ↦ φ s k) (φ' k) t
lemma hasSpinorDerivAt_def (φ : ℝ → HypSpinor) (φ' : HypSpinor) (t : ℝ) :
    HasSpinorDerivAt φ φ' t = ∀ k : Fin 2, HasHypDerivAt (fun s ↦ φ s k) (φ' k) t := rfl
@[simp, grind =] lemma hasSpinorDerivAt_iff (φ : ℝ → HypSpinor) (φ' : HypSpinor) (t : ℝ) :
    HasSpinorDerivAt φ φ' t ↔ ∀ k : Fin 2, HasHypDerivAt (fun s ↦ φ s k) (φ' k) t := Iff.rfl
lemma HasSpinorDerivAt.unique {φ : ℝ → HypSpinor} {φ₁' φ₂' : HypSpinor} {t : ℝ}
    (h₁ : HasSpinorDerivAt φ φ₁' t) (h₂ : HasSpinorDerivAt φ φ₂' t) : φ₁' = φ₂' :=
  funext fun k ↦ (h₁ k).unique (h₂ k)
lemma HasSpinorDerivAt.congr_deriv {φ : ℝ → HypSpinor} {φ₁' φ₂' : HypSpinor} {t : ℝ}
    (h : HasSpinorDerivAt φ φ₁' t) (heq : φ₁' = φ₂') : HasSpinorDerivAt φ φ₂' t := heq ▸ h
lemma HasSpinorDerivAt.const (c : HypSpinor) (t : ℝ) : HasSpinorDerivAt (fun _ ↦ c) 0 t :=
  fun k ↦ HasHypDerivAt.const (c k) t
lemma HasSpinorDerivAt.add {φ ψ : ℝ → HypSpinor} {φ' ψ' : HypSpinor} {t : ℝ}
    (hφ : HasSpinorDerivAt φ φ' t) (hψ : HasSpinorDerivAt ψ ψ' t) :
    HasSpinorDerivAt (fun s ↦ φ s + ψ s) (φ' + ψ') t := fun k ↦ (hφ k).add (hψ k)
lemma HasSpinorDerivAt.sub {φ ψ : ℝ → HypSpinor} {φ' ψ' : HypSpinor} {t : ℝ}
    (hφ : HasSpinorDerivAt φ φ' t) (hψ : HasSpinorDerivAt ψ ψ' t) :
    HasSpinorDerivAt (fun s ↦ φ s - ψ s) (φ' - ψ') t := fun k ↦ (hφ k).sub (hψ k)
lemma HasSpinorDerivAt.neg {φ : ℝ → HypSpinor} {φ' : HypSpinor} {t : ℝ}
    (hφ : HasSpinorDerivAt φ φ' t) : HasSpinorDerivAt (fun s ↦ -φ s) (-φ') t :=
  fun k ↦ (hφ k).neg
lemma HasSpinorDerivAt.smul {c : ℝ → HypNum} {c' : HypNum} {φ : ℝ → HypSpinor} {φ' : HypSpinor}
    {t : ℝ} (hc : HasHypDerivAt c c' t) (hφ : HasSpinorDerivAt φ φ' t) :
    HasSpinorDerivAt (fun s ↦ c s • φ s) (c' • φ t + c t • φ') t := fun k ↦ hc.mul (hφ k)
lemma HasSpinorDerivAt.smul_real {c : ℝ → ℝ} {c' : ℝ} {φ : ℝ → HypSpinor} {φ' : HypSpinor}
    {t : ℝ} (hc : HasDerivAt c c' t) (hφ : HasSpinorDerivAt φ φ' t) :
    HasSpinorDerivAt (fun s ↦ c s • φ s) (c' • φ t + c t • φ') t := fun k ↦ (hφ k).smul_real hc
lemma hasSpinorDerivAt_spinorMate {φ : ℝ → HypSpinor} {φ' : HypSpinor} {t : ℝ}
    (hφ : HasSpinorDerivAt φ φ' t) :
    HasSpinorDerivAt (fun s ↦ spinorMate (φ s)) (spinorMate φ') t :=
  fun k ↦ by fin_cases k <;> dsimp <;> [exact (hφ 1).star.neg; exact (hφ 0).star]
lemma hasSpinorDerivAt_spinorHermInner {η φ : ℝ → HypSpinor} {η' φ' : HypSpinor} {t : ℝ}
    (hη : HasSpinorDerivAt η η' t) (hφ : HasSpinorDerivAt φ φ' t) :
    HasHypDerivAt (fun s ↦ spinorHermInner (η s) (φ s))
      (spinorHermInner η' (φ t) + spinorHermInner (η t) φ') t :=
  (((hη 0).star.mul (hφ 0)).add ((hη 1).star.mul (hφ 1))).congr_deriv
    (by simp only [spinorHermInner_apply]; ring)

lemma isUnit_spinorHermInner_self_iff (φ : HypSpinor) :
    IsUnit (spinorHermInner φ φ) ↔ spinorNormSq φ ≠ 0 := by
  rw [spinorHermInner_self, QuadraticAlgebra.isUnit_iff_norm_isUnit,
    QuadraticAlgebra.norm_algebraMap, isUnit_iff_ne_zero, ne_eq, sq_eq_zero_iff]
lemma spinorNormSq_smul_eq_spinorHermInner (φ ψ : HypSpinor) :
    spinorNormSq φ • ψ =
      spinorHermInner φ ψ • φ + spinorHermInner (spinorMate φ) ψ • spinorMate φ := by
  funext k; fin_cases k <;> (dsimp; simp only [Algebra.smul_def, map_add,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star, star_neg, star_star]; ring)
lemma spinor_linearIndependent_of_isUnit {φ : HypSpinor} (hφ : IsUnit (spinorHermInner φ φ)) :
    LinearIndependent HypNum ![φ, spinorMate φ] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  rw [Fin.sum_univ_two] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have h0 := congrArg (spinorHermInner φ) hc
  rw [spinorHermInner_zero_right, spinorHermInner_add_right, spinorHermInner_smul_right,
    spinorHermInner_smul_right, spinorHermInner_self_spinorMate, mul_zero, add_zero] at h0
  have h1 := congrArg (spinorHermInner (spinorMate φ)) hc
  rw [spinorHermInner_zero_right, spinorHermInner_add_right, spinorHermInner_smul_right,
    spinorHermInner_smul_right, spinorHermInner_spinorMate_self, mul_zero, zero_add,
    spinorHermInner_spinorMate_spinorMate] at h1
  fin_cases i <;> [exact hφ.mul_left_eq_zero.mp h0; exact hφ.mul_left_eq_zero.mp h1]
lemma eq_smul_add_smul_spinorMate {φ ψ : HypSpinor} {ξ χ : HypNum}
    (hφ : spinorNormSq φ ≠ 0) (hψ : ψ = ξ • φ + χ • spinorMate φ) :
    ξ = (spinorNormSq φ)⁻¹ • spinorHermInner φ ψ ∧
      χ = (spinorNormSq φ)⁻¹ • spinorHermInner (spinorMate φ) ψ := by
  have h0 := congrArg (spinorHermInner φ) hψ
  rw [spinorHermInner_add_right, spinorHermInner_smul_right, spinorHermInner_smul_right,
    spinorHermInner_self_spinorMate, mul_zero, add_zero, spinorHermInner_self] at h0
  have h1 := congrArg (spinorHermInner (spinorMate φ)) hψ
  rw [spinorHermInner_add_right, spinorHermInner_smul_right, spinorHermInner_smul_right,
    spinorHermInner_spinorMate_self, mul_zero, zero_add,
    spinorHermInner_spinorMate_spinorMate, spinorHermInner_self] at h1
  refine ⟨?_, ?_⟩ <;> [have h := congrArg ((spinorNormSq φ)⁻¹ • ·) h0;
      have h := congrArg ((spinorNormSq φ)⁻¹ • ·) h1] <;>
    · simp only [Algebra.smul_def] at h
      rw [mul_comm _ (algebraMap ℝ HypNum (spinorNormSq φ)), ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hφ, map_one, one_mul, ← Algebra.smul_def] at h; exact h.symm
/-- Every spinor `ψ` admits a unique expansion `ξ • φ + χ • φ̂` in the basis `(φ, φ̂)` when
`spinorHermInner φ φ` is a unit. -/
theorem existsUnique_spinor_basis_expansion {φ : HypSpinor} (hφ : IsUnit (spinorHermInner φ φ))
    (ψ : HypSpinor) : ∃! p : HypNum × HypNum, ψ = p.1 • φ + p.2 • spinorMate φ := by
  have hns : spinorNormSq φ ≠ 0 := (isUnit_spinorHermInner_self_iff φ).mp hφ
  let α := (spinorNormSq φ)⁻¹ • spinorHermInner φ ψ
  let β := (spinorNormSq φ)⁻¹ • spinorHermInner (spinorMate φ) ψ
  have hex : ψ = α • φ + β • spinorMate φ := by
    have h := congrArg ((spinorNormSq φ)⁻¹ • ·) (spinorNormSq_smul_eq_spinorHermInner φ ψ)
    rwa [smul_smul, inv_mul_cancel₀ hns, one_smul, smul_add, ← smul_assoc, ← smul_assoc] at h
  exact ⟨(α, β), hex, fun ⟨_, _⟩ hψ ↦ Prod.ext (eq_smul_add_smul_spinorMate hns hψ).1
    (eq_smul_add_smul_spinorMate hns hψ).2⟩

/-- The special hyperbolic unitary group `SU(2, ℍ)` of `2 × 2` matrices over `HypNum`. -/
def specialHypUnitary2 : Set (Matrix (Fin 2) (Fin 2) HypNum) :=
  {U | U * (U.map star)ᵀ = 1 ∧ (U.map star)ᵀ * U = 1 ∧ U.det = 1}
lemma specialHypUnitary2_def :
    specialHypUnitary2 = {U | U * (U.map star)ᵀ = 1 ∧ (U.map star)ᵀ * U = 1 ∧ U.det = 1} := rfl
@[simp, grind =] lemma mem_specialHypUnitary2_iff {U : Matrix (Fin 2) (Fin 2) HypNum} :
    U ∈ specialHypUnitary2 ↔ U * (U.map star)ᵀ = 1 ∧ (U.map star)ᵀ * U = 1 ∧ U.det = 1 := Iff.rfl
private lemma map_star_transpose_mul (U V : Matrix (Fin 2) (Fin 2) HypNum) :
    ((U * V).map star)ᵀ = (V.map star)ᵀ * (U.map star)ᵀ := by
  funext i j; simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
private lemma map_star_transpose_neg (U : Matrix (Fin 2) (Fin 2) HypNum) :
    ((-U).map star)ᵀ = -(U.map star)ᵀ := by funext i j; simp
private lemma map_star_transpose_map_star_transpose (U : Matrix (Fin 2) (Fin 2) HypNum) :
    (((U.map star)ᵀ).map star)ᵀ = U := by funext i j; simp
private lemma det_map_star_transpose (U : Matrix (Fin 2) (Fin 2) HypNum) :
    ((U.map star)ᵀ).det = star U.det := by simp [Matrix.det_fin_two]
lemma one_mem_specialHypUnitary2 : (1 : Matrix (Fin 2) (Fin 2) HypNum) ∈ specialHypUnitary2 := by
  simp [mem_specialHypUnitary2_iff]
lemma mul_mem_specialHypUnitary2 {U V : Matrix (Fin 2) (Fin 2) HypNum}
    (hU : U ∈ specialHypUnitary2) (hV : V ∈ specialHypUnitary2) : U * V ∈ specialHypUnitary2 :=
  ⟨by rw [map_star_transpose_mul, mul_assoc, ← mul_assoc V, hV.1, one_mul, hU.1],
    by rw [map_star_transpose_mul, mul_assoc, ← mul_assoc (U.map star)ᵀ, hU.2.1, one_mul, hV.2.1],
    by rw [Matrix.det_mul, hU.2.2, hV.2.2, one_mul]⟩
lemma neg_mem_specialHypUnitary2 {U : Matrix (Fin 2) (Fin 2) HypNum}
    (hU : U ∈ specialHypUnitary2) : -U ∈ specialHypUnitary2 :=
  ⟨by rw [map_star_transpose_neg, neg_mul_neg, hU.1],
    by rw [map_star_transpose_neg, neg_mul_neg, hU.2.1],
    by rw [Matrix.det_neg, Fintype.card_fin]; simp [hU.2.2]⟩
lemma conjTranspose_mem_specialHypUnitary2 {U : Matrix (Fin 2) (Fin 2) HypNum}
    (hU : U ∈ specialHypUnitary2) : (U.map star)ᵀ ∈ specialHypUnitary2 :=
  ⟨by rw [map_star_transpose_map_star_transpose]; exact hU.2.1,
    by rw [map_star_transpose_map_star_transpose]; exact hU.1,
    by rw [det_map_star_transpose, hU.2.2, star_one]⟩
lemma map_star_transpose_eq_adjugate_of_mem_specialHypUnitary2
    {U : Matrix (Fin 2) (Fin 2) HypNum} (hU : U ∈ specialHypUnitary2) :
    (U.map star)ᵀ = U.adjugate := by
  calc (U.map star)ᵀ = (U.adjugate * U) * (U.map star)ᵀ := by
        rw [Matrix.adjugate_mul, hU.2.2, one_smul, one_mul]
    _ = U.adjugate := by rw [mul_assoc, hU.1, mul_one]
/-- Matrices in `SU(2, ℍ)` preserve the split-Hermitian spinor inner product. -/
theorem spinorHermInner_mulVec_of_mem_specialHypUnitary2
    {U : Matrix (Fin 2) (Fin 2) HypNum} (hU : U ∈ specialHypUnitary2) (η φ : HypSpinor) :
    spinorHermInner (U *ᵥ η) (U *ᵥ φ) = spinorHermInner η φ := by
  have h := fun i j ↦ congrFun (congrFun hU.2.1 i) j
  have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Fin.sum_univ_two] at h00 h01 h10 h11
  simp only [spinorHermInner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul]
  linear_combination (star (η 0) * φ 0) * h00 + (star (η 0) * φ 1) * h01 +
    (star (η 1) * φ 0) * h10 + (star (η 1) * φ 1) * h11
lemma spinorHermInner_mulVec_self_of_mem_specialHypUnitary2
    {U : Matrix (Fin 2) (Fin 2) HypNum} (hU : U ∈ specialHypUnitary2) (η : HypSpinor) :
    spinorHermInner (U *ᵥ η) (U *ᵥ η) = spinorHermInner η η :=
  spinorHermInner_mulVec_of_mem_specialHypUnitary2 hU η η
lemma spinorNormSq_mulVec_of_mem_specialHypUnitary2
    {U : Matrix (Fin 2) (Fin 2) HypNum} (hU : U ∈ specialHypUnitary2) (η : HypSpinor) :
    spinorNormSq (U *ᵥ η) = spinorNormSq η := by
  have h := spinorHermInner_mulVec_self_of_mem_specialHypUnitary2 hU η
  rw [spinorHermInner_self, spinorHermInner_self] at h; exact QuadraticAlgebra.algebraMap_inj.mp h
lemma spinorMate_mulVec_of_mem_specialHypUnitary2
    {U : Matrix (Fin 2) (Fin 2) HypNum} (hU : U ∈ specialHypUnitary2) (η : HypSpinor) :
    spinorMate (U *ᵥ η) = U *ᵥ spinorMate η := by
  have hadj := map_star_transpose_eq_adjugate_of_mem_specialHypUnitary2 hU
  have h := fun i j ↦ congrFun (congrFun hadj i) j
  have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
  simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
  funext k; fin_cases k <;> (dsimp; simp only [spinorMate_zero, spinorMate_one, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, star_add, star_mul])
  · rw [h01, h11]; ring
  · rw [h00, h10]; ring
/-- Diagonal hyperbolic unitary matrix `diag(e^{jθ}, e^{-jθ})` in `SU(2, ℍ)`. -/
noncomputable def diagHypExpMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) HypNum :=
  Matrix.of ![![hypExp θ, 0], ![0, hypExp (-θ)]]
lemma diagHypExpMatrix_mem_specialHypUnitary2 (θ : ℝ) :
    diagHypExpMatrix θ ∈ specialHypUnitary2 := by
  rw [mem_specialHypUnitary2_iff]
  refine ⟨?_, ?_, by simp [diagHypExpMatrix, Matrix.det_fin_two]⟩ <;>
    (funext i j; fin_cases i <;> fin_cases j <;>
      simp [diagHypExpMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← hypExp_neg_eq_star])
/-- Non-identity member `diagHypExpMatrix 1 ∈ SU(2, ℍ)` and non-member `0 ∉ SU(2, ℍ)`. -/
theorem specialHypUnitary2_witnesses :
    (∃ U ∈ specialHypUnitary2, U ≠ 1) ∧
      ∃ U : Matrix (Fin 2) (Fin 2) HypNum, U ∉ specialHypUnitary2 := by
  refine ⟨⟨diagHypExpMatrix 1, diagHypExpMatrix_mem_specialHypUnitary2 1, fun h ↦ ?_⟩,
    (0 : Matrix (Fin 2) (Fin 2) HypNum), fun h ↦
      absurd h.2.2 (by rw [Matrix.det_zero]; exact zero_ne_one)⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) HypNum ↦ (M 0 0).im) h
  simp only [diagHypExpMatrix, Matrix.of_apply, Matrix.cons_val_zero, im_hypExp,
    Matrix.one_apply_eq, QuadraticAlgebra.im_one] at h00
  exact (Real.sinh_pos_iff.mpr one_pos).ne' h00

end SpinorAlgebra

/-! ### 4. Pauli Matrices, Bilinear Identities, Two-to-One Correspondence, and Reconstruction -/

section PauliAndTriads

/-- Hyperbolic Pauli matrix triple `(diag(1, -1), diag(j, j), [[0, -1], [-1, 0]])` for signature
`(+, -, +)`. -/
def printedPauli : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum :=
  ![Matrix.of ![![1, 0], ![0, -1]], Matrix.of ![![hypJ, 0], ![0, hypJ]],
    Matrix.of ![![0, -1], ![-1, 0]]]
/-- `ℝ₁³`-adapted Pauli matrix triple `(σ₂, σ₁, -σ₃)` matching signature `(-, +, +)`. -/
def minkowski3Pauli : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum :=
  ![printedPauli 1, printedPauli 0, -printedPauli 2]
lemma printedPauli_def : printedPauli = ![Matrix.of ![![1, 0], ![0, -1]],
    Matrix.of ![![hypJ, 0], ![0, hypJ]], Matrix.of ![![0, -1], ![-1, 0]]] := rfl
lemma minkowski3Pauli_def :
    minkowski3Pauli = ![printedPauli 1, printedPauli 0, -printedPauli 2] := rfl
@[simp, grind =] lemma printedPauli_zero : printedPauli 0 = Matrix.of ![![1, 0], ![0, -1]] := rfl
@[simp, grind =] lemma printedPauli_one :
    printedPauli 1 = Matrix.of ![![hypJ, 0], ![0, hypJ]] := rfl
@[simp, grind =] lemma printedPauli_two : printedPauli 2 = Matrix.of ![![0, -1], ![-1, 0]] := rfl
@[simp, grind =] lemma minkowski3Pauli_zero : minkowski3Pauli 0 = printedPauli 1 := rfl
@[simp, grind =] lemma minkowski3Pauli_one : minkowski3Pauli 1 = printedPauli 0 := rfl
@[simp, grind =] lemma minkowski3Pauli_two : minkowski3Pauli 2 = -printedPauli 2 := rfl
lemma isSymm_printedPauli (i : Fin 3) : (printedPauli i).IsSymm := by
  funext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;> rfl
lemma isSymm_minkowski3Pauli (i : Fin 3) : (minkowski3Pauli i).IsSymm := by
  funext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;> rfl

/-- Hyperbolic-valued bilinear vector pairing `ηᵗ σ φ` for a matrix triple `σ`. -/
def spinorBilin (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (η φ : HypSpinor) :
    Fin 3 → HypNum := fun i ↦ dotProduct η (σ i *ᵥ φ)
lemma spinorBilin_def (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (η φ : HypSpinor) :
    spinorBilin σ η φ = fun i ↦ dotProduct η (σ i *ᵥ φ) := rfl
@[simp, grind =] lemma spinorBilin_apply (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum)
    (η φ : HypSpinor) (i : Fin 3) : spinorBilin σ η φ i = dotProduct η (σ i *ᵥ φ) := rfl
private lemma spinorBilin_expand (M : Matrix (Fin 2) (Fin 2) HypNum) (η φ : HypSpinor) :
    dotProduct η (M *ᵥ φ) =
      η 0 * (M 0 0 * φ 0 + M 0 1 * φ 1) + η 1 * (M 1 0 * φ 0 + M 1 1 * φ 1) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
lemma spinorBilin_minkowski3Pauli_eq_printedPauli (η φ : HypSpinor) :
    spinorBilin minkowski3Pauli η φ =
      ![spinorBilin printedPauli η φ 1, spinorBilin printedPauli η φ 0,
        -spinorBilin printedPauli η φ 2] := by
  funext i; fin_cases i <;> [rfl; rfl; skip]
  change spinorBilin minkowski3Pauli η φ 2 = -spinorBilin printedPauli η φ 2
  rw [spinorBilin_apply, spinorBilin_expand, spinorBilin_apply, spinorBilin_expand]
  simp [minkowski3Pauli_two]; ring
/-- Symmetry `ηᵗ σ φ = φᵗ σ η` of the spinor bilinear pairing for symmetric matrix triples `σ`. -/
theorem spinorBilin_comm {σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum}
    (hσ : ∀ i : Fin 3, (σ i).IsSymm) (η φ : HypSpinor) :
    spinorBilin σ η φ = spinorBilin σ φ η := by
  funext i; have h01 : σ i 0 1 = σ i 1 0 := congrFun (congrFun (hσ i) 1) 0
  rw [spinorBilin_apply, spinorBilin_expand, spinorBilin_apply, spinorBilin_expand, h01]; ring
lemma spinorBilin_printedPauli_comm (η φ : HypSpinor) :
    spinorBilin printedPauli η φ = spinorBilin printedPauli φ η :=
  spinorBilin_comm isSymm_printedPauli η φ
lemma spinorBilin_minkowski3Pauli_comm (η φ : HypSpinor) :
    spinorBilin minkowski3Pauli η φ = spinorBilin minkowski3Pauli φ η :=
  spinorBilin_comm isSymm_minkowski3Pauli η φ
lemma spinorBilin_add_left (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (η₁ η₂ φ : HypSpinor) :
    spinorBilin σ (η₁ + η₂) φ = spinorBilin σ η₁ φ + spinorBilin σ η₂ φ := by
  funext i; simp only [Pi.add_apply, spinorBilin_apply, add_dotProduct]
lemma spinorBilin_add_right (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (η φ₁ φ₂ : HypSpinor) :
    spinorBilin σ η (φ₁ + φ₂) = spinorBilin σ η φ₁ + spinorBilin σ η φ₂ := by
  funext i; simp only [Pi.add_apply, spinorBilin_apply, Matrix.mulVec_add, dotProduct_add]
lemma spinorBilin_neg_left (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (η φ : HypSpinor) :
    spinorBilin σ (-η) φ = -spinorBilin σ η φ := by
  funext i; simp only [Pi.neg_apply, spinorBilin_apply, neg_dotProduct]
lemma spinorBilin_neg_right (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (η φ : HypSpinor) :
    spinorBilin σ η (-φ) = -spinorBilin σ η φ := by
  funext i; simp only [Pi.neg_apply, spinorBilin_apply, Matrix.mulVec_neg, dotProduct_neg]
lemma spinorBilin_smul_left (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (ϱ : HypNum)
    (η φ : HypSpinor) : spinorBilin σ (ϱ • η) φ = ϱ • spinorBilin σ η φ := by
  funext i; simp only [Pi.smul_apply, spinorBilin_apply, smul_dotProduct]
lemma spinorBilin_smul_right (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (ϱ : HypNum)
    (η φ : HypSpinor) : spinorBilin σ η (ϱ • φ) = ϱ • spinorBilin σ η φ := by
  funext i; simp only [Pi.smul_apply, spinorBilin_apply, Matrix.mulVec_smul, dotProduct_smul]
lemma spinorBilin_smul_real_left (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (c : ℝ)
    (η φ : HypSpinor) : spinorBilin σ (c • η) φ = c • spinorBilin σ η φ := by
  funext i; rw [Pi.smul_apply, spinorBilin_apply, spinorBilin_expand, spinorBilin_apply,
    spinorBilin_expand]; simp only [Pi.smul_apply, Algebra.smul_def]; ring
lemma spinorBilin_smul_real_right (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (c : ℝ)
    (η φ : HypSpinor) : spinorBilin σ η (c • φ) = c • spinorBilin σ η φ := by
  funext i; rw [Pi.smul_apply, spinorBilin_apply, spinorBilin_expand, spinorBilin_apply,
    spinorBilin_expand]; simp only [Pi.smul_apply, Algebra.smul_def]; ring

lemma hasSpinorDerivAt_spinorBilin (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum)
    {η φ : ℝ → HypSpinor} {η' φ' : HypSpinor} {t : ℝ}
    (hη : HasSpinorDerivAt η η' t) (hφ : HasSpinorDerivAt φ φ' t) (i : Fin 3) :
    HasHypDerivAt (fun s ↦ spinorBilin σ (η s) (φ s) i)
      (spinorBilin σ η' (φ t) i + spinorBilin σ (η t) φ' i) t := by
  have mc : ∀ (r c : Fin 2) {f : ℝ → HypNum} {f' : HypNum}, HasHypDerivAt f f' t →
      HasHypDerivAt (fun s ↦ σ i r c * f s) (0 * f t + σ i r c * f') t := fun r c {_ _} h ↦
    (HasHypDerivAt.const (σ i r c) t).mul h
  have ht0 := (hη 0).mul ((mc 0 0 (hφ 0)).add (mc 0 1 (hφ 1)))
  have ht1 := (hη 1).mul ((mc 1 0 (hφ 0)).add (mc 1 1 (hφ 1)))
  rw [show (fun s ↦ spinorBilin σ (η s) (φ s) i) = fun s ↦ η s 0 * (σ i 0 0 * φ s 0 +
      σ i 0 1 * φ s 1) + η s 1 * (σ i 1 0 * φ s 0 + σ i 1 1 * φ s 1) by
    funext s; rw [spinorBilin_apply, spinorBilin_expand]]
  exact (ht0.add ht1).congr_deriv (by simp only [spinorBilin_apply, spinorBilin_expand]; ring)
lemma hasSpinorDerivAt_spinorBilin_self {σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum}
    (hσ : ∀ i : Fin 3, (σ i).IsSymm) {η : ℝ → HypSpinor} {η' : HypSpinor} {t : ℝ}
    (hη : HasSpinorDerivAt η η' t) (i : Fin 3) :
    HasHypDerivAt (fun s ↦ spinorBilin σ (η s) (η s) i)
      ((2 : ℝ) • spinorBilin σ (η t) η' i) t :=
  (hasSpinorDerivAt_spinorBilin σ hη hη i).congr_deriv
    (by rw [congrFun (spinorBilin_comm hσ η' (η t)) i, two_smul])

/-- Conjugation identity `star (ηᵗ printedPauli φ) = -η̂ᵗ printedPauli φ̂`. -/
theorem star_spinorBilin_printedPauli (η φ : HypSpinor) (i : Fin 3) :
    star (spinorBilin printedPauli η φ i) =
      -spinorBilin printedPauli (spinorMate η) (spinorMate φ) i := by
  fin_cases i <;>
    (rw [spinorBilin_apply, spinorBilin_expand, spinorBilin_apply, spinorBilin_expand]; dsimp; simp)
/-- Conjugation identity `star (ηᵗ minkowski3Pauli φ) = -η̂ᵗ minkowski3Pauli φ̂`. -/
theorem star_spinorBilin_minkowski3Pauli (η φ : HypSpinor) (i : Fin 3) :
    star (spinorBilin minkowski3Pauli η φ i) =
      -spinorBilin minkowski3Pauli (spinorMate η) (spinorMate φ) i := by
  fin_cases i <;>
    (rw [spinorBilin_apply, spinorBilin_expand, spinorBilin_apply, spinorBilin_expand]; dsimp; simp)
lemma im_neg_spinorBilin_printedPauli_spinorMate_self (η : HypSpinor) (i : Fin 3) :
    (-spinorBilin printedPauli (spinorMate η) η i).im = 0 := by
  have h := star_spinorBilin_printedPauli (spinorMate η) η i
  simp only [spinorMate_spinorMate, spinorBilin_neg_left, spinorBilin_printedPauli_comm,
    Pi.neg_apply, neg_neg] at h
  have him := congrArg QuadraticAlgebra.im h; simp only [QuadraticAlgebra.im_star] at him
  rw [QuadraticAlgebra.im_neg, spinorBilin_printedPauli_comm]; linarith
lemma im_neg_spinorBilin_minkowski3Pauli_spinorMate_self (η : HypSpinor) (i : Fin 3) :
    (-spinorBilin minkowski3Pauli (spinorMate η) η i).im = 0 := by
  have h := star_spinorBilin_minkowski3Pauli (spinorMate η) η i
  simp only [spinorMate_spinorMate, spinorBilin_neg_left, spinorBilin_minkowski3Pauli_comm,
    Pi.neg_apply, neg_neg] at h
  have him := congrArg QuadraticAlgebra.im h; simp only [QuadraticAlgebra.im_star] at him
  rw [QuadraticAlgebra.im_neg, spinorBilin_minkowski3Pauli_comm]; linarith

/-- Coordinate expansion of `ηᵗ printedPauli η = (η₀² - η₁², j(η₀² + η₁²), -2 η₀ η₁)`. -/
theorem spinorBilin_printedPauli_self (η : HypSpinor) :
    spinorBilin printedPauli η η =
      ![η 0 ^ 2 - η 1 ^ 2, hypJ * (η 0 ^ 2 + η 1 ^ 2), -(2 * η 0 * η 1)] := by
  funext i; fin_cases i <;> (rw [spinorBilin_apply, spinorBilin_expand]; dsimp; simp; ring)
/-- Coordinate expansion of `-η̂ᵗ printedPauli η`. -/
theorem neg_spinorBilin_printedPauli_spinorMate_self (η : HypSpinor) :
    -spinorBilin printedPauli (spinorMate η) η =
      ![η 0 * star (η 1) + star (η 0) * η 1, hypJ * (η 0 * star (η 1) - star (η 0) * η 1),
        algebraMap ℝ HypNum (QuadraticAlgebra.norm (η 0) - QuadraticAlgebra.norm (η 1))] := by
  funext i; fin_cases i <;>
    (rw [Pi.neg_apply, spinorBilin_apply, spinorBilin_expand]; dsimp
     simp [map_sub, QuadraticAlgebra.algebraMap_norm_eq_mul_star]; ring)
/-- Coordinate expansion of `ηᵗ minkowski3Pauli η = (j(η₀² + η₁²), η₀² - η₁², 2 η₀ η₁)`. -/
theorem spinorBilin_minkowski3Pauli_self (η : HypSpinor) :
    spinorBilin minkowski3Pauli η η =
      ![hypJ * (η 0 ^ 2 + η 1 ^ 2), η 0 ^ 2 - η 1 ^ 2, 2 * η 0 * η 1] := by
  rw [spinorBilin_minkowski3Pauli_eq_printedPauli, spinorBilin_printedPauli_self]
  funext i; fin_cases i <;> simp
/-- Coordinate expansion of `-η̂ᵗ minkowski3Pauli η`. -/
theorem neg_spinorBilin_minkowski3Pauli_spinorMate_self (η : HypSpinor) :
    -spinorBilin minkowski3Pauli (spinorMate η) η =
      ![hypJ * (η 0 * star (η 1) - star (η 0) * η 1), η 0 * star (η 1) + star (η 0) * η 1,
        algebraMap ℝ HypNum (QuadraticAlgebra.norm (η 1) - QuadraticAlgebra.norm (η 0))] := by
  funext i; fin_cases i <;>
    (rw [Pi.neg_apply, spinorBilin_apply, spinorBilin_expand]; dsimp
     simp [map_sub, QuadraticAlgebra.algebraMap_norm_eq_mul_star]; ring)

/-- First real triad vector `Re(ηᵗ printedPauli η)` induced by `printedPauli`. -/
def printedSpinorVecA (η : HypSpinor) : Fin 3 → ℝ := reVec3 (spinorBilin printedPauli η η)
/-- Second real triad vector `Im(ηᵗ printedPauli η)` induced by `printedPauli`. -/
def printedSpinorVecB (η : HypSpinor) : Fin 3 → ℝ := imVec3 (spinorBilin printedPauli η η)
/-- Third real triad vector `Re(-η̂ᵗ printedPauli η)` induced by `printedPauli`. -/
def printedSpinorVecC (η : HypSpinor) : Fin 3 → ℝ :=
  reVec3 (-spinorBilin printedPauli (spinorMate η) η)
lemma printedSpinorVecA_def (η : HypSpinor) :
    printedSpinorVecA η = reVec3 (spinorBilin printedPauli η η) := rfl
lemma printedSpinorVecB_def (η : HypSpinor) :
    printedSpinorVecB η = imVec3 (spinorBilin printedPauli η η) := rfl
lemma printedSpinorVecC_def (η : HypSpinor) :
    printedSpinorVecC η = reVec3 (-spinorBilin printedPauli (spinorMate η) η) := rfl
lemma ofRealVec3_printedSpinorVecA_add_hypJ_smul_printedSpinorVecB (η : HypSpinor) :
    ofRealVec3 (printedSpinorVecA η) + hypJ • ofRealVec3 (printedSpinorVecB η) =
      spinorBilin printedPauli η η :=
  (vec3_eq_ofRealVec3_add_hypJ_smul (spinorBilin printedPauli η η)).symm
lemma ofRealVec3_printedSpinorVecC (η : HypSpinor) :
    ofRealVec3 (printedSpinorVecC η) = -spinorBilin printedPauli (spinorMate η) η := by
  funext i; ext; · simp [printedSpinorVecC_def]
  · simp only [ofRealVec3_apply, QuadraticAlgebra.algebraMap_im]
    exact (im_neg_spinorBilin_printedPauli_spinorMate_self η i).symm
lemma printedSpinorVecA_eq (η : HypSpinor) : printedSpinorVecA η =
    ![(η 0).re ^ 2 + (η 0).im ^ 2 - (η 1).re ^ 2 - (η 1).im ^ 2,
      2 * ((η 0).re * (η 0).im + (η 1).re * (η 1).im),
      -2 * ((η 0).re * (η 1).re + (η 0).im * (η 1).im)] := by
  ext i; fin_cases i <;> (dsimp; simp [printedSpinorVecA_def, spinorBilin_printedPauli_self,
    hypJ_def, sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring)
lemma printedSpinorVecB_eq (η : HypSpinor) : printedSpinorVecB η =
    ![2 * ((η 0).re * (η 0).im - (η 1).re * (η 1).im),
      (η 0).re ^ 2 + (η 0).im ^ 2 + (η 1).re ^ 2 + (η 1).im ^ 2,
      -2 * ((η 0).re * (η 1).im + (η 0).im * (η 1).re)] := by
  ext i; fin_cases i <;> (dsimp; simp [printedSpinorVecB_def, spinorBilin_printedPauli_self,
    hypJ_def, sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring)
lemma printedSpinorVecC_eq (η : HypSpinor) : printedSpinorVecC η =
    ![2 * ((η 0).re * (η 1).re - (η 0).im * (η 1).im),
      2 * ((η 0).im * (η 1).re - (η 0).re * (η 1).im),
      ((η 0).re ^ 2 - (η 0).im ^ 2) - ((η 1).re ^ 2 - (η 1).im ^ 2)] := by
  ext i; fin_cases i
  · dsimp; simp [printedSpinorVecC_def, neg_spinorBilin_printedPauli_spinorMate_self]; ring
  · dsimp
    simp [printedSpinorVecC_def, neg_spinorBilin_printedPauli_spinorMate_self, hypJ_def]; ring
  · dsimp; simp only [printedSpinorVecC_def, reVec3_apply,
      neg_spinorBilin_printedPauli_spinorMate_self, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, QuadraticAlgebra.algebraMap_re, SplitComplex.norm_eq_re_sq_sub_im_sq]
/-- Isotropy of `ηᵗ printedPauli η` with respect to signature `(+, -, +)`. -/
theorem printedSpinorVec_isotropic (η : HypSpinor) :
    (spinorBilin printedPauli η η 0) ^ 2 - (spinorBilin printedPauli η η 1) ^ 2 +
      (spinorBilin printedPauli η η 2) ^ 2 = 0 := by
  rw [spinorBilin_printedPauli_self]; simp
  have hj := hypJ_sq; linear_combination -(η 0 ^ 2 + η 1 ^ 2) ^ 2 * hj
/-- Pseudo-orthogonality of `(printedSpinorVecA, printedSpinorVecB, printedSpinorVecC)` for
signature `(+, -, +)`. -/
theorem printedSpinorVec_pseudoOrthonormal (η : HypSpinor) :
    let ε := PseudoEuclidean.singleTimelikeSign (1 : Fin 3)
    PseudoEuclidean.signedInner ε (printedSpinorVecA η) (printedSpinorVecA η) =
        spinorNormSq η ^ 2 ∧
      PseudoEuclidean.signedInner ε (printedSpinorVecB η) (printedSpinorVecB η) =
        -(spinorNormSq η ^ 2) ∧
      PseudoEuclidean.signedInner ε (printedSpinorVecC η) (printedSpinorVecC η) =
        spinorNormSq η ^ 2 ∧
      PseudoEuclidean.signedInner ε (printedSpinorVecA η) (printedSpinorVecB η) = 0 ∧
      PseudoEuclidean.signedInner ε (printedSpinorVecA η) (printedSpinorVecC η) = 0 ∧
      PseudoEuclidean.signedInner ε (printedSpinorVecB η) (printedSpinorVecC η) = 0 := by
  simp only [PseudoEuclidean.signedInner_apply, Fin.sum_univ_three,
    PseudoEuclidean.singleTimelikeSign_apply, Fin.isValue, ite_mul, neg_mul, one_mul,
    printedSpinorVecA_eq, printedSpinorVecB_eq, printedSpinorVecC_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    spinorNormSq_eq_re_im]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; ring)
lemma minkowski3Inner_printedSpinorVecB_self (η : HypSpinor) :
    minkowski3Inner (printedSpinorVecB η) (printedSpinorVecB η) =
      2 * (printedSpinorVecB η 2) ^ 2 + spinorNormSq η ^ 2 := by
  simp [printedSpinorVecB_eq, SplitComplex.norm_eq_re_sq_sub_im_sq]; ring
/-- No unit spinor maps into `hyperbolic2` (`H₀²` in `ℝ₁³`) via `printedSpinorVecB`. -/
theorem printedSpinorVecB_not_mem_hyperbolic2 {η : HypSpinor} (hη : spinorNormSq η = 1) :
    printedSpinorVecB η ∉ hyperbolic2 := by
  rw [mem_hyperbolic2_iff, minkowski3Inner_printedSpinorVecB_self, hη]
  nlinarith [sq_nonneg (printedSpinorVecB η 2)]
/-- Counterexample unit spinor `η₀ = (1, 1 + j)ᵗ` showing `printedPauli` fails to form a
pseudo-orthonormal triad in `ℝ₁³` of signature `(-, +, +)`. -/
theorem printedPauli_minkowski3_counterexample :
    let η₀ : HypSpinor := ![⟨1, 0⟩, ⟨1, 1⟩]
    spinorNormSq η₀ = 1 ∧
      minkowski3Inner (printedSpinorVecA η₀) (printedSpinorVecA η₀) = 7 ∧
      minkowski3Inner (printedSpinorVecB η₀) (printedSpinorVecB η₀) = 9 ∧
      minkowski3Inner (printedSpinorVecC η₀) (printedSpinorVecC η₀) = 1 ∧
      minkowski3Inner (printedSpinorVecA η₀) (printedSpinorVecB η₀) = 8 ∧
      minkowski3Inner (printedSpinorVecA η₀) (printedSpinorVecC η₀) = -4 ∧
      minkowski3Inner (printedSpinorVecB η₀) (printedSpinorVecC η₀) = -4 ∧
      printedSpinorVecA η₀ ∉ deSitter2 ∧ printedSpinorVecB η₀ ∉ hyperbolic2 ∧
      minkowski3Cross (printedSpinorVecA η₀) (printedSpinorVecB η₀) ≠ printedSpinorVecC η₀ := by
  intro η₀
  have hre0 : (η₀ 0).re = 1 := rfl; have him0 : (η₀ 0).im = 0 := rfl
  have hre1 : (η₀ 1).re = 1 := rfl; have him1 : (η₀ 1).im = 1 := rfl
  have hnorm : spinorNormSq η₀ = 1 := by
    rw [spinorNormSq_eq_re_im, hre0, him0, hre1, him1]; norm_num
  have hAeq : printedSpinorVecA η₀ = ![-1, 2, -2] := by
    ext i; fin_cases i <;> simp [printedSpinorVecA_eq, hre0, him0, hre1, him1]
  have hBeq : printedSpinorVecB η₀ = ![-2, 3, -2] := by
    ext i; fin_cases i <;> simp [printedSpinorVecB_eq, hre0, him0, hre1, him1]; norm_num
  have hCeq : printedSpinorVecC η₀ = ![2, -2, 1] := by
    ext i; fin_cases i <;> simp [printedSpinorVecC_eq, hre0, him0, hre1, him1]
  refine ⟨hnorm, by simp [hAeq]; norm_num, by simp [hBeq]; norm_num, by simp [hCeq],
    by simp [hAeq, hBeq]; norm_num, by simp [hAeq, hCeq]; norm_num, by simp [hBeq, hCeq]; norm_num,
    by simp [mem_deSitter2_iff, hAeq]; norm_num, printedSpinorVecB_not_mem_hyperbolic2 hnorm, ?_⟩
  intro hcr; have h0 := congrFun hcr 0; simp [hAeq, hBeq, hCeq] at h0; norm_num at h0

/-- First `ℝ₁³`-compatible triad vector `Re(ηᵗ minkowski3Pauli η)`. -/
def spinorVecA (η : HypSpinor) : Fin 3 → ℝ := reVec3 (spinorBilin minkowski3Pauli η η)
/-- Second `ℝ₁³`-compatible triad vector `Im(ηᵗ minkowski3Pauli η)`. -/
def spinorVecB (η : HypSpinor) : Fin 3 → ℝ := imVec3 (spinorBilin minkowski3Pauli η η)
/-- Third `ℝ₁³`-compatible triad vector `Re(-η̂ᵗ minkowski3Pauli η)`. -/
def spinorVecC (η : HypSpinor) : Fin 3 → ℝ := reVec3 (-spinorBilin minkowski3Pauli (spinorMate η) η)
lemma spinorVecA_def (η : HypSpinor) : spinorVecA η = reVec3 (spinorBilin minkowski3Pauli η η) :=
  rfl
lemma spinorVecB_def (η : HypSpinor) : spinorVecB η = imVec3 (spinorBilin minkowski3Pauli η η) :=
  rfl
lemma spinorVecC_def (η : HypSpinor) :
    spinorVecC η = reVec3 (-spinorBilin minkowski3Pauli (spinorMate η) η) := rfl
lemma ofRealVec3_spinorVecA_add_hypJ_smul_spinorVecB (η : HypSpinor) :
    ofRealVec3 (spinorVecA η) + hypJ • ofRealVec3 (spinorVecB η) =
      spinorBilin minkowski3Pauli η η :=
  (vec3_eq_ofRealVec3_add_hypJ_smul (spinorBilin minkowski3Pauli η η)).symm
lemma ofRealVec3_spinorVecC (η : HypSpinor) :
    ofRealVec3 (spinorVecC η) = -spinorBilin minkowski3Pauli (spinorMate η) η := by
  funext i; ext; · simp [spinorVecC_def]
  · simp only [ofRealVec3_apply, QuadraticAlgebra.algebraMap_im]
    exact (im_neg_spinorBilin_minkowski3Pauli_spinorMate_self η i).symm
lemma spinorVecA_eq (η : HypSpinor) : spinorVecA η =
    ![2 * ((η 0).re * (η 0).im + (η 1).re * (η 1).im),
      (η 0).re ^ 2 + (η 0).im ^ 2 - (η 1).re ^ 2 - (η 1).im ^ 2,
      2 * ((η 0).re * (η 1).re + (η 0).im * (η 1).im)] := by
  ext i; fin_cases i <;> (dsimp; simp [spinorVecA_def, spinorBilin_minkowski3Pauli_self,
    hypJ_def, sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring)
lemma spinorVecB_eq (η : HypSpinor) : spinorVecB η =
    ![(η 0).re ^ 2 + (η 0).im ^ 2 + (η 1).re ^ 2 + (η 1).im ^ 2,
      2 * ((η 0).re * (η 0).im - (η 1).re * (η 1).im),
      2 * ((η 0).re * (η 1).im + (η 0).im * (η 1).re)] := by
  ext i; fin_cases i <;> (dsimp; simp [spinorVecB_def, spinorBilin_minkowski3Pauli_self,
    hypJ_def, sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring)
lemma spinorVecC_eq (η : HypSpinor) : spinorVecC η =
    ![2 * ((η 0).im * (η 1).re - (η 0).re * (η 1).im),
      2 * ((η 0).re * (η 1).re - (η 0).im * (η 1).im),
      ((η 1).re ^ 2 - (η 1).im ^ 2) - ((η 0).re ^ 2 - (η 0).im ^ 2)] := by
  ext i; fin_cases i
  · dsimp; simp [spinorVecC_def, neg_spinorBilin_minkowski3Pauli_spinorMate_self, hypJ_def]; ring
  · dsimp; simp [spinorVecC_def, neg_spinorBilin_minkowski3Pauli_spinorMate_self]; ring
  · dsimp; simp only [spinorVecC_def, reVec3_apply,
      neg_spinorBilin_minkowski3Pauli_spinorMate_self, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, QuadraticAlgebra.algebraMap_re, SplitComplex.norm_eq_re_sq_sub_im_sq]
lemma ofRealVec3_spinorVecA_eq (η : HypSpinor) :
    ofRealVec3 (spinorVecA η) =
      (2⁻¹ : ℝ) • (spinorBilin minkowski3Pauli η η -
        spinorBilin minkowski3Pauli (spinorMate η) (spinorMate η)) := by
  funext i; have hsub := congrArg Neg.neg (star_spinorBilin_minkowski3Pauli η η i)
  rw [neg_neg] at hsub
  rw [Pi.smul_apply, Pi.sub_apply, ← hsub, sub_neg_eq_add, ← algebraMap_re_eq_half_add_star]; rfl
lemma ofRealVec3_spinorVecB_eq (η : HypSpinor) :
    ofRealVec3 (spinorVecB η) =
      (2⁻¹ : ℝ) • (hypJ • (spinorBilin minkowski3Pauli η η +
        spinorBilin minkowski3Pauli (spinorMate η) (spinorMate η))) := by
  funext i; have hsub := congrArg Neg.neg (star_spinorBilin_minkowski3Pauli η η i)
  rw [neg_neg] at hsub
  rw [Pi.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hsub, ← sub_eq_add_neg,
    ← algebraMap_im_eq_half_hypJ_mul_sub_star]; rfl
@[simp, grind =] lemma spinorVecA_neg (η : HypSpinor) : spinorVecA (-η) = spinorVecA η := by
  simp [spinorVecA_def, spinorBilin_neg_left, spinorBilin_neg_right]
@[simp, grind =] lemma spinorVecB_neg (η : HypSpinor) : spinorVecB (-η) = spinorVecB η := by
  simp [spinorVecB_def, spinorBilin_neg_left, spinorBilin_neg_right]
@[simp, grind =] lemma spinorVecC_neg (η : HypSpinor) : spinorVecC (-η) = spinorVecC η := by
  simp [spinorVecC_def, spinorMate_neg, spinorBilin_neg_left, spinorBilin_neg_right]
lemma spinorBilin_hypExp_smul (σ : Fin 3 → Matrix (Fin 2) (Fin 2) HypNum) (θ : ℝ)
    (η : HypSpinor) :
    spinorBilin σ (hypExp (θ / 2) • η) (hypExp (θ / 2) • η) =
      hypExp θ • spinorBilin σ η η := by
  rw [spinorBilin_smul_left, spinorBilin_smul_right, smul_smul, ← hypExp_add, add_halves]
lemma spinorVecA_hypExp_smul (θ : ℝ) (η : HypSpinor) :
    spinorVecA (hypExp (θ / 2) • η) =
      Real.cosh θ • spinorVecA η + Real.sinh θ • spinorVecB η := by
  ext i; have hre := congrArg QuadraticAlgebra.re
    (congrFun (spinorBilin_hypExp_smul minkowski3Pauli θ η) i)
  simpa [spinorVecA_def, spinorVecB_def, reVec3_apply, imVec3_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, QuadraticAlgebra.re_mul, re_hypExp, im_hypExp] using hre
lemma spinorVecB_hypExp_smul (θ : ℝ) (η : HypSpinor) :
    spinorVecB (hypExp (θ / 2) • η) =
      Real.sinh θ • spinorVecA η + Real.cosh θ • spinorVecB η := by
  ext i; have him := congrArg QuadraticAlgebra.im
    (congrFun (spinorBilin_hypExp_smul minkowski3Pauli θ η) i)
  simp only [spinorVecA_def, spinorVecB_def, reVec3_apply, imVec3_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, QuadraticAlgebra.im_mul, re_hypExp, im_hypExp] at him ⊢; linarith
lemma spinorVecC_hypExp_smul (θ : ℝ) (η : HypSpinor) :
    spinorVecC (hypExp (θ / 2) • η) = spinorVecC η := by
  ext i; have h0 : spinorBilin minkowski3Pauli (spinorMate (hypExp (θ / 2) • η))
      (hypExp (θ / 2) • η) = spinorBilin minkowski3Pauli (spinorMate η) η := by
    rw [spinorMate_smul, ← hypExp_neg_eq_star, spinorBilin_smul_left, spinorBilin_smul_right,
      smul_smul, hypExp_neg_mul, one_smul]
  exact congrArg (fun x : HypNum ↦ x.re) (congrFun (congrArg Neg.neg h0) i)
lemma spinorVecB_zero_nonneg (η : HypSpinor) : 0 ≤ spinorVecB η 0 := by
  simp only [spinorVecB_eq, Matrix.cons_val_zero]; positivity
lemma spinorVecB_zero_pos_of_normSq_eq_one {η : HypSpinor} (hη : spinorNormSq η = 1) :
    0 < spinorVecB η 0 := by
  rw [spinorNormSq_eq_re_im] at hη; simp only [spinorVecB_eq, Matrix.cons_val_zero]
  nlinarith [sq_nonneg (η 0).im, sq_nonneg (η 1).im]
lemma minkowski3Inner_spinorVecA_self (η : HypSpinor) :
    minkowski3Inner (spinorVecA η) (spinorVecA η) = spinorNormSq η ^ 2 := by
  simp [spinorVecA_eq, SplitComplex.norm_eq_re_sq_sub_im_sq]; ring
lemma minkowski3Inner_spinorVecB_self (η : HypSpinor) :
    minkowski3Inner (spinorVecB η) (spinorVecB η) = -(spinorNormSq η ^ 2) := by
  simp [spinorVecB_eq, SplitComplex.norm_eq_re_sq_sub_im_sq]; ring
lemma minkowski3Inner_spinorVecC_self (η : HypSpinor) :
    minkowski3Inner (spinorVecC η) (spinorVecC η) = spinorNormSq η ^ 2 := by
  simp [spinorVecC_eq, SplitComplex.norm_eq_re_sq_sub_im_sq]; ring
lemma minkowski3Inner_spinorVecA_spinorVecB (η : HypSpinor) :
    minkowski3Inner (spinorVecA η) (spinorVecB η) = 0 := by
  simp [spinorVecA_eq, spinorVecB_eq]; ring
lemma minkowski3Inner_spinorVecA_spinorVecC (η : HypSpinor) :
    minkowski3Inner (spinorVecA η) (spinorVecC η) = 0 := by
  simp [spinorVecA_eq, spinorVecC_eq]; ring
lemma minkowski3Inner_spinorVecB_spinorVecC (η : HypSpinor) :
    minkowski3Inner (spinorVecB η) (spinorVecC η) = 0 := by
  simp [spinorVecB_eq, spinorVecC_eq]; ring
lemma minkowski3Cross_spinorVecA_spinorVecB (η : HypSpinor) :
    minkowski3Cross (spinorVecA η) (spinorVecB η) = spinorNormSq η • spinorVecC η := by
  ext i; fin_cases i <;> (dsimp; simp [spinorVecA_eq, spinorVecB_eq, spinorVecC_eq,
    SplitComplex.norm_eq_re_sq_sub_im_sq]; ring)
/-- Every unit spinor `η` (`spinorNormSq η = 1`) induces a pseudo-orthonormal triad
`(a, b, c)` in `ℝ₁³` with `(a, b) ∈ Δ₁`, `c ∈ S₁²`, and `a × b = c`. -/
theorem spinorVec_mem_delta1_of_normSq_eq_one {η : HypSpinor} (hη : spinorNormSq η = 1) :
    spinorVecA η ∈ deSitter2 ∧ spinorVecB η ∈ hyperbolic2 ∧
      (spinorVecA η, spinorVecB η) ∈ delta1 ∧ spinorVecC η ∈ deSitter2 ∧
      minkowski3Cross (spinorVecA η) (spinorVecB η) = spinorVecC η := by
  have ha : spinorVecA η ∈ deSitter2 := by
    rw [mem_deSitter2_iff, minkowski3Inner_spinorVecA_self, hη, one_pow]
  have hb : spinorVecB η ∈ hyperbolic2 := by
    rw [mem_hyperbolic2_iff, minkowski3Inner_spinorVecB_self, hη, one_pow]
  exact ⟨ha, hb, ⟨Or.inl ⟨ha, hb⟩, minkowski3Inner_spinorVecA_spinorVecB η⟩,
    by rw [mem_deSitter2_iff, minkowski3Inner_spinorVecC_self, hη, one_pow],
    by rw [minkowski3Cross_spinorVecA_spinorVecB, hη, one_smul]⟩
/-- Isotropy `-(ηᵗ σ η)₀² + (ηᵗ σ η)₁² + (ηᵗ σ η)₂² = 0` for `minkowski3Pauli` in `ℝ₁³`. -/
theorem spinorVec_isotropic (η : HypSpinor) :
    -(spinorBilin minkowski3Pauli η η 0) ^ 2 + (spinorBilin minkowski3Pauli η η 1) ^ 2 +
      (spinorBilin minkowski3Pauli η η 2) ^ 2 = 0 := by
  rw [spinorBilin_minkowski3Pauli_self]; simp
  have hj := hypJ_sq; linear_combination -(η 0 ^ 2 + η 1 ^ 2) ^ 2 * hj

private lemma hyp_two_cancel {x y : HypNum} (h : 2 * x = 2 * y) : x = y := by
  have h2 : algebraMap ℝ HypNum (2⁻¹ : ℝ) * 2 = 1 := by
    rw [show (2 : HypNum) = algebraMap ℝ HypNum 2 from rfl, ← map_mul]; norm_num
  calc x = algebraMap ℝ HypNum 2⁻¹ * (2 * x) := by rw [← mul_assoc, h2, one_mul]
    _ = y := by rw [h, ← mul_assoc, h2, one_mul]

/-- The quadratic spinor bilinear vector `ηᵗ minkowski3Pauli η` vanishes iff `η = 0`. -/
theorem spinorBilin_minkowski3Pauli_self_eq_zero_iff (η : HypSpinor) :
    spinorBilin minkowski3Pauli η η = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; funext i; fin_cases i <;> simp⟩
  have h0 := congrArg (hypJ * ·) (congrFun h 0); have h1 := congrFun h 1
  simp only [spinorBilin_minkowski3Pauli_self, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, mul_zero] at h0 h1
  rw [← mul_assoc, hypJ_mul_hypJ, one_mul] at h0
  have hsq0 := hyp_two_cancel (by linear_combination h0 + h1 : 2 * η 0 ^ 2 = 2 * 0)
  have hsq1 := hyp_two_cancel (by linear_combination h0 - h1 : 2 * η 1 ^ 2 = 2 * 0)
  funext k; fin_cases k <;> exact (hypNum_sq_eq_zero_iff _).mp (by assumption)
/-- Matrices in `SU(2, ℍ)` preserve the Minkowski squared norms of `(a, b, c)`. -/
theorem spinorVec_norm_mulVec_of_mem_specialHypUnitary2
    {U : Matrix (Fin 2) (Fin 2) HypNum} (hU : U ∈ specialHypUnitary2) (η : HypSpinor) :
    minkowski3Inner (spinorVecA (U *ᵥ η)) (spinorVecA (U *ᵥ η)) =
        minkowski3Inner (spinorVecA η) (spinorVecA η) ∧
      minkowski3Inner (spinorVecB (U *ᵥ η)) (spinorVecB (U *ᵥ η)) =
        minkowski3Inner (spinorVecB η) (spinorVecB η) ∧
      minkowski3Inner (spinorVecC (U *ᵥ η)) (spinorVecC (U *ᵥ η)) =
        minkowski3Inner (spinorVecC η) (spinorVecC η) := by
  simp only [minkowski3Inner_spinorVecA_self, minkowski3Inner_spinorVecB_self,
    minkowski3Inner_spinorVecC_self, spinorNormSq_mulVec_of_mem_specialHypUnitary2 hU η, and_self]

private lemma null_quad_four_solve0 (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ) (ha₀ : a₀ ≠ 0)
    (haa : a₀ ^ 2 = c₀ ^ 2) (hbb : b₀ ^ 2 = d₀ ^ 2) (hac : a₀ * a₁ = c₀ * c₁)
    (had : a₀ * b₁ = c₀ * d₁) (hdet : a₀ * b₀ - a₁ * b₁ = c₀ * d₀ - c₁ * d₁) :
    (a₀ = c₀ ∧ b₀ = d₀ ∧ a₁ = c₁ ∧ b₁ = d₁) ∨
      (a₀ = -c₀ ∧ b₀ = -d₀ ∧ a₁ = -c₁ ∧ b₁ = -d₁) := by
  have pos : ∀ c₀' c₁' d₀' d₁' : ℝ, a₀ = c₀' → b₀ ^ 2 = d₀' ^ 2 → a₀ * a₁ = c₀' * c₁' →
      a₀ * b₁ = c₀' * d₁' → a₀ * b₀ - a₁ * b₁ = c₀' * d₀' - c₁' * d₁' →
      a₀ = c₀' ∧ b₀ = d₀' ∧ a₁ = c₁' ∧ b₁ = d₁' := fun c₀' c₁' d₀' d₁' h0 hbd hc hd he ↦ by
    rw [← h0] at hc hd; have h1 := mul_left_cancel₀ ha₀ hc; have h2 := mul_left_cancel₀ ha₀ hd
    refine ⟨h0, ?_, h1, h2⟩; rcases sq_eq_sq_iff_eq_or_eq_neg.mp hbd with hb | hb; · exact hb
    · rw [h0, hb, h1, h2] at he; rcases mul_eq_zero.mp (by linarith : c₀' * d₀' = 0) with hc' | hd'
      · exact absurd (h0.trans hc') ha₀
      · rw [hb, hd', neg_zero]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp haa with h0 | h0
  · exact Or.inl (pos c₀ c₁ d₀ d₁ h0 hbb hac had hdet)
  · exact Or.inr (pos (-c₀) (-c₁) (-d₀) (-d₁) h0 (by simpa using hbb)
      (by linarith) (by linarith) (by linarith))

private lemma null_quad_four_eq_or_eq_neg {w z : Fin 4 → ℝ}
    (h00 : w 0 ^ 2 = z 0 ^ 2) (h11 : w 1 ^ 2 = z 1 ^ 2) (h22 : w 2 ^ 2 = z 2 ^ 2)
    (h33 : w 3 ^ 2 = z 3 ^ 2) (h02 : w 0 * w 2 = z 0 * z 2) (h13 : w 1 * w 3 = z 1 * z 3)
    (h03 : w 0 * w 3 = z 0 * z 3) (h12 : w 1 * w 2 = z 1 * z 2)
    (hdet : w 0 * w 1 - w 2 * w 3 = z 0 * z 1 - z 2 * z 3) : w = z ∨ w = -z := by
  by_cases hw0 : w 0 ≠ 0
  · rcases null_quad_four_solve0 (w 0) (w 2) (w 1) (w 3) (z 0) (z 2) (z 1) (z 3)
        hw0 h00 h11 h02 h03 hdet with h | h <;> [left; right] <;>
      (ext i; fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)
  · by_cases hw1 : w 1 ≠ 0
    · rcases null_quad_four_solve0 (w 1) (w 3) (w 0) (w 2) (z 1) (z 3) (z 0) (z 2)
          hw1 h11 h00 h13 h12 (by linarith) with h | h <;> [left; right] <;>
        (ext i; fin_cases i <;> first | exact h.2.1 | exact h.1 | exact h.2.2.2 | exact h.2.2.1)
    · by_cases hw2 : w 2 ≠ 0
      · rcases null_quad_four_solve0 (w 2) (w 0) (w 3) (w 1) (z 2) (z 0) (z 3) (z 1)
            hw2 h22 h33 (by linarith) (by linarith) (by linarith) with h | h <;> [left; right] <;>
          (ext i; fin_cases i <;> first | exact h.2.2.1 | exact h.2.2.2 | exact h.1 | exact h.2.1)
      · by_cases hw3 : w 3 ≠ 0
        · rcases null_quad_four_solve0 (w 3) (w 1) (w 2) (w 0) (z 3) (z 1) (z 2) (z 0)
              hw3 h33 h22 (by linarith) (by linarith) (by linarith) with h | h <;> [left; right] <;>
            (ext i; fin_cases i <;> first | exact h.2.2.2 | exact h.2.2.1 | exact h.2.1 | exact h.1)
        · push Not at hw0 hw1 hw2 hw3; left; ext i; fin_cases i <;> dsimp
          · exact hw0.trans (sq_eq_zero_iff.mp (by rw [← h00, hw0, zero_pow two_ne_zero])).symm
          · exact hw1.trans (sq_eq_zero_iff.mp (by rw [← h11, hw1, zero_pow two_ne_zero])).symm
          · exact hw2.trans (sq_eq_zero_iff.mp (by rw [← h22, hw2, zero_pow two_ne_zero])).symm
          · exact hw3.trans (sq_eq_zero_iff.mp (by rw [← h33, hw3, zero_pow two_ne_zero])).symm

/-- **Two-to-one spinor-to-bilinear correspondence** for `minkowski3Pauli`. -/
theorem spinor_eq_or_eq_neg_iff_spinorBilin_minkowski3Pauli_eq (η φ : HypSpinor) :
    η = φ ∨ η = -φ ↔
      spinorBilin minkowski3Pauli η η = spinorBilin minkowski3Pauli φ φ ∧
        spinorBilin minkowski3Pauli (spinorMate η) η =
          spinorBilin minkowski3Pauli (spinorMate φ) φ := by
  constructor
  · rintro (rfl | rfl); · exact ⟨rfl, rfl⟩
    · simp only [spinorBilin_neg_left, spinorBilin_neg_right, neg_neg, spinorMate_neg, and_self]
  · rintro ⟨h1, h2⟩
    have ha0 := congrArg (hypJ * ·) (congrFun h1 0)
    have ha1 := congrFun h1 1; have ha2 := congrFun h1 2
    simp only [spinorBilin_minkowski3Pauli_self, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ha0 ha1 ha2
    rw [← mul_assoc, hypJ_mul_hypJ, one_mul, ← mul_assoc, hypJ_mul_hypJ, one_mul] at ha0
    have hsq0 := hyp_two_cancel (by linear_combination ha0 + ha1 : 2 * η 0 ^ 2 = 2 * φ 0 ^ 2)
    have hsq1 := hyp_two_cancel (by linear_combination ha0 - ha1 : 2 * η 1 ^ 2 = 2 * φ 1 ^ 2)
    have hmul := hyp_two_cancel (by linear_combination ha2 : 2 * (η 0 * η 1) = 2 * (φ 0 * φ 1))
    have h2' := congrArg Neg.neg h2
    have hb0 := congrArg (hypJ * ·) (congrFun h2' 0)
    have hb1 := congrFun h2' 1; have hb2 := congrFun h2' 2
    simp only [neg_spinorBilin_minkowski3Pauli_spinorMate_self, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hb0 hb1 hb2
    rw [← mul_assoc, hypJ_mul_hypJ, one_mul, ← mul_assoc, hypJ_mul_hypJ, one_mul] at hb0
    have h0s1 := hyp_two_cancel
      (by linear_combination hb1 + hb0 : 2 * (η 0 * star (η 1)) = 2 * (φ 0 * star (φ 1)))
    have hs01 := hyp_two_cancel
      (by linear_combination hb1 - hb0 : 2 * (star (η 0) * η 1) = 2 * (star (φ 0) * φ 1))
    have hnormdiff := QuadraticAlgebra.algebraMap_inj.mp hb2
    let e := (SplitComplex.toNullCoordsAlgEquiv : HypNum ≃ₐ[ℝ] ℝ × ℝ)
    let w : Fin 4 → ℝ := ![(e (η 0)).1, (e (η 0)).2, (e (η 1)).1, (e (η 1)).2]
    let z : Fin 4 → ℝ := ![(e (φ 0)).1, (e (φ 0)).2, (e (φ 1)).1, (e (φ 1)).2]
    have he0s1 := congrArg (fun x ↦ (e x).1) h0s1; have hes01 := congrArg (fun x ↦ (e x).1) hs01
    rw [map_mul, map_mul, SplitComplex.toNullCoordsAlgEquiv_star,
      SplitComplex.toNullCoordsAlgEquiv_star, Prod.fst_mul, Prod.fst_mul, Prod.fst_swap,
      Prod.fst_swap] at he0s1 hes01
    have hwz := null_quad_four_eq_or_eq_neg (w := w) (z := z)
      (by simpa [w, z] using congrArg (fun x ↦ (e x).1) hsq0)
      (by simpa [w, z] using congrArg (fun x ↦ (e x).2) hsq0)
      (by simpa [w, z] using congrArg (fun x ↦ (e x).1) hsq1)
      (by simpa [w, z] using congrArg (fun x ↦ (e x).2) hsq1)
      (by simpa [w, z] using congrArg (fun x ↦ (e x).1) hmul)
      (by simpa [w, z] using congrArg (fun x ↦ (e x).2) hmul)
      (by simpa [w, z, e] using he0s1) (by simpa [w, z, e] using hes01)
      (by have hn := fun x : HypNum ↦ SplitComplex.norm_eq_mul_toNullCoordsAlgEquiv x
          have := hn (η 0); have := hn (η 1); have := hn (φ 0); have := hn (φ 1)
          change w 0 * w 1 - w 2 * w 3 = z 0 * z 1 - z 2 * z 3; dsimp [w, z]; linarith)
    rcases hwz with h | h <;> [left; right] <;> funext k <;> fin_cases k <;>
      apply e.injective <;> try rw [Pi.neg_apply, map_neg]
    · exact Prod.ext (congrFun h 0) (congrFun h 1)
    · exact Prod.ext (congrFun h 2) (congrFun h 3)
    · exact Prod.ext (congrFun h 0) (congrFun h 1)
    · exact Prod.ext (congrFun h 2) (congrFun h 3)

/-- Two-to-one correspondence for `printedPauli`. -/
theorem spinor_eq_or_eq_neg_iff_spinorBilin_printedPauli_eq (η φ : HypSpinor) :
    η = φ ∨ η = -φ ↔
      spinorBilin printedPauli η η = spinorBilin printedPauli φ φ ∧
        spinorBilin printedPauli (spinorMate η) η =
          spinorBilin printedPauli (spinorMate φ) φ := by
  have hbridge : ∀ a b c d : HypSpinor,
      (spinorBilin minkowski3Pauli a b = spinorBilin minkowski3Pauli c d ↔
        spinorBilin printedPauli a b = spinorBilin printedPauli c d) := fun a b c d ↦ by
    rw [spinorBilin_minkowski3Pauli_eq_printedPauli, spinorBilin_minkowski3Pauli_eq_printedPauli]
    constructor <;> intro h <;> (funext i; fin_cases i <;> dsimp) <;>
      [exact congrFun h 1; exact congrFun h 0; simpa using congrArg Neg.neg (congrFun h 2);
       exact congrFun h 1; exact congrFun h 0; simpa using congrArg Neg.neg (congrFun h 2)]
  rw [spinor_eq_or_eq_neg_iff_spinorBilin_minkowski3Pauli_eq,
    hbridge η η φ φ, hbridge (spinorMate η) η (spinorMate φ) φ]

/-- Two-to-one spinor-to-triad correspondence in terms of `(spinorVecA, spinorVecB, spinorVecC)`. -/
theorem spinor_eq_or_eq_neg_iff_same_triad (η φ : HypSpinor) :
    η = φ ∨ η = -φ ↔
      spinorVecA η = spinorVecA φ ∧ spinorVecB η = spinorVecB φ ∧
        spinorVecC η = spinorVecC φ := by
  rw [spinor_eq_or_eq_neg_iff_spinorBilin_minkowski3Pauli_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨congrArg reVec3 h1, congrArg imVec3 h1, by
      rw [spinorVecC_def, spinorVecC_def, h2]⟩, fun ⟨hA, hB, hC⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← ofRealVec3_spinorVecA_add_hypJ_smul_spinorVecB η,
      ← ofRealVec3_spinorVecA_add_hypJ_smul_spinorVecB φ, hA, hB]
  · have hc := congrArg Neg.neg (congrArg ofRealVec3 hC)
    rwa [ofRealVec3_spinorVecC, ofRealVec3_spinorVecC, neg_neg, neg_neg] at hc

private theorem exists_unit_spinor_of_mem_delta1_pos_r0m (a b : Fin 3 → ℝ)
    (ha : a ∈ deSitter2) (hb : b ∈ hyperbolic2) (hab : minkowski3Inner a b = 0)
    (hr0m : 0 < (b 0 - b 1 + a 1 - a 0) / 2) :
    ∃ η : HypSpinor, spinorNormSq η = 1 ∧ spinorVecA η = a ∧ spinorVecB η = b := by
  rw [mem_deSitter2_iff, minkowski3Inner_apply] at ha
  rw [mem_hyperbolic2_iff, minkowski3Inner_apply] at hb; rw [minkowski3Inner_apply] at hab
  let c₀ := -(a 1 * b 2 - a 2 * b 1); let c₁ := -(a 0 * b 2 - a 2 * b 0)
  let c₂ := a 0 * b 1 - a 1 * b 0
  let r0m := (b 0 - b 1 + a 1 - a 0) / 2; let r0p := (b 0 + b 1 + a 1 + a 0) / 2
  let r1m := (b 0 + b 1 - a 1 - a 0) / 2; let r1p := (b 0 - b 1 - a 1 + a 0) / 2
  have hr0p_prod : 4 * r0m * r0p = (1 - c₂) ^ 2 := by
    have key : (1 + a 0 ^ 2 - a 1 ^ 2) * (b 0 ^ 2 - b 1 ^ 2 - 1) -
        (a 0 * b 0 - a 1 * b 1) ^ 2 = 0 := by
      rw [show 1 + a 0 ^ 2 - a 1 ^ 2 = a 2 ^ 2 by linarith,
        show b 0 ^ 2 - b 1 ^ 2 - 1 = b 2 ^ 2 by linarith,
        show a 0 * b 0 - a 1 * b 1 = a 2 * b 2 by linarith]; ring
    dsimp [r0m, r0p, c₂]; linarith [key]
  have hr1m_prod : 4 * r0m * r1m = (a 2 - b 2) ^ 2 := by
    dsimp [r0m, r1m]; linear_combination -ha - hb + 2 * hab
  have hr1p_prod : 4 * r0m * r1p = (c₁ - c₀) ^ 2 := by
    dsimp [r0m, r1p, c₀, c₁]; linear_combination (b 0 - b 1) ^ 2 * (-ha) +
      (a 0 - a 1) ^ 2 * (-hb) + 2 * (b 0 - b 1) * (a 0 - a 1) * hab
  have hid1 : 2 * r0m * (1 + c₂) = (a 2 - b 2) * (c₁ - c₀) := by
    dsimp [r0m, c₀, c₁, c₂]; linear_combination (b 0 - b 1) * (-ha) +
      (a 0 - a 1) * (-hb) + (b 0 - b 1 + a 0 - a 1) * hab
  have hid2 : 2 * r0m * (a 2 + b 2) = (1 - c₂) * (c₁ - c₀) := by
    dsimp [r0m, c₀, c₁, c₂]; linear_combination (a 2 * (a 1 - a 0)) * hb +
      (b 2 * (b 1 - b 0)) * ha + (a 2 * (b 0 - b 1) + b 2 * (a 0 - a 1)) * hab
  let u₀ := Real.sqrt r0m; have hu₀_ne : u₀ ≠ 0 := (Real.sqrt_pos.mpr hr0m).ne'
  have hu₀_sq : u₀ ^ 2 = r0m := Real.sq_sqrt hr0m.le
  let v₀ := (1 - c₂) / (2 * u₀); let u₁ := (a 2 - b 2) / (2 * u₀); let v₁ := (c₁ - c₀) / (2 * u₀)
  have hdiv : ∀ {x y : ℝ}, 4 * r0m * y = x ^ 2 → (x / (2 * u₀)) ^ 2 = y := fun {x y} hxy ↦ by
    field_simp [hu₀_ne]; rw [hu₀_sq]; linarith
  have hv₀_sq : v₀ ^ 2 = r0p := hdiv hr0p_prod
  have hu₁_sq : u₁ ^ 2 = r1m := hdiv hr1m_prod
  have hv₁_sq : v₁ ^ 2 = r1p := hdiv hr1p_prod
  have huv0 : u₀ * v₀ = (1 - c₂) / 2 := by dsimp [v₀]; field_simp [hu₀_ne]
  have huv1 : u₁ * v₁ = (1 + c₂) / 2 := by
    dsimp [u₁, v₁]; field_simp [hu₀_ne]; rw [hu₀_sq]; linarith [hid1]
  have hu01 : 2 * u₀ * u₁ = a 2 - b 2 := by dsimp [u₁]; field_simp [hu₀_ne]
  have hv01 : 2 * v₀ * v₁ = a 2 + b 2 := by
    dsimp [v₀, v₁]; field_simp [hu₀_ne]; rw [hu₀_sq]; linarith [hid2]
  let e := (SplitComplex.toNullCoordsAlgEquiv : HypNum ≃ₐ[ℝ] ℝ × ℝ)
  let η : HypSpinor := ![e.symm (u₀, v₀), e.symm (u₁, v₁)]
  have hη0 : e (η 0) = (u₀, v₀) := e.apply_symm_apply _
  have hη1 : e (η 1) = (u₁, v₁) := e.apply_symm_apply _
  have hpow_eq : ∀ {w : HypNum} {u v r s : ℝ}, e w = (u, v) → u ^ 2 = r → v ^ 2 = s →
      w ^ 2 = ⟨(r + s) / 2, (s - r) / 2⟩ := fun {w} {u v r s} hw hu hv ↦ by
    apply e.injective; rw [map_pow, hw, Prod.pow_mk, hu, hv]
    ext <;> simp [e, SplitComplex.toNullCoordsAlgEquiv_apply] <;> ring
  have hη0_sq : η 0 ^ 2 = ⟨(b 0 + a 1) / 2, (a 0 + b 1) / 2⟩ := by
    rw [hpow_eq hη0 hu₀_sq hv₀_sq]; ext <;> dsimp [r0m, r0p] <;> ring
  have hη1_sq : η 1 ^ 2 = ⟨(b 0 - a 1) / 2, (a 0 - b 1) / 2⟩ := by
    rw [hpow_eq hη1 hu₁_sq hv₁_sq]; ext <;> dsimp [r1m, r1p] <;> ring
  have hη01 : 2 * η 0 * η 1 = ⟨a 2, b 2⟩ := by
    apply e.injective; rw [map_mul, map_mul, map_ofNat, hη0, hη1]
    ext <;> dsimp [e, SplitComplex.toNullCoordsAlgEquiv_apply] <;>
      [linear_combination hu01; linear_combination hv01]
  have hbilin : spinorBilin minkowski3Pauli η η = ![⟨a 0, b 0⟩, ⟨a 1, b 1⟩, ⟨a 2, b 2⟩] := by
    rw [spinorBilin_minkowski3Pauli_self, hη0_sq, hη1_sq, hη01]
    funext i; fin_cases i <;> [dsimp; dsimp; rfl] <;> ext <;> simp [hypJ_def] <;> ring
  refine ⟨η, ?_, by ext i; fin_cases i <;> simp [spinorVecA_def, hbilin],
    by ext i; fin_cases i <;> simp [spinorVecB_def, hbilin]⟩
  rw [spinorNormSq_apply, SplitComplex.norm_eq_mul_toNullCoordsAlgEquiv,
    SplitComplex.norm_eq_mul_toNullCoordsAlgEquiv, hη0, hη1]; linarith [huv0, huv1]

private lemma spinorVec_star (η : HypSpinor) :
    spinorVecA (fun k ↦ star (η k)) = ![-spinorVecA η 0, spinorVecA η 1, spinorVecA η 2] ∧
      spinorVecB (fun k ↦ star (η k)) = ![spinorVecB η 0, -spinorVecB η 1, -spinorVecB η 2] := by
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> dsimp <;>
    simp [spinorVecA_eq, spinorVecB_eq] <;> ring

private lemma spinorVec_swap_neg (η : HypSpinor) :
    spinorVecA ![η 1, -η 0] = ![spinorVecA η 0, -spinorVecA η 1, -spinorVecA η 2] ∧
      spinorVecB ![η 1, -η 0] = ![spinorVecB η 0, -spinorVecB η 1, -spinorVecB η 2] := by
  refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;> (dsimp; simp [spinorVecA_eq, spinorVecB_eq]; ring))

/-- **Spinor reconstruction theorem** on `Δ₁`. -/
theorem exists_unit_spinor_of_mem_delta1 {a b : Fin 3 → ℝ}
    (ha : a ∈ deSitter2) (hb : b ∈ hyperbolic2) (hab : minkowski3Inner a b = 0)
    (hb0 : 0 < b 0) :
    ∃ η : HypSpinor, spinorNormSq η = 1 ∧ spinorVecA η = a ∧ spinorVecB η = b ∧
      spinorVecC η = minkowski3Cross a b := by
  have finish : ∀ {η : HypSpinor}, spinorNormSq η = 1 → spinorVecA η = a → spinorVecB η = b →
      spinorNormSq η = 1 ∧ spinorVecA η = a ∧ spinorVecB η = b ∧
        spinorVecC η = minkowski3Cross a b := fun {η} h1 hA hB ↦ ⟨h1, hA, hB, by
    have h := minkowski3Cross_spinorVecA_spinorVecB η; rw [h1, one_smul, hA, hB] at h; exact h.symm⟩
  have hpos : 0 < (b 0 - b 1 + a 1 - a 0) / 2 ∨ 0 < (b 0 + b 1 + a 1 + a 0) / 2 ∨
      0 < (b 0 + b 1 - a 1 - a 0) / 2 ∨ 0 < (b 0 - b 1 - a 1 + a 0) / 2 := by
    by_contra h; push Not at h; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hds : ∀ {x : Fin 3 → ℝ}, (∀ i, x i ^ 2 = a i ^ 2) → x ∈ deSitter2 := fun hx ↦ by
    simp only [mem_deSitter2_iff, minkowski3Inner_apply, ← sq] at ha ⊢; linarith [hx 0, hx 1, hx 2]
  have hhy : ∀ {y : Fin 3 → ℝ}, (∀ i, y i ^ 2 = b i ^ 2) → y ∈ hyperbolic2 := fun hy ↦ by
    simp only [mem_hyperbolic2_iff, minkowski3Inner_apply, ← sq] at hb ⊢
    linarith [hy 0, hy 1, hy 2]
  rcases hpos with h1 | h2 | h3 | h4
  · obtain ⟨η, hn, hA, hB⟩ := exists_unit_spinor_of_mem_delta1_pos_r0m a b ha hb hab h1
    exact ⟨η, finish hn hA hB⟩
  · let a' : Fin 3 → ℝ := ![-a 0, a 1, a 2]; let b' : Fin 3 → ℝ := ![b 0, -b 1, -b 2]
    obtain ⟨η', hn', hA', hB'⟩ := exists_unit_spinor_of_mem_delta1_pos_r0m a' b'
      (hds fun i ↦ by fin_cases i <;> simp [a']) (hhy fun i ↦ by fin_cases i <;> simp [b'])
      (by rw [minkowski3Inner_apply] at hab ⊢; dsimp [a', b']; linarith)
      (by dsimp [a', b']; linarith)
    refine ⟨fun k ↦ star (η' k), finish (by simpa [spinorNormSq_apply] using hn')
      (by rw [(spinorVec_star η').1, hA']; ext i; fin_cases i <;> simp [a'])
      (by rw [(spinorVec_star η').2, hB']; ext i; fin_cases i <;> simp [b'])⟩
  · let a' : Fin 3 → ℝ := ![a 0, -a 1, -a 2]; let b' : Fin 3 → ℝ := ![b 0, -b 1, -b 2]
    obtain ⟨η', hn', hA', hB'⟩ := exists_unit_spinor_of_mem_delta1_pos_r0m a' b'
      (hds fun i ↦ by fin_cases i <;> simp [a']) (hhy fun i ↦ by fin_cases i <;> simp [b'])
      (by rw [minkowski3Inner_apply] at hab ⊢; dsimp [a', b']; linarith)
      (by dsimp [a', b']; linarith)
    refine ⟨![η' 1, -η' 0], finish (by simpa [spinorNormSq_apply, add_comm] using hn')
      (by rw [(spinorVec_swap_neg η').1, hA']; ext i; fin_cases i <;> simp [a'])
      (by rw [(spinorVec_swap_neg η').2, hB']; ext i; fin_cases i <;> simp [b'])⟩
  · obtain ⟨η', hn', hA', hB'⟩ := exists_unit_spinor_of_mem_delta1_pos_r0m (-a) b
      (hds fun i ↦ by simp) hb (by rw [minkowski3Inner_neg_left, hab, neg_zero])
      (by dsimp; linarith)
    refine ⟨spinorMate η', finish (by simpa [add_comm] using hn') ?_ ?_⟩
    · ext i; have hst := congrArg (fun x ↦ (-x).re) (star_spinorBilin_minkowski3Pauli η' η' i)
      simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_star,
        zero_mul, add_zero, neg_neg] at hst
      rw [show spinorVecA (spinorMate η') i = -spinorVecA η' i from hst.symm, congrFun hA' i,
        Pi.neg_apply, neg_neg]
    · ext i; have hst := congrArg (fun x ↦ (-x).im) (star_spinorBilin_minkowski3Pauli η' η' i)
      simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_star, neg_neg] at hst
      exact (hst.symm : spinorVecB (spinorMate η') i = spinorVecB η' i).trans (congrFun hB' i)

end PauliAndTriads

end Papers.arxiv_2311_17418
