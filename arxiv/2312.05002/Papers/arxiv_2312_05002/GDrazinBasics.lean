module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rounak Biswas, Falguni Roy, "Additive and
   multiplicative properties of Drazin inverse under new weakly commutativity condition",
   arXiv:2312.05002, https://arxiv.org/abs/2312.05002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases

/-!
# Generalized Drazin Inverse Foundations and Peirce Matrix Representation

Foundational definitions, uniqueness, spectral idempotents, algebraic Drazin bridges, and
Peirce $2 \times 2$ matrix representations for Koliha's generalized Drazin (g-Drazin) inverse in
seminormed rings, normed rings, and unital rings.

## Main declarations

* `IsGDrazinInverseOf`, `IsGDrazinInvertible`, `gDrazinInverse`, `gDrazinSpectralIdempotent`.
* Bridges to algebraic Drazin inverses and operator g-Drazin invertibility:
  `isGDrazinInverseOf_of_isDrazinInverseOf`, `isGDrazinInvertible_of_isDrazinInvertible`,
  `isGDrazinInvertible_clm_iff_isGeneralizedDrazinInvertible`, `gDrazinInverse_eq_drazinInverse`.
* Uniqueness and basic algebraic laws: `IsGDrazinInverseOf.unique`,
  `IsGDrazinInverseOf.eq_gDrazinInverse`, `commute_gDrazinInverse`, `gDrazinInverse_mul_self`,
  `gDrazinInverse_of_isUnit`, `gDrazinInverse_of_isQuasinilpotent`,
  `gDrazinInverse_of_isIdempotentElem`.
* Peirce decomposition relative to an idempotent: `peirceProj`, `peirceMatrix`,
  `sum_peirceMatrix_eq`, `peirceMatrix_unique`.

## Source correspondence

* `FIL-template.tex`:
  - Introduction (g-Drazin definition): `IsGDrazinInverseOf`, `IsGDrazinInvertible`,
    `gDrazinInverse`.
  - Section 5 (`\label{Banach alg}`, Peirce $2 \times 2$ matrix representation):
    `gDrazinSpectralIdempotent`, `peirceProj`, `peirceMatrix`, `sum_peirceMatrix_eq`,
    `peirceMatrix_unique`.

## Formalization Notes

None for the foundational definitions and uniqueness results formalized in this file.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2312_05002

/-! ### 1. Definitions and Bridges for the Generalized Drazin Inverse -/

section GDrazinDef

variable {A : Type*} [SeminormedRing A]

/-- An element $x \in A$ is a *g-Drazin inverse* of $a \in A$ if $a x = x a$, $x a x = x$,
and $a - a^2 x$ is quasinilpotent. -/
def IsGDrazinInverseOf (a x : A) : Prop :=
  Commute a x ∧ x * a * x = x ∧ IsQuasinilpotent (a - a ^ 2 * x)

/-- Definitional unfolding of `IsGDrazinInverseOf`. -/
theorem isGDrazinInverseOf_def {a x : A} :
    IsGDrazinInverseOf a x ↔
      Commute a x ∧ x * a * x = x ∧ IsQuasinilpotent (a - a ^ 2 * x) := Iff.rfl

/-- Characterization of `IsGDrazinInverseOf`. -/
@[simp, grind =] theorem isGDrazinInverseOf_iff {a x : A} :
    IsGDrazinInverseOf a x ↔
      Commute a x ∧ x * a * x = x ∧ IsQuasinilpotent (a - a ^ 2 * x) := Iff.rfl

/-- Any g-Drazin inverse $x$ of $a$ commutes with $a$. -/
theorem IsGDrazinInverseOf.commute {a x : A} (h : IsGDrazinInverseOf a x) : Commute a x := h.1

/-- Any g-Drazin inverse $x$ of $a$ satisfies $x a x = x$. -/
theorem IsGDrazinInverseOf.mul_self {a x : A} (h : IsGDrazinInverseOf a x) : x * a * x = x :=
  h.2.1

/-- For any g-Drazin inverse $x$ of $a$, the defect $a - a^2 x$ is quasinilpotent. -/
theorem IsGDrazinInverseOf.isQuasinilpotent_sub_sq_mul {a x : A} (h : IsGDrazinInverseOf a x) :
    IsQuasinilpotent (a - a ^ 2 * x) := h.2.2

/-- An element $a \in A$ is *g-Drazin invertible* ($a \in A^d$) if it has a g-Drazin inverse. -/
def IsGDrazinInvertible (a : A) : Prop := ∃ x : A, IsGDrazinInverseOf a x

/-- Definitional unfolding of `IsGDrazinInvertible`. -/
theorem isGDrazinInvertible_def {a : A} :
    IsGDrazinInvertible a ↔ ∃ x : A, IsGDrazinInverseOf a x := Iff.rfl

/-- Characterization of `IsGDrazinInvertible`. -/
@[simp, grind =] theorem isGDrazinInvertible_iff {a : A} :
    IsGDrazinInvertible a ↔ ∃ x : A, IsGDrazinInverseOf a x := Iff.rfl

/-- The *g-Drazin inverse* $a^d$ of $a \in A$ when $a \in A^d$, and $0$ otherwise. -/
noncomputable def gDrazinInverse (a : A) : A := by
  classical exact if h : IsGDrazinInvertible a then Classical.choose h else 0

/-- Definitional unfolding of `gDrazinInverse`. -/
theorem gDrazinInverse_def (a : A) :
    gDrazinInverse a =
      (by classical exact if h : IsGDrazinInvertible a then Classical.choose h else 0) := rfl

/-- When $a$ is not g-Drazin invertible, `gDrazinInverse a = 0`. -/
theorem gDrazinInverse_eq_zero_of_not_isGDrazinInvertible {a : A}
    (ha : ¬ IsGDrazinInvertible a) : gDrazinInverse a = 0 := by
  simp only [gDrazinInverse, ha, ↓reduceDIte]

/-- Any algebraic Drazin inverse of $a$ is a g-Drazin inverse of $a$. -/
theorem isGDrazinInverseOf_of_isDrazinInverseOf {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : IsGDrazinInverseOf a x :=
  ⟨h.commute, h.mul_self, h.isNilpotent_sub_sq_mul.isQuasinilpotent⟩

/-- Every algebraically Drazin-invertible element of $A$ is g-Drazin invertible. -/
theorem isGDrazinInvertible_of_isDrazinInvertible {a : A} (ha : IsDrazinInvertible a) :
    IsGDrazinInvertible a :=
  let ⟨x, hx⟩ := isDrazinInvertible_iff_exists_isNilpotent.mp ha
  ⟨x, hx.1, hx.2.1, hx.2.2.isQuasinilpotent⟩

end GDrazinDef

/-- For $T \in \mathcal{B}(X)$, `IsGDrazinInvertible T` coincides with
`ContinuousLinearMap.IsGeneralizedDrazinInvertible`. -/
theorem isGDrazinInvertible_clm_iff_isGeneralizedDrazinInvertible {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} :
    IsGDrazinInvertible T ↔ T.IsGeneralizedDrazinInvertible :=
  ContinuousLinearMap.isGeneralizedDrazinInvertible_iff_exists_kolihaInverse.symm

/-! ### 2. Basic Identities, Spectral Idempotent, and Uniqueness -/

section GDrazinIdentities

variable {A : Type*} [SeminormedRing A]

private lemma idempotent_pow_eq {M : Type*} [Monoid M] {p : M} (hp : IsIdempotentElem p)
    {n : ℕ} (hn : 1 ≤ n) : p ^ n = p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih (Nat.succ_pos m), hp.eq]

/-- If $x$ is a g-Drazin inverse of $a$, then $a x$ is idempotent. -/
theorem IsGDrazinInverseOf.isIdempotentElem_mul {a x : A} (h : IsGDrazinInverseOf a x) :
    IsIdempotentElem (a * x) := isIdempotentElem_mul_of_mul_self h.mul_self

/-- If $x$ is a g-Drazin inverse of $a$, then $1 - a x$ is idempotent. -/
theorem IsGDrazinInverseOf.isIdempotentElem_one_sub_mul {a x : A} (h : IsGDrazinInverseOf a x) :
    IsIdempotentElem (1 - a * x) := h.isIdempotentElem_mul.one_sub

/-- If $x$ is a g-Drazin inverse of $a$, then $a$ commutes with $a x$. -/
theorem IsGDrazinInverseOf.commute_mul {a x : A} (h : IsGDrazinInverseOf a x) :
    Commute a (a * x) := (Commute.refl a).mul_right h.commute

/-- If $x$ is a g-Drazin inverse of $a$, then $a$ commutes with $1 - a x$. -/
theorem IsGDrazinInverseOf.commute_one_sub_mul {a x : A} (h : IsGDrazinInverseOf a x) :
    Commute a (1 - a * x) := (Commute.one_right a).sub_right h.commute_mul

private lemma mul_one_sub_mul_eq_sub_sq_mul {R : Type*} [Ring R] (a x : R) :
    a * (1 - a * x) = a - a ^ 2 * x := by
  rw [mul_sub, mul_one, sq, mul_assoc]

/-- For $n \ge 1$ and a g-Drazin inverse $x$ of $a$, $a^n (1 - a x) = (a - a^2 x)^n$. -/
theorem IsGDrazinInverseOf.pow_mul_one_sub_mul_eq {a x : A} (h : IsGDrazinInverseOf a x)
    {n : ℕ} (hn : 1 ≤ n) : a ^ n * (1 - a * x) = (a - a ^ 2 * x) ^ n := by
  rw [← mul_one_sub_mul_eq_sub_sq_mul, h.commute_one_sub_mul.mul_pow,
    idempotent_pow_eq h.isIdempotentElem_one_sub_mul hn]

/-- For $n \ge 1$ and a g-Drazin inverse $x$ of $a$, $(1 - a x) a^n = (a - a^2 x)^n$. -/
theorem IsGDrazinInverseOf.one_sub_mul_mul_pow_eq {a x : A} (h : IsGDrazinInverseOf a x)
    {n : ℕ} (hn : 1 ≤ n) : (1 - a * x) * a ^ n = (a - a ^ 2 * x) ^ n := by
  rw [← (h.commute_one_sub_mul.pow_left n).eq, h.pow_mul_one_sub_mul_eq hn]

end GDrazinIdentities

section GDrazinUniqueness

variable {A : Type*} [NormedRing A]

/-- Norm-bound vanishing criterion for quasinilpotent elements: if $d$ is quasinilpotent and
$\|u\| \le \|x\|^k C_0 \|d^k\|$ for arbitrarily large $k$, then $u = 0$. -/
theorem eq_zero_of_norm_le_pow_mul_norm_pow {u x d : A} {C₀ : ℝ} (hd : IsQuasinilpotent d)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, n ≤ k ∧ ‖u‖ ≤ ‖x‖ ^ k * C₀ * ‖d ^ k‖) : u = 0 := by
  let r : ℝ := (2 * (‖x‖ + 1))⁻¹
  obtain ⟨C, _, hdC⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt d (r := r) (by rw [hd]; positivity)
  have hxr_le : ‖x‖ * r ≤ (2⁻¹ : ℝ) := by
    dsimp [r]; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith [norm_nonneg x]
  have hlim : Tendsto (fun n : ℕ ↦ max C₀ 0 * C * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (max C₀ 0 * C)
  refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ ?_)
  obtain ⟨k, hnk₀, hk⟩ := hbound (max n 1) (le_max_right n 1)
  calc ‖u‖ ≤ ‖x‖ ^ k * max C₀ 0 * (C * r ^ k) := hk.trans <| mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_left C₀ 0) (by positivity)) (hdC k) (norm_nonneg _)
        (by positivity)
    _ = max C₀ 0 * C * (‖x‖ * r) ^ k := by rw [mul_pow]; ring
    _ ≤ max C₀ 0 * C * (2⁻¹ : ℝ) ^ n := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hxr_le k) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          ((le_max_left n 1).trans hnk₀)) (by positivity))

private lemma mul_one_sub_mul_eq_zero_of_isGDrazinInverseOf {a x₁ x₂ : A}
    (h₁ : IsGDrazinInverseOf a x₁) (h₂ : IsGDrazinInverseOf a x₂) :
    (a * x₁) * (1 - a * x₂) = 0 := by
  refine eq_zero_of_norm_le_pow_mul_norm_pow (x := x₁) (d := a - a ^ 2 * x₂) (C₀ := 1)
    h₂.isQuasinilpotent_sub_sq_mul fun n hn ↦ ⟨n, le_rfl, ?_⟩
  rw [← pow_mul_pow_eq_mul_of_commute_of_mul_self h₁.commute h₁.mul_self hn,
    (h₁.commute.pow_pow n n).eq, mul_assoc, h₂.pow_mul_one_sub_mul_eq hn, mul_one]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le' x₁ hn) (norm_nonneg _))

private lemma one_sub_mul_mul_eq_zero_of_isGDrazinInverseOf {a x₁ x₂ : A}
    (h₁ : IsGDrazinInverseOf a x₁) (h₂ : IsGDrazinInverseOf a x₂) :
    (1 - a * x₂) * (a * x₁) = 0 := by
  refine eq_zero_of_norm_le_pow_mul_norm_pow (x := x₁) (d := a - a ^ 2 * x₂) (C₀ := 1)
    h₂.isQuasinilpotent_sub_sq_mul fun n hn ↦ ⟨n, le_rfl, ?_⟩
  rw [← pow_mul_pow_eq_mul_of_commute_of_mul_self h₁.commute h₁.mul_self hn, ← mul_assoc,
    h₂.one_sub_mul_mul_pow_eq hn, mul_one, mul_comm (‖x₁‖ ^ n)]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le' x₁ hn) (norm_nonneg _))

/-- **Uniqueness of Koliha's g-Drazin inverse**: in any normed ring $A$, any two g-Drazin
inverses $x_1, x_2$ of $a \in A$ are equal. -/
theorem IsGDrazinInverseOf.unique {a x₁ x₂ : A}
    (h₁ : IsGDrazinInverseOf a x₁) (h₂ : IsGDrazinInverseOf a x₂) : x₁ = x₂ := by
  have h12 : a * x₁ = (a * x₁) * (a * x₂) := sub_eq_zero.mp
    (by simpa [mul_sub] using mul_one_sub_mul_eq_zero_of_isGDrazinInverseOf h₁ h₂)
  have h21 : a * x₂ = (a * x₁) * (a * x₂) := sub_eq_zero.mp
    (by simpa [sub_mul] using one_sub_mul_mul_eq_zero_of_isGDrazinInverseOf h₂ h₁)
  have hax : a * x₁ = a * x₂ := h12.trans h21.symm
  calc x₁ = x₁ * a * x₁ := h₁.mul_self.symm
    _ = (a * x₁) * x₁ := by rw [← h₁.commute.eq]
    _ = (a * x₂) * x₁ := by rw [hax]
    _ = x₂ * (a * x₁) := by rw [h₂.commute.eq, mul_assoc]
    _ = x₂ * a * x₂ := by rw [hax, ← mul_assoc]
    _ = x₂ := h₂.mul_self

/-- Any g-Drazin inverse $x$ of $a \in A$ equals `gDrazinInverse a`. -/
theorem IsGDrazinInverseOf.eq_gDrazinInverse {a x : A} (h : IsGDrazinInverseOf a x) :
    x = gDrazinInverse a := by
  have hd : IsGDrazinInvertible a := ⟨x, h⟩
  simp only [gDrazinInverse, hd, ↓reduceDIte]
  exact h.unique (Classical.choose_spec hd)

/-- If $a \in A^d$, then `gDrazinInverse a` is a g-Drazin inverse of $a$. -/
theorem IsGDrazinInvertible.isGDrazinInverseOf_gDrazinInverse {a : A}
    (ha : IsGDrazinInvertible a) : IsGDrazinInverseOf a (gDrazinInverse a) := by
  rcases ha with ⟨x, hx⟩
  rwa [← hx.eq_gDrazinInverse]

/-- Unconditional commutation $a a^d = a^d a$ in any normed ring $A$. -/
theorem commute_gDrazinInverse (a : A) : Commute a (gDrazinInverse a) := by
  by_cases ha : IsGDrazinInvertible a
  · exact ha.isGDrazinInverseOf_gDrazinInverse.commute
  · rw [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha]
    exact Commute.zero_right a

/-- Unconditional outer-inverse absorption $a^d a a^d = a^d$ in any normed ring $A$. -/
@[simp, grind =] theorem gDrazinInverse_mul_self (a : A) :
    gDrazinInverse a * a * gDrazinInverse a = gDrazinInverse a := by
  by_cases ha : IsGDrazinInvertible a
  · exact ha.isGDrazinInverseOf_gDrazinInverse.mul_self
  · simp [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha]

/-- For algebraically Drazin-invertible $a \in A$, `gDrazinInverse a = drazinInverse a`. -/
theorem gDrazinInverse_eq_drazinInverse {a : A} (ha : IsDrazinInvertible a) :
    gDrazinInverse a = drazinInverse a :=
  (IsGDrazinInverseOf.eq_gDrazinInverse
    (isGDrazinInverseOf_of_isDrazinInverseOf ha.isDrazinInverseOf_drazinInverse)).symm

/-- The *spectral idempotent* $a^\pi = 1 - a a^d$ of $a$ in a normed ring $A$. -/
noncomputable def gDrazinSpectralIdempotent (a : A) : A := 1 - a * gDrazinInverse a

/-- Definitional unfolding of `gDrazinSpectralIdempotent`. -/
theorem gDrazinSpectralIdempotent_def (a : A) :
    gDrazinSpectralIdempotent a = 1 - a * gDrazinInverse a := rfl

/-- For every $a \in A$, `gDrazinSpectralIdempotent a` is unconditionally idempotent. -/
@[simp] theorem isIdempotentElem_gDrazinSpectralIdempotent (a : A) :
    IsIdempotentElem (gDrazinSpectralIdempotent a) :=
  (isIdempotentElem_mul_of_mul_self (gDrazinInverse_mul_self a)).one_sub

/-- Unconditional commutation $a (1 - a a^d) = (1 - a a^d) a$ in any normed ring $A$. -/
theorem commute_gDrazinSpectralIdempotent (a : A) : Commute a (gDrazinSpectralIdempotent a) :=
  (Commute.one_right a).sub_right ((Commute.refl a).mul_right (commute_gDrazinInverse a))

/-- Unconditional annihilation $(1 - a a^d) a^d = 0$. -/
@[simp, grind =] theorem gDrazinSpectralIdempotent_mul_gDrazinInverse (a : A) :
    gDrazinSpectralIdempotent a * gDrazinInverse a = 0 := by
  rw [gDrazinSpectralIdempotent_def, sub_mul, one_mul, (commute_gDrazinInverse a).eq,
    gDrazinInverse_mul_self, sub_self]

/-- Unconditional annihilation $a^d (1 - a a^d) = 0$. -/
@[simp, grind =] theorem gDrazinInverse_mul_gDrazinSpectralIdempotent (a : A) :
    gDrazinInverse a * gDrazinSpectralIdempotent a = 0 := by
  rw [gDrazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc,
    gDrazinInverse_mul_self, sub_self]

/-- For g-Drazin invertible $a \in A$, the defect $a (1 - a a^d)$ is quasinilpotent. -/
theorem IsGDrazinInvertible.isQuasinilpotent_mul_gDrazinSpectralIdempotent {a : A}
    (ha : IsGDrazinInvertible a) : IsQuasinilpotent (a * gDrazinSpectralIdempotent a) := by
  rw [gDrazinSpectralIdempotent_def, mul_one_sub_mul_eq_sub_sq_mul]
  exact ha.isGDrazinInverseOf_gDrazinInverse.isQuasinilpotent_sub_sq_mul

/-- Every unit $u \in A^\times$ has g-Drazin inverse $u^{-1}$. -/
@[simp, grind =] theorem gDrazinInverse_coe_unit (u : Aˣ) :
    gDrazinInverse (u : A) = (↑u⁻¹ : A) :=
  (IsGDrazinInverseOf.eq_gDrazinInverse
    (isGDrazinInverseOf_of_isDrazinInverseOf u.isDrazinInverseOf_inv)).symm

/-- Every unit $a \in A$ is g-Drazin invertible. -/
theorem isGDrazinInvertible_of_isUnit {a : A} (ha : IsUnit a) : IsGDrazinInvertible a :=
  isGDrazinInvertible_of_isDrazinInvertible ha.isDrazinInvertible

/-- For any unit $a \in A$, `gDrazinInverse a` equals `(ha.unit⁻¹ : A)`. -/
theorem gDrazinInverse_of_isUnit {a : A} (ha : IsUnit a) :
    gDrazinInverse a = (↑ha.unit⁻¹ : A) := by
  conv_lhs => rw [← ha.unit_spec]
  exact gDrazinInverse_coe_unit ha.unit

/-- The identity $1 \in A$ is g-Drazin invertible. -/
theorem isGDrazinInvertible_one : IsGDrazinInvertible (1 : A) :=
  isGDrazinInvertible_of_isUnit isUnit_one

/-- In any normed ring $A$, `gDrazinInverse 1 = 1`. -/
@[simp, grind =] theorem gDrazinInverse_one : gDrazinInverse (1 : A) = 1 :=
  gDrazinInverse_coe_unit 1

/-- Every quasinilpotent element of $A$ admits $0$ as its g-Drazin inverse. -/
theorem isGDrazinInvertible_of_isQuasinilpotent {a : A} (ha : IsQuasinilpotent a) :
    IsGDrazinInvertible a := ⟨0, Commute.zero_right a, by simp, by simpa using ha⟩

/-- The g-Drazin inverse of any quasinilpotent element of $A$ is $0$. -/
theorem gDrazinInverse_of_isQuasinilpotent {a : A} (ha : IsQuasinilpotent a) :
    gDrazinInverse a = 0 :=
  (IsGDrazinInverseOf.eq_gDrazinInverse
    ⟨Commute.zero_right a, by simp, by simpa using ha⟩).symm

/-- The zero element $0 \in A$ is g-Drazin invertible. -/
theorem isGDrazinInvertible_zero : IsGDrazinInvertible (0 : A) :=
  isGDrazinInvertible_of_isQuasinilpotent isQuasinilpotent_zero

/-- In any normed ring $A$, `gDrazinInverse 0 = 0`. -/
@[simp, grind =] theorem gDrazinInverse_zero : gDrazinInverse (0 : A) = 0 :=
  gDrazinInverse_of_isQuasinilpotent isQuasinilpotent_zero

/-- Every idempotent $p \in A$ is its own g-Drazin inverse. -/
theorem isGDrazinInverseOf_self_of_isIdempotentElem {p : A} (hp : IsIdempotentElem p) :
    IsGDrazinInverseOf p p :=
  isGDrazinInverseOf_of_isDrazinInverseOf (IsIdempotentElem.isDrazinInverseOf_self hp)

/-- Every idempotent $p \in A$ is g-Drazin invertible. -/
theorem isGDrazinInvertible_of_isIdempotentElem {p : A} (hp : IsIdempotentElem p) :
    IsGDrazinInvertible p := ⟨p, isGDrazinInverseOf_self_of_isIdempotentElem hp⟩

/-- For an idempotent $p \in A$, `gDrazinInverse p = p`. -/
theorem gDrazinInverse_of_isIdempotentElem {p : A} (hp : IsIdempotentElem p) :
    gDrazinInverse p = p :=
  (IsGDrazinInverseOf.eq_gDrazinInverse (isGDrazinInverseOf_self_of_isIdempotentElem hp)).symm

end GDrazinUniqueness

/-! ### 3. Peirce $2 \times 2$ Matrix Representation -/

section PeirceRepresentation

variable {A : Type*} [Ring A]

/-- Complementary idempotent ($p_0 = p$, $p_1 = 1 - p$) associated with $p \in A$. -/
def peirceProj (p : A) (i : Fin 2) : A := if i = 0 then p else 1 - p

/-- Definitional unfolding of `peirceProj`. -/
theorem peirceProj_def (p : A) (i : Fin 2) : peirceProj p i = if i = 0 then p else 1 - p := rfl

/-- Evaluation of `peirceProj` at index `0`. -/
@[simp, grind =] theorem peirceProj_zero (p : A) : peirceProj p 0 = p := rfl

/-- Evaluation of `peirceProj` at index `1`. -/
@[simp, grind =] theorem peirceProj_one (p : A) : peirceProj p 1 = 1 - p := rfl

/-- Orthogonality of the complementary Peirce projections associated with an idempotent $p$. -/
theorem peirceProj_mul_peirceProj {p : A} (hp : IsIdempotentElem p) (i j : Fin 2) :
    peirceProj p i * peirceProj p j = if i = j then peirceProj p i else 0 := by
  fin_cases i <;> fin_cases j
  · simpa [peirceProj] using hp.eq
  · simpa [peirceProj] using hp.mul_one_sub_self
  · simpa [peirceProj] using hp.one_sub_mul_self
  · simpa [peirceProj] using hp.one_sub.eq

/-- $2 \times 2$ Peirce matrix $(p_i x p_j)_{0 \le i, j < 2}$ of $x \in A$ relative to $p \in A$. -/
def peirceMatrix (p x : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ peirceProj p i * x * peirceProj p j

/-- Definitional unfolding of `peirceMatrix`. -/
theorem peirceMatrix_def (p x : A) :
    peirceMatrix p x = Matrix.of fun i j ↦ peirceProj p i * x * peirceProj p j := rfl

/-- Entrywise evaluation of `peirceMatrix`. -/
@[simp, grind =] theorem peirceMatrix_apply (p x : A) (i j : Fin 2) :
    peirceMatrix p x i j = peirceProj p i * x * peirceProj p j := rfl

/-- Reconstruction of $x \in A$ as the sum of the four entries of `peirceMatrix p x`. -/
theorem sum_peirceMatrix_eq (p x : A) :
    ∑ i : Fin 2, ∑ j : Fin 2, peirceMatrix p x i j = x := by
  simp only [Fin.sum_univ_two, peirceMatrix_apply, peirceProj_zero, peirceProj_one]
  noncomm_ring

/-- **Uniqueness of the Peirce $2 \times 2$ matrix representation**: any $2 \times 2$ matrix
$M$ with $M_{ij} \in p_i A p_j$ summing to $x$ equals `peirceMatrix p x`. -/
theorem peirceMatrix_unique {p x : A} (hp : IsIdempotentElem p) {M : Matrix (Fin 2) (Fin 2) A}
    (hblock : ∀ i j, M i j = peirceProj p i * M i j * peirceProj p j)
    (hsum : ∑ i : Fin 2, ∑ j : Fin 2, M i j = x) : M = peirceMatrix p x := by
  ext i j
  have hmul : peirceProj p i * x * peirceProj p j =
      ∑ i' : Fin 2, ∑ j' : Fin 2, peirceProj p i * M i' j' * peirceProj p j := by
    rw [← hsum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ i' j' : Fin 2,
      peirceProj p i * M i' j' * peirceProj p j = if i' = i ∧ j' = j then M i j else 0 := by
    intro i' j'
    calc peirceProj p i * M i' j' * peirceProj p j
        = (peirceProj p i * peirceProj p i') * M i' j' * (peirceProj p j' * peirceProj p j) := by
          nth_rw 1 [hblock i' j']
          simp only [mul_assoc]
      _ = if i' = i ∧ j' = j then M i j else 0 := by
          rw [peirceProj_mul_peirceProj hp i i', peirceProj_mul_peirceProj hp j' j]
          by_cases hi : i = i' <;> by_cases hj : j' = j
          · subst hi; subst hj; simp only [↓reduceIte, and_self]; exact (hblock i j').symm
          · simp [hj]
          · simp [hi, Ne.symm hi]
          · simp [hi, hj]
  simp_rw [hterm] at hmul
  rw [peirceMatrix_apply, hmul]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

end PeirceRepresentation

end Papers.arxiv_2312_05002
