module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, Olga Liivapuu, "Transposed
   Poisson superalgebra", arXiv:2311.02604 (v1), https://arxiv.org/abs/2311.02604. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02604.GradedDifferential
public import TauCeti.Geometry.Manifold.DeRham.Algebra

import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorField.Derivation
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Transposed Poisson Bracket on Closed Differential Forms and de Rham Cohomology

This module formalizes Section 4 (Part 2, lines 218–243, Proposition 1 and the induced de Rham
cohomology bracket) of Viktor Abramov and Olga Liivapuu, *Transposed Poisson superalgebra*
(`arXiv:2311.02604v1`), under standard Lean axioms, together with an explicit non-vacuity witness
on the real line `M = ℝ`:

1. **Homogeneous bracket of forms & Proposition 1**: `smoothFormLieBracket X` on homogeneous
   `SmoothForm I M ℝ`, agreement with `TotalSmoothForm` (`ofForm_smoothFormLieBracket`), Koszul
   form (`smoothFormLieBracket_eq_koszul`), exactness of `SmoothForm.lieDeriv X` on closed forms,
   closure under `[·, ·]_X` via Cartan's formula and `d² = 0`
   (`smoothFormLieBracket_mem_closedForms`), explicit primitive formula
   `smoothFormLieBracket_mextDerivₗ` / `smoothFormLieBracket_mextDerivₗ_eq_koszul`, ideal property
   for exact forms, and vanishing in cohomology (`smoothFormLieBracket_mem_exactForms_of_closed`).
2. **Induced bracket on `TauCeti.deRhamAlgebra I M`**: parity grading
   `deRhamAlgebraParityGrading`, induced `deRhamLieDeriv`, `deRhamCohomologyBracket`,
   `deRhamAlgebraBracket`, `lieSuperalgebraOfDeRhamAlgebra`,
   `isTransposedPoissonSuperalgebra_deRhamAlgebra`, and identical vanishing
   (`deRhamLieDeriv_eq_zero`, `deRhamCohomologyBracket_eq_zero`, `deRhamAlgebraBracket_eq_zero`).
3. **Non-vacuity on `M = ℝ`**: `totalSmoothForm_real_bracket_nontrivial` constructs an explicit
   unit vector field `X_unit` and functions `f(t) = t`, `g(t) = t²` showing that the bracket on
   `C^∞(ℝ)` and `TotalSmoothForm` is genuinely nonzero even though the cohomology bracket vanishes.

## Source correspondence

- `main.tex` (`arXiv:2311.02604v1`):
  - `\label{graded bracket of forms}` (lines 210–213): `smoothFormLieBracket`,
    `smoothFormLieBracket_eq_koszul`.
  - `\label{proposition 1}` (lines 218–241): `smoothFormLieBracket_mem_closedForms`,
    `smoothFormLieBracket_mextDerivₗ`, `smoothFormLieBracket_mextDerivₗ_eq_koszul`,
    `smoothFormLieBracket_mem_exactForms_of_exact_closed`,
    `smoothFormLieBracket_mem_exactForms_of_closed_exact`.
  - Induced de Rham cohomology bracket (line 242): `deRhamCohomologyBracket`,
    `deRhamAlgebraBracket`, `isTransposedPoissonSuperalgebra_deRhamAlgebra`,
    `deRhamAlgebraBracket_eq_zero`.
-/

public section

namespace Papers.arxiv_2311_02604

open Superalgebra TauCeti
open scoped ContDiff Manifold DirectSum

/-! ### 1. Homogeneous Form Bracket and Proposition 1 -/

section HomogeneousFormBracket

open TotalSmoothForm (ofForm)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private lemma ofForm_linearEquivCast {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a) :
    ofForm (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) h φ) = ofForm φ := by
  subst h; rfl

private lemma linearEquivCast_cast_eq_self {a b : ℕ} (h₁ : a = b) (h₂ : b = a)
    (φ : SmoothForm I M ℝ a) :
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) h₂
      (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) h₁ φ) = φ := by
  subst h₁; simp

private lemma linearEquivCast_mem_exactForms {a b : ℕ} (h : a = b) {φ : SmoothForm I M ℝ a}
    (hφ : φ ∈ TauCeti.exactForms I M a) :
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) h φ ∈ TauCeti.exactForms I M b := by
  subst h; simpa using hφ

/-- Graded Lie bracket `[φ, θ]_X = φ ∧ ℒ_X(θ) - ℒ_X(φ) ∧ θ` on homogeneous smooth differential
forms of degrees `p` and `q` along a smooth vector field `X`. -/
noncomputable def smoothFormLieBracket
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ} :
    SmoothForm I M ℝ p →ₗ[ℝ] SmoothForm I M ℝ q →ₗ[ℝ] SmoothForm I M ℝ (p + q) :=
  LinearMap.mk₂ ℝ
    (fun φ θ ↦ φ.wedge (SmoothForm.lieDeriv X θ) - (SmoothForm.lieDeriv X φ).wedge θ)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_sub])

/-- Definitional unfolding of `smoothFormLieBracket`. -/
theorem smoothFormLieBracket_def
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ} :
    smoothFormLieBracket X (p := p) (q := q) =
      LinearMap.mk₂ ℝ
        (fun φ θ ↦ φ.wedge (SmoothForm.lieDeriv X θ) - (SmoothForm.lieDeriv X φ).wedge θ)
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
        (fun _ _ _ ↦ by simp only [map_add]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, smul_sub]) := by rfl

/-- Evaluation formula for `smoothFormLieBracket`. -/
@[simp, grind =]
theorem smoothFormLieBracket_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ}
    (φ : SmoothForm I M ℝ p) (θ : SmoothForm I M ℝ q) :
    smoothFormLieBracket X φ θ =
      φ.wedge (SmoothForm.lieDeriv X θ) - (SmoothForm.lieDeriv X φ).wedge θ := by rfl

/-- Embedding `smoothFormLieBracket X φ θ` into `TotalSmoothForm I M` agrees with
`derivationSuperbracket (totalLieDeriv X)`. -/
theorem ofForm_smoothFormLieBracket
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ}
    (φ : SmoothForm I M ℝ p) (θ : SmoothForm I M ℝ q) :
    ofForm (smoothFormLieBracket X φ θ) =
      derivationSuperbracket (totalLieDeriv X) (ofForm φ) (ofForm θ) := by
  rw [smoothFormLieBracket_apply, derivationSuperbracket_apply, map_sub,
    totalLieDeriv_ofForm, totalLieDeriv_ofForm, TotalSmoothForm.ofForm_mul_ofForm,
    TotalSmoothForm.ofForm_mul_ofForm]

/-- Koszul-signed expression `[φ, θ]_X = φ ∧ ℒ_X(θ) - (-1)^{pq} θ ∧ ℒ_X(φ)`. -/
theorem smoothFormLieBracket_eq_koszul
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ}
    (φ : SmoothForm I M ℝ p) (θ : SmoothForm I M ℝ q) :
    smoothFormLieBracket X φ θ =
      φ.wedge (SmoothForm.lieDeriv X θ) -
        (-1 : ℝ) ^ (p * q) •
          LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) (Nat.add_comm q p)
            (θ.wedge (SmoothForm.lieDeriv X φ)) := by
  apply TotalSmoothForm.ofForm_injective
  rw [ofForm_smoothFormLieBracket, derivationSuperbracket_apply, totalLieDeriv_ofForm,
    totalLieDeriv_ofForm, TotalSmoothForm.ofForm_mul_comm (SmoothForm.lieDeriv X φ) θ,
    TotalSmoothForm.ofForm_mul_ofForm, TotalSmoothForm.ofForm_mul_ofForm,
    ← ofForm_linearEquivCast (Nat.add_comm q p), ← TotalSmoothForm.ofForm_smul, ← map_sub]

/-- Graded skew-symmetry of `smoothFormLieBracket`:
`[φ, θ]_X = -(-1)^{pq} [θ, φ]_X`. -/
theorem smoothFormLieBracket_skew
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ}
    (φ : SmoothForm I M ℝ p) (θ : SmoothForm I M ℝ q) :
    smoothFormLieBracket X φ θ =
      -((-1 : ℝ) ^ (p * q) •
        LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) (Nat.add_comm q p)
          (smoothFormLieBracket X θ φ)) := by
  apply TotalSmoothForm.ofForm_injective
  rw [ofForm_smoothFormLieBracket, map_neg, map_smul, ofForm_linearEquivCast,
    ofForm_smoothFormLieBracket, derivationSuperbracket_apply, derivationSuperbracket_apply,
    totalLieDeriv_ofForm, totalLieDeriv_ofForm,
    TotalSmoothForm.ofForm_mul_comm φ (SmoothForm.lieDeriv X θ),
    TotalSmoothForm.ofForm_mul_comm (SmoothForm.lieDeriv X φ) θ, ← smul_sub, ← smul_neg,
    neg_sub]

/-- For every closed smooth `k`-form `φ`, the Lie derivative `SmoothForm.lieDeriv X φ` is
closed. -/
theorem smoothForm_lieDeriv_mem_closedForms
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ TauCeti.closedForms I M k) :
    SmoothForm.lieDeriv X φ ∈ TauCeti.closedForms I M k := by
  rw [TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_lieDeriv,
    (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ, map_zero]

/-- For every closed smooth `k`-form `φ`, the Lie derivative `SmoothForm.lieDeriv X φ` is
exact. -/
theorem smoothForm_lieDeriv_mem_exactForms_of_closed
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ TauCeti.closedForms I M k) : SmoothForm.lieDeriv X φ ∈ TauCeti.exactForms I M k := by
  cases k with
  | zero =>
    rw [TauCeti.exactForms_zero, Submodule.mem_bot,
      SmoothForm.lieDeriv_zero_eq_interior_mextDeriv,
      (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ, SmoothForm.interior_zero]
  | succ r =>
    rw [TauCeti.exactForms_succ, LinearMap.mem_range]
    have hclosed : φ.IsClosed :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero φ).mpr
        ((TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ)
    exact ⟨φ.interior X, (SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed X hclosed).symm⟩

/-- **Proposition 1 (Part 1)**: The graded Lie bracket `[φ, θ]_X` of two closed smooth forms is
closed, proved by differentiating Cartan's magic formula `ℒ_X = d i_X + i_X d` and applying
`d² = 0`. -/
theorem smoothFormLieBracket_mem_closedForms
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ}
    {φ : SmoothForm I M ℝ p} {θ : SmoothForm I M ℝ q}
    (hφ : φ ∈ TauCeti.closedForms I M p) (hθ : θ ∈ TauCeti.closedForms I M q) :
    smoothFormLieBracket X φ θ ∈ TauCeti.closedForms I M (p + q) := by
  have hd_lie (k : ℕ) (η : SmoothForm I M ℝ k) (hη : η ∈ TauCeti.closedForms I M k) :
      mextDerivₗ I k (SmoothForm.lieDeriv X η) = 0 := by
    have h0 : mextDerivₗ I k η = 0 := (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I η).mp hη
    cases k with
    | zero =>
      rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, h0, SmoothForm.interior_zero, map_zero]
    | succ r =>
      rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, h0, SmoothForm.interior_zero, zero_add]
      exact LinearMap.congr_fun (TauCeti.mextDerivₗ_comp_mextDerivₗ I r) (η.interior X)
  rw [TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero, smoothFormLieBracket_apply, map_sub,
    SmoothForm.mextDerivₗ_wedge, SmoothForm.mextDerivₗ_wedge,
    (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ,
    (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I θ).mp hθ,
    hd_lie p φ hφ, hd_lie q θ hθ]
  simp only [LinearMap.zero_apply, map_zero, smul_zero, add_zero, sub_self]

/-- **Proposition 1 (Cartan exactness identity)**: For any `ζ : Ω^r(M)` and closed `θ ∈ Ω^q_c(M)`,
`[dζ, θ]_X = d(ζ ∧ ℒ_X(θ) - ℒ_X(ζ) ∧ θ)`. -/
theorem smoothFormLieBracket_mextDerivₗ
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {r q : ℕ}
    (ζ : SmoothForm I M ℝ r) {θ : SmoothForm I M ℝ q} (hθ : θ ∈ TauCeti.closedForms I M q) :
    smoothFormLieBracket X (mextDerivₗ I r ζ) θ =
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
        (by omega : (r + q) + 1 = (r + 1) + q)
        (mextDerivₗ I (r + q)
          (ζ.wedge (SmoothForm.lieDeriv X θ) - (SmoothForm.lieDeriv X ζ).wedge θ)) := by
  have hdθ : mextDerivₗ I q θ = 0 := (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero I θ).mp hθ
  have hdlθ : mextDerivₗ I q (SmoothForm.lieDeriv X θ) = 0 := by
    rw [SmoothForm.mextDerivₗ_lieDeriv, hdθ, map_zero]
  rw [map_sub, SmoothForm.mextDerivₗ_wedge, SmoothForm.mextDerivₗ_wedge, hdlθ, hdθ]
  simp only [map_zero, smul_zero, add_zero, SmoothForm.mextDerivₗ_lieDeriv]
  rw [map_sub, linearEquivCast_cast_eq_self, linearEquivCast_cast_eq_self,
    smoothFormLieBracket_apply]

/-- Koszul-signed form of `smoothFormLieBracket_mextDerivₗ`:
`[dζ, θ]_X = d(ζ ∧ ℒ_X(θ) - (-1)^{rq} θ ∧ ℒ_X(ζ))`. -/
theorem smoothFormLieBracket_mextDerivₗ_eq_koszul
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {r q : ℕ}
    (ζ : SmoothForm I M ℝ r) {θ : SmoothForm I M ℝ q} (hθ : θ ∈ TauCeti.closedForms I M q) :
    smoothFormLieBracket X (mextDerivₗ I r ζ) θ =
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
        (by omega : (r + q) + 1 = (r + 1) + q)
        (mextDerivₗ I (r + q)
          (ζ.wedge (SmoothForm.lieDeriv X θ) -
            (-1 : ℝ) ^ (r * q) •
              LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) (Nat.add_comm q r)
                (θ.wedge (SmoothForm.lieDeriv X ζ)))) := by
  rw [smoothFormLieBracket_mextDerivₗ X ζ hθ, ← smoothFormLieBracket_apply X ζ θ,
    smoothFormLieBracket_eq_koszul]

/-- **Proposition 1 (Part 2, left exact)**: The bracket `[φ, θ]_X` of an exact form `φ` and a
closed form `θ` is exact. -/
theorem smoothFormLieBracket_mem_exactForms_of_exact_closed
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ}
    {φ : SmoothForm I M ℝ p} {θ : SmoothForm I M ℝ q}
    (hφ : φ ∈ TauCeti.exactForms I M p) (hθ : θ ∈ TauCeti.closedForms I M q) :
    smoothFormLieBracket X φ θ ∈ TauCeti.exactForms I M (p + q) := by
  cases p with
  | zero =>
    rw [TauCeti.exactForms_zero, Submodule.mem_bot] at hφ
    subst hφ; simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem]
  | succ r =>
    rw [TauCeti.exactForms_succ, LinearMap.mem_range] at hφ
    rcases hφ with ⟨ζ, rfl⟩
    rw [smoothFormLieBracket_mextDerivₗ X ζ hθ]
    refine linearEquivCast_mem_exactForms (by omega : (r + q) + 1 = (r + 1) + q) ?_
    rw [TauCeti.exactForms_succ]
    exact LinearMap.mem_range_self _ _

/-- **Proposition 1 (Part 2, right exact)**: The bracket `[φ, θ]_X` of a closed form `φ` and an
exact form `θ` is exact. -/
theorem smoothFormLieBracket_mem_exactForms_of_closed_exact
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ}
    {φ : SmoothForm I M ℝ p} {θ : SmoothForm I M ℝ q}
    (hφ : φ ∈ TauCeti.closedForms I M p) (hθ : θ ∈ TauCeti.exactForms I M q) :
    smoothFormLieBracket X φ θ ∈ TauCeti.exactForms I M (p + q) := by
  rw [smoothFormLieBracket_skew]
  exact Submodule.neg_mem _ <| Submodule.smul_mem _ _ <|
    linearEquivCast_mem_exactForms (Nat.add_comm q p)
      (smoothFormLieBracket_mem_exactForms_of_exact_closed X hθ hφ)

/-- **Stronger cohomology vanishing**: By Cartan's magic formula, `[φ, θ]_X` is exact for *all*
closed forms `φ` and `θ`. -/
theorem smoothFormLieBracket_mem_exactForms_of_closed
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {p q : ℕ}
    {φ : SmoothForm I M ℝ p} {θ : SmoothForm I M ℝ q}
    (hφ : φ ∈ TauCeti.closedForms I M p) (hθ : θ ∈ TauCeti.closedForms I M q) :
    smoothFormLieBracket X φ θ ∈ TauCeti.exactForms I M (p + q) := by
  rw [smoothFormLieBracket_apply]
  exact Submodule.sub_mem _
    (SmoothForm.wedge_mem_exactForms_of_right_mem hφ
      (smoothForm_lieDeriv_mem_exactForms_of_closed X hθ))
    (SmoothForm.wedge_mem_exactForms_of_left_mem
      (smoothForm_lieDeriv_mem_exactForms_of_closed X hφ) hθ)

end HomogeneousFormBracket

/-! ### 2. Induced Bracket on `TauCeti.deRhamAlgebra I M` -/

section DeRhamAlgebraStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I M) in
/-- Parity-coarsened `ZMod 2`-grading on the de Rham cohomology algebra
`TauCeti.deRhamAlgebra I M`. -/
noncomputable abbrev deRhamAlgebraParityGrading :
    ZMod 2 → Submodule ℝ (TauCeti.deRhamAlgebra I M) :=
  TauCeti.coarsenGrading (DirectSum.summand ℝ (TauCeti.deRhamCohomology I M))
    (Nat.castAddMonoidHom (ZMod 2))

private lemma deRham_koszulSign_natCast_smul {A : Type*} [AddCommGroup A] [Module ℝ A]
    (k l : ℕ) (x : A) :
    koszulSign (k : ZMod 2) (l : ZMod 2) • x = (-1 : ℝ) ^ (k * l) • x := by
  have hev (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  have hod (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
    rw [← Nat.not_even_iff_odd, ← hev]
    rcases eq_zero_or_eq_one (n : ZMod 2) with h | h <;> simp [h]
  rcases eq_zero_or_eq_one (k : ZMod 2) with hk | hk <;>
    rcases eq_zero_or_eq_one (l : ZMod 2) with hl | hl <;>
    simp only [hk, hl, koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
      Units.neg_smul, one_smul]
  · rw [((hev k).mp hk).mul_right l |>.neg_one_pow, one_smul]
  · rw [((hev k).mp hk).mul_right l |>.neg_one_pow, one_smul]
  · rw [((hev l).mp hl).mul_left k |>.neg_one_pow, one_smul]
  · rw [(((hod k).mp hk).mul ((hod l).mp hl)).neg_one_pow, neg_one_smul]

/-- `(TauCeti.deRhamAlgebra I M, deRhamAlgebraParityGrading I M)` is a supercommutative
`ℝ`-algebra. -/
theorem isSuperCommutative_deRhamAlgebraParityGrading :
    IsSuperCommutative (deRhamAlgebraParityGrading I M) where
  mul_comm_koszul {i j a b} ha hb := by
    refine TauCeti.coarsenGrading_induction
      (motive := fun x ↦ x * b = koszulSign i j • (b * x)) ha (fun k hk x hx ↦ ?_) (by simp)
      fun _ _ hx hy ↦ by rw [add_mul, mul_add, hx, hy, smul_add]
    refine TauCeti.coarsenGrading_induction
      (motive := fun y ↦ x * y = koszulSign i j • (y * x)) hb (fun l hl y hy ↦ ?_) (by simp)
      fun _ _ hu hv ↦ by rw [mul_add, add_mul, hu, hv, smul_add]
    rcases DirectSum.mem_summand.mp hx with ⟨c, rfl⟩
    rcases DirectSum.mem_summand.mp hy with ⟨d, rfl⟩
    have hk' : (k : ZMod 2) = i := hk
    have hl' : (l : ZMod 2) = j := hl
    rw [← hk', ← hl', deRham_koszulSign_natCast_smul, TauCeti.deRhamAlgebra.of_mul_of_comm]

local instance instIsSuperCommutativeDeRhamAlgebraParityGrading :
    IsSuperCommutative (deRhamAlgebraParityGrading I M) :=
  isSuperCommutative_deRhamAlgebraParityGrading

/-- Induced Lie derivative on `deRhamCohomology I M k` descended from `SmoothForm.lieDeriv X`. -/
noncomputable def deRhamLieDeriv
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    TauCeti.deRhamCohomology I M k →ₗ[ℝ] TauCeti.deRhamCohomology I M k :=
  LinearMap.liftOfSurjective (R := ℝ) (M := TauCeti.closedForms I M k)
    (M₂ := TauCeti.deRhamCohomology I M k) (M₃ := TauCeti.deRhamCohomology I M k)
    (f := TauCeti.deRhamCohomology.mk I k) (TauCeti.deRhamCohomology.mk_surjective I k)
    ⟨(TauCeti.deRhamCohomology.mk I k).comp
        ({ toFun := fun φ ↦ ⟨SmoothForm.lieDeriv X φ.1,
            smoothForm_lieDeriv_mem_closedForms X φ.2⟩
           map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
           map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) } :
          TauCeti.closedForms I M k →ₗ[ℝ] TauCeti.closedForms I M k),
      fun φ _ ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, TauCeti.deRhamCohomology.mk_eq_zero_iff]
        exact smoothForm_lieDeriv_mem_exactForms_of_closed X φ.2⟩

/-- Evaluation of `deRhamLieDeriv` on cohomology classes of closed forms. -/
@[simp, grind =]
theorem deRhamLieDeriv_mk
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (φ : TauCeti.closedForms I M k) :
    deRhamLieDeriv X k (TauCeti.deRhamCohomology.mk I k φ) =
      TauCeti.deRhamCohomology.mk I k
        ⟨SmoothForm.lieDeriv X φ.1, smoothForm_lieDeriv_mem_closedForms X φ.2⟩ := by
  rw [deRhamLieDeriv, LinearMap.equivOfSurjective_apply]
  rfl

/-- By Cartan's magic formula, `deRhamLieDeriv X k` vanishes identically on cohomology. -/
theorem deRhamLieDeriv_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    deRhamLieDeriv X k = 0 := by
  ext c
  obtain ⟨φ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I k c
  rw [deRhamLieDeriv_mk, LinearMap.zero_apply, TauCeti.deRhamCohomology.mk_eq_zero_iff]
  exact smoothForm_lieDeriv_mem_exactForms_of_closed X φ.2

private noncomputable def closedFormLieBracketClass
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k l : ℕ) :
    TauCeti.closedForms I M k →ₗ[ℝ] TauCeti.closedForms I M l →ₗ[ℝ]
      TauCeti.deRhamCohomology I M (k + l) :=
  LinearMap.mk₂ ℝ
    (fun φ θ ↦ TauCeti.deRhamCohomology.mk I (k + l)
      ⟨smoothFormLieBracket X φ.1 θ.1, smoothFormLieBracket_mem_closedForms X φ.2 θ.2⟩)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; exact Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; exact Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _))
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; exact Subtype.ext (map_smul _ _ _))

private theorem closedFormLieBracketClass_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k l : ℕ}
    (φ : TauCeti.closedForms I M k) (θ : TauCeti.closedForms I M l) :
    closedFormLieBracketClass X k l φ θ =
      TauCeti.deRhamCohomology.mk I (k + l)
        ⟨smoothFormLieBracket X φ.1 θ.1, smoothFormLieBracket_mem_closedForms X φ.2 θ.2⟩ :=
  LinearMap.mk₂_apply ℝ _ φ θ

private theorem ker_mk_le_ker_closedFormLieBracketClass_flip
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k l : ℕ) :
    LinearMap.ker (TauCeti.deRhamCohomology.mk I (M := M) l) ≤
      LinearMap.ker (closedFormLieBracketClass X k l).flip := by
  intro θ hθ
  rw [LinearMap.mem_ker, TauCeti.deRhamCohomology.mk_eq_zero_iff] at hθ
  rw [LinearMap.mem_ker]
  ext φ
  rw [LinearMap.flip_apply, closedFormLieBracketClass_apply, LinearMap.zero_apply,
    TauCeti.deRhamCohomology.mk_eq_zero_iff]
  exact smoothFormLieBracket_mem_exactForms_of_closed_exact X φ.2 hθ

private noncomputable def closedFormCohomologyLieBracketRight
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k l : ℕ) :
    TauCeti.deRhamCohomology I M l →ₗ[ℝ] TauCeti.closedForms I M k →ₗ[ℝ]
      TauCeti.deRhamCohomology I M (k + l) :=
  LinearMap.liftOfSurjective (R := ℝ) (M := TauCeti.closedForms I M l)
    (M₂ := TauCeti.deRhamCohomology I M l)
    (M₃ := TauCeti.closedForms I M k →ₗ[ℝ] TauCeti.deRhamCohomology I M (k + l))
    (f := TauCeti.deRhamCohomology.mk I (M := M) l) (TauCeti.deRhamCohomology.mk_surjective I l)
    ⟨(closedFormLieBracketClass X k l).flip, ker_mk_le_ker_closedFormLieBracketClass_flip X k l⟩

private theorem closedFormCohomologyLieBracketRight_mk
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k l : ℕ}
    (φ : TauCeti.closedForms I M k) (θ : TauCeti.closedForms I M l) :
    closedFormCohomologyLieBracketRight X k l (TauCeti.deRhamCohomology.mk I l θ) φ =
      closedFormLieBracketClass X k l φ θ := by
  rw [closedFormCohomologyLieBracketRight, LinearMap.equivOfSurjective_apply,
    LinearMap.flip_apply]

private theorem ker_mk_le_ker_closedFormCohomologyLieBracketRight_flip
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k l : ℕ) :
    LinearMap.ker (TauCeti.deRhamCohomology.mk I (M := M) k) ≤
      LinearMap.ker (closedFormCohomologyLieBracketRight X k l).flip := by
  intro φ hφ
  rw [LinearMap.mem_ker, TauCeti.deRhamCohomology.mk_eq_zero_iff] at hφ
  rw [LinearMap.mem_ker]
  ext c
  obtain ⟨θ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I l c
  rw [LinearMap.flip_apply, closedFormCohomologyLieBracketRight_mk,
    closedFormLieBracketClass_apply, LinearMap.zero_apply,
    TauCeti.deRhamCohomology.mk_eq_zero_iff]
  exact smoothFormLieBracket_mem_exactForms_of_exact_closed X hφ θ.2

/-- Induced bilinear Lie bracket on de Rham cohomology `H^k(M) →ₗ H^l(M) →ₗ H^{k+l}(M)`
descended from `smoothFormLieBracket X` via Proposition 1. -/
noncomputable def deRhamCohomologyBracket
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k l : ℕ) :
    TauCeti.deRhamCohomology I M k →ₗ[ℝ] TauCeti.deRhamCohomology I M l →ₗ[ℝ]
      TauCeti.deRhamCohomology I M (k + l) :=
  LinearMap.liftOfSurjective (R := ℝ) (M := TauCeti.closedForms I M k)
    (M₂ := TauCeti.deRhamCohomology I M k)
    (M₃ := TauCeti.deRhamCohomology I M l →ₗ[ℝ] TauCeti.deRhamCohomology I M (k + l))
    (f := TauCeti.deRhamCohomology.mk I (M := M) k) (TauCeti.deRhamCohomology.mk_surjective I k)
    ⟨(closedFormCohomologyLieBracketRight X k l).flip,
      ker_mk_le_ker_closedFormCohomologyLieBracketRight_flip X k l⟩

/-- Evaluation of `deRhamCohomologyBracket` on cohomology classes of closed forms. -/
@[simp, grind =]
theorem deRhamCohomologyBracket_mk
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k l : ℕ}
    (φ : TauCeti.closedForms I M k) (θ : TauCeti.closedForms I M l) :
    deRhamCohomologyBracket X k l (TauCeti.deRhamCohomology.mk I k φ)
        (TauCeti.deRhamCohomology.mk I l θ) =
      TauCeti.deRhamCohomology.mk I (k + l)
        ⟨smoothFormLieBracket X φ.1 θ.1, smoothFormLieBracket_mem_closedForms X φ.2 θ.2⟩ := by
  rw [deRhamCohomologyBracket, LinearMap.equivOfSurjective_apply, LinearMap.flip_apply,
    closedFormCohomologyLieBracketRight_mk, closedFormLieBracketClass_apply]

/-- Total induced Lie derivative on `TauCeti.deRhamAlgebra I M`. -/
noncomputable def deRhamAlgebraLieDeriv
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    TauCeti.deRhamAlgebra I M →ₗ[ℝ] TauCeti.deRhamAlgebra I M :=
  DirectSum.toModule ℝ ℕ (TauCeti.deRhamAlgebra I M) fun k ↦
    (DirectSum.lof ℝ ℕ (TauCeti.deRhamCohomology I M) k).comp (deRhamLieDeriv X k)

/-- Action of `deRhamAlgebraLieDeriv X` on homogeneous cohomology classes. -/
@[simp, grind =]
theorem deRhamAlgebraLieDeriv_of
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k : ℕ}
    (a : TauCeti.deRhamCohomology I M k) :
    deRhamAlgebraLieDeriv X (DirectSum.of (TauCeti.deRhamCohomology I M) k a) =
      DirectSum.of (TauCeti.deRhamCohomology I M) k (deRhamLieDeriv X k a) :=
  DirectSum.toModule_lof ℝ k a

/-- `deRhamAlgebraLieDeriv X` vanishes identically on `TauCeti.deRhamAlgebra I M`. -/
theorem deRhamAlgebraLieDeriv_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    deRhamAlgebraLieDeriv X = 0 := by
  ext k a : 2
  simp [DirectSum.lof_eq_of, deRhamLieDeriv_eq_zero]

/-- `deRhamAlgebraLieDeriv X` is an even superderivation of `TauCeti.deRhamAlgebra I M`. -/
theorem isEvenSuperderivation_deRhamAlgebraLieDeriv
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsEvenSuperderivation (deRhamAlgebraParityGrading I M) (deRhamAlgebraLieDeriv X) := by
  rw [isEvenSuperderivation_iff, deRhamAlgebraLieDeriv_eq_zero]
  exact ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ Submodule.zero_mem _,
    fun _ _ ↦ by simp⟩

private noncomputable def deRhamCohomologyBracketLeft
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    TauCeti.deRhamCohomology I M k →ₗ[ℝ]
      TauCeti.deRhamAlgebra I M →ₗ[ℝ] TauCeti.deRhamAlgebra I M where
  toFun a := DirectSum.toModule ℝ ℕ (TauCeti.deRhamAlgebra I M) fun l ↦
    (DirectSum.lof ℝ ℕ (TauCeti.deRhamCohomology I M) (k + l)).comp
      (deRhamCohomologyBracket X k l a)
  map_add' a₁ a₂ := by
    ext l b : 2
    simp
  map_smul' r a := by
    ext l b : 2
    simp

/-- Induced bilinear Lie superbracket on `TauCeti.deRhamAlgebra I M`, lifted from
`deRhamCohomologyBracket X`. -/
noncomputable def deRhamAlgebraBracket
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    TauCeti.deRhamAlgebra I M →ₗ[ℝ]
      TauCeti.deRhamAlgebra I M →ₗ[ℝ] TauCeti.deRhamAlgebra I M :=
  DirectSum.toModule ℝ ℕ (TauCeti.deRhamAlgebra I M →ₗ[ℝ] TauCeti.deRhamAlgebra I M)
    (deRhamCohomologyBracketLeft X)

/-- Action of `deRhamAlgebraBracket X` on homogeneous cohomology classes. -/
@[simp, grind =]
theorem deRhamAlgebraBracket_of
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {k l : ℕ}
    (a : TauCeti.deRhamCohomology I M k) (b : TauCeti.deRhamCohomology I M l) :
    deRhamAlgebraBracket X (DirectSum.of (TauCeti.deRhamCohomology I M) k a)
        (DirectSum.of (TauCeti.deRhamCohomology I M) l b) =
      DirectSum.of (TauCeti.deRhamCohomology I M) (k + l) (deRhamCohomologyBracket X k l a b) := by
  change (DirectSum.toModule ℝ ℕ _ (deRhamCohomologyBracketLeft X)
      (DirectSum.lof ℝ ℕ (TauCeti.deRhamCohomology I M) k a))
      (DirectSum.lof ℝ ℕ (TauCeti.deRhamCohomology I M) l b) =
    DirectSum.of (TauCeti.deRhamCohomology I M) (k + l) (deRhamCohomologyBracket X k l a b)
  rw [DirectSum.toModule_lof]
  exact DirectSum.toModule_lof ℝ l b

/-- `deRhamAlgebraBracket X` agrees with the even-derivation superbracket of
`deRhamAlgebraLieDeriv X`. -/
theorem deRhamAlgebraBracket_eq_derivationSuperbracket
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    deRhamAlgebraBracket X = derivationSuperbracket (deRhamAlgebraLieDeriv X) := by
  ext k a l b : 4
  obtain ⟨φ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I k a
  obtain ⟨θ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I l b
  simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.lof_eq_of,
    deRhamAlgebraBracket_of, deRhamCohomologyBracket_mk, derivationSuperbracket_apply,
    deRhamAlgebraLieDeriv_of, deRhamLieDeriv_mk, DirectSum.of_mul_of,
    TauCeti.deRhamAlgebra.gMul_mul, TauCeti.deRhamCohomology.wedge_mk, ← map_sub]
  congr 1

/-- `LieSuperalgebra` structure on `(TauCeti.deRhamAlgebra I M, deRhamAlgebraParityGrading I M)`
induced by `deRhamAlgebraLieDeriv X`. -/
@[instance_reducible] noncomputable def lieSuperalgebraOfDeRhamAlgebra
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    LieSuperalgebra ℝ (deRhamAlgebraParityGrading I M) :=
  lieSuperalgebraOfEvenDerivation (isEvenSuperderivation_deRhamAlgebraLieDeriv X)

/-- The superbracket of `lieSuperalgebraOfDeRhamAlgebra X` coincides with
`deRhamAlgebraBracket X`. -/
theorem lieSuperalgebraOfDeRhamAlgebra_bracket
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    @LieSuperalgebra.bracket ℝ (TauCeti.deRhamAlgebra I M) _ _ _
        (deRhamAlgebraParityGrading I M) _ (lieSuperalgebraOfDeRhamAlgebra X) =
      deRhamAlgebraBracket X :=
  (lieSuperalgebraOfEvenDerivation_bracket _).trans
    (deRhamAlgebraBracket_eq_derivationSuperbracket X).symm

/-- `(TauCeti.deRhamAlgebra I M, deRhamAlgebraParityGrading I M)` equipped with
`deRhamAlgebraBracket X` is a transposed Poisson superalgebra. -/
theorem isTransposedPoissonSuperalgebra_deRhamAlgebra
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    @IsTransposedPoissonSuperalgebra ℝ (TauCeti.deRhamAlgebra I M) _ _ _ _ _
        (deRhamAlgebraParityGrading I M) _ _ _ (lieSuperalgebraOfDeRhamAlgebra X) :=
  isTransposedPoissonSuperalgebra_of_evenDerivation
    (isEvenSuperderivation_deRhamAlgebraLieDeriv X)

/-- The induced Lie bracket on `deRhamCohomology` vanishes identically. -/
theorem deRhamCohomologyBracket_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k l : ℕ) :
    deRhamCohomologyBracket X k l = 0 := by
  ext a b
  obtain ⟨φ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I k a
  obtain ⟨θ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I l b
  rw [deRhamCohomologyBracket_mk, LinearMap.zero_apply, LinearMap.zero_apply,
    TauCeti.deRhamCohomology.mk_eq_zero_iff]
  exact smoothFormLieBracket_mem_exactForms_of_closed X φ.2 θ.2

/-- The induced transposed Poisson superbracket on `TauCeti.deRhamAlgebra I M` vanishes
identically. -/
theorem deRhamAlgebraBracket_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    deRhamAlgebraBracket X = 0 := by
  ext k a l b : 4
  simp [DirectSum.lof_eq_of, deRhamCohomologyBracket_eq_zero]

end DeRhamAlgebraStructure

/-! ### 3. Concrete Non-Vacuity Witness on `M = ℝ` -/

section NonVacuityWitness

/-- Explicit non-vacuity witness on `M = ℝ`: with the unit vector field `X_unit = ∂_t` and smooth
functions `f(t) = t`, `g(t) = t²`, both the Wronskian bracket `[f, g]_{X_unit}` on `C^∞(ℝ)` and
the mixed bracket `[g, df]_{X_unit}` in `TotalSmoothForm 𝓘(ℝ, ℝ) ℝ` are nonzero (evaluating to `1`
and `-2` at `t = 1`), even though the descended bracket `deRhamAlgebraBracket X_unit` vanishes. -/
theorem totalSmoothForm_real_bracket_nontrivial :
    ∃ (X_unit : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯)
      (f g : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯),
      (∀ t : ℝ, X_unit t = (1 : ℝ)) ∧
      (∀ t : ℝ, f t = t) ∧
      (∀ t : ℝ, g t = t ^ 2) ∧
      smoothFunctionBracket X_unit f g 1 = 1 ∧
      smoothFunctionBracket X_unit f g ≠ 0 ∧
      (smoothFormLieBracket X_unit (SmoothForm.ofFunction g)
        (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f))).1 (1 : ℝ)
          ![((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ))] = -2 ∧
      derivationSuperbracket (totalLieDeriv X_unit)
          (TotalSmoothForm.ofForm (SmoothForm.ofFunction g))
          (TotalSmoothForm.ofForm (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f))) ≠ 0 := by
  let X_unit : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯ :=
    ⟨fun _ ↦ (1 : ℝ),
      contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, ℝ) (1 : ℝ) ∞⟩
  let f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
  let g : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := f * f
  have hX_eval : ∀ t : ℝ, X_unit t = (1 : ℝ) := fun _ ↦ rfl
  have hf_eval : ∀ t : ℝ, f t = t := fun _ ↦ rfl
  have hg_eval : ∀ t : ℝ, g t = t ^ 2 := fun t ↦ (sq t).symm
  have hXf : TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := 𝓘(ℝ, ℝ)) X_unit f = 1 := by
    ext t
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply]
    exact (mvfderiv_eq_fderiv_apply f t (1 : ℝ)).trans <| by
      change fderiv ℝ id t 1 = 1
      rw [fderiv_id]; rfl
  have hXg : TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := 𝓘(ℝ, ℝ)) X_unit g = (2 : ℝ) • f := by
    ext t
    have hmul := Derivation.leibniz (TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := 𝓘(ℝ, ℝ)) X_unit)
      f f
    change (TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := 𝓘(ℝ, ℝ)) X_unit (f * f)) t = _
    rw [hmul, hXf]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    change f t * 1 + f t * 1 = 2 * f t
    ring
  have hfg1 : smoothFunctionBracket X_unit f g 1 = 1 := by
    rw [smoothFunctionBracket_apply]
    change f 1 * (TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := 𝓘(ℝ, ℝ)) X_unit g) 1 -
      g 1 * (TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := 𝓘(ℝ, ℝ)) X_unit f) 1 = 1
    rw [hXg, hXf, ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, hf_eval 1, hg_eval 1]
    norm_num
  have hfg_ne : smoothFunctionBracket X_unit f g ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg DFunLike.coe h0) 1
    rw [hfg1] at h1
    norm_num at h1
  let dx := mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f)
  have hLdx : SmoothForm.lieDeriv X_unit dx = 0 := by
    change SmoothForm.lieDeriv X_unit (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f)) = 0
    rw [← SmoothForm.mextDerivₗ_lieDeriv, smoothForm_lieDeriv_ofFunction, hXf,
      ← SmoothForm.extDerivDerivation_apply, SmoothForm.extDerivDerivation.map_one_eq_zero]
  have hLdx_val :
      (smoothFormLieBracket X_unit (SmoothForm.ofFunction g) dx).1 (1 : ℝ)
        ![((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ))] = -2 := by
    let v : TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ) := (1 : ℝ)
    change (smoothFormLieBracket X_unit (SmoothForm.ofFunction g) dx).1 (1 : ℝ) ![v] = -2
    rw [smoothFormLieBracket_apply, hLdx, map_zero, zero_sub, SmoothForm.neg_toRoughForm,
      Pi.neg_apply, ContinuousAlternatingMap.neg_apply, smoothForm_lieDeriv_ofFunction, hXg]
    have hcomm := SmoothForm.wedge_comm
      (SmoothForm.ofFunction ((2 : ℝ) • f)) dx (1 : ℝ) ![v]
    simp only [zero_mul, pow_zero, one_smul] at hcomm
    rw [hcomm, SmoothForm.wedge_apply_zero_right,
      congrFun (SmoothForm.ofFunction_apply_zero _) 1]
    have hvec :
        ((![v] : Fin (0 + (0 + 1)) → TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ)) ∘
          Fin.cast (Nat.add_comm (0 + 1) 0)) = ![v] := by
      ext i; fin_cases i; rfl
    have hdx1 :
        dx.1 (1 : ℝ) ((![v] : Fin (0 + (0 + 1)) → TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ)) ∘
          Fin.cast (Nat.add_comm (0 + 1) 0)) = 1 := by
      rw [congrArg (dx.1 (1 : ℝ)) hvec, mextDerivₗ_zero_apply]
      exact (mvfderiv_eq_fderiv_apply (fun y ↦ (SmoothForm.ofFunction f).1 y 0) 1 v).trans <| by
        rw [SmoothForm.ofFunction_apply_zero]
        change fderiv ℝ id 1 1 = 1
        rw [fderiv_id]; rfl
    rw [hdx1]
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, hf_eval 1]
    norm_num
  have hmix_ne :
      derivationSuperbracket (totalLieDeriv X_unit)
          (TotalSmoothForm.ofForm (SmoothForm.ofFunction g))
          (TotalSmoothForm.ofForm dx) ≠ 0 := by
    intro h0
    rw [← ofForm_smoothFormLieBracket, ← TotalSmoothForm.ofForm_zero (0 + 1),
      TotalSmoothForm.ofForm_inj] at h0
    have h1 : (smoothFormLieBracket X_unit (SmoothForm.ofFunction g) dx).1 (1 : ℝ)
        ![((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (1 : ℝ))] = 0 := by
      rw [h0]; rfl
    rw [hLdx_val] at h1
    norm_num at h1
  exact ⟨X_unit, f, g, hX_eval, hf_eval, hg_eval, hfg1, hfg_ne, hLdx_val, hmix_ne⟩

end NonVacuityWitness

end Papers.arxiv_2311_02604
