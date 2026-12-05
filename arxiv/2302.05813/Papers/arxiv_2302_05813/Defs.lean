module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Akshar S. Nair, Gregory
   K. Sankaran, Ali K. Uncu, "Lazard-style CAD and Equational Constraints", arXiv:2302.05813,
   https://arxiv.org/abs/2302.05813, DOI: https://doi.org/10.1145/3597066.3597090. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.RealArithmetic.Basic
public import TauCeti.Geometry.RealAlgebraic.Projection.Lazard.Basic
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Core Definitions for Lazard-Style CAD and Equational Constraints

This module defines the fundamental mathematical objects of James H. Davenport, Akshar S. Nair,
Gregory K. Sankaran, and Ali K. Uncu, *"Lazard-style CAD and Equational Constraints"*
(`arXiv:2302.05813`, ISSAC 2023), building directly on the canonical carriers of `Mathlib`,
`TauCeti.Geometry.RealAlgebraic`, and `CslibFrontier.Logics.RealArithmetic`.

## Main definitions

* `toPolyLast`, `ofPolyLast`, `toMvPolyPoly`: canonical equivalences separating the last (main)
  variable `x_n` from the base variables `x_0, ..., x_{n-1}`.
* `IsCurtain`, `HasCurtainAt`, `HasExplicitCurtain`, `HasImplicitCurtain`, `HasMixedCurtain`:
  curtains and their algebraic classification (Section 2.2, Definitions 1–3).
* `HasPointCurtainAt`, `HasNonPointCurtainAt`: topological classification of point vs. non-point
  curtains (Section 4.1, Definition `def:pointcurtain`).
* `IsMCurtain`, `HasMCurtainAt`: higher-dimensional `m`-curtains (Section 5.1, Definitions
  `def:curtain` and `def:hascurtain`).
* `mcCallumProj`, `brownProj`, `lazardProj`: McCallum, Brown, and Lazard projection operators
  (Sections 2.3, 2.4, 2.6, Definitions `def:McC`, `def:PB`, `eq:PL`).
* `lexLeastVal`, `IsLexLeastInvariant`, `lexLeastSemiVal`, `lazardResidue`, `IsLazardDelineable`:
  lex-least valuation, semi-valuation, Lazard residue, and Lazard delineability (Sections 2.5–2.6,
  Definitions `def:lexleast`, `def:residue`, and `LazardDelineation`).
* `NullificationTest`, `brownMcCallumProjPoly`, `brownMcCallumProjPoints`: Brown–McCallum
  nullification test hypothesis (`Hyp-BMcC`) and modified projection `P_{BM}` (Section 2.7,
  Equations `eq:ProjBM`–`eq:ProjBM2`).
* `IsEquationalConstraint`, `IsExplicitEC`, `IsImplicitEC`, `IsSyntacticallyExplicitEC`:
  equational constraints for quantifier-free real arithmetic formulas (Section 3).
* `modifiedBMProjPoly`, `modifiedBMProjPoints`, `multiECBMProjPoly`, `multiECBMProjPoints`:
  single-EC (`P_{BM}^E`, Definition `def:modifiedBM`) and multiple-EC (`P̂_{BM}^E`,
  Definition `def:MultipleEC_PL`) Brown–McCallum projection operators.
* `combinedMaxDegree`, `HasMDProperty`: combined maximum degree and the `(m, d)`-property for
  complexity analysis (Section 6, Definition `def:md_poly`).

## Main results

* `lexLeastVal_mul`, `min_lexLeastVal_le_add`: valuation properties (Proposition `prop:valuation`).
* `hasCurtainAt_iff_map_eval_eq_zero`, `hasCurtainAt_iff_lexLeastSemiVal_ne_zero`: algebraic and
  semi-valuation characterizations of curtains.
* `brownProj_subset_brownMcCallumProjPoly`, `brownMcCallumProjPoly_subset_lazardProj`,
  `lazardProj_subset_mcCallumProj`, `modifiedBMProjPoly_subset_multiECBMProjPoly`,
  `multiECBMProjPoly_subset_brownMcCallumProjPoly`: projection hierarchy inclusions.
* `isMCurtain_one_iff_isCurtain`, `hasMCurtainAt_one_iff_hasCurtainAt`: specialization of
  `m`-curtains to `m = 1`.
-/

public section

open MvPolynomial Polynomial Set TauCeti
open Cslib.Logic.RealArithmetic

namespace Papers.arxiv_2302_05813

/-! ### Variable Separation and Polynomial Coordinates -/

section Coordinates

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- View a polynomial in `n + 1` variables as a univariate polynomial in the last variable `Xₙ`
over `R[X₀, ..., Xₙ₋₁]`. -/
noncomputable def toPolyLast :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (renameEquiv R finSuccEquivLast).trans (optionEquivLeft R (Fin n))

/-- Reconstruct a polynomial in `n + 1` variables from a univariate polynomial in the last variable
`Xₙ` over `R[X₀, ..., Xₙ₋₁]`. -/
noncomputable def ofPolyLast :
    Polynomial (MvPolynomial (Fin n) R) ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  toPolyLast.symm

/-- View a polynomial in `n + 1` variables as a polynomial in `X₀, ..., Xₙ₋₁` with coefficients in
`R[Xₙ]`, matching `TauCeti`'s Lazard evaluation convention. -/
noncomputable def toMvPolyPoly :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin n) (Polynomial R) :=
  (renameEquiv R finSuccEquivLast).trans (optionEquivRight R (Fin n))

@[simp]
theorem ofPolyLast_toPolyLast (f : MvPolynomial (Fin (n + 1)) R) :
    ofPolyLast (toPolyLast f) = f :=
  toPolyLast.symm_apply_apply f

@[simp]
theorem toPolyLast_ofPolyLast (p : Polynomial (MvPolynomial (Fin n) R)) :
    toPolyLast (ofPolyLast p) = p :=
  toPolyLast.apply_symm_apply p

/-- Explicit formula for `ofPolyLast` matching `TauCeti.Geometry.RealAlgebraic.Stack.Lazard`. -/
theorem ofPolyLast_eq (p : Polynomial (MvPolynomial (Fin n) R)) :
    ofPolyLast p = rename finSuccEquivLast.symm ((optionEquivLeft R (Fin n)).symm p) := by
  rfl

/-- Explicit formula for `toPolyLast` matching `TauCeti.Geometry.RealAlgebraic.Stack.Lazard`. -/
theorem toPolyLast_eq (f : MvPolynomial (Fin (n + 1)) R) :
    toPolyLast f = optionEquivLeft R (Fin n) (rename finSuccEquivLast f) := by
  rfl

/-- Explicit formula for `toMvPolyPoly` matching `TauCeti.Geometry.RealAlgebraic.Stack.Lazard`. -/
theorem toMvPolyPoly_eq (f : MvPolynomial (Fin (n + 1)) R) :
    toMvPolyPoly f = optionEquivRight R (Fin n) (rename finSuccEquivLast f) := by
  rfl

/-- Evaluating `f` at `(α, y) = Fin.snoc α y` equals evaluating the specialized fiber polynomial
`(toPolyLast f).map (eval α)` at `y`. -/
theorem eval_snoc_eq_eval_map_toPolyLast (f : MvPolynomial (Fin (n + 1)) R)
    (α : Fin n → R) (y : R) :
    MvPolynomial.eval (Fin.snoc α y) f =
      ((toPolyLast f).map (MvPolynomial.eval α)).eval y := by
  rw [toPolyLast_eq]
  exact (polynomial_eval_map_optionEquivLeft_rename_finSuccEquivLast α y f).symm

/-- Evaluating `ofPolyLast p` at `Fin.snoc α y` equals evaluating `p.map (eval α)` at `y`. -/
theorem eval_snoc_ofPolyLast (p : Polynomial (MvPolynomial (Fin n) R))
    (α : Fin n → R) (y : R) :
    MvPolynomial.eval (Fin.snoc α y) (ofPolyLast p) =
      (p.map (MvPolynomial.eval α)).eval y := by
  rw [eval_snoc_eq_eval_map_toPolyLast, toPolyLast_ofPolyLast]

/-- The real zero set (variety) `V_f ⊆ ℝⁿ` of a polynomial `f ∈ ℝ[x₁, ..., xₙ]`. -/
def realVariety {m : ℕ} (f : MvPolynomial (Fin m) ℝ) : Set (Fin m → ℝ) :=
  {x | MvPolynomial.eval x f = 0}

@[simp]
theorem mem_realVariety {m : ℕ} {f : MvPolynomial (Fin m) ℝ} {x : Fin m → ℝ} :
    x ∈ realVariety f ↔ MvPolynomial.eval x f = 0 :=
  Iff.rfl

/-- Embed a base polynomial `g ∈ R[x₁, ..., xₙ]` into `R[x₁, ..., xₙ₊₁]` via `Fin.castSucc`. -/
noncomputable def embedBase :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  rename (Fin.castSucc : Fin n → Fin (n + 1))

@[simp]
theorem eval_snoc_embedBase (g : MvPolynomial (Fin n) R) (α : Fin n → R) (y : R) :
    MvPolynomial.eval (Fin.snoc α y) (embedBase g) = MvPolynomial.eval α g := by
  simp [embedBase, eval_rename, Function.comp_def]

end Coordinates

/-! ### Curtains (Section 2.2, Section 4.1, and Section 5.1) -/

section Curtains

variable {n : ℕ}

/-- **Definition 1** (Section 2.2, `main.tex:244-248`): a subset `C ⊆ ℝⁿ⁺¹` is a *curtain* if
whenever `(α, xₙ) ∈ C`, then `(α, y) ∈ C` for all `y ∈ ℝ`. -/
def IsCurtain (C : Set (Fin (n + 1) → ℝ)) : Prop :=
  ∀ (α : Fin n → ℝ) (xₙ : ℝ), Fin.snoc α xₙ ∈ C → ∀ y : ℝ, Fin.snoc α y ∈ C

/-- **Definition 2** (Section 2.2, `main.tex:252-257`): a polynomial `f ∈ ℝ[x₁, ..., xₙ₊₁]` has a
*curtain* at a foot `S ⊆ ℝⁿ` if `f(α, y) = 0` for all `α ∈ S` and all `y ∈ ℝ`. -/
def HasCurtainAt (f : MvPolynomial (Fin (n + 1)) ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∀ α ∈ S, ∀ y : ℝ, MvPolynomial.eval (Fin.snoc α y) f = 0

/-- Characterization of `HasCurtainAt`. -/
theorem hasCurtainAt_iff {f : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)} :
    HasCurtainAt f S ↔ ∀ α ∈ S, ∀ y : ℝ, MvPolynomial.eval (Fin.snoc α y) f = 0 :=
  Iff.rfl

/-- If `f` has a curtain on `S` and `T ⊆ S`, then `f` has a curtain on `T`. -/
theorem HasCurtainAt.mono {f : MvPolynomial (Fin (n + 1)) ℝ} {S T : Set (Fin n → ℝ)}
    (h : HasCurtainAt f S) (hTS : T ⊆ S) : HasCurtainAt f T :=
  fun α hα y ↦ h α (hTS hα) y

/-- Characterization of `HasCurtainAt` via the zero polynomial. -/
theorem hasCurtainAt_zero (S : Set (Fin n → ℝ)) :
    HasCurtainAt (0 : MvPolynomial (Fin (n + 1)) ℝ) S :=
  fun _ _ _ ↦ map_zero _

/-- `f` has a curtain at a single point `α ∈ ℝⁿ` iff `f(α, y) = 0` for all `y ∈ ℝ`. -/
theorem hasCurtainAt_singleton_iff (f : MvPolynomial (Fin (n + 1)) ℝ) (α : Fin n → ℝ) :
    HasCurtainAt f {α} ↔ ∀ y : ℝ, MvPolynomial.eval (Fin.snoc α y) f = 0 := by
  simp [HasCurtainAt]

/-- A real polynomial `f` has a curtain at `S` iff its specialized fiber polynomial in the last
variable vanishes identically at every `α ∈ S`. -/
theorem hasCurtainAt_iff_map_eval_eq_zero (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) :
    HasCurtainAt f S ↔ ∀ α ∈ S, (toPolyLast f).map (MvPolynomial.eval α) = 0 := by
  refine ⟨fun h α hα ↦ ?_, fun h α hα y ↦ ?_⟩
  · by_contra hne
    have hinf : ({y : ℝ | ((toPolyLast f).map (MvPolynomial.eval α)).eval y = 0}).Infinite := by
      have huniv : {y : ℝ | ((toPolyLast f).map (MvPolynomial.eval α)).eval y = 0} = univ := by
        ext y
        simp only [mem_ofPred_eq, mem_univ, iff_true, ← eval_snoc_eq_eval_map_toPolyLast]
        exact h α hα y
      rw [huniv]
      exact Set.infinite_univ
    have hfin : ({y : ℝ | ((toPolyLast f).map (MvPolynomial.eval α)).eval y = 0}).Finite := by
      refine (((toPolyLast f).map (MvPolynomial.eval α)).roots.toFinset.finite_toSet).subset ?_
      intro y hy
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hy
    exact hinf hfin
  · rw [eval_snoc_eq_eval_map_toPolyLast, h α hα, Polynomial.eval_zero]

/-- If `f` has a curtain at `S`, then `S × ℝ` (embedded via `Fin.snoc`) is contained in `V_f` and
is a curtain. -/
theorem isCurtain_cylinder_of_hasCurtainAt (S : Set (Fin n → ℝ)) :
    IsCurtain {z : Fin (n + 1) → ℝ | Fin.init z ∈ S} := by
  intro α xₙ hα y
  simpa using hα

/-- **Definition 3** (Section 2.2, `def:implicit_explicit`, `main.tex:262-267`): `f` contains an
*explicit curtain* with foot `V_g` if `f` factors as `embedBase g * h` for a nonzero base
polynomial `g ∈ ℝ[x₁, ..., xₙ]` whose zero set `V_g` is nonempty. -/
def HasExplicitCurtain (f : MvPolynomial (Fin (n + 1)) ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (g : MvPolynomial (Fin n) ℝ) (h : MvPolynomial (Fin (n + 1)) ℝ),
    g ≠ 0 ∧ (∃ α, MvPolynomial.eval α g = 0) ∧ f = embedBase g * h ∧ S = realVariety g

/-- **Definition 3** (implicit curtain): a curtain `S` of `f` is *implicit* if it contains no
explicit curtain of `f`. -/
def HasImplicitCurtain (f : MvPolynomial (Fin (n + 1)) ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  HasCurtainAt f S ∧ ∀ T ⊆ S, ¬ HasExplicitCurtain f T

/-- **Definition 3** (mixed curtain): a curtain `S` of `f` is *mixed* if it contains an explicit
curtain of `f` (with factor `f = embedBase g * h`) and is strictly larger because `h` itself has a
curtain at a point of `S \ V_g`. -/
def HasMixedCurtain (f : MvPolynomial (Fin (n + 1)) ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  HasCurtainAt f S ∧
    ∃ (g : MvPolynomial (Fin n) ℝ) (h : MvPolynomial (Fin (n + 1)) ℝ),
      g ≠ 0 ∧ (∃ α, MvPolynomial.eval α g = 0) ∧ f = embedBase g * h ∧
        realVariety g ⊆ S ∧ ∃ β ∈ S, β ∉ realVariety g ∧ HasCurtainAt h {β}

/-- Every explicit curtain of `f` is a curtain of `f`. -/
theorem HasExplicitCurtain.hasCurtainAt {f : MvPolynomial (Fin (n + 1)) ℝ}
    {S : Set (Fin n → ℝ)} (h : HasExplicitCurtain f S) : HasCurtainAt f S := by
  obtain ⟨g, q, -, -, rfl, rfl⟩ := h
  intro α hα y
  rw [map_mul, eval_snoc_embedBase, mem_realVariety.mp hα, zero_mul]

/-- **Definition 14** (Section 4.1, `def:pointcurtain`, `main.tex:677-679`): `f` has a *point
curtain* at `α ∈ ℝⁿ` if `f(α, y) = 0` for all `y ∈ ℝ` and there exists an open neighborhood
`U ⊆ ℝⁿ` of `α` such that no `β ∈ U \ {α}` satisfies `f(β, y) = 0` for all `y ∈ ℝ`.

Note: `main.tex:678` contains the typographical slip `U ⊂ ℝ` for `U ⊂ ℝ^{n-1}`. -/
def HasPointCurtainAt (f : MvPolynomial (Fin (n + 1)) ℝ) (α : Fin n → ℝ) : Prop :=
  HasCurtainAt f {α} ∧
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ α ∈ U ∧
      ∀ β ∈ U, β ≠ α → ¬ HasCurtainAt f {β}

/-- Characterization of `HasPointCurtainAt`. -/
theorem hasPointCurtainAt_iff {f : MvPolynomial (Fin (n + 1)) ℝ} {α : Fin n → ℝ} :
    HasPointCurtainAt f α ↔
      HasCurtainAt f {α} ∧
        ∃ U : Set (Fin n → ℝ), IsOpen U ∧ α ∈ U ∧
          ∀ β ∈ U, β ≠ α → ¬ HasCurtainAt f {β} :=
  Iff.rfl

/-- `f` has a *non-point curtain* at `α ∈ ℝⁿ` if `f` has a curtain at `α` that is not isolated (i.e.
not a point curtain). -/
def HasNonPointCurtainAt (f : MvPolynomial (Fin (n + 1)) ℝ) (α : Fin n → ℝ) : Prop :=
  HasCurtainAt f {α} ∧ ¬ HasPointCurtainAt f α

/-- Characterization of `HasNonPointCurtainAt`. -/
theorem hasNonPointCurtainAt_iff {f : MvPolynomial (Fin (n + 1)) ℝ} {α : Fin n → ℝ} :
    HasNonPointCurtainAt f α ↔ HasCurtainAt f {α} ∧ ¬ HasPointCurtainAt f α :=
  Iff.rfl

/-- **Definition 15** (Section 5.1, `def:curtain`, `main.tex:800-804`): a subset `C ⊆ ℝ^{k + m}`
is an *`m`-curtain* if membership in `C` is invariant under replacing the last `m` coordinates by
any `y ∈ ℝᵐ`. -/
def IsMCurtain {k m : ℕ} (C : Set (Fin (k + m) → ℝ)) : Prop :=
  ∀ (x : Fin k → ℝ) (z : Fin m → ℝ),
    Fin.append x z ∈ C → ∀ (y : Fin m → ℝ), Fin.append x y ∈ C

/-- **Definition 16** (Section 5.1, `def:hascurtain`, `main.tex:808-812`): a polynomial
`f ∈ ℝ[x₁, ..., x_{k + m}]` has an *`m`-curtain* at a foot `S ⊆ ℝᵏ` if `f(α, y) = 0` for all
`α ∈ S` and all `y ∈ ℝᵐ`. -/
def HasMCurtainAt {k m : ℕ} (f : MvPolynomial (Fin (k + m)) ℝ) (S : Set (Fin k → ℝ)) : Prop :=
  ∀ α ∈ S, ∀ y : Fin m → ℝ, MvPolynomial.eval (Fin.append α y) f = 0

private theorem fin_append_singleton_eq_snoc (α : Fin n → ℝ) (y : ℝ) :
    Fin.append α ![y] = Fin.snoc α y := by
  ext i
  cases i using Fin.lastCases with
  | last =>
    have hlast : (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) := by
      ext; simp
    rw [hlast, Fin.append_right]
    simp [← hlast]
  | cast j =>
    have hcast : j.castSucc = Fin.castAdd 1 j := by
      ext; simp
    rw [hcast, Fin.append_left]
    simp [← hcast]

/-- For `m = 1`, `IsMCurtain` agrees with `IsCurtain`. -/
theorem isMCurtain_one_iff_isCurtain (C : Set (Fin (n + 1) → ℝ)) :
    IsMCurtain (k := n) (m := 1) C ↔ IsCurtain C := by
  constructor
  · intro h α xₙ hx y
    rw [← fin_append_singleton_eq_snoc] at hx ⊢
    exact h α ![xₙ] hx ![y]
  · intro h α z hz y
    have hz' : z = ![z 0] := by ext i; fin_cases i; rfl
    have hy' : y = ![y 0] := by ext i; fin_cases i; rfl
    rw [hz', fin_append_singleton_eq_snoc] at hz
    rw [hy', fin_append_singleton_eq_snoc]
    exact h α (z 0) hz (y 0)

/-- For `m = 1`, `HasMCurtainAt` agrees with `HasCurtainAt`. -/
theorem hasMCurtainAt_one_iff_hasCurtainAt (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) :
    HasMCurtainAt (k := n) (m := 1) f S ↔ HasCurtainAt f S := by
  constructor
  · intro h α hα y
    rw [← fin_append_singleton_eq_snoc]
    exact h α hα ![y]
  · intro h α hα y
    have hy' : y = ![y 0] := by ext i; fin_cases i; rfl
    rw [hy', fin_append_singleton_eq_snoc]
    exact h α hα (y 0)

end Curtains

/-! ### Lex-Least Valuation, Semi-Valuation, Lazard Residue, and Delineability (Sections 2.5–2.6) -/

section LazardValuation

/-- **Definition 7** (Section 2.5, `def:lexleast`, `main.tex:342-352`): the lex-least valuation
`ν_α(f)` of a polynomial `f ∈ R[x₁, ..., xₙ]` at `α ∈ Rⁿ`, directly reusing
`MvPolynomial.lazardValuation`. -/
noncomputable abbrev lexLeastVal {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ] [CommSemiring R]
    (f : MvPolynomial σ R) (α : σ → R) : WithTop (Lex (σ →₀ ℕ)) :=
  f.lazardValuation α

/-- Lex-least invariance of a polynomial `f` on a set `S ⊆ Rⁿ`. -/
def IsLexLeastInvariant {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ] [CommSemiring R]
    (f : MvPolynomial σ R) (S : Set (σ → R)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, lexLeastVal f x = lexLeastVal f y

/-- Characterization of `IsLexLeastInvariant`. -/
theorem isLexLeastInvariant_iff {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ] [CommSemiring R]
    {f : MvPolynomial σ R} {S : Set (σ → R)} :
    IsLexLeastInvariant f S ↔ ∀ x ∈ S, ∀ y ∈ S, lexLeastVal f x = lexLeastVal f y :=
  Iff.rfl

/-- **Proposition 1, Part 1** (Section 2.5, `prop:valuation`, `main.tex:376-382`):
multiplicativity `ν_α(f g) = ν_α(f) + ν_α(g)` over a domain. -/
theorem lexLeastVal_mul {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ] [CommSemiring R]
    [NoZeroDivisors R] (f g : MvPolynomial σ R) (α : σ → R) :
    lexLeastVal (f * g) α = lexLeastVal f α + lexLeastVal g α :=
  MvPolynomial.lazardValuation_mul f g α

/-- **Proposition 1, Part 2** (Section 2.5, `prop:valuation`, `main.tex:376-382`):
ultrametric inequality `ν_α(f + g) ≥_{lex} min(ν_α(f), ν_α(g))`. -/
theorem min_lexLeastVal_le_add {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ] [CommSemiring R]
    (f g : MvPolynomial σ R) (α : σ → R) :
    min (lexLeastVal f α) (lexLeastVal g α) ≤ lexLeastVal (f + g) α :=
  MvPolynomial.min_lazardValuation_le_lazardValuation_add f g α

/-- Remark (`main.tex:354`): `ν_α(f) = 0 ↔ f(α) ≠ 0`. -/
theorem lexLeastVal_eq_zero_iff {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ] [CommSemiring R]
    (f : MvPolynomial σ R) (α : σ → R) :
    lexLeastVal f α = 0 ↔ MvPolynomial.eval α f ≠ 0 :=
  MvPolynomial.lazardValuation_eq_zero_iff

/-- **Definition 8, Part 1** (Section 2.5, `def:residue`, `main.tex:385-388`): the lex-least
semi-valuation `ν'_β(f) ∈ ℕⁿ` of `f ∈ R[x₁, ..., xₙ₊₁]` above `β ∈ Rⁿ`. -/
noncomputable def lexLeastSemiVal {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (β : Fin n → R) : Fin n →₀ ℕ :=
  (toMvPolyPoly f).lazardExponent (Polynomial.C ∘ β)

/-- Explicit formula for `lexLeastSemiVal`. -/
theorem lexLeastSemiVal_eq {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (β : Fin n → R) :
    lexLeastSemiVal f β = (toMvPolyPoly f).lazardExponent (Polynomial.C ∘ β) := by
  rfl

/-- **Definition 8, Part 2** (Section 2.5, `def:residue`, `main.tex:385-388`): the Lazard residue
`f_β ∈ R[xₙ₊₁]` of `f ∈ R[x₁, ..., xₙ₊₁]` above `β ∈ Rⁿ`. -/
noncomputable def lazardResidue {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (β : Fin n → R) : Polynomial R :=
  (toMvPolyPoly f).lazardEval (Polynomial.C ∘ β)

/-- Explicit formula for `lazardResidue`. -/
theorem lazardResidue_eq {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (β : Fin n → R) :
    lazardResidue f β = (toMvPolyPoly f).lazardEval (Polynomial.C ∘ β) := by
  rfl

/-- `main.tex:434`: for nonzero `f`, `ν_{(β, bₙ)}(f) = (ν'_β(f), mult_{bₙ}(f_β))`. -/
theorem lexLeastVal_snoc {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f ≠ 0) (β : Fin n → R) (bₙ : R) :
    lexLeastVal f (Fin.snoc β bₙ) =
      toLex (Finsupp.snoc (lexLeastSemiVal f β) ((lazardResidue f β).rootMultiplicity bₙ)) :=
  MvPolynomial.lazardValuation_snoc hf β bₙ

/-- The Lazard residue of a nonzero polynomial is nonzero. -/
theorem lazardResidue_ne_zero {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f ≠ 0) (β : Fin n → R) :
    lazardResidue f β ≠ 0 :=
  (MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_zero_iff β).not.mpr hf

/-- Where `f` does not nullify over `β`, its Lazard residue equals its ordinary fiber
`(toPolyLast f).map (eval β)`. -/
theorem lazardResidue_eq_map_of_not_curtain {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    {β : Fin n → ℝ} (h : ¬ HasCurtainAt f {β}) :
    lazardResidue f β = (toPolyLast f).map (MvPolynomial.eval β) := by
  have hne : (toPolyLast f).map (MvPolynomial.eval β) ≠ 0 := by
    intro hz
    apply h
    rw [hasCurtainAt_iff_map_eval_eq_zero]
    intro α hα
    rw [mem_singleton_iff.mp hα]
    exact hz
  exact MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map hne

/-- A nonzero polynomial `f` has a curtain at `β` iff its lex-least semi-valuation `ν'_β(f)` is
nonzero. -/
theorem hasCurtainAt_singleton_iff_lexLeastSemiVal_ne_zero {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} (hf : f ≠ 0) (β : Fin n → ℝ) :
    HasCurtainAt f {β} ↔ lexLeastSemiVal f β ≠ 0 := by
  have hg : toMvPolyPoly f ≠ 0 := by
    rw [toMvPolyPoly_eq]
    exact (map_ne_zero_iff _ (optionEquivRight ℝ (Fin n)).injective).mpr
      ((map_ne_zero_iff _ (rename_injective _ finSuccEquivLast.injective)).mpr hf)
  rw [hasCurtainAt_iff_map_eval_eq_zero, lexLeastSemiVal, ne_eq,
    MvPolynomial.lazardExponent_eq_zero_iff hg, not_not, toMvPolyPoly_eq,
    eval_optionEquivRight, toPolyLast_eq]
  simp

/-- Lazard residue is multiplicative over an integral domain. -/
theorem lazardResidue_mul {R : Type*} [CommRing R] [NoZeroDivisors R] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) R) (β : Fin n → R) :
    lazardResidue (f * g) β = lazardResidue f β * lazardResidue g β := by
  simp only [lazardResidue, map_mul, MvPolynomial.lazardEval_mul]

/-- **Definition 10** (Section 2.6, `main.tex:476-486`): a polynomial `f ∈ ℝ[x₁, ..., xₙ₊₁]` is
*Lazard delineable* on `S ⊆ ℝⁿ` iff the singleton family `fun _ : Unit ↦ f` admits a
`TauCeti.LazardDelineation` over `S`. -/
def IsLazardDelineable {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  Nonempty (LazardDelineation (fun _ : Unit ↦ f) S)

/-- Characterization of `IsLazardDelineable`. -/
theorem isLazardDelineable_iff {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)} :
    IsLazardDelineable f S ↔ Nonempty (LazardDelineation (fun _ : Unit ↦ f) S) :=
  Iff.rfl

/-- If `f` is Lazard delineable on `S`, then either `f` has a curtain on all of `S`, or `f` has a
curtain at no point of `S`. -/
theorem IsLazardDelineable.curtain_or_no_curtain {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (hf : f ≠ 0) (hD : IsLazardDelineable f S) :
    HasCurtainAt f S ∨ ∀ α ∈ S, ¬ HasCurtainAt f {α} := by
  obtain ⟨D⟩ := hD
  by_cases he : D.exponent () = 0
  · refine Or.inr fun α hα hc ↦ ?_
    have hne := (hasCurtainAt_singleton_iff_lexLeastSemiVal_ne_zero hf α).mp hc
    have hval := D.lazardExponent_eq () ⟨α, hα⟩
    exact hne (hval.trans he)
  · refine Or.inl fun α hα ↦ ?_
    have hval : lexLeastSemiVal f α ≠ 0 := by
      simpa only [lexLeastSemiVal, toMvPolyPoly_eq, D.lazardExponent_eq () ⟨α, hα⟩] using he
    exact (hasCurtainAt_singleton_iff_lexLeastSemiVal_ne_zero hf α).mpr hval α (mem_singleton α)

end LazardValuation

/-! ### Projection Operators and Brown–McCallum Hypothesis (Sections 2.3, 2.4, 2.6, 2.7, 3, 5.2) -/

section Projections

variable {R : Type*} [CommRing R] [NormalizedGCDMonoid R]

/-- **Definition 4** (Section 2.3, `def:McC`, `eq:PM`, `main.tex:307-312`): McCallum's projection
operator `P_M(A)`, directly reusing `Finset.mcCallumProjection`. -/
noncomputable abbrev mcCallumProj (F B : Finset R[X]) : Finset R :=
  F.mcCallumProjection B

/-- **Definition 5** (Section 2.4, `def:PB`, `eq:PB`, `main.tex:320-326`): Brown's projection
operator `P_B(A) = cont(A) ∪ lc(B) ∪ disc(B) ∪ res(B)`. -/
noncomputable def brownProj (F B : Finset R[X]) : Finset R := by
  classical
  exact F.image content ∪ B.image leadingCoeff ∪ B.image discr ∪
    B.offDiag.image fun bb ↦ resultant bb.1 bb.2

/-- Membership characterization for Brown's projection `P_B`. -/
theorem mem_brownProj {F B : Finset R[X]} {a : R} :
    a ∈ brownProj F B ↔
      (∃ f ∈ F, f.content = a) ∨ (∃ b ∈ B, b.leadingCoeff = a) ∨
      (∃ b ∈ B, b.discr = a) ∨ ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ resultant b b' = a := by
  classical
  simp only [brownProj, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag, Prod.exists,
    or_assoc]
  grind

/-- **Definition 9** (Section 2.6, `eq:PL`, `main.tex:461-472`): Lazard's projection operator
`P_L(A)`, directly reusing `Finset.lazardProjection`. -/
noncomputable abbrev lazardProj (F B : Finset R[X]) : Finset R :=
  F.lazardProjection B

/-- `P_B(A) ⊆ P_L(A)` (`main.tex:510`). -/
theorem brownProj_subset_lazardProj (F B : Finset R[X]) :
    brownProj F B ⊆ lazardProj F B := by
  intro a ha
  rcases mem_brownProj.mp ha with ⟨f, hf, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ |
    ⟨b, hb, b', hb', hne, rfl⟩
  · exact Finset.content_mem_lazardProjection hf
  · exact Finset.leadingCoeff_mem_lazardProjection hb
  · exact Finset.discr_mem_lazardProjection hb
  · exact Finset.resultant_mem_lazardProjection hb hb' hne

/-- `P_L(A) ⊆ P_M(A)` (`main.tex:472`). -/
theorem lazardProj_subset_mcCallumProj (F B : Finset R[X]) :
    lazardProj F B ⊆ mcCallumProj F B :=
  Finset.lazardProjection_subset_mcCallumProjection

/-- `P_B(A) ⊆ P_M(A)` (`main.tex:327`). -/
theorem brownProj_subset_mcCallumProj (F B : Finset R[X]) :
    brownProj F B ⊆ mcCallumProj F B :=
  (brownProj_subset_lazardProj F B).trans (lazardProj_subset_mcCallumProj F B)

end Projections

section BrownMcCallum

variable {n : ℕ}

/-- **Hypothesis 1** (Brown–McCallum, `Hyp-BMcC`, `main.tex:522-524`): a sound nullification test
`T` which, given `f ∈ ℝ[x₁, ..., xₙ][xₙ₊₁]`, returns either a finite set `some N` of points in
`ℝⁿ` containing all points where `f(α, xₙ₊₁)` vanishes identically, or `none` (`⊥`). -/
@[ext]
structure NullificationTest (n : ℕ) where
  /-- The test outcome on a polynomial: `some N` for a finite superset of nullification points,
  or `none` (`⊥`). -/
  evalTest : Polynomial (MvPolynomial (Fin n) ℝ) → Option (Finset (Fin n → ℝ))
  /-- Soundness: whenever `evalTest f = some N`, every nullification point of `f` lies in `N`. -/
  mem_of_map_eq_zero :
    ∀ (f : Polynomial (MvPolynomial (Fin n) ℝ)) (N : Finset (Fin n → ℝ)),
      evalTest f = some N → ∀ α : Fin n → ℝ, f.map (MvPolynomial.eval α) = 0 → α ∈ N

/-- The conservative nullification test returning `⊥` (`none`) on every polynomial (recovers
Lazard projection `P_L`). -/
def NullificationTest.alwaysNone (n : ℕ) : NullificationTest n where
  evalTest := fun _ ↦ none
  mem_of_map_eq_zero := fun _ _ h ↦ nomatch h

/-- The exact mathematical nullification test: returns the exact finite set of nullification points
whenever that locus is finite, and `none` (`⊥`) otherwise. -/
noncomputable def NullificationTest.exact (n : ℕ) : NullificationTest n := by
  classical
  exact
    { evalTest := fun f ↦
        if h : ({α : Fin n → ℝ | f.map (MvPolynomial.eval α) = 0}).Finite then
          some h.toFinset
        else
          none
      mem_of_map_eq_zero := fun f N hN α hα ↦ by
        split_ifs at hN with hfin
        · cases hN
          exact hfin.mem_toFinset.mpr hα }

/-- On any polynomial whose nullification locus is finite, `NullificationTest.exact` returns that
exact finite set. -/
theorem NullificationTest.exact_eq_some_of_finite
    {f : Polynomial (MvPolynomial (Fin n) ℝ)}
    (hfin : ({α : Fin n → ℝ | f.map (MvPolynomial.eval α) = 0}).Finite) :
    (NullificationTest.exact n).evalTest f = some hfin.toFinset := by
  classical
  simp [NullificationTest.exact, hfin]

/-- On any polynomial whose nullification locus is infinite, `NullificationTest.exact` returns
`none` (`⊥`). -/
theorem NullificationTest.exact_eq_none_of_infinite
    {f : Polynomial (MvPolynomial (Fin n) ℝ)}
    (hinf : ({α : Fin n → ℝ | f.map (MvPolynomial.eval α) = 0}).Infinite) :
    (NullificationTest.exact n).evalTest f = none := by
  classical
  simp [NullificationTest.exact, hinf.not_finite]

/-- Canonical `NormalizedGCDMonoid` structure on the unique factorization domain
`MvPolynomial (Fin n) ℝ`, obtained from `UniqueFactorizationMonoid.toNormalizedGCDMonoid` via
`UniqueFactorizationMonoid.strongNormalizationMonoid`. Declared as a plain `def` (not a global
instance) to preserve global typeclass hygiene. -/
@[instance_reducible]
noncomputable def mvNormalizedGCDMonoid (n : ℕ) : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) :=
  @UniqueFactorizationMonoid.toNormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) _ _
    UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid

/-- Content of a polynomial `p ∈ (ℝ[x₁, ..., xₙ])[xₙ₊₁]` with respect to the canonical UFD
`NormalizedGCDMonoid` structure `mvNormalizedGCDMonoid n` on `ℝ[x₁, ..., xₙ]`. -/
noncomputable def mvContent {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    MvPolynomial (Fin n) ℝ :=
  @Polynomial.content _ _ (mvNormalizedGCDMonoid n) p

/-- `mvContent p` equals `@Polynomial.content _ _ (mvNormalizedGCDMonoid n) p`. -/
theorem mvContent_eq {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    mvContent p = @Polynomial.content _ _ (mvNormalizedGCDMonoid n) p := by
  rfl

/-- `mvContent p` divides every coefficient of `p`. -/
theorem mvContent_dvd_coeff {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) (k : ℕ) :
    mvContent p ∣ p.coeff k := by
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvNormalizedGCDMonoid n
  exact p.content_dvd_coeff k

/-- Independence of `mvContent` from the choice of `NormalizedGCDMonoid` structure on
`ℝ[x₁, ..., xₙ]`: for any `NormalizedGCDMonoid` structure `inst`, `mvContent p` is associated to
`@Polynomial.content _ _ inst p` (differing only by a nonzero real scalar). -/
theorem associated_mvContent_content {n : ℕ} (inst : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ))
    (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    Associated (mvContent p) (@Polynomial.content _ _ inst p) := by
  have h1 : mvContent p ∣ @Polynomial.content _ _ inst p := by
    let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := inst
    exact (Polynomial.dvd_content_iff_C_dvd).mpr (by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      exact mvContent_dvd_coeff p)
  have h2 : @Polynomial.content _ _ inst p ∣ mvContent p := by
    let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvNormalizedGCDMonoid n
    exact (Polynomial.dvd_content_iff_C_dvd).mpr (by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro k
      let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := inst
      exact p.content_dvd_coeff k)
  exact associated_of_dvd_dvd h1 h2

/-- **Definition 11, polynomial part** (Section 2.7, `eq:ProjBM`, `main.tex:531-545`): the
polynomial part `P_{BM}(A, Γ)_{poly}` of the Brown–McCallum projection, carrying forward contents
of `F` and keeping trailing coefficients of basis members `b ∈ B` for which `T(b) = ⊥`. -/
noncomputable def brownMcCallumProjPoly
    (T : NullificationTest n) (F B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    Finset (MvPolynomial (Fin n) ℝ) := by
  classical
  exact F.image mvContent ∪ B.image leadingCoeff ∪
    (B.filter fun b ↦ (T.evalTest b).isNone).image trailingCoeff ∪
    B.image discr ∪ B.offDiag.image fun bb ↦ resultant bb.1 bb.2

/-- **Definition 11, points part** (Section 2.7, `eq:ProjBM2`, `main.tex:541-543`): the points part
`P_{BM}(A, Γ)_{points}` projecting `Γ` to `ℝⁿ` and adjoining all finite point sets returned by `T`
on `B`. -/
noncomputable def brownMcCallumProjPoints (T : NullificationTest n)
    (B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (Γ : Finset (Fin (n + 1) → ℝ)) :
    Finset (Fin n → ℝ) := by
  classical
  exact Γ.image Fin.init ∪ B.biUnion fun b ↦ (T.evalTest b).getD ∅

/-- Membership characterization for `P_{BM}(A, Γ)_{poly}`. -/
theorem mem_brownMcCallumProjPoly
    {T : NullificationTest n} {F B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    {a : MvPolynomial (Fin n) ℝ} :
    a ∈ brownMcCallumProjPoly T F B ↔
      (∃ f ∈ F, mvContent f = a) ∨ (∃ b ∈ B, b.leadingCoeff = a) ∨
      (∃ b ∈ B, T.evalTest b = none ∧ b.trailingCoeff = a) ∨
      (∃ b ∈ B, b.discr = a) ∨ ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ resultant b b' = a := by
  classical
  simp only [brownMcCallumProjPoly, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_offDiag, Option.isNone_iff_eq_none, Prod.exists, or_assoc]
  grind

/-- Membership characterization for `P_{BM}(A, Γ)_{points}`. -/
theorem mem_brownMcCallumProjPoints {T : NullificationTest n}
    {B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {Γ : Finset (Fin (n + 1) → ℝ)}
    {α : Fin n → ℝ} :
    α ∈ brownMcCallumProjPoints T B Γ ↔
      (∃ γ ∈ Γ, Fin.init γ = α) ∨ ∃ b ∈ B, ∃ N, T.evalTest b = some N ∧ α ∈ N := by
  classical
  simp only [brownMcCallumProjPoints, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨b, hb, hα⟩)
    · exact Or.inl h
    · cases hT : T.evalTest b with
      | none => simp [hT] at hα
      | some N => exact Or.inr ⟨b, hb, N, hT, by simpa [hT] using hα⟩
  · rintro (h | ⟨b, hb, N, hT, hα⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, hb, by simpa [hT] using hα⟩

/-- `P_B ⊆ P_{BM, poly}`. -/
theorem brownProj_subset_brownMcCallumProjPoly
    (T : NullificationTest n) (F B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    @brownProj _ _ (mvNormalizedGCDMonoid n) F B ⊆ brownMcCallumProjPoly T F B := by
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvNormalizedGCDMonoid n
  intro a ha
  rcases mem_brownProj.mp ha with ⟨f, hf, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ |
    ⟨b, hb, b', hb', hne, rfl⟩ <;> rw [mem_brownMcCallumProjPoly]
  · exact Or.inl ⟨f, hf, rfl⟩
  · exact Or.inr (Or.inl ⟨b, hb, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hb, b', hb', hne, rfl⟩)))

/-- `P_{BM, poly} ⊆ P_L`. -/
theorem brownMcCallumProjPoly_subset_lazardProj
    (T : NullificationTest n) (F B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    brownMcCallumProjPoly T F B ⊆ @lazardProj _ _ (mvNormalizedGCDMonoid n) F B := by
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvNormalizedGCDMonoid n
  intro a ha
  rcases mem_brownMcCallumProjPoly.mp ha with ⟨f, hf, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, -, rfl⟩ |
    ⟨b, hb, rfl⟩ | ⟨b, hb, b', hb', hne, rfl⟩
  · exact Finset.content_mem_lazardProjection hf
  · exact Finset.leadingCoeff_mem_lazardProjection hb
  · exact Finset.trailingCoeff_mem_lazardProjection hb
  · exact Finset.discr_mem_lazardProjection hb
  · exact Finset.resultant_mem_lazardProjection hb hb' hne

/-- **Definition 13, polynomial part** (Section 3.2, `def:modifiedBM`, `eq:PBM2`,
`main.tex:597-603`): modified Brown–McCallum projection `P_{BM}^E(A, Γ)_{poly}` for a single
equational constraint basis `E ⊆ A`. -/
noncomputable def modifiedBMProjPoly
    (T : NullificationTest n) (F_E E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    Finset (MvPolynomial (Fin n) ℝ) := by
  classical
  exact brownMcCallumProjPoly T F_E E ∪
    (E ×ˢ (A \ E)).image fun fg ↦ resultant fg.1 fg.2

/-- **Definition 13, points part** (`main.tex:601`): `P_{BM}^E(A, Γ)_{points} = P_{BM}(E, Γ)_{pts}`.
-/
noncomputable def modifiedBMProjPoints (T : NullificationTest n)
    (E : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (Γ : Finset (Fin (n + 1) → ℝ)) :
    Finset (Fin n → ℝ) :=
  brownMcCallumProjPoints T E Γ

/-- `P_{BM}^E(A, Γ)_{points}` coincides with `P_{BM}(E, Γ)_{points}`. -/
theorem modifiedBMProjPoints_eq (T : NullificationTest n)
    (E : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (Γ : Finset (Fin (n + 1) → ℝ)) :
    modifiedBMProjPoints T E Γ = brownMcCallumProjPoints T E Γ := by
  rfl

/-- Membership characterization for `P_{BM}^E(A, Γ)_{poly}`. -/
theorem mem_modifiedBMProjPoly
    {T : NullificationTest n} {F_E E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    {a : MvPolynomial (Fin n) ℝ} :
    a ∈ modifiedBMProjPoly T F_E E A ↔
      a ∈ brownMcCallumProjPoly T F_E E ∨
      ∃ f ∈ E, ∃ g ∈ A, g ∉ E ∧ resultant f g = a := by
  classical
  simp only [modifiedBMProjPoly, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_sdiff, Prod.exists]
  grind

/-- **Definition 17, polynomial part** (Section 5.2, `def:MultipleEC_PL`, `main.tex:836-844`):
modified Brown–McCallum projection `P̂_{BM}^E(A, Γ)_{poly}` for multiple equational constraints. -/
noncomputable def multiECBMProjPoly
    (T : NullificationTest n) (F E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    Finset (MvPolynomial (Fin n) ℝ) := by
  classical
  exact F.image mvContent ∪ A.image leadingCoeff ∪
    (A.filter fun b ↦ (T.evalTest b).isNone).image trailingCoeff ∪
    A.image discr ∪
    ((E ×ˢ A).filter fun fg ↦ fg.1 ≠ fg.2).image fun fg ↦ resultant fg.1 fg.2

/-- **Definition 17, points part**: points projected by `P̂_{BM}^E(A, Γ)`. -/
noncomputable def multiECBMProjPoints (T : NullificationTest n)
    (A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (Γ : Finset (Fin (n + 1) → ℝ)) :
    Finset (Fin n → ℝ) :=
  brownMcCallumProjPoints T A Γ

/-- `P̂_{BM}^E(A, Γ)_{points}` coincides with `P_{BM}(A, Γ)_{points}`. -/
theorem multiECBMProjPoints_eq (T : NullificationTest n)
    (A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (Γ : Finset (Fin (n + 1) → ℝ)) :
    multiECBMProjPoints T A Γ = brownMcCallumProjPoints T A Γ := by
  rfl

/-- Membership characterization for `P̂_{BM}^E(A, Γ)_{poly}`. -/
theorem mem_multiECBMProjPoly
    {T : NullificationTest n} {F E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    {a : MvPolynomial (Fin n) ℝ} :
    a ∈ multiECBMProjPoly T F E A ↔
      (∃ f ∈ F, mvContent f = a) ∨ (∃ b ∈ A, b.leadingCoeff = a) ∨
      (∃ b ∈ A, T.evalTest b = none ∧ b.trailingCoeff = a) ∨
      (∃ b ∈ A, b.discr = a) ∨ ∃ f ∈ E, ∃ g ∈ A, f ≠ g ∧ resultant f g = a := by
  classical
  simp only [multiECBMProjPoly, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Option.isNone_iff_eq_none, Prod.exists, or_assoc]
  grind

/-- `P_{BM}(E, Γ)_{poly} ⊆ P_{BM}^E(A, Γ)_{poly}`. -/
theorem brownMcCallumProjPoly_subset_modifiedBMProjPoly
    (T : NullificationTest n) (F_E E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    brownMcCallumProjPoly T F_E E ⊆ modifiedBMProjPoly T F_E E A :=
  fun _ ha ↦ mem_modifiedBMProjPoly.mpr (Or.inl ha)

/-- `P_{BM}^E(A, Γ)_{poly} ⊆ P̂_{BM}^E(A, Γ)_{poly}` whenever `F_E ⊆ F` and `E ⊆ A`. -/
theorem modifiedBMProjPoly_subset_multiECBMProjPoly
    (T : NullificationTest n) {F_E F E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    (hF : F_E ⊆ F) (hEA : E ⊆ A) :
    modifiedBMProjPoly T F_E E A ⊆ multiECBMProjPoly T F E A := by
  intro a ha
  rw [mem_multiECBMProjPoly]
  rcases mem_modifiedBMProjPoly.mp ha with hBM | ⟨f, hf, g, hg, hgE, rfl⟩
  · rcases mem_brownMcCallumProjPoly.mp hBM with ⟨f, hf, rfl⟩ | ⟨b, hb, rfl⟩ |
      ⟨b, hb, hT, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, b', hb', hne, rfl⟩
    · exact Or.inl ⟨f, hF hf, rfl⟩
    · exact Or.inr (Or.inl ⟨b, hEA hb, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, hEA hb, hT, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hEA hb, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hb, b', hEA hb', hne, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hf, g, hg, fun h ↦ hgE (h ▸ hf), rfl⟩)))

/-- `P̂_{BM}^E(A, Γ)_{poly} ⊆ P_{BM}(A, Γ)_{poly}` whenever `E ⊆ A`. -/
theorem multiECBMProjPoly_subset_brownMcCallumProjPoly
    (T : NullificationTest n) {F E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    (hEA : E ⊆ A) :
    multiECBMProjPoly T F E A ⊆ brownMcCallumProjPoly T F A := by
  intro a ha
  rw [mem_brownMcCallumProjPoly]
  rcases mem_multiECBMProjPoly.mp ha with ⟨f, hf, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, hT, rfl⟩ |
    ⟨b, hb, rfl⟩ | ⟨f, hf, g, hg, hne, rfl⟩
  · exact Or.inl ⟨f, hf, rfl⟩
  · exact Or.inr (Or.inl ⟨b, hb, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, hb, hT, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hEA hf, g, hg, hne, rfl⟩)))

/-- A base set `S ⊆ ℝⁿ` is *separated from* a finite point set `P ⊆ ℝⁿ` (as holds for every cell
of a Brown–McCallum base CAD) if either `S` is a singleton or `S` is disjoint from `P`. -/
def IsSeparatedFromPoints (S : Set (Fin n → ℝ)) (P : Finset (Fin n → ℝ)) : Prop :=
  S.Subsingleton ∨ ∀ α ∈ S, α ∉ P

/-- Characterization of `IsSeparatedFromPoints`. -/
theorem isSeparatedFromPoints_iff {S : Set (Fin n → ℝ)} {P : Finset (Fin n → ℝ)} :
    IsSeparatedFromPoints S P ↔ S.Subsingleton ∨ ∀ α ∈ S, α ∉ P :=
  Iff.rfl

end BrownMcCallum

/-! ### Equational Constraints (Section 3, Definition 12) -/

section EquationalConstraints

/-- Coerce an integer real-arithmetic term `t` to a real multivariate polynomial. -/
noncomputable def termToRealPoly {m : ℕ} (t : Term m) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.map (Int.castRingHom ℝ) t.toPolynomial

@[simp]
theorem eval_termToRealPoly {m : ℕ} (x : Fin m → ℝ) (t : Term m) :
    MvPolynomial.eval x (termToRealPoly t) = t.eval x := by
  rw [termToRealPoly, MvPolynomial.eval_map, Term.eval_toPolynomial]

/-- Predicate checking whether `f = 0` appears as an equality atom inside a quantifier-free real
arithmetic formula `Φ`. -/
def hasEqZeroAtom {m : ℕ} (f : MvPolynomial (Fin m) ℝ) : Formula m → Prop
  | .false => False
  | .eqZero t => termToRealPoly t = f
  | .ltZero _ => False
  | .not p => hasEqZeroAtom f p
  | .and p q => hasEqZeroAtom f p ∨ hasEqZeroAtom f q
  | .or p q => hasEqZeroAtom f p ∨ hasEqZeroAtom f q

/-- **Definition 12** (Section 3, `main.tex:553-560`): a polynomial equation `f = 0` is an
*equational constraint* (EC) of a quantifier-free formula `Φ` if `Φ` logically implies `f = 0`. -/
def IsEquationalConstraint {m : ℕ} (Φ : Formula m) (f : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ x ∈ Φ.solutionSet, MvPolynomial.eval x f = 0

/-- **Definition 12** (explicit EC): an equational constraint appearing as an atom of `Φ`. -/
def IsExplicitEC {m : ℕ} (Φ : Formula m) (f : MvPolynomial (Fin m) ℝ) : Prop :=
  IsEquationalConstraint Φ f ∧ hasEqZeroAtom f Φ

/-- **Definition 12** (implicit EC): an equational constraint not appearing as an atom of `Φ`. -/
def IsImplicitEC {m : ℕ} (Φ : Formula m) (f : MvPolynomial (Fin m) ℝ) : Prop :=
  IsEquationalConstraint Φ f ∧ ¬ hasEqZeroAtom f Φ

/-- **Definition 12** (syntactically explicit EC): `Φ` has the top-level shape `(f = 0) ∧ Φ'`. -/
def IsSyntacticallyExplicitEC {m : ℕ} (Φ : Formula m) (f : MvPolynomial (Fin m) ℝ) : Prop :=
  ∃ (t : Term m) (Φ' : Formula m), Φ = Formula.and (Formula.eqZero t) Φ' ∧ termToRealPoly t = f

/-- Every syntactically explicit equational constraint is an explicit equational constraint. -/
theorem IsSyntacticallyExplicitEC.isExplicitEC {m : ℕ} {Φ : Formula m}
    {f : MvPolynomial (Fin m) ℝ} (h : IsSyntacticallyExplicitEC Φ f) :
    IsExplicitEC Φ f := by
  obtain ⟨t, Φ', rfl, rfl⟩ := h
  refine ⟨fun x hx ↦ ?_, Or.inl rfl⟩
  rw [eval_termToRealPoly]
  exact hx.1

end EquationalConstraints

/-! ### Complexity Definitions (Section 6, Definition `def:md_poly`) -/

section ComplexityDefs

variable {R : Type*} [CommRing R]

/-- **Definition 18** (Section 6, `main.tex:932-940`): the *combined maximum degree* of a finite
set `S` of polynomials in `n` variables is `max_{j : Fin n} deg_{x_j}(∏_{f ∈ S} f)`. -/
noncomputable def combinedMaxDegree {n : ℕ} (S : Finset (MvPolynomial (Fin n) R)) : ℕ :=
  Finset.univ.sup fun j : Fin n ↦ (∏ f ∈ S, f).degreeOf j

/-- Upper bound characterization of `combinedMaxDegree`. -/
theorem combinedMaxDegree_le_iff {n : ℕ} {S : Finset (MvPolynomial (Fin n) R)} {d : ℕ} :
    combinedMaxDegree S ≤ d ↔ ∀ j : Fin n, (∏ f ∈ S, f).degreeOf j ≤ d := by
  simp [combinedMaxDegree]

/-- The combined maximum degree of the empty set is `0`. -/
@[simp]
theorem combinedMaxDegree_empty {n : ℕ} :
    combinedMaxDegree (∅ : Finset (MvPolynomial (Fin n) R)) = 0 := by
  simp [combinedMaxDegree]

/-- **Definition 19** (Section 6, `def:md_poly`, `main.tex:943-945`): a finite set `S` of
polynomials has the *`(m, d)`-property* if `S` can be partitioned into `m` pairwise disjoint
subsets each of combined maximum degree at most `d`. -/
def HasMDProperty {n : ℕ} (S : Finset (MvPolynomial (Fin n) R)) (m d : ℕ) : Prop :=
  ∃ P : Fin m → Finset (MvPolynomial (Fin n) R),
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ f, f ∈ S ↔ ∃ i, f ∈ P i) ∧
    ∀ i, combinedMaxDegree (P i) ≤ d

/-- Characterization of `HasMDProperty`. -/
theorem hasMDProperty_iff {n : ℕ} {S : Finset (MvPolynomial (Fin n) R)} {m d : ℕ} :
    HasMDProperty S m d ↔
      ∃ P : Fin m → Finset (MvPolynomial (Fin n) R),
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (∀ f, f ∈ S ↔ ∃ i, f ∈ P i) ∧
        ∀ i, combinedMaxDegree (P i) ≤ d := by
  rfl

/-- Monotonicity of the `(m, d)`-property in `m` and `d`. -/
theorem HasMDProperty.mono {n : ℕ} {S : Finset (MvPolynomial (Fin n) R)}
    {m m' d d' : ℕ} (h : HasMDProperty S m d) (hm : m ≤ m') (hd : d ≤ d') :
    HasMDProperty S m' d' := by
  obtain ⟨P, hdisj, hmem, hdeg⟩ := h
  refine ⟨fun i ↦ if hi : i.1 < m then P ⟨i.1, hi⟩ else ∅, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs with hi hj
    · exact hdisj _ _ fun heq ↦ hij (Fin.ext (congrArg (Fin.val (n := m)) heq))
    · simp
    · simp
    · simp
  · intro f
    rw [hmem f]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨⟨i.1, lt_of_lt_of_le i.2 hm⟩, ?_⟩
      simp [i.2, hi]
    · rintro ⟨i, hi⟩
      dsimp only at hi
      split_ifs at hi with hlt
      · exact ⟨⟨i.1, hlt⟩, hi⟩
      · simp at hi
  · intro i
    dsimp only
    split_ifs with hi
    · exact (hdeg ⟨i.1, hi⟩).trans hd
    · simp

end ComplexityDefs

end Papers.arxiv_2302_05813
