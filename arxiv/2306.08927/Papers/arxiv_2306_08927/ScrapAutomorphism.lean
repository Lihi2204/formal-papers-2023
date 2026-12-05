module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dima Grigoriev, Vladimir
   Shpilrain, "Digital signature schemes using non-square matrices or scrap automorphisms",
   arXiv:2306.08927 (v1), https://arxiv.org/abs/2306.08927v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Scrap Automorphism Digital Signature Scheme and Tame Inversion

This module formalizes the scrap automorphism digital signature scheme and its tame automorphism
key-generation and inversion algorithms from Section 11, Section 11.1, and Section 11.2 of Chen,
Grigoriev, and Shpilrain
(`arXiv:2306.08927v1`), proved under standard Lean axioms.

## Main Definitions and Results

- `scrapPublicPolys`, `scrapChallenge`, `scrapSign`, `scrapVerify`: the public key
  `(α(X_{i_1}), ..., α(X_{i_k}))` for `k < n`, challenge polynomial `Q(y_{i_1}, ..., y_{i_k})`,
  signature `S = α⁻¹(Q)`, and verification equation `α(S) = Q` over `MvPolynomial (Fin n) R`.
- `scrapChallenge_eq_alpha_rename`, `scrapSign_scrapChallenge_eq_rename`, `scrapVerify_scrapSign`,
  `scrapVerify_scrapSign_challenge`: algebraic correctness of signing and verification.
- `triangularSubst`, `triangularAlgHom`, `triangularAlgEquiv`, `permAlgEquiv`: elementary
  triangular (shear) automorphisms `X_k ↦ X_k + h` (`k ∉ h.vars`) and variable permutation
  automorphisms as `R`-algebra equivalences (`MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R`).
- `ElementaryStep`, `ElementaryStep.inv`, `composeSteps`, `composeSteps_symm`: composition of
  elementary automorphisms and reverse-order inversion `(ε₁ ⋯ εᵣ)⁻¹ = εᵣ⁻¹ ⋯ ε₁⁻¹`.
- `demo_scheme_valid`: non-vacuous instantiation on `MvPolynomial (Fin 4) (ZMod 6)` with `k = 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_08927

section Scheme

variable {R : Type*} [CommRing R] {n k : ℕ}

/-- The `k` public polynomials `y_r = α(X_{ι r})` published for a secret `R`-algebra
automorphism `α` of `MvPolynomial (Fin n) R` and variable-selection map `ι : Fin k → Fin n`. -/
def scrapPublicPolys (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (ι : Fin k → Fin n) : Fin k → MvPolynomial (Fin n) R :=
  fun r ↦ α (MvPolynomial.X (ι r))

theorem scrapPublicPolys_def (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (ι : Fin k → Fin n) :
    scrapPublicPolys α ι = fun r ↦ α (MvPolynomial.X (ι r)) := by
  ext r
  simp only [scrapPublicPolys]

@[simp]
theorem scrapPublicPolys_apply (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (ι : Fin k → Fin n) (r : Fin k) :
    scrapPublicPolys α ι r = α (MvPolynomial.X (ι r)) := by
  simp only [scrapPublicPolys]

/-- The public challenge polynomial `Q(y_{i_1}, ..., y_{i_k})` formed by evaluating a
`k`-variable polynomial `Q₀` at the `k` published polynomials `scrapPublicPolys α ι`. -/
def scrapChallenge (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (ι : Fin k → Fin n) (Q₀ : MvPolynomial (Fin k) R) : MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (scrapPublicPolys α ι) Q₀

theorem scrapChallenge_def (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (ι : Fin k → Fin n) (Q₀ : MvPolynomial (Fin k) R) :
    scrapChallenge α ι Q₀ = MvPolynomial.aeval (scrapPublicPolys α ι) Q₀ := by
  simp only [scrapChallenge]

/-- Signing a challenge polynomial `Q` using the private inverse automorphism `α⁻¹`. -/
def scrapSign (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (Q : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  α.symm Q

theorem scrapSign_def (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (Q : MvPolynomial (Fin n) R) :
    scrapSign α Q = α.symm Q := by
  simp only [scrapSign]

/-- Verification predicate accepting a signature polynomial `S` for challenge `Q` when
`α(S) = Q`. -/
def scrapVerify (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (Q S : MvPolynomial (Fin n) R) : Prop :=
  α S = Q

@[simp]
theorem scrapVerify_iff (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (Q S : MvPolynomial (Fin n) R) :
    scrapVerify α Q S ↔ α S = Q := by
  simp only [scrapVerify]

-- Section 11: `Q(y_{i_1}, ..., y_{i_k}) = α(Q(X_{i_1}, ..., X_{i_k}))`.
theorem scrapChallenge_eq_alpha_rename
    (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (ι : Fin k → Fin n) (Q₀ : MvPolynomial (Fin k) R) :
    scrapChallenge α ι Q₀ = α (MvPolynomial.rename ι Q₀) := by
  rw [scrapChallenge_def, MvPolynomial.rename_eq_aeval]
  have hcomp :
      α.toAlgHom.comp (MvPolynomial.aeval (MvPolynomial.X ∘ ι)) =
        MvPolynomial.aeval (scrapPublicPolys α ι) := by
    refine MvPolynomial.algHom_ext fun r ↦ ?_
    simp [scrapPublicPolys]
  exact (DFunLike.congr_fun hcomp Q₀).symm

-- Section 11, Step 2: `S = α⁻¹(Q) = Q(X_{i_1}, ..., X_{i_k})`.
theorem scrapSign_scrapChallenge_eq_rename
    (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (ι : Fin k → Fin n) (Q₀ : MvPolynomial (Fin k) R) :
    scrapSign α (scrapChallenge α ι Q₀) = MvPolynomial.rename ι Q₀ := by
  rw [scrapSign_def, scrapChallenge_eq_alpha_rename, AlgEquiv.symm_apply_apply]

-- Section 11, Correctness: `α(α⁻¹(Q)) = Q`.
theorem scrapVerify_scrapSign
    (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (Q : MvPolynomial (Fin n) R) :
    scrapVerify α Q (scrapSign α Q) := by
  simp [scrapVerify, scrapSign]

-- Section 11, Correctness on the renamed polynomial `S = Q(X_{i_1}, ..., X_{i_k})`.
theorem scrapVerify_scrapSign_challenge
    (α : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
    (ι : Fin k → Fin n) (Q₀ : MvPolynomial (Fin k) R) :
    scrapVerify α (scrapChallenge α ι Q₀) (MvPolynomial.rename ι Q₀) := by
  rw [scrapVerify_iff, ← scrapChallenge_eq_alpha_rename]

end Scheme

section ElementaryAutomorphisms

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Variable substitution map sending `X_k ↦ X_k + h` and fixing `X_i` for `i ≠ k`. -/
def triangularSubst (k : Fin n) (h : MvPolynomial (Fin n) R) (i : Fin n) :
    MvPolynomial (Fin n) R :=
  if i = k then MvPolynomial.X k + h else MvPolynomial.X i

theorem triangularSubst_def (k : Fin n) (h : MvPolynomial (Fin n) R) :
    triangularSubst k h = fun i ↦ if i = k then MvPolynomial.X k + h else MvPolynomial.X i := by
  ext i
  simp only [triangularSubst]

@[simp]
theorem triangularSubst_self (k : Fin n) (h : MvPolynomial (Fin n) R) :
    triangularSubst k h k = MvPolynomial.X k + h := by
  simp [triangularSubst]

@[simp]
theorem triangularSubst_of_ne {k i : Fin n} (hik : i ≠ k) (h : MvPolynomial (Fin n) R) :
    triangularSubst k h i = MvPolynomial.X i := by
  simp [triangularSubst, hik]

/-- The `R`-algebra endomorphism induced by `triangularSubst k h`, sending `X_k ↦ X_k + h` and
fixing all other variables. -/
def triangularAlgHom (k : Fin n) (h : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (triangularSubst k h)

theorem triangularAlgHom_def (k : Fin n) (h : MvPolynomial (Fin n) R) :
    triangularAlgHom k h = MvPolynomial.aeval (triangularSubst k h) := by
  simp only [triangularAlgHom]

@[simp]
theorem triangularAlgHom_X (k i : Fin n) (h : MvPolynomial (Fin n) R) :
    triangularAlgHom k h (MvPolynomial.X i) = triangularSubst k h i := by
  simp [triangularAlgHom]

-- If `h` does not depend on `X_k`, then `triangularAlgHom k h` fixes `h`.
theorem triangularAlgHom_self_of_notMem_vars {k : Fin n} {h : MvPolynomial (Fin n) R}
    (hk : k ∉ h.vars) :
    triangularAlgHom k h h = h := by
  have hC :
      (triangularAlgHom k h).toRingHom.comp MvPolynomial.C =
        (RingHom.id (MvPolynomial (Fin n) R)).comp MvPolynomial.C := by
    ext r
    simp [triangularAlgHom]
  have hv :
      ∀ i, i ∈ h.vars → i ∈ h.vars →
        (triangularAlgHom k h).toRingHom (MvPolynomial.X i) =
          (RingHom.id (MvPolynomial (Fin n) R)) (MvPolynomial.X i) := by
    intro i hi _
    have hik : i ≠ k := fun hEq ↦ hk (hEq ▸ hi)
    simp [hik]
  exact MvPolynomial.hom_congr_vars hC hv rfl

-- Section 11.2: `(X_k ↦ X_k - h) ∘ (X_k ↦ X_k + h) = id` when `k ∉ h.vars`.
theorem triangularAlgHom_comp_neg {k : Fin n} {h : MvPolynomial (Fin n) R}
    (hk : k ∉ h.vars) :
    (triangularAlgHom k (-h)).comp (triangularAlgHom k h) =
      AlgHom.id R (MvPolynomial (Fin n) R) := by
  have hneg : k ∉ (-h).vars := by
    simpa [MvPolynomial.vars_neg] using hk
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  by_cases hik : i = k
  · subst hik
    have hfix : triangularAlgHom i (-h) h = h := by
      have h1 := triangularAlgHom_self_of_notMem_vars hneg
      simpa using congrArg Neg.neg h1
    simp [hfix]
  · simp [hik]

-- Section 11.2: `(X_k ↦ X_k + h) ∘ (X_k ↦ X_k - h) = id` when `k ∉ h.vars`.
theorem triangularAlgHom_neg_comp {k : Fin n} {h : MvPolynomial (Fin n) R}
    (hk : k ∉ h.vars) :
    (triangularAlgHom k h).comp (triangularAlgHom k (-h)) =
      AlgHom.id R (MvPolynomial (Fin n) R) := by
  have hneg : k ∉ (-h).vars := by
    simpa [MvPolynomial.vars_neg] using hk
  simpa [neg_neg] using triangularAlgHom_comp_neg (R := R) hneg

/-- Elementary triangular (shear) `R`-algebra automorphism sending `X_k ↦ X_k + h` and fixing
all `X_i` (`i ≠ k`), when `h` does not involve `X_k`. -/
def triangularAlgEquiv (k : Fin n) (h : MvPolynomial (Fin n) R) (hk : k ∉ h.vars) :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R :=
  AlgEquiv.ofAlgHom (triangularAlgHom k h) (triangularAlgHom k (-h))
    (triangularAlgHom_neg_comp hk) (triangularAlgHom_comp_neg hk)

theorem triangularAlgEquiv_def (k : Fin n) (h : MvPolynomial (Fin n) R) (hk : k ∉ h.vars) :
    triangularAlgEquiv k h hk =
      AlgEquiv.ofAlgHom (triangularAlgHom k h) (triangularAlgHom k (-h))
        (triangularAlgHom_neg_comp hk) (triangularAlgHom_comp_neg hk) := by
  simp only [triangularAlgEquiv]

@[simp]
theorem triangularAlgEquiv_apply (k : Fin n) (h : MvPolynomial (Fin n) R) (hk : k ∉ h.vars)
    (p : MvPolynomial (Fin n) R) :
    triangularAlgEquiv k h hk p = triangularAlgHom k h p := by
  simp only [triangularAlgEquiv, AlgEquiv.ofAlgHom_apply]

@[simp]
theorem triangularAlgEquiv_symm_apply (k : Fin n) (h : MvPolynomial (Fin n) R) (hk : k ∉ h.vars)
    (p : MvPolynomial (Fin n) R) :
    (triangularAlgEquiv k h hk).symm p = triangularAlgHom k (-h) p := by
  simp only [triangularAlgEquiv, AlgEquiv.ofAlgHom_symm_apply]

theorem triangularAlgEquiv_symm (k : Fin n) (h : MvPolynomial (Fin n) R) (hk : k ∉ h.vars) :
    (triangularAlgEquiv k h hk).symm =
      triangularAlgEquiv k (-h) (by simpa [MvPolynomial.vars_neg] using hk) := by
  ext p
  simp

/-- Elementary variable-permutation `R`-algebra automorphism induced by `σ : Equiv.Perm (Fin n)`,
sending `X_i ↦ X_{σ i}`. -/
def permAlgEquiv (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.renameEquiv R σ

theorem permAlgEquiv_def (σ : Equiv.Perm (Fin n)) :
    permAlgEquiv (R := R) σ = MvPolynomial.renameEquiv R σ := by
  simp only [permAlgEquiv]

@[simp]
theorem permAlgEquiv_apply (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) R) :
    permAlgEquiv σ p = MvPolynomial.rename σ p := by
  simp only [permAlgEquiv, MvPolynomial.renameEquiv_apply]

theorem permAlgEquiv_symm (σ : Equiv.Perm (Fin n)) :
    (permAlgEquiv (R := R) σ).symm = permAlgEquiv σ⁻¹ := by
  simp only [permAlgEquiv, MvPolynomial.renameEquiv_symm, Equiv.Perm.inv_def]

@[simp]
theorem permAlgEquiv_symm_apply (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) R) :
    (permAlgEquiv σ).symm p = MvPolynomial.rename (⇑σ⁻¹) p := by
  rw [permAlgEquiv_symm, permAlgEquiv_apply]

end ElementaryAutomorphisms

section ElementarySteps

/-- An elementary tame automorphism step in the offline key-generation process: either a
triangular shear `X_k ↦ X_k + h` (`k ∉ h.vars`) or a variable permutation `σ`. -/
inductive ElementaryStep (n : ℕ) (R : Type*) [CommRing R] where
  | triangular (k : Fin n) (h : MvPolynomial (Fin n) R) (hk : k ∉ h.vars)
  | perm (σ : Equiv.Perm (Fin n))

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `R`-algebra automorphism realized by an elementary step. -/
def ElementaryStep.toAlgEquiv :
    ElementaryStep n R → (MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
  | .triangular k h hk => triangularAlgEquiv k h hk
  | .perm σ => permAlgEquiv σ

@[simp]
theorem ElementaryStep.toAlgEquiv_triangular (k : Fin n) (h : MvPolynomial (Fin n) R)
    (hk : k ∉ h.vars) :
    (ElementaryStep.triangular k h hk).toAlgEquiv = triangularAlgEquiv k h hk := by
  simp only [ElementaryStep.toAlgEquiv]

@[simp]
theorem ElementaryStep.toAlgEquiv_perm (σ : Equiv.Perm (Fin n)) :
    (ElementaryStep.perm (R := R) σ).toAlgEquiv = permAlgEquiv σ := by
  simp only [ElementaryStep.toAlgEquiv]

/-- Formal inverse of an elementary automorphism step: negates `h` for a triangular shear and
inverts the permutation `σ`. -/
def ElementaryStep.inv : ElementaryStep n R → ElementaryStep n R
  | .triangular k h hk => .triangular k (-h) (by simpa [MvPolynomial.vars_neg] using hk)
  | .perm σ => .perm σ⁻¹

@[simp]
theorem ElementaryStep.inv_triangular (k : Fin n) (h : MvPolynomial (Fin n) R)
    (hk : k ∉ h.vars) :
    (ElementaryStep.triangular k h hk).inv =
      .triangular k (-h) (by simpa [MvPolynomial.vars_neg] using hk) := by
  simp only [ElementaryStep.inv]

@[simp]
theorem ElementaryStep.inv_perm (σ : Equiv.Perm (Fin n)) :
    (ElementaryStep.perm (R := R) σ).inv = .perm σ⁻¹ := by
  simp only [ElementaryStep.inv]

-- Section 11.2: each inverted step realizes `s.toAlgEquiv.symm`.
theorem ElementaryStep.inv_toAlgEquiv (s : ElementaryStep n R) :
    s.inv.toAlgEquiv = s.toAlgEquiv.symm := by
  cases s with
  | triangular k h hk =>
    exact (triangularAlgEquiv_symm k h hk).symm
  | perm σ =>
    exact (permAlgEquiv_symm σ).symm

/-- Composition `ε₁ ⋯ εᵣ` of a list of elementary steps, with the head step applied first
(`(s :: rest)` applies `s` first and then `rest`). -/
def composeSteps :
    List (ElementaryStep n R) → (MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R)
  | [] => AlgEquiv.refl
  | s :: rest => s.toAlgEquiv.trans (composeSteps rest)

@[simp]
theorem composeSteps_nil :
    composeSteps ([] : List (ElementaryStep n R)) = AlgEquiv.refl := by
  simp only [composeSteps]

@[simp]
theorem composeSteps_cons (s : ElementaryStep n R) (rest : List (ElementaryStep n R)) :
    composeSteps (s :: rest) = s.toAlgEquiv.trans (composeSteps rest) := by
  simp only [composeSteps]

theorem composeSteps_singleton (s : ElementaryStep n R) :
    composeSteps [s] = s.toAlgEquiv := by
  ext p
  simp

theorem composeSteps_append (steps₁ steps₂ : List (ElementaryStep n R)) :
    composeSteps (steps₁ ++ steps₂) = (composeSteps steps₁).trans (composeSteps steps₂) := by
  induction steps₁ with
  | nil =>
    ext p
    simp
  | cons s rest ih =>
    simp only [List.cons_append, composeSteps_cons, ih]
    ext p
    rfl

-- Section 11.2: if `α = ε₁ ⋯ εᵣ`, then `α⁻¹ = εᵣ⁻¹ ⋯ ε₁⁻¹`.
theorem composeSteps_symm (steps : List (ElementaryStep n R)) :
    (composeSteps steps).symm = composeSteps (steps.reverse.map ElementaryStep.inv) := by
  induction steps with
  | nil =>
    ext p
    simp
  | cons s rest ih =>
    simp only [composeSteps_cons, List.reverse_cons, List.map_append, List.map_singleton,
      composeSteps_append, ElementaryStep.inv_toAlgEquiv]
    ext p
    simp [ih]

end ElementarySteps

section ConcreteExample

-- Non-vacuous concrete instantiation on `MvPolynomial (Fin 4) (ZMod 6)` with `k = 2 < 4`.

/-- Sparse polynomial `X₁ X₃ + 2 X₂` over `ZMod 6` used in the concrete triangular shear. -/
def demoShearPoly : MvPolynomial (Fin 4) (ZMod 6) :=
  MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.C 2 * MvPolynomial.X 2

theorem demoShearPoly_notMem_vars : (0 : Fin 4) ∉ demoShearPoly.vars := by
  have h16 : Fact (1 < 6) := ⟨by decide⟩
  intro hmem
  have hsub :
      demoShearPoly.vars ⊆
        ((MvPolynomial.X (R := ZMod 6) (1 : Fin 4)).vars ∪
          (MvPolynomial.X (R := ZMod 6) (3 : Fin 4)).vars) ∪
        ((MvPolynomial.C (σ := Fin 4) (2 : ZMod 6)).vars ∪
          (MvPolynomial.X (R := ZMod 6) (2 : Fin 4)).vars) :=
    (MvPolynomial.vars_add_subset _ _).trans
      (Finset.union_subset_union (MvPolynomial.vars_mul _ _) (MvPolynomial.vars_mul _ _))
  have hmem' := hsub hmem
  simp at hmem'

/-- First concrete elementary step: triangular shear `X₀ ↦ X₀ + (X₁ X₃ + 2 X₂)`. -/
def demoStep₁ : ElementaryStep 4 (ZMod 6) :=
  .triangular 0 demoShearPoly demoShearPoly_notMem_vars

/-- Second concrete elementary step: transposition swapping `X₀` and `X₁`. -/
def demoStep₂ : ElementaryStep 4 (ZMod 6) :=
  .perm (Equiv.swap 0 1)

/-- Concrete 2-step tame automorphism `α = demoStep₁ ∘ demoStep₂` on
`MvPolynomial (Fin 4) (ZMod 6)`. -/
def demoAlpha : MvPolynomial (Fin 4) (ZMod 6) ≃ₐ[ZMod 6] MvPolynomial (Fin 4) (ZMod 6) :=
  composeSteps [demoStep₁, demoStep₂]

/-- Embedding selecting the `k = 2` published variables `X₀` and `X₂` out of `n = 4`. -/
def demoEmbed : Fin 2 → Fin 4
  | 0 => 0
  | 1 => 2

theorem demoEmbed_injective : Function.Injective demoEmbed := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [demoEmbed]

/-- Concrete 2-sparse challenge polynomial `X₀ X₁ + 5 X₀` in `k = 2` variables over `ZMod 6`. -/
def demoQ₀ : MvPolynomial (Fin 2) (ZMod 6) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 5 * MvPolynomial.X 0

/-- Concrete signature produced by `scrapSign demoAlpha` on the public challenge. -/
def demoSig : MvPolynomial (Fin 4) (ZMod 6) :=
  scrapSign demoAlpha (scrapChallenge demoAlpha demoEmbed demoQ₀)

theorem demoAlpha_X_zero :
    demoAlpha (MvPolynomial.X 0) =
      MvPolynomial.X 1 +
        (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.C 2 * MvPolynomial.X 2) := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  simp [demoAlpha, demoStep₁, demoStep₂, demoShearPoly, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne h20 h21, Equiv.swap_apply_of_ne_of_ne h30 h31]

theorem demoAlpha_X_two :
    demoAlpha (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  simp [demoAlpha, demoStep₁, demoStep₂, h20, Equiv.swap_apply_of_ne_of_ne h20 h21]

theorem demoSig_eq :
    demoSig =
      MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.C 5 * MvPolynomial.X 0 := by
  rw [demoSig, scrapSign_scrapChallenge_eq_rename]
  simp [demoQ₀, demoEmbed]

theorem demoAlpha_symm_eq :
    demoAlpha.symm = composeSteps [demoStep₂.inv, demoStep₁.inv] := by
  simpa [demoAlpha] using composeSteps_symm [demoStep₁, demoStep₂]

theorem demo_scheme_valid :
    2 < 4 ∧
      Function.Injective demoEmbed ∧
        scrapVerify demoAlpha (scrapChallenge demoAlpha demoEmbed demoQ₀) demoSig := by
  refine ⟨by decide, demoEmbed_injective, ?_⟩
  exact scrapVerify_scrapSign demoAlpha (scrapChallenge demoAlpha demoEmbed demoQ₀)

end ConcreteExample

end Papers.arxiv_2306_08927

end
