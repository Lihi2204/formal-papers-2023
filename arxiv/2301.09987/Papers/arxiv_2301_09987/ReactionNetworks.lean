module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Hyeong Lee, "Chemical Integration of
   ODEs using Idealized Abstract Solutions", arXiv:2301.09987 (v1),
   https://arxiv.org/abs/2301.09987v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Mass-Action Reaction Networks and Cross-Negative Term Decomposition

Formalizes the reaction network axioms, reaction rate equations, introductory examples, and
cross-negative term decomposition of polynomial vector fields from Chapter 2 of Su Hyeong Lee,
*Chemical Integration of ODEs using Idealized Abstract Solutions* (`arXiv:2301.09987v1`).

## Main declarations

- `IsLeeReactionNetwork`, `IsLeeReactionNetworkWithNull`, `reactionOrder`,
  `reactionSet_determines_complexes_and_species`, `twoReactionExampleNetwork`,
  `nonKineticExamplePoly`, `nonKineticExampleNetwork`.
- `PolyVectorField`, `IsCrossNegativeMonomial`, `restrictCoordZero`,
  `isCrossNegativeMonomial_iff_restrictCoordZero`, `IsKineticPolyField`,
  `crossNegativePart`, `kineticPart`, `kineticPart_sub_crossNegativePart`,
  `isKineticPolyField_kineticPart`, `HasNoCrossNegIn`, `crossNegativePart_eq_of_decomp`.

## Source correspondence

- `chapter2.tex`:
  -  (lines 7–29): `IsLeeReactionNetwork`,
    `IsLeeReactionNetworkWithNull`, `reactionOrder`,
    `reactionSet_determines_complexes_and_species`.
  - , , ,
     (lines 35–65): `twoReactionExampleNetwork`,
    `massActionDrift_twoReactionExampleNetwork`, and `ODE.MassActionNetwork.massActionDrift`.
  -  and lines 115–118: `nonKineticExamplePoly`,
    `not_isKineticPolyField_nonKineticExamplePoly`, `nonKineticExampleNetwork`,
    `massActionDrift_nonKineticExampleNetwork`.
  -  (lines 88–90): `IsCrossNegativeMonomial`, `restrictCoordZero`,
    `isCrossNegativeMonomial_iff_restrictCoordZero`, `IsKineticPolyField`,
    `crossNegativePart`, `kineticPart`, `crossNegativePart_eq_of_decomp`.

## Formalization Notes

None.
-/

public section

open Finset MvPolynomial ODE

namespace Papers.arxiv_2301_09987

/-! ## 1. Reaction Network Axioms and Stoichiometry -/

section ReactionNetworkAxioms

variable {σ κ ρ R : Type*}

/-- Reaction network validity conditions on an `ODE.MassActionNetwork`: distinct complex vectors,
every species participating in at least one complex, loopless reaction channels, and every complex
participating as a source or target of at least one reaction. -/
def IsLeeReactionNetwork (M : MassActionNetwork σ κ ρ R) : Prop :=
  M.HasDistinctComplexes ∧
    (∀ i : σ, ∃ u : κ, M.complexMatrix i u ≠ 0) ∧
    M.IsLoopless ∧
    (∀ u : κ, ∃ j : ρ, M.sourceComplex j = u ∨ M.targetComplex j = u)

/-- Reaction network validity when a distinguished subset `nullSpecies : Set σ` of untracked null
species may have zero stoichiometric coefficients in every complex. -/
def IsLeeReactionNetworkWithNull (M : MassActionNetwork σ κ ρ R) (nullSpecies : Set σ) : Prop :=
  M.HasDistinctComplexes ∧
    (∀ i : σ, i ∉ nullSpecies → ∃ u : κ, M.complexMatrix i u ≠ 0) ∧
    M.IsLoopless ∧
    (∀ u : κ, ∃ j : ρ, M.sourceComplex j = u ∨ M.targetComplex j = u)

/-- Unfolding lemma for `IsLeeReactionNetwork`. -/
theorem isLeeReactionNetwork_def (M : MassActionNetwork σ κ ρ R) :
    IsLeeReactionNetwork M ↔
      M.HasDistinctComplexes ∧
        (∀ i : σ, ∃ u : κ, M.complexMatrix i u ≠ 0) ∧
        M.IsLoopless ∧
        (∀ u : κ, ∃ j : ρ, M.sourceComplex j = u ∨ M.targetComplex j = u) :=
  Iff.rfl

/-- Unfolding lemma for `IsLeeReactionNetworkWithNull`. -/
theorem isLeeReactionNetworkWithNull_def (M : MassActionNetwork σ κ ρ R) (nullSpecies : Set σ) :
    IsLeeReactionNetworkWithNull M nullSpecies ↔
      M.HasDistinctComplexes ∧
        (∀ i : σ, i ∉ nullSpecies → ∃ u : κ, M.complexMatrix i u ≠ 0) ∧
        M.IsLoopless ∧
        (∀ u : κ, ∃ j : ρ, M.sourceComplex j = u ∨ M.targetComplex j = u) :=
  Iff.rfl

/-- `IsLeeReactionNetwork M` is the empty-null-species case of `IsLeeReactionNetworkWithNull`. -/
theorem isLeeReactionNetwork_iff_withNull_empty (M : MassActionNetwork σ κ ρ R) :
    IsLeeReactionNetwork M ↔ IsLeeReactionNetworkWithNull M ∅ := by
  simp [IsLeeReactionNetwork, IsLeeReactionNetworkWithNull]

/-- Reaction order `‖ν_j⁻‖_{ℓ¹} = ∑ i, Y_{i, src(j)}` of reaction channel `j`. -/
@[expose] def reactionOrder [Fintype σ] (M : MassActionNetwork σ κ ρ R) (j : ρ) : ℕ :=
  ∑ i : σ, M.complexMatrix i (M.sourceComplex j)

/-- Unfolding lemma for `reactionOrder`. -/
theorem reactionOrder_def [Fintype σ] (M : MassActionNetwork σ κ ρ R) (j : ρ) :
    reactionOrder M j = ∑ i : σ, M.complexMatrix i (M.sourceComplex j) := rfl

/-- The set of complex stoichiometric vectors induced solely by the reaction channels of `M`. -/
def reactionComplexVectors (M : MassActionNetwork σ κ ρ R) : Set (σ → ℕ) :=
  {v | ∃ j : ρ, M.complexCol (M.sourceComplex j) = v ∨ M.complexCol (M.targetComplex j) = v}

/-- The set of active species induced solely by a set `V` of stoichiometric vectors. -/
def activeSpeciesOfComplexes (V : Set (σ → ℕ)) : Set σ :=
  {i | ∃ v ∈ V, v i ≠ 0}

/-- Under the reaction network axioms, the reaction channels alone uniquely determine both the set
of complex stoichiometric vectors `Set.range M.complexCol` and the species set `Set.univ`. -/
theorem reactionSet_determines_complexes_and_species {M : MassActionNetwork σ κ ρ R}
    (hM : IsLeeReactionNetwork M) :
    reactionComplexVectors M = Set.range M.complexCol ∧
      activeSpeciesOfComplexes (reactionComplexVectors M) = Set.univ := by
  obtain ⟨_, hspec, _, hcov⟩ := hM
  have hV : reactionComplexVectors M = Set.range M.complexCol := by
    ext v
    constructor
    · rintro ⟨j, rfl | rfl⟩
      · exact ⟨M.sourceComplex j, rfl⟩
      · exact ⟨M.targetComplex j, rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨j, hj | hj⟩ := hcov u
      · exact ⟨j, Or.inl (congrArg M.complexCol hj)⟩
      · exact ⟨j, Or.inr (congrArg M.complexCol hj)⟩
  refine ⟨hV, ?_⟩
  ext i
  simp only [activeSpeciesOfComplexes, hV, Set.mem_ofPred_eq, Set.mem_range,
    exists_exists_eq_and, Set.mem_univ, iff_true]
  exact hspec i

end ReactionNetworkAxioms

/-! ## 2. Introductory Two-Reaction Example Network -/

section IntroExample

/-- Stoichiometric complex matrix for the two-reaction network `∅ → X₁`, `X₁ → X₁ + X₂`. -/
def twoReactionComplexMatrix : Matrix (Fin 2) (Fin 3) ℕ
  | 0, 0 => 0
  | 1, 0 => 0
  | 0, 1 => 1
  | 1, 1 => 0
  | 0, 2 => 1
  | 1, 2 => 1

/-- The two-reaction mass-action network `∅ →[k₁] X₁`, `X₁ →[k₂] X₁ + X₂`. -/
def twoReactionExampleNetwork (k₁ k₂ : ℝ) : MassActionNetwork (Fin 2) (Fin 3) (Fin 2) ℝ where
  complexMatrix := twoReactionComplexMatrix
  sourceComplex
    | 0 => 0
    | 1 => 1
  targetComplex
    | 0 => 1
    | 1 => 2
  rate
    | 0 => k₁
    | 1 => k₂

/-- `twoReactionExampleNetwork` satisfies all reaction network axioms. -/
theorem isLeeReactionNetwork_twoReactionExampleNetwork (k₁ k₂ : ℝ) :
    IsLeeReactionNetwork (twoReactionExampleNetwork k₁ k₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huv
    have h0 : twoReactionComplexMatrix 0 u = twoReactionComplexMatrix 0 v := congrFun huv 0
    have h1 : twoReactionComplexMatrix 1 u = twoReactionComplexMatrix 1 v := congrFun huv 1
    fin_cases u <;> fin_cases v <;> simp_all [twoReactionComplexMatrix]
  · intro i
    fin_cases i
    · exact ⟨1, by simp only [twoReactionExampleNetwork, twoReactionComplexMatrix]; decide⟩
    · exact ⟨2, by simp only [twoReactionExampleNetwork, twoReactionComplexMatrix]; decide⟩
  · intro j
    fin_cases j <;> simp only [twoReactionExampleNetwork] <;> decide
  · intro u
    fin_cases u
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨1, Or.inr rfl⟩

/-- The reaction rate equations of `twoReactionExampleNetwork k₁ k₂` are
`ẋ₁ = k₁`, `ẋ₂ = k₂ x₁`. -/
theorem massActionDrift_twoReactionExampleNetwork (k₁ k₂ : ℝ) (x : Fin 2 → ℝ) :
    (twoReactionExampleNetwork k₁ k₂).massActionDrift x = ![k₁, k₂ * x 0] := by
  ext i
  fin_cases i <;>
    simp [MassActionNetwork.massActionDrift_apply, MassActionNetwork.massActionFlux_def,
      MassActionNetwork.complexMonomial_def, twoReactionExampleNetwork,
      twoReactionComplexMatrix, Fin.sum_univ_two]

/-- The abstract non-kinetic inversion `∅ →[-1] X₁`, `X₁ →[k₂] X₁ + X₂` of `ẋ₁ = -1`,
`ẋ₂ = k₂ x₁`. -/
def nonKineticExampleNetwork (k₂ : ℝ) : MassActionNetwork (Fin 2) (Fin 3) (Fin 2) ℝ :=
  twoReactionExampleNetwork (-1) k₂

/-- `nonKineticExampleNetwork k₂` has drift `![-1, k₂ * x 0]` and negative first reaction rate. -/
theorem massActionDrift_nonKineticExampleNetwork (k₂ : ℝ) (x : Fin 2 → ℝ) :
    (nonKineticExampleNetwork k₂).massActionDrift x = ![-1, k₂ * x 0] ∧
      (nonKineticExampleNetwork k₂).rate 0 = -1 :=
  ⟨massActionDrift_twoReactionExampleNetwork (-1) k₂ x, rfl⟩

end IntroExample

/-! ## 3. Cross-Negative Terms and Kinetic Polynomial Vector Fields -/

section CrossNegative

variable {σ : Type*}

/-- A multivariate polynomial vector field `P : σ → MvPolynomial σ R` on `R^σ`. -/
abbrev PolyVectorField (σ R : Type*) [CommSemiring R] := σ → MvPolynomial σ R

/-- A monomial `α : σ →₀ ℕ` in coordinate `s` of `P` is *cross-negative* if `α s = 0` and its
coefficient in `P s` is strictly negative. -/
def IsCrossNegativeMonomial (P : PolyVectorField σ ℝ) (s : σ) (α : σ →₀ ℕ) : Prop :=
  α s = 0 ∧ (P s).coeff α < 0

/-- Restrict a polynomial `p` to the coordinate hyperplane `X_s = 0` while leaving all other
variables `X_{s'}` (`s' ≠ s`) untouched. -/
noncomputable def restrictCoordZero (s : σ) (p : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ := by
  classical
  exact MvPolynomial.eval₂ MvPolynomial.C (fun i ↦ if i = s then 0 else MvPolynomial.X i) p

/-- Monomial coefficients of `restrictCoordZero s p` agree with `p` when `α s = 0` and vanish
when `α s ≠ 0`. -/
theorem coeff_restrictCoordZero (s : σ) (p : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    (restrictCoordZero s p).coeff α = if α s = 0 then p.coeff α else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have hrestrict :
        restrictCoordZero s (p + q) = restrictCoordZero s p + restrictCoordZero s q := by
      unfold restrictCoordZero
      exact MvPolynomial.eval₂_add _ _
    rw [hrestrict, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq]
    split_ifs <;> ring
  | monomial β c =>
    have hrestrict : restrictCoordZero s (MvPolynomial.monomial β c) =
        MvPolynomial.C c * β.prod fun i e ↦
          (if i = s then (0 : MvPolynomial σ ℝ) else MvPolynomial.X i) ^ e := by
      unfold restrictCoordZero
      exact MvPolynomial.eval₂_monomial _ _
    rw [hrestrict]
    have hprod :
        (β.prod fun i e ↦ (if i = s then (0 : MvPolynomial σ ℝ) else MvPolynomial.X i) ^ e) =
          if β s = 0 then MvPolynomial.monomial β 1 else 0 := by
      rw [Finsupp.prod]
      by_cases hβs : β s = 0
      · simp only [hβs, ↓reduceIte, MvPolynomial.monomial_eq, map_one, one_mul]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases his : i = s
        · subst his; simp [hβs]
        · simp [his]
      · simp only [hβs, ↓reduceIte]
        have hs_mem : s ∈ β.support := Finsupp.mem_support_iff.mpr hβs
        exact Finset.prod_eq_zero hs_mem (by simp [zero_pow hβs])
    rw [hprod]
    by_cases hβs : β s = 0
    · simp only [hβs, ↓reduceIte, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      by_cases hβα : β = α
      · subst hβα; simp [hβs]
      · simp [hβα]
    · simp only [hβs, ↓reduceIte, mul_zero, MvPolynomial.coeff_monomial]
      split_ifs with hαs hβα
      · subst hβα; exact absurd hαs hβs
      · rfl
      · rfl

/-- Equivalence between `IsCrossNegativeMonomial` and having a negative coefficient in the
restricted polynomial `restrictCoordZero s (P s)`. -/
theorem isCrossNegativeMonomial_iff_restrictCoordZero
    (P : PolyVectorField σ ℝ) (s : σ) (α : σ →₀ ℕ) :
    IsCrossNegativeMonomial P s α ↔ (restrictCoordZero s (P s)).coeff α < 0 := by
  rw [IsCrossNegativeMonomial, coeff_restrictCoordZero]
  split_ifs with hαs
  · simp [hαs]
  · simp [hαs]

/-- A polynomial vector field `P` is *kinetic* if it has no cross-negative terms: in every
coordinate `s`, every monomial `α` with `α s = 0` has nonnegative coefficient. -/
def IsKineticPolyField (P : PolyVectorField σ ℝ) : Prop :=
  ∀ (s : σ) (α : σ →₀ ℕ), α s = 0 → 0 ≤ (P s).coeff α

/-- Unfolding lemma for `IsKineticPolyField`. -/
theorem isKineticPolyField_def (P : PolyVectorField σ ℝ) :
    IsKineticPolyField P ↔ ∀ (s : σ) (α : σ →₀ ℕ), α s = 0 → 0 ≤ (P s).coeff α :=
  Iff.rfl

/-- `IsKineticPolyField` holds iff no monomial in any coordinate is cross-negative. -/
theorem isKineticPolyField_iff_not_crossNegative (P : PolyVectorField σ ℝ) :
    IsKineticPolyField P ↔ ∀ (s : σ) (α : σ →₀ ℕ), ¬ IsCrossNegativeMonomial P s α := by
  simp only [IsKineticPolyField, IsCrossNegativeMonomial, not_and, not_lt]

/-- Sum of negated cross-negative terms of `P s`, so all coefficients of `crossNegativePart P s`
are nonnegative and every monomial in its support has `α s = 0`. -/
noncomputable def crossNegativePart (P : PolyVectorField σ ℝ) :
    PolyVectorField σ ℝ := by
  classical
  exact fun s ↦ ∑ α ∈ (P s).support with α s = 0 ∧ (P s).coeff α < 0,
    MvPolynomial.monomial α (-(P s).coeff α)

/-- The kinetic part `P + crossNegativePart P`, obtained by removing all cross-negative terms. -/
noncomputable def kineticPart (P : PolyVectorField σ ℝ) : PolyVectorField σ ℝ :=
  fun s ↦ P s + crossNegativePart P s

/-- Monomial coefficient formula for `crossNegativePart`. -/
theorem coeff_crossNegativePart (P : PolyVectorField σ ℝ) (s : σ) (α : σ →₀ ℕ) :
    (crossNegativePart P s).coeff α =
      if α s = 0 ∧ (P s).coeff α < 0 then -(P s).coeff α else 0 := by
  classical
  have hsum : (crossNegativePart P s).coeff α =
      ∑ β ∈ (P s).support with β s = 0 ∧ (P s).coeff β < 0,
        (MvPolynomial.monomial β (-(P s).coeff β)).coeff α := by
    simp [crossNegativePart]
  rw [hsum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_filter]
  by_cases hcond : α s = 0 ∧ (P s).coeff α < 0
  · have hmem : α ∈ (P s).support := MvPolynomial.mem_support_iff.mpr (ne_of_lt hcond.2)
    simp only [hcond, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single α]
    · simp [hcond]
    · intro β _ hβα; simp [hβα]
    · intro hnot; exact absurd hmem hnot
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    by_cases hβα : β = α
    · subst hβα; simp [hcond]
    · simp [hβα]

/-- Every coefficient of `crossNegativePart P s` is nonnegative. -/
theorem coeff_crossNegativePart_nonneg (P : PolyVectorField σ ℝ) (s : σ)
    (α : σ →₀ ℕ) : 0 ≤ (crossNegativePart P s).coeff α := by
  rw [coeff_crossNegativePart]
  split_ifs with h
  · linarith [h.2]
  · exact le_rfl

/-- Every monomial in `crossNegativePart P s` has exponent `0` in variable `s`. -/
theorem coeff_crossNegativePart_eq_zero_of_ne (P : PolyVectorField σ ℝ) (s : σ)
    {α : σ →₀ ℕ} (hαs : α s ≠ 0) : (crossNegativePart P s).coeff α = 0 := by
  rw [coeff_crossNegativePart, ite_eq_right_iff]
  intro h
  exact absurd h.1 hαs

/-- `P` decomposes as `kineticPart P - crossNegativePart P`. -/
theorem kineticPart_sub_crossNegativePart (P : PolyVectorField σ ℝ) (s : σ) :
    kineticPart P s - crossNegativePart P s = P s := by
  simp [kineticPart]

/-- `kineticPart P` is always a kinetic polynomial vector field. -/
theorem isKineticPolyField_kineticPart (P : PolyVectorField σ ℝ) :
    IsKineticPolyField (kineticPart P) := by
  intro s α hαs
  have hadd : (kineticPart P s).coeff α = (P s).coeff α + (crossNegativePart P s).coeff α := by
    simp [kineticPart, AddMonoidAlgebra.coeff_add]
  rw [hadd, coeff_crossNegativePart]
  by_cases hneg : (P s).coeff α < 0
  · simp only [hαs, hneg, and_self, ↓reduceIte]; linarith
  · simp only [hαs, hneg, and_false, ↓reduceIte, add_zero]; exact not_lt.mp hneg

/-- `crossNegativePart P = 0` iff `P` is already a kinetic polynomial vector field. -/
theorem crossNegativePart_eq_zero_iff (P : PolyVectorField σ ℝ) :
    crossNegativePart P = 0 ↔ IsKineticPolyField P := by
  constructor
  · intro hzero s α hαs
    have hc : (crossNegativePart P s).coeff α = 0 := by rw [hzero]; simp
    rw [coeff_crossNegativePart] at hc
    by_contra hlt
    push Not at hlt
    simp only [hαs, hlt, and_self, ↓reduceIte] at hc
    linarith
  · intro hkin
    funext s
    refine MvPolynomial.ext _ _ fun α ↦ ?_
    rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    change (crossNegativePart P s).coeff α = 0
    rw [coeff_crossNegativePart, ite_eq_right_iff]
    intro h
    exact absurd h.2 (not_lt.mpr (hkin s α h.1))

/-- Unfolding lemma for `kineticPart`. -/
theorem kineticPart_def (P : PolyVectorField σ ℝ) (s : σ) :
    kineticPart P s = P s + crossNegativePart P s := by rfl

/-- Predicate that a polynomial `q` has no cross-negative monomials with respect to species `s`. -/
def HasNoCrossNegIn (s : σ) (q : MvPolynomial σ ℝ) : Prop :=
  ∀ α : σ →₀ ℕ, α s = 0 → 0 ≤ q.coeff α

/-- Unfolding lemma for `HasNoCrossNegIn`. -/
theorem hasNoCrossNegIn_def (s : σ) (q : MvPolynomial σ ℝ) :
    HasNoCrossNegIn s q ↔ ∀ α : σ →₀ ℕ, α s = 0 → 0 ≤ q.coeff α := Iff.rfl

/-- Constant polynomials with nonnegative value have no cross-negative terms. -/
theorem hasNoCrossNegIn_C (s : σ) {c : ℝ} (hc : 0 ≤ c) :
    HasNoCrossNegIn s (MvPolynomial.C c) := by
  intro α _
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · exact le_rfl

/-- Any coordinate generator `X i` has no cross-negative terms. -/
theorem hasNoCrossNegIn_X (s i : σ) : HasNoCrossNegIn s (MvPolynomial.X i) := by
  intro α _
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs <;> norm_num

/-- `HasNoCrossNegIn` is closed under addition. -/
theorem hasNoCrossNegIn_add {s : σ} {p q : MvPolynomial σ ℝ}
    (hp : HasNoCrossNegIn s p) (hq : HasNoCrossNegIn s q) :
    HasNoCrossNegIn s (p + q) := by
  intro α hα
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_nonneg (hp α hα) (hq α hα)

/-- `HasNoCrossNegIn` is closed under nonnegative scalar multiplication. -/
theorem hasNoCrossNegIn_C_mul {s : σ} {c : ℝ} (hc : 0 ≤ c) {q : MvPolynomial σ ℝ}
    (hq : HasNoCrossNegIn s q) : HasNoCrossNegIn s (MvPolynomial.C c * q) := by
  intro α hα
  rw [MvPolynomial.coeff_C_mul]
  exact mul_nonneg hc (hq α hα)

/-- Any multiple `X s * q` of `X s` has zero coefficients at `α s = 0`, hence no cross-negative
terms in `s`. -/
theorem hasNoCrossNegIn_X_self_mul (s : σ) (q : MvPolynomial σ ℝ) :
    HasNoCrossNegIn s (MvPolynomial.X s * q) := by
  intro α hα
  classical
  simp [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, hα]

/-- Subtracting an `X s * q` multiple preserves `HasNoCrossNegIn s`. -/
theorem hasNoCrossNegIn_sub_X_self_mul {s : σ} {p : MvPolynomial σ ℝ}
    (hp : HasNoCrossNegIn s p) (q : MvPolynomial σ ℝ) :
    HasNoCrossNegIn s (p - MvPolynomial.X s * q) := by
  intro α hα
  classical
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have hzero : (MvPolynomial.X s * q).coeff α = 0 := by
    simp [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, hα]
  rw [hzero, sub_zero]
  exact hp α hα

/-- Uniqueness of the kinetic / cross-negative decomposition `P s = K - N` when `K` has no
cross-negative terms in `s`, `N` has nonnegative coefficients independent of `X_s`, and `K`, `N`
have disjoint supports on `{α | α s = 0}`. -/
theorem crossNegativePart_eq_of_decomp (P : PolyVectorField σ ℝ) (s : σ)
    (K N : MvPolynomial σ ℝ) (hP : P s = K - N)
    (hK : HasNoCrossNegIn s K)
    (hN_nonneg : ∀ α : σ →₀ ℕ, 0 ≤ N.coeff α)
    (hN_deg : ∀ α : σ →₀ ℕ, α s ≠ 0 → N.coeff α = 0)
    (hdisj : ∀ α : σ →₀ ℕ, α s = 0 → K.coeff α = 0 ∨ N.coeff α = 0) :
    crossNegativePart P s = N ∧ kineticPart P s = K := by
  have hcross : crossNegativePart P s = N := by
    refine MvPolynomial.ext _ _ fun α ↦ ?_
    rw [coeff_crossNegativePart, hP, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    split_ifs with h
    · rcases hdisj α h.1 with hK0 | hN0
      · linarith
      · exfalso; linarith [hK α h.1]
    · by_cases hαs : α s = 0
      · have hge : 0 ≤ K.coeff α - N.coeff α := by
          by_contra hlt
          exact h ⟨hαs, lt_of_not_ge hlt⟩
        rcases hdisj α hαs with hK0 | hN0
        · linarith [hN_nonneg α]
        · exact hN0.symm
      · exact (hN_deg α hαs).symm
  refine ⟨hcross, ?_⟩
  simp [kineticPart, hP, hcross]

/-- The simple non-kinetic polynomial system `ẋ₁ = -1`, `ẋ₂ = k₂ x₁`. -/
noncomputable def nonKineticExamplePoly (k₂ : ℝ) : PolyVectorField (Fin 2) ℝ :=
  ![-1, MvPolynomial.C k₂ * MvPolynomial.X 0]

/-- `nonKineticExamplePoly k₂` is not a kinetic polynomial vector field because the constant `-1`
in coordinate `0` is cross-negative. -/
theorem not_isKineticPolyField_nonKineticExamplePoly (k₂ : ℝ) :
    ¬ IsKineticPolyField (nonKineticExamplePoly k₂) := by
  intro hkin
  have h0 := hkin 0 0 rfl
  have hc : (nonKineticExamplePoly k₂ 0).coeff 0 = -1 := by
    change (-1 : MvPolynomial (Fin 2) ℝ).coeff 0 = -1
    simp
  linarith

end CrossNegative

end Papers.arxiv_2301_09987
