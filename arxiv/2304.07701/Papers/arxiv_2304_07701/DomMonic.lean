module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.UniversalBasis
public import Papers.arxiv_2304_07701.ExponentSets
public import Papers.arxiv_2304_07701.Preliminaries
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Dominant-Monic Polynomials and Gröbner Bases (`arXiv:2304.07701`, Section 2 & Appendix A)

This module formalizes dominant-monic polynomials (`IsDomMonic`, `domLeadingExp`), dominant-monic
Gröbner bases (`IsDomGrobnerBasis`, bridged to `TauCeti`'s `MonomialOrder.IsGroebnerBasis` and
`PaperLib`'s `MonomialOrder.IsUniversalGroebnerBasis`), Lemma 2.1, and division quotients
(`monicQuot`) from Section 2 and Appendix A of Yang Xu, Haibin Kan, and Guangyue Han,
*A Gröbner Basis Approach to Combinatorial Nullstellensatz*.

## Main declarations

* `Papers.arxiv_2304_07701.IsDomMonic`, `Papers.arxiv_2304_07701.domLeadingExp`:
  dominant-monic polynomials (Definition 2.1).
* `Papers.arxiv_2304_07701.IsDomGrobnerBasis`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_iff_isGroebnerBasis`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_iff_isUniversalGroebnerBasis`: dominant-monic
  Gröbner bases (Definition 2.3) and equivalence with `MonomialOrder.IsGroebnerBasis`.
* `Papers.arxiv_2304_07701.IsDomMonic.coeff_mul_add_domLeadingExp`,
  `Papers.arxiv_2304_07701.IsDomMonic.maximal_support_mul`,
  `Papers.arxiv_2304_07701.IsDomMonic.lowerClosure_support_mul`,
  `Papers.arxiv_2304_07701.IsDomMonic.mul_ne_zero`,
  `Papers.arxiv_2304_07701.IsDomMonic.orderDeg_mul`,
  `Papers.arxiv_2304_07701.IsDomMonic.add_support_mul_subset`: Lemma 2.1 (1)–(5).
* `Papers.arxiv_2304_07701.monicQuot`: division quotient for `h ∣ g` with `IsDomMonic`
  cancellation, preservation, and variable-containment properties.

## Source correspondence

Corresponds to Definitions 2.1 and 2.3 (lines 159–198), Lemma 2.1 (lines 224–236), and Appendix A
(lines 1066–1085) of `main.tex` (`arXiv:2304.07701`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Set
open scoped Pointwise MonomialOrder

/-! ### Dominant-monic polynomials (`IsDomMonic` and `domLeadingExp`) -/

section IsDomMonic

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial `g` is dominant-monic if `g.support` has a greatest element `θ`
(with respect to the componentwise partial order on `σ →₀ ℕ`) and `g.coeff θ = 1`. -/
def IsDomMonic (g : MvPolynomial σ R) : Prop :=
  ∃ θ ∈ g.support, g.coeff θ = 1 ∧ ∀ γ ∈ g.support, γ ≤ θ

/-- The greatest exponent in the support of a dominant-monic polynomial `g` (or `0` when `g`
is not dominant-monic). -/
noncomputable def domLeadingExp (g : MvPolynomial σ R) : σ →₀ ℕ := by
  classical
  exact if h : IsDomMonic g then h.choose else 0

/-- Definitional unfolding of `IsDomMonic`. -/
theorem isDomMonic_def (g : MvPolynomial σ R) :
    IsDomMonic g ↔ ∃ θ ∈ g.support, g.coeff θ = 1 ∧ ∀ γ ∈ g.support, γ ≤ θ :=
  Iff.rfl

/-- Characterization of `IsDomMonic`. -/
theorem isDomMonic_iff {g : MvPolynomial σ R} :
    IsDomMonic g ↔ ∃ θ ∈ g.support, g.coeff θ = 1 ∧ ∀ γ ∈ g.support, γ ≤ θ :=
  Iff.rfl

/-- Characterization of `IsDomMonic` via `IsGreatest`. -/
theorem isDomMonic_iff_exists_isGreatest {g : MvPolynomial σ R} :
    IsDomMonic g ↔ ∃ θ, IsGreatest (g.support : Set (σ →₀ ℕ)) θ ∧ g.coeff θ = 1 := by
  constructor
  · rintro ⟨θ, hmem, h1, hle⟩
    exact ⟨θ, ⟨hmem, hle⟩, h1⟩
  · rintro ⟨θ, ⟨hmem, hle⟩, h1⟩
    exact ⟨θ, hmem, h1, hle⟩

/-- `domLeadingExp g` lies in `g.support` when `g` is dominant-monic. -/
theorem domLeadingExp_mem_support {g : MvPolynomial σ R} (hg : IsDomMonic g) :
    domLeadingExp g ∈ g.support := by
  rw [domLeadingExp]
  split_ifs
  exact hg.choose_spec.1

/-- `g.coeff (domLeadingExp g) = 1` when `g` is dominant-monic. -/
theorem coeff_domLeadingExp {g : MvPolynomial σ R} (hg : IsDomMonic g) :
    g.coeff (domLeadingExp g) = 1 := by
  rw [domLeadingExp]
  split_ifs
  exact hg.choose_spec.2.1

/-- Every exponent in `g.support` is bounded by `domLeadingExp g` when `g` is dominant-monic. -/
theorem le_domLeadingExp {g : MvPolynomial σ R} (hg : IsDomMonic g) {γ : σ →₀ ℕ}
    (hγ : γ ∈ g.support) : γ ≤ domLeadingExp g := by
  rw [domLeadingExp]
  split_ifs
  exact hg.choose_spec.2.2 γ hγ

/-- `domLeadingExp g` is the greatest element of `g.support`. -/
theorem isGreatest_domLeadingExp {g : MvPolynomial σ R} (hg : IsDomMonic g) :
    IsGreatest (g.support : Set (σ →₀ ℕ)) (domLeadingExp g) :=
  ⟨domLeadingExp_mem_support hg, fun _ h ↦ le_domLeadingExp hg h⟩

/-- Uniqueness of the greatest exponent of `g.support`. -/
theorem eq_domLeadingExp_of_isGreatest {g : MvPolynomial σ R} (hg : IsDomMonic g)
    {θ : σ →₀ ℕ} (hθ : IsGreatest (g.support : Set (σ →₀ ℕ)) θ) :
    θ = domLeadingExp g :=
  hθ.unique (isGreatest_domLeadingExp hg)

/-- Any element of `g.support` bounding all other support elements equals `domLeadingExp g`. -/
theorem IsDomMonic.eq_domLeadingExp_of_mem {g : MvPolynomial σ R} (hg : IsDomMonic g)
    {θ : σ →₀ ℕ} (hmem : θ ∈ g.support) (hle : ∀ γ ∈ g.support, γ ≤ θ) :
    θ = domLeadingExp g :=
  eq_domLeadingExp_of_isGreatest hg ⟨hmem, hle⟩

/-- A dominant-monic polynomial is nonzero. -/
theorem IsDomMonic.ne_zero {g : MvPolynomial σ R} (hg : IsDomMonic g) : g ≠ 0 := by
  intro h0
  have := domLeadingExp_mem_support hg
  simp [h0] at this

/-- Existence of a dominant-monic polynomial implies the coefficient ring is nontrivial. -/
theorem IsDomMonic.nontrivial {g : MvPolynomial σ R} (hg : IsDomMonic g) : Nontrivial R := by
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have hmem := domLeadingExp_mem_support hg
  rw [mem_support_iff, coeff_domLeadingExp hg, h10] at hmem
  exact hmem rfl

/-- `0` is not dominant-monic. -/
theorem not_isDomMonic_zero : ¬ IsDomMonic (0 : MvPolynomial σ R) :=
  fun h ↦ h.ne_zero rfl

@[simp]
theorem isDomMonic_one_iff : IsDomMonic (1 : MvPolynomial σ R) ↔ Nontrivial R := by
  refine ⟨IsDomMonic.nontrivial, fun _ ↦ ⟨0, by simp, by simp, fun γ hγ ↦ ?_⟩⟩
  simp only [support_one, Finset.mem_singleton] at hγ
  simp [hγ]

/-- Over a nontrivial ring, `1` is dominant-monic. -/
theorem isDomMonic_one [Nontrivial R] : IsDomMonic (1 : MvPolynomial σ R) :=
  isDomMonic_one_iff.mpr inferInstance

@[simp]
theorem domLeadingExp_one [Nontrivial R] :
    domLeadingExp (1 : MvPolynomial σ R) = 0 := by
  symm
  refine isDomMonic_one.eq_domLeadingExp_of_mem (by simp) fun γ hγ ↦ ?_
  simp only [support_one, Finset.mem_singleton] at hγ
  simp [hγ]

@[simp]
theorem isDomMonic_monomial_one [Nontrivial R] (θ : σ →₀ ℕ) :
    IsDomMonic (monomial θ (1 : R)) := by
  classical
  refine ⟨θ, by simp, by simp, fun γ hγ ↦ ?_⟩
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hγ
  simp [hγ]

@[simp]
theorem domLeadingExp_monomial_one [Nontrivial R] (θ : σ →₀ ℕ) :
    domLeadingExp (monomial θ (1 : R)) = θ := by
  classical
  symm
  refine (isDomMonic_monomial_one θ).eq_domLeadingExp_of_mem (by simp) fun γ hγ ↦ ?_
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hγ
  simp [hγ]

@[simp]
theorem isDomMonic_X [Nontrivial R] (i : σ) : IsDomMonic (X i : MvPolynomial σ R) := by
  rw [X]
  exact isDomMonic_monomial_one _

@[simp]
theorem domLeadingExp_X [Nontrivial R] (i : σ) :
    domLeadingExp (X i : MvPolynomial σ R) = Finsupp.single i 1 := by
  rw [X]
  exact domLeadingExp_monomial_one _

/-- The `orderDeg` of a dominant-monic polynomial equals the sum of entries of `domLeadingExp`. -/
theorem IsDomMonic.orderDeg_eq {g : MvPolynomial σ R} (hg : IsDomMonic g) :
    orderDeg g = ((domLeadingExp g).sum fun _ e ↦ e : ℕ) := by
  classical
  rw [orderDeg_eq_coe hg.ne_zero, Nat.cast_inj]
  refine le_antisymm (Finset.sup_le fun γ hγ ↦ ?_) (le_totalDegree (domLeadingExp_mem_support hg))
  exact Finsupp.sum_le_sum_index (le_domLeadingExp hg hγ) (fun _ _ ↦ monotone_id) (by simp)

/-- The `totalDegree` of a dominant-monic polynomial equals the sum of `domLeadingExp`. -/
theorem IsDomMonic.totalDegree_eq {g : MvPolynomial σ R} (hg : IsDomMonic g) :
    g.totalDegree = (domLeadingExp g).sum fun _ e ↦ e := by
  have h := hg.orderDeg_eq
  rw [orderDeg_eq_coe hg.ne_zero, Nat.cast_inj] at h
  exact h

/-- For a dominant-monic polynomial `g`, its leading exponent with respect to any monomial order
`m` equals `domLeadingExp g`. -/
theorem IsDomMonic.monomialOrder_degree {g : MvPolynomial σ R} (hg : IsDomMonic g)
    (m : MonomialOrder σ) : m.degree g = domLeadingExp g := by
  apply m.toSyn.injective
  refine le_antisymm (m.degree_le_iff.2 fun γ hγ ↦ ?_)
    (m.le_degree (domLeadingExp_mem_support hg))
  exact m.toSyn_monotone (le_domLeadingExp hg hγ)

/-- A dominant-monic polynomial is `m.Monic` for every monomial order `m`. -/
theorem IsDomMonic.monomialOrder_monic {g : MvPolynomial σ R} (hg : IsDomMonic g)
    (m : MonomialOrder σ) : m.Monic g := by
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hg.monomialOrder_degree m,
    coeff_domLeadingExp hg]

/-- For a dominant-monic polynomial `g`, its leading coefficient with respect to any monomial order
`m` is `1`. -/
theorem IsDomMonic.monomialOrder_leadingCoeff {g : MvPolynomial σ R} (hg : IsDomMonic g)
    (m : MonomialOrder σ) : m.leadingCoeff g = 1 :=
  hg.monomialOrder_monic m

/-- Ring homomorphisms preserve dominant-monic polynomials into nontrivial rings. -/
theorem IsDomMonic.map {S : Type*} [CommSemiring S] [Nontrivial S] (φ : R →+* S)
    {g : MvPolynomial σ R} (hg : IsDomMonic g) : IsDomMonic (MvPolynomial.map φ g) := by
  have hmem : domLeadingExp g ∈ (MvPolynomial.map φ g).support := by
    rw [mem_support_iff, coeff_map, coeff_domLeadingExp hg, map_one]
    exact one_ne_zero
  refine ⟨domLeadingExp g, hmem, by rw [coeff_map, coeff_domLeadingExp hg, map_one], ?_⟩
  intro γ hγ
  exact le_domLeadingExp hg (support_map_subset φ g hγ)

/-- Ring homomorphisms preserve `domLeadingExp` of dominant-monic polynomials. -/
theorem IsDomMonic.domLeadingExp_map {S : Type*} [CommSemiring S] [Nontrivial S] (φ : R →+* S)
    {g : MvPolynomial σ R} (hg : IsDomMonic g) :
    domLeadingExp (MvPolynomial.map φ g) = domLeadingExp g := by
  symm
  refine (hg.map φ).eq_domLeadingExp_of_mem ?_ fun γ hγ ↦ ?_
  · rw [mem_support_iff, coeff_map, coeff_domLeadingExp hg, map_one]
    exact one_ne_zero
  · exact le_domLeadingExp hg (support_map_subset φ g hγ)

end IsDomMonic

section IsDomMonicRing

variable {σ R : Type*} [CommRing R]

/-- Over a nontrivial commutative ring, `X i - C c` is dominant-monic. -/
theorem isDomMonic_X_sub_C [Nontrivial R] (i : σ) (c : R) :
    IsDomMonic (X i - C c : MvPolynomial σ R) := by
  classical
  have hmem : Finsupp.single i 1 ∈ (X i - C c : MvPolynomial σ R).support := by
    rw [mem_support_iff, coeff_sub, coeff_X_same, coeff_C_of_ne_zero (by simp), sub_zero]
    exact one_ne_zero
  refine ⟨Finsupp.single i 1, hmem, ?_, fun γ hγ ↦ ?_⟩
  · rw [coeff_sub, coeff_X_same, coeff_C_of_ne_zero (by simp), sub_zero]
  · rw [sub_eq_add_neg, ← C_neg] at hγ
    rcases Finset.mem_union.mp (support_add hγ) with hX | hC
    · rw [support_X, Finset.mem_singleton] at hX
      simp [hX]
    · have h0 := support_monomial_subset (s := (0 : σ →₀ ℕ)) (a := -c) hC
      rw [Finset.mem_singleton] at h0
      simp [h0]

@[simp]
theorem domLeadingExp_X_sub_C [Nontrivial R] (i : σ) (c : R) :
    domLeadingExp (X i - C c : MvPolynomial σ R) = Finsupp.single i 1 := by
  classical
  symm
  refine (isDomMonic_X_sub_C i c).eq_domLeadingExp_of_mem ?_ fun γ hγ ↦ ?_
  · rw [mem_support_iff, coeff_sub, coeff_X_same, coeff_C_of_ne_zero (by simp), sub_zero]
    exact one_ne_zero
  · rw [sub_eq_add_neg, ← C_neg] at hγ
    rcases Finset.mem_union.mp (support_add hγ) with hX | hC
    · rw [support_X, Finset.mem_singleton] at hX
      simp [hX]
    · have h0 := support_monomial_subset (s := (0 : σ →₀ ℕ)) (a := -c) hC
      rw [Finset.mem_singleton] at h0
      simp [h0]

end IsDomMonicRing

/-! ### Dominant-monic Gröbner bases (`IsDomGrobnerBasis`) -/

section IsDomGrobnerBasis

variable {σ R : Type*} [CommSemiring R]

/-- A family `(g r | r ∈ Λ)` of dominant-monic polynomials is a (monic) Gröbner basis of an
ideal `Q` if `Set.range g ⊆ Q` and every nonzero `τ ∈ Q` has a monomial `α ∈ τ.support` divisible
by `domLeadingExp (g r)` for some `r ∈ Λ`. -/
def IsDomGrobnerBasis {Λ : Type*} (g : Λ → MvPolynomial σ R)
    (Q : Ideal (MvPolynomial σ R)) : Prop :=
  (∀ r, IsDomMonic (g r)) ∧ Set.range g ⊆ (Q : Set (MvPolynomial σ R)) ∧
    ∀ τ ∈ Q, τ ≠ 0 → ∃ α ∈ τ.support, ∃ r, domLeadingExp (g r) ≤ α

/-- Definitional unfolding of `IsDomGrobnerBasis`. -/
theorem isDomGrobnerBasis_def {Λ : Type*} (g : Λ → MvPolynomial σ R)
    (Q : Ideal (MvPolynomial σ R)) :
    IsDomGrobnerBasis g Q ↔
      (∀ r, IsDomMonic (g r)) ∧ Set.range g ⊆ (Q : Set (MvPolynomial σ R)) ∧
        ∀ τ ∈ Q, τ ≠ 0 → ∃ α ∈ τ.support, ∃ r, domLeadingExp (g r) ≤ α :=
  Iff.rfl

@[simp, grind =]
theorem isDomGrobnerBasis_iff {Λ : Type*} {g : Λ → MvPolynomial σ R}
    {Q : Ideal (MvPolynomial σ R)} :
    IsDomGrobnerBasis g Q ↔
      (∀ r, IsDomMonic (g r)) ∧ Set.range g ⊆ (Q : Set (MvPolynomial σ R)) ∧
        ∀ τ ∈ Q, τ ≠ 0 → ∃ α ∈ τ.support, ∃ r, domLeadingExp (g r) ≤ α :=
  Iff.rfl

/-- Every member of a dominant-monic Gröbner basis is dominant-monic. -/
theorem IsDomGrobnerBasis.isDomMonic {Λ : Type*} {g : Λ → MvPolynomial σ R}
    {Q : Ideal (MvPolynomial σ R)} (hg : IsDomGrobnerBasis g Q) (r : Λ) :
    IsDomMonic (g r) :=
  hg.1 r

/-- Every member of a dominant-monic Gröbner basis lies in the ideal `Q`. -/
theorem IsDomGrobnerBasis.mem_ideal {Λ : Type*} {g : Λ → MvPolynomial σ R}
    {Q : Ideal (MvPolynomial σ R)} (hg : IsDomGrobnerBasis g Q) (r : Λ) : g r ∈ Q :=
  hg.2.1 ⟨r, rfl⟩

/-- Every nonzero element of `Q` has a support exponent dominating `domLeadingExp (g r)`. -/
theorem IsDomGrobnerBasis.exists_domLeadingExp_le {Λ : Type*}
    {g : Λ → MvPolynomial σ R} {Q : Ideal (MvPolynomial σ R)} (hg : IsDomGrobnerBasis g Q)
    {τ : MvPolynomial σ R} (hτ : τ ∈ Q) (hτ0 : τ ≠ 0) :
    ∃ α ∈ τ.support, ∃ r, domLeadingExp (g r) ≤ α :=
  hg.2.2 τ hτ hτ0

end IsDomGrobnerBasis

section GroebnerBridge

/-- For a family of dominant-monic polynomials over a commutative ring, `IsDomGrobnerBasis g Q`
coincides with `m.IsGroebnerBasis (Set.range g) Q` for any monomial order `m`. -/
theorem isDomGrobnerBasis_iff_isGroebnerBasis {σ R Λ : Type*} [CommRing R]
    {g : Λ → MvPolynomial σ R} (hg : ∀ r, IsDomMonic (g r)) {Q : Ideal (MvPolynomial σ R)}
    (m : MonomialOrder σ) :
    IsDomGrobnerBasis g Q ↔ m.IsGroebnerBasis (Set.range g) Q := by
  have hunit : ∀ b ∈ Set.range g, b ≠ 0 → IsUnit (m.leadingCoeff b) := by
    rintro _ ⟨r, rfl⟩ _
    rw [(hg r).monomialOrder_leadingCoeff m]
    exact isUnit_one
  rw [isDomGrobnerBasis_iff, m.isGroebnerBasis_iff_isRemainder_zero]
  constructor
  · rintro ⟨-, hsub, hlead⟩
    refine ⟨hsub, fun f hf ↦ ?_⟩
    obtain ⟨rem, hrem⟩ := m.exists_isRemainder hunit f
    have hremQ : rem ∈ Q := by
      have hdiff : f - rem ∈ Q := Ideal.span_le.2 hsub hrem.sub_mem_span
      simpa using Q.sub_mem hf hdiff
    have hrem0 : rem = 0 := by
      by_contra hne
      obtain ⟨α, hα, r, hle⟩ := hlead rem hremQ hne
      exact hrem.not_degree_le hα ⟨r, rfl⟩ (hg r).ne_zero
        (by rwa [(hg r).monomialOrder_degree m])
    rwa [hrem0] at hrem
  · rintro ⟨hsub, hrem⟩
    refine ⟨hg, hsub, fun τ hτ hτ0 ↦ ?_⟩
    have hgb : m.IsGroebnerBasis (Set.range g) Q :=
      m.isGroebnerBasis_iff_isRemainder_zero.2 ⟨hsub, hrem⟩
    obtain ⟨b, ⟨r, rfl⟩, -, hdeg⟩ := hgb.exists_degree_le_degree hτ hτ0
    exact ⟨m.degree τ, m.degree_mem_support hτ0, r,
      (hg r).monomialOrder_degree m ▸ hdeg⟩

/-- For a family of dominant-monic polynomials in finitely many variables, `IsDomGrobnerBasis g Q`
is equivalent to `Set.range g` being a universal Gröbner basis of `Q`. -/
theorem isDomGrobnerBasis_iff_isUniversalGroebnerBasis {σ : Type*} {R Λ : Type*} [Finite σ]
    [CommRing R] {g : Λ → MvPolynomial σ R} (hg : ∀ r, IsDomMonic (g r))
    {Q : Ideal (MvPolynomial σ R)} :
    IsDomGrobnerBasis g Q ↔ MonomialOrder.IsUniversalGroebnerBasis (Set.range g) Q := by
  constructor
  · intro h m
    exact (isDomGrobnerBasis_iff_isGroebnerBasis hg m).1 h
  · intro h
    obtain ⟨m⟩ := MonomialOrder.instNonemptyOfFinite (σ := σ)
    exact (isDomGrobnerBasis_iff_isGroebnerBasis hg m).2 (h.isGroebnerBasis m)

end GroebnerBridge

/-! ### Lemma 2.1: Basic properties of dominant-monic polynomials -/

section Lemma21

variable {σ R : Type*} [CommSemiring R]

namespace IsDomMonic

/-- For a dominant-monic polynomial `g` and any `γ` maximal in `f.support`,
`(f * g).coeff (γ + domLeadingExp g) = f.coeff γ`. -/
theorem coeff_mul_add_domLeadingExp {f g : MvPolynomial σ R} (hg : IsDomMonic g)
    {γ : σ →₀ ℕ} (hγ : Maximal (· ∈ (f.support : Set (σ →₀ ℕ))) γ) :
    (f * g).coeff (γ + domLeadingExp g) = f.coeff γ := by
  classical
  rw [coeff_mul, Finset.sum_eq_single_of_mem (γ, domLeadingExp g)
    (Finset.mem_antidiagonal.2 rfl)]
  · rw [coeff_domLeadingExp hg, mul_one]
  · rintro ⟨α, β⟩ hαβ hne
    rw [Finset.mem_antidiagonal] at hαβ
    by_cases hα : α ∈ f.support
    · by_cases hβ : β ∈ g.support
      · have hβθ : β ≤ domLeadingExp g := le_domLeadingExp hg hβ
        have hγα : γ ≤ α := by
          intro i
          have hi := congrFun (congrArg DFunLike.coe hαβ) i
          have hbi := hβθ i
          simp only [Finsupp.coe_add, Pi.add_apply] at hi
          omega
        have hαγ : α = γ := (hγ.eq_of_le hα hγα).symm
        have hsum : γ + β = γ + domLeadingExp g := by simpa [hαγ] using hαβ
        have hβθ_eq : β = domLeadingExp g := add_left_cancel hsum
        exact absurd (Prod.ext hαγ hβθ_eq) hne
      · rw [notMem_support_iff.mp hβ, mul_zero]
    · rw [notMem_support_iff.mp hα, zero_mul]

/-- For a dominant-monic polynomial `g` and any polynomial `f`, the maximal exponents of `f * g`
are the maximal exponents of `f` shifted by `domLeadingExp g`. -/
theorem maximal_support_mul {f g : MvPolynomial σ R} (hg : IsDomMonic g) :
    maximalExponents ((f * g).support : Set (σ →₀ ℕ)) =
      maximalExponents (f.support : Set (σ →₀ ℕ)) + {domLeadingExp g} := by
  classical
  have hsub : ((f * g).support : Set (σ →₀ ℕ)) ⊆
      (f.support : Set (σ →₀ ℕ)) + (g.support : Set (σ →₀ ℕ)) := fun x hx ↦
    Finset.coe_add f.support g.support ▸ Finset.mem_coe.mpr (support_mul f g hx)
  have hfin : ((f.support : Set (σ →₀ ℕ)) + (g.support : Set (σ →₀ ℕ))).Finite :=
    f.support.finite_toSet.add g.support.finite_toSet
  have hadd : maximalExponents ((f.support : Set (σ →₀ ℕ)) + (g.support : Set (σ →₀ ℕ))) =
      maximalExponents (f.support : Set (σ →₀ ℕ)) + {domLeadingExp g} :=
    maximalExponents_add_of_isGreatestExponent (f.support : Set (σ →₀ ℕ))
      (isGreatestExponent_iff_isGreatest.mpr (isGreatest_domLeadingExp hg))
  have hmax : maximalExponents ((f.support : Set (σ →₀ ℕ)) + (g.support : Set (σ →₀ ℕ))) ⊆
      ((f * g).support : Set (σ →₀ ℕ)) := by
    intro x hx
    rw [hadd] at hx
    rcases hx with ⟨γ, hγ, _, rfl, rfl⟩
    rw [Finset.mem_coe, mem_support_iff, hg.coeff_mul_add_domLeadingExp
      ((mem_maximalExponents_iff.mp hγ).1 |> fun hmem ↦
        ⟨hmem, fun α hα hle ↦ ((mem_maximalExponents_iff.mp hγ).2 hα hle).le⟩)]
    exact mem_support_iff.mp (mem_maximalExponents_iff.mp hγ).1
  rw [maximalExponents_eq_of_subset_of_subset hsub hfin hmax, hadd]

/-- For a dominant-monic polynomial `g` and any polynomial `f`, the lower closure of
`(f * g).support` equals the Minkowski sum of the lower closures of `f.support` and `g.support`. -/
theorem lowerClosure_support_mul {f g : MvPolynomial σ R} (hg : IsDomMonic g) :
    (lowerClosure ((f * g).support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) =
      (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) +
        (lowerClosure (g.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by
  classical
  have hsub : ((f * g).support : Set (σ →₀ ℕ)) ⊆
      (f.support : Set (σ →₀ ℕ)) + (g.support : Set (σ →₀ ℕ)) := fun x hx ↦
    Finset.coe_add f.support g.support ▸ Finset.mem_coe.mpr (support_mul f g hx)
  have hfin : ((f.support : Set (σ →₀ ℕ)) + (g.support : Set (σ →₀ ℕ))).Finite :=
    f.support.finite_toSet.add g.support.finite_toSet
  have hadd : maximalExponents ((f.support : Set (σ →₀ ℕ)) + (g.support : Set (σ →₀ ℕ))) =
      maximalExponents (f.support : Set (σ →₀ ℕ)) + {domLeadingExp g} :=
    maximalExponents_add_of_isGreatestExponent (f.support : Set (σ →₀ ℕ))
      (isGreatestExponent_iff_isGreatest.mpr (isGreatest_domLeadingExp hg))
  have hmax : maximalExponents ((f.support : Set (σ →₀ ℕ)) + (g.support : Set (σ →₀ ℕ))) ⊆
      ((f * g).support : Set (σ →₀ ℕ)) := by
    intro x hx
    rw [hadd] at hx
    rcases hx with ⟨γ, hγ, _, rfl, rfl⟩
    rw [Finset.mem_coe, mem_support_iff, hg.coeff_mul_add_domLeadingExp
      ((mem_maximalExponents_iff.mp hγ).1 |> fun hmem ↦
        ⟨hmem, fun α hα hle ↦ ((mem_maximalExponents_iff.mp hγ).2 hα hle).le⟩)]
    exact mem_support_iff.mp (mem_maximalExponents_iff.mp hγ).1
  rw [congrArg SetLike.coe (lowerClosure_eq_of_subset_of_subset hsub hfin hmax),
    coe_lowerClosure_add]

/-- Multiplying a nonzero polynomial `f` by a dominant-monic polynomial `g` is nonzero. -/
theorem mul_ne_zero {f g : MvPolynomial σ R} (hg : IsDomMonic g) (hf : f ≠ 0) : f * g ≠ 0 := by
  classical
  obtain ⟨α, hα⟩ := support_nonempty.mpr hf
  obtain ⟨γ, _, hγmax⟩ := Set.Finite.exists_le_maximal (a := α) f.support.finite_toSet hα
  have hmem : γ + domLeadingExp g ∈ (f * g).support := by
    rw [mem_support_iff, hg.coeff_mul_add_domLeadingExp hγmax]
    exact mem_support_iff.mp hγmax.prop
  exact support_nonempty.mp ⟨_, hmem⟩

/-- For a dominant-monic polynomial `g` and any polynomial `f`,
`orderDeg (f * g) = orderDeg f + orderDeg g`. -/
theorem orderDeg_mul {f g : MvPolynomial σ R} (hg : IsDomMonic g) :
    orderDeg (f * g) = orderDeg f + orderDeg g := by
  by_cases hf : f = 0
  · simp [hf]
  have hfg : f * g ≠ 0 := hg.mul_ne_zero hf
  refine le_antisymm (orderDeg_mul_le f g) ?_
  obtain ⟨α, hα, hdeg⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
    fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
  obtain ⟨γ, hαγ, hγmax⟩ := Set.Finite.exists_le_maximal (a := α) f.support.finite_toSet hα
  have hmem : γ + domLeadingExp g ∈ (f * g).support := by
    rw [mem_support_iff, hg.coeff_mul_add_domLeadingExp hγmax]
    exact mem_support_iff.mp hγmax.prop
  have hα_le_γ : (α.sum fun _ e ↦ e) ≤ γ.sum fun _ e ↦ e := by
    classical
    exact Finsupp.sum_le_sum_index hαγ (fun _ _ ↦ monotone_id) (by simp)
  have hf_eq : f.totalDegree = γ.sum fun _ e ↦ e := by
    refine le_antisymm ?_ (le_totalDegree hγmax.prop)
    rw [totalDegree, hdeg]
    exact hα_le_γ
  rw [orderDeg_eq_coe hfg, orderDeg_eq_coe hf, hg.orderDeg_eq,
    ← Nat.cast_add, Nat.cast_le, hf_eq]
  have hle := le_totalDegree hmem
  simpa [Finsupp.sum_add_index'] using hle

/-- If `A + h.support ⊆ lowerClosure f.support` and `g` is dominant-monic, then
`A + (h * g).support ⊆ lowerClosure (f * g).support`. -/
theorem add_support_mul_subset {f g h : MvPolynomial σ R} (hg : IsDomMonic g)
    {A : Set (σ →₀ ℕ)}
    (hA : A + (h.support : Set (σ →₀ ℕ)) ⊆ (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set _)) :
    A + ((h * g).support : Set (σ →₀ ℕ)) ⊆
      (lowerClosure ((f * g).support : Set (σ →₀ ℕ)) : Set _) := by
  classical
  rw [hg.lowerClosure_support_mul]
  rintro x ⟨a, ha, y, hy, rfl⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul h g hy)
  change a + (b + c) ∈ _
  rw [← add_assoc]
  exact Set.add_mem_add (hA (Set.add_mem_add ha hb)) (subset_lowerClosure hc)

end IsDomMonic

/-- The product of two dominant-monic polynomials is dominant-monic. -/
theorem isDomMonic_mul {f g : MvPolynomial σ R} (hf : IsDomMonic f) (hg : IsDomMonic g) :
    IsDomMonic (f * g) := by
  classical
  have h1 : Nontrivial R := hf.nontrivial
  have hfmax : Maximal (· ∈ (f.support : Set (σ →₀ ℕ))) (domLeadingExp f) :=
    ⟨domLeadingExp_mem_support hf, fun _ hγ hle ↦ (le_antisymm (le_domLeadingExp hf hγ) hle).le⟩
  have hcoeff : (f * g).coeff (domLeadingExp f + domLeadingExp g) = 1 := by
    rw [hg.coeff_mul_add_domLeadingExp hfmax, coeff_domLeadingExp hf]
  refine ⟨domLeadingExp f + domLeadingExp g,
    mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero), hcoeff, fun γ hγ ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hγ)
  exact add_le_add (le_domLeadingExp hf ha) (le_domLeadingExp hg hb)

/-- `domLeadingExp` is additive under multiplication of dominant-monic polynomials. -/
theorem domLeadingExp_mul {f g : MvPolynomial σ R} (hf : IsDomMonic f) (hg : IsDomMonic g) :
    domLeadingExp (f * g) = domLeadingExp f + domLeadingExp g := by
  classical
  have h1 : Nontrivial R := hf.nontrivial
  have hfmax : Maximal (· ∈ (f.support : Set (σ →₀ ℕ))) (domLeadingExp f) :=
    ⟨domLeadingExp_mem_support hf, fun _ hγ hle ↦ (le_antisymm (le_domLeadingExp hf hγ) hle).le⟩
  symm
  refine (isDomMonic_mul hf hg).eq_domLeadingExp_of_mem ?_ fun γ hγ ↦ ?_
  · rw [mem_support_iff, hg.coeff_mul_add_domLeadingExp hfmax, coeff_domLeadingExp hf]
    exact one_ne_zero
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hγ)
    exact add_le_add (le_domLeadingExp hf ha) (le_domLeadingExp hg hb)

/-- A finite product of dominant-monic polynomials over a nontrivial ring is dominant-monic. -/
theorem isDomMonic_prod [Nontrivial R] {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (hf : ∀ i ∈ s, IsDomMonic (f i)) : IsDomMonic (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isDomMonic_one
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    exact isDomMonic_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `domLeadingExp` of a finite product of dominant-monic polynomials is the sum of
`domLeadingExp`s. -/
theorem domLeadingExp_prod [Nontrivial R] {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (hf : ∀ i ∈ s, IsDomMonic (f i)) :
    domLeadingExp (∏ i ∈ s, f i) = ∑ i ∈ s, domLeadingExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has,
      domLeadingExp_mul (hf a (Finset.mem_insert_self a s))
        (isDomMonic_prod s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- A power of a dominant-monic polynomial over a nontrivial ring is dominant-monic. -/
theorem isDomMonic_pow [Nontrivial R] {f : MvPolynomial σ R} (hf : IsDomMonic f) (n : ℕ) :
    IsDomMonic (f ^ n) := by
  simpa using isDomMonic_prod (Finset.range n) (fun _ ↦ f) (fun _ _ ↦ hf)

/-- `domLeadingExp (f ^ n) = n • domLeadingExp f` for dominant-monic `f`. -/
theorem domLeadingExp_pow [Nontrivial R] {f : MvPolynomial σ R} (hf : IsDomMonic f) (n : ℕ) :
    domLeadingExp (f ^ n) = n • domLeadingExp f := by
  simpa using domLeadingExp_prod (Finset.range n) (fun _ ↦ f) (fun _ _ ↦ hf)

end Lemma21

/-! ### Division quotient `monicQuot` -/

section MonicQuot

variable {σ R : Type*}

/-- A chosen quotient polynomial `q` satisfying `q * h = g` when `h ∣ g`, and `0` otherwise. -/
noncomputable def monicQuot [CommSemiring R] (g h : MvPolynomial σ R) : MvPolynomial σ R := by
  classical
  exact if hdvd : h ∣ g then hdvd.choose else 0

/-- Right-multiplication identity for `monicQuot`. -/
theorem monicQuot_mul [CommSemiring R] {g h : MvPolynomial σ R} (hdvd : h ∣ g) :
    monicQuot g h * h = g := by
  classical
  rw [monicQuot]
  split_ifs
  rw [mul_comm]
  exact hdvd.choose_spec.symm

/-- Left-multiplication identity for `monicQuot`. -/
theorem mul_monicQuot [CommSemiring R] {g h : MvPolynomial σ R} (hdvd : h ∣ g) :
    h * monicQuot g h = g := by
  rw [mul_comm, monicQuot_mul hdvd]

/-- `monicQuot` vanishes when `h` does not divide `g`. -/
theorem monicQuot_of_not_dvd [CommSemiring R] {g h : MvPolynomial σ R} (hdvd : ¬ h ∣ g) :
    monicQuot g h = 0 := by
  classical
  rw [monicQuot]
  split_ifs
  rfl

/-- Dominant-monic polynomials cancel on the right over any commutative ring. -/
theorem IsDomMonic.mul_right_cancel [CommRing R] {f₁ f₂ h : MvPolynomial σ R} (hh : IsDomMonic h)
    (heq : f₁ * h = f₂ * h) : f₁ = f₂ := by
  rw [← sub_eq_zero]
  by_contra hne
  have hmul : (f₁ - f₂) * h = 0 := by rw [sub_mul, heq, sub_self]
  exact hh.mul_ne_zero hne hmul

/-- Uniqueness of division quotient by a dominant-monic polynomial. -/
theorem eq_monicQuot_of_mul_eq [CommRing R] {g h q : MvPolynomial σ R} (hh : IsDomMonic h)
    (hq : q * h = g) : q = monicQuot g h :=
  hh.mul_right_cancel (hq.trans (monicQuot_mul ⟨q, by rw [mul_comm, hq]⟩).symm)

/-- The division quotient `monicQuot g h` of dominant-monic polynomials with `h ∣ g` is
dominant-monic. -/
theorem isDomMonic_monicQuot [CommSemiring R] {g h : MvPolynomial σ R} (hg : IsDomMonic g)
    (hh : IsDomMonic h) (hdvd : h ∣ g) : IsDomMonic (monicQuot g h) := by
  classical
  set q := monicQuot g h
  have hqh : q * h = g := monicQuot_mul hdvd
  have hq0 : q ≠ 0 := by
    intro h0
    have : g = 0 := by rw [← hqh, h0, zero_mul]
    exact hg.ne_zero this
  obtain ⟨α, hα⟩ := support_nonempty.mpr hq0
  obtain ⟨γ, _, hγmax⟩ := Set.Finite.exists_le_maximal (a := α) q.support.finite_toSet hα
  have hmax_eq : ∀ γ : σ →₀ ℕ, Maximal (· ∈ (q.support : Set (σ →₀ ℕ))) γ →
      γ + domLeadingExp h = domLeadingExp g := by
    intro γ hγ
    have hγmem : γ + domLeadingExp h ∈ g.support := by
      rw [← hqh, mem_support_iff, hh.coeff_mul_add_domLeadingExp hγ]
      exact mem_support_iff.mp hγ.prop
    have hγmax' : γ + domLeadingExp h ∈ maximalExponents (g.support : Set (σ →₀ ℕ)) := by
      rw [← hqh, hh.maximal_support_mul]
      exact Set.add_mem_add
        (mem_maximalExponents_iff.mpr ⟨hγ.1, fun α hα hle ↦ (hγ.eq_of_le hα hle).symm⟩) rfl
    exact ((mem_maximalExponents_iff.mp hγmax').2 (domLeadingExp_mem_support hg)
      (le_domLeadingExp hg hγmem)).symm
  have hγ_coeff : q.coeff γ = 1 := by
    have h := hh.coeff_mul_add_domLeadingExp hγmax
    rw [hqh, hmax_eq γ hγmax, coeff_domLeadingExp hg] at h
    exact h.symm
  refine ⟨γ, hγmax.prop, hγ_coeff, fun δ hδ ↦ ?_⟩
  obtain ⟨δ', hδδ', hδ'max⟩ := Set.Finite.exists_le_maximal (a := δ) q.support.finite_toSet hδ
  have hδ'γ : δ' = γ := by
    have heq : δ' + domLeadingExp h = γ + domLeadingExp h :=
      (hmax_eq δ' hδ'max).trans (hmax_eq γ hγmax).symm
    exact add_right_cancel heq
  exact hδδ'.trans_eq hδ'γ

/-- `domLeadingExp (monicQuot g h) + domLeadingExp h = domLeadingExp g`. -/
theorem domLeadingExp_add_domLeadingExp_monicQuot [CommSemiring R] {g h : MvPolynomial σ R}
    (hg : IsDomMonic g) (hh : IsDomMonic h) (hdvd : h ∣ g) :
    domLeadingExp (monicQuot g h) + domLeadingExp h = domLeadingExp g := by
  rw [← domLeadingExp_mul (isDomMonic_monicQuot hg hh hdvd) hh, monicQuot_mul hdvd]

/-- If `g` and `h` only involve the variable `k` and `h` is dominant-monic with `h ∣ g`,
then `monicQuot g h` also only involves the variable `k`. -/
theorem vars_monicQuot_subset [CommRing R] {g h : MvPolynomial σ R}
    (hh : IsDomMonic h) (hdvd : h ∣ g) {k : σ}
    (hgv : (g.vars : Set σ) ⊆ {k}) (hhv : (h.vars : Set σ) ⊆ {k}) :
    ((monicQuot g h).vars : Set σ) ⊆ {k} := by
  classical
  have hqh : monicQuot g h * h = g := monicQuot_mul hdvd
  let q := monicQuot g h
  let φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
    aeval (fun i ↦ if i = k then X i else 0)
  have hq' : φ q * h = g := by
    have hφg : φ g = g := aeval_ite_mem_eq_self g (s := {k}) hgv
    have hφh : φ h = h := aeval_ite_mem_eq_self h (s := {k}) hhv
    rw [← hφh, ← map_mul, hqh, hφg]
  have hqq' : q = φ q := (eq_monicQuot_of_mul_eq hh hq').symm
  rw [show monicQuot g h = φ q from hqq']
  intro i hi
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hi
  obtain ⟨d, hd, hid⟩ := hi
  have hd' := aeval_ite_mem_eq q {k}
  change d ∈ (φ q).support at hd
  rw [show φ q = ∑ x ∈ q.support, if (x.support : Set σ) ⊆ {k} then monomial x (q.coeff x) else 0
    from hd'] at hd
  obtain ⟨x, _, hdx⟩ := Finset.mem_biUnion.mp (support_sum hd)
  split_ifs at hdx with hxk
  · rw [support_monomial] at hdx
    split_ifs at hdx with hcx
    · simp at hdx
    · rw [Finset.mem_singleton] at hdx
      subst hdx
      exact hxk (Finset.mem_coe.mpr hid)
  · simp at hdx

end MonicQuot

end Papers.arxiv_2304_07701
