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

public import Papers.arxiv_2302_05813.Lifting
public import Papers.arxiv_2302_05813.ResultantInvariance
public import TauCeti.RingTheory.Polynomial.IrreducibleBasis.Basic

import TauCeti.Geometry.RealAlgebraic.Projection.Lazard.Lifting
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.IrreducibleBasis
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Product
import TauCeti.RingTheory.MvPolynomial.Discriminant.Lazard

/-!
# Lazard Delineation Combinators and Brown–McCallum Main Lifting (Theorem 3)

This module provides reusable `LazardDelineation` combinators and proves **Theorem 3**
(`thm:BM_main_thm`, `main.tex:627-649`, cf. Nair 2021 Theorem 25) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Delineation combinators**: singleton/subsingleton lifting (`lazardDelineation_singleton`,
  `nonempty_lazardDelineation_subsingleton`), subfamily reindexing (`lazardDelineation_reindex`,
  `lazardDelineation_single`), resultant-driven section separation
  (`sections_eq_or_disjoint_of_resultant`), and gluing over connected sets
  (`nonempty_lazardDelineation_merge`).
* **Brown–McCallum lifting**: `brownMcCallum_basis_delineable`, `brownMcCallum_family_delineable`,
  and **Theorem 3** (`brownMcCallum_main_lifting`), splitting an irreducible basis into nullifying
  (`T(b) = ⊥`, handled by `TauCeti`'s Lazard lifting) and non-nullifying (`T(b) = some N`, handled
  by Theorem 1) subfamilies and gluing them via `lazardResidue_isRoot_const_on_section`.
* **Counterexample to literal "and sectors" wording** (`brownMcCallum_main_sector_counterexample`):
  exhibits `f₁(x, y) = y`, `f₂(x, y) = y - 1` on `S = ℝ`, showing that `f₂` is not lex-least
  invariant on the upper sector `{y > 0}` of `f₁` (whereas it is lex-least invariant on every
  section of `f₁` and on every section and sector of the joint stack of `{f₁, f₂}`).

## Main results

* `lazardDelineation_singleton`, `lazardDelineation_reindex`, `lazardDelineation_single`,
  `sections_eq_or_disjoint_of_resultant`, `nonempty_lazardDelineation_merge`: delineation tools.
* `brownMcCallum_basis_delineable`, `brownMcCallum_family_delineable`: full Brown–McCallum lifting.
* `brownMcCallum_main_lifting`: Theorem 3 (`thm:BM_main_thm`).
* `brownMcCallum_main_sector_counterexample`: counterexample to the literal "and sectors" wording.
-/

public section

open Filter Polynomial Real Set TauCeti Topology

namespace Papers.arxiv_2302_05813

/-! ### Part 1: Lazard Delineation Combinators -/

section DelineationCombinators

variable {n : ℕ}

/-- Over a singleton base `{α}`, any finite family of polynomials admits a `LazardDelineation`
whose sections are the distinct real roots of the nonzero Lazard residues `f_α`. -/
noncomputable def lazardDelineation_singleton {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin (n + 1)) ℝ) (α : Fin n → ℝ) :
    LazardDelineation F {α} := by
  classical
  let R : Finset ℝ := Finset.univ.biUnion fun k ↦
    if F k = 0 then ∅ else (lazardResidue (F k) α).roots.toFinset
  let e : Fin R.card ↪o ℝ := R.orderEmbOfFin rfl
  have hmem_R (t : ℝ) : t ∈ R ↔ ∃ k, F k ≠ 0 ∧ (lazardResidue (F k) α).IsRoot t := by
    simp only [R, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine exists_congr fun k ↦ ?_
    by_cases hk : F k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, Multiset.mem_toFinset,
        Polynomial.mem_roots (lazardResidue_ne_zero hk α), Polynomial.IsRoot.def, ne_eq,
        not_false_eq_true, true_and]
  exact
    { nonempty := Set.singleton_nonempty α
      count := R.card
      root := fun i _ ↦ e i
      continuous_root := fun _ ↦ continuous_const
      strictMono_root := fun _ ↦ e.strictMono
      exponent := fun k ↦ lexLeastSemiVal (F k) α
      lazardExponent_eq := fun k x ↦ by
        have hx : x.1 = α := Set.mem_singleton_iff.mp x.2
        rw [hx, lexLeastSemiVal_eq, toMvPolyPoly_eq]
      multiplicity := fun k i ↦
        if F k = 0 then 0 else (lazardResidue (F k) α).rootMultiplicity (e i)
      rootMultiplicity_root := fun k i x ↦ by
        have hx : x.1 = α := Set.mem_singleton_iff.mp x.2
        rw [hx, ← toMvPolyPoly_eq, ← lazardResidue_eq]
        by_cases hk : F k = 0
        · simp [hk, lazardResidue_eq, toMvPolyPoly_eq]
        · simp [hk]
      exists_root_eq := fun k x hk t ht ↦ by
        have hx : x.1 = α := Set.mem_singleton_iff.mp x.2
        rw [hx, ← toMvPolyPoly_eq, ← lazardResidue_eq] at ht
        have htR : t ∈ (R : Set ℝ) := Finset.mem_coe.mpr ((hmem_R t).mpr ⟨k, hk, ht⟩)
        rw [← Finset.range_orderEmbOfFin R rfl] at htR
        obtain ⟨i, hi⟩ := htR
        exact ⟨i, hi⟩
      exists_multiplicity_pos := fun i ↦ by
        have hiR : e i ∈ R := Finset.orderEmbOfFin_mem R rfl i
        obtain ⟨k, hk, hroot⟩ := (hmem_R (e i)).mp hiR
        refine ⟨k, ?_⟩
        simp only [hk, ↓reduceIte]
        exact (Polynomial.rootMultiplicity_pos (lazardResidue_ne_zero hk α)).mpr hroot }

/-- Over any nonempty subsingleton base `S`, any finite family admits a `LazardDelineation`. -/
theorem nonempty_lazardDelineation_subsingleton {ι : Type*} [Finite ι]
    (F : ι → MvPolynomial (Fin (n + 1)) ℝ) {S : Set (Fin n → ℝ)}
    (hne : S.Nonempty) (hsub : S.Subsingleton) :
    Nonempty (LazardDelineation F S) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨α, hα⟩ := hne
  have hS : S = {α} := hsub.eq_singleton_of_mem hα
  rw [hS]
  exact ⟨lazardDelineation_singleton F α⟩

/-- Reindexing a `LazardDelineation` along a map `g : ι' → ι` yields a `LazardDelineation` of the
pulled-back family `F ∘ g`, keeping only the sections that carry a positive multiplicity for some
member of `F ∘ g`. -/
noncomputable def lazardDelineation_reindex {ι ι' : Type*}
    {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (D : LazardDelineation F S) (g : ι' → ι) :
    LazardDelineation (F ∘ g) S := by
  classical
  let I : Finset (Fin D.count) := Finset.univ.filter fun i ↦ ∃ k', 0 < D.multiplicity (g k') i
  let e : Fin I.card ↪o Fin D.count := I.orderEmbOfFin rfl
  exact
    { nonempty := D.nonempty
      count := I.card
      root := fun j x ↦ D.root (e j) x
      continuous_root := fun j ↦ D.continuous_root (e j)
      strictMono_root := fun x i j hij ↦ D.strictMono_root x (e.strictMono hij)
      exponent := fun k' ↦ D.exponent (g k')
      lazardExponent_eq := fun k' x ↦ D.lazardExponent_eq (g k') x
      multiplicity := fun k' j ↦ D.multiplicity (g k') (e j)
      rootMultiplicity_root := fun k' j x ↦ D.rootMultiplicity_root (g k') (e j) x
      exists_root_eq := fun k' x hne t ht ↦ by
        obtain ⟨i, hi, hpos⟩ := (D.isRoot_iff (k := g k') hne x t).mp ht
        have hiI : i ∈ (I : Set (Fin D.count)) :=
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨k', hpos⟩⟩)
        rw [← Finset.range_orderEmbOfFin I rfl] at hiI
        obtain ⟨j, hj⟩ := hiI
        exact ⟨j, by rw [hj, hi]⟩
      exists_multiplicity_pos := fun j ↦
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I rfl j)).2 }

/-- Every section of a reindexed delineation `lazardDelineation_reindex D g` is equal to one of the
sections of the ambient delineation `D`. -/
theorem exists_root_eq_of_reindex {ι ι' : Type*}
    {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (D : LazardDelineation F S) (g : ι' → ι) (j : Fin (lazardDelineation_reindex D g).count) :
    ∃ i : Fin D.count, ∀ x : S, (lazardDelineation_reindex D g).root j x = D.root i x := by
  classical
  let I : Finset (Fin D.count) := Finset.univ.filter fun i ↦ ∃ k', 0 < D.multiplicity (g k') i
  exact ⟨I.orderEmbOfFin rfl j, fun _ ↦ rfl⟩

/-- Restricting a multi-polynomial `LazardDelineation` `D` to a single member `F k`. -/
noncomputable def lazardDelineation_single {ι : Type*}
    {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (D : LazardDelineation F S) (k : ι) :
    LazardDelineation (fun _ : Unit ↦ F k) S :=
  lazardDelineation_reindex D (fun _ : Unit ↦ k)

/-- Every section of `lazardDelineation_single D k` is equal to some section of `D`. -/
theorem exists_root_eq_of_single {ι : Type*}
    {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (D : LazardDelineation F S) (k : ι) (j : Fin (lazardDelineation_single D k).count) :
    ∃ i : Fin D.count, ∀ x : S, (lazardDelineation_single D k).root j x = D.root i x :=
  exists_root_eq_of_reindex D (fun _ : Unit ↦ k) j

/-- Every section of `D` on which `F k` has positive multiplicity appears as a section of
`lazardDelineation_single D k`. -/
theorem exists_single_root_eq_of_pos {ι : Type*}
    {F : ι → MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (D : LazardDelineation F S) {k : ι} {i : Fin D.count} (hpos : 0 < D.multiplicity k i) :
    ∃ j : Fin (lazardDelineation_single D k).count,
      ∀ x : S, (lazardDelineation_single D k).root j x = D.root i x := by
  classical
  let Dk := lazardDelineation_single D k
  obtain ⟨x₀, hx₀⟩ := D.nonempty
  have hroot := (D.multiplicity_pos_iff (k := k) (i := i) ⟨x₀, hx₀⟩).mp hpos
  obtain ⟨j, hj⟩ := Dk.exists_root_eq () ⟨x₀, hx₀⟩ hroot.1 (D.root i ⟨x₀, hx₀⟩) hroot.2
  obtain ⟨i', hi'⟩ := exists_root_eq_of_single D k j
  have heq : i' = i := (D.strictMono_root ⟨x₀, hx₀⟩).injective (by rw [← hi' ⟨x₀, hx₀⟩, hj])
  exact ⟨j, fun x ↦ (hi' x).trans (by rw [heq])⟩

/-- If `f₁` has no curtain on connected `S`, `f₂ ≠ 0`, `res(f₁, f₂) ≠ 0` is lex-least invariant on
`S`, and both `f₁` and `f₂` admit `LazardDelineation`s on `S`, then any section of `f₁` and any
section of `f₂` are either identical everywhere on `S` or disjoint everywhere on `S`. -/
theorem sections_eq_or_disjoint_of_resultant
    {f₁ f₂ : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (hconn : IsPreconnected S)
    (D₁ : LazardDelineation (fun _ : Unit ↦ f₁) S)
    (D₂ : LazardDelineation (fun _ : Unit ↦ f₂) S)
    (hno₁ : ¬ HasCurtainAt f₁ S) (hf₂ : f₂ ≠ 0)
    (hres_ne : (toPolyLast f₁).resultant (toPolyLast f₂) ≠ 0)
    (hres_inv : IsLexLeastInvariant ((toPolyLast f₁).resultant (toPolyLast f₂)) S)
    (i : Fin D₁.count) (j : Fin D₂.count) :
    (∀ x : S, D₁.root i x = D₂.root j x) ∨ (∀ x : S, D₁.root i x ≠ D₂.root j x) := by
  by_cases hhit : ∃ x₀ : S, D₁.root i x₀ = D₂.root j x₀
  · left
    obtain ⟨x₀, hx₀⟩ := hhit
    have hsemi : ∀ x y : S, lexLeastSemiVal f₂ x.1 = lexLeastSemiVal f₂ y.1 := fun x y ↦ by
      rw [lexLeastSemiVal_eq, lexLeastSemiVal_eq, toMvPolyPoly_eq,
        D₂.lazardExponent_eq () x, D₂.lazardExponent_eq () y]
    have hroot₀ : (lazardResidue f₂ x₀.1).IsRoot (D₁.root i x₀) := by
      rw [hx₀]
      obtain ⟨_, hpos⟩ := D₂.exists_multiplicity_pos j
      have h := (D₂.multiplicity_pos_iff (k := ()) (i := j) x₀).mp hpos
      simpa only [lazardResidue_eq, toMvPolyPoly_eq] using h.2
    have hroot_all : ∀ x : S, (lazardResidue f₂ x.1).IsRoot (D₁.root i x) := fun x ↦
      (lazardResidue_isRoot_const_on_section hconn D₁ hno₁ hf₂ hsemi hres_ne hres_inv i x x₀).mpr
        hroot₀
    have hex_all : ∀ x : S, ∃ k : Fin D₂.count, D₁.root i x = D₂.root k x := fun x ↦ by
      have hr : ((MvPolynomial.optionEquivRight ℝ (Fin n)
          (MvPolynomial.rename finSuccEquivLast f₂)).lazardEval (Polynomial.C ∘ x.1)).IsRoot
            (D₁.root i x) := by
        simpa only [← toMvPolyPoly_eq, ← lazardResidue_eq] using hroot_all x
      obtain ⟨k, hk⟩ := D₂.exists_root_eq () x hf₂ (D₁.root i x) hr
      exact ⟨k, hk.symm⟩
    let U : Set S := {x : S | D₁.root i x = D₂.root j x}
    have hU_closed : IsClosed U := isClosed_eq (D₁.continuous_root i) (D₂.continuous_root j)
    have hUc_closed : IsClosed Uᶜ := by
      have hUc_eq : Uᶜ = ⋃ k ∈ (Finset.univ.erase j : Finset (Fin D₂.count)),
          {x : S | D₁.root i x = D₂.root k x} := by
        ext x
        simp only [mem_compl_iff, mem_ofPred_eq, U, mem_iUnion, Finset.mem_erase,
          Finset.mem_univ, and_true]
        constructor
        · intro hne
          obtain ⟨k, hk⟩ := hex_all x
          refine ⟨k, ?_, hk⟩
          rintro rfl
          exact hne hk
        · rintro ⟨k, hkj, hk⟩ heq
          exact hkj ((D₂.strictMono_root x).injective (hk.symm.trans heq))
      rw [hUc_eq]
      exact (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦
        isClosed_eq (D₁.continuous_root i) (D₂.continuous_root k)
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconn
    have hU_clopen : IsClopen U := ⟨hU_closed, isClosed_compl_iff.mp hUc_closed⟩
    rcases isClopen_iff.mp hU_clopen with hemp | huniv
    · exfalso
      have : x₀ ∈ U := hx₀
      rw [hemp] at this
      exact this
    · intro x
      have : x ∈ U := by rw [huniv]; trivial
      exact this
  · right
    push Not at hhit
    exact hhit

/-- Auxiliary order preservation on connected sets: two continuous real functions on a connected
space that never cross preserve their strict order at every point. -/
private theorem continuous_lt_of_ne_of_lt {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hne : ∀ x, f x ≠ g x) {x₀ : X} (hlt : f x₀ < g x₀) (x : X) :
    f x < g x := by
  let U : Set X := {y : X | f y < g y}
  let V : Set X := {y : X | g y < f y}
  have hU_open : IsOpen U := isOpen_lt hf hg
  have hV_open : IsOpen V := isOpen_lt hg hf
  have hcompl : Uᶜ = V := by
    ext y
    simp only [mem_compl_iff, mem_ofPred_eq, U, V, not_lt]
    exact ⟨fun h ↦ lt_of_le_of_ne h (hne y).symm, le_of_lt⟩
  have hU_clopen : IsClopen U := ⟨isOpen_compl_iff.mp (hcompl ▸ hV_open), hU_open⟩
  rcases isClopen_iff.mp hU_clopen with hemp | huniv
  · exfalso
    have : x₀ ∈ U := hlt
    rw [hemp] at this
    exact this
  · have : x ∈ U := by rw [huniv]; trivial
    exact this

/-- Gluing two `LazardDelineation`s over a connected base `S` whose sections are pairwise identical
or disjoint into a single common `LazardDelineation` of `Sum.elim F₁ F₂`. -/
theorem nonempty_lazardDelineation_merge {ι₁ ι₂ : Type*}
    {F₁ : ι₁ → MvPolynomial (Fin (n + 1)) ℝ} {F₂ : ι₂ → MvPolynomial (Fin (n + 1)) ℝ}
    {S : Set (Fin n → ℝ)} (hconn : IsPreconnected S)
    (D₁ : LazardDelineation F₁ S) (D₂ : LazardDelineation F₂ S)
    (hcompat : ∀ (i : Fin D₁.count) (j : Fin D₂.count),
      (∀ x : S, D₁.root i x = D₂.root j x) ∨ (∀ x : S, D₁.root i x ≠ D₂.root j x)) :
    Nonempty (LazardDelineation (Sum.elim F₁ F₂) S) := by
  classical
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconn
  obtain ⟨α₀, hα₀⟩ := D₁.nonempty
  let x₀ : S := ⟨α₀, hα₀⟩
  let pool : Fin D₁.count ⊕ Fin D₂.count → S → ℝ := Sum.elim D₁.root D₂.root
  have hpool_cont (p : Fin D₁.count ⊕ Fin D₂.count) : Continuous (pool p) := by
    cases p with
    | inl i => exact D₁.continuous_root i
    | inr j => exact D₂.continuous_root j
  have hpool_compat (p q : Fin D₁.count ⊕ Fin D₂.count) :
      (∀ x : S, pool p x = pool q x) ∨ (∀ x : S, pool p x ≠ pool q x) := by
    cases p with
    | inl i =>
      cases q with
      | inl i' =>
        by_cases h : i = i'
        · exact Or.inl fun _ ↦ by rw [h]
        · exact Or.inr fun x heq ↦ h ((D₁.strictMono_root x).injective heq)
      | inr j => exact hcompat i j
    | inr j =>
      cases q with
      | inl i =>
        rcases hcompat i j with heq | hne
        · exact Or.inl fun x ↦ (heq x).symm
        · exact Or.inr fun x h ↦ hne x h.symm
      | inr j' =>
        by_cases h : j = j'
        · exact Or.inl fun _ ↦ by rw [h]
        · exact Or.inr fun x heq ↦ h ((D₂.strictMono_root x).injective heq)
  let R₀ : Finset ℝ := Finset.univ.image fun p : Fin D₁.count ⊕ Fin D₂.count ↦ pool p x₀
  let e : Fin R₀.card ↪o ℝ := R₀.orderEmbOfFin rfl
  have hex_rep (m : Fin R₀.card) : ∃ p : Fin D₁.count ⊕ Fin D₂.count, pool p x₀ = e m := by
    have hm : e m ∈ R₀ := Finset.orderEmbOfFin_mem R₀ rfl m
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hm
    exact ⟨p, hp⟩
  let rep : Fin R₀.card → Fin D₁.count ⊕ Fin D₂.count := fun m ↦ (hex_rep m).choose
  have hrep_at (m : Fin R₀.card) : pool (rep m) x₀ = e m := (hex_rep m).choose_spec
  let ρ : Fin R₀.card → S → ℝ := fun m x ↦ pool (rep m) x
  have hρ_strictMono (x : S) : StrictMono fun m ↦ ρ m x := by
    intro m₁ m₂ hm
    have hlt₀ : pool (rep m₁) x₀ < pool (rep m₂) x₀ := by
      rw [hrep_at, hrep_at]
      exact e.strictMono hm
    have hne_all : ∀ y : S, pool (rep m₁) y ≠ pool (rep m₂) y :=
      (hpool_compat (rep m₁) (rep m₂)).resolve_left fun heq ↦ ne_of_lt hlt₀ (heq x₀)
    exact continuous_lt_of_ne_of_lt (hpool_cont _) (hpool_cont _) hne_all hlt₀ x
  have hpool_eq_ρ (p : Fin D₁.count ⊕ Fin D₂.count) :
      ∃ m : Fin R₀.card, ∀ x : S, pool p x = ρ m x := by
    have hpR : pool p x₀ ∈ (R₀ : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    rw [← Finset.range_orderEmbOfFin R₀ rfl] at hpR
    obtain ⟨m, hm⟩ := hpR
    refine ⟨m, ?_⟩
    exact (hpool_compat p (rep m)).resolve_right fun hne ↦ hne x₀ (hm.symm.trans (hrep_at m).symm)
  let mult : ι₁ ⊕ ι₂ → Fin R₀.card → ℕ := fun k m ↦
    match k with
    | Sum.inl k₁ =>
      if h : ∃ i : Fin D₁.count, ∀ x : S, D₁.root i x = ρ m x then
        D₁.multiplicity k₁ h.choose
      else 0
    | Sum.inr k₂ =>
      if h : ∃ j : Fin D₂.count, ∀ x : S, D₂.root j x = ρ m x then
        D₂.multiplicity k₂ h.choose
      else 0
  refine ⟨{
    nonempty := D₁.nonempty
    count := R₀.card
    root := ρ
    continuous_root := fun m ↦ hpool_cont (rep m)
    strictMono_root := hρ_strictMono
    exponent := Sum.elim D₁.exponent D₂.exponent
    lazardExponent_eq := fun k x ↦ by
      cases k with
      | inl k₁ => exact D₁.lazardExponent_eq k₁ x
      | inr k₂ => exact D₂.lazardExponent_eq k₂ x
    multiplicity := mult
    rootMultiplicity_root := fun k m x ↦ by
      cases k with
      | inl k₁ =>
        dsimp only [Sum.elim_inl, mult]
        split_ifs with h
        · rw [← h.choose_spec x]
          exact D₁.rootMultiplicity_root k₁ h.choose x
        · by_cases hk0 : F₁ k₁ = 0
          · simp [hk0]
          · refine Polynomial.rootMultiplicity_eq_zero ?_
            intro hroot
            obtain ⟨i, hi⟩ := D₁.exists_root_eq k₁ x hk0 (ρ m x) hroot
            apply h
            refine ⟨i, (hpool_compat (Sum.inl i) (rep m)).resolve_right fun hne ↦ hne x hi⟩
      | inr k₂ =>
        dsimp only [Sum.elim_inr, mult]
        split_ifs with h
        · rw [← h.choose_spec x]
          exact D₂.rootMultiplicity_root k₂ h.choose x
        · by_cases hk0 : F₂ k₂ = 0
          · simp [hk0]
          · refine Polynomial.rootMultiplicity_eq_zero ?_
            intro hroot
            obtain ⟨j, hj⟩ := D₂.exists_root_eq k₂ x hk0 (ρ m x) hroot
            apply h
            refine ⟨j, (hpool_compat (Sum.inr j) (rep m)).resolve_right fun hne ↦ hne x hj⟩
    exists_root_eq := fun k x hne t ht ↦ by
      cases k with
      | inl k₁ =>
        obtain ⟨i, hi⟩ := D₁.exists_root_eq k₁ x hne t ht
        obtain ⟨m, hm⟩ := hpool_eq_ρ (Sum.inl i)
        exact ⟨m, (hm x).symm.trans hi⟩
      | inr k₂ =>
        obtain ⟨j, hj⟩ := D₂.exists_root_eq k₂ x hne t ht
        obtain ⟨m, hm⟩ := hpool_eq_ρ (Sum.inr j)
        exact ⟨m, (hm x).symm.trans hj⟩
    exists_multiplicity_pos := fun m ↦ by
      cases hrep : rep m with
      | inl i =>
        obtain ⟨k₁, hk₁⟩ := D₁.exists_multiplicity_pos i
        refine ⟨Sum.inl k₁, ?_⟩
        have hex : ∃ i' : Fin D₁.count, ∀ x : S, D₁.root i' x = ρ m x :=
          ⟨i, fun x ↦ by simp [ρ, pool, hrep]⟩
        simp only [mult, hex, ↓reduceDIte]
        have hi_eq : hex.choose = i := (D₁.strictMono_root x₀).injective
          ((hex.choose_spec x₀).trans (by simp [ρ, pool, hrep]))
        rwa [hi_eq]
      | inr j =>
        obtain ⟨k₂, hk₂⟩ := D₂.exists_multiplicity_pos j
        refine ⟨Sum.inr k₂, ?_⟩
        have hex : ∃ j' : Fin D₂.count, ∀ x : S, D₂.root j' x = ρ m x :=
          ⟨j, fun x ↦ by simp [ρ, pool, hrep]⟩
        simp only [mult, hex, ↓reduceDIte]
        have hj_eq : hex.choose = j := (D₂.strictMono_root x₀).injective
          ((hex.choose_spec x₀).trans (by simp [ρ, pool, hrep]))
        rwa [hj_eq] }⟩

end DelineationCombinators

/-! ### Part 2: Theorem 3 (Brown–McCallum Main Lifting) -/

section Theorem3

variable {n d : ℕ}

/-- Any finite set `A` of pairwise nonassociated irreducible polynomials of positive degree is its
own irreducible basis. -/
theorem isIrreducibleBasis_self {D : Type*} [CommRing D]
    {A : Finset D[X]} (hirr : ∀ b ∈ A, Irreducible b)
    (hdeg : ∀ b ∈ A, 0 < b.natDegree)
    (hnonassoc : ∀ b ∈ A, ∀ b' ∈ A, Associated b b' → b = b') :
    A.IsIrreducibleBasis A where
  irreducible := hirr
  natDegree_pos := hdeg
  eq_of_associated := hnonassoc
  exists_eq_C_mul_prod := fun f hf ↦ by
    classical
    refine ⟨1, fun b ↦ if b = f then 1 else 0, ?_⟩
    rw [map_one, one_mul, Finset.prod_eq_single_of_mem f hf]
    · simp
    · intro b _ hne
      simp [hne]
  exists_dvd := fun b hb ↦ ⟨b, hb, (hirr b hb).ne_zero, dvd_rfl⟩

/-- Any subset `B' ⊆ B` of an irreducible basis `B` is its own irreducible basis. -/
theorem isIrreducibleBasis_subset_self {D : Type*} [CommRing D]
    {F B B' : Finset D[X]} (hB : F.IsIrreducibleBasis B) (hsub : B' ⊆ B) :
    B'.IsIrreducibleBasis B' :=
  isIrreducibleBasis_self (fun b hb ↦ hB.irreducible b (hsub hb))
    (fun b hb ↦ hB.natDegree_pos b (hsub hb))
    (fun b hb b' hb' ↦ hB.eq_of_associated b (hsub hb) b' (hsub hb'))

/-- Core Brown–McCallum basis lifting: if `B` is an irreducible basis of `F` and `S` is a
connected analytic submanifold separated from `P_{BM}(F, Γ)_{points}` on which every polynomial in
`P_{BM}(F, Γ)_{poly}` is lex-least invariant, then `B` admits a common `LazardDelineation` on `S`.
-/
theorem brownMcCallum_basis_delineable
    {F B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {T : NullificationTest n}
    {Γ : Finset (Fin (n + 1) → ℝ)} {S : Set (Fin n → ℝ)}
    (hB : F.IsIrreducibleBasis B)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hsep : IsSeparatedFromPoints S (brownMcCallumProjPoints T B Γ))
    (hproj : ∀ q ∈ brownMcCallumProjPoly T F B, IsLexLeastInvariant q S) :
    Nonempty (LazardDelineation (fun b : B ↦ ofPolyLast b.1) S) := by
  classical
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvNormalizedGCDMonoid n
  rcases isSeparatedFromPoints_iff.mp hsep with hsub | hdisj
  · exact nonempty_lazardDelineation_subsingleton _ hS.nonempty hsub
  let B_bot := B.filter fun b ↦ T.evalTest b = none
  let B_ok := B.filter fun b ↦ (T.evalTest b).isSome
  have hB_bot_sub : B_bot ⊆ B := Finset.filter_subset _ _
  have hB_ok_sub : B_ok ⊆ B := Finset.filter_subset _ _
  have hB_bot_basis : B_bot.IsIrreducibleBasis B_bot := isIrreducibleBasis_subset_self hB hB_bot_sub
  -- Stage 1: Lazard lifting on `B_bot` via `TauCeti`'s MPP lifting (`tc` is in `P_{BM}`).
  have hproj_bot : ∀ q ∈ B_bot.lazardProjection B_bot,
      ∀ x ∈ S, ∀ y ∈ S, q.lazardValuation x = q.lazardValuation y := by
    intro q hq x hx y hy
    rcases Finset.mem_lazardProjection.mp hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ |
        ⟨b, hb, rfl⟩ | ⟨b, hb, b', hb', hne, rfl⟩
    · have hprim : b.IsPrimitive := hB.isPrimitive (hB_bot_sub hb)
      rw [hprim.content_eq_one, MvPolynomial.lazardValuation_one, MvPolynomial.lazardValuation_one]
    · exact isLexLeastInvariant_iff.mp (hproj _ (mem_brownMcCallumProjPoly.mpr
        (Or.inr (Or.inl ⟨b, hB_bot_sub hb, rfl⟩)))) x hx y hy
    · exact isLexLeastInvariant_iff.mp (hproj _ (mem_brownMcCallumProjPoly.mpr
        (Or.inr (Or.inr (Or.inl ⟨b, hB_bot_sub hb, (Finset.mem_filter.mp hb).2, rfl⟩))))) x hx y hy
    · exact isLexLeastInvariant_iff.mp (hproj _ (mem_brownMcCallumProjPoly.mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hB_bot_sub hb, rfl⟩)))))) x hx y hy
    · exact isLexLeastInvariant_iff.mp (hproj _ (mem_brownMcCallumProjPoly.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hB_bot_sub hb, b', hB_bot_sub hb', hne, rfl⟩))))))
        x hx y hy
  obtain ⟨D_bot_raw⟩ := TauCeti.nonempty_lazardDelineation_basis_of_lazardProjection hB_bot_basis
    hS hconn hproj_bot
  have hD_bot_eq : (fun b : B_bot ↦ MvPolynomial.rename finSuccEquivLast.symm
      ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm b.1)) =
      (fun b : B_bot ↦ ofPolyLast b.1) := by
    funext b; exact (ofPolyLast_eq b.1).symm
  rw [hD_bot_eq] at D_bot_raw
  -- Stage 2: Theorem 1 lifting on `∏ B_ok` (no member of `B_ok` has a curtain on `S`).
  have hno_ok (b : Polynomial (MvPolynomial (Fin n) ℝ)) (hb : b ∈ B_ok) (α : Fin n → ℝ)
      (hα : α ∈ S) : b.map (MvPolynomial.eval α) ≠ 0 := by
    obtain ⟨hbB, hsome⟩ := Finset.mem_filter.mp hb
    obtain ⟨N, hTN⟩ := Option.isSome_iff_exists.mp hsome
    intro h0
    have hαN : α ∈ N := T.mem_of_map_eq_zero b N hTN α h0
    exact hdisj α hα (mem_brownMcCallumProjPoints.mpr (Or.inr ⟨b, hbB, N, hTN, hαN⟩))
  let p_ok : Polynomial (MvPolynomial (Fin n) ℝ) := ∏ b ∈ B_ok, b
  have hp_ok_ne : p_ok ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb ↦
    (hB.irreducible b (hB_ok_sub hb)).ne_zero
  have hp_ok_lead_ne : p_ok.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ok_ne
  have hp_ok_discr_ne : p_ok.discr ≠ 0 := hB.isSquarefreeBasis.discr_prod_ne_zero hB_ok_sub
  have hp_ok_lead_inv : IsLexLeastInvariant p_ok.leadingCoeff S := by
    rw [isLexLeastInvariant_iff]
    intro x hx y hy
    change p_ok.leadingCoeff.lazardValuation x = p_ok.leadingCoeff.lazardValuation y
    simp only [p_ok, Polynomial.leadingCoeff_prod, MvPolynomial.lazardValuation_prod]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    exact isLexLeastInvariant_iff.mp (hproj _ (mem_brownMcCallumProjPoly.mpr
      (Or.inr (Or.inl ⟨b, hB_ok_sub hb, rfl⟩)))) x hx y hy
  have hp_ok_discr_inv : IsLexLeastInvariant p_ok.discr S := by
    rw [isLexLeastInvariant_iff]
    intro x hx y hy
    change p_ok.discr.lazardValuation x = p_ok.discr.lazardValuation y
    refine Finset.lazardValuation_discr_prod_eq B_ok id
      (fun b hb ↦ hB.natDegree_pos b (hB_ok_sub hb)) x y
      (fun b hb ↦ isLexLeastInvariant_iff.mp (hproj _ (mem_brownMcCallumProjPoly.mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hB_ok_sub hb, rfl⟩)))))) x hx y hy)
      (fun b hb b' hb' hne ↦ isLexLeastInvariant_iff.mp (hproj _ (mem_brownMcCallumProjPoly.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hB_ok_sub hb, b', hB_ok_sub hb', hne, rfl⟩))))))
        x hx y hy)
  have hp_ok_no : ∀ α ∈ S, ¬ HasCurtainAt (ofPolyLast p_ok) {α} := by
    intro α hα hcurt
    have h0 := (hasCurtainAt_iff_map_eval_eq_zero _ _).mp hcurt α (mem_singleton α)
    rw [toPolyLast_ofPolyLast] at h0
    simp only [p_ok, Polynomial.map_prod] at h0
    obtain ⟨b, hb, hb0⟩ := Finset.prod_eq_zero_iff.mp h0
    exact hno_ok b hb α hα hb0
  obtain ⟨D_ok_prod⟩ := isLazardDelineable_iff.mp <| nonempty_lazardDelineation_of_no_curtain hS
    hconn hp_ok_discr_ne hp_ok_lead_ne hp_ok_discr_inv hp_ok_lead_inv hp_ok_no
  have hfam_ok : (fun _ : Unit ↦ ofPolyLast p_ok) =
      (fun _ : Unit ↦ ∏ b : B_ok, ofPolyLast b.1) := by
    funext _
    simp only [p_ok, map_prod]
    exact (Finset.prod_coe_sort B_ok _).symm
  rw [hfam_ok] at D_ok_prod
  have hprod_ne : (∏ b : B_ok, ofPolyLast b.1) ≠ 0 := by
    rw [← congrFun hfam_ok ()]
    exact (map_ne_zero_iff _ (ofPolyLast (n := n) (R := ℝ)).injective).mpr hp_ok_ne
  let D_ok : LazardDelineation (fun b : B_ok ↦ ofPolyLast b.1) S :=
    D_ok_prod.ofProd hconn hprod_ne
  -- Stage 3: Merge `D_ok` and `D_bot_raw` via resultant separation.
  have hcompat : ∀ (i : Fin D_ok.count) (j : Fin D_bot_raw.count),
      (∀ x : S, D_ok.root i x = D_bot_raw.root j x) ∨
      (∀ x : S, D_ok.root i x ≠ D_bot_raw.root j x) := by
    intro i j
    obtain ⟨b₁, hb₁_pos⟩ := D_ok.exists_multiplicity_pos i
    obtain ⟨b₂, hb₂_pos⟩ := D_bot_raw.exists_multiplicity_pos j
    obtain ⟨i₁, hi₁⟩ := exists_single_root_eq_of_pos D_ok hb₁_pos
    obtain ⟨j₂, hj₂⟩ := exists_single_root_eq_of_pos D_bot_raw hb₂_pos
    have hne_b : b₁.1 ≠ b₂.1 := by
      intro heq
      have h1 := (Finset.mem_filter.mp b₁.2).2
      have h2 := (Finset.mem_filter.mp b₂.2).2
      rw [heq, h2] at h1
      simp at h1
    have hno₁ : ¬ HasCurtainAt (ofPolyLast b₁.1) S := by
      intro hc
      obtain ⟨α₀, hα₀⟩ := hS.nonempty
      have h0 := (hasCurtainAt_iff_map_eval_eq_zero _ _).mp hc α₀ hα₀
      rw [toPolyLast_ofPolyLast] at h0
      exact hno_ok b₁.1 b₁.2 α₀ hα₀ h0
    have hf₂ : ofPolyLast b₂.1 ≠ 0 :=
      (map_ne_zero_iff _ (ofPolyLast (n := n) (R := ℝ)).injective).mpr
        (hB.irreducible b₂.1 (hB_bot_sub b₂.2)).ne_zero
    have hres_ne : (toPolyLast (ofPolyLast b₁.1)).resultant (toPolyLast (ofPolyLast b₂.1)) ≠ 0 := by
      rw [toPolyLast_ofPolyLast, toPolyLast_ofPolyLast]
      exact hB.isSquarefreeBasis.resultant_ne_zero (hB_ok_sub b₁.2) (hB_bot_sub b₂.2) hne_b
    have hres_inv : IsLexLeastInvariant
        ((toPolyLast (ofPolyLast b₁.1)).resultant (toPolyLast (ofPolyLast b₂.1))) S := by
      rw [toPolyLast_ofPolyLast, toPolyLast_ofPolyLast]
      exact hproj _ (mem_brownMcCallumProjPoly.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨b₁.1, hB_ok_sub b₁.2, b₂.1, hB_bot_sub b₂.2, hne_b, rfl⟩)))))
    rcases sections_eq_or_disjoint_of_resultant hconn (lazardDelineation_single D_ok b₁)
        (lazardDelineation_single D_bot_raw b₂) hno₁ hf₂ hres_ne hres_inv i₁ j₂ with heq | hne
    · exact Or.inl fun x ↦ by rw [← hi₁ x, ← hj₂ x, heq x]
    · exact Or.inr fun x ↦ by rw [← hi₁ x, ← hj₂ x]; exact hne x
  obtain ⟨D_merged⟩ := nonempty_lazardDelineation_merge hconn D_ok D_bot_raw hcompat
  let splitIdx : B → B_ok ⊕ B_bot := fun b ↦
    if h : T.evalTest b.1 = none then
      Sum.inr ⟨b.1, Finset.mem_filter.mpr ⟨b.2, h⟩⟩
    else
      Sum.inl ⟨b.1, Finset.mem_filter.mpr ⟨b.2, Option.isSome_iff_ne_none.mpr h⟩⟩
  have hcomp : Sum.elim (fun b : B_ok ↦ ofPolyLast b.1) (fun b : B_bot ↦ ofPolyLast b.1) ∘
      splitIdx = fun b : B ↦ ofPolyLast b.1 := by
    funext b
    dsimp only [Function.comp_apply, splitIdx]
    split_ifs <;> rfl
  have D_B := lazardDelineation_reindex D_merged splitIdx
  rw [hcomp] at D_B
  exact ⟨D_B⟩

/-- Brown–McCallum family lifting: lifts from the irreducible basis `B` to the full family `F`
using `TauCeti.LazardDelineation.ofIrreducibleBasis`. -/
theorem brownMcCallum_family_delineable
    {F B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {T : NullificationTest n}
    {Γ : Finset (Fin (n + 1) → ℝ)} {S : Set (Fin n → ℝ)}
    (hB : F.IsIrreducibleBasis B)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hsep : IsSeparatedFromPoints S (brownMcCallumProjPoints T B Γ))
    (hproj : ∀ q ∈ brownMcCallumProjPoly T F B, IsLexLeastInvariant q S) :
    Nonempty (LazardDelineation (fun f : F ↦ ofPolyLast f.1) S) := by
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvNormalizedGCDMonoid n
  obtain ⟨D_B⟩ := brownMcCallum_basis_delineable hB hS hconn hsep hproj
  have hrewB : (fun b : B ↦ ofPolyLast b.1) =
      (fun b : B ↦ MvPolynomial.rename finSuccEquivLast.symm
        ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm b.1)) := by
    funext b; exact ofPolyLast_eq b.1
  rw [hrewB] at D_B
  have hD_F := D_B.ofIrreducibleBasis hB fun f hf x hx y hy ↦ by
    have := isLexLeastInvariant_iff.mp
      (hproj _ (mem_brownMcCallumProjPoly.mpr (Or.inl ⟨f, hf, rfl⟩))) x hx y hy
    rwa [mvContent_eq] at this
  have hrewF : (fun f : F ↦ MvPolynomial.rename finSuccEquivLast.symm
      ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm f.1)) =
      (fun f : F ↦ ofPolyLast f.1) := by
    funext f; exact (ofPolyLast_eq f.1).symm
  rw [hrewF] at hD_F
  exact ⟨hD_F⟩

/-- **Theorem 3** (`thm:BM_main_thm`, `main.tex:627-649`): let `A` be a finite set of pairwise
nonassociated irreducible polynomials of positive degree in `xₙ₊₁`, let `Γ` be a finite point set,
and let `S ⊆ ℝⁿ` be a connected analytic submanifold separated from `P_{BM}(A, Γ)_{points}` on
which every element of `P_{BM}(A, Γ)_{poly}` is lex-least invariant. Then:
1. `A` admits a common `LazardDelineation` `D` over `S` (hence every element of `A` is lex-least
   invariant in every section and sector of the joint stack `D`).
2. Every element `f ∈ A` is individually Lazard delineable over `S`.
3. For any `f, g ∈ A` and any Lazard delineation `Df` of `f` over `S`, `g` is lex-least invariant
   on every Lazard section of `f` over `S`, and the Lazard sections of `f` and `g` are pairwise
   identical or disjoint. -/
theorem brownMcCallum_main_lifting
    {A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {T : NullificationTest n}
    {Γ : Finset (Fin (n + 1) → ℝ)} {S : Set (Fin n → ℝ)}
    (hirr : ∀ b ∈ A, Irreducible b) (hdeg : ∀ b ∈ A, 0 < b.natDegree)
    (hnonassoc : ∀ b ∈ A, ∀ b' ∈ A, Associated b b' → b = b')
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hsep : IsSeparatedFromPoints S (brownMcCallumProjPoints T A Γ))
    (hproj : ∀ q ∈ brownMcCallumProjPoly T A A, IsLexLeastInvariant q S) :
    ∃ D : LazardDelineation (fun b : A ↦ ofPolyLast b.1) S,
      (∀ (b : A) (i : Fin D.count) (z z' : S × ℝ),
        z ∈ sectionSet D.root i → z' ∈ sectionSet D.root i →
        lexLeastVal (ofPolyLast b.1) (Fin.snoc z.1.1 z.2) =
          lexLeastVal (ofPolyLast b.1) (Fin.snoc z'.1.1 z'.2)) ∧
      (∀ (b : A) (j : Fin (D.count + 1)) (z z' : S × ℝ),
        z ∈ sectorSet D.root j → z' ∈ sectorSet D.root j →
        lexLeastVal (ofPolyLast b.1) (Fin.snoc z.1.1 z.2) =
          lexLeastVal (ofPolyLast b.1) (Fin.snoc z'.1.1 z'.2)) ∧
      (∀ b : A, IsLazardDelineable (ofPolyLast b.1) S) ∧
      (∀ (b₁ b₂ : A) (D₁ : LazardDelineation (fun _ : Unit ↦ ofPolyLast b₁.1) S)
        (i : Fin D₁.count) (z z' : S × ℝ),
        z ∈ sectionSet D₁.root i → z' ∈ sectionSet D₁.root i →
        lexLeastVal (ofPolyLast b₂.1) (Fin.snoc z.1.1 z.2) =
          lexLeastVal (ofPolyLast b₂.1) (Fin.snoc z'.1.1 z'.2)) ∧
      (∀ (b₁ b₂ : A) (D₁ : LazardDelineation (fun _ : Unit ↦ ofPolyLast b₁.1) S)
        (D₂ : LazardDelineation (fun _ : Unit ↦ ofPolyLast b₂.1) S)
        (i : Fin D₁.count) (j : Fin D₂.count),
        (∀ x : S, D₁.root i x = D₂.root j x) ∨ (∀ x : S, D₁.root i x ≠ D₂.root j x)) := by
  have hA : A.IsIrreducibleBasis A := isIrreducibleBasis_self hirr hdeg hnonassoc
  obtain ⟨D⟩ := brownMcCallum_basis_delineable hA hS hconn hsep hproj
  refine ⟨D, fun b i z z' hz hz' ↦ D.lazardValuation_snoc_eq_of_mem_sectionSet b hz hz',
    fun b j z z' hz hz' ↦ D.lazardValuation_snoc_eq_of_mem_sectorSet b hz hz',
    fun b ↦ isLazardDelineable_iff.mpr ⟨lazardDelineation_single D b⟩, ?_, ?_⟩
  · intro b₁ b₂ D₁ i z z' hz hz'
    have hD₁_eq : D₁ = lazardDelineation_single D b₁ := Subsingleton.elim _ _
    subst hD₁_eq
    obtain ⟨k, hk⟩ := exists_root_eq_of_single D b₁ i
    have hzk : z ∈ sectionSet D.root k := by
      rw [mem_sectionSet] at hz ⊢
      exact (hk z.1).symm.trans hz
    have hzk' : z' ∈ sectionSet D.root k := by
      rw [mem_sectionSet] at hz' ⊢
      exact (hk z'.1).symm.trans hz'
    exact D.lazardValuation_snoc_eq_of_mem_sectionSet b₂ hzk hzk'
  · intro b₁ b₂ D₁ D₂ i j
    have hD₁_eq : D₁ = lazardDelineation_single D b₁ := Subsingleton.elim _ _
    have hD₂_eq : D₂ = lazardDelineation_single D b₂ := Subsingleton.elim _ _
    subst hD₁_eq
    subst hD₂_eq
    obtain ⟨k₁, hk₁⟩ := exists_root_eq_of_single D b₁ i
    obtain ⟨k₂, hk₂⟩ := exists_root_eq_of_single D b₂ j
    by_cases h : k₁ = k₂
    · exact Or.inl fun x ↦ by rw [hk₁ x, hk₂ x, h]
    · exact Or.inr fun x heq ↦ h ((D.strictMono_root x).injective (by rw [← hk₁ x, ← hk₂ x, heq]))

/-- **Counterexample to the literal "and sectors" wording in Theorem 3** (`thm:BM_main_thm`,
`main.tex:628`): for `f₁(x, y) = y` and `f₂(x, y) = y - 1` over `S = ℝ`, both are monic,
irreducible, pairwise nonassociated, of degree `1`, with constant leading coefficients, trailing
coefficients, discriminants, and resultant, yet `f₂` is NOT lex-least invariant on the upper
Lazard sector `{y > 0}` of `f₁` (since `f₂` vanishes at `(0, 1)` but not at `(0, 2)`). -/
theorem brownMcCallum_main_sector_counterexample :
    let f₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let f₂ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - 1
    let S : Set (Fin 1 → ℝ) := Set.univ
    (∀ x ∈ S, ∀ y ∈ S, lexLeastVal (toPolyLast f₁).leadingCoeff x =
      lexLeastVal (toPolyLast f₁).leadingCoeff y) ∧
    (∀ x ∈ S, ∀ y ∈ S, lexLeastVal (toPolyLast f₂).leadingCoeff x =
      lexLeastVal (toPolyLast f₂).leadingCoeff y) ∧
    (∀ x ∈ S, ∀ y ∈ S, lexLeastVal ((toPolyLast f₁).resultant (toPolyLast f₂)) x =
      lexLeastVal ((toPolyLast f₁).resultant (toPolyLast f₂)) y) ∧
    ∃ D₁ : LazardDelineation (fun _ : Unit ↦ f₁) S,
      ∃ j : Fin (D₁.count + 1), ∃ z z' : S × ℝ,
        z ∈ sectorSet D₁.root j ∧ z' ∈ sectorSet D₁.root j ∧
        lexLeastVal f₂ (Fin.snoc z.1.1 z.2) ≠ lexLeastVal f₂ (Fin.snoc z'.1.1 z'.2) := by
  let f₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let f₂ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - 1
  let S : Set (Fin 1 → ℝ) := Set.univ
  have hf₁_poly : toPolyLast f₁ = X := by
    simp [f₁, toPolyLast_eq, finSuccEquivLast]
  have hf₂_poly : toPolyLast f₂ = X - 1 := by
    simp [f₂, toPolyLast_eq, finSuccEquivLast]
  have hlc₁ : (toPolyLast f₁).leadingCoeff = 1 := by rw [hf₁_poly, Polynomial.leadingCoeff_X]
  have hlc₂ : (toPolyLast f₂).leadingCoeff = 1 := by
    rw [hf₂_poly]; exact (Polynomial.monic_X_sub_C 1).leadingCoeff
  have hres : (toPolyLast f₁).resultant (toPolyLast f₂) = -1 := by
    rw [hf₁_poly, hf₂_poly]
    have hdeg1 : (X : Polynomial (MvPolynomial (Fin 1) ℝ)).natDegree = 1 := Polynomial.natDegree_X
    have hdeg2 : (X - 1 : Polynomial (MvPolynomial (Fin 1) ℝ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C 1
    change (X : Polynomial (MvPolynomial (Fin 1) ℝ)).resultant (X - 1)
      (X : Polynomial (MvPolynomial (Fin 1) ℝ)).natDegree
      (X - 1 : Polynomial (MvPolynomial (Fin 1) ℝ)).natDegree = -1
    rw [hdeg1, hdeg2]
    have h := Polynomial.resultant_X_pow_left
      (g := (X - 1 : Polynomial (MvPolynomial (Fin 1) ℝ))) (m := 1) (n := 1) (by rw [hdeg2])
    rw [pow_one] at h
    rw [h]
    simp
  let D₁ : LazardDelineation (fun _ : Unit ↦ f₁) S :=
    { nonempty := ⟨0, trivial⟩
      count := 1
      root := fun _ _ ↦ 0
      continuous_root := fun _ ↦ continuous_const
      strictMono_root := fun _ i j hij ↦ absurd hij (by omega)
      exponent := fun _ ↦ 0
      lazardExponent_eq := fun _ x ↦ by
        refine MvPolynomial.lazardExponent_eq_zero_of_eval_ne_zero ?_
        rw [MvPolynomial.eval_optionEquivRight, ← toPolyLast_eq, hf₁_poly]
        simp
      multiplicity := fun _ _ ↦ 1
      rootMultiplicity_root := fun _ _ x ↦ by
        have hres1 : (MvPolynomial.optionEquivRight ℝ (Fin 1)
            (MvPolynomial.rename finSuccEquivLast f₁)).lazardEval (Polynomial.C ∘ x.1) = X := by
          have h := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
            (f := f₁) (α := x.1)
          rw [← toPolyLast_eq, hf₁_poly] at h
          simpa using h (by simp)
        rw [hres1]
        have hX0 : (X : ℝ[X]) = X - C 0 := by simp
        rw [hX0, Polynomial.rootMultiplicity_X_sub_C]
        simp
      exists_root_eq := fun _ x _ t ht ↦ by
        have hres1 : (MvPolynomial.optionEquivRight ℝ (Fin 1)
            (MvPolynomial.rename finSuccEquivLast f₁)).lazardEval (Polynomial.C ∘ x.1) = X := by
          have h := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
            (f := f₁) (α := x.1)
          rw [← toPolyLast_eq, hf₁_poly] at h
          simpa using h (by simp)
        rw [hres1, Polynomial.IsRoot.def, Polynomial.eval_X] at ht
        exact ⟨0, ht.symm⟩
      exists_multiplicity_pos := fun _ ↦ ⟨(), by norm_num⟩ }
  refine ⟨fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_,
    D₁, (1 : Fin 2), (⟨0, trivial⟩, 1), (⟨0, trivial⟩, 2), ?_, ?_, ?_⟩
  · change lexLeastVal (toPolyLast f₁).leadingCoeff x = lexLeastVal (toPolyLast f₁).leadingCoeff y
    rw [hlc₁]
    simp [MvPolynomial.lazardValuation_one]
  · change lexLeastVal (toPolyLast f₂).leadingCoeff x = lexLeastVal (toPolyLast f₂).leadingCoeff y
    rw [hlc₂]
    simp [MvPolynomial.lazardValuation_one]
  · change lexLeastVal ((toPolyLast f₁).resultant (toPolyLast f₂)) x =
      lexLeastVal ((toPolyLast f₁).resultant (toPolyLast f₂)) y
    rw [hres]
    have hneg : ∀ α : Fin 1 → ℝ, (-1 : MvPolynomial (Fin 1) ℝ).lazardValuation α = 0 := fun α ↦ by
      rw [MvPolynomial.lazardValuation_eq_zero_iff]
      simp
    exact (hneg x).trans (hneg y).symm
  · rw [mem_sectorSet]
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ ?_⟩
    · change (0 : ℝ) < 1
      norm_num
    · simp [Fin.le_def] at hi
  · rw [mem_sectorSet]
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ ?_⟩
    · change (0 : ℝ) < 2
      norm_num
    · simp [Fin.le_def] at hi
  · intro heq
    have h1 : lexLeastVal f₂ (Fin.snoc (0 : Fin 1 → ℝ) 1) ≠ 0 := by
      rw [ne_eq, lexLeastVal_eq_zero_iff]
      have hval : MvPolynomial.eval (Fin.snoc (0 : Fin 1 → ℝ) 1) f₂ = 0 := by
        simp only [f₂, map_sub, map_one, MvPolynomial.eval_X]
        have hlast : (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 1 → ℝ) (1 : ℝ)) (1 : Fin 2) = 1 :=
          Fin.snoc_last (α := fun _ ↦ ℝ) (1 : ℝ) (0 : Fin 1 → ℝ)
        rw [hlast]
        norm_num
      rw [hval]
      simp
    have h2 : lexLeastVal f₂ (Fin.snoc (0 : Fin 1 → ℝ) 2) = 0 := by
      rw [lexLeastVal_eq_zero_iff]
      have hval : MvPolynomial.eval (Fin.snoc (0 : Fin 1 → ℝ) 2) f₂ = 1 := by
        simp only [f₂, map_sub, map_one, MvPolynomial.eval_X]
        have hlast : (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 1 → ℝ) (2 : ℝ)) (1 : Fin 2) = 2 :=
          Fin.snoc_last (α := fun _ ↦ ℝ) (2 : ℝ) (0 : Fin 1 → ℝ)
        rw [hlast]
        norm_num
      rw [hval]
      norm_num
    exact h1 (heq.trans h2)

end Theorem3

end Papers.arxiv_2302_05813
