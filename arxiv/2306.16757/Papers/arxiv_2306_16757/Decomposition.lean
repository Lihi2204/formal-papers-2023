module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Jasper Nalbach, Erika Ábrahám,
   Christopher W. Brown, "Exploiting Strict Constraints in the Cylindrical Algebraic Covering",
   arXiv:2306.16757, https://arxiv.org/abs/2306.16757. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16757.Defs
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# Cylindrical Algebraic Decompositions, Coverings, and Theorem 1 (`thm:calc`)

This module formalizes Section 2 (`sec:preliminaries`, `main.tex:383-496`) of Bär, Nalbach,
Ábrahám, and Brown, *Exploiting Strict Constraints in the Cylindrical Algebraic Covering*
(`arXiv:2306.16757`):

* **Definition 1** (`main.tex:393-403`): decompositions, algebraic decompositions, cylindrical
  decompositions, and cylindrical algebraic decompositions (`IsCylindricalAlgebraicDecomposition`),
  together with a coordinate-reversal bridge to `TauCeti.IsCAD` and CAD existence for finite
  rational polynomial sets;
* **Definition 2** (`main.tex:449-456`): coverings, algebraic coverings, cylindrical coverings,
  and cylindrical algebraic coverings (`IsCylindricalAlgebraicCovering`), proving that every CAD
  is a CAlC (`main.tex:343`) and that a covering by UNSAT cells certifies global unsatisfiability;
* **Definition 3** (`main.tex:485-487`): the covering projection operator interface
  `IsCoveringProjOperator`;
* **Theorem 1** (`thm:calc`, `main.tex:491-496`): soundness of UNSAT cell projection under any
  covering projection operator (`calc_unsat_of_isCoveringProjOperator`).
-/

public section

open Set MvPolynomial

namespace Papers.arxiv_2306_16757

/-! ### Definition 1: Cylindrical algebraic decomposition (`main.tex:393-403`) -/

/-- A *decomposition* of `ℝⁱ` is a finite collection `D` of pairwise disjoint subsets covering
`ℝⁱ` (Definition 1, `main.tex:396`). -/
def IsDecomposition {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  D.Finite ∧ ⋃₀ D = univ ∧ D.PairwiseDisjoint id

/-- Equivalent formulation matching `main.tex:396` verbatim: distinct cells have empty
intersection. -/
theorem isDecomposition_iff {i : ℕ} {D : Set (Set (Fin i → ℝ))} :
    IsDecomposition D ↔
      D.Finite ∧ ⋃₀ D = univ ∧ ∀ S ∈ D, ∀ S' ∈ D, S = S' ∨ S ∩ S' = ∅ := by
  simp only [IsDecomposition, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, id_eq,
    Set.disjoint_iff_inter_eq_empty]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h S hS S' hS'
    by_cases hEq : S = S'
    · exact Or.inl hEq
    · exact Or.inr (h hS hS' hEq)
  · intro h S hS S' hS' hNe
    exact (h S hS S' hS').resolve_left hNe

/-- A decomposition `D` of `ℝⁱ` is *algebraic* if every `S ∈ D` is a semialgebraic cell
(Definition 1, `main.tex:397`). -/
def IsAlgebraicDecomposition {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsDecomposition D ∧ ∀ S ∈ D, TauCeti.IsSemialgebraic S ∧ IsCell S

/-- A decomposition `D` of `ℝⁱ` is *cylindrical* if either `i ≤ 1`, or `i = m + 2` and the
projected family `{S ↓_{m+1} | S ∈ D}` is a cylindrical decomposition of `ℝᵐ⁺¹`
(Definition 1, `main.tex:398`). -/
def IsCylindricalDecomposition : {i : ℕ} → Set (Set (Fin i → ℝ)) → Prop
  | 0, D => IsDecomposition D
  | 1, D => IsDecomposition D
  | _ + 2, D => IsDecomposition D ∧ IsCylindricalDecomposition (projectStep '' D)

/-- Every cylindrical decomposition is a decomposition. -/
theorem IsCylindricalDecomposition.isDecomposition {i : ℕ} {D : Set (Set (Fin i → ℝ))}
    (hD : IsCylindricalDecomposition D) : IsDecomposition D := by
  cases i with
  | zero => exact hD
  | succ k =>
    cases k with
    | zero => exact hD
    | succ _ => exact hD.1

/-- A *cylindrical algebraic decomposition* (CAD) of `ℝⁱ` is a decomposition that is both
algebraic and cylindrical (Definition 1, `main.tex:393-403`). -/
def IsCylindricalAlgebraicDecomposition {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsAlgebraicDecomposition D ∧ IsCylindricalDecomposition D

/-- Projecting a CAD of `ℝᵐ⁺²` by one coordinate yields a CAD of `ℝᵐ⁺¹`. -/
theorem IsCylindricalAlgebraicDecomposition.image_projectStep {m : ℕ}
    {D : Set (Set (Fin (m + 2) → ℝ))} (hD : IsCylindricalAlgebraicDecomposition D) :
    IsCylindricalAlgebraicDecomposition (projectStep '' D) := by
  have hcyl : IsCylindricalDecomposition (projectStep '' D) := hD.2.2
  refine ⟨⟨hcyl.isDecomposition, ?_⟩, hcyl⟩
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨isSemialgebraic_projectStep (hD.1.2 S hS).1, (hD.1.2 S hS).2.projectStep⟩

/-- Coordinate reversal `x ↦ x ∘ Fin.rev` on `ℝⁱ`, bridging `TauCeti.IsCAD` (which eliminates
coordinate `0`) and the paper's CAD convention (which eliminates the last coordinate). -/
def revCoords {i : ℕ} (x : Fin i → ℝ) : Fin i → ℝ :=
  x ∘ Fin.rev

private theorem revCoords_involutive {i : ℕ} : Function.Involutive (@revCoords i) := by
  intro x
  funext k
  simp only [revCoords, Function.comp_apply, Fin.rev_rev]

private theorem continuous_revCoords {i : ℕ} : Continuous (@revCoords i) :=
  continuous_pi fun k ↦ continuous_apply k.rev

private theorem revCoords_init_comm {m : ℕ} (x : Fin (m + 1) → ℝ) :
    Fin.init (revCoords x) = revCoords (Fin.tail x) := by
  funext k
  simp only [Fin.init, revCoords, Function.comp_apply, Fin.tail, Fin.rev_castSucc]

private theorem image_revCoords_image_tail {m : ℕ} (E : Set (Fin (m + 1) → ℝ)) :
    projectStep (revCoords '' E) = revCoords '' (Fin.tail '' E) := by
  ext y
  simp only [mem_projectStep, mem_image, exists_exists_and_eq_and, revCoords_init_comm]

/-- Reversing coordinates converts any `TauCeti.IsCAD` into a paper CAD
(`IsCylindricalAlgebraicDecomposition`). -/
theorem isCylindricalAlgebraicDecomposition_of_tauCeti_isCAD {i : ℕ}
    {𝒞 : Set (Set (Fin i → ℝ))} (h𝒞 : TauCeti.IsCAD i 𝒞) :
    IsCylindricalAlgebraicDecomposition ((image revCoords) '' 𝒞) := by
  have hbase : ∀ {j : ℕ} {𝒟 : Set (Set (Fin j → ℝ))},
      TauCeti.IsCAD j 𝒟 → IsAlgebraicDecomposition ((image revCoords) '' 𝒟) := by
    intro j 𝒟 h𝒟
    refine ⟨⟨h𝒟.finite.image _, ?_, ?_⟩, ?_⟩
    · ext y
      simp only [mem_sUnion, mem_image, mem_univ, iff_true]
      obtain ⟨E, ⟨hE, hyE⟩, -⟩ := h𝒟.isPartition.2 (revCoords y)
      exact ⟨revCoords '' E, ⟨E, hE, rfl⟩, revCoords y, hyE, revCoords_involutive y⟩
    · rintro _ ⟨E, hE, rfl⟩ _ ⟨E', hE', rfl⟩ hne
      have hEE' : E ≠ E' := fun h ↦ hne (h ▸ rfl)
      exact (h𝒟.isPartition.pairwiseDisjoint hE hE' hEE').image
        revCoords_involutive.injective.injOn (subset_univ _) (subset_univ _)
    · rintro _ ⟨E, hE, rfl⟩
      have hsa : TauCeti.IsSemialgebraic (revCoords '' E) := by
        have heq : revCoords '' E = revCoords ⁻¹' E := by
          ext y
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy, revCoords_involutive x] using hx,
            fun hy ↦ ⟨revCoords y, hy, revCoords_involutive y⟩⟩
        rw [heq]
        exact (h𝒟.isSemialgebraic hE).preimage_comp Fin.rev
      exact ⟨hsa, isCell_of_isConnected
        ((h𝒟.isConnected hE).image revCoords continuous_revCoords.continuousOn)⟩
  refine ⟨hbase h𝒞, ?_⟩
  induction i with
  | zero => exact (hbase h𝒞).1
  | succ k ih =>
    cases k with
    | zero => exact (hbase h𝒞).1
    | succ m =>
      refine ⟨(hbase h𝒞).1, ?_⟩
      have hproj : projectStep '' ((image revCoords) '' 𝒞) =
          (image revCoords) '' ((image Fin.tail) '' 𝒞) := by
        ext S
        simp only [mem_image, exists_exists_and_eq_and, image_revCoords_image_tail]
      rw [hproj]
      exact ih h𝒞.image_tail

/-- Every finite set of rational polynomials in `i` variables admits a sign-invariant cylindrical
algebraic decomposition of `ℝⁱ` (`main.tex:388, 405`), deduced from
`TauCeti.exists_isCAD_signInvariant`. -/
theorem exists_isCylindricalAlgebraicDecomposition_signInvariant {i : ℕ}
    (P : Finset (MvPolynomial (Fin i) ℚ)) :
    ∃ D : Set (Set (Fin i → ℝ)),
      IsCylindricalAlgebraicDecomposition D ∧
      ∀ S ∈ D, IsSignInvariantFor (P : Set _) S := by
  classical
  let F : Finset (MvPolynomial (Fin i) ℝ) :=
    P.image fun p ↦ MvPolynomial.rename Fin.rev (p.map (Rat.castHom ℝ))
  obtain ⟨𝒞, h𝒞, hsign⟩ := TauCeti.exists_isCAD_signInvariant F
  refine ⟨(image revCoords) '' 𝒞, isCylindricalAlgebraicDecomposition_of_tauCeti_isCAD h𝒞, ?_⟩
  rintro _ ⟨E, hE, rfl⟩
  rw [isSignInvariantFor_iff]
  intro p hp
  have hf : MvPolynomial.rename Fin.rev (p.map (Rat.castHom ℝ)) ∈ F :=
    Finset.mem_image_of_mem _ hp
  have hinv := TauCeti.signInvariant_def.1 (hsign _ hf E hE)
  refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  have heval (w : Fin i → ℝ) :
      evalRat (revCoords w) p = eval w (MvPolynomial.rename Fin.rev (p.map (Rat.castHom ℝ))) := by
    rw [evalRat_eq_eval_map, MvPolynomial.eval_rename]
    rfl
  rw [heval u, heval v]
  exact hinv u hu v hv

/-- The finite set of rational polynomials occurring in a QFNRA formula `φ`. -/
def Formula.polys {n : ℕ} : Formula n → Finset (MvPolynomial (Fin n) ℚ)
  | .atom c => {c.poly}
  | .top => ∅
  | .bot => ∅
  | .not φ => φ.polys
  | .and φ ψ => by classical exact φ.polys ∪ ψ.polys
  | .or φ ψ => by classical exact φ.polys ∪ ψ.polys

/-- Sign-invariance for all polynomials occurring in `φ` implies truth-invariance for `φ`
(`main.tex:388`). -/
theorem isTruthInvariant_of_isSignInvariantFor {n : ℕ} {φ : Formula n}
    {S : Set (Fin n → ℝ)} (hinv : IsSignInvariantFor (φ.polys : Set _) S) :
    IsTruthInvariant φ S := by
  rw [isTruthInvariant_iff]
  induction φ with
  | atom c =>
    intro s hs s' hs'
    simp only [Formula.holds_atom, Constraint.holds_iff]
    have hc : c.poly ∈ (Formula.atom c).polys := Finset.mem_singleton_self c.poly
    exact c.rel.holds_iff_of_sign_eq
      (TauCeti.signInvariant_def.1 (hinv.signInvariant hc) s hs s' hs')
  | top => intro _ _ _ _; simp only [Formula.holds_top]
  | bot => intro _ _ _ _; simp only [Formula.holds_bot]
  | not φ ih =>
    intro s hs s' hs'
    simp only [Formula.holds_not]
    exact (ih hinv s hs s' hs').not
  | and φ ψ ihφ ihψ =>
    intro s hs s' hs'
    simp only [Formula.holds_and]
    have h1 : IsSignInvariantFor (φ.polys : Set _) S :=
      hinv.anti (fun p hp ↦ by classical exact Finset.mem_union_left _ hp)
    have h2 : IsSignInvariantFor (ψ.polys : Set _) S :=
      hinv.anti (fun p hp ↦ by classical exact Finset.mem_union_right _ hp)
    exact and_congr (ihφ h1 s hs s' hs') (ihψ h2 s hs s' hs')
  | or φ ψ ihφ ihψ =>
    intro s hs s' hs'
    simp only [Formula.holds_or]
    have h1 : IsSignInvariantFor (φ.polys : Set _) S :=
      hinv.anti (fun p hp ↦ by classical exact Finset.mem_union_left _ hp)
    have h2 : IsSignInvariantFor (ψ.polys : Set _) S :=
      hinv.anti (fun p hp ↦ by classical exact Finset.mem_union_right _ hp)
    exact or_congr (ihφ h1 s hs s' hs') (ihψ h2 s hs s' hs')

/-! ### Definition 2: Cylindrical algebraic covering (`main.tex:449-456`) -/

/-- A *covering* of `ℝⁱ` is a finite collection `C` of subsets whose union is `ℝⁱ`
(Definition 2, `main.tex:452`). -/
def IsCovering {i : ℕ} (C : Set (Set (Fin i → ℝ))) : Prop :=
  C.Finite ∧ ⋃₀ C = univ

/-- A covering `C` of `ℝⁱ` is *algebraic* if every `S ∈ C` is a semialgebraic cell
(Definition 2, `main.tex:453`). -/
def IsAlgebraicCovering {i : ℕ} (C : Set (Set (Fin i → ℝ))) : Prop :=
  IsCovering C ∧ ∀ S ∈ C, TauCeti.IsSemialgebraic S ∧ IsCell S

/-- A covering `C` of `ℝⁱ` is *cylindrical* if either `i ≤ 1`, or `i = m + 2` and the projected
family `{S ↓_{m+1} | S ∈ C}` is a cylindrical covering of `ℝᵐ⁺¹`
(Definition 2, `main.tex:454`). -/
def IsCylindricalCovering : {i : ℕ} → Set (Set (Fin i → ℝ)) → Prop
  | 0, C => IsCovering C
  | 1, C => IsCovering C
  | _ + 2, C => IsCovering C ∧ IsCylindricalCovering (projectStep '' C)

/-- A *cylindrical algebraic covering* (CAlC) of `ℝⁱ` is a covering that is both algebraic and
cylindrical (Definition 2, `main.tex:449-456`). -/
def IsCylindricalAlgebraicCovering {i : ℕ} (C : Set (Set (Fin i → ℝ))) : Prop :=
  IsAlgebraicCovering C ∧ IsCylindricalCovering C

/-- Every decomposition is a covering. -/
theorem IsDecomposition.isCovering {i : ℕ} {D : Set (Set (Fin i → ℝ))}
    (hD : IsDecomposition D) : IsCovering D :=
  ⟨hD.1, hD.2.1⟩

/-- Every cylindrical decomposition is a cylindrical covering. -/
theorem IsCylindricalDecomposition.isCylindricalCovering {i : ℕ} {D : Set (Set (Fin i → ℝ))}
    (hD : IsCylindricalDecomposition D) : IsCylindricalCovering D := by
  induction i with
  | zero => exact hD.isCovering
  | succ k ih =>
    cases k with
    | zero => exact hD.isCovering
    | succ _ => exact ⟨hD.1.isCovering, ih hD.2⟩

/-- Every cylindrical algebraic decomposition is a cylindrical algebraic covering
(`main.tex:343`). -/
theorem IsCylindricalAlgebraicDecomposition.isCylindricalAlgebraicCovering {i : ℕ}
    {D : Set (Set (Fin i → ℝ))} (hD : IsCylindricalAlgebraicDecomposition D) :
    IsCylindricalAlgebraicCovering D :=
  ⟨⟨hD.1.1.isCovering, hD.1.2⟩, hD.2.isCylindricalCovering⟩

/-- A covering of `ℝⁱ` (`i ≤ n`) by cells that are UNSAT for `φ` certifies that `φ` is
unsatisfiable (`main.tex:446, 458`). -/
theorem not_holds_of_isCovering_isUnsat {n i : ℕ} {hi : i ≤ n} {φ : Formula n}
    {C : Set (Set (Fin i → ℝ))} (hC : IsCovering C) (hunsat : ∀ S ∈ C, IsUnsat φ hi S)
    (x : Fin n → ℝ) : ¬ φ.Holds x := by
  have hmem : projCoords hi x ∈ ⋃₀ C := hC.2 ▸ mem_univ _
  rcases mem_sUnion.1 hmem with ⟨S, hSC, hS⟩
  exact (hunsat S hSC).not_holds hS

/-! ### Definition 3 & Theorem 1 (`thm:calc`, `main.tex:485-496`) -/

/-- **Definition 3 (`main.tex:485-487`).** A *covering projection operator* `proj` maps finite
polynomial sets `P₁, …, Pₖ ⊆ ℚ[x₁, …, x_{m+1}]`, a partial sample `s ∈ ℝᵐ`, and fibre samples
`s'₁, …, s'ₖ ∈ ℝ` covering `{s} × ℝ` to a finite set `P ⊆ ℚ[x₁, …, xₘ]` whose maximal
sign-invariant cell `S(P, s)` satisfies `S(P, s) × ℝ ⊆ ⋃ j, S(Pⱼ, (s, s'ⱼ))`. -/
def IsCoveringProjOperator
    (proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)) : Prop :=
  ∀ {m k : ℕ} (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ),
    cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) →
    cylinderSet (maxSignInvariantCell (proj P s s' : Set _) s) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))

/-- Characterization of `IsCoveringProjOperator`. -/
theorem isCoveringProjOperator_iff
    {proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)} :
    IsCoveringProjOperator proj ↔
      ∀ {m k : ℕ} (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
        (s : Fin m → ℝ) (s' : Fin k → ℝ),
        cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
          ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) →
        cylinderSet (maxSignInvariantCell (proj P s s' : Set _) s) ⊆
          ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
  Iff.rfl

/-- **Theorem 1 (`thm:calc`, `main.tex:491-496`).**
Let `φ` be a QFNRA formula in `n` variables, `i = m + 1 ≤ n`, `P₁, …, Pₖ ⊆ ℚ[x₁, …, xᵢ]`,
`s ∈ ℝᵐ`, and `s'₁, …, s'ₖ ∈ ℝ` such that `{s} × ℝ ⊆ ⋃ j, S(Pⱼ, (s, s'ⱼ))` and each cell
`S(Pⱼ, (s, s'ⱼ))` is UNSAT for `φ`. Then for any covering projection operator `proj`, the
projected cell `S(proj(P₁, …, Pₖ, s, s'₁, …, s'ₖ), s)` is UNSAT for `φ`. -/
theorem calc_unsat_of_isCoveringProjOperator
    {proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)}
    (hproj : IsCoveringProjOperator proj)
    {n m k : ℕ} (hi : m + 1 ≤ n) (φ : Formula n)
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))
    (hunsat : ∀ j, IsUnsat φ hi
      (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) :
    IsUnsat φ (Nat.le_of_succ_le hi) (maxSignInvariantCell (proj P s s' : Set _) s) :=
  ((isUnsat_iUnion hunsat).mono (hproj P s s' hcov)).of_cylinderSet

end Papers.arxiv_2306_16757
