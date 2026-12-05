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

public import Papers.arxiv_2302_05813.Delineation
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic

import TauCeti.Data.Fin.Basic
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.IrreducibleBasis
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Semialgebraic

/-!
# Single Equational Constraints and Curtain Handling (Theorems 4–6, Proposition 2)

This module formalizes Section 3.2 (Theorem 4) and Section 4 (Proposition 2, Theorem 5, Theorem 6)
of Davenport–Nair–Sankaran–Uncu (`arXiv:2302.05813`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Theorem 4** (`thm:FirstEC_BM`, `main.tex:652-659`, Nair 2021 Theorem 26): single equational
  constraint lifting (`firstEC_brownMcCallum`), with compiling counterexamples to the literal
  "pairwise disjoint" (`firstEC_not_pairwise_disjoint_counterexample`) and "exactly one"
  (`firstEC_cases_not_exclusive_counterexample`) wordings.
* **Proposition 2** (`cor:pointcurtaininteraction`, `main.tex:736-738`, Nair 2021 Proposition 6):
  `pointCurtain_interaction` and `resultant_eval_eq_zero_of_hasCurtainAt`.
* **Theorem 5** (`thm:point_curtain_exempt`, `main.tex:743-754`, Nair 2021 Theorem 20):
  `pointCurtain_exempt`.
* **Theorem 6** (`thm:NonPoint`, `main.tex:780-786`, Nair 2021 Theorem 21): cell-wise lifting
  (`nonPointCurtain_cell_lifting`) and global `TauCeti.IsCAD` correctness
  (`nonPointCurtain_cad_correctness`).

## Main results

* `firstEC_brownMcCallum`: Theorem 4 (`thm:FirstEC_BM`).
* `firstEC_not_pairwise_disjoint_counterexample`, `firstEC_cases_not_exclusive_counterexample`:
  witnesses for the two Case-1 wording refinements in Theorems 4 and 8.
* `pointCurtain_interaction`: Proposition 2 (`cor:pointcurtaininteraction`).
* `pointCurtain_exempt`: Theorem 5 (`thm:point_curtain_exempt`).
* `nonPointCurtain_cell_lifting`, `nonPointCurtain_cad_correctness`: Theorem 6 (`thm:NonPoint`).
-/

public section

open Filter Polynomial Real Set TauCeti Topology

namespace Papers.arxiv_2302_05813

/-! ### Part 1: Theorem 4 (Single Equational Constraint Lifting) -/

section Theorem4

variable {n d : ℕ}

/-- **Theorem 4** (`thm:FirstEC_BM`, `main.tex:652-659`, Nair 2021 Theorem 26, repaired): let `A` be
a finite set of pairwise nonassociated irreducible polynomials of positive degree in `xₙ₊₁`,
`E ⊆ A`, `Γ` a finite point set, and `S ⊆ ℝⁿ` a connected analytic submanifold separated from
`P_{BM}^E(A, Γ)_{points}` on which every polynomial in `P_{BM}^E(A, Γ)_{poly}` is lex-least
invariant. Then:
1. `E` admits a common `LazardDelineation` `D_E` on `S` (in particular every `f ∈ E` is Lazard
   delineable on `S`).
2. Either `∏ e ∈ E, ofPolyLast e` has a curtain over `S`, OR every `e ∈ E` has no curtain on `S`,
   the Lazard sections of elements of `E` over `S` are pairwise identical or disjoint, every
   `e ∈ E` is lex-least invariant on every Lazard section of every `e' ∈ E`, and every `g ∈ A \ E`
   is sign-invariant on every Lazard section of every `e ∈ E` (and hence on every section of
   `D_E`). -/
theorem firstEC_brownMcCallum
    {A E : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {T : NullificationTest n}
    {Γ : Finset (Fin (n + 1) → ℝ)} {S : Set (Fin n → ℝ)}
    (hirr : ∀ b ∈ A, Irreducible b) (hdeg : ∀ b ∈ A, 0 < b.natDegree)
    (hnonassoc : ∀ b ∈ A, ∀ b' ∈ A, Associated b b' → b = b')
    (hEA : E ⊆ A)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hsep : IsSeparatedFromPoints S (modifiedBMProjPoints T E Γ))
    (hproj : ∀ q ∈ modifiedBMProjPoly T E E A, IsLexLeastInvariant q S) :
    ∃ D_E : LazardDelineation (fun e : E ↦ ofPolyLast e.1) S,
      (∀ e : E, IsLazardDelineable (ofPolyLast e.1) S) ∧
      (HasCurtainAt (∏ e ∈ E, ofPolyLast e) S ∨
        ((∀ e ∈ E, ¬ HasCurtainAt (ofPolyLast e) S) ∧
         (∀ (e₁ e₂ : E) (D₁ : LazardDelineation (fun _ : Unit ↦ ofPolyLast e₁.1) S)
           (D₂ : LazardDelineation (fun _ : Unit ↦ ofPolyLast e₂.1) S)
           (i : Fin D₁.count) (j : Fin D₂.count),
           (∀ x : S, D₁.root i x = D₂.root j x) ∨ (∀ x : S, D₁.root i x ≠ D₂.root j x)) ∧
         (∀ (e₁ e₂ : E) (D₁ : LazardDelineation (fun _ : Unit ↦ ofPolyLast e₁.1) S)
           (i : Fin D₁.count) (z z' : S × ℝ),
           z ∈ sectionSet D₁.root i → z' ∈ sectionSet D₁.root i →
           lexLeastVal (ofPolyLast e₂.1) (Fin.snoc z.1.1 z.2) =
             lexLeastVal (ofPolyLast e₂.1) (Fin.snoc z'.1.1 z'.2)) ∧
         (∀ (e : E) (g : Polynomial (MvPolynomial (Fin n) ℝ)), g ∈ A \ E →
           ∀ (De : LazardDelineation (fun _ : Unit ↦ ofPolyLast e.1) S) (i : Fin De.count),
             SignInvariant (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) (ofPolyLast g))
               (sectionSet De.root i)) ∧
         (∀ (g : Polynomial (MvPolynomial (Fin n) ℝ)), g ∈ A →
           ∀ (i : Fin D_E.count),
             SignInvariant (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) (ofPolyLast g))
               (sectionSet D_E.root i)))) := by
  have hproj_E : ∀ q ∈ brownMcCallumProjPoly T E E, IsLexLeastInvariant q S := fun q hq ↦
    hproj q (brownMcCallumProjPoly_subset_modifiedBMProjPoly T E E A hq)
  have hsep_E : IsSeparatedFromPoints S (brownMcCallumProjPoints T E Γ) := by
    rwa [modifiedBMProjPoints_eq] at hsep
  obtain ⟨D_E, _, _, hdel_E, hlex_E, hdisj_E⟩ := brownMcCallum_main_lifting
    (fun b hb ↦ hirr b (hEA hb)) (fun b hb ↦ hdeg b (hEA hb))
    (fun b hb b' hb' ↦ hnonassoc b (hEA hb) b' (hEA hb'))
    hS hconn hsep_E hproj_E
  refine ⟨D_E, hdel_E, ?_⟩
  by_cases hcurt : HasCurtainAt (∏ e ∈ E, ofPolyLast e) S
  · exact Or.inl hcurt
  · right
    have hno_each : ∀ e ∈ E, ¬ HasCurtainAt (ofPolyLast e) S := by
      intro e he hce
      apply hcurt
      rw [hasCurtainAt_iff] at hce ⊢
      intro α hα y
      rw [map_prod]
      exact Finset.prod_eq_zero he (hce α hα y)
    have hA : A.IsIrreducibleBasis A := isIrreducibleBasis_self hirr hdeg hnonassoc
    have hsign_diff : ∀ (e : E) (g : Polynomial (MvPolynomial (Fin n) ℝ)), g ∈ A \ E →
        ∀ (De : LazardDelineation (fun _ : Unit ↦ ofPolyLast e.1) S) (i : Fin De.count),
          SignInvariant (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) (ofPolyLast g))
            (sectionSet De.root i) := by
      intro e g hg De i
      obtain ⟨hgA, hgE⟩ := Finset.mem_sdiff.mp hg
      have hne : e.1 ≠ g := fun heq ↦ hgE (heq ▸ e.2)
      have hres_ne : (toPolyLast (ofPolyLast e.1)).resultant (toPolyLast (ofPolyLast g)) ≠ 0 := by
        rw [toPolyLast_ofPolyLast, toPolyLast_ofPolyLast]
        exact hA.isSquarefreeBasis.resultant_ne_zero (hEA e.2) hgA hne
      have hres_inv : IsLexLeastInvariant
          ((toPolyLast (ofPolyLast e.1)).resultant (toPolyLast (ofPolyLast g))) S := by
        rw [toPolyLast_ofPolyLast, toPolyLast_ofPolyLast]
        exact hproj _ (mem_modifiedBMProjPoly.mpr (Or.inr ⟨e.1, e.2, g, hgA, hgE, rfl⟩))
      exact signInvariant_on_lazardSections_of_resultant hconn De (hno_each e.1 e.2)
        hres_ne hres_inv i
    refine ⟨hno_each, hdisj_E, hlex_E, hsign_diff, ?_⟩
    intro g hgA i
    by_cases hgE : g ∈ E
    · exact D_E.signInvariant_sectionSet hconn ⟨g, hgE⟩ i
    · obtain ⟨e, he_pos⟩ := D_E.exists_multiplicity_pos i
      obtain ⟨j, hj⟩ := exists_single_root_eq_of_pos D_E he_pos
      have hsec : sectionSet D_E.root i = sectionSet (lazardDelineation_single D_E e).root j := by
        ext ⟨x, y⟩
        simp only [mem_sectionSet, hj x]
      rw [hsec]
      exact hsign_diff e g (Finset.mem_sdiff.mpr ⟨hgA, hgE⟩)
        (lazardDelineation_single D_E e) j

/-- **Counterexample 1 to Theorem 4 / Theorem 8** (`main.tex:656`, `main.tex:873`):
`f₁(x, y, z) = z - y` and `f₂(x, y, z) = z + y` are monic, irreducible, pairwise nonassociated,
have no curtains over `S = {(x, 0) | x ∈ ℝ}`, and have constant `lc = 1`, `disc = 1`,
`res(f₁, f₂) = 2y` (constant lex-least valuation `(0, 1)` on `S`), yet their Lazard sections over
`S` are **identical** (`{(x, 0, 0)}`), not pairwise disjoint. -/
theorem firstEC_not_pairwise_disjoint_counterexample :
    let f₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 1
    let f₂ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 + MvPolynomial.X 1
    let S : Set (Fin 2 → ℝ) := {α | α 1 = 0}
    ¬ HasCurtainAt f₁ S ∧ ¬ HasCurtainAt f₂ S ∧
    IsLexLeastInvariant ((toPolyLast f₁).resultant (toPolyLast f₂)) S ∧
    ∃ (D₁ : LazardDelineation (fun _ : Unit ↦ f₁) S)
      (D₂ : LazardDelineation (fun _ : Unit ↦ f₂) S)
      (i : Fin D₁.count) (j : Fin D₂.count),
      ∀ x : S, D₁.root i x = D₂.root j x := by
  let f₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 1
  let f₂ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 + MvPolynomial.X 1
  let S : Set (Fin 2 → ℝ) := {α | α 1 = 0}
  have hX2 : toPolyLast (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) = X := by
    rw [toPolyLast_eq, MvPolynomial.rename_X, show (2 : Fin 3) = Fin.last 2 from rfl,
      finSuccEquivLast_last, MvPolynomial.optionEquivLeft_X_none]
  have hX1 : toPolyLast (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) =
      C (MvPolynomial.X (1 : Fin 2)) := by
    rw [toPolyLast_eq, MvPolynomial.rename_X, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
      finSuccEquivLast_castSucc, MvPolynomial.optionEquivLeft_X_some]
  have hf₁_poly : toPolyLast f₁ = X - C (MvPolynomial.X 1) := by
    simp only [f₁, map_sub, hX2, hX1]
  have hf₂_poly : toPolyLast f₂ = X + C (MvPolynomial.X 1) := by
    simp only [f₂, map_add, hX2, hX1]
  have hres : (toPolyLast f₁).resultant (toPolyLast f₂) = 2 * MvPolynomial.X 1 := by
    rw [hf₁_poly, hf₂_poly]
    have hdeg1 : (X + C (MvPolynomial.X 1) : Polynomial (MvPolynomial (Fin 2) ℝ)).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    have hdeg2 : (X - C (MvPolynomial.X 1) : Polynomial (MvPolynomial (Fin 2) ℝ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    change (X - C (MvPolynomial.X 1) : Polynomial (MvPolynomial (Fin 2) ℝ)).resultant
      (X + C (MvPolynomial.X 1))
      (X - C (MvPolynomial.X 1) : Polynomial (MvPolynomial (Fin 2) ℝ)).natDegree
      (X + C (MvPolynomial.X 1) : Polynomial (MvPolynomial (Fin 2) ℝ)).natDegree = _
    rw [hdeg1, hdeg2, Polynomial.resultant_X_sub_C_left (r := MvPolynomial.X 1)
      (g := (X + C (MvPolynomial.X 1) : Polynomial (MvPolynomial (Fin 2) ℝ))) (n := 1)
      (by rw [hdeg1])]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hres_inv : IsLexLeastInvariant ((toPolyLast f₁).resultant (toPolyLast f₂)) S := by
    rw [hres, isLexLeastInvariant_iff]
    intro x hx y hy
    change (2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).lazardValuation x =
      (2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).lazardValuation y
    have hval (α : Fin 2 → ℝ) (hα : α ∈ S) :
        (2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).lazardValuation α =
          ((toLex (Finsupp.single (1 : Fin 2) 1) : Lex (Fin 2 →₀ ℕ)) :
            WithTop (Lex (Fin 2 →₀ ℕ))) := by
      have h2_val : (2 : MvPolynomial (Fin 2) ℝ).lazardValuation α = 0 := by
        rw [MvPolynomial.lazardValuation_eq_zero_iff]
        simp
      rw [MvPolynomial.lazardValuation_mul, h2_val, zero_add]
      have hx0 : α 1 = 0 := hα
      have hXeq : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
          MvPolynomial.X 1 - MvPolynomial.C (α 1) := by simp [hx0]
      rw [hXeq]
      exact MvPolynomial.lazardValuation_X_sub_C α (1 : Fin 2)
    rw [hval x hx, hval y hy]
  let D₁ : LazardDelineation (fun _ : Unit ↦ f₁) S :=
    { nonempty := ⟨0, rfl⟩
      count := 1
      root := fun _ _ ↦ 0
      continuous_root := fun _ ↦ continuous_const
      strictMono_root := fun _ i j hij ↦ absurd hij (by omega)
      exponent := fun _ ↦ 0
      lazardExponent_eq := fun _ x ↦ by
        refine MvPolynomial.lazardExponent_eq_zero_of_eval_ne_zero ?_
        rw [MvPolynomial.eval_optionEquivRight, ← toPolyLast_eq, hf₁_poly]
        simpa using (Polynomial.monic_X_sub_C (x.1 1)).ne_zero
      multiplicity := fun _ _ ↦ 1
      rootMultiplicity_root := fun _ _ x ↦ by
        have h1 : (MvPolynomial.optionEquivRight ℝ (Fin 2)
            (MvPolynomial.rename finSuccEquivLast f₁)).lazardEval (Polynomial.C ∘ x.1) = X := by
          have h := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
            (f := f₁) (α := x.1)
          rw [← toPolyLast_eq, hf₁_poly] at h
          have hx1 : x.1 1 = 0 := x.2
          simpa [hx1] using h (by simp [hx1])
        rw [h1]
        have hX0 : (X : ℝ[X]) = X - C 0 := by simp
        rw [hX0, Polynomial.rootMultiplicity_X_sub_C]
        simp
      exists_root_eq := fun _ x _ t ht ↦ by
        have h1 : (MvPolynomial.optionEquivRight ℝ (Fin 2)
            (MvPolynomial.rename finSuccEquivLast f₁)).lazardEval (Polynomial.C ∘ x.1) = X := by
          have h := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
            (f := f₁) (α := x.1)
          rw [← toPolyLast_eq, hf₁_poly] at h
          have hx1 : x.1 1 = 0 := x.2
          simpa [hx1] using h (by simp [hx1])
        rw [h1, Polynomial.IsRoot.def, Polynomial.eval_X] at ht
        exact ⟨0, ht.symm⟩
      exists_multiplicity_pos := fun _ ↦ ⟨(), by norm_num⟩ }
  let D₂ : LazardDelineation (fun _ : Unit ↦ f₂) S :=
    { nonempty := ⟨0, rfl⟩
      count := 1
      root := fun _ _ ↦ 0
      continuous_root := fun _ ↦ continuous_const
      strictMono_root := fun _ i j hij ↦ absurd hij (by omega)
      exponent := fun _ ↦ 0
      lazardExponent_eq := fun _ x ↦ by
        refine MvPolynomial.lazardExponent_eq_zero_of_eval_ne_zero ?_
        rw [MvPolynomial.eval_optionEquivRight, ← toPolyLast_eq, hf₂_poly]
        simpa using (Polynomial.monic_X_add_C (x.1 1)).ne_zero
      multiplicity := fun _ _ ↦ 1
      rootMultiplicity_root := fun _ _ x ↦ by
        have h2 : (MvPolynomial.optionEquivRight ℝ (Fin 2)
            (MvPolynomial.rename finSuccEquivLast f₂)).lazardEval (Polynomial.C ∘ x.1) = X := by
          have h := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
            (f := f₂) (α := x.1)
          rw [← toPolyLast_eq, hf₂_poly] at h
          have hx1 : x.1 1 = 0 := x.2
          simpa [hx1] using h (by simp [hx1])
        rw [h2]
        have hX0 : (X : ℝ[X]) = X - C 0 := by simp
        rw [hX0, Polynomial.rootMultiplicity_X_sub_C]
        simp
      exists_root_eq := fun _ x _ t ht ↦ by
        have h2 : (MvPolynomial.optionEquivRight ℝ (Fin 2)
            (MvPolynomial.rename finSuccEquivLast f₂)).lazardEval (Polynomial.C ∘ x.1) = X := by
          have h := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
            (f := f₂) (α := x.1)
          rw [← toPolyLast_eq, hf₂_poly] at h
          have hx1 : x.1 1 = 0 := x.2
          simpa [hx1] using h (by simp [hx1])
        rw [h2, Polynomial.IsRoot.def, Polynomial.eval_X] at ht
        exact ⟨0, ht.symm⟩
      exists_multiplicity_pos := fun _ ↦ ⟨(), by norm_num⟩ }
  refine ⟨?_, ?_, hres_inv, D₁, D₂, (0 : Fin 1), (0 : Fin 1), fun _ ↦ rfl⟩
  · intro hc
    have h0 := hasCurtainAt_iff.mp hc 0 rfl 1
    simp only [map_sub, MvPolynomial.eval_X] at h0
    have h2 : (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (1 : ℝ)) (2 : Fin 3) = 1 :=
      Fin.snoc_last (α := fun _ ↦ ℝ) (1 : ℝ) (0 : Fin 2 → ℝ)
    have h1 : (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (1 : ℝ)) (1 : Fin 3) = 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) (1 : ℝ) (0 : Fin 2 → ℝ) (1 : Fin 2)
    rw [h2, h1] at h0
    norm_num at h0
  · intro hc
    have h0 := hasCurtainAt_iff.mp hc 0 rfl 1
    simp only [map_add, MvPolynomial.eval_X] at h0
    have h2 : (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (1 : ℝ)) (2 : Fin 3) = 1 :=
      Fin.snoc_last (α := fun _ ↦ ℝ) (1 : ℝ) (0 : Fin 2 → ℝ)
    have h1 : (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (1 : ℝ)) (1 : Fin 3) = 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) (1 : ℝ) (0 : Fin 2 → ℝ) (1 : Fin 2)
    rw [h2, h1] at h0
    norm_num at h0

/-- **Counterexample 2 to Theorem 4 / Theorem 8** (`main.tex:653`, `main.tex:870`):
for `f(x, y, z) = x(z - 1) + y(z - 2)` (`E = {f}`), `g(x, y, z) = z` (`A \ E = {g}`), and the
connected singleton `S = {(0, 0)}`, **both** alternative (1) (`f` has a curtain over `S`) **and**
alternative (2) (`f` is Lazard delineable on `S`, sections are trivially pairwise disjoint, `f` is
lex-least invariant and `g` is sign-invariant on every Lazard section of `f` over `S`) hold
simultaneously. -/
theorem firstEC_cases_not_exclusive_counterexample :
    let f : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.X 0 * (MvPolynomial.X 2 - 1) + MvPolynomial.X 1 * (MvPolynomial.X 2 - 2)
    let g : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
    let S : Set (Fin 2 → ℝ) := {0}
    HasCurtainAt f S ∧
    ∃ Df : LazardDelineation (fun _ : Unit ↦ f) S,
      (∀ i : Fin Df.count, SignInvariant
        (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) g) (sectionSet Df.root i)) ∧
      (∀ (i : Fin Df.count) (z z' : S × ℝ),
        z ∈ sectionSet Df.root i → z' ∈ sectionSet Df.root i →
        lexLeastVal f (Fin.snoc z.1.1 z.2) = lexLeastVal f (Fin.snoc z'.1.1 z'.2)) := by
  let f : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 0 * (MvPolynomial.X 2 - 1) + MvPolynomial.X 1 * (MvPolynomial.X 2 - 2)
  let g : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
  let S : Set (Fin 2 → ℝ) := {0}
  refine ⟨?_, lazardDelineation_singleton (fun _ : Unit ↦ f) 0, ?_, ?_⟩
  · rw [hasCurtainAt_iff]
    intro α hα y
    rw [mem_singleton_iff.mp hα]
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, MvPolynomial.eval_X]
    have h0 : (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) y) (0 : Fin 3) = 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) y (0 : Fin 2 → ℝ) (0 : Fin 2)
    have h1 : (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) y) (1 : Fin 3) = 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ ℝ) y (0 : Fin 2 → ℝ) (1 : Fin 2)
    rw [h0, h1]
    ring
  · intro i
    refine Set.Subsingleton.signInvariant fun z hz z' hz' ↦ ?_
    have hz1 : z.1 = z'.1 := Subtype.ext ((mem_singleton_iff.mp z.1.2).trans
      (mem_singleton_iff.mp z'.1.2).symm)
    have hz2 : z.2 = z'.2 := by
      rw [mem_sectionSet] at hz hz'
      rw [← hz, ← hz', hz1]
    exact Prod.ext hz1 hz2
  · intro i z z' hz hz'
    exact (lazardDelineation_singleton (fun _ : Unit ↦ f)
      0).lazardValuation_snoc_eq_of_mem_sectionSet () hz hz'

end Theorem4

/-! ### Part 2: Point Curtains (Proposition 2 and Theorem 5) -/

section PointCurtains

variable {n : ℕ}

/-- If `f` has a curtain at `α` and `g` has positive degree in `xₙ₊₁`, then the resultant
`res(f, g)` vanishes at `α`. -/
theorem resultant_eval_eq_zero_of_hasCurtainAt
    {f g : MvPolynomial (Fin (n + 1)) ℝ} {α : Fin n → ℝ}
    (hg_deg : 0 < (toPolyLast g).natDegree)
    (hcurt : HasCurtainAt f {α}) :
    MvPolynomial.eval α ((toPolyLast f).resultant (toPolyLast g)) = 0 := by
  have h0 : (toPolyLast f).map (MvPolynomial.eval α) = 0 :=
    (hasCurtainAt_iff_map_eval_eq_zero f {α}).mp hcurt α (mem_singleton α)
  have hmap := Polynomial.resultant_map_map (MvPolynomial.eval α)
    (f := toPolyLast f) (g := toPolyLast g)
    (m := (toPolyLast f).natDegree) (n := (toPolyLast g).natDegree)
  rw [← hmap, h0, Polynomial.resultant_zero_left, zero_pow hg_deg.ne', zero_mul]

/-- **Proposition 2** (`cor:pointcurtaininteraction`, `main.tex:736-738`, Nair 2021 Proposition 6):
if `V_f` contains a curtain at `α`, then `V_g` either contains a curtain at `α` or intersects
`V_f` at finitely many points over `α`, and the intersection fiber over `α` coincides with the zero
set of `g(α, ·)`. Note that `res(f, g)(α) = 0` follows automatically from
`resultant_eval_eq_zero_of_hasCurtainAt` when `deg_{xₙ₊₁}(g) > 0` and is not needed for
finiteness. -/
theorem pointCurtain_interaction
    {f g : MvPolynomial (Fin (n + 1)) ℝ} {α : Fin n → ℝ}
    (hcurt : HasCurtainAt f {α}) :
    (HasCurtainAt g {α} ∨
      {y : ℝ | MvPolynomial.eval (Fin.snoc α y) f = 0 ∧
        MvPolynomial.eval (Fin.snoc α y) g = 0}.Finite) ∧
    {y : ℝ | MvPolynomial.eval (Fin.snoc α y) f = 0 ∧
      MvPolynomial.eval (Fin.snoc α y) g = 0} =
      {y : ℝ | MvPolynomial.eval (Fin.snoc α y) g = 0} := by
  refine ⟨?_, ?_⟩
  · by_cases hg : HasCurtainAt g {α}
    · exact Or.inl hg
    · right
      have hne : (toPolyLast g).map (MvPolynomial.eval α) ≠ 0 := by
        intro h0
        apply hg
        rw [hasCurtainAt_iff_map_eval_eq_zero]
        intro β hβ
        rw [mem_singleton_iff.mp hβ]
        exact h0
      refine (((toPolyLast g).map (MvPolynomial.eval α)).roots.toFinset.finite_toSet).subset
        fun y hy ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        ← eval_snoc_eq_eval_map_toPolyLast]
      exact hy.2
  · ext y
    exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨hasCurtainAt_iff.mp hcurt α (mem_singleton α) y, hy⟩⟩

/-- **Theorem 5** (`thm:point_curtain_exempt`, `main.tex:743-754`, Nair 2021 Theorem 20): over a
point cell `{α}` (such as a point-curtain foot in `P_{BM}^E({f, g}, Γ)_{points}`), for nonzero `f`,
`g` is sign-invariant in every section and sector of the Lazard stack of `f * g` (whose roots are
precisely the roots of `f_α * g_α`). -/
theorem pointCurtain_exempt
    {f g : MvPolynomial (Fin (n + 1)) ℝ} {α : Fin n → ℝ}
    (hf : f ≠ 0) :
    ∃ D : LazardDelineation (fun _ : Unit ↦ f * g) {α},
      (∀ i : Fin D.count,
        SignInvariant (fun z : ({α} : Set (Fin n → ℝ)) × ℝ ↦
          MvPolynomial.eval (Fin.snoc z.1.1 z.2) g) (sectionSet D.root i)) ∧
      (∀ j : Fin (D.count + 1),
        SignInvariant (fun z : ({α} : Set (Fin n → ℝ)) × ℝ ↦
          MvPolynomial.eval (Fin.snoc z.1.1 z.2) g) (sectorSet D.root j)) := by
  let D : LazardDelineation (fun _ : Unit ↦ f * g) {α} :=
    lazardDelineation_singleton (fun _ : Unit ↦ f * g) α
  refine ⟨D, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine Set.Subsingleton.signInvariant fun z hz z' hz' ↦ ?_
    have hz1 : z.1 = z'.1 := Subtype.ext ((mem_singleton_iff.mp z.1.2).trans
      (mem_singleton_iff.mp z'.1.2).symm)
    have hz2 : z.2 = z'.2 := by
      rw [mem_sectionSet] at hz hz'
      rw [← hz, ← hz', hz1]
    exact Prod.ext hz1 hz2
  · by_cases hg_curt : HasCurtainAt g {α}
    · rw [TauCeti.signInvariant_def]
      intro z _ z' _
      have hz0 : MvPolynomial.eval (Fin.snoc z.1.1 z.2) g = 0 :=
        hasCurtainAt_iff.mp hg_curt z.1.1 z.1.2 z.2
      have hz'0 : MvPolynomial.eval (Fin.snoc z'.1.1 z'.2) g = 0 :=
        hasCurtainAt_iff.mp hg_curt z'.1.1 z'.1.2 z'.2
      rw [hz0, hz'0]
    · have hg_ne : g ≠ 0 := fun h0 ↦ hg_curt (h0 ▸ hasCurtainAt_zero {α})
      have hfg_ne : f * g ≠ 0 := mul_ne_zero hf hg_ne
      have hg_res : lazardResidue g α = (toPolyLast g).map (MvPolynomial.eval α) :=
        lazardResidue_eq_map_of_not_curtain hg_curt
      have : PreconnectedSpace ({α} : Set (Fin n → ℝ)) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_singleton
      have hconn_sec : IsPreconnected (sectorSet D.root j) :=
        isPreconnected_sectorSet D.continuous_root D.strictMono_root j
      have hcont : ContinuousOn (fun z : ({α} : Set (Fin n → ℝ)) × ℝ ↦
          MvPolynomial.eval (Fin.snoc z.1.1 z.2) g) (sectorSet D.root j) :=
        ((MvPolynomial.continuous_eval (p := g)).comp
          ((continuous_subtype_val.comp continuous_fst).finSnoc
            (A := fun _ ↦ ℝ) continuous_snd)).continuousOn
      refine hconn_sec.signInvariant_of_eq_zero_iff hcont fun z hz z' hz' ↦ ?_
      have hne_sec (w : ({α} : Set (Fin n → ℝ)) × ℝ) (hw : w ∈ sectorSet D.root j) :
          MvPolynomial.eval (Fin.snoc w.1.1 w.2) g ≠ 0 := by
        intro h0
        have hw1 : w.1.1 = α := mem_singleton_iff.mp w.1.2
        have hroot_g : (lazardResidue g α).IsRoot w.2 := by
          rw [hg_res, Polynomial.IsRoot.def, ← eval_snoc_eq_eval_map_toPolyLast]
          rw [hw1] at h0
          exact h0
        have hroot_fg : (lazardResidue (f * g) α).IsRoot w.2 := by
          rw [lazardResidue_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hroot_g.eq_zero,
            mul_zero]
        have hmult0 := D.rootMultiplicity_eq_zero_of_mem_sectorSet () hw
        rw [hw1, ← toMvPolyPoly_eq, ← lazardResidue_eq] at hmult0
        have hpos := (Polynomial.rootMultiplicity_pos (lazardResidue_ne_zero hfg_ne α)).mpr hroot_fg
        omega
      exact iff_of_false (hne_sec z hz) (hne_sec z' hz')

end PointCurtains

/-! ### Part 3: Theorem 6 (Non-Point Curtains and Global CAD Correctness) -/

section Theorem6

variable {n : ℕ}

/-- Helper: lex-least invariance on a preconnected set implies sign invariance. -/
private theorem signInvariant_eval_of_lexLeastInvariant {n : ℕ}
    {p : MvPolynomial (Fin n) ℝ} {C : Set (Fin n → ℝ)}
    (hconn : IsPreconnected C) (hinv : IsLexLeastInvariant p C) :
    SignInvariant (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) C := by
  refine hconn.signInvariant_of_eq_zero_iff (MvPolynomial.continuous_eval (p := p)).continuousOn
    fun x hx y hy ↦ ?_
  have hval := isLexLeastInvariant_iff.mp hinv x hx y hy
  rw [← not_iff_not]
  change (MvPolynomial.eval x p ≠ 0) ↔ (MvPolynomial.eval y p ≠ 0)
  rw [← MvPolynomial.lazardValuation_eq_zero_iff, ← MvPolynomial.lazardValuation_eq_zero_iff]
  exact ⟨fun h ↦ hval.symm.trans h, fun h ↦ hval.trans h⟩

/-- Helper: reindexing section functions via `Fin.cast` preserves `stackCells`. -/
private theorem stackCells_eq_of_root_cast {n k₁ k₂ : ℕ} {C : Set (Fin n → ℝ)}
    {θ₁ : Fin k₁ → C → ℝ} {θ₂ : Fin k₂ → C → ℝ} (hk : k₁ = k₂)
    (hθ : ∀ (i : Fin k₁) (x : C), θ₁ i x = θ₂ (Fin.cast hk i) x) :
    stackCells C θ₂ = stackCells C θ₁ := by
  subst hk
  have heq : θ₁ = θ₂ := by funext i x; exact hθ i x
  rw [heq]

/-- Helper: `toPolyLast (∏ e ∈ E, ofPolyLast e) = ∏ e ∈ E, e`. -/
private theorem toPolyLast_ofPolyLast_prod {R : Type*} [CommRing R] {m : ℕ}
    (E : Finset (Polynomial (MvPolynomial (Fin m) R))) :
    toPolyLast (∏ e ∈ E, ofPolyLast e) = ∏ e ∈ E, e := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun e _ ↦ toPolyLast_ofPolyLast e

/-- **Theorem 6, Cell-Wise Lifting** (`thm:NonPoint`, `main.tex:780-786`, Nair 2021 Theorem 21):
for an equational constraint `f` and additional constraints `g₁, ..., gₘ` over a connected
analytic submanifold base cell `C ⊆ ℝⁿ`:
- If `f` has no curtain on `C` and `P_{BM}^E` is lex-least invariant on `C` (and `C` is separated
  from `P_{BM, points}^E`), the Lazard stack of `f` over `C` makes `f` sign-invariant on all cells
  and makes every `gⱼ` sign-invariant on every cell where `f = 0`.
- If `C` is a point cell (`C.Subsingleton`), the Lazard stack of `(f, g₁, ..., gₘ)` over `C` makes
  `f` and every `gⱼ` sign-invariant on all cells.
- If `f` has a curtain on `C` and `P_{BM}({g₁, ..., gₘ})` is lex-least invariant on `C` (and `C`
  is separated from its points part), the Lazard stack of `(g₁, ..., gₘ)` over `C` makes `f = 0`
  and every `gⱼ` lex-least invariant (hence sign-invariant) on all cells. -/
theorem nonPointCurtain_cell_lifting {d m : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} {G : Fin m → MvPolynomial (Fin (n + 1)) ℝ}
    {A E B_G : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    {T : NullificationTest n} {Γ : Finset (Fin (n + 1) → ℝ)} {C : Set (Fin n → ℝ)}
    (hA : ({toPolyLast f} ∪ Finset.univ.image (fun j ↦ toPolyLast (G j))).IsIrreducibleBasis A)
    (hE : ({toPolyLast f} : Finset _).IsIrreducibleBasis E)
    (hEA : E ⊆ A)
    (hBG : (Finset.univ.image (fun j ↦ toPolyLast (G j))).IsIrreducibleBasis B_G)
    (hC : IsAnalyticSubmanifold d C) (hconn : IsPreconnected C)
    (hC_semi : IsSemialgebraic C)
    (hsep_E : IsSeparatedFromPoints C (modifiedBMProjPoints T E Γ))
    (hproj_E : ∀ q ∈ modifiedBMProjPoly T ({toPolyLast f} ∪ E) E A, IsLexLeastInvariant q C)
    (hcont_G : ∀ j : Fin m, IsLexLeastInvariant (mvContent (toPolyLast (G j))) C)
    (hcurt_ref : HasCurtainAt f C → ¬ C.Subsingleton →
      IsSeparatedFromPoints C (brownMcCallumProjPoints T B_G Γ) ∧
      ∀ q ∈ brownMcCallumProjPoly T (Finset.univ.image fun j ↦ toPolyLast (G j)) B_G,
        IsLexLeastInvariant q C) :
    ∃ (k : ℕ) (θ : Fin k → C → ℝ),
      IsSemialgebraicStack C θ ∧
      (∀ E' ∈ stackCells C θ, ∃ d', IsAnalyticSubmanifold d' E') ∧
      (∀ E' ∈ stackCells C θ,
        SignInvariant (fun x ↦ MvPolynomial.eval x (MvPolynomial.rename (finRotate (n + 1)) f))
          E') ∧
      (∀ E' ∈ stackCells C θ,
        (∃ x ∈ E', MvPolynomial.eval x (MvPolynomial.rename (finRotate (n + 1)) f) = 0) →
        ∀ j : Fin m, SignInvariant
          (fun x ↦ MvPolynomial.eval x (MvPolynomial.rename (finRotate (n + 1)) (G j))) E') := by
  classical
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvNormalizedGCDMonoid n
  have heval_rot (p : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) (y : ℝ) :
      MvPolynomial.eval (Fin.cons y x) (MvPolynomial.rename (finRotate (n + 1)) p) =
        MvPolynomial.eval (Fin.snoc x y) p := by
    rw [MvPolynomial.eval_rename]
    have hfun : Fin.cons y x ∘ finRotate (n + 1) = Fin.snoc x y := by
      funext i
      cases i using Fin.lastCases with
      | last => simp
      | cast j => simp
    rw [hfun]
  have hcont_f : IsLexLeastInvariant (toPolyLast f).content C := by
    have := hproj_E _ (mem_modifiedBMProjPoly.mpr (Or.inl (mem_brownMcCallumProjPoly.mpr
      (Or.inl ⟨toPolyLast f, Finset.mem_union_left _ (Finset.mem_singleton_self _), rfl⟩))))
    rwa [mvContent_eq] at this
  have hproj_EE : ∀ q ∈ modifiedBMProjPoly T E E A, IsLexLeastInvariant q C := by
    intro q hq
    refine hproj_E q ?_
    rcases mem_modifiedBMProjPoly.mp hq with hBM | hres
    · refine mem_modifiedBMProjPoly.mpr (Or.inl ?_)
      rcases mem_brownMcCallumProjPoly.mp hBM with ⟨p, hp, rfl⟩ | h2 | h3 | h4 | h5
      · exact mem_brownMcCallumProjPoly.mpr (Or.inl ⟨p, Finset.mem_union_right _ hp, rfl⟩)
      · exact mem_brownMcCallumProjPoly.mpr (Or.inr (Or.inl h2))
      · exact mem_brownMcCallumProjPoly.mpr (Or.inr (Or.inr (Or.inl h3)))
      · exact mem_brownMcCallumProjPoly.mpr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      · exact mem_brownMcCallumProjPoly.mpr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
    · exact mem_modifiedBMProjPoly.mpr (Or.inr hres)
  -- Case 1: Singleton (point) cell `C`.
  by_cases hsub : C.Subsingleton
  · let fam : Option (Fin m) → MvPolynomial (Fin (n + 1)) ℝ := fun o ↦ Option.elim o f G
    obtain ⟨D⟩ := nonempty_lazardDelineation_subsingleton fam hC.nonempty hsub
    refine ⟨D.count, D.root, D.isSemialgebraicStack hC_semi,
      fun E' hE' ↦ (D.exists_isAnalyticSubmanifold_of_mem_stackCells hC hE').imp fun _ h ↦ h.2,
      fun E' hE' ↦ D.signInvariant_rename_finRotate_of_mem_stackCells hconn none hE',
      fun E' hE' _ j ↦ D.signInvariant_rename_finRotate_of_mem_stackCells hconn (some j) hE'⟩
  -- Case 2: Non-singleton curtain cell of `f` -> lift via `B_G` using Theorem 3.
  by_cases hcurt : HasCurtainAt f C
  · obtain ⟨hsep_G, hproj_G⟩ := hcurt_ref hcurt hsub
    obtain ⟨D_G_fin⟩ := brownMcCallum_family_delineable hBG hC hconn hsep_G hproj_G
    let idxG : Fin m → (Finset.univ.image fun j : Fin m ↦ toPolyLast (G j)) :=
      fun j ↦ ⟨toPolyLast (G j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    let D_G := lazardDelineation_reindex D_G_fin idxG
    have hD_G_eq : (fun x : Finset.univ.image (fun j : Fin m ↦ toPolyLast (G j)) ↦
        ofPolyLast x.1) ∘ idxG = G := by
      funext j; exact ofPolyLast_toPolyLast (G j)
    rw [hD_G_eq] at D_G
    refine ⟨D_G.count, D_G.root, D_G.isSemialgebraicStack hC_semi,
      fun E' hE' ↦ (D_G.exists_isAnalyticSubmanifold_of_mem_stackCells hC hE').imp fun _ h ↦ h.2,
      fun E' hE' ↦ ?_,
      fun E' hE' _ j ↦ D_G.signInvariant_rename_finRotate_of_mem_stackCells hconn j hE'⟩
    have hzero_on (z : Fin (n + 1) → ℝ) (hz : z ∈ E') :
        MvPolynomial.eval z (MvPolynomial.rename (finRotate (n + 1)) f) = 0 := by
      have htail : Fin.tail z ∈ C := by
        rcases mem_stackCells.mp hE' with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · obtain ⟨⟨c, r⟩, -, rfl⟩ := hz; simpa only [TauCeti.tail_cylinder] using c.2
        · obtain ⟨⟨c, r⟩, -, rfl⟩ := hz; simpa only [TauCeti.tail_cylinder] using c.2
      rw [← Fin.cons_self_tail z, heval_rot]
      exact hasCurtainAt_iff.mp hcurt (Fin.tail z) htail (z 0)
    rw [TauCeti.signInvariant_def]
    intro x hx y hy
    rw [hzero_on x hx, hzero_on y hy]
  -- Case 3: No curtain of `f` on `C` -> lift via `D_E` (Theorem 4).
  obtain ⟨D_E, -, hcases⟩ := firstEC_brownMcCallum hA.irreducible hA.natDegree_pos
    hA.eq_of_associated hEA hC hconn hsep_E hproj_EE
  have hno_prodE : ¬ HasCurtainAt (∏ e ∈ E, ofPolyLast e) C := by
    intro hc_prod
    apply hcurt
    have hex_e : ∃ e ∈ E, HasCurtainAt (ofPolyLast e) C := by
      by_contra! hno_all
      obtain ⟨α₀, hα₀⟩ := hC.nonempty
      have h0 := (hasCurtainAt_iff_map_eval_eq_zero _ _).mp hc_prod α₀ hα₀
      rw [toPolyLast_ofPolyLast_prod] at h0
      simp only [Polynomial.map_prod] at h0
      obtain ⟨e, he, he0⟩ := Finset.prod_eq_zero_iff.mp h0
      have hne_e : ofPolyLast e ≠ 0 :=
        (map_ne_zero_iff _ (ofPolyLast (n := n) (R := ℝ)).injective).mpr
          (hE.irreducible e he).ne_zero
      have hcurt_e_or := IsLazardDelineable.curtain_or_no_curtain hne_e
        (isLazardDelineable_iff.mpr ⟨lazardDelineation_single D_E ⟨e, he⟩⟩)
      rcases hcurt_e_or with hc_e | hno_e
      · exact hno_all e he hc_e
      · apply hno_e α₀ hα₀
        rw [hasCurtainAt_iff_map_eval_eq_zero]
        intro β hβ
        rw [mem_singleton_iff.mp hβ, toPolyLast_ofPolyLast]
        exact he0
    obtain ⟨e, he, hce⟩ := hex_e
    obtain ⟨f', hf', -, he_dvd⟩ := hE.exists_dvd e he
    rw [Finset.mem_singleton.mp hf'] at he_dvd
    obtain ⟨q, hq⟩ := he_dvd
    rw [hasCurtainAt_iff_map_eval_eq_zero] at hce ⊢
    intro α hα
    have hce_α := hce α hα
    rw [toPolyLast_ofPolyLast] at hce_α
    rw [hq, Polynomial.map_mul, hce_α, zero_mul]
  rcases hcases with hc_prod | ⟨hno_each, -, -, -, hsign_A⟩
  · exact absurd hc_prod hno_prodE
  let D_E' : LazardDelineation (fun e : E ↦ MvPolynomial.rename finSuccEquivLast.symm
      ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm e.1)) C :=
    { nonempty := D_E.nonempty
      count := D_E.count
      root := D_E.root
      continuous_root := D_E.continuous_root
      strictMono_root := D_E.strictMono_root
      exponent := D_E.exponent
      lazardExponent_eq := fun e x ↦ by
        simpa only [ofPolyLast_eq] using D_E.lazardExponent_eq e x
      multiplicity := D_E.multiplicity
      rootMultiplicity_root := fun e i x ↦ by
        simpa only [ofPolyLast_eq] using D_E.rootMultiplicity_root e i x
      exists_root_eq := fun e x h0 t ht ↦ by
        refine D_E.exists_root_eq e x ?_ t ?_
        · simpa only [ofPolyLast_eq] using h0
        · simpa only [ofPolyLast_eq] using ht
      exists_multiplicity_pos := D_E.exists_multiplicity_pos }
  let D_f_fin := D_E'.ofIrreducibleBasis hE fun p hp x hx y hy ↦ by
    rw [Finset.mem_singleton.mp hp]
    exact isLexLeastInvariant_iff.mp hcont_f x hx y hy
  have hD_f_count : D_f_fin.count = D_E.count := LazardDelineation.ofIrreducibleBasis_count ..
  refine ⟨D_E.count, D_E.root, D_E.isSemialgebraicStack hC_semi,
    fun E' hE' ↦ (D_E.exists_isAnalyticSubmanifold_of_mem_stackCells hC hE').imp fun _ h ↦ h.2,
    fun E' hE' ↦ ?_, fun E' hE' hex0 j ↦ ?_⟩
  · have hcells_eq : stackCells C D_E.root = stackCells C D_f_fin.root :=
      stackCells_eq_of_root_cast hD_f_count fun i x ↦
        LazardDelineation.ofIrreducibleBasis_root ..
    rw [hcells_eq] at hE'
    have hsi := D_f_fin.signInvariant_rename_finRotate_of_mem_stackCells hconn
      ⟨toPolyLast f, Finset.mem_singleton_self _⟩ hE'
    have hfeq : MvPolynomial.rename finSuccEquivLast.symm
        ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm (toPolyLast f)) = f := by
      rw [← ofPolyLast_eq, ofPolyLast_toPolyLast]
    simpa only [hfeq] using hsi
  · rcases mem_stackCells.mp hE' with ⟨i, rfl⟩ | ⟨jsec, rfl⟩
    · obtain ⟨u, exp, hGfac⟩ := hA.isSquarefreeBasis.exists_eq_C_content_mul_unit_mul_prod
        (f := toPolyLast (G j))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      have hG_eq : G j =
          ofPolyLast (Polynomial.C ((toPolyLast (G j)).content * (u : MvPolynomial (Fin n) ℝ))) *
            ∏ b ∈ A, (ofPolyLast b) ^ exp b := by
        have h := congrArg ofPolyLast hGfac
        rw [ofPolyLast_toPolyLast, map_mul, map_prod] at h
        simpa only [map_pow] using h
      have hsign_cont : SignInvariant (fun z : C × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2)
          (ofPolyLast (Polynomial.C ((toPolyLast (G j)).content *
            (u : MvPolynomial (Fin n) ℝ))))) (sectionSet D_E.root i) := by
        have hval_eq (z : C × ℝ) : MvPolynomial.eval (Fin.snoc z.1.1 z.2)
            (ofPolyLast (Polynomial.C ((toPolyLast (G j)).content *
              (u : MvPolynomial (Fin n) ℝ)))) =
            MvPolynomial.eval z.1.1 (toPolyLast (G j)).content *
              MvPolynomial.eval z.1.1 (u : MvPolynomial (Fin n) ℝ) := by
          rw [eval_snoc_eq_eval_map_toPolyLast, toPolyLast_ofPolyLast, Polynomial.map_C,
            Polynomial.eval_C, map_mul]
        have hsi_c : SignInvariant (fun x : Fin n → ℝ ↦
            MvPolynomial.eval x (toPolyLast (G j)).content) C :=
          signInvariant_eval_of_lexLeastInvariant hconn (by
            have := hcont_G j; rwa [mvContent_eq] at this)
        have hsi_u : SignInvariant (fun x : Fin n → ℝ ↦
            MvPolynomial.eval x (u : MvPolynomial (Fin n) ℝ)) C := by
          refine signInvariant_eval_of_lexLeastInvariant hconn (isLexLeastInvariant_iff.mpr ?_)
          intro x _ y _
          have h0 : ∀ α : Fin n → ℝ,
              (u : MvPolynomial (Fin n) ℝ).lazardValuation α = 0 := fun α ↦ by
            rw [MvPolynomial.lazardValuation_eq_zero_iff]
            intro hev
            have h1 := congrArg (MvPolynomial.eval α) u.mul_inv
            rw [map_mul, map_one, hev, zero_mul] at h1
            exact zero_ne_one h1
          change (u : MvPolynomial (Fin n) ℝ).lazardValuation x =
            (u : MvPolynomial (Fin n) ℝ).lazardValuation y
          rw [h0 x, h0 y]
        have hmaps : Set.MapsTo (fun z : C × ℝ ↦ z.1.1) (sectionSet D_E.root i) C :=
          fun z _ ↦ z.1.2
        exact ((hsi_c.comp hmaps).mul (hsi_u.comp hmaps)).congr fun z _ ↦ (hval_eq z).symm
      have hsign_prod : SignInvariant (fun z : C × ℝ ↦
          ∏ b ∈ A, (MvPolynomial.eval (Fin.snoc z.1.1 z.2) (ofPolyLast b)) ^ exp b)
          (sectionSet D_E.root i) :=
        TauCeti.signInvariant_finsetProd A fun b hb ↦ (hsign_A b hb i).pow (exp b)
      have hsign_sec : SignInvariant (fun z : C × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) (G j))
          (sectionSet D_E.root i) :=
        (hsign_cont.mul hsign_prod).congr fun z _ ↦ by
          dsimp only
          conv_rhs => rw [hG_eq, map_mul, map_prod]
          congr 1
          exact Finset.prod_congr rfl fun b _ ↦ (map_pow _ _ _).symm
      rw [TauCeti.signInvariant_image]
      exact hsign_sec.congr fun z _ ↦ by
        simp only [Function.comp_apply, TauCeti.cylinder_def, heval_rot]
    · exfalso
      obtain ⟨x, hx, hfx0⟩ := hex0
      obtain ⟨z, hz, rfl⟩ := hx
      rw [TauCeti.cylinder_def, heval_rot] at hfx0
      obtain ⟨u, exp, hffac⟩ := hE.isSquarefreeBasis.exists_eq_C_content_mul_unit_mul_prod
        (f := toPolyLast f) (Finset.mem_singleton_self _)
      have hcont_ne : MvPolynomial.eval z.1.1 (toPolyLast f).content ≠ 0 := by
        intro hc0
        apply hcurt
        rw [hasCurtainAt_iff_map_eval_eq_zero]
        intro α hα
        have hα0 : MvPolynomial.eval α (toPolyLast f).content = 0 := by
          by_contra hne
          have hv0 : (toPolyLast f).content.lazardValuation α = 0 :=
            (MvPolynomial.lazardValuation_eq_zero_iff).mpr hne
          have hveq : (toPolyLast f).content.lazardValuation α =
              (toPolyLast f).content.lazardValuation z.1.1 :=
            isLexLeastInvariant_iff.mp hcont_f α hα z.1.1 z.1.2
          exact ((MvPolynomial.lazardValuation_eq_zero_iff).mp (hveq.symm.trans hv0)) hc0
        rw [hffac, Polynomial.map_mul, Polynomial.map_C, map_mul, hα0, zero_mul, map_zero,
          zero_mul]
      have hu_ne : MvPolynomial.eval z.1.1 (u : MvPolynomial (Fin n) ℝ) ≠ 0 := by
        intro hu0
        have h1 := congrArg (MvPolynomial.eval z.1.1) u.mul_inv
        rw [map_mul, map_one, hu0, zero_mul] at h1
        exact zero_ne_one h1
      rw [eval_snoc_eq_eval_map_toPolyLast, hffac, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_C, map_mul, Polynomial.map_prod, Polynomial.eval_prod]
        at hfx0
      have hprod0 : ∏ e ∈ E, ((e ^ exp e).map (MvPolynomial.eval z.1.1)).eval z.2 = 0 :=
        (mul_eq_zero.mp hfx0).resolve_left (mul_ne_zero hcont_ne hu_ne)
      obtain ⟨e, he, he0⟩ := Finset.prod_eq_zero_iff.mp hprod0
      rw [Polynomial.map_pow, Polynomial.eval_pow] at he0
      have he_root : ((e.map (MvPolynomial.eval z.1.1))).IsRoot z.2 := eq_zero_of_pow_eq_zero he0
      have hres_e : lazardResidue (ofPolyLast e) z.1.1 = e.map (MvPolynomial.eval z.1.1) := by
        have hno_pt : ¬ HasCurtainAt (ofPolyLast e) {z.1.1} := by
          have hne_e : ofPolyLast e ≠ 0 :=
            (map_ne_zero_iff _ (ofPolyLast (n := n) (R := ℝ)).injective).mpr
              (hE.irreducible e he).ne_zero
          exact ((IsLazardDelineable.curtain_or_no_curtain hne_e
            (isLazardDelineable_iff.mpr ⟨lazardDelineation_single D_E ⟨e, he⟩⟩)).resolve_left
              (hno_each e he)) z.1.1 z.1.2
        simpa only [toPolyLast_ofPolyLast] using lazardResidue_eq_map_of_not_curtain hno_pt
      have hmult0 : (e.map (MvPolynomial.eval z.1.1)).rootMultiplicity z.2 = 0 := by
        have hm := D_E.rootMultiplicity_eq_zero_of_mem_sectorSet ⟨e, he⟩ hz
        dsimp only at hm
        rwa [← toMvPolyPoly_eq, ← lazardResidue_eq, hres_e] at hm
      have hne_res : e.map (MvPolynomial.eval z.1.1) ≠ 0 := by
        rw [← hres_e]
        exact lazardResidue_ne_zero
          ((map_ne_zero_iff _ (ofPolyLast (n := n) (R := ℝ)).injective).mpr
            (hE.irreducible e he).ne_zero) z.1.1
      have hpos := (Polynomial.rootMultiplicity_pos hne_res).mpr he_root
      omega

/-- **Theorem 6, Global CAD Existence** (`thm:NonPoint`, `main.tex:780-786`, Nair 2021 Theorem 21):
given any base CAD `𝓓` of `ℝⁿ` whose analytic submanifold cells satisfy the refined Brown–McCallum
conditions of Steps (1)–(7) (`main.tex:761-771`) — namely `P_{BM}^E` on all cells, plus
`P_{BM}(G)` on non-point curtain cells of `f` — there exists a cylindrical algebraic decomposition
`𝓒` of `ℝⁿ⁺¹` (`TauCeti.IsCAD (n + 1) 𝓒`) projecting onto `𝓓` (`image Fin.tail '' 𝓒 = 𝓓`), with
analytic submanifold cells, on which `f` is sign-invariant in every cell and `g₁, ..., gₘ` are
sign-invariant in every cell where `f = 0`. -/
theorem nonPointCurtain_cad_correctness {m : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} {G : Fin m → MvPolynomial (Fin (n + 1)) ℝ}
    {A E B_G : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    {T : NullificationTest n} {Γ : Finset (Fin (n + 1) → ℝ)}
    {𝓓 : Set (Set (Fin n → ℝ))}
    (hA : ({toPolyLast f} ∪ Finset.univ.image (fun j ↦ toPolyLast (G j))).IsIrreducibleBasis A)
    (hE : ({toPolyLast f} : Finset _).IsIrreducibleBasis E)
    (hEA : E ⊆ A)
    (hBG : (Finset.univ.image (fun j ↦ toPolyLast (G j))).IsIrreducibleBasis B_G)
    (h𝓓 : IsCAD n 𝓓)
    (hanalytic : ∀ C ∈ 𝓓, ∃ d, IsAnalyticSubmanifold d C)
    (hsep_E : ∀ C ∈ 𝓓, IsSeparatedFromPoints C (modifiedBMProjPoints T E Γ))
    (hproj_E : ∀ C ∈ 𝓓, ∀ q ∈ modifiedBMProjPoly T ({toPolyLast f} ∪ E) E A,
      IsLexLeastInvariant q C)
    (hcont_G : ∀ C ∈ 𝓓, ∀ j : Fin m, IsLexLeastInvariant (mvContent (toPolyLast (G j))) C)
    (hcurt_ref : ∀ C ∈ 𝓓, HasCurtainAt f C → ¬ C.Subsingleton →
      IsSeparatedFromPoints C (brownMcCallumProjPoints T B_G Γ) ∧
      ∀ q ∈ brownMcCallumProjPoly T (Finset.univ.image fun j ↦ toPolyLast (G j)) B_G,
        IsLexLeastInvariant q C) :
    ∃ 𝓒 : Set (Set (Fin (n + 1) → ℝ)),
      IsCAD (n + 1) 𝓒 ∧ image Fin.tail '' 𝓒 = 𝓓 ∧
      (∀ E' ∈ 𝓒, ∃ d', IsAnalyticSubmanifold d' E') ∧
      (∀ E' ∈ 𝓒,
        SignInvariant (fun x ↦ MvPolynomial.eval x (MvPolynomial.rename (finRotate (n + 1)) f))
          E') ∧
      (∀ E' ∈ 𝓒,
        (∃ x ∈ E', MvPolynomial.eval x (MvPolynomial.rename (finRotate (n + 1)) f) = 0) →
        ∀ j : Fin m, SignInvariant
          (fun x ↦ MvPolynomial.eval x (MvPolynomial.rename (finRotate (n + 1)) (G j))) E') := by
  let P : Set (Fin (n + 1) → ℝ) → Prop := fun E' ↦
    (∃ d', IsAnalyticSubmanifold d' E') ∧
    SignInvariant (fun x ↦ MvPolynomial.eval x (MvPolynomial.rename (finRotate (n + 1)) f)) E' ∧
    ((∃ x ∈ E', MvPolynomial.eval x (MvPolynomial.rename (finRotate (n + 1)) f) = 0) →
      ∀ j : Fin m, SignInvariant
        (fun x ↦ MvPolynomial.eval x (MvPolynomial.rename (finRotate (n + 1)) (G j))) E')
  obtain ⟨𝓒, h𝓒, htail, hP⟩ := h𝓓.exists_succ_of_forall_exists_stack P fun C hC ↦ by
    obtain ⟨d, hd⟩ := hanalytic C hC
    obtain ⟨k, θ, hstack, han, hsf, hsg⟩ := nonPointCurtain_cell_lifting hA hE hEA hBG
      hd (h𝓓.isConnected hC).isPreconnected (h𝓓.isSemialgebraic hC)
      (hsep_E C hC) (hproj_E C hC) (hcont_G C hC) (hcurt_ref C hC)
    exact ⟨k, θ, hstack, fun E' hE' ↦ ⟨han E' hE', hsf E' hE', hsg E' hE'⟩⟩
  exact ⟨𝓒, h𝓒, htail, fun E' hE' ↦ (hP E' hE').1, fun E' hE' ↦ (hP E' hE').2.1,
    fun E' hE' ↦ (hP E' hE').2.2⟩

end Theorem6

end Papers.arxiv_2302_05813
