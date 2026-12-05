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
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Lifting
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Semialgebraic

/-!
# Multiple Equational Constraints (Theorems 7 and 8)

This module formalizes Section 5 of Davenport–Nair–Sankaran–Uncu (`arXiv:2302.05813`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Theorem 7** (`thm:ordertolexl`, `main.tex:854-865`, cf. Nair 2021 Theorem 22):
  - `orderToLexLeast_sector_counterexample`: compiling counterexample showing why the literal
    "and sector" wording in `main.tex:859` fails (`f(x, y) = y`, `g(x, y) = y - 1`, `S = ℝ`).
  - `orderToLexLeast_on_sections_of_delineable`: whenever `f` has a `LazardDelineation` with no
    curtain on connected `S`, `g ≠ 0` has a `LazardDelineation` on `S`, and `res(f, g) ≠ 0` is
    lex-least invariant on `S`, `g` is lex-least invariant on every Lazard **section** of `f`
    over `S`.
  - `orderToLexLeast_on_sections`: Brown–McCallum hypothesis version directly matching
    `main.tex:854-860` (obtaining Lazard delineability of `g` from `disc(g)`, `lc(g)`, and either
    no curtain of `g` via Theorem 1 or `tc(g)` via `TauCeti`'s Lazard lifting).
* **Theorem 8** (`thm:manyEC`, `main.tex:869-884`, cf. Nair 2021 Theorem 27):
  - `manyEC_brownMcCallum`: under lex-least invariance of `\hat{P}_{BM}^E(A, Γ)` on a connected
    analytic submanifold `S ⊆ ℝⁿ` separated from `\hat{P}_{BM}^E(A, Γ)_{points}`, every `f ∈ E`
    (indeed every `g ∈ A`) is Lazard delineable on `S`, and either `∏ e ∈ E, ofPolyLast e` has a
    curtain on `S`, OR the Lazard sections of elements of `E` over `S` are pairwise identical or
    disjoint and every `g ∈ A` is **lex-least invariant** on every Lazard section of every `e ∈ E`
    over `S` (and on every section of the joint delineation `D_E` of `E`).
  - `manyEC_cad_lifting_step`: CAD-level lifting step over a curtain-free base CAD `𝓓` for
    recursive multiple-EC CAD construction (`main.tex:884`).

## Main results

* `orderToLexLeast_sector_counterexample`: counterexample to the literal "and sector" conclusion
  in Theorem 7.
* `orderToLexLeast_on_sections_of_delineable`, `orderToLexLeast_on_sections`: Theorem 7
  (`thm:ordertolexl`).
* `manyEC_brownMcCallum`, `manyEC_cad_lifting_step`: Theorem 8 (`thm:manyEC`).
-/

public section

open Filter Polynomial Real Set TauCeti Topology

namespace Papers.arxiv_2302_05813

/-! ### Part 1: Theorem 7 (Lex-Least Invariance on Sections) -/

section Theorem7

variable {n d : ℕ}

/-- **Counterexample to the literal "and sector" wording in Theorem 7** (`thm:ordertolexl`,
`main.tex:859`): for `f(x, y) = y`, `g(x, y) = y - 1` on `S = ℝ`, both have degree `1` in `y`, `f`
has no curtain over `S`, and `disc(g) = 1`, `lc(g) = 1`, `res(f, g) = -1` are all lex-least
invariant on `S`, yet `g` is NOT lex-least invariant on the upper sector `{y > 0}` of `f`. -/
theorem orderToLexLeast_sector_counterexample :
    let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let g : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - 1
    let S : Set (Fin 1 → ℝ) := Set.univ
    ¬ HasCurtainAt f S ∧
    IsLexLeastInvariant (toPolyLast g).discr S ∧
    IsLexLeastInvariant (toPolyLast g).leadingCoeff S ∧
    IsLexLeastInvariant ((toPolyLast f).resultant (toPolyLast g)) S ∧
    ∃ Df : LazardDelineation (fun _ : Unit ↦ f) S,
      ∃ j : Fin (Df.count + 1), ∃ z z' : S × ℝ,
        z ∈ sectorSet Df.root j ∧ z' ∈ sectorSet Df.root j ∧
        lexLeastVal g (Fin.snoc z.1.1 z.2) ≠ lexLeastVal g (Fin.snoc z'.1.1 z'.2) := by
  let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let g : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - 1
  let S : Set (Fin 1 → ℝ) := Set.univ
  obtain ⟨-, hlc_g, hres, Df, j, z, z', hz, hz', hne⟩ := brownMcCallum_main_sector_counterexample
  refine ⟨?_, ?_, isLexLeastInvariant_iff.mpr hlc_g, isLexLeastInvariant_iff.mpr hres,
    Df, j, z, z', hz, hz', hne⟩
  · intro hc
    have h0 := hasCurtainAt_iff.mp hc 0 trivial 1
    simp only [MvPolynomial.eval_X] at h0
    have hlast : (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 1 → ℝ) (1 : ℝ)) (1 : Fin 2) = 1 :=
      Fin.snoc_last (α := fun _ ↦ ℝ) (1 : ℝ) (0 : Fin 1 → ℝ)
    rw [hlast] at h0
    norm_num at h0
  · rw [isLexLeastInvariant_iff]
    intro x _ y _
    have hg_poly : toPolyLast g = X - 1 := by
      simp [g, toPolyLast_eq, finSuccEquivLast]
    have hdeg1 : (toPolyLast g).degree = 1 := by
      rw [hg_poly]
      have h1 : (X - 1 : Polynomial (MvPolynomial (Fin 1) ℝ)) = X - C 1 := by simp
      rw [h1, Polynomial.degree_X_sub_C]
    have hdiscr1 : (toPolyLast g).discr = 1 := Polynomial.discr_of_degree_eq_one hdeg1
    change (toPolyLast g).discr.lazardValuation x = (toPolyLast g).discr.lazardValuation y
    rw [hdiscr1, MvPolynomial.lazardValuation_one, MvPolynomial.lazardValuation_one]

/-- **Theorem 7 (Core Delineation Form)** (`thm:ordertolexl`, `main.tex:854-865`, repaired):
let `f, g ∈ ℝ[x₁, ..., xₙ₊₁]` with `g ≠ 0` and `res(f, g) ≠ 0`, and let `S ⊆ ℝⁿ` be connected.
Suppose `f` admits a `LazardDelineation` `Df` on `S` without a curtain on `S`, `g` admits a
`LazardDelineation` `Dg` on `S`, and `res(f, g)` is lex-least invariant on `S`. Then `g` is
lex-least invariant on every Lazard section of `f` over `S`. -/
theorem orderToLexLeast_on_sections_of_delineable
    {f g : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (hconn : IsPreconnected S)
    (Df : LazardDelineation (fun _ : Unit ↦ f) S)
    (Dg : LazardDelineation (fun _ : Unit ↦ g) S)
    (hno_f : ¬ HasCurtainAt f S) (hg : g ≠ 0)
    (hres_ne : (toPolyLast f).resultant (toPolyLast g) ≠ 0)
    (hres_inv : IsLexLeastInvariant ((toPolyLast f).resultant (toPolyLast g)) S)
    (i : Fin Df.count) (z z' : S × ℝ)
    (hz : z ∈ sectionSet Df.root i) (hz' : z' ∈ sectionSet Df.root i) :
    lexLeastVal g (Fin.snoc z.1.1 z.2) = lexLeastVal g (Fin.snoc z'.1.1 z'.2) := by
  rw [← mem_sectionSet.mp hz, ← mem_sectionSet.mp hz',
    lexLeastVal_snoc hg, lexLeastVal_snoc hg]
  have hsemi (x : S) : lexLeastSemiVal g x.1 = Dg.exponent () := by
    rw [lexLeastSemiVal_eq, toMvPolyPoly_eq]
    exact Dg.lazardExponent_eq () x
  have hsemi_const : ∀ x y : S, lexLeastSemiVal g x.1 = lexLeastSemiVal g y.1 := fun x y ↦ by
    rw [hsemi x, hsemi y]
  rw [hsemi z.1, hsemi z'.1]
  congr 2
  by_cases hroot : (lazardResidue g z.1.1).IsRoot (Df.root i z.1)
  · have hroot_rew : ((MvPolynomial.optionEquivRight ℝ (Fin n)
        (MvPolynomial.rename finSuccEquivLast g)).lazardEval (Polynomial.C ∘ z.1.1)).IsRoot
          (Df.root i z.1) := by
      simpa only [← toMvPolyPoly_eq, ← lazardResidue_eq] using hroot
    obtain ⟨j, hj⟩ := Dg.exists_root_eq () z.1 hg (Df.root i z.1) hroot_rew
    have heq_all : ∀ x : S, Df.root i x = Dg.root j x :=
      (sections_eq_or_disjoint_of_resultant hconn Df Dg hno_f hg hres_ne hres_inv i j).resolve_right
        fun hne ↦ hne z.1 hj.symm
    rw [heq_all z.1, heq_all z'.1, lazardResidue_eq, lazardResidue_eq, toMvPolyPoly_eq,
      Dg.rootMultiplicity_root () j z.1, Dg.rootMultiplicity_root () j z'.1]
  · have hroot' : ¬ (lazardResidue g z'.1.1).IsRoot (Df.root i z'.1) := fun hr' ↦
      hroot ((lazardResidue_isRoot_const_on_section hconn Df hno_f hg hsemi_const hres_ne hres_inv
        i z.1 z'.1).mpr hr')
    rw [Polynomial.rootMultiplicity_eq_zero hroot, Polynomial.rootMultiplicity_eq_zero hroot']

/-- **Theorem 7 (Brown–McCallum Form)** (`thm:ordertolexl`, `main.tex:854-865`, repaired):
let `f, g ∈ ℝ[x₁, ..., xₙ₊₁]` have positive degrees in `xₙ₊₁` with `disc(g) ≠ 0` and
`res(f, g) ≠ 0`, and let `S ⊆ ℝⁿ` be a connected analytic submanifold. Suppose `f` has a
`LazardDelineation` `Df` on `S` with no curtain on `S`, `disc(g)`, `lc(g)`, and `res(f, g)` are
lex-least invariant on `S`, and either `g` has no curtain at any point of `S` or `tc(g)` is
lex-least invariant on `S`. Then `g` is lex-least invariant on every Lazard section of `f` over `S`.
-/
theorem orderToLexLeast_on_sections
    {f g : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (hdeg_g : 0 < (toPolyLast g).natDegree)
    (hdiscr_g : (toPolyLast g).discr ≠ 0)
    (hres_ne : (toPolyLast f).resultant (toPolyLast g) ≠ 0)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (Df : LazardDelineation (fun _ : Unit ↦ f) S)
    (hno_f : ¬ HasCurtainAt f S)
    (hdiscr_inv : IsLexLeastInvariant (toPolyLast g).discr S)
    (hlead_inv : IsLexLeastInvariant (toPolyLast g).leadingCoeff S)
    (hres_inv : IsLexLeastInvariant ((toPolyLast f).resultant (toPolyLast g)) S)
    (hg_del_cond : (∀ α ∈ S, ¬ HasCurtainAt g {α}) ∨
      IsLexLeastInvariant (toPolyLast g).trailingCoeff S)
    (i : Fin Df.count) (z z' : S × ℝ)
    (hz : z ∈ sectionSet Df.root i) (hz' : z' ∈ sectionSet Df.root i) :
    lexLeastVal g (Fin.snoc z.1.1 z.2) = lexLeastVal g (Fin.snoc z'.1.1 z'.2) := by
  have hpg_ne : toPolyLast g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg_g
  have hg_ne : g ≠ 0 := fun h0 ↦ hpg_ne (by simp [h0])
  have hlead_ne : (toPolyLast g).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpg_ne
  obtain ⟨Dg⟩ : Nonempty (LazardDelineation (fun _ : Unit ↦ g) S) := by
    rcases hg_del_cond with hno_g | htrail_inv
    · have hno_g' : ∀ α ∈ S, ¬ HasCurtainAt (ofPolyLast (toPolyLast g)) {α} := by
        simpa only [ofPolyLast_toPolyLast] using hno_g
      obtain ⟨D⟩ := isLazardDelineable_iff.mp <| nonempty_lazardDelineation_of_no_curtain hS hconn
        hdiscr_g hlead_ne hdiscr_inv hlead_inv hno_g'
      rw [ofPolyLast_toPolyLast] at D
      exact ⟨D⟩
    · obtain ⟨D⟩ := Polynomial.nonempty_lazardDelineation_of_lazardValuation_eq (toPolyLast g)
        hS hconn hpg_ne hdiscr_g (isLexLeastInvariant_iff.mp hlead_inv)
        (isLexLeastInvariant_iff.mp htrail_inv) (isLexLeastInvariant_iff.mp hdiscr_inv)
      have hrew : (fun _ : Unit ↦ MvPolynomial.rename finSuccEquivLast.symm
          ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm (toPolyLast g))) = (fun _ : Unit ↦ g) := by
        funext _
        rw [← ofPolyLast_eq, ofPolyLast_toPolyLast]
      rw [hrew] at D
      exact ⟨D⟩
  exact orderToLexLeast_on_sections_of_delineable hconn Df Dg hno_f hg_ne hres_ne hres_inv
    i z z' hz hz'

end Theorem7

/-! ### Part 2: Theorem 8 (Multiple Equational Constraints Correctness Off Curtains) -/

section Theorem8

variable {n d : ℕ}

/-- **Theorem 8** (`thm:manyEC`, `main.tex:869-884`, cf. Nair 2021 Theorem 27, repaired):
let `A` be a finite set of pairwise nonassociated irreducible polynomials of positive degree in
`xₙ₊₁`, `E ⊆ A`, `Γ` a finite point set, and `S ⊆ ℝⁿ` a connected analytic submanifold separated
from `\hat{P}_{BM}^E(A, Γ)_{points}` on which every polynomial in `\hat{P}_{BM}^E(A, Γ)_{poly}`
is lex-least invariant. Then:
1. `E` admits a common `LazardDelineation` `D_E` on `S` (and in fact every `g ∈ A` is individually
   Lazard delineable on `S`).
2. Either `∏ e ∈ E, ofPolyLast e` has a curtain over `S`, OR every `e ∈ E` has no curtain on `S`,
   the Lazard sections of elements of `E` over `S` are pairwise identical or disjoint, and every
   `g ∈ A` is **lex-least invariant** on every Lazard section of every `e ∈ E` over `S` (and hence
   on every section of `D_E` over `S`). -/
theorem manyEC_brownMcCallum
    {A E : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {T : NullificationTest n}
    {Γ : Finset (Fin (n + 1) → ℝ)} {S : Set (Fin n → ℝ)}
    (hirr : ∀ b ∈ A, Irreducible b) (hdeg : ∀ b ∈ A, 0 < b.natDegree)
    (hnonassoc : ∀ b ∈ A, ∀ b' ∈ A, Associated b b' → b = b')
    (hEA : E ⊆ A)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hsep : IsSeparatedFromPoints S (multiECBMProjPoints T A Γ))
    (hproj : ∀ q ∈ multiECBMProjPoly T E E A, IsLexLeastInvariant q S) :
    ∃ D_E : LazardDelineation (fun e : E ↦ ofPolyLast e.1) S,
      (∀ e : E, IsLazardDelineable (ofPolyLast e.1) S) ∧
      (∀ g ∈ A, IsLazardDelineable (ofPolyLast g) S) ∧
      (HasCurtainAt (∏ e ∈ E, ofPolyLast e) S ∨
        ((∀ e ∈ E, ¬ HasCurtainAt (ofPolyLast e) S) ∧
         (∀ (e₁ e₂ : E) (D₁ : LazardDelineation (fun _ : Unit ↦ ofPolyLast e₁.1) S)
           (D₂ : LazardDelineation (fun _ : Unit ↦ ofPolyLast e₂.1) S)
           (i : Fin D₁.count) (j : Fin D₂.count),
           (∀ x : S, D₁.root i x = D₂.root j x) ∨ (∀ x : S, D₁.root i x ≠ D₂.root j x)) ∧
         (∀ (e : E) (g : Polynomial (MvPolynomial (Fin n) ℝ)), g ∈ A →
           ∀ (De : LazardDelineation (fun _ : Unit ↦ ofPolyLast e.1) S)
             (i : Fin De.count) (z z' : S × ℝ),
             z ∈ sectionSet De.root i → z' ∈ sectionSet De.root i →
             lexLeastVal (ofPolyLast g) (Fin.snoc z.1.1 z.2) =
               lexLeastVal (ofPolyLast g) (Fin.snoc z'.1.1 z'.2)) ∧
         (∀ (g : Polynomial (MvPolynomial (Fin n) ℝ)), g ∈ A →
           ∀ (i : Fin D_E.count) (z z' : S × ℝ),
             z ∈ sectionSet D_E.root i → z' ∈ sectionSet D_E.root i →
             lexLeastVal (ofPolyLast g) (Fin.snoc z.1.1 z.2) =
               lexLeastVal (ofPolyLast g) (Fin.snoc z'.1.1 z'.2)))) := by
  have hA : A.IsIrreducibleBasis A := isIrreducibleBasis_self hirr hdeg hnonassoc
  have hproj_E : ∀ q ∈ brownMcCallumProjPoly T E E, IsLexLeastInvariant q S := fun q hq ↦
    hproj q (modifiedBMProjPoly_subset_multiECBMProjPoly T (Finset.Subset.refl E) hEA
      (brownMcCallumProjPoly_subset_modifiedBMProjPoly T E E A hq))
  have hsep_E : IsSeparatedFromPoints S (brownMcCallumProjPoints T E Γ) := by
    rw [multiECBMProjPoints_eq] at hsep
    rcases isSeparatedFromPoints_iff.mp hsep with hsub | hdisj
    · exact isSeparatedFromPoints_iff.mpr (Or.inl hsub)
    · refine isSeparatedFromPoints_iff.mpr (Or.inr fun α hα hmem ↦ hdisj α hα ?_)
      rcases mem_brownMcCallumProjPoints.mp hmem with hΓ | ⟨b, hbE, N, hTN, hαN⟩
      · exact mem_brownMcCallumProjPoints.mpr (Or.inl hΓ)
      · exact mem_brownMcCallumProjPoints.mpr (Or.inr ⟨b, hEA hbE, N, hTN, hαN⟩)
  obtain ⟨D_E, _, _, hdel_E, hlex_E, hdisj_E⟩ := brownMcCallum_main_lifting
    (fun b hb ↦ hirr b (hEA hb)) (fun b hb ↦ hdeg b (hEA hb))
    (fun b hb b' hb' ↦ hnonassoc b (hEA hb) b' (hEA hb'))
    hS hconn hsep_E hproj_E
  -- Every `g ∈ A` is individually Lazard delineable on `S`.
  have hdel_A : ∀ g ∈ A, IsLazardDelineable (ofPolyLast g) S := by
    intro g hgA
    rw [isLazardDelineable_iff]
    rw [multiECBMProjPoints_eq] at hsep
    rcases isSeparatedFromPoints_iff.mp hsep with hsub | hdisj
    · exact nonempty_lazardDelineation_subsingleton _ hS.nonempty hsub
    · have hg_ne : g ≠ 0 := (hirr g hgA).ne_zero
      have hlead_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      have hdiscr_ne : g.discr ≠ 0 := hA.isSquarefreeBasis.discr_ne_zero hgA
      have hlead_inv : IsLexLeastInvariant g.leadingCoeff S :=
        hproj _ (mem_multiECBMProjPoly.mpr (Or.inr (Or.inl ⟨g, hgA, rfl⟩)))
      have hdiscr_inv : IsLexLeastInvariant g.discr S :=
        hproj _ (mem_multiECBMProjPoly.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hgA, rfl⟩)))))
      cases hT : T.evalTest g with
      | none =>
        have htrail_inv : IsLexLeastInvariant g.trailingCoeff S :=
          hproj _ (mem_multiECBMProjPoly.mpr (Or.inr (Or.inr (Or.inl ⟨g, hgA, hT, rfl⟩))))
        obtain ⟨D⟩ := Polynomial.nonempty_lazardDelineation_of_lazardValuation_eq g hS hconn hg_ne
          hdiscr_ne (isLexLeastInvariant_iff.mp hlead_inv)
          (isLexLeastInvariant_iff.mp htrail_inv) (isLexLeastInvariant_iff.mp hdiscr_inv)
        have hrew : (fun _ : Unit ↦ MvPolynomial.rename finSuccEquivLast.symm
            ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm g)) =
            (fun _ : Unit ↦ ofPolyLast g) := by
          funext _; exact (ofPolyLast_eq g).symm
        rw [hrew] at D
        exact ⟨D⟩
      | some N =>
        have hno_g : ∀ α ∈ S, ¬ HasCurtainAt (ofPolyLast g) {α} := by
          intro α hα hcurt
          have h0 := (hasCurtainAt_iff_map_eval_eq_zero _ _).mp hcurt α (mem_singleton α)
          rw [toPolyLast_ofPolyLast] at h0
          have hαN : α ∈ N := T.mem_of_map_eq_zero g N hT α h0
          exact hdisj α hα (mem_brownMcCallumProjPoints.mpr (Or.inr ⟨g, hgA, N, hT, hαN⟩))
        exact isLazardDelineable_iff.mp (nonempty_lazardDelineation_of_no_curtain hS hconn
          hdiscr_ne hlead_ne hdiscr_inv hlead_inv hno_g)
  refine ⟨D_E, hdel_E, hdel_A, ?_⟩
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
    have hlex_A_on_e : ∀ (e : E) (g : Polynomial (MvPolynomial (Fin n) ℝ)), g ∈ A →
        ∀ (De : LazardDelineation (fun _ : Unit ↦ ofPolyLast e.1) S)
          (i : Fin De.count) (z z' : S × ℝ),
          z ∈ sectionSet De.root i → z' ∈ sectionSet De.root i →
          lexLeastVal (ofPolyLast g) (Fin.snoc z.1.1 z.2) =
            lexLeastVal (ofPolyLast g) (Fin.snoc z'.1.1 z'.2) := by
      intro e g hgA De i z z' hz hz'
      by_cases hgE : g ∈ E
      · exact hlex_E e ⟨g, hgE⟩ De i z z' hz hz'
      · have hne : e.1 ≠ g := fun heq ↦ hgE (heq ▸ e.2)
        obtain ⟨Dg⟩ := isLazardDelineable_iff.mp (hdel_A g hgA)
        have hg_ne : ofPolyLast g ≠ 0 :=
          (map_ne_zero_iff _ (ofPolyLast (n := n) (R := ℝ)).injective).mpr (hirr g hgA).ne_zero
        have hres_ne : (toPolyLast (ofPolyLast e.1)).resultant (toPolyLast (ofPolyLast g)) ≠ 0 := by
          rw [toPolyLast_ofPolyLast, toPolyLast_ofPolyLast]
          exact hA.isSquarefreeBasis.resultant_ne_zero (hEA e.2) hgA hne
        have hres_inv : IsLexLeastInvariant
            ((toPolyLast (ofPolyLast e.1)).resultant (toPolyLast (ofPolyLast g))) S := by
          rw [toPolyLast_ofPolyLast, toPolyLast_ofPolyLast]
          exact hproj _ (mem_multiECBMProjPoly.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1, e.2, g, hgA, hne, rfl⟩)))))
        exact orderToLexLeast_on_sections_of_delineable hconn De Dg (hno_each e.1 e.2) hg_ne
          hres_ne hres_inv i z z' hz hz'
    refine ⟨hno_each, hdisj_E, hlex_A_on_e, ?_⟩
    intro g hgA i z z' hz hz'
    obtain ⟨e, he_pos⟩ := D_E.exists_multiplicity_pos i
    obtain ⟨j, hj⟩ := exists_single_root_eq_of_pos D_E he_pos
    have hsec : sectionSet D_E.root i = sectionSet (lazardDelineation_single D_E e).root j := by
      ext ⟨x, y⟩
      simp only [mem_sectionSet, hj x]
    rw [hsec] at hz hz'
    exact hlex_A_on_e e g hgA (lazardDelineation_single D_E e) j z z' hz hz'

/-- **Theorem 8, CAD Lifting Step** (`main.tex:884`): over any curtain-free analytic base CAD `𝓓`
of `ℝⁿ` satisfying the hypotheses of Theorem 8 for `\hat{P}_{BM}^E(A, Γ)`, lifting each cell via
the joint delineation of `E` yields a cylindrical algebraic decomposition `𝓒` of `ℝⁿ⁺¹`
(`TauCeti.IsCAD (n + 1) 𝓒`) projecting onto `𝓓` (`image Fin.tail '' 𝓒 = 𝓓`), with analytic
submanifold cells, such that on every cell `E' ∈ 𝓒` where `∏ e ∈ E, ofPolyLast e` vanishes, every
`g ∈ A` is lex-least invariant (in the rotated coordinate order) and sign-invariant. -/
theorem manyEC_cad_lifting_step
    {A E : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {T : NullificationTest n}
    {Γ : Finset (Fin (n + 1) → ℝ)} {𝓓 : Set (Set (Fin n → ℝ))}
    (hirr : ∀ b ∈ A, Irreducible b) (hdeg : ∀ b ∈ A, 0 < b.natDegree)
    (hnonassoc : ∀ b ∈ A, ∀ b' ∈ A, Associated b b' → b = b')
    (hEA : E ⊆ A)
    (h𝓓 : IsCAD n 𝓓)
    (hanalytic : ∀ C ∈ 𝓓, ∃ d, IsAnalyticSubmanifold d C)
    (hsep : ∀ C ∈ 𝓓, IsSeparatedFromPoints C (multiECBMProjPoints T A Γ))
    (hproj : ∀ C ∈ 𝓓, ∀ q ∈ multiECBMProjPoly T E E A, IsLexLeastInvariant q C)
    (hno_curt : ∀ C ∈ 𝓓, ¬ HasCurtainAt (∏ e ∈ E, ofPolyLast e) C) :
    ∃ 𝓒 : Set (Set (Fin (n + 1) → ℝ)),
      IsCAD (n + 1) 𝓒 ∧ image Fin.tail '' 𝓒 = 𝓓 ∧
      (∀ E' ∈ 𝓒, ∃ d', IsAnalyticSubmanifold d' E') ∧
      (∀ E' ∈ 𝓒,
        (∃ x ∈ E', MvPolynomial.eval x
          (MvPolynomial.rename (finRotate (n + 1)) (∏ e ∈ E, ofPolyLast e)) = 0) →
        ∀ g ∈ A, ∀ x ∈ E', ∀ y ∈ E',
          lexLeastVal (ofPolyLast g) (Fin.snoc (Fin.tail x) (x 0)) =
            lexLeastVal (ofPolyLast g) (Fin.snoc (Fin.tail y) (y 0))) := by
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
  let P : Set (Fin (n + 1) → ℝ) → Prop := fun E' ↦
    (∃ d', IsAnalyticSubmanifold d' E') ∧
    ((∃ x ∈ E', MvPolynomial.eval x
        (MvPolynomial.rename (finRotate (n + 1)) (∏ e ∈ E, ofPolyLast e)) = 0) →
      ∀ g ∈ A, ∀ x ∈ E', ∀ y ∈ E',
        lexLeastVal (ofPolyLast g) (Fin.snoc (Fin.tail x) (x 0)) =
          lexLeastVal (ofPolyLast g) (Fin.snoc (Fin.tail y) (y 0)))
  obtain ⟨𝓒, h𝓒, htail, hP⟩ := h𝓓.exists_succ_of_forall_exists_stack P fun C hC ↦ by
    obtain ⟨d, hd⟩ := hanalytic C hC
    have hconn := (h𝓓.isConnected hC).isPreconnected
    obtain ⟨D_E, -, -, hcases⟩ := manyEC_brownMcCallum hirr hdeg hnonassoc hEA hd hconn
      (hsep C hC) (hproj C hC)
    rcases hcases with hc | ⟨hno_each, -, -, hlex_DE⟩
    · exact absurd hc (hno_curt C hC)
    refine ⟨D_E.count, D_E.root, D_E.isSemialgebraicStack (h𝓓.isSemialgebraic hC), fun E' hE' ↦ ?_⟩
    refine ⟨(D_E.exists_isAnalyticSubmanifold_of_mem_stackCells hd hE').imp fun _ h ↦ h.2, ?_⟩
    intro hex0 g hgA x hx y hy
    rcases mem_stackCells.mp hE' with ⟨i, rfl⟩ | ⟨jsec, rfl⟩
    · obtain ⟨zx, hzx, rfl⟩ := hx
      obtain ⟨zy, hzy, rfl⟩ := hy
      simpa only [TauCeti.tail_cylinder, TauCeti.cylinder_apply_zero] using
        hlex_DE g hgA i zx zy hzx hzy
    · exfalso
      obtain ⟨w, hw, hw0⟩ := hex0
      obtain ⟨z, hz, rfl⟩ := hw
      rw [TauCeti.cylinder_def, heval_rot, map_prod] at hw0
      obtain ⟨e, he, he0⟩ := Finset.prod_eq_zero_iff.mp hw0
      have hne_e : ofPolyLast e ≠ 0 :=
        (map_ne_zero_iff _ (ofPolyLast (n := n) (R := ℝ)).injective).mpr (hirr e (hEA he)).ne_zero
      have hno_pt : ¬ HasCurtainAt (ofPolyLast e) {z.1.1} :=
        ((IsLazardDelineable.curtain_or_no_curtain hne_e
          (isLazardDelineable_iff.mpr ⟨lazardDelineation_single D_E ⟨e, he⟩⟩)).resolve_left
            (hno_each e he)) z.1.1 z.1.2
      have hres_e : lazardResidue (ofPolyLast e) z.1.1 = e.map (MvPolynomial.eval z.1.1) := by
        simpa only [toPolyLast_ofPolyLast] using lazardResidue_eq_map_of_not_curtain hno_pt
      have he_root : (lazardResidue (ofPolyLast e) z.1.1).IsRoot z.2 := by
        rw [hres_e, Polynomial.IsRoot.def, ← toPolyLast_ofPolyLast e,
          ← eval_snoc_eq_eval_map_toPolyLast]
        exact he0
      have hmult0 : (lazardResidue (ofPolyLast e) z.1.1).rootMultiplicity z.2 = 0 := by
        have hm := D_E.rootMultiplicity_eq_zero_of_mem_sectorSet ⟨e, he⟩ hz
        dsimp only at hm
        rwa [← toMvPolyPoly_eq, ← lazardResidue_eq] at hm
      have hpos := (Polynomial.rootMultiplicity_pos (lazardResidue_ne_zero hne_e z.1.1)).mpr he_root
      omega
  exact ⟨𝓒, h𝓒, htail, fun E' hE' ↦ (hP E' hE').1, fun E' hE' ↦ (hP E' hE').2⟩

end Theorem8

end Papers.arxiv_2302_05813
