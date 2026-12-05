module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AvoidBranchSphere
public import PaperLib.ModelTheory.Counting.ExactClass
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs
public import Papers.arxiv_2309_00991.ForestUltraproducts
public import Papers.arxiv_2309_00991.DistLangBridge
public import Papers.arxiv_2309_00991.FiniteGraphCounting

import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Definable Counting in Forest Ultraproducts (`arXiv:2309.00991v1`, Section 4.2)

Formalization of Section 4.2 (Theorem 4.8 `\label{teo:chevere1}`, Theorem 4.9
`\label{teo:chevere2}`, and Remark 4.10) of Darío García & Melissa Robles, *"Pseudofiniteness and
measurability of the everywhere infinite forest"*, *Journal of Symbolic Logic* (2025), DOI
`10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under standard Lean axioms.

## Main declarations

* `nonstdCardDist_eq_evalNonstdPoly_of_oneVar`, `nonstdCardGraph_eq_evalNonstdPoly_of_oneVar`:
  Theorem 4.8, expressing the nonstandard cardinality of every
  `1`-variable definable subset in a forest ultraproduct as `p(α, β)` for `p ∈ ℤ[t₁, t₂]`.
* `exists_partition_polynomials_oneVar_distLang`, `exists_partition_polynomials_oneVar_graph`:
  Theorem 4.9, providing uniform finite definable parameter partitions
  and injective polynomial assignments across all forest ultraproducts.
* `twoDistConjFormula`, `twoDistConjGraphFormula`, `nonstdCardGraph_twoDistConjGraphFormula_eq`,
  `two_dist_conj_counting_sharp`, `counterexample_remark_4_10_literal`: Remark 4.10, sharp
  counting for two-parameter distance conjunctions `D_{k₁}(x, y₁) ∧ D_{k₂}(x, y₂)` and concrete
  ultraproduct refutations of the literal Remark 4.10 text.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`, §4.2 `L1049–1154`):
  - Theorem `\label{teo:chevere1}` (`L1049–1077`): `nonstdCardDist_eq_evalNonstdPoly_of_oneVar`,
    `nonstdCardGraph_eq_evalNonstdPoly_of_oneVar`.
  - Theorem `\label{teo:chevere2}` (`L1081–1137`): `exists_partition_polynomials_oneVar_distLang`,
    `exists_partition_polynomials_oneVar_graph`.
  - Remark 4.10 (`L1141–1150`): `twoDistConjFormula`, `twoDistConjGraphFormula`,
    `nonstdCardGraph_twoDistConjGraphFormula_eq`, `two_dist_conj_counting_sharp`,
    `counterexample_remark_4_10_literal`.

## Formalization notes

* **Remark 4.10** (`L1141–1150`): in the literal text, `$p_2^\varphi$` and `$p_3^\varphi$` evaluate
  at `$t_1$` (`nonstdAlpha`) instead of `$t_2$` (`nonstdBeta`), `$\psi_{3,\ell}$` for
  `$\ell \le \min\{k_1, k_2\}$` overlaps `$\psi_1$` at `$\ell = 0$` (giving negative exponent
  `$\ell - 1 = -1$`) and `$\psi_2$` at `$\ell = \min\{k_1, k_2\}$`, and the diagonal case
  `$k_1 = k_2 \ge 1$`, `$y_1 = y_2$` yields cardinality `$\beta$` rather than `$\beta - 1$` or
  `$\beta - 2$`; formalized in `two_dist_conj_counting_sharp` and refuted in
  `counterexample_remark_4_10_literal`.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Filter

/-! ## Theorems 4.8 and 4.9: Polynomial Counting in Forest Ultraproducts -/

section UltraproductCounting

universe uV

private lemma exists_cast_rep_tuple' {V : ℕ → Type*} (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ a_rep : Fin m → ∀ k, V k, a = fun r ↦ (a_rep r : (U : Filter ℕ).Product V) :=
  ⟨fun r ↦ @Quotient.out _ ((U : Filter ℕ).productSetoid V) (a r),
    funext fun r ↦ (@Quotient.out_eq _ ((U : Filter ℕ).productSetoid V) (a r)).symm⟩

private lemma partition_ultraproduct_distLang {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ} {U : Ultrafilter ℕ}
    (hF : IsForestUltraproduct H d U) {m r : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) (p : Fin r → MvPolynomial (Fin 2) ℤ)
    (ψ : Fin r → distLang.Formula (Fin m)) (D₀ G₀ : ℕ)
    (hinj : Function.Injective p)
    (hpart : ∀ (W : Type uV) [Fintype W] (G : SimpleGraph W) [G.LocallyFinite] {d' : ℕ},
      G.IsRegularOfDegree d' → D₀ ≤ d' → (G₀ : ℕ∞) ≤ G.egirth →
      (∀ a : Fin m → W, ∃! i : Fin r,
        @Formula.Realize distLang W (distStructure G) (Fin m) (ψ i) a) ∧
      (∀ (a : Fin m → W) (i : Fin r),
        @Formula.Realize distLang W (distStructure G) (Fin m) (ψ i) a →
        (@fiberCard distLang W (distStructure G) 1 m φ a : ℤ) =
          MvPolynomial.eval ![(Fintype.card W : ℤ), (d' : ℤ)] (p i))) :
    (∀ a : Fin m → (U : Filter ℕ).Product V, ∃! i : Fin r,
      @Formula.Realize distLang ((U : Filter ℕ).Product V)
        (distStructure (ultraproductGraph H U)) (Fin m) (ψ i) a) ∧
    (∀ (a : Fin m → (U : Filter ℕ).Product V) (i : Fin r),
      @Formula.Realize distLang ((U : Filter ℕ).Product V)
        (distStructure (ultraproductGraph H U)) (Fin m) (ψ i) a ↔
        nonstdCardDist H U φ a =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p i)) := by
  obtain ⟨hne, hreg, _, hd, hg⟩ := isForestUltraproduct_iff.mp hF
  let _ : ∀ k, Nonempty (V k) := hne
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  rw [hF.model_T_infty_dist.1]
  have hev_good : ∀ᶠ k in (U : Filter ℕ), D₀ ≤ d k ∧ (G₀ : ℕ∞) ≤ (H k).egirth :=
    (hd D₀).and (hg G₀)
  have hpart_U : ∀ a : Fin m → (U : Filter ℕ).Product V, ∃! i : Fin r,
      @Formula.Realize distLang ((U : Filter ℕ).Product V)
        (@Ultraproduct.structure ℕ V U distLang (fun k ↦ distStructure (H k))) (Fin m)
        (ψ i) a :=
    (ultraproduct_realize_partitionSentence_iff U ψ).mpr
      (hev_good.mono fun k hk ↦ (hpart (V k) (H k) (hreg k) hk.1 hk.2).1)
  have hfwd : ∀ (a : Fin m → (U : Filter ℕ).Product V) (i : Fin r),
      @Formula.Realize distLang ((U : Filter ℕ).Product V)
        (@Ultraproduct.structure ℕ V U distLang (fun k ↦ distStructure (H k))) (Fin m)
        (ψ i) a →
      nonstdCardDist H U φ a =
        evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p i) := by
    intro a i hi
    obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple' U a
    have hi' : ∀ᶠ k in (U : Filter ℕ),
        @Formula.Realize distLang (V k) (distStructure (H k)) (Fin m) (ψ i)
          (fun r ↦ a_rep r k) :=
      (Ultraproduct.realize_formula_cast (M := V) (u := U) (ψ i) a_rep).mp hi
    rw [nonstdCardDist_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff]
    exact (hev_good.and hi').mono fun k ⟨hk, hψ⟩ ↦
      (hpart (V k) (H k) (hreg k) hk.1 hk.2).2 (fun j ↦ a_rep j k) i hψ
  refine ⟨hpart_U, fun a i ↦ ⟨hfwd a i, fun hcard ↦ ?_⟩⟩
  obtain ⟨i₀, hi₀, _⟩ := hpart_U a
  have hcard₀ := hfwd a i₀ hi₀
  have hpeq : p i = p i₀ := evalNonstdPoly_injective hF (hcard.symm.trans hcard₀)
  exact (hinj hpeq) ▸ hi₀

private lemma partition_ultraproduct_graph {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ} {U : Ultrafilter ℕ}
    (hF : IsForestUltraproduct H d U) {m r : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m)) (p : Fin r → MvPolynomial (Fin 2) ℤ)
    (ψ : Fin r → Language.graph.Formula (Fin m)) (D₀ G₀ : ℕ)
    (hinj : Function.Injective p)
    (hpart : ∀ (W : Type uV) [Fintype W] (G : SimpleGraph W) [G.LocallyFinite] {d' : ℕ},
      G.IsRegularOfDegree d' → D₀ ≤ d' → (G₀ : ℕ∞) ≤ G.egirth →
      (∀ a : Fin m → W, ∃! i : Fin r,
        @Formula.Realize Language.graph W G.structure (Fin m) (ψ i) a) ∧
      (∀ (a : Fin m → W) (i : Fin r),
        @Formula.Realize Language.graph W G.structure (Fin m) (ψ i) a →
        (@fiberCard Language.graph W G.structure 1 m φ a : ℤ) =
          MvPolynomial.eval ![(Fintype.card W : ℤ), (d' : ℤ)] (p i))) :
    (∀ a : Fin m → (U : Filter ℕ).Product V, ∃! i : Fin r,
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure (Fin m) (ψ i) a) ∧
    (∀ (a : Fin m → (U : Filter ℕ).Product V) (i : Fin r),
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure (Fin m) (ψ i) a ↔
        nonstdCardGraph H U φ a =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p i)) := by
  obtain ⟨hne, hreg, _, hd, hg⟩ := isForestUltraproduct_iff.mp hF
  let _ : ∀ k, Nonempty (V k) := hne
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  rw [structure_ultraproductGraph H U]
  have hev_good : ∀ᶠ k in (U : Filter ℕ), D₀ ≤ d k ∧ (G₀ : ℕ∞) ≤ (H k).egirth :=
    (hd D₀).and (hg G₀)
  have hpart_U : ∀ a : Fin m → (U : Filter ℕ).Product V, ∃! i : Fin r,
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
        (@Ultraproduct.structure ℕ V U Language.graph (fun k ↦ (H k).structure)) (Fin m)
        (ψ i) a :=
    (ultraproduct_realize_partitionSentence_iff U ψ).mpr
      (hev_good.mono fun k hk ↦ (hpart (V k) (H k) (hreg k) hk.1 hk.2).1)
  have hfwd : ∀ (a : Fin m → (U : Filter ℕ).Product V) (i : Fin r),
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
        (@Ultraproduct.structure ℕ V U Language.graph (fun k ↦ (H k).structure)) (Fin m)
        (ψ i) a →
      nonstdCardGraph H U φ a =
        evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p i) := by
    intro a i hi
    obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple' U a
    have hi' : ∀ᶠ k in (U : Filter ℕ),
        @Formula.Realize Language.graph (V k) (H k).structure (Fin m) (ψ i)
          (fun r ↦ a_rep r k) :=
      (Ultraproduct.realize_formula_cast (M := V) (u := U) (ψ i) a_rep).mp hi
    rw [nonstdCardGraph_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff]
    exact (hev_good.and hi').mono fun k ⟨hk, hψ⟩ ↦
      (hpart (V k) (H k) (hreg k) hk.1 hk.2).2 (fun j ↦ a_rep j k) i hψ
  refine ⟨hpart_U, fun a i ↦ ⟨hfwd a i, fun hcard ↦ ?_⟩⟩
  obtain ⟨i₀, hi₀, _⟩ := hpart_U a
  have hcard₀ := hfwd a i₀ hi₀
  have hpeq : p i = p i₀ := evalNonstdPoly_injective hF (hcard.symm.trans hcard₀)
  exact (hinj hpeq) ▸ hi₀

/-- **Theorem 4.8 (`\label{teo:chevere1}`, `distLang`)**: In any forest ultraproduct
`IsForestUltraproduct H d U`, every `1`-object-variable definable set `φ(x, a)` has nonstandard
cardinality `p(α, β)` for some two-variable integer polynomial `p : MvPolynomial (Fin 2) ℤ`. -/
theorem nonstdCardDist_eq_evalNonstdPoly_of_oneVar {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
  obtain ⟨r, p, ψ, D₀, G₀, hinj, hpart⟩ := exists_uniform_counting_partition_distLang φ
  obtain ⟨hpart_U, hiff⟩ := partition_ultraproduct_distLang hF φ p ψ D₀ G₀ hinj hpart
  obtain ⟨i, hi, _⟩ := hpart_U a
  exact ⟨p i, (hiff a i).mp hi⟩

/-- **Theorem 4.8 (`\label{teo:chevere1}`, `Language.graph`)**: In any forest ultraproduct
`IsForestUltraproduct H d U`, every `1`-object-variable `Language.graph`-definable set `φ(x, a)`
has nonstandard cardinality `p(α, β)` for some `p : MvPolynomial (Fin 2) ℤ`. -/
theorem nonstdCardGraph_eq_evalNonstdPoly_of_oneVar {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
  obtain ⟨r, p, ψ, D₀, G₀, hinj, hpart⟩ := exists_uniform_counting_partition_graph φ
  obtain ⟨hpart_U, hiff⟩ := partition_ultraproduct_graph hF φ p ψ D₀ G₀ hinj hpart
  obtain ⟨i, hi, _⟩ := hpart_U a
  exact ⟨p i, (hiff a i).mp hi⟩

/-- **Theorem 4.9 (`\label{teo:chevere2}`, `distLang`)**: For every `1`-object-variable formula
`φ(x, ȳ)` in `distLang`, there exist finitely many pairwise distinct polynomials
`p : Fin r → MvPolynomial (Fin 2) ℤ` and parameter formulas `ψ : Fin r → distLang.Formula (Fin m)`
such that across every forest ultraproduct `IsForestUltraproduct H d U`, `{ψ i}` partitions the
parameter space and `(ψ i).Realize a ↔ nonstdCardDist H U φ a = p_i(α, β)`. -/
theorem exists_partition_polynomials_oneVar_distLang {m : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ) (ψ : Fin r → distLang.Formula (Fin m)),
      Function.Injective p ∧
      ∀ {V : ℕ → Type*} [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)}
        [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ} {U : Ultrafilter ℕ},
        IsForestUltraproduct H d U →
        (∀ a : Fin m → (U : Filter ℕ).Product V, ∃! i : Fin r,
          @Formula.Realize distLang ((U : Filter ℕ).Product V)
            (distStructure (ultraproductGraph H U)) (Fin m) (ψ i) a) ∧
        (∀ (a : Fin m → (U : Filter ℕ).Product V) (i : Fin r),
          @Formula.Realize distLang ((U : Filter ℕ).Product V)
            (distStructure (ultraproductGraph H U)) (Fin m) (ψ i) a ↔
            nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p i)) := by
  obtain ⟨r, p, ψ, D₀, G₀, hinj, hpart⟩ := exists_uniform_counting_partition_distLang φ
  exact ⟨r, p, ψ, hinj, fun hF ↦ partition_ultraproduct_distLang hF φ p ψ D₀ G₀ hinj hpart⟩

/-- **Theorem 4.9 (`\label{teo:chevere2}`, `Language.graph`)**: For every `1`-object-variable
formula `φ(x, ȳ)` in `Language.graph`, there exist finitely many pairwise distinct polynomials
`p : Fin r → MvPolynomial (Fin 2) ℤ` and parameter formulas
`ψ : Fin r → Language.graph.Formula (Fin m)` partitioning the parameter space of every forest
ultraproduct and characterizing `nonstdCardGraph H U φ a = p_i(α, β)`. -/
theorem exists_partition_polynomials_oneVar_graph {m : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ)
      (ψ : Fin r → Language.graph.Formula (Fin m)),
      Function.Injective p ∧
      ∀ {V : ℕ → Type*} [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)}
        [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ} {U : Ultrafilter ℕ},
        IsForestUltraproduct H d U →
        (∀ a : Fin m → (U : Filter ℕ).Product V, ∃! i : Fin r,
          @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
            (ultraproductGraph H U).structure (Fin m) (ψ i) a) ∧
        (∀ (a : Fin m → (U : Filter ℕ).Product V) (i : Fin r),
          @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
            (ultraproductGraph H U).structure (Fin m) (ψ i) a ↔
            nonstdCardGraph H U φ a =
              evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p i)) := by
  obtain ⟨r, p, ψ, D₀, G₀, hinj, hpart⟩ := exists_uniform_counting_partition_graph φ
  exact ⟨r, p, ψ, hinj, fun hF ↦ partition_ultraproduct_graph hF φ p ψ D₀ G₀ hinj hpart⟩

end UltraproductCounting

/-! ## Remark 4.10: Two-Parameter Distance Conjunctions and Literal Refutations -/

section Remark410

/-- The `distLang` formula $D_{k_1}(x, y_1) \wedge D_{k_2}(x, y_2)$ in `Fin 1 ⊕ Fin 2`. -/
def twoDistConjFormula (k₁ k₂ : ℕ) : distLang.Formula (Fin 1 ⊕ Fin 2) :=
  distAtomFormula k₁ (Term.var (.inl 0)) (Term.var (.inr 0)) ⊓
    distAtomFormula k₂ (Term.var (.inl 0)) (Term.var (.inr 1))

/-- Definitional unfolding of `twoDistConjFormula`. -/
theorem twoDistConjFormula_def (k₁ k₂ : ℕ) :
    twoDistConjFormula k₁ k₂ =
      distAtomFormula k₁ (Term.var (.inl 0)) (Term.var (.inr 0)) ⊓
        distAtomFormula k₂ (Term.var (.inl 0)) (Term.var (.inr 1)) := by
  rfl

/-- Realization of `twoDistConjFormula` in `distStructure G`. -/
@[simp]
theorem realize_twoDistConjFormula {W : Type*} (G : SimpleGraph W) (k₁ k₂ : ℕ)
    (x : Fin 1 → W) (a : Fin 2 → W) :
    @Formula.Realize distLang W (distStructure G) (Fin 1 ⊕ Fin 2)
      (twoDistConjFormula k₁ k₂) (Sum.elim x a) ↔
      G.edist (x 0) (a 0) = k₁ ∧ G.edist (x 0) (a 1) = k₂ := by
  let _ : distLang.Structure W := distStructure G
  simp [twoDistConjFormula, Formula.realize_inf, realize_distAtomFormula]

/-- The `Language.graph` formula `graphDistFormula k₁ (.inl 0) (.inr 0) ⊓
graphDistFormula k₂ (.inl 0) (.inr 1)` representing $D_{k_1}(x, y_1) \wedge D_{k_2}(x, y_2)$. -/
noncomputable def twoDistConjGraphFormula (k₁ k₂ : ℕ) :
    Language.graph.Formula (Fin 1 ⊕ Fin 2) :=
  graphDistFormula k₁ (.inl 0) (.inr 0) ⊓ graphDistFormula k₂ (.inl 0) (.inr 1)

/-- Definitional unfolding of `twoDistConjGraphFormula`. -/
theorem twoDistConjGraphFormula_def (k₁ k₂ : ℕ) :
    twoDistConjGraphFormula k₁ k₂ =
      graphDistFormula k₁ (.inl 0) (.inr 0) ⊓ graphDistFormula k₂ (.inl 0) (.inr 1) := by
  rfl

/-- Realization of `twoDistConjGraphFormula` in `G.structure`. -/
@[simp]
theorem realize_twoDistConjGraphFormula {W : Type*} (G : SimpleGraph W) (k₁ k₂ : ℕ)
    (x : Fin 1 → W) (a : Fin 2 → W) :
    @Formula.Realize Language.graph W G.structure (Fin 1 ⊕ Fin 2)
      (twoDistConjGraphFormula k₁ k₂) (Sum.elim x a) ↔
      G.edist (x 0) (a 0) = k₁ ∧ G.edist (x 0) (a 1) = k₂ := by
  let _ : Language.graph.Structure W := G.structure
  simp only [twoDistConjGraphFormula, Formula.realize_inf, realize_graphDistFormula_iff_edist_eq,
    Sum.elim_inl, Sum.elim_inr]

/-- Exact equality of `nonstdCardGraph` and `nonstdCardDist` on two-parameter distance
conjunctions across any ultraproduct of simple graphs. -/
theorem nonstdCardGraph_twoDistConjGraphFormula_eq {V : ℕ → Type*}
    (H : ∀ k, SimpleGraph (V k)) (U : Ultrafilter ℕ) (k₁ k₂ : ℕ)
    (a : Fin 2 → (U : Filter ℕ).Product V) :
    nonstdCardGraph H U (twoDistConjGraphFormula k₁ k₂) a =
      nonstdCardDist H U (twoDistConjFormula k₁ k₂) a := by
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple' U a
  rw [nonstdCardGraph_cast, nonstdCardDist_cast, toFilterGerm_eq_iff]
  refine Eventually.of_forall fun k ↦ congrArg Nat.cast ?_
  let _ : Language.graph.Structure (V k) := (H k).structure
  let _ : distLang.Structure (V k) := distStructure (H k)
  rw [fiberCard_def, fiberCard_def]
  exact Nat.card_congr (_root_.Equiv.subtypeEquivRight fun x ↦
    (realize_twoDistConjGraphFormula (H k) k₁ k₂ x (fun r ↦ a_rep r k)).trans
      (realize_twoDistConjFormula (H k) k₁ k₂ x (fun r ↦ a_rep r k)).symm)

private lemma eq_of_isPath_of_length_add_lt_egirth' {W : Type*} {G : SimpleGraph W} {u v : W}
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hlen : (p.length + q.length : ℕ∞) < G.egirth) : p = q := by
  by_contra hne
  obtain ⟨_, _, _, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : G.egirth ≤ (p.length + q.length : ℕ∞) := by
    calc G.egirth ≤ (c.length : ℕ∞) := hc.egirth_le_length
      _ ≤ ((p.length + q.length : ℕ) : ℕ∞) := Nat.cast_le.mpr hcl
      _ = (p.length : ℕ∞) + q.length := Nat.cast_add _ _
  exact not_lt_of_ge hle hlen

private lemma edist_eq_length_of_isPath_of_two_mul_lt_egirth' {W : Type*} {G : SimpleGraph W}
    {u v : W} {p : G.Walk u v} (hp : p.IsPath) (hlen : (2 * p.length : ℕ∞) < G.egirth) :
    G.edist u v = p.length := by
  refine le_antisymm p.edist_le ?_
  obtain ⟨q, hq, hq_dist⟩ := p.reachable.exists_path_of_dist
  have hq_le : q.length ≤ p.length := hq_dist ▸ G.dist_le p
  have hsum : (p.length + q.length : ℕ∞) < G.egirth :=
    lt_of_le_of_lt (by exact_mod_cast (by omega : p.length + q.length ≤ 2 * p.length)) hlen
  rw [eq_of_isPath_of_length_add_lt_egirth' hp hq hsum, hq_dist, p.reachable.coe_dist_eq_edist]

private lemma getVert_injOn_of_isPath' {W : Type*} {G : SimpleGraph W} {u v : W}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have h1 : p.support[i]'(by rw [p.length_support]; omega) =
      p.support[j]'(by rw [p.length_support]; omega) := by
    rw [← p.getVert_eq_support_getElem hi, ← p.getVert_eq_support_getElem hj, heq]
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp h1

private lemma length_takeUntil_getVert_of_isPath {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    {u v : W} {p : G.Walk u v} (hp : p.IsPath) {r : ℕ} (hr : r ≤ p.length)
    (hc : p.getVert r ∈ p.support := p.getVert_mem_support r) :
    (p.takeUntil (p.getVert r) hc).length = r := by
  have happ := Walk.take_spec p hc
  have hlen_le : (p.takeUntil (p.getVert r) hc).length ≤ p.length :=
    p.length_takeUntil_le_length hc
  have hgv : p.getVert (p.takeUntil (p.getVert r) hc).length = p.getVert r := by
    have hstep := congrArg (fun w : G.Walk u v ↦
      w.getVert (p.takeUntil (p.getVert r) hc).length) happ
    rw [← hstep, Walk.getVert_append,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), Nat.sub_self, Walk.getVert_zero]
  exact getVert_injOn_of_isPath' hp hlen_le hr hgv

private lemma length_takeUntil_of_getVert {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    {u v z : W} {p : G.Walk u v} (hp : p.IsPath) {r : ℕ} (hr : r ≤ p.length)
    (hz : z ∈ p.support) (hgz : p.getVert r = z) :
    (p.takeUntil z hz).length = r := by
  subst hgz
  exact length_takeUntil_getVert_of_isPath hp hr hz

private lemma length_dropUntil_eq_sub {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    {u v c : W} (p : G.Walk u v) (hc : c ∈ p.support) :
    (p.dropUntil c hc).length = p.length - (p.takeUntil c hc).length := by
  have h := congrArg Walk.length (Walk.take_spec p hc)
  rw [Walk.length_append] at h
  omega

private lemma path_support_starConvex {W : Type*} {G : SimpleGraph W} {u v c : W}
    {d₁₂ D : ℕ} {q₀ : G.Walk u v} (hq₀ : q₀.IsPath) (hq₀_len : q₀.length = d₁₂)
    (hdD : d₁₂ ≤ D) (hg : (2 * D + 1 : ℕ∞) ≤ G.egirth) (hc : c ∈ q₀.support) :
    ∀ a ∈ q₀.support, ∃ q : G.Walk a c,
      q.IsPath ∧ q.length = G.dist a c ∧ q.length ≤ d₁₂ ∧ ∀ w ∈ q.support, w ∈ q₀.support := by
  classical
  intro a ha
  let q₁ := q₀.takeUntil a ha
  have hq₁ : q₁.IsPath := hq₀.takeUntil ha
  have hq₁_len : q₁.length ≤ d₁₂ := hq₀_len ▸ q₀.length_takeUntil_le_length ha
  have hq₁_supp : ∀ w ∈ q₁.support, w ∈ q₀.support := fun _ hw ↦
    q₀.support_takeUntil_subset_support ha hw
  have finish : ∀ q : G.Walk a c, q.IsPath → q.length ≤ d₁₂ →
      (∀ w ∈ q.support, w ∈ q₀.support) →
      ∃ q' : G.Walk a c, q'.IsPath ∧ q'.length = G.dist a c ∧ q'.length ≤ d₁₂ ∧
        ∀ w ∈ q'.support, w ∈ q₀.support := by
    intro q hq hq_len hq_supp
    obtain ⟨q', hq', hq'_dist⟩ := q.reachable.exists_path_of_dist
    have hq'_le : q'.length ≤ d₁₂ := (hq'_dist ▸ G.dist_le q).trans hq_len
    have hsum : (q.length + q'.length : ℕ∞) < G.egirth := by
      have h1 : ((q.length + q'.length : ℕ) : ℕ∞) < ((2 * D + 1 : ℕ) : ℕ∞) :=
        Nat.cast_lt.mpr (by omega)
      have hlt : (q.length : ℕ∞) + q'.length < (2 * D + 1 : ℕ∞) := by exact_mod_cast h1
      exact lt_of_lt_of_le hlt hg
    rw [← eq_of_isPath_of_length_add_lt_egirth' hq hq' hsum] at hq'_dist
    exact ⟨q, hq, hq'_dist, hq_len, hq_supp⟩
  by_cases hc₁ : c ∈ q₁.support
  · refine finish (q₁.dropUntil c hc₁).reverse (hq₁.dropUntil hc₁).reverse
      (by rw [Walk.length_reverse]; exact (q₁.length_dropUntil_le_length hc₁).trans hq₁_len)
      fun w hw ↦ ?_
    rw [Walk.support_reverse, List.mem_reverse] at hw
    exact hq₁_supp w (q₁.support_dropUntil_subset_support hc₁ hw)
  · have hc₂ : c ∈ (q₀.dropUntil a ha).support := by
      have hspec := Walk.take_spec q₀ ha
      rw [← hspec, Walk.mem_support_append_iff] at hc
      exact hc.resolve_left hc₁
    let q₂ := q₀.dropUntil a ha
    refine finish (q₂.takeUntil c hc₂) ((hq₀.dropUntil ha).takeUntil hc₂)
      ((q₂.length_takeUntil_le_length hc₂).trans
        ((q₀.length_dropUntil_le_length ha).trans_eq hq₀_len))
      fun w hw ↦ q₀.support_dropUntil_subset_support ha (q₂.support_takeUntil_subset_support hc₂ hw)

private lemma exists_ell_of_edist_pair_high_girth {W : Type*} {G : SimpleGraph W}
    {u v x : W} {k₁ k₂ d₁₂ : ℕ} (hd_le : d₁₂ ≤ k₁ + k₂)
    (q₀ : G.Walk u v) (hq₀ : q₀.IsPath) (hq₀_len : q₀.length = d₁₂)
    (hx₁ : G.edist x u = k₁) (hx₂ : G.edist x v = k₂)
    (hg : (2 * (k₁ + k₂) + 1 : ℕ∞) ≤ G.egirth) :
    ∃ ℓ ≤ min k₁ k₂, d₁₂ = k₁ + k₂ - 2 * ℓ ∧
      x ∈ G.avoidBranchSphere (q₀.getVert (k₁ - ℓ)) ℓ {z | z ∈ q₀.support} := by
  classical
  have hux : G.edist u x = k₁ := by rwa [SimpleGraph.edist_comm]
  obtain ⟨w₁, hw₁⟩ := G.exists_walk_of_edist_eq_coe hux
  obtain ⟨p₁, hp₁, hp₁_dist⟩ := w₁.reachable.exists_path_of_dist
  have hp₁_len : p₁.length = k₁ := by
    have hcoe := w₁.reachable.coe_dist_eq_edist
    rw [hux] at hcoe
    exact hp₁_dist.trans (Nat.cast_injective hcoe)
  obtain ⟨w₂, hw₂⟩ := G.exists_walk_of_edist_eq_coe hx₂
  obtain ⟨p₂, hp₂, hp₂_dist⟩ := w₂.reachable.exists_path_of_dist
  have hp₂_len : p₂.length = k₂ := by
    have hcoe := w₂.reachable.coe_dist_eq_edist
    rw [hx₂] at hcoe
    exact hp₂_dist.trans (Nat.cast_injective hcoe)
  let hitSet : Finset (Fin (k₁ + 1)) :=
    Finset.univ.filter fun j : Fin (k₁ + 1) ↦ p₁.getVert j.1 ∈ q₀.support
  have h0_mem : (0 : Fin (k₁ + 1)) ∈ hitSet := by
    simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
      Walk.getVert_zero]
    exact q₀.start_mem_support
  obtain ⟨jmax, hjmax_mem, hjmax_max⟩ := hitSet.exists_max_image Fin.val ⟨0, h0_mem⟩
  have hcmem_q : p₁.getVert jmax.1 ∈ q₀.support := (Finset.mem_filter.mp hjmax_mem).2
  let c := p₁.getVert jmax.1
  have hjmax_le : jmax.1 ≤ p₁.length := by omega
  have hcmem_p₁ : c ∈ p₁.support := p₁.getVert_mem_support jmax.1
  let p₁_pre := p₁.takeUntil c hcmem_p₁
  let p₁_tail := p₁.dropUntil c hcmem_p₁
  let q₀_pre := q₀.takeUntil c hcmem_q
  let q₀_tail := q₀.dropUntil c hcmem_q
  have hp₁_pre_len : p₁_pre.length = jmax.1 :=
    length_takeUntil_getVert_of_isPath hp₁ hjmax_le hcmem_p₁
  have hq₀_pre_le : q₀_pre.length ≤ d₁₂ := hq₀_len ▸ q₀.length_takeUntil_le_length hcmem_q
  have hpre_eq : p₁_pre = q₀_pre := by
    refine eq_of_isPath_of_length_add_lt_egirth' (hp₁.takeUntil hcmem_p₁)
      (hq₀.takeUntil hcmem_q) ?_
    exact lt_of_lt_of_le (by exact_mod_cast (by
      omega : p₁_pre.length + q₀_pre.length < 2 * (k₁ + k₂) + 1)) hg
  have hq₀_pre_len : q₀_pre.length = jmax.1 := by
    rw [← hpre_eq, hp₁_pre_len]
  have hp₁_tail_avoid : ∀ w ∈ p₁_tail.support, w ∈ q₀.support → w = c := by
    intro w hw hwg
    by_contra hwc
    have hwp : w ∈ p₁.support := p₁.support_dropUntil_subset_support hcmem_p₁ hw
    obtain ⟨j, hgj, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
    have hj_gt : jmax.1 < j := by
      by_contra hle
      have hj_le' : j ≤ p₁_pre.length := hp₁_pre_len.symm ▸ Nat.not_lt.mp hle
      have hw_pre : w ∈ p₁_pre.support := by
        have hspec := Walk.take_spec p₁ hcmem_p₁
        rw [← hgj, ← hspec, Walk.getVert_append]
        split_ifs with hlt
        · exact p₁_pre.getVert_mem_support j
        · have heq_len : j = p₁_pre.length := Nat.le_antisymm hj_le' (Nat.not_lt.mp hlt)
          rw [heq_len, Nat.sub_self, Walk.getVert_zero]
          exact p₁_pre.end_mem_support
      have hw_tail : w ∈ p₁_tail.support.tail := by
        rw [← Walk.cons_tail_support] at hw
        exact (List.mem_cons.mp hw).resolve_left hwc
      have happ_path := (Walk.isPath_append p₁_pre p₁_tail).mp
        ((Walk.take_spec p₁ hcmem_p₁).symm ▸ hp₁)
      exact happ_path.2.2 hw_pre hw_tail
    have hj_fin : ⟨j, by omega⟩ ∈ hitSet := by
      simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hgj]
    have hj_le_max := hjmax_max ⟨j, by omega⟩ hj_fin
    change j ≤ jmax.1 at hj_le_max
    omega
  have hp₁_tail_len : p₁_tail.length = k₁ - jmax.1 := by
    rw [length_dropUntil_eq_sub, hp₁_len, hp₁_pre_len]
  have hq₀_tail_len : q₀_tail.length = d₁₂ - jmax.1 := by
    rw [length_dropUntil_eq_sub, hq₀_len, hq₀_pre_len]
  have happ_path : (p₁_tail.reverse.append q₀_tail).IsPath := by
    refine (Walk.isPath_append p₁_tail.reverse q₀_tail).mpr
      ⟨(hp₁.dropUntil hcmem_p₁).reverse, (hq₀.dropUntil hcmem_q).tail, fun w hwp hwq ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hwp
    have hwc : w = c := hp₁_tail_avoid w hwp
      (q₀.support_dropUntil_subset_support hcmem_q (List.mem_of_mem_tail hwq))
    have hc_not : c ∉ q₀_tail.support.tail := by
      have hnd := (hq₀.dropUntil hcmem_q).support_nodup
      rw [← Walk.cons_tail_support] at hnd
      exact (List.nodup_cons.mp hnd).1
    exact hc_not (hwc ▸ hwq)
  have happ_eq_p₂ : p₁_tail.reverse.append q₀_tail = p₂ := by
    refine eq_of_isPath_of_length_add_lt_egirth' happ_path hp₂ ?_
    rw [Walk.length_append, Walk.length_reverse]
    exact lt_of_lt_of_le (by exact_mod_cast (by
      omega : p₁_tail.length + q₀_tail.length + p₂.length < 2 * (k₁ + k₂) + 1)) hg
  have hlen_eq : p₁_tail.length + q₀_tail.length = k₂ := by
    have h := congrArg Walk.length happ_eq_p₂
    rwa [Walk.length_append, Walk.length_reverse, hp₂_len] at h
  have hjmax_le_d : jmax.1 ≤ d₁₂ := hq₀_pre_len ▸ hq₀_pre_le
  let ℓ := p₁_tail.length
  have hℓ_le : ℓ ≤ min k₁ k₂ := by dsimp only [ℓ]; omega
  have hd_eq : d₁₂ = k₁ + k₂ - 2 * ℓ := by dsimp only [ℓ]; omega
  have hc_vert : q₀.getVert (k₁ - ℓ) = c := by
    have hr_eq : k₁ - ℓ = q₀_pre.length := by dsimp only [ℓ]; omega
    have hstep := congrArg (fun w : G.Walk u v ↦ w.getVert q₀_pre.length)
      (Walk.take_spec q₀ hcmem_q)
    rw [hr_eq, ← hstep, Walk.getVert_append,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), Nat.sub_self, Walk.getVert_zero]
  have hed_cx : G.edist c x = ℓ := by
    refine edist_eq_length_of_isPath_of_two_mul_lt_egirth' (hp₁.dropUntil hcmem_p₁) ?_
    exact lt_of_lt_of_le (by exact_mod_cast (by
      omega : 2 * p₁_tail.length < 2 * (k₁ + k₂) + 1)) hg
  refine ⟨ℓ, hℓ_le, hd_eq, ?_⟩
  rw [hc_vert, mem_avoidBranchSphere_iff]
  exact ⟨hed_cx, p₁_tail, hp₁.dropUntil hcmem_p₁, rfl, hp₁_tail_avoid⟩

private lemma twoDistConj_set_eq_avoidBranchSphere {W : Type*} {G : SimpleGraph W}
    {u v : W} {k₁ k₂ ℓ : ℕ} (hℓ : ℓ ≤ min k₁ k₂)
    (q₀ : G.Walk u v) (hq₀ : q₀.IsPath) (hq₀_len : q₀.length = k₁ + k₂ - 2 * ℓ)
    (hg : (2 * (k₁ + k₂) + 1 : ℕ∞) ≤ G.egirth) :
    {x : W | G.edist x u = k₁ ∧ G.edist x v = k₂} =
      G.avoidBranchSphere (q₀.getVert (k₁ - ℓ)) ℓ {z | z ∈ q₀.support} := by
  classical
  let d₁₂ := k₁ + k₂ - 2 * ℓ
  let S : Set W := {z | z ∈ q₀.support}
  let r₁ := k₁ - ℓ
  have hr₁_le : r₁ ≤ d₁₂ := by dsimp only [r₁, d₁₂]; omega
  let c := q₀.getVert r₁
  have hc_mem : c ∈ q₀.support := q₀.getVert_mem_support r₁
  have hd_le : d₁₂ ≤ k₁ + k₂ := by dsimp only [d₁₂]; omega
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, fun hx_sph ↦ ?_⟩
  · obtain ⟨ℓ', hℓ'_le, hd', hx'⟩ :=
      exists_ell_of_edist_pair_high_girth hd_le q₀ hq₀ hq₀_len hx₁ hx₂ hg
    have hℓ_eq : ℓ' = ℓ := by omega
    rwa [hℓ_eq] at hx'
  · have hadd := edist_eq_edist_add_of_mem_avoidBranchSphere
      (D := d₁₂) (S := S) (c := c) (b := x) (ℓ := ℓ)
      (path_support_starConvex hq₀ hq₀_len le_rfl
        (le_trans (by exact_mod_cast (by omega : 2 * d₁₂ + 1 ≤ 2 * (k₁ + k₂) + 1)) hg) hc_mem)
      hx_sph
      (le_trans (by exact_mod_cast (by omega : 2 * (d₁₂ + ℓ) + 1 ≤ 2 * (k₁ + k₂) + 1)) hg)
    have hpre_len : (q₀.takeUntil c hc_mem).length = r₁ :=
      length_takeUntil_getVert_of_isPath hq₀ (hq₀_len ▸ hr₁_le) hc_mem
    have htail_len : (q₀.dropUntil c hc_mem).length = k₂ - ℓ := by
      rw [length_dropUntil_eq_sub, hq₀_len, hpre_len]
      dsimp only [r₁, d₁₂]
      omega
    have huc : G.edist u c = r₁ := by
      rw [← hpre_len]
      refine edist_eq_length_of_isPath_of_two_mul_lt_egirth' (hq₀.takeUntil hc_mem) ?_
      exact lt_of_lt_of_le (by exact_mod_cast (by
        omega : 2 * (q₀.takeUntil c hc_mem).length < 2 * (k₁ + k₂) + 1)) hg
    have hcv : G.edist c v = (k₂ - ℓ : ℕ) := by
      rw [← htail_len]
      refine edist_eq_length_of_isPath_of_two_mul_lt_egirth' (hq₀.dropUntil hc_mem) ?_
      exact lt_of_lt_of_le (by exact_mod_cast (by
        omega : 2 * (q₀.dropUntil c hc_mem).length < 2 * (k₁ + k₂) + 1)) hg
    have hxu := hadd u q₀.start_mem_support
    have hxv := hadd v q₀.end_mem_support
    rw [SimpleGraph.edist_comm, huc, ← Nat.cast_add,
      show r₁ + ℓ = k₁ by dsimp only [r₁]; omega] at hxu
    rw [SimpleGraph.edist_comm, show G.edist v c = G.edist c v from SimpleGraph.edist_comm,
      hcv, ← Nat.cast_add, show (k₂ - ℓ) + ℓ = k₂ by omega] at hxv
    exact ⟨hxu, hxv⟩

private lemma ncard_neighborSet_inter_path_support {W : Type*} {G : SimpleGraph W}
    {u v : W} {d₁₂ K r₁ : ℕ} (q₀ : G.Walk u v) (hq₀ : q₀.IsPath) (hq₀_len : q₀.length = d₁₂)
    (hdK : d₁₂ ≤ K) (hr₁ : r₁ ≤ d₁₂) (hg : (2 * K + 2 : ℕ∞) ≤ G.egirth) :
    (G.neighborSet (q₀.getVert r₁) ∩ {z | z ∈ q₀.support}).ncard =
      if d₁₂ = 0 then 0 else if r₁ = 0 ∨ r₁ = d₁₂ then 1 else 2 := by
  classical
  let c := q₀.getVert r₁
  let S : Set W := {z | z ∈ q₀.support}
  have hr₁_len : r₁ ≤ q₀.length := hq₀_len ▸ hr₁
  by_cases hd0 : d₁₂ = 0
  · subst hd0
    have hr0 : r₁ = 0 := by omega
    subst hr0
    have hem : G.neighborSet c ∩ S = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_empty_iff_false, iff_false, not_and]
      intro hadj hzs
      obtain ⟨j, hgj, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzs
      have hj0 : j = 0 := by omega
      subst hj0
      rw [← hgj] at hadj
      exact G.irrefl hadj
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hem, Set.ncard_empty]
  · have hd_pos : 0 < d₁₂ := Nat.pos_of_ne_zero hd0
    have hK_pos : 1 ≤ K := hd_pos.trans_le hdK
    have hset_eq : G.neighborSet c ∩ S =
        {z : W | (0 < r₁ ∧ z = q₀.getVert (r₁ - 1)) ∨
          (r₁ < d₁₂ ∧ z = q₀.getVert (r₁ + 1))} := by
      ext z
      simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_ofPred_eq, S]
      constructor
      · rintro ⟨hadj, hzs⟩
        obtain ⟨j, hgj, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzs
        have hj_d : j ≤ d₁₂ := hq₀_len ▸ hj_le
        rcases lt_trichotomy j r₁ with hj_lt | rfl | hj_gt
        · by_cases hstep : j + 1 = r₁
          · exact Or.inl ⟨by omega, by rw [← hgj, show j = r₁ - 1 by omega]⟩
          · exfalso
            have hc_mem : c ∈ q₀.support := q₀.getVert_mem_support r₁
            let q_pre := q₀.takeUntil c hc_mem
            have hq_pre : q_pre.IsPath := hq₀.takeUntil hc_mem
            have hq_pre_len : q_pre.length = r₁ :=
              length_takeUntil_getVert_of_isPath hq₀ hr₁_len hc_mem
            have hz_pre : z ∈ q_pre.support := by
              have hspec := Walk.take_spec q₀ hc_mem
              have hgv := congrArg (fun w : G.Walk u v ↦ w.getVert j) hspec
              rw [Walk.getVert_append,
                ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j < q_pre.length) h] at hgv
              rw [← hgj, ← hgv]
              exact q_pre.getVert_mem_support j
            have hz_len : (q_pre.takeUntil z hz_pre).length = j := by
              have hspec := Walk.take_spec q₀ hc_mem
              have hgv := congrArg (fun w : G.Walk u v ↦ w.getVert j) hspec
              rw [Walk.getVert_append,
                ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j < q_pre.length) h] at hgv
              exact length_takeUntil_of_getVert hq_pre (by omega) hz_pre (hgv.trans hgj)
            let w_seg := q_pre.dropUntil z hz_pre
            have hw_seg_len : w_seg.length = r₁ - j := by
              rw [length_dropUntil_eq_sub, hq_pre_len, hz_len]
            have hsum : (w_seg.length + hadj.symm.toWalk.length : ℕ∞) < G.egirth := by
              rw [Adj.length_toWalk]
              exact lt_of_lt_of_le (by exact_mod_cast (by
                omega : w_seg.length + 1 < 2 * K + 2)) hg
            have heq := eq_of_isPath_of_length_add_lt_egirth' (hq_pre.dropUntil hz_pre)
              hadj.symm.isPath_toWalk hsum
            have hl := congrArg Walk.length heq
            rw [hw_seg_len, Adj.length_toWalk] at hl
            omega
        · exfalso; rw [← hgj] at hadj; exact G.irrefl hadj
        · by_cases hstep : j = r₁ + 1
          · exact Or.inr ⟨by omega, by rw [← hgj, hstep]⟩
          · exfalso
            let q_jz := q₀.takeUntil z hzs
            have hq_jz : q_jz.IsPath := hq₀.takeUntil hzs
            have hq_jz_len : q_jz.length = j :=
              length_takeUntil_of_getVert hq₀ hj_le hzs hgj
            have hc_jz : c ∈ q_jz.support := by
              have hspec := Walk.take_spec q₀ hzs
              have hgv := congrArg (fun w : G.Walk u v ↦ w.getVert r₁) hspec
              rw [Walk.getVert_append,
                ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r₁ < q_jz.length) h] at hgv
              change q₀.getVert r₁ ∈ q_jz.support
              rw [← hgv]
              exact q_jz.getVert_mem_support r₁
            have hc_len : (q_jz.takeUntil c hc_jz).length = r₁ := by
              have hspec := Walk.take_spec q₀ hzs
              have hgv := congrArg (fun w : G.Walk u v ↦ w.getVert r₁) hspec
              rw [Walk.getVert_append,
                ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r₁ < q_jz.length) h] at hgv
              exact length_takeUntil_of_getVert hq_jz (by omega) hc_jz hgv
            let w_seg := q_jz.dropUntil c hc_jz
            have hw_seg_len : w_seg.length = j - r₁ := by
              rw [length_dropUntil_eq_sub, hq_jz_len, hc_len]
            have hsum : (w_seg.length + hadj.toWalk.length : ℕ∞) < G.egirth := by
              rw [Adj.length_toWalk]
              exact lt_of_lt_of_le (by exact_mod_cast (by
                omega : w_seg.length + 1 < 2 * K + 2)) hg
            have heq := eq_of_isPath_of_length_add_lt_egirth' (hq_jz.dropUntil hc_jz)
              hadj.isPath_toWalk hsum
            have hl := congrArg Walk.length heq
            rw [hw_seg_len, Adj.length_toWalk] at hl
            omega
      · rintro (⟨hr_pos, rfl⟩ | ⟨hr_lt, rfl⟩)
        · have hadj := q₀.adj_getVert_succ (show r₁ - 1 < q₀.length by omega)
          rw [show r₁ - 1 + 1 = r₁ by omega] at hadj
          exact ⟨hadj.symm, q₀.getVert_mem_support (r₁ - 1)⟩
        · exact ⟨q₀.adj_getVert_succ (show r₁ < q₀.length by omega),
            q₀.getVert_mem_support (r₁ + 1)⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0, hset_eq]
    by_cases hbd : r₁ = 0 ∨ r₁ = d₁₂
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbd h]
      rcases hbd with hbd0 | hbd1
      · subst hbd0
        have hsing : {z : W | (0 < 0 ∧ z = q₀.getVert (0 - 1)) ∨
            (0 < d₁₂ ∧ z = q₀.getVert (0 + 1))} = {q₀.getVert 1} := by
          ext z; simp [hd_pos]
        rw [hsing, Set.ncard_singleton]
      · have hsing : {z : W | (0 < r₁ ∧ z = q₀.getVert (r₁ - 1)) ∨
            (r₁ < d₁₂ ∧ z = q₀.getVert (r₁ + 1))} = {q₀.getVert (d₁₂ - 1)} := by
          rw [hbd1]
          ext z; simp [hd_pos]
        rw [hsing, Set.ncard_singleton]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbd]
      have hr_pos : 0 < r₁ := by omega
      have hr_lt : r₁ < d₁₂ := by omega
      have hpair : {z : W | (0 < r₁ ∧ z = q₀.getVert (r₁ - 1)) ∨
          (r₁ < d₁₂ ∧ z = q₀.getVert (r₁ + 1))} =
          {q₀.getVert (r₁ - 1), q₀.getVert (r₁ + 1)} := by
        ext z; simp [hr_pos, hr_lt]
      have hne : q₀.getVert (r₁ - 1) ≠ q₀.getVert (r₁ + 1) := fun heq ↦ by
        have := getVert_injOn_of_isPath' hq₀ (by omega) (by omega) heq
        omega
      rw [hpair, Set.ncard_pair hne]

private lemma card_twoDistConj_of_high_girth {W : Type*} [Finite W] (G : SimpleGraph W)
    [G.LocallyFinite] {d k₁ k₂ : ℕ} (hreg : G.IsRegularOfDegree d)
    (hg : (2 * (k₁ + k₂) + 2 : ℕ∞) ≤ G.egirth) (u v : W) :
    let F := @fiberCard distLang W (distStructure G) 1 2 (twoDistConjFormula k₁ k₂) ![u, v]
    (G.edist u v = (k₁ + k₂ : ℕ) → F = 1) ∧
    (k₁ ≠ k₂ → G.edist u v = (max k₁ k₂ - min k₁ k₂ : ℕ) → F = (d - 1) ^ min k₁ k₂) ∧
    (k₁ = k₂ → 1 ≤ k₁ → u = v → F = d * (d - 1) ^ (k₁ - 1)) ∧
    (∀ ℓ : ℕ, 0 < ℓ → ℓ < min k₁ k₂ → G.edist u v = (k₁ + k₂ - 2 * ℓ : ℕ) →
      F = (d - 2) * (d - 1) ^ (ℓ - 1)) ∧
    ((∀ ℓ : ℕ, ℓ ≤ min k₁ k₂ → G.edist u v ≠ (k₁ + k₂ - 2 * ℓ : ℕ)) → F = 0) := by
  classical
  let _ : distLang.Structure W := distStructure G
  intro F
  let S_sol : Set W := {x : W | G.edist x u = k₁ ∧ G.edist x v = k₂}
  have hF_ncard : F = S_sol.ncard := by
    dsimp only [F, fiberCard_def]
    rw [← Nat.card_coe_set_eq S_sol]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1 0, (realize_twoDistConjFormula G k₁ k₂ x.1 ![u, v]).mp x.2⟩
        invFun := fun x ↦ ⟨fun _ ↦ x.1, (realize_twoDistConjFormula G k₁ k₂ _ _).mpr x.2⟩
        left_inv := fun x ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
  have hg1 : (2 * (k₁ + k₂) + 1 : ℕ∞) ≤ G.egirth :=
    le_trans (by exact_mod_cast (by omega : 2 * (k₁ + k₂) + 1 ≤ 2 * (k₁ + k₂) + 2)) hg
  have hcase_ell : ∀ ℓ : ℕ, ℓ ≤ min k₁ k₂ → G.edist u v = (k₁ + k₂ - 2 * ℓ : ℕ) →
      ∃ (d₁₂ : ℕ) (q₀ : G.Walk u v),
        q₀.IsPath ∧ q₀.length = d₁₂ ∧ d₁₂ = k₁ + k₂ - 2 * ℓ ∧
        S_sol = G.avoidBranchSphere (q₀.getVert (k₁ - ℓ)) ℓ {z | z ∈ q₀.support} ∧
        (1 ≤ ℓ → S_sol.ncard =
          (d - if d₁₂ = 0 then 0 else if k₁ - ℓ = 0 ∨ k₁ - ℓ = d₁₂ then 1 else 2) *
            (d - 1) ^ (ℓ - 1)) := by
    intro ℓ hℓ hd_eq
    obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe hd_eq
    obtain ⟨q₀, hq₀, hq₀_dist⟩ := w.reachable.exists_path_of_dist
    have hq₀_len : q₀.length = k₁ + k₂ - 2 * ℓ := by
      have hcoe := w.reachable.coe_dist_eq_edist
      rw [hd_eq] at hcoe
      exact hq₀_dist.trans (Nat.cast_injective hcoe)
    have hset := twoDistConj_set_eq_avoidBranchSphere hℓ q₀ hq₀ hq₀_len hg1
    refine ⟨k₁ + k₂ - 2 * ℓ, q₀, hq₀, hq₀_len, rfl, hset, fun hℓ1 ↦ ?_⟩
    let r₁ := k₁ - ℓ
    have hr₁_le : r₁ ≤ k₁ + k₂ - 2 * ℓ := by dsimp only [r₁]; omega
    have hsc := path_support_starConvex hq₀ hq₀_len (by omega : k₁ + k₂ - 2 * ℓ ≤ k₁ + k₂) hg1
      (q₀.getVert_mem_support r₁)
    have hnc := ncard_avoidBranchSphere_eq_of_two_mul_add_one_le_egirth
      (S := {z | z ∈ q₀.support}) hreg hℓ1
      (le_trans (by exact_mod_cast (by omega : 2 * ℓ + 1 ≤ 2 * (k₁ + k₂) + 1)) hg1)
      (fun a ha _ ↦ let ⟨q, hq, hd_q, _, hqs⟩ := hsc a ha; ⟨q, hq, hd_q, hqs⟩)
    have hdeg_inter := ncard_neighborSet_inter_path_support q₀ hq₀ hq₀_len
      (by omega : k₁ + k₂ - 2 * ℓ ≤ k₁ + k₂) hr₁_le hg
    change S_sol.ncard = _
    dsimp only [S_sol]
    rw [hset, hnc, hdeg_inter]
  refine ⟨fun h1 ↦ ?_, fun hne h2 ↦ ?_, fun heq hk1 huv ↦ ?_, fun ℓ hℓ0 hℓ_lt h4 ↦ ?_,
    fun h5 ↦ ?_⟩
  · obtain ⟨_, q₀, _, _, _, hset, _⟩ := hcase_ell 0 (Nat.zero_le _) (by simpa using h1)
    rw [hF_ncard, hset, avoidBranchSphere_zero, Set.ncard_singleton]
  · have hd_eq : G.edist u v = (k₁ + k₂ - 2 * min k₁ k₂ : ℕ) := by
      rwa [show k₁ + k₂ - 2 * min k₁ k₂ = max k₁ k₂ - min k₁ k₂ by omega]
    obtain ⟨d₁₂, q₀, _, _, hd₁₂, hset, hnc⟩ := hcase_ell (min k₁ k₂) le_rfl hd_eq
    by_cases hm0 : min k₁ k₂ = 0
    · rw [hm0, pow_zero]
      rw [hF_ncard, hset, hm0, avoidBranchSphere_zero, Set.ncard_singleton]
    · have hm1 : 1 ≤ min k₁ k₂ := Nat.pos_of_ne_zero hm0
      have hd₁₂_ne : d₁₂ ≠ 0 := by omega
      have hbd : k₁ - min k₁ k₂ = 0 ∨ k₁ - min k₁ k₂ = d₁₂ := by omega
      have hres := hnc hm1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd₁₂_ne),
        ite_eq_left_iff.mpr (fun h ↦ absurd hbd h)] at hres
      rw [hF_ncard, hres, mul_comm, ← pow_succ, Nat.sub_add_cancel hm1]
  · subst heq; subst huv
    obtain ⟨d₁₂, q₀, _, _, hd₁₂, hset, hnc⟩ :=
      hcase_ell k₁ (by simp) (by
        rw [SimpleGraph.edist_self, show k₁ + k₁ - 2 * k₁ = 0 by omega, Nat.cast_zero])
    have hd0 : d₁₂ = 0 := by omega
    have hres := hnc hk1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h), Nat.sub_zero] at hres
    rw [hF_ncard, hres]
  · obtain ⟨d₁₂, q₀, _, _, hd₁₂, hset, hnc⟩ := hcase_ell ℓ hℓ_lt.le h4
    have hd_ne : d₁₂ ≠ 0 := by omega
    have hbd_not : ¬ (k₁ - ℓ = 0 ∨ k₁ - ℓ = d₁₂) := by omega
    have hres := hnc hℓ0
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd_ne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hbd_not)] at hres
    rw [hF_ncard, hres]
  · have hem : S_sol = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx₁, hx₂⟩
      have huv_le : G.edist u v ≤ (k₁ + k₂ : ℕ) := by
        calc G.edist u v ≤ G.edist u x + G.edist x v := G.edist_triangle
          _ = (k₁ : ℕ∞) + k₂ := by rw [SimpleGraph.edist_comm, hx₁, hx₂]
          _ = ((k₁ + k₂ : ℕ) : ℕ∞) := (Nat.cast_add k₁ k₂).symm
      have huv_ne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) huv_le
      let d₁₂ := (G.edist u v).toNat
      have hd_eq : G.edist u v = d₁₂ := (ENat.natCast_toNat huv_ne).symm
      have hd_le : d₁₂ ≤ k₁ + k₂ := Nat.cast_le.mp (hd_eq ▸ huv_le)
      obtain ⟨w, _⟩ := G.exists_walk_of_edist_eq_coe hd_eq
      obtain ⟨q₀, hq₀, hq₀_dist⟩ := w.reachable.exists_path_of_dist
      have hq₀_len : q₀.length = d₁₂ := by
        have hcoe := w.reachable.coe_dist_eq_edist
        rw [hd_eq] at hcoe
        exact hq₀_dist.trans (Nat.cast_injective hcoe)
      obtain ⟨ℓ, hℓ_le, hd_ℓ, _⟩ :=
        exists_ell_of_edist_pair_high_girth hd_le q₀ hq₀ hq₀_len hx₁ hx₂ hg1
      exact h5 ℓ hℓ_le (hd_eq.trans (congrArg Nat.cast hd_ℓ))
    rw [hF_ncard, hem, Set.ncard_empty]

private lemma toFilterGerm_sub_one_pow {d : ℕ → ℕ} {U : Ultrafilter ℕ} (m : ℕ)
    (hd : ∀ᶠ k in (U : Filter ℕ), 2 ≤ d k) :
    toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ (((d k - 1) ^ m : ℕ) : ℤ)) =
      (nonstdBeta d U - 1) ^ m := by
  rw [nonstdBeta_def]
  simp only [toFilterGerm_def]
  rw [← Filter.Germ.coe_one, ← Filter.Germ.coe_sub, ← Filter.Germ.coe_pow]
  rw [← toFilterGerm_def, ← toFilterGerm_def, toFilterGerm_eq_iff]
  refine hd.mono fun k hk ↦ ?_
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.one_apply, Nat.cast_pow,
    Int.ofNat_sub (by omega : 1 ≤ d k)]
  rfl

/-- **Sharp exact two-parameter distance conjunction counting (Remark 4.10)**: in any forest
ultraproduct `IsForestUltraproduct H d U`, letting `G := ultraproductGraph H U` and
`β := nonstdBeta d U`, the nonstandard cardinality of `{x : D_{k₁}(x, y₁) ∧ D_{k₂}(x, y₂)}` is
determined across all five mutually exclusive cases (replacing the literal Remark 4.10
formulas):
1. `G.edist y₁ y₂ = k₁ + k₂`: cardinality `1` (including `k₁ = k₂ = 0`, `y₁ = y₂`);
2. `k₁ ≠ k₂` and `G.edist y₁ y₂ = max k₁ k₂ - min k₁ k₂`: cardinality `(β - 1) ^ min k₁ k₂`;
3. `k₁ = k₂ ≥ 1` and `y₁ = y₂`: cardinality `β * (β - 1) ^ (k₁ - 1)`;
4. `0 < ℓ < min k₁ k₂` and `G.edist y₁ y₂ = k₁ + k₂ - 2 * ℓ`:
   cardinality `(β - 2) * (β - 1) ^ (ℓ - 1)`;
5. `∀ ℓ ≤ min k₁ k₂, G.edist y₁ y₂ ≠ k₁ + k₂ - 2 * ℓ`: cardinality `0`. -/
theorem two_dist_conj_counting_sharp {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) (k₁ k₂ : ℕ)
    (a : Fin 2 → (U : Filter ℕ).Product V) :
    let G := ultraproductGraph H U
    let β := nonstdBeta d U
    let card := nonstdCardDist H U (twoDistConjFormula k₁ k₂) a
    (G.edist (a 0) (a 1) = (k₁ + k₂ : ℕ) → card = 1) ∧
    (k₁ ≠ k₂ → G.edist (a 0) (a 1) = (max k₁ k₂ - min k₁ k₂ : ℕ) →
      card = (β - 1) ^ min k₁ k₂) ∧
    (k₁ = k₂ → 1 ≤ k₁ → a 0 = a 1 → card = β * (β - 1) ^ (k₁ - 1)) ∧
    (∀ ℓ : ℕ, 0 < ℓ → ℓ < min k₁ k₂ → G.edist (a 0) (a 1) = (k₁ + k₂ - 2 * ℓ : ℕ) →
      card = (β - 2) * (β - 1) ^ (ℓ - 1)) ∧
    ((∀ ℓ : ℕ, ℓ ≤ min k₁ k₂ → G.edist (a 0) (a 1) ≠ (k₁ + k₂ - 2 * ℓ : ℕ)) → card = 0) := by
  obtain ⟨_, hreg, _, hd, hg⟩ := isForestUltraproduct_iff.mp hF
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple' U a
  have hev_good : ∀ᶠ k in (U : Filter ℕ),
      2 ≤ d k ∧ (2 * (k₁ + k₂) + 2 : ℕ∞) ≤ (H k).egirth :=
    (hd 2).and (hg (2 * (k₁ + k₂) + 2))
  have hcast_tuple : ∀ k : ℕ, (fun r : Fin 2 ↦ a_rep r k) = ![a_rep 0 k, a_rep 1 k] := fun k ↦ by
    ext r; fin_cases r <;> rfl
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  refine ⟨fun h1 ↦ ?_, fun hne h2 ↦ ?_, fun heq hk1 ha01 ↦ ?_, fun ℓ hℓ0 hℓ_lt h4 ↦ ?_,
    fun h5 ↦ ?_⟩
  · have hev_ed := (edist_ultraproductGraph_cast_eq_coe_iff H U hg (k₁ + k₂) (a_rep 0)
      (a_rep 1)).mp h1
    rw [nonstdCardDist_cast, show (1 : Filter.Germ (U : Filter ℕ) ℤ) =
      toFilterGerm (U : Filter ℕ) (fun _ ↦ 1) from rfl, toFilterGerm_eq_iff]
    refine (hev_good.and hev_ed).mono fun k ⟨⟨_, hkg⟩, hked⟩ ↦ ?_
    dsimp only
    rw [hcast_tuple k, (card_twoDistConj_of_high_girth (H k) (hreg k) hkg _ _).1 hked]
    rfl
  · have hev_ed := (edist_ultraproductGraph_cast_eq_coe_iff H U hg
      (max k₁ k₂ - min k₁ k₂) (a_rep 0) (a_rep 1)).mp h2
    rw [nonstdCardDist_cast, ← toFilterGerm_sub_one_pow (min k₁ k₂) (hd 2), toFilterGerm_eq_iff]
    refine (hev_good.and hev_ed).mono fun k ⟨⟨_, hkg⟩, hked⟩ ↦ ?_
    dsimp only
    rw [hcast_tuple k, (card_twoDistConj_of_high_girth (H k) (hreg k) hkg _ _).2.1 hne hked]
  · have hev_eq : ∀ᶠ k in (U : Filter ℕ), a_rep 0 k = a_rep 1 k := Quotient.exact ha01
    have hprod_eq : nonstdBeta d U * (nonstdBeta d U - 1) ^ (k₁ - 1) =
        toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ ((d k * (d k - 1) ^ (k₁ - 1) : ℕ) : ℤ)) := by
      rw [← toFilterGerm_sub_one_pow (k₁ - 1) (hd 2), nonstdBeta_def, toFilterGerm_def,
        toFilterGerm_def, ← Filter.Germ.coe_mul, ← toFilterGerm_def, toFilterGerm_eq_iff]
      refine (hd 2).mono fun k _ ↦ ?_
      simp only [Pi.mul_apply, Nat.cast_mul, Nat.cast_pow]
    rw [nonstdCardDist_cast, hprod_eq, toFilterGerm_eq_iff]
    refine (hev_good.and hev_eq).mono fun k ⟨⟨_, hkg⟩, hkeq⟩ ↦ ?_
    dsimp only
    rw [hcast_tuple k,
      (card_twoDistConj_of_high_girth (H k) (hreg k) hkg _ _).2.2.1 heq hk1 hkeq]
  · have hev_ed := (edist_ultraproductGraph_cast_eq_coe_iff H U hg
      (k₁ + k₂ - 2 * ℓ) (a_rep 0) (a_rep 1)).mp h4
    have hprod_eq : (nonstdBeta d U - 2) * (nonstdBeta d U - 1) ^ (ℓ - 1) =
        toFilterGerm (U : Filter ℕ)
          (fun k : ℕ ↦ (((d k - 2) * (d k - 1) ^ (ℓ - 1) : ℕ) : ℤ)) := by
      rw [← toFilterGerm_sub_one_pow (ℓ - 1) (hd 2), nonstdBeta_def, toFilterGerm_def,
        toFilterGerm_def, ← Filter.Germ.coe_ofNat (n := 2), ← Filter.Germ.coe_sub,
        ← Filter.Germ.coe_mul, ← toFilterGerm_def, toFilterGerm_eq_iff]
      refine (hd 2).mono fun k hk2 ↦ ?_
      simp only [Pi.mul_apply, Pi.sub_apply, Nat.cast_mul, Int.ofNat_sub hk2]
      rfl
    rw [nonstdCardDist_cast, hprod_eq, toFilterGerm_eq_iff]
    refine (hev_good.and hev_ed).mono fun k ⟨⟨_, hkg⟩, hked⟩ ↦ ?_
    dsimp only
    rw [hcast_tuple k,
      (card_twoDistConj_of_high_girth (H k) (hreg k) hkg _ _).2.2.2.1 ℓ hℓ0 hℓ_lt hked]
  · have hev_all : ∀ᶠ k in (U : Filter ℕ),
        ∀ ℓ ≤ min k₁ k₂, (H k).edist (a_rep 0 k) (a_rep 1 k) ≠ (k₁ + k₂ - 2 * ℓ : ℕ) := by
      have hfin : ∀ ℓ ∈ Finset.range (min k₁ k₂ + 1),
          ∀ᶠ k in (U : Filter ℕ),
            (H k).edist (a_rep 0 k) (a_rep 1 k) ≠ (k₁ + k₂ - 2 * ℓ : ℕ) := fun ℓ hℓ ↦ by
        rw [Ultrafilter.eventually_not,
          ← edist_ultraproductGraph_cast_eq_coe_iff H U hg (k₁ + k₂ - 2 * ℓ) (a_rep 0) (a_rep 1)]
        exact h5 ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
      have hfin' := (Filter.eventually_all_finset (Finset.range (min k₁ k₂ + 1))).mpr hfin
      exact hfin'.mono fun k hk ℓ hℓ ↦ hk ℓ (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ))
    rw [nonstdCardDist_cast, show (0 : Filter.Germ (U : Filter ℕ) ℤ) =
      toFilterGerm (U : Filter ℕ) (fun _ ↦ 0) from rfl, toFilterGerm_eq_iff]
    refine (hev_good.and hev_all).mono fun k ⟨⟨_, hkg⟩, hk5⟩ ↦ ?_
    dsimp only
    rw [hcast_tuple k, (card_twoDistConj_of_high_girth (H k) (hreg k) hkg _ _).2.2.2.2 hk5]
    rfl

/-- **Concrete refutation of the literal Remark 4.10 text (`main.tex` L1141–1150)**:
constructs an explicit forest ultraproduct `IsForestUltraproduct H (fun k ↦ k + 2) U` and vertices
`v₀, v₁, v₂, v₃` with `edist v₀ v₁ = 1`, `edist v₀ v₂ = 2`, `edist v₀ v₃ = 3` refuting:
(a) the variable swap `t₁` (`nonstdAlpha`) for `t₂` (`nonstdBeta`) in literal `p₂^φ` and `p₃^φ`;
(b) the overlap of `ψ_{3,0}` with `ψ₁` (and negative exponent `0 - 1 = -1` at `ℓ = 0`) and the
overlap of `ψ_{3, min k₁ k₂}` with `ψ₂`;
(c) the omitted diagonal case `k₁ = k₂ = 1, y₁ = y₂` where `ψ₂` holds yet the fiber cardinality
is `β`, differing from `β - 1`, `α - 1`, and `β - 2`. -/
theorem counterexample_remark_4_10_literal :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (H : ∀ k, SimpleGraph (V k))
      (_ : ∀ k, DecidableRel (H k).Adj) (U : Ultrafilter ℕ),
      IsForestUltraproduct H (fun k ↦ k + 2) U ∧
      ∃ v₀ v₁ v₂ v₃ : (U : Filter ℕ).Product V,
        let G := ultraproductGraph H U
        let α := nonstdAlpha V U
        let β := nonstdBeta (fun k ↦ k + 2) U
        G.edist v₀ v₁ = 1 ∧ G.edist v₀ v₂ = 2 ∧ G.edist v₀ v₃ = 3 ∧
        ((@Formula.Realize distLang ((U : Filter ℕ).Product V) (distStructure G) (Fin 2)
            (distAtomFormula (max 1 2 - min 1 2) (Term.var 0) (Term.var 1)) ![v₀, v₁]) ∧
          nonstdCardDist H U (twoDistConjFormula 1 2) ![v₀, v₁] ≠ (α - 1) ^ min 1 2) ∧
        ((@Formula.Realize distLang ((U : Filter ℕ).Product V) (distStructure G) (Fin 2)
            (distAtomFormula (3 + 3 - 2 * 2) (Term.var 0) (Term.var 1)) ![v₀, v₂]) ∧
          nonstdCardDist H U (twoDistConjFormula 3 3) ![v₀, v₂] ≠
            (α - 2) * (α - 1) ^ (2 - 1)) ∧
        ((@Formula.Realize distLang ((U : Filter ℕ).Product V) (distStructure G) (Fin 2)
            (distAtomFormula (1 + 2) (Term.var 0) (Term.var 1)) ![v₀, v₃]) ∧
          (@Formula.Realize distLang ((U : Filter ℕ).Product V) (distStructure G) (Fin 2)
            (distAtomFormula (1 + 2 - 2 * 0) (Term.var 0) (Term.var 1)) ![v₀, v₃]) ∧
          ((0 : ℤ) - 1 < 0)) ∧
        ((@Formula.Realize distLang ((U : Filter ℕ).Product V) (distStructure G) (Fin 2)
            (distAtomFormula (max 1 2 - min 1 2) (Term.var 0) (Term.var 1)) ![v₀, v₁]) ∧
          (@Formula.Realize distLang ((U : Filter ℕ).Product V) (distStructure G) (Fin 2)
            (distAtomFormula (1 + 2 - 2 * min 1 2) (Term.var 0) (Term.var 1)) ![v₀, v₁])) ∧
        ((@Formula.Realize distLang ((U : Filter ℕ).Product V) (distStructure G) (Fin 2)
            (distAtomFormula (max 1 1 - min 1 1) (Term.var 0) (Term.var 1)) ![v₀, v₀]) ∧
          nonstdCardDist H U (twoDistConjFormula 1 1) ![v₀, v₀] = β ∧
          nonstdCardDist H U (twoDistConjFormula 1 1) ![v₀, v₀] ≠ (β - 1) ^ min 1 1 ∧
          nonstdCardDist H U (twoDistConjFormula 1 1) ![v₀, v₀] ≠ (α - 1) ^ min 1 1 ∧
          nonstdCardDist H U (twoDistConjFormula 1 1) ![v₀, v₀] ≠
            (β - 2) * (β - 1) ^ (min 1 1 - 1)) := by
  obtain ⟨V, instFin, instNe, H, instDec, _, _, hreg, hg, _, _⟩ :=
    exists_family_regular_high_girth (fun k ↦ k + 2) (fun k ↦ k + 2)
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hF : IsForestUltraproduct H (fun k ↦ k + 2) U :=
    isForestUltraproduct_of_monotone_unbounded H (fun _ _ h ↦ Nat.add_le_add_right h 2)
      (fun _ _ h ↦ Nat.add_le_add_right h 2) (fun N ↦ ⟨N, by omega⟩) (fun N ↦ ⟨N, by omega⟩)
      hyperfilter_le_cofinite hreg
      (fun k ↦ le_trans (by exact_mod_cast (by omega : k + 2 ≤ 3 * (k + 2))) (hg k))
  let G := ultraproductGraph H U
  let M := (U : Filter ℕ).Product V
  let _ : distLang.Structure M := distStructure G
  obtain ⟨hacyc, hinf⟩ := (model_T_infty_iff G).mp hF.model_T_infty
  let v₀ : M := Quotient.mk ((U : Filter ℕ).productSetoid V) (fun k ↦ (instNe k).some)
  obtain ⟨v₁, hv₁⟩ := (hinf v₀).nonempty
  have h01 : G.Adj v₀ v₁ := hv₁
  obtain ⟨v₂, hv₂_mem, hv₂_ne⟩ := ((hinf v₁).sdiff (Set.finite_singleton v₀)).nonempty
  have h12 : G.Adj v₁ v₂ := hv₂_mem
  have hv₂_ne0 : v₂ ≠ v₀ := fun h ↦ hv₂_ne (Set.mem_singleton_iff.mpr h)
  obtain ⟨v₃, hv₃_mem, hv₃_ne⟩ :=
    ((hinf v₂).sdiff ((Set.finite_singleton v₁).insert v₀)).nonempty
  have h23 : G.Adj v₂ v₃ := hv₃_mem
  have hv₃_ne0 : v₃ ≠ v₀ := fun h ↦ hv₃_ne (Or.inl h)
  have hv₃_ne1 : v₃ ≠ v₁ := fun h ↦ hv₃_ne (Or.inr (Set.mem_singleton_iff.mpr h))
  have hed01 : G.edist v₀ v₁ = 1 := G.edist_eq_one_iff_adj.mpr h01
  let p₂ : G.Walk v₀ v₂ := Walk.cons h01 (Walk.cons h12 .nil)
  have hp₂ : p₂.IsPath := by
    rw [Walk.isPath_def]
    simp [p₂, h01.ne, h12.ne, hv₂_ne0.symm]
  have hed02 : G.edist v₀ v₂ = 2 := by
    refine edist_eq_length_of_isPath_of_two_mul_lt_egirth' hp₂ ?_
    rw [hacyc.egirth_eq_top]
    exact ENat.natCast_lt_top _
  let p₃ : G.Walk v₀ v₃ := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 .nil))
  have hp₃ : p₃.IsPath := by
    rw [Walk.isPath_def]
    simp [p₃, h01.ne, h12.ne, h23.ne, hv₂_ne0.symm, hv₃_ne0.symm, hv₃_ne1.symm]
  have hed03 : G.edist v₀ v₃ = 3 := by
    refine edist_eq_length_of_isPath_of_two_mul_lt_egirth' hp₃ ?_
    rw [hacyc.egirth_eq_top]
    exact ENat.natCast_lt_top _
  let α := nonstdAlpha V U
  let β := nonstdBeta (fun k ↦ k + 2) U
  have hc12 : nonstdCardDist H U (twoDistConjFormula 1 2) ![v₀, v₁] = β - 1 := by
    have hsharp := (two_dist_conj_counting_sharp hF 1 2 ![v₀, v₁]).2.1 (by decide)
      (by simpa using hed01)
    simpa using hsharp
  have hc33 : nonstdCardDist H U (twoDistConjFormula 3 3) ![v₀, v₂] = (β - 2) * (β - 1) := by
    have hsharp := (two_dist_conj_counting_sharp hF 3 3 ![v₀, v₂]).2.2.2.1 2 (by decide)
      (by decide) (by simpa using hed02)
    simpa using hsharp
  have hc11 : nonstdCardDist H U (twoDistConjFormula 1 1) ![v₀, v₀] = β := by
    have hsharp := (two_dist_conj_counting_sharp hF 1 1 ![v₀, v₀]).2.2.1 rfl le_rfl rfl
    simpa using hsharp
  have hpoly_ne : ∀ p q : MvPolynomial (Fin 2) ℤ, p ≠ q →
      evalNonstdPoly α β p ≠ evalNonstdPoly α β q := fun p q hpq heq ↦
    hpq (evalNonstdPoly_injective hF heq)
  have hev1 : evalNonstdPoly α β (MvPolynomial.C 1) = 1 := by
    rw [evalNonstdPoly_C V (fun k ↦ k + 2) U 1, Int.cast_one]
  have hev2 : evalNonstdPoly α β (MvPolynomial.C 2) = 2 := by
    rw [evalNonstdPoly_C V (fun k ↦ k + 2) U 2, Int.cast_ofNat]
  have hne_ba : β - 1 ≠ α - 1 := by
    have hp := hpoly_ne (MvPolynomial.X 1 - MvPolynomial.C 1)
        (MvPolynomial.X 0 - MvPolynomial.C 1) fun heq ↦ by
      have h := congrArg (MvPolynomial.eval ![0, 1]) heq
      simp at h
    rwa [evalNonstdPoly_sub, evalNonstdPoly_sub, evalNonstdPoly_X_one,
      evalNonstdPoly_X_zero, hev1] at hp
  have hne_ba3 : (β - 2) * (β - 1) ≠ (α - 2) * (α - 1) := by
    have hp := hpoly_ne
        ((MvPolynomial.X 1 - MvPolynomial.C 2) * (MvPolynomial.X 1 - MvPolynomial.C 1))
        ((MvPolynomial.X 0 - MvPolynomial.C 2) * (MvPolynomial.X 0 - MvPolynomial.C 1))
        fun heq ↦ by
      have h := congrArg (MvPolynomial.eval ![0, 2]) heq
      simp at h
    rwa [evalNonstdPoly_mul, evalNonstdPoly_mul, evalNonstdPoly_sub, evalNonstdPoly_sub,
      evalNonstdPoly_sub, evalNonstdPoly_sub, evalNonstdPoly_X_one, evalNonstdPoly_X_zero,
      hev1, hev2] at hp
  have hne_bb1 : β ≠ β - 1 := by
    have hp := hpoly_ne (MvPolynomial.X 1) (MvPolynomial.X 1 - MvPolynomial.C 1) fun heq ↦ by
      have h := congrArg (MvPolynomial.eval ![0, 0]) heq
      simp at h
    rwa [evalNonstdPoly_sub, evalNonstdPoly_X_one, hev1] at hp
  have hne_ba1 : β ≠ α - 1 := by
    have hp := hpoly_ne (MvPolynomial.X 1) (MvPolynomial.X 0 - MvPolynomial.C 1) fun heq ↦ by
      have h := congrArg (MvPolynomial.eval ![0, 0]) heq
      simp at h
    rwa [evalNonstdPoly_sub, evalNonstdPoly_X_one, evalNonstdPoly_X_zero, hev1] at hp
  have hne_bb2 : β ≠ β - 2 := by
    have hp := hpoly_ne (MvPolynomial.X 1) (MvPolynomial.X 1 - MvPolynomial.C 2) fun heq ↦ by
      have h := congrArg (MvPolynomial.eval ![0, 0]) heq
      simp at h
    rwa [evalNonstdPoly_sub, evalNonstdPoly_X_one, hev2] at hp
  refine ⟨V, instFin, H, instDec, U, hF, v₀, v₁, v₂, v₃, hed01, hed02, hed03, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [realize_distAtomFormula, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simpa using hed01
    · simpa [hc12] using hne_ba
  · refine ⟨?_, ?_⟩
    · simp only [realize_distAtomFormula, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simpa using hed02
    · simpa [hc33] using hne_ba3
  · refine ⟨?_, ?_, by decide⟩
    · simp only [realize_distAtomFormula, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simpa using hed03
    · simp only [realize_distAtomFormula, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simpa using hed03
  · refine ⟨?_, ?_⟩
    · simp only [realize_distAtomFormula, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simpa using hed01
    · simp only [realize_distAtomFormula, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simpa using hed01
  · refine ⟨?_, hc11, ?_, ?_, ?_⟩
    · simp only [realize_distAtomFormula, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one, SimpleGraph.edist_self]
      simp
    · simpa [hc11] using hne_bb1
    · simpa [hc11] using hne_ba1
    · simpa [hc11] using hne_bb2

end Remark410

end Papers.arxiv_2309_00991
