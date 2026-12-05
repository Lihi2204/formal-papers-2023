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

public import PaperLib.ModelTheory.Counting.ExactClass
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.ForestUltraproducts
public import Papers.arxiv_2309_00991.FiniteGraphCounting
public import Papers.arxiv_2309_00991.DefinableCounting

import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_00991.AcyclicGraphs
import Papers.arxiv_2309_00991.DistLangBridge

/-!
# Arbitrary-Arity Polynomial Counting in Forest Ultraproducts (`arXiv:2309.00991v1`, §5–§6)

Uniform $n$-variable finite-graph counting partitions (via Wolf's Projection Lemma fiber splitting)
and arbitrary-arity polynomial counting partitions across arbitrary `IsForestUltraproduct H d U`
models (removing monotonicity assumptions on `d, g`), together with Łoś congruence, nonempty-fiber
leading-coefficient positivity, and $(n + 1)$-variable fiber-sum polynomial decompositions used in
Section 6 of Darío García & Melissa Robles, *"Pseudofiniteness and measurability of the everywhere
infinite forest"*, *Journal of Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172`
(`arXiv:2309.00991v1`), verified under standard Lean axioms.

## Main declarations

* `exists_uniform_counting_partition_nVar_distLang`,
  `exists_uniform_counting_partition_nVar_graph`: uniform $n$-object-variable finite-graph
  counting partitions without global monotonicity hypotheses.
* `nonstdCardDist_eq_evalNonstdPoly`, `nonstdCardGraph_eq_evalNonstdPoly_of_isForestUltraproduct`,
  `existsUnique_poly_nonstdCardDist`, `existsUnique_poly_nonstdCardGraph`: existence and uniqueness
  of counting polynomials for arbitrary `n`-variable formulas in any `IsForestUltraproduct H d U`.
* `exists_partition_polynomials_nVar_distLang`, `exists_partition_polynomials_nVar_graph`:
  uniform $n$-variable parameter-partition counting theorem across all forest ultraproducts.
* `nonstdCardDist_congr_of_realize_iff`, `nonstdCardGraph_congr_of_realize_iff`,
  `nonstdCardGraph_eq_nonstdCardDist_of_realize_iff`: Łoś invariance of nonstandard cardinalities
  across equivalent formulas and across `Language.graph` / `distLang`.
* `leadingCoeffLex_pos_of_nonempty_fiber_dist`, `leadingCoeffLex_pos_of_nonempty_fiber_graph`,
  `evalNonstdPoly_eq_zero_of_empty_fiber_dist`, `evalNonstdPoly_eq_zero_of_empty_fiber_graph`,
  `nonstdCardDist_succ_eq_sum_partition`, `nonstdCardGraph_succ_eq_sum_partition`: positivity and
  variable-splitting polynomial identities for Section 6.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §5 Corollary
  `\label{Tinfty-measurable-n-variables}` (`L1225–1230`) and §6 (`L1247–1288`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Filter

universe uW uV

section UniformNVar

private lemma dedup_counting_partition {L : Language.{0, 0}} {m : ℕ} {ι : Type*} [Finite ι]
    (q₀ : ι → MvPolynomial (Fin 2) ℤ) (ψ₀ : ι → L.Formula (Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ) (ψ : Fin r → L.Formula (Fin m)),
      Function.Injective p ∧
      ∀ (W : Type uW) [L.Structure W],
        (∀ a : Fin m → W, ∃! j : ι, (ψ₀ j).Realize a) →
        (∀ a : Fin m → W, ∃! i : Fin r, (ψ i).Realize a) ∧
        ∀ (a : Fin m → W) (i : Fin r) (v : ℤ) (val : MvPolynomial (Fin 2) ℤ → ℤ),
          (∀ j : ι, (ψ₀ j).Realize a → v = val (q₀ j)) →
          (ψ i).Realize a → v = val (p i) := by
  classical
  let _ := Fintype.ofFinite ι
  let P : Finset (MvPolynomial (Fin 2) ℤ) := Finset.univ.image q₀
  let p : Fin P.card → MvPolynomial (Fin 2) ℤ := fun i ↦ (P.equivFin.symm i).1
  let ψ : Fin P.card → L.Formula (Fin m) :=
    fun i ↦ Formula.iSup fun j : {j : ι // q₀ j = p i} ↦ ψ₀ j.1
  have hinj : Function.Injective p := Subtype.coe_injective.comp P.equivFin.symm.injective
  refine ⟨P.card, p, ψ, hinj, fun W _ hpart ↦ ⟨fun a ↦ ?_, fun a i v val hval hi ↦ ?_⟩⟩
  · obtain ⟨j₀, hj₀, hj₀_u⟩ := hpart a
    let i₀ : Fin P.card := P.equivFin ⟨q₀ j₀, Finset.mem_image_of_mem q₀ (Finset.mem_univ j₀)⟩
    have hpi₀ : p i₀ = q₀ j₀ := congrArg Subtype.val (P.equivFin.symm_apply_apply _)
    refine ⟨i₀, Formula.realize_iSup.mpr ⟨⟨j₀, hpi₀.symm⟩, hj₀⟩, fun i hi ↦ ?_⟩
    obtain ⟨⟨j, hqj⟩, hj⟩ := Formula.realize_iSup.mp hi
    exact hinj (by rw [← hqj, hj₀_u j hj, hpi₀])
  · obtain ⟨⟨j, hqj⟩, hj⟩ := Formula.realize_iSup.mp hi
    exact hqj ▸ hval j hj

private lemma finset_sum_ite_eq_fiberCard {W : Type uW} [Fintype W] {L : Language.{0, 0}}
    [L.Structure W] {n m : ℕ} (θ : L.Formula (Fin n ⊕ Fin m)) (a : Fin m → W)
    [∀ y : Fin n → W, Decidable (θ.Realize (Sum.elim y a))] (c : ℤ) :
    (∑ y : Fin n → W, if θ.Realize (Sum.elim y a) then c else 0) =
      (fiberCard (M := W) θ a : ℤ) * c := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    fiberCard_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2

/-- **Uniform $n$-variable finite-graph counting partition (`distLang`)**: for every `n, m : ℕ`
and `distLang`-formula `φ : distLang.Formula (Fin n ⊕ Fin m)`, there exist finitely many pairwise
distinct polynomials `p : Fin r → MvPolynomial (Fin 2) ℤ`, parameter formulas
`ψ : Fin r → distLang.Formula (Fin m)`, and regularity/girth thresholds `D₀, G₀` such that on
every finite `d`-regular graph with `D₀ ≤ d` and `(G₀ : ℕ∞) ≤ G.egirth`, `{ψ i}` partitions
`Fin m → W` and satisfies `fiberCard φ a = p_i(|W|, d)`. -/
theorem exists_uniform_counting_partition_nVar_distLang :
    ∀ (n m : ℕ) (φ : distLang.Formula (Fin n ⊕ Fin m)),
      ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ) (ψ : Fin r → distLang.Formula (Fin m))
        (D₀ G₀ : ℕ),
        Function.Injective p ∧
        ∀ (W : Type uW) [Fintype W] (G : SimpleGraph W) [G.LocallyFinite] {d : ℕ},
          G.IsRegularOfDegree d → D₀ ≤ d → (G₀ : ℕ∞) ≤ G.egirth →
          (∀ a : Fin m → W, ∃! i : Fin r,
            @Formula.Realize distLang W (distStructure G) (Fin m) (ψ i) a) ∧
          (∀ (a : Fin m → W) (i : Fin r),
            @Formula.Realize distLang W (distStructure G) (Fin m) (ψ i) a →
            (@fiberCard distLang W (distStructure G) n m φ a : ℤ) =
              MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (p i))
  | 0, m, φ => by
    let θ : distLang.Formula (Fin m) := φ.relabel (Sum.elim Fin.elim0 id)
    let q₀ : Fin 2 → MvPolynomial (Fin 2) ℤ := ![1, 0]
    let ψ₀ : Fin 2 → distLang.Formula (Fin m) := ![θ, ∼θ]
    obtain ⟨r, p, ψ, hinj, hdedup⟩ := dedup_counting_partition q₀ ψ₀
    refine ⟨r, p, ψ, 0, 0, hinj, fun W _ G _ d _ _ _ ↦ ?_⟩
    let _ : distLang.Structure W := distStructure G
    have hθ_iff : ∀ a : Fin m → W, θ.Realize a ↔ φ.Realize (Sum.elim Fin.elim0 a) := fun a ↦ by
      rw [Formula.realize_relabel]
      have heq : a ∘ Sum.elim Fin.elim0 id = Sum.elim Fin.elim0 a := by
        ext (x | y)
        · exact Fin.elim0 x
        · rfl
      rw [heq]
    have hpart₀ : ∀ a : Fin m → W, ∃! j : Fin 2, (ψ₀ j).Realize a := fun a ↦ by
      by_cases h : θ.Realize a
      · refine ⟨0, h, fun j hj ↦ ?_⟩
        fin_cases j
        · rfl
        · exact False.elim (hj h)
      · refine ⟨1, h, fun j hj ↦ ?_⟩
        fin_cases j
        · exact False.elim (h hj)
        · rfl
    obtain ⟨hpart, hval⟩ := hdedup W hpart₀
    refine ⟨hpart, fun a i hi ↦ ?_⟩
    refine hval a i _ (MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)]) (fun j hj ↦ ?_) hi
    classical
    rw [fiberCard_zero_ite]
    fin_cases j
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ((hθ_iff a).mp hj) hn]; simp [q₀]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd ((hθ_iff a).mpr hp) hj]; simp [q₀]
  | n + 1, m, φ => by
    classical
    let φ₁ : distLang.Formula (Fin 1 ⊕ Fin (n + m)) := φ.relabel (succSplitVarEquiv n m)
    obtain ⟨r₁, q₁, ψ₁, D₁, G₁, _, hpart₁⟩ :=
      exists_uniform_counting_partition_distLang.{uW} φ₁
    let θ : Fin r₁ → distLang.Formula (Fin n ⊕ Fin m) :=
      fun j ↦ (ψ₁ j).relabel finSumFinEquiv.symm
    choose r₂ q₂ ψ₂ D₂ G₂ _ hpart₂ using fun j : Fin r₁ ↦
      exists_uniform_counting_partition_nVar_distLang n m (θ j)
    let ι := ∀ j : Fin r₁, Fin (r₂ j)
    let q₀ : ι → MvPolynomial (Fin 2) ℤ := fun s ↦ ∑ j : Fin r₁, q₂ j (s j) * q₁ j
    let ψ₀ : ι → distLang.Formula (Fin m) := fun s ↦ Formula.iInf fun j : Fin r₁ ↦ ψ₂ j (s j)
    let D₀ := max D₁ (Finset.univ.sup D₂)
    let G₀ := max G₁ (Finset.univ.sup G₂)
    obtain ⟨r, p, ψ, hinj, hdedup⟩ := dedup_counting_partition q₀ ψ₀
    refine ⟨r, p, ψ, D₀, G₀, hinj, fun W _ G _ d hreg hd hg ↦ ?_⟩
    let _ : distLang.Structure W := distStructure G
    have hD₁ : D₁ ≤ d := (le_max_left _ _).trans hd
    have hG₁ : (G₁ : ℕ∞) ≤ G.egirth := (Nat.cast_le.mpr (le_max_left _ _)).trans hg
    obtain ⟨hp₁_part, hp₁_val⟩ := hpart₁ W G hreg hD₁ hG₁
    have hp₂ (j : Fin r₁) :
        (∀ a : Fin m → W, ∃! k : Fin (r₂ j), (ψ₂ j k).Realize a) ∧
        (∀ (a : Fin m → W) (k : Fin (r₂ j)), (ψ₂ j k).Realize a →
          (fiberCard (M := W) (θ j) a : ℤ) =
            MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (q₂ j k)) :=
      hpart₂ j W G hreg
        ((Finset.le_sup (f := D₂) (Finset.mem_univ j)).trans ((le_max_right _ _).trans hd))
        ((Nat.cast_le.mpr ((Finset.le_sup (f := G₂) (Finset.mem_univ j)).trans
          (le_max_right _ _))).trans hg)
    have hpart₀ : ∀ a : Fin m → W, ∃! s : ι, (ψ₀ s).Realize a := fun a ↦ by
      choose s₀ hs₀ hs₀_u using fun j : Fin r₁ ↦ (hp₂ j).1 a
      refine ⟨s₀, Formula.realize_iInf.mpr hs₀, fun s hs ↦ funext fun j ↦ ?_⟩
      exact hs₀_u j (s j) (Formula.realize_iInf.mp hs j)
    obtain ⟨hpart, hval⟩ := hdedup W hpart₀
    refine ⟨hpart, fun a i hi ↦ ?_⟩
    refine hval a i _ (MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)]) (fun s hs ↦ ?_) hi
    have hsj : ∀ j : Fin r₁, (ψ₂ j (s j)).Realize a := Formula.realize_iInf.mp hs
    have hθ_part (y : Fin n → W) : ∃! j : Fin r₁, (θ j).Realize (Sum.elim y a) := by
      simpa only [θ, Formula.realize_relabel] using hp₁_part (Sum.elim y a ∘ finSumFinEquiv.symm)
    have hsplit (y : Fin n → W) :
        (fiberCard (M := W) φ₁ (Sum.elim y a ∘ finSumFinEquiv.symm) : ℤ) =
          ∑ j : Fin r₁,
            if (θ j).Realize (Sum.elim y a) then
              MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (q₁ j)
            else 0 := by
      obtain ⟨j₀, hj₀, hj₀_u⟩ := hθ_part y
      have hψ₁ : (ψ₁ j₀).Realize (Sum.elim y a ∘ finSumFinEquiv.symm) := by
        simpa only [θ, Formula.realize_relabel] using hj₀
      rw [hp₁_val _ j₀ hψ₁]
      symm
      rw [Finset.sum_eq_single j₀
        (fun j _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd (hj₀_u j h) hne])
        (fun hm ↦ False.elim (hm (Finset.mem_univ j₀)))]
      exact ite_eq_left_iff.mpr fun hn ↦ absurd hj₀ hn
    rw [fiberCard_succ_eq_sum (M := W) φ a]
    push_cast
    calc
      ∑ y : Fin n → W, (fiberCard (M := W) φ₁ (Sum.elim y a ∘ finSumFinEquiv.symm) : ℤ)
        = ∑ y : Fin n → W, ∑ j : Fin r₁,
            if (θ j).Realize (Sum.elim y a) then
              MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (q₁ j)
            else 0 := Finset.sum_congr rfl fun y _ ↦ hsplit y
      _ = ∑ j : Fin r₁, ∑ y : Fin n → W,
            if (θ j).Realize (Sum.elim y a) then
              MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (q₁ j)
            else 0 := Finset.sum_comm
      _ = ∑ j : Fin r₁,
            (fiberCard (M := W) (θ j) a : ℤ) *
              MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (q₁ j) :=
          Finset.sum_congr rfl fun j _ ↦ finset_sum_ite_eq_fiberCard (θ j) a _
      _ = MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (q₀ s) := by
          dsimp only [q₀]; rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, (hp₂ j).2 a (s j) (hsj j)]

/-- **Uniform $n$-variable finite-graph counting partition (`Language.graph`)**: for every
`n, m : ℕ` and `Language.graph`-formula `φ : Language.graph.Formula (Fin n ⊕ Fin m)`, there exist
finitely many pairwise distinct polynomials `p : Fin r → MvPolynomial (Fin 2) ℤ`, parameter
formulas `ψ : Fin r → Language.graph.Formula (Fin m)`, and thresholds `D₀, G₀` partitioning
`Fin m → W` and determining `fiberCard φ a = p_i(|W|, d)` on all sufficiently regular,
sufficiently high-girth finite graphs. -/
theorem exists_uniform_counting_partition_nVar_graph (n m : ℕ)
    (φ : Language.graph.Formula (Fin n ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ)
      (ψ : Fin r → Language.graph.Formula (Fin m)) (D₀ G₀ : ℕ),
      Function.Injective p ∧
      ∀ (W : Type uW) [Fintype W] (G : SimpleGraph W) [G.LocallyFinite] {d : ℕ},
        G.IsRegularOfDegree d → D₀ ≤ d → (G₀ : ℕ∞) ≤ G.egirth →
        (∀ a : Fin m → W, ∃! i : Fin r,
          @Formula.Realize _ W G.structure (Fin m) (ψ i) a) ∧
        (∀ (a : Fin m → W) (i : Fin r),
          @Formula.Realize _ W G.structure (Fin m) (ψ i) a →
          (@fiberCard Language.graph W G.structure n m φ a : ℤ) =
            MvPolynomial.eval ![(Fintype.card W : ℤ), (d : ℤ)] (p i)) := by
  obtain ⟨r, p, ψ_d, D₀, G₀, hinj, h⟩ :=
    exists_uniform_counting_partition_nVar_distLang.{uW} n m (graphToDistLHom.onFormula φ)
  let ψ : Fin r → Language.graph.Formula (Fin m) := fun i ↦ distToGraphFormula (ψ_d i)
  refine ⟨r, p, ψ, D₀, G₀, hinj, fun W _ G _ d hreg hd hg ↦ ?_⟩
  obtain ⟨hpart, hcard⟩ := h W G hreg hd hg
  let _ : Language.graph.Structure W := G.structure
  let _ : distLang.Structure W := distStructure G
  have hcongr (a : Fin m → W) : fiberCard (M := W) φ a =
      @fiberCard distLang W (distStructure G) n m (graphToDistLHom.onFormula φ) a :=
    Nat.card_congr (_root_.Equiv.subtypeEquivRight fun x ↦
      (realize_onFormula_graphToDistLHom G φ (Sum.elim x a)).symm)
  refine ⟨fun a ↦ ?_, fun a i hi ↦ ?_⟩
  · obtain ⟨i₀, hi₀, hi₀_u⟩ := hpart a
    exact ⟨i₀, (realize_distToGraphFormula G (ψ_d i₀) a).mpr hi₀, fun i hi ↦
      hi₀_u i ((realize_distToGraphFormula G (ψ_d i) a).mp hi)⟩
  · rw [hcongr a]; exact hcard a i ((realize_distToGraphFormula G (ψ_d i) a).mp hi)

end UniformNVar

section UltraproductNVar

private lemma exists_cast_rep_tuple_nvar {V : ℕ → Type uV} (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ a_rep : Fin m → ∀ k, V k, a = fun r ↦ (a_rep r : (U : Filter ℕ).Product V) :=
  ⟨fun r ↦ @Quotient.out _ ((U : Filter ℕ).productSetoid V) (a r),
    funext fun r ↦ (@Quotient.out_eq _ ((U : Filter ℕ).productSetoid V) (a r)).symm⟩

private lemma partition_ultraproduct_nVar_distLang {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ} {U : Ultrafilter ℕ}
    (hF : IsForestUltraproduct H d U) {n m r : ℕ}
    (φ : distLang.Formula (Fin n ⊕ Fin m)) (p : Fin r → MvPolynomial (Fin 2) ℤ)
    (ψ : Fin r → distLang.Formula (Fin m)) (D₀ G₀ : ℕ)
    (hinj : Function.Injective p)
    (hpart : ∀ (W : Type uV) [Fintype W] (G : SimpleGraph W) [G.LocallyFinite] {d' : ℕ},
      G.IsRegularOfDegree d' → D₀ ≤ d' → (G₀ : ℕ∞) ≤ G.egirth →
      (∀ a : Fin m → W, ∃! i : Fin r,
        @Formula.Realize distLang W (distStructure G) (Fin m) (ψ i) a) ∧
      (∀ (a : Fin m → W) (i : Fin r),
        @Formula.Realize distLang W (distStructure G) (Fin m) (ψ i) a →
        (@fiberCard distLang W (distStructure G) n m φ a : ℤ) =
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
    obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple_nvar U a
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

private lemma partition_ultraproduct_nVar_graph {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ} {U : Ultrafilter ℕ}
    (hF : IsForestUltraproduct H d U) {n m r : ℕ}
    (φ : Language.graph.Formula (Fin n ⊕ Fin m)) (p : Fin r → MvPolynomial (Fin 2) ℤ)
    (ψ : Fin r → Language.graph.Formula (Fin m)) (D₀ G₀ : ℕ)
    (hinj : Function.Injective p)
    (hpart : ∀ (W : Type uV) [Fintype W] (G : SimpleGraph W) [G.LocallyFinite] {d' : ℕ},
      G.IsRegularOfDegree d' → D₀ ≤ d' → (G₀ : ℕ∞) ≤ G.egirth →
      (∀ a : Fin m → W, ∃! i : Fin r,
        @Formula.Realize Language.graph W G.structure (Fin m) (ψ i) a) ∧
      (∀ (a : Fin m → W) (i : Fin r),
        @Formula.Realize Language.graph W G.structure (Fin m) (ψ i) a →
        (@fiberCard Language.graph W G.structure n m φ a : ℤ) =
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
    obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple_nvar U a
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

/-- **$n$-variable polynomial counting (`distLang`)**: in any forest ultraproduct
`IsForestUltraproduct H d U`, every `n`-variable `distLang`-definable set `φ(x̄, a)` has nonstandard
cardinality `p(α, β)` for some `p ∈ ℤ[t₁, t₂]`. -/
theorem nonstdCardDist_eq_evalNonstdPoly {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m : ℕ}
    (φ : distLang.Formula (Fin n ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
  obtain ⟨r, p, ψ, D₀, G₀, hinj, hpart⟩ :=
    exists_uniform_counting_partition_nVar_distLang.{uV} n m φ
  obtain ⟨hpart_U, hiff⟩ := partition_ultraproduct_nVar_distLang hF φ p ψ D₀ G₀ hinj hpart
  obtain ⟨i, hi, _⟩ := hpart_U a
  exact ⟨p i, (hiff a i).mp hi⟩

/-- **$n$-variable polynomial counting (`Language.graph`)**: in any forest ultraproduct
`IsForestUltraproduct H d U`, every `n`-variable `Language.graph`-definable set `φ(x̄, a)` has
nonstandard cardinality `p(α, β)` for some `p ∈ ℤ[t₁, t₂]`. -/
theorem nonstdCardGraph_eq_evalNonstdPoly_of_isForestUltraproduct {V : ℕ → Type uV}
    [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m : ℕ}
    (φ : Language.graph.Formula (Fin n ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
  obtain ⟨r, p, ψ, D₀, G₀, hinj, hpart⟩ :=
    exists_uniform_counting_partition_nVar_graph.{uV} n m φ
  obtain ⟨hpart_U, hiff⟩ := partition_ultraproduct_nVar_graph hF φ p ψ D₀ G₀ hinj hpart
  obtain ⟨i, hi, _⟩ := hpart_U a
  exact ⟨p i, (hiff a i).mp hi⟩

/-- Unique polynomial `p ∈ ℤ[t₁, t₂]` representing `nonstdCardDist H U φ a` in a forest
ultraproduct. -/
theorem existsUnique_poly_nonstdCardDist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m : ℕ}
    (φ : distLang.Formula (Fin n ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V) :
    ∃! p : MvPolynomial (Fin 2) ℤ,
      nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
  obtain ⟨p, hp⟩ := nonstdCardDist_eq_evalNonstdPoly hF φ a
  exact ⟨p, hp, fun q hq ↦ evalNonstdPoly_injective hF (hq.symm.trans hp)⟩

/-- Unique polynomial `p ∈ ℤ[t₁, t₂]` representing `nonstdCardGraph H U φ a` in a forest
ultraproduct. -/
theorem existsUnique_poly_nonstdCardGraph {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m : ℕ}
    (φ : Language.graph.Formula (Fin n ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V) :
    ∃! p : MvPolynomial (Fin 2) ℤ,
      nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
  obtain ⟨p, hp⟩ := nonstdCardGraph_eq_evalNonstdPoly_of_isForestUltraproduct hF φ a
  exact ⟨p, hp, fun q hq ↦ evalNonstdPoly_injective hF (hq.symm.trans hp)⟩

/-- **$n$-variable uniform counting partition (`distLang`)**: for every `n, m : ℕ` and
`φ : distLang.Formula (Fin n ⊕ Fin m)`, there exist finitely many pairwise distinct polynomials
`p : Fin r → MvPolynomial (Fin 2) ℤ` and formulas `ψ : Fin r → distLang.Formula (Fin m)`
partitioning the parameter space across every forest ultraproduct `IsForestUltraproduct H d U`. -/
theorem exists_partition_polynomials_nVar_distLang {n m : ℕ}
    (φ : distLang.Formula (Fin n ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ) (ψ : Fin r → distLang.Formula (Fin m)),
      Function.Injective p ∧
      ∀ {V : ℕ → Type uV} [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)}
        [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ} {U : Ultrafilter ℕ},
        IsForestUltraproduct H d U →
        (∀ a : Fin m → (U : Filter ℕ).Product V, ∃! i : Fin r,
          @Formula.Realize distLang ((U : Filter ℕ).Product V)
            (distStructure (ultraproductGraph H U)) (Fin m) (ψ i) a) ∧
        (∀ (a : Fin m → (U : Filter ℕ).Product V) (i : Fin r),
          @Formula.Realize distLang ((U : Filter ℕ).Product V)
            (distStructure (ultraproductGraph H U)) (Fin m) (ψ i) a ↔
            nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (p i)) := by
  obtain ⟨r, p, ψ, D₀, G₀, hinj, hpart⟩ :=
    exists_uniform_counting_partition_nVar_distLang.{uV} n m φ
  exact ⟨r, p, ψ, hinj, fun hF ↦ partition_ultraproduct_nVar_distLang hF φ p ψ D₀ G₀ hinj hpart⟩

/-- **$n$-variable uniform counting partition (`Language.graph`)**: across every forest
ultraproduct `IsForestUltraproduct H d U`, finitely many `Language.graph`-formulas `ψ_i(ȳ)`
partition `M^m` and characterize `nonstdCardGraph H U φ a = p_i(α, β)`. -/
theorem exists_partition_polynomials_nVar_graph {n m : ℕ}
    (φ : Language.graph.Formula (Fin n ⊕ Fin m)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin 2) ℤ)
      (ψ : Fin r → Language.graph.Formula (Fin m)),
      Function.Injective p ∧
      ∀ {V : ℕ → Type uV} [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)}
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
  obtain ⟨r, p, ψ, D₀, G₀, hinj, hpart⟩ :=
    exists_uniform_counting_partition_nVar_graph.{uV} n m φ
  exact ⟨r, p, ψ, hinj, fun hF ↦ partition_ultraproduct_nVar_graph hF φ p ψ D₀ G₀ hinj hpart⟩

end UltraproductNVar

section CongruenceAndSplitting

private lemma exists_cast_rep_tuple_two {V : ℕ → Type*} (U : Ultrafilter ℕ) {m₁ m₂ : ℕ}
    (a₁ : Fin m₁ → (U : Filter ℕ).Product V) (a₂ : Fin m₂ → (U : Filter ℕ).Product V) :
    ∃ (r₁ : Fin m₁ → ∀ k, V k) (r₂ : Fin m₂ → ∀ k, V k),
      a₁ = (fun i ↦ (r₁ i : (U : Filter ℕ).Product V)) ∧
      a₂ = (fun i ↦ (r₂ i : (U : Filter ℕ).Product V)) :=
  ⟨fun i ↦ Quotient.out (a₁ i), fun i ↦ Quotient.out (a₂ i),
    funext fun i ↦ (Quotient.out_eq (a₁ i)).symm, funext fun i ↦ (Quotient.out_eq (a₂ i)).symm⟩

private lemma realize_iff_eventually_of_product {L : Language.{0, 0}} {V : ℕ → Type*}
    [∀ k, L.Structure (V k)] [∀ k, Nonempty (V k)] (U : Ultrafilter ℕ) {n m₁ m₂ : ℕ}
    (φ₁ : L.Formula (Fin n ⊕ Fin m₁)) (φ₂ : L.Formula (Fin n ⊕ Fin m₂))
    (r₁ : Fin m₁ → ∀ k, V k) (r₂ : Fin m₂ → ∀ k, V k)
    (hiff : ∀ x : Fin n → (U : Filter ℕ).Product V,
      φ₁.Realize (Sum.elim x (fun i ↦ (r₁ i : (U : Filter ℕ).Product V))) ↔
      φ₂.Realize (Sum.elim x (fun i ↦ (r₂ i : (U : Filter ℕ).Product V)))) :
    ∀ᶠ k in (U : Filter ℕ), ∀ x : Fin n → V k,
      φ₁.Realize (Sum.elim x (fun i ↦ r₁ i k)) ↔
      φ₂.Realize (Sum.elim x (fun i ↦ r₂ i k)) := by
  let f₁ : Fin n ⊕ Fin m₁ → Fin (m₁ + m₂) ⊕ Fin n :=
    Sum.elim Sum.inr (fun i ↦ Sum.inl (finSumFinEquiv (Sum.inl i)))
  let f₂ : Fin n ⊕ Fin m₂ → Fin (m₁ + m₂) ⊕ Fin n :=
    Sum.elim Sum.inr (fun i ↦ Sum.inl (finSumFinEquiv (Sum.inr i)))
  let ξ : L.Formula (Fin (m₁ + m₂)) :=
    Formula.iAlls (Fin n) ((φ₁.relabel f₁).iff (φ₂.relabel f₂))
  let rep : Fin (m₁ + m₂) → ∀ k, V k := Sum.elim r₁ r₂ ∘ finSumFinEquiv.symm
  have hξ_U : ξ.Realize (fun j ↦ (rep j : (U : Filter ℕ).Product V)) := by
    simp only [ξ, Formula.realize_iAlls, Formula.realize_iff, Formula.realize_relabel]
    intro x
    have h₁ : (fun a ↦ Sum.elim (fun j ↦ (rep j : (U : Filter ℕ).Product V)) x a) ∘ f₁ =
        Sum.elim x (fun i ↦ (r₁ i : (U : Filter ℕ).Product V)) := by
      ext (y | i)
      · rfl
      · change (rep (finSumFinEquiv (Sum.inl i)) : (U : Filter ℕ).Product V) =
          (r₁ i : (U : Filter ℕ).Product V)
        simp [rep]
    have h₂ : (fun a ↦ Sum.elim (fun j ↦ (rep j : (U : Filter ℕ).Product V)) x a) ∘ f₂ =
        Sum.elim x (fun i ↦ (r₂ i : (U : Filter ℕ).Product V)) := by
      ext (y | i)
      · rfl
      · change (rep (finSumFinEquiv (Sum.inr i)) : (U : Filter ℕ).Product V) =
          (r₂ i : (U : Filter ℕ).Product V)
        simp [rep]
    rw [h₁, h₂]
    exact hiff x
  have hev := (Ultraproduct.realize_formula_cast (M := V) (u := U) ξ rep).mp hξ_U
  refine hev.mono fun k hk x ↦ ?_
  simp only [ξ, Formula.realize_iAlls, Formula.realize_iff, Formula.realize_relabel] at hk
  have hk' := hk x
  have h₁ : (fun a ↦ Sum.elim (fun j ↦ rep j k) x a) ∘ f₁ = Sum.elim x (fun i ↦ r₁ i k) := by
    ext (y | i)
    · rfl
    · simp [f₁, rep]
  have h₂ : (fun a ↦ Sum.elim (fun j ↦ rep j k) x a) ∘ f₂ = Sum.elim x (fun i ↦ r₂ i k) := by
    ext (y | i)
    · rfl
    · simp [f₂, rep]
  rwa [h₁, h₂] at hk'

/-- **Łoś congruence for `nonstdCardDist`**: two `distLang`-formulas with identical solution sets
in a forest ultraproduct have equal nonstandard cardinalities. -/
theorem nonstdCardDist_congr_of_realize_iff {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m₁ m₂ : ℕ}
    {φ₁ : distLang.Formula (Fin n ⊕ Fin m₁)} {φ₂ : distLang.Formula (Fin n ⊕ Fin m₂)}
    {a₁ : Fin m₁ → (U : Filter ℕ).Product V} {a₂ : Fin m₂ → (U : Filter ℕ).Product V}
    (hiff : ∀ x : Fin n → (U : Filter ℕ).Product V,
      @Formula.Realize distLang ((U : Filter ℕ).Product V)
          (distStructure (ultraproductGraph H U)) (Fin n ⊕ Fin m₁) φ₁ (Sum.elim x a₁) ↔
        @Formula.Realize distLang ((U : Filter ℕ).Product V)
          (distStructure (ultraproductGraph H U)) (Fin n ⊕ Fin m₂) φ₂ (Sum.elim x a₂)) :
    nonstdCardDist H U φ₁ a₁ = nonstdCardDist H U φ₂ a₂ := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  obtain ⟨r₁, r₂, rfl, rfl⟩ := exists_cast_rep_tuple_two U a₁ a₂
  rw [hF.model_T_infty_dist.1] at hiff
  have hev := realize_iff_eventually_of_product U φ₁ φ₂ r₁ r₂ hiff
  rw [nonstdCardDist_cast, nonstdCardDist_cast, toFilterGerm_eq_iff]
  exact hev.mono fun k hk ↦ congrArg Nat.cast <| by
    rw [fiberCard_def, fiberCard_def]
    exact Nat.card_congr (_root_.Equiv.subtypeEquivRight hk)

/-- **Łoś congruence for `nonstdCardGraph`**: two `Language.graph`-formulas with identical
solution sets in a forest ultraproduct have equal nonstandard cardinalities. -/
theorem nonstdCardGraph_congr_of_realize_iff {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m₁ m₂ : ℕ}
    {φ₁ : Language.graph.Formula (Fin n ⊕ Fin m₁)}
    {φ₂ : Language.graph.Formula (Fin n ⊕ Fin m₂)}
    {a₁ : Fin m₁ → (U : Filter ℕ).Product V} {a₂ : Fin m₂ → (U : Filter ℕ).Product V}
    (hiff : ∀ x : Fin n → (U : Filter ℕ).Product V,
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
          (ultraproductGraph H U).structure (Fin n ⊕ Fin m₁) φ₁ (Sum.elim x a₁) ↔
        @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
          (ultraproductGraph H U).structure (Fin n ⊕ Fin m₂) φ₂ (Sum.elim x a₂)) :
    nonstdCardGraph H U φ₁ a₁ = nonstdCardGraph H U φ₂ a₂ := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  obtain ⟨r₁, r₂, rfl, rfl⟩ := exists_cast_rep_tuple_two U a₁ a₂
  rw [structure_ultraproductGraph H U] at hiff
  have hev := realize_iff_eventually_of_product U φ₁ φ₂ r₁ r₂ hiff
  rw [nonstdCardGraph_cast, nonstdCardGraph_cast, toFilterGerm_eq_iff]
  exact hev.mono fun k hk ↦ congrArg Nat.cast <| by
    rw [fiberCard_def, fiberCard_def]
    exact Nat.card_congr (_root_.Equiv.subtypeEquivRight hk)

/-- Equality between `nonstdCardGraph` and `nonstdCardDist` whenever two formulas cut out the same
set in the ultraproduct. -/
theorem nonstdCardGraph_eq_nonstdCardDist_of_realize_iff {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m₁ m₂ : ℕ}
    {φ : Language.graph.Formula (Fin n ⊕ Fin m₁)} {ψ : distLang.Formula (Fin n ⊕ Fin m₂)}
    {a₁ : Fin m₁ → (U : Filter ℕ).Product V} {a₂ : Fin m₂ → (U : Filter ℕ).Product V}
    (hiff : ∀ x : Fin n → (U : Filter ℕ).Product V,
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
          (ultraproductGraph H U).structure (Fin n ⊕ Fin m₁) φ (Sum.elim x a₁) ↔
        @Formula.Realize distLang ((U : Filter ℕ).Product V)
          (distStructure (ultraproductGraph H U)) (Fin n ⊕ Fin m₂) ψ (Sum.elim x a₂)) :
    nonstdCardGraph H U φ a₁ = nonstdCardDist H U ψ a₂ := by
  have htr : nonstdCardGraph H U φ a₁ = nonstdCardGraph H U (distToGraphFormula ψ) a₂ :=
    nonstdCardGraph_congr_of_realize_iff hF fun x ↦
      (hiff x).trans (realize_distToGraphFormula (ultraproductGraph H U) ψ _).symm
  rw [htr]
  obtain ⟨r₂, rfl⟩ := exists_cast_rep_tuple_nvar U a₂
  rw [nonstdCardGraph_cast, nonstdCardDist_cast, toFilterGerm_eq_iff]
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  refine Eventually.of_forall fun k ↦ congrArg Nat.cast ?_
  rw [fiberCard_def, fiberCard_def]
  exact Nat.card_congr (_root_.Equiv.subtypeEquivRight fun x ↦
    realize_distToGraphFormula (H k) ψ (Sum.elim x (fun i ↦ r₂ i k)))

private lemma nonempty_fiber_lift_eventually {L : Language.{0, 0}} {V : ℕ → Type*}
    [∀ k, Finite (V k)] [∀ k, L.Structure (V k)] [∀ k, Nonempty (V k)] (U : Ultrafilter ℕ)
    {n m : ℕ} (φ : L.Formula (Fin n ⊕ Fin m)) (a_rep : Fin m → ∀ k, V k)
    (hne : ∃ x : Fin n → (U : Filter ℕ).Product V,
      φ.Realize (Sum.elim x (fun i ↦ (a_rep i : (U : Filter ℕ).Product V)))) :
    ∀ᶠ k in (U : Filter ℕ),
      1 ≤ @fiberCard L (V k) _ n m φ (fun i ↦ a_rep i k) := by
  let ξ : L.Formula (Fin m) := Formula.iExs (Fin n) (φ.relabel (Sum.elim Sum.inr Sum.inl))
  have hξ_U : ξ.Realize (fun i ↦ (a_rep i : (U : Filter ℕ).Product V)) := by
    obtain ⟨x, hx⟩ := hne
    rw [Formula.realize_iExs]
    refine ⟨x, Formula.realize_relabel.mpr ?_⟩
    exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)) |>.mpr hx
  have hev := (Ultraproduct.realize_formula_cast (M := V) (u := U) ξ a_rep).mp hξ_U
  refine hev.mono fun k hk ↦ ?_
  obtain ⟨x, hx⟩ := Formula.realize_iExs.mp hk
  have hx' : φ.Realize (Sum.elim x (fun i ↦ a_rep i k)) :=
    Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)) |>.mp (Formula.realize_relabel.mp hx)
  let _ := Fintype.ofFinite (V k)
  classical
  rw [fiberCard_def, Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨⟨x, hx'⟩⟩

private lemma empty_fiber_lift_eventually {L : Language.{0, 0}} {V : ℕ → Type*}
    [∀ k, L.Structure (V k)] [∀ k, Nonempty (V k)] (U : Ultrafilter ℕ)
    {n m : ℕ} (φ : L.Formula (Fin n ⊕ Fin m)) (a_rep : Fin m → ∀ k, V k)
    (hem : ¬ ∃ x : Fin n → (U : Filter ℕ).Product V,
      φ.Realize (Sum.elim x (fun i ↦ (a_rep i : (U : Filter ℕ).Product V)))) :
    ∀ᶠ k in (U : Filter ℕ),
      @fiberCard L (V k) _ n m φ (fun i ↦ a_rep i k) = 0 := by
  let ξ : L.Formula (Fin m) := ∼(Formula.iExs (Fin n) (φ.relabel (Sum.elim Sum.inr Sum.inl)))
  have hξ_U : ξ.Realize (fun i ↦ (a_rep i : (U : Filter ℕ).Product V)) := by
    rw [Formula.realize_not, Formula.realize_iExs]
    rintro ⟨x, hx⟩
    exact hem ⟨x, Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)) |>.mp
      (Formula.realize_relabel.mp hx)⟩
  have hev := (Ultraproduct.realize_formula_cast (M := V) (u := U) ξ a_rep).mp hξ_U
  refine hev.mono fun k hk ↦ ?_
  rw [Formula.realize_not, Formula.realize_iExs] at hk
  have _ : IsEmpty {x : Fin n → V k | φ.Realize (Sum.elim x (fun i ↦ a_rep i k))} :=
    ⟨fun ⟨x, hx⟩ ↦ hk ⟨x, Formula.realize_relabel.mpr
      (Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl)) |>.mpr hx)⟩⟩
  rw [fiberCard_def, Nat.card_of_isEmpty]

/-- If a `distLang`-definable fiber is nonempty in a forest ultraproduct, its counting polynomial
is nonzero and has strictly positive lexicographic leading coefficient. -/
theorem leadingCoeffLex_pos_of_nonempty_fiber_dist {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m : ℕ}
    (φ : distLang.Formula (Fin n ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin n → (U : Filter ℕ).Product V,
      @Formula.Realize distLang ((U : Filter ℕ).Product V)
        (distStructure (ultraproductGraph H U)) (Fin n ⊕ Fin m) φ (Sum.elim x a)) :
    p ≠ 0 ∧ 0 < leadingCoeffLex p := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple_nvar U a
  rw [hF.model_T_infty_dist.1] at hne
  have hev_ge := nonempty_fiber_lift_eventually U φ a_rep hne
  rw [nonstdCardDist_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff] at hp
  have hev_pos : ∀ᶠ k in (U : Filter ℕ),
      1 ≤ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] p :=
    (hev_ge.and hp).mono fun k ⟨h1, heq⟩ ↦ by
      dsimp only at heq; rw [← heq]; exact Int.ofNat_le.mpr h1
  have hp_ne : p ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hev_pos.exists
    simp at hk
  exact ⟨hp_ne, leadingCoeffLex_pos_of_eventually_nonneg hF hp_ne
    (hev_pos.mono fun _ hk ↦ le_trans (by decide) hk)⟩

/-- If a `Language.graph`-definable fiber is nonempty in a forest ultraproduct, its counting
polynomial is nonzero and has strictly positive lexicographic leading coefficient. -/
theorem leadingCoeffLex_pos_of_nonempty_fiber_graph {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m : ℕ}
    (φ : Language.graph.Formula (Fin n ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin n → (U : Filter ℕ).Product V,
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure (Fin n ⊕ Fin m) φ (Sum.elim x a)) :
    p ≠ 0 ∧ 0 < leadingCoeffLex p := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple_nvar U a
  rw [structure_ultraproductGraph H U] at hne
  have hev_ge := nonempty_fiber_lift_eventually U φ a_rep hne
  rw [nonstdCardGraph_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff] at hp
  have hev_pos : ∀ᶠ k in (U : Filter ℕ),
      1 ≤ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] p :=
    (hev_ge.and hp).mono fun k ⟨h1, heq⟩ ↦ by
      dsimp only at heq; rw [← heq]; exact Int.ofNat_le.mpr h1
  have hp_ne : p ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hev_pos.exists
    simp at hk
  exact ⟨hp_ne, leadingCoeffLex_pos_of_eventually_nonneg hF hp_ne
    (hev_pos.mono fun _ hk ↦ le_trans (by decide) hk)⟩

/-- If a `distLang`-definable fiber is empty in a forest ultraproduct, its counting polynomial is
`0`. -/
theorem evalNonstdPoly_eq_zero_of_empty_fiber_dist {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m : ℕ}
    (φ : distLang.Formula (Fin n ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hem : ¬ ∃ x : Fin n → (U : Filter ℕ).Product V,
      @Formula.Realize distLang ((U : Filter ℕ).Product V)
        (distStructure (ultraproductGraph H U)) (Fin n ⊕ Fin m) φ (Sum.elim x a)) :
    p = 0 := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple_nvar U a
  rw [hF.model_T_infty_dist.1] at hem
  have hev_0 := empty_fiber_lift_eventually U φ a_rep hem
  have hcard0 : nonstdCardDist H U φ (fun i ↦ (a_rep i : (U : Filter ℕ).Product V)) = 0 := by
    rw [nonstdCardDist_cast, show (0 : Filter.Germ (U : Filter ℕ) ℤ) =
      toFilterGerm (U : Filter ℕ) (fun _ ↦ 0) from rfl, toFilterGerm_eq_iff]
    exact hev_0.mono fun k hk ↦ by dsimp only; rw [hk]; rfl
  exact (evalNonstdPoly_eq_zero_iff hF p).mp (hp.symm.trans hcard0)

/-- If a `Language.graph`-definable fiber is empty in a forest ultraproduct, its counting
polynomial is `0`. -/
theorem evalNonstdPoly_eq_zero_of_empty_fiber_graph {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m : ℕ}
    (φ : Language.graph.Formula (Fin n ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hem : ¬ ∃ x : Fin n → (U : Filter ℕ).Product V,
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure (Fin n ⊕ Fin m) φ (Sum.elim x a)) :
    p = 0 := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple_nvar U a
  rw [structure_ultraproductGraph H U] at hem
  have hev_0 := empty_fiber_lift_eventually U φ a_rep hem
  have hcard0 : nonstdCardGraph H U φ (fun i ↦ (a_rep i : (U : Filter ℕ).Product V)) = 0 := by
    rw [nonstdCardGraph_cast, show (0 : Filter.Germ (U : Filter ℕ) ℤ) =
      toFilterGerm (U : Filter ℕ) (fun _ ↦ 0) from rfl, toFilterGerm_eq_iff]
    exact hev_0.mono fun k hk ↦ by dsimp only; rw [hk]; rfl
  exact (evalNonstdPoly_eq_zero_iff hF p).mp (hp.symm.trans hcard0)

/-- **$(n + 1)$-variable fiber-sum polynomial splitting (`distLang`)**: given any partition of
`Fin n → M` induced by applying `exists_partition_polynomials_oneVar_distLang` to
`φ.relabel (succSplitVarEquiv n m)`, the counting polynomial of `φ` equals `∑ i, q_i * p_{Y_i}`
where `p_{Y_i}` counts the `i`-th base piece `Y_i ⊆ M^n` and `q_i` counts its `1`-dimensional
fiber in `z`. -/
theorem nonstdCardDist_succ_eq_sum_partition {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m r : ℕ}
    (φ : distLang.Formula (Fin (n + 1) ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    (q : Fin r → MvPolynomial (Fin 2) ℤ) (χ : Fin r → distLang.Formula (Fin (n + m)))
    (hpart_M : ∀ b : Fin (n + m) → (U : Filter ℕ).Product V, ∃! i : Fin r,
      @Formula.Realize distLang ((U : Filter ℕ).Product V)
        (distStructure (ultraproductGraph H U)) (Fin (n + m)) (χ i) b)
    (hiff_M : ∀ (b : Fin (n + m) → (U : Filter ℕ).Product V) (i : Fin r),
      @Formula.Realize distLang ((U : Filter ℕ).Product V)
        (distStructure (ultraproductGraph H U)) (Fin (n + m)) (χ i) b ↔
        nonstdCardDist H U (φ.relabel (succSplitVarEquiv n m)) b =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (q i))
    {pX : MvPolynomial (Fin 2) ℤ}
    (hpX : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) pX)
    (pY : Fin r → MvPolynomial (Fin 2) ℤ)
    (hpY : ∀ i : Fin r, nonstdCardDist H U ((χ i).relabel finSumFinEquiv.symm) a =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (pY i))
    (pZ : Fin r → MvPolynomial (Fin 2) ℤ)
    (hpZ : ∀ i : Fin r, nonstdCardDist H U
      (φ ⊓ ((χ i).relabel finSumFinEquiv.symm).relabel (Sum.map Fin.castSucc id)) a =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (pZ i)) :
    (∀ i : Fin r, pZ i = q i * pY i) ∧ pX = ∑ i : Fin r, pZ i := by
  classical
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple_nvar U a
  let φ₁ : distLang.Formula (Fin 1 ⊕ Fin (n + m)) := φ.relabel (succSplitVarEquiv n m)
  let θ : Fin r → distLang.Formula (Fin n ⊕ Fin m) := fun i ↦ (χ i).relabel finSumFinEquiv.symm
  let ζ : Fin r → distLang.Formula (Fin (n + 1) ⊕ Fin m) :=
    fun i ↦ φ ⊓ (θ i).relabel (Sum.map Fin.castSucc id)
  let M := (U : Filter ℕ).Product V
  have hpart_U : ∀ᶠ k in (U : Filter ℕ), ∀ b : Fin (n + m) → V k, ∃! i : Fin r,
      (χ i).Realize b := by
    rw [← ultraproduct_realize_partitionSentence_iff U χ]
    rw [hF.model_T_infty_dist.1] at hpart_M
    exact hpart_M
  have hev_fib : ∀ i : Fin r, ∀ᶠ k in (U : Filter ℕ),
      ∀ b : Fin (n + m) → V k, (χ i).Realize b →
        (@fiberCard distLang (V k) _ 1 (n + m) φ₁ b : ℤ) =
          MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (q i) := by
    intro i
    obtain ⟨r₀, q₀, ψ₀, D₀, G₀, hinj₀, hpart₀⟩ :=
      exists_uniform_counting_partition_nVar_distLang.{uV} 1 (n + m) φ₁
    obtain ⟨hne, hreg, _, hd, hg⟩ := isForestUltraproduct_iff.mp hF
    have hev_good : ∀ᶠ k in (U : Filter ℕ), D₀ ≤ d k ∧ (G₀ : ℕ∞) ≤ (H k).egirth :=
      (hd D₀).and (hg G₀)
    have hcongr (j : Fin r₀) :
        (∀ᶠ k in (U : Filter ℕ), ∀ b : Fin (n + m) → V k, ¬ ((χ i).Realize b ∧ (ψ₀ j).Realize b)) ∨
        q i = q₀ j := by
      by_cases hex : ∃ b : Fin (n + m) → M,
          @Formula.Realize distLang M (distStructure (ultraproductGraph H U))
            (Fin (n + m)) (χ i ⊓ ψ₀ j) b
      · right
        obtain ⟨b, hb⟩ := hex
        have hb' : @Formula.Realize distLang M (distStructure (ultraproductGraph H U))
            (Fin (n + m)) (χ i) b ∧
          @Formula.Realize distLang M (distStructure (ultraproductGraph H U))
            (Fin (n + m)) (ψ₀ j) b := by
          let _ : distLang.Structure M := distStructure (ultraproductGraph H U)
          exact Formula.realize_inf.mp hb
        have hqb := (hiff_M b i).mp hb'.1
        obtain ⟨b_rep, rfl⟩ := exists_cast_rep_tuple_nvar U b
        have hb₂ : @Formula.Realize distLang M
            (@Ultraproduct.structure ℕ V U distLang (fun k ↦ distStructure (H k)))
            (Fin (n + m)) (ψ₀ j) (fun t ↦ (b_rep t : M)) :=
          hF.model_T_infty_dist.1 ▸ hb'.2
        have hψ₀_ev := (Ultraproduct.realize_formula_cast (M := V) (u := U) (ψ₀ j) b_rep).mp hb₂
        have hcard_j : nonstdCardDist H U φ₁ (fun t ↦ (b_rep t : M)) =
            evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (q₀ j) := by
          rw [nonstdCardDist_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff]
          exact (hev_good.and hψ₀_ev).mono fun k ⟨hk, hψk⟩ ↦
            (hpart₀ (V k) (H k) (hreg k) hk.1 hk.2).2 (fun t ↦ b_rep t k) j hψk
        exact evalNonstdPoly_injective hF (hqb.symm.trans hcard_j)
      · left
        let snt : distLang.Sentence := Formula.iAlls (Fin (n + m))
          (Formula.relabel Sum.inr (∼(χ i ⊓ ψ₀ j)))
        have hsnt_U : @Sentence.Realize distLang M
            (@Ultraproduct.structure ℕ V U distLang (fun k ↦ distStructure (H k))) snt := by
          simp only [snt, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
            Formula.realize_not]
          intro b hb
          apply hex; refine ⟨b, ?_⟩
          rw [hF.model_T_infty_dist.1]
          exact Eq.to_iff (congrArg (χ i ⊓ ψ₀ j).Realize (by ext t; rfl)) |>.mp hb
        have hev_snt := (Ultraproduct.sentence_realize (M := V) (u := U) snt).mp hsnt_U
        exact hev_snt.mono fun k hk b ⟨hb₁, hb₂⟩ ↦ by
          simp only [snt, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
            Formula.realize_not, Formula.realize_inf] at hk
          exact hk b ⟨Eq.to_iff (congrArg (χ i).Realize (by ext t; rfl)) |>.mp hb₁,
            Eq.to_iff (congrArg (ψ₀ j).Realize (by ext t; rfl)) |>.mp hb₂⟩
    have hev_all_j : ∀ᶠ k in (U : Filter ℕ), ∀ j : Fin r₀,
        (∀ b : Fin (n + m) → V k, ¬ ((χ i).Realize b ∧ (ψ₀ j).Realize b)) ∨ q i = q₀ j := by
      rw [Filter.eventually_all]
      intro j
      rcases hcongr j with h | h
      · exact h.mono fun k hk ↦ Or.inl hk
      · exact Eventually.of_forall fun k ↦ Or.inr h
    refine (hev_good.and hev_all_j).mono fun k ⟨⟨hd_k, hg_k⟩, hk_all⟩ b hχ ↦ ?_
    obtain ⟨j₀, hj₀, _⟩ := (hpart₀ (V k) (H k) (hreg k) hd_k hg_k).1 b
    rcases hk_all j₀ with hno | heqq
    · exact False.elim (hno b ⟨hχ, hj₀⟩)
    · rw [heqq]
      exact (hpart₀ (V k) (H k) (hreg k) hd_k hg_k).2 b j₀ hj₀
  have hpZ_eq : ∀ i : Fin r, pZ i = q i * pY i := fun i ↦ by
    refine evalNonstdPoly_injective hF ?_
    rw [← hpZ i, evalNonstdPoly_mul, ← hpY i]
    rw [nonstdCardDist_cast, nonstdCardDist_cast, evalNonstdPoly_eq_germ]
    dsimp only
    simp only [toFilterGerm_def]
    rw [← Filter.Germ.coe_mul, ← toFilterGerm_def, ← toFilterGerm_def, toFilterGerm_eq_iff]
    refine ((hev_fib i).and hpart_U).mono fun k ⟨hk_fib, hk_part⟩ ↦ ?_
    dsimp only
    have hζ_split (y : Fin n → V k) :
        (@fiberCard distLang (V k) _ 1 (n + m)
            ((ζ i).relabel (succSplitVarEquiv n m))
            (Sum.elim y (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm) : ℤ) =
          if (θ i).Realize (Sum.elim y (fun s ↦ a_rep s k)) then
            MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (q i)
          else 0 := by
      have hre : ∀ z : Fin 1 → V k,
          ((ζ i).relabel (succSplitVarEquiv n m)).Realize
            (Sum.elim z (Sum.elim y (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm)) ↔
          φ₁.Realize (Sum.elim z (Sum.elim y (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm)) ∧
            (θ i).Realize (Sum.elim y (fun s ↦ a_rep s k)) := fun z ↦ by
        simp only [ζ, φ₁, Formula.realize_relabel, Formula.realize_inf,
          sumElim_comp_succSplitVarEquiv]
        refine and_congr Iff.rfl ?_
        have hcomp : Sum.elim (Fin.snoc y (z 0)) (fun s ↦ a_rep s k) ∘
            Sum.map Fin.castSucc id = Sum.elim y (fun s ↦ a_rep s k) := by
          ext (t | s)
          · simp
          · rfl
        rw [hcomp]
      by_cases hθy : (θ i).Realize (Sum.elim y (fun s ↦ a_rep s k))
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hθy hn]
        have hfc : fiberCard (M := V k) ((ζ i).relabel (succSplitVarEquiv n m))
              (Sum.elim y (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm) =
            fiberCard (M := V k) φ₁
              (Sum.elim y (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm) :=
          fiberCard_congr fun z ↦ by simp [hre z, hθy]
        rw [hfc]
        exact hk_fib _ (by simpa only [θ, Formula.realize_relabel] using hθy)
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hθy]
        have hfc : fiberCard (M := V k) ((ζ i).relabel (succSplitVarEquiv n m))
              (Sum.elim y (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm) = 0 := by
          rw [show fiberCard (M := V k) ((ζ i).relabel (succSplitVarEquiv n m))
                (Sum.elim y (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm) =
              fiberCard (M := V k) (⊥ : distLang.Formula (Fin 1 ⊕ Fin (n + m)))
                (Sum.elim y (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm) from
            fiberCard_congr fun z ↦ by simp [hre z, hθy], fiberCard_bot]
        rw [hfc, Nat.cast_zero]
    rw [fiberCard_succ_eq_sum (M := V k) (ζ i) (fun s ↦ a_rep s k)]
    push_cast
    calc
      ∑ y : Fin n → V k, (fiberCard (M := V k) ((ζ i).relabel (succSplitVarEquiv n m))
          (Sum.elim y (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm) : ℤ)
        = ∑ y : Fin n → V k, if (θ i).Realize (Sum.elim y (fun s ↦ a_rep s k)) then
            MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (q i) else 0 :=
          Finset.sum_congr rfl fun y _ ↦ hζ_split y
      _ = (fiberCard (M := V k) (θ i) (fun s ↦ a_rep s k) : ℤ) *
            MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (q i) :=
          finset_sum_ite_eq_fiberCard (θ i) (fun s ↦ a_rep s k) _
      _ = MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] (q i) *
            (fiberCard (M := V k) (θ i) (fun s ↦ a_rep s k) : ℤ) := mul_comm _ _
  have hpX_eq : pX = ∑ i : Fin r, pZ i := by
    refine evalNonstdPoly_injective hF ?_
    rw [← hpX]
    have hsum_ev : evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (∑ i : Fin r, pZ i) =
        ∑ i : Fin r, evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (pZ i) := by
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, evalNonstdPoly_add, ih, Finset.sum_insert hj]
    rw [hsum_ev]
    simp_rw [← hpZ, nonstdCardDist_cast]
    simp_rw [toFilterGerm_def]
    have hsum_germ : (∑ i : Fin r, (fun k : ℕ ↦
        (fiberCard (M := V k) (ζ i) (fun s ↦ a_rep s k) : ℤ) : Filter.Germ (U : Filter ℕ) ℤ)) =
        ((fun k : ℕ ↦ ∑ i : Fin r,
          (fiberCard (M := V k) (ζ i) (fun s ↦ a_rep s k) : ℤ)) :
            Filter.Germ (U : Filter ℕ) ℤ) := by
      clear hpZ_eq hev_fib hpX hpZ hpY hpart_M hiff_M
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp; rfl
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, ih, ← Filter.Germ.coe_add]
        congr 1; funext k; simp only [Pi.add_apply, Finset.sum_insert hj]
    rw [hsum_germ, ← toFilterGerm_def, ← toFilterGerm_def, toFilterGerm_eq_iff]
    refine hpart_U.mono fun k hk_part ↦ ?_
    dsimp only
    have hpart_x : ∀ x : Fin (n + 1) → V k, ∃! i : Fin r,
        ((θ i).relabel (Sum.map Fin.castSucc id)).Realize
          (Sum.elim x (fun s ↦ a_rep s k)) := fun x ↦ by
      obtain ⟨i₀, hi₀, hi₀_u⟩ := hk_part (Sum.elim (x ∘ Fin.castSucc) (fun s ↦ a_rep s k) ∘
        finSumFinEquiv.symm)
      have hcomp : ((Sum.elim x (fun s ↦ a_rep s k) ∘ Sum.map Fin.castSucc id) ∘
          finSumFinEquiv.symm) =
          Sum.elim (x ∘ Fin.castSucc) (fun s ↦ a_rep s k) ∘ finSumFinEquiv.symm := by
        ext t
        simp only [Function.comp_apply]
        rcases h : finSumFinEquiv.symm t with y | s <;> rfl
      refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
      · simp only [θ, Formula.realize_relabel]
        rwa [hcomp]
      · simp only [θ, Formula.realize_relabel] at hi
        rw [hcomp] at hi
        exact hi₀_u i hi
    rw [fiberCard_sum_partition (M := V k) φ
      (fun i ↦ (θ i).relabel (Sum.map Fin.castSucc id)) (fun s ↦ a_rep s k) hpart_x,
      Nat.cast_sum]
  exact ⟨hpZ_eq, hpX_eq⟩

/-- **$(n + 1)$-variable fiber-sum polynomial splitting (`Language.graph`)**: `Language.graph`
counterpart of `nonstdCardDist_succ_eq_sum_partition`. -/
theorem nonstdCardGraph_succ_eq_sum_partition {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {n m r : ℕ}
    (φ : Language.graph.Formula (Fin (n + 1) ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    (q : Fin r → MvPolynomial (Fin 2) ℤ) (χ : Fin r → Language.graph.Formula (Fin (n + m)))
    (hpart_M : ∀ b : Fin (n + m) → (U : Filter ℕ).Product V, ∃! i : Fin r,
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure (Fin (n + m)) (χ i) b)
    (hiff_M : ∀ (b : Fin (n + m) → (U : Filter ℕ).Product V) (i : Fin r),
      @Formula.Realize Language.graph ((U : Filter ℕ).Product V)
        (ultraproductGraph H U).structure (Fin (n + m)) (χ i) b ↔
        nonstdCardGraph H U (φ.relabel (succSplitVarEquiv n m)) b =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (q i))
    {pX : MvPolynomial (Fin 2) ℤ}
    (hpX : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) pX)
    (pY : Fin r → MvPolynomial (Fin 2) ℤ)
    (hpY : ∀ i : Fin r, nonstdCardGraph H U ((χ i).relabel finSumFinEquiv.symm) a =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (pY i))
    (pZ : Fin r → MvPolynomial (Fin 2) ℤ)
    (hpZ : ∀ i : Fin r, nonstdCardGraph H U
      (φ ⊓ ((χ i).relabel finSumFinEquiv.symm).relabel (Sum.map Fin.castSucc id)) a =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (pZ i)) :
    (∀ i : Fin r, pZ i = q i * pY i) ∧ pX = ∑ i : Fin r, pZ i := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let M := (U : Filter ℕ).Product V
  let φd : distLang.Formula (Fin (n + 1) ⊕ Fin m) := graphToDistLHom.onFormula φ
  let χd : Fin r → distLang.Formula (Fin (n + m)) := fun i ↦ graphToDistLHom.onFormula (χ i)
  have hrel_φ : ∀ w : Fin (n + 1) ⊕ Fin m → M,
      @Formula.Realize distLang M (distStructure (ultraproductGraph H U)) _ φd w ↔
      @Formula.Realize Language.graph M (ultraproductGraph H U).structure _ φ w := fun w ↦
    realize_onFormula_graphToDistLHom (ultraproductGraph H U) φ w
  have hrel_χ (i : Fin r) : ∀ w : Fin (n + m) → M,
      @Formula.Realize distLang M (distStructure (ultraproductGraph H U)) _ (χd i) w ↔
      @Formula.Realize Language.graph M (ultraproductGraph H U).structure _ (χ i) w := fun w ↦
    realize_onFormula_graphToDistLHom (ultraproductGraph H U) (χ i) w
  have heq_φ : nonstdCardGraph H U φ a = nonstdCardDist H U φd a :=
    nonstdCardGraph_eq_nonstdCardDist_of_realize_iff hF fun x ↦ (hrel_φ _).symm
  have heq_φ₁ (b : Fin (n + m) → M) :
      nonstdCardGraph H U (φ.relabel (succSplitVarEquiv n m)) b =
        nonstdCardDist H U (φd.relabel (succSplitVarEquiv n m)) b :=
    nonstdCardGraph_eq_nonstdCardDist_of_realize_iff hF fun x ↦ by
      simp only [Formula.realize_relabel]; exact (hrel_φ _).symm
  have heq_Y (i : Fin r) :
      nonstdCardGraph H U ((χ i).relabel finSumFinEquiv.symm) a =
        nonstdCardDist H U ((χd i).relabel finSumFinEquiv.symm) a :=
    nonstdCardGraph_eq_nonstdCardDist_of_realize_iff hF fun x ↦ by
      simp only [Formula.realize_relabel]; exact (hrel_χ i _).symm
  have heq_Z (i : Fin r) :
      nonstdCardGraph H U
          (φ ⊓ ((χ i).relabel finSumFinEquiv.symm).relabel (Sum.map Fin.castSucc id)) a =
        nonstdCardDist H U
          (φd ⊓ ((χd i).relabel finSumFinEquiv.symm).relabel (Sum.map Fin.castSucc id)) a :=
    nonstdCardGraph_eq_nonstdCardDist_of_realize_iff hF fun x ↦ by
      simp only [Formula.realize_inf, Formula.realize_relabel]
      exact and_congr (hrel_φ _).symm (hrel_χ i _).symm
  refine nonstdCardDist_succ_eq_sum_partition hF φd a q χd
    (fun b ↦ ?_) (fun b i ↦ ?_) (heq_φ ▸ hpX) pY (fun i ↦ (heq_Y i) ▸ hpY i)
    pZ (fun i ↦ (heq_Z i) ▸ hpZ i)
  · obtain ⟨i₀, hi₀, hi₀_u⟩ := hpart_M b
    exact ⟨i₀, (hrel_χ i₀ b).mpr hi₀, fun i hi ↦ hi₀_u i ((hrel_χ i b).mp hi)⟩
  · exact (hrel_χ i b).trans ((hiff_M b i).trans (by rw [heq_φ₁ b]))

end CongruenceAndSplitting

end Papers.arxiv_2309_00991
