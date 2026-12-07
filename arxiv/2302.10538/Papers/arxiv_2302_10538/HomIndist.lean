module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs
public import Papers.arxiv_2302_10538.LinearMaps
public import Papers.arxiv_2302_10538.MatrixAlgebras

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.TFAE
import Papers.arxiv_2302_10538.LasserreSystems

/-!
# Inner-Product Compatibility, Homomorphism Indistinguishability, and Lasserre Equivalences

This module formalizes Section 4 (`sec:hi`) together with the main equivalence theorems
(Theorems 3.1 and 3.2 / `thm:summary`, `thm:summary-pos`) of `final-theoretics.tex`
(`arXiv:2302.10538v3`):
* `InnerProductCompatible`, `innerProductCompatible_inLasserre`,
  `innerProductCompatible_inLasserrePlus`: inner-product compatibility for classes of
  `(t, t)`-bilabelled graphs and proofs for $\mathcal{L}_t$ and $\mathcal{L}_t^+$ (Lemma 4.5 /
  `lem:ipc`).
* `tensorSpan`, `homIndistBilabelled_iff_exists_sumPreserving_linearEquiv`: characterization of
  homomorphism indistinguishability over an inner-product compatible class containing
  $\boldsymbol{J}$ via a sum-preserving linear isomorphism between tensor spans (Theorem 4.6 /
  `thm:ipc`).
* `homIndistBilabelled_inLasserre_iff_partiallyTEquivalent`,
  `homIndistBilabelled_inLasserrePlus_iff_tEquivalent`: characterization of homomorphism
  indistinguishability over $\mathcal{L}_t$ and $\mathcal{L}_t^+$ via partial $t$-equivalence and
  $t$-equivalence (Theorems 4.3, 4.4 / `thm:hi-l`, `thm:hi-l-pos`).
* `lasserreEquiv_tfae`, `lasserreEquiv_simple_tfae`, `lasserrePlusEquiv_tfae`,
  `lasserrePlusEquiv_simple_tfae`: the five equivalent characterizations of level-`t` Lasserre
  feasibility without and with non-negativity constraints (Theorems 3.1, 3.2 / `thm:summary`,
  `thm:summary-pos`).

## Source correspondence

Corresponds to Section 3 (Theorems 3.1, 3.2 / `thm:summary`, `thm:summary-pos`) and Section 4
(Theorems 4.3, 4.4, Lemma 4.5, Theorem 4.6 / `thm:hi-l`, `thm:hi-l-pos`, `lem:ipc`, `thm:ipc`) of
`final-theoretics.tex` (`arXiv:2302.10538v3`).
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph
open scoped Matrix InnerProductSpace

section InnerProductCompatibility

/-- A class `S` of `(t, t)`-bilabelled graphs is inner-product compatible if for all `R, F ∈ S`,
the trace graph $\mathrm{tr}(R \cdot F^*)$ is isomorphic to the underlying unlabelled graph of
some `T ∈ S`. -/
@[expose] def InnerProductCompatible {t : ℕ} (S : BilabelledGraph t t → Prop) : Prop :=
  ∀ R F : BilabelledGraph t t, S R → S F →
    ∃ T : BilabelledGraph t t, S T ∧ Nonempty ((R.series F.swap).traceGraph.Iso T.graph)

lemma innerProductCompatible_def {t : ℕ} (S : BilabelledGraph t t → Prop) :
    InnerProductCompatible S = (∀ R F : BilabelledGraph t t, S R → S F →
      ∃ T : BilabelledGraph t t, S T ∧ Nonempty ((R.series F.swap).traceGraph.Iso T.graph)) :=
  rfl

@[simp, grind =]
lemma innerProductCompatible_iff {t : ℕ} {S : BilabelledGraph t t → Prop} :
    InnerProductCompatible S ↔ ∀ R F : BilabelledGraph t t, S R → S F →
      ∃ T : BilabelledGraph t t, S T ∧ Nonempty ((R.series F.swap).traceGraph.Iso T.graph) :=
  Iff.rfl

lemma InnerProductCompatible.trace_homCount_eq {t : ℕ} {S : BilabelledGraph t t → Prop}
    (hS : InnerProductCompatible S) {R F : BilabelledGraph t t} (hR : S R) (hF : S F) :
    ∃ T : BilabelledGraph t t, S T ∧
      ∀ {V : Type*} (G : SimpleGraph V), (R.series F.swap).traceGraph.homCount G =
        T.graph.homCount G := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hS R F hR hF
  exact ⟨T, hT, fun G ↦ e.homCount_eq G⟩

private def diagGraph (t : ℕ) : BilabelledGraph t t where
  Vertex := Fin t
  finite := inferInstance
  graph := LoopGraph.bot (Fin t)
  inLabel := id
  outLabel := id

private lemma isAtomic_diagGraph (t : ℕ) : IsAtomic (diagGraph t) :=
  fun x ↦ .inl ⟨x, rfl⟩

private def traceGraphIsoParallelDiag {t : ℕ} (F : BilabelledGraph t t) :
    F.traceGraph.Iso ((diagGraph t).parallel F).graph := by
  let ts := BilabelledGraph.traceSetoid F
  let ps := BilabelledGraph.parallelSetoid (diagGraph t) F
  let toFun : Quotient ts → Quotient ps :=
    Quotient.lift (fun v ↦ Quotient.mk ps (.inr v)) fun a b hab ↦ by
      change Relation.EqvGen _ a b at hab
      induction hab with
      | rel _ _ r =>
        rcases r with ⟨i, rfl, rfl⟩
        have h1 : Quotient.mk ps (.inl ((diagGraph t).inLabel i)) =
            Quotient.mk ps (.inr (F.inLabel i)) :=
          Quotient.sound (s := ps) (Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, rfl⟩))
        have h2 : Quotient.mk ps (.inl ((diagGraph t).outLabel i)) =
            Quotient.mk ps (.inr (F.outLabel i)) :=
          Quotient.sound (s := ps) (Relation.EqvGen.rel _ _ (Or.inr ⟨i, rfl, rfl⟩))
        exact h1.symm.trans h2
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let invFun : Quotient ps → Quotient ts :=
    Quotient.lift (Sum.elim (fun i ↦ Quotient.mk ts (F.inLabel i)) (Quotient.mk ts))
      fun a b hab ↦ by
        change Relation.EqvGen _ a b at hab
        induction hab with
        | rel _ _ r =>
          rcases r with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
          · rfl
          · exact Quotient.sound (s := ts) (Relation.EqvGen.rel _ _ ⟨j, rfl, rfl⟩)
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hLeft : ∀ x : Quotient ts, invFun (toFun x) = x :=
    fun x ↦ Quotient.inductionOn x fun _ ↦ rfl
  have hRight : ∀ y : Quotient ps, toFun (invFun y) = y :=
    fun y ↦ Quotient.inductionOn y fun a ↦ by
      rcases a with i | v
      · exact (Quotient.sound (s := ps) (Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, rfl⟩))).symm
      · rfl
  let e : Quotient ts ≃ Quotient ps := ⟨toFun, invFun, hLeft, hRight⟩
  refine ⟨e, fun {x y} ↦ ?_⟩
  refine Quotient.inductionOn₂ x y fun u v ↦ ?_
  constructor
  · rintro ⟨a, b, ha, hb, ⟨u₁, v₁, _, _, hadj⟩ | ⟨u₂, v₂, rfl, rfl, hadj⟩⟩
    · exact False.elim hadj
    · refine ⟨u₂, v₂, ?_, ?_, hadj⟩
      · exact (congrArg e.symm ha).trans (e.symm_apply_apply _)
      · exact (congrArg e.symm hb).trans (e.symm_apply_apply _)
  · rintro ⟨u', v', hu, hv, hadj⟩
    refine ⟨.inr u', .inr v', ?_, ?_, .inr ⟨u', v', rfl, rfl, hadj⟩⟩
    · exact congrArg toFun hu
    · exact congrArg toFun hv

/-- Lemma `lem:ipc` for $\mathcal{L}_t$: the class `InLasserre t` is inner-product
compatible. -/
theorem innerProductCompatible_inLasserre (t : ℕ) : InnerProductCompatible (InLasserre t) :=
  fun R F hR hF ↦ ⟨(diagGraph t).parallel (R.series F.swap),
    .parallelAtomic (isAtomic_diagGraph t) (.series hR hF.swap),
    ⟨traceGraphIsoParallelDiag (R.series F.swap)⟩⟩

/-- Lemma `lem:ipc` for $\mathcal{L}_t^+$: the class `InLasserrePlus t` is inner-product
compatible. -/
theorem innerProductCompatible_inLasserrePlus (t : ℕ) :
    InnerProductCompatible (InLasserrePlus t) :=
  fun R F hR hF ↦ ⟨(diagGraph t).parallel (R.series F.swap),
    .parallel (.atomic (isAtomic_diagGraph t)) (.series hR hF.swap),
    ⟨traceGraphIsoParallelDiag (R.series F.swap)⟩⟩

end InnerProductCompatibility

section InnerProductTheorem

/-- The $\mathbb{C}$-linear span $\mathbb{C}\mathcal{S}_G$ of homomorphism tensors `F.homTensor G`
for `F ∈ S`. -/
@[expose] def tensorSpan (t : ℕ) (S : BilabelledGraph t t → Prop) {V : Type*} (G : SimpleGraph V) :
    Submodule ℂ (Matrix (Fin t → V) (Fin t → V) ℂ) :=
  Submodule.span ℂ {M : Matrix (Fin t → V) (Fin t → V) ℂ |
    ∃ F : BilabelledGraph t t, S F ∧ M = F.homTensor G}

lemma tensorSpan_def (t : ℕ) (S : BilabelledGraph t t → Prop) {V : Type*} (G : SimpleGraph V) :
    tensorSpan t S G = Submodule.span ℂ {M : Matrix (Fin t → V) (Fin t → V) ℂ |
      ∃ F : BilabelledGraph t t, S F ∧ M = F.homTensor G} := rfl

lemma homTensor_mem_tensorSpan {t : ℕ} {S : BilabelledGraph t t → Prop} {V : Type*}
    (G : SimpleGraph V) {F : BilabelledGraph t t} (hF : S F) :
    F.homTensor G ∈ tensorSpan t S G :=
  Submodule.subset_span ⟨F, hF, rfl⟩

private noncomputable def matToEucl (m : Type*) :
    Matrix m m ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (m × m) where
  toFun A := WithLp.toLp 2 (fun p : m × m ↦ A p.1 p.2)
  invFun x := Matrix.of fun i j ↦ x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma matToEucl_apply {m : Type*} (A : Matrix m m ℂ) (p : m × m) :
    (matToEucl m A).ofLp p = A p.1 p.2 := rfl

private lemma matToEucl_inner {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    ⟪matToEucl m A, matToEucl m B⟫_ℂ = (B * Aᴴ).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [matToEucl_apply, RCLike.inner_apply', Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma matToEucl_inner_allOnes {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    ⟪matToEucl m (allOnes m), matToEucl m A⟫_ℂ = ∑ x : m, ∑ y : m, A x y := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [matToEucl_apply, RCLike.inner_apply', allOnes_apply, map_one, one_mul]

private lemma linearCombination_inner_eq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u : ι → E) (c d : ι →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ u c, Finsupp.linearCombination ℂ u d⟫_ℂ =
      c.sum fun i a ↦ d.sum fun j b ↦ star a * b * ⟪u i, u j⟫_ℂ := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, mul_assoc]
  rfl

private lemma exists_spanRep {ι E : Type*} [AddCommMonoid E] [Module ℂ E]
    (u : ι → E) (x : Submodule.span ℂ (Set.range u)) :
    ∃ c : ι →₀ ℂ, Finsupp.linearCombination ℂ u c = x.1 := by
  simpa only [Finsupp.linearCombination_apply] using
    (Finsupp.mem_span_range_iff_exists_finsupp.mp x.2)

private noncomputable def spanRep {ι E : Type*} [AddCommMonoid E] [Module ℂ E]
    (u : ι → E) (x : Submodule.span ℂ (Set.range u)) : ι →₀ ℂ :=
  Classical.choose (exists_spanRep u x)

private lemma spanRep_spec {ι E : Type*} [AddCommMonoid E] [Module ℂ E]
    (u : ι → E) (x : Submodule.span ℂ (Set.range u)) :
    Finsupp.linearCombination ℂ u (spanRep u x) = x.1 :=
  Classical.choose_spec (exists_spanRep u x)

private noncomputable def spanIsometryOfInnerEq {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (u : ι → E₁) (v : ι → E₂) (hinner : ∀ i j : ι, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) :
    Submodule.span ℂ (Set.range u) ≃ₗ[ℂ] Submodule.span ℂ (Set.range v) := by
  classical
  have hlin_inner (c d : ι →₀ ℂ) :
      ⟪Finsupp.linearCombination ℂ u c, Finsupp.linearCombination ℂ u d⟫_ℂ =
        ⟪Finsupp.linearCombination ℂ v c, Finsupp.linearCombination ℂ v d⟫_ℂ := by
    rw [linearCombination_inner_eq, linearCombination_inner_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only; rw [hinner i j]
  have hzero_iff (c : ι →₀ ℂ) :
      Finsupp.linearCombination ℂ u c = 0 ↔ Finsupp.linearCombination ℂ v c = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ) (x := Finsupp.linearCombination ℂ u c),
      hlin_inner c c, inner_self_eq_zero]
  have heq_iff (c₁ c₂ : ι →₀ ℂ) :
      Finsupp.linearCombination ℂ u c₁ = Finsupp.linearCombination ℂ u c₂ ↔
        Finsupp.linearCombination ℂ v c₁ = Finsupp.linearCombination ℂ v c₂ := by
    rw [← sub_eq_zero, ← map_sub, hzero_iff (c₁ - c₂), map_sub, sub_eq_zero]
  have hspanV (c : ι →₀ ℂ) : Finsupp.linearCombination ℂ v c ∈ Submodule.span ℂ (Set.range v) :=
    Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, (Finsupp.linearCombination_apply _ _).symm⟩
  have hspanU (c : ι →₀ ℂ) : Finsupp.linearCombination ℂ u c ∈ Submodule.span ℂ (Set.range u) :=
    Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, (Finsupp.linearCombination_apply _ _).symm⟩
  exact
    { toFun := fun x ↦ ⟨Finsupp.linearCombination ℂ v (spanRep u x), hspanV (spanRep u x)⟩
      invFun := fun y ↦ ⟨Finsupp.linearCombination ℂ u (spanRep v y), hspanU (spanRep v y)⟩
      left_inv := fun x ↦
        Subtype.ext (((heq_iff _ _).mpr (spanRep_spec v _)).trans (spanRep_spec u x))
      right_inv := fun y ↦
        Subtype.ext (((heq_iff _ _).mp (spanRep_spec u _)).trans (spanRep_spec v y))
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by
        change Finsupp.linearCombination ℂ v (spanRep u (x₁ + x₂)) =
          Finsupp.linearCombination ℂ v (spanRep u x₁) +
            Finsupp.linearCombination ℂ v (spanRep u x₂)
        rw [← map_add]
        exact (heq_iff _ _).mp (by
          rw [spanRep_spec u, map_add, spanRep_spec u, spanRep_spec u]; rfl))
      map_smul' := fun a x ↦ Subtype.ext (by
        change Finsupp.linearCombination ℂ v (spanRep u (a • x)) =
          a • Finsupp.linearCombination ℂ v (spanRep u x)
        rw [← map_smul]
        exact (heq_iff _ _).mp (by rw [spanRep_spec u, map_smul, spanRep_spec u]; rfl)) }

private lemma spanIsometryOfInnerEq_apply {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (u : ι → E₁) (v : ι → E₂) (hinner : ∀ i j : ι, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) (i : ι) :
    (spanIsometryOfInnerEq u v hinner ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ : E₂) = v i := by
  classical
  have hlin_inner (c d : ι →₀ ℂ) :
      ⟪Finsupp.linearCombination ℂ u c, Finsupp.linearCombination ℂ u d⟫_ℂ =
        ⟪Finsupp.linearCombination ℂ v c, Finsupp.linearCombination ℂ v d⟫_ℂ := by
    rw [linearCombination_inner_eq, linearCombination_inner_eq]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      dsimp only; rw [hinner a b]
  have heq : Finsupp.linearCombination ℂ u (spanRep u ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩) =
      Finsupp.linearCombination ℂ u (Finsupp.single i (1 : ℂ)) := by
    rw [spanRep_spec u, Finsupp.linearCombination_single, one_smul]
  have hdiff : Finsupp.linearCombination ℂ v
      (spanRep u ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ - Finsupp.single i (1 : ℂ)) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← hlin_inner, map_sub, heq, sub_self, inner_zero_left]
  rw [map_sub, sub_eq_zero, Finsupp.linearCombination_single, one_smul] at hdiff
  exact hdiff

private lemma spanIsometryOfInnerEq_inner {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (u : ι → E₁) (v : ι → E₂) (hinner : ∀ i j : ι, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ)
    (x y : Submodule.span ℂ (Set.range u)) :
    ⟪(spanIsometryOfInnerEq u v hinner x : E₂), (spanIsometryOfInnerEq u v hinner y : E₂)⟫_ℂ =
      ⟪x.1, y.1⟫_ℂ := by
  classical
  change ⟪Finsupp.linearCombination ℂ v (spanRep u x),
    Finsupp.linearCombination ℂ v (spanRep u y)⟫_ℂ = ⟪x.1, y.1⟫_ℂ
  rw [linearCombination_inner_eq, ← spanRep_spec u x, ← spanRep_spec u y,
    linearCombination_inner_eq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    dsimp only; rw [← hinner i j]

private noncomputable def mapSubmoduleSpan {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [Module R M₁] [Module R M₂] (e : M₁ ≃ₗ[R] M₂) (S : Set M₁) :
    Submodule.span R S ≃ₗ[R] Submodule.span R (e '' S) where
  toFun x := ⟨e x.1, by
    simpa only [Submodule.map_span, LinearEquiv.coe_toLinearMap] using
      Submodule.mem_map_of_mem (f := e.toLinearMap) x.2⟩
  invFun y := ⟨e.symm y.1, by
    have hy : y.1 ∈ Submodule.map e.toLinearMap (Submodule.span R S) := by
      simpa only [Submodule.map_span, LinearEquiv.coe_toLinearMap] using y.2
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (e.map_add x₁.1 x₂.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)

/-- Theorem `thm:ipc`: for an inner-product compatible class `S` of `(t, t)`-bilabelled graphs
containing $\boldsymbol{J}$, two finite graphs `G` and `H` are homomorphism indistinguishable
over `S` if and only if there is a sum-preserving linear isomorphism
$\mathbb{C}\mathcal{S}_G \simeq \mathbb{C}\mathcal{S}_H$ sending $\boldsymbol{F}_G \mapsto
\boldsymbol{F}_H$ for all $\boldsymbol{F} \in \mathcal{S}$. -/
theorem homIndistBilabelled_iff_exists_sumPreserving_linearEquiv {t : ℕ}
    {S : BilabelledGraph t t → Prop} (hIPC : InnerProductCompatible S) (hJ : S (atomicJ t))
    {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    HomIndistBilabelled S G H ↔
      ∃ φ : tensorSpan t S G ≃ₗ[ℂ] tensorSpan t S H,
        (∀ X : tensorSpan t S G,
          (∑ a : Fin t → W, ∑ b : Fin t → W,
            (φ X : Matrix (Fin t → W) (Fin t → W) ℂ) a b) =
          ∑ a : Fin t → V, ∑ b : Fin t → V,
            (X : Matrix (Fin t → V) (Fin t → V) ℂ) a b) ∧
        (∀ (F : BilabelledGraph t t) (hF : S F),
          (φ ⟨F.homTensor G, homTensor_mem_tensorSpan G hF⟩ :
            Matrix (Fin t → W) (Fin t → W) ℂ) = F.homTensor H) := by
  constructor
  · intro hInd
    let ι := {F : BilabelledGraph t t // S F}
    let eG := matToEucl (Fin t → V)
    let eH := matToEucl (Fin t → W)
    let u : ι → EuclideanSpace ℂ ((Fin t → V) × (Fin t → V)) := fun F ↦ eG (F.1.homTensor G)
    let v : ι → EuclideanSpace ℂ ((Fin t → W) × (Fin t → W)) := fun F ↦ eH (F.1.homTensor H)
    have hinner : ∀ R F : ι, ⟪u R, u F⟫_ℂ = ⟪v R, v F⟫_ℂ := fun R F ↦ by
      dsimp only [u, v, eG, eH]
      rw [matToEucl_inner, matToEucl_inner, ← BilabelledGraph.homTensor_swap_conjTranspose,
        ← BilabelledGraph.homTensor_swap_conjTranspose, ← BilabelledGraph.homTensor_series,
        ← BilabelledGraph.homTensor_series, BilabelledGraph.homTensor_trace,
        BilabelledGraph.homTensor_trace]
      obtain ⟨T, hT, ⟨e⟩⟩ := hIPC F.1 R.1 F.2 R.2
      rw [e.homCount_eq G, e.homCount_eq H, hInd T hT]
    let ψ := spanIsometryOfInnerEq u v hinner
    have hsetG :
        eG '' {M | ∃ F : BilabelledGraph t t, S F ∧ M = F.homTensor G} = Set.range u := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, u, ι, Subtype.exists]
      exact ⟨fun ⟨_, ⟨F, hF, rfl⟩, hx⟩ ↦ ⟨F, hF, hx⟩, fun ⟨F, hF, hx⟩ ↦ ⟨_, ⟨F, hF, rfl⟩, hx⟩⟩
    have hsetH :
        eH '' {M | ∃ F : BilabelledGraph t t, S F ∧ M = F.homTensor H} = Set.range v := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, v, ι, Subtype.exists]
      exact ⟨fun ⟨_, ⟨F, hF, rfl⟩, hx⟩ ↦ ⟨F, hF, hx⟩, fun ⟨F, hF, hx⟩ ↦ ⟨_, ⟨F, hF, rfl⟩, hx⟩⟩
    let eqG : tensorSpan t S G ≃ₗ[ℂ] Submodule.span ℂ (Set.range u) :=
      (mapSubmoduleSpan eG _).trans (LinearEquiv.ofEq _ _ (congrArg _ hsetG))
    let eqH : tensorSpan t S H ≃ₗ[ℂ] Submodule.span ℂ (Set.range v) :=
      (mapSubmoduleSpan eH _).trans (LinearEquiv.ofEq _ _ (congrArg _ hsetH))
    let φ : tensorSpan t S G ≃ₗ[ℂ] tensorSpan t S H := eqG.trans (ψ.trans eqH.symm)
    have hφ_apply (X : tensorSpan t S G) :
        eH (φ X : Matrix (Fin t → W) (Fin t → W) ℂ) = (ψ (eqG X) : _) := rfl
    have hφ_gen (F : BilabelledGraph t t) (hF : S F) :
        (φ ⟨F.homTensor G, homTensor_mem_tensorSpan G hF⟩ :
          Matrix (Fin t → W) (Fin t → W) ℂ) = F.homTensor H := by
      apply eH.injective
      rw [hφ_apply]
      exact spanIsometryOfInnerEq_apply u v hinner ⟨F, hF⟩
    refine ⟨φ, fun X ↦ ?_, hφ_gen⟩
    rw [← matToEucl_inner_allOnes X.1, ← matToEucl_inner_allOnes (φ X).1]
    change ⟪eH (allOnes (Fin t → W)), eH (φ X).1⟫_ℂ = ⟪eG (allOnes (Fin t → V)), eG X.1⟫_ℂ
    rw [allOnes_eq_homTensor_atomicJ t G, allOnes_eq_homTensor_atomicJ t H,
      ← hφ_gen (atomicJ t) hJ, hφ_apply X, hφ_apply]
    exact spanIsometryOfInnerEq_inner u v hinner
      (eqG ⟨(atomicJ t).homTensor G, homTensor_mem_tensorSpan G hJ⟩) (eqG X)
  · rintro ⟨φ, hsum, hmap⟩ F hF
    apply Nat.cast_inj (R := ℂ).mp
    rw [← BilabelledGraph.homTensor_soe F G, ← BilabelledGraph.homTensor_soe F H,
      ← hmap F hF]
    exact (hsum ⟨F.homTensor G, homTensor_mem_tensorSpan G hF⟩).symm

end InnerProductTheorem

section HomIndistEquivalences

private lemma trace_mul_allOnes {m : Type*} [Fintype m] (M : Matrix m m ℂ) :
    (M * allOnes m).trace = ∑ x : m, ∑ y : m, M x y := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, allOnes_apply]

private lemma permActMatrix_zero {t : ℕ} {V : Type*} (σ : Equiv.Perm (Fin (2 * t))) :
    permActMatrix σ (0 : Matrix (Fin t → V) (Fin t → V) ℂ) = 0 := by
  ext u v; simp [permActMatrix_apply]

private lemma permActMatrix_add {t : ℕ} {V : Type*} (σ : Equiv.Perm (Fin (2 * t)))
    (A B : Matrix (Fin t → V) (Fin t → V) ℂ) :
    permActMatrix σ (A + B) = permActMatrix σ A + permActMatrix σ B := by
  ext u v; simp [permActMatrix_apply]

private lemma permActMatrix_smul {t : ℕ} {V : Type*} (σ : Equiv.Perm (Fin (2 * t)))
    (c : ℂ) (A : Matrix (Fin t → V) (Fin t → V) ℂ) :
    permActMatrix σ (c • A) = c • permActMatrix σ A := by
  ext u v; simp [permActMatrix_apply]

private lemma permActMatrix_mem_tensorSpan {t : ℕ} {S : BilabelledGraph t t → Prop}
    (hS_perm : ∀ (σ : Equiv.Perm (Fin (2 * t))) (F : BilabelledGraph t t), S F → S (F.permAct σ))
    {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm (Fin (2 * t)))
    {X : Matrix (Fin t → V) (Fin t → V) ℂ} (hX : X ∈ tensorSpan t S G) :
    permActMatrix σ X ∈ tensorSpan t S G := by
  induction hX using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    rw [← BilabelledGraph.homTensor_permAct]
    exact homTensor_mem_tensorSpan G (hS_perm σ F hF)
  | zero => rw [permActMatrix_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [permActMatrix_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [permActMatrix_smul]; exact Submodule.smul_mem _ c ih

private noncomputable def starAlgEquivOfTensorSpan {t : ℕ} {S : BilabelledGraph t t → Prop}
    (hS_series : ∀ F₁ F₂ : BilabelledGraph t t, S F₁ → S F₂ → S (F₁.series F₂))
    (hS_perm : ∀ (σ : Equiv.Perm (Fin (2 * t))) (F : BilabelledGraph t t), S F → S (F.permAct σ))
    (hS_swap : ∀ F : BilabelledGraph t t, S F → S F.swap)
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (𝒜 : StarSubalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ))
    (ℬ : StarSubalgebra ℂ (Matrix (Fin t → W) (Fin t → W) ℂ))
    (hAG : ∀ M : Matrix (Fin t → V) (Fin t → V) ℂ, M ∈ 𝒜 ↔ M ∈ tensorSpan t S G)
    (hBH : ∀ N : Matrix (Fin t → W) (Fin t → W) ℂ, N ∈ ℬ ↔ N ∈ tensorSpan t S H)
    (φ₀ : tensorSpan t S G ≃ₗ[ℂ] tensorSpan t S H)
    (hφ₀ : ∀ (F : BilabelledGraph t t) (hF : S F),
      (φ₀ ⟨F.homTensor G, homTensor_mem_tensorSpan G hF⟩ :
        Matrix (Fin t → W) (Fin t → W) ℂ) = F.homTensor H) :
    {φ : 𝒜 ≃⋆ₐ[ℂ] ℬ //
      (∀ (F : BilabelledGraph t t) (hF : S F),
        (φ ⟨F.homTensor G, (hAG _).mpr (homTensor_mem_tensorSpan G hF)⟩ :
          Matrix (Fin t → W) (Fin t → W) ℂ) = F.homTensor H) ∧
      (∀ (σ : Equiv.Perm (Fin (2 * t))) (M : 𝒜) (hperm : permActMatrix σ M.1 ∈ 𝒜),
        (φ ⟨permActMatrix σ M.1, hperm⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) =
          permActMatrix σ (φ M : Matrix (Fin t → W) (Fin t → W) ℂ))} := by
  let eG : 𝒜 ≃ₗ[ℂ] tensorSpan t S G :=
    { toFun := fun X ↦ ⟨X.1, (hAG X.1).mp X.2⟩
      invFun := fun X ↦ ⟨X.1, (hAG X.1).mpr X.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eH : tensorSpan t S H ≃ₗ[ℂ] ℬ :=
    { toFun := fun X ↦ ⟨X.1, (hBH X.1).mpr X.2⟩
      invFun := fun X ↦ ⟨X.1, (hBH X.1).mp X.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φL : 𝒜 ≃ₗ[ℂ] ℬ := eG.trans (φ₀.trans eH)
  have hmul_span : ∀ (X : Matrix (Fin t → V) (Fin t → V) ℂ) (hX : X ∈ tensorSpan t S G)
      (Y : Matrix (Fin t → V) (Fin t → V) ℂ) (hY : Y ∈ tensorSpan t S G),
      (φL ⟨X * Y, 𝒜.mul_mem ((hAG X).mpr hX) ((hAG Y).mpr hY)⟩ :
        Matrix (Fin t → W) (Fin t → W) ℂ) =
      (φL ⟨X, (hAG X).mpr hX⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) *
        (φL ⟨Y, (hAG Y).mpr hY⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) := by
    intro X hX Y hY
    induction hX using Submodule.span_induction generalizing Y with
    | mem _ hx =>
      obtain ⟨F₁, hF₁, rfl⟩ := hx
      induction hY using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨F₂, hF₂, rfl⟩ := hy
        have hser : F₁.homTensor G * F₂.homTensor G = (F₁.series F₂).homTensor G :=
          (BilabelledGraph.homTensor_series F₁ F₂ G).symm
        calc (φL ⟨F₁.homTensor G * F₂.homTensor G, _⟩ : Matrix _ _ ℂ)
            = (φ₀ ⟨(F₁.series F₂).homTensor G,
                homTensor_mem_tensorSpan G (hS_series F₁ F₂ hF₁ hF₂)⟩ : Matrix _ _ ℂ) :=
                congrArg (fun Z : tensorSpan t S G ↦ (φ₀ Z : Matrix (Fin t → W) (Fin t → W) ℂ))
                  (Subtype.ext hser)
          _ = (F₁.series F₂).homTensor H := hφ₀ _ (hS_series F₁ F₂ hF₁ hF₂)
          _ = F₁.homTensor H * F₂.homTensor H := BilabelledGraph.homTensor_series F₁ F₂ H
          _ = (φL ⟨F₁.homTensor G, _⟩ : Matrix _ _ ℂ) *
              (φL ⟨F₂.homTensor G, _⟩ : Matrix _ _ ℂ) := by
              rw [show (φL ⟨F₁.homTensor G, _⟩ : Matrix _ _ ℂ) = F₁.homTensor H from hφ₀ F₁ hF₁,
                show (φL ⟨F₂.homTensor G, _⟩ : Matrix _ _ ℂ) = F₂.homTensor H from hφ₀ F₂ hF₂]
      | zero =>
        simp only [mul_zero]
        have h0 : (⟨(0 : Matrix _ _ ℂ), 𝒜.zero_mem⟩ : 𝒜) = 0 := rfl
        rw [h0, map_zero]; simp
      | add Y₁ Y₂ hY₁ hY₂ ih₁ ih₂ =>
        change Y₁ ∈ tensorSpan t S G at hY₁
        change Y₂ ∈ tensorSpan t S G at hY₂
        have hmem1 : F₁.homTensor G * Y₁ ∈ 𝒜 :=
          𝒜.mul_mem ((hAG _).mpr (homTensor_mem_tensorSpan G hF₁)) ((hAG _).mpr hY₁)
        have hmem2 : F₁.homTensor G * Y₂ ∈ 𝒜 :=
          𝒜.mul_mem ((hAG _).mpr (homTensor_mem_tensorSpan G hF₁)) ((hAG _).mpr hY₂)
        have hmem12 : F₁.homTensor G * (Y₁ + Y₂) ∈ 𝒜 :=
          𝒜.mul_mem ((hAG _).mpr (homTensor_mem_tensorSpan G hF₁))
            ((hAG _).mpr (Submodule.add_mem _ hY₁ hY₂))
        have hsplit : (⟨F₁.homTensor G * (Y₁ + Y₂), hmem12⟩ : 𝒜) =
            ⟨F₁.homTensor G * Y₁, hmem1⟩ + ⟨F₁.homTensor G * Y₂, hmem2⟩ :=
          Subtype.ext (Matrix.mul_add _ _ _)
        have haddY : (⟨Y₁ + Y₂, (hAG _).mpr (Submodule.add_mem _ hY₁ hY₂)⟩ : 𝒜) =
            ⟨Y₁, (hAG _).mpr hY₁⟩ + ⟨Y₂, (hAG _).mpr hY₂⟩ := rfl
        rw [hsplit, map_add, haddY, map_add]
        change (φL ⟨F₁.homTensor G * Y₁, hmem1⟩).1 + (φL ⟨F₁.homTensor G * Y₂, hmem2⟩).1 =
          (φL ⟨F₁.homTensor G, (hAG _).mpr (homTensor_mem_tensorSpan G hF₁)⟩).1 *
            ((φL ⟨Y₁, (hAG Y₁).mpr hY₁⟩).1 + (φL ⟨Y₂, (hAG Y₂).mpr hY₂⟩).1)
        rw [Matrix.mul_add, ih₁, ih₂]
      | smul c Y hY ih =>
        change Y ∈ tensorSpan t S G at hY
        have hmemY : F₁.homTensor G * Y ∈ 𝒜 :=
          𝒜.mul_mem ((hAG _).mpr (homTensor_mem_tensorSpan G hF₁)) ((hAG _).mpr hY)
        have hmemcY : F₁.homTensor G * (c • Y) ∈ 𝒜 :=
          𝒜.mul_mem ((hAG _).mpr (homTensor_mem_tensorSpan G hF₁))
            ((hAG _).mpr (Submodule.smul_mem _ c hY))
        have hsplit : (⟨F₁.homTensor G * (c • Y), hmemcY⟩ : 𝒜) = c • ⟨F₁.homTensor G * Y, hmemY⟩ :=
          Subtype.ext (Matrix.mul_smul _ _ _)
        have hsmulY : (⟨c • Y, (hAG _).mpr (Submodule.smul_mem _ c hY)⟩ : 𝒜) =
            c • ⟨Y, (hAG _).mpr hY⟩ := rfl
        rw [hsplit, map_smul, hsmulY, map_smul]
        change c • (φL ⟨F₁.homTensor G * Y, hmemY⟩).1 =
          (φL ⟨F₁.homTensor G, (hAG _).mpr (homTensor_mem_tensorSpan G hF₁)⟩).1 *
            (c • (φL ⟨Y, (hAG Y).mpr hY⟩).1)
        rw [Matrix.mul_smul, ih]
    | zero =>
      simp only [zero_mul]
      have h0 : (⟨(0 : Matrix _ _ ℂ), 𝒜.zero_mem⟩ : 𝒜) = 0 := rfl
      rw [h0, map_zero]; simp
    | add X₁ X₂ hX₁ hX₂ ih₁ ih₂ =>
      change X₁ ∈ tensorSpan t S G at hX₁
      change X₂ ∈ tensorSpan t S G at hX₂
      have hmem1 : X₁ * Y ∈ 𝒜 := 𝒜.mul_mem ((hAG _).mpr hX₁) ((hAG _).mpr hY)
      have hmem2 : X₂ * Y ∈ 𝒜 := 𝒜.mul_mem ((hAG _).mpr hX₂) ((hAG _).mpr hY)
      have hmem12 : (X₁ + X₂) * Y ∈ 𝒜 :=
        𝒜.mul_mem ((hAG _).mpr (Submodule.add_mem _ hX₁ hX₂)) ((hAG _).mpr hY)
      have hsplit : (⟨(X₁ + X₂) * Y, hmem12⟩ : 𝒜) = ⟨X₁ * Y, hmem1⟩ + ⟨X₂ * Y, hmem2⟩ :=
        Subtype.ext (Matrix.add_mul _ _ _)
      have haddX : (⟨X₁ + X₂, (hAG _).mpr (Submodule.add_mem _ hX₁ hX₂)⟩ : 𝒜) =
          ⟨X₁, (hAG _).mpr hX₁⟩ + ⟨X₂, (hAG _).mpr hX₂⟩ := rfl
      rw [hsplit, map_add, haddX, map_add]
      change (φL ⟨X₁ * Y, hmem1⟩).1 + (φL ⟨X₂ * Y, hmem2⟩).1 =
        ((φL ⟨X₁, (hAG X₁).mpr hX₁⟩).1 + (φL ⟨X₂, (hAG X₂).mpr hX₂⟩).1) *
          (φL ⟨Y, (hAG Y).mpr hY⟩).1
      rw [Matrix.add_mul, ih₁ Y hY, ih₂ Y hY]
    | smul c X hX ih =>
      change X ∈ tensorSpan t S G at hX
      have hmemX : X * Y ∈ 𝒜 := 𝒜.mul_mem ((hAG _).mpr hX) ((hAG _).mpr hY)
      have hmemcX : (c • X) * Y ∈ 𝒜 :=
        𝒜.mul_mem ((hAG _).mpr (Submodule.smul_mem _ c hX)) ((hAG _).mpr hY)
      have hsplit : (⟨(c • X) * Y, hmemcX⟩ : 𝒜) = c • ⟨X * Y, hmemX⟩ :=
        Subtype.ext (Matrix.smul_mul _ _ _)
      have hsmulX : (⟨c • X, (hAG _).mpr (Submodule.smul_mem _ c hX)⟩ : 𝒜) =
          c • ⟨X, (hAG _).mpr hX⟩ := rfl
      rw [hsplit, map_smul, hsmulX, map_smul]
      change c • (φL ⟨X * Y, hmemX⟩).1 =
        (c • (φL ⟨X, (hAG X).mpr hX⟩).1) * (φL ⟨Y, (hAG Y).mpr hY⟩).1
      rw [Matrix.smul_mul, ih Y hY]
  have hstar_span : ∀ (X : Matrix (Fin t → V) (Fin t → V) ℂ) (hX : X ∈ tensorSpan t S G),
      (φL ⟨Xᴴ, 𝒜.star_mem' ((hAG X).mpr hX)⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) =
      (φL ⟨X, (hAG X).mpr hX⟩ : Matrix (Fin t → W) (Fin t → W) ℂ)ᴴ := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨F, hF, rfl⟩ := hx
      have hsw : (F.homTensor G)ᴴ = F.swap.homTensor G :=
        (BilabelledGraph.homTensor_swap_conjTranspose F G).symm
      calc (φL ⟨(F.homTensor G)ᴴ, _⟩ : Matrix _ _ ℂ)
          = (φ₀ ⟨F.swap.homTensor G, homTensor_mem_tensorSpan G (hS_swap F hF)⟩ :
              Matrix _ _ ℂ) :=
              congrArg (fun Z : tensorSpan t S G ↦ (φ₀ Z : Matrix (Fin t → W) (Fin t → W) ℂ))
                (Subtype.ext hsw)
        _ = F.swap.homTensor H := hφ₀ _ (hS_swap F hF)
        _ = (F.homTensor H)ᴴ := BilabelledGraph.homTensor_swap_conjTranspose F H
        _ = (φL ⟨F.homTensor G, _⟩ : Matrix _ _ ℂ)ᴴ := by
            rw [show (φL ⟨F.homTensor G, _⟩ : Matrix _ _ ℂ) = F.homTensor H from hφ₀ F hF]
    | zero =>
      simp only [Matrix.conjTranspose_zero]
      have h0 : (⟨(0 : Matrix _ _ ℂ), 𝒜.zero_mem⟩ : 𝒜) = 0 := rfl
      rw [h0, map_zero]; simp
    | add X₁ X₂ hX₁ hX₂ ih₁ ih₂ =>
      change X₁ ∈ tensorSpan t S G at hX₁
      change X₂ ∈ tensorSpan t S G at hX₂
      have hmem1 : X₁ᴴ ∈ 𝒜 := 𝒜.star_mem' ((hAG _).mpr hX₁)
      have hmem2 : X₂ᴴ ∈ 𝒜 := 𝒜.star_mem' ((hAG _).mpr hX₂)
      have hmem12 : (X₁ + X₂)ᴴ ∈ 𝒜 := 𝒜.star_mem' ((hAG _).mpr (Submodule.add_mem _ hX₁ hX₂))
      have hsplit : (⟨(X₁ + X₂)ᴴ, hmem12⟩ : 𝒜) = ⟨X₁ᴴ, hmem1⟩ + ⟨X₂ᴴ, hmem2⟩ :=
        Subtype.ext (Matrix.conjTranspose_add _ _)
      have haddX : (⟨X₁ + X₂, (hAG _).mpr (Submodule.add_mem _ hX₁ hX₂)⟩ : 𝒜) =
          ⟨X₁, (hAG _).mpr hX₁⟩ + ⟨X₂, (hAG _).mpr hX₂⟩ := rfl
      rw [hsplit, map_add, haddX, map_add]
      change (φL ⟨X₁ᴴ, hmem1⟩).1 + (φL ⟨X₂ᴴ, hmem2⟩).1 =
        ((φL ⟨X₁, (hAG X₁).mpr hX₁⟩).1 + (φL ⟨X₂, (hAG X₂).mpr hX₂⟩).1)ᴴ
      rw [Matrix.conjTranspose_add, ih₁, ih₂]
    | smul c X hX ih =>
      change X ∈ tensorSpan t S G at hX
      have hmemX : Xᴴ ∈ 𝒜 := 𝒜.star_mem' ((hAG _).mpr hX)
      have hmemcX : (c • X)ᴴ ∈ 𝒜 := 𝒜.star_mem' ((hAG _).mpr (Submodule.smul_mem _ c hX))
      have hsplit : (⟨(c • X)ᴴ, hmemcX⟩ : 𝒜) = star c • ⟨Xᴴ, hmemX⟩ :=
        Subtype.ext (Matrix.conjTranspose_smul _ _)
      have hsmulX : (⟨c • X, (hAG _).mpr (Submodule.smul_mem _ c hX)⟩ : 𝒜) =
          c • ⟨X, (hAG _).mpr hX⟩ := rfl
      rw [hsplit, map_smul, hsmulX, map_smul]
      change star c • (φL ⟨Xᴴ, hmemX⟩).1 = (c • (φL ⟨X, (hAG X).mpr hX⟩).1)ᴴ
      rw [Matrix.conjTranspose_smul, ih]
  let φ : 𝒜 ≃⋆ₐ[ℂ] ℬ :=
    { toFun := φL
      invFun := φL.symm
      left_inv := φL.left_inv
      right_inv := φL.right_inv
      map_mul' := fun X Y ↦ Subtype.ext (hmul_span X.1 ((hAG X.1).mp X.2) Y.1 ((hAG Y.1).mp Y.2))
      map_add' := φL.map_add
      map_smul' := φL.map_smul
      map_star' := fun X ↦ Subtype.ext (hstar_span X.1 ((hAG X.1).mp X.2)) }
  refine ⟨φ, fun F hF ↦ hφ₀ F hF, fun σ M hperm ↦ ?_⟩
  have hM : M.1 ∈ tensorSpan t S G := (hAG M.1).mp M.2
  have hperm_gen : ∀ X (hX : X ∈ tensorSpan t S G) (hp : permActMatrix σ X ∈ 𝒜),
      (φ ⟨permActMatrix σ X, hp⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) =
        permActMatrix σ (φ ⟨X, (hAG X).mpr hX⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) := by
    intro X hX hp
    induction hX using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨F, hF, rfl⟩ := hx
      have hp_eq : permActMatrix σ (F.homTensor G) = (F.permAct σ).homTensor G :=
        (BilabelledGraph.homTensor_permAct σ F G).symm
      calc (φ ⟨permActMatrix σ (F.homTensor G), hp⟩ : Matrix _ _ ℂ)
          = (φ₀ ⟨(F.permAct σ).homTensor G,
              homTensor_mem_tensorSpan G (hS_perm σ F hF)⟩ : Matrix _ _ ℂ) :=
              congrArg (fun Z : tensorSpan t S G ↦ (φ₀ Z : Matrix (Fin t → W) (Fin t → W) ℂ))
                (Subtype.ext hp_eq)
        _ = (F.permAct σ).homTensor H := hφ₀ _ (hS_perm σ F hF)
        _ = permActMatrix σ (F.homTensor H) := BilabelledGraph.homTensor_permAct σ F H
        _ = permActMatrix σ (φ ⟨F.homTensor G, _⟩ : Matrix _ _ ℂ) := by
            rw [show (φ ⟨F.homTensor G, _⟩ : Matrix _ _ ℂ) = F.homTensor H from hφ₀ F hF]
    | zero =>
      have h0 : (⟨(0 : Matrix _ _ ℂ), 𝒜.zero_mem⟩ : 𝒜) = 0 := rfl
      rw [show (⟨permActMatrix σ 0, hp⟩ : 𝒜) = 0 from Subtype.ext (permActMatrix_zero σ),
        h0, map_zero]
      exact (permActMatrix_zero σ).symm
    | add X₁ X₂ hX₁ hX₂ ih₁ ih₂ =>
      change X₁ ∈ tensorSpan t S G at hX₁
      change X₂ ∈ tensorSpan t S G at hX₂
      have hp1 : permActMatrix σ X₁ ∈ 𝒜 :=
        (hAG _).mpr (permActMatrix_mem_tensorSpan hS_perm G σ hX₁)
      have hp2 : permActMatrix σ X₂ ∈ 𝒜 :=
        (hAG _).mpr (permActMatrix_mem_tensorSpan hS_perm G σ hX₂)
      have hsplit : (⟨permActMatrix σ (X₁ + X₂), hp⟩ : 𝒜) =
          ⟨permActMatrix σ X₁, hp1⟩ + ⟨permActMatrix σ X₂, hp2⟩ :=
        Subtype.ext (permActMatrix_add σ X₁ X₂)
      have haddX : (⟨X₁ + X₂, (hAG _).mpr (Submodule.add_mem _ hX₁ hX₂)⟩ : 𝒜) =
          ⟨X₁, (hAG _).mpr hX₁⟩ + ⟨X₂, (hAG _).mpr hX₂⟩ := rfl
      rw [hsplit, map_add, haddX, map_add]
      change (φ ⟨permActMatrix σ X₁, hp1⟩).1 + (φ ⟨permActMatrix σ X₂, hp2⟩).1 =
        permActMatrix σ ((φ ⟨X₁, (hAG X₁).mpr hX₁⟩).1 + (φ ⟨X₂, (hAG X₂).mpr hX₂⟩).1)
      rw [ih₁ hp1, ih₂ hp2, permActMatrix_add]
    | smul c X hX ih =>
      change X ∈ tensorSpan t S G at hX
      have hp1 : permActMatrix σ X ∈ 𝒜 :=
        (hAG _).mpr (permActMatrix_mem_tensorSpan hS_perm G σ hX)
      have hsplit : (⟨permActMatrix σ (c • X), hp⟩ : 𝒜) = c • ⟨permActMatrix σ X, hp1⟩ :=
        Subtype.ext (permActMatrix_smul σ c X)
      have hsmulX : (⟨c • X, (hAG _).mpr (Submodule.smul_mem _ c hX)⟩ : 𝒜) =
          c • ⟨X, (hAG _).mpr hX⟩ := rfl
      rw [hsplit, map_smul, hsmulX, map_smul]
      change c • (φ ⟨permActMatrix σ X, hp1⟩).1 =
        permActMatrix σ (c • (φ ⟨X, (hAG X).mpr hX⟩).1)
      rw [ih hp1, permActMatrix_smul]
  exact hperm_gen M.1 hM hperm

/-- Theorem `thm:hi-l`: two finite simple graphs `G` and `H` are homomorphism indistinguishable
over $\mathcal{L}_t$ if and only if they are partially $t$-equivalent. -/
theorem homIndistBilabelled_inLasserre_iff_partiallyTEquivalent {t : ℕ} {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    HomIndistBilabelled (InLasserre t) G H ↔ PartiallyTEquivalent t G H := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  rw [partiallyTEquivalent_iff_exists]
  constructor
  · intro hInd
    obtain ⟨φ₀, -, hφ₀⟩ := (homIndistBilabelled_iff_exists_sumPreserving_linearEquiv
      (innerProductCompatible_inLasserre t) (.atomic (isAtomic_atomicJ t)) G H).mp hInd
    obtain ⟨φ, hmap, hperm⟩ := starAlgEquivOfTensorSpan
      (fun _ _ ↦ InLasserre.series) InLasserre.permAct (fun _ ↦ InLasserre.swap) G H
      (partialCoherentAlgebra t G) (partialCoherentAlgebra t H)
      (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G)
      (mem_partialCoherentAlgebra_iff_mem_span_lasserre t H) φ₀ hφ₀
    refine ⟨φ, ⟨fun A hA ↦ hmap A (.atomic hA), fun A hA M ↦ ?_,
      fun σ M ↦ hperm σ M (permAct_mem_partialCoherentAlgebra t G σ M.2)⟩⟩
    have hM : M.1 ∈ tensorSpan t (InLasserre t) G :=
      (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G M.1).mp M.2
    have hhad_gen : ∀ X (hX : X ∈ tensorSpan t (InLasserre t) G)
        (hp : A.homTensor G ⊙ X ∈ partialCoherentAlgebra t G),
        (φ ⟨A.homTensor G ⊙ X, hp⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) =
          A.homTensor H ⊙ (φ ⟨X, (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G X).mpr hX⟩ :
            Matrix (Fin t → W) (Fin t → W) ℂ) := by
      intro X hX hp
      induction hX using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨F, hF, rfl⟩ := hx
        have hpar : A.homTensor G ⊙ F.homTensor G = (A.parallel F).homTensor G :=
          (BilabelledGraph.homTensor_parallel A F G).symm
        calc (φ ⟨A.homTensor G ⊙ F.homTensor G, hp⟩ : Matrix _ _ ℂ)
            = (φ ⟨(A.parallel F).homTensor G,
                homTensor_mem_partialCoherentAlgebra_of_inLasserre G
                  (.parallelAtomic hA hF)⟩ : Matrix _ _ ℂ) :=
                congrArg (fun Z : partialCoherentAlgebra t G ↦
                  (φ Z : Matrix (Fin t → W) (Fin t → W) ℂ)) (Subtype.ext hpar)
          _ = (A.parallel F).homTensor H := hmap _ (.parallelAtomic hA hF)
          _ = A.homTensor H ⊙ F.homTensor H := BilabelledGraph.homTensor_parallel A F H
          _ = A.homTensor H ⊙ (φ ⟨F.homTensor G, _⟩ : Matrix _ _ ℂ) := by
              rw [hmap F hF]
      | zero =>
        have h0 : (⟨(0 : Matrix _ _ ℂ), (partialCoherentAlgebra t G).zero_mem⟩ :
            partialCoherentAlgebra t G) = 0 := rfl
        rw [show (⟨A.homTensor G ⊙ 0, hp⟩ : partialCoherentAlgebra t G) = 0 from
          Subtype.ext (Matrix.hadamard_zero _), h0, map_zero]
        simp [Matrix.hadamard_zero]
      | add X₁ X₂ hX₁ hX₂ ih₁ ih₂ =>
        change X₁ ∈ tensorSpan t (InLasserre t) G at hX₁
        change X₂ ∈ tensorSpan t (InLasserre t) G at hX₂
        have hp1 : A.homTensor G ⊙ X₁ ∈ partialCoherentAlgebra t G :=
          atomic_hadamard_mem_partialCoherentAlgebra t G hA
            ((mem_partialCoherentAlgebra_iff_mem_span_lasserre t G X₁).mpr hX₁)
        have hp2 : A.homTensor G ⊙ X₂ ∈ partialCoherentAlgebra t G :=
          atomic_hadamard_mem_partialCoherentAlgebra t G hA
            ((mem_partialCoherentAlgebra_iff_mem_span_lasserre t G X₂).mpr hX₂)
        have hsplit : (⟨A.homTensor G ⊙ (X₁ + X₂), hp⟩ : partialCoherentAlgebra t G) =
            ⟨A.homTensor G ⊙ X₁, hp1⟩ + ⟨A.homTensor G ⊙ X₂, hp2⟩ :=
          Subtype.ext (Matrix.hadamard_add _ _ _)
        have haddX : (⟨X₁ + X₂, (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G _).mpr
            (Submodule.add_mem _ hX₁ hX₂)⟩ : partialCoherentAlgebra t G) =
            ⟨X₁, (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G _).mpr hX₁⟩ +
            ⟨X₂, (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G _).mpr hX₂⟩ := rfl
        rw [hsplit, map_add, haddX, map_add]
        change (φ ⟨A.homTensor G ⊙ X₁, hp1⟩).1 + (φ ⟨A.homTensor G ⊙ X₂, hp2⟩).1 =
          A.homTensor H ⊙ ((φ ⟨X₁, (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G X₁).mpr
            hX₁⟩).1 + (φ ⟨X₂, (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G X₂).mpr
            hX₂⟩).1)
        rw [Matrix.hadamard_add, ih₁ hp1, ih₂ hp2]
      | smul c X hX ih =>
        change X ∈ tensorSpan t (InLasserre t) G at hX
        have hp1 : A.homTensor G ⊙ X ∈ partialCoherentAlgebra t G :=
          atomic_hadamard_mem_partialCoherentAlgebra t G hA
            ((mem_partialCoherentAlgebra_iff_mem_span_lasserre t G X).mpr hX)
        have hsplit : (⟨A.homTensor G ⊙ (c • X), hp⟩ : partialCoherentAlgebra t G) =
            c • ⟨A.homTensor G ⊙ X, hp1⟩ :=
          Subtype.ext (Matrix.hadamard_smul _ _ _)
        have hsmulX : (⟨c • X, (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G _).mpr
            (Submodule.smul_mem _ c hX)⟩ : partialCoherentAlgebra t G) =
            c • ⟨X, (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G _).mpr hX⟩ := rfl
        rw [hsplit, map_smul, hsmulX, map_smul]
        change c • (φ ⟨A.homTensor G ⊙ X, hp1⟩).1 =
          A.homTensor H ⊙ (c • (φ ⟨X,
            (mem_partialCoherentAlgebra_iff_mem_span_lasserre t G X).mpr hX⟩).1)
        rw [Matrix.hadamard_smul, ih hp1]
    exact hhad_gen M.1 hM (atomic_hadamard_mem_partialCoherentAlgebra t G hA M.2)
  · rintro ⟨φ, hφ⟩ F hF
    have hmap : ∀ {B : BilabelledGraph t t} (hB : InLasserre t B),
        (φ ⟨B.homTensor G, homTensor_mem_partialCoherentAlgebra_of_inLasserre G hB⟩ :
          Matrix (Fin t → W) (Fin t → W) ℂ) = B.homTensor H := by
      intro B hB
      induction hB with
      | atomic hA => exact hφ.map_atomic _ hA
      | @series B₁ B₂ h1 h2 ih1 ih2 =>
        have hser : (⟨(B₁.series B₂).homTensor G,
            homTensor_mem_partialCoherentAlgebra_of_inLasserre G (.series h1 h2)⟩ :
              partialCoherentAlgebra t G) =
            ⟨B₁.homTensor G, homTensor_mem_partialCoherentAlgebra_of_inLasserre G h1⟩ *
            ⟨B₂.homTensor G, homTensor_mem_partialCoherentAlgebra_of_inLasserre G h2⟩ :=
          Subtype.ext (BilabelledGraph.homTensor_series B₁ B₂ G)
        rw [hser, map_mul]
        change (φ ⟨B₁.homTensor G,
            homTensor_mem_partialCoherentAlgebra_of_inLasserre G h1⟩).1 *
          (φ ⟨B₂.homTensor G,
            homTensor_mem_partialCoherentAlgebra_of_inLasserre G h2⟩).1 = _
        rw [ih1, ih2, BilabelledGraph.homTensor_series]
      | @parallelAtomic A B hA hB ih =>
        have hpar : (⟨(A.parallel B).homTensor G,
            homTensor_mem_partialCoherentAlgebra_of_inLasserre G (.parallelAtomic hA hB)⟩ :
              partialCoherentAlgebra t G) =
            ⟨A.homTensor G ⊙ B.homTensor G, atomic_hadamard_mem_partialCoherentAlgebra t G hA
              (homTensor_mem_partialCoherentAlgebra_of_inLasserre G hB)⟩ :=
          Subtype.ext (BilabelledGraph.homTensor_parallel A B G)
        rw [hpar, hφ.map_atomic_hadamard A hA
          ⟨B.homTensor G, homTensor_mem_partialCoherentAlgebra_of_inLasserre G hB⟩,
          ih, BilabelledGraph.homTensor_parallel]
      | @permAct σ B hB ih =>
        have hp : (⟨(B.permAct σ).homTensor G,
            homTensor_mem_partialCoherentAlgebra_of_inLasserre G (.permAct σ hB)⟩ :
              partialCoherentAlgebra t G) =
            ⟨permActMatrix σ (B.homTensor G), permAct_mem_partialCoherentAlgebra t G σ
              (homTensor_mem_partialCoherentAlgebra_of_inLasserre G hB)⟩ :=
          Subtype.ext (BilabelledGraph.homTensor_permAct σ B G)
        rw [hp, hφ.map_permAct σ
          ⟨B.homTensor G, homTensor_mem_partialCoherentAlgebra_of_inLasserre G hB⟩,
          ih, BilabelledGraph.homTensor_permAct]
      | @iso B B' e hB ih =>
        have hiso : (⟨B'.homTensor G,
            homTensor_mem_partialCoherentAlgebra_of_inLasserre G (.iso e hB)⟩ :
              partialCoherentAlgebra t G) =
            ⟨B.homTensor G, homTensor_mem_partialCoherentAlgebra_of_inLasserre G hB⟩ :=
          Subtype.ext (e.homTensor_eq G).symm
        rw [hiso, ih, e.homTensor_eq H]
    let J_G : partialCoherentAlgebra t G :=
      ⟨allOnes (Fin t → V), allOnes_mem_partialCoherentAlgebra t G⟩
    let X : partialCoherentAlgebra t G :=
      ⟨F.homTensor G, homTensor_mem_partialCoherentAlgebra_of_inLasserre G hF⟩
    have htr := partialTEquiv_trace_preserving hφ (X * J_G)
    change ((φ (X * J_G) : Matrix (Fin t → W) (Fin t → W) ℂ)).trace =
      (X.1 * J_G.1).trace at htr
    rw [map_mul] at htr
    change ((φ X).1 * (φ J_G).1).trace = (F.homTensor G * allOnes (Fin t → V)).trace at htr
    rw [hmap hF, hφ.map_allOnes, trace_mul_allOnes, trace_mul_allOnes,
      BilabelledGraph.homTensor_soe, BilabelledGraph.homTensor_soe] at htr
    exact Nat.cast_inj (R := ℂ).mp htr.symm

/-- Simple-graph variant of `thm:hi-l`: two finite simple graphs `G` and `H` are homomorphism
indistinguishable over `UnderlyingSimple (InLasserre t)` if and only if they are partially
$t$-equivalent. -/
theorem homIndistSimple_inLasserre_iff_partiallyTEquivalent {t : ℕ} {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    HomIndistSimple (UnderlyingSimple (InLasserre t)) G H ↔ PartiallyTEquivalent t G H :=
  (homIndistSimple_underlyingSimple_iff (InLasserre t) G H).trans
    (homIndistBilabelled_inLasserre_iff_partiallyTEquivalent G H)

/-- Theorem `thm:hi-l-pos`: two finite simple graphs `G` and `H` are homomorphism indistinguishable
over $\mathcal{L}_t^+$ if and only if they are $t$-equivalent. -/
theorem homIndistBilabelled_inLasserrePlus_iff_tEquivalent {t : ℕ} {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    HomIndistBilabelled (InLasserrePlus t) G H ↔ TEquivalent t G H := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  rw [tEquivalent_iff_exists]
  constructor
  · intro hInd
    obtain ⟨φ₀, -, hφ₀⟩ := (homIndistBilabelled_iff_exists_sumPreserving_linearEquiv
      (innerProductCompatible_inLasserrePlus t) (.atomic (isAtomic_atomicJ t)) G H).mp hInd
    obtain ⟨φ, hmap, hperm⟩ := starAlgEquivOfTensorSpan
      (fun _ _ ↦ InLasserrePlus.series) InLasserrePlus.permAct (fun _ ↦ InLasserrePlus.swap)
      G H (coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G))
      (coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H))
      (fun M ↦ by
        rw [mem_coherentAlgebraStarSubalgebra]
        exact mem_adjacencyCoherentAlgebra_iff_mem_span_lasserrePlus t G M)
      (fun N ↦ by
        rw [mem_coherentAlgebraStarSubalgebra]
        exact mem_adjacencyCoherentAlgebra_iff_mem_span_lasserrePlus t H N)
      φ₀ hφ₀
    refine ⟨φ, ⟨fun A hA ↦ hmap A (.atomic hA), fun M N ↦ ?_,
      fun σ M ↦ hperm σ M (permAct_mem_adjacencyCoherentAlgebra t G σ M.2)⟩⟩
    have hAG : ∀ X, X ∈ coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ↔
        X ∈ tensorSpan t (InLasserrePlus t) G := fun X ↦ by
      rw [mem_coherentAlgebraStarSubalgebra]
      exact mem_adjacencyCoherentAlgebra_iff_mem_span_lasserrePlus t G X
    have hM : M.1 ∈ tensorSpan t (InLasserrePlus t) G := (hAG M.1).mp M.2
    have hN : N.1 ∈ tensorSpan t (InLasserrePlus t) G := (hAG N.1).mp N.2
    have hhad_gen : ∀ X (hX : X ∈ tensorSpan t (InLasserrePlus t) G)
        Y (hY : Y ∈ tensorSpan t (InLasserrePlus t) G)
        (hp : X ⊙ Y ∈ coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)),
        (φ ⟨X ⊙ Y, hp⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) =
          (φ ⟨X, (hAG X).mpr hX⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) ⊙
            (φ ⟨Y, (hAG Y).mpr hY⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) := by
      intro X hX Y hY hp
      induction hX using Submodule.span_induction generalizing Y with
      | mem _ hx =>
        obtain ⟨F₁, hF₁, rfl⟩ := hx
        induction hY using Submodule.span_induction with
        | mem _ hy =>
          obtain ⟨F₂, hF₂, rfl⟩ := hy
          have hpar : F₁.homTensor G ⊙ F₂.homTensor G = (F₁.parallel F₂).homTensor G :=
            (BilabelledGraph.homTensor_parallel F₁ F₂ G).symm
          calc (φ ⟨F₁.homTensor G ⊙ F₂.homTensor G, hp⟩ : Matrix _ _ ℂ)
              = (φ ⟨(F₁.parallel F₂).homTensor G,
                  homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G
                    (.parallel hF₁ hF₂)⟩ : Matrix _ _ ℂ) :=
                  congrArg (fun Z : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ↦
                    (φ Z : Matrix (Fin t → W) (Fin t → W) ℂ)) (Subtype.ext hpar)
            _ = (F₁.parallel F₂).homTensor H := hmap _ (.parallel hF₁ hF₂)
            _ = F₁.homTensor H ⊙ F₂.homTensor H := BilabelledGraph.homTensor_parallel F₁ F₂ H
            _ = (φ ⟨F₁.homTensor G, _⟩ : Matrix _ _ ℂ) ⊙
                (φ ⟨F₂.homTensor G, _⟩ : Matrix _ _ ℂ) := by rw [hmap F₁ hF₁, hmap F₂ hF₂]
        | zero =>
          have h0 : (⟨(0 : Matrix _ _ ℂ),
              (coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)).zero_mem⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) = 0 := rfl
          rw [show (⟨F₁.homTensor G ⊙ 0, hp⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) = 0 from
            Subtype.ext (Matrix.hadamard_zero _), h0, map_zero]
          simp [Matrix.hadamard_zero]
        | add Y₁ Y₂ hY₁ hY₂ ih₁ ih₂ =>
          change Y₁ ∈ tensorSpan t (InLasserrePlus t) G at hY₁
          change Y₂ ∈ tensorSpan t (InLasserrePlus t) G at hY₂
          have hp1 : F₁.homTensor G ⊙ Y₁ ∈
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) :=
            (adjacencyCoherentAlgebra t G).hadamard_mem
              ((hAG _).mpr (homTensor_mem_tensorSpan G hF₁)) ((hAG _).mpr hY₁)
          have hp2 : F₁.homTensor G ⊙ Y₂ ∈
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) :=
            (adjacencyCoherentAlgebra t G).hadamard_mem
              ((hAG _).mpr (homTensor_mem_tensorSpan G hF₁)) ((hAG _).mpr hY₂)
          have hsplit : (⟨F₁.homTensor G ⊙ (Y₁ + Y₂), hp⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
              ⟨F₁.homTensor G ⊙ Y₁, hp1⟩ + ⟨F₁.homTensor G ⊙ Y₂, hp2⟩ :=
            Subtype.ext (Matrix.hadamard_add _ _ _)
          have haddY : (⟨Y₁ + Y₂, (hAG _).mpr (Submodule.add_mem _ hY₁ hY₂)⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
              ⟨Y₁, (hAG _).mpr hY₁⟩ + ⟨Y₂, (hAG _).mpr hY₂⟩ := rfl
          rw [hsplit, map_add, haddY, map_add]
          change (φ ⟨F₁.homTensor G ⊙ Y₁, hp1⟩).1 + (φ ⟨F₁.homTensor G ⊙ Y₂, hp2⟩).1 =
            (φ ⟨F₁.homTensor G, (hAG _).mpr (homTensor_mem_tensorSpan G hF₁)⟩).1 ⊙
              ((φ ⟨Y₁, (hAG Y₁).mpr hY₁⟩).1 + (φ ⟨Y₂, (hAG Y₂).mpr hY₂⟩).1)
          rw [Matrix.hadamard_add, ih₁ hp1, ih₂ hp2]
        | smul c Y hY ih =>
          change Y ∈ tensorSpan t (InLasserrePlus t) G at hY
          have hp1 : F₁.homTensor G ⊙ Y ∈
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) :=
            (adjacencyCoherentAlgebra t G).hadamard_mem
              ((hAG _).mpr (homTensor_mem_tensorSpan G hF₁)) ((hAG _).mpr hY)
          have hsplit : (⟨F₁.homTensor G ⊙ (c • Y), hp⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
              c • ⟨F₁.homTensor G ⊙ Y, hp1⟩ :=
            Subtype.ext (Matrix.hadamard_smul _ _ _)
          have hsmulY : (⟨c • Y, (hAG _).mpr (Submodule.smul_mem _ c hY)⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
              c • ⟨Y, (hAG _).mpr hY⟩ := rfl
          rw [hsplit, map_smul, hsmulY, map_smul]
          change c • (φ ⟨F₁.homTensor G ⊙ Y, hp1⟩).1 =
            (φ ⟨F₁.homTensor G, (hAG _).mpr (homTensor_mem_tensorSpan G hF₁)⟩).1 ⊙
              (c • (φ ⟨Y, (hAG Y).mpr hY⟩).1)
          rw [Matrix.hadamard_smul, ih hp1]
      | zero =>
        have h0 : (⟨(0 : Matrix _ _ ℂ),
            (coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)).zero_mem⟩ :
            coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) = 0 := rfl
        rw [show (⟨0 ⊙ Y, hp⟩ :
            coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) = 0 from
          Subtype.ext (Matrix.zero_hadamard _), h0, map_zero]
        simp [Matrix.zero_hadamard]
      | add X₁ X₂ hX₁ hX₂ ih₁ ih₂ =>
        change X₁ ∈ tensorSpan t (InLasserrePlus t) G at hX₁
        change X₂ ∈ tensorSpan t (InLasserrePlus t) G at hX₂
        have hp1 : X₁ ⊙ Y ∈ coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) :=
          (adjacencyCoherentAlgebra t G).hadamard_mem ((hAG _).mpr hX₁) ((hAG _).mpr hY)
        have hp2 : X₂ ⊙ Y ∈ coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) :=
          (adjacencyCoherentAlgebra t G).hadamard_mem ((hAG _).mpr hX₂) ((hAG _).mpr hY)
        have hsplit : (⟨(X₁ + X₂) ⊙ Y, hp⟩ :
            coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
            ⟨X₁ ⊙ Y, hp1⟩ + ⟨X₂ ⊙ Y, hp2⟩ :=
          Subtype.ext (Matrix.add_hadamard _ _ _)
        have haddX : (⟨X₁ + X₂, (hAG _).mpr (Submodule.add_mem _ hX₁ hX₂)⟩ :
            coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
            ⟨X₁, (hAG _).mpr hX₁⟩ + ⟨X₂, (hAG _).mpr hX₂⟩ := rfl
        rw [hsplit, map_add, haddX, map_add]
        change (φ ⟨X₁ ⊙ Y, hp1⟩).1 + (φ ⟨X₂ ⊙ Y, hp2⟩).1 =
          ((φ ⟨X₁, (hAG X₁).mpr hX₁⟩).1 + (φ ⟨X₂, (hAG X₂).mpr hX₂⟩).1) ⊙
            (φ ⟨Y, (hAG Y).mpr hY⟩).1
        rw [Matrix.add_hadamard, ih₁ Y hY hp1, ih₂ Y hY hp2]
      | smul c X hX ih =>
        change X ∈ tensorSpan t (InLasserrePlus t) G at hX
        have hp1 : X ⊙ Y ∈ coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) :=
          (adjacencyCoherentAlgebra t G).hadamard_mem ((hAG _).mpr hX) ((hAG _).mpr hY)
        have hsplit : (⟨(c • X) ⊙ Y, hp⟩ :
            coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
            c • ⟨X ⊙ Y, hp1⟩ :=
          Subtype.ext (Matrix.smul_hadamard _ _ _)
        have hsmulX : (⟨c • X, (hAG _).mpr (Submodule.smul_mem _ c hX)⟩ :
            coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
            c • ⟨X, (hAG _).mpr hX⟩ := rfl
        rw [hsplit, map_smul, hsmulX, map_smul]
        change c • (φ ⟨X ⊙ Y, hp1⟩).1 =
          (c • (φ ⟨X, (hAG X).mpr hX⟩).1) ⊙ (φ ⟨Y, (hAG Y).mpr hY⟩).1
        rw [Matrix.smul_hadamard, ih Y hY hp1]
    exact hhad_gen M.1 hM N.1 hN ((adjacencyCoherentAlgebra t G).hadamard_mem M.2 N.2)
  · rintro ⟨φ, hφ⟩ F hF
    have hmap : ∀ {B : BilabelledGraph t t} (hB : InLasserrePlus t B),
        (φ ⟨B.homTensor G, homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G hB⟩ :
          Matrix (Fin t → W) (Fin t → W) ℂ) = B.homTensor H := by
      intro B hB
      induction hB with
      | atomic hA => exact hφ.map_atomic _ hA
      | @series B₁ B₂ h1 h2 ih1 ih2 =>
        have hser : (⟨(B₁.series B₂).homTensor G,
            homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G (.series h1 h2)⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
            ⟨B₁.homTensor G, homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G h1⟩ *
            ⟨B₂.homTensor G, homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G h2⟩ :=
          Subtype.ext (BilabelledGraph.homTensor_series B₁ B₂ G)
        rw [hser, map_mul]
        change (φ ⟨B₁.homTensor G,
            homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G h1⟩).1 *
          (φ ⟨B₂.homTensor G,
            homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G h2⟩).1 = _
        rw [ih1, ih2, BilabelledGraph.homTensor_series]
      | @parallel B₁ B₂ h1 h2 ih1 ih2 =>
        have hpar : (⟨(B₁.parallel B₂).homTensor G,
            homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G (.parallel h1 h2)⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
            ⟨B₁.homTensor G ⊙ B₂.homTensor G,
              (mem_coherentAlgebraStarSubalgebra).mpr
                ((adjacencyCoherentAlgebra t G).hadamard_mem
                  (homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G h1)
                  (homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G h2))⟩ :=
          Subtype.ext (BilabelledGraph.homTensor_parallel B₁ B₂ G)
        rw [hpar, hφ.map_hadamard
          ⟨B₁.homTensor G, homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G h1⟩
          ⟨B₂.homTensor G, homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G h2⟩,
          ih1, ih2, BilabelledGraph.homTensor_parallel]
      | @permAct σ B hB ih =>
        have hp : (⟨(B.permAct σ).homTensor G,
            homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G (.permAct σ hB)⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
            ⟨permActMatrix σ (B.homTensor G),
              (mem_coherentAlgebraStarSubalgebra).mpr (permAct_mem_adjacencyCoherentAlgebra t G σ
                (homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G hB))⟩ :=
          Subtype.ext (BilabelledGraph.homTensor_permAct σ B G)
        rw [hp, hφ.map_permAct σ
          ⟨B.homTensor G, homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G hB⟩,
          ih, BilabelledGraph.homTensor_permAct]
      | @iso B B' e hB ih =>
        have hiso : (⟨B'.homTensor G,
            homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G (.iso e hB)⟩ :
              coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
            ⟨B.homTensor G, homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G hB⟩ :=
          Subtype.ext (e.homTensor_eq G).symm
        rw [hiso, ih, e.homTensor_eq H]
    let J_G : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) :=
      ⟨allOnes (Fin t → V), (adjacencyCoherentAlgebra t G).allOnes_mem⟩
    let X : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) :=
      ⟨F.homTensor G, homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G hF⟩
    have htr := tEquiv_trace_preserving hφ (X * J_G)
    change ((φ (X * J_G) : Matrix (Fin t → W) (Fin t → W) ℂ)).trace =
      (X.1 * J_G.1).trace at htr
    rw [map_mul] at htr
    change ((φ X).1 * (φ J_G).1).trace = (F.homTensor G * allOnes (Fin t → V)).trace at htr
    rw [hmap hF, hφ.map_allOnes, trace_mul_allOnes, trace_mul_allOnes,
      BilabelledGraph.homTensor_soe, BilabelledGraph.homTensor_soe] at htr
    exact Nat.cast_inj (R := ℂ).mp htr.symm

/-- Simple-graph variant of `thm:hi-l-pos`: two finite simple graphs `G` and `H` are homomorphism
indistinguishable over `UnderlyingSimple (InLasserrePlus t)` if and only if they are
$t$-equivalent. -/
theorem homIndistSimple_inLasserrePlus_iff_tEquivalent {t : ℕ} {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    HomIndistSimple (UnderlyingSimple (InLasserrePlus t)) G H ↔ TEquivalent t G H :=
  (homIndistSimple_underlyingSimple_iff (InLasserrePlus t) G H).trans
    (homIndistBilabelled_inLasserrePlus_iff_tEquivalent G H)

end HomIndistEquivalences

section SummaryTheorems

universe u v

/-- Theorem `thm:summary`: for `t ≥ 1` and finite simple graphs `G` and `H`, level-`t` Lasserre
feasibility, $\mathcal{S}_+$-isomorphism, existence of a level-`t` $\mathcal{S}_+$-isomorphism
map, partial $t$-equivalence, and homomorphism indistinguishability over $\mathcal{L}_t$ are all
equivalent. -/
theorem lasserreEquiv_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    List.TFAE [
      LasserreEquiv t G H,
      KIsomorphic (fun {_} _ ↦ IsSPlus) t G H,
      ∃ Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ,
        IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t G H Φ,
      PartiallyTEquivalent t G H,
      HomIndistBilabelled (InLasserre t) G H] := by
  tfae_have 1 ↔ 2 := lasserreEquiv_iff_kIsomorphic_sPlus ht G H
  tfae_have 3 ↔ 2 := exists_isKIsomorphismMap_sPlus_iff_kIsomorphic ht G H
  tfae_have 4 ↔ 3 := partiallyTEquivalent_iff_exists_isSPlusIsoMap ht G H
  tfae_have 5 ↔ 4 := homIndistBilabelled_inLasserre_iff_partiallyTEquivalent G H
  tfae_finish

/-- Simple-graph variant of `thm:summary`: equivalent characterizations of `LasserreEquiv t G H`
ending with `HomIndistSimple (UnderlyingSimple (InLasserre t)) G H`. -/
theorem lasserreEquiv_simple_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    List.TFAE [
      LasserreEquiv t G H,
      KIsomorphic (fun {_} _ ↦ IsSPlus) t G H,
      ∃ Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ,
        IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t G H Φ,
      PartiallyTEquivalent t G H,
      HomIndistSimple (UnderlyingSimple (InLasserre t)) G H] := by
  have htfae := lasserreEquiv_tfae ht G H
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 2 ↔ 3 := htfae.out 2 3
  tfae_have 3 ↔ 4 := htfae.out 3 4
  tfae_have 4 ↔ 5 := (homIndistSimple_inLasserre_iff_partiallyTEquivalent G H).symm
  tfae_finish

/-- Theorem `thm:summary-pos`: for `t ≥ 1` and finite simple graphs `G` and `H`, level-`t`
Lasserre feasibility with non-negativity constraints, $\mathcal{DNN}$-isomorphism, existence of a
level-`t` $\mathcal{DNN}$-isomorphism map, $t$-equivalence, and homomorphism indistinguishability
over $\mathcal{L}_t^+$ are all equivalent. -/
theorem lasserrePlusEquiv_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    List.TFAE [
      LasserrePlusEquiv t G H,
      KIsomorphic (fun {_} _ ↦ IsDNN) t G H,
      ∃ Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ,
        IsKIsomorphismMap (fun {_} _ ↦ IsDNN) t G H Φ,
      TEquivalent t G H,
      HomIndistBilabelled (InLasserrePlus t) G H] := by
  tfae_have 1 ↔ 2 := lasserrePlusEquiv_iff_kIsomorphic_dnn ht G H
  tfae_have 3 ↔ 2 := exists_isKIsomorphismMap_dnn_iff_kIsomorphic ht G H
  tfae_have 4 ↔ 3 := tEquivalent_iff_exists_isDNNIsoMap ht G H
  tfae_have 5 ↔ 4 := homIndistBilabelled_inLasserrePlus_iff_tEquivalent G H
  tfae_finish

/-- Simple-graph variant of `thm:summary-pos`: equivalent characterizations of
`LasserrePlusEquiv t G H` ending with
`HomIndistSimple (UnderlyingSimple (InLasserrePlus t)) G H`. -/
theorem lasserrePlusEquiv_simple_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    List.TFAE [
      LasserrePlusEquiv t G H,
      KIsomorphic (fun {_} _ ↦ IsDNN) t G H,
      ∃ Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ,
        IsKIsomorphismMap (fun {_} _ ↦ IsDNN) t G H Φ,
      TEquivalent t G H,
      HomIndistSimple (UnderlyingSimple (InLasserrePlus t)) G H] := by
  have htfae := lasserrePlusEquiv_tfae ht G H
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 2 ↔ 3 := htfae.out 2 3
  tfae_have 3 ↔ 4 := htfae.out 3 4
  tfae_have 4 ↔ 5 := (homIndistSimple_inLasserrePlus_iff_tEquivalent G H).symm
  tfae_finish

private lemma isPartialIso_map_iff {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) (I : Finset (V₁ × W₁)) :
    IsPartialIso G₂ H₂ (I.map (e₁.toEquiv.prodCongr e₂.toEquiv).toEmbedding) ↔
      IsPartialIso G₁ H₁ I := by
  simp only [isPartialIso_iff, Finset.mem_map, Equiv.toEmbedding_apply,
    Equiv.prodCongr_apply, forall_exists_index, and_imp]
  constructor
  · intro h p hp q hq
    have hpq := h (e₁ p.1, e₂ p.2) p hp rfl (e₁ q.1, e₂ q.2) q hq rfl
    exact ⟨by simpa [e₁.toEquiv.apply_eq_iff_eq, e₂.toEquiv.apply_eq_iff_eq] using hpq.1,
      by simpa [e₁.map_rel_iff, e₂.map_rel_iff] using hpq.2⟩
  · intro h _ p hp rfl _ q hq rfl
    have hpq := h p hp q hq
    exact ⟨by simpa [e₁.toEquiv.apply_eq_iff_eq, e₂.toEquiv.apply_eq_iff_eq] using hpq.1,
      by simpa [e₁.map_rel_iff, e₂.map_rel_iff] using hpq.2⟩

private noncomputable def lasserreSolOfIso {t : ℕ} {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) (y : LasserreSol t G₂ H₂) : LasserreSol t G₁ H₁ where
  val I := y.val (I.map (e₁.toEquiv.prodCongr e₂.toEquiv).toEmbedding)
  psd := by
    let e := (e₁.toEquiv.prodCongr e₂.toEquiv).toEmbedding
    let f : {I : Finset (V₁ × W₁) // I.card ≤ t} → {J : Finset (V₂ × W₂) // J.card ≤ t} :=
      fun I ↦ ⟨I.1.map e, (Finset.card_map e).symm ▸ I.2⟩
    have hsub : (Matrix.of fun I J : {I : Finset (V₁ × W₁) // I.card ≤ t} ↦
        y.val ((I.1 ∪ J.1).map e)) =
        (Matrix.of fun I J : {J : Finset (V₂ × W₂) // J.card ≤ t} ↦
          y.val (I.1 ∪ J.1)).submatrix f f := by
      ext I J
      simp [f, Finset.map_union]
    rw [hsub]
    exact y.psd.submatrix f
  rowSum I hI g := by
    let e := (e₁.toEquiv.prodCongr e₂.toEquiv).toEmbedding
    have h1 := y.rowSum (I.map e) ((Finset.card_map e).symm ▸ hI) (e₁ g)
    rw [← h1]
    refine Fintype.sum_equiv e₂.toEquiv _ _ fun h ↦ ?_
    rw [Finset.map_insert]
    rfl
  colSum I hI h := by
    let e := (e₁.toEquiv.prodCongr e₂.toEquiv).toEmbedding
    have h1 := y.colSum (I.map e) ((Finset.card_map e).symm ▸ hI) (e₂ h)
    rw [← h1]
    refine Fintype.sum_equiv e₁.toEquiv _ _ fun g ↦ ?_
    rw [Finset.map_insert]
    rfl
  partialIso I hI hnot :=
    y.partialIso _ ((Finset.card_map _).symm ▸ hI) ((isPartialIso_map_iff e₁ e₂ I).not.mpr hnot)
  empty_eq_one := by simpa using y.empty_eq_one

private lemma lasserreEquiv_iso {t : ℕ} {V₁ V₂ W₁ W₂ : Type*} [Finite V₁] [Finite V₂]
    [Finite W₁] [Finite W₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    LasserreEquiv t G₁ H₁ ↔ LasserreEquiv t G₂ H₂ := by
  let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂
  let _ := Fintype.ofFinite W₁; let _ := Fintype.ofFinite W₂
  let _ := Classical.decEq V₁; let _ := Classical.decEq V₂
  let _ := Classical.decEq W₁; let _ := Classical.decEq W₂
  rw [lasserreEquiv_def, lasserreEquiv_def]
  exact ⟨fun ⟨y⟩ ↦ ⟨lasserreSolOfIso e₁.symm e₂.symm y⟩, fun ⟨y⟩ ↦ ⟨lasserreSolOfIso e₁ e₂ y⟩⟩

private lemma lasserrePlusEquiv_iso {t : ℕ} {V₁ V₂ W₁ W₂ : Type*} [Finite V₁] [Finite V₂]
    [Finite W₁] [Finite W₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    LasserrePlusEquiv t G₁ H₁ ↔ LasserrePlusEquiv t G₂ H₂ := by
  let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂
  let _ := Fintype.ofFinite W₁; let _ := Fintype.ofFinite W₂
  let _ := Classical.decEq V₁; let _ := Classical.decEq V₂
  let _ := Classical.decEq W₁; let _ := Classical.decEq W₂
  rw [lasserrePlusEquiv_def, lasserrePlusEquiv_def]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨lasserreSolOfIso e₁.symm e₂.symm y, fun I hI ↦
      hy _ ((Finset.card_map _).symm ▸ hI)⟩,
    fun ⟨y, hy⟩ ↦ ⟨lasserreSolOfIso e₁ e₂ y, fun I hI ↦
      hy _ ((Finset.card_map _).symm ▸ hI)⟩⟩

private lemma loopGraph_homCount_iso {V W U : Type*} {F : LoopGraph U}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    F.homCount G₁ = F.homCount G₂ := by
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨fun u ↦ e (f u), fun hab ↦ (e.map_rel_iff).mpr (f.map_adj hab)⟩
      invFun := fun g ↦ ⟨fun u ↦ e.symm (g u), fun hab ↦
        (e.symm.map_rel_iff).mpr (g.map_adj hab)⟩
      left_inv := fun f ↦ by ext u; exact e.symm_apply_apply (f u)
      right_inv := fun g ↦ by ext u; exact e.apply_symm_apply (g u) }

private lemma homIndistBilabelled_iso {t : ℕ} {S : BilabelledGraph t t → Prop}
    {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    HomIndistBilabelled S G₁ H₁ ↔ HomIndistBilabelled S G₂ H₂ :=
  ⟨fun h F hF ↦ (loopGraph_homCount_iso e₁).symm.trans
      ((h F hF).trans (loopGraph_homCount_iso e₂)),
   fun h F hF ↦ (loopGraph_homCount_iso e₁).trans
      ((h F hF).trans (loopGraph_homCount_iso e₂).symm)⟩

/-- Universe-polymorphic equivalence between level-`t` Lasserre feasibility and homomorphism
indistinguishability over $\mathcal{L}_t$ for `t ≥ 1`. -/
theorem lasserreEquiv_iff_homIndistBilabelled_inLasserre {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserreEquiv t G H ↔ HomIndistBilabelled (InLasserre t) G H := by
  let G' := SimpleGraph.comap (ULift.down : ULift.{v, u} V → V) G
  let H' := SimpleGraph.comap (ULift.down : ULift.{u, v} W → W) H
  let eG : G' ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
  let eH : H' ≃g H := ⟨Equiv.ulift, Iff.rfl⟩
  have h1 : LasserreEquiv t G' H' ↔ PartiallyTEquivalent t G' H' :=
    (lasserreEquiv_iff_kIsomorphic_sPlus ht G' H').trans
      (partiallyTEquivalent_iff_kIsomorphic_sPlus ht G' H').symm
  have h2 : LasserreEquiv t G' H' ↔ HomIndistBilabelled (InLasserre t) G' H' :=
    h1.trans (homIndistBilabelled_inLasserre_iff_partiallyTEquivalent G' H').symm
  exact (lasserreEquiv_iso eG eH).symm.trans (h2.trans (homIndistBilabelled_iso eG eH))

/-- Universe-polymorphic equivalence between level-`t` Lasserre feasibility and homomorphism
indistinguishability over `UnderlyingSimple (InLasserre t)` for `t ≥ 1`. -/
theorem lasserreEquiv_iff_homIndistSimple_inLasserre {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserreEquiv t G H ↔ HomIndistSimple (UnderlyingSimple (InLasserre t)) G H :=
  (lasserreEquiv_iff_homIndistBilabelled_inLasserre ht G H).trans
    (homIndistSimple_underlyingSimple_iff (InLasserre t) G H).symm

/-- Universe-polymorphic equivalence between level-`t` Lasserre feasibility with non-negativity
constraints and homomorphism indistinguishability over $\mathcal{L}_t^+$ for `t ≥ 1`. -/
theorem lasserrePlusEquiv_iff_homIndistBilabelled_inLasserrePlus {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserrePlusEquiv t G H ↔ HomIndistBilabelled (InLasserrePlus t) G H := by
  let G' := SimpleGraph.comap (ULift.down : ULift.{v, u} V → V) G
  let H' := SimpleGraph.comap (ULift.down : ULift.{u, v} W → W) H
  let eG : G' ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
  let eH : H' ≃g H := ⟨Equiv.ulift, Iff.rfl⟩
  have h1 : LasserrePlusEquiv t G' H' ↔ TEquivalent t G' H' :=
    (lasserrePlusEquiv_iff_kIsomorphic_dnn ht G' H').trans
      (tEquivalent_iff_kIsomorphic_dnn ht G' H').symm
  have h2 : LasserrePlusEquiv t G' H' ↔ HomIndistBilabelled (InLasserrePlus t) G' H' :=
    h1.trans (homIndistBilabelled_inLasserrePlus_iff_tEquivalent G' H').symm
  exact (lasserrePlusEquiv_iso eG eH).symm.trans (h2.trans (homIndistBilabelled_iso eG eH))

/-- Universe-polymorphic equivalence between level-`t` Lasserre feasibility with non-negativity
constraints and homomorphism indistinguishability over `UnderlyingSimple (InLasserrePlus t)` for
`t ≥ 1`. -/
theorem lasserrePlusEquiv_iff_homIndistSimple_inLasserrePlus {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserrePlusEquiv t G H ↔ HomIndistSimple (UnderlyingSimple (InLasserrePlus t)) G H :=
  (lasserrePlusEquiv_iff_homIndistBilabelled_inLasserrePlus ht G H).trans
    (homIndistSimple_underlyingSimple_iff (InLasserrePlus t) G H).symm

end SummaryTheorems

end Papers.arxiv_2302_10538
