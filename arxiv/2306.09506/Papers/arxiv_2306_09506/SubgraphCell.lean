module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich,
   Maximilian Katzmann, Janosch Ruff, Ziena Zeif, "On the Giant Component of Geometric
   Inhomogeneous Random Graphs", arXiv:2306.09506, https://arxiv.org/abs/2306.09506. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09506.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2306_09506.PoissonThinning

/-!
# Induced Subgraph in a Cell Is a GIRG (Folklore Lemma, `arXiv:2306.09506`)

This module formalizes the folklore lemma in Section 3.3 (`sec:giant-lower`, lines 832–837) and
its coupling proof in Appendix A (`sec:proof-that-subgraph-is-girg`, lines 1086–1150) of
Bläsius, Friedrich, Katzmann, Ruff, and Zeif, *On the Giant Component of Geometric Inhomogeneous
Random Graphs* (`arXiv:2306.09506`).

## Main results

* `Papers.arxiv_2306_09506.measurable_inducedSubgraphOnSet`: measurability of the induced
  subgraph on a measurable region $S \subseteq \mathbb{R}^d$.
* `Papers.arxiv_2306_09506.lemma_subgraph_in_cell_is_girg`: for any GIRG
  $H \sim \mathcal{G}(n, \mathbb{B}^d, \tau, \lambda, T)$ ($T \in [0, 1)$, including both the
  threshold $T = 0$ and temperate $T \in (0, 1)$ variants) and any cell $C \subseteq \mathbb{B}^d$
  of side length $\Delta = (f(n) / n)^{1/d}$, the induced subgraph on vertices in $C$ has exact
  distribution $\mathcal{G}(f(n), \mathbb{B}^d, \tau, \lambda, T)$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_09506

/-! ### Edge-variable reindexing invariance -/

/-- Extend an order embedding `Fin k ↪o Fin N` to an injective map `ℕ → ℕ`. -/
private def extendEmbToNat {k N : ℕ} (emb : Fin k ↪o Fin N) (m : ℕ) : ℕ :=
  if h : m < k then (emb ⟨m, h⟩).1 else N + m

/-- `extendEmbToNat emb` is injective on `ℕ`. -/
private theorem extendEmbToNat_injective {k N : ℕ} (emb : Fin k ↪o Fin N) :
    Function.Injective (extendEmbToNat emb) := by
  intro a b hab
  unfold extendEmbToNat at hab
  split_ifs at hab with ha hb hb
  · have hfin : emb ⟨a, ha⟩ = emb ⟨b, hb⟩ := Fin.ext hab
    exact congrArg Fin.val (emb.injective hfin)
  · have hlt : (emb ⟨a, ha⟩).1 < N := (emb ⟨a, ha⟩).2
    omega
  · have hlt : (emb ⟨b, hb⟩).1 < N := (emb ⟨b, hb⟩).2
    omega
  · omega

/-- Pulling back `edgeUniformsLaw` along `Sym2.map f` for an injective `f : ℕ → ℕ` preserves
`edgeUniformsLaw`. -/
private theorem measurePreserving_edgeUniforms_reindex {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    MeasurePreserving (fun (u : Sym2 ℕ → ℝ) (e : Sym2 ℕ) ↦ u (Sym2.map f e))
      edgeUniformsLaw edgeUniformsLaw := by
  let _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hm : Measurable (fun (u : Sym2 ℕ → ℝ) (e : Sym2 ℕ) ↦ u (Sym2.map f e)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply (Sym2.map f e)
  refine ⟨hm, ?_⟩
  rw [edgeUniformsLaw_eq_infinitePi]
  have hsym : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  have hind : iIndepFun (fun (e : Sym2 ℕ) (u : Sym2 ℕ → ℝ) ↦ u (Sym2.map f e))
      (Measure.infinitePi fun _ : Sym2 ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (iIndepFun_infinitePi (fun _ : Sym2 ℕ ↦ measurable_id)).precomp hsym
  have hlaw : ∀ e : Sym2 ℕ, HasLaw (fun u : Sym2 ℕ → ℝ ↦ u (Sym2.map f e))
      (volume.restrict (Set.Icc (0 : ℝ) 1))
      (Measure.infinitePi fun _ : Sym2 ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun e ↦ (measurePreserving_eval_infinitePi
      (fun _ : Sym2 ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) (Sym2.map f e)).hasLaw
  exact ((iIndepFun_iff_hasLaw_Pi_infinitePi hlaw hm.aemeasurable).mp hind).map_eq

/-! ### Measurability of `inducedSubgraphOnSet` -/

/-- `inducedSubgraphOnSet S n lam T` is measurable for any measurable region `S ⊆ ℝ^d`. -/
@[fun_prop]
theorem measurable_inducedSubgraphOnSet {d : ℕ} {S : Set (Fin d → ℝ)} (hS : MeasurableSet S)
    (n lam T : ℝ) :
    Measurable (inducedSubgraphOnSet S n lam T) := by
  classical
  -- Express `inducedSubgraphOnSet S` via `(filterPointList, reindexed edge uniforms)` and
  -- `mkGirgGraph` on each fixed subset `I ⊆ Fin m`.
  refine measurable_to_countable' fun G ↦ ?_
  have hunion : inducedSubgraphOnSet S n lam T ⁻¹' {G} =
      ⋃ m : ℕ, ⋃ I : Finset (Fin m),
        ({ω : PointList (VertexState d) × (Sym2 ℕ → ℝ) |
            ω.1.1 = m ∧
              (∀ i : Fin m, (if h : ω.1.1 = m then (ω.1.2 (Fin.cast h.symm i)).1 ∈ S else False) ↔
                i ∈ I)} ∩
          {ω : PointList (VertexState d) × (Sym2 ℕ → ℝ) |
            mkGirgGraph n d lam T
              (⟨I.card, fun a ↦
                  if h : ω.1.1 = m then ω.1.2 (Fin.cast h.symm ((I.orderIsoOfFin rfl) a).1)
                  else (0, 0)⟩,
                fun e ↦ ω.2 (Sym2.map (extendEmbToNat
                  ((I.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _))) e)) =
              G}) := by
    ext ⟨⟨m0, x⟩, u⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hG
      let I : Finset (Fin m0) := Finset.univ.filter fun i : Fin m0 ↦ (x i).1 ∈ S
      refine ⟨m0, I, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
      · simp [I]
      · rw [← hG]
        refine FiniteGraph.ext rfl (heq_of_eq ?_)
        ext a b
        change Fin I.card at a b
        have hemb (c : Fin I.card) :
            extendEmbToNat
              ((I.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)) c.1 =
            (filterIndexEmb (fun v : VertexState d ↦ v.1 ∈ S) ⟨m0, x⟩ c).1 := by
          simp only [extendEmbToNat, c.isLt, ↓reduceDIte]
          rfl
        change (a ≠ b ∧ girgAdj n d lam T
            (if h : m0 = m0 then x (Fin.cast h.symm ((I.orderIsoOfFin rfl) a).1) else (0, 0))
            (if h : m0 = m0 then x (Fin.cast h.symm ((I.orderIsoOfFin rfl) b).1) else (0, 0))
            (u s(extendEmbToNat
              ((I.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)) a.1,
              extendEmbToNat
              ((I.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)) b.1))) ↔
          (filterIndexEmb (fun v : VertexState d ↦ v.1 ∈ S) ⟨m0, x⟩ a ≠
            filterIndexEmb (fun v : VertexState d ↦ v.1 ∈ S) ⟨m0, x⟩ b ∧
            girgAdj n d lam T
              (x (filterIndexEmb (fun v : VertexState d ↦ v.1 ∈ S) ⟨m0, x⟩ a))
              (x (filterIndexEmb (fun v : VertexState d ↦ v.1 ∈ S) ⟨m0, x⟩ b))
              (u s((filterIndexEmb (fun v : VertexState d ↦ v.1 ∈ S) ⟨m0, x⟩ a).1,
                (filterIndexEmb (fun v : VertexState d ↦ v.1 ∈ S) ⟨m0, x⟩ b).1)))
        simp only [↓reduceDIte, Fin.cast_refl, id_eq, hemb a, hemb b]
        exact and_congr
          ((filterIndexEmb (fun v : VertexState d ↦ v.1 ∈ S) ⟨m0, x⟩).injective.ne_iff).symm
          Iff.rfl
    · rintro ⟨m, I, ⟨hm, hI⟩, hG⟩
      subst hm
      have hIf : (Finset.univ.filter fun i : Fin m0 ↦ (x i).1 ∈ S) = I := by
        ext i
        have hi := hI i
        simp only [↓reduceDIte, Fin.cast_refl, id_eq] at hi
        simpa [Finset.mem_filter] using hi
      rw [← hG]
      have hgraph : ∀ (J : Finset (Fin m0)) (hJ : J = I),
          (⟨J.card, {
            Adj := fun a b ↦
              (mkGirgGraph n d lam T (⟨m0, x⟩, u)).graph.Adj
                ((J.orderIsoOfFin rfl) a).1 ((J.orderIsoOfFin rfl) b).1
            symm := ⟨fun _ _ h ↦ (mkGirgGraph n d lam T (⟨m0, x⟩, u)).graph.symm.symm _ _ h⟩
            loopless := ⟨fun _ h ↦
              (mkGirgGraph n d lam T (⟨m0, x⟩, u)).graph.loopless.irrefl _ h⟩ }⟩ : FiniteGraph) =
          mkGirgGraph n d lam T
            (⟨I.card, fun a ↦ x ((I.orderIsoOfFin rfl) a).1⟩,
              fun e ↦ u (Sym2.map (extendEmbToNat
                ((I.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _))) e)) := by
        intro J hJ
        subst hJ
        refine FiniteGraph.ext rfl (heq_of_eq ?_)
        ext a b
        have hemb (c : Fin J.card) :
            extendEmbToNat
              ((J.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)) c.1 =
            ((J.orderIsoOfFin rfl) c).1 := by
          simp only [extendEmbToNat, c.isLt, ↓reduceDIte]
          rfl
        have hinj : Function.Injective (fun c : Fin J.card ↦ ((J.orderIsoOfFin rfl) c).1) :=
          Subtype.val_injective.comp (J.orderIsoOfFin rfl).injective
        change (((J.orderIsoOfFin rfl) a).1 ≠ ((J.orderIsoOfFin rfl) b).1 ∧
            girgAdj n d lam T (x ((J.orderIsoOfFin rfl) a).1) (x ((J.orderIsoOfFin rfl) b).1)
              (u s(((J.orderIsoOfFin rfl) a).1, ((J.orderIsoOfFin rfl) b).1))) ↔
          (a ≠ b ∧ girgAdj n d lam T (x ((J.orderIsoOfFin rfl) a).1)
            (x ((J.orderIsoOfFin rfl) b).1)
            (u s(extendEmbToNat
              ((J.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)) a.1,
              extendEmbToNat
              ((J.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)) b.1)))
        rw [hemb a, hemb b, hinj.ne_iff]
      have hfull := hgraph (Finset.univ.filter fun i : Fin m0 ↦ (x i).1 ∈ S) hIf
      have hEq : mkGirgGraph n d lam T
          (⟨I.card, fun a ↦
              if h : m0 = m0 then x (Fin.cast h.symm ((I.orderIsoOfFin rfl) a).1) else (0, 0)⟩,
            fun e ↦ u (Sym2.map (extendEmbToNat
              ((I.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _))) e)) =
          mkGirgGraph n d lam T
            (⟨I.card, fun a ↦ x ((I.orderIsoOfFin rfl) a).1⟩,
              fun e ↦ u (Sym2.map (extendEmbToNat
                ((I.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _))) e)) := by
        simp only [↓reduceDIte, Fin.cast_refl, id_eq]
      rw [hEq]
      exact hfull
  rw [hunion]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun I ↦ MeasurableSet.inter ?_ ?_
  · have hlen : Measurable fun ω : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦ ω.1.1 :=
      (measurable_from_pointList fun _ ↦ measurable_const).comp measurable_fst
    have hget (i : Fin m) :
        Measurable fun ω : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦
          if h : ω.1.1 = m then ω.1.2 (Fin.cast h.symm i) else (0, 0) := by
      have h1 : Measurable fun pts : PointList (VertexState d) ↦
          if h : pts.1 = m then pts.2 (Fin.cast h.symm i) else (0, 0) := by
        refine measurable_from_pointList fun m' ↦ ?_
        by_cases hm' : m' = m
        · subst hm'
          simpa only [↓reduceDIte, Fin.cast_refl, id_eq] using measurable_pi_apply i
        · simpa only [hm', ↓reduceDIte] using measurable_const
      exact h1.comp measurable_fst
    have hset : {ω : PointList (VertexState d) × (Sym2 ℕ → ℝ) |
        ω.1.1 = m ∧
          (∀ i : Fin m, (if h : ω.1.1 = m then (ω.1.2 (Fin.cast h.symm i)).1 ∈ S else False) ↔
            i ∈ I)} =
        {ω | ω.1.1 = m} ∩ ⋂ i : Fin m,
          if i ∈ I then
            {ω | (if h : ω.1.1 = m then ω.1.2 (Fin.cast h.symm i) else (0, 0)).1 ∈ S}
          else
            {ω | (if h : ω.1.1 = m then ω.1.2 (Fin.cast h.symm i) else (0, 0)).1 ∉ S} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      refine ⟨fun ⟨hm, hi⟩ ↦ ⟨hm, fun i ↦ ?_⟩, fun ⟨hm, hi⟩ ↦ ⟨hm, fun i ↦ ?_⟩⟩
      · have h1 := hi i
        by_cases hmem : i ∈ I
        · simp only [hmem, ↓reduceIte, Set.mem_ofPred_eq, hm, ↓reduceDIte] at h1 ⊢
          exact h1.mpr trivial
        · simp only [hmem, ↓reduceIte, Set.mem_ofPred_eq, hm, ↓reduceDIte] at h1 ⊢
          exact h1.not.mpr (by simp)
      · have h1 := hi i
        by_cases hmem : i ∈ I
        · simp only [hmem, ↓reduceIte, Set.mem_ofPred_eq, hm, ↓reduceDIte] at h1 ⊢
          exact iff_of_true h1 trivial
        · simp only [hmem, ↓reduceIte, Set.mem_ofPred_eq, hm, ↓reduceDIte] at h1 ⊢
          exact iff_of_false h1 (by simp)
    rw [hset]
    refine (hlen (measurableSet_singleton m)).inter (MeasurableSet.iInter fun i ↦ ?_)
    split_ifs
    · exact (measurable_fst.comp (hget i)) hS
    · exact ((measurable_fst.comp (hget i)) hS).compl
  · have hget (i : Fin m) :
        Measurable fun ω : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦
          if h : ω.1.1 = m then ω.1.2 (Fin.cast h.symm i) else (0, 0) := by
      have h1 : Measurable fun pts : PointList (VertexState d) ↦
          if h : pts.1 = m then pts.2 (Fin.cast h.symm i) else (0, 0) := by
        refine measurable_from_pointList fun m' ↦ ?_
        by_cases hm' : m' = m
        · subst hm'
          simpa only [↓reduceDIte, Fin.cast_refl, id_eq] using measurable_pi_apply i
        · simpa only [hm', ↓reduceDIte] using measurable_const
      exact h1.comp measurable_fst
    have hpts : Measurable fun ω : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦
        (⟨I.card, fun a ↦
          if h : ω.1.1 = m then ω.1.2 (Fin.cast h.symm ((I.orderIsoOfFin rfl) a).1)
          else (0, 0)⟩ : PointList (VertexState d)) :=
      (measurable_sigmaMk_pointList I.card).comp
        (Measurable.of_eval fun a ↦ hget ((I.orderIsoOfFin rfl) a).1)
    have hedges : Measurable fun ω : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦
        fun e : Sym2 ℕ ↦ ω.2 (Sym2.map (extendEmbToNat
          ((I.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _))) e) :=
      Measurable.of_eval fun e ↦ (measurable_pi_apply _).comp measurable_snd
    exact ((measurable_mkGirgGraph n d lam T).comp (hpts.prodMk hedges)) (measurableSet_singleton G)

/-! ### Rescaling invariance of GIRG adjacency -/

/-- Under affine cell rescaling with $\Delta = (f_n / n)^{1/d}$, the GIRG edge predicate between
nonnegative-weight vertices is preserved identically for both $T = 0$ and $T \ne 0$. -/
private theorem girgAdj_rescale_iff {d : ℕ} (hd : 0 < d) {n fn lam T : ℝ}
    (hn : 0 < n) (hfn : 0 < fn) (hlam : 0 < lam)
    (C : Cell d) (hwidth : C.width = (fn / n) ^ (1 / (d : ℝ)))
    {u v : VertexState d} (hu : 0 ≤ u.2) (hv : 0 ≤ v.2) (uEdge : ℝ) :
    girgAdj n d lam T u v uEdge ↔
      girgAdj fn d lam T (C.rescale u.1, u.2) (C.rescale v.1, v.2) uEdge := by
  have hw_pos : 0 < C.width := C.width_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hwd : C.width ^ d = fn / n := by
    rw [hwidth, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hfn hn).le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  by_cases hT : T = 0
  · subst hT
    rw [girgAdj_zero, girgAdj_zero, C.dist_rescale, div_le_iff₀ hw_pos]
    suffices hrad : thresholdRadius fn d lam u.2 v.2 * C.width = thresholdRadius n d lam u.2 v.2 by
      rw [hrad]
    rw [thresholdRadius_eq, thresholdRadius_eq, hwidth,
      ← Real.mul_rpow (div_nonneg (mul_nonneg (mul_nonneg hlam.le hu) hv) hfn.le)
        (div_pos hfn hn).le]
    congr 1
    field_simp [hfn.ne', hn.ne']
  · rw [girgAdj_of_ne_zero hT, girgAdj_of_ne_zero hT]
    suffices hprob :
        temperateEdgeProb fn d lam T (C.rescale u.1, u.2) (C.rescale v.1, v.2) =
          temperateEdgeProb n d lam T u v by
      rw [hprob]
    by_cases hdist : dist u.1 v.1 = 0
    · have hdist' : dist (C.rescale u.1) (C.rescale v.1) = 0 := by
        rw [C.dist_rescale, hdist, zero_div]
      rw [temperateEdgeProb_of_dist_zero hdist', temperateEdgeProb_of_dist_zero hdist]
    · have hdist' : dist (C.rescale u.1) (C.rescale v.1) ≠ 0 := by
        rw [C.dist_rescale]
        exact div_ne_zero hdist hw_pos.ne'
      rw [temperateEdgeProb_of_dist_ne_zero hdist', temperateEdgeProb_of_dist_ne_zero hdist,
        C.dist_rescale]
      congr 3
      rw [div_pow, hwd]
      field_simp [hfn.ne', hn.ne']

/-! ### Folklore Lemma: the induced subgraph in a cell is a GIRG -/

/-- Under `poissonListLaw r (vertexLaw d τ)` (with `1 < τ`), all vertices almost surely have
weight at least `1`. -/
theorem ae_weights_ge_one_poissonListLaw {d : ℕ} {τ : ℝ} (hτ : 1 < τ) (r : ℝ≥0) :
    ∀ᵐ pts ∂poissonListLaw r (vertexLaw d τ), ∀ i : Fin pts.1, 1 ≤ (pts.2 i).2 := by
  let _ := isProbabilityMeasure_weightMeasure hτ
  let _ := isProbabilityMeasure_vertexLaw d hτ
  rw [ae_iff]
  have hmeas : MeasurableSet {pts : PointList (VertexState d) |
      ¬∀ i : Fin pts.1, 1 ≤ (pts.2 i).2} := by
    rw [measurableSet_pointList_iff]
    intro k
    change MeasurableSet {x : Fin k → VertexState d | ¬∀ i : Fin k, 1 ≤ (x i).2}
    have heq : {x : Fin k → VertexState d | ¬∀ i : Fin k, 1 ≤ (x i).2} =
        ⋃ i : Fin k, (fun x : Fin k → VertexState d ↦ (x i).2) ⁻¹' (Set.Ici (1 : ℝ))ᶜ := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦
      (measurable_snd.comp (measurable_pi_apply i)) measurableSet_Ici.compl
  rw [poissonListLaw_apply r (vertexLaw d τ) hmeas]
  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
  have hzero : (Measure.pi fun _ : Fin k ↦ vertexLaw d τ)
      {x : Fin k → VertexState d | ¬∀ i : Fin k, 1 ≤ (x i).2} = 0 := by
    have hsub : {x : Fin k → VertexState d | ¬∀ i : Fin k, 1 ≤ (x i).2} =
        ⋃ i : Fin k,
          (fun x : Fin k → VertexState d ↦ x i) ⁻¹' (Set.univ ×ˢ (Set.Ici (1 : ℝ))ᶜ) := by
      ext x; simp
    rw [hsub]
    refine measure_iUnion_null fun i ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply i)
      (MeasurableSet.univ.prod measurableSet_Ici.compl),
      (measurePreserving_eval _ i).map_eq, vertexLaw_eq_prod, Measure.prod_prod]
    have hcomp : weightMeasure τ (Set.Ici (1 : ℝ))ᶜ = 0 := by
      rw [prob_compl_eq_one_sub measurableSet_Ici, weightMeasure_Ici hτ le_rfl]
      simp
    rw [hcomp, mul_zero]
  change poissonMeasure r {k} *
      (Measure.pi fun _ : Fin k ↦ vertexLaw d τ)
        {x : Fin k → VertexState d | ¬∀ i : Fin k, 1 ≤ (x i).2} = 0
  rw [hzero, mul_zero]

/-- **Folklore Lemma** (Section 3.3 & Appendix A, `arXiv:2306.09506`):
Let $H \sim \mathcal{G}(n, \mathbb{B}^d, \tau, \lambda, T)$ be a GIRG (threshold $T = 0$ or
temperate $T \in (0, 1)$) and let $G$ be the subgraph induced by the vertices within a cell
$C \subseteq \mathbb{B}^d$ of side length $\Delta = (f_n / n)^{1/d}$. Then
$G \sim \mathcal{G}(f_n, \mathbb{B}^d, \tau, \lambda, T)$. -/
theorem lemma_subgraph_in_cell_is_girg {d : ℕ} (hd : 0 < d) {n fn τ lam T : ℝ}
    (hn : 0 < n) (hfn : 0 < fn) (hτ : 1 < τ) (hlam : 0 < lam)
    (C : Cell d) (hwidth : C.width = (fn / n) ^ (1 / (d : ℝ))) :
    (girgSampleLaw n d τ).map (inducedSubgraphOnSet C.toSet n lam T) =
      girgGraphLaw fn d τ lam T := by
  let _ := isProbabilityMeasure_weightMeasure hτ
  let _ := isProbabilityMeasure_vertexLaw d hτ
  let _ := isProbabilityMeasure_girgSampleLaw n d hτ
  let _ := isProbabilityMeasure_girgSampleLaw fn d hτ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hwd : C.width ^ d = fn / n := by
    rw [hwidth, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hfn hn).le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [girgGraphLaw_eq_map,
    Measure.map_apply (measurable_inducedSubgraphOnSet C.measurableSet_toSet n lam T)
      (measurableSet_singleton G),
    Measure.map_apply (measurable_mkGirgGraph fn d lam T) (measurableSet_singleton G),
    girgSampleLaw_eq_prod, girgSampleLaw_eq_prod,
    Measure.prod_apply
      ((measurable_inducedSubgraphOnSet C.measurableSet_toSet n lam T) (measurableSet_singleton G)),
    Measure.prod_apply ((measurable_mkGirgGraph fn d lam T) (measurableSet_singleton G))]
  let resMap : VertexState d → VertexState d := fun v ↦ (C.rescale v.1, v.2)
  have hresMap : Measurable resMap :=
    (C.measurable_rescale.comp measurable_fst).prodMk measurable_snd
  let cellMap : PointList (VertexState d) → PointList (VertexState d) :=
    mapPointList resMap ∘ filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet)
  have hcellMap_meas : Measurable cellMap :=
    (measurable_mapPointList hresMap).comp
      (measurable_filterPointList (measurable_fst C.measurableSet_toSet))
  -- Step 1: Identify the inner `edgeUniformsLaw` integral for every `pts` with weights `≥ 1`.
  have hinner_ae :
      (fun pts : PointList (VertexState d) ↦
        edgeUniformsLaw (Prod.mk pts ⁻¹'
          (inducedSubgraphOnSet C.toSet n lam T ⁻¹' {G}))) =ᵐ[
            poissonListLaw n.toNNReal (vertexLaw d τ)]
      (fun pts : PointList (VertexState d) ↦
        edgeUniformsLaw (Prod.mk (cellMap pts) ⁻¹'
          (mkGirgGraph fn d lam T ⁻¹' {G}))) := by
    filter_upwards [ae_weights_ge_one_poissonListLaw hτ n.toNNReal] with pts hpts
    let emb := filterIndexEmb (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts
    let fNat := extendEmbToNat emb
    have hmp := measurePreserving_edgeUniforms_reindex (extendEmbToNat_injective emb)
    have hmeas_slice : MeasurableSet (Prod.mk (cellMap pts) ⁻¹' (mkGirgGraph fn d lam T ⁻¹' {G})) :=
      ((measurable_mkGirgGraph fn d lam T).comp (measurable_const.prodMk measurable_id))
        (measurableSet_singleton G)
    rw [← hmp.measure_preimage hmeas_slice.nullMeasurableSet]
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    suffices hGeq : inducedSubgraphOnSet C.toSet n lam T (pts, u) =
        mkGirgGraph fn d lam T (cellMap pts, fun e ↦ u (Sym2.map fNat e)) by
      rw [hGeq]
    refine FiniteGraph.ext rfl (heq_of_eq ?_)
    ext a b
    change Fin (filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts).1 at a b
    have hfNat (c : Fin (filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts).1) :
        fNat c.1 = (emb c).1 := by
      simp only [fNat, extendEmbToNat, c.isLt, ↓reduceDIte]
    have ha0 : 0 ≤ (pts.2 (emb a)).2 := le_trans zero_le_one (hpts (emb a))
    have hb0 : 0 ≤ (pts.2 (emb b)).2 := le_trans zero_le_one (hpts (emb b))
    change (emb a ≠ emb b ∧ girgAdj n d lam T (pts.2 (emb a)) (pts.2 (emb b))
        (u s((emb a).1, (emb b).1))) ↔
      (a ≠ b ∧ girgAdj fn d lam T (C.rescale (pts.2 (emb a)).1, (pts.2 (emb a)).2)
        (C.rescale (pts.2 (emb b)).1, (pts.2 (emb b)).2) (u s(fNat a.1, fNat b.1)))
    rw [hfNat a, hfNat b, emb.injective.ne_iff]
    exact and_congr_right fun _ ↦ girgAdj_rescale_iff hd hn hfn hlam C hwidth ha0 hb0 _
  -- Step 2: Push forward the outer `poissonListLaw` through `cellMap` via Poisson thinning.
  have hrate : n.toNNReal * (vertexLaw d τ (C.toSet ×ˢ Set.univ)).toNNReal = fn.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal n hn.le, Real.coe_toNNReal fn hfn.le,
      vertexLaw_eq_prod, Measure.prod_prod, measure_univ, mul_one, boxUniform_cell_toSet]
    have htoR : ((ENNReal.ofReal (C.width ^ d)).toNNReal : ℝ) = C.width ^ d := by
      change (ENNReal.ofReal (C.width ^ d)).toReal = C.width ^ d
      exact ENNReal.toReal_ofReal (pow_nonneg C.width_pos.le d)
    rw [htoR, hwd]
    field_simp [hn.ne']
  have hlaw_cell : (poissonListLaw n.toNNReal (vertexLaw d τ)).map cellMap =
      poissonListLaw fn.toNNReal (vertexLaw d τ) := by
    have hfilt_eq : filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) =
        filterPointList (fun v : VertexState d ↦ v ∈ C.toSet ×ˢ Set.univ) := by
      funext pts
      exact filterPointList_congr fun _ ↦ by simp
    unfold cellMap
    rw [← Measure.map_map (measurable_mapPointList hresMap)
        (measurable_filterPointList (measurable_fst C.measurableSet_toSet)),
      hfilt_eq,
      map_filterPointList_poissonListLaw n.toNNReal (vertexLaw d τ)
        (C.measurableSet_toSet.prod MeasurableSet.univ),
      hrate,
      map_mapPointList_poissonListLaw fn.toNNReal _ hresMap,
      map_rescale_condProbOr_vertexLaw hτ C]
  have hmeas_g : Measurable fun pts' : PointList (VertexState d) ↦
      edgeUniformsLaw (Prod.mk pts' ⁻¹' (mkGirgGraph fn d lam T ⁻¹' {G})) :=
    measurable_measure_prodMk_left
      ((measurable_mkGirgGraph fn d lam T) (measurableSet_singleton G))
  rw [lintegral_congr_ae hinner_ae, ← lintegral_map hmeas_g hcellMap_meas, hlaw_cell]

end Papers.arxiv_2306_09506
