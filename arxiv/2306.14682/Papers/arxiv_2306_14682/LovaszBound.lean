module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Zixiang Xu, Yixuan Zhang, "A
   new variant of the Erd\H{o}s-Gy\'{a}rf\'{a}s problem on $K_{5}$", arXiv:2306.14682 (v1),
   https://arxiv.org/abs/2306.14682. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2306_14682.Defs

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# General Upper Bound for $f(n, K_p)$ via the Lovász Local Lemma

This module formalizes Section 2 (`sec:LLL`) of Ge, Xu, and Zhang (`arXiv:2306.14682v1`),
establishing Theorem 1.4 (`thm:LLL`): for every integer $p \ge 4$ with $p \equiv 0, 1 \pmod 4$,
$$f(n, K_p) = O\left(n^{\frac{4(p-2)}{p(p-1)}}\right)$$
as $n \to \infty$.

## Main declarations

- `Papers.«arxiv-2306.14682».oddColorRamseyNumber_completeGraph_isBigO`: Theorem 1.4, proved by
  applying the symmetric Lovász Local Lemma
  (`ProbabilityTheory.exists_forall_notMem_of_symmetric_lovasz_local_lemma`) to a uniformly random
  $t$-edge-coloring of $K_n$ and bad events indexed by $p$-vertex cliques whose induced color
  classes all have even cardinality.

## Source correspondence

- `main.tex` (`arXiv:2306.14682v1`, Section 2 `sec:LLL`,
  Theorem 1.4 `thm:LLL`).
-/

public section

namespace Papers.arxiv_2306_14682

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

section LovaszBound

/-! ### Edge sets of cliques and parity-bad clique events -/

private noncomputable def cliqueEdgeFinset {n : ℕ} (S : Finset (Fin n)) :
    Finset (⊤ : SimpleGraph (Fin n)).edgeSet := by
  classical
  exact Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ ∀ v ∈ e.1, v ∈ S

private lemma mem_cliqueEdgeFinset_iff {n : ℕ} {S : Finset (Fin n)}
    {e : (⊤ : SimpleGraph (Fin n)).edgeSet} :
    e ∈ cliqueEdgeFinset S ↔ ∀ v ∈ e.1, v ∈ S := by
  classical
  simp [cliqueEdgeFinset]

private lemma card_cliqueEdgeFinset {n : ℕ} (S : Finset (Fin n)) :
    (cliqueEdgeFinset S).card = S.card.choose 2 := by
  classical
  have hbij :
      (Finset.univ : Finset (⊤ : SimpleGraph S).edgeSet).card = (cliqueEdgeFinset S).card := by
    refine Finset.card_bij
      (fun e _ ↦ (⟨e.1.map Subtype.val, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | hf u v => exact fun h ↦ he (Subtype.ext h)⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet))
      ?_ ?_ ?_
    · intro e _
      rw [mem_cliqueEdgeFinset_iff]
      rcases e with ⟨e, _⟩
      induction e using Sym2.inductionOn with
      | hf u v =>
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Subtype.property _
        · exact Subtype.property _
    · intro e₁ _ e₂ _ heq
      have hmap : e₁.1.map Subtype.val = e₂.1.map Subtype.val := congrArg Subtype.val heq
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective hmap)
    · intro e' he'
      rw [mem_cliqueEdgeFinset_iff] at he'
      rcases e' with ⟨e', hne'⟩
      induction e' using Sym2.inductionOn with
      | hf x y =>
        have hx : x ∈ S := he' x (Sym2.mem_mk_left x y)
        have hy : y ∈ S := he' y (Sym2.mem_mk_right x y)
        have huv : (⊤ : SimpleGraph S).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
          fun h ↦ hne' (congrArg Subtype.val h)
        exact ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), huv⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  rw [← hbij, Finset.card_univ, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_coe]

private noncomputable def badCliqueEvent {n t : ℕ} (S : Finset (Fin n)) :
    Set ((⊤ : SimpleGraph (Fin n)).edgeSet → Fin t) := by
  classical
  exact {ω | ∀ κ : Fin t, Even ((cliqueEdgeFinset S).filter (fun e ↦ ω e = κ)).card}

private lemma hasOddColorClassFor_of_notMem_badCliqueEvent {n p t : ℕ}
    {ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin t}
    (hω : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard p, ω ∉ badCliqueEvent S) :
    HasOddColorClassFor (⊤ : SimpleGraph (Fin p)) ω := by
  classical
  let C : TopEdgeLabeling (Fin n) (Fin t) := ω
  change HasOddColorClassFor (⊤ : SimpleGraph (Fin p)) C
  rw [hasOddColorClassFor_iff]
  intro φ hφ
  let S : Finset (Fin n) := Finset.univ.map ⟨φ, hφ⟩
  have hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard p := by
    simp [S]
  have hnot : ¬ ∀ κ : Fin t, Even ((cliqueEdgeFinset S).filter (fun e ↦ C e = κ)).card := by
    simpa [badCliqueEvent, C] using hω S hS
  push Not at hnot
  obtain ⟨κ, hκ⟩ := hnot
  refine ⟨κ, ?_⟩
  have hcount : colorClassEdgeCount (⊤ : SimpleGraph (Fin p)) C φ κ =
      ((cliqueEdgeFinset S).filter (fun e ↦ C e = κ)).card := by
    simp only [colorClassEdgeCount_def]
    refine Finset.card_bij (fun e _ ↦ φ.mapEdgeSet e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      refine ⟨?_, he⟩
      rw [mem_cliqueEdgeFinset_iff]
      rcases e with ⟨e, _⟩
      induction e using Sym2.inductionOn with
      | hf u v =>
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
        · exact Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
    · intro e₁ _ e₂ _ heq
      rcases e₁ with ⟨e₁, _⟩
      rcases e₂ with ⟨e₂, _⟩
      induction e₁ using Sym2.inductionOn with
      | hf u₁ v₁ =>
        induction e₂ using Sym2.inductionOn with
        | hf u₂ v₂ =>
          have hmap : s(φ u₁, φ v₁) = s(φ u₂, φ v₂) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at hmap
          apply Subtype.ext
          rcases hmap with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · simp [hφ hu, hφ hv]
          · simp [hφ hu, hφ hv, Sym2.eq_swap]
    · intro e' he'
      simp only [Finset.mem_filter] at he'
      rcases he' with ⟨heS, hcol⟩
      rw [mem_cliqueEdgeFinset_iff] at heS
      rcases e' with ⟨e', hne'⟩
      induction e' using Sym2.inductionOn with
      | hf x y =>
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (heS x (Sym2.mem_mk_left x y))
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (heS y (Sym2.mem_mk_right _ y))
        have huv : (⊤ : SimpleGraph (Fin p)).Adj u v := fun h ↦ hne' (congrArg φ h)
        refine ⟨⟨s(u, v), huv⟩, ?_, Subtype.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcol
  rw [hcount]
  exact hκ

private lemma badCliqueEvent_subset_biUnion {n t r : ℕ} {S : Finset (Fin n)}
    (hrt : r ≤ t) (hcard : (cliqueEdgeFinset S).card = 2 * r) :
    badCliqueEvent (t := t) S ⊆
      ⋃ I ∈ (Finset.univ : Finset (Fin t)).powersetCard r,
        {ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin t | ∀ e ∈ cliqueEdgeFinset S, ω e ∈ I} := by
  classical
  intro ω hω
  simp only [badCliqueEvent, Set.mem_ofPred_eq] at hω
  let U : Finset (Fin t) := (cliqueEdgeFinset S).image ω
  have hsum : (cliqueEdgeFinset S).card =
      ∑ κ ∈ U, ((cliqueEdgeFinset S).filter (fun e ↦ ω e = κ)).card :=
    Finset.card_eq_sum_card_image ω (cliqueEdgeFinset S)
  have htwo_le : ∀ κ ∈ U, 2 ≤ ((cliqueEdgeFinset S).filter (fun e ↦ ω e = κ)).card := by
    intro κ hκ
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hκ
    have hpos : 0 < ((cliqueEdgeFinset S).filter (fun e' ↦ ω e' = ω e)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, rfl⟩⟩
    obtain ⟨k, hk⟩ := hω (ω e)
    omega
  have hU_card : U.card ≤ r := by
    have h1 : 2 * U.card ≤ ∑ κ ∈ U, ((cliqueEdgeFinset S).filter (fun e ↦ ω e = κ)).card := by
      calc
        2 * U.card = ∑ _κ ∈ U, 2 := by simp [mul_comm]
        _ ≤ ∑ κ ∈ U, ((cliqueEdgeFinset S).filter (fun e ↦ ω e = κ)).card :=
          Finset.sum_le_sum htwo_le
    omega
  obtain ⟨I, hUI, hIr⟩ := Finset.exists_superset_card_eq hU_card (by simpa using hrt)
  refine Set.mem_iUnion₂.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIr⟩, ?_⟩
  intro e he
  exact hUI (Finset.mem_image_of_mem ω he)

/-! ### Uniform random edge coloring and bad-event probability -/

private noncomputable def uniformColorMeasure (t : ℕ) [NeZero t] : Measure (Fin t) :=
  (PMF.uniformFintype (Fin t)).toMeasure

private instance instIsProbabilityMeasureUniformColor (t : ℕ) [NeZero t] :
    IsProbabilityMeasure (uniformColorMeasure t) := by
  unfold uniformColorMeasure
  infer_instance

private noncomputable def coloringMeasure (n t : ℕ) [NeZero t] :
    Measure ((⊤ : SimpleGraph (Fin n)).edgeSet → Fin t) :=
  Measure.pi fun _ ↦ uniformColorMeasure t

private instance instIsProbabilityMeasureColoring (n t : ℕ) [NeZero t] :
    IsProbabilityMeasure (coloringMeasure n t) := by
  unfold coloringMeasure
  infer_instance

private lemma uniformColorMeasure_real_finset (t : ℕ) [NeZero t] (I : Finset (Fin t)) :
    (uniformColorMeasure t).real (I : Set (Fin t)) = (I.card : ℝ) / (t : ℝ) := by
  rw [measureReal_def, uniformColorMeasure, PMF.toMeasure_apply_finset]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv]

private lemma coloringMeasure_real_pi_finset (n t : ℕ) [NeZero t]
    (E : Finset (⊤ : SimpleGraph (Fin n)).edgeSet) (I : Finset (Fin t)) :
    (coloringMeasure n t).real
      {ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin t | ∀ e ∈ E, ω e ∈ I} =
      ((I.card : ℝ) / (t : ℝ)) ^ E.card := by
  have hset : {ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin t | ∀ e ∈ E, ω e ∈ I} =
      (E : Set (⊤ : SimpleGraph (Fin n)).edgeSet).pi fun _ ↦ (I : Set (Fin t)) := by
    ext ω
    simp
  rw [hset, measureReal_def, coloringMeasure, Measure.pi_pi_finset, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, uniformColorMeasure_real_finset, Finset.prod_const]

private lemma coloringMeasure_real_badCliqueEvent_le {n t r : ℕ} [NeZero t]
    (hrt : r ≤ t) {S : Finset (Fin n)}
    (hcard : (cliqueEdgeFinset S).card = 2 * r) :
    (coloringMeasure n t).real (badCliqueEvent S) ≤ (r : ℝ) ^ (2 * r) / (t : ℝ) ^ r := by
  classical
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne t))
  calc
    (coloringMeasure n t).real (badCliqueEvent S)
      ≤ (coloringMeasure n t).real
          (⋃ I ∈ (Finset.univ : Finset (Fin t)).powersetCard r,
            {ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin t | ∀ e ∈ cliqueEdgeFinset S, ω e ∈ I}) :=
        measureReal_mono (badCliqueEvent_subset_biUnion hrt hcard) (measure_ne_top _ _)
    _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin t)).powersetCard r,
          (coloringMeasure n t).real
            {ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin t | ∀ e ∈ cliqueEdgeFinset S, ω e ∈ I} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ I ∈ (Finset.univ : Finset (Fin t)).powersetCard r,
          ((I.card : ℝ) / (t : ℝ)) ^ (2 * r) := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [coloringMeasure_real_pi_finset, hcard]
    _ = (t.choose r : ℝ) * ((r : ℝ) / (t : ℝ)) ^ (2 * r) := by
        have hterm : ∀ I ∈ (Finset.univ : Finset (Fin t)).powersetCard r,
            ((I.card : ℝ) / (t : ℝ)) ^ (2 * r) = ((r : ℝ) / (t : ℝ)) ^ (2 * r) := by
          intro I hI
          rw [(Finset.mem_powersetCard.mp hI).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (t : ℝ) ^ r * ((r : ℝ) / (t : ℝ)) ^ (2 * r) := by
        gcongr
        exact_mod_cast Nat.choose_le_pow t r
    _ = (r : ℝ) ^ (2 * r) / (t : ℝ) ^ r := by
        have h2r : 2 * r = r + r := by omega
        rw [div_pow, h2r, pow_add]
        field_simp
        ring

/-! ### Event dependency digraph and out-degree bound -/

private def cliqueOverlapDigraph (n : ℕ) : Digraph (Finset (Fin n)) where
  Adj S₁ S₂ := 2 ≤ (S₁ ∩ S₂).card

private lemma isEventDependencyDigraph_cliqueOverlapDigraph (n t : ℕ) [NeZero t] :
    IsEventDependencyDigraph (cliqueOverlapDigraph n)
      (badCliqueEvent (n := n) (t := t)) (coloringMeasure n t) := by
  classical
  let Ξ : (⊤ : SimpleGraph (Fin n)).edgeSet →
      ((⊤ : SimpleGraph (Fin n)).edgeSet → Fin t) → Fin t := fun e ω ↦ ω e
  refine isEventDependencyDigraph_of_blockSigma (Ξ := Ξ) (fun e ↦ measurable_pi_apply e)
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    (fun S ↦ (cliqueEdgeFinset S : Set (⊤ : SimpleGraph (Fin n)).edgeSet)) ?_ ?_
  · intro S
    rw [badCliqueEvent, Set.ofPred_forall]
    refine @MeasurableSet.iInter _ _
      (TauCeti.Probability.blockSigma Ξ ↑(cliqueEdgeFinset S)) _ _ fun κ ↦ ?_
    let res : ((⊤ : SimpleGraph (Fin n)).edgeSet → Fin t) → (cliqueEdgeFinset S → Fin t) :=
      fun ω e ↦ Ξ e.1 ω
    have hpre : {ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin t |
        Even ((cliqueEdgeFinset S).filter (fun e ↦ ω e = κ)).card} =
        res ⁻¹' {f : cliqueEdgeFinset S → Fin t |
          Even (Finset.univ.filter (fun e : cliqueEdgeFinset S ↦ f e = κ)).card} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, res, Ξ]
      apply iff_of_eq
      congr 1
      refine Finset.card_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).1⟩) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ heq
        exact congrArg Subtype.val heq
      · intro ⟨e, heS⟩ he
        exact ⟨e, Finset.mem_filter.mpr ⟨heS, (Finset.mem_filter.mp he).2⟩, rfl⟩
    rw [hpre, TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
    exact ⟨{f : cliqueEdgeFinset S → Fin t |
      Even (Finset.univ.filter (fun e : cliqueEdgeFinset S ↦ f e = κ)).card},
      (Set.toFinite _).measurableSet, rfl⟩
  · intro S₁ S₂ _ hnd
    rw [Finset.disjoint_coe, Finset.not_disjoint_iff] at hnd
    obtain ⟨e, he₁, he₂⟩ := hnd
    rw [mem_cliqueEdgeFinset_iff] at he₁ he₂
    rcases e with ⟨e, hne⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : u ≠ v := hne
      have hsub : ({u, v} : Finset (Fin n)) ⊆ S₁ ∩ S₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxu | hxv
        · subst hxu
          exact Finset.mem_inter.mpr ⟨he₁ x (Sym2.mem_mk_left x v), he₂ x (Sym2.mem_mk_left x v)⟩
        · subst hxv
          exact Finset.mem_inter.mpr ⟨he₁ x (Sym2.mem_mk_right u x), he₂ x (Sym2.mem_mk_right u x)⟩
      calc
        2 = ({u, v} : Finset (Fin n)).card := (Finset.card_pair huv).symm
        _ ≤ (S₁ ∩ S₂).card := Finset.card_le_card hsub

private lemma card_outNeighborFinsetIn_cliqueOverlapDigraph_le {n p : ℕ}
    {S : Finset (Fin n)} (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard p) :
    ((cliqueOverlapDigraph n).outNeighborFinsetIn
      ((Finset.univ : Finset (Fin n)).powersetCard p) S).card ≤ p.choose 2 * n ^ (p - 2) := by
  classical
  let J : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard p
  let cover : Finset (Finset (Fin n)) :=
    (cliqueEdgeFinset S).biUnion fun e ↦
      ((Finset.univ \ e.1.toFinset).powersetCard (p - 2)).image fun T ↦ T ∪ e.1.toFinset
  have hsub : (cliqueOverlapDigraph n).outNeighborFinsetIn J S ⊆ cover := by
    intro S' hS'
    rw [Digraph.mem_outNeighborFinsetIn] at hS'
    rcases hS' with ⟨hS'J, _, hadj⟩
    have hS'card : S'.card = p := (Finset.mem_powersetCard.mp hS'J).2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hadj)
    rw [Finset.mem_inter] at hu hv
    let e : (⊤ : SimpleGraph (Fin n)).edgeSet := ⟨s(u, v), huv⟩
    have heS : e ∈ cliqueEdgeFinset S := by
      rw [mem_cliqueEdgeFinset_iff]
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu.1
      · exact hv.1
    have he_toFinset : e.1.toFinset = {u, v} := by
      ext x
      simp [e]
    let T : Finset (Fin n) := S' \ {u, v}
    have huv_sub : ({u, v} : Finset (Fin n)) ⊆ S' := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu | hxv
      · exact hxu ▸ hu.2
      · exact hxv ▸ hv.2
    have hT_mem : T ∈ (Finset.univ \ e.1.toFinset).powersetCard (p - 2) := by
      rw [Finset.mem_powersetCard, he_toFinset]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [T, Finset.mem_sdiff] at hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx.2⟩
      · rw [Finset.card_sdiff_of_subset huv_sub, hS'card, Finset.card_pair huv]
    refine Finset.mem_biUnion.mpr ⟨e, heS, Finset.mem_image.mpr ⟨T, hT_mem, ?_⟩⟩
    rw [he_toFinset]
    exact Finset.sdiff_union_of_subset huv_sub
  have hcover_card : cover.card ≤ p.choose 2 * n ^ (p - 2) := by
    calc
      cover.card ≤ ∑ e ∈ cliqueEdgeFinset S,
          (((Finset.univ \ e.1.toFinset).powersetCard (p - 2)).image
            fun T ↦ T ∪ e.1.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ cliqueEdgeFinset S, (n - 2).choose (p - 2) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_powersetCard]
          rcases e with ⟨e, hne⟩
          induction e using Sym2.inductionOn with
          | hf u v =>
            have hto : (s(u, v) : Sym2 (Fin n)).toFinset = {u, v} := by
              ext x
              simp
            have hsub_univ : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            rw [hto, Finset.card_sdiff_of_subset hsub_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_pair hne]
      _ = (cliqueEdgeFinset S).card * (n - 2).choose (p - 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = p.choose 2 * (n - 2).choose (p - 2) := by
          rw [card_cliqueEdgeFinset, (Finset.mem_powersetCard.mp hS).2]
      _ ≤ p.choose 2 * n ^ (p - 2) := by
          gcongr
          exact (Nat.choose_le_pow (n - 2) (p - 2)).trans (Nat.pow_le_pow_left (Nat.sub_le n 2) _)
  exact (Finset.card_le_card hsub).trans hcover_card

/-! ### Main asymptotic bound (Theorem 1.4) -/

private lemma oddColorRamseyNumber_completeGraph_le_of_parameters {n p t r : ℕ} [NeZero t]
    (hp4 : 4 ≤ p) (hrt : r ≤ t) (hchoose : p.choose 2 = 2 * r)
    (hlll : Real.exp 1 * ((r : ℝ) ^ (2 * r) / (t : ℝ) ^ r) *
      ((p.choose 2 * n ^ (p - 2) : ℕ) + 1 : ℝ) ≤ 1) :
    oddColorRamseyNumber n (⊤ : SimpleGraph (Fin p)) ≤ t := by
  let J : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard p
  have hprob : ∀ S ∈ J, (coloringMeasure n t).real (badCliqueEvent S) ≤
      (r : ℝ) ^ (2 * r) / (t : ℝ) ^ r := by
    intro S hS
    refine coloringMeasure_real_badCliqueEvent_le hrt ?_
    rw [card_cliqueEdgeFinset, (Finset.mem_powersetCard.mp hS).2, hchoose]
  have hdeg : ∀ S ∈ J,
      ((cliqueOverlapDigraph n).outNeighborFinsetIn J S).card ≤ p.choose 2 * n ^ (p - 2) :=
    fun S hS ↦ card_outNeighborFinsetIn_cliqueOverlapDigraph_le hS
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma
    (isEventDependencyDigraph_cliqueOverlapDigraph n t) hprob hdeg hlll
  have hodd : HasOddColorClassFor (⊤ : SimpleGraph (Fin p)) ω :=
    hasOddColorClassFor_of_notMem_badCliqueEvent hω
  have hH : (⊤ : SimpleGraph (Fin p)).edgeSet.Nonempty := by
    refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [Fin.ext_iff]
  simpa using oddColorRamseyNumber_le_of_exists hH (Fintype.card_fin n) hodd

/-- **Theorem 1.4 (`thm:LLL`)**: for every integer $p \ge 4$ with $p \equiv 0, 1 \pmod 4$, the
odd-color-class number of $K_p$ satisfies $f(n, K_p) = O\bigl(n^{4(p-2)/(p(p-1))}\bigr)$ as
$n \to \infty$. -/
theorem oddColorRamseyNumber_completeGraph_isBigO {p : ℕ} (hp4 : 4 ≤ p)
    (hpmod : p % 4 = 0 ∨ p % 4 = 1) :
    (fun n : ℕ ↦ (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin p)) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((4 * ((p : ℝ) - 2)) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
  have hdiv4 : 4 ∣ p * (p - 1) := by
    rcases hpmod with h0 | h1
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) (p - 1)
    · have h1' : 4 ∣ p - 1 := by omega
      exact dvd_mul_of_dvd_right h1' p
  let r : ℕ := p * (p - 1) / 4
  have h4r : 4 * r = p * (p - 1) := Nat.mul_div_cancel' hdiv4
  have hchoose : p.choose 2 = 2 * r := by
    rw [Nat.choose_two_right, ← h4r]
    omega
  have hr3 : 3 ≤ r := by
    have : 4 * 3 ≤ p * (p - 1) := Nat.mul_le_mul hp4 (by omega)
    omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let α : ℝ := (4 * ((p : ℝ) - 2)) / ((p : ℝ) * ((p : ℝ) - 1))
  have hp_real : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
  have hp_sub1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_sub2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have h4r_real : 4 * (r : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    have h4r' : ((4 * r : ℕ) : ℝ) = ((p * (p - 1) : ℕ) : ℝ) := congrArg Nat.cast h4r
    push_cast [show 1 ≤ p by omega] at h4r'
    exact h4r'
  have hr_mul_α : (r : ℝ) * α = ((p - 2 : ℕ) : ℝ) := by
    have hp_sub : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [hp_sub]
    dsimp only [α]
    rw [← h4r_real]
    field_simp
  have hα_pos : 0 < α := by
    dsimp only [α]
    positivity
  let K : ℝ := Real.exp 1 * (r : ℝ) ^ (2 * r) * ((p.choose 2 : ℝ) + 1)
  have hK_pos : 0 < K := by
    dsimp only [K]
    positivity
  let C₀ : ℝ := max (r : ℝ) (K ^ ((r : ℝ)⁻¹) + 1)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hr_pos (le_max_left _ _)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C₀ + 1, Filter.eventually_atTop.mpr ⟨p, fun n hn ↦ ?_⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ α :=
    Real.one_le_rpow (by exact_mod_cast hn1) hα_pos.le
  let t : ℕ := Nat.ceil (C₀ * (n : ℝ) ^ α)
  have hrt : r ≤ t := by
    have hceil : (r : ℝ) ≤ (t : ℝ) := by
      calc
        (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
        _ ≤ C₀ * (n : ℝ) ^ α := mul_le_mul (le_max_left _ _) h1_le_rpow zero_le_one hC₀_pos.le
        _ ≤ (t : ℝ) := Nat.le_ceil _
    exact Nat.cast_le.mp hceil
  have ht_ge : C₀ * (n : ℝ) ^ α ≤ (t : ℝ) := Nat.le_ceil _
  have ht_lt : (t : ℝ) < C₀ * (n : ℝ) ^ α + 1 := Nat.ceil_lt_add_one (by positivity)
  have hC₀_pow : K ≤ C₀ ^ r := by
    have hbase : K ^ ((r : ℝ)⁻¹) ≤ C₀ :=
      (by linarith : K ^ ((r : ℝ)⁻¹) ≤ K ^ ((r : ℝ)⁻¹) + 1).trans (le_max_right _ _)
    calc
      K = (K ^ ((r : ℝ)⁻¹)) ^ (r : ℝ) := by
        rw [← Real.rpow_mul hK_pos.le, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
      _ = (K ^ ((r : ℝ)⁻¹)) ^ r := Real.rpow_natCast _ r
      _ ≤ C₀ ^ r := pow_le_pow_left₀ (Real.rpow_nonneg hK_pos.le _) hbase r
  have hrpow_r : ((n : ℝ) ^ α) ^ r = (n : ℝ) ^ (p - 2) := by
    rw [← Real.rpow_mul_natCast hn_pos.le, mul_comm α, hr_mul_α, Real.rpow_natCast]
  have ht_pow_ge : K * (n : ℝ) ^ (p - 2) ≤ (t : ℝ) ^ r := by
    calc
      K * (n : ℝ) ^ (p - 2) ≤ C₀ ^ r * ((n : ℝ) ^ α) ^ r := by
        rw [hrpow_r]
        gcongr
      _ = (C₀ * (n : ℝ) ^ α) ^ r := (mul_pow _ _ _).symm
      _ ≤ (t : ℝ) ^ r := pow_le_pow_left₀ (by positivity) ht_ge r
  have hdeg_le : ((p.choose 2 * n ^ (p - 2) : ℕ) + 1 : ℝ) ≤
      ((p.choose 2 : ℝ) + 1) * (n : ℝ) ^ (p - 2) := by
    have h1_le_np : (1 : ℝ) ≤ (n : ℝ) ^ (p - 2) := one_le_pow₀ (by exact_mod_cast hn1)
    push_cast
    nlinarith [show (0 : ℝ) ≤ (p.choose 2 : ℝ) by positivity]
  have hlll : Real.exp 1 * ((r : ℝ) ^ (2 * r) / (t : ℝ) ^ r) *
      ((p.choose 2 * n ^ (p - 2) : ℕ) + 1 : ℝ) ≤ 1 := by
    have ht_pow_pos : (0 : ℝ) < (t : ℝ) ^ r := by positivity
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one ht_pow_pos]
    calc
      Real.exp 1 * (r : ℝ) ^ (2 * r) * ((p.choose 2 * n ^ (p - 2) : ℕ) + 1 : ℝ)
        ≤ Real.exp 1 * (r : ℝ) ^ (2 * r) * (((p.choose 2 : ℝ) + 1) * (n : ℝ) ^ (p - 2)) := by
          gcongr
      _ = K * (n : ℝ) ^ (p - 2) := by
          dsimp only [K]
          ring
      _ ≤ (t : ℝ) ^ r := ht_pow_ge
  have hramsey : oddColorRamseyNumber n (⊤ : SimpleGraph (Fin p)) ≤ t :=
    @oddColorRamseyNumber_completeGraph_le_of_parameters n p t r ⟨by omega⟩ hp4 hrt
      hchoose hlll
  have hf_nonneg : (0 : ℝ) ≤ (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin p)) : ℝ) :=
    Nat.cast_nonneg _
  have hg_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn_pos.le α
  rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hg_nonneg]
  have hf_le_t : (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin p)) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast hramsey
  linarith

end LovaszBound

end Papers.arxiv_2306_14682
