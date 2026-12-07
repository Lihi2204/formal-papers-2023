module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v2,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08123.HypergraphonCodegree

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Hypergraphon `ℓ`-Degree and Minimum Positive `ℓ`-Degree

Formalizes the exact formulas relating the `ℓ`-degree and minimum positive `ℓ`-degree of a finite
`k`-uniform hypergraph `G` on `Fin n` (`n > 0`) to those of its associated step hypergraphon
`W^G = toHypergraphon G` from Section 3 of Oleg Pikhurko,
*On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`):

1. **Step-hypergraphon `ℓ`-degree (`hypergraphonSubDegree_toHypergraphon`, eq. (10))**: for
   `0 ≤ ℓ < k` and `x ∈ [0,1]^{r([ℓ])}` with vertex indices `v j := cellIndexFin hn (x {j})`,
   `deg_{W^G}(x) = deg_G(range v) · (k - ℓ)! / n^{k - ℓ}` when `v` is injective, and `0`
   otherwise.
2. **Step-hypergraphon minimum positive `ℓ`-degree (`hypergraphonMinPosCodegree_toHypergraphon`,
   repaired eq. (12))**: `δ_ℓ^+(W^G) = δ_ℓ^+(G) · (k - ℓ)! / n^{k - ℓ}`, together with the
   counterexample `counterexample_eq_codegreeWG` to the inverted scaling factor printed in eq. (12).

## Main declarations

* `Papers.arxiv_2302_08123.hypergraphonSubDegree_toHypergraphon`
* `Papers.arxiv_2302_08123.hypergraphonMinPosCodegree_toHypergraphon`
* `Papers.arxiv_2302_08123.counterexample_eq_codegreeWG`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 3 (lines 373–392), eq. (10) and eq. (12).

## Formalization notes

* Section 3, eq. (12) (line 391): the compiled source writes
  `δ_ℓ^+(G) = ((k - ℓ)! / |V(G)|^{k - ℓ}) δ_ℓ^+(W^G)`, inverting the scaling factor relative to
  eq. (10) (line 376). The sharp repaired relation
  `δ_ℓ^+(W^G) = δ_ℓ^+(G) · (k - ℓ)! / n^{k - ℓ}` is proved in
  `hypergraphonMinPosCodegree_toHypergraphon`, and `counterexample_eq_codegreeWG` disproves the
  printed equation on `UniformHypergraph.complete 2 (Fin 2)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set TauCeti TauCeti.UniformHypergraph UniformHypergraphon
open scoped ENNReal Topology

namespace Papers.arxiv_2302_08123

section StepDegrees

private lemma prod_Icc_le_one_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1
    have hprod_le : ∏ i ∈ s, f i ≤ 1 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ha'.1, ha'.2]

/-- **Step-hypergraphon `ℓ`-degree formula (eq. (10))**: for `0 ≤ ℓ < k`,
`0 < n`, a `k`-uniform hypergraph `G` on `Fin n`, and `x ∈ [0,1]^{r([ℓ])}` with vertex indices
`v j := cellIndexFin hn (x {j})`, `deg_{W^G}(x)` equals
`deg_G(range v) · (k - ℓ)! / n^{k - ℓ}` when `v` is injective, and `0` otherwise. -/
theorem hypergraphonSubDegree_toHypergraphon {k ℓ n : ℕ} (hℓk : ℓ < k) (hn : 0 < n)
    (G : UniformHypergraph k (Fin n)) (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    let v : Fin ℓ → Fin n := fun j ↦
      cellIndexFin hn (x ⟨{j}, by simp, by have := j.isLt; simp; omega⟩)
    hypergraphonSubDegree k ℓ (toHypergraphon G) x =
      if Function.Injective v then
        (subDegree G (Finset.univ.image v) : ℝ) * ((k - ℓ).factorial : ℝ) / (n : ℝ) ^ (k - ℓ)
      else 0 := by
  classical
  intro v
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hk2 : 2 ≤ k
  · let singIdx (i : Fin k) : ProperSubIdx k := ⟨{i}, by simp; omega⟩
    have hsing_inj : Function.Injective singIdx := fun i₁ i₂ h ↦
      Finset.singleton_injective (congrArg Subtype.val h)
    let cellOf (w : Fin k → Fin n) : Set (ProperSubIdx k → ℝ) :=
      ⋂ i : Fin k, (fun y : ProperSubIdx k → ℝ ↦ cellIndexFin hn (y (singIdx i))) ⁻¹'
        ({w i} : Set (Fin n))
    have hcell_meas : ∀ w : Fin k → Fin n, MeasurableSet (cellOf w) := fun w ↦
      MeasurableSet.iInter fun i ↦
        (measurable_cellIndexFin hn).comp (measurable_pi_apply (singIdx i))
          (measurableSet_singleton _)
    have hcell_disj : Pairwise (Function.onFun Disjoint cellOf) := by
      intro w₁ w₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy1 hy2
      apply hne
      funext i
      have h1 := Set.mem_iInter.mp hy1 i
      have h2 := Set.mem_iInter.mp hy2 i
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
      rw [← h1, ← h2]
    have hcell_union : (⋃ w : Fin k → Fin n, cellOf w) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, cellOf, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun i ↦ cellIndexFin hn (y (singIdx i)), fun _ ↦ rfl⟩
    have hcell_meas_val : ∀ w : Fin k → Fin n,
        edgeCubeMeasure k (cellOf w) = ENNReal.ofReal ((1 / (n : ℝ)) ^ k) := by
      intro w
      let s : ProperSubIdx k → Set ℝ := fun S ↦
        if h : ∃ i : Fin k, singIdx i = S then
          cellIndexFin hn ⁻¹' ({w (Classical.choose h)} : Set (Fin n))
        else Set.univ
      have hpre : cellOf w = Set.univ.pi s := by
        ext y
        simp only [cellOf, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_univ_pi, s]
        constructor
        · intro hy S
          split_ifs with h
          · obtain ⟨i, rfl⟩ := h
            have hch : Classical.choose (⟨i, rfl⟩ : ∃ i', singIdx i' = singIdx i) = i :=
              hsing_inj (Classical.choose_spec (⟨i, rfl⟩ : ∃ i', singIdx i' = singIdx i))
            rw [hch]
            exact hy i
          · trivial
        · intro hy i
          have hi := hy (singIdx i)
          have hex : ∃ i', singIdx i' = singIdx i := ⟨i, rfl⟩
          simp only [hex, ↓reduceDIte] at hi
          have hch : Classical.choose hex = i := hsing_inj (Classical.choose_spec hex)
          rwa [hch] at hi
      rw [hpre, Measure.pi_pi (fun _ ↦ unitIntervalMeasure) s]
      have hprod : (∏ S : ProperSubIdx k, unitIntervalMeasure (s S)) =
          ∏ i : Fin k, unitIntervalMeasure (s (singIdx i)) := by
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image singIdx))]
        · exact Finset.prod_image fun a _ b _ h ↦ hsing_inj h
        · intro S _ hnot
          have hnot' : ¬ ∃ i, singIdx i = S := fun ⟨i, hi⟩ ↦
            hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
          simp [s, hnot']
      rw [hprod]
      have hfac : ∀ i : Fin k,
          unitIntervalMeasure (s (singIdx i)) = ENNReal.ofReal (1 / (n : ℝ)) := fun i ↦ by
        have hex : ∃ i', singIdx i' = singIdx i := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := hsing_inj (Classical.choose_spec hex)
        simp only [s, hex, ↓reduceDIte, hch]
        exact unitIntervalMeasure_preimage_cellIndexFin hn (w i)
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity)]
    let u (w : Fin k → Fin n) : Fin k → Fin n := fun i ↦
      if hi : i.1 < ℓ then v ⟨i.1, hi⟩ else w i
    have hconst_on_cell : ∀ (w : Fin k → Fin n) (y : ProperSubIdx k → ℝ),
        y ∈ cellOf w →
        (toHypergraphon G).toFun (mergeRootCoord hℓk x y) =
          if Function.Injective (u w) ∧ (Finset.univ.image (u w)) ∈ G.edges then 1 else 0 := by
      intro w y hy
      have hyw : ∀ i : Fin k, cellIndexFin hn (y (singIdx i)) = w i := fun i ↦ by
        simpa [cellOf] using Set.mem_iInter.mp hy i
      have hidx_eq : ∀ i : Fin k,
          cellIndexFin hn ((mergeRootCoord hℓk x y) (singIdx i)) = u w i := by
        intro i
        dsimp only [u]
        rw [mergeRootCoord_apply]
        by_cases hi : i.1 < ℓ
        · let j : Fin ℓ := ⟨i.1, hi⟩
          let T : BoundedSubIdx (Fin ℓ) ℓ := ⟨{j}, by simp; omega⟩
          have hT : embedRootIdx hℓk T = singIdx i := by
            apply Subtype.ext
            ext a
            simp [embedRootIdx_def, singIdx, T, j, Fin.castLE]
          have hex : ∃ T' : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T' = singIdx i := ⟨T, hT⟩
          simp only [hex, hi, ↓reduceDIte]
          have hch : Classical.choose hex = T :=
            embedRootIdx_injective hℓk ((Classical.choose_spec hex).trans hT.symm)
          rw [hch]
        · have hnot : ¬ ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T = singIdx i := by
            rintro ⟨T, hT⟩
            have hmem : i ∈ (embedRootIdx hℓk T).1 := by
              rw [hT]
              exact Finset.mem_singleton_self i
            rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
            have hval := congrArg Fin.val hj
            change j.1 = i.1 at hval
            omega
          simp only [hnot, hi, ↓reduceDIte, hyw i]
      rw [toHypergraphon_apply_two_le hk2 hn G]
      have hfun_eq : (fun i : Fin k ↦ cellIndexFin hn ((mergeRootCoord hℓk x y) (singIdx i))) =
          u w := funext hidx_eq
      rw [hfun_eq]
    rw [hypergraphonSubDegree_def]
    simp only [hℓk, ↓reduceDIte]
    have hint_all : Integrable
        (fun y : ProperSubIdx k → ℝ ↦ (toHypergraphon G).toFun (mergeRootCoord hℓk x y))
        (edgeCubeMeasure k) :=
      Integrable.of_bound
        ((toHypergraphon G).measurable_toFun.comp
          ((measurable_mergeRootCoord hℓk).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        1
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ((toHypergraphon G).nonneg _)]
          exact (toHypergraphon G).le_one _)
    have huniv_fin : (⋃ w ∈ (Finset.univ : Finset (Fin k → Fin n)), cellOf w) = Set.univ := by
      simpa using hcell_union
    rw [← setIntegral_univ, ← huniv_fin,
      integral_biUnion_finset Finset.univ (fun w _ ↦ hcell_meas w)
        (fun w₁ _ w₂ _ hne ↦ hcell_disj hne) (fun w _ ↦ hint_all.integrableOn)]
    have hcell_int : ∀ w : Fin k → Fin n,
        (∫ y in cellOf w, (toHypergraphon G).toFun (mergeRootCoord hℓk x y) ∂edgeCubeMeasure k) =
        (if Function.Injective (u w) ∧ (Finset.univ.image (u w)) ∈ G.edges then 1 else 0) *
          ((1 / (n : ℝ)) ^ k) := fun w ↦ by
      rw [setIntegral_congr_fun (hcell_meas w) (hconst_on_cell w), setIntegral_const,
        Measure.real_def, hcell_meas_val w, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        mul_comm]
    simp_rw [hcell_int, ← Finset.sum_mul]
    let goodW : Finset (Fin k → Fin n) := Finset.univ.filter fun w : Fin k → Fin n ↦
      Function.Injective (u w) ∧ (Finset.univ.image (u w)) ∈ G.edges
    have hsum_cnt :
        (∑ w : Fin k → Fin n,
          if Function.Injective (u w) ∧ (Finset.univ.image (u w)) ∈ G.edges then (1 : ℝ) else 0) =
        (#goodW : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum_cnt]
    by_cases hv_inj : Function.Injective v
    · simp only [hv_inj, ↓reduceIte]
      let L : Finset (Fin n) := Finset.univ.image v
      have hL_card : #L = ℓ := by
        rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
      -- Split `w : Fin k → Fin n` into head `Fin ℓ → Fin n` and tail `Fin (k - ℓ) → Fin n`
      let splitK : Fin ℓ ⊕ Fin (k - ℓ) ≃ Fin k :=
        { toFun := fun s ↦ match s with
            | Sum.inl j => ⟨j.1, by omega⟩
            | Sum.inr r => ⟨ℓ + r.1, by omega⟩
          invFun := fun i ↦
            if hi : i.1 < ℓ then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - ℓ, by omega⟩
          left_inv := fun s ↦ by
            cases s with
            | inl j => simp [j.2]
            | inr r =>
              have hnot : ¬ (ℓ + r.1 < ℓ) := by omega
              simp [hnot]
          right_inv := fun i ↦ by
            dsimp only
            split_ifs with hi
            · rfl
            · exact Fin.ext (by dsimp; omega) }
      let tailGood : Finset (Fin (k - ℓ) → Fin n) :=
        Finset.univ.filter fun t : Fin (k - ℓ) → Fin n ↦
          Function.Injective t ∧ Disjoint L (Finset.univ.image t) ∧
            (L ∪ Finset.univ.image t) ∈ G.edges
      have hgood_bij : #goodW =
          #((Finset.univ : Finset (Fin ℓ → Fin n)) ×ˢ tailGood) := by
        refine Finset.card_bij
          (fun w _ ↦ (fun j : Fin ℓ ↦ w (splitK (Sum.inl j)),
            fun r : Fin (k - ℓ) ↦ w (splitK (Sum.inr r))))
          (fun w hw ↦ ?_)
          (fun w₁ _ w₂ _ hEq ↦ ?_)
          (fun p hp ↦ ?_)
        · obtain ⟨hu_inj, hu_mem⟩ := (Finset.mem_filter.mp hw).2
          let t : Fin (k - ℓ) → Fin n := fun r ↦ w (splitK (Sum.inr r))
          have hu_inl : ∀ j : Fin ℓ, u w (splitK (Sum.inl j)) = v j := fun j ↦ by
            simp [u, splitK, j.2]
          have hu_inr : ∀ r : Fin (k - ℓ), u w (splitK (Sum.inr r)) = t r := fun r ↦ by
            have hnot : ¬ (ℓ + r.1 < ℓ) := by omega
            simp [u, splitK, t, hnot]
          have ht_inj : Function.Injective t := fun r₁ r₂ hr ↦ by
            have h1 := hu_inj ((hu_inr r₁).trans (hr.trans (hu_inr r₂).symm))
            exact Sum.inr.inj (splitK.injective h1)
          have hdisj : Disjoint L (Finset.univ.image t) := by
            rw [Finset.disjoint_left]
            intro a haL haT
            rcases Finset.mem_image.mp haL with ⟨j, _, rfl⟩
            rcases Finset.mem_image.mp haT with ⟨r, _, hr⟩
            have h1 := hu_inj ((hu_inl j).trans (hr.symm.trans (hu_inr r).symm))
            cases splitK.injective h1
          have himg_eq : Finset.univ.image (u w) = L ∪ Finset.univ.image t := by
            ext a
            simp only [L, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              rcases splitK.surjective i with ⟨s, rfl⟩
              cases s with
              | inl j => exact Or.inl ⟨j, (hu_inl j).symm⟩
              | inr r => exact Or.inr ⟨r, (hu_inr r).symm⟩
            · rintro (⟨j, rfl⟩ | ⟨r, rfl⟩)
              · exact ⟨splitK (Sum.inl j), hu_inl j⟩
              · exact ⟨splitK (Sum.inr r), hu_inr r⟩
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ht_inj, hdisj, himg_eq ▸ hu_mem⟩⟩
        · have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          funext i
          rcases splitK.surjective i with ⟨s, rfl⟩
          cases s with
          | inl j => exact congrFun h1 j
          | inr r => exact congrFun h2 r
        · obtain ⟨_, ht_mem⟩ := Finset.mem_product.mp hp
          obtain ⟨ht_inj, hdisj, hunion_mem⟩ := (Finset.mem_filter.mp ht_mem).2
          let w : Fin k → Fin n := fun i ↦ match splitK.symm i with
            | Sum.inl j => p.1 j
            | Sum.inr r => p.2 r
          have hu_inl : ∀ j : Fin ℓ, u w (splitK (Sum.inl j)) = v j := fun j ↦ by
            simp [u, splitK, j.2]
          have hu_inr : ∀ r : Fin (k - ℓ), u w (splitK (Sum.inr r)) = p.2 r := fun r ↦ by
            have hnot : ¬ (ℓ + r.1 < ℓ) := by omega
            simp [u, w, splitK, hnot]
          have hu_inj : Function.Injective (u w) := by
            intro i₁ i₂ hEq
            rcases splitK.surjective i₁ with ⟨s₁, rfl⟩
            rcases splitK.surjective i₂ with ⟨s₂, rfl⟩
            cases s₁ with
            | inl j₁ =>
              cases s₂ with
              | inl j₂ =>
                rw [hu_inl, hu_inl] at hEq
                rw [hv_inj hEq]
              | inr r₂ =>
                rw [hu_inl, hu_inr] at hEq
                exfalso
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
                  (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r₂))
            | inr r₁ =>
              cases s₂ with
              | inl j₂ =>
                rw [hu_inr, hu_inl] at hEq
                exfalso
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
                  (hEq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r₁))
              | inr r₂ =>
                rw [hu_inr, hu_inr] at hEq
                rw [ht_inj hEq]
          have himg_eq : Finset.univ.image (u w) = L ∪ Finset.univ.image p.2 := by
            ext a
            simp only [L, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              rcases splitK.surjective i with ⟨s, rfl⟩
              cases s with
              | inl j => exact Or.inl ⟨j, (hu_inl j).symm⟩
              | inr r => exact Or.inr ⟨r, (hu_inr r).symm⟩
            · rintro (⟨j, rfl⟩ | ⟨r, rfl⟩)
              · exact ⟨splitK (Sum.inl j), hu_inl j⟩
              · exact ⟨splitK (Sum.inr r), hu_inr r⟩
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_inj, himg_eq ▸ hunion_mem⟩,
            Prod.ext (funext fun j ↦ by simp [w]) (funext fun r ↦ by simp [w])⟩
      -- Count `tailGood`: each `e ∈ G.edges.filter (L ⊆ ·)` contributes `(k - ℓ)!` injections
      have htail_cnt : #tailGood = subDegree G L * (k - ℓ).factorial := by
        rw [subDegree_def]
        let fiber (e : G.edges.filter (L ⊆ ·)) : Type := Fin (k - ℓ) ≃ (e.1 \ L : Finset (Fin n))
        have hfiber_card : ∀ e : G.edges.filter (L ⊆ ·),
            Fintype.card (fiber e) = (k - ℓ).factorial := by
          intro e
          have he_mem := Finset.mem_filter.mp e.2
          have hek : #e.1 = k := G.edge_card e.1 he_mem.1
          have hsdiff_card : #(e.1 \ L) = k - ℓ := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he_mem.2, hek, hL_card]
          have hcongr : fiber e ≃ Equiv.Perm (Fin (k - ℓ)) :=
            Equiv.equivCongr (Equiv.refl _)
              (Fintype.equivFinOfCardEq ((Fintype.card_coe (e.1 \ L)).trans hsdiff_card))
          rw [Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]
        -- Build explicit bijection between `tailGood` and `Σ e, fiber e`
        have hcard_eq : Fintype.card (Σ e : G.edges.filter (L ⊆ ·), fiber e) = #tailGood := by
          rw [← Fintype.card_coe tailGood]
          refine Fintype.card_of_bijective
            (f := fun p : Σ e : G.edges.filter (L ⊆ ·), fiber e ↦
              (⟨fun r ↦ (p.2 r).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Subtype.val_injective.comp p.2.injective,
                by
                  rw [Finset.disjoint_left]
                  intro a haL haT
                  rcases Finset.mem_image.mp haT with ⟨r, _, rfl⟩
                  exact (Finset.mem_sdiff.mp (p.2 r).2).2 haL,
                by
                  have himg : Finset.univ.image (fun r : Fin (k - ℓ) ↦ (p.2 r).1) = p.1.1 \ L := by
                    ext a
                    simp only [Finset.mem_image, Finset.mem_univ, true_and]
                    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (p.2 r).2,
                      fun ha ↦ ⟨p.2.symm ⟨a, ha⟩,
                        congrArg Subtype.val (p.2.apply_symm_apply ⟨a, ha⟩)⟩⟩
                  rw [himg, Finset.union_sdiff_of_subset (Finset.mem_filter.mp p.1.2).2]
                  exact (Finset.mem_filter.mp p.1.2).1⟩⟩ : tailGood))
            ⟨?_, ?_⟩
          · rintro ⟨⟨e₁, he₁⟩, φ₁⟩ ⟨⟨e₂, he₂⟩, φ₂⟩ hEq
            have hfun : (fun r ↦ (φ₁ r).1) = (fun r ↦ (φ₂ r).1) := congrArg Subtype.val hEq
            have he_eq : e₁ = e₂ := by
              have himg₁ : Finset.univ.image (fun r ↦ (φ₁ r).1) = e₁ \ L := by
                ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (φ₁ r).2,
                  fun ha ↦ ⟨φ₁.symm ⟨a, ha⟩, congrArg Subtype.val (φ₁.apply_symm_apply ⟨a, ha⟩)⟩⟩
              have himg₂ : Finset.univ.image (fun r ↦ (φ₂ r).1) = e₂ \ L := by
                ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (φ₂ r).2,
                  fun ha ↦ ⟨φ₂.symm ⟨a, ha⟩, congrArg Subtype.val (φ₂.apply_symm_apply ⟨a, ha⟩)⟩⟩
              calc e₁ = L ∪ (e₁ \ L) :=
                  (Finset.union_sdiff_of_subset (Finset.mem_filter.mp he₁).2).symm
                _ = L ∪ Finset.univ.image (fun r ↦ (φ₁ r).1) := by rw [himg₁]
                _ = L ∪ Finset.univ.image (fun r ↦ (φ₂ r).1) := by rw [hfun]
                _ = L ∪ (e₂ \ L) := by rw [himg₂]
                _ = e₂ := Finset.union_sdiff_of_subset (Finset.mem_filter.mp he₂).2
            subst he_eq
            refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun r ↦ Subtype.ext (congrFun hfun r)))
          · rintro ⟨t, ht⟩
            obtain ⟨ht_inj, hdisj, hunion_mem⟩ := (Finset.mem_filter.mp ht).2
            let e := L ∪ Finset.univ.image t
            have he_mem : e ∈ G.edges.filter (L ⊆ ·) :=
              Finset.mem_filter.mpr ⟨hunion_mem, Finset.subset_union_left⟩
            have hsdiff_eq : e \ L = Finset.univ.image t :=
              Finset.union_sdiff_cancel_left hdisj
            let φ : fiber ⟨e, he_mem⟩ :=
              { toFun := fun r ↦
                  ⟨t r, by rw [hsdiff_eq]; exact Finset.mem_image_of_mem t (Finset.mem_univ r)⟩
                invFun := fun a ↦
                  Classical.choose (Finset.mem_image.mp (by rw [← hsdiff_eq]; exact a.2))
                left_inv := fun r ↦ ht_inj (Classical.choose_spec
                  (Finset.mem_image.mp (Finset.mem_image_of_mem t (Finset.mem_univ r)))).2
                right_inv := fun a ↦ Subtype.ext (Classical.choose_spec
                  (Finset.mem_image.mp (by rw [← hsdiff_eq]; exact a.2))).2 }
            exact ⟨⟨⟨e, he_mem⟩, φ⟩, Subtype.ext rfl⟩
        rw [← hcard_eq, Fintype.card_sigma, Finset.sum_congr rfl fun e _ ↦ hfiber_card e,
          Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      rw [hgood_bij, Finset.card_product, Finset.card_univ, Fintype.card_fun]
      simp only [Fintype.card_fin]
      rw [htail_cnt, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul]
      have hk_split : (n : ℝ) ^ k = (n : ℝ) ^ ℓ * (n : ℝ) ^ (k - ℓ) := by
        rw [← pow_add, Nat.add_sub_of_le hℓk.le]
      rw [one_div, inv_pow, hk_split]
      have hne1 : (n : ℝ) ^ ℓ ≠ 0 := pow_ne_zero _ hnpos.ne'
      have hne2 : (n : ℝ) ^ (k - ℓ) ≠ 0 := pow_ne_zero _ hnpos.ne'
      dsimp only [L]
      field_simp [hne1, hne2]
    · simp only [hv_inj, ↓reduceIte]
      have hemp : goodW = ∅ := by
        ext w
        simp only [goodW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨hu_inj, _⟩
        apply hv_inj
        intro j₁ j₂ hj
        have h1 : u w ⟨j₁.1, by omega⟩ = v j₁ := by simp [u, j₁.2]
        have h2 : u w ⟨j₂.1, by omega⟩ = v j₂ := by simp [u, j₂.2]
        have h3 := hu_inj (h1.trans (hj.trans h2.symm))
        exact Fin.ext (Fin.mk.inj h3)
      simp [hemp]
  · push Not at hk2
    have hk1 : k = 1 := by omega
    have hℓ0 : ℓ = 0 := by omega
    subst hk1 hℓ0
    have hv_inj : Function.Injective v := Function.injective_of_subsingleton v
    simp only [hv_inj, ↓reduceIte, Nat.sub_zero, Nat.factorial_one, Nat.cast_one, mul_one,
      pow_one, Finset.univ_eq_empty, Finset.image_empty, subDegree_empty_set]
    have hc1 : (#G.edges : ℝ) / (n : ℝ) ≤ 1 := by
      have h1 := G.card_edges_le
      rw [Fintype.card_fin, Nat.choose_one_right] at h1
      rw [div_le_one hnpos]
      exact_mod_cast h1
    have hG_eq : toHypergraphon G =
        Hypergraphon.const 1 ((#G.edges : ℝ) / (n : ℝ)) (by positivity) hc1 :=
      toHypergraphon_eq_const_one hn G hc1
    rw [hG_eq, hypergraphonSubDegree_def]
    simp [edgeCubeMeasure_def]

/-- **Step-hypergraphon minimum positive `ℓ`-degree formula (repaired eq. (12))**:
for `0 ≤ ℓ < k`, `0 < n`, and `G : UniformHypergraph k (Fin n)`,
`δ_ℓ^+(W^G) = δ_ℓ^+(G) · (k - ℓ)! / n^{k - ℓ}`. -/
theorem hypergraphonMinPosCodegree_toHypergraphon {k ℓ n : ℕ} (hℓk : ℓ < k) (hn : 0 < n)
    (G : UniformHypergraph k (Fin n)) :
    hypergraphonMinPosCodegree k ℓ (toHypergraphon G) =
      (minPosCodegree ℓ G : ℝ) * ((k - ℓ).factorial : ℝ) / (n : ℝ) ^ (k - ℓ) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < ((k - ℓ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - ℓ)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (k - ℓ) := pow_pos hnpos _
  let scale : ℝ := ((k - ℓ).factorial : ℝ) / (n : ℝ) ^ (k - ℓ)
  have hscale_pos : 0 < scale := div_pos hfac_pos hpow_pos
  by_cases hG : G.edges.Nonempty
  · have hmin_pos : 0 < minPosCodegree ℓ G := minPosCodegree_pos_of_edges_nonempty hℓk.le hG
    let target : ℝ := (minPosCodegree ℓ G : ℝ) * scale
    have htarget_pos : 0 < target := mul_pos (Nat.cast_pos.mpr hmin_pos) hscale_pos
    -- Construct an injection `v₀ : Fin ℓ → Fin n` achieving `minPosCodegree ℓ G`
    let cov := G.edges.biUnion (fun e ↦ e.powersetCard ℓ)
    have hcov_ne : cov.Nonempty := by
      rcases hG with ⟨e₀, he₀⟩
      obtain ⟨L₀, hL₀sub, hL₀card⟩ :=
        Finset.exists_subset_card_eq (hℓk.le.trans_eq (G.edge_card e₀ he₀).symm)
      exact ⟨L₀, Finset.mem_biUnion.mpr ⟨e₀, he₀, Finset.mem_powersetCard.mpr ⟨hL₀sub, hL₀card⟩⟩⟩
    obtain ⟨L₀, hL₀_mem, hL₀_deg⟩ :=
      Finset.mem_image.mp ((cov.image (subDegree G)).min'_mem (hcov_ne.image _))
    rcases Finset.mem_biUnion.mp hL₀_mem with ⟨e₀, he₀, hL₀e₀⟩
    obtain ⟨hL₀_sub, hL₀_card⟩ := Finset.mem_powersetCard.mp hL₀e₀
    have hL₀_pos : 0 < subDegree G L₀ := by
      rw [subDegree_def]
      exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hL₀_sub⟩⟩
    have hmin_eq : minPosCodegree ℓ G = subDegree G L₀ := by
      refine le_antisymm (minPosCodegree_le_subDegree hL₀_card hL₀_pos) ?_
      rw [le_minPosCodegree_iff hℓk.le hG]
      intro L hL
      by_cases h0 : subDegree G L = 0
      · exact Or.inl h0
      · right
        rw [subDegree_def] at h0
        obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hLe := Finset.mem_filter.mp he
        have hLcov : L ∈ cov :=
          Finset.mem_biUnion.mpr ⟨e, hLe.1, Finset.mem_powersetCard.mpr ⟨hLe.2, hL⟩⟩
        rw [hL₀_deg]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hLcov)
    let eqL₀ : Fin ℓ ≃ L₀ :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe L₀).trans hL₀_card)).symm
    let v₀ : Fin ℓ → Fin n := fun j ↦ (eqL₀ j).1
    have hv₀_inj : Function.Injective v₀ := Subtype.val_injective.comp eqL₀.injective
    have hv₀_img : Finset.univ.image v₀ = L₀ := by
      ext a
      simp only [v₀, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eqL₀ j).2, fun ha ↦ ⟨eqL₀.symm ⟨a, ha⟩, by simp⟩⟩
    -- Cell of `v₀` in `[0,1]^{r([ℓ])}` has measure `(1/n)^ℓ > 0`
    let singR (j : Fin ℓ) : BoundedSubIdx (Fin ℓ) ℓ :=
      ⟨{j}, by simp, by have := j.isLt; simp; omega⟩
    have hsingR_inj : Function.Injective singR := fun j₁ j₂ h ↦
      Finset.singleton_injective (congrArg Subtype.val h)
    let cell₀ : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
      ⋂ j : Fin ℓ, (fun x : BoundedSubIdx (Fin ℓ) ℓ → ℝ ↦ cellIndexFin hn (x (singR j))) ⁻¹'
        ({v₀ j} : Set (Fin n))
    have hcell₀_meas_val : rootCubeMeasure ℓ cell₀ = ENNReal.ofReal ((1 / (n : ℝ)) ^ ℓ) := by
      let s : BoundedSubIdx (Fin ℓ) ℓ → Set ℝ := fun S ↦
        if h : ∃ j : Fin ℓ, singR j = S then
          cellIndexFin hn ⁻¹' ({v₀ (Classical.choose h)} : Set (Fin n))
        else Set.univ
      have hpre : cell₀ = Set.univ.pi s := by
        ext x
        simp only [cell₀, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_univ_pi, s]
        constructor
        · intro hx S
          split_ifs with h
          · obtain ⟨j, rfl⟩ := h
            have hch : Classical.choose (⟨j, rfl⟩ : ∃ j', singR j' = singR j) = j :=
              hsingR_inj (Classical.choose_spec (⟨j, rfl⟩ : ∃ j', singR j' = singR j))
            rw [hch]
            exact hx j
          · trivial
        · intro hx j
          have hj := hx (singR j)
          have hex : ∃ j', singR j' = singR j := ⟨j, rfl⟩
          simp only [hex, ↓reduceDIte] at hj
          have hch : Classical.choose hex = j := hsingR_inj (Classical.choose_spec hex)
          rwa [hch] at hj
      rw [hpre, Measure.pi_pi (fun _ ↦ unitIntervalMeasure) s]
      have hprod : (∏ S : BoundedSubIdx (Fin ℓ) ℓ, unitIntervalMeasure (s S)) =
          ∏ j : Fin ℓ, unitIntervalMeasure (s (singR j)) := by
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image singR))]
        · exact Finset.prod_image fun a _ b _ h ↦ hsingR_inj h
        · intro S _ hnot
          have hnot' : ¬ ∃ j, singR j = S := fun ⟨j, hj⟩ ↦
            hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          simp [s, hnot']
      rw [hprod]
      have hfac : ∀ j : Fin ℓ,
          unitIntervalMeasure (s (singR j)) = ENNReal.ofReal (1 / (n : ℝ)) := fun j ↦ by
        have hex : ∃ j', singR j' = singR j := ⟨j, rfl⟩
        have hch : Classical.choose hex = j := hsingR_inj (Classical.choose_spec hex)
        simp only [s, hex, ↓reduceDIte, hch]
        exact unitIntervalMeasure_preimage_cellIndexFin hn (v₀ j)
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity)]
    have hcell₀_pos : 0 < rootCubeMeasure ℓ cell₀ := by
      rw [hcell₀_meas_val, ENNReal.ofReal_pos]
      positivity
    have hcell₀_val : ∀ x ∈ cell₀,
        hypergraphonSubDegree k ℓ (toHypergraphon G) x = target := by
      intro x hx
      rw [hypergraphonSubDegree_toHypergraphon hℓk hn G x]
      have hv_eq :
          (fun j : Fin ℓ ↦ cellIndexFin hn (x ⟨{j}, by simp, by have := j.isLt; simp; omega⟩)) =
            v₀ := by
        funext j
        simpa [cell₀, singR] using Set.mem_iInter.mp hx j
      simp only [hv_eq, hv₀_inj, ↓reduceIte, hv₀_img, ← hmin_eq, target, scale]
      ring
    have hpos_ne : rootCubeMeasure ℓ (posDegRootSet k ℓ (toHypergraphon G)) ≠ 0 := by
      have hsub : cell₀ ⊆ posDegRootSet k ℓ (toHypergraphon G) := fun x hx ↦ by
        rw [mem_posDegRootSet_iff, hcell₀_val x hx]
        exact htarget_pos
      exact ne_of_gt (lt_of_lt_of_le hcell₀_pos (measure_mono hsub))
    have hdef : hypergraphonMinPosCodegree k ℓ (toHypergraphon G) =
        sSup {c : ℝ | rootCubeMeasure ℓ
          {x | 0 < hypergraphonSubDegree k ℓ (toHypergraphon G) x ∧
            hypergraphonSubDegree k ℓ (toHypergraphon G) x < c} = 0} := by
      rw [hypergraphonMinPosCodegree_def]
      simp [hpos_ne]
    have hge : target ≤ hypergraphonMinPosCodegree k ℓ (toHypergraphon G) := by
      rw [hdef]
      refine le_csSup (hypergraphonMinPosCodegree_bddAbove k ℓ (toHypergraphon G) hpos_ne) ?_
      have hemp : {x | 0 < hypergraphonSubDegree k ℓ (toHypergraphon G) x ∧
          hypergraphonSubDegree k ℓ (toHypergraphon G) x < target} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hpos, hlt⟩
        rw [hypergraphonSubDegree_toHypergraphon hℓk hn G x] at hpos hlt
        split_ifs at hpos hlt with hv_inj
        · have hL_card : #(Finset.univ.image
              (fun j : Fin ℓ ↦
                cellIndexFin hn (x ⟨{j}, by simp, by have := j.isLt; simp; omega⟩))) = ℓ := by
            rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
          have hdeg_pos : 0 < subDegree G (Finset.univ.image
              (fun j : Fin ℓ ↦
                cellIndexFin hn (x ⟨{j}, by simp, by have := j.isLt; simp; omega⟩))) := by
            by_contra h0
            rw [Nat.eq_zero_of_not_pos h0] at hpos
            simp at hpos
          have hle_deg : (minPosCodegree ℓ G : ℝ) ≤ (subDegree G (Finset.univ.image
              (fun j : Fin ℓ ↦
                cellIndexFin hn (x ⟨{j}, by simp, by have := j.isLt; simp; omega⟩))) :
              ℝ) := by
            exact_mod_cast minPosCodegree_le_subDegree hL_card hdeg_pos
          have htarget_le : target ≤ (subDegree G (Finset.univ.image
              (fun j : Fin ℓ ↦
                cellIndexFin hn (x ⟨{j}, by simp, by have := j.isLt; simp; omega⟩))) : ℝ) *
              ((k - ℓ).factorial : ℝ) / (n : ℝ) ^ (k - ℓ) := by
            dsimp only [target, scale]
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hle_deg hscale_pos.le
          linarith
        · linarith
      simp [hemp]
    have hle : hypergraphonMinPosCodegree k ℓ (toHypergraphon G) ≤ target := by
      rw [hdef]
      refine csSup_le ⟨0, ?_⟩ (fun c hc ↦ ?_)
      · have hemp : {x | 0 < hypergraphonSubDegree k ℓ (toHypergraphon G) x ∧
            hypergraphonSubDegree k ℓ (toHypergraphon G) x < 0} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          linarith
        simp [hemp]
      · by_contra hgt
        push Not at hgt
        have hsub : cell₀ ⊆ {x | 0 < hypergraphonSubDegree k ℓ (toHypergraphon G) x ∧
            hypergraphonSubDegree k ℓ (toHypergraphon G) x < c} := fun x hx ↦ by
          simp only [Set.mem_ofPred_eq]
          rw [hcell₀_val x hx]
          exact ⟨htarget_pos, hgt⟩
        have hne : rootCubeMeasure ℓ {x | 0 < hypergraphonSubDegree k ℓ (toHypergraphon G) x ∧
            hypergraphonSubDegree k ℓ (toHypergraphon G) x < c} ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le hcell₀_pos (measure_mono hsub))
        exact hne hc
    have hres := le_antisymm hle hge
    dsimp only [target, scale] at hres
    rwa [← mul_div_assoc] at hres
  · have hemp_edges : G.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
    have hG_emp : G = UniformHypergraph.empty k (Fin n) := by
      ext e
      simp [hemp_edges]
    have hmin0 : minPosCodegree ℓ G = 0 := by
      rw [hG_emp, minPosCodegree_empty]
    have hdeg0 : ∀ x, hypergraphonSubDegree k ℓ (toHypergraphon G) x = 0 := fun x ↦ by
      rw [hypergraphonSubDegree_toHypergraphon hℓk hn G x]
      split_ifs with hv_inj
      · rw [subDegree_def]
        simp [hemp_edges]
      · rfl
    have hpos_emp : posDegRootSet k ℓ (toHypergraphon G) = ∅ := by
      ext x; simp [mem_posDegRootSet_iff, hdeg0 x]
    rw [hypergraphonMinPosCodegree_def, hpos_emp, hmin0]
    simp

/-- **Counterexample to the inverted scaling factor in eq. (12)
(`LimitPositiveCodegreeDensity.tex`, line 391, `arXiv:2302.08123`)**: for `k = 2`, `ℓ = 1`, and the
nonempty complete graph `G = K_2 = UniformHypergraph.complete 2 (Fin 2)` on `2` vertices,
`δ_1^+(K_2) = 1` and `δ_1^+(W^{K_2}) = 1/2`, so
`δ_1^+(K_2) ≠ ((2 - 1)! / 2^{2 - 1}) · δ_1^+(W^{K_2}) = 1/4`. The sharp repaired identity
`δ_ℓ^+(W^G) = δ_ℓ^+(G) · (k - ℓ)! / n^{k - ℓ}` is `hypergraphonMinPosCodegree_toHypergraphon`. -/
theorem counterexample_eq_codegreeWG :
    let G : UniformHypergraph 2 (Fin 2) := UniformHypergraph.complete 2 (Fin 2)
    G.edges.Nonempty ∧
    minPosCodegree 1 G = 1 ∧
    hypergraphonMinPosCodegree 2 1 (toHypergraphon G) = 1 / 2 ∧
    (minPosCodegree 1 G : ℝ) ≠
      (((2 - 1).factorial : ℝ) / (2 : ℝ) ^ (2 - 1)) *
        hypergraphonMinPosCodegree 2 1 (toHypergraphon G) := by
  classical
  intro G
  have hG_ne : G.edges.Nonempty := ⟨{0, 1}, mem_edges_complete.mpr (by decide)⟩
  have hdeg : ∀ L : Finset (Fin 2), #L = 1 → subDegree G L = 1 := by
    intro L hL
    refine le_antisymm ?_ ?_
    · have h1 := subDegree_le_choose G L
      simpa [hL] using h1
    · rcases Finset.card_eq_one.mp hL with ⟨u, rfl⟩
      rw [subDegree_def]
      refine Finset.card_pos.mpr ⟨{0, 1}, Finset.mem_filter.mpr
        ⟨mem_edges_complete.mpr (by decide), ?_⟩⟩
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      rcases u with ⟨u, hu⟩
      have hu01 : u = 0 ∨ u = 1 := by omega
      rcases hu01 with h | h <;> simp [h]
  have hmin : minPosCodegree 1 G = 1 := by
    refine le_antisymm ?_ ?_
    · exact (minPosCodegree_le_subDegree (ℓ := 1) (G := G) (L := {0}) (Finset.card_singleton 0)
        (by rw [hdeg {0} (Finset.card_singleton 0)]; omega)).trans_eq
        (hdeg {0} (Finset.card_singleton 0))
    · exact (le_minPosCodegree_iff (by omega) hG_ne).mpr fun L hL ↦ Or.inr (hdeg L hL).ge
  have hW : hypergraphonMinPosCodegree 2 1 (toHypergraphon G) = 1 / 2 := by
    rw [hypergraphonMinPosCodegree_toHypergraphon (by omega : 1 < 2) (by omega : 0 < 2) G, hmin]
    simp
  refine ⟨hG_ne, hmin, hW, ?_⟩
  rw [hmin, hW]
  intro hEq
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, pow_one] at hEq
  linarith

end StepDegrees

end Papers.arxiv_2302_08123
