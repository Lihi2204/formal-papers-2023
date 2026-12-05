module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, David Ruhe, Patrick Forré,
   "On the Effectiveness of Hybrid Mutual Information Estimation", arXiv:2306.00608 (v1),
   https://arxiv.org/abs/2306.00608v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00608.BiasVariance
public import Papers.arxiv_2306_00608.PredictiveQuantization
public import Papers.arxiv_2306_00608.VariationalBounds

/-!
# Benchmark Invariances, Stacking Additivity, and End-to-End Hybrid PQ Witnesses

Formalization of the benchmark invariance and independent-stacking properties in Section 5
(`sections/experiments.tex`, lines 67 and 92), together with non-degenerate finite-space witnesses
demonstrating strict Predictive Quantization gap reduction, strict hybrid critic improvement above
the pure PQ generative bound, and hybrid supremum domination for Federici, Ruhe, and Forré
(`arXiv:2306.00608v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_00608.mutualInfo_pairProd`,
  `Papers.arxiv_2306_00608.mutualInfo_piProd`,
  `Papers.arxiv_2306_00608.mutualInfo_replicate`: exact additivity under independent pair
  stacking and $n$-fold independent replication (used for 5-fold Normal Mixture stacking).
* `Papers.arxiv_2306_00608.mutualInfo_map_measurableEquiv`,
  `Papers.arxiv_2306_00608.mutualInfo_append_noise_const_equiv`: exact invariance under
  measurable equivalences, independent noise concatenation, and constant padding (used in the
  30-dimensional particle benchmark).
* `Papers.arxiv_2306_00608.exists_hybrid_pq_strict_improvement_witness`: concrete
  non-degenerate witness on `Fin 4 × Fin 4` demonstrating strict PQ gap reduction, strict
  variance-bound reduction, and strict hybrid critic improvement above the pure PQ generative bound.

## Source correspondence

* `sections/experiments.tex` (lines 67 and 92): independent stacking additivity and spurious
  noise/constant/diffeomorphism invariance of mutual information.

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2306_00608

section BenchmarkInvariances

variable {α₁ β₁ α₂ β₂ : Type*}
  [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]

private def pairTransposeEquiv : (α₁ × β₁) × (α₂ × β₂) ≃ᵐ (α₁ × α₂) × (β₁ × β₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma klDiv_map_measurableEquiv_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Independent stacking additivity** (`sections/experiments.tex`, line 67): the mutual
information of two independent joint pairs $(X_1, Y_1) \sim P_1$ and $(X_2, Y_2) \sim P_2$ equals
$I(X_1; Y_1) + I(X_2; Y_2)$. -/
theorem mutualInfo_pairProd (P₁ : Measure (α₁ × β₁)) (P₂ : Measure (α₂ × β₂))
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    mutualInfo ((P₁.prod P₂).map fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      mutualInfo P₁ + mutualInfo P₂ := by
  let e : (α₁ × β₁) × (α₂ × β₂) ≃ᵐ (α₁ × α₂) × (β₁ × β₂) := pairTransposeEquiv
  let P : Measure ((α₁ × α₂) × (β₁ × β₂)) := (P₁.prod P₂).map e
  have hP_eq : ((P₁.prod P₂).map fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) = P := rfl
  rw [hP_eq, mutualInfo_def]
  have hfst : P.fst = P₁.fst.prod P₂.fst := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.fst_apply (hs.prod ht), Measure.map_apply e.measurable
      ((hs.prod ht).preimage measurable_fst), Measure.fst_apply hs, Measure.fst_apply ht]
    have hpre : (e ⁻¹' (Prod.fst ⁻¹' (s ×ˢ t))) = (s ×ˢ Set.univ) ×ˢ (t ×ˢ Set.univ) := by
      ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
      simp [e, pairTransposeEquiv]
    rw [hpre, Measure.prod_prod, Set.prod_univ, Set.prod_univ]
  have hsnd : P.snd = P₁.snd.prod P₂.snd := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.snd_apply (hs.prod ht), Measure.map_apply e.measurable
      ((hs.prod ht).preimage measurable_snd), Measure.snd_apply hs, Measure.snd_apply ht]
    have hpre : (e ⁻¹' (Prod.snd ⁻¹' (s ×ˢ t))) = (Set.univ ×ˢ s) ×ˢ (Set.univ ×ˢ t) := by
      ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
      simp [e, pairTransposeEquiv]
    rw [hpre, Measure.prod_prod, Set.univ_prod, Set.univ_prod]
  have hprod : (P₁.fst.prod P₂.fst).prod (P₁.snd.prod P₂.snd) =
      ((P₁.fst.prod P₁.snd).prod (P₂.fst.prod P₂.snd)).map e := by
    refine Measure.prod_eq fun u v hu hv ↦ ?_
    have huv_pre : MeasurableSet (e ⁻¹' (u ×ˢ v)) := e.measurable (hu.prod hv)
    rw [Measure.map_apply e.measurable (hu.prod hv), Measure.prod_apply huv_pre]
    have hinner : ∀ x : α₁ × α₂,
        (P₁.snd.prod P₂.snd) (Prod.mk x ⁻¹' (u ×ˢ v)) =
          ∫⁻ y : β₁ × β₂,
            (e ⁻¹' (u ×ˢ v)).indicator 1 ((x.1, y.1), (x.2, y.2))
              ∂(P₁.snd.prod P₂.snd) := by
      intro x
      rw [← lintegral_indicator_one (measurable_prodMk_left (hu.prod hv))]
      rfl
    have hind_meas : Measurable
        ((e ⁻¹' (u ×ˢ v)).indicator (1 : ((α₁ × β₁) × (α₂ × β₂)) → ℝ≥0∞)) :=
      measurable_const.indicator huv_pre
    have hswap1 : ∀ x₁ : α₁,
        (∫⁻ x₂ : α₂, ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂,
          (e ⁻¹' (u ×ˢ v)).indicator (1 : ((α₁ × β₁) × (α₂ × β₂)) → ℝ≥0∞)
            ((x₁, y₁), (x₂, y₂)) ∂P₂.snd ∂P₁.snd ∂P₂.fst) =
        ∫⁻ y₁ : β₁, ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂,
          (e ⁻¹' (u ×ˢ v)).indicator (1 : ((α₁ × β₁) × (α₂ × β₂)) → ℝ≥0∞)
            ((x₁, y₁), (x₂, y₂)) ∂P₂.snd ∂P₂.fst ∂P₁.snd := by
      intro x₁
      have hmeas_int : Measurable (fun p : α₂ × β₁ ↦ ∫⁻ y₂ : β₂,
          (e ⁻¹' (u ×ˢ v)).indicator (1 : ((α₁ × β₁) × (α₂ × β₂)) → ℝ≥0∞)
            ((x₁, p.2), (p.1, y₂)) ∂P₂.snd) :=
        Measurable.lintegral_prod_right'
          (hind_meas.comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
      exact lintegral_lintegral_swap hmeas_int.aemeasurable
    have hlhs :
        (∫⁻ z₁ : α₁ × β₁, ((P₂.fst.prod P₂.snd)
          (Prod.mk z₁ ⁻¹' (e ⁻¹' (u ×ˢ v)))) ∂(P₁.fst.prod P₁.snd)) =
        ∫⁻ x₁ : α₁, ∫⁻ x₂ : α₂, ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂,
          (e ⁻¹' (u ×ˢ v)).indicator (1 : ((α₁ × β₁) × (α₂ × β₂)) → ℝ≥0∞)
            ((x₁, y₁), (x₂, y₂)) ∂P₂.snd ∂P₁.snd ∂P₂.fst ∂P₁.fst := by
      rw [lintegral_prod _ (measurable_measure_prodMk_left huv_pre).aemeasurable]
      refine lintegral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
      dsimp only
      have hinner_lhs : ∀ y₁ : β₁,
          (P₂.fst.prod P₂.snd) (Prod.mk (x₁, y₁) ⁻¹' (e ⁻¹' (u ×ˢ v))) =
            ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂,
              (e ⁻¹' (u ×ˢ v)).indicator (1 : ((α₁ × β₁) × (α₂ × β₂)) → ℝ≥0∞)
                ((x₁, y₁), (x₂, y₂)) ∂P₂.snd ∂P₂.fst := by
        intro y₁
        rw [Measure.prod_apply (measurable_prodMk_left huv_pre)]
        refine lintegral_congr_ae (ae_of_all _ fun x₂ ↦ ?_)
        dsimp only
        rw [← lintegral_indicator_one (measurable_prodMk_left (measurable_prodMk_left huv_pre))]
        rfl
      simp_rw [hinner_lhs]
      exact (hswap1 x₁).symm
    have hmeas_G : Measurable (fun x : α₁ × α₂ ↦ ∫⁻ y : β₁ × β₂,
        (e ⁻¹' (u ×ˢ v)).indicator (1 : ((α₁ × β₁) × (α₂ × β₂)) → ℝ≥0∞)
          ((x.1, y.1), (x.2, y.2)) ∂(P₁.snd.prod P₂.snd)) :=
      Measurable.lintegral_prod_right'
        (hind_meas.comp
          (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd))))
    have hrhs :
        (∫⁻ x : α₁ × α₂, (P₁.snd.prod P₂.snd) (Prod.mk x ⁻¹' (u ×ˢ v)) ∂(P₁.fst.prod P₂.fst)) =
        ∫⁻ x₁ : α₁, ∫⁻ x₂ : α₂, ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂,
          (e ⁻¹' (u ×ˢ v)).indicator (1 : ((α₁ × β₁) × (α₂ × β₂)) → ℝ≥0∞)
            ((x₁, y₁), (x₂, y₂)) ∂P₂.snd ∂P₁.snd ∂P₂.fst ∂P₁.fst := by
      simp_rw [hinner]
      rw [lintegral_prod _ hmeas_G.aemeasurable]
      refine lintegral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
      refine lintegral_congr_ae (ae_of_all _ fun x₂ ↦ ?_)
      have hmeas_y : Measurable (fun y : β₁ × β₂ ↦
          (e ⁻¹' (u ×ˢ v)).indicator (1 : ((α₁ × β₁) × (α₂ × β₂)) → ℝ≥0∞)
            ((x₁, y.1), (x₂, y.2))) :=
        hind_meas.comp ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))
      exact lintegral_prod _ hmeas_y.aemeasurable
    have hprod_uv : (P₁.fst.prod P₂.fst) u * (P₁.snd.prod P₂.snd) v =
        ∫⁻ x : α₁ × α₂, (P₁.snd.prod P₂.snd) (Prod.mk x ⁻¹' (u ×ˢ v)) ∂(P₁.fst.prod P₂.fst) := by
      rw [← Measure.prod_prod, Measure.prod_apply (hu.prod hv)]
    rw [hprod_uv, hlhs, hrhs]
  rw [hfst, hsnd, hprod, klDiv_map_measurableEquiv_pair,
    klDiv_prod_eq_mutualInfo_add, mutualInfo_prod, zero_add,
    Measure.fst_prod, Measure.snd_prod, mutualInfo_def, mutualInfo_def]

/-- **Diffeomorphism / measurable-equivalence invariance** of mutual information: applying
measurable bijections $e_1, e_2$ to the two coordinates preserves `mutualInfo` identically. -/
theorem mutualInfo_map_measurableEquiv (P : Measure (α₁ × β₁)) [IsProbabilityMeasure P]
    (e₁ : α₁ ≃ᵐ α₂) (e₂ : β₁ ≃ᵐ β₂) :
    mutualInfo (P.map (Prod.map e₁ e₂)) = mutualInfo P := by
  refine le_antisymm (mutualInfo_map_prodMap_le P e₁.measurable e₂.measurable) ?_
  have h := mutualInfo_map_prodMap_le (P.map (Prod.map e₁ e₂)) e₁.symm.measurable e₂.symm.measurable
  rw [AEMeasurable.map_map_of_aemeasurable
    (e₁.symm.measurable.prodMap e₂.symm.measurable).aemeasurable
    (e₁.measurable.prodMap e₂.measurable).aemeasurable] at h
  have hid : (Prod.map (⇑e₁.symm) (⇑e₂.symm) ∘ Prod.map (⇑e₁) (⇑e₂)) = id := by
    ext ⟨x, y⟩ <;> simp
  rwa [hid, Measure.map_id] at h

private lemma mutualInfo_of_subsingleton {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Subsingleton X] [Subsingleton Y] (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    mutualInfo μ = 0 := by
  have heq : μ = μ.fst.prod μ.snd := by
    ext s _
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
  exact mutualInfo_eq_zero_iff.mpr heq

private lemma mutualInfo_piProd_aux :
    ∀ (n : ℕ) (α : Fin n → Type*) (β : Fin n → Type*)
      [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
      (P : ∀ k : Fin n, Measure (α k × β k)) [∀ k, IsProbabilityMeasure (P k)],
      mutualInfo ((Measure.pi P).map fun z ↦ (fun k ↦ (z k).1, fun k ↦ (z k).2)) =
        ∑ k : Fin n, mutualInfo (P k)
  | 0, α, β, _, _, P, _ => by
    rw [mutualInfo_of_subsingleton, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, α, β, _, _, P, _ => by
    let e₀ := MeasurableEquiv.piFinSuccAbove (fun k : Fin (n + 1) ↦ α k × β k) 0
    let e₁ := MeasurableEquiv.piFinSuccAbove α 0
    let e₂ := MeasurableEquiv.piFinSuccAbove β 0
    let split : (Π k : Fin (n + 1), α k × β k) →
        (Π k : Fin (n + 1), α k) × (Π k : Fin (n + 1), β k) :=
      fun z ↦ (fun k ↦ (z k).1, fun k ↦ (z k).2)
    let splitTail : (Π j : Fin n, α (Fin.succAbove 0 j) × β (Fin.succAbove 0 j)) →
        (Π j : Fin n, α (Fin.succAbove 0 j)) × (Π j : Fin n, β (Fin.succAbove 0 j)) :=
      fun w ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2)
    have hsplit_meas : Measurable split :=
      (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)).prodMk
        (measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k))
    have hsplitTail_meas : Measurable splitTail :=
      (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j))
    let transpose :
        (α 0 × β 0) × ((Π j : Fin n, α (Fin.succAbove 0 j)) ×
          (Π j : Fin n, β (Fin.succAbove 0 j))) →
        (α 0 × (Π j : Fin n, α (Fin.succAbove 0 j))) ×
          (β 0 × (Π j : Fin n, β (Fin.succAbove 0 j))) :=
      fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    have htranspose_meas : Measurable transpose :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have hcomp : Prod.map (⇑e₁) (⇑e₂) ∘ split =
        transpose ∘ (Prod.map id splitTail ∘ ⇑e₀) := by
      funext z
      ext <;> rfl
    have he₀_map : (Measure.pi P).map e₀ =
        (P 0).prod (Measure.pi fun j : Fin n ↦ P (Fin.succAbove 0 j)) :=
      (measurePreserving_piFinSuccAbove P 0).map_eq
    have hmap_eq : ((Measure.pi P).map split).map (Prod.map e₁ e₂) =
        ((P 0).prod ((Measure.pi fun j : Fin n ↦ P (Fin.succAbove 0 j)).map splitTail)).map
          fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)) := by
      rw [Measure.map_map (e₁.measurable.prodMap e₂.measurable) hsplit_meas, hcomp,
        ← Measure.map_map htranspose_meas
          ((measurable_id.prodMap hsplitTail_meas).comp e₀.measurable),
        ← Measure.map_map (measurable_id.prodMap hsplitTail_meas) e₀.measurable,
        he₀_map, ← Measure.map_prod_map (P 0)
          (Measure.pi fun j : Fin n ↦ P (Fin.succAbove 0 j)) measurable_id hsplitTail_meas,
        Measure.map_id]
    calc
      mutualInfo ((Measure.pi P).map split)
          = mutualInfo (((Measure.pi P).map split).map (Prod.map e₁ e₂)) :=
            (mutualInfo_map_measurableEquiv _ e₁ e₂).symm
      _ = mutualInfo (((P 0).prod
            ((Measure.pi fun j : Fin n ↦ P (Fin.succAbove 0 j)).map splitTail)).map
            fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) := by rw [hmap_eq]
      _ = mutualInfo (P 0) +
            mutualInfo ((Measure.pi fun j : Fin n ↦ P (Fin.succAbove 0 j)).map splitTail) :=
            mutualInfo_pairProd (P 0) _
      _ = mutualInfo (P 0) + ∑ j : Fin n, mutualInfo (P (Fin.succAbove 0 j)) := by
            rw [mutualInfo_piProd_aux n (fun j ↦ α (Fin.succAbove 0 j))
              (fun j ↦ β (Fin.succAbove 0 j)) (fun j ↦ P (Fin.succAbove 0 j))]
      _ = ∑ k : Fin (n + 1), mutualInfo (P k) :=
            (Fin.sum_univ_succAbove (fun k ↦ mutualInfo (P k)) 0).symm

/-- **$n$-fold independent stacking additivity** (`sections/experiments.tex`, line 67): the
mutual information of $n$ independent pairs $(X_k, Y_k) \sim P_k$ stacked coordinatewise equals
$\sum_{k=1}^n I(X_k; Y_k)$. -/
theorem mutualInfo_piProd {n : ℕ} {α : Fin n → Type*} {β : Fin n → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (P : ∀ k : Fin n, Measure (α k × β k)) [∀ k, IsProbabilityMeasure (P k)] :
    mutualInfo ((Measure.pi P).map fun z ↦ (fun k ↦ (z k).1, fun k ↦ (z k).2)) =
      ∑ k : Fin n, mutualInfo (P k) :=
  mutualInfo_piProd_aux n α β P

/-- **Independent replication scaling** (`sections/experiments.tex`, line 67): stacking $n$
independent identical copies of $P$ multiplies the mutual information by $n$ (in particular $5 I(P)$
for the 5-fold stacked Normal Mixture benchmark). -/
theorem mutualInfo_replicate (n : ℕ) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] :
    mutualInfo ((Measure.pi fun _ : Fin n ↦ P).map fun z ↦ (fun k ↦ (z k).1, fun k ↦ (z k).2)) =
      n * mutualInfo P := by
  rw [mutualInfo_piProd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Spurious noise, constant padding, and invertible transformation invariance**
(`sections/experiments.tex`, line 92): concatenating independent noise $\varepsilon_1 \sim \nu_1$,
$\varepsilon_2 \sim \nu_2$ and constant coordinates $c_1, c_2$ to $(X, Y) \sim P$, followed by
measurable equivalences $T_1, T_2$, leaves the mutual information unchanged. -/
theorem mutualInfo_append_noise_const_equiv {γ₁ γ₂ δ₁ δ₂ : Type*}
    [MeasurableSpace γ₁] [MeasurableSpace γ₂] [MeasurableSpace δ₁] [MeasurableSpace δ₂]
    (P : Measure (α₁ × β₁)) [IsProbabilityMeasure P]
    (ν₁ : Measure γ₁) (ν₂ : Measure γ₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (c₁ : δ₁) (c₂ : δ₂)
    (T₁ : (α₁ × γ₁ × δ₁) ≃ᵐ α₂) (T₂ : (β₁ × γ₂ × δ₂) ≃ᵐ β₂) :
    mutualInfo ((P.prod (ν₁.prod ν₂)).map fun z ↦
      (T₁ (z.1.1, z.2.1, c₁), T₂ (z.1.2, z.2.2, c₂))) = mutualInfo P := by
  let Pnoise : Measure ((γ₁ × δ₁) × (γ₂ × δ₂)) :=
    (ν₁.prod (Measure.dirac c₁)).prod (ν₂.prod (Measure.dirac c₂))
  have hmi_noise : mutualInfo Pnoise = 0 := mutualInfo_prod _ _
  let f₂ : γ₁ × γ₂ → (γ₁ × δ₁) × (γ₂ × δ₂) := fun g ↦ ((g.1, c₁), (g.2, c₂))
  have hf₂_meas : Measurable f₂ :=
    (measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const)
  have hf₂_map : (ν₁.prod ν₂).map f₂ = Pnoise := by
    refine (Measure.prod_eq fun u v hu hv ↦ ?_).symm
    rw [Measure.map_apply hf₂_meas (hu.prod hv), Measure.prod_apply (hf₂_meas (hu.prod hv))]
    have h1 : ∀ g₁ : γ₁,
        ν₂ (Prod.mk g₁ ⁻¹' (f₂ ⁻¹' (u ×ˢ v))) =
          (u.indicator (1 : γ₁ × δ₁ → ℝ≥0∞) (g₁, c₁)) * (ν₂.prod (Measure.dirac c₂)) v := by
      intro g₁
      rw [Measure.prod_apply hv]
      have h2 : ∀ g₂ : γ₂,
          (Measure.dirac c₂) (Prod.mk g₂ ⁻¹' v) =
            v.indicator (1 : γ₂ × δ₂ → ℝ≥0∞) (g₂, c₂) := by
        intro g₂
        rw [Measure.dirac_apply' _ (measurable_prodMk_left hv)]
        rfl
      simp_rw [h2]
      by_cases hgc : (g₁, c₁) ∈ u
      · have hpre : (Prod.mk g₁ ⁻¹' (f₂ ⁻¹' (u ×ˢ v))) =
            (fun g₂ : γ₂ ↦ (g₂, c₂)) ⁻¹' v := by
          ext g₂
          simp [f₂, hgc]
        have hv' : MeasurableSet ((fun g₂ : γ₂ ↦ (g₂, c₂)) ⁻¹' v) :=
          (measurable_id.prodMk measurable_const) hv
        rw [hpre, Set.indicator_of_mem hgc, Pi.one_apply, one_mul, ← lintegral_indicator_one hv']
        rfl
      · have hpre : (Prod.mk g₁ ⁻¹' (f₂ ⁻¹' (u ×ˢ v))) = ∅ := by
          ext g₂
          simp [f₂, hgc]
        rw [hpre, measure_empty, Set.indicator_of_notMem hgc, zero_mul]
    simp_rw [h1]
    have hmeas_ind : Measurable fun x : γ₁ ↦ u.indicator (1 : γ₁ × δ₁ → ℝ≥0∞) (x, c₁) :=
      (measurable_const.indicator hu).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hmeas_ind]
    congr 1
    rw [Measure.prod_apply hu]
    refine lintegral_congr_ae (ae_of_all _ fun g₁ ↦ ?_)
    dsimp only
    rw [Measure.dirac_apply' _ (measurable_prodMk_left hu)]
    rfl
  have hmap_prod : (P.prod (ν₁.prod ν₂)).map (Prod.map id f₂) = P.prod Pnoise := by
    have h0 := Measure.map_prod_map P (ν₁.prod ν₂) measurable_id hf₂_meas
    rw [Measure.map_id, hf₂_map] at h0
    exact h0.symm
  have hcomp : (fun z : (α₁ × β₁) × (γ₁ × γ₂) ↦
      (T₁ (z.1.1, z.2.1, c₁), T₂ (z.1.2, z.2.2, c₂))) =
      (Prod.map T₁ T₂ ∘ pairTransposeEquiv) ∘ Prod.map id f₂ := by
    ext ⟨⟨x, y⟩, ⟨g₁, g₂⟩⟩ <;> rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      ((T₁.measurable.prodMap T₂.measurable).comp pairTransposeEquiv.measurable).aemeasurable
      (measurable_id.prodMap hf₂_meas).aemeasurable,
    hmap_prod,
    ← AEMeasurable.map_map_of_aemeasurable (T₁.measurable.prodMap T₂.measurable).aemeasurable
      pairTransposeEquiv.measurable.aemeasurable,
    mutualInfo_map_measurableEquiv]
  change mutualInfo ((P.prod Pnoise).map fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) = mutualInfo P
  rw [mutualInfo_pairProd, hmi_noise, add_zero]

end BenchmarkInvariances

section EndToEndWitness

private noncomputable def blockFourMeasure : Measure (Fin 4 × Fin 4) :=
  (4⁻¹ : ℝ≥0) • Measure.dirac (0, 0) + (4⁻¹ : ℝ≥0) • Measure.dirac (1, 1) +
    (4⁻¹ : ℝ≥0) • Measure.dirac (2, 2) + (4⁻¹ : ℝ≥0) • Measure.dirac (3, 3)

private lemma blockFourMeasure_apply_singleton (z : Fin 4 × Fin 4) :
    blockFourMeasure {z} = if z.1 = z.2 then (4 : ℝ≥0∞)⁻¹ else 0 := by
  simp only [blockFourMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton z), Set.indicator_apply, Set.mem_singleton_iff]
  fin_cases z <;> norm_num

private instance instIsProbabilityMeasureBlockFourMeasure :
    IsProbabilityMeasure blockFourMeasure where
  measure_univ := by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp_rw [blockFourMeasure_apply_singleton]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four]
    norm_num
    rw [show (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4 * (4 : ℝ≥0∞)⁻¹ by ring]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma fst_blockFourMeasure_singleton (i : Fin 4) :
    blockFourMeasure.fst {i} = (4 : ℝ≥0∞)⁻¹ := by
  have hpre : (Prod.fst ⁻¹' ({i} : Set (Fin 4))) =
      ((Finset.univ.image fun j : Fin 4 ↦ (i, j)) : Set (Fin 4 × Fin 4)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [Measure.fst_apply (measurableSet_singleton i), hpre, ← sum_measure_singleton,
    Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
  simp_rw [blockFourMeasure_apply_singleton]
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num

private lemma snd_blockFourMeasure_singleton (j : Fin 4) :
    blockFourMeasure.snd {j} = (4 : ℝ≥0∞)⁻¹ := by
  have hpre : (Prod.snd ⁻¹' ({j} : Set (Fin 4))) =
      ((Finset.univ.image fun i : Fin 4 ↦ (i, j)) : Set (Fin 4 × Fin 4)) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [Measure.snd_apply (measurableSet_singleton j), hpre, ← sum_measure_singleton,
    Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
  simp_rw [blockFourMeasure_apply_singleton]
  rw [Fin.sum_univ_four]
  fin_cases j <;> norm_num

private def coarseQuantizer (i : Fin 4) : Bool :=
  decide (i.val < 2)

private lemma rnDeriv_singleton_of_ac {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ ν : Measure γ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (z : γ) (hν : ν {z} ≠ 0) :
    μ.rnDeriv ν z = μ {z} / ν {z} := by
  have h1 : (ν.withDensity (μ.rnDeriv ν)) {z} = μ {z} := by
    rw [Measure.withDensity_rnDeriv_eq μ ν hμν]
  rw [withDensity_apply _ (measurableSet_singleton z), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at h1
  rw [← h1, mul_comm (ν {z}) _, ENNReal.mul_div_cancel_right hν (measure_ne_top ν {z})]

private lemma ennreal_quarter_div_sixteenth :
    (4 : ℝ≥0∞)⁻¹ / ((4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹) = 4 := by
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    inv_inv, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

private lemma ennreal_quarter_div_eighth :
    (4 : ℝ≥0∞)⁻¹ / ((2 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹) = 2 := by
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    inv_inv, inv_inv, mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

/-- **End-to-end domain witness** on `Fin 4 × Fin 4` with binary quantization `Q(i) = (i < 2)`:
demonstrates that Predictive Quantization captures strictly positive mutual information
$0 < I(Q(X); Y) < I(X; Y) < \infty$, strictly reduces the proposal KL divergence
$\mathrm{KL}(P \Vert r_Q) < \mathrm{KL}(P \Vert P_X \otimes P_Y)$, strictly reduces the
optimal-critic exponential variance bound, and that adding a diagonal critic
$f(i, j) = \mathbf{1}_{i = j} \log 2$ strictly improves the PQ generative bound
$I_{r_Q}(P) < I_{\mathrm{criticTilt}(r_Q, f)}(P) < I(X; Y)$. -/
theorem exists_hybrid_pq_strict_improvement_witness :
    ∃ (P : Measure (Fin 4 × Fin 4)) (Q : Fin 4 → Bool) (f : Fin 4 × Fin 4 → ℝ),
      IsProbabilityMeasure P ∧
      0 < mutualInfoRV (Q ∘ Prod.fst) Prod.snd P ∧
      mutualInfoRV (Q ∘ Prod.fst) Prod.snd P < mutualInfo P ∧
      mutualInfo P ≠ ∞ ∧
      klDiv P (pqProposal P Q) < klDiv P (P.fst.prod P.snd) ∧
      Real.exp (klDiv P (pqProposal P Q)).toReal - 1 < Real.exp (mutualInfo P).toReal - 1 ∧
      variationalMILowerBound P (pqProposal P Q) <
        variationalMILowerBound P (criticTilt (pqProposal P Q) f) ∧
      variationalMILowerBound P (criticTilt (pqProposal P Q) f) < (mutualInfo P).toReal := by
  let P := blockFourMeasure
  let Q := coarseQuantizer
  have hP_fin : IsFiniteMeasure P := inferInstance
  have hP_ac : P ≪ P.fst.prod P.snd := by
    refine Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_
    rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff (Set.to_countable s)]
    intro z hzs
    have hz0 : (P.fst.prod P.snd) {z} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hzs) h0
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, fst_blockFourMeasure_singleton,
      snd_blockFourMeasure_singleton] at hz0
    norm_num at hz0
  have hmi_P : mutualInfo P = ENNReal.ofReal (Real.log 4) := by
    rw [mutualInfo_def, klDiv_of_ac_of_integrable hP_ac (Integrable.of_finite),
      probReal_univ, probReal_univ, add_sub_cancel_right]
    congr 1
    rw [integral_fintype Integrable.of_finite]
    have hterm : ∀ z : Fin 4 × Fin 4,
        P.real {z} • llr P (P.fst.prod P.snd) z =
          if z.1 = z.2 then (1 / 4 : ℝ) * Real.log 4 else 0 := by
      intro z
      rw [smul_eq_mul, Measure.real, blockFourMeasure_apply_singleton]
      split_ifs with h
      · have hrn : P.rnDeriv (P.fst.prod P.snd) z = 4 := by
          rw [rnDeriv_singleton_of_ac P (P.fst.prod P.snd) hP_ac z (by
            rw [← Set.singleton_prod_singleton, Measure.prod_prod, fst_blockFourMeasure_singleton,
              snd_blockFourMeasure_singleton]
            norm_num),
            blockFourMeasure_apply_singleton]
          simp only [h, ↓reduceIte]
          rw [← Set.singleton_prod_singleton, Measure.prod_prod, fst_blockFourMeasure_singleton,
            snd_blockFourMeasure_singleton]
          exact ennreal_quarter_div_sixteenth
        rw [llr_def]
        dsimp only
        rw [hrn]
        norm_num
      · simp
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four]
    norm_num
    ring
  have hmi_P_ne_top : mutualInfo P ≠ ∞ := by
    rw [hmi_P]
    exact ENNReal.ofReal_ne_top
  let PQ_joint := P.map (Prod.map Q id)
  have hPQ_prob : IsProbabilityMeasure PQ_joint := inferInstance
  have hPQ_fin : IsFiniteMeasure PQ_joint := inferInstance
  have hPQ_ac : PQ_joint ≪ PQ_joint.fst.prod PQ_joint.snd := by
    dsimp only [PQ_joint]
    rw [← map_prodMap_prod_marginals P (measurable_of_countable _)]
    exact absolutelyContinuous_map_prodMap_of_countable P (measurable_of_countable _)
  have hPQ_sing : ∀ w : Bool × Fin 4,
      PQ_joint {w} = if w.1 = decide (w.2.val < 2) then (4 : ℝ≥0∞)⁻¹ else 0 := by
    intro w
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w)]
    have hpre : Prod.map Q id ⁻¹' ({w} : Set (Bool × Fin 4)) =
        ((Finset.univ.filter fun x : Fin 4 × Fin 4 ↦ Prod.map Q id x = w) :
          Set (Fin 4 × Fin 4)) := by
      ext x
      simp
    rw [hpre, ← sum_measure_singleton]
    have hsum : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 × Fin 4 ↦ Prod.map Q id x = w), P {x} =
        ∑ x : Fin 4 × Fin 4, if Prod.map Q id x = w then P {x} else 0 := by
      rw [← Finset.sum_filter]
    rw [hsum]
    dsimp only [P]
    simp_rw [blockFourMeasure_apply_singleton]
    rw [Fintype.sum_prod_type]
    rcases w with ⟨b, y⟩
    fin_cases b <;> fin_cases y <;> simp [Fin.sum_univ_four, Q, coarseQuantizer]
  have hPQ_fst_sing : ∀ b : Bool, PQ_joint.fst {b} = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    have hpre : (Prod.fst ⁻¹' ({b} : Set Bool)) =
        ((Finset.univ.image fun y : Fin 4 ↦ (b, y)) : Set (Bool × Fin 4)) := by
      ext ⟨a, y⟩
      simp [eq_comm]
    rw [Measure.fst_apply (measurableSet_singleton b), hpre, ← sum_measure_singleton,
      Finset.sum_image (by intro a _ c _ h; exact (Prod.mk.inj h).2)]
    simp_rw [hPQ_sing]
    rw [Fin.sum_univ_four]
    fin_cases b <;> norm_num
    · rw [show (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 2 * (4 : ℝ≥0∞)⁻¹ by ring,
        show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    · rw [show (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 2 * (4 : ℝ≥0∞)⁻¹ by ring,
        show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hPQ_snd_sing : ∀ y : Fin 4, PQ_joint.snd {y} = (4 : ℝ≥0∞)⁻¹ := by
    intro y
    have hsnd_eq : PQ_joint.snd = P.snd := by
      rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_countable _)]
      rfl
    rw [hsnd_eq, snd_blockFourMeasure_singleton]
  have hmi_Q : mutualInfoRV (Q ∘ Prod.fst) Prod.snd P = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def, mutualInfo_def]
    have hmap_eq : (P.map fun ω ↦ ((Q ∘ Prod.fst) ω, Prod.snd ω)) = PQ_joint := rfl
    rw [hmap_eq, klDiv_of_ac_of_integrable hPQ_ac Integrable.of_finite,
      probReal_univ, probReal_univ, add_sub_cancel_right]
    congr 1
    rw [integral_fintype Integrable.of_finite]
    have hterm : ∀ w : Bool × Fin 4,
        PQ_joint.real {w} • llr PQ_joint (PQ_joint.fst.prod PQ_joint.snd) w =
          if w.1 = decide (w.2.val < 2) then (1 / 4 : ℝ) * Real.log 2 else 0 := by
      intro w
      rw [smul_eq_mul, Measure.real, hPQ_sing]
      split_ifs with h
      · have hrn : PQ_joint.rnDeriv (PQ_joint.fst.prod PQ_joint.snd) w = 2 := by
          rw [rnDeriv_singleton_of_ac PQ_joint (PQ_joint.fst.prod PQ_joint.snd) hPQ_ac w (by
            rw [← Set.singleton_prod_singleton, Measure.prod_prod, hPQ_fst_sing, hPQ_snd_sing]
            norm_num),
            hPQ_sing]
          simp only [h, ↓reduceIte]
          rw [← Set.singleton_prod_singleton, Measure.prod_prod, hPQ_fst_sing, hPQ_snd_sing]
          exact ennreal_quarter_div_eighth
        rw [llr_def]
        dsimp only
        rw [hrn]
        norm_num
      · simp
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fin.sum_univ_four]
    norm_num
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_log4 : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hmi_Q_pos : 0 < mutualInfoRV (Q ∘ Prod.fst) Prod.snd P := by
    rw [hmi_Q]
    exact ENNReal.ofReal_pos.mpr hlog2_pos
  have hmi_Q_lt : mutualInfoRV (Q ∘ Prod.fst) Prod.snd P < mutualInfo P := by
    rw [hmi_Q, hmi_P]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlog2_lt_log4
  let R := pqProposal P Q
  have hR_prob : IsProbabilityMeasure R :=
    isProbabilityMeasure_pqProposal P (measurable_of_countable _)
  have hR_fin : IsFiniteMeasure R := inferInstance
  have hkl_lt : klDiv P R < klDiv P (P.fst.prod P.snd) :=
    klDiv_pqProposal_lt_mutualInfo P (measurable_of_countable _) hmi_P_ne_top hmi_Q_pos
  have hvar_lt : Real.exp (klDiv P R).toReal - 1 < Real.exp (mutualInfo P).toReal - 1 := by
    have htoReal : (klDiv P R).toReal < (klDiv P (P.fst.prod P.snd)).toReal :=
      toReal_klDiv_pqProposal_lt P (measurable_of_countable _) hmi_P_ne_top hmi_Q_pos
    rw [← mutualInfo_def] at htoReal
    linarith [Real.exp_lt_exp.mpr htoReal]
  have hR_sing : ∀ z : Fin 4 × Fin 4,
      R {z} = if coarseQuantizer z.1 = decide (z.2.val < 2) then (8 : ℝ≥0∞)⁻¹ else 0 := by
    intro z
    dsimp only [R]
    rw [pqProposal_def, Measure.fitLaw_apply_singleton (measurable_of_countable _) z,
      map_prodMap_prod_marginals P (measurable_of_countable _),
      ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.prod_prod, Set.singleton_prod_singleton]
    change PQ_joint {(Q z.1, z.2)} / (PQ_joint.fst {Q z.1} * PQ_joint.snd {z.2}) *
      (P.fst {z.1} * P.snd {z.2}) = _
    rw [hPQ_sing, hPQ_fst_sing, hPQ_snd_sing, fst_blockFourMeasure_singleton,
      snd_blockFourMeasure_singleton]
    split_ifs with h
    · rw [ennreal_quarter_div_eighth, ← mul_assoc,
        show (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ from by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul],
        show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    · simp
  have hP_ac_R : P ≪ R := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hRs0 ↦ ?_
    rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff (Set.to_countable s)]
    intro z hzs
    have hzR0 : R {z} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hzs) hRs0
    by_cases hdiag : z.1 = z.2
    · have hq : coarseQuantizer z.1 = decide (z.2.val < 2) := by
        rw [hdiag, coarseQuantizer]
      rw [hR_sing] at hzR0
      simp only [hq, ↓reduceIte] at hzR0
      norm_num at hzR0
    · rw [blockFourMeasure_apply_singleton]
      simp only [hdiag, ↓reduceIte]
  let f : Fin 4 × Fin 4 → ℝ := fun z ↦ if z.1 = z.2 then Real.log 2 else 0
  have hZ_eq : criticPartition R f = 3 / 2 := by
    rw [criticPartition_def, integral_fintype Integrable.of_finite]
    have hterm : ∀ z : Fin 4 × Fin 4,
        R.real {z} • Real.exp (f z) =
          if coarseQuantizer z.1 = decide (z.2.val < 2) then
            (if z.1 = z.2 then (1 / 4 : ℝ) else (1 / 8 : ℝ))
          else 0 := by
      intro z
      rw [smul_eq_mul, Measure.real, hR_sing]
      split_ifs with hq hdiag
      · simp [f, hdiag, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      · simp [f, hdiag]
      · simp
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four]
    norm_num [coarseQuantizer]
  have hlb_R : variationalMILowerBound P R = Real.log 2 := by
    rw [variationalMILowerBound_pqProposal_eq_toReal P (measurable_of_countable _) hP_ac,
      hmi_Q, ENNReal.toReal_ofReal hlog2_pos.le]
  have hlb_Q : variationalMILowerBound P (criticTilt R f) = Real.log (8 / 3) := by
    rw [variationalMILowerBound_criticTilt_eq_add_unnormKL P R hP_ac_R
      (pqProposal_absolutelyContinuous P Q) Integrable.of_finite Integrable.of_finite
      Integrable.of_finite, hlb_R, unnormKL_def, hZ_eq, integral_fintype Integrable.of_finite]
    have hterm : ∀ z : Fin 4 × Fin 4,
        P.real {z} • f z = if z.1 = z.2 then (1 / 4 : ℝ) * Real.log 2 else 0 := by
      intro z
      rw [smul_eq_mul, Measure.real, blockFourMeasure_apply_singleton]
      split_ifs with h
      · simp [f, h]
      · simp
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    have hsum_f : (∑ x : Fin 4, ∑ x_1 : Fin 4,
        if x = x_1 then (1 / 4 : ℝ) * Real.log 2 else 0) = Real.log 2 := by
      simp only [Fin.sum_univ_four]
      norm_num
      ring
    rw [hsum_f, ← add_sub_assoc, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  refine ⟨P, Q, f, inferInstance, hmi_Q_pos, hmi_Q_lt, hmi_P_ne_top, hkl_lt, hvar_lt, ?_, ?_⟩
  · rw [hlb_R, hlb_Q]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [hlb_Q, hmi_P, ENNReal.toReal_ofReal (by positivity)]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end EndToEndWitness

end Papers.arxiv_2306_00608
