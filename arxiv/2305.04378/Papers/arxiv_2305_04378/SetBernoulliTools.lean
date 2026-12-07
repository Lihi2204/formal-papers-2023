module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.Asymptotics

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.DisjointOccurrence
import PaperLib.Probability.Percolation.ThinningSprinkling

/-!
# FKG, Disjoint-Witness BK, and Sprinkling Tools on `setBer`

Shared `setBer` percolation inequalities used across the bootstrap, line-growth, and L-shape
theorems:

1. **Harris–FKG and disjoint-support factorization**: stochastic monotonicity in $p$, Harris–FKG
   for finite intersections of upper sets, product factorization over pairwise disjoint supports,
   and FKG conditioning off a set of fixed lines whose complement-slice is decreasing.
2. **$m$-fold disjoint-witness BK inequality (`setBernoulli_real_disjoint_witnesses_le`)**:
   lifting `bernoulliHomMeasure_real_disjointOccurFin_le` to finite-box upper-set witnesses on
   `setBer(Set.univ, p)`.
3. **Union sprinkling and probability rescaling (`scaleUnit`)**: coupling independent `setBer`
   layers to `setBer(Set.univ, p)` for 2-layer and $k$-layer unions, and transferring
   `smallProbFilter` limits and stochastic orders under $p \mapsto c p$.

## Main declarations

- `Papers.arxiv_2305_04378.setBernoulli_real_mono_of_isUpperSet`,
  `Papers.arxiv_2305_04378.setBernoulli_real_biInter_ge_prod_of_isUpperSet`,
  `Papers.arxiv_2305_04378.setBernoulli_real_inter_eq_mul_of_restrict`,
  `Papers.arxiv_2305_04378.setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint`,
  `Papers.arxiv_2305_04378.setBernoulli_real_inter_le_mul_of_isUpperSet_of_lowerSlice`.
- `Papers.arxiv_2305_04378.disjointWitnessEvent`,
  `Papers.arxiv_2305_04378.setBernoulli_real_disjoint_witnesses_le`,
  `Papers.arxiv_2305_04378.setBernoulli_real_disjoint_witnesses_two_le`.
- `Papers.arxiv_2305_04378.map_union_setBernoulli`,
  `Papers.arxiv_2305_04378.setBernoulli_real_union_two_ge_of_isUpperSet`,
  `Papers.arxiv_2305_04378.setBernoulli_real_union_two_le_of_isUpperSet`,
  `Papers.arxiv_2305_04378.sprinkleIterProb`,
  `Papers.arxiv_2305_04378.map_iUnion_fin_setBernoulli`,
  `Papers.arxiv_2305_04378.setBernoulli_real_iUnion_fin_le_of_isUpperSet`,
  `Papers.arxiv_2305_04378.scaleUnit`,
  `Papers.arxiv_2305_04378.tendsto_scaleUnit_smallProbFilter`,
  `Papers.arxiv_2305_04378.withHighProb_comp_scaleUnit`,
  `Papers.arxiv_2305_04378.stochLe_comp_scaleUnit`,
  `Papers.arxiv_2305_04378.stochGe_comp_scaleUnit`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{sec-bp-lower}`, `\label{sec-L-infinite}`:
  Harris–FKG, disjoint-occurrence BK bounds, and sprinkling couplings.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset unitInterval

/-! ### 1. Harris–FKG, disjoint-support factorization, and lower-slice conditioning -/

section SetBernoulliFKGAndDisjoint

/-- Stochastic monotonicity for measurable increasing events on `setBer(u, p)` over any countable
index type. -/
theorem setBernoulli_real_mono_of_isUpperSet {ι : Type*} [Countable ι] (u : Set ι)
    {p q : unitInterval} (hpq : p ≤ q) {A : Set (Set ι)} (hA : IsUpperSet A)
    (hmA : MeasurableSet A) :
    (setBer(u, p)).real A ≤ (setBer(u, q)).real A := by
  let φ : (ι → Bool) → Set ι := fun ω ↦ {i ∈ u | ω i = true}
  have hmφ : Measurable φ := by
    refine Measurable.of_mem fun i ↦ ?_
    by_cases hiu : i ∈ u
    · have heq : (fun ω : ι → Bool ↦ i ∈ φ ω) = fun ω ↦ ω i = true := by
        ext ω; simp [φ, hiu]
      rw [heq]; exact (measurable_of_countable (· = true)).comp (measurable_pi_apply i)
    · have heq : (fun ω : ι → Bool ↦ i ∈ φ ω) = fun _ ↦ False := by
        ext ω; simp [φ, hiu]
      rw [heq]; exact measurable_const
  have hmono : Monotone φ := fun _ _ hle i hi ↦ ⟨hi.1, Bool.le_iff_imp.mp (hle i) hi.2⟩
  have hreal : ∀ r : unitInterval, (setBer(u, r)).real A =
      (bernoulliHomMeasure ι r).real (φ ⁻¹' A) := fun r ↦ by
    rw [← map_trueSetInter_bernoulliHomMeasure u r, measureReal_def, Measure.map_apply hmφ hmA,
      ← measureReal_def]
  rw [hreal p, hreal q]
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq (hA.preimage hmono) (hmA.preimage hmφ)

/-- **Finite-intersection Harris–FKG inequality** for measurable increasing events on
`setBer(u, p)` over a countable index set. -/
theorem setBernoulli_real_biInter_ge_prod_of_isUpperSet {ι α : Type*} [Countable ι]
    (u : Set ι) (p : unitInterval) (s : Finset α) {A : α → Set (Set ι)}
    (hA : ∀ i ∈ s, IsUpperSet (A i)) (hmA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∏ i ∈ s, (setBer(u, p)).real (A i) ≤ (setBer(u, p)).real (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [probReal_univ]
  | insert a t hat ih =>
    have hAa : IsUpperSet (A a) := hA a (Finset.mem_insert_self a t)
    have hmAa : MeasurableSet (A a) := hmA a (Finset.mem_insert_self a t)
    have hAt : ∀ i ∈ t, IsUpperSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hmAt : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hmA i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.set_biInter_insert]
    exact (mul_le_mul_of_nonneg_left (ih hAt hmAt) measureReal_nonneg).trans
      (setBernoulli_real_mul_le_inter_of_isUpperSet u p hAa
        (isUpperSet_iInter₂ hAt) hmAa (t.measurableSet_biInter hmAt))

/-- Factorization of two events depending only on disjoint subsets $v_1, v_2 \subseteq \iota$. -/
theorem setBernoulli_real_inter_eq_mul_of_restrict {ι : Type*} (u : Set ι) (p : unitInterval)
    {v₁ v₂ : Set ι} (hv : Disjoint v₁ v₂) {A B : Set (Set ι)}
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hA : ∀ S : Set ι, S ∈ A ↔ S ∩ v₁ ∈ A) (hB : ∀ S : Set ι, S ∈ B ↔ S ∩ v₂ ∈ B) :
    (setBer(u, p)).real (A ∩ B) = (setBer(u, p)).real A * (setBer(u, p)).real B := by
  have hind := indepFun_inter_setBernoulli u p hv
  have hpreA : (fun S : Set ι ↦ S ∩ v₁) ⁻¹' A = A := by
    ext S; exact (hA S).symm
  have hpreB : (fun S : Set ι ↦ S ∩ v₂) ⁻¹' B = B := by
    ext S; exact (hB S).symm
  have hm := hind.measure_inter_preimage_eq_mul A B hmA hmB
  rw [hpreA, hpreB] at hm
  have hreal := congrArg ENNReal.toReal hm
  simpa [measureReal_def, ENNReal.toReal_mul] using hreal

/-- Factorization over a finite family of events supported on pairwise disjoint regions
$V_i \subseteq \iota$. -/
theorem setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint {ι α : Type*} (u : Set ι)
    (p : unitInterval) (s : Finset α) {V : α → Set ι} {A : α → Set (Set ι)}
    (hdisj : (s : Set α).PairwiseDisjoint V) (hmA : ∀ i ∈ s, MeasurableSet (A i))
    (hdep : ∀ i ∈ s, ∀ S : Set ι, S ∈ A i ↔ S ∩ V i ∈ A i) :
    (setBer(u, p)).real (⋂ i ∈ s, A i) = ∏ i ∈ s, (setBer(u, p)).real (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [probReal_univ]
  | insert a t hat ih =>
    have hmAa : MeasurableSet (A a) := hmA a (Finset.mem_insert_self a t)
    have hAt : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hmA i (Finset.mem_insert_of_mem hi)
    have hdept : ∀ i ∈ t, ∀ S : Set ι, S ∈ A i ↔ S ∩ V i ∈ A i :=
      fun i hi ↦ hdep i (Finset.mem_insert_of_mem hi)
    have hdisj_t : (t : Set α).PairwiseDisjoint V :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    let v₂ : Set ι := ⋃ i ∈ t, V i
    have hv : Disjoint (V a) v₂ := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi hat).symm
    have hmB : MeasurableSet (⋂ i ∈ t, A i) := t.measurableSet_biInter hAt
    have hBdep : ∀ S : Set ι, S ∈ (⋂ i ∈ t, A i) ↔ S ∩ v₂ ∈ (⋂ i ∈ t, A i) := by
      intro S
      simp only [Set.mem_iInter]
      refine forall₂_congr fun i hi ↦ ?_
      have hsub : V i ⊆ v₂ := Set.subset_biUnion_of_mem hi
      have hinter : (S ∩ v₂) ∩ V i = S ∩ V i := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr hsub]
      rw [hdept i hi S, hdept i hi (S ∩ v₂), hinter]
    rw [Finset.set_biInter_insert, Finset.prod_insert hat,
      setBernoulli_real_inter_eq_mul_of_restrict u p hv hmAa hmB
        (hdep a (Finset.mem_insert_self a t)) hBdep,
      ih hdisj_t hAt hdept]

/-- **FKG conditioning off a set of fixed coordinates**: over a countable index set $\iota$, if
$E$ is an increasing measurable event depending only on $L^c$ and $F$ is measurable and decreasing
on $L^c$ for every fixed configuration on $L$, then $\mathbb{P}(E \cap F) \le
\mathbb{P}(E)\,\mathbb{P}(F)$. -/
theorem setBernoulli_real_inter_le_mul_of_isUpperSet_of_lowerSlice {ι : Type*} [Countable ι]
    (L : Set ι) (p : unitInterval) {E F : Set (Set ι)} (hmE : MeasurableSet E)
    (hmF : MeasurableSet F) (hEu : IsUpperSet E) (hE_dep : ∀ S : Set ι, S ∈ E ↔ S ∩ Lᶜ ∈ E)
    (hF_lower : ∀ S T : Set ι, S ∩ L = T ∩ L → S ∩ Lᶜ ⊆ T ∩ Lᶜ → T ∈ F → S ∈ F) :
    (setBer((Set.univ : Set ι), p)).real (E ∩ F) ≤
      (setBer((Set.univ : Set ι), p)).real E * (setBer((Set.univ : Set ι), p)).real F := by
  classical
  let τ : (ι → Bool) ≃ᵐ Set ι := trueSetMeasurableEquiv ι
  let σL : (ι → Bool) ≃ᵐ (L → Bool) × ((Lᶜ : Set ι) → Bool) := splitSetMeasurableEquiv L
  let φ : (L → Bool) × ((Lᶜ : Set ι) → Bool) ≃ᵐ Set ι := σL.symm.trans τ
  let μ₁ : Measure (L → Bool) := bernoulliHomMeasure L p
  let μ₂ : Measure ((Lᶜ : Set ι) → Bool) := bernoulliHomMeasure (Lᶜ : Set ι) p
  have hmp_split : MeasurePreserving σL (bernoulliHomMeasure ι p) (μ₁.prod μ₂) :=
    measurePreserving_splitSetMeasurableEquiv (fun _ ↦ p) L
  have hmap_φ : (μ₁.prod μ₂).map φ = setBer((Set.univ : Set ι), p) := by
    change (μ₁.prod μ₂).map (τ ∘ σL.symm) = setBer((Set.univ : Set ι), p)
    rw [← Measure.map_map τ.measurable σL.symm.measurable, hmp_split.symm.map_eq,
      map_trueSetMeasurableEquiv_bernoulliHomMeasure]
  have hφ_apply : ∀ z : (L → Bool) × ((Lᶜ : Set ι) → Bool),
      φ z = {i : ι | if hi : i ∈ L then z.1 ⟨i, hi⟩ = true else z.2 ⟨i, hi⟩ = true} := by
    intro z; ext i
    change i ∈ τ (σL.symm z) ↔ _
    rw [trueSetMeasurableEquiv_apply]
    by_cases hi : i ∈ L
    · simp only [Set.mem_ofPred_eq, hi, ↓reduceDIte]
      change σL.symm z i = true ↔ z.1 ⟨i, hi⟩ = true
      rw [splitSetMeasurableEquiv_symm_apply_of_mem L z hi]
    · simp only [Set.mem_ofPred_eq, hi, ↓reduceDIte]
      change σL.symm z i = true ↔ z.2 ⟨i, hi⟩ = true
      rw [splitSetMeasurableEquiv_symm_apply_of_notMem L z hi]
  have hφ_inter_L : ∀ (ω₁ ω₁' : L → Bool) (ω₂ ω₂' : (Lᶜ : Set ι) → Bool),
      φ (ω₁, ω₂) ∩ L = φ (ω₁, ω₂') ∩ L := by
    intro ω₁ _ ω₂ ω₂'; ext i
    by_cases hi : i ∈ L <;> simp [hφ_apply, hi]
  have hφ_mono_Lc : ∀ (ω₁ : L → Bool) {ω₂ ω₂' : (Lᶜ : Set ι) → Bool},
      ω₂ ≤ ω₂' → φ (ω₁, ω₂) ∩ Lᶜ ⊆ φ (ω₁, ω₂') ∩ Lᶜ := by
    intro ω₁ ω₂ ω₂' hle i hi
    rcases hi with ⟨hiφ, hiLc⟩
    refine ⟨?_, hiLc⟩
    have hiL : i ∉ L := hiLc
    rw [hφ_apply, Set.mem_ofPred_eq] at hiφ ⊢
    simp only [hiL, ↓reduceDIte] at hiφ ⊢
    exact Bool.eq_true_of_true_le (hiφ ▸ hle ⟨i, hiLc⟩)
  let E₂ : Set ((Lᶜ : Set ι) → Bool) := {ω₂ | φ (fun _ ↦ false, ω₂) ∈ E}
  have hmE₂ : MeasurableSet E₂ :=
    hmE.preimage (φ.measurable.comp (measurable_const.prodMk measurable_id))
  have hE₂_upper : IsUpperSet E₂ := by
    intro ω₂ ω₂' hle hω₂
    change φ (fun _ ↦ false, ω₂') ∈ E
    change φ (fun _ ↦ false, ω₂) ∈ E at hω₂
    rw [hE_dep] at hω₂ ⊢
    exact hEu (hφ_mono_Lc (fun _ ↦ false) hle) hω₂
  have hφE : φ ⁻¹' E = Set.univ ×ˢ E₂ := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, E₂, Set.mem_ofPred_eq]
    rw [hE_dep (φ (ω₁, ω₂)), hE_dep (φ (fun _ ↦ false, ω₂))]
    have heq : φ (ω₁, ω₂) ∩ Lᶜ = φ (fun _ ↦ false, ω₂) ∩ Lᶜ := by
      ext i
      by_cases hi : i ∈ L <;> simp [hφ_apply, hi]
    rw [heq]
  let F' : Set ((L → Bool) × ((Lᶜ : Set ι) → Bool)) := φ ⁻¹' F
  have hmF' : MeasurableSet F' := hmF.preimage φ.measurable
  have hslice_lower : ∀ ω₁ : L → Bool, IsLowerSet (Prod.mk ω₁ ⁻¹' F') := by
    intro ω₁ ω₂ ω₂' hle hω₂
    change φ (ω₁, ω₂') ∈ F
    change φ (ω₁, ω₂) ∈ F at hω₂
    exact hF_lower (φ (ω₁, ω₂')) (φ (ω₁, ω₂)) (hφ_inter_L ω₁ ω₁ ω₂' ω₂)
      (hφ_mono_Lc ω₁ hle) hω₂
  have hslice_meas : ∀ ω₁ : L → Bool, MeasurableSet (Prod.mk ω₁ ⁻¹' F') := fun ω₁ ↦
    hmF'.preimage (measurable_const.prodMk measurable_id)
  have hprod_le : ∀ ω₁ : L → Bool,
      μ₂ (E₂ ∩ (Prod.mk ω₁ ⁻¹' F')) ≤ μ₂ E₂ * μ₂ (Prod.mk ω₁ ⁻¹' F') := fun ω₁ ↦ by
    simpa [μ₂, bernoulliHomMeasure_def] using
      bernoulliProdMeasure_inter_le_mul_of_isUpperSet_of_isLowerSet (fun _ ↦ p)
        hE₂_upper (hslice_lower ω₁) hmE₂ (hslice_meas ω₁)
  have hslice_inter : ∀ ω₁ : L → Bool,
      Prod.mk ω₁ ⁻¹' ((Set.univ ×ˢ E₂) ∩ F') = E₂ ∩ (Prod.mk ω₁ ⁻¹' F') := fun ω₁ ↦ by
    ext ω₂; simp
  have hmeas_int : (μ₁.prod μ₂) ((Set.univ ×ˢ E₂) ∩ F') ≤
      (μ₁.prod μ₂) (Set.univ ×ˢ E₂) * (μ₁.prod μ₂) F' := by
    rw [Measure.prod_apply ((MeasurableSet.univ.prod hmE₂).inter hmF'),
      Measure.prod_apply hmF', Measure.prod_prod, measure_univ, one_mul]
    calc
      ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' ((Set.univ ×ˢ E₂) ∩ F')) ∂μ₁
        = ∫⁻ ω₁, μ₂ (E₂ ∩ (Prod.mk ω₁ ⁻¹' F')) ∂μ₁ := by simp_rw [hslice_inter]
      _ ≤ ∫⁻ ω₁, μ₂ E₂ * μ₂ (Prod.mk ω₁ ⁻¹' F') ∂μ₁ := lintegral_mono hprod_le
      _ = μ₂ E₂ * ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' F') ∂μ₁ := lintegral_const_mul' _ _ (measure_ne_top _ _)
  have hreal_set : ∀ S : Set (Set ι), MeasurableSet S →
      (setBer((Set.univ : Set ι), p)).real S = (μ₁.prod μ₂).real (φ ⁻¹' S) := fun S hmS ↦ by
    rw [← hmap_φ, measureReal_def, Measure.map_apply φ.measurable hmS, ← measureReal_def]
  rw [hreal_set (E ∩ F) (hmE.inter hmF), hreal_set E hmE, hreal_set F hmF,
    Set.preimage_inter, hφE]
  have hfin : (μ₁.prod μ₂) (Set.univ ×ˢ E₂) * (μ₁.prod μ₂) F' ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have htoReal := ENNReal.toReal_mono hfin hmeas_int
  simpa [measureReal_def, ENNReal.toReal_mul] using htoReal

end SetBernoulliFKGAndDisjoint

/-! ### 2. Finite-box disjoint-witness BK inequality -/

section DisjointWitnessBK

/-- Finite-box $m$-fold disjoint-witness occurrence event: there exist pairwise disjoint finite
witnesses $W_0, \dots, W_{m-1} \subseteq F \cap S$ with $W_r \in E_r$. -/
def disjointWitnessEvent {ι : Type*} (F : Finset ι) (m : ℕ) (E : Fin m → Set (Set ι)) :
    Set (Set ι) :=
  {S : Set ι | ∃ W : Fin m → Finset ι, (∀ r, W r ⊆ F) ∧ Pairwise (Function.onFun Disjoint W) ∧
    (∀ r, (W r : Set ι) ⊆ S) ∧ ∀ r, (W r : Set ι) ∈ E r}

theorem disjointWitnessEvent_def {ι : Type*} (F : Finset ι) (m : ℕ) (E : Fin m → Set (Set ι)) :
    disjointWitnessEvent F m E =
      {S : Set ι | ∃ W : Fin m → Finset ι, (∀ r, W r ⊆ F) ∧ Pairwise (Function.onFun Disjoint W) ∧
        (∀ r, (W r : Set ι) ⊆ S) ∧ ∀ r, (W r : Set ι) ∈ E r} := by
  rfl

theorem measurableSet_disjointWitnessEvent {ι : Type*} (F : Finset ι) (m : ℕ)
    (E : Fin m → Set (Set ι)) :
    MeasurableSet (disjointWitnessEvent F m E) := by
  classical
  let Sub : Type _ := {K : Finset ι // K ∈ F.powerset}
  let valid : (Fin m → Sub) → Prop :=
    fun W ↦ Pairwise (Function.onFun Disjoint fun r ↦ (W r).1) ∧ ∀ r, ((W r).1 : Set ι) ∈ E r
  have heq : disjointWitnessEvent F m E =
      ⋃ W ∈ Finset.univ.filter valid, ⋂ r : Fin m, {S : Set ι | ((W r).1 : Set ι) ⊆ S} := by
    ext S
    simp only [disjointWitnessEvent_def, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_iInter, valid]
    refine ⟨?_, ?_⟩
    · rintro ⟨W, hWF, hWdisj, hWS, hWE⟩
      refine ⟨fun r ↦ ⟨W r, Finset.mem_powerset.mpr (hWF r)⟩, ⟨hWdisj, hWE⟩, hWS⟩
    · rintro ⟨W, ⟨hWdisj, hWE⟩, hWS⟩
      exact ⟨fun r ↦ (W r).1, fun r ↦ Finset.mem_powerset.mp (W r).2, hWdisj, hWS, hWE⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun W _ ↦
    MeasurableSet.iInter fun r ↦ measurableSet_subset_finset (W r).1

/-- **$m$-fold finite-box BK inequality** on `setBer(Set.univ, p)`: for increasing events
$E_0, \dots, E_{m-1}$ depending only on $F : \mathrm{Finset}\;\iota$,
$\mathbb{P}(\mathrm{disjointWitnessEvent}\;F\;m\;E) \le \prod_{r=0}^{m-1} \mathbb{P}(E_r)$. -/
theorem setBernoulli_real_disjoint_witnesses_le {ι : Type*} (F : Finset ι) (p : unitInterval)
    (m : ℕ) {E : Fin m → Set (Set ι)} (hupper : ∀ r, IsUpperSet (E r))
    (hdep : ∀ r (S : Set ι), S ∈ E r ↔ S ∩ (F : Set ι) ∈ E r) :
    (setBer((Set.univ : Set ι), p)).real (disjointWitnessEvent F m E) ≤
      ∏ r : Fin m, (setBer((Set.univ : Set ι), p)).real (E r) := by
  classical
  let τ : (ι → Bool) ≃ᵐ Set ι := trueSetMeasurableEquiv ι
  let φ : (ι → Bool) → (F → Bool) := (F : Set ι).domRestrict
  let ψ : (F → Bool) → Set ι := fun ω ↦ {i : ι | ∃ hi : i ∈ (F : Set ι), ω ⟨i, hi⟩ = true}
  let A : Fin m → Set (F → Bool) := fun r ↦ {ω : F → Bool | ψ ω ∈ E r}
  have hA_upper : ∀ r, IsUpperSet (A r) := fun r ω ω' hle hω ↦ by
    refine hupper r (fun i hi' ↦ ?_) hω
    rcases hi' with ⟨hi, hti⟩
    exact ⟨hi, Bool.eq_true_of_true_le (hti ▸ hle ⟨i, hi⟩)⟩
  have hψφ : ∀ ω : ι → Bool, ψ (φ ω) = τ ω ∩ (F : Set ι) := fun ω ↦ by
    ext i
    simp only [ψ, φ, τ, Set.domRestrict_apply, Set.mem_ofPred_eq, Set.mem_inter_iff,
      trueSetMeasurableEquiv_apply, Finset.mem_coe]
    exact ⟨fun ⟨hi, h⟩ ↦ ⟨h, hi⟩, fun ⟨h, hi⟩ ↦ ⟨hi, h⟩⟩
  have hpreE : ∀ r, τ ⁻¹' (E r) = φ ⁻¹' (A r) := fun r ↦ by
    ext ω
    simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, hψφ]
    exact hdep r (τ ω)
  have hpreW : τ ⁻¹' (disjointWitnessEvent F m E) = φ ⁻¹' (disjointOccurFin m A) := by
    ext ω
    rw [Set.mem_preimage, Set.mem_preimage, mem_disjointOccurFin_iff_of_isUpperSet hA_upper,
      disjointWitnessEvent_def, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨W, hWF, hWdisj, hWS, hWE⟩
      let K : Fin m → Set F := fun r ↦ {x : F | (x : ι) ∈ W r}
      have hψK : ∀ r, ψ (indicatorConfig (K r)) = (W r : Set ι) := fun r ↦ by
        ext i; simp only [ψ, Set.mem_ofPred_eq, indicatorConfig_apply_eq_true, K, Finset.mem_coe]
        exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨hWF r hi, hi⟩⟩
      refine ⟨K, fun r x hx ↦ ?_, fun r s hrs ↦ ?_, fun r ↦ ?_⟩
      · change φ ω x = true
        change (x : ι) ∈ W r at hx
        have hxτ : (x : ι) ∈ τ ω := hWS r hx
        simpa [τ, trueSetMeasurableEquiv_apply, φ] using hxτ
      · rw [Function.onFun, Set.disjoint_left]
        intro x hxr hxs
        exact Finset.disjoint_left.mp (hWdisj hrs) hxr hxs
      · change ψ (indicatorConfig (K r)) ∈ E r
        rw [hψK r]
        exact hWE r
    · rintro ⟨K, hKω, hKdisj, hKA⟩
      let Kf : Fin m → Finset F := fun r ↦ (Set.toFinite (K r)).toFinset
      let W : Fin m → Finset ι := fun r ↦ (Kf r).image Subtype.val
      have hψK : ∀ r, ψ (indicatorConfig (K r)) = (W r : Set ι) := fun r ↦ by
        ext i; simp only [ψ, Set.mem_ofPred_eq, indicatorConfig_apply_eq_true, W, Finset.coe_image,
          Kf, Set.Finite.coe_toFinset, Set.mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, Finset.mem_coe]
      refine ⟨W, fun r i hi ↦ ?_, fun r s hrs ↦ ?_, fun r i hi ↦ ?_, fun r ↦ ?_⟩
      · simp only [W, Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right] at hi
        exact hi.1
      · rw [Function.onFun, Finset.disjoint_left]
        intro i hir his
        simp only [W, Finset.mem_image, Kf, Set.Finite.mem_toFinset] at hir his
        obtain ⟨x, hxK, rfl⟩ := hir
        obtain ⟨y, hyK, hyx⟩ := his
        have hxy : x = y := Subtype.ext hyx.symm
        exact Set.disjoint_left.mp (hKdisj hrs) hxK (hxy ▸ hyK)
      · dsimp only [W] at hi
        rw [Finset.mem_coe, Finset.mem_image] at hi
        obtain ⟨x, hx, rfl⟩ := hi
        have hx' : x ∈ K r := (Set.Finite.mem_toFinset _).mp hx
        have hopen : φ ω x = true := hKω r hx'
        simpa [τ, trueSetMeasurableEquiv_apply, φ] using hopen
      · rw [← hψK r]
        exact hKA r
  have hmφ : Measurable φ := Set.measurable_restrict (F : Set ι)
  have hmap_τ : (bernoulliHomMeasure ι p).map τ = setBer((Set.univ : Set ι), p) :=
    map_trueSetMeasurableEquiv_bernoulliHomMeasure ι p
  have hmap_φ : (bernoulliHomMeasure ι p).map φ = bernoulliHomMeasure F p := by
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_domRestrict_bernoulliProdMeasure (fun _ ↦ p) (F : Set ι)
  have hmA : ∀ r, MeasurableSet (A r) := fun r ↦ Set.Countable.measurableSet (Set.to_countable _)
  have hm_disj : MeasurableSet (disjointOccurFin m A) :=
    Set.Countable.measurableSet (Set.to_countable _)
  have hm_Er : ∀ r, MeasurableSet (E r) := fun r ↦ by
    have hm_pre : MeasurableSet (τ ⁻¹' (E r)) := by rw [hpreE r]; exact (hmA r).preimage hmφ
    have hinv : E r = τ.symm ⁻¹' (τ ⁻¹' (E r)) := by ext S; simp
    rw [hinv]
    exact hm_pre.preimage τ.symm.measurable
  have hprob_Er : ∀ r, (setBer((Set.univ : Set ι), p)).real (E r) =
      (bernoulliHomMeasure F p).real (A r) := fun r ↦ by
    rw [← hmap_τ, ← hmap_φ]; simp_rw [measureReal_def]
    rw [Measure.map_apply τ.measurable (hm_Er r), Measure.map_apply hmφ (hmA r), hpreE r]
  have hprob_W : (setBer((Set.univ : Set ι), p)).real (disjointWitnessEvent F m E) =
      (bernoulliHomMeasure F p).real (disjointOccurFin m A) := by
    rw [← hmap_τ, ← hmap_φ]; simp_rw [measureReal_def]
    rw [Measure.map_apply τ.measurable (measurableSet_disjointWitnessEvent F m E),
      Measure.map_apply hmφ hm_disj, hpreW]
  rw [hprob_W]
  simp_rw [hprob_Er]
  exact bernoulliHomMeasure_real_disjointOccurFin_le p hA_upper

/-- Binary finite-box BK inequality on `setBer(Set.univ, p)`. -/
theorem setBernoulli_real_disjoint_witnesses_two_le {ι : Type*} (F : Finset ι) (p : unitInterval)
    {E₁ E₂ : Set (Set ι)} (h1u : IsUpperSet E₁) (h2u : IsUpperSet E₂)
    (h1dep : ∀ S : Set ι, S ∈ E₁ ↔ S ∩ (F : Set ι) ∈ E₁)
    (h2dep : ∀ S : Set ι, S ∈ E₂ ↔ S ∩ (F : Set ι) ∈ E₂) :
    (setBer((Set.univ : Set ι), p)).real
        {S : Set ι | ∃ W₁ W₂ : Finset ι, W₁ ⊆ F ∧ W₂ ⊆ F ∧ Disjoint W₁ W₂ ∧
          (W₁ : Set ι) ⊆ S ∧ (W₂ : Set ι) ⊆ S ∧ (W₁ : Set ι) ∈ E₁ ∧ (W₂ : Set ι) ∈ E₂} ≤
      (setBer((Set.univ : Set ι), p)).real E₁ * (setBer((Set.univ : Set ι), p)).real E₂ := by
  let E : Fin 2 → Set (Set ι) := ![E₁, E₂]
  have hupper : ∀ r, IsUpperSet (E r) := fun r ↦ by fin_cases r <;> assumption
  have hdep : ∀ r S, S ∈ E r ↔ S ∩ (F : Set ι) ∈ E r := fun r S ↦ by
    fin_cases r
    · exact h1dep S
    · exact h2dep S
  have heq : {S : Set ι | ∃ W₁ W₂ : Finset ι, W₁ ⊆ F ∧ W₂ ⊆ F ∧ Disjoint W₁ W₂ ∧
      (W₁ : Set ι) ⊆ S ∧ (W₂ : Set ι) ⊆ S ∧ (W₁ : Set ι) ∈ E₁ ∧ (W₂ : Set ι) ∈ E₂} =
      disjointWitnessEvent F 2 E := by
    ext S
    simp only [Set.mem_ofPred_eq, disjointWitnessEvent_def]
    refine ⟨?_, ?_⟩
    · rintro ⟨W₁, W₂, h1F, h2F, h12, h1S, h2S, h1E, h2E⟩
      refine ⟨![W₁, W₂], fun r ↦ by fin_cases r <;> assumption, fun r s hrs ↦ ?_,
        fun r ↦ by fin_cases r <;> assumption, fun r ↦ by fin_cases r <;> assumption⟩
      fin_cases r <;> fin_cases s
      · exact (hrs rfl).elim
      · exact h12
      · exact h12.symm
      · exact (hrs rfl).elim
    · rintro ⟨W, hWF, hWdisj, hWS, hWE⟩
      exact ⟨W 0, W 1, hWF 0, hWF 1, hWdisj (by decide), hWS 0, hWS 1, hWE 0, hWE 1⟩
  rw [heq]
  have hbk := setBernoulli_real_disjoint_witnesses_le F p 2 hupper hdep
  simpa [E, Fin.prod_univ_two] using hbk

end DisjointWitnessBK

/-! ### 3. Union sprinkling couplings and probability rescaling (`scaleUnit`) -/

section SprinklingAndScale

/-- **Two-layer sprinkling pushforward**: the coordinatewise union of independent `setBer(univ, p₁)`
and `setBer(univ, p₂)` configurations has distribution `setBer(univ, q)` whenever
$p_1 + (1 - p_1) p_2 = q$. -/
theorem map_union_setBernoulli {ι : Type*} {p₁ p₂ q : unitInterval}
    (hq : (p₁ : ℝ) + (1 - (p₁ : ℝ)) * (p₂ : ℝ) = (q : ℝ)) :
    ((setBer((Set.univ : Set ι), p₁)).prod (setBer((Set.univ : Set ι), p₂))).map
        (fun z : Set ι × Set ι ↦ z.1 ∪ z.2) =
      setBer((Set.univ : Set ι), q) := by
  let τ : (ι → Bool) ≃ᵐ Set ι := trueSetMeasurableEquiv ι
  have hmp1 : (bernoulliHomMeasure ι p₁).map τ = setBer((Set.univ : Set ι), p₁) :=
    map_trueSetMeasurableEquiv_bernoulliHomMeasure ι p₁
  have hmp2 : (bernoulliHomMeasure ι p₂).map τ = setBer((Set.univ : Set ι), p₂) :=
    map_trueSetMeasurableEquiv_bernoulliHomMeasure ι p₂
  have hprod_eq : ((bernoulliHomMeasure ι p₁).prod (bernoulliHomMeasure ι p₂)).map
      (Prod.map τ τ) =
      (setBer((Set.univ : Set ι), p₁)).prod (setBer((Set.univ : Set ι), p₂)) := by
    rw [← hmp1, ← hmp2, Measure.map_prod_map _ _ τ.measurable τ.measurable]
  have hm_union : Measurable (fun z : Set ι × Set ι ↦ z.1 ∪ z.2) :=
    measurable_fst.union measurable_snd
  have hm_or : Measurable (fun z : (ι → Bool) × (ι → Bool) ↦ fun i : ι ↦ z.1 i || z.2 i) :=
    Measurable.of_eval fun i ↦ by
      change Measurable
        ((fun b : Bool × Bool ↦ b.1 || b.2) ∘ fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i))
      exact (measurable_of_countable (fun b : Bool × Bool ↦ b.1 || b.2)).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
  have hcomp : (fun z : Set ι × Set ι ↦ z.1 ∪ z.2) ∘ Prod.map τ τ =
      τ ∘ (fun z : (ι → Bool) × (ι → Bool) ↦ fun i : ι ↦ z.1 i || z.2 i) := by
    ext ⟨ω₁, ω₂⟩ i
    simp [τ, trueSetMeasurableEquiv_apply]
  rw [← hprod_eq, Measure.map_map hm_union (τ.measurable.prodMap τ.measurable), hcomp,
    ← Measure.map_map τ.measurable hm_or, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
    map_snd_sprinklingMap_bernoulliProdMeasure (p := fun _ ↦ q) (fun _ ↦ hq),
    ← bernoulliHomMeasure_def, map_trueSetMeasurableEquiv_bernoulliHomMeasure]

/-- Two-layer sprinkling lower bound for an increasing event $A$: if $p_1 + (1 - p_1) p_2 \le q$
and $B \subseteq \{(S_1, S_2) \mid S_1 \cup S_2 \in A\}$, then
$\mathbb{P}_{p_1} \otimes \mathbb{P}_{p_2}(B) \le \mathbb{P}_q(A)$. -/
theorem setBernoulli_real_union_two_ge_of_isUpperSet {ι : Type*} [Countable ι]
    {p₁ p₂ q : unitInterval} (hq : (p₁ : ℝ) + (1 - (p₁ : ℝ)) * (p₂ : ℝ) ≤ (q : ℝ))
    {A : Set (Set ι)} (hA : IsUpperSet A) (hmA : MeasurableSet A)
    {B : Set (Set ι × Set ι)} (hBA : ∀ S₁ S₂ : Set ι, (S₁, S₂) ∈ B → S₁ ∪ S₂ ∈ A) :
    ((setBer((Set.univ : Set ι), p₁)).prod (setBer((Set.univ : Set ι), p₂))).real B ≤
      (setBer((Set.univ : Set ι), q)).real A := by
  let q₀_val : ℝ := (p₁ : ℝ) + (1 - (p₁ : ℝ)) * (p₂ : ℝ)
  have hq₀_nn : 0 ≤ q₀_val := by
    dsimp only [q₀_val]
    exact add_nonneg p₁.2.1 (mul_nonneg (sub_nonneg.mpr p₁.2.2) p₂.2.1)
  have hq₀_le1 : q₀_val ≤ 1 := hq.trans q.2.2
  let q₀ : unitInterval := ⟨q₀_val, hq₀_nn, hq₀_le1⟩
  have hq₀_le_q : q₀ ≤ q := hq
  have hmono := setBernoulli_real_mono_of_isUpperSet Set.univ hq₀_le_q hA hmA
  have hm_union : Measurable (fun z : Set ι × Set ι ↦ z.1 ∪ z.2) :=
    measurable_fst.union measurable_snd
  have hmap := map_union_setBernoulli (ι := ι) (p₁ := p₁) (p₂ := p₂) (q := q₀) rfl
  have hsub : B ⊆ (fun z : Set ι × Set ι ↦ z.1 ∪ z.2) ⁻¹' A := fun ⟨S₁, S₂⟩ hB ↦ hBA S₁ S₂ hB
  have hB_le : ((setBer((Set.univ : Set ι), p₁)).prod (setBer((Set.univ : Set ι), p₂))).real B ≤
      (setBer((Set.univ : Set ι), q₀)).real A := by
    calc
      ((setBer((Set.univ : Set ι), p₁)).prod (setBer((Set.univ : Set ι), p₂))).real B
        ≤ ((setBer((Set.univ : Set ι), p₁)).prod (setBer((Set.univ : Set ι), p₂))).real
            ((fun z : Set ι × Set ι ↦ z.1 ∪ z.2) ⁻¹' A) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ = (setBer((Set.univ : Set ι), q₀)).real A := by
          rw [← hmap]; simp_rw [measureReal_def]; rw [Measure.map_apply hm_union hmA]
  exact hB_le.trans hmono

/-- Two-layer sprinkling upper bound on the complement of an increasing event $A$: if
$p_1 + (1 - p_1) p_2 \le q$ and $S_1 \cup S_2 \notin A \implies (S_1, S_2) \in B$, then
$\mathbb{P}_q(A^c) \le \mathbb{P}_{p_1} \otimes \mathbb{P}_{p_2}(B)$. -/
theorem setBernoulli_real_union_two_le_of_isUpperSet {ι : Type*} [Countable ι]
    {p₁ p₂ q : unitInterval} (hq : (p₁ : ℝ) + (1 - (p₁ : ℝ)) * (p₂ : ℝ) ≤ (q : ℝ))
    {A : Set (Set ι)} (hA : IsUpperSet A) (hmA : MeasurableSet A)
    {B : Set (Set ι × Set ι)} (hmB : MeasurableSet B)
    (hAB : ∀ S₁ S₂ : Set ι, S₁ ∪ S₂ ∉ A → (S₁, S₂) ∈ B) :
    (setBer((Set.univ : Set ι), q)).real Aᶜ ≤
      ((setBer((Set.univ : Set ι), p₁)).prod (setBer((Set.univ : Set ι), p₂))).real B := by
  have hge := setBernoulli_real_union_two_ge_of_isUpperSet hq hA hmA (B := Bᶜ) fun S₁ S₂ hBc ↦
    by_contra fun hnot ↦ hBc (hAB S₁ S₂ hnot)
  rw [probReal_compl_eq_one_sub hmA]
  rw [probReal_compl_eq_one_sub hmB] at hge
  linarith

/-- Effective probability parameter $1 - (1 - p')^k \in [0, 1]$ of the union of $k$ independent
`setBer(Set.univ, p')` layers. -/
noncomputable def sprinkleIterProb (p' : unitInterval) (k : ℕ) : unitInterval :=
  ⟨1 - (1 - (p' : ℝ)) ^ k,
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p'.2.2) (sub_le_self 1 p'.2.1)),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr p'.2.2) k)⟩

@[simp]
theorem coe_sprinkleIterProb (p' : unitInterval) (k : ℕ) :
    (sprinkleIterProb p' k : ℝ) = 1 - (1 - (p' : ℝ)) ^ k := by rfl

@[simp]
theorem sprinkleIterProb_zero (p' : unitInterval) : sprinkleIterProb p' 0 = 0 := by
  ext; simp

theorem sprinkleIterProb_succ_eq (p' : unitInterval) (k : ℕ) :
    (p' : ℝ) + (1 - (p' : ℝ)) * (sprinkleIterProb p' k : ℝ) =
      (sprinkleIterProb p' (k + 1) : ℝ) := by
  simp only [coe_sprinkleIterProb, pow_succ']; ring

theorem coe_sprinkleIterProb_le_mul (p' : unitInterval) (k : ℕ) :
    (sprinkleIterProb p' k : ℝ) ≤ (k : ℝ) * (p' : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← sprinkleIterProb_succ_eq]
    have hmul : (1 - (p' : ℝ)) * (sprinkleIterProb p' k : ℝ) ≤
        1 * ((k : ℝ) * (p' : ℝ)) :=
      mul_le_mul (sub_le_self 1 p'.2.1) ih (sprinkleIterProb p' k).2.1 zero_le_one
    push_cast
    linarith

private lemma setBernoulli_univ_zero_eq_dirac (ι : Type*) :
    setBer((Set.univ : Set ι), (0 : unitInterval)) = Measure.dirac ∅ := by
  rw [← map_trueSetMeasurableEquiv_bernoulliHomMeasure, bernoulliHomMeasure_zero,
    Measure.map_dirac' (trueSetMeasurableEquiv ι).measurable]
  congr 1
  ext i
  simp [trueSetMeasurableEquiv_apply]

/-- **$k$-layer sprinkling pushforward**: the union of $k$ independent `setBer(Set.univ, p')`
layers has law `setBer(Set.univ, sprinkleIterProb p' k)`. -/
theorem map_iUnion_fin_setBernoulli {ι : Type*} (p' : unitInterval) (k : ℕ) :
    (Measure.pi (fun _ : Fin k ↦ setBer((Set.univ : Set ι), p'))).map
        (fun S : Fin k → Set ι ↦ ⋃ i : Fin k, S i) =
      setBer((Set.univ : Set ι), sprinkleIterProb p' k) := by
  induction k with
  | zero =>
    rw [sprinkleIterProb_zero, setBernoulli_univ_zero_eq_dirac]
    have hfun : (fun S : Fin 0 → Set ι ↦ ⋃ i : Fin 0, S i) = fun _ ↦ (∅ : Set ι) := by
      ext S i; simp
    rw [hfun, Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
    let μ : Measure (Set ι) := setBer((Set.univ : Set ι), p')
    let μk : Measure (Fin k → Set ι) := Measure.pi (fun _ : Fin k ↦ μ)
    let e : (Fin (k + 1) → Set ι) ≃ᵐ Set ι × (Fin k → Set ι) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ Set ι) 0
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) ↦ μ)) (μ.prod μk) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
    have he_symm : (μ.prod μk).map e.symm = Measure.pi (fun _ : Fin (k + 1) ↦ μ) :=
      hmp.symm.map_eq
    have hcomp1 : (fun S : Fin (k + 1) → Set ι ↦ ⋃ i : Fin (k + 1), S i) ∘ e.symm =
        (fun z : Set ι × Set ι ↦ z.1 ∪ z.2) ∘
          Prod.map id (fun S' : Fin k → Set ι ↦ ⋃ j : Fin k, S' j) := by
      ext ⟨S₀, S'⟩ i
      simp only [Function.comp_apply, Prod.map_apply, id_eq, Set.mem_iUnion, Set.mem_union,
        Fin.exists_fin_succ, e]
      rfl
    have hm_iUnion : ∀ m : ℕ, Measurable (fun S : Fin m → Set ι ↦ ⋃ i : Fin m, S i) := fun m ↦
      Measurable.of_mem fun x ↦ by
        have heq : (fun S : Fin m → Set ι ↦ x ∈ ⋃ i : Fin m, S i) =
            fun S ↦ ∃ i : Fin m, x ∈ S i := by ext S; simp
        rw [heq]
        exact Measurable.exists fun i ↦ (measurable_set_mem x).comp (measurable_pi_apply i)
    have hm_union : Measurable (fun z : Set ι × Set ι ↦ z.1 ∪ z.2) :=
      measurable_fst.union measurable_snd
    have hmap_prod :
        (μ.prod μk).map (Prod.map id (fun S' : Fin k → Set ι ↦ ⋃ j : Fin k, S' j)) =
          μ.prod (μk.map (fun S' : Fin k → Set ι ↦ ⋃ j : Fin k, S' j)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (hm_iUnion k), Measure.map_id]
    rw [← he_symm, Measure.map_map (hm_iUnion (k + 1)) e.symm.measurable, hcomp1,
      ← Measure.map_map hm_union (measurable_id.prodMap (hm_iUnion k)), hmap_prod, ih]
    exact map_union_setBernoulli (sprinkleIterProb_succ_eq p' k)

/-- **$k$-layer sprinkling upper bound on the complement of an increasing event**: whenever
`[Countable ι]`, $(k : \mathbb{R}) (p' : \mathbb{R}) \le (q : \mathbb{R})$, $A$ is an increasing
measurable event, and $\bigcup_{i=0}^{k-1} S_i \notin A \implies S \in B$, we have
$\mathbb{P}_q(A^c) \le \mathbb{P}_{p'}^{\otimes k}(B)$. -/
theorem setBernoulli_real_iUnion_fin_le_of_isUpperSet {ι : Type*} [Countable ι]
    {k : ℕ} {p' q : unitInterval} (hq : (k : ℝ) * (p' : ℝ) ≤ (q : ℝ))
    {A : Set (Set ι)} (hA : IsUpperSet A) (hmA : MeasurableSet A)
    {B : Set (Fin k → Set ι)} (hAB : ∀ S : Fin k → Set ι, (⋃ i : Fin k, S i) ∉ A → S ∈ B) :
    (setBer((Set.univ : Set ι), q)).real Aᶜ ≤
      (Measure.pi (fun _ : Fin k ↦ setBer((Set.univ : Set ι), p'))).real B := by
  have hle_q : sprinkleIterProb p' k ≤ q := (coe_sprinkleIterProb_le_mul p' k).trans hq
  have hmono := setBernoulli_real_mono_of_isUpperSet Set.univ hle_q hA hmA
  have hmap := map_iUnion_fin_setBernoulli (ι := ι) p' k
  have hm_iUnion : Measurable (fun S : Fin k → Set ι ↦ ⋃ i : Fin k, S i) :=
    Measurable.of_mem fun x ↦ by
      have heq : (fun S : Fin k → Set ι ↦ x ∈ ⋃ i : Fin k, S i) =
          fun S ↦ ∃ i : Fin k, x ∈ S i := by ext S; simp
      rw [heq]
      exact Measurable.exists fun i ↦ (measurable_set_mem x).comp (measurable_pi_apply i)
  have hsub : ((fun S : Fin k → Set ι ↦ ⋃ i : Fin k, S i) ⁻¹' Aᶜ) ⊆ B :=
    fun S hS ↦ hAB S hS
  calc
    (setBer((Set.univ : Set ι), q)).real Aᶜ
      = 1 - (setBer((Set.univ : Set ι), q)).real A := probReal_compl_eq_one_sub hmA
    _ ≤ 1 - (setBer((Set.univ : Set ι), sprinkleIterProb p' k)).real A := by linarith
    _ = (setBer((Set.univ : Set ι), sprinkleIterProb p' k)).real Aᶜ :=
        (probReal_compl_eq_one_sub hmA).symm
    _ = (Measure.pi (fun _ : Fin k ↦ setBer((Set.univ : Set ι), p'))).real
          ((fun S : Fin k → Set ι ↦ ⋃ i : Fin k, S i) ⁻¹' Aᶜ) := by
        rw [← hmap]; simp_rw [measureReal_def]; rw [Measure.map_apply hm_iUnion hmA.compl]
    _ ≤ (Measure.pi (fun _ : Fin k ↦ setBer((Set.univ : Set ι), p'))).real B :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- Linear rescaling of a density $p \in [0, 1]$ by $c \in \mathbb{R}$, clamped into $[0, 1]$. -/
noncomputable def scaleUnit (c : ℝ) (p : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (c * (p : ℝ))

theorem scaleUnit_def (c : ℝ) (p : unitInterval) :
    scaleUnit c p = Set.projIcc 0 1 zero_le_one (c * (p : ℝ)) := by rfl

theorem coe_scaleUnit_le_of_nonneg {c : ℝ} (hc : 0 ≤ c) (p : unitInterval) :
    (scaleUnit c p : ℝ) ≤ c * (p : ℝ) := by
  rcases le_or_gt (c * (p : ℝ)) 1 with h1 | h1
  · have hmem : c * (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hc p.2.1, h1⟩
    rw [scaleUnit_def, Set.coe_projIcc]
    exact le_of_eq (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem))
  · calc
      (scaleUnit c p : ℝ) ≤ 1 := unitInterval.le_one _
      _ ≤ c * (p : ℝ) := h1.le

theorem eventually_coe_scaleUnit_eq {c : ℝ} (hc : 0 < c) :
    ∀ᶠ p : unitInterval in smallProbFilter, (scaleUnit c p : ℝ) = c * (p : ℝ) := by
  filter_upwards [eventually_lt_smallProbFilter (inv_pos.mpr hc)] with p hp
  have h1 : c * (p : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hp.le hc.le).trans_eq
    (mul_inv_cancel₀ hc.ne')
  have hmem : c * (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hc.le p.2.1, h1⟩
  rw [scaleUnit_def, Set.coe_projIcc]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

theorem eventually_scaleUnit_comp_inv {c : ℝ} (hc : 0 < c) :
    ∀ᶠ p : unitInterval in smallProbFilter, scaleUnit c (scaleUnit c⁻¹ p) = p := by
  filter_upwards [eventually_lt_smallProbFilter hc] with p hp
  have h1 : c⁻¹ * (p : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left hp.le (inv_pos.mpr hc).le).trans_eq
    (inv_mul_cancel₀ hc.ne')
  have hmem : c⁻¹ * (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg (inv_pos.mpr hc).le p.2.1, h1⟩
  have heq_inv : (scaleUnit c⁻¹ p : ℝ) = c⁻¹ * (p : ℝ) := by
    rw [scaleUnit_def, Set.coe_projIcc]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
  ext
  have hmem' : c * (scaleUnit c⁻¹ p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [heq_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    exact ⟨p.2.1, p.2.2⟩
  rw [scaleUnit_def]
  refine (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem')).trans ?_
  change c * (scaleUnit c⁻¹ p : ℝ) = (p : ℝ)
  rw [heq_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- For any $c > 0$, rescaling $p \mapsto \mathrm{scaleUnit}(c, p)$ tends to `smallProbFilter` along
`smallProbFilter`. -/
theorem tendsto_scaleUnit_smallProbFilter {c : ℝ} (hc : 0 < c) :
    Tendsto (scaleUnit c) smallProbFilter smallProbFilter := by
  have hmul : Tendsto (fun p : unitInterval ↦ c * (p : ℝ)) smallProbFilter (nhds 0) := by
    simpa using (tendsto_coe_smallProbFilter.mono_right nhdsWithin_le_nhds).const_mul c
  have hpos : ∀ᶠ p in smallProbFilter, 0 < (scaleUnit c p : ℝ) := by
    filter_upwards [eventually_pos_smallProbFilter, eventually_coe_scaleUnit_eq hc] with p hp heq
    rw [heq]
    exact mul_pos hc hp
  rw [smallProbFilter_def, tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    rw [← smallProbFilter_def]
    exact hmul.congr' ((eventually_coe_scaleUnit_eq hc).mono fun _ h ↦ h.symm)
  · rw [← smallProbFilter_def]
    exact hpos

theorem tendsto_zero_comp_scaleUnit {f : unitInterval → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto f smallProbFilter (nhds 0)) :
    Tendsto (fun p ↦ f (scaleUnit c p)) smallProbFilter (nhds 0) :=
  h.comp (tendsto_scaleUnit_smallProbFilter hc)

theorem withHighProb_comp_scaleUnit {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]
    {μ : ∀ p, Measure (Ω p)} {E : ∀ p, Set (Ω p)} {c : ℝ} (hc : 0 < c)
    (h : WithHighProb μ E) :
    WithHighProb (fun p ↦ μ (scaleUnit c p)) (fun p ↦ E (scaleUnit c p)) :=
  (withHighProb_def _ _).mpr
    (((withHighProb_def _ _).mp h).comp (tendsto_scaleUnit_smallProbFilter hc))

theorem stochLe_comp_scaleUnit {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]
    {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {X : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ}
    {c : ℝ} (hc : 0 < c) (h : StochLe μ X a) :
    StochLe (fun p ↦ μ (scaleUnit c p)) (fun p ↦ X (scaleUnit c p))
      (fun p ↦ a (scaleUnit c p)) := by
  rw [stochLe_def, Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (limsup_measureReal_nonneg_smallProbFilter _)] at hk ⊢
  have hlt := Filter.eventually_lt_of_limsup_lt hk
    (isBoundedUnder_le_measureReal_smallProbFilter μ _)
  have hcomp : ∀ᶠ p in smallProbFilter,
      (μ (scaleUnit c p)).real
        {ω | ennrealGeReal (X (scaleUnit c p) ω) (k * a (scaleUnit c p))} ≤ ε / 2 :=
    ((tendsto_scaleUnit_smallProbFilter hc).eventually hlt).mono fun _ hp ↦ hp.le
  exact (Filter.limsup_le_of_le (isCoboundedUnder_le_measureReal_smallProbFilter
    (fun p ↦ μ (scaleUnit c p)) _) hcomp).trans_lt (half_lt_self hε)

theorem stochGe_comp_scaleUnit {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]
    {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {X : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ}
    {c : ℝ} (hc : 0 < c) (h : StochGe μ X a) :
    StochGe (fun p ↦ μ (scaleUnit c p)) (fun p ↦ X (scaleUnit c p))
      (fun p ↦ a (scaleUnit c p)) := by
  rw [stochGe_def, Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (limsup_measureReal_nonneg_smallProbFilter _)] at hk ⊢
  have hlt := Filter.eventually_lt_of_limsup_lt hk
    (isBoundedUnder_le_measureReal_smallProbFilter μ _)
  have hcomp : ∀ᶠ p in smallProbFilter,
      (μ (scaleUnit c p)).real
        {ω | ennrealLeReal (X (scaleUnit c p) ω) (k * a (scaleUnit c p))} ≤ ε / 2 :=
    ((tendsto_scaleUnit_smallProbFilter hc).eventually hlt).mono fun _ hp ↦ hp.le
  exact (Filter.limsup_le_of_le (isCoboundedUnder_le_measureReal_smallProbFilter
    (fun p ↦ μ (scaleUnit c p)) _) hcomp).trans_lt (half_lt_self hε)

theorem stochAsymp_comp_scaleUnit {Ω : unitInterval → Type*} [∀ p, MeasurableSpace (Ω p)]
    {μ : ∀ p, Measure (Ω p)} [∀ p, IsProbabilityMeasure (μ p)]
    {X : ∀ p, Ω p → ℝ≥0∞} {a : unitInterval → ℝ}
    {c : ℝ} (hc : 0 < c) (h : StochAsymp μ X a) :
    StochAsymp (fun p ↦ μ (scaleUnit c p)) (fun p ↦ X (scaleUnit c p))
      (fun p ↦ a (scaleUnit c p)) := by
  have h' := (stochAsymp_def _ _ _).mp h
  exact (stochAsymp_def _ _ _).mpr ⟨stochLe_comp_scaleUnit hc h'.1, stochGe_comp_scaleUnit hc h'.2⟩

end SprinklingAndScale

end Papers.arxiv_2305_04378
