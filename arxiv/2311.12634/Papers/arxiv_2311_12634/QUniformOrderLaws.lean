module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malvina Vamvakari, "On q-Order Statistics", arXiv:2311.12634 (published in Seminaire Lotharingien
de Combinatoire 87B, 2023, Article 9), https://arxiv.org/abs/2311.12634. Original paper copyright
(c) 2023 Malvina Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_12634.QUniformBivariateOrder

/-!
# Probabilistic Laws from the Joint $q$-Ordered $q$-Uniform Distribution

This module proves that any random vector `Y : Fin ν → Ω → ℝ` satisfying
`IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν)` (under
`[IsProbabilityMeasure P]` / `[IsFiniteMeasure P]`, `0 < q < 1`, `0 < t`) has marginal
univariate and bivariate $q$-distributions and $q$-densities matching Theorems 3.3,
3.6, and 3.8 of Malvina Vamvakari, *On $q$-Order Statistics*
(`arXiv:2311.12634`), bypassing the inconsistent dependence axioms of Section 3.1.

It also constructs a canonical permutation-symmetric multivariate $q$-continuous random vector `X`
on a probability space whose `orderStatisticVector X` realizes `qUniformJointOrderClosedQDensity`
(Proposition 3.10 and Corollary 3.11).

## Main declarations

* **Subset enumeration & joint grid summation**:
  - `Papers.arxiv_2311_12634.finsetToDescFun`, `Papers.arxiv_2311_12634.strictAntiEquivFinsetCard`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_ae_range`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_measureReal_eq_tsum`.
* **Univariate marginal laws (Theorem 3.3)**:
  - `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_cdf_order`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_isQContinuousOn_order`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_cdf_max`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_isQContinuousOn_max`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_cdf_min`,
    `Papers.arxiv_2311_12634.IsMultivariateQContinuousOn.qUniformJointOrder_isQContinuousOn_min`.
* **Grid characterization & canonical `orderStatisticVector` realization**:
  - `Papers.arxiv_2311_12634.isMultivariateQContinuousOn_of_singleton_grid`,
    `Papers.arxiv_2311_12634.exists_orderStatisticVector_qUniformJointOrderClosedQDensity`.
-/

public section

namespace Papers.arxiv_2311_12634

open MeasureTheory ProbabilityTheory QCalculus
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Subset enumeration and joint evaluation -/

section SubsetEnumerationAndJointEval

/-- Strictly decreasing `Fin ν → ℕ` enumeration of a `ν`-element subset `S : Finset ℕ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def finsetToDescFun {ν : ℕ} (S : {S : Finset ℕ // S.card = ν}) :
    Fin ν → ℕ :=
  fun i ↦ (S.1.sort (· ≥ ·))[i.1]'(by rw [Finset.length_sort, S.2]; exact i.2)

/-- Unfolding identity for `Papers.arxiv_2311_12634.finsetToDescFun`. -/
theorem finsetToDescFun_def {ν : ℕ} (S : {S : Finset ℕ // S.card = ν}) (i : Fin ν) :
    finsetToDescFun S i =
      (S.1.sort (· ≥ ·))[i.1]'(by rw [Finset.length_sort, S.2]; exact i.2) :=
  rfl

lemma strictAnti_finsetToDescFun {ν : ℕ} (S : {S : Finset ℕ // S.card = ν}) :
    StrictAnti (finsetToDescFun S) := by
  intro i j hij
  have hpair : (S.1.sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
  have hnodup : (S.1.sort (· ≥ ·)).Nodup := Finset.sort_nodup _ _
  have hi : i.1 < (S.1.sort (· ≥ ·)).length := by rw [Finset.length_sort, S.2]; exact i.2
  have hj : j.1 < (S.1.sort (· ≥ ·)).length := by rw [Finset.length_sort, S.2]; exact j.2
  have hge := (List.pairwise_iff_getElem.mp hpair) i.1 j.1 hi hj hij
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hne : (S.1.sort (· ≥ ·))[i.1]'hi ≠ (S.1.sort (· ≥ ·))[j.1]'hj := fun h ↦
    hij.ne (Fin.ext (Fin.mk.inj (hinj (a₁ := ⟨i.1, hi⟩) (a₂ := ⟨j.1, hj⟩) h)))
  exact lt_of_le_of_ne hge (Ne.symm hne)

lemma image_finsetToDescFun {ν : ℕ} (S : {S : Finset ℕ // S.card = ν}) :
    Finset.univ.image (finsetToDescFun S) = S.1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, finsetToDescFun]
  rw [← Finset.mem_sort (r := (· ≥ ·)), List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, by rw [Finset.length_sort, S.2]; exact i.2, rfl⟩
  · rintro ⟨idx, hidx, rfl⟩
    have hlen : idx < ν := by rw [Finset.length_sort, S.2] at hidx; exact hidx
    exact ⟨⟨idx, hlen⟩, rfl⟩

lemma sum_finsetToDescFun {ν : ℕ} (S : {S : Finset ℕ // S.card = ν}) :
    ∑ i : Fin ν, finsetToDescFun S i = ∑ x ∈ S.1, x := by
  rw [← image_finsetToDescFun S, Finset.sum_image]
  intro i _ j _ h
  exact (strictAnti_finsetToDescFun S).injective h

private lemma sort_image_strictAnti' {ν : ℕ} {n : Fin ν → ℕ} (hn : StrictAnti n) :
    (Finset.univ.image n).sort (· ≥ ·) = List.ofFn n := by
  classical
  let l := List.ofFn n
  have hnodup : l.Nodup := by rw [List.nodup_ofFn]; exact hn.injective
  have hpair : l.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [l, List.getElem_ofFn]
    exact (hn (Fin.mk_lt_mk.mpr hij)).le
  have htoFin : l.toFinset = Finset.univ.image n := by
    ext x; simp [l, List.mem_ofFn]
  rw [← htoFin]
  exact (List.toFinset_sort (· ≥ ·) hnodup).mpr hpair

/-- Equivalence between strictly decreasing `Fin ν → ℕ` sequences and `ν`-element subsets of
`ℕ`. -/
@[nolint defsWithUnderscore] noncomputable def strictAntiEquivFinsetCard (ν : ℕ) :
    {n : Fin ν → ℕ // StrictAnti n} ≃ {S : Finset ℕ // S.card = ν} where
  toFun n := ⟨Finset.univ.image n.1, by
    rw [Finset.card_image_of_injective _ n.2.injective, Finset.card_fin]⟩
  invFun S := ⟨finsetToDescFun S, strictAnti_finsetToDescFun S⟩
  left_inv n := by
    ext i
    simp only [finsetToDescFun, sort_image_strictAnti' n.2, List.getElem_ofFn]
  right_inv S := by
    ext x
    exact Finset.ext_iff.mp (image_finsetToDescFun S) x

private lemma grid_strictAnti'' {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    StrictAnti fun m : ℕ ↦ t * q ^ m :=
  fun _ _ hmn ↦ mul_lt_mul_of_pos_left (pow_right_strictAnti₀ hq0 hq1 hmn) ht

private lemma grid_injective'' {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    Function.Injective fun m : ℕ ↦ t * q ^ m :=
  (grid_strictAnti'' hq0 hq1 ht).injective

private lemma strictly_anti_of_grid_mem' {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    {ν : ℕ} {n : Fin ν → ℕ} (hn : (fun i ↦ t * q ^ (n i)) ∈ qorderedClosedSet q t ν) :
    StrictAnti n := by
  intro i j hij
  have hlt : t * q ^ (n i) < t * q ^ (n j) := by
    have hle : t * q ^ (n i) ≤ q * (t * q ^ (n j)) := by
      have hstep : ∀ (a b : ℕ) (hab : a < b) (hb : b < ν) (y : Fin ν → ℝ),
          y ∈ qorderedClosedSet q t ν →
            y ⟨a, lt_trans hab hb⟩ ≤ q * y ⟨b, hb⟩ := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => intro hb y hy; exact hy.2 ⟨a, by omega⟩ hb
        | succ m hm ih =>
          intro hb y hy
          have hmν : m < ν := by omega
          have h1 : y ⟨a, by omega⟩ ≤ q * y ⟨m, hmν⟩ := ih hmν y hy
          have h2 : y ⟨m, hmν⟩ ≤ q * y ⟨m + 1, hb⟩ := hy.2 ⟨m, hmν⟩ hb
          have hq_le : q * y ⟨m + 1, hb⟩ ≤ y ⟨m + 1, hb⟩ :=
            mul_le_of_le_one_left (hy.1 ⟨m + 1, hb⟩).1.le hq1.le
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hq_le) hq0.le)
      exact hstep i.1 j.1 hij j.2 _ hn
    exact hle.trans_lt (mul_lt_of_lt_one_left (mul_pos ht (pow_pos hq0 _)) hq1)
  by_contra hle
  have hge : n i ≤ n j := not_lt.mp hle
  exact absurd hlt (not_lt.mpr ((grid_strictAnti'' hq0 hq1 ht).antitone hge))

private lemma fermatMeasure_singleton_grid' {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (n : ℕ) :
    fermatMeasure q β {β * q ^ n} = ENNReal.ofReal ((1 - q) * β * q ^ n) := by
  rw [fermatMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton _)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    have hne : β * q ^ n ≠ β * q ^ m := fun h ↦ hm ((grid_injective'' hq0 hq1 hβ h).symm)
    simp [hne]

private lemma fermatMeasure_compl_range_null' (q β : ℝ) :
    fermatMeasure q β (Set.range fun n : ℕ ↦ β * q ^ n)ᶜ = 0 := by
  have hS : MeasurableSet (Set.range fun n : ℕ ↦ β * q ^ n) :=
    (Set.countable_range _).measurableSet
  rw [fermatMeasure_def, Measure.sum_apply _ hS.compl]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS.compl]
  rw [tsum_eq_zero_iff]
  intro n
  have hmem : β * q ^ n ∈ Set.range fun k : ℕ ↦ β * q ^ k := ⟨n, rfl⟩
  simp [hmem]

private lemma prod_fermat_compl_range_null' {q β : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hβ : 0 ≤ β)
    (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ fermatMeasure q β)
      {x : Fin k → ℝ | ∃ i : Fin k, x i ∉ Set.range fun m : ℕ ↦ β * q ^ m} = 0 := by
  have _ : IsFiniteMeasure (fermatMeasure q β) := isFiniteMeasure_fermatMeasure hq0 hq1 hβ
  have heq : {x : Fin k → ℝ | ∃ i : Fin k, x i ∉ Set.range fun m : ℕ ↦ β * q ^ m} =
      ⋃ i : Fin k, (fun x : Fin k → ℝ ↦ x i) ⁻¹' (Set.range fun m : ℕ ↦ β * q ^ m)ᶜ := by
    ext x; simp
  rw [heq]
  exact measure_iUnion_null fun i ↦
    Measure.pi_eval_preimage_null _ (fermatMeasure_compl_range_null' q β)

/-- Almost surely under
`IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν)`,
`Y · ω` is realized by `fun i ↦ t * q ^ (finsetToDescFun S i)` for some `S` of cardinality `ν`. -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_ae_range {q t : ℝ} {ν : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    ∀ᵐ ω ∂P, ∃ S : {S : Finset ℕ // S.card = ν},
      ∀ i : Fin ν, Y i ω = t * q ^ (finsetToDescFun S i) := by
  let G : Set (Fin ν → ℝ) := Set.range fun n : Fin ν → ℕ ↦ (fun i ↦ t * q ^ (n i))
  have hS_meas : MeasurableSet (qorderedClosedSet q t ν) := measurableSet_qorderedClosedSet q t ν
  have hG_null : (P.map fun ω i ↦ Y i ω) Gᶜ = 0 := by
    rw [hY.2.1]
    refine withDensity_absolutelyContinuous _ _ ?_
    convert prod_fermat_compl_range_null' hq0.le hq1 ht.le ν using 2
    ext x
    simp only [Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_ofPred_eq, G]
    constructor
    · intro h
      by_contra hall
      push Not at hall
      choose n hn using hall
      exact h n (funext hn)
    · rintro ⟨i, hi⟩ n hn
      exact hi (n i) (congrFun hn i)
  have hQ_null : (P.map fun ω i ↦ Y i ω) (qorderedClosedSet q t ν)ᶜ = 0 := by
    rw [hY.2.1, withDensity_apply _ hS_meas.compl]
    have hzero : ∀ x ∈ (qorderedClosedSet q t ν)ᶜ,
        ENNReal.ofReal (qUniformJointOrderClosedQDensity q t ν x) = 0 := by
      intro x hx
      rw [qUniformJointOrderClosedQDensity_of_notMem hx, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hS_meas.compl hzero]
    simp
  have hae : ∀ᵐ x ∂(P.map fun ω i ↦ Y i ω), x ∈ G ∧ x ∈ qorderedClosedSet q t ν :=
    ae_iff.mpr (by
      have hsub : {x : Fin ν → ℝ | ¬ (x ∈ G ∧ x ∈ qorderedClosedSet q t ν)} ⊆
          Gᶜ ∪ (qorderedClosedSet q t ν)ᶜ := by
        intro x hx; simp only [Set.mem_ofPred_eq, not_and] at hx
        by_cases hg : x ∈ G
        · exact Or.inr (hx hg)
        · exact Or.inl hg
      exact measure_mono_null hsub (measure_union_null hG_null hQ_null))
  have hae_ω : ∀ᵐ ω ∂P, (fun i ↦ Y i ω) ∈ G ∧ (fun i ↦ Y i ω) ∈ qorderedClosedSet q t ν :=
    ae_of_ae_map hY.1 hae
  filter_upwards [hae_ω] with ω ⟨⟨n, hn_eq⟩, hqord⟩
  have hn_anti : StrictAnti n :=
    strictly_anti_of_grid_mem' hq0 hq1 ht ((congrArg (· ∈ qorderedClosedSet q t ν) hn_eq).mpr hqord)
  refine ⟨strictAntiEquivFinsetCard ν ⟨n, hn_anti⟩, fun i ↦ ?_⟩
  have hinv := (strictAntiEquivFinsetCard ν).left_inv ⟨n, hn_anti⟩
  have hfun : finsetToDescFun (strictAntiEquivFinsetCard ν ⟨n, hn_anti⟩) = n :=
    congrArg Subtype.val hinv
  rw [hfun]
  exact (congrFun hn_eq i).symm

/-- Exact subset-sum evaluation for any measurable predicate on a joint $q$-ordered vector
`Y` satisfying `IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν)`. -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_measureReal_eq_tsum {q t : ℝ} {ν : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    {R : (Fin ν → ℝ) → Prop} (_hR : MeasurableSet {x : Fin ν → ℝ | R x}) :
    P.real {ω | R (fun i ↦ Y i ω)} =
      (QAnalogue.qFactorial q ν * (1 - q) ^ ν / q ^ (ν.choose 2)) *
        ∑' S : {S : Finset ℕ // S.card = ν},
          @ite ℝ (R (fun i ↦ t * q ^ (finsetToDescFun S i))) (Classical.propDecidable _)
            (q ^ (∑ x ∈ S.1, x)) 0 := by
  classical
  let μ := P.map fun ω i ↦ Y i ω
  have _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  have hcongr : P.real {ω | R (fun i ↦ Y i ω)} =
      P.real {ω | ∃ S : {S : Finset ℕ // S.card = ν},
        R (fun i ↦ t * q ^ (finsetToDescFun S i)) ∧
          ∀ i : Fin ν, Y i ω = t * q ^ (finsetToDescFun S i)} := by
    refine measureReal_congr ?_
    filter_upwards [hY.qUniformJointOrder_ae_range hq0 hq1 ht] with ω ⟨S, hS⟩
    constructor
    · intro hRω
      refine ⟨S, ?_, hS⟩
      convert hRω using 1
      ext i; exact (hS i).symm
    · rintro ⟨S', hRS', hS'⟩
      convert hRS' using 1
      ext i; exact hS' i
  have hpre : {ω | ∃ S : {S : Finset ℕ // S.card = ν},
        R (fun i ↦ t * q ^ (finsetToDescFun S i)) ∧
          ∀ i : Fin ν, Y i ω = t * q ^ (finsetToDescFun S i)} =
      (fun ω i ↦ Y i ω) ⁻¹'
        ⋃ S : {S : Finset ℕ // S.card = ν},
          if R (fun i ↦ t * q ^ (finsetToDescFun S i)) then
            {fun i ↦ t * q ^ (finsetToDescFun S i)}
          else ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨S, hRS, hS⟩
      exact ⟨S, by simp only [hRS, ite_true]; exact funext hS⟩
    · rintro ⟨S, hmem⟩
      by_cases hRS : R (fun i ↦ t * q ^ (finsetToDescFun S i))
      · simp only [hRS, ite_true] at hmem
        exact ⟨S, hRS, fun i ↦ congrFun hmem i⟩
      · simp only [hRS, ite_false] at hmem
        exact absurd hmem (Set.notMem_empty _)
  have hmeas_union : MeasurableSet
      (⋃ S : {S : Finset ℕ // S.card = ν},
        if R (fun i ↦ t * q ^ (finsetToDescFun S i)) then
          {fun i ↦ t * q ^ (finsetToDescFun S i)}
        else ∅) := by
    refine MeasurableSet.iUnion fun S ↦ ?_
    split_ifs <;> simp
  have hdisj : Pairwise fun S₁ S₂ : {S : Finset ℕ // S.card = ν} ↦
      Disjoint
        (if R (fun i ↦ t * q ^ (finsetToDescFun S₁ i)) then
          {fun i ↦ t * q ^ (finsetToDescFun S₁ i)} else (∅ : Set (Fin ν → ℝ)))
        (if R (fun i ↦ t * q ^ (finsetToDescFun S₂ i)) then
          {fun i ↦ t * q ^ (finsetToDescFun S₂ i)} else (∅ : Set (Fin ν → ℝ))) := by
    intro S₁ S₂ hne
    by_cases h1 : R (fun i ↦ t * q ^ (finsetToDescFun S₁ i)) <;>
      by_cases h2 : R (fun i ↦ t * q ^ (finsetToDescFun S₂ i))
    · simp only [h1, h2, ite_true, Set.disjoint_singleton]
      intro heq
      apply hne
      have hfun : finsetToDescFun S₁ = finsetToDescFun S₂ := by
        ext i
        exact (grid_strictAnti'' hq0 hq1 ht).injective (congrFun heq i)
      ext x
      have him := congrArg (Finset.univ.image ·) hfun
      rw [image_finsetToDescFun S₁, image_finsetToDescFun S₂] at him
      exact Finset.ext_iff.mp him x
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have htsum_eq : P.real {ω | R (fun i ↦ Y i ω)} =
      ∑' S : {S : Finset ℕ // S.card = ν},
        if R (fun i ↦ t * q ^ (finsetToDescFun S i)) then
          μ.real {fun i ↦ t * q ^ (finsetToDescFun S i)}
        else 0 := by
    rw [hcongr, hpre, ← map_measureReal_apply_of_aemeasurable hY.1 hmeas_union,
      measureReal_def, measure_iUnion hdisj (fun S ↦ by split_ifs <;> simp),
      ENNReal.tsum_toReal_eq (fun S ↦ measure_ne_top μ _)]
    refine tsum_congr fun S ↦ ?_
    split_ifs <;> simp [measureReal_def]
  have hsing : ∀ S : {S : Finset ℕ // S.card = ν},
      μ.real {fun i ↦ t * q ^ (finsetToDescFun S i)} =
        (QAnalogue.qFactorial q ν * (1 - q) ^ ν / q ^ (ν.choose 2)) *
          q ^ (∑ x ∈ S.1, x) := by
    intro S
    let y : Fin ν → ℝ := fun i ↦ t * q ^ (finsetToDescFun S i)
    have hy_mem : y ∈ qorderedClosedSet q t ν :=
      grid_mem_qorderedClosedSet hq0 hq1 ht (strictAnti_finsetToDescFun S)
    have hμy : μ {y} = ((Measure.pi fun _ : Fin ν ↦ fermatMeasure q t).withDensity
        fun x ↦ ENNReal.ofReal (qUniformJointOrderClosedQDensity q t ν x)) {y} := by
      dsimp only [μ]; rw [hY.2.1]
    have _ : IsFiniteMeasure (fermatMeasure q t) :=
      isFiniteMeasure_fermatMeasure hq0.le hq1 ht.le
    have hprod_ferm : (Measure.pi fun _ : Fin ν ↦ fermatMeasure q t) {y} =
        ENNReal.ofReal (∏ i : Fin ν, (1 - q) * t * q ^ (finsetToDescFun S i)) := by
      have hsing_pi : ({y} : Set (Fin ν → ℝ)) = Set.univ.pi fun i ↦ {y i} := by
        ext z; simp [funext_iff]
      rw [hsing_pi, Measure.pi_pi]
      have hfac : ∀ i : Fin ν, fermatMeasure q t {y i} =
          ENNReal.ofReal ((1 - q) * t * q ^ (finsetToDescFun S i)) :=
        fun i ↦ fermatMeasure_singleton_grid' hq0 hq1 ht (finsetToDescFun S i)
      simp_rw [hfac]
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin ν)),
          0 ≤ (1 - q) * t * q ^ (finsetToDescFun S i) := fun i _ ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) ht.le) (pow_nonneg hq0.le _)
      exact (ENNReal.ofReal_prod_of_nonneg hnn).symm
    have hμ_eval : μ {y} = ENNReal.ofReal
        ((∏ i : Fin ν, (1 - q) * t * q ^ (finsetToDescFun S i)) *
          (QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν))) := by
      rw [hμy, withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton, hprod_ferm]
      have hdens : qUniformJointOrderClosedQDensity q t ν y =
          QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν) :=
        qUniformJointOrderClosedQDensity_of_mem hy_mem
      rw [hdens, mul_comm, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) ht.le) (pow_nonneg hq0.le _))]
    have hnn : 0 ≤ (∏ i : Fin ν, (1 - q) * t * q ^ (finsetToDescFun S i)) *
        (QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν)) :=
      mul_nonneg
        (Finset.prod_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) ht.le) (pow_nonneg hq0.le _))
        (div_nonneg (qFactorial_pos hq0.le ν).le
          (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg ht.le _)))
    rw [measureReal_def, hμ_eval, ENNReal.toReal_ofReal hnn]
    have hprod_simp : (∏ i : Fin ν, (1 - q) * t * q ^ (finsetToDescFun S i)) =
        (1 - q) ^ ν * t ^ ν * q ^ (∑ x ∈ S.1, x) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_fin, Finset.prod_pow_eq_pow_sum, sum_finsetToDescFun]
    rw [hprod_simp]
    have ht_ne : t ^ ν ≠ 0 := pow_ne_zero _ ht.ne'
    have hq_ne : q ^ (ν.choose 2) ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp [ht_ne, hq_ne]
  rw [htsum_eq, ← tsum_mul_left]
  refine tsum_congr fun S ↦ ?_
  split_ifs with hRS
  · exact hsing S
  · rw [mul_zero]

private lemma qFactorial_div_qFactorial_sub {q : ℝ} (hq0 : 0 < q) :
    ∀ (m a : ℕ), a ≤ m →
      QAnalogue.qFactorial q m / QAnalogue.qFactorial q (m - a) =
        ∏ i : Fin a, QAnalogue.qInt q (m - i.1)
  | m, 0, _ => by simp [(qFactorial_pos hq0.le m).ne']
  | m, a + 1, ham => by
    have ih := qFactorial_div_qFactorial_sub hq0 m a (by omega)
    have hsub : m - a = (m - (a + 1)) + 1 := by omega
    have hfac_ne : QAnalogue.qFactorial q (m - (a + 1)) ≠ 0 :=
      (qFactorial_pos hq0.le (m - (a + 1))).ne'
    have hfac_ne' : QAnalogue.qFactorial q (m - a) ≠ 0 := (qFactorial_pos hq0.le (m - a)).ne'
    have hqint_ne : QAnalogue.qInt q (m - a) ≠ 0 :=
      (qInt_pos hq0.le (by omega : 0 < m - a)).ne'
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih, hsub, QAnalogue.qFactorial_succ, ← hsub]
    field_simp [hfac_ne, hfac_ne', hqint_ne]

lemma prod_one_sub_qPow_eq_qBinom {q t : ℝ} (hq0 : 0 < q) (ht : t ≠ 0) (a m : ℕ) :
    (1 - q) ^ a * QAnalogue.qFactorial q a * QAnalogue.qBinom q m a =
      ∏ i : Fin a, (1 - (t * q ^ m) / (q ^ (i : ℕ) * t)) := by
  by_cases ham : a ≤ m
  · have hbin := QAnalogue.qBinom_mul_qFactorial q ham
    have hfac_ne : QAnalogue.qFactorial q (m - a) ≠ 0 := (qFactorial_pos hq0.le (m - a)).ne'
    have hquot : QAnalogue.qFactorial q a * QAnalogue.qBinom q m a =
        QAnalogue.qFactorial q m / QAnalogue.qFactorial q (m - a) := by
      rw [eq_div_iff hfac_ne, mul_comm (QAnalogue.qFactorial q a), mul_assoc, hbin]
    have hpow1q : (1 - q) ^ a = ∏ _i : Fin a, (1 - q) := by simp
    rw [mul_assoc, hquot, qFactorial_div_qFactorial_sub hq0 m a ham, hpow1q,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [QAnalogue.one_sub_mul_qInt]
    have him : (i : ℕ) ≤ m := by omega
    have hqi_ne : q ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hq0.ne'
    have hpow : q ^ m / q ^ (i : ℕ) = q ^ (m - (i : ℕ)) := by
      rw [div_eq_iff hqi_ne, ← pow_add, Nat.sub_add_cancel him]
    rw [← hpow]
    field_simp [ht, hqi_ne]
  · have hlt : m < a := not_le.mp ham
    rw [QAnalogue.qBinom_eq_zero_of_lt q hlt, mul_zero]
    symm
    refine Finset.prod_eq_zero (i := ⟨m, hlt⟩) (Finset.mem_univ _) ?_
    have hqm_ne : q ^ m ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp [ht, hqm_ne]
    ring

private lemma choose_two_le_sum_of_card_eq' :
    ∀ {k : ℕ} {S : Finset ℕ}, S.card = k → k.choose 2 ≤ ∑ x ∈ S, x
  | 0, S, _ => by simp
  | k + 1, S, hS => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := S.min' hne
    have hm : m ∈ S := Finset.min'_mem S hne
    have hm_le : ∀ x ∈ S, m ≤ x := fun x hx ↦ Finset.min'_le S x hx
    let T : Finset ℕ := (S.erase m).image (· - 1)
    have hT_inj : Set.InjOn (· - 1) (S.erase m) := fun x hx y hy hxy ↦ by
      have hx1 : 1 ≤ x := by
        have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
        have hxge : m ≤ x := hm_le x (Finset.mem_erase.mp hx).2
        omega
      have hy1 : 1 ≤ y := by
        have hyne : y ≠ m := (Finset.mem_erase.mp hy).1
        have hyge : m ≤ y := hm_le y (Finset.mem_erase.mp hy).2
        omega
      dsimp at hxy
      omega
    have hT_card : T.card = k := by
      rw [Finset.card_image_of_injOn hT_inj, Finset.card_erase_of_mem hm, hS, Nat.add_sub_cancel]
    have hIH := choose_two_le_sum_of_card_eq' hT_card
    have hT_sum : ∑ x ∈ T, x + k = ∑ x ∈ S.erase m, x := by
      have hcard : k = ∑ _x ∈ S.erase m, 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hm, hS,
          Nat.add_sub_cancel]
      rw [Finset.sum_image hT_inj, hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxge : m ≤ x := hm_le x (Finset.mem_erase.mp hx).2
      omega
    have hS_sum : ∑ x ∈ S, x = m + ∑ x ∈ S.erase m, x := (Finset.add_sum_erase S id hm).symm
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

private lemma choose_two_le_sum_val' {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    k.choose 2 ≤ ∑ i ∈ S, (i : ℕ) := by
  let T : Finset ℕ := S.image Fin.val
  have hT_card : T.card = k := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, hS]
  have hT_sum : ∑ x ∈ T, x = ∑ i ∈ S, (i : ℕ) :=
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.val_injective h)
  rw [← hT_sum]
  exact choose_two_le_sum_of_card_eq' hT_card

lemma sum_range_powersetCard_qPow {q : ℝ} (a m : ℕ) :
    (∑ A ∈ (Finset.range m).powersetCard a, q ^ (∑ x ∈ A, x)) =
      q ^ (a.choose 2) * QAnalogue.qBinom q m a := by
  by_cases ham : a ≤ m
  · have hbij : (∑ A ∈ (Finset.range m).powersetCard a, q ^ (∑ x ∈ A, x)) =
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, q ^ (∑ i ∈ S, (i : ℕ)) := by
      let emb : Fin m ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
      refine (Finset.sum_bij (fun S _ ↦ S.map emb) ?_ ?_ ?_ ?_).symm
      · intro S hS
        rw [Finset.mem_powersetCard] at hS ⊢
        refine ⟨?_, by rw [Finset.card_map, hS.2]⟩
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_range.mpr i.2
      · intro S₁ _ S₂ _ h
        exact Finset.map_injective emb h
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        let S : Finset (Fin m) := Finset.univ.filter fun i ↦ (i : ℕ) ∈ A
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · have hmap : S.map emb = A := by
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
              Function.Embedding.coeFn_mk, S]
            exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi,
              fun hx ↦ ⟨⟨x, Finset.mem_range.mp (hA.1 hx)⟩, hx, rfl⟩⟩
          have hc := congrArg Finset.card hmap
          rwa [Finset.card_map, hA.2] at hc
        · ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
            Function.Embedding.coeFn_mk, S]
          exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi,
            fun hx ↦ ⟨⟨x, Finset.mem_range.mp (hA.1 hx)⟩, hx, rfl⟩⟩
      · intro S _
        rw [Finset.sum_map]
        rfl
    rw [hbij, ← sum_powersetCard_qBinom q ham, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card = a := (Finset.mem_powersetCard.mp hS).2
    have hle : a.choose 2 ≤ ∑ i ∈ S, (i : ℕ) := choose_two_le_sum_val' hcard
    rw [← pow_add, Nat.add_sub_cancel' hle]
  · have hlt : m < a := not_le.mp ham
    have hempty : (Finset.range m).powersetCard a = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simpa [Finset.card_range] using hlt
    rw [hempty, Finset.sum_empty, QAnalogue.qBinom_eq_zero_of_lt q hlt, mul_zero]

private lemma choose_two_add_eq (a b : ℕ) : (a + b).choose 2 = a * b + a.choose 2 + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ihb =>
    have h1 : (a + b + 1).choose 2 = (a + b).choose 2 + (a + b) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h2 : (b + 1).choose 2 = b.choose 2 + b := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Nat.add_succ, h1, h2, ihb, Nat.mul_succ]; omega

end SubsetEnumerationAndJointEval

/-! ### Univariate marginal laws from `qUniformJointOrderClosedQDensity` (Theorem 3.3) -/

section UnivariateOrderLaws

/-- For ANY random vector `Y` satisfying
`IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν)`,
the marginal CDF of the `k`-th coordinate (`1 ≤ k ≤ ν`) at grid point `t * q ^ m` matches
`qUniformOrderCDF q t ν k (t * q ^ m)` (`Vamvakari.tex` Theorem 3.3). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_cdf_order {q t : ℝ} {ν k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hk1 : 1 ≤ k) (hkν : k ≤ ν) (m : ℕ) :
    P.real {ω | Y ⟨k - 1, by omega⟩ ω ≤ t * q ^ m} =
      qUniformOrderCDF q t ν k (t * q ^ m) := by
  classical
  let idx : Fin ν := ⟨k - 1, by omega⟩
  have hR_meas : MeasurableSet {x : Fin ν → ℝ | x idx ≤ t * q ^ m} :=
    (measurable_pi_apply idx) measurableSet_Iic
  rw [hY.qUniformJointOrder_measureReal_eq_tsum hq0 hq1 ht hR_meas]
  have hchar : ∀ S : {S : Finset ℕ // S.card = ν},
      t * q ^ (finsetToDescFun S idx) ≤ t * q ^ m ↔ k ≤ (S.1 \ Finset.range m).card := by
    intro S
    rw [(grid_strictAnti'' hq0 hq1 ht).le_iff_ge]
    let hi_set : Finset (Fin ν) := Finset.univ.filter fun j : Fin ν ↦ j.1 < k
    have hhi_card : hi_set.card = k := by
      have hmap : hi_set.image Fin.val = Finset.range k := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, hi_set]
        exact ⟨fun ⟨j, hj, heq⟩ ↦ heq ▸ hj, fun ha ↦ ⟨⟨a, by omega⟩, ha, rfl⟩⟩
      rw [← Finset.card_image_of_injective hi_set Fin.val_injective, hmap, Finset.card_range]
    have himg_eq : hi_set.image (finsetToDescFun S) =
        S.1.filter fun x ↦ finsetToDescFun S idx ≤ x := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hi_set]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← image_finsetToDescFun S]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · exact (strictAnti_finsetToDescFun S).antitone (Fin.le_def.mpr (by dsimp [idx]; omega))
      · rintro ⟨hxS, hxge⟩
        rw [← image_finsetToDescFun S] at hxS
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxS
        refine ⟨j, ?_, rfl⟩
        by_contra hnot
        exact absurd hxge (not_le.mpr
          (strictAnti_finsetToDescFun S (Fin.lt_def.mpr (by dsimp [idx]; omega))))
    constructor
    · intro hm_le
      have hsub : hi_set.image (finsetToDescFun S) ⊆ S.1 \ Finset.range m := by
        rw [himg_eq]
        intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_sdiff.mpr ⟨hx.1, Finset.mem_range.not.mpr (not_lt.mpr (hm_le.trans hx.2))⟩
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ (strictAnti_finsetToDescFun S).injective,
        hhi_card] at hcard
    · intro hk_card
      by_contra hlt
      have hlt' : finsetToDescFun S idx < m := not_le.mp hlt
      have hsub : S.1 \ Finset.range m ⊆ hi_set.image (finsetToDescFun S) := by
        rw [himg_eq]
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hx
        exact Finset.mem_filter.mpr ⟨hx.1, (hlt'.trans_le hx.2).le⟩
      have hmem_idx : finsetToDescFun S idx ∈ hi_set.image (finsetToDescFun S) :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx]; omega⟩)
      have hnot_sdiff : finsetToDescFun S idx ∉ S.1 \ Finset.range m := by
        simp [Finset.mem_sdiff, Finset.mem_range, hlt']
      have hssub : S.1 \ Finset.range m ⊂ hi_set.image (finsetToDescFun S) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hnot_sdiff (heq ▸ hmem_idx)⟩
      have hlt_c := Finset.card_lt_card hssub
      rw [Finset.card_image_of_injective _ (strictAnti_finsetToDescFun S).injective,
        hhi_card] at hlt_c
      omega
  have htsum_split :
      (∑' S : {S : Finset ℕ // S.card = ν},
          if t * q ^ (finsetToDescFun S idx) ≤ t * q ^ m then q ^ (∑ x ∈ S.1, x) else 0) =
        ∑ r ∈ Finset.Icc k ν,
          (q ^ (r * m) * ∑ A ∈ (Finset.range m).powersetCard (ν - r), q ^ (∑ a ∈ A, a)) *
            ∑' B : {T : Finset ℕ // T.card = r}, q ^ (∑ b ∈ B.1, b) := by
    have hcongr : (∑' S : {S : Finset ℕ // S.card = ν},
          if t * q ^ (finsetToDescFun S idx) ≤ t * q ^ m then q ^ (∑ x ∈ S.1, x) else 0) =
        ∑' S : {S : Finset ℕ // S.card = ν},
          ∑ r ∈ Finset.Icc k ν,
            if (S.1 \ Finset.range m).card = r then q ^ (∑ x ∈ S.1, x) else 0 := by
      refine tsum_congr fun S ↦ ?_
      simp only [hchar S]
      by_cases hkS : k ≤ (S.1 \ Finset.range m).card
      · simp only [hkS, ite_true]
        have hle : (S.1 \ Finset.range m).card ≤ ν :=
          (Finset.card_le_card Finset.sdiff_subset).trans S.2.le
        rw [Finset.sum_eq_single (S.1 \ Finset.range m).card
          (fun b _ hb ↦ by simp [hb.symm])
          (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hkS, hle⟩) hnot)]
        simp
      · simp only [hkS, ite_false]
        symm
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrk := (Finset.mem_Icc.mp hr).1
        simp [show (S.1 \ Finset.range m).card ≠ r by omega]
    have hsumm_r : ∀ r ∈ Finset.Icc k ν,
        Summable fun S : {S : Finset ℕ // S.card = ν} ↦
          if (S.1 \ Finset.range m).card = r then q ^ (∑ x ∈ S.1, x) else 0 := by
      intro r _
      refine Summable.of_nonneg_of_le (fun S ↦ by split_ifs <;> positivity)
        (fun S ↦ by by_cases hS : (S.1 \ Finset.range m).card = r <;> simp [hS, pow_nonneg hq0.le])
        (summable_finset_card_pow_sum hq0 hq1 ν)
    rw [hcongr, Summable.tsum_finsetSum hsumm_r]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrν : r ≤ ν := (Finset.mem_Icc.mp hr).2
    let e : {S : {S : Finset ℕ // S.card = ν} // (S.1 \ Finset.range m).card = r} ≃
        ((Finset.range m).powersetCard (ν - r) × {T : Finset ℕ // T.card = r}) :=
      { toFun := fun ⟨S, hS⟩ ↦
          (⟨S.1 ∩ Finset.range m, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by
            have := Finset.card_sdiff_add_card_inter S.1 (Finset.range m)
            rw [hS, S.2] at this; omega⟩⟩,
           ⟨(S.1 \ Finset.range m).image (· - m), by
            rw [Finset.card_image_of_injOn, hS]
            intro a ha b hb hab
            have ha' : m ≤ a := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp ha).2)
            have hb' : m ≤ b := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hb).2)
            dsimp at hab
            omega⟩)
        invFun := fun ⟨A, B⟩ ↦
          ⟨⟨A.1 ∪ B.1.image (· + m), by
            have hdisj : Disjoint A.1 (B.1.image (· + m)) := by
              rw [Finset.disjoint_left]
              intro x hxA hxB
              have hx_lt := Finset.mem_range.mp ((Finset.mem_powersetCard.mp A.2).1 hxA)
              obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hxB
              omega
            rw [Finset.card_union_of_disjoint hdisj,
              (Finset.mem_powersetCard.mp A.2).2,
              Finset.card_image_of_injective _ (fun a b h ↦ by omega), B.2]
            omega⟩, by
            have hsdiff : (A.1 ∪ B.1.image (· + m)) \ Finset.range m = B.1.image (· + m) := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_range,
                not_lt]
              constructor
              · rintro ⟨(hxA | ⟨b, hb, rfl⟩), hxm⟩
                · exact absurd (Finset.mem_range.mp ((Finset.mem_powersetCard.mp A.2).1 hxA))
                    (not_lt.mpr hxm)
                · exact ⟨b, hb, rfl⟩
              · rintro ⟨b, hb, rfl⟩
                exact ⟨Or.inr ⟨b, hb, rfl⟩, Nat.le_add_left m b⟩
            rw [hsdiff, Finset.card_image_of_injective _ (fun a b h ↦ by omega), B.2]⟩
        left_inv := fun ⟨⟨S, hSc⟩, hSr⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; dsimp; ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_sdiff,
            Finset.mem_range]
          constructor
          · rintro (⟨hxS, _⟩ | ⟨c, ⟨y, ⟨hyS, hym⟩, hyc⟩, hcx⟩)
            · exact hxS
            · have : x = y := by omega
              exact this ▸ hyS
          · intro hxS
            by_cases hxm : x < m
            · exact Or.inl ⟨hxS, hxm⟩
            · exact Or.inr ⟨x - m, ⟨x, ⟨hxS, hxm⟩, rfl⟩, Nat.sub_add_cancel (not_lt.mp hxm)⟩
        right_inv := fun ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ ↦ by
          apply Prod.ext
          · apply Subtype.ext; dsimp; ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨(hxA | ⟨b, _, rfl⟩), hxm⟩
              · exact hxA
              · omega
            · intro hxA
              exact ⟨Or.inl hxA, Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hxA)⟩
          · apply Subtype.ext; dsimp; ext x
            simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_union, Finset.mem_range,
              not_lt]
            constructor
            · rintro ⟨y, ⟨(hyA | ⟨b, hb, hyb⟩), hym⟩, hyx⟩
              · exact absurd (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hyA))
                  (not_lt.mpr hym)
              · rw [← hyx, ← hyb, Nat.add_sub_cancel]
                exact hb
            · intro hxB
              exact ⟨x + m, ⟨Or.inr ⟨x, hxB, rfl⟩, Nat.le_add_left m x⟩, Nat.add_sub_cancel x m⟩ }
    have hsum_sub : (∑' S : {S : Finset ℕ // S.card = ν},
          if (S.1 \ Finset.range m).card = r then q ^ (∑ x ∈ S.1, x) else 0) =
        ∑' S : {S : {S : Finset ℕ // S.card = ν} // (S.1 \ Finset.range m).card = r},
          q ^ (∑ x ∈ S.1.1, x) := by
      let eqv : {S : {S : Finset ℕ // S.card = ν} // (S.1 \ Finset.range m).card = r} ≃
          ↑{S : {S : Finset ℕ // S.card = ν} | (S.1 \ Finset.range m).card = r} :=
        Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
      symm
      change (∑' S : {S : {S : Finset ℕ // S.card = ν} // (S.1 \ Finset.range m).card = r},
          q ^ (∑ x ∈ (eqv S).1.1, x)) = _
      rw [eqv.tsum_eq
        (fun c : ↑{S : {S : Finset ℕ // S.card = ν} | (S.1 \ Finset.range m).card = r} ↦
          q ^ (∑ x ∈ c.1.1, x)),
        tsum_subtype
          {S : {S : Finset ℕ // S.card = ν} | (S.1 \ Finset.range m).card = r}
          (fun S ↦ q ^ (∑ x ∈ S.1, x))]
      refine tsum_congr fun S ↦ ?_
      simp [Set.indicator_apply]
    rw [hsum_sub, ← e.symm.tsum_eq]
    have hpow_eq : ∀ p : (Finset.range m).powersetCard (ν - r) × {T : Finset ℕ // T.card = r},
        q ^ (∑ x ∈ (e.symm p).1.1, x) =
          (q ^ (r * m) * q ^ (∑ a ∈ p.1.1, a)) * q ^ (∑ b ∈ p.2.1, b) := by
      rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      change q ^ (∑ x ∈ A ∪ B.image (· + m), x) = _
      have hdisj : Disjoint A (B.image (· + m)) := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        have hx_lt := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hxA)
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hxB
        omega
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h ↦ by omega),
        Finset.sum_add_distrib, Finset.sum_const, hB, smul_eq_mul, pow_add, pow_add]
      dsimp only
      ring
    simp_rw [hpow_eq]
    have hsumm_A : Summable fun A : (Finset.range m).powersetCard (ν - r) ↦
        q ^ (r * m) * q ^ (∑ a ∈ A.1, a) := Summable.of_finite
    have hsumm_B : Summable fun B : {T : Finset ℕ // T.card = r} ↦ q ^ (∑ b ∈ B.1, b) :=
      summable_finset_card_pow_sum hq0 hq1 r
    have hprod := tsum_mul_tsum_of_summable_norm (hsumm_A.norm) (hsumm_B.norm)
    change ∑' p : (Finset.range m).powersetCard (ν - r) × {T : Finset ℕ // T.card = r},
        (q ^ (r * m) * q ^ (∑ a ∈ p.1.1, a)) * q ^ (∑ b ∈ p.2.1, b) = _
    rw [← hprod, tsum_fintype,
      Finset.sum_coe_sort ((Finset.range m).powersetCard (ν - r))
        (fun A ↦ q ^ (r * m) * q ^ (∑ a ∈ A, a)),
      ← Finset.mul_sum]
  rw [htsum_split, Finset.mul_sum, qUniformOrderCDF_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrν : r ≤ ν := (Finset.mem_Icc.mp hr).2
  rw [tsum_finset_card_pow_sum hq0 hq1 r, sum_range_powersetCard_qPow (ν - r) m]
  have h1q : (1 - q) ^ ν = (1 - q) ^ r * (1 - q) ^ (ν - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hrν]
  have hqch : ν.choose 2 = r * (ν - r) + r.choose 2 + (ν - r).choose 2 := by
    conv_lhs => rw [← Nat.add_sub_cancel' hrν, choose_two_add_eq]
  have hbin := QAnalogue.qBinom_mul_qFactorial q hrν
  have hbin_inv := qBinom_inv hq0.ne' hrν
  have hprod_eq := prod_one_sub_qPow_eq_qBinom hq0 ht.ne' (ν - r) m
  have hfac_r_ne : QAnalogue.qFactorial q r ≠ 0 := (qFactorial_pos hq0.le r).ne'
  have hfac_nr_ne : QAnalogue.qFactorial q (ν - r) ≠ 0 := (qFactorial_pos hq0.le (ν - r)).ne'
  have h1q_r_ne : (1 - q) ^ r ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hq1.ne')
  have ht_ne : t ^ r ≠ 0 := pow_ne_zero _ ht.ne'
  rw [mul_pow, ← pow_mul, mul_comm m r]
  have hstep : (QAnalogue.qFactorial q ν * (1 - q) ^ ν / q ^ (ν.choose 2)) *
      ((q ^ (r * m) * (q ^ ((ν - r).choose 2) * QAnalogue.qBinom q m (ν - r))) *
        (q ^ (r.choose 2) / ((1 - q) ^ r * QAnalogue.qFactorial q r))) =
      ((q ^ (r * (ν - r)))⁻¹ * QAnalogue.qBinom q ν r) * ((t ^ r * q ^ (r * m)) / t ^ r) *
        ((1 - q) ^ (ν - r) * QAnalogue.qFactorial q (ν - r) * QAnalogue.qBinom q m (ν - r)) := by
    rw [h1q, hqch, pow_add, pow_add, ← hbin]
    field_simp [hfac_r_ne, hfac_nr_ne, h1q_r_ne, ht_ne, pow_ne_zero (r * (ν - r)) hq0.ne',
      pow_ne_zero (r.choose 2) hq0.ne', pow_ne_zero ((ν - r).choose 2) hq0.ne']
  rw [hstep, ← hbin_inv, hprod_eq]

lemma prod_one_sub_grid_nonneg {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (a m : ℕ) :
    0 ≤ ∏ i : Fin a, (1 - (t * q ^ m) / (q ^ (i : ℕ) * t)) := by
  by_cases ham : a ≤ m
  · refine Finset.prod_nonneg fun i _ ↦ ?_
    have hi : (i : ℕ) ≤ m := by omega
    have hle : (t * q ^ m) / (q ^ (i : ℕ) * t) ≤ 1 := by
      rw [div_le_one (mul_pos (pow_pos hq0 _) ht)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hi) ht.le).trans
        (by rw [mul_comm])
    exact sub_nonneg.mpr hle
  · have hlt : m < a := not_le.mp ham
    have hzero : (∏ i : Fin a, (1 - (t * q ^ m) / (q ^ (i : ℕ) * t))) = 0 := by
      refine Finset.prod_eq_zero (i := ⟨m, hlt⟩) (Finset.mem_univ _) ?_
      have hqm_ne : q ^ m ≠ 0 := pow_ne_zero _ hq0.ne'
      field_simp [ht.ne', hqm_ne]
      ring
    rw [hzero]

private lemma qUniformOrderQDensity_nonneg_grid {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) {ν k : ℕ} (hkν : k ≤ ν) (m : ℕ) :
    0 ≤ qUniformOrderQDensity q t ν k (t * q ^ m) := by
  rw [qUniformOrderQDensity_eq hq0.ne' t hkν]
  have hfac1 : 0 ≤ QAnalogue.qFactorial q ν := (qFactorial_pos hq0.le ν).le
  have hfac2 : 0 ≤ QAnalogue.qFactorial q (k - 1) := (qFactorial_pos hq0.le (k - 1)).le
  have hfac3 : 0 ≤ QAnalogue.qFactorial q (ν - k) := (qFactorial_pos hq0.le (ν - k)).le
  exact mul_nonneg (by positivity) (prod_one_sub_grid_nonneg hq0 hq1 ht (ν - k) m)

private lemma isQContinuousOn_coord_of_cdf_grid {q t : ℝ} {ν : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (idx : Fin ν) {f F : ℝ → ℝ}
    (hf_nn : ∀ m : ℕ, 0 ≤ f (t * q ^ m))
    (hcdf : ∀ m : ℕ, P.real {ω | Y idx ω ≤ t * q ^ m} = F (t * q ^ m))
    (hderiv : ∀ m : ℕ, qDeriv q F (t * q ^ m) = f (t * q ^ m)) :
    IsQContinuousOn q t P (Y idx) f := by
  have hXm : AEMeasurable (Y idx) P := (measurable_pi_apply idx).comp_aemeasurable hY.1
  have hsupp : (P.map (Y idx)) (Set.range fun m : ℕ ↦ t * q ^ m)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hXm (Set.countable_range _).measurableSet.compl]
    refine measure_mono_null ?_ (ae_iff.mp (hY.qUniformJointOrder_ae_range hq0 hq1 ht))
    rintro ω hω ⟨S, hS⟩
    exact hω ⟨finsetToDescFun S idx, (hS idx).symm⟩
  exact isQContinuousOn_of_cdf_grid hq0 hq1 ht hXm hsupp hf_nn hcdf hderiv

/-- For ANY random vector `Y` satisfying
`IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν)`,
the `k`-th coordinate (`1 ≤ k ≤ ν`) is $q$-continuous on `[0, t]` with $q$-density
`qUniformOrderQDensity q t ν k` (`Vamvakari.tex` Theorem 3.3). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_isQContinuousOn_order {q t : ℝ} {ν k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hk1 : 1 ≤ k) (hkν : k ≤ ν) :
    IsQContinuousOn q t P (Y ⟨k - 1, by omega⟩) (qUniformOrderQDensity q t ν k) :=
  isQContinuousOn_coord_of_cdf_grid hY hq0 hq1 ht ⟨k - 1, by omega⟩
    (qUniformOrderQDensity_nonneg_grid hq0 hq1 ht hkν)
    (hY.qUniformJointOrder_cdf_order hq0 hq1 ht hk1 hkν)
    (fun m ↦ qDeriv_qUniformOrderCDF hq0 hq1.ne ht.ne'
      (mul_pos ht (pow_pos hq0 m)).ne' hk1 hkν)

/-- Maximum `k = ν` marginal CDF from `qUniformJointOrderClosedQDensity`: matches `qUniformMaxCDF`
on the grid (`Vamvakari.tex` Eq. (41)). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_cdf_max {q t : ℝ} {ν : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hν : 1 ≤ ν) (m : ℕ) :
    P.real {ω | Y ⟨ν - 1, by omega⟩ ω ≤ t * q ^ m} = qUniformMaxCDF t ν (t * q ^ m) := by
  rw [hY.qUniformJointOrder_cdf_order hq0 hq1 ht hν le_rfl m, qUniformOrderCDF_def,
    Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Fin.prod_univ_zero, mul_one,
    QAnalogue.qBinom_self, one_mul, qUniformMaxCDF_def]

/-- Maximum `k = ν` marginal $q$-continuity from `qUniformJointOrderClosedQDensity`: matches
`qUniformMaxQDensity` (`Vamvakari.tex` Eq. (42)). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_isQContinuousOn_max {q t : ℝ} {ν : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hν : 1 ≤ ν) :
    IsQContinuousOn q t P (Y ⟨ν - 1, by omega⟩) (qUniformMaxQDensity q t ν) :=
  isQContinuousOn_coord_of_cdf_grid hY hq0 hq1 ht ⟨ν - 1, by omega⟩
    (fun m ↦ mul_nonneg (qInt_pos hq0.le hν).le
      (div_nonneg (pow_nonneg (mul_nonneg ht.le (pow_nonneg hq0.le m)) _) (pow_nonneg ht.le _)))
    (hY.qUniformJointOrder_cdf_max hq0 hq1 ht hν)
    (fun _ ↦ qDeriv_qUniformMaxCDF hq1.ne ν)

/-- Minimum `k = 1` marginal CDF from `qUniformJointOrderClosedQDensity`: matches `qUniformMinCDF`
on the grid (`Vamvakari.tex` Eq. (43)). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_cdf_min {q t : ℝ} {ν : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hν : 1 ≤ ν) (m : ℕ) :
    P.real {ω | Y ⟨0, hν⟩ ω ≤ t * q ^ m} = qUniformMinCDF q t ν (t * q ^ m) := by
  classical
  let idx : Fin ν := ⟨0, hν⟩
  have hcompl : P.real {ω | Y idx ω ≤ t * q ^ m} = 1 - P.real {ω | t * q ^ m < Y idx ω} := by
    have hm₀ : NullMeasurableSet {ω | Y idx ω ≤ t * q ^ m} P :=
      ((measurable_pi_apply idx).comp_aemeasurable hY.1).nullMeasurableSet_preimage
        measurableSet_Iic
    have hc : {ω | Y idx ω ≤ t * q ^ m}ᶜ = {ω | t * q ^ m < Y idx ω} := by ext ω; simp
    have hsum := measureReal_add_measureReal_compl₀ hm₀ (μ := P)
    rw [probReal_univ, hc] at hsum
    linarith
  have hR_meas : MeasurableSet {x : Fin ν → ℝ | t * q ^ m < x idx} :=
    (measurable_pi_apply idx) measurableSet_Ioi
  rw [hcompl, hY.qUniformJointOrder_measureReal_eq_tsum hq0 hq1 ht hR_meas, qUniformMinCDF_def]
  have hchar : ∀ S : {S : Finset ℕ // S.card = ν},
      t * q ^ m < t * q ^ (finsetToDescFun S idx) ↔ S.1 ⊆ Finset.range m := by
    intro S
    rw [(grid_strictAnti'' hq0 hq1 ht).lt_iff_gt]
    constructor
    · intro hlt x hxS
      rw [← image_finsetToDescFun S] at hxS
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxS
      have hj0 : idx ≤ j := Fin.le_def.mpr (Nat.zero_le j.1)
      exact Finset.mem_range.mpr (lt_of_le_of_lt ((strictAnti_finsetToDescFun S).antitone hj0) hlt)
    · intro hsub
      have hmem : finsetToDescFun S idx ∈ S.1 := by
        rw [← image_finsetToDescFun S]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact Finset.mem_range.mp (hsub hmem)
  let emb : ↥((Finset.range m).powersetCard ν) ↪ {S : Finset ℕ // S.card = ν} :=
    ⟨fun A ↦ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
     fun _ _ h ↦ Subtype.ext (congrArg (fun S : {S : Finset ℕ // S.card = ν} ↦ S.1) h)⟩
  let T : Finset {S : Finset ℕ // S.card = ν} :=
    ((Finset.range m).powersetCard ν).attach.map emb
  have htsum_eq : (∑' S : {S : Finset ℕ // S.card = ν},
        if t * q ^ m < t * q ^ (finsetToDescFun S idx) then q ^ (∑ x ∈ S.1, x) else 0) =
      ∑ A ∈ (Finset.range m).powersetCard ν, q ^ (∑ x ∈ A, x) := by
    rw [tsum_eq_sum (s := T)]
    · rw [Finset.sum_map]
      have hterm : ∀ A ∈ ((Finset.range m).powersetCard ν).attach,
          (if t * q ^ m < t * q ^ (finsetToDescFun (emb A) idx)
            then q ^ (∑ x ∈ (emb A).1, x) else 0) = q ^ (∑ x ∈ A.1, x) := fun A _ ↦ by
        have hsub : A.1 ⊆ Finset.range m := (Finset.mem_powersetCard.mp A.2).1
        have hcond : t * q ^ m < t * q ^ (finsetToDescFun (emb A) idx) :=
          (hchar (emb A)).mpr hsub
        rw [ite_eq_left hcond]; rfl
      rw [Finset.sum_congr rfl hterm]
      exact Finset.sum_attach ((Finset.range m).powersetCard ν) (fun A ↦ q ^ (∑ x ∈ A, x))
    · intro S hST
      by_cases hcond : t * q ^ m < t * q ^ (finsetToDescFun S idx)
      · exfalso; apply hST
        have hmem : S.1 ∈ (Finset.range m).powersetCard ν :=
          Finset.mem_powersetCard.mpr ⟨(hchar S).mp hcond, S.2⟩
        exact Finset.mem_map.mpr ⟨⟨S.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      · simp [hcond]
  rw [htsum_eq, sum_range_powersetCard_qPow ν m]
  have hq_ne : q ^ (ν.choose 2) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hmul : (QAnalogue.qFactorial q ν * (1 - q) ^ ν / q ^ (ν.choose 2)) *
      (q ^ (ν.choose 2) * QAnalogue.qBinom q m ν) =
      (1 - q) ^ ν * QAnalogue.qFactorial q ν * QAnalogue.qBinom q m ν := by
    field_simp [hq_ne]
  rw [hmul, prod_one_sub_qPow_eq_qBinom hq0 ht.ne' ν m]

/-- Minimum `k = 1` marginal $q$-continuity from `qUniformJointOrderClosedQDensity`: matches
`qUniformMinQDensity` (`Vamvakari.tex` Eq. (44)). -/
theorem IsMultivariateQContinuousOn.qUniformJointOrder_isQContinuousOn_min {q t : ℝ} {ν : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Fin ν → Ω → ℝ}
    (hY : IsMultivariateQContinuousOn q t P Y (qUniformJointOrderClosedQDensity q t ν))
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (hν : 1 ≤ ν) :
    IsQContinuousOn q t P (Y ⟨0, hν⟩) (qUniformMinQDensity q t ν) :=
  isQContinuousOn_coord_of_cdf_grid hY hq0 hq1 ht ⟨0, hν⟩
    (fun m ↦ by
      rw [qUniformMinQDensity_def]
      exact mul_nonneg (div_nonneg (qInt_pos hq0.le hν).le (mul_nonneg (pow_nonneg hq0.le _) ht.le))
        (prod_one_sub_grid_nonneg hq0 hq1 ht (ν - 1) m))
    (hY.qUniformJointOrder_cdf_min hq0 hq1 ht hν)
    (fun m ↦ qDeriv_qUniformMinCDF hq0 hq1.ne ht.ne' (mul_pos ht (pow_pos hq0 m)).ne' hν)

end UnivariateOrderLaws

/-! ### Grid characterizations for multivariate & bivariate $q$-continuity -/

section GridCharacterizations

/-- Characterization of `IsMultivariateQContinuousOn` by grid-point singleton probabilities. -/
theorem isMultivariateQContinuousOn_of_singleton_grid {q β : ℝ} {k : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Fin k → Ω → ℝ} {f : (Fin k → ℝ) → ℝ}
    (hXm : AEMeasurable (fun ω i ↦ X i ω) P)
    (hsupp : (P.map fun ω i ↦ X i ω)
      (Set.range fun n : Fin k → ℕ ↦ fun i ↦ β * q ^ (n i))ᶜ = 0)
    (hf_nn : ∀ n : Fin k → ℕ, 0 ≤ f (fun i ↦ β * q ^ (n i)))
    (hsing : ∀ n : Fin k → ℕ,
      P.real {ω | ∀ i : Fin k, X i ω = β * q ^ (n i)} =
        (∏ i : Fin k, (1 - q) * β * q ^ (n i)) * f (fun i ↦ β * q ^ (n i))) :
    IsMultivariateQContinuousOn q β P X f := by
  refine ⟨hXm, ?_, hf_nn⟩
  let μ₁ : Measure (Fin k → ℝ) := P.map fun ω i ↦ X i ω
  let μ₂ : Measure (Fin k → ℝ) :=
    (Measure.pi fun _ : Fin k ↦ fermatMeasure q β).withDensity fun x ↦ ENNReal.ofReal (f x)
  let G : Set (Fin k → ℝ) := Set.range fun n : Fin k → ℕ ↦ fun i ↦ β * q ^ (n i)
  have hφ_inj : Function.Injective (fun (n : Fin k → ℕ) (i : Fin k) ↦ β * q ^ (n i)) := by
    intro n₁ n₂ h; ext i; exact grid_injective'' hq0 hq1 hβ (congrFun h i)
  have hG₂ : μ₂ Gᶜ = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    convert prod_fermat_compl_range_null' hq0.le hq1 hβ.le k using 2
    ext x
    simp only [Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_ofPred_eq, G]
    constructor
    · intro h; by_contra hall; push Not at hall; choose n hn using hall; exact h n (funext hn)
    · rintro ⟨i, hi⟩ n hn; exact hi (n i) (congrFun hn i)
  have hsing_meas : ∀ n : Fin k → ℕ, μ₁ {fun i ↦ β * q ^ (n i)} = μ₂ {fun i ↦ β * q ^ (n i)} := by
    intro n
    let y : Fin k → ℝ := fun i ↦ β * q ^ (n i)
    have _ : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map P _
    have hpre : {ω | ∀ i : Fin k, X i ω = β * q ^ (n i)} =
        (fun ω i ↦ X i ω) ⁻¹' {y} := by
      ext ω; simp [y, funext_iff]
    have hμ₁_real : μ₁.real {y} = (∏ i : Fin k, (1 - q) * β * q ^ (n i)) * f y := by
      change (P.map fun ω i ↦ X i ω).real {y} = _
      rw [map_measureReal_apply_of_aemeasurable hXm (MeasurableSet.singleton _), ← hpre]
      exact hsing n
    have _ : IsFiniteMeasure (fermatMeasure q β) :=
      isFiniteMeasure_fermatMeasure hq0.le hq1 hβ.le
    have hprod_ferm : (Measure.pi fun _ : Fin k ↦ fermatMeasure q β) {y} =
        ENNReal.ofReal (∏ i : Fin k, (1 - q) * β * q ^ (n i)) := by
      have hsing_pi : ({y} : Set (Fin k → ℝ)) = Set.univ.pi fun i ↦ {y i} := by
        ext z; simp [funext_iff]
      rw [hsing_pi, Measure.pi_pi]
      have hfac : ∀ i : Fin k, fermatMeasure q β {y i} =
          ENNReal.ofReal ((1 - q) * β * q ^ (n i)) :=
        fun i ↦ fermatMeasure_singleton_grid' hq0 hq1 hβ (n i)
      simp_rw [hfac]
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ (1 - q) * β * q ^ (n i) := fun i _ ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le _)
      exact (ENNReal.ofReal_prod_of_nonneg hnn).symm
    have hprod_nn : 0 ≤ ∏ i : Fin k, (1 - q) * β * q ^ (n i) :=
      Finset.prod_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) hβ.le) (pow_nonneg hq0.le _)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ {y}), ← measureReal_def, hμ₁_real]
    dsimp only [μ₂]
    rw [withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton, hprod_ferm,
      ENNReal.ofReal_mul hprod_nn, mul_comm]
  ext A _
  have hcov₁ : μ₁ A = μ₁ (A ∩ G) := by
    have hu : A ⊆ (A ∩ G) ∪ Gᶜ := fun x hx ↦ by
      by_cases hxg : x ∈ G
      · exact Or.inl ⟨hx, hxg⟩
      · exact Or.inr hxg
    refine le_antisymm ((measure_mono hu).trans ((measure_union_le _ _).trans ?_))
      (measure_mono Set.inter_subset_left)
    change μ₁ (A ∩ G) + (P.map fun ω i ↦ X i ω) Gᶜ ≤ μ₁ (A ∩ G)
    rw [hsupp, add_zero]
  have hcov₂ : μ₂ A = μ₂ (A ∩ G) := by
    have hu : A ⊆ (A ∩ G) ∪ Gᶜ := fun x hx ↦ by
      by_cases hxg : x ∈ G
      · exact Or.inl ⟨hx, hxg⟩
      · exact Or.inr hxg
    refine le_antisymm ((measure_mono hu).trans ((measure_union_le _ _).trans ?_))
      (measure_mono Set.inter_subset_left)
    rw [hG₂, add_zero]
  have hiU : A ∩ G = ⋃ n : {n : Fin k → ℕ // (fun i ↦ β * q ^ (n i)) ∈ A},
      {fun i ↦ β * q ^ (n.1 i)} := by
    ext y
    simp only [Set.mem_inter_iff, G, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff,
      Subtype.exists]
    exact ⟨fun ⟨hyA, n, hn⟩ ↦ ⟨n, hn ▸ hyA, hn.symm⟩, fun ⟨n, hnA, hny⟩ ↦ ⟨hny ▸ hnA, n, hny.symm⟩⟩
  have hdisjU : Pairwise fun n₁ n₂ : {n : Fin k → ℕ // (fun i ↦ β * q ^ (n i)) ∈ A} ↦
      Disjoint ({fun i ↦ β * q ^ (n₁.1 i)} : Set (Fin k → ℝ)) {fun i ↦ β * q ^ (n₂.1 i)} :=
    fun n₁ n₂ hne ↦ Set.disjoint_singleton.2 fun h ↦ hne (Subtype.ext (hφ_inj h))
  rw [hcov₁, hcov₂, hiU, measure_iUnion hdisjU fun _ ↦ MeasurableSet.singleton _,
    measure_iUnion hdisjU fun _ ↦ MeasurableSet.singleton _]
  exact tsum_congr fun n ↦ hsing_meas n.1

end GridCharacterizations

/-! ### Canonical permutation-symmetric witness for `orderStatisticVector` -/

section CanonicalProbabilityWitness

private noncomputable def finsetPermEquivInjective (ν : ℕ) :
    ({S : Finset ℕ // S.card = ν} × Equiv.Perm (Fin ν)) ≃
      {m : Fin ν → ℕ // Function.Injective m} := by
  classical
  refine
    { toFun := fun ⟨S, σ⟩ ↦
        ⟨fun i ↦ finsetToDescFun S (σ⁻¹ i),
          (strictAnti_finsetToDescFun S).injective.comp σ⁻¹.injective⟩
      invFun := fun m ↦ ?_
      left_inv := ?_
      right_inv := ?_ }
  · let S : {S : Finset ℕ // S.card = ν} := ⟨Finset.univ.image m.1, by
      rw [Finset.card_image_of_injective _ m.2, Finset.card_fin]⟩
    let e₁ : Fin ν ≃ S.1 := Equiv.ofBijective
      (fun i ↦ ⟨m.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ m.2 (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
    let e₂ : Fin ν ≃ S.1 := Equiv.ofBijective
      (fun i ↦ ⟨finsetToDescFun S i, by
        rw [← image_finsetToDescFun S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ (strictAnti_finsetToDescFun S).injective (congrArg Subtype.val h),
       fun ⟨y, hy⟩ ↦ by
         have hy' : y ∈ Finset.univ.image (finsetToDescFun S) :=
           (image_finsetToDescFun S).symm ▸ hy
         obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy'; exact ⟨i, rfl⟩⟩
    exact (S, e₂.trans e₁.symm)
  · rintro ⟨S, σ⟩
    dsimp only
    let S' : {T : Finset ℕ // T.card = ν} :=
      ⟨Finset.univ.image (fun i ↦ finsetToDescFun S (σ⁻¹ i)), by
        rw [Finset.card_image_of_injective Finset.univ
          (fun i j h ↦ σ⁻¹.injective ((strictAnti_finsetToDescFun S).injective h)),
          Finset.card_fin]⟩
    have hS : S' = S := by
      apply Subtype.ext
      rw [← image_finsetToDescFun S]
      ext x
      simp only [S', Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩
    apply Prod.ext hS
    apply Equiv.Perm.ext
    intro i
    dsimp only
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    apply Subtype.ext
    change finsetToDescFun S' i = finsetToDescFun S (σ⁻¹ (σ i))
    have hdesc : finsetToDescFun S' = finsetToDescFun S := congrArg finsetToDescFun hS
    simp [hdesc]
  · intro m
    apply Subtype.ext; dsimp only; ext i
    let S : {T : Finset ℕ // T.card = ν} := ⟨Finset.univ.image m.1, by
      rw [Finset.card_image_of_injective _ m.2, Finset.card_fin]⟩
    let e₁ : Fin ν ≃ S.1 := Equiv.ofBijective
      (fun j ↦ ⟨m.1 j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun j₁ j₂ h ↦ m.2 (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩
    let e₂ : Fin ν ≃ S.1 := Equiv.ofBijective
      (fun j ↦ ⟨finsetToDescFun S j, by
        rw [← image_finsetToDescFun S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun j₁ j₂ h ↦ (strictAnti_finsetToDescFun S).injective (congrArg Subtype.val h),
       fun ⟨y, hy⟩ ↦ by
         have hy' : y ∈ Finset.univ.image (finsetToDescFun S) :=
           (image_finsetToDescFun S).symm ▸ hy
         obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy'; exact ⟨j, rfl⟩⟩
    have hinv : (e₂.trans e₁.symm)⁻¹ = e₁.trans e₂.symm := rfl
    change finsetToDescFun S ((e₂.trans e₁.symm)⁻¹ i) = m.1 i
    rw [hinv, Equiv.trans_apply]
    have h1 := congrArg Subtype.val (e₂.apply_symm_apply (e₁ i))
    exact h1

/-- Canonical probability-space realization of `qUniformJointOrderClosedQDensity q t ν` as the
joint $q$-density of `orderStatisticVector X` for a permutation-symmetric multivariate
$q$-continuous random vector `X` (Vamvakari Proposition 3.10 & Corollary 3.11). -/
theorem exists_orderStatisticVector_qUniformJointOrderClosedQDensity {q t : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) (ν : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin ν → Ω → ℝ)
        (f : (Fin ν → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
        IsMultivariateQContinuousOn q t P X f ∧
        IsMultivariateQContinuousOn q t P (orderStatisticVector X)
          (qUniformJointOrderClosedQDensity q t ν) := by
  classical
  let c : ℝ := (ν.factorial : ℝ)⁻¹ * (QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν))
  let f : (Fin ν → ℝ) → ℝ := fun x ↦
    if h : ∃ m : Fin ν → ℕ, x = fun i ↦ t * q ^ (m i) then
      if Function.Injective h.choose then c else 0
    else 0
  let μ₀ : Measure (Fin ν → ℝ) := Measure.pi fun _ : Fin ν ↦ fermatMeasure q t
  let P : Measure (Fin ν → ℝ) := μ₀.withDensity fun x ↦ ENNReal.ofReal (f x)
  let X : Fin ν → (Fin ν → ℝ) → ℝ := fun i x ↦ x i
  have hc_nn : 0 ≤ c := by
    have hfac := (qFactorial_pos hq0.le ν).le
    positivity
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ₀ = 1 := by
    let φ : (Fin ν → ℕ) → (Fin ν → ℝ) := fun n i ↦ t * q ^ (n i)
    let G : Set (Fin ν → ℝ) := Set.range φ
    have hφ_inj : Function.Injective φ := fun n₁ n₂ h ↦ by
      ext i; exact grid_injective'' hq0 hq1 ht (congrFun h i)
    have hGc : Gᶜ = {x : Fin ν → ℝ | ∃ i : Fin ν, x i ∉ Set.range fun m : ℕ ↦ t * q ^ m} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_ofPred_eq, G, φ]
      constructor
      · intro h; by_contra hall; push Not at hall; choose n hn using hall; exact h n (funext hn)
      · rintro ⟨i, hi⟩ n hn; exact hi (n i) (congrFun hn i)
    have hG_null : μ₀ Gᶜ = 0 := hGc ▸ prod_fermat_compl_range_null' hq0.le hq1 ht.le ν
    have hG_eq : G = ⋃ n : Fin ν → ℕ, {φ n} := by ext x; simp [G, φ]
    have hdisj : Pairwise fun n₁ n₂ : Fin ν → ℕ ↦ Disjoint ({φ n₁} : Set (Fin ν → ℝ)) {φ n₂} :=
      fun n₁ n₂ hne ↦ Set.disjoint_singleton.2 fun h ↦ hne (hφ_inj h)
    have hcov : μ₀.restrict Set.univ = μ₀.restrict G := by
      rw [Measure.restrict_univ]
      exact (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hG_null)).symm
    have hsum_enn : ∫⁻ x, ENNReal.ofReal (f x) ∂μ₀ =
        ∑' n : Fin ν → ℕ,
          ENNReal.ofReal ((∏ i : Fin ν, (1 - q) * t * q ^ (n i)) * f (φ n)) := by
      rw [← setLIntegral_univ, ← Measure.restrict_univ (μ := μ₀), hcov, Measure.restrict_univ,
        hG_eq, lintegral_iUnion (fun _ ↦ MeasurableSet.singleton _) hdisj]
      refine tsum_congr fun n ↦ ?_
      have hsing_pi : ({φ n} : Set (Fin ν → ℝ)) = Set.univ.pi fun i ↦ {φ n i} := by
        ext z; simp [funext_iff]
      have _ : IsFiniteMeasure (fermatMeasure q t) :=
        isFiniteMeasure_fermatMeasure hq0.le hq1 ht.le
      have hμ₀_sing : μ₀ {φ n} = ENNReal.ofReal (∏ i : Fin ν, (1 - q) * t * q ^ (n i)) := by
        change (Measure.pi fun _ : Fin ν ↦ fermatMeasure q t) {φ n} = _
        rw [hsing_pi, Measure.pi_pi]
        have hfac : ∀ i : Fin ν,
            fermatMeasure q t {φ n i} = ENNReal.ofReal ((1 - q) * t * q ^ (n i)) := fun i ↦ by
          dsimp only [φ]
          exact fermatMeasure_singleton_grid' hq0 hq1 ht (n i)
        simp_rw [hfac]
        exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) ht.le) (pow_nonneg hq0.le _)).symm
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, hμ₀_sing,
        smul_eq_mul, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) ht.le) (pow_nonneg hq0.le _))]
    have hf_phi : ∀ n : Fin ν → ℕ,
        f (φ n) = if Function.Injective n then c else 0 := fun n ↦ by
      have hex : ∃ m : Fin ν → ℕ, φ n = fun i ↦ t * q ^ (m i) := ⟨n, rfl⟩
      have hch : hex.choose = n := (hφ_inj hex.choose_spec).symm
      dsimp only [f]
      rw [dite_eq_left hex, hch]
    have htsum_real : (∑' n : Fin ν → ℕ,
          (∏ i : Fin ν, (1 - q) * t * q ^ (n i)) * f (φ n)) = 1 := by
      have hcongr : (∑' n : Fin ν → ℕ, (∏ i : Fin ν, (1 - q) * t * q ^ (n i)) * f (φ n)) =
          ∑' n : Fin ν → ℕ,
            if Function.Injective n then
              ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, n i)
            else 0 := by
        refine tsum_congr fun n ↦ ?_
        rw [hf_phi n]
        split_ifs with hinj
        · have hprod_n : (∏ i : Fin ν, (1 - q) * t * q ^ (n i)) =
              (1 - q) ^ ν * t ^ ν * q ^ (∑ i : Fin ν, n i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
          rw [hprod_n]; ring
        · simp
      rw [hcongr]
      have hsub_tsum : (∑' n : Fin ν → ℕ,
            if Function.Injective n then
              ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, n i)
            else 0) =
          ∑' m : {m : Fin ν → ℕ // Function.Injective m},
            ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, m.1 i) := by
        let eqv : {m : Fin ν → ℕ // Function.Injective m} ≃
            ↑{m : Fin ν → ℕ | Function.Injective m} :=
          Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
        symm
        change (∑' m : {m : Fin ν → ℕ // Function.Injective m},
            ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, (eqv m).1 i)) = _
        rw [eqv.tsum_eq
          (fun c_m : ↑{m : Fin ν → ℕ | Function.Injective m} ↦
            ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, c_m.1 i)),
          tsum_subtype
            {m : Fin ν → ℕ | Function.Injective m}
            (fun m ↦ ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, m i))]
        refine tsum_congr fun n ↦ ?_
        simp [Set.indicator_apply]
      rw [hsub_tsum, ← (finsetPermEquivInjective ν).tsum_eq]
      have hterm_eq : ∀ p : {S : Finset ℕ // S.card = ν} × Equiv.Perm (Fin ν),
          ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, (finsetPermEquivInjective ν p).1 i) =
            ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ x ∈ p.1.1, x) := by
        rintro ⟨S, σ⟩
        change ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, finsetToDescFun S (σ⁻¹ i)) = _
        rw [Equiv.sum_comp σ⁻¹ (finsetToDescFun S), sum_finsetToDescFun S]
      simp_rw [hterm_eq]
      have hsumm_S : Summable fun S : {S : Finset ℕ // S.card = ν} ↦
          ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ x ∈ S.1, x) :=
        (summable_finset_card_pow_sum hq0 hq1 ν).mul_left _
      have hsumm_P : Summable fun _ : Equiv.Perm (Fin ν) ↦ (1 : ℝ) := Summable.of_finite
      have hprod := tsum_mul_tsum_of_summable_norm hsumm_S.norm hsumm_P.norm
      have hprod' : (∑' p : {S : Finset ℕ // S.card = ν} × Equiv.Perm (Fin ν),
            ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ x ∈ p.1.1, x)) =
          (∑' S : {S : Finset ℕ // S.card = ν},
              ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ x ∈ S.1, x)) *
            (∑' _ : Equiv.Perm (Fin ν), (1 : ℝ)) := by
        convert hprod.symm using 1; simp
      rw [hprod', tsum_mul_left, tsum_finset_card_pow_sum hq0 hq1 ν, tsum_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one, c]
      have h1q_ne : (1 - q) ^ ν ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hq1.ne')
      have hfac_ne : QAnalogue.qFactorial q ν ≠ 0 := (qFactorial_pos hq0.le ν).ne'
      have hq_ne : q ^ (ν.choose 2) ≠ 0 := pow_ne_zero _ hq0.ne'
      have ht_ne : t ^ ν ≠ 0 := pow_ne_zero _ ht.ne'
      have hnfact_ne : (ν.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)
      field_simp [h1q_ne, hfac_ne, hq_ne, ht_ne, hnfact_ne]
    have hnn_term : ∀ n : Fin ν → ℕ, 0 ≤ (∏ i : Fin ν, (1 - q) * t * q ^ (n i)) * f (φ n) :=
      fun n ↦ mul_nonneg
        (Finset.prod_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) ht.le) (pow_nonneg hq0.le _))
        (by dsimp [f]; split_ifs <;> positivity)
    have hsumm_real : Summable fun n : Fin ν → ℕ ↦
        (∏ i : Fin ν, (1 - q) * t * q ^ (n i)) * f (φ n) := by
      have hsub_sum : (fun n : Fin ν → ℕ ↦ (∏ i : Fin ν, (1 - q) * t * q ^ (n i)) * f (φ n)) =
          fun n ↦ if Function.Injective n then
            ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, n i) else 0 := by
        ext n; rw [hf_phi n]; split_ifs with hinj
        · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]; ring
        · simp
      rw [hsub_sum]
      have hsub_summ : Summable fun m : {m : Fin ν → ℕ // Function.Injective m} ↦
          ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, m.1 i) := by
        rw [← (finsetPermEquivInjective ν).summable_iff]
        have hterm_eq : ∀ p : {S : Finset ℕ // S.card = ν} × Equiv.Perm (Fin ν),
            ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, (finsetPermEquivInjective ν p).1 i) =
              ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ x ∈ p.1.1, x) := by
          rintro ⟨S, σ⟩
          change ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, finsetToDescFun S (σ⁻¹ i)) = _
          rw [Equiv.sum_comp σ⁻¹ (finsetToDescFun S), sum_finsetToDescFun S]
        have hcomp_eq : (fun p : {S : Finset ℕ // S.card = ν} × Equiv.Perm (Fin ν) ↦
              ((1 - q) ^ ν * t ^ ν * c) *
                q ^ (∑ i : Fin ν, (finsetPermEquivInjective ν p).1 i)) =
            fun p ↦ ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ x ∈ p.1.1, x) :=
          funext hterm_eq
        change Summable (fun p ↦ ((1 - q) ^ ν * t ^ ν * c) *
          q ^ (∑ i : Fin ν, (finsetPermEquivInjective ν p).1 i))
        rw [hcomp_eq]
        have hsumm_S := ((summable_finset_card_pow_sum hq0 hq1 ν).mul_left
          ((1 - q) ^ ν * t ^ ν * c)).norm
        exact (summable_mul_of_summable_norm hsumm_S
          (Summable.of_finite : Summable fun _ : Equiv.Perm (Fin ν) ↦ ‖(1 : ℝ)‖)).congr
          fun p ↦ by simp
      let eqv : {m : Fin ν → ℕ // Function.Injective m} ≃
          ↑{m : Fin ν → ℕ | Function.Injective m} :=
        Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
      have hsub_summ' : Summable
          ((fun m : {m : Fin ν → ℕ // Function.Injective m} ↦
            ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, m.1 i)) ∘ eqv.symm) :=
        (eqv.symm.summable_iff).mpr hsub_summ
      have hind := (summable_subtype_iff_indicator
          (s := {m : Fin ν → ℕ | Function.Injective m})
          (f := fun n : Fin ν → ℕ ↦ ((1 - q) ^ ν * t ^ ν * c) * q ^ (∑ i : Fin ν, n i))).mp
        hsub_summ'
      exact hind.congr fun n ↦ by simp [Set.indicator_apply]
    rw [hsum_enn, ← ENNReal.ofReal_tsum_of_nonneg hnn_term hsumm_real, htsum_real,
      ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P := ⟨by
    change (μ₀.withDensity fun x ↦ ENNReal.ofReal (f x)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hlint]⟩
  have hX_qcont : IsMultivariateQContinuousOn q t P X f := by
    refine ⟨measurable_id.aemeasurable, ?_, fun n ↦ ?_⟩
    · change P.map id = _
      rw [Measure.map_id]
    · dsimp [f]; split_ifs <;> positivity
  have hord_ae : ∀ᵐ x ∂P, (fun i ↦ orderStatisticVector X i x) ∈ qorderedClosedSet q t ν := by
    have hP_null : P {x : Fin ν → ℝ | f x = 0} = 0 := by
      change (μ₀.withDensity fun x ↦ ENNReal.ofReal (f x)) {x | f x = 0} = 0
      have hzero_meas : MeasurableSet {x : Fin ν → ℝ | f x = 0} := by
        let G : Set (Fin ν → ℝ) := Set.range fun n : Fin ν → ℕ ↦ fun i ↦ t * q ^ (n i)
        have heq : {x : Fin ν → ℝ | f x = 0} =
            (⋃ m : {m : Fin ν → ℕ // Function.Injective m},
              if c = 0 then {fun i ↦ t * q ^ (m.1 i)} else ∅) ∪
              (⋃ m : {m : Fin ν → ℕ // ¬ Function.Injective m},
                {fun i ↦ t * q ^ (m.1 i)}) ∪ Gᶜ := by
          ext x
          by_cases hxG : x ∈ G
          · obtain ⟨n, rfl⟩ := hxG
            have hex : ∃ m : Fin ν → ℕ, (fun i ↦ t * q ^ (n i)) = fun i ↦ t * q ^ (m i) := ⟨n, rfl⟩
            have hch : hex.choose = n := by
              ext i; exact grid_injective'' hq0 hq1 ht (congrFun hex.choose_spec i).symm
            have hfx_eq : f (fun i ↦ t * q ^ (n i)) = if Function.Injective n then c else 0 := by
              dsimp only [f]
              rw [dite_eq_left hex, hch]
            simp only [Set.mem_ofPred_eq, hfx_eq, Set.mem_union, Set.mem_iUnion,
              Set.mem_singleton_iff, Set.mem_compl_iff]
            have hnot_gc : ¬ (fun i ↦ t * q ^ (n i)) ∉ G := not_not.mpr ⟨n, rfl⟩
            by_cases hinj : Function.Injective n
            · simp only [ite_true, hinj, hnot_gc, or_false]
              constructor
              · intro hc0; left; refine ⟨⟨n, hinj⟩, ?_⟩; simp [hc0]
              · rintro (⟨⟨m, _⟩, hmem⟩ | ⟨⟨m, hnot⟩, heq_m⟩)
                · split_ifs at hmem with hc0
                  · exact hc0
                  · exact absurd hmem (Set.notMem_empty _)
                · have hm_eq : n = m := funext fun i ↦
                    grid_injective'' hq0 hq1 ht (congrFun heq_m i)
                  exact absurd (hm_eq ▸ hinj) hnot
            · simp only [hinj, ite_false, true_iff]
              left; right; exact ⟨⟨n, hinj⟩, rfl⟩
          · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff,
              hxG, not_false_eq_true, or_true, iff_true]
            dsimp only [f]
            exact dite_eq_right fun h ↦ absurd ⟨h.choose, h.choose_spec.symm⟩ hxG
        rw [heq]
        exact ((MeasurableSet.iUnion fun _ ↦ by split_ifs <;> simp).union
          (MeasurableSet.iUnion fun _ ↦ MeasurableSet.singleton _)).union
          (Set.countable_range _).measurableSet.compl
      rw [withDensity_apply _ hzero_meas]
      have hzero : ∀ x ∈ {x : Fin ν → ℝ | f x = 0}, ENNReal.ofReal (f x) = 0 := by
        intro x hx; simp [Set.mem_ofPred_eq.mp hx]
      rw [setLIntegral_congr_fun hzero_meas hzero]
      simp
    have hae_nz : ∀ᵐ x ∂P, f x ≠ 0 :=
      ae_iff.mpr (by simpa only [ne_eq, not_not] using hP_null)
    filter_upwards [hae_nz] with x hfx
    have hnot_f0 : ∃ m : Fin ν → ℕ, x = fun i ↦ t * q ^ (m i) := by
      by_contra hnot
      exact hfx (by dsimp only [f]; exact dite_eq_right hnot)
    obtain ⟨m, rfl⟩ := hnot_f0
    have hex : ∃ m' : Fin ν → ℕ, (fun i ↦ t * q ^ (m i)) = fun i ↦ t * q ^ (m' i) := ⟨m, rfl⟩
    have hch : hex.choose = m := by
      ext i; exact grid_injective'' hq0 hq1 ht (congrFun hex.choose_spec i).symm
    have hm_inj : Function.Injective m := by
      by_contra hnot
      apply hfx
      dsimp only [f]
      rw [dite_eq_left hex, hch, ite_eq_right hnot]
    have hx_inj : Function.Injective (fun i ↦ t * q ^ (m i)) :=
      (grid_injective'' hq0 hq1 ht).comp hm_inj
    have hsort_mono : StrictMono (fun i ↦ X (Tuple.sort (fun j ↦ t * q ^ (m j)) i)
        (fun j ↦ t * q ^ (m j))) := by
      intro i j hij
      have hmono := Tuple.monotone_sort (fun j ↦ t * q ^ (m j)) hij.le
      have hne : (fun j ↦ t * q ^ (m j)) (Tuple.sort (fun j ↦ t * q ^ (m j)) i) ≠
          (fun j ↦ t * q ^ (m j)) (Tuple.sort (fun j ↦ t * q ^ (m j)) j) :=
        fun h ↦ hij.ne ((Tuple.sort _).injective (hx_inj h))
      exact lt_of_le_of_ne hmono hne
    let n : Fin ν → ℕ := fun i ↦ m (Tuple.sort (fun j ↦ t * q ^ (m j)) i)
    have hn_anti : StrictAnti n := by
      intro i j hij
      exact (grid_strictAnti'' hq0 hq1 ht).lt_iff_gt.mp (hsort_mono hij)
    have hord_eq : (fun i ↦ orderStatisticVector X i (fun j ↦ t * q ^ (m j))) =
        fun i ↦ t * q ^ (n i) := by
      ext i; simp [orderStatisticVector_def, TauCeti.orderStatistic_def, X, n]
    rw [hord_eq]
    exact grid_mem_qorderedClosedSet hq0 hq1 ht hn_anti
  have hord_qcont := hX_qcont.orderStatisticVector_isMultivariateQContinuousOn hq0 hq1 ht hord_ae
  refine ⟨Fin ν → ℝ, inferInstance, P, X, f, hP_prob, hX_qcont, ?_⟩
  refine ⟨hord_qcont.1, ?_, fun _ ↦ qUniformJointOrderClosedQDensity_nonneg hq0.le ht.le ν _⟩
  rw [hord_qcont.2.1]
  refine withDensity_congr_ae ?_
  have hG_null : μ₀ (Set.range fun n : Fin ν → ℕ ↦ fun i ↦ t * q ^ (n i))ᶜ = 0 := by
    convert prod_fermat_compl_range_null' hq0.le hq1 ht.le ν using 2
    ext x
    simp only [Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_ofPred_eq]
    constructor
    · intro h; by_contra hall; push Not at hall; choose n hn using hall; exact h n (funext hn)
    · rintro ⟨i, hi⟩ n hn; exact hi (n i) (congrFun hn i)
  filter_upwards [ae_iff.mpr hG_null] with y hyG
  obtain ⟨n, rfl⟩ := hyG
  by_cases hn_mem : (fun i ↦ t * q ^ (n i)) ∈ qorderedClosedSet q t ν
  · have hn_anti : StrictAnti n := strictly_anti_of_grid_mem' hq0 hq1 ht hn_mem
    rw [orderStatisticJointQDensity_of_mem f hn_mem]
    have hterm : ∀ σ : Equiv.Perm (Fin ν), f (fun i ↦ t * q ^ (n (σ⁻¹ i))) = c := fun σ ↦ by
      have hex : ∃ m : Fin ν → ℕ, (fun i ↦ t * q ^ (n (σ⁻¹ i))) = fun i ↦ t * q ^ (m i) :=
        ⟨fun i ↦ n (σ⁻¹ i), rfl⟩
      have hch : hex.choose = fun i ↦ n (σ⁻¹ i) := by
        ext i; exact grid_injective'' hq0 hq1 ht (congrFun hex.choose_spec i).symm
      have hinj : Function.Injective (fun i ↦ n (σ⁻¹ i)) :=
        hn_anti.injective.comp σ⁻¹.injective
      dsimp only [f]
      rw [dite_eq_left hex, hch, ite_eq_left hinj]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [qUniformJointOrderClosedQDensity_of_mem hn_mem]
    have hfact_ne : (ν.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)
    dsimp only [c]
    rw [← mul_assoc, mul_inv_cancel₀ hfact_ne, one_mul]
  · rw [orderStatisticJointQDensity_of_notMem f hn_mem,
      qUniformJointOrderClosedQDensity_of_notMem hn_mem]

end CanonicalProbabilityWitness

end Papers.arxiv_2311_12634
