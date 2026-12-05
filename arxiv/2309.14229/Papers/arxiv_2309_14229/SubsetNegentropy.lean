module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "On the expressive power of
   mod-$p$ linear forms on the Boolean cube", arXiv:2309.14229 (v1),
   https://arxiv.org/abs/2309.14229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.BooleanCube
public import PaperLib.InformationTheory.Entropy.Negentropy

/-!
# Subset Entropy, Negentropy, and Heterogeneous Function Families

Formalization of subset Shannon entropy, subset negentropy, joint and conditional negentropy of
heterogeneous function families on nonempty subsets of `{0, 1}^ι`, approximate equidistribution
under low subset negentropy, and the conditional Markov fiber inequality from Section 2.2 of
Thomas Karam's preprint `arXiv:2309.14229v1`.

## Main declarations

- `subsetEntropy`, `subsetNegentropy`, `subsetFamilyNegentropy`, `subsetFamilyCondNegentropy`.
- `low_negentropy_approx_equidistribution`,
  `exists_pos_sq_sub_inv_card_le_of_subsetNegentropy_le`.
- `mul_subsetNegentropy_cond_le_condNegentropy`,
  `mul_subsetFamilyNegentropy_cond_le_subsetFamilyCondNegentropy`,
  `exists_fin_one_bool_markov_unconditional_counterexample`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`, Section 2.2):
  - `\label{Low negentropy implies approximate equidistribution}`:
    `low_negentropy_approx_equidistribution`,
    `exists_pos_sq_sub_inv_card_le_of_subsetNegentropy_le`.
  - `\label{Markov inequality}`: `mul_subsetNegentropy_cond_le_condNegentropy`,
    `mul_subsetFamilyNegentropy_cond_le_subsetFamilyCondNegentropy`,
    `exists_fin_one_bool_markov_unconditional_counterexample`.

## Formalization Notes

- In `\label{Markov inequality}`, the printed display omits `| Y` on the left-hand side; we prove
  the conditional inequality (`mul_subsetNegentropy_cond_le_condNegentropy`) and a counterexample
  to the unconditioned reading (`exists_fin_one_bool_markov_unconditional_counterexample`).
-/

@[expose] public section

open scoped BigOperators ENNReal Finset ProbabilityTheory

namespace Papers.arxiv_2309_14229

open BooleanCube
/-! ### 1. Subset Entropy, Negentropy, and Heterogeneous Families -/

section SubsetEntropyAndNegentropy
private lemma pmfNegentropyReal_fintype_congr {X : Type*} (inst₁ inst₂ : Fintype X) (p : PMF X) :
    @InformationTheory.pmfNegentropyReal X inst₁ p =
      @InformationTheory.pmfNegentropyReal X inst₂ p := by cases Subsingleton.elim inst₁ inst₂; rfl
private lemma pmfNegentropyReal_map_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (e : X ≃ Y) :
    InformationTheory.pmfNegentropyReal (p.map e) = InformationTheory.pmfNegentropyReal p := by
  rw [InformationTheory.pmfNegentropyReal_def, InformationTheory.pmfNegentropyReal_def,
    Fintype.card_congr e, InformationTheory.pmfShannonEntropyReal_map_of_injective _ e.injective]
private lemma negentropyRVReal_ms_congr {X Ω : Type*} [MeasurableSpace Ω] [Fintype X]
    (m₁ m₂ : MeasurableSpace X) (h : m₁ = m₂) (U : Ω → X) (P : MeasureTheory.Measure Ω) :
    @InformationTheory.negentropyRVReal X Ω _ _ m₁ U P =
      @InformationTheory.negentropyRVReal X Ω _ _ m₂ U P := by cases h; rfl

/-- Subset Shannon entropy $\mathbb{H}_{\mathcal{A}}(F)$ of `F : (ι → Bool) → D` on `A`. -/
noncomputable def subsetEntropy {ι D : Type*} [Fintype D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (F : (ι → Bool) → D) : ℝ :=
  InformationTheory.pmfShannonEntropyReal ((subsetUniformPMF A hA).map F)
lemma subsetEntropy_def {ι D : Type*} [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (F : (ι → Bool) → D) : subsetEntropy A hA F =
      InformationTheory.pmfShannonEntropyReal ((subsetUniformPMF A hA).map F) := rfl

/-- Subset negentropy $\mathbb{J}_{\mathcal{A}}(F) = \log |D| - \mathbb{H}_{\mathcal{A}}(F)$. -/
noncomputable def subsetNegentropy {ι D : Type*} [Fintype D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (F : (ι → Bool) → D) : ℝ :=
  InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map F)
lemma subsetNegentropy_def {ι D : Type*} [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (F : (ι → Bool) → D) : subsetNegentropy A hA F =
      InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map F) := rfl
lemma subsetNegentropy_eq_log_card_sub {ι D : Type*} [Fintype D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (F : (ι → Bool) → D) :
    subsetNegentropy A hA F = Real.log (Fintype.card D) - subsetEntropy A hA F := by
  rw [subsetNegentropy_def, subsetEntropy_def, InformationTheory.pmfNegentropyReal_def]
lemma subsetEntropy_nonneg {ι D : Type*} [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (F : (ι → Bool) → D) : 0 ≤ subsetEntropy A hA F :=
  InformationTheory.pmfShannonEntropyReal_nonneg _
lemma subsetEntropy_le_log_card {ι D : Type*} [Fintype D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (F : (ι → Bool) → D) :
    subsetEntropy A hA F ≤ Real.log (Fintype.card D) :=
  InformationTheory.pmfShannonEntropyReal_le_log_card _
lemma subsetEntropy_comp_le {ι D D' : Type*} [Fintype D] [Fintype D'] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (F : (ι → Bool) → D) (g : D → D') :
    subsetEntropy A hA (g ∘ F) ≤ subsetEntropy A hA F := by
  rw [subsetEntropy_def, subsetEntropy_def, ← PMF.map_comp]
  exact InformationTheory.pmfShannonEntropyReal_map_le _ g
/-- `ℝ≥0∞`-valued atom probability of `(subsetUniformPMF A hA).map F`. -/
lemma subsetUniformPMF_map_apply_ennreal {ι D : Type*} (A : Finset (ι → Bool))
    (hA : A.Nonempty) (F : (ι → Bool) → D) (d : D) [DecidablePred fun x ↦ F x = d] :
    ((subsetUniformPMF A hA).map F) d = (#(A.filter fun x ↦ F x = d) : ℝ≥0∞) * (#A : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := A) fun x hx ↦ by
      by_cases hdx : d = F x <;> simp [subsetUniformPMF_apply, hx, hdx],
    show (∑ x ∈ A, if d = F x then subsetUniformPMF A hA x else 0) =
      ∑ x ∈ A, if F x = d then (#A : ℝ≥0∞)⁻¹ else 0 from Finset.sum_congr rfl fun x hx ↦ by
        by_cases hdx : d = F x <;> simp [subsetUniformPMF_apply, hx, hdx, eq_comm],
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Pointwise evaluation of `(subsetUniformPMF A hA).map F` as normalized counting probability. -/
lemma subsetUniformPMF_map_apply_toReal {ι D : Type*}
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D) (d : D)
    [DecidablePred fun x ↦ F x = d] :
    (((subsetUniformPMF A hA).map F) d).toReal = (#(A.filter fun x ↦ F x = d) : ℝ) / #A := by
  rw [subsetUniformPMF_map_apply_ennreal, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- If `F` is injective on `A`, then `subsetEntropy A hA F = Real.log (#A : ℝ)`. -/
lemma subsetEntropy_of_injOn {ι D : Type*} [Fintype D]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D)
    (hF : Set.InjOn F (A : Set (ι → Bool))) : subsetEntropy A hA F = Real.log (#A : ℝ) := by
  classical
  let q : PMF D := (subsetUniformPMF A hA).map F
  have hreal : ∀ d : D, (q d).toReal = if d ∈ A.image F then (#A : ℝ)⁻¹ else 0 := fun d ↦ by
    change (((subsetUniformPMF A hA).map F) d).toReal = _; rw [subsetUniformPMF_map_apply_toReal]
    by_cases hd : d ∈ A.image F
    · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hd
      rw [show (A.filter fun x ↦ F x = F a) = {a} by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hxA, hFx⟩ ↦ hF hxA haA hFx, fun h ↦ by rcases h with rfl; exact ⟨haA, rfl⟩⟩]
      simp [hd]
    · rw [show (A.filter fun x ↦ F x = d) = ∅ by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hxA heq ↦ hd (Finset.mem_image.mpr ⟨x, hxA, heq⟩)]
      simp [hd]
  rw [subsetEntropy_def]; change InformationTheory.pmfShannonEntropyReal q = Real.log (#A : ℝ)
  rw [InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_subset (Finset.subset_univ (A.image F)) fun d _ hd ↦ by simp [hreal d, hd]]
  have hcongr : ∑ d ∈ A.image F, Real.negMulLog (q d).toReal =
      ∑ _d ∈ A.image F, Real.negMulLog ((#A : ℝ)⁻¹) :=
    Finset.sum_congr rfl fun d hd ↦ by simp [hreal d, hd]
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [hcongr, Finset.sum_const, Finset.card_image_of_injOn hF, nsmul_eq_mul, Real.negMulLog,
    Real.log_inv]; field_simp [hApos.ne']
lemma subsetNegentropy_nonneg {ι D : Type*} [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (F : (ι → Bool) → D) : 0 ≤ subsetNegentropy A hA F :=
  InformationTheory.pmfNegentropyReal_nonneg _
lemma subsetNegentropy_le_log_card {ι D : Type*} [Fintype D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (F : (ι → Bool) → D) :
    subsetNegentropy A hA F ≤ Real.log (Fintype.card D) :=
  InformationTheory.pmfNegentropyReal_le_log_card _
lemma subsetNegentropy_comp_equiv {ι D D' : Type*} [Fintype D] [Fintype D']
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D) (e : D ≃ D') :
    subsetNegentropy A hA (e ∘ F) = subsetNegentropy A hA F := by
  rw [subsetNegentropy_def, subsetNegentropy_def, ← PMF.map_comp, pmfNegentropyReal_map_equiv]
lemma subsetNegentropy_eq_zero_iff {ι D : Type*} [Fintype D] [Nonempty D]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D) :
    subsetNegentropy A hA F = 0 ↔ (subsetUniformPMF A hA).map F = PMF.uniformFintype D := by
  rw [subsetNegentropy_def, InformationTheory.pmfNegentropyReal_eq_zero_iff]
lemma subsetEntropy_eq_shannonEntropyRVReal {ι D : Type*} [Finite ι] [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (F : (ι → Bool) → D) : subsetEntropy A hA F =
      InformationTheory.shannonEntropyRVReal F (subsetUniformMeasure A hA) := by
  rw [subsetEntropy_def, InformationTheory.shannonEntropyRVReal_def, subsetUniformMeasure_def,
    PMF.toMeasure_map F (subsetUniformPMF A hA) Measurable.of_discrete,
    InformationTheory.shannonEntropyReal_toMeasure]
lemma subsetNegentropy_eq_negentropyRVReal {ι D : Type*} [Finite ι] [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (F : (ι → Bool) → D) : subsetNegentropy A hA F =
      InformationTheory.negentropyRVReal F (subsetUniformMeasure A hA) := by
  rw [subsetNegentropy_eq_log_card_sub, subsetEntropy_eq_shannonEntropyRVReal,
    InformationTheory.negentropyRVReal_def, InformationTheory.negentropyReal_def,
    InformationTheory.shannonEntropyRVReal_def]
private lemma subsetUniformPMF_tsum_indicator {ι : Type*} (B : Finset (ι → Bool)) (hB : B.Nonempty)
    (S : Set (ι → Bool)) [DecidablePred (· ∈ S)] :
    (∑' x : ι → Bool, S.indicator (subsetUniformPMF B hB) x) =
      (#(B.filter (· ∈ S)) : ℝ≥0∞) * (#B : ℝ≥0∞)⁻¹ := by
  classical
  rw [tsum_eq_sum (s := B) fun x hx ↦ by
    by_cases hxS : x ∈ S <;> simp [subsetUniformPMF_apply, hx, hxS]]
  have hcongr : (∑ x ∈ B, S.indicator (subsetUniformPMF B hB) x) =
      ∑ x ∈ B, if x ∈ S then (#B : ℝ≥0∞)⁻¹ else 0 := Finset.sum_congr rfl fun x hx ↦ by
    by_cases hxS : x ∈ S <;> simp [subsetUniformPMF_apply, hx, hxS]
  rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
private lemma subsetUniformPMF_cond_measure_eq {ι : Type*} (mι : MeasurableSpace (ι → Bool))
    (hmS : ∀ s : Set (ι → Bool), @MeasurableSet (ι → Bool) mι s) (A : Finset (ι → Bool))
    (hA : A.Nonempty) (S : Set (ι → Bool)) [DecidablePred (· ∈ S)]
    (hAS : (A.filter (· ∈ S)).Nonempty) :
    @ProbabilityTheory.cond (ι → Bool) mι (@PMF.toMeasure (ι → Bool) mι (subsetUniformPMF A hA))
        S = @PMF.toMeasure (ι → Bool) mι (subsetUniformPMF (A.filter (· ∈ S)) hAS) := by
  classical
  ext T _
  rw [ProbabilityTheory.cond_apply (hmS S), (subsetUniformPMF A hA).toMeasure_apply (hmS S),
    (subsetUniformPMF A hA).toMeasure_apply (hmS (S ∩ T)),
    (subsetUniformPMF (A.filter (· ∈ S)) hAS).toMeasure_apply (hmS T),
    subsetUniformPMF_tsum_indicator A hA S, subsetUniformPMF_tsum_indicator A hA (S ∩ T),
    subsetUniformPMF_tsum_indicator (A.filter (· ∈ S)) hAS T,
    show (A.filter (· ∈ S)).filter (· ∈ T) = A.filter (· ∈ S ∩ T) by ext x; simp [and_assoc],
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hAS.card_pos.ne'))
      (Or.inr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))), inv_inv, mul_assoc,
    mul_comm ((#(A.filter (· ∈ S ∩ T)) : ℝ≥0∞)) ((#A : ℝ≥0∞)⁻¹), ← mul_assoc (#A : ℝ≥0∞),
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hA.card_pos.ne') (ENNReal.natCast_ne_top _),
    one_mul, mul_comm]

/-- Conditioning `subsetUniformMeasure A hA` on `S` yields `subsetUniformMeasure (A ∩ S)`. -/
lemma subsetUniformMeasure_cond_eq_filter {ι : Type*} [Finite ι]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (S : Set (ι → Bool))
    [DecidablePred (· ∈ S)] (hAS : (A.filter (· ∈ S)).Nonempty) :
    (subsetUniformMeasure A hA)[| S] = subsetUniformMeasure (A.filter (· ∈ S)) hAS :=
  subsetUniformPMF_cond_measure_eq inferInstance (fun _ ↦ MeasurableSet.of_discrete) A hA S hAS

/-- **Quantitative quadratic equidistribution under low negentropy** for general random variables
`X : Ω → D` into a finite nonempty measurable singleton space `D`. -/
theorem low_negentropy_approx_equidistribution {D : Type*} [Fintype D] [Nonempty D]
    [MeasurableSpace D] [MeasurableSingletonClass D] :
    ∃ η₀ > 0, ∀ η ∈ Set.Ico 0 η₀, ∀ {Ω : Type*} [MeasurableSpace Ω] (X : Ω → D)
      (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P],
      InformationTheory.negentropyRVReal X P ≤ η →
      (∑ d : D, (P.real (X ⁻¹' {d}) - (Fintype.card D : ℝ)⁻¹) ^ 2 ≤
        (8 / (Fintype.card D : ℝ)) * InformationTheory.negentropyRVReal X P) ∧
      (∀ d : D, |P.real (X ⁻¹' {d}) - (Fintype.card D : ℝ)⁻¹| ≤
        (8 * η / (Fintype.card D : ℝ)) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨η₀, hη₀, hbound⟩ :=
    InformationTheory.exists_pos_sq_sub_inv_card_le_of_negentropyRVReal_le (D := D)
  refine ⟨η₀, hη₀, fun η hη Ω _ X P _ hJ ↦ ?_⟩
  obtain ⟨hL2, hpt⟩ := hbound η hη X P hJ
  exact ⟨hL2, fun d ↦ by simpa only [Real.sqrt_eq_rpow] using hpt d⟩

/-- **Subset specialization of low-negentropy equidistribution** on `A : Finset (ι → Bool)`. -/
theorem exists_pos_sq_sub_inv_card_le_of_subsetNegentropy_le {D : Type*} [Fintype D] [Nonempty D] :
    ∃ η₀ > 0, ∀ η ∈ Set.Ico 0 η₀, ∀ {ι : Type*} (A : Finset (ι → Bool)) (hA : A.Nonempty)
      (F : (ι → Bool) → D), subsetNegentropy A hA F ≤ η →
      (∑ d : D, ((((subsetUniformPMF A hA).map F) d).toReal - (Fintype.card D : ℝ)⁻¹) ^ 2 ≤
        (8 / (Fintype.card D : ℝ)) * subsetNegentropy A hA F) ∧
      (∀ d : D, |(((subsetUniformPMF A hA).map F) d).toReal - (Fintype.card D : ℝ)⁻¹| ≤
        (8 * η / (Fintype.card D : ℝ)) ^ ((1 : ℝ) / 2)) := by
  let _ : MeasurableSpace D := ⊤; have _ : MeasurableSingletonClass D := ⟨fun _ ↦ trivial⟩
  obtain ⟨η₀, hη₀, hbound⟩ := low_negentropy_approx_equidistribution (D := D)
  refine ⟨η₀, hη₀, fun η hη ι A hA F hJ ↦ ?_⟩
  let _ : MeasurableSpace (ι → Bool) := ⊤
  let P : MeasureTheory.Measure (ι → Bool) := @PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)
  have hmF : Measurable F := fun _ _ ↦ trivial
  have hneg : InformationTheory.negentropyRVReal F P = subsetNegentropy A hA F := by
    rw [InformationTheory.negentropyRVReal_def, PMF.toMeasure_map F (subsetUniformPMF A hA) hmF,
      InformationTheory.negentropyReal_toMeasure, subsetNegentropy_def]
  have hprob : ∀ d : D, P.real (F ⁻¹' {d}) = (((subsetUniformPMF A hA).map F) d).toReal := fun d ↦
    by rw [MeasureTheory.Measure.real, ← MeasureTheory.Measure.map_apply hmF
      (measurableSet_singleton d), PMF.toMeasure_map F (subsetUniformPMF A hA) hmF,
      PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d)]
  obtain ⟨hL2, hpt⟩ := hbound η hη F P (hneg.symm ▸ hJ)
  simpa only [hneg, hprob] using And.intro hL2 hpt

/-- Joint negentropy $\mathbb{J}_{\mathcal{A}}(T)$ of a finite subfamily `T : Finset κ`. -/
noncomputable def subsetFamilyNegentropy {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (T : Finset κ) : ℝ := by
  classical
  exact InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map fun x (a : T) ↦ f a.1 x)
lemma subsetFamilyNegentropy_def {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a) (T : Finset κ) :
    subsetFamilyNegentropy A hA f T = by
      classical
      exact InformationTheory.pmfNegentropyReal
        ((subsetUniformPMF A hA).map fun x (a : T) ↦ f a.1 x) := rfl
lemma subsetFamilyNegentropy_eq_subsetNegentropy {ι κ : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (T : Finset κ) :
    subsetFamilyNegentropy A hA f T = subsetNegentropy A hA (fun x (a : T) ↦ f a.1 x) := by
  rw [subsetFamilyNegentropy_def, subsetNegentropy_def]; exact pmfNegentropyReal_fintype_congr _ _ _
private lemma subsetFamilyNegentropy_eq_subsetNegentropyRVReal_top {ι κ : Type*} {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (T : Finset κ) :
    subsetFamilyNegentropy A hA f T =
      @InformationTheory.subsetNegentropyRVReal (ι → Bool) κ ⊤ D _ (fun _ ↦ ⊤) f
        (@PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)) T := by
  classical
  let _ : ∀ a, Nonempty (D a) := fun a ↦ ⟨f a (fun _ ↦ false)⟩
  let mι : MeasurableSpace (ι → Bool) := ⊤; let mD : ∀ a, MeasurableSpace (D a) := fun _ ↦ ⊤
  have _ : ∀ a, @MeasurableSingletonClass (D a) (mD a) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hm : @Measurable (ι → Bool) (∀ a : T, D a.1) mι MeasurableSpace.pi
      (fun x (a : T) ↦ f a.1 x) := measurable_pi_iff.mpr fun _ _ _ ↦ trivial
  rw [@InformationTheory.subsetNegentropyRVReal_eq_negentropyRVReal (ι → Bool) κ mι _ D _ _
      mD f (@PMF.toMeasure (ι → Bool) mι (subsetUniformPMF A hA)) T,
    InformationTheory.negentropyRVReal_def, PMF.toMeasure_map _ _ hm,
    InformationTheory.negentropyReal_toMeasure, subsetFamilyNegentropy_def]
lemma subsetFamilyNegentropy_eq_subsetNegentropyRVReal {ι κ : Type*} [Finite ι] {D : κ → Type*}
    [∀ a, Fintype (D a)] [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a) (T : Finset κ) :
    subsetFamilyNegentropy A hA f T =
      InformationTheory.subsetNegentropyRVReal f (subsetUniformMeasure A hA) T := by
  classical
  let _ : ∀ a, Nonempty (D a) := fun a ↦ ⟨f a (fun _ ↦ false)⟩
  rw [InformationTheory.subsetNegentropyRVReal_eq_negentropyRVReal,
    InformationTheory.negentropyRVReal_def, subsetUniformMeasure_def,
    PMF.toMeasure_map _ _ Measurable.of_discrete, InformationTheory.negentropyReal_toMeasure,
    subsetFamilyNegentropy_def]
@[simp, grind =] lemma subsetFamilyNegentropy_singleton {ι κ : Type*} {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (a : κ) :
    subsetFamilyNegentropy A hA f {a} = subsetNegentropy A hA (f a) := by
  classical
  let e : (∀ b : ({a} : Finset κ), D b.1) ≃ D a :=
    { toFun := fun g ↦ g ⟨a, Finset.mem_singleton_self a⟩
      invFun := fun d b ↦ (Finset.mem_singleton.mp b.2).symm ▸ d
      left_inv := fun g ↦ by ext ⟨b, hb⟩; obtain rfl := Finset.mem_singleton.mp hb; rfl
      right_inv := fun _ ↦ rfl }
  have hmap : ((subsetUniformPMF A hA).map fun x (b : ({a} : Finset κ)) ↦ f b.1 x).map e =
      (subsetUniformPMF A hA).map (f a) := by rw [PMF.map_comp]; rfl
  rw [subsetFamilyNegentropy_eq_subsetNegentropy, subsetNegentropy_def, subsetNegentropy_def,
    ← hmap, pmfNegentropyReal_map_equiv]
@[simp, grind =] lemma subsetFamilyNegentropy_empty {ι κ : Type*} {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) : subsetFamilyNegentropy A hA f ∅ = 0 := by
  rw [subsetFamilyNegentropy_eq_subsetNegentropyRVReal_top]
  exact @InformationTheory.subsetNegentropyRVReal_empty (ι → Bool) κ ⊤ D _ (fun _ ↦ ⊤) f
    (@PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)) _
private lemma top_aemeasurable {ι κ : Type*} {D : κ → Type*} (A : Finset (ι → Bool))
    (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a) (a : κ) :
    @AEMeasurable (ι → Bool) (D a) ⊤ ⊤ (f a)
      (@PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)) :=
  @Measurable.aemeasurable (ι → Bool) (D a) ⊤ ⊤ (f a) _ (fun _ _ ↦ trivial)
lemma subsetFamilyNegentropy_nonneg {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a) (T : Finset κ) :
    0 ≤ subsetFamilyNegentropy A hA f T := by
  rw [subsetFamilyNegentropy_eq_subsetNegentropyRVReal_top]
  let _ : ∀ a, Nonempty (D a) := fun a ↦ ⟨f a (fun _ ↦ false)⟩
  let mD : ∀ a, MeasurableSpace (D a) := fun _ ↦ ⊤
  have _ : ∀ a, @MeasurableSingletonClass (D a) (mD a) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  exact @InformationTheory.subsetNegentropyRVReal_nonneg (ι → Bool) κ ⊤ D _ _ mD _ f
    (@PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)) _ T
lemma subsetFamilyNegentropy_mono {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    {S T : Finset κ} (hST : S ⊆ T) :
    subsetFamilyNegentropy A hA f S ≤ subsetFamilyNegentropy A hA f T := by
  simp_rw [subsetFamilyNegentropy_eq_subsetNegentropyRVReal_top]
  let _ : ∀ a, Nonempty (D a) := fun a ↦ ⟨f a (fun _ ↦ false)⟩
  let mD : ∀ a, MeasurableSpace (D a) := fun _ ↦ ⊤
  have _ : ∀ a, @MeasurableSingletonClass (D a) (mD a) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  exact @InformationTheory.subsetNegentropyRVReal_mono (ι → Bool) κ ⊤ D _ _ mD _ f
    (@PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)) _ (top_aemeasurable A hA f) S T hST
lemma subsetFamilyNegentropy_supermodular {ι κ : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (S T : Finset κ) :
    subsetFamilyNegentropy A hA f S + subsetFamilyNegentropy A hA f T ≤
      subsetFamilyNegentropy A hA f (S ∪ T) + subsetFamilyNegentropy A hA f (S ∩ T) := by
  simp_rw [subsetFamilyNegentropy_eq_subsetNegentropyRVReal_top]
  let _ : ∀ a, Nonempty (D a) := fun a ↦ ⟨f a (fun _ ↦ false)⟩
  let mD : ∀ a, MeasurableSpace (D a) := fun _ ↦ ⊤
  have _ : ∀ a, @MeasurableSingletonClass (D a) (mD a) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  exact @InformationTheory.subsetNegentropyRVReal_supermodular (ι → Bool) κ ⊤ _ D _ _ mD _ f
    (@PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)) _ (top_aemeasurable A hA f) S T
lemma sum_subsetFamilyNegentropy_le_biUnion {ι κ α : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (J : Finset α) (B : α → Finset κ)
    (hdisj : (J : Set α).PairwiseDisjoint B) :
    ∑ j ∈ J, subsetFamilyNegentropy A hA f (B j) ≤
      subsetFamilyNegentropy A hA f (J.biUnion B) := by
  simp_rw [subsetFamilyNegentropy_eq_subsetNegentropyRVReal_top]
  let _ : ∀ a, Nonempty (D a) := fun a ↦ ⟨f a (fun _ ↦ false)⟩
  let mD : ∀ a, MeasurableSpace (D a) := fun _ ↦ ⊤
  have _ : ∀ a, @MeasurableSingletonClass (D a) (mD a) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  exact @InformationTheory.sum_subsetNegentropyRVReal_le_biUnion (ι → Bool) κ α ⊤ _ D _ _ mD _ f
    (@PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)) _ (top_aemeasurable A hA f) J B hdisj

/-- Conditional subset-family negentropy $\mathbb{J}_{\mathcal{A}}(T \mid U) =
\mathbb{J}_{\mathcal{A}}(T, U) - \mathbb{J}_{\mathcal{A}}(U)$. -/
noncomputable def subsetFamilyCondNegentropy {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (T U : Finset κ) : ℝ := by
  classical
  exact InformationTheory.pmfNegentropyReal
      ((subsetUniformPMF A hA).map fun x ↦ ((fun a : T ↦ f a.1 x), (fun b : U ↦ f b.1 x))) -
    InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map fun x (b : U) ↦ f b.1 x)
lemma subsetFamilyCondNegentropy_def {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (T U : Finset κ) : subsetFamilyCondNegentropy A hA f T U = by
      classical
      exact InformationTheory.pmfNegentropyReal
          ((subsetUniformPMF A hA).map fun x ↦ ((fun a : T ↦ f a.1 x), (fun b : U ↦ f b.1 x))) -
        InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map fun x (b : U) ↦ f b.1 x) :=
  rfl
private lemma pmfCondNegentropy_eq_cond_top {ι X Y : Type*} [Fintype X] [Fintype Y]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (U : (ι → Bool) → X) (V : (ι → Bool) → Y) :
    InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map fun x ↦ (U x, V x)) -
        subsetNegentropy A hA V =
      @InformationTheory.condNegentropyRVReal X Y (ι → Bool) ⊤ _ _ ⊤ ⊤ U V
        (@PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)) := by
  let _ : Nonempty X := ⟨U (fun _ ↦ false)⟩; let _ : Nonempty Y := ⟨V (fun _ ↦ false)⟩
  let mι : MeasurableSpace (ι → Bool) := ⊤; let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let P := @PMF.toMeasure (ι → Bool) mι (subsetUniformPMF A hA)
  have hmU : Measurable U := fun _ _ ↦ trivial; have hmV : Measurable V := fun _ _ ↦ trivial
  have hchain := InformationTheory.negentropyRVReal_prod_eq_add
    (P := P) hmU.aemeasurable hmV.aemeasurable
  rw [InformationTheory.negentropyRVReal_def, PMF.toMeasure_map _ _ (hmU.prodMk hmV),
    InformationTheory.negentropyReal_toMeasure, InformationTheory.negentropyRVReal_def,
    PMF.toMeasure_map _ _ hmV, InformationTheory.negentropyReal_toMeasure] at hchain
  rw [subsetNegentropy_def]; linarith
private lemma subsetFamilyCondNegentropy_eq_cond_top {ι κ : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (T U : Finset κ) :
    subsetFamilyCondNegentropy A hA f T U =
      @InformationTheory.condNegentropyRVReal (∀ a : T, D a.1) (∀ b : U, D b.1) (ι → Bool)
        ⊤ _ _ ⊤ ⊤ (fun x a ↦ f a.1 x) (fun x b ↦ f b.1 x)
        (@PMF.toMeasure (ι → Bool) ⊤ (subsetUniformPMF A hA)) := by
  rw [← pmfCondNegentropy_eq_cond_top, subsetFamilyCondNegentropy_def, subsetNegentropy_def,
    pmfNegentropyReal_fintype_congr _
      (inferInstance : Fintype ((∀ a : T, D a.1) × (∀ b : U, D b.1))),
    pmfNegentropyReal_fintype_congr _ (inferInstance : Fintype (∀ b : U, D b.1))]

/-- Bridge between `subsetFamilyCondNegentropy` and `InformationTheory.condNegentropyRVReal`. -/
lemma subsetFamilyCondNegentropy_eq_condNegentropyRVReal {ι κ : Type*} [Finite ι] [DecidableEq κ]
    {D : κ → Type*} [∀ a, Fintype (D a)] [∀ a, MeasurableSpace (D a)]
    [∀ a, MeasurableSingletonClass (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (T U : Finset κ) :
    subsetFamilyCondNegentropy A hA f T U = InformationTheory.condNegentropyRVReal
      (fun x (a : T) ↦ f a.1 x) (fun x (b : U) ↦ f b.1 x) (subsetUniformMeasure A hA) := by
  let _ : ∀ a, Nonempty (D a) := fun a ↦ ⟨f a (fun _ ↦ false)⟩
  let X : (ι → Bool) → (∀ a : T, D a.1) := fun x a ↦ f a.1 x
  let Y : (ι → Bool) → (∀ b : U, D b.1) := fun x b ↦ f b.1 x
  have hchain := InformationTheory.negentropyRVReal_prod_eq_add (P := subsetUniformMeasure A hA)
    (Measurable.of_discrete (f := X)).aemeasurable
    (Measurable.of_discrete (f := Y)).aemeasurable
  have hXY := subsetNegentropy_eq_negentropyRVReal A hA (fun x ↦ (X x, Y x))
  have hY := subsetNegentropy_eq_negentropyRVReal A hA Y
  rw [subsetNegentropy_def] at hXY hY
  rw [subsetFamilyCondNegentropy_def, pmfNegentropyReal_fintype_congr _
      (inferInstance : Fintype ((∀ a : T, D a.1) × (∀ b : U, D b.1))),
    pmfNegentropyReal_fintype_congr _ (inferInstance : Fintype (∀ b : U, D b.1))]
  change InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map fun x ↦ (X x, Y x)) -
      InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map Y) = _; linarith
lemma subsetFamilyCondNegentropy_nonneg {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a) (T U : Finset κ) :
    0 ≤ subsetFamilyCondNegentropy A hA f T U := by
  classical
  rw [subsetFamilyCondNegentropy_eq_cond_top]
  let _ : MeasurableSpace (ι → Bool) := ⊤; let _ : MeasurableSpace (∀ a : T, D a.1) := ⊤
  let _ : MeasurableSpace (∀ b : U, D b.1) := ⊤
  have _ : MeasurableSingletonClass (∀ a : T, D a.1) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (∀ b : U, D b.1) := ⟨fun _ ↦ trivial⟩
  exact InformationTheory.condNegentropyRVReal_nonneg _ _ _
@[simp] lemma subsetFamilyCondNegentropy_empty_left {ι κ : Type*} {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (U : Finset κ) : subsetFamilyCondNegentropy A hA f ∅ U = 0 := by
  classical
  let e : (∀ a : (∅ : Finset κ), D a.1) × (∀ b : U, D b.1) ≃ (∀ b : U, D b.1) :=
    Equiv.uniqueProd _ _
  rw [subsetFamilyCondNegentropy_def, pmfNegentropyReal_fintype_congr _
      (inferInstance : Fintype ((∀ a : (∅ : Finset κ), D a.1) × (∀ b : U, D b.1))),
    pmfNegentropyReal_fintype_congr _ (inferInstance : Fintype (∀ b : U, D b.1)),
    ← show ((subsetUniformPMF A hA).map fun x ↦
        ((fun a : (∅ : Finset κ) ↦ f a.1 x), (fun b : U ↦ f b.1 x))).map e =
        (subsetUniformPMF A hA).map fun x (b : U) ↦ f b.1 x by rw [PMF.map_comp]; rfl,
    pmfNegentropyReal_map_equiv, sub_self]
@[simp] lemma subsetFamilyCondNegentropy_empty_right {ι κ : Type*} {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (T : Finset κ) :
    subsetFamilyCondNegentropy A hA f T ∅ = subsetFamilyNegentropy A hA f T := by
  classical
  let e : (∀ a : T, D a.1) × (∀ b : (∅ : Finset κ), D b.1) ≃ (∀ a : T, D a.1) :=
    Equiv.prodUnique _ _
  have h2 := subsetFamilyNegentropy_empty A hA f
  rw [subsetFamilyNegentropy_eq_subsetNegentropy, subsetNegentropy_def] at h2
  rw [subsetFamilyCondNegentropy_def, pmfNegentropyReal_fintype_congr _
      (inferInstance : Fintype ((∀ a : T, D a.1) × (∀ b : (∅ : Finset κ), D b.1))),
    pmfNegentropyReal_fintype_congr _ (inferInstance : Fintype (∀ b : (∅ : Finset κ), D b.1)),
    h2, sub_zero, subsetFamilyNegentropy_eq_subsetNegentropy, subsetNegentropy_def,
    ← show ((subsetUniformPMF A hA).map fun x ↦
        ((fun a : T ↦ f a.1 x), (fun b : (∅ : Finset κ) ↦ f b.1 x))).map e =
        (subsetUniformPMF A hA).map fun x (a : T) ↦ f a.1 x by rw [PMF.map_comp]; rfl,
    pmfNegentropyReal_map_equiv]

/-- For disjoint `T, U : Finset κ`, `J_A(T | U) = J_A(T ∪ U) - J_A(U)`. -/
lemma subsetFamilyCondNegentropy_eq_sub {ι κ : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) {T U : Finset κ} (hTU : Disjoint T U) :
    subsetFamilyCondNegentropy A hA f T U =
      subsetFamilyNegentropy A hA f (T ∪ U) - subsetFamilyNegentropy A hA f U := by
  let e : (∀ a : T, D a.1) × (∀ b : U, D b.1) ≃ (∀ c : ↥(T ∪ U), D c.1) :=
    { toFun := fun p c ↦ if hc : c.1 ∈ T then p.1 ⟨c.1, hc⟩
        else p.2 ⟨c.1, (Finset.mem_union.mp c.2).resolve_left hc⟩
      invFun := fun g ↦ (fun a ↦ g ⟨a.1, Finset.mem_union_left U a.2⟩,
        fun b ↦ g ⟨b.1, Finset.mem_union_right T b.2⟩)
      left_inv := fun ⟨p₁, p₂⟩ ↦ by ext1 <;> [ext ⟨a, ha⟩; ext ⟨b, hb⟩] <;>
        simp [*, Finset.disjoint_right.mp hTU]
      right_inv := fun g ↦ by ext ⟨c, hc⟩; by_cases hcT : c ∈ T <;> simp [hcT] }
  have hjoint : InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map fun x ↦
      ((fun a : T ↦ f a.1 x), (fun b : U ↦ f b.1 x))) = subsetFamilyNegentropy A hA f (T ∪ U) := by
    rw [subsetFamilyNegentropy_eq_subsetNegentropy, subsetNegentropy_def,
      ← show ((subsetUniformPMF A hA).map fun x ↦
          ((fun a : T ↦ f a.1 x), (fun b : U ↦ f b.1 x))).map e =
          (subsetUniformPMF A hA).map fun x (c : ↥(T ∪ U)) ↦ f c.1 x by
        rw [PMF.map_comp]; congr 1; ext x ⟨c, hc⟩; by_cases hcT : c ∈ T <;> simp [e, hcT],
      pmfNegentropyReal_map_equiv]
  rw [subsetFamilyCondNegentropy_def, pmfNegentropyReal_fintype_congr _
      (inferInstance : Fintype ((∀ a : T, D a.1) × (∀ b : U, D b.1))),
    pmfNegentropyReal_fintype_congr _ (inferInstance : Fintype (∀ b : U, D b.1)),
    hjoint, ← subsetNegentropy_def, ← subsetFamilyNegentropy_eq_subsetNegentropy]

/-- Conditioning cannot decrease negentropy: `J_A(T) ≤ J_A(T | U)`. -/
lemma subsetFamilyNegentropy_le_cond {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a) (T U : Finset κ) :
    subsetFamilyNegentropy A hA f T ≤ subsetFamilyCondNegentropy A hA f T U := by
  classical
  let mι : MeasurableSpace (ι → Bool) := ⊤; let _ : MeasurableSpace (∀ a : T, D a.1) := ⊤
  let _ : MeasurableSpace (∀ b : U, D b.1) := ⊤
  have _ : MeasurableSingletonClass (∀ a : T, D a.1) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (∀ b : U, D b.1) := ⟨fun _ ↦ trivial⟩
  let P := @PMF.toMeasure (ι → Bool) mι (subsetUniformPMF A hA)
  let X : (ι → Bool) → (∀ a : T, D a.1) := fun x a ↦ f a.1 x
  have hmX : Measurable X := fun _ _ ↦ trivial
  have hmY : Measurable (fun x (b : U) ↦ f b.1 x) := fun _ _ ↦ trivial
  have hle := InformationTheory.negentropyRVReal_le_condNegentropyRVReal
    (P := P) hmX.aemeasurable hmY.aemeasurable
  have hJ : InformationTheory.negentropyRVReal X P = subsetFamilyNegentropy A hA f T := by
    rw [InformationTheory.negentropyRVReal_def, PMF.toMeasure_map _ _ hmX,
      InformationTheory.negentropyReal_toMeasure, subsetFamilyNegentropy_eq_subsetNegentropy,
      subsetNegentropy_def]
  rw [subsetFamilyCondNegentropy_eq_cond_top, ← hJ]; exact hle

/-- Additional conditioning cannot decrease conditional negentropy:
`U ⊆ V → J_A(T | U) ≤ J_A(T | V)`. -/
lemma subsetFamilyCondNegentropy_mono_right {ι κ : Type*} {D : κ → Type*} [∀ a, Fintype (D a)]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (T : Finset κ) {U V : Finset κ} (hUV : U ⊆ V) :
    subsetFamilyCondNegentropy A hA f T U ≤ subsetFamilyCondNegentropy A hA f T V := by
  classical
  rw [subsetFamilyCondNegentropy_eq_cond_top, subsetFamilyCondNegentropy_eq_cond_top]
  let mι : MeasurableSpace (ι → Bool) := ⊤; let _ : MeasurableSpace (∀ a : T, D a.1) := ⊤
  let _ : MeasurableSpace (∀ b : U, D b.1) := ⊤; let _ : MeasurableSpace (∀ b : V, D b.1) := ⊤
  have _ : MeasurableSingletonClass (∀ a : T, D a.1) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (∀ b : U, D b.1) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (∀ b : V, D b.1) := ⟨fun _ ↦ trivial⟩
  exact @InformationTheory.condNegentropyRVReal_comp_right_le (ι → Bool)
    (∀ a : T, D a.1) (∀ b : V, D b.1) (∀ b : U, D b.1) mι _ _ _ _ _ _ _ _ _
    (fun x a ↦ f a.1 x) (fun x b ↦ f b.1 x) (@PMF.toMeasure (ι → Bool) mι (subsetUniformPMF A hA)) _
    (Measurable.aemeasurable (fun _ _ ↦ trivial)) (Measurable.aemeasurable (fun _ _ ↦ trivial))
    (fun y b ↦ y ⟨b.1, hUV b.2⟩) (fun _ _ ↦ trivial)

/-- Conditional data-processing inequality for `subsetFamilyCondNegentropy`. -/
lemma subsetFamilyCondNegentropy_comp_right_le {ι κ Z : Type*} [Finite ι] [DecidableEq κ]
    {D : κ → Type*} [∀ a, Fintype (D a)] [∀ a, MeasurableSpace (D a)]
    [∀ a, MeasurableSingletonClass (D a)] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (T U : Finset κ) (g : (∀ b : U, D b.1) → Z) :
    InformationTheory.condNegentropyRVReal (fun x (a : T) ↦ f a.1 x)
        (g ∘ fun x (b : U) ↦ f b.1 x) (subsetUniformMeasure A hA) ≤
      subsetFamilyCondNegentropy A hA f T U := by
  rw [subsetFamilyCondNegentropy_eq_condNegentropyRVReal]
  exact InformationTheory.condNegentropyRVReal_comp_right_le
    (Measurable.of_discrete (f := fun x (a : T) ↦ f a.1 x)).aemeasurable
    (Measurable.of_discrete (f := fun x (b : U) ↦ f b.1 x)).aemeasurable
    (Measurable.of_discrete (f := g))

/-- Conditional data-processing inequality in `PMF`-negentropy form. -/
lemma pmfCondNegentropy_comp_right_le_subsetFamilyCondNegentropy {ι κ Z : Type*} [DecidableEq κ]
    {D : κ → Type*} [∀ a, Fintype (D a)] [Fintype Z] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (T U : Finset κ) (g : (∀ b : U, D b.1) → Z) :
    InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map fun x ↦
        ((fun a : T ↦ f a.1 x), g (fun b : U ↦ f b.1 x))) -
      subsetNegentropy A hA (g ∘ fun x (b : U) ↦ f b.1 x) ≤
      subsetFamilyCondNegentropy A hA f T U := by
  have hlhs := pmfCondNegentropy_eq_cond_top A hA (fun x (a : T) ↦ f a.1 x)
    (fun x ↦ g (fun b : U ↦ f b.1 x))
  change _ - subsetNegentropy A hA (fun x ↦ g (fun b : U ↦ f b.1 x)) ≤ _
  rw [hlhs, subsetFamilyCondNegentropy_eq_cond_top]
  let mι : MeasurableSpace (ι → Bool) := ⊤; let _ : MeasurableSpace Z := ⊤
  let _ : MeasurableSpace (∀ a : T, D a.1) := ⊤; let _ : MeasurableSpace (∀ b : U, D b.1) := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (∀ a : T, D a.1) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (∀ b : U, D b.1) := ⟨fun _ ↦ trivial⟩
  exact @InformationTheory.condNegentropyRVReal_comp_right_le (ι → Bool)
    (∀ a : T, D a.1) (∀ b : U, D b.1) Z mι _ _ _ _ _ _ _ _ _
    (fun x a ↦ f a.1 x) (fun x b ↦ f b.1 x) (@PMF.toMeasure (ι → Bool) mι (subsetUniformPMF A hA)) _
    (Measurable.aemeasurable (fun _ _ ↦ trivial)) (Measurable.aemeasurable (fun _ _ ↦ trivial))
    g (fun _ _ ↦ trivial)

/-- Fiber sum decomposition of conditional negentropy over subset-filter fibers. -/
lemma subsetCondNegentropy_eq_sum_cond {ι X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (U : (ι → Bool) → X) (V : (ι → Bool) → Y) :
    InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map fun x ↦ (U x, V x)) -
        subsetNegentropy A hA V =
      ∑ y : Y, if hy : (A.filter fun x ↦ V x = y).Nonempty then
        (#(A.filter fun x ↦ V x = y) : ℝ) / #A *
          subsetNegentropy (A.filter fun x ↦ V x = y) hy U else 0 := by
  classical
  let mι : MeasurableSpace (ι → Bool) := ⊤; let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤; have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let P := @PMF.toMeasure (ι → Bool) mι (subsetUniformPMF A hA)
  have hmU : Measurable U := fun _ _ ↦ trivial; have hmV : Measurable V := fun _ _ ↦ trivial
  rw [pmfCondNegentropy_eq_cond_top,
    InformationTheory.condNegentropyRVReal_eq_sum_cond hmU.aemeasurable hmV.aemeasurable]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hprob : P.real (V ⁻¹' {y}) = (#(A.filter fun x ↦ V x = y) : ℝ) / #A := by
    rw [MeasureTheory.Measure.real, ← MeasureTheory.Measure.map_apply hmV
      (measurableSet_singleton y), PMF.toMeasure_map _ _ hmV,
      PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
      ← subsetUniformPMF_map_apply_toReal A hA V y]
  by_cases hy : (A.filter fun x ↦ V x = y).Nonempty
  · rw [dite_eq_left hy, hprob]; congr 1
    have hcond_top : P[| V ⁻¹' {y}] =
        @PMF.toMeasure (ι → Bool) mι (subsetUniformPMF (A.filter fun x ↦ V x = y) hy) :=
      (@subsetUniformPMF_cond_measure_eq ι mι (fun _ ↦ trivial) A hA (V ⁻¹' {y})
        (fun x ↦ inferInstanceAs (Decidable (V x = y)))
        (by convert hy using 1; ext x; simp)).trans
        (congrArg (@PMF.toMeasure (ι → Bool) mι) (by ext x; simp [subsetUniformPMF_apply]))
    rw [hcond_top, InformationTheory.negentropyRVReal_def, PMF.toMeasure_map U _ hmU,
      InformationTheory.negentropyReal_toMeasure, subsetNegentropy_def]
  · rw [dite_eq_right hy, hprob, Finset.not_nonempty_iff_eq_empty.mp hy, Finset.card_empty,
      Nat.cast_zero, zero_div, zero_mul]

/-- Conditional fiber sum decomposition of `subsetFamilyCondNegentropy`. -/
lemma subsetFamilyCondNegentropy_eq_sum_cond {ι κ : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : ∀ a : κ, (ι → Bool) → D a) (T U : Finset κ) :
    subsetFamilyCondNegentropy A hA f T U = ∑ y : (∀ b : U, D b.1),
      if hy : (A.filter fun x ↦ (fun b : U ↦ f b.1 x) = y).Nonempty then
        (#(A.filter fun x ↦ (fun b : U ↦ f b.1 x) = y) : ℝ) / #A *
          subsetFamilyNegentropy (A.filter fun x ↦ (fun b : U ↦ f b.1 x) = y) hy f T else 0 := by
  let u : (ι → Bool) → (∀ a : T, D a.1) := fun x a ↦ f a.1 x
  let v : (ι → Bool) → (∀ b : U, D b.1) := fun x b ↦ f b.1 x
  rw [subsetFamilyCondNegentropy_def, pmfNegentropyReal_fintype_congr _
      (inferInstance : Fintype ((∀ a : T, D a.1) × (∀ b : U, D b.1))),
    pmfNegentropyReal_fintype_congr _ (inferInstance : Fintype (∀ b : U, D b.1)),
    ← subsetNegentropy_def (F := v)]
  refine (subsetCondNegentropy_eq_sum_cond A hA u v).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
  split_ifs with hy <;> [rw [subsetFamilyNegentropy_eq_subsetNegentropy]; rfl]

/-- **Repaired Markov fiber inequality** for general subset negentropy. -/
lemma mul_subsetNegentropy_cond_le_condNegentropy {ι X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (A : Finset (ι → Bool)) (hA : A.Nonempty) (U : (ι → Bool) → X)
    (V : (ι → Bool) → Y) (y : Y) (hy : (A.filter fun x ↦ V x = y).Nonempty) :
    (#(A.filter fun x ↦ V x = y) : ℝ) / #A * subsetNegentropy (A.filter fun x ↦ V x = y) hy U ≤
      InformationTheory.pmfNegentropyReal ((subsetUniformPMF A hA).map fun x ↦ (U x, V x)) -
        subsetNegentropy A hA V := by
  rw [subsetCondNegentropy_eq_sum_cond]
  simpa only [dite_eq_left hy] using Finset.single_le_sum (f := fun y' : Y ↦
    if hy' : (A.filter fun x ↦ V x = y').Nonempty then (#(A.filter fun x ↦ V x = y') : ℝ) / #A *
      subsetNegentropy (A.filter fun x ↦ V x = y') hy' U else 0) (fun y' _ ↦ by
    split_ifs with hy'
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (subsetNegentropy_nonneg _ _ _)
    · exact le_rfl) (Finset.mem_univ y)

/-- **Conditional Markov fiber inequality** for heterogeneous families on a nonempty cube subset:
for every fiber value `y` with nonempty preimage `A ∩ {U = y}`,
`(#(A ∩ {U = y}) / #A) * J_{A ∩ {U = y}}(T) ≤ J_A(T | U)`. -/
lemma mul_subsetFamilyNegentropy_cond_le_subsetFamilyCondNegentropy {ι κ : Type*}
    {D : κ → Type*} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a) (T U : Finset κ) (y : ∀ b : U, D b.1)
    (hy : (A.filter fun x ↦ (fun b : U ↦ f b.1 x) = y).Nonempty) :
    (#(A.filter fun x ↦ (fun b : U ↦ f b.1 x) = y) : ℝ) / #A *
        subsetFamilyNegentropy (A.filter fun x ↦ (fun b : U ↦ f b.1 x) = y) hy f T ≤
      subsetFamilyCondNegentropy A hA f T U := by
  classical
  rw [subsetFamilyCondNegentropy_eq_sum_cond]
  simpa only [dite_eq_left hy] using Finset.single_le_sum (f := fun y' : (∀ b : U, D b.1) ↦
    if hy' : (A.filter fun x ↦ (fun b : U ↦ f b.1 x) = y').Nonempty then
      (#(A.filter fun x ↦ (fun b : U ↦ f b.1 x) = y') : ℝ) / #A *
        subsetFamilyNegentropy (A.filter fun x ↦ (fun b : U ↦ f b.1 x) = y') hy' f T else 0)
    (fun y' _ ↦ by
      split_ifs with hy'
      · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (subsetFamilyNegentropy_nonneg _ _ _ _)
      · exact le_rfl) (Finset.mem_univ y)

/-- Pairwise-disjoint superadditivity of conditional negentropy:
`∑ j ∈ J, J_A(B j | T₀) ≤ J_A(J.biUnion B | T₀)`. -/
lemma sum_subsetFamilyCondNegentropy_le_biUnion {ι κ α : Type*} [DecidableEq κ] {D : κ → Type*}
    [∀ a, Fintype (D a)] (A : Finset (ι → Bool)) (hA : A.Nonempty) (f : ∀ a : κ, (ι → Bool) → D a)
    (J : Finset α) (B : α → Finset κ) (T₀ : Finset κ) (hdisj : (J : Set α).PairwiseDisjoint B) :
    ∑ j ∈ J, subsetFamilyCondNegentropy A hA f (B j) T₀ ≤
      subsetFamilyCondNegentropy A hA f (J.biUnion B) T₀ := by
  let _ : ∀ a, Nonempty (D a) := fun a ↦ ⟨f a (fun _ ↦ false)⟩
  let mι : MeasurableSpace (ι → Bool) := ⊤; let mD : ∀ a, MeasurableSpace (D a) := fun _ ↦ ⊤
  have _ : ∀ a, @MeasurableSingletonClass (D a) (mD a) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (∀ b : T₀, D b.1) := ⊤
  have _ : MeasurableSingletonClass (∀ b : T₀, D b.1) := ⟨fun _ ↦ trivial⟩
  let P := @PMF.toMeasure (ι → Bool) mι (subsetUniformPMF A hA)
  let V : (ι → Bool) → (∀ b : T₀, D b.1) := fun x b ↦ f b.1 x
  have hmV : Measurable V := fun _ _ ↦ trivial
  have hcond_eq : ∀ W : Finset κ, subsetFamilyCondNegentropy A hA f W T₀ =
      ∑ y : (∀ b : T₀, D b.1), if P (V ⁻¹' {y}) = 0 then 0 else
        P.real (V ⁻¹' {y}) * InformationTheory.subsetNegentropyRVReal f (P[| V ⁻¹' {y}]) W :=
    fun W ↦ by
      let mW : MeasurableSpace (∀ a : W, D a.1) := ⊤
      have _ : MeasurableSingletonClass (∀ a : W, D a.1) := ⟨fun _ ↦ trivial⟩
      have hmU : Measurable (fun x (a : W) ↦ f a.1 x) := fun _ _ ↦ trivial
      rw [subsetFamilyCondNegentropy_eq_cond_top,
        InformationTheory.condNegentropyRVReal_eq_sum_cond hmU.aemeasurable hmV.aemeasurable]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : P (V ⁻¹' {y}) = 0
      · have hP0 : (@PMF.toMeasure (ι → Bool) mι (subsetUniformPMF A hA)) (V ⁻¹' {y}) = 0 := hy
        dsimp only [P]; simp [MeasureTheory.Measure.real, hP0]
      · simp only [hy, ↓reduceIte]
        have _ : MeasureTheory.IsProbabilityMeasure (P[| V ⁻¹' {y}]) :=
          ProbabilityTheory.cond_isProbabilityMeasure hy
        have hme : mW = @MeasurableSpace.pi (↥W) (fun a ↦ D a.1) (fun a ↦ mD a.1) :=
          @MeasurableSpace.ext (∀ a : W, D a.1) mW _ fun s ↦ ⟨fun _ ↦ @MeasurableSet.of_discrete
            _ (@MeasurableSpace.pi (↥W) (fun a ↦ D a.1) (fun a ↦ mD a.1)) _ s, fun _ ↦ trivial⟩
        congr 1; rw [negentropyRVReal_ms_congr mW _ hme,
          @InformationTheory.subsetNegentropyRVReal_eq_negentropyRVReal (ι → Bool) κ mι _ D _ _ mD
            f (P[| V ⁻¹' {y}]) W]
  simp_rw [hcond_eq]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : P (V ⁻¹' {y}) = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte, ← Finset.mul_sum]
    have _ : MeasureTheory.IsProbabilityMeasure (P[| V ⁻¹' {y}]) :=
      ProbabilityTheory.cond_isProbabilityMeasure hy
    exact mul_le_mul_of_nonneg_left (@InformationTheory.sum_subsetNegentropyRVReal_le_biUnion
      (ι → Bool) κ α mι _ D _ _ mD _ f (P[| V ⁻¹' {y}]) _
      (fun a ↦ (@Measurable.aemeasurable (ι → Bool) (D a) mι (mD a) (f a) _ (fun _ _ ↦ trivial)))
      J B hdisj) MeasureTheory.measureReal_nonneg

/-- Counterexample on `Fin 1 → Bool` showing that the unconditioned inequality
`J_A(X) ≥ P_A[Y = y] * J_{A ∩ {Y = y}}(X)` fails when `X = Y = fun x ↦ x 0` on `A = Finset.univ`
(`J_A(X) = 0 < (1 / 2) * log 2`). -/
theorem exists_fin_one_bool_markov_unconditional_counterexample :
    let A : Finset (Fin 1 → Bool) := Finset.univ; let hA : A.Nonempty := Finset.univ_nonempty
    let X : (Fin 1 → Bool) → Bool := fun x ↦ x 0; let Y : (Fin 1 → Bool) → Bool := fun x ↦ x 0
    ∃ hy : (A.filter fun x ↦ Y x = false).Nonempty, subsetNegentropy A hA X <
      (#(A.filter fun x ↦ Y x = false) : ℝ) / #A *
        subsetNegentropy (A.filter fun x ↦ Y x = false) hy X := by
  dsimp only; let A : Finset (Fin 1 → Bool) := Finset.univ
  have hA : A.Nonempty := Finset.univ_nonempty; let X : (Fin 1 → Bool) → Bool := fun x ↦ x 0
  have hy : (A.filter fun x ↦ X x = false).Nonempty := ⟨fun _ ↦ false, by simp [A, X]⟩
  refine ⟨hy, ?_⟩
  rw [subsetNegentropy_def, show (subsetUniformPMF A hA).map X = PMF.uniformFintype Bool by
      ext b; rw [subsetUniformPMF_map_apply_ennreal, PMF.uniformFintype_apply, Fintype.card_bool,
        show #(A.filter fun x ↦ X x = b) = 1 by cases b <;> decide,
        show #A = 2 by decide]; norm_num,
    InformationTheory.pmfNegentropyReal_uniformFintype, subsetNegentropy_def,
    show (subsetUniformPMF (A.filter fun x ↦ X x = false) hy).map X = PMF.pure false by
      ext b; rw [subsetUniformPMF_map_apply_ennreal, PMF.pure_apply]; cases b
      · simp [show #((A.filter fun x ↦ X x = false).filter fun x ↦ X x = false) = 1 by decide,
          show #(A.filter fun x ↦ X x = false) = 1 by decide]
      · simp [show #((A.filter fun x ↦ X x = false).filter fun x ↦ X x = true) = 0 by decide],
    InformationTheory.pmfNegentropyReal_pure, Fintype.card_bool,
    show #(A.filter fun x ↦ X x = false) = 1 by decide, show #A = 2 by decide]
  norm_num; exact Real.log_pos (by norm_num)

end SubsetEntropyAndNegentropy

end Papers.arxiv_2309_14229
