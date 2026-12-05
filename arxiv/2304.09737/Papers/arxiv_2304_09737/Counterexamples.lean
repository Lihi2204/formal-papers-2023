module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan Root and Mark Kon, "The Topology of Negatively Associated Distributions",
arXiv:2304.09737 (Probab. Math. Statist. Vol. 44, 2024, pp. 157-178),
https://arxiv.org/abs/2304.09737. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_09737.Basic
public import Papers.arxiv_2304_09737.Interior
public import Papers.arxiv_2304_09737.BooleanCube
public import PaperLib.MeasureTheory.Measure.TotalVariationTopology

/-!
# Counterexamples Documenting Standing Hypotheses in `arXiv:2304.09737v1`

Standalone, compiling counterexamples on canonical `ProbabilityMeasure` and Boolean-cube carriers
illustrating the sharpness of hypotheses and statement clarifications for Root and Kon, *The
Topology of Negatively Associated Distributions* (`arXiv:2304.09737v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2304_09737.hammingOneUniform3`,
  `Papers.arxiv_2304_09737.hammingOneUniform3_support`,
  `Papers.arxiv_2304_09737.counterexample_hammingOne_not_strictlyNA_cov`:
  every distribution on `{0, 1}^3` supported on Hamming-weight-one vectors (such as the uniform
  distribution `hammingOneUniform3`) assigns zero covariance to the unit-variation monotone pair
  `f(x_0, x_1) = x_0 x_1` and `g(x_2) = x_2` on the disjoint blocks `{0, 1}` and `{2}`.
* `Papers.arxiv_2304_09737.counterexample_dim_one_nonempty_interiors`:
  in dimension `n = 1`, both the weak interior and the total variation interior of
  `negAssociatedSetReal 1` equal `Set.univ` and are therefore nonempty, showing that `2 ≤ n` is
  necessary in Propositions 1, 3, and 4.
* `Papers.arxiv_2304_09737.twoPointDiagonal`,
  `Papers.arxiv_2304_09737.counterexample_compact_twoPointDiagonal_empty_interiors`:
  the nonempty compact two-point diagonal `{(0, 0), (1, 1)} ⊆ ℝ^2` has empty weak and total
  variation interiors for both `negCorrelatedSet` and `negAssociatedSet`, showing that a
  non-degeneracy hypothesis is needed in Propositions 2 and 5 and Corollary 1.
* `Papers.arxiv_2304_09737.counterexample_ncBoolean_diag_eq_self`:
  for `n = 1` and the uniform distribution `strictlyNAMeasureBool 1 ∈ negCorrelatedSetBool 1`,
  `marginalTwoBool (strictlyNAMeasureBool 1) 0 0 = 1 / 2 > 1 / 4`, showing that `i ≠ j` is
  essential in the Boolean negative correlation characterization and Theorem 1.
* `Papers.arxiv_2304_09737.counterexample_dim_one_convex`:
  for `n = 1`, the images under `ProbabilityMeasure.toMeasure` of `negAssociatedSetReal 1`,
  `negAssociatedSetBool 1`, and `negCorrelatedSetBool 1` are all `ℝ≥0∞`-convex, showing that
  `2 ≤ n` is necessary for non-convexity in Theorem 2 and Corollaries 2–4.

## Source correspondence

* Section 2.1, Lemma 1 in `arXiv:2304.09737v1`:
  `hammingOneUniform3`, `hammingOneUniform3_support`,
  `counterexample_hammingOne_not_strictlyNA_cov`.
* Section 2.1, Propositions 1, 3, and 4 in
  `arXiv:2304.09737v1`: `counterexample_dim_one_nonempty_interiors`.
* Section 2.1, Propositions 2 and 5 and Corollary 1 in `arXiv:2304.09737v1`:
  `twoPointDiagonal`, `counterexample_compact_twoPointDiagonal_empty_interiors`.
* Section 2.2 and Theorem 1 in `arXiv:2304.09737v1`:
  `counterexample_ncBoolean_diag_eq_self`.
* Section 2.3, Theorem 2 and Corollaries 2–4 in `arXiv:2304.09737v1`:
  `counterexample_dim_one_convex`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_09737

open ProbabilityTheory

/-! ### 1. Hamming-weight-one distributions on `{0, 1}^3` (Section 2.1, Lemma 1) -/

section HammingOneCounterexample

private lemma sum_hammingOneWeight3 :
    ∑ x : Fin 3 → Bool, (if hammingWeight x = 1 then (1 / 3 : ℝ) else 0) = 1 := by
  have hcard : (Finset.univ.filter fun x : Fin 3 → Bool ↦ hammingWeight x = 1).card = 3 := by
    simp only [hammingWeight_def]
    decide
  simp only [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- Uniform probability distribution on the three Hamming-weight-one vectors of `Fin 3 → Bool`. -/
def hammingOneUniform3 : ProbabilityMeasure (Fin 3 → Bool) :=
  ProbabilityMeasure.homeomorphSimplex.symm
    ⟨fun x ↦ if hammingWeight x = 1 then 1 / 3 else 0,
      fun x ↦ by dsimp; split_ifs <;> norm_num, sum_hammingOneWeight3⟩

@[simp, grind =]
theorem hammingOneUniform3_apply (x : Fin 3 → Bool) :
    (hammingOneUniform3 {x} : ℝ) = if hammingWeight x = 1 then 1 / 3 else 0 := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, ← ProbabilityMeasure.toMassVector_apply,
    hammingOneUniform3, ProbabilityMeasure.homeomorphSimplex_symm_apply]

/-- Explicit singleton probability formula for `hammingOneUniform3`. -/
theorem hammingOneUniform3_real_singleton (x : Fin 3 → Bool) :
    (hammingOneUniform3 : Measure (Fin 3 → Bool)).real {x} =
      if hammingWeight x = 1 then 1 / 3 else 0 := by
  rw [ProbabilityMeasure.measureReal_eq_coe_coeFn, hammingOneUniform3_apply]

/-- `hammingOneUniform3` assigns zero measure outside `{x : Fin 3 → Bool | hammingWeight x = 1}`. -/
theorem hammingOneUniform3_support :
    (hammingOneUniform3 : Measure (Fin 3 → Bool)) {x | hammingWeight x ≠ 1} = 0 := by
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hset : ({x : Fin 3 → Bool | hammingWeight x ≠ 1}) =
      ((Finset.univ.filter fun x : Fin 3 → Bool ↦ hammingWeight x ≠ 1 :
        Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) := by
    ext x; simp
  rw [hset, ← sum_measureReal_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hne : hammingWeight x ≠ 1 := (Finset.mem_filter.mp hx).2
  rw [hammingOneUniform3_real_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma memLp_two_fin3_bool (μ : ProbabilityMeasure (Fin 3 → Bool))
    (f : (Fin 3 → Bool) → ℝ) : MemLp f 2 (μ : Measure (Fin 3 → Bool)) := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ y : Fin 3 → Bool, |f y|) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ x)

private lemma two_le_hammingWeight_of_and {x : Fin 3 → Bool} (h0 : x 0 = true) (h1 : x 1 = true) :
    2 ≤ hammingWeight x := by
  rw [hammingWeight_def]
  have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i ↦ x i = true) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [h0, h1]
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_insert_of_notMem (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.card_singleton] at hcard
  exact hcard

/-- **Counterexample for the Hamming-weight-one construction in Lemma 1**:
for `n = 3` and *any* probability distribution `μ` on `Fin 3 → Bool` supported on
`{x | hammingWeight x = 1}` (such as `hammingOneUniform3`), the monotone functions
`f(x_0, x_1) = x_0 x_1` on `I = {0, 1}` and `g(x_2) = x_2` on `J = {2}` both have unit range
variation on `{0, 1}^I` and `{0, 1}^J`, yet `cov[f(x_I), g(x_J); μ] = 0`. -/
theorem counterexample_hammingOne_not_strictlyNA_cov
    (μ : ProbabilityMeasure (Fin 3 → Bool))
    (hsupp : (μ : Measure (Fin 3 → Bool)) {x | hammingWeight x ≠ 1} = 0) :
    ∃ (I J : Finset (Fin 3)) (f : ((i : I) → Bool) → ℝ) (g : ((j : J) → Bool) → ℝ),
      Disjoint I J ∧ Monotone f ∧ Monotone g ∧
      (sSup (Set.range f) - sInf (Set.range f) = 1) ∧
      (sSup (Set.range g) - sInf (Set.range g) = 1) ∧
      cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1);
        (μ : Measure (Fin 3 → Bool))] = 0 ∧
      ¬ ∃ ε > 0,
        ∫ x, f (fun i ↦ x i.1) * g (fun j ↦ x j.1) ∂(μ : Measure (Fin 3 → Bool)) ≤
          (∫ x, f (fun i ↦ x i.1) ∂(μ : Measure (Fin 3 → Bool))) *
            (∫ x, g (fun j ↦ x j.1) ∂(μ : Measure (Fin 3 → Bool))) - ε := by
  let I : Finset (Fin 3) := {0, 1}
  let J : Finset (Fin 3) := {2}
  let i0 : I := ⟨0, by simp [I]⟩
  let i1 : I := ⟨1, by simp [I]⟩
  let j2 : J := ⟨2, by simp [J]⟩
  let f : ((i : I) → Bool) → ℝ := fun u ↦ if u i0 && u i1 then 1 else 0
  let g : ((j : J) → Bool) → ℝ := fun v ↦ if v j2 then 1 else 0
  have hf_mono : Monotone f := fun u₁ u₂ hu ↦ by
    dsimp only [f]
    have h0 := hu i0
    have h1 := hu i1
    cases h0a : u₁ i0 <;> cases h0b : u₂ i0 <;> cases h1a : u₁ i1 <;> cases h1b : u₂ i1 <;>
      simp only [h0a, h0b, h1a, h1b, Bool.and_self, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, le_refl, zero_le_one] at h0 h1 ⊢
    all_goals exact absurd ‹true ≤ false› (by decide)
  have hg_mono : Monotone g := fun v₁ v₂ hv ↦ by
    dsimp only [g]
    have h2 := hv j2
    cases h2a : v₁ j2 <;> cases h2b : v₂ j2 <;>
      simp only [h2a, h2b, Bool.false_eq_true, ↓reduceIte, le_refl, zero_le_one] at h2 ⊢
    exact absurd ‹true ≤ false› (by decide)
  have hf_var : sSup (Set.range f) - sInf (Set.range f) = 1 := by
    have hmax : IsGreatest (Set.range f) (f (fun _ ↦ true)) :=
      ⟨⟨fun _ ↦ true, rfl⟩, by rintro _ ⟨u, rfl⟩; exact hf_mono fun _ ↦ Bool.le_true _⟩
    have hmin : IsLeast (Set.range f) (f (fun _ ↦ false)) :=
      ⟨⟨fun _ ↦ false, rfl⟩, by rintro _ ⟨u, rfl⟩; exact hf_mono fun _ ↦ Bool.false_le _⟩
    rw [hmax.csSup_eq, hmin.csInf_eq]
    simp [f]
  have hg_var : sSup (Set.range g) - sInf (Set.range g) = 1 := by
    have hmax : IsGreatest (Set.range g) (g (fun _ ↦ true)) :=
      ⟨⟨fun _ ↦ true, rfl⟩, by rintro _ ⟨v, rfl⟩; exact hg_mono fun _ ↦ Bool.le_true _⟩
    have hmin : IsLeast (Set.range g) (g (fun _ ↦ false)) :=
      ⟨⟨fun _ ↦ false, rfl⟩, by rintro _ ⟨v, rfl⟩; exact hg_mono fun _ ↦ Bool.false_le _⟩
    rw [hmax.csSup_eq, hmin.csInf_eq]
    simp [g]
  have hf_ae : (fun x : Fin 3 → Bool ↦ f (fun i ↦ x i.1)) =ᵐ[(μ : Measure (Fin 3 → Bool))]
      fun _ ↦ 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hsupp
    simp only [Set.mem_ofPred_eq, f, i0, i1] at hx ⊢
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1] at hx
    have h2 := two_le_hammingWeight_of_and h0 h1
    omega
  have hcov : cov[fun x ↦ f (fun i ↦ x i.1), fun x ↦ g (fun j ↦ x j.1);
      (μ : Measure (Fin 3 → Bool))] = 0 := by
    rw [covariance_eq_sub (memLp_two_fin3_bool μ _) (memLp_two_fin3_bool μ _)]
    simp only [Pi.mul_apply]
    have h1 : ∫ x, f (fun i ↦ x i.1) ∂(μ : Measure (Fin 3 → Bool)) = 0 := by
      rw [integral_congr_ae hf_ae, integral_zero]
    have h2 : ∫ x, f (fun i ↦ x i.1) * g (fun j ↦ x j.1) ∂(μ : Measure (Fin 3 → Bool)) = 0 := by
      have hfg_ae : (fun x : Fin 3 → Bool ↦ f (fun i ↦ x i.1) * g (fun j ↦ x j.1)) =ᵐ[(μ :
          Measure (Fin 3 → Bool))] fun _ ↦ 0 :=
        hf_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, zero_mul]
      rw [integral_congr_ae hfg_ae, integral_zero]
    rw [h1, h2]; ring
  refine ⟨I, J, f, g, by decide, hf_mono, hg_mono, hf_var, hg_var, hcov, fun ⟨ε, hε, hle⟩ ↦ ?_⟩
  rw [covariance_eq_sub (memLp_two_fin3_bool μ _) (memLp_two_fin3_bool μ _)] at hcov
  simp only [Pi.mul_apply] at hcov
  linarith

end HammingOneCounterexample

/-! ### 2. Dimension `n = 1` non-empty interiors (Section 2.1, Propositions 1, 3, and 4) -/

section DimOneInteriors

/-- **Counterexample showing `2 ≤ n` is essential in Propositions 1, 3, and 4**: for `n = 1`,
both the weak interior and the total variation interior of `negAssociatedSetReal 1` equal `Set.univ`
and are therefore nonempty. -/
theorem counterexample_dim_one_nonempty_interiors :
    interior (negAssociatedSetReal 1) = Set.univ ∧
    @interior _ (ProbabilityMeasure.tvTopology (Fin 1 → ℝ)) (negAssociatedSetReal 1) =
      Set.univ ∧
    (interior (negAssociatedSetReal 1)).Nonempty ∧
    (@interior _ (ProbabilityMeasure.tvTopology (Fin 1 → ℝ))
      (negAssociatedSetReal 1)).Nonempty := by
  have huniv : negAssociatedSetReal 1 = Set.univ := negAssociatedSetReal_eq_univ_of_le_one le_rfl
  have hwk : interior (negAssociatedSetReal 1) = Set.univ := by rw [huniv, interior_univ]
  have htv : @interior _ (ProbabilityMeasure.tvTopology (Fin 1 → ℝ)) (negAssociatedSetReal 1) =
      Set.univ := by
    rw [huniv]
    exact @interior_univ _ (ProbabilityMeasure.tvTopology (Fin 1 → ℝ))
  have hne : (Set.univ : Set (ProbabilityMeasure (Fin 1 → ℝ))).Nonempty :=
    ⟨⟨Measure.dirac 0, inferInstance⟩, Set.mem_univ _⟩
  exact ⟨hwk, htv, hwk ▸ hne, htv ▸ hne⟩

end DimOneInteriors

/-! ### 3. Compact two-point diagonal with empty interiors (Section 2.1, Props. 2, 5, Cor. 1) -/

section CompactTwoPointDiagonal

/-- The two-point diagonal `{(0, 0), (1, 1)} ⊆ Fin 2 → ℝ`. -/
def twoPointDiagonal : Set (Fin 2 → ℝ) := {fun _ ↦ 0, fun _ ↦ 1}

theorem twoPointDiagonal_def :
    twoPointDiagonal = ({fun _ ↦ 0, fun _ ↦ 1} : Set (Fin 2 → ℝ)) := by rfl

@[simp, grind =]
theorem mem_twoPointDiagonal_iff {x : Fin 2 → ℝ} :
    x ∈ twoPointDiagonal ↔ x = (fun _ ↦ 0) ∨ x = (fun _ ↦ 1) := by rfl

private lemma memLp_two_on_twoPointDiagonal (ρ : ProbabilityMeasure ↥twoPointDiagonal) (k : Fin 2) :
    MemLp (fun x : ↥twoPointDiagonal ↦ x.1 k) 2 (ρ : Measure ↥twoPointDiagonal) := by
  refine MemLp.of_bound ((continuous_apply k).comp continuous_subtype_val).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases mem_twoPointDiagonal_iff.mp x.2 with hx | hx <;> simp [hx]

/-- **Counterexample showing a non-degeneracy hypothesis is essential in Propositions 2 and 5 and
Corollary 1**: `twoPointDiagonal = {(0, 0), (1, 1)} ⊆ Fin 2 → ℝ` is nonempty and compact, yet both
`negCorrelatedSet twoPointDiagonal` and `negAssociatedSet twoPointDiagonal` have empty weak and
total variation interiors. -/
theorem counterexample_compact_twoPointDiagonal_empty_interiors :
    IsCompact twoPointDiagonal ∧ twoPointDiagonal.Nonempty ∧
    interior (negCorrelatedSet twoPointDiagonal) = ∅ ∧
    @interior _ (ProbabilityMeasure.tvTopology ↥twoPointDiagonal)
      (negCorrelatedSet twoPointDiagonal) = ∅ ∧
    interior (negAssociatedSet twoPointDiagonal) = ∅ ∧
    @interior _ (ProbabilityMeasure.tvTopology ↥twoPointDiagonal)
      (negAssociatedSet twoPointDiagonal) = ∅ := by
  classical
  let p₀ : Fin 2 → ℝ := fun _ ↦ 0
  let p₁ : Fin 2 → ℝ := fun _ ↦ 1
  have hX_compact : IsCompact twoPointDiagonal := by
    rw [twoPointDiagonal_def]
    exact (Set.toFinite _).isCompact
  have hX_ne : twoPointDiagonal.Nonempty := ⟨p₀, Or.inl rfl⟩
  let q₀ : ↥twoPointDiagonal := ⟨p₀, Or.inl rfl⟩
  let q₁ : ↥twoPointDiagonal := ⟨p₁, Or.inr rfl⟩
  have hq_ne : q₀ ≠ q₁ := fun h ↦ by
    have h0 : p₀ 0 = p₁ 0 := congr_fun (congrArg Subtype.val h) 0
    simp [p₀, p₁] at h0
  have h_tv_nc : @interior _ (ProbabilityMeasure.tvTopology ↥twoPointDiagonal)
      (negCorrelatedSet twoPointDiagonal) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_
    obtain ⟨ε, hε_pos, hball⟩ := ProbabilityMeasure.mem_tvInterior_iff.mp hμ
    have h_univ : ({q₀, q₁} : Set ↥twoPointDiagonal) = Set.univ := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases mem_twoPointDiagonal_iff.mp x.2 with hx | hx
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hx)
    have h_sum1 : (μ : Measure ↥twoPointDiagonal).real {q₀} +
        (μ : Measure ↥twoPointDiagonal).real {q₁} = 1 := by
      rw [← measureReal_union (Set.disjoint_singleton.mpr hq_ne) (measurableSet_singleton q₁),
        Set.singleton_union, h_univ, probReal_univ]
    have h_cov_eq : ∀ ρ : ProbabilityMeasure ↥twoPointDiagonal,
        cov[fun x : ↥twoPointDiagonal ↦ x.1 0, fun x : ↥twoPointDiagonal ↦ x.1 1;
          (ρ : Measure ↥twoPointDiagonal)] =
          (ρ : Measure ↥twoPointDiagonal).real {q₁} *
            (1 - (ρ : Measure ↥twoPointDiagonal).real {q₁}) := by
      intro ρ
      have h_coord : ∀ k : Fin 2,
          (fun x : ↥twoPointDiagonal ↦ x.1 k) =
            ({q₁} : Set ↥twoPointDiagonal).indicator (fun _ ↦ 1) := by
        intro k; ext x; rcases mem_twoPointDiagonal_iff.mp x.2 with hx | hx
        · have hx' : x ≠ q₁ := fun h ↦ hq_ne ((Subtype.ext hx).symm.trans h)
          simp [hx, hx']
        · have hx' : x = q₁ := Subtype.ext hx
          rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hx')]
          have hval : x.1 = p₁ := hx
          simp [hval, p₁]
      have h_prod : (fun x : ↥twoPointDiagonal ↦ x.1 0 * x.1 1) =
          ({q₁} : Set ↥twoPointDiagonal).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; rw [congr_fun (h_coord 0) x, congr_fun (h_coord 1) x]
        by_cases hx : x ∈ ({q₁} : Set ↥twoPointDiagonal) <;> simp [hx]
      rw [covariance_eq_sub (memLp_two_on_twoPointDiagonal ρ 0)
        (memLp_two_on_twoPointDiagonal ρ 1)]
      change ∫ x, (fun y : ↥twoPointDiagonal ↦ y.1 0) x *
          (fun y : ↥twoPointDiagonal ↦ y.1 1) x ∂(ρ : Measure ↥twoPointDiagonal) -
        (∫ x, x.1 0 ∂(ρ : Measure ↥twoPointDiagonal)) *
          (∫ x, x.1 1 ∂(ρ : Measure ↥twoPointDiagonal)) = _
      rw [h_prod, h_coord 0, h_coord 1]
      change ∫ x, ({q₁} : Set ↥twoPointDiagonal).indicator 1 x ∂(ρ : Measure ↥twoPointDiagonal) -
        (∫ x, ({q₁} : Set ↥twoPointDiagonal).indicator 1 x ∂(ρ : Measure ↥twoPointDiagonal)) *
          (∫ x, ({q₁} : Set ↥twoPointDiagonal).indicator 1 x ∂(ρ : Measure ↥twoPointDiagonal)) = _
      rw [integral_indicator_one (measurableSet_singleton q₁)]; ring
    have hμ_nc := hball μ (by simpa using hε_pos)
    rw [mem_negCorrelatedSet_iff, isNegCorrelated_iff] at hμ_nc
    have hμ_cov_le : cov[fun x : ↥twoPointDiagonal ↦ x.1 0, fun x : ↥twoPointDiagonal ↦ x.1 1;
        (μ : Measure ↥twoPointDiagonal)] ≤ 0 := by
      rw [covariance_eq_sub (memLp_two_on_twoPointDiagonal μ 0)
        (memLp_two_on_twoPointDiagonal μ 1)]
      exact sub_nonpos.mpr (hμ_nc.2 (by decide : (0 : Fin 2) ≠ 1)).2
    rw [h_cov_eq μ] at hμ_cov_le
    have hμ_q1_01 : (μ : Measure ↥twoPointDiagonal).real {q₁} = 0 ∨
        (μ : Measure ↥twoPointDiagonal).real {q₁} = 1 := by
      have hnn : 0 ≤ (μ : Measure ↥twoPointDiagonal).real {q₁} := measureReal_nonneg
      have hle1 : (μ : Measure ↥twoPointDiagonal).real {q₁} ≤ 1 := by
        linarith [measureReal_nonneg (μ := (μ : Measure ↥twoPointDiagonal)) (s := {q₀})]
      rcases mul_eq_zero.mp (le_antisymm hμ_cov_le (mul_nonneg hnn (by linarith))) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    let δ : ℝ := min (ε / 4) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    have h2δ_lt : 2 * δ < ε := by linarith [min_le_left (ε / 4) (1 / 2)]
    have hab : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      simpa [sub_sub_cancel] using
        ProbabilityMeasure.ofReal_add_ofReal_one_sub (t := 1 - δ) (by linarith) (by linarith)
    let q : ↥twoPointDiagonal := if (μ : Measure ↥twoPointDiagonal).real {q₁} = 0 then q₁ else q₀
    let diracQ : ProbabilityMeasure ↥twoPointDiagonal := ⟨Measure.dirac q, inferInstance⟩
    let ν : ProbabilityMeasure ↥twoPointDiagonal := ProbabilityMeasure.convexComb hab μ diracQ
    have hdist : tvDist (μ : Measure ↥twoPointDiagonal) (ν : Measure ↥twoPointDiagonal) < ε := by
      rw [tvDist_comm]
      have hle := ProbabilityMeasure.tvDist_convexComb_left_le hab μ diracQ
      rw [ENNReal.toReal_ofReal hδ_pos.le] at hle
      exact hle.trans_lt h2δ_lt
    have hν_real : (ν : Measure ↥twoPointDiagonal).real {q₁} =
        (1 - δ) * (μ : Measure ↥twoPointDiagonal).real {q₁} +
          δ * (diracQ : Measure ↥twoPointDiagonal).real {q₁} := by
      change (ProbabilityMeasure.convexComb hab μ diracQ : Measure ↥twoPointDiagonal).real {q₁} = _
      rw [ProbabilityMeasure.toMeasure_convexComb,
        measureReal_add_apply (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
      simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ), ENNReal.toReal_ofReal hδ_pos.le]
    have hν_val : (ν : Measure ↥twoPointDiagonal).real {q₁} = δ ∨
        (ν : Measure ↥twoPointDiagonal).real {q₁} = 1 - δ := by
      rcases hμ_q1_01 with h0 | h1
      · left; have hq_eq : q = q₁ := by simp [q, h0]
        rw [hν_real, h0, mul_zero, zero_add]
        change δ * (Measure.dirac q).real {q₁} = δ; rw [hq_eq]; simp [measureReal_def]
      · right; have hq_eq : q = q₀ := by simp [q, h1]
        rw [hν_real, h1, mul_one]
        change (1 - δ) + δ * (Measure.dirac q).real {q₁} = 1 - δ
        rw [hq_eq]; simp [measureReal_def, hq_ne.symm]
    have hν_cov_pos : 0 < cov[fun x : ↥twoPointDiagonal ↦ x.1 0,
        fun x : ↥twoPointDiagonal ↦ x.1 1; (ν : Measure ↥twoPointDiagonal)] := by
      rw [h_cov_eq ν]
      rcases hν_val with hδ | h1δ
      · rw [hδ]; exact mul_pos hδ_pos (by linarith)
      · rw [h1δ, show 1 - (1 - δ) = δ by ring]; exact mul_pos (by linarith) hδ_pos
    have hν_nc := hball ν hdist
    rw [mem_negCorrelatedSet_iff, isNegCorrelated_iff] at hν_nc
    rw [covariance_eq_sub (memLp_two_on_twoPointDiagonal ν 0)
      (memLp_two_on_twoPointDiagonal ν 1)] at hν_cov_pos
    change 0 < ∫ x, (fun y : ↥twoPointDiagonal ↦ y.1 0) x *
        (fun y : ↥twoPointDiagonal ↦ y.1 1) x ∂(ν : Measure ↥twoPointDiagonal) -
      (∫ x, x.1 0 ∂(ν : Measure ↥twoPointDiagonal)) *
        (∫ x, x.1 1 ∂(ν : Measure ↥twoPointDiagonal)) at hν_cov_pos
    linarith [(hν_nc.2 (by decide : (0 : Fin 2) ≠ 1)).2]
  have h_wk_nc : interior (negCorrelatedSet twoPointDiagonal) = ∅ :=
    ProbabilityMeasure.weakInterior_eq_empty_of_tvInterior_eq_empty h_tv_nc
  have h_tv_na : @interior _ (ProbabilityMeasure.tvTopology ↥twoPointDiagonal)
      (negAssociatedSet twoPointDiagonal) = ∅ :=
    Set.eq_empty_of_subset (@interior_mono _ (ProbabilityMeasure.tvTopology ↥twoPointDiagonal) _ _
      (negAssociatedSet_subset_negCorrelatedSet_of_isCompact hX_compact)) h_tv_nc
  have h_wk_na : interior (negAssociatedSet twoPointDiagonal) = ∅ :=
    ProbabilityMeasure.weakInterior_eq_empty_of_tvInterior_eq_empty h_tv_na
  exact ⟨hX_compact, hX_ne, h_wk_nc, h_tv_nc, h_wk_na, h_tv_na⟩

end CompactTwoPointDiagonal

/-! ### 4. Diagonal marginal inequality on `{0, 1}^1` (Section 2.2, `\label{NCBoolean}` & Thm. 1) -/

section BooleanDiagonal

private lemma strictlyNAWeight_one_eq_one (x : Fin 1 → Bool) : strictlyNAWeight 1 x = 1 := by
  have hhw : hammingWeight x ≤ 1 := by
    rw [hammingWeight_def]
    calc (Finset.univ.filter fun i : Fin 1 ↦ x i = true).card ≤
          (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  have hzero : hammingWeight x * (hammingWeight x - 1) / 2 = 0 := by
    rcases hk : hammingWeight x with _ | _ | k <;> simp_all
  rw [strictlyNAWeight_def, hzero, pow_zero]

/-- **Counterexample showing `i ≠ j` is essential in `\label{NCBoolean}` and Theorem 1**: for
`n = 1`, the uniform distribution `μ = strictlyNAMeasureBool 1` belongs to `negCorrelatedSetBool 1`,
yet at `i = j = 0`, `marginalTwoBool μ 0 0 = 1 / 2 > 1 / 4 = marginalOneBool μ 0 ^ 2`. -/
theorem counterexample_ncBoolean_diag_eq_self :
    strictlyNAMeasureBool 1 ∈ negCorrelatedSetBool 1 ∧
    marginalTwoBool (strictlyNAMeasureBool 1) 0 0 = 1 / 2 ∧
    marginalOneBool (strictlyNAMeasureBool 1) 0 *
      marginalOneBool (strictlyNAMeasureBool 1) 0 = 1 / 4 ∧
    marginalOneBool (strictlyNAMeasureBool 1) 0 *
      marginalOneBool (strictlyNAMeasureBool 1) 0 <
      marginalTwoBool (strictlyNAMeasureBool 1) 0 0 := by
  have hmem : strictlyNAMeasureBool 1 ∈ negCorrelatedSetBool 1 :=
    negAssociatedSetBool_subset_negCorrelatedSetBool 1
      (mem_negAssociatedSetBool_iff.mpr
        (mem_strictlyNegAssociatedSetBool_iff.mp
          (strictlyNAMeasureBool_mem_strictlyNegAssociatedSetBool 1)).isNegAssociated)
  have hsing : ∀ x : Fin 1 → Bool,
      (strictlyNAMeasureBool 1 : Measure (Fin 1 → Bool)).real {x} = 1 / 2 := fun x ↦ by
    rw [strictlyNAMeasureBool_real_singleton, strictlyNAWeight_one_eq_one]
    simp only [strictlyNAWeight_one_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, nsmul_eq_mul, mul_one]
    norm_num
  have h1 : marginalOneBool (strictlyNAMeasureBool 1) 0 = 1 / 2 := by
    rw [marginalOneBool_eq_sum_toMassVector]
    have hfilt : (Finset.univ.filter fun x : Fin 1 → Bool ↦ x 0 = true) = {fun _ ↦ true} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hx ↦ funext fun i ↦ Fin.eq_zero i ▸ hx, fun hx ↦ congr_fun hx 0⟩
    rw [hfilt, Finset.sum_singleton, ProbabilityMeasure.toMassVector_apply, hsing]
  have h2 : marginalTwoBool (strictlyNAMeasureBool 1) 0 0 = 1 / 2 := by
    rw [marginalTwoBool_eq_sum_toMassVector]
    have hfilt : (Finset.univ.filter fun x : Fin 1 → Bool ↦ x 0 = true ∧ x 0 = true) =
        {fun _ ↦ true} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self, Finset.mem_singleton]
      exact ⟨fun hx ↦ funext fun i ↦ Fin.eq_zero i ▸ hx, fun hx ↦ congr_fun hx 0⟩
    rw [hfilt, Finset.sum_singleton, ProbabilityMeasure.toMassVector_apply, hsing]
  refine ⟨hmem, h2, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h1, h2]; norm_num

end BooleanDiagonal

/-! ### 5. Dimension `n = 1` convexity (Section 2.3, Theorem 2 and Corollaries 2–4) -/

section DimOneConvexity

private lemma convex_toMeasure_of_eq_univ {Ω : Type*} [MeasurableSpace Ω]
    {S : Set (ProbabilityMeasure Ω)} (hS : S = Set.univ) :
    Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S) :=
  (ProbabilityMeasure.convex_toMeasure_iff_convexComb S).mpr fun _ _ _ _ _ _ _ ↦ by
    rw [hS]; trivial

/-- **Counterexample showing `2 ≤ n` is essential for non-convexity in Theorem 2 and
Corollaries 2–4**: for `n = 1`, `negAssociatedSetReal 1`, `negAssociatedSetBool 1`, and
`negCorrelatedSetBool 1` all equal `Set.univ`, so their images under `ProbabilityMeasure.toMeasure`
are `ℝ≥0∞`-convex. -/
theorem counterexample_dim_one_convex :
    Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' negAssociatedSetReal 1) ∧
    Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' negAssociatedSetBool 1) ∧
    Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' negCorrelatedSetBool 1) := by
  have hreal : negAssociatedSetReal 1 = Set.univ := negAssociatedSetReal_eq_univ_of_le_one le_rfl
  have hbool_na : negAssociatedSetBool 1 = Set.univ := by
    ext μ
    simp only [mem_negAssociatedSetBool_iff_map_booleanCubeVal, hreal, Set.mem_univ]
  have hbool_nc : negCorrelatedSetBool 1 = Set.univ :=
    Set.eq_univ_of_subset (negAssociatedSetBool_subset_negCorrelatedSetBool 1) hbool_na
  exact ⟨convex_toMeasure_of_eq_univ hreal, convex_toMeasure_of_eq_univ hbool_na,
    convex_toMeasure_of_eq_univ hbool_nc⟩

end DimOneConvexity

end Papers.arxiv_2304_09737
