module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Barnhill, Ruriko Yoshida, Keiji
   Miura, "Maximum Inscribed and Minimum Enclosing Tropical Balls of Tropical Polytopes and
   Applications to Volume Estimation and Uniform Sampling", arXiv:2303.02539,
   https://arxiv.org/abs/2303.02539. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2303_02539.EnclosingBalls
public import Papers.arxiv_2303_02539.InscribedBallsExamples
public import Papers.arxiv_2303_02539.TrunkExamples

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases

/-!
# Uniform Sampling of Trunks via Tropical Simplices

This module formalizes Section 5 of
`main.tex` under standard Lean axioms:

* Tropical measure (`tropMeasure`), uniform conditioning on finite-volume Borel sets
  (`uniformMeasureOn`), null overlap of codimension-`≥ 2` intersections
  (`tropMeasure_inter_tconv_eq_zero_of_tropDim_lt`), tropical simplex trunk decompositions
  (`IsSimplexTrunkDecomposition`), simplex-weighted mixture sampling (`simplexMixtureMeasure`), and
  exact equality with the uniform probability measure on `topTrunk (tconv V)`
  (`simplexMixtureMeasure_eq_uniformOnTopTrunk`).
* Worked decompositions and exact Euclidean volume proportions for the two worked Section 5
  examples (`\label{ex:uni_samp1}` and `\label{ex:uni_samp2}`) are formalized in
  `Papers.arxiv_2303_02539.UniformSamplingEx51` and
  `Papers.arxiv_2303_02539.UniformSamplingEx52`.
* Vertex Hit-and-Run extrapolation sampling (Appendix A) is formalized
  in `Papers.arxiv_2303_02539.HARExtrapolation`.

## Main declarations

* `Papers.arxiv_2303_02539.tropMeasure`, `Papers.arxiv_2303_02539.uniformMeasureOn`,
  `Papers.arxiv_2303_02539.IsSimplexTrunkDecomposition`,
  `Papers.arxiv_2303_02539.simplexMixtureMeasure`,
  `Papers.arxiv_2303_02539.simplexMixtureMeasure_eq_uniformOnTopTrunk`

## Source correspondence

* Section 5, `\label{alg:unisample}`: `tropMeasure`, `uniformMeasureOn`,
  `IsSimplexTrunkDecomposition`, `simplexMixtureMeasure`,
  `simplexMixtureMeasure_eq_uniformOnTopTrunk`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

open MeasureTheory Set
open scoped Function

/-! ### 1. Tropical Measure, Uniform Conditioning, and Simplex Trunk Decompositions -/

/-- Canonical Borel measurable space instance on `TropProjTorus e`, scoped to this namespace. -/
scoped instance instMeasurableSpaceTropProjTorus (e : ℕ) : MeasurableSpace (TropProjTorus e) :=
  borel (TropProjTorus e)

/-- `TropProjTorus e` with `borel (TropProjTorus e)` is a `BorelSpace`. -/
scoped instance instBorelSpaceTropProjTorus (e : ℕ) : BorelSpace (TropProjTorus e) := ⟨rfl⟩

/-- Pullback of Lebesgue measure on `Fin d → ℝ` to `TropProjTorus (d + 1)` along
`(chartContinuousLinearEquiv d).symm`, giving the canonical Euclidean volume measure whose real
evaluation equals `tropVol`. -/
noncomputable def tropMeasure (d : ℕ) : Measure (TropProjTorus (d + 1)) :=
  Measure.map (chartContinuousLinearEquiv d).symm volume

theorem tropMeasure_def (d : ℕ) :
    tropMeasure d = Measure.map (chartContinuousLinearEquiv d).symm volume := rfl

private theorem preimage_chartSymm_eq_image {d : ℕ} (S : Set (TropProjTorus (d + 1))) :
    (chartContinuousLinearEquiv d).symm ⁻¹' S = chartLinearEquiv d '' S := by
  let φ := chartContinuousLinearEquiv d
  ext y
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hy; exact ⟨φ.symm y, hy, φ.apply_symm_apply y⟩
  · rintro ⟨x, hx, hxy⟩
    have hsym : φ.symm y = x := by rw [← hxy]; exact φ.symm_apply_apply x
    rw [hsym]; exact hx

/-- On Borel measurable sets `S ⊆ TropProjTorus (d + 1)`, `tropMeasure d S` equals
`volume (chartLinearEquiv d '' S)`. -/
theorem tropMeasure_apply_eq {d : ℕ} {S : Set (TropProjTorus (d + 1))} (hS : MeasurableSet S) :
    tropMeasure d S = volume (chartLinearEquiv d '' S) := by
  rw [tropMeasure_def,
    Measure.map_apply (chartContinuousLinearEquiv d).symm.continuous.measurable hS,
    preimage_chartSymm_eq_image]

/-- `tropVol S` equals `(tropMeasure d).real S` for Borel measurable sets `S`. -/
theorem tropVol_eq_tropMeasure_real {d : ℕ} {S : Set (TropProjTorus (d + 1))}
    (hS : MeasurableSet S) :
    tropVol S = (tropMeasure d).real S := by
  rw [tropVol_def, Measure.real_def, Measure.real_def, tropMeasure_apply_eq hS]

private theorem isClosed_of_isCompact_torus {d : ℕ} {S : Set (TropProjTorus (d + 1))}
    (hS : IsCompact S) : IsClosed S := by
  let φ := chartContinuousLinearEquiv d
  have hK' : IsCompact (φ '' S) := hS.image φ.continuous
  have hpre : S = φ ⁻¹' (φ '' S) := by ext x; simp [φ.injective.eq_iff]
  rw [hpre]
  exact hK'.isClosed.preimage φ.continuous

/-- Every compact set `S ⊆ TropProjTorus (d + 1)` has finite `tropMeasure d S < ⊤`. -/
theorem tropMeasure_lt_top_of_isCompact {d : ℕ} {S : Set (TropProjTorus (d + 1))}
    (hS : IsCompact S) : tropMeasure d S < ⊤ := by
  rw [tropMeasure_apply_eq (isClosed_of_isCompact_torus hS).measurableSet]
  exact (hS.image (chartContinuousLinearEquiv d).continuous).measure_lt_top

/-- Uniform probability measure conditioned on a measurable set `S ⊆ TropProjTorus (d + 1)`. -/
noncomputable def uniformMeasureOn (d : ℕ) (S : Set (TropProjTorus (d + 1))) :
    Measure (TropProjTorus (d + 1)) :=
  ProbabilityTheory.cond (tropMeasure d) S

theorem uniformMeasureOn_def (d : ℕ) (S : Set (TropProjTorus (d + 1))) :
    uniformMeasureOn d S = ProbabilityTheory.cond (tropMeasure d) S := rfl

/-- `uniformMeasureOn d S` is a probability measure whenever `S` is compact and `0 < tropVol S`. -/
theorem isProbabilityMeasure_uniformMeasureOn {d : ℕ} {S : Set (TropProjTorus (d + 1))}
    (hK : IsCompact S) (hpos : 0 < tropVol S) :
    MeasureTheory.IsProbabilityMeasure (uniformMeasureOn d S) := by
  have hS_cl : IsClosed S := isClosed_of_isCompact_torus hK
  have hfin : tropMeasure d S ≠ ⊤ := (tropMeasure_lt_top_of_isCompact hK).ne
  have hne0 : tropMeasure d S ≠ 0 := by
    intro hz
    have hv : tropVol S = 0 := by
      rw [tropVol_eq_tropMeasure_real hS_cl.measurableSet, Measure.real_def, hz,
        ENNReal.toReal_zero]
    linarith
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite hne0 hfin

theorem isNowhereDense_of_finrank_lt {d : ℕ} {C : Set (TropProjTorus (d + 1))}
    (hC_cl : IsClosed C) (hlt : Module.finrank ℝ (vectorSpan ℝ C) < d) :
    IsNowhereDense (chartContinuousLinearEquiv d '' C) := by
  let φ := chartContinuousLinearEquiv d
  have him_cl : IsClosed (φ '' C) := (φ.toHomeomorph.isClosed_image).mpr hC_cl
  rw [him_cl.isNowhereDense_iff]
  by_contra hne
  rw [← ne_eq, Set.nonempty_iff_ne_empty.symm] at hne
  have hspan' : affineSpan ℝ (φ '' C) = ⊤ :=
    top_unique <| (isOpen_interior.affineSpan_eq_top hne) ▸ affineSpan_mono ℝ interior_subset
  have hmap : vectorSpan ℝ (φ '' C) =
      Submodule.map φ.toLinearEquiv.toLinearMap (vectorSpan ℝ C) :=
    (AffineMap.map_vectorSpan (f := φ.toLinearEquiv.toAffineEquiv.toAffineMap)).symm
  have hdim_C : Module.finrank ℝ (vectorSpan ℝ C) = d := by
    rw [← LinearEquiv.finrank_map_eq φ.toLinearEquiv (vectorSpan ℝ C), ← hmap,
      ← direction_affineSpan, hspan', AffineSubspace.direction_top, finrank_top]
    simp
  omega

/-- Helper: any subset of a finite union of affine subspaces that is convex lies in one of
them (unless empty). -/
theorem convex_subset_biUnion_affineSubspace {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] {K : Set E} (hK : Convex ℝ K)
    {s : Finset ι} (H : ι → AffineSubspace ℝ E)
    (hsub : K ⊆ ⋃ i ∈ s, (H i : Set E)) :
    K = ∅ ∨ ∃ i ∈ s, K ⊆ (H i : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    left; ext x; exact ⟨fun hx ↦ by simpa using hsub hx, fun hx ↦ hx.elim⟩
  | @insert a s' ha ih =>
    by_cases hsub' : K ⊆ ⋃ j ∈ s', (H j : Set E)
    · rcases ih hsub' with hemp | ⟨j, hj, hKj⟩
      · exact Or.inl hemp
      · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, hKj⟩
    · by_cases hKa : K ⊆ (H a : Set E)
      · exact Or.inr ⟨a, Finset.mem_insert_self a s', hKa⟩
      · exfalso
        rw [Set.not_subset] at hsub' hKa
        obtain ⟨q, hqK, hqn⟩ := hsub'
        obtain ⟨p, hpK, hpna⟩ := hKa
        have hqa : q ∈ (H a : Set E) := by
          rcases Set.mem_iUnion₂.mp (hsub hqK) with ⟨j, hj, hqj⟩
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact hqj
          · exact absurd (Set.mem_iUnion₂.mpr ⟨j, hj', hqj⟩) hqn
        let t : Fin (s'.card + 1) → ℝ := fun k ↦ (k.val : ℝ) / (s'.card + 1 : ℝ)
        let f : Fin (s'.card + 1) → E := fun k ↦ AffineMap.lineMap p q (t k)
        have hfK : ∀ k : Fin (s'.card + 1), f k ∈ K := fun k ↦ by
          have ht0 : 0 ≤ t k := div_nonneg (Nat.cast_nonneg _) (by positivity)
          have ht1 : t k ≤ 1 := (div_le_one (by positivity)).mpr (by
            have hk := k.isLt; exact_mod_cast (by omega : k.val ≤ s'.card + 1))
          have hsub0 : 0 ≤ 1 - t k := sub_nonneg.mpr ht1
          simpa [f, AffineMap.lineMap_apply_module] using
            hK hpK hqK hsub0 ht0 (sub_add_cancel 1 (t k))
        have hfn_a : ∀ k : Fin (s'.card + 1), f k ∉ (H a : Set E) := fun k hfa ↦ by
          have ht_lt : t k < 1 := (div_lt_one (by positivity)).mpr (by
            have hk := k.isLt; exact_mod_cast hk)
          have h1t_ne : 1 - t k ≠ 0 := sub_ne_zero.mpr ht_lt.ne'
          have hp_eq : p = AffineMap.lineMap q (f k) (1 / (1 - t k)) := by
            rw [AffineMap.lineMap_apply_module]
            simp only [f, AffineMap.lineMap_apply_module]
            have hc1 : 1 - 1 / (1 - t k) + 1 / (1 - t k) * t k = 0 := by field_simp [h1t_ne]; ring
            have hc2 : 1 / (1 - t k) * (1 - t k) = 1 := by field_simp [h1t_ne]
            calc p = (1 : ℝ) • p + (0 : ℝ) • q := by simp
              _ = (1 / (1 - t k) * (1 - t k)) • p +
                    (1 - 1 / (1 - t k) + 1 / (1 - t k) * t k) • q := by rw [hc1, hc2]
              _ = (1 - 1 / (1 - t k)) • q +
                    (1 / (1 - t k)) • ((1 - t k) • p + t k • q) := by
                  simp only [add_smul, smul_add, smul_smul]; abel
          rw [hp_eq] at hpna
          exact hpna (AffineMap.lineMap_mem (1 / (1 - t k)) hqa hfa)
        have hf_s' : ∀ k : Fin (s'.card + 1), ∃ j : {x : ι // x ∈ s'}, f k ∈ (H j.1 : Set E) :=
          fun k ↦ by
            obtain ⟨j, hj, hfj⟩ := Set.mem_iUnion₂.mp (hsub (hfK k))
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact absurd hfj (hfn_a k)
            · exact ⟨⟨j, hj'⟩, hfj⟩
        choose g hg using hf_s'
        have hcard : Fintype.card {x : ι // x ∈ s'} < Fintype.card (Fin (s'.card + 1)) := by
          simp [Fintype.card_coe]
        obtain ⟨k₁, k₂, hkne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
        let j := (g k₁).1
        have hj_mem : j ∈ s' := (g k₁).2
        have hfk₁ : f k₁ ∈ (H j : Set E) := hg k₁
        have hfk₂ : f k₂ ∈ (H j : Set E) := by simpa [j, hgeq] using hg k₂
        have ht_ne : t k₂ - t k₁ ≠ 0 := by
          intro heq
          have hkval : (k₁.val : ℝ) = (k₂.val : ℝ) := by
            have hdiv : (k₂.val : ℝ) / (s'.card + 1 : ℝ) = (k₁.val : ℝ) / (s'.card + 1 : ℝ) :=
              sub_eq_zero.mp heq
            have hpos : (s'.card + 1 : ℝ) ≠ 0 := by positivity
            exact (div_left_inj₀ hpos).mp hdiv.symm
          exact hkne (Fin.ext (Nat.cast_inj.mp hkval))
        have hq_eq : q = AffineMap.lineMap (f k₁) (f k₂) ((1 - t k₁) / (t k₂ - t k₁)) := by
          simp only [f, AffineMap.lineMap_apply_module]
          have h1 : (1 - (1 - t k₁) / (t k₂ - t k₁)) * (1 - t k₁) +
              (1 - t k₁) / (t k₂ - t k₁) * (1 - t k₂) = 0 := by field_simp [ht_ne]; ring
          have h2 : (1 - (1 - t k₁) / (t k₂ - t k₁)) * t k₁ +
              (1 - t k₁) / (t k₂ - t k₁) * t k₂ = 1 := by field_simp [ht_ne]; ring
          calc q = (0 : ℝ) • p + (1 : ℝ) • q := by simp
            _ = ((1 - (1 - t k₁) / (t k₂ - t k₁)) * (1 - t k₁) +
                  (1 - t k₁) / (t k₂ - t k₁) * (1 - t k₂)) • p +
                ((1 - (1 - t k₁) / (t k₂ - t k₁)) * t k₁ +
                  (1 - t k₁) / (t k₂ - t k₁) * t k₂) • q := by rw [h1, h2]
            _ = (1 - (1 - t k₁) / (t k₂ - t k₁)) • ((1 - t k₁) • p + t k₁ • q) +
                ((1 - t k₁) / (t k₂ - t k₁)) • ((1 - t k₂) • p + t k₂ • q) := by
                simp only [add_smul, smul_add, smul_smul]; abel
        have hqj : q ∈ (H j : Set E) := by
          rw [hq_eq]; exact AffineMap.lineMap_mem ((1 - t k₁) / (t k₂ - t k₁)) hfk₁ hfk₂
        exact hqn (Set.mem_iUnion₂.mpr ⟨j, hj_mem, hqj⟩)

/-- Any set contained in a finite union of affine hyperplanes has `tropDim ≤ d - 1`. -/
theorem tropDim_le_of_subset_biUnion_hyperplane {d : ℕ} {S : Set (TropProjTorus (d + 1))}
    {ι : Type*} (s : Finset ι) (f : ι → TropProjTorus (d + 1) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hf_ne : ∀ i ∈ s, f i ≠ 0) (hsub : S ⊆ ⋃ i ∈ s, {x | f i x = c i}) :
    tropDim S ≤ d - 1 := by
  classical
  let H : ι → AffineSubspace ℝ (TropProjTorus (d + 1)) := fun i ↦
    { carrier := {x | f i x = c i}
      smul_vsub_vadd_mem' := fun r x y z hx hy hz ↦ by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
          smul_eq_mul] at hx hy hz ⊢
        rw [hx, hy, hz]; ring }
  rw [tropDim_def]
  have hle_d_sub : sSup {d_1 | ∃ C, Convex ℝ C ∧ C ⊆ S ∧
      d_1 = Module.finrank ℝ (vectorSpan ℝ C)} ≤ d - 1 := by
    refine csSup_le ⟨0, ∅, convex_empty, Set.empty_subset _, by rw [vectorSpan_empty]; simp⟩
      fun k hk ↦ ?_
    obtain ⟨K, hK_conv, hK_sub, rfl⟩ := hk
    have hK_H : K ⊆ ⋃ i ∈ s, (H i : Set (TropProjTorus (d + 1))) := hK_sub.trans hsub
    rcases convex_subset_biUnion_affineSubspace hK_conv H hK_H with rfl | ⟨i, hi, hKi⟩
    · rw [vectorSpan_empty]; simp
    · have hdir_le : vectorSpan ℝ K ≤ LinearMap.ker (f i) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have hvsub : (fun x1 x2 : TropProjTorus (d + 1) ↦ x1 -ᵥ x2) x y = x - y := rfl
        rw [hvsub, map_sub]
        have hx' : f i x = c i := hKi hx
        have hy' : f i y = c i := hKi hy
        linarith
      have hker_lt : Module.finrank ℝ (LinearMap.ker (f i)) < d := by
        have hfin : FiniteDimensional ℝ (TropProjTorus (d + 1)) := finiteDimensional_tropProjTorus
        have hrk : Module.finrank ℝ (LinearMap.range (f i)) +
            Module.finrank ℝ (LinearMap.ker (f i)) = Module.finrank ℝ (TropProjTorus (d + 1)) :=
          LinearMap.finrank_range_add_finrank_ker (f i)
        have hrange : 1 ≤ Module.finrank ℝ (LinearMap.range (f i)) := by
          rw [Nat.succ_le_iff, Module.finrank_pos_iff]
          obtain ⟨v, hv⟩ : ∃ v, f i v ≠ 0 := by
            by_contra h0; push Not at h0; exact hf_ne i hi (LinearMap.ext h0)
          exact ⟨⟨f i v, v, rfl⟩, 0, fun heq ↦ hv (congrArg Subtype.val heq)⟩
        rw [finrank_tropProjTorus (d + 1)] at hrk
        omega
      exact Nat.le_pred_of_lt ((Submodule.finrank_mono hdir_le).trans_lt hker_lt)
  simpa using hle_d_sub

/-- Any set `S` covered by a finite collection of closed sets of affine dimension `< d` has
`tropMeasure d S = 0`. -/
theorem tropMeasure_null_of_subset_biUnion_isClosed_finrank_lt {d : ℕ} {ι : Type*} (s : Finset ι)
    (C : ι → Set (TropProjTorus (d + 1))) (hC_cl : ∀ i ∈ s, IsClosed (C i))
    (hC_dim : ∀ i ∈ s, Module.finrank ℝ (vectorSpan ℝ (C i)) < d)
    {S : Set (TropProjTorus (d + 1))} (hS_sub : S ⊆ ⋃ i ∈ s, C i) :
    tropMeasure d S = 0 := by
  let φ := chartContinuousLinearEquiv d
  refine measure_mono_null hS_sub ?_
  have hU_cl : MeasurableSet (⋃ i ∈ s, C i) :=
    (Set.Finite.isClosed_biUnion s.finite_toSet hC_cl).measurableSet
  rw [tropMeasure_apply_eq hU_cl]
  have him_eq : chartLinearEquiv d '' (⋃ i ∈ s, C i) = ⋃ i ∈ s, φ '' C i := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨x, ⟨i, hi, hxi⟩, hxy⟩ ↦ ⟨i, hi, x, hxi, hxy⟩,
      fun ⟨i, hi, x, hxi, hxy⟩ ↦ ⟨x, ⟨i, hi, hxi⟩, hxy⟩⟩
  rw [him_eq]
  refine measure_biUnion_null_iff s.countable_toSet |>.mpr fun i hi ↦ ?_
  have hsub_span : φ '' C i ⊆
      (AffineSubspace.map φ.toLinearEquiv.toAffineEquiv.toAffineMap (affineSpan ℝ (C i)) :
        Set (Fin d → ℝ)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_affineSpan ℝ (C i) hx, rfl⟩
  have hspan_ne :
      AffineSubspace.map φ.toLinearEquiv.toAffineEquiv.toAffineMap (affineSpan ℝ (C i)) ≠ ⊤ := by
    intro htop
    have hdim_C : Module.finrank ℝ (vectorSpan ℝ (C i)) = d := by
      have hmap : vectorSpan ℝ (φ '' C i) =
          Submodule.map φ.toLinearEquiv.toLinearMap (vectorSpan ℝ (C i)) :=
        (AffineMap.map_vectorSpan (f := φ.toLinearEquiv.toAffineEquiv.toAffineMap)).symm
      have hspan_im : affineSpan ℝ (φ '' C i) = ⊤ := by
        have hsp := AffineSubspace.map_span φ.toLinearEquiv.toAffineEquiv.toAffineMap (C i)
        have him : (φ.toLinearEquiv.toAffineEquiv.toAffineMap '' C i) = φ '' C i := rfl
        rw [him] at hsp
        rw [← hsp]
        exact htop
      rw [← LinearEquiv.finrank_map_eq φ.toLinearEquiv (vectorSpan ℝ (C i)), ← hmap,
        ← direction_affineSpan, hspan_im, AffineSubspace.direction_top, finrank_top]
      simp
    exact (hC_dim i hi).ne hdim_C
  exact measure_mono_null hsub_span (Measure.addHaar_affineSubspace volume _ hspan_ne)

/-- Any finite intersection of closed convex cells of a tropical polytope decomposition with
`tropDim ≤ d - 1` (equivalently `tropDim (tconv V₁ ∩ tconv V₂) ≤ (d + 1) - 2` when `1 ≤ d`) has
zero `tropMeasure d`. -/
theorem tropMeasure_inter_tconv_eq_zero_of_tropDim_lt {d : ℕ} (hd : 1 ≤ d)
    {V₁ V₂ : Finset (TropProjTorus (d + 1))} (hdim : tropDim (tconv V₁ ∩ tconv V₂) ≤ d - 1) :
    tropMeasure d (tconv V₁ ∩ tconv V₂) = 0 := by
  classical
  rcases V₁.eq_empty_or_nonempty with rfl | hV₁
  · simp [tconv_empty]
  rcases V₂.eq_empty_or_nonempty with rfl | hV₂
  · simp [tconv_empty]
  let ℱ : Finset (Set (TropProjTorus (d + 1)) × Set (TropProjTorus (d + 1))) :=
    covectorDecomp V₁ ×ˢ covectorDecomp V₂
  let C : Set (TropProjTorus (d + 1)) × Set (TropProjTorus (d + 1)) → Set (TropProjTorus (d + 1)) :=
    fun p ↦ p.1 ∩ p.2
  have hsub : tconv V₁ ∩ tconv V₂ ⊆ ⋃ p ∈ ℱ, C p := by
    intro x ⟨hx₁, hx₂⟩
    rw [tconv_eq_boundedSubcomplex hV₁, mem_boundedSubcomplex_iff] at hx₁
    rw [tconv_eq_boundedSubcomplex hV₂, mem_boundedSubcomplex_iff] at hx₂
    obtain ⟨c₁, hc₁, hxc₁⟩ := hx₁
    obtain ⟨c₂, hc₂, hxc₂⟩ := hx₂
    exact Set.mem_iUnion₂.mpr ⟨(c₁, c₂), Finset.mem_product.mpr ⟨hc₁, hc₂⟩, hxc₁, hxc₂⟩
  refine tropMeasure_null_of_subset_biUnion_isClosed_finrank_lt ℱ C (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    hsub
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    exact (isClosed_of_mem_covectorDecomp hp₁).inter (isClosed_of_mem_covectorDecomp hp₂)
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have hconv : Convex ℝ (C p) :=
      (convex_of_mem_covectorDecomp hp₁).inter (convex_of_mem_covectorDecomp hp₂)
    have hCp_sub : C p ⊆ tconv V₁ ∩ tconv V₂ := by
      intro x ⟨hx₁, hx₂⟩
      refine ⟨?_, ?_⟩
      · rw [tconv_eq_boundedSubcomplex hV₁, mem_boundedSubcomplex_iff]; exact ⟨p.1, hp₁, hx₁⟩
      · rw [tconv_eq_boundedSubcomplex hV₂, mem_boundedSubcomplex_iff]; exact ⟨p.2, hp₂, hx₂⟩
    have hle := (le_tropDim_of_convex_subset hconv hCp_sub).trans hdim
    omega

/-- Any compact set `S` with `tropMeasure d S ≠ 0` has `0 < tropVol S`. -/
theorem tropVol_pos_of_tropMeasure_ne_zero {d : ℕ} {S : Set (TropProjTorus (d + 1))}
    (hK : IsCompact S) (hne : tropMeasure d S ≠ 0) : 0 < tropVol S := by
  rw [tropVol_eq_tropMeasure_real (isClosed_of_isCompact_torus hK).measurableSet, Measure.real_def]
  exact ENNReal.toReal_pos hne (tropMeasure_lt_top_of_isCompact hK).ne

/-- A finite collection `Δ` of `e`-element vertex subsets `V_i ⊆ V` forms a simplex trunk
decomposition of `tconv V` if:
1. every `V_i ∈ Δ` lies in `V.powersetCard e`;
2. `topTrunk (tconv V) ⊆ ⋃ V_i ∈ Δ, tconv V_i ⊆ tconv V`;
3. distinct simplices in `Δ` intersect in tropical dimension at most `e - 2`. -/
def IsSimplexTrunkDecomposition {e : ℕ}
    (V : Finset (TropProjTorus e)) (Δ : Finset (Finset (TropProjTorus e))) : Prop :=
  (∀ V_i ∈ Δ, V_i ∈ V.powersetCard e) ∧
    topTrunk (tconv V) ⊆ (⋃ V_i ∈ Δ, tconv V_i) ∧
    (⋃ V_i ∈ Δ, tconv V_i) ⊆ tconv V ∧
    ∀ V_i ∈ Δ, ∀ V_j ∈ Δ, V_i ≠ V_j → tropDim (tconv V_i ∩ tconv V_j) ≤ e - 2

theorem isSimplexTrunkDecomposition_iff {e : ℕ}
    {V : Finset (TropProjTorus e)} {Δ : Finset (Finset (TropProjTorus e))} :
    IsSimplexTrunkDecomposition V Δ ↔
      (∀ V_i ∈ Δ, V_i ∈ V.powersetCard e) ∧
        topTrunk (tconv V) ⊆ (⋃ V_i ∈ Δ, tconv V_i) ∧
        (⋃ V_i ∈ Δ, tconv V_i) ⊆ tconv V ∧
        ∀ V_i ∈ Δ, ∀ V_j ∈ Δ, V_i ≠ V_j → tropDim (tconv V_i ∩ tconv V_j) ≤ e - 2 :=
  Iff.rfl

/-- For any simplex trunk decomposition `Δ` of `tconv V` in `TropProjTorus (d + 1)`, taking the
top-dimensional trunk commutes with the finite union:
`topTrunk (tconv V) = ⋃ V_i ∈ Δ, topTrunk (tconv V_i)`. -/
theorem topTrunk_eq_biUnion_of_isSimplexTrunkDecomposition {d : ℕ}
    {V : Finset (TropProjTorus (d + 1))} {Δ : Finset (Finset (TropProjTorus (d + 1)))}
    (hΔ : IsSimplexTrunkDecomposition V Δ) :
    topTrunk (tconv V) = ⋃ V_i ∈ Δ, topTrunk (tconv V_i) := by
  classical
  apply Set.Subset.antisymm
  · let φ := chartContinuousLinearEquiv d
    let lowCells : Finset (Set (TropProjTorus (d + 1))) :=
      Δ.biUnion fun V_i ↦ (covectorDecomp V_i).filter
        fun C ↦ Module.finrank ℝ (vectorSpan ℝ C) < d
    let N : Set (TropProjTorus (d + 1)) := ⋃ C ∈ lowCells, C
    have hlow_mem : ∀ C ∈ lowCells, ∃ V_i ∈ Δ, C ∈ covectorDecomp V_i ∧
        Module.finrank ℝ (vectorSpan ℝ C) < d := fun C hC ↦ by
      obtain ⟨V_i, hV_i, hCf⟩ := Finset.mem_biUnion.mp hC
      obtain ⟨hCD, hlt⟩ := Finset.mem_filter.mp hCf
      exact ⟨V_i, hV_i, hCD, hlt⟩
    have hφN_int : interior (φ '' N) = ∅ := by
      have him_eq : φ '' N = ⋃ C ∈ lowCells, φ '' C := by
        ext y
        simp only [N, Set.mem_image, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨x, ⟨C, hC, hxC⟩, hxy⟩ ↦ ⟨C, hC, x, hxC, hxy⟩,
          fun ⟨C, hC, x, hxC, hxy⟩ ↦ ⟨x, ⟨C, hC, hxC⟩, hxy⟩⟩
      rw [him_eq]
      refine interior_biUnion_of_isClosed ?_ lowCells.countable_toSet fun C hC ↦ ?_
      · intro C hC
        obtain ⟨_, _, hCD, _⟩ := hlow_mem C hC
        exact (φ.toHomeomorph.isClosed_image).mpr (isClosed_of_mem_covectorDecomp hCD)
      · obtain ⟨_, _, hCD, hlt⟩ := hlow_mem C hC
        exact isNowhereDense_of_finrank_lt (isClosed_of_mem_covectorDecomp hCD) hlt
    have hN_int : interior N = ∅ := by
      have him : φ '' interior N = interior (φ '' N) := by
        change φ.toHomeomorph '' interior N = interior (φ.toHomeomorph '' N)
        exact φ.toHomeomorph.image_interior N
      rw [hφN_int] at him
      exact Set.image_eq_empty.mp him
    have h_diff_sub : interior (tconv V) \ N ⊆ ⋃ V_i ∈ Δ, topTrunk (tconv V_i) := by
      rintro x ⟨hx_int, hx_nN⟩
      have hx_tr : x ∈ topTrunk (tconv V) := subset_closure hx_int
      obtain ⟨V_i, hV_i, hx_V_i⟩ := Set.mem_iUnion₂.mp (hΔ.2.1 hx_tr)
      have hV_i_ne : V_i.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (hΔ.1 V_i hV_i)).2]; omega)
      rw [tconv_eq_boundedSubcomplex hV_i_ne, mem_boundedSubcomplex_iff] at hx_V_i
      obtain ⟨C, hC, hxC⟩ := hx_V_i
      have hdim_ge : d ≤ Module.finrank ℝ (vectorSpan ℝ C) := by
        by_contra hlt; push Not at hlt
        exact hx_nN (Set.mem_iUnion₂.mpr ⟨C, Finset.mem_biUnion.mpr
          ⟨V_i, hV_i, Finset.mem_filter.mpr ⟨hC, hlt⟩⟩, hxC⟩)
      refine Set.mem_iUnion₂.mpr ⟨V_i, hV_i, ?_⟩
      rw [← iTrunk_pred_eq_topTrunk hV_i_ne, iTrunk_eq_biUnion_covectorDecomp]
      exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, by simpa using hdim_ge⟩, hxC⟩
    have hU_cl : IsClosed (⋃ V_i ∈ Δ, topTrunk (tconv V_i)) :=
      Set.Finite.isClosed_biUnion Δ.finite_toSet fun _ _ ↦ isClosed_closure
    have hint_sub : interior (tconv V) ⊆ ⋃ V_i ∈ Δ, topTrunk (tconv V_i) := by
      intro x hx
      have hx_cl : x ∈ closure (interior (tconv V) \ N) := by
        rw [mem_closure_iff]
        intro U hU hxU
        have hUN_ne : ((U ∩ interior (tconv V)) \ N).Nonempty := by
          by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
          have hsubN : U ∩ interior (tconv V) ⊆ N := Set.sdiff_eq_empty.mp hem
          have hsub_int : U ∩ interior (tconv V) ⊆ interior N :=
            interior_maximal hsubN (hU.inter isOpen_interior)
          rw [hN_int, Set.subset_empty_iff, Set.eq_empty_iff_forall_notMem] at hsub_int
          exact hsub_int x ⟨hxU, hx⟩
        obtain ⟨z, ⟨hzU, hzint⟩, hznN⟩ := hUN_ne
        exact ⟨z, hzU, ⟨hzint, hznN⟩⟩
      exact (closure_minimal h_diff_sub hU_cl) hx_cl
    exact closure_minimal hint_sub hU_cl
  · refine Set.iUnion₂_subset fun V_i hV_i ↦ ?_
    exact closure_mono (interior_mono (tconv_mono (Finset.mem_powersetCard.mp (hΔ.1 V_i hV_i)).1))

/-- Every tropical polytope `tconv V` has the same `tropMeasure d` as `topTrunk (tconv V)`. -/
theorem tropMeasure_topTrunk_eq_tconv {d : ℕ} (V : Finset (TropProjTorus (d + 1))) :
    tropMeasure d (topTrunk (tconv V)) = tropMeasure d (tconv V) := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp [tconv_empty, topTrunk_def]
  have hsub_top : topTrunk (tconv V) ⊆ tconv V :=
    closure_minimal interior_subset (isClosed_tconv V)
  let lowCells : Finset (Set (TropProjTorus (d + 1))) :=
    (covectorDecomp V).filter fun C ↦ Module.finrank ℝ (vectorSpan ℝ C) < d
  have hdiff_sub : tconv V \ topTrunk (tconv V) ⊆ ⋃ C ∈ lowCells, C := by
    rintro x ⟨hx_t, hx_nt⟩
    rw [tconv_eq_boundedSubcomplex hV, mem_boundedSubcomplex_iff] at hx_t
    obtain ⟨C, hC, hxC⟩ := hx_t
    have hlt : Module.finrank ℝ (vectorSpan ℝ C) < d := by
      by_contra hge; push Not at hge
      apply hx_nt
      rw [← iTrunk_pred_eq_topTrunk hV, iTrunk_eq_biUnion_covectorDecomp]
      exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, by simpa using hge⟩, hxC⟩
    exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hlt⟩, hxC⟩
  have hnull : tropMeasure d (tconv V \ topTrunk (tconv V)) = 0 :=
    tropMeasure_null_of_subset_biUnion_isClosed_finrank_lt lowCells id
      (fun C hC ↦ isClosed_of_mem_covectorDecomp (Finset.mem_filter.mp hC).1)
      (fun C hC ↦ (Finset.mem_filter.mp hC).2) hdiff_sub
  have heq : tconv V = topTrunk (tconv V) ∪ (tconv V \ topTrunk (tconv V)) :=
    (Set.union_sdiff_cancel hsub_top).symm
  have htr_cl : IsClosed (topTrunk (tconv V)) := isClosed_closure
  have hadd := measure_union_add_inter₀ (μ := tropMeasure d) (topTrunk (tconv V))
    ((isClosed_tconv V).measurableSet.diff htr_cl.measurableSet).nullMeasurableSet
  have hinter : topTrunk (tconv V) ∩ (tconv V \ topTrunk (tconv V)) = ∅ := by ext x; simp
  rw [← heq, hinter, measure_empty, add_zero, hnull, add_zero] at hadd
  exact hadd.symm

/-- `tropVol (topTrunk (tconv V)) = tropVol (tconv V)` for every `V`. -/
theorem tropVol_topTrunk_eq_tconv {d : ℕ} (V : Finset (TropProjTorus (d + 1))) :
    tropVol (topTrunk (tconv V)) = tropVol (tconv V) := by
  have hcl : IsClosed (topTrunk (tconv V)) := isClosed_closure
  rw [tropVol_eq_tropMeasure_real hcl.measurableSet,
    tropVol_eq_tropMeasure_real (isClosed_tconv V).measurableSet,
    Measure.real_def, Measure.real_def, tropMeasure_topTrunk_eq_tconv]

/-- For a simplex trunk decomposition `Δ` of `tconv V` in `TropProjTorus (d + 1)` (`1 ≤ d`), the
volume measures of `tconv V_i` are pairwise a.e.-disjoint and sum to `tropMeasure d (topTrunk
(tconv V))` (`= tropMeasure d (tconv V)`). -/
theorem tropMeasure_topTrunk_eq_sum {d : ℕ} (hd : 1 ≤ d)
    {V : Finset (TropProjTorus (d + 1))} {Δ : Finset (Finset (TropProjTorus (d + 1)))}
    (hΔ : IsSimplexTrunkDecomposition V Δ) :
    tropMeasure d (topTrunk (tconv V)) = ∑ V_i ∈ Δ, tropMeasure d (tconv V_i) := by
  have hU_eq : topTrunk (tconv V) = ⋃ V_i ∈ Δ, topTrunk (tconv V_i) :=
    topTrunk_eq_biUnion_of_isSimplexTrunkDecomposition hΔ
  have hdisj : (Δ : Set (Finset (TropProjTorus (d + 1)))).Pairwise
      (AEDisjoint (tropMeasure d) on fun V_i ↦ topTrunk (tconv V_i)) := by
    intro V_i hV_i V_j hV_j hne
    change tropMeasure d (topTrunk (tconv V_i) ∩ topTrunk (tconv V_j)) = 0
    have hsub_inter : topTrunk (tconv V_i) ∩ topTrunk (tconv V_j) ⊆ tconv V_i ∩ tconv V_j :=
      Set.inter_subset_inter (closure_minimal interior_subset (isClosed_tconv V_i))
        (closure_minimal interior_subset (isClosed_tconv V_j))
    have hdim : tropDim (tconv V_i ∩ tconv V_j) ≤ d - 1 := by
      have := hΔ.2.2.2 V_i hV_i V_j hV_j hne
      simpa using this
    exact measure_mono_null hsub_inter (tropMeasure_inter_tconv_eq_zero_of_tropDim_lt hd hdim)
  have hbi : tropMeasure d (⋃ V_i ∈ Δ, topTrunk (tconv V_i)) =
      ∑ V_i ∈ Δ, tropMeasure d (topTrunk (tconv V_i)) :=
    measure_biUnion_finset₀ hdisj fun _ _ ↦ (isClosed_closure : IsClosed _).nullMeasurableSet
  rw [hU_eq, hbi]
  refine Finset.sum_congr rfl fun V_i _ ↦ tropMeasure_topTrunk_eq_tconv V_i

/-- Exact Euclidean volume additivity over a simplex trunk decomposition `Δ`: `tropVol (topTrunk
(tconv V)) = ∑ V_i ∈ Δ, tropVol (tconv V_i)`. -/
theorem tropVol_topTrunk_eq_sum {d : ℕ} (hd : 1 ≤ d)
    {V : Finset (TropProjTorus (d + 1))} {Δ : Finset (Finset (TropProjTorus (d + 1)))}
    (hΔ : IsSimplexTrunkDecomposition V Δ) :
    tropVol (topTrunk (tconv V)) = ∑ V_i ∈ Δ, tropVol (tconv V_i) := by
  have hcl : IsClosed (topTrunk (tconv V)) := isClosed_closure
  rw [tropVol_eq_tropMeasure_real hcl.measurableSet, Measure.real_def,
    tropMeasure_topTrunk_eq_sum hd hΔ, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun V_i _ ↦ ?_
    rw [tropVol_eq_tropMeasure_real (isClosed_tconv V_i).measurableSet, Measure.real_def]
  · intro V_i _
    exact (tropMeasure_lt_top_of_isCompact (isCompact_tconv V_i)).ne

/-- Mixture probability measure: draw a simplex `V_i ∈ Δ`
with probability `tropMeasure d (tconv V_i) / tropMeasure d (topTrunk (tconv V))`, then sample
uniformly from `tconv V_i`. -/
noncomputable def simplexMixtureMeasure {d : ℕ}
    (V : Finset (TropProjTorus (d + 1))) (Δ : Finset (Finset (TropProjTorus (d + 1)))) :
    Measure (TropProjTorus (d + 1)) :=
  ∑ V_i ∈ Δ,
    (tropMeasure d (tconv V_i) / tropMeasure d (topTrunk (tconv V))) •
      uniformMeasureOn d (tconv V_i)

theorem simplexMixtureMeasure_def {d : ℕ}
    (V : Finset (TropProjTorus (d + 1))) (Δ : Finset (Finset (TropProjTorus (d + 1)))) :
    simplexMixtureMeasure V Δ =
      ∑ V_i ∈ Δ,
        (tropMeasure d (tconv V_i) / tropMeasure d (topTrunk (tconv V))) •
          uniformMeasureOn d (tconv V_i) := rfl

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

/-- Correctness of the uniform simplex mixture sampler: for any simplex
trunk decomposition `Δ` of `tconv V` in `TropProjTorus (d + 1)` (`1 ≤ d`) with
`0 < tropVol (topTrunk (tconv V))`, the mixture measure `simplexMixtureMeasure V Δ` equals the
exact uniform probability measure `uniformMeasureOn d (topTrunk (tconv V))`. -/
theorem simplexMixtureMeasure_eq_uniformOnTopTrunk {d : ℕ} (hd : 1 ≤ d)
    {V : Finset (TropProjTorus (d + 1))} {Δ : Finset (Finset (TropProjTorus (d + 1)))}
    (hΔ : IsSimplexTrunkDecomposition V Δ) (hpos : 0 < tropVol (topTrunk (tconv V))) :
    simplexMixtureMeasure V Δ = uniformMeasureOn d (topTrunk (tconv V)) := by
  have htr_cl : IsClosed (topTrunk (tconv V)) := isClosed_closure
  have htr_compact : IsCompact (topTrunk (tconv V)) :=
    (isCompact_tconv V).of_isClosed_subset htr_cl
      (closure_minimal interior_subset (isClosed_tconv V))
  have htr_fin : tropMeasure d (topTrunk (tconv V)) ≠ ⊤ :=
    (tropMeasure_lt_top_of_isCompact htr_compact).ne
  have htr_pos : tropMeasure d (topTrunk (tconv V)) ≠ 0 := by
    intro hz
    have hv : tropVol (topTrunk (tconv V)) = 0 := by
      rw [tropVol_eq_tropMeasure_real htr_cl.measurableSet, Measure.real_def, hz,
        ENNReal.toReal_zero]
    linarith
  ext E hE
  rw [simplexMixtureMeasure_def, finset_sum_measure_apply]
  have hterm : ∀ V_i ∈ Δ,
      ((tropMeasure d (tconv V_i) / tropMeasure d (topTrunk (tconv V))) •
        uniformMeasureOn d (tconv V_i)) E =
        (tropMeasure d (topTrunk (tconv V)))⁻¹ * tropMeasure d (tconv V_i ∩ E) := by
    intro V_i _
    rw [smul_apply, smul_eq_mul, uniformMeasureOn_def,
      ProbabilityTheory.cond_apply (isClosed_tconv V_i).measurableSet]
    rcases eq_or_ne (tropMeasure d (tconv V_i)) 0 with h0 | hne0
    · have hinter0 : tropMeasure d (tconv V_i ∩ E) = 0 :=
        measure_mono_null Set.inter_subset_left h0
      simp [h0, hinter0]
    · have hVi_fin : tropMeasure d (tconv V_i) ≠ ⊤ :=
        (tropMeasure_lt_top_of_isCompact (isCompact_tconv V_i)).ne
      rw [div_eq_mul_inv, mul_assoc,
        mul_left_comm (tropMeasure d (topTrunk (tconv V)))⁻¹ ((tropMeasure d (tconv V_i))⁻¹),
        ← mul_assoc (tropMeasure d (tconv V_i)), ENNReal.mul_inv_cancel hne0 hVi_fin, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hdisj : (Δ : Set (Finset (TropProjTorus (d + 1)))).Pairwise
      (AEDisjoint (tropMeasure d) on fun V_i ↦ tconv V_i ∩ E) := by
    intro V_i hV_i V_j hV_j hne
    change tropMeasure d ((tconv V_i ∩ E) ∩ (tconv V_j ∩ E)) = 0
    have hsub : (tconv V_i ∩ E) ∩ (tconv V_j ∩ E) ⊆ tconv V_i ∩ tconv V_j := by
      rintro x ⟨⟨hx₁, _⟩, ⟨hx₂, _⟩⟩; exact ⟨hx₁, hx₂⟩
    have hdim : tropDim (tconv V_i ∩ tconv V_j) ≤ d - 1 := by
      have := hΔ.2.2.2 V_i hV_i V_j hV_j hne
      simpa using this
    exact measure_mono_null hsub (tropMeasure_inter_tconv_eq_zero_of_tropDim_lt hd hdim)
  rw [← measure_biUnion_finset₀ hdisj fun V_i _ ↦
      ((isClosed_tconv V_i).measurableSet.inter hE).nullMeasurableSet]
  have h_top_ae :
      tropMeasure d (⋃ V_i ∈ Δ, (tconv V_i ∩ E)) = tropMeasure d (topTrunk (tconv V) ∩ E) := by
    have hsub₁ : topTrunk (tconv V) ∩ E ⊆ ⋃ V_i ∈ Δ, (tconv V_i ∩ E) := by
      rintro x ⟨hx_tr, hxE⟩
      obtain ⟨V_i, hV_i, hx_V_i⟩ := Set.mem_iUnion₂.mp (hΔ.2.1 hx_tr)
      exact Set.mem_iUnion₂.mpr ⟨V_i, hV_i, hx_V_i, hxE⟩
    have hsub₂ : (⋃ V_i ∈ Δ, (tconv V_i ∩ E)) \ (topTrunk (tconv V) ∩ E) ⊆
        tconv V \ topTrunk (tconv V) := by
      rintro x ⟨hx_U, hx_n⟩
      obtain ⟨V_i, hV_i, hx_V_i, hxE⟩ := Set.mem_iUnion₂.mp hx_U
      refine ⟨hΔ.2.2.1 (Set.mem_iUnion₂.mpr ⟨V_i, hV_i, hx_V_i⟩), fun hx_tr ↦
        hx_n ⟨hx_tr, hxE⟩⟩
    have hdiff_null : tropMeasure d (tconv V \ topTrunk (tconv V)) = 0 := by
      have hsub_top : topTrunk (tconv V) ⊆ tconv V :=
        closure_minimal interior_subset (isClosed_tconv V)
      have hV_fin : tropMeasure d (tconv V) ≠ ⊤ :=
        (tropMeasure_lt_top_of_isCompact (isCompact_tconv V)).ne
      rw [measure_sdiff hsub_top htr_cl.nullMeasurableSet
        (ne_of_lt (lt_of_le_of_lt (measure_mono hsub_top) hV_fin.lt_top)),
        tropMeasure_topTrunk_eq_tconv, tsub_self]
    have hnull_sdiff :
        tropMeasure d ((⋃ V_i ∈ Δ, (tconv V_i ∩ E)) \ (topTrunk (tconv V) ∩ E)) = 0 :=
      measure_mono_null hsub₂ hdiff_null
    apply le_antisymm
    · calc tropMeasure d (⋃ V_i ∈ Δ, (tconv V_i ∩ E))
          ≤ tropMeasure d ((topTrunk (tconv V) ∩ E) ∪
              ((⋃ V_i ∈ Δ, (tconv V_i ∩ E)) \ (topTrunk (tconv V) ∩ E))) :=
            measure_mono fun x hx ↦ by
              by_cases hx' : x ∈ topTrunk (tconv V) ∩ E
              · exact Or.inl hx'
              · exact Or.inr ⟨hx, hx'⟩
        _ ≤ tropMeasure d (topTrunk (tconv V) ∩ E) +
              tropMeasure d ((⋃ V_i ∈ Δ, (tconv V_i ∩ E)) \ (topTrunk (tconv V) ∩ E)) :=
            measure_union_le _ _
        _ = tropMeasure d (topTrunk (tconv V) ∩ E) := by rw [hnull_sdiff, add_zero]
    · exact measure_mono hsub₁
  rw [h_top_ae, uniformMeasureOn_def, ProbabilityTheory.cond_apply htr_cl.measurableSet]

end Papers.arxiv_2303_02539
