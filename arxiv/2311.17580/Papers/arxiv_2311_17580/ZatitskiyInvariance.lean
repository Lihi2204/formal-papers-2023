module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/


public import PaperLib.Dynamics.Ergodic.AmenableDecomposition
public import Papers.arxiv_2311_17580.GeneratingSemimetric

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Zatitskiy's Invariance Theorem for Scaling Entropy

This module proves Zatitskiy's invariance theorem for Vershik's scaling entropy of
probability-measure-preserving actions of countable amenable groups along discrete Følner
sequences: any two summable, admissible, generating semimetrics on a standard Borel probability
space yield asymptotically equivalent scaling entropy functions $\Phi_\rho \asymp \Phi_\omega$.

## Main declarations

- `MeasureTheory.avg_translate_min_one_le_groupAvgSemimetric`: Følner boundary estimate comparing
  translated bounded semimetric averages against `groupAvgSemimetric`.
- `MeasureTheory.scalingDominates_scalingEntropyFun`: one-sided asymptotic dominance
  $\Phi_\rho \precsim \Phi_\omega$ from any summable admissible semimetric $\rho$ to any
  admissible generating semimetric $\omega$ along a discrete Følner sequence.
- `MeasureTheory.scalingEquiv_scalingEntropyFun`: Zatitskiy's invariance theorem establishing
  $\Phi_\rho \asymp \Phi_\omega$ for any two summable admissible generating semimetrics.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 1.1 (lines 228–230):
  - Theorem 4: `MeasureTheory.scalingDominates_scalingEntropyFun`,
    `MeasureTheory.scalingEquiv_scalingEntropyFun`.

## Formalization Notes

None.
-/

public section

open Set Filter Function MeasureTheory
open scoped ENNReal Pointwise Topology symmDiff

namespace Papers.arxiv_2311_17580

section Invariance

/-- Extracting a countable separating family of `ω`-translates on a full-measure measurable subset
`S' ⊆ X`: `∃ S' D`, `S'` full measure, `D` countable, and distinct `x, y ∈ S'` are separated by
`ω (g • x) (g • d) ≠ ω (g • y) (g • d)` for some `g : G` and `d ∈ D`. -/
private lemma exists_countable_separating_translates_of_admissible_generating
    {G X : Type*} [Group G] [Countable G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X)
    [SMulInvariantMeasure G X μ] {ω : X → X → ℝ}
    (hadm : IsAdmissibleSemimetric μ ω) (hgen : IsGeneratingSemimetric G μ ω) :
    ∃ (S' : Set X) (D : Set X), MeasurableSet S' ∧ μ S'ᶜ = 0 ∧ D.Countable ∧
      ∀ x ∈ S', ∀ y ∈ S', x ≠ y → ∃ (g : G), ∃ d ∈ D, ω (g • x) (g • d) ≠ ω (g • y) (g • d) := by
  obtain ⟨hω_meas, S, hS_meas, hS_compl, hS_sep⟩ := isGeneratingSemimetric_iff.mp hgen
  have hadm_g : ∀ g : G, IsAdmissibleSemimetric μ (fun x y ↦ ω (g • x) (g • y)) :=
    fun g ↦ hadm.comp_smul g
  have hcov_pair : ∀ (g : G) (m : ℕ), ∃ (k : ℕ) (X₀ : Set X) (P : Fin k → Set X),
      MeasurableSet X₀ ∧ (∀ i, MeasurableSet (P i)) ∧ X₀ ∪ (⋃ i, P i) = Set.univ ∧
      μ X₀ < ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) ∧
      ∀ i, semimetricDiam (fun x y ↦ ω (g • x) (g • y)) (P i) <
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := fun g m ↦ by
    obtain ⟨k, hcov⟩ := (hadm_g g).exists_isEpsEntropyCover
      (by positivity : (0 : ℝ) < (1 / 2) ^ (m + 1))
    obtain ⟨_, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp hcov
    exact ⟨k, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩
  choose k X₀ P hX₀ hP huniv hμX₀ hdiam using hcov_pair
  let good : G → ℕ → Set X := fun g m ↦
    S ∩ ⋃ (i : Fin (k g m)) (_ : (P g m i ∩ S).Nonempty), (P g m i ∩ S)
  have hgood_meas : ∀ g m, MeasurableSet (good g m) := fun g m ↦
    hS_meas.inter (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      (hP g m i).inter hS_meas)
  have hgood_compl : ∀ g m, μ (good g m)ᶜ < ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := fun g m ↦ by
    have hsub : (good g m)ᶜ ⊆ Sᶜ ∪ X₀ g m := by
      intro x hx
      by_cases hxS : x ∈ S
      · right
        by_contra hx0
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp
          ((huniv g m ▸ Set.mem_univ x : x ∈ X₀ g m ∪ ⋃ i, P g m i).resolve_left hx0)
        exact hx ⟨hxS, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨x, hxi, hxS⟩, hxi, hxS⟩⟩⟩
      · exact Or.inl hxS
    exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
      (by simpa [hS_compl] using hμX₀ g m))
  let U : G → Set X := fun g ↦ ⋂ N : ℕ, ⋃ m ≥ N, good g m
  have hU_meas : ∀ g, MeasurableSet (U g) := fun g ↦
    MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun _ ↦ hgood_meas g m
  have hU_compl : ∀ g, μ (U g)ᶜ = 0 := fun g ↦ by
    have hcomp : (U g)ᶜ = ⋃ N : ℕ, ⋂ m ≥ N, (good g m)ᶜ := by
      ext x; simp [U]
    rw [hcomp]
    refine measure_iUnion_null fun N ↦ le_antisymm ?_ zero_le
    refine ge_of_tendsto'
      (by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1))) fun M ↦ ?_
    refine (measure_mono (Set.iInter₂_subset (N + M) le_self_add)).trans ?_
    refine (hgood_compl g (N + M)).le.trans (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp; omega)
  let S' : Set X := S ∩ ⋂ g : G, U g
  have hS'_meas : MeasurableSet S' := hS_meas.inter (MeasurableSet.iInter fun g ↦ hU_meas g)
  have hS'_compl : μ S'ᶜ = 0 := by
    have hcomp : S'ᶜ = Sᶜ ∪ ⋃ g : G, (U g)ᶜ := by simp [S', Set.compl_iInter]
    exact hcomp ▸ measure_union_null hS_compl (measure_iUnion_null hU_compl)
  let pick : ∀ (g : G) (m : ℕ) (i : Fin (k g m)), Set X := fun g m i ↦ by
    classical exact if hne : (P g m i ∩ S).Nonempty then {hne.some} else ∅
  let D : Set X := ⋃ (g : G) (m : ℕ) (i : Fin (k g m)), pick g m i
  have hD_count : D.Countable :=
    Set.countable_iUnion fun g ↦ Set.countable_iUnion fun m ↦ Set.countable_iUnion fun i ↦ by
      classical
      dsimp only [pick]; split_ifs
      · exact Set.countable_singleton _
      · exact Set.countable_empty
  refine ⟨S', D, hS'_meas, hS'_compl, hD_count, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨g, hg⟩ := hS_sep x hx.1 y hy.1 hxy
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < ω (g • x) (g • y) / 2 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (by positivity)) |>.exists
  have hxU : x ∈ ⋃ n ≥ m, good g n := Set.mem_iInter.mp (Set.mem_iInter.mp hx.2 g) m
  rcases Set.mem_iUnion₂.mp hxU with ⟨n, hmn, hxn⟩
  rcases Set.mem_iUnion₂.mp hxn.2 with ⟨i, hne, hxi⟩
  let d : X := hne.some
  have hd_mem : d ∈ D := by
    classical
    refine Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i, ?_⟩⟩⟩
    dsimp only [pick]
    rw [dite_eq_left hne]
    rfl
  have hd_in : d ∈ P g n i ∩ S := hne.some_mem
  have hxd : ω (g • x) (g • d) < (1 / 2 : ℝ) ^ (n + 1) :=
    lt_of_semimetricDiam_lt_ofReal (hdiam g n i) hxi.1 hd_in.1
  have hle_n : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hmn 1)
  have hlt_half : ω (g • x) (g • d) < ω (g • x) (g • y) / 2 := hxd.trans (hle_n.trans_lt hm)
  have hyd : ω (g • x) (g • y) ≤ ω (g • x) (g • d) + ω (g • d) (g • y) :=
    hω_meas.triangle (g • x) (g • d) (g • y)
  have hsymm : ω (g • d) (g • y) = ω (g • y) (g • d) := hω_meas.symm _ _
  exact ⟨g, d, hd_mem, ne_of_lt (by linarith)⟩

/-- Countably many measurable real-valued functions on a finite measure space share a dense
countable set of thresholds `q : ℕ → ℝ` avoiding all point masses `μ {x | f i x = r} > 0`. -/
private lemma exists_seq_atomless_dense_thresholds {X ι : Type*} [MeasurableSpace X]
    [Countable ι] (μ : Measure X) [IsFiniteMeasure μ] (f : ι → X → ℝ)
    (hf : ∀ i, Measurable (f i)) :
    ∃ (Q : Set ℝ), Q.Countable ∧
      (∀ (a b : ℚ), a < b → ∃ q ∈ Q, (a : ℝ) < q ∧ q < (b : ℝ)) ∧
      ∀ (i : ι) (q : ℝ), q ∈ Q → μ {x : X | f i x = q} = 0 := by
  classical
  let atoms : ι → Set ℝ := fun i ↦ {r : ℝ | μ {x : X | f i x = r} ≠ 0}
  have hatoms_count : ∀ i, (atoms i).Countable := fun i ↦ by
    have hsub :
        atoms i ⊆ ⋃ n : ℕ, {r : ℝ | (1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞) ≤ μ {x : X | f i x = r}} := by
      intro r hr
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simpa [one_div] using hn.le.trans' (by gcongr; norm_cast; omega)
    refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
    have hfin : {r : ℝ | (1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞) ≤ μ {x : X | f i x = r}}.Finite := by
      by_contra hinf
      obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf
        (Nat.ceil ((μ Set.univ).toReal * (n + 1)) + 1)
      have hdisj : PairwiseDisjoint (s : Set ℝ) (fun r ↦ f i ⁻¹' {r}) := by
        intro r₁ _ r₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x hx₁ hx₂
        exact hne (hx₁.symm.trans hx₂)
      have hsum_le : ∑ r ∈ s, μ (f i ⁻¹' {r}) ≤ μ Set.univ := by
        rw [← measure_biUnion_finset hdisj (fun r _ ↦ (hf i) (measurableSet_singleton r))]
        exact measure_mono (Set.subset_univ _)
      have hsum_ge :
          (s.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) ≤ ∑ r ∈ s, μ (f i ⁻¹' {r}) := by
        have hterm : ∀ r ∈ s, (1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞) ≤ μ (f i ⁻¹' {r}) := fun r hr ↦ hs_sub hr
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      have hreal : (s.card : ℝ) ≤ (μ Set.univ).toReal * ((n : ℝ) + 1) := by
        have h1 :
            ((s.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞))).toReal ≤ (μ Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (hsum_ge.trans hsum_le)
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, one_div, ENNReal.toReal_inv,
          ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp
          (by simpa [div_eq_mul_inv] using h1)
      have hceil : ((μ Set.univ).toReal * ((n : ℝ) + 1)) < s.card := by
        calc (μ Set.univ).toReal * ((n : ℝ) + 1)
          _ ≤ Nat.ceil ((μ Set.univ).toReal * ((n : ℝ) + 1)) := Nat.le_ceil _
          _ < (Nat.ceil ((μ Set.univ).toReal * ((n : ℝ) + 1)) + 1 : ℕ) := by
            exact_mod_cast Nat.lt_succ_self _
          _ = s.card := by exact_mod_cast hs_card.symm
      linarith
    exact hfin.countable
  let allAtoms : Set ℝ := ⋃ i : ι, atoms i
  have hall_count : allAtoms.Countable := Set.countable_iUnion hatoms_count
  have hex_q : ∀ p : {p : ℚ × ℚ // p.1 < p.2},
      ∃ q : ℝ, (p.1.1 : ℝ) < q ∧ q < (p.1.2 : ℝ) ∧ q ∉ allAtoms := fun p ↦ by
    have hlt : (p.1.1 : ℝ) < (p.1.2 : ℝ) := Rat.cast_lt.mpr p.2
    have hnot : ¬ (Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) ⊆ allAtoms) := fun hsub ↦
      (Cardinal.Real.Ioo_countable_iff.mp (hall_count.mono hsub)).not_gt hlt
    obtain ⟨q, hqI, hqA⟩ := Set.not_subset.mp hnot
    exact ⟨q, hqI.1, hqI.2, hqA⟩
  choose q hq_lo hq_hi hq_not using hex_q
  refine ⟨Set.range q, Set.countable_range q, fun a b hab ↦ ?_, fun i r hr ↦ ?_⟩
  · exact ⟨q ⟨(a, b), hab⟩, ⟨⟨(a, b), hab⟩, rfl⟩, hq_lo ⟨(a, b), hab⟩, hq_hi ⟨(a, b), hab⟩⟩
  · rcases hr with ⟨p, rfl⟩
    by_contra hne
    exact hq_not p (Set.mem_iUnion.mpr ⟨i, hne⟩)

/-- Approximation of any measurable set `E ⊆ X` in `L¹(μ)` by a finite Boolean combination of
atomless `ω`-balls `{x | ω (g • x) (g • d) < r}` whose boundaries have thin shells of tiny
measure. -/
private lemma exists_fin_ball_approx_of_admissible_generating
    {G X : Type*} [Group G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] {ω : X → X → ℝ}
    (hadm : IsAdmissibleSemimetric μ ω) (hgen : IsGeneratingSemimetric G μ ω)
    (E : Set X) (hE : MeasurableSet E) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (g : Fin n → G) (d : Fin n → X) (r : Fin n → ℝ) (γ : ℝ)
      (P : Finset (Fin n → Bool)),
      0 < γ ∧
      let U : Set X := ⋃ i : Fin n, {x : X | |ω (g i • x) (g i • d i) - r i| < γ}
      let B : Fin n → Set X := fun i ↦ {x : X | ω (g i • x) (g i • d i) < r i}
      let A : Set X := ⋃ b ∈ P, ⋂ i : Fin n, if b i then B i else (B i)ᶜ
      MeasurableSet U ∧ μ U < ENNReal.ofReal η ∧
      MeasurableSet A ∧ μ (A ∆ E) < ENNReal.ofReal η := by
  classical
  have hω_meas := hadm.isMeasurableSemimetric
  obtain ⟨S', D, hS'_meas, hS'_compl, hD_count, hsep⟩ :=
    exists_countable_separating_translates_of_admissible_generating μ hadm hgen
  have : Countable D := hD_count.to_subtype
  have : StandardBorelSpace S' := hS'_meas.standardBorel
  let I := G × D
  have : Countable I := inferInstance
  let f : I → X → ℝ := fun p x ↦ ω (p.1 • x) (p.1 • p.2.1)
  have hf_meas : ∀ p : I, Measurable (f p) := fun p ↦
    (hω_meas.measurable_left (p.1 • p.2.1)).comp (measurable_const_smul p.1)
  obtain ⟨Q, hQ_count, hQ_dense, hQ_atomless⟩ := exists_seq_atomless_dense_thresholds μ f hf_meas
  let φ : S' → (I → ℝ) := fun x p ↦ f p x.1
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun p ↦ (hf_meas p).comp measurable_subtype_coe
  have hφ_inj : Injective φ := fun x y hxy ↦ by
    apply Subtype.ext
    by_contra hne
    obtain ⟨g, d, hd, hneq⟩ := hsep x.1 x.2 y.1 y.2 hne
    exact hneq (congrFun hxy (g, ⟨d, hd⟩))
  have hφ_emb : MeasurableEmbedding φ := hφ_meas.measurableEmbedding hφ_inj
  let 𝒞 : Set (Set S') :=
    {u : Set S' | ∃ (p : I) (r : ℝ), r ∈ Q ∧ u = {x : S' | f p x.1 < r}}
  let 𝒜 : Set (Set S') := generateSetAlgebra 𝒞
  have h𝒜_alg : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_ring : IsSetRing 𝒜 := h𝒜_alg.isSetRing
  have hσ_gen : (inferInstance : MeasurableSpace S') = MeasurableSpace.generateFrom 𝒜 := by
    rw [generateFrom_generateSetAlgebra_eq]
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · intro u hu
      have hu_im : MeasurableSet (φ '' u) := hφ_emb.measurableSet_image.mpr hu
      have hpre : u = φ ⁻¹' (φ '' u) := (hφ_inj.preimage_image u).symm
      rw [hpre]
      have hpi_le : MeasurableSpace.pi ≤
          MeasurableSpace.generateFrom
            {B : Set (I → ℝ) | ∃ (p : I) (r : ℝ), r ∈ Q ∧ B = {y : I → ℝ | y p < r}} := by
        refine iSup_le fun p ↦ ?_
        have hreal : (inferInstance : MeasurableSpace ℝ) =
            MeasurableSpace.generateFrom (⋃ r ∈ Q, {Set.Iio r}) := by
          rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio]
          refine le_antisymm (MeasurableSpace.generateFrom_le ?_)
            (MeasurableSpace.generateFrom_le ?_)
          · rintro _ ⟨a, rfl⟩
            have hex_n : ∀ n : ℕ, ∃ r ∈ Q, a - 1 / ((n : ℝ) + 1) < r ∧ r < a := fun n ↦ by
              obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ :=
                exists_rat_btwn (show a - 1 / ((n : ℝ) + 1) < a by
                  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
              obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn hq₁_hi
              obtain ⟨r, hrQ, hr1, hr2⟩ := hQ_dense q₁ q₂ (Rat.cast_lt.mp hq₂_lo)
              exact ⟨r, hrQ, hq₁_lo.trans hr1, hr2.trans hq₂_hi⟩
            choose seq hseqQ hseq_lo hseq_hi using hex_n
            have hIio_eq : Set.Iio a = ⋃ n : ℕ, Set.Iio (seq n) := by
              ext y; simp only [Set.mem_Iio, Set.mem_iUnion]
              refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (hseq_hi n)⟩
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
              exact ⟨n, by linarith [hseq_lo n]⟩
            rw [hIio_eq]
            refine MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom ?_
            exact Set.mem_iUnion.mpr ⟨seq n, Set.mem_iUnion.mpr ⟨hseqQ n, rfl⟩⟩
          · rintro _ ⟨u, ⟨r, rfl⟩, hu⟩
            rcases Set.mem_iUnion.mp hu with ⟨hrQ, hu_eq⟩
            subst hu_eq
            exact MeasurableSpace.measurableSet_generateFrom ⟨r, rfl⟩
        change MeasurableSpace.comap (fun y : I → ℝ ↦ y p) (inferInstance : MeasurableSpace ℝ) ≤ _
        rw [hreal, MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_mono ?_
        rintro _ ⟨u, hu, rfl⟩
        rcases Set.mem_iUnion.mp hu with ⟨r, hu2⟩
        rcases Set.mem_iUnion.mp hu2 with ⟨hrQ, hu_eq⟩
        rw [Set.mem_singleton_iff] at hu_eq
        subst hu_eq
        exact ⟨p, r, hrQ, rfl⟩
      have hu_pi : MeasurableSet[MeasurableSpace.generateFrom
          {B : Set (I → ℝ) | ∃ (p : I) (r : ℝ), r ∈ Q ∧ B = {y : I → ℝ | y p < r}}] (φ '' u) :=
        hpi_le _ hu_im
      have hcomap_eq :
          (MeasurableSpace.generateFrom
            {B : Set (I → ℝ) | ∃ (p : I) (r : ℝ), r ∈ Q ∧ B = {y : I → ℝ | y p < r}}).comap φ =
          MeasurableSpace.generateFrom 𝒞 := by
        rw [MeasurableSpace.comap_generateFrom]
        congr 1; ext s
        simp only [𝒞, φ, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨p, r, hrQ, rfl⟩, rfl⟩; exact ⟨p, r, hrQ, rfl⟩
        · rintro ⟨p, r, hrQ, rfl⟩; exact ⟨{y : I → ℝ | y p < r}, ⟨p, r, hrQ, rfl⟩, rfl⟩
      rw [← hcomap_eq]
      exact ⟨φ '' u, hu_pi, rfl⟩
    · rintro u ⟨p, r, _, rfl⟩
      exact ((hf_meas p).comp measurable_subtype_coe) measurableSet_Iio
  let ν : Measure S' := μ.comap Subtype.val
  have : IsFiniteMeasure ν := by
    constructor
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe hS'_meas).measurableSet_image.mpr hs) _
      MeasurableSet.univ]
    exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ Set.univ)
  have hcov_univ : ∃ D₀ : Set (Set S'), D₀.Countable ∧ D₀ ⊆ 𝒜 ∧ ν (⋃₀ D₀)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr h𝒜_alg.univ_mem, ?_⟩
    simp
  have hE' : MeasurableSet (Subtype.val ⁻¹' E : Set S') := measurable_subtype_coe hE
  obtain ⟨t, ht𝒜, ht_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜_ring hcov_univ
    hσ_gen hE' (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨Aset, hAset_fin, hmem_fin, hmem_C, ht_eq⟩ := mem_generateSetAlgebra_elim ht𝒜
  have hbase_fin : ∃ L : Finset (I × Q),
      ∀ a ∈ Aset, ∀ s ∈ a,
        ∃ (e : L) (b : Bool),
          s = if b then {x : S' | f e.1.1 x.1 < e.1.2.1}
              else {x : S' | f e.1.1 x.1 < e.1.2.1}ᶜ := by
    have hstep : ∀ a ∈ Aset, ∀ s ∈ a, ∃ (p : I) (r : Q) (b : Bool),
        s = if b then {x : S' | f p x.1 < r.1} else {x : S' | f p x.1 < r.1}ᶜ := by
      intro a ha s hs
      rcases hmem_C a ha s hs with ⟨p, r, hrQ, hs_eq⟩ | ⟨p, r, hrQ, hsc_eq⟩
      · exact ⟨p, ⟨r, hrQ⟩, true, by simp [hs_eq]⟩
      · refine ⟨p, ⟨r, hrQ⟩, false, ?_⟩
        rw [← compl_compl s, hsc_eq]
        simp
    let pick_set : (a : Set (Set S')) → (s : Set S') → Set (I × Q) := fun a s ↦
      if h : a ∈ Aset ∧ s ∈ a then
        let prb := Classical.choose (hstep a h.1 s h.2)
        let r := Classical.choose (Classical.choose_spec (hstep a h.1 s h.2))
        {(prb, r)}
      else ∅
    have hL_fin : (⋃ a ∈ Aset, ⋃ s ∈ a, pick_set a s).Finite :=
      hAset_fin.biUnion fun a ha ↦ (hmem_fin a ha).biUnion fun s hs ↦ by
        dsimp only [pick_set]; simp [ha, hs]
    refine ⟨hL_fin.toFinset, fun a ha s hs ↦ ?_⟩
    let ex := hstep a ha s hs
    let p := Classical.choose ex
    let r := Classical.choose (Classical.choose_spec ex)
    let b := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))
    have hmem_L : (p, r) ∈ hL_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine Set.mem_biUnion ha (Set.mem_biUnion hs ?_)
      dsimp only [pick_set]
      simp [ha, hs, p, r]
    exact ⟨⟨(p, r), hmem_L⟩, b, hspec⟩
  obtain ⟨L, hL⟩ := hbase_fin
  let n : ℕ := L.card
  let ev : Fin n ≃ L := L.equivFin.symm
  let g : Fin n → G := fun i ↦ (ev i).1.1.1
  let d : Fin n → X := fun i ↦ (ev i).1.1.2.1
  let r : Fin n → ℝ := fun i ↦ (ev i).1.2.1
  let B : Fin n → Set X := fun i ↦ {x : X | ω (g i • x) (g i • d i) < r i}
  let atomSet : (Fin n → Bool) → Set X := fun c ↦ ⋂ i : Fin n, if c i then B i else (B i)ᶜ
  have hatom_eq_pre : ∀ c : Fin n → Bool,
      Subtype.val ⁻¹' (atomSet c) =
        ⋂ i : Fin n, if c i then {x : S' | f (ev i).1.1 x.1 < r i}
          else {x : S' | f (ev i).1.1 x.1 < r i}ᶜ := fun c ↦ by
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter, atomSet]
    refine forall_congr' fun i ↦ ?_
    cases c i <;> rfl
  have hcover_S' : ∀ x : S', ∃! c : Fin n → Bool, x.1 ∈ atomSet c := fun x ↦ by
    let cx : Fin n → Bool := fun i ↦ decide (x.1 ∈ B i)
    refine ⟨cx, ?_, fun c' hc' ↦ ?_⟩
    · refine Set.mem_iInter.mpr fun i ↦ ?_
      dsimp only [cx]
      split_ifs with h
      · exact of_decide_eq_true h
      · exact fun hmem ↦ h (decide_eq_true hmem)
    · ext i
      have hmem := Set.mem_iInter.mp hc' i
      dsimp only [cx]
      cases hc'i : c' i
      · simp only [hc'i, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hmem
        simp [hmem]
      · simp only [hc'i, ↓reduceIte] at hmem
        simp [hmem]
  have hsub_t : ∃ P : Finset (Fin n → Bool),
      t = Subtype.val ⁻¹' (⋃ b ∈ P, atomSet b) := by
    let P : Finset (Fin n → Bool) := Finset.univ.filter fun b ↦
      ∃ x : S', x ∈ t ∧ x.1 ∈ atomSet b
    refine ⟨P, ?_⟩
    have ht_atom : ∀ a ∈ Aset, ∀ s ∈ a, ∃ (i : Fin n) (b₀ : Bool),
        s = if b₀ then {x : S' | f (ev i).1.1 x.1 < r i}
            else {x : S' | f (ev i).1.1 x.1 < r i}ᶜ := by
      intro a ha s hs
      obtain ⟨e, b₀, heq⟩ := hL a ha s hs
      exact ⟨ev.symm e, b₀, by simpa [ev.apply_symm_apply, r] using heq⟩
    have ht_mem_of_same : ∀ (x y : S'), (∀ i : Fin n, (x.1 ∈ B i ↔ y.1 ∈ B i)) →
        (x ∈ t ↔ y ∈ t) := fun x y hsame ↦ by
      rw [ht_eq]
      simp only [Set.mem_iUnion, Set.mem_iInter]
      refine exists_congr fun a ↦ exists_congr fun ha ↦ forall₂_congr fun s hs ↦ ?_
      obtain ⟨i, b₀, rfl⟩ := ht_atom a ha s hs
      cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq]
      · exact not_congr (hsame i)
      · exact hsame i
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      P]
    constructor
    · intro hx
      obtain ⟨c, hxc, _⟩ := hcover_S' x
      exact ⟨c, ⟨x, hx, hxc⟩, hxc⟩
    · rintro ⟨c, ⟨y, hy, hyc⟩, hxc⟩
      have hsame : ∀ i : Fin n, (y.1 ∈ B i ↔ x.1 ∈ B i) := fun i ↦ by
        have hyi := Set.mem_iInter.mp hyc i
        have hxi := Set.mem_iInter.mp hxc i
        cases hci : c i <;>
          simp only [hci, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hyi hxi
        · exact ⟨fun h ↦ False.elim (hyi h), fun h ↦ False.elim (hxi h)⟩
        · exact ⟨fun _ ↦ hxi, fun _ ↦ hyi⟩
      exact (ht_mem_of_same y x hsame).mp hy
  obtain ⟨P, htP⟩ := hsub_t
  let A : Set X := ⋃ b ∈ P, atomSet b
  have hB_meas : ∀ i : Fin n, MeasurableSet (B i) := fun i ↦
    (hf_meas (ev i).1.1) measurableSet_Iio
  have hA_meas : MeasurableSet A :=
    Finset.measurableSet_biUnion P fun b _ ↦ MeasurableSet.iInter fun i ↦ by
      cases b i <;> [exact (hB_meas i).compl; exact hB_meas i]
  have hμAE : μ (A ∆ E) < ENNReal.ofReal η := by
    have hS'_sub : A ∆ E ⊆ S'ᶜ ∪ Subtype.val '' (t ∆ (Subtype.val ⁻¹' E)) := by
      intro x hx
      by_cases hxS' : x ∈ S'
      · right
        refine ⟨⟨x, hxS'⟩, ?_, rfl⟩
        rw [htP]
        simpa [Set.mem_symmDiff, A] using hx
      · exact Or.inl hxS'
    have hν_eq : ν (t ∆ (Subtype.val ⁻¹' E)) = μ (Subtype.val '' (t ∆ (Subtype.val ⁻¹' E))) := by
      have hm : MeasurableSet (t ∆ (Subtype.val ⁻¹' E)) := by
        rw [htP]
        exact (measurable_subtype_coe hA_meas).symmDiff hE'
      rw [Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun s hs ↦ (MeasurableEmbedding.subtype_coe hS'_meas).measurableSet_image.mpr hs) _ hm]
    calc μ (A ∆ E) ≤ μ (S'ᶜ ∪ Subtype.val '' (t ∆ (Subtype.val ⁻¹' E))) := measure_mono hS'_sub
      _ ≤ μ S'ᶜ + μ (Subtype.val '' (t ∆ (Subtype.val ⁻¹' E))) := measure_union_le _ _
      _ = ν (t ∆ (Subtype.val ⁻¹' E)) := by simp [hS'_compl, hν_eq]
      _ < ENNReal.ofReal η := ht_lt
  have hshell_zero : ∀ i : Fin n, μ {x : X | |ω (g i • x) (g i • d i) - r i| = 0} = 0 := fun i ↦ by
    have heq : {x : X | |ω (g i • x) (g i • d i) - r i| = 0} =
        {x : X | f (ev i).1.1 x = (ev i).1.2.1} := by
      ext x; simp [abs_eq_zero, sub_eq_zero, f, g, d, r]
    rw [heq]
    exact hQ_atomless (ev i).1.1 (ev i).1.2.1 (ev i).1.2.2
  have hshell_tendsto : Tendsto
      (fun m : ℕ ↦ μ (⋃ i : Fin n, {x : X | |ω (g i • x) (g i • d i) - r i| < 1 / ((m : ℝ) + 1)}))
      atTop (𝓝 0) := by
    have hle_sum : ∀ m : ℕ,
        μ (⋃ i : Fin n, {x : X | |ω (g i • x) (g i • d i) - r i| < 1 / ((m : ℝ) + 1)}) ≤
          ∑ i : Fin n, μ {x : X | |ω (g i • x) (g i • d i) - r i| < 1 / ((m : ℝ) + 1)} :=
      fun m ↦ measure_iUnion_fintype_le μ _
    have hlim_i : ∀ i : Fin n, Tendsto
        (fun m : ℕ ↦ μ {x : X | |ω (g i • x) (g i • d i) - r i| < 1 / ((m : ℝ) + 1)})
        atTop (𝓝 0) := fun i ↦ by
      let S_m : ℕ → Set X := fun m ↦ {x : X | |ω (g i • x) (g i • d i) - r i| < 1 / ((m : ℝ) + 1)}
      have hS_meas : ∀ m, MeasurableSet (S_m m) := fun m ↦
        (continuous_abs.measurable.comp (((hf_meas (ev i).1.1).sub measurable_const)))
          measurableSet_Iio
      have hS_anti : Antitone S_m := fun m₁ m₂ hm x hx ↦ by
        have hle : (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        exact hx.trans_le hle
      have hS_inter : (⋂ m : ℕ, S_m m) = {x : X | |ω (g i • x) (g i • d i) - r i| = 0} := by
        ext x
        simp only [S_m, Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨fun hx ↦ le_antisymm ?_ (abs_nonneg _), fun h m ↦ ?_⟩
        · by_contra hgt
          push Not at hgt
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hgt
          linarith [hx m]
        · rw [h]; positivity
      rw [← hshell_zero i, ← hS_inter]
      exact tendsto_measure_iInter_atTop (fun m ↦ (hS_meas m).nullMeasurableSet) hS_anti
        ⟨0, measure_ne_top μ _⟩
    have hsum_tendsto : Tendsto
        (fun m : ℕ ↦ ∑ i : Fin n, μ {x : X | |ω (g i • x) (g i • d i) - r i| < 1 / ((m : ℝ) + 1)})
        atTop (𝓝 0) := by
      have hsum_gen : ∀ s : Finset (Fin n), Tendsto
          (fun m : ℕ ↦ ∑ i ∈ s, μ {x : X | |ω (g i • x) (g i • d i) - r i| < 1 / ((m : ℝ) + 1)})
          atTop (𝓝 0) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih => simpa [Finset.sum_insert ha] using (hlim_i a).add ih
      exact hsum_gen Finset.univ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
      (fun _ ↦ zero_le) hle_sum
  obtain ⟨m, hm⟩ := (hshell_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  let γ : ℝ := 1 / ((m : ℝ) + 1)
  have hγ : 0 < γ := by positivity
  let U : Set X := ⋃ i : Fin n, {x : X | |ω (g i • x) (g i • d i) - r i| < γ}
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun i ↦
    (continuous_abs.measurable.comp ((hf_meas (ev i).1.1).sub measurable_const)) measurableSet_Iio
  exact ⟨n, g, d, r, γ, P, hγ, hU_meas, hm, hA_meas, hμAE⟩

/-- Approximating a finite measurable disjoint cover `{P_0, ..., P_{k-1}}` by a finite `ω`-ball
partition `ξ : X → Fin m` whose boundary shell `U` and symmetric-difference error `Ebad` each have
measure `< η`. -/
private lemma exists_cutSemimetric_approx_of_admissible_generating
    {G X : Type*} [Group G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] {ω : X → X → ℝ}
    (hadm : IsAdmissibleSemimetric μ ω) (hgen : IsGeneratingSemimetric G μ ω)
    {k : ℕ} (P : Fin k → Set X) (hP : ∀ j, MeasurableSet (P j))
    (hP_disj : Pairwise (Disjoint on P)) {η : ℝ} (hη : 0 < η) :
    ∃ (K : Finset G) (γ : ℝ) (U Ebad : Set X) (m : ℕ) (ξ : X → Fin m),
      0 < γ ∧ MeasurableSet U ∧ μ U < ENNReal.ofReal η ∧
      MeasurableSet Ebad ∧ μ Ebad < ENNReal.ofReal η ∧
      Measurable ξ ∧
      (∀ x y j, x ∉ Ebad → y ∉ Ebad → x ∈ P j → y ∉ P j → ξ x ≠ ξ y) ∧
      (∀ x y, x ∉ U → y ∉ U → (∀ h ∈ K, ω (h • x) (h • y) < γ) → ξ x = ξ y) := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨∅, 1, ∅, ∅, 1, fun _ ↦ 0, zero_lt_one, MeasurableSet.empty,
      by simpa using ENNReal.ofReal_pos.mpr hη, MeasurableSet.empty,
      by simpa using ENNReal.ofReal_pos.mpr hη, measurable_const,
      fun _ _ j _ _ _ _ ↦ Fin.elim0 j, fun _ _ _ _ _ ↦ rfl⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hη' : 0 < η / k := div_pos hη (Nat.cast_pos.mpr hk_pos)
    have happrox : ∀ j : Fin k,
        ∃ (n : ℕ) (g : Fin n → G) (d : Fin n → X) (r : Fin n → ℝ) (γ : ℝ)
          (C : Finset (Fin n → Bool)),
          0 < γ ∧
          let U : Set X := ⋃ i : Fin n, {x : X | |ω (g i • x) (g i • d i) - r i| < γ}
          let B : Fin n → Set X := fun i ↦ {x : X | ω (g i • x) (g i • d i) < r i}
          let A : Set X := ⋃ b ∈ C, ⋂ i : Fin n, if b i then B i else (B i)ᶜ
          MeasurableSet U ∧ μ U < ENNReal.ofReal (η / k) ∧
          MeasurableSet A ∧ μ (A ∆ P j) < ENNReal.ofReal (η / k) := fun j ↦
      exists_fin_ball_approx_of_admissible_generating μ hadm hgen (P j) (hP j) hη'
    choose nj gj dj rj γj Cj hγj hUj_meas hUj_lt hAj_meas hAj_lt using happrox
    let B : (j : Fin k) → Fin (nj j) → Set X := fun j i ↦
      {x : X | ω (gj j i • x) (gj j i • dj j i) < rj j i}
    let A : Fin k → Set X := fun j ↦
      ⋃ b ∈ Cj j, ⋂ i : Fin (nj j), if b i then B j i else (B j i)ᶜ
    let K : Finset G := Finset.univ.biUnion fun j : Fin k ↦ Finset.univ.image (gj j)
    let γ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩) γj
    have hγ : 0 < γ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hγj j
    let U : Set X := ⋃ j : Fin k, ⋃ i : Fin (nj j),
      {x : X | |ω (gj j i • x) (gj j i • dj j i) - rj j i| < γj j}
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun j ↦ hUj_meas j
    have hU_lt : μ U < ENNReal.ofReal η := by
      have hfin_lhs : (∑ j : Fin k, μ (⋃ i : Fin (nj j),
          {x : X | |ω (gj j i • x) (gj j i • dj j i) - rj j i| < γj j})) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun j _ ↦ ((hUj_lt j).trans_le le_top).ne
      have hfin_rhs : (∑ _j : Fin k, ENNReal.ofReal (η / k)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
      have hsum_lt : (∑ j : Fin k, μ (⋃ i : Fin (nj j),
          {x : X | |ω (gj j i • x) (gj j i • dj j i) - rj j i| < γj j})) <
          ∑ _j : Fin k, ENNReal.ofReal (η / k) := by
        rw [← ENNReal.toReal_lt_toReal hfin_lhs hfin_rhs,
          ENNReal.toReal_sum (fun j _ ↦ ((hUj_lt j).trans_le le_top).ne),
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
        exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩)
          fun j _ ↦ (ENNReal.toReal_lt_toReal ((hUj_lt j).trans_le le_top).ne
            ENNReal.ofReal_ne_top).mpr (hUj_lt j)
      calc μ U ≤ ∑ j : Fin k, μ (⋃ i : Fin (nj j),
            {x : X | |ω (gj j i • x) (gj j i • dj j i) - rj j i| < γj j}) :=
          measure_iUnion_fintype_le μ _
        _ < ∑ _j : Fin k, ENNReal.ofReal (η / k) := hsum_lt
        _ = (k : ℝ≥0∞) * ENNReal.ofReal (η / k) := by simp
        _ = ENNReal.ofReal (k * (η / k)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        _ = ENNReal.ofReal η := by rw [mul_div_cancel₀ η (Nat.cast_pos.mpr hk_pos).ne']
    let Ebad : Set X := ⋃ j : Fin k, (A j ∆ P j)
    have hEbad_meas : MeasurableSet Ebad :=
      MeasurableSet.iUnion fun j ↦ (hAj_meas j).symmDiff (hP j)
    have hEbad_lt : μ Ebad < ENNReal.ofReal η := by
      have hfin_lhs : (∑ j : Fin k, μ (A j ∆ P j)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun j _ ↦ ((hAj_lt j).trans_le le_top).ne
      have hfin_rhs : (∑ _j : Fin k, ENNReal.ofReal (η / k)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
      have hsum_lt : (∑ j : Fin k, μ (A j ∆ P j)) < ∑ _j : Fin k, ENNReal.ofReal (η / k) := by
        rw [← ENNReal.toReal_lt_toReal hfin_lhs hfin_rhs,
          ENNReal.toReal_sum (fun j _ ↦ ((hAj_lt j).trans_le le_top).ne),
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
        exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩)
          fun j _ ↦ (ENNReal.toReal_lt_toReal ((hAj_lt j).trans_le le_top).ne
            ENNReal.ofReal_ne_top).mpr (hAj_lt j)
      calc μ Ebad ≤ ∑ j : Fin k, μ (A j ∆ P j) := measure_iUnion_fintype_le μ _
        _ < ∑ _j : Fin k, ENNReal.ofReal (η / k) := hsum_lt
        _ = ENNReal.ofReal η := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_div_cancel₀ η
              (Nat.cast_pos.mpr hk_pos).ne']
    let α := Fin k → Bool
    let m : ℕ := Fintype.card α
    let ev := Fintype.equivFin α
    let ξ₀ : X → α := fun x j ↦ decide (x ∈ A j)
    let ξ : X → Fin m := fun x ↦ ev (ξ₀ x)
    have hξ : Measurable ξ := by
      refine measurable_to_countable' fun c ↦ ?_
      have heq : ξ ⁻¹' {c} = ⋂ j : Fin k, if (ev.symm c j) then A j else (A j)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, ξ, Set.mem_iInter, ξ₀]
        refine (Equiv.eq_symm_apply ev).symm.trans ((funext_iff).trans (forall_congr' fun j ↦ ?_))
        cases ev.symm c j <;> simp
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ ?_
      cases ev.symm c j <;> [exact (hAj_meas j).compl; exact hAj_meas j]
    refine ⟨K, γ, U, Ebad, m, ξ, hγ, hU_meas, hU_lt, hEbad_meas, hEbad_lt, hξ, ?_, ?_⟩
    · intro x y j₀ hxE hyE hxP hyP hξeq
      have hx_not : x ∉ A j₀ ∆ P j₀ := fun hmem ↦ hxE (Set.mem_iUnion.mpr ⟨j₀, hmem⟩)
      have hy_not : y ∉ A j₀ ∆ P j₀ := fun hmem ↦ hyE (Set.mem_iUnion.mpr ⟨j₀, hmem⟩)
      have hxA : x ∈ A j₀ := by
        by_contra hnot
        exact hx_not (Set.mem_symmDiff.mpr (Or.inr ⟨hxP, hnot⟩))
      have hyA : y ∉ A j₀ := fun hyA ↦ hy_not (Set.mem_symmDiff.mpr (Or.inl ⟨hyA, hyP⟩))
      have h0 : ξ₀ x j₀ = ξ₀ y j₀ := congrFun (ev.injective hξeq) j₀
      simp [ξ₀, hxA, hyA] at h0
    · intro x y hxU hyU hK_lt
      refine congrArg ev (funext fun j ↦ ?_)
      have hB_eq : ∀ i : Fin (nj j), x ∈ B j i ↔ y ∈ B j i := fun i ↦ by
        have hgj : gj j i ∈ K :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have hlt_γj : ω (gj j i • x) (gj j i • y) < γj j :=
          (hK_lt (gj j i) hgj).trans_le (Finset.inf'_le _ (Finset.mem_univ j))
        have hx_out : ¬ |ω (gj j i • x) (gj j i • dj j i) - rj j i| < γj j := fun hmem ↦
          hxU (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, hmem⟩⟩)
        have hy_out : ¬ |ω (gj j i • y) (gj j i • dj j i) - rj j i| < γj j := fun hmem ↦
          hyU (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, hmem⟩⟩)
        have hge_x : γj j ≤ |ω (gj j i • x) (gj j i • dj j i) - rj j i| := not_lt.mp hx_out
        have hge_y : γj j ≤ |ω (gj j i • y) (gj j i • dj j i) - rj j i| := not_lt.mp hy_out
        have hdiff : |ω (gj j i • x) (gj j i • dj j i) - ω (gj j i • y) (gj j i • dj j i)| <
            γj j := by
          have h1 : ω (gj j i • x) (gj j i • dj j i) - ω (gj j i • y) (gj j i • dj j i) ≤
              ω (gj j i • x) (gj j i • y) := by
            linarith [hadm.isMeasurableSemimetric.triangle
              (gj j i • x) (gj j i • y) (gj j i • dj j i)]
          have h2 : ω (gj j i • y) (gj j i • dj j i) - ω (gj j i • x) (gj j i • dj j i) ≤
              ω (gj j i • x) (gj j i • y) := by
            linarith [hadm.isMeasurableSemimetric.triangle
                (gj j i • y) (gj j i • x) (gj j i • dj j i),
              hadm.isMeasurableSemimetric.symm (gj j i • y) (gj j i • x)]
          have habs : |ω (gj j i • x) (gj j i • dj j i) - ω (gj j i • y) (gj j i • dj j i)| ≤
              ω (gj j i • x) (gj j i • y) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact habs.trans_lt hlt_γj
        rcases lt_or_ge (ω (gj j i • x) (gj j i • dj j i)) (rj j i) with hxlt | hxge
        · have hx_le : ω (gj j i • x) (gj j i • dj j i) ≤ rj j i - γj j := by
            rw [abs_of_neg (sub_neg.mpr hxlt)] at hge_x; linarith
          have hylt : ω (gj j i • y) (gj j i • dj j i) < rj j i := by
            linarith [(abs_lt.mp hdiff).1]
          exact ⟨fun _ ↦ hylt, fun _ ↦ hxlt⟩
        · have hx_ge : rj j i + γj j ≤ ω (gj j i • x) (gj j i • dj j i) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hxge)] at hge_x; linarith
          have hyge : rj j i ≤ ω (gj j i • y) (gj j i • dj j i) := by
            linarith [(abs_lt.mp hdiff).2]
          exact ⟨fun h ↦ False.elim (not_lt.mpr hxge h), fun h ↦ False.elim (not_lt.mpr hyge h)⟩
      have hA_eq : x ∈ A j ↔ y ∈ A j := by
        simp only [A, Set.mem_iUnion, Set.mem_iInter]
        refine exists_congr fun b ↦ exists_congr fun _ ↦ forall_congr' fun i ↦ ?_
        cases b i <;> [exact not_congr (hB_eq i); exact hB_eq i]
      simp only [ξ₀, hA_eq]

/-- For any `h : G` and nonempty `F : Finset G`, the average of
`min (ω (h • (g • x)) (h • (g • y))) 1` over `g ∈ F` is bounded by
`groupAvgSemimetric F ω x y + |(h • F) ∆ F| / |F|`. -/
theorem avg_translate_min_one_le_groupAvgSemimetric {G X : Type*} [Group G] [MulAction G X]
    (F : Finset G) (hF : F.Nonempty) (ω : X → X → ℝ) (hω_nonneg : ∀ x y, 0 ≤ ω x y)
    (h : G) (x y : X) :
    (F.card : ℝ)⁻¹ * ∑ g ∈ F, min (ω ((h * g) • x) ((h * g) • y)) 1 ≤
      groupAvgSemimetric F ω x y +
        (((h • (F : Set G)) ∆ (F : Set G)).ncard : ℝ) / (F.card : ℝ) := by
  classical
  have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hsd : (((h • (F : Set G)) ∆ (F : Set G)).ncard : ℝ) = (((h • F) ∆ F).card : ℝ) := by
    rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
  rw [hsd]
  let f : G → ℝ := fun u ↦ min (ω (u • x) (u • y)) 1
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u ↦ le_min (hω_nonneg _ _) zero_le_one
  have hf_le_one : ∀ u, f u ≤ 1 := fun u ↦ min_le_right _ _
  have hsum_smul : ∑ g ∈ F, f (h * g) = ∑ u ∈ h • F, f u := by
    rw [Finset.smul_finset_def, Finset.sum_image]
    · rfl
    · exact fun _ _ _ _ hab ↦ mul_left_cancel hab
  have hsum_le : ∑ u ∈ h • F, f u ≤ ∑ u ∈ F, f u + (((h • F) ∆ F).card : ℝ) := by
    have h1 : ∑ u ∈ h • F, f u = ∑ u ∈ (h • F) \ F, f u + ∑ u ∈ (h • F) ∩ F, f u := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (h • F) F), Finset.sdiff_union_inter]
    have h2 : ∑ u ∈ (h • F) ∩ F, f u ≤ ∑ u ∈ F, f u :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun u _ _ ↦ hf_nonneg u
    have h3 : ∑ u ∈ (h • F) \ F, f u ≤ (((h • F) \ F).card : ℝ) := by
      simpa using Finset.sum_le_sum fun u _ ↦ hf_le_one u
    have h4 : (((h • F) \ F).card : ℝ) ≤ (((h • F) ∆ F).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (fun u hu ↦ Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hu)))
    linarith
  have hsum_omega : ∑ u ∈ F, f u ≤ ∑ u ∈ F, ω (u • x) (u • y) :=
    Finset.sum_le_sum fun u _ ↦ min_le_left _ _
  calc (F.card : ℝ)⁻¹ * ∑ g ∈ F, min (ω ((h * g) • x) ((h * g) • y)) 1
    _ = (F.card : ℝ)⁻¹ * ∑ u ∈ h • F, f u := by rw [← hsum_smul]
    _ ≤ (F.card : ℝ)⁻¹ * (∑ u ∈ F, ω (u • x) (u • y) + (((h • F) ∆ F).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (hsum_le.trans (add_le_add hsum_omega le_rfl))
        (inv_nonneg.mpr hcard.le)
    _ = groupAvgSemimetric F ω x y + (((h • F) ∆ F).card : ℝ) / (F.card : ℝ) := by
      rw [groupAvgSemimetric_def, mul_add, div_eq_inv_mul]

/-- **Zatitskiy's Invariance Theorem** (Theorem 4): for any probability-measure-preserving action
of a group `G` on a standard Borel probability space `(X, μ)` and any discrete Følner sequence `F`,
any two summable, admissible, generating semimetrics `ρ` and `ω` satisfy
$\Phi_\rho \precsim \Phi_\omega$. -/
theorem scalingDominates_scalingEntropyFun
    {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F)
    {ρ ω : X → X → ℝ}
    (hρ_sum : IsSummableSemimetric μ ρ) (hρ_adm : IsAdmissibleSemimetric μ ρ)
    (hω_adm : IsAdmissibleSemimetric μ ω) (hω_gen : IsGeneratingSemimetric G μ ω) :
    scalingDominates (scalingEntropyFun μ F ρ) (scalingEntropyFun μ F ω) := by
  classical
  have : Countable G := hF.countable
  rw [scalingDominates_iff]
  intro ε hε
  obtain ⟨M, hM, hadmM, hcutoff⟩ :=
    exists_bounded_cutoff_scalingEntropyFun_le μ F hF.1 hρ_sum hρ_adm hε
  let ρM : X → X → ℝ := fun x y ↦ min (ρ x y) (2 * M)
  have hρM_nonneg : ∀ x y, 0 ≤ ρM x y :=
    fun x y ↦ le_min (hρ_adm.isMeasurableSemimetric.nonneg x y) (by positivity)
  have hρM_le : ∀ x y, ρM x y ≤ 2 * M := fun x y ↦ min_le_right _ _
  let ε₁ : ℝ := ε / 4
  have hε₁ : 0 < ε₁ := by positivity
  let c : ℝ := 2 * M
  have hc : 0 < c := by positivity
  let α_err : ℝ := ε₁ / (16 * c)
  have hα_err : 0 < α_err := by positivity
  let η : ℝ := min (ε₁ / 4) (α_err * (ε₁ / 16))
  have hη : 0 < η := by positivity
  obtain ⟨k₀, hcov₀⟩ := hadmM.exists_isEpsEntropyCover hη
  obtain ⟨hk₀, X₀, P, hX₀, hP, _, hP_disj, huniv, hμX₀, hdiam⟩ :=
    isEpsEntropyCover_iff_exists_disjoint.mp hcov₀
  obtain ⟨K, γ, U, Ebad, m, ξ, hγ, hU_meas, hU_lt, hEbad_meas, hEbad_lt, hξ_meas, hξ_agree,
      hξ_close⟩ :=
    exists_cutSemimetric_approx_of_admissible_generating μ hω_adm hω_gen P hP hP_disj hη
  let bad₀ : Set X := X₀ ∪ Ebad
  have hbad₀_meas : MeasurableSet bad₀ := hX₀.union hEbad_meas
  have hμbad₀_le : μ bad₀ ≤ ENNReal.ofReal (2 * (α_err * (ε₁ / 16))) := by
    calc μ bad₀ ≤ μ X₀ + μ Ebad := measure_union_le _ _
      _ ≤ ENNReal.ofReal (α_err * (ε₁ / 16)) + ENNReal.ofReal (α_err * (ε₁ / 16)) :=
        add_le_add (hμX₀.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
          (hEbad_lt.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ = ENNReal.ofReal (2 * (α_err * (ε₁ / 16))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  have hμU_le : μ U ≤ ENNReal.ofReal (α_err * (ε₁ / 16)) :=
    hU_lt.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  let κ : ℝ := min γ 1
  have hκ : 0 < κ := lt_min hγ zero_lt_one
  let C_scale : ℝ := c * ((K.card : ℝ) / κ)
  let C_pos : ℝ := max C_scale 1
  have hC_pos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (ε₁ / 2) (ε₁ / (4 * C_pos))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, seqDominates_iff.mpr ⟨1, zero_lt_one, ?_⟩⟩
  have hev_folner : ∀ᶠ n in atTop,
      ∑ h ∈ K, (((h • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / (F n).card ≤
        α_err * κ := by
    have hK_tendsto : Tendsto
        (fun n ↦ ∑ h ∈ K, (((h • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / (F n).card)
        atTop (𝓝 0) := by
      clear * - hF
      induction K using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using (hF.2 a).add ih
    exact (hK_tendsto.eventually (gt_mem_nhds (mul_pos hα_err hκ))).mono fun _ hlt ↦ hlt.le
  filter_upwards [hev_folner] with n hn_folner
  rw [one_mul]
  refine (hcutoff n).trans ?_
  let err_bad : X → ℝ := Set.indicator bad₀ (fun _ ↦ (1 : ℝ))
  let err_U : X → ℝ := Set.indicator U (fun _ ↦ (1 : ℝ))
  have herr_bad_meas : Measurable err_bad := measurable_const.indicator hbad₀_meas
  have herr_U_meas : Measurable err_U := measurable_const.indicator hU_meas
  have herr_bad_nonneg : ∀ x, 0 ≤ err_bad x :=
    fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have herr_U_nonneg : ∀ x, 0 ≤ err_U x :=
    fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have herr_bad_int : Integrable err_bad μ :=
    (integrable_indicator_iff hbad₀_meas).mpr (integrable_const _)
  have herr_U_int : Integrable err_U μ :=
    (integrable_indicator_iff hU_meas).mpr (integrable_const _)
  let S_bad : Set X :=
    {x : X | ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • x) < α_err}
  let S_U : Set X := {x : X | ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • x) < α_err}
  let S : Set X := S_bad ∩ S_U
  have hS_bad_meas : MeasurableSet S_bad := measurableSet_lt
    (measurable_const.mul (Finset.measurable_sum (F n) fun g _ ↦
      herr_bad_meas.comp (measurable_const_smul g))) measurable_const
  have hS_U_meas : MeasurableSet S_U := measurableSet_lt
    (measurable_const.mul (Finset.measurable_sum (F n) fun g _ ↦
      herr_U_meas.comp (measurable_const_smul g))) measurable_const
  have hS_meas : MeasurableSet S := hS_bad_meas.inter hS_U_meas
  have hμS_bad : μ S_badᶜ ≤ ENNReal.ofReal (ε₁ / 8) := by
    have hcompl : S_badᶜ =
        {x : X | α_err ≤ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • x)} := by
      ext x; simp [S_bad]
    rw [hcompl]
    refine (measure_groupAvg_fun_ge_le μ (F n) (hF.1 n) herr_bad_meas herr_bad_nonneg
      herr_bad_int hα_err).trans (ENNReal.ofReal_le_ofReal ?_)
    have hint : ∫ x, err_bad x ∂μ = μ.real bad₀ := integral_indicator_one hbad₀_meas
    have hreal : μ.real bad₀ ≤ 2 * (α_err * (ε₁ / 16)) := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμbad₀_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    rw [hint, div_le_iff₀ hα_err]
    linarith
  have hμS_U : μ S_Uᶜ ≤ ENNReal.ofReal (ε₁ / 8) := by
    have hcompl : S_Uᶜ =
        {x : X | α_err ≤ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • x)} := by
      ext x; simp [S_U]
    rw [hcompl]
    refine (measure_groupAvg_fun_ge_le μ (F n) (hF.1 n) herr_U_meas herr_U_nonneg
      herr_U_int hα_err).trans (ENNReal.ofReal_le_ofReal ?_)
    have hint : ∫ x, err_U x ∂μ = μ.real U := integral_indicator_one hU_meas
    have hreal : μ.real U ≤ α_err * (ε₁ / 16) := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμU_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    rw [hint, div_le_iff₀ hα_err]
    nlinarith [mul_le_mul_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ 1)]
  have hμS : μ Sᶜ ≤ ENNReal.ofReal (ε₁ / 4) := by
    have hcomp : Sᶜ = S_badᶜ ∪ S_Uᶜ := Set.compl_inter S_bad S_U
    rw [hcomp]
    calc μ (S_badᶜ ∪ S_Uᶜ) ≤ μ S_badᶜ + μ S_Uᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε₁ / 8) + ENNReal.ofReal (ε₁ / 8) := add_le_add hμS_bad hμS_U
      _ = ENNReal.ofReal (ε₁ / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  have hpt_ρM : ∀ a b : X,
      ρM a b ≤ η + c * (err_bad a + err_bad b) + c * cutSemimetric ξ a b := by
    intro a b
    by_cases ha : a ∈ bad₀
    · have ha1 : err_bad a = 1 := Set.indicator_of_mem ha _
      have hle : ρM a b ≤ c := hρM_le a b
      have hnonneg : 0 ≤ η + c * err_bad b + c * cutSemimetric ξ a b := by
        have := herr_bad_nonneg b
        have := cutSemimetric_nonneg ξ a b
        positivity
      rw [ha1]; linarith
    · by_cases hb : b ∈ bad₀
      · have hb1 : err_bad b = 1 := Set.indicator_of_mem hb _
        have hle : ρM a b ≤ c := hρM_le a b
        have hnonneg : 0 ≤ η + c * err_bad a + c * cutSemimetric ξ a b := by
          have := herr_bad_nonneg a
          have := cutSemimetric_nonneg ξ a b
          positivity
        rw [hb1]; linarith
      · have haX₀ : a ∉ X₀ := fun h ↦ ha (Or.inl h)
        have haE : a ∉ Ebad := fun h ↦ ha (Or.inr h)
        have hbE : b ∉ Ebad := fun h ↦ hb (Or.inr h)
        rcases (huniv ▸ Set.mem_univ a : a ∈ X₀ ∪ ⋃ j, P j).resolve_left haX₀ with hxP
        rcases Set.mem_iUnion.mp hxP with ⟨j, haj⟩
        by_cases hbj : b ∈ P j
        · have hd : ρM a b < η := by
            have hlt_η := lt_of_semimetricDiam_lt_ofReal (hdiam j) haj hbj
            exact hlt_η
          have hnonneg : 0 ≤ c * (err_bad a + err_bad b) + c * cutSemimetric ξ a b := by
            have := herr_bad_nonneg a; have := herr_bad_nonneg b
            have := cutSemimetric_nonneg ξ a b
            positivity
          linarith
        · by_cases hξ_eq : ξ a = ξ b
          · exact False.elim (hξ_agree a b j haE hbE haj hbj hξ_eq)
          · rw [cutSemimetric_eq_one_iff.mpr hξ_eq]
            have hle : ρM a b ≤ c := hρM_le a b
            have hnonneg : 0 ≤ η + c * (err_bad a + err_bad b) := by
              have := herr_bad_nonneg a; have := herr_bad_nonneg b; positivity
            linarith
  have hpt_cut : ∀ a b : X,
      cutSemimetric ξ a b ≤
        err_U a + err_U b +
          κ⁻¹ * ∑ h ∈ K, min (ω (h • a) (h • b)) 1 := fun a b ↦ by
    by_cases haU : a ∈ U
    · have ha1 : err_U a = 1 := Set.indicator_of_mem haU _
      have hle := cutSemimetric_le_one ξ a b
      have hsum_nonneg : 0 ≤ err_U b + κ⁻¹ * ∑ h ∈ K, min (ω (h • a) (h • b)) 1 := by
        refine add_nonneg (herr_U_nonneg b) (mul_nonneg (inv_nonneg.mpr hκ.le) ?_)
        exact Finset.sum_nonneg fun h _ ↦
          le_min (hω_adm.isMeasurableSemimetric.nonneg _ _) zero_le_one
      linarith
    · by_cases hbU : b ∈ U
      · have hb1 : err_U b = 1 := Set.indicator_of_mem hbU _
        have hle := cutSemimetric_le_one ξ a b
        have hsum_nonneg : 0 ≤ err_U a + κ⁻¹ * ∑ h ∈ K, min (ω (h • a) (h • b)) 1 := by
          refine add_nonneg (herr_U_nonneg a) (mul_nonneg (inv_nonneg.mpr hκ.le) ?_)
          exact Finset.sum_nonneg fun h _ ↦
            le_min (hω_adm.isMeasurableSemimetric.nonneg _ _) zero_le_one
        linarith
      · by_cases hK_lt : ∀ h ∈ K, ω (h • a) (h • b) < γ
        · rw [cutSemimetric_eq_zero_iff.mpr (hξ_close a b haU hbU hK_lt)]
          refine add_nonneg (add_nonneg (herr_U_nonneg a) (herr_U_nonneg b))
            (mul_nonneg (inv_nonneg.mpr hκ.le) (Finset.sum_nonneg fun h _ ↦
              le_min (hω_adm.isMeasurableSemimetric.nonneg _ _) zero_le_one))
        · push Not at hK_lt
          obtain ⟨h₀, hh₀, hge⟩ := hK_lt
          have hκ_le_min : κ ≤ min (ω (h₀ • a) (h₀ • b)) 1 :=
            le_min ((min_le_left γ 1).trans hge) (min_le_right γ 1)
          have hκ_le_sum : κ ≤ ∑ h ∈ K, min (ω (h • a) (h • b)) 1 :=
            hκ_le_min.trans (Finset.single_le_sum (f := fun h ↦ min (ω (h • a) (h • b)) 1)
              (fun h _ ↦ le_min (hω_adm.isMeasurableSemimetric.nonneg _ _) zero_le_one) hh₀)
          have hone_le : 1 ≤ κ⁻¹ * ∑ h ∈ K, min (ω (h • a) (h • b)) 1 :=
            (one_le_inv_mul₀ hκ).mpr hκ_le_sum
          linarith [cutSemimetric_le_one ξ a b, herr_U_nonneg a, herr_U_nonneg b]
  have hbound : ∀ x ∈ S, ∀ y ∈ S,
      groupAvgSemimetric (F n) ρM x y ≤
        C_pos * groupAvgSemimetric (F n) ω x y + (3 * ε₁ / 4) := by
    intro x hx y hy
    have hcard : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.1 n).card_pos
    have hbad_x : ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • x) < α_err := by
      simpa [S, S_bad] using hx.1
    have hbad_y : ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • y) < α_err := by
      simpa [S, S_bad] using hy.1
    have hU_x : ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • x) < α_err := by
      simpa [S, S_U] using hx.2
    have hU_y : ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • y) < α_err := by
      simpa [S, S_U] using hy.2
    have havg_cut : groupAvgSemimetric (F n) (cutSemimetric ξ) x y ≤
        ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • x) +
          ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • y) +
          ((K.card : ℝ) / κ) * groupAvgSemimetric (F n) ω x y + α_err := by
      have hsum_pt : ∑ g ∈ F n, cutSemimetric ξ (g • x) (g • y) ≤
          ∑ g ∈ F n, (err_U (g • x) + err_U (g • y) +
            κ⁻¹ * ∑ h ∈ K, min (ω (h • (g • x)) (h • (g • y))) 1) :=
        Finset.sum_le_sum fun g _ ↦ hpt_cut (g • x) (g • y)
      have hswap : ((F n).card : ℝ)⁻¹ *
            ∑ g ∈ F n, (κ⁻¹ * ∑ h ∈ K, min (ω (h • (g • x)) (h • (g • y))) 1) =
          κ⁻¹ * ∑ h ∈ K, ((F n).card : ℝ)⁻¹ *
            ∑ g ∈ F n, min (ω ((h * g) • x) ((h * g) • y)) 1 := by
        have hs1 : ∑ g ∈ F n, (κ⁻¹ * ∑ h ∈ K, min (ω (h • (g • x)) (h • (g • y))) 1) =
            κ⁻¹ * ∑ g ∈ F n, ∑ h ∈ K, min (ω (h • (g • x)) (h • (g • y))) 1 :=
          (Finset.mul_sum _ _ _).symm
        have hs2 : ∑ g ∈ F n, ∑ h ∈ K, min (ω (h • (g • x)) (h • (g • y))) 1 =
            ∑ h ∈ K, ∑ g ∈ F n, min (ω ((h * g) • x) ((h * g) • y)) 1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
          simp [mul_smul]
        calc ((F n).card : ℝ)⁻¹ *
              ∑ g ∈ F n, (κ⁻¹ * ∑ h ∈ K, min (ω (h • (g • x)) (h • (g • y))) 1)
          _ = κ⁻¹ * (((F n).card : ℝ)⁻¹ *
              ∑ g ∈ F n, ∑ h ∈ K, min (ω (h • (g • x)) (h • (g • y))) 1) := by
            rw [hs1, mul_left_comm]
          _ = κ⁻¹ * ∑ h ∈ K, ((F n).card : ℝ)⁻¹ *
              ∑ g ∈ F n, min (ω ((h * g) • x) ((h * g) • y)) 1 := by
            rw [hs2, Finset.mul_sum]
      have hfol : κ⁻¹ * ∑ h ∈ K, ((F n).card : ℝ)⁻¹ *
            ∑ g ∈ F n, min (ω ((h * g) • x) ((h * g) • y)) 1 ≤
          ((K.card : ℝ) / κ) * groupAvgSemimetric (F n) ω x y + α_err := by
        have hsum_le : ∑ h ∈ K, ((F n).card : ℝ)⁻¹ *
              ∑ g ∈ F n, min (ω ((h * g) • x) ((h * g) • y)) 1 ≤
            ∑ h ∈ K, (groupAvgSemimetric (F n) ω x y +
              (((h • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / (F n).card) :=
          Finset.sum_le_sum fun h _ ↦
            avg_translate_min_one_le_groupAvgSemimetric (F n) (hF.1 n) ω
              hω_adm.isMeasurableSemimetric.nonneg h x y
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
        calc κ⁻¹ * ∑ h ∈ K, ((F n).card : ℝ)⁻¹ *
              ∑ g ∈ F n, min (ω ((h * g) • x) ((h * g) • y)) 1
          _ ≤ κ⁻¹ * ((K.card : ℝ) * groupAvgSemimetric (F n) ω x y +
              ∑ h ∈ K, (((h • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / (F n).card) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hκ.le)
          _ ≤ κ⁻¹ * ((K.card : ℝ) * groupAvgSemimetric (F n) ω x y + α_err * κ) := by
            gcongr
          _ = ((K.card : ℝ) / κ) * groupAvgSemimetric (F n) ω x y + α_err := by
            rw [mul_add, ← mul_assoc, mul_comm κ⁻¹ (K.card : ℝ), ← div_eq_mul_inv,
              mul_comm α_err κ, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
      calc groupAvgSemimetric (F n) (cutSemimetric ξ) x y
        _ = ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, cutSemimetric ξ (g • x) (g • y) :=
          groupAvgSemimetric_apply (F n) (cutSemimetric ξ) x y
        _ ≤ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, (err_U (g • x) + err_U (g • y) +
            κ⁻¹ * ∑ h ∈ K, min (ω (h • (g • x)) (h • (g • y))) 1) :=
          mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg.mpr hcard.le)
        _ = ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • x) +
            ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • y) +
            ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n,
              (κ⁻¹ * ∑ h ∈ K, min (ω (h • (g • x)) (h • (g • y))) 1) := by
          simp only [Finset.sum_add_distrib, mul_add]
        _ ≤ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • x) +
            ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • y) +
            (((K.card : ℝ) / κ) * groupAvgSemimetric (F n) ω x y + α_err) := by
          rw [hswap]; gcongr
        _ = ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • x) +
            ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_U (g • y) +
            ((K.card : ℝ) / κ) * groupAvgSemimetric (F n) ω x y + α_err := by ring
    have havg_ρM : groupAvgSemimetric (F n) ρM x y ≤
        η + c * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • x) +
          ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • y)) +
          c * groupAvgSemimetric (F n) (cutSemimetric ξ) x y := by
      have hsum_pt : ∑ g ∈ F n, ρM (g • x) (g • y) ≤
          ∑ g ∈ F n, (η + c * (err_bad (g • x) + err_bad (g • y)) +
            c * cutSemimetric ξ (g • x) (g • y)) :=
        Finset.sum_le_sum fun g _ ↦ hpt_ρM (g • x) (g • y)
      calc groupAvgSemimetric (F n) ρM x y
        _ = ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ρM (g • x) (g • y) :=
          groupAvgSemimetric_apply (F n) ρM x y
        _ ≤ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, (η + c * (err_bad (g • x) + err_bad (g • y)) +
            c * cutSemimetric ξ (g • x) (g • y)) :=
          mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg.mpr hcard.le)
        _ = ((F n).card : ℝ) * ((F n).card : ℝ)⁻¹ * η +
            c * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • x) +
              ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • y)) +
            c * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, cutSemimetric ξ (g • x) (g • y)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        _ = η + c * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • x) +
              ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, err_bad (g • y)) +
              c * groupAvgSemimetric (F n) (cutSemimetric ξ) x y := by
          rw [mul_inv_cancel₀ hcard.ne', one_mul, ← groupAvgSemimetric_apply]
    have hη_le : η ≤ ε₁ / 4 := min_le_left _ _
    have hcα : c * α_err = ε₁ / 16 := by dsimp only [α_err]; field_simp [hc.ne']
    have hω_nonneg : 0 ≤ groupAvgSemimetric (F n) ω x y :=
      groupAvgSemimetric_nonneg (F n) hω_adm.isMeasurableSemimetric.nonneg x y
    have hC_le : C_scale ≤ C_pos := le_max_left _ _
    calc groupAvgSemimetric (F n) ρM x y
      _ ≤ η + c * (α_err + α_err) + c * (α_err + α_err +
          ((K.card : ℝ) / κ) * groupAvgSemimetric (F n) ω x y + α_err) := by
        nlinarith [havg_ρM, havg_cut, hbad_x, hbad_y, hU_x, hU_y]
      _ = η + 5 * (c * α_err) + C_scale * groupAvgSemimetric (F n) ω x y := by
        dsimp only [C_scale]; ring
      _ ≤ ε₁ / 4 + 5 * (ε₁ / 16) + C_pos * groupAvgSemimetric (F n) ω x y := by
        gcongr; exact hcα.le
      _ ≤ C_pos * groupAvgSemimetric (F n) ω x y + (3 * ε₁ / 4) := by linarith
  have hcδ : C_pos * δ + (3 * ε₁ / 4) ≤ ε₁ := by
    have h1 : C_pos * δ ≤ C_pos * (ε₁ / (4 * C_pos)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    have h2 : C_pos * (ε₁ / (4 * C_pos)) = ε₁ / 4 := by field_simp [hC_pos.ne']
    linarith
  have hεδ : δ + (ε₁ / 4) ≤ ε₁ := by
    linarith [min_le_left (ε₁ / 2) (ε₁ / (4 * C_pos))]
  rw [scalingEntropyFun_apply, scalingEntropyFun_apply]
  exact epsEntropy_le_of_perturbation (hadmM.groupAvgSemimetric (F n))
    (hω_adm.groupAvgSemimetric (F n)) hS_meas (by positivity) hC_pos (by positivity) hδ hμS
    hbound hcδ hεδ

/-- **Zatitskiy's Invariance Theorem** (Theorem 4): any two summable admissible generating
semimetrics on a standard Borel probability space with a measure-preserving action along a Følner
sequence yield asymptotically equivalent scaling entropy functions $\Phi_\rho \asymp \Phi_\omega$.
-/
theorem scalingEquiv_scalingEntropyFun
    {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F)
    {ρ ω : X → X → ℝ}
    (hρ_sum : IsSummableSemimetric μ ρ) (hρ_adm : IsAdmissibleSemimetric μ ρ)
    (hρ_gen : IsGeneratingSemimetric G μ ρ)
    (hω_sum : IsSummableSemimetric μ ω) (hω_adm : IsAdmissibleSemimetric μ ω)
    (hω_gen : IsGeneratingSemimetric G μ ω) :
    scalingEquiv (scalingEntropyFun μ F ρ) (scalingEntropyFun μ F ω) :=
  scalingEquiv_iff.mpr
    ⟨scalingDominates_scalingEntropyFun μ hF hρ_sum hρ_adm hω_adm hω_gen,
      scalingDominates_scalingEntropyFun μ hF hω_sum hω_adm hρ_adm hρ_gen⟩

end Invariance

end Papers.arxiv_2311_17580
