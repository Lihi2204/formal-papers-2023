module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis González-De La Fuente, Alicia
   Nieto-Reyes, Pedro Terán, "Statistical depth and support medians for fuzzy data",
   arXiv:2310.13478 (2023-10-20), https://arxiv.org/abs/2310.13478. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2310.13478/README.md.
-/

public import Papers.arxiv_2310_13478.DepthAndMedians
public import Papers.arxiv_2310_13478.SimplicialMedians

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Counterexamples for Section 3 and Section 4 Claims

This module constructs explicit, non-degenerate counterexamples under standard Lean axioms to four
claims in Luis González-De La Fuente, Alicia Nieto-Reyes, and Pedro Terán (*Statistical depth and
support medians for fuzzy data*, `arXiv:2310.13478`, 2023-10-20):

1. **Proposition 4.6 (Eq. (15)) and unregularized $\mathrm{med}_{Si}$ realizability**:
   For the uniform probability space `([0, 1], Leb)` and the non-degenerate $L^1$ fuzzy random
   variable `X_proj` taking step-shaped values `stepFuzzy (1/2 + ω)` on `[0, 1/2)` and
   `singleton 2` on `[1/2, 1]`, every support projection has `MAD ≥ 1/2 > 0`, yet
   `α ↦ midpointMedian P (s_{X_proj}(1, α))` jumps from `2` on `(1/2, 1)` to `1` at `α = 1`, so no
   `A : FuzzyConvexBody ℝ` realizes `(u, α) ↦ midpointMedian P (s_{X_proj}(u, α))`. Moreover,
   `B_proj` maximizes `fuzzyProjectionDepth` (with `O(B_proj) = 2/3` and `D_{FP}(B_proj) = 3/5`)
   while `B_proj ∉ supportMedianSet X_proj P` and `sinovaMedian X_proj P _ ∉ depthMedianSet ...`.
2. **Non-degeneracy vs. `MAD > 0` (Theorem 4.8 proof, line 927)**:
   On `Fin 3` with uniform probability `(1/3, 1/3, 1/3)`, `X_mad` taking values
   `(singleton 0, singleton 1, singleton 1)` is non-degenerate with unique marginal medians
   (`lowerMedian = upperMedian`), yet `mad P (s_{X_mad}(u, α)) = 0` for every `(u, α)`.
3. **Grzegorzewski level formula (Eq. (8)) at `α = 0`**:
   For `X_greg` taking `stepFuzzyZero ω` on `(0, 1/2)` and `singleton 0` otherwise,
   `upperMedian P (s_{X_greg}(1, α)) = 0` for all `α > 0` while
   `upperMedian P (s_{X_greg}(1, 0)) = 2`, so no `A : FuzzyConvexBody ℝ` has `α`-cuts
   `[lowerMedian P (inf X_α), upperMedian P (sup X_α)]` for all `α ∈ [0, 1]`.
4. **Singleton / coincidence clause of Theorem 4.9**:
   For `X_plat := FuzzyConvexBody.singleton` under the continuous plateau-Gaussian distribution
   `plateauGaussianMeasure` whose CDF is `plateauCdf (cdf (gaussianReal 0 1)) 0 1`, `X_plat` is
   a continuous fuzzy random variable, both `singleton 0` and `singleton 1` lie in
   `supportMedianSet X_plat plateauGaussianMeasure`, and
   `grzegorzewskiMedian ≠ sinovaMedian`.

## Source correspondence

- `Median-20231020bis.tex`:
  - Section 3 (Eq. (8), lines 290–294; lines 305–309):
    `not_exists_grzegorzewski_zero_cut_eq`, `not_exists_unregularized_sinova_X_proj`.
  - Section 4 (Proposition 4.6 / Eq. (15), lines 498–503;
    Theorem 4.9, line 537; proof of Theorem 4.8, line 927):
    `B_proj_mem_depthMedianSet_fuzzyProjectionDepth`,
    `not_depthMedianSet_fuzzyProjectionDepth_subset_supportMedianSet_X_proj`,
    `mad_eq_zero_of_nonDegenerate_threePoint`, `grzegorzewskiMedian_ne_sinovaMedian_plateau`,
    `supportMedianSet_ne_singleton_sinovaMedian_plateau`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_13478

open _root_.ProbabilityTheory ProbabilityTheory

section UnivariateHelpers

private lemma sphere_real_cases (u : Metric.sphere (0 : ℝ) 1) :
    (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by
  have hnorm := mem_sphere_zero_iff_norm.mp u.2
  rw [Real.norm_eq_abs, abs_eq zero_le_one] at hnorm
  exact hnorm

private lemma neBot_nhdsWithin_Iio_one :
    (𝓝[<] (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let d := min (ε / 2) (1 / 2 : ℝ)
  have hd : 0 < d := lt_min (half_pos hε) (by norm_num)
  let β : Set.Icc (0 : ℝ) 1 := ⟨1 - d, by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)], by linarith⟩
  refine ⟨β, ?_, ?_⟩
  · change β < (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1)
    exact Subtype.mk_lt_mk.mpr (by linarith)
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by change 0 < 1 - (1 - d); linarith)]
    change 1 - (1 - d) < ε
    linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]

private lemma neBot_nhdsWithin_Ioi_zero :
    (𝓝[>] (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let d := min (ε / 2) (1 / 2 : ℝ)
  have hd : 0 < d := lt_min (half_pos hε) (by norm_num)
  let β : Set.Icc (0 : ℝ) 1 := ⟨d, hd.le, by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]⟩
  refine ⟨β, ?_, ?_⟩
  · change (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) < β
    exact Subtype.mk_lt_mk.mpr hd
  · rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (by change (0 : ℝ) - d < 0; linarith)]
    change -(0 - d) < ε
    linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]

private lemma lowerMedian_eq_of_mem_of_forall_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {a : ℝ} (ha : IsMedian P Z a) (hlt : ∀ x < a, ¬ IsMedian P Z x) :
    lowerMedian P Z = a := by
  have hmem_a : a ∈ Set.Icc (lowerMedian P Z) (upperMedian P Z) :=
    (medianSet_eq_Icc (P := P) hZ) ▸ (mem_medianSet_iff.mpr ha)
  have hmem_lo : IsMedian P Z (lowerMedian P Z) :=
    mem_medianSet_iff.mp (lowerMedian_mem_medianSet hZ)
  exact le_antisymm hmem_a.1 (not_lt.mp fun h ↦ hlt _ h hmem_lo)

private lemma upperMedian_eq_of_mem_of_forall_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {b : ℝ} (hb : IsMedian P Z b) (hgt : ∀ x > b, ¬ IsMedian P Z x) :
    upperMedian P Z = b := by
  have hmem_b : b ∈ Set.Icc (lowerMedian P Z) (upperMedian P Z) :=
    (medianSet_eq_Icc (P := P) hZ) ▸ (mem_medianSet_iff.mpr hb)
  have hmem_hi : IsMedian P Z (upperMedian P Z) :=
    mem_medianSet_iff.mp (upperMedian_mem_medianSet hZ)
  exact le_antisymm (not_lt.mp fun h ↦ hgt _ h hmem_hi) hmem_b.2

private lemma medians_eq_of_isMedian_iff_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {a b : ℝ} (hab : a ≤ b) (hiff : ∀ m : ℝ, IsMedian P Z m ↔ m ∈ Set.Icc a b) :
    lowerMedian P Z = a ∧ upperMedian P Z = b ∧ midpointMedian P Z = (a + b) / 2 := by
  have hlo : lowerMedian P Z = a :=
    lowerMedian_eq_of_mem_of_forall_lt hZ ((hiff a).mpr ⟨le_rfl, hab⟩)
      fun x hx h ↦ not_le.mpr hx ((hiff x).mp h).1
  have hhi : upperMedian P Z = b :=
    upperMedian_eq_of_mem_of_forall_gt hZ ((hiff b).mpr ⟨hab, le_rfl⟩)
      fun x hx h ↦ not_le.mpr hx ((hiff x).mp h).2
  exact ⟨hlo, hhi, by rw [midpointMedian_def, hlo, hhi]⟩

private lemma mad_eq_of_medians {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {m₀ a b : ℝ} (hmid : midpointMedian P Z = m₀) (hab : a ≤ b)
    (hiff : ∀ m : ℝ, IsMedian P (fun ω ↦ |Z ω - m₀|) m ↔ m ∈ Set.Icc a b) :
    mad P Z = (a + b) / 2 := by
  rw [mad_def, hmid]
  have habs_meas : Measurable (fun ω ↦ |Z ω - m₀|) :=
    continuous_abs.measurable.comp (hZ.sub measurable_const)
  exact (medians_eq_of_isMedian_iff_Icc habs_meas hab hiff).2.2

private lemma mad_of_const_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {m₀ c : ℝ} (hmid : midpointMedian P Z = m₀) (hconst : ∀ ω, |Z ω - m₀| = c) :
    mad P Z = c := by
  have heq := mad_eq_of_medians hZ hmid (le_refl c) fun m ↦ ?_
  · linarith
  · rw [isMedian_iff, Set.Icc_self, Set.mem_singleton_iff]
    refine ⟨fun ⟨hle, hge⟩ ↦ le_antisymm ?_ ?_, fun hm ↦ ?_⟩
    · by_contra! hcm
      have hemp : {ω | m ≤ |Z ω - m₀|} = ∅ := by ext ω; simp [hconst ω, hcm]
      rw [hemp] at hge; norm_num at hge
    · by_contra! hmc
      have hemp : {ω | |Z ω - m₀| ≤ m} = ∅ := by ext ω; simp [hconst ω, hmc]
      rw [hemp] at hle; norm_num at hle
    · have hs1 : {ω | |Z ω - m₀| ≤ m} = Set.univ := by ext ω; simp [hconst ω, hm]
      have hs2 : {ω | m ≤ |Z ω - m₀|} = Set.univ := by ext ω; simp [hconst ω, hm]
      rw [hs1, hs2, probReal_univ]; norm_num

private lemma isRandomCompactBody_of_three_pieces (Γ : ℝ → ConvexBody ℝ)
    {S₁ S₂ S₃ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hS₃ : MeasurableSet S₃) (huniv : S₁ ∪ S₂ ∪ S₃ = Set.univ)
    (C₁ C₂ C₃ : ConvexBody ℝ)
    (hC₁ : ∀ ω ∈ S₁, Γ ω = C₁) (hC₂ : ∀ ω ∈ S₂, Γ ω = C₂)
    (hC₃ : ∀ ω ∈ S₃, Γ ω = C₃) :
    IsRandomCompactBody Γ := by
  intro K
  have heq : {ω : ℝ | ((Γ ω : Set ℝ) ∩ (K : Set ℝ)).Nonempty} =
      (S₁ ∩ {ω : ℝ | ((C₁ : Set ℝ) ∩ (K : Set ℝ)).Nonempty}) ∪
      (S₂ ∩ {ω : ℝ | ((C₂ : Set ℝ) ∩ (K : Set ℝ)).Nonempty}) ∪
      (S₃ ∩ {ω : ℝ | ((C₃ : Set ℝ) ∩ (K : Set ℝ)).Nonempty}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases huniv ▸ Set.mem_univ ω with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨h1, hC₁ ω h1 ▸ h⟩)
      · exact Or.inl (Or.inr ⟨h2, hC₂ ω h2 ▸ h⟩)
      · exact Or.inr ⟨h3, hC₃ ω h3 ▸ h⟩
    · rintro ((⟨h1, h⟩ | ⟨h2, h⟩) | ⟨h3, h⟩)
      · rwa [hC₁ ω h1]
      · rwa [hC₂ ω h2]
      · rwa [hC₃ ω h3]
  rw [heq]
  exact ((hS₁.inter (MeasurableSet.const _)).union (hS₂.inter (MeasurableSet.const _))).union
    (hS₃.inter (MeasurableSet.const _))

private lemma isRandomCompactBody_of_two_pieces (Γ : ℝ → ConvexBody ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (C₁ C₂ : ConvexBody ℝ)
    (hC₁ : ∀ ω ∈ S, Γ ω = C₁) (hC₂ : ∀ ω ∉ S, Γ ω = C₂) :
    IsRandomCompactBody Γ :=
  isRandomCompactBody_of_three_pieces Γ hS hS.compl MeasurableSet.empty (by simp) C₁ C₂ C₂
    hC₁ hC₂ (fun _ h ↦ False.elim h)

/-- Lebesgue measure restricted to `[0, 1]`. -/
def unitIntervalMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

private lemma unitIntervalMeasure_real_apply {S : Set ℝ} (hS : MeasurableSet S) :
    unitIntervalMeasure.real S = (volume (S ∩ Set.Icc (0 : ℝ) 1)).toReal := by
  rw [unitIntervalMeasure, Measure.real, Measure.restrict_apply hS]

private lemma unitIntervalMeasure_real_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIntervalMeasure.real (Set.Icc a b) = b - a := by
  rw [unitIntervalMeasure_real_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb), Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma unitIntervalMeasure_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIntervalMeasure.real (Set.Ico a b) = b - a := by
  rw [unitIntervalMeasure_real_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)),
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma unitIntervalMeasure_real_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIntervalMeasure.real (Set.Ioo a b) = b - a := by
  rw [unitIntervalMeasure_real_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)),
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma medians_of_two_value_half {Z : ℝ → ℝ} (hZ : Measurable Z)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_half : unitIntervalMeasure.real S = 1 / 2)
    (a b : ℝ) (hab : a ≤ b)
    (hS : ∀ ω ∈ S, Z ω = a) (hSc : ∀ ω ∉ S, Z ω = b) :
    lowerMedian unitIntervalMeasure Z = a ∧
      upperMedian unitIntervalMeasure Z = b ∧
      midpointMedian unitIntervalMeasure Z = (a + b) / 2 := by
  have hSc_half : unitIntervalMeasure.real Sᶜ = 1 / 2 := by
    rw [measureReal_compl hS_meas, probReal_univ, hS_half]
    norm_num
  refine medians_eq_of_isMedian_iff_Icc hZ hab fun m ↦ ?_
  rw [isMedian_iff, Set.mem_Icc]
  refine ⟨fun ⟨hle, hge⟩ ↦ ⟨?_, ?_⟩, fun ⟨hma, hmb⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra! hma
    have hemp : {ω | Z ω ≤ m} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      by_cases hω : ω ∈ S
      · rw [hS ω hω]; exact hma
      · rw [hSc ω hω]; exact hma.trans_le hab
    rw [hemp] at hle; norm_num at hle
  · by_contra! hbm
    have hemp : {ω | m ≤ Z ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      by_cases hω : ω ∈ S
      · rw [hS ω hω]; exact hab.trans_lt hbm
      · rw [hSc ω hω]; exact hbm
    rw [hemp] at hge; norm_num at hge
  · rcases lt_or_eq_of_le hmb with hlt | hmb_eq
    · exact hS_half.symm.le.trans (measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq]; rw [hS ω hω]; exact hma)
    · have huniv : {ω | Z ω ≤ b} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_cases hω : ω ∈ S
        · rw [hS ω hω]; exact hab
        · rw [hSc ω hω]
      rw [hmb_eq, huniv, probReal_univ]; norm_num
  · rcases lt_or_eq_of_le hma with hlt | hma_eq
    · exact hSc_half.symm.le.trans (measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq]; rw [hSc ω hω]; exact hmb)
    · have huniv : {ω | a ≤ Z ω} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_cases hω : ω ∈ S
        · rw [hS ω hω]
        · rw [hSc ω hω]; exact hab
      rw [← hma_eq, huniv, probReal_univ]; norm_num

private def twoStepFuzzy (l₀ u_lo u_hi θ : ℝ) (hl : l₀ ≤ u_hi) (hu : u_hi ≤ u_lo)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : FuzzyConvexBody ℝ :=
  FuzzyConvexBody.ofEndpointFamily
    (fun _ ↦ l₀)
    (fun α ↦ if α.1 ≤ θ then u_lo else u_hi)
    (fun α ↦ by
      split_ifs
      · exact hl.trans hu
      · exact hl)
    monotone_const
    (fun α β hαβ ↦ by
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ((show α.1 ≤ β.1 from hαβ).trans h1) h2
      · exact hu
      · exact le_rfl)
    (fun _ _ ↦ tendsto_const_nhds)
    (fun α _ ↦ by
      by_cases hαc : α.1 ≤ θ
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hαc h]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with β hβ
        have hβc : β.1 ≤ θ := (show β.1 < α.1 from hβ).le.trans hαc
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hβc h).symm
      · push Not at hαc
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hαc)]
        refine tendsto_const_nhds.congr' ?_
        let γ : Set.Icc (0 : ℝ) 1 := ⟨θ, hθ.1.le, hθ.2.le⟩
        filter_upwards [Ioo_mem_nhdsLT (show γ < α from Subtype.mk_lt_mk.mpr hαc)] with β hβ
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hβ.1)).symm)
    tendsto_const_nhds
    (by
      have h0c : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1).1 ≤ θ := hθ.1.le
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h0c h]
      refine tendsto_const_nhds.congr' ?_
      let γ : Set.Icc (0 : ℝ) 1 := ⟨θ, hθ.1.le, hθ.2.le⟩
      filter_upwards [Ioo_mem_nhdsGT (show (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) < γ from
        Subtype.mk_lt_mk.mpr hθ.1)] with β hβ
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (show β.1 < θ from hβ.2).le h).symm)

private lemma twoStepFuzzy_supportFun_one {l₀ u_lo u_hi θ : ℝ} (hl : l₀ ≤ u_hi) (hu : u_hi ≤ u_lo)
    {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} (α : Set.Icc (0 : ℝ) 1) :
    (twoStepFuzzy l₀ u_lo u_hi θ hl hu hθ).supportFun 1 α =
      if α.1 ≤ θ then u_lo else u_hi :=
  FuzzyConvexBody.supportFun_one_ofEndpointFamily _ _ _ _ _ _ _ _ _ α

private lemma twoStepFuzzy_supportFun_neg_one {l₀ u_lo u_hi θ : ℝ} (hl : l₀ ≤ u_hi)
    (hu : u_hi ≤ u_lo) {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} (α : Set.Icc (0 : ℝ) 1) :
    (twoStepFuzzy l₀ u_lo u_hi θ hl hu hθ).supportFun (-1) α = -l₀ :=
  FuzzyConvexBody.supportFun_neg_one_ofEndpointFamily _ _ _ _ _ _ _ _ _ α

end UnivariateHelpers

section ProjectionDepthCounterexample

/-- Step-shaped fuzzy number on `ℝ` with `α`-cuts `[0, 3]` for `α ≤ θ` and `{0}` for `α > θ`. -/
def stepFuzzy (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : FuzzyConvexBody ℝ :=
  twoStepFuzzy 0 3 0 θ le_rfl (by norm_num) hθ

private lemma stepFuzzy_supportFun_one {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    (α : Set.Icc (0 : ℝ) 1) :
    (stepFuzzy θ hθ).supportFun 1 α = if α.1 ≤ θ then 3 else 0 :=
  twoStepFuzzy_supportFun_one le_rfl (by norm_num) α

private lemma stepFuzzy_supportFun_neg_one {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    (α : Set.Icc (0 : ℝ) 1) :
    (stepFuzzy θ hθ).supportFun (-1) α = 0 := by
  rw [stepFuzzy, twoStepFuzzy_supportFun_neg_one, neg_zero]

/-- Fuzzy random variable `X_proj` on `(ℝ, unitIntervalMeasure)`: `stepFuzzy (1/2 + ω)` for
`ω ∈ [0, 1/2)` and `FuzzyConvexBody.singleton 2` otherwise. -/
def X_proj (ω : ℝ) : FuzzyConvexBody ℝ :=
  if h : 0 ≤ ω ∧ ω < 1 / 2 then
    stepFuzzy (1 / 2 + ω) (Set.mem_Ioo.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
  else FuzzyConvexBody.singleton 2

private lemma X_proj_of_mem_Ico {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    X_proj ω = stepFuzzy (1 / 2 + ω)
      (Set.mem_Ioo.mpr ⟨by linarith [(Set.mem_Ico.mp hω).1],
        by linarith [(Set.mem_Ico.mp hω).2]⟩) := by
  dsimp only [X_proj]
  split_ifs with h
  · rfl
  · exact absurd (Set.mem_Ico.mp hω) h

private lemma X_proj_of_notMem_Ico {ω : ℝ} (hω : ω ∉ Set.Ico (0 : ℝ) (1 / 2)) :
    X_proj ω = FuzzyConvexBody.singleton 2 := by
  dsimp only [X_proj]
  split_ifs with h
  · exact absurd (Set.mem_Ico.mpr h) hω
  · rfl

private lemma stepFuzzy_alphaCutBody_eq_Icc_three {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {α : Set.Icc (0 : ℝ) 1} (hα : α.1 ≤ θ) :
    (stepFuzzy θ hθ).alphaCutBody α =
      ⟨Set.Icc (0 : ℝ) 3, convex_Icc 0 3, isCompact_Icc, ⟨0, by norm_num, by norm_num⟩⟩ := by
  apply ConvexBody.ext
  rw [FuzzyConvexBody.coe_alphaCutBody_real, stepFuzzy_supportFun_one, stepFuzzy_supportFun_neg_one,
    ite_eq_left_iff.mpr fun h ↦ absurd hα h, neg_zero]
  rfl

private lemma stepFuzzy_alphaCutBody_eq_singleton_zero {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {α : Set.Icc (0 : ℝ) 1} (hα : ¬ (α.1 ≤ θ)) :
    (stepFuzzy θ hθ).alphaCutBody α = (FuzzyConvexBody.singleton (0 : ℝ)).alphaCutBody α := by
  apply ConvexBody.ext
  rw [FuzzyConvexBody.coe_alphaCutBody_real, FuzzyConvexBody.coe_alphaCutBody_singleton,
    stepFuzzy_supportFun_one, stepFuzzy_supportFun_neg_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h hα, neg_zero, Set.Icc_self]

/-- `X_proj` is a fuzzy random variable (`L^0[F_c(ℝ)]`). -/
theorem isFuzzyRandomVar_X_proj : IsFuzzyRandomVar X_proj := by
  intro α
  let C_big : ConvexBody ℝ :=
    ⟨Set.Icc (0 : ℝ) 3, convex_Icc 0 3, isCompact_Icc, ⟨0, by norm_num, by norm_num⟩⟩
  let C_zero : ConvexBody ℝ := (FuzzyConvexBody.singleton (0 : ℝ)).alphaCutBody α
  let C_two : ConvexBody ℝ := (FuzzyConvexBody.singleton (2 : ℝ)).alphaCutBody α
  by_cases hα : α.1 ≤ 1 / 2
  · refine isRandomCompactBody_of_two_pieces (fun ω ↦ (X_proj ω).alphaCutBody α)
      (measurableSet_Ico (a := (0 : ℝ)) (b := 1 / 2)) C_big C_two
      (fun ω hω ↦ ?_) (fun ω hω ↦ by rw [X_proj_of_notMem_Ico hω])
    rw [X_proj_of_mem_Ico hω]
    exact stepFuzzy_alphaCutBody_eq_Icc_three (by linarith [(Set.mem_Ico.mp hω).1])
  · push Not at hα
    let c : ℝ := α.1 - 1 / 2
    have hc_pos : 0 < c := sub_pos.mpr hα
    have hc_le : c ≤ 1 / 2 := by dsimp [c]; linarith [α.2.2]
    refine isRandomCompactBody_of_three_pieces (fun ω ↦ (X_proj ω).alphaCutBody α)
      (measurableSet_Ico (a := (0 : ℝ)) (b := c))
      (measurableSet_Ico (a := c) (b := 1 / 2))
      (measurableSet_Ico (a := (0 : ℝ)) (b := 1 / 2)).compl
      (by
        ext ω
        simp only [Set.mem_union, Set.mem_Ico, Set.mem_compl_iff, Set.mem_univ, iff_true]
        by_cases h0 : 0 ≤ ω <;> by_cases h1 : ω < 1 / 2 <;> by_cases h2 : ω < c <;>
          simp_all)
      C_zero C_big C_two
      (fun ω hω ↦ ?_) (fun ω hω ↦ ?_) (fun ω hω ↦ ?_)
    · obtain ⟨hω0, hωc⟩ := Set.mem_Ico.mp hω
      rw [X_proj_of_mem_Ico (Set.mem_Ico.mpr ⟨hω0, hωc.trans_le hc_le⟩)]
      exact stepFuzzy_alphaCutBody_eq_singleton_zero (by dsimp [c] at hωc; linarith)
    · obtain ⟨hωc, hωh⟩ := Set.mem_Ico.mp hω
      rw [X_proj_of_mem_Ico (Set.mem_Ico.mpr ⟨hc_pos.le.trans hωc, hωh⟩)]
      exact stepFuzzy_alphaCutBody_eq_Icc_three (by dsimp [c] at hωc; linarith)
    · rw [X_proj_of_notMem_Ico hω]

/-- `X_proj` is `L^1`-integrable under `unitIntervalMeasure`. -/
theorem memFuzzyLp_X_proj : MemFuzzyLp X_proj unitIntervalMeasure 1 := by
  refine ⟨isFuzzyRandomVar_X_proj, ?_⟩
  simp only [Real.rpow_one]
  refine Integrable.of_bound (measurable_zeroRadius isFuzzyRandomVar_X_proj).aestronglyMeasurable
    3 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (X_proj ω).zeroRadius_nonneg, FuzzyConvexBody.zeroRadius_def]
  refine csSup_le (((X_proj ω).alphaCutBody ⟨0, le_rfl, zero_le_one⟩).nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, abs_le]
  rw [(X_proj ω).coe_alphaCutBody_real, Set.mem_Icc] at hx
  by_cases hω : ω ∈ Set.Ico (0 : ℝ) (1 / 2)
  · rw [X_proj_of_mem_Ico hω, stepFuzzy_supportFun_one, stepFuzzy_supportFun_neg_one] at hx
    have h0 : (0 : ℝ) ≤ 1 / 2 + ω := by linarith [hω.1]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, neg_zero] at hx
    exact ⟨by linarith [hx.1], hx.2⟩
  · rw [X_proj_of_notMem_Ico hω, FuzzyConvexBody.supportFun_singleton,
      FuzzyConvexBody.supportFun_singleton] at hx
    have h2 : inner ℝ (2 : ℝ) (-1) = -2 := by simp
    have h2' : inner ℝ (2 : ℝ) 1 = 2 := by simp
    rw [h2, h2', neg_neg] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- `X_proj` is non-degenerate under `unitIntervalMeasure`. -/
theorem isNonDegenerate_X_proj : IsNonDegenerateFuzzyRV X_proj unitIntervalMeasure := by
  refine ⟨isFuzzyRandomVar_X_proj, ?_⟩
  rintro ⟨A, hA⟩
  have hnull : unitIntervalMeasure {ω | X_proj ω ≠ A} = 0 := ae_iff.mp hA
  have h1_pos : 0 < unitIntervalMeasure (Set.Ico (0 : ℝ) (1 / 2)) := by
    rw [unitIntervalMeasure, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr
        (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num))),
      Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have h2_pos : 0 < unitIntervalMeasure (Set.Icc (1 / 2 : ℝ) 1) := by
    rw [unitIntervalMeasure, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by norm_num) le_rfl), Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨ω₁, hω₁, hA₁⟩ : ∃ ω ∈ Set.Ico (0 : ℝ) (1 / 2), X_proj ω = A := by
    by_contra! hno
    exact h1_pos.ne' (le_antisymm ((measure_mono fun ω hω ↦ hno ω hω).trans hnull.le) bot_le)
  obtain ⟨ω₂, hω₂, hA₂⟩ : ∃ ω ∈ Set.Icc (1 / 2 : ℝ) 1, X_proj ω = A := by
    by_contra! hno
    exact h2_pos.ne' (le_antisymm ((measure_mono fun ω hω ↦ hno ω hω).trans hnull.le) bot_le)
  have hs₁ : (X_proj ω₁).supportFun (-1) ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    rw [X_proj_of_mem_Ico hω₁, stepFuzzy_supportFun_neg_one]
  have hs₂ : (X_proj ω₂).supportFun (-1) ⟨0, le_rfl, zero_le_one⟩ = -2 := by
    rw [X_proj_of_notMem_Ico fun h ↦ not_lt.mpr hω₂.1 h.2, FuzzyConvexBody.supportFun_singleton]
    simp
  rw [hA₁] at hs₁
  rw [hA₂] at hs₂
  linarith

private lemma unitIntervalMeasure_real_Ico_half :
    unitIntervalMeasure.real (Set.Ico (0 : ℝ) (1 / 2)) = 1 / 2 := by
  rw [unitIntervalMeasure_real_Ico le_rfl (by norm_num) (by norm_num)]
  norm_num

private lemma X_proj_supportFun_neg_one_val (α : Set.Icc (0 : ℝ) 1) (ω : ℝ) :
    (X_proj ω).supportFun (-1) α = if ω ∈ Set.Ico (0 : ℝ) (1 / 2) then 0 else -2 := by
  by_cases hω : ω ∈ Set.Ico (0 : ℝ) (1 / 2)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h, X_proj_of_mem_Ico hω, stepFuzzy_supportFun_neg_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω, X_proj_of_notMem_Ico hω,
      FuzzyConvexBody.supportFun_singleton]
    simp

private lemma X_proj_medians_neg_one (α : Set.Icc (0 : ℝ) 1) :
    midpointMedian unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun (-1) α) = -1 ∧
      mad unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun (-1) α) = 1 := by
  have hZ : Measurable (fun ω ↦ (X_proj ω).supportFun (-1) α) :=
    measurable_supportFun_at isFuzzyRandomVar_X_proj (-1) α
  have hcompl_half : unitIntervalMeasure.real (Set.Ico (0 : ℝ) (1 / 2))ᶜ = 1 / 2 := by
    rw [measureReal_compl measurableSet_Ico, probReal_univ, unitIntervalMeasure_real_Ico_half]
    norm_num
  have hmid :=
    (medians_of_two_value_half hZ measurableSet_Ico.compl hcompl_half (-2) 0 (by norm_num)
      (fun ω hω ↦ by
        rw [X_proj_supportFun_neg_one_val, ite_eq_right_iff.mpr fun h ↦ absurd h hω])
      (fun ω hω ↦ by
        rw [Set.notMem_compl_iff] at hω
        rw [X_proj_supportFun_neg_one_val, ite_eq_left_iff.mpr fun h ↦ absurd hω h])).2.2
  norm_num at hmid
  refine ⟨hmid, mad_of_const_abs_sub hZ hmid fun ω ↦ ?_⟩
  rw [X_proj_supportFun_neg_one_val]
  split_ifs <;> norm_num

private lemma X_proj_supportFun_one_of_le_half {α : Set.Icc (0 : ℝ) 1} (hα : α.1 ≤ 1 / 2)
    (ω : ℝ) :
    (X_proj ω).supportFun 1 α = if ω ∈ Set.Ico (0 : ℝ) (1 / 2) then 3 else 2 := by
  by_cases hω : ω ∈ Set.Ico (0 : ℝ) (1 / 2)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h, X_proj_of_mem_Ico hω, stepFuzzy_supportFun_one]
    have hle : α.1 ≤ 1 / 2 + ω := by linarith [(Set.mem_Ico.mp hω).1]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω, X_proj_of_notMem_Ico hω,
      FuzzyConvexBody.supportFun_singleton]
    simp

private lemma X_proj_medians_one_of_le_half {α : Set.Icc (0 : ℝ) 1} (hα : α.1 ≤ 1 / 2) :
    midpointMedian unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α) = 5 / 2 ∧
      mad unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α) = 1 / 2 := by
  have hZ : Measurable (fun ω ↦ (X_proj ω).supportFun 1 α) :=
    measurable_supportFun_at isFuzzyRandomVar_X_proj 1 α
  have hcompl_half : unitIntervalMeasure.real (Set.Ico (0 : ℝ) (1 / 2))ᶜ = 1 / 2 := by
    rw [measureReal_compl measurableSet_Ico, probReal_univ, unitIntervalMeasure_real_Ico_half]
    norm_num
  have hmid := (medians_of_two_value_half hZ measurableSet_Ico.compl hcompl_half 2 3 (by norm_num)
    (fun ω hω ↦ by
      rw [X_proj_supportFun_one_of_le_half hα, ite_eq_right_iff.mpr fun h ↦ absurd h hω])
    (fun ω hω ↦ by
      rw [Set.notMem_compl_iff] at hω
      rw [X_proj_supportFun_one_of_le_half hα, ite_eq_left_iff.mpr fun h ↦ absurd hω h])).2.2
  norm_num at hmid
  refine ⟨hmid, mad_of_const_abs_sub hZ hmid fun ω ↦ ?_⟩
  rw [X_proj_supportFun_one_of_le_half hα]
  split_ifs <;> norm_num

private lemma X_proj_supportFun_one_of_Ioo {α : Set.Icc (0 : ℝ) 1} (hα1 : 1 / 2 < α.1)
    (ω : ℝ) :
    (X_proj ω).supportFun 1 α =
      if ω ∈ Set.Ico (0 : ℝ) (α.1 - 1 / 2) then 0
      else if ω ∈ Set.Ico (α.1 - 1 / 2) (1 / 2) then 3
      else 2 := by
  by_cases h1 : ω ∈ Set.Ico (0 : ℝ) (α.1 - 1 / 2)
  · obtain ⟨h1a, h1b⟩ := Set.mem_Ico.mp h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      X_proj_of_mem_Ico (Set.mem_Ico.mpr ⟨h1a, by linarith [α.2.2]⟩), stepFuzzy_supportFun_one]
    exact ite_eq_right_iff.mpr fun h ↦ by linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h2 : ω ∈ Set.Ico (α.1 - 1 / 2) (1 / 2)
    · obtain ⟨h2a, h2b⟩ := Set.mem_Ico.mp h2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        X_proj_of_mem_Ico (Set.mem_Ico.mpr ⟨by linarith, h2b⟩), stepFuzzy_supportFun_one]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (show α.1 ≤ 1 / 2 + ω by linarith) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, X_proj_of_notMem_Ico (fun h ↦ by
        obtain ⟨ha, hb⟩ := Set.mem_Ico.mp h
        rcases lt_or_ge ω (α.1 - 1 / 2) with hlt | hge
        · exact h1 (Set.mem_Ico.mpr ⟨ha, hlt⟩)
        · exact h2 (Set.mem_Ico.mpr ⟨hge, hb⟩)), FuzzyConvexBody.supportFun_singleton]
      simp

private lemma X_proj_medians_one_of_Ioo {α : Set.Icc (0 : ℝ) 1} (hα1 : 1 / 2 < α.1)
    (hα2 : α.1 < 1) :
    lowerMedian unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α) = 2 ∧
      upperMedian unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α) = 2 ∧
      midpointMedian unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α) = 2 ∧
      mad unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α) = 1 / 2 := by
  have hZ : Measurable (fun ω ↦ (X_proj ω).supportFun 1 α) :=
    measurable_supportFun_at isFuzzyRandomVar_X_proj 1 α
  let c : ℝ := α.1 - 1 / 2
  have hc0 : 0 < c := sub_pos.mpr hα1
  have hc_half : c < 1 / 2 := by dsimp [c]; linarith
  have hmc : unitIntervalMeasure.real (Set.Ico (0 : ℝ) c) = c := by
    rw [unitIntervalMeasure_real_Ico le_rfl hc0.le (by linarith), sub_zero]
  have hmc2 : unitIntervalMeasure.real (Set.Ico c (1 / 2)) = 1 / 2 - c :=
    unitIntervalMeasure_real_Ico hc0.le hc_half.le (by norm_num)
  have hiff : ∀ m : ℝ,
      IsMedian unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α) m ↔
        m ∈ Set.Icc (2 : ℝ) 2 := by
    intro m
    rw [isMedian_iff, Set.Icc_self, Set.mem_singleton_iff]
    refine ⟨fun ⟨hle, hge⟩ ↦ le_antisymm ?_ ?_, ?_⟩
    · by_contra! hm2
      have hsub : {ω | m ≤ (X_proj ω).supportFun 1 α} ⊆ Set.Ico c (1 / 2) := by
        intro ω hω; simp only [X_proj_supportFun_one_of_Ioo hα1, Set.mem_ofPred_eq] at hω
        split_ifs at hω with h1 h2
        · linarith
        · exact h2
        · linarith
      linarith [(measureReal_mono (μ := unitIntervalMeasure) hsub).trans_lt
        (by rw [hmc2]; linarith : unitIntervalMeasure.real (Set.Ico c (1 / 2)) < 1 / 2)]
    · by_contra! hm2
      have hsub : {ω | (X_proj ω).supportFun 1 α ≤ m} ⊆ Set.Ico (0 : ℝ) c := by
        intro ω hω; simp only [X_proj_supportFun_one_of_Ioo hα1, Set.mem_ofPred_eq] at hω
        split_ifs at hω with h1 h2
        · exact h1
        · linarith
        · linarith
      linarith [(measureReal_mono (μ := unitIntervalMeasure) hsub).trans_lt
        (by rw [hmc]; linarith : unitIntervalMeasure.real (Set.Ico (0 : ℝ) c) < 1 / 2)]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · have hsub : (Set.Ico c (1 / 2))ᶜ ⊆ {ω | (X_proj ω).supportFun 1 α ≤ 2} := by
          intro ω hω; simp only [X_proj_supportFun_one_of_Ioo hα1, Set.mem_ofPred_eq]
          split_ifs with h1 h2
          · norm_num
          · exact absurd h2 hω
          · exact le_rfl
        have hcompl : unitIntervalMeasure.real (Set.Ico c (1 / 2))ᶜ = 1 / 2 + c := by
          rw [measureReal_compl measurableSet_Ico, probReal_univ, hmc2]; ring
        exact (by rw [hcompl]; linarith : (1 / 2 : ℝ) ≤ _).trans
          (measureReal_mono (μ := unitIntervalMeasure) hsub)
      · have hsub : (Set.Ico (0 : ℝ) c)ᶜ ⊆ {ω | 2 ≤ (X_proj ω).supportFun 1 α} := by
          intro ω hω; simp only [X_proj_supportFun_one_of_Ioo hα1, Set.mem_ofPred_eq]
          split_ifs with h1 h2
          · exact absurd h1 hω
          · norm_num
          · exact le_rfl
        have hcompl : unitIntervalMeasure.real (Set.Ico (0 : ℝ) c)ᶜ = 1 - c := by
          rw [measureReal_compl measurableSet_Ico, probReal_univ, hmc]
        exact (by rw [hcompl]; linarith : (1 / 2 : ℝ) ≤ _).trans
          (measureReal_mono (μ := unitIntervalMeasure) hsub)
  obtain ⟨hlo, hhi, hmid⟩ := medians_eq_of_isMedian_iff_Icc hZ le_rfl hiff
  norm_num at hmid
  have hmad := mad_eq_of_medians hZ hmid zero_le_one fun m ↦ ?_
  · norm_num at hmad; exact ⟨hlo, hhi, hmid, hmad⟩
  · have habs_val : ∀ ω : ℝ, |(X_proj ω).supportFun 1 α - 2| =
        if ω ∈ Set.Ico (0 : ℝ) c then 2
        else if ω ∈ Set.Ico c (1 / 2) then 1
        else 0 := fun ω ↦ by rw [X_proj_supportFun_one_of_Ioo hα1]; split_ifs <;> norm_num
    rw [isMedian_iff, Set.mem_Icc]
    refine ⟨fun ⟨hle, hge⟩ ↦ ⟨?_, ?_⟩, fun ⟨hm0, hm1⟩ ↦ ⟨?_, ?_⟩⟩
    · by_contra! hm0
      have hsub : {ω | |(X_proj ω).supportFun 1 α - 2| ≤ m} = ∅ := by
        ext ω; simp only [habs_val, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> linarith
      rw [hsub] at hle; norm_num at hle
    · by_contra! hm1
      have hsub : {ω | m ≤ |(X_proj ω).supportFun 1 α - 2|} ⊆ Set.Ico (0 : ℝ) c := by
        intro ω hω; simp only [habs_val, Set.mem_ofPred_eq] at hω
        split_ifs at hω with h1 h2
        · exact h1
        · linarith
        · linarith
      linarith [(measureReal_mono (μ := unitIntervalMeasure) hsub).trans_lt
        (by rw [hmc]; linarith : unitIntervalMeasure.real (Set.Ico (0 : ℝ) c) < 1 / 2)]
    · have hsub : (Set.Ico (0 : ℝ) (1 / 2))ᶜ ⊆ {ω | |(X_proj ω).supportFun 1 α - 2| ≤ m} := by
        intro ω hω; simp only [habs_val, Set.mem_ofPred_eq]
        split_ifs with h1 h2
        · exact absurd ⟨h1.1, h1.2.trans_le hc_half.le⟩ hω
        · exact absurd ⟨hc0.le.trans h2.1, h2.2⟩ hω
        · exact hm0
      have hcompl : unitIntervalMeasure.real (Set.Ico (0 : ℝ) (1 / 2))ᶜ = 1 / 2 := by
        rw [measureReal_compl measurableSet_Ico, probReal_univ, unitIntervalMeasure_real_Ico_half]
        norm_num
      exact hcompl.symm.le.trans (measureReal_mono (μ := unitIntervalMeasure) hsub)
    · have hsub : Set.Ico (0 : ℝ) (1 / 2) ⊆ {ω | m ≤ |(X_proj ω).supportFun 1 α - 2|} := by
        intro ω hω; simp only [habs_val, Set.mem_ofPred_eq]
        split_ifs with h1 h2
        · linarith
        · exact hm1
        · rcases lt_or_ge ω c with hlt | hge
          · exact absurd ⟨hω.1, hlt⟩ h1
          · exact absurd ⟨hge, hω.2⟩ h2
      exact unitIntervalMeasure_real_Ico_half.symm.le.trans
        (measureReal_mono (μ := unitIntervalMeasure) hsub)

private lemma X_proj_supportFun_one_of_eq_one {α : Set.Icc (0 : ℝ) 1} (hα : α.1 = 1) (ω : ℝ) :
    (X_proj ω).supportFun 1 α = if ω ∈ Set.Ico (0 : ℝ) (1 / 2) then 0 else 2 := by
  by_cases hω : ω ∈ Set.Ico (0 : ℝ) (1 / 2)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h, X_proj_of_mem_Ico hω, stepFuzzy_supportFun_one]
    exact ite_eq_right_iff.mpr fun h ↦ by linarith [hω.2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω, X_proj_of_notMem_Ico hω,
      FuzzyConvexBody.supportFun_singleton]
    simp

private lemma X_proj_medians_one_of_eq_one {α : Set.Icc (0 : ℝ) 1} (hα : α.1 = 1) :
    midpointMedian unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α) = 1 ∧
      mad unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α) = 1 := by
  have hZ : Measurable (fun ω ↦ (X_proj ω).supportFun 1 α) :=
    measurable_supportFun_at isFuzzyRandomVar_X_proj 1 α
  have hmid := (medians_of_two_value_half hZ measurableSet_Ico unitIntervalMeasure_real_Ico_half 0 2
    (by norm_num)
    (fun ω hω ↦ by
      rw [X_proj_supportFun_one_of_eq_one hα, ite_eq_left_iff.mpr fun h ↦ absurd hω h])
    (fun ω hω ↦ by
      rw [X_proj_supportFun_one_of_eq_one hα, ite_eq_right_iff.mpr fun h ↦ absurd h hω])).2.2
  norm_num at hmid
  refine ⟨hmid, mad_of_const_abs_sub hZ hmid fun ω ↦ ?_⟩
  rw [X_proj_supportFun_one_of_eq_one hα]
  split_ifs <;> norm_num

/-- Every directional/level projection of `X_proj` has strictly positive MAD (`≥ 1/2`), so no
division by zero occurs in `projectionOutlier`. -/
theorem mad_pos_X_proj (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) :
    0 < mad unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun u α) := by
  rcases sphere_real_cases u with hu1 | hu_neg1
  · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu1
    rw [hu_eq]
    rcases le_or_gt α.1 (1 / 2) with h1 | h1
    · rw [(X_proj_medians_one_of_le_half h1).2]; norm_num
    · rcases lt_or_eq_of_le α.2.2 with h2 | h2
      · rw [(X_proj_medians_one_of_Ioo h1 h2).2.2.2]; norm_num
      · rw [(X_proj_medians_one_of_eq_one h2).2]; norm_num
  · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu_neg1
    rw [hu_eq, (X_proj_medians_neg_one α).2]
    norm_num

/-- **Counterexample to unregularized $\mathrm{med}_{Si}$ realizability**: no `A :
FuzzyConvexBody ℝ`
satisfies `A.supportFun u α = midpointMedian unitIntervalMeasure (s_{X_proj}(u, α))` for all
`(u, α)`, because `α ↦ midpointMedian P (s_{X_proj}(1, α))` jumps from `2` on `(1/2, 1)` to `1`
at `α = 1`, violating Ming left-continuity at `α = 1`. -/
theorem not_exists_unregularized_sinova_X_proj :
    ¬ ∃ A : FuzzyConvexBody ℝ, ∀ (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1),
      A.supportFun u α =
        midpointMedian unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun u α) := by
  rintro ⟨A, hA⟩
  let u₁ : Metric.sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  let α₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let α_half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlim := A.tendsto_supportFun_nhdsWithin_Iio 1 (by norm_num : 0 < α₁.1)
  have hval_one : A.supportFun 1 α₁ = 1 := by
    have h1 := hA u₁ α₁
    rw [(X_proj_medians_one_of_eq_one rfl).1] at h1
    exact h1
  have hev : ∀ᶠ β in 𝓝[<] α₁, A.supportFun 1 β = 2 := by
    filter_upwards [Ioo_mem_nhdsLT (show α_half < α₁ from
      Subtype.mk_lt_mk.mpr (by norm_num))] with β hβ
    have h1 := hA u₁ β
    rw [(X_proj_medians_one_of_Ioo hβ.1 hβ.2).2.2.1] at h1
    exact h1
  have hlim2 : Tendsto (A.supportFun 1) (𝓝[<] α₁) (nhds 2) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have : (𝓝[<] α₁).NeBot := neBot_nhdsWithin_Iio_one
  have heq : A.supportFun 1 α₁ = 2 := tendsto_nhds_unique hlim hlim2
  linarith

/-- Minimax witness `B_proj : FuzzyConvexBody ℝ` with `l _ := 1` and
`u α := if α.1 ≤ 1 / 2 then 5 / 2 else 5 / 3`. -/
def B_proj : FuzzyConvexBody ℝ :=
  twoStepFuzzy 1 (5 / 2) (5 / 3) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩

private lemma B_proj_supportFun_one (α : Set.Icc (0 : ℝ) 1) :
    B_proj.supportFun 1 α = if α.1 ≤ 1 / 2 then 5 / 2 else 5 / 3 :=
  twoStepFuzzy_supportFun_one (by norm_num) (by norm_num) α

private lemma B_proj_supportFun_neg_one (α : Set.Icc (0 : ℝ) 1) :
    B_proj.supportFun (-1) α = -1 :=
  twoStepFuzzy_supportFun_neg_one (by norm_num) (by norm_num) α

private lemma projectionOutlier_B_proj :
    projectionOutlier B_proj X_proj unitIntervalMeasure = ENNReal.ofReal (2 / 3) := by
  rw [projectionOutlier_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ iSup_le fun α ↦ ?_
    rcases sphere_real_cases u with hu1 | hu_neg1
    · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu1
      rw [hu_eq]
      rcases le_or_gt α.1 (1 / 2) with h1 | h1
      · obtain ⟨hm, hmad⟩ := X_proj_medians_one_of_le_half h1
        rw [hm, hmad, B_proj_supportFun_one, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        simp
      · rcases lt_or_eq_of_le α.2.2 with h2 | h2
        · obtain ⟨_, _, hm, hmad⟩ := X_proj_medians_one_of_Ioo h1 h2
          rw [hm, hmad, B_proj_supportFun_one,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1)]
          have hnum : |5 / 3 - (2 : ℝ)| = 1 / 3 := by norm_num
          rw [hnum, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          norm_num
        · obtain ⟨hm, hmad⟩ := X_proj_medians_one_of_eq_one h2
          rw [hm, hmad, B_proj_supportFun_one,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h1)]
          have hnum : |5 / 3 - (1 : ℝ)| = 2 / 3 := by norm_num
          rw [hnum, ENNReal.ofReal_one, div_one]
    · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu_neg1
      obtain ⟨hm, hmad⟩ := X_proj_medians_neg_one α
      rw [hu_eq, hm, hmad, B_proj_supportFun_neg_one]
      simp
  · let u₁ : Metric.sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    let α₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    refine le_iSup_of_le u₁ (le_iSup_of_le α₁ ?_)
    obtain ⟨hm, hmad⟩ := X_proj_medians_one_of_eq_one (α := α₁) rfl
    rw [hm, hmad, B_proj_supportFun_one]
    have hnot : ¬ (α₁.1 ≤ 1 / 2) := by norm_num [α₁]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hnum : |5 / 3 - (1 : ℝ)| = 2 / 3 := by norm_num
    rw [hnum, ENNReal.ofReal_one, div_one]

private lemma le_projectionOutlier_X_proj (U : FuzzyConvexBody ℝ) :
    ENNReal.ofReal (2 / 3) ≤ projectionOutlier U X_proj unitIntervalMeasure := by
  let u₁ : Metric.sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  let α₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  by_cases hU : 5 / 3 ≤ U.supportFun 1 α₁
  · rw [projectionOutlier_def]
    refine le_iSup_of_le u₁ (le_iSup_of_le α₁ ?_)
    obtain ⟨hm, hmad⟩ := X_proj_medians_one_of_eq_one (α := α₁) rfl
    rw [hm, hmad, ENNReal.ofReal_one, div_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (by linarith)]
    linarith
  · push Not at hU
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (if ε = ⊤ then 1 else ε.toReal / 2) (1 / 6)
    have hδ : 0 < δ := by
      dsimp only [δ]
      refine lt_min ?_ (by norm_num)
      split_ifs with htop
      · exact zero_lt_one
      · exact half_pos (ENNReal.toReal_pos hε.ne' htop)
    have hδ_sixth : δ ≤ 1 / 6 := min_le_right _ _
    have hδ_le : ENNReal.ofReal (2 * δ) ≤ ε := by
      refine (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)).trans ?_
      split_ifs with htop
      · simp [htop]
      · have hmul : 2 * (ε.toReal / 2) = ε.toReal := by ring
        rw [hmul, ENNReal.ofReal_toReal htop]
    have hlim := U.tendsto_supportFun_nhdsWithin_Iio 1 (by norm_num : 0 < α₁.1)
    let α_half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have : (𝓝[<] α₁).NeBot := neBot_nhdsWithin_Iio_one
    obtain ⟨β, hβ_lt_val, hβ_gt_half, hβ_lt_one⟩ :=
      ((hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).and
        (Ioo_mem_nhdsLT (show α_half < α₁ from Subtype.mk_lt_mk.mpr (by norm_num)))).exists
    obtain ⟨_, _, hm, hmad⟩ := X_proj_medians_one_of_Ioo hβ_gt_half hβ_lt_one
    have hterm_le : ENNReal.ofReal |U.supportFun u₁ β - midpointMedian unitIntervalMeasure
        (fun ω ↦ (X_proj ω).supportFun u₁ β)| /
        ENNReal.ofReal (mad unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun u₁ β)) ≤
        projectionOutlier U X_proj unitIntervalMeasure := by
      rw [projectionOutlier_def]
      exact le_iSup_of_le u₁ (le_iSup_of_le β le_rfl)
    have hterm_eq : ENNReal.ofReal |U.supportFun u₁ β - midpointMedian unitIntervalMeasure
        (fun ω ↦ (X_proj ω).supportFun u₁ β)| /
        ENNReal.ofReal (mad unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun u₁ β)) =
        ENNReal.ofReal (2 * |U.supportFun 1 β - 2|) := by
      change ENNReal.ofReal |U.supportFun 1 β - midpointMedian unitIntervalMeasure
        (fun ω ↦ (X_proj ω).supportFun 1 β)| /
        ENNReal.ofReal (mad unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 β)) = _
      rw [hm, hmad, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      congr 1; ring
    have h23_le : ENNReal.ofReal (2 / 3) ≤
        ENNReal.ofReal (2 * |U.supportFun 1 β - 2|) + ENNReal.ofReal (2 * δ) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have habs_ge : 2 - (5 / 3 + δ) ≤ |U.supportFun 1 β - 2| := by
        rw [abs_of_neg (by linarith)]
        linarith
      linarith
    exact h23_le.trans (add_le_add (hterm_eq ▸ hterm_le) hδ_le)

/-- `B_proj` is a global maximizer of `fuzzyProjectionDepth` for `X_proj`. -/
theorem B_proj_mem_depthMedianSet_fuzzyProjectionDepth :
    B_proj ∈ depthMedianSet fuzzyProjectionDepth X_proj unitIntervalMeasure := by
  rw [mem_depthMedianSet_iff]
  intro U
  rw [fuzzyProjectionDepth_def, fuzzyProjectionDepth_def]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [ne_eq, ENNReal.inv_eq_top]
    exact (zero_lt_one.trans_le (self_le_add_right 1 _)).ne'
  · rw [ENNReal.inv_le_inv, projectionOutlier_B_proj]
    gcongr
    exact le_projectionOutlier_X_proj U

/-- `B_proj` does not belong to `supportMedianSet X_proj unitIntervalMeasure`. -/
theorem B_proj_notMem_supportMedianSet :
    B_proj ∉ supportMedianSet X_proj unitIntervalMeasure := by
  rw [mem_supportMedianSet_iff, not_forall]
  refine ⟨⟨1, by simp⟩, ?_⟩
  rw [not_forall]
  refine ⟨⟨3 / 4, by norm_num, by norm_num⟩, ?_⟩
  rw [B_proj_supportFun_one]
  have hnot : ¬ ((3 / 4 : ℝ) ≤ 1 / 2) := by norm_num
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    medianSet_eq_Icc (measurable_supportFun_at isFuzzyRandomVar_X_proj 1 _), Set.mem_Icc]
  have hlo := (X_proj_medians_one_of_Ioo (α := ⟨3 / 4, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num)).1
  rintro ⟨h1, _⟩
  linarith

/-- `sinovaMedian X_proj unitIntervalMeasure isFuzzyRandomVar_X_proj` does not maximize
`fuzzyProjectionDepth`. -/
theorem sinovaMedian_X_proj_notMem_depthMedianSet :
    sinovaMedian X_proj unitIntervalMeasure isFuzzyRandomVar_X_proj ∉
      depthMedianSet fuzzyProjectionDepth X_proj unitIntervalMeasure := by
  intro hmem
  rw [mem_depthMedianSet_iff] at hmem
  have hle := hmem B_proj
  rw [fuzzyProjectionDepth_def, fuzzyProjectionDepth_def, projectionOutlier_B_proj] at hle
  let A_si := sinovaMedian X_proj unitIntervalMeasure isFuzzyRandomVar_X_proj
  let α₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let α_half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hSi_mem :=
    sinovaMedian_mem_supportMedianSet X_proj unitIntervalMeasure isFuzzyRandomVar_X_proj
  rw [mem_supportMedianSet_iff] at hSi_mem
  have hev : ∀ᶠ β in 𝓝[<] α₁, A_si.supportFun 1 β = 2 := by
    filter_upwards [Ioo_mem_nhdsLT (show α_half < α₁ from
      Subtype.mk_lt_mk.mpr (by norm_num))] with β hβ
    have hb := hSi_mem ⟨1, by simp⟩ β
    rw [medianSet_eq_Icc (measurable_supportFun_at isFuzzyRandomVar_X_proj 1 β), Set.mem_Icc] at hb
    obtain ⟨hlo, hhi, _, _⟩ := X_proj_medians_one_of_Ioo hβ.1 hβ.2
    exact le_antisymm (hb.2.trans hhi.le) (hlo.ge.trans hb.1)
  have : (𝓝[<] α₁).NeBot := neBot_nhdsWithin_Iio_one
  have hSi_val : A_si.supportFun 1 α₁ = 2 :=
    tendsto_nhds_unique (A_si.tendsto_supportFun_nhdsWithin_Iio 1 (by norm_num : 0 < α₁.1))
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hout_ge : ENNReal.ofReal 1 ≤ projectionOutlier A_si X_proj unitIntervalMeasure := by
    rw [projectionOutlier_def]
    refine le_iSup_of_le ⟨1, by simp⟩ (le_iSup_of_le α₁ ?_)
    change ENNReal.ofReal |A_si.supportFun 1 α₁ -
      midpointMedian unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α₁)| /
      ENNReal.ofReal (mad unitIntervalMeasure (fun ω ↦ (X_proj ω).supportFun 1 α₁)) ≥ _
    obtain ⟨hm, hmad⟩ := X_proj_medians_one_of_eq_one (α := α₁) rfl
    rw [hSi_val, hm, hmad]
    norm_num
  have hle_real : ((1 + projectionOutlier A_si X_proj unitIntervalMeasure)⁻¹).toReal ≤
      ((1 + ENNReal.ofReal 1)⁻¹).toReal := by
    refine ENNReal.toReal_mono ?_ (ENNReal.inv_le_inv.mpr (by gcongr))
    rw [ne_eq, ENNReal.inv_eq_top]
    norm_num
  have hnum1 : ((1 + ENNReal.ofReal (2 / 3))⁻¹).toReal = 3 / 5 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hnum2 : ((1 + ENNReal.ofReal 1)⁻¹).toReal = 1 / 2 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

/-- **Counterexample to literal Proposition 4.6 (Eq. (15))** (inclusion direction):
`depthMedianSet fuzzyProjectionDepth X_proj P` is NOT a subset of `supportMedianSet X_proj P`. -/
theorem not_depthMedianSet_fuzzyProjectionDepth_subset_supportMedianSet_X_proj :
    ¬ (depthMedianSet fuzzyProjectionDepth X_proj unitIntervalMeasure ⊆
      supportMedianSet X_proj unitIntervalMeasure) :=
  fun hsub ↦ B_proj_notMem_supportMedianSet (hsub B_proj_mem_depthMedianSet_fuzzyProjectionDepth)

/-- **Counterexample to literal Proposition 4.6 (Eq. (15))** (singleton equality):
`depthMedianSet fuzzyProjectionDepth X_proj P ≠ {sinovaMedian X_proj P isFuzzyRandomVar_X_proj}`. -/
theorem depthMedianSet_fuzzyProjectionDepth_ne_singleton_sinovaMedian_X_proj :
    depthMedianSet fuzzyProjectionDepth X_proj unitIntervalMeasure ≠
      {sinovaMedian X_proj unitIntervalMeasure isFuzzyRandomVar_X_proj} := by
  intro heq
  have hmem := B_proj_mem_depthMedianSet_fuzzyProjectionDepth
  rw [heq, Set.mem_singleton_iff] at hmem
  exact B_proj_notMem_supportMedianSet
    (hmem ▸ sinovaMedian_mem_supportMedianSet X_proj unitIntervalMeasure isFuzzyRandomVar_X_proj)

end ProjectionDepthCounterexample

section NonDegenerateZeroMadCounterexample

/-- Uniform probability measure `(1/3, 1/3, 1/3)` on `Fin 3`. -/
def threePointUniformMeasure : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • Measure.count

/-- `threePointUniformMeasure` is a probability measure on `Fin 3`. -/
instance instIsProbabilityMeasureThreePointUniform :
    IsProbabilityMeasure threePointUniformMeasure := by
  refine ⟨?_⟩
  simp only [threePointUniformMeasure, smul_apply, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Fuzzy random variable `X_mad` on `Fin 3` taking values
`(singleton 0, singleton 1, singleton 1)`. -/
def X_mad (i : Fin 3) : FuzzyConvexBody ℝ :=
  if i = 0 then FuzzyConvexBody.singleton 0 else FuzzyConvexBody.singleton 1

/-- `X_mad` is a fuzzy random variable on `Fin 3`. -/
theorem isFuzzyRandomVar_X_mad : IsFuzzyRandomVar X_mad :=
  fun _ _ ↦ trivial

/-- `X_mad` is non-degenerate under `threePointUniformMeasure`. -/
theorem isNonDegenerate_X_mad : IsNonDegenerateFuzzyRV X_mad threePointUniformMeasure := by
  refine ⟨isFuzzyRandomVar_X_mad, ?_⟩
  rintro ⟨A, hA⟩
  have hnull : threePointUniformMeasure {i | X_mad i ≠ A} = 0 := ae_iff.mp hA
  have h0_eq : X_mad 0 = A := by
    by_contra hne
    have hpos : threePointUniformMeasure ({0} : Set (Fin 3)) ≠ 0 := by
      simp [threePointUniformMeasure]
    exact hpos (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans hnull.le)
      bot_le)
  have h1_eq : X_mad 1 = A := by
    by_contra hne
    have hpos : threePointUniformMeasure ({1} : Set (Fin 3)) ≠ 0 := by
      simp [threePointUniformMeasure]
    exact hpos (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans hnull.le)
      bot_le)
  have h01 : FuzzyConvexBody.singleton (0 : ℝ) = FuzzyConvexBody.singleton 1 := by
    simpa [X_mad] using h0_eq.trans h1_eq.symm
  exact zero_ne_one (FuzzyConvexBody.singleton_injective h01)

private lemma threePointUniformMeasure_real_ge_two_thirds {S : Set (Fin 3)}
    (h1 : (1 : Fin 3) ∈ S) (h2 : (2 : Fin 3) ∈ S) :
    2 / 3 ≤ threePointUniformMeasure.real S := by
  have hsub : ({1, 2} : Set (Fin 3)) ⊆ S := by rintro x (rfl | rfl) <;> assumption
  have hfin : ({1, 2} : Set (Fin 3)) = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by simp
  have hpair : threePointUniformMeasure.real ({1, 2} : Set (Fin 3)) = 2 / 3 := by
    rw [hfin, threePointUniformMeasure, Measure.real, smul_apply, smul_eq_mul,
      Measure.count_apply_finset]
    norm_num
  exact hpair.symm.le.trans (measureReal_mono hsub)

private lemma threePointUniformMeasure_real_le_one_third {S : Set (Fin 3)}
    (h1 : (1 : Fin 3) ∉ S) (h2 : (2 : Fin 3) ∉ S) :
    threePointUniformMeasure.real S ≤ 1 / 3 := by
  have hsub : S ⊆ ({0} : Set (Fin 3)) := fun x hx ↦ by
    fin_cases x
    · exact Set.mem_singleton 0
    · exact (h1 hx).elim
    · exact (h2 hx).elim
  have hsing : threePointUniformMeasure.real ({0} : Set (Fin 3)) = 1 / 3 := by
    simp [threePointUniformMeasure, Measure.real]
  exact (measureReal_mono hsub).trans hsing.le

private lemma medians_fin3_two_one {Z : Fin 3 → ℝ} {v : ℝ} (h1 : Z 1 = v) (h2 : Z 2 = v) :
    lowerMedian threePointUniformMeasure Z = v ∧
      upperMedian threePointUniformMeasure Z = v ∧
      midpointMedian threePointUniformMeasure Z = v := by
  have hZ : Measurable Z := Measurable.of_discrete
  have hmed := medians_eq_of_isMedian_iff_Icc (P := threePointUniformMeasure) (a := v) (b := v)
    hZ le_rfl fun m ↦ ?_
  · refine ⟨hmed.1, hmed.2.1, ?_⟩
    rw [hmed.2.2]
    ring
  · rw [isMedian_iff, Set.Icc_self, Set.mem_singleton_iff]
    refine ⟨fun ⟨hle, hge⟩ ↦ le_antisymm ?_ ?_, fun hm ↦ ?_⟩
    · by_contra! hvm
      linarith [(threePointUniformMeasure_real_le_one_third
        (S := {i | m ≤ Z i}) (by simp [h1, not_le.mpr hvm])
        (by simp [h2, not_le.mpr hvm])).trans_lt (by norm_num : (1 / 3 : ℝ) < 1 / 2)]
    · by_contra! hmv
      linarith [(threePointUniformMeasure_real_le_one_third
        (S := {i | Z i ≤ m}) (by simp [h1, not_le.mpr hmv])
        (by simp [h2, not_le.mpr hmv])).trans_lt (by norm_num : (1 / 3 : ℝ) < 1 / 2)]
    · subst hm
      exact ⟨(by norm_num : (1 / 2 : ℝ) ≤ 2 / 3).trans
          (threePointUniformMeasure_real_ge_two_thirds (by simp [h1]) (by simp [h2])),
        (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3).trans
          (threePointUniformMeasure_real_ge_two_thirds (by simp [h1]) (by simp [h2]))⟩

/-- **Counterexample to proof step "non-degenerate implies `MAD > 0`"** (Section 4):
For every `(u, α)`, `(X_mad i).supportFun u α` has a unique median (`lowerMedian = upperMedian`),
yet `mad threePointUniformMeasure (fun i ↦ (X_mad i).supportFun u α) = 0`. -/
theorem mad_eq_zero_of_nonDegenerate_threePoint
    (u : Metric.sphere (0 : ℝ) 1) (α : Set.Icc (0 : ℝ) 1) :
    lowerMedian threePointUniformMeasure (fun i ↦ (X_mad i).supportFun u α) =
        upperMedian threePointUniformMeasure (fun i ↦ (X_mad i).supportFun u α) ∧
      mad threePointUniformMeasure (fun i ↦ (X_mad i).supportFun u α) = 0 := by
  let c : ℝ := inner ℝ (1 : ℝ) (u : ℝ)
  have h1 : (X_mad 1).supportFun u α = c := by simp [X_mad, c]
  have h2 : (X_mad 2).supportFun u α = c := by simp [X_mad, c]
  obtain ⟨hlo, hhi, hmid⟩ :=
    medians_fin3_two_one (Z := fun i ↦ (X_mad i).supportFun u α) h1 h2
  refine ⟨hlo.trans hhi.symm, ?_⟩
  rw [mad_def, hmid]
  exact (medians_fin3_two_one (Z := fun i ↦ |(X_mad i).supportFun u α - c|)
    (by simp [h1]) (by simp [h2])).2.2

end NonDegenerateZeroMadCounterexample

section GrzegorzewskiZeroLevelCounterexample

/-- Step-shaped fuzzy number on `ℝ` with `α`-cuts `[0, 2]` for `α ≤ θ` and `{0}` for `α > θ`. -/
def stepFuzzyZero (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : FuzzyConvexBody ℝ :=
  twoStepFuzzy 0 2 0 θ le_rfl (by norm_num) hθ

private lemma stepFuzzyZero_supportFun_one {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    (α : Set.Icc (0 : ℝ) 1) :
    (stepFuzzyZero θ hθ).supportFun 1 α = if α.1 ≤ θ then 2 else 0 :=
  twoStepFuzzy_supportFun_one le_rfl (by norm_num) α

private lemma stepFuzzyZero_supportFun_neg_one {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    (α : Set.Icc (0 : ℝ) 1) :
    (stepFuzzyZero θ hθ).supportFun (-1) α = 0 := by
  rw [stepFuzzyZero, twoStepFuzzy_supportFun_neg_one, neg_zero]

/-- Fuzzy random variable `X_greg` on `(ℝ, unitIntervalMeasure)`: `stepFuzzyZero ω` on `(0, 1/2)`
and `FuzzyConvexBody.singleton 0` otherwise. -/
def X_greg (ω : ℝ) : FuzzyConvexBody ℝ :=
  if h : 0 < ω ∧ ω < 1 / 2 then
    stepFuzzyZero ω (Set.mem_Ioo.mpr ⟨h.1, by linarith [h.2]⟩)
  else FuzzyConvexBody.singleton 0

private lemma X_greg_of_mem_Ioo {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    X_greg ω = stepFuzzyZero ω
      (Set.mem_Ioo.mpr ⟨(Set.mem_Ioo.mp hω).1, by linarith [(Set.mem_Ioo.mp hω).2]⟩) := by
  dsimp only [X_greg]
  split_ifs with h
  · rfl
  · exact absurd (Set.mem_Ioo.mp hω) h

private lemma X_greg_of_notMem_Ioo {ω : ℝ} (hω : ω ∉ Set.Ioo (0 : ℝ) (1 / 2)) :
    X_greg ω = FuzzyConvexBody.singleton 0 := by
  dsimp only [X_greg]
  split_ifs with h
  · exact absurd (Set.mem_Ioo.mpr h) hω
  · rfl

private lemma stepFuzzyZero_alphaCutBody_eq_Icc_two {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {α : Set.Icc (0 : ℝ) 1} (hα : α.1 ≤ θ) :
    (stepFuzzyZero θ hθ).alphaCutBody α =
      ⟨Set.Icc (0 : ℝ) 2, convex_Icc 0 2, isCompact_Icc, ⟨0, by norm_num, by norm_num⟩⟩ := by
  apply ConvexBody.ext
  rw [FuzzyConvexBody.coe_alphaCutBody_real, stepFuzzyZero_supportFun_one,
    stepFuzzyZero_supportFun_neg_one, ite_eq_left_iff.mpr fun h ↦ absurd hα h, neg_zero]
  rfl

private lemma stepFuzzyZero_alphaCutBody_eq_singleton_zero {θ : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {α : Set.Icc (0 : ℝ) 1} (hα : ¬ (α.1 ≤ θ)) :
    (stepFuzzyZero θ hθ).alphaCutBody α = (FuzzyConvexBody.singleton (0 : ℝ)).alphaCutBody α := by
  apply ConvexBody.ext
  rw [FuzzyConvexBody.coe_alphaCutBody_real, FuzzyConvexBody.coe_alphaCutBody_singleton,
    stepFuzzyZero_supportFun_one, stepFuzzyZero_supportFun_neg_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h hα, neg_zero, Set.Icc_self]

/-- `X_greg` is a fuzzy random variable (`L^0[F_c(ℝ)]`). -/
theorem isFuzzyRandomVar_X_greg : IsFuzzyRandomVar X_greg := by
  intro α
  let C_big : ConvexBody ℝ :=
    ⟨Set.Icc (0 : ℝ) 2, convex_Icc 0 2, isCompact_Icc, ⟨0, by norm_num, by norm_num⟩⟩
  let C_zero : ConvexBody ℝ := (FuzzyConvexBody.singleton (0 : ℝ)).alphaCutBody α
  rcases eq_or_lt_of_le α.2.1 with hα0 | hα_pos
  · refine isRandomCompactBody_of_two_pieces (fun ω ↦ (X_greg ω).alphaCutBody α)
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1 / 2)) C_big C_zero
      (fun ω hω ↦ ?_) (fun ω hω ↦ by rw [X_greg_of_notMem_Ioo hω])
    rw [X_greg_of_mem_Ioo hω]
    exact stepFuzzyZero_alphaCutBody_eq_Icc_two (by linarith [(Set.mem_Ioo.mp hω).1])
  · let b : ℝ := min α.1 (1 / 2)
    refine isRandomCompactBody_of_two_pieces (fun ω ↦ (X_greg ω).alphaCutBody α)
      (measurableSet_Ico (a := b) (b := 1 / 2)) C_big C_zero (fun ω hω ↦ ?_) (fun ω hω ↦ ?_)
    · obtain ⟨hωb, hωh⟩ := Set.mem_Ico.mp hω
      have hb_lt : b < 1 / 2 := lt_of_le_of_lt hωb hωh
      have hα_le : α.1 ≤ ω := by
        rcases le_or_gt α.1 (1 / 2) with hle | hgt
        · exact (min_eq_left hle) ▸ hωb
        · exfalso; dsimp [b] at hb_lt; rw [min_eq_right hgt.le] at hb_lt; exact lt_irrefl _ hb_lt
      rw [X_greg_of_mem_Ioo (Set.mem_Ioo.mpr ⟨hα_pos.trans_le hα_le, hωh⟩)]
      exact stepFuzzyZero_alphaCutBody_eq_Icc_two hα_le
    · by_cases hω_ioo : ω ∈ Set.Ioo (0 : ℝ) (1 / 2)
      · rw [X_greg_of_mem_Ioo hω_ioo]
        refine stepFuzzyZero_alphaCutBody_eq_singleton_zero (not_le.mpr ?_)
        have hlt_b : ω < b := not_le.mp fun hbe ↦ hω ⟨hbe, (Set.mem_Ioo.mp hω_ioo).2⟩
        exact hlt_b.trans_le (min_le_left _ _)
      · rw [X_greg_of_notMem_Ioo hω_ioo]

private lemma X_greg_supportFun_one_val (α : Set.Icc (0 : ℝ) 1) (ω : ℝ) :
    (X_greg ω).supportFun 1 α =
      if ω ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ α.1 ≤ ω then 2 else 0 := by
  by_cases hω : ω ∈ Set.Ioo (0 : ℝ) (1 / 2)
  · rw [X_greg_of_mem_Ioo hω, stepFuzzyZero_supportFun_one]
    by_cases hαω : α.1 ≤ ω
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hαω h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hαω⟩ h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαω,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hαω]
  · rw [X_greg_of_notMem_Ioo hω, FuzzyConvexBody.supportFun_singleton,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hω]
    simp

/-- For every `α > 0`, `upperMedian unitIntervalMeasure (s_{X_greg}(1, α)) = 0`. -/
theorem upperMedian_X_greg_one_of_pos {α : Set.Icc (0 : ℝ) 1} (hα : 0 < α.1) :
    upperMedian unitIntervalMeasure (fun ω ↦ (X_greg ω).supportFun 1 α) = 0 := by
  have hZ : Measurable (fun ω ↦ (X_greg ω).supportFun 1 α) :=
    measurable_supportFun_at isFuzzyRandomVar_X_greg 1 α
  refine upperMedian_eq_of_mem_of_forall_gt hZ ?_ ?_
  · rw [isMedian_iff]
    have hge : {ω | (0 : ℝ) ≤ (X_greg ω).supportFun 1 α} = Set.univ := by
      ext ω; simp only [X_greg_supportFun_one_val, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      split_ifs <;> norm_num
    have hle_sub : (Set.Icc (α.1) (1 / 2))ᶜ ⊆ {ω | (X_greg ω).supportFun 1 α ≤ 0} := by
      intro ω hω; simp only [X_greg_supportFun_one_val, Set.mem_ofPred_eq]
      split_ifs with hcond
      · exact absurd ⟨hcond.2, (Set.mem_Ioo.mp hcond.1).2.le⟩ hω
      · exact le_rfl
    have hcompl_ge : 1 / 2 ≤ unitIntervalMeasure.real (Set.Icc (α.1) (1 / 2))ᶜ := by
      rw [measureReal_compl measurableSet_Icc, probReal_univ]
      rcases le_or_gt α.1 (1 / 2) with h1 | h1
      · rw [unitIntervalMeasure_real_Icc hα.le h1 (by norm_num)]; linarith
      · rw [Set.Icc_eq_empty_of_lt h1, measureReal_empty]; norm_num
    rw [hge, probReal_univ]
    exact ⟨hcompl_ge.trans (measureReal_mono (μ := unitIntervalMeasure) hle_sub), by norm_num⟩
  · intro x hx hmed
    rw [isMedian_iff] at hmed
    have hsub : {ω | x ≤ (X_greg ω).supportFun 1 α} ⊆ Set.Icc (α.1) (1 / 2) := by
      intro ω hω; simp only [X_greg_supportFun_one_val, Set.mem_ofPred_eq] at hω
      split_ifs at hω with hcond
      · exact ⟨hcond.2, (Set.mem_Ioo.mp hcond.1).2.le⟩
      · linarith
    have hlt : unitIntervalMeasure.real (Set.Icc (α.1) (1 / 2)) < 1 / 2 := by
      rcases le_or_gt α.1 (1 / 2) with h1 | h1
      · rw [unitIntervalMeasure_real_Icc hα.le h1 (by norm_num)]; linarith
      · rw [Set.Icc_eq_empty_of_lt h1, measureReal_empty]; norm_num
    linarith [measureReal_mono (μ := unitIntervalMeasure) hsub]

/-- At `α = 0`, `upperMedian unitIntervalMeasure (s_{X_greg}(1, 0)) = 2`. -/
theorem upperMedian_X_greg_one_zero :
    upperMedian unitIntervalMeasure
      (fun ω ↦ (X_greg ω).supportFun 1 ⟨0, le_rfl, zero_le_one⟩) = 2 := by
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hZ : Measurable (fun ω ↦ (X_greg ω).supportFun 1 α₀) :=
    measurable_supportFun_at isFuzzyRandomVar_X_greg 1 α₀
  have hcompl_half : unitIntervalMeasure.real (Set.Ioo (0 : ℝ) (1 / 2))ᶜ = 1 / 2 := by
    rw [measureReal_compl measurableSet_Ioo, probReal_univ,
      unitIntervalMeasure_real_Ioo le_rfl (by norm_num) (by norm_num)]
    norm_num
  exact (medians_of_two_value_half hZ measurableSet_Ioo.compl hcompl_half 0 2 (by norm_num)
    (fun ω hω ↦ by
      rw [Set.mem_compl_iff] at hω
      rw [X_greg_supportFun_one_val, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hω])
    (fun ω hω ↦ by
      rw [Set.notMem_compl_iff] at hω
      rw [X_greg_supportFun_one_val,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, (Set.mem_Ioo.mp hω).1.le⟩ h])).2.1

/-- **Counterexample to unregularized Eq. (8) at `α = 0`**:
No `A : FuzzyConvexBody ℝ` has `α`-level sets equal to
`Set.Icc (lowerMedian P (fun ω ↦ -(X_greg ω).supportFun (-1) α))`
`(upperMedian P (fun ω ↦ (X_greg ω).supportFun 1 α))` for all `α ∈ [0, 1]`, because right-continuity
of `A.supportFun 1` at `0` fails. -/
theorem not_exists_grzegorzewski_zero_cut_eq :
    ¬ ∃ A : FuzzyConvexBody ℝ, ∀ α : Set.Icc (0 : ℝ) 1,
      (A.alphaCutBody α : Set ℝ) =
        Set.Icc
          (lowerMedian unitIntervalMeasure (fun ω ↦ -(X_greg ω).supportFun (-1) α))
          (upperMedian unitIntervalMeasure (fun ω ↦ (X_greg ω).supportFun 1 α)) := by
  rintro ⟨A, hA⟩
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hsup : ∀ α : Set.Icc (0 : ℝ) 1,
      A.supportFun 1 α = upperMedian unitIntervalMeasure (fun ω ↦ (X_greg ω).supportFun 1 α) := by
    intro α
    rw [A.supportFun_one_eq_sSup, hA α]
    refine csSup_Icc ?_
    have hle : lowerMedian unitIntervalMeasure (fun ω ↦ -(X_greg ω).supportFun (-1) α) ≤
        lowerMedian unitIntervalMeasure (fun ω ↦ (X_greg ω).supportFun 1 α) :=
      lowerMedian_mono (P := unitIntervalMeasure)
        (measurable_supportFun_at isFuzzyRandomVar_X_greg (-1) α).neg
        (measurable_supportFun_at isFuzzyRandomVar_X_greg 1 α) fun ω ↦
          (X_greg ω).neg_supportFun_neg_one_le_supportFun_one α
    exact hle.trans lowerMedian_le_upperMedian
  have h0 : A.supportFun 1 α₀ = 2 := (hsup α₀).trans upperMedian_X_greg_one_zero
  have hev : ∀ᶠ α in 𝓝[>] α₀, A.supportFun 1 α = 0 := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact (hsup α).trans (upperMedian_X_greg_one_of_pos hα)
  have hlim0 : Tendsto (A.supportFun 1) (𝓝[>] α₀) (nhds 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have : (𝓝[>] α₀).NeBot := neBot_nhdsWithin_Ioi_zero
  have heq : A.supportFun 1 α₀ = 0 :=
    tendsto_nhds_unique (A.tendsto_supportFun_nhdsWithin_Ioi_zero 1) hlim0
  linarith

end GrzegorzewskiZeroLevelCounterexample

section SimplicialNonUniqueMedianCounterexample

private def plateauGaussianCdf : ℝ → ℝ :=
  ProbabilityTheory.plateauCdf (cdf (gaussianReal 0 1)) 0 1

private lemma isCdf_plateauGaussianCdf : ProbabilityTheory.IsCdf plateauGaussianCdf :=
  instIsCdfPlateauCdf (F := cdf (gaussianReal 0 1)) 0 1

private lemma continuous_plateauGaussianCdf : Continuous plateauGaussianCdf := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact continuous_plateauCdf (Measure.continuous_cdf_of_noAtoms _) 0 1

/-- Probability measure on `ℝ` with CDF `plateauCdf (cdf (gaussianReal 0 1)) 0 1`. -/
def plateauGaussianMeasure : Measure ℝ :=
  isCdf_plateauGaussianCdf.toStieltjesFunction.measure

/-- `plateauGaussianMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasurePlateauGaussian :
    IsProbabilityMeasure plateauGaussianMeasure :=
  isCdf_plateauGaussianCdf.isProbabilityMeasure_measure

/-- Crisp singleton fuzzy random variable `ω ↦ FuzzyConvexBody.singleton ω` on `ℝ`. -/
def X_plat : ℝ → FuzzyConvexBody ℝ :=
  FuzzyConvexBody.singleton

/-- `X_plat` is a continuous fuzzy random variable (`C^0[F_c(ℝ)]`) under
`plateauGaussianMeasure`. -/
theorem isCont_X_plat : IsContinuousFuzzyRandomVar X_plat plateauGaussianMeasure := by
  refine ⟨fun α K ↦ ?_, fun u α ↦ ?_⟩
  · have hset : {ω : ℝ | (((X_plat ω).alphaCutBody α : Set ℝ) ∩ (K : Set ℝ)).Nonempty} =
        (K : Set ℝ) := by
      ext ω
      rw [Set.mem_ofPred_eq, X_plat, FuzzyConvexBody.coe_alphaCutBody_singleton,
        Set.singleton_inter_nonempty]
    rw [hset]
    exact K.isCompact.isClosed.measurableSet
  · have h_id : HasContinuousCDF (id : ℝ → ℝ) plateauGaussianMeasure := by
      rw [hasContinuousCDF_iff, Measure.map_id]
      refine ⟨aemeasurable_id, ?_⟩
      simpa [plateauGaussianMeasure, isCdf_plateauGaussianCdf.cdf_measure] using
        continuous_plateauGaussianCdf
    rcases sphere_real_cases u with hu1 | hu_neg1
    · have hfn : (fun ω ↦ (X_plat ω).supportFun u α) = id := by ext ω; simp [X_plat, hu1]
      rwa [hfn]
    · have hfn : (fun ω ↦ (X_plat ω).supportFun u α) = Neg.neg := by
        ext ω; simp [X_plat, hu_neg1]
      rw [hfn, hasContinuousCDF_iff_nullSingletonClass]
      have hns : NullSingletonClass plateauGaussianMeasure := by
        have h := (hasContinuousCDF_iff_nullSingletonClass.mp h_id).2
        rwa [Measure.map_id] at h
      refine ⟨measurable_neg.aemeasurable, ⟨fun y ↦ ?_⟩⟩
      rw [Measure.map_apply measurable_neg (measurableSet_singleton y),
        show Neg.neg ⁻¹' ({y} : Set ℝ) = {-y} by ext x; simp]
      exact hns.measure_singleton (-y)

private lemma plateauGaussianCdf_eq_half_iff (m : ℝ) :
    plateauGaussianCdf m = 1 / 2 ↔ m ∈ Set.Icc (0 : ℝ) 1 := by
  have hΦ0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hstrict := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  refine ⟨fun hm ↦ ⟨?_, ?_⟩, fun hm ↦ ?_⟩
  · by_contra! hm0
    have hlt : plateauGaussianCdf m < 1 / 2 := by
      rw [plateauGaussianCdf, plateauCdf_of_le_left _ zero_le_one hm0.le, ← hΦ0]
      exact hstrict hm0
    linarith
  · by_contra! hm1
    have hgt : 1 / 2 < plateauGaussianCdf m := by
      rw [plateauGaussianCdf, plateauCdf_of_le_right _ zero_le_one hm1.le, ← hΦ0]
      exact hstrict (by linarith)
    linarith
  · rw [plateauGaussianCdf, plateauCdf_of_mem_Icc _ hm, hΦ0]

private lemma medianSet_X_plat_one (α : Set.Icc (0 : ℝ) 1) :
    medianSet plateauGaussianMeasure (fun ω ↦ (X_plat ω).supportFun 1 α) = Set.Icc (0 : ℝ) 1 := by
  have hfn : (fun ω ↦ (X_plat ω).supportFun 1 α) = id := by ext ω; simp [X_plat]
  rw [hfn]
  ext m
  have hid : HasContinuousCDF (id : ℝ → ℝ) plateauGaussianMeasure := by
    have h := isCont_X_plat.2 ⟨1, by simp⟩ α
    rwa [hfn] at h
  rw [mem_medianSet_iff_cdf_eq_half hid, Measure.map_id]
  have hcdf : cdf plateauGaussianMeasure m = plateauGaussianCdf m := by
    simp [plateauGaussianMeasure, isCdf_plateauGaussianCdf.cdf_measure]
  rw [hcdf]
  exact plateauGaussianCdf_eq_half_iff m

private lemma medianSet_X_plat_neg_one (α : Set.Icc (0 : ℝ) 1) :
    medianSet plateauGaussianMeasure (fun ω ↦ (X_plat ω).supportFun (-1) α) =
      Set.Icc (-1 : ℝ) 0 := by
  have hfn : (fun ω ↦ (X_plat ω).supportFun (-1) α) = fun ω ↦ -id ω := by ext ω; simp [X_plat]
  have hfn1 : (fun ω ↦ (X_plat ω).supportFun 1 α) = id := by ext ω; simp [X_plat]
  have h1 := medianSet_X_plat_one α
  rw [hfn1, medianSet_eq_Icc measurable_id] at h1
  have hlo : lowerMedian plateauGaussianMeasure id = 0 :=
    le_antisymm (by have h := h1 ▸ Set.left_mem_Icc.mpr zero_le_one; exact h.1)
      (by have h := h1.symm ▸ Set.left_mem_Icc.mpr lowerMedian_le_upperMedian; exact h.1)
  have hhi : upperMedian plateauGaussianMeasure id = 1 :=
    le_antisymm (by have h := h1.symm ▸ Set.right_mem_Icc.mpr lowerMedian_le_upperMedian; exact h.2)
      (by have h := h1 ▸ Set.right_mem_Icc.mpr zero_le_one; exact h.2)
  rw [hfn, medianSet_eq_Icc (Z := fun ω ↦ -id ω) measurable_id.neg,
    lowerMedian_neg measurable_id, upperMedian_neg measurable_id, hlo, hhi, neg_zero]

private lemma singleton_mem_supportMedianSet_X_plat {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    FuzzyConvexBody.singleton c ∈ supportMedianSet X_plat plateauGaussianMeasure := by
  rw [mem_supportMedianSet_iff]
  intro u α
  rcases sphere_real_cases u with hu1 | hu_neg1
  · have hu_eq : u = ⟨1, by simp⟩ := Subtype.ext hu1
    rw [hu_eq, FuzzyConvexBody.supportFun_singleton, medianSet_X_plat_one]
    simpa using hc
  · have hu_eq : u = ⟨-1, by simp⟩ := Subtype.ext hu_neg1
    rw [hu_eq, FuzzyConvexBody.supportFun_singleton, medianSet_X_plat_neg_one, Set.mem_Icc]
    have h1 : inner ℝ c (-1 : ℝ) = -c := by simp
    rw [h1]
    exact ⟨neg_le_neg hc.2, neg_nonpos.mpr hc.1⟩

/-- `FuzzyConvexBody.singleton 0` belongs to `supportMedianSet X_plat plateauGaussianMeasure`. -/
theorem singleton_zero_mem_supportMedianSet_X_plat :
    FuzzyConvexBody.singleton 0 ∈ supportMedianSet X_plat plateauGaussianMeasure :=
  singleton_mem_supportMedianSet_X_plat ⟨le_rfl, zero_le_one⟩

/-- `FuzzyConvexBody.singleton 1` belongs to `supportMedianSet X_plat plateauGaussianMeasure`. -/
theorem singleton_one_mem_supportMedianSet_X_plat :
    FuzzyConvexBody.singleton 1 ∈ supportMedianSet X_plat plateauGaussianMeasure :=
  singleton_mem_supportMedianSet_X_plat ⟨zero_le_one, le_rfl⟩

/-- **Counterexample to coincidence of $\mathrm{med}_{Gr}$ and $\mathrm{med}_{Si}$** for continuous
fuzzy random variables (Theorem 4.9):
`grzegorzewskiMedian X_plat P isCont_X_plat.1 ≠ sinovaMedian X_plat P isCont_X_plat.1`. -/
theorem grzegorzewskiMedian_ne_sinovaMedian_plateau :
    grzegorzewskiMedian X_plat plateauGaussianMeasure isCont_X_plat.1 ≠
      sinovaMedian X_plat plateauGaussianMeasure isCont_X_plat.1 := by
  intro heq
  let α_half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 := medianSet_X_plat_one α_half
  rw [medianSet_eq_Icc (measurable_supportFun_at isCont_X_plat.1 1 α_half)] at h1
  have hhi : upperMedian plateauGaussianMeasure (fun ω ↦ (X_plat ω).supportFun 1 α_half) = 1 :=
    le_antisymm (by have h := h1.symm ▸ Set.right_mem_Icc.mpr lowerMedian_le_upperMedian; exact h.2)
      (by have h := h1 ▸ Set.right_mem_Icc.mpr zero_le_one; exact h.2)
  have hlo : lowerMedian plateauGaussianMeasure (fun ω ↦ (X_plat ω).supportFun 1 α_half) = 0 :=
    le_antisymm (by have h := h1 ▸ Set.left_mem_Icc.mpr zero_le_one; exact h.1)
      (by have h := h1.symm ▸ Set.left_mem_Icc.mpr lowerMedian_le_upperMedian; exact h.1)
  have hGr := congrArg (fun A : FuzzyConvexBody ℝ ↦ A.supportFun 1 α_half) heq
  have hGr_eq : (grzegorzewskiMedian X_plat plateauGaussianMeasure isCont_X_plat.1).supportFun 1
      α_half = 1 := by
    rw [FuzzyConvexBody.supportFun_one_eq_sSup,
      coe_alphaCutBody_grzegorzewskiMedian_of_pos X_plat plateauGaussianMeasure isCont_X_plat.1
        (by norm_num : 0 < α_half.1)]
    have hle : lowerMedian plateauGaussianMeasure (fun ω ↦ -(X_plat ω).supportFun (-1) α_half) ≤
        lowerMedian plateauGaussianMeasure (fun ω ↦ (X_plat ω).supportFun 1 α_half) :=
      lowerMedian_mono (P := plateauGaussianMeasure)
        (measurable_supportFun_at isCont_X_plat.1 (-1) α_half).neg
        (measurable_supportFun_at isCont_X_plat.1 1 α_half) fun ω ↦
          (X_plat ω).neg_supportFun_neg_one_le_supportFun_one α_half
    exact (csSup_Icc (hle.trans lowerMedian_le_upperMedian)).trans hhi
  have hSi_eq : (sinovaMedian X_plat plateauGaussianMeasure isCont_X_plat.1).supportFun 1
      α_half = 1 / 2 := by
    have hmid_const : ∀ (u : Metric.sphere (0 : ℝ) 1) (β : Set.Icc (0 : ℝ) 1),
        midpointMedian plateauGaussianMeasure (fun ω ↦ (X_plat ω).supportFun u β) =
          midpointMedian plateauGaussianMeasure (fun ω ↦ (X_plat ω).supportFun u α_half) := by
      intro u β
      have hb : (fun ω ↦ (X_plat ω).supportFun u β) = fun ω ↦ (X_plat ω).supportFun u α_half := by
        ext ω; simp [X_plat]
      rw [hb]
    rw [supportFun_sinovaMedian_of_continuous_midpoint X_plat plateauGaussianMeasure isCont_X_plat.1
      (fun u α _ ↦ by simp_rw [hmid_const u]; exact tendsto_const_nhds)
      (fun u ↦ by simp_rw [hmid_const u]; exact tendsto_const_nhds)
      ⟨1, by simp⟩ α_half]
    change midpointMedian plateauGaussianMeasure (fun ω ↦ (X_plat ω).supportFun 1 α_half) = 1 / 2
    rw [midpointMedian_def, hlo, hhi]
    norm_num
  linarith

/-- **Counterexample to singleton equality in Theorem 4.9**:
`supportMedianSet X_plat plateauGaussianMeasure` is not `{sinovaMedian ...}`. -/
theorem supportMedianSet_ne_singleton_sinovaMedian_plateau :
    supportMedianSet X_plat plateauGaussianMeasure ≠
      {sinovaMedian X_plat plateauGaussianMeasure isCont_X_plat.1} := by
  intro heq
  have h0 := singleton_zero_mem_supportMedianSet_X_plat
  have h1 := singleton_one_mem_supportMedianSet_X_plat
  rw [heq, Set.mem_singleton_iff] at h0 h1
  exact zero_ne_one (FuzzyConvexBody.singleton_injective (h0.trans h1.symm))

/-- `supportMedianSet X_plat plateauGaussianMeasure ≠ {grzegorzewskiMedian ...}`. -/
theorem supportMedianSet_ne_singleton_grzegorzewskiMedian_plateau :
    supportMedianSet X_plat plateauGaussianMeasure ≠
      {grzegorzewskiMedian X_plat plateauGaussianMeasure isCont_X_plat.1} := by
  intro heq
  have h0 := singleton_zero_mem_supportMedianSet_X_plat
  have h1 := singleton_one_mem_supportMedianSet_X_plat
  rw [heq, Set.mem_singleton_iff] at h0 h1
  exact zero_ne_one (FuzzyConvexBody.singleton_injective (h0.trans h1.symm))

end SimplicialNonUniqueMedianCounterexample

end Papers.arxiv_2310_13478
