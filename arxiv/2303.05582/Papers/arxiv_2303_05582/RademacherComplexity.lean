module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicky Kouni, Yannis Panagakis,
   "Generalization analysis of an unfolding network for analysis-based Compressed Sensing",
   arXiv:2303.05582 (v3), https://arxiv.org/abs/2303.05582, DOI:
   https://doi.org/10.1016/j.acha.2025.101787. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05582.Defs
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Basic.Real.Pointwise
import PaperLib.Probability.EmpiricalProcess.VectorContraction
import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# PAC Rademacher Generalization and Vector Contraction for ADMM-DAD

One-sided PAC Rademacher generalization bounds for general bounded loss families and almost-sure
support MSE loss classes, Maurer's vector contraction principle on `EuclideanSpace ℝ (Fin n)`,
clipped ADMM-DAD output radius bounds, batch-column equivariance across unrolled ADMM layers, and
the contracted empirical Rademacher MSE upper bound over `enhancedMatrixClass`.

## Main declarations

- `Papers.«arxiv-2303.05582».thm_radem`: high-probability PAC Rademacher generalization bound for
  general bounded loss families `ℓ : H → Z → ℝ` (Theorem `\ref{radem}`, Eq. (33)).
- `Papers.«arxiv-2303.05582».thm_radem_mse_ae`: almost-sure support PAC Rademacher generalization
  bound for `trueMSE`.
- `Papers.«arxiv-2303.05582».lem_contraction`: Maurer's vector contraction inequality for
  `EuclideanSpace ℝ (Fin n)`-valued hypothesis classes (Lemma `\ref{contraction}`, Eq. (36)).
- `Papers.«arxiv-2303.05582».norm_clipOut_le`, `Papers.«arxiv-2303.05582».norm_admmDecoder_le`:
  Euclidean radius bounds `≤ B_out` for `clipOut` and `admmDecoder` (Eq. (35)).
- `Papers.«arxiv-2303.05582».admmDecoder_eq_batch_col`: batch-column equivariance identifying
  `admmDecoder` on sample `i` with column `i` of the batched clipped ADMM-DAD output (Eq. (51)).
- `Papers.«arxiv-2303.05582».empiricalRademacherMSE_le_vec_contraction`: vector-contracted MSE
  Rademacher bound over `enhancedMatrixClass` (Eqs. (37) and (52)).

## Source correspondence

Corresponds to `elsarticle_template_num_names.tex`
(`arXiv:2303.05582v3`):
- Theorem `radem` (`\label{radem}`, `L363–368`): `thm_radem`, `thm_radem_mse_ae`.
- Lemma `contraction` (`\label{contraction}`, `L381–388`) and clipped output bound
  (`\label{hbound}`, `L377`): `lem_contraction`, `norm_clipOut_le`, `norm_admmDecoder_le`.
- Equations `\eqref{contradem}` (`L391–393`), `\eqref{mset}` (`L517–518`), and `\eqref{muset}`
  (`L524`): `admmDecoder_eq_batch_col`, `empiricalRademacherMSE_le_vec_contraction`.
- Formalization note: Theorem `\ref{radem}` (`L366`) prints `\log(4\delta)` inside the square root
  for `\delta \in (0, 1)`, whereas Shalev-Shwartz & Ben-David Theorem 26.5 and downstream Theorems
  `\ref{gentheorem}` (`L583`) and `\ref{gengentheorem}` (`L610`) use `\log(4/\delta)`. Both
  `thm_radem` and `thm_radem_mse_ae` formalize `Real.log (4 / δ)` for `0 < δ ≤ 1` (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2303_05582

/-! ### 1. PAC Rademacher Generalization Bounds (Theorem `radem`) -/

section RademacherGeneralization

private lemma abs_unit_int_cast (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma univ_pi_units_congr {α : Type*} [Fintype α] (d₁ d₂ : DecidableEq α) :
    @Finset.univ (α → ℤˣ) (@Pi.instFintype α (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (α → ℤˣ) (@Pi.instFintype α (fun _ ↦ ℤˣ) d₂ _ _) := by
  ext
  simp

private lemma bddAbove_radPair_of_bdd {Z : Type*} {s : ℕ} {𝒢 : Set (Z → ℝ)} {c : ℝ}
    (hc : 0 ≤ c) (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ c) (S : Fin s → Z) (ε : Fin s → ℤˣ) :
    BddAbove ((fun g : Z → ℝ ↦ ((s : ℝ)⁻¹ * ∑ i : Fin s, ((ε i : ℤ) : ℝ) * g (S i))) '' 𝒢) := by
  refine ⟨c, ?_⟩; rintro _ ⟨g, hg, rfl⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simpa using hc
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    calc (s : ℝ)⁻¹ * |∑ i : Fin s, ((ε i : ℤ) : ℝ) * g (S i)|
      _ ≤ (s : ℝ)⁻¹ * ∑ i : Fin s, |((ε i : ℤ) : ℝ) * g (S i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hs_pos.le)
      _ ≤ (s : ℝ)⁻¹ * ∑ _i : Fin s, c := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_unit_int_cast, one_mul]; exact hbdd g hg (S i))
          (inv_nonneg.mpr hs_pos.le)
      _ = c := by simp [hs_pos.ne']

private lemma empRad_sub_le {Z : Type*} {s : ℕ} {𝒢 : Set (Z → ℝ)} (hne : 𝒢.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ c) (i : Fin s) {S S' : Fin s → Z}
    (hSS' : ∀ j ≠ i, S j = S' j) :
    ProbabilityTheory.empiricalRademacherComplexity 𝒢 S -
      ProbabilityTheory.empiricalRademacherComplexity 𝒢 S' ≤ 2 * c / (s : ℝ) := by
  rw [ProbabilityTheory.empiricalRademacherComplexity_def,
    ProbabilityTheory.empiricalRademacherComplexity_def,
    univ_pi_units_congr (Classical.decEq (Fin s)) inferInstance, Fintype.card_fin,
    ← Finset.expect_sub_distrib]
  refine Finset.expect_le Finset.univ_nonempty fun ε _ ↦
    sub_le_iff_le_add.mpr (csSup_le (hne.image _) ?_)
  rintro _ ⟨g, hg, rfl⟩
  have hd : ((s : ℝ)⁻¹ * ∑ j : Fin s, ((ε j : ℤ) : ℝ) * g (S j)) -
      ((s : ℝ)⁻¹ * ∑ j : Fin s, ((ε j : ℤ) : ℝ) * g (S' j)) ≤ 2 * c / (s : ℝ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i (fun j _ hji ↦ by rw [hSS' j hji, sub_self]) (by simp), ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s)), abs_unit_int_cast,
      one_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (by linarith [abs_sub (g (S i)) (g (S' i)), hbdd g hg (S i), hbdd g hg (S' i)])
      (inv_nonneg.mpr (Nat.cast_nonneg s))
  exact (by linarith : _ ≤ 2 * c / (s : ℝ) + _).trans
    (add_le_add_right (le_csSup (bddAbove_radPair_of_bdd hc hbdd S' ε) (mem_image_of_mem _ hg)) _)

private lemma hasBoundedDifferences_empiricalRademacherComplexity {Z : Type*} {s : ℕ}
    {𝒢 : Set (Z → ℝ)} {c : ℝ} (hc : 0 ≤ c) (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ c) :
    ProbabilityTheory.HasBoundedDifferences
      (ProbabilityTheory.empiricalRademacherComplexity 𝒢 : (Fin s → Z) → ℝ)
      (fun _ : Fin s ↦ 2 * c / (s : ℝ)) := by
  rw [ProbabilityTheory.hasBoundedDifferences_iff]; intro i S S' hSS'
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · simp only [ProbabilityTheory.empiricalRademacherComplexity_empty, sub_self, abs_zero]
    positivity
  · exact abs_sub_le_iff.mpr ⟨empRad_sub_le hne hc hbdd i hSS',
      empRad_sub_le hne hc hbdd i fun j hj ↦ (hSS' j hj).symm⟩

private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  have hun : 1 ≤ μ.real A + μ.real B := (probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  linarith

private lemma measureReal_pac_one_sided_ge {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) {𝒢 : Set (Z → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {c : ℝ} (hc : 0 ≤ c) (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ c) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin s ↦ P).real
      {S : Fin s → Z | ∀ g ∈ 𝒢,
        ∫ z, g z ∂P ≤ ProbabilityTheory.empiricalExpectation S g +
          2 * ProbabilityTheory.empiricalRademacherComplexity 𝒢 S +
          4 * c * √(2 * Real.log (4 / δ) / (s : ℝ))} := by
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  let Ps : Measure (Fin s → Z) := Measure.pi fun _ : Fin s ↦ P
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · rw [show {S : Fin s → Z | ∀ g ∈ (∅ : Set (Z → ℝ)),
      ∫ z, g z ∂P ≤ ProbabilityTheory.empiricalExpectation S g +
        2 * ProbabilityTheory.empiricalRademacherComplexity ∅ S +
        4 * c * √(2 * Real.log (4 / δ) / (s : ℝ))} = Set.univ by ext; simp, probReal_univ]
    linarith
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have huniv : {S : Fin s → Z | ∀ g ∈ 𝒢,
        ∫ z, g z ∂P ≤ ProbabilityTheory.empiricalExpectation S g +
          2 * ProbabilityTheory.empiricalRademacherComplexity 𝒢 S +
          4 * (0 : ℝ) * √(2 * Real.log (4 / δ) / (s : ℝ))} = Set.univ := by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, mul_zero, zero_mul, add_zero]
      intro g hg
      have hg0 : g = 0 := funext fun z ↦ abs_nonpos_iff.mp (hbdd g hg z)
      have hrad_nn := ProbabilityTheory.empiricalRademacherComplexity_nonneg
        ⟨0, fun f hf i ↦ hbdd f hf (S i)⟩
      rw [hg0, ProbabilityTheory.empiricalExpectation_zero, Pi.zero_def, integral_zero, zero_add]
      linarith
    rw [huniv, probReal_univ]; linarith
  · obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
    have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hmeas g (hsub hg)
    have hbd₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ c := fun g hg ↦ hbdd g (hsub hg)
    let ℱ : Set (Z → ℝ) := (-·) '' 𝒢
    let ℱ₀ : Set (Z → ℝ) := (-·) '' 𝒢₀
    have hℱ_meas : ∀ f ∈ ℱ, Measurable f := by rintro _ ⟨g, hg, rfl⟩; exact (hmeas g hg).neg
    have hℱ_bdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ c := by rintro _ ⟨g, hg, rfl⟩ z; simpa using hbdd g hg z
    have hℱ₀_cnt : ℱ₀.Countable := hcnt.image _
    have hℱ₀_meas : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hℱ_meas f (image_mono hsub hf)
    have hℱ₀_bdd : ∀ f ∈ ℱ₀, ∀ z, |f z| ≤ c := fun f hf ↦ hℱ_bdd f (image_mono hsub hf)
    have hℱ_dense : ∀ f ∈ ℱ, ∃ u : ℕ → Z → ℝ, (∀ k, u k ∈ ℱ₀) ∧
        ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z)) := by
      rintro _ ⟨g, hg, rfl⟩; obtain ⟨u, hu, hlim_u⟩ := hlim g hg
      exact ⟨fun k ↦ -u k, fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ (hlim_u z).neg⟩
    have hsym : ∫ S, ProbabilityTheory.empiricalSupExcess P ℱ₀ S ∂Ps ≤
        2 * ProbabilityTheory.populationRademacherComplexity (Fin s) P 𝒢₀ := by
      have h1 := ProbabilityTheory.integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin s) P
        hℱ₀_cnt hℱ₀_meas hc_pos.le hℱ₀_bdd
      have hneg_eq : ProbabilityTheory.populationRademacherComplexity (Fin s) P ℱ₀ =
          ProbabilityTheory.populationRademacherComplexity (Fin s) P 𝒢₀ := by
        simp_rw [ProbabilityTheory.populationRademacherComplexity_def,
          show ℱ₀ = (-·) '' 𝒢₀ from rfl, ProbabilityTheory.empiricalRademacherComplexity_neg]
      rwa [hneg_eq] at h1
    let t : ℝ := c * √(2 * Real.log (2 / δ) / (s : ℝ))
    have hlog2_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    have ht_nn : 0 ≤ t := mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    let B₁ : Set (Fin s → Z) := {S | t ≤ ProbabilityTheory.empiricalSupExcess P ℱ₀ S -
      ∫ y, ProbabilityTheory.empiricalSupExcess P ℱ₀ y ∂Ps}
    let B₂ : Set (Fin s → Z) := {S | ProbabilityTheory.empiricalRademacherComplexity 𝒢₀ S -
      ProbabilityTheory.populationRademacherComplexity (Fin s) P 𝒢₀ ≤ -t}
    have hB₁_le : Ps.real B₁ ≤ δ / 2 := by
      refine ((ProbabilityTheory.hasSubgaussianMGF_empiricalSupExcess_of_bdd (κ := Fin s) P
        hℱ₀_cnt hℱ₀_meas hc_pos.le hℱ₀_bdd).measure_ge_le ht_nn).trans_eq ?_
      have hexp : -t ^ 2 / (2 * ((c.toNNReal ^ 2 / (Fintype.card (Fin s) : ℝ≥0) : ℝ≥0) : ℝ)) =
          -Real.log (2 / δ) := by
        dsimp [t]; rw [Fintype.card_fin, mul_pow,
          Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog2_nn) (Nat.cast_nonneg s))]
        push_cast; rw [max_eq_left hc_pos.le]; field_simp
      rw [hexp, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]; field_simp
    have hB₂_le : Ps.real B₂ ≤ δ / 2 := by
      have htail := (hasBoundedDifferences_empiricalRademacherComplexity (s := s) hc_pos.le
        hbd₀).measureReal_sub_integral_le_neg_le (fun _ : Fin s ↦ P)
        (ProbabilityTheory.measurable_empiricalRademacherComplexity (κ := Fin s) hcnt hm₀) ht_nn
      rw [← ProbabilityTheory.populationRademacherComplexity_def] at htail
      refine htail.trans_eq ?_
      have hexp : -2 * t ^ 2 / (∑ _ : Fin s, (2 * c / (s : ℝ)) ^ 2) = -Real.log (2 / δ) := by
        dsimp [t]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog2_nn) (Nat.cast_nonneg s))]
        field_simp
      rw [hexp, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]; field_simp
    have h3t_le : 3 * t ≤ 4 * c * √(2 * Real.log (4 / δ) / (s : ℝ)) := by
      have hlog_le : Real.log (2 / δ) ≤ Real.log (4 / δ) :=
        Real.log_le_log (div_pos zero_lt_two hδ) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
      have hsq_le := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le zero_le_two) (Nat.cast_nonneg s))
      calc 3 * t = 3 * c * √(2 * Real.log (2 / δ) / (s : ℝ)) := by dsimp [t]; ring
        _ ≤ 3 * c * √(2 * Real.log (4 / δ) / (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ ≤ 4 * c * √(2 * Real.log (4 / δ) / (s : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    refine measureReal_compl_ge_one_sub (B := B₁ ∪ B₂) (fun S _ ↦ ?_)
      ((measureReal_union_le B₁ B₂).trans (by linarith))
    by_cases hS : S ∈ B₁ ∪ B₂
    · exact Or.inr hS
    · refine Or.inl ?_
      rw [Set.mem_union, not_or] at hS
      have hS1 : ProbabilityTheory.empiricalSupExcess P ℱ₀ S -
          ∫ y, ProbabilityTheory.empiricalSupExcess P ℱ₀ y ∂Ps < t := lt_of_not_ge hS.1
      have hS2 : -t < ProbabilityTheory.empiricalRademacherComplexity 𝒢₀ S -
          ProbabilityTheory.populationRademacherComplexity (Fin s) P 𝒢₀ := lt_of_not_ge hS.2
      have hex_eq := ProbabilityTheory.empiricalSupExcess_eq_of_pointwiseDense P
        (image_mono hsub) hℱ_meas hℱ_bdd hℱ_dense S
      have hrad_eq := ProbabilityTheory.empiricalRademacherComplexity_eq_of_pointwiseDense
        hsub hbdd hlim S
      have hex_le : ProbabilityTheory.empiricalSupExcess P ℱ S ≤
          2 * ProbabilityTheory.empiricalRademacherComplexity 𝒢 S +
            4 * c * √(2 * Real.log (4 / δ) / (s : ℝ)) := by rw [hex_eq, hrad_eq]; linarith
      simp only [Set.mem_ofPred_eq]; intro g hg
      have hint_ℱ : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦
        Integrable.of_bound (hℱ_meas f hf).aestronglyMeasurable c
          (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hℱ_bdd f hf z))
      have hosc_ℱ : ∀ f ∈ ℱ, ∀ a b : Z, |f a - f b| ≤ 2 * c := fun f hf a b ↦ by
        linarith [abs_sub (f a) (f b), hℱ_bdd f hf a, hℱ_bdd f hf b]
      have hle_sup := ProbabilityTheory.le_empiricalSupExcess
        (ProbabilityTheory.bddAbove_empiricalSupExcess_of_osc P hint_ℱ hosc_ℱ S)
        (show (-g : Z → ℝ) ∈ ℱ from mem_image_of_mem _ hg)
      have hneg_eval : ProbabilityTheory.empiricalExpectation S (-g) - ∫ z, (-g) z ∂P =
          (∫ z, g z ∂P) - ProbabilityTheory.empiricalExpectation S g := by
        rw [Pi.neg_def, ProbabilityTheory.empiricalExpectation_neg, integral_neg]; ring
      rw [hneg_eval] at hle_sup; linarith

/-- High-probability PAC Rademacher generalization bound for a general family `ℋ` and bounded loss
`ℓ : H → Z → ℝ` satisfying `|ℓ h z| ≤ c` (Theorem `\ref{radem}`, Eq. (33), with `Real.log (4 / δ)`).
-/
theorem thm_radem {H Z : Type*} [MeasurableSpace Z] (𝒟 : MeasureTheory.Measure Z)
    [MeasureTheory.IsProbabilityMeasure 𝒟] {s : ℕ} (hs : 0 < s) (ℋ : Set H) (ℓ : H → Z → ℝ)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ((fun h z ↦ ℓ h z) '' ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) {c : ℝ} (hc : 0 ≤ c)
    (hbdd : ∀ h ∈ ℋ, ∀ z, |ℓ h z| ≤ c) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (MeasureTheory.Measure.pi fun _ : Fin s ↦ 𝒟).real
      {S : Fin s → Z | ∀ h ∈ ℋ,
        (∫ z, ℓ h z ∂𝒟) ≤ ((s : ℝ)⁻¹ * ∑ i : Fin s, ℓ h (S i)) +
          2 * ProbabilityTheory.empiricalRademacherComplexity ((fun h z ↦ ℓ h z) '' ℋ) S +
          4 * c * √(2 * Real.log (4 / δ) / (s : ℝ))} := by
  have hmeas_img : ∀ g ∈ (fun h z ↦ ℓ h z) '' ℋ, Measurable g := by
    rintro _ ⟨h, hh, rfl⟩; exact hmeas h hh
  have hbdd_img : ∀ g ∈ (fun h z ↦ ℓ h z) '' ℋ, ∀ z, |g z| ≤ c := by
    rintro _ ⟨h, hh, rfl⟩ z; exact hbdd h hh z
  refine (measureReal_pac_one_sided_ge 𝒟 hs hsep hmeas_img hc hbdd_img hδ hδ1).trans
    (measureReal_mono fun S hS h hh ↦ ?_)
  have h1 := hS (ℓ h) (mem_image_of_mem _ hh)
  rwa [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin] at h1

/-- Almost-sure support PAC Rademacher generalization bound for the squared-error loss class: when
the squared-error loss is bounded by `c` on a measurable support set `U` carrying full `𝒟`-measure
(`∀ᵐ z ∂𝒟, z ∈ U`), the high-probability generalization inequality holds over `𝒟^s`. -/
theorem thm_radem_mse_ae {m n s : ℕ}
    (𝒟 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    [MeasureTheory.IsProbabilityMeasure 𝒟] (hs : 0 < s)
    (H : Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)))
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
        (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ‖h z.2 - z.1‖ ^ 2) '' H))
    (hmeas : ∀ g ∈ ((fun (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
        (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ‖h z.2 - z.1‖ ^ 2) '' H),
      Measurable g)
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hU_meas : MeasurableSet U) (hU_ae : ∀ᵐ z ∂𝒟, z ∈ U)
    {c : ℝ} (hc : 0 ≤ c) (hbdd : ∀ h ∈ H, ∀ z ∈ U, ‖h z.2 - z.1‖ ^ 2 ≤ c)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (MeasureTheory.Measure.pi fun _ : Fin s ↦ 𝒟).real
      {S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) | ∀ h ∈ H,
        trueMSE 𝒟 h ≤ empiricalTrainMSE S h + 2 * empiricalRademacherMSE H S +
          4 * c * √(2 * Real.log (4 / δ) / (s : ℝ))} := by
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  let loss (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (z : Z) : ℝ :=
    ‖h z.2 - z.1‖ ^ 2
  let 𝒢 : Set (Z → ℝ) := loss '' H
  let 𝒢U : Set (Z → ℝ) := U.indicator '' 𝒢
  have hsepU : ProbabilityTheory.HasCountablePointwiseDense 𝒢U := by
    obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
    refine ⟨U.indicator '' 𝒢₀, image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨g, hg, rfl⟩; obtain ⟨u, hu, hlim_u⟩ := hlim g hg
    refine ⟨fun k ↦ U.indicator (u k), fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ ?_⟩
    by_cases hz : z ∈ U
    · simpa [Set.indicator_of_mem hz] using hlim_u z
    · simp [Set.indicator_of_notMem hz]
  have hmeasU : ∀ f ∈ 𝒢U, Measurable f := by
    rintro _ ⟨g, hg, rfl⟩; exact (hmeas g hg).indicator hU_meas
  have hbddU : ∀ f ∈ 𝒢U, ∀ z, |f z| ≤ c := by
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩ z
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, abs_of_nonneg (sq_nonneg _)]; exact hbdd h hh z hz
    · simpa [Set.indicator_of_notMem hz] using hc
  have hpacU := measureReal_pac_one_sided_ge 𝒟 hs hsepU hmeasU hc hbddU hδ hδ1
  let Ps := MeasureTheory.Measure.pi fun _ : Fin s ↦ 𝒟
  have hS_ae : ∀ᵐ S : Fin s → Z ∂Ps, ∀ i : Fin s, S i ∈ U :=
    ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin s ↦ 𝒟) i).map_eq.symm ▸ hU_ae)
  have hcompl0 : Ps.real {S : Fin s → Z | ¬ ∀ i : Fin s, S i ∈ U} = 0 := by
    rw [Measure.real, ae_iff.mp hS_ae, ENNReal.toReal_zero]
  let A_U : Set (Fin s → Z) := {S | ∀ f ∈ 𝒢U,
    ∫ z, f z ∂𝒟 ≤ ProbabilityTheory.empiricalExpectation S f +
      2 * ProbabilityTheory.empiricalRademacherComplexity 𝒢U S +
      4 * c * √(2 * Real.log (4 / δ) / (s : ℝ))}
  let G_set : Set (Fin s → Z) := {S | ∀ h ∈ H,
    trueMSE 𝒟 h ≤ empiricalTrainMSE S h + 2 * empiricalRademacherMSE H S +
      4 * c * √(2 * Real.log (4 / δ) / (s : ℝ))}
  have hsub_union : A_U ⊆ G_set ∪ {S : Fin s → Z | ¬ ∀ i : Fin s, S i ∈ U} := fun S hSA ↦ by
    by_cases hSU : ∀ i : Fin s, S i ∈ U
    · refine Or.inl fun h hh ↦ ?_
      have hineq := hSA (U.indicator (loss h)) (mem_image_of_mem _ (mem_image_of_mem _ hh))
      have hint_eq : ∫ z, U.indicator (loss h) z ∂𝒟 = trueMSE 𝒟 h := by
        rw [trueMSE_def]
        exact integral_congr_ae (hU_ae.mono fun z hz ↦ Set.indicator_of_mem hz _)
      have hemp_eq : ProbabilityTheory.empiricalExpectation S (U.indicator (loss h)) =
          empiricalTrainMSE S h := by
        rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, empiricalTrainMSE_def]
        exact congrArg ((s : ℝ)⁻¹ * ·)
          (Finset.sum_congr rfl fun j _ ↦ Set.indicator_of_mem (hSU j) _)
      have hrad_eq : ProbabilityTheory.empiricalRademacherComplexity 𝒢U S =
          empiricalRademacherMSE H S := by
        rw [ProbabilityTheory.empiricalRademacherComplexity_def, empiricalRademacherMSE_def,
          ProbabilityTheory.empiricalRademacherComplexity_def]
        refine Finset.expect_congr rfl fun ε _ ↦ ?_
        rw [show 𝒢U = U.indicator '' 𝒢 from rfl, ← Set.image_comp]
        refine congrArg sSup (Set.image_congr fun g _ ↦ ?_)
        dsimp only [Function.comp_apply]
        exact congrArg ((Fintype.card (Fin s) : ℝ)⁻¹ * ·)
          (Finset.sum_congr rfl fun j _ ↦ by rw [Set.indicator_of_mem (hSU j)])
      rwa [hint_eq, hemp_eq, hrad_eq] at hineq
    · exact Or.inr hSU
  have hle_sum : Ps.real A_U ≤ Ps.real G_set + Ps.real {S | ¬ ∀ i : Fin s, S i ∈ U} :=
    (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
  linarith

end RademacherGeneralization

/-! ### 2. Maurer's Vector Contraction Principle (Lemma `contraction`) -/

section VectorContraction

private lemma abs_ofLp_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    |v.ofLp k| ≤ ‖v‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v.ofLp j‖) (Finset.mem_univ k)

private lemma bddAbove_vec_rad_sum {X : Type*} {n s : ℕ}
    {H : Set (X → EuclideanSpace ℝ (Fin n))} {S : Fin s → X}
    (hbdd : ∃ C, ∀ h ∈ H, ∀ i : Fin s, ‖h (S i)‖ ≤ C) (σ : Fin s × Fin n → ℤˣ) :
    BddAbove ((fun h : X → EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin s, ∑ k : Fin n, ((σ (i, k) : ℤ) : ℝ) * (h (S i)).ofLp k) '' H) := by
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  refine ⟨(s : ℝ) * ((n : ℝ) * M), ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  refine (le_abs_self _).trans ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin s ↦ (n : ℝ) * M) fun i _ ↦ ?_).trans_eq (by simp)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ M) fun k _ ↦ ?_).trans_eq (by simp)
  rw [abs_mul, abs_unit_int_cast, one_mul]
  exact (abs_ofLp_le_norm (h (S i)) k).trans ((hC h hh i).trans (le_max_left C 0))

/-- Maurer's vector contraction inequality on `EuclideanSpace ℝ (Fin n)` (Lemma `\ref{contraction}`,
Eq. (36)): for a samplewise bounded class `H ⊆ (X → EuclideanSpace ℝ (Fin n))` and a `K`-Lipschitz
scalar map `f : EuclideanSpace ℝ (Fin n) → ℝ`, the expected Rademacher supremum of `f ∘ h` is at
most `√2 * K` times the expected doubly-indexed coordinate Rademacher supremum. -/
theorem lem_contraction {X : Type*} {n s : ℕ}
    (H : Set (X → EuclideanSpace ℝ (Fin n))) (S : Fin s → X)
    (hbdd : ∃ C, ∀ h ∈ H, ∀ i : Fin s, ‖h (S i)‖ ≤ C) {K : ℝ} (hK : 0 ≤ K)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ∀ u v, |f u - f v| ≤ K * ‖u - v‖) :
    (𝔼 ε : Fin s → ℤˣ,
      sSup ((fun h : X → EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin s, ((ε i : ℤ) : ℝ) * f (h (S i))) '' H)) ≤
      √2 * K *
        𝔼 σ : Fin s × Fin n → ℤˣ,
          sSup ((fun h : X → EuclideanSpace ℝ (Fin n) ↦
            ∑ i : Fin s, ∑ k : Fin n, ((σ (i, k) : ℤ) : ℝ) * (h (S i)).ofLp k) '' H) := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp
  let _ : DecidableEq (Fin s → Fin n → ℝ) := Classical.decEq _
  let φ : Fin s → (Fin n → ℝ) → ℝ := fun _ u ↦ f (WithLp.toLp 2 u)
  have hφ : ∀ i : Fin s, ∀ u v : Fin n → ℝ, |φ i u - φ i v| ≤ K * ‖WithLp.toLp 2 (u - v)‖ :=
    fun _ u v ↦ hf (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : Fin s → ℤˣ, ∃ h ∈ H,
      sSup ((fun h' : X → EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin s, ((ε i : ℤ) : ℝ) * f (h' (S i))) '' H) - η <
        ∑ i : Fin s, ((ε i : ℤ) : ℝ) * f (h (S i)) := fun ε ↦ by
    obtain ⟨_, ⟨h, hh, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hH.image _) (sub_lt_self _ hη)
    exact ⟨h, hh, hlt⟩
  choose h_opt hh_mem hh_lt using hex
  let t_opt (ε : Fin s → ℤˣ) : Fin s → Fin n → ℝ := fun i k ↦ (h_opt ε (S i)).ofLp k
  let T₀ : Finset (Fin s → Fin n → ℝ) := Finset.univ.image t_opt
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image t_opt
  have hlhs :
      (𝔼 ε : Fin s → ℤˣ,
        sSup ((fun h : X → EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin s, ((ε i : ℤ) : ℝ) * f (h (S i))) '' H)) - η ≤
        𝔼 ε : Fin s → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : Fin s, ((ε i : ℤ) : ℝ) * φ i (t i) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin s → ℤˣ)))
      Finset.univ_nonempty η, ← Finset.expect_sub_distrib]
    refine Finset.expect_le_expect fun ε hε ↦ (hh_lt ε).le.trans ?_
    have heval : (∑ i : Fin s, ((ε i : ℤ) : ℝ) * f (h_opt ε (S i))) =
        ∑ i : Fin s, ((ε i : ℤ) : ℝ) * φ i (t_opt ε i) := by rfl
    rw [heval]
    exact Finset.le_sup' (fun t : Fin s → Fin n → ℝ ↦ ∑ i : Fin s, ((ε i : ℤ) : ℝ) * φ i (t i))
      (Finset.mem_image_of_mem t_opt hε)
  have hcontr := ProbabilityTheory.expect_sup'_sum_rademacher_vec_lipschitz_le hT₀ hK φ hφ
  have hrhs :
      (𝔼 σ : Fin s × Fin n → ℤˣ,
        T₀.sup' hT₀ fun t ↦ ∑ i : Fin s, ∑ k : Fin n, ((σ (i, k) : ℤ) : ℝ) * t i k) ≤
        𝔼 σ : Fin s × Fin n → ℤˣ,
          sSup ((fun h : X → EuclideanSpace ℝ (Fin n) ↦
            ∑ i : Fin s, ∑ k : Fin n, ((σ (i, k) : ℤ) : ℝ) * (h (S i)).ofLp k) '' H) :=
    Finset.expect_le_expect fun σ _ ↦ (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ by
      obtain ⟨ε, _, rfl⟩ := Finset.mem_image.mp ht
      exact le_csSup (bddAbove_vec_rad_sum hbdd σ) (mem_image_of_mem _ (hh_mem ε))
  have hmid := hlhs.trans (hcontr.trans (mul_le_mul_of_nonneg_left hrhs (by positivity)))
  linarith

end VectorContraction

/-! ### 3. Clipped Output Bounds, Batch-Column Equivariance, and Contracted MSE Bound -/

section ADMMContraction

/-- Euclidean norm upper bound `‖clipOut B_out x‖ ≤ B_out` for `0 ≤ B_out` (Eq. (35)). -/
theorem norm_clipOut_le {n : ℕ} {B_out : ℝ} (hB : 0 ≤ B_out) (x : EuclideanSpace ℝ (Fin n)) :
    ‖clipOut B_out x‖ ≤ B_out := by
  rw [clipOut_def]
  split_ifs with hx
  · exact hx
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hB (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB hx_pos.le),
      div_mul_cancel₀ _ hx_pos.ne']

/-- Euclidean norm upper bound `‖admmDecoder A ρ lam B_out Φ L y‖ ≤ B_out` for `0 ≤ B_out`
(Eq. (35)). -/
theorem norm_admmDecoder_le {m n N : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ρ lam B_out : ℝ}
    (hB : 0 ≤ B_out) (Φ : Matrix (Fin N) (Fin n) ℝ) (L : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖admmDecoder A ρ lam B_out Φ L y‖ ≤ B_out := by
  rw [admmDecoder_def]
  exact norm_clipOut_le hB _

private def colSlice {α : Type*} {s : ℕ} (X : Matrix α (Fin s) ℝ) (j : Fin s) :
    Matrix α (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ X r j

private lemma mul_colSlice_eq {α β : Type*} [Fintype β] {s : ℕ} (M : Matrix α β ℝ)
    (X : Matrix β (Fin s) ℝ) (j : Fin s) {X' : Matrix β (Fin 1) ℝ}
    (hX : ∀ b, X b j = X' b 0) (r : α) :
    (M * X) r j = (M * X') r 0 := by
  simp only [Matrix.mul_apply, hX]

private lemma admmTau_col_eq {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) (j : Fin s) (r : Fin n) :
    admmTau A ρ Φ Y r j = admmTau A ρ Φ (colSlice Y j) r 0 := by
  rw [admmTau_def, admmTau_def]
  exact mul_colSlice_eq ((admmR A ρ Φ)⁻¹ * Aᵀ) Y j (fun _ ↦ rfl) r

private lemma admmB_col_eq {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) (j : Fin s) (r : Fin N) :
    admmB A ρ Φ Y r j = admmB A ρ Φ (colSlice Y j) r 0 := by
  rw [admmB_def, admmB_def]
  exact mul_colSlice_eq Φ (admmTau A ρ Φ Y) j (admmTau_col_eq A ρ Φ Y j) r

private lemma admmLayer1_col_eq {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) (j : Fin s)
    (r : Fin N ⊕ Fin N) :
    admmLayer1 A ρ lam Φ Y r j = admmLayer1 A ρ lam Φ (colSlice Y j) r 0 := by
  rw [admmLayer1_def, admmLayer1_def, Matrix.add_apply, Matrix.add_apply]
  congr 1
  · exact mul_colSlice_eq (admmIPrime N) _ j (admmB_col_eq A ρ Φ Y j) r
  · exact mul_colSlice_eq (admmIDoublePrime N) _ j
      (fun b ↦ by simp only [matSoftThreshold_apply, admmB_col_eq A ρ Φ Y j b]) r

private lemma admmLayerStep_col_eq {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) (j : Fin s)
    {V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ} {V' : Matrix (Fin N ⊕ Fin N) (Fin 1) ℝ}
    (hV : ∀ b, V b j = V' b 0) (r : Fin N ⊕ Fin N) :
    admmLayerStep A ρ lam Φ Y V r j = admmLayerStep A ρ lam Φ (colSlice Y j) V' r 0 := by
  rw [admmLayerStep_def, admmLayerStep_def, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply]
  congr 1
  · congr 1
    · exact mul_colSlice_eq (admmThetaTilde A ρ Φ) V j hV r
    · exact mul_colSlice_eq (admmIPrime N) _ j (admmB_col_eq A ρ Φ Y j) r
  · refine mul_colSlice_eq (admmIDoublePrime N) _ j (fun b ↦ ?_) r
    simp only [matSoftThreshold_apply, Matrix.add_apply,
      mul_colSlice_eq (admmTheta A ρ Φ) V j hV b, admmB_col_eq A ρ Φ Y j b]

private lemma admmIntermediateDecoder_col_eq {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ lam : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) (L : ℕ) (Y : Matrix (Fin m) (Fin s) ℝ)
    (j : Fin s) :
    ∀ r : Fin N ⊕ Fin N, admmIntermediateDecoder A ρ lam Φ L Y r j =
      admmIntermediateDecoder A ρ lam Φ L (colSlice Y j) r 0 :=
  match L with
  | 0 => fun _ ↦ by simp only [admmIntermediateDecoder_zero, Matrix.zero_apply]
  | 1 => fun r ↦ by
      rw [admmIntermediateDecoder_one, admmIntermediateDecoder_one]
      exact admmLayer1_col_eq A ρ lam Φ Y j r
  | k + 2 => fun r ↦ by
      rw [admmIntermediateDecoder_succ_succ, admmIntermediateDecoder_succ_succ]
      exact admmLayerStep_col_eq A ρ lam Φ Y j
        (admmIntermediateDecoder_col_eq A ρ lam Φ (k + 1) Y j) r

private lemma admmAffineMap_col_eq {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ lam : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (L : ℕ) (Y : Matrix (Fin m) (Fin s) ℝ) (j : Fin s)
    (k : Fin n) :
    admmAffineMap A ρ Φ Y (admmIntermediateDecoder A ρ lam Φ L Y) k j =
      admmAffineMap A ρ Φ (colSlice Y j)
        (admmIntermediateDecoder A ρ lam Φ L (colSlice Y j)) k 0 := by
  rw [admmAffineMap_def, admmAffineMap_def, Matrix.add_apply, Matrix.add_apply]
  congr 1
  · exact mul_colSlice_eq (admmCPhi A ρ Φ) _ j
      (admmIntermediateDecoder_col_eq A ρ lam Φ L Y j) k
  · exact admmTau_col_eq A ρ Φ Y j k

/-- Batch-column equivariance for ADMM-DAD: evaluating `admmDecoder` on sample `(S i).2` coincides
with column `i` of the batched clipped reconstruction
`clipOutMat B_out (admmAffineMap A ρ Φ (sampleMatY S) (admmIntermediateDecoder A ρ lam Φ L ...))`
(Eq. (51)). -/
theorem admmDecoder_eq_batch_col {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ lam B_out : ℝ) (Φ : Matrix (Fin N) (Fin n) ℝ) (L : ℕ)
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (i : Fin s) :
    admmDecoder A ρ lam B_out Φ L (S i).2 =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k ↦
        clipOutMat B_out
          (admmAffineMap A ρ Φ (sampleMatY S)
            (admmIntermediateDecoder A ρ lam Φ L (sampleMatY S))) k i) := by
  have hcolY : colSlice (sampleMatY S) i = vecToColMat (S i).2 := by
    ext r c
    fin_cases c
    simp [colSlice, sampleMatY_apply, vecToColMat_apply]
  rw [admmDecoder_def, clipOutMat_col]
  congr 1
  ext k
  rw [colMatToVec_apply, ← hcolY, ← admmAffineMap_col_eq A ρ lam Φ L (sampleMatY S) i k]
  rfl

private lemma abs_sq_norm_sub_le {n : ℕ} {B_in B_out : ℝ} {u v x : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ ≤ B_out) (hv : ‖v‖ ≤ B_out) (hx : ‖x‖ ≤ B_in) :
    |‖u - x‖ ^ 2 - ‖v - x‖ ^ 2| ≤ (2 * B_in + 2 * B_out) * ‖u - v‖ := by
  have hux : ‖u - x‖ ≤ B_out + B_in := (norm_sub_le u x).trans (add_le_add hu hx)
  have hvx : ‖v - x‖ ≤ B_out + B_in := (norm_sub_le v x).trans (add_le_add hv hx)
  have hrev : |‖u - x‖ - ‖v - x‖| ≤ ‖u - v‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (u - x) (v - x)
  calc |‖u - x‖ ^ 2 - ‖v - x‖ ^ 2|
    _ = |(‖u - x‖ + ‖v - x‖) * (‖u - x‖ - ‖v - x‖)| := by ring_nf
    _ = (‖u - x‖ + ‖v - x‖) * |‖u - x‖ - ‖v - x‖| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ (2 * B_in + 2 * B_out) * ‖u - v‖ :=
        mul_le_mul (by linarith) hrev (abs_nonneg _) (by linarith [norm_nonneg (u - x)])

/-- Vector-contracted empirical Rademacher MSE bound (Eqs. `\eqref{contradem}` and `\eqref{muset}`,
`L391–393` and `L524`): when `0 < s`, `0 ≤ B_in`, `0 ≤ B_out`, and every target signal satisfies
`‖(S i).1‖ ≤ B_in`, the empirical Rademacher MSE of `enhancedHypothesisClass` is bounded above via
Maurer's contraction inequality by `√2 * (2 * B_in + 2 * B_out) * s⁻¹` times the expected matrix
Rademacher supremum over `enhancedMatrixClass`. -/
theorem empiricalRademacherMSE_le_vec_contraction {m n N s : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {ρ lam B_in B_out α β : ℝ} {L : ℕ}
    (hs : 0 < s) (hB_in : 0 ≤ B_in) (hB_out : 0 ≤ B_out)
    {S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hx : ∀ i : Fin s, ‖(S i).1‖ ≤ B_in) :
    empiricalRademacherMSE (enhancedHypothesisClass N A ρ lam B_out α β L) S ≤
      √2 * (2 * B_in + 2 * B_out) * (s : ℝ)⁻¹ *
        𝔼 σ : Fin s × Fin n → ℤˣ,
          sSup ((fun M : Matrix (Fin n) (Fin s) ℝ ↦
            ∑ i : Fin s, ∑ k : Fin n, ((σ (i, k) : ℤ) : ℝ) * M k i) ''
            enhancedMatrixClass N A ρ lam B_out α β L (sampleMatY S)) := by
  let H := enhancedHypothesisClass N A ρ lam B_out α β L
  let 𝓜 := enhancedMatrixClass N A ρ lam B_out α β L (sampleMatY S)
  let T : Set (Fin s → Fin n → ℝ) := (fun M : Matrix (Fin n) (Fin s) ℝ ↦ fun i k ↦ M k i) '' 𝓜
  let φ : Fin s → (Fin n → ℝ) → ℝ := fun i u ↦ ‖WithLp.toLp 2 u - (S i).1‖ ^ 2
  have hK : 0 ≤ 2 * B_in + 2 * B_out := by positivity
  have heq_set :
      ((fun g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ ↦ fun i ↦ g (S i)) ''
        ((fun (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
          (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ‖h z.2 - z.1‖ ^ 2) '' H)) =
        (fun t : Fin s → Fin n → ℝ ↦ fun i ↦ φ i (t i)) '' T := by
    ext v
    dsimp only [H, 𝓜, T, φ]
    simp only [mem_image, exists_exists_and_eq_and, mem_enhancedHypothesisClass_iff,
      mem_enhancedMatrixClass_iff]
    constructor
    · rintro ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
      refine ⟨_, ⟨Φ, hΦ, rfl⟩, ?_⟩
      ext i
      rw [admmDecoder_eq_batch_col A ρ lam B_out Φ L S i]
      rfl
    · rintro ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
      refine ⟨_, ⟨Φ, hΦ, rfl⟩, ?_⟩
      ext i
      rw [admmDecoder_eq_batch_col A ρ lam B_out Φ L S i]
      rfl
  have hT_norm : ∀ t ∈ T, ∀ i : Fin s, ‖WithLp.toLp 2 (t i)‖ ≤ B_out := by
    rintro _ ⟨M, hM, rfl⟩ i
    obtain ⟨Φ, _, rfl⟩ := mem_enhancedMatrixClass_iff.mp hM
    have hcol : WithLp.toLp 2 (fun k : Fin n ↦
        clipOutMat B_out (admmAffineMap A ρ Φ (sampleMatY S)
          (admmIntermediateDecoder A ρ lam Φ L (sampleMatY S))) k i) =
        admmDecoder A ρ lam B_out Φ L (S i).2 :=
      (admmDecoder_eq_batch_col A ρ lam B_out Φ L S i).symm
    rw [hcol]
    exact norm_admmDecoder_le hB_out Φ L (S i).2
  have hT_bdd : ∃ C, ∀ t ∈ T, ∀ i : Fin s, ∀ k : Fin n, |t i k| ≤ C :=
    ⟨B_out, fun t ht i k ↦ (abs_ofLp_le_norm (WithLp.toLp 2 (t i)) k).trans (hT_norm t ht i)⟩
  have hφ_lip : ∀ i : Fin s, ∀ t ∈ T, ∀ t' ∈ T,
      |φ i (t i) - φ i (t' i)| ≤ (2 * B_in + 2 * B_out) * ‖WithLp.toLp 2 (t i - t' i)‖ :=
    fun i t ht t' ht' ↦ abs_sq_norm_sub_le (hT_norm t ht i) (hT_norm t' ht' i) (hx i)
  rw [empiricalRademacherMSE_def,
    ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity, heq_set]
  refine (ProbabilityTheory.rademacherComplexity_vec_comp_lipschitz_le_of_mem hT_bdd hK φ
    hφ_lip).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hrhs0 : (𝔼 σ : Fin s × Fin 0 → ℤˣ,
        sSup ((fun M : Matrix (Fin 0) (Fin s) ℝ ↦
          ∑ i : Fin s, ∑ k : Fin 0, ((σ (i, k) : ℤ) : ℝ) * M k i) '' 𝓜)) = 0 := by
      rcases 𝓜.eq_empty_or_nonempty with h_emp | h𝓜
      · simp [h_emp]
      · simp [h𝓜.image_const]
    dsimp only [𝓜] at hrhs0
    rw [Fintype.card_fin, Nat.cast_zero, mul_zero, zero_mul, hrhs0, mul_zero]
  · have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine le_of_eq ?_
    rw [ProbabilityTheory.rademacherComplexity_def,
      univ_pi_units_congr (Classical.decEq (Fin s × Fin n)) inferInstance,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    have hexp_eq :
        (𝔼 σ : Fin s × Fin n → ℤˣ,
          sSup ((fun w : Fin s × Fin n → ℝ ↦
            ((s : ℝ) * (n : ℝ))⁻¹ * ∑ p : Fin s × Fin n, ((σ p : ℤ) : ℝ) * w p) ''
            (Function.uncurry '' T))) =
          ((s : ℝ) * (n : ℝ))⁻¹ *
            𝔼 σ : Fin s × Fin n → ℤˣ,
              sSup ((fun M : Matrix (Fin n) (Fin s) ℝ ↦
                ∑ i : Fin s, ∑ k : Fin n, ((σ (i, k) : ℤ) : ℝ) * M k i) '' 𝓜) := by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun σ _ ↦ ?_
      have hset : ((fun w : Fin s × Fin n → ℝ ↦
            ((s : ℝ) * (n : ℝ))⁻¹ * ∑ p : Fin s × Fin n, ((σ p : ℤ) : ℝ) * w p) ''
            (Function.uncurry '' T)) =
          (((s : ℝ) * (n : ℝ))⁻¹) •
            ((fun M : Matrix (Fin n) (Fin s) ℝ ↦
              ∑ i : Fin s, ∑ k : Fin n, ((σ (i, k) : ℤ) : ℝ) * M k i) '' 𝓜) := by
        ext r
        dsimp only [T]
        simp only [mem_image, mem_smul_set, smul_eq_mul, exists_exists_and_eq_and]
        refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
        rw [Fintype.sum_prod_type]
        rfl
      rw [hset, Real.sSup_smul_of_nonneg (by positivity), smul_eq_mul]
    rw [hexp_eq]
    dsimp only [𝓜]
    field_simp

end ADMMContraction

end Papers.arxiv_2303_05582
