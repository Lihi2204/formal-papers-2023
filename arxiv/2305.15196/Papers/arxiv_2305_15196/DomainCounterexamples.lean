module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonhun Lee, Myeongho Jeon, Myungjoo Kang,
   Kyunghyun Park, "Feature-aligned N-BEATS with Sinkhorn divergence", arXiv:2305.15196 (v1),
   https://arxiv.org/abs/2305.15196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15196.DomainGeneralization

import TauCeti.Analysis.Convex.StdSimplex

/-!
# Genuine-Carrier Counterexamples for Multi-Source Domain Risk Discrepancies

This module constructs two explicit genuine-carrier counterexamples on Euclidean Borel joint
probability measures `Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β))` certifying the
necessity of both statement repairs in Section 2 of Joonhun Lee, Myeongho Jeon, Myungjoo Kang, and
Kyunghyun Park, *Feature-aligned N-BEATS with Sinkhorn divergence* (`arXiv:2305.15196v1`):

1. Replacing `d_{H̃}(ℙ^T_𝒳, ℙ^*_𝒳)` with `d_H(ℙ^T_𝒳, ℙ^*_𝒳)` in the target-to-mixture term fails
   strictly (`0 < 1`) even when `H = {h₁, h₂}` consists of Borel-measurable `{0, 1}`-valued
   hypotheses and all source and target labeling functions belong to `H`.
2. Omitting the realizability assumption `f^T ∈ H` fails strictly (`0 < 1`) even after replacing
   `d_H` with `d_{H̃}` for continuous `[0, 1]`-valued labeling functions `f^1 = f^2 = f^T ∉ H`.

## Main declarations

* `Papers.arxiv_2305_15196.exists_counterexample_domainRisk_hDivergence`: genuine-carrier
  counterexample for `d_H` in place of `d_{H̃}` on `{0, 1}`-valued realizable hypotheses (`α ≥ 2`,
  `β ≥ 1`, `K = 2`).
* `Papers.arxiv_2305_15196.exists_counterexample_domainRisk_unrealizable`: genuine-carrier
  counterexample for unrealizable continuous `[0, 1]`-valued labeling functions (`α ≥ 1`, `β ≥ 1`,
  `K = 2`).

## Source correspondence

From `iclr2024_final.tex` (`arXiv:2305.15196v1`):
* `\label{pro:error_analy}` (lines 154–161): `exists_counterexample_domainRisk_hDivergence`,
  `exists_counterexample_domainRisk_unrealizable`.

## Formalization notes

Documents and proves the two statement discrepancies in `\label{pro:error_analy}` (lines 155–160 of
`iclr2024_final.tex`); see `Papers/arxiv_2305_15196/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2305_15196.DomainRiskBound`.
-/

public section

namespace Papers.arxiv_2305_15196

open MeasureTheory BigOperators Convexity

private noncomputable abbrev eventInd {α : ℕ} (h : EuclideanSpace ℝ (Fin α) → ℝ) :
    EuclideanSpace ℝ (Fin α) → ℝ :=
  ({x | h x = 1} : Set (EuclideanSpace ℝ (Fin α))).indicator (1 : EuclideanSpace ℝ (Fin α) → ℝ)

private lemma real_sign_eq_one_iff {u : ℝ} : Real.sign u = 1 ↔ 0 < u := by
  refine ⟨fun hs ↦ ?_, Real.sign_of_pos⟩
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · exact hu
  · rw [Real.sign_zero] at hs; norm_num at hs
  · rw [Real.sign_of_neg hu] at hs; norm_num at hs

private lemma indicator_one_binary_and_mem_Icc {X : Type*} (s : Set X) (x : X) :
    (s.indicator (1 : X → ℝ) x = 0 ∨ s.indicator (1 : X → ℝ) x = 1) ∧
      s.indicator (1 : X → ℝ) x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

private lemma eventInd_mem_Icc {α : ℕ} (h : EuclideanSpace ℝ (Fin α) → ℝ)
    (x : EuclideanSpace ℝ (Fin α)) : eventInd h x ∈ Set.Icc (0 : ℝ) 1 :=
  (indicator_one_binary_and_mem_Icc _ x).2

private lemma half_pair_mem_stdSimplex :
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈
      Set.range fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ) := by
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun _ ↦ by norm_num, by simp⟩

private lemma lambdaDiscrepancy_const_eq_zero {α K : ℕ}
    (μT μStar : Measure (EuclideanSpace ℝ (Fin α))) {π : Fin K → ℝ}
    (hπ : ∑ k : Fin K, π k = 1) (fT : EuclideanSpace ℝ (Fin α) → ℝ) :
    lambdaDiscrepancy μT μStar π (fun _ ↦ fT) fT = 0 := by
  have hfn : ∀ x, |(∑ k : Fin K, π k * fT x) - fT x| = 0 := fun x ↦ by
    rw [← Finset.sum_mul, hπ, one_mul, sub_self, abs_zero]
  simp_rw [lambdaDiscrepancy_def, hfn, integral_zero, min_self]

private lemma finset_sup'_eq_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {g : ι → ℝ}
    (hg : ∀ i ∈ s, g i = 0) : s.sup' hs g = 0 := by
  have ⟨i₀, hi₀⟩ := hs
  exact le_antisymm (Finset.sup'_le hs g fun i hi ↦ (hg i hi).le)
    ((hg i₀ hi₀).symm.le.trans (Finset.le_sup' g hi₀))

private lemma twoPointJoint_isProbabilityMeasure {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (z₁ z₂ : X × Y) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z₁ +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z₂) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply]
  simp only [measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma fst_twoPointJoint {α β : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin α)) (y₁ y₂ : EuclideanSpace ℝ (Fin β)) :
    (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x₁, y₁) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x₂, y₂)).fst =
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₁ +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₂ := by
  rw [Measure.fst, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]

private lemma integral_twoPointMarginal {α : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin α)) (ϕ : EuclideanSpace ℝ (Fin α) → ℝ) :
    (∫ x, ϕ x ∂(ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₁ +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₂)) =
      (1 / 2 : ℝ) * ϕ x₁ + (1 / 2 : ℝ) * ϕ x₂ := by
  rw [integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]

private lemma ae_twoPointJoint_of_eq {α β : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin α)) (y₁ y₂ : EuclideanSpace ℝ (Fin β))
    {p : EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β) → Prop}
    (h₁ : p (x₁, y₁)) (h₂ : p (x₂, y₂)) :
    ∀ᵐ z ∂(ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x₁, y₁) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x₂, y₂)), p z := by
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simpa using h₁) _,
    Measure.ae_smul_measure (by simpa using h₂) _⟩

private lemma twoPointMarginal_ne_of_ne {α : ℕ}
    {x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin α)} (h₁ : x₁ ≠ y₁) (h₂ : x₁ ≠ y₂) :
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₁ +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₂ ≠
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac y₁ +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac y₂ := by
  intro heq
  have h0 : (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₁ +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x₂) {x₁} ≠ 0 := by
    rw [add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x₁)]
    intro hsum; have ha := (add_eq_zero.mp hsum).1; simp at ha
  have h1 : (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac y₁ +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac y₂) {x₁} = 0 := by
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton x₁),
      Measure.dirac_apply' _ (measurableSet_singleton x₁)]
    simp [h₁, h₂]
  exact h0 (heq ▸ h1)

/-- Genuine-carrier counterexample showing that for `α ≥ 2`, `β ≥ 1`, and `K = 2` distinct source
joint probability measures on `ℝ^α × ℝ^β`, replacing `tildeHDivergence` by `hDivergence` in the
target-to-mixture term strictly fails (`0 < 1`) even when every hypothesis in `H = {h₁, h₂}` is
Borel measurable and `{0, 1}`-valued and all source and target labeling functions belong to `H`. -/
theorem exists_counterexample_domainRisk_hDivergence {α β : ℕ} (hα : 2 ≤ α) (hβ : 1 ≤ β) :
    ∃ (P : Fin 2 → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
      (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
      (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
      (h₁ : EuclideanSpace ℝ (Fin α) → ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin α) → ℝ)
      (fT : EuclideanSpace ℝ (Fin α) → ℝ)
      (πStar : Fin 2 → ℝ),
      (∀ k, IsProbabilityMeasure (P k)) ∧
      IsProbabilityMeasure PT ∧
      (P 0).fst ≠ (P 1).fst ∧
      (∀ g ∈ H, Measurable g ∧ (∀ x, g x = 0 ∨ g x = 1) ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      h₁ ∈ H ∧ (∀ k, f k ∈ H) ∧ fT ∈ H ∧
      (∀ k, ∀ᵐ z ∂(P k), z.2 ⟨0, hβ⟩ = f k z.1) ∧
      (∀ᵐ z ∂PT, z.2 ⟨0, hβ⟩ = fT z.1) ∧
      πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) ∧
      IsMinOn (fun π ↦ hDivergence H PT.fst (mixtureMarginal P π))
        (Set.range fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) πStar ∧
      ∑ k : Fin 2, πStar k * domainRisk (P k).fst (f k) h₁ +
        hDivergence H PT.fst (mixtureMarginal P πStar) +
        (offDiagSourcePairs 2).sup' (offDiagSourcePairs_nonempty (by decide))
          (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
        lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT <
        domainRisk PT.fst fT h₁ := by
  let i₀ : Fin α := ⟨0, by omega⟩
  let i₁ : Fin α := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  let x00 : EuclideanSpace ℝ (Fin α) := 0
  let x11 : EuclideanSpace ℝ (Fin α) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let x00' : EuclideanSpace ℝ (Fin α) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
  let x11' : EuclideanSpace ℝ (Fin α) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  let x10 : EuclideanSpace ℝ (Fin α) := WithLp.toLp 2 fun i ↦ if i = i₀ then 1 else 0
  let x01 : EuclideanSpace ℝ (Fin α) := WithLp.toLp 2 fun i ↦ if i = i₁ then 1 else 0
  let y0 : EuclideanSpace ℝ (Fin β) := 0
  let y1 : EuclideanSpace ℝ (Fin β) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let P : Fin 2 → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) := fun k ↦
    if k = 0 then
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x00, y0) +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x11, y1)
    else
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x00', y0) +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x11', y1)
  have hP0 : (P 0).fst = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x00 +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x11 := fst_twoPointJoint x00 x11 y0 y1
  have hP1 : (P 1).fst = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x00' +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x11' := fst_twoPointJoint x00' x11' y0 y1
  let PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x10, y0) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (x01, y1)
  let h₁ : EuclideanSpace ℝ (Fin α) → ℝ :=
    ({x : EuclideanSpace ℝ (Fin α) | (1 / 2 : ℝ) ≤ x i₀}).indicator
      (1 : EuclideanSpace ℝ (Fin α) → ℝ)
  let h₂ : EuclideanSpace ℝ (Fin α) → ℝ :=
    ({x : EuclideanSpace ℝ (Fin α) | (1 / 2 : ℝ) ≤ x i₁}).indicator
      (1 : EuclideanSpace ℝ (Fin α) → ℝ)
  let H : Set (EuclideanSpace ℝ (Fin α) → ℝ) := {h₁, h₂}
  let f : Fin 2 → EuclideanSpace ℝ (Fin α) → ℝ := fun _ ↦ h₂
  let πStar : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hh₁_meas : Measurable h₁ :=
    measurable_one.indicator
      (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ i₀).measurable)
  have hh₂_meas : Measurable h₂ :=
    measurable_one.indicator
      (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ i₁).measurable)
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ by
    fin_cases k <;> exact twoPointJoint_isProbabilityMeasure _ _
  have hPT_prob : IsProbabilityMeasure PT := twoPointJoint_isProbabilityMeasure _ _
  have hval₁ : h₁ x00 = 0 ∧ h₁ x11 = 1 ∧ h₁ x00' = 0 ∧ h₁ x11' = 1 ∧ h₁ x10 = 1 ∧ h₁ x01 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [h₁, x00, x11, x00', x11', x10, x01, hi₀₁] <;> norm_num
  have hval₂ : h₂ x00 = 0 ∧ h₂ x11 = 1 ∧ h₂ x00' = 0 ∧ h₂ x11' = 1 ∧ h₂ x10 = 0 ∧ h₂ x01 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [h₂, x00, x11, x00', x11', x10, x01, hi₀₁.symm] <;> norm_num
  have hP_ne : (P 0).fst ≠ (P 1).fst := by
    rw [hP0, hP1]
    exact twoPointMarginal_ne_of_ne
      (fun h ↦ by
        have hv := congrArg (fun v : EuclideanSpace ℝ (Fin α) ↦ v i₀) h; simp [x00, x00'] at hv)
      (fun h ↦ by
        have hv := congrArg (fun v : EuclideanSpace ℝ (Fin α) ↦ v i₀) h; simp [x00, x11'] at hv)
  have hH_props :
      ∀ g ∈ H, Measurable g ∧ (∀ x, g x = 0 ∨ g x = 1) ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro g (rfl | rfl)
    · exact ⟨hh₁_meas, fun x ↦ (indicator_one_binary_and_mem_Icc _ x).1,
        fun x ↦ (indicator_one_binary_and_mem_Icc _ x).2⟩
    · exact ⟨hh₂_meas, fun x ↦ (indicator_one_binary_and_mem_Icc _ x).1,
        fun x ↦ (indicator_one_binary_and_mem_Icc _ x).2⟩
  have hind_half : ∀ g ∈ H, (∫ x, eventInd g x ∂PT.fst) = 1 / 2 ∧
      (∀ k : Fin 2, (∫ x, eventInd g x ∂(P k).fst) = 1 / 2) := by
    rintro g (rfl | rfl)
    · refine ⟨?_, fun k ↦ ?_⟩
      · rw [show PT.fst = _ from fst_twoPointJoint x10 x01 y0 y1, integral_twoPointMarginal]
        simp [eventInd, hval₁.2.2.2.2.1, hval₁.2.2.2.2.2]
      · fin_cases k
        · rw [Fin.zero_eta, hP0, integral_twoPointMarginal]; simp [eventInd, hval₁.1, hval₁.2.1]
        · rw [Fin.mk_one, hP1, integral_twoPointMarginal]
          simp [eventInd, hval₁.2.2.1, hval₁.2.2.2.1]
    · refine ⟨?_, fun k ↦ ?_⟩
      · rw [show PT.fst = _ from fst_twoPointJoint x10 x01 y0 y1, integral_twoPointMarginal]
        simp [eventInd, hval₂.2.2.2.2.1, hval₂.2.2.2.2.2]
      · fin_cases k
        · rw [Fin.zero_eta, hP0, integral_twoPointMarginal]; simp [eventInd, hval₂.1, hval₂.2.1]
        · rw [Fin.mk_one, hP1, integral_twoPointMarginal]
          simp [eventInd, hval₂.2.2.1, hval₂.2.2.2.1]
  have hdH_zero : ∀ {π : Fin 2 → ℝ},
      π ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) →
      hDivergence H PT.fst (mixtureMarginal P π) = 0 := fun {π} hπ ↦ by
    refine hDivergence_eq_zero_of_forall_eq fun g hg ↦ ?_
    have hg_meas : Measurable (eventInd g) :=
      measurable_one.indicator ((hH_props g hg).1 (measurableSet_singleton 1))
    have hg_bdd : ∀ x, ‖eventInd g x‖ ≤ 1 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (eventInd_mem_Icc g x).1]; exact (eventInd_mem_Icc g x).2
    change (∫ x, eventInd g x ∂PT.fst) = ∫ x, eventInd g x ∂(mixtureMarginal P π)
    rw [(hind_half g hg).1, integral_mixtureMarginal P hπ hg_meas 1 hg_bdd, Fin.sum_univ_two,
      (hind_half g hg).2 0, (hind_half g hg).2 1]
    have hsum : π 0 + π 1 = 1 := by
      simpa [Fin.sum_univ_two] using (StdSimplex.mem_range_toFun_comp_weights_iff.mp hπ).2
    linarith
  have htilde_src_zero : ∀ i j : Fin 2, tildeHDivergence H (P i).fst (P j).fst = 0 := by
    intro i j
    have heq_src : ∀ g g' : EuclideanSpace ℝ (Fin α) → ℝ, g ∈ H → g' ∈ H →
        ∀ x ∈ ({x00, x11, x00', x11'} : Set (EuclideanSpace ℝ (Fin α))), |g x - g' x| = 0 := by
      rintro g g' (rfl | rfl) (rfl | rfl) x (rfl | rfl | rfl | rfl) <;>
        simp [hval₁.1, hval₁.2.1, hval₁.2.2.1, hval₁.2.2.2.1,
          hval₂.1, hval₂.2.1, hval₂.2.2.1, hval₂.2.2.2.1]
    have hind_zero : ∀ φ ∈ tildeHypothesisSet H, ∀ k : Fin 2,
        (∫ x, eventInd φ x ∂(P k).fst) = 0 := by
      intro φ hφ k
      rcases mem_tildeHypothesisSet_iff.mp hφ with ⟨g, hg, g', hg', t, ht, rfl⟩
      have hnot1 : ∀ x ∈ ({x00, x11, x00', x11'} : Set (EuclideanSpace ℝ (Fin α))),
          eventInd (fun y ↦ Real.sign (|g y - g' y| - t)) x = 0 := fun x hx ↦ by
        have hne : Real.sign (|g x - g' x| - t) ≠ 1 :=
          mt real_sign_eq_one_iff.mp (by linarith [heq_src g g' hg hg' x hx, ht.1])
        simp [eventInd, hne]
      fin_cases k
      · rw [Fin.zero_eta, hP0, integral_twoPointMarginal,
          hnot1 x00 (Or.inl rfl), hnot1 x11 (Or.inr (Or.inl rfl))]; ring
      · rw [Fin.mk_one, hP1, integral_twoPointMarginal,
          hnot1 x00' (Or.inr (Or.inr (Or.inl rfl))),
          hnot1 x11' (Or.inr (Or.inr (Or.inr rfl)))]; ring
    rw [tildeHDivergence_def]
    refine hDivergence_eq_zero_of_forall_eq fun φ hφ ↦ ?_
    change (∫ x, eventInd φ x ∂(P i).fst) = ∫ x, eventInd φ x ∂(P j).fst
    rw [hind_zero φ hφ i, hind_zero φ hφ j]
  have hsrc_risk : ∀ k : Fin 2, domainRisk (P k).fst (f k) h₁ = 0 := fun k ↦ by
    fin_cases k
    · dsimp only [Fin.zero_eta, f]; rw [domainRisk_def, hP0, integral_twoPointMarginal]
      simp [hval₁.1, hval₁.2.1, hval₂.1, hval₂.2.1]
    · dsimp only [Fin.mk_one, f]; rw [domainRisk_def, hP1, integral_twoPointMarginal]
      simp [hval₁.2.2.1, hval₁.2.2.2.1, hval₂.2.2.1, hval₂.2.2.2.1]
  have htgt_risk : domainRisk PT.fst h₂ h₁ = 1 := by
    rw [domainRisk_def, show PT.fst = _ from fst_twoPointJoint x10 x01 y0 y1,
      integral_twoPointMarginal]
    simp [hval₁.2.2.2.2.1, hval₁.2.2.2.2.2, hval₂.2.2.2.2.1, hval₂.2.2.2.2.2]; norm_num
  have hlam_zero : lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f h₂ = 0 :=
    lambdaDiscrepancy_const_eq_zero _ _ (by simp [πStar]) h₂
  have hsup_zero :
      (offDiagSourcePairs 2).sup' (offDiagSourcePairs_nonempty (by decide))
        (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) = 0 :=
    finset_sup'_eq_zero _ fun p _ ↦ htilde_src_zero p.1 p.2
  refine ⟨P, PT, H, h₁, f, h₂, πStar, hP_prob, hPT_prob, hP_ne, hH_props,
    Or.inl rfl, fun _ ↦ Or.inr rfl, Or.inr rfl, ?_, ?_, half_pair_mem_stdSimplex, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ae_twoPointJoint_of_eq x00 x11 y0 y1 (by simp [y0, f, hval₂.1])
        (by simp [y1, f, hval₂.2.1])
    · exact ae_twoPointJoint_of_eq x00' x11' y0 y1 (by simp [y0, f, hval₂.2.2.1])
        (by simp [y1, f, hval₂.2.2.2.1])
  · exact ae_twoPointJoint_of_eq x10 x01 y0 y1 (by simp [y0, hval₂.2.2.2.2.1])
      (by simp [y1, hval₂.2.2.2.2.2])
  · intro π _
    change hDivergence H PT.fst (mixtureMarginal P πStar) ≤
      hDivergence H PT.fst (mixtureMarginal P π)
    rw [hdH_zero half_pair_mem_stdSimplex]
    exact hDivergence_nonneg _ _ _
  · have hdH0 : hDivergence H PT.fst (mixtureMarginal P πStar) = 0 :=
      hdH_zero half_pair_mem_stdSimplex
    simp [hsrc_risk, hdH0, hsup_zero, hlam_zero, htgt_risk]

/-- Genuine-carrier counterexample showing that for `α ≥ 1`, `β ≥ 1`, and `K = 2` distinct source
joint probability measures on `ℝ^α × ℝ^β`, omitting realizability `f^T ∈ H` causes even the
`tildeHDivergence`-repaired bound to fail strictly (`0 < 1`) for continuous `[0, 1]`-valued true
labeling functions `f 0 = f 1 = fT ∉ H`. -/
theorem exists_counterexample_domainRisk_unrealizable {α β : ℕ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    ∃ (P : Fin 2 → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
      (PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)))
      (H : Set (EuclideanSpace ℝ (Fin α) → ℝ))
      (h₀ : EuclideanSpace ℝ (Fin α) → ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin α) → ℝ)
      (fT : EuclideanSpace ℝ (Fin α) → ℝ)
      (πStar : Fin 2 → ℝ),
      (∀ k, IsProbabilityMeasure (P k)) ∧
      IsProbabilityMeasure PT ∧
      (P 0).fst ≠ (P 1).fst ∧
      (∀ g ∈ H, Continuous g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      h₀ ∈ H ∧ fT ∉ H ∧
      Continuous fT ∧ (∀ x, fT x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, f k = fT) ∧
      (∀ k, ∀ᵐ z ∂(P k), z.2 ⟨0, hβ⟩ = f k z.1) ∧
      (∀ᵐ z ∂PT, z.2 ⟨0, hβ⟩ = fT z.1) ∧
      πStar ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) ∧
      IsMinOn (fun π ↦ hDivergence H PT.fst (mixtureMarginal P π))
        (Set.range fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) πStar ∧
      IsMinOn (fun π ↦ tildeHDivergence H PT.fst (mixtureMarginal P π))
        (Set.range fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) πStar ∧
      ∑ k : Fin 2, πStar k * domainRisk (P k).fst (f k) h₀ +
        tildeHDivergence H PT.fst (mixtureMarginal P πStar) +
        (offDiagSourcePairs 2).sup' (offDiagSourcePairs_nonempty (by decide))
          (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) +
        lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT <
        domainRisk PT.fst fT h₀ := by
  let i₀ : Fin α := ⟨0, hα⟩
  let xS0 : EuclideanSpace ℝ (Fin α) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let xS1 : EuclideanSpace ℝ (Fin α) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  let xT : EuclideanSpace ℝ (Fin α) := 0
  let y0 : EuclideanSpace ℝ (Fin β) := 0
  let y1 : EuclideanSpace ℝ (Fin β) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let P : Fin 2 → Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) := fun k ↦
    if k = 0 then Measure.dirac (xS0, y1) else Measure.dirac (xS1, y1)
  let PT : Measure (EuclideanSpace ℝ (Fin α) × EuclideanSpace ℝ (Fin β)) :=
    Measure.dirac (xT, y0)
  let h₀ : EuclideanSpace ℝ (Fin α) → ℝ := fun _ ↦ 1
  let H : Set (EuclideanSpace ℝ (Fin α) → ℝ) := {h₀}
  let fT : EuclideanSpace ℝ (Fin α) → ℝ := fun x ↦ min 1 (max 0 (x i₀))
  let f : Fin 2 → EuclideanSpace ℝ (Fin α) → ℝ := fun _ ↦ fT
  let πStar : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ by
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, P, reduceIte] <;> infer_instance
  have hP_ne : (P 0).fst ≠ (P 1).fst := by
    intro heq
    have h0 : (P 0).fst {xS0} = 1 := by simp [P, Measure.fst, Measure.map_dirac' measurable_fst]
    have hx_ne : xS0 ≠ xS1 := fun h ↦ by
      have hv := congrArg (fun v : EuclideanSpace ℝ (Fin α) ↦ v i₀) h; simp [xS0, xS1] at hv
    have h1 : (P 1).fst {xS0} = 0 := by
      simp [P, Measure.fst, Measure.map_dirac' measurable_fst,
        Measure.dirac_apply' _ (measurableSet_singleton xS0), hx_ne]
    rw [heq, h1] at h0; exact zero_ne_one h0
  have hdH_all : ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin α)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], hDivergence H μ ν = 0 := by
    intro μ ν _ _
    refine hDivergence_eq_zero_of_forall_eq ?_
    rintro g rfl
    simp [h₀]
  have htilde_all : ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin α)))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], tildeHDivergence H μ ν = 0 := by
    intro μ ν _ _
    rw [tildeHDivergence_def]
    refine hDivergence_eq_zero_of_forall_eq ?_
    intro φ hφ
    rcases mem_tildeHypothesisSet_iff.mp hφ with ⟨g, rfl, g', rfl, t, ht, rfl⟩
    have hne1 : Real.sign (-t) ≠ 1 := mt real_sign_eq_one_iff.mp (by linarith [ht.1])
    simp [h₀, hne1]
  have hsrc_risk : ∀ k : Fin 2, domainRisk (P k).fst (f k) h₀ = 0 := fun k ↦ by
    fin_cases k <;>
      simp [domainRisk_def, P, Measure.fst, Measure.map_dirac' measurable_fst,
        f, fT, h₀, xS0, xS1]
  have htgt_risk : domainRisk PT.fst fT h₀ = 1 := by
    simp [domainRisk_def, PT, Measure.fst, Measure.map_dirac' measurable_fst, fT, h₀, xT]
  have hlam_zero : lambdaDiscrepancy PT.fst (mixtureMarginal P πStar) πStar f fT = 0 :=
    lambdaDiscrepancy_const_eq_zero _ _ (by simp [πStar]) fT
  have hsup_zero :
      (offDiagSourcePairs 2).sup' (offDiagSourcePairs_nonempty (by decide))
        (fun p ↦ tildeHDivergence H (P p.1).fst (P p.2).fst) = 0 :=
    finset_sup'_eq_zero _ fun p _ ↦ by
      have hp1 : IsProbabilityMeasure (P p.1) := hP_prob p.1
      have hp2 : IsProbabilityMeasure (P p.2) := hP_prob p.2
      exact htilde_all (P p.1).fst (P p.2).fst
  refine ⟨P, PT, H, h₀, f, fT, πStar, hP_prob, inferInstance, hP_ne, ?_, rfl, ?_, ?_, ?_,
    fun _ ↦ rfl, ?_, ?_, half_pair_mem_stdSimplex, ?_, ?_, ?_⟩
  · rintro g rfl; exact ⟨continuous_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  · intro hmem; have h01 : fT xT = h₀ xT := congrFun hmem xT; simp [fT, h₀, xT] at h01
  · exact continuous_const.min (continuous_const.max (PiLp.continuous_apply 2 _ i₀))
  · exact fun x ↦ ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
  · intro k; fin_cases k <;> simp [P, y1, f, fT, xS0, xS1]
  · simp [PT, y0, fT, xT]
  · intro π _
    have hmix_prob : IsProbabilityMeasure (mixtureMarginal P πStar) :=
      isProbabilityMeasure_mixtureMarginal P half_pair_mem_stdSimplex
    change hDivergence H PT.fst (mixtureMarginal P πStar) ≤
      hDivergence H PT.fst (mixtureMarginal P π)
    rw [hdH_all PT.fst (mixtureMarginal P πStar)]
    exact hDivergence_nonneg _ _ _
  · intro π _
    have hmix_prob : IsProbabilityMeasure (mixtureMarginal P πStar) :=
      isProbabilityMeasure_mixtureMarginal P half_pair_mem_stdSimplex
    change tildeHDivergence H PT.fst (mixtureMarginal P πStar) ≤
      tildeHDivergence H PT.fst (mixtureMarginal P π)
    rw [htilde_all PT.fst (mixtureMarginal P πStar)]
    exact tildeHDivergence_nonneg H PT.fst (mixtureMarginal P π)
  · have hmix_prob : IsProbabilityMeasure (mixtureMarginal P πStar) :=
      isProbabilityMeasure_mixtureMarginal P half_pair_mem_stdSimplex
    simp [hsrc_risk, htilde_all PT.fst (mixtureMarginal P πStar), hsup_zero, hlam_zero, htgt_risk]

end Papers.arxiv_2305_15196
