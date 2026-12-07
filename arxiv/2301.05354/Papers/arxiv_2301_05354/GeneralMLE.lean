module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Yue Liu, Jiaquan Lu, "Maximum
   Likelihood Estimation for Maximal Distribution under Sublinear Expectation",
   arXiv:2301.05354v1, https://arxiv.org/abs/2301.05354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05354.Defs
public import Papers.arxiv_2301_05354.IndependentMLE

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Compactness.Compact

/-!
# General Maximum Likelihood Estimation without Independence

This module formalizes Section 4 of Xinpeng Li, Yue Liu, and Jiaquan Lu, *Maximum Likelihood
Estimation for Maximal Distribution under Sublinear Expectation* (`arXiv:2301.05354v1`), proved
entirely under standard Lean axioms.

## Main results

* `Papers.arxiv_2301_05354.prod_lip_le_prod_max_of_maximal`,
  `Papers.arxiv_2301_05354.sampleCapacity_le_prod_singleCapacity`,
  `Papers.arxiv_2301_05354.sampleCapacity_le_maximalLikelihood`,
  `Papers.arxiv_2301_05354.maximalLikelihood_eq_one_of_sampleCapacity_pos`,
  `Papers.arxiv_2301_05354.sampleMin_sampleMax_subset_of_sampleCapacity_pos`: sound upper
  bounds for products of bounded Lipschitz functions and joint sample capacities of dependent
  maximal samples (eqs. in Theorem 4.1).
* `Papers.arxiv_2301_05354.counterexX`, `Papers.arxiv_2301_05354.counterexSupport`,
  `Papers.arxiv_2301_05354.counterexCredal`, `Papers.arxiv_2301_05354.counterexExp`,
  `Papers.arxiv_2301_05354.theorem_4_1_disproof`,
  `Papers.arxiv_2301_05354.theorem_4_1_standing_hypotheses_nonvacuous`: genuine-carrier
  counterexample refuting unrestricted Theorem 4.1 (`thmle2`), together with non-vacuity of the
  Section 4 standing hypotheses for both strictly dependent and i.i.d. maximal models.
* `Papers.arxiv_2301_05354.theorem_4_1_repair_of_pos`,
  `Papers.arxiv_2301_05354.theorem_4_1_iff_of_realizable`,
  `Papers.arxiv_2301_05354.theorem_4_1_of_eq_one`: sharp necessary and sufficient condition
  under which `(sampleMin, sampleMax)` is the unique minimax MLE without independence.
* `Papers.arxiv_2301_05354.windowMean`, `Papers.arxiv_2301_05354.windowSampleVar`,
  `Papers.arxiv_2301_05354.windowSampleVar_eq_sum_sq_sub`,
  `Papers.arxiv_2301_05354.windowVarEstMin`, `Papers.arxiv_2301_05354.windowVarEstMax`,
  `Papers.arxiv_2301_05354.windowVarEst_isUnique_minimaxMLE`,
  `Papers.arxiv_2301_05354.rollingWindow_not_independent`: rolling-window variance estimators
  and non-independence of overlapping window sample variances (Section 4 and Remark 4.2).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2301_05354

/-! ### 1. Sound inequalities and bounds for dependent maximal samples -/

section DependentBounds

/-- For a 1D maximal random variable `X` on `[μ_lo, μ_hi]` and a globally Lipschitz function `φ`,
the positive excess `max (φ(X) - sup_{t ∈ [μ_lo, μ_hi]} φ(t)) 0` has sublinear expectation `0`. -/
private theorem expectation_posPart_sub_sSup_eq_zero {Ω : Type*} {E : (Ω → ℝ) → ℝ}
    {μ_lo μ_hi : ℝ} {X : Ω → ℝ} (hmax : IsMaximal1D E μ_lo μ_hi X)
    {φ : ℝ → ℝ} (hφ : IsLipFun φ) :
    E (fun ω ↦ Max.max (φ (X ω) - sSup (φ '' Set.Icc μ_lo μ_hi)) 0) = 0 := by
  obtain ⟨hμ_le, hmax_eq⟩ := isMaximal1D_iff.mp hmax
  set M : ℝ := sSup (φ '' Set.Icc μ_lo μ_hi)
  have hlip : IsLipFun (fun t : ℝ ↦ Max.max (φ t - M) 0) :=
    (hφ.sub (isLipFun_const M)).posPart
  rw [hmax_eq _ hlip]
  have hbdd_φ : BddAbove (φ '' Set.Icc μ_lo μ_hi) :=
    (isCompact_Icc.image hφ.continuous).bddAbove
  have hne : (Set.Icc μ_lo μ_hi).Nonempty := Set.nonempty_Icc.mpr hμ_le
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hle : φ t ≤ M := le_csSup hbdd_φ ⟨t, ht, rfl⟩
    exact max_le (sub_nonpos.mpr hle) le_rfl
  · have hbdd_ψ : BddAbove ((fun t : ℝ ↦ Max.max (φ t - M) 0) '' Set.Icc μ_lo μ_hi) :=
      (isCompact_Icc.image hlip.continuous).bddAbove
    have hle : φ μ_lo ≤ M := le_csSup hbdd_φ ⟨μ_lo, ⟨le_rfl, hμ_le⟩, rfl⟩
    exact le_csSup hbdd_ψ ⟨μ_lo, ⟨le_rfl, hμ_le⟩, max_eq_right (sub_nonpos.mpr hle)⟩

/-- Upper bound for the sublinear expectation of a product of nonnegative bounded Lipschitz
functions evaluated at possibly dependent 1D maximal random variables. -/
theorem prod_lip_le_prod_max_of_maximal {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} {μ_lo μ_hi : ℝ} (hE : SublinearExpSpace 𝓗 E) :
    ∀ {n : ℕ} {X : Fin n → Ω → ℝ}, (∀ i, X i ∈ 𝓗) →
      (∀ i, IsMaximal1D E μ_lo μ_hi (X i)) →
      ∀ {φ : Fin n → ℝ → ℝ}, (∀ i, IsBoundedLipFun (φ i)) → (∀ i t, 0 ≤ φ i t) →
        E (fun ω ↦ ∏ i : Fin n, φ i (X i ω)) ≤
          ∏ i : Fin n, sSup (φ i '' Set.Icc μ_lo μ_hi)
  | 0, _, _, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact (hE.map_one).le
  | m + 1, X, hX, hmax, φ, hφ, hφ_nn => by
    have hsplit : (fun ω ↦ ∏ i : Fin (m + 1), φ i (X i ω)) =
        fun ω ↦ (∏ i : Fin m, φ i.castSucc (X i.castSucc ω)) *
          φ (Fin.last m) (X (Fin.last m) ω) := by
      ext ω; exact Fin.prod_univ_castSucc _
    rw [hsplit, Fin.prod_univ_castSucc]
    set P : Ω → ℝ := fun ω ↦ ∏ i : Fin m, φ i.castSucc (X i.castSucc ω)
    set M_last : ℝ := sSup (φ (Fin.last m) '' Set.Icc μ_lo μ_hi)
    set R : Ω → ℝ := fun ω ↦ Max.max (φ (Fin.last m) (X (Fin.last m) ω) - M_last) 0
    have hμ_le : μ_lo ≤ μ_hi := (isMaximal1D_iff.mp (hmax (Fin.last m))).1
    have hbdd_last : BddAbove (φ (Fin.last m) '' Set.Icc μ_lo μ_hi) :=
      (isCompact_Icc.image (hφ (Fin.last m)).isLipFun.continuous).bddAbove
    have hM_nn : 0 ≤ M_last :=
      (hφ_nn (Fin.last m) μ_lo).trans (le_csSup hbdd_last ⟨μ_lo, ⟨le_rfl, hμ_le⟩, rfl⟩)
    have hP_nn : ∀ ω, 0 ≤ P ω := fun ω ↦ Finset.prod_nonneg fun i _ ↦ hφ_nn i.castSucc _
    let B : ℝ := ∏ i : Fin m, Max.max (isBoundedLipFun_iff.mp (hφ i.castSucc)).2.choose 0
    have hB_nn : 0 ≤ B := Finset.prod_nonneg fun i _ ↦ le_max_right _ _
    have hP_le_B : ∀ ω, P ω ≤ B := fun ω ↦
      Finset.prod_le_prod₀ (fun i _ ↦ hφ_nn i.castSucc _) fun i _ ↦
        (le_abs_self _).trans
          (((isBoundedLipFun_iff.mp (hφ i.castSucc)).2.choose_spec _).trans (le_max_left _ _))
    have hP_mem : P ∈ 𝓗 :=
      hE.isLipClosed.prod_comp_mem_of_bdd (fun i ↦ hX i.castSucc) (fun i ↦ hφ i.castSucc)
    have hR_mem : R ∈ 𝓗 :=
      hE.isLipClosed.comp_one (hX (Fin.last m))
        (((hφ (Fin.last m)).isLipFun.sub (isLipFun_const M_last)).posPart)
    have hprod_mem : (fun ω ↦ P ω * φ (Fin.last m) (X (Fin.last m) ω)) ∈ 𝓗 := by
      rw [← hsplit]
      exact hE.isLipClosed.prod_comp_mem_of_bdd hX hφ
    have hbound_mem : (fun ω ↦ M_last * P ω + B * R ω) ∈ 𝓗 :=
      𝓗.add_mem (𝓗.smul_mem M_last hP_mem) (𝓗.smul_mem B hR_mem)
    have hpt : ∀ ω, P ω * φ (Fin.last m) (X (Fin.last m) ω) ≤ M_last * P ω + B * R ω := fun ω ↦ by
      have ha : φ (Fin.last m) (X (Fin.last m) ω) ≤ M_last + R ω := by
        have := le_max_left (φ (Fin.last m) (X (Fin.last m) ω) - M_last) 0
        dsimp only [R]; linarith
      have hR_nn : 0 ≤ R ω := le_max_right _ _
      calc P ω * φ (Fin.last m) (X (Fin.last m) ω)
          ≤ P ω * (M_last + R ω) := mul_le_mul_of_nonneg_left ha (hP_nn ω)
        _ = M_last * P ω + P ω * R ω := by ring
        _ ≤ M_last * P ω + B * R ω :=
            add_le_add_right (mul_le_mul_of_nonneg_right (hP_le_B ω) hR_nn) _
    have hR_zero : E R = 0 :=
      expectation_posPart_sub_sSup_eq_zero (hmax (Fin.last m)) (hφ (Fin.last m)).isLipFun
    have hih : E P ≤ ∏ i : Fin m, sSup (φ i.castSucc '' Set.Icc μ_lo μ_hi) :=
      prod_lip_le_prod_max_of_maximal hE (fun i ↦ hX i.castSucc) (fun i ↦ hmax i.castSucc)
        (fun i ↦ hφ i.castSucc) (fun i ↦ hφ_nn i.castSucc)
    calc E (fun ω ↦ P ω * φ (Fin.last m) (X (Fin.last m) ω))
        ≤ E (fun ω ↦ M_last * P ω + B * R ω) := hE.mono hprod_mem hbound_mem hpt
      _ ≤ E (fun ω ↦ M_last * P ω) + E (fun ω ↦ B * R ω) :=
          hE.map_add_le (𝓗.smul_mem M_last hP_mem) (𝓗.smul_mem B hR_mem)
      _ = M_last * E P + B * E R := by
          rw [hE.map_smul_of_nonneg hM_nn hP_mem, hE.map_smul_of_nonneg hB_nn hR_mem]
      _ = M_last * E P := by rw [hR_zero, mul_zero, add_zero]
      _ ≤ M_last * (∏ i : Fin m, sSup (φ i.castSucc '' Set.Icc μ_lo μ_hi)) :=
          mul_le_mul_of_nonneg_left hih hM_nn
      _ = (∏ i : Fin m, sSup (φ i.castSucc '' Set.Icc μ_lo μ_hi)) * M_last := mul_comm _ _

/-- Without any independence hypothesis, the joint sample capacity of 1D maximal random variables
is bounded above by the product of their marginal point capacities. -/
theorem sampleCapacity_le_prod_singleCapacity {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} {n : ℕ} {μ_lo μ_hi : ℝ}
    (hE : SublinearExpSpace 𝓗 E) (hrep : CredalRepresented 𝓗 E ℳ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗)
    (hmax : ∀ i, IsMaximal1D E μ_lo μ_hi (X i)) (x : Fin n → ℝ) :
    sampleCapacity ℳ X x ≤ ∏ i : Fin n, singleCapacity ℳ (X i) (x i) := by
  have hrep' := hrep
  rw [credalRepresented_def] at hrep'
  obtain ⟨hℳ_ne, _, _⟩ := hrep'
  have hsingle : ∀ i : Fin n,
      singleCapacity ℳ (X i) (x i) = if x i ∈ Set.Icc μ_lo μ_hi then 1 else 0 := fun i ↦
    singleCapacity_maximal hE hrep (hX i) (hmax i) (x i)
  simp_rw [hsingle]
  by_cases hall : ∀ i, x i ∈ Set.Icc μ_lo μ_hi
  · have hprod : (∏ i : Fin n, if x i ∈ Set.Icc μ_lo μ_hi then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (hall i)).elim
    rw [hprod, sampleCapacity_apply, upperProb_apply]
    obtain ⟨P₀, hP₀⟩ := hℳ_ne
    refine csSup_le ⟨_, ⟨(P₀ : Measure Ω), ⟨P₀, hP₀, rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨μ, ⟨Q, _, rfl⟩, rfl⟩
    exact measureReal_le_one
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hprod : (∏ i : Fin n, if x i ∈ Set.Icc μ_lo μ_hi then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim)
    rw [hprod]
    have hle_single : sampleCapacity ℳ X x ≤ singleCapacity ℳ (X i₀) (x i₀) := by
      rw [sampleCapacity_apply, singleCapacity_apply, upperProb_apply, upperProb_apply]
      obtain ⟨P₀, hP₀⟩ := hℳ_ne
      have hbdd : BddAbove ((fun μ : Measure Ω ↦ μ.real {ω | X i₀ ω = x i₀}) ''
          (ProbabilityMeasure.toMeasure '' ℳ)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨μ, ⟨Q, _, rfl⟩, rfl⟩
        exact measureReal_le_one
      refine csSup_le ⟨_, ⟨(P₀ : Measure Ω), ⟨P₀, hP₀, rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨μ, ⟨Q, hQ, rfl⟩, rfl⟩
      have hmono : (Q : Measure Ω).real {ω | ∀ i, X i ω = x i} ≤
          (Q : Measure Ω).real {ω | X i₀ ω = x i₀} :=
        measureReal_mono (fun _ hω ↦ hω i₀)
      exact hmono.trans (le_csSup hbdd ⟨(Q : Measure Ω), ⟨Q, hQ, rfl⟩, rfl⟩)
    rw [hsingle i₀, ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim] at hle_single
    exact hle_single

/-- Without independence, the joint sample capacity of nonempty 1D maximal random variables is
bounded above by the maximal likelihood function `maximalLikelihood x μ_lo μ_hi`. -/
theorem sampleCapacity_le_maximalLikelihood {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} {n : ℕ} (hn : 0 < n) {μ_lo μ_hi : ℝ}
    (hE : SublinearExpSpace 𝓗 E) (hrep : CredalRepresented 𝓗 E ℳ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗)
    (hmax : ∀ i, IsMaximal1D E μ_lo μ_hi (X i)) (x : Fin n → ℝ) :
    sampleCapacity ℳ X x ≤ maximalLikelihood x μ_lo μ_hi := by
  have hle := sampleCapacity_le_prod_singleCapacity hE hrep hX hmax x
  have hμ_le : μ_lo ≤ μ_hi := (isMaximal1D_iff.mp (hmax ⟨0, hn⟩)).1
  have hsingle : ∀ i : Fin n,
      singleCapacity ℳ (X i) (x i) = if x i ∈ Set.Icc μ_lo μ_hi then 1 else 0 := fun i ↦
    singleCapacity_maximal hE hrep (hX i) (hmax i) (x i)
  have hprod_eq : (∏ i : Fin n, singleCapacity ℳ (X i) (x i)) =
      maximalLikelihood x μ_lo μ_hi := by
    simp_rw [hsingle, maximalLikelihood_apply]
    by_cases hall : ∀ i, x i ∈ Set.Icc μ_lo μ_hi
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hμ_le, hall⟩).elim]
      exact Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (hall i)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hall h.2).elim]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim)
  exact hle.trans hprod_eq.le

/-- If a sample has strictly positive joint sample capacity under a maximal marginal model, then
its maximal likelihood equals `1`. -/
theorem maximalLikelihood_eq_one_of_sampleCapacity_pos {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} {ℳ : Set (ProbabilityMeasure Ω)} {n : ℕ} (hn : 0 < n) {μ_lo μ_hi : ℝ}
    (hE : SublinearExpSpace 𝓗 E) (hrep : CredalRepresented 𝓗 E ℳ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗)
    (hmax : ∀ i, IsMaximal1D E μ_lo μ_hi (X i)) {x : Fin n → ℝ}
    (hpos : 0 < sampleCapacity ℳ X x) :
    maximalLikelihood x μ_lo μ_hi = 1 := by
  have hle := sampleCapacity_le_maximalLikelihood hn hE hrep hX hmax x
  have hml_pos : 0 < maximalLikelihood x μ_lo μ_hi := lt_of_lt_of_le hpos hle
  rw [maximalLikelihood_apply] at hml_pos ⊢
  by_contra hne
  have hnot : ¬ (μ_lo ≤ μ_hi ∧ ∀ i, x i ∈ Set.Icc μ_lo μ_hi) := fun h ↦
    hne (ite_eq_left_iff.mpr fun hc ↦ (hc h).elim)
  rw [ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim] at hml_pos
  exact lt_irrefl (0 : ℝ) hml_pos

/-- If a sample has strictly positive joint sample capacity under a maximal marginal model, then
the sample range `[sampleMin hn x, sampleMax hn x]` is contained in `[μ_lo, μ_hi]`. -/
theorem sampleMin_sampleMax_subset_of_sampleCapacity_pos {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} {ℳ : Set (ProbabilityMeasure Ω)} {n : ℕ} (hn : 0 < n) {μ_lo μ_hi : ℝ}
    (hE : SublinearExpSpace 𝓗 E) (hrep : CredalRepresented 𝓗 E ℳ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗)
    (hmax : ∀ i, IsMaximal1D E μ_lo μ_hi (X i)) {x : Fin n → ℝ}
    (hpos : 0 < sampleCapacity ℳ X x) :
    μ_lo ≤ sampleMin hn x ∧ sampleMax hn x ≤ μ_hi := by
  have heq := maximalLikelihood_eq_one_of_sampleCapacity_pos hn hE hrep hX hmax hpos
  rw [maximalLikelihood_apply] at heq
  have hcond : μ_lo ≤ μ_hi ∧ ∀ i, x i ∈ Set.Icc μ_lo μ_hi := by
    by_contra hnot
    rw [ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim] at heq
    norm_num at heq
  exact (mem_Icc_iff_sampleMin_sampleMax hn x μ_lo μ_hi).mp hcond

end DependentBounds

/-! ### 2. Disproof of unrestricted Theorem 4.1 (`thmle2`) and non-vacuity -/

section CompactSupHelpers

/-- Supremum of `f` over a nonempty compact subset `S` of a metric space defines a
`SublinearExpSpace` on `lipSubmodule E`. -/
private theorem compactSup_sublinearExpSpace {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    SublinearExpSpace (lipSubmodule E) (fun f : E → ℝ ↦ sSup (f '' S)) := by
  refine SublinearExpSpace.mk (isLipClosed_lipSubmodule E) ?_ ?_ ?_ ?_
  · intro f g _ hg hle
    have hbdd_g : BddAbove (g '' S) :=
      (hS_comp.image (mem_lipSubmodule_iff.mp hg).continuous).bddAbove
    refine csSup_le (hS_ne.image f) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hle p).trans (le_csSup hbdd_g ⟨p, hp, rfl⟩)
  · intro c
    have ⟨p₀, hp₀⟩ := hS_ne
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨_, _, rfl⟩; exact le_rfl
    · exact le_csSup ⟨c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ ⟨p₀, hp₀, rfl⟩
  · intro f g hf hg
    have hbdd_f : BddAbove (f '' S) :=
      (hS_comp.image (mem_lipSubmodule_iff.mp hf).continuous).bddAbove
    have hbdd_g : BddAbove (g '' S) :=
      (hS_comp.image (mem_lipSubmodule_iff.mp hg).continuous).bddAbove
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact add_le_add (le_csSup hbdd_f ⟨p, hp, rfl⟩) (le_csSup hbdd_g ⟨p, hp, rfl⟩)
  · intro c f hc hf
    have hf' : IsLipFun f := mem_lipSubmodule_iff.mp hf
    have hbdd_f : BddAbove (f '' S) := (hS_comp.image hf'.continuous).bddAbove
    have hbdd_cf : BddAbove ((c • f) '' S) :=
      (hS_comp.image (hf'.smul c).continuous).bddAbove
    obtain ⟨p_star, hp_star, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hf'.continuous.continuousOn
    have hsSup_f : sSup (f '' S) = f p_star :=
      le_antisymm (csSup_le (hS_ne.image f) fun _ ⟨p, hp, hpEq⟩ ↦ hpEq ▸ hmax hp)
        (le_csSup hbdd_f ⟨p_star, hp_star, rfl⟩)
    rw [hsSup_f]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact mul_le_mul_of_nonneg_left (hmax hp) hc
    · exact le_csSup hbdd_cf ⟨p_star, hp_star, rfl⟩

/-- Supremum of `f` over a nonempty compact subset `S` of a metric space is credally represented
by `{δ_p | p ∈ S}`. -/
private theorem compactSup_credalRepresented {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]
    {S : Set E} (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    CredalRepresented (lipSubmodule E) (fun f : E → ℝ ↦ sSup (f '' S))
      (diracProbMeasure '' S) := by
  rw [credalRepresented_def]
  refine ⟨hS_ne.image _, hS_comp.image continuous_diracProbMeasure, fun f hf ↦ ?_⟩
  have hcont : Continuous f := (mem_lipSubmodule_iff.mp hf).continuous
  have hint : ∀ P ∈ diracProbMeasure '' S, Integrable f (P : Measure E) := by
    rintro _ ⟨p, _, rfl⟩
    rw [toMeasure_diracProbMeasure]
    exact integrable_dirac (f := f) (a := p) (lt_top_iff_ne_top.mpr ENNReal.coe_ne_top)
  have heval : ∀ p : E, ∫ ω, f ω ∂((diracProbMeasure p : ProbabilityMeasure E) : Measure E) =
      f p := fun p ↦ by
    rw [toMeasure_diracProbMeasure]
    exact MeasureTheory.integral_dirac' f p hcont.stronglyMeasurable
  obtain ⟨p_star, hp_star, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hcont.continuousOn
  have hbdd : BddAbove (f '' S) := (hS_comp.image hcont).bddAbove
  have hsSup_eq : sSup (f '' S) = f p_star :=
    le_antisymm (csSup_le (hS_ne.image f) fun _ ⟨p, hp, hpEq⟩ ↦ hpEq ▸ hmax hp)
      (le_csSup hbdd ⟨p_star, hp_star, rfl⟩)
  refine ⟨hint, ⟨diracProbMeasure p_star, ⟨p_star, hp_star, rfl⟩, by rw [hsSup_eq, heval]⟩, ?_⟩
  rw [upperExpectation_apply]
  have himg : (fun P : Measure E ↦ ∫ ω, f ω ∂P) ''
      (ProbabilityMeasure.toMeasure '' (diracProbMeasure '' S)) = f '' S := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨p, hp, (heval p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨diracProbMeasure p, ⟨p, hp, rfl⟩, rfl⟩, heval p⟩
  rw [himg]

end CompactSupHelpers

section CounterexampleAndNonVacuity

/-- Coordinate random variables `(X₀, X₁) = (Prod.fst, Prod.snd)` on `ℝ × ℝ`. -/
def counterexX : Fin 2 → (ℝ × ℝ) → ℝ := ![Prod.fst, Prod.snd]

/-- Definitional unfolding of `counterexX`. -/
theorem counterexX_def : counterexX = ![Prod.fst, Prod.snd] := by rfl

/-- Evaluation of `counterexX` at coordinate `0`. -/
@[simp] theorem counterexX_zero (p : ℝ × ℝ) : counterexX 0 p = p.1 := by rfl

/-- Evaluation of `counterexX` at coordinate `1`. -/
@[simp] theorem counterexX_one (p : ℝ × ℝ) : counterexX 1 p = p.2 := by rfl

/-- Dependent compact support in `[μ_lo, μ_hi]²` enforcing `|p.1 - p.2| ≤ (μ_hi - μ_lo) / 2`. -/
def counterexSupport (μ_lo μ_hi : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc μ_lo μ_hi ∧ p.2 ∈ Set.Icc μ_lo μ_hi ∧ |p.1 - p.2| ≤ (μ_hi - μ_lo) / 2}

/-- Definitional unfolding of `counterexSupport`. -/
theorem counterexSupport_def (μ_lo μ_hi : ℝ) :
    counterexSupport μ_lo μ_hi =
      {p | p.1 ∈ Set.Icc μ_lo μ_hi ∧ p.2 ∈ Set.Icc μ_lo μ_hi ∧
        |p.1 - p.2| ≤ (μ_hi - μ_lo) / 2} := by rfl

/-- Membership characterization for `counterexSupport`. -/
theorem mem_counterexSupport_iff {μ_lo μ_hi : ℝ} {p : ℝ × ℝ} :
    p ∈ counterexSupport μ_lo μ_hi ↔
      p.1 ∈ Set.Icc μ_lo μ_hi ∧ p.2 ∈ Set.Icc μ_lo μ_hi ∧
        |p.1 - p.2| ≤ (μ_hi - μ_lo) / 2 := by rfl

/-- Weakly compact credal set of Dirac measures supported on `counterexSupport μ_lo μ_hi`. -/
noncomputable def counterexCredal (μ_lo μ_hi : ℝ) : Set (ProbabilityMeasure (ℝ × ℝ)) :=
  diracProbMeasure '' counterexSupport μ_lo μ_hi

/-- Definitional unfolding of `counterexCredal`. -/
theorem counterexCredal_def (μ_lo μ_hi : ℝ) :
    counterexCredal μ_lo μ_hi = diracProbMeasure '' counterexSupport μ_lo μ_hi := by rfl

/-- Sublinear expectation defined as the supremum over `counterexSupport μ_lo μ_hi`. -/
noncomputable def counterexExp (μ_lo μ_hi : ℝ) (f : (ℝ × ℝ) → ℝ) : ℝ :=
  sSup (f '' counterexSupport μ_lo μ_hi)

/-- Definitional unfolding of `counterexExp`. -/
theorem counterexExp_def (μ_lo μ_hi : ℝ) :
    counterexExp μ_lo μ_hi = fun f ↦ sSup (f '' counterexSupport μ_lo μ_hi) := by rfl

/-- Evaluation of `counterexExp`. -/
@[simp] theorem counterexExp_apply (μ_lo μ_hi : ℝ) (f : (ℝ × ℝ) → ℝ) :
    counterexExp μ_lo μ_hi f = sSup (f '' counterexSupport μ_lo μ_hi) := by rfl

/-- `counterexSupport μ_lo μ_hi` is nonempty whenever `μ_lo ≤ μ_hi`. -/
theorem counterexSupport_nonempty {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) :
    (counterexSupport μ_lo μ_hi).Nonempty :=
  ⟨(μ_lo, μ_lo), mem_counterexSupport_iff.mpr
    ⟨⟨le_rfl, hμ⟩, ⟨le_rfl, hμ⟩, by simp; linarith⟩⟩

/-- `counterexSupport μ_lo μ_hi` is compact in `ℝ × ℝ`. -/
theorem counterexSupport_isCompact (μ_lo μ_hi : ℝ) :
    IsCompact (counterexSupport μ_lo μ_hi) := by
  have hEq : counterexSupport μ_lo μ_hi =
      (Set.Icc μ_lo μ_hi ×ˢ Set.Icc μ_lo μ_hi) ∩
        {p : ℝ × ℝ | |p.1 - p.2| ≤ (μ_hi - μ_lo) / 2} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq,
      mem_counterexSupport_iff]
    tauto
  rw [hEq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_Iic.preimage (continuous_fst.sub continuous_snd).abs)

/-- Enlarging `[a₁, b₁]` to `[a₂, b₂]` enlarges `counterexSupport`. -/
theorem counterexSupport_mono {a₁ b₁ a₂ b₂ : ℝ} (hsub : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂) :
    counterexSupport a₁ b₁ ⊆ counterexSupport a₂ b₂ := by
  intro p hp
  rw [mem_counterexSupport_iff] at hp ⊢
  have hab : a₁ ≤ b₁ := hp.1.1.trans hp.1.2
  have ha : a₂ ≤ a₁ := (hsub ⟨le_rfl, hab⟩).1
  have hb : b₁ ≤ b₂ := (hsub ⟨hab, le_rfl⟩).2
  exact ⟨hsub hp.1, hsub hp.2.1, hp.2.2.trans (by linarith)⟩

/-- `counterexExp μ_lo μ_hi` forms a sublinear expectation space on `lipSubmodule (ℝ × ℝ)`. -/
theorem counterex_sublinearExpSpace {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) :
    SublinearExpSpace (lipSubmodule (ℝ × ℝ)) (counterexExp μ_lo μ_hi) := by
  rw [counterexExp_def]
  exact compactSup_sublinearExpSpace (counterexSupport_nonempty hμ)
    (counterexSupport_isCompact μ_lo μ_hi)

/-- `counterexExp μ_lo μ_hi` is credally represented by `counterexCredal μ_lo μ_hi`. -/
theorem counterex_credalRepresented {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) :
    CredalRepresented (lipSubmodule (ℝ × ℝ)) (counterexExp μ_lo μ_hi)
      (counterexCredal μ_lo μ_hi) := by
  rw [counterexExp_def, counterexCredal_def]
  exact compactSup_credalRepresented (counterexSupport_nonempty hμ)
    (counterexSupport_isCompact μ_lo μ_hi)

/-- Both coordinates `counterexX 0` and `counterexX 1` are 1D maximal on `[μ_lo, μ_hi]`. -/
theorem counterex_isMaximal1D {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) (i : Fin 2) :
    IsMaximal1D (counterexExp μ_lo μ_hi) μ_lo μ_hi (counterexX i) := by
  refine isMaximal1D_iff.mpr ⟨hμ, fun φ _ ↦ ?_⟩
  rw [counterexExp_apply]
  congr 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_counterexSupport_iff] at hp
    fin_cases i
    · exact ⟨p.1, hp.1, rfl⟩
    · exact ⟨p.2, hp.2.1, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t, t), mem_counterexSupport_iff.mpr ⟨ht, ht, by simp; linarith⟩, ?_⟩
    fin_cases i <;> rfl

/-- The two coordinate variables `counterexX 0` and `counterexX 1` are identically distributed. -/
theorem counterex_identicallyDistributed {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) (i j : Fin 2) :
    IdenticallyDistributed (counterexExp μ_lo μ_hi) (counterexX i)
      (counterexExp μ_lo μ_hi) (counterexX j) :=
  identicallyDistributed_iff.mpr fun φ hφ ↦ by
    rw [(isMaximal1D_iff.mp (counterex_isMaximal1D hμ i)).2 φ hφ,
      (isMaximal1D_iff.mp (counterex_isMaximal1D hμ j)).2 φ hφ]

/-- Helper rewriting `sampleCapacity (counterexCredal μ_lo μ_hi) counterexX x` as a supremum
of indicator values over `counterexSupport μ_lo μ_hi`. -/
private theorem counterex_sampleCapacity_eq_sSup (μ_lo μ_hi : ℝ) (x : Fin 2 → ℝ) :
    sampleCapacity (counterexCredal μ_lo μ_hi) counterexX x =
      sSup ((fun p : ℝ × ℝ ↦ if p = (x 0, x 1) then (1 : ℝ) else 0) ''
        counterexSupport μ_lo μ_hi) := by
  rw [sampleCapacity_apply, upperProb_apply, counterexCredal_def]
  have hset : ({ω : ℝ × ℝ | ∀ i : Fin 2, counterexX i ω = x i} : Set (ℝ × ℝ)) =
      {(x 0, x 1)} := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨rfl, rfl⟩ i; fin_cases i <;> rfl
  rw [hset]
  have hdirac : ∀ p : ℝ × ℝ,
      ((diracProbMeasure p : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)).real {(x 0, x 1)} =
        if p = (x 0, x 1) then 1 else 0 := fun p ↦ by
    rw [toMeasure_diracProbMeasure, Measure.real,
      Measure.dirac_apply' p (measurableSet_singleton _)]
    by_cases hp : p = (x 0, x 1)
    · subst hp; simp
    · simp [hp]
  have himg : (fun P : Measure (ℝ × ℝ) ↦ P.real {(x 0, x 1)}) ''
      (ProbabilityMeasure.toMeasure '' (diracProbMeasure '' counterexSupport μ_lo μ_hi)) =
      (fun p : ℝ × ℝ ↦ if p = (x 0, x 1) then (1 : ℝ) else 0) ''
        counterexSupport μ_lo μ_hi := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨p, hp, (hdirac p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨diracProbMeasure p, ⟨p, hp, rfl⟩, rfl⟩, hdirac p⟩
  rw [himg]

/-- When `(x 0, x 1) ∈ counterexSupport μ_lo μ_hi`, the joint sample capacity equals `1`. -/
theorem counterex_sampleCapacity_of_mem {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) {x : Fin 2 → ℝ}
    (hx : (x 0, x 1) ∈ counterexSupport μ_lo μ_hi) :
    sampleCapacity (counterexCredal μ_lo μ_hi) counterexX x = 1 := by
  rw [counterex_sampleCapacity_eq_sSup]
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ if p = (x 0, x 1) then (1 : ℝ) else 0) ''
      counterexSupport μ_lo μ_hi) :=
    ⟨1, by rintro _ ⟨p, _, rfl⟩; dsimp only; split_ifs <;> norm_num⟩
  refine le_antisymm ?_ (le_csSup hbdd ⟨(x 0, x 1), hx, by simp⟩)
  refine csSup_le ((counterexSupport_nonempty hμ).image _) ?_
  rintro _ ⟨p, _, rfl⟩; dsimp only; split_ifs <;> norm_num

/-- When `(x 0, x 1) ∉ counterexSupport μ_lo μ_hi`, the joint sample capacity equals `0`. -/
theorem counterex_sampleCapacity_of_not_mem {μ_lo μ_hi : ℝ} (hμ : μ_lo ≤ μ_hi) {x : Fin 2 → ℝ}
    (hx : (x 0, x 1) ∉ counterexSupport μ_lo μ_hi) :
    sampleCapacity (counterexCredal μ_lo μ_hi) counterexX x = 0 := by
  rw [counterex_sampleCapacity_eq_sSup]
  have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ if p = (x 0, x 1) then (1 : ℝ) else 0) ''
      counterexSupport μ_lo μ_hi) :=
    ⟨1, by rintro _ ⟨p, _, rfl⟩; dsimp only; split_ifs <;> norm_num⟩
  obtain ⟨p₀, hp₀⟩ := counterexSupport_nonempty hμ
  refine le_antisymm ?_ ?_
  · refine csSup_le ((counterexSupport_nonempty hμ).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hne_p : p ≠ (x 0, x 1) := fun heq ↦ hx (heq ▸ hp)
    simp [hne_p]
  · refine le_csSup hbdd ⟨p₀, hp₀, ?_⟩
    dsimp only
    exact ite_eq_right_iff.mpr fun heq ↦ (hx (heq ▸ hp₀)).elim

/-- Enlarging `[μ₁, ν₁]` to `[μ₂, ν₂]` increases the counterexample's joint sample capacity. -/
theorem counterex_sampleCapacity_mono {μ₁ ν₁ μ₂ ν₂ : ℝ} (h₁ : μ₁ ≤ ν₁) (h₂ : μ₂ ≤ ν₂)
    (hsub : Set.Icc μ₁ ν₁ ⊆ Set.Icc μ₂ ν₂) (x : Fin 2 → ℝ) :
    sampleCapacity (counterexCredal μ₁ ν₁) counterexX x ≤
      sampleCapacity (counterexCredal μ₂ ν₂) counterexX x := by
  by_cases hmem₁ : (x 0, x 1) ∈ counterexSupport μ₁ ν₁
  · rw [counterex_sampleCapacity_of_mem h₁ hmem₁,
      counterex_sampleCapacity_of_mem h₂ (counterexSupport_mono hsub hmem₁)]
  · rw [counterex_sampleCapacity_of_not_mem h₁ hmem₁]
    by_cases hmem₂ : (x 0, x 1) ∈ counterexSupport μ₂ ν₂
    · rw [counterex_sampleCapacity_of_mem h₂ hmem₂]; norm_num
    · rw [counterex_sampleCapacity_of_not_mem h₂ hmem₂]

/-- Coordinate projections `counterexX i` belong to `lipSubmodule (ℝ × ℝ)` and are continuous. -/
private theorem counterexX_mem_and_cont (i : Fin 2) :
    counterexX i ∈ lipSubmodule (ℝ × ℝ) ∧ Continuous (counterexX i) := by
  fin_cases i
  · have hlip : IsLipFun (Prod.fst : ℝ × ℝ → ℝ) :=
      isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
    exact ⟨mem_lipSubmodule_iff.mpr hlip, continuous_fst⟩
  · have hlip : IsLipFun (Prod.snd : ℝ × ℝ → ℝ) :=
      isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
    exact ⟨mem_lipSubmodule_iff.mpr hlip, continuous_snd⟩

/-- **Disproof of unrestricted dependent MLE optimality**: there exists a genuine parametric
family of credally represented sublinear expectation spaces on the Polish space `ℝ × ℝ` with
continuous, identically distributed 1D maximal random variables and monotone sample capacity for
which the sample `x = (0, 1)` is realized (with capacity `1` at `[0, 2]`), yet
`(sampleMin, sampleMax) = (0, 1)` fails to be a minimax MLE (having capacity `0`). -/
theorem theorem_4_1_disproof :
    ∃ (E : ℝ → ℝ → ((ℝ × ℝ) → ℝ) → ℝ)
      (ℳ : ℝ → ℝ → Set (ProbabilityMeasure (ℝ × ℝ)))
      (X : Fin 2 → (ℝ × ℝ) → ℝ) (x : Fin 2 → ℝ),
      (∀ i, X i ∈ lipSubmodule (ℝ × ℝ) ∧ Continuous (X i)) ∧
      (∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
        SublinearExpSpace (lipSubmodule (ℝ × ℝ)) (E μ_lo μ_hi) ∧
        CredalRepresented (lipSubmodule (ℝ × ℝ)) (E μ_lo μ_hi) (ℳ μ_lo μ_hi) ∧
        (∀ i, IsMaximal1D (E μ_lo μ_hi) μ_lo μ_hi (X i)) ∧
        (∀ i j, IdenticallyDistributed (E μ_lo μ_hi) (X i) (E μ_lo μ_hi) (X j))) ∧
      (∀ μ₁ ν₁ μ₂ ν₂, μ₁ ≤ ν₁ → μ₂ ≤ ν₂ → Set.Icc μ₁ ν₁ ⊆ Set.Icc μ₂ ν₂ →
        sampleCapacity (ℳ μ₁ ν₁) X x ≤ sampleCapacity (ℳ μ₂ ν₂) X x) ∧
      (∃ μ_lo μ_hi, μ_lo ≤ μ_hi ∧ 0 < sampleCapacity (ℳ μ_lo μ_hi) X x) ∧
      ¬ IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x)
          (sampleMin (by omega : 0 < 2) x) (sampleMax (by omega : 0 < 2) x) := by
  let x : Fin 2 → ℝ := ![0, 1]
  have hmem₂ : (x 0, x 1) ∈ counterexSupport 0 2 := by
    rw [mem_counterexSupport_iff]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    norm_num
  have hnot₁ : (x 0, x 1) ∉ counterexSupport 0 1 := by
    rw [mem_counterexSupport_iff]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    norm_num
  refine ⟨counterexExp, counterexCredal, counterexX, x, counterexX_mem_and_cont,
    fun μ_lo μ_hi hμ ↦ ⟨counterex_sublinearExpSpace hμ, counterex_credalRepresented hμ,
      counterex_isMaximal1D hμ, counterex_identicallyDistributed hμ⟩,
    fun μ₁ ν₁ μ₂ ν₂ h₁ h₂ hsub ↦ counterex_sampleCapacity_mono h₁ h₂ hsub x, ?_, ?_⟩
  · refine ⟨0, 2, by norm_num, ?_⟩
    rw [counterex_sampleCapacity_of_mem (by norm_num : (0 : ℝ) ≤ 2) hmem₂]
    norm_num
  · intro hmle
    have hmin_eq : sampleMin (by omega : 0 < 2) x = 0 := by
      refine le_antisymm (sampleMin_le (by omega) x 0) ?_
      obtain ⟨i, hi⟩ := exists_eq_sampleMin (by omega : 0 < 2) x
      rw [← hi]
      fin_cases i <;> simp [x]
    have hmax_eq : sampleMax (by omega : 0 < 2) x = 1 := by
      refine le_antisymm ?_ (le_sampleMax (by omega) x 1)
      obtain ⟨i, hi⟩ := exists_eq_sampleMax (by omega : 0 < 2) x
      rw [← hi]
      fin_cases i <;> simp [x]
    have hle := (isMinimaxMLE_iff.mp hmle).2.1 0 2 (by norm_num)
    rw [hmin_eq, hmax_eq,
      counterex_sampleCapacity_of_mem (by norm_num : (0 : ℝ) ≤ 2) hmem₂,
      counterex_sampleCapacity_of_not_mem (by norm_num : (0 : ℝ) ≤ 1) hnot₁] at hle
    norm_num at hle

/-- **Non-vacuity of the standing hypotheses**: both a strictly dependent maximal model on
`ℝ × ℝ` (with strict uncertainty `μ_lo < μ_hi` and failing independence) and an i.i.d. maximal
product model on `Fin 2 → ℝ` inhabit all standing hypotheses of the dependent MLE framework. -/
theorem theorem_4_1_standing_hypotheses_nonvacuous :
    (∃ (E : ((ℝ × ℝ) → ℝ) → ℝ) (ℳ : Set (ProbabilityMeasure (ℝ × ℝ)))
      (X : Fin 2 → (ℝ × ℝ) → ℝ) (μ_lo μ_hi : ℝ),
      μ_lo < μ_hi ∧
      SublinearExpSpace (lipSubmodule (ℝ × ℝ)) E ∧
      CredalRepresented (lipSubmodule (ℝ × ℝ)) E ℳ ∧
      (∀ i, X i ∈ lipSubmodule (ℝ × ℝ) ∧ Continuous (X i)) ∧
      (∀ i, IsMaximal1D E μ_lo μ_hi (X i)) ∧
      (∀ i j, IdenticallyDistributed E (X i) E (X j)) ∧
      ¬ IsIndependent1D E (X 0) (X 1)) ∧
    (∃ (E : ((Fin 2 → ℝ) → ℝ) → ℝ) (ℳ : Set (ProbabilityMeasure (Fin 2 → ℝ)))
      (X : Fin 2 → (Fin 2 → ℝ) → ℝ) (μ_lo μ_hi : ℝ),
      μ_lo < μ_hi ∧
      SublinearExpSpace (lipSubmodule (Fin 2 → ℝ)) E ∧
      CredalRepresented (lipSubmodule (Fin 2 → ℝ)) E ℳ ∧
      (∀ i, X i ∈ lipSubmodule (Fin 2 → ℝ) ∧ Continuous (X i)) ∧
      (∀ i, IsMaximal1D E μ_lo μ_hi (X i)) ∧
      IsIIDFinSeq E X) := by
  constructor
  · refine ⟨counterexExp 0 1, counterexCredal 0 1, counterexX, 0, 1, by norm_num,
      counterex_sublinearExpSpace (by norm_num),
      counterex_credalRepresented (by norm_num),
      counterexX_mem_and_cont,
      counterex_isMaximal1D (by norm_num),
      counterex_identicallyDistributed (by norm_num), ?_⟩
    intro hind
    let φ : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2|
    have hφ : IsLipFun φ := by
      have hfst : IsLipFun (Prod.fst : ℝ × ℝ → ℝ) :=
        isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
      have hsnd : IsLipFun (Prod.snd : ℝ × ℝ → ℝ) :=
        isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
      exact (hfst.sub hsnd).abs
    have heq := isIndependent1D_iff.mp hind φ hφ
    have hlhs : counterexExp 0 1 (fun ω ↦ φ (counterexX 0 ω, counterexX 1 ω)) ≤ 1 / 2 := by
      rw [counterexExp_apply]
      refine csSup_le ((counterexSupport_nonempty (by norm_num)).image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hle := (mem_counterexSupport_iff.mp hp).2.2
      dsimp only [φ]
      rw [counterexX_zero, counterexX_one]
      linarith
    have hslice_lip : IsLipFun (fun u : ℝ ↦ counterexExp 0 1 (fun ω' ↦ |u - counterexX 1 ω'|)) := by
      refine isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      have hE := counterex_sublinearExpSpace (by norm_num : (0 : ℝ) ≤ 1)
      have hmem : ∀ u : ℝ, (fun ω' ↦ |u - counterexX 1 ω'|) ∈ lipSubmodule (ℝ × ℝ) := fun u ↦
        hE.isLipClosed.comp_one (counterexX_mem_and_cont 1).1
          ((isLipFun_const u).sub isLipFun_id).abs
      have habs := hE.abs_sub_le (hmem u₁) (hmem u₂)
      refine habs.trans (hE.le_const (hE.isLipClosed.abs_mem (Submodule.sub_mem _ (hmem u₁)
        (hmem u₂))) fun ω' ↦ ?_)
      calc |(|u₁ - counterexX 1 ω'| - |u₂ - counterexX 1 ω'|)|
          ≤ |(u₁ - counterexX 1 ω') - (u₂ - counterexX 1 ω')| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |u₁ - u₂| := by ring_nf
    have hinner_zero : counterexExp 0 1 (fun ω' ↦ |0 - counterexX 1 ω'|) ≥ 1 := by
      have hmax₁ := (isMaximal1D_iff.mp (counterex_isMaximal1D (by norm_num : (0 : ℝ) ≤ 1) 1)).2
        (fun t ↦ |0 - t|) (((isLipFun_const 0).sub isLipFun_id).abs)
      rw [hmax₁]
      have hbdd : BddAbove ((fun t : ℝ ↦ |0 - t|) '' Set.Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image (continuous_const.sub continuous_id).abs).bddAbove
      exact le_trans (by norm_num) (le_csSup hbdd ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩)
    have hrhs : 1 ≤ counterexExp 0 1
        (fun ω ↦ counterexExp 0 1 (fun ω' ↦ φ (counterexX 0 ω, counterexX 1 ω'))) := by
      have hmax₀ := (isMaximal1D_iff.mp (counterex_isMaximal1D (by norm_num : (0 : ℝ) ≤ 1) 0)).2
        (fun u ↦ counterexExp 0 1 (fun ω' ↦ |u - counterexX 1 ω'|)) hslice_lip
      change 1 ≤ counterexExp 0 1 (fun ω ↦ counterexExp 0 1 (fun ω' ↦ |counterexX 0 ω -
        counterexX 1 ω'|))
      rw [hmax₀]
      have hbdd : BddAbove ((fun u : ℝ ↦ counterexExp 0 1 (fun ω' ↦ |u - counterexX 1 ω'|)) ''
          Set.Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image hslice_lip.continuous).bddAbove
      exact hinner_zero.trans (le_csSup hbdd ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
    linarith
  · let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    let E : ((Fin 2 → ℝ) → ℝ) → ℝ := fun f ↦ sSup (f '' box)
    let ℳ : Set (ProbabilityMeasure (Fin 2 → ℝ)) := diracProbMeasure '' box
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    have hbox_ne : box.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
    have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hmax : ∀ i : Fin 2, IsMaximal1D E 0 1 (X i) := fun i ↦ by
      refine isMaximal1D_iff.mpr ⟨by norm_num, fun φ _ ↦ ?_⟩
      change sSup ((fun ω : Fin 2 → ℝ ↦ φ (ω i)) '' box) = sSup (φ '' Set.Icc 0 1)
      congr 1
      ext y
      constructor
      · rintro ⟨ω, hω, rfl⟩
        exact ⟨ω i, hω i (Set.mem_univ i), rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨fun _ ↦ t, fun _ _ ↦ ht, rfl⟩
    refine ⟨E, ℳ, X, 0, 1, by norm_num,
      compactSup_sublinearExpSpace hbox_ne hbox_comp,
      compactSup_credalRepresented hbox_ne hbox_comp,
      fun i ↦ ⟨mem_lipSubmodule_iff.mpr (isLipFun_coord i), continuous_apply i⟩, hmax, ?_⟩
    refine isIIDFinSeq_iff.mpr ⟨isIndependentFinSeq_iff.mpr fun k hk hk1 ↦ ?_,
      fun i j ↦ identicallyDistributed_iff.mpr fun φ hφ ↦ by
        rw [(isMaximal1D_iff.mp (hmax i)).2 φ hφ, (isMaximal1D_iff.mp (hmax j)).2 φ hφ]⟩
    have hk_eq : k = 1 := by omega
    subst hk_eq
    rw [isIndependentVec_iff]
    intro φ hφ
    have hbdd_lhs : BddAbove ((fun ω : Fin 2 → ℝ ↦ φ (fun _ ↦ ω 0, fun _ ↦ ω 1)) '' box) := by
      have hcont : Continuous (fun ω : Fin 2 → ℝ ↦ φ (fun _ ↦ ω 0, fun _ ↦ ω 1)) :=
        hφ.continuous.comp ((continuous_pi fun _ ↦ continuous_apply 0).prodMk
          (continuous_pi fun _ ↦ continuous_apply 1))
      exact (hbox_comp.image hcont).bddAbove
    have hbdd_inner : ∀ ω : Fin 2 → ℝ,
        BddAbove ((fun ω' : Fin 2 → ℝ ↦ φ (fun _ ↦ ω 0, fun _ ↦ ω' 1)) '' box) := fun ω ↦ by
      have hcont : Continuous (fun ω' : Fin 2 → ℝ ↦ φ (fun _ ↦ ω 0, fun _ ↦ ω' 1)) :=
        hφ.continuous.comp (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_apply 1))
      exact (hbox_comp.image hcont).bddAbove
    have hE_sp := compactSup_sublinearExpSpace hbox_ne hbox_comp
    have hslice_cont : Continuous (fun ω : Fin 2 → ℝ ↦
        E (fun ω' ↦ φ (fun _ ↦ ω 0, fun _ ↦ ω' 1))) := by
      have hlip := isLipFun_inner_slice hE_sp (Y := fun _ : Fin 1 ↦ X 1)
        (fun _ ↦ mem_lipSubmodule_iff.mpr (isLipFun_coord 1)) hφ
      exact hlip.continuous.comp (continuous_pi fun _ ↦ continuous_apply 0)
    have hbdd_rhs : BddAbove ((fun ω : Fin 2 → ℝ ↦
        E (fun ω' ↦ φ (fun _ ↦ ω 0, fun _ ↦ ω' 1))) '' box) :=
      (hbox_comp.image hslice_cont).bddAbove
    have hfun_eq : ∀ ω : Fin 2 → ℝ,
        (fun i : Fin 1 ↦ X ⟨i.1, i.2.trans hk⟩ ω) = fun _ ↦ X 0 ω := fun ω ↦ by
      ext i; fin_cases i; rfl
    have hfun_eq1 : ∀ ω : Fin 2 → ℝ,
        (fun _ : Fin 1 ↦ X ⟨1, hk⟩ ω) = fun _ ↦ X 1 ω := fun _ ↦ rfl
    simp_rw [hfun_eq, hfun_eq1]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hbox_ne.image _) ?_
      rintro _ ⟨ω, hω, rfl⟩
      have h1 : φ (fun _ ↦ ω 0, fun _ ↦ ω 1) ≤ E (fun ω' ↦ φ (fun _ ↦ ω 0, fun _ ↦ ω' 1)) :=
        le_csSup (hbdd_inner ω) ⟨ω, hω, rfl⟩
      exact h1.trans (le_csSup hbdd_rhs ⟨ω, hω, rfl⟩)
    · refine csSup_le (hbox_ne.image _) ?_
      rintro _ ⟨ω, hω, rfl⟩
      refine csSup_le (hbox_ne.image _) ?_
      rintro _ ⟨ω', hω', rfl⟩
      let p : Fin 2 → ℝ := ![ω 0, ω' 1]
      have hp : p ∈ box := fun i _ ↦ by
        fin_cases i
        · exact hω 0 (Set.mem_univ 0)
        · exact hω' 1 (Set.mem_univ 1)
      have hpeq : φ (fun _ ↦ p 0, fun _ ↦ p 1) = φ (fun _ ↦ ω 0, fun _ ↦ ω' 1) := by
        simp [p]
      dsimp only [X]
      rw [← hpeq]
      exact le_csSup hbdd_lhs ⟨p, hp, rfl⟩

end CounterexampleAndNonVacuity

/-! ### 3. Sharp repair of Theorem 4.1 without independence -/

section SharpRepair

/-- **Sharp repair (sufficiency and uniqueness)**: under the dependent maximal marginal model,
if `(sampleMin hn x, sampleMax hn x)` has strictly positive joint sample capacity and attains
the supremum of the joint sample capacity over all `μ_lo ≤ μ_hi`, then
`(sampleMin hn x, sampleMax hn x)` is the unique minimax MLE. -/
theorem theorem_4_1_repair_of_pos {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : ℝ → ℝ → (Ω → ℝ) → ℝ}
    {ℳ : ℝ → ℝ → Set (ProbabilityMeasure Ω)}
    {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗)
    (hfam : ∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
      SublinearExpSpace 𝓗 (E μ_lo μ_hi) ∧
      CredalRepresented 𝓗 (E μ_lo μ_hi) (ℳ μ_lo μ_hi) ∧
      (∀ i, IsMaximal1D (E μ_lo μ_hi) μ_lo μ_hi (X i)))
    {x : Fin n → ℝ}
    (hpos : 0 < sampleCapacity (ℳ (sampleMin hn x) (sampleMax hn x)) X x)
    (hmax_att : ∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
      sampleCapacity (ℳ μ_lo μ_hi) X x ≤
        sampleCapacity (ℳ (sampleMin hn x) (sampleMax hn x)) X x) :
    IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x)
      (sampleMin hn x) (sampleMax hn x) ∧
    ∀ μ_lo μ_hi,
      IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x) μ_lo μ_hi →
      μ_lo = sampleMin hn x ∧ μ_hi = sampleMax hn x := by
  have hmle : IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x)
      (sampleMin hn x) (sampleMax hn x) := by
    refine isMinimaxMLE_iff.mpr ⟨sampleMin_le_sampleMax hn x, hmax_att, fun μ_lo μ_hi hle heq ↦ ?_⟩
    obtain ⟨hE, hrep, hmax⟩ := hfam μ_lo μ_hi hle
    have hpos' : 0 < sampleCapacity (ℳ μ_lo μ_hi) X x := heq ▸ hpos
    have hsub := sampleMin_sampleMax_subset_of_sampleCapacity_pos hn hE hrep hX hmax hpos'
    linarith [hsub.1, hsub.2]
  refine ⟨hmle, fun μ_lo μ_hi h ↦ ?_⟩
  obtain ⟨hle, hmax_other, hmin_width⟩ := isMinimaxMLE_iff.mp h
  have heq : sampleCapacity (ℳ μ_lo μ_hi) X x =
      sampleCapacity (ℳ (sampleMin hn x) (sampleMax hn x)) X x :=
    le_antisymm (hmax_att μ_lo μ_hi hle)
      (hmax_other (sampleMin hn x) (sampleMax hn x) (sampleMin_le_sampleMax hn x))
  obtain ⟨hE, hrep, hmax⟩ := hfam μ_lo μ_hi hle
  have hsub := sampleMin_sampleMax_subset_of_sampleCapacity_pos hn hE hrep hX hmax
    (heq ▸ hpos)
  have hwidth : μ_hi - μ_lo ≤ sampleMax hn x - sampleMin hn x :=
    hmin_width (sampleMin hn x) (sampleMax hn x) (sampleMin_le_sampleMax hn x) heq.symm
  exact ⟨by linarith [hsub.1, hsub.2], by linarith [hsub.1, hsub.2]⟩

/-- **Sharp characterization under sample realizability**: assuming the sample `x` is realized
for at least one parameter pair `μ_lo ≤ μ_hi`, `(sampleMin hn x, sampleMax hn x)` is a minimax
MLE if and only if it maximizes the joint sample capacity over all `μ_lo ≤ μ_hi`. -/
theorem theorem_4_1_iff_of_realizable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : ℝ → ℝ → (Ω → ℝ) → ℝ}
    {ℳ : ℝ → ℝ → Set (ProbabilityMeasure Ω)}
    {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗)
    (hfam : ∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
      SublinearExpSpace 𝓗 (E μ_lo μ_hi) ∧
      CredalRepresented 𝓗 (E μ_lo μ_hi) (ℳ μ_lo μ_hi) ∧
      (∀ i, IsMaximal1D (E μ_lo μ_hi) μ_lo μ_hi (X i)))
    {x : Fin n → ℝ}
    (hreal : ∃ μ_lo μ_hi, μ_lo ≤ μ_hi ∧ 0 < sampleCapacity (ℳ μ_lo μ_hi) X x) :
    IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x)
      (sampleMin hn x) (sampleMax hn x) ↔
    ∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
      sampleCapacity (ℳ μ_lo μ_hi) X x ≤
        sampleCapacity (ℳ (sampleMin hn x) (sampleMax hn x)) X x := by
  constructor
  · intro hmle
    exact (isMinimaxMLE_iff.mp hmle).2.1
  · intro hmax_att
    obtain ⟨a, b, hab, hpos_ab⟩ := hreal
    have hpos : 0 < sampleCapacity (ℳ (sampleMin hn x) (sampleMax hn x)) X x :=
      lt_of_lt_of_le hpos_ab (hmax_att a b hab)
    exact (theorem_4_1_repair_of_pos hn hX hfam hpos hmax_att).1

/-- **Corollary (unit capacity at the sample range)**: if the joint sample capacity equals `1` at
`(sampleMin hn x, sampleMax hn x)`, then `(sampleMin hn x, sampleMax hn x)` is the unique
minimax MLE. -/
theorem theorem_4_1_of_eq_one {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : ℝ → ℝ → (Ω → ℝ) → ℝ}
    {ℳ : ℝ → ℝ → Set (ProbabilityMeasure Ω)}
    {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗)
    (hfam : ∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
      SublinearExpSpace 𝓗 (E μ_lo μ_hi) ∧
      CredalRepresented 𝓗 (E μ_lo μ_hi) (ℳ μ_lo μ_hi) ∧
      (∀ i, IsMaximal1D (E μ_lo μ_hi) μ_lo μ_hi (X i)))
    {x : Fin n → ℝ}
    (heq1 : sampleCapacity (ℳ (sampleMin hn x) (sampleMax hn x)) X x = 1) :
    IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x)
      (sampleMin hn x) (sampleMax hn x) ∧
    ∀ μ_lo μ_hi,
      IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x) μ_lo μ_hi →
      μ_lo = sampleMin hn x ∧ μ_hi = sampleMax hn x := by
  refine theorem_4_1_repair_of_pos hn hX hfam (by linarith) fun μ_lo μ_hi hle ↦ ?_
  obtain ⟨hE, hrep, hmax⟩ := hfam μ_lo μ_hi hle
  have hle_ml := sampleCapacity_le_maximalLikelihood hn hE hrep hX hmax x
  have hml_le_one : maximalLikelihood x μ_lo μ_hi ≤ 1 := by
    rw [maximalLikelihood_apply]
    split_ifs <;> norm_num
  linarith

end SharpRepair

/-! ### 4. Rolling-window variance estimator and non-independence (Remark 4.2) -/

section RollingWindowVariance

/-- Local sample mean over a rolling window of length `L` lagged by `j` at time `t`. -/
noncomputable def windowMean (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range L, Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ))) / (L : ℝ)

/-- Definitional unfolding of `windowMean`. -/
theorem windowMean_def (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) :
    windowMean Z t L = fun j : ℕ ↦
      (∑ i ∈ Finset.range L, Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ))) / (L : ℝ) := by rfl

/-- Evaluation of `windowMean`. -/
@[simp] theorem windowMean_apply (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) (j : ℕ) :
    windowMean Z t L j =
      (∑ i ∈ Finset.range L, Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ))) / (L : ℝ) := by rfl

/-- Local sample variance over a rolling window of length `L` lagged by `j` at time `t`. -/
noncomputable def windowSampleVar (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range L,
      (Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) - windowMean Z t L j) ^ 2) /
    ((L : ℝ) - 1)

/-- Definitional unfolding of `windowSampleVar`. -/
theorem windowSampleVar_def (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) :
    windowSampleVar Z t L = fun j : ℕ ↦
      (∑ i ∈ Finset.range L,
          (Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) - windowMean Z t L j) ^ 2) /
        ((L : ℝ) - 1) := by rfl

/-- Evaluation of `windowSampleVar`. -/
@[simp] theorem windowSampleVar_apply (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) (j : ℕ) :
    windowSampleVar Z t L j =
      (∑ i ∈ Finset.range L,
          (Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) - windowMean Z t L j) ^ 2) /
        ((L : ℝ) - 1) := by rfl

/-- Nonnegativity of `windowSampleVar` for window length `L ≥ 2`. -/
theorem windowSampleVar_nonneg (Z : ℤ → ℝ) (t : ℤ) {L : ℕ} (hL : 2 ≤ L) (j : ℕ) :
    0 ≤ windowSampleVar Z t L j := by
  rw [windowSampleVar_apply]
  have hden : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
    linarith
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hden.le

/-- Algebraic decomposition of the rolling-window sample variance into the sum of squares minus
`L` times the squared window mean. -/
theorem windowSampleVar_eq_sum_sq_sub (Z : ℤ → ℝ) (t : ℤ) {L : ℕ} (hL : 2 ≤ L) (j : ℕ) :
    windowSampleVar Z t L j =
      ((∑ i ∈ Finset.range L, Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) ^ 2) -
        (L : ℝ) * (windowMean Z t L j) ^ 2) / ((L : ℝ) - 1) := by
  rw [windowSampleVar_apply]
  congr 1
  set m : ℝ := windowMean Z t L j
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ i ∈ Finset.range L, Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) =
      (L : ℝ) * m := by
    dsimp only [m]
    rw [windowMean_apply]
    field_simp [hL_ne]
  have hexpand : ∑ i ∈ Finset.range L,
      (Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) - m) ^ 2 =
      (∑ i ∈ Finset.range L, Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) ^ 2) -
        2 * m * (∑ i ∈ Finset.range L, Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ))) +
        (L : ℝ) * m ^ 2 := by
    have hterm : ∀ i : ℕ, (Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) - m) ^ 2 =
        Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) ^ 2 -
          2 * m * Z (t - (L : ℤ) + ((i + 1 : ℕ) : ℤ) - (j : ℤ)) + m ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hexpand, hsum]
  ring

/-- Rolling-window lower variance estimator `min_{1 ≤ j ≤ K} σ_j²`. -/
noncomputable def windowVarEstMin (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) {K : ℕ} (hK : 0 < K) : ℝ :=
  sampleMin hK (fun j : Fin K ↦ windowSampleVar Z t L (j.1 + 1))

/-- Definitional unfolding of `windowVarEstMin`. -/
theorem windowVarEstMin_def (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) {K : ℕ} (hK : 0 < K) :
    windowVarEstMin Z t L hK =
      sampleMin hK (fun j : Fin K ↦ windowSampleVar Z t L (j.1 + 1)) := by rfl

/-- Rolling-window upper variance estimator `max_{1 ≤ j ≤ K} σ_j²`. -/
noncomputable def windowVarEstMax (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) {K : ℕ} (hK : 0 < K) : ℝ :=
  sampleMax hK (fun j : Fin K ↦ windowSampleVar Z t L (j.1 + 1))

/-- Definitional unfolding of `windowVarEstMax`. -/
theorem windowVarEstMax_def (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) {K : ℕ} (hK : 0 < K) :
    windowVarEstMax Z t L hK =
      sampleMax hK (fun j : Fin K ↦ windowSampleVar Z t L (j.1 + 1)) := by rfl

/-- The rolling-window variance estimators `(windowVarEstMin, windowVarEstMax)` are nonnegative
and form the unique minimax MLE of the composite upper-bound maximal likelihood for `L ≥ 2` and
`K ≥ 1`. -/
theorem windowVarEst_isUnique_minimaxMLE (Z : ℤ → ℝ) (t : ℤ) (L : ℕ) (hL : 2 ≤ L)
    {K : ℕ} (hK : 0 < K) :
    0 ≤ windowVarEstMin Z t L hK ∧
    IsMinimaxMLE (maximalLikelihood (fun j : Fin K ↦ windowSampleVar Z t L (j.1 + 1)))
      (windowVarEstMin Z t L hK) (windowVarEstMax Z t L hK) ∧
    ∀ s_lo s_hi,
      IsMinimaxMLE (maximalLikelihood (fun j : Fin K ↦ windowSampleVar Z t L (j.1 + 1)))
        s_lo s_hi →
      s_lo = windowVarEstMin Z t L hK ∧ s_hi = windowVarEstMax Z t L hK := by
  rw [windowVarEstMin_def, windowVarEstMax_def]
  have hnonneg : 0 ≤ sampleMin hK (fun j : Fin K ↦ windowSampleVar Z t L (j.1 + 1)) := by
    obtain ⟨j₀, hj₀⟩ := exists_eq_sampleMin hK (fun j : Fin K ↦ windowSampleVar Z t L (j.1 + 1))
    rw [← hj₀]
    exact windowSampleVar_nonneg Z t hL (j₀.1 + 1)
  exact ⟨hnonneg, isMinimaxMLE_maximalLikelihood hK _,
    fun _ _ h ↦ eq_sampleMin_sampleMax_of_isMinimaxMLE hK _ h⟩

/-- Weight of a single centered Bernoulli(2/3) outcome. -/
private noncomputable def bernProb (b : Bool) : ℝ := if b then 2 / 3 else 1 / 3

/-- Centered Bernoulli(2/3) value: `+1/3` with probability `2/3`, `-2/3` with probability `1/3`. -/
private noncomputable def bernVal (b : Bool) : ℝ := if b then 1 / 3 else -(2 / 3)

/-- Product weight on `Fin 3 → Bool`. -/
private noncomputable def bernWeight (c : Fin 3 → Bool) : ℝ :=
  bernProb (c 0) * bernProb (c 1) * bernProb (c 2)

/-- Support point in `Fin 3 → ℝ` corresponding to `c : Fin 3 → Bool`. -/
private noncomputable def bernPt (c : Fin 3 → Bool) : Fin 3 → ℝ := fun i ↦ bernVal (c i)

/-- Linear expectation of three i.i.d. centered Bernoulli(2/3) variables on `Fin 3 → ℝ`. -/
private noncomputable def bernExp (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ c : Fin 3 → Bool, bernWeight c * f (bernPt c)

private theorem bernWeight_nonneg (c : Fin 3 → Bool) : 0 ≤ bernWeight c := by
  have h1 : ∀ b : Bool, 0 ≤ bernProb b := fun b ↦ by cases b <;> norm_num [bernProb]
  exact mul_nonneg (mul_nonneg (h1 _) (h1 _)) (h1 _)

private theorem sum_bernWeight_eq_one : (∑ c : Fin 3 → Bool, bernWeight c) = 1 := by
  have hsum : ∀ f : (Fin 3 → Bool) → ℝ,
      ∑ c : Fin 3 → Bool, f c =
        ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, f ![b₀, b₁, b₂] := fun f ↦ by
    let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        invFun := fun c ↦ (c 0, c 1, c 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun c ↦ by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e f]
    simp [Fintype.sum_prod_type, e]
  rw [hsum]
  simp [bernWeight, bernProb]
  norm_num

private theorem bernExp_eq_triple_sum (f : (Fin 3 → ℝ) → ℝ) :
    bernExp f = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      bernProb b₀ * bernProb b₁ * bernProb b₂ * f ![bernVal b₀, bernVal b₁, bernVal b₂] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun c ↦ (c 0, c 1, c 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun c ↦ by ext i; fin_cases i <;> rfl }
  unfold bernExp
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
    Finset.sum_congr rfl fun b₂ _ ↦ ?_
  have he : e (b₀, b₁, b₂) = ![b₀, b₁, b₂] := rfl
  have hpt : bernPt ![b₀, b₁, b₂] = ![bernVal b₀, bernVal b₁, bernVal b₂] := by
    ext i; fin_cases i <;> rfl
  rw [he, hpt]
  simp only [bernWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- `bernExp` forms a `SublinearExpSpace` on `⊤` (all functions on `Fin 3 → ℝ`). -/
private theorem bernExp_sublinearExpSpace :
    SublinearExpSpace (⊤ : Submodule ℝ ((Fin 3 → ℝ) → ℝ)) bernExp := by
  refine SublinearExpSpace.mk (isLipClosed_iff.mpr fun _ _ _ _ _ ↦ trivial) ?_ ?_ ?_ ?_
  · intro f g _ _ hle
    exact Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_left (hle (bernPt c)) (bernWeight_nonneg c)
  · intro c
    simp only [bernExp, ← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]
  · intro f g _ _
    simp only [bernExp, Pi.add_apply, mul_add, Finset.sum_add_distrib, le_rfl]
  · intro c f _ _
    simp only [bernExp, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Non-independence of overlapping rolling-window sample variances**: there exists a sublinear
expectation space with three centered i.i.d. random variables `Z₀, Z₁, Z₂` (`E[Z_i] = E[-Z_i] = 0`)
such that the overlapping length-2 rolling-window sample variances `σ₁²` and `σ₂²` (which share
`Z₁`) fail Peng's independence condition in both directions. -/
theorem rollingWindow_not_independent :
    ∃ (𝓗 : Submodule ℝ ((Fin 3 → ℝ) → ℝ)) (E : ((Fin 3 → ℝ) → ℝ) → ℝ)
      (Z : ℤ → (Fin 3 → ℝ) → ℝ),
      SublinearExpSpace 𝓗 E ∧
      (∀ i : Fin 3, Z i ∈ 𝓗 ∧ E (Z i) = 0 ∧ E (fun ω ↦ -Z i ω) = 0) ∧
      IsIIDFinSeq E (fun i : Fin 3 ↦ Z i) ∧
      (fun ω ↦ windowSampleVar (fun k ↦ Z k ω) 3 2 1) ∈ 𝓗 ∧
      (fun ω ↦ windowSampleVar (fun k ↦ Z k ω) 3 2 2) ∈ 𝓗 ∧
      ¬ IsIndependent1D E
          (fun ω ↦ windowSampleVar (fun k ↦ Z k ω) 3 2 1)
          (fun ω ↦ windowSampleVar (fun k ↦ Z k ω) 3 2 2) ∧
      ¬ IsIndependent1D E
          (fun ω ↦ windowSampleVar (fun k ↦ Z k ω) 3 2 2)
          (fun ω ↦ windowSampleVar (fun k ↦ Z k ω) 3 2 1) := by
  let Z : ℤ → (Fin 3 → ℝ) → ℝ := fun k ω ↦
    if k = 0 then ω 0 else if k = 1 then ω 1 else if k = 2 then ω 2 else 0
  have hZ_fin : ∀ i : Fin 3, Z i = fun ω ↦ ω i := fun i ↦ by
    ext ω; fin_cases i <;> simp [Z]
  have hmean : ∀ i : Fin 3, bernExp (Z i) = 0 ∧ bernExp (fun ω ↦ -Z i ω) = 0 := fun i ↦ by
    rw [hZ_fin i]
    constructor <;> (rw [bernExp_eq_triple_sum]; fin_cases i <;> simp [bernProb, bernVal] <;>
      norm_num)
  have hiid : IsIIDFinSeq bernExp (fun i : Fin 3 ↦ Z i) := by
    refine isIIDFinSeq_iff.mpr
      ⟨isIndependentFinSeq_iff.mpr fun k hk hk1 ↦ isIndependentVec_iff.mpr fun φ _ ↦ ?_,
       fun i j ↦ identicallyDistributed_iff.mpr fun φ _ ↦ ?_⟩
    · have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · have h0 : ∀ ω, (fun i : Fin 1 ↦ Z ((⟨i.1, i.2.trans hk⟩ : Fin 3) : ℤ) ω) =
            fun _ ↦ ω 0 := fun ω ↦ by ext i; fin_cases i; simp [Z]
        have h1 : ∀ ω, Z ((⟨1, hk⟩ : Fin 3) : ℤ) ω = ω 1 := fun ω ↦ by simp [Z]
        simp_rw [h0, h1]
        rw [bernExp_eq_triple_sum]
        conv_rhs => rw [bernExp_eq_triple_sum]
        simp only [bernExp_eq_triple_sum, Fintype.sum_bool, bernProb, bernVal,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true]
        ring
      · have h01 : ∀ ω, (fun i : Fin 2 ↦ Z ((⟨i.1, i.2.trans hk⟩ : Fin 3) : ℤ) ω) =
            fun i ↦ ω i.castSucc := fun ω ↦ by ext i; fin_cases i <;> simp [Z]
        have h2 : ∀ ω, Z ((⟨2, hk⟩ : Fin 3) : ℤ) ω = ω 2 := fun ω ↦ by simp [Z]
        simp_rw [h01, h2]
        rw [bernExp_eq_triple_sum]
        conv_rhs => rw [bernExp_eq_triple_sum]
        simp only [bernExp_eq_triple_sum, Fintype.sum_bool, bernProb, bernVal,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Bool.false_eq_true]
        have hcast : ∀ a b c : ℝ, (fun i : Fin 2 ↦ (![a, b, c] : Fin 3 → ℝ) i.castSucc) =
            ![a, b] := fun a b c ↦ by ext i; fin_cases i <;> rfl
        simp only [hcast]
        ring
    · rw [hZ_fin i, hZ_fin j, bernExp_eq_triple_sum, bernExp_eq_triple_sum]
      by_cases hij : i = j
      · subst hij; rfl
      · fin_cases i <;> fin_cases j <;>
          first | exact (hij rfl).elim | (simp [bernProb, bernVal]; ring)
  have hσ₁ : ∀ ω : Fin 3 → ℝ,
      windowSampleVar (fun k ↦ Z k ω) 3 2 1 = (ω 1 - ω 2) ^ 2 / 2 := fun ω ↦ by
    simp only [windowSampleVar_apply, windowMean_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_ofNat, zero_add]
    norm_num [Z]
    ring
  have hσ₂ : ∀ ω : Fin 3 → ℝ,
      windowSampleVar (fun k ↦ Z k ω) 3 2 2 = (ω 0 - ω 1) ^ 2 / 2 := fun ω ↦ by
    simp only [windowSampleVar_apply, windowMean_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_ofNat, zero_add]
    norm_num [Z]
    ring
  let ψ : ℝ → ℝ := fun u ↦ Max.max 0 (Min.min 1 (1 - 2 * u))
  have hψ_bdd : IsBoundedLipFun ψ := by
    refine isBoundedLipFun_iff.mpr ⟨?_, 1, fun u ↦ ?_⟩
    · have hlin : IsLipFun (fun u : ℝ ↦ 1 - 2 * u) :=
        (isLipFun_const 1).sub (isLipFun_id.smul 2)
      exact (isLipFun_const 0).max ((isLipFun_const 1).min hlin)
    · rw [abs_of_nonneg (le_max_left 0 _)]
      exact max_le (by norm_num) (min_le_left 1 _)
  let φ : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 * ψ p.2
  have hφ_lip : IsLipFun φ := by
    obtain ⟨hψ_lip, Mψ, hMψ⟩ := isBoundedLipFun_iff.mp hψ_bdd
    have hfst : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) :=
      LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]
    have hsnd : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ) :=
      LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]
    have h1 : IsBoundedLipFun (fun p : ℝ × ℝ ↦ ψ p.1) :=
      isBoundedLipFun_iff.mpr ⟨hψ_lip.comp hfst, Mψ, fun p ↦ hMψ p.1⟩
    have h2 : IsBoundedLipFun (fun p : ℝ × ℝ ↦ ψ p.2) :=
      isBoundedLipFun_iff.mpr ⟨hψ_lip.comp hsnd, Mψ, fun p ↦ hMψ p.2⟩
    exact (h1.mul h2).isLipFun
  have hjoint : bernExp (fun ω ↦ φ (windowSampleVar (fun k ↦ Z k ω) 3 2 1,
      windowSampleVar (fun k ↦ Z k ω) 3 2 2)) = 1 / 3 := by
    simp_rw [hσ₁, hσ₂]
    rw [bernExp_eq_triple_sum]
    simp [bernProb, bernVal, φ, ψ]
    norm_num
  have hiter12 : bernExp (fun ω ↦ bernExp (fun ω' ↦
      φ (windowSampleVar (fun k ↦ Z k ω) 3 2 1,
         windowSampleVar (fun k ↦ Z k ω') 3 2 2))) = 25 / 81 := by
    simp_rw [hσ₁, hσ₂]
    rw [bernExp_eq_triple_sum]
    simp only [bernExp_eq_triple_sum, Fintype.sum_bool, bernProb, bernVal, φ, ψ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hiter21 : bernExp (fun ω ↦ bernExp (fun ω' ↦
      φ (windowSampleVar (fun k ↦ Z k ω) 3 2 2,
         windowSampleVar (fun k ↦ Z k ω') 3 2 1))) = 25 / 81 := by
    simp_rw [hσ₁, hσ₂]
    rw [bernExp_eq_triple_sum]
    simp only [bernExp_eq_triple_sum, Fintype.sum_bool, bernProb, bernVal, φ, ψ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  refine ⟨⊤, bernExp, Z, bernExp_sublinearExpSpace,
    fun i ↦ ⟨trivial, (hmean i).1, (hmean i).2⟩, hiid, trivial, trivial, ?_, ?_⟩
  · intro hind
    have heq := isIndependent1D_iff.mp hind φ hφ_lip
    rw [hjoint, hiter12] at heq
    norm_num at heq
  · intro hind
    have heq := isIndependent1D_iff.mp hind φ hφ_lip
    have hsymm : bernExp (fun ω ↦ φ (windowSampleVar (fun k ↦ Z k ω) 3 2 2,
        windowSampleVar (fun k ↦ Z k ω) 3 2 1)) = 1 / 3 := by
      have hcomm : ∀ ω, φ (windowSampleVar (fun k ↦ Z k ω) 3 2 2,
          windowSampleVar (fun k ↦ Z k ω) 3 2 1) =
          φ (windowSampleVar (fun k ↦ Z k ω) 3 2 1,
            windowSampleVar (fun k ↦ Z k ω) 3 2 2) := fun ω ↦ mul_comm _ _
      simp_rw [hcomm]
      exact hjoint
    rw [hsymm, hiter21] at heq
    norm_num at heq

end RollingWindowVariance

end Papers.arxiv_2301_05354
