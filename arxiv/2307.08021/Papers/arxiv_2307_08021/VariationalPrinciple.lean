module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08021.LowerBound
public import Papers.arxiv_2307_08021.PressureEquivalence
public import Papers.arxiv_2307_08021.WeightedCoverEntropy
public import Papers.arxiv_2307_08021.ZeroDimGeneralUpper

import PaperLib.Dynamics.BirkhoffSum.Basic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CesaroEntropy
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Variational Principle for Weighted Topological Pressure

Formalization of the general upper variational inequality for average local weighted topological
pressure (Theorem 4.9), the variational principle for weighted topological pressure (Corollary
4.13, Feng–Huang Theorem 1.4) in both invariant and ergodic forms, and a concrete two-factor
Bernoulli shift factor-tower witness under standard Lean axioms, following Section 4 of Fangzhou
Cai, *Local weighted topological pressure*, `arXiv:2307.08021` (J. Math. Phys. 2024).

## Main declarations

- `Papers.arxiv_2307_08021.local_weighted_variational_upper_invertible`: upper variational
  inequality for invertible compact metrizable factor towers (Theorem 4.9, Case 2).
- `Papers.arxiv_2307_08021.local_weighted_variational_upper_two_osc`,
  `Papers.arxiv_2307_08021.local_weighted_variational_upper`: upper variational inequality for
  general compact metrizable factor towers with sharp `2 * w_f` and Theorem 4.9 `3 * w_f`
  oscillation bounds.
- `Papers.arxiv_2307_08021.weighted_variational_principle`,
  `Papers.arxiv_2307_08021.weightedPressure_eq_iSup_ergodic`: variational principle for weighted
  topological pressure over invariant and ergodic Borel probability measures (Corollary 4.13).
- `Papers.arxiv_2307_08021.bernoulliAlphabet`,
  `Papers.arxiv_2307_08021.bernoulliTowerSpace`,
  `Papers.arxiv_2307_08021.bernoulliTowerMap`,
  `Papers.arxiv_2307_08021.bernoulliTowerFactor`,
  `Papers.arxiv_2307_08021.bernoulliTowerWeights`,
  `Papers.arxiv_2307_08021.bernoulliTowerPotential`,
  `Papers.arxiv_2307_08021.isFactorTower_bernoulliTower`,
  `Papers.arxiv_2307_08021.isValidWeights_bernoulliTowerWeights`,
  `Papers.arxiv_2307_08021.bernoulliTower_nonInjective_and_weightedPressure_ge_one`:
  concrete `k = 2` (`m = 1`) Bernoulli shift factor-tower witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 515–641 (Theorem 4.9):
  `local_weighted_variational_upper_invertible`, `local_weighted_variational_upper_two_osc`,
  `local_weighted_variational_upper`.
- Lines 757–759 (Corollary 4.13, Feng–Huang Theorem 1.4):
  `weighted_variational_principle`, `weightedPressure_eq_iSup_ergodic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology

universe u

/-! ### Section 1: Semiconjugacy Pressure Transfer and Factor-Tower Lifting at Level `0` -/

private lemma isOpen_of_mem_weightedCoverJoin {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hT : ∀ i, Continuous (T i)) (hτ : ∀ i, Continuous (τ i))
    {𝒰 : ∀ i, Set (Set (X i))} (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) {E : Set (X 0)}
    (hE : E ∈ weightedCoverJoin (T 0) τ a 𝒰 n) : IsOpen E := by
  obtain ⟨U, hU, rfl⟩ := (mem_weightedCoverJoin_iff).mp hE
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hUi := hU i
  cases hk : weightedHorizon a i n with
  | zero =>
    rw [hk, dynSetCover_zero] at hUi
    rw [Set.mem_singleton_iff.mp hUi]
    exact isOpen_univ
  | succ r =>
    rw [hk, mem_dynSetCover_succ_iff] at hUi
    obtain ⟨W, hW, hUi_eq⟩ := hUi
    rw [hUi_eq]
    refine isOpen_iInter_of_finite fun t ↦ ?_
    obtain ⟨V, hV, hWV⟩ := mem_coverPreimage_iff.mp (hW t)
    rw [← hWV]
    exact (((h𝒰_cov i).isOpen hV).preimage (hτ i)).preimage ((hT 0).iterate t.1)

private lemma coverOscillation_preimage {α β : Type*} {π : α → β} (hπ : Function.Surjective π)
    (𝒱 : Set (Set β)) (f : β → ℝ) :
    coverOscillation (coverPreimage π 𝒱) (f ∘ π) = coverOscillation 𝒱 f := by
  rw [coverOscillation_def, coverOscillation_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, mem_coverPreimage_iff]
  constructor
  · rintro ⟨_, ⟨V, hV, rfl⟩, x, hx, y, hy, rfl⟩
    exact ⟨V, hV, π x, hx, π y, hy, rfl⟩
  · rintro ⟨V, hV, u, hu, v, hv, rfl⟩
    obtain ⟨x, rfl⟩ := hπ u
    obtain ⟨y, rfl⟩ := hπ v
    exact ⟨π ⁻¹' V, ⟨V, hV, rfl⟩, x, hu, y, hv, rfl⟩

private lemma birkhoffSum_semiconj {α β : Type*} {π : α → β} {Tα : α → α} {Tβ : β → β}
    (hconj : Function.Semiconj π Tα Tβ) (f : β → ℝ) (k : ℕ) (z : α) :
    birkhoffSum Tα (f ∘ π) k z = birkhoffSum Tβ f k (π z) := by
  change (∑ j ∈ Finset.range k, f (π (Tα^[j] z))) = ∑ j ∈ Finset.range k, f (Tβ^[j] (π z))
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hconj.iterate_right j z]

private lemma bddAbove_birkhoffSum_image {X₀ : Type*} [TopologicalSpace X₀] [CompactSpace X₀]
    (T₀ : X₀ → X₀) (f : C(X₀, ℝ)) (k : ℕ) (A : Set X₀) :
    BddAbove ((birkhoffSum T₀ f k) '' A) := by
  by_cases hne : (Set.univ : Set X₀).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn hne f.continuous.continuousOn
    refine ⟨(k : ℝ) * f x₀, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    simpa [nsmul_eq_mul] using birkhoffSum_le_nsmul_of_forall_le
      (T := T₀) (φ := f) (B := f x₀) (n := k) (x := x) fun j _ ↦ hx₀ (mem_univ _)
  · have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hne ⟨x, mem_univ x⟩
    simp [hA]

private lemma measurableSet_image_of_isOpen {Z X₀ : Type*}
    [PseudoMetricSpace Z] [CompactSpace Z]
    [TopologicalSpace X₀] [T2Space X₀] [MeasurableSpace X₀] [BorelSpace X₀]
    {π : Z → X₀} (hπ : Continuous π) {U : Set Z} (hU : IsOpen U) :
    MeasurableSet (π '' U) := by
  by_cases hU_univ : U = Set.univ
  · rw [hU_univ, Set.image_univ]; exact (isCompact_range hπ).isClosed.measurableSet
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hU_univ
    have hUc_cl : IsClosed Uᶜ := hU.isClosed_compl
    let F : ℕ → Set Z := fun n ↦ {z : Z | (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Metric.infDist z Uᶜ}
    have hU_eq : U = ⋃ n : ℕ, F n := by
      ext z; simp only [Set.mem_iUnion, F, Set.mem_ofPred_eq]
      refine ⟨fun hz ↦ ?_, fun ⟨_, hn⟩ ↦ Set.notMem_compl_iff.mp
        ((hUc_cl.notMem_iff_infDist_pos hUc_ne).mpr (lt_of_lt_of_le (by positivity) hn))⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        ((hUc_cl.notMem_iff_infDist_pos hUc_ne).mp (Set.notMem_compl_iff.mpr hz))
      exact ⟨n, by push_cast; exact hn.le⟩
    rw [hU_eq, Set.image_iUnion]
    exact MeasurableSet.iUnion fun n ↦
      ((isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)).isCompact.image
        hπ).isClosed.measurableSet

private lemma weightedTermCost_enlarge_open {Z X₀ : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace X₀]
    {π : Z → X₀} (hπ : Continuous π) {T_tilde : Z → Z} {T₀ : X₀ → X₀}
    (hT_tilde : Continuous T_tilde) (hconj : Function.Semiconj π T_tilde T₀)
    (f : C(X₀, ℝ)) (f_tilde : C(Z, ℝ)) (hf_eq : (f_tilde : Z → ℝ) = f ∘ π)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (s : ℝ) (n : ℕ)
    {A : Set Z} (hA : A.Nonempty) {E : Set X₀} (hE : IsOpen E)
    (hAE : A ⊆ π ⁻¹' E) {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∃ U : Set Z, IsOpen U ∧ A ⊆ U ∧ π '' U ⊆ E ∧
      ENNReal.ofReal w * weightedTermCost T₀ a₀ s f n (π '' U) ≤
        ENNReal.ofReal w * weightedTermCost T_tilde a₀ s f_tilde n A + ENNReal.ofReal η := by
  let k : ℕ := ⌈a₀ * (n : ℝ)⌉₊
  let M_A : ℝ := sSup ((birkhoffSum T_tilde f_tilde k) '' A)
  have hbdd := bddAbove_birkhoffSum_image T_tilde f_tilde k A
  let C₀ : ℝ := w * Real.exp (-s * (n : ℝ) + (1 / a₀) * M_A)
  have hC₀ : 0 < C₀ := mul_pos hw (Real.exp_pos _)
  let δ : ℝ := a₀ * Real.log (1 + η / C₀)
  have hlog_arg : 1 < 1 + η / C₀ := lt_add_of_pos_right 1 (div_pos hη hC₀)
  have hbsum_cont : Continuous (birkhoffSum T_tilde f_tilde k) := by
    suffices ∀ m : ℕ, Continuous (birkhoffSum T_tilde f_tilde m) from this k
    intro m; induction m with
    | zero => rw [birkhoffSum_zero]; exact (continuous_const : Continuous fun _ : Z ↦ (0 : ℝ))
    | succ m ih =>
      rw [birkhoffSum_succ]
      exact ih.add (f_tilde.continuous.comp (hT_tilde.iterate m))
  let U : Set Z := (π ⁻¹' E) ∩ {z : Z | birkhoffSum T_tilde f_tilde k z < M_A + δ}
  have hAU : A ⊆ U := fun z hz ↦ ⟨hAE hz, lt_of_le_of_lt (le_csSup hbdd
    (Set.mem_image_of_mem _ hz)) (lt_add_of_pos_right M_A (mul_pos ha₀ (Real.log_pos hlog_arg)))⟩
  have hU_sub : π '' U ⊆ E := Set.image_subset_iff.mpr Set.inter_subset_left
  have hsup_le : sSup ((birkhoffSum T₀ f k) '' (π '' U)) ≤ M_A + δ := by
    refine csSup_le (((hA.image π).mono (Set.image_mono hAU)).image (birkhoffSum T₀ f k)) ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [← birkhoffSum_semiconj hconj f k z, ← hf_eq]; exact hz.2.le
  have hexp_le : -s * (n : ℝ) + (1 / a₀) * sSup ((birkhoffSum T₀ f k) '' (π '' U)) ≤
      (-s * (n : ℝ) + (1 / a₀) * M_A) + δ / a₀ := by
    have h1 := mul_le_mul_of_nonneg_left hsup_le (one_div_nonneg.mpr ha₀.le)
    have h2 : (1 / a₀) * (M_A + δ) = (1 / a₀) * M_A + δ / a₀ := by ring
    linarith
  refine ⟨U, (hE.preimage hπ).inter (isOpen_lt hbsum_cont continuous_const), hAU, hU_sub, ?_⟩
  rw [weightedTermCost_apply, weightedTermCost_apply, ← ENNReal.ofReal_mul hw.le,
    ← ENNReal.ofReal_mul hw.le, ← ENNReal.ofReal_add (mul_nonneg hw.le (Real.exp_nonneg _)) hη.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc w * Real.exp (-s * (n : ℝ) + (1 / a₀) * sSup ((birkhoffSum T₀ f k) '' (π '' U)))
      ≤ w * Real.exp ((-s * (n : ℝ) + (1 / a₀) * M_A) + δ / a₀) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hw.le
    _ = C₀ * (1 + η / C₀) := by
        have hdiv : δ / a₀ = Real.log (1 + η / C₀) := by dsimp only [δ]; field_simp [ha₀.ne']
        rw [Real.exp_add, hdiv, Real.exp_log (zero_lt_one.trans hlog_arg)]; dsimp only [C₀]; ring
    _ = C₀ + η := by field_simp [hC₀.ne']

private lemma tsum_ofReal_geom_quarter {r : ℝ} (hr : 0 ≤ r) :
    (∑' j : ℕ, ENNReal.ofReal (r / (2 : ℝ) ^ (j + 2))) = ENNReal.ofReal (r / 2) := by
  have hterm (j : ℕ) : r / (2 : ℝ) ^ (j + 2) = (r / 4) * ((1 / 2 : ℝ) ^ j) := by
    rw [pow_add, one_div, inv_pow]; ring
  simp_rw [hterm]
  have hsum : HasSum (fun j : ℕ ↦ (r / 4) * ((1 / 2 : ℝ) ^ j)) (r / 2) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (r / 4)
    have heq : (r / 4) * (1 - (1 / 2 : ℝ))⁻¹ = r / 2 := by norm_num; ring
    rwa [heq] at hg
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum.summable, hsum.tsum_eq]

private lemma avgLocalWeightedPressure_le_of_semiconj_surj {m : ℕ}
    {X_tilde : Fin (m + 1) → Type u} [∀ i, TopologicalSpace (X_tilde i)]
    [MetrizableSpace (X_tilde 0)] [CompactSpace (X_tilde 0)] [MeasurableSpace (X_tilde 0)]
    {X : Fin (m + 1) → Type u} [∀ i, TopologicalSpace (X i)] [T2Space (X 0)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    {π : X_tilde 0 → X 0} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    {T_tilde : ∀ i, X_tilde i → X_tilde i} (hT_tilde : Continuous (T_tilde 0))
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i}
    (hT : ∀ i, Continuous (T i)) (hτ : ∀ i, Continuous (τ i))
    (hconj : Function.Semiconj π (T_tilde 0) (T 0))
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    {𝒰 : ∀ i, Set (Set (X i))} (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i))
    {τ_tilde : ∀ i, X_tilde 0 → X_tilde i} {𝒰_tilde : ∀ i, Set (Set (X_tilde i))}
    (hwj : ∀ n : ℕ,
      weightedCoverJoin (T_tilde 0) τ_tilde a 𝒰_tilde n =
        coverPreimage π (weightedCoverJoin (T 0) τ a 𝒰 n))
    (f : C(X 0, ℝ)) (f_tilde : C(X_tilde 0, ℝ)) (hf_eq : (f_tilde : X_tilde 0 → ℝ) = f ∘ π) :
    avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≤
      avgLocalWeightedPressure (T_tilde 0) τ_tilde a 𝒰_tilde Set.univ f_tilde := by
  classical
  let _ : PseudoMetricSpace (X_tilde 0) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X_tilde 0)
  have ha₀ : 0 < a 0 := (isValidWeights_iff.mp ha).1
  rw [avgLocalWeightedPressure_def, avgLocalWeightedPressure_def]
  refine le_sInf ?_
  rintro _ ⟨s, rfl, hs⟩
  refine sInf_le ⟨s, rfl, ?_⟩
  rw [avgLocalWeightedPressureMeasure_def] at hs ⊢
  refine nonpos_iff_eq_zero.mp (iSup_le fun N ↦ ?_)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hN_lt : avgLocalWeightedPressurePremeasure (T_tilde 0) τ_tilde a 𝒰_tilde Set.univ s
      (N + 1) f_tilde < ENNReal.ofReal ((ε : ℝ) / 2) := by
    have hle := le_iSup (fun M : ℕ ↦
      avgLocalWeightedPressurePremeasure (T_tilde 0) τ_tilde a 𝒰_tilde Set.univ s (M + 1) f_tilde) N
    rw [hs] at hle
    exact (nonpos_iff_eq_zero.mp hle).trans_lt (ENNReal.ofReal_pos.mpr (by positivity))
  rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressureFnPremeasure_def,
    iInf_lt_iff] at hN_lt
  obtain ⟨c, hN_lt⟩ := hN_lt
  rw [iInf_lt_iff] at hN_lt
  obtain ⟨hc, hsum_lt⟩ := hN_lt
  have hstep : ∀ j : ℕ, ∃ opt : Option (ℕ × Set (X 0) × ℝ),
      (∀ n' B w', opt = some (n', B, w') → N + 1 ≤ n' ∧ 0 < w' ∧ B.Nonempty ∧ MeasurableSet B ∧
        ∃ E ∈ weightedCoverJoin (T 0) τ a 𝒰 n', B ⊆ E) ∧
      (∀ z : X_tilde 0,
        Option.elim (c j) 0 (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) z) ≤
        Option.elim opt 0 (fun p ↦ p.2.1.indicator (fun _ ↦ ENNReal.ofReal p.2.2) (π z))) ∧
      Option.elim opt 0
        (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) s f p.1 p.2.1) ≤
        Option.elim (c j) 0
          (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost (T_tilde 0) (a 0) s f_tilde p.1 p.2.1) +
        ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (j + 2)) := by
    intro j
    cases hj : c j with
    | none => exact ⟨none, by rintro _ _ _ ⟨⟩, fun _ ↦ le_rfl, by simp⟩
    | some p =>
      rcases p with ⟨n, A, w⟩
      obtain ⟨hn, hw, hA_ne, _, E_tilde, hE_tilde, hAE_tilde⟩ :=
        (isWeightedLocalCover_iff.mp hc).1 j n A w hj
      rw [hwj n, mem_coverPreimage_iff] at hE_tilde
      obtain ⟨E, hE, hE_eq⟩ := hE_tilde
      obtain ⟨U, hU_open, hAU, hU_sub, hcost⟩ := weightedTermCost_enlarge_open hπ_cont
        hT_tilde hconj f f_tilde hf_eq ha₀ s n hA_ne
        (isOpen_of_mem_weightedCoverJoin hT hτ h𝒰_cov a n hE) (by rwa [hE_eq]) hw
        (η := (ε : ℝ) / (2 : ℝ) ^ (j + 2)) (by positivity)
      refine ⟨some (n, π '' U, w), ?_, ?_, hcost⟩
      · rintro n' B w' hopt
        obtain ⟨rfl, hp'⟩ := Prod.mk.inj (Option.some.inj hopt)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp'
        exact ⟨hn, hw, (hA_ne.mono hAU).image π, measurableSet_image_of_isOpen hπ_cont hU_open,
          E, hE, hU_sub⟩
      · intro z; simp only [Option.elim_some, Set.indicator]
        split_ifs with hzA hzU
        · exact le_rfl
        · exact absurd (Set.mem_image_of_mem π (hAU hzA)) hzU
        · exact zero_le
        · exact le_rfl
  choose c' hc'_elem hc'_dom hc'_cost using hstep
  have hc'_cov : IsWeightedLocalCover (T 0) τ a 𝒰
      ((Set.univ : Set (X 0)).indicator fun _ ↦ (1 : ℝ)) (N + 1) c' := by
    refine isWeightedLocalCover_iff.mpr ⟨hc'_elem, fun x ↦ ?_⟩
    obtain ⟨z, rfl⟩ := hπ_surj x
    have hz_dom := (isWeightedLocalCover_iff.mp hc).2 z
    simp only [Set.indicator_univ] at hz_dom ⊢
    exact hz_dom.trans (tsum_le_tsum fun j ↦ hc'_dom j z)
  rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressureFnPremeasure_def]
  refine (iInf₂_le_of_le c' hc'_cov le_rfl).trans ?_
  calc (∑' j : ℕ, Option.elim (c' j) 0
          (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) s f p.1 p.2.1))
      ≤ ∑' j : ℕ, (Option.elim (c j) 0
          (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost (T_tilde 0) (a 0) s f_tilde p.1 p.2.1) +
          ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (j + 2))) := tsum_le_tsum hc'_cost
    _ = (∑' j : ℕ, Option.elim (c j) 0
          (fun p ↦ ENNReal.ofReal p.2.2 * weightedTermCost (T_tilde 0) (a 0) s f_tilde p.1 p.2.1)) +
          ∑' j : ℕ, ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (j + 2)) :=
          Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
    _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) :=
          add_le_add hsum_lt.le (tsum_ofReal_geom_quarter hε_pos.le).le
    _ = 0 + (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
            ENNReal.ofReal_coe_nnreal, zero_add]

private lemma coverPreimage_comp_eq {α β γ : Type*} (g : α → β) (f : β → γ) (𝒰 : Set (Set γ)) :
    coverPreimage (f ∘ g) 𝒰 = coverPreimage g (coverPreimage f 𝒰) := by
  ext E
  simp only [mem_coverPreimage_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨U, hU, rfl⟩

private lemma dynSetCover_coverPreimage_semiconj {α β : Type*} {π : α → β} {Tα : α → α} {Tβ : β → β}
    (hconj : Function.Semiconj π Tα Tβ) (𝒱 : Set (Set β)) (n : ℕ) :
    dynSetCover Tα (coverPreimage π 𝒱) n = coverPreimage π (dynSetCover Tβ 𝒱 n) := by
  cases n with
  | zero =>
    ext E
    simp only [dynSetCover_zero, mem_coverPreimage_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨Set.univ, Set.mem_singleton _, by simp [h]⟩, by rintro ⟨_, rfl, rfl⟩; simp⟩
  | succ r =>
    ext E
    simp only [mem_dynSetCover_succ_iff, mem_coverPreimage_iff]
    constructor
    · rintro ⟨W, hW, rfl⟩
      choose V hV hVW using fun t ↦ mem_coverPreimage_iff.mp (hW t)
      refine ⟨⋂ t : Fin (r + 1), (Tβ^[t.1]) ⁻¹' V t, ⟨V, hV, rfl⟩, ?_⟩
      rw [Set.preimage_iInter]
      refine Set.iInter_congr fun t ↦ ?_
      rw [← hVW t, ← Set.preimage_comp, ← Set.preimage_comp]
      congr 1; ext z; exact (hconj.iterate_right t.1 z).symm
    · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      refine ⟨fun t ↦ π ⁻¹' V t, fun t ↦ mem_coverPreimage_iff.mpr ⟨V t, hV t, rfl⟩, ?_⟩
      rw [Set.preimage_iInter]
      refine Set.iInter_congr fun t ↦ ?_
      rw [← Set.preimage_comp, ← Set.preimage_comp]
      congr 1; ext z; exact (hconj.iterate_right t.1 z).symm

private lemma ergodic_map_of_semiconj {Z X₀ : Type*} [MeasurableSpace Z] [MeasurableSpace X₀]
    {T_tilde : Z → Z} {T₀ : X₀ → X₀} {π : Z → X₀}
    (hT₀ : Measurable T₀) (hπ : Measurable π)
    (hconj : Function.Semiconj π T_tilde T₀) {μ : Measure Z} (herg : Ergodic T_tilde μ) :
    Ergodic T₀ (μ.map π) := by
  have hmp : MeasurePreserving T₀ (μ.map π) (μ.map π) :=
    ⟨hT₀, by
      rw [Measure.map_map hT₀ hπ, ← hconj.comp_eq,
        ← Measure.map_map hπ herg.measurable, herg.map_eq]⟩
  refine Ergodic.of_preimage_eq hmp fun s hs_meas hs_inv ↦ ?_
  have hpre_inv : T_tilde ⁻¹' (π ⁻¹' s) = π ⁻¹' s := by
    rw [← Set.preimage_comp, hconj.comp_eq, Set.preimage_comp, hs_inv]
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases herg.ae_empty_or_univ (hπ hs_meas).nullMeasurableSet
    (by simp [hpre_inv]) with h0 | huniv
  · refine Or.inr (ae_iff.mpr ?_)
    simp only [not_not]
    have h0' : μ (π ⁻¹' s) = 0 := by
      have h := ae_iff.mp (Filter.eventuallyEqSet_empty.mp h0)
      simp only [not_not] at h
      exact h
    change (μ.map π) s = 0
    rw [Measure.map_apply hπ hs_meas]
    exact h0'
  · refine Or.inl (ae_iff.mpr ?_)
    have huniv' : μ (π ⁻¹' s)ᶜ = 0 := ae_iff.mp (Filter.eventuallyEqSet_univ.mp huniv)
    change (μ.map π) sᶜ = 0
    rw [Measure.map_apply hπ hs_meas.compl]
    rwa [Set.preimage_compl]

private abbrev liftTowerSpace {m : ℕ} (Z : Type u) (X : Fin (m + 1) → Type u)
    (i : Fin (m + 1)) : Type u :=
  match i with
  | ⟨0, _⟩ => Z
  | ⟨r + 1, hr⟩ => X ⟨r + 1, hr⟩

private abbrev instTopLiftTower {m : ℕ} (Z : Type u) [instZ : TopologicalSpace Z]
    (X : Fin (m + 1) → Type u) [instX : ∀ i, TopologicalSpace (X i)] (i : Fin (m + 1)) :
    TopologicalSpace (liftTowerSpace Z X i) :=
  match i with
  | ⟨0, _⟩ => instZ
  | ⟨r + 1, hr⟩ => instX ⟨r + 1, hr⟩

private abbrev instCompactLiftTower {m : ℕ} (Z : Type u) [TopologicalSpace Z]
    [instZ : CompactSpace Z] (X : Fin (m + 1) → Type u) [∀ i, TopologicalSpace (X i)]
    [instX : ∀ i, CompactSpace (X i)] (i : Fin (m + 1)) :
    @CompactSpace (liftTowerSpace Z X i) (instTopLiftTower Z X i) :=
  match i with
  | ⟨0, _⟩ => instZ
  | ⟨r + 1, hr⟩ => instX ⟨r + 1, hr⟩

private abbrev instT2LiftTower {m : ℕ} (Z : Type u) [TopologicalSpace Z]
    [instZ : T2Space Z] (X : Fin (m + 1) → Type u) [∀ i, TopologicalSpace (X i)]
    [instX : ∀ i, T2Space (X i)] (i : Fin (m + 1)) :
    @T2Space (liftTowerSpace Z X i) (instTopLiftTower Z X i) :=
  match i with
  | ⟨0, _⟩ => instZ
  | ⟨r + 1, hr⟩ => instX ⟨r + 1, hr⟩

private abbrev instMeasLiftTower0 {m : ℕ} (Z : Type u) [instZ : MeasurableSpace Z]
    (X : Fin (m + 1) → Type u) : MeasurableSpace (liftTowerSpace Z X 0) :=
  instZ

private abbrev instBorelLiftTower0 {m : ℕ} (Z : Type u) [TopologicalSpace Z]
    [MeasurableSpace Z] [instZ : BorelSpace Z] (X : Fin (m + 1) → Type u)
    [∀ i, TopologicalSpace (X i)] :
    @BorelSpace (liftTowerSpace Z X 0) (instTopLiftTower Z X 0) (instMeasLiftTower0 Z X) :=
  instZ

private abbrev instMetrizableLiftTower0 {m : ℕ} (Z : Type u) [TopologicalSpace Z]
    [instZ : MetrizableSpace Z] (X : Fin (m + 1) → Type u) [∀ i, TopologicalSpace (X i)] :
    @MetrizableSpace (liftTowerSpace Z X 0) (instTopLiftTower Z X 0) :=
  instZ

private abbrev instTotallyDisconnectedLiftTower0 {m : ℕ} (Z : Type u) [TopologicalSpace Z]
    [instZ : TotallyDisconnectedSpace Z] (X : Fin (m + 1) → Type u)
    [∀ i, TopologicalSpace (X i)] :
    @TotallyDisconnectedSpace (liftTowerSpace Z X 0) (instTopLiftTower Z X 0) :=
  instZ

attribute [local instance] instTopLiftTower instCompactLiftTower instT2LiftTower
  instMeasLiftTower0 instBorelLiftTower0 instMetrizableLiftTower0
  instTotallyDisconnectedLiftTower0

private lemma lift_tower_at_zero_upper {m : ℕ} {X : Fin (m + 1) → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [MeasurableSpace (X 0)] [BorelSpace (X 0)]
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z]
    [MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (S_Z : Z → Z) (hS_Z : Continuous S_Z)
    (π : Z → X 0) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    (hconj : Function.Semiconj π S_Z (T 0))
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) (f : C(X 0, ℝ)) (c_osc : ℝ)
    (h_ext :
      ∀ (T_tilde : ∀ i, liftTowerSpace Z X i → liftTowerSpace Z X i)
        (τ_tilde : ∀ i, liftTowerSpace Z X 0 → liftTowerSpace Z X i),
      IsFactorTower T_tilde τ_tilde →
      T_tilde 0 = S_Z →
      ∀ (𝒰_tilde : ∀ i, Set (Set (liftTowerSpace Z X i))),
      (∀ i, (𝒰_tilde i).Finite) → (∀ i, IsOpenCover Set.univ (𝒰_tilde i)) →
      ∀ (f_tilde : C(liftTowerSpace Z X 0, ℝ)),
      ∃ μ_tilde : Measure (liftTowerSpace Z X 0),
        IsProbabilityMeasure μ_tilde ∧
        MeasurePreserving (T_tilde 0) μ_tilde μ_tilde ∧ Ergodic (T_tilde 0) μ_tilde ∧
        avgLocalWeightedPressure (T_tilde 0) τ_tilde a 𝒰_tilde Set.univ f_tilde ≤
          ((∑ i : Fin (m + 1),
              a i * romagnoliOpenCoverEntropy (T_tilde 0) μ_tilde
                (tailCoverJoin τ_tilde 𝒰_tilde i) +
            c_osc * coverOscillation (tailCoverJoin τ_tilde 𝒰_tilde 0) f_tilde +
            ∫ z, f_tilde z ∂μ_tilde : ℝ) : EReal)) :
    ∃ μ : Measure (X 0), IsProbabilityMeasure μ ∧ MeasurePreserving (T 0) μ μ ∧
      Ergodic (T 0) μ ∧
      avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≤
        ((∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) +
          c_osc * coverOscillation (tailCoverJoin τ 𝒰 0) f + ∫ x, f x ∂μ : ℝ) : EReal) := by
  let T_tilde : ∀ i, liftTowerSpace Z X i → liftTowerSpace Z X i
    | ⟨0, _⟩ => S_Z
    | ⟨r + 1, hr⟩ => T ⟨r + 1, hr⟩
  let τ_tilde : ∀ i, liftTowerSpace Z X 0 → liftTowerSpace Z X i
    | ⟨0, _⟩ => id
    | ⟨r + 1, hr⟩ => τ ⟨r + 1, hr⟩ ∘ π
  let 𝒰_tilde : ∀ i, Set (Set (liftTowerSpace Z X i))
    | ⟨0, _⟩ => coverPreimage π (𝒰 0)
    | ⟨r + 1, hr⟩ => 𝒰 ⟨r + 1, hr⟩
  let f_tilde : C(liftTowerSpace Z X 0, ℝ) := ⟨f ∘ π, f.continuous.comp hπ_cont⟩
  have hT_tilde_cont : ∀ i, Continuous (T_tilde i)
    | ⟨0, _⟩ => hS_Z
    | ⟨r + 1, hr⟩ => hτ.continuous_map ⟨r + 1, hr⟩
  have hτ_unfold := (isFactorTower_iff.mp hτ).2.2.2
  have hτ_tilde_tower : IsFactorTower T_tilde τ_tilde := by
    rw [isFactorTower_iff]
    refine ⟨rfl, hT_tilde_cont, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases i with ⟨_ | r, hi⟩
      · exact ⟨continuous_id, surjective_id, fun _ ↦ rfl⟩
      · exact ⟨(hτ.continuous_tau ⟨r + 1, hi⟩).comp hπ_cont,
          (hτ.surjective_tau ⟨r + 1, hi⟩).comp hπ_surj,
          (hτ.semiconj_tau ⟨r + 1, hi⟩).comp_left hconj⟩
    · rcases i with ⟨_ | r, hi⟩
      · rcases j with ⟨_ | k, hj⟩
        · exact ⟨id, continuous_id, surjective_id, fun _ ↦ rfl, rfl⟩
        · exact ⟨τ ⟨k + 1, hj⟩ ∘ π, (hτ.continuous_tau ⟨k + 1, hj⟩).comp hπ_cont,
            (hτ.surjective_tau ⟨k + 1, hj⟩).comp hπ_surj,
            (hτ.semiconj_tau ⟨k + 1, hj⟩).comp_left hconj, rfl⟩
      · rcases j with ⟨_ | k, hj⟩
        · exact absurd (Fin.le_iff_val_le_val.mp hij) (Nat.not_succ_le_zero r)
        · obtain ⟨p, hp_c, hp_s, hp_conj, hp_τ⟩ := hτ_unfold hij
          refine ⟨p, hp_c, hp_s, hp_conj, ?_⟩
          change τ ⟨k + 1, hj⟩ ∘ π = p ∘ (τ ⟨r + 1, hi⟩ ∘ π)
          rw [hp_τ, Function.comp_assoc]
  have h𝒰_tilde_fin : ∀ i, (𝒰_tilde i).Finite
    | ⟨0, _⟩ => (h𝒰_fin 0).image _
    | ⟨r + 1, hr⟩ => h𝒰_fin ⟨r + 1, hr⟩
  have h𝒰_tilde_cov : ∀ i, IsOpenCover Set.univ (𝒰_tilde i)
    | ⟨0, _⟩ => ⟨by rintro _ ⟨U, hU, rfl⟩; exact ((h𝒰_cov 0).isOpen hU).preimage hπ_cont,
        ((h𝒰_cov 0).isSetCover.mono_left (Set.subset_univ _)).coverPreimage⟩
    | ⟨r + 1, hr⟩ => h𝒰_cov ⟨r + 1, hr⟩
  have hcov_pre (i : Fin (m + 1)) :
      coverPreimage (τ_tilde i) (𝒰_tilde i) = coverPreimage π (coverPreimage (τ i) (𝒰 i)) := by
    rcases i with ⟨_ | r, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
      have h0 : coverPreimage (τ_tilde ⟨0, hi⟩) (𝒰_tilde ⟨0, hi⟩) = coverPreimage π (𝒰 0) := by
        dsimp only [τ_tilde, 𝒰_tilde]
        exact coverPreimage_id _
      have h0' : coverPreimage (τ ⟨0, hi⟩) (𝒰 ⟨0, hi⟩) = 𝒰 0 := by
        rw [hi0, hτ.tau_zero]; exact coverPreimage_id _
      rw [h0, h0']
    · exact coverPreimage_comp_eq π (τ ⟨r + 1, hi⟩) (𝒰 ⟨r + 1, hi⟩)
  have htail_pre (i : Fin (m + 1)) :
      tailCoverJoin τ_tilde 𝒰_tilde i = coverPreimage π (tailCoverJoin τ 𝒰 i) := by
    ext E; rw [mem_tailCoverJoin_iff]; erw [mem_coverPreimage_iff]
    constructor
    · rintro ⟨U, hU, rfl⟩
      choose V hV hVU using fun j : {j : Fin (m + 1) // i ≤ j} ↦
        mem_coverPreimage_iff.mp (hcov_pre j.1 ▸ hU j)
      exact ⟨⋂ j, V j, mem_tailCoverJoin_iff.mpr ⟨V, hV, rfl⟩,
        by rw [Set.preimage_iInter]; exact Set.iInter_congr hVU⟩
    · rintro ⟨_, hV_mem, rfl⟩
      rw [mem_tailCoverJoin_iff] at hV_mem; obtain ⟨V, hV, rfl⟩ := hV_mem
      exact ⟨fun j ↦ π ⁻¹' V j, fun j ↦ by
        rw [hcov_pre]; exact mem_coverPreimage_iff.mpr ⟨V j, hV j, rfl⟩, Set.preimage_iInter⟩
  have hwj_pre (n : ℕ) :
      weightedCoverJoin (T_tilde 0) τ_tilde a 𝒰_tilde n =
        coverPreimage π (weightedCoverJoin (T 0) τ a 𝒰 n) := by
    ext E; rw [mem_weightedCoverJoin_iff]; erw [mem_coverPreimage_iff]
    constructor
    · rintro ⟨U, hU, rfl⟩
      have hU' : ∀ i, U i ∈ coverPreimage π
          (dynSetCover (T 0) (coverPreimage (τ i) (𝒰 i)) (weightedHorizon a i n)) := fun i ↦ by
        have hi := hU i; rw [hcov_pre] at hi; dsimp only [T_tilde] at hi
        erw [dynSetCover_coverPreimage_semiconj hconj] at hi; exact hi
      choose V hV hVU using fun i ↦ mem_coverPreimage_iff.mp (hU' i)
      exact ⟨⋂ i, V i, mem_weightedCoverJoin_iff.mpr ⟨V, hV, rfl⟩,
        by rw [Set.preimage_iInter]; exact Set.iInter_congr hVU⟩
    · rintro ⟨_, hV_mem, rfl⟩
      rw [mem_weightedCoverJoin_iff] at hV_mem; obtain ⟨V, hV, rfl⟩ := hV_mem
      refine ⟨fun i ↦ π ⁻¹' V i, fun i ↦ ?_, Set.preimage_iInter⟩
      rw [hcov_pre]; dsimp only [T_tilde]; erw [dynSetCover_coverPreimage_semiconj hconj]
      exact mem_coverPreimage_iff.mpr ⟨V i, hV i, rfl⟩
  obtain ⟨μ_tilde, hμ_tilde_prob, hμ_tilde_mp, hμ_tilde_erg, hμ_tilde_ineq⟩ :=
    h_ext T_tilde τ_tilde hτ_tilde_tower rfl 𝒰_tilde h𝒰_tilde_fin h𝒰_tilde_cov f_tilde
  have _ : IsProbabilityMeasure μ_tilde := hμ_tilde_prob
  let μ_Z : Measure Z := μ_tilde
  have _ : IsProbabilityMeasure μ_Z := hμ_tilde_prob
  have hπ_meas : Measurable π := hπ_cont.measurable
  have hT₀_meas : Measurable (T 0) := (hτ.continuous_map 0).measurable
  let μ : Measure (X 0) := μ_Z.map π
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by dsimp only [μ]; rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hμ_erg : Ergodic (T 0) μ :=
    ergodic_map_of_semiconj hT₀_meas hπ_meas hconj (hμ_tilde_erg : Ergodic S_Z μ_Z)
  have hpress_le :
      avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≤
        avgLocalWeightedPressure (T_tilde 0) τ_tilde a 𝒰_tilde Set.univ f_tilde :=
    avgLocalWeightedPressure_le_of_semiconj_surj hπ_cont hπ_surj (hT_tilde_cont 0)
      (fun i ↦ hτ.continuous_map i) (fun i ↦ hτ.continuous_tau i) hconj ha h𝒰_cov hwj_pre
      f f_tilde rfl
  have hent_eq :
      (∑ i : Fin (m + 1),
        a i * romagnoliOpenCoverEntropy (T_tilde 0) μ_tilde (tailCoverJoin τ_tilde 𝒰_tilde i)) =
      ∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [htail_pre i]
    exact romagnoliOpenCoverEntropy_factor_preimage (hτ.continuous_map 0) hπ_cont hconj
      (hμ_tilde_mp : MeasurePreserving S_Z μ_Z μ_Z)
      (finite_tailCoverJoin τ h𝒰_fin i) (isOpenCover_tailCoverJoin hτ h𝒰_cov i)
  have hosc_eq :
      coverOscillation (tailCoverJoin τ_tilde 𝒰_tilde 0) f_tilde =
        coverOscillation (tailCoverJoin τ 𝒰 0) f := by
    rw [htail_pre 0]
    exact coverOscillation_preimage hπ_surj (tailCoverJoin τ 𝒰 0) f
  have hint_eq : ∫ z, f_tilde z ∂μ_tilde = ∫ x, f x ∂μ :=
    (integral_map hπ_meas.aemeasurable f.continuous.aestronglyMeasurable).symm
  refine ⟨μ, hμ_prob, hμ_erg.toMeasurePreserving, hμ_erg, hpress_le.trans ?_⟩
  rw [hent_eq, hosc_eq, hint_eq] at hμ_tilde_ineq
  exact hμ_tilde_ineq

/-! ### Section 2: Theorem 4.9 (General Upper Variational Inequality) -/

/-- **Theorem 4.9, Case 2** (Upper variational inequality for invertible compact metrizable factor
towers): let $(X_i, T_i)_{i=0}^m$ be a factor tower of compact Hausdorff dynamical systems with
$(X_0, T_0)$ metrizable and invertible (`e₀ : X 0 ≃ₜ X 0` with `⇑e₀ = T 0`). Then there exists an
ergodic $T_0$-invariant Borel probability measure $\mu$ on $X_0$ such that
$$P_W^{\mathbf{a}}(T_0, \{\mathcal{U}_i\}_{i=0}^m, f) \le
  \sum_{i=0}^m a_i h_\mu\Bigl(T_0, \bigvee_{j=i}^m \tau_j^{-1}\mathcal{U}_j\Bigr) +
  2 w_f\Bigl(\bigvee_{j=0}^m \tau_j^{-1}\mathcal{U}_j\Bigr) + \int f\,d\mu.$$ -/
theorem local_weighted_variational_upper_invertible {m : ℕ} {X : Fin (m + 1) → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [MetrizableSpace (X 0)] [MeasurableSpace (X 0)] [BorelSpace (X 0)] [Nonempty (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    (e₀ : X 0 ≃ₜ X 0) (he₀ : (e₀ : X 0 → X 0) = T 0)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) (f : C(X 0, ℝ)) :
    ∃ μ : Measure (X 0), IsProbabilityMeasure μ ∧ MeasurePreserving (T 0) μ μ ∧
      Ergodic (T 0) μ ∧
      avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≤
        ((∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) +
          2 * coverOscillation (tailCoverJoin τ 𝒰 0) f + ∫ x, f x ∂μ : ℝ) : EReal) := by
  let _ : PseudoMetricSpace (X 0) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X 0)
  let _ : MetricSpace (X 0) := MetricSpace.ofT0PseudoMetricSpace (X 0)
  obtain ⟨Z, msZ, hcptZ, hneZ, htdZ, measZ, hborZ, eHat, π, _, hπ_cont, hπ_surj, hconj_e, _, _⟩ :=
    exists_compact_zeroDim_homeomorph_extension e₀
  let _ : MetricSpace Z := msZ
  let _ : CompactSpace Z := hcptZ
  let _ : Nonempty Z := hneZ
  let _ : TotallyDisconnectedSpace Z := htdZ
  let _ : MeasurableSpace Z := measZ
  let _ : BorelSpace Z := hborZ
  have _ : Nonempty (liftTowerSpace Z X 0) := hneZ
  have hconj : Function.Semiconj π eHat (T 0) := fun z ↦ he₀ ▸ hconj_e z
  refine lift_tower_at_zero_upper (Z := Z) eHat eHat.continuous π hπ_cont hπ_surj
    T τ hτ hconj ha 𝒰 h𝒰_fin h𝒰_cov f 2 ?_
  intro T_tilde τ_tilde hτ_tilde _ 𝒰_tilde h𝒰_tilde_fin h𝒰_tilde_cov f_tilde
  exact local_weighted_variational_upper_zeroDim T_tilde τ_tilde hτ_tilde
    ha 𝒰_tilde h𝒰_tilde_fin h𝒰_tilde_cov f_tilde

/-- **General upper variational inequality with sharp `2 * w_f` oscillation coefficient**: let
$(X_i, T_i)_{i=0}^m$ be any factor tower of compact Hausdorff dynamical systems with $(X_0, T_0)$
metrizable and nonempty. For any valid weights $\mathbf{a}$, finite open covers $\mathcal{U}_i$,
and $f \in C(X 0, \mathbb{R})$, there exists an ergodic $T_0$-invariant Borel probability measure
$\mu$ on $X_0$ such that
$$P_W^{\mathbf{a}}(T_0, \{\mathcal{U}_i\}_{i=0}^m, f) \le
  \sum_{i=0}^m a_i h_\mu\Bigl(T_0, \bigvee_{j=i}^m \tau_j^{-1}\mathcal{U}_j\Bigr) +
  2 w_f\Bigl(\bigvee_{j=0}^m \tau_j^{-1}\mathcal{U}_j\Bigr) + \int f\,d\mu.$$ -/
theorem local_weighted_variational_upper_two_osc {m : ℕ} {X : Fin (m + 1) → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [MetrizableSpace (X 0)] [MeasurableSpace (X 0)] [BorelSpace (X 0)] [Nonempty (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) (f : C(X 0, ℝ)) :
    ∃ μ : Measure (X 0), IsProbabilityMeasure μ ∧ MeasurePreserving (T 0) μ μ ∧
      Ergodic (T 0) μ ∧
      avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≤
        ((∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) +
          2 * coverOscillation (tailCoverJoin τ 𝒰 0) f + ∫ x, f x ∂μ : ℝ) : EReal) := by
  let _ : PseudoMetricSpace (X 0) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X 0)
  let _ : MetricSpace (X 0) := MetricSpace.ofT0PseudoMetricSpace (X 0)
  obtain ⟨Z, msZ, hcptZ, hneZ, htdZ, measZ, hborZ, S_Z, π, _,
      hSZ_cont, hπ_cont, hπ_surj, hconj, _, _⟩ :=
    exists_compact_zeroDim_extension (hτ.continuous_map 0)
  let _ : MetricSpace Z := msZ
  let _ : CompactSpace Z := hcptZ
  let _ : Nonempty Z := hneZ
  let _ : TotallyDisconnectedSpace Z := htdZ
  let _ : MeasurableSpace Z := measZ
  let _ : BorelSpace Z := hborZ
  have _ : Nonempty (liftTowerSpace Z X 0) := hneZ
  refine lift_tower_at_zero_upper (Z := Z) S_Z hSZ_cont π hπ_cont hπ_surj
    T τ hτ hconj ha 𝒰 h𝒰_fin h𝒰_cov f 2 ?_
  intro T_tilde τ_tilde hτ_tilde _ 𝒰_tilde h𝒰_tilde_fin h𝒰_tilde_cov f_tilde
  exact local_weighted_variational_upper_zeroDim T_tilde τ_tilde hτ_tilde
    ha 𝒰_tilde h𝒰_tilde_fin h𝒰_tilde_cov f_tilde

/-- **Theorem 4.9** (Upper variational inequality for average local weighted topological pressure):
let $(X_i, T_i)_{i=0}^m$ be a factor tower of compact Hausdorff dynamical systems with $(X_0, T_0)$
metrizable and nonempty. For any valid weights $\mathbf{a}$, finite open covers $\mathcal{U}_i$ of
$X_i$, and $f \in C(X_0, \mathbb{R})$, there exists an ergodic $T_0$-invariant Borel probability
measure $\mu$ on $X_0$ such that
$$P_W^{\mathbf{a}}(T_0, \{\mathcal{U}_i\}_{i=0}^m, f) \le
  \sum_{i=0}^m a_i h_\mu\Bigl(T_0, \bigvee_{j=i}^m \tau_j^{-1}\mathcal{U}_j\Bigr) +
  3 w_f\Bigl(\bigvee_{j=0}^m \tau_j^{-1}\mathcal{U}_j\Bigr) + \int f\,d\mu.$$ -/
theorem local_weighted_variational_upper {m : ℕ} {X : Fin (m + 1) → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [MetrizableSpace (X 0)] [MeasurableSpace (X 0)] [BorelSpace (X 0)] [Nonempty (X 0)]
    (T : ∀ i, X i → X i) (τ : ∀ i, X 0 → X i) (hτ : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) (h𝒰_fin : ∀ i, (𝒰 i).Finite)
    (h𝒰_cov : ∀ i, IsOpenCover Set.univ (𝒰 i)) (f : C(X 0, ℝ)) :
    ∃ μ : Measure (X 0), IsProbabilityMeasure μ ∧ MeasurePreserving (T 0) μ μ ∧
      Ergodic (T 0) μ ∧
      avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f ≤
        ((∑ i : Fin (m + 1), a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) +
          3 * coverOscillation (tailCoverJoin τ 𝒰 0) f + ∫ x, f x ∂μ : ℝ) : EReal) := by
  obtain ⟨μ, hprob, hmp, herg, hle⟩ :=
    local_weighted_variational_upper_two_osc T τ hτ ha 𝒰 h𝒰_fin h𝒰_cov f
  refine ⟨μ, hprob, hmp, herg, hle.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  linarith [coverOscillation_nonneg (tailCoverJoin τ 𝒰 0) f]

/-! ### Section 3: Corollary 4.13 (Variational Principle for Weighted Topological Pressure) -/

private lemma ereal_le_coe_of_forall_pos_add {x : EReal} {R : ℝ}
    (h : ∀ η : ℝ, 0 < η → x ≤ ((R + η : ℝ) : EReal)) : x ≤ (R : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (EReal.coe_lt_top _).not_ge
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun η hη ↦
      EReal.coe_le_coe_iff.mp (h η hη))

private lemma coverOscillation_tailCoverJoin_le_of_coverDiam_lt {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, PseudoMetricSpace (X i)] [CompactSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {𝒰 : ∀ i, Set (Set (X i))} {δ b : ℝ} (h_diam : coverDiam (𝒰 0) < δ) (hb : 0 ≤ b)
    {f : C(X 0, ℝ)} (hf : ∀ x y : X 0, dist x y < δ → |f x - f y| ≤ b) :
    coverOscillation (tailCoverJoin τ 𝒰 0) f ≤ b := by
  rw [coverOscillation_def]
  let S := {r : ℝ | ∃ E ∈ tailCoverJoin τ 𝒰 0, ∃ x ∈ E, ∃ y ∈ E, r = |f x - f y|}
  rcases S.eq_empty_or_nonempty with hS | hS
  · change sSup S ≤ b; rw [hS, Real.sSup_empty]; exact hb
  · refine csSup_le hS ?_
    rintro _ ⟨E, hE, x, hxE, y, hyE, rfl⟩
    obtain ⟨U, hU, rfl⟩ := mem_tailCoverJoin_iff.mp hE
    let j₀ : {j : Fin (m + 1) // 0 ≤ j} := ⟨0, le_rfl⟩
    obtain ⟨V₀, hV₀, hU₀_eq⟩ := mem_coverPreimage_iff.mp (hU j₀)
    rw [hTower.tau_zero, Set.preimage_id] at hU₀_eq
    have hxV₀ : x ∈ V₀ := hU₀_eq ▸ Set.mem_iInter.mp hxE j₀
    have hyV₀ : y ∈ V₀ := hU₀_eq ▸ Set.mem_iInter.mp hyE j₀
    have hdist : dist x y < δ :=
      (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ V₀))
        hxV₀ hyV₀).trans_lt ((diam_le_coverDiam hV₀).trans_lt h_diam)
    exact hf x y hdist

/-- **Ergodic Variational Principle for Weighted Topological Pressure** (Feng–Huang Theorem 1.4,
ergodic form): for any factor tower $(X_i, T_i)_{i=0}^m$ of nonempty compact metric dynamical
systems, valid weights $\mathbf{a}$, and continuous potential $f \in C(X_0, \mathbb{R})$,
$$P^{\mathbf{a}}(T_0, X_0, f) = \sup_{\mu \in E(X_0, T_0)}
  \Bigl(\sum_{i=0}^m a_i h_{\tau_i\mu}(T_i) + \int_{X_0} f\,d\mu\Bigr).$$ -/
theorem weightedPressure_eq_iSup_ergodic {m : ℕ} {X : Fin (m + 1) → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [Nonempty (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (f : C(X 0, ℝ)) :
    weightedPressure T τ a Set.univ f =
      ⨆ (μ : Measure (X 0)) (_ : IsProbabilityMeasure μ) (_ : Ergodic (T 0) μ),
        (∑ i : Fin (m + 1),
          ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) +
        ((∫ x, f x ∂μ : ℝ) : EReal)) := by
  let S_erg : EReal :=
    ⨆ (μ : Measure (X 0)) (_ : IsProbabilityMeasure μ) (_ : Ergodic (T 0) μ),
      (∑ i : Fin (m + 1),
        ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) +
      ((∫ x, f x ∂μ : ℝ) : EReal))
  change weightedPressure T τ a Set.univ f = S_erg
  refine le_antisymm ?_ ?_
  · rw [weightedPressure_eq_avgWeightedPressure hTower ha Set.univ f]
    induction hS : S_erg using EReal.rec with
    | top => exact le_top
    | bot =>
      obtain ⟨μ₀, hprob₀, _, herg₀⟩ :=
        exists_ergodic_of_compact_metrizable (hTower.continuous_map 0)
      have hge : (((∫ x, f x ∂μ₀ : ℝ) : EReal)) ≤ S_erg :=
        le_iSup₂_of_le μ₀ hprob₀ (le_iSup_of_le herg₀
          (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ EReal.coe_ennreal_nonneg _)))
      rw [hS] at hge
      exact absurd hge (not_le_of_gt (EReal.bot_lt_coe _))
    | coe R =>
      refine ereal_le_coe_of_forall_pos_add fun η hη ↦ ?_
      obtain ⟨δ, hδ, hf_uc⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous f.continuous) (η / 3) (by positivity)
      rw [avgWeightedPressure_def]
      refine iSup₂_le fun ε hε ↦ ?_
      let ε' : ℝ := min ε δ
      have hε' : 0 < ε' := lt_min hε hδ
      choose 𝒰 h𝒰_fin h𝒰_cov h𝒰_diam using fun i : Fin (m + 1) ↦
        exists_finite_openCover_coverDiam_lt (X := X i) hε'
      have hscale_le : avgWeightedScalePressure T τ a Set.univ ε f ≤
          avgLocalWeightedPressure (T 0) τ a 𝒰 Set.univ f :=
        (avgWeightedScalePressure_anti_radius T τ a Set.univ (min_le_left ε δ) f).trans
          (avgWeightedScalePressure_le_avgLocalWeightedPressure_of_coverDiam_lt hTower a
            h𝒰_diam Set.univ f)
      have hosc_le : coverOscillation (tailCoverJoin τ 𝒰 0) f ≤ η / 3 :=
        coverOscillation_tailCoverJoin_le_of_coverDiam_lt hTower
          ((h𝒰_diam 0).trans_le (min_le_right ε δ)) (by positivity)
          fun x y hxy ↦ (Real.dist_eq (f x) (f y) ▸ (hf_uc hxy).le)
      obtain ⟨μ, hμ_prob, hμ_mp, hμ_erg, hμ_upper⟩ :=
        local_weighted_variational_upper T τ hTower ha 𝒰 h𝒰_fin h𝒰_cov f
      have h3osc : ((∑ i : Fin (m + 1),
            a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) +
            3 * coverOscillation (tailCoverJoin τ 𝒰 0) f + ∫ x, f x ∂μ : ℝ) : EReal) ≤
          ((∑ i : Fin (m + 1),
            a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) : ℝ) : EReal) +
            ((∫ x, f x ∂μ : ℝ) : EReal) + (η : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      have hcov_le_ks :
          ((∑ i : Fin (m + 1),
            a i * romagnoliOpenCoverEntropy (T 0) μ (tailCoverJoin τ 𝒰 i) : ℝ) : EReal) ≤
          ∑ i : Fin (m + 1), ((ENNReal.ofReal (a i) *
            kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) := by
        rw [← iSup_weighted_romagnoliOpenCoverEntropy_tailCoverJoin_eq hTower hμ_mp ha]
        exact le_iSup₂_of_le 𝒰
          (fun i ↦ ⟨h𝒰_fin i, fun _ hU ↦ (h𝒰_cov i).isOpen hU, (h𝒰_cov i).isSetCover⟩) le_rfl
      have hks_le_S :
          (∑ i : Fin (m + 1),
            ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) +
            ((∫ x, f x ∂μ : ℝ) : EReal)) ≤ (R : EReal) := by
        rw [← hS]
        exact le_iSup₂_of_le μ hμ_prob (le_iSup_of_le hμ_erg le_rfl)
      refine hscale_le.trans (hμ_upper.trans (h3osc.trans ?_))
      rw [EReal.coe_add]
      exact add_le_add_left ((add_le_add_left hcov_le_ks _).trans hks_le_S) (η : EReal)
  · refine iSup₂_le fun μ _ ↦ iSup_le fun hμ_erg ↦
      measure_entropy_add_integral_le_weightedPressure hTower ha f μ hμ_erg.toMeasurePreserving

/-- **Corollary 4.13 (Variational Principle for Weighted Topological Pressure, Feng–Huang Theorem
1.4)**: for any factor tower $(X_i, T_i)_{i=0}^m$ of nonempty compact metric dynamical systems,
valid weights $\mathbf{a} = (a_0, \dots, a_m)$, and continuous potential $f \in C(X_0, \mathbb{R})$,
$$P^{\mathbf{a}}(T_0, X_0, f) = \sup_{\mu \in M(X_0, T_0)}
  \Bigl(\sum_{i=0}^m a_i h_{\tau_i\mu}(T_i) + \int_{X_0} f\,d\mu\Bigr).$$ -/
theorem weighted_variational_principle {m : ℕ} {X : Fin (m + 1) → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [Nonempty (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (f : C(X 0, ℝ)) :
    weightedPressure T τ a Set.univ f =
      ⨆ (μ : Measure (X 0)) (_ : IsProbabilityMeasure μ) (_ : MeasurePreserving (T 0) μ μ),
        (∑ i : Fin (m + 1),
          ((ENNReal.ofReal (a i) * kolmogorovSinaiEntropy (T i) (μ.map (τ i)) : ℝ≥0∞) : EReal) +
        ((∫ x, f x ∂μ : ℝ) : EReal)) := by
  refine le_antisymm ?_ (iSup_measure_entropy_add_integral_le_weightedPressure hTower ha f)
  rw [weightedPressure_eq_iSup_ergodic hTower ha f]
  exact iSup₂_mono fun μ hprob ↦ iSup_le fun herg ↦ le_iSup_of_le herg.toMeasurePreserving le_rfl

/-! ### Section 4: Concrete Two-Factor Bernoulli Shift Factor-Tower Witness -/

/-- Two-point compact metric alphabet `{0, 1} ⊂ ℝ` for the concrete Bernoulli shift factor tower. -/
abbrev bernoulliAlphabet : Type := ↥({(0 : ℝ), 1} : Set ℝ)

instance instCompactSpaceBernoulliAlphabet : CompactSpace bernoulliAlphabet :=
  isCompact_iff_compactSpace.mp ((Set.finite_singleton (1 : ℝ)).insert 0).isCompact

/-- State space of the `i`-th system (`i : Fin 2`) in a two-factor Bernoulli shift tower:
`ℕ → bernoulliAlphabet × bernoulliAlphabet` at level `0` and `ℕ → bernoulliAlphabet` at level `1`.
-/
abbrev bernoulliTowerSpace (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => ℕ → bernoulliAlphabet × bernoulliAlphabet
  | ⟨_ + 1, _⟩ => ℕ → bernoulliAlphabet

/-- Nonemptiness of each factor space of the two-factor Bernoulli shift tower. -/
instance instNonemptyBernoulliTowerSpace (i : Fin 2) : Nonempty (bernoulliTowerSpace i) :=
  match i with
  | ⟨0, _⟩ => ⟨fun _ ↦ (⟨0, Or.inl rfl⟩, ⟨0, Or.inl rfl⟩)⟩
  | ⟨_ + 1, _⟩ => ⟨fun _ ↦ ⟨0, Or.inl rfl⟩⟩

/-- Product metric on each factor space of the two-factor Bernoulli shift tower. -/
noncomputable instance instMetricSpaceBernoulliTowerSpace (i : Fin 2) :
    MetricSpace (bernoulliTowerSpace i) :=
  match i with
  | ⟨0, _⟩ => PiCountable.metricSpace
  | ⟨_ + 1, _⟩ => PiCountable.metricSpace

/-- Compactness of each factor space of the two-factor Bernoulli shift tower. -/
instance instCompactSpaceBernoulliTowerSpace (i : Fin 2) :
    CompactSpace (bernoulliTowerSpace i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨_ + 1, _⟩ => inferInstance

/-- Product Borel measurable space on each factor space of the two-factor Bernoulli shift tower. -/
instance instMeasurableSpaceBernoulliTowerSpace (i : Fin 2) :
    MeasurableSpace (bernoulliTowerSpace i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨_ + 1, _⟩ => inferInstance

/-- Borel compatibility of the product measurable space on `bernoulliTowerSpace i`. -/
instance instBorelSpaceBernoulliTowerSpace (i : Fin 2) :
    BorelSpace (bernoulliTowerSpace i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨_ + 1, _⟩ => inferInstance

/-- One-sided shift maps on the two-factor Bernoulli shift tower. -/
def bernoulliTowerMap : ∀ i : Fin 2, bernoulliTowerSpace i → bernoulliTowerSpace i
  | ⟨0, _⟩ => fun ω n ↦ ω (n + 1)
  | ⟨_ + 1, _⟩ => fun ω n ↦ ω (n + 1)

/-- Factor maps `τ i : bernoulliTowerSpace 0 → bernoulliTowerSpace i` projecting onto the first
coordinate at level `1`. -/
def bernoulliTowerFactor : ∀ i : Fin 2, bernoulliTowerSpace 0 → bernoulliTowerSpace i
  | ⟨0, _⟩ => id
  | ⟨_ + 1, _⟩ => fun ω n ↦ (ω n).1

/-- Valid weight vector `(1/2, 1/2)` for the two-factor Bernoulli shift tower. -/
noncomputable def bernoulliTowerWeights : Fin 2 → ℝ :=
  ![1 / 2, 1 / 2]

/-- Continuous potential `ω ↦ ((ω 0).1 : ℝ)` on `bernoulliTowerSpace 0`. -/
def bernoulliTowerPotential : C(bernoulliTowerSpace 0, ℝ) where
  toFun ω := ((ω 0).1 : ℝ)
  continuous_toFun := continuous_subtype_val.comp (continuous_fst.comp (continuous_apply 0))

/-- The two-factor Bernoulli shift tower satisfies `IsFactorTower`. -/
theorem isFactorTower_bernoulliTower :
    IsFactorTower bernoulliTowerMap bernoulliTowerFactor := by
  refine IsFactorTower.of_stepFactors (fun i ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    (fun r hr ↦ ?_) (fun r hr ↦ ?_) rfl (fun r hr ↦ ?_)
  · rcases i with ⟨_ | k, hi⟩
    · exact continuous_pi fun n ↦ continuous_apply (n + 1)
    · exact continuous_pi fun n ↦ continuous_apply (n + 1)
  · have hr0 : r = 0 := by omega
    subst hr0; exact fun ω n ↦ (ω n).1
  · have hr0 : r = 0 := by omega
    subst hr0; exact continuous_pi fun n ↦ continuous_fst.comp (continuous_apply n)
  · have hr0 : r = 0 := by omega
    subst hr0; intro η; exact ⟨fun n ↦ (η n, ⟨0, Or.inl rfl⟩), rfl⟩
  · have hr0 : r = 0 := by omega
    subst hr0; intro _; rfl
  · have hr0 : r = 0 := by omega
    subst hr0; rfl

/-- The weight vector `(1/2, 1/2)` satisfies `IsValidWeights`. -/
theorem isValidWeights_bernoulliTowerWeights :
    IsValidWeights bernoulliTowerWeights := by
  rw [isValidWeights_iff]
  refine ⟨by norm_num [bernoulliTowerWeights], fun i ↦ ?_⟩
  fin_cases i <;> norm_num [bernoulliTowerWeights]

/-- Concrete non-vacuity verification: the factor map `bernoulliTowerFactor 1` is non-injective,
and `weighted_variational_principle` applies directly to the two-factor Bernoulli shift tower with
`weightedPressure ≥ 1`. -/
theorem bernoulliTower_nonInjective_and_weightedPressure_ge_one :
    ¬ Function.Injective (bernoulliTowerFactor 1) ∧
      (1 : EReal) ≤ weightedPressure bernoulliTowerMap bernoulliTowerFactor bernoulliTowerWeights
        Set.univ bernoulliTowerPotential := by
  let pt0 : bernoulliAlphabet := ⟨0, Or.inl rfl⟩
  let pt1 : bernoulliAlphabet := ⟨1, Or.inr rfl⟩
  refine ⟨fun hinj ↦ ?_, ?_⟩
  · have h := congrFun (hinj (a₁ := fun _ ↦ (pt0, pt0)) (a₂ := fun _ ↦ (pt0, pt1)) rfl) 0
    exact zero_ne_one (congrArg (fun p ↦ (p.2 : ℝ)) h)
  · refine le_of_le_of_eq ?_ (weighted_variational_principle isFactorTower_bernoulliTower
      isValidWeights_bernoulliTowerWeights bernoulliTowerPotential).symm
    let ω₀ : bernoulliTowerSpace 0 := fun _ ↦ (pt1, pt1)
    let μ₀ : Measure (bernoulliTowerSpace 0) := Measure.dirac ω₀
    have hprob : IsProbabilityMeasure μ₀ := inferInstance
    have hT0_meas : Measurable (bernoulliTowerMap 0) :=
      (isFactorTower_bernoulliTower.continuous_map 0).measurable
    have hmp : MeasurePreserving (bernoulliTowerMap 0) μ₀ μ₀ :=
      ⟨hT0_meas, Measure.ext fun s hs ↦ by
        rw [Measure.map_apply hT0_meas hs, Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hT0_meas hs)]
        rfl⟩
    have hint : ∫ ω, bernoulliTowerPotential ω ∂μ₀ = 1 := by
      rw [integral_dirac]; rfl
    refine le_iSup₂_of_le μ₀ hprob (le_iSup_of_le hmp ?_)
    rw [hint, EReal.coe_one]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ EReal.coe_ennreal_nonneg _)

end Papers.arxiv_2307_08021
