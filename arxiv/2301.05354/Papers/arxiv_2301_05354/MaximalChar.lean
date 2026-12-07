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
import Papers.arxiv_2301_05354.LawOfLargeNumbers
import Papers.arxiv_2301_05354.ProductSpace

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Characterization of Maximal Distributions via Independent Copies

This module formalizes Proposition 2.12 (Eq. (9), `main.tex:282-320`), Corollary 2.13
(`main.tex:322-324`), and the extension of the maximal distribution formula (Eq. (5),
`main.tex:152, 257`) to continuous test functions from Xinpeng Li, Yue Liu, and Jiaquan Lu,
*Maximum Likelihood Estimation for Maximal Distribution under Sublinear Expectation*
(`arXiv:2301.05354v1`), proved entirely under standard Lean axioms.

## Main results

* `Papers.arxiv_2301_05354.IsMaximal1D.apply_continuous_of_linearGrowth`,
  `Papers.arxiv_2301_05354.IsMaximal1D.apply_continuous_of_bdd`,
  `Papers.arxiv_2301_05354.IsMaximal1D.apply_continuous_of_ui`,
  `Papers.arxiv_2301_05354.IsMaximal1D.apply_continuous_of_upperExp`,
  `Papers.arxiv_2301_05354.IsMaximal1D.apply_continuous_of_credal`: for a 1D maximal random
  variable `X ≍_d M_{[μ_lo, μ_hi]}`, Eq. (5) extends from Lipschitz functions to bounded
  continuous functions (`main.tex:152`), continuous functions of linear growth, uniformly
  integrable continuous compositions, and all continuous functions `φ` with `φ ∘ X ∈ 𝓗` under any
  Eq. (2) upper-expectation or credal representation (`main.tex:257`).
* `Papers.arxiv_2301_05354.identicallyDistributed_pair_of_indep`: two independent pairs with
  matching marginals have the same joint distribution on `C_Lip(ℝ × ℝ)`.
* `Papers.arxiv_2301_05354.IsIndependentSeq.isIndependentVec_block`,
  `Papers.arxiv_2301_05354.IsIIDSeq.identicallyDistributedVec_shift`: block independence and
  shift invariance of i.i.d. sequences under sublinear expectations.
* `Papers.arxiv_2301_05354.isMaximal1D_imp_linComb_identicallyDistributed`,
  `Papers.arxiv_2301_05354.isMaximal1D_of_add_copy_identicallyDistributed`: forward and
  converse directions of Proposition 2.12 and Corollary 2.13.
* `Papers.arxiv_2301_05354.proposition_2_12`,
  `Papers.arxiv_2301_05354.proposition_2_12_explicit`: Proposition 2.12.
* `Papers.arxiv_2301_05354.corollary_2_13`,
  `Papers.arxiv_2301_05354.corollary_2_13_explicit`: Corollary 2.13.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2301_05354

/-! ### 1. Continuous-test extension for 1D maximal distributions (`main.tex:257`) -/

section ContinuousExtension

/-- Every polynomial is globally Lipschitz when precomposed with clamping onto `[a, b]`. -/
private theorem isLipFun_polynomial_comp_clamp (p : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b) :
    IsLipFun (fun x : ℝ ↦ p.eval (Max.max a (Min.min b x))) := by
  have hderiv_cont : Continuous (fun t : ℝ ↦ ‖p.derivative.eval t‖) :=
    p.derivative.continuous.norm
  obtain ⟨t_star, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    hderiv_cont.continuousOn
  set K : ℝ≥0 := ⟨‖p.derivative.eval t_star‖, norm_nonneg _⟩
  have hlip_on : LipschitzOnWith K (fun t : ℝ ↦ p.eval t) (Set.Icc a b) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
      (fun t _ ↦ (p.hasDerivAt t).hasDerivWithinAt) (fun t ht ↦ ?_)
    change ‖p.derivative.eval t‖₊ ≤ K
    exact_mod_cast hmax ht
  refine isLipFun_iff.mpr ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hclamp : ∀ z : ℝ, Max.max a (Min.min b z) ∈ Set.Icc a b := fun z ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have h1 := hlip_on.dist_le_mul _ (hclamp x) _ (hclamp y)
  have h2 := (lipschitzWith_clamp a b).dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)

/-- For a 1D maximal random variable `X ≍_d M_{[μ_lo, μ_hi]}`, Eq. (5) extends from Lipschitz
test functions to every continuous function `φ : ℝ → ℝ` of at most linear growth with
`φ ∘ X ∈ 𝓗`. -/
theorem IsMaximal1D.apply_continuous_of_linearGrowth {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {μ_lo μ_hi : ℝ} {X : Ω → ℝ}
    (hX_mem : X ∈ 𝓗) (hX : IsMaximal1D E μ_lo μ_hi X) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_lg : ∃ A B : ℝ, ∀ x : ℝ, |φ x| ≤ A + B * |x|)
    (hφX_mem : (fun ω ↦ φ (X ω)) ∈ 𝓗) :
    E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi) := by
  have hμ : μ_lo ≤ μ_hi := (isMaximal1D_iff.mp hX).1
  obtain ⟨A, B, hAB⟩ := hφ_lg
  set A' : ℝ := Max.max A 0
  set B' : ℝ := Max.max B 0
  have hA' : 0 ≤ A' := le_max_right A 0
  have hB' : 0 ≤ B' := le_max_right B 0
  have hAB' : ∀ x : ℝ, |φ x| ≤ A' + B' * |x| := fun x ↦ by
    have h1 := hAB x
    have h2 : B * |x| ≤ B' * |x| := mul_le_mul_of_nonneg_right (le_max_left B 0) (abs_nonneg x)
    linarith [le_max_left A 0]
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hμ) hφ_cont.abs.continuousOn
  set M₀ : ℝ := |φ t₀|
  have hM₀_nn : 0 ≤ M₀ := abs_nonneg _
  have hφ_Icc : ∀ t ∈ Set.Icc μ_lo μ_hi, |φ t| ≤ M₀ := fun t ht ↦ ht₀ ht
  set m_μ : ℝ := Max.max |μ_lo| |μ_hi|
  have hm_μ_nn : 0 ≤ m_μ := (abs_nonneg μ_lo).trans (le_max_left _ _)
  have hIcc_abs : ∀ t ∈ Set.Icc μ_lo μ_hi, |t| ≤ m_μ := fun t ht ↦ by
    rw [abs_le]
    exact ⟨by linarith [neg_le_abs μ_lo, le_max_left |μ_lo| |μ_hi|, ht.1],
      by linarith [le_abs_self μ_hi, le_max_right |μ_lo| |μ_hi|, ht.2]⟩
  have hd_zero : E (fun ω ↦ intervalDist μ_lo μ_hi (X ω)) = 0 := by
    rw [(isMaximal1D_iff.mp hX).2 _ (intervalDist_isLipFun μ_lo μ_hi)]
    refine le_antisymm ?_ ?_
    · refine csSup_le ((Set.nonempty_Icc.mpr hμ).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [(intervalDist_eq_zero_iff μ_lo μ_hi t).mpr ht]
    · exact le_csSup (isCompact_Icc.image (intervalDist_isLipFun μ_lo μ_hi).continuous).bddAbove
        ⟨μ_lo, ⟨le_rfl, hμ⟩, (intervalDist_eq_zero_iff μ_lo μ_hi μ_lo).mpr ⟨le_rfl, hμ⟩⟩
  have hsub_le : ∀ ε > 0, |E (fun ω ↦ φ (X ω)) - sSup (φ '' Set.Icc μ_lo μ_hi)| ≤ 3 * ε := by
    intro ε hε
    have hunif : UniformContinuousOn φ (Set.Icc (μ_lo - 1) (μ_hi + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hunif ε hε
    set δ : ℝ := Min.min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn μ_lo μ_hi φ hφ_cont.continuousOn ε hε
    let ψ : ℝ → ℝ := fun x ↦ p.eval (Max.max μ_lo (Min.min μ_hi x))
    have hψ_lip : IsLipFun ψ := isLipFun_polynomial_comp_clamp p hμ
    have hψ_bdd : ∀ x : ℝ, |ψ x| ≤ M₀ + ε := fun x ↦ by
      set t : ℝ := Max.max μ_lo (Min.min μ_hi x)
      have ht : t ∈ Set.Icc μ_lo μ_hi := ⟨le_max_left _ _, max_le hμ (min_le_left _ _)⟩
      have h1 : |p.eval t - φ t| < ε := by
        simpa [Real.dist_eq, abs_sub_comm] using hp t ht
      calc |p.eval t| = |(p.eval t - φ t) + φ t| := by ring_nf
        _ ≤ |p.eval t - φ t| + |φ t| := abs_add_le _ _
        _ ≤ ε + M₀ := add_le_add h1.le (hφ_Icc t ht)
        _ = M₀ + ε := add_comm _ _
    set C₀ : ℝ := A' + B' * m_μ + M₀ + ε
    have hC₀_nn : 0 ≤ C₀ := by positivity
    set C : ℝ := C₀ / δ + B'
    have hC_nn : 0 ≤ C := by positivity
    have hdist_xt_eq : ∀ x : ℝ, |x - Max.max μ_lo (Min.min μ_hi x)| = intervalDist μ_lo μ_hi x := by
      intro x
      rw [intervalDist_apply]
      by_cases h1 : x < μ_lo
      · have hmin : Min.min μ_hi x = x := min_eq_right (h1.le.trans hμ)
        have hmax : Max.max μ_lo x = μ_lo := max_eq_left h1.le
        rw [hmin, hmax, abs_of_neg (by linarith),
          max_eq_left (by linarith : (0 : ℝ) ≤ μ_lo - x),
          max_eq_right (by linarith : x - μ_hi ≤ μ_lo - x)]
        ring
      · push Not at h1
        by_cases h2 : μ_hi < x
        · have hmin : Min.min μ_hi x = μ_hi := min_eq_left h2.le
          have hmax : Max.max μ_lo μ_hi = μ_hi := max_eq_right hμ
          rw [hmin, hmax, abs_of_pos (by linarith),
            max_eq_right (by linarith : μ_lo - x ≤ 0),
            max_eq_left (by linarith : (0 : ℝ) ≤ x - μ_hi)]
        · push Not at h2
          have hmin : Min.min μ_hi x = x := min_eq_right h2
          have hmax : Max.max μ_lo x = x := max_eq_right h1
          rw [hmin, hmax, sub_self, abs_zero,
            max_eq_right (by linarith : μ_lo - x ≤ 0),
            max_eq_right (by linarith : x - μ_hi ≤ 0)]
    have hpt : ∀ x : ℝ, |φ x - ψ x| ≤ 2 * ε + C * intervalDist μ_lo μ_hi x := fun x ↦ by
      set t : ℝ := Max.max μ_lo (Min.min μ_hi x)
      have ht_Icc : t ∈ Set.Icc μ_lo μ_hi := ⟨le_max_left _ _, max_le hμ (min_le_left _ _)⟩
      have hdist_xt : |x - t| = intervalDist μ_lo μ_hi x := hdist_xt_eq x
      by_cases hdx : intervalDist μ_lo μ_hi x < δ
      · have hx_big : x ∈ Set.Icc (μ_lo - 1) (μ_hi + 1) := by
          have hle1 : |x - t| ≤ 1 := (hdist_xt.le.trans hdx.le).trans (min_le_right _ _)
          rw [abs_le] at hle1
          exact ⟨by linarith [ht_Icc.1], by linarith [ht_Icc.2]⟩
        have ht_big : t ∈ Set.Icc (μ_lo - 1) (μ_hi + 1) :=
          ⟨by linarith [ht_Icc.1], by linarith [ht_Icc.2]⟩
        have hφ_close : |φ x - φ t| < ε := by
          have hdt : dist x t < δ₀ := by
            rw [Real.dist_eq, hdist_xt]
            exact hdx.trans_le (min_le_left _ _)
          simpa [Real.dist_eq] using hδ₀_spec x hx_big t ht_big hdt
        have hψ_close : |φ t - ψ x| < ε := by
          rw [abs_sub_comm]
          exact hp t ht_Icc
        have htri : |φ x - ψ x| ≤ |φ x - φ t| + |φ t - ψ x| := by
          calc |φ x - ψ x| = |(φ x - φ t) + (φ t - ψ x)| := by ring_nf
            _ ≤ |φ x - φ t| + |φ t - ψ x| := abs_add_le _ _
        have hCdist_nn : 0 ≤ C * intervalDist μ_lo μ_hi x :=
          mul_nonneg hC_nn (intervalDist_nonneg _ _ _)
        linarith
      · push Not at hdx
        have hx_abs : |x| ≤ m_μ + intervalDist μ_lo μ_hi x := by
          calc |x| = |(x - t) + t| := by ring_nf
            _ ≤ |x - t| + |t| := abs_add_le _ _
            _ ≤ intervalDist μ_lo μ_hi x + m_μ := add_le_add hdist_xt.le (hIcc_abs t ht_Icc)
            _ = m_μ + intervalDist μ_lo μ_hi x := add_comm _ _
        have h1 : |φ x - ψ x| ≤ C₀ + B' * intervalDist μ_lo μ_hi x := by
          calc |φ x - ψ x| ≤ |φ x| + |ψ x| := abs_sub _ _
            _ ≤ (A' + B' * |x|) + (M₀ + ε) := add_le_add (hAB' x) (hψ_bdd x)
            _ ≤ (A' + B' * (m_μ + intervalDist μ_lo μ_hi x)) + (M₀ + ε) := by
                gcongr
            _ = C₀ + B' * intervalDist μ_lo μ_hi x := by dsimp only [C₀]; ring
        have h2 : C₀ ≤ (C₀ / δ) * intervalDist μ_lo μ_hi x := by
          have hmul : (C₀ / δ) * δ = C₀ := div_mul_cancel₀ _ hδ_pos.ne'
          calc C₀ = (C₀ / δ) * δ := hmul.symm
            _ ≤ (C₀ / δ) * intervalDist μ_lo μ_hi x := mul_le_mul_of_nonneg_left hdx (by positivity)
        have hC_eq : C * intervalDist μ_lo μ_hi x =
            (C₀ / δ) * intervalDist μ_lo μ_hi x + B' * intervalDist μ_lo μ_hi x := by
          dsimp only [C]; ring
        linarith
    have hψX_mem : (fun ω ↦ ψ (X ω)) ∈ 𝓗 := hE.isLipClosed.comp_one hX_mem hψ_lip
    have hdX_mem : (fun ω ↦ intervalDist μ_lo μ_hi (X ω)) ∈ 𝓗 :=
      hE.isLipClosed.comp_one hX_mem (intervalDist_isLipFun μ_lo μ_hi)
    have hrhs_mem : (fun ω ↦ 2 * ε + C * intervalDist μ_lo μ_hi (X ω)) ∈ 𝓗 :=
      𝓗.add_mem (hE.isLipClosed.const_mem (2 * ε)) (𝓗.smul_mem C hdX_mem)
    have hE_diff : |E (fun ω ↦ φ (X ω)) - E (fun ω ↦ ψ (X ω))| ≤ 2 * ε := by
      have h1 := hE.abs_sub_le hφX_mem hψX_mem
      have h2 := hE.mono (hE.isLipClosed.abs_mem (𝓗.sub_mem hφX_mem hψX_mem)) hrhs_mem
        fun ω ↦ hpt (X ω)
      have h3 : E (fun ω ↦ 2 * ε + C * intervalDist μ_lo μ_hi (X ω)) = 2 * ε := by
        have hsmul : (fun ω ↦ 2 * ε + C * intervalDist μ_lo μ_hi (X ω)) =
            fun ω ↦ (C • fun ω' ↦ intervalDist μ_lo μ_hi (X ω')) ω + 2 * ε := by
          ext ω; simp [add_comm]
        rw [hsmul, hE.map_add_const (𝓗.smul_mem C hdX_mem)]
        change E (fun ω ↦ C * intervalDist μ_lo μ_hi (X ω)) + 2 * ε = 2 * ε
        rw [hE.map_smul_of_nonneg hC_nn hdX_mem, hd_zero, mul_zero, zero_add]
      exact h1.trans (h2.trans h3.le)
    have hEψ : E (fun ω ↦ ψ (X ω)) = sSup (ψ '' Set.Icc μ_lo μ_hi) :=
      (isMaximal1D_iff.mp hX).2 ψ hψ_lip
    have hsup_diff : |sSup (ψ '' Set.Icc μ_lo μ_hi) - sSup (φ '' Set.Icc μ_lo μ_hi)| ≤ ε := by
      have hbdd_φ : BddAbove (φ '' Set.Icc μ_lo μ_hi) := (isCompact_Icc.image hφ_cont).bddAbove
      have hbdd_ψ : BddAbove (ψ '' Set.Icc μ_lo μ_hi) :=
        (isCompact_Icc.image hψ_lip.continuous).bddAbove
      have hne : (Set.Icc μ_lo μ_hi).Nonempty := Set.nonempty_Icc.mpr hμ
      have hψ_on : ∀ t ∈ Set.Icc μ_lo μ_hi, |ψ t - φ t| ≤ ε := fun t ht ↦ by
        have hclamp : Max.max μ_lo (Min.min μ_hi t) = t := by
          rw [min_eq_right ht.2, max_eq_right ht.1]
        simpa [ψ, hclamp] using (hp t ht).le
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hle : sSup (φ '' Set.Icc μ_lo μ_hi) ≤ sSup (ψ '' Set.Icc μ_lo μ_hi) + ε := by
          refine csSup_le (hne.image φ) ?_
          rintro _ ⟨t, ht, rfl⟩
          have h1 := (abs_le.mp (hψ_on t ht)).1
          have h2 : ψ t ≤ sSup (ψ '' Set.Icc μ_lo μ_hi) := le_csSup hbdd_ψ ⟨t, ht, rfl⟩
          linarith
        linarith
      · have hle : sSup (ψ '' Set.Icc μ_lo μ_hi) ≤ sSup (φ '' Set.Icc μ_lo μ_hi) + ε := by
          refine csSup_le (hne.image ψ) ?_
          rintro _ ⟨t, ht, rfl⟩
          have h1 := (abs_le.mp (hψ_on t ht)).2
          have h2 : φ t ≤ sSup (φ '' Set.Icc μ_lo μ_hi) := le_csSup hbdd_φ ⟨t, ht, rfl⟩
          linarith
        linarith
    calc |E (fun ω ↦ φ (X ω)) - sSup (φ '' Set.Icc μ_lo μ_hi)|
        = |(E (fun ω ↦ φ (X ω)) - E (fun ω ↦ ψ (X ω))) +
            (sSup (ψ '' Set.Icc μ_lo μ_hi) - sSup (φ '' Set.Icc μ_lo μ_hi))| := by
          rw [hEψ]; ring_nf
      _ ≤ |E (fun ω ↦ φ (X ω)) - E (fun ω ↦ ψ (X ω))| +
            |sSup (ψ '' Set.Icc μ_lo μ_hi) - sSup (φ '' Set.Icc μ_lo μ_hi)| := abs_add_le _ _
      _ ≤ 2 * ε + ε := add_le_add hE_diff hsup_diff
      _ = 3 * ε := by ring
  by_contra hne
  have hpos : 0 < |E (fun ω ↦ φ (X ω)) - sSup (φ '' Set.Icc μ_lo μ_hi)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlt := hsub_le (|E (fun ω ↦ φ (X ω)) - sSup (φ '' Set.Icc μ_lo μ_hi)| / 4) (by positivity)
  linarith

/-- For a 1D maximal random variable `X ≍_d M_{[μ_lo, μ_hi]}`, Eq. (5) extends from Lipschitz
test functions to every bounded continuous function `φ : ℝ → ℝ` (`φ ∈ C_b(ℝ)`, `main.tex:152`)
with `φ ∘ X ∈ 𝓗`. -/
theorem IsMaximal1D.apply_continuous_of_bdd {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {μ_lo μ_hi : ℝ} {X : Ω → ℝ}
    (hX_mem : X ∈ 𝓗) (hX : IsMaximal1D E μ_lo μ_hi X) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M)
    (hφX_mem : (fun ω ↦ φ (X ω)) ∈ 𝓗) :
    E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi) :=
  let ⟨M, hM⟩ := hφ_bdd
  hX.apply_continuous_of_linearGrowth hE hX_mem hφ_cont ⟨M, 0, fun x ↦ by simpa using hM x⟩
    hφX_mem

/-- For a 1D maximal random variable `X ≍_d M_{[μ_lo, μ_hi]}` in any sublinear expectation space
`(Ω, 𝓗, E)` (without credal representation or growth bounds), Eq. (5) extends to every continuous
function `φ : ℝ → ℝ` whenever `φ ∘ X ∈ 𝓗` is uniformly integrable under `E` (`main.tex:257`). -/
theorem IsMaximal1D.apply_continuous_of_ui {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {μ_lo μ_hi : ℝ} {X : Ω → ℝ}
    (hX_mem : X ∈ 𝓗) (hX : IsMaximal1D E μ_lo μ_hi X) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφX_mem : (fun ω ↦ φ (X ω)) ∈ 𝓗)
    (hui : IsUniformlyIntegrable E (fun ω ↦ φ (X ω))) :
    E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi) := by
  have hμ : μ_lo ≤ μ_hi := (isMaximal1D_iff.mp hX).1
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hμ) hφ_cont.abs.continuousOn
  set M₀ : ℝ := |φ t₀|
  have hM₀_nn : 0 ≤ M₀ := abs_nonneg _
  have hle_zero : |E (fun ω ↦ φ (X ω)) - sSup (φ '' Set.Icc μ_lo μ_hi)| ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (isUniformlyIntegrable_iff.mp hui) ?_
    filter_upwards [Filter.eventually_ge_atTop M₀] with R hR
    have hR_nn : 0 ≤ R := hM₀_nn.trans hR
    let φR : ℝ → ℝ := fun t ↦ Max.max (-R) (Min.min R (φ t))
    have hφR_cont : Continuous φR :=
      continuous_const.max (continuous_const.min hφ_cont)
    have hφR_bdd : ∃ M : ℝ, ∀ t : ℝ, |φR t| ≤ M :=
      ⟨R, fun t ↦ abs_le.mpr ⟨le_max_left (-R) _, max_le (by linarith) (min_le_left R _)⟩⟩
    have hφRX_mem : (fun ω ↦ φR (X ω)) ∈ 𝓗 :=
      hE.isLipClosed.clamp_mem (-R) R hφX_mem
    have hE_φR : E (fun ω ↦ φR (X ω)) = sSup (φR '' Set.Icc μ_lo μ_hi) :=
      hX.apply_continuous_of_bdd hE hX_mem hφR_cont hφR_bdd hφRX_mem
    have himg : φR '' Set.Icc μ_lo μ_hi = φ '' Set.Icc μ_lo μ_hi := by
      refine Set.image_congr fun t ht ↦ ?_
      have hle : |φ t| ≤ R := (ht₀ ht).trans hR
      have habs := abs_le.mp hle
      dsimp only [φR]
      rw [min_eq_right habs.2, max_eq_right habs.1]
    rw [himg] at hE_φR
    have hdiff_eq : (fun ω ↦ |φ (X ω) - φR (X ω)|) =
        fun ω ↦ Max.max (|φ (X ω)| - R) 0 := by
      ext ω
      dsimp only [φR]
      by_cases h1 : φ (X ω) < -R
      · rw [min_eq_right (by linarith), max_eq_left h1.le, abs_of_neg (by linarith),
          abs_of_neg (by linarith), max_eq_left (by linarith)]; ring
      · push Not at h1
        by_cases h2 : R < φ (X ω)
        · rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_pos (by linarith),
            abs_of_pos (by linarith), max_eq_left (by linarith)]
        · push Not at h2
          rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero,
            max_eq_right (by linarith [abs_le.mpr ⟨h1, h2⟩])]
    rw [← hE_φR, ← hdiff_eq]
    exact hE.abs_sub_le hφX_mem hφRX_mem
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle_zero (abs_nonneg _)))

/-- For a 1D maximal random variable `X ≍_d M_{[μ_lo, μ_hi]}` on a sublinear expectation space
`(Ω, 𝓗, E)` admitting an upper-expectation representation `E[f] = sup_{P ∈ Pset} E_P[f]` (Eq. (2),
`main.tex:180-183`), Eq. (5) extends to every continuous function `φ : ℝ → ℝ` (without any
boundedness, growth, topology, or compactness hypothesis) whenever `φ ∘ X ∈ 𝓗` (`main.tex:257`). -/
theorem IsMaximal1D.apply_continuous_of_upperExp {Ω : Type*} [MeasurableSpace Ω]
    {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ} {Pset : Set (Measure Ω)}
    (hE : SublinearExpSpace 𝓗 E) (hPset_ne : Pset.Nonempty)
    (hPset_prob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (hrep : ∀ f ∈ 𝓗, (∀ P ∈ Pset, Integrable f P) ∧ E f = upperExpectation Pset f)
    {μ_lo μ_hi : ℝ} {X : Ω → ℝ} (hX_mem : X ∈ 𝓗) (hX : IsMaximal1D E μ_lo μ_hi X)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφX_mem : (fun ω ↦ φ (X ω)) ∈ 𝓗) :
    E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi) := by
  have hμ : μ_lo ≤ μ_hi := (isMaximal1D_iff.mp hX).1
  have hne : (Set.Icc μ_lo μ_hi).Nonempty := Set.nonempty_Icc.mpr hμ
  have hbdd_φ : BddAbove (φ '' Set.Icc μ_lo μ_hi) := (isCompact_Icc.image hφ_cont).bddAbove
  let g_lip : ℝ → ℝ := fun t ↦ Min.min (intervalDist μ_lo μ_hi t) 1
  have hg_lip : IsLipFun g_lip := (intervalDist_isLipFun μ_lo μ_hi).min (isLipFun_const 1)
  have hg_mem : (fun ω ↦ g_lip (X ω)) ∈ 𝓗 := hE.isLipClosed.comp_one hX_mem hg_lip
  have hg_zero : E (fun ω ↦ g_lip (X ω)) = 0 := by
    rw [(isMaximal1D_iff.mp hX).2 g_lip hg_lip]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only [g_lip]
      rw [(intervalDist_eq_zero_iff μ_lo μ_hi t).mpr ht]
      norm_num
    · have h0 : g_lip μ_lo = 0 := by
        dsimp only [g_lip]
        rw [(intervalDist_eq_zero_iff μ_lo μ_hi μ_lo).mpr ⟨le_rfl, hμ⟩]
        norm_num
      rw [← h0]
      exact le_csSup (isCompact_Icc.image hg_lip.continuous).bddAbove ⟨μ_lo, ⟨le_rfl, hμ⟩, rfl⟩
  have hX_ae_Icc : ∀ P ∈ Pset, ∀ᵐ ω ∂P, X ω ∈ Set.Icc μ_lo μ_hi := by
    intro P hP
    have : IsProbabilityMeasure P := hPset_prob P hP
    have hg_int : Integrable (fun ω ↦ g_lip (X ω)) P := (hrep _ hg_mem).1 P hP
    have hg_nonneg : ∀ ω, 0 ≤ g_lip (X ω) := fun ω ↦
      le_min (intervalDist_nonneg _ _ _) zero_le_one
    have hbdd_g : BddAbove ((fun μ : Measure Ω ↦ ∫ ω, g_lip (X ω) ∂μ) '' Pset) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := hPset_prob Q hQ
      have h1 : ∫ ω, g_lip (X ω) ∂Q ≤ ∫ _ω, (1 : ℝ) ∂Q :=
        integral_mono ((hrep _ hg_mem).1 Q hQ) (integrable_const _) fun ω ↦ min_le_right _ _
      simpa using h1
    have hP_le : ∫ ω, g_lip (X ω) ∂P ≤ 0 := by
      rw [← hg_zero, (hrep _ hg_mem).2, upperExpectation_apply]
      exact le_csSup hbdd_g ⟨P, hP, rfl⟩
    have hP_eq : ∫ ω, g_lip (X ω) ∂P = 0 :=
      le_antisymm hP_le (integral_nonneg hg_nonneg)
    have hae := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hP_eq
    filter_upwards [hae] with ω hω
    change g_lip (X ω) = 0 at hω
    rw [← intervalDist_eq_zero_iff]
    by_contra hne0
    have hd_pos : 0 < intervalDist μ_lo μ_hi (X ω) :=
      lt_of_le_of_ne (intervalDist_nonneg _ _ _) (Ne.symm hne0)
    have hmin_pos : 0 < g_lip (X ω) := lt_min hd_pos zero_lt_one
    linarith
  have hP_upper : ∀ P ∈ Pset, ∫ ω, φ (X ω) ∂P ≤ sSup (φ '' Set.Icc μ_lo μ_hi) := by
    intro P hP
    have : IsProbabilityMeasure P := hPset_prob P hP
    have hae : ∀ᵐ ω ∂P, φ (X ω) ≤ sSup (φ '' Set.Icc μ_lo μ_hi) := by
      filter_upwards [hX_ae_Icc P hP] with ω hω
      exact le_csSup hbdd_φ ⟨X ω, hω, rfl⟩
    have h1 := integral_mono_ae ((hrep _ hφX_mem).1 P hP) (integrable_const _) hae
    simpa using h1
  have hupper : E (fun ω ↦ φ (X ω)) ≤ sSup (φ '' Set.Icc μ_lo μ_hi) := by
    rw [(hrep _ hφX_mem).2, upperExpectation_apply]
    refine csSup_le (hPset_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact hP_upper P hP
  have hlower : sSup (φ '' Set.Icc μ_lo μ_hi) ≤ E (fun ω ↦ φ (X ω)) := by
    have hbdd_φX : BddAbove ((fun μ : Measure Ω ↦ ∫ ω, φ (X ω) ∂μ) '' Pset) := by
      refine ⟨sSup (φ '' Set.Icc μ_lo μ_hi), ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      exact hP_upper P hP
    have hε_bound : ∀ ε > 0, sSup (φ '' Set.Icc μ_lo μ_hi) ≤ E (fun ω ↦ φ (X ω)) + 3 * ε := by
      intro ε hε
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn μ_lo μ_hi φ hφ_cont.continuousOn ε hε
      let ψ : ℝ → ℝ := fun x ↦ p.eval (Max.max μ_lo (Min.min μ_hi x))
      have hψ_lip : IsLipFun ψ := isLipFun_polynomial_comp_clamp p hμ
      have hψ_mem : (fun ω ↦ ψ (X ω)) ∈ 𝓗 := hE.isLipClosed.comp_one hX_mem hψ_lip
      have hEψ : E (fun ω ↦ ψ (X ω)) = sSup (ψ '' Set.Icc μ_lo μ_hi) :=
        (isMaximal1D_iff.mp hX).2 ψ hψ_lip
      have hbdd_ψ : BddAbove (ψ '' Set.Icc μ_lo μ_hi) :=
        (isCompact_Icc.image hψ_lip.continuous).bddAbove
      have hbdd_ψX : BddAbove ((fun μ : Measure Ω ↦ ∫ ω, ψ (X ω) ∂μ) '' Pset) := by
        refine ⟨sSup (ψ '' Set.Icc μ_lo μ_hi), ?_⟩
        rintro _ ⟨P, hP, rfl⟩
        have : IsProbabilityMeasure P := hPset_prob P hP
        have hae : ∀ᵐ ω ∂P, ψ (X ω) ≤ sSup (ψ '' Set.Icc μ_lo μ_hi) := by
          filter_upwards [hX_ae_Icc P hP] with ω hω
          exact le_csSup hbdd_ψ ⟨X ω, hω, rfl⟩
        have h1 := integral_mono_ae ((hrep _ hψ_mem).1 P hP) (integrable_const _) hae
        simpa using h1
      have hlt_sup : E (fun ω ↦ ψ (X ω)) - ε <
          sSup ((fun μ : Measure Ω ↦ ∫ ω, ψ (X ω) ∂μ) '' Pset) := by
        rw [← upperExpectation_apply, ← (hrep _ hψ_mem).2]; linarith
      obtain ⟨_, ⟨P₁, hP₁, rfl⟩, hP₁_gt⟩ :=
        (lt_csSup_iff hbdd_ψX (hPset_ne.image _)).mp hlt_sup
      have : IsProbabilityMeasure P₁ := hPset_prob P₁ hP₁
      have hae_le : ∀ᵐ ω ∂P₁, ψ (X ω) ≤ φ (X ω) + ε := by
        filter_upwards [hX_ae_Icc P₁ hP₁] with ω hω
        have hclamp : Max.max μ_lo (Min.min μ_hi (X ω)) = X ω := by
          rw [min_eq_right hω.2, max_eq_right hω.1]
        have hp_lt := hp (X ω) hω
        have hsub := (abs_lt.mp hp_lt).2
        dsimp only [ψ]; rw [hclamp]; linarith
      have hint_le : ∫ ω, ψ (X ω) ∂P₁ ≤ ∫ ω, φ (X ω) ∂P₁ + ε := by
        have h1 := integral_mono_ae ((hrep _ hψ_mem).1 P₁ hP₁)
          (((hrep _ hφX_mem).1 P₁ hP₁).add (integrable_const ε)) hae_le
        simpa [integral_add ((hrep _ hφX_mem).1 P₁ hP₁) (integrable_const ε)] using h1
      have hP₁_le_E : ∫ ω, φ (X ω) ∂P₁ ≤ E (fun ω ↦ φ (X ω)) := by
        rw [(hrep _ hφX_mem).2, upperExpectation_apply]
        exact le_csSup hbdd_φX ⟨P₁, hP₁, rfl⟩
      have hsup_le : sSup (φ '' Set.Icc μ_lo μ_hi) ≤ sSup (ψ '' Set.Icc μ_lo μ_hi) + ε := by
        refine csSup_le (hne.image φ) ?_
        rintro _ ⟨t, ht, rfl⟩
        have hclamp : Max.max μ_lo (Min.min μ_hi t) = t := by
          rw [min_eq_right ht.2, max_eq_right ht.1]
        have hp_lt := hp t ht
        have h1 : φ t ≤ ψ t + ε := by dsimp only [ψ]; rw [hclamp]; linarith [(abs_lt.mp hp_lt).1]
        linarith [le_csSup hbdd_ψ ⟨t, ht, rfl⟩]
      linarith
    by_contra hlt
    push Not at hlt
    have hε := hε_bound ((sSup (φ '' Set.Icc μ_lo μ_hi) - E (fun ω ↦ φ (X ω))) / 4) (by linarith)
    linarith
  exact le_antisymm hupper hlower

/-- For a 1D maximal random variable `X ≍_d M_{[μ_lo, μ_hi]}` on a credally represented sublinear
expectation space `(Ω, 𝓗, E)`, Eq. (5) extends to every continuous function `φ : ℝ → ℝ` (without
any boundedness or growth hypothesis on `φ`) whenever `φ ∘ X ∈ 𝓗` (`main.tex:257`). -/
theorem IsMaximal1D.apply_continuous_of_credal {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} (hE : SublinearExpSpace 𝓗 E)
    (hrep : CredalRepresented 𝓗 E ℳ) {μ_lo μ_hi : ℝ} {X : Ω → ℝ}
    (hX_mem : X ∈ 𝓗) (hX : IsMaximal1D E μ_lo μ_hi X) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφX_mem : (fun ω ↦ φ (X ω)) ∈ 𝓗) :
    E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi) := by
  rw [credalRepresented_def] at hrep
  obtain ⟨hℳ_ne, _, hrep_eq⟩ := hrep
  refine hX.apply_continuous_of_upperExp (Pset := ProbabilityMeasure.toMeasure '' ℳ)
    hE (hℳ_ne.image _) ?_ ?_ hX_mem hφ_cont hφX_mem
  · rintro _ ⟨P, _, rfl⟩; exact P.prop
  · intro f hf
    refine ⟨?_, (hrep_eq f hf).2.2⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (hrep_eq f hf).1 P hP

end ContinuousExtension

/-! ### 2. Independent-pair invariance and block independence of i.i.d. sequences -/

section BlockIndependence

/-- Inner expectation slice `x ↦ E[φ(x, Y)]` is Lipschitz whenever `φ : ℝ × ℝ → ℝ` is Lipschitz. -/
private theorem isLipFun_inner_slice_1D {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {Y : Ω → ℝ} (hY : Y ∈ 𝓗)
    {φ : ℝ × ℝ → ℝ} (hφ : IsLipFun φ) :
    IsLipFun (fun x : ℝ ↦ E (fun ω ↦ φ (x, Y ω))) := by
  obtain ⟨K, hK⟩ := isLipFun_iff.mp hφ
  refine isLipFun_iff.mpr ⟨K, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  have hslice : ∀ x : ℝ, (fun ω ↦ φ (x, Y ω)) ∈ 𝓗 := fun x ↦
    hE.isLipClosed.comp_one hY (isLipFun_iff.mpr ⟨K, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simpa [Prod.dist_eq] using hK.dist_le_mul (x, y₁) (x, y₂)⟩)
  rw [Real.dist_eq]
  refine (hE.abs_sub_le (hslice x₁) (hslice x₂)).trans
    (hE.le_const (hE.isLipClosed.abs_mem (𝓗.sub_mem (hslice x₁) (hslice x₂))) fun ω ↦ ?_)
  simpa [Real.dist_eq, Prod.dist_eq] using hK.dist_le_mul (x₁, Y ω) (x₂, Y ω)

/-- Two independent pairs `(X, Xbar)` and `(Y, Ybar)` with matching 1D marginals have the same
joint distribution on `C_Lip(ℝ × ℝ)`. -/
theorem identicallyDistributed_pair_of_indep {Ω₁ Ω₂ : Type*}
    {𝓗₂ : Submodule ℝ (Ω₂ → ℝ)}
    {E₁ : (Ω₁ → ℝ) → ℝ} {E₂ : (Ω₂ → ℝ) → ℝ}
    (hE₂ : SublinearExpSpace 𝓗₂ E₂)
    {X Xbar : Ω₁ → ℝ} {Y Ybar : Ω₂ → ℝ} (hYbar : Ybar ∈ 𝓗₂)
    (hInd₁ : IsIndependent1D E₁ X Xbar) (hInd₂ : IsIndependent1D E₂ Y Ybar)
    (hXY : IdenticallyDistributed E₁ X E₂ Y)
    (hXbarYbar : IdenticallyDistributed E₁ Xbar E₂ Ybar)
    {φ : ℝ × ℝ → ℝ} (hφ : IsLipFun φ) :
    E₁ (fun ω ↦ φ (X ω, Xbar ω)) = E₂ (fun ω ↦ φ (Y ω, Ybar ω)) := by
  rw [isIndependent1D_iff.mp hInd₁ φ hφ, isIndependent1D_iff.mp hInd₂ φ hφ]
  have hinner : ∀ x : ℝ, E₁ (fun ω ↦ φ (x, Xbar ω)) = E₂ (fun ω ↦ φ (x, Ybar ω)) := fun x ↦ by
    obtain ⟨K, hK⟩ := isLipFun_iff.mp hφ
    have hslice : IsLipFun (fun y : ℝ ↦ φ (x, y)) :=
      isLipFun_iff.mpr ⟨K, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        simpa [Prod.dist_eq] using hK.dist_le_mul (x, y₁) (x, y₂)⟩
    exact identicallyDistributed_iff.mp hXbarYbar _ hslice
  simp_rw [hinner]
  exact identicallyDistributed_iff.mp hXY _ (isLipFun_inner_slice_1D hE₂ hYbar hφ)

/-- Splitting a `(Fin (m + r) → ℝ) × (Fin 1 → ℝ)` argument into `(Fin m → ℝ) × (Fin (r + 1) → ℝ)`
is 1-Lipschitz. -/
private theorem lipschitzWith_split_snoc (m r : ℕ) :
    LipschitzWith 1 (fun p : (Fin (m + r) → ℝ) × (Fin 1 → ℝ) ↦
      ((fun i : Fin m ↦ p.1 ⟨i.1, by omega⟩),
       Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin r ↦ p.1 ⟨m + j.1, by omega⟩) (p.2 0))) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
    intro i
    exact (dist_le_pi_dist p.1 q.1 ⟨i.1, by omega⟩).trans (le_max_left _ _)
  · rw [dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Fin.snoc_last]
      exact (dist_le_pi_dist p.2 q.2 0).trans (le_max_right _ _)
    · simp only [Fin.snoc_castSucc]
      exact (dist_le_pi_dist p.1 q.1 ⟨m + k.1, by omega⟩).trans (le_max_left _ _)

/-- Pairing `(Fin m → ℝ) × (Fin r → ℝ)` into `Fin (m + r) → ℝ` is 1-Lipschitz. -/
private theorem lipschitzWith_join_blocks (m r : ℕ) :
    LipschitzWith 1 (fun p : (Fin m → ℝ) × (Fin r → ℝ) ↦
      fun k : Fin (m + r) ↦
        if h : k.1 < m then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - m, by omega⟩) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
  intro k
  by_cases h : k.1 < m
  · simp only [h, ↓reduceDIte]
    exact (dist_le_pi_dist p.1 q.1 ⟨k.1, h⟩).trans (le_max_left _ _)
  · simp only [h, ↓reduceDIte]
    exact (dist_le_pi_dist p.2 q.2 ⟨k.1 - m, by omega⟩).trans (le_max_right _ _)

/-- For an independent sequence `Y`, `Y (m + r)` is independent of the shifted block
`(Y m, ..., Y (m + r - 1))`. -/
private theorem isIndependentVec_shifted_last {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {Y : ℕ → Ω → ℝ}
    (hInd : IsIndependentSeq E Y) (m r : ℕ) :
    IsIndependentVec E (fun j : Fin r ↦ Y (m + j.1)) (fun _ : Fin 1 ↦ Y (m + r)) := by
  by_cases hmr : m + r = 0
  · have hm : m = 0 := by omega
    have hr : r = 0 := by omega
    subst hm; subst hr
    refine isIndependentVec_iff.mpr fun φ _ ↦ ?_
    have heq : ∀ ω : Ω, (fun j : Fin 0 ↦ Y (0 + j.1) ω) = Fin.elim0 := fun _ ↦
      funext fun j ↦ j.elim0
    simp_rw [heq]
    exact (hE.map_const _).symm
  · refine isIndependentVec_iff.mpr fun φ hφ ↦ ?_
    have hmap : LipschitzWith 1 (fun p : (Fin (m + r) → ℝ) × (Fin 1 → ℝ) ↦
        ((fun j : Fin r ↦ p.1 ⟨m + j.1, by omega⟩), p.2)) := by
      refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
      rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq, max_le_iff]
      refine ⟨?_, le_max_right _ _⟩
      rw [dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
      intro j
      exact (dist_le_pi_dist p.1 q.1 ⟨m + j.1, by omega⟩).trans (le_max_left _ _)
    have hstep := (isIndependentVec_iff.mp ((isIndependentSeq_iff.mp hInd) (m + r) (by omega)))
      (fun p ↦ φ ((fun j : Fin r ↦ p.1 ⟨m + j.1, by omega⟩), p.2)) (hφ.comp hmap)
    exact hstep

/-- **Block independence**: for any independent sequence `Y` on `(Ω, 𝓗, E)`, the block
`(Y m, ..., Y (m + r - 1))` is independent of the prefix `(Y 0, ..., Y (m - 1))`. -/
theorem IsIndependentSeq.isIndependentVec_block {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Y k ∈ 𝓗) (hInd : IsIndependentSeq E Y) (m : ℕ) :
    ∀ r : ℕ, IsIndependentVec E (fun i : Fin m ↦ Y i.1) (fun j : Fin r ↦ Y (m + j.1)) := by
  intro r
  induction r with
  | zero =>
    refine isIndependentVec_iff.mpr fun φ _ ↦ ?_
    have heq : ∀ ω : Ω, (fun j : Fin 0 ↦ Y (m + j.1) ω) = Fin.elim0 := fun _ ↦
      funext fun j ↦ j.elim0
    simp_rw [heq]
    have hinner : ∀ ω : Ω, E (fun _ ↦ φ (fun i : Fin m ↦ Y i.1 ω, Fin.elim0)) =
        φ (fun i : Fin m ↦ Y i.1 ω, Fin.elim0) := fun ω ↦ hE.map_const _
    simp_rw [hinner]
  | succ r ih =>
    refine isIndependentVec_iff.mpr fun φ hφ ↦ ?_
    let ψ : (Fin (m + r) → ℝ) × (Fin 1 → ℝ) → ℝ := fun p ↦
      φ ((fun i : Fin m ↦ p.1 ⟨i.1, by omega⟩),
        Fin.snoc (fun j : Fin r ↦ p.1 ⟨m + j.1, by omega⟩) (p.2 0))
    have hψ : IsLipFun ψ := hφ.comp (lipschitzWith_split_snoc m r)
    have hsnoc_eq : ∀ ω : Ω,
        (fun j : Fin (r + 1) ↦ Y (m + j.1) ω) =
          Fin.snoc (fun j : Fin r ↦ Y (m + j.1) ω) (Y (m + r) ω) := fun ω ↦ by
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp
      · simp
    have hstep1 : E (fun ω ↦ φ (fun i : Fin m ↦ Y i.1 ω, fun j : Fin (r + 1) ↦ Y (m + j.1) ω)) =
        E (fun ω ↦ E (fun ω' ↦ φ (fun i : Fin m ↦ Y i.1 ω,
          Fin.snoc (fun j : Fin r ↦ Y (m + j.1) ω) (Y (m + r) ω')))) := by
      by_cases hmr : m + r = 0
      · have hm : m = 0 := by omega
        have hr : r = 0 := by omega
        subst hm; subst hr
        have h0 : ∀ ω : Ω, (fun i : Fin 0 ↦ Y i.1 ω) = Fin.elim0 := fun _ ↦
          funext fun i ↦ i.elim0
        have h1 : ∀ ω : Ω, (fun j : Fin 1 ↦ Y (0 + j.1) ω) =
            Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 (Y 0 ω) := fun ω ↦ by
          ext j; fin_cases j
          change Y 0 ω = Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 (Y 0 ω) (Fin.last 0)
          exact (Fin.snoc_last (α := fun _ ↦ ℝ) (Y 0 ω) Fin.elim0).symm
        simp_rw [h0, h1]
        exact (hE.map_const _).symm
      · have h := (isIndependentVec_iff.mp ((isIndependentSeq_iff.mp hInd) (m + r) (by omega)))
          ψ hψ
        simpa only [ψ, hsnoc_eq] using h
    let g : (Fin m → ℝ) × (Fin r → ℝ) → ℝ := fun p ↦
      E (fun ω' ↦ φ (p.1, Fin.snoc (α := fun _ ↦ ℝ) p.2 (Y (m + r) ω')))
    have hg : IsLipFun g := by
      have hslice := isLipFun_inner_slice hE (Y := fun _ : Fin 1 ↦ Y (m + r))
        (fun _ ↦ hY (m + r)) hψ
      have hcomp : g = fun p ↦
          E (fun ω' ↦ ψ ((fun k : Fin (m + r) ↦
            if h : k.1 < m then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - m, by omega⟩),
            fun _ : Fin 1 ↦ Y (m + r) ω')) := by
        ext ⟨u, v⟩
        dsimp only [g]
        congr 1; ext ω'; dsimp only [ψ]; congr 1
        refine Prod.ext ?_ ?_
        · dsimp only; ext i; simp [i.2]
        · dsimp only; congr 1; ext j
          have hnot : ¬ m + j.1 < m := by omega
          simp [hnot]
      rw [hcomp]
      exact hslice.comp (lipschitzWith_join_blocks m r)
    have hstep2 : E (fun ω ↦ g (fun i : Fin m ↦ Y i.1 ω, fun j : Fin r ↦ Y (m + j.1) ω)) =
        E (fun ω ↦ E (fun ω'' ↦ g (fun i : Fin m ↦ Y i.1 ω, fun j : Fin r ↦ Y (m + j.1) ω''))) :=
      (isIndependentVec_iff.mp ih) g hg
    have hstep3 : ∀ x : Fin m → ℝ,
        E (fun ω'' ↦ g (x, fun j : Fin r ↦ Y (m + j.1) ω'')) =
          E (fun ω'' ↦ φ (x, fun j : Fin (r + 1) ↦ Y (m + j.1) ω'')) := fun x ↦ by
      let χ : (Fin r → ℝ) × (Fin 1 → ℝ) → ℝ :=
        fun p ↦ φ (x, Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0))
      have hχ : IsLipFun χ := by
        have hmap : LipschitzWith 1 (fun p : (Fin r → ℝ) × (Fin 1 → ℝ) ↦
            (x, Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0))) := by
          refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
          rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq, dist_self, max_le_iff]
          refine ⟨le_max_of_le_left dist_nonneg, ?_⟩
          rw [dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
          intro j
          refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · simp only [Fin.snoc_last]; exact (dist_le_pi_dist p.2 q.2 0).trans (le_max_right _ _)
          · simp only [Fin.snoc_castSucc]
            exact (dist_le_pi_dist p.1 q.1 k).trans (le_max_left _ _)
        exact hφ.comp hmap
      have h := (isIndependentVec_iff.mp (isIndependentVec_shifted_last hE hInd m r)) χ hχ
      simpa only [g, χ, hsnoc_eq] using h.symm
    calc E (fun ω ↦ φ (fun i : Fin m ↦ Y i.1 ω, fun j : Fin (r + 1) ↦ Y (m + j.1) ω))
        = E (fun ω ↦ g (fun i : Fin m ↦ Y i.1 ω, fun j : Fin r ↦ Y (m + j.1) ω)) := hstep1
      _ = E (fun ω ↦ E (fun ω'' ↦ g (fun i : Fin m ↦ Y i.1 ω, fun j : Fin r ↦ Y (m + j.1) ω''))) :=
          hstep2
      _ = E (fun ω ↦ E (fun ω'' ↦ φ (fun i : Fin m ↦ Y i.1 ω,
            fun j : Fin (r + 1) ↦ Y (m + j.1) ω''))) := by
          simp_rw [hstep3]

/-- **Shift invariance of finite blocks** in an i.i.d. sequence under sublinear expectations. -/
theorem IsIIDSeq.identicallyDistributedVec_shift {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Y k ∈ 𝓗) (hiid : IsIIDSeq E Y) (m : ℕ) :
    ∀ r : ℕ,
      IdenticallyDistributedVec E (fun j : Fin r ↦ Y (m + j.1)) E (fun j : Fin r ↦ Y j.1) := by
  obtain ⟨hInd, hid⟩ := isIIDSeq_iff.mp hiid
  intro r
  induction r with
  | zero =>
    refine identicallyDistributedVec_iff.mpr fun φ _ ↦ ?_
    rw [sublinearDist_apply, sublinearDist_apply]
    have heq : ∀ ω : Ω, (fun j : Fin 0 ↦ Y (m + j.1) ω) = (fun j : Fin 0 ↦ Y j.1 ω) := fun _ ↦
      funext fun j ↦ j.elim0
    simp_rw [heq]
  | succ r ih =>
    refine identicallyDistributedVec_iff.mpr fun φ hφ ↦ ?_
    rw [sublinearDist_apply, sublinearDist_apply]
    let χ : (Fin r → ℝ) × (Fin 1 → ℝ) → ℝ := fun p ↦ φ (Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0))
    have hχ : IsLipFun χ := by
      have hmap : LipschitzWith 1 (fun p : (Fin r → ℝ) × (Fin 1 → ℝ) ↦
          Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0)) := by
        refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
        rw [NNReal.coe_one, one_mul, Prod.dist_eq, dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
        intro j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [Fin.snoc_last]; exact (dist_le_pi_dist p.2 q.2 0).trans (le_max_right _ _)
        · simp only [Fin.snoc_castSucc]; exact (dist_le_pi_dist p.1 q.1 k).trans (le_max_left _ _)
      exact hφ.comp hmap
    have hsnoc_m : ∀ ω : Ω,
        (fun j : Fin (r + 1) ↦ Y (m + j.1) ω) =
          Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin r ↦ Y (m + j.1) ω) (Y (m + r) ω) := fun ω ↦ by
      ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
    have hsnoc_0 : ∀ ω : Ω,
        (fun j : Fin (r + 1) ↦ Y j.1 ω) =
          Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin r ↦ Y j.1 ω) (Y r ω) := fun ω ↦ by
      ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
    have hlhs : E (fun ω ↦ φ (fun j : Fin (r + 1) ↦ Y (m + j.1) ω)) =
        E (fun ω ↦ E (fun ω' ↦ χ (fun j : Fin r ↦ Y (m + j.1) ω, fun _ ↦ Y (m + r) ω'))) := by
      simpa only [χ, hsnoc_m] using
        (isIndependentVec_iff.mp (isIndependentVec_shifted_last hE hInd m r)) χ hχ
    have hrhs : E (fun ω ↦ φ (fun j : Fin (r + 1) ↦ Y j.1 ω)) =
        E (fun ω ↦ E (fun ω' ↦ χ (fun j : Fin r ↦ Y j.1 ω, fun _ ↦ Y r ω'))) := by
      simpa only [χ, hsnoc_0, zero_add] using
        (isIndependentVec_iff.mp (isIndependentVec_shifted_last hE hInd 0 r)) χ hχ
    have hinner : ∀ u : Fin r → ℝ,
        E (fun ω' ↦ χ (u, fun _ ↦ Y (m + r) ω')) = E (fun ω' ↦ χ (u, fun _ ↦ Y r ω')) := fun u ↦ by
      have hlip_y : IsLipFun (fun y : ℝ ↦ χ (u, fun _ : Fin 1 ↦ y)) := by
        have hmap : LipschitzWith 1 (fun y : ℝ ↦ (u, fun _ : Fin 1 ↦ y)) := by
          refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
          rw [NNReal.coe_one, one_mul, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
            dist_pi_le_iff dist_nonneg]
          intro _; exact le_rfl
        exact hχ.comp hmap
      exact (identicallyDistributed_iff.mp (hid (m + r)) _ hlip_y).trans
        (identicallyDistributed_iff.mp (hid r) _ hlip_y).symm
    have hslice_lip : IsLipFun (fun u : Fin r → ℝ ↦ E (fun ω' ↦ χ (u, fun _ ↦ Y r ω'))) :=
      isLipFun_inner_slice hE (Y := fun _ : Fin 1 ↦ Y r) (fun _ ↦ hY r) hχ
    rw [hlhs, hrhs]
    simp_rw [hinner]
    have hih := identicallyDistributedVec_iff.mp ih _ hslice_lip
    rwa [sublinearDist_apply, sublinearDist_apply] at hih

/-- Dyadic-average stability: if `Y` is an i.i.d. sequence with `Y 0 + Y 1 ≍_d 2 * Y 0`, then
for every `k : ℕ`, the dyadic sample mean `(∑_{i < 2^k} Y_i) / 2^k` has the same distribution
as `Y 0`. -/
theorem IsIIDSeq.dyadic_avg_identicallyDistributed {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, Y k ∈ 𝓗) (hiid : IsIIDSeq E Y)
    (hadd : IdenticallyDistributed E (fun ω ↦ Y 0 ω + Y 1 ω) E (fun ω ↦ 2 * Y 0 ω)) :
    ∀ k : ℕ,
      IdenticallyDistributed E
        (fun ω ↦ (∑ i ∈ Finset.range (2 ^ k), Y i ω) / ((2 ^ k : ℕ) : ℝ)) E (Y 0) := by
  intro k
  induction k with
  | zero =>
    have heq : (fun ω ↦ (∑ i ∈ Finset.range (2 ^ 0), Y i ω) / ((2 ^ 0 : ℕ) : ℝ)) = Y 0 := by
      ext ω; simp
    rw [heq]
    exact IdenticallyDistributed.refl E (Y 0)
  | succ k ih =>
    set m : ℕ := 2 ^ k
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let A : Ω → ℝ := fun ω ↦ (∑ i ∈ Finset.range m, Y i ω) / (m : ℝ)
    let B : Ω → ℝ := fun ω ↦ (∑ j ∈ Finset.range m, Y (m + j) ω) / (m : ℝ)
    have hsplit : (fun ω ↦ (∑ i ∈ Finset.range (2 ^ (k + 1)), Y i ω) /
        ((2 ^ (k + 1) : ℕ) : ℝ)) = fun ω ↦ (A ω + B ω) / 2 := by
      ext ω
      have hpow : 2 ^ (k + 1) = m + m := by simp [m, pow_succ, mul_two]
      rw [hpow, Finset.sum_range_add]
      push_cast
      dsimp only [A, B]
      field_simp [hm_pos.ne']
      ring
    rw [hsplit]
    let avg : (Fin m → ℝ) → ℝ := fun v ↦ (∑ i : Fin m, v i) / (m : ℝ)
    have havg_lip : IsLipFun avg := by
      have h := (isLipFun_sum (Finset.univ : Finset (Fin m)) fun i _ ↦ isLipFun_coord i).smul
        (1 / (m : ℝ))
      convert h using 1
      ext v
      simp [avg, div_eq_inv_mul]
    have hA_eq : A = fun ω ↦ avg (fun i : Fin m ↦ Y i.1 ω) := by
      ext ω
      dsimp only [A, avg]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ Y i ω) m]
    have hB_eq : B = fun ω ↦ avg (fun j : Fin m ↦ Y (m + j.1) ω) := by
      ext ω
      dsimp only [B, avg]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ Y (m + j) ω) m]
    have hAB_ind : IsIndependent1D E A B := by
      refine isIndependent1D_iff.mpr fun φ hφ ↦ ?_
      rw [hA_eq, hB_eq]
      obtain ⟨L, hL⟩ := isLipFun_iff.mp havg_lip
      have hmap : LipschitzWith L (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ (avg p.1, avg p.2)) := by
        refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
        rw [Prod.dist_eq, Prod.dist_eq, max_le_iff]
        exact ⟨(hL.dist_le_mul p.1 q.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
          L.coe_nonneg), (hL.dist_le_mul p.2 q.2).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) L.coe_nonneg)⟩
      exact (isIndependentVec_iff.mp ((isIIDSeq_iff.mp hiid).1.isIndependentVec_block hE hY m m))
        (fun p ↦ φ (avg p.1, avg p.2)) (hφ.comp hmap)
    have hB_id_A : IdenticallyDistributed E B E A := by
      refine identicallyDistributed_iff.mpr fun φ hφ ↦ ?_
      rw [hB_eq, hA_eq]
      have h := (identicallyDistributedVec_iff.mp (hiid.identicallyDistributedVec_shift hE hY m m))
        (fun v ↦ φ (avg v)) (hφ.comp (isLipFun_iff.mp havg_lip).choose_spec)
      rwa [sublinearDist_apply, sublinearDist_apply] at h
    have hY01_ind : IsIndependent1D E (Y 0) (Y 1) := by
      have hvec := (isIndependentSeq_iff.mp (isIIDSeq_iff.mp hiid).1) 1 le_rfl
      have h0 : (fun i : Fin 1 ↦ Y i.1) = fun _ : Fin 1 ↦ Y 0 := by
        ext i ω; simp [Fin.eq_zero i]
      rw [h0] at hvec
      refine isIndependent1D_iff.mpr fun φ hφ ↦ ?_
      have hmap : LipschitzWith 1 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0, p.2 0)) := by
        refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
        rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
        exact ⟨(dist_le_pi_dist p.1 q.1 0).trans (le_max_left _ _),
          (dist_le_pi_dist p.2 q.2 0).trans (le_max_right _ _)⟩
      exact (isIndependentVec_iff.mp hvec) (fun p ↦ φ (p.1 0, p.2 0)) (hφ.comp hmap)
    have hB_id_Y1 : IdenticallyDistributed E B E (Y 1) :=
      (hB_id_A.trans ih).trans ((isIIDSeq_iff.mp hiid).2 1).symm
    refine identicallyDistributed_iff.mpr fun φ hφ ↦ ?_
    let ψ : ℝ × ℝ → ℝ := fun p ↦ φ ((p.1 + p.2) / 2)
    have hψ : IsLipFun ψ := by
      have hhalf : IsLipFun (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) := by
        have hfst : IsLipFun (Prod.fst : ℝ × ℝ → ℝ) :=
          isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
        have hsnd : IsLipFun (Prod.snd : ℝ × ℝ → ℝ) :=
          isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
        simpa [div_eq_inv_mul] using (hfst.add hsnd).smul (1 / 2)
      exact hφ.comp (isLipFun_iff.mp hhalf).choose_spec
    have hpair := identicallyDistributed_pair_of_indep hE (hY 1) hAB_ind hY01_ind ih hB_id_Y1 hψ
    have hhalf_lip : IsLipFun (fun t : ℝ ↦ φ (t / 2)) := by
      have hdiv : IsLipFun (fun t : ℝ ↦ t / 2) := by
        simpa [div_eq_inv_mul] using isLipFun_id.smul (1 / 2)
      exact hφ.comp (isLipFun_iff.mp hdiv).choose_spec
    have hstep := identicallyDistributed_iff.mp hadd _ hhalf_lip
    have hsimp : (fun ω ↦ φ (2 * Y 0 ω / 2)) = fun ω ↦ φ (Y 0 ω) := by
      ext ω; congr 1; ring
    rw [hsimp] at hstep
    exact hpair.trans hstep

end BlockIndependence

/-! ### 3. Proposition 2.12 and Corollary 2.13 -/

section MaximalCharacterization

/-- If `X ≍_d M_{[μ_lo, μ_hi]}` and `Xbar` is an independent copy of `X`, then
`a * X + b * Xbar ≍_d (a + b) * X` for all `a, b ≥ 0`. -/
theorem isMaximal1D_imp_linComb_identicallyDistributed {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {μ_lo μ_hi : ℝ} {X Xbar : Ω → ℝ}
    (hXbar : Xbar ∈ 𝓗) (hmax : IsMaximal1D E μ_lo μ_hi X)
    (hInd : IsIndependent1D E X Xbar) (hId : IdenticallyDistributed E Xbar E X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IdenticallyDistributed E (fun ω ↦ a * X ω + b * Xbar ω) E (fun ω ↦ (a + b) * X ω) := by
  have hμ : μ_lo ≤ μ_hi := (isMaximal1D_iff.mp hmax).1
  have hmax_bar : IsMaximal1D E μ_lo μ_hi Xbar :=
    isMaximal1D_iff.mpr ⟨hμ, fun φ hφ ↦
      (identicallyDistributed_iff.mp hId φ hφ).trans ((isMaximal1D_iff.mp hmax).2 φ hφ)⟩
  refine identicallyDistributed_iff.mpr fun φ hφ ↦ ?_
  let ψ : ℝ × ℝ → ℝ := fun p ↦ φ (a * p.1 + b * p.2)
  have hψ : IsLipFun ψ := by
    have hlin : IsLipFun (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) := by
      have hfst : IsLipFun (Prod.fst : ℝ × ℝ → ℝ) :=
        isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
      have hsnd : IsLipFun (Prod.snd : ℝ × ℝ → ℝ) :=
        isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
      exact (hfst.smul a).add (hsnd.smul b)
    exact hφ.comp (isLipFun_iff.mp hlin).choose_spec
  have hinner_eq : ∀ x : ℝ,
      E (fun ω' ↦ ψ (x, Xbar ω')) = sSup ((fun y : ℝ ↦ φ (a * x + b * y)) '' Set.Icc μ_lo μ_hi) :=
    fun x ↦ by
      have hlip_y : IsLipFun (fun y : ℝ ↦ φ (a * x + b * y)) := by
        have hlin : IsLipFun (fun y : ℝ ↦ a * x + b * y) :=
          (isLipFun_const (a * x)).add (isLipFun_id.smul b)
        exact hφ.comp (isLipFun_iff.mp hlin).choose_spec
      exact (isMaximal1D_iff.mp hmax_bar).2 _ hlip_y
  have hslice_lip : IsLipFun (fun x : ℝ ↦ E (fun ω' ↦ ψ (x, Xbar ω'))) :=
    isLipFun_inner_slice_1D hE hXbar hψ
  have hrhs_lip : IsLipFun (fun x : ℝ ↦ φ ((a + b) * x)) :=
    hφ.comp (isLipFun_iff.mp (isLipFun_id.smul (a + b))).choose_spec
  rw [show (fun ω ↦ φ (a * X ω + b * Xbar ω)) = fun ω ↦ ψ (X ω, Xbar ω) from rfl,
    isIndependent1D_iff.mp hInd ψ hψ, (isMaximal1D_iff.mp hmax).2 _ hslice_lip,
    (isMaximal1D_iff.mp hmax).2 _ hrhs_lip]
  simp_rw [hinner_eq]
  have hne : (Set.Icc μ_lo μ_hi).Nonempty := Set.nonempty_Icc.mpr hμ
  have hbdd_rhs : BddAbove ((fun μ : ℝ ↦ φ ((a + b) * μ)) '' Set.Icc μ_lo μ_hi) :=
    (isCompact_Icc.image hrhs_lip.continuous).bddAbove
  have hbdd_lhs : BddAbove ((fun x : ℝ ↦
      sSup ((fun y : ℝ ↦ φ (a * x + b * y)) '' Set.Icc μ_lo μ_hi)) '' Set.Icc μ_lo μ_hi) := by
    have hcont : Continuous (fun x : ℝ ↦
        sSup ((fun y : ℝ ↦ φ (a * x + b * y)) '' Set.Icc μ_lo μ_hi)) := by
      have heq : (fun x : ℝ ↦ sSup ((fun y : ℝ ↦ φ (a * x + b * y)) '' Set.Icc μ_lo μ_hi)) =
          fun x : ℝ ↦ E (fun ω' ↦ ψ (x, Xbar ω')) := by
        ext x; exact (hinner_eq x).symm
      rw [heq]; exact hslice_lip.continuous
    exact (isCompact_Icc.image hcont).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      refine le_csSup hbdd_rhs ⟨μ_lo, ⟨le_rfl, hμ⟩, ?_⟩
      simp [ha0, hb0]
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
      set μ : ℝ := (a * x + b * y) / (a + b)
      have hμ_mem : μ ∈ Set.Icc μ_lo μ_hi := by
        constructor
        · rw [le_div_iff₀ hab_pos]
          nlinarith [hx.1, hy.1]
        · rw [div_le_iff₀ hab_pos]
          nlinarith [hx.2, hy.2]
      refine le_csSup hbdd_rhs ⟨μ, hμ_mem, ?_⟩
      dsimp only [μ]
      rw [mul_div_cancel₀ _ hab_pos.ne']
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨μ, hμ_mem, rfl⟩
    have hbdd_y : BddAbove ((fun y : ℝ ↦ φ (a * μ + b * y)) '' Set.Icc μ_lo μ_hi) :=
      (isCompact_Icc.image (hφ.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).bddAbove
    have h1 : φ ((a + b) * μ) ≤
        sSup ((fun y : ℝ ↦ φ (a * μ + b * y)) '' Set.Icc μ_lo μ_hi) := by
      refine le_csSup hbdd_y ⟨μ, hμ_mem, ?_⟩
      ring_nf
    exact h1.trans (le_csSup hbdd_lhs ⟨μ, hμ_mem, rfl⟩)

/-- If `X` is uniformly integrable and `X + Xbar ≍_d 2 * X` for an independent copy `Xbar` of
`X`, then `X ≍_d M_{[lowerExpectation E X, E X]}`. -/
theorem isMaximal1D_of_add_copy_identicallyDistributed {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X Xbar : Ω → ℝ}
    (hX : X ∈ 𝓗) (hInd : IsIndependent1D E X Xbar) (hId : IdenticallyDistributed E Xbar E X)
    (hui : IsUniformlyIntegrable E X)
    (hadd : IdenticallyDistributed E (fun ω ↦ X ω + Xbar ω) E (fun ω ↦ 2 * X ω)) :
    IsMaximal1D E (lowerExpectation E X) (E X) X := by
  obtain ⟨E_prod, Y, hE_prod, hY_mem, hY_iid, hY_id⟩ :=
    exists_iid_seq_of_sublinearExpSpace hE hX
  have hY01_ind : IsIndependent1D E_prod (Y 0) (Y 1) := by
    have hvec := (isIndependentSeq_iff.mp (isIIDSeq_iff.mp hY_iid).1) 1 le_rfl
    have h0 : (fun i : Fin 1 ↦ Y i.1) = fun _ : Fin 1 ↦ Y 0 := by
      ext i ω; simp [Fin.eq_zero i]
    rw [h0] at hvec
    refine isIndependent1D_iff.mpr fun φ hφ ↦ ?_
    have hmap : LipschitzWith 1 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0, p.2 0)) := by
      refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
      rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
      exact ⟨(dist_le_pi_dist p.1 q.1 0).trans (le_max_left _ _),
        (dist_le_pi_dist p.2 q.2 0).trans (le_max_right _ _)⟩
    exact (isIndependentVec_iff.mp hvec) (fun p ↦ φ (p.1 0, p.2 0)) (hφ.comp hmap)
  have hY_add : IdenticallyDistributed E_prod (fun ω ↦ Y 0 ω + Y 1 ω) E_prod
      (fun ω ↦ 2 * Y 0 ω) := by
    refine identicallyDistributed_iff.mpr fun φ hφ ↦ ?_
    let ψ : ℝ × ℝ → ℝ := fun p ↦ φ (p.1 + p.2)
    have hψ : IsLipFun ψ := by
      have hfst : IsLipFun (Prod.fst : ℝ × ℝ → ℝ) :=
        isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
      have hsnd : IsLipFun (Prod.snd : ℝ × ℝ → ℝ) :=
        isLipFun_iff.mpr ⟨1, LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]⟩
      exact hφ.comp (isLipFun_iff.mp (hfst.add hsnd)).choose_spec
    have hpair := identicallyDistributed_pair_of_indep hE_prod (hY_mem 1) hInd hY01_ind
      (hY_id 0).symm (hId.trans (hY_id 1).symm) hψ
    have h2 : IsLipFun (fun t : ℝ ↦ φ (2 * t)) :=
      hφ.comp (isLipFun_iff.mp (isLipFun_id.smul 2)).choose_spec
    calc E_prod (fun ω ↦ φ (Y 0 ω + Y 1 ω))
        = E (fun ω ↦ φ (X ω + Xbar ω)) := hpair.symm
      _ = E (fun ω ↦ φ (2 * X ω)) := identicallyDistributed_iff.mp hadd φ hφ
      _ = E_prod (fun ω ↦ φ (2 * Y 0 ω)) := (identicallyDistributed_iff.mp (hY_id 0) _ h2).symm
  have hdyadic := hY_iid.dyadic_avg_identicallyDistributed hE_prod hY_mem hY_add
  have hY0_ui : IsUniformlyIntegrable E_prod (Y 0) := by
    rw [isUniformlyIntegrable_iff] at hui ⊢
    have hcongr : (fun lam : ℝ ↦ E_prod (fun ω ↦ Max.max (|Y 0 ω| - lam) 0)) =
        fun lam : ℝ ↦ E (fun ω ↦ Max.max (|X ω| - lam) 0) := by
      ext lam
      exact identicallyDistributed_iff.mp (hY_id 0) _
        ((isLipFun_id.abs.sub (isLipFun_const lam)).posPart)
    rwa [hcongr]
  have hY0_mean : E_prod (Y 0) = E X := (hY_id 0).apply_eq
  have hY0_lmean : lowerExpectation E_prod (Y 0) = lowerExpectation E X :=
    (hY_id 0).lowerExpectation_eq
  refine isMaximal1D_iff.mpr ⟨hE.lowerExpectation_le hX, fun φ hφ ↦ ?_⟩
  have hlln := law_of_large_numbers hE_prod hY_mem hY_iid hY0_ui hφ
  rw [hY0_mean, hY0_lmean] at hlln
  have hpow_tendsto : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.lt_two_pow_self.le) tendsto_id
  have hsubseq : Tendsto (fun k : ℕ ↦
      E_prod (fun ω ↦ φ ((∑ i ∈ Finset.range (2 ^ k), Y i ω) / ((2 ^ k : ℕ) : ℝ))))
      atTop (𝓝 (sSup (φ '' Set.Icc (lowerExpectation E X) (E X)))) :=
    hlln.comp hpow_tendsto
  have hconst : (fun k : ℕ ↦
      E_prod (fun ω ↦ φ ((∑ i ∈ Finset.range (2 ^ k), Y i ω) / ((2 ^ k : ℕ) : ℝ)))) =
      fun _ : ℕ ↦ E (fun ω ↦ φ (X ω)) := by
    ext k
    exact (identicallyDistributed_iff.mp (hdyadic k) φ hφ).trans
      (identicallyDistributed_iff.mp (hY_id 0) φ hφ)
  rw [hconst] at hsubseq
  exact tendsto_nhds_unique tendsto_const_nhds hsubseq

/-- A uniformly integrable random variable `X` is maximally distributed on
`[lowerExpectation E X, E X]` if and only if `a * X + b * Xbar ≍_d (a + b) * X` for all
`a, b ≥ 0`, where `Xbar` is an independent copy of `X`. -/
theorem proposition_2_12_explicit {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X Xbar : Ω → ℝ}
    (hX : X ∈ 𝓗) (hXbar : Xbar ∈ 𝓗)
    (hInd : IsIndependent1D E X Xbar) (hId : IdenticallyDistributed E Xbar E X)
    (hui : IsUniformlyIntegrable E X) :
    IsMaximal1D E (lowerExpectation E X) (E X) X ↔
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        IdenticallyDistributed E (fun ω ↦ a * X ω + b * Xbar ω) E (fun ω ↦ (a + b) * X ω) := by
  constructor
  · intro hmax a b ha hb
    exact isMaximal1D_imp_linComb_identicallyDistributed hE hXbar hmax hInd hId ha hb
  · intro hlin
    have hadd : IdenticallyDistributed E (fun ω ↦ X ω + Xbar ω) E (fun ω ↦ 2 * X ω) := by
      have h := hlin 1 1 zero_le_one zero_le_one
      have h1 : (fun ω ↦ (1 : ℝ) * X ω + (1 : ℝ) * Xbar ω) = fun ω ↦ X ω + Xbar ω := by
        ext ω; ring
      have h2 : (fun ω ↦ ((1 : ℝ) + 1) * X ω) = fun ω ↦ 2 * X ω := by
        ext ω; ring
      rwa [h1, h2] at h
    exact isMaximal1D_of_add_copy_identicallyDistributed hE hX hInd hId hui hadd

/-- A uniformly integrable random variable `X` is maximally distributed if and only if
`a * X + b * Xbar ≍_d (a + b) * X` for all `a, b ≥ 0`, where `Xbar` is an independent copy
of `X`. -/
theorem proposition_2_12 {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X Xbar : Ω → ℝ}
    (hX : X ∈ 𝓗) (hXbar : Xbar ∈ 𝓗)
    (hInd : IsIndependent1D E X Xbar) (hId : IdenticallyDistributed E Xbar E X)
    (hui : IsUniformlyIntegrable E X) :
    (∃ μ_lo μ_hi : ℝ, IsMaximal1D E μ_lo μ_hi X) ↔
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        IdenticallyDistributed E (fun ω ↦ a * X ω + b * Xbar ω) E (fun ω ↦ (a + b) * X ω) := by
  constructor
  · rintro ⟨μ_lo, μ_hi, hmax⟩ a b ha hb
    exact isMaximal1D_imp_linComb_identicallyDistributed hE hXbar hmax hInd hId ha hb
  · intro hlin
    exact ⟨lowerExpectation E X, E X,
      (proposition_2_12_explicit hE hX hXbar hInd hId hui).mpr hlin⟩

/-- A uniformly integrable random variable `X` is maximally distributed on
`[lowerExpectation E X, E X]` if and only if `X + Xbar ≍_d 2 * X`, where `Xbar` is an
independent copy of `X`. -/
theorem corollary_2_13_explicit {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X Xbar : Ω → ℝ}
    (hX : X ∈ 𝓗) (hXbar : Xbar ∈ 𝓗)
    (hInd : IsIndependent1D E X Xbar) (hId : IdenticallyDistributed E Xbar E X)
    (hui : IsUniformlyIntegrable E X) :
    IsMaximal1D E (lowerExpectation E X) (E X) X ↔
      IdenticallyDistributed E (fun ω ↦ X ω + Xbar ω) E (fun ω ↦ 2 * X ω) := by
  constructor
  · intro hmax
    have h := isMaximal1D_imp_linComb_identicallyDistributed hE hXbar hmax hInd hId
      zero_le_one zero_le_one
    have h1 : (fun ω ↦ (1 : ℝ) * X ω + (1 : ℝ) * Xbar ω) = fun ω ↦ X ω + Xbar ω := by
      ext ω; ring
    have h2 : (fun ω ↦ ((1 : ℝ) + 1) * X ω) = fun ω ↦ 2 * X ω := by
      ext ω; ring
    rwa [h1, h2] at h
  · exact isMaximal1D_of_add_copy_identicallyDistributed hE hX hInd hId hui

/-- A uniformly integrable random variable `X` is maximally distributed if and only if
`X + Xbar ≍_d 2 * X`, where `Xbar` is an independent copy of `X`. -/
theorem corollary_2_13 {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X Xbar : Ω → ℝ}
    (hX : X ∈ 𝓗) (hXbar : Xbar ∈ 𝓗)
    (hInd : IsIndependent1D E X Xbar) (hId : IdenticallyDistributed E Xbar E X)
    (hui : IsUniformlyIntegrable E X) :
    (∃ μ_lo μ_hi : ℝ, IsMaximal1D E μ_lo μ_hi X) ↔
      IdenticallyDistributed E (fun ω ↦ X ω + Xbar ω) E (fun ω ↦ 2 * X ω) := by
  constructor
  · rintro ⟨μ_lo, μ_hi, hmax⟩
    have h := isMaximal1D_imp_linComb_identicallyDistributed hE hXbar hmax hInd hId
      zero_le_one zero_le_one
    have h1 : (fun ω ↦ (1 : ℝ) * X ω + (1 : ℝ) * Xbar ω) = fun ω ↦ X ω + Xbar ω := by
      ext ω; ring
    have h2 : (fun ω ↦ ((1 : ℝ) + 1) * X ω) = fun ω ↦ 2 * X ω := by
      ext ω; ring
    rwa [h1, h2] at h
  · intro hadd
    exact ⟨lowerExpectation E X, E X,
      isMaximal1D_of_add_copy_identicallyDistributed hE hX hInd hId hui hadd⟩

end MaximalCharacterization

end Papers.arxiv_2301_05354
