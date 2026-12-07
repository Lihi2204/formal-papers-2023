module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.EntropyConvergenceGeneral
public import Papers.arxiv_2310_02899.LorentzianEntropy

import PaperLib.Analysis.Convex.LogConcave
import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2310_02899.FreeEnergyBasic
import Papers.arxiv_2310_02899.FreeEnergyLegendre
import Papers.arxiv_2310_02899.SimplexBasic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Limiting Microcanonical Entropy Convergence

Applies the general `ℝ^d` entropy convergence theorem
(`tendstoUniformlyOn_entropy_of_logConcave_eventually`) to the generalized mean-field orthoplicial
microcanonical partition function `microPartitionFn` using Lorentzian log-concavity and uniform
entropy bounds (`LorentzianEntropy.lean`) together with the Legendre and Laplace-limit properties
of `grandCanonicalFreeEnergy` (`FreeEnergyBasic.lean`, `FreeEnergyLegendre.lean`), proving
`thm:limiting microcanonical entropy` (`main.tex:390-399`) under standard Lean axioms.

## Main declarations

- `tendsto_microEntropy_limitEntropy`: pointwise convergence `s_n(m, ρ) → s(m, ρ)` on `domainA`.
- `tendstoUniformlyOn_microEntropy`: compact-uniform convergence `s_n → s` on compact `K ⊆ domainA`.
- `tendsto_sup_abs_microEntropy_sub_limitEntropy`: supremum-norm convergence
  `sup_{(m, ρ) ∈ K} |s_n(m, ρ) - s(m, ρ)| → 0` (`main.tex:392`).

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v2`):

- `thm:limiting microcanonical entropy` (`main.tex:390-399`): `tendsto_microEntropy_limitEntropy`,
  `tendstoUniformlyOn_microEntropy`, `tendsto_sup_abs_microEntropy_sub_limitEntropy`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2310_02899

/-! ### Domain Scaling, Measure Bridge, and Laplace Integrability -/

section MicrocanonicalBridge

private lemma inner_e2 (t X : EuclideanSpace ℝ (Fin 2)) :
    ⟪t, X⟫_ℝ = t 0 * X 0 + t 1 * X 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma smul_domainAE2 {c : ℝ} (hc : 0 < c) : c • domainAE2 = domainAE2 := by
  ext v
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_domainAE2_iff, mem_domainAE2_iff,
    mem_domainA_iff, mem_domainA_iff]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(mul_pos_iff_of_pos_left hc_inv).mp h1,
    lt_of_mul_lt_mul_left h2 hc_inv.le⟩,
    fun ⟨h1, h2⟩ ↦ ⟨mul_pos hc_inv h1, mul_lt_mul_of_pos_left h2 hc_inv⟩⟩

private lemma setLIntegral_domainAE2_eq (F : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ X in domainAE2, F (X 0, X 1) ∂volume = ∫⁻ p in domainA, F p ∂volume := by
  have hfn : (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)) ∘ WithLp.ofLp :
      EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = ⇑prodToE2.symm := by
    funext X; simp [prodToE2_symm_apply]
  have hmp : MeasurePreserving (⇑prodToE2.symm) volume volume := by
    rw [← hfn]
    exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : (⇑prodToE2.symm) ⁻¹' domainA = domainAE2 := by
    ext X; simp [mem_domainAE2_iff, prodToE2_symm_apply]
  have h := hmp.setLIntegral_comp_preimage_emb
    prodToE2.symm.toHomeomorph.measurableEmbedding F domainA
  rw [hpre] at h
  exact (setLIntegral_congr_fun isOpen_domainAE2.measurableSet fun X _ ↦ by
    rw [prodToE2_symm_apply]).symm.trans h

private lemma add_pow_sub_gt_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    0 < (a + b) ^ n - a ^ n - b ^ n := by
  suffices h : a ^ n + b ^ n < (a + b) ^ n by linarith
  induction n, hn using Nat.le_induction with
  | base => nlinarith
  | succ k hk ih =>
    have hmul : (a + b) * (a ^ k + b ^ k) < (a + b) * (a + b) ^ k :=
      mul_lt_mul_of_pos_left ih (add_pos ha hb)
    rw [pow_succ', pow_succ', pow_succ']
    have ha_k : 0 < a ^ k := pow_pos ha k
    have hb_k : 0 < b ^ k := pow_pos hb k
    nlinarith

private lemma integrableOn_laplaceMicroPartitionFn {n : ℕ} (hn : 2 ≤ n) {β μ : ℝ}
    (h : (β, μ) ∈ domainA) :
    IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-β * p.1 - μ * p.2) * microPartitionFn n p.1 p.2)
      domainA := by
  by_contra hnot
  have hl := laplaceMicroPartitionFn hn h
  rw [integral_undef hnot] at hl
  have habs := abs_lt.mp (mem_domainA_iff.mp h).2
  have hpos := add_pow_sub_gt_zero (inv_pos.mpr (by linarith : 0 < μ + β))
    (inv_pos.mpr (by linarith : 0 < μ - β)) hn
  rw [← grandCanonicalZ_apply] at hpos
  linarith

private lemma lintegral_laplaceMicroPartitionFn_eq {n : ℕ} (hn : 2 ≤ n)
    {t : EuclideanSpace ℝ (Fin 2)} (ht : t ∈ domainAE2) :
    ∫⁻ X in (n : ℝ) • domainAE2, ENNReal.ofReal
        (Real.exp (-⟪t, X⟫_ℝ) * microPartitionFn n (X 0) (X 1)) =
      ENNReal.ofReal (∫ p in domainA,
        Real.exp (-t 0 * p.1 - t 1 * p.2) * microPartitionFn n p.1 p.2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [smul_domainAE2 hn_pos]
  have heq : ∫⁻ X in domainAE2, ENNReal.ofReal
        (Real.exp (-⟪t, X⟫_ℝ) * microPartitionFn n (X 0) (X 1)) =
      ∫⁻ p in domainA, ENNReal.ofReal
        (Real.exp (-t 0 * p.1 - t 1 * p.2) * microPartitionFn n p.1 p.2) := by
    rw [← setLIntegral_domainAE2_eq (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-t 0 * p.1 - t 1 * p.2) * microPartitionFn n p.1 p.2))]
    exact setLIntegral_congr_fun isOpen_domainAE2.measurableSet fun X _ ↦ by
      rw [inner_e2, show -(t 0 * X 0 + t 1 * X 1) = -t 0 * X 0 - t 1 * X 1 by ring]
  rw [heq]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrableOn_laplaceMicroPartitionFn hn (mem_domainAE2_iff.mp ht))
    (ae_of_all _ fun p ↦ mul_nonneg (Real.exp_pos _).le
      (microPartitionFn_nonneg n p.1 p.2))).symm

end MicrocanonicalBridge

/-! ### Limiting Microcanonical Entropy Convergence (`thm:limiting microcanonical entropy`) -/

section LimitingEntropy

/-- Compact-uniform convergence of finite-volume microcanonical entropies to `limitEntropy` on
compact subsets `K ⊆ domainA` (`thm:limiting microcanonical entropy`, `main.tex:390-399`). -/
theorem tendstoUniformlyOn_microEntropy {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKA : K ⊆ domainA) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ microEntropy n p.1 p.2)
      (fun p ↦ limitEntropy p.1 p.2) atTop K := by
  let Z : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n X ↦ microPartitionFn n (X 0) (X 1)
  have hC_ne : domainAE2.Nonempty :=
    ⟨prodToE2 (0, 1), mem_domainAE2_iff.mpr (by simp [mem_domainA_iff])⟩
  have hZ_lc : ∀ n : ℕ, 2 ≤ n → Convex.LogConcaveOn ((n : ℝ) • domainAE2) (Z n) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [smul_domainAE2 hn_pos]
    refine Convex.ConcaveOn.logConcaveOn_of_log (fun X hX ↦ ?_) ?_
    · have hXn : (X 0 / (n : ℝ), X 1 / (n : ℝ)) ∈ domainA := by
        have hXA := mem_domainA_iff.mp (mem_domainAE2_iff.mp hX)
        rw [mem_domainA_iff, abs_div, abs_of_pos hn_pos]
        exact ⟨div_pos hXA.1 hn_pos, div_lt_div_of_pos_right hXA.2 hn_pos⟩
      have hpos := microPartitionFn_pos_of_mem_domainA hn hXn
      simpa only [Z, div_mul_cancel₀ _ hn_pos.ne'] using hpos
    · have hsub : domainAE2 ⊆ (prodToE2.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℝ × ℝ)) ⁻¹'
          domainA := fun X hX ↦ by simpa [prodToE2_symm_apply] using mem_domainAE2_iff.mp hX
      exact (((concaveOn_log_microPartitionFn hn).comp_linearMap
        (prodToE2.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℝ × ℝ))).subset hsub
        convex_domainAE2).congr fun X _ ↦ by simp [Z, prodToE2_symm_apply]
  have hZ_bdd : ∀ x ∈ domainAE2,
      BddAbove (Set.range fun n : ℕ ↦ |(n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x))|) := fun x hx ↦ by
    have heq : (fun n : ℕ ↦ |(n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • x))|) =
        fun n : ℕ ↦ |microEntropy n (x 0) (x 1)| := funext fun n ↦ by
      simp [Z, microEntropy_apply, mul_comm (n : ℝ)]
    rw [heq]; exact bddAbove_range_abs_microEntropy (mem_domainAE2_iff.mp hx)
  have hQ_fin : ∀ n : ℕ, 2 ≤ n → ∀ t ∈ domainAE2,
      ∫⁻ X in (n : ℝ) • domainAE2, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X) < ⊤ :=
    fun n hn t ht ↦ by
      rw [show (fun X ↦ ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X)) =
        fun X ↦ ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * microPartitionFn n (X 0) (X 1)) from rfl,
        lintegral_laplaceMicroPartitionFn_eq hn ht]
      exact ENNReal.ofReal_lt_top
  have hQ_lim : ∀ t : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) *
        ENNReal.log (∫⁻ X in (n : ℝ) • domainAE2, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X)))
        atTop (𝓝 (grandCanonicalFreeEnergy t)) := fun t ↦ by
    by_cases ht : t ∈ domainAE2
    · have htA := mem_domainAE2_iff.mp ht
      rw [grandCanonicalFreeEnergy_of_mem ht]
      refine (EReal.tendsto_coe.mpr (tendsto_log_laplaceMicroPartitionFn htA)).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [lintegral_laplaceMicroPartitionFn_eq hn ht]
      have hI_pos : 0 < ∫ p in domainA,
          Real.exp (-t 0 * p.1 - t 1 * p.2) * microPartitionFn n p.1 p.2 := by
        rw [laplaceMicroPartitionFn hn htA]
        have habs := abs_lt.mp (mem_domainA_iff.mp htA).2
        have hp := add_pow_sub_gt_zero (inv_pos.mpr (by linarith : 0 < t 1 + t 0))
          (inv_pos.mpr (by linarith : 0 < t 1 - t 0)) hn
        rwa [← grandCanonicalZ_apply] at hp
      rw [ENNReal.log_ofReal_of_pos hI_pos, EReal.coe_mul, EReal.coe_inv]
    · rw [grandCanonicalFreeEnergy_of_notMem ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have htop : ∫⁻ X in (n : ℝ) • domainAE2,
          ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X) = ⊤ := by
        have hcongr : ∫⁻ X in domainAE2, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X) =
            ∫⁻ X in domainAE2, ENNReal.ofReal
              (Real.exp (-t 0 * X 0 - t 1 * X 1) * microPartitionFn n (X 0) (X 1)) :=
          setLIntegral_congr_fun isOpen_domainAE2.measurableSet fun X _ ↦ by
            rw [inner_e2, show -(t 0 * X 0 + t 1 * X 1) = -t 0 * X 0 - t 1 * X 1 by ring]
        rw [smul_domainAE2 hn_pos, hcongr, setLIntegral_domainAE2_eq (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (Real.exp (-t 0 * p.1 - t 1 * p.2) * microPartitionFn n p.1 p.2))]
        exact lintegral_laplaceMicroPartitionFn_of_notMem_domainA hn (mt mem_domainAE2_iff.mpr ht)
      rw [htop, ENNReal.log_top, ← EReal.coe_inv, EReal.coe_mul_top_of_pos (inv_pos.mpr hn_pos)]
  have hB_sub : domainAE2 ⊆ {t : EuclideanSpace ℝ (Fin 2) | grandCanonicalFreeEnergy t ≠ ⊤} :=
    fun t ht ↦ by
      simp only [mem_ofPred_eq]; rw [grandCanonicalFreeEnergy_of_mem ht]; exact EReal.coe_ne_top _
  let K' : Set (EuclideanSpace ℝ (Fin 2)) := prodToE2 '' K
  have hK' : IsCompact K' := hK.image prodToE2.continuous
  have hK'C : K' ⊆ domainAE2 := Set.image_subset_iff.mpr fun p hp ↦ mem_domainAE2_iff.mpr
    (by rw [prodToE2_apply_zero, prodToE2_apply_one]; exact hKA hp)
  have hunif := tendstoUniformlyOn_entropy_of_logConcave_eventually hC_ne isOpen_domainAE2
    convex_domainAE2 hC_ne isOpen_domainAE2 (n₀ := 2) (by omega) hZ_lc hZ_bdd hQ_fin hQ_lim
    hB_sub inGamma0_grandCanonicalFreeEnergy isEssentiallySmooth_grandCanonicalFreeEnergy
    image_neg_gradient_grandCanonicalFreeEnergy hK' hK'C
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with n hn p hp
  have hp' := hn (prodToE2 p) (mem_image_of_mem prodToE2 hp)
  have hlim : -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      grandCanonicalFreeEnergy (-prodToE2 (p.1, p.2))).toReal = limitEntropy p.1 p.2 := by
    rw [fenchelConjugate_grandCanonicalFreeEnergy_eq (hKA hp), ← EReal.coe_one, ← EReal.coe_add,
      ← EReal.coe_neg, EReal.toReal_coe, neg_neg, limitEntropy_apply]
  have hsn : (n : ℝ)⁻¹ * Real.log (Z n ((n : ℝ) • prodToE2 (p.1, p.2))) =
      microEntropy n p.1 p.2 := by
    dsimp only [Z]
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, prodToE2_apply_zero,
      prodToE2_apply_one, mul_comm (n : ℝ), mul_comm (n : ℝ), microEntropy_apply]
  simpa only [← hlim, ← hsn] using hp'

/-- Pointwise convergence of `microEntropy n m ρ` to `limitEntropy m ρ` on `domainA`
(`thm:limiting microcanonical entropy`, `main.tex:390-399`). -/
theorem tendsto_microEntropy_limitEntropy {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    Tendsto (fun n ↦ microEntropy n m ρ) atTop (𝓝 (limitEntropy m ρ)) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_microEntropy isCompact_singleton (singleton_subset_iff.mpr h))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hunif ε hε] with n hn
  simpa [dist_comm] using hn (m, ρ) rfl

/-- Supremum-norm convergence `sup_{(m, ρ) ∈ K} |s_n(m, ρ) - s(m, ρ)| → 0` for compact
`K ⊆ domainA` (`thm:limiting microcanonical entropy`, `main.tex:392`). -/
theorem tendsto_sup_abs_microEntropy_sub_limitEntropy {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKA : K ⊆ domainA) :
    Tendsto (fun n ↦
      sSup (Set.image (fun p : ℝ × ℝ ↦ |microEntropy n p.1 p.2 - limitEntropy p.1 p.2|) K))
      atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_microEntropy hK hKA)
        (ε / 2) (half_pos hε))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hbd : ∀ r ∈ Set.image (fun p : ℝ × ℝ ↦
        |microEntropy n p.1 p.2 - limitEntropy p.1 p.2|) K, r ≤ ε / 2 := by
      rintro _ ⟨p, hp, rfl⟩
      have hdp := (hN n hn p hp).le
      rwa [Real.dist_eq, abs_sub_comm] at hdp
    have hnn : 0 ≤ sSup (Set.image (fun p : ℝ × ℝ ↦
        |microEntropy n p.1 p.2 - limitEntropy p.1 p.2|) K) :=
      (abs_nonneg _).trans (le_csSup ⟨ε / 2, hbd⟩ ⟨hKne.some, hKne.some_mem, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (csSup_le (hKne.image _) hbd).trans_lt (by linarith)

end LimitingEntropy

end Papers.arxiv_2310_02899
