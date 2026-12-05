module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Pierre, Guy Vallet, "A mathematical
   model of marine mucilage, the case of the liga on the Basque coast", arXiv:2301.03476 (v1),
   https://arxiv.org/abs/2301.03476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03476.Rates

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Minimum-Quota Invariance and Nutrient-Limitation Dynamics

Forward invariance of the minimal nitrogen and carbon quota thresholds
$Q_N \ge Q_{\mathrm{min}}^N$ and $Q_C \ge Q_{\mathrm{min}}^C$ (biological relevance), exact
sub-threshold quota integral formulas, diatom exponential decay under nutrient limitation, and
asymptotic diatom extinction for Charles Pierre and Guy Vallet, *A mathematical model of marine
mucilage, the case of the liga on the Basque coast* (`arXiv:2301.03476v1`, 2023-01-09), proved
under standard Lean axioms.

## Source correspondence (`arXiv:2301.03476v1`, `hal_2023_01.tex`)

- **Section 4, Theorem 1(3)** (`\label{theo:main-result}`, lines 740–742) and **Section 4.2,
  Lemma 5** (`\label{seuil}`, lines 1141–1157, proof lines 1175–1199): Stampacchia monotonicity of
  $(Q_N - Q_{\mathrm{min}}^N)^-$ and $(Q_C - Q_{\mathrm{min}}^C)^-$
  (`antitoneOn_negPart_quotaN_sub_QNMin`, `antitoneOn_negPart_quotaC_sub_QCMin`) and forward
  invariance of $Q_N \ge Q_{\mathrm{min}}^N$ and $Q_C \ge Q_{\mathrm{min}}^C$ on finite horizons
  (`quotaN_ge_QNMin_of_ge`, `quotaC_ge_QCMin_of_ge`) and globally (`quotaN_ge_QNMin_global`,
  `quotaC_ge_QCMin_global`).
- **Section 4.2, Remark (i)–(ii)** (`hal_2023_01.tex`, lines 1158–1164): pure Michaelis–Menten
  uptake integral formulas when $Q_N \le Q_{\mathrm{min}}^N$ or $Q_C \le Q_{\mathrm{min}}^C$ on
  $(0, T)$ (`quotaN_eq_add_integral_of_le_QNMin`, `quotaC_eq_add_integral_of_le_QCMin`).
- **Section 4.2, Remark (iii)** (`hal_2023_01.tex`, lines 1165–1172): sharp general time-dependent
  mortality formula $D(t) = D(0) \exp(-\int_0^t (a + m_D(s)) \,\mathrm{d}s)$ under nitrogen or
  carbon limitation (`diatom_eq_mul_exp_neg_integral_of_limited`), specialization to constant
  mortality $D(t) = D(0) e^{-(a + m_{D,0}) t}$ (`diatom_eq_mul_exp_of_limited_const_mD`), monotone
  and strict decrease (`diatom_antitoneOn_of_limited`, `diatom_strictAntiOn_of_limited`), and
  global exponential decay and extinction as $t \to +\infty$
  (`diatom_le_mul_exp_neg_a_of_limited_global`, `tendsto_diatom_zero_of_limited_global`).
-/

public section

namespace Papers.arxiv_2301_03476

open Filter Function intervalIntegral MeasureTheory Metric ODE Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ## 1. Sub-Threshold Rate Vanishing and Coordinate Derivative Helpers -/

section SubthresholdHelpers
variable {P : MucilageParameters} {M T : ℝ} {X₀ : EuclideanSpace ℝ (Fin 6)}
  {X : ℝ → EuclideanSpace ℝ (Fin 6)}

/-- Vanishing of the total carbon consumption rate $\sigma_C(t, Q_C, Q_N)$ whenever
$0 < Q_{\mathrm{min}}^C$ and $Q_C \le Q_{\mathrm{min}}^C$. -/
theorem consumptionRateC_eq_zero_of_le_QCMin (hQCMin : 0 < P.QCMin) (t : ℝ) {QC : ℝ}
    (hQC : QC ≤ P.QCMin) (QN : ℝ) : consumptionRateC P t QC QN = 0 := by
  rw [consumptionRateC_def, consumptionRateN_eq_zero_of_le_QCMin hQCMin t hQC QN,
    consumptionRateM_eq_zero_of_le_QCMin hQCMin t hQC QN, mul_zero, add_zero]

private lemma continuousOn_coord {a b : ℝ} (hX : ContinuousOn X (Icc a b)) (i : Fin 6) :
    ContinuousOn (fun s ↦ X s i) (Icc a b) :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hX

private lemma lipschitzWith_coord (i : Fin 6) :
    LipschitzWith 1 (fun Y : EuclideanSpace ℝ (Fin 6) ↦ Y i) :=
  LipschitzWith.of_dist_le_mul fun Y Z ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, PiLp.sub_apply] using
      PiLp.norm_apply_le (Y - Z) i

private lemma hasDerivAt_coord {V : EuclideanSpace ℝ (Fin 6)} {s : ℝ} (hX : HasDerivAt X V s)
    (i : Fin 6) : HasDerivAt (fun r ↦ X r i) (V i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hX

private lemma continuousOn_uptakeN_comp (hP : P.HasBounds M) (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_nonneg : ∀ t ∈ Icc 0 T, IsNonnegState (X t)) :
    ContinuousOn (fun s ↦ uptakeN P s (X s idxN)) (Icc 0 T) := by
  have hVN : ContinuousOn P.VNmax (Icc 0 T) := hP.continuousOn_VNmax.mono Icc_subset_Ici_self
  have hKN : ContinuousOn P.KN (Icc 0 T) := hP.continuousOn_KN.mono Icc_subset_Ici_self
  have hN : ContinuousOn (fun s ↦ X s idxN) (Icc 0 T) := continuousOn_coord hX_cont idxN
  rw [show (fun s ↦ uptakeN P s (X s idxN)) =
      fun s ↦ P.VNmax s * (X s idxN / (P.KN s + X s idxN)) from funext fun s ↦ uptakeN_def P s _]
  exact hVN.mul (hN.div (hKN.add hN) fun s hs ↦
    (add_pos_of_pos_of_nonneg (hP.KN_pos hs.1) ((hX_nonneg s hs).coord_nonneg idxN)).ne')

private lemma continuousOn_uptakeC_comp (hP : P.HasBounds M) (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_nonneg : ∀ t ∈ Icc 0 T, IsNonnegState (X t)) :
    ContinuousOn (fun s ↦ uptakeC P s (X s idxC)) (Icc 0 T) := by
  have hVC : ContinuousOn P.VCmax (Icc 0 T) := hP.continuousOn_VCmax.mono Icc_subset_Ici_self
  have hKC : ContinuousOn P.KC (Icc 0 T) := hP.continuousOn_KC.mono Icc_subset_Ici_self
  have hC : ContinuousOn (fun s ↦ X s idxC) (Icc 0 T) := continuousOn_coord hX_cont idxC
  rw [show (fun s ↦ uptakeC P s (X s idxC)) =
      fun s ↦ P.VCmax s * (X s idxC / (P.KC s + X s idxC)) from funext fun s ↦ uptakeC_def P s _]
  exact hVC.mul (hC.div (hKC.add hC) fun s hs ↦
    (add_pos_of_pos_of_nonneg (hP.KC_pos hs.1) ((hX_nonneg s hs).coord_nonneg idxC)).ne')

private lemma hasDerivAt_quotaN_of_le_QNMin (hP : P.HasBounds M) {s : ℝ}
    (hsol : IsMucilageSolutionOn P X₀ X T) (hs : s ∈ Ioo 0 T) (hQN : X s idxQN ≤ P.QNMin) :
    HasDerivAt (fun r ↦ X r idxQN) (uptakeN P s (X s idxN)) s := by
  have hd := hasDerivAt_coord (hsol.hasDerivAt hP hs) idxQN
  rw [idxQN_def, mucilageField_apply_2, ← idxN_def, ← idxQN_def, ← idxQC_def,
    consumptionRateN_eq_zero_of_le_QNMin hP.QNMin_pos s (X s idxQC) hQN,
    growthRateD_eq_zero_of_le_QNMin hP.QNMin_pos s (X s idxQC) hQN,
    zero_mul, sub_zero, sub_zero] at hd
  exact hd

private lemma hasDerivAt_quotaC_of_le_QCMin (hP : P.HasBounds M) {s : ℝ}
    (hsol : IsMucilageSolutionOn P X₀ X T) (hs : s ∈ Ioo 0 T) (hQC : X s idxQC ≤ P.QCMin) :
    HasDerivAt (fun r ↦ X r idxQC) (uptakeC P s (X s idxC)) s := by
  have hd := hasDerivAt_coord (hsol.hasDerivAt hP hs) idxQC
  rw [idxQC_def, mucilageField_apply_3, ← idxC_def, ← idxQN_def, ← idxQC_def,
    consumptionRateC_eq_zero_of_le_QCMin hP.QCMin_pos s hQC (X s idxQN),
    growthRateD_eq_zero_of_le_QCMin hP.QCMin_pos s hQC (X s idxQN),
    zero_mul, sub_zero, sub_zero] at hd
  exact hd

private lemma growthRateD_eq_zero_of_limited (hQCMin : 0 < P.QCMin) (hQNMin : 0 < P.QNMin)
    (s QC QN : ℝ) (hlim : QN ≤ P.QNMin ∨ QC ≤ P.QCMin) : growthRateD P s QC QN = 0 :=
  hlim.elim (growthRateD_eq_zero_of_le_QNMin hQNMin s QC)
    (fun hQC ↦ growthRateD_eq_zero_of_le_QCMin hQCMin s hQC QN)

private lemma hasDerivAt_diatom_of_limited_weak (hQCMin : 0 < P.QCMin) (hQNMin : 0 < P.QNMin)
    (hmD_cont : ContinuousOn P.mD (Ici 0)) (hsol : IsMucilageSolutionOn P X₀ X T)
    (hlim : ∀ s ∈ Ioo 0 T, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin) :
    ∀ s ∈ Ioo 0 T, HasDerivAt (fun r ↦ X r idxD) (-(P.a + P.mD s) * X s idxD) s := by
  have hT : 0 ≤ T := hsol.nonneg_end
  have hD_ac : AbsolutelyContinuousOnInterval (fun r ↦ X r idxD) 0 T :=
    (lipschitzWith_coord idxD).comp_absolutelyContinuousOnInterval
      hsol.absolutelyContinuousOnInterval
  let rhs : ℝ → ℝ := fun s ↦ -(P.a + P.mD s) * X s idxD
  have hrhs_cont : ContinuousOn rhs (Icc 0 T) :=
    ((continuousOn_const.add (hmD_cont.mono Icc_subset_Ici_self)).neg).mul
      (continuousOn_coord hsol.continuousOn idxD)
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt (fun r ↦ X r idxD) (rhs s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hneT : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hsol.ae_hasDerivAt, hne0, hneT]
      with s hds hs0 hsT hsI
    have hs : s ∈ Ioo 0 T := ⟨hsI.1.lt_of_ne' hs0, hsI.2.lt_of_ne hsT⟩
    have hd := hasDerivAt_coord (hds hsI) idxD
    rw [idxD_def, mucilageField_apply_4, ← idxQN_def, ← idxQC_def, ← idxD_def,
      growthRateD_eq_zero_of_limited hQCMin hQNMin s (X s idxQC) (X s idxQN) (hlim s hs),
      zero_mul, zero_sub, ← neg_mul] at hd
    exact hd
  have hpic := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hrhs_cont.integrableOn_Icc).mp ⟨hD_ac, hae⟩
  intro s hs
  let g : ℝ → ℝ := fun r ↦ rhs (projIcc 0 T hT r)
  have hg : Continuous g := hrhs_cont.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := hT))) fun r ↦ (projIcc 0 T hT r).2
  have hprim : HasDerivAt (fun r ↦ X 0 idxD + ∫ u in (0 : ℝ)..r, g u) (rhs s) s := by
    simpa only [g, projIcc_of_mem hT (Ioo_subset_Icc_self hs)] using
      (hg.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add (X 0 idxD)
  have hEq : EqOn (fun r ↦ X 0 idxD + ∫ u in (0 : ℝ)..r, g u) (fun r ↦ X r idxD) (Icc 0 T) :=
    fun r hr ↦ (congrArg (X 0 idxD + ·) (intervalIntegral.integral_congr fun u hu ↦ by
      simp only [g, projIcc_of_mem hT (uIcc_subset_Icc (left_mem_Icc.mpr hT) hr hu)])).symm.trans
      (hpic r hr).symm
  exact hprim.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Icc 0 T, Icc_mem_nhds hs.1 hs.2, hEq.symm⟩)
end SubthresholdHelpers

/-! ## 2. Forward Invariance of Minimum Quotas (Lemma 5 `\label{seuil}` and Theorem 1(3)) -/

section MinimumQuotaInvariance
variable {P : MucilageParameters} {M T : ℝ} {X₀ : EuclideanSpace ℝ (Fin 6)}
  {X : ℝ → EuclideanSpace ℝ (Fin 6)}

private lemma negPart_sub_eq_sub_min (c x : ℝ) : max (c - x) 0 = c - min x c := by
  rcases le_total x c with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]

private lemma monotoneOn_min_of_deriv_nonneg_below {f : ℝ → ℝ} {c : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_deriv : ∀ s ∈ Ioo 0 T, f s ≤ c → ∃ d : ℝ, HasDerivAt f d s ∧ 0 ≤ d) :
    MonotoneOn (fun t ↦ min (f t) c) (Icc 0 T) := by
  intro t₀ ht₀ t ht ht₀t; set m := min (f t₀) c
  refine le_min ?_ (min_le_right _ _); by_contra! hlt
  let S : Set ℝ := Icc t₀ t ∩ f ⁻¹' Ici m
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₀t⟩, min_le_left _ _⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hf_cont.mono (Icc_subset_Icc ht₀.1 ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  set s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt_t : s₀ < t :=
    lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ (heq ▸ hs₀_mem.2).not_gt hlt
  have hbelow : ∀ s ∈ Ioo s₀ t, f s < m := fun s hs ↦ by
    by_contra! hge
    exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hge⟩)
  have hmono : MonotoneOn f (Icc s₀ t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ t)
      (hf_cont.mono (Icc_subset_Icc (ht₀.1.trans hs₀_mem.1.1) ht.2)) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      obtain ⟨_, hd, _⟩ := hf_deriv s
        ⟨(ht₀.1.trans hs₀_mem.1.1).trans_lt hs.1, hs.2.trans_le ht.2⟩
        ((hbelow s hs).le.trans (min_le_right _ _))
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      obtain ⟨d, hd, hd0⟩ := hf_deriv s
        ⟨(ht₀.1.trans hs₀_mem.1.1).trans_lt hs.1, hs.2.trans_le ht.2⟩
        ((hbelow s hs).le.trans (min_le_right _ _))
      exact hd.deriv ▸ hd0
  exact hlt.not_ge
    (hs₀_mem.2.trans (hmono ⟨le_rfl, hs₀_lt_t.le⟩ ⟨hs₀_lt_t.le, le_rfl⟩ hs₀_lt_t.le))

/-- Stampacchia monotonicity of the sub-threshold nitrogen deficit
$(Q_N(t) - Q_{\mathrm{min}}^N)^- = \max(Q_{\mathrm{min}}^N - Q_N(t), 0)$ on $[0, T]$. -/
theorem antitoneOn_negPart_quotaN_sub_QNMin (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ X T) :
    AntitoneOn (fun t ↦ max (P.QNMin - X t idxQN) 0) (Icc 0 T) := by
  have hmono := monotoneOn_min_of_deriv_nonneg_below (c := P.QNMin)
    (continuousOn_coord hsol.continuousOn idxQN) fun s hs hQN ↦
      ⟨uptakeN P s (X s idxN), hasDerivAt_quotaN_of_le_QNMin hP hsol hs hQN,
        uptakeN_nonneg hP hs.1.le ((hsol.nonneg_on s (Ioo_subset_Icc_self hs)).coord_nonneg idxN)⟩
  intro t₁ ht₁ t₂ ht₂ ht₁₂; dsimp only
  rw [negPart_sub_eq_sub_min, negPart_sub_eq_sub_min]
  exact sub_le_sub_left (hmono ht₁ ht₂ ht₁₂) P.QNMin

/-- Stampacchia monotonicity of the sub-threshold carbon deficit
$(Q_C(t) - Q_{\mathrm{min}}^C)^- = \max(Q_{\mathrm{min}}^C - Q_C(t), 0)$ on $[0, T]$. -/
theorem antitoneOn_negPart_quotaC_sub_QCMin (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ X T) :
    AntitoneOn (fun t ↦ max (P.QCMin - X t idxQC) 0) (Icc 0 T) := by
  have hmono := monotoneOn_min_of_deriv_nonneg_below (c := P.QCMin)
    (continuousOn_coord hsol.continuousOn idxQC) fun s hs hQC ↦
      ⟨uptakeC P s (X s idxC), hasDerivAt_quotaC_of_le_QCMin hP hsol hs hQC,
        uptakeC_nonneg hP hs.1.le ((hsol.nonneg_on s (Ioo_subset_Icc_self hs)).coord_nonneg idxC)⟩
  intro t₁ ht₁ t₂ ht₂ ht₁₂; dsimp only
  rw [negPart_sub_eq_sub_min, negPart_sub_eq_sub_min]
  exact sub_le_sub_left (hmono ht₁ ht₂ ht₁₂) P.QCMin

/-- Forward invariance of the minimal nitrogen quota $Q_N(t) \ge Q_{\mathrm{min}}^N$ on $[t_0, T]$
for any solution on $[0, T]$ satisfying $Q_N(t_0) \ge Q_{\mathrm{min}}^N$. -/
theorem quotaN_ge_QNMin_of_ge (hP : P.HasBounds M) {t₀ t : ℝ}
    (hsol : IsMucilageSolutionOn P X₀ X T) (ht₀ : t₀ ∈ Icc 0 T) (ht : t ∈ Icc t₀ T)
    (hQN : P.QNMin ≤ X t₀ idxQN) : P.QNMin ≤ X t idxQN := by
  have hanti : max (P.QNMin - X t idxQN) 0 ≤ max (P.QNMin - X t₀ idxQN) 0 :=
    antitoneOn_negPart_quotaN_sub_QNMin hP hsol ht₀ ⟨ht₀.1.trans ht.1, ht.2⟩ ht.1
  rw [max_eq_right (sub_nonpos.mpr hQN)] at hanti
  linarith [le_max_left (P.QNMin - X t idxQN) 0]

/-- Forward invariance of the minimal carbon quota $Q_C(t) \ge Q_{\mathrm{min}}^C$ on $[t_0, T]$
for any solution on $[0, T]$ satisfying $Q_C(t_0) \ge Q_{\mathrm{min}}^C$. -/
theorem quotaC_ge_QCMin_of_ge (hP : P.HasBounds M) {t₀ t : ℝ}
    (hsol : IsMucilageSolutionOn P X₀ X T) (ht₀ : t₀ ∈ Icc 0 T) (ht : t ∈ Icc t₀ T)
    (hQC : P.QCMin ≤ X t₀ idxQC) : P.QCMin ≤ X t idxQC := by
  have hanti : max (P.QCMin - X t idxQC) 0 ≤ max (P.QCMin - X t₀ idxQC) 0 :=
    antitoneOn_negPart_quotaC_sub_QCMin hP hsol ht₀ ⟨ht₀.1.trans ht.1, ht.2⟩ ht.1
  rw [max_eq_right (sub_nonpos.mpr hQC)] at hanti
  linarith [le_max_left (P.QCMin - X t idxQC) 0]

/-- Persistence of $Q_N(t) \ge Q_{\mathrm{min}}^N$ across $[0, T]$ from a biologically relevant
initial nitrogen quota $Q_{N,0} \ge Q_{\mathrm{min}}^N$. -/
theorem quotaN_ge_QNMin_of_init (hP : P.HasBounds M) {t : ℝ}
    (hsol : IsMucilageSolutionOn P X₀ X T) (hQN₀ : P.QNMin ≤ X₀ idxQN) (ht : t ∈ Icc 0 T) :
    P.QNMin ≤ X t idxQN :=
  quotaN_ge_QNMin_of_ge hP hsol (left_mem_Icc.mpr hsol.nonneg_end) ht (hsol.init.symm ▸ hQN₀)

/-- Persistence of $Q_C(t) \ge Q_{\mathrm{min}}^C$ across $[0, T]$ from a biologically relevant
initial carbon quota $Q_{C,0} \ge Q_{\mathrm{min}}^C$. -/
theorem quotaC_ge_QCMin_of_init (hP : P.HasBounds M) {t : ℝ}
    (hsol : IsMucilageSolutionOn P X₀ X T) (hQC₀ : P.QCMin ≤ X₀ idxQC) (ht : t ∈ Icc 0 T) :
    P.QCMin ≤ X t idxQC :=
  quotaC_ge_QCMin_of_ge hP hsol (left_mem_Icc.mpr hsol.nonneg_end) ht (hsol.init.symm ▸ hQC₀)

/-- Global forward invariance of $Q_N(t) \ge Q_{\mathrm{min}}^N$ for all $t \ge t_0 \ge 0$
whenever $Q_N(t_0) \ge Q_{\mathrm{min}}^N$. -/
theorem quotaN_ge_QNMin_global (hP : P.HasBounds M) (hsol : IsMucilageSolutionGlobal P X₀ X)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (hQN : P.QNMin ≤ X t₀ idxQN) :
    P.QNMin ≤ X t idxQN :=
  quotaN_ge_QNMin_of_ge hP (hsol.on (ht₀.trans ht)) ⟨ht₀, ht⟩ ⟨ht, le_rfl⟩ hQN

/-- Global forward invariance of $Q_C(t) \ge Q_{\mathrm{min}}^C$ for all $t \ge t_0 \ge 0$
whenever $Q_C(t_0) \ge Q_{\mathrm{min}}^C$. -/
theorem quotaC_ge_QCMin_global (hP : P.HasBounds M) (hsol : IsMucilageSolutionGlobal P X₀ X)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (hQC : P.QCMin ≤ X t₀ idxQC) :
    P.QCMin ≤ X t idxQC :=
  quotaC_ge_QCMin_of_ge hP (hsol.on (ht₀.trans ht)) ⟨ht₀, ht⟩ ⟨ht, le_rfl⟩ hQC

/-- Global persistence of $Q_N(t) \ge Q_{\mathrm{min}}^N$ for all $t \ge 0$ when
$Q_{N,0} \ge Q_{\mathrm{min}}^N$. -/
theorem quotaN_ge_QNMin_of_init_global (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionGlobal P X₀ X) (hQN₀ : P.QNMin ≤ X₀ idxQN) {t : ℝ} (ht : 0 ≤ t) :
    P.QNMin ≤ X t idxQN :=
  quotaN_ge_QNMin_global hP hsol le_rfl ht (hsol.init.symm ▸ hQN₀)

/-- Global persistence of $Q_C(t) \ge Q_{\mathrm{min}}^C$ for all $t \ge 0$ when
$Q_{C,0} \ge Q_{\mathrm{min}}^C$. -/
theorem quotaC_ge_QCMin_of_init_global (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionGlobal P X₀ X) (hQC₀ : P.QCMin ≤ X₀ idxQC) {t : ℝ} (ht : 0 ≤ t) :
    P.QCMin ≤ X t idxQC :=
  quotaC_ge_QCMin_global hP hsol le_rfl ht (hsol.init.symm ▸ hQC₀)
end MinimumQuotaInvariance

/-! ## 3. Sub-Threshold Integral Formulas and Diatom Extinction (Remark after Lemma 5) -/

section NutrientLimitation
variable {P : MucilageParameters} {M T : ℝ} {X₀ : EuclideanSpace ℝ (Fin 6)}
  {X : ℝ → EuclideanSpace ℝ (Fin 6)}

/-- Integral representation $Q_N(t) = Q_N(0) + \int_0^t \tau_N(s, N(s)) \,\mathrm{d}s$ on $[0, T]$
whenever $Q_N(s) \le Q_{\mathrm{min}}^N$ for all $s \in (0, T)$. -/
theorem quotaN_eq_add_integral_of_le_QNMin (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ X T) (hQN : ∀ s ∈ Ioo 0 T, X s idxQN ≤ P.QNMin)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    X t idxQN = X 0 idxQN + ∫ s in (0 : ℝ)..t, uptakeN P s (X s idxN) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hup_cont := (continuousOn_uptakeN_comp hP hsol.continuousOn hsol.nonneg_on).mono hsub
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun s ↦ X s idxQN) (fun s ↦ uptakeN P s (X s idxN)) ht.1 countable_empty
    ((continuousOn_coord hsol.continuousOn idxQN).mono hsub)
    (fun s hs ↦ hasDerivAt_quotaN_of_le_QNMin hP hsol
      ⟨hs.1.1, hs.1.2.trans_le ht.2⟩ (hQN s ⟨hs.1.1, hs.1.2.trans_le ht.2⟩))
    (hup_cont.intervalIntegrable_of_Icc ht.1)
  linarith

/-- Integral representation $Q_C(t) = Q_C(0) + \int_0^t \tau_C(s, C(s)) \,\mathrm{d}s$ on $[0, T]$
whenever $Q_C(s) \le Q_{\mathrm{min}}^C$ for all $s \in (0, T)$. -/
theorem quotaC_eq_add_integral_of_le_QCMin (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ X T) (hQC : ∀ s ∈ Ioo 0 T, X s idxQC ≤ P.QCMin)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    X t idxQC = X 0 idxQC + ∫ s in (0 : ℝ)..t, uptakeC P s (X s idxC) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hup_cont := (continuousOn_uptakeC_comp hP hsol.continuousOn hsol.nonneg_on).mono hsub
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun s ↦ X s idxQC) (fun s ↦ uptakeC P s (X s idxC)) ht.1 countable_empty
    ((continuousOn_coord hsol.continuousOn idxQC).mono hsub)
    (fun s hs ↦ hasDerivAt_quotaC_of_le_QCMin hP hsol
      ⟨hs.1.1, hs.1.2.trans_le ht.2⟩ (hQC s ⟨hs.1.1, hs.1.2.trans_le ht.2⟩))
    (hup_cont.intervalIntegrable_of_Icc ht.1)
  linarith

/-- Quantitative short-time persistence of nitrogen limitation: whenever
$T \le (Q_{\mathrm{min}}^N - Q_N(0)) / M$, a solution on $[0, T]$ satisfies
$Q_N(t) \le Q_{\mathrm{min}}^N$ for all $t \in [0, T]$. -/
theorem quotaN_le_QNMin_of_short_horizon (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ X T) (hT : T ≤ (P.QNMin - X 0 idxQN) / M)
    {t : ℝ} (ht : t ∈ Icc 0 T) : X t idxQN ≤ P.QNMin := by
  have hM : 0 < M := hP.bound_pos
  have hderiv_le : ∀ s ∈ Ioo 0 T,
      ∃ d : ℝ, HasDerivAt (fun r ↦ X r idxQN - M * r) d s ∧ d ≤ 0 := by
    intro s hs
    have hds := hasDerivAt_coord (hsol.hasDerivAt hP hs) idxQN
    refine ⟨mucilageField P s (X s) idxQN - M,
      hds.sub (((hasDerivAt_id s).const_mul M).congr_deriv (mul_one M)), ?_⟩
    rw [idxQN_def, mucilageField_apply_2, ← idxN_def, ← idxQN_def, ← idxQC_def]
    have hN_nn := (hsol.nonneg_on s (Ioo_subset_Icc_self hs)).coord_nonneg idxN
    have hup : uptakeN P s (X s idxN) < M :=
      (uptakeN_le hP hs.1.le hN_nn).trans_lt (hP.VNmax_mem hs.1.le).2
    have hσN := consumptionRateN_nonneg hP hs.1.le (X s idxQC) (X s idxQN)
    have hτD := mul_nonneg (growthRateD_nonneg hP hs.1.le (X s idxQC) (X s idxQN))
      ((hsol.nonneg_on s (Ioo_subset_Icc_self hs)).coord_nonneg idxQN)
    linarith
  have hanti : AntitoneOn (fun r ↦ X r idxQN - M * r) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      ((continuousOn_coord hsol.continuousOn idxQN).sub
        (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs; obtain ⟨_, hd, _⟩ := hderiv_le s hs
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs; obtain ⟨d, hd, hd0⟩ := hderiv_le s hs
      exact hd.deriv ▸ hd0
  have hle : X t idxQN - M * t ≤ X 0 idxQN - M * 0 :=
    hanti (left_mem_Icc.mpr hsol.nonneg_end) ht ht.1
  have hMt : M * t ≤ P.QNMin - X 0 idxQN :=
    (mul_le_mul_of_nonneg_left (ht.2.trans hT) hM.le).trans_eq (mul_div_cancel₀ _ hM.ne')
  linarith

private lemma diatom_eq_mul_exp_neg_integral_core (hQCMin : 0 < P.QCMin) (hQNMin : 0 < P.QNMin)
    (hmD_cont : ContinuousOn P.mD (Ici 0)) (hsol : IsMucilageSolutionOn P X₀ X T)
    (hlim : ∀ s ∈ Ioo 0 T, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    X t idxD = X 0 idxD * Real.exp (-∫ s in (0 : ℝ)..t, (P.a + P.mD s)) := by
  let g : ℝ → ℝ := fun r ↦ P.a + P.mD (max r 0)
  have hg_cont : Continuous g :=
    continuous_const.add (hmD_cont.comp_continuous (continuous_id.max continuous_const)
      fun r ↦ le_max_right r 0)
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (g s) s :=
    fun s ↦ (hg_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
  let Φ : ℝ → ℝ := fun s ↦ X s idxD * Real.exp (G s)
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
    ((continuousOn_coord hsol.continuousOn idxD).mono (Icc_subset_Icc_right ht.2)).mul
      (Real.continuous_exp.comp hG_cont).continuousOn
  have hD_deriv := hasDerivAt_diatom_of_limited_weak hQCMin hQNMin hmD_cont hsol hlim
  have hΦ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt Φ 0 s := fun s hs ↦ by
    have hprod := (hD_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).mul ((hG_deriv s).exp)
    rw [show g s = P.a + P.mD s by simp [g, max_eq_left hs.1.le]] at hprod
    exact hprod.congr_deriv (by ring)
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le Φ (fun _ ↦ (0 : ℝ)) ht.1
    countable_empty hΦ_cont (fun s hs ↦ hΦ_deriv s hs.1) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hΦ0 : Φ 0 = X 0 idxD := by simp [Φ, G]
  have hΦt : X t idxD * Real.exp (G t) = X 0 idxD := by linarith
  have hGt : G t = ∫ s in (0 : ℝ)..t, (P.a + P.mD s) :=
    intervalIntegral.integral_congr fun s hs ↦ by simp [g, max_eq_left (uIcc_of_le ht.1 ▸ hs).1]
  calc X t idxD = (X t idxD * Real.exp (G t)) * Real.exp (-G t) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = X 0 idxD * Real.exp (-∫ s in (0 : ℝ)..t, (P.a + P.mD s)) := by rw [hΦt, hGt]

private lemma mul_a_le_integral_a_add_mD {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hmD_cont : ContinuousOn P.mD (Ici 0)) (hmD_nonneg : ∀ t ≥ 0, 0 ≤ P.mD t) :
    (t₂ - t₁) * P.a ≤ ∫ s in t₁..t₂, (P.a + P.mD s) ∧
      (∫ s in (0 : ℝ)..t₁, (P.a + P.mD s)) + ∫ s in t₁..t₂, (P.a + P.mD s) =
        ∫ s in (0 : ℝ)..t₂, (P.a + P.mD s) := by
  have hint_cont : ContinuousOn (fun s ↦ P.a + P.mD s) (Ici 0) := continuousOn_const.add hmD_cont
  have hsub₁₂ : Icc t₁ t₂ ⊆ Ici 0 := fun _ hs ↦ ht₁.trans hs.1
  have hint₀₁ : IntervalIntegrable (fun s ↦ P.a + P.mD s) volume 0 t₁ :=
    (hint_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁
  have hint₁₂ : IntervalIntegrable (fun s ↦ P.a + P.mD s) volume t₁ t₂ :=
    (hint_cont.mono hsub₁₂).intervalIntegrable_of_Icc ht₁₂
  have hle := intervalIntegral.integral_mono_on ht₁₂ (intervalIntegrable_const (μ := volume))
    hint₁₂ fun s hs ↦ le_add_of_nonneg_right (hmD_nonneg s (ht₁.trans hs.1))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact ⟨hle, intervalIntegral.integral_add_adjacent_intervals hint₀₁ hint₁₂⟩

/-- Exact diatom trajectory formula $D(t) = D(0) \exp(-\int_0^t (a + m_D(s)) \,\mathrm{d}s)$ on
$[0, T]$ when either $Q_N(s) \le Q_{\mathrm{min}}^N$ or $Q_C(s) \le Q_{\mathrm{min}}^C$ holds on
$(0, T)$. -/
theorem diatom_eq_mul_exp_neg_integral_of_limited (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ X T)
    (hlim : ∀ s ∈ Ioo 0 T, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    X t idxD = X 0 idxD * Real.exp (-∫ s in (0 : ℝ)..t, (P.a + P.mD s)) :=
  diatom_eq_mul_exp_neg_integral_core hP.QCMin_pos hP.QNMin_pos hP.continuousOn_mD hsol hlim ht

/-- Constant-mortality specialization $D(t) = D(0) \exp(-(a + m_{D,0}) t)$ on $[0, T]$ under
nitrogen or carbon limitation on $(0, T)$ when $m_D(s) = m_{D,0}$ across $[0, T]$. -/
theorem diatom_eq_mul_exp_of_limited_const_mD {mD₀ : ℝ} (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ X T)
    (hlim : ∀ s ∈ Ioo 0 T, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin)
    (hmD : ∀ s ∈ Icc 0 T, P.mD s = mD₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    X t idxD = X 0 idxD * Real.exp (-(P.a + mD₀) * t) := by
  rw [diatom_eq_mul_exp_neg_integral_of_limited hP hsol hlim ht]
  have hint : ∫ s in (0 : ℝ)..t, (P.a + P.mD s) = (P.a + mD₀) * t := by
    rw [intervalIntegral.integral_congr fun s hs ↦ show P.a + P.mD s = P.a + mD₀ by
      rw [hmD s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩],
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [hint, neg_mul]

/-- Monotone decrease of diatom biomass $D(t)$ on $[0, T]$ under nitrogen or carbon limitation on
$(0, T)$. -/
theorem diatom_antitoneOn_of_limited (hP : P.HasBounds M) (hsol : IsMucilageSolutionOn P X₀ X T)
    (hlim : ∀ s ∈ Ioo 0 T, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin) :
    AntitoneOn (fun t ↦ X t idxD) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂; dsimp only
  rw [diatom_eq_mul_exp_neg_integral_of_limited hP hsol hlim ht₁,
    diatom_eq_mul_exp_neg_integral_of_limited hP hsol hlim ht₂]
  obtain ⟨hle, hadj⟩ := mul_a_le_integral_a_add_mD ht₁.1 ht₁₂ hP.continuousOn_mD
    fun _ hs ↦ hP.mD_nonneg hs
  have h0 : 0 ≤ (t₂ - t₁) * P.a := mul_nonneg (sub_nonneg.mpr ht₁₂) hP.a_pos.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    ((hsol.nonneg_on 0 (left_mem_Icc.mpr hsol.nonneg_end)).coord_nonneg idxD)

/-- Strict decrease of diatom biomass $D(t)$ on $[0, T]$ under nitrogen or carbon limitation on
$(0, T)$ whenever $D(0) > 0$. -/
theorem diatom_strictAntiOn_of_limited (hP : P.HasBounds M) (hsol : IsMucilageSolutionOn P X₀ X T)
    (hlim : ∀ s ∈ Ioo 0 T, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin) (hD0 : 0 < X 0 idxD) :
    StrictAntiOn (fun t ↦ X t idxD) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂; dsimp only
  rw [diatom_eq_mul_exp_neg_integral_of_limited hP hsol hlim ht₁,
    diatom_eq_mul_exp_neg_integral_of_limited hP hsol hlim ht₂]
  obtain ⟨hle, hadj⟩ := mul_a_le_integral_a_add_mD ht₁.1 ht₁₂.le hP.continuousOn_mD
    fun _ hs ↦ hP.mD_nonneg hs
  have hpos : 0 < (t₂ - t₁) * P.a := mul_pos (sub_pos.mpr ht₁₂) hP.a_pos
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hD0

/-- Dilution-rate exponential upper bound $D(t) \le D(0) e^{-a t}$ on $[0, T]$ under nitrogen or
carbon limitation on $(0, T)$. -/
theorem diatom_le_mul_exp_neg_a_of_limited (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ X T)
    (hlim : ∀ s ∈ Ioo 0 T, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin)
    {t : ℝ} (ht : t ∈ Icc 0 T) : X t idxD ≤ X 0 idxD * Real.exp (-P.a * t) := by
  rw [diatom_eq_mul_exp_neg_integral_of_limited hP hsol hlim ht]
  obtain ⟨hle, _⟩ := mul_a_le_integral_a_add_mD le_rfl ht.1 hP.continuousOn_mD
    fun _ hs ↦ hP.mD_nonneg hs
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    ((hsol.nonneg_on 0 (left_mem_Icc.mpr hsol.nonneg_end)).coord_nonneg idxD)

/-- Convergence $D_0 e^{-a t} \to 0$ as $t \to +\infty$ for the nutrient-limitation diatom upper
bound when $a > 0$. -/
theorem tendsto_diatom_upper_bound_zero (ha : 0 < P.a) (D₀ : ℝ) :
    Tendsto (fun t ↦ D₀ * Real.exp (-P.a * t)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t ↦ Real.exp (-P.a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  simpa only [mul_zero] using hexp.const_mul D₀

/-- Global exact diatom trajectory formula
$D(t) = D(0) \exp(-\int_0^t (a + m_D(s)) \,\mathrm{d}s)$ for $t \ge 0$ under persistent
nitrogen or carbon limitation on $(0, +\infty)$. -/
theorem diatom_eq_mul_exp_neg_integral_of_limited_global (hQCMin : 0 < P.QCMin)
    (hQNMin : 0 < P.QNMin) (hmD_cont : ContinuousOn P.mD (Ici 0))
    (hsol : IsMucilageSolutionGlobal P X₀ X)
    (hlim : ∀ s > 0, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin) {t : ℝ} (ht : 0 ≤ t) :
    X t idxD = X 0 idxD * Real.exp (-∫ s in (0 : ℝ)..t, (P.a + P.mD s)) :=
  diatom_eq_mul_exp_neg_integral_core hQCMin hQNMin hmD_cont (hsol.on ht)
    (fun s hs ↦ hlim s hs.1) (right_mem_Icc.mpr ht)

/-- Global exponential upper bound $D(t) \le D(0) e^{-a t}$ for $t \ge 0$ under persistent
nitrogen or carbon limitation on $(0, +\infty)$ with nonnegative mortality $m_D(t) \ge 0$. -/
theorem diatom_le_mul_exp_neg_a_of_limited_global (hQCMin : 0 < P.QCMin) (hQNMin : 0 < P.QNMin)
    (hmD_cont : ContinuousOn P.mD (Ici 0)) (hmD_nonneg : ∀ t ≥ 0, 0 ≤ P.mD t)
    (hsol : IsMucilageSolutionGlobal P X₀ X)
    (hlim : ∀ s > 0, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin) {t : ℝ} (ht : 0 ≤ t) :
    X t idxD ≤ X 0 idxD * Real.exp (-P.a * t) := by
  rw [diatom_eq_mul_exp_neg_integral_of_limited_global hQCMin hQNMin hmD_cont hsol hlim ht]
  obtain ⟨hle, _⟩ := mul_a_le_integral_a_add_mD le_rfl ht hmD_cont hmD_nonneg
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    ((hsol.nonneg_on le_rfl).coord_nonneg idxD)

/-- Asymptotic extinction $D(t) \to 0$ as $t \to +\infty$ for any global solution remaining under
nitrogen or carbon limitation on $(0, +\infty)$ with positive dilution rate $a > 0$ and
nonnegative continuous mortality $m_D(t) \ge 0$. -/
theorem tendsto_diatom_zero_of_limited_global (ha : 0 < P.a) (hQCMin : 0 < P.QCMin)
    (hQNMin : 0 < P.QNMin) (hmD_cont : ContinuousOn P.mD (Ici 0))
    (hmD_nonneg : ∀ t ≥ 0, 0 ≤ P.mD t) (hsol : IsMucilageSolutionGlobal P X₀ X)
    (hlim : ∀ s > 0, X s idxQN ≤ P.QNMin ∨ X s idxQC ≤ P.QCMin) :
    Tendsto (fun t ↦ X t idxD) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_diatom_upper_bound_zero ha (X 0 idxD)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hsol.nonneg_on ht).coord_nonneg idxD
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact diatom_le_mul_exp_neg_a_of_limited_global hQCMin hQNMin hmD_cont hmD_nonneg hsol hlim ht
end NutrientLimitation

/-! ## 4. Intended-Domain Sub-Threshold and Nutrient-Starved Trajectory Witnesses -/

section NonVacuity

/-- Sub-threshold chemostat trajectory $X(t) = (1, 1, t, t, 0, 0)$ on $[0, 1/2]$ for
`steadyChemostatParamVec`, witnessing linear Michaelis–Menten quota accumulation below
$Q_{\mathrm{min}}^N = Q_{\mathrm{min}}^C = 1/2$. -/
noncomputable def subthresholdUptakeSol (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1, 1, t, t, 0, 0]
theorem subthresholdUptakeSol_def (t : ℝ) :
    subthresholdUptakeSol t = WithLp.toLp 2 ![1, 1, t, t, 0, 0] := by rfl
@[simp] theorem subthresholdUptakeSol_apply (t : ℝ) (i : Fin 6) :
    subthresholdUptakeSol t i = (![1, 1, t, t, 0, 0] : Fin 6 → ℝ) i := by rfl

/-- The trajectory `subthresholdUptakeSol` is a nonnegative solution on $[0, 1/2]$ for
`MucilageParameters.ofConst steadyChemostatParamVec` satisfying both
$Q_N(s) \le Q_{\mathrm{min}}^N$ and $Q_C(s) \le Q_{\mathrm{min}}^C$ on $(0, 1/2)$. -/
theorem isMucilageSolutionOn_subthresholdUptakeSol :
    IsMucilageSolutionOn (MucilageParameters.ofConst steadyChemostatParamVec)
      (subthresholdUptakeSol 0) subthresholdUptakeSol (1 / 2) ∧
      ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
        subthresholdUptakeSol s idxQN ≤
            (MucilageParameters.ofConst steadyChemostatParamVec).QNMin ∧
          subthresholdUptakeSol s idxQC ≤
            (MucilageParameters.ofConst steadyChemostatParamVec).QCMin := by
  have hP : (MucilageParameters.ofConst steadyChemostatParamVec).HasBounds 3 :=
    hasBounds_ofConst_of_mem_paramBox (by norm_num) steadyChemostatParamVec_mem_paramBox
  refine ⟨(isMucilageSolutionOn_iff_hasDerivAt hP (by norm_num)).mpr ⟨?_, rfl, ?_, ?_⟩, ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
    fin_cases i <;> dsimp <;> first | exact continuousOn_const | exact continuousOn_id
  · intro t ht; rw [isNonnegState_iff]; intro i; fin_cases i <;> simp [ht.1]
  · intro t ht
    have haux1 : auxA (1 / 2) t (1 / 2) t = 0 := auxA_eq_zero_of_le_left (by norm_num) ht.2.le
    have haux2 : auxA (1 / 2) t (max t 0) t = 0 := auxA_eq_zero_of_le_left (by norm_num) ht.2.le
    have hderiv : HasDerivAt (fun s : ℝ ↦ (![1, 1, s, s, 0, 0] : Fin 6 → ℝ))
        (![0, 0, 1, 1, 0, 0] : Fin 6 → ℝ) t := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i <;> dsimp <;> first | exact hasDerivAt_const _ _ | exact hasDerivAt_id t
    have hL : HasDerivAt subthresholdUptakeSol (WithLp.toLp 2 ![0, 0, 1, 1, 0, 0]) t :=
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 6 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hderiv
    refine hL.congr_deriv ?_; ext i
    fin_cases i <;> simp [uptakeN_def, uptakeC_def, growthRateD_def, secretionRateM_def,
      consumptionRateN_def, consumptionRateM_def, consumptionRateC_def,
      steadyChemostatParamVec_def] <;> norm_num [haux1, haux2]
  · intro s hs
    simp only [steadyChemostatParamVec_def, subthresholdUptakeSol_apply, idxQN_def, idxQC_def,
      MucilageParameters.ofConst_QNMin, MucilageParameters.ofConst_QCMin]
    constructor <;> dsimp <;> linarith [hs.2]

/-- Nutrient-starved chemostat parameter set ($N_{\mathrm{in}} = C_{\mathrm{in}} = 0$, $a = 1$,
$m_D = 1$, $Q_{\mathrm{min}}^C = Q_{\mathrm{min}}^N = 1$) admitting a global positive-biomass
trajectory under permanent nutrient limitation. -/
noncomputable def starvedChemostatParams : MucilageParameters where
  a := 1; QCMin := 1; QNMin := 1; α := 1
  Nin := fun _ ↦ 0; Cin := fun _ ↦ 0; VNmax := fun _ ↦ 1; KN := fun _ ↦ 1
  VCmax := fun _ ↦ 1; KC := fun _ ↦ 1; μD := fun _ ↦ 1; μM := fun _ ↦ 1
  θD := fun _ ↦ 1; θM := fun _ ↦ 1; mD := fun _ ↦ 1
theorem starvedChemostatParams_def : starvedChemostatParams =
    { a := 1, QCMin := 1, QNMin := 1, α := 1,
      Nin := fun _ ↦ 0, Cin := fun _ ↦ 0, VNmax := fun _ ↦ 1, KN := fun _ ↦ 1,
      VCmax := fun _ ↦ 1, KC := fun _ ↦ 1, μD := fun _ ↦ 1, μM := fun _ ↦ 1,
      θD := fun _ ↦ 1, θM := fun _ ↦ 1, mD := fun _ ↦ 1 } := by rfl

/-- Closed-form global nutrient-starved trajectory $X(t) = (0, 0, 0, 1/2, e^{-2 t}, 0)$ with
positive initial diatom biomass $D(0) = 1 > 0$. -/
noncomputable def starvedChemostatSol (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![0, 0, 0, 1 / 2, Real.exp (-2 * t), 0]
theorem starvedChemostatSol_def (t : ℝ) :
    starvedChemostatSol t = WithLp.toLp 2 ![0, 0, 0, 1 / 2, Real.exp (-2 * t), 0] := by rfl
@[simp] theorem starvedChemostatSol_apply (t : ℝ) (i : Fin 6) :
    starvedChemostatSol t i = (![0, 0, 0, 1 / 2, Real.exp (-2 * t), 0] : Fin 6 → ℝ) i := by rfl

/-- Joint satisfiability witness for `tendsto_diatom_zero_of_limited_global`:
`starvedChemostatSol` is a global nonnegative solution with $D(0) = 1 > 0$ under persistent
nutrient limitation whose diatom concentration converges to $0$ as $t \to +\infty$. -/
theorem isMucilageSolutionGlobal_starvedChemostat :
    IsMucilageSolutionGlobal starvedChemostatParams
      (starvedChemostatSol 0) starvedChemostatSol ∧
      0 < starvedChemostatSol 0 idxD ∧
      (∀ s > 0, starvedChemostatSol s idxQN ≤ starvedChemostatParams.QNMin ∨
        starvedChemostatSol s idxQC ≤ starvedChemostatParams.QCMin) ∧
      Tendsto (fun t ↦ starvedChemostatSol t idxD) atTop (𝓝 0) := by
  have hderiv_all : ∀ t : ℝ, HasDerivAt starvedChemostatSol
      (mucilageField starvedChemostatParams t (starvedChemostatSol t)) t := fun t ↦ by
    have haux1 : auxA 1 (1 / 2) 1 0 = 0 := auxA_eq_zero_of_le_left (by norm_num) (by norm_num)
    have haux2 : auxA 1 (1 / 2) 0 (1 / 2) = 0 :=
      auxA_eq_zero_of_le_left (by norm_num) (by norm_num)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa only [id_eq, mul_comm (Real.exp (-2 * t)) (-2)] using
        (((hasDerivAt_id t).const_mul (-2 : ℝ)).congr_deriv (mul_one (-2))).exp
    have hpi : HasDerivAt (fun s : ℝ ↦ (![0, 0, 0, 1 / 2, Real.exp (-2 * s), 0] : Fin 6 → ℝ))
        (![0, 0, 0, 0, -2 * Real.exp (-2 * t), 0] : Fin 6 → ℝ) t := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i <;> dsimp <;> first | exact hasDerivAt_const _ _ | exact hexp
    have hL : HasDerivAt starvedChemostatSol
        (WithLp.toLp 2 ![0, 0, 0, 0, -2 * Real.exp (-2 * t), 0]) t :=
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 6 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    refine hL.congr_deriv ?_; ext i
    fin_cases i <;> simp [uptakeN_def, uptakeC_def, growthRateD_def, secretionRateM_def,
      consumptionRateN_def, consumptionRateM_def, consumptionRateC_def,
      starvedChemostatParams_def] <;> norm_num [haux1, haux2]
  have hsol : IsMucilageSolutionGlobal starvedChemostatParams
      (starvedChemostatSol 0) starvedChemostatSol := by
    rw [isMucilageSolutionGlobal_iff]; intro T hT; rw [isMucilageSolutionOn_iff]
    have hcd : ContDiff ℝ 1 starvedChemostatSol := by
      refine (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 6 ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
      fin_cases i <;> dsimp <;>
        first | exact contDiff_const
              | exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_fun_id)
    refine ⟨hT, rfl, fun s _ ↦ isNonnegState_iff.mpr fun i ↦ ?_,
      hcd.contDiffOn.absolutelyContinuousOnInterval, Filter.Eventually.of_forall hderiv_all⟩
    fin_cases i <;> simp [(Real.exp_pos _).le]
  have hlim : ∀ s > 0, starvedChemostatSol s idxQN ≤ starvedChemostatParams.QNMin ∨
      starvedChemostatSol s idxQC ≤ starvedChemostatParams.QCMin := fun s _ ↦
    Or.inl (by simp [starvedChemostatParams_def, idxQN_def])
  refine ⟨hsol, by simp [idxD_def], hlim,
    tendsto_diatom_zero_of_limited_global (by simp [starvedChemostatParams_def])
      (by simp [starvedChemostatParams_def]) (by simp [starvedChemostatParams_def])
      (by rw [starvedChemostatParams_def]; exact continuousOn_const)
      (fun _ _ ↦ by simp [starvedChemostatParams_def]) hsol hlim⟩

end NonVacuity
end Papers.arxiv_2301_03476
