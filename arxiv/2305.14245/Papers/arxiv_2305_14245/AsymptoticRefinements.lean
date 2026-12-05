module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14245.Defs
public import Papers.arxiv_2305_14245.PolesAndMoments
public import Papers.arxiv_2305_14245.Optimisation
public import Papers.arxiv_2305_14245.OptimalRates
public import Papers.arxiv_2305_14245.SmallDisorderAsymptotics
public import Papers.arxiv_2305_14245.TrueOptimalAsymptotics

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Asymptotic Refinements for Optimal First Passage Time and Pole Divergence

Refined asymptotic analysis for Appendix E (`ap:asymp-MFPT`) of
`draft-njp-3.tex` (`arXiv:2305.14245v2`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_14245

open Asymptotics Filter Set
open scoped Topology

/-! ### 1. Continuity of Optimal MFPT Rates at $p = 1/2$ -/

private lemma mfptPlus_eq_split {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mfptPlus a b = (Real.cosh a - 1) / a ^ 2 + Real.sinh a / (a * b) := by
  rw [mfptPlus_def]; field_simp [ha, hb]; ring

private lemma mfptPlus_ge_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : b⁻¹ ≤ mfptPlus a b := by
  rw [mfptPlus_eq_split ha.ne' hb.ne']
  have hc := div_nonneg (sub_nonneg.mpr (Real.one_le_cosh a)) (sq_nonneg a)
  have hs : b⁻¹ ≤ Real.sinh a / (a * b) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hb (mul_pos ha hb), one_mul]
    exact mul_le_mul_of_nonneg_right (sinh_ge_self ha.le) hb.le
  linarith

private lemma mfptPlus_ge_exp_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.exp a / 2 - 1) / a ^ 2 ≤ mfptPlus a b := by
  rw [mfptPlus_eq_split ha.ne' hb.ne']
  have hc : Real.exp a / 2 ≤ Real.cosh a := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-a)]
  linarith [div_le_div_of_nonneg_right (sub_le_sub_right hc 1) (sq_nonneg a),
    div_nonneg (Real.sinh_pos_iff.mpr ha).le (mul_pos ha hb).le]

private lemma mfpt_coord_box_bound (p a b M₀ R₀ R : ℝ) (hp0 : 1 / 4 < p) (hp1 : p < 3 / 4)
    (ha : 0 < a) (hb : 0 < b) (hM₀ : 0 < M₀)
    (hR₀ : ∀ x, R₀ ≤ x → 4 * M₀ < (Real.exp x / 2 - 1) / x ^ 2)
    (hRR : R₀ ≤ R) (hle : mfptEnsemble p a b ≤ M₀) : 1 / (4 * M₀) ≤ b ∧ b ≤ R := by
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt; rw [one_div] at hlt
    have hinv := (lt_inv_comm₀ hb (by positivity : 0 < 4 * M₀)).mp hlt
    have h1 := mul_pos h1p_pos (mfptPlus_pos hb ha)
    have h2 := (by linarith [mul_lt_mul_of_pos_right hp0 hM₀] : M₀ < p * (4 * M₀)).trans
      (mul_lt_mul_of_pos_left hinv hp_pos)
    have h3 := mul_le_mul_of_nonneg_left (mfptPlus_ge_inv ha hb) hp_pos.le
    rw [mfptEnsemble_apply] at hle; linarith
  · by_contra hgt; push Not at hgt
    have h1 := mul_pos hp_pos (mfptPlus_pos ha hb)
    have h2 := (by linarith [mul_lt_mul_of_pos_right (by linarith : 1 / 4 < 1 - p) hM₀] :
      M₀ < (1 - p) * (4 * M₀)).trans (mul_lt_mul_of_pos_left (hR₀ b (hRR.trans hgt.le)) h1p_pos)
    have h3 := mul_le_mul_of_nonneg_left (mfptPlus_ge_exp_div hb ha) h1p_pos.le
    rw [mfptEnsemble_apply] at hle; linarith

private lemma continuousOn_mfptPlus_pos :
    ContinuousOn (fun q : ℝ × ℝ ↦ mfptPlus q.1 q.2) (Ioi 0 ×ˢ Ioi 0) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ (Real.cosh q.1 - 1) / q.1 ^ 2) (Ioi 0 ×ˢ Ioi 0) :=
    ((Real.continuous_cosh.comp continuous_fst).sub continuous_const).continuousOn.div
      (continuous_fst.pow 2).continuousOn fun q hq ↦ pow_ne_zero 2 (mem_Ioi.mp hq.1).ne'
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ Real.sinh q.1 / (q.1 * q.2)) (Ioi 0 ×ˢ Ioi 0) :=
    (Real.continuous_sinh.comp continuous_fst).continuousOn.div
      (continuous_fst.mul continuous_snd).continuousOn fun q hq ↦
        mul_ne_zero (mem_Ioi.mp hq.1).ne' (mem_Ioi.mp hq.2).ne'
  exact (h1.add h2).congr fun q hq ↦
    mfptPlus_eq_split (mem_Ioi.mp hq.1).ne' (mem_Ioi.mp hq.2).ne'

private lemma tendsto_optimalMfptRates_prod_half :
    Tendsto (fun δp : ℝ ↦
      (optimalMfptAlphaPlus (1 / 2 + δp), optimalMfptAlphaMinus (1 / 2 + δp)))
      (𝓝 0) (𝓝 (optimalHomogeneousRate, optimalHomogeneousRate)) := by
  let αh := optimalHomogeneousRate
  have hαh_pos : 0 < αh := by linarith [optimalHomogeneousRate_mem_Ioo.1]
  let M₀ := mfptSymm αh αh
  have hM₀_pos : 0 < M₀ := by
    dsimp only [M₀]; rw [mfptSymm_def]; linarith [mfptPlus_pos hαh_pos hαh_pos]
  have hexp_top : Tendsto (fun x : ℝ ↦ (Real.exp x / 2 - 1) / x ^ 2) atTop atTop := by
    have h1 := (Real.tendsto_exp_div_pow_atTop 2).atTop_div_const zero_lt_two
    have h2 : Tendsto (fun x : ℝ ↦ -(x ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).neg
    refine (h1.atTop_add h2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']; ring
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hexp_top.eventually_gt_atTop (4 * M₀))
  let δ := min (αh / 2) (1 / (4 * M₀)); let R := max (2 * αh) R₀
  have hδ_pos : 0 < δ := by positivity
  let K : Set (ℝ × ℝ) := Icc δ R ×ˢ Icc δ R
  have hK_sub : K ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun _ hq ↦ ⟨lt_of_lt_of_le hδ_pos hq.1.1, lt_of_lt_of_le hδ_pos hq.2.1⟩
  have hdiag : ∀ p : ℝ, mfptEnsemble p αh αh = M₀ := fun p ↦ by
    rw [mfptEnsemble_diag hαh_pos p, ← mfptEnsemble_diag hαh_pos (1 / 2), mfptEnsemble_apply]
    dsimp only [M₀]; rw [mfptSymm_def]; ring
  have hmemK : ∀ δp : ℝ, |δp| < 1 / 4 →
      (optimalMfptAlphaPlus (1 / 2 + δp), optimalMfptAlphaMinus (1 / 2 + δp)) ∈ K := by
    intro δp hδp; rw [abs_lt] at hδp
    obtain ⟨ha, hb, _, _⟩ := optimalMfptRates_spec (p := 1 / 2 + δp) (by linarith) (by linarith)
    have hle : mfptEnsemble (1 / 2 + δp)
        (optimalMfptAlphaPlus (1 / 2 + δp)) (optimalMfptAlphaMinus (1 / 2 + δp)) ≤ M₀ := by
      have hopt := optimalMfpt_le (p := 1 / 2 + δp) (by linarith) (by linarith) hαh_pos hαh_pos
      rw [optimalMfpt_def] at hopt; linarith [hdiag (1 / 2 + δp)]
    have hb_bd := mfpt_coord_box_bound (1 / 2 + δp)
      (optimalMfptAlphaPlus (1 / 2 + δp)) (optimalMfptAlphaMinus (1 / 2 + δp)) M₀ R₀ R
      (by linarith) (by linarith) ha hb hM₀_pos hR₀ (le_max_right _ _) hle
    have ha_bd := mfpt_coord_box_bound (1 - (1 / 2 + δp))
      (optimalMfptAlphaMinus (1 / 2 + δp)) (optimalMfptAlphaPlus (1 / 2 + δp)) M₀ R₀ R
      (by linarith) (by linarith) hb ha hM₀_pos hR₀ (le_max_right _ _) (by rwa [mfptEnsemble_symm])
    exact ⟨⟨(min_le_right _ _).trans ha_bd.1, ha_bd.2⟩,
      ⟨(min_le_right _ _).trans hb_bd.1, hb_bd.2⟩⟩
  have hcont_sw : ContinuousOn (fun q : ℝ × ℝ ↦ mfptPlus q.2 q.1) (Ioi 0 ×ˢ Ioi 0) :=
    continuousOn_mfptPlus_pos.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩
  have hcont_symm : ContinuousOn (fun q : ℝ × ℝ ↦ mfptSymm q.1 q.2) (Ioi 0 ×ˢ Ioi 0) :=
    ((continuousOn_mfptPlus_pos.add hcont_sw).div_const 2).congr fun q _ ↦ by
      dsimp only [Pi.add_apply]; exact mfptSymm_def q.1 q.2
  have hcont_anti : ContinuousOn (fun q : ℝ × ℝ ↦ mfptAnti q.1 q.2) (Ioi 0 ×ˢ Ioi 0) :=
    (continuousOn_mfptPlus_pos.sub hcont_sw).congr fun q _ ↦ by
      dsimp only [Pi.sub_apply]; exact mfptAnti_def q.1 q.2
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hK_compact.exists_bound_of_continuousOn (hcont_anti.mono hK_sub)
  set C := max C₀ 1; have hC_pos : 0 < C := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  let K_out : Set (ℝ × ℝ) := K ∩ {q : ℝ × ℝ | ε ≤ dist q (αh, αh)}
  by_cases hne : K_out.Nonempty
  · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := IsCompact.exists_isMinOn
      (hK_compact.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const)))
      hne (hcont_symm.mono (Set.inter_subset_left.trans hK_sub))
    have hq₀_pos := hK_sub hq₀_mem.1
    have hq₀_ne : q₀ ≠ (αh, αh) := fun h ↦ by
      have h0 : ε ≤ dist q₀ (αh, αh) := hq₀_mem.2; rw [h, dist_self] at h0; linarith
    set η := mfptSymm q₀.1 q₀.2 - M₀
    have hη_pos : 0 < η := sub_pos.mpr (mfptSymm_unique_globalMin hq₀_pos.1 hq₀_pos.2 hq₀_ne)
    refine Filter.eventually_of_mem
      (Metric.ball_mem_nhds 0 (by positivity : 0 < min (1 / 4) (η / (2 * C)))) fun δp hδp ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδp
    have hq_mem := hmemK δp (lt_of_lt_of_le hδp (min_le_left _ _))
    by_contra hnot; push Not at hnot
    set a := optimalMfptAlphaPlus (1 / 2 + δp); set b := optimalMfptAlphaMinus (1 / 2 + δp)
    have hsymm_lb : M₀ + η ≤ mfptSymm a b := by
      have hm := hq₀_min ⟨hq_mem, hnot⟩; change mfptSymm q₀.1 q₀.2 ≤ mfptSymm a b at hm; linarith
    have h14 := abs_lt.mp (lt_of_lt_of_le hδp (min_le_left _ _))
    have hens_ub : mfptEnsemble (1 / 2 + δp) a b ≤ M₀ := by
      have hopt := optimalMfpt_le (p := 1 / 2 + δp) (by linarith) (by linarith) hαh_pos hαh_pos
      rw [optimalMfpt_def] at hopt; linarith [hdiag (1 / 2 + δp)]
    have hprod_lt : |mfptAnti a b| * |δp| < η / 2 := calc
      |mfptAnti a b| * |δp| ≤ C * |δp| :=
        mul_le_mul_of_nonneg_right ((hC₀ (a, b) hq_mem).trans (le_max_left _ _)) (abs_nonneg _)
      _ < C * (η / (2 * C)) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hδp (min_le_right _ _)) hC_pos
      _ = η / 2 := by field_simp [hC_pos.ne']
    rw [mfptEnsemble_eq_symm_add_anti] at hens_ub
    have habs := neg_le_abs (mfptAnti a b * δp); rw [abs_mul] at habs; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
      fun δp hδp ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδp
    by_contra hnot; push Not at hnot
    have hmem : (optimalMfptAlphaPlus (1 / 2 + δp), optimalMfptAlphaMinus (1 / 2 + δp)) ∈
      K_out := ⟨hmemK δp hδp, hnot⟩
    rwa [hne] at hmem

/-- Continuity of the true MFPT-optimal resetting rates $(\widetilde{\alpha}_+(p),
\widetilde{\alpha}_-(p))$ at $p = 1/2$, converging to $\widetilde{\alpha}_{\mathrm{h}}$
(Appendix E, `ap:asymp-MFPT`). -/
theorem tendsto_optimalMfptRates_half :
    Tendsto (fun δp ↦ optimalMfptAlphaPlus (1 / 2 + δp)) (𝓝 0) (𝓝 optimalHomogeneousRate) ∧
      Tendsto (fun δp ↦ optimalMfptAlphaMinus (1 / 2 + δp)) (𝓝 0) (𝓝 optimalHomogeneousRate) :=
  ⟨(continuous_fst.tendsto _).comp tendsto_optimalMfptRates_prod_half,
    (continuous_snd.tendsto _).comp tendsto_optimalMfptRates_prod_half⟩

/-! ### 2. Near-$p = 1/2$ Asymptotic Expansions for True Optimal Rates and Optimal MFPT -/

private def d1F (x y : ℝ) : ℝ :=
  (x * Real.sinh x - 2 * (Real.cosh x - 1)) / x ^ 3 + (x * Real.cosh x - Real.sinh x) / (x ^ 2 * y)
private def d2F (x y : ℝ) : ℝ := -Real.sinh x / (x * y ^ 2)
private def d11F (x y : ℝ) : ℝ :=
  (x ^ 2 * Real.cosh x - 4 * x * Real.sinh x + 6 * (Real.cosh x - 1)) / x ^ 4 +
    (x ^ 2 * Real.sinh x - 2 * x * Real.cosh x + 2 * Real.sinh x) / (x ^ 3 * y)
private def d12F (x y : ℝ) : ℝ := -(x * Real.cosh x - Real.sinh x) / (x ^ 2 * y ^ 2)
private def d22F (x y : ℝ) : ℝ := 2 * Real.sinh x / (x * y ^ 3)
private def symmD1 (x y : ℝ) : ℝ := (d1F x y + d2F y x) / 2
private def antiD1 (x y : ℝ) : ℝ := d1F x y - d2F y x

private lemma hasDerivAt_mfptPlus_comp {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hu0 : u t ≠ 0) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s ↦ mfptPlus (u s) (v s)) (u' * d1F (u t) (v t) + v' * d2F (u t) (v t)) t := by
  have h1 := (((Real.hasDerivAt_cosh _).comp t hu).sub_const 1).div (hu.pow 2) (pow_ne_zero 2 hu0)
  have h2 := ((Real.hasDerivAt_sinh _).comp t hu).div (hu.mul hv) (mul_ne_zero hu0 hv0)
  have hev : (fun s ↦ (Real.cosh (u s) - 1) / u s ^ 2 + Real.sinh (u s) / (u s * v s)) =ᶠ[𝓝 t]
      fun s ↦ mfptPlus (u s) (v s) := by
    filter_upwards [hu.continuousAt.eventually (eventually_ne_nhds hu0),
      hv.continuousAt.eventually (eventually_ne_nhds hv0)] with s hs1 hs2
    exact (mfptPlus_eq_split hs1 hs2).symm
  refine ((h1.add h2).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  dsimp only [d1F, d2F]; norm_num; field_simp [hu0, hv0]; ring

private lemma hasDerivAt_mfptEnsemble_comp (δp : ℝ) {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hu0 : u t ≠ 0) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s ↦ mfptEnsemble (1 / 2 + δp) (u s) (v s))
      (u' * (symmD1 (u t) (v t) + δp * antiD1 (u t) (v t)) +
        v' * (symmD1 (v t) (u t) - δp * antiD1 (v t) (u t))) t := by
  have hA := hasDerivAt_mfptPlus_comp hu hv hu0 hv0
  have hB := hasDerivAt_mfptPlus_comp hv hu hv0 hu0
  refine (((hA.add hB).div_const 2).add ((hA.sub hB).const_mul δp)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply]
      rw [mfptEnsemble_eq_symm_add_anti, mfptSymm_def, mfptAnti_def]; ring)
    |>.congr_deriv ?_
  dsimp only [symmD1, antiD1]; ring

private lemma hasDerivAt_d1F_comp {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hu0 : u t ≠ 0) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s ↦ d1F (u s) (v s)) (u' * d11F (u t) (v t) + v' * d12F (u t) (v t)) t := by
  have hn1 := (hu.mul ((Real.hasDerivAt_sinh _).comp t hu)).sub
    ((((Real.hasDerivAt_cosh _).comp t hu).sub_const 1).const_mul 2)
  have hn2 := (hu.mul ((Real.hasDerivAt_cosh _).comp t hu)).sub ((Real.hasDerivAt_sinh _).comp t hu)
  refine ((hn1.div (hu.pow 3) (pow_ne_zero 3 hu0)).add
    (hn2.div ((hu.pow 2).mul hv) (mul_ne_zero (pow_ne_zero 2 hu0) hv0))).congr_deriv ?_
  dsimp only [d11F, d12F]; norm_num; field_simp [hu0, hv0]; ring

private lemma hasDerivAt_d2F_comp {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hu0 : u t ≠ 0) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s ↦ d2F (u s) (v s)) (u' * d12F (u t) (v t) + v' * d22F (u t) (v t)) t := by
  refine (((Real.hasDerivAt_sinh _).comp t hu).neg.div (hu.mul (hv.pow 2))
    (mul_ne_zero hu0 (pow_ne_zero 2 hv0))).congr_deriv ?_
  dsimp only [d12F, d22F]; norm_num; field_simp [hu0, hv0]; ring

private lemma seg_mem_box {a b : ℝ} {q₁ q₂ : ℝ × ℝ}
    (hq₁ : q₁ ∈ Icc a b ×ˢ Icc a b) (hq₂ : q₂ ∈ Icc a b ×ˢ Icc a b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (q₁.1 + t * (q₂.1 - q₁.1), q₁.2 + t * (q₂.2 - q₁.2)) ∈ Icc a b ×ˢ Icc a b := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [hq₁.1.1, hq₁.1.2, hq₁.2.1, hq₁.2.2, hq₂.1.1, hq₂.1.2, hq₂.2.1, hq₂.2.2, ht.1, ht.2]

private lemma seg_diff_le {q₁ q₂ : ℝ × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(q₁.1 + t * (q₂.1 - q₁.1)) - q₁.1| + |(q₁.2 + t * (q₂.2 - q₁.2)) - q₁.2| ≤
      |q₂.1 - q₁.1| + |q₂.2 - q₁.2| := by
  have hta : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  simpa [add_sub_cancel_left, abs_mul] using add_le_add
    (mul_le_mul_of_nonneg_right hta (abs_nonneg (q₂.1 - q₁.1)))
    (mul_le_mul_of_nonneg_right hta (abs_nonneg (q₂.2 - q₁.2)))

private lemma box_lipschitz_of_contDiffOn (a b : ℝ) (ha : 0 < a)
    {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ 1 G (Ioi 0 ×ˢ Ioi 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q₁ ∈ Icc a b ×ˢ Icc a b, ∀ q₂ ∈ Icc a b ×ˢ Icc a b,
      |G q₂ - G q₁| ≤ L * (|q₂.1 - q₁.1| + |q₂.2 - q₁.2|) := by
  have hB_sub : Icc a b ×ˢ Icc a b ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun _ hq ↦ ⟨lt_of_lt_of_le ha hq.1.1, lt_of_lt_of_le ha hq.2.1⟩
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hG.continuousOn_fderiv_of_isOpen hopen le_rfl).mono hB_sub)
  refine ⟨max C 0, le_max_right C 0, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  have hmv := ((convex_Icc a b).prod (convex_Icc a b)).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hq ↦ (hG.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds (hB_sub hq)))
    (fun q hq ↦ (hC q hq).trans (le_max_left C 0)) hq₁ hq₂
  rw [Real.norm_eq_abs] at hmv
  have hnorm_le : ‖q₂ - q₁‖ ≤ |q₂.1 - q₁.1| + |q₂.2 - q₁.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  exact hmv.trans (mul_le_mul_of_nonneg_left hnorm_le (le_max_right C 0))

private lemma box_taylor2_of_seg_deriv (a b : ℝ) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ Icc a b ×ˢ Icc a b)
    (G Gx Gy : ℝ × ℝ → ℝ) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hGx : ∀ q ∈ Icc a b ×ˢ Icc a b, |Gx q - Gx q₀| ≤ L₁ * (|q.1 - q₀.1| + |q.2 - q₀.2|))
    (hGy : ∀ q ∈ Icc a b ×ˢ Icc a b, |Gy q - Gy q₀| ≤ L₂ * (|q.1 - q₀.1| + |q.2 - q₀.2|))
    (hseg : ∀ q ∈ Icc a b ×ˢ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ G (q₀.1 + s * (q.1 - q₀.1), q₀.2 + s * (q.2 - q₀.2)))
        ((q.1 - q₀.1) * Gx (q₀.1 + t * (q.1 - q₀.1), q₀.2 + t * (q.2 - q₀.2)) +
          (q.2 - q₀.2) * Gy (q₀.1 + t * (q.1 - q₀.1), q₀.2 + t * (q.2 - q₀.2))) t) :
    ∀ q ∈ Icc a b ×ˢ Icc a b,
      |G q - G q₀ - (Gx q₀ * (q.1 - q₀.1) + Gy q₀ * (q.2 - q₀.2))| ≤
        (L₁ + L₂) * (|q.1 - q₀.1| + |q.2 - q₀.2|) ^ 2 := by
  intro q hq; set dx := q.1 - q₀.1; set dy := q.2 - q₀.2
  let γ : ℝ → ℝ × ℝ := fun t ↦ (q₀.1 + t * dx, q₀.2 + t * dy)
  let h : ℝ → ℝ := fun t ↦ G (γ t) - G q₀ - (Gx q₀ * (t * dx) + Gy q₀ * (t * dy))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt h (dx * (Gx (γ t) - Gx q₀) + dy * (Gy (γ t) - Gy q₀)) (Icc 0 1) t := by
    intro t ht
    have hl : HasDerivAt (fun s ↦ G q₀ + (Gx q₀ * (s * dx) + Gy q₀ * (s * dy)))
        (Gx q₀ * dx + Gy q₀ * dy) t :=
      ((hasDerivAt_const t (G q₀)).add ((((hasDerivAt_id' t).mul_const dx).const_mul
        (Gx q₀)).add (((hasDerivAt_id' t).mul_const dy).const_mul (Gy q₀)))).congr_deriv
        (by ring)
    exact (((hseg q hq t ht).sub hl).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [h, γ, dx, dy, Pi.sub_apply]; ring)).congr_deriv (by ring) |>.hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖dx * (Gx (γ t) - Gx q₀) + dy * (Gy (γ t) - Gy q₀)‖ ≤ (L₁ + L₂) * (|dx| + |dy|) ^ 2 := by
    intro t ht; have hm := seg_mem_box hq₀ hq ht; have hs := seg_diff_le (q₁ := q₀) (q₂ := q) ht
    have hx := (hGx (γ t) hm).trans (mul_le_mul_of_nonneg_left hs hL₁)
    have hy := (hGy (γ t) hm).trans (mul_le_mul_of_nonneg_left hs hL₂)
    rw [Real.norm_eq_abs]
    calc |dx * (Gx (γ t) - Gx q₀) + dy * (Gy (γ t) - Gy q₀)|
        ≤ |dx| * |Gx (γ t) - Gx q₀| + |dy| * |Gy (γ t) - Gy q₀| := by
          rw [← abs_mul dx, ← abs_mul dy]; exact abs_add_le _ _
      _ ≤ (|dx| + |dy|) * (L₁ * (|dx| + |dy|)) + (|dx| + |dy|) * (L₂ * (|dx| + |dy|)) :=
          add_le_add (mul_le_mul (le_add_of_nonneg_right (abs_nonneg dy)) hx (abs_nonneg _)
            (by positivity)) (mul_le_mul (le_add_of_nonneg_left (abs_nonneg dx)) hy (abs_nonneg _)
            (by positivity))
      _ = (L₁ + L₂) * (|dx| + |dy|) ^ 2 := by ring
  have hmv := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [show h 0 = 0 by simp [h, γ], show h 1 = G q - G q₀ - (Gx q₀ * dx + Gy q₀ * dy) by
    simp [h, γ, dx, dy], Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  simpa only [sub_zero, abs_one, mul_one] using hmv

private lemma cd_fst : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.1) (Ioi 0 ×ˢ Ioi 0) :=
  contDiff_fst.contDiffOn
private lemma cd_snd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.2) (Ioi 0 ×ˢ Ioi 0) :=
  contDiff_snd.contDiffOn
private lemma cd_sinh : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Real.sinh q.1) (Ioi 0 ×ˢ Ioi 0) :=
  (Real.contDiff_sinh.comp contDiff_fst).contDiffOn
private lemma cd_cosh : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Real.cosh q.1) (Ioi 0 ×ˢ Ioi 0) :=
  (Real.contDiff_cosh.comp contDiff_fst).contDiffOn
private lemma contDiffOn_swap_pos {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Ioi 0 ×ˢ Ioi 0)) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ F (q.2, q.1)) (Ioi 0 ×ˢ Ioi 0) :=
  hF.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hq ↦ ⟨hq.2, hq.1⟩

private lemma contDiffOn_d1F : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ d1F q.1 q.2) (Ioi 0 ×ˢ Ioi 0) := by
  unfold d1F
  exact (((cd_fst.mul cd_sinh).sub (contDiffOn_const.mul (cd_cosh.sub contDiffOn_const))).div
    (cd_fst.pow 3) fun _ hq ↦ pow_ne_zero 3 (mem_Ioi.mp hq.1).ne').add
    (((cd_fst.mul cd_cosh).sub cd_sinh).div ((cd_fst.pow 2).mul cd_snd)
      fun _ hq ↦ mul_ne_zero (pow_ne_zero 2 (mem_Ioi.mp hq.1).ne') (mem_Ioi.mp hq.2).ne')

private lemma contDiffOn_d2F : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ d2F q.1 q.2) (Ioi 0 ×ˢ Ioi 0) := by
  unfold d2F; exact cd_sinh.neg.div (cd_fst.mul (cd_snd.pow 2))
    fun _ hq ↦ mul_ne_zero (mem_Ioi.mp hq.1).ne' (pow_ne_zero 2 (mem_Ioi.mp hq.2).ne')

private lemma contDiffOn_d11F : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ d11F q.1 q.2) (Ioi 0 ×ˢ Ioi 0) := by
  unfold d11F
  exact ((((cd_fst.pow 2).mul cd_cosh).sub ((contDiffOn_const.mul cd_fst).mul cd_sinh)).add
    (contDiffOn_const.mul (cd_cosh.sub contDiffOn_const))).div (cd_fst.pow 4)
      (fun _ hq ↦ pow_ne_zero 4 (mem_Ioi.mp hq.1).ne') |>.add
    (((((cd_fst.pow 2).mul cd_sinh).sub ((contDiffOn_const.mul cd_fst).mul cd_cosh)).add
      (contDiffOn_const.mul cd_sinh)).div ((cd_fst.pow 3).mul cd_snd)
        fun _ hq ↦ mul_ne_zero (pow_ne_zero 3 (mem_Ioi.mp hq.1).ne') (mem_Ioi.mp hq.2).ne')

private lemma contDiffOn_d12F : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ d12F q.1 q.2) (Ioi 0 ×ˢ Ioi 0) := by
  unfold d12F; exact ((cd_fst.mul cd_cosh).sub cd_sinh).neg.div ((cd_fst.pow 2).mul (cd_snd.pow 2))
    fun _ hq ↦ mul_ne_zero (pow_ne_zero 2 (mem_Ioi.mp hq.1).ne')
      (pow_ne_zero 2 (mem_Ioi.mp hq.2).ne')

private lemma contDiffOn_d22F : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ d22F q.1 q.2) (Ioi 0 ×ˢ Ioi 0) := by
  unfold d22F; exact (contDiffOn_const.mul cd_sinh).div (cd_fst.mul (cd_snd.pow 3))
    fun _ hq ↦ mul_ne_zero (mem_Ioi.mp hq.1).ne' (pow_ne_zero 3 (mem_Ioi.mp hq.2).ne')

private lemma symmD_antiD_at_opt :
    let αh := optimalHomogeneousRate
    symmD1 αh αh = 0 ∧ antiD1 αh αh = (4 - αh) / (2 * αh ^ 2 * (2 - αh)) ∧
      (d11F αh αh + d22F αh αh) / 2 = αh * (1 + αh) / (4 * αh ^ 3 * (2 - αh)) ∧
      d12F αh αh = (-4 + αh * (3 - αh)) / (4 * αh ^ 3 * (2 - αh)) := by
  intro αh; have hαh0 : αh ≠ 0 := by linarith [optimalHomogeneousRate_mem_Ioo.1]
  have hsymm_d : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      HasDerivAt (fun u ↦ mfptSymm u y) (symmD1 x y) x := fun x y hx hy ↦
    (hasDerivAt_mfptEnsemble_comp 0 (hasDerivAt_id' x) (hasDerivAt_const x y) hx hy)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [add_zero, mfptEnsemble_apply, mfptSymm_def]; ring) |>.congr_deriv (by simp)
  have ha1 : HasDerivAt (fun x ↦ mfptAnti x αh) (antiD1 αh αh) αh :=
    ((hasDerivAt_mfptPlus_comp (hasDerivAt_id' αh) (hasDerivAt_const αh αh) hαh0 hαh0).sub
      (hasDerivAt_mfptPlus_comp (hasDerivAt_const αh αh) (hasDerivAt_id' αh) hαh0 hαh0))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply]; rw [mfptAnti_def]) |>.congr_deriv (by simp [antiD1])
  have hev1 : (fun x ↦ deriv (fun u ↦ mfptSymm u αh) x) =ᶠ[𝓝 αh] fun x ↦ symmD1 x αh := by
    filter_upwards [eventually_ne_nhds hαh0] with x hx; exact (hsymm_d x αh hx hαh0).deriv
  have hd_symm1 : HasDerivAt (fun x ↦ symmD1 x αh) ((d11F αh αh + d22F αh αh) / 2) αh :=
    ((hasDerivAt_d1F_comp (hasDerivAt_id' αh) (hasDerivAt_const αh αh) hαh0 hαh0).add
      (hasDerivAt_d2F_comp (hasDerivAt_const αh αh) (hasDerivAt_id' αh) hαh0 hαh0)).div_const 2
      |>.congr_deriv (by simp)
  have hev2 : (fun y ↦ deriv (fun x ↦ mfptSymm x y) αh) =ᶠ[𝓝 αh] fun y ↦ symmD1 αh y := by
    filter_upwards [eventually_ne_nhds hαh0] with y hy; exact (hsymm_d αh y hαh0 hy).deriv
  have hd_symm2 : HasDerivAt (fun y ↦ symmD1 αh y) (d12F αh αh) αh :=
    ((hasDerivAt_d1F_comp (hasDerivAt_const αh αh) (hasDerivAt_id' αh) hαh0 hαh0).add
      (hasDerivAt_d2F_comp (hasDerivAt_id' αh) (hasDerivAt_const αh αh) hαh0 hαh0)).div_const 2
      |>.congr_deriv (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hg := grad_mfptSymm_at_opt.1; change deriv (fun x ↦ mfptSymm x αh) αh = 0 at hg
    rwa [(hsymm_d αh αh hαh0 hαh0).deriv] at hg
  · have hg := grad_mfptAnti_at_opt.1
    change deriv (fun x ↦ mfptAnti x αh) αh = _ at hg; rwa [ha1.deriv] at hg
  · have h := hessian_mfptSymm_at_opt.1
    change deriv (fun x ↦ deriv (fun u ↦ mfptSymm u αh) x) αh = _ at h
    rwa [hev1.deriv_eq, hd_symm1.deriv] at h
  · have h := hessian_mfptSymm_at_opt.2.2
    change deriv (fun y ↦ deriv (fun x ↦ mfptSymm x y) αh) αh = _ at h
    rwa [hev2.deriv_eq, hd_symm2.deriv] at h

private lemma mfptEnsemble_stationarity_eqs {δp x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd1 : deriv (fun u ↦ mfptEnsemble (1 / 2 + δp) u y) x = 0)
    (hd2 : deriv (fun v ↦ mfptEnsemble (1 / 2 + δp) x v) y = 0) :
    symmD1 x y + δp * antiD1 x y = 0 ∧ symmD1 y x - δp * antiD1 y x = 0 := by
  have hD1 : HasDerivAt (fun u ↦ mfptEnsemble (1 / 2 + δp) u y) (symmD1 x y + δp * antiD1 x y) x :=
    (hasDerivAt_mfptEnsemble_comp δp (hasDerivAt_id' x) (hasDerivAt_const x y) hx.ne'
      hy.ne').congr_deriv (by simp)
  have hD2 : HasDerivAt (fun v ↦ mfptEnsemble (1 / 2 + δp) x v) (symmD1 y x - δp * antiD1 y x) y :=
    (hasDerivAt_mfptEnsemble_comp δp (hasDerivAt_const y x) (hasDerivAt_id' y) hx.ne'
      hy.ne').congr_deriv (by simp)
  exact ⟨by rwa [hD1.deriv] at hd1, by rwa [hD2.deriv] at hd2⟩

private lemma nearHalf_box_ev :
    let αh := optimalHomogeneousRate
    ∀ᶠ δp : ℝ in 𝓝 0, 1 / 2 + δp ∈ Ioo (0 : ℝ) 1 ∧ |δp| ≤ 1 ∧
      (optimalMfptAlphaPlus (1 / 2 + δp), optimalMfptAlphaMinus (1 / 2 + δp)) ∈
        Icc (αh / 2) (3 * αh / 2) ×ˢ Icc (αh / 2) (3 * αh / 2) := by
  let αh := optimalHomogeneousRate
  have hαh_pos : 0 < αh := by linarith [optimalHomogeneousRate_mem_Ioo.1]
  have h1 : ∀ᶠ δp : ℝ in 𝓝 0, 1 / 2 + δp ∈ Ioo (0 : ℝ) 1 ∧ |δp| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)] with δp hδp
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδp
    exact ⟨⟨by linarith [(abs_lt.mp hδp).1], by linarith [(abs_lt.mp hδp).2]⟩,
      hδp.le.trans (by norm_num)⟩
  have hI : Icc (αh / 2) (3 * αh / 2) ∈ 𝓝 αh := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [h1, tendsto_optimalMfptRates_half.1.eventually hI,
    tendsto_optimalMfptRates_half.2.eventually hI] with δp h1p hx hy
  exact ⟨h1p.1, h1p.2, hx, hy⟩

private lemma nearHalf_linear_step (δp H₁₁ H₁₂ grad₁ c Ls La m hx hy e₁ e₂ : ℝ)
    (hm_pos : 0 < m) (hm1 : m ≤ H₁₁ + H₁₂) (hm2 : m ≤ H₁₁ - H₁₂)
    (hLs : 0 ≤ Ls) (hLa : 0 ≤ La) (hsmall : Ls * (|hx| + |hy|) + La * |δp| ≤ m / 8)
    (hc_eq : (H₁₁ - H₁₂) * c = -grad₁) (hu_eq : (H₁₁ + H₁₂) * (hx + hy) = e₁ + e₂)
    (hv_eq : (H₁₁ - H₁₂) * (hx - hy) = e₁ - e₂ - 2 * grad₁ * δp)
    (he₁ : |e₁| ≤ Ls * (|hx| + |hy|) ^ 2 + La * |δp| * (|hx| + |hy|))
    (he₂ : |e₂| ≤ Ls * (|hx| + |hy|) ^ 2 + La * |δp| * (|hx| + |hy|)) :
    |hx - c * δp| ≤ (2 * (Ls * (4 * |grad₁| / m) ^ 2 + La * (4 * |grad₁| / m)) / m) * δp ^ 2 ∧
    |hy + c * δp| ≤ (2 * (Ls * (4 * |grad₁| / m) ^ 2 + La * (4 * |grad₁| / m)) / m) * δp ^ 2 := by
  have hsum_pos := lt_of_lt_of_le hm_pos hm1; have hdiff_pos := lt_of_lt_of_le hm_pos hm2
  have hs_le_uv : |hx| + |hy| ≤ |hx + hy| + |hx - hy| := by
    have h1 : |hx| ≤ (|hx + hy| + |hx - hy|) / 2 := calc
      |hx| = |((hx + hy) + (hx - hy)) / 2| := congrArg abs (by ring)
      _ ≤ (|hx + hy| + |hx - hy|) / 2 := by
        rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le
    have h2 : |hy| ≤ (|hx + hy| + |hx - hy|) / 2 := calc
      |hy| = |((hx + hy) - (hx - hy)) / 2| := congrArg abs (by ring)
      _ ≤ (|hx + hy| + |hx - hy|) / 2 := by
        rw [abs_div, abs_two, sub_eq_add_neg]; exact div_le_div_of_nonneg_right
          ((abs_add_le _ _).trans_eq (by rw [abs_neg])) two_pos.le
    linarith
  have he_quarter : |e₁| + |e₂| ≤ (m / 4) * (|hx| + |hy|) := calc
    |e₁| + |e₂| ≤ 2 * (Ls * (|hx| + |hy|) + La * |δp|) * (|hx| + |hy|) := by
      linarith [show Ls * (|hx| + |hy|) ^ 2 + La * |δp| * (|hx| + |hy|) =
        (Ls * (|hx| + |hy|) + La * |δp|) * (|hx| + |hy|) from by ring]
    _ ≤ 2 * (m / 8) * (|hx| + |hy|) := by gcongr
    _ = (m / 4) * (|hx| + |hy|) := by ring
  have hm_uv : m * (|hx| + |hy|) ≤ (H₁₁ + H₁₂) * |hx + hy| + (H₁₁ - H₁₂) * |hx - hy| :=
    (mul_le_mul_of_nonneg_left hs_le_uv hm_pos.le).trans (by
      rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hm1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hm2 (abs_nonneg _)))
  have hstep1 : (H₁₁ + H₁₂) * |hx + hy| ≤ |e₁| + |e₂| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hu_eq]; exact abs_add_le _ _
  have hstep2 : (H₁₁ - H₁₂) * |hx - hy| ≤ |e₁| + |e₂| + 2 * |grad₁| * |δp| := by
    rw [← abs_of_pos hdiff_pos, ← abs_mul, hv_eq, sub_eq_add_neg, sub_eq_add_neg]
    simpa only [abs_neg, abs_mul, abs_two] using
      (abs_add_le (e₁ + -e₂) (-(2 * grad₁ * δp))).trans (add_le_add (abs_add_le e₁ (-e₂)) le_rfl)
  have hs_lin : |hx| + |hy| ≤ (4 * |grad₁| / m) * |δp| := by
    rw [show (4 * |grad₁| / m) * |δp| = (2 * |grad₁| * |δp|) / (m / 2) by
      field_simp [hm_pos.ne']; ring]
    exact (le_div_iff₀ (half_pos hm_pos)).mpr (by linarith)
  have he_quad : |e₁| + |e₂| ≤
      2 * (Ls * (4 * |grad₁| / m) ^ 2 + La * (4 * |grad₁| / m)) * δp ^ 2 := by
    have hsq := (pow_le_pow_left₀ (by positivity) hs_lin 2).trans_eq (by rw [mul_pow, sq_abs])
    have hpr := (mul_le_mul_of_nonneg_left hs_lin (abs_nonneg _)).trans_eq
      (by rw [mul_left_comm, ← sq, sq_abs])
    linarith [mul_le_mul_of_nonneg_left hsq hLs, mul_le_mul_of_nonneg_left hpr hLa]
  have hv_corr : (H₁₁ - H₁₂) * (hx - hy - 2 * c * δp) = e₁ - e₂ := calc
    (H₁₁ - H₁₂) * (hx - hy - 2 * c * δp) =
      (H₁₁ - H₁₂) * (hx - hy) - 2 * ((H₁₁ - H₁₂) * c) * δp := by ring
    _ = e₁ - e₂ := by rw [hv_eq, hc_eq]; ring
  have hcorr_sum : m * (|hx + hy| + |hx - hy - 2 * c * δp|) ≤
      4 * (Ls * (4 * |grad₁| / m) ^ 2 + La * (4 * |grad₁| / m)) * δp ^ 2 := by
    have hm_uv' : m * (|hx + hy| + |hx - hy - 2 * c * δp|) ≤
        (H₁₁ + H₁₂) * |hx + hy| + (H₁₁ - H₁₂) * |hx - hy - 2 * c * δp| := by
      rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hm1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hm2 (abs_nonneg _))
    have h2 : (H₁₁ - H₁₂) * |hx - hy - 2 * c * δp| ≤ |e₁| + |e₂| := by
      rw [← abs_of_pos hdiff_pos, ← abs_mul, hv_corr, sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le e₁ (-e₂)
    linarith
  have hhalf_bd : (|hx + hy| + |hx - hy - 2 * c * δp|) / 2 ≤
      (2 * (Ls * (4 * |grad₁| / m) ^ 2 + La * (4 * |grad₁| / m)) / m) * δp ^ 2 := calc
    (|hx + hy| + |hx - hy - 2 * c * δp|) / 2
        ≤ ((4 * (Ls * (4 * |grad₁| / m) ^ 2 + La * (4 * |grad₁| / m)) * δp ^ 2) / m) / 2 :=
          div_le_div_of_nonneg_right ((le_div_iff₀ hm_pos).mpr (by linarith)) two_pos.le
    _ = _ := by field_simp [hm_pos.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [show hx - c * δp = ((hx + hy) + (hx - hy - 2 * c * δp)) / 2 by ring, abs_div, abs_two]
    exact (div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le).trans hhalf_bd
  · rw [show hy + c * δp = ((hx + hy) - (hx - hy - 2 * c * δp)) / 2 by ring, abs_div, abs_two,
      sub_eq_add_neg]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans_eq (by rw [abs_neg]))
      two_pos.le).trans hhalf_bd

/-- First-order $O(\delta p^2)$ expansion of the true MFPT-optimal resetting rates around
$p = 1/2$ (Appendix E, `eq:c_opt`). -/
theorem optimalMfptRates_nearHalf_isBigO :
    (fun δp : ℝ ↦ optimalMfptAlphaPlus (1 / 2 + δp) -
      (optimalHomogeneousRate + nearHalfLinearCoeff * δp)) =O[𝓝 0] (fun δp : ℝ ↦ δp ^ 2) ∧
    (fun δp : ℝ ↦ optimalMfptAlphaMinus (1 / 2 + δp) -
      (optimalHomogeneousRate - nearHalfLinearCoeff * δp)) =O[𝓝 0] (fun δp : ℝ ↦ δp ^ 2) := by
  let αh := optimalHomogeneousRate; let c := nearHalfLinearCoeff
  let H₁₁ := αh * (1 + αh) / (4 * αh ^ 3 * (2 - αh))
  let H₁₂ := (-4 + αh * (3 - αh)) / (4 * αh ^ 3 * (2 - αh))
  let grad₁ := (4 - αh) / (2 * αh ^ 2 * (2 - αh))
  have hαh_pos : 0 < αh := by linarith [optimalHomogeneousRate_mem_Ioo.1]
  have hbox_a : 0 < αh / 2 := by positivity
  let a₀ := αh / 2; let b₀ := 3 * αh / 2; let B : Set (ℝ × ℝ) := Icc a₀ b₀ ×ˢ Icc a₀ b₀
  have hαh_mem : (αh, αh) ∈ B := ⟨⟨by dsimp only [a₀]; linarith, by dsimp only [b₀]; linarith⟩,
    ⟨by dsimp only [a₀]; linarith, by dsimp only [b₀]; linarith⟩⟩
  have hB_sub : B ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun _ hq ↦ ⟨lt_of_lt_of_le hbox_a hq.1.1, lt_of_lt_of_le hbox_a hq.2.1⟩
  obtain ⟨La, hLa_nn, hLa⟩ := box_lipschitz_of_contDiffOn a₀ b₀ hbox_a
    (contDiffOn_d1F.sub (contDiffOn_swap_pos contDiffOn_d2F))
  let S11 : ℝ × ℝ → ℝ := fun q ↦ (d11F q.1 q.2 + d22F q.2 q.1) / 2
  let S12 : ℝ × ℝ → ℝ := fun q ↦ (d12F q.1 q.2 + d12F q.2 q.1) / 2
  obtain ⟨L11, hL11_nn, hL11⟩ := box_lipschitz_of_contDiffOn a₀ b₀ hbox_a
    ((contDiffOn_d11F.add (contDiffOn_swap_pos contDiffOn_d22F)).div_const 2)
  obtain ⟨L12, hL12_nn, hL12⟩ := box_lipschitz_of_contDiffOn a₀ b₀ hbox_a
    ((contDiffOn_d12F.add (contDiffOn_swap_pos contDiffOn_d12F)).div_const 2)
  obtain ⟨hsymm0, hanti0, hH11_eq, hH12_eq⟩ := symmD_antiD_at_opt
  have hS11_0 : S11 (αh, αh) = H₁₁ := hH11_eq
  have hS12_0 : S12 (αh, αh) = H₁₂ := by dsimp only [S12]; rw [hH12_eq]; ring
  have hT_symm := box_taylor2_of_seg_deriv a₀ b₀ hαh_mem (fun q : ℝ × ℝ ↦ symmD1 q.1 q.2) S11 S12
    hL11_nn hL12_nn (fun q hq ↦ hL11 (αh, αh) hαh_mem q hq) (fun q hq ↦ hL12 (αh, αh) hαh_mem q hq)
    fun q hq t ht ↦ by
      have hp := hB_sub (seg_mem_box hαh_mem hq ht)
      have hu : HasDerivAt (fun s ↦ αh + s * (q.1 - αh)) (q.1 - αh) t :=
        ((hasDerivAt_const t αh).add ((hasDerivAt_id' t).mul_const (q.1 - αh))).congr_deriv
          (by ring)
      have hv : HasDerivAt (fun s ↦ αh + s * (q.2 - αh)) (q.2 - αh) t :=
        ((hasDerivAt_const t αh).add ((hasDerivAt_id' t).mul_const (q.2 - αh))).congr_deriv
          (by ring)
      exact ((hasDerivAt_d1F_comp hu hv (mem_Ioi.mp hp.1).ne' (mem_Ioi.mp hp.2).ne').add
        (hasDerivAt_d2F_comp hv hu (mem_Ioi.mp hp.2).ne' (mem_Ioi.mp hp.1).ne')).div_const 2
        |>.congr_deriv (by dsimp only [S11, S12]; ring)
  set Ls := L11 + L12; have hLs_nn : 0 ≤ Ls := add_nonneg hL11_nn hL12_nn
  obtain ⟨hH11_pos, hdet_pos⟩ := hessian_mfptSymm_posDef
  have hprod_pos : 0 < (H₁₁ + H₁₂) * (H₁₁ - H₁₂) := by
    linarith [show (H₁₁ + H₁₂) * (H₁₁ - H₁₂) = H₁₁ ^ 2 - H₁₂ ^ 2 from by ring]
  obtain ⟨hsum_pos, hdiff_pos⟩ : 0 < H₁₁ + H₁₂ ∧ 0 < H₁₁ - H₁₂ :=
    (mul_pos_iff.mp hprod_pos).resolve_right fun ⟨h1, h2⟩ ↦ by linarith
  set m := min (H₁₁ + H₁₂) (H₁₁ - H₁₂); have hm_pos : 0 < m := lt_min hsum_pos hdiff_pos
  have hc_eq : (H₁₁ - H₁₂) * c = -grad₁ := by linarith [nearHalf_linear_stationarity]
  have hsmall_ev : ∀ᶠ δp : ℝ in 𝓝 0, Ls * (|optimalMfptAlphaPlus (1 / 2 + δp) - αh| +
      |optimalMfptAlphaMinus (1 / 2 + δp) - αh|) + La * |δp| ≤ m / 8 := by
    have ht1 : Tendsto (fun δp ↦ |optimalMfptAlphaPlus (1 / 2 + δp) - αh|) (𝓝 0) (𝓝 0) := by
      simpa [sub_self] using (tendsto_optimalMfptRates_half.1.sub
        (tendsto_const_nhds (x := optimalHomogeneousRate))).abs
    have ht2 : Tendsto (fun δp ↦ |optimalMfptAlphaMinus (1 / 2 + δp) - αh|) (𝓝 0) (𝓝 0) := by
      simpa [sub_self] using (tendsto_optimalMfptRates_half.2.sub
        (tendsto_const_nhds (x := optimalHomogeneousRate))).abs
    have htot : Tendsto (fun δp : ℝ ↦ Ls * (|optimalMfptAlphaPlus (1 / 2 + δp) - αh| +
        |optimalMfptAlphaMinus (1 / 2 + δp) - αh|) + La * |δp|) (𝓝 0) (𝓝 0) := by
      simpa using ((ht1.add ht2).const_mul Ls).add ((continuous_abs.tendsto (0 : ℝ)).const_mul La)
    exact htot.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < m / 8))
  let K₂ := 2 * (Ls * (4 * |grad₁| / m) ^ 2 + La * (4 * |grad₁| / m)) / m
  have hev_bound : ∀ᶠ δp : ℝ in 𝓝 0,
      |optimalMfptAlphaPlus (1 / 2 + δp) - (αh + c * δp)| ≤ K₂ * |δp ^ 2| ∧
      |optimalMfptAlphaMinus (1 / 2 + δp) - (αh - c * δp)| ≤ K₂ * |δp ^ 2| := by
    filter_upwards [nearHalf_box_ev, hsmall_ev] with δp ⟨hp, _, hqB⟩ hsmall
    obtain ⟨hx_pos, hy_pos, hd1, hd2⟩ := optimalMfptRates_spec hp.1 hp.2
    obtain ⟨heq1, heq2⟩ := mfptEnsemble_stationarity_eqs hx_pos hy_pos hd1 hd2
    set x := optimalMfptAlphaPlus (1 / 2 + δp); set y := optimalMfptAlphaMinus (1 / 2 + δp)
    have herr : ∀ u v sgn : ℝ, (u, v) ∈ B → symmD1 u v + sgn * antiD1 u v = 0 →
        |sgn| = |δp| → |u - αh| + |v - αh| = |x - αh| + |y - αh| →
        |H₁₁ * (u - αh) + H₁₂ * (v - αh) + grad₁ * sgn| ≤
          Ls * (|x - αh| + |y - αh|) ^ 2 + La * |δp| * (|x - αh| + |y - αh|) := by
      intro u v sgn huv heq hsgn hsum
      have hbs : |symmD1 u v - (H₁₁ * (u - αh) + H₁₂ * (v - αh))| ≤
        Ls * (|x - αh| + |y - αh|) ^ 2 := by
        have h := hT_symm (u, v) huv; rw [hsymm0, hS11_0, hS12_0, sub_zero, hsum] at h; exact h
      have hba : |antiD1 u v - grad₁| ≤ La * (|x - αh| + |y - αh|) := by
        have h := hLa (αh, αh) hαh_mem (u, v) huv
        change |antiD1 u v - antiD1 αh αh| ≤ La * (|u - αh| + |v - αh|) at h
        rwa [hanti0, hsum] at h
      calc |H₁₁ * (u - αh) + H₁₂ * (v - αh) + grad₁ * sgn|
          = |-(symmD1 u v - (H₁₁ * (u - αh) + H₁₂ * (v - αh))) + -(sgn * (antiD1 u v - grad₁))| :=
            congrArg abs (by linarith)
        _ ≤ |symmD1 u v - (H₁₁ * (u - αh) + H₁₂ * (v - αh))| + |sgn| * |antiD1 u v - grad₁| :=
            (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_neg, abs_mul])
        _ ≤ Ls * (|x - αh| + |y - αh|) ^ 2 + |δp| * (La * (|x - αh| + |y - αh|)) := by
            rw [hsgn]; exact add_le_add hbs (mul_le_mul_of_nonneg_left hba (abs_nonneg _))
        _ = _ := by ring
    have he₁ := herr x y δp hqB heq1 rfl rfl
    have he₂ := herr y x (-δp) ⟨hqB.2, hqB.1⟩ (by linarith) (abs_neg δp) (add_comm _ _)
    have hstep := nearHalf_linear_step δp H₁₁ H₁₂ grad₁ c Ls La m (x - αh) (y - αh)
      (H₁₁ * (x - αh) + H₁₂ * (y - αh) + grad₁ * δp)
      (H₁₁ * (y - αh) + H₁₂ * (x - αh) + grad₁ * (-δp)) hm_pos (min_le_left _ _)
      (min_le_right _ _) hLs_nn hLa_nn hsmall hc_eq (by ring) (by ring) he₁ he₂
    rw [abs_of_nonneg (sq_nonneg δp), show x - (αh + c * δp) = (x - αh) - c * δp by ring,
      show y - (αh - c * δp) = (y - αh) + c * δp by ring]
    exact hstep
  exact ⟨Asymptotics.isBigO_iff.mpr ⟨K₂, hev_bound.mono fun _ h ↦ by simpa using h.1⟩,
    Asymptotics.isBigO_iff.mpr ⟨K₂, hev_bound.mono fun _ h ↦ by simpa using h.2⟩⟩

/-- Second-order asymptotic expansion of the true minimum MFPT $\widetilde{\tau}^{(1)}(1/2 +
\delta p)$ around $p = 1/2$ (`eq:tau-near12`). -/
theorem optimalMfpt_nearHalf_expansion :
    (fun δp : ℝ ↦ optimalMfpt (1 / 2 + δp) -
      (mfptSymm optimalHomogeneousRate optimalHomogeneousRate -
        nearHalfSecondOrderCoeff * δp ^ 2)) =O[𝓝 0] (fun δp : ℝ ↦ δp ^ 3) := by
  let αh := optimalHomogeneousRate; let c := nearHalfLinearCoeff
  have hαh_pos : 0 < αh := by linarith [optimalHomogeneousRate_mem_Ioo.1]
  have hbox_a : 0 < αh / 2 := by positivity
  let a₀ := αh / 2; let b₀ := 3 * αh / 2; let B : Set (ℝ × ℝ) := Icc a₀ b₀ ×ˢ Icc a₀ b₀
  have hB_sub : B ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun _ hq ↦ ⟨lt_of_lt_of_le hbox_a hq.1.1, lt_of_lt_of_le hbox_a hq.2.1⟩
  obtain ⟨Ls, hLs_nn, hLs⟩ := box_lipschitz_of_contDiffOn a₀ b₀ hbox_a
    ((contDiffOn_d1F.add (contDiffOn_swap_pos contDiffOn_d2F)).div_const 2)
  obtain ⟨La, hLa_nn, hLa⟩ := box_lipschitz_of_contDiffOn a₀ b₀ hbox_a
    (contDiffOn_d1F.sub (contDiffOn_swap_pos contDiffOn_d2F))
  set L := max Ls La; have hL_nn : 0 ≤ L := le_trans hLs_nn (le_max_left _ _)
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp optimalMfptRates_nearHalf_isBigO.1
  obtain ⟨C₃, hC₃⟩ := Asymptotics.isBigO_iff.mp optimalMfptRates_nearHalf_isBigO.2
  set C := max (max C₂ C₃) 0; have hC_nn : 0 ≤ C := le_max_right _ _
  have hq2_ev : ∀ᶠ δp : ℝ in 𝓝 0, (αh + c * δp, αh - c * δp) ∈ B := by
    have hI : Icc a₀ b₀ ∈ 𝓝 αh :=
      Icc_mem_nhds (by dsimp only [a₀]; linarith) (by dsimp only [b₀]; linarith)
    have hs1 : Tendsto (fun δp : ℝ ↦ αh + c * δp) (𝓝 0) (𝓝 αh) := by
      simpa using (tendsto_const_nhds (x := αh)).add ((continuous_id.tendsto (0 : ℝ)).const_mul c)
    have hs2 : Tendsto (fun δp : ℝ ↦ αh - c * δp) (𝓝 0) (𝓝 αh) := by
      simpa using (tendsto_const_nhds (x := αh)).sub ((continuous_id.tendsto (0 : ℝ)).const_mul c)
    exact (hs1.eventually hI).and (hs2.eventually hI)
  have hdiff_bigO : (fun δp : ℝ ↦ optimalMfpt (1 / 2 + δp) -
      mfptEnsemble (1 / 2 + δp) (αh + c * δp) (αh - c * δp)) =O[𝓝 0] (fun δp : ℝ ↦ δp ^ 3) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨8 * L * C ^ 2, ?_⟩
    filter_upwards [nearHalf_box_ev, hq2_ev, hC₂, hC₃] with δp ⟨hp, hδp1, hq₁⟩ hq₂ hbd₁ hbd₂
    obtain ⟨hx_pos, hy_pos, hd1, hd2⟩ := optimalMfptRates_spec hp.1 hp.2
    obtain ⟨hcrit1, hcrit2⟩ := mfptEnsemble_stationarity_eqs hx_pos hy_pos hd1 hd2
    set q₁ := (optimalMfptAlphaPlus (1 / 2 + δp), optimalMfptAlphaMinus (1 / 2 + δp))
    set q₂ := (αh + c * δp, αh - c * δp); set dx := q₂.1 - q₁.1; set dy := q₂.2 - q₁.2
    let γ : ℝ → ℝ × ℝ := fun t ↦ (q₁.1 + t * dx, q₁.2 + t * dy)
    let φ : ℝ → ℝ := fun t ↦ mfptEnsemble (1 / 2 + δp) (γ t).1 (γ t).2
    let ensD1 : ℝ × ℝ → ℝ := fun q ↦ symmD1 q.1 q.2 + δp * antiD1 q.1 q.2
    let ensD2 : ℝ × ℝ → ℝ := fun q ↦ symmD1 q.2 q.1 - δp * antiD1 q.2 q.1
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ (dx * ensD1 (γ t) + dy * ensD2 (γ t)) (Icc 0 1) t := by
      intro t ht; have hpt := hB_sub (seg_mem_box hq₁ hq₂ ht)
      have hu : HasDerivAt (fun s ↦ q₁.1 + s * dx) dx t :=
        ((hasDerivAt_const t q₁.1).add ((hasDerivAt_id' t).mul_const dx)).congr_deriv (by ring)
      have hv : HasDerivAt (fun s ↦ q₁.2 + s * dy) dy t :=
        ((hasDerivAt_const t q₁.2).add ((hasDerivAt_id' t).mul_const dy)).congr_deriv (by ring)
      exact (hasDerivAt_mfptEnsemble_comp δp hu hv (mem_Ioi.mp hpt.1).ne'
        (mem_Ioi.mp hpt.2).ne').hasDerivWithinAt
    have hφ_bound : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖dx * ensD1 (γ t) + dy * ensD2 (γ t)‖ ≤ 2 * L * (|dx| + |dy|) ^ 2 := by
      intro t ht; have hm := seg_mem_box hq₁ hq₂ ht; have hs := seg_diff_le (q₁ := q₁) (q₂ := q₂) ht
      have hE_bd : ∀ p₁ p₂ : ℝ × ℝ, ∀ sgn : ℝ, p₁ ∈ B → p₂ ∈ B →
          symmD1 p₁.1 p₁.2 + sgn * antiD1 p₁.1 p₁.2 = 0 → |sgn| = |δp| →
          |p₂.1 - p₁.1| + |p₂.2 - p₁.2| ≤ |dx| + |dy| →
          |symmD1 p₂.1 p₂.2 + sgn * antiD1 p₂.1 p₂.2| ≤ 2 * L * (|dx| + |dy|) := by
        intro p₁ p₂ sgn hp₁ hp₂ h0 hsgn hsum
        have hs' := (hLs p₁ hp₁ p₂ hp₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left Ls La : Ls ≤ L) (by positivity))
        have ha' := (hLa p₁ hp₁ p₂ hp₂).trans
          (mul_le_mul_of_nonneg_right (le_max_right Ls La : La ≤ L) (by positivity))
        have h1 : |sgn| * |antiD1 p₂.1 p₂.2 - antiD1 p₁.1 p₁.2| ≤
          L * (|p₂.1 - p₁.1| + |p₂.2 - p₁.2|) :=
          (mul_le_mul_of_nonneg_left (by simpa [antiD1] using ha') (abs_nonneg _)).trans
            (by rw [hsgn]; exact mul_le_of_le_one_left (by positivity) hδp1)
        have h2 : |symmD1 p₂.1 p₂.2 - symmD1 p₁.1 p₁.2| ≤ L * (|p₂.1 - p₁.1| + |p₂.2 - p₁.2|) := by
          simpa [symmD1] using hs'
        calc |symmD1 p₂.1 p₂.2 + sgn * antiD1 p₂.1 p₂.2|
            = |(symmD1 p₂.1 p₂.2 - symmD1 p₁.1 p₁.2) +
              sgn * (antiD1 p₂.1 p₂.2 - antiD1 p₁.1 p₁.2)| :=
              congrArg abs (by linarith)
          _ ≤ |symmD1 p₂.1 p₂.2 - symmD1 p₁.1 p₁.2| +
            |sgn| * |antiD1 p₂.1 p₂.2 - antiD1 p₁.1 p₁.2| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul])
          _ ≤ 2 * L * (|p₂.1 - p₁.1| + |p₂.2 - p₁.2|) := by linarith
          _ ≤ 2 * L * (|dx| + |dy|) := mul_le_mul_of_nonneg_left hsum (by positivity)
      have hE1 := hE_bd q₁ (γ t) δp hq₁ hm hcrit1 rfl hs
      have hE2 := hE_bd (q₁.2, q₁.1) ((γ t).2, (γ t).1) (-δp) ⟨hq₁.2, hq₁.1⟩ ⟨hm.2, hm.1⟩
        (by linarith) (abs_neg δp) (by rw [add_comm]; exact hs)
      rw [Real.norm_eq_abs]
      calc |dx * ensD1 (γ t) + dy * ensD2 (γ t)|
          ≤ |dx| * |ensD1 (γ t)| + |dy| * |ensD2 (γ t)| := by
            rw [← abs_mul dx, ← abs_mul dy]; exact abs_add_le _ _
        _ ≤ |dx| * (2 * L * (|dx| + |dy|)) + |dy| * (2 * L * (|dx| + |dy|)) :=
            add_le_add (mul_le_mul_of_nonneg_left (by simpa [ensD1] using hE1) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (by simpa [ensD2, sub_eq_add_neg, neg_mul] using hE2)
                (abs_nonneg _))
        _ = 2 * L * (|dx| + |dy|) ^ 2 := by ring
    have hmv := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [show φ 0 = optimalMfpt (1 / 2 + δp) by simp [φ, γ, q₁, optimalMfpt_def],
      show φ 1 = mfptEnsemble (1 / 2 + δp) (αh + c * δp) (αh - c * δp) by simp [φ, γ, q₂, dx, dy],
      Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmv
    have hdx_bd : |dx| ≤ C * δp ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δp)] at hbd₁
      rw [show |dx| = |q₁.1 - q₂.1| from abs_sub_comm _ _]
      exact hbd₁.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
        (sq_nonneg _))
    have hdy_bd : |dy| ≤ C * δp ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δp)] at hbd₂
      rw [show |dy| = |q₁.2 - q₂.2| from abs_sub_comm _ _]
      exact hbd₂.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
        (sq_nonneg _))
    have hpow4 : δp ^ 4 ≤ |δp ^ 3| := by
      rw [abs_pow, show δp ^ 4 = |δp| ^ 4 by
          symm; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul],
        show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg δp) 3) hδp1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
    calc |mfptEnsemble (1 / 2 + δp) (αh + c * δp) (αh - c * δp) - optimalMfpt (1 / 2 + δp)|
        ≤ 2 * L * (|dx| + |dy|) ^ 2 := hmv
      _ ≤ 2 * L * (2 * C * δp ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            (by positivity)
      _ = 8 * L * C ^ 2 * δp ^ 4 := by ring
      _ ≤ 8 * L * C ^ 2 * |δp ^ 3| := mul_le_mul_of_nonneg_left hpow4 (by positivity)
  exact (hdiff_bigO.add nearHalf_secondOrder_expansion).congr_left fun δp ↦ by ring

/-! ### 3. Small-Disorder $F_1(a, b)$ Expansion and Pole/Second-Moment Divergence -/

private lemma cosh_taylor4_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 := by
  have hb1 := Real.exp_bound (n := 6) hx (by norm_num)
  have hb2 := Real.exp_bound (n := 6) (by rwa [abs_neg] : |-x| ≤ 1) (by norm_num)
  let s1 := ∑ m ∈ Finset.range 6, x ^ m / m.factorial
  let s2 := ∑ m ∈ Finset.range 6, (-x) ^ m / m.factorial
  have hid : Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24) =
    ((Real.exp x - s1) + (Real.exp (-x) - s2)) / 2 := by
    dsimp only [s1, s2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    rw [Real.cosh_eq]; push_cast; ring
  rw [hid, abs_div, abs_two]; rw [abs_neg] at hb2
  have hcomb := (abs_add_le (Real.exp x - s1) (Real.exp (-x) - s2)).trans (add_le_add hb1 hb2)
  norm_num [Nat.factorial] at hcomb
  linarith [mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) 6) (by norm_num : (7 : ℝ) / 4320 ≤ 1)]

private lemma sinh_taylor1_bound {x : ℝ} (hx : |x| ≤ 1) : |Real.sinh x - x| ≤ |x| ^ 3 := by
  have hb1 := Real.exp_bound (n := 3) hx (by norm_num)
  have hb2 := Real.exp_bound (n := 3) (by rwa [abs_neg] : |-x| ≤ 1) (by norm_num)
  let s1 := ∑ m ∈ Finset.range 3, x ^ m / m.factorial
  let s2 := ∑ m ∈ Finset.range 3, (-x) ^ m / m.factorial
  have hid : Real.sinh x - x = ((Real.exp x - s1) + (s2 - Real.exp (-x))) / 2 := by
    dsimp only [s1, s2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    rw [Real.sinh_eq]; push_cast; ring
  rw [hid, abs_div, abs_two]; rw [abs_neg] at hb2
  have hcomb := ((abs_add_le (Real.exp x - s1) (s2 - Real.exp (-x))).trans_eq
    (by rw [abs_sub_comm s2])).trans (add_le_add hb1 hb2)
  norm_num [Nat.factorial] at hcomb
  linarith [mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) 3) (by norm_num : (2 : ℝ) / 9 ≤ 1)]

/-- Quantitative small-large asymptotic expansion
$F_1(a, b) = \frac{1}{2} + \frac{a^2}{24} + b^{-1} + o(a^2 + b^{-1})$ as $a \to 0^+$,
$b \to +\infty$ (Appendix E, `ap:asymp-MFPT`, line 686). -/
theorem tendsto_mfptPlus_small_large_expansion {ι : Type*} {l : Filter ι}
    {a b : ι → ℝ} (ha_pos : ∀ᶠ i in l, 0 < a i) (hb_pos : ∀ᶠ i in l, 0 < b i)
    (ha_zero : Tendsto a l (𝓝 0)) (hb_top : Tendsto b l atTop) :
    Tendsto (fun i ↦ (mfptPlus (a i) (b i) - (1 / 2 + a i ^ 2 / 24 + (b i)⁻¹)) /
      (a i ^ 2 + (b i)⁻¹)) l (𝓝 0) := by
  have hsq0 : Tendsto (fun i ↦ a i ^ 2) l (𝓝 0) := by simpa using ha_zero.pow 2
  have hbound : ∀ᶠ i in l,
      |(mfptPlus (a i) (b i) - (1 / 2 + a i ^ 2 / 24 + (b i)⁻¹)) / (a i ^ 2 + (b i)⁻¹)| ≤
        a i ^ 2 := by
    filter_upwards [ha_pos, hb_pos, ha_zero.eventually (eventually_le_nhds zero_lt_one),
      hb_top.eventually_gt_atTop 0] with i ha hb ha1 _
    have ha_abs : |a i| ≤ 1 := by rw [abs_of_pos ha]; exact ha1
    have hcosh := cosh_taylor4_bound ha_abs; have hsinh := sinh_taylor1_bound ha_abs
    rw [abs_of_pos ha] at hcosh hsinh
    have hden_pos : 0 < a i ^ 2 + (b i)⁻¹ := add_pos (sq_pos_of_pos ha) (inv_pos.mpr hb)
    have hid : mfptPlus (a i) (b i) - (1 / 2 + a i ^ 2 / 24 + (b i)⁻¹) =
        (Real.cosh (a i) - (1 + a i ^ 2 / 2 + a i ^ 4 / 24)) / a i ^ 2 +
          ((Real.sinh (a i) - a i) / a i) * (b i)⁻¹ := by
      rw [mfptPlus_def]; field_simp [ha.ne', hb.ne']; ring
    have ht1 : |(Real.cosh (a i) - (1 + a i ^ 2 / 2 + a i ^ 4 / 24)) / a i ^ 2| ≤ a i ^ 4 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos ha)]
      exact (div_le_div_of_nonneg_right hcosh (sq_nonneg _)).trans_eq (by field_simp [ha.ne'])
    have ht2 : |((Real.sinh (a i) - a i) / a i) * (b i)⁻¹| ≤ a i ^ 2 * (b i)⁻¹ := by
      rw [abs_mul, abs_div, abs_of_pos ha, abs_of_pos (inv_pos.mpr hb)]
      exact mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right hsinh ha.le).trans_eq (by field_simp [ha.ne']))
        (inv_pos.mpr hb).le
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, hid]
    exact (abs_add_le _ _).trans (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hsq0.neg : Tendsto (fun i ↦ -(a i ^ 2)) l (𝓝 0)) hsq0
    (hbound.mono fun _ hi ↦ (abs_le.mp hi).1) (hbound.mono fun _ hi ↦ (abs_le.mp hi).2)

/-- Vanishing of the pole-to-disorder ratio
$p / s_+^*(\widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p)) \to 0$ as $p \to 0^+$
(Appendix E, `ap:asymp-MFPT`, line 700). -/
theorem tendsto_p_div_realPolePlus_optimalMfpt_zero :
    Tendsto (fun p : ℝ ↦ p / realPolePlus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p))
      (𝓝[>] 0) (𝓝 0) := by
  have hlog2_top : Tendsto (fun p : ℝ ↦ Real.log p ^ 2) (𝓝[>] 0) atTop := by
    have hneg := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp hneg).congr fun p ↦ by simp
  have hprod_top :=
    Tendsto.pos_mul_atTop zero_lt_one tendsto_realPolePlus_optimalMfpt_div_log hlog2_top
  refine ((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop hprod_top).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with p hp
  have hp1 : p < 1 := by linarith [hp.2]
  obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp1
  have hlt := optimalMfptAlphaMinus_lt_optimalMfptAlphaPlus hp.1 hp.2
  have hpole_ne := (realPolePlus_mem_Ioo hb hlt.le).2.ne
  field_simp [hp.1.ne', hpole_ne, (Real.log_neg hp.1 hp1).ne]

/-- Divergence of the true optimal ensemble second moment
$\tau^{(2)}(p; \widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p)) \to +\infty$ as $p \to 0^+$
(Appendix E, `ap:asymp-MFPT`, line 700, `fig:div-second`). -/
theorem tendsto_secondMomentEnsemble_optimalMfpt_atTop :
    Tendsto (fun p : ℝ ↦
      secondMomentEnsemble p (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p))
      (𝓝[>] 0) atTop := by
  have hstd_sq : Tendsto (fun p : ℝ ↦ stdAtOptimalMfpt p ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_stdAtOptimalMfpt_atTop
  refine tendsto_atTop_mono' _ ?_ hstd_sq
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  obtain ⟨ha, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
  have hvar_nn := varianceEnsemble_nonneg hp.1.le hp.2.le ha hb
  rw [stdAtOptimalMfpt_def, stdEnsemble_def, Real.sq_sqrt hvar_nn, varianceEnsemble_def]
  linarith [sq_nonneg (mfptEnsemble p (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p))]

end Papers.arxiv_2305_14245
