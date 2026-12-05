module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingding Li, Chao Zhang, "On the solutions
   of nonlocal 1-Laplacian equation with $L^1$-data", arXiv:2311.00218,
   https://arxiv.org/abs/2311.00218, DOI: https://doi.org/10.3934/dcds.2023148. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00218.LimitProperties

import PaperLib.Analysis.FractionalPLaplacian.RenormalizedExistence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Existence and Non-Triviality for the Nonlocal 1-Laplacian Limit Problem

Section 4 Step 5 (`step_5_variational_ineq`), Theorem 1.2 (`exists_nonneg_nonlocalOneLaplaceSol`,
`the_1_2_exists_nonlocalOneLaplaceSol`), and the intended-domain non-triviality witness on unit
balls (`exists_not_zero_nonlocalOneLaplaceSol_ball`) for `arXiv:2311.00218v1`, formalized under
standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_00218

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.MeasureTheory
  TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

variable {E : Type*}

/-! ### 1. Elementary FTC Sign, `W_0^{s,p}` Closure, and Flux Helpers -/

section Step5Helpers

private lemma deriv_mul_nonneg_imp_sub_mul_nonneg {Ω : Set E} {φ : E → ℝ}
    (hφc : ∀ x ∈ Ωᶜ, φ x = 0) {S : ℝ → ℝ} {L : ℝ≥0} (hSl : LipschitzWith L S)
    (hSφ : ∀ᵐ t ∂volume.restrict (Ici 0), ∀ x ∈ Ω, 0 ≤ deriv S t * φ x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : E) : 0 ≤ (S b - S a) * φ x := by
  by_cases hx : x ∈ Ω; swap; · rw [hφc x hx, mul_zero]
  rw [← (hSl.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval.integral_deriv_eq_sub,
    ← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hab]
  have hsub : Ioc a b ⊆ Ici 0 := fun _ h ↦ ha.trans h.1.le
  exact integral_nonneg_of_ae (Eventually.mono (ae_mono (Measure.restrict_mono hsub le_rfl) hSφ)
    fun _ ht ↦ ht x hx)

private lemma deriv_mul_nonneg_imp_mul_nonpos {Ω : Set E} {φ : E → ℝ}
    (hφc : ∀ x ∈ Ωᶜ, φ x = 0) {S : ℝ → ℝ} (hSc : HasCompactSupport S) {L : ℝ≥0}
    (hSl : LipschitzWith L S) (hSφ : ∀ᵐ t ∂volume.restrict (Ici 0), ∀ x ∈ Ω, 0 ≤ deriv S t * φ x)
    {t : ℝ} (ht : 0 ≤ t) (x : E) : S t * φ x ≤ 0 := by
  obtain ⟨R₀, hR₀⟩ := hSc.isBounded.subset_ball (0 : ℝ); set R := max R₀ (t + 1)
  have hSR : S R = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have hlt : |R| < R₀ := by simpa only [Real.norm_eq_abs, mem_ball_zero_iff] using hR₀ hm
    linarith [le_max_left R₀ (t + 1), le_max_right R₀ (t + 1), le_abs_self R]
  linarith [deriv_mul_nonneg_imp_sub_mul_nonneg hφc hSl hSφ ht (le_max_right R₀ (t + 1) |>.trans'
    (by linarith)) x, show (S R - S t) * φ x = -(S t * φ x) by rw [hSR, zero_sub, neg_mul]]

private lemma deriv_mul_nonneg_imp_diff_mul_nonneg {Ω : Set E} {φ : E → ℝ}
    (hφc : ∀ x ∈ Ωᶜ, φ x = 0) {S : ℝ → ℝ} {L : ℝ≥0} (hSl : LipschitzWith L S)
    (hSφ : ∀ᵐ t ∂volume.restrict (Ici 0), ∀ x ∈ Ω, 0 ≤ deriv S t * φ x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : E) :
    0 ≤ (a - b) * (S a - S b) * ((φ x + φ y) / 2) := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [show (b - a) * (S b - S a) = (a - b) * (S a - S b) by ring] using
      this hb ha (le_of_not_ge hab)
  rw [show (a - b) * (S a - S b) * ((φ x + φ y) / 2) =
    (b - a) * (((S b - S a) * φ x + (S b - S a) * φ y) / 2) by ring]
  exact mul_nonneg (sub_nonneg.mpr hab) (div_nonneg (add_nonneg
    (deriv_mul_nonneg_imp_sub_mul_nonneg hφc hSl hSφ ha hab x)
    (deriv_mul_nonneg_imp_sub_mul_nonneg hφc hSl hSφ ha hab y)) zero_le_two)

private lemma abs_compactLip_bound {S : ℝ → ℝ} (hSc : HasCompactSupport S) {L : ℝ≥0}
    (hSl : LipschitzWith L S) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t : ℝ, |S t| ≤ M) ∧ ∀ w : EReal, |evalCompactEReal S w| ≤ M := by
  classical
  obtain ⟨M', hM'⟩ := hSc.bddAbove_image hSl.continuous.abs.continuousOn
  have hbd (t : ℝ) : |S t| ≤ max M' 0 :=
    if ht : t ∈ tsupport S then (hM' ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    else (abs_eq_zero.mpr (image_eq_zero_of_notMem_tsupport ht)).le.trans (le_max_right _ _)
  refine ⟨max M' 0, le_max_right _ _, hbd, fun w ↦ ?_⟩
  rw [evalCompactEReal_def]; split_ifs
  · exact abs_zero.trans_le (le_max_right _ _)
  · exact hbd _

private lemma tendsto_comp_evalCompactEReal {S : ℝ → ℝ} (hSc : HasCompactSupport S) {L : ℝ≥0}
    (hSl : LipschitzWith L S) {v : ℕ → ℝ} {u : EReal}
    (ht : Tendsto (fun j ↦ (v j : EReal)) atTop (𝓝 u)) :
    Tendsto (fun j ↦ S (v j)) atTop (𝓝 (evalCompactEReal S u)) :=
  ((continuous_evalCompactEReal hSl.continuous hSc).tendsto u |>.comp ht).congr
    fun _ ↦ evalCompactEReal_coe S _

private lemma ereal_coe_toReal_of_nonneg_lt_top {w : EReal} (h0 : 0 ≤ w) (ht : w < ⊤) :
    w = ((w.toReal : ℝ) : EReal) :=
  (EReal.coe_toReal ht.ne (EReal.bot_lt_coe 0 |>.trans_le h0).ne').symm

private lemma real_rpow_le_one_add {x α : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    x ^ α ≤ 1 + x := (le_or_gt x 1).elim (fun h ↦ (Real.rpow_le_one hx h h0).trans (by linarith))
  fun h ↦ (Real.rpow_le_rpow_of_exponent_le h.le h1).trans (by rw [Real.rpow_one]; linarith)

private lemma powerFlux_tendsto_of_sign {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 1))
    {v : ℕ → ℝ} {a z : ℝ} (ha : a ≠ 0) (hz : z * a = |a|) (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun j ↦ |v j| ^ (p j - 2) * v j) atTop (𝓝 z) := by
  rw [show z = |a| ^ ((1 : ℝ) - 2) * a from mul_right_cancel₀ ha <| by
    rw [hz, mul_assoc, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← sq, ← sq_abs,
      sq, inv_mul_cancel_left₀ (abs_ne_zero.mpr ha)]]
  exact (hv.abs.rpow (hp.sub tendsto_const_nhds) (Or.inl (abs_ne_zero.mpr ha))).mul hv

private lemma ae_abs_le_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g ∞ μ) : ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ∞ μ).toReal :=
  (ae_le_eLpNormEssSup (f := g) (μ := μ)).mono fun _ hz ↦ by
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable] at hz
    simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hg.eLpNorm_lt_top.ne hz

private lemma ae_abs_le_one_of_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg_m : MemLp g ∞ μ) (hg_le : eLpNorm g ∞ μ ≤ 1) : ∀ᵐ x ∂μ, |g x| ≤ 1 :=
  (ae_abs_le_eLpNorm_top hg_m).mono fun _ hz ↦
    hz.trans ((ENNReal.toReal_mono ENNReal.one_ne_top hg_le).trans_eq ENNReal.toReal_one)

private lemma memLp_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
    {f D : α → ℝ} (hf : AEStronglyMeasurable f μ) (hD : MemLp D q μ)
    (hbd : ∀ᵐ x ∂μ, |f x| ≤ D x) : MemLp f q μ :=
  hD.mono hf (hbd.mono fun _ hx ↦ by rw [Real.norm_eq_abs]; exact hx.trans (le_abs_self _))

private lemma weak_mul_bdd_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q q' : ℝ≥0∞} [q.HolderConjugate q'] (hq't : q' ≠ ∞) {g : ℕ → α → ℝ} {gLim : α → ℝ}
    {h : ℕ → α → ℝ} {hLim D : α → ℝ} {B : ℝ} (hg_m : ∀ j, MemLp (g j) q μ)
    (hg_bd : ∀ j, eLpNorm (g j) q μ ≤ ENNReal.ofReal B)
    (hh_m : ∀ j, AEStronglyMeasurable (h j) μ) (hhLim_m : AEStronglyMeasurable hLim μ)
    (hD : MemLp D q' μ) (hD_nn : ∀ x, 0 ≤ D x) (hh_bd : ∀ j, ∀ᵐ x ∂μ, |h j x| ≤ D x)
    (hhLim_bd : ∀ᵐ x ∂μ, |hLim x| ≤ D x)
    (hh_ae : ∀ᵐ x ∂μ, Tendsto (fun j ↦ h j x) atTop (𝓝 (hLim x)))
    (hw : Tendsto (fun j ↦ ∫ x, g j x * hLim x ∂μ) atTop (𝓝 (∫ x, gLim x * hLim x ∂μ))) :
    Tendsto (fun j ↦ ∫ x, g j x * h j x ∂μ) atTop (𝓝 (∫ x, gLim x * hLim x ∂μ)) :=
  weak_mul_strong_tendsto hg_m ⟨B, hg_bd⟩ (fun j ↦ memLp_of_ae_abs_le (hh_m j) hD (hh_bd j))
    (memLp_of_ae_abs_le hhLim_m hD hhLim_bd) (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hq't
      (Eventually.of_forall hh_m) hD (C := 2) (Eventually.of_forall fun j ↦
        (hh_bd j).mp (hhLim_bd.mono fun x _ _ ↦ by
          simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hD_nn x)]
          rw [show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul zero_le_two]
          exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by linarith)))) hh_ae) hw

private lemma exists_exp_bounds [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {p : ℕ → ℝ}
    (hp1 : ∀ j, 1 < p j) (hsp : ∀ j, s * p j < (Module.finrank ℝ E : ℝ))
    (hp_lim : Tendsto p atTop (𝓝 1)) :
    ∃ (q₀ q'₀ p₀ : ℝ), 1 < q₀ ∧ q₀ < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) ∧
      (ENNReal.ofReal q₀).HolderConjugate (ENNReal.ofReal q'₀) ∧
      1 < p₀ ∧ s * p₀ < (Module.finrank ℝ E : ℝ) ∧ ∀ j, p j ∈ Set.Ioc 1 p₀ := by
  set N : ℕ := Module.finrank ℝ E; set L : ℝ := (1 + (N : ℝ) / s) / 2
  have hsN : s < (N : ℝ) := hs1.trans_le (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))
  have hL1 : 1 < L := by dsimp only [L]; linarith [(one_lt_div hs0).mpr hsN]
  obtain ⟨N₀, hN₀⟩ := (hp_lim.eventually (Iio_mem_nhds hL1)).exists_forall_of_atTop
  set Sp := insert L ((Finset.range N₀).image p); set p₀ := Sp.max' (Finset.insert_nonempty _ _)
  have hLp₀ : L ≤ p₀ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hqMax : 1 < (N : ℝ) / ((N : ℝ) - s) := (one_lt_div (sub_pos.mpr hsN)).mpr (by linarith)
  set q₀ : ℝ := (1 + (N : ℝ) / ((N : ℝ) - s)) / 2
  have hq₀1 : 1 < q₀ := by dsimp only [q₀]; linarith
  refine ⟨q₀, q₀ / (q₀ - 1), p₀, hq₀1, by dsimp only [q₀]; linarith,
    (Real.holderConjugate_iff.mpr ⟨hq₀1, by field_simp [(sub_pos.mpr hq₀1).ne']; ring⟩
      ).ennrealOfReal, hL1.trans_le hLp₀, ?_, fun n ↦ ⟨hp1 n, (lt_or_ge n N₀).elim (fun hn ↦
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_range.mpr hn)))) fun hn ↦ (hN₀ n hn).le.trans hLp₀⟩⟩
  rcases Finset.mem_insert.mp (Sp.max'_mem (Finset.insert_nonempty _ _)) with h | h
  · rw [show p₀ = L from h, show s * L = (s + (N : ℝ)) / 2 by dsimp only [L]; field_simp [hs0.ne']]
    linarith
  · rcases Finset.mem_image.mp h with ⟨n, _, hn⟩; rw [show p₀ = p n from hn.symm]; exact hsp n

private lemma exists_mem_compl_interactionNbr [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {Ω : Set E} (hb : Bornology.IsBounded Ω) :
    ∃ y₀ : E, y₀ ∈ (interactionNbr Ω)ᶜ := by
  obtain ⟨R, hR⟩ := (isBounded_interactionNbr hb).subset_ball (0 : E)
  obtain ⟨e, he⟩ := exists_ne (0 : E); refine ⟨((max R 1 + 1) / ‖e‖) • e, fun hm ↦ ?_⟩
  have hn : ‖((max R 1 + 1) / ‖e‖) • e‖ = max R 1 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
  linarith [mem_ball_zero_iff.mp (hR hm), le_max_left R 1]

private lemma nonlocalComplement_split_sets [NormedAddCommGroup E] (Ω : Set E) :
    nonlocalComplement Ω = interactionStrip Ω ∪ ((Ω ×ˢ (interactionNbr Ω)ᶜ) ∪
        ((interactionNbr Ω)ᶜ ×ˢ Ω)) ∧
      Disjoint (interactionStrip Ω) ((Ω ×ˢ (interactionNbr Ω)ᶜ) ∪ ((interactionNbr Ω)ᶜ ×ˢ Ω)) ∧
      Disjoint (Ω ×ˢ (interactionNbr Ω)ᶜ) ((interactionNbr Ω)ᶜ ×ˢ Ω) := by
  classical
  refine ⟨Set.ext fun z ↦ ⟨fun hz ↦ (mem_nonlocalComplement.mp hz).elim
    (fun hx ↦ if h : z.2 ∈ interactionNbr Ω then
        Or.inl (mem_interactionStrip.mpr (Or.inl ⟨hx, h⟩))
      else Or.inr (Or.inl ⟨hx, h⟩))
    (fun hy ↦ if h : z.1 ∈ interactionNbr Ω then
        Or.inl (mem_interactionStrip.mpr (Or.inr ⟨h, hy⟩))
      else Or.inr (Or.inr ⟨h, hy⟩)), ?_⟩, ?_, ?_⟩
  · rintro (hz | ⟨hx, _⟩ | ⟨_, hy⟩)
    · exact interactionStrip_subset_nonlocalComplement Ω hz
    · exact mem_nonlocalComplement.mpr (Or.inl hx)
    · exact mem_nonlocalComplement.mpr (Or.inr hy)
  · rw [Set.disjoint_left]; rintro ⟨x, y⟩ hzA (⟨_, hyc⟩ | ⟨hxc, _⟩) <;>
      rcases mem_interactionStrip.mp hzA with h | h <;>
      first | exact hyc h.2 | exact hyc (subset_interactionNbr Ω h.2)
            | exact hxc (subset_interactionNbr Ω h.1) | exact hxc h.1
  · rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx, _⟩ ⟨hxc, _⟩; exact hxc (subset_interactionNbr Ω hx)

end Step5Helpers

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_ne_prod_volume [Nontrivial E] : ∀ᵐ z : E × E ∂(volume.prod volume), z.1 ≠ z.2 := by
  rw [ae_iff, show {z : E × E | ¬z.1 ≠ z.2} = diagonal E by ext z; simp [diagonal],
    Measure.prod_apply isClosed_diagonal.measurableSet]
  simp [show ∀ x : E, volume (Prod.mk x ⁻¹' diagonal E) = 0 from fun x ↦ by
    rw [show Prod.mk x ⁻¹' diagonal E = {x} by ext; simp [diagonal, eq_comm], measure_singleton]]

private lemma integrable_fracDiffQuot_of_memWspZero {s : ℝ} {Ω : Set E} {w : E → ℝ}
    (hw : MemWspZero 1 s Ω w) : Integrable (fracDiffQuot 1 s w) (volume.prod volume) :=
  memLp_one_iff_integrable.mp <| ENNReal.ofReal_one ▸ ((memLp_fracDiffQuot_iff zero_lt_one s
    (memWspZero_aemeasurable hw)).mpr hw.memWsp_univ.gagliardoEnergy_ne_top)

private lemma ae_ne_of_good_level {Ω : Set E} {u : E → EReal} (hu_c : ∀ x ∈ Ωᶜ, u x = 0)
    {k : ℝ} (hk : 0 < k) (hgood : volume {x ∈ Ω | u x = (k : EReal)} = 0) :
    ∀ᵐ x ∂volume, u x ≠ (k : EReal) := ae_iff.mpr <| measure_mono_null
  (t := {x ∈ Ω | u x = (k : EReal)}) (fun x hx ↦ ⟨by_contra fun hn ↦
    hx (by rw [hu_c x hn]; exact (EReal.coe_pos.mpr hk).ne), not_not.mp hx⟩) hgood

private lemma ae_abs_finiteFlux_le_one {u : E → EReal} (hu_nn : ∀ x : E, 0 ≤ u x) {Z : E × E → ℝ}
    (hZk : ∀ n : ℕ, MemLp (truncFlux u Z ((n : ℝ) + 1)) ∞ (volume.prod volume) ∧
      eLpNorm (truncFlux u Z ((n : ℝ) + 1)) ∞ (volume.prod volume) ≤ 1) :
    ∀ᵐ z ∂(volume.prod volume), |finiteFlux u Z z| ≤ 1 := by
  filter_upwards [ae_all_iff.mpr fun n ↦ ae_abs_le_one_of_eLpNorm_top (hZk n).1 (hZk n).2]
    with z hz
  rw [finiteFlux_def]; split_ifs with hlt; swap; · norm_num
  obtain ⟨n, hn⟩ := exists_nat_ge (max (u z.1).toReal (u z.2).toReal)
  have hbd (x : E) (hx : u x < ⊤) (hle : (u x).toReal ≤ max (u z.1).toReal (u z.2).toReal) :
      u x < (((n : ℝ) + 1 : ℝ) : EReal) := by
    rw [ereal_coe_toReal_of_nonneg_lt_top (hu_nn x) hx, EReal.coe_lt_coe_iff]; linarith
  rw [← show truncFlux u Z ((n : ℝ) + 1) z = Z z from by rw [truncFlux_def, ite_eq_left_iff.mpr
    fun h ↦ absurd ⟨hbd z.1 hlt.1 (le_max_left _ _), hbd z.2 hlt.2 (le_max_right _ _)⟩ h]]
  exact hz n

private lemma memWspZero_comp_mul_of_isW1InftyZero [Nontrivial E] {p s : ℝ} (hp : 1 ≤ p)
    (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {u : E → ℝ} (huT : ∀ k : ℝ, 0 < k → MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x)))
    {φ : E → ℝ} (hφ : IsW1InftyZero Ω φ) {S : ℝ → ℝ} (hSc : HasCompactSupport S) {L_S : ℝ≥0}
    (hSl : LipschitzWith L_S S) : MemWspZero p s Ω (fun x ↦ S (u x) * φ x) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨R, hR, hSk⟩ := evalCompactEReal_eq_comp_symmTruncEReal hSc; have huR := huT R hR
  obtain ⟨M_S, hMS_nn, hMS_bd, _⟩ := abs_compactLip_bound hSc hSl
  obtain ⟨⟨L_φ, hL_φ⟩, ⟨M_φ, hM_φ⟩, hφ_c⟩ := isW1InftyZero_iff.mp hφ
  have hMφ_nn : 0 ≤ M_φ := (abs_nonneg _).trans (hM_φ 0)
  have hφ_wsp := IsW1InftyZero.memWspZero hΩ hb hp hs0 hs1 hφ
  rw [show (fun x ↦ S (u x) * φ x) = fun x ↦ S (PDE.symmTrunc R (u x)) * φ x from funext fun x ↦
    by rw [show S (u x) = S (PDE.symmTrunc R (u x)) by
      simpa only [evalCompactEReal_coe, PDE.symmTruncEReal_coe] using hSk le_rfl (u x)]]
  have hSu_m : AEMeasurable (fun x ↦ S (PDE.symmTrunc R (u x))) volume :=
    hSl.continuous.measurable.comp_aemeasurable (memWspZero_aemeasurable huR)
  have hprod_m : AEMeasurable (fun x ↦ S (PDE.symmTrunc R (u x)) * φ x) volume :=
    hSu_m.mul hL_φ.continuous.measurable.aemeasurable
  have hprod_lp : MemLp (fun x ↦ S (PDE.symmTrunc R (u x)) * φ x) (ENNReal.ofReal p)
      (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]; exact ((by simpa only [Measure.restrict_univ] using
      hφ_wsp.memWsp_univ.memLp : MemLp φ (ENNReal.ofReal p) volume).const_mul M_S).mono
      hprod_m.aestronglyMeasurable (Eventually.of_forall fun _ ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hMS_nn]
        exact mul_le_mul_of_nonneg_right (hMS_bd _) (abs_nonneg _))
  have hD_φ := (memLp_fracDiffQuot_iff hp0 s (memWspZero_aemeasurable hφ_wsp)).mpr
    hφ_wsp.memWsp_univ.gagliardoEnergy_ne_top
  have hD_Su := (memLp_fracDiffQuot_iff hp0 s hSu_m).mpr <| ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.ofReal_ne_top (r := L_S)))
    huR.memWsp_univ.gagliardoEnergy_ne_top) (gagliardoEnergy_comp_le_of_lipschitz hp0.le s
    Set.univ L_S.coe_nonneg (fun a b ↦ by simpa only [Real.dist_eq] using hSl.dist_le_mul a b) _)
  have hD_prod := ((hD_φ.norm.const_mul M_S).add (hD_Su.norm.const_mul M_φ)).mono
    (aemeasurable_fracDiffQuot p s hprod_m).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, show fracDiffQuot p s (fun x ↦ S (PDE.symmTrunc R (u x)) * φ x) z =
        S (PDE.symmTrunc R (u z.1)) * fracDiffQuot p s φ z +
          φ z.2 * fracDiffQuot p s (fun x ↦ S (PDE.symmTrunc R (u x))) z by
        simp only [fracDiffQuot_def]; ring]
      refine (abs_add_le _ _).trans ?_; simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg hMS_nn (norm_nonneg _))
        (mul_nonneg hMφ_nn (norm_nonneg _))), Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hMS_bd _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hM_φ _) (abs_nonneg _)))
  exact (memWspZero_iff p s Ω _).mpr ⟨(memWsp_iff p s Set.univ _).mpr ⟨hprod_lp,
    (memLp_fracDiffQuot_iff hp0 s hprod_m).mp hD_prod⟩,
    (ae_restrict_mem hΩ.compl).mono fun x hx ↦ by simp [hφ_c x hx]⟩

private lemma setIntegral_swap_eq_of_symm {Ω : Set E} (hΩ : MeasurableSet Ω) {F : E × E → ℝ}
    (hF : ∀ z : E × E, F z.swap = F z) :
    ∫ z in (interactionNbr Ω)ᶜ ×ˢ Ω, F z ∂(volume.prod volume) =
      ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ, F z ∂(volume.prod volume) := by
  rw [← integral_indicator ((measurableSet_interactionNbr Ω).compl.prod hΩ),
    ← integral_indicator (hΩ.prod (measurableSet_interactionNbr Ω).compl),
    ← (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := (volume : Measure E))
      ).integral_comp (MeasurableEquiv.prodComm (α := E) (β := E)).measurableEmbedding _]
  refine integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  change ((interactionNbr Ω)ᶜ ×ˢ Ω).indicator F (y, x) = (Ω ×ˢ (interactionNbr Ω)ᶜ).indicator F
    (x, y)
  by_cases h : x ∈ Ω ∧ y ∈ (interactionNbr Ω)ᶜ
  · rw [indicator_of_mem (⟨h.2, h.1⟩ : (y, x) ∈ (interactionNbr Ω)ᶜ ×ˢ Ω), indicator_of_mem h,
      show F (y, x) = F (x, y) by simpa only [Prod.swap] using hF (x, y)]
  · rw [indicator_of_notMem (fun h' : (y, x) ∈ (interactionNbr Ω)ᶜ ×ˢ Ω ↦ h ⟨h'.2, h'.1⟩),
      indicator_of_notMem h]

/-! ### 2. Section 4 Step 5: Variational Inequality `step_5_variational_ineq` -/

/-- **Section 4 Step 5** (`main.tex:891–1128`): under the convergence hypotheses of
Theorem 3.4, the limit pair `(u, Z)` satisfies the variational inequality of Definition 1.1(5). -/
theorem step_5_variational_ineq [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    {p : ℕ → ℝ} (hp1 : ∀ j : ℕ, 1 < p j) (hsp : ∀ j : ℕ, s * p j < (Module.finrank ℝ E : ℝ))
    (hp_lim : Tendsto p atTop (𝓝 1))
    {uSeq : ℕ → E → ℝ} (hu : ∀ j : ℕ, IsRenormalizedFracPLaplaceSol (p j) s Ω f (uSeq j))
    {u : E → EReal} (hu_meas : Measurable u) (hu_nn : ∀ x : E, 0 ≤ u x)
    (hu_compl : ∀ x ∈ Ωᶜ, u x = 0)
    (hu_ae : ∀ᵐ x ∂volume, Tendsto (fun j ↦ (uSeq j x : EReal)) atTop (𝓝 (u x)))
    {Z : E × E → ℝ} (hZ_meas : Measurable Z) (hZ_symm : ∀ x y : E, Z (x, y) = -Z (y, x))
    (hZ_compl : ∀ z ∈ (nonlocalComplement Ω)ᶜ, Z z = 0)
    (hZ_indep : ∀ x ∈ Ω, ∀ y₁ ∈ (interactionNbr Ω)ᶜ, ∀ y₂ ∈ (interactionNbr Ω)ᶜ,
      Z (x, y₁) = Z (x, y₂))
    (hpair_A : ∀ q : ℝ, 1 ≤ q → q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) →
      ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E × E → ℝ},
        MemLp ψ q' ((volume.prod volume).restrict (interactionStrip Ω)) →
        Tendsto (fun j ↦ ∫ z in interactionStrip Ω,
          fracFlux (p j) s (uSeq j) z * ψ z ∂(volume.prod volume)) atTop
          (𝓝 (∫ z in interactionStrip Ω, Z z * ψ z ∂(volume.prod volume))))
    (hpair_Ω : ∀ y ∈ (interactionNbr Ω)ᶜ, ∀ q : ℝ, 1 ≤ q →
      q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) →
      ∀ {q' : ℝ≥0∞} [(ENNReal.ofReal q).HolderConjugate q'] {ψ : E → ℝ},
        MemLp ψ q' (volume.restrict Ω) →
        Tendsto (fun j ↦ ∫ x in Ω, powerFlux (p j) (uSeq j x) * ψ x ∂volume) atTop
          (𝓝 (∫ x in Ω, Z (x, y) * ψ x ∂volume)))
    {φ : E → ℝ} (hφ : IsW1InftyZero Ω φ) {S : ℝ → ℝ} (hS_cpt : HasCompactSupport S) {L_S : ℝ≥0}
    (hS_lip : LipschitzWith L_S S)
    (_hS_mono : MonotoneOn S (Set.Ioi 0) ∨ AntitoneOn S (Set.Ioi 0))
    (hSφ : ∀ᵐ t ∂volume.restrict (Set.Ici 0), ∀ x ∈ Ω, 0 ≤ deriv S t * φ x) :
    IntegrableOn (fun z : E × E ↦ finiteFlux u Z z *
        ((evalCompactEReal S (u z.1) * φ z.1 - evalCompactEReal S (u z.2) * φ z.2) /
          ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)))
        (nonlocalComplement Ω) (volume.prod volume) ∧
      IntegrableOn (fun x ↦ f x * (evalCompactEReal S (u x) * φ x)) Ω volume ∧
      ∫ z in nonlocalComplement Ω, finiteFlux u Z z *
          ((evalCompactEReal S (u z.1) * φ z.1 - evalCompactEReal S (u z.2) * φ z.2) /
            ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)) ∂(volume.prod volume) ≤
        ∫ x in Ω, f x * (evalCompactEReal S (u x) * φ x) ∂volume := by
  classical
  set N : ℕ := Module.finrank ℝ E; let μ₂ : Measure (E × E) := (volume : Measure E).prod volume
  let ν_A := μ₂.restrict (interactionStrip Ω); have hA_m := measurableSet_interactionStrip
    hΩ.measurableSet
  have hN_m := measurableSet_interactionNbr Ω
  have : IsFiniteMeasure ν_A :=
    isFiniteMeasure_restrict.mpr (measure_interactionStrip_lt_top hb).ne
  let v (j : ℕ) (x : E) : ℝ := if x ∈ Ω then max ((hu j).aemeasurable.mk (uSeq j) x) 0 else 0
  have hv_m (j) : Measurable (v j) := Measurable.ite hΩ.measurableSet
    ((hu j).aemeasurable.measurable_mk.max measurable_const) measurable_const
  have hv_nn (j x) : 0 ≤ v j x := by dsimp only [v]; split_ifs <;> [exact le_max_right _ _; rfl]
  have hv_c (j x) (hx : x ∈ Ωᶜ) : v j x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hv_ae (j) : uSeq j =ᵐ[volume] v j := by
    filter_upwards [(hu j).aemeasurable.ae_eq_mk, (hu j).ae_nonneg (hp1 j) hs0 hs1 hΩ hb hf
      hf_nn, ae_imp_of_ae_restrict (hu j).ae_eq_zero_compl] with x hmk hnn hc
    dsimp only [v]; by_cases hx : x ∈ Ω
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ← hmk, max_eq_left (show 0 ≤ uSeq j x from hnn)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, hc hx]
  have hu_ae_v : ∀ᵐ x ∂volume, Tendsto (fun j ↦ (v j x : EReal)) atTop (𝓝 (u x)) :=
    (hu_ae.and (ae_all_iff.mpr hv_ae)).mono fun _ ⟨htx, hvx⟩ ↦ htx.congr fun j ↦ by rw [hvx j]
  have hS2 {k : ℝ} (hk : 0 < k) := step_2_truncFlux_eLpNorm_le_one hs0 hs1 hΩ hb hf hf_nn hp1
    hsp hp_lim hu hu_meas hu_nn hu_compl hZ_meas hZ_symm hZ_compl hZ_indep hu_ae hpair_A hpair_Ω hk
  let w (x : E) : ℝ := evalCompactEReal S (u x) * φ x
  have hw_wsp : MemWspZero 1 s Ω w := memWspZero_evalCompactEReal_mul_of_isW1InftyZero hs0 hs1
    hΩ.measurableSet hb (fun _ hk ↦ (step_1_trunc_memWspZero hs0 hs1 hΩ hb hf hf_nn hp1 hp_lim hu
      hu_meas hu_compl hu_ae hk).1) hφ hS_cpt hS_lip
  have hDq_int := integrable_fracDiffQuot_of_memWspZero hw_wsp
  obtain ⟨⟨L_φ, hL_φ⟩, ⟨M_φ, hM_φ⟩, hφ_c⟩ := isW1InftyZero_iff.mp hφ
  obtain ⟨M_S, hMS_nn, hMS_bd, hSe_bd⟩ := abs_compactLip_bound hS_cpt hS_lip
  have hMφ_nn : 0 ≤ M_φ := (abs_nonneg _).trans (hM_φ 0)
  have hφ_m := hL_φ.continuous.measurable; have hS_m := hS_lip.continuous.measurable
  have hSe_m := measurable_evalCompactEReal hS_m
  have hnd_m : Measurable (fun z : E × E ↦ ‖z.1 - z.2‖) :=
    (continuous_fst.sub continuous_snd).norm.measurable
  have hfin_int : Integrable (fun z ↦ finiteFlux u Z z * fracDiffQuot 1 s w z) μ₂ :=
    hDq_int.mono ((measurable_finiteFlux hu_meas hZ_meas).aestronglyMeasurable.mul
      (aemeasurable_fracDiffQuot 1 s (memWspZero_aemeasurable hw_wsp)).aestronglyMeasurable)
      ((ae_abs_finiteFlux_le_one hu_nn fun n ↦ hS2 (by positivity : (0 : ℝ) < n + 1)).mono
        fun _ hz ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; exact
          mul_le_of_le_one_left (abs_nonneg _) hz)
  have hf_w_int : IntegrableOn (fun x ↦ f x * w x) Ω volume := (hf.norm.mul_const (M_S * M_φ)).mono'
    (hf.aestronglyMeasurable.mul ((hSe_m.comp hu_meas).mul hφ_m).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun x ↦ by
      dsimp only [w]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hSe_bd _) (hM_φ x) (abs_nonneg _) hMS_nn)
        (abs_nonneg _))
  obtain ⟨hsplit, hdisj₁, hdisj₂⟩ := nonlocalComplement_split_sets Ω
  have hΩN_m := hΩ.measurableSet.prod hN_m.compl; have hNΩ_m := hN_m.compl.prod hΩ.measurableSet
  let wj (j : ℕ) (x : E) : ℝ := S (v j x) * φ x
  have hpa (j : ℕ) : fracPLaplaceIntegrand (p j) s (uSeq j) (fun x ↦ S (uSeq j x) * φ x) =ᵐ[μ₂]
      fracPLaplaceIntegrand (p j) s (v j) (wj j) := ((Measure.quasiMeasurePreserving_fst.ae
    (hv_ae j)).and (Measure.quasiMeasurePreserving_snd.ae (hv_ae j))).mono fun _ ⟨h1, h2⟩ ↦ by
    simp only [fracPLaplaceIntegrand_def, wj, h1, h2]
  have hrem (j : ℕ) := rem_2_2_test_extension (hp1 j) hs0 hs1 hΩ hb hf (hu j)
    (memLp_top_of_bound hφ_m.aestronglyMeasurable.restrict M_φ
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hM_φ x))
    hS_cpt hS_lip (memWspZero_comp_mul_of_isW1InftyZero (hp1 j).le hs0 hs1 hΩ.measurableSet hb
      (fun _ hm ↦ (hu j).memWspZero_symmTrunc hm) hφ hS_cpt hS_lip)
  have hj_nc (j : ℕ) := (hrem j).1.congr_fun_ae (ae_restrict_of_ae (hpa j))
  have hj_eq (j : ℕ) : ∫ z in nonlocalComplement Ω,
      fracPLaplaceIntegrand (p j) s (v j) (wj j) z ∂μ₂ = ∫ x in Ω, f x * wj j x ∂volume := by
    rw [← integral_congr_ae (ae_restrict_of_ae (hpa j)), (hrem j).2.2]
    exact integral_congr_ae ((ae_restrict_of_ae (hv_ae j)).mono fun _ hx ↦ by simp only [wj, hx])
  have hj_split (j : ℕ) : ∫ z in nonlocalComplement Ω,
      fracPLaplaceIntegrand (p j) s (v j) (wj j) z ∂μ₂ =
      ∫ z in interactionStrip Ω, fracPLaplaceIntegrand (p j) s (v j) (wj j) z ∂μ₂ +
      2 * ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ, fracPLaplaceIntegrand (p j) s (v j) (wj j) z ∂μ₂ := by
    have hs1' : Ω ×ˢ (interactionNbr Ω)ᶜ ⊆ nonlocalComplement Ω := fun _ h ↦
      mem_nonlocalComplement.mpr (Or.inl h.1)
    have hs2' : (interactionNbr Ω)ᶜ ×ˢ Ω ⊆ nonlocalComplement Ω := fun _ h ↦
      mem_nonlocalComplement.mpr (Or.inr h.2)
    rw [hsplit, setIntegral_union hdisj₁ (hΩN_m.union hNΩ_m) ((hj_nc j).mono_set
        (interactionStrip_subset_nonlocalComplement Ω))
        (((hj_nc j).mono_set hs1').union ((hj_nc j).mono_set hs2')),
      setIntegral_union hdisj₂ hNΩ_m ((hj_nc j).mono_set hs1') ((hj_nc j).mono_set hs2'),
      setIntegral_swap_eq_of_symm hΩ.measurableSet (fracPLaplaceIntegrand_swap _ _ _ _)]; ring
  have hR_tend : Tendsto (fun j ↦ ∫ x in Ω, f x * wj j x ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * w x ∂volume)) := tendsto_integral_of_dominated_convergence
    (fun x ↦ |f x| * (M_S * M_φ)) (fun j ↦ hf.aestronglyMeasurable.mul
      (((hS_m.comp (hv_m j)).mul hφ_m).aestronglyMeasurable.restrict))
    (hf.norm.mul_const (M_S * M_φ)) (fun j ↦ Eventually.of_forall fun x ↦ by
      dsimp only [wj]; rw [Real.norm_eq_abs, abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hMS_bd _) (hM_φ x) (abs_nonneg _) hMS_nn) (abs_nonneg _))
    ((ae_restrict_of_ae hu_ae_v).mono fun _ htx ↦ tendsto_const_nhds.mul
      ((tendsto_comp_evalCompactEReal hS_cpt hS_lip htx).mul tendsto_const_nhds))
  obtain ⟨q₀, q'₀, p₀, hq₀1, hq₀_lt, _, hp₀, hsp₀, hp_mem⟩ :=
    exists_exp_bounds hs0 hs1 hp1 hsp hp_lim
  have hO_tend : Tendsto (fun j ↦ ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ,
      fracPLaplaceIntegrand (p j) s (v j) (wj j) z ∂μ₂) atTop (𝓝 (∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ,
        finiteFlux u Z z * fracDiffQuot 1 s w z ∂μ₂)) := by
    obtain ⟨y₀, hy₀⟩ := exists_mem_compl_interactionNbr hb
    obtain ⟨B, _, hBΩ⟩ := rem_3_4_powerFlux_bdd hs0 hs1 hq₀1.le hq₀_lt hΩ hb hf hf_nn hp1 hsp
      hp_lim hu
    let K (r : ℝ) (x : E) : ℝ := ∫ y in (interactionNbr Ω)ᶜ, ‖x - y‖ ^ (-((N : ℝ) + r * s))
    set C_tail : ℝ := ∫ w in (closedBall (0 : E) (1 / 2))ᶜ, ‖w‖ ^ (-((N : ℝ) + s)) ∂volume
    have hK_m (r : ℝ) : Measurable (K r) := by
      rw [show K r = fun x ↦ ∫ y, ((interactionNbr Ω)ᶜ).indicator (fun y ↦
        ‖x - y‖ ^ (-((N : ℝ) + r * s))) y ∂volume from funext fun _ ↦
          (integral_indicator hN_m.compl).symm]
      exact ((hnd_m.pow_const _).indicator (measurable_snd hN_m.compl)).stronglyMeasurable
        |>.integral_prod_right'.measurable
    have hsub {x : E} (hx : x ∈ Ω) : (interactionNbr Ω)ᶜ ⊆ (closedBall x (1 / 2))ᶜ := fun y hy hm ↦
      by rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hm
         linarith [one_le_norm_sub_of_mem_of_notMem_interactionNbr hx hy]
    have htail (x : E) : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-((N : ℝ) + s)))
        (closedBall x (1 / 2))ᶜ volume ∧
        ∫ y in (closedBall x (1 / 2))ᶜ, ‖x - y‖ ^ (-((N : ℝ) + s)) ∂volume = C_tail := by
      have hp := measurePreserving_add_right (volume : Measure E) x
      have he := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
      have hpre : (fun z : E ↦ z + x) ⁻¹' (closedBall x (1 / 2))ᶜ =
          (closedBall (0 : E) (1 / 2))ᶜ := by ext z; simp
      have hint := (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by linarith : -((N : ℝ) + s) < -(N : ℝ))
      have hcb : MeasurableSet (closedBall (0 : E) (1 / 2))ᶜ :=
        isClosed_closedBall.measurableSet.compl
      exact ⟨by rw [← hp.integrableOn_comp_preimage he, hpre]; exact hint.congr_fun (fun y _ ↦ by
        dsimp only [Function.comp_def]; rw [show x - (y + x) = -y by abel, norm_neg]) hcb, by
        rw [← hp.setIntegral_preimage_emb he, hpre]; exact setIntegral_congr_fun hcb fun y _ ↦ by
          rw [show x - (y + x) = -y by abel, norm_neg]⟩
    have hK_bd (r : ℝ) (hr1 : 1 ≤ r) {x : E} (hx : x ∈ Ω) : 0 ≤ K r x ∧ K r x ≤ C_tail := by
      obtain ⟨hb', hteq⟩ := htail x; have hs' := hb'.mono_set (hsub hx)
      have hle : ∀ y ∈ (interactionNbr Ω)ᶜ, ‖x - y‖ ^ (-((N : ℝ) + r * s)) ≤
          ‖x - y‖ ^ (-((N : ℝ) + s)) := fun y hy ↦ Real.rpow_le_rpow_of_exponent_le
        (one_le_norm_sub_of_mem_of_notMem_interactionNbr hx hy) (by nlinarith)
      have hr' := hs'.mono' (((continuous_sub_left x).norm.measurable.pow_const
        (-((N : ℝ) + r * s))).aestronglyMeasurable.restrict) ((ae_restrict_mem hN_m.compl).mono
        fun y hy ↦ by rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hle y hy)
      exact ⟨setIntegral_nonneg hN_m.compl (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        (setIntegral_mono_on hr' hs' hN_m.compl hle).trans ((setIntegral_mono_set hb'
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (hsub hx).eventuallySubset).trans_eq hteq)⟩
    have hK_tend {x : E} (hx : x ∈ Ω) : Tendsto (fun j ↦ K (p j) x) atTop (𝓝 (K 1 x)) :=
      tendsto_integral_of_dominated_convergence _ (fun j ↦ ((continuous_sub_left x
        ).norm.measurable.pow_const (-((N : ℝ) + p j * s))).aestronglyMeasurable.restrict)
        (by simpa only [one_mul, IntegrableOn] using (htail x).1.mono_set (hsub hx))
        (fun j ↦ (ae_restrict_mem hN_m.compl).mono fun y hy ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow_of_exponent_le
            (one_le_norm_sub_of_mem_of_notMem_interactionNbr hx hy) (by nlinarith [(hp1 j).le]))
        ((ae_restrict_mem hN_m.compl).mono fun y hy ↦ (tendsto_const_nhds (x := ‖x - y‖)).rpow
          (((tendsto_const_nhds (x := (N : ℝ))).add (hp_lim.mul tendsto_const_nhds)).neg)
          (Or.inl (by linarith [one_le_norm_sub_of_mem_of_notMem_interactionNbr hx hy])))
    have hFub_j (j : ℕ) : ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ, fracPLaplaceIntegrand (p j) s (v j)
          (wj j) z ∂μ₂ =
        ∫ x in Ω, powerFlux (p j) (v j x) * (S (v j x) * φ x * K (p j) x) ∂volume := by
      have hj' := (hj_nc j).mono_set (s := Ω ×ˢ (interactionNbr Ω)ᶜ)
        (fun _ h ↦ mem_nonlocalComplement.mpr (Or.inl h.1))
      rw [IntegrableOn, ← Measure.prod_restrict] at hj'
      rw [← Measure.prod_restrict, integral_prod _ hj']
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
      rw [setIntegral_congr_fun hN_m.compl (fun y hy ↦ by
        have hyc : y ∈ Ωᶜ := fun h ↦ hy (subset_interactionNbr Ω h)
        have h1 : 0 < ‖x - y‖ := by linarith [one_le_norm_sub_of_mem_of_notMem_interactionNbr hx hy]
        dsimp only [wj]; rw [fracPLaplaceIntegrand_def, hv_c j y hyc, hφ_c y hyc, sub_zero,
          mul_zero, sub_zero, ← powerFlux_apply, div_eq_mul_inv, ← Real.rpow_neg h1.le, mul_assoc] :
        ∀ y ∈ (interactionNbr Ω)ᶜ, fracPLaplaceIntegrand (p j) s (v j) (wj j) (x, y) =
          (powerFlux (p j) (v j x) * (S (v j x) * φ x)) * ‖x - y‖ ^ (-((N : ℝ) + p j * s))),
        integral_const_mul]; dsimp only [K]; ring
    have hFub_lim : ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ, finiteFlux u Z z * fracDiffQuot 1 s w z ∂μ₂ =
        ∫ x in Ω, Z (x, y₀) * (w x * K 1 x) ∂volume := by
      have hl' := hfin_int.integrableOn (s := Ω ×ˢ (interactionNbr Ω)ᶜ)
      rw [IntegrableOn, ← Measure.prod_restrict] at hl'
      rw [← Measure.prod_restrict, integral_prod _ hl']
      refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
      have hin (y) (hy : y ∈ (interactionNbr Ω)ᶜ) : finiteFlux u Z (x, y) *
          fracDiffQuot 1 s w (x, y) = (Z (x, y₀) * w x) * ‖x - y‖ ^ (-((N : ℝ) + 1 * s)) := by
        have hyc : y ∈ Ωᶜ := fun h ↦ hy (subset_interactionNbr Ω h)
        have h1 : 0 < ‖x - y‖ := by linarith [one_le_norm_sub_of_mem_of_notMem_interactionNbr hx hy]
        dsimp only [w]
        rw [fracDiffQuot_apply, hφ_c y hyc, mul_zero, sub_zero, one_mul, div_one, div_eq_mul_inv,
          ← Real.rpow_neg h1.le, show -((N : ℝ) + s) = -((N : ℝ) + 1 * s) by ring]
        by_cases hux : u x < ⊤
        · have huy : u y < ⊤ := (hu_compl y hyc).symm ▸ EReal.coe_lt_top 0
          rw [finiteFlux_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hux, huy⟩ h,
            hZ_indep x hx y hy y₀ hy₀]; ring
        · simp only [top_le_iff.mp (not_lt.mp hux), evalCompactEReal_top, zero_mul, mul_zero]
      rw [setIntegral_congr_fun hN_m.compl hin, integral_const_mul]; dsimp only [K]; ring
    simp_rw [hFub_j]; rw [hFub_lim]; let ν_Ω := volume.restrict Ω
    have : IsFiniteMeasure ν_Ω := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let h_j (j : ℕ) (x : E) : ℝ := S (v j x) * φ x * K (p j) x; let h_lim (x : E) : ℝ := w x * K 1 x
    have hC_nn : 0 ≤ C_tail := setIntegral_nonneg isClosed_closedBall.measurableSet.compl
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hh_aux {a c : ℝ} (ha : |a| ≤ M_S) (hc0 : 0 ≤ c) (hc : c ≤ C_tail) (x : E) :
        |a * φ x * c| ≤ M_S * M_φ * C_tail := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc0]; exact mul_le_mul (mul_le_mul ha (hM_φ x)
        (abs_nonneg _) hMS_nn) hc hc0 (mul_nonneg hMS_nn hMφ_nn)
    have hh_bd (j) : ∀ᵐ x ∂ν_Ω, |h_j j x| ≤ M_S * M_φ * C_tail := (ae_restrict_mem
      hΩ.measurableSet).mono fun x hx ↦ hh_aux (hMS_bd _) (hK_bd (p j) (hp1 j).le hx).1
      (hK_bd (p j) (hp1 j).le hx).2 x
    have hh_lbd : ∀ᵐ x ∂ν_Ω, |h_lim x| ≤ M_S * M_φ * C_tail := (ae_restrict_mem
      hΩ.measurableSet).mono fun x hx ↦ hh_aux (hSe_bd _) (hK_bd 1 le_rfl hx).1
      (hK_bd 1 le_rfl hx).2 x
    have hh_ae : ∀ᵐ x ∂ν_Ω, Tendsto (fun j ↦ h_j j x) atTop (𝓝 (h_lim x)) := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet, ae_restrict_of_ae hu_ae_v] with x hx htx
      exact ((tendsto_comp_evalCompactEReal hS_cpt hS_lip htx).mul tendsto_const_nhds).mul
        (hK_tend hx)
    have hh_lm : Measurable h_lim := ((hSe_m.comp hu_meas).mul hφ_m).mul (hK_m 1)
    have hpair_v : Tendsto (fun j ↦ ∫ x, powerFlux (p j) (v j x) * h_lim x ∂ν_Ω) atTop
        (𝓝 (∫ x, Z (x, y₀) * h_lim x ∂ν_Ω)) := by
      rw [show (fun j ↦ ∫ x, powerFlux (p j) (v j x) * h_lim x ∂ν_Ω) = fun j ↦ ∫ x in Ω,
        powerFlux (p j) (uSeq j x) * h_lim x ∂volume from funext fun j ↦ integral_congr_ae
          ((ae_restrict_of_ae (hv_ae j)).mono fun _ hx ↦ by simp only [← hx])]
      exact hpair_Ω y₀ hy₀ q₀ hq₀1.le hq₀_lt (q' := ENNReal.ofReal q'₀)
        (memLp_of_ae_abs_le hh_lm.aestronglyMeasurable (memLp_const _) hh_lbd)
    exact weak_mul_bdd_tendsto (μ := ν_Ω) (q := ENNReal.ofReal q₀) (q' := ENNReal.ofReal q'₀)
      ENNReal.ofReal_ne_top (B := B) (fun j ↦ (hBΩ j).1.ae_eq
        ((ae_restrict_of_ae (hv_ae j)).mono fun _ hx ↦ by simp only [hx]))
      (fun j ↦ by dsimp only [ν_Ω]; rw [eLpNorm_congr_ae (f := fun x ↦ powerFlux (p j) (v j x))
        (g := fun x ↦ powerFlux (p j) (uSeq j x)) ((ae_restrict_of_ae (hv_ae j)).mono
          fun _ hx ↦ by simp only [← hx])]; exact (hBΩ j).2.1)
      (fun j ↦ (((hS_m.comp (hv_m j)).mul hφ_m).mul (hK_m (p j))).aestronglyMeasurable)
      hh_lm.aestronglyMeasurable (memLp_const (M_S * M_φ * C_tail)) (fun _ ↦ by positivity)
      hh_bd hh_lbd hh_ae hpair_v
  obtain ⟨R₀, hR₀⟩ := hS_cpt.isBounded.subset_ball (0 : ℝ)
  have hS_zg (t : ℝ) (ht : max R₀ 1 ≤ |t|) : S t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
    by have hlt : |t| < R₀ := by simpa only [Real.norm_eq_abs, mem_ball_zero_iff] using hR₀ hm
       linarith [le_max_left R₀ 1]
  choose k_seq hk_ge hk_good using fun m : ℕ ↦ exists_good_level_ge hb hu_meas (max R₀ 1 + m)
  have hk_pos (m : ℕ) : 0 < k_seq m := by linarith [le_max_right R₀ 1, hk_ge m]
  obtain ⟨B₀, _, hB₀⟩ := uniform_eLpNorm_fracFlux_le hs0 hs1 hp₀ hsp₀ hq₀1.le hq₀_lt hΩ hb hf hf_nn
  obtain ⟨R₀', hR₀'⟩ := (isBounded_interactionNbr hb).subset_ball (0 : E); set R₁ := max R₀' 1
  have hA_sub : interactionStrip Ω ⊆ closedBall (0 : E) R₁ ×ˢ closedBall (0 : E) R₁ := by
    have hNs : interactionNbr Ω ⊆ closedBall (0 : E) R₁ := fun _ hx ↦
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp (hR₀' hx)).le.trans (le_max_left _ _))
    rintro ⟨x, y⟩ h; exact (mem_interactionStrip.mp h).elim
      (fun ⟨hx, hy⟩ ↦ ⟨hNs (subset_interactionNbr Ω hx), hNs hy⟩)
      fun ⟨hx, hy⟩ ↦ ⟨hNs hx, hNs (subset_interactionNbr Ω hy)⟩
  set q : ℝ := max 2 ((N : ℝ) / (1 - s) + 1); set r : ℝ := q + 1; set q'r : ℝ := q / (q - 1)
  have hq1 : 1 < q := by linarith [le_max_left 2 ((N : ℝ) / (1 - s) + 1)]
  have hqr : q < r := by dsimp only [r]; linarith
  have hconj_qre : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q'r) :=
    (Real.holderConjugate_iff.mpr ⟨hq1, by
      dsimp only [q'r]; field_simp [(sub_pos.mpr hq1).ne']; ring⟩).ennrealOfReal
  have hq'r_pos : 0 < q'r := by positivity
  have hsN : s < (N : ℝ) := hs1.trans_le (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))
  have he_neg : -((N : ℝ)) < (1 - (N : ℝ) - s) * q'r := by
    have hq_gt : (N : ℝ) / (1 - s) < q := (lt_add_one _).trans_le (le_max_right 2 _)
    have hNs : (N : ℝ) < (1 - s) * q := by nlinarith [(div_lt_iff₀ (sub_pos.mpr hs1)).mp hq_gt]
    have hdiv : ((N : ℝ) + s - 1) * q'r < (N : ℝ) := by
      dsimp only [q'r]; rw [mul_div_assoc', div_lt_iff₀ (sub_pos.mpr hq1)]; nlinarith
    linarith
  obtain ⟨J₀, hJ₀⟩ := (hp_lim.eventually (Iio_mem_nhds
    (lt_add_of_pos_right 1 (by positivity : (0 : ℝ) < 1 / r)))).exists_forall_of_atTop
  let D_h (z : E × E) : ℝ := (L_φ : ℝ) * M_S * (‖z.1 - z.2‖ ^ (1 - (N : ℝ) - s) + 2 * R₁)
  have hDh_nn (z) : 0 ≤ D_h z := mul_nonneg (by positivity)
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith [le_max_right R₀' 1]))
  have hDh_mem : MemLp D_h (ENNReal.ofReal q'r) ν_A := by
    set e : ℝ := (1 - (N : ℝ) - s) * q'r
    have hcb : MeasurableSet (closedBall (0 : E) R₁) := isClosed_closedBall.measurableSet
    have h1Ns : 1 - (N : ℝ) - s < 0 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
      linarith
    have hC_lt : ∫⁻ x in closedBall (0 : E) R₁, ∫⁻ y in closedBall (0 : E) R₁,
        ‖x - y‖ₑ ^ e ∂volume ∂volume < ⊤ := by
      refine lt_of_le_of_lt (setLIntegral_mono' hcb fun x hx ↦ ((setLIntegral_mono' hcb
        fun _ _ ↦ le_rfl).trans (lintegral_mono_set (fun y hy ↦ mem_closedBall.mpr (by
          linarith [dist_triangle_right y x 0, mem_closedBall.mp hx, mem_closedBall.mp hy]) :
          closedBall (0 : E) R₁ ⊆ closedBall x (2 * R₁)))).trans_eq
        (TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := E) (mu := volume) (s := e) he_neg
          (by linarith [le_max_right R₀' 1]) x)) ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isBounded_closedBall.measure_lt_top
    have hkl : ∫⁻ z, ‖‖z.1 - z.2‖ ^ (1 - (N : ℝ) - s)‖ₑ ^ q'r ∂ν_A < ⊤ := by
      refine ((lintegral_mono (g := fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ e) fun z ↦ ?_).trans
        (lintegral_mono_set hA_sub)).trans_lt ?_
      · rcases eq_or_ne z.1 z.2 with heq | hne
        · simp [heq, Real.zero_rpow h1Ns.ne, ENNReal.zero_rpow_of_pos hq'r_pos]
        · have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne); dsimp only [e]
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hd.le _),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hd.le _) hq'r_pos.le,
            ← Real.rpow_mul hd.le, ← ENNReal.ofReal_rpow_of_pos hd, ofReal_norm]
      · rw [← Measure.prod_restrict]
        exact (lintegral_prod (fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ e)
          ((measurable_fst.sub measurable_snd).eNorm.pow_const e).aemeasurable).trans_lt hC_lt
    have hker_mem : MemLp (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (1 - (N : ℝ) - s))
        (ENNReal.ofReal q'r) ν_A := by
      rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq'r_pos).ne'
        ENNReal.ofReal_ne_top (hnd_m.pow_const _).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq'r_pos.le]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hkl.ne
    exact (hker_mem.add (memLp_const (2 * R₁))).const_mul ((L_φ : ℝ) * M_S)
  let h₁ (j : ℕ) (z : E × E) : ℝ :=
    ((φ z.1 - φ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) / p j + s)) * ((S (v j z.1) + S (v j z.2)) / 2)
  let h₁_lim (z : E × E) : ℝ := ((φ z.1 - φ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) + s)) *
    ((evalCompactEReal S (u z.1) + evalCompactEReal S (u z.2)) / 2)
  have hh₁_m (j) : Measurable (h₁ j) := (((hφ_m.comp measurable_fst).sub
    (hφ_m.comp measurable_snd)).div (hnd_m.pow_const _)).mul ((((hS_m.comp ((hv_m j).comp
    measurable_fst)).add (hS_m.comp ((hv_m j).comp measurable_snd))).div_const 2))
  have hh₁_lm : Measurable h₁_lim := (((hφ_m.comp measurable_fst).sub
    (hφ_m.comp measurable_snd)).div (hnd_m.pow_const _)).mul ((((hSe_m.comp (hu_meas.comp
    measurable_fst)).add (hSe_m.comp (hu_meas.comp measurable_snd))).div_const 2))
  have hh₁_aux (r₀ : ℝ) (hr₀ : 1 ≤ r₀) {z : E × E} (hzA : z ∈ interactionStrip Ω)
      (hne : z.1 ≠ z.2) {a b : ℝ} (ha : |a| ≤ M_S) (hb' : |b| ≤ M_S) :
      |((φ z.1 - φ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) / r₀ + s)) * ((a + b) / 2)| ≤ D_h z := by
    have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hzd : ‖z.1 - z.2‖ ≤ 2 * R₁ := (norm_sub_le z.1 z.2).trans (by
      linarith [mem_closedBall_zero_iff.mp (hA_sub hzA).1,
        mem_closedBall_zero_iff.mp (hA_sub hzA).2])
    have hker : ‖z.1 - z.2‖ / ‖z.1 - z.2‖ ^ ((N : ℝ) / r₀ + s) ≤
        ‖z.1 - z.2‖ ^ (1 - (N : ℝ) - s) + 2 * R₁ := by
      rw [show ‖z.1 - z.2‖ / ‖z.1 - z.2‖ ^ ((N : ℝ) / r₀ + s) = ‖z.1 - z.2‖ ^ (1 - (N : ℝ) / r₀ - s)
        by nth_rw 1 [← Real.rpow_one ‖z.1 - z.2‖]; rw [← Real.rpow_sub hd]; congr 1; ring]
      rcases le_or_gt ‖z.1 - z.2‖ 1 with hd1 | hd1
      · exact (Real.rpow_le_rpow_of_exponent_ge hd hd1
          (by linarith [div_le_self (Nat.cast_nonneg N) hr₀])).trans
          (le_add_of_nonneg_right (by positivity))
      · exact ((Real.rpow_le_rpow_of_exponent_le hd1.le (z := 1)
          (by linarith [show 0 ≤ (N : ℝ) / r₀ by positivity])).trans_eq (Real.rpow_one _)).trans
          (hzd.trans (le_add_of_nonneg_left (Real.rpow_nonneg hd.le _)))
    rw [abs_mul, abs_div, abs_of_nonneg (Real.rpow_nonneg hd.le _)]
    have hlip : |φ z.1 - φ z.2| ≤ (L_φ : ℝ) * ‖z.1 - z.2‖ := by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hL_φ.dist_le_mul z.1 z.2
    have hSavg : |(a + b) / 2| ≤ M_S := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith [abs_add_le a b]
    exact (mul_le_mul (div_le_div_of_nonneg_right hlip (Real.rpow_nonneg hd.le _)) hSavg
      (abs_nonneg _) (by positivity)).trans ((le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hker (by positivity)))
  have hne_ae2 : ∀ᵐ z ∂ν_A, z.1 ≠ z.2 := ae_restrict_of_ae ae_ne_prod_volume
  have hu_ae2 : ∀ᵐ z ∂ν_A, Tendsto (fun j ↦ (v j z.1 : EReal)) atTop (𝓝 (u z.1)) ∧
      Tendsto (fun j ↦ (v j z.2 : EReal)) atTop (𝓝 (u z.2)) := ae_restrict_of_ae
    ((Measure.quasiMeasurePreserving_fst.ae hu_ae_v).and
      (Measure.quasiMeasurePreserving_snd.ae hu_ae_v))
  have hh₁_bd (j) : ∀ᵐ z ∂ν_A, |h₁ j z| ≤ D_h z := (ae_restrict_mem hA_m).mp
    (hne_ae2.mono fun _ hne hzA ↦ hh₁_aux (p j) (hp1 j).le hzA hne (hMS_bd _) (hMS_bd _))
  have hh₁_lbd : ∀ᵐ z ∂ν_A, |h₁_lim z| ≤ D_h z := (ae_restrict_mem hA_m).mp
    (hne_ae2.mono fun _ hne hzA ↦ by
      simpa only [div_one] using hh₁_aux 1 le_rfl hzA hne (hSe_bd _) (hSe_bd _))
  have hh₁_ae : ∀ᵐ z ∂ν_A, Tendsto (fun j ↦ h₁ j z) atTop (𝓝 (h₁_lim z)) := by
    filter_upwards [hne_ae2, hu_ae2] with z hne ⟨ht1, ht2⟩
    have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (tendsto_const_nhds.div (tendsto_const_nhds.rpow (((tendsto_const_nhds.div hp_lim
      one_ne_zero).add tendsto_const_nhds).trans (by rw [div_one])) (Or.inl hd.ne'))
      (Real.rpow_pos_of_pos hd _).ne').mul (((tendsto_comp_evalCompactEReal hS_cpt hS_lip ht1).add
        (tendsto_comp_evalCompactEReal hS_cpt hS_lip ht2)).div_const 2)
  have hh₁_mem (j) := memLp_of_ae_abs_le (hh₁_m j).aestronglyMeasurable hDh_mem (hh₁_bd j)
  have hh₁_lmem := memLp_of_ae_abs_le hh₁_lm.aestronglyMeasurable hDh_mem hh₁_lbd
  have hlevel (m : ℕ) :
      ∫ z in interactionStrip Ω, truncFlux u Z (k_seq m) z * fracDiffQuot 1 s w z ∂μ₂ +
        2 * ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ, finiteFlux u Z z * fracDiffQuot 1 s w z ∂μ₂ ≤
      ∫ x in Ω, f x * w x ∂volume := by
    set k := k_seq m; have hk := hk_pos m; have hgood := hk_good m
    have hS0 (t : ℝ) (ht : k ≤ |t|) : S t = 0 :=
      hS_zg t ((le_add_of_nonneg_right (Nat.cast_nonneg m)).trans ((hk_ge m).trans ht))
    have hZk_mem := (hS2 hk).1; have hZk_le := (hS2 hk).2
    have hZ_sign := step_3_truncFlux_sign_eq hs0 hs1 hΩ hb hf hf_nn hp1 hsp hp_lim hu hu_meas
      hu_nn hu_compl hZ_meas hZ_symm hZ_compl hZ_indep hu_ae hpair_A hpair_Ω hk
    have hZk_w_int : Integrable (fun z ↦ truncFlux u Z k z * fracDiffQuot 1 s w z) ν_A :=
      hDq_int.restrict.mono ((measurable_truncFlux hu_meas hZ_meas k).aestronglyMeasurable.mul
        (aemeasurable_fracDiffQuot 1 s (memWspZero_aemeasurable hw_wsp)).aestronglyMeasurable
        ).restrict ((ae_restrict_of_ae (ae_abs_le_one_of_eLpNorm_top hZk_mem hZk_le)).mono
          fun _ hz ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; exact
            mul_le_of_le_one_left (abs_nonneg _) hz)
    let G (j : ℕ) : Set (E × E) := {z ∈ interactionStrip Ω | v j z.1 < k ∧ v j z.2 < k}
    let G_lim : Set (E × E) := {z ∈ interactionStrip Ω | u z.1 < (k : EReal) ∧ u z.2 < (k : EReal)}
    let g₁ (j : ℕ) : E × E → ℝ := (G j).indicator (fracFlux (p j) s (v j))
    let I₁ (j : ℕ) (z : E × E) : ℝ := g₁ j z * h₁ j z
    have hG_m (j) : MeasurableSet (G j) := hA_m.inter ((measurableSet_lt ((hv_m j).comp
      measurable_fst) measurable_const).inter (measurableSet_lt ((hv_m j).comp measurable_snd)
      measurable_const))
    have hGlim_m : MeasurableSet G_lim := hA_m.inter (((hu_meas.comp measurable_fst)
      measurableSet_Iio).inter ((hu_meas.comp measurable_snd) measurableSet_Iio))
    have hg₁_m (j) : Measurable (g₁ j) := (measurable_fracFlux (p j) s (hv_m j)).indicator (hG_m j)
    have hbase_nn : 0 ≤ ν_A.real univ + k * ∫ x in Ω, f x ∂volume + 1 := by
      linarith [measureReal_nonneg (μ := ν_A) (s := univ), mul_nonneg hk.le
        (integral_nonneg_of_ae hf_nn)]
    set B_r : ℝ := (ν_A.real univ + k * ∫ x in Ω, f x ∂volume + 1) ^ (1 / r)
    have hBr_nn : 0 ≤ B_r := Real.rpow_nonneg hbase_nn _
    have hg₁_Lr (j : ℕ) (hj : J₀ ≤ j) : MemLp (g₁ j) (ENNReal.ofReal r) ν_A ∧
        eLpNorm (g₁ j) (ENNReal.ofReal r) ν_A ≤ ENNReal.ofReal B_r := by
      have hp0 : 0 < p j := zero_lt_one.trans (hp1 j); have hr_pos : 0 < r := by linarith
      have hα0 : 0 ≤ (p j - 1) * r / p j :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr (hp1 j).le) hr_pos.le) hp0.le
      have hα1 : (p j - 1) * r / p j ≤ 1 := (div_le_one hp0).mpr <| by
        have hlt : p j - 1 < 1 / r := by linarith [hJ₀ j hj]
        nlinarith [(lt_div_iff₀ hr_pos).mp hlt, hp1 j]
      let Tj (x : E) : ℝ := PDE.symmTrunc k (v j x)
      have hE_le : gagliardoEnergy (p j) s Set.univ Tj ≤
          ENNReal.ofReal (k * ∫ x in Ω, f x ∂volume) := by
        have hTj_ae : Tj =ᵐ[volume.restrict Set.univ] fun x ↦ PDE.symmTrunc k (uSeq j x) := by
          rw [Measure.restrict_univ]
          exact (hv_ae j).symm.mono fun _ hx ↦ congrArg _ hx
        rw [gagliardoEnergy_congr_ae hTj_ae]
        have hsemi := lem_2_4_symmTrunc_energy (hp1 j) hs0 hs1 hΩ hb hf hf_nn (hu j) hk
        rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
          one_div_mul_cancel hp0.ne', Real.rpow_one] at hsemi
        rw [← ENNReal.ofReal_toReal
          ((hu j).memWspZero_symmTrunc hk).memWsp_univ.gagliardoEnergy_ne_top]
        exact ENNReal.ofReal_le_ofReal hsemi
      have hpt : ∀ᵐ z ∂ν_A, ‖g₁ j z‖ₑ ^ r ≤
          1 + ‖Tj z.1 - Tj z.2‖ₑ ^ p j / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + p j * s) := by
        filter_upwards [hne_ae2] with z hne
        by_cases hzG : z ∈ G j; swap
        · simp only [g₁, indicator_of_notMem hzG, eNorm_zero, ENNReal.zero_rpow_of_pos hr_pos,
            zero_le]
        have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hT1 := PDE.symmTrunc_eq_self (abs_le.mpr ⟨by linarith [hv_nn j z.1], hzG.2.1.le⟩)
        have hT2 := PDE.symmTrunc_eq_self (abs_le.mpr ⟨by linarith [hv_nn j z.2], hzG.2.2.le⟩)
        set d : ℝ := |Tj z.1 - Tj z.2| / ‖z.1 - z.2‖ ^ ((N : ℝ) / p j + s)
        have hrp : |g₁ j z| ^ r = (d ^ p j) ^ ((p j - 1) * r / p j) := by
          dsimp only [g₁, d]; rw [indicator_of_mem hzG, abs_fracFlux (hp1 j), ← hT1, ← hT2,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
            show p j * ((p j - 1) * r / p j) = (p j - 1) * r by field_simp [hp0.ne']]
        have heq_rhs : ENNReal.ofReal (1 + d ^ p j) =
            1 + ‖Tj z.1 - Tj z.2‖ₑ ^ p j / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + p j * s) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]; congr 1
          dsimp only [d]; rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), show ((N : ℝ) / p j + s) * p j = (N : ℝ) + p j * s
              by field_simp [hp0.ne'], ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hd _),
            ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_rpow_of_pos hd, ofReal_norm]
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le,
          hrp, ← heq_rhs]
        exact ENNReal.ofReal_le_ofReal (real_rpow_le_one_add (by positivity) hα0 hα1)
      have hlint : ∫⁻ z, ‖g₁ j z‖ₑ ^ r ∂ν_A ≤ ENNReal.ofReal (B_r ^ r) := by
        have h1 := lintegral_mono_ae hpt
        rw [lintegral_add_left measurable_const, lintegral_one] at h1
        have hTj_m : Measurable Tj := (PDE.continuous_symmTrunc k).measurable.comp (hv_m j)
        have h2 : ∫⁻ z, ‖Tj z.1 - Tj z.2‖ₑ ^ p j / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + p j * s) ∂ν_A ≤
            gagliardoEnergy (p j) s Set.univ Tj := (setLIntegral_le_lintegral _ _).trans_eq <| by
          rw [gagliardoEnergy_def, Measure.restrict_univ]
          exact lintegral_prod _ ((((hTj_m.comp measurable_fst).sub
            (hTj_m.comp measurable_snd)).eNorm.pow_const _).div
            ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const _)).aemeasurable
        have hmf : 0 ≤ k * ∫ x in Ω, f x ∂volume := mul_nonneg hk.le (integral_nonneg_of_ae hf_nn)
        refine h1.trans ((add_le_add le_rfl (h2.trans hE_le)).trans ?_)
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν_A univ), ← measureReal_def,
          ← ENNReal.ofReal_add measureReal_nonneg hmf]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [B_r]; rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hr_pos.ne',
          Real.rpow_one]; linarith
      have heLp : eLpNorm (g₁ j) (ENNReal.ofReal r) ν_A ≤ ENNReal.ofReal B_r := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
          ENNReal.ofReal_ne_top (hg₁_m j).aestronglyMeasurable, ENNReal.toReal_ofReal hr_pos.le]
        exact (ENNReal.rpow_le_rpow hlint (one_div_pos.mpr hr_pos).le).trans_eq (by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hBr_nn r)
            (one_div_pos.mpr hr_pos).le, ← Real.rpow_mul hBr_nn, mul_one_div_cancel hr_pos.ne',
            Real.rpow_one])
      exact ⟨lt_of_le_of_lt heLp ENNReal.ofReal_lt_top, heLp⟩
    have hne_ae := ae_ne_of_good_level hu_compl hk hgood
    have hev_one : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, v j x < k ↔ u x < (k : EReal) :=
      (hu_ae_v.and hne_ae).mono fun _ ⟨htx, hne⟩ ↦
        (lt_or_gt_of_ne hne).elim (fun hlt ↦ (htx.eventually (Iio_mem_nhds hlt)).mono fun _ hj ↦
          ⟨fun _ ↦ hlt, fun _ ↦ EReal.coe_lt_coe_iff.mp hj⟩) fun hgt ↦
          (htx.eventually (Ioi_mem_nhds hgt)).mono fun _ hj ↦
            ⟨fun h ↦ absurd (EReal.coe_lt_coe_iff.mp hj) (not_lt.mpr h.le),
              fun h ↦ absurd h (not_lt_of_gt hgt)⟩
    have hev_G : ∀ᵐ z ∂ν_A, ∀ᶠ j in atTop, z ∈ G j ↔ z ∈ G_lim := by
      filter_upwards [ae_restrict_mem hA_m, ae_restrict_of_ae
        ((Measure.quasiMeasurePreserving_fst.ae hev_one).and
          (Measure.quasiMeasurePreserving_snd.ae hev_one))] with z hzA ⟨h1, h2⟩
      exact (h1.and h2).mono fun _ ⟨hj1, hj2⟩ ↦ by
        simp only [G, G_lim, mem_ofPred_eq, hzA, true_and, hj1, hj2]
    have hweak_inf (ψ₀ : E × E → ℝ) (hψ₀ : MemLp ψ₀ ∞ ν_A) :
        Tendsto (fun j ↦ ∫ z, g₁ j z * ψ₀ z ∂ν_A) atTop
          (𝓝 (∫ z, truncFlux u Z k z * ψ₀ z ∂ν_A)) := by
      have hψ_m := hψ₀.aestronglyMeasurable; set M₀ : ℝ := (eLpNorm ψ₀ ∞ ν_A).toReal
      have hv_prod (j : ℕ) : fracFlux (p j) s (v j) =ᵐ[ν_A] fracFlux (p j) s (uSeq j) :=
        ae_restrict_of_ae (fracFlux_congr_ae (p j) s (hv_ae j).symm)
      have hBA (j : ℕ) := hB₀ (p j) (hp_mem j) (uSeq j) (hu j)
      have hind_bd {T : Set (E × E)} : ∀ᵐ z ∂ν_A, |T.indicator ψ₀ z| ≤ M₀ :=
        (ae_abs_le_eLpNorm_top hψ₀).mono fun z hz ↦ if h : z ∈ T then by
          rw [indicator_of_mem h]; exact hz else by
          rw [indicator_of_notMem h, abs_zero]; exact ENNReal.toReal_nonneg
      have hw_tend : Tendsto (fun j ↦ ∫ z, fracFlux (p j) s (v j) z * G_lim.indicator ψ₀ z ∂ν_A)
          atTop (𝓝 (∫ z, Z z * G_lim.indicator ψ₀ z ∂ν_A)) := by
        rw [show (fun j ↦ ∫ z, fracFlux (p j) s (v j) z * G_lim.indicator ψ₀ z ∂ν_A) =
          fun j ↦ ∫ z in interactionStrip Ω, fracFlux (p j) s (uSeq j) z * G_lim.indicator ψ₀ z
            ∂μ₂ from funext fun j ↦ integral_congr_ae ((hv_prod j).mono fun _ hz ↦ by
              simp only [hz])]
        exact hpair_A q₀ hq₀1.le hq₀_lt (q' := ENNReal.ofReal q'₀) (memLp_of_ae_abs_le
          (hψ_m.indicator hGlim_m) (memLp_const M₀) hind_bd)
      refine ((weak_mul_bdd_tendsto (q := ENNReal.ofReal q₀) (q' := ENNReal.ofReal q'₀)
        ENNReal.ofReal_ne_top (fun j ↦ (hBA j).1.ae_eq (hv_prod j).symm)
        (fun j ↦ by dsimp only [ν_A]; exact (eLpNorm_congr_ae (hv_prod j)) ▸ (hBA j).2)
        (fun j ↦ hψ_m.indicator (hG_m j)) (hψ_m.indicator hGlim_m) (memLp_const M₀)
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ hind_bd) hind_bd
        (hev_G.mono fun z hz ↦ tendsto_const_nhds.congr' (hz.mono fun _ hj ↦ by
          by_cases h : z ∈ G_lim <;> simp [h, hj.mpr, (not_iff_not.mpr hj).mpr])) hw_tend).congr'
        (Eventually.of_forall fun j ↦ integral_congr_ae (Eventually.of_forall fun z ↦ by
          by_cases h : z ∈ G j <;> simp [g₁, h, mul_comm]))).trans_eq (congrArg 𝓝
            (integral_congr_ae ((ae_restrict_mem hA_m).mono fun z hA ↦ by
              have hzG : z ∈ G_lim ↔ u z.1 < (k : EReal) ∧ u z.2 < (k : EReal) :=
                ⟨fun h ↦ h.2, fun h ↦ ⟨hA, h⟩⟩
              by_cases h : u z.1 < (k : EReal) ∧ u z.2 < (k : EReal)
              · dsimp only; rw [indicator_of_mem (hzG.mpr h), truncFlux_def,
                  ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
              · dsimp only; rw [indicator_of_notMem (mt hzG.mp h), truncFlux_def,
                  ite_eq_right_iff.mpr fun hc ↦ absurd hc h, mul_zero, zero_mul])))
    have hgLim_mem : MemLp (truncFlux u Z k) (ENNReal.ofReal r) ν_A :=
      (hZk_mem.restrict (interactionStrip Ω)).mono_exponent le_top
    have hI₁_int (j : ℕ) (hj : J₀ ≤ j) : Integrable (I₁ j) ν_A :=
      ((hg₁_Lr j hj).1.mono_exponent (ENNReal.ofReal_le_ofReal hqr.le)).integrable_mul (hh₁_mem j)
    have hI₁_lim_int : Integrable (fun z ↦ truncFlux u Z k z * h₁_lim z) ν_A :=
      (hgLim_mem.mono_exponent (ENNReal.ofReal_le_ofReal hqr.le)).integrable_mul hh₁_lmem
    have hI₁_tend : Tendsto (fun j ↦ ∫ z, I₁ j z ∂ν_A) atTop
        (𝓝 (∫ z, truncFlux u Z k z * h₁_lim z ∂ν_A)) :=
      (tendsto_add_atTop_iff_nat J₀).mp <| weak_mul_bdd_tendsto ENNReal.ofReal_ne_top
        (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q'r)
        (fun j ↦ (hg₁_Lr (j + J₀) (by omega)).1.mono_exponent (ENNReal.ofReal_le_ofReal hqr.le))
        (B := B_r * ν_A.real univ ^ (1 / q - 1 / r)) (fun j ↦
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqr.le)
            (hg₁_m (j + J₀)).aestronglyMeasurable).trans (by
            rw [ENNReal.toReal_ofReal (zero_le_one.trans hq1.le),
              ENNReal.toReal_ofReal (by linarith : 0 ≤ r), ENNReal.ofReal_mul hBr_nn,
              ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (sub_nonneg.mpr
                (one_div_le_one_div_of_le (zero_lt_one.trans hq1) hqr.le)),
              measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν_A univ)]
            exact mul_le_mul' (hg₁_Lr (j + J₀) (by omega)).2 le_rfl))
        (fun j ↦ (hh₁_m (j + J₀)).aestronglyMeasurable) hh₁_lm.aestronglyMeasurable hDh_mem hDh_nn
        (fun j ↦ hh₁_bd (j + J₀)) hh₁_lbd
        (hh₁_ae.mono fun _ ht ↦ ht.comp (tendsto_add_atTop_nat J₀))
        (tendsto_integral_mul_of_uniform_eLpNorm hq1.le hqr
          (fun j ↦ (hg₁_Lr (j + J₀) (by omega)).1) (fun j ↦ (hg₁_Lr (j + J₀) (by omega)).2)
          hgLim_mem (fun ψ₀ hψ₀ ↦ (hweak_inf ψ₀ hψ₀).comp (tendsto_add_atTop_nat J₀)) hh₁_lmem)
    let F (j : ℕ) (z : E × E) : ℝ := (G j).indicator (fun z ↦ |v j z.1 - v j z.2| ^ (p j - 2) *
      (v j z.1 - v j z.2) * ((S (v j z.1) - S (v j z.2)) * ((φ z.1 + φ z.2) / 2)) /
      ‖z.1 - z.2‖ ^ ((N : ℝ) + p j * s)) z
    have hF_m (j : ℕ) : Measurable (F j) := by
      have hvd : Measurable (fun z : E × E ↦ v j z.1 - v j z.2) :=
        ((hv_m j).comp measurable_fst).sub ((hv_m j).comp measurable_snd)
      exact (((((continuous_abs.measurable.comp hvd).pow_const _).mul hvd).mul
        ((((hS_m.comp ((hv_m j).comp measurable_fst)).sub
          (hS_m.comp ((hv_m j).comp measurable_snd))).mul
          (((hφ_m.comp measurable_fst).add (hφ_m.comp measurable_snd)).div_const 2)))).div
        (hnd_m.pow_const _)).indicator (hG_m j)
    have hF_nn (j : ℕ) (z : E × E) : 0 ≤ F j z := by
      by_cases hz : z ∈ G j; swap; · rw [show F j z = 0 from indicator_of_notMem hz _]
      rw [show F j z = _ from indicator_of_mem hz _, div_nonneg_iff]
      refine Or.inl ⟨?_, by positivity⟩
      rw [mul_assoc, ← mul_assoc (v j z.1 - v j z.2)]
      exact mul_nonneg (by positivity) (deriv_mul_nonneg_imp_diff_mul_nonneg
        hφ_c hS_lip hSφ (hv_nn j z.1) (hv_nn j z.2) z.1 z.2)
    have hle_A (j : ℕ) :
        ∀ᵐ z ∂ν_A, I₁ j z + F j z ≤ fracPLaplaceIntegrand (p j) s (v j) (wj j) z := by
      filter_upwards [ae_restrict_mem hA_m, hne_ae2] with z hzA hne
      have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hp0 : 0 < p j := zero_lt_one.trans (hp1 j)
      by_cases hzG : z ∈ G j
      · refine le_of_eq ?_; dsimp only [I₁, g₁, h₁, F, N]
        rw [indicator_of_mem hzG, indicator_of_mem hzG, fracPLaplaceIntegrand_def, fracFlux_def]
        have hrp : ‖z.1 - z.2‖ ^ (((Module.finrank ℝ E : ℝ) / p j + s) * (p j - 1)) *
            ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p j + s) =
            ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p j * s) := by
          rw [← Real.rpow_add hd]; congr 1; field_simp [hp0.ne']; ring
        rw [show wj j z.1 - wj j z.2 = (φ z.1 - φ z.2) * ((S (v j z.1) + S (v j z.2)) / 2) +
          (S (v j z.1) - S (v j z.2)) * ((φ z.1 + φ z.2) / 2) by dsimp only [wj]; ring, ← hrp]
        field_simp [(Real.rpow_pos_of_pos hd _).ne']
      · rw [show I₁ j z = 0 from by simp only [I₁, g₁, indicator_of_notMem hzG, zero_mul],
          show F j z = 0 from indicator_of_notMem hzG _, zero_add, fracPLaplaceIntegrand_def]
        refine div_nonneg ?_ (by positivity)
        have h1 := deriv_mul_nonneg_imp_mul_nonpos hφ_c hS_cpt hS_lip hSφ (hv_nn j z.1) z.1
        have h2 := deriv_mul_nonneg_imp_mul_nonpos hφ_c hS_cpt hS_lip hSφ (hv_nn j z.2) z.2
        rcases lt_or_ge (v j z.1) k with ha | ha <;> rcases lt_or_ge (v j z.2) k with hb' | hb'
        · exact absurd ⟨hzA, ha, hb'⟩ hzG
        · have hS2' := hS0 _ (by rw [abs_of_nonneg (hv_nn j z.2)]; exact hb')
          rw [show wj j z.1 - wj j z.2 = S (v j z.1) * φ z.1 by
            simp only [wj, hS2', zero_mul, sub_zero], mul_assoc]
          exact mul_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos (by linarith) h1)
        · have hS1 := hS0 _ (by rw [abs_of_nonneg (hv_nn j z.1)]; exact ha)
          rw [show wj j z.1 - wj j z.2 = -(S (v j z.2) * φ z.2) by
            simp only [wj, hS1, zero_mul, zero_sub]]
          exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
        · simp [wj, hS0 _ (by rw [abs_of_nonneg (hv_nn j z.1)]; exact ha),
            hS0 _ (by rw [abs_of_nonneg (hv_nn j z.2)]; exact hb')]
    have hF_int (j : ℕ) (hj : J₀ ≤ j) : Integrable (F j) ν_A := Integrable.mono
      (((hj_nc j).mono_set (interactionStrip_subset_nonlocalComplement Ω)).sub (hI₁_int j hj))
      (hF_m j).aestronglyMeasurable ((hle_A j).mono fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn j z), Real.norm_eq_abs]
        exact (show F j z ≤ fracPLaplaceIntegrand (p j) s (v j) (wj j) z - I₁ j z by
          linarith).trans (le_abs_self _))
    have hF_le (j : ℕ) (hj : J₀ ≤ j) : ∫ z, F j z ∂ν_A ≤ ∫ x in Ω, f x * wj j x ∂volume -
        ∫ z, I₁ j z ∂ν_A - 2 * ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ,
          fracPLaplaceIntegrand (p j) s (v j) (wj j) z ∂μ₂ := by
      have hle_i := integral_mono_ae ((hI₁_int j hj).add (hF_int j hj))
        ((hj_nc j).mono_set (interactionStrip_subset_nonlocalComplement Ω)) (hle_A j)
      change ∫ z, I₁ j z + F j z ∂ν_A ≤ _ at hle_i
      rw [integral_add (hI₁_int j hj) (hF_int j hj)] at hle_i; linarith [hj_eq j, hj_split j]
    let F_lim (z : E × E) : ℝ := truncFlux u Z k z * (((evalCompactEReal S (u z.1) -
      evalCompactEReal S (u z.2)) * ((φ z.1 + φ z.2) / 2)) / ‖z.1 - z.2‖ ^ ((N : ℝ) + s))
    have hFlim_eq (z : E × E) : F_lim z =
        truncFlux u Z k z * fracDiffQuot 1 s w z - truncFlux u Z k z * h₁_lim z := by
      dsimp only [F_lim, h₁_lim, w, N]; simp only [fracDiffQuot_def, one_mul, div_one]; ring
    have hFlim_int : Integrable F_lim ν_A := by
      rw [show F_lim = fun z ↦ truncFlux u Z k z * fracDiffQuot 1 s w z -
          truncFlux u Z k z * h₁_lim z from funext hFlim_eq]; exact hZk_w_int.sub hI₁_lim_int
    have hF_ae : ∀ᵐ z ∂ν_A, Tendsto (fun j ↦ F j z) atTop (𝓝 (F_lim z)) := by
      filter_upwards [ae_restrict_mem hA_m, hne_ae2, hu_ae2, ae_restrict_of_ae
        ((Measure.quasiMeasurePreserving_fst.ae hne_ae).and
          (Measure.quasiMeasurePreserving_snd.ae hne_ae)),
        ae_restrict_of_ae hZ_sign] with z hzA hne ⟨ht1, ht2⟩ ⟨hne1, hne2⟩ hZs
      have hd : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      by_cases hlt : u z.1 < (k : EReal) ∧ u z.2 < (k : EReal)
      · have hev1 := (ht1.eventually (Iio_mem_nhds hlt.1)).and (ht2.eventually (Iio_mem_nhds hlt.2))
        have hfin1 := ereal_coe_toReal_of_nonneg_lt_top (hu_nn z.1)
          (hlt.1.trans (EReal.coe_lt_top k))
        have hfin2 := ereal_coe_toReal_of_nonneg_lt_top (hu_nn z.2)
          (hlt.2.trans (EReal.coe_lt_top k))
        have hv1 := EReal.tendsto_coe.mp (hfin1 ▸ ht1)
        have hv2 := EReal.tendsto_coe.mp (hfin2 ▸ ht2)
        have hden : Tendsto (fun j ↦ ‖z.1 - z.2‖ ^ ((N : ℝ) + p j * s)) atTop
            (𝓝 (‖z.1 - z.2‖ ^ ((N : ℝ) + s))) := by
          simpa only [one_mul] using (tendsto_const_nhds (x := ‖z.1 - z.2‖)).rpow
            (tendsto_const_nhds.add (hp_lim.mul tendsto_const_nhds)) (Or.inl hd.ne')
        have htail := (((tendsto_comp_evalCompactEReal hS_cpt hS_lip ht1).sub
          (tendsto_comp_evalCompactEReal hS_cpt hS_lip ht2)).mul
          (tendsto_const_nhds (x := (φ z.1 + φ z.2) / 2))).div hden
          (Real.rpow_pos_of_pos hd _).ne'
        rcases eq_or_ne (u z.1).toReal (u z.2).toReal with heq | hne_d
        · have hFl0 : F_lim z = 0 := by
            dsimp only [F_lim]; rw [hfin1, hfin2, evalCompactEReal_coe, evalCompactEReal_coe,
              heq, sub_self, zero_mul, zero_div, mul_zero]
          have htail0 : Tendsto (fun j ↦ ((S (v j z.1) - S (v j z.2)) *
              ((φ z.1 + φ z.2) / 2)) / ‖z.1 - z.2‖ ^ ((N : ℝ) + p j * s)) atTop (𝓝 0) := by
            rwa [hfin1, hfin2, evalCompactEReal_coe, evalCompactEReal_coe, heq, sub_self,
              zero_mul, zero_div] at htail
          rw [hFl0, tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            (by simpa only [norm_zero] using htail0.norm)
          filter_upwards [hev1, (by simpa only [heq, sub_self] using hv1.sub hv2 :
            Tendsto (fun j ↦ v j z.1 - v j z.2) atTop (𝓝 0)).abs.eventually
            (Iic_mem_nhds (by norm_num : |(0 : ℝ)| < 1))] with j ⟨hj1, hj2⟩ hbd
          dsimp only [F]; rw [indicator_of_mem (⟨hzA, EReal.coe_lt_coe_iff.mp hj1,
            EReal.coe_lt_coe_iff.mp hj2⟩ : z ∈ G j), Real.norm_eq_abs, Real.norm_eq_abs,
            mul_div_assoc, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (by
            rw [← powerFlux_apply, abs_powerFlux (hp1 j)]
            exact Real.rpow_le_one (abs_nonneg _) hbd (sub_pos.mpr (hp1 j)).le)
        · have hpow := powerFlux_tendsto_of_sign hp_lim (sub_ne_zero.mpr hne_d)
            (hZs (EReal.bot_lt_coe 0 |>.trans_le (hu_nn z.1))
              (EReal.bot_lt_coe 0 |>.trans_le (hu_nn z.2)) hlt.1 hlt.2) (hv1.sub hv2)
          rw [show F_lim z = Z z * (((evalCompactEReal S (u z.1) - evalCompactEReal S (u z.2)) *
            ((φ z.1 + φ z.2) / 2)) / ‖z.1 - z.2‖ ^ ((N : ℝ) + s)) by
            simp only [F_lim, truncFlux_def, ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc]]
          exact (hpow.mul htail).congr' (hev1.mono fun j ⟨hj1, hj2⟩ ↦ by
            dsimp only [F]; rw [indicator_of_mem (⟨hzA, EReal.coe_lt_coe_iff.mp hj1,
              EReal.coe_lt_coe_iff.mp hj2⟩ : z ∈ G j), Pi.div_apply, mul_div_assoc'])
      · rw [show F_lim z = 0 by simp only [F_lim, truncFlux_def,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt, zero_mul]]
        rcases not_and_or.mp hlt with h1 | h2
        · exact tendsto_const_nhds.congr' ((ht1.eventually (Ioi_mem_nhds
            (lt_of_le_of_ne (not_lt.mp h1) hne1.symm))).mono fun _ hj ↦ (indicator_of_notMem
            (fun hG : z ∈ G _ ↦ not_lt.mpr (EReal.coe_lt_coe_iff.mp hj).le hG.2.1) _).symm)
        · exact tendsto_const_nhds.congr' ((ht2.eventually (Ioi_mem_nhds
            (lt_of_le_of_ne (not_lt.mp h2) hne2.symm))).mono fun _ hj ↦ (indicator_of_notMem
            (fun hG : z ∈ G _ ↦ not_lt.mpr (EReal.coe_lt_coe_iff.mp hj).le hG.2.2) _).symm)
    set I_rhs := ∫ x in Ω, f x * w x ∂volume; set I₁_lim := ∫ z, truncFlux u Z k z * h₁_lim z ∂ν_A
    set I_out := ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ, finiteFlux u Z z * fracDiffQuot 1 s w z ∂μ₂
    have hrem_tend : Tendsto (fun j ↦ (∫ x in Ω, f x * wj (j + J₀) x ∂volume) -
        (∫ z, I₁ (j + J₀) z ∂ν_A) - 2 * ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ,
          fracPLaplaceIntegrand (p (j + J₀)) s (v (j + J₀)) (wj (j + J₀)) z ∂μ₂) atTop
        (𝓝 (I_rhs - I₁_lim - 2 * I_out)) :=
      ((hR_tend.sub hI₁_tend).sub (tendsto_const_nhds.mul hO_tend)).comp (tendsto_add_atTop_nat J₀)
    have hrem_nn : 0 ≤ I_rhs - I₁_lim - 2 * I_out := ge_of_tendsto hrem_tend
      (Eventually.of_forall fun j ↦ (integral_nonneg (hF_nn (j + J₀))).trans (hF_le _ (by omega)))
    have hFatou : ∫⁻ z, ENNReal.ofReal (F_lim z) ∂ν_A ≤
        ENNReal.ofReal (I_rhs - I₁_lim - 2 * I_out) :=
      (lintegral_mono_ae (hF_ae.mono fun _ hz ↦ ((ENNReal.continuous_ofReal.tendsto _).comp
        (hz.comp (tendsto_add_atTop_nat J₀))).liminf_eq.ge)).trans
        ((lintegral_liminf_le' (f := fun j z ↦ ENNReal.ofReal (F (j + J₀) z)) fun j ↦
          (ENNReal.measurable_ofReal.comp (hF_m (j + J₀))).aemeasurable).trans (by
        rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hrem_tend).liminf_eq]
        refine liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)
          (by isBoundedDefault) (by isBoundedDefault)
        rw [← ofReal_integral_eq_lintegral_ofReal (hF_int _ (by omega))
          (Eventually.of_forall (hF_nn _))]
        exact ENNReal.ofReal_le_ofReal (hF_le _ (by omega))))
    rw [← ofReal_integral_eq_lintegral_ofReal hFlim_int (hF_ae.mono fun z htz ↦
      ge_of_tendsto htz (Eventually.of_forall fun j ↦ hF_nn j z)),
      ENNReal.ofReal_le_ofReal_iff hrem_nn] at hFatou
    have hsum_lim : ∫ z, F_lim z ∂ν_A + I₁_lim =
        ∫ z, truncFlux u Z k z * fracDiffQuot 1 s w z ∂ν_A := by
      dsimp only [I₁_lim]; rw [← integral_add hFlim_int hI₁_lim_int]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [hFlim_eq z]; ring)
    linarith
  have hDq_eq (z : E × E) : fracDiffQuot 1 s w z = (evalCompactEReal S (u z.1) * φ z.1 -
      evalCompactEReal S (u z.2) * φ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) + s) := by
    dsimp only [N, w]; simp only [fracDiffQuot_def, one_mul, div_one]
  refine ⟨by simpa only [← hDq_eq] using hfin_int.integrableOn, hf_w_int, ?_⟩
  have hA_tend : Tendsto (fun m ↦ ∫ z in interactionStrip Ω,
      truncFlux u Z (k_seq m) z * fracDiffQuot 1 s w z ∂μ₂) atTop
      (𝓝 (∫ z in interactionStrip Ω, finiteFlux u Z z * fracDiffQuot 1 s w z ∂μ₂)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ |fracDiffQuot 1 s w z|)
      (fun m ↦ ((measurable_truncFlux hu_meas hZ_meas (k_seq m)).aestronglyMeasurable.mul
        (aemeasurable_fracDiffQuot 1 s (memWspZero_aemeasurable hw_wsp)).aestronglyMeasurable
        ).restrict) hDq_int.restrict.abs (fun m ↦ (ae_restrict_of_ae (ae_abs_le_one_of_eLpNorm_top
        (hS2 (hk_pos m)).1 (hS2 (hk_pos m)).2)).mono fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hz)
      (Eventually.of_forall fun z ↦ Tendsto.mul ?_ tendsto_const_nhds)
    by_cases hlt : u z.1 < ⊤ ∧ u z.2 < ⊤
    · obtain ⟨M, hM⟩ := exists_nat_ge (max (u z.1).toReal (u z.2).toReal + 1)
      have h1 := ereal_coe_toReal_of_nonneg_lt_top (hu_nn z.1) hlt.1
      have h2 := ereal_coe_toReal_of_nonneg_lt_top (hu_nn z.2) hlt.2
      refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
      have hMm : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
      have hk1 : u z.1 < (k_seq m : EReal) := by
        rw [h1, EReal.coe_lt_coe_iff]
        linarith [le_max_left (u z.1).toReal (u z.2).toReal, le_max_right R₀ 1, hk_ge m]
      have hk2 : u z.2 < (k_seq m : EReal) := by
        rw [h2, EReal.coe_lt_coe_iff]
        linarith [le_max_right (u z.1).toReal (u z.2).toReal, le_max_right R₀ 1, hk_ge m]
      rw [truncFlux_def, finiteFlux_def, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hk1, hk2⟩ hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ ↦ ?_
      have hn : ¬(u z.1 < (k_seq m : EReal) ∧ u z.2 < (k_seq m : EReal)) := fun h ↦
        hlt ⟨h.1.trans (EReal.coe_lt_top _), h.2.trans (EReal.coe_lt_top _)⟩
      rw [truncFlux_def, finiteFlux_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc hn,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt]
  have hswap_fin (z : E × E) : finiteFlux u Z z.swap * fracDiffQuot 1 s w z.swap =
      finiteFlux u Z z * fracDiffQuot 1 s w z := by
    simp only [finiteFlux_def, hZ_symm z.2 z.1, and_comm, show z.swap = (z.2, z.1) from rfl,
      show fracDiffQuot 1 s w (z.2, z.1) = -fracDiffQuot 1 s w z by
        simp only [fracDiffQuot_def, norm_sub_rev, ← neg_sub (w z.1) (w z.2), neg_div]]
    split_ifs <;> ring
  calc ∫ z in nonlocalComplement Ω, finiteFlux u Z z * ((evalCompactEReal S (u z.1) * φ z.1 -
          evalCompactEReal S (u z.2) * φ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) + s)) ∂μ₂
      = ∫ z in nonlocalComplement Ω, finiteFlux u Z z * fracDiffQuot 1 s w z ∂μ₂ := by
          simp only [← hDq_eq]
    _ = ∫ z in interactionStrip Ω, finiteFlux u Z z * fracDiffQuot 1 s w z ∂μ₂ +
          2 * ∫ z in Ω ×ˢ (interactionNbr Ω)ᶜ, finiteFlux u Z z * fracDiffQuot 1 s w z ∂μ₂ := by
          rw [hsplit, setIntegral_union hdisj₁ (hΩN_m.union hNΩ_m)
              hfin_int.integrableOn hfin_int.integrableOn,
            setIntegral_union hdisj₂ hNΩ_m hfin_int.integrableOn hfin_int.integrableOn,
            setIntegral_swap_eq_of_symm hΩ.measurableSet hswap_fin]; ring
    _ ≤ ∫ x in Ω, f x * (evalCompactEReal S (u x) * φ x) ∂volume :=
          le_of_tendsto (hA_tend.add tendsto_const_nhds) (Eventually.of_forall hlevel)

/-! ### 3. Theorem 1.2 and Ball Non-Triviality Witness -/

/-- Existence of a nonnegative solution `u` (vanishing outside `Ω`) to the nonlocal `1`-Laplacian
Dirichlet problem (`arXiv:2311.00218v1`, Section 4). -/
theorem exists_nonneg_nonlocalOneLaplaceSol [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) :
    ∃ u : E → EReal, (∀ x : E, 0 ≤ u x) ∧ (∀ x ∈ Ωᶜ, u x = 0) ∧
      IsNonlocalOneLaplaceSol s Ω f u := by
  set N : ℕ := Module.finrank ℝ E
  have hsN : s < (N : ℝ) := hs1.trans_le (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))
  let p (n : ℕ) : ℝ := 1 + min (1 / ((n : ℝ) + 2)) (((N : ℝ) - s) / (2 * s))
  have hp1 (n : ℕ) : 1 < p n := by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 0 < ((N : ℝ) - s) / (2 * s) := div_pos (sub_pos.mpr hsN) (by positivity)
    linarith [lt_min h1 h2]
  have hsp (n : ℕ) : s * p n < (N : ℝ) := (mul_le_mul_of_nonneg_left (by
    dsimp only [p]; linarith [min_le_right (1 / ((n : ℝ) + 2)) (((N : ℝ) - s) / (2 * s))] :
    p n ≤ 1 + ((N : ℝ) - s) / (2 * s)) hs0.le).trans_lt (by
      rw [show s * (1 + ((N : ℝ) - s) / (2 * s)) = (s + (N : ℝ)) / 2 by
        field_simp [hs0.ne']; ring]; linarith)
  have hp_lim : Tendsto p atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa only [one_div, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))))
    (fun n ↦ (hp1 n).le) fun n ↦ by
      dsimp only [p]; rw [← one_div]
      linarith [min_le_left (1 / ((n : ℝ) + 2)) (((N : ℝ) - s) / (2 * s))]
  choose u₀ _ _ _ hu₀ using fun n : ℕ ↦
    exists_isRenormalizedFracPLaplaceSol_nonneg (hp1 n) hs0 hs1 hΩ hb hf hf_nn
  obtain ⟨σ, u, Z, hσ_m, hu_m, hu_nn, hu_c, hZ_m, hZ_s, hZ_c, hZ_i, hu_ae, hpA, hpΩ⟩ :=
    the_3_4_subseq_convergence hs0 hs1 hΩ hb hf hf_nn hp1 hsp hp_lim hu₀
  have hp'_lim := hp_lim.comp hσ_m.tendsto_atTop
  have hA' q hq1 hq_lt {q'} [(ENNReal.ofReal q).HolderConjugate q'] {ψ} hψ :=
    (hpA q hq1 hq_lt).2.2 (q' := q') (ψ := ψ) hψ
  have hΩ' y hy q hq1 hq_lt {q'} [(ENNReal.ofReal q).HolderConjugate q'] {ψ} hψ :=
    (hpΩ y hy q hq1 hq_lt).2.2 (q' := q') (ψ := ψ) hψ
  exact ⟨u, hu_nn, hu_c, isNonlocalOneLaplaceSol_iff.mpr ⟨hu_m, fun _ hk ↦
      (step_1_trunc_memWspZero hs0 hs1 hΩ hb hf hf_nn (fun j ↦ hp1 (σ j)) hp'_lim
        (fun j ↦ hu₀ (σ j)) hu_m hu_c hu_ae hk).1,
    Z, hZ_m, fun _ hk ↦ step_2_truncFlux_eLpNorm_le_one hs0 hs1 hΩ hb hf hf_nn (fun j ↦ hp1 (σ j))
      (fun j ↦ hsp (σ j)) hp'_lim (fun j ↦ hu₀ (σ j)) hu_m hu_nn hu_c hZ_m hZ_s hZ_c hZ_i hu_ae
      hA' hΩ' hk,
    fun _ hk ↦ step_3_truncFlux_sign_eq hs0 hs1 hΩ hb hf hf_nn (fun j ↦ hp1 (σ j))
      (fun j ↦ hsp (σ j)) hp'_lim (fun j ↦ hu₀ (σ j)) hu_m hu_nn hu_c hZ_m hZ_s hZ_c hZ_i hu_ae
      hA' hΩ' hk,
    hZ_s, fun φ S hφ hSc ⟨_, hSl⟩ hSm hSφ ↦ step_5_variational_ineq hs0 hs1 hΩ hb hf hf_nn
      (fun j ↦ hp1 (σ j)) (fun j ↦ hsp (σ j)) hp'_lim (fun j ↦ hu₀ (σ j)) hu_m hu_nn hu_c hu_ae
      hZ_m hZ_s hZ_c hZ_i hA' hΩ' hφ hSc hSl hSm hSφ⟩⟩

/-- **Theorem 1.2** (`\label{the1.2}`, `main.tex:187–190`): for `0 < s < 1`, bounded smooth
`Ω ⊆ E`, and `0 ≤ f ∈ L¹(Ω)`, there exists a solution `u : E → EReal` to the nonlocal
`1`-Laplacian Dirichlet problem in the sense of Definition 1.1. -/
theorem the_1_2_exists_nonlocalOneLaplaceSol [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f) :
    ∃ u : E → EReal, IsNonlocalOneLaplaceSol s Ω f u :=
  let ⟨u, _, _, hu⟩ := exists_nonneg_nonlocalOneLaplaceSol hs0 hs1 hΩ hb hf hf_nn; ⟨u, hu⟩

/-- **Non-Triviality Witness (`Metric.ball (0 : E) 1`)**: there exist a positive constant source
`c₀ > 0` and a solution `u` of `(-Δ)_1^s u = c₀` in the unit ball (in the sense of Definition 1.1)
which is not almost everywhere zero on the ball. -/
theorem exists_not_zero_nonlocalOneLaplaceSol_ball [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (c₀ : ℝ) (u : E → EReal), 0 < c₀ ∧
      IsNonlocalOneLaplaceSol s (Metric.ball (0 : E) 1) (fun _ ↦ c₀) u ∧
      ¬ (u =ᵐ[volume.restrict (Metric.ball (0 : E) 1)] (0 : E → EReal)) := by
  classical
  let Ω : Set E := Metric.ball (0 : E) 1
  let μ₂ : Measure (E × E) := (volume : Measure E).prod volume
  let ψb : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩; let ψ : E → ℝ := ψb
  have hψ_w1 : IsW1InftyZero Ω ψ := isW1InftyZero_of_contDiff_tsupport_subset ψb.contDiff
    ψb.hasCompactSupport (by rw [ψb.tsupport_eq]; exact closedBall_subset_ball (by norm_num))
  have hψ_wsp := hψ_w1.memWspZero isOpen_ball.measurableSet isBounded_ball le_rfl hs0 hs1
  have hψ_int : IntegrableOn ψ Ω volume := (integrableOn_const (C := (1 : ℝ))
    (hs := measure_ball_lt_top.ne)).mono' ψb.continuous.aestronglyMeasurable.restrict
    (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg ψb.nonneg]; exact ψb.le_one)
  have hψ_pos : 0 < ∫ x in Ω, ψ x ∂volume := by
    have hsub : ball (0 : E) (1 / 4) ⊆ Ω := ball_subset_ball (by norm_num)
    have h1 : 0 < ∫ x in ball (0 : E) (1 / 4), (1 : ℝ) ∂volume := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by norm_num)).ne'
        measure_ball_lt_top.ne
    linarith [setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hψ_int.mono_set hsub) isOpen_ball.measurableSet fun _ hx ↦
        (ψb.one_of_mem_closedBall (ball_subset_closedBall hx)).ge,
      setIntegral_mono_set hψ_int (Eventually.of_forall fun _ ↦ ψb.nonneg) hsub.eventuallySubset]
  set c₀ : ℝ := (gagliardoSeminorm 1 s Set.univ ψ + 1) / ∫ x in Ω, ψ x ∂volume
  have hc₀ : 0 < c₀ := div_pos
    (add_pos_of_nonneg_of_pos (gagliardoSeminorm_nonneg 1 s Set.univ ψ) zero_lt_one) hψ_pos
  obtain ⟨u, _, hu_c, hu_sol⟩ := exists_nonneg_nonlocalOneLaplaceSol hs0 hs1
    (isSmoothOpenDomain_ball (0 : E) one_pos) isBounded_ball
    (integrableOn_const (hs := measure_ball_lt_top.ne)) (Eventually.of_forall fun _ ↦ hc₀.le)
  refine ⟨c₀, u, hc₀, hu_sol, fun hu0 ↦ ?_⟩
  have hu_all : ∀ᵐ x ∂volume, u x = 0 := (ae_imp_of_ae_restrict hu0).mono fun x hx ↦
    if hxΩ : x ∈ Ω then by simpa only [Pi.zero_apply] using hx hxΩ else hu_c x hxΩ
  obtain ⟨hu_m, _, Z, hZ_m, hZk_bd, _, _, hvar⟩ := isNonlocalOneLaplaceSol_iff.mp hu_sol
  let S (t : ℝ) : ℝ := max 0 (1 - |t|)
  have hS_cpt : HasCompactSupport S := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ by_contra fun hn ↦ ht <| max_eq_left
      (by rw [mem_Icc, not_and_or, not_le, not_le] at hn; rcases hn with h | h <;>
        linarith [neg_le_abs t, le_abs_self t])
  have hS_lip : LipschitzWith 1 S := LipschitzWith.of_dist_le_mul fun a b ↦ by
    dsimp only [S]; rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs (1 - |a|) (1 - |b|) 0).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact abs_abs_sub_abs_le a b
  have hSφ : ∀ᵐ t ∂volume.restrict (Ici 0), ∀ x ∈ Ω, 0 ≤ deriv S t * (-ψ) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae (compl_mem_ae_iff.mpr
      ((Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).countable.measure_zero _))] with t ht0 htn x _
    refine mul_nonneg_of_nonpos_of_nonpos ?_ (neg_nonpos.mpr ψb.nonneg)
    rcases lt_or_gt_of_ne (fun h : t = 1 ↦ htn (Or.inr h)) with ht1 | ht1
    · have hev : S =ᶠ[𝓝 t] fun r ↦ 1 - r := eventually_of_mem (isOpen_Ioo.mem_nhds
        ⟨lt_of_le_of_ne ht0 fun h ↦ htn (Or.inl h.symm), ht1⟩) fun r hr ↦ by
        dsimp only [S]; rw [abs_of_pos hr.1, max_eq_right (by linarith [hr.2])]
      rw [hev.deriv_eq]; norm_num
    · have hev : S =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := eventually_of_mem (isOpen_Ioi.mem_nhds ht1)
        fun r hr ↦ by dsimp only [S]; rw [abs_of_pos (zero_lt_one.trans hr),
          max_eq_left (by linarith [mem_Ioi.mp hr])]
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨⟨L, hL⟩, ⟨M, hM⟩, hc⟩ := isW1InftyZero_iff.mp hψ_w1
  obtain ⟨_, _, hineq⟩ := hvar (-ψ) S (isW1InftyZero_iff.mpr ⟨⟨L, by
    simpa only [Pi.neg_def] using hL.neg⟩, ⟨M, fun x ↦ by
    simpa only [Pi.neg_apply, abs_neg] using hM x⟩, fun x hx ↦ by simp [hc x hx]⟩)
    hS_cpt ⟨1, hS_lip⟩ (Or.inr fun a ha b hb _ ↦ max_le_max_left 0
      (sub_le_sub_left (by rwa [abs_of_pos (mem_Ioi.mp ha), abs_of_pos (mem_Ioi.mp hb)]) 1)) hSφ
  have hRHS : ∫ x in Ω, c₀ * (evalCompactEReal S (u x) * (-ψ) x) ∂volume =
      -(gagliardoSeminorm 1 s Set.univ ψ + 1) := by
    have hcongr : ∫ x in Ω, c₀ * (evalCompactEReal S (u x) * (-ψ) x) ∂volume =
        ∫ x in Ω, c₀ * (-ψ x) ∂volume := integral_congr_ae ((ae_restrict_of_ae hu_all).mono
      fun x hx ↦ by dsimp only; rw [hx, ← EReal.coe_zero, evalCompactEReal_coe,
        show S 0 = 1 by simp [S], one_mul, Pi.neg_apply])
    rw [hcongr, integral_const_mul, integral_neg]; dsimp only [c₀]; field_simp [hψ_pos.ne']
  have hDq := integrable_fracDiffQuot_of_memWspZero hψ_wsp
  have hpa := (Measure.quasiMeasurePreserving_fst.ae hu_all).and
    (Measure.quasiMeasurePreserving_snd.ae hu_all)
  have hfin : ∀ᵐ z ∂μ₂, |finiteFlux u Z z| ≤ 1 := by
    filter_upwards [ae_abs_le_one_of_eLpNorm_top (hZk_bd 1 zero_lt_one).1
      (hZk_bd 1 zero_lt_one).2, hpa] with z hZ1 ⟨h1, h2⟩
    have h01 : (0 : EReal) < (1 : ℝ) := EReal.coe_lt_coe_iff.mpr zero_lt_one
    rw [finiteFlux_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1 ▸ EReal.zero_lt_top,
      h2 ▸ EReal.zero_lt_top⟩ h]
    rw [truncFlux_def, h1, h2, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h01, h01⟩ h] at hZ1; exact hZ1
  have hLHS : ∫ z in nonlocalComplement Ω, finiteFlux u Z z *
      ((evalCompactEReal S (u z.1) * (-ψ) z.1 - evalCompactEReal S (u z.2) * (-ψ) z.2) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)) ∂μ₂ =
      ∫ z in nonlocalComplement Ω, finiteFlux u Z z * (-fracDiffQuot 1 s ψ z) ∂μ₂ :=
    integral_congr_ae ((ae_restrict_of_ae hpa).mono fun z ⟨h1, h2⟩ ↦ by
      dsimp only; rw [h1, h2, ← EReal.coe_zero, evalCompactEReal_coe, show S 0 = 1 by simp [S],
        one_mul, Pi.neg_apply, Pi.neg_apply, fracDiffQuot_def]; simp only [one_mul, div_one]; ring)
  have hbd : ∀ᵐ z ∂μ₂.restrict (nonlocalComplement Ω),
      ‖finiteFlux u Z z * (-fracDiffQuot 1 s ψ z)‖ ≤ |fracDiffQuot 1 s ψ z| :=
    (ae_restrict_of_ae hfin).mono fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) hz
  have hmono : -∫ z in nonlocalComplement Ω, |fracDiffQuot 1 s ψ z| ∂μ₂ ≤
      ∫ z in nonlocalComplement Ω, finiteFlux u Z z * (-fracDiffQuot 1 s ψ z) ∂μ₂ := by
    rw [← integral_neg]; refine integral_mono_ae hDq.abs.neg.restrict
      (hDq.abs.restrict.mono' ((measurable_finiteFlux hu_m hZ_m).aestronglyMeasurable.mul
        (aemeasurable_fracDiffQuot 1 s (memWspZero_aemeasurable hψ_wsp)).aestronglyMeasurable.neg
        ).restrict hbd) (hbd.mono fun z hz ↦ (abs_le.mp (by rwa [Real.norm_eq_abs] at hz)).1)
  have hgag : ∫ z, |fracDiffQuot 1 s ψ z| ∂μ₂ = gagliardoSeminorm 1 s Set.univ ψ := by
    rw [← eLpNorm_fracDiffQuot_toReal zero_lt_one s (memWspZero_aemeasurable hψ_wsp),
      ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm, ← ENNReal.toReal_ofReal (integral_nonneg
        fun _ ↦ abs_nonneg _), ofReal_integral_eq_lintegral_ofReal hDq.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    · congr 1; exact lintegral_congr fun z ↦ (Real.eNorm_eq_ofReal_abs _).symm
    · exact hDq.aestronglyMeasurable
  dsimp only [Ω, c₀] at hRHS hLHS hmono hgag
  linarith [setIntegral_le_integral (s := nonlocalComplement (Metric.ball (0 : E) 1))
    hDq.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]

end
end Papers.arxiv_2311_00218
