module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00315.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2304_00315.Asymptotics
import Papers.arxiv_2304_00315.GammaConv
import Papers.arxiv_2304_00315.Geometry
import Papers.arxiv_2304_00315.Morrey
import Papers.arxiv_2304_00315.StrongMinPrinciple
import Papers.arxiv_2304_00315.SystemP1
import Papers.arxiv_2304_00315.ViscosityLimit
import Papers.arxiv_2304_00315.ViscosityOps

/-!
# Maximum-Point Variation $(P_\infty^1)$ (Remark 7)

Existence, positivity, unique maximum point, eigenvalue convergence, Hölder compactness, and
limiting viscosity PDEs for $(P_\infty^1)$ in Remark 7 (`\label{variation}`, `main.tex:725-735`)
of H. Bueno and A. H. S. Medeiros, *On the limiting problems for two eigenvalue systems and
variations* (`arXiv:2304.00315`), proved under standard Lean axioms.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

private theorem qstpVar_nonneg {s t p : ℝ} (hp : 0 < p) (α β : ℝ → ℝ) (u v : Rn N → ℝ) :
    0 ≤ QstpVar Ω s t p α β u v := by
  rw [QstpVar_apply, denomVar_apply]
  exact div_nonneg (add_nonneg (mul_nonneg (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg
    (gagliardoReal_nonneg s p u) _)) (mul_nonneg (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg
    (gagliardoReal_nonneg t p v) _))) (mul_nonneg (integral_nonneg fun _ ↦ by positivity)
    (Real.rpow_nonneg (supNorm_nonneg v) _))

private theorem lambda1Var_le_qstpVar {s t p : ℝ} (hp : 0 < p) {α β : ℝ → ℝ} {u v : Rn N → ℝ}
    (hadm : MemXstpStarVar Ω s t p α u v) : Lambda1Var Ω s t p α β ≤ QstpVar Ω s t p α β u v := by
  rw [Lambda1Var_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ qstpVar_nonneg hp α β _ _⟩ ⟨u, v, hadm, rfl⟩

private theorem lambda1_le_qstp {s t p : ℝ} (hp : 0 < p) {α β : ℝ → ℝ} {x₀ : Rn N}
    {u v : Rn N → ℝ} (hadm : MemXstpStar Ω s t p α x₀ u v) :
    Lambda1 Ω s t p α β x₀ ≤ Qstp Ω s t p α β x₀ u v := by
  rw [Lambda1_def]; refine csInf_le ⟨0, ?_⟩ ⟨u, v, hadm, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩; rw [Qstp_apply, denomP1_apply]
  exact div_nonneg (add_nonneg (mul_nonneg (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg
    (gagliardoReal_nonneg _ _ _) _)) (mul_nonneg (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg
    (gagliardoReal_nonneg _ _ _) _))) (mul_nonneg (integral_nonneg fun _ ↦ by positivity)
    (by positivity))

private theorem lambda1InfVar_le_gInfVar {s t θ : ℝ} {u v : Rn N → ℝ}
    (hadm : MemXstInfStarVar Ω s t u v) : Lambda1InfVar Ω s t θ ≤ GInfVar s t θ u v := by
  rw [Lambda1InfVar_def]; refine csInf_le ⟨0, ?_⟩ ⟨u, v, hadm, rfl⟩
  rintro _ ⟨_, _, _, rfl⟩; rw [GInfVar_apply]
  exact div_nonneg (le_max_of_le_left (holderSeminorm_nonneg _ _))
    (mul_nonneg (Real.rpow_nonneg (supNorm_nonneg _) _) (Real.rpow_nonneg (supNorm_nonneg _) _))

private theorem denomVar_smul (hΩb : Bornology.IsBounded Ω) {p : ℝ} {α β : ℝ → ℝ}
    (hαβ : α p + β p = p) {c : ℝ} (hc : 0 < c) {u v : Rn N → ℝ} (hvC : MemC0 Ω v) :
    denomVar Ω p α β (fun x ↦ c * u x) (fun x ↦ c * v x) = c ^ p * denomVar Ω p α β u v := by
  have hint : ∫ x in Ω, |c * u x| ^ (α p) = c ^ (α p) * ∫ x in Ω, |u x| ^ (α p) := by
    rw [← integral_const_mul]
    congr 1 with x
    rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [denomVar_apply, denomVar_apply, hint,
    supNorm_smul c (bddAbove_range_abs_of_memC0 hΩb hvC), abs_of_pos hc,
    Real.mul_rpow hc.le (supNorm_nonneg v), mul_mul_mul_comm, ← Real.rpow_add hc, hαβ]

private theorem exists_bump_in_domain (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    ∃ φ : Rn N → ℝ, (∀ x ∉ Ω, φ x = 0) ∧ φ x₀ = 1 ∧ MemC0Holder Ω t φ ∧ MemWsp Ω t 2 φ ∧
      (∀ {r p : ℝ}, 0 < r → r < 1 → 1 ≤ p → MemW0sp Ω r p φ) ∧
      (∀ {q : ℝ}, 0 ≤ q → 0 < ∫ x in Ω, |φ x| ^ q) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩo x₀ hx₀
  let φ : ContDiffBump x₀ := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hC01 : IsC01 (fun x ↦ φ x) := (isC01_iff _).mpr ⟨φ.contDiff (n := 1), φ.hasCompactSupport⟩
  have hsupp : ∀ x ∉ Ω, φ x = 0 := fun x hx ↦ by
    by_contra hne; have hm : x ∈ Function.support φ := hne; rw [φ.support_eq] at hm
    exact hx (hball hm)
  have hC0 : MemC0 Ω (fun x ↦ φ x) := (memC0_iff ..).mpr ⟨φ.continuous, hsupp⟩
  have hH : MemC0Holder Ω t (fun x ↦ φ x) := by
    obtain ⟨L, M', hL, hM'⟩ := isC01_exists_lip_bound hC01
    have hL0 : 0 ≤ max L (2 * max M' 0) := le_max_of_le_right (by positivity)
    refine (memC0Holder_iff ..).mpr ⟨hC0, (holderSeminorm_le_of_bound ht0 hL0 fun x y ↦ ?_).1⟩
    rcases le_total ‖x - y‖ 1 with hle | hge
    · have hp : ‖x - y‖ ≤ ‖x - y‖ ^ t := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hle ht0.le ht1.le
      exact (hL x y).trans (mul_le_mul (le_max_left _ _) hp (norm_nonneg _) hL0)
    · have h1 : |φ x - φ y| ≤ max L (2 * max M' 0) := by
        have hxM : |φ x| ≤ max M' 0 := (hM' x).trans (le_max_left M' 0)
        have hyM : |φ y| ≤ max M' 0 := (hM' y).trans (le_max_left M' 0)
        have hsub : |φ x - φ y| ≤ 2 * max M' 0 := (abs_sub _ _).trans (by linarith)
        exact hsub.trans (le_max_right L (2 * max M' 0))
      calc
        |φ x - φ y| ≤ max L (2 * max M' 0) := h1
        _ = max L (2 * max M' 0) * 1 := (mul_one _).symm
        _ ≤ max L (2 * max M' 0) * ‖x - y‖ ^ t :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hge ht0.le) hL0
  have hW2 : MemWsp Ω t 2 (fun x ↦ φ x) := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩb.measure_lt_top]⟩
    refine (memWsp_iff ..).mpr ⟨MemLp.of_bound φ.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (φ.nonneg' x)] using φ.le_one (x := x)),
      ne_top_of_le_ne_top ((memW0sp_iff ..).mp (memW0sp_of_isC01_subset hΩb ht0 ht1 one_le_two
        hC01 hsupp)).2 ?_⟩
    rw [gagliardo_apply, gagliardoSeminorm_apply, gagliardoSeminorm_apply, Measure.restrict_univ]
    exact eLpNorm'_mono_measure _ (Measure.prod_mono Measure.restrict_le_self
      Measure.restrict_le_self) (by norm_num)
  refine ⟨φ, hsupp, φ.one_of_mem_closedBall (mem_closedBall_self (half_pos hρ).le), hH, hW2,
    fun {r p} hr0 hr1 hp1 ↦ memW0sp_of_isC01_subset hΩb hr0 hr1 hp1 hC01 hsupp, fun {q} hq ↦ ?_⟩
  have hsub : ball x₀ (ρ / 2) ⊆ Ω := (ball_subset_ball (by linarith)).trans hball
  have hint := integrableOn_abs_rpow_of_memC0 hΩb hq hC0
  have hball_int : (volume (ball x₀ (ρ / 2))).toReal ≤ ∫ x in ball x₀ (ρ / 2), |φ x| ^ q := by
    have hconst : ∫ x in ball x₀ (ρ / 2), (1 : ℝ) = (volume (ball x₀ (ρ / 2))).toReal := by
      simp [Measure.real]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hint.mono_set hsub)
      measurableSet_ball fun x hx ↦ by
        rw [φ.one_of_mem_closedBall (ball_subset_closedBall hx), abs_one, Real.one_rpow]
  exact (ENNReal.toReal_pos (measure_ball_pos volume x₀ (half_pos hρ)).ne'
    measure_ball_lt_top.ne).trans_le (hball_int.trans (setIntegral_mono_set hint
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ hx ↦ hsub hx)))

private theorem exists_memXstpStarVar (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t p : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hp1 : 1 ≤ p)
    {α : ℝ → ℝ} (hα : 0 ≤ α p) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    ∃ u₀ v₀ : Rn N → ℝ, MemXstpStarVar Ω s t p α u₀ v₀ ∧ MemXstpStar Ω s t p α x₀ u₀ v₀ := by
  obtain ⟨φ, _, hφx, _, _, hW0, hint⟩ := exists_bump_in_domain hΩo hΩb (hs0.trans_le hst) ht1 hx₀
  have huW := hW0 hs0 (hst.trans_lt ht1) hp1; have hvW := hW0 (hs0.trans_le hst) ht1 hp1
  have hsup : 0 < supNorm φ := by
    simpa [hφx] using zero_lt_one.trans_le
      (by simpa [hφx] using abs_le_supNorm_of_memC0 hΩb ((memW0sp_iff ..).mp hvW).1 x₀)
  exact ⟨φ, φ, (memXstpStarVar_iff ..).mpr ⟨(memXstp_iff ..).mpr ⟨huW, hvW⟩, (hint hα).ne',
    hsup.ne'⟩, (memXstpStar_iff ..).mpr ⟨(memXstp_iff ..).mpr ⟨huW, hvW⟩,
    by simp [hφx, (hint hα).ne']⟩⟩

private theorem lambda1Var_le_lambda1 (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t p : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hp1 : 1 ≤ p) {α β : ℝ → ℝ}
    (hα0 : 0 ≤ α p) (hβ0 : 0 ≤ β p) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    Lambda1Var Ω s t p α β ≤ Lambda1 Ω s t p α β x₀ := by
  obtain ⟨u₀, v₀, -, hstar₀⟩ := exists_memXstpStarVar hΩo hΩb hs0 hst ht1 hp1 hα0 hx₀
  rw [Lambda1_def]; refine le_csInf ⟨Qstp Ω s t p α β x₀ u₀ v₀, u₀, v₀, hstar₀, rfl⟩ ?_
  rintro _ ⟨u, v, hadm, rfl⟩; obtain ⟨hxst, hnz⟩ := (memXstpStar_iff ..).mp hadm
  have hvC := ((memW0sp_iff ..).mp ((memXstp_iff ..).mp hxst).2).1
  have hsup : 0 < supNorm v :=
    (abs_pos.mpr (right_ne_zero_of_mul hnz)).trans_le (abs_le_supNorm_of_memC0 hΩb hvC x₀)
  have hden : 0 < denomP1 Ω p α β x₀ u v := by
    rw [denomP1_apply]; exact mul_pos (lt_of_le_of_ne (integral_nonneg fun _ ↦ by positivity)
      (left_ne_zero_of_mul hnz).symm)
        (Real.rpow_pos_of_pos (abs_pos.mpr (right_ne_zero_of_mul hnz)) _)
  refine (lambda1Var_le_qstpVar (by linarith) ((memXstpStarVar_iff ..).mpr
    ⟨hxst, left_ne_zero_of_mul hnz, hsup.ne'⟩)).trans ?_
  rw [QstpVar_apply, Qstp_apply]; refine div_le_div_of_nonneg_left (add_nonneg (mul_nonneg
    (by positivity) (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _)) (mul_nonneg (by positivity)
    (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _))) hden ?_
  rw [denomP1_apply, denomVar_apply]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (abs_nonneg _) (abs_le_supNorm_of_memC0 hΩb hvC x₀) hβ0) (integral_nonneg fun _ ↦ by positivity)

private theorem memC0_sub {u v : Rn N → ℝ} (hu : MemC0 Ω u) (hv : MemC0 Ω v) :
    MemC0 Ω (fun x ↦ u x - v x) :=
  (memC0_iff ..).mpr ⟨((memC0_iff ..).mp hu).1.sub ((memC0_iff ..).mp hv).1,
    fun x hx ↦ by rw [((memC0_iff ..).mp hu).2 x hx, ((memC0_iff ..).mp hv).2 x hx, sub_self]⟩

private theorem tendsto_pt_of_tendsto_supNorm (hΩb : Bornology.IsBounded Ω)
    {u : ℕ → Rn N → ℝ} {u₀ : Rn N → ℝ} (huc : ∀ᶠ n in atTop, MemC0 Ω (u n)) (hu₀c : MemC0 Ω u₀)
    (hunif : Tendsto (fun n ↦ supNorm fun x ↦ u n x - u₀ x) atTop (𝓝 0)) (x : Rn N) :
    Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (huc.mono fun _ hn ↦ abs_le_supNorm_of_memC0 hΩb (memC0_sub hn hu₀c) x) hunif

private theorem tendsto_supNorm_of_tendsto_supNorm (hΩb : Bornology.IsBounded Ω)
    {u : ℕ → Rn N → ℝ} {u₀ : Rn N → ℝ} (huc : ∀ᶠ n in atTop, MemC0 Ω (u n)) (hu₀c : MemC0 Ω u₀)
    (hunif : Tendsto (fun n ↦ supNorm fun x ↦ u n x - u₀ x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ supNorm (u n)) atTop (𝓝 (supNorm u₀)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (huc.mono fun n hn ↦ ?_) hunif
  have h1 : supNorm (u n) ≤ supNorm (fun x ↦ u n x - u₀ x) + supNorm u₀ :=
    supNorm_le_of_forall_le (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun x ↦ by
      have := abs_add_le (u n x - u₀ x) (u₀ x); rw [sub_add_cancel] at this
      exact this.trans (add_le_add (abs_le_supNorm_of_memC0 hΩb (memC0_sub hn hu₀c) x)
        (abs_le_supNorm_of_memC0 hΩb hu₀c x))
  have h2 : supNorm u₀ ≤ supNorm (fun x ↦ u n x - u₀ x) + supNorm (u n) :=
    supNorm_le_of_forall_le (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun x ↦ by
      have := abs_add_le (u₀ x - u n x) (u n x); rw [sub_add_cancel, abs_sub_comm] at this
      exact this.trans (add_le_add (abs_le_supNorm_of_memC0 hΩb (memC0_sub hn hu₀c) x)
        (abs_le_supNorm_of_memC0 hΩb hn x))
  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tendsto_eval_eq_supNorm (hΩb : Bornology.IsBounded Ω) {v : ℕ → Rn N → ℝ}
    {v₀ : Rn N → ℝ} {x_n : ℕ → Rn N} {x₀ : Rn N} (hvc : ∀ᶠ n in atTop, MemC0 Ω (v n))
    (hv₀c : MemC0 Ω v₀) (hunif : Tendsto (fun n ↦ supNorm fun x ↦ v n x - v₀ x) atTop (𝓝 0))
    (hx_lim : Tendsto x_n atTop (𝓝 x₀)) (hmax : ∀ᶠ n in atTop, v n (x_n n) = supNorm (v n)) :
    v₀ x₀ = supNorm v₀ := by
  have hval : Tendsto (fun n ↦ v n (x_n n)) atTop (𝓝 (v₀ x₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcont : Tendsto (fun n ↦ |v₀ (x_n n) - v₀ x₀|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, abs_zero] using
        (((((memC0_iff ..).mp hv₀c).1.tendsto x₀).comp hx_lim).sub_const (v₀ x₀)).abs
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hvc.mono fun n hn ↦ ?_)
      (by simpa only [add_zero] using hunif.add hcont)
    rw [Real.norm_eq_abs]; exact (abs_sub_le (v n (x_n n)) (v₀ (x_n n)) (v₀ x₀)).trans
      (add_le_add (abs_le_supNorm_of_memC0 hΩb (memC0_sub hn hv₀c) (x_n n)) le_rfl)
  exact tendsto_nhds_unique (hval.congr' hmax)
    (tendsto_supNorm_of_tendsto_supNorm hΩb hvc hv₀c hunif)

private theorem tendsto_self_rpow_one_div : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / x)) atTop (𝓝 1)
    := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [pow_one, one_mul,
      add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog; rw [Real.exp_zero] at hexp
  exact hexp.congr' (Eventually.mono (eventually_gt_atTop 0) fun x hx ↦ by
    dsimp only; rw [Function.comp_apply, Real.rpow_def_of_pos hx, mul_one_div])

private theorem tendsto_rpow_of_pos_exp {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha_nn : ∀ᶠ n in atTop, 0 ≤ a n) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hb₀ : 0 < b₀) : Tendsto (fun n ↦ (a n) ^ (b n)) atTop (𝓝 (a₀ ^ b₀)) := by
  rcases (ge_of_tendsto ha ha_nn).eq_or_lt with rfl | ha_pos
  · rw [Real.zero_rpow hb₀.ne']
    have hupp : Tendsto (fun n ↦ (a n) ^ (b₀ / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (half_pos hb₀).ne'] using
        ((Real.continuous_rpow_const (half_pos hb₀).le).tendsto 0).comp ha
    refine squeeze_zero' (ha_nn.mono fun n hn ↦ Real.rpow_nonneg hn _) ?_ hupp
    filter_upwards [ha_nn, ha.eventually (gt_mem_nhds zero_lt_one),
      hb.eventually (lt_mem_nhds (half_lt_self hb₀))] with n han ha1 hbn
    rcases eq_or_lt_of_le han with h0 | hap
    · simp [← h0, Real.zero_rpow ((half_pos hb₀).trans hbn).ne', Real.zero_rpow (half_pos hb₀).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hap ha1.le hbn.le
  · exact ha.rpow hb (Or.inl ha_pos.ne')

private theorem tendsto_div_sub_one {q e : ℕ → ℝ} {L : ℝ} (hq : Tendsto q atTop atTop)
    (he : Tendsto (fun k ↦ e k / q k) atTop (𝓝 L)) :
    Tendsto (fun k ↦ e k / (q k - 1)) atTop (𝓝 L) := by
  have h1 : Tendsto (fun k ↦ (e k / q k) / (1 - 1 / q k)) atTop (𝓝 (L / (1 - 0))) :=
    he.div (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hq (a := (1 : ℝ)))) (by norm_num)
  rw [sub_zero, div_one] at h1
  refine h1.congr' (Eventually.mono (hq.eventually (eventually_gt_atTop 1)) fun k hk ↦ ?_)
  field_simp [(by linarith : q k ≠ 0), (by linarith : q k - 1 ≠ 0)]

private theorem tendsto_rpow_inv_sub_one {a q : ℕ → ℝ} {a₀ : ℝ} (ha0 : ∀ᶠ k in atTop, 0 ≤ a k)
    (ha : Tendsto (fun k ↦ a k ^ ((1 : ℝ) / q k)) atTop (𝓝 a₀)) (hq : Tendsto q atTop atTop) :
    Tendsto (fun k ↦ a k ^ (1 / (q k - 1))) atTop (𝓝 a₀) := by
  have hq_inv := tendsto_div_sub_one hq ((tendsto_const_nhds (x := (1 : ℝ))).congr'
    (Eventually.mono (hq.eventually (eventually_gt_atTop 0)) fun k hk ↦ (div_self hk.ne').symm))
  have hpow := tendsto_rpow_of_pos_exp (ha0.mono fun _ hk ↦ Real.rpow_nonneg hk _) ha hq_inv one_pos
  rw [Real.rpow_one] at hpow
  refine hpow.congr' (Eventually.mono (ha0.and (hq.eventually (eventually_gt_atTop 1)))
    fun k ⟨hak, hqk⟩ ↦ ?_)
  dsimp only; rw [← Real.rpow_mul hak]; congr 1
  field_simp [(by linarith : q k ≠ 0), (by linarith : q k - 1 ≠ 0)]

private theorem tendsto_rpow_div_sub_one {a q e : ℕ → ℝ} {a₀ L : ℝ}
    (ha0 : ∀ᶠ k in atTop, 0 ≤ a k) (ha : Tendsto a atTop (𝓝 a₀)) (hq : Tendsto q atTop atTop)
    (he : Tendsto (fun k ↦ e k / q k) atTop (𝓝 L)) (hL : 0 < L) :
    Tendsto (fun k ↦ (a k ^ e k) ^ (1 / (q k - 1))) atTop (𝓝 (a₀ ^ L)) :=
  (tendsto_rpow_of_pos_exp ha0 ha (tendsto_div_sub_one hq he) hL).congr' (Eventually.mono
    (ha0.and (hq.eventually (eventually_gt_atTop 1))) fun k ⟨hak, _⟩ ↦ by
      dsimp only; rw [← Real.rpow_mul hak, mul_one_div])

private theorem gagliardoReal_le_of_qstp_le {a b p M : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : ((1 / p) * a ^ p + (1 / p) * b ^ p) ^ (1 / p) ≤ M) :
    a ≤ p ^ (1 / p) * M ∧ b ≤ p ^ (1 / p) * M := by
  have hstep : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ((1 / p) * x ^ p + (1 / p) * y ^ p) ^ (1 / p) ≤ M →
      x ≤ p ^ (1 / p) * M := fun x y hx hy hle ↦ by
    have h1 := (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (mul_nonneg
      (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg hy p))) (one_div_nonneg.mpr hp.le)).trans hle
    have hpos : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp _
    rw [show ((1 / p) * x ^ p) ^ (1 / p) = (p ^ (1 / p))⁻¹ * x by
      rw [Real.mul_rpow (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg hx p), ← Real.rpow_mul hx,
        mul_one_div_cancel hp.ne', Real.rpow_one, Real.div_rpow zero_le_one hp.le, Real.one_rpow,
        one_div]] at h1
    calc x = p ^ (1 / p) * ((p ^ (1 / p))⁻¹ * x) := by field_simp [hpos.ne']
      _ ≤ p ^ (1 / p) * M := mul_le_mul_of_nonneg_left h1 hpos.le
  exact ⟨hstep a b ha hb hM, hstep b a hb ha (by rwa [add_comm])⟩

private theorem gagliardoReal_le_of_tendsto {r p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    {w : ℕ → Rn N → ℝ} {w₀ : Rn N → ℝ} (hw : ∀ m, MemW0sp Ω r p (w m)) (hw₀ : MemC0 Ω w₀)
    (hpt : ∀ x, Tendsto (fun m ↦ w m x) atTop (𝓝 (w₀ x)))
    (hlim : Tendsto (fun m ↦ gagliardoReal r p (w m)) atTop (𝓝 C)) :
    MemW0sp Ω r p w₀ ∧ gagliardoReal r p w₀ ≤ C := by
  have hle : gagliardo r p w₀ ≤ ENNReal.ofReal C := (gagliardo_le_liminf_of_tendsto hp (fun m ↦
    ((memC0_iff ..).mp ((memW0sp_iff ..).mp (hw m)).1).1.measurable.aemeasurable) hpt).trans_eq
    ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).congr fun m ↦ by
      dsimp only [Function.comp_def]
      rw [gagliardoReal_apply, ENNReal.ofReal_toReal ((memW0sp_iff ..).mp (hw m)).2]).liminf_eq
  exact ⟨(memW0sp_iff ..).mpr ⟨hw₀, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle⟩, by
    rw [gagliardoReal_apply]; simpa [ENNReal.toReal_ofReal hC] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle⟩

private theorem exists_var_unif_subseq [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {s t p₀ M : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hp₀ : (N : ℝ) / s < p₀)
    {pseq : ℕ → ℝ} (hp_low : ∀ k, p₀ ≤ pseq k) {u v : ℕ → Rn N → ℝ}
    (huW : ∀ k, MemW0sp Ω s (pseq k) (u k)) (hvW : ∀ k, MemW0sp Ω t (pseq k) (v k))
    (hu_bdd : ∀ k, gagliardoReal s (pseq k) (u k) ≤ M)
    (hv_bdd : ∀ k, gagliardoReal t (pseq k) (v k) ≤ M) (hnn : ∀ k x, 0 ≤ u k x ∧ 0 ≤ v k x) :
    ∃ (g : ℕ → ℕ) (u₀ v₀ : Rn N → ℝ), StrictMono g ∧ MemC0 Ω u₀ ∧ MemC0 Ω v₀ ∧
      Tendsto (fun k ↦ supNorm fun x ↦ u (g k) x - u₀ x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ v (g k) x - v₀ x) atTop (𝓝 0) ∧
      (∀ x, 0 ≤ u₀ x ∧ 0 ≤ v₀ x) := by
  have ht0 : 0 < t := hs0.trans_le hst; have hs1 : s < 1 := hst.trans_lt ht1
  have hpt₀ : (N : ℝ) / t < p₀ :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs0 hst).trans_lt hp₀
  obtain ⟨u₀, φ₁, hφ₁, hu₀C, _, hu_unif⟩ :=
    exists_uniform_subseq_of_gagliardo_bdd hΩb hs0 hs1 hp₀ hp_low huW hu_bdd
  obtain ⟨v₀, φ₂, hφ₂, hv₀C, _, hv_unif⟩ := exists_uniform_subseq_of_gagliardo_bdd hΩb ht0 ht1 hpt₀
    (fun k ↦ hp_low (φ₁ k)) (fun k ↦ hvW (φ₁ k)) (fun k ↦ hv_bdd (φ₁ k))
  let g := φ₁ ∘ φ₂
  have hu_g : Tendsto (fun k ↦ supNorm fun x ↦ u (g k) x - u₀ x) atTop (𝓝 0) := by
    simpa only [supNorm_apply, Function.comp_def, g] using hu_unif.comp hφ₂.tendsto_atTop
  have hv_g : Tendsto (fun k ↦ supNorm fun x ↦ v (g k) x - v₀ x) atTop (𝓝 0) := by
    simpa only [supNorm_apply, Function.comp_def, g] using hv_unif
  exact ⟨g, u₀, v₀, hφ₁.comp hφ₂, hu₀C, hv₀C, hu_g, hv_g, fun x ↦
    ⟨ge_of_tendsto (tendsto_pt_of_tendsto_supNorm hΩb (Eventually.of_forall fun k ↦
        ((memW0sp_iff ..).mp (huW (g k))).1) hu₀C hu_g x)
          (Eventually.of_forall fun k ↦ (hnn _ x).1),
     ge_of_tendsto (tendsto_pt_of_tendsto_supNorm hΩb (Eventually.of_forall fun k ↦
        ((memW0sp_iff ..).mp (hvW (g k))).1) hv₀C hv_g x)
          (Eventually.of_forall fun k ↦ (hnn _ x).2)⟩⟩

private theorem isViscSol_of_weak_eq [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {U : Set (Rn N)} (hUo : IsOpen U) (hUΩ : U ⊆ Ω) {σ q : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hq : 1 / (1 - σ) < q) {w f : Rn N → ℝ} (hw : MemW0sp Ω σ q w) (hf : ContinuousOn f U)
    (heq : ∀ ψ, MemW0sp Ω σ q ψ → (∀ x ∉ U, ψ x = 0) →
      fracPLapPairing σ q w ψ = ∫ x in U, f x * ψ x) : IsViscSol Ω U (LSp σ q) (fun x ↦ -f x) w :=
  (isViscSol_iff ..).mpr ⟨weak_supersol_imp_visc_supersol hΩo hΩb hUo hUΩ hσ0 hσ1 hq hw hf
    fun ψ hψ _ hψU ↦ (heq ψ hψ hψU).ge,
    weak_subsol_imp_visc_subsol hΩo hΩb hUo hUΩ hσ0 hσ1 hq hw hf fun ψ hψ _ hψU ↦ (heq ψ hψ hψU).le⟩

/-- Strict positivity $\Lambda_1^{\mathrm{var}}(p) > 0$ for $(P_\infty^1)$ when $p > N/s$. -/
theorem lambda1Var_pos [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {s t θ p : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) (hp : (N : ℝ) / s < p) :
    0 < Lambda1Var Ω s t p α β := by
  have ht0 : 0 < t := hs0.trans_le hst; have hs1 : s < 1 := hst.trans_lt ht1
  obtain ⟨hα1, hβ1, hαβ⟩ := ((isExponentPair_iff N s α β θ).mp hExp).2.2.1 p hp
  have hα0 : 0 < α p := zero_lt_one.trans hα1; have hβ0 : 0 < β p := zero_lt_one.trans hβ1
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨x₀, hx₀⟩ := hΩne; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo x₀ hx₀
  obtain ⟨u₀, v₀, hadm₀, -⟩ := exists_memXstpStarVar hΩo hΩb hs0 hst ht1 hp1.le hα0.le hx₀
  obtain ⟨C₁, hC₁, hmor₁⟩ := morrey_supNorm_le_gagliardo hΩb hs0 hs1 hp
  obtain ⟨C₂, hC₂, hmor₂⟩ := morrey_supNorm_le_gagliardo hΩb ht0 ht1
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs0 hst).trans_lt hp)
  have hvol : 0 < volume.real Ω := ENNReal.toReal_pos
    (lt_of_lt_of_le (measure_ball_pos volume x₀ hδ) (measure_mono hball)).ne' hΩb.measure_lt_top.ne
  let K : ℝ := volume.real Ω * C₁ ^ (α p) * C₂ ^ (β p) * p; have hK : 0 < K := by positivity
  rw [Lambda1Var_def]; refine lt_of_lt_of_le (inv_pos.mpr hK)
    (le_csInf ⟨QstpVar Ω s t p α β u₀ v₀, u₀, v₀, hadm₀, rfl⟩ ?_)
  rintro _ ⟨u, v, hadm, rfl⟩; rw [memXstpStarVar_iff, memXstp_iff] at hadm
  have hden_pos : 0 < denomVar Ω p α β u v := by
    rw [denomVar_apply]; exact mul_pos (lt_of_le_of_ne (integral_nonneg fun _ ↦ by positivity)
      hadm.2.1.symm) (Real.rpow_pos_of_pos (supNorm_pos_of_ne_zero hadm.2.2) _)
  have huC := ((memW0sp_iff Ω s p u).mp hadm.1.1).1
  have hu_int : ∫ x in Ω, |u x| ^ (α p) ≤ volume.real Ω * (C₁ * gagliardoReal s p u) ^ (α p) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_abs_rpow_of_memC0 hΩb hα0.le huC)
      (integrableOn_const hΩb.measure_lt_top.ne) hΩo.measurableSet fun x _ ↦ Real.rpow_le_rpow
      (abs_nonneg _) ((abs_le_supNorm_of_memC0 hΩb huC x).trans (hmor₁ u hadm.1.1)) hα0.le
  have hyoung : gagliardoReal s p u ^ (α p) * gagliardoReal t p v ^ (β p) ≤
      p * ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) := by
    have hgu := gagliardoReal_nonneg s p u; have hgv := gagliardoReal_nonneg t p v
    have hy := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hα0.le hp0.le)
      (div_nonneg hβ0.le hp0.le) (Real.rpow_nonneg hgu p) (Real.rpow_nonneg hgv p)
      (by rw [← add_div, hαβ, div_self hp0.ne'])
    rw [← Real.rpow_mul hgu, ← Real.rpow_mul hgv, mul_div_cancel₀ _ hp0.ne',
      mul_div_cancel₀ _ hp0.ne', div_eq_mul_inv, div_eq_mul_inv] at hy
    rw [one_div]; nlinarith [show α p ≤ p by linarith, show β p ≤ p by linarith,
      mul_nonneg (inv_nonneg.mpr hp0.le) (Real.rpow_nonneg hgu p),
      mul_nonneg (inv_nonneg.mpr hp0.le) (Real.rpow_nonneg hgv p)]
  have hden_le : denomVar Ω p α β u v ≤
      K * ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) := by
    rw [denomVar_apply]
    calc (∫ x in Ω, |u x| ^ (α p)) * supNorm v ^ (β p)
        ≤ (volume.real Ω * (C₁ * gagliardoReal s p u) ^ (α p)) * (C₂ * gagliardoReal t p v) ^ (β p)
          :=
          mul_le_mul hu_int (Real.rpow_le_rpow (supNorm_nonneg v) (hmor₂ v hadm.1.2) hβ0.le)
            (Real.rpow_nonneg (supNorm_nonneg v) _) (mul_nonneg measureReal_nonneg
              (Real.rpow_nonneg (mul_nonneg hC₁.le (gagliardoReal_nonneg s p u)) _))
      _ = (volume.real Ω * C₁ ^ (α p) * C₂ ^ (β p)) *
            (gagliardoReal s p u ^ (α p) * gagliardoReal t p v ^ (β p)) := by
          rw [Real.mul_rpow hC₁.le (gagliardoReal_nonneg s p u),
            Real.mul_rpow hC₂.le (gagliardoReal_nonneg t p v)]; ring
      _ ≤ K * ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) := by
          have := mul_le_mul_of_nonneg_left hyoung (by positivity :
            0 ≤ volume.real Ω * C₁ ^ (α p) * C₂ ^ (β p)); dsimp only [K]; linarith
  rw [QstpVar_apply, le_div_iff₀ hden_pos]
  exact (mul_le_mul_of_nonneg_left hden_le (inv_nonneg.mpr hK.le)).trans_eq (by field_simp [hK.ne'])

private theorem exists_var_near_minimizer (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {s t θ p δ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) (hp : (N : ℝ) / s < p) (hδ : 0 < δ) :
    ∃ u v : Rn N → ℝ, MemXstp Ω s t p u v ∧ denomVar Ω p α β u v = 1 ∧
      (∀ x, 0 ≤ u x ∧ 0 ≤ v x) ∧ QstpVar Ω s t p α β u v < Lambda1Var Ω s t p α β + δ := by
  obtain ⟨hα1, hβ1, hαβ⟩ := ((isExponentPair_iff N s α β θ).mp hExp).2.2.1 p hp
  have hα0 : 0 < α p := zero_lt_one.trans hα1; have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1; obtain ⟨x₀, hx₀⟩ := hΩne
  obtain ⟨u₀, v₀, hadm₀, -⟩ := exists_memXstpStarVar hΩo hΩb hs0 hst ht1 hp1.le hα0.le hx₀
  have hne : {r : ℝ | ∃ u v, MemXstpStarVar Ω s t p α u v ∧
      r = QstpVar Ω s t p α β u v}.Nonempty := ⟨_, u₀, v₀, hadm₀, rfl⟩
  obtain ⟨_, ⟨w₁, w₂, hadm, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne
    (by rw [← Lambda1Var_def]; exact lt_add_of_pos_right _ hδ)
  have hadm' := (memXstpStarVar_iff ..).mp hadm
  have hden_pos : 0 < denomVar Ω p α β w₁ w₂ := by
    rw [denomVar_apply]; exact mul_pos (lt_of_le_of_ne (integral_nonneg fun _ ↦ by positivity)
      hadm'.2.1.symm) (Real.rpow_pos_of_pos (supNorm_pos_of_ne_zero hadm'.2.2) _)
  let c : ℝ := denomVar Ω p α β w₁ w₂ ^ (-(1 / p)); have hc : 0 < c :=
    Real.rpow_pos_of_pos hden_pos _
  obtain ⟨hw₁, hw₂⟩ := (memXstp_iff ..).mp hadm'.1
  have hw₂C : MemC0 Ω (fun x ↦ |w₂ x|) := ((memW0sp_iff ..).mp (memW0sp_abs hp0 hw₂)).1
  have hden_abs : denomVar Ω p α β (fun x ↦ |w₁ x|) (fun x ↦ |w₂ x|) = denomVar Ω p α β w₁ w₂ := by
    simp [denomVar_apply, supNorm_apply]
  have hq_abs : QstpVar Ω s t p α β (fun x ↦ |w₁ x|) (fun x ↦ |w₂ x|) ≤
      QstpVar Ω s t p α β w₁ w₂ := by
    rw [QstpVar_apply, QstpVar_apply, hden_abs]; refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have h1 := Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _)
      (gagliardoReal_abs_le hp0 ((memW0sp_iff ..).mp hw₁).2) hp0.le
    have h2 := Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _)
      (gagliardoReal_abs_le hp0 ((memW0sp_iff ..).mp hw₂).2) hp0.le; gcongr
  have hq_smul : QstpVar Ω s t p α β (fun x ↦ c * |w₁ x|) (fun x ↦ c * |w₂ x|) =
      QstpVar Ω s t p α β (fun x ↦ |w₁ x|) (fun x ↦ |w₂ x|) := by
    rw [QstpVar_apply, QstpVar_apply, denomVar_smul hΩb hαβ hc hw₂C, gagliardoReal_smul hp0 c,
      gagliardoReal_smul hp0 c, abs_of_pos hc, Real.mul_rpow hc.le (gagliardoReal_nonneg _ _ _),
      Real.mul_rpow hc.le (gagliardoReal_nonneg _ _ _), show (1 / p) * (c ^ p * gagliardoReal s p
        (fun x ↦ |w₁ x|) ^ p) + (1 / p) * (c ^ p * gagliardoReal t p (fun x ↦ |w₂ x|) ^ p) =
        c ^ p * ((1 / p) * gagliardoReal s p (fun x ↦ |w₁ x|) ^ p +
          (1 / p) * gagliardoReal t p (fun x ↦ |w₂ x|) ^ p) by ring,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc p).ne']
  refine ⟨fun x ↦ c * |w₁ x|, fun x ↦ c * |w₂ x|, (memXstp_iff ..).mpr ⟨memW0sp_smul hp0 c
    (memW0sp_abs hp0 hw₁), memW0sp_smul hp0 c (memW0sp_abs hp0 hw₂)⟩, ?_, fun x ↦ ⟨mul_nonneg hc.le
    (abs_nonneg _), mul_nonneg hc.le (abs_nonneg _)⟩, (hq_smul.trans_le hq_abs).trans_lt hr_lt⟩
  rw [denomVar_smul hΩb hαβ hc hw₂C, hden_abs, show c ^ p = (denomVar Ω p α β w₁ w₂)⁻¹ by
    dsimp only [c]; rw [← Real.rpow_mul hden_pos.le, neg_mul, one_div_mul_cancel hp0.ne',
      Real.rpow_neg_one], inv_mul_cancel₀ hden_pos.ne']

private theorem weakSolP1_of_var_attained (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t p : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hp1 : 1 < p) {α β : ℝ → ℝ}
    (hα1 : 1 < α p) (hβ1 : 1 < β p) {u v : Rn N → ℝ} {y : Rn N} (hyΩ : y ∈ Ω)
    (huW : MemW0sp Ω s p u) (hvW : MemW0sp Ω t p v) (hden : denomVar Ω p α β u v = 1)
    (hq : QstpVar Ω s t p α β u v = Lambda1Var Ω s t p α β) (hy_eq : |v y| = supNorm v) :
    Lambda1Var Ω s t p α β = Lambda1 Ω s t p α β y ∧
      IsWeakSolP1 Ω s t p α β y (Lambda1Var Ω s t p α β) u v := by
  have hα0 : 0 < α p := zero_lt_one.trans hα1; have hβ0 : 0 < β p := zero_lt_one.trans hβ1
  have hsp : MemSp Ω s t p α β y u v := by
    rw [memSp_iff, memXstp_iff, denomP1_apply, hy_eq]
    exact ⟨⟨huW, hvW⟩, by simpa [denomVar_apply] using hden⟩
  have hlam : Lambda1Var Ω s t p α β = Lambda1 Ω s t p α β y := by
    apply le_antisymm (lambda1Var_le_lambda1 hΩo hΩb hs0 hst ht1 hp1.le hα0.le hβ0.le hyΩ)
    have hvy : v y ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hy_eq
      rw [denomVar_apply, ← hy_eq, Real.zero_rpow hβ0.ne', mul_zero] at hden; exact zero_ne_one hden
    have hint : ∫ x in Ω, |u x| ^ (α p) ≠ 0 := fun h0 ↦ by
      rw [denomVar_apply, h0, zero_mul] at hden; exact zero_ne_one hden
    refine (lambda1_le_qstp (by linarith) ((memXstpStar_iff ..).mpr
      ⟨(memXstp_iff ..).mpr ⟨huW, hvW⟩, mul_ne_zero hint hvy⟩)).trans_eq ?_
    rw [Qstp_apply, ((memSp_iff ..).mp hsp).2, div_one, ← hq, QstpVar_apply, hden, div_one]
  have hweak := weakSolP1_of_minimizer hΩb hp1 hα1 hβ1 hsp (by
    rw [Qstp_apply, ((memSp_iff ..).mp hsp).2, div_one, ← hlam, ← hq, QstpVar_apply, hden, div_one])
  rw [← hlam] at hweak; exact ⟨hlam, hweak⟩

/-- Theorem 1 for $(P_\infty^1)$ (`main.tex:725-735`): existence of a strictly positive normalized
minimizer $(u_p, v_p)$ with a unique maximum point $x_v \in \Omega$ attaining $\|v_p\|_\infty$. -/
theorem variation_thm1 [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩconn : IsConnected Ω) {s t θ p : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) (hp : (N : ℝ) / s < p) :
    0 < Lambda1Var Ω s t p α β ∧
      ∃ u v : Rn N → ℝ, ∃ x_v ∈ Ω, MemXstp Ω s t p u v ∧ denomVar Ω p α β u v = 1 ∧
        QstpVar Ω s t p α β u v = Lambda1Var Ω s t p α β ∧
        (∀ x, 0 ≤ u x ∧ 0 ≤ v x) ∧ (∀ x ∈ Ω, 0 < u x ∧ 0 < v x) ∧
        v x_v = supNorm v ∧ (∀ y ∈ Ω, |v y| = supNorm v → y = x_v) ∧
        Lambda1Var Ω s t p α β = Lambda1 Ω s t p α β x_v ∧
        IsWeakSolP1 Ω s t p α β x_v (Lambda1Var Ω s t p α β) u v := by
  have ht0 : 0 < t := hs0.trans_le hst; have hs1 : s < 1 := hst.trans_lt ht1
  obtain ⟨hα1, hβ1, _⟩ := ((isExponentPair_iff N s α β θ).mp hExp).2.2.1 p hp
  have hα0 : 0 < α p := zero_lt_one.trans hα1; have hβ0 : 0 < β p := zero_lt_one.trans hβ1
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hlam_pos := lambda1Var_pos hΩo hΩb hΩconn.nonempty hs0 hst ht1 hExp hp
  choose U V hUV_X hUV_den hUV_nn hUV_lt using fun n : ℕ ↦ exists_var_near_minimizer hΩo hΩb
    hΩconn.nonempty hs0 hst ht1 hExp hp (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let M : ℝ := (p * (Lambda1Var Ω s t p α β + 1)) ^ (1 / p)
  have hUV_bdd : ∀ n, gagliardoReal s p (U n) ≤ M ∧ gagliardoReal t p (V n) ≤ M := fun n ↦ by
    have hq := (hUV_lt n).le; rw [QstpVar_apply, hUV_den n, div_one] at hq
    have h1n : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hp2 := gagliardoReal_le_of_qstp_le hp0 (gagliardoReal_nonneg _ _ _)
      (gagliardoReal_nonneg _ _ _) (Real.rpow_le_rpow (add_nonneg (mul_nonneg
        (one_div_nonneg.mpr hp0.le) (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _))
        (mul_nonneg (one_div_nonneg.mpr hp0.le) (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _)))
        (by linarith : (1 / p) * gagliardoReal s p (U n) ^ p +
          (1 / p) * gagliardoReal t p (V n) ^ p ≤ Lambda1Var Ω s t p α β + 1)
        (one_div_nonneg.mpr hp0.le))
    have hM_eq : p ^ (1 / p) * (Lambda1Var Ω s t p α β + 1) ^ (1 / p) = M := by
      dsimp [M]; exact (Real.mul_rpow hp0.le (by positivity)).symm
    exact ⟨hp2.1.trans_eq hM_eq, hp2.2.trans_eq hM_eq⟩
  obtain ⟨φ, u, v, hφ, huC, hvC, hu_unif, hv_unif, hnn⟩ := exists_var_unif_subseq hΩb hs0 hst ht1
    hp (fun _ ↦ le_rfl) (fun n ↦ ((memXstp_iff ..).mp (hUV_X n)).1)
    (fun n ↦ ((memXstp_iff ..).mp (hUV_X n)).2) (fun n ↦ (hUV_bdd n).1)
    (fun n ↦ (hUV_bdd n).2) hUV_nn
  obtain ⟨⟨A, B⟩, hAB_mem, η, hη, hAB_lim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun k ↦ (gagliardoReal s p (U (φ k)), gagliardoReal t p (V (φ k))))
    (fun k ↦ ⟨⟨gagliardoReal_nonneg _ _ _, (hUV_bdd (φ k)).1⟩,
      ⟨gagliardoReal_nonneg _ _ _, (hUV_bdd (φ k)).2⟩⟩)
  let ψ := φ ∘ η; have hψ_mono : StrictMono ψ := hφ.comp hη
  have hu_unif_ψ := hu_unif.comp hη.tendsto_atTop; have hv_unif_ψ := hv_unif.comp hη.tendsto_atTop
  have hu_memC : ∀ᶠ m in atTop, MemC0 Ω (U (ψ m)) :=
    Eventually.of_forall fun m ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp (hUV_X (ψ m))).1).1
  have hv_memC : ∀ᶠ m in atTop, MemC0 Ω (V (ψ m)) :=
    Eventually.of_forall fun m ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp (hUV_X (ψ m))).2).1
  obtain ⟨huW, hu_g⟩ := gagliardoReal_le_of_tendsto hp0 hAB_mem.1.1
    (fun m ↦ ((memXstp_iff ..).mp (hUV_X (ψ m))).1) huC
    (tendsto_pt_of_tendsto_supNorm hΩb hu_memC huC hu_unif_ψ)
      ((continuous_fst.tendsto _).comp hAB_lim)
  obtain ⟨hvW, hv_g⟩ := gagliardoReal_le_of_tendsto hp0 hAB_mem.2.1
    (fun m ↦ ((memXstp_iff ..).mp (hUV_X (ψ m))).2) hvC
    (tendsto_pt_of_tendsto_supNorm hΩb hv_memC hvC hv_unif_ψ)
      ((continuous_snd.tendsto _).comp hAB_lim)
  have hden : denomVar Ω p α β u v = 1 := by
    have hlim : Tendsto (fun m ↦ denomVar Ω p α β (U (ψ m)) (V (ψ m))) atTop
        (𝓝 (denomVar Ω p α β u v)) := by
      simpa only [denomVar_apply, Function.comp_def] using
        (tendsto_integral_abs_rpow_of_tendsto_supNorm hΩo hΩb hα0
          (fun m ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp (hUV_X (ψ m))).1).1) huC hu_unif_ψ).mul
          ((Real.continuous_rpow_const hβ0.le).continuousAt.tendsto.comp
            (tendsto_supNorm_of_tendsto_supNorm hΩb hv_memC hvC hv_unif_ψ))
    rw [show (fun m ↦ denomVar Ω p α β (U (ψ m)) (V (ψ m))) = fun _ ↦ (1 : ℝ) from
      funext fun m ↦ hUV_den (ψ m)] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hsup_pos : 0 < supNorm v := supNorm_pos_of_ne_zero fun h0 ↦ by
    rw [denomVar_apply, h0, Real.zero_rpow hβ0.ne', mul_zero] at hden; exact zero_ne_one hden
  have hint_pos : 0 < ∫ x in Ω, |u x| ^ (α p) := lt_of_le_of_ne
    (integral_nonneg fun _ ↦ by positivity) fun h0 ↦ by
      rw [denomVar_apply, ← h0, zero_mul] at hden; exact zero_ne_one hden
  have hq : QstpVar Ω s t p α β u v = Lambda1Var Ω s t p α β := by
    have hLHS := (((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
      ((continuous_fst.tendsto _).comp hAB_lim)).const_mul (1 / p)).add
      (((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
        ((continuous_snd.tendsto _).comp hAB_lim)).const_mul (1 / p))
    have hRHS : Tendsto (fun m ↦ Lambda1Var Ω s t p α β + 1 / ((ψ m : ℝ) + 1))
        atTop (𝓝 (Lambda1Var Ω s t p α β)) := by
      simpa only [add_zero, Function.comp_def] using
        (tendsto_const_nhds (x := Lambda1Var Ω s t p α β)).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hψ_mono.tendsto_atTop).atTop_add
              tendsto_const_nhds))
    have hAB_le := le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun m ↦ by
      have hqm := (hUV_lt (ψ m)).le; rwa [QstpVar_apply, hUV_den (ψ m), div_one] at hqm)
    refine le_antisymm ?_ (lambda1Var_le_qstpVar hp0
      ((memXstpStarVar_iff ..).mpr ⟨(memXstp_iff ..).mpr ⟨huW, hvW⟩, hint_pos.ne', hsup_pos.ne'⟩))
    rw [QstpVar_apply, hden, div_one]
    exact (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _)
      hu_g hp0.le) (one_div_nonneg.mpr hp0.le)) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (gagliardoReal_nonneg _ _ _) hv_g hp0.le) (one_div_nonneg.mpr hp0.le))).trans hAB_le
  obtain ⟨x_v, _, hx_v_eq⟩ := exists_supNorm_attained hΩb hΩconn.nonempty hvC
  have hx_vΩ : x_v ∈ Ω := by
    by_contra hnot; rw [((memC0_iff ..).mp hvC).2 x_v hnot, abs_zero] at hx_v_eq; linarith
  have hvx_eq : v x_v = supNorm v := by rwa [← abs_of_nonneg (hnn x_v).2]
  obtain ⟨hlam_eq, hweak⟩ := weakSolP1_of_var_attained hΩo hΩb hs0 hst ht1 hp1 hα1 hβ1
    hx_vΩ huW hvW hden hq hx_v_eq
  have hweak_eq := ((isWeakSolP1_def ..).mp hweak).2
  have hu_ex : ∃ x₁ ∈ Ω, 0 < u x₁ := by
    by_contra hnone; push Not at hnone
    have : ∫ x in Ω, |u x| ^ (α p) = 0 := by
      rw [setIntegral_congr_fun hΩo.measurableSet (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        simp [le_antisymm (hnone x hx) (hnn x).1, Real.zero_rpow hα0.ne'], integral_zero]
    linarith
  have hu_pos : ∀ x ∈ Ω, 0 < u x := strong_min_principle_weak_supersol hΩo hΩb
    hΩconn.isPreconnected hs0 hs1 hp huW (fun x ↦ (hnn x).1) hu_ex fun φ hφW hφ_nn ↦ by
      have heq := hweak_eq φ (fun _ ↦ 0) ((memXstp_iff ..).mpr ⟨hφW, memW0sp_zero hp0⟩)
      rw [fracPLapPairing_zero_right, add_zero] at heq; simp only [mul_zero, add_zero] at heq
      rw [heq]; exact mul_nonneg hlam_pos.le (mul_nonneg (mul_nonneg hα0.le (integral_nonneg fun x ↦
        mul_nonneg ((signedPow_nonneg_iff (u x)).mpr (hnn x).1) (hφ_nn x))) (by positivity))
  have hv_pos : ∀ x ∈ Ω, 0 < v x := strong_min_principle_weak_supersol hΩo hΩb
    hΩconn.isPreconnected ht0 ht1 ((div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs0 hst).trans_lt
      hp) hvW (fun x ↦ (hnn x).2) ⟨x_v, hx_vΩ, by rw [hvx_eq]; exact hsup_pos⟩
    fun ψ hψW hψ_nn ↦ by
      have heq := hweak_eq (fun _ ↦ 0) ψ ((memXstp_iff ..).mpr ⟨memW0sp_zero hp0, hψW⟩)
      rw [fracPLapPairing_zero_right, zero_add] at heq
      simp only [mul_zero, integral_zero, zero_mul, zero_add] at heq
      rw [heq]; exact mul_nonneg hlam_pos.le (mul_nonneg (mul_nonneg (mul_nonneg hβ0.le
        (integral_nonneg fun _ ↦ by positivity)) ((signedPow_nonneg_iff (v x_v)).mpr (hnn x_v).2))
        (hψ_nn x_v))
  have huniq : ∀ y ∈ Ω, |v y| = supNorm v → y = x_v := fun y hyΩ hy_eq ↦ by
    by_contra hy_ne
    have hweak_y := ((isWeakSolP1_def ..).mp (weakSolP1_of_var_attained hΩo hΩb hs0 hst ht1
      hp1 hα1 hβ1 hyΩ huW hvW hden hq hy_eq).2).2
    obtain ⟨ψ, hψW_sub, _, hψ_pos⟩ := exists_pos_memW0sp_at (hΩo.sdiff isClosed_singleton)
      (hΩb.subset sdiff_subset) ht0 ht1 hp1.le ⟨hx_vΩ, Ne.symm hy_ne⟩
    have hψW : MemW0sp Ω t p ψ := (memW0sp_iff ..).mpr
      ⟨(memC0_iff ..).mpr ⟨((memC0_iff ..).mp ((memW0sp_iff ..).mp hψW_sub).1).1,
        fun z hz ↦ ((memC0_iff ..).mp ((memW0sp_iff ..).mp hψW_sub).1).2 z fun h ↦ hz h.1⟩,
        ((memW0sp_iff ..).mp hψW_sub).2⟩
    have hψy : ψ y = 0 := ((memC0_iff ..).mp ((memW0sp_iff ..).mp hψW_sub).1).2 y fun h ↦ h.2 rfl
    have heq₁ := hweak_eq (fun _ ↦ 0) ψ ((memXstp_iff ..).mpr ⟨memW0sp_zero hp0, hψW⟩)
    have heq₂ := hweak_y (fun _ ↦ 0) ψ ((memXstp_iff ..).mpr ⟨memW0sp_zero hp0, hψW⟩)
    rw [fracPLapPairing_zero_right, zero_add] at heq₁ heq₂
    simp only [mul_zero, integral_zero, zero_mul, zero_add] at heq₁ heq₂; rw [hψy, mul_zero] at heq₂
    have : 0 < Lambda1Var Ω s t p α β *
        (β p * (∫ x in Ω, |u x| ^ (α p)) * signedPow (β p) (v x_v) * ψ x_v) := by
      rw [signedPow_of_pos (hv_pos x_v hx_vΩ)]
      exact mul_pos hlam_pos (mul_pos (mul_pos (mul_pos hβ0 hint_pos)
        (Real.rpow_pos_of_pos (hv_pos x_v hx_vΩ) _)) hψ_pos)
    linarith
  exact ⟨hlam_pos, u, v, x_v, hx_vΩ, (memXstp_iff ..).mpr ⟨huW, hvW⟩, hden, hq, hnn,
    fun x hx ↦ ⟨hu_pos x hx, hv_pos x hx⟩, hvx_eq, huniq, hlam_eq, hweak⟩

private theorem lambda1Var_limsup_le [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (Lambda1Var Ω s t (p n) α β) ^ ((1 : ℝ) / p n) < Lambda1InfVar Ω s t θ + ε := by
  have ht0 : 0 < t := hs0.trans_le hst; have hs1 : s < 1 := hst.trans_lt ht1
  obtain ⟨hθ0, hθ1, hαβ_all, _⟩ := (isExponentPair_iff N s α β θ).mp hExp
  have hR : 0 < inradius Ω := inradius_pos hΩo hΩb hΩne
  obtain ⟨xStar, hxStarΩ, hxStar_eq⟩ := exists_incenter hΩo hΩb hΩne
  let c : ℝ := 1 / inradius Ω ^ (s * θ + (1 - θ) * t); have hc : 0 < c := by positivity
  have hc_eq : c = Lambda1InfVar Ω s t θ := (lambda1InfVar_eq hΩo hΩb hΩne hs0 hst ht1 hθ0 hθ1).symm
  let u₁ : Rn N → ℝ := fun x ↦ c * coneFun xStar (inradius Ω) s x
  let v₁ : Rn N → ℝ := fun x ↦ c * coneFun xStar (inradius Ω) t x
  have hu₀ := memC0Holder_coneFun hs0 hs1.le (ball_subset_of_le_distBoundary hxStar_eq.ge)
  have hv₀ := memC0Holder_coneFun ht0 ht1.le (ball_subset_of_le_distBoundary hxStar_eq.ge)
  have hscale : ∀ {σ : ℝ} {w : Rn N → ℝ}, 0 < σ → MemC0Holder Ω σ w →
    MemC0Holder Ω σ (fun x ↦ c * w x) ∧
      holderSeminorm σ (fun x ↦ c * w x) ≤ c * holderSeminorm σ w := fun {σ w} hσ hw ↦ by
    have hw' := (memC0Holder_iff ..).mp hw
    have hH := holderSeminorm_le_of_bound hσ (mul_nonneg hc.le (holderSeminorm_nonneg σ w))
      (u := fun x ↦ c * w x) fun x y ↦ by
        rw [← mul_sub, abs_mul, abs_of_pos hc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_sub_le_holderSeminorm hσ hw'.2 x y) hc.le
    exact ⟨(memC0Holder_iff ..).mpr ⟨(memC0_iff ..).mpr ⟨continuous_const.mul
      ((memC0_iff ..).mp hw'.1).1, fun x hx ↦ by rw [((memC0_iff ..).mp hw'.1).2 x hx, mul_zero]⟩,
      hH.1⟩, hH.2⟩
  obtain ⟨hu₁H, hu₁_le⟩ := hscale hs0 hu₀; obtain ⟨hv₁H, hv₁_le⟩ := hscale ht0 hv₀
  rw [holderSeminorm_coneFun hR hs0 hs1.le, mul_one] at hu₁_le
  rw [holderSeminorm_coneFun hR ht0 ht1.le, mul_one] at hv₁_le
  have hnorm1 : supNorm u₁ ^ θ * |v₁ xStar| ^ (1 - θ) = 1 := by
    have hsu : supNorm u₁ = c * inradius Ω ^ s := by
      rw [show u₁ = fun x ↦ c * coneFun xStar (inradius Ω) s x from rfl,
        supNorm_smul c (bddAbove_range_abs_of_memC0 hΩb ((memC0Holder_iff ..).mp hu₀).1),
        abs_of_pos hc, supNorm_coneFun hR hs0]
    have hvx : |v₁ xStar| = c * inradius Ω ^ t := by
      dsimp [v₁]; rw [coneFun_center hR, abs_mul, abs_of_pos hc,
        abs_of_pos (Real.rpow_pos_of_pos hR t)]
    rw [hsu, hvx, Real.mul_rpow hc.le (Real.rpow_nonneg hR.le _), Real.mul_rpow hc.le
      (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le, mul_comm t (1 - θ)]
    calc (c ^ θ * inradius Ω ^ (s * θ)) * (c ^ (1 - θ) * inradius Ω ^ ((1 - θ) * t))
        = (c ^ θ * c ^ (1 - θ)) * (inradius Ω ^ (s * θ) * inradius Ω ^ ((1 - θ) * t)) := by ring
      _ = 1 := by
          rw [← Real.rpow_add hc, ← Real.rpow_add hR, add_sub_cancel, Real.rpow_one]
          dsimp [c]; exact one_div_mul_cancel (Real.rpow_pos_of_pos hR _).ne'
  obtain ⟨U, V, -, -, -, hlimsup⟩ := thm2_limsup hΩo hΩb hs0 hs1 ht0 ht1 hExp hp (x₀ := xStar)
    ((memC0Holder_iff ..).mp hu₁H).1 ((memC0Holder_iff ..).mp hv₁H).1
  have hF_le : FInf Ω s t θ xStar u₁ v₁ ≤ ENNReal.ofReal c := by
    rw [FInf_of_memSInf ((memSInf_iff ..).mpr ⟨(memXstInf_iff ..).mpr ⟨hu₁H, hv₁H⟩, hnorm1⟩),
      GInf_apply, hnorm1, div_one]; exact ENNReal.ofReal_le_ofReal (max_le hu₁_le hv₁_le)
  filter_upwards [Filter.eventually_lt_of_limsup_lt ((hlimsup.trans hF_le).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < c + ε)).mpr (by linarith))),
    hp.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 1))] with n hFn hpn
  have hp_ns : (N : ℝ) / s < p n := (le_max_left _ _).trans_lt hpn
  have hp1 : 1 < p n := (le_max_right _ _).trans_lt hpn; have hp0 : 0 < p n := zero_lt_one.trans hp1
  have hsp : MemSp Ω s t (p n) α β xStar (U n) (V n) := by
    by_contra hnot; rw [Fp_of_not_memSp hnot] at hFn; exact not_lt_of_ge le_top hFn
  rw [Fp_of_memSp hsp] at hFn; obtain ⟨hα1, hβ1, _⟩ := hαβ_all (p n) hp_ns
  have hlam_le : Lambda1Var Ω s t (p n) α β ≤ Qstp Ω s t (p n) α β xStar (U n) (V n) := by
    refine (lambda1Var_le_lambda1 hΩo hΩb hs0 hst ht1 hp1.le (by linarith) (by linarith)
      hxStarΩ).trans (lambda1_le_qstp hp0 ?_)
    obtain ⟨hX, hden1⟩ := (memSp_iff ..).mp hsp
    refine (memXstpStar_iff ..).mpr ⟨hX, mul_ne_zero (fun h0 ↦ ?_) (fun h0 ↦ ?_)⟩
    · rw [denomP1_apply, h0, zero_mul] at hden1; exact zero_ne_one hden1
    · rw [denomP1_apply, h0, abs_zero, Real.zero_rpow (by linarith : β (p n) ≠ 0), mul_zero]
        at hden1; exact zero_ne_one hden1
  rw [← hc_eq]; exact (Real.rpow_le_rpow (lambda1Var_pos hΩo hΩb hΩne hs0 hst ht1 hExp hp_ns).le
    hlam_le (one_div_nonneg.mpr hp0.le)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < c + ε)).mp hFn)

private theorem var_subseq_compact [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {s t θ M_lim : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {p M_seq : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hM_lim : Tendsto M_seq atTop (𝓝 M_lim))
    {u v : ℕ → Rn N → ℝ} {x_v : ℕ → Rn N}
    (hmin : ∀ᶠ n in atTop, MemXstp Ω s t (p n) (u n) (v n) ∧ denomVar Ω (p n) α β (u n) (v n) = 1 ∧
      (QstpVar Ω s t (p n) α β (u n) (v n)) ^ ((1 : ℝ) / p n) ≤ M_seq n ∧
      (∀ x, 0 ≤ u n x ∧ 0 ≤ v n x) ∧ x_v n ∈ Ω ∧ v n (x_v n) = supNorm (v n)) :
    ∃ (g : ℕ → ℕ) (uInf vInf : Rn N → ℝ) (xInf : Rn N), StrictMono g ∧ xInf ∈ Ω ∧
      Tendsto (fun k ↦ supNorm fun x ↦ u (g k) x - uInf x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ v (g k) x - vInf x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x_v (g k)) atTop (𝓝 xInf) ∧
      MemXstInfStarVar Ω s t uInf vInf ∧ (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧
      supNorm uInf ^ θ * supNorm vInf ^ (1 - θ) = 1 ∧ vInf xInf = supNorm vInf ∧
      holderSeminorm s uInf ≤ M_lim ∧ holderSeminorm t vInf ≤ M_lim := by
  have ht0 : 0 < t := hs0.trans_le hst; have hs1 : s < 1 := hst.trans_lt ht1
  let p₀ : ℝ := (N : ℝ) / s + 1; have hp₀ : (N : ℝ) / s < p₀ := by dsimp [p₀]; linarith
  have hev : ∀ᶠ n in atTop, p₀ ≤ p n ∧ 1 ≤ p n ∧ (p n) ^ ((1 : ℝ) / p n) ≤ 2 ∧
      M_seq n ≤ M_lim + 1 ∧ MemXstp Ω s t (p n) (u n) (v n) ∧ denomVar Ω (p n) α β (u n) (v n) = 1 ∧
      (QstpVar Ω s t (p n) α β (u n) (v n)) ^ ((1 : ℝ) / p n) ≤ M_seq n ∧
      (∀ x, 0 ≤ u n x ∧ 0 ≤ v n x) ∧ x_v n ∈ Ω ∧ v n (x_v n) = supNorm (v n) := by
    filter_upwards [hp.eventually (eventually_ge_atTop (max p₀ 1)),
      (tendsto_self_rpow_one_div.comp hp).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hM_lim.eventually (gt_mem_nhds (lt_add_one M_lim)), hmin] with n hn1 hn2 hn3 hn4
    exact ⟨(le_max_left _ _).trans hn1, (le_max_right _ _).trans hn1, hn2.le, hn3.le, hn4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have hM0 : 0 ≤ M_lim := ge_of_tendsto hM_lim (by
    filter_upwards [hp.eventually (eventually_gt_atTop 0), hmin] with n hpn hn
    exact (Real.rpow_nonneg (qstpVar_nonneg hpn α β _ _) _).trans hn.2.2.1)
  let M : ℝ := 2 * (M_lim + 1)
  have hUV_bdd : ∀ k, gagliardoReal s (p (N₀ + k)) (u (N₀ + k)) ≤ M ∧
      gagliardoReal t (p (N₀ + k)) (v (N₀ + k)) ≤ M := fun k ↦ by
    have hk := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
    have hq := hk.2.2.2.2.2.2.1; rw [QstpVar_apply, hk.2.2.2.2.2.1, div_one] at hq
    have hp2 := gagliardoReal_le_of_qstp_le (zero_lt_one.trans_le hk.2.1)
      (gagliardoReal_nonneg _ _ _) (gagliardoReal_nonneg _ _ _) (hq.trans hk.2.2.2.1)
    exact ⟨hp2.1.trans (mul_le_mul_of_nonneg_right hk.2.2.1 (by linarith)),
      hp2.2.trans (mul_le_mul_of_nonneg_right hk.2.2.1 (by linarith))⟩
  obtain ⟨φ, uInf, vInf, hφ, huInfC, hvInfC, hu_unif, hv_unif, hnn_inf⟩ := exists_var_unif_subseq
    hΩb hs0 hst ht1 hp₀ (fun k ↦ (hN₀ _ (Nat.le_add_right _ _)).1)
    (fun k ↦ ((memXstp_iff ..).mp (hN₀ _ (Nat.le_add_right _ _)).2.2.2.2.1).1)
    (fun k ↦ ((memXstp_iff ..).mp (hN₀ _ (Nat.le_add_right _ _)).2.2.2.2.1).2)
    (fun k ↦ (hUV_bdd k).1) (fun k ↦ (hUV_bdd k).2)
    (fun k ↦ (hN₀ _ (Nat.le_add_right _ _)).2.2.2.2.2.2.2.1)
  obtain ⟨xInf, -, φ₃, hφ₃, hx_lim⟩ := hΩb.isCompact_closure.tendsto_subseq
    (x := fun k ↦ x_v (N₀ + φ k))
    (fun k ↦ subset_closure (hN₀ _ (Nat.le_add_right _ _)).2.2.2.2.2.2.2.2.1)
  let g : ℕ → ℕ := fun k ↦ N₀ + φ (φ₃ k)
  have hg_mono : StrictMono g := fun _ _ h ↦ Nat.add_lt_add_left ((hφ.comp hφ₃) h) N₀
  have hu_unif_g := hu_unif.comp hφ₃.tendsto_atTop; have hv_unif_g := hv_unif.comp hφ₃.tendsto_atTop
  have hgk : ∀ k, N₀ ≤ g k := fun _ ↦ Nat.le_add_right _ _
  have huC : ∀ k, MemC0 Ω (u (g k)) :=
    fun k ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp (hN₀ _ (hgk k)).2.2.2.2.1).1).1
  have hvC : ∀ k, MemC0 Ω (v (g k)) :=
    fun k ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp (hN₀ _ (hgk k)).2.2.2.2.1).2).1
  obtain ⟨x₀, hx₀⟩ := hΩne
  obtain ⟨φb, hφ_supp, hφx₀, hφH, hφW, hφW0, -⟩ := exists_bump_in_domain hΩo hΩb ht0 ht1 hx₀
  have hφC0 : MemC0 Ω φb := ((memC0Holder_iff ..).mp hφH).1
  obtain ⟨_, hφ_asymp⟩ := lemma_asymp hΩo hΩb ht0 ht1 one_lt_two hφH hφW
  let q : ℕ → ℝ := fun k ↦ p (g k); have hq : Tendsto q atTop atTop := hp.comp hg_mono.tendsto_atTop
  let V' : ℕ → Rn N → ℝ := fun k x ↦ supNorm (v (g k)) * φb x
  let v' : Rn N → ℝ := fun x ↦ supNorm vInf * φb x
  have hV'C0 : ∀ k, MemC0 Ω (V' k) := fun k ↦ (memC0_iff ..).mpr
    ⟨continuous_const.mul ((memC0_iff ..).mp hφC0).1, fun x hx ↦ by dsimp [V']; rw [hφ_supp x hx,
      mul_zero]⟩
  have hv'C0 : MemC0 Ω v' := (memC0_iff ..).mpr
    ⟨continuous_const.mul ((memC0_iff ..).mp hφC0).1, fun x hx ↦ by dsimp [v']; rw [hφ_supp x hx,
      mul_zero]⟩
  have hsup_v_lim :=
    tendsto_supNorm_of_tendsto_supNorm hΩb (Eventually.of_forall hvC) hvInfC hv_unif_g
  have hV'_unif : Tendsto (fun k ↦ supNorm fun x ↦ V' k x - v' x) atTop (𝓝 0) := by
    simp_rw [show ∀ k, (fun x ↦ V' k x - v' x) = fun x ↦ (supNorm (v (g k)) - supNorm vInf) * φb x
      from fun k ↦ funext fun x ↦ by dsimp [V', v']; ring,
      supNorm_smul _ (bddAbove_range_abs_of_memC0 hΩb hφC0)]
    simpa only [sub_self, abs_zero, zero_mul] using
      ((hsup_v_lim.sub_const (supNorm vInf)).abs).mul_const (supNorm φb)
  have hF_liminf := thm2_liminf hΩo hΩb hs0 hs1 ht0 ht1 hExp hq (x₀ := x₀)
    huC hV'C0 huInfC hv'C0 hu_unif_g hV'_unif
  have hF_bdd : liminf (fun k ↦ Fp Ω s t (q k) α β x₀ (u (g k)) (V' k)) atTop < ⊤ := by
    let B : ℝ := max M ((supNorm vInf + 1) * (holderSeminorm t φb + 1))
    have hevF : ∀ᶠ k in atTop, Fp Ω s t (q k) α β x₀ (u (g k)) (V' k) ≤ ENNReal.ofReal B := by
      filter_upwards [hq.eventually (eventually_ge_atTop 2),
        (hφ_asymp.comp hq).eventually (gt_mem_nhds (lt_add_one (holderSeminorm t φb))),
        hsup_v_lim.eventually (gt_mem_nhds (lt_add_one (supNorm vInf)))] with k hqk hφg hsup_k
      have hqk0 : 0 < q k := zero_lt_two.trans_le hqk
      have hden1 : denomP1 Ω (q k) α β x₀ (u (g k)) (V' k) = 1 := by
        rw [denomP1_apply, show V' k x₀ = supNorm (v (g k)) by simp [V', hφx₀],
          abs_of_nonneg (supNorm_nonneg _)]
        simpa [denomVar_apply] using (hN₀ _ (hgk k)).2.2.2.2.2.1
      have hsp : MemSp Ω s t (q k) α β x₀ (u (g k)) (V' k) := (memSp_iff ..).mpr
        ⟨(memXstp_iff ..).mpr ⟨((memXstp_iff ..).mp (hN₀ _ (hgk k)).2.2.2.2.1).1,
          memW0sp_smul hqk0 _ (hφW0 ht0 ht1 (one_le_two.trans hqk))⟩, hden1⟩
      rw [Fp_of_memSp hsp, Qstp_apply, hden1, div_one]; refine ENNReal.ofReal_le_ofReal ?_
      have hgt : gagliardoReal t (q k) (V' k) ≤ (supNorm vInf + 1) * (holderSeminorm t φb + 1) := by
        rw [show V' k = fun x ↦ supNorm (v (g k)) * φb x from rfl, gagliardoReal_smul hqk0,
          abs_of_nonneg (supNorm_nonneg _)]
        exact mul_le_mul hsup_k.le hφg.le (gagliardoReal_nonneg _ _ _)
          (by linarith [supNorm_nonneg vInf])
      have hBu : gagliardoReal s (q k) (u (g k)) ≤ B :=
        (hUV_bdd (φ (φ₃ k))).1.trans (le_max_left _ _)
      have hBv : gagliardoReal t (q k) (V' k) ≤ B := hgt.trans (le_max_right _ _)
      have hB0 : 0 ≤ B := (gagliardoReal_nonneg _ _ _).trans hBu
      have hhalf : 1 / q k ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hqk
      have hsum : (1 / q k) * gagliardoReal s (q k) (u (g k)) ^ q k +
          (1 / q k) * gagliardoReal t (q k) (V' k) ^ q k ≤ B ^ q k := calc
        _ ≤ (1 / 2) * B ^ q k + (1 / 2) * B ^ q k := add_le_add
              (mul_le_mul hhalf (Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _) hBu hqk0.le)
                (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _) (by norm_num))
              (mul_le_mul hhalf (Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _) hBv hqk0.le)
                (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _) (by norm_num))
        _ = B ^ q k := by ring
      exact (Real.rpow_le_rpow (add_nonneg (mul_nonneg (one_div_nonneg.mpr hqk0.le)
        (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _)) (mul_nonneg (one_div_nonneg.mpr hqk0.le)
        (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _))) hsum
        (one_div_nonneg.mpr hqk0.le)).trans_eq
        (by rw [← Real.rpow_mul hB0, mul_one_div_cancel hqk0.ne', Real.rpow_one])
    exact (Filter.liminf_le_of_frequently_le' hevF.frequently).trans_lt ENNReal.ofReal_lt_top
  have hSInf : MemSInf Ω s t θ x₀ uInf v' := by
    by_contra hnot; rw [FInf_of_not_memSInf hnot] at hF_liminf
    exact absurd (lt_of_le_of_lt hF_liminf hF_bdd) (lt_irrefl ⊤)
  have hnorm_inf : supNorm uInf ^ θ * supNorm vInf ^ (1 - θ) = 1 := by
    have h := ((memSInf_iff ..).mp hSInf).2
    rwa [show v' x₀ = supNorm vInf by simp [v', hφx₀], abs_of_nonneg (supNorm_nonneg vInf)] at h
  have hsup_u_ne : supNorm uInf ≠ 0 := fun h0 ↦ by
    rw [h0, Real.zero_rpow ((isExponentPair_iff ..).mp hExp).1.ne', zero_mul] at hnorm_inf
    exact zero_ne_one hnorm_inf
  have hsup_v_ne : supNorm vInf ≠ 0 := fun h0 ↦ by
    rw [h0, Real.zero_rpow (sub_pos.mpr ((isExponentPair_iff ..).mp hExp).2.1).ne', mul_zero]
      at hnorm_inf; exact zero_ne_one hnorm_inf
  have hvInf_eq : vInf xInf = supNorm vInf := tendsto_eval_eq_supNorm hΩb (Eventually.of_forall hvC)
    hvInfC hv_unif_g hx_lim (Eventually.of_forall fun k ↦ (hN₀ _ (hgk k)).2.2.2.2.2.2.2.2.2)
  have hxInfΩ : xInf ∈ Ω := by
    by_contra hnot; rw [((memC0_iff ..).mp hvInfC).2 xInf hnot] at hvInf_eq
    exact hsup_v_ne hvInf_eq.symm
  have hHold_eps : ∀ ε > 0, (MemHolder s.toNNReal uInf ∧ holderSeminorm s uInf ≤ M_lim + ε) ∧
      (MemHolder t.toNNReal vInf ∧ holderSeminorm t vInf ≤ M_lim + ε) := fun ε hε ↦ by
    have hq_bdd : ∀ᶠ k in atTop, gagliardoReal s (q k) (u (g k)) ≤ M_lim + ε ∧
        gagliardoReal t (q k) (v (g k)) ≤ M_lim + ε := by
      have hm_lim : Tendsto (fun k ↦ (q k) ^ ((1 : ℝ) / q k) * M_seq (g k)) atTop (𝓝 M_lim) := by
        simpa only [Function.comp_def, one_mul] using
          (tendsto_self_rpow_one_div.comp hq).mul (hM_lim.comp hg_mono.tendsto_atTop)
      filter_upwards [hm_lim.eventually (gt_mem_nhds (lt_add_of_pos_right M_lim hε)),
        hq.eventually (eventually_gt_atTop 0)] with k hmk hqk
      have hq1 := (hN₀ _ (hgk k)).2.2.2.2.2.2.1
      rw [QstpVar_apply, (hN₀ _ (hgk k)).2.2.2.2.2.1, div_one] at hq1
      have hp2 := gagliardoReal_le_of_qstp_le hqk (gagliardoReal_nonneg _ _ _)
        (gagliardoReal_nonneg _ _ _) hq1
      exact ⟨hp2.1.trans hmk.le, hp2.2.trans hmk.le⟩
    exact ⟨holderSeminorm_le_liminf_gagliardo hΩb hs0 hs1 hq huC huInfC
        (by simpa [supNorm_apply, Function.comp_def] using hu_unif_g) (by linarith)
        (hq_bdd.mono fun _ h ↦ h.1) (Eventually.of_forall fun k ↦
          ((memW0sp_iff ..).mp ((memXstp_iff ..).mp (hN₀ _ (hgk k)).2.2.2.2.1).1).2),
      holderSeminorm_le_liminf_gagliardo hΩb ht0 ht1 hq hvC hvInfC
        (by simpa [supNorm_apply, Function.comp_def] using hv_unif_g) (by linarith)
        (hq_bdd.mono fun _ h ↦ h.2) (Eventually.of_forall fun k ↦
          ((memW0sp_iff ..).mp ((memXstp_iff ..).mp (hN₀ _ (hgk k)).2.2.2.2.1).2).2)⟩
  exact ⟨g, uInf, vInf, xInf, hg_mono, hxInfΩ, hu_unif_g, hv_unif_g, hx_lim,
    (memXstInfStarVar_iff ..).mpr ⟨(memXstInf_iff ..).mpr ⟨(memC0Holder_iff ..).mpr
      ⟨huInfC, (hHold_eps 1 zero_lt_one).1.1⟩, (memC0Holder_iff ..).mpr
      ⟨hvInfC, (hHold_eps 1 zero_lt_one).2.1⟩⟩, hsup_u_ne, hsup_v_ne⟩,
    hnn_inf, hnorm_inf, hvInf_eq, le_of_forall_pos_le_add fun ε hε ↦ (hHold_eps ε hε).1.2,
    le_of_forall_pos_le_add fun ε hε ↦ (hHold_eps ε hε).2.2⟩

/-- Eigenvalue convergence for $(P_\infty^1)$:
$\Lambda_1^{\mathrm{var}}(p_n)^{1/p_n} \to \Lambda_{1,\infty}^{\mathrm{var}}$
as $p_n \to \infty$. -/
theorem variation_lambda1_tendsto [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n ↦ (Lambda1Var Ω s t (p n) α β) ^ ((1 : ℝ) / p n)) atTop
      (𝓝 (Lambda1InfVar Ω s t θ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hup := lambda1Var_limsup_le hΩo hΩb hΩne hs0 hst ht1 hExp hp hε
  have hlow : ∀ᶠ n in atTop, Lambda1InfVar Ω s t θ - ε <
      (Lambda1Var Ω s t (p n) α β) ^ ((1 : ℝ) / p n) := by
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop
      (hnot.and_eventually (hp.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 1))))
    have hex : ∀ k, ∃ u v : Rn N → ℝ, MemXstp Ω s t (p (φ k)) u v ∧
        denomVar Ω (p (φ k)) α β u v = 1 ∧ (∀ x, 0 ≤ u x ∧ 0 ≤ v x) ∧
        (QstpVar Ω s t (p (φ k)) α β u v) ^ ((1 : ℝ) / p (φ k)) ≤
          Lambda1InfVar Ω s t θ - ε / 2 := fun k ↦ by
      have hp_ns : (N : ℝ) / s < p (φ k) := (le_max_left _ _).trans_lt (hφ_prop k).2
      have hp1 : 1 < p (φ k) := (le_max_right _ _).trans_lt (hφ_prop k).2
      have hlam_pos := lambda1Var_pos hΩo hΩb hΩne hs0 hst ht1 hExp hp_ns
      have hp_pos : 0 < p (φ k) := zero_lt_one.trans hp1
      have hle_lam : Lambda1Var Ω s t (p (φ k)) α β ≤ (Lambda1InfVar Ω s t θ - ε) ^ p (φ k) := by
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hlam_pos.le _) (not_lt.mp (hφ_prop k).1)
          hp_pos.le
        rwa [← Real.rpow_mul hlam_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h2
      have hnn : 0 ≤ Lambda1InfVar Ω s t θ - ε := by
        have := Real.rpow_pos_of_pos hlam_pos (1 / p (φ k)); linarith [not_lt.mp (hφ_prop k).1]
      have hlt_pow : Lambda1Var Ω s t (p (φ k)) α β < (Lambda1InfVar Ω s t θ - ε / 2) ^ p (φ k) :=
        hle_lam.trans_lt (Real.rpow_lt_rpow hnn (by linarith) hp_pos)
      obtain ⟨u, v, hX, hden, hnn_uv, hq⟩ := exists_var_near_minimizer hΩo hΩb hΩne hs0 hst ht1
        hExp hp_ns (sub_pos.mpr hlt_pow)
      have hnn2 : 0 ≤ Lambda1InfVar Ω s t θ - ε / 2 := by linarith
      have hq_le : QstpVar Ω s t (p (φ k)) α β u v ≤
          (Lambda1InfVar Ω s t θ - ε / 2) ^ p (φ k) := by linarith
      exact ⟨u, v, hX, hden, hnn_uv, (Real.rpow_le_rpow (qstpVar_nonneg hp_pos α β u v)
        hq_le (one_div_nonneg.mpr hp_pos.le)).trans_eq
        (by rw [← Real.rpow_mul hnn2, mul_one_div_cancel hp_pos.ne', Real.rpow_one])⟩
    choose u v hX hden hnn hq using hex
    have hx_ex : ∀ k, ∃ x_v ∈ Ω, v k x_v = supNorm (v k) := fun k ↦ by
      have hvC := ((memW0sp_iff ..).mp ((memXstp_iff ..).mp (hX k)).2).1
      obtain ⟨x_v, _, hx_eq⟩ := exists_supNorm_attained hΩb hΩne hvC
      have hsup_pos : 0 < supNorm (v k) := supNorm_pos_of_ne_zero fun h0 ↦ by
        obtain ⟨_, hβ1, _⟩ := ((isExponentPair_iff ..).mp hExp).2.2.1 (p (φ k))
          ((le_max_left _ _).trans_lt (hφ_prop k).2)
        have hdk := hden k
        rw [denomVar_apply, h0, Real.zero_rpow (by linarith : β (p (φ k)) ≠ 0), mul_zero] at hdk
        exact zero_ne_one hdk
      have hxΩ : x_v ∈ Ω := by
        by_contra hnot; rw [((memC0_iff ..).mp hvC).2 x_v hnot, abs_zero] at hx_eq; linarith
      exact ⟨x_v, hxΩ, by rwa [← abs_of_nonneg (hnn k x_v).2]⟩
    choose x_v hx_vΩ hvx using hx_ex
    obtain ⟨_, uInf, vInf, _, _, _, _, _, _, hXInf, _, hnorm1, _, hsu_le, hsv_le⟩ :=
      var_subseq_compact hΩo hΩb hΩne hs0 hst ht1 hExp (hp.comp hφ_mono.tendsto_atTop)
        tendsto_const_nhds (Eventually.of_forall fun k ↦ ⟨hX k, hden k, hq k, hnn k, hx_vΩ k,
          hvx k⟩)
    have hG_ge := lambda1InfVar_le_gInfVar (θ := θ) hXInf
    rw [GInfVar_apply, hnorm1, div_one] at hG_ge; linarith [max_le hsu_le hsv_le]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hup.and hlow)
  exact ⟨N₀, fun n hn ↦ by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [(hN₀ n hn).1],
    by linarith [(hN₀ n hn).2]⟩⟩

/-- Theorem 3 for $(P_\infty^1)$: subsequence compactness, limiting normalization, and sharp
Hölder and boundary-distance bounds. -/
theorem variation_thm3 [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {p : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) {u v : ℕ → Rn N → ℝ} {x_v : ℕ → Rn N}
    (hmin : ∀ᶠ n in atTop,
      MemXstp Ω s t (p n) (u n) (v n) ∧ denomVar Ω (p n) α β (u n) (v n) = 1 ∧
      QstpVar Ω s t (p n) α β (u n) (v n) = Lambda1Var Ω s t (p n) α β ∧
      (∀ x, 0 ≤ u n x ∧ 0 ≤ v n x) ∧ x_v n ∈ Ω ∧ v n (x_v n) = supNorm (v n)) :
    ∃ (g : ℕ → ℕ) (uInf vInf : Rn N → ℝ) (xInf : Rn N),
      StrictMono g ∧ xInf ∈ Ω ∧
      Tendsto (fun k ↦ supNorm fun x ↦ u (g k) x - uInf x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ v (g k) x - vInf x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x_v (g k)) atTop (𝓝 xInf) ∧
      MemXstInfStarVar Ω s t uInf vInf ∧ (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧
      supNorm uInf ^ θ * supNorm vInf ^ (1 - θ) = 1 ∧
      GInfVar s t θ uInf vInf = Lambda1InfVar Ω s t θ ∧ vInf xInf = supNorm vInf ∧
      holderSeminorm s uInf ≤ Lambda1InfVar Ω s t θ ∧
      holderSeminorm t vInf ≤ Lambda1InfVar Ω s t θ ∧
      (∀ x, uInf x ≤ inradius Ω ^ (-(s * θ + (1 - θ) * t)) * distBoundary Ω x ^ s) ∧
      (∀ x, vInf x ≤ inradius Ω ^ (-(s * θ + (1 - θ) * t)) * distBoundary Ω x ^ t) := by
  obtain ⟨hθ0, hθ1, _, _⟩ := (isExponentPair_iff N s α β θ).mp hExp
  have hΩne : Ω.Nonempty := by obtain ⟨n, hn⟩ := hmin.exists; exact ⟨x_v n, hn.2.2.2.2.1⟩
  have hΛ_eq := lambda1InfVar_eq hΩo hΩb hΩne hs0 hst ht1 hθ0 hθ1
  obtain ⟨g, uInf, vInf, xInf, hg, hxInf, hu_unif, hv_unif, hx_lim, hXInf, hnn, hnorm1, hv_eq,
    hsu_le, hsv_le⟩ := var_subseq_compact hΩo hΩb hΩne hs0 hst ht1 hExp hp
    (variation_lambda1_tendsto hΩo hΩb hΩne hs0 hst ht1 hExp hp)
    (hmin.mono fun n hn ↦ ⟨hn.1, hn.2.1, hn.2.2.1 ▸ le_rfl, hn.2.2.2⟩)
  have hG_eq : GInfVar s t θ uInf vInf = Lambda1InfVar Ω s t θ := le_antisymm
    (by rw [GInfVar_apply, hnorm1, div_one]; exact max_le hsu_le hsv_le)
    (lambda1InfVar_le_gInfVar (θ := θ) hXInf)
  have hR_eq : Lambda1InfVar Ω s t θ = inradius Ω ^ (-(s * θ + (1 - θ) * t)) := by
    rw [hΛ_eq, one_div, Real.rpow_neg (inradius_pos hΩo hΩb hΩne).le]
  have huH := ((memXstInf_iff ..).mp ((memXstInfStarVar_iff ..).mp hXInf).1).1
  have hvH := ((memXstInf_iff ..).mp ((memXstInfStarVar_iff ..).mp hXInf).1).2
  exact ⟨g, uInf, vInf, xInf, hg, hxInf, hu_unif, hv_unif, hx_lim, hXInf, hnn, hnorm1, hG_eq,
    hv_eq, hsu_le, hsv_le,
    fun x ↦ (le_abs_self _).trans ((abs_le_holderSeminorm_mul_distBoundary hΩo hΩb hs0 huH x).trans
      (mul_le_mul_of_nonneg_right (hsu_le.trans_eq hR_eq)
        (Real.rpow_nonneg (distBoundary_nonneg Ω x) _))),
    fun x ↦ (le_abs_self _).trans ((abs_le_holderSeminorm_mul_distBoundary hΩo hΩb
      (hs0.trans_le hst) hvH x).trans (mul_le_mul_of_nonneg_right (hsv_le.trans_eq hR_eq)
        (Real.rpow_nonneg (distBoundary_nonneg Ω x) _)))⟩

/-- Theorem 4 for $(P_\infty^1)$: $(u_\infty, v_\infty, x_\infty)$ satisfy the limiting viscosity
PDE system. -/
theorem variation_thm4 [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {p : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    {u v : ℕ → Rn N → ℝ} {x_v : ℕ → Rn N} {uInf vInf : Rn N → ℝ} {xInf : Rn N}
    (hxInf : xInf ∈ Ω) (huInf : MemC0 Ω uInf) (hvInf : MemC0 Ω vInf)
    (hunif_u : Tendsto (fun k ↦ supNorm fun x ↦ u (g k) x - uInf x) atTop (𝓝 0))
    (hunif_v : Tendsto (fun k ↦ supNorm fun x ↦ v (g k) x - vInf x) atTop (𝓝 0))
    (hx_lim : Tendsto (fun k ↦ x_v (g k)) atTop (𝓝 xInf))
    (hsol : ∀ᶠ n in atTop,
      (∀ x, 0 ≤ u n x ∧ 0 ≤ v n x) ∧ x_v n ∈ Ω ∧ v n (x_v n) = supNorm (v n) ∧
      IsWeakSolP1 Ω s t (p n) α β (x_v n) (Lambda1Var Ω s t (p n) α β) (u n) (v n)) :
    IsViscSol Ω Ω
      (fun φ x ↦ max (LInf s φ x)
        (LInfMinus s φ x + Lambda1InfVar Ω s t θ * |uInf x| ^ θ * supNorm vInf ^ (1 - θ)))
      (fun _ ↦ 0) uInf ∧
    IsViscSupersol Ω Ω (LInf t) (fun _ ↦ 0) vInf ∧
    IsViscSol Ω (Ω \ {xInf}) (LInf t) (fun _ ↦ 0) vInf := by
  have ht0 : 0 < t := hs0.trans_le hst; have hs1 : s < 1 := hst.trans_lt ht1
  obtain ⟨hθ0, hθ1, hαβ_all, hα_div⟩ := (isExponentPair_iff N s α β θ).mp hExp
  have hΩne : Ω.Nonempty := ⟨xInf, hxInf⟩
  let q : ℕ → ℝ := fun k ↦ p (g k); have hq : Tendsto q atTop atTop := hp.comp hg
  have hΛ_lim := (variation_lambda1_tendsto hΩo hΩb hΩne hs0 hst ht1 hExp hp).comp hg
  have hsol_g := hg.eventually hsol
  have huC : ∀ᶠ k in atTop, MemC0 Ω (u (g k)) := hsol_g.mono fun _ hk ↦
    ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((isWeakSolP1_def ..).mp hk.2.2.2).1).1).1
  have hvC : ∀ᶠ k in atTop, MemC0 Ω (v (g k)) := hsol_g.mono fun _ hk ↦
    ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((isWeakSolP1_def ..).mp hk.2.2.2).1).2).1
  have hsup_v := tendsto_supNorm_of_tendsto_supNorm hΩb hvC hvInf hunif_v
  let c : ℕ → Rn N → ℝ := fun k x ↦ Lambda1Var Ω s t (q k) α β * α (q k) *
    |u (g k) x| ^ (α (q k) - 1) * supNorm (v (g k)) ^ (β (q k))
  let cInf : Rn N → ℝ := fun x ↦ Lambda1InfVar Ω s t θ * |uInf x| ^ θ * supNorm vInf ^ (1 - θ)
  have hu_visc : IsViscSol Ω Ω (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x + cInf x))
      (fun _ ↦ 0) uInf := by
    refine visc_limit_eigenvalue hΩo hΩb hΩo Subset.rfl hs0 hs1 hq huInf
      (by simpa [supNorm_apply] using hunif_u) (c := c) ?_ (fun x _ ↦ by
        dsimp [cInf]; rw [lambda1InfVar_eq hΩo hΩb hΩne hs0 hst ht1 hθ0 hθ1]
        have := inradius_nonneg Ω; have := supNorm_nonneg vInf; positivity)
      (Continuous.continuousOn ((continuous_const.mul ((((memC0_iff ..).mp huInf).1.abs).rpow_const
        fun _ ↦ Or.inr hθ0.le)).mul continuous_const)) ?_ ?_
    · filter_upwards [hq.eventually (eventually_gt_atTop ((N : ℝ) / s))] with k hqk x _
      obtain ⟨hα1, _, _⟩ := hαβ_all (q k) hqk
      have := (lambda1Var_pos hΩo hΩb hΩne hs0 hst ht1 hExp hqk).le
      dsimp [c]; exact mul_nonneg (mul_nonneg (mul_nonneg this (by linarith)) (by positivity))
        (Real.rpow_nonneg (supNorm_nonneg _) _)
    · intro z z₀ _ hz
      have h1 := tendsto_rpow_inv_sub_one (hq.eventually (eventually_gt_atTop ((N : ℝ) / s)) |>.mono
        fun k hqk ↦ (lambda1Var_pos hΩo hΩb hΩne hs0 hst ht1 hExp hqk).le) hΛ_lim hq
      have h2 : Tendsto (fun k ↦ α (q k) ^ (1 / (q k - 1))) atTop (𝓝 1) := by
        have hqp := tendsto_rpow_inv_sub_one (hq.eventually (eventually_gt_atTop 0) |>.mono
          fun _ hk ↦ hk.le) (tendsto_self_rpow_one_div.comp hq) hq
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hqp
          (Eventually.mono (hq.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 1))) fun k hk ↦
            Real.one_le_rpow ((hαβ_all (q k) ((le_max_left _ _).trans_lt hk)).1).le
              (by have := (le_max_right _ _).trans_lt hk; positivity))
          (Eventually.mono (hq.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 1))) fun k hk ↦ by
            obtain ⟨hα1, hβ1, hsum⟩ := hαβ_all (q k) ((le_max_left _ _).trans_lt hk)
            exact Real.rpow_le_rpow (by linarith) (by linarith)
              (by have := (le_max_right _ _).trans_lt hk; positivity))
      have hu_pt : Tendsto (fun k ↦ |u (g k) (z k)|) atTop (𝓝 |uInf z₀|) := by
        have hcont : Tendsto (fun k ↦ |uInf (z k) - uInf z₀|) atTop (𝓝 0) := by
          simpa only [Function.comp_def, sub_self, abs_zero] using
            (((((memC0_iff ..).mp huInf).1.tendsto z₀).comp hz).sub_const (uInf z₀)).abs
        have h0 : Tendsto (fun k ↦ |u (g k) (z k) - uInf z₀|) atTop (𝓝 0) :=
          squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (huC.mono fun k hk ↦ (abs_sub_le (u (g k) (z k)) (uInf (z k)) (uInf z₀)).trans
              (add_le_add (abs_le_supNorm_of_memC0 hΩb (memC0_sub hk huInf) (z k)) le_rfl))
            (by simpa only [add_zero] using hunif_u.add hcont)
        exact (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)).abs
      have hαq : Tendsto (fun k ↦ (α (q k) - 1) / q k) atTop (𝓝 θ) := by
        have hsub := (hα_div.comp hq).sub (tendsto_const_nhds.div_atTop hq (a := (1 : ℝ)))
        rw [sub_zero] at hsub
        exact hsub.congr' (Eventually.mono (hq.eventually (eventually_gt_atTop 0)) fun k _ ↦ by
          dsimp only [Function.comp_def]; rw [← sub_div])
      have hβq : Tendsto (fun k ↦ β (q k) / q k) atTop (𝓝 (1 - θ)) := by
        have hE := (isExponentPair_iff N s α β θ).mp hExp
        refine (tendsto_const_nhds.sub (hE.2.2.2.comp hq)).congr' ?_
        filter_upwards [hq.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 0))] with k hk
        have hsum := (hE.2.2.1 (q k) ((le_max_left _ _).trans_lt hk)).2.2
        dsimp only [Function.comp_def]
        rw [show β (q k) = q k - α (q k) by linarith, sub_div,
          div_self ((le_max_right _ _).trans_lt hk).ne']
      have h3 := tendsto_rpow_div_sub_one
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hu_pt hq hαq hθ0
      have h4 := tendsto_rpow_div_sub_one (Eventually.of_forall fun _ ↦ supNorm_nonneg _)
        hsup_v hq hβq (sub_pos.mpr hθ1)
      have hprod := ((h1.mul h2).mul h3).mul h4; rw [mul_one] at hprod
      refine hprod.congr' (Eventually.mono
        (hq.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 1))) fun k hk ↦ ?_)
      obtain ⟨hα1, _, _⟩ := hαβ_all (q k) ((le_max_left _ _).trans_lt hk)
      have hlam0 := (lambda1Var_pos
        hΩo hΩb hΩne hs0 hst ht1 hExp ((le_max_left _ _).trans_lt hk)).le
      dsimp [c]
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hlam0 (by linarith)) (by positivity))
        (Real.rpow_nonneg (supNorm_nonneg _) _),
        Real.mul_rpow (mul_nonneg hlam0 (by linarith)) (by positivity),
        Real.mul_rpow hlam0 (by linarith)]
    · filter_upwards [hsol_g, hq.eventually (eventually_gt_atTop (max ((N : ℝ) / s) (1 / (1 - s))))]
        with k hk hqk
      obtain ⟨hα1, _, _⟩ := hαβ_all (q k) ((le_max_left _ _).trans_lt hqk)
      obtain ⟨hX, hweak⟩ := (isWeakSolP1_def ..).mp hk.2.2.2
      have huW := ((memXstp_iff ..).mp hX).1
      refine isViscSol_of_weak_eq hΩo hΩb hΩo Subset.rfl hs0 hs1
        ((le_max_right _ _).trans_lt hqk) huW
        (Continuous.continuousOn ((continuous_const.mul ((((memC0_iff ..).mp
          ((memW0sp_iff ..).mp huW).1).1.abs).rpow_const fun _ ↦ Or.inr (by linarith))).mul
          continuous_const)) fun ψ hψ _ ↦ ?_
      have hp1 := hweak ψ (fun _ ↦ 0) ((memXstp_iff ..).mpr ⟨hψ, memW0sp_zero (by linarith)⟩)
      rw [fracPLapPairing_zero_right, add_zero] at hp1; simp only [mul_zero, add_zero] at hp1
      rw [hp1, hk.2.2.1, abs_of_nonneg (supNorm_nonneg _)]
      have hcongr : ∫ x in Ω, signedPow (α (q k)) (u (g k) x) * ψ x =
          ∫ x in Ω, |u (g k) x| ^ (α (q k) - 1) * ψ x :=
        setIntegral_congr_fun hΩo.measurableSet fun x _ ↦ by
          rcases (hk.1 x).1.eq_or_lt with hu0 | hu_pos
          · simp [← hu0, Real.zero_rpow (by linarith : α (q k) - 1 ≠ 0)]
          · rw [signedPow_of_pos hu_pos, abs_of_pos hu_pos]
      rw [hcongr, ← integral_const_mul (α (q k)),
        ← integral_mul_const (supNorm (v (g k)) ^ β (q k)),
        ← integral_const_mul (Lambda1Var Ω s t (q k) α β)]
      refine setIntegral_congr_fun hΩo.measurableSet fun x _ ↦ ?_; dsimp [c]; ring
  have hv_punct : IsViscSol Ω (Ω \ {xInf}) (LInf t) (fun _ ↦ 0) vInf := by
    have hloc : ∀ z₀ ∈ Ω \ {xInf}, ∃ U : Set (Rn N), IsOpen U ∧ U ⊆ Ω ∧ z₀ ∈ U ∧
        IsViscSol Ω U (LInf t) (fun _ ↦ 0) vInf := fun z₀ hz₀ ↦ by
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hΩo z₀ hz₀.1
      let r : ℝ := min r₁ (dist z₀ xInf / 2)
      have hr : 0 < r := lt_min hr₁ (half_pos (dist_pos.mpr fun h ↦ hz₀.2 (by simpa using h)))
      have hUΩ : ball z₀ r ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hball₁
      refine ⟨ball z₀ r, isOpen_ball, hUΩ, mem_ball_self hr,
        visc_limit_harmonic hΩo hΩb isOpen_ball hUΩ ht0 ht1 hq hvInf
          (by simpa [supNorm_apply] using hunif_v) ?_⟩
      filter_upwards [hsol_g, hx_lim.eventually (Metric.ball_mem_nhds xInf hr),
        hq.eventually (eventually_gt_atTop (1 / (1 - t)))] with k hk hxk hqk
      have hx_out : x_v (g k) ∉ ball z₀ r := fun hmem ↦ by
        have h1 : dist z₀ (x_v (g k)) < r := by simpa [mem_ball, dist_comm] using hmem
        have h2 : dist (x_v (g k)) xInf < r := by simpa [mem_ball] using hxk
        have h3 : 2 * r ≤ dist z₀ xInf := by
          dsimp [r]; linarith [min_le_right r₁ (dist z₀ xInf / 2)]
        linarith [dist_triangle z₀ (x_v (g k)) xInf]
      obtain ⟨hX, hweak⟩ := (isWeakSolP1_def ..).mp hk.2.2.2
      simpa only [neg_zero] using isViscSol_of_weak_eq hΩo hΩb isOpen_ball hUΩ ht0 ht1 hqk
        ((memXstp_iff ..).mp hX).2 (continuousOn_const (c := (0 : ℝ))) fun ψ hψ hψU ↦ by
          have hp1 := hweak (fun _ ↦ 0) ψ ((memXstp_iff ..).mpr
            ⟨memW0sp_zero (by have := (div_pos one_pos (sub_pos.mpr ht1)).trans hqk; linarith), hψ⟩)
          rw [fracPLapPairing_zero_right, zero_add] at hp1
          simp only [mul_zero, integral_zero, zero_mul, zero_add, hψU _ hx_out] at hp1
          dsimp only [q]; simp [hp1]
    refine (isViscSol_iff ..).mpr ⟨(isViscSupersol_def ..).mpr ⟨hvInf,
      fun z₀ hz₀ φ hφ hφz hφle ↦ ?_⟩, (isViscSubsol_def ..).mpr ⟨hvInf,
        fun z₀ hz₀ φ hφ hφz hφge ↦ ?_⟩⟩
    · obtain ⟨U, _, _, hzU, hUsol⟩ := hloc z₀ hz₀
      exact ((isViscSupersol_def ..).mp ((isViscSol_iff ..).mp hUsol).1).2 z₀ hzU φ hφ hφz hφle
    · obtain ⟨U, _, _, hzU, hUsol⟩ := hloc z₀ hz₀
      exact ((isViscSubsol_def ..).mp ((isViscSol_iff ..).mp hUsol).2).2 z₀ hzU φ hφ hφz hφge
  have hvInf_eq : vInf xInf = supNorm vInf :=
    tendsto_eval_eq_supNorm hΩb hvC hvInf hunif_v hx_lim (hsol_g.mono fun _ hk ↦ hk.2.2.1)
  have hv_super : IsViscSupersol Ω Ω (LInf t) (fun _ ↦ 0) vInf := by
    refine (isViscSupersol_def ..).mpr ⟨hvInf, fun z₀ hz₀ φ hφ hφz hφle ↦ ?_⟩
    by_cases hzx : z₀ = xInf
    · subst hzx
      have hne : {y : Rn N | y ≠ z₀}.Nonempty :=
        ⟨z₀ + EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ 1, by simp⟩
      have hnonpos : ∀ y ∈ {y : Rn N | y ≠ z₀}, (φ y - φ z₀) / ‖z₀ - y‖ ^ t ≤ 0 := fun y _ ↦
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hφle y).trans (by
          rw [hφz, hvInf_eq]; exact (le_abs_self _).trans (abs_le_supNorm_of_memC0 hΩb hvInf y))))
          (Real.rpow_nonneg (norm_nonneg _) _)
      have hplus : LInfPlus t φ z₀ ≤ 0 := by
        rw [LInfPlus_def]; exact csSup_le (hne.image _) (fun _ ⟨y, hy, h⟩ ↦ h ▸ hnonpos y hy)
      obtain ⟨L, M, hL, hM⟩ := isC01_exists_lip_bound hφ
      let B : ℝ := max (max L 0) (2 * max M 0)
      have hB_nonneg : 0 ≤ B := le_max_of_le_left (le_max_right L 0)
      have hbdd : BddBelow ((fun y ↦ (φ y - φ z₀) / ‖z₀ - y‖ ^ t) '' {y : Rn N | y ≠ z₀}) := by
        refine ⟨-B, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have hd : 0 < ‖z₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
        have hnum : -(φ y - φ z₀) ≤ B * ‖z₀ - y‖ ^ t := by
          rcases le_total ‖z₀ - y‖ 1 with hle | hge
          · have h1 : -(φ y - φ z₀) ≤ max L 0 * ‖z₀ - y‖ := by
              calc
                -(φ y - φ z₀) ≤ |φ y - φ z₀| := neg_le_abs _
                _ ≤ L * ‖y - z₀‖ := hL y z₀
                _ = L * ‖z₀ - y‖ := by rw [norm_sub_rev]
                _ ≤ max L 0 * ‖z₀ - y‖ := mul_le_mul_of_nonneg_right (le_max_left L 0) hd.le
            have hp : ‖z₀ - y‖ ≤ ‖z₀ - y‖ ^ t := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hd.le hle ht0.le ht1.le
            calc
              -(φ y - φ z₀) ≤ max L 0 * ‖z₀ - y‖ := h1
              _ ≤ B * ‖z₀ - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le
              _ ≤ B * ‖z₀ - y‖ ^ t := mul_le_mul_of_nonneg_left hp hB_nonneg
          · have h1 : -(φ y - φ z₀) ≤ 2 * max M 0 := by
              have hyM : |φ y| ≤ max M 0 := (hM y).trans (le_max_left M 0)
              have hzM : |φ z₀| ≤ max M 0 := (hM z₀).trans (le_max_left M 0)
              calc
                -(φ y - φ z₀) ≤ |φ y - φ z₀| := neg_le_abs _
                _ ≤ |φ y| + |φ z₀| := abs_sub _ _
                _ ≤ 2 * max M 0 := by linarith
            calc
              -(φ y - φ z₀) ≤ 2 * max M 0 := h1
              _ ≤ B := le_max_right _ _
              _ = B * 1 := (mul_one B).symm
              _ ≤ B * ‖z₀ - y‖ ^ t :=
                mul_le_mul_of_nonneg_left (Real.one_le_rpow hge ht0.le) hB_nonneg
        dsimp only
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hd t)]
        linarith
      obtain ⟨y₀, hy₀⟩ := hne
      have hminus : LInfMinus t φ z₀ ≤ 0 := by
        rw [LInfMinus_def]; exact (csInf_le hbdd ⟨_, hy₀, rfl⟩).trans (hnonpos y₀ hy₀)
      rw [LInf_def]; linarith
    · exact ((isViscSupersol_def ..).mp ((isViscSol_iff ..).mp hv_punct).1).2 z₀ ⟨hz₀, hzx⟩
        φ hφ hφz hφle
  exact ⟨hu_visc, hv_super, hv_punct⟩

/-- End-to-end Remark 7 variation (`P^1_∞`, `main.tex:725-735`): constructs the normalized
minimizers $(u_n, v_n)$ and their unique maximum points $x_{v_n}$ from `variation_thm1`, extracts
convergent subsequences via `variation_thm3`, and proves they satisfy the limiting viscosity PDE
system via `variation_thm4`. -/
theorem variation_thm4_exists [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩconn : IsConnected Ω) {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    ∃ (g : ℕ → ℕ) (u v : ℕ → Rn N → ℝ) (x_v : ℕ → Rn N) (uInf vInf : Rn N → ℝ) (xInf : Rn N),
      StrictMono g ∧ xInf ∈ Ω ∧
      (∀ᶠ n in atTop,
        MemXstp Ω s t (p n) (u n) (v n) ∧ denomVar Ω (p n) α β (u n) (v n) = 1 ∧
        QstpVar Ω s t (p n) α β (u n) (v n) = Lambda1Var Ω s t (p n) α β ∧
        (∀ x, 0 ≤ u n x ∧ 0 ≤ v n x) ∧ (∀ x ∈ Ω, 0 < u n x ∧ 0 < v n x) ∧
        x_v n ∈ Ω ∧ v n (x_v n) = supNorm (v n) ∧
        IsWeakSolP1 Ω s t (p n) α β (x_v n) (Lambda1Var Ω s t (p n) α β) (u n) (v n)) ∧
      Tendsto (fun n ↦ (Lambda1Var Ω s t (p n) α β) ^ ((1 : ℝ) / p n)) atTop
        (𝓝 (Lambda1InfVar Ω s t θ)) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ u (g k) x - uInf x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ v (g k) x - vInf x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x_v (g k)) atTop (𝓝 xInf) ∧
      (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧
      supNorm uInf ^ θ * supNorm vInf ^ (1 - θ) = 1 ∧
      vInf xInf = supNorm vInf ∧
      IsViscSol Ω Ω
        (fun φ x ↦ max (LInf s φ x)
          (LInfMinus s φ x + Lambda1InfVar Ω s t θ * |uInf x| ^ θ * supNorm vInf ^ (1 - θ)))
        (fun _ ↦ 0) uInf ∧
      IsViscSupersol Ω Ω (LInf t) (fun _ ↦ 0) vInf ∧
      IsViscSol Ω (Ω \ {xInf}) (LInf t) (fun _ ↦ 0) vInf := by
  classical
  have hex : ∀ n : ℕ, ∃ (u v : Rn N → ℝ) (x_v : Rn N), ((N : ℝ) / s < p n →
      MemXstp Ω s t (p n) u v ∧ denomVar Ω (p n) α β u v = 1 ∧
      QstpVar Ω s t (p n) α β u v = Lambda1Var Ω s t (p n) α β ∧
      (∀ x, 0 ≤ u x ∧ 0 ≤ v x) ∧ (∀ x ∈ Ω, 0 < u x ∧ 0 < v x) ∧
      x_v ∈ Ω ∧ v x_v = supNorm v ∧
      IsWeakSolP1 Ω s t (p n) α β x_v (Lambda1Var Ω s t (p n) α β) u v) := fun n ↦ by
    by_cases h : (N : ℝ) / s < p n
    · obtain ⟨_, u, v, x_v, hx_v, hX, hden, hq, hnn, hpos, hsup, _, _, hweak⟩ :=
        variation_thm1 hΩo hΩb hΩconn hs0 hst ht1 hExp h
      exact ⟨u, v, x_v, fun _ ↦ ⟨hX, hden, hq, hnn, hpos, hx_v, hsup, hweak⟩⟩
    · exact ⟨0, 0, 0, fun h' ↦ absurd h' h⟩
  choose u v x_v h_n using hex
  have hev : ∀ᶠ n in atTop,
      MemXstp Ω s t (p n) (u n) (v n) ∧ denomVar Ω (p n) α β (u n) (v n) = 1 ∧
      QstpVar Ω s t (p n) α β (u n) (v n) = Lambda1Var Ω s t (p n) α β ∧
      (∀ x, 0 ≤ u n x ∧ 0 ≤ v n x) ∧ (∀ x ∈ Ω, 0 < u n x ∧ 0 < v n x) ∧
      x_v n ∈ Ω ∧ v n (x_v n) = supNorm (v n) ∧
      IsWeakSolP1 Ω s t (p n) α β (x_v n) (Lambda1Var Ω s t (p n) α β) (u n) (v n) :=
    (hp.eventually (eventually_gt_atTop ((N : ℝ) / s))).mono fun n hn ↦ h_n n hn
  obtain ⟨g, uInf, vInf, xInf, hg, hxInf, hu_u, hv_u, hx_lim, hXInf, hnnInf, hnorm1,
    _, hvInf_eq, _⟩ := variation_thm3 hΩo hΩb hs0 hst ht1 hExp hp
      (hev.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
  have huInfC := ((memC0Holder_iff ..).mp ((memXstInf_iff ..).mp
    ((memXstInfStarVar_iff ..).mp hXInf).1).1).1
  have hvInfC := ((memC0Holder_iff ..).mp ((memXstInf_iff ..).mp
    ((memXstInfStarVar_iff ..).mp hXInf).1).2).1
  obtain ⟨hu_visc, hv_super, hv_punct⟩ := variation_thm4 hΩo hΩb hs0 hst ht1 hExp hp
    hg.tendsto_atTop hxInf huInfC hvInfC hu_u hv_u hx_lim
    (hev.mono fun _ h ↦ ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
  exact ⟨g, u, v, x_v, uInf, vInf, xInf, hg, hxInf, hev,
    variation_lambda1_tendsto hΩo hΩb hΩconn.nonempty hs0 hst ht1 hExp hp,
    hu_u, hv_u, hx_lim, hnnInf, hnorm1, hvInf_eq, hu_visc, hv_super, hv_punct⟩

end

end Papers.arxiv_2304_00315
