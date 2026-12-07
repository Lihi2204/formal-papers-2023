module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the regularization of
   sequences and associated weight functions", arXiv:2307.07902 (v3),
   https://arxiv.org/abs/2307.07902, DOI: https://doi.org/10.36045/j.bbms.230808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2307_07902.WeightSequences
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Associated Weight Functions, Young Conjugate, and Komatsu's Setting

Formalization of Sections 2.4 and 2.5 (including Remark 2.3) of Gerhard Schindl, *"On the
regularization of sequences and associated weight functions"* (`arXiv:2307.07902v3`), under
standard Lean axioms.

## Main declarations

* Basic properties of `associatedFun` and `youngConjugate` (Section 2.4):
  `exp_associatedFun_eq_iSup`, `associatedFun_zero`, `associatedFun_nonneg`,
  `associatedFun_ne_bot`, `associatedFun_eq_associatedFun_div_zero`, `monotoneOn_associatedFun`,
  `tendsto_associatedFun_atTop`, `convex_domain_youngConjugate`, `convexOn_youngConjugate_toReal`,
  `youngConjugate_eq_iSup_nonneg`.
* Komatsu's setting (`M_ι > 0`) and Lemma 2.2 (Section 2.5):
  `liminf_div_zero_rpow_inv_eq_weightRootLiminf`, `weightRootInf_le_weightRootLiminf`,
  `weightRootLiminf_pos_iff`, `associatedFun_eq_zero_of_le_weightRootInf`,
  `associatedFun_eq_top_of_weightRootLiminf_lt`, `associatedFun_lt_top_of_isProperWeight`,
  `isProperWeight_iff_associatedFun_lt_top`, `youngConjugate_associatedFun_ne_bot`,
  `youngConjugate_associatedFun_ne_top`, `convexOn_youngConjugate_associatedFun_Ici`.
* Extreme examples (Remark 2.3): `associatedFun_pow_eq_zero`, `associatedFun_pow_eq_top`,
  `not_associatedFun_eq_log_one_add`.

## Source correspondence

* `arXiv:2307.07902v3`, Section 2.4: basic properties of `ω_M` and convexity of the Young
  conjugate `φ*_ω`.
* `arXiv:2307.07902v3`, Section 2.5: `M_ι` invariance, Lemma 2.2, finiteness equivalence, and the
  examples `M_p = d^p` and `t ↦ log (1 + t)`.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Section 2.4: Associated function and Young conjugate -/

/-- Exponential of the Komatsu associated function `associatedFun M t`:
`EReal.exp (associatedFun M t) = ⨆ p, ofReal (M 0) * ofReal t ^ p / ofReal (M p)`. -/
theorem exp_associatedFun_eq_iSup (M : ℕ → ℝ) (t : ℝ) :
    EReal.exp (associatedFun M t) =
      ⨆ p : ℕ, ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (M p) := by
  rw [associatedFun_apply]
  change EReal.expOrderIso (⨆ p : ℕ, ENNReal.logOrderIso
    (ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (M p))) = _
  rw [← OrderIso.map_iSup, ← ENNReal.logOrderIso_symm, OrderIso.symm_apply_apply]

/-- Value `associatedFun M 0 = 0` for any positive sequence `M`. -/
theorem associatedFun_zero {M : ℕ → ℝ} (hM : IsPosSeq M) :
    associatedFun M 0 = 0 := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have h0_ne : ENNReal.ofReal (M 0) ≠ 0 := (ENNReal.ofReal_pos.mpr hM0).ne'
  rw [associatedFun_apply]
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · rcases p with _ | n
    · simp [ENNReal.div_self h0_ne ENNReal.ofReal_ne_top]
    · simp [zero_pow (Nat.succ_ne_zero n)]
  · refine le_iSup_of_le 0 ?_
    simp [ENNReal.div_self h0_ne ENNReal.ofReal_ne_top]

/-- Non-negativity `0 ≤ associatedFun M t` for any positive sequence `M`. -/
theorem associatedFun_nonneg {M : ℕ → ℝ} (hM : IsPosSeq M) (t : ℝ) :
    0 ≤ associatedFun M t := by
  have h0_ne : ENNReal.ofReal (M 0) ≠ 0 := (ENNReal.ofReal_pos.mpr (isPosSeq_iff.mp hM 0)).ne'
  rw [associatedFun_apply]
  refine le_iSup_of_le 0 ?_
  simp [ENNReal.div_self h0_ne ENNReal.ofReal_ne_top]

/-- For any positive sequence `M`, `associatedFun M t ≠ ⊥`. -/
theorem associatedFun_ne_bot {M : ℕ → ℝ} (hM : IsPosSeq M) (t : ℝ) :
    associatedFun M t ≠ ⊥ :=
  (lt_of_lt_of_le EReal.bot_lt_zero (associatedFun_nonneg hM t)).ne'

/-- Dividing a positive sequence `M` by `M 0` leaves `associatedFun M` unchanged. -/
theorem associatedFun_eq_associatedFun_div_zero {M : ℕ → ℝ} (hM : IsPosSeq M) (t : ℝ) :
    associatedFun (fun p ↦ M p / M 0) t = associatedFun M t := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have h0_ne : ENNReal.ofReal (M 0) ≠ 0 := (ENNReal.ofReal_pos.mpr hM0).ne'
  rw [associatedFun_apply, associatedFun_apply]
  refine iSup_congr fun p ↦ ?_
  rw [div_self hM0.ne', ENNReal.ofReal_one, one_mul, ENNReal.ofReal_div_of_pos hM0]
  congr 1
  rw [← ENNReal.mul_div_mul_right _ _ h0_ne ENNReal.ofReal_ne_top,
    ENNReal.div_mul_cancel h0_ne ENNReal.ofReal_ne_top, mul_comm _ (ENNReal.ofReal (M 0))]

/-- Monotonicity of `associatedFun M` on `[0, +∞)`. -/
theorem monotoneOn_associatedFun (M : ℕ → ℝ) :
    MonotoneOn (associatedFun M) (Set.Ici 0) := by
  intro t₁ _ t₂ _ ht
  rw [associatedFun_apply, associatedFun_apply]
  refine iSup_mono fun p ↦ ENNReal.log_monotone ?_
  exact ENNReal.div_le_div_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal ht) p)
      (by positivity)) _

/-- Unbounded growth `associatedFun M t → ⊤` as `t → +∞` for any positive sequence `M`. -/
theorem tendsto_associatedFun_atTop {M : ℕ → ℝ} (hM : IsPosSeq M) :
    Tendsto (associatedFun M) atTop (𝓝 ⊤) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hM1 : 0 < M 1 := isPosSeq_iff.mp hM 1
  rw [EReal.tendsto_nhds_top_iff_real]
  intro y
  filter_upwards [eventually_gt_atTop (max 0 (Real.exp (y + 1) * M 1 / M 0))] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht_bd : Real.exp (y + 1) < M 0 * t / M 1 := by
    have h := lt_of_le_of_lt (le_max_right _ _) ht
    rwa [div_lt_iff₀ hM0, mul_comm _ (M 0), ← lt_div_iff₀ hM1] at h
  have hlog : y < Real.log (M 0 * t / M 1) := by
    have h := Real.log_lt_log (Real.exp_pos _) ht_bd
    rw [Real.log_exp] at h; linarith
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlog) ?_
  rw [associatedFun_apply]
  refine le_iSup_of_le 1 ?_
  rw [pow_one, ← ENNReal.ofReal_mul hM0.le, ← ENNReal.ofReal_div_of_pos hM1,
    ENNReal.log_ofReal_of_pos (div_pos (mul_pos hM0 ht0) hM1)]

private lemma youngConjugate_convex_le {ω : ℝ → EReal} {t₁ t₂ a b : ℝ}
    (ht₁ : youngConjugate ω t₁ ≠ ⊥ ∧ youngConjugate ω t₁ ≠ ⊤)
    (ht₂ : youngConjugate ω t₂ ≠ ⊥ ∧ youngConjugate ω t₂ ≠ ⊤)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    youngConjugate ω (a • t₁ + b • t₂) ≤
      ((a * (youngConjugate ω t₁).toReal + b * (youngConjugate ω t₂).toReal : ℝ) : EReal) := by
  rw [youngConjugate_apply]
  refine iSup_le fun s ↦ ?_
  rcases eq_top_or_lt_top (ω (Real.exp s)) with htop | hlt_top
  · rw [htop]
    have hbot : (((a • t₁ + b • t₂) * s : ℝ) : EReal) - ⊤ = ⊥ := rfl
    rw [hbot]; exact bot_le
  · rcases eq_bot_or_bot_lt (ω (Real.exp s)) with hbot_s | hgt_bot
    · exfalso; apply ht₁.2
      rw [eq_top_iff, youngConjugate_apply]
      refine le_iSup_of_le s ?_
      rw [hbot_s]; exact le_rfl
    · lift ω (Real.exp s) to ℝ using ⟨hlt_top.ne, hgt_bot.ne'⟩ with w hw
      have h1 : t₁ * s - w ≤ (youngConjugate ω t₁).toReal := by
        have hle1 : ((t₁ * s - w : ℝ) : EReal) ≤ youngConjugate ω t₁ := by
          rw [EReal.coe_sub, hw, youngConjugate_apply]
          exact le_iSup (fun x : ℝ ↦ ((t₁ * x : ℝ) : EReal) - ω (Real.exp x)) s
        rwa [← EReal.coe_toReal ht₁.2 ht₁.1, EReal.coe_le_coe_iff] at hle1
      have h2 : t₂ * s - w ≤ (youngConjugate ω t₂).toReal := by
        have hle2 : ((t₂ * s - w : ℝ) : EReal) ≤ youngConjugate ω t₂ := by
          rw [EReal.coe_sub, hw, youngConjugate_apply]
          exact le_iSup (fun x : ℝ ↦ ((t₂ * x : ℝ) : EReal) - ω (Real.exp x)) s
        rwa [← EReal.coe_toReal ht₂.2 ht₂.1, EReal.coe_le_coe_iff] at hle2
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, smul_eq_mul, smul_eq_mul]
      have ha1 := mul_le_mul_of_nonneg_left h1 ha
      have hb2 := mul_le_mul_of_nonneg_left h2 hb
      have heq : (a * t₁ + b * t₂) * s - w = a * (t₁ * s - w) + b * (t₂ * s - w) := by
        calc (a * t₁ + b * t₂) * s - w = (a * t₁ + b * t₂) * s - (a + b) * w := by rw [hab, one_mul]
          _ = a * (t₁ * s - w) + b * (t₂ * s - w) := by ring
      linarith

/-- The finiteness domain `{t ∈ ℝ : youngConjugate ω t ∉ {⊥, ⊤}}` of `youngConjugate ω` is
convex. -/
theorem convex_domain_youngConjugate (ω : ℝ → EReal) :
    Convex ℝ {t : ℝ | youngConjugate ω t ≠ ⊥ ∧ youngConjugate ω t ≠ ⊤} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  have hbot : youngConjugate ω (a • t₁ + b • t₂) ≠ ⊥ := by
    rw [← bot_lt_iff_ne_bot, youngConjugate_apply, lt_iSup_iff]
    have h1 : ⊥ < youngConjugate ω t₁ := bot_lt_iff_ne_bot.mpr ht₁.1
    rw [youngConjugate_apply, lt_iSup_iff] at h1
    rcases h1 with ⟨s₀, hs₀⟩
    refine ⟨s₀, ?_⟩
    have hω_top : ω (Real.exp s₀) ≠ ⊤ := by
      intro htop; rw [htop] at hs₀; exact lt_irrefl ⊥ hs₀
    rcases eq_bot_or_bot_lt (ω (Real.exp s₀)) with hω_bot | hω_pos
    · rw [hω_bot]
      have htop : (((a • t₁ + b • t₂) * s₀ : ℝ) : EReal) - ⊥ = ⊤ := rfl
      rw [htop]; exact bot_lt_top
    · lift ω (Real.exp s₀) to ℝ using ⟨hω_top, hω_pos.ne'⟩ with w
      rw [← EReal.coe_sub]
      exact EReal.bot_lt_coe _
  exact ⟨hbot, (lt_of_le_of_lt (youngConjugate_convex_le ht₁ ht₂ ha hb hab)
    (EReal.coe_lt_top _)).ne⟩

/-- Real-valued convexity of `t ↦ (youngConjugate ω t).toReal` on its finiteness domain. -/
theorem convexOn_youngConjugate_toReal (ω : ℝ → EReal) :
    ConvexOn ℝ {t : ℝ | youngConjugate ω t ≠ ⊥ ∧ youngConjugate ω t ≠ ⊤}
      (fun t ↦ (youngConjugate ω t).toReal) := by
  refine ⟨convex_domain_youngConjugate ω, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  have hmem := convex_domain_youngConjugate ω ht₁ ht₂ ha hb hab
  have hle := youngConjugate_convex_le ht₁ ht₂ ha hb hab
  rw [← EReal.coe_toReal hmem.2 hmem.1, EReal.coe_le_coe_iff] at hle
  simpa only [smul_eq_mul] using hle

/-- If `ω` vanishes on `[0, 1]`, then for `t ≥ 0` the Young conjugate `youngConjugate ω t`
coincides with the supremum restricted to `s ≥ 0`. -/
theorem youngConjugate_eq_iSup_nonneg {ω : ℝ → EReal}
    (hω0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ω u = 0) {t : ℝ} (ht : 0 ≤ t) :
    youngConjugate ω t =
      ⨆ s : {x : ℝ // 0 ≤ x}, ((t * (s : ℝ) : ℝ) : EReal) - ω (Real.exp s) := by
  rw [youngConjugate_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun s ↦
    le_iSup (fun x : ℝ ↦ ((t * x : ℝ) : EReal) - ω (Real.exp x)) (s : ℝ))
  by_cases hs : 0 ≤ s
  · exact le_iSup (fun x : {x : ℝ // 0 ≤ x} ↦ ((t * (x : ℝ) : ℝ) : EReal) - ω (Real.exp x))
      ⟨s, hs⟩
  · push Not at hs
    have hexp_mem : Real.exp s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos s).le, Real.exp_le_one_iff.mpr hs.le⟩
    have hexp0_mem : Real.exp 0 ∈ Set.Icc (0 : ℝ) 1 := by simp
    refine le_iSup_of_le ⟨0, le_rfl⟩ ?_
    rw [hω0 _ hexp_mem, hω0 _ hexp0_mem, mul_zero, sub_zero, sub_zero]
    exact EReal.coe_le_coe_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hs.le)

/-! ### Section 2.5: Komatsu's setting (`M_ι > 0`), Lemma 2.2, and Remark 2.3 -/

private lemma tendsto_const_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- Normalization invariance of `weightRootLiminf`:
`liminf_{p → +∞} (M p / M 0) ^ (1 / p) = weightRootLiminf M` for any positive sequence `M`. -/
theorem liminf_div_zero_rpow_inv_eq_weightRootLiminf {M : ℕ → ℝ} (hM : IsPosSeq M) :
    liminf (fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))) atTop =
      weightRootLiminf M := by
  let v : ℕ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))
  let u : ℕ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹))
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hmul_liminf : ∀ {a : ℝ≥0∞}, a ≠ 0 → a ≠ ⊤ → ∀ f : ℕ → ℝ≥0∞,
      liminf (fun p ↦ a * f p) atTop = a * liminf f atTop := by
    intro a ha0 hatop f
    let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
      { toFun := (a * ·)
        invFun := (a⁻¹ * ·)
        left_inv x := by dsimp; rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, one_mul]
        right_inv x := by dsimp; rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul]
        map_rel_iff' := ENNReal.mul_le_mul_iff_right ha0 hatop }
    have h1 := (OrderIso.apply_bliminf e (f := atTop) (u := f) (p := fun _ ↦ True)).symm
    change liminf (fun p ↦ e (f p)) atTop = e (liminf f atTop)
    simpa only [Function.comp_def, Filter.bliminf_true] using h1
  rw [weightRootLiminf_def]
  change liminf v atTop = liminf u atTop
  have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal (1 - ε) * liminf v atTop ≤ liminf u atTop ∧
        liminf u atTop ≤ ENNReal.ofReal (1 + ε) * liminf v atTop := by
    intro ε hε0 hε1
    have hc_ev : ∀ᶠ p : ℕ in atTop,
        1 - ε ≤ (M 0) ^ ((p : ℝ)⁻¹) ∧ (M 0) ^ ((p : ℝ)⁻¹) ≤ 1 + ε :=
      ((tendsto_const_rpow_inv_nat hM0).eventually (Ici_mem_nhds (by linarith))).and
        ((tendsto_const_rpow_inv_nat hM0).eventually (Iic_mem_nhds (by linarith)))
    have ha1_ne0 : ENNReal.ofReal (1 - ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have ha2_ne0 : ENNReal.ofReal (1 + ε) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [← hmul_liminf ha1_ne0 ENNReal.ofReal_ne_top v,
      ← hmul_liminf ha2_ne0 ENNReal.ofReal_ne_top v]
    refine ⟨Filter.liminf_le_liminf ?_, Filter.liminf_le_liminf ?_⟩
    · filter_upwards [hc_ev, eventually_ge_atTop 1] with p hp _
      dsimp only [u, v]
      rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 - ε) * (M p / M 0) ^ ((p : ℝ)⁻¹)
          ≤ (M 0) ^ ((p : ℝ)⁻¹) * (M p / M 0) ^ ((p : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hp.1
              (Real.rpow_nonneg (div_nonneg (isPosSeq_iff.mp hM p).le hM0.le) _)
        _ = (M p) ^ ((p : ℝ)⁻¹) := by
            rw [← Real.mul_rpow hM0.le (div_nonneg (isPosSeq_iff.mp hM p).le hM0.le),
              mul_div_cancel₀ _ hM0.ne']
    · filter_upwards [hc_ev, eventually_ge_atTop 1] with p hp _
      dsimp only [u, v]
      rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (M p) ^ ((p : ℝ)⁻¹)
          = (M 0) ^ ((p : ℝ)⁻¹) * (M p / M 0) ^ ((p : ℝ)⁻¹) := by
            rw [← Real.mul_rpow hM0.le (div_nonneg (isPosSeq_iff.mp hM p).le hM0.le),
              mul_div_cancel₀ _ hM0.ne']
        _ ≤ (1 + ε) * (M p / M 0) ^ ((p : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hp.2
              (Real.rpow_nonneg (div_nonneg (isPosSeq_iff.mp hM p).le hM0.le) _)
  rcases eq_or_ne (liminf v atTop) 0 with hv0 | hv_ne0
  · rw [hv0]; symm; rw [← le_zero_iff]
    simpa [hv0] using (hbound (1 / 2) (by norm_num) (by norm_num)).2
  · rcases eq_or_ne (liminf v atTop) ⊤ with hvtop | hv_netop
    · rw [hvtop]; symm; rw [eq_top_iff]
      have h := (hbound (1 / 2) (by norm_num) (by norm_num)).1
      rwa [hvtop, ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (by norm_num)).ne')] at h
    · have hv_pos : 0 < (liminf v atTop).toReal := ENNReal.toReal_pos hv_ne0 hv_netop
      have hv_eq : liminf v atTop = ENNReal.ofReal (liminf v atTop).toReal :=
        (ENNReal.ofReal_toReal hv_netop).symm
      have hu_netop : liminf u atTop ≠ ⊤ := by
        refine (lt_of_le_of_lt (hbound (1 / 2) (by norm_num) (by norm_num)).2 ?_).ne
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hv_netop)
      rw [hv_eq, ← ENNReal.ofReal_toReal hu_netop]
      congr 1
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let ε := min (1 / 2) (δ / (2 * (liminf v atTop).toReal))
        have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
        have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have h := (hbound ε hε0 hε1).1
        rw [hv_eq, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_toReal hu_netop,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
        have hε_le : ε * (liminf v atTop).toReal ≤ δ / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le).trans_eq
            (by field_simp [hv_pos.ne'])
        linarith
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let ε := min (1 / 2) (δ / (2 * (liminf v atTop).toReal))
        have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
        have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have h := (hbound ε hε0 hε1).2
        rw [hv_eq, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_toReal hu_netop,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
        have hε_le : ε * (liminf v atTop).toReal ≤ δ / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le).trans_eq
            (by field_simp [hv_pos.ne'])
        linarith

/-- Inequality `weightRootInf M ≤ weightRootLiminf M` for any positive sequence `M`. -/
theorem weightRootInf_le_weightRootLiminf {M : ℕ → ℝ} (hM : IsPosSeq M) :
    weightRootInf M ≤ weightRootLiminf M := by
  rw [← liminf_div_zero_rpow_inv_eq_weightRootLiminf hM, Filter.liminf_eq]
  refine le_sSup ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  rw [weightRootInf_def]
  exact iInf_le (fun q : {q : ℕ // 0 < q} ↦
    ENNReal.ofReal ((M q / M 0) ^ (((q : ℕ) : ℝ)⁻¹))) ⟨p, hp⟩

/-- For a positive sequence `M`, `0 < weightRootLiminf M` if and only if `0 < weightRootInf M`. -/
theorem weightRootLiminf_pos_iff {M : ℕ → ℝ} (hM : IsPosSeq M) :
    0 < weightRootLiminf M ↔ 0 < weightRootInf M := by
  refine ⟨fun hι ↦ ?_, fun hinf ↦ lt_of_lt_of_le hinf (weightRootInf_le_weightRootLiminf hM)⟩
  rw [← liminf_div_zero_rpow_inv_eq_weightRootLiminf hM, Filter.liminf_eq, lt_sSup_iff] at hι
  rcases hι with ⟨r, hr_ev, hr_pos⟩
  rcases eventually_atTop.mp hr_ev with ⟨N, hN⟩
  by_cases hN1 : N ≤ 1
  · refine lt_of_lt_of_le hr_pos ?_
    rw [weightRootInf_def]
    exact le_iInf fun ⟨p, hp⟩ ↦ hN p (by omega)
  · push Not at hN1
    have hfin_ne : (Finset.Ico 1 N).Nonempty := Finset.nonempty_Ico.mpr hN1
    let m : ℝ≥0∞ := (Finset.Ico 1 N).inf' hfin_ne
      fun p ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro p _
      exact ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (div_pos (isPosSeq_iff.mp hM p) (isPosSeq_iff.mp hM 0)) _)
    refine lt_of_lt_of_le (lt_min hr_pos hm_pos) ?_
    rw [weightRootInf_def]
    refine le_iInf fun ⟨p, hp⟩ ↦ ?_
    by_cases hpN : N ≤ p
    · exact (min_le_left _ _).trans (hN p hpN)
    · exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hp, not_le.mp hpN⟩))

/-- If `weightRootLiminf M > 0`, then `associatedFun M` vanishes on `[0, weightRootInf M]`. -/
theorem associatedFun_eq_zero_of_le_weightRootInf {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) {t : ℝ} (ht : 0 ≤ t)
    (ht_le : ENNReal.ofReal t ≤ weightRootInf M) :
    associatedFun M t = 0 := by
  have hinf : 0 < weightRootInf M := (weightRootLiminf_pos_iff hM).mp hι
  let u : ℝ≥0∞ := min (weightRootInf M) (ENNReal.ofReal (max t 1))
  have hu_pos : 0 < u :=
    lt_min hinf (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right t 1)))
  have hu_lt_top : u < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.ofReal_lt_top
  let c : ℝ := u.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hu_pos.ne' hu_lt_top.ne
  have hof_c : ENNReal.ofReal c = u := ENNReal.ofReal_toReal hu_lt_top.ne
  have htc : t ≤ c := by
    have h1 : ENNReal.ofReal t ≤ ENNReal.ofReal c := by
      rw [hof_c]; exact le_min ht_le (ENNReal.ofReal_le_ofReal (le_max_left t 1))
    exact (ENNReal.ofReal_le_ofReal_iff hc_pos.le).mp h1
  refine le_antisymm ?_ (associatedFun_nonneg hM t)
  rw [associatedFun_apply]
  refine iSup_le fun p ↦ ?_
  rw [ENNReal.log_le_zero_iff]
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [ENNReal.div_self (ENNReal.ofReal_pos.mpr hM0).ne' ENNReal.ofReal_ne_top]
  · have hc_le_root : c ≤ (M p / M 0) ^ ((p : ℝ)⁻¹) := by
      have hle : ENNReal.ofReal c ≤ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) := by
        rw [hof_c]
        exact (min_le_left _ _).trans (by
          rw [weightRootInf_def]
          exact iInf_le (fun q : {q : ℕ // 0 < q} ↦
            ENNReal.ofReal ((M q / M 0) ^ (((q : ℕ) : ℝ)⁻¹))) ⟨p, hp⟩)
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_pos_of_pos (div_pos hMp hM0) _).le).mp hle
    have hcp : c ^ p ≤ M p / M 0 := by
      calc c ^ p ≤ ((M p / M 0) ^ ((p : ℝ)⁻¹)) ^ p := pow_le_pow_left₀ hc_pos.le hc_le_root p
        _ = M p / M 0 := Real.rpow_inv_natCast_pow (div_pos hMp hM0).le hp.ne'
    have htp : M 0 * t ^ p ≤ M p :=
      (le_div_iff₀' hM0).mp ((pow_le_pow_left₀ ht htc p).trans hcp)
    rw [← ENNReal.ofReal_pow ht p, ← ENNReal.ofReal_mul hM0.le,
      ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hMp).ne' ENNReal.ofReal_ne_top, one_mul]
    exact ENNReal.ofReal_le_ofReal htp

/-- If `weightRootLiminf M < ⊤`, then `associatedFun M t = ⊤` for every `t` with
`weightRootLiminf M < ENNReal.ofReal t`. -/
theorem associatedFun_eq_top_of_weightRootLiminf_lt {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : weightRootLiminf M < ⊤) {t : ℝ} (ht : weightRootLiminf M < ENNReal.ofReal t) :
    associatedFun M t = ⊤ := by
  let ι₀ : ℝ := (weightRootLiminf M).toReal
  have hι_eq : weightRootLiminf M = ENNReal.ofReal ι₀ := (ENNReal.ofReal_toReal hι.ne).symm
  have ht_pos : 0 < t := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le ht)
  have hι₀_lt : ι₀ < t := (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp (hι_eq ▸ ht)
  let ε : ℝ := (ι₀ + t) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]; linarith [ENNReal.toReal_nonneg (a := weightRootLiminf M)]
  have hε_lt_t : ε < t := by dsimp only [ε]; linarith
  have hι_lt_ε : weightRootLiminf M < ENNReal.ofReal ε := by
    rw [hι_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (by dsimp only [ε]; linarith)
  rw [← liminf_div_zero_rpow_inv_eq_weightRootLiminf hM] at hι_lt_ε
  have hfreq : ∃ᶠ p : ℕ in atTop,
      ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) < ENNReal.ofReal ε := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    push Not at hnot
    have hge : ENNReal.ofReal ε ≤
        liminf (fun p : ℕ ↦ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹))) atTop := by
      rw [Filter.liminf_eq]; exact le_sSup hnot
    exact not_le_of_gt hι_lt_ε hge
  rw [Filter.frequently_atTop] at hfreq
  rw [EReal.eq_top_iff_forall_lt]
  intro b
  have hlog_pos : 0 < Real.log (t / ε) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt_t)
  rcases exists_nat_gt ((b + 1) / Real.log (t / ε)) with ⟨N, hN⟩
  rcases hfreq (max N 1) with ⟨p, hpN, hp_lt⟩
  have hp1 : 1 ≤ p := (le_max_right N 1).trans hpN
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have hroot_lt : (M p / M 0) ^ ((p : ℝ)⁻¹) < ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hp_lt
  have hdiv_le : M p / M 0 ≤ ε ^ p := by
    calc M p / M 0 = ((M p / M 0) ^ ((p : ℝ)⁻¹)) ^ p :=
          (Real.rpow_inv_natCast_pow (div_pos hMp hM0).le (by omega)).symm
      _ ≤ ε ^ p := pow_le_pow_left₀ (by positivity) hroot_lt.le p
  have hquot_ge : (t / ε) ^ p ≤ M 0 * t ^ p / M p := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hε_pos p) hMp]
    have h1 : t ^ p * M p ≤ t ^ p * (M 0 * ε ^ p) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀' hM0).mp hdiv_le) (pow_nonneg ht_pos.le p)
    linarith
  have hb_lt : b < (p : ℝ) * Real.log (t / ε) := by
    have hp_gt : (b + 1) / Real.log (t / ε) < (p : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_left N 1).trans hpN))
    linarith [(div_lt_iff₀ hlog_pos).mp hp_gt]
  rw [associatedFun_apply]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hb_lt) (le_iSup_of_le p ?_)
  rw [← ENNReal.ofReal_pow ht_pos.le p, ← ENNReal.ofReal_mul hM0.le,
    ← ENNReal.ofReal_div_of_pos hMp,
    ENNReal.log_ofReal_of_pos (div_pos (mul_pos hM0 (pow_pos ht_pos p)) hMp),
    EReal.coe_le_coe_iff, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (div_pos ht_pos hε_pos) p) hquot_ge

/-- If `IsProperWeight M`, then `associatedFun M t < ⊤` for all `t ≥ 0`. -/
theorem associatedFun_lt_top_of_isProperWeight {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ} (ht : 0 ≤ t) :
    associatedFun M t < ⊤ := by
  rw [Ultradifferentiable.isProperWeight_iff, tendsto_atTop_atTop] at hp
  rcases hp (max t 1) with ⟨K, hK⟩
  let N := max K 1
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  let C : ℝ := (Finset.range N).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun p ↦ M 0 * t ^ p / M p
  have hbd : ∀ p : ℕ,
      ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (M p) ≤
        ENNReal.ofReal (max (M 0) C) := by
    intro p
    have hMp : 0 < M p := isPosSeq_iff.mp hM p
    rw [← ENNReal.ofReal_pow ht p, ← ENNReal.ofReal_mul hM0.le,
      ← ENNReal.ofReal_div_of_pos hMp]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hpN : p < N
    · exact (Finset.le_sup' (fun q ↦ M 0 * t ^ q / M q) (Finset.mem_range.mpr hpN)).trans
        (le_max_right _ _)
    · push Not at hpN
      have hp1 : 1 ≤ p := (le_max_right K 1).trans hpN
      have hroot := hK p ((le_max_left K 1).trans hpN)
      have hpow : t ^ p ≤ M p := by
        calc t ^ p ≤ (max t 1) ^ p := pow_le_pow_left₀ ht (le_max_left t 1) p
          _ ≤ ((M p) ^ ((p : ℝ)⁻¹)) ^ p := pow_le_pow_left₀ (by positivity) hroot p
          _ = M p := Real.rpow_inv_natCast_pow hMp.le (by omega)
      exact ((div_le_iff₀ hMp).mpr (mul_le_mul_of_nonneg_left hpow hM0.le)).trans
        (le_max_left _ _)
  rw [associatedFun_apply]
  refine lt_of_le_of_lt (iSup_le fun p ↦ ENNReal.log_monotone (hbd p)) ?_
  rw [ENNReal.log_lt_top_iff]
  exact ENNReal.ofReal_lt_top

/-- Equivalence `IsProperWeight M ↔ ∀ t ≥ 0, associatedFun M t < ⊤` for a positive
sequence `M`. -/
theorem isProperWeight_iff_associatedFun_lt_top {M : ℕ → ℝ} (hM : IsPosSeq M) :
    Ultradifferentiable.IsProperWeight M ↔ ∀ t : ℝ, 0 ≤ t → associatedFun M t < ⊤ := by
  refine ⟨fun hp t ht ↦ associatedFun_lt_top_of_isProperWeight hM hp ht, fun hfin ↦ ?_⟩
  have hι_top : weightRootLiminf M = ⊤ := by
    by_contra hne
    have hlt_top : weightRootLiminf M < ⊤ := lt_top_iff_ne_top.mpr hne
    let t : ℝ := (weightRootLiminf M).toReal + 1
    have ht_gt : weightRootLiminf M < ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp only [t]; linarith)
    exact (hfin t (by positivity)).ne
      (associatedFun_eq_top_of_weightRootLiminf_lt hM hlt_top ht_gt)
  rw [Ultradifferentiable.isProperWeight_iff, tendsto_atTop_atTop]
  intro b
  have hlt : ENNReal.ofReal (max b 0) < weightRootLiminf M := hι_top ▸ ENNReal.ofReal_lt_top
  rw [weightRootLiminf_def, Filter.liminf_eq, lt_sSup_iff] at hlt
  rcases hlt with ⟨r, hr_ev, hr_gt⟩
  rcases eventually_atTop.mp hr_ev with ⟨N, hN⟩
  refine ⟨N, fun p hp ↦ ?_⟩
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (Real.rpow_pos_of_pos (isPosSeq_iff.mp hM p) _).le).mp (hr_gt.le.trans (hN p hp))
  exact (le_max_left b 0).trans hreal

/-- Under Komatsu's condition `0 < weightRootLiminf M`, `youngConjugate (associatedFun M) t ≠ ⊥`
for all `t : ℝ`. -/
theorem youngConjugate_associatedFun_ne_bot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) (t : ℝ) :
    youngConjugate (associatedFun M) t ≠ ⊥ := by
  have hinf : 0 < weightRootInf M := (weightRootLiminf_pos_iff hM).mp hι
  let u : ℝ≥0∞ := min (weightRootInf M) 1
  have hu_lt : u < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  let c : ℝ := u.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos (lt_min hinf zero_lt_one).ne' hu_lt.ne
  let s₀ : ℝ := Real.log c
  have hω0 : associatedFun M (Real.exp s₀) = 0 := by
    refine associatedFun_eq_zero_of_le_weightRootInf hM hι (Real.exp_pos s₀).le ?_
    rw [Real.exp_log hc_pos, ENNReal.ofReal_toReal hu_lt.ne]
    exact min_le_left _ _
  rw [← bot_lt_iff_ne_bot, youngConjugate_apply, lt_iSup_iff]
  refine ⟨s₀, ?_⟩
  rw [hω0, sub_zero]
  exact EReal.bot_lt_coe _

/-- For any positive sequence `M` and any `t ≥ 0`, `youngConjugate (associatedFun M) t ≠ ⊤`. -/
theorem youngConjugate_associatedFun_ne_top {M : ℕ → ℝ} (hM : IsPosSeq M) {t : ℝ} (ht : 0 ≤ t) :
    youngConjugate (associatedFun M) t ≠ ⊤ := by
  let p : ℕ := ⌈t⌉₊
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  let B : ℝ := max 0 (-Real.log (M 0 / M p))
  have hB : youngConjugate (associatedFun M) t ≤ (B : EReal) := by
    rw [youngConjugate_apply]
    refine iSup_le fun s ↦ ?_
    by_cases hs : s ≤ 0
    · rcases eq_top_or_lt_top (associatedFun M (Real.exp s)) with htop | hlt_top
      · rw [htop]; exact bot_le
      · lift associatedFun M (Real.exp s) to ℝ using
          ⟨hlt_top.ne, associatedFun_ne_bot hM _⟩ with w hw
        have hw_nn : 0 ≤ w := EReal.coe_nonneg.mp (hw ▸ associatedFun_nonneg hM (Real.exp s))
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith [hw_nn, mul_nonpos_of_nonneg_of_nonpos ht hs,
          le_max_left 0 (-Real.log (M 0 / M p))]
    · push Not at hs
      rcases eq_top_or_lt_top (associatedFun M (Real.exp s)) with htop | hlt_top
      · rw [htop]; exact bot_le
      · lift associatedFun M (Real.exp s) to ℝ using
          ⟨hlt_top.ne, associatedFun_ne_bot hM _⟩ with w hw
        have hw_ge : Real.log (M 0 / M p) + (p : ℝ) * s ≤ w := by
          have hsup : ENNReal.log (ENNReal.ofReal (M 0) * ENNReal.ofReal (Real.exp s) ^ p /
              ENNReal.ofReal (M p)) ≤ ((w : ℝ) : EReal) := by
            rw [hw, associatedFun_apply]
            exact le_iSup (fun q : ℕ ↦ ENNReal.log (ENNReal.ofReal (M 0) *
              ENNReal.ofReal (Real.exp s) ^ q / ENNReal.ofReal (M q))) p
          have hpos : 0 < M 0 * (Real.exp s) ^ p / M p :=
            div_pos (mul_pos hM0 (pow_pos (Real.exp_pos s) p)) hMp
          rw [← ENNReal.ofReal_pow (Real.exp_pos s).le p, ← ENNReal.ofReal_mul hM0.le,
            ← ENNReal.ofReal_div_of_pos hMp, ENNReal.log_ofReal_of_pos hpos,
            EReal.coe_le_coe_iff] at hsup
          refine le_trans ?_ hsup
          rw [Real.log_div (mul_pos hM0 (pow_pos (Real.exp_pos s) p)).ne' hMp.ne',
            Real.log_mul hM0.ne' (pow_pos (Real.exp_pos s) p).ne', Real.log_pow, Real.log_exp,
            Real.log_div hM0.ne' hMp.ne']
          ring_nf; exact le_rfl
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hneg : (t - p) * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.le_ceil t)) hs.le
        linarith [le_max_right (0 : ℝ) (-Real.log (M 0 / M p))]
  exact (lt_of_le_of_lt hB (EReal.coe_lt_top B)).ne

/-- Under Komatsu's condition `0 < weightRootLiminf M`, the real-valued Young conjugate
`t ↦ (youngConjugate (associatedFun M) t).toReal` is convex on `[0, +∞)`. -/
theorem convexOn_youngConjugate_associatedFun_Ici {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) :
    ConvexOn ℝ (Set.Ici 0) (fun t ↦ (youngConjugate (associatedFun M) t).toReal) :=
  (convexOn_youngConjugate_toReal (associatedFun M)).subset
    (fun _ ht ↦ ⟨youngConjugate_associatedFun_ne_bot hM hι _,
      youngConjugate_associatedFun_ne_top hM ht⟩)
    (convex_Ici 0)

/-- For `d > 0` and `M p = d ^ p`, `associatedFun M` vanishes on `[0, d]`. -/
theorem associatedFun_pow_eq_zero {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Set.Icc 0 d) :
    associatedFun (fun p ↦ d ^ p) t = 0 := by
  have hpos : IsPosSeq (fun p ↦ d ^ p) := isPosSeq_iff.mpr fun p ↦ pow_pos hd p
  refine le_antisymm ?_ (associatedFun_nonneg hpos t)
  rw [associatedFun_apply]
  refine iSup_le fun p ↦ ?_
  rw [ENNReal.log_le_zero_iff, pow_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_pow ht.1 p,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (pow_pos hd p)).ne' ENNReal.ofReal_ne_top,
    one_mul]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.1 ht.2 p)

/-- For `d > 0` and `M p = d ^ p`, `associatedFun M t = ⊤` for every `t > d`. -/
theorem associatedFun_pow_eq_top {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Set.Ioi d) :
    associatedFun (fun p ↦ d ^ p) t = ⊤ := by
  have hd_lt : d < t := ht
  have ht0 : 0 < t := hd.trans hd_lt
  have hlog : 0 < Real.log (t / d) := Real.log_pos ((one_lt_div hd).mpr hd_lt)
  rw [EReal.eq_top_iff_forall_lt]
  intro b
  rcases exists_nat_gt ((b + 1) / Real.log (t / d)) with ⟨p, hp⟩
  have hb_lt : b < (p : ℝ) * Real.log (t / d) := by linarith [(div_lt_iff₀ hlog).mp hp]
  rw [associatedFun_apply]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hb_lt) (le_iSup_of_le p ?_)
  rw [pow_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_pow ht0.le p,
    ← ENNReal.ofReal_div_of_pos (pow_pos hd p), ← div_pow,
    ENNReal.log_ofReal_of_pos (pow_pos (div_pos ht0 hd) p), Real.log_pow, EReal.coe_le_coe_iff]

/-- The function `t ↦ log (1 + t)` cannot equal `associatedFun M` on `[0, +∞)` for any positive
sequence `M : ℕ → ℝ`. -/
theorem not_associatedFun_eq_log_one_add {M : ℕ → ℝ} (hM : IsPosSeq M) :
    ¬ ∀ t : ℝ, 0 ≤ t → associatedFun M t = (Real.log (1 + t) : EReal) := by
  intro heq
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hM2 : 0 < M 2 := isPosSeq_iff.mp hM 2
  let t : ℝ := 1 + 2 * (M 2 / M 0)
  have ht1 : 1 < t := by dsimp only [t]; linarith [div_pos hM2 hM0]
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hle : ENNReal.log (ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ 2 / ENNReal.ofReal (M 2)) ≤
      (Real.log (1 + t) : EReal) := by
    rw [← heq t ht0.le, associatedFun_apply]
    exact le_iSup (fun p : ℕ ↦ ENNReal.log (ENNReal.ofReal (M 0) *
      ENNReal.ofReal t ^ p / ENNReal.ofReal (M p))) 2
  rw [← ENNReal.ofReal_pow ht0.le 2, ← ENNReal.ofReal_mul hM0.le,
    ← ENNReal.ofReal_div_of_pos hM2,
    ENNReal.log_ofReal_of_pos (div_pos (mul_pos hM0 (pow_pos ht0 2)) hM2),
    EReal.coe_le_coe_iff,
    Real.log_le_log_iff (div_pos (mul_pos hM0 (pow_pos ht0 2)) hM2) (by linarith)] at hle
  have hquad : M 0 * t ^ 2 ≤ M 2 * (1 + t) := ((div_le_iff₀ hM2).mp hle).trans_eq (mul_comm _ _)
  have hM0t : 2 * M 2 < M 0 * t := by
    calc 2 * M 2 < M 0 + 2 * M 2 := by linarith
      _ = M 0 * t := by dsimp only [t]; field_simp [hM0.ne']
  have hgt : M 2 * (1 + t) < M 0 * t ^ 2 := by
    calc M 2 * (1 + t) < M 2 * (2 * t) := mul_lt_mul_of_pos_left (by linarith) hM2
      _ = (2 * M 2) * t := by ring
      _ < (M 0 * t) * t := mul_lt_mul_of_pos_right hM0t ht0
      _ = M 0 * t ^ 2 := by ring
  linarith

end

end Papers.arxiv_2307_07902
