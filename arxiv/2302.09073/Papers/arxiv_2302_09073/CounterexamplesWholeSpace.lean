module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09073.Counterexamples

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Standard-Axiom Counterexamples: Whole-Space `(S_+)`, Variable-Exponent Power, and Problem `(P)`

Megatheorem-free counterexamples (depending strictly on `[propext, Classical.choice, Quot.sound]`)
witnessing the whole-space `(S_+)` and Section 7 repairs documented in
`README.md#formalization-notes` under all standing and local hypotheses of
Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`):

6. `prop_s_plus_unrepaired_counterexample`: failure of whole-space `(S_+)` convergence for
   `J'_{s, G}` alone (`Proposition 2.16`, `main.tex:633-639`) via mass-preserving shifted
   dilations in `W^{1/2, G}(ℝ^3)`.
7. `lempx_unrepaired_counterexample`: missing factor `(max 1 h_1^+)^{1 / h_2^-}` in variable
   exponent power composition (`Lemma 7.2`, `main.tex:1244-1248`).
8. `thmv_nonpos_weight_no_nontrivial_solution` and `thmv_critical_exponent_not_slow_growth`:
   nonexistence of nontrivial weak solutions when `b ≤ 0` a.e., and failure of slow growth
   `\widehat{A}_x ≺\prec \widehat{G}_x^*` at the critical endpoint `\delta^+ p^+ = g^-_*`
   (blocking the source proof's direct call to compact embedding `Theorem 1.3` on
   `L^{\delta(\cdot)p(\cdot)}`, while Section 7 itself holds at `\delta^+ p^+ ≤ g^-_*`).
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section
public section

/-! ### 6. Counterexample to un-repaired `Proposition 2.16` on `ℝ^3` -/

/-- Counterexample to un-repaired `Proposition 2.16` (`main.tex:633-639`) on unbounded `ℝ³`:
for `s = 1 / 2`, `g^- = g^+ = 2`, and `a ≡ 1` (`G(x,y,t) = |t|^2 / 2`), all standing hypotheses
hold, yet shifted mass-preserving dilations yield a sequence `v_k` in `W^{1/2, G}(ℝ³)` converging
weakly to `0` with `⟨J'_{1/2, G}(v_k), v_k - 0⟩ → 0` while `v_k` does *not* converge strongly to
`0` in `W^{1/2, G}(ℝ³)`. -/
theorem prop_s_plus_unrepaired_counterexample :
    ∃ (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (h : AssumesG14 3 (1 / 2) Set.univ a 2 2),
      AssumesBf Set.univ (twoPointNFunctionOfDensity a) (1 / 2) (1 / 2) ∧
      TwoPointA1 3 Set.univ (twoPointNFunctionOfDensity a) 1 ∧
      AssumesG5 (1 / 2) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) ∧
      (∀ x y, MonotoneOn (a x y) (Ioi 0)) ∧
      ∃ (_ : Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a))))
        (v : ℕ → FractionalMusielakSobolev 3 (1 / 2) (twoPointNFunctionOfDensity a) Set.univ),
        Tendsto (fun k ↦ toWeakSpace ℝ
          (FractionalMusielakSobolev 3 (1 / 2) (twoPointNFunctionOfDensity a) Set.univ) (v k))
          atTop (𝓝 (toWeakSpace ℝ
            (FractionalMusielakSobolev 3 (1 / 2) (twoPointNFunctionOfDensity a) Set.univ) 0)) ∧
        Tendsto (fun k ↦ fracGagliardoFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
          h.hasUniformSimonenkoBounds_univ (v k) (v k - 0)) atTop (𝓝 0) ∧
        ¬ Tendsto v atTop (𝓝 0) := by
  let a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun _ _ t ↦ t ^ ((2 : ℝ) - 2)
  let G := twoPointNFunctionOfDensity a
  have hG_eq : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ, G x y t = |t| ^ (2 : ℝ) / 2 :=
    fun _ _ t ↦ nFunctionOfDensity_rpow_sub_two (by norm_num : (1 : ℝ) < 2) t
  have h14 : AssumesG14 3 (1 / 2) Set.univ a 2 2 :=
    assumesG14_const_rpow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl (by norm_num) (by norm_num [fracSobolevConjugateExp_def])
  have hbf : AssumesBf Set.univ G (1 / 2) (1 / 2) := by
    refine assumesBf_iff.2 ⟨by norm_num, le_rfl, fun x _ y _ ↦ ?_⟩
    rw [hG_eq]; norm_num
  have hb_univ : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) (1 / 2) (1 / 2) := by
    obtain ⟨h1, h2, h3⟩ := assumesBf_iff.1 hbf
    exact uniformUnitBoundsOn_iff.2 ⟨h1, h2, fun p _ ↦ h3 p.1 (mem_univ _) p.2 (mem_univ _)⟩
  have ha1 : TwoPointA1 3 Set.univ G 1 := by
    have hfun : G = fun _ _ t ↦ |t| ^ (2 : ℝ) / 2 := by ext x y t; exact hG_eq x y t
    rw [hfun]; exact twoPointA1_const 3 Set.univ _
  have hg5 : AssumesG5 (1 / 2) Set.univ (diagTrace G) :=
    assumesG5_of_lt_dim isOpen_univ h14 (by norm_num)
  have hmono : ∀ x y, MonotoneOn (a x y) (Ioi 0) := fun _ _ _ _ _ _ _ ↦ by
    dsimp only [a]; rw [show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero, Real.rpow_zero]
  let _hG_fact : Fact (IsGenNFunction (uncurryTwoPoint G)) := ⟨h14.isGenNFunction_univ⟩
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤).ne
  -- Shifted mass-preserving tents centered at `c_n = (3(n+1), 0, 0)` of scale `L = n + 1`
  let L_of : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let c_of : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ EuclideanSpace.single 0 (3 * L_of n)
  let f_of : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun n x ↦ (L_of n) ^ (-3 / 2 : ℝ) * max 0 (1 - (L_of n)⁻¹ * ‖x - c_of n‖)
  have hL_pos : ∀ n, 0 < L_of n := fun n ↦ by dsimp [L_of]; positivity
  have hL_ge1 : ∀ n, 1 ≤ L_of n := fun n ↦ by dsimp [L_of]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf_lip : ∀ n, LipschitzWith
      ⟨(L_of n)⁻¹ * (L_of n) ^ (-3 / 2 : ℝ), by positivity [hL_pos n]⟩ (f_of n) := fun n ↦
    lipschitz_radial_tent_ce (c_of n) (Real.rpow_pos_of_pos (hL_pos n) _)
      (inv_pos.2 (hL_pos n))
  have hf_zero : ∀ n x, L_of n ≤ ‖x - c_of n‖ → f_of n x = 0 := fun n x hx ↦ by
    have h1 : 1 - (L_of n)⁻¹ * ‖x - c_of n‖ ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 (hL_pos n).le)
      rw [inv_mul_cancel₀ (hL_pos n).ne'] at this
      linarith
    simp [f_of, max_eq_left h1]
  have hf_supp : ∀ n, HasCompactSupport (f_of n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c_of n) (L_of n))
      fun x hx ↦ by
        by_contra hnc
        have hlt : L_of n < ‖x - c_of n‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hnc
        exact hx (hf_zero n x hlt.le)
  have hf_mem : ∀ n, MemFractionalMusielakSobolev 3 (1 / 2) G Set.univ (f_of n) := fun n ↦
    memFractionalMusielakSobolev_of_lipschitzWith_of_hasCompactSupport (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) le_rfl h14.isGenNFunction_univ
      h14.hasUniformScalingBounds_univ hb_univ Set.univ (hf_lip n) (hf_supp n)
  let u : ℕ → FractionalMusielakSobolev 3 (1 / 2) G Set.univ :=
    fun n ↦ (hf_mem n).toFractionalMusielakSobolev (f_of n)
  have hae_u : ∀ n, ⇑(u n) =ᵐ[volume.restrict Set.univ] f_of n := fun n ↦
    FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev (hf_mem n)
  have hbounds : ∀ n,
      V₁ / 64 ≤ musielakIntegral (diagTrace G) (u n) (volume.restrict Set.univ) ∧
      ‖u n‖ ≤ (4 * V₁ + 1) + (120 * V₁ ^ 2 + 1) ∧
      fracGagliardoIntegral 3 (1 / 2) G Set.univ (u n) ≤ 120 * V₁ ^ 2 / L_of n := fun n ↦ by
    set L := L_of n
    have hLp : 0 < L := hL_pos n
    have hL1 : 1 ≤ L := hL_ge1 n
    set H := L ^ (-3 / 2 : ℝ)
    have hHp : 0 < H := Real.rpow_pos_of_pos hLp _
    have hH2 : H ^ 2 = L ^ (-3 : ℝ) := by
      dsimp [H]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLp.le]; norm_num
    have hL_neg3 : L ^ (-3 : ℝ) = (L ^ 3)⁻¹ := by
      rw [Real.rpow_neg hLp.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hf_le_H : ∀ x, |f_of n x| ≤ H := fun x ↦ by
      have h0 : 0 ≤ f_of n x := mul_nonneg hHp.le (le_max_left _ _)
      have hprod_nn : 0 ≤ L⁻¹ * ‖x - c_of n‖ :=
        mul_nonneg (inv_nonneg.2 hLp.le) (norm_nonneg (x - c_of n))
      have h1 : max 0 (1 - L⁻¹ * ‖x - c_of n‖) ≤ 1 := max_le zero_le_one (by linarith)
      rw [abs_of_nonneg h0]
      exact (mul_le_mul_of_nonneg_left h1 hHp.le).trans_eq (mul_one H)
    have hdiag_up : genMusielakModular (diagTrace G) (f_of n) (volume.restrict Set.univ) ≤
        ENNReal.ofReal (4 * V₁) := by
      let B := Metric.ball (c_of n) (2 * L)
      have h1 : genMusielakModular (diagTrace G) (f_of n) (volume.restrict Set.univ) ≤
          ∫⁻ _ in B, ENNReal.ofReal (H ^ 2 / 2) ∂volume := by
        rw [genMusielakModular_def, setLIntegral_univ, ← lintegral_indicator measurableSet_ball]
        refine lintegral_mono fun x ↦ ?_
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB, diagTrace_apply, hG_eq, Real.norm_eq_abs, abs_abs,
            Real.rpow_two]
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
            (sq_le_sq' (by linarith [abs_nonneg (f_of n x), hf_le_H x]) (hf_le_H x)) zero_le_two)
        · have hge : L ≤ ‖x - c_of n‖ := by
            have : 2 * L ≤ ‖x - c_of n‖ := by
              simpa [B, Metric.mem_ball, dist_eq_norm, not_lt] using hxB
            linarith
          rw [Set.indicator_of_notMem hxB, hf_zero n x hge, diagTrace_apply, hG_eq]; simp
      refine h1.trans ?_
      rw [setLIntegral_const, volume_ball_three_ce (c_of n) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hH2, hL_neg3]; field_simp; ring_nf; exact le_rfl
    have hdiag_lo : ENNReal.ofReal (V₁ / 64) ≤
        genMusielakModular (diagTrace G) (f_of n) (volume.restrict Set.univ) := by
      let B' := Metric.ball (c_of n) (L / 2)
      calc ENNReal.ofReal (V₁ / 64)
          = ENNReal.ofReal (H ^ 2 / 8) * volume B' := by
            dsimp [B']
            rw [volume_ball_three_ce (c_of n) (half_pos hLp),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [hH2, hL_neg3]; field_simp; ring
        _ = ∫⁻ _ in B', ENNReal.ofReal (H ^ 2 / 8) ∂volume := (setLIntegral_const B' _).symm
        _ ≤ ∫⁻ x in B', ENNReal.ofReal (diagTrace G x ‖f_of n x‖) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun x hx ↦ ?_)
            have hlt : ‖x - c_of n‖ < L / 2 := by
              simpa [B', Metric.mem_ball, dist_eq_norm] using hx
            have hmul : L⁻¹ * ‖x - c_of n‖ < 1 / 2 := by
              calc L⁻¹ * ‖x - c_of n‖ < L⁻¹ * (L / 2) := mul_lt_mul_of_pos_left hlt (inv_pos.2 hLp)
                _ = 1 / 2 := by field_simp
            have hhalf_le : (1 : ℝ) / 2 ≤ max 0 (1 - L⁻¹ * ‖x - c_of n‖) :=
              (by linarith : (1 : ℝ) / 2 ≤ 1 - L⁻¹ * ‖x - c_of n‖).trans (le_max_right _ _)
            have hge : H / 2 ≤ f_of n x := by
              calc H / 2 = H * (1 / 2) := by ring
                _ ≤ H * max 0 (1 - L⁻¹ * ‖x - c_of n‖) :=
                    mul_le_mul_of_nonneg_left hhalf_le hHp.le
            rw [diagTrace_apply, hG_eq, Real.norm_eq_abs, abs_abs, Real.rpow_two, sq_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            have hsq : (H / 2) ^ 2 ≤ (f_of n x) ^ 2 := by nlinarith [hge, hHp]
            linarith
        _ ≤ genMusielakModular (diagTrace G) (f_of n) (volume.restrict Set.univ) := by
            rw [genMusielakModular_def]
            exact lintegral_mono' (Measure.restrict_mono (subset_univ B') le_rfl) le_rfl
    have hgagl_mod : fracGagliardoModular 3 (1 / 2) G Set.univ (f_of n) ≤
        ENNReal.ofReal (120 * V₁ ^ 2 / L) := by
      let B := Metric.ball (c_of n) (2 * L)
      let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun x y ↦
        ENNReal.ofReal ((f_of n x - f_of n y) ^ 2 / 2) / edist x y ^ (4 : ℝ)
      have hF_meas : Measurable (Function.uncurry F) := by
        have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            ENNReal.ofReal ((f_of n p.1 - f_of n p.2) ^ 2 / 2) :=
          ENNReal.measurable_ofReal.comp
            (((((hf_lip n).continuous.comp continuous_fst).sub
              ((hf_lip n).continuous.comp continuous_snd)).pow 2).div_const 2).measurable
        exact hm1.div ((continuous_fst.edist continuous_snd).measurable.pow_const 4)
      have hF_symm : ∀ x y, F x y = F y x := fun x y ↦ by
        simp only [F, edist_comm, sub_sq]; ring_nf
      have hmod_le : fracGagliardoModular 3 (1 / 2) G Set.univ (f_of n) ≤
          ∫⁻ p, (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) *
            F p.1 p.2 ∂(volume.prod volume) := by
        rw [fracGagliardoModular_def, genMusielakModular_def,
          lintegral_fracGagliardoMeasure_eq_setLIntegral (by norm_num) Set.univ _,
          Set.univ_prod_univ, setLIntegral_univ]
        refine lintegral_mono fun p ↦ ?_
        rcases p with ⟨x, y⟩
        dsimp only
        rcases eq_or_ne x y with rfl | hxy
        · rw [fracDiffQuot_diag, norm_zero,
            (h14.isGenNFunction_univ.isNFunction (x, x)).map_zero,
            ENNReal.ofReal_zero, ENNReal.zero_div]
          exact zero_le
        · have hpos_d : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
          have hpt : ENNReal.ofReal (uncurryTwoPoint G (x, y)
              ‖fracDiffQuot (1 / 2) (f_of n) (x, y)‖) / edist x y ^ (3 : ℝ) = F x y := by
            rw [uncurryTwoPoint_apply, hG_eq, Real.norm_eq_abs, abs_abs, fracDiffQuot_def]
            have hsq : |((f_of n x - f_of n y) / ‖x - y‖ ^ (1 / 2 : ℝ))| ^ (2 : ℝ) / 2 =
                (f_of n x - f_of n y) ^ 2 / 2 / ‖x - y‖ := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, div_pow,
                ← Real.rpow_natCast (‖x - y‖ ^ _) 2, Nat.cast_ofNat, ← Real.rpow_mul hpos_d.le,
                show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
              ring
            rw [hsq]; dsimp only [F]
            rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_d,
              ENNReal.ofReal_rpow_of_pos hpos_d,
              ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos_d 3),
              ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos_d 4)]
            congr 1
            rw [div_div, mul_comm ‖x - y‖ _, ← Real.rpow_add_one hpos_d.ne',
              show (3 : ℝ) + 1 = 4 by norm_num]
          rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hpt]
          by_cases hxB : x ∈ B
          · simp only [Set.indicator_of_mem hxB]
            exact le_mul_of_one_le_left' (le_add_right le_rfl)
          · by_cases hyB : y ∈ B
            · simp only [Set.indicator_of_mem hyB]
              exact le_mul_of_one_le_left' (le_add_left le_rfl)
            · have hxL : L ≤ ‖x - c_of n‖ := by
                have : 2 * L ≤ ‖x - c_of n‖ := by
                  simpa [B, Metric.mem_ball, dist_eq_norm, not_lt] using hxB
                linarith
              have hyL : L ≤ ‖y - c_of n‖ := by
                have : 2 * L ≤ ‖y - c_of n‖ := by
                  simpa [B, Metric.mem_ball, dist_eq_norm, not_lt] using hyB
                linarith
              simp [F, hf_zero n x hxL, hf_zero n y hyL]
      have hinner : ∀ x : EuclideanSpace ℝ (Fin 3),
          ∫⁻ y, F x y ∂volume ≤ ENNReal.ofReal ((15 / 2) * V₁ * L ^ (-4 : ℝ)) := fun x ↦ by
        have hsplit : ∫⁻ y, F x y ∂volume ≤
            ∫⁻ y in Metric.closedBall x L, F x y ∂volume +
              ∫⁻ y in (Metric.closedBall x L)ᶜ, F x y ∂volume := by
          calc ∫⁻ y, F x y ∂volume
              = ∫⁻ y in Metric.closedBall x L ∪ (Metric.closedBall x L)ᶜ, F x y ∂volume := by
                rw [union_compl_self, setLIntegral_univ]
            _ ≤ _ := lintegral_union_le _ _ _
        have hnear : ∫⁻ y in Metric.closedBall x L, F x y ∂volume ≤
            ENNReal.ofReal ((3 / 2) * V₁ * L ^ (-4 : ℝ)) := by
          have hm : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖ₑ ^ (-2 : ℝ) :=
            (measurable_const.sub measurable_id).eNorm.pow_const _
          have hle_pt : ∀ y, F x y ≤ ENNReal.ofReal ((1 / 2) * (L⁻¹) ^ 2 * H ^ 2) *
              ‖x - y‖ₑ ^ (-2 : ℝ) := fun y ↦ by
            rcases eq_or_ne x y with rfl | hxy
            · simp [F]
            · have hpos_d : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
              have hlip_bd : (f_of n x - f_of n y) ^ 2 / 2 ≤
                  (1 / 2) * (L⁻¹) ^ 2 * H ^ 2 * ‖x - y‖ ^ 2 := by
                have hd := (hf_lip n).dist_le_mul x y
                change |f_of n x - f_of n y| ≤ L⁻¹ * H * ‖x - y‖ at hd
                have hsq : (f_of n x - f_of n y) ^ 2 ≤ (L⁻¹ * H * ‖x - y‖) ^ 2 := by
                  rw [← sq_abs (f_of n x - f_of n y)]
                  exact sq_le_sq' (by linarith [abs_nonneg (f_of n x - f_of n y), hd]) hd
                linarith
              calc F x y ≤ ENNReal.ofReal ((1 / 2) * (L⁻¹) ^ 2 * H ^ 2 * ‖x - y‖ ^ 2) /
                      edist x y ^ (4 : ℝ) :=
                    ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hlip_bd) _
                _ = ENNReal.ofReal ((1 / 2) * (L⁻¹) ^ 2 * H ^ 2) * ‖x - y‖ₑ ^ (-2 : ℝ) := by
                    rw [ENNReal.ofReal_mul (by positivity), mul_div_assoc]
                    congr 1
                    rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_d,
                      ENNReal.ofReal_rpow_of_pos hpos_d,
                      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos_d 4),
                      ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_sub hpos_d]
                    norm_num
          refine (setLIntegral_mono_ae' isClosed_closedBall.measurableSet
            (ae_of_all _ fun y _ ↦ hle_pt y)).trans ?_
          have hs_fin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-2 : ℝ) := by
            rw [finrank_euclideanSpace_fin]; norm_num
          rw [lintegral_const_mul _ hm,
            TauCeti.setLIntegral_closedBall_enorm_sub_rpow hs_fin hLp.le x,
            finrank_euclideanSpace_fin, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          simp only [Nat.cast_ofNat]
          rw [show (3 : ℝ) + -2 = 1 by norm_num, Real.rpow_one, div_one, hH2]
          have hpow : (L⁻¹) ^ 2 * L ^ (-3 : ℝ) * L = L ^ (-4 : ℝ) := by
            rw [inv_pow, ← Real.rpow_natCast L 2, ← Real.rpow_neg hLp.le]
            nth_rw 3 [← Real.rpow_one L]
            rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]; norm_num
          calc 1 / 2 * (L⁻¹) ^ 2 * L ^ (-3 : ℝ) * (3 * V₁ * L)
              = 3 / 2 * V₁ * ((L⁻¹) ^ 2 * L ^ (-3 : ℝ) * L) := by ring
            _ = 3 / 2 * V₁ * L ^ (-4 : ℝ) := by rw [hpow]
        have hfar : ∫⁻ y in (Metric.closedBall x L)ᶜ, F x y ∂volume ≤
            ENNReal.ofReal (6 * V₁ * L ^ (-4 : ℝ)) := by
          have hle_pt : ∀ y ∈ (Metric.closedBall x L)ᶜ, F x y ≤ ENNReal.ofReal (2 * H ^ 2) *
              ENNReal.ofReal (‖x - y‖ ^ (-4 : ℝ)) := fun y hy ↦ by
            have hpos_d : 0 < ‖x - y‖ := by
              have h1 : L < ‖y - x‖ := by
                simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy
              rw [norm_sub_rev] at h1; exact hLp.trans h1
            have hsq_bd : (f_of n x - f_of n y) ^ 2 / 2 ≤ 2 * H ^ 2 := by
              have h1 : |f_of n x - f_of n y| ≤ 2 * H :=
                (abs_sub _ _).trans (by linarith [hf_le_H x, hf_le_H y])
              have h2 : (f_of n x - f_of n y) ^ 2 ≤ (2 * H) ^ 2 := by
                rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (f_of n x - f_of n y)]) h1
              linarith
            calc F x y ≤ ENNReal.ofReal (2 * H ^ 2) / edist x y ^ (4 : ℝ) :=
                  ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hsq_bd) _
              _ = ENNReal.ofReal (2 * H ^ 2) * ENNReal.ofReal (‖x - y‖ ^ (-4 : ℝ)) := by
                  rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos_d,
                    ENNReal.div_eq_inv_mul, mul_comm,
                    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hpos_d 4),
                    ← Real.rpow_neg hpos_d.le]
          have hm_far : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
              ENNReal.ofReal (‖x - y‖ ^ (-4 : ℝ)) :=
            ENNReal.measurable_ofReal.comp
              ((continuous_norm.measurable.comp (measurable_const.sub measurable_id)).pow_const _)
          refine (setLIntegral_mono_ae' isClosed_closedBall.measurableSet.compl
            (ae_of_all _ hle_pt)).trans ?_
          rw [lintegral_const_mul _ hm_far,
            setLIntegral_compl_closedBall_rpow_ce (by norm_num : (-4 : ℝ) < -3) x hLp,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [hH2, show (-4 : ℝ) + 3 = -1 by norm_num, show (-1 : ℝ) / -1 = 1 by norm_num]
          have hpow : L ^ (-3 : ℝ) * L ^ (-1 : ℝ) = L ^ (-4 : ℝ) := by
            rw [← Real.rpow_add hLp]; norm_num
          calc 2 * L ^ (-3 : ℝ) * (3 * V₁ * 1 * L ^ (-1 : ℝ))
              = 6 * V₁ * (L ^ (-3 : ℝ) * L ^ (-1 : ℝ)) := by ring
            _ = 6 * V₁ * L ^ (-4 : ℝ) := by rw [hpow]
        calc ∫⁻ y, F x y ∂volume
            ≤ ENNReal.ofReal ((3 / 2) * V₁ * L ^ (-4 : ℝ)) +
                ENNReal.ofReal (6 * V₁ * L ^ (-4 : ℝ)) := hsplit.trans (add_le_add hnear hfar)
          _ = ENNReal.ofReal ((15 / 2) * V₁ * L ^ (-4 : ℝ)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hg1_meas : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 :=
        ((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul hF_meas
      have hg2_meas : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2 :=
        ((measurable_const.indicator measurableSet_ball).comp measurable_snd).mul hF_meas
      have hprod1 : ∫⁻ p, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 ∂(volume.prod volume) ≤
          ENNReal.ofReal ((15 / 2) * V₁ * L ^ (-4 : ℝ)) * volume B := by
        rw [lintegral_prod _ hg1_meas.aemeasurable]
        have heq_x : ∀ x, ∫⁻ y, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * F x y ∂volume =
            B.indicator (fun z ↦ ∫⁻ y, F z y ∂volume) x := fun x ↦ by
          by_cases hx : x ∈ B <;> simp [hx]
        simp_rw [heq_x]; rw [lintegral_indicator measurableSet_ball]
        exact (lintegral_mono hinner).trans_eq (setLIntegral_const B _)
      have hprod2 : ∫⁻ p, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2 ∂(volume.prod volume) ≤
          ENNReal.ofReal ((15 / 2) * V₁ * L ^ (-4 : ℝ)) * volume B := by
        rw [lintegral_prod_symm _ hg2_meas.aemeasurable]
        have heq_y : ∀ y, ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * F x y ∂volume =
            B.indicator (fun z ↦ ∫⁻ x, F z x ∂volume) y := fun y ↦ by
          by_cases hy : y ∈ B
          · simp only [Set.indicator_of_mem hy, one_mul]
            exact lintegral_congr fun x ↦ hF_symm x y
          · simp [hy]
        simp_rw [heq_y]; rw [lintegral_indicator measurableSet_ball]
        exact (lintegral_mono hinner).trans_eq (setLIntegral_const B _)
      calc fracGagliardoModular 3 (1 / 2) G Set.univ (f_of n)
          ≤ ∫⁻ p, (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * F p.1 p.2 +
              B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * F p.1 p.2) ∂(volume.prod volume) :=
            hmod_le.trans (lintegral_mono fun _ ↦ by rw [add_mul])
        _ = _ := lintegral_add_left hg1_meas _
        _ ≤ ENNReal.ofReal ((15 / 2) * V₁ * L ^ (-4 : ℝ)) * volume B +
              ENNReal.ofReal ((15 / 2) * V₁ * L ^ (-4 : ℝ)) * volume B :=
            add_le_add hprod1 hprod2
        _ = ENNReal.ofReal (15 * V₁ * L ^ (-4 : ℝ)) * volume B := by
            rw [← two_mul, ← mul_assoc]; congr 1
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
        _ = ENNReal.ofReal (120 * V₁ ^ 2 / L) := by
            dsimp [B]
            rw [volume_ball_three_ce (c_of n) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow : L ^ (-4 : ℝ) * (2 * L) ^ 3 = 8 / L := by
              rw [mul_pow, ← Real.rpow_natCast L 3, mul_left_comm, ← Real.rpow_add hLp,
                show (-4 : ℝ) + ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
              ring
            calc 15 * V₁ * L ^ (-4 : ℝ) * ((2 * L) ^ 3 * V₁)
                = 15 * V₁ ^ 2 * (L ^ (-4 : ℝ) * (2 * L) ^ 3) := by ring
              _ = 120 * V₁ ^ 2 / L := by rw [hpow]; ring
    have hi_diag := integrable_of_memGenMusielakOrlicz h14.isGenNFunction_univ.diagTrace
      h14.hasUniformScalingBounds_univ.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz (u n).toMusielakOrlicz)
    have hi_gagl := integrable_of_memGenMusielakOrlicz h14.isGenNFunction_univ
      h14.hasUniformScalingBounds_univ (u n).memGenMusielakOrlicz_fracDiffQuot
    have hmod_diag_eq : ENNReal.ofReal
        (musielakIntegral (diagTrace G) (u n) (volume.restrict Set.univ)) =
        genMusielakModular (diagTrace G) (f_of n) (volume.restrict Set.univ) :=
      (ofReal_musielakIntegral_eq_genMusielakModular h14.isGenNFunction_univ.diagTrace
        hi_diag).trans (genMusielakModular_congr_ae (hae_u n))
    have hmod_gagl_eq : ENNReal.ofReal (fracGagliardoIntegral 3 (1 / 2) G Set.univ (u n)) =
        fracGagliardoModular 3 (1 / 2) G Set.univ (f_of n) := by
      rw [fracGagliardoIntegral_def,
        ofReal_musielakIntegral_eq_genMusielakModular h14.isGenNFunction_univ hi_gagl,
        ← fracGagliardoModular_def, fracGagliardoModular_congr_ae (1 / 2) G (hae_u n)]
    have hdiag_norm : ‖(u n).toMusielakOrlicz‖ ≤ 4 * V₁ + 1 := by
      rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def,
        eMusielakLuxemburgNorm_congr_ae (hae_u n)]
      have hle := (eMusielakLuxemburgNorm_le_genMusielakModular_add_one
        h14.isGenNFunction_univ.diagTrace (f_of n) (volume.restrict Set.univ)).trans
        (add_le_add hdiag_up le_rfl)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one] at hle
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    have hgagl_le_const : fracGagliardoModular 3 (1 / 2) G Set.univ (f_of n) ≤
        ENNReal.ofReal (120 * V₁ ^ 2) :=
      hgagl_mod.trans (ENNReal.ofReal_le_ofReal (div_le_self (by positivity) hL1))
    have hgagl_norm : ‖(u n).diffQuotOrlicz‖ ≤ 120 * V₁ ^ 2 + 1 := by
      have hae_dq := (FractionalMusielakSobolev.coeFn_diffQuotOrlicz (u n)).trans
        (fracDiffQuot_congr_ae (1 / 2) (hae_u n))
      rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def,
        eMusielakLuxemburgNorm_congr_ae hae_dq]
      have hg' : genMusielakModular (uncurryTwoPoint G) (fracDiffQuot (1 / 2) (f_of n))
          (fracGagliardoMeasure 3 Set.univ) ≤ ENNReal.ofReal (120 * V₁ ^ 2) := by
        rwa [← fracGagliardoModular_def]
      have hle := (eMusielakLuxemburgNorm_le_genMusielakModular_add_one
        h14.isGenNFunction_univ _ _).trans (add_le_add hg' le_rfl)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one] at hle
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    refine ⟨(ENNReal.ofReal_le_ofReal_iff
        (musielakIntegral_nonneg h14.isGenNFunction_univ.diagTrace _ _)).1
        (hmod_diag_eq.symm ▸ hdiag_lo),
      by rw [FractionalMusielakSobolev.norm_def]; exact add_le_add hdiag_norm hgagl_norm,
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hmod_gagl_eq.symm ▸ hgagl_mod)⟩
  obtain ⟨u₀, φ, hφ_mono, hw⟩ := FractionalMusielakSobolev.exists_subseq_weak_tendsto
    h14.hg_lo h14.hg_le h14.hasUniformScalingBounds_univ ⟨_, fun n ↦ (hbounds n).2.1⟩
  let v : ℕ → FractionalMusielakSobolev 3 (1 / 2) G Set.univ := fun k ↦ u (φ k)
  have hu₀_zero : u₀ = 0 := by
    have hw_orlicz := FractionalMusielakSobolev.tendsto_toWeakSpace_toMusielakOrlicz hw
    let μ := volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
    have hcomp_bd : ∀ x : EuclideanSpace ℝ (Fin 3),
        genComplement (diagTrace G) x ‖(1 : ℝ)‖ ≤ 1 := fun x ↦ by
      rw [genComplement_apply, norm_one, nComplement_def]
      refine csSup_le ⟨0, 0, le_rfl, by simp [diagTrace_apply, hG_eq]⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      rw [abs_one, mul_one, diagTrace_apply, hG_eq, abs_of_nonneg hτ, Real.rpow_two]
      nlinarith [sq_nonneg (τ - 1)]
    have hint_zero_on : ∀ (m : ℕ) {E : Set (EuclideanSpace ℝ (Fin 3))},
        MeasurableSet E → E ⊆ Metric.ball 0 ((m : ℝ) + 1) → ∫ x in E, u₀ x ∂μ = 0 := by
      intro m E hEm hE_sub
      have hE_fin : μ E ≠ ∞ := by
        refine lt_top_iff_ne_top.1 ((measure_mono hE_sub).trans_lt ?_)
        dsimp [μ]; rw [Measure.restrict_univ]; exact measure_ball_lt_top
      let indE : MusielakOrliczSpace ℝ (genComplement (diagTrace G)) μ :=
        MusielakOrliczSpace.indicatorConstOfBdd hEm hE_fin (1 : ℝ) ⟨1, fun x _ ↦ hcomp_bd x⟩
      have hindE_coe := MusielakOrliczSpace.coeFn_indicatorConstOfBdd
        (Φ := genComplement (diagTrace G)) hEm hE_fin (1 : ℝ) ⟨1, fun x _ ↦ hcomp_bd x⟩
      let Λ : StrongDual ℝ (MusielakOrliczSpace ℝ (diagTrace G) μ) :=
        (MusielakOrliczSpace.dualityPairing (E := ℝ) (Φ := diagTrace G) (μ := μ)).flip indE
      have hΛ_apply : ∀ g : MusielakOrliczSpace ℝ (diagTrace G) μ,
          Λ g = ∫ x in E, g x ∂μ := fun g ↦ by
        change MusielakOrliczSpace.dualityPairing g indE = ∫ x in E, g x ∂μ
        rw [MusielakOrliczSpace.dualityPairing_apply, ← integral_indicator hEm]
        refine integral_congr_ae (hindE_coe.mono fun x hx ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, hx]
        change E.indicator (fun _ ↦ (1 : ℝ)) x * g x = E.indicator (⇑g) x
        by_cases hxE : x ∈ E
        · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, one_mul]
        · rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxE, zero_mul]
      have hΛ_cont : Continuous (fun w : WeakSpace ℝ (MusielakOrliczSpace ℝ (diagTrace G) μ) ↦
          (topDualPairing ℝ (MusielakOrliczSpace ℝ (diagTrace G) μ)).flip w Λ) :=
        WeakBilin.eval_continuous _ Λ
      have hΛ_lim : Tendsto (fun k ↦ Λ (v k).toMusielakOrlicz) atTop
          (𝓝 (Λ u₀.toMusielakOrlicz)) :=
        (hΛ_cont.tendsto (toWeakSpace ℝ _ u₀.toMusielakOrlicz)).comp hw_orlicz
      have hΛ_ev0 : ∀ᶠ k in atTop, Λ (v k).toMusielakOrlicz = 0 := by
        filter_upwards [hφ_mono.tendsto_atTop.eventually (eventually_gt_atTop m)] with k hk
        rw [hΛ_apply]
        have hae0 : ∀ᵐ x ∂μ.restrict E, (v k).toMusielakOrlicz x = 0 := by
          have hae_E : ∀ᵐ x ∂μ.restrict E, (v k).toMusielakOrlicz x = f_of (φ k) x :=
            ae_restrict_of_ae (hae_u (φ k))
          filter_upwards [hae_E, ae_restrict_mem hEm] with x hx hxE
          rw [hx]
          refine hf_zero (φ k) x ?_
          have hnorm_x : ‖x‖ < (m : ℝ) + 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using hE_sub hxE
          have hnorm_c : ‖c_of (φ k)‖ = 3 * L_of (φ k) := by
            dsimp [c_of]
            rw [PiLp.norm_single,
              Real.norm_of_nonneg (mul_nonneg (by norm_num) (hL_pos (φ k)).le)]
          have htri := norm_sub_norm_le (c_of (φ k)) x
          rw [norm_sub_rev, hnorm_c] at htri
          have hm_lt : (m : ℝ) + 1 ≤ L_of (φ k) := by
            dsimp [L_of]; exact_mod_cast Nat.le_add_right_of_le hk
          linarith
        exact integral_eq_zero_of_ae hae0
      have h0 := tendsto_nhds_unique hΛ_lim
        (tendsto_const_nhds.congr' (hΛ_ev0.mono fun _ h ↦ h.symm))
      rwa [hΛ_apply] at h0
    apply FractionalMusielakSobolev.ext
    have hu₀_meas := MusielakOrliczSpace.stronglyMeasurable u₀.toMusielakOrlicz
    have hu₀_int_ball : ∀ m : ℕ, IntegrableOn (⇑u₀) (Metric.ball 0 ((m : ℝ) + 1)) μ := fun m ↦ by
      let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ((m : ℝ) + 1)
      have hB_fin : μ B ≠ ∞ := by
        dsimp [μ]; rw [Measure.restrict_univ]; exact measure_ball_lt_top.ne
      let indB : MusielakOrliczSpace ℝ (genComplement (diagTrace G)) μ :=
        MusielakOrliczSpace.indicatorConstOfBdd measurableSet_ball hB_fin (1 : ℝ)
          ⟨1, fun x _ ↦ hcomp_bd x⟩
      have hi := MusielakOrliczSpace.integrable_mul u₀.toMusielakOrlicz indB
      have hae_mul : (fun x ↦ u₀ x * indB x) =ᵐ[μ] B.indicator (⇑u₀) := by
        filter_upwards [MusielakOrliczSpace.coeFn_indicatorConstOfBdd
          (Φ := genComplement (diagTrace G)) measurableSet_ball hB_fin (1 : ℝ)
          ⟨1, fun x _ ↦ hcomp_bd x⟩] with x hx
        rw [hx]
        change u₀ x * B.indicator (fun _ ↦ (1 : ℝ)) x = B.indicator (⇑u₀) x
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, mul_one]
        · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB, mul_zero]
      exact (integrable_indicator_iff measurableSet_ball).1 (hi.congr hae_mul)
    have hball_ae0 : ∀ m : ℕ, ∀ᵐ x ∂μ, x ∈ Metric.ball 0 ((m : ℝ) + 1) → u₀ x = 0 := fun m ↦ by
      let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ((m : ℝ) + 1)
      let Epos := B ∩ {x | 0 ≤ u₀ x}
      let Eneg := B ∩ {x | u₀ x ≤ 0}
      have hEm_pos : MeasurableSet Epos :=
        measurableSet_ball.inter (measurableSet_le measurable_const hu₀_meas.measurable)
      have hEm_neg : MeasurableSet Eneg :=
        measurableSet_ball.inter (measurableSet_le hu₀_meas.measurable measurable_const)
      have h1 : ∀ᵐ x ∂μ.restrict Epos, u₀ x = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem hEm_pos fun _ hx ↦ hx.2)
          ((hu₀_int_ball m).mono_set inter_subset_left)).1
          (hint_zero_on m hEm_pos inter_subset_left)
      have h2 : ∀ᵐ x ∂μ.restrict Eneg, -u₀ x = 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem hEm_neg fun _ hx ↦ neg_nonneg.2 hx.2)
          (((hu₀_int_ball m).mono_set inter_subset_left).neg)).1 ?_
        rw [integral_neg, hint_zero_on m hEm_neg inter_subset_left, neg_zero]
      filter_upwards [ae_imp_of_ae_restrict h1, ae_imp_of_ae_restrict h2] with x hx1 hx2 hxB
      rcases le_total 0 (u₀ x) with hge | hle
      · exact hx1 ⟨hxB, hge⟩
      · exact neg_eq_zero.1 (hx2 ⟨hxB, hle⟩)
    filter_upwards [ae_all_iff.2 hball_ae0,
      FractionalMusielakSobolev.coeFn_zero (d := 3) (s := 1 / 2) (G := G) (Ω := Set.univ)]
      with x hx hz0
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    rw [hz0, Pi.zero_apply]
    exact hx m (by simpa [Metric.mem_ball, dist_zero_right] using hm.trans (lt_add_one _))
  rw [hu₀_zero] at hw
  have ha_one : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ, a x y t = 1 := fun _ _ t ↦ by
    dsimp [a]; rw [show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero]
  have hfderiv_eq : ∀ k, fracGagliardoFDeriv h14.isGenNFunctionDensity_univ h14.hg_lo h14.hg_le
      h14.hasUniformSimonenkoBounds_univ (v k) (v k - 0) =
      2 * fracGagliardoIntegral 3 (1 / 2) G Set.univ (v k) := fun k ↦ by
    rw [sub_zero, (weak_diff_gagliardo h14 (v k)).2 (v k), fracGagliardoIntegral_def,
      musielakIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rcases lt_trichotomy (fracDiffQuot (1 / 2) (v k) p) 0 with hlt | h0 | hgt
    · have hpos : 0 < -fracDiffQuot (1 / 2) (v k) p := neg_pos.2 hlt
      have hfl := twoPointFlux_neg a p.1 p.2 (-fracDiffQuot (1 / 2) (v k) p)
      rw [neg_neg, twoPointFlux_of_pos a p.1 p.2 hpos] at hfl
      rw [hfl, ha_one p.1 p.2, uncurryTwoPoint_apply, hG_eq, Real.norm_eq_abs, abs_abs,
        Real.rpow_two, sq_abs]
      ring
    · rw [h0, twoPointFlux_zero, zero_mul, uncurryTwoPoint_apply, hG_eq, norm_zero, abs_zero]
      norm_num
    · rw [twoPointFlux_of_pos a p.1 p.2 hgt, ha_one p.1 p.2, uncurryTwoPoint_apply, hG_eq,
        Real.norm_eq_abs, abs_abs, Real.rpow_two, sq_abs]
      ring
  have hfderiv_lim : Tendsto (fun k ↦ fracGagliardoFDeriv h14.isGenNFunctionDensity_univ h14.hg_lo
      h14.hg_le h14.hasUniformSimonenkoBounds_univ (v k) (v k - 0)) atTop (𝓝 0) := by
    simp_rw [hfderiv_eq]
    refine squeeze_zero (fun _ ↦ mul_nonneg zero_le_two
      (fracGagliardoIntegral_nonneg (1 / 2) h14.isGenNFunction_univ _ _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hbounds (φ k)).2.2 zero_le_two) ?_
    have hdiv0 : Tendsto (fun n : ℕ ↦ 2 * (120 * V₁ ^ 2 / L_of n)) atTop (𝓝 0) := by
      simpa [L_of, mul_zero] using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ 120 * V₁ ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul 2
    exact hdiv0.comp hφ_mono.tendsto_atTop
  have hnot_strong : ¬ Tendsto v atTop (𝓝 0) := by
    intro hstr
    have hto0 : Tendsto (fun k ↦ ‖(v k).toMusielakOrlicz‖) atTop (𝓝 0) := by
      have h1 := ((FractionalMusielakSobolev.toMusielakOrliczCLM 3 (1 / 2) G
        Set.univ).continuous.tendsto 0).comp hstr
      simpa using h1.norm
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hto0 (min (1 / 2) ((V₁ / 128) ^ (1 / 2 : ℝ)))
      (lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
    have hk_lt := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk_lt
    have hn_le1 : ‖(v K).toMusielakOrlicz‖ ≤ 1 :=
      hk_lt.le.trans ((min_le_left _ _).trans (by norm_num))
    have hn_sq : ‖(v K).toMusielakOrlicz‖ ^ (2 : ℝ) ≤ V₁ / 128 := by
      calc ‖(v K).toMusielakOrlicz‖ ^ (2 : ℝ)
          ≤ ((V₁ / 128) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) (hk_lt.le.trans (min_le_right _ _)) (by norm_num)
        _ = V₁ / 128 := by rw [← Real.rpow_mul (by positivity)]; norm_num
    have hup := (lem1_4 h14 (v K).toMusielakOrlicz).2
    rw [simonenkoUpper_of_le_one (by norm_num) le_rfl (norm_nonneg _) hn_le1] at hup
    have hlo := (hbounds (φ K)).1
    linarith [hlo, hup, hn_sq, hV₁_pos]
  exact ⟨a, h14, hbf, ha1, hg5, hmono, _hG_fact, v, hw, hfderiv_lim, hnot_strong⟩

/-! ### 7. Counterexample to un-repaired `Lemma 7.2` -/

/-- Counterexample to un-repaired `Lemma 7.2` (`main.tex:1244-1248`): for `h₁ ≡ 9` and
`h₂ ≡ 2` on `ℝ³` under the normalized modular `\widehat{B}_x(t) = (h₂(x))^{-1} |t|^{h₂(x)}`,
a ball `B` of measure `18` yields `u = 1_B ∈ L^{18}(ℝ³)` with `‖u‖_{L^{18}} = 1` so
`‖u‖^{h₁^-}_{L^{18}} + ‖u‖^{h₁^+}_{L^{18}} = 2`, whereas `‖|u|^{h₁}‖_{L^{h₂}} = 3 > 2`. -/
theorem lempx_unrepaired_counterexample :
    let h₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 9
    let h₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let Φ₁₂ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦ (h₁ x * h₂ x)⁻¹ * |t| ^ (h₁ x * h₂ x)
    let Φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦ (h₂ x)⁻¹ * |t| ^ h₂ x
    Measurable h₁ ∧ Measurable h₂ ∧
    (0 < (9 : ℝ)) ∧ (∀ x, (9 : ℝ) ≤ h₁ x ∧ h₁ x ≤ 9) ∧
    (1 < (2 : ℝ)) ∧ (∀ x, (2 : ℝ) ≤ h₂ x ∧ h₂ x ≤ 2) ∧
    (1 < (9 : ℝ) * 2) ∧
    ∃ (_ : Fact (IsGenNFunction Φ₁₂)) (u : MusielakOrliczSpace ℝ Φ₁₂ volume),
      ¬ (musielakLuxemburgNorm Φ₂ (fun x ↦ |u x| ^ h₁ x) volume ≤
          ‖u‖ ^ (9 : ℝ) + ‖u‖ ^ (9 : ℝ)) := by
  intro h₁ h₂ Φ₁₂ Φ₂
  have h12_all := rempx (X := EuclideanSpace ℝ (Fin 3)) (h₂ := fun x ↦ h₁ x * h₂ x)
    (by norm_num : (1 : ℝ) < 18) le_rfl (measurable_const.mul measurable_const)
    (fun _ ↦ by dsimp [h₁, h₂]; norm_num)
  have h2_all := rempx (X := EuclideanSpace ℝ (Fin 3)) (h₂ := h₂)
    (by norm_num : (1 : ℝ) < 2) le_rfl measurable_const (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  let _hΦ₁₂_fact : Fact (IsGenNFunction Φ₁₂) := ⟨h12_all.1⟩
  let _hΦ₂_fact : Fact (IsGenNFunction Φ₂) := ⟨h2_all.1⟩
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤).ne
  let R : ℝ := (18 / V₁) ^ ((1 : ℝ) / 3)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR3 : R ^ 3 = 18 / V₁ := by
    dsimp [R]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 R
  have hvol_B : volume B = ENNReal.ofReal 18 := by
    dsimp [B]; rw [volume_ball_three_ce 0 hR_pos, hR3, div_mul_cancel₀ _ hV₁_pos.ne']
  have hB_fin : volume B ≠ ∞ := by rw [hvol_B]; exact ENNReal.ofReal_ne_top
  let u : MusielakOrliczSpace ℝ Φ₁₂ volume :=
    MusielakOrliczSpace.indicatorConstOfBdd measurableSet_ball hB_fin (1 : ℝ)
      ⟨1 / 18, fun _ _ ↦ by dsimp [Φ₁₂, h₁, h₂]; norm_num⟩
  have hu_coe := MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := Φ₁₂)
    measurableSet_ball hB_fin (1 : ℝ) ⟨1 / 18, fun _ _ ↦ by dsimp [Φ₁₂, h₁, h₂]; norm_num⟩
  have hJ_u : musielakIntegral Φ₁₂ u volume = 1 := by
    rw [musielakIntegral_congr_ae hu_coe, musielakIntegral_def]
    have hpt : (fun x ↦ Φ₁₂ x ‖B.indicator (fun _ ↦ (1 : ℝ)) x‖) =
        B.indicator (fun _ ↦ (1 / 18 : ℝ)) := by
      ext x; by_cases hx : x ∈ B <;> simp [hx, Φ₁₂, h₁, h₂]; norm_num
    rw [hpt, integral_indicator measurableSet_ball, setIntegral_const, Measure.real_def, hvol_B,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hu_norm_le1 : ‖u‖ ≤ 1 := by
    have hlow := MusielakOrliczSpace.simonenkoLower_norm_le_musielakIntegral
      (by norm_num : (0 : ℝ) < 18) le_rfl h12_all.2.1 u
    rw [hJ_u] at hlow
    by_contra hgt; push Not at hgt
    rw [simonenkoLower_of_one_le le_rfl hgt.le] at hlow
    linarith [Real.one_lt_rpow hgt (by norm_num : (0 : ℝ) < 18)]
  let v : MusielakOrliczSpace ℝ Φ₂ volume :=
    MusielakOrliczSpace.indicatorConstOfBdd measurableSet_ball hB_fin (1 : ℝ)
      ⟨1 / 2, fun _ _ ↦ by dsimp [Φ₂, h₂]; norm_num⟩
  have hv_coe := MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := Φ₂)
    measurableSet_ball hB_fin (1 : ℝ) ⟨1 / 2, fun _ _ ↦ by dsimp [Φ₂, h₂]; norm_num⟩
  have hJ_v : musielakIntegral Φ₂ v volume = 9 := by
    rw [musielakIntegral_congr_ae hv_coe, musielakIntegral_def]
    have hpt : (fun x ↦ Φ₂ x ‖B.indicator (fun _ ↦ (1 : ℝ)) x‖) =
        B.indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      ext x; by_cases hx : x ∈ B <;> simp [hx, Φ₂, h₂]
    rw [hpt, integral_indicator measurableSet_ball, setIntegral_const, Measure.real_def, hvol_B,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hv_norm_ge3 : 3 ≤ ‖v‖ := by
    have hup := MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm
      (by norm_num : (0 : ℝ) < 2) le_rfl h2_all.2.1 v
    rw [hJ_v] at hup
    have hv_ge1 : 1 ≤ ‖v‖ := by
      by_contra hlt; push Not at hlt
      rw [simonenkoUpper_of_le_one (by norm_num) le_rfl (norm_nonneg v) hlt.le] at hup
      linarith [Real.rpow_le_one (norm_nonneg v) hlt.le (by norm_num : (0 : ℝ) ≤ 2)]
    rw [simonenkoUpper_of_one_le le_rfl hv_ge1, Real.rpow_two] at hup
    nlinarith [norm_nonneg v]
  have hae_pow : (fun x ↦ |u x| ^ h₁ x) =ᵐ[volume] ⇑v := by
    filter_upwards [hu_coe, hv_coe] with x hux hvx
    rw [hux, hvx]
    change |B.indicator (fun _ ↦ (1 : ℝ)) x| ^ h₁ x = B.indicator (fun _ ↦ (1 : ℝ)) x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; dsimp [h₁]; norm_num
    · rw [Set.indicator_of_notMem hx]; dsimp [h₁]; norm_num
  have hv_norm_eq : musielakLuxemburgNorm Φ₂ (fun x ↦ |u x| ^ h₁ x) volume = ‖v‖ := by
    rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def, musielakLuxemburgNorm_def,
      eMusielakLuxemburgNorm_congr_ae hae_pow]
  refine ⟨measurable_const, measurable_const, by norm_num, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    by norm_num, fun _ ↦ ⟨le_rfl, le_rfl⟩, by norm_num, _hΦ₁₂_fact, u, ?_⟩
  rw [hv_norm_eq]
  intro hbad
  have hu9 : ‖u‖ ^ (9 : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg u) hu_norm_le1 (by norm_num)
  linarith

/-! ### 8. Counterexamples to un-repaired `Theorem 1.6` -/

/-- Counterexample to un-repaired `Theorem 1.6` (`main.tex:389-398, 1307-1314`) when the
weight `b ∈ L^{\delta'(\cdot)}(ℝ^d)` is nonpositive a.e. (e.g. `b ≡ 0`): testing the weak
Euler--Lagrange identity `(7.1)` with `v = u` forces `u = 0` a.e., so *no* nontrivial
weak solution exists. -/
theorem thmv_nonpos_weight_no_nontrivial_solution {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus V₀ : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    {V b p : EuclideanSpace ℝ (Fin d) → ℝ} (hV₀ : 0 < V₀) (hV_lb : ∀ x, V₀ ≤ V x)
    (hb_nonpos : ∀ᵐ x ∂volume, b x ≤ 0)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ)
    (hV_int : Integrable (fun x ↦ V x * twoPointFlux a x x (u x) * u x) volume)
    (hb_int : Integrable (fun x ↦ b x * |u x| ^ (p x - 2) * u x * u x) volume)
    (hsol : fracGagliardoFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
        h.hasUniformSimonenkoBounds_univ u u +
      (∫ x, V x * twoPointFlux a x x (u x) * u x ∂volume) -
      (∫ x, b x * |u x| ^ (p x - 2) * u x * u x ∂volume) = 0) :
    u = 0 := by
  have hgagl_nn : 0 ≤ fracGagliardoFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
      h.hasUniformSimonenkoBounds_univ u u := by
    rw [(weak_diff_gagliardo h u).2 u]
    refine integral_nonneg fun p ↦ ?_
    rw [twoPointFlux_def]
    have hsm := h.isGenNFunctionDensity_univ.strictMono_flux p
    rcases le_or_gt 0 (fracDiffQuot s u p) with hge | hlt
    · have hfl_nn : 0 ≤ genFlux (uncurryTwoPoint a) p (fracDiffQuot s u p) := by
        simpa using hsm.monotone hge
      exact mul_nonneg hfl_nn hge
    · have hfl_np : genFlux (uncurryTwoPoint a) p (fracDiffQuot s u p) ≤ 0 := by
        simpa using hsm.monotone hlt.le
      exact mul_nonneg_of_nonpos_of_nonpos hfl_np hlt.le
  have hb_le0 : ∫ x, b x * |u x| ^ (p x - 2) * u x * u x ∂volume ≤ 0 := by
    refine integral_nonpos_of_ae (hb_nonpos.mono fun x hbx ↦ ?_)
    have h1 : 0 ≤ |u x| ^ (p x - 2) * (u x) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
    calc b x * |u x| ^ (p x - 2) * u x * u x
        = b x * (|u x| ^ (p x - 2) * (u x) ^ 2) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbx h1
  have hV_pt_nn : ∀ x, 0 ≤ V₀ * gMinus * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∧
      V₀ * gMinus * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ≤
        V x * twoPointFlux a x x (u x) * u x := fun x ↦ by
    have hN := (h.isGenNFunction_univ.diagTrace.isNFunction x)
    refine ⟨mul_nonneg (mul_nonneg hV₀.le h.hg_pos.le) (hN.nonneg _), ?_⟩
    rcases eq_or_ne (u x) 0 with hx0 | hx0
    · rw [hx0, norm_zero, hN.map_zero, twoPointFlux_zero]; ring_nf; exact le_rfl
    · have habs : 0 < |u x| := abs_pos.2 hx0
      have hfl : twoPointFlux a x x (u x) * u x = a x x |u x| * |u x| ^ 2 := by
        rw [twoPointFlux_def, genFlux_of_ne_zero _ _ hx0, uncurryTwoPoint_apply]
        have : u x * u x = |u x| ^ 2 := by rw [← sq, sq_abs]
        calc u x * a x x |u x| * u x = a x x |u x| * (u x * u x) := by ring
          _ = a x x |u x| * |u x| ^ 2 := by rw [this]
      have hsim := (hasSimonenkoBounds_iff.1
        (h.diagTrace_bounds (mem_univ x)).2.2 |u x| habs).1
      rw [Real.norm_eq_abs, hN.abs]
      calc V₀ * gMinus * diagTrace (twoPointNFunctionOfDensity a) x (u x)
          = V₀ * (gMinus * diagTrace (twoPointNFunctionOfDensity a) x |u x|) := by
            rw [hN.abs]; ring
        _ ≤ V x * (a x x |u x| * |u x| ^ 2) :=
            mul_le_mul (hV_lb x) hsim
              (mul_nonneg h.hg_pos.le (hN.nonneg |u x|)) (hV₀.le.trans (hV_lb x))
        _ = V x * twoPointFlux a x x (u x) * u x := by rw [← hfl]; ring
  have _ := hb_int
  have hV_le0 : ∫ x, V x * twoPointFlux a x x (u x) * u x ∂volume ≤ 0 := by linarith
  have hdiag_int : Integrable
      (fun x ↦ V₀ * gMinus * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖) volume := by
    have hi := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
      h.hasUniformScalingBounds_univ.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz u.toMusielakOrlicz)
    simpa [Measure.restrict_univ, FractionalMusielakSobolev.coeFn_def] using
      hi.const_mul (V₀ * gMinus)
  have hint_le : ∫ x, V₀ * gMinus * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume ≤ 0 :=
    (integral_mono hdiag_int hV_int fun x ↦ (hV_pt_nn x).2).trans hV_le0
  have hint_eq0 : ∫ x, V₀ * gMinus * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume = 0 :=
    le_antisymm hint_le (integral_nonneg fun x ↦ (hV_pt_nn x).1)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun x ↦ (hV_pt_nn x).1) hdiag_int).1 hint_eq0
  apply FractionalMusielakSobolev.ext
  have hae_r : ∀ᵐ x ∂volume.restrict Set.univ,
      V₀ * gMinus * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ = 0 :=
    ae_restrict_of_ae hae0
  filter_upwards [hae_r,
    FractionalMusielakSobolev.coeFn_zero (d := d) (s := s)
      (G := twoPointNFunctionOfDensity a) (Ω := Set.univ)] with x hx hz0
  rw [hz0, Pi.zero_apply]
  have hVG_ne : V₀ * gMinus ≠ 0 := (mul_pos hV₀ h.hg_pos).ne'
  have hΦ0 : diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ = 0 :=
    (mul_eq_zero.1 hx).resolve_left hVG_ne
  exact norm_eq_zero.1 ((h.isGenNFunction_univ.diagTrace.isNFunction x).eq_zero_iff.1 hΦ0)

/-- Proof-internal obstruction at the critical endpoint `\delta^+ p^+ = g^-_*` permitted by `\le`
in `Theorem 1.6` (`main.tex:389`): for `d = 3`, `s = 1 / 2`, `g^- = g^+ = 2` (`g^-_* = 3`),
`a ≡ 1`, `p ≡ 3 / 2 < g^-`, and `\delta ≡ 2` (`\delta^+ p^+ = 3 = g^-_*`), the target N-function
`\widehat{A}_x(t) = (1 / 3) |t|^3` is NOT essentially slower-growing than `\widehat{G}_x^*`,
blocking a direct appeal to compact embedding `Theorem 1.3` on `L^{\delta(\cdot)p(\cdot)}`
(while `Lemma 7.4`, `Lemma 7.5`, and `Theorem 1.6` still hold at `\delta^+ p^+ ≤ g^-_*` via
`varPower_q_pointwise_dom` and `b = b_k + r_k` truncation). -/
theorem thmv_critical_exponent_not_slow_growth :
    let a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ _ t ↦ t ^ ((2 : ℝ) - 2)
    let G := twoPointNFunctionOfDensity a
    let A : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ (3 : ℝ)⁻¹ * |t| ^ (3 : ℝ)
    AssumesG14 3 (1 / 2) Set.univ a 2 2 ∧
    fracSobolevConjugateExp 3 (1 / 2) 2 = 3 ∧
    ¬ EssentialSlowGrowthOn Set.univ A
        (fun x ↦ fracSobolevConjugate 3 (1 / 2) (diagTrace G x)) := by
  intro a G A
  have h14 : AssumesG14 3 (1 / 2) Set.univ a 2 2 :=
    assumesG14_const_rpow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl (by norm_num) (by norm_num [fracSobolevConjugateExp_def])
  have hexp : fracSobolevConjugateExp 3 (1 / 2) 2 = 3 := by
    norm_num [fracSobolevConjugateExp_def]
  refine ⟨h14, hexp, fun hsg ↦ ?_⟩
  let C1 : ℝ := fracSobolevConjugate 3 (1 / 2) (diagTrace G 0) 1
  have hC1_pos : 0 < C1 :=
    (isGenNFunction_iff.1 (h14.isGenNFunction_univ.diagTrace.fracSobolevConjugate
      (by norm_num) (by norm_num) fun x ↦
        assumesG5_of_lt_dim isOpen_univ h14 (by norm_num) x (mem_univ x))).2 0
      |>.pos_of_ne_zero one_ne_zero
  let ε : ℝ := (6 * C1)⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨T, _, hT⟩ := hsg 1 zero_lt_one ε hε
  let t : ℝ := max 1 T
  have ht_ge1 : 1 ≤ t := le_max_left 1 T
  have ht_geT : T ≤ |t| := (le_max_right 1 T).trans (le_abs_self t)
  have hbad := hT 0 (mem_univ 0) t ht_geT
  rw [one_mul] at hbad
  have hstar_up := (lem2_2 isOpen_univ h14 (by norm_num) (mem_univ (0 : EuclideanSpace ℝ (Fin 3)))
    (zero_le_one.trans ht_ge1) zero_le_one).2
  rw [mul_one, hexp, simonenkoUpper_of_one_le le_rfl ht_ge1] at hstar_up
  have hA_eq : A 0 t = (3 : ℝ)⁻¹ * t ^ (3 : ℝ) := by
    dsimp [A]; rw [abs_of_nonneg (zero_le_one.trans ht_ge1)]
  have ht3_pos : 0 < t ^ (3 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le ht_ge1) _
  have hle : (3 : ℝ)⁻¹ * t ^ (3 : ℝ) ≤ (6 * C1)⁻¹ * (t ^ (3 : ℝ) * C1) :=
    (hA_eq ▸ hbad).trans (mul_le_mul_of_nonneg_left hstar_up hε.le)
  have hsimp : (6 * C1)⁻¹ * (t ^ (3 : ℝ) * C1) = (6 : ℝ)⁻¹ * t ^ (3 : ℝ) := by
    field_simp [hC1_pos.ne']
  rw [hsimp] at hle
  linarith [mul_lt_mul_of_pos_right (by norm_num : (6 : ℝ)⁻¹ < 3⁻¹) ht3_pos]

end
end
end Papers.arxiv_2302_09073
