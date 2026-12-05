module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.FourBallBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Off-Diagonal Four-Ball Bound and the Reduced Non-Negativity Lemma (`I(f) ≥ II(f)`)

Complete formalization of Section 5 (Lemma 8) and Section 3.3 (Lemma 6) of Lars Becker,
*Sharp Fourier extension for functions with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- `Papers.arxiv_2304_02345.termII_off_center_le`:
  `II(f) ≤ I₁(f) + 9 · (101/100) π ∫_{B_ε(0)} ‖u‖² |f(u)|² du` (Lemma 8).
- `Papers.arxiv_2304_02345.reduced_lemma`:
  `termII f ≤ termI f` for every `ε ≤ 1 / 20` (Lemma 6).
- `Papers.arxiv_2304_02345.reduced_lemma_of_isHomogMode`:
  `0 ≤ (sesquilinearB f f).re` on every localized homogeneous mode subspace `X_{d, ε}` (`d : ℤ`)
  for `ε ≤ 1 / 20`.

## Source correspondence

In `main.tex`:
- Section 5, Lemma `\label{lem II est}` (lines 401–467): `termII_off_center_le`.
- Section 3.3, Lemma `\label{ReducedLemma}` (lines 283–316): `reduced_lemma`,
  `reduced_lemma_of_isHomogMode`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace

namespace Papers.arxiv_2304_02345

/-- Off-center four-ball bound `II(f) ≤ I₁(f) + 9 · (101/100) π ∫_{B_ε(0)} ‖u‖² |f(u)|² du`
for every `0 < ε ≤ 1 / 20` (Lemma 8, `\label{lem II est}` of `arXiv:2304.02345`). -/
theorem termII_off_center_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 20)
    {f : (Fin 3 → ℝ) → ℂ} (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_anti : IsAntipodal3 f)
    (hf_loc : IsLocalized3 ε f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖) :
    termII f ≤
      termIBall ε 0 f +
        9 * ((101 / 100) * Real.pi) *
          ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
            ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ)
  have hg_m : Measurable g := measurable_triplePushforwardENNReal hf_m.eNorm
  have hg_rot : ∀ (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)), g (rotE2 φ x) = g x :=
    triplePushforwardENNReal_abs_rotE2 hf_per hf_shift
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖f (polarTheta p.1 p.2).ofLp‖ₑ
  have hm_polar : Measurable fun p : ℝ × ℝ ↦ (polarTheta p.1 p.2).ofLp := by
    have heq : (fun p : ℝ × ℝ ↦ (polarTheta p.1 p.2).ofLp) =
        fun p : ℝ × ℝ ↦
          ((p.1 * Real.cos p.2) • polarBasisE1 + (p.1 * Real.sin p.2) • polarBasisE2).ofLp := by
      ext p; rw [polarTheta_def]
    rw [heq]
    exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp
      (((measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).smul_const
        polarBasisE1).add
       ((measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd)).smul_const
        polarBasisE2))
  have hF_m : Measurable F := hf_m.eNorm.comp hm_polar
  have hF_per : ∀ s α, F (s, α + 2 * Real.pi) = F (s, α) := fun s α ↦ by
    have hpol : polarTheta s (α + 2 * Real.pi) = polarTheta s α := by
      rw [polarTheta_def, polarTheta_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp [F, hpol]
  let B1 := ballFiberDensity ε F
  let B2 := ballFiberDensity ε (fun p ↦ F (p.1, p.2 + 4 * Real.pi / 3))
  let B3 := ballFiberDensity ε (fun p ↦ F (p.1, p.2 + 2 * Real.pi / 3))
  have hm_B1 : Measurable B1 := measurable_ballFiberDensity hε0.le hε hF_m
  have hm_B2 : Measurable B2 := measurable_ballFiberDensity hε0.le hε
    (hF_m.comp (measurable_fst.prodMk (measurable_snd.add_const _)))
  have hm_B3 : Measurable B3 := measurable_ballFiberDensity hε0.le hε
    (hF_m.comp (measurable_fst.prodMk (measurable_snd.add_const _)))
  let D_sum : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (2 * Real.sqrt 3) * (B1 v + B2 v + B3 v)
  have hm_D : Measurable D_sum :=
    measurable_const.mul ((hm_B1.add hm_B2).add hm_B3)
  let S_hi : Set (EuclideanSpace ℝ (Fin 2)) := {x | 5 ≤ ‖x‖ ^ 2}
  let S_lo : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ^ 2 < 5}
  have hS_hi_m : MeasurableSet S_hi :=
    (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
  have hS_lo_eq : S_lo = S_hiᶜ := by ext x; simp [S_lo, S_hi]
  have hS_lo_m : MeasurableSet S_lo := by rw [hS_lo_eq]; exact hS_hi_m.compl
  have hpush_test : ∀ {Φ : ℝ → ℝ≥0∞}, Measurable Φ →
      (∀ v, 5 ≤ v → Φ v = 0) →
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), Φ (‖x‖ ^ 2 - 1) * g x =
        ENNReal.ofReal Real.pi * ∫⁻ v in Ioi (-1 : ℝ), Φ v * D_sum v := by
    intro Φ hΦ hΦ_hi
    have hG_m : Measurable fun θ : Fin 3 → ℝ ↦ Φ (weightA θ - 1) * ‖f θ‖ₑ :=
      (hΦ.comp ((measurable_sumThree3.norm.pow_const 2).sub measurable_const)).mul hf_m.eNorm
    have hG_per : ∀ θ i,
        Φ (weightA (Function.update θ i (θ i + 2 * Real.pi)) - 1) *
          ‖f (Function.update θ i (θ i + 2 * Real.pi))‖ₑ =
        Φ (weightA θ - 1) * ‖f θ‖ₑ := by
      intro θ i
      have hupd : sumThree (Function.update θ i (θ i + 2 * Real.pi)) = sumThree θ := by
        simp only [sumThree_def, Function.update_apply]
        fin_cases i <;> simp [circlePoint_add_two_pi]
      rw [weightA_def, hupd, ← weightA_def, ← ofReal_norm, hf_per θ i, ofReal_norm]
    have hG_shift : ∀ (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        Φ (weightA ((hyperplaneMap u + t • diagVec3).ofLp) - 1) *
          ‖f ((hyperplaneMap u + t • diagVec3).ofLp)‖ₑ =
        Φ (weightA (hyperplaneMap u) - 1) * ‖f (hyperplaneMap u).ofLp‖ₑ := by
      intro u t
      have hvec : (hyperplaneMap u + t • diagVec3).ofLp =
          fun i ↦ (hyperplaneMap u).ofLp i + t := by ext i; simp [diagVec3_apply]
      rw [hvec]
      have hw : weightA (fun i ↦ (hyperplaneMap u).ofLp i + t) = weightA (hyperplaneMap u) := by
        rw [weightA_eq_cos, weightA_eq_cos]; ring_nf
      rw [hw, ← ofReal_norm, hf_shift t, ofReal_norm]
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦ Φ (‖x‖ ^ 2 - 1)
    have hΨ : Measurable Ψ := hΦ.comp ((continuous_norm.pow 2).sub continuous_const).measurable
    change ∫⁻ x : EuclideanSpace ℝ (Fin 2), Ψ x * g x = _
    rw [lintegral_triplePushforwardENNReal_mul hΨ hf_m.eNorm
      (fun θ i ↦ by simp [hf_per θ i])]
    dsimp only [Ψ]
    simp only [weightA_def] at hG_m hG_per hG_shift
    rw [← lintegral_cube2Pi3_eq_iterated hG_m,
      lintegral_cube2Pi3_eq_lintegral_domainCShift2 hG_m hG_per hG_shift]
    let B_0 := Metric.ball (ballCenter2D 0) ε
    let B_1 := Metric.ball (ballCenter2D 1) ε
    let B_2 := Metric.ball (ballCenter2D 2) ε
    let B_3 := Metric.ball (ballCenter2D 3) ε
    let U := B_0 ∪ B_1 ∪ B_2 ∪ B_3
    have hU_sub : U ⊆ domainCShift2 := by
      intro u hu; rcases hu with (((h0 | h1) | h2) | h3)
      · exact ball_ballCenter2D_subset_domainCShift2 hε 0 h0
      · exact ball_ballCenter2D_subset_domainCShift2 hε 1 h1
      · exact ball_ballCenter2D_subset_domainCShift2 hε 2 h2
      · exact ball_ballCenter2D_subset_domainCShift2 hε 3 h3
    have hU_m : MeasurableSet U :=
      ((measurableSet_ball.union measurableSet_ball).union measurableSet_ball).union
        measurableSet_ball
    have hdisj := pairwise_disjoint_ball_ballCenter2D hε
    have hd01 : Disjoint B_0 B_1 := hdisj (by decide)
    have hd01_2 : Disjoint (B_0 ∪ B_1) B_2 :=
      Set.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩
    have hd012_3 : Disjoint (B_0 ∪ B_1 ∪ B_2) B_3 :=
      Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨hdisj (by decide), hdisj (by decide)⟩, hdisj (by decide)⟩
    have hdom_eq_U :
        ∫⁻ u in domainCShift2,
          Φ (‖sumThree (hyperplaneMap u).ofLp‖ ^ 2 - 1) * ‖f (hyperplaneMap u).ofLp‖ₑ =
        ∫⁻ u in U,
          Φ (‖sumThree (hyperplaneMap u).ofLp‖ ^ 2 - 1) * ‖f (hyperplaneMap u).ofLp‖ₑ := by
      rw [← lintegral_indicator measurableSet_domainCShift2, ← lintegral_indicator hU_m]
      refine lintegral_congr fun u ↦ ?_
      by_cases huU : u ∈ U
      · simp [huU, hU_sub huU]
      · simp only [huU, not_false_eq_true, indicator_of_notMem]
        by_cases huD : u ∈ domainCShift2
        · simp [huD, f_hyperplaneMap_eq_zero_of_not_mem_fourBalls hε hf_loc huD huU]
        · simp [huD]
    rw [hdom_eq_U, lintegral_union measurableSet_ball hd012_3,
      lintegral_union measurableSet_ball hd01_2, lintegral_union measurableSet_ball hd01]
    have hB0_zero :
        ∫⁻ u in B_0,
          Φ (‖sumThree (hyperplaneMap u).ofLp‖ ^ 2 - 1) * ‖f (hyperplaneMap u).ofLp‖ₑ = 0 := by
      refine setLIntegral_eq_zero measurableSet_ball fun u hu ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_zero, sub_zero] at hu
      have ha6 := weightA_ge_six_of_norm_lt
        (by rw [norm_hyperplaneMap]; linarith [Real.pi_gt_three] :
          ‖hyperplaneMap u‖ < Real.pi / 6)
      rw [weightA_def] at ha6
      simp [hΦ_hi (‖sumThree (hyperplaneMap u).ofLp‖ ^ 2 - 1) (by linarith)]
    rw [hB0_zero, zero_add]
    have hball_j : ∀ (j : Fin 4) (δ γ : ℝ),
        (∀ v : EuclideanSpace ℝ (Fin 2),
          weightA (hyperplaneMap (ballCenter2D j + v)).ofLp - 1 =
            weightC4SubOne ‖v‖ (Complex.arg ⟨v 0, v 1⟩ + δ)) →
        0 ≤ δ →
        δ ≤ 2 * Real.pi →
        δ + γ = 2 * Real.pi →
        ∫⁻ u in Metric.ball (ballCenter2D j) ε,
          Φ (‖sumThree (hyperplaneMap u).ofLp‖ ^ 2 - 1) * ‖f (hyperplaneMap u).ofLp‖ₑ =
        ∫⁻ v : ℝ, Φ v * ballFiberDensity ε (fun p ↦ F (p.1, p.2 + γ)) v := by
      intro j δ γ hw_eq hδ0 hδ2pi hδγ
      have hmp : MeasurePreserving (ballCenter2D j + ·) volume volume :=
        measurePreserving_add_left volume (ballCenter2D j)
      have hemb := (Homeomorph.addLeft (ballCenter2D j)).measurableEmbedding
      have himg : (ballCenter2D j + ·) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε =
          Metric.ball (ballCenter2D j) ε := by
        ext u; simp only [mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
        exact ⟨fun ⟨v, hv, hvu⟩ ↦ by simpa [← hvu],
          fun hu ↦ ⟨u - ballCenter2D j, by simpa using hu, add_sub_cancel _ _⟩⟩
      rw [← himg, ← hmp.setLIntegral_comp_emb hemb]
      let H_pol : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun v ↦
        Φ (weightC4SubOne ‖v‖ (Complex.arg ⟨v 0, v 1⟩ + δ)) * ‖f (hyperplaneMap v).ofLp‖ₑ
      have hcongr :
          ∫⁻ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
            Φ (‖sumThree (hyperplaneMap (ballCenter2D j + v)).ofLp‖ ^ 2 - 1) *
              ‖f (hyperplaneMap (ballCenter2D j + v)).ofLp‖ₑ =
          ∫⁻ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε, H_pol v := by
        refine setLIntegral_congr_fun measurableSet_ball fun v _ ↦ ?_
        rw [← weightA_def, hw_eq v, ← ofReal_norm,
          norm_f_ballCenter2D_add hf_anti hf_shift j v, ofReal_norm]
      have hm_H : Measurable H_pol := by
        have harg : Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ Complex.arg ⟨v 0, v 1⟩ := by
          have heq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ Complex.arg ⟨v 0, v 1⟩) =
              fun v ↦ Complex.arg (Complex.orthonormalBasisOneI.repr.symm v) := by
            ext v; congr 1; apply Complex.ext <;> simp
          rw [heq]; exact Complex.measurable_arg.comp
            Complex.orthonormalBasisOneI.repr.symm.continuous.measurable
        exact (hΦ.comp (continuous_weightC4SubOne.measurable.comp
          (continuous_norm.measurable.prodMk (harg.add_const δ)))).mul
          (hf_m.eNorm.comp ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp
            measurable_hyperplaneMap))
      rw [hcongr, lintegral_ball_zero_polar ε hm_H]
      have hw_2pi : ∀ (r t : ℝ), weightC4SubOne r (t + 2 * Real.pi) = weightC4SubOne r t := by
        intro r t
        rw [weightC4SubOne_def, weightC4SubOne_def,
          show t + 2 * Real.pi + 2 * Real.pi / 3 = (t + 2 * Real.pi / 3) + 2 * Real.pi by ring,
          show t + 2 * Real.pi - 2 * Real.pi / 3 = (t - 2 * Real.pi / 3) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi]
      have hpol_eq :
          ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
            H_pol (WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α]) * ENNReal.ofReal s =
          ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
            Φ (weightC4SubOne s (α + δ)) * F (s, α) * ENNReal.ofReal s := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs0 : 0 < s := hs.1
        have hnorm_s : ‖(WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α] :
            EuclideanSpace ℝ (Fin 2))‖ = s := by
          rw [← norm_hyperplaneMap, hyperplaneMap_polar, norm_polarTheta hs0.le]
        have harg_s : Complex.arg (⟨(WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α] :
            EuclideanSpace ℝ (Fin 2)) 0,
            (WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α] :
            EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) =
            Complex.arg ((s : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
          congr 1
          apply Complex.ext <;>
            simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        have hexp_a := Complex.norm_mul_exp_arg_mul_I ((s : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
        rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hexp_a
        have hexp_eq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs0.ne') hexp_a
        rcases Complex.exp_eq_exp_iff_exists_int.mp hexp_eq with ⟨k, hk⟩
        have him := congr_arg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero, zero_add, Complex.add_im, Complex.intCast_re,
          Complex.intCast_im] at him
        norm_num at him
        have hw_per : ∀ (t : ℝ) (m : ℤ),
            weightC4SubOne s (t + (m : ℝ) * (2 * Real.pi)) = weightC4SubOne s t := by
          have h1 : ∀ (x : ℝ) (n : ℕ),
              weightC4SubOne s (x + (n : ℝ) * (2 * Real.pi)) = weightC4SubOne s x := by
            intro x n; induction n with
            | zero => simp
            | succ n ih =>
              rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hw_2pi, ih]
          intro t m
          cases m with
          | ofNat n => simpa using h1 t n
          | negSucc n =>
            have h := h1 (t + Int.negSucc n * (2 * Real.pi)) (n + 1)
            have heq :
                t + Int.negSucc n * (2 * Real.pi) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = t := by
              push_cast; ring
            rw [heq] at h; exact h.symm
        dsimp only [H_pol, F]
        rw [hnorm_s, harg_s,
          show Complex.arg ((s : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) + δ =
              (α + δ) + (k : ℝ) * (2 * Real.pi) by linarith,
          hw_per, hyperplaneMap_polar]
      -- Shift `α ↦ α + δ` via splitting `(0, 2π)` at `2π - δ` and `δ`
      let G_ang : ℝ → ℝ≥0∞ := fun β ↦ ∫⁻ s in Ioo 0 ε,
        Φ (weightC4SubOne s β) * F (s, β + γ) * ENNReal.ofReal s
      have hG_ang_per : ∀ β : ℝ, G_ang (β + 2 * Real.pi) = G_ang β := by
        intro β; dsimp only [G_ang]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [hw_2pi, show β + 2 * Real.pi + γ = (β + γ) + 2 * Real.pi by ring, hF_per]
      have hsplit_Ioo : ∀ (g : ℝ → ℝ≥0∞) (c : ℝ),
          0 ≤ c → c ≤ 2 * Real.pi →
          ∫⁻ x in Ioo 0 (2 * Real.pi), g x =
          (∫⁻ x in Ioo 0 c, g x) + ∫⁻ x in Ioo c (2 * Real.pi), g x := by
        intro g c hc0 hc2pi
        have hae : (Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
            (Ioo 0 c ∪ Ioo c (2 * Real.pi) : Set ℝ) := by
          rw [ae_eq_set]
          constructor
          · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton c)
            simp only [mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx ⊢
            rcases hx with ⟨⟨hx0, hx2pi⟩, h1, h2⟩
            have hxc1 : c ≤ x := h1.resolve_left (not_le.mpr hx0)
            have hxc2 : x ≤ c := h2.resolve_right (not_le.mpr hx2pi)
            exact mem_singleton_iff.mpr (le_antisymm hxc2 hxc1)
          · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
            simp only [mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false] at hx ⊢
            rcases hx with ⟨⟨hx0, hxc⟩ | ⟨hxc, hx2pi⟩, hnot⟩
            · exact hnot ⟨hx0, hxc.trans_le hc2pi⟩
            · exact hnot ⟨hc0.trans_lt hxc, hx2pi⟩
        have hdisj_c : Disjoint (Ioo (0 : ℝ) c) (Ioo c (2 * Real.pi)) :=
          Set.disjoint_left.mpr fun x (h1 : x ∈ Ioo 0 c) (h2 : x ∈ Ioo c (2 * Real.pi)) ↦
            lt_asymm h1.2 h2.1
        rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioo hdisj_c]
      have hG_ang_shift : ∫⁻ α in Ioo 0 (2 * Real.pi), G_ang (α + δ) =
          ∫⁻ β in Ioo 0 (2 * Real.pi), G_ang β := by
        rw [hsplit_Ioo (fun α ↦ G_ang (α + δ)) (2 * Real.pi - δ) (by linarith) (by linarith),
          hsplit_Ioo G_ang δ hδ0 hδ2pi]
        have hpart1 : ∫⁻ α in Ioo 0 (2 * Real.pi - δ), G_ang (α + δ) =
            ∫⁻ β in Ioo δ (2 * Real.pi), G_ang β := by
          have hmp1 : MeasurePreserving (· + δ) volume volume :=
            measurePreserving_add_right volume δ
          have hemb1 := (Homeomorph.addRight δ).measurableEmbedding
          have himg1 : (· + δ) '' Ioo (0 : ℝ) (2 * Real.pi - δ) = Ioo δ (2 * Real.pi) := by
            ext β; simp only [mem_image, mem_Ioo]
            exact ⟨fun ⟨α, ⟨h0, h1⟩, hβ⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h0, h1⟩ ↦ ⟨β - δ, ⟨by linarith, by linarith⟩, sub_add_cancel β δ⟩⟩
          rw [← himg1, ← hmp1.setLIntegral_comp_emb hemb1]
        have hpart2 : ∫⁻ α in Ioo (2 * Real.pi - δ) (2 * Real.pi), G_ang (α + δ) =
            ∫⁻ β in Ioo 0 δ, G_ang β := by
          have hcongr2 : ∫⁻ α in Ioo (2 * Real.pi - δ) (2 * Real.pi), G_ang (α + δ) =
              ∫⁻ α in Ioo (2 * Real.pi - δ) (2 * Real.pi), G_ang (α + (δ - 2 * Real.pi)) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
            rw [show α + δ = (α + (δ - 2 * Real.pi)) + 2 * Real.pi by ring, hG_ang_per]
          rw [hcongr2]
          have hmp2 : MeasurePreserving (· + (δ - 2 * Real.pi)) volume volume :=
            measurePreserving_add_right volume (δ - 2 * Real.pi)
          have hemb2 := (Homeomorph.addRight (δ - 2 * Real.pi)).measurableEmbedding
          have himg2 :
              (· + (δ - 2 * Real.pi)) '' Ioo (2 * Real.pi - δ) (2 * Real.pi) = Ioo 0 δ := by
            ext β; simp only [mem_image, mem_Ioo]
            exact ⟨fun ⟨α, ⟨h0, h1⟩, hβ⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h0, h1⟩ ↦ ⟨β - (δ - 2 * Real.pi), ⟨by linarith, by linarith⟩,
                sub_add_cancel β (δ - 2 * Real.pi)⟩⟩
          rw [← himg2, ← hmp2.setLIntegral_comp_emb hemb2]
        rw [hpart1, hpart2, add_comm]
      have hpol_shift :
          ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
            Φ (weightC4SubOne s (α + δ)) * F (s, α) * ENNReal.ofReal s =
          ∫⁻ α in Ioo 0 (2 * Real.pi), G_ang (α + δ) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
        dsimp only [G_ang]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [show α + δ + γ = α + 2 * Real.pi by linarith, hF_per]
      rw [hpol_eq, hpol_shift, hG_ang_shift]
      change ∫⁻ β in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
          Φ (weightC4SubOne s β) * (fun p ↦ F (p.1, p.2 + γ)) (s, β) * ENNReal.ofReal s =
        ∫⁻ v : ℝ, Φ v * ballFiberDensity ε (fun p ↦ F (p.1, p.2 + γ)) v
      exact lintegral_polar_comp_weightC4SubOne hε0 hε
        (hF_m.comp (measurable_fst.prodMk (measurable_snd.add_const γ))) hΦ
    have hw_c4 : ∀ (s β : ℝ),
        weightA (center4 + polarTheta s β).ofLp - 1 = weightC4SubOne s β := by
      intro s β
      rw [weightA_eq_cos, weightC4SubOne_def]
      have h0 : (center4 + polarTheta s β).ofLp 0 = -(Real.pi / 3) + polarTheta s β 0 := by
        simp [center4_def]
      have h1 : (center4 + polarTheta s β).ofLp 1 = -(Real.pi / 3) + polarTheta s β 1 := by
        simp [center4_def]
      have h2 : (center4 + polarTheta s β).ofLp 2 = 2 * Real.pi / 3 + polarTheta s β 2 := by
        simp [center4_def]
      rw [h0, h1, h2,
        show -(Real.pi / 3) + polarTheta s β 0 - (-(Real.pi / 3) + polarTheta s β 1) =
          polarTheta s β 0 - polarTheta s β 1 by ring,
        show -(Real.pi / 3) + polarTheta s β 1 - (2 * Real.pi / 3 + polarTheta s β 2) =
          (polarTheta s β 1 - polarTheta s β 2) - Real.pi by ring,
        show 2 * Real.pi / 3 + polarTheta s β 2 - (-(Real.pi / 3) + polarTheta s β 0) =
          (polarTheta s β 2 - polarTheta s β 0) + Real.pi by ring,
        Real.cos_sub_pi, Real.cos_add_pi,
        polarTheta_diff_01, polarTheta_diff_12, polarTheta_diff_20]
      ring
    have hv_polar : ∀ v : EuclideanSpace ℝ (Fin 2),
        hyperplaneMap v = polarTheta ‖v‖ (Complex.arg ⟨v 0, v 1⟩) := by
      intro v
      have hn : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq (norm_nonneg v),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have harg_c : ‖v‖ * Real.cos (Complex.arg ⟨v 0, v 1⟩) = v 0 := by
        have h := Complex.norm_mul_cos_arg ⟨v 0, v 1⟩
        rw [hn] at h; exact h
      have harg_s : ‖v‖ * Real.sin (Complex.arg ⟨v 0, v 1⟩) = v 1 := by
        have h := Complex.norm_mul_sin_arg ⟨v 0, v 1⟩
        rw [hn] at h; exact h
      rw [polarTheta_def, hyperplaneMap_def, harg_c, harg_s]
    have hb1 := hball_j 1 (4 * Real.pi / 3) (2 * Real.pi / 3) (fun v ↦ by
      rw [hyperplaneMap_add, hyperplaneMap_ballCenter2D_one, hv_polar v,
        weightA_center2_add_polarTheta, hw_c4])
      (by positivity) (by linarith [Real.pi_pos]) (by ring)
    have hb2 := hball_j 2 (2 * Real.pi / 3) (4 * Real.pi / 3) (fun v ↦ by
      rw [hyperplaneMap_add, hyperplaneMap_ballCenter2D_two, hv_polar v,
        weightA_center3_add_polarTheta, hw_c4])
      (by positivity) (by linarith [Real.pi_pos]) (by ring)
    have hb3 := hball_j 3 0 (2 * Real.pi) (fun v ↦ by
      rw [hyperplaneMap_add, hyperplaneMap_ballCenter2D_three, add_zero,
        weightA_center4Shift_add, hv_polar v, hw_c4])
      le_rfl (by linarith [Real.pi_pos]) (by ring)
    have hb3' : ∫⁻ u in B_3,
        Φ (‖sumThree (hyperplaneMap u).ofLp‖ ^ 2 - 1) * ‖f (hyperplaneMap u).ofLp‖ₑ =
      ∫⁻ v : ℝ, Φ v * B1 v := by
      have hB_per : ballFiberDensity ε (fun p ↦ F (p.1, p.2 + 2 * Real.pi)) = B1 := by
        ext v; dsimp only [B1]; congr 1; ext ⟨s, α⟩; exact hF_per s α
      simpa only [add_zero, hB_per] using hb3
    rw [hb1, hb2, hb3']
    have hsum_v :
        (∫⁻ v : ℝ, Φ v * B3 v) + (∫⁻ v : ℝ, Φ v * B2 v) + (∫⁻ v : ℝ, Φ v * B1 v) =
        ∫⁻ v : ℝ, Φ v * (B1 v + B2 v + B3 v) := by
      rw [← lintegral_add_left' (f := fun v ↦ Φ v * B3 v) (g := fun v ↦ Φ v * B2 v)
          (hΦ.mul hm_B3).aemeasurable,
        ← lintegral_add_left' (f := fun v ↦ Φ v * B3 v + Φ v * B2 v)
          (g := fun v ↦ Φ v * B1 v) ((hΦ.mul hm_B3).add (hΦ.mul hm_B2)).aemeasurable]
      refine lintegral_congr fun v ↦ by ring
    rw [hsum_v]
    have hsupp_v :
        ∫⁻ v : ℝ, Φ v * (B1 v + B2 v + B3 v) =
        ∫⁻ v in Ioi (-1 : ℝ), Φ v * (B1 v + B2 v + B3 v) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : v ∈ Ioi (-1 : ℝ)
      · simp [hv]
      · simp only [hv, not_false_eq_true, indicator_of_notMem]
        have hnot1 : -1 < v → False := fun h ↦ hv h
        have hfib_gt : ∀ α : ℝ, v ∈ fiberInterval ε α → -1 < v := by
          intro α hmem
          have hgt_w : -1 < weightC4SubOne ε α := by
            rw [weightC4SubOne_eq, ← angularTrig_def]
            have hpsi := abs_lt.mp (abs_psiTaylor_lt_of_le hε0.le hε α)
            have hang : |angularTrig α| ≤ 3 := by
              rw [angularTrig_def, abs_le]
              constructor <;> nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.sin α),
                sq_nonneg (Real.cos α)]
            have h1 : 0 ≤ 1 + psiTaylor ε α := by linarith
            have h2 : 1 + psiTaylor ε α ≤ 3 / 2 := by linarith
            have habs_a := abs_le.mp hang
            have hprod : -(3 * (3 / 2)) ≤ angularTrig α * (1 + psiTaylor ε α) := by
              nlinarith
            have hsq : ε ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith
            nlinarith [sq_nonneg ε]
          rw [fiberInterval_def] at hmem
          split_ifs at hmem with hpos hneg
          · linarith [hmem.1]
          · exact hgt_w.trans hmem.1
          · exact False.elim hmem
        have h1 : B1 v = 0 := by
          dsimp only [B1]; rw [ballFiberDensity_def]
          refine setLIntegral_eq_zero measurableSet_Ioo fun α _ ↦ ?_
          rw [ballFiberIntegrand_def]
          exact indicator_of_notMem (fun hmem ↦ hnot1 (hfib_gt α hmem)) _
        have h2 : B2 v = 0 := by
          dsimp only [B2]; rw [ballFiberDensity_def]
          refine setLIntegral_eq_zero measurableSet_Ioo fun α _ ↦ ?_
          rw [ballFiberIntegrand_def]
          exact indicator_of_notMem (fun hmem ↦ hnot1 (hfib_gt α hmem)) _
        have h3 : B3 v = 0 := by
          dsimp only [B3]; rw [ballFiberDensity_def]
          refine setLIntegral_eq_zero measurableSet_Ioo fun α _ ↦ ?_
          rw [ballFiberIntegrand_def]
          exact indicator_of_notMem (fun hmem ↦ hnot1 (hfib_gt α hmem)) _
        simp [h1, h2, h3]
    rw [hsupp_v, ← lintegral_const_mul' (ENNReal.ofReal (2 * Real.pi * Real.sqrt 3)) _
      ENNReal.ofReal_ne_top]
    have hmul_out :
        ∫⁻ v in Ioi (-1 : ℝ), ENNReal.ofReal (2 * Real.pi * Real.sqrt 3) *
          (Φ v * (B1 v + B2 v + B3 v)) =
        ENNReal.ofReal Real.pi *
          ∫⁻ v in Ioi (-1 : ℝ), Φ v * D_sum v := by
      rw [← lintegral_const_mul' (ENNReal.ofReal Real.pi) _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      dsimp only [D_sum]
      rw [show 2 * Real.pi * Real.sqrt 3 = Real.pi * (2 * Real.sqrt 3) by ring,
        ENNReal.ofReal_mul Real.pi_pos.le]
      ring
    exact hmul_out
  -- Deduce `g (WithLp.toLp 2 ![Real.sqrt (v + 1), 0]) =ᵐ[volume.restrict (Ioo (-1) 4)] D_sum v`
  have hae_v : ∀ᵐ v ∂volume.restrict (Ioo (-1 : ℝ) 4),
      g (WithLp.toLp 2 ![Real.sqrt (v + 1), 0]) = D_sum v := by
    have hm_rt : Measurable fun v : ℝ ↦
        (WithLp.toLp 2 ![Real.sqrt (v + 1), 0] : EuclideanSpace ℝ (Fin 2)) := by
      refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i : Fin 2 ↦ ?_)
      fin_cases i
      · exact (measurable_id.add_const 1).sqrt
      · exact measurable_const
    have hm_comp : Measurable fun v : ℝ ↦
        g (WithLp.toLp 2 ![Real.sqrt (v + 1), 0]) := hg_m.comp hm_rt
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      hm_comp hm_D fun T hT _ ↦ ?_
    let S := T ∩ Ioo (-1 : ℝ) 4
    have hS_m : MeasurableSet S := hT.inter measurableSet_Ioo
    have hS_hi : ∀ v, 5 ≤ v → (S.indicator (1 : ℝ → ℝ≥0∞)) v = 0 := fun v hv ↦ by
      have hnot : v ∉ S := fun h ↦ by linarith [h.2.2]
      simp [hnot]
    have h1 := lintegral_E2_radial_comp_sub_one
      (Measurable.indicator (measurable_const : Measurable (1 : ℝ → ℝ≥0∞)) hS_m) hg_m hg_rot
    have h2 := hpush_test
      (Measurable.indicator (measurable_const : Measurable (1 : ℝ → ℝ≥0∞)) hS_m) hS_hi
    rw [h1] at h2
    have hcancel := (ENNReal.mul_right_inj
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top).mp h2
    have hsub1 : S ⊆ Ioi (-1 : ℝ) := fun v hv ↦ hv.2.1
    have hpull_ind : ∀ (ψ : ℝ → ℝ≥0∞),
        (fun v ↦ S.indicator (1 : ℝ → ℝ≥0∞) v * ψ v) = S.indicator ψ := by
      intro ψ; ext v; by_cases hv : v ∈ S <;> simp [hv]
    change ∫⁻ v in Ioi (-1), S.indicator (1 : ℝ → ℝ≥0∞) v * g !₂[√(v + 1), 0] =
      ∫⁻ v in Ioi (-1), S.indicator (1 : ℝ → ℝ≥0∞) v * D_sum v at hcancel
    rw [hpull_ind, hpull_ind, setLIntegral_indicator hS_m, setLIntegral_indicator hS_m,
      inter_eq_left.mpr hsub1] at hcancel
    simpa only [Measure.restrict_restrict hT, S] using hcancel
  -- Bound the low region `S_lo`
  have hS_lo_enn :
      ∫⁻ x in S_lo, ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2 ≤
        ENNReal.ofReal (12 * Real.pi) *
          (9 * ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) := by
    let Φ_lo : ℝ → ℝ≥0∞ := (Ioo (-1 : ℝ) 4).indicator (fun v ↦ ENNReal.ofReal |v|)
    have hΦ_lo_m : Measurable Φ_lo :=
      (ENNReal.measurable_ofReal.comp continuous_abs.measurable).indicator measurableSet_Ioo
    have hg2_rot : ∀ (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        (g (rotE2 φ x)) ^ 2 = (g x) ^ 2 := fun φ x ↦ by rw [hg_rot]
    have hlo_eq :
        ∫⁻ x in S_lo, ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2 =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), Φ_lo (‖x‖ ^ 2 - 1) * (g x) ^ 2 := by
      rw [← lintegral_indicator hS_lo_m]
      refine lintegral_congr_ae ?_
      have hae_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 :=
        compl_mem_ae_iff.mpr (measure_singleton 0)
      filter_upwards [hae_ne] with x hx0
      have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      by_cases hx5 : ‖x‖ ^ 2 < 5
      · have hxS : x ∈ S_lo := hx5
        have hvI : ‖x‖ ^ 2 - 1 ∈ Ioo (-1 : ℝ) 4 := ⟨by linarith, by linarith⟩
        simp [hxS, Φ_lo, hvI]
      · have hxS : x ∉ S_lo := hx5
        have hvI : ‖x‖ ^ 2 - 1 ∉ Ioo (-1 : ℝ) 4 := fun h ↦ hx5 (by linarith [h.2])
        simp [hxS, Φ_lo, hvI]
    rw [hlo_eq, lintegral_E2_radial_comp_sub_one hΦ_lo_m (hg_m.pow_const 2) hg2_rot]
    have hsub_ioo : Ioo (-1 : ℝ) 4 ⊆ Ioi (-1 : ℝ) := fun v hv ↦ hv.1
    have hioo_eq :
        ∫⁻ v in Ioi (-1 : ℝ), Φ_lo v * (g (WithLp.toLp 2 ![Real.sqrt (v + 1), 0])) ^ 2 =
        ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (D_sum v) ^ 2 := by
      dsimp only [Φ_lo]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      have hind_eq :
          (Ioi (-1 : ℝ)).indicator (fun v ↦
            (Ioo (-1 : ℝ) 4).indicator (fun v ↦ ENNReal.ofReal |v|) v *
              g (WithLp.toLp 2 ![Real.sqrt (v + 1), 0]) ^ 2) =
          (Ioo (-1 : ℝ) 4).indicator (fun v ↦
            ENNReal.ofReal |v| * g (WithLp.toLp 2 ![Real.sqrt (v + 1), 0]) ^ 2) := by
        ext v; by_cases hv : v ∈ Ioo (-1 : ℝ) 4
        · simp [hv, hsub_ioo hv]
        · by_cases hv1 : v ∈ Ioi (-1 : ℝ) <;> simp [hv, hv1]
      rw [hind_eq]
      refine lintegral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_v] with v hv
      by_cases hmem : v ∈ Ioo (-1 : ℝ) 4
      · simp [hmem, hv hmem]
      · simp [hmem]
    rw [hioo_eq]
    have hD_sq_le : ∀ v : ℝ, (D_sum v) ^ 2 ≤
        ENNReal.ofReal 12 *
          (B1 v ^ 2 + B2 v ^ 2 + B3 v ^ 2 +
            B1 v * B2 v + B2 v * B1 v +
            B1 v * B3 v + B3 v * B1 v +
            B2 v * B3 v + B3 v * B2 v) := by
      intro v
      dsimp only [D_sum]
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity) 2,
        show (2 * Real.sqrt 3) ^ 2 = 12 by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have halg : (B1 v + B2 v + B3 v) ^ 2 =
          B1 v ^ 2 + B2 v ^ 2 + B3 v ^ 2 +
            B1 v * B2 v + B2 v * B1 v +
            B1 v * B3 v + B3 v * B1 v +
            B2 v * B3 v + B3 v * B2 v := by ring
      rw [halg]
    have h9_bound :
        ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (D_sum v) ^ 2 ≤
        ENNReal.ofReal 12 *
          (9 * ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) := by
      refine (setLIntegral_mono' measurableSet_Ioo fun v _ ↦
        mul_le_mul_of_nonneg_left (hD_sq_le v) zero_le).trans ?_
      simp_rw [mul_left_comm (ENNReal.ofReal |_|) (ENNReal.ofReal 12)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hterm : ∀ (δ₁ δ₂ : ℝ),
          ∫⁻ v in Ioo (-1 : ℝ) 4,
            ENNReal.ofReal |v| *
              ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₁)) v *
              ballFiberDensity ε (fun p ↦ F (p.1, p.2 + δ₂)) v ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := fun δ₁ δ₂ ↦
        (setLIntegral_le_lintegral _ _).trans
          (lintegral_abs_mul_ballFiberDensity_shift_le hε0 hε hF_m hF_per δ₁ δ₂)
      have h11 : ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * B1 v ^ 2 ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        simpa only [sq, add_zero, mul_assoc] using hterm 0 0
      have h22 : ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * B2 v ^ 2 ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        simpa only [sq, mul_assoc] using hterm (4 * Real.pi / 3) (4 * Real.pi / 3)
      have h33 : ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * B3 v ^ 2 ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        simpa only [sq, mul_assoc] using hterm (2 * Real.pi / 3) (2 * Real.pi / 3)
      have h12 : ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B1 v * B2 v) ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        simpa only [add_zero, mul_assoc] using hterm 0 (4 * Real.pi / 3)
      have h21 : ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B2 v * B1 v) ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        simpa only [add_zero, mul_assoc] using hterm (4 * Real.pi / 3) 0
      have h13 : ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B1 v * B3 v) ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        simpa only [add_zero, mul_assoc] using hterm 0 (2 * Real.pi / 3)
      have h31 : ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B3 v * B1 v) ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        simpa only [add_zero, mul_assoc] using hterm (2 * Real.pi / 3) 0
      have h23 : ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B2 v * B3 v) ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        simpa only [mul_assoc] using hterm (4 * Real.pi / 3) (2 * Real.pi / 3)
      have h32 : ∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B3 v * B2 v) ≤
          ENNReal.ofReal ((101 / 100) * Real.pi) *
            ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
              (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by
        simpa only [mul_assoc] using hterm (2 * Real.pi / 3) (4 * Real.pi / 3)
      have hsplit_sum :
          ∫⁻ v in Ioo (-1 : ℝ) 4,
            ENNReal.ofReal |v| *
              (B1 v ^ 2 + B2 v ^ 2 + B3 v ^ 2 +
                B1 v * B2 v + B2 v * B1 v +
                B1 v * B3 v + B3 v * B1 v +
                B2 v * B3 v + B3 v * B2 v) =
          (∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * B1 v ^ 2) +
          (∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * B2 v ^ 2) +
          (∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * B3 v ^ 2) +
          (∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B1 v * B2 v)) +
          (∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B2 v * B1 v)) +
          (∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B1 v * B3 v)) +
          (∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B3 v * B1 v)) +
          (∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B2 v * B3 v)) +
          (∫⁻ v in Ioo (-1 : ℝ) 4, ENNReal.ofReal |v| * (B3 v * B2 v)) := by
        simp_rw [mul_add]
        repeat rw [lintegral_add_left (by fun_prop)]
      rw [hsplit_sum]
      calc
        _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
              (add_le_add (add_le_add (add_le_add h11 h22) h33) h12) h21) h13) h31) h23) h32
        _ = 9 * (ENNReal.ofReal ((101 / 100) * Real.pi) *
              ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
                (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) := by ring
        _ = 9 * ENNReal.ofReal ((101 / 100) * Real.pi) *
              ∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
                (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3) := by ring
    refine (mul_le_mul_of_nonneg_left h9_bound zero_le).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le,
      show Real.pi * 12 = 12 * Real.pi by ring]
  -- Bound the high region `S_hi`
  have hm_rho : Measurable rhoFormula := by
    have hrho_eq : rhoFormula = fun r : ℝ ↦
        if 0 < r ∧ r < 3 ∧ r ≠ 1 then
          (triplePushforwardENNReal (fun _ ↦ 1) (WithLp.toLp 2 ![r, 0])).toReal
        else 0 := by
      ext r; split_ifs with h
      · have hnorm : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ = r := by
          have hsq : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
          nlinarith [norm_nonneg (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)), h.1]
        have h1 := triplePushforwardENNReal_one_eq_rhoFormula
          (x := (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)))
          (hnorm.symm ▸ h.1) (hnorm.symm ▸ h.2.1) (hnorm.symm ▸ h.2.2)
        rw [hnorm] at h1
        rw [h1, ENNReal.toReal_ofReal (rhoFormula_nonneg r)]
      · simp [rhoFormula_def, h]
    have hpt_meas : Measurable fun r : ℝ ↦
        (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)) := by
      refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i : Fin 2 ↦ ?_)
      fin_cases i
      · exact measurable_id
      · exact measurable_const
    rw [hrho_eq]
    refine Measurable.ite ?_ ((measurable_triplePushforwardENNReal measurable_const).comp
      hpt_meas).ennreal_toReal measurable_const
    exact (measurableSet_Ioi (a := (0 : ℝ))).inter
      ((measurableSet_Iio (a := (3 : ℝ))).inter (measurableSet_singleton (1 : ℝ)).compl)
  have hS_hi_enn :
      ∫⁻ x in S_hi, ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2 ≤
        ENNReal.ofReal (12 * Real.pi) *
          ∫⁻ u in Metric.ball (ballCenter2D 0) ε,
            ENNReal.ofReal ((weightA (hyperplaneMap u) - 1) *
              (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3))) *
            ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 := by
    let Φ_hi : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
      S_hi.indicator fun x ↦ ENNReal.ofReal (‖x‖ ^ 2 - 1) * ENNReal.ofReal (rhoFormula ‖x‖)
    have hΦ_hi_m : Measurable Φ_hi :=
      ((ENNReal.measurable_ofReal.comp
          ((continuous_norm.pow 2).sub continuous_const).measurable).mul
        (ENNReal.measurable_ofReal.comp
          (hm_rho.comp continuous_norm.measurable))).indicator hS_hi_m
    have hstep1 :
        ∫⁻ x in S_hi, ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2 ≤
        ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          Φ_hi x * triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x := by
      rw [← lintegral_indicator hS_hi_m]
      refine lintegral_mono_ae ?_
      filter_upwards [triplePushforwardENNReal_one_ae_eq_rhoFormula] with x hrho_x
      by_cases hx : x ∈ S_hi
      · simp only [hx, indicator_of_mem, Φ_hi]
        have hx5 : 5 ≤ ‖x‖ ^ 2 := hx
        have hpos1 : 0 ≤ ‖x‖ ^ 2 - 1 := by linarith
        rw [abs_of_nonneg hpos1]
        have hcs := triplePushforwardENNReal_abs_sq_le hf_m x
        rw [hrho_x] at hcs
        calc
          ENNReal.ofReal (‖x‖ ^ 2 - 1) * g x ^ 2
            ≤ ENNReal.ofReal (‖x‖ ^ 2 - 1) *
                (triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x *
                  ENNReal.ofReal (rhoFormula ‖x‖)) :=
              mul_le_mul_of_nonneg_left hcs zero_le
          _ = ENNReal.ofReal (‖x‖ ^ 2 - 1) * ENNReal.ofReal (rhoFormula ‖x‖) *
                triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x := by ring
      · simp [hx, Φ_hi]
    have hΦ_hi_per : ∀ θ i,
        Φ_hi (sumThree (Function.update θ i (θ i + 2 * Real.pi))) *
          ‖f (Function.update θ i (θ i + 2 * Real.pi))‖ₑ ^ 2 =
        Φ_hi (sumThree θ) * ‖f θ‖ₑ ^ 2 := by
      intro θ i
      have hupd : sumThree (Function.update θ i (θ i + 2 * Real.pi)) = sumThree θ := by
        simp only [sumThree_def, Function.update_apply]
        fin_cases i <;> simp [circlePoint_add_two_pi]
      simp only [hupd, ← ofReal_norm, hf_per θ i]
    have hΦ_hi_shift : ∀ (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        Φ_hi (sumThree ((hyperplaneMap u + t • diagVec3).ofLp)) *
          ‖f ((hyperplaneMap u + t • diagVec3).ofLp)‖ₑ ^ 2 =
        Φ_hi (sumThree (hyperplaneMap u).ofLp) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 := by
      intro u t
      have hvec : (hyperplaneMap u + t • diagVec3).ofLp =
          fun i ↦ (hyperplaneMap u).ofLp i + t := by ext i; simp [diagVec3_apply]
      rw [hvec]
      have hnorm_sum : ‖sumThree (fun i ↦ (hyperplaneMap u).ofLp i + t)‖ =
          ‖sumThree (hyperplaneMap u).ofLp‖ := by
        have hsq : ‖sumThree (fun i ↦ (hyperplaneMap u).ofLp i + t)‖ ^ 2 =
            ‖sumThree (hyperplaneMap u).ofLp‖ ^ 2 := by
          rw [← weightA_def, ← weightA_def, weightA_eq_cos, weightA_eq_cos]; ring_nf
        nlinarith [norm_nonneg (sumThree (fun i ↦ (hyperplaneMap u).ofLp i + t)),
          norm_nonneg (sumThree (hyperplaneMap u).ofLp)]
      have hmem_iff : sumThree (fun i ↦ (hyperplaneMap u).ofLp i + t) ∈ S_hi ↔
          sumThree (hyperplaneMap u).ofLp ∈ S_hi := by
        simp only [S_hi, mem_ofPred_eq, hnorm_sum]
      have hΦ_eq : Φ_hi (sumThree (fun i ↦ (hyperplaneMap u).ofLp i + t)) =
          Φ_hi (sumThree (hyperplaneMap u).ofLp) := by
        dsimp only [Φ_hi]
        by_cases hmem : sumThree (hyperplaneMap u).ofLp ∈ S_hi
        · have hmem' : sumThree (fun i ↦ (hyperplaneMap u).ofLp i + t) ∈ S_hi :=
            hmem_iff.mpr hmem
          simp [hmem, hmem', hnorm_sum]
        · have hmem' : sumThree (fun i ↦ (hyperplaneMap u).ofLp i + t) ∉ S_hi :=
            fun h ↦ hmem (hmem_iff.mp h)
          simp [hmem, hmem']
      rw [hΦ_eq]; congr 1
      simp only [← ofReal_norm, hf_shift t]
    have hstep2 :
        ∫⁻ x : EuclideanSpace ℝ (Fin 2),
          Φ_hi x * triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ ^ 2) x =
        ENNReal.ofReal (2 * Real.pi * Real.sqrt 3) *
          ∫⁻ u in domainCShift2,
            Φ_hi (sumThree (hyperplaneMap u).ofLp) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 := by
      have hm_prod_hi : Measurable fun θ : Fin 3 → ℝ ↦ Φ_hi (sumThree θ) * ‖f θ‖ₑ ^ 2 :=
        (hΦ_hi_m.comp measurable_sumThree3).mul (hf_m.eNorm.pow_const 2)
      rw [lintegral_triplePushforwardENNReal_mul hΦ_hi_m (hf_m.eNorm.pow_const 2)
          (fun θ i ↦ by simp [hf_per θ i]),
        ← lintegral_cube2Pi3_eq_iterated hm_prod_hi,
        lintegral_cube2Pi3_eq_lintegral_domainCShift2 hm_prod_hi hΦ_hi_per hΦ_hi_shift]
    rw [hstep2] at hstep1
    refine hstep1.trans ?_
    have hdom_B0 :
        ∫⁻ u in domainCShift2,
          Φ_hi (sumThree (hyperplaneMap u).ofLp) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 =
        ∫⁻ u in Metric.ball (ballCenter2D 0) ε,
          ENNReal.ofReal ((weightA (hyperplaneMap u) - 1) *
            (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3))) *
          ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 * ENNReal.ofReal (2 * Real.sqrt 3) := by
      rw [← lintegral_indicator measurableSet_domainCShift2,
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu0 : u ∈ Metric.ball (ballCenter2D 0) ε
      · have hu0_mem := hu0
        have huD : u ∈ domainCShift2 := ball_ballCenter2D_subset_domainCShift2 hε 0 hu0_mem
        rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_zero, sub_zero] at hu0
        have ha6 := weightA_ge_six_of_norm_lt (θ := hyperplaneMap u)
          (by rw [norm_hyperplaneMap]; linarith [Real.pi_gt_three])
        have hxS : sumThree (hyperplaneMap u).ofLp ∈ S_hi := by
          change 5 ≤ ‖sumThree (hyperplaneMap u).ofLp‖ ^ 2
          rw [← weightA_def]; linarith
        simp only [huD, hu0_mem, hxS, indicator_of_mem, Φ_hi, ← weightA_def]
        have h1 : 0 ≤ weightA (hyperplaneMap u).ofLp - 1 := by linarith
        have h2 : 0 ≤ rhoFormula ‖sumThree (hyperplaneMap u).ofLp‖ / (2 * Real.sqrt 3) :=
          div_nonneg (rhoFormula_nonneg _) (by positivity)
        have h3 : 0 ≤ (2 * Real.sqrt 3 : ℝ) := by positivity
        rw [mul_right_comm _ (‖f (hyperplaneMap u).ofLp‖ₑ ^ 2)]
        congr 1
        rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2),
          mul_div_assoc']
        congr 1
        exact (div_mul_cancel₀ _ (by positivity : (2 * Real.sqrt 3 : ℝ) ≠ 0)).symm
      · simp only [hu0, not_false_eq_true, indicator_of_notMem]
        by_cases huD : u ∈ domainCShift2
        · simp only [huD, indicator_of_mem, Φ_hi]
          by_cases huU : u ∈ Metric.ball (ballCenter2D 0) ε ∪ Metric.ball (ballCenter2D 1) ε ∪
              Metric.ball (ballCenter2D 2) ε ∪ Metric.ball (ballCenter2D 3) ε
          · have hj : ∃ j : Fin 4, j ≠ 0 ∧ u ∈ Metric.ball (ballCenter2D j) ε := by
              rcases huU with (((h0 | h1) | h2) | h3)
              · exact (hu0 h0).elim
              · exact ⟨1, by decide, h1⟩
              · exact ⟨2, by decide, h2⟩
              · exact ⟨3, by decide, h3⟩
            rcases hj with ⟨j, hj0, huj⟩
            have ha3 := weightA_dist_center_le_three hj0 (u := u)
              (by rw [Metric.mem_ball, dist_eq_norm] at huj; linarith [Real.pi_gt_three])
            have hnotS : sumThree (hyperplaneMap u).ofLp ∉ S_hi := by
              change ¬(5 ≤ ‖sumThree (hyperplaneMap u).ofLp‖ ^ 2)
              rw [← weightA_def]; linarith
            simp [hnotS]
          · simp [f_hyperplaneMap_eq_zero_of_not_mem_fourBalls hε hf_loc huD huU]
        · simp [huD]
    have hcomm :
        (fun u : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal ((weightA (hyperplaneMap u).ofLp - 1) *
            (rhoFormula ‖sumThree (hyperplaneMap u).ofLp‖ / (2 * Real.sqrt 3))) *
          ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 * ENNReal.ofReal (2 * Real.sqrt 3)) =
        fun u ↦
          ENNReal.ofReal (2 * Real.sqrt 3) *
            (ENNReal.ofReal ((weightA (hyperplaneMap u).ofLp - 1) *
              (rhoFormula ‖sumThree (hyperplaneMap u).ofLp‖ / (2 * Real.sqrt 3))) *
            ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2) :=
      funext fun u ↦ mul_comm _ _
    rw [hdom_B0, hcomm, lintegral_const_mul' (ENNReal.ofReal (2 * Real.sqrt 3)) _
        ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h12pi : 2 * Real.pi * Real.sqrt 3 * (2 * Real.sqrt 3) = 12 * Real.pi := by
      calc 2 * Real.pi * Real.sqrt 3 * (2 * Real.sqrt 3)
        _ = 4 * Real.pi * (Real.sqrt 3 ^ 2) := by ring
        _ = 4 * Real.pi * 3 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 12 * Real.pi := by ring
    rw [h12pi]
  -- Convert polar `s³` integral into `∫ u in Metric.ball 0 ε, ‖u‖² * ‖f(u)‖²`
  have hpol_ball :
      (∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
        (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) =
      ENNReal.ofReal
        (∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2) := by
    have hm_int : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (‖u‖ ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 :=
      (ENNReal.measurable_ofReal.comp (continuous_norm.pow 2).measurable).mul
        ((hf_m.eNorm.comp ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp
          measurable_hyperplaneMap)).pow_const 2)
    have hball_eq :
        (∫⁻ α in Ioo 0 (2 * Real.pi), ∫⁻ s in Ioo 0 ε,
          (F (s, α)) ^ 2 * ENNReal.ofReal (s ^ 3)) =
        ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ENNReal.ofReal (‖u‖ ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 := by
      rw [lintegral_ball_zero_polar ε hm_int]
      refine setLIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs0 : 0 < s := hs.1
      have hnorm_s : ‖(WithLp.toLp 2 ![s * Real.cos α, s * Real.sin α] :
          EuclideanSpace ℝ (Fin 2))‖ = s := by
        rw [← norm_hyperplaneMap, hyperplaneMap_polar, norm_polarTheta hs0.le]
      dsimp only [F]
      rw [hnorm_s, hyperplaneMap_polar, mul_comm (ENNReal.ofReal (s ^ 2)), mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg s),
        show s ^ 2 * s = s ^ 3 by ring]
    rw [hball_eq]
    have hfin_ball :
        ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ENNReal.ofReal (‖u‖ ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 < ⊤ := by
      have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ⊆ domainCShift2 := by
        simpa [ballCenter2D_zero] using ball_ballCenter2D_subset_domainCShift2 hε 0
      have hball_eps_le :
          ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
            ENNReal.ofReal (‖u‖ ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 ≤
          ENNReal.ofReal (ε ^ 2) *
            ∫⁻ u in domainCShift2, ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 := by
        calc
          ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
              ENNReal.ofReal (‖u‖ ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2
            ≤ ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
                ENNReal.ofReal (ε ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 := by
              refine setLIntegral_mono' measurableSet_ball fun u hu ↦ ?_
              rw [Metric.mem_ball, dist_zero_right] at hu
              refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
              have hu_le : ‖u‖ ≤ 1 / 20 := hu.le.trans hε
              nlinarith [norm_nonneg u]
          _ ≤ ∫⁻ u in domainCShift2,
                ENNReal.ofReal (ε ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 :=
              lintegral_mono_set hsub
          _ = ENNReal.ofReal (ε ^ 2) *
                ∫⁻ u in domainCShift2, ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      exact hball_eps_le.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lintegral_domainCShift2_enorm_sq_lt_top hf_m hf_per hf_L2 hf_shift))
    have hae_lt : ∀ᵐ u ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε),
        ENNReal.ofReal (‖u‖ ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 < ⊤ :=
      ae_lt_top hm_int hfin_ball.ne
    have h_eq_ofReal :
        ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ENNReal.ofReal (‖u‖ ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 =
        ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ENNReal.ofReal ((ENNReal.ofReal (‖u‖ ^ 2) * ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2).toReal) :=
      setLIntegral_congr_fun_ae measurableSet_ball
        (((ae_restrict_iff' measurableSet_ball).mp hae_lt).mono fun u hu hmem ↦
          (ENNReal.ofReal_toReal (hu hmem).ne).symm)
    rw [h_eq_ofReal, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_toReal_of_lintegral_ne_top hm_int.aemeasurable hfin_ball.ne)
      (Filter.Eventually.of_forall fun u ↦ ENNReal.toReal_nonneg)]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)]
  -- Combine `S_hi` and `S_lo` in `ℝ≥0∞` and pass to Bochner integrals via `toReal`
  have hae_g_fin : ∀ᵐ x : EuclideanSpace ℝ (Fin 2), g x < ⊤ := by
    refine ae_lt_top hg_m ?_
    rw [← one_mul (∫⁻ x, g x)]
    have h1 := lintegral_triplePushforwardENNReal_mul (φ := fun _ ↦ (1 : ℝ≥0∞))
      measurable_const hf_m.eNorm (fun θ i ↦ by simp [hf_per θ i])
    simp only [one_mul] at h1
    rw [h1]
    have h_enorm_le : ∀ z : ℂ, ‖z‖ₑ ≤ 1 + ‖z‖ₑ ^ 2 := fun z ↦ by
      rcases le_total ‖z‖ₑ 1 with hz | hz
      · exact hz.trans le_self_add
      · calc
          ‖z‖ₑ = ‖z‖ₑ * 1 := (mul_one _).symm
          _ ≤ ‖z‖ₑ * ‖z‖ₑ := mul_le_mul_of_nonneg_left hz zero_le
          _ = ‖z‖ₑ ^ 2 := (sq _).symm
          _ ≤ 1 + ‖z‖ₑ ^ 2 := le_add_self
    have h_dom_le :
        (∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
          ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ‖f ![t₁, t₂, t₃]‖ₑ) ≤
        (∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
          ∫⁻ t₃ in Ioo 0 (2 * Real.pi), 1) +
        (∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
          ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ‖f ![t₁, t₂, t₃]‖ₑ ^ 2) := by
      have h12 : ∀ t₁ t₂ : ℝ,
          ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ‖f ![t₁, t₂, t₃]‖ₑ ≤
            (∫⁻ _ in Ioo 0 (2 * Real.pi), 1) +
              ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ‖f ![t₁, t₂, t₃]‖ₑ ^ 2 := fun t₁ t₂ ↦ by
        rw [← lintegral_add_left measurable_const]
        exact lintegral_mono fun t₃ ↦ h_enorm_le _
      have h1_step : ∀ t₁ : ℝ,
          ∫⁻ t₂ in Ioo 0 (2 * Real.pi), ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ‖f ![t₁, t₂, t₃]‖ₑ ≤
            (∫⁻ _ in Ioo 0 (2 * Real.pi), ∫⁻ _ in Ioo 0 (2 * Real.pi), 1) +
              ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
                ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ‖f ![t₁, t₂, t₃]‖ₑ ^ 2 := fun t₁ ↦ by
        rw [← lintegral_add_left measurable_const]
        exact lintegral_mono fun t₂ ↦ h12 t₁ t₂
      rw [← lintegral_add_left measurable_const]
      exact lintegral_mono h1_step
    have h_const_lt :
        (∫⁻ _ in Ioo 0 (2 * Real.pi), ∫⁻ _ in Ioo 0 (2 * Real.pi),
          ∫⁻ _ in Ioo 0 (2 * Real.pi), (1 : ℝ≥0∞)) < ⊤ := by
      rw [← lintegral_cube2Pi3_eq_iterated measurable_const, setLIntegral_const, one_mul,
        cube2Pi3_def, volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Ioc, sub_zero]
        exact ENNReal.ofReal_lt_top
    have h_sq_lt :
        (∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
          ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ‖f ![t₁, t₂, t₃]‖ₑ ^ 2) < ⊤ := by
      rw [← lintegral_cube2Pi3_eq_iterated (hf_m.eNorm.pow_const 2),
        lintegral_cube2Pi3_eq_lintegral_domainCShift2 (hf_m.eNorm.pow_const 2)
          (fun θ i ↦ by simp [hf_per θ i])
          (fun u t ↦ by
            have hvec : (hyperplaneMap u + t • diagVec3).ofLp =
                fun i ↦ (hyperplaneMap u).ofLp i + t := by ext i; simp [diagVec3_apply]
            rw [hvec, ← ofReal_norm, hf_shift t, ofReal_norm])]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_domainCShift2_enorm_sq_lt_top hf_m hf_per hf_L2 hf_shift)
    rw [one_mul]
    exact (h_dom_le.trans_lt (ENNReal.add_lt_top.mpr ⟨h_const_lt, h_sq_lt⟩)).ne
  have hI0_enn :
      ∫⁻ u in Metric.ball (ballCenter2D 0) ε,
        ENNReal.ofReal ((weightA (hyperplaneMap u) - 1) *
          (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3))) *
        ‖f (hyperplaneMap u).ofLp‖ₑ ^ 2 =
      ENNReal.ofReal (termIBall ε 0 f) := by
    have hint_B0 : IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin 2) ↦
          (weightA (hyperplaneMap u) - 1) *
            (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) *
            ‖f (hyperplaneMap u).ofLp‖ ^ 2)
        (Metric.ball (ballCenter2D 0) ε) volume :=
      (integrableOn_termI_domainCShift2 hf_m hf_per hf_L2 hf_shift).mono_set
        (ball_ballCenter2D_subset_domainCShift2 hε 0)
    rw [termIBall_def, ofReal_integral_eq_lintegral_ofReal hint_B0]
    · refine setLIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_zero, sub_zero] at hu
      have ha6 := weightA_ge_six_of_norm_lt (θ := hyperplaneMap u)
        (by rw [norm_hyperplaneMap]; linarith [Real.pi_gt_three])
      have hnn : 0 ≤ (weightA (hyperplaneMap u) - 1) *
          (rhoFormula ‖sumThree (hyperplaneMap u)‖ / (2 * Real.sqrt 3)) :=
        mul_nonneg (by linarith) (div_nonneg (rhoFormula_nonneg _) (by positivity))
      rw [ENNReal.ofReal_mul hnn, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      rw [Metric.mem_ball, dist_eq_norm, ballCenter2D_zero, sub_zero] at hu
      have ha6 := weightA_ge_six_of_norm_lt (θ := hyperplaneMap u)
        (by rw [norm_hyperplaneMap]; linarith [Real.pi_gt_three])
      exact mul_nonneg (mul_nonneg (by linarith)
        (div_nonneg (rhoFormula_nonneg _) (by positivity))) (sq_nonneg _)
  have htot_enn :
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2 ≤
        ENNReal.ofReal (12 * Real.pi *
          (termIBall ε 0 f +
            9 * ((101 / 100) * Real.pi) *
              ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
                ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2)) := by
    have hsplit_compl :
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2 =
        (∫⁻ x in S_hi, ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2) +
        (∫⁻ x in S_lo, ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2) := by
      rw [hS_lo_eq, ← lintegral_add_compl _ hS_hi_m]
    rw [hsplit_compl]
    have hrhs_eq :
        ENNReal.ofReal (12 * Real.pi) * ENNReal.ofReal (termIBall ε 0 f) +
        ENNReal.ofReal (12 * Real.pi) *
          (9 * ENNReal.ofReal ((101 / 100) * Real.pi) *
            ENNReal.ofReal (∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
              ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2)) =
        ENNReal.ofReal (12 * Real.pi *
          (termIBall ε 0 f +
            9 * ((101 / 100) * Real.pi) *
              ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
                ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2)) := by
      have hI0_nn := zero_le_termIBall_zero hε f
      have hint_nn : 0 ≤ ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun u _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h9 : (9 : ℝ≥0∞) = ENNReal.ofReal 9 := by norm_num
      rw [h9, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 9),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 9 * ((101 / 100) * Real.pi)),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 12 * Real.pi),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 12 * Real.pi),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) hI0_nn)
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) hint_nn))]
      congr 1; ring
    rw [← hrhs_eq]
    refine add_le_add ?_ ?_
    · rwa [hI0_enn] at hS_hi_enn
    · rwa [hpol_ball] at hS_lo_enn
  have htot_lt :
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2 < ⊤ :=
    htot_enn.trans_lt ENNReal.ofReal_lt_top
  have hm_prod : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2 :=
    (ENNReal.measurable_ofReal.comp
      (continuous_abs.comp ((continuous_norm.pow 2).sub continuous_const)).measurable).mul
      (hg_m.pow_const 2)
  have hint_toReal :
      ∫ x : EuclideanSpace ℝ (Fin 2), |‖x‖ ^ 2 - 1| * (g x).toReal ^ 2 =
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2).toReal := by
    have hae_eq :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2).toReal) =ᵐ[volume]
        fun x ↦ |‖x‖ ^ 2 - 1| * (g x).toReal ^ 2 := by
      filter_upwards [hae_g_fin] with x hx
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_pow]
    rw [← integral_congr_ae hae_eq]
    exact integral_toReal hm_prod.aemeasurable (ae_lt_top hm_prod htot_lt.ne)
  rw [termII_def]
  change (1 / (12 * Real.pi)) *
      ∫ x : EuclideanSpace ℝ (Fin 2), |‖x‖ ^ 2 - 1| * (g x).toReal ^ 2 ≤ _
  rw [hint_toReal]
  have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_enn
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (add_nonneg (zero_le_termIBall_zero hε f)
      (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_ball fun u _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))))]
    at hreal_le
  have hpi_pos : 0 < 12 * Real.pi := by positivity
  calc
    (1 / (12 * Real.pi)) *
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal |‖x‖ ^ 2 - 1| * (g x) ^ 2).toReal
      ≤ (1 / (12 * Real.pi)) *
          (12 * Real.pi *
            (termIBall ε 0 f +
              9 * ((101 / 100) * Real.pi) *
                ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
                  ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hreal_le (by positivity)
    _ = termIBall ε 0 f +
          9 * ((101 / 100) * Real.pi) *
            ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
              ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2 := by field_simp

/-- The reduced non-negativity lemma (`I(f) ≥ II(f)`, Lemma 6 `\label{ReducedLemma}` of
`arXiv:2304.02345`): for every `ε ≤ 1 / 20`, every measurable `(2π)³`-periodic `L²` antipodal
`ε`-localized function `f` whose modulus is invariant under diagonal translations satisfies
`termII f ≤ termI f`. -/
theorem reduced_lemma {ε : ℝ} (hε : ε ≤ 1 / 20)
    {f : (Fin 3 → ℝ) → ℂ} (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_anti : IsAntipodal3 f)
    (hf_loc : IsLocalized3 ε f)
    (hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖) :
    termII f ≤ termI f := by
  by_cases hε0 : ε ≤ 0
  · have hf0 : ∀ θ : Fin 3 → ℝ, f θ = 0 := fun θ ↦ f_eq_zero_of_nonpos hε0 hf_loc (WithLp.toLp 2 θ)
    have hI0 : termI f = 0 := by simp [termI_def, hf0]
    have hII0 : termII f = 0 := by
      have hg0 : ∀ x, triplePushforwardENNReal (fun θ ↦ ‖f θ‖ₑ) x = 0 := fun x ↦ by
        simp [triplePushforwardENNReal_def, hf0]
      simp [termII_def, hg0]
    linarith
  push Not at hε0
  have hII := termII_off_center_le hε0 hε hf_m hf_per hf_L2 hf_anti hf_loc hf_shift
  have hI_30 := termI_four_balls_ge_thirty hε hf_m hf_per hf_L2 hf_anti hf_loc hf_shift
  have hball_nn : 0 ≤ ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
      ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun u _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hconst_le : 9 * ((101 / 100) * Real.pi) ≤ 30 := by
    linarith [Real.pi_lt_d2]
  have h9_le_30 :
      9 * ((101 / 100) * Real.pi) *
        ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2 ≤
      30 * ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
          ‖u‖ ^ 2 * ‖f (hyperplaneMap u).ofLp‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hconst_le hball_nn
  linarith

/-- Modewise non-negativity `0 ≤ (sesquilinearB f f).re` on every localized homogeneous mode
subspace `X_{d, ε} = V_ε ∩ X_d` (`IsLocalizedHomogMode d ε f`) for `ε ≤ 1 / 20`
(`arXiv:2304.02345`, Section 3.1 line 180 and Lemma `\label{ReducedLemma}`). -/
theorem reduced_lemma_of_isHomogMode {d : ℤ} {ε : ℝ} (hε : ε ≤ 1 / 20)
    {f : (Fin 3 → ℝ) → ℂ} (hf_m : Measurable f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3))
    (hf_mode : IsLocalizedHomogMode d ε f) :
    0 ≤ (sesquilinearB f f).re := by
  rcases hf_mode with ⟨hf_per, hf_anti, hf_loc, hf_hom⟩
  have hf_shift : ∀ (t : ℝ) (θ : Fin 3 → ℝ), ‖f (fun i ↦ θ i + t)‖ = ‖f θ‖ := by
    intro t θ
    have h1 := congr_arg Norm.norm (hf_hom t θ)
    simp only [diagShift_apply, norm_mul,
      show (d : ℂ) * (t : ℂ) * Complex.I = (((d : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul] at h1
    exact h1
  have hB := sesquilinearB_self_ge_twelve_pi_sub hf_m hf_per hf_L2 hf_hom
  have hred := reduced_lemma hε hf_m hf_per hf_L2 hf_anti hf_loc hf_shift
  have hpi : 0 < 12 * Real.pi := by positivity
  nlinarith

end Papers.arxiv_2304_02345

