module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua
   Pan, Maged Elkashlan, Kai-Kit Wong, "FAS-assisted NOMA Short-Packet Communication Systems",
   arXiv:2310.14251 (v1), https://arxiv.org/abs/2310.14251. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14251.CorrelatedRayleighSeries
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Repaired Multivariate Correlated Rayleigh Joint CDF Series Expansion

This module proves the unconditional convergence of the repaired multivariate correlated Rayleigh
joint cumulative distribution function (CDF) series expansion for an arbitrary real symmetric
positive-definite correlation matrix `J : Matrix (Fin N) (Fin N) ℝ`, corresponding to Lemma 1 and
Appendix A (eqs. (27)–(30) and (45)) of Zheng et al., *FAS-assisted NOMA Short-Packet Communication
Systems* (`arXiv:2310.14251v1`).

## Main declarations

* `hasSum_jointRayleighCDF`: unconditional `HasSum` convergence of `cdfSeriesTerm J r` to the
  proper complex Gaussian box probability `(properComplexGaussianMeasure 0 (J.map Complex.ofReal))`
  `.real {z | ∀ n, ‖z n‖ < r n}`.
* `tendsto_cdfPartialSum_jointRayleighCDF`: convergence of the finite triangular partial sums
  `cdfPartialSum J r s₀` as `s₀ → ∞` to the multivariate correlated Rayleigh joint CDF.

## Source correspondence

* Lemma 1 (eqs. (27)–(30)) and Appendix A (eq. (45)) of `CL2023-FAS-URLLC-v2.tex`
  (`arXiv:2310.14251v1`): series expansion of the multivariate correlated Rayleigh joint CDF.

## Formalization notes

* See `Papers/arxiv_2310_14251/CorrelatedRayleighSeries.lean` and `## Formalization Notes` in
  `Papers/arxiv_2310_14251/README.md` for the four repairs in `indexToPair1`, `cdfPairFactor`,
  `phaseIntegralFactor`, and `cdfPartialSum` / `nestedMonotoneSum`.
-/

namespace Papers.arxiv_2310_14251

public section

open Filter MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix Real Topology

noncomputable section

/-! ### Matrix, polar coordinate, and 1D integral infrastructure -/

private lemma posDef_map_ofReal {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) : (J.map Complex.ofReal).PosDef := by
  have hH : (J.map Complex.ofReal).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, hJsym.apply i j,
      Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
  let x : Fin N → ℝ := fun i ↦ (z i).re
  let y : Fin N → ℝ := fun i ↦ (z i).im
  have hz_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    funext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have hquad : star z ⬝ᵥ (J.map Complex.ofReal) *ᵥ z = ((x ⬝ᵥ J *ᵥ x + y ⬝ᵥ J *ᵥ y : ℝ) : ℂ) := by
    have hre : (star z ⬝ᵥ (J.map Complex.ofReal) *ᵥ z).re = x ⬝ᵥ J *ᵥ x + y ⬝ᵥ J *ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.map_apply]
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      dsimp [x, y]
      ring
    have him : (star z ⬝ᵥ (J.map Complex.ofReal) *ᵥ z).im = 0 := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum]
      have hterm_im (i j : Fin N) :
          (star (z i) * ((J.map Complex.ofReal) i j * z j)).im =
            x i * J i j * y j - y i * J i j * x j := by
        rw [Matrix.map_apply]
        simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        dsimp [x, y]
        ring
      have hsum_im :
          (∑ i : Fin N, ∑ j : Fin N, (star (z i) * ((J.map Complex.ofReal) i j * z j)).im) =
            ∑ i : Fin N, ∑ j : Fin N, (x i * J i j * y j - y i * J i j * x j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm_im i j
      refine hsum_im.trans ?_
      simp_rw [Finset.sum_sub_distrib]
      have hswap :
          (∑ i : Fin N, ∑ j : Fin N, y i * J i j * x j) =
            ∑ i : Fin N, ∑ j : Fin N, x i * J i j * y j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hJsym.apply i j]
        ring
      linarith
    exact Complex.ext hre him
  have hx_nn : 0 ≤ x ⬝ᵥ J *ᵥ x := by
    simpa only [star_trivial] using hJpd.posSemidef.dotProduct_mulVec_nonneg x
  have hy_nn : 0 ≤ y ⬝ᵥ J *ᵥ y := by
    simpa only [star_trivial] using hJpd.posSemidef.dotProduct_mulVec_nonneg y
  have hpos_re : 0 < x ⬝ᵥ J *ᵥ x + y ⬝ᵥ J *ᵥ y := by
    rcases hz_ne with hx | hy
    · have := hJpd.dotProduct_mulVec_pos hx
      simp only [star_trivial] at this
      linarith
    · have := hJpd.dotProduct_mulVec_pos hy
      simp only [star_trivial] at this
      linarith
  rw [hquad]
  exact_mod_cast hpos_re

private lemma inv_map_ofReal {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJpd : J.PosDef) :
    (J.map Complex.ofReal)⁻¹ = (J.det⁻¹ • J.adjugate).map Complex.ofReal := by
  have hinv : J⁻¹ = J.det⁻¹ • J.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [← hinv]
  refine Matrix.inv_eq_left_inv ?_
  have hmul : (J⁻¹ * J).map Complex.ofReal = (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal := by
    rw [Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJpd.det_pos.ne')]
  ext i j
  have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) hmul
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.one_apply] at hij
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert hij using 1
  · simp [Matrix.map_apply]
  · split_ifs
    · simp
    · simp

private lemma diag_adjugate_div_det_pos {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJpd : J.PosDef) (n : Fin N) : 0 < J.adjugate n n / J.det := by
  have hinv : J⁻¹ = J.det⁻¹ • J.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have hdiag : 0 < J⁻¹ n n := hJpd.inv.diag_pos
  rw [hinv, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div] at hdiag
  exact hdiag

private lemma re_star_dotProduct_inv_mulVec_polar {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) (p : Fin N → ℝ × ℝ) :
    (star (fun n ↦ Complex.polarCoord.symm (p n)) ⬝ᵥ
        (J.map Complex.ofReal)⁻¹ *ᵥ (fun n ↦ Complex.polarCoord.symm (p n))).re =
      (∑ n : Fin N, (J.adjugate n n / J.det) * (p n).1 ^ 2) +
        ∑ t : Fin (N * (N - 1) / 2),
          let q := ((pairEquivFinT N).symm t).1
          2 * (J.adjugate q.1 q.2 / J.det) * (p q.1).1 * (p q.2).1 *
            Real.cos ((p q.1).2 - (p q.2).2) := by
  set z : Fin N → ℂ := fun n ↦ Complex.polarCoord.symm (p n)
  have hKsym : J.adjugate.IsSymm := hJsym.adjugate
  rw [inv_map_ofReal hJpd]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, inv_mul_eq_div, Complex.re_sum]
  have hterm (m n : Fin N) :
      (star (z m) * (((J.adjugate m n / J.det : ℝ) : ℂ) * z n)).re =
        (J.adjugate m n / J.det) * ((p m).1 * (p n).1 * Real.cos ((p m).2 - (p n).2)) := by
    have hm : z m = ((p m).1 : ℂ) * (Real.cos (p m).2 + Real.sin (p m).2 * Complex.I) := by simp [z]
    have hn : z n = ((p n).1 : ℂ) * (Real.cos (p n).2 + Real.sin (p n).2 * Complex.I) := by simp [z]
    rw [hm, hn, Complex.star_def, Real.cos_sub]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hterm m n).trans ?_
  have hsplit_diag :
      (∑ m : Fin N, ∑ n : Fin N,
          (J.adjugate m n / J.det) * ((p m).1 * (p n).1 * Real.cos ((p m).2 - (p n).2))) =
        (∑ m : Fin N, (J.adjugate m m / J.det) * (p m).1 ^ 2) +
          ∑ m : Fin N, ∑ n : Fin N,
            (if m = n then 0 else
              (J.adjugate m n / J.det) * ((p m).1 * (p n).1 * Real.cos ((p m).2 - (p n).2))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdiag_sum :
        (∑ n : Fin N,
            if m = n then
              (J.adjugate m n / J.det) * ((p m).1 * (p n).1 * Real.cos ((p m).2 - (p n).2))
            else 0) =
          (J.adjugate m m / J.det) * (p m).1 ^ 2 := by
      rw [Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right hne.symm)
        (fun hm ↦ absurd (Finset.mem_univ m) hm)]
      simp [sub_self, Real.cos_zero, sq]
    rw [← hdiag_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases h : m = n
    · simp [h]
    · simp [h]
  rw [hsplit_diag]
  congr 1
  have hprod_split :
      (∑ m : Fin N, ∑ n : Fin N,
          (if m = n then 0 else
            (J.adjugate m n / J.det) * ((p m).1 * (p n).1 * Real.cos ((p m).2 - (p n).2)))) =
        ∑ q : Fin N × Fin N,
          if q.1 = q.2 then 0 else
            (J.adjugate q.1 q.2 / J.det) *
              ((p q.1).1 * (p q.2).1 * Real.cos ((p q.1).2 - (p q.2).2)) :=
    (Fintype.sum_prod_type' _).symm
  rw [hprod_split]
  have htri :
      (∑ q : Fin N × Fin N,
          if q.1 = q.2 then 0 else
            (J.adjugate q.1 q.2 / J.det) *
              ((p q.1).1 * (p q.2).1 * Real.cos ((p q.1).2 - (p q.2).2))) =
        (∑ q : Fin N × Fin N,
          if q.1 < q.2 then
            (J.adjugate q.1 q.2 / J.det) *
              ((p q.1).1 * (p q.2).1 * Real.cos ((p q.1).2 - (p q.2).2))
          else 0) +
        (∑ q : Fin N × Fin N,
          if q.2 < q.1 then
            (J.adjugate q.1 q.2 / J.det) *
              ((p q.1).1 * (p q.2).1 * Real.cos ((p q.1).2 - (p q.2).2))
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases lt_trichotomy q.1 q.2 with hlt | heq | hgt
    · simp [hlt, hlt.ne, hlt.not_gt]
    · simp [heq]
    · simp [hgt, hgt.ne', hgt.not_gt]
  have hswap :
      (∑ q : Fin N × Fin N,
          if q.2 < q.1 then
            (J.adjugate q.1 q.2 / J.det) *
              ((p q.1).1 * (p q.2).1 * Real.cos ((p q.1).2 - (p q.2).2))
          else 0) =
        ∑ q : Fin N × Fin N,
          if q.1 < q.2 then
            (J.adjugate q.1 q.2 / J.det) *
              ((p q.1).1 * (p q.2).1 * Real.cos ((p q.1).2 - (p q.2).2))
          else 0 := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    by_cases h1 : q.1 < q.2
    · simp only [h1, ↓reduceIte]
      rw [hKsym.apply q.1 q.2, Real.cos_sub, Real.cos_sub]
      ring
    · simp only [h1, ↓reduceIte]
  rw [htri, hswap, ← two_mul, ← Equiv.sum_comp (pairEquivFinT N)
    (fun t ↦
      let q := ((pairEquivFinT N).symm t).1
      2 * (J.adjugate q.1 q.2 / J.det) * (p q.1).1 * (p q.2).1 *
        Real.cos ((p q.1).2 - (p q.2).2))]
  simp_rw [Equiv.symm_apply_apply]
  rw [sum_pair_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h : q.1 < q.2
  · rw [dite_eq_left h, ite_eq_left h]
    ring
  · rw [dite_eq_right h, ite_eq_right h, mul_zero]

private lemma hasSum_fin_prod :
    ∀ {T : ℕ} (f : Fin T → ℕ → ℝ) (g : Fin T → ℝ),
      (∀ t, Summable fun k ↦ ‖f t k‖) →
      (∀ t, HasSum (f t) (g t)) →
      Summable (fun s : Fin T → ℕ ↦ ‖∏ t, f t (s t)‖) ∧
        HasSum (fun s : Fin T → ℕ ↦ ∏ t, f t (s t)) (∏ t, g t)
  | 0, _, _, _, _ => ⟨Summable.of_finite, by simp [Finset.prod_empty]⟩
  | T + 1, f, g, hf_norm, hf => by
    obtain ⟨hbn, hb⟩ := hasSum_fin_prod (T := T) (fun t ↦ f t.succ) (fun t ↦ g t.succ)
      (fun t ↦ hf_norm t.succ) (fun t ↦ hf t.succ)
    have hmul_norm :
        Summable (fun p : ℕ × (Fin T → ℕ) ↦ ‖f 0 p.1 * ∏ t : Fin T, f t.succ (p.2 t)‖) := by
      have ha_nn : Summable fun k ↦ ‖‖f 0 k‖‖ := by simpa only [norm_norm] using hf_norm 0
      have hb_nn : Summable fun s : Fin T → ℕ ↦ ‖‖∏ t : Fin T, f t.succ (s t)‖‖ := by
        simpa only [norm_norm] using hbn
      simpa only [norm_mul] using summable_mul_of_summable_norm ha_nn hb_nn
    have hmul : HasSum (fun p : ℕ × (Fin T → ℕ) ↦ f 0 p.1 * ∏ t : Fin T, f t.succ (p.2 t))
        (g 0 * ∏ t : Fin T, g t.succ) :=
      (hf 0).mul hb ((by simpa only [norm_mul] using hmul_norm :
        Summable fun p : ℕ × (Fin T → ℕ) ↦ ‖f 0 p.1 * ∏ t : Fin T, f t.succ (p.2 t)‖).of_norm)
    let e := Fin.consEquiv (fun _ : Fin (T + 1) ↦ ℕ)
    have h1 : Summable (fun s : Fin (T + 1) → ℕ ↦ ‖∏ t, f t (s t)‖) := by
      rw [← e.summable_iff]
      convert hmul_norm using 1
      ext p
      dsimp [e]
      rw [Fin.prod_univ_succ]
      rfl
    have h2 : HasSum (fun s : Fin (T + 1) → ℕ ↦ ∏ t, f t (s t)) (∏ t, g t) := by
      rw [Fin.prod_univ_succ, ← e.hasSum_iff]
      convert hmul using 1
      ext p
      dsimp [e]
      rw [Fin.prod_univ_succ]
      rfl
    exact ⟨h1, h2⟩

private lemma radial_integral_eq {c R : ℝ} (hc : 0 < c) (hR : 0 < R) {sb : ℕ} (hsb : 1 ≤ sb) :
    ∫ ρ in Ioo (0 : ℝ) R, ρ ^ sb * Real.exp (-(c * ρ ^ 2)) =
      (1 / 2) * c ^ (-((sb : ℝ) + 1) / 2) *
        (Real.Gamma ((1 + (sb : ℝ)) / 2) -
          Real.upperIncompleteGamma ((1 + (sb : ℝ)) / 2) (c * R ^ 2)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  let g : ℝ → ℝ := fun u ↦
    (1 / 2) * c ^ (-((sb : ℝ) + 1) / 2) * (u ^ (((1 + (sb : ℝ)) / 2) - 1) * Real.exp (-u))
  have hcongr :
      ∫ ρ in (0 : ℝ)..R, ρ ^ sb * Real.exp (-(c * ρ ^ 2)) =
        ∫ ρ in (0 : ℝ)..R, (g ∘ fun ρ ↦ c * ρ ^ 2) ρ * (2 * c * ρ) := by
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ ?_
    have hρ0 : 0 < ρ := hρ.1
    dsimp [g, Function.comp]
    have hrpow_sq : (c * ρ ^ 2) ^ (((sb : ℝ) - 1) / 2) =
        c ^ (((sb : ℝ) - 1) / 2) * ρ ^ ((sb : ℝ) - 1) := by
      rw [Real.mul_rpow hc.le (sq_nonneg ρ),
        show (ρ ^ 2 : ℝ) = ρ ^ (2 : ℝ) from (Real.rpow_natCast ρ 2).symm,
        ← Real.rpow_mul hρ0.le, show (2 : ℝ) * (((sb : ℝ) - 1) / 2) = (sb : ℝ) - 1 by ring]
    rw [show ((1 + (sb : ℝ)) / 2) - 1 = ((sb : ℝ) - 1) / 2 by ring, hrpow_sq]
    have hρ_pow : ρ ^ ((sb : ℝ) - 1) * ρ = ρ ^ sb := by
      calc ρ ^ ((sb : ℝ) - 1) * ρ = ρ ^ ((sb : ℝ) - 1) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ρ ^ (((sb : ℝ) - 1) + 1) := (Real.rpow_add hρ0 _ _).symm
        _ = ρ ^ (sb : ℝ) := by ring_nf
        _ = ρ ^ sb := Real.rpow_natCast ρ sb
    have hc_pow : c ^ (-((sb : ℝ) + 1) / 2) * c ^ (((sb : ℝ) - 1) / 2) * c = 1 := by
      calc c ^ (-((sb : ℝ) + 1) / 2) * c ^ (((sb : ℝ) - 1) / 2) * c
          = (c ^ (-((sb : ℝ) + 1) / 2) * c ^ (((sb : ℝ) - 1) / 2)) * c ^ (1 : ℝ) := by
              rw [Real.rpow_one]
        _ = c ^ ((-((sb : ℝ) + 1) / 2) + (((sb : ℝ) - 1) / 2) + 1) := by
              rw [← Real.rpow_add hc, ← Real.rpow_add hc]
        _ = c ^ (0 : ℝ) := by ring_nf
        _ = 1 := Real.rpow_zero c
    calc ρ ^ sb * Real.exp (-(c * ρ ^ 2))
        = 1 * (ρ ^ ((sb : ℝ) - 1) * ρ) * Real.exp (-(c * ρ ^ 2)) := by rw [one_mul, hρ_pow]
      _ = (c ^ (-((sb : ℝ) + 1) / 2) * c ^ (((sb : ℝ) - 1) / 2) * c) *
            (ρ ^ ((sb : ℝ) - 1) * ρ) * Real.exp (-(c * ρ ^ 2)) := by rw [hc_pow]
      _ = 1 / 2 * c ^ (-((sb : ℝ) + 1) / 2) *
            (c ^ (((sb : ℝ) - 1) / 2) * ρ ^ ((sb : ℝ) - 1) * Real.exp (-(c * ρ ^ 2))) *
            (2 * c * ρ) := by ring
  rw [hcongr, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := R) (f := fun ρ : ℝ ↦ c * ρ ^ 2) (f' := fun ρ : ℝ ↦ 2 * c * ρ) (g := g)
    (by fun_prop) (fun ρ _ ↦ by
      convert (hasDerivAt_pow 2 ρ).const_mul c using 1
      ring)
    (fun ρ hρ ↦ by
      rw [min_eq_left hR.le, max_eq_right hR.le] at hρ
      have hρ_nn : 0 ≤ ρ := hρ.1.le
      positivity)]
  simp only [g, sq, mul_zero, intervalIntegral.integral_const_mul]
  have hspos : 0 < (1 + (sb : ℝ)) / 2 := by
    have : (1 : ℝ) ≤ (sb : ℝ) := by exact_mod_cast hsb
    linarith
  rw [Real.upperIncompleteGamma_eq_gamma_sub hspos (c * (R * R)),
    ← TauCeti.lowerIncompleteGamma_eq_integral (by positivity : 0 ≤ c * (R * R))]
  ring

private lemma angular_integral_eq {N : ℕ} (sStar : Fin (N * (N - 1) / 2) → ℕ) :
    ∫ θ in Set.univ.pi (fun _ : Fin N ↦ Ioo (-Real.pi) Real.pi),
        (∏ t : Fin (N * (N - 1) / 2),
          let q := ((pairEquivFinT N).symm t).1
          (2 * Real.cos (θ q.1 - θ q.2)) ^ sStar t) =
      phaseIntegralFactor sStar := by
  let T := N * (N - 1) / 2
  set Bθ : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N ↦ Ioo (-Real.pi) Real.pi)
  let μθ : Measure (Fin N → ℝ) := volume.restrict Bθ
  have hpi : μθ = Measure.pi (fun _ : Fin N ↦ volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    simp [μθ, Bθ, volume_pi, Measure.restrict_pi_pi]
  have hfin : IsFiniteMeasure μθ := by
    rw [hpi]
    have h1 : IsFiniteMeasure (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    infer_instance
  have hlift :
      ((∫ θ in Bθ,
          ∏ t : Fin T,
            let q := ((pairEquivFinT N).symm t).1
            (2 * Real.cos (θ q.1 - θ q.2)) ^ sStar t : ℝ) : ℂ) =
        ∫ θ in Bθ,
          ((∏ t : Fin T,
              let q := ((pairEquivFinT N).symm t).1
              (2 * Real.cos (θ q.1 - θ q.2)) ^ sStar t : ℝ) : ℂ) :=
    (integral_ofReal).symm
  refine Complex.ofReal_inj.mp (hlift.trans ?_)
  have hexpand (θ : Fin N → ℝ) :
      ((∏ t : Fin T,
          let q := ((pairEquivFinT N).symm t).1
          (2 * Real.cos (θ q.1 - θ q.2)) ^ sStar t : ℝ) : ℂ) =
        ∑ v : (t : Fin T) → Fin (sStar t + 1),
          (∏ t : Fin T, (Nat.choose (sStar t) (v t : ℕ) : ℂ)) *
            ∏ i : Fin N, Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
              (θ i : ℂ) * Complex.I) := by
    have hcos (t : Fin T) :
        let q := ((pairEquivFinT N).symm t).1
        ((2 * Real.cos (θ q.1 - θ q.2) : ℝ) : ℂ) ^ sStar t =
          ∑ vt : Fin (sStar t + 1), (Nat.choose (sStar t) (vt : ℕ) : ℂ) *
            Complex.exp (((2 * (vt : ℤ) - (sStar t : ℤ) : ℤ) : ℂ) *
              ((θ q.1 - θ q.2 : ℝ) : ℂ) * Complex.I) := by
      dsimp
      have h2cos : ((2 * Real.cos (θ ((pairEquivFinT N).symm t).1.1 -
            θ ((pairEquivFinT N).symm t).1.2) : ℝ) : ℂ) =
          Complex.exp (((θ ((pairEquivFinT N).symm t).1.1 -
            θ ((pairEquivFinT N).symm t).1.2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((θ ((pairEquivFinT N).symm t).1.1 -
            θ ((pairEquivFinT N).symm t).1.2 : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos, neg_mul]
      rw [h2cos, add_pow, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun vt _ ↦ ?_
      have hvt : (vt : ℕ) ≤ sStar t := Nat.lt_succ_iff.mp vt.isLt
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        mul_comm _ (Nat.choose (sStar t) (vt : ℕ) : ℂ)]
      congr 2
      push_cast [hvt]
      ring
    simp only [Complex.ofReal_prod, Complex.ofReal_pow]
    simp_rw [hcos]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Complex.exp_sum, ← Complex.exp_sum]
    congr 1
    have hsum := sum_phaseBalance_mul θ sStar (fun t ↦ (v t : ℕ))
    have hsumC := congrArg (· * Complex.I) (congrArg Complex.ofReal hsum).symm
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Finset.sum_mul, mul_assoc] at hsumC ⊢
    exact hsumC
  simp_rw [hexpand]
  have hint (v : (t : Fin T) → Fin (sStar t + 1)) :
      Integrable (fun θ : Fin N → ℝ ↦
        (∏ t : Fin T, (Nat.choose (sStar t) (v t : ℕ) : ℂ)) *
          ∏ i : Fin N, Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
            (θ i : ℂ) * Complex.I)) μθ := by
    refine Integrable.const_mul ?_ _
    have hcont : Continuous (fun θ : Fin N → ℝ ↦
        ∏ i : Fin N, Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
          (θ i : ℂ) * Complex.I)) := by fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ ?_)
    rw [Complex.norm_prod]
    have h1 (i : Fin N) :
        ‖Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
          (θ i : ℂ) * Complex.I)‖ = 1 := by
      have harg : (phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) * (θ i : ℂ) * Complex.I =
          (((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℝ) * θ i : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp [h1]
  have hint_sum : ∀ S : Finset ((t : Fin T) → Fin (sStar t + 1)),
      (∫ θ, ∑ v ∈ S, (∏ t : Fin T, (Nat.choose (sStar t) (v t : ℕ) : ℂ)) *
        ∏ i : Fin N, Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
          (θ i : ℂ) * Complex.I) ∂μθ) =
        ∑ v ∈ S, ∫ θ, (∏ t : Fin T, (Nat.choose (sStar t) (v t : ℕ) : ℂ)) *
          ∏ i : Fin N, Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
            (θ i : ℂ) * Complex.I) ∂μθ := by
    have hS_int : ∀ S' : Finset ((t : Fin T) → Fin (sStar t + 1)),
        Integrable (fun θ ↦ ∑ v ∈ S',
          (∏ t : Fin T, (Nat.choose (sStar t) (v t : ℕ) : ℂ)) *
            ∏ i : Fin N, Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
              (θ i : ℂ) * Complex.I)) μθ := by
      intro S'
      induction S' using Finset.induction_on with
      | empty => simp
      | insert b S' hb ihS =>
        simp_rw [Finset.sum_insert hb]
        exact (hint b).add ihS
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hint a) (hS_int S), ih]
  rw [hint_sum Finset.univ]
  have hterm_int (v : (t : Fin T) → Fin (sStar t + 1)) :
      (∫ θ,
        (∏ t : Fin T, (Nat.choose (sStar t) (v t : ℕ) : ℂ)) *
          ∏ i : Fin N, Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
            (θ i : ℂ) * Complex.I) ∂μθ) =
        (2 * (Real.pi : ℂ)) ^ N *
          (∏ t : Fin T, (Nat.choose (sStar t) (v t : ℕ) : ℂ)) *
          ∏ i : Fin N,
            (if phaseBalance sStar (fun t ↦ (v t : ℕ)) i = 0 then (1 : ℂ) else 0) := by
    rw [integral_const_mul]
    change (∏ t : Fin T, (Nat.choose (sStar t) (v t : ℕ) : ℂ)) *
        (∫ θ : Fin N → ℝ,
          ∏ i : Fin N, Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
            (θ i : ℂ) * Complex.I) ∂μθ) = _
    rw [hpi]
    have hpi_sf : ∀ i : Fin N, SigmaFinite (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
      fun _ ↦ inferInstance
    rw [MeasureTheory.integral_fin_nat_prod_eq_prod
      (fun i (x : ℝ) ↦ Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) *
        (x : ℂ) * Complex.I))]
    have h1d (i : Fin N) :
        (∫ θ in Ioo (-Real.pi) Real.pi,
          Complex.exp ((phaseBalance sStar (fun t ↦ (v t : ℕ)) i : ℂ) * (θ : ℂ) * Complex.I)) =
          (2 * (Real.pi : ℂ)) *
            (if phaseBalance sStar (fun t ↦ (v t : ℕ)) i = 0 then (1 : ℂ) else 0) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        TauCeti.integral_cexp_intCast_mul_mul_I]
      split_ifs
      · simp
      · simp
    simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  simp_rw [hterm_int, mul_assoc]
  rw [← Finset.mul_sum, phaseIntegralFactor_def]
  push_cast
  refine congrArg ((2 * (Real.pi : ℂ)) ^ N * ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · simp
  · simp

/-! ### Main convergence theorems for the joint Rayleigh CDF series -/

/-- Unconditional series expansion of the multivariate correlated Rayleigh joint CDF for an
arbitrary real symmetric positive-definite correlation matrix `J : Matrix (Fin N) (Fin N) ℝ`:
`HasSum (cdfSeriesTerm J r) ((properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real`
`{z : Fin N → ℂ | ∀ n, ‖z n‖ < r n})`. -/
theorem hasSum_jointRayleighCDF {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) (r : Fin N → ℝ) (hr : ∀ n, 0 ≤ r n) :
    HasSum (cdfSeriesTerm J r)
      ((TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {z : Fin N → ℂ | ∀ n, ‖z n‖ < r n}) := by
  set T := N * (N - 1) / 2
  set E : Set (Fin N → ℂ) := {z : Fin N → ℂ | ∀ n, ‖z n‖ < r n}
  set Jℂ : Matrix (Fin N) (Fin N) ℂ := J.map Complex.ofReal
  have hJℂ : Jℂ.PosDef := posDef_map_ofReal hJsym hJpd
  by_cases hr_zero : ∃ n, r n = 0
  · obtain ⟨n₀, hn₀⟩ := hr_zero
    have hE_empty : E = ∅ := by
      ext z
      simp only [E, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨n₀, hn₀ ▸ norm_nonneg (z n₀)⟩
    rw [hE_empty, measureReal_empty]
    have hterm_zero (sStar : Fin T → ℕ) : cdfSeriesTerm J r sStar = 0 := by
      have hspos : 0 < (1 + (sBar sStar n₀ : ℝ)) / 2 := by
        have := sBar_pos sStar n₀
        positivity
      have hrad : cdfRadialFactor J r sStar n₀ = 0 := by
        rw [cdfRadialFactor_def]
        dsimp only
        rw [hn₀, sq, mul_zero, mul_zero, zero_div,
          Real.upperIncompleteGamma_zero_right hspos, sub_self, mul_zero]
      rw [cdfSeriesTerm_def, Finset.prod_eq_zero (Finset.mem_univ n₀) hrad, mul_zero]
    have hfun : cdfSeriesTerm J r = fun _ ↦ 0 := funext hterm_zero
    rw [hfun]
    exact hasSum_zero
  push Not at hr_zero
  have hr_pos : ∀ n, 0 < r n := fun n ↦ lt_of_le_of_ne (hr n) (Ne.symm (hr_zero n))
  have hE_meas : MeasurableSet E := by
    have : E = Set.univ.pi fun n ↦ Metric.ball (0 : ℂ) (r n) := by
      ext z
      simp [E, Metric.mem_ball, dist_zero_right]
    rw [this]
    exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  have hmeas_eq :
      (TauCeti.Probability.properComplexGaussianMeasure 0 Jℂ).real E =
        ∫ z in E, TauCeti.Probability.properComplexGaussianPDFReal 0 Jℂ z := by
    rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hJℂ,
      measureReal_def, withDensity_apply _ hE_meas]
    simp_rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
    have hint : IntegrableOn (TauCeti.Probability.properComplexGaussianPDFReal 0 Jℂ) E :=
      (TauCeti.Probability.integrable_properComplexGaussianPDFReal 0 Jℂ).integrableOn
    have hnn : 0 ≤ᵐ[volume.restrict E]
        TauCeti.Probability.properComplexGaussianPDFReal 0 Jℂ :=
      ae_of_all _ fun z ↦ TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 Jℂ z
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (setIntegral_nonneg hE_meas fun z _ ↦
        TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 Jℂ z)]
  have hdet_re : Jℂ.det.re = J.det := by
    change ((RingHom.mapMatrix Complex.ofRealHom J).det).re = J.det
    rw [← RingHom.map_det]
    simp
  have hpdf_eq (z : Fin N → ℂ) :
      TauCeti.Probability.properComplexGaussianPDFReal 0 Jℂ z =
        (Real.pi ^ N * J.det)⁻¹ * Real.exp (-(star z ⬝ᵥ Jℂ⁻¹ *ᵥ z).re) := by
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hJℂ, sub_zero,
      Fintype.card_fin, hdet_re, div_eq_mul_inv, mul_comm]
  rw [hmeas_eq]
  simp_rw [hpdf_eq, integral_const_mul]
  set C₀ : ℝ := (Real.pi ^ N * J.det)⁻¹
  have hpolar :
      (∫ z in E, Real.exp (-(star z ⬝ᵥ Jℂ⁻¹ *ᵥ z).re)) =
        ∫ p in Set.univ.pi (fun n : Fin N ↦ Ioo 0 (r n) ×ˢ Ioo (-Real.pi) Real.pi),
          (∏ n, (p n).1) *
            Real.exp (-(star (fun n ↦ Complex.polarCoord.symm (p n)) ⬝ᵥ
              Jℂ⁻¹ *ᵥ (fun n ↦ Complex.polarCoord.symm (p n))).re) := by
    rw [← integral_indicator hE_meas,
      ← Complex.integral_comp_pi_polarCoord_symm
        (E.indicator fun z ↦ Real.exp (-(star z ⬝ᵥ Jℂ⁻¹ *ᵥ z).re))]
    set B := Set.univ.pi (fun n : Fin N ↦ Ioo 0 (r n) ×ˢ Ioo (-Real.pi) Real.pi)
    have hB_meas : MeasurableSet B :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo.prod measurableSet_Ioo
    have hB_sub : B ⊆ Set.univ.pi fun _ : Fin N ↦ Complex.polarCoord.target := by
      intro p hp n _
      have hn := hp n (mem_univ n)
      exact ⟨hn.1.1, hn.2⟩
    have htarget_meas : MeasurableSet (Set.univ.pi fun _ : Fin N ↦ Complex.polarCoord.target) :=
      MeasurableSet.univ_pi fun _ ↦ Complex.polarCoord.open_target.measurableSet
    rw [← integral_indicator htarget_meas, ← integral_indicator hB_meas]
    congr 1
    funext p
    by_cases hp : p ∈ B
    · have hp_t : p ∈ Set.univ.pi fun _ : Fin N ↦ Complex.polarCoord.target := hB_sub hp
      have hp_E : (fun n ↦ Complex.polarCoord.symm (p n)) ∈ E := by
        intro n
        have hn := hp n (mem_univ n)
        rw [Complex.norm_polarCoord_symm, abs_of_pos hn.1.1]
        exact hn.1.2
      rw [Set.indicator_of_mem hp_t, Set.indicator_of_mem hp_E, Set.indicator_of_mem hp,
        smul_eq_mul]
    · by_cases hp_t : p ∈ Set.univ.pi fun _ : Fin N ↦ Complex.polarCoord.target
      · have hp_nE : (fun n ↦ Complex.polarCoord.symm (p n)) ∉ E := by
          intro hE
          apply hp
          intro n _
          have ht := hp_t n (mem_univ n)
          have hnorm := hE n
          rw [Complex.norm_polarCoord_symm, abs_of_pos ht.1] at hnorm
          exact ⟨⟨ht.1, hnorm⟩, ht.2⟩
        rw [Set.indicator_of_mem hp_t, Set.indicator_of_notMem hp_nE, smul_zero,
          Set.indicator_of_notMem hp]
      · rw [Set.indicator_of_notMem hp_t, Set.indicator_of_notMem hp]
  rw [hpolar]
  set B := Set.univ.pi (fun n : Fin N ↦ Ioo 0 (r n) ×ˢ Ioo (-Real.pi) Real.pi)
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo.prod measurableSet_Ioo
  let cDiag : Fin N → ℝ := fun n ↦ J.adjugate n n / J.det
  let W : (Fin N → ℝ × ℝ) → ℝ := fun p ↦
    (∏ n : Fin N, (p n).1) * ∏ n : Fin N, Real.exp (-cDiag n * (p n).1 ^ 2)
  let a : Fin T → (Fin N → ℝ × ℝ) → ℝ := fun t p ↦
    let q := ((pairEquivFinT N).symm t).1
    (-J.adjugate q.1 q.2 / J.det) * (p q.1).1 * (p q.2).1 *
      (2 * Real.cos ((p q.1).2 - (p q.2).2))
  have hintegrand (p : Fin N → ℝ × ℝ) :
      (∏ n, (p n).1) *
          Real.exp (-(star (fun n ↦ Complex.polarCoord.symm (p n)) ⬝ᵥ
            Jℂ⁻¹ *ᵥ (fun n ↦ Complex.polarCoord.symm (p n))).re) =
        W p * ∏ t : Fin T, Real.exp (a t p) := by
    rw [re_star_dotProduct_inv_mulVec_polar hJsym hJpd p, neg_add, Real.exp_add]
    have h1 :
        Real.exp (-(∑ n : Fin N, (J.adjugate n n / J.det) * (p n).1 ^ 2)) =
          ∏ n : Fin N, Real.exp (-cDiag n * (p n).1 ^ 2) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      dsimp [cDiag]
      congr 1
      ring
    have h2 :
        Real.exp (-(∑ t : Fin T,
            let q := ((pairEquivFinT N).symm t).1
            2 * (J.adjugate q.1 q.2 / J.det) * (p q.1).1 * (p q.2).1 *
              Real.cos ((p q.1).2 - (p q.2).2))) =
          ∏ t : Fin T, Real.exp (a t p) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      congr 1
      dsimp [a]
      ring
    rw [h1, h2]
    dsimp [W]
    ring
  simp_rw [hintegrand]
  let F : (Fin T → ℕ) → (Fin N → ℝ × ℝ) → ℝ := fun sStar p ↦
    W p * ∏ t : Fin T, (a t p) ^ sStar t / ((sStar t).factorial : ℝ)
  let M : Fin T → ℝ := fun t ↦
    let q := ((pairEquivFinT N).symm t).1
    (2 * |J.adjugate q.1 q.2| / J.det) * r q.1 * r q.2
  let bound : (Fin T → ℕ) → (Fin N → ℝ × ℝ) → ℝ := fun sStar _ ↦
    (∏ n : Fin N, r n) * ∏ t : Fin T, (M t) ^ sStar t / ((sStar t).factorial : ℝ)
  have hB_fin : IsFiniteMeasure (volume.restrict B) := by
    have hvol : volume B < ⊤ := by
      rw [volume_pi, Measure.pi_pi]
      refine ENNReal.prod_lt_top fun n _ ↦ ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
    exact ⟨by simp [hvol]⟩
  have hF_meas (sStar : Fin T → ℕ) : AEStronglyMeasurable (F sStar) (volume.restrict B) := by
    have hcont : Continuous (F sStar) := by
      dsimp [F, W, cDiag, a]
      fun_prop
    exact hcont.measurable.aestronglyMeasurable
  have h_bound (sStar : Fin T → ℕ) :
      ∀ᵐ p ∂(volume.restrict B), ‖F sStar p‖ ≤ bound sStar p := by
    have prod_le : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ},
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro ι _ s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hfa := hf a (Finset.mem_insert_self a s)
        have hga := hfa.trans (hfg a (Finset.mem_insert_self a s))
        have hfs := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        exact (mul_le_mul_of_nonneg_right (hfg a (Finset.mem_insert_self a s)) hfs).trans
          (mul_le_mul_of_nonneg_left (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hga)
    filter_upwards [ae_restrict_mem hB_meas] with p hp
    have hWn : 0 ≤ W p := mul_nonneg
      (Finset.prod_nonneg fun n _ ↦ (hp n (mem_univ n)).1.1.le)
      (Finset.prod_nonneg fun n _ ↦ (Real.exp_pos _).le)
    have hW_le : W p ≤ ∏ n : Fin N, r n := by
      have hprod_nn : 0 ≤ ∏ n : Fin N, (p n).1 :=
        Finset.prod_nonneg fun n _ ↦ (hp n (mem_univ n)).1.1.le
      have hexp_le : (∏ n : Fin N, Real.exp (-cDiag n * (p n).1 ^ 2)) ≤ 1 := by
        have h1 : (∏ n : Fin N, Real.exp (-cDiag n * (p n).1 ^ 2)) ≤ ∏ _ : Fin N, (1 : ℝ) := by
          refine prod_le (Finset.univ : Finset (Fin N)) (fun _ _ ↦ (Real.exp_pos _).le) fun n _ ↦ ?_
          rw [Real.exp_le_one_iff]
          have hdiag := diag_adjugate_div_det_pos hJpd n
          have hsq : 0 ≤ (p n).1 ^ 2 := sq_nonneg _
          dsimp [cDiag]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdiag.le) hsq
        simpa only [Finset.prod_const_one] using h1
      have hW_le1 : W p ≤ ∏ n : Fin N, (p n).1 := by
        dsimp [W]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le hprod_nn
      exact hW_le1.trans (prod_le (Finset.univ : Finset (Fin N))
        (fun n _ ↦ (hp n (mem_univ n)).1.1.le) fun n _ ↦ (hp n (mem_univ n)).1.2.le)
    have ha_le (t : Fin T) : |a t p| ≤ M t := by
      set q := ((pairEquivFinT N).symm t).1
      have h1 : 0 ≤ (p q.1).1 := (hp q.1 (mem_univ _)).1.1.le
      have h2 : 0 ≤ (p q.2).1 := (hp q.2 (mem_univ _)).1.1.le
      have h1r : (p q.1).1 ≤ r q.1 := (hp q.1 (mem_univ _)).1.2.le
      have h2r : (p q.2).1 ≤ r q.2 := (hp q.2 (mem_univ _)).1.2.le
      have hr1 : 0 ≤ r q.1 := hr q.1
      have hr2 : 0 ≤ r q.2 := hr q.2
      have hcos : |Real.cos ((p q.1).2 - (p q.2).2)| ≤ 1 := Real.abs_cos_le_one _
      have hD : 0 < J.det := hJpd.det_pos
      dsimp [a, M]
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_neg, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hD,
        abs_of_nonneg h1, abs_of_nonneg h2]
      calc |J.adjugate q.1 q.2| / J.det * (p q.1).1 * (p q.2).1 *
              (2 * |Real.cos ((p q.1).2 - (p q.2).2)|)
          ≤ |J.adjugate q.1 q.2| / J.det * r q.1 * r q.2 * (2 * 1) := by gcongr
        _ = 2 * |J.adjugate q.1 q.2| / J.det * r q.1 * r q.2 := by ring
    dsimp [F, bound]
    rw [abs_mul, abs_of_nonneg hWn, Finset.abs_prod]
    have hprod_le :
        (∏ t : Fin T, |a t p ^ sStar t / ((sStar t).factorial : ℝ)|) ≤
          ∏ t : Fin T, (M t) ^ sStar t / ((sStar t).factorial : ℝ) := by
      refine prod_le (Finset.univ : Finset (Fin T)) (fun _ _ ↦ abs_nonneg _) fun t _ ↦ ?_
      rw [abs_div, abs_pow, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha_le t) _)
        (Nat.cast_nonneg _)
    have hprod_nn : 0 ≤ ∏ t : Fin T, |a t p ^ sStar t / ((sStar t).factorial : ℝ)| :=
      Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    exact (mul_le_mul_of_nonneg_right hW_le hprod_nn).trans
      (mul_le_mul_of_nonneg_left hprod_le (Finset.prod_nonneg fun n _ ↦ hr n))
  have hbound_sum : ∀ᵐ p ∂(volume.restrict B), Summable fun sStar ↦ bound sStar p := by
    refine ae_of_all _ fun _ ↦ ?_
    have hprod := hasSum_fin_prod
      (fun t k ↦ (M t) ^ k / (k.factorial : ℝ)) (fun t ↦ Real.exp (M t))
      (fun t ↦ by
        simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
          Real.summable_pow_div_factorial |M t|)
      (fun t ↦ by simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (M t))
    exact (hprod.2.mul_left (∏ n : Fin N, r n)).summable
  have hbound_int : Integrable (fun p ↦ ∑' sStar, bound sStar p) (volume.restrict B) := by
    have hconst : (fun _ : Fin N → ℝ × ℝ ↦
        ∑' sStar : Fin T → ℕ,
          (∏ n : Fin N, r n) * ∏ t : Fin T, (M t) ^ sStar t / ((sStar t).factorial : ℝ)) =
        (fun p ↦ ∑' sStar, bound sStar p) := rfl
    rw [← hconst]
    exact integrable_const _
  have hlim : ∀ᵐ p ∂(volume.restrict B),
      HasSum (fun sStar ↦ F sStar p) (W p * ∏ t : Fin T, Real.exp (a t p)) := by
    refine ae_of_all _ fun p ↦ ?_
    have hprod := hasSum_fin_prod
      (fun t k ↦ (a t p) ^ k / (k.factorial : ℝ)) (fun t ↦ Real.exp (a t p))
      (fun t ↦ by
        simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
          Real.summable_pow_div_factorial |a t p|)
      (fun t ↦ by simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (a t p))
    exact hprod.2.mul_left (W p)
  have hdom :
      HasSum (fun sStar ↦ ∫ p in B, F sStar p)
        (∫ p in B, W p * ∏ t : Fin T, Real.exp (a t p)) :=
    MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas h_bound hbound_sum
      hbound_int hlim
  have hdom_scaled := hdom.mul_left C₀
  have hterm_eq (sStar : Fin T → ℕ) :
      C₀ * ∫ p in B, F sStar p = cdfSeriesTerm J r sStar := by
    have hfactor (p : Fin N → ℝ × ℝ) :
        F sStar p = (∏ t : Fin T, cdfPairFactor J sStar t) *
          ((∏ n : Fin N, (p n).1 ^ sBar sStar n * Real.exp (-cDiag n * (p n).1 ^ 2)) *
            ∏ t : Fin T,
              let q := ((pairEquivFinT N).symm t).1
              (2 * Real.cos ((p q.1).2 - (p q.2).2)) ^ sStar t) := by
      have hpair :
          (∏ t : Fin T, (a t p) ^ sStar t / ((sStar t).factorial : ℝ)) =
            (∏ t : Fin T, cdfPairFactor J sStar t) *
              (∏ t : Fin T,
                let q := ((pairEquivFinT N).symm t).1
                ((p q.1).1 ^ sStar t * (p q.2).1 ^ sStar t) *
                  (2 * Real.cos ((p q.1).2 - (p q.2).2)) ^ sStar t) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [cdfPairFactor_def]
        dsimp [a]
        rw [mul_pow, mul_pow, mul_pow, div_pow]
        have hneg :
            (-J.adjugate ((pairEquivFinT N).symm t).1.1 ((pairEquivFinT N).symm t).1.2 /
              J.det) ^ sStar t / ((sStar t).factorial : ℝ) =
            (-J.adjugate ((pairEquivFinT N).symm t).1.1 ((pairEquivFinT N).symm t).1.2) ^
              sStar t / (((sStar t).factorial : ℝ) * J.det ^ sStar t) := by
          rw [div_pow, div_div, mul_comm (J.det ^ sStar t)]
        rw [← hneg]
        ring
      dsimp [F, W]
      rw [hpair, Finset.prod_mul_distrib]
      have hrad_pow := prod_rho_mul_prod_pair (fun n ↦ (p n).1) sStar
      calc (∏ n, (p n).1) * (∏ n, Real.exp (-cDiag n * (p n).1 ^ 2)) *
              ((∏ t, cdfPairFactor J sStar t) *
                ((∏ t, (p ((pairEquivFinT N).symm t).1.1).1 ^ sStar t *
                  (p ((pairEquivFinT N).symm t).1.2).1 ^ sStar t) *
                  ∏ t, (2 * Real.cos ((p ((pairEquivFinT N).symm t).1.1).2 -
                    (p ((pairEquivFinT N).symm t).1.2).2)) ^ sStar t))
          = (∏ t, cdfPairFactor J sStar t) *
              (((∏ n, (p n).1) *
                (∏ t, (p ((pairEquivFinT N).symm t).1.1).1 ^ sStar t *
                  (p ((pairEquivFinT N).symm t).1.2).1 ^ sStar t)) *
                (∏ n, Real.exp (-cDiag n * (p n).1 ^ 2)) *
                ∏ t, (2 * Real.cos ((p ((pairEquivFinT N).symm t).1.1).2 -
                  (p ((pairEquivFinT N).symm t).1.2).2)) ^ sStar t) := by ring
        _ = (∏ t, cdfPairFactor J sStar t) *
              (((∏ n, (p n).1 ^ sBar sStar n) * (∏ n, Real.exp (-cDiag n * (p n).1 ^ 2))) *
                ∏ t, (2 * Real.cos ((p ((pairEquivFinT N).symm t).1.1).2 -
                  (p ((pairEquivFinT N).symm t).1.2).2)) ^ sStar t) := by rw [hrad_pow]
        _ = _ := by rw [Finset.prod_mul_distrib]
    simp_rw [hfactor, integral_const_mul]
    set Bρ : Set (Fin N → ℝ) := Set.univ.pi (fun n ↦ Ioo 0 (r n))
    set Bθ : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N ↦ Ioo (-Real.pi) Real.pi)
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)
    have he_mp : MeasurePreserving e volume volume :=
      volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)
    have hB_pre : B = e ⁻¹' (Bρ ×ˢ Bθ) := by
      ext p
      simp only [B, Bρ, Bθ, mem_preimage, mem_prod, mem_univ_pi]
      exact ⟨fun hp ↦ ⟨fun n ↦ (hp n).1, fun n ↦ (hp n).2⟩, fun ⟨h1, h2⟩ n ↦ ⟨h1 n, h2 n⟩⟩
    have hsplit_int :
        (∫ p in B,
            (∏ n : Fin N, (p n).1 ^ sBar sStar n * Real.exp (-cDiag n * (p n).1 ^ 2)) *
              ∏ t : Fin T,
                let q := ((pairEquivFinT N).symm t).1
                (2 * Real.cos ((p q.1).2 - (p q.2).2)) ^ sStar t) =
          (∫ ρ in Bρ, ∏ n : Fin N, ρ n ^ sBar sStar n * Real.exp (-cDiag n * ρ n ^ 2)) *
            (∫ θ in Bθ,
              ∏ t : Fin T,
                let q := ((pairEquivFinT N).symm t).1
                (2 * Real.cos (θ q.1 - θ q.2)) ^ sStar t) := by
      let G : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun q ↦
        (∏ n : Fin N, q.1 n ^ sBar sStar n * Real.exp (-cDiag n * q.1 n ^ 2)) *
          (∏ t : Fin T,
            let p := ((pairEquivFinT N).symm t).1
            (2 * Real.cos (q.2 p.1 - q.2 p.2)) ^ sStar t)
      have hcomp := he_mp.setIntegral_preimage_emb e.measurableEmbedding G (Bρ ×ˢ Bθ)
      rw [← hB_pre] at hcomp
      change (∫ p in B, G (e p)) = _ at hcomp
      have he_eq : (∫ p in B, G (e p)) =
          ∫ p in B,
            (∏ n : Fin N, (p n).1 ^ sBar sStar n * Real.exp (-cDiag n * (p n).1 ^ 2)) *
              ∏ t : Fin T,
                let q := ((pairEquivFinT N).symm t).1
                (2 * Real.cos ((p q.1).2 - (p q.2).2)) ^ sStar t := rfl
      rw [← he_eq, hcomp, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hsf_ρ : SigmaFinite (volume.restrict Bρ) := inferInstance
      have hsf_θ : SigmaFinite (volume.restrict Bθ) := inferInstance
      exact MeasureTheory.integral_prod_mul
        (f := fun ρ : Fin N → ℝ ↦ ∏ n : Fin N, ρ n ^ sBar sStar n * Real.exp (-cDiag n * ρ n ^ 2))
        (g := fun θ : Fin N → ℝ ↦ ∏ t : Fin T,
          let q := ((pairEquivFinT N).symm t).1
          (2 * Real.cos (θ q.1 - θ q.2)) ^ sStar t)
    have hrad_int :
        (∫ ρ in Bρ, ∏ n : Fin N, ρ n ^ sBar sStar n * Real.exp (-cDiag n * ρ n ^ 2)) =
          ∏ n : Fin N, cdfRadialFactor J r sStar n := by
      have hpi : (volume : Measure (Fin N → ℝ)).restrict Bρ =
          Measure.pi (fun n : Fin N ↦ volume.restrict (Ioo 0 (r n))) := by
        simp [Bρ, volume_pi, Measure.restrict_pi_pi]
      change (∫ ρ : Fin N → ℝ,
          ∏ n : Fin N, ρ n ^ sBar sStar n * Real.exp (-cDiag n * ρ n ^ 2)
          ∂((volume : Measure (Fin N → ℝ)).restrict Bρ)) = _
      rw [hpi]
      have hsf : ∀ n : Fin N, SigmaFinite (volume.restrict (Ioo 0 (r n))) := fun _ ↦ inferInstance
      rw [MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun n x ↦ x ^ sBar sStar n * Real.exp (-cDiag n * x ^ 2))]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hrad :=
        radial_integral_eq (diag_adjugate_div_det_pos hJpd n) (hr_pos n) (sBar_pos sStar n)
      rw [cdfRadialFactor_def]
      dsimp [cDiag]
      convert hrad using 2
      · ext x
        congr 2
        ring
      · congr 2
        ring
    have hang_int := angular_integral_eq sStar
    rw [hsplit_int, hrad_int, hang_int, cdfSeriesTerm_def]
    dsimp [C₀]
    ring
  simpa only [hterm_eq] using hdom_scaled

/-- Convergence of the finite triangular partial sums `cdfPartialSum J r s₀` as `s₀ → ∞` to
the multivariate correlated Rayleigh joint CDF. -/
theorem tendsto_cdfPartialSum_jointRayleighCDF {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (hJsym : J.IsSymm) (hJpd : J.PosDef) (r : Fin N → ℝ) (hr : ∀ n, 0 ≤ r n) :
    Filter.Tendsto (cdfPartialSum J r) Filter.atTop
      (nhds ((TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {z : Fin N → ℂ | ∀ n, ‖z n‖ < r n})) := by
  have hsum := hasSum_jointRayleighCDF J hJsym hJpd r hr
  have hcof : Filter.Tendsto (fun s₀ ↦ boundedExponentFinset (N * (N - 1) / 2) s₀)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    refine fun S ↦ ⟨S.sup (fun sStar ↦ ∑ t, sStar t), fun s₀ hs₀ sStar hsStar ↦ ?_⟩
    rw [mem_boundedExponentFinset]
    exact (Finset.le_sup (f := fun sStar ↦ ∑ t, sStar t) hsStar).trans hs₀
  have hfun : (fun s₀ ↦ ∑ b ∈ boundedExponentFinset (N * (N - 1) / 2) s₀, cdfSeriesTerm J r b) =
      cdfPartialSum J r := by
    ext s₀
    rw [cdfPartialSum_def]
  simpa only [Function.comp_def, hfun] using hsum.comp hcof

end

end

end Papers.arxiv_2310_14251
