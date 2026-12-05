module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04134.ModelConverse

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Converse Hyperbolic Model Classification (`arXiv:2311.04134`)

This module proves the converse direction of Theorem `\label{Thm:model}` (3) in
`main.tex` (§2.4, lines 463–464):

- `isHyperbolic_of_model_horizStrip`: if a univalent disc self-map `φ` admits a holomorphic
  model `(S_{(a, b)}, h, z ↦ z + 1)` on a bounded horizontal strip (`a < b`), then `φ` is
  hyperbolic and the strip width equals `b - a = π / |log (multiplier φ).re|`.

## Source correspondence

Supports `main.tex` (`arXiv:2311.04134`), Section 2.4
(`\label{Thm:model}` (3), lines 463–464).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold UpperHalfPlane

/-! ### Converse Hyperbolic Strip Width Formula (`Thm:model` (3)) -/

section HyperbolicConverse

/-- Converse of Theorem `\label{Thm:model}` (3): `(S_{(a, b)}, h, z + 1)` implies hyperbolic
with strip width `b - a = π / |log (multiplier φ).re|`. -/
lemma isHyperbolic_of_model_horizStrip {φ : UnivalentSelfMap unitDisc}
    {a b : ℝ} (hab : a < b) {h : unitDisc → horizStripOpen (Ioo a b) isOpen_Ioo}
    (hM : IsHolomorphicModel φ (horizStripOpen (Ioo a b) isOpen_Ioo) h
      (horizStripShift (Ioo a b) isOpen_Ioo 1)) :
    HolSelfMap.IsHyperbolic φ.toHolMap ∧
      b - a = Real.pi / |Real.log (HolSelfMap.multiplier φ.toHolMap).re| := by
  have hφ : HolSelfMap.IsNonElliptic φ.toHolMap := isNonElliptic_of_model_horizStripShift hM
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  let α₀ : ℝ := Real.pi / (b - a)
  have hα₀ : 0 < α₀ := div_pos Real.pi_pos hba
  have hlow_bound : α₀ ≤ -Real.log (HolSelfMap.multiplier φ.toHolMap).re := by
    let E := horizStripIooEquivUpperHalfPlane hab
    let f : unitDisc → ℍ := fun z ↦ E (h z)
    have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
      (mdifferentiable_biholomorph E).comp hM.mdifferentiable_h
    let u : ℍ := f z₀
    let y : ℝ := (u : ℂ).im
    have hy : 0 < y := u.im_pos
    let u_pure : ℍ := ⟨I * (y : ℂ), by simp [hy]⟩
    have hiter : ∀ n : ℕ, (f (φ^[n] z₀) : ℂ) = ((Real.exp (α₀ * n) : ℝ) : ℂ) * (u : ℂ) :=
      fun n ↦ by
        have hsh : ((horizStripShift (Ioo a b) isOpen_Ioo 1)^[n] (h z₀) : ℂ) =
            (h z₀ : ℂ) + (n : ℂ) := by
          simpa using horizStripShift_iterate (Ioo a b) isOpen_Ioo 1 n (h z₀)
        change (E (h (φ^[n] z₀)) : ℂ) = _
        rw [hM.intertwine_iterate n z₀, horizStripIooEquivUpperHalfPlane_apply]
        change Complex.exp (((α₀ : ℝ) : ℂ) *
            (((horizStripShift (Ioo a b) isOpen_Ioo 1)^[n] (h z₀) : ℂ) - (a : ℂ) * I)) = _
        rw [hsh, show ((α₀ : ℝ) : ℂ) * ((h z₀ : ℂ) + (n : ℂ) - (a : ℂ) * I) =
            ((α₀ : ℝ) : ℂ) * (n : ℂ) + ((α₀ : ℝ) : ℂ) * ((h z₀ : ℂ) - (a : ℂ) * I) by ring,
          Complex.exp_add]
        congr 1
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    have hlower_n : ∀ n : ℕ, 1 ≤ n →
        α₀ - 2 * dist u u_pure / (n : ℝ) ≤
          (2 * TauCeti.hyperbolicDist ((φ^[n] z₀ : unitDisc) : ℂ) (z₀ : ℂ)) / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsp := unitDisc_to_uhp_dist_le hf (φ^[n] z₀) z₀
      let v_pure : ℍ := ⟨I * ((Real.exp (α₀ * n) * y : ℝ) : ℂ), by
        simpa only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
          zero_add, Complex.ofReal_re] using mul_pos (Real.exp_pos (α₀ * n)) hy⟩
      have htri1 := dist_triangle v_pure (f (φ^[n] z₀)) u
      have htri2 := dist_triangle v_pure u u_pure
      have hdist_vn : dist v_pure (f (φ^[n] z₀)) = dist u_pure u := by
        have hv1 : (v_pure : ℂ) = ((Real.exp (α₀ * n) : ℝ) : ℂ) * (u_pure : ℂ) := by
          change I * ((Real.exp (α₀ * n) * y : ℝ) : ℂ) =
            ((Real.exp (α₀ * n) : ℝ) : ℂ) * (I * (y : ℂ))
          push_cast; ring
        have hv2 : (f (φ^[n] z₀) : ℂ) = ((Real.exp (α₀ * n) : ℝ) : ℂ) * (u : ℂ) := hiter n
        exact uhp_dist_mul_pos (Real.exp_pos (α₀ * n)) hv1 hv2
      have hdist_pure : dist v_pure u_pure = (n : ℝ) * α₀ := by
        have hre_eq : (v_pure : ℂ).re = (u_pure : ℂ).re := by
          change (I * ((Real.exp (α₀ * n) * y : ℝ) : ℂ)).re = (I * (y : ℂ)).re
          simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im,
            mul_zero, sub_zero]
        rw [UpperHalfPlane.dist_of_re_eq hre_eq]
        have hv_im : v_pure.im = Real.exp (α₀ * n) * y := by
          change (I * ((Real.exp (α₀ * n) * y : ℝ) : ℂ)).im = _
          simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
            zero_add, Complex.ofReal_re]
        have hu_im : u_pure.im = y := by
          change (I * (y : ℂ)).im = _
          simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
            zero_add, Complex.ofReal_re]
        rw [hv_im, hu_im, Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp, Real.dist_eq,
          add_sub_cancel_right, abs_of_nonneg (mul_nonneg hα₀.le (Nat.cast_nonneg n))]
        ring
      have hcomb : (n : ℝ) * α₀ - 2 * dist u u_pure ≤
          2 * TauCeti.hyperbolicDist ((φ^[n] z₀ : unitDisc) : ℂ) (z₀ : ℂ) := by
        rw [dist_comm u_pure u] at hdist_vn
        linarith
      calc α₀ - 2 * dist u u_pure / (n : ℝ)
          = ((n : ℝ) * α₀ - 2 * dist u u_pure) / (n : ℝ) := by
              rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
        _ ≤ (2 * TauCeti.hyperbolicDist ((φ^[n] z₀ : unitDisc) : ℂ) (z₀ : ℂ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right hcomb hn_pos.le
    have hlim_lhs : Tendsto (fun n : ℕ ↦ α₀ - 2 * dist u u_pure / (n : ℝ)) atTop (𝓝 α₀) := by
      have hsub := (tendsto_const_nhds (x := α₀)).sub
        ((tendsto_const_nhds (x := 2 * dist u u_pure)).div_atTop tendsto_natCast_atTop_atTop)
      simpa using hsub
    exact le_of_tendsto_of_tendsto hlim_lhs (HolSelfMap.tendsto_hyperbolicDist_iterate_div hφ z₀)
      ((eventually_ge_atTop 1).mono fun n hn ↦ hlower_n n hn)
  have hlog_pos : 0 < -Real.log (HolSelfMap.multiplier φ.toHolMap).re := hα₀.trans_le hlow_bound
  obtain ⟨hre0, hre1, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hφ
  have hre_lt1 : (HolSelfMap.multiplier φ.toHolMap).re < 1 := by
    by_contra hge
    have h1 : (HolSelfMap.multiplier φ.toHolMap).re = 1 := le_antisymm hre1 (not_lt.mp hge)
    rw [h1, Real.log_one, neg_zero] at hlog_pos
    exact lt_irrefl 0 hlog_pos
  have hhyp : HolSelfMap.IsHyperbolic φ.toHolMap := ⟨hφ, hre_lt1⟩
  have hhigh_bound : -Real.log (HolSelfMap.multiplier φ.toHolMap).re ≤ α₀ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hgap : ∀ δ : ℝ, 0 < δ → 2 * δ < b - a →
        -Real.log (HolSelfMap.multiplier φ.toHolMap).re ≤ Real.pi / (b - a - 2 * δ) := by
      intro δ hδ hδ_lt
      let a' : ℝ := a + δ
      let b' : ℝ := b - δ
      have hab' : a' < b' := by linarith
      have hba' : 0 < b' - a' := sub_pos.mpr hab'
      let α' : ℝ := Real.pi / (b' - a')
      have hα' : 0 < α' := div_pos Real.pi_pos hba'
      let box : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc 0 1 ×ˢ Icc a' b')
      have hbox_cpt : IsCompact box :=
        (isCompact_Icc.prod isCompact_Icc).image
          ((continuous_ofReal.comp continuous_fst).add
            ((continuous_ofReal.comp continuous_snd).mul continuous_const))
      have hbox_sub : box ⊆ horizStrip (Ioo a b) := by
        rintro _ ⟨⟨x, y⟩, ⟨⟨_, _⟩, hy⟩, rfl⟩
        change ((x : ℂ) + (y : ℂ) * I).im ∈ Ioo a b
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      let K : Set (horizStripOpen (Ioo a b) isOpen_Ioo) := Subtype.val ⁻¹' box
      have hK_cpt : IsCompact K :=
        (isOpen_horizStrip isOpen_Ioo).isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
          hbox_cpt (by rwa [Subtype.range_coe])
      obtain ⟨N, hN⟩ := hM.exists_iterate_mapsTo_range_h_of_isCompact hK_cpt
      have h_half_strip : ∀ w : ℂ, (N : ℝ) ≤ w.re → a' ≤ w.im → w.im ≤ b' →
          ∃ hw : w ∈ horizStripOpen (Ioo a b) isOpen_Ioo,
            (⟨w, hw⟩ : horizStripOpen (Ioo a b) isOpen_Ioo) ∈ Set.range h := by
        intro w hw_re hw_im_lo hw_im_hi
        have hw_mem : w ∈ horizStripOpen (Ioo a b) isOpen_Ioo :=
          ⟨by linarith, by linarith⟩
        refine ⟨hw_mem, ?_⟩
        let k : ℕ := Nat.floor (w.re - (N : ℝ))
        have hk_le : (k : ℝ) ≤ w.re - (N : ℝ) := Nat.floor_le (sub_nonneg.mpr hw_re)
        have hlt_k1 : w.re - (N : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        let w₀ : ℂ := w - ((N + k : ℕ) : ℂ)
        have hw₀_re : w₀.re = w.re - ((N + k : ℕ) : ℝ) := by simp [w₀]
        have hw₀_im : w₀.im = w.im := by simp [w₀]
        have hw₀_box : w₀ ∈ box := by
          refine ⟨(w₀.re, w₀.im), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
          · rw [hw₀_re]; push_cast; linarith
          · rw [hw₀_re]; push_cast; linarith
          · rw [hw₀_im]; exact hw_im_lo
          · rw [hw₀_im]; exact hw_im_hi
          · simp
        have hw₀_K : (⟨w₀, hbox_sub hw₀_box⟩ : horizStripOpen (Ioo a b) isOpen_Ioo) ∈ K :=
          hw₀_box
        have himN := hN N le_rfl hw₀_K
        have halpha_k : ∀ m : ℕ, ∀ x : horizStripOpen (Ioo a b) isOpen_Ioo,
            x ∈ Set.range h →
            ((horizStripShift (Ioo a b) isOpen_Ioo 1)^[m] x) ∈ Set.range h := by
          intro m x hx
          induction m generalizing x with
          | zero => exact hx
          | succ m ih =>
            obtain ⟨z, rfl⟩ := hx
            rw [Function.iterate_succ_apply, ← hM.intertwine z]
            exact ih _ ⟨φ z, rfl⟩
        have himNk := halpha_k k _ himN
        convert himNk using 1
        apply Subtype.ext
        rw [horizStripShift_iterate, horizStripShift_iterate, Complex.ofReal_one, mul_one,
          mul_one]
        dsimp only [Subtype.coe_mk, w₀]
        push_cast; ring
      let G : ℍ → ℂ := fun u ↦
        (N : ℂ) + (a' : ℂ) * I + (((α'⁻¹ : ℝ) : ℂ) * Complex.log ((u : ℂ) + 2 * I))
      have hG_im_pos : ∀ u : ℍ, 0 < ((u : ℂ) + 2 * I).im := fun u ↦ by
        simp only [add_im, UpperHalfPlane.coe_im, mul_im, re_ofNat, I_im, mul_one, im_ofNat,
          I_re, mul_zero, add_zero]
        linarith [u.im_pos]
      have hG_bounds : ∀ u : ℍ, (N : ℝ) ≤ (G u).re ∧ a' < (G u).im ∧ (G u).im < b' := fun u ↦ by
        have him : 0 < ((u : ℂ) + 2 * I).im := hG_im_pos u
        have harg_pos : 0 < ((u : ℂ) + 2 * I).arg :=
          (Complex.arg_nonneg_iff.mpr him.le).lt_of_ne' fun h0 ↦
            him.ne' (Complex.arg_eq_zero_iff.mp h0).2
        have harg_lt : ((u : ℂ) + 2 * I).arg < Real.pi :=
          Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
        have hnorm_gt : 1 < ‖(u : ℂ) + 2 * I‖ := by
          have him2 : 2 < ((u : ℂ) + 2 * I).im := by
            simp only [add_im, UpperHalfPlane.coe_im, mul_im, re_ofNat, I_im, mul_one, im_ofNat,
              I_re, mul_zero, add_zero]
            linarith [u.im_pos]
          have hle := Complex.abs_im_le_norm ((u : ℂ) + 2 * I)
          linarith [le_abs_self ((u : ℂ) + 2 * I).im]
        have hlog_re : (G u).re = (N : ℝ) + α'⁻¹ * Real.log ‖(u : ℂ) + 2 * I‖ := by
          simp only [G, add_re, natCast_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
            sub_zero, add_zero, Complex.log_re, zero_mul]
        have hlog_im : (G u).im = a' + α'⁻¹ * ((u : ℂ) + 2 * I).arg := by
          simp [G, Complex.log_im]
        refine ⟨?_, ?_, ?_⟩
        · rw [hlog_re]
          linarith [mul_nonneg (inv_nonneg.mpr hα'.le) (Real.log_nonneg hnorm_gt.le)]
        · rw [hlog_im]
          linarith [mul_pos (inv_pos.mpr hα') harg_pos]
        · rw [hlog_im, show α'⁻¹ = (b' - a') / Real.pi from inv_div _ _]
          have hmul : (b' - a') / Real.pi * ((u : ℂ) + 2 * I).arg <
              (b' - a') / Real.pi * Real.pi :=
            mul_lt_mul_of_pos_left harg_lt (div_pos hba' Real.pi_pos)
          rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at hmul
          linarith
      let f_uhp : ℍ → horizStripOpen (Ioo a b) isOpen_Ioo := fun u ↦
        ⟨G u, (h_half_strip (G u) (hG_bounds u).1 (hG_bounds u).2.1.le
          (hG_bounds u).2.2.le).1⟩
      have hf_sub : ∀ u : ℍ, f_uhp u ∈ Set.range h := fun u ↦
        (h_half_strip (G u) (hG_bounds u).1 (hG_bounds u).2.1.le (hG_bounds u).2.2.le).2
      have hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f_uhp := by
        have hcm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f_uhp := by
          refine (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp ?_
          refine MDifferentiable.contMDiff fun u ↦ ?_
          have hslit : (u : ℂ) + 2 * I ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inr (hG_im_pos u).ne')
          have hG_diff : DifferentiableAt ℂ
              (fun z : ℂ ↦ (N : ℂ) + (a' : ℂ) * I +
                (((α'⁻¹ : ℝ) : ℂ) * Complex.log (z + 2 * I)))
              (u : ℂ) :=
            ((differentiableAt_const _).add ((differentiableAt_const _).mul
              ((Complex.differentiableAt_log hslit).comp (u : ℂ)
                ((differentiableAt_id).add (differentiableAt_const _)))))
          have hcoe : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ ↦ (w : ℂ)) u :=
            (UpperHalfPlane.contMDiff_coe.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable
              one_ne_zero u
          exact (mdifferentiableAt_iff_differentiableAt.mpr hG_diff).comp u hcoe
        exact fun u ↦ (hcm u).mdifferentiableAt (by simp)
      obtain ⟨g, hg_mdiff, hg_spec⟩ := pullback_holomorphicModel hM hf_mdiff hf_sub
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Real.log 3 / α')
      have hk₀_exp : 2 < Real.exp (α' * (k₀ : ℝ)) := by
        have hlt : Real.log 3 < α' * (k₀ : ℝ) := by
          have := (div_lt_iff₀ hα').mp hk₀
          linarith
        have h3 : (3 : ℝ) < Real.exp (α' * (k₀ : ℝ)) := by
          simpa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using Real.exp_lt_exp.mpr hlt
        linarith
      let u : ℕ → ℍ := fun k ↦
        ⟨I * ((Real.exp (α' * ((k₀ + k : ℕ) : ℝ)) - 2 : ℝ) : ℂ), by
          simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im]
          have hmono : Real.exp (α' * (k₀ : ℝ)) ≤ Real.exp (α' * ((k₀ + k : ℕ) : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by exact_mod_cast Nat.le_add_right k₀ k) hα'.le)
          linarith⟩
      have hGu : ∀ k : ℕ, G (u k) = G (u 0) + (k : ℂ) := fun k ↦ by
        have harg : ∀ m : ℕ,
            Complex.log ((u m : ℂ) + 2 * I) =
              ((α' * ((k₀ + m : ℕ) : ℝ) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I := by
          intro m
          have heq : (u m : ℂ) + 2 * I =
              Complex.exp (((α' * ((k₀ + m : ℕ) : ℝ) : ℝ) : ℂ) +
                ((Real.pi / 2 : ℝ) : ℂ) * I) := by
            have h1 : (u m : ℂ) + 2 * I =
                I * ((Real.exp (α' * ((k₀ + m : ℕ) : ℝ)) : ℝ) : ℂ) := by
              change I * ((Real.exp (α' * ((k₀ + m : ℕ) : ℝ)) - 2 : ℝ) : ℂ) + 2 * I = _
              push_cast; ring
            rw [h1, Complex.exp_add, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two,
              Real.sin_pi_div_two, Complex.ofReal_exp]
            simp [mul_comm]
          rw [heq]
          refine Complex.log_exp ?_ ?_ <;>
            · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
                zero_add]
              linarith [Real.pi_pos]
        dsimp only [G]
        rw [harg k, harg 0]
        have hα'_ne : (α' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα'.ne'
        push_cast
        field_simp [hα'_ne]
        ring
      let p₀ : unitDisc := g (u 0)
      have hgu : ∀ k : ℕ, g (u k) = φ^[k] p₀ := fun k ↦ hM.injective_h <| by
        have h1 : (h (g (u k)) : ℂ) = G (u k) := congrArg Subtype.val (hg_spec (u k))
        have h0 : (h p₀ : ℂ) = G (u 0) := congrArg Subtype.val (hg_spec (u 0))
        apply Subtype.ext
        rw [hM.intertwine_iterate k p₀, horizStripShift_iterate, Complex.ofReal_one, mul_one]
        rw [h1, h0, hGu k]
      have hupper_n : ∀ k : ℕ, 1 ≤ k →
          (2 * TauCeti.hyperbolicDist ((φ^[k] p₀ : unitDisc) : ℂ) (p₀ : ℂ)) / (k : ℝ) ≤
            (α' * ((k₀ + k : ℕ) : ℝ) - Real.log (Real.exp (α' * (k₀ : ℝ)) - 2)) / (k : ℝ) := by
        intro k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hsp := uhp_to_unitDisc_dist_le hg_mdiff (u k) (u 0)
        rw [hgu k] at hsp
        have hdist_u : dist (u k) (u 0) =
            Real.log (Real.exp (α' * ((k₀ + k : ℕ) : ℝ)) - 2) -
              Real.log (Real.exp (α' * (k₀ : ℝ)) - 2) := by
          have hre_eq : (u k : ℂ).re = (u 0 : ℂ).re := by
            change (I * ((Real.exp (α' * ((k₀ + k : ℕ) : ℝ)) - 2 : ℝ) : ℂ)).re =
              (I * ((Real.exp (α' * ((k₀ + 0 : ℕ) : ℝ)) - 2 : ℝ) : ℂ)).re
            simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im,
              mul_zero, sub_zero]
          rw [UpperHalfPlane.dist_of_re_eq hre_eq]
          have himk : (u k).im = Real.exp (α' * ((k₀ + k : ℕ) : ℝ)) - 2 := by
            change (I * ((Real.exp (α' * ((k₀ + k : ℕ) : ℝ)) - 2 : ℝ) : ℂ)).im = _
            simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
              zero_add, Complex.ofReal_re]
          have him0 : (u 0).im = Real.exp (α' * (k₀ : ℝ)) - 2 := by
            change (I * ((Real.exp (α' * ((k₀ + 0 : ℕ) : ℝ)) - 2 : ℝ) : ℂ)).im = _
            simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
              zero_add, Complex.ofReal_re, Nat.add_zero]
          rw [himk, him0, Real.dist_eq, abs_of_nonneg]
          refine sub_nonneg.mpr (Real.log_le_log (by linarith) ?_)
          linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (by exact_mod_cast Nat.le_add_right k₀ k : (k₀ : ℝ) ≤ ((k₀ + k : ℕ) : ℝ)) hα'.le)]
        have hlog_le : Real.log (Real.exp (α' * ((k₀ + k : ℕ) : ℝ)) - 2) ≤
            α' * ((k₀ + k : ℕ) : ℝ) := by
          have hmono : Real.exp (α' * (k₀ : ℝ)) ≤ Real.exp (α' * ((k₀ + k : ℕ) : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by exact_mod_cast Nat.le_add_right k₀ k) hα'.le)
          calc Real.log (Real.exp (α' * ((k₀ + k : ℕ) : ℝ)) - 2)
              ≤ Real.log (Real.exp (α' * ((k₀ + k : ℕ) : ℝ))) :=
                Real.log_le_log (by linarith) (by linarith)
            _ = α' * ((k₀ + k : ℕ) : ℝ) := Real.log_exp _
        exact div_le_div_of_nonneg_right (hsp.trans (by rw [hdist_u]; linarith)) hk_pos.le
      have hlim_rhs : Tendsto (fun k : ℕ ↦
          (α' * ((k₀ + k : ℕ) : ℝ) - Real.log (Real.exp (α' * (k₀ : ℝ)) - 2)) / (k : ℝ))
          atTop (𝓝 α') := by
        have heq : (fun k : ℕ ↦
            (α' * ((k₀ + k : ℕ) : ℝ) - Real.log (Real.exp (α' * (k₀ : ℝ)) - 2)) / (k : ℝ)) =ᶠ[
              atTop] fun k : ℕ ↦ α' +
                (α' * (k₀ : ℝ) - Real.log (Real.exp (α' * (k₀ : ℝ)) - 2)) / (k : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
          push_cast
          field_simp [hk0]
          ring
        refine Tendsto.congr' heq.symm ?_
        have hadd := (tendsto_const_nhds (x := α')).add
          ((tendsto_const_nhds (x := α' * (k₀ : ℝ) -
            Real.log (Real.exp (α' * (k₀ : ℝ)) - 2))).div_atTop tendsto_natCast_atTop_atTop)
        simpa using hadd
      have hle_a' : -Real.log (HolSelfMap.multiplier φ.toHolMap).re ≤ α' :=
        le_of_tendsto_of_tendsto (HolSelfMap.tendsto_hyperbolicDist_iterate_div hφ p₀) hlim_rhs
          ((eventually_ge_atTop 1).mono fun k hk ↦ hupper_n k hk)
      simpa [α', a', b', sub_sub_eq_add_sub, two_mul] using hle_a'.trans_eq <| by
        ring
    have hcont : ContinuousWithinAt (fun δ : ℝ ↦ Real.pi / (b - a - 2 * δ)) (Ioi 0) 0 :=
      (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by simpa using hba.ne')).continuousWithinAt
    have htend : Tendsto (fun δ : ℝ ↦ Real.pi / (b - a - 2 * δ)) (𝓝[>] 0) (𝓝 α₀) := by
      simpa [α₀] using hcont.tendsto
    have hgt_all : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        -Real.log (HolSelfMap.multiplier φ.toHolMap).re ≤ Real.pi / (b - a - 2 * δ) := by
      have hlt_ba : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (b - a) / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hlt_ba] with δ hδ hδ2
      exact hgap δ hδ (by linarith)
    exact (ge_of_tendsto htend hgt_all).trans (by linarith [hε])
  have heq : -Real.log (HolSelfMap.multiplier φ.toHolMap).re = Real.pi / (b - a) :=
    le_antisymm hhigh_bound hlow_bound
  have hlog_neg : Real.log (HolSelfMap.multiplier φ.toHolMap).re < 0 := Real.log_neg hre0 hre_lt1
  have hab_log : b - a = Real.pi / |Real.log (HolSelfMap.multiplier φ.toHolMap).re| := by
    rw [abs_of_neg hlog_neg, heq, div_div_eq_mul_div, mul_comm,
      mul_div_cancel_right₀ _ Real.pi_pos.ne']
  exact ⟨hhyp, hab_log⟩

end HyperbolicConverse

end Papers.arxiv_2311_04134

end
