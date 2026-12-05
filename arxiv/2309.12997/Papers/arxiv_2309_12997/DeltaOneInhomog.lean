module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12997.DeltaOneGaussian

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Variance-Matched Inhomogeneous `Δ₁` Diagonal Reduction

This module establishes the `Δ₁` two-component diagonal reduction
`((G_W)_{ii} - I_i) / K_{in}(σ) → 0` as `σ → 0⁺` for variance-matched inhomogeneous 1D Gaussian
mixture models (`arXiv:2309.12997v1`, Theorem 3 / Section 3.1).

## Main declarations

- `Papers.arxiv_2309_12997.tendsto_gmmWassersteinMatrix_inhomog_diag_sub`: proves
  `((G_W)_{ii} - I_i) / inhomogScalingFactor d σ → 0` under `IsInhomogeneousMatched μ s d`.

## Source correspondence

- `Scaling.tex` (`arXiv:2309.12997v1`):
  - `\label{thm:inW-limit}` diagonal `Δ₁` reduction (L517–554):
    `tendsto_gmmWassersteinMatrix_inhomog_diag_sub`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

private lemma inhomog_S2_inv_le {p₀ p₁ p₂ a b s₁ s₂ d σ x : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ : 0 < σ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hp₀₁ : p₀ ≤ p₁) (hp₀₂ : p₀ ≤ p₂) (hba : b - a = (s₁ + s₂) * d) (hx : x ∈ Set.Icc a b) :
    (p₁ * gaussianCompPDF a (s₁ * σ) x + p₂ * gaussianCompPDF b (s₂ * σ) x)⁻¹ ≤
      (Real.sqrt (2 * Real.pi) * max s₁ s₂ * σ / p₀) * Real.exp (d ^ 2 / (2 * σ ^ 2)) := by
  have hmin : x - a ≤ s₁ * d ∨ b - x ≤ s₂ * d := by by_contra! h; linarith
  refine (inv_twoComp_gaussian_le (c := d ^ 2 / (2 * σ ^ 2)) hp₀ hp₁ hp₂
    (mul_pos hs₁ hσ) (mul_pos hs₂ hσ) (hmin.imp
      (fun hl ↦ ⟨hp₀₁, by
        have h1 : (x - a) ^ 2 ≤ (s₁ * d) ^ 2 := by nlinarith [hx.1]
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq
          (by field_simp [hs₁.ne', hσ.ne'])⟩)
      (fun hr ↦ ⟨hp₀₂, by
        have h1 : (x - b) ^ 2 ≤ (s₂ * d) ^ 2 := by nlinarith [hx.2]
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq
          (by field_simp [hs₂.ne', hσ.ne'])⟩))).trans_eq ?_
  rw [← max_mul_of_nonneg _ _ hσ.le]; ring

private lemma inhomog_gmmPDF_le_on_Icc {n : ℕ} {p μ s : Fin (n + 1) → ℝ} {d σ : ℝ}
    (hm : IsInhomogeneousMatched μ s d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k)
    (hσ : 0 < σ) (i : Fin n) {x : ℝ} (hx : x ∈ Set.Icc (μ i.castSucc) (μ i.succ)) :
    let smin := Finset.univ.inf' Finset.univ_nonempty s
    let smax := Finset.univ.sup' Finset.univ_nonempty s
    let η := smin / smax
    let α := ((1 + η) ^ 2 - 1) * d ^ 2 / 2
    let p0 := min (p i.castSucc) (p i.succ)
    let CM := (∑ k, p k) * smax / (p0 * smin)
    gmmPDF p μ (fun k ↦ s k * σ) x ≤ (1 + CM * Real.exp (-α / σ ^ 2)) *
      (p i.castSucc * gaussianCompPDF (μ i.castSucc) (s i.castSucc * σ) x +
        p i.succ * gaussianCompPDF (μ i.succ) (s i.succ * σ) x) := by
  intro smin smax η α p0 CM
  have hsm := hm.strictMono hs hd
  have hs₁ : 0 < s i.castSucc := hs i.castSucc
  have hs₂ : 0 < s i.succ := hs i.succ
  have hsmin : 0 < smin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hs k
  have hsmax : 0 < smax := (hs 0).trans_le (Finset.le_sup' s (Finset.mem_univ 0))
  have hp0 : 0 < p0 := lt_min (hp i.castSucc) (hp i.succ)
  have hη : 0 < η := div_pos hsmin hsmax
  set S2 := p i.castSucc * gaussianCompPDF (μ i.castSucc) (s i.castSucc * σ) x +
    p i.succ * gaussianCompPDF (μ i.succ) (s i.succ * σ) x
  have hS2_pos : 0 < S2 := add_pos (mul_pos (hp _) (gaussianCompPDF_pos (mul_pos hs₁ hσ) x))
    (mul_pos (hp _) (gaussianCompPDF_pos (mul_pos hs₂ hσ) x))
  have hS2_ge : (p0 / (Real.sqrt (2 * Real.pi) * smax * σ)) * Real.exp (-d ^ 2 / (2 * σ ^ 2)) ≤
      S2 := by
    have hinv := inhomog_S2_inv_le hp0 (hp i.castSucc) (hp i.succ) hσ hs₁ hs₂ (min_le_left _ _)
      (min_le_right _ _) (hm.sub_eq hs i) hx
    have h1 := inv_anti₀ (inv_pos.mpr hS2_pos) hinv
    rw [inv_inv] at h1
    have hms : max (s i.castSucc) (s i.succ) ≤ smax :=
      max_le (Finset.le_sup' s (Finset.mem_univ _)) (Finset.le_sup' s (Finset.mem_univ _))
    calc (p0 / (Real.sqrt (2 * Real.pi) * smax * σ)) * Real.exp (-d ^ 2 / (2 * σ ^ 2))
        ≤ (p0 / (Real.sqrt (2 * Real.pi) * max (s i.castSucc) (s i.succ) * σ)) *
            Real.exp (-d ^ 2 / (2 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hp0.le (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hms (by positivity)) hσ.le))
            (Real.exp_pos _).le
      _ = ((Real.sqrt (2 * Real.pi) * max (s i.castSucc) (s i.succ) * σ / p0) *
            Real.exp (d ^ 2 / (2 * σ ^ 2)))⁻¹ := by
          rw [mul_inv, inv_div, ← Real.exp_neg, neg_div]
      _ ≤ S2 := h1
  have hterm : ∀ k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
      p k * gaussianCompPDF (μ k) (s k * σ) x ≤
        p k * ((smax / (p0 * smin)) * Real.exp (-α / σ ^ 2) * S2) := by
    intro k hk
    have htri := mem_sdiff_pair_lt_or_gt hk
    have hs_eta : s k * η ≤ smin := by
      dsimp only [η]; rw [← mul_div_assoc, div_le_iff₀ hsmax]
      exact (mul_le_mul_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ k)) hsmin.le).trans_eq
        (mul_comm _ _)
    have hdist : (1 + η) * s k * d ≤ |x - μ k| := by
      rcases htri with hlt | hgt
      · let j₀ : Fin n := ⟨k.val, Nat.lt_trans (Fin.lt_def.mp hlt) i.isLt⟩
        have hj₀_cs : j₀.castSucc = k := Fin.ext rfl
        have hj₀_le : μ j₀.succ ≤ μ i.castSucc := hsm.monotone (by
          rw [Fin.le_iff_val_le_val, Fin.val_succ]; exact Fin.lt_def.mp hlt)
        have hgap0 := hm.sub_eq hs j₀
        rw [hj₀_cs] at hgap0
        have hsj : smin ≤ s j₀.succ := Finset.inf'_le s (Finset.mem_univ _)
        rw [abs_of_nonneg (by linarith [hx.1, hsm hlt])]
        nlinarith [hx.1]
      · have hgt_val := Fin.lt_def.mp hgt
        rw [Fin.val_succ] at hgt_val
        let j₁ : Fin n := ⟨k.val - 1, by omega⟩
        have hj₁_s : j₁.succ = k := Fin.ext (by dsimp [j₁]; omega)
        have hj₁_ge : μ i.succ ≤ μ j₁.castSucc := hsm.monotone (by
          rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; dsimp [j₁]; omega)
        have hgap1 := hm.sub_eq hs j₁
        rw [hj₁_s] at hgap1
        have hsj : smin ≤ s j₁.castSucc := Finset.inf'_le s (Finset.mem_univ _)
        rw [show x - μ k = -(μ k - x) by ring, abs_neg,
          abs_of_nonneg (by linarith [hx.2, hsm hgt])]
        nlinarith [hx.2]
    refine mul_le_mul_of_nonneg_left ?_ (hp k).le
    have hsq : ((1 + η) * s k * d) ^ 2 ≤ (x - μ k) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (by linarith) (hs k).le) hd.le) hdist 2
    have hsk_min : smin ≤ s k := Finset.inf'_le s (Finset.mem_univ k)
    have hpdf_le : gaussianCompPDF (μ k) (s k * σ) x ≤
        (Real.sqrt (2 * Real.pi) * smin * σ)⁻¹ * Real.exp (-(1 + η) ^ 2 * d ^ 2 / (2 * σ ^ 2)) := by
      rw [gaussianCompPDF_eq (mul_pos (hs k) hσ)]
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
      · exact inv_anti₀ (by positivity)
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsk_min hσ.le)
            (Real.sqrt_nonneg _)).trans_eq' (by ring))
      · have h1 := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * (s k * σ) ^ 2)
        have h2 : ((1 + η) * s k * d) ^ 2 / (2 * (s k * σ) ^ 2) =
            (1 + η) ^ 2 * d ^ 2 / (2 * σ ^ 2) := by field_simp [(hs k).ne', hσ.ne']
        rw [h2] at h1
        rw [show -(x - μ k) ^ 2 / (2 * (s k * σ) ^ 2) = -((x - μ k) ^ 2 / (2 * (s k * σ) ^ 2))
            by ring,
          show -(1 + η) ^ 2 * d ^ 2 / (2 * σ ^ 2) = -((1 + η) ^ 2 * d ^ 2 / (2 * σ ^ 2)) by ring]
        exact neg_le_neg h1
    have hsplit_exp : Real.exp (-(1 + η) ^ 2 * d ^ 2 / (2 * σ ^ 2)) =
        Real.exp (-α / σ ^ 2) * Real.exp (-d ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
    calc gaussianCompPDF (μ k) (s k * σ) x
        ≤ (smax / (p0 * smin)) * Real.exp (-α / σ ^ 2) *
            ((p0 / (Real.sqrt (2 * Real.pi) * smax * σ)) * Real.exp (-d ^ 2 / (2 * σ ^ 2))) := by
          refine hpdf_le.trans_eq ?_; rw [hsplit_exp]
          have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hp0.ne', hsmin.ne', hsmax.ne', hσ.ne']
      _ ≤ (smax / (p0 * smin)) * Real.exp (-α / σ ^ 2) * S2 :=
          mul_le_mul_of_nonneg_left hS2_ge (by positivity)
  rw [gmmPDF_apply, univ_sum_eq_pair_add_sdiff (fun k ↦ p k * gaussianCompPDF (μ k) (s k * σ) x) i]
  have hrest : (∑ k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
        p k * gaussianCompPDF (μ k) (s k * σ) x) ≤ CM * Real.exp (-α / σ ^ 2) * S2 :=
    ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun k ↦ (hp k).le)
        (mul_nonneg (by positivity) hS2_pos.le)).trans_eq (by dsimp only [CM]; ring))
  change S2 + _ ≤ (1 + CM * Real.exp (-α / σ ^ 2)) * S2; linarith

private lemma inhomog_combine_bounds {G I CM CI Cstrip Ctail Sstrip c α d σ : ℝ}
    (hd : 0 < d) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc_le1 : c ≤ d ^ 2 / 8) (hc_le2 : c ≤ α) (hc_le3 : c ≤ 3 * d ^ 2 / 8)
    (hCM_nn : 0 ≤ CM) (hCstrip_nn : 0 ≤ Cstrip) (hCtail_nn : 0 ≤ Ctail)
    (hI_nn : 0 ≤ I) (hI_le : I ≤ CI * σ * Real.exp (d ^ 2 / (2 * σ ^ 2)))
    (hS_le : Sstrip ≤ Cstrip * σ * Real.exp (d ^ 2 / (8 * σ ^ 2)))
    (habs : |G - I| ≤
      Ctail * σ ^ 2 + (CM * Real.exp (-α / σ ^ 2) + 2 * Real.exp (-(d ^ 2 / 8) / σ ^ 2)) * I +
        Sstrip) :
    |(G - I) / inhomogScalingFactor d σ| ≤
      ((Ctail + (CM + 2) * CI + Cstrip) * d / Real.sqrt (2 * Real.pi)) *
        ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) := by
  have hK_pos : 0 < inhomogScalingFactor d σ := inhomogScalingFactor_pos hd hσ
  have hσ_mul : ∀ x : ℝ, x * σ = x * (σ⁻¹ ^ 2 * σ ^ 3) := fun x ↦ by
    congr 1; field_simp [hσ.ne']
  have hpow_nn : 0 ≤ σ⁻¹ ^ 2 * σ ^ 3 := by positivity
  have ht1 : Ctail * σ ^ 2 ≤
      Ctail * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) * (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) := by
    have hK : 1 ≤ Real.exp (-c / σ ^ 2) * Real.exp (d ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hrew : -c / σ ^ 2 + d ^ 2 / (2 * σ ^ 2) = (d ^ 2 - 2 * c) / (2 * σ ^ 2) := by
        field_simp [hσ.ne']; ring
      rw [hrew]
      exact div_nonneg (by linarith [sq_nonneg d]) (by positivity)
    have hpow : Ctail * σ ^ 2 = Ctail * σ * (σ⁻¹ ^ 2 * σ ^ 3) := by field_simp [hσ.ne']
    calc Ctail * σ ^ 2 = Ctail * σ * (σ⁻¹ ^ 2 * σ ^ 3) := hpow
      _ ≤ Ctail * 1 * (σ⁻¹ ^ 2 * σ ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ1.le hCtail_nn) hpow_nn
      _ ≤ Ctail * (Real.exp (-c / σ ^ 2) * Real.exp (d ^ 2 / (2 * σ ^ 2))) *
            (σ⁻¹ ^ 2 * σ ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hCtail_nn) hpow_nn
      _ = Ctail * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) *
            (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) := by ring
  have ht2 : (CM * Real.exp (-α / σ ^ 2) + 2 * Real.exp (-(d ^ 2 / 8) / σ ^ 2)) * I ≤
      (CM + 2) * CI * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) *
        (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) := by
    have he1 : Real.exp (-α / σ ^ 2) ≤ Real.exp (-c / σ ^ 2) := Real.exp_le_exp.mpr (by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hc_le2 (by positivity))
    have he2 : Real.exp (-(d ^ 2 / 8) / σ ^ 2) ≤ Real.exp (-c / σ ^ 2) := Real.exp_le_exp.mpr (by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hc_le1 (by positivity))
    have hsum_e : CM * Real.exp (-α / σ ^ 2) + 2 * Real.exp (-(d ^ 2 / 8) / σ ^ 2) ≤
        (CM + 2) * Real.exp (-c / σ ^ 2) :=
      (add_le_add (mul_le_mul_of_nonneg_left he1 hCM_nn)
        (mul_le_mul_of_nonneg_left he2 zero_le_two)).trans_eq (by ring)
    calc (CM * Real.exp (-α / σ ^ 2) + 2 * Real.exp (-(d ^ 2 / 8) / σ ^ 2)) * I
        ≤ ((CM + 2) * Real.exp (-c / σ ^ 2)) * (CI * σ * Real.exp (d ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul hsum_e hI_le hI_nn (mul_nonneg (add_nonneg hCM_nn zero_le_two)
            (Real.exp_pos _).le)
      _ = ((CM + 2) * Real.exp (-c / σ ^ 2) * Real.exp (d ^ 2 / (2 * σ ^ 2)) * CI) * σ := by ring
      _ = ((CM + 2) * Real.exp (-c / σ ^ 2) * Real.exp (d ^ 2 / (2 * σ ^ 2)) * CI) *
            (σ⁻¹ ^ 2 * σ ^ 3) := hσ_mul _
      _ = (CM + 2) * CI * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) *
            (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) := by ring
  have ht3 : Sstrip ≤
      Cstrip * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) * (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) := by
    have hexp : Real.exp (d ^ 2 / (8 * σ ^ 2)) ≤
        Real.exp (-c / σ ^ 2) * Real.exp (d ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hrew : -c / σ ^ 2 + d ^ 2 / (2 * σ ^ 2) = (4 * d ^ 2 - 8 * c) / (8 * σ ^ 2) := by
        field_simp [hσ.ne']; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc Sstrip ≤ Cstrip * σ * (Real.exp (-c / σ ^ 2) * Real.exp (d ^ 2 / (2 * σ ^ 2))) :=
          hS_le.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hCstrip_nn hσ.le))
      _ = (Cstrip * (Real.exp (-c / σ ^ 2) * Real.exp (d ^ 2 / (2 * σ ^ 2)))) * σ := by ring
      _ = (Cstrip * (Real.exp (-c / σ ^ 2) * Real.exp (d ^ 2 / (2 * σ ^ 2)))) *
            (σ⁻¹ ^ 2 * σ ^ 3) := hσ_mul _
      _ = Cstrip * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) *
            (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) := by ring
  rw [abs_div, abs_of_pos hK_pos, div_le_iff₀ hK_pos]
  calc |G - I|
      ≤ Ctail * σ ^ 2 +
          (CM * Real.exp (-α / σ ^ 2) + 2 * Real.exp (-(d ^ 2 / 8) / σ ^ 2)) * I + Sstrip := habs
    _ ≤ Ctail * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) * (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) +
          (CM + 2) * CI * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) *
            (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) +
          Cstrip * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) *
            (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) := add_le_add (add_le_add ht1 ht2) ht3
    _ = (Ctail + (CM + 2) * CI + Cstrip) * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) *
          (σ ^ 3 * Real.exp (d ^ 2 / (2 * σ ^ 2))) := by ring
    _ = ((Ctail + (CM + 2) * CI + Cstrip) * d / Real.sqrt (2 * Real.pi)) *
          ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) * inhomogScalingFactor d σ := by
        rw [inhomogScalingFactor_apply, show (d / σ) ^ 2 / 2 = d ^ 2 / (2 * σ ^ 2) by ring]
        have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hd.ne', hσ.ne']

private lemma inhomog_diag_abs_sub_le {n : ℕ} {p μ s : Fin (n + 1) → ℝ} {d σ : ℝ}
    (hm : IsInhomogeneousMatched μ s d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k)
    (i : Fin n) (hσ : 0 < σ) (hσ1 : σ < 1) (hε₂ : 2 * Real.exp (-(d ^ 2 / 8) / σ ^ 2) ≤ 1) :
    let smin := Finset.univ.inf' Finset.univ_nonempty s
    let smax := Finset.univ.sup' Finset.univ_nonempty s
    let η := smin / smax
    let α := ((1 + η) ^ 2 - 1) * d ^ 2 / 2
    let p0 := min (p i.castSucc) (p i.succ)
    let c := min (min (d ^ 2 / 8) α) (3 * d ^ 2 / 8)
    let CM := (∑ k, p k) * smax / (p0 * smin)
    let CI := (s i.castSucc + s i.succ) * d * Real.sqrt (2 * Real.pi) *
      max (s i.castSucc) (s i.succ) / p0
    let Cstrip := (d / 2) * Real.sqrt (2 * Real.pi) * smax *
      (s i.castSucc / p i.castSucc + s i.succ / p i.succ)
    let Ctail := gaussianTailDensityConst ^ 2 *
      ((s i.castSucc) ^ 2 / (2 * p i.castSucc) + (s i.succ) ^ 2 / (2 * p i.succ))
    |(gmmWassersteinMatrix p μ (fun k ↦ s k * σ) i i -
        gmmTwoCompIntegral p μ (fun k ↦ s k * σ) i) / inhomogScalingFactor d σ| ≤
      ((Ctail + (CM + 2) * CI + Cstrip) * d / Real.sqrt (2 * Real.pi)) *
        ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) := by
  intro smin smax η α p0 c CM CI Cstrip Ctail
  have hsm := hm.strictMono hs hd
  set a := μ i.castSucc; set b := μ i.succ
  set s₁ := s i.castSucc; set s₂ := s i.succ
  have hs₁ : 0 < s₁ := hs i.castSucc; have hs₂ : 0 < s₂ := hs i.succ
  have hba : b - a = (s₁ + s₂) * d := hm.sub_eq hs i
  have hsmin : 0 < smin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hs k
  have hsmax : 0 < smax := (hs 0).trans_le (Finset.le_sup' s (Finset.mem_univ 0))
  have hp0 : 0 < p0 := lt_min (hp i.castSucc) (hp i.succ)
  have hη : 0 < η := div_pos hsmin hsmax
  have hα : 0 < α := by dsimp only [α]; nlinarith [sq_pos_of_pos hd, sq_pos_of_pos hη]
  have hCM_nn : 0 ≤ CM := div_nonneg (mul_nonneg (Finset.sum_nonneg fun k _ ↦ (hp k).le)
    hsmax.le) (mul_pos hp0 hsmin).le
  have hCI_nn : 0 ≤ CI := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_pos hs₁ hs₂).le
    hd.le) (Real.sqrt_nonneg _)) (le_max_of_le_left hs₁.le)) hp0.le
  have hCstrip_nn : 0 ≤ Cstrip := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Real.sqrt_nonneg _)) hsmax.le) (add_nonneg (div_nonneg hs₁.le (hp _).le)
    (div_nonneg hs₂.le (hp _).le))
  have hCtail_nn : 0 ≤ Ctail := mul_nonneg (sq_nonneg _) (add_nonneg
    (div_nonneg (sq_nonneg _) (mul_pos zero_lt_two (hp _)).le)
    (div_nonneg (sq_nonneg _) (mul_pos zero_lt_two (hp _)).le))
  let σv : Fin (n + 1) → ℝ := fun k ↦ s k * σ
  have hσv : ∀ k, 0 < σv k := fun k ↦ mul_pos (hs k) hσ
  let S2 : ℝ → ℝ := fun x ↦
    p i.castSucc * gaussianCompPDF a (σv i.castSucc) x + p i.succ * gaussianCompPDF b (σv i.succ) x
  have hS2_pos : ∀ x, 0 < S2 x := fun x ↦
    add_pos (mul_pos (hp i.castSucc) (gaussianCompPDF_pos (hσv i.castSucc) x))
      (mul_pos (hp i.succ) (gaussianCompPDF_pos (hσv i.succ) x))
  have hS2_cont : Continuous (fun x ↦ (S2 x)⁻¹) :=
    (((continuous_gaussianCompPDF_of_pos (hσv i.castSucc)).const_mul _).add
      ((continuous_gaussianCompPDF_of_pos (hσv i.succ)).const_mul _)).inv₀
      fun x ↦ (hS2_pos x).ne'
  have hI_nn : 0 ≤ gmmTwoCompIntegral p μ σv i := by
    rw [gmmTwoCompIntegral_apply]
    exact intervalIntegral.integral_nonneg (hsm i.castSucc_lt_succ).le fun x _ ↦
      (inv_pos.mpr (hS2_pos x)).le
  have hI_le : gmmTwoCompIntegral p μ σv i ≤ CI * σ * Real.exp (d ^ 2 / (2 * σ ^ 2)) := by
    rw [gmmTwoCompIntegral_apply]
    refine (intervalIntegral.integral_mono_on (hsm i.castSucc_lt_succ).le
      (hS2_cont.intervalIntegrable _ _) intervalIntegrable_const fun x hx ↦
        inhomog_S2_inv_le hp0 (hp i.castSucc) (hp i.succ) hσ hs₁ hs₂ (min_le_left _ _)
          (min_le_right _ _) hba hx).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hba]; dsimp only [CI]; ring
  set ε₁ := CM * Real.exp (-α / σ ^ 2)
  set ε₂ := 2 * Real.exp (-(d ^ 2 / 8) / σ ^ 2)
  have hε₁_nn : 0 ≤ ε₁ := mul_nonneg hCM_nn (Real.exp_pos _).le
  have hε₂_nn : 0 ≤ ε₂ := mul_nonneg zero_le_two (Real.exp_pos _).le
  have hnum : ∀ x ∈ Set.Icc (a + (s₁ / 2) * d) (b - (s₂ / 2) * d),
      1 - ε₂ ≤ (gmmThetaTangentCDF μ σv i x) ^ 2 := by
    intro x ⟨hx1, hx2⟩
    have hq_le : gaussianQ (d / (2 * σ)) ≤ ε₂ / 4 :=
      (gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity : 0 ≤ d / (2 * σ))).trans_eq
        (by dsimp only [ε₂]; rw [show -(d / (2 * σ)) ^ 2 / 2 = -(d ^ 2 / 8) / σ ^ 2 by ring]; ring)
    have ht1 : 1 - gaussianCompCDF a (σv i.castSucc) x ≤ ε₂ / 4 := by
      rw [gaussianCompCDF_eq_zero_one (hσv i.castSucc), ← gaussianQ_eq_one_sub_cdf]
      refine (antitone_gaussianQ ?_).trans hq_le
      dsimp only [σv]; change d / (2 * σ) ≤ (x - a) / (s₁ * σ)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have ht2 : gaussianCompCDF b (σv i.succ) x ≤ ε₂ / 4 := by
      rw [gaussianCompCDF_eq_zero_one (hσv i.succ),
        show (x - b) / σv i.succ = -((b - x) / σv i.succ) by ring,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← gaussianQ_eq_one_sub_cdf]
      refine (antitone_gaussianQ ?_).trans hq_le
      dsimp only [σv]; change d / (2 * σ) ≤ (b - x) / (s₂ * σ)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ε₂ / 2)
      (by linarith : 1 - ε₂ / 2 ≤ gaussianCompCDF a (σv i.castSucc) x -
        gaussianCompCDF b (σv i.succ) x) 2
    rw [gmmThetaTangentCDF_apply]; nlinarith
  have hlow := diag_ge_of_strip (F := gmmThetaTangentCDF μ σv i)
    (ρ := gmmPDF p μ σv) (S2 := S2) (a := a) (b := b)
    (δ₁ := (s₁ / 2) * d) (δ₂ := (s₂ / 2) * d)
    (B₁ := (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.castSucc) *
      Real.exp (d ^ 2 / (8 * σ ^ 2)))
    (B₂ := (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.succ) *
      Real.exp (d ^ 2 / (8 * σ ^ 2)))
    (M₁ := 1 + ε₁) (c := 1 - ε₂) (by positivity) (by positivity)
    (by rw [hba]; nlinarith) (add_pos_of_pos_of_nonneg zero_lt_one hε₁_nn) (sub_nonneg.mpr hε₂)
    (fun x ↦ gmmPDF_pos hp (fun k ↦ (hσv k).ne') x) hS2_pos hS2_cont
    (by simpa only [sq] using integrable_gmmWassersteinMatrix_entry hp hσv i i)
    (fun x ⟨hx1, hx2⟩ ↦ inv_twoComp_gaussian_le (hp i.castSucc) (hp i.castSucc) (hp i.succ)
      (hσv i.castSucc) (hσv i.succ) (Or.inl ⟨le_rfl, (div_le_div_of_nonneg_right
        (by nlinarith : (x - a) ^ 2 ≤ ((s₁ / 2) * d) ^ 2) (by positivity)).trans_eq
        (by rw [show σv i.castSucc = s₁ * σ from rfl]; field_simp [hs₁.ne', hσ.ne']; ring)⟩))
    (fun x ⟨hx1, hx2⟩ ↦ inv_twoComp_gaussian_le (hp i.succ) (hp i.castSucc) (hp i.succ)
      (hσv i.castSucc) (hσv i.succ) (Or.inr ⟨le_rfl, (div_le_div_of_nonneg_right
        (by nlinarith : (x - b) ^ 2 ≤ ((s₂ / 2) * d) ^ 2) (by positivity)).trans_eq
        (by rw [show σv i.succ = s₂ * σ from rfl]; field_simp [hs₂.ne', hσ.ne']; ring)⟩))
    (fun x hx ↦ inhomog_gmmPDF_le_on_Icc hm hd hp hs hσ i hx) hnum
  have hup : gmmWassersteinMatrix p μ σv i i ≤ gmmTwoCompIntegral p μ σv i + Ctail * σ ^ 2 :=
    (gmmWassersteinMatrix_diag_le hsm hp hσv i).trans_eq (by dsimp only [σv, Ctail]; ring)
  set Sstrip := (s₁ / 2) * d *
      ((Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.castSucc) *
        Real.exp (d ^ 2 / (8 * σ ^ 2))) +
    (s₂ / 2) * d *
      ((Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.succ) *
        Real.exp (d ^ 2 / (8 * σ ^ 2)))
  have hSstrip_nn : 0 ≤ Sstrip := add_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left
      (mul_pos hs₁ hσ).le)) (hp _).le) (Real.exp_pos _).le)) (mul_nonneg (by positivity)
    (mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left
      (mul_pos hs₁ hσ).le)) (hp _).le) (Real.exp_pos _).le))
  have hlow' : ((1 - ε₂) / (1 + ε₁)) * (gmmTwoCompIntegral p μ σv i - Sstrip) ≤
      gmmWassersteinMatrix p μ σv i i := by
    have heq : ((1 - ε₂) / (1 + ε₁)) * (gmmTwoCompIntegral p μ σv i - Sstrip) =
        (1 - ε₂) / (1 + ε₁) * ((∫ x in a..b, (S2 x)⁻¹) -
          (s₁ / 2) * d * (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.castSucc *
            Real.exp (d ^ 2 / (8 * σ ^ 2))) -
          (s₂ / 2) * d * (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.succ *
            Real.exp (d ^ 2 / (8 * σ ^ 2)))) := by
      rw [gmmTwoCompIntegral_apply]; dsimp only [Sstrip, a, b, σv]; ring
    refine heq.symm ▸ (by rw [gmmWassersteinMatrix_apply]; simpa only [sq] using hlow)
  have habs := abs_sub_le_of_bounds hup (mul_nonneg hCtail_nn (sq_nonneg _)) hI_nn hSstrip_nn
    hε₁_nn hε₂_nn hlow'
  have hS_le : Sstrip ≤ Cstrip * σ * Real.exp (d ^ 2 / (8 * σ ^ 2)) := by
    have hms : max (s₁ * σ) (s₂ * σ) ≤ smax * σ :=
      max_le (mul_le_mul_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ _)) hσ.le)
        (mul_le_mul_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ _)) hσ.le)
    have h1 : (s₁ / 2) * d * (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.castSucc) ≤
        (d / 2) * Real.sqrt (2 * Real.pi) * smax * (s₁ / p i.castSucc) * σ := by
      calc (s₁ / 2) * d * (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.castSucc)
          ≤ (s₁ / 2) * d * (Real.sqrt (2 * Real.pi) * (smax * σ) / p i.castSucc) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hms (by positivity)) (hp _).le) (by positivity)
        _ = _ := by ring
    have h2 : (s₂ / 2) * d * (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.succ) ≤
        (d / 2) * Real.sqrt (2 * Real.pi) * smax * (s₂ / p i.succ) * σ := by
      calc (s₂ / 2) * d * (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.succ)
          ≤ (s₂ / 2) * d * (Real.sqrt (2 * Real.pi) * (smax * σ) / p i.succ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hms (by positivity)) (hp _).le) (by positivity)
        _ = _ := by ring
    calc Sstrip
        = ((s₁ / 2) * d * (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.castSucc)) *
            Real.exp (d ^ 2 / (8 * σ ^ 2)) +
          ((s₂ / 2) * d * (Real.sqrt (2 * Real.pi) * max (s₁ * σ) (s₂ * σ) / p i.succ)) *
            Real.exp (d ^ 2 / (8 * σ ^ 2)) := by dsimp only [Sstrip]; ring
      _ ≤ ((d / 2) * Real.sqrt (2 * Real.pi) * smax * (s₁ / p i.castSucc) * σ) *
            Real.exp (d ^ 2 / (8 * σ ^ 2)) +
          ((d / 2) * Real.sqrt (2 * Real.pi) * smax * (s₂ / p i.succ) * σ) *
            Real.exp (d ^ 2 / (8 * σ ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      _ = Cstrip * σ * Real.exp (d ^ 2 / (8 * σ ^ 2)) := by dsimp only [Cstrip, s₁, s₂]; ring
  exact inhomog_combine_bounds hd hσ hσ1
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _)
    hCM_nn hCstrip_nn hCtail_nn hI_nn hI_le hS_le habs

/-- Variance-matched inhomogeneous `Δ₁` diagonal reduction (`thm:inW-limit`, Section 3.1):
`((G_W)_{ii} - I_i) / inhomogScalingFactor d σ → 0` as `σ → 0⁺`. -/
theorem tendsto_gmmWassersteinMatrix_inhomog_diag_sub {n : ℕ} {p μ s : Fin (n + 1) → ℝ}
    {d : ℝ} (hm : IsInhomogeneousMatched μ s d) (hd : 0 < d) (hp : ∀ k, 0 < p k)
    (hs : ∀ k, 0 < s k) (i : Fin n) :
    Tendsto (fun σ ↦ (gmmWassersteinMatrix p μ (fun k ↦ s k * σ) i i -
        gmmTwoCompIntegral p μ (fun k ↦ s k * σ) i) / inhomogScalingFactor d σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  set smin := Finset.univ.inf' Finset.univ_nonempty s
  set smax := Finset.univ.sup' Finset.univ_nonempty s
  set η := smin / smax
  set α := ((1 + η) ^ 2 - 1) * d ^ 2 / 2
  set p0 := min (p i.castSucc) (p i.succ)
  set c := min (min (d ^ 2 / 8) α) (3 * d ^ 2 / 8)
  set CM := (∑ k, p k) * smax / (p0 * smin)
  set CI := (s i.castSucc + s i.succ) * d * Real.sqrt (2 * Real.pi) *
    max (s i.castSucc) (s i.succ) / p0
  set Cstrip := (d / 2) * Real.sqrt (2 * Real.pi) * smax *
    (s i.castSucc / p i.castSucc + s i.succ / p i.succ)
  set Ctail := gaussianTailDensityConst ^ 2 *
    ((s i.castSucc) ^ 2 / (2 * p i.castSucc) + (s i.succ) ^ 2 / (2 * p i.succ))
  have hsmin : 0 < smin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hs k
  have hsmax : 0 < smax := (hs 0).trans_le (Finset.le_sup' s (Finset.mem_univ 0))
  have hη : 0 < η := div_pos hsmin hsmax
  have hα : 0 < α := by dsimp only [α]; nlinarith [sq_pos_of_pos hd, sq_pos_of_pos hη]
  have hc_pos : 0 < c := lt_min (lt_min (by positivity) hα) (by positivity)
  suffices hbig : (fun σ ↦ (gmmWassersteinMatrix p μ (fun k ↦ s k * σ) i i -
      gmmTwoCompIntegral p μ (fun k ↦ s k * σ) i) / inhomogScalingFactor d σ)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 1) by
    have hpow : Tendsto (fun σ : ℝ ↦ σ ^ 1) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h0 : Tendsto (fun σ : ℝ ↦ σ ^ 1) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) ^ 1)) :=
        ((continuous_pow 1 : Continuous (fun σ : ℝ ↦ σ ^ 1)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rwa [pow_one (0 : ℝ)] at h0
    exact hbig.trans_tendsto hpow
  have hev₂ : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 * Real.exp (-(d ^ 2 / 8) / σ ^ 2) ≤ 1 := by
    have hu : Tendsto (fun σ : ℝ ↦ (d ^ 2 / 8) / σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa only [div_eq_mul_inv, inv_pow, Function.comp_def] using
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
          (by positivity : 0 < d ^ 2 / 8)
    have h0 : Tendsto (fun σ : ℝ ↦ 2 * Real.exp (-(d ^ 2 / 8) / σ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa only [Function.comp_def, neg_div, mul_zero] using
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).const_mul 2
    exact (h0.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine isBigO_exp_sq hc_pos 2 1
    (C := (Ctail + (CM + 2) * CI + Cstrip) * d / Real.sqrt (2 * Real.pi)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev₂] with σ ⟨hσ, hσ1⟩ hε₂
  exact inhomog_diag_abs_sub_le hm hd hp hs i hσ hσ1 hε₂

end Papers.arxiv_2309_12997

end
