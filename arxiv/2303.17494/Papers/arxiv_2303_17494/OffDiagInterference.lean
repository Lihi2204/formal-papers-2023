module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v1), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2303_17494.OffDiagRelaxation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Off-Diagonal Counterexample and Destructive Interference (§5.4.2–§5.4.3)

Formalizes the off-diagonal counterexample (`Eqs. 1039, 1044`) and destructive-interference zero
integrals (`L1048`) of Etienne Granet, *"Wavelet representation of hardcore bosons"*,
`arXiv:2303.17494v1`, under standard Lean axioms (omitting the `%`-commented `U_t` remarks
L1059–L1156 of the source file):

1. Explicit `IsSmoothHydrodynamicLimit` witness
   `exists_smoothHydrodynamicLimit_offDiag_counterexample` showing `S` converges to
   `(1 + I) / (4π) ≠ 0`, refuting `Eqs. 1039, 1044`.
2. Single-passage profile `hydroOffDiagSinglePassage` and proof of zero integral
   `integral_hydroOffDiagSinglePassage_eq_zero` (`L1048`).
3. Full periodic integral `integral_hydroOffDiagLimit_period_eq_zero` on `[0, n / (2 t κ))`.

## Source correspondence (`main.tex`, `arXiv:2303.17494v1`)
* `\label{palphadelta}` (`Eqs. 1039, 1044`, `L1048`):
  `exists_smoothHydrodynamicLimit_offDiag_counterexample`, `hydroOffDiagSinglePassage`,
  `hydroOffDiagLimit_eq_singlePassage_of_lt`, `integral_hydroOffDiagSinglePassage_eq_zero`,
  `integral_hydroOffDiagLimit_period_eq_zero`.

## Formalization Notes
* `Eqs. 1031–1044`: `S` converges to `(1 + I)/(4π) ≠ 0` in the smooth hydrodynamic regime,
  refuting `S = o(1)` and the uncancelled `1 / (π i)` formula (`Eq. 1044`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2303_17494

/-! ### 1. Off-Diagonal `S ≠ o(1)` Counterexample (§5.4.2, Eqs. 1039 & 1044) -/

private lemma tsum_ite_pair_sub {f : ℤ → ℂ} (hf : Summable f) {a b : ℤ} (hab : a ≠ b) :
    (∑' m : ℤ, if m = a ∨ m = b then 0 else f m) = (∑' m : ℤ, f m) - f a - f b := by
  have hs' : Summable (fun m : ℤ ↦ if m = a ∨ m = b then (0 : ℂ) else f m) :=
    hf.norm.of_norm_bounded fun m ↦ by split_ifs <;> [simp; exact le_rfl]
  rw [← hs'.sum_add_tsum_compl (s := ({a, b} : Finset ℤ)), Finset.sum_eq_zero (fun _ _ ↦ by
    simp_all), zero_add, tsum_congr fun m : ↥(({a, b} : Finset ℤ) : Set ℤ)ᶜ ↦
      ite_eq_right (fun h ↦ absurd h (by simpa using m.2)),
    ← hf.sum_add_tsum_compl (s := ({a, b} : Finset ℤ)), Finset.sum_pair hab]; ring

/-- Explicit `IsSmoothHydrodynamicLimit` counterexample refuting `S = o(1)` (`Eq. 1039`) and
Granet's uncancelled `Eq. 1044` formula for `P_w^{hydro}(ᾱ; δ)` at `δ = 1`. -/
theorem exists_smoothHydrodynamicLimit_offDiag_counterexample :
    ∃ (L t : ℕ → ℝ) (n : ℕ → ℕ) (u : (j : ℕ) → WaveletMode (n j)) (b : (j : ℕ) → Fin (n j))
      (Λ : ℕ → ℝ),
      (∀ j, 0 < L j ∧ 2 ≤ n j ∧ 0 < t j ∧ boxSpacing (L j) (n j) ≤ Λ j ∧
        |modeMomentum (L j) (u j)| = Λ j) ∧
      IsSmoothHydrodynamicLimit Filter.atTop t (fun j ↦ boxSpacing (L j) (n j)) Λ ∧
      Filter.Tendsto (fun j ↦ boxSpacing (L j) (n j)) Filter.atTop (nhds 0) ∧
      (let S : ℕ → ℂ := fun j ↦
        ∑' m : ℤ, if m = (u j).freq ∨ m = (u j).freq - 1 then 0 else
          hydroGreen (L j) (t j) ⟨b j, m⟩ (u j) *
            starRingEnd ℂ (hydroGreen (L j) (t j) ⟨b j, m + 1⟩ (u j))
      Filter.Tendsto S Filter.atTop (nhds ((1 + Complex.I) / (4 * Real.pi))) ∧
        ((1 + Complex.I) / (4 * Real.pi) : ℂ) ≠ 0) ∧
      (Filter.Tendsto (fun j ↦ hydroOffDiagContent (L j) (t j) (u j) (b j) 1 (fun _ ↦ 1))
          Filter.atTop (nhds (-(1 + Complex.I) / (2 * Real.pi))) ∧
        (∀ j, (1 : ℂ) / (Real.pi * Complex.I) *
            ((tildeDelta (n j) (((b j).val + 1 : ℤ) - (boxIndex (u j) : ℤ) -
                ⌊2 * t j * boxSpacing (L j) (n j) * modeMomentum (L j) (u j) + 1 / 2⌋) -
              ((|2 * t j * boxSpacing (L j) (n j) * modeMomentum (L j) (u j) -
                ⌊2 * t j * boxSpacing (L j) (n j) * modeMomentum (L j) (u j) + 1 / 2⌋| : ℝ) : ℂ) *
                (tildeDelta (n j) (((b j).val + 1 : ℤ) - (boxIndex (u j) : ℤ) -
                  ⌊2 * t j * boxSpacing (L j) (n j) * modeMomentum (L j) (u j)⌋) +
                 tildeDelta (n j) (((b j).val + 1 : ℤ) - (boxIndex (u j) : ℤ) -
                  ⌊2 * t j * boxSpacing (L j) (n j) * modeMomentum (L j) (u j)⌋ - 1))) *
              (1 - Complex.exp (4 * Real.pi * Complex.I * t j * boxSpacing (L j) (n j) *
                (1 : ℤ) * modeMomentum (L j) (u j))) *
              (Real.sign (2 * t j * boxSpacing (L j) (n j) * modeMomentum (L j) (u j) -
                ⌊2 * t j * boxSpacing (L j) (n j) * modeMomentum (L j) (u j) + 1 / 2⌋) : ℂ)) =
            3 * (-1 - Complex.I) / (4 * Real.pi)) ∧
        (-(1 + Complex.I) / (2 * Real.pi) : ℂ) ≠ 3 * (-1 - Complex.I) / (4 * Real.pi)) := by
  let n : ℕ → ℕ := fun _ ↦ 4; let L : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2) ^ 3
  let u : (j : ℕ) → WaveletMode (n j) := fun j ↦ ⟨0, ((j + 2 : ℕ) : ℤ) ^ 3⟩
  let b : (j : ℕ) → Fin (n j) := fun _ ↦ 0; let Λ : ℕ → ℝ := fun _ ↦ 8 * Real.pi
  let t : ℕ → ℝ := fun j ↦ (8 * ((j : ℝ) + 2) + 1 / 4) * ((j : ℝ) + 2) ^ 3 / (64 * Real.pi)
  let κ0 := fun j ↦ boxSpacing (L j) (n j); let α0 := fun j ↦ modeMomentum (L j) (u j)
  let d0 := fun j ↦ ((b j).val + 1 : ℤ) - (boxIndex (u j) : ℤ)
  let y0 := fun j ↦ 2 * t j * κ0 j * α0 j
  have hpi := Real.pi_pos; have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have hI_div : (1 - Complex.I) / (2 * (Real.pi : ℂ) * Complex.I) =
      -(1 + Complex.I) / (2 * Real.pi) := by
    rw [div_eq_div_iff (by simp [hpiC]) (by simp [hpiC])]
    linear_combination (2 * Real.pi : ℂ) * Complex.I_sq
  have hκ : ∀ j, κ0 j = 4 / ((j : ℝ) + 2) ^ 3 := fun j ↦ by simp [κ0, L, n, boxSpacing_apply]
  have hα : ∀ j, α0 j = 8 * Real.pi := fun j ↦ by
    dsimp [α0, L, n, u]; rw [modeMomentum_apply, boxMomentum_apply]; push_cast; field_simp; ring
  have hy : ∀ j, y0 j = 8 * ((j : ℝ) + 2) + 1 / 4 := fun j ↦ by
    dsimp [y0]; rw [hκ j, hα j]; dsimp [t]; field_simp [hpi.ne']; ring
  have hfl : ∀ j, ⌊y0 j⌋ = 8 * ((j : ℤ) + 2) := fun j ↦ by
    rw [hy j, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
  have hflh : ∀ j, ⌊y0 j + 1 / 2⌋ = 8 * ((j : ℤ) + 2) := fun j ↦ by
    rw [hy j, Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
  have hd : ∀ j, d0 j = 0 := fun j ↦ by simp [d0, u, b, boxIndex_apply]
  have hres : ∀ j (k : ℤ), (1 / 4 : ℝ) ≤ |y0 j - k| := fun j k ↦ by
    rw [hy j]; rcases (by omega : k ≤ 8 * ((j : ℤ) + 2) ∨ 8 * ((j : ℤ) + 2) + 1 ≤ k) with hk | hk
    · have : (k : ℝ) ≤ 8 * ((j : ℝ) + 2) := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : 8 * ((j : ℝ) + 2) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonpos (by linarith)]; linarith
  have hadd2 := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
  have hp3 := (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hadd2
  have hκ_lim : Filter.Tendsto κ0 Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using ((tendsto_inv_atTop_zero.comp hp3).const_mul 4).congr fun j ↦ by
      dsimp [Function.comp_def]; rw [hκ j]; ring
  have htκ2 : Filter.Tendsto (fun j ↦ t j * κ0 j ^ 2) Filter.atTop (nhds 0) := by
    have hi := tendsto_inv_atTop_zero.comp hadd2
    simpa using ((((hi.pow 2).const_mul 8).add ((hi.pow 3).const_mul (4 : ℝ)⁻¹)).div_const
      (4 * Real.pi)).congr fun j ↦ by
      rw [hκ j]; dsimp [t, Function.comp_def]; have : ((j : ℝ) + 2) ≠ 0 := by positivity
      field_simp [this, hpi.ne']; ring
  have ht_atTop : Filter.Tendsto t Filter.atTop Filter.atTop := tendsto_atTop_mono (fun j ↦ by
    dsimp [t]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)) (by positivity))
    (hp3.const_mul_atTop (by positivity : 0 < 16 / (64 * Real.pi)))
  have hexp_val : ∀ j, Complex.exp (4 * Real.pi * Complex.I * t j * κ0 j * (1 : ℤ) * α0 j) =
      Complex.I := fun j ↦ by
    have h2 := congrArg (fun r : ℝ ↦ ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) (hy j)
    dsimp [y0] at h2; push_cast at h2
    rw [show 4 * Real.pi * Complex.I * t j * κ0 j * (1 : ℤ) * α0 j =
        (((8 * ((j : ℤ) + 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) +
          (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; linear_combination h2,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have htd : ∀ j, tildeDelta (n j) (d0 j - ⌊y0 j + 1 / 2⌋) = 1 ∧
      tildeDelta (n j) (d0 j - ⌊y0 j⌋) = 1 ∧ tildeDelta (n j) (d0 j - ⌊y0 j⌋ - 1) = 0 := fun j ↦ by
    rw [hd j, hflh j, hfl j]
    refine ⟨?_, ?_, tildeDelta_of_not_dvd (by dsimp [n]; omega)⟩ <;>
    · rw [show (0 : ℤ) - 8 * ((j : ℤ) + 2) = (n j : ℤ) * (-2 * ((j : ℤ) + 2)) by dsimp [n]; ring,
        tildeDelta_of_dvd (by dsimp [n]; omega),
        show -2 * ((j : ℤ) + 2) = 2 * (-((j : ℤ) + 2)) by ring, zpow_mul]; norm_num
  have hcontent_lim : Filter.Tendsto (fun j ↦
      hydroOffDiagContent (L j) (t j) (u j) (b j) 1 (fun _ ↦ 1))
      Filter.atTop (nhds (-(1 + Complex.I) / (2 * Real.pi))) := by
    have ht := tendsto_hydroOffDiagContent_sub_limit (l := Filter.atTop) (L := L) (t := t) (n := n)
      (u := u) (b := b) (w := fun _ _ ↦ (1 : ℂ)) (δ := 1) one_ne_zero
      (by norm_num : (0 : ℝ) < 1 / 4) (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ ↦ by dsimp [n]; omega) (Eventually.of_forall hres) htκ2
      (M := 1) (Eventually.of_forall fun _ _ ↦ by simp) (fun _ ↦ by simp)
    simpa only [zero_add] using (ht.add_const (-(1 + Complex.I) / (2 * Real.pi))).congr fun j ↦ by
      have hd1 : (n j : ℤ) ∣ 0 - 8 * ((j : ℤ) + 2) := ⟨-2 * ((j : ℤ) + 2), by dsimp [n]; ring⟩
      have hd2 : ¬ ((n j : ℤ) ∣ 0 - 8 * ((j : ℤ) + 2) - 1) := by dsimp [n]; omega
      rw [show ((b j).val + 1 : ℤ) - (boxIndex (u j) : ℤ) = d0 j from rfl,
        show boxSpacing (L j) (n j) = κ0 j from rfl, show modeMomentum (L j) (u j) = α0 j from rfl,
        hydroOffDiagLimit_apply, one_mul, hexp_val j, hd j, hfl j]
      simp only [hd1, ↓reduceIte, hd2, sub_zero, mul_one, Int.cast_one, hI_div]; ring
  have hprod_val : ∀ j, ((1 - Complex.exp (4 * Real.pi * Complex.I * t j * κ0 j *
        (1 : ℤ) * α0 j)) / (2 * Real.pi * Complex.I * (1 : ℤ))) *
      ((tildeDelta (n j) (d0 j - ⌊y0 j + 1 / 2⌋) - ((y0 j - ⌊y0 j + 1 / 2⌋ : ℝ) : ℂ) *
        discreteDeriv (n j) (d0 j) ⌊y0 j⌋) * discreteDeriv (n j) (d0 j) ⌊y0 j⌋) =
      3 * (-1 - Complex.I) / (8 * Real.pi) := fun j ↦ by
    rw [discreteDeriv_apply, hexp_val j, (htd j).1, (htd j).2.1, (htd j).2.2, sub_zero, hflh j,
      hy j, mul_one, mul_one,
      show (((8 * ((j : ℝ) + 2) + 1 / 4 - ((8 * ((j : ℤ) + 2) : ℤ) : ℝ) : ℝ) : ℂ)) =
        (1 / 4 : ℂ) by push_cast; ring, Int.cast_one, mul_one,
      show ((1 - Complex.I) / (2 * Real.pi * Complex.I)) * (1 - (1 / 4 : ℂ)) =
        (3 / 4 : ℂ) * ((1 - Complex.I) / (2 * Real.pi * Complex.I)) by ring, hI_div]; ring
  have hT1_lim : Tendsto (fun j ↦ hydroGreen (L j) (t j) ⟨b j, (u j).freq⟩ (u j) *
      starRingEnd ℂ (hydroGreen (L j) (t j) ⟨b j, (u j).freq + 1⟩ (u j)))
      atTop (nhds (3 * (-1 - Complex.I) / (8 * Real.pi))) := by
    refine tendsto_sub_nhds_zero_iff.mp <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun j ↦ 2 * ‖starRingEnd ℂ
        (hydroGreen (L j) (t j) ⟨b j, (u j).freq + 1⟩ (u j)) -
        starRingEnd ℂ (approxG (n j) (d0 j) (t j) (κ0 j) (α0 j) 1)‖) (fun j ↦ ?_) ?_
    · rw [← hprod_val j, ← diag_mul_conj_approxG _ _ _ _ one_ne_zero, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_hydroGreen_diag_le (by dsimp [n]; omega) _ _ _ _)
        (norm_nonneg _)
    · simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_hydroGreen_conj_sub_approxG (b := b) (by norm_num : (0 : ℝ) < 1 / 4)
          (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ ↦ by dsimp [n]; omega)
          (Eventually.of_forall hres) htκ2 one_ne_zero)).const_mul 2
  have hT2_lim : Tendsto (fun j ↦ hydroGreen (L j) (t j) ⟨b j, (u j).freq - 1⟩ (u j) *
      starRingEnd ℂ (hydroGreen (L j) (t j) ⟨b j, (u j).freq⟩ (u j)))
      atTop (nhds (3 * (-1 - Complex.I) / (8 * Real.pi))) := by
    refine tendsto_sub_nhds_zero_iff.mp <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun j ↦ ‖hydroGreen (L j) (t j)
        ⟨b j, (u j).freq + -1⟩ (u j) - approxG (n j) (d0 j) (t j) (κ0 j) (α0 j) (-1)‖ * 2)
        (fun j ↦ ?_) ?_
    · rw [← hprod_val j, ← approxG_mul_diag_conj _ _ _ _ one_ne_zero, ← sub_mul, norm_mul,
        RCLike.norm_conj, sub_eq_add_neg (u j).freq 1]
      exact mul_le_mul_of_nonneg_left (norm_hydroGreen_diag_le (by dsimp [n]; omega) _ _ _ _)
        (norm_nonneg _)
    · simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_hydroGreen_sub_approxG (b := b) (by norm_num : (0 : ℝ) < 1 / 4)
          (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ ↦ by dsimp [n]; omega)
          (Eventually.of_forall hres) htκ2 (r := -1) (by omega))).mul_const 2
  have htΛ : Tendsto (fun j ↦ t j * Λ j ^ 2) atTop atTop := by
    simpa [Λ] using ht_atTop.atTop_mul_const (by positivity : 0 < (8 * Real.pi) ^ 2)
  have htκΛ : Tendsto (fun j ↦ t j * κ0 j * Λ j) atTop atTop := by
    refine ((hadd2.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
      (tendsto_const_nhds (x := (1 / 8 : ℝ)))).congr fun j ↦ ?_
    rw [hκ j]; dsimp [t, Λ]; field_simp [hpi.ne']; ring
  have hsmooth : IsSmoothHydrodynamicLimit atTop t (fun j ↦ boxSpacing (L j) (n j)) Λ := by
    rw [isSmoothHydrodynamicLimit_iff, isHydrodynamicLimit_iff]; exact ⟨⟨htκ2, htΛ⟩, htκΛ⟩
  refine ⟨L, t, n, u, b, Λ, fun j ↦ ⟨by dsimp [L]; positivity, by dsimp [n]; omega,
    by dsimp [t]; positivity, ?_, by rw [show modeMomentum (L j) (u j) = α0 j from rfl, hα j,
      abs_of_pos (by positivity)]⟩, hsmooth, hκ_lim, ⟨?_, ?_⟩, ⟨hcontent_lim, ?_, ?_⟩⟩
  · have hj : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h8 : (8 : ℝ) ≤ ((j : ℝ) + 2) ^ 3 := by nlinarith [sq_nonneg ((j : ℝ) + 2)]
    have : 4 / ((j : ℝ) + 2) ^ 3 ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [show boxSpacing (L j) (n j) = κ0 j from rfl, hκ j]; dsimp [Λ]; linarith [Real.two_le_pi]
  · have hS_eq : ∀ j, (∑' m : ℤ, if m = (u j).freq ∨ m = (u j).freq - 1 then 0 else
        hydroGreen (L j) (t j) ⟨b j, m⟩ (u j) *
          starRingEnd ℂ (hydroGreen (L j) (t j) ⟨b j, m + 1⟩ (u j))) =
        hydroOffDiagContent (L j) (t j) (u j) (b j) 1 (fun _ ↦ 1) -
          (hydroGreen (L j) (t j) ⟨b j, (u j).freq⟩ (u j) *
            starRingEnd ℂ (hydroGreen (L j) (t j) ⟨b j, (u j).freq + 1⟩ (u j))) -
          (hydroGreen (L j) (t j) ⟨b j, (u j).freq - 1⟩ (u j) *
            starRingEnd ℂ (hydroGreen (L j) (t j) ⟨b j, (u j).freq⟩ (u j))) := fun j ↦ by
      have hs : Summable (fun m : ℤ ↦ hydroGreen (L j) (t j) ⟨b j, m⟩ (u j) *
          starRingEnd ℂ (hydroGreen (L j) (t j) ⟨b j, m + 1⟩ (u j))) := by
        simpa only [one_mul] using summable_hydroOffDiagContent (by dsimp [L]; positivity)
          (by dsimp [n]; omega) (t j) (u j) (b j) 1 (w := fun _ ↦ 1) ⟨1, fun _ ↦ by simp⟩
      rw [tsum_ite_pair_sub hs (by omega), hydroOffDiagContent_apply,
        show (u j).freq - 1 + 1 = (u j).freq by omega]; simp_rw [one_mul]
    simp_rw [hS_eq, show (1 + Complex.I) / (4 * Real.pi) = -(1 + Complex.I) / (2 * Real.pi) -
        3 * (-1 - Complex.I) / (8 * Real.pi) - 3 * (-1 - Complex.I) / (8 * Real.pi) by
        field_simp [hpiC]; ring]
    exact (hcontent_lim.sub hT1_lim).sub hT2_lim
  · intro h0; have h1 := congrArg (· * (4 * (Real.pi : ℂ))) h0
    rw [div_mul_cancel₀ _ (by simp [hpiC]), zero_mul] at h1
    have hre := congrArg Complex.re h1; norm_num at hre
  · intro j
    rw [show ((b j).val + 1 : ℤ) - (boxIndex (u j) : ℤ) = d0 j from rfl,
      show 2 * t j * boxSpacing (L j) (n j) * modeMomentum (L j) (u j) = y0 j from rfl,
      (htd j).1, (htd j).2.1, (htd j).2.2, hexp_val j, hflh j, hy j,
      show 8 * ((j : ℝ) + 2) + 1 / 4 - ((8 * ((j : ℤ) + 2) : ℤ) : ℝ) = 1 / 4 by push_cast; ring,
      abs_of_pos (by norm_num), Real.sign_of_pos (by norm_num),
      show (1 : ℂ) / (Real.pi * Complex.I) * ((1 - ((1 / 4 : ℝ) : ℂ) * (1 + 0)) *
          (1 - Complex.I) * ((1 : ℝ) : ℂ)) =
        (3 / 2 : ℂ) * ((1 - Complex.I) / (2 * Real.pi * Complex.I)) by push_cast; ring, hI_div]
    ring
  · intro h0; have h1 := congrArg (· * (4 * (Real.pi : ℂ))) h0
    rw [show (-(1 + Complex.I) / (2 * (Real.pi : ℂ))) * (4 * (Real.pi : ℂ)) =
        -2 * (1 + Complex.I) by field_simp [hpiC]; ring,
      div_mul_cancel₀ _ (by simp [hpiC])] at h1
    have hre := congrArg Complex.re h1; norm_num at hre

/-! ### 2. Zero Integrals and Destructive Interference (`L1048`) -/

/-- Single-passage support form of `hydroOffDiagLimit` (`|d - c * α| < n - 1`, `c = 2 t κ`). -/
def hydroOffDiagSinglePassage (d : ℤ) (c : ℝ) (δ : ℤ) (w0 : ℂ) (α : ℝ) : ℂ :=
  if (d : ℝ) - 1 ≤ c * α ∧ c * α < (d : ℝ) + 1 then
    w0 * ((1 - Complex.exp (2 * Real.pi * Complex.I * δ * (c * α))) /
      (2 * Real.pi * Complex.I * δ)) * (if c * α < d then (-1 : ℂ) else 1) else 0

theorem hydroOffDiagSinglePassage_def (d : ℤ) (c : ℝ) (δ : ℤ) (w0 : ℂ) (α : ℝ) :
    hydroOffDiagSinglePassage d c δ w0 α = if (d : ℝ) - 1 ≤ c * α ∧ c * α < (d : ℝ) + 1 then
      w0 * ((1 - Complex.exp (2 * Real.pi * Complex.I * δ * (c * α))) /
        (2 * Real.pi * Complex.I * δ)) * (if c * α < d then (-1 : ℂ) else 1) else 0 := by rfl

@[simp, grind =] theorem hydroOffDiagSinglePassage_apply (d : ℤ) (c : ℝ) (δ : ℤ) (w0 : ℂ)
    (α : ℝ) : hydroOffDiagSinglePassage d c δ w0 α =
      if (d : ℝ) - 1 ≤ c * α ∧ c * α < (d : ℝ) + 1 then
        w0 * ((1 - Complex.exp (2 * Real.pi * Complex.I * δ * (c * α))) /
          (2 * Real.pi * Complex.I * δ)) * (if c * α < d then (-1 : ℂ) else 1) else 0 := by rfl

/-- On `|d - 2 t κ α| < n - 1` (`2 ≤ n`), `hydroOffDiagLimit` equals
`hydroOffDiagSinglePassage`. -/
theorem hydroOffDiagLimit_eq_singlePassage_of_lt {n : ℕ} (hn : 2 ≤ n) (d : ℤ) (t κ α : ℝ)
    (δ : ℤ) (w0 : ℂ) (hy : |(d : ℝ) - 2 * t * κ * α| < (n : ℝ) - 1) :
    hydroOffDiagLimit n d t κ α δ w0 = hydroOffDiagSinglePassage d (2 * t * κ) δ w0 α := by
  rw [hydroOffDiagLimit_apply, hydroOffDiagSinglePassage_apply]; set y : ℝ := 2 * t * κ * α
  rw [show 2 * Real.pi * Complex.I * δ * (((2 * t * κ : ℝ) : ℂ) * (α : ℂ)) =
    4 * Real.pi * Complex.I * t * κ * δ * α by push_cast; ring]
  have hy_abs := abs_lt.mp hy; have h1 := Int.floor_le y; have h2 := Int.lt_floor_add_one y
  have hfl_lb : -(n : ℤ) < d - ⌊y⌋ - 1 := by
    exact_mod_cast (by push_cast; linarith : ((-(n : ℤ) : ℤ) : ℝ) < d - ⌊y⌋ - 1)
  have hfl_ub : d - ⌊y⌋ < n := by
    exact_mod_cast (by push_cast; linarith : ((d - ⌊y⌋ : ℤ) : ℝ) < n)
  have hndvd : ∀ k : ℤ, -(n : ℤ) < k → k < n → k ≠ 0 → ¬ (n : ℤ) ∣ k := fun k _ _ hk ⟨q, hq⟩ ↦ by
    rcases (by omega : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q) with h | rfl | h
    · nlinarith
    · exact hk (by simpa using hq)
    · nlinarith
  by_cases hwin : (d : ℝ) - 1 ≤ y ∧ y < (d : ℝ) + 1
  · rw [ite_eq_left hwin]; by_cases hlt : y < d
    · have hf : ⌊y⌋ = d - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [ite_eq_left hlt, hf, show d - (d - 1) = 1 by omega, show (1 : ℤ) - 1 = 0 by rfl,
        ite_eq_right (hndvd 1 (by omega) (by omega) one_ne_zero), ite_eq_left (dvd_zero _)]; ring
    · have hf : ⌊y⌋ = d := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [ite_eq_right hlt, hf, sub_self, show (0 : ℤ) - 1 = -1 by ring, ite_eq_left (dvd_zero _),
        ite_eq_right (hndvd (-1) (by omega) (by omega) (by omega))]; ring
  · have hne : ∀ m : ℤ, (d : ℝ) - 1 ≤ m → (m : ℝ) + 1 ≤ (d : ℝ) + 1 → ⌊y⌋ ≠ m := fun m _ _ h ↦
      hwin ⟨by linarith [show (⌊y⌋ : ℝ) = m by exact_mod_cast h],
        by linarith [show (⌊y⌋ : ℝ) = m by exact_mod_cast h]⟩
    have hne0 := hne d (by linarith) (by linarith)
    have hne1 := hne (d - 1) (by push_cast; linarith) (by push_cast; linarith)
    rw [ite_eq_right hwin, ite_eq_right (hndvd _ (by omega) (by omega) (by omega)),
      ite_eq_right (hndvd _ (by omega) (by omega) (by omega))]; ring

private def offDiagBaseProfile (c : ℝ) (δ : ℤ) (w0 : ℂ) (α : ℝ) : ℂ :=
  w0 * ((1 - Complex.exp (2 * Real.pi * Complex.I * δ * (c * α))) / (2 * Real.pi * Complex.I * δ))

private lemma continuous_offDiagBaseProfile (c : ℝ) (δ : ℤ) (w0 : ℂ) :
    Continuous (offDiagBaseProfile c δ w0) := by unfold offDiagBaseProfile; fun_prop

private lemma offDiagBaseProfile_shift {c : ℝ} (hc : c ≠ 0) (δ k : ℤ) (w0 : ℂ) (α : ℝ) :
    offDiagBaseProfile c δ w0 (α + (k : ℝ) / c) = offDiagBaseProfile c δ w0 α := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc; dsimp [offDiagBaseProfile]; congr 3
  rw [show 2 * Real.pi * Complex.I * (δ : ℂ) * ((c : ℂ) * ((α + (k : ℝ) / c : ℝ) : ℂ)) =
    2 * Real.pi * Complex.I * (δ : ℂ) * ((c : ℂ) * (α : ℂ)) +
      ((δ * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hcC],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma hydroOffDiagSinglePassage_ae_eq (d : ℤ) {c : ℝ} (hc : 0 < c) (δ : ℤ) (w0 : ℂ) :
    hydroOffDiagSinglePassage d c δ w0 =ᵐ[volume]
      (Set.Ioo (((d : ℝ) - 1) / c) ((d : ℝ) / c)).indicator (-offDiagBaseProfile c δ w0) +
        (Set.Ioo ((d : ℝ) / c) (((d : ℝ) + 1) / c)).indicator (offDiagBaseProfile c δ w0) := by
  let a₁ := ((d : ℝ) - 1) / c; let a₂ := (d : ℝ) / c
  have hns : ∀ x : ℝ, ∀ᵐ α : ℝ ∂volume, α ≠ x := fun x ↦ ae_iff.mpr (by simp)
  filter_upwards [hns a₁, hns a₂] with α h1 h2
  have hn1 : c * α ≠ (d : ℝ) - 1 := fun h ↦ h1 (by dsimp [a₁]; rw [← h]; field_simp [hc.ne'])
  have hn2 : c * α ≠ d := fun h ↦ h2 (by dsimp [a₂]; rw [← h]; field_simp [hc.ne'])
  rw [Pi.add_apply, Set.indicator_apply, Set.indicator_apply, hydroOffDiagSinglePassage_apply]
  simp only [Pi.neg_apply, Set.mem_Ioo, div_lt_iff₀ hc, lt_div_iff₀ hc, mul_comm α c]
  dsimp [offDiagBaseProfile]
  rcases lt_or_ge (c * α) ((d : ℝ) - 1) with hlt1 | hge1
  · rw [ite_eq_right fun _ ↦ by linarith, ite_eq_right fun _ ↦ by linarith,
      ite_eq_right fun _ ↦ by linarith]; ring
  · rcases lt_or_ge (c * α) d with hlt2 | hge2
    · have ha1 : (d : ℝ) - 1 < c * α := lt_of_le_of_ne hge1 hn1.symm
      rw [ite_eq_left ⟨hge1, by linarith⟩, ite_eq_left hlt2, ite_eq_left ⟨ha1, hlt2⟩,
        ite_eq_right fun _ ↦ by linarith]; ring
    · rcases lt_or_ge (c * α) ((d : ℝ) + 1) with hlt3 | hge3
      · have ha2 : (d : ℝ) < c * α := lt_of_le_of_ne hge2 hn2.symm
        rw [ite_eq_left ⟨hge1, hlt3⟩, ite_eq_right fun _ ↦ by linarith,
          ite_eq_right fun _ ↦ by linarith, ite_eq_left ⟨ha2, hlt3⟩]; ring
      · rw [ite_eq_right fun _ ↦ by linarith, ite_eq_right fun _ ↦ by linarith,
          ite_eq_right fun _ ↦ by linarith]; ring

private lemma integrable_offDiag_indicator_Ioo (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable ((Set.Ioo a b).indicator f) := (integrable_indicator_iff measurableSet_Ioo).mpr
  (hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- Integrability of `hydroOffDiagSinglePassage d c δ w0` on `ℝ` for `0 < c`. -/
theorem integrable_hydroOffDiagSinglePassage (d : ℤ) {c : ℝ} (hc : 0 < c) (δ : ℤ) (w0 : ℂ) :
    Integrable (hydroOffDiagSinglePassage d c δ w0) :=
  ((integrable_offDiag_indicator_Ioo _ _ (continuous_offDiagBaseProfile c δ w0).neg).add
    (integrable_offDiag_indicator_Ioo _ _ (continuous_offDiagBaseProfile c δ w0))).congr
    (hydroOffDiagSinglePassage_ae_eq d hc δ w0).symm

/-- Destructive interference (`L1048`): `hydroOffDiagSinglePassage d c δ w0` integrates to `0`. -/
theorem integral_hydroOffDiagSinglePassage_eq_zero (d : ℤ) {c : ℝ} (hc : 0 < c) (δ : ℤ)
    (w0 : ℂ) : ∫ α : ℝ, hydroOffDiagSinglePassage d c δ w0 α = 0 := by
  let g := offDiagBaseProfile c δ w0
  let a₁ := ((d : ℝ) - 1) / c; let a₂ := (d : ℝ) / c; let a₃ := ((d : ℝ) + 1) / c
  rw [integral_congr_ae (hydroOffDiagSinglePassage_ae_eq d hc δ w0),
    show ∫ α : ℝ, (((Set.Ioo a₁ a₂).indicator (-g) + (Set.Ioo a₂ a₃).indicator g) α) =
      ∫ α : ℝ, (Set.Ioo a₁ a₂).indicator (-g) α + (Set.Ioo a₂ a₃).indicator g α from rfl,
    integral_add (integrable_offDiag_indicator_Ioo _ _ (continuous_offDiagBaseProfile c δ w0).neg)
      (integrable_offDiag_indicator_Ioo _ _ (continuous_offDiagBaseProfile c δ w0)),
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) hc.le),
    ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) hc.le),
    Pi.neg_def, intervalIntegral.integral_neg, show ∫ α in a₂..a₃, g α = ∫ α in a₁..a₂, g α from by
      conv_lhs => rw [show a₂ = a₁ + 1 / c by dsimp [a₁, a₂]; field_simp [hc.ne']; ring,
        show a₃ = a₂ + 1 / c by dsimp [a₂, a₃]; field_simp [hc.ne'],
        ← intervalIntegral.integral_comp_add_right g (1 / c)]
      exact intervalIntegral.integral_congr fun α _ ↦ by
        simpa [g] using offDiagBaseProfile_shift hc.ne' δ 1 w0 α, neg_add_cancel]

private lemma floor_mul_eq_of_mem {c α : ℝ} (hc : 0 < c) {k : ℕ}
    (h1 : (k : ℝ) / c < α) (h2 : α < ((k + 1 : ℕ) : ℝ) / c) : ⌊c * α⌋ = k :=
  Int.floor_eq_iff.mpr ⟨by exact_mod_cast ((div_lt_iff₀ hc).mp h1).le.trans_eq (mul_comm _ _),
    by have h := (lt_div_iff₀ hc).mp h2; push_cast at h ⊢; linarith⟩

private lemma integrableOn_hydroOffDiagLimit_slice {n : ℕ} (d : ℤ) {t κ : ℝ}
    (htκ : 0 < 2 * t * κ) (δ : ℤ) (w0 : ℂ) (k : ℕ) :
    IntegrableOn (fun α : ℝ ↦ hydroOffDiagLimit n d t κ α δ w0)
      (Set.Ico ((k : ℝ) / (2 * t * κ)) (((k + 1 : ℕ) : ℝ) / (2 * t * κ))) := by
  set c : ℝ := 2 * t * κ; let a : ℤ → ℂ := fun m ↦ if (n : ℤ) ∣ m then 1 else 0
  refine ((((continuous_offDiagBaseProfile c δ w0).mul_const
    (a (d - k) - a (d - k - 1))).continuousOn.integrableOn_Icc.mono_set
    Ioo_subset_Icc_self).congr_fun_ae ?_).congr_set_ae Ioo_ae_eq_Ico.symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
  rw [hydroOffDiagLimit_apply]; dsimp [offDiagBaseProfile, a]
  rw [floor_mul_eq_of_mem htκ hα.1 hα.2, show 4 * Real.pi * Complex.I * t * κ * δ * α =
    2 * Real.pi * Complex.I * δ * ((c : ℂ) * α) by dsimp [c]; push_cast; ring]

/-- Integrability of `α ↦ hydroOffDiagLimit n d t κ α δ w0` on `[0, n / (2 t κ))`. -/
theorem integrableOn_hydroOffDiagLimit_period (n : ℕ) (d : ℤ) {t κ : ℝ}
    (htκ : 0 < 2 * t * κ) (δ : ℤ) (w0 : ℂ) :
    IntegrableOn (fun α : ℝ ↦ hydroOffDiagLimit n d t κ α δ w0)
      (Set.Ico 0 ((n : ℝ) / (2 * t * κ))) := by
  refine ((integrableOn_finset_iUnion (s := Finset.range n)).mpr fun k _ ↦
    integrableOn_hydroOffDiagLimit_slice d htκ δ w0 k).mono_set fun α hα ↦ ?_
  rw [Set.mem_Ico] at hα
  have hnn : 0 ≤ ⌊2 * t * κ * α⌋ := Int.floor_nonneg.mpr (mul_nonneg htκ.le hα.1)
  have hlt : ⌊2 * t * κ * α⌋ < n := Int.floor_lt.mpr <| by
    exact_mod_cast (by rw [mul_comm]; exact (lt_div_iff₀ htκ).mp hα.2 : 2 * t * κ * α < n)
  refine Set.mem_iUnion₂.mpr ⟨⌊2 * t * κ * α⌋.toNat, Finset.mem_range.mpr (by omega), ?_⟩
  have hk : (⌊2 * t * κ * α⌋.toNat : ℝ) = ⌊2 * t * κ * α⌋ := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [Set.mem_Ico]; push_cast; rw [hk, div_le_iff₀ htκ, lt_div_iff₀ htκ]
  exact ⟨(Int.floor_le _).trans_eq (mul_comm _ _),
    by linarith [Int.lt_floor_add_one (2 * t * κ * α)]⟩

/-- Periodic destructive interference (`L1048`): `hydroOffDiagLimit` integrates to `0` over
`[0, n / (2 t κ))` for `0 < 2 t κ`. -/
theorem integral_hydroOffDiagLimit_period_eq_zero (n : ℕ) (d : ℤ) {t κ : ℝ}
    (htκ : 0 < 2 * t * κ) (δ : ℤ) (w0 : ℂ) :
    ∫ α in Set.Ico 0 ((n : ℝ) / (2 * t * κ)), hydroOffDiagLimit n d t κ α δ w0 = 0 := by
  set c : ℝ := 2 * t * κ; let a : ℤ → ℂ := fun m ↦ if (n : ℤ) ∣ m then 1 else 0
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) / c
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
    show (0 : ℝ) = x 0 by simp [x], show (n : ℝ) / c = x n from rfl,
    ← intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      MeasureTheory.IntegrableOn.intervalIntegrable <| by
        rw [Set.uIcc_of_le (show x k ≤ x (k + 1) by dsimp [x]; gcongr; norm_num)]
        exact (integrableOn_hydroOffDiagLimit_slice d htκ δ w0 k).congr_set_ae
          (Ioo_ae_eq_Ico.symm.trans (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc)).symm]
  have hterm : ∀ k ∈ Finset.range n, (∫ α in x k..x (k + 1), hydroOffDiagLimit n d t κ α δ w0) =
      (∫ α in (0 : ℝ)..(1 / c), offDiagBaseProfile c δ w0 α) *
        (a (d - (k : ℤ)) - a (d - ((k + 1 : ℕ) : ℤ))) := fun k _ ↦ by
    have hae : ∀ᵐ α : ℝ ∂volume, α ∈ Set.uIoc (x k) (x (k + 1)) →
        hydroOffDiagLimit n d t κ α δ w0 =
          offDiagBaseProfile c δ w0 α * (a (d - (k : ℤ)) - a (d - ((k + 1 : ℕ) : ℤ))) := by
      filter_upwards [show ∀ᵐ α : ℝ ∂volume, α ≠ x (k + 1) by rw [ae_iff]; simp] with α hne hmem
      rw [Set.uIoc_of_le (show x k ≤ x (k + 1) by dsimp [x]; gcongr; norm_num), Set.mem_Ioc] at hmem
      rw [hydroOffDiagLimit_apply]; dsimp [offDiagBaseProfile, a]
      rw [floor_mul_eq_of_mem htκ hmem.1 (lt_of_le_of_ne hmem.2 hne),
        show 4 * Real.pi * Complex.I * t * κ * δ * α =
          2 * Real.pi * Complex.I * δ * ((c : ℂ) * α) by dsimp [c]; push_cast; ring,
        show d - ((k : ℤ) + 1) = d - (k : ℤ) - 1 by omega]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_mul_const,
      show ∫ α in x k..x (k + 1), offDiagBaseProfile c δ w0 α =
        ∫ α in (0 : ℝ)..(1 / c), offDiagBaseProfile c δ w0 α from by
      rw [← show (0 : ℝ) + (k : ℝ) / c = x k by dsimp [x]; ring,
        ← show 1 / c + (k : ℝ) / c = x (k + 1) by dsimp [x]; push_cast; field_simp [htκ.ne']; ring,
        ← intervalIntegral.integral_comp_add_right]
      exact intervalIntegral.integral_congr fun α _ ↦ by
        simpa using offDiagBaseProfile_shift htκ.ne' δ k w0 α]
  have hdvd_iff : (n : ℤ) ∣ d - (n : ℤ) ↔ (n : ℤ) ∣ d :=
    ⟨fun h ↦ by simpa using dvd_add h dvd_rfl, fun h ↦ dvd_sub h dvd_rfl⟩
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun k ↦ a (d - (k : ℤ))) n, Int.ofNat_zero, sub_zero,
    show a (d - (n : ℤ)) = a d by dsimp [a]; rw [if_congr hdvd_iff rfl rfl], sub_self, mul_zero]

end Papers.arxiv_2303_17494

end
