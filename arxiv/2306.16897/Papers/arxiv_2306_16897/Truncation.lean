module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16897.Model

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.arxiv_2306_16897.LawInvariance
import TauCeti.Probability.Independence.InfinitePi

/-!
# Premium Truncation and Mean-Preserving Claim Adjustment

Monotone truncation couplings for inter-occurrence premiums and mean-preserving claim
redistribution, together with an active positive-tail witness.

## Main declarations

- `truncPmf`, `truncPmf_def`, `truncPmf_apply_lt`, `truncPmf_apply_eq`,
  `truncPmf_apply_eq_tsum`, `truncPmf_apply_gt`, `ae_le_truncPmf`, `intFinSurvProb_trunc_le`,
  `intSurvProb_trunc_le`, `intSurvProb_truncPmf_le`: premium truncation at threshold `m` and
  monotone survival couplings across realizations.
- `adjustedClaimPmf_hasSum`, `adjustedClaimPmf`, `adjustedClaimPmf_def`,
  `adjustedClaimPmf_apply_zero`, `adjustedClaimPmf_apply_self`, `adjustedClaimPmf_apply_ne`,
  `integrable_natCast_of_tail_le`, `integral_adjustedClaimPmf_sub_truncPmf`,
  `integral_prod_adjustedClaimPmf_sub_truncPmf`, `adjustedClaimPmf_positive_tail_witness`:
  mean-preserving claim adjustment paired with `truncPmf` and an active positive-tail witness.

## Source correspondence

All references are to `sn-article.tex`:
- Truncation Eq. `(7)` and mean-preserving claim modification (lines 156–178, 845–859): `truncPmf`,
  `intFinSurvProb_trunc_le`, `intSurvProb_trunc_le`, `intSurvProb_truncPmf_le`, `adjustedClaimPmf`,
  `integral_adjustedClaimPmf_sub_truncPmf`, `adjustedClaimPmf_positive_tail_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal MeasureTheory


/-! ### 3. Premium truncation and mean-preserving claim adjustment -/

section TruncationAndAdjustment

/-- Truncated distribution replacing `ν` on `[m, ∞)` by a point mass at `m`. -/
@[expose, nolint defsWithUnderscore]
def truncPmf (ν : PMF ℕ) (m : ℕ) : PMF ℕ := ν.map (min · m)

/-- Definitional expansion of `truncPmf`. -/
theorem truncPmf_def (ν : PMF ℕ) (m : ℕ) : truncPmf ν m = ν.map (min · m) := rfl

/-- Below the truncation threshold `m`, `truncPmf ν m` agrees with `ν`. -/
@[simp, grind =]
theorem truncPmf_apply_lt (ν : PMF ℕ) {k m : ℕ} (hk : k < m) : truncPmf ν m k = ν k := by
  rw [truncPmf_def, PMF.map_apply]
  refine (tsum_eq_single k fun a ha ↦ ?_).trans (by simp [hk.le])
  have hne : k ≠ min a m := by
    rcases le_total a m with ham | hma
    · rw [min_eq_left ham]; exact ha.symm
    · rw [min_eq_right hma]; exact hk.ne
  simp [hne]

/-- At the threshold `m`, `truncPmf ν m m` equals the tail probability `ν.toMeasure [m, ∞)`. -/
@[simp, grind =]
theorem truncPmf_apply_eq (ν : PMF ℕ) (m : ℕ) :
    truncPmf ν m m = ν.toMeasure (Set.Ici m) := by
  rw [truncPmf_def, PMF.map_apply, PMF.toMeasure_apply _ measurableSet_Ici]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : m ≤ a
  · simp [min_eq_right ha, Set.indicator_of_mem (Set.mem_Ici.2 ha)]
  · have hlt : a < m := lt_of_not_ge ha
    simp [min_eq_left hlt.le, hlt.ne', Set.indicator_of_notMem (Set.mem_Ici.not.2 ha)]

/-- Series expansion of `truncPmf ν m m` over `m + i`. -/
theorem truncPmf_apply_eq_tsum (ν : PMF ℕ) (m : ℕ) :
    truncPmf ν m m = ∑' i : ℕ, ν (m + i) := by
  rw [truncPmf_apply_eq, PMF.toMeasure_apply _ measurableSet_Ici]
  let e : ℕ ≃ Set.Ici m :=
    { toFun := fun i ↦ ⟨m + i, Nat.le_add_right m i⟩
      invFun := fun a ↦ a.1 - m
      left_inv := fun i ↦ by simp
      right_inv := fun a ↦ Subtype.ext (Nat.add_sub_cancel' a.2) }
  rw [← tsum_subtype_eq_of_support_subset (s := Set.Ici m)
    (Function.support_subset_iff'.2 fun a ha ↦ Set.indicator_of_notMem ha ν)]
  rw [← Equiv.tsum_eq e (fun a ↦ (Set.Ici m).indicator ν a.1)]
  exact tsum_congr fun i ↦ by simp [e, Set.indicator_of_mem]

/-- Strictly above `m`, `truncPmf ν m` vanishes. -/
@[simp, grind =]
theorem truncPmf_apply_gt (ν : PMF ℕ) {k m : ℕ} (hk : m < k) : truncPmf ν m k = 0 := by
  rw [truncPmf_def, PMF.map_apply]
  refine (tsum_congr fun a ↦ ?_).trans tsum_zero
  have hne : k ≠ min a m := (min_le_right a m |>.trans_lt hk).ne'
  simp [hne]

/-- Under `(truncPmf ν m).toMeasure`, values are almost surely at most `m`. -/
theorem ae_le_truncPmf (ν : PMF ℕ) (m : ℕ) :
    ∀ᵐ k ∂(truncPmf ν m).toMeasure, k ≤ m := by
  rw [ae_iff]
  change (truncPmf ν m).toMeasure (Set.Iic m)ᶜ = 0
  rw [PMF.toMeasure_apply_eq_zero_iff _ (measurableSet_Iic.compl)]
  refine Set.disjoint_left.2 fun k hk hk_gt ↦ ?_
  rw [PMF.mem_support_iff] at hk
  rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hk_gt
  exact hk (truncPmf_apply_gt ν hk_gt)

section Coupling

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pointwise truncation coupling for finite-time survival probabilities. -/
theorem intFinSurvProb_trunc_le (P : Measure Ω) [IsFiniteMeasure P]
    (X Y : ℕ → Ω → ℕ) (m u T : ℕ) :
    intFinSurvProb P X (fun n ω ↦ min (Y n ω) m) u T ≤ intFinSurvProb P X Y u T := by
  rw [intFinSurvProb_def, intFinSurvProb_def]
  refine measureReal_mono fun ω hω n hn ↦ lt_of_le_of_lt ?_ (hω n hn)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : ((min (Y i ω) m : ℕ) : ℤ) ≤ (Y i ω : ℤ) := Int.ofNat_le.2 (min_le_left _ _)
  linarith

/-- Pointwise truncation coupling for ultimate-time survival probabilities. -/
theorem intSurvProb_trunc_le (P : Measure Ω) [IsFiniteMeasure P]
    (X Y : ℕ → Ω → ℕ) (m u : ℕ) :
    intSurvProb P X (fun n ω ↦ min (Y n ω) m) u ≤ intSurvProb P X Y u := by
  rw [intSurvProb_def, intSurvProb_def]
  refine measureReal_mono fun ω hω n ↦ lt_of_le_of_lt ?_ (hω n)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : ((min (Y i ω) m : ℕ) : ℤ) ≤ (Y i ω : ℤ) := Int.ofNat_le.2 (min_le_left _ _)
  linarith

/-- Monotone comparison of ultimate-time survival probabilities across arbitrary realizations of
`(X, Y)` (with `Y 0 ~ νY`) and `(X', Y')` (with `X' 0 ~ X 0` and `Y' 0 ~ truncPmf νY m`). -/
theorem intSurvProb_truncPmf_le {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X Y : ℕ → Ω → ℕ} {X' Y' : ℕ → Ω' → ℕ}
    {νY : PMF ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hX' : iIndepFun X' P') (hY' : iIndepFun Y' P')
    (hXY' : IndepFun (fun ω' n ↦ X' n ω') (fun ω' n ↦ Y' n ω') P')
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hidX' : ∀ n, IdentDistrib (X' n) (X' 0) P' P')
    (hidY' : ∀ n, IdentDistrib (Y' n) (Y' 0) P' P')
    (h0X : IdentDistrib (X 0) (X' 0) P P')
    (h0Y : P.map (Y 0) = νY.toMeasure)
    (h0Y' : P'.map (Y' 0) = (truncPmf νY m).toMeasure) (u : ℕ) :
    intSurvProb P' X' Y' u ≤ intSurvProb P X Y u := by
  have := hX.isProbabilityMeasure
  have := hX'.isProbabilityMeasure
  let μX : Measure ℕ := P.map (X 0)
  have : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hidX 0).aemeasurable_fst .univ]; simp⟩
  let P₁ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ ↦ μX
  let P₂ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ ↦ νY.toMeasure
  let Q : Measure ((ℕ → ℕ) × (ℕ → ℕ)) := P₁.prod P₂
  let X₀ : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun n p ↦ p.1 n
  let Y₀ : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun n p ↦ p.2 n
  let Y₀m : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun n p ↦ min (p.2 n) m
  have hmX₀ (n : ℕ) : Measurable (X₀ n) := (measurable_pi_apply n).comp measurable_fst
  have hmY₀ (n : ℕ) : Measurable (Y₀ n) := (measurable_pi_apply n).comp measurable_snd
  have hm_trunc : Measurable (fun k : ℕ ↦ min k m) := measurable_of_countable _
  have hmY₀m (n : ℕ) : Measurable (Y₀m n) := hm_trunc.comp (hmY₀ n)
  have hmap_X₀ (n : ℕ) : Q.map (X₀ n) = μX := by
    change Q.map ((fun x : ℕ → ℕ ↦ x n) ∘ Prod.fst) = μX
    rw [← Measure.map_map (measurable_pi_apply n) measurable_fst,
      measurePreserving_fst.map_eq, Measure.infinitePi_map_eval]
  have hmap_Y₀ (n : ℕ) : Q.map (Y₀ n) = νY.toMeasure := by
    change Q.map ((fun y : ℕ → ℕ ↦ y n) ∘ Prod.snd) = νY.toMeasure
    rw [← Measure.map_map (measurable_pi_apply n) measurable_snd,
      measurePreserving_snd.map_eq, Measure.infinitePi_map_eval]
  have hX₀_ind : iIndepFun X₀ Q := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' (fun n ↦ (hmX₀ n).aemeasurable)]
    have hmap : Q.map (fun p n ↦ X₀ n p) = P₁ := measurePreserving_fst.map_eq
    rw [hmap, show (fun n ↦ Q.map (X₀ n)) = fun _ ↦ μX from funext hmap_X₀]
  have hY₀_ind : iIndepFun Y₀ Q := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' (fun n ↦ (hmY₀ n).aemeasurable)]
    have hmap : Q.map (fun p n ↦ Y₀ n p) = P₂ := measurePreserving_snd.map_eq
    rw [hmap, show (fun n ↦ Q.map (Y₀ n)) = fun _ ↦ νY.toMeasure from funext hmap_Y₀]
  have hX₀Y₀ : IndepFun (fun p n ↦ X₀ n p) (fun p n ↦ Y₀ n p) Q :=
    indepFun_prod measurable_id measurable_id
  have hidX₀ (n : ℕ) : IdentDistrib (X₀ n) (X₀ 0) Q Q :=
    ⟨(hmX₀ n).aemeasurable, (hmX₀ 0).aemeasurable, by rw [hmap_X₀ n, hmap_X₀ 0]⟩
  have hidY₀ (n : ℕ) : IdentDistrib (Y₀ n) (Y₀ 0) Q Q :=
    ⟨(hmY₀ n).aemeasurable, (hmY₀ 0).aemeasurable, by rw [hmap_Y₀ n, hmap_Y₀ 0]⟩
  have hY₀m_ind : iIndepFun Y₀m Q := hY₀_ind.comp (fun _ k ↦ min k m) (fun _ ↦ hm_trunc)
  have hm_seq_trunc : Measurable (fun (w : ℕ → ℕ) n ↦ min (w n) m) :=
    measurable_pi_iff.2 fun n ↦ hm_trunc.comp (measurable_pi_apply n)
  have hX₀Y₀m : IndepFun (fun p n ↦ X₀ n p) (fun p n ↦ Y₀m n p) Q :=
    hX₀Y₀.comp measurable_id hm_seq_trunc
  have hidY₀m (n : ℕ) : IdentDistrib (Y₀m n) (Y₀m 0) Q Q := (hidY₀ n).comp hm_trunc
  have h0X_Q : IdentDistrib (X₀ 0) (X 0) Q P :=
    ⟨(hmX₀ 0).aemeasurable, (hidX 0).aemeasurable_fst, hmap_X₀ 0⟩
  have h0X'_Q : IdentDistrib (X' 0) (X₀ 0) P' Q := h0X.symm.trans h0X_Q.symm
  have h0Y_Q : IdentDistrib (Y₀ 0) (Y 0) Q P :=
    ⟨(hmY₀ 0).aemeasurable, (hidY 0).aemeasurable_fst, by rw [hmap_Y₀ 0, h0Y]⟩
  have hmap_Y₀m0 : Q.map (Y₀m 0) = (truncPmf νY m).toMeasure := by
    change Q.map ((fun k : ℕ ↦ min k m) ∘ Y₀ 0) = _
    rw [← Measure.map_map hm_trunc (hmY₀ 0), hmap_Y₀ 0, PMF.toMeasure_map _ _ hm_trunc,
      truncPmf_def]
  have h0Y'_Q : IdentDistrib (Y' 0) (Y₀m 0) P' Q :=
    ⟨(hidY' 0).aemeasurable_fst, (hmY₀m 0).aemeasurable, by rw [h0Y', hmap_Y₀m0]⟩
  calc intSurvProb P' X' Y' u
      = intSurvProb Q X₀ Y₀m u :=
        intSurvProb_eq_of_identDistrib hX' hY' hXY' hX₀_ind hY₀m_ind hX₀Y₀m
          hidX' hidY' hidX₀ hidY₀m h0X'_Q h0Y'_Q u
    _ ≤ intSurvProb Q X₀ Y₀ u := intSurvProb_trunc_le Q X₀ Y₀ m u
    _ = intSurvProb P X Y u :=
        intSurvProb_eq_of_identDistrib hX₀_ind hY₀_ind hX₀Y₀ hX hY hXY
          hidX₀ hidY₀ hidX hidY h0X_Q h0Y_Q u

end Coupling

/-- Verification that `adjustedClaimPmf` sums to `1`. -/
theorem adjustedClaimPmf_hasSum (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l) :
    HasSum (fun k : ℕ ↦
      if k = 0 then
        νX 0 + (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) / (l : ℝ≥0∞)
      else if k = l then
        νX l - (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) / (l : ℝ≥0∞)
      else νX k) 1 := by
  let Δ : ℝ≥0∞ := (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) / (l : ℝ≥0∞)
  let f : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then νX 0 + Δ else if k = l then νX l - Δ else νX k
  have hle : Δ ≤ νX l :=
    ENNReal.div_le_of_le_mul' (by simpa [mul_comm] using htail)
  rw [CompleteLattice.summable.hasSum_iff]
  have hs1 := sum_add_tsum_compl ({0, l} : Finset ℕ) f
  have hs2 := sum_add_tsum_compl ({0, l} : Finset ℕ) νX
  have hfin : ∑ k ∈ ({0, l} : Finset ℕ), f k = ∑ k ∈ ({0, l} : Finset ℕ), νX k := by
    rw [Finset.sum_pair hl.symm, Finset.sum_pair hl.symm]
    simp only [f, ↓reduceIte, hl, add_assoc, add_tsub_cancel_of_le hle]
  have hrest :
      (∑' k : {k : ℕ // k ∉ ({0, l} : Finset ℕ)}, f k.1) =
        ∑' k : {k : ℕ // k ∉ ({0, l} : Finset ℕ)}, νX k.1 := by
    refine tsum_congr fun k ↦ ?_
    have hk := k.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [f, hk.1, hk.2]
  calc ∑' k : ℕ, f k
      = (∑ k ∈ ({0, l} : Finset ℕ), f k) +
          ∑' k : {k : ℕ // k ∉ ({0, l} : Finset ℕ)}, f k.1 := hs1.symm
    _ = (∑ k ∈ ({0, l} : Finset ℕ), νX k) +
          ∑' k : {k : ℕ // k ∉ ({0, l} : Finset ℕ)}, νX k.1 := by rw [hfin, hrest]
    _ = ∑' k : ℕ, νX k := hs2
    _ = 1 := νX.tsum_coe

/-- Mean-preserving modified claim distribution shifting mass `(1/l) ∑_{i=1}^∞ i * νY (m + i)`
from `l ≠ 0` to `0` so the difference of means matches the untruncated distributions. -/
@[expose, nolint defsWithUnderscore]
def adjustedClaimPmf (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l) :
    PMF ℕ :=
  ⟨fun k ↦ if k = 0 then
      νX 0 + (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) / (l : ℝ≥0∞)
    else if k = l then
      νX l - (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) / (l : ℝ≥0∞)
    else νX k, adjustedClaimPmf_hasSum νX νY m l hl htail⟩

/-- Definitional expansion of `adjustedClaimPmf`. -/
theorem adjustedClaimPmf_def (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l) :
    (adjustedClaimPmf νX νY m l hl htail : ℕ → ℝ≥0∞) =
      fun k ↦ if k = 0 then
          νX 0 + (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) / (l : ℝ≥0∞)
        else if k = l then
          νX l - (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) / (l : ℝ≥0∞)
        else νX k := rfl

/-- Mass of `adjustedClaimPmf` at `0`. -/
@[simp, grind =]
theorem adjustedClaimPmf_apply_zero (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l) :
    adjustedClaimPmf νX νY m l hl htail 0 =
      νX 0 + (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) / (l : ℝ≥0∞) := rfl

/-- Mass of `adjustedClaimPmf` at `l`. -/
@[simp, grind =]
theorem adjustedClaimPmf_apply_self (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l) :
    adjustedClaimPmf νX νY m l hl htail l =
      νX l - (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) / (l : ℝ≥0∞) := by
  change (if l = 0 then _ else if l = l then _ else _) = _
  simp [hl]

/-- Mass of `adjustedClaimPmf` at `k ∉ {0, l}`. -/
@[simp, grind =]
theorem adjustedClaimPmf_apply_ne (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l)
    {k : ℕ} (hk0 : k ≠ 0) (hkl : k ≠ l) :
    adjustedClaimPmf νX νY m l hl htail k = νX k := by
  change (if k = 0 then _ else if k = l then _ else _) = _
  simp [hk0, hkl]

private lemma ennreal_sum_range_add_tsum (g : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑ i ∈ Finset.range k, g i + ∑' i : ℕ, g (i + k) = ∑' i : ℕ, g i := by
  have hs := sum_add_tsum_compl (Finset.range k) g
  let e : ℕ ≃ ↑((Finset.range k : Set ℕ)ᶜ) :=
    { toFun := fun i ↦ ⟨i + k, by simp⟩
      invFun := fun i ↦ i.1 - k
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ Subtype.ext (by
        have hi : k ≤ i.1 := by simpa using i.2
        exact Nat.sub_add_cancel hi) }
  rw [← Equiv.tsum_eq e (fun i : ↑((Finset.range k : Set ℕ)ᶜ) ↦ g i.1)] at hs
  exact hs

private lemma integrable_natCast_pmf_iff (ν : PMF ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) ν.toMeasure ↔
      (∑' k : ℕ, (k : ℝ≥0∞) * ν k) < ⊤ := by
  have hm : AEStronglyMeasurable (fun k : ℕ ↦ (k : ℝ)) ν.toMeasure :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable
  have hlint : (∫⁻ k : ℕ, ‖(k : ℝ)‖ₑ ∂ν.toMeasure) = ∑' k : ℕ, (k : ℝ≥0∞) * ν k := by
    rw [lintegral_countable']
    refine tsum_congr fun k ↦ ?_
    rw [PMF.toMeasure_apply_singleton ν k (measurableSet_singleton k),
      Real.eNorm_of_nonneg (Nat.cast_nonneg k), ENNReal.ofReal_natCast, mul_comm]
  refine ⟨fun h ↦ hlint ▸ h.2, fun h ↦ ⟨hm, ?_⟩⟩
  rw [HasFiniteIntegral, hlint]
  exact h

/-- Finite-tail hypothesis `htail` automatically ensures finite first moment for `νY`. -/
theorem integrable_natCast_of_tail_le (νX νY : PMF ℕ) (m l : ℕ)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) νY.toMeasure := by
  rw [integrable_natCast_pmf_iff]
  have hsplit := ennreal_sum_range_add_tsum (fun k : ℕ ↦ (k : ℝ≥0∞) * νY k) (m + 1)
  have hfin_lt : (∑ k ∈ Finset.range (m + 1), (k : ℝ≥0∞) * νY k) < ⊤ :=
    ENNReal.sum_lt_top.2 fun k _ ↦
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n := k)) (νY.apply_lt_top k)
  have htail_eq : (∑' i : ℕ, ((i + (m + 1) : ℕ) : ℝ≥0∞) * νY (i + (m + 1))) =
      (m : ℝ≥0∞) * (∑' i : ℕ, νY (m + i + 1)) +
        ∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1) := by
    calc (∑' i : ℕ, ((i + (m + 1) : ℕ) : ℝ≥0∞) * νY (i + (m + 1)))
        = ∑' i : ℕ, ((m : ℝ≥0∞) * νY (m + i + 1) + ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) := by
          refine tsum_congr fun i ↦ ?_
          rw [show i + (m + 1) = m + (i + 1) by omega, Nat.cast_add, add_mul,
            show m + (i + 1) = m + i + 1 by omega]
      _ = (∑' i : ℕ, (m : ℝ≥0∞) * νY (m + i + 1)) +
            ∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1) := tsum_add
      _ = _ := by rw [ENNReal.tsum_mul_left]
  have htail_sum_le : (∑' i : ℕ, νY (m + i + 1)) ≤ 1 := by
    rw [← νY.tsum_coe]
    exact CompleteLattice.summable.tsum_le_tsum_of_inj (fun i ↦ m + i + 1)
      (fun a b h ↦ by dsimp at h; omega) (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl)
      CompleteLattice.summable
  have htail1_lt : (m : ℝ≥0∞) * (∑' i : ℕ, νY (m + i + 1)) < ⊤ :=
    lt_of_le_of_lt (mul_le_mul_right htail_sum_le _)
      (by simp [ENNReal.natCast_lt_top (n := m)])
  have htail2_lt : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) < ⊤ :=
    lt_of_le_of_lt htail (ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n := l)) (νX.apply_lt_top l))
  rw [← hsplit, htail_eq]
  exact ENNReal.add_lt_top.2 ⟨hfin_lt, ENNReal.add_lt_top.2 ⟨htail1_lt, htail2_lt⟩⟩

private lemma integrable_natCast_truncPmf (νY : PMF ℕ) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (truncPmf νY m).toMeasure := by
  refine (integrable_const (m : ℝ)).mono'
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable ?_
  filter_upwards [ae_le_truncPmf νY m] with k hk
  simp [Nat.cast_le.2 hk]

private lemma integrable_natCast_adjustedClaimPmf (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l)
    (hintX : Integrable (fun k : ℕ ↦ (k : ℝ)) νX.toMeasure) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (adjustedClaimPmf νX νY m l hl htail).toMeasure := by
  rw [integrable_natCast_pmf_iff] at hintX ⊢
  refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) hintX
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkl : k = l
    · subst hkl
      rw [adjustedClaimPmf_apply_self]
      exact mul_le_mul_right tsub_le_self _
    · rw [adjustedClaimPmf_apply_ne νX νY m l hl htail hk0 hkl]

/-- Mean preservation under truncation and claim adjustment:
`(∫ k, k d(adjustedClaimPmf ...)) - (∫ k, k d(truncPmf νY m)) = (∫ k, k dνX) - (∫ k, k dνY)`. -/
theorem integral_adjustedClaimPmf_sub_truncPmf (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l)
    (hintX : Integrable (fun k : ℕ ↦ (k : ℝ)) νX.toMeasure) :
    (∫ k : ℕ, (k : ℝ) ∂(adjustedClaimPmf νX νY m l hl htail).toMeasure) -
        (∫ k : ℕ, (k : ℝ) ∂(truncPmf νY m).toMeasure) =
      (∫ k : ℕ, (k : ℝ) ∂νX.toMeasure) - (∫ k : ℕ, (k : ℝ) ∂νY.toMeasure) := by
  let T : ℝ≥0∞ := ∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)
  have hT_le : T ≤ (l : ℝ≥0∞) * νX l := htail
  have hT_ne_top : T ≠ ⊤ :=
    (lt_of_le_of_lt hT_le
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n := l)) (νX.apply_lt_top l))).ne
  let Δ : ℝ≥0∞ := T / (l : ℝ≥0∞)
  have hΔ_le : Δ ≤ νX l := ENNReal.div_le_of_le_mul' (by simpa [mul_comm] using hT_le)
  have hΔ_ne_top : Δ ≠ ⊤ := (lt_of_le_of_lt hΔ_le (νX.apply_lt_top l)).ne
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
  have hΔ_mul : Δ.toReal * (l : ℝ) = T.toReal := by
    rw [show Δ = T / (l : ℝ≥0∞) from rfl, ENNReal.toReal_div, ENNReal.toReal_natCast,
      div_mul_cancel₀ _ hl_pos.ne']
  have hintY : Integrable (fun k : ℕ ↦ (k : ℝ)) νY.toMeasure :=
    integrable_natCast_of_tail_le νX νY m l htail
  have hintYm : Integrable (fun k : ℕ ↦ (k : ℝ)) (truncPmf νY m).toMeasure :=
    integrable_natCast_truncPmf νY m
  have hintXm : Integrable (fun k : ℕ ↦ (k : ℝ))
      (adjustedClaimPmf νX νY m l hl htail).toMeasure :=
    integrable_natCast_adjustedClaimPmf νX νY m l hl htail hintX
  have hm_cast : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_of_countable _
  have hm_trunc : Measurable (fun k : ℕ ↦ min k m) := measurable_of_countable _
  have hint_min : Integrable (fun k : ℕ ↦ ((min k m : ℕ) : ℝ)) νY.toMeasure := by
    refine (integrable_const (m : ℝ)).mono' (hm_cast.comp hm_trunc).aestronglyMeasurable
      (ae_of_all _ fun k ↦ ?_)
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 (min_le_right k m)
  have hY_diff : (∫ k : ℕ, (k : ℝ) ∂νY.toMeasure) -
      (∫ k : ℕ, (k : ℝ) ∂(truncPmf νY m).toMeasure) = T.toReal := by
    have hmap : ∫ k : ℕ, (k : ℝ) ∂(truncPmf νY m).toMeasure =
        ∫ k : ℕ, ((min k m : ℕ) : ℝ) ∂νY.toMeasure := by
      rw [truncPmf_def, ← PMF.toMeasure_map _ _ hm_trunc,
        integral_map hm_trunc.aemeasurable hm_cast.aestronglyMeasurable]
    rw [hmap, ← integral_sub hintY hint_min,
      PMF.integral_eq_tsum νY (fun k ↦ (k : ℝ) - ((min k m : ℕ) : ℝ))
        (by simpa [Pi.sub_def] using hintY.sub hint_min)]
    have htsum_enn : ∑' k : ℕ, ((k - min k m : ℕ) : ℝ≥0∞) * νY k = T := by
      have hs := ennreal_sum_range_add_tsum
        (fun k : ℕ ↦ ((k - min k m : ℕ) : ℝ≥0∞) * νY k) (m + 1)
      have hfin0 : ∑ k ∈ Finset.range (m + 1), ((k - min k m : ℕ) : ℝ≥0∞) * νY k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          simp [min_eq_left hk']
      have htail_eq :
          ∑' i : ℕ, (((i + (m + 1)) - min (i + (m + 1)) m : ℕ) : ℝ≥0∞) * νY (i + (m + 1)) = T := by
        refine tsum_congr fun i ↦ ?_
        have hm_le : m ≤ i + (m + 1) := by omega
        rw [min_eq_right hm_le, show i + (m + 1) - m = i + 1 by omega,
          show i + (m + 1) = m + i + 1 by omega]
      rw [← hs, hfin0, zero_add, htail_eq]
    have hterm (k : ℕ) :
        (νY k).toReal • ((k : ℝ) - ((min k m : ℕ) : ℝ)) =
          (((k - min k m : ℕ) : ℝ≥0∞) * νY k).toReal := by
      rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm,
        Nat.cast_sub (min_le_left k m)]
    simp_rw [hterm]
    rw [← ENNReal.tsum_toReal_eq (f := fun k : ℕ ↦ ((k - min k m : ℕ) : ℝ≥0∞) * νY k)
      (fun k ↦
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n := k - min k m)) (νY.apply_lt_top k)).ne),
      htsum_enn]
  have hX_diff : (∫ k : ℕ, (k : ℝ) ∂νX.toMeasure) -
      (∫ k : ℕ, (k : ℝ) ∂(adjustedClaimPmf νX νY m l hl htail).toMeasure) = T.toReal := by
    let g₁ : ℕ → ℝ := fun k ↦ (νX k).toReal • (k : ℝ)
    let g₂ : ℕ → ℝ := fun k ↦ (adjustedClaimPmf νX νY m l hl htail k).toReal • (k : ℝ)
    have hg₁ : Summable g₁ := by
      have hlt : (∑' k : ℕ, (k : ℝ≥0∞) * νX k) ≠ ⊤ :=
        ((integrable_natCast_pmf_iff νX).1 hintX).ne
      refine (ENNReal.summable_toReal hlt).congr fun k ↦ ?_
      simp [g₁, smul_eq_mul, ENNReal.toReal_mul, mul_comm]
    have hg₂ : Summable g₂ := by
      have hlt : (∑' k : ℕ, (k : ℝ≥0∞) * adjustedClaimPmf νX νY m l hl htail k) ≠ ⊤ :=
        ((integrable_natCast_pmf_iff _).1 hintXm).ne
      refine (ENNReal.summable_toReal hlt).congr fun k ↦ ?_
      simp [g₂, smul_eq_mul, ENNReal.toReal_mul, mul_comm]
    rw [PMF.integral_eq_tsum νX _ hintX,
      PMF.integral_eq_tsum (adjustedClaimPmf νX νY m l hl htail) _ hintXm]
    change ∑' k : ℕ, g₁ k - ∑' k : ℕ, g₂ k = T.toReal
    rw [← hg₁.tsum_sub hg₂, tsum_eq_single l]
    · simp only [g₁, g₂, smul_eq_mul, adjustedClaimPmf_apply_self]
      change (νX l).toReal * (l : ℝ) - (νX l - Δ).toReal * (l : ℝ) = T.toReal
      rw [ENNReal.toReal_sub_of_le hΔ_le (νX.apply_lt_top l).ne]
      linarith
    · intro k hkl
      by_cases hk0 : k = 0
      · subst hk0; simp [g₁, g₂]
      · simp [g₁, g₂, adjustedClaimPmf_apply_ne νX νY m l hl htail hk0 hkl]
  linarith

/-- Joint-expectation form of mean preservation on product spaces:
`∫ (X_m - Y_m) = ∫ (X - Y)`. -/
theorem integral_prod_adjustedClaimPmf_sub_truncPmf (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
    (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l)
    (hintX : Integrable (fun k : ℕ ↦ (k : ℝ)) νX.toMeasure) :
    (∫ p : ℕ × ℕ, (p.1 : ℝ) - (p.2 : ℝ)
        ∂((adjustedClaimPmf νX νY m l hl htail).toMeasure.prod (truncPmf νY m).toMeasure)) =
      ∫ p : ℕ × ℕ, (p.1 : ℝ) - (p.2 : ℝ) ∂(νX.toMeasure.prod νY.toMeasure) := by
  have hintY : Integrable (fun k : ℕ ↦ (k : ℝ)) νY.toMeasure :=
    integrable_natCast_of_tail_le νX νY m l htail
  have hintXm : Integrable (fun k : ℕ ↦ (k : ℝ))
      (adjustedClaimPmf νX νY m l hl htail).toMeasure :=
    integrable_natCast_adjustedClaimPmf νX νY m l hl htail hintX
  have hintYm : Integrable (fun k : ℕ ↦ (k : ℝ)) (truncPmf νY m).toMeasure :=
    integrable_natCast_truncPmf νY m
  have hprod (μ₁ μ₂ : PMF ℕ) (h₁ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ₁.toMeasure)
      (h₂ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ₂.toMeasure) :
      ∫ p : ℕ × ℕ, (p.1 : ℝ) - (p.2 : ℝ) ∂(μ₁.toMeasure.prod μ₂.toMeasure) =
        (∫ k : ℕ, (k : ℝ) ∂μ₁.toMeasure) - (∫ k : ℕ, (k : ℝ) ∂μ₂.toMeasure) := by
    have hp1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (μ₁.toMeasure.prod μ₂.toMeasure) :=
      h₁.comp_fst μ₂.toMeasure
    have hp2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) (μ₁.toMeasure.prod μ₂.toMeasure) :=
      h₂.comp_snd μ₁.toMeasure
    have h1 : ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂(μ₁.toMeasure.prod μ₂.toMeasure) =
        ∫ k : ℕ, (k : ℝ) ∂μ₁.toMeasure := by
      rw [← integral_map measurable_fst.aemeasurable
          (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable,
        (measurePreserving_fst (μ := μ₁.toMeasure) (ν := μ₂.toMeasure)).map_eq]
    have h2 : ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂(μ₁.toMeasure.prod μ₂.toMeasure) =
        ∫ k : ℕ, (k : ℝ) ∂μ₂.toMeasure := by
      rw [← integral_map measurable_snd.aemeasurable
          (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).aestronglyMeasurable,
        (measurePreserving_snd (μ := μ₁.toMeasure) (ν := μ₂.toMeasure)).map_eq]
    rw [integral_sub hp1 hp2, h1, h2]
  rw [hprod _ _ hintXm hintYm, hprod _ _ hintX hintY]
  exact integral_adjustedClaimPmf_sub_truncPmf νX νY m l hl htail hintX

private lemma geomHalf_hasSum : HasSum (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) 1 := by
  rw [CompleteLattice.summable.hasSum_iff, ENNReal.tsum_geometric_add_one]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    refine ENNReal.sub_eq_of_eq_add (by simp) ?_
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [hsub, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma tsum_succ_mul_half_pow :
    (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ i) = 4 := by
  have hterm (i : ℕ) :
      ((i + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ i =
        ∑' j : ℕ, if j ≤ i then (2⁻¹ : ℝ≥0∞) ^ i else 0 := by
    rw [tsum_eq_sum (s := Finset.range (i + 1)) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      simp [show ¬ j ≤ i by omega]]
    have hsum : (∑ j ∈ Finset.range (i + 1), if j ≤ i then (2⁻¹ : ℝ≥0∞) ^ i else 0) =
        ∑ _j ∈ Finset.range (i + 1), (2⁻¹ : ℝ≥0∞) ^ i :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hterm]
  rw [tsum_comm]
  have hinner (j : ℕ) :
      (∑' i : ℕ, if j ≤ i then (2⁻¹ : ℝ≥0∞) ^ i else 0) = 2 * (2⁻¹ : ℝ≥0∞) ^ j := by
    let e : ℕ ≃ {i : ℕ // j ≤ i} :=
      { toFun := fun k ↦ ⟨j + k, Nat.le_add_right j k⟩
        invFun := fun i ↦ i.1 - j
        left_inv := fun k ↦ by simp
        right_inv := fun i ↦ Subtype.ext (Nat.add_sub_cancel' i.2) }
    have hsub : (∑' i : ℕ, if j ≤ i then (2⁻¹ : ℝ≥0∞) ^ i else 0) =
        ∑' i : {i : ℕ // j ≤ i}, (2⁻¹ : ℝ≥0∞) ^ i.1 := by
      rw [← tsum_subtype_eq_of_support_subset (s := {i : ℕ | j ≤ i}) (fun i hi ↦ by
        by_contra h
        simp only [Set.mem_ofPred_eq] at h
        simp [h] at hi)]
      exact tsum_congr fun i ↦ by
        have hi : j ≤ i.1 := i.2
        simp [hi]
    rw [hsub, ← Equiv.tsum_eq e (fun i : {i : ℕ // j ≤ i} ↦ (2⁻¹ : ℝ≥0∞) ^ i.1)]
    simp_rw [e, Equiv.coe_fn_mk, pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
      mul_comm]
  simp_rw [hinner, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  norm_num

private lemma threeQuarters_add_oneQuarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Active positive-tail witness for `adjustedClaimPmf` and
`integral_adjustedClaimPmf_sub_truncPmf`: `νY k = 2⁻¹ ^ (k + 1)` (infinite support, mean `1`),
`νX` supported on `{0, 2}` with weights `3/4, 1/4` (mean `1/2`, net profit `1/2 > 0`),
`m = 2`, `l = 2`, tail mass `1/4 > 0`, and `adjustedClaimPmf νX νY 2 2` shifts `1/8` from `2` to
`0`. -/
theorem adjustedClaimPmf_positive_tail_witness :
    ∃ (νX νY : PMF ℕ) (m l : ℕ) (hl : l ≠ 0)
      (htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ≤ (l : ℝ≥0∞) * νX l),
      (∀ k : ℕ, νY k ≠ 0) ∧
      0 < (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (m + i + 1)) ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) νX.toMeasure ∧
      Integrable (fun k : ℕ ↦ (k : ℝ)) νY.toMeasure ∧
      (∫ k : ℕ, (k : ℝ) ∂νX.toMeasure) < (∫ k : ℕ, (k : ℝ) ∂νY.toMeasure) ∧
      (∫ k : ℕ, (k : ℝ) ∂(adjustedClaimPmf νX νY m l hl htail).toMeasure) -
          (∫ k : ℕ, (k : ℝ) ∂(truncPmf νY m).toMeasure) =
        (∫ k : ℕ, (k : ℝ) ∂νX.toMeasure) - (∫ k : ℕ, (k : ℝ) ∂νY.toMeasure) := by
  have h02 : (0 : ℕ) ≠ 2 := by omega
  let νX : PMF ℕ := twoPointNatPmf 0 2 h02 (3 / 4) (1 / 4) threeQuarters_add_oneQuarter
  let νY : PMF ℕ := ⟨fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1), geomHalf_hasSum⟩
  have hsuppY (k : ℕ) : νY k ≠ 0 := pow_ne_zero _ (by simp)
  have htail_val : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (2 + i + 1)) = 1 / 4 := by
    have hshift : (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ≥0∞) * νY (2 + i + 1)) =
        fun i : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ 4 * (((i + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ i) := by
      ext i
      change ((i + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (2 + i + 1 + 1) = _
      rw [show 2 + i + 1 + 1 = 4 + i by omega, pow_add]
      ring
    rw [hshift, ENNReal.tsum_mul_left, tsum_succ_mul_half_pow]
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, pow_add _ 2 2, mul_assoc,
      show (2⁻¹ : ℝ≥0∞) ^ 2 * 2 ^ 2 = (2⁻¹ * 2) ^ 2 by rw [← mul_pow],
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, mul_one,
      one_div, ENNReal.inv_pow]
  have htail : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (2 + i + 1)) ≤ (2 : ℝ≥0∞) * νX 2 := by
    rw [htail_val]
    have hv : νX 2 = 1 / 4 := by simp [νX]
    rw [hv]
    exact le_mul_of_one_le_left' (by norm_num)
  have htail_pos : 0 < ∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * νY (2 + i + 1) := by
    rw [htail_val]; exact ENNReal.div_pos (by norm_num) (by norm_num)
  have hintX : Integrable (fun k : ℕ ↦ (k : ℝ)) νX.toMeasure := by
    rw [integrable_natCast_pmf_iff]
    have hfin : (∑' k : ℕ, (k : ℝ≥0∞) * νX k) = (2 : ℝ≥0∞) * νX 2 := by
      refine tsum_eq_single 2 fun k hk ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [νX, hk0, hk]
    rw [hfin]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n := 2)) (νX.apply_lt_top 2)
  have hintY : Integrable (fun k : ℕ ↦ (k : ℝ)) νY.toMeasure :=
    integrable_natCast_of_tail_le νX νY 2 2 htail
  have hEX : ∫ k : ℕ, (k : ℝ) ∂νX.toMeasure = 1 / 2 := by
    rw [PMF.integral_eq_tsum νX _ hintX, tsum_eq_single 2]
    · have hv : νX 2 = 1 / 4 := by simp [νX]
      simp [hv]
      norm_num
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [νX, hk0, hk]
  have hEY : ∫ k : ℕ, (k : ℝ) ∂νY.toMeasure = 1 := by
    rw [PMF.integral_eq_tsum νY _ hintY]
    have hterm (k : ℕ) : (νY k).toReal • (k : ℝ) = ((k : ℝ≥0∞) * νY k).toReal := by
      rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
    simp_rw [hterm]
    have hsum_enn : (∑' k : ℕ, (k : ℝ≥0∞) * νY k) = 1 := by
      rw [← ennreal_sum_range_add_tsum (fun k : ℕ ↦ (k : ℝ≥0∞) * νY k) 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
      have h1 : (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ≥0∞) * νY (i + 1)) =
          fun i : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ 2 * (((i + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ i) := by
        ext i
        change ((i + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (i + 1 + 1) = _
        rw [show i + 1 + 1 = 2 + i by omega, pow_add]
        ring
      rw [h1, ENNReal.tsum_mul_left, tsum_succ_mul_half_pow,
        show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
    rw [← ENNReal.tsum_toReal_eq (fun k ↦
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n := k)) (νY.apply_lt_top k)).ne), hsum_enn]
    simp
  refine ⟨νX, νY, 2, 2, by omega, htail, hsuppY, htail_pos, hintX, hintY,
    by rw [hEX, hEY]; norm_num,
    integral_adjustedClaimPmf_sub_truncPmf νX νY 2 2 (by omega) htail hintX⟩

end TruncationAndAdjustment

end Papers.arxiv_2306_16897
