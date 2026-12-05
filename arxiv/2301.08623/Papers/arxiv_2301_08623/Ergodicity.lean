module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.InvariantMeasures
public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Section 3.1 (Part 2): Lasota–Yorke BV Bound, Ergodicity, and Uniqueness of `ν_α`

Formalizes the Lasota–Yorke bounded-variation inequality, ergodicity, uniqueness, and uniform BV
bound for `S_α` and `ν_α` in Subsection 3.1 of Dajani and Sanderson (arXiv:2301.08623):
`S_α^2` Lasota–Yorke BV inequality (`eVariationOn_pfOp2_le`), BV regularity of `L¹` fixed points,
local eventual ontoness (`S_locally_eventually_onto`), ergodicity (`ergodic_S_nuMeasure`),
uniqueness (`unique_acipm_S`), and uniform BV bound (`eVariationOn_fDensity_le`).
-/

public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology MeasureTheory
open scoped ENNReal Polynomial

/-! ### Lasota–Yorke BV inequality, LEO, ergodicity, and uniqueness of `nuMeasure α` -/

/-- The squared Perron–Frobenius operator `P_α^2 = P_α ∘ P_α`. -/
noncomputable def pfOp2 (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := pfOp α (pfOp α g) x

/-- Definitional unfolding lemma for `pfOp2`. -/
lemma pfOp2_def (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : pfOp2 α g x = pfOp α (pfOp α g) x := by rfl

private lemma eVariationOn_add_le (f₁ f₂ : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f₁ x + f₂ x) s ≤ eVariationOn f₁ s + eVariationOn f₂ s := by
  refine iSup_le fun ⟨n, ⟨u, hu, us⟩⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist (f₁ (u (i + 1)) + f₂ (u (i + 1))) (f₁ (u i) + f₂ (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f₁ (u (i + 1))) (f₁ (u i)) +
          edist (f₂ (u (i + 1))) (f₂ (u i))) := Finset.sum_le_sum fun i _ => by
        rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, eDist_eq_eNorm_sub,
          show (f₁ (u (i + 1)) + f₂ (u (i + 1))) - (f₁ (u i) + f₂ (u i)) =
            (f₁ (u (i + 1)) - f₁ (u i)) + (f₂ (u (i + 1)) - f₂ (u i)) by ring]
        exact eNorm_add_le _ _
    _ = (∑ i ∈ Finset.range n, edist (f₁ (u (i + 1))) (f₁ (u i))) +
        ∑ i ∈ Finset.range n, edist (f₂ (u (i + 1))) (f₂ (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f₁ s + eVariationOn f₂ s :=
        add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

private lemma eVariationOn_const_mul_le {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => c * f x) s ≤ ENNReal.ofReal c * eVariationOn f s := by
  refine iSup_le fun ⟨n, ⟨u, hu, us⟩⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist (c * f (u (i + 1))) (c * f (u i))
      = ENNReal.ofReal c * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← mul_sub, eNorm_mul, Real.eNorm_eq_ofReal hc]
    _ ≤ ENNReal.ofReal c * eVariationOn f s := mul_le_mul_right (eVariationOn.sum_le hu us) _

private lemma eVariationOn_indicator_le_of_mem {I s : Set ℝ} (hI : I.OrdConnected) (h : ℝ → ℝ)
    {z : ℝ} (hz : z ∈ I) :
    eVariationOn (I.indicator h) s ≤ 2 * eVariationOn h I + 2 * ‖h z‖ₑ := by
  classical
  refine iSup_le fun ⟨n, ⟨u, hu, _⟩⟩ => ?_
  let S_in := (Finset.range (n + 1)).filter fun i => u i ∈ I
  by_cases hne : S_in.Nonempty
  · set a := S_in.min' hne; set b := S_in.max' hne
    have ha_mem : a ∈ S_in := Finset.min'_mem S_in hne
    have hb_mem : b ∈ S_in := Finset.max'_mem S_in hne
    have haI : u a ∈ I := (Finset.mem_filter.mp ha_mem).2
    have hbI : u b ∈ I := (Finset.mem_filter.mp hb_mem).2
    have hab : a ≤ b := Finset.min'_le S_in b hb_mem
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1)
    have hmem_iff (i : ℕ) (hi : i ≤ n) : u i ∈ I ↔ a ≤ i ∧ i ≤ b :=
      ⟨fun h => ⟨Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩),
          Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)⟩,
        fun ⟨h1, h2⟩ => hI.out haI hbI ⟨hu h1, hu h2⟩⟩
    have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
        edist (I.indicator h (u (i + 1))) (I.indicator h (u i)) ≤
          (if i + 1 = a then ‖h (u a)‖ₑ else 0) +
          (if a ≤ i ∧ i < b then edist (h (u (i + 1))) (h (u i)) else 0) +
          (if i = b then ‖h (u b)‖ₑ else 0) := by
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hm1 := hmem_iff i hi_lt.le; have hm2 := hmem_iff (i + 1) hi_lt
      by_cases h1 : u i ∈ I <;> by_cases h2 : u (i + 1) ∈ I
      · have ⟨ha1, _⟩ := hm1.mp h1; have ⟨_, hb2⟩ := hm2.mp h2
        rw [indicator_of_mem h1, indicator_of_mem h2]
        simp only [show a ≤ i ∧ i < b from ⟨ha1, by omega⟩]
        exact le_trans le_add_self (le_add_right le_rfl)
      · have ⟨_, hb1⟩ := hm1.mp h1; have heq : i = b := by have := mt hm2.mpr h2; omega
        rw [indicator_of_mem h1, indicator_of_notMem h2, edist_zero_left, heq]
        simp only [↓reduceIte]; exact le_add_self
      · have ⟨ha2, _⟩ := hm2.mp h2; have heq : i + 1 = a := by have := mt hm1.mpr h1; omega
        rw [indicator_of_notMem h1, indicator_of_mem h2, edist_zero_right, heq]
        simp only [↓reduceIte]; exact le_trans (le_add_right le_rfl) (le_add_right le_rfl)
      · rw [indicator_of_notMem h1, indicator_of_notMem h2, edist_self]; exact zero_le
    set S_mid := ∑ j ∈ Finset.range (b - a), edist (h (u (a + (j + 1)))) (h (u (a + j)))
    have hsum_le : ∑ i ∈ Finset.range n, edist (I.indicator h (u (i + 1))) (I.indicator h (u i)) ≤
        ‖h (u a)‖ₑ + S_mid + ‖h (u b)‖ₑ := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · by_cases ha0 : 0 < a
        · rw [Finset.sum_eq_single (a - 1)
            (fun i _ hne => by simp only [show ¬(i + 1 = a) by omega, ↓reduceIte])
            (fun hnot => (hnot (Finset.mem_range.mpr (by omega))).elim)]
          simp only [show a - 1 + 1 = a by omega, ↓reduceIte, le_rfl]
        · rw [Finset.sum_eq_zero fun i _ => by simp [show i + 1 ≠ a by omega]]; exact zero_le
      · refine le_of_eq ?_
        have hflt : ∑ i ∈ Finset.range n,
            (if a ≤ i ∧ i < b then edist (h (u (i + 1))) (h (u i)) else 0) =
            ∑ i ∈ Finset.Ico a b, edist (h (u (i + 1))) (h (u i)) := by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hflt, Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_assoc]
      · by_cases hbn' : b < n
        · rw [Finset.sum_eq_single b (fun _ _ hne => by simp only [hne, ↓reduceIte])
            (fun hnot => (hnot (Finset.mem_range.mpr hbn')).elim)]
          simp only [↓reduceIte, le_rfl]
        · rw [Finset.sum_eq_zero fun i hi => by
            have := Finset.mem_range.mp hi; simp [show i ≠ b by omega]]; exact zero_le
    let um : ℕ → ℝ := fun k => u (a + min k (b - a))
    have hum_mono : Monotone um := fun _ _ h => hu (by omega)
    have hum_mem (k : ℕ) : um k ∈ I :=
      (hmem_iff (a + min k (b - a)) (by omega)).mpr ⟨by omega, by omega⟩
    have hSmid_eq : S_mid = ∑ j ∈ Finset.range (b - a), edist (h (um (j + 1))) (h (um j)) :=
      Finset.sum_congr rfl fun j hj => by
        have hjlt := Finset.mem_range.mp hj
        simp only [um, Nat.min_eq_left hjlt.le, Nat.min_eq_left (Nat.succ_le_of_lt hjlt)]
    have hSmid_le : S_mid ≤ eVariationOn h I := hSmid_eq ▸ eVariationOn.sum_le hum_mono hum_mem
    have htri (y : ℝ) : ‖h y‖ₑ ≤ edist (h y) (h z) + ‖h z‖ₑ := by
      simpa only [edist_zero_right] using edist_triangle (h y) (h z) 0
    have hfin_bound
        (h12 : edist (h (u a)) (h z) + S_mid + edist (h (u b)) (h z) ≤ 2 * eVariationOn h I) :
        ‖h (u a)‖ₑ + S_mid + ‖h (u b)‖ₑ ≤ 2 * eVariationOn h I + 2 * ‖h z‖ₑ :=
      calc ‖h (u a)‖ₑ + S_mid + ‖h (u b)‖ₑ
          ≤ (edist (h (u a)) (h z) + ‖h z‖ₑ) + S_mid + (edist (h (u b)) (h z) + ‖h z‖ₑ) :=
            add_le_add (add_le_add (htri (u a)) le_rfl) (htri (u b))
        _ = (edist (h (u a)) (h z) + S_mid + edist (h (u b)) (h z)) + (‖h z‖ₑ + ‖h z‖ₑ) := by ring
        _ ≤ 2 * eVariationOn h I + 2 * ‖h z‖ₑ := by
            rw [two_mul ‖h z‖ₑ]; exact add_le_add h12 le_rfl
    have hbound : ‖h (u a)‖ₑ + S_mid + ‖h (u b)‖ₑ ≤ 2 * eVariationOn h I + 2 * ‖h z‖ₑ := by
      rcases le_total z (u a) with hza | haz
      · let v : ℕ → ℝ := fun k => match k with | 0 => z | k + 1 => um k
        have hv_mono : Monotone v := fun i j hij => by
          cases i with
          | zero => cases j with
            | zero => exact le_rfl | succ j => exact hza.trans (hu (by omega))
          | succ i => cases j with | zero => omega | succ j => exact hum_mono (by omega)
        have hv_mem (k : ℕ) : v k ∈ I := by
          cases k with | zero => exact hz | succ k => exact hum_mem k
        have hstep : edist (h (u a)) (h z) + S_mid ≤ eVariationOn h I := by
          have hvsum := eVariationOn.sum_le (f := h) (n := b - a + 1) hv_mono hv_mem
          rw [Finset.sum_range_succ'] at hvsum
          have h1 : v 1 = u a := by simp [v, um]
          rw [show v 0 = z from rfl, h1, add_comm, ← hSmid_eq] at hvsum; exact hvsum
        exact hfin_bound ((add_le_add hstep (eVariationOn.edist_le h hbI hz)).trans_eq
          (two_mul _).symm)
      · rcases le_total (u b) z with hbz | hzb
        · let v : ℕ → ℝ := fun k => if k ≤ b - a then um k else z
          have hv_mono : Monotone v := fun i j hij => by
            simp only [v]; split_ifs <;>
              first | exact hum_mono hij | exact (hu (by omega)).trans hbz | omega | exact le_rfl
          have hv_mem (k : ℕ) : v k ∈ I := by
            simp only [v]; split_ifs <;> [exact hum_mem k; exact hz]
          have hstep : S_mid + edist (h (u b)) (h z) ≤ eVariationOn h I := by
            have hvsum := eVariationOn.sum_le (f := h) (n := b - a + 1) hv_mono hv_mem
            rw [Finset.sum_range_succ] at hvsum
            have hlast : edist (h (v (b - a + 1))) (h (v (b - a))) = edist (h (u b)) (h z) := by
              simp only [v, show ¬(b - a + 1 ≤ b - a) by omega, le_rfl, ↓reduceIte, um, min_self,
                show a + (b - a) = b by omega, edist_comm]
            have hfirst : ∑ j ∈ Finset.range (b - a), edist (h (v (j + 1))) (h (v j)) = S_mid := by
              rw [hSmid_eq]; refine Finset.sum_congr rfl fun j hj => ?_
              have hjlt := Finset.mem_range.mp hj
              simp only [v, hjlt.le, Nat.succ_le_of_lt hjlt, ↓reduceIte]
            rw [hfirst, hlast] at hvsum; exact hvsum
          exact hfin_bound ((add_assoc _ _ _).trans_le
            ((add_le_add (eVariationOn.edist_le h haI hz) hstep).trans_eq (two_mul _).symm))
        · let w : ℕ → ℝ := fun k => match k with | 0 => u a | 1 => z | _ + 2 => u b
          have hw_mono : Monotone w := fun i j hij => by
            rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp only [w]
            all_goals first | exact le_rfl | exact haz | exact hzb | exact (haz.trans hzb) | omega
          have hw_mem (k : ℕ) : w k ∈ I := by rcases k with _ | _ | k <;> simp [w, haI, hz, hbI]
          have h3 : edist (h (u a)) (h z) + edist (h (u b)) (h z) ≤ eVariationOn h I := by
            have hwsum := eVariationOn.sum_le (f := h) (n := 2) hw_mono hw_mem
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, w] at hwsum
            simpa only [edist_comm (h z) (h (u a))] using hwsum
          exact hfin_bound ((by ring : edist (h (u a)) (h z) + S_mid + edist (h (u b)) (h z) =
            (edist (h (u a)) (h z) + edist (h (u b)) (h z)) + S_mid).trans_le
            ((add_le_add h3 hSmid_le).trans_eq (two_mul _).symm))
    exact hsum_le.trans hbound
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 (i : ℕ) (hi : i ≤ n) : u i ∉ I := fun hm => by
      have : i ∈ S_in := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩
      rw [hne] at this; exact Finset.notMem_empty i this
    rw [Finset.sum_eq_zero fun i hi => by
      have hlt := Finset.mem_range.mp hi
      rw [indicator_of_notMem (h0 (i + 1) hlt), indicator_of_notMem (h0 i hlt.le), edist_self]]
    exact zero_le

private lemma eVariationOn_indicator_comp_le {I L : Set ℝ} {φ g : ℝ → ℝ}
    (hI : I.OrdConnected) (hL : MeasurableSet L) (hφ : MonotoneOn φ I) (himg : φ '' I = L)
    (hLvol : ENNReal.ofReal (1 / β ^ 3) ≤ volume L) (hLtop : volume L ≠ ⊤) :
    eVariationOn (I.indicator (fun y => g (φ y))) (Icc (-1 : ℝ) 1) ≤
      2 * eVariationOn g L + ENNReal.ofReal (2 * β ^ 3) * ∫⁻ y in L, ‖g y‖ₑ := by
  set C := eVariationOn (I.indicator (fun y => g (φ y))) (Icc (-1 : ℝ) 1)
  have hvar : eVariationOn (fun y => g (φ y)) I = eVariationOn g L :=
    himg ▸ eVariationOn.comp_eq_of_monotoneOn g φ hφ
  have hpt (y : ℝ) (hy : y ∈ L) : C ≤ 2 * eVariationOn g L + 2 * ‖g y‖ₑ := by
    rw [← himg] at hy; obtain ⟨x, hxI, rfl⟩ := hy
    simpa only [hvar] using eVariationOn_indicator_le_of_mem hI (fun z => g (φ z)) hxI
  have hLpos : volume L ≠ 0 := ((ENNReal.ofReal_pos.mpr (by positivity [β_pos])).trans_le hLvol).ne'
  have hint : C * volume L ≤ (2 * eVariationOn g L) * volume L + 2 * ∫⁻ y in L, ‖g y‖ₑ :=
    calc C * volume L = ∫⁻ _ in L, C := (setLIntegral_const L C).symm
      _ ≤ ∫⁻ y in L, (2 * eVariationOn g L + 2 * ‖g y‖ₑ) :=
          lintegral_mono_ae ((ae_restrict_mem hL).mono hpt)
      _ = (2 * eVariationOn g L) * volume L + 2 * ∫⁻ y in L, ‖g y‖ₑ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ (by norm_num)]
  have hinv : (volume L)⁻¹ ≤ ENNReal.ofReal (β ^ 3) :=
    (ENNReal.inv_le_inv.mpr hLvol).trans_eq
      (by rw [← ENNReal.ofReal_inv_of_pos (by positivity [β_pos]), one_div, inv_inv])
  calc C = C * volume L * (volume L)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hLpos hLtop, mul_one]
    _ ≤ ((2 * eVariationOn g L) * volume L + 2 * ∫⁻ y in L, ‖g y‖ₑ) * (volume L)⁻¹ :=
        mul_le_mul_left hint _
    _ = 2 * eVariationOn g L + (2 * (volume L)⁻¹) * ∫⁻ y in L, ‖g y‖ₑ := by
        rw [add_mul, mul_assoc, ENNReal.mul_inv_cancel hLpos hLtop, mul_one]; ring
    _ ≤ 2 * eVariationOn g L + ENNReal.ofReal (2 * β ^ 3) * ∫⁻ y in L, ‖g y‖ₑ := by
        refine add_le_add le_rfl (mul_le_mul_left ?_ _)
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; exact mul_le_mul_right hinv 2

private lemma pfOp2_eq_on_Icc {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (g : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    pfOp2 α g x = (1 / β ^ 2) * (
      (Icc (-1 : ℝ) 1).indicator (fun y => g (y / β ^ 2)) x +
      (Ico (β * (α - β)) (β * (α - 1))).indicator (fun y => g ((y - α * β) / β ^ 2)) x +
      (Ioc (β * (1 - α)) (β * (β - α))).indicator (fun y => g ((y + α * β) / β ^ 2)) x +
      (Ico (α - β) (α - 1)).indicator (fun y => g ((y - α) / β ^ 2)) x +
      (Ioc (1 - α) (β - α)).indicator (fun y => g ((y + α) / β ^ 2)) x) := by
  have hβ1 : β * (1 / β) = 1 := mul_one_div_cancel β_ne_zero
  have h0_mem : x / β ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ β_pos).mpr (by linarith [hx.1, one_lt_β]),
      (div_le_iff₀ β_pos).mpr (by linarith [hx.2, one_lt_β])⟩
  have ht0 : pfOp α g (x / β) = (1 / β) * (
      (Icc (-1 : ℝ) 1).indicator (fun y => g (y / β ^ 2)) x +
      (Ico (β * (α - β)) (β * (α - 1))).indicator (fun y => g ((y - α * β) / β ^ 2)) x +
      (Ioc (β * (1 - α)) (β * (β - α))).indicator (fun y => g ((y + α * β) / β ^ 2)) x) := by
    rw [pfOp_def]; congr 1
    rw [indicator_of_mem h0_mem, indicator_of_mem hx, div_div, ← sq]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · have hiff : x / β ∈ Ico (α - β) (α - 1) ↔ x ∈ Ico (β * (α - β)) (β * (α - 1)) := by
        simp only [mem_Ico, le_div_iff₀ β_pos, div_lt_iff₀ β_pos, mul_comm _ β]
      by_cases h : x ∈ Ico (β * (α - β)) (β * (α - 1))
      · rw [indicator_of_mem (hiff.mpr h), indicator_of_mem h]; congr 1
        have hβ := β_ne_zero; field_simp
      · rw [indicator_of_notMem (mt hiff.mp h), indicator_of_notMem h]
    · have hiff : x / β ∈ Ioc (1 - α) (β - α) ↔ x ∈ Ioc (β * (1 - α)) (β * (β - α)) := by
        simp only [mem_Ioc, lt_div_iff₀ β_pos, div_le_iff₀ β_pos, mul_comm _ β]
      by_cases h : x ∈ Ioc (β * (1 - α)) (β * (β - α))
      · rw [indicator_of_mem (hiff.mpr h), indicator_of_mem h]; congr 1
        have hβ := β_ne_zero; field_simp
      · rw [indicator_of_notMem (mt hiff.mp h), indicator_of_notMem h]
  have htn : (Ico (α - β) (α - 1)).indicator (fun y => pfOp α g ((y - α) / β)) x =
      (1 / β) * (Ico (α - β) (α - 1)).indicator (fun y => g ((y - α) / β ^ 2)) x := by
    by_cases h : x ∈ Ico (α - β) (α - 1)
    · rw [indicator_of_mem h, indicator_of_mem h, pfOp_def]
      have h1 : (x - α) / β ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ β_pos).mpr (by linarith [h.1]),
        (div_le_iff₀ β_pos).mpr (by linarith [h.2, one_lt_β])⟩
      have hlt : (x - α) / β < -(1 / β) := (div_lt_iff₀ β_pos).mpr (by linarith [h.2, hβ1])
      rw [indicator_of_mem h1,
        indicator_of_notMem (fun hm : _ ∈ Ico _ _ => by linarith [hm.1, hα.1, inv_β_eq]),
        indicator_of_notMem (fun hm : _ ∈ Ioc _ _ => by linarith [hm.1, hα.2, inv_β_eq]),
        add_zero, add_zero, div_div, ← sq]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  have htp : (Ioc (1 - α) (β - α)).indicator (fun y => pfOp α g ((y + α) / β)) x =
      (1 / β) * (Ioc (1 - α) (β - α)).indicator (fun y => g ((y + α) / β ^ 2)) x := by
    by_cases h : x ∈ Ioc (1 - α) (β - α)
    · rw [indicator_of_mem h, indicator_of_mem h, pfOp_def]
      have h1 : (x + α) / β ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ β_pos).mpr
        (by linarith [h.1, one_lt_β]), (div_le_iff₀ β_pos).mpr (by linarith [h.2])⟩
      have hgt : 1 / β < (x + α) / β := (lt_div_iff₀ β_pos).mpr (by linarith [h.1, hβ1])
      rw [indicator_of_mem h1,
        indicator_of_notMem (fun hm : _ ∈ Ico _ _ => by linarith [hm.2, hα.2, inv_β_eq]),
        indicator_of_notMem (fun hm : _ ∈ Ioc _ _ => by linarith [hm.2, hα.1, inv_β_eq]),
        add_zero, add_zero, div_div, ← sq]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [pfOp2_def, pfOp_def, indicator_of_mem hx, ht0, htn, htp]; have hβ := β_ne_zero; field_simp

private lemma eVariationOn_add5_le (f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) s ≤
      eVariationOn f₁ s + eVariationOn f₂ s + eVariationOn f₃ s +
        eVariationOn f₄ s + eVariationOn f₅ s := by
  calc eVariationOn (fun x => (f₁ x + f₂ x + f₃ x + f₄ x) + f₅ x) s
      ≤ eVariationOn (fun x => f₁ x + f₂ x + f₃ x + f₄ x) s + eVariationOn f₅ s :=
        eVariationOn_add_le (fun x => f₁ x + f₂ x + f₃ x + f₄ x) f₅ s
    _ ≤ (eVariationOn (fun x => f₁ x + f₂ x + f₃ x) s + eVariationOn f₄ s) + eVariationOn f₅ s :=
        add_le_add (eVariationOn_add_le (fun x => f₁ x + f₂ x + f₃ x) f₄ s) le_rfl
    _ ≤ ((eVariationOn (fun x => f₁ x + f₂ x) s + eVariationOn f₃ s) + eVariationOn f₄ s) +
          eVariationOn f₅ s :=
        add_le_add (add_le_add (eVariationOn_add_le (fun x => f₁ x + f₂ x) f₃ s) le_rfl) le_rfl
    _ ≤ _ := add_le_add
        (add_le_add (add_le_add (eVariationOn_add_le f₁ f₂ s) le_rfl) le_rfl) le_rfl

/-- Lasota–Yorke bounded-variation inequality for `P_α^2` on `[-1, 1]`. -/
theorem eVariationOn_pfOp2_le {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (g : ℝ → ℝ) :
    eVariationOn (pfOp2 α g) (Icc (-1 : ℝ) 1) ≤
      ENNReal.ofReal (2 / β ^ 2) * eVariationOn g (Icc (-1 : ℝ) 1) +
      ENNReal.ofReal (2 * β) * ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ := by
  have hβp2 : 0 < β ^ 2 := pow_pos β_pos 2
  have hβp3 : 0 < β ^ 3 := pow_pos β_pos 3
  have hβ2_eq : 1 / β - 1 / β ^ 2 = 1 / β ^ 3 := by have h := β_ne_zero; field_simp; linarith [β_sq]
  have hβ12 : 1 - 1 / β = 1 / β ^ 2 := by linarith [inv_β_add_inv_β_sq]
  have hle_b23 : 1 / β ^ 3 ≤ 1 / β ^ 2 := one_div_le_one_div_of_le hβp2 (by nlinarith [one_lt_β])
  have hord : -(1 : ℝ) < -(1 / β) ∧ -(1 / β) < -(1 / β ^ 2) ∧ -(1 / β ^ 2) < 1 / β ^ 2 ∧
      1 / β ^ 2 < 1 / β ∧ 1 / β < 1 := by
    have h1 : 0 < 1 / β ^ 2 := by positivity
    have h2 : 0 < 1 / β ^ 3 := by positivity
    exact ⟨by linarith [inv_β_lt_one], by linarith, by linarith, by linarith, inv_β_lt_one⟩
  set L1 : Set ℝ := Ico (-1 : ℝ) (-(1 / β))
  set L2 : Set ℝ := Ico (-(1 / β)) (-(1 / β ^ 2))
  set L3 : Set ℝ := Icc (-(1 / β ^ 2)) (1 / β ^ 2)
  set L4 : Set ℝ := Ioc (1 / β ^ 2) (1 / β)
  set L5 : Set ℝ := Ioc (1 / β) 1
  have himg (c a b : ℝ) : (fun y : ℝ => (y - c) / β ^ 2) '' Ico a b =
      Ico ((a - c) / β ^ 2) ((b - c) / β ^ 2) := by
    ext z; simp only [mem_image, mem_Ico]
    refine ⟨fun ⟨y, ⟨h1, h2⟩, hy⟩ => hy ▸ ⟨div_le_div_of_nonneg_right (by linarith) hβp2.le,
        div_lt_div_of_pos_right (by linarith) hβp2⟩,
      fun ⟨h1, h2⟩ => ⟨β ^ 2 * z + c, ⟨by linarith [(div_le_iff₀ hβp2).mp h1],
        by linarith [(lt_div_iff₀ hβp2).mp h2]⟩, by have hβ := β_ne_zero; field_simp; ring⟩⟩
  have himg_oc (c a b : ℝ) : (fun y : ℝ => (y + c) / β ^ 2) '' Ioc a b =
      Ioc ((a + c) / β ^ 2) ((b + c) / β ^ 2) := by
    ext z; simp only [mem_image, mem_Ioc]
    refine ⟨fun ⟨y, ⟨h1, h2⟩, hy⟩ => hy ▸ ⟨div_lt_div_of_pos_right (by linarith) hβp2,
        div_le_div_of_nonneg_right (by linarith) hβp2.le⟩,
      fun ⟨h1, h2⟩ => ⟨β ^ 2 * z - c, ⟨by linarith [(div_lt_iff₀ hβp2).mp h1],
        by linarith [(le_div_iff₀ hβp2).mp h2]⟩, by have hβ := β_ne_zero; field_simp; ring⟩⟩
  have himg_cc : (fun y : ℝ => y / β ^ 2) '' Icc (-1 : ℝ) 1 = L3 := by
    ext z; simp only [mem_image, mem_Icc, L3]
    refine ⟨fun ⟨y, ⟨h1, h2⟩, hy⟩ => hy ▸
        ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right h1 hβp2.le,
          div_le_div_of_nonneg_right h2 hβp2.le⟩,
      fun ⟨h1, h2⟩ => ⟨β ^ 2 * z, ⟨by
        have h1' : (-1 : ℝ) / β ^ 2 ≤ z := by linarith [neg_div (β ^ 2) (1 : ℝ)]
        linarith [(div_le_iff₀ hβp2).mp h1'],
      by linarith [(le_div_iff₀ hβp2).mp h2]⟩, by have hβ := β_ne_zero; field_simp⟩⟩
  have hmono_sub (c : ℝ) (I : Set ℝ) : MonotoneOn (fun y : ℝ => (y - c) / β ^ 2) I :=
    fun _ _ _ _ h => div_le_div_of_nonneg_right (by linarith) hβp2.le
  have hmono_add (c : ℝ) (I : Set ℝ) : MonotoneOn (fun y : ℝ => (y + c) / β ^ 2) I :=
    fun _ _ _ _ h => div_le_div_of_nonneg_right (by linarith) hβp2.le
  have hb_ico {a b u v c : ℝ} {L : Set ℝ} (hL : L = Ico u v)
      (hu : (a - c) / β ^ 2 = u) (hv : (b - c) / β ^ 2 = v) (hlen : 1 / β ^ 3 ≤ v - u) :
      eVariationOn ((Ico a b).indicator (fun y => g ((y - c) / β ^ 2))) (Icc (-1 : ℝ) 1) ≤
        2 * eVariationOn g L + ENNReal.ofReal (2 * β ^ 3) * ∫⁻ y in L, ‖g y‖ₑ :=
    eVariationOn_indicator_comp_le ordConnected_Ico (hL ▸ measurableSet_Ico) (hmono_sub c _)
      (by rw [himg, hL, hu, hv]) (by rw [hL, Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal hlen)
      (by rw [hL, Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hb_ioc {a b u v c : ℝ} {L : Set ℝ} (hL : L = Ioc u v)
      (hu : (a + c) / β ^ 2 = u) (hv : (b + c) / β ^ 2 = v) (hlen : 1 / β ^ 3 ≤ v - u) :
      eVariationOn ((Ioc a b).indicator (fun y => g ((y + c) / β ^ 2))) (Icc (-1 : ℝ) 1) ≤
        2 * eVariationOn g L + ENNReal.ofReal (2 * β ^ 3) * ∫⁻ y in L, ‖g y‖ₑ :=
    eVariationOn_indicator_comp_le ordConnected_Ioc (hL ▸ measurableSet_Ioc) (hmono_add c _)
      (by rw [himg_oc, hL, hu, hv])
      (by rw [hL, Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal hlen)
      (by rw [hL, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hb3 := eVariationOn_indicator_comp_le (I := Icc (-1 : ℝ) 1) (L := L3) (g := g)
    ordConnected_Icc measurableSet_Icc (fun _ _ _ _ h => div_le_div_of_nonneg_right h hβp2.le)
    himg_cc (by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith [hord.2.2.1]))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hb1 : eVariationOn ((Ico (β * (α - β)) (β * (α - 1))).indicator
      (fun y => g ((y - α * β) / β ^ 2))) (Icc (-1 : ℝ) 1) ≤
      2 * eVariationOn g L1 + ENNReal.ofReal (2 * β ^ 3) * ∫⁻ y in L1, ‖g y‖ₑ :=
    hb_ico rfl (by have h := β_ne_zero; field_simp; ring)
      (by have h := β_ne_zero; field_simp; ring) (by linarith)
  have hb5 : eVariationOn ((Ioc (β * (1 - α)) (β * (β - α))).indicator
      (fun y => g ((y + α * β) / β ^ 2))) (Icc (-1 : ℝ) 1) ≤
      2 * eVariationOn g L5 + ENNReal.ofReal (2 * β ^ 3) * ∫⁻ y in L5, ‖g y‖ₑ :=
    hb_ioc rfl (by have h := β_ne_zero; field_simp; ring)
      (by have h := β_ne_zero; field_simp; ring) (by linarith)
  have hb2 : eVariationOn ((Ico (α - β) (α - 1)).indicator
      (fun y => g ((y - α) / β ^ 2))) (Icc (-1 : ℝ) 1) ≤
      2 * eVariationOn g L2 + ENNReal.ofReal (2 * β ^ 3) * ∫⁻ y in L2, ‖g y‖ₑ :=
    hb_ico rfl (by have h := β_ne_zero; field_simp; ring) (by ring) (by linarith)
  have hb4 : eVariationOn ((Ioc (1 - α) (β - α)).indicator
      (fun y => g ((y + α) / β ^ 2))) (Icc (-1 : ℝ) 1) ≤
      2 * eVariationOn g L4 + ENNReal.ofReal (2 * β ^ 3) * ∫⁻ y in L4, ‖g y‖ₑ :=
    hb_ioc rfl (by ring) (by have h := β_ne_zero; field_simp; ring) (by linarith)
  have hsub5 : L1 ∪ L2 ∪ L3 ∪ L4 ∪ L5 ⊆ Icc (-1 : ℝ) 1 := fun x hx => by
    simp only [L1, L2, L3, L4, L5, mem_union, mem_Ico, mem_Icc, mem_Ioc] at hx ⊢
    rcases hx with (((h | h) | h) | h) | h <;> constructor <;> linarith
  have hvar_sum : eVariationOn g L1 + eVariationOn g L2 + eVariationOn g L3 +
      eVariationOn g L4 + eVariationOn g L5 ≤ eVariationOn g (Icc (-1 : ℝ) 1) := by
    have h12 := eVariationOn.add_le_union g (s := L1) (t := L2) fun _ h1 _ h2 => h1.2.le.trans h2.1
    have h123 := eVariationOn.add_le_union g (s := L1 ∪ L2) (t := L3) fun _ h1 _ h2 => by
      simp only [L1, L2, L3, mem_union, mem_Ico, mem_Icc] at h1 h2
      rcases h1 with h | h <;> linarith
    have h1234 := eVariationOn.add_le_union g (s := L1 ∪ L2 ∪ L3) (t := L4) fun _ h1 _ h2 => by
      simp only [L1, L2, L3, L4, mem_union, mem_Ico, mem_Icc, mem_Ioc] at h1 h2
      rcases h1 with (h | h) | h <;> linarith
    have h12345 := eVariationOn.add_le_union g (s := L1 ∪ L2 ∪ L3 ∪ L4) (t := L5)
      fun _ h1 _ h2 => by
        simp only [L1, L2, L3, L4, L5, mem_union, mem_Ico, mem_Icc, mem_Ioc] at h1 h2
        rcases h1 with ((h | h) | h) | h <;> linarith
    calc eVariationOn g L1 + eVariationOn g L2 + eVariationOn g L3 +
          eVariationOn g L4 + eVariationOn g L5
        ≤ eVariationOn g (L1 ∪ L2) + eVariationOn g L3 +
            eVariationOn g L4 + eVariationOn g L5 := by gcongr
      _ ≤ eVariationOn g (L1 ∪ L2 ∪ L3) + eVariationOn g L4 + eVariationOn g L5 := by gcongr
      _ ≤ eVariationOn g (L1 ∪ L2 ∪ L3 ∪ L4) + eVariationOn g L5 := by gcongr
      _ ≤ eVariationOn g (L1 ∪ L2 ∪ L3 ∪ L4 ∪ L5) := h12345
      _ ≤ eVariationOn g (Icc (-1 : ℝ) 1) := eVariationOn.mono g hsub5
  have hlin_sum : (∫⁻ x in L1, ‖g x‖ₑ) + (∫⁻ x in L2, ‖g x‖ₑ) + (∫⁻ x in L3, ‖g x‖ₑ) +
      (∫⁻ x in L4, ‖g x‖ₑ) + (∫⁻ x in L5, ‖g x‖ₑ) ≤ ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ := by
    have hl12 : (∫⁻ x in L1, ‖g x‖ₑ) + (∫⁻ x in L2, ‖g x‖ₑ) = ∫⁻ x in L1 ∪ L2, ‖g x‖ₑ :=
      (lintegral_union measurableSet_Ico (disjoint_left.mpr fun _ h1 h2 => by
        simp only [L1, mem_Ico] at h1 h2; linarith)).symm
    have hl123 : (∫⁻ x in L1 ∪ L2, ‖g x‖ₑ) + (∫⁻ x in L3, ‖g x‖ₑ) =
        ∫⁻ x in L1 ∪ L2 ∪ L3, ‖g x‖ₑ :=
      (lintegral_union measurableSet_Icc (disjoint_left.mpr fun _ h1 h2 => by
        simp only [L1, L2, mem_union, mem_Ico, mem_Icc] at h1 h2
        rcases h1 with h | h <;> linarith)).symm
    have hl1234 : (∫⁻ x in L1 ∪ L2 ∪ L3, ‖g x‖ₑ) + (∫⁻ x in L4, ‖g x‖ₑ) =
        ∫⁻ x in L1 ∪ L2 ∪ L3 ∪ L4, ‖g x‖ₑ :=
      (lintegral_union measurableSet_Ioc (disjoint_left.mpr fun _ h1 h2 => by
        simp only [L1, L2, L3, mem_union, mem_Ico, mem_Icc, mem_Ioc] at h1 h2
        rcases h1 with (h | h) | h <;> linarith)).symm
    have hl12345 : (∫⁻ x in L1 ∪ L2 ∪ L3 ∪ L4, ‖g x‖ₑ) + (∫⁻ x in L5, ‖g x‖ₑ) =
        ∫⁻ x in L1 ∪ L2 ∪ L3 ∪ L4 ∪ L5, ‖g x‖ₑ :=
      (lintegral_union measurableSet_Ioc (disjoint_left.mpr fun _ h1 h2 => by
        simp only [L1, L2, L3, L4, mem_union, mem_Ico, mem_Icc, mem_Ioc] at h1 h2
        rcases h1 with ((h | h) | h) | h <;> linarith)).symm
    rw [hl12, hl123, hl1234, hl12345]
    exact lintegral_mono_set hsub5
  rw [eVariationOn.eq_of_eqOn (fun _ hx => pfOp2_eq_on_Icc hα g hx)]
  refine (eVariationOn_const_mul_le (by positivity [β_pos]) _ _).trans ?_
  have h5 : eVariationOn (fun x =>
      (Icc (-1 : ℝ) 1).indicator (fun y => g (y / β ^ 2)) x +
      (Ico (β * (α - β)) (β * (α - 1))).indicator (fun y => g ((y - α * β) / β ^ 2)) x +
      (Ioc (β * (1 - α)) (β * (β - α))).indicator (fun y => g ((y + α * β) / β ^ 2)) x +
      (Ico (α - β) (α - 1)).indicator (fun y => g ((y - α) / β ^ 2)) x +
      (Ioc (1 - α) (β - α)).indicator (fun y => g ((y + α) / β ^ 2)) x) (Icc (-1 : ℝ) 1) ≤
      2 * eVariationOn g (Icc (-1 : ℝ) 1) +
        ENNReal.ofReal (2 * β ^ 3) * ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ := by
    have htri5 := eVariationOn_add5_le
      ((Icc (-1 : ℝ) 1).indicator (fun y => g (y / β ^ 2)))
      ((Ico (β * (α - β)) (β * (α - 1))).indicator (fun y => g ((y - α * β) / β ^ 2)))
      ((Ioc (β * (1 - α)) (β * (β - α))).indicator (fun y => g ((y + α * β) / β ^ 2)))
      ((Ico (α - β) (α - 1)).indicator (fun y => g ((y - α) / β ^ 2)))
      ((Ioc (1 - α) (β - α)).indicator (fun y => g ((y + α) / β ^ 2))) (Icc (-1 : ℝ) 1)
    have hsum5 := add_le_add (add_le_add (add_le_add (add_le_add hb3 hb1) hb5) hb2) hb4
    calc _ ≤ _ := htri5.trans hsum5
      _ = 2 * (eVariationOn g L1 + eVariationOn g L2 + eVariationOn g L3 +
            eVariationOn g L4 + eVariationOn g L5) +
          ENNReal.ofReal (2 * β ^ 3) * ((∫⁻ y in L1, ‖g y‖ₑ) + (∫⁻ y in L2, ‖g y‖ₑ) +
            (∫⁻ y in L3, ‖g y‖ₑ) + (∫⁻ y in L4, ‖g y‖ₑ) + (∫⁻ y in L5, ‖g y‖ₑ)) := by ring
      _ ≤ 2 * eVariationOn g (Icc (-1 : ℝ) 1) +
          ENNReal.ofReal (2 * β ^ 3) * ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ := by gcongr
  calc _ ≤ ENNReal.ofReal (1 / β ^ 2) * (2 * eVariationOn g (Icc (-1 : ℝ) 1) +
        ENNReal.ofReal (2 * β ^ 3) * ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ) := mul_le_mul_right h5 _
    _ = ENNReal.ofReal (2 / β ^ 2) * eVariationOn g (Icc (-1 : ℝ) 1) +
        ENNReal.ofReal (2 * β) * ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by positivity [β_pos]),
          ← ENNReal.ofReal_mul (by positivity [β_pos]),
          show (1 / β ^ 2) * 2 = 2 / β ^ 2 by ring,
          show (1 / β ^ 2) * (2 * β ^ 3) = 2 * β by have hβ := β_ne_zero; field_simp]

private lemma pfOp2_iterate_props {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    (∀ k g, Measurable g → Measurable ((pfOp2 α)^[k] g)) ∧
    (∀ k g, Measurable g →
      ∫⁻ x in Icc (-1 : ℝ) 1, ‖(pfOp2 α)^[k] g x‖ₑ ≤ ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ) ∧
    (∀ k f g, (pfOp2 α)^[k] (fun x => f x - g x) =
      fun x => (pfOp2 α)^[k] f x - (pfOp2 α)^[k] g x) ∧
    (∀ k f g, f =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g →
      (pfOp2 α)^[k] f =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] (pfOp2 α)^[k] g) := by
  have hm1 (g : ℝ → ℝ) (hg : Measurable g) : Measurable (pfOp2 α g) :=
    measurable_pfOp α (measurable_pfOp α hg)
  have hl1 (g : ℝ → ℝ) (hg : Measurable g) :
      ∫⁻ x in Icc (-1 : ℝ) 1, ‖pfOp2 α g x‖ₑ ≤ ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ :=
    (lintegral_enorm_pfOp_le hα (measurable_pfOp α hg)).trans (lintegral_enorm_pfOp_le hα hg)
  have hs1 (f g : ℝ → ℝ) :
      pfOp2 α (fun x => f x - g x) = fun x => pfOp2 α f x - pfOp2 α g x := by
    ext x; simp only [pfOp2_def]; rw [funext (pfOp_sub α f g), pfOp_sub]
  have hc1 (f g : ℝ → ℝ) (h : f =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g) :
      pfOp2 α f =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] pfOp2 α g := pfOp_congr_ae (pfOp_congr_ae h)
  have hmk : ∀ k g, Measurable g → Measurable ((pfOp2 α)^[k] g) := fun k => by
    induction k with
    | zero => exact fun _ hg => hg
    | succ k ih => exact fun g hg => Function.iterate_succ_apply' _ _ _ ▸ hm1 _ (ih g hg)
  refine ⟨hmk, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · induction k with
    | zero => exact fun _ _ => le_rfl
    | succ k ih => intro g hg; exact Function.iterate_succ_apply' _ _ _ ▸
        (hl1 _ (hmk k g hg)).trans (ih g hg)
  · induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih => intro f g; simp only [Function.iterate_succ_apply', ih f g, hs1]
  · induction k with
    | zero => exact fun _ _ h => h
    | succ k ih => intro f g h; simp only [Function.iterate_succ_apply']; exact hc1 _ _ (ih f g h)

private lemma eVariationOn_pfOp2_iterate_le {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {g : ℝ → ℝ}
    (hg : Measurable g) (k : ℕ) :
    eVariationOn ((pfOp2 α)^[k] g) (Icc (-1 : ℝ) 1) ≤
      ENNReal.ofReal ((2 / β ^ 2) ^ k) * eVariationOn g (Icc (-1 : ℝ) 1) +
      ENNReal.ofReal (2 * β / (1 - 2 / β ^ 2)) * ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ := by
  have hr_lt : 2 / β ^ 2 < 1 :=
    (div_lt_one (pow_pos β_pos 2)).mpr (by rw [β_sq]; linarith [one_lt_β])
  have h1r : 0 < 1 - 2 / β ^ 2 := sub_pos.mpr hr_lt
  obtain ⟨_, hl, _, _⟩ := pfOp2_iterate_props hα
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (eVariationOn_pfOp2_le hα _).trans ?_
    calc _ ≤ ENNReal.ofReal (2 / β ^ 2) * (ENNReal.ofReal ((2 / β ^ 2) ^ k) *
            eVariationOn g (Icc (-1 : ℝ) 1) +
            ENNReal.ofReal (2 * β / (1 - 2 / β ^ 2)) * ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ) +
          ENNReal.ofReal (2 * β) * ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ :=
          add_le_add (mul_le_mul_right ih _) (mul_le_mul_right (hl k g hg) _)
      _ = (ENNReal.ofReal (2 / β ^ 2) * ENNReal.ofReal ((2 / β ^ 2) ^ k)) *
            eVariationOn g (Icc (-1 : ℝ) 1) +
          (ENNReal.ofReal (2 / β ^ 2) * ENNReal.ofReal (2 * β / (1 - 2 / β ^ 2)) +
            ENNReal.ofReal (2 * β)) * ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ := by ring
      _ = _ := by
          have hfrac : (2 / β ^ 2) * (2 * β / (1 - 2 / β ^ 2)) + 2 * β =
              2 * β / (1 - 2 / β ^ 2) := by
            rw [eq_div_iff h1r.ne', add_mul, mul_assoc, div_mul_cancel₀ _ h1r.ne']; ring
          rw [← ENNReal.ofReal_mul (by positivity [β_pos]), ← pow_succ',
            ← ENNReal.ofReal_mul (by positivity [β_pos]),
            ← ENNReal.ofReal_add (by positivity [β_pos, h1r]) (by positivity [β_pos]), hfrac]

private lemma boundedVariationOn_poly (p : ℝ[X]) :
    BoundedVariationOn (fun x => p.eval x) (Icc (-1 : ℝ) 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp, hq⟩) (eVariationOn_add_le _ _ _)
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have hpow (k : ℕ) : BoundedVariationOn (fun x : ℝ => x ^ k) (Icc (-1 : ℝ) 1) := by
      induction k with
      | zero => simp [BoundedVariationOn, eVariationOn.constant_on]
      | succ k ih =>
        have : (fun x : ℝ => x ^ (k + 1)) = fun x => x ^ k * x := by ext x; rw [pow_succ]
        rw [this]; exact ih.mul (BoundedVariationOn.id_Icc (-1) 1)
    exact (by simp [BoundedVariationOn, eVariationOn.constant_on] :
      BoundedVariationOn (fun _ : ℝ => a) (Icc (-1 : ℝ) 1)).mul (hpow n)

private lemma exists_ae_bv_of_pfOp_fixed {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {g : ℝ → ℝ}
    (hg_m : Measurable g) (hg_i : IntegrableOn g (Icc (-1 : ℝ) 1) volume)
    (hfix : pfOp α g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g) :
    ∃ E ⊆ Ico (-1 : ℝ) 1, volume (Icc (-1 : ℝ) 1 \ E) = 0 ∧ eVariationOn g E < ⊤ := by
  have hr_pos : 0 < 2 / β ^ 2 := by positivity [β_pos]
  have hr_lt : 2 / β ^ 2 < 1 :=
    (div_lt_one (pow_pos β_pos 2)).mpr (by rw [β_sq]; linarith [one_lt_β])
  have h1r : 0 < 1 - 2 / β ^ 2 := sub_pos.mpr hr_lt
  obtain ⟨hm2, hl2, hs2, hc2⟩ := pfOp2_iterate_props hα
  have hfix2 (k : ℕ) : (pfOp2 α)^[k] g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g := by
    have h1 : pfOp2 α g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g := (pfOp_congr_ae hfix).trans hfix
    induction k with
    | zero => exact EventuallyEq.rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hc2 1 _ _ ih).trans h1
  have happrox (n : ℕ) : ∃ p : ℝ[X],
      ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x - p.eval x‖ₑ ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hε : ENNReal.ofReal (1 / (2 * (n + 1 : ℝ))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨φ, _, hφL, hφC, _⟩ :=
      (hg_i.integrable_indicator measurableSet_Icc).exists_hasCompactSupport_lintegral_sub_le hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 φ hφC.continuousOn
      (1 / (4 * (n + 1 : ℝ))) (by positivity)
    refine ⟨p, ?_⟩
    have h1 : ∫⁻ x in Icc (-1 : ℝ) 1, ‖g x - φ x‖ₑ ≤ ENNReal.ofReal (1 / (2 * (n + 1 : ℝ))) :=
      (setLIntegral_congr_fun measurableSet_Icc fun _ hx => by rw [indicator_of_mem hx]).trans_le
        ((setLIntegral_le_lintegral _ _).trans hφL)
    have h2 : ∫⁻ x in Icc (-1 : ℝ) 1, ‖φ x - p.eval x‖ₑ ≤
        ENNReal.ofReal (1 / (2 * (n + 1 : ℝ))) := by
      refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (1 / (4 * (n + 1 : ℝ))))
        measurableSet_Icc fun x hx => ?_).trans_eq ?_
      · rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm]; exact ENNReal.ofReal_le_ofReal (hp x hx).le
      · rw [setLIntegral_const, Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hnp.ne']; ring
    refine (lintegral_mono (g := fun x => ‖g x - φ x‖ₑ + ‖φ x - p.eval x‖ₑ) fun x => ?_).trans ?_
    · rw [show g x - p.eval x = (g x - φ x) + (φ x - p.eval x) by ring]; exact eNorm_add_le _ _
    · rw [lintegral_add_left (f := fun x => ‖g x - φ x‖ₑ)
          (Measurable.eNorm (hg_m.sub hφC.measurable))]
      refine (add_le_add h1 h2).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; field_simp [hnp.ne']; ring
  choose P hP using happrox
  have hk_ex (n : ℕ) : ∃ k : ℕ, ENNReal.ofReal ((2 / β ^ 2) ^ k) *
      eVariationOn (fun x => (P n).eval x) (Icc (-1 : ℝ) 1) ≤ 1 := by
    have hfin := boundedVariationOn_poly (P n)
    set v := (eVariationOn (fun x => (P n).eval x) (Icc (-1 : ℝ) 1)).toReal
    have htend : Tendsto (fun k : ℕ => (2 / β ^ 2) ^ k * v) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const v
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
    refine ⟨k, ?_⟩
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hk.le
  choose K hK using hk_ex
  let F : ℕ → ℝ → ℝ := fun n => (pfOp2 α)^[K n] (fun x => (P n).eval x)
  set M : ℝ≥0∞ := 1 + ENNReal.ofReal (2 * β / (1 - 2 / β ^ 2)) *
    ((∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ) + 1)
  have hM_lt : M < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hg_i.2, ENNReal.one_lt_top⟩)⟩
  have hF_var (n : ℕ) : eVariationOn (F n) (Icc (-1 : ℝ) 1) ≤ M := by
    have hPnorm : ∫⁻ x in Icc (-1 : ℝ) 1, ‖(P n).eval x‖ₑ ≤
        (∫⁻ x in Icc (-1 : ℝ) 1, ‖g x‖ₑ) + 1 := by
      refine (lintegral_mono (g := fun x => ‖g x‖ₑ + ‖g x - (P n).eval x‖ₑ) fun x => ?_).trans ?_
      · simpa [sub_sub_cancel] using eNorm_sub_le (a := g x) (b := g x - (P n).eval x)
      · rw [lintegral_add_left hg_m.eNorm]
        refine add_le_add le_rfl ((hP n).trans ?_)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith) (by positivity))
    exact (eVariationOn_pfOp2_iterate_le hα (P n).continuous.measurable (K n)).trans
      (add_le_add (hK n) (mul_le_mul_right hPnorm _))
  have hF_lp (n : ℕ) : eLpNorm (F n - g) 1 (volume.restrict (Icc (-1 : ℝ) 1)) ≤
      ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (((hm2 (K n) _ (P n).continuous.measurable).sub hg_m).aestronglyMeasurable)]
    simp only [Pi.sub_apply]
    have hae : (fun x => F n x - g x) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)]
        (pfOp2 α)^[K n] (fun x => (P n).eval x - g x) := by
      rw [hs2 (K n)]; filter_upwards [hfix2 (K n)] with x hx; simp only [F, hx]
    rw [lintegral_congr_ae (hae.mono fun _ hx => congrArg (‖·‖ₑ) hx)]
    refine (hl2 (K n) _ ((P n).continuous.measurable.sub hg_m)).trans ?_
    simpa only [Pi.sub_apply, eNorm_sub_rev] using hP n
  have htend_lp : Tendsto (fun n => eLpNorm (F n - g) 1 (volume.restrict (Icc (-1 : ℝ) 1)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hF_lp
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend_lp).exists_seq_tendsto_ae
  let E : Set ℝ := {x ∈ Ico (-1 : ℝ) 1 | Tendsto (fun i => F (ns i) x) atTop (𝓝 (g x))}
  refine ⟨E, fun _ hx => hx.1, ?_, lt_of_le_of_lt ?_ hM_lt⟩
  · rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hns_ae
    have hsub : Icc (-1 : ℝ) 1 \ E ⊆
        ({x | ¬Tendsto (fun i => F (ns i) x) atTop (𝓝 (g x))} ∩ Icc (-1 : ℝ) 1) ∪ {1} := by
      intro x hx
      rcases eq_or_ne x 1 with rfl | hx1
      · exact Or.inr rfl
      · exact Or.inl ⟨fun ht => hx.2 ⟨⟨hx.1.1, lt_of_le_of_ne hx.1.2 hx1⟩, ht⟩, hx.1⟩
    exact measure_mono_null hsub (measure_union_null hns_ae (measure_singleton 1))
  · by_contra hgt; push Not at hgt
    obtain ⟨i, hi⟩ :=
      (eVariationOn.lowerSemicontinuous_aux (s := E) (fun _ hx => hx.2) hgt).exists
    exact not_lt_of_ge ((eVariationOn.mono _
      (show E ⊆ Icc (-1 : ℝ) 1 from fun _ hx => ⟨hx.1.1, hx.1.2.le⟩)).trans (hF_var (ns i))) hi

private lemma exists_Ioo_null_sdiff_of_bv {g : ℝ → ℝ} {A E : Set ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hEsub : E ⊆ Ico (-1 : ℝ) 1) (hEnull : volume (Icc (-1 : ℝ) 1 \ E) = 0)
    (hbv : eVariationOn g E < ⊤) (hApos : 0 < volume (A ∩ Icc (-1 : ℝ) 1))
    (hge : ∀ x ∈ E ∩ A, c₀ ≤ g x) (hzero : ∀ x ∈ E \ A, g x = 0) :
    ∃ a b : ℝ, -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧ volume (Ioo a b \ A) = 0 := by
  by_contra hno; push Not at hno
  have hEA_pos : 0 < volume (E ∩ A) := by
    have hsub : A ∩ Icc (-1 : ℝ) 1 ⊆ (E ∩ A) ∪ (Icc (-1 : ℝ) 1 \ E) := fun x ⟨hxA, hxI⟩ => by
      by_cases hxE : x ∈ E <;> [exact Or.inl ⟨hxE, hxA⟩; exact Or.inr ⟨hxI, hxE⟩]
    have hle : volume (A ∩ Icc (-1 : ℝ) 1) ≤ volume (E ∩ A) + volume (Icc (-1 : ℝ) 1 \ E) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hEnull, add_zero] at hle; exact hApos.trans_le hle
  have hEA_inf : (E ∩ A).Infinite := fun hfin => hEA_pos.ne' (Set.Finite.measure_zero hfin volume)
  obtain ⟨N, hN⟩ := exists_nat_gt ((eVariationOn g E).toReal / c₀)
  obtain ⟨Sfin, hSsub, hScard⟩ := hEA_inf.exists_subset_card_eq (N + 1)
  let emb : Fin (N + 1) ↪o ℝ := Sfin.orderEmbOfFin hScard
  let p : ℕ → ℝ := fun k => emb ⟨min k N, by omega⟩
  have hp_mem (k : ℕ) : p k ∈ E ∩ A := hSsub (Finset.orderEmbOfFin_mem Sfin hScard _)
  have hp_lt {k : ℕ} (hk : k < N) : p k < p (k + 1) := by
    apply emb.strictMono; simp only [Fin.mk_lt_mk]; omega
  have hq_ex (k : ℕ) (hk : k < N) : ∃ q ∈ Ioo (p k) (p (k + 1)), q ∈ E \ A := by
    have h1 := hEsub (hp_mem k).1; have h2 := hEsub (hp_mem (k + 1)).1
    have hpos : volume (Ioo (p k) (p (k + 1)) \ A) ≠ 0 :=
      hno (p k) (p (k + 1)) h1.1 (hp_lt hk) h2.2.le
    by_contra hnone; push Not at hnone
    refine hpos (measure_mono_null (t := Icc (-1 : ℝ) 1 \ E)
      (fun x ⟨hxI, hxA⟩ => ⟨⟨h1.1.trans hxI.1.le, hxI.2.le.trans h2.2.le⟩,
        fun hxE => hnone x hxI ⟨hxE, hxA⟩⟩) hEnull)
  choose q hqI hqE using fun k : Fin N => hq_ex k.1 k.2
  let u : ℕ → ℝ := fun i =>
    if hi : i < 2 * N then if i % 2 = 0 then p (i / 2) else q ⟨i / 2, by omega⟩ else p N
  have hu_mem (i : ℕ) : u i ∈ E := by
    simp only [u]; split_ifs <;> [exact (hp_mem _).1; exact (hqE _).1; exact (hp_mem N).1]
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun i => by
    simp only [u]; split_ifs with h1 h2 h3 h4 h5 h6
    all_goals try omega
    · simp only [show (i + 1) / 2 = i / 2 by omega]; exact (hqI ⟨i / 2, by omega⟩).1.le
    · rw [show (i + 1) / 2 = i / 2 + 1 by omega]; exact (hqI ⟨i / 2, by omega⟩).2.le
    · have h := (hqI ⟨i / 2, by omega⟩).2.le; rwa [show i / 2 + 1 = N by omega] at h
    · exact le_rfl
  have hlow : ENNReal.ofReal ((N : ℝ) * c₀) ≤
      ∑ i ∈ Finset.range (2 * N), edist (g (u (i + 1))) (g (u i)) := by
    have h1 : ENNReal.ofReal ((N : ℝ) * c₀) ≤
        ∑ k ∈ Finset.range N, edist (g (u (2 * k + 1))) (g (u (2 * k))) := by
      calc ENNReal.ofReal ((N : ℝ) * c₀) = ∑ _ ∈ Finset.range N, ENNReal.ofReal c₀ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ∑ k ∈ Finset.range N, edist (g (u (2 * k + 1))) (g (u (2 * k))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN := Finset.mem_range.mp hk
          have hu1 : u (2 * k) = p k := by simp only [u, show 2 * k < 2 * N by omega,
            show (2 * k) % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceDIte, ↓reduceIte]
          have hu2 : u (2 * k + 1) = q ⟨k, hkN⟩ := by
            simp only [u, show 2 * k + 1 < 2 * N by omega, show ¬((2 * k + 1) % 2 = 0) by omega,
              show (2 * k + 1) / 2 = k by omega, ↓reduceDIte, ↓reduceIte]
          rw [hu1, hu2, hzero _ (hqE ⟨k, hkN⟩), edist_zero_left, ← eNorm_eq_nnNorm,
            Real.eNorm_eq_ofReal (hc₀.le.trans (hge _ (hp_mem k)))]
          exact ENNReal.ofReal_le_ofReal (hge _ (hp_mem k))
    refine h1.trans ?_
    rw [← Finset.sum_image (f := fun i => edist (g (u (i + 1))) (g (u i)))
      (fun _ _ _ _ h => by omega)]
    exact Finset.sum_le_sum_of_subset fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  have hlt : eVariationOn g E < ENNReal.ofReal ((N : ℝ) * c₀) := by
    rw [← ENNReal.ofReal_toReal hbv.ne]
    exact ENNReal.ofReal_lt_ofReal_iff (mul_pos (by
      have : 0 ≤ (eVariationOn g E).toReal / c₀ := div_nonneg ENNReal.toReal_nonneg hc₀.le
      linarith) hc₀) |>.mpr ((div_lt_iff₀ hc₀).mp hN)
  exact not_lt_of_ge (hlow.trans (eVariationOn.sum_le hu_mono hu_mem)) hlt

/-! ### Local eventual ontoness of `S_α` for `α ∈ (1, β]` -/

private lemma S_image_Ioo_zero {α u v : ℝ} (hu : -(1 / β) ≤ u) (hv : v ≤ 1 / β) :
    S α '' Ioo u v = Ioo (β * u) (β * v) := by
  ext y; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨x, ⟨h1, h2⟩, hx⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [← hx, S_of_mem_J_zero ⟨hu.trans h1.le, h2.le.trans hv⟩]
    exact ⟨mul_lt_mul_of_pos_left h1 β_pos, mul_lt_mul_of_pos_left h2 β_pos⟩
  · refine ⟨y / β, ⟨(lt_div_iff₀ β_pos).mpr (by linarith),
      (div_lt_iff₀ β_pos).mpr (by linarith)⟩, ?_⟩
    rw [S_of_mem_J_zero ⟨hu.trans ((lt_div_iff₀ β_pos).mpr (by linarith)).le,
      ((div_lt_iff₀ β_pos).mpr (by linarith)).le.trans hv⟩, mul_div_cancel₀ y β_ne_zero]

private lemma S_image_Ioo_pos {α u v : ℝ} (hu : 1 / β ≤ u) (hv : v ≤ 1) :
    S α '' Ioo u v = Ioo (β * u - α) (β * v - α) := by
  ext y; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨x, ⟨h1, h2⟩, hx⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [← hx, S_of_mem_J_pos ⟨hu.trans_lt h1, h2.le.trans hv⟩]
    exact ⟨by nlinarith [β_pos], by nlinarith [β_pos]⟩
  · refine ⟨(y + α) / β, ⟨(lt_div_iff₀ β_pos).mpr (by linarith),
      (div_lt_iff₀ β_pos).mpr (by linarith)⟩, ?_⟩
    rw [S_of_mem_J_pos ⟨hu.trans_lt ((lt_div_iff₀ β_pos).mpr (by linarith)),
      ((div_lt_iff₀ β_pos).mpr (by linarith)).le.trans hv⟩, mul_div_cancel₀ _ β_ne_zero]; ring

private lemma S_iterate_image_Ioo_zero_one (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, Ioo (0 : ℝ) 1 ⊆ (S α)^[k] '' Ioo 0 δ := by
  have hex : ∃ n : ℕ, 1 / β < β ^ n * δ := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_β).eventually
      (eventually_gt_atTop (1 / (β * δ)))).exists
    exact ⟨n, by rw [div_lt_iff₀ (mul_pos β_pos hδ)] at hn; rw [div_lt_iff₀ β_pos]; linarith⟩
  let m := Nat.find hex
  have hstep : ∀ j ≤ m, Ioo (0 : ℝ) (β ^ j * δ) ⊆ (S α)^[j] '' Ioo 0 δ := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjle : β ^ j * δ ≤ 1 / β := not_lt.mp (Nat.find_min hex (by omega))
      rw [Function.iterate_succ', Set.image_comp]
      calc Ioo (0 : ℝ) (β ^ (j + 1) * δ) = Ioo (β * 0) (β * (β ^ j * δ)) := by
              rw [mul_zero, pow_succ', mul_assoc]
        _ = S α '' Ioo 0 (β ^ j * δ) := (S_image_Ioo_zero (by linarith [inv_β_pos]) hjle).symm
        _ ⊆ S α '' ((S α)^[j] '' Ioo 0 δ) := Set.image_mono (ih (by omega))
  refine ⟨m + 1, ?_⟩
  rw [Function.iterate_succ', Set.image_comp]
  have hsub := (Ioo_subset_Ioo_right (Nat.find_spec hex).le).trans (hstep m le_rfl)
  calc Ioo (0 : ℝ) 1 = Ioo (β * 0) (β * (1 / β)) := by rw [mul_zero, mul_one_div_cancel β_ne_zero]
    _ = S α '' Ioo 0 (1 / β) := (S_image_Ioo_zero (by linarith [inv_β_pos]) le_rfl).symm
    _ ⊆ S α '' ((S α)^[m] '' Ioo 0 δ) := Set.image_mono hsub

private lemma neg_Ioo_subset_iterate {α u v p q : ℝ} {k : ℕ}
    (h : Ioo u v ⊆ (S α)^[k] '' Ioo p q) :
    Ioo (-v) (-u) ⊆ (S α)^[k] '' Ioo (-q) (-p) := fun y hy => by
  obtain ⟨x, hx, hxy⟩ := @h (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by rw [S_iterate_neg, hxy, neg_neg]⟩

private lemma S_onto_from_zero_pos {α δ : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) (hδ : 0 < δ) :
    ∃ N : ℕ, Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 ⊆ (S α)^[N] '' Ioo 0 δ := by
  obtain ⟨k, hk⟩ := S_iterate_image_Ioo_zero_one α hδ
  obtain ⟨m, hm⟩ := S_iterate_image_Ioo_zero_one α (sub_pos.mpr hα.1)
  have hself (n : ℕ) : Ioo (0 : ℝ) 1 ⊆ (S α)^[n] '' Ioo 0 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ', Set.image_comp]
      calc Ioo (0 : ℝ) 1 = S α '' Ioo 0 (1 / β) := by
              rw [S_image_Ioo_zero (by linarith [inv_β_pos]) le_rfl, mul_zero,
                mul_one_div_cancel β_ne_zero]
        _ ⊆ S α '' Ioo 0 1 := Set.image_mono (Ioo_subset_Ioo_right inv_β_lt_one.le)
        _ ⊆ S α '' ((S α)^[n] '' Ioo 0 1) := Set.image_mono ih
  have hhit : Ioo (1 - α) 0 ⊆ S α '' Ioo 0 1 :=
    calc Ioo (1 - α) 0 ⊆ Ioo (β * (1 / β) - α) (β * 1 - α) := by
            rw [mul_one_div_cancel β_ne_zero, mul_one]
            exact Ioo_subset_Ioo_right (by linarith [hα.2])
      _ = S α '' Ioo (1 / β) 1 := (S_image_Ioo_pos le_rfl le_rfl).symm
      _ ⊆ S α '' Ioo 0 1 := Set.image_mono (Ioo_subset_Ioo_left inv_β_pos.le)
  have hneg_m : Ioo (-1 : ℝ) 0 ⊆ (S α)^[m] '' Ioo (1 - α) 0 := by
    simpa [neg_neg] using neg_Ioo_subset_iterate hm
  refine ⟨m + 1 + k, ?_⟩
  rw [Function.iterate_add, Set.image_comp, Function.iterate_succ, Set.image_comp]
  exact union_subset (hneg_m.trans (Set.image_mono (hhit.trans (Set.image_mono hk))))
    ((hself (m + 1)).trans (by
      rw [Function.iterate_succ, Set.image_comp]; exact Set.image_mono (Set.image_mono hk)))

private lemma S_onto_from_zero_neg {α δ : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) (hδ : 0 < δ) :
    ∃ N : ℕ, Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 ⊆ (S α)^[N] '' Ioo (-δ) 0 := by
  obtain ⟨N, hN⟩ := S_onto_from_zero_pos hα hδ
  refine ⟨N, union_subset ?_ ?_⟩
  · simpa [neg_neg] using neg_Ioo_subset_iterate (subset_union_right.trans hN)
  · simpa [neg_neg] using neg_Ioo_subset_iterate (subset_union_left.trans hN)

private lemma S_expand_step {α a b : ℝ} (hα : α ∈ Ioc (1 : ℝ) β)
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (∃ k, ∃ δ > 0, Ioo 0 δ ⊆ (S α)^[k] '' Ioo a b ∨ Ioo (-δ) 0 ⊆ (S α)^[k] '' Ioo a b) ∨
    (∃ k a' b', -1 ≤ a' ∧ a' < b' ∧ b' ≤ 1 ∧ Ioo a' b' ⊆ (S α)^[k] '' Ioo a b ∧
      (β ^ 2 / 2) * (b - a) ≤ b' - a') := by
  have hiter2 : (S α)^[2] = S α ∘ S α := rfl
  have hpos_case (u v : ℝ) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
      (∃ k, ∃ δ > 0, Ioo 0 δ ⊆ (S α)^[k] '' Ioo u v ∨ Ioo (-δ) 0 ⊆ (S α)^[k] '' Ioo u v) ∨
      (∃ k u' v', -1 ≤ u' ∧ u' < v' ∧ v' ≤ 1 ∧ Ioo u' v' ⊆ (S α)^[k] '' Ioo u v ∧
        (β ^ 2 / 2) * (v - u) ≤ v' - u') := by
    have hβ_ge : β ^ 2 / 2 ≤ β := by rw [β_sq]; linarith [one_lt_β]
    have hβ1 : β * (1 / β) = 1 := mul_one_div_cancel β_ne_zero
    by_cases hv1 : v ≤ 1 / β
    · refine Or.inr ⟨1, β * u, β * v, by nlinarith [β_pos], by nlinarith [β_pos],
        by nlinarith [β_pos], ?_, by nlinarith [huv]⟩
      rw [Function.iterate_one, S_image_Ioo_zero (by linarith [inv_β_pos]) hv1]
    · push Not at hv1
      by_cases hu1 : 1 / β ≤ u
      · refine Or.inr ⟨1, β * u - α, β * v - α, by nlinarith [hα.2, β_pos], by nlinarith [β_pos],
          by nlinarith [hα.1, β_pos, β_lt_two], ?_, by nlinarith [huv]⟩
        rw [Function.iterate_one, S_image_Ioo_pos hu1 hv]
      · push Not at hu1
        by_cases hhalf : v - 1 / β ≤ 1 / β - u
        · by_cases hbu : β * u ≤ 1 / β
          · refine Or.inl ⟨2, α - 1, sub_pos.mpr hα.1, Or.inr ?_⟩
            rw [show -(α - 1) = 1 - α by ring, hiter2, Set.image_comp]
            calc Ioo (1 - α) 0 ⊆ Ioo (β * (1 / β) - α) (β * 1 - α) := by
                    rw [hβ1, mul_one]; exact Ioo_subset_Ioo_right (by linarith [hα.2])
              _ = S α '' Ioo (1 / β) 1 := (S_image_Ioo_pos le_rfl le_rfl).symm
              _ ⊆ S α '' Ioo (β * u) 1 := Set.image_mono (Ioo_subset_Ioo_left hbu)
              _ = S α '' (S α '' Ioo u (1 / β)) := by
                    rw [S_image_Ioo_zero (by linarith [inv_β_pos]) le_rfl, hβ1]
              _ ⊆ S α '' (S α '' Ioo u v) :=
                    Set.image_mono (Set.image_mono (Ioo_subset_Ioo_right hv1.le))
          · push Not at hbu
            refine Or.inr ⟨2, β * (β * u) - α, β * 1 - α, by nlinarith [hα.2, β_pos],
              by nlinarith [β_pos, hβ1], by nlinarith [hα.1, β_lt_two], ?_,
              by nlinarith [β_sq, hβ1, hhalf]⟩
            rw [hiter2, Set.image_comp, ← S_image_Ioo_pos hbu.le le_rfl,
              ← hβ1, ← S_image_Ioo_zero (by linarith [inv_β_pos]) le_rfl]
            exact Set.image_mono (Set.image_mono (Ioo_subset_Ioo_right hv1.le))
        · push Not at hhalf
          by_cases hbv : 0 ≤ β * v - α
          · refine Or.inl ⟨1, α - 1, sub_pos.mpr hα.1, Or.inr ?_⟩
            rw [show -(α - 1) = 1 - α by ring, Function.iterate_one]
            calc Ioo (1 - α) 0 ⊆ Ioo (β * (1 / β) - α) (β * v - α) := by
                    rw [hβ1]; exact Ioo_subset_Ioo_right hbv
              _ = S α '' Ioo (1 / β) v := (S_image_Ioo_pos le_rfl hv).symm
              _ ⊆ S α '' Ioo u v := Set.image_mono (Ioo_subset_Ioo_left hu1.le)
          · push Not at hbv
            have h1lt : 1 < β * v := by nlinarith [β_pos, hβ1, hv1]
            refine Or.inr ⟨2, β * (1 - α), β * (β * v - α), by nlinarith [hα.2, β_sq],
              by nlinarith [β_pos], by nlinarith [β_pos], ?_, by nlinarith [β_sq, hβ1, hhalf]⟩
            rw [hiter2, Set.image_comp]
            have h1α : -(1 / β) ≤ 1 - α := by linarith [hα.2, inv_β_eq]
            rw [← S_image_Ioo_zero h1α (by linarith [inv_β_pos]),
              ← show β * (1 / β) - α = 1 - α by linarith [hβ1], ← S_image_Ioo_pos le_rfl hv]
            exact Set.image_mono (Set.image_mono (Ioo_subset_Ioo_left hu1.le))
  by_cases ha0 : 0 < a
  · exact hpos_case a b ha0 hab hb
  · by_cases hb0 : 0 < b
    · exact Or.inl ⟨0, b, hb0, Or.inl (by
        simp only [Function.iterate_zero, Set.image_id]
        exact Ioo_subset_Ioo_left (not_lt.mp ha0))⟩
    · by_cases ha0' : a = 0
      · linarith
      · by_cases hb0' : b = 0
        · exact Or.inl ⟨0, -a, by linarith, Or.inr (by simp [hb0'])⟩
        · have hb_lt : b < 0 := lt_of_le_of_ne (not_lt.mp hb0) hb0'
          rcases hpos_case (-b) (-a) (by linarith) (by linarith) (by linarith) with
            ⟨k, δ, hδ, h | h⟩ | ⟨k, u', v', hu', huv', hv', hsub, hlen⟩
          · exact Or.inl ⟨k, δ, hδ, Or.inr (by simpa [neg_neg] using neg_Ioo_subset_iterate h)⟩
          · exact Or.inl ⟨k, δ, hδ, Or.inl (by simpa [neg_neg] using neg_Ioo_subset_iterate h)⟩
          · exact Or.inr ⟨k, -v', -u', by linarith, by linarith, by linarith,
              by simpa [neg_neg] using neg_Ioo_subset_iterate hsub, by linarith⟩

/-- Local eventual ontoness of `S_α` on `(-1, 1)` for `α ∈ (1, β]`. -/
lemma S_locally_eventually_onto {α a b : ℝ} (hα : α ∈ Ioc (1 : ℝ) β)
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ N : ℕ, volume (Icc (-1 : ℝ) 1 \ (S α)^[N] '' Ioo a b) = 0 := by
  have hhit : ∃ k, ∃ δ > 0,
      Ioo 0 δ ⊆ (S α)^[k] '' Ioo a b ∨ Ioo (-δ) 0 ⊆ (S α)^[k] '' Ioo a b := by
    by_contra hno
    have hstep (n : ℕ) : ∃ k a' b', -1 ≤ a' ∧ a' < b' ∧ b' ≤ 1 ∧
        Ioo a' b' ⊆ (S α)^[k] '' Ioo a b ∧ (β ^ 2 / 2) ^ n * (b - a) ≤ b' - a' := by
      induction n with
      | zero => exact ⟨0, a, b, ha, hab, hb, by simp, by simp⟩
      | succ n ih =>
        obtain ⟨k, a', b', ha', hab', hb', hsub, hlen⟩ := ih
        rcases S_expand_step hα ha' hab' hb' with
          ⟨j, δ, hδ, h⟩ | ⟨j, a'', b'', ha'', hab'', hb'', hsub', hlen'⟩
        · exfalso; apply hno; refine ⟨j + k, δ, hδ, ?_⟩
          rw [Function.iterate_add, Set.image_comp]
          rcases h with h | h <;> [exact Or.inl (h.trans (Set.image_mono hsub));
            exact Or.inr (h.trans (Set.image_mono hsub))]
        · refine ⟨j + k, a'', b'', ha'', hab'', hb'', ?_, ?_⟩
          · rw [Function.iterate_add, Set.image_comp]; exact hsub'.trans (Set.image_mono hsub)
          · rw [pow_succ', mul_assoc]
            exact (mul_le_mul_of_nonneg_left hlen (by positivity [β_pos])).trans hlen'
    have hgt1 : 1 < β ^ 2 / 2 := by rw [β_sq]; linarith [one_lt_β]
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt1).eventually
      (eventually_gt_atTop (2 / (b - a)))).exists
    obtain ⟨_, a', b', ha', _, hb', _, hlen⟩ := hstep n
    have hlt : 2 < (β ^ 2 / 2) ^ n * (b - a) := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
    linarith
  obtain ⟨k, δ, hδ, h⟩ := hhit
  obtain ⟨N, hN⟩ : ∃ N, Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 ⊆ (S α)^[N] '' (S α)^[k] '' Ioo a b := by
    rcases h with h | h
    · obtain ⟨N, hN⟩ := S_onto_from_zero_pos hα hδ; exact ⟨N, hN.trans (Set.image_mono h)⟩
    · obtain ⟨N, hN⟩ := S_onto_from_zero_neg hα hδ; exact ⟨N, hN.trans (Set.image_mono h)⟩
  refine ⟨N + k, measure_mono_null (t := Icc (-1 : ℝ) 1 \ (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1)) ?_ ?_⟩
  · intro x ⟨hxI, hxN⟩; refine ⟨hxI, fun hxU => hxN ?_⟩
    rw [Function.iterate_add, Set.image_comp]; exact hN hxU
  · exact (ae_eq_set.mp Ioo_union_Ioo_ae_eq_Icc).2

private lemma volume_image_S_eq_zero {α : ℝ} {Z : Set ℝ} (hZ : volume Z = 0) :
    volume (S α '' Z) = 0 := by
  have haff (c : ℝ) : volume ((fun x : ℝ => β * x + c) '' Z) = 0 := by
    have heq : (fun x : ℝ => β * x + c) '' Z = (fun y => (1 / β) * y + (-c / β)) ⁻¹' Z := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by
          have : (1 / β) * y + -c / β = x := by rw [← hxy]; field_simp [β_ne_zero]; ring
          rwa [this],
        fun hy => ⟨(1 / β) * y + -c / β, hy, by field_simp [β_ne_zero]; ring⟩⟩
    rw [heq, show (fun y : ℝ => (1 / β) * y + (-c / β)) ⁻¹' Z =
        (fun y => (1 / β) * y) ⁻¹' ((fun z => z + (-c / β)) ⁻¹' Z) from rfl,
      Real.volume_preimage_mul_left inv_β_pos.ne', measure_preimage_add_right, hZ, mul_zero]
  have hcov : S α '' Z ⊆ ((fun x => β * x + α) '' Z) ∪ ((fun x => β * x + 0) '' Z) ∪
      ((fun x => β * x + (-α)) '' Z) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [S_def]; rcases digitT_mem x with hd | hd | hd
    · exact Or.inl (Or.inl ⟨x, hx, by rw [hd]; ring⟩)
    · exact Or.inl (Or.inr ⟨x, hx, by rw [hd]; ring⟩)
    · exact Or.inr ⟨x, hx, by rw [hd]; ring⟩
  exact measure_mono_null hcov
    (measure_union_null (measure_union_null (haff α) (haff 0)) (haff (-α)))

/-- For every `α ∈ (1, β]`, `S_α` is ergodic with respect to `ν_α`. -/
theorem ergodic_S_nuMeasure {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    Ergodic (S α) (nuMeasure α) := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  refine Ergodic.of_preimage_eq (measurePreserving_S_nuMeasure hαIcc) fun A hA hpre => ?_
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  by_cases h0 : nuMeasure α A = 0
  · exact Or.inl h0
  · right
    have hApos : 0 < volume (A ∩ Icc (-1 : ℝ) 1) := by
      refine pos_iff_ne_zero.mpr fun hv => h0 ((nuMeasure_equiv_volume hαIcc).1 ?_)
      rwa [Measure.restrict_apply hA]
    let g : ℝ → ℝ := fun x => fDensity α x * A.indicator 1 x
    have hg_m : Measurable g := (measurable_fDensity α).mul (measurable_const.indicator hA)
    have hg_i : IntegrableOn g (Icc (-1 : ℝ) 1) volume :=
      (integrableOn_fDensity hαIcc).norm.mono' hg_m.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (fDensity_nonneg hαIcc x),
            abs_of_nonneg (fDensity_nonneg hαIcc x)]
          by_cases hx : x ∈ A <;> simp [hx, fDensity_nonneg hαIcc x])
    have hpf_g : pfOp α g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] g := by
      filter_upwards [pfOp_fDensity_ae hα, ae_restrict_mem measurableSet_Icc] with x hx hxI
      have hS_ind (y : ℝ) (hSy : S α y = x) : A.indicator (1 : ℝ → ℝ) y = A.indicator 1 x := by
        have hiff : y ∈ A ↔ x ∈ A := by rw [← hSy]; change y ∈ A ↔ y ∈ S α ⁻¹' A; rw [hpre]
        by_cases h : x ∈ A
        · rw [indicator_of_mem (hiff.mpr h), indicator_of_mem h]; rfl
        · rw [indicator_of_notMem (mt hiff.mp h), indicator_of_notMem h]
      have hpt : pfOp α g x = A.indicator (1 : ℝ → ℝ) x * pfOp α (fDensity α) x := by
        have hβ1 : β * (1 / β) = 1 := mul_one_div_cancel β_ne_zero
        rw [pfOp_def, pfOp_def]; dsimp only [g]
        have ht0 : (Icc (-1 : ℝ) 1).indicator
            (fun y => fDensity α (y / β) * A.indicator 1 (y / β)) x =
            A.indicator 1 x * (Icc (-1 : ℝ) 1).indicator (fun y => fDensity α (y / β)) x := by
          have hS : S α (x / β) = x := by
            rw [S_of_mem_J_zero ⟨(le_div_iff₀ β_pos).mpr (by linarith [hxI.1, hβ1]),
              (div_le_iff₀ β_pos).mpr (by linarith [hxI.2, hβ1])⟩, mul_div_cancel₀ x β_ne_zero]
          rw [indicator_of_mem hxI, indicator_of_mem hxI, hS_ind _ hS, mul_comm]
        have htn : (Ico (α - β) (α - 1)).indicator
            (fun y => fDensity α ((y - α) / β) * A.indicator 1 ((y - α) / β)) x =
            A.indicator 1 x *
              (Ico (α - β) (α - 1)).indicator (fun y => fDensity α ((y - α) / β)) x := by
          by_cases h : x ∈ Ico (α - β) (α - 1)
          · have hS : S α ((x - α) / β) = x := by
              rw [S_of_mem_J_neg ⟨(le_div_iff₀ β_pos).mpr (by linarith [h.1]),
                (div_lt_iff₀ β_pos).mpr (by linarith [h.2, hβ1])⟩, mul_div_cancel₀ _ β_ne_zero]
              ring
            rw [indicator_of_mem h, indicator_of_mem h, hS_ind _ hS, mul_comm]
          · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
        have htp : (Ioc (1 - α) (β - α)).indicator
            (fun y => fDensity α ((y + α) / β) * A.indicator 1 ((y + α) / β)) x =
            A.indicator 1 x *
              (Ioc (1 - α) (β - α)).indicator (fun y => fDensity α ((y + α) / β)) x := by
          by_cases h : x ∈ Ioc (1 - α) (β - α)
          · have hS : S α ((x + α) / β) = x := by
              rw [S_of_mem_J_pos ⟨(lt_div_iff₀ β_pos).mpr (by linarith [h.1, hβ1]),
                (div_le_iff₀ β_pos).mpr (by linarith [h.2])⟩, mul_div_cancel₀ _ β_ne_zero]
              ring
            rw [indicator_of_mem h, indicator_of_mem h, hS_ind _ hS, mul_comm]
          · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
        rw [ht0, htn, htp]; ring
      rw [hpt, hx, mul_comm]
    obtain ⟨E, hEsub, hEnull, hbv⟩ := exists_ae_bv_of_pfOp_fixed hαIcc hg_m hg_i hpf_g
    obtain ⟨a, b, ha, hab, hb, hIoo⟩ := exists_Ioo_null_sdiff_of_bv (c₀ := 1 / (4 * β ^ 2))
      (by positivity [β_pos]) hEsub hEnull hbv hApos
      (fun x ⟨hxE, hxA⟩ => by
        simpa [g, indicator_of_mem hxA] using fDensity_ge_of_mem_Ico hα (hEsub hxE))
      (fun x ⟨_, hxA⟩ => by simp [g, indicator_of_notMem hxA])
    obtain ⟨N, hN⟩ := S_locally_eventually_onto hα ha hab hb
    have hnull_iter (n : ℕ) {Z : Set ℝ} (hZ : volume Z = 0) : volume ((S α)^[n] '' Z) = 0 := by
      induction n with
      | zero => simpa
      | succ n ih => rw [Function.iterate_succ', Set.image_comp]; exact volume_image_S_eq_zero ih
    have hpre_iter (k : ℕ) : (S α)^[k] ⁻¹' A = A := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ', Set.preimage_comp, hpre, ih]
    refine (nuMeasure_equiv_volume hαIcc).1 ?_
    rw [Measure.restrict_apply hA.compl]
    refine measure_mono_null (fun x ⟨hxAc, hxI⟩ => ?_) (measure_union_null hN (hnull_iter N hIoo))
    by_cases hxim : x ∈ (S α)^[N] '' Ioo a b
    · obtain ⟨y, hyI, rfl⟩ := hxim
      exact Or.inr ⟨y, ⟨hyI, fun hyA => hxAc (by rwa [← hpre_iter N] at hyA)⟩, rfl⟩
    · exact Or.inl ⟨hxI, hxim⟩

/-- For every `α ∈ (1, β]`, `ν_α` is the unique absolutely continuous `S_α`-invariant probability
measure on `[-1, 1]`. -/
theorem unique_acipm_S {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hmp : MeasurePreserving (S α) ρ ρ) (hac : ρ ≪ volume.restrict (Icc (-1 : ℝ) 1)) :
    ρ = nuMeasure α := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hαIcc
  ext A hA
  have hfreq : ∀ᵐ x ∂ρ, Tendsto (fun n => birkhoffAverage ℝ (S α) (A.indicator 1) n x)
      atTop (𝓝 ((nuMeasure α).real A)) :=
    (hac.trans (nuMeasure_equiv_volume hαIcc).2)
      ((ergodic_S_nuMeasure hα).ae_tendsto_birkhoffAverage_indicator_prob hA)
  have hint_const (n : ℕ) (hn : 0 < n) :
      ∫ x, birkhoffAverage ℝ (S α) (A.indicator (1 : ℝ → ℝ)) n x ∂ρ = ρ.real A := by
    have hterm (k : ℕ) : ∫ x, A.indicator (1 : ℝ → ℝ) ((S α)^[k] x) ∂ρ = ρ.real A := by
      have hind :
          (fun x => A.indicator (1 : ℝ → ℝ) ((S α)^[k] x)) = ((S α)^[k] ⁻¹' A).indicator 1 := by
        ext x; by_cases h : (S α)^[k] x ∈ A <;> simp [h]
      simp [hind, integral_indicator (hA.preimage ((measurable_S α).iterate k)), Measure.real_def,
        (hmp.iterate k).measure_preimage hA.nullMeasurableSet]
    have hint_k (k : ℕ) : Integrable (fun x => A.indicator (1 : ℝ → ℝ) ((S α)^[k] x)) ρ :=
      (hmp.iterate k).integrable_comp_of_integrable ((integrable_const (1 : ℝ)).indicator hA)
    have hsum_int : ∀ m : ℕ,
        Integrable (fun x => ∑ k ∈ Finset.range m, A.indicator (1 : ℝ → ℝ) ((S α)^[k] x)) ρ ∧
        ∫ x, (∑ k ∈ Finset.range m, A.indicator (1 : ℝ → ℝ) ((S α)^[k] x)) ∂ρ =
          (m : ℝ) * ρ.real A := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ⟨ih.1.add (hint_k m),
          by rw [integral_add ih.1 (hint_k m), ih.2, hterm m]; push_cast; ring⟩
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, integral_const_mul, (hsum_int n).2]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hdom : Tendsto (fun n => ∫ x, birkhoffAverage ℝ (S α) (A.indicator (1 : ℝ → ℝ)) n x ∂ρ)
      atTop (𝓝 (∫ _, (nuMeasure α).real A ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((Finset.measurable_sum (Finset.range n) fun k _ =>
        ((measurable_const (a := (1 : ℝ))).indicator hA).comp
          ((measurable_S α).iterate k)).const_smul (n : ℝ)⁻¹).aestronglyMeasurable)
      (integrable_const 1) (fun n => Eventually.of_forall fun x => ?_) hfreq
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      Nat.abs_cast]
    by_cases hn : n = 0
    · subst hn; simp
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, A.indicator (1 : ℝ → ℝ) ((S α)^[k] x)|
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |A.indicator (1 : ℝ → ℝ) ((S α)^[k] x)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (1 : ℝ) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ => by by_cases h : (S α)^[k] x ∈ A <;> simp [h])
            (by positivity)
        _ = 1 := by simp [hn'.ne']
  have hreal : ρ.real A = (nuMeasure α).real A := by
    have hconst : Tendsto (fun n => ∫ x, birkhoffAverage ℝ (S α) (A.indicator (1 : ℝ → ℝ)) n x ∂ρ)
        atTop (𝓝 (ρ.real A)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn => (hint_const n hn).symm⟩)
    rw [integral_const, probReal_univ, one_smul] at hdom
    exact tendsto_nhds_unique hconst hdom
  rw [Measure.real_def, Measure.real_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top ρ A) (measure_ne_top (nuMeasure α) A)).mp hreal

/-! ### Uniform bounded-variation bound on `fDensity α` -/

private lemma eVariationOn_const (c : ℝ) (s : Set ℝ) : eVariationOn (fun _ => c) s = 0 :=
  eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)

private lemma eVariationOn_indicator_Ico_one_le (a b : ℝ) (s : Set ℝ) :
    eVariationOn ((Ico a b).indicator (1 : ℝ → ℝ)) s ≤ 2 := by
  by_cases hab : a < b
  · have h1 : eVariationOn (1 : ℝ → ℝ) (Ico a b) = 0 := eVariationOn_const 1 (Ico a b)
    calc eVariationOn ((Ico a b).indicator (1 : ℝ → ℝ)) s
        ≤ 2 * eVariationOn (1 : ℝ → ℝ) (Ico a b) + 2 * ‖(1 : ℝ → ℝ) a‖ₑ :=
          eVariationOn_indicator_le_of_mem ordConnected_Ico (1 : ℝ → ℝ) ⟨le_rfl, hab⟩
      _ = 2 := by rw [h1]; simp
  · rw [Ico_eq_empty hab, indicator_empty, eVariationOn_const]; exact zero_le

/-- Uniform bounded-variation bound for `fDensity α` on `[-1, 1]` across `α ∈ [1, β]`. -/
theorem eVariationOn_fDensity_le {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    eVariationOn (fDensity α) (Icc (-1 : ℝ) 1) ≤ ENNReal.ofReal (2 * β ^ 2) := by
  by_cases h1 : α = 1
  · subst h1
    set c₁ : ℝ := (5 + Real.sqrt 5) / 20
    set c₂ : ℝ := (2 * Real.sqrt 5) / 20
    have heq : EqOn (fDensity 1)
        (fun x => c₁ + c₂ * ((Ioo (-(1 / β)) (1 / β)).indicator (1 : ℝ → ℝ) x)) (Icc (-1 : ℝ) 1) :=
      fun x hx => by
        simp only [fDensity_def, ↓reduceIte, hx, abs_lt, c₁, c₂]
        split_ifs with h <;>
          [rw [indicator_of_mem h, Pi.one_apply]; rw [indicator_of_notMem h]] <;> ring
    have h0mem : (0 : ℝ) ∈ Ioo (-(1 / β)) (1 / β) := ⟨by linarith [inv_β_pos], inv_β_pos⟩
    have h1' : eVariationOn (1 : ℝ → ℝ) (Ioo (-(1 / β)) (1 / β)) = 0 := eVariationOn_const 1 _
    have hind_var :
        eVariationOn ((Ioo (-(1 / β)) (1 / β)).indicator (1 : ℝ → ℝ)) (Icc (-1 : ℝ) 1) ≤ 2 := by
      have h := eVariationOn_indicator_le_of_mem (s := Icc (-1 : ℝ) 1)
        ordConnected_Ioo (1 : ℝ → ℝ) h0mem
      rw [h1'] at h; simpa using h
    rw [eVariationOn.eq_of_eqOn heq]
    refine (eVariationOn_add_le _ _ _).trans ?_
    rw [eVariationOn_const, zero_add]
    refine (eVariationOn_const_mul_le (by positivity) _ _).trans
      ((mul_le_mul_right hind_var _).trans ?_)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs5 : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hβ2 : (2 : ℝ) < β ^ 2 := by rw [β_sq]; linarith [one_lt_β]
    dsimp only [c₂]; linarith
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    have hfn_geom : (fun t : ℕ => (1 : ℝ) / β ^ (t + 1)) = fun t => (1 / β) * (1 / β) ^ t := by
      ext t; rw [one_div_pow, pow_succ']; ring
    have htsum_b : Summable (fun t : ℕ => (1 : ℝ) / β ^ (t + 1)) := by
      rw [hfn_geom]; exact (summable_geometric_of_lt_one inv_β_pos.le inv_β_lt_one).mul_left _
    have htsum_eq : ∑' t : ℕ, (1 : ℝ) / β ^ (t + 1) = β := by
      rw [hfn_geom, tsum_mul_left, tsum_geometric_of_lt_one inv_β_pos.le inv_β_lt_one, inv_β_eq]
      have hne : 1 - (β - 1) ≠ 0 := by linarith [β_lt_two]
      field_simp [hne]; linarith [β_sq]
    have hh_var (t : ℕ) : eVariationOn (hTerm α t) (Icc (-1 : ℝ) 1) ≤ 4 := by
      rw [funext (hTerm_def α t)]
      refine (eVariationOn_add_le _ _ _).trans ?_
      simpa [two_add_two_eq_four] using add_le_add (eVariationOn_indicator_Ico_one_le _ _ _)
        (eVariationOn_indicator_Ico_one_le _ _ _)
    let Fpart : ℕ → ℝ → ℝ := fun N x => ∑ t ∈ Finset.range N, (1 / β ^ (t + 1)) * hTerm α t x
    have hFpart_var (N : ℕ) : eVariationOn (Fpart N) (Icc (-1 : ℝ) 1) ≤ ENNReal.ofReal (4 * β) := by
      have hind : ∀ m : ℕ, eVariationOn (Fpart m) (Icc (-1 : ℝ) 1) ≤
          ENNReal.ofReal (∑ t ∈ Finset.range m, (1 / β ^ (t + 1)) * 4) := by
        intro m; induction m with
        | zero => simp [Fpart, eVariationOn.constant_on]
        | succ m ih =>
          have hstep : Fpart (m + 1) = fun x => Fpart m x + (1 / β ^ (m + 1)) * hTerm α m x := by
            ext x; simp [Fpart, Finset.sum_range_succ]
          rw [hstep, Finset.sum_range_succ, ENNReal.ofReal_add
            (Finset.sum_nonneg fun t _ => by positivity [β_pos]) (by positivity [β_pos])]
          refine (eVariationOn_add_le _ _ _).trans (add_le_add ih ?_)
          refine (eVariationOn_const_mul_le (by positivity [β_pos]) _ _).trans ?_
          rw [ENNReal.ofReal_mul (by positivity [β_pos]), ENNReal.ofReal_ofNat]
          exact mul_le_mul_right (hh_var m) _
      refine (hind N).trans (ENNReal.ofReal_le_ofReal ?_)
      calc ∑ t ∈ Finset.range N, (1 / β ^ (t + 1)) * 4
          ≤ ∑' t : ℕ, (1 / β ^ (t + 1)) * 4 :=
            (htsum_b.mul_right 4).sum_le_tsum (Finset.range N) fun _ _ => by positivity [β_pos]
        _ = 4 * β := by rw [tsum_mul_right, htsum_eq, mul_comm]
    have hUnnorm_var : eVariationOn (fUnnorm α) (Icc (-1 : ℝ) 1) ≤ ENNReal.ofReal (4 * β) := by
      have htend : ∀ x ∈ Icc (-1 : ℝ) 1, Tendsto (fun N => Fpart N x) atTop (𝓝 (fUnnorm α x)) := by
        intro x _
        have hs : Summable fun t : ℕ => (1 / β ^ (t + 1)) * hTerm α t x :=
          Summable.of_nonneg_of_le
            (fun t => mul_nonneg (by positivity [β_pos]) (by
              rw [hTerm_def]; exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
                (indicator_nonneg (fun _ _ => zero_le_one) _)))
            (fun t => mul_le_mul_of_nonneg_left (by
              rw [hTerm_def]
              have hle (s : Set ℝ) : s.indicator (1 : ℝ → ℝ) x ≤ 1 := by
                by_cases hx : x ∈ s <;> simp [hx]
              linarith [hle (Ico ((S α)^[t] (-1)) ((S α)^[t] (α - 1))),
                hle (Ico ((S α)^[t] (1 - α)) ((S α)^[t] 1))]) (by positivity [β_pos]))
            (htsum_b.mul_right 2)
        rw [fUnnorm_def]; exact hs.hasSum.tendsto_sum_nat
      by_contra hgt; push Not at hgt
      obtain ⟨N, hN⟩ := (eVariationOn.lowerSemicontinuous_aux htend hgt).exists
      exact not_lt_of_ge (hFpart_var N) hN
    rw [show fDensity α = fun x => (1 / normConst α) * fUnnorm α x from
      funext fun _ => by simp [fDensity_def, h1]]
    refine (eVariationOn_const_mul_le (div_nonneg zero_le_one (normConst_pos hα').le) _ _).trans ?_
    have hnc : ENNReal.ofReal (1 / normConst α) ≤ ENNReal.ofReal (β / 2) :=
      ENNReal.ofReal_le_ofReal ((one_div_le_one_div_of_le (div_pos zero_lt_two β_pos)
        (normConst_ge hα')).trans_eq (by field_simp [β_ne_zero]))
    refine (mul_le_mul' hnc hUnnorm_var).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity [β_pos])]; congr 1; ring

end Papers.arxiv_2301_08623
