module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil M. Marques, Sílvio Gama, Fernando L.
   Pereira, "Analytic characterization of stability islands on two point vortex systems",
   arXiv:2307.13478 (v1), https://arxiv.org/abs/2307.13478. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_13478.ZeroCirculationIslandData
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Certified Interval Quadrature Helpers (`arXiv:2307.13478v1`, Section 2.1, Table 1)

Generic real-analysis lemmas supporting rigorous enclosure of concave integrals, secant upper
bounds for graph arc length, `Real.exp` Taylor bounds, and list-to-`Fin` sum bridges for
`Papers.arxiv_2307_13478.ZeroCirculationIslands`.
-/

public section

namespace Papers.arxiv_2307_13478

open Real MeasureTheory Filter Topology

lemma sumAdj_eq_sum (f : IslandNode → IslandNode → Int) :
    ∀ (n : ℕ) (L : List IslandNode) (hL : L.length = n + 1),
      sumAdj f L = ∑ i : Fin n,
        f (L[i.castSucc]'(by omega)) (L[i.succ]'(by omega))
  | 0, [_], _ => by simp [sumAdj_singleton]
  | n + 1, a :: b :: rest, hL => by
      have hrest : (b :: rest).length = n + 1 := by simpa using hL
      have ih := sumAdj_eq_sum f n (b :: rest) hrest
      rw [sumAdj_cons₂, ih, Fin.sum_univ_succ]
      simp
  | _, [], hL => by simp at hL
  | _ + 1, [_], hL => by simp at hL

lemma sumList_eq_sum (f : Int × Int → Int) :
    ∀ (n : ℕ) (L : List (Int × Int)) (hL : L.length = n),
      sumList f L = ∑ i : Fin n, f (L[i]'(by omega))
  | 0, [], _ => by rw [sumList_nil]; simp
  | n + 1, x :: xs, hL => by
      have hxs : xs.length = n := by simpa using hL
      have ih := sumList_eq_sum f n xs hxs
      rw [sumList_cons, ih, Fin.sum_univ_succ]
      simp
  | 0, _ :: _, hL => by simp at hL
  | _ + 1, [], hL => by simp at hL

lemma sumAdj_qNodes_eq_sum (f : IslandNode → IslandNode → Int) :
    sumAdj f qNodes = ∑ i : Fin 48, f (qNode i.castSucc) (qNode i.succ) := by
  rw [sumAdj_eq_sum f 48 qNodes checkQNodes_len]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congr_arg₂ f (qNodes_getElem_eq i.castSucc _) (qNodes_getElem_eq i.succ _)

lemma sumList_qSegs_eq_sum (f : Int × Int → Int) :
    sumList f qSegs = ∑ i : Fin 48, f (qSeg i) := by
  rw [sumList_eq_sum f 48 qSegs checkQSegs_len]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congr_arg f (qSegs_getElem_eq i _)

lemma exp_bound_nonneg_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ Finset.range n, x ^ m / m.factorial) -
        x ^ n * (n.succ / (n.factorial * n)) ≤ Real.exp x ∧
      Real.exp x ≤ (∑ m ∈ Finset.range n, x ^ m / m.factorial) +
        x ^ n * (n.succ / (n.factorial * n)) := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) hn
  rw [abs_of_nonneg hx0, abs_le] at h
  constructor <;> linarith

lemma qEStep_bounds (k : Fin 7) :
    (qEStepLo[k.val] : ℝ) / qSstep ≤ Real.exp ((2 ^ k.val : ℝ) / 1024) ∧
      Real.exp ((2 ^ k.val : ℝ) / 1024) ≤ (qEStepHi[k.val] : ℝ) / qSstep := by
  have h0 : (qEStepLo[0] : ℝ) / qSstep ≤ Real.exp (1 / 1024 : ℝ) ∧
      Real.exp (1 / 1024 : ℝ) ≤ (qEStepHi[0] : ℝ) / qSstep := by
    have hb := exp_bound_nonneg_le_one (x := (1 / 1024 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
    rw [qEStepLo_zero, qEStepHi_zero, qSstep_eq]
    norm_num [Nat.factorial] at hb ⊢
    constructor <;> linarith
  have hstep : ∀ (a : ℝ) (lo0 hi0 lo1 hi1 : ℤ),
      (lo0 : ℝ) / qSstep ≤ a → a ≤ (hi0 : ℝ) / qSstep →
      lo1 * qSstep ≤ lo0 ^ 2 → hi0 ^ 2 ≤ hi1 * qSstep → 0 ≤ lo0 →
      (lo1 : ℝ) / qSstep ≤ a ^ 2 ∧ a ^ 2 ≤ (hi1 : ℝ) / qSstep := by
    intro a lo0 hi0 lo1 hi1 hlo hhi h1 h2 hpos0
    have hS : (0 : ℝ) < (qSstep : ℝ) := by norm_num [qSstep_eq]
    have hlo_nonneg : 0 ≤ (lo0 : ℝ) / qSstep := by positivity
    have ha_sq_lo : ((lo0 : ℝ) / qSstep) ^ 2 ≤ a ^ 2 := by nlinarith
    have ha_sq_hi : a ^ 2 ≤ ((hi0 : ℝ) / qSstep) ^ 2 := by
      have ha_nonneg : 0 ≤ a := le_trans hlo_nonneg hlo
      nlinarith
    have hq1 : (lo1 : ℝ) * (qSstep : ℝ) ≤ (lo0 : ℝ) ^ 2 := by exact_mod_cast h1
    have hq2 : (hi0 : ℝ) ^ 2 ≤ (hi1 : ℝ) * (qSstep : ℝ) := by exact_mod_cast h2
    constructor
    · refine le_trans ?_ ha_sq_lo
      rw [div_pow, div_le_div_iff₀ hS (sq_pos_of_pos hS)]
      nlinarith
    · refine le_trans ha_sq_hi ?_
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hS) hS]
      nlinarith
  have h1 : (qEStepLo[1] : ℝ) / qSstep ≤ Real.exp (2 / 1024 : ℝ) ∧
      Real.exp (2 / 1024 : ℝ) ≤ (qEStepHi[1] : ℝ) / qSstep := by
    have hsq : Real.exp (2 / 1024 : ℝ) = (Real.exp (1 / 1024 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]
    exact hstep _ _ _ _ _ h0.1 h0.2 (by decide) (by decide) (by decide)
  have h2 : (qEStepLo[2] : ℝ) / qSstep ≤ Real.exp (4 / 1024 : ℝ) ∧
      Real.exp (4 / 1024 : ℝ) ≤ (qEStepHi[2] : ℝ) / qSstep := by
    have hsq : Real.exp (4 / 1024 : ℝ) = (Real.exp (2 / 1024 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]
    exact hstep _ _ _ _ _ h1.1 h1.2 (by decide) (by decide) (by decide)
  have h3 : (qEStepLo[3] : ℝ) / qSstep ≤ Real.exp (8 / 1024 : ℝ) ∧
      Real.exp (8 / 1024 : ℝ) ≤ (qEStepHi[3] : ℝ) / qSstep := by
    have hsq : Real.exp (8 / 1024 : ℝ) = (Real.exp (4 / 1024 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]
    exact hstep _ _ _ _ _ h2.1 h2.2 (by decide) (by decide) (by decide)
  have h4 : (qEStepLo[4] : ℝ) / qSstep ≤ Real.exp (16 / 1024 : ℝ) ∧
      Real.exp (16 / 1024 : ℝ) ≤ (qEStepHi[4] : ℝ) / qSstep := by
    have hsq : Real.exp (16 / 1024 : ℝ) = (Real.exp (8 / 1024 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]
    exact hstep _ _ _ _ _ h3.1 h3.2 (by decide) (by decide) (by decide)
  have h5 : (qEStepLo[5] : ℝ) / qSstep ≤ Real.exp (32 / 1024 : ℝ) ∧
      Real.exp (32 / 1024 : ℝ) ≤ (qEStepHi[5] : ℝ) / qSstep := by
    have hsq : Real.exp (32 / 1024 : ℝ) = (Real.exp (16 / 1024 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]
    exact hstep _ _ _ _ _ h4.1 h4.2 (by decide) (by decide) (by decide)
  have h6 : (qEStepLo[6] : ℝ) / qSstep ≤ Real.exp (64 / 1024 : ℝ) ∧
      Real.exp (64 / 1024 : ℝ) ≤ (qEStepHi[6] : ℝ) / qSstep := by
    have hsq : Real.exp (64 / 1024 : ℝ) = (Real.exp (32 / 1024 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]
    exact hstep _ _ _ _ _ h5.1 h5.2 (by decide) (by decide) (by decide)
  rcases k with ⟨k, hk⟩
  interval_cases k
  · simpa using h0
  · simpa using h1
  · simpa [show ((2 : ℝ) ^ 2) / 1024 = 4 / 1024 by norm_num] using h2
  · simpa [show ((2 : ℝ) ^ 3) / 1024 = 8 / 1024 by norm_num] using h3
  · simpa [show ((2 : ℝ) ^ 4) / 1024 = 16 / 1024 by norm_num] using h4
  · simpa [show ((2 : ℝ) ^ 5) / 1024 = 32 / 1024 by norm_num] using h5
  · simpa [show ((2 : ℝ) ^ 6) / 1024 = 64 / 1024 by norm_num] using h6

lemma integral_eq_sum_fin : ∀ (n : ℕ) (ys : Fin (n + 1) → ℝ) (g : ℝ → ℝ),
    Monotone ys → IntervalIntegrable g volume (ys 0) (ys (Fin.last n)) →
    ∫ y in (ys 0)..(ys (Fin.last n)), g y =
      ∑ i : Fin n, ∫ y in (ys i.castSucc)..(ys i.succ), g y
  | 0, _, _, _, _ => by simp
  | n + 1, ys, g, hmono, hint => by
      have h0n : ys 0 ≤ ys (Fin.last n).castSucc := hmono (Fin.zero_le _)
      have hnn : ys (Fin.last n).castSucc ≤ ys (Fin.last (n + 1)) :=
        hmono (Fin.le_last _)
      have hsub1 : Set.uIcc (ys 0) (ys (Fin.last n).castSucc) ⊆
          Set.uIcc (ys 0) (ys (Fin.last (n + 1))) := by
        rw [Set.uIcc_of_le h0n, Set.uIcc_of_le (h0n.trans hnn)]
        exact Set.Icc_subset_Icc_right hnn
      have hsub2 : Set.uIcc (ys (Fin.last n).castSucc) (ys (Fin.last (n + 1))) ⊆
          Set.uIcc (ys 0) (ys (Fin.last (n + 1))) := by
        rw [Set.uIcc_of_le hnn, Set.uIcc_of_le (h0n.trans hnn)]
        exact Set.Icc_subset_Icc_left h0n
      have hint1 : IntervalIntegrable g volume (ys 0) (ys (Fin.last n).castSucc) :=
        hint.mono_set hsub1
      have hint2 : IntervalIntegrable g volume (ys (Fin.last n).castSucc)
          (ys (Fin.last (n + 1))) := hint.mono_set hsub2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have ih := integral_eq_sum_fin n (fun i ↦ ys i.castSucc) g
        (fun _ _ hij ↦ hmono hij) hint1
      have ih' : (∫ y in ys 0..ys (Fin.last n).castSucc, g y) =
          ∑ i : Fin n, ∫ y in ys i.castSucc.castSucc..ys i.succ.castSucc, g y := ih
      rw [← hsplit, ih', Fin.sum_univ_castSucc]
      rfl

lemma concave_integral_bounds {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y)
    (hf'_anti : StrictAntiOn f' (Set.Icc a b)) :
    (b - a) * (f a + f b) / 2 ≤ ∫ y in a..b, f y ∧
      ∫ y in a..b, f y ≤ (b - a) * (f a + f b) / 2 + (b - a) ^ 2 * (f' a - f' b) / 8 := by
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun y hy ↦
    (hf_deriv y hy).continuousAt.continuousWithinAt
  have hint_f : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hf_cont.integrableOn_Icc
  let L : ℝ → ℝ := fun y ↦ ((b - y) * f a + (y - a) * f b) / (b - a)
  have hint_L : IntervalIntegrable L volume a b := by
    have hc : ContinuousOn L (Set.uIcc a b) := by
      dsimp [L]
      fun_prop
    exact hc.intervalIntegrable
  have hL_int : (∫ y in a..b, L y) = (b - a) * (f a + f b) / 2 := by
    have hd : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ (-((b - t) ^ 2) * f a + (t - a) ^ 2 * f b) / (2 * (b - a)))
          (L y) y := by
      intro y _
      have ha1 : HasDerivAt (fun t : ℝ ↦ (b - t) ^ 2) (2 * (b - y) * (-1)) y := by
        have hs : HasDerivAt (fun t : ℝ ↦ b - t) (-1) y := by
          simpa using (hasDerivAt_id y).const_sub b
        convert hs.pow 2 using 1
        ring
      have hb1 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (y - a) * 1) y := by
        have hs : HasDerivAt (fun t : ℝ ↦ t - a) 1 y := by
          simpa using (hasDerivAt_id y).sub_const a
        convert hs.pow 2 using 1
        ring
      have htot := ((ha1.neg).mul_const (f a)).add (hb1.mul_const (f b))
      have hne : 2 * (b - a) ≠ 0 := by linarith
      convert htot.div_const (2 * (b - a)) using 1
      dsimp [L]
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_L]
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp [hne]
    ring
  have hlo : (b - a) * (f a + f b) / 2 ≤ ∫ y in a..b, f y := by
    rw [← hL_int]
    refine intervalIntegral.integral_mono_on hab.le hint_L hint_f fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.1 with rfl | hay
    · dsimp [L]; field_simp [sub_ne_zero.mpr hab.ne']; ring_nf; rfl
    rcases eq_or_lt_of_le hy.2 with rfl | hyb
    · dsimp [L]; field_simp [sub_ne_zero.mpr hab.ne']; ring_nf; rfl
    have hcont1 : ContinuousOn f (Set.Icc a y) := hf_cont.mono (Set.Icc_subset_Icc_right hy.2)
    have hcont2 : ContinuousOn f (Set.Icc y b) := hf_cont.mono (Set.Icc_subset_Icc_left hy.1)
    obtain ⟨c1, hc1, heq1⟩ := exists_hasDerivAt_eq_slope f f' hay hcont1
      (fun u hu ↦ hf_deriv u ⟨hu.1.le, hu.2.le.trans hy.2⟩)
    obtain ⟨c2, hc2, heq2⟩ := exists_hasDerivAt_eq_slope f f' hyb hcont2
      (fun u hu ↦ hf_deriv u ⟨hy.1.trans hu.1.le, hu.2.le⟩)
    have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
    have hfp : f' c2 < f' c1 :=
      hf'_anti ⟨hc1.1.le, hc1.2.le.trans hy.2⟩ ⟨hy.1.trans hc2.1.le, hc2.2.le⟩ hc12
    rw [eq_div_iff (sub_ne_zero.mpr hay.ne')] at heq1
    rw [eq_div_iff (sub_ne_zero.mpr hyb.ne')] at heq2
    have hpos_prod : 0 < (f' c1 - f' c2) * ((y - a) * (b - y)) :=
      mul_pos (sub_pos.mpr hfp) (mul_pos (sub_pos.mpr hay) (sub_pos.mpr hyb))
    dsimp [L]
    rw [div_le_iff₀ (sub_pos.mpr hab)]
    nlinarith
  let m : ℝ := (a + b) / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hint1 : IntervalIntegrable f volume a m :=
    hint_f.mono_set (by
      rw [Set.uIcc_of_le ham, Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc_right hmb)
  have hint2 : IntervalIntegrable f volume m b :=
    hint_f.mono_set (by
      rw [Set.uIcc_of_le hmb, Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc_left ham)
  let U1 : ℝ → ℝ := fun y ↦ f a + f' a * (y - a)
  let U2 : ℝ → ℝ := fun y ↦ f b + f' b * (y - b)
  have hint_U1 : IntervalIntegrable U1 volume a m := by
    have hc : ContinuousOn U1 (Set.uIcc a m) := by dsimp [U1]; fun_prop
    exact hc.intervalIntegrable
  have hint_U2 : IntervalIntegrable U2 volume m b := by
    have hc : ContinuousOn U2 (Set.uIcc m b) := by dsimp [U2]; fun_prop
    exact hc.intervalIntegrable
  have hU1_int : (∫ y in a..m, U1 y) = (b - a) * f a / 2 + (b - a) ^ 2 * f' a / 8 := by
    have hd : ∀ y ∈ Set.uIcc a m,
        HasDerivAt (fun t ↦ f a * t + f' a * (t - a) ^ 2 / 2) (U1 y) y := by
      intro y _
      have hs : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (y - a) * 1) y := by
        convert ((hasDerivAt_id y).sub_const a).pow 2 using 1
        · ext t; simp
        · simp only [id_eq]; ring
      have htot := ((hasDerivAt_id y).const_mul (f a)).add ((hs.const_mul (f' a)).div_const 2)
      convert htot using 1
      · ext t; simp
      · dsimp [U1]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_U1]
    dsimp [m]
    ring
  have hU2_int : (∫ y in m..b, U2 y) = (b - a) * f b / 2 - (b - a) ^ 2 * f' b / 8 := by
    have hd : ∀ y ∈ Set.uIcc m b,
        HasDerivAt (fun t ↦ f b * t + f' b * (t - b) ^ 2 / 2) (U2 y) y := by
      intro y _
      have hs : HasDerivAt (fun t : ℝ ↦ (t - b) ^ 2) (2 * (y - b) * 1) y := by
        convert ((hasDerivAt_id y).sub_const b).pow 2 using 1
        · ext t; simp
        · simp only [id_eq]; ring
      have htot := ((hasDerivAt_id y).const_mul (f b)).add ((hs.const_mul (f' b)).div_const 2)
      convert htot using 1
      · ext t; simp
      · dsimp [U2]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_U2]
    dsimp [m]
    ring
  have hmono1 : ∫ y in a..m, f y ≤ ∫ y in a..m, U1 y := by
    refine intervalIntegral.integral_mono_on ham hint1 hint_U1 fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.1 with rfl | hay
    · simp [U1]
    have hcont1 : ContinuousOn f (Set.Icc a y) :=
      hf_cont.mono (Set.Icc_subset_Icc_right (hy.2.trans hmb))
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f f' hay hcont1
      (fun u hu ↦ hf_deriv u ⟨hu.1.le, hu.2.le.trans (hy.2.trans hmb)⟩)
    have hfp : f' c ≤ f' a :=
      (hf'_anti ⟨le_rfl, hab.le⟩ ⟨hc.1.le, hc.2.le.trans (hy.2.trans hmb)⟩ hc.1).le
    rw [eq_div_iff (sub_ne_zero.mpr hay.ne')] at heq
    dsimp [U1]
    nlinarith [sub_pos.mpr hay]
  have hmono2 : ∫ y in m..b, f y ≤ ∫ y in m..b, U2 y := by
    refine intervalIntegral.integral_mono_on hmb hint2 hint_U2 fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.2 with rfl | hyb
    · simp [U2]
    have hcont2 : ContinuousOn f (Set.Icc y b) :=
      hf_cont.mono (Set.Icc_subset_Icc_left (ham.trans hy.1))
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f f' hyb hcont2
      (fun u hu ↦ hf_deriv u ⟨(ham.trans hy.1).trans hu.1.le, hu.2.le⟩)
    have hfp : f' b ≤ f' c :=
      (hf'_anti ⟨(ham.trans hy.1).trans hc.1.le, hc.2.le⟩ ⟨hab.le, le_rfl⟩ hc.2).le
    rw [eq_div_iff (sub_ne_zero.mpr hyb.ne')] at heq
    dsimp [U2]
    nlinarith [sub_pos.mpr hyb]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  refine ⟨hlo, ?_⟩
  rw [← hsplit]
  linarith

lemma sqrt_three_qBounds : (qSqrt3Lo : ℝ) / qS < √3 ∧ √3 < (qSqrt3Hi : ℝ) / qS := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num [qSqrt3Lo_eq, qS_eq])
  · exact (Real.sqrt_lt' (by norm_num [qSqrt3Hi_eq, qS_eq])).mpr (by norm_num [qSqrt3Hi_eq, qS_eq])

lemma qNode_yn_pos (i : Fin 49) : 0 < (qNode i).yn := by
  have h := checkQNodes_all i
  simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact h1

lemma qNode_yn_lt_ytLo (i : Fin 49) : ((qNode i).yn : ℝ) / qY < (qYtLo : ℝ) / qYdec := by
  have h := checkQNodes_all i
  simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hlt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hltR : ((qNode i).yn : ℝ) * qYdec < (qYtLo : ℝ) * qY := by exact_mod_cast hlt
  rw [div_lt_div_iff₀ (by norm_num [qY_eq]) (by norm_num [qYdec_eq])]
  exact hltR

lemma qNode_yn_step (i : Fin 48) :
    (qNode i.castSucc).yn < (qNode i.succ).yn ∧
      (qNode i.succ).yn - (qNode i.castSucc).yn = (2 : ℤ) ^ (qNode i.succ).k.val := by
  have h := checkQSteps_all i
  simp only [checkQStep_def, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hdiff, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (qNode i.succ).k.val := by positivity
  exact ⟨by omega, hdiff⟩

private lemma monotone_of_step {n : ℕ} {f : Fin (n + 1) → ℝ}
    (hf : ∀ i : Fin n, f i.castSucc ≤ f i.succ) : Monotone f := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change i ≤ j at hij
  suffices h : ∀ (k : ℕ) (hk : k < n + 1), i ≤ k → f ⟨i, hi⟩ ≤ f ⟨k, hk⟩ from h j hj hij
  intro k hk hik
  induction k with
  | zero =>
      have : i = 0 := by omega
      subst this
      exact le_rfl
  | succ m ih =>
      rcases eq_or_lt_of_le hik with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hf ⟨m, by omega⟩)

lemma qNode_yn_mono : Monotone (fun i : Fin 49 ↦ ((qNode i).yn : ℝ) / qY) := by
  refine monotone_of_step fun i ↦ ?_
  have h := (qNode_yn_step i).1
  have hR : ((qNode i.castSucc).yn : ℝ) ≤ ((qNode i.succ).yn : ℝ) := by
    exact_mod_cast h.le
  exact div_le_div_of_nonneg_right hR (by norm_num [qY_eq])

lemma qNode_exp_bounds (i : Fin 49) :
    ((qNode i).elo : ℝ) / qSE ≤ Real.exp (2 * (((qNode i).yn : ℝ) / qY)) ∧
      Real.exp (2 * (((qNode i).yn : ℝ) / qY)) ≤ ((qNode i).ehi : ℝ) / qSE := by
  induction i using Fin.induction with
  | zero =>
      have hs := checkQSums_ok
      simp only [checkQSums_def, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyn, hk⟩, helo⟩, hehi⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have hstep := qEStep_bounds ⟨6, by decide⟩
      have hexp : 2 * (((qNode 0).yn : ℝ) / qY) = ((2 : ℝ) ^ (6 : ℕ)) / 1024 := by
        have hyn0 : (qNode 0).yn = 64 := hyn
        rw [hyn0]
        norm_num [qY_eq]
      have hSE : (0 : ℝ) < qSE := by norm_num [qSE_eq]
      have hSstep : (0 : ℝ) < qSstep := by norm_num [qSstep_eq]
      have hdiv : (qSstep / qSE : ℤ) * qSE = qSstep := by decide
      have hdivR : ((qSstep / qSE : ℤ) : ℝ) * (qSE : ℝ) = (qSstep : ℝ) := by exact_mod_cast hdiv
      have heloR : ((qNode 0).elo : ℝ) / qSE ≤ (qEStepLo[6] : ℝ) / qSstep := by
        rw [div_le_div_iff₀ hSE hSstep]
        have h1 : ((qNode 0).elo : ℝ) * ((qSstep / qSE : ℤ) : ℝ) * (qSE : ℝ) ≤
            (qEStepLo[6] : ℝ) * (qSE : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast helo) hSE.le
        rwa [mul_assoc, hdivR] at h1
      have hehiR : (qEStepHi[6] : ℝ) / qSstep ≤ ((qNode 0).ehi : ℝ) / qSE := by
        rw [div_le_div_iff₀ hSstep hSE]
        have h1 : (qEStepHi[6] : ℝ) * (qSE : ℝ) ≤
            ((qNode 0).ehi : ℝ) * ((qSstep / qSE : ℤ) : ℝ) * (qSE : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hehi) hSE.le
        rwa [mul_assoc, hdivR] at h1
      rw [hexp]
      exact ⟨heloR.trans hstep.1, hstep.2.trans hehiR⟩
  | succ i48 ih =>
      have hs := checkQSteps_all i48
      simp only [checkQStep_def, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨hdiff, helo_step⟩, hehi_step⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have hstep := qEStep_bounds (qNode i48.succ).k
      have hadd : 2 * (((qNode i48.succ).yn : ℝ) / qY) =
          2 * (((qNode i48.castSucc).yn : ℝ) / qY) +
            ((2 : ℝ) ^ (qNode i48.succ).k.val) / 1024 := by
        have hyn_eq : ((qNode i48.succ).yn : ℝ) =
            ((qNode i48.castSucc).yn : ℝ) + ((2 : ℤ) ^ (qNode i48.succ).k.val : ℤ) := by
          have : (qNode i48.succ).yn =
              (qNode i48.castSucc).yn + (2 : ℤ) ^ (qNode i48.succ).k.val := by omega
          exact_mod_cast this
        rw [hyn_eq]
        norm_num [qY_eq]
        ring
      have hSE : (0 : ℝ) < qSE := by norm_num [qSE_eq]
      have hSstep : (0 : ℝ) < qSstep := by norm_num [qSstep_eq]
      have hqn_a := checkQNodes_all i48.castSucc
      simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hqn_a
      have ha_elo_pos : (0 : ℝ) ≤ ((qNode i48.castSucc).elo : ℝ) / qSE := by
        rcases hqn_a with
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, helo⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        have hpos : (0 : ℝ) < (qNode i48.castSucc).elo := by
          have : (0 : ℤ) < (qNode i48.castSucc).elo := lt_trans (by decide) helo
          exact_mod_cast this
        exact div_nonneg hpos.le hSE.le
      have hk_pos : (0 : ℝ) ≤ (qEStepLo[(qNode i48.succ).k.val] : ℝ) / qSstep := by
        have hk_all : ∀ k : Fin 7, 0 < qEStepLo[k.val] := by decide
        have hpos : (0 : ℝ) < qEStepLo[(qNode i48.succ).k.val] := by
          exact_mod_cast hk_all (qNode i48.succ).k
        exact div_nonneg hpos.le hSstep.le
      have hexp_eq : Real.exp (2 * (((qNode i48.succ).yn : ℝ) / qY)) =
          Real.exp (2 * (((qNode i48.castSucc).yn : ℝ) / qY)) *
            Real.exp (((2 : ℝ) ^ (qNode i48.succ).k.val) / 1024) := by
        rw [hadd, Real.exp_add]
      rw [hexp_eq]
      constructor
      · have hprod : ((qNode i48.succ).elo : ℝ) / qSE ≤
            (((qNode i48.castSucc).elo : ℝ) / qSE) *
              ((qEStepLo[(qNode i48.succ).k.val] : ℝ) / qSstep) := by
          rw [div_mul_div_comm, div_le_div_iff₀ hSE (mul_pos hSE hSstep)]
          have : ((qNode i48.succ).elo : ℝ) * qSstep ≤
              ((qNode i48.castSucc).elo : ℝ) * (qEStepLo[(qNode i48.succ).k.val] : ℝ) := by
            exact_mod_cast helo_step
          nlinarith
        exact hprod.trans (mul_le_mul ih.1 hstep.1 hk_pos (Real.exp_pos _).le)
      · have hprod : (((qNode i48.castSucc).ehi : ℝ) / qSE) *
            ((qEStepHi[(qNode i48.succ).k.val] : ℝ) / qSstep) ≤
            ((qNode i48.succ).ehi : ℝ) / qSE := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSE hSstep) hSE]
          have : ((qNode i48.castSucc).ehi : ℝ) * (qEStepHi[(qNode i48.succ).k.val] : ℝ) ≤
              ((qNode i48.succ).ehi : ℝ) * qSstep := by
            exact_mod_cast hehi_step
          nlinarith
        have hexp_k_nonneg : 0 ≤ Real.exp (((2 : ℝ) ^ (qNode i48.succ).k.val) / 1024) :=
          (Real.exp_pos _).le
        have hehi_nonneg : 0 ≤ ((qNode i48.castSucc).ehi : ℝ) / qSE :=
          (Real.exp_pos _).le.trans ih.2
        exact (mul_le_mul ih.2 hstep.2 hexp_k_nonneg hehi_nonneg).trans hprod

private lemma anti_of_neg_deriv {f f' : ℝ → ℝ} {a b yt : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbt : b < yt) (hf_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) yt, HasDerivAt f (f' y) y)
    (hf'_neg : ∀ y ∈ Set.Ioo (0 : ℝ) yt, f' y < 0) : f b ≤ f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc a b) := fun y hy ↦
      (hf_deriv y ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 hbt⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun y hy ↦ hf_deriv y ⟨lt_trans ha hy.1, lt_trans hy.2 hbt⟩)
    have hneg := hf'_neg c ⟨lt_trans ha hc.1, lt_trans hc.2 hbt⟩
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at heq
    nlinarith [sub_pos.mpr hlt]

lemma area_bounds_from_node_bounds {f f' : ℝ → ℝ} {yt : ℝ}
    (hyt_lo : (qYtLo : ℝ) / qYdec < yt) (hyt_hi : yt < (qYtHi : ℝ) / qYdec)
    (hint : IntervalIntegrable f volume 0 yt)
    (hf_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) yt, HasDerivAt f (f' y) y)
    (hf'_anti : StrictAntiOn f' (Set.Ioo (0 : ℝ) yt))
    (hf'_neg : ∀ y ∈ Set.Ioo (0 : ℝ) yt, f' y < 0)
    (hf_head_le : ∀ y ∈ Set.Ioo (0 : ℝ) (((qNode 0).yn : ℝ) / qY), f y ≤ √3 / 2)
    (hf_tail_nonneg : ∀ y ∈ Set.Ioo (((qNode 48).yn : ℝ) / qY) yt, 0 ≤ f y)
    (hf_nodes : ∀ i : Fin 49, ((qNode i).flo : ℝ) / qS ≤ f (((qNode i).yn : ℝ) / qY) ∧
      f (((qNode i).yn : ℝ) / qY) ≤ ((qNode i).fhi : ℝ) / qS)
    (hf'_nodes : ∀ i : Fin 49, ((qNode i).slo : ℝ) / qS ≤ -f' (((qNode i).yn : ℝ) / qY) ∧
      -f' (((qNode i).yn : ℝ) / qY) ≤ ((qNode i).shi : ℝ) / qS) :
    14245 / 10000 < 2 * ∫ y in (0 : ℝ)..yt, f y ∧
      2 * ∫ y in (0 : ℝ)..yt, f y < 14255 / 10000 := by
  let ys : Fin 49 → ℝ := fun i ↦ ((qNode i).yn : ℝ) / qY
  have hy0_pos : 0 < ys 0 := by
    dsimp [ys]
    have : (0 : ℝ) < (qNode 0).yn := by exact_mod_cast qNode_yn_pos 0
    exact div_pos this (by norm_num [qY_eq])
  have hy_lt_yt : ∀ i : Fin 49, ys i < yt := fun i ↦ (qNode_yn_lt_ytLo i).trans hyt_lo
  have h048 : ys 0 ≤ ys (Fin.last 48) := qNode_yn_mono (Fin.zero_le _)
  have h48_lt : ys (Fin.last 48) < yt := hy_lt_yt (Fin.last 48)
  have hint_0_48 : IntervalIntegrable f volume 0 (ys (Fin.last 48)) :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (hy0_pos.le.trans h048),
        Set.uIcc_of_le (hy0_pos.trans (h048.trans_lt h48_lt)).le]
      exact Set.Icc_subset_Icc_right h48_lt.le)
  have hint_head : IntervalIntegrable f volume 0 (ys 0) :=
    hint_0_48.mono_set (by
      rw [Set.uIcc_of_le hy0_pos.le, Set.uIcc_of_le (hy0_pos.le.trans h048)]
      exact Set.Icc_subset_Icc_right h048)
  have hint_mid : IntervalIntegrable f volume (ys 0) (ys (Fin.last 48)) :=
    hint_0_48.mono_set (by
      rw [Set.uIcc_of_le h048, Set.uIcc_of_le (hy0_pos.le.trans h048)]
      exact Set.Icc_subset_Icc_left hy0_pos.le)
  have hint_tail : IntervalIntegrable f volume (ys (Fin.last 48)) yt :=
    hint.mono_set (by
      rw [Set.uIcc_of_le h48_lt.le, Set.uIcc_of_le (hy0_pos.trans (h048.trans_lt h48_lt)).le]
      exact Set.Icc_subset_Icc_left (hy0_pos.le.trans h048))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_0_48 hint_tail
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_head hint_mid
  have hmid_sum := integral_eq_sum_fin 48 ys f qNode_yn_mono hint_mid
  have hhead_lo : ys 0 * (((qNode 0).flo : ℝ) / qS) ≤ ∫ y in (0 : ℝ)..ys 0, f y := by
    have hconst : (∫ _ in (0 : ℝ)..ys 0, (((qNode 0).flo : ℝ) / qS)) =
        ys 0 * (((qNode 0).flo : ℝ) / qS) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hy0_pos.le intervalIntegrable_const
      hint_head fun y hy ↦ ?_
    exact (hf_nodes 0).1.trans
      (anti_of_neg_deriv hy.1 hy.2.le (hy_lt_yt 0) hf_deriv hf'_neg)
  have hhead_hi : ∫ y in (0 : ℝ)..ys 0, f y ≤ ys 0 * ((qSqrt3Hi : ℝ) / (2 * qS)) := by
    have hconst : (∫ _ in (0 : ℝ)..ys 0, ((qSqrt3Hi : ℝ) / (2 * qS))) =
        ys 0 * ((qSqrt3Hi : ℝ) / (2 * qS)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hy0_pos.le hint_head
      intervalIntegrable_const fun y hy ↦ ?_
    have hsq3 : √3 / 2 ≤ (qSqrt3Hi : ℝ) / (2 * qS) := by
      have h := sqrt_three_qBounds.2
      have hrew : ((qSqrt3Hi : ℝ) / qS) / 2 = (qSqrt3Hi : ℝ) / (2 * qS) := by ring
      linarith
    exact (hf_head_le y hy).trans hsq3
  have htail_lo : 0 ≤ ∫ y in ys (Fin.last 48)..yt, f y := by
    have hconst : (∫ _ in ys (Fin.last 48)..yt, (0 : ℝ)) = 0 := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on_of_le_Ioo h48_lt.le intervalIntegrable_const
      hint_tail hf_tail_nonneg
  have htail_hi : ∫ y in ys (Fin.last 48)..yt, f y ≤
      ((qYtHi : ℝ) / qYdec - ys (Fin.last 48)) * (((qNode 48).fhi : ℝ) / qS) := by
    have hconst : (∫ _ in ys (Fin.last 48)..yt, (((qNode 48).fhi : ℝ) / qS)) =
        (yt - ys (Fin.last 48)) * (((qNode 48).fhi : ℝ) / qS) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hm : ∫ y in ys (Fin.last 48)..yt, f y ≤
        ∫ _ in ys (Fin.last 48)..yt, (((qNode 48).fhi : ℝ) / qS) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo h48_lt.le hint_tail
        intervalIntegrable_const fun y hy ↦ ?_
      have hy48_pos : 0 < ys (Fin.last 48) := lt_of_lt_of_le hy0_pos h048
      exact (anti_of_neg_deriv hy48_pos hy.1.le hy.2 hf_deriv hf'_neg).trans
        (hf_nodes (Fin.last 48)).2
    rw [hconst] at hm
    have hf48_nonneg : (0 : ℝ) ≤ ((qNode 48).fhi : ℝ) / qS := by
      have hqn := checkQNodes_all 48
      simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hqn
      rcases hqn with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have h0Z : (0 : ℤ) ≤ (qNode 48).fhi := by omega
      have h0R : (0 : ℝ) ≤ ((qNode 48).fhi : ℝ) := by exact_mod_cast h0Z
      exact div_nonneg h0R (by norm_num [qS_eq])
    exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) hf48_nonneg)
  have hseg_bounds : ∀ i : Fin 48,
      ((ys i.succ - ys i.castSucc) * (((qNode i.castSucc).flo : ℝ) / qS +
        ((qNode i.succ).flo : ℝ) / qS) / 2 ≤
          ∫ y in ys i.castSucc..ys i.succ, f y) ∧
      (∫ y in ys i.castSucc..ys i.succ, f y ≤
        (ys i.succ - ys i.castSucc) * (((qNode i.castSucc).fhi : ℝ) / qS +
          ((qNode i.succ).fhi : ℝ) / qS) / 2 +
        (ys i.succ - ys i.castSucc) ^ 2 * (((qNode i.succ).shi : ℝ) / qS -
          ((qNode i.castSucc).slo : ℝ) / qS) / 8) := by
    intro i
    have hi_lt : ys i.castSucc < ys i.succ := by
      dsimp [ys]
      have : ((qNode i.castSucc).yn : ℝ) < (qNode i.succ).yn := by
        exact_mod_cast (qNode_yn_step i).1
      exact div_lt_div_of_pos_right this (by norm_num [qY_eq])
    have hi_sub : Set.Icc (ys i.castSucc) (ys i.succ) ⊆ Set.Ioo (0 : ℝ) yt := by
      intro y hy
      have ha : 0 < ys i.castSucc := by
        dsimp [ys]
        have : (0 : ℝ) < (qNode i.castSucc).yn := by exact_mod_cast qNode_yn_pos i.castSucc
        exact div_pos this (by norm_num [qY_eq])
      exact ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 (hy_lt_yt i.succ)⟩
    have hc := concave_integral_bounds hi_lt (fun y hy ↦ hf_deriv y (hi_sub hy))
      (hf'_anti.mono hi_sub)
    constructor
    · refine le_trans ?_ hc.1
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr hi_lt).le
      exact add_le_add (hf_nodes i.castSucc).1 (hf_nodes i.succ).1
    · refine hc.2.trans ?_
      refine add_le_add ?_ ?_
      · refine div_le_div_of_nonneg_right ?_ (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr hi_lt).le
        exact add_le_add (hf_nodes i.castSucc).2 (hf_nodes i.succ).2
      · refine div_le_div_of_nonneg_right ?_ (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hdiff : f' (ys i.castSucc) - f' (ys i.succ) =
            (-f' (ys i.succ)) - (-f' (ys i.castSucc)) := by ring
        rw [hdiff]
        exact sub_le_sub (hf'_nodes i.succ).2 (hf'_nodes i.castSucc).1
  have hs := checkQSums_ok
  simp only [checkQSums_def, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hqLo⟩, hqHi⟩, _⟩, _⟩, _⟩, _⟩
  have hterm_lo : ∀ (a b c d Y S : ℝ), Y ≠ 0 → S ≠ 0 →
      (b / Y - a / Y) * (c / S + d / S) / 2 = (c + d) * (b - a) / (2 * Y * S) := by
    intro a b c d Y S hY hS
    field_simp [hY, hS]
  have hterm_hi : ∀ (a b f0 f1 s0 s1 Y Yd S : ℝ), Y ≠ 0 → Yd ≠ 0 → S ≠ 0 →
      (b / Y - a / Y) * (f0 / S + f1 / S) / 2 + (b / Y - a / Y) ^ 2 * (s1 / S - s0 / S) / 8 =
        (4 * Y * Yd * (f0 + f1) * (b - a) + Yd * (s1 - s0) * (b - a) ^ 2) /
          (8 * Y ^ 2 * Yd * S) := by
    intro a b f0 f1 s0 s1 Y Yd S hY hYd hS
    field_simp [hY, hYd, hS]
    ring
  have hsum_lo : 2 * (ys 0 * (((qNode 0).flo : ℝ) / qS) +
      ∑ i : Fin 48, (ys i.succ - ys i.castSucc) * (((qNode i.castSucc).flo : ℝ) / qS +
        ((qNode i.succ).flo : ℝ) / qS) / 2) = (qAreaLoSum : ℝ) / (qY * qS) := by
    have hadj := sumAdj_qNodes_eq_sum (fun a b ↦ (a.flo + b.flo) * (b.yn - a.yn))
    have hqeq : (qAreaLoSum : ℝ) = 2 * (qNode 0).yn * (qNode 0).flo +
        ∑ i : Fin 48, (((qNode i.castSucc).flo : ℝ) + (qNode i.succ).flo) *
          ((qNode i.succ).yn - (qNode i.castSucc).yn) := by
      rw [qAreaLoSum_eq, hadj]
      push_cast
      rfl
    rw [hqeq]
    dsimp [ys]
    have hY : (qY : ℝ) ≠ 0 := by norm_num [qY_eq]
    have hS : (qS : ℝ) ≠ 0 := by norm_num [qS_eq]
    have hsum_rw : ∑ i : Fin 48,
        ((((qNode i.succ).yn : ℝ) / qY - ((qNode i.castSucc).yn : ℝ) / qY) *
          (((qNode i.castSucc).flo : ℝ) / qS + ((qNode i.succ).flo : ℝ) / qS) / 2) =
        (∑ i : Fin 48, (((qNode i.castSucc).flo : ℝ) + (qNode i.succ).flo) *
          ((qNode i.succ).yn - (qNode i.castSucc).yn)) / (2 * qY * qS) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ hterm_lo _ _ _ _ _ _ hY hS
    rw [hsum_rw]
    have hfin : ∀ (y0 f0 Ssum Y S : ℝ), Y ≠ 0 → S ≠ 0 →
        2 * (y0 / Y * (f0 / S) + Ssum / (2 * Y * S)) =
          (2 * y0 * f0 + Ssum) / (Y * S) := by
      intro y0 f0 Ssum Y S hY' hS'
      field_simp [hY', hS']
    exact hfin _ _ _ _ _ hY hS
  have hsum_hi : 2 * (ys 0 * ((qSqrt3Hi : ℝ) / (2 * qS)) +
      (∑ i : Fin 48, ((ys i.succ - ys i.castSucc) * (((qNode i.castSucc).fhi : ℝ) / qS +
        ((qNode i.succ).fhi : ℝ) / qS) / 2 +
        (ys i.succ - ys i.castSucc) ^ 2 * (((qNode i.succ).shi : ℝ) / qS -
          ((qNode i.castSucc).slo : ℝ) / qS) / 8)) +
      ((qYtHi : ℝ) / qYdec - ys (Fin.last 48)) * (((qNode 48).fhi : ℝ) / qS)) =
      (qAreaHiSum : ℝ) / (4 * qY ^ 2 * qYdec * qS) := by
    have hadj := sumAdj_qNodes_eq_sum (fun a b ↦
      let hn := b.yn - a.yn
      4 * qY * qYdec * (a.fhi + b.fhi) * hn + qYdec * (b.shi - a.slo) * hn ^ 2)
    have hqeq : (qAreaHiSum : ℝ) = 4 * (qNode 0).yn * qY * qYdec * qSqrt3Hi +
        (∑ i : Fin 48, (4 * qY * qYdec * (((qNode i.castSucc).fhi : ℝ) + (qNode i.succ).fhi) *
          ((qNode i.succ).yn - (qNode i.castSucc).yn) +
          qYdec * (((qNode i.succ).shi : ℝ) - (qNode i.castSucc).slo) *
            ((qNode i.succ).yn - (qNode i.castSucc).yn) ^ 2)) +
        8 * qY * (qNode 48).fhi * (qYtHi * qY - (qNode 48).yn * qYdec) := by
      rw [qAreaHiSum_eq, hadj]
      push_cast
      rfl
    rw [hqeq]
    dsimp [ys]
    have hY : (qY : ℝ) ≠ 0 := by norm_num [qY_eq]
    have hYd : (qYdec : ℝ) ≠ 0 := by norm_num [qYdec_eq]
    have hS : (qS : ℝ) ≠ 0 := by norm_num [qS_eq]
    have hsum_rw : (∑ i : Fin 48,
        ((((qNode i.succ).yn : ℝ) / qY - ((qNode i.castSucc).yn : ℝ) / qY) *
          (((qNode i.castSucc).fhi : ℝ) / qS + ((qNode i.succ).fhi : ℝ) / qS) / 2 +
        (((qNode i.succ).yn : ℝ) / qY - ((qNode i.castSucc).yn : ℝ) / qY) ^ 2 *
          (((qNode i.succ).shi : ℝ) / qS - ((qNode i.castSucc).slo : ℝ) / qS) / 8)) =
        (∑ i : Fin 48, (4 * (qY : ℝ) * (qYdec : ℝ) *
            (((qNode i.castSucc).fhi : ℝ) + (qNode i.succ).fhi) *
            (((qNode i.succ).yn : ℝ) - (qNode i.castSucc).yn) +
          (qYdec : ℝ) * (((qNode i.succ).shi : ℝ) - (qNode i.castSucc).slo) *
            (((qNode i.succ).yn : ℝ) - (qNode i.castSucc).yn) ^ 2)) /
          (8 * (qY : ℝ) ^ 2 * (qYdec : ℝ) * (qS : ℝ)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ hterm_hi _ _ _ _ _ _ _ _ _ hY hYd hS
    rw [hsum_rw]
    have hfin : ∀ (y0 y48 ytHi f48 sq3 Ssum Y Yd S : ℝ), Y ≠ 0 → Yd ≠ 0 → S ≠ 0 →
        2 * (y0 / Y * (sq3 / (2 * S)) + Ssum / (8 * Y ^ 2 * Yd * S) +
          (ytHi / Yd - y48 / Y) * (f48 / S)) =
          (4 * y0 * Y * Yd * sq3 + Ssum + 8 * Y * f48 * (ytHi * Y - y48 * Yd)) /
            (4 * Y ^ 2 * Yd * S) := by
      intro y0 y48 ytHi f48 sq3 Ssum Y Yd S hY' hYd' hS'
      field_simp [hY', hYd', hS']
      ring
    exact hfin _ _ _ _ _ _ _ _ _ hY hYd hS
  have hmid_lo : ∑ i : Fin 48, (ys i.succ - ys i.castSucc) * (((qNode i.castSucc).flo : ℝ) / qS +
      ((qNode i.succ).flo : ℝ) / qS) / 2 ≤ ∫ y in ys 0..ys (Fin.last 48), f y := by
    rw [hmid_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hseg_bounds i).1
  have hmid_hi : ∫ y in ys 0..ys (Fin.last 48), f y ≤
      ∑ i : Fin 48, ((ys i.succ - ys i.castSucc) * (((qNode i.castSucc).fhi : ℝ) / qS +
        ((qNode i.succ).fhi : ℝ) / qS) / 2 +
        (ys i.succ - ys i.castSucc) ^ 2 * (((qNode i.succ).shi : ℝ) / qS -
          ((qNode i.castSucc).slo : ℝ) / qS) / 8) := by
    rw [hmid_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hseg_bounds i).2
  have htot_eq : ∫ y in (0 : ℝ)..yt, f y = (∫ y in (0 : ℝ)..ys 0, f y) +
      (∫ y in ys 0..ys (Fin.last 48), f y) + (∫ y in ys (Fin.last 48)..yt, f y) := by
    rw [← hsplit1, ← hsplit2]
  constructor
  · have h1 : 14245 / 10000 < (qAreaLoSum : ℝ) / (qY * qS) := by
      rw [lt_div_iff₀ (by norm_num [qY_eq, qS_eq])]
      have : (14245 : ℝ) * qY * qS < 10000 * qAreaLoSum := by exact_mod_cast hqLo
      linarith
    linarith [htot_eq, hhead_lo, hmid_lo, htail_lo, hsum_lo, h1]
  · have h2 : (qAreaHiSum : ℝ) / (4 * qY ^ 2 * qYdec * qS) < 14255 / 10000 := by
      rw [div_lt_iff₀ (by norm_num [qY_eq, qYdec_eq, qS_eq])]
      have : (10000 : ℝ) * qAreaHiSum < 14255 * 4 * qY ^ 2 * qYdec * qS := by exact_mod_cast hqHi
      linarith
    linarith [htot_eq, hhead_hi, hmid_hi, htail_hi, hsum_hi, h2]

lemma exp_two_ytLo_le :
    Real.exp (2 * (104362 / 100000 : ℝ)) ≤ 8062633 / 1000000 := by
  have hb := exp_bound_nonneg_le_one (x := (104362 / 200000 : ℝ))
    (by norm_num) (by norm_num) (n := 10) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  have hexp_le : Real.exp (104362 / 200000 : ℝ) ≤ 16850749 / 10000000 := by
    norm_num [Nat.factorial] at hb
    linarith [hb.2]
  have hexp4 : Real.exp (2 * (104362 / 100000 : ℝ)) =
      (Real.exp (104362 / 200000 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hexp4]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 4).trans (by norm_num)

lemma exp_two_ytHi_ge :
    (80627927 / 10000000 : ℝ) ≤ Real.exp (2 * (104363 / 100000 : ℝ)) := by
  have hb := exp_bound_nonneg_le_one (x := (104363 / 200000 : ℝ))
    (by norm_num) (by norm_num) (n := 10) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  have hle_exp : (16850833 / 10000000 : ℝ) ≤ Real.exp (104363 / 200000 : ℝ) := by
    norm_num [Nat.factorial] at hb
    linarith [hb.1]
  have hexp4 : Real.exp (2 * (104363 / 100000 : ℝ)) =
      (Real.exp (104363 / 200000 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hexp4]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hle_exp 4)

end Papers.arxiv_2307_13478
