module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.HillCodimInertia
public import Papers.arxiv_2310_03467.HillSpectrum
public import Papers.arxiv_2310_03467.PeriodMonotonicity
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Piecewise-$C^1$ Odd Periodic Cut-Off Lifting to `H1Per L` (arXiv:2310.03467)

This module defines the odd $L$-periodic cut-off `oddCutoffFun L a b u` for $0 \le a < b \le L/2$
with $u(a) = u(b) = 0$, lifts it to an odd element of `H1Per L` (`exists_oddCutoff_H1`), and
computes its diagonal quadratic form `hillForm1_oddCutoff_self_eq_zero`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open PeriodicSobolev (toL2 toLower val_add val_smul val_toLower val_zero toL2_apply toL2_toLower)
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-- Canonical representative of `x` modulo `L > 0` in `[0, L)`. -/
def periodMod (L x : ℝ) : ℝ := x - L * (⌊x / L⌋ : ℝ)

private def oddCutoffBase (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ a then 0 else if x ≤ b then u x else 0

/-- Odd $L$-periodic piecewise-$C^1$ cut-off of a function `u` vanishing at `a` and `b`
($0 \le a < b \le L/2$), equal to `u` on `[a, b]` and `-u(L - x)` on `[L - b, L - a]`. -/
def oddCutoffFun (L a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  oddCutoffBase a b u (periodMod L x) - oddCutoffBase a b u (L - periodMod L x)

private def oddCutoffDerivBase (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if a < x ∧ x < b then deriv u x else 0

private def oddCutoffDeriv (L a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  oddCutoffDerivBase a b u (periodMod L x) + oddCutoffDerivBase a b u (L - periodMod L x)

section Sec2
variable {L a b : ℝ}

/-- Periodicity of `periodMod L` for `L > 0`. -/
theorem periodMod_periodic (hL : 0 < L) : Function.Periodic (periodMod L) L := fun x ↦ by
  dsimp [periodMod]; rw [add_div, div_self hL.ne', Int.floor_add_one]; push_cast; ring

/-- Fixed-point property `periodMod L x = x` on `[0, L)`. -/
theorem periodMod_eq_self (hL : 0 < L) {x : ℝ} (hx0 : 0 ≤ x) (hxL : x < L) :
    periodMod L x = x := by
  simp [periodMod, Int.floor_eq_zero_iff.2 ⟨div_nonneg hx0 hL.le, (div_lt_one hL).2 hxL⟩]

/-- Range bound `periodMod L x ∈ [0, L)` for `L > 0`. -/
theorem periodMod_mem_Ico (hL : 0 < L) (x : ℝ) :
    0 ≤ periodMod L x ∧ periodMod L x < L := by
  have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (x / L)) hL.le
  have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / L)) hL
  rw [mul_div_cancel₀ _ hL.ne'] at h1 h2
  exact ⟨by dsimp [periodMod]; linarith, by dsimp [periodMod]; linarith⟩

/-- Reduction of an $L$-periodic function to `periodMod L x`. -/
theorem periodic_eq_periodMod {f : ℝ → ℝ} (hf : Function.Periodic f L) (x : ℝ) :
    f x = f (periodMod L x) := by
  have h1 := (hf.int_mul ⌊x / L⌋) (periodMod L x)
  rwa [show periodMod L x + (⌊x / L⌋ : ℝ) * L = x by dsimp [periodMod]; ring] at h1

private theorem oddCutoffFun_periodic (a b : ℝ) (hL : 0 < L) (u : ℝ → ℝ) :
    Function.Periodic (oddCutoffFun L a b u) L := fun x ↦ by
  dsimp [oddCutoffFun]; rw [periodMod_periodic hL x]

private theorem oddCutoffDeriv_periodic (a b : ℝ) (hL : 0 < L) (u : ℝ → ℝ) :
    Function.Periodic (oddCutoffDeriv L a b u) L := fun x ↦ by
  dsimp [oddCutoffDeriv]; rw [periodMod_periodic hL x]

private theorem continuous_periodMod_comp (hL : 0 < L) {q : ℝ → ℝ}
    (hq : Continuous q) (hq0 : q 0 = 0) (hqL : q L = 0) :
    Continuous fun x ↦ q (periodMod L x) := by
  rw [continuous_iff_continuousAt]; intro x; let k : ℤ := ⌊x / L⌋
  have hmem := periodMod_mem_Ico hL x
  have hfl (m : ℤ) {t : ℝ} (h1 : L * (m : ℝ) ≤ t) (h2 : t < L * ((m : ℝ) + 1)) : ⌊t / L⌋ = m :=
    Int.floor_eq_iff.2 ⟨(le_div_iff₀ hL).2 (by linarith), (div_lt_iff₀ hL).2 (by linarith)⟩
  by_cases hr : 0 < periodMod L x
  · refine (hq.comp (continuous_id.sub (continuous_const (y := L * (k : ℝ))))).continuousAt.congr
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (show x ∈ Ioo (L * (k : ℝ))
        (L * ((k : ℝ) + 1)) from ⟨by dsimp [periodMod] at hr; linarith,
          by dsimp [periodMod] at hmem; linarith⟩)) fun t ht ↦ by
        simp [periodMod, hfl k ht.1.le ht.2])
  · have hxk : x = L * (k : ℝ) := by
      have := le_antisymm (not_lt.1 hr) hmem.1; dsimp [periodMod] at this; linarith
    let g : ℝ → ℝ := fun t ↦
      if t ≤ L * (k : ℝ) then q (t - L * ((k : ℝ) - 1)) else q (t - L * (k : ℝ))
    have hg : Continuous g :=
      (hq.comp (continuous_id.sub (continuous_const (y := L * ((k : ℝ) - 1))))).if_le
        (hq.comp (continuous_id.sub (continuous_const (y := L * (k : ℝ)))))
        continuous_id (continuous_const (y := L * (k : ℝ))) fun t ht ↦ by
        dsimp only [Function.comp_def, Pi.sub_apply, id_eq]
        rw [ht, show L * (k : ℝ) - L * ((k : ℝ) - 1) = L by ring, sub_self, hqL, hq0]
    refine hg.continuousAt.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds
      (show x ∈ Ioo (L * ((k : ℝ) - 1)) (L * ((k : ℝ) + 1)) from ⟨by linarith, by linarith⟩))
      fun t ht ↦ ?_)
    dsimp only [g, periodMod]; by_cases htk : t < L * (k : ℝ)
    · rw [ite_eq_left_iff.2 fun h ↦ (h htk.le).elim,
        hfl (k - 1) (by push_cast; linarith [ht.1]) (by push_cast; linarith)]; push_cast; rfl
    · push Not at htk; have hf := hfl k htk ht.2; split_ifs with hle
      · rw [hf, le_antisymm hle htk, sub_self,
          show L * (k : ℝ) - L * ((k : ℝ) - 1) = L by ring, hq0, hqL]
      · rw [hf]

private theorem oddCutoffFun_continuous {u : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L / 2)
    (hu : Continuous u) (hua : u a = 0) (hub : u b = 0) : Continuous (oddCutoffFun L a b u) := by
  have hbase : Continuous (oddCutoffBase a b u) := continuous_const.if_le
    (hu.if_le continuous_const continuous_id continuous_const fun x hx ↦ by rw [hx, hub])
    continuous_id continuous_const fun x hx ↦ by rw [hx]; split_ifs <;> simp [hua]
  have h0 : oddCutoffBase a b u 0 = 0 := by simp [oddCutoffBase, ha]
  have hL' : oddCutoffBase a b u L = 0 := by simp only [oddCutoffBase]; split_ifs <;> linarith
  exact continuous_periodMod_comp (by linarith)
    (hbase.sub (hbase.comp (continuous_const.sub continuous_id)))
    (by simp [h0, hL']) (by simp [h0, hL'])

private theorem oddCutoffFun_eq_Ioo_indicator {u : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ L / 2) (hub : u b = 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) L) :
    oddCutoffFun L a b u x =
      (Ioo a b).indicator u x - (Ioo (L - b) (L - a)).indicator (fun t ↦ u (L - t)) x := by
  have hbase (y : ℝ) : oddCutoffBase a b u y = (Ioo a b).indicator u y := by
    simp only [oddCutoffBase, Set.indicator, Set.mem_Ioo]
    by_cases h1 : y ≤ a; · simp [h1, not_lt.2 h1]
    · by_cases h2 : y < b; · simp [h1, h2, h2.le, lt_of_not_ge h1]
      · by_cases h3 : y = b; · simp [h3, hub]
        · simp [h1, h2, show ¬y ≤ b from fun h ↦ h3 (le_antisymm h (le_of_not_gt h2))]
  have hiff : (a < L - x ∧ L - x < b) ↔ (L - b < x ∧ x < L - a) :=
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [oddCutoffFun, periodMod_eq_self (by linarith) hx.1.le hx.2, hbase, hbase]
  simp only [Set.indicator, Set.mem_Ioo, hiff]

private theorem oddCutoffDeriv_eq_Ioo_indicator {u : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ L / 2) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) L) :
    oddCutoffDeriv L a b u x = (Ioo a b).indicator (deriv u) x +
      (Ioo (L - b) (L - a)).indicator (fun t ↦ deriv u (L - t)) x := by
  have hiff : (a < L - x ∧ L - x < b) ↔ (L - b < x ∧ x < L - a) :=
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  simp only [oddCutoffDeriv, periodMod_eq_self (by linarith) hx.1.le hx.2, oddCutoffDerivBase,
    Set.indicator, Set.mem_Ioo, hiff]

private theorem integral_zero_L_of_Ioo_symm (hL : 0 < L) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ L / 2) {F G : ℝ → ℝ} (hG_cont : Continuous G) (hF_eq : ∀ x ∈ Ioo (0 : ℝ) L, F x =
      (Ioo a b).indicator G x + (Ioo (L - b) (L - a)).indicator (fun t ↦ G (L - t)) x) :
    (∫ x in (0 : ℝ)..L, F x) = 2 * ∫ x in a..b, G x := by
  have hG2 : Continuous fun t ↦ G (L - t) := hG_cont.comp (continuous_const.sub continuous_id)
  have hsub : (∫ x in (L - b)..(L - a), G (L - x)) = ∫ x in a..b, G x := by
    have h := intervalIntegral.integral_comp_sub_left G L (a := L - b) (b := L - a)
    simpa only [sub_sub_cancel] using h
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hF_eq, integral_add
      ((hG_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator measurableSet_Ioo)
      ((hG2.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator measurableSet_Ioo),
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.2 (Ioo_subset_Ioo ha (by linarith)),
    Set.inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith)),
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le,
    ← intervalIntegral.integral_of_le (by linarith : L - b ≤ L - a), hsub, ← two_mul]

private theorem oddCutoffDeriv_memLp [hL : Fact (0 < L)] {u : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L / 2) (hu_c1 : ContDiff ℝ 1 u) :
    MemLp (liftPeriodicToTorus L (oddCutoffDeriv L a b u)
      (oddCutoffDeriv_periodic a b hL.out u)) 2 (periodicBoxMeasure 1 L) := by
  let g := oddCutoffDeriv L a b u; have hg_per := oddCutoffDeriv_periodic a b hL.out u
  have hdu_c : Continuous (deriv u) := hu_c1.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hdu_c.continuousOn
  let χ : ℕ → ℝ → ℝ := fun n t ↦ max 0 (min 1 ((n : ℝ) * min (t - a) (b - t)))
  have hχ0 (n : ℕ) {t : ℝ} (ht : t ≤ a ∨ b ≤ t) : χ n t = 0 :=
    max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg
      (ht.elim (fun h ↦ (min_le_left _ _).trans (sub_nonpos.2 h))
        (fun h ↦ (min_le_right _ _).trans (sub_nonpos.2 h)))))
  have hχ_lim (t : ℝ) : Tendsto (fun n ↦ χ n t * deriv u t) atTop
      (𝓝 (oddCutoffDerivBase a b u t)) := by
    by_cases h : a < t ∧ t < b
    · have hd : 0 < min (t - a) (b - t) := lt_min (sub_pos.2 h.1) (sub_pos.2 h.2)
      obtain ⟨N, hN⟩ := exists_nat_gt (min (t - a) (b - t))⁻¹
      simpa [oddCutoffDerivBase, h] using tendsto_const_nhds.congr'
        (f₂ := fun n ↦ χ n t * deriv u t) (by
          filter_upwards [eventually_ge_atTop N] with n hn
          have hm : 1 ≤ (n : ℝ) * min (t - a) (b - t) :=
            (inv_mul_cancel₀ hd.ne').symm.trans_le
              (mul_le_mul_of_nonneg_right (hN.le.trans (Nat.cast_le.2 hn)) hd.le)
          simp [χ, min_eq_left hm])
    · simp [oddCutoffDerivBase, h, fun n ↦ hχ0 n (by by_contra hn; push Not at hn; exact h hn)]
  let gn : ℕ → ℝ → ℝ := fun n x ↦ χ n (periodMod L x) * deriv u (periodMod L x) +
    χ n (L - periodMod L x) * deriv u (L - periodMod L x)
  have hgn_p (n : ℕ) : Function.Periodic (gn n) L := fun x ↦ by
    dsimp [gn]; rw [periodMod_periodic hL.out x]
  have hχ_c (n : ℕ) : Continuous (χ n) := continuous_const.max (continuous_const.min
    (continuous_const.mul ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id))))
  refine MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
    (continuous_liftPeriodicToTorus (continuous_periodMod_comp hL.out (((hχ_c n).mul hdu_c).add
      (((hχ_c n).comp (continuous_const.sub continuous_id)).mul
        (hdu_c.comp (continuous_const.sub continuous_id))))
      (by simp [hχ0 n (Or.inl ha), hχ0 n (Or.inr (by linarith))])
      (by simp [hχ0 n (Or.inr (by linarith)), hχ0 n (Or.inl ha)])) (hgn_p n)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ by
      obtain ⟨x, rfl⟩ := exists_toTorus1_eq hL.out.ne' z
      rw [liftPeriodicToTorus_toTorus1 hL.out.ne' g hg_per x]
      exact ((hχ_lim (periodMod L x)).add (hχ_lim (L - periodMod L x))).congr fun n ↦
        (liftPeriodicToTorus_toTorus1 hL.out.ne' (gn n) (hgn_p n) x).symm))
    (2 * max C 0) (Filter.Eventually.of_forall fun z ↦ by
      obtain ⟨x, rfl⟩ := exists_toTorus1_eq hL.out.ne' z
      rw [liftPeriodicToTorus_toTorus1 hL.out.ne' g hg_per, Real.norm_eq_abs]
      have hb' (y : ℝ) : |oddCutoffDerivBase a b u y| ≤ max C 0 := by
        dsimp [oddCutoffDerivBase]; split_ifs with h
        · exact (hC y ⟨h.1.le, h.2.le⟩).trans (le_max_left _ _)
        · simp [le_max_right C 0]
      dsimp only [g, oddCutoffDeriv]
      linarith [abs_add_le (oddCutoffDerivBase a b u (periodMod L x))
        (oddCutoffDerivBase a b u (L - periodMod L x)),
        hb' (periodMod L x), hb' (L - periodMod L x)])

private theorem integral_zero_L_eq_zero_of_antisymm (hL : 0 < L) {F : ℝ → ℝ}
    (hanti : ∀ x ∈ Ioo (0 : ℝ) L, F (L - x) = -F x) : (∫ x in (0 : ℝ)..L, F x) = 0 := by
  have hc := intervalIntegral.integral_comp_sub_left F L (a := (0 : ℝ)) (b := L)
  simp only [sub_self, sub_zero] at hc
  have hsub : (∫ x in (0 : ℝ)..L, F x) = -(∫ x in (0 : ℝ)..L, F x) := by
    nth_rw 1 [← hc]; rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]; exact setIntegral_congr_fun measurableSet_Ioo hanti
  linarith

private theorem oddCutoff_fourier_coeffs (hL : 0 < L) {u : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L / 2)
    (hu_c1 : ContDiff ℝ 1 u) (hua : u a = 0) (hub : u b = 0) (k : Fin 1 → ℤ) :
    torusCosCoeff (liftPeriodicToTorus L (oddCutoffFun L a b u)
      (oddCutoffFun_periodic a b hL u)) k = 0 ∧
    torusSinCoeff (liftPeriodicToTorus L (oddCutoffDeriv L a b u)
      (oddCutoffDeriv_periodic a b hL u)) k = 0 ∧
    torusCosCoeff (liftPeriodicToTorus L (oddCutoffDeriv L a b u)
      (oddCutoffDeriv_periodic a b hL u)) k =
      -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff (liftPeriodicToTorus L (oddCutoffFun L a b u)
        (oddCutoffFun_periodic a b hL u)) k := by
  let ωk : ℝ := 2 * Real.pi * (k 0 : ℝ) / L
  have harg (x : ℝ) : 2 * Real.pi * (k 0 : ℝ) * x / L = ωk * x := by dsimp [ωk]; ring
  have hsh (x : ℝ) : -(ωk * x) - ((-(k 0) : ℤ) : ℝ) * (2 * Real.pi) = ωk * (L - x) := by
    dsimp [ωk]; push_cast; field_simp [hL.ne']; ring
  have hcos (x : ℝ) : Real.cos (ωk * (L - x)) = Real.cos (ωk * x) := by
    rw [← hsh x, Real.cos_sub_int_mul_two_pi, Real.cos_neg]
  have hsin (x : ℝ) : Real.sin (ωk * (L - x)) = -Real.sin (ωk * x) := by
    rw [← hsh x, Real.sin_sub_int_mul_two_pi, Real.sin_neg]
  have hf_sym : ∀ x ∈ Ioo (0 : ℝ) L, oddCutoffFun L a b u (L - x) = -oddCutoffFun L a b u x :=
    fun x hx ↦ by dsimp [oddCutoffFun]; rw [periodMod_eq_self hL hx.1.le hx.2,
      periodMod_eq_self hL (by linarith [hx.2]) (by linarith [hx.1]), sub_sub_cancel]; ring
  have hg_sym : ∀ x ∈ Ioo (0 : ℝ) L, oddCutoffDeriv L a b u (L - x) = oddCutoffDeriv L a b u x :=
    fun x hx ↦ by dsimp [oddCutoffDeriv]; rw [periodMod_eq_self hL hx.1.le hx.2,
      periodMod_eq_self hL (by linarith [hx.2]) (by linarith [hx.1]), sub_sub_cancel, add_comm]
  have hint_g : (∫ x in (0 : ℝ)..L, Real.cos (ωk * x) * oddCutoffDeriv L a b u x) =
      2 * ∫ x in a..b, Real.cos (ωk * x) * deriv u x :=
    integral_zero_L_of_Ioo_symm hL ha hab hb ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).mul (hu_c1.continuous_deriv le_rfl)) fun x hx ↦ by
      rw [oddCutoffDeriv_eq_Ioo_indicator ha hab hb hx]
      simp only [Set.indicator, Set.mem_Ioo, hcos]; split_ifs <;> ring
  have hint_f : (∫ x in (0 : ℝ)..L, (-Real.sin (ωk * x)) * oddCutoffFun L a b u x) =
      -2 * ∫ x in a..b, Real.sin (ωk * x) * u x := by
    have h1 := integral_zero_L_of_Ioo_symm hL ha hab hb
      (F := fun x ↦ (-Real.sin (ωk * x)) * oddCutoffFun L a b u x)
      (G := fun t ↦ (-Real.sin (ωk * t)) * u t)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.mul hu_c1.continuous)
      fun x hx ↦ by rw [oddCutoffFun_eq_Ioo_indicator ha hab hb hub hx]
                    simp only [Set.indicator, Set.mem_Ioo, hsin]; split_ifs <;> ring
    have hneg : (∫ x in a..b, (-Real.sin (ωk * x)) * u x) =
        -(∫ x in a..b, Real.sin (ωk * x) * u x) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [h1, hneg]; ring
  have hibp : (∫ x in a..b, Real.cos (ωk * x) * deriv u x) =
      ωk * ∫ x in a..b, Real.sin (ωk * x) * u x := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun x ↦ Real.cos (ωk * x))
      (u' := fun x ↦ -Real.sin (ωk * x) * ωk) (v := u) (v' := deriv u) (a := a) (b := b)
      (fun x _ ↦ by simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (ωk * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ωk))
      (fun x _ ↦ (hu_c1.differentiable one_ne_zero x).hasDerivAt)
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.mul
        continuous_const).intervalIntegrable a b)
      ((hu_c1.continuous_deriv le_rfl).intervalIntegrable a b)
    rw [hua, hub, mul_zero, mul_zero, sub_self, zero_sub] at h1
    rw [h1, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  refine ⟨by rw [torusCosCoeff_liftPeriodicToTorus hL _ k]; simp_rw [harg]
             rw [integral_zero_L_eq_zero_of_antisymm hL fun x hx ↦ by
               rw [hcos, hf_sym x hx]; ring, mul_zero],
          by rw [torusSinCoeff_liftPeriodicToTorus hL _ k]; simp_rw [harg]
             rw [integral_zero_L_eq_zero_of_antisymm hL fun x hx ↦ by
               rw [hsin, hg_sym x hx]; ring, mul_zero],
          by rw [torusCosCoeff_liftPeriodicToTorus hL _ k,
                 torusSinCoeff_liftPeriodicToTorus hL _ k]
             simp_rw [harg]; rw [hint_g, hint_f, hibp]; ring⟩
end Sec2

/-- Additivity of `oddCutoffFun` across contiguous subintervals `[a, c]` and `[c, b]`. -/
theorem oddCutoffFun_add_split {L a c b : ℝ} (u : ℝ → ℝ) (hac : a ≤ c) (hcb : c ≤ b) (x : ℝ) :
    oddCutoffFun L a c u x + oddCutoffFun L c b u x = oddCutoffFun L a b u x := by
  dsimp only [oddCutoffFun]
  have hb (r : ℝ) : oddCutoffBase a c u r + oddCutoffBase c b u r = oddCutoffBase a b u r := by
    dsimp [oddCutoffBase]
    by_cases h1 : r ≤ a; · simp [h1, h1.trans hac]
    · by_cases h2 : r ≤ c; · simp [h1, h2, h2.trans hcb]
      · simp [h1, h2]
  linarith [hb (periodMod L x), hb (L - periodMod L x)]

/-- Explicit evaluation of `oddCutoffFun L a b u` on `(0, L/2)` when `u b = 0`. -/
theorem odd_cutoff_eval_eq {L a b : ℝ} {u : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ L / 2) (hub : u b = 0) {x : ℝ} (hx0 : 0 < x) (hxL : x < L / 2) :
    oddCutoffFun L a b u x = if a < x ∧ x < b then u x else 0 := by
  rw [oddCutoffFun_eq_Ioo_indicator ha hab hb hub ⟨hx0, by linarith⟩]; simp only [Set.indicator,
    Set.mem_Ioo]; split_ifs with h1 h2 h3 <;>
    first | (exfalso; linarith [h2.1, hb, hxL]) | (exfalso; linarith [h3.1, hb, hxL]) | ring

/-- Any piecewise-$C^1$ odd $L$-periodic cut-off `oddCutoffFun L a b u` ($0 \le a < b \le L/2$,
$u(a) = u(b) = 0$) lifts to `H1Per L` as an odd function with exact gradient energy
$2 \int_a^b (u'(x))^2\,dx$. -/
theorem exists_oddCutoff_H1 {L a b : ℝ} [hL : Fact (0 < L)] {u : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L / 2)
    (hu_c1 : ContDiff ℝ 1 u) (hua : u a = 0) (hub : u b = 0) :
    ∃ v : H1Per L, IsOddL2 v.val ∧ eval1D v = oddCutoffFun L a b u ∧
      periodicGradEnergy 1 L v = 2 * ∫ x in a..b, (deriv u x) ^ 2 := by
  let f := oddCutoffFun L a b u; let g := oddCutoffDeriv L a b u
  have hf_p := oddCutoffFun_periodic a b hL.out u
  have hg_p := oddCutoffDeriv_periodic a b hL.out u
  have hf_c := oddCutoffFun_continuous ha hab hb hu_c1.continuous hua hub
  let fL2 : L2Per L := ((continuous_liftPeriodicToTorus hf_c hf_p).memLp_of_hasCompactSupport
    (.of_compactSpace _)).toLp (liftPeriodicToTorus L f hf_p)
  let du : L2Per L := (oddCutoffDeriv_memLp ha hab hb hu_c1).toLp (liftPeriodicToTorus L g hg_p)
  have hf_ae : (fL2 : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicToTorus L f hf_p := MemLp.coeFn_toLp _
  have hdu_ae : (du : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicToTorus L g hg_p := MemLp.coeFn_toLp _
  have hcoeff (k : Fin 1 → ℤ) : torusCosCoeff fL2 k = 0 ∧
      torusCosCoeff du k = -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff fL2 k ∧
      torusSinCoeff du k = (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff fL2 k := by
    obtain ⟨h1, h2, h3⟩ := oddCutoff_fourier_coeffs hL.out ha hab hb hu_c1 hua hub k
    rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hf_ae) k,
      torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hf_ae) k,
      torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hdu_ae) k,
      torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hdu_ae) k,
      h1, h2, h3, mul_zero]; exact ⟨rfl, rfl, rfl⟩
  have hsum (w : L2Per L) : Summable fun k : Fin 1 → ℤ ↦
      torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2 :=
    ((hasSum_norm_sq_periodicBoxMeasure hL.out w).summable.mul_left L⁻¹).congr fun k ↦ by
      rw [pow_one, ← mul_assoc, inv_mul_cancel₀ hL.out.ne', one_mul]
  let v : H1Per L := ⟨fL2, (memPeriodicSobolev_iff L 1 fL2).2 <|
    ((hsum fL2).add (hsum du)).congr fun k ↦ by
      rw [pow_one, (hcoeff k).2.1, (hcoeff k).2.2, periodicFreqSq_def, Fin.sum_univ_one]; ring⟩
  refine ⟨v, (isOddL2_def fL2).2 fun k ↦ (hcoeff k).1, ?_, ?_⟩
  · have heq := ((continuous_evalTorus v).ae_eq_iff_eq volume
      (continuous_liftPeriodicToTorus hf_c hf_p)).1
      ((ae_periodicBoxMeasure_iff hL.out).1 ((evalTorus_ae_eq v).symm.trans hf_ae))
    exact funext fun x ↦ by
      rw [eval1D_eq_evalTorus, heq, liftPeriodicToTorus_toTorus1 hL.out.ne' f hf_p x]
  · have hen : periodicGradEnergy 1 L v = ‖du‖ ^ 2 :=
      (hasSum_periodicGradEnergy v).unique
        ((hasSum_norm_sq_periodicBoxMeasure hL.out du).congr_fun fun k ↦ by
          rw [(hcoeff k).2.1, (hcoeff k).2.2, periodicFreqSq_def, Fin.sum_univ_one]; ring)
    rw [hen, ← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_congr_ae (g := fun z ↦ (liftPeriodicToTorus L g hg_p z) ^ 2) (by
        filter_upwards [hdu_ae] with z hz
        rw [hz]; simp only [RCLike.inner_apply, conj_trivial, sq]),
      integral_periodicBoxMeasure_eq_intervalIntegral hL.out]
    refine integral_zero_L_of_Ioo_symm hL.out ha hab hb ((hu_c1.continuous_deriv le_rfl).pow 2)
      fun x hx ↦ ?_
    rw [liftPeriodicToTorus_toTorus1 hL.out.ne' g hg_p x]; dsimp [g]
    rw [oddCutoffDeriv_eq_Ioo_indicator ha hab hb hx]; simp only [Set.indicator, Set.mem_Ioo]
    split_ifs with h1 h2 <;> first | (exfalso; linarith [h1.2, h2.1]) | ring

/-- Integration by parts $\int_a^b (u')^2 = -\int_a^b u u''$ when boundary terms agree. -/
theorem intervalIntegral_ibp_zero_boundary {a b : ℝ} {u : ℝ → ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (hbd : u b * deriv u b = u a * deriv u a) :
    (∫ x in a..b, (deriv u x) ^ 2) = -(∫ x in a..b, u x * deriv (deriv u) x) := by
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hu_c2.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ ↦ ((contDiff_succ_iff_deriv.1 hu_c2).2.2.differentiable one_ne_zero x).hasDerivAt)
    ((hu_c2.continuous_deriv (by norm_num)).intervalIntegrable a b)
    (((contDiff_succ_iff_deriv.1 hu_c2).2.2.continuous_deriv le_rfl).intervalIntegrable a b)
  rw [hbd, sub_self, zero_sub] at h1
  rw [show (fun x ↦ (deriv u x) ^ 2) = fun x ↦ deriv u x * deriv u x from funext fun _ ↦ sq _]
  linarith

/-- If `u` solves $-u'' + Q_1 u = 0$ on $[a, b]$ ($0 \le a < b \le L/2$) with $u(a) = u(b) = 0$
and `φ` is odd or even (so $Q_1(L - x) = Q_1(x)$), then the quadratic form `hillForm1` vanishes
on the odd periodic cut-off of `u`. -/
theorem hillForm1_oddCutoff_self_eq_zero {L α ω a b : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (hφ_abs_even : ∀ x, |φ (-x)| = |φ x|) {u : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L / 2)
    (hu_c2 : ContDiff ℝ 2 u) (hua : u a = 0) (hub : u b = 0)
    (hode : ∀ x ∈ Icc a b, -(deriv (deriv u) x) + potential1 α ω φ x * u x = 0)
    {v : H1Per L} (hv_eval : eval1D v = oddCutoffFun L a b u)
    (hv_grad : periodicGradEnergy 1 L v = 2 * ∫ x in a..b, (deriv u x) ^ 2) :
    hillForm1 L α ω hα φ hφ_cont hφ_per v v = 0 := by
  have hQ_sym (x : ℝ) : potential1 α ω φ (L - x) = potential1 α ω φ x := by
    have hp := hφ_per (-x); rw [show -x + L = L - x by ring] at hp
    simp only [potential1_apply, hp, hφ_abs_even]
  have hpot : ⟪mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 hα hφ_cont)
      (periodic_potential1 hφ_per) (toL2 v), toL2 v⟫_ℝ =
      2 * ∫ x in a..b, potential1 α ω φ x * (u x) ^ 2 := by
    rw [inner_mulPotentialCLM_eq_intervalIntegral (continuous_potential1 hα hφ_cont)
      (periodic_potential1 hφ_per) v v, hv_eval]
    refine integral_zero_L_of_Ioo_symm hL.out ha hab hb
      ((continuous_potential1 hα hφ_cont).mul (hu_c2.continuous.pow 2)) fun x hx ↦ ?_
    rw [oddCutoffFun_eq_Ioo_indicator ha hab hb hub hx]
    simp only [Set.indicator, Set.mem_Ioo, hQ_sym]
    split_ifs with h1 h2 <;> first | (exfalso; linarith [h1.2, h2.1]) | ring
  have hzero : (∫ x in a..b, (deriv u x) ^ 2) +
      (∫ x in a..b, potential1 α ω φ x * (u x) ^ 2) = 0 := by
    rw [intervalIntegral_ibp_zero_boundary hu_c2 (by simp [hua, hub]), neg_add_eq_sub,
      ← intervalIntegral.integral_sub (f := fun x ↦ potential1 α ω φ x * (u x) ^ 2)
        (g := fun x ↦ u x * deriv (deriv u) x)
        (((continuous_potential1 hα hφ_cont).mul (hu_c2.continuous.pow 2)).intervalIntegrable a b)
        ((hu_c2.continuous.mul ((contDiff_succ_iff_deriv.1 hu_c2).2.2.continuous_deriv
          le_rfl)).intervalIntegrable a b),
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        rw [Set.uIcc_of_le hab.le] at hx; linarith [mul_eq_zero_of_right (u x) (hode x hx)],
      intervalIntegral.integral_zero]
  rw [hillForm1_apply, periodicGradInner_self, hv_grad, hpot]; linarith

end Papers.arxiv_2310_03467
